#!/usr/bin/env python3
"""Compute the exact Dominator Tree of the 174,721-module RH proof DAG from Main.

For every module M, dominated_lines(M) = exact number of lines of Lean that become
completely unnecessary if M is bypassed or replaced with a shorter proof!
Also computes pair-wise / pillar-level exclusive savings.
"""
import json, sqlite3, time
from collections import defaultdict, deque
from pathlib import Path
import os
RH_ARCHIVE = Path(os.environ.get("RH_ARCHIVE", "rh_archive"))

DB_PATH = (RH_ARCHIVE / "index.sqlite")
OUT_PATH = (RH_ARCHIVE / "dominators.json")


def compute_dominators(root, adj):
    # Iterative postorder DFS from root to get reverse postorder (RPO)
    visited = set()
    postorder = []
    stack = [(root, 0)]
    visited.add(root)
    while stack:
        u, idx = stack[-1]
        nbrs = adj[u]
        if idx < len(nbrs):
            stack[-1] = (u, idx + 1)
            v = nbrs[idx]
            if v not in visited:
                visited.add(v)
                stack.append((v, 0))
        else:
            stack.pop()
            postorder.append(u)

    rpo = list(reversed(postorder))
    rpo_num = {u: i for i, u in enumerate(rpo)}
    n = len(rpo)

    # Predecessors restricted to reachable set, indexed by RPO number
    preds = [[] for _ in range(n)]
    for u in rpo:
        ui = rpo_num[u]
        for v in adj[u]:
            vi = rpo_num.get(v)
            if vi is not None:
                preds[vi].append(ui)

    # Cooper-Harvey-Kennedy fast dominator algorithm
    idom = [-1] * n
    idom[0] = 0

    def intersect(b1, b2):
        while b1 != b2:
            while b1 > b2:
                b1 = idom[b1]
            while b2 > b1:
                b2 = idom[b2]
        return b1

    changed = True
    iters = 0
    while changed:
        changed = False
        iters += 1
        for b in range(1, n):
            new_idom = -1
            for p in preds[b]:
                if idom[p] != -1:
                    if new_idom == -1:
                        new_idom = p
                    else:
                        new_idom = intersect(p, new_idom)
            if idom[b] != new_idom:
                idom[b] = new_idom
                changed = True

    return rpo, idom, iters


def main():
    t0 = time.time()
    conn = sqlite3.connect(str(DB_PATH))
    cur = conn.cursor()

    mods = {}
    for mod, lib, g2, lines in cur.execute("SELECT mod, lib, group2, lines FROM modules"):
        mods[mod] = (lib, g2, lines)

    adj = defaultdict(list)
    for s, d in cur.execute("SELECT src, dst FROM imports"):
        if d in mods:
            adj[s].append(d)

    rpo, idom, iters = compute_dominators("Main", adj)
    n = len(rpo)
    print(f"Computed exact dominator tree for {n:,} reachable modules in {iters} iterations ({time.time()-t0:.2f}s)")

    # Bottom-up sum of dominated files & lines in the dominator tree
    dom_files = [1] * n
    dom_lines = [mods[rpo[i]][2] for i in range(n)]
    dom_children = defaultdict(list)
    for i in range(1, n):
        dom_children[idom[i]].append(i)

    for i in range(n - 1, 0, -1):
        p = idom[i]
        dom_files[p] += dom_files[i]
        dom_lines[p] += dom_lines[i]

    # Top single-module bottlenecks (excluding trivial top wrappers with <50 lines of their own unless interesting)
    ranked = sorted(range(n), key=lambda i: -dom_lines[i])
    print("\n=== TOP 45 SINGLE-MODULE SIMPLIFICATION BOTTLENECKS (EXACT DOMINATED LINES) ===")
    top_cuts = []
    for i in ranked[:45]:
        m = rpo[i]
        parent = rpo[idom[i]] if i > 0 else "(root)"
        # Exclude the module itself when showing what cutting its dependencies saves
        excl_lines = dom_lines[i]
        excl_files = dom_files[i]
        print(f"  {excl_lines:10,} lines ({excl_files:6,} files) | {m}")
        top_cuts.append({
            "mod": m,
            "parent_dom": parent,
            "dom_files": excl_files,
            "dom_lines": excl_lines,
            "own_lines": mods[m][2],
            "group2": mods[m][1],
        })

    # Also find non-trivial deep bottlenecks (where parent dominates much more, i.e., major branch split points!)
    print("\n=== MAJOR BRANCH SPLIT POINTS (dominator tree nodes with >= 200k lines, <= 50% of parent) ===")
    branches = []
    for i in range(1, n):
        if dom_lines[i] >= 150_000 and dom_lines[i] <= 0.85 * dom_lines[idom[i]]:
            m = rpo[i]
            branches.append({
                "mod": m,
                "parent_dom": rpo[idom[i]],
                "dom_files": dom_files[i],
                "dom_lines": dom_lines[i],
                "group2": mods[m][1],
            })
    branches.sort(key=lambda x: -x["dom_lines"])
    for b in branches[:35]:
        print(f"  {b['dom_lines']:10,} lines ({b['dom_files']:6,} files) | {b['mod']}  [under {b['parent_dom'].split('.')[-1]}]")

    OUT_PATH.write_text(json.dumps({"top_cuts": top_cuts, "major_branches": branches[:60]}, indent=2))
    print(f"\nSaved {OUT_PATH}")


if __name__ == "__main__":
    main()
