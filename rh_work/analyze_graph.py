#!/usr/bin/env python3
"""Analyze the indexed 175k-file RH Lean archive DAG."""
import sqlite3
from collections import Counter, defaultdict, deque
from pathlib import Path
import os
RH_ARCHIVE = Path(os.environ.get("RH_ARCHIVE", "rh_archive"))

DB_PATH = (RH_ARCHIVE / "index.sqlite")


def main():
    conn = sqlite3.connect(str(DB_PATH))
    cur = conn.cursor()

    n_mod, n_lines = cur.execute("SELECT COUNT(*), SUM(lines) FROM modules").fetchone()
    n_imp = cur.execute("SELECT COUNT(*) FROM imports").fetchone()[0]
    n_decl = cur.execute("SELECT COUNT(*) FROM decls").fetchone()[0]
    print(f"Total: {n_mod:,} modules, {n_lines:,} lines, {n_imp:,} imports, {n_decl:,} decls")

    print("\n--- Declarations by kind ---")
    for kind, cnt in cur.execute("SELECT kind, COUNT(*) FROM decls GROUP BY kind ORDER BY COUNT(*) DESC"):
        print(f"  {kind:12s} {cnt:,}")

    axioms = cur.execute("SELECT mod, line, name, sig FROM decls WHERE kind='axiom'").fetchall()
    print(f"\n--- Custom axioms in archive ({len(axioms)}) ---")
    for a in axioms[:20]:
        print(" ", a)

    # Load internal module set and adjacency
    mods = {}
    for mod, lib, g2, lines, doc in cur.execute("SELECT mod, lib, group2, lines, doc FROM modules"):
        mods[mod] = (lib, g2, lines, doc)

    adj = defaultdict(list)
    rev = defaultdict(list)
    for src, dst in cur.execute("SELECT src, dst FROM imports"):
        if dst in mods:
            adj[src].append(dst)
            rev[dst].append(src)

    # BFS from Main
    dist = {"Main": 0}
    q = deque(["Main"])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)

    reach_lines = sum(mods[m][2] for m in dist)
    print(f"\n--- Reachable from Main ---")
    print(f"  {len(dist):,} / {len(mods):,} modules ({100*len(dist)/len(mods):.1f}%), {reach_lines:,} lines")

    print("\n--- Top of the proof (distance <= 4 from Main) ---")
    for d in range(5):
        layer = sorted([m for m, dd in dist.items() if dd == d])
        print(f"  depth {d} ({len(layer)} modules):")
        for m in layer[:30]:
            print(f"    {m}  (lines={mods[m][2]}, out={len(adj[m])}, in={len(rev[m])})")
        if len(layer) > 30:
            print(f"    ... +{len(layer)-30} more")

    # Pillar (group2) summary among reachable modules
    g2_stats = defaultdict(lambda: [0, 0])  # [files, lines]
    g2_edges = Counter()
    for m in dist:
        g2 = mods[m][1]
        g2_stats[g2][0] += 1
        g2_stats[g2][1] += mods[m][2]
        for v in adj[m]:
            vg2 = mods[v][1]
            if vg2 != g2:
                g2_edges[(g2, vg2)] += 1

    print(f"\n--- Reachable pillars (group2, {len(g2_stats)} total) ---")
    for g2, (f, l) in sorted(g2_stats.items(), key=lambda x: -x[1][1])[:40]:
        print(f"  {g2:42s} {f:7,} files  {l:10,} lines")

    # Cross-pillar entrypoints: modules in pillar P imported by modules outside P (top by external fan-in)
    ext_in = Counter()
    for m in dist:
        g2 = mods[m][1]
        for v in adj[m]:
            if mods[v][1] != g2:
                ext_in[v] += 1

    print("\n--- Top 30 cross-pillar bridge modules (by external importers) ---")
    for m, cnt in ext_in.most_common(30):
        print(f"  {cnt:5d} ext_in | {m} (lines={mods[m][2]})")


if __name__ == "__main__":
    main()
