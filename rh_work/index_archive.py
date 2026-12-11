#!/usr/bin/env python3
"""Single-pass indexer for the Alpoge/Claude RH Lean archive (lean.tar.gz).

Builds a SQLite database with:
  - modules(mod TEXT PRIMARY KEY, path TEXT, lib TEXT, group2 TEXT, lines INT, bytes INT, doc TEXT)
  - imports(src TEXT, dst TEXT)
  - decls(mod TEXT, kind TEXT, name TEXT, line INT, sig TEXT)
Also writes out Supplements/* and any tiny top-level files to a cache dir for instant inspection.
"""
import os, re, sqlite3, sys, tarfile, time
from pathlib import Path
import os
RH_ARCHIVE = Path(os.environ.get("RH_ARCHIVE", "rh_archive"))

TAR_PATH = (RH_ARCHIVE / "lean.tar.gz")
DB_PATH = (RH_ARCHIVE / "index.sqlite")
CACHE_DIR = (RH_ARCHIVE / "key_files")

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)", re.MULTILINE)
DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|axiom)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)",
    re.MULTILINE,
)
MOD_DOC_RE = re.compile(r"/-!(.*?)-/", re.DOTALL)


def path_to_mod(rel_path: str) -> str:
    # lean/src/Foo/Bar.lean -> Foo.Bar
    p = rel_path
    if p.startswith("lean/src/"):
        p = p[len("lean/src/"):]
    if p.endswith(".lean"):
        p = p[:-5]
    return p.replace("/", ".")


def main():
    t0 = time.time()
    if DB_PATH.exists():
        DB_PATH.unlink()
    CACHE_DIR.mkdir(parents=True, exist_ok=True)

    conn = sqlite3.connect(str(DB_PATH))
    cur = conn.cursor()
    cur.executescript("""
        PRAGMA journal_mode = OFF;
        PRAGMA synchronous = OFF;
        PRAGMA temp_store = MEMORY;
        CREATE TABLE modules (
            mod TEXT PRIMARY KEY,
            path TEXT,
            lib TEXT,
            group2 TEXT,
            lines INT,
            bytes INT,
            doc TEXT
        );
        CREATE TABLE imports (
            src TEXT,
            dst TEXT
        );
        CREATE TABLE decls (
            mod TEXT,
            kind TEXT,
            name TEXT,
            line INT,
            sig TEXT
        );
    """)

    mod_batch = []
    imp_batch = []
    decl_batch = []
    n_files = 0
    total_lines = 0

    with tarfile.open(TAR_PATH, "r:gz") as tf:
        for m in tf:
            if not m.isfile() or not m.name.endswith(".lean"):
                continue
            rel = m.name.lstrip("./")
            mod = path_to_mod(rel)
            parts = mod.split(".")
            lib = parts[0]
            group2 = ".".join(parts[:2]) if len(parts) >= 2 else lib

            raw = tf.extractfile(m).read()
            text = raw.decode("utf-8", "replace")
            lines = text.splitlines()
            n_lines = len(lines)
            total_lines += n_lines
            n_files += 1

            # Cache Supplements, Main, Statements, and BuildAid
            if lib in ("Main", "Statements", "Supplements", "BuildAid"):
                out_f = CACHE_DIR / rel
                out_f.parent.mkdir(parents=True, exist_ok=True)
                out_f.write_bytes(raw)

            # Module docstring (first /-! ... -/ if any)
            doc_m = MOD_DOC_RE.search(text[:4000])
            doc = doc_m.group(1).strip()[:1000] if doc_m else ""

            mod_batch.append((mod, rel, lib, group2, n_lines, len(raw), doc))

            # Imports (usually at top of file)
            for im in IMPORT_RE.finditer(text[:20000]):
                imp_batch.append((mod, im.group(1)))

            # Declarations
            for dm in DECL_RE.finditer(text):
                kind, name = dm.group(1), dm.group(2)
                start_pos = dm.start()
                line_no = text.count("\n", 0, start_pos) + 1
                # Grab up to 400 chars or until ':= by' / ':=' / 'where'
                snippet = text[start_pos:start_pos + 500]
                cut = re.search(r"\s*:=\s*by\b|\s*:=\s|\bwhere\b", snippet)
                sig = snippet[:cut.start()].strip() if cut else snippet.splitlines()[0].strip()
                sig = re.sub(r"\s+", " ", sig)[:400]
                decl_batch.append((mod, kind, name, line_no, sig))

            if len(mod_batch) >= 5000:
                cur.executemany("INSERT INTO modules VALUES (?,?,?,?,?,?,?)", mod_batch)
                cur.executemany("INSERT INTO imports VALUES (?,?)", imp_batch)
                cur.executemany("INSERT INTO decls VALUES (?,?,?,?,?)", decl_batch)
                mod_batch.clear()
                imp_batch.clear()
                decl_batch.clear()
                print(f"indexed {n_files} files ({total_lines:,} lines) in {time.time()-t0:.1f}s", flush=True)

    if mod_batch:
        cur.executemany("INSERT INTO modules VALUES (?,?,?,?,?,?,?)", mod_batch)
        cur.executemany("INSERT INTO imports VALUES (?,?)", imp_batch)
        cur.executemany("INSERT INTO decls VALUES (?,?,?,?,?)", decl_batch)

    print("Creating indexes...", flush=True)
    cur.executescript("""
        CREATE INDEX idx_imp_src ON imports(src);
        CREATE INDEX idx_imp_dst ON imports(dst);
        CREATE INDEX idx_decl_mod ON decls(mod);
        CREATE INDEX idx_decl_name ON decls(name);
        CREATE INDEX idx_decl_kind ON decls(kind);
    """)
    conn.commit()
    conn.close()
    print(f"DONE: {n_files:,} files, {total_lines:,} lines in {time.time()-t0:.1f}s -> {DB_PATH}")


if __name__ == "__main__":
    main()
