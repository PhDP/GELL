"""Keep the Lean listings of a LaTeX document verbatim with the GELL sources.

Usage (from anywhere):

    python3 scripts/sync_listings.py path/to/ms.tex           # rewrite the listings
    python3 scripts/sync_listings.py path/to/ms.tex --check   # only report

Inside every `lstlisting` block with `language=lean`, each chunk (text between blank lines)
whose keyword line names a GELL declaration is replaced by that declaration, copied from the
sources: its docstring, attribute and `omit ... in` lines, up to the next blank line. A chunk
that stops at `:= by` (or `:=`), or a `theorem`/`lemma` chunk that omits the proof body after its
statement, stays a statement-only excerpt. A chunk starting with `variable {ι` is replaced by the
population declaration of `PriceTheorem.lean`. Chunks that are not GELL code (examples, other
libraries) are left alone.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
KW = r'(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+'


def find(name):
    hits = []
    for f in sorted(ROOT.glob("GELL/**/*.lean")):
        lines = f.read_text().split("\n")
        for i, line in enumerate(lines):
            if re.match(KW + re.escape(name) + r'(\s|$)', line):
                hits.append((lines, i))
    return hits[0] if len(hits) == 1 else None


def extract(name, statement_only=False, strip_assign=False):
    hit = find(name)
    if hit is None:
        return None
    lines, i = hit
    start = i
    in_doc = False
    while start > 0:
        prev = lines[start - 1]
        if in_doc:
            start -= 1
            if "/--" in prev:
                in_doc = False
            continue
        if not prev.strip() or prev.startswith("variable"):
            break
        start -= 1
        if "-/" in prev and "/--" not in prev:
            in_doc = True
    end = i
    while end < len(lines) and lines[end].strip():
        end += 1
    block = lines[start:end]
    if statement_only:
        for k in range(i - start, len(block)):
            if block[k].rstrip().endswith((":= by", ":=")):
                block = block[:k + 1]
                if strip_assign:
                    block[-1] = re.sub(r'\s*:=(?:\s+by)?\s*$', '', block[-1])
                break
    return "\n".join(block)


def variable_line():
    for line in (ROOT / "GELL/Genetics/Quantitative/PriceTheorem.lean").read_text().split("\n"):
        if line.startswith("variable {ι"):
            return line
    raise SystemExit("no population declaration found")


def refresh(chunk):
    if chunk.startswith("variable {ι"):
        return variable_line()
    name = None
    kw_kind = None
    kw_idx = None
    chunk_lines = chunk.split("\n")
    for idx, line in enumerate(chunk_lines):
        m = re.match(
            r'(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+(\S+)',
            line,
        )
        if m:
            kw_kind, name, kw_idx = m.group(1), m.group(2), idx
            break
    if name is None:
        return chunk
    full = extract(name)
    if full is None:
        return chunk
    last = chunk.rstrip().split("\n")[-1].rstrip()
    shorter = len(chunk.strip().split("\n")) < len(full.split("\n"))
    if last.endswith((":= by", ":=")) and shorter:
        return extract(name, statement_only=True, strip_assign=False)
    if kw_kind in ("theorem", "lemma") and shorter:
        has_assign = any(
            l.rstrip().endswith((":= by", ":=")) for l in chunk_lines[kw_idx:]
        )
        if not has_assign:
            return extract(name, statement_only=True, strip_assign=True)
    return full


def split_chunks(text):
    chunks, cur, in_doc = [], [], False
    for line in text.rstrip("\n").split("\n"):
        if not line.strip() and not in_doc:
            if cur:
                chunks.append("\n".join(cur))
                cur = []
            continue
        cur.append(line)
        if ("/--" in line or "/-!" in line) and "-/" not in line:
            in_doc = True
        elif in_doc and "-/" in line:
            in_doc = False
    if cur:
        chunks.append("\n".join(cur))
    return chunks


def main():
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    path = pathlib.Path(sys.argv[1])
    text = path.read_text()

    def fix(m):
        chunks = split_chunks(m.group(2))
        return m.group(1) + "\n\n".join(refresh(c) for c in chunks) + "\n" + m.group(3)

    new = re.sub(r'(\\begin\{lstlisting\}\[language=lean[^\n]*\]\n)(.*?)(\\end\{lstlisting\})',
                 fix, text, flags=re.S)
    if "--check" in sys.argv:
        print("listings are verbatim" if new == text else "listings differ from the sources")
        sys.exit(0 if new == text else 1)
    path.write_text(new)
    print("listings updated" if new != text else "listings already verbatim")


if __name__ == "__main__":
    main()
