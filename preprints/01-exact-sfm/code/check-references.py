"""List the forward references in the standalone manuscript.

Run with Python 3.10 or later. This checks the source inventory only.
It does not infer theorem dependencies, check a proof or parse general TeX.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

PAPER = Path(__file__).resolve().parent.parent / "build" / "subquadratic-submodular-minimization.tex"
DIGEST = "5857607c2c4435c707ce77143ced62f60a41561d2a30dd87c404e8dd3c034dc2"


def main():
    data = PAPER.read_bytes()
    digest = sha256(data).hexdigest()
    print("SHA-256", digest)
    if digest != DIGEST:
        print("The source file has changed. Check the revision and line numbers.")
    text = data.decode("utf-8")
    # These are the literal syntax forms in this self-contained file.
    labels = {}
    for match in re.finditer(r"\\label\{([^{}]+)\}", text):
        name = match[1]
        if name in labels:
            raise ValueError(f"duplicate label {name}")
        labels[name] = match.start()
    refs = list(re.finditer(r"\\(?:eq)?ref\{([^{}]+)\}", text))
    missing = {r[1] for r in refs} - labels.keys()
    if missing:
        raise ValueError(f"unresolved labels {sorted(missing)}")
    forward = [r for r in refs if r.start() < labels[r[1]]]
    body = [r for r in forward if r.start() >= labels["sec:basics"]]
    print(f"{len(labels)} distinct labels, {len(refs)} uses, {len(forward)} forward")
    print(f"{len(body)} forward uses from section 2 onward")
    sections = [(pos, name) for name, pos in labels.items() if name.startswith("sec:")]
    counts = Counter()
    for ref in body:
        source = max(section for section in sections if section[0] <= ref.start())[1]
        counts[source] += 1
        start = 1 + text.count("\n", 0, ref.start())
        end = 1 + text.count("\n", 0, labels[ref[1]])
        print(f"{start:4} -> {end:4}   {source:<19} {ref[1]}")
    print(dict(counts))
    if digest != DIGEST:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
