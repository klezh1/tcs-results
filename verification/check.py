"""Check the paper collection and optionally run its Python examples. Python 3.10+."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def check_sections(entry):
    guide = ROOT / entry['folder'] / 'README.md'
    text = guide.read_text(encoding='utf-8')
    actual = re.findall(r'^\| \[(\d+)\]\(([^)]+)\) \|', text, re.MULTILINE)
    pdf = Path(entry['pdf']).name
    expected = [(str(s['page']), f"{pdf}#page={s['page']}") for s in entry['sections']]
    if actual != expected or any(not 1 <= s['page'] <= entry['pages'] for s in entry['sections']):
        raise ValueError(f"Section links differ from the inventory for paper {entry['id']}")


def validate():
    entries = json.loads((HERE / 'papers.json').read_text(encoding='utf-8'))
    if [r['id'] for r in entries] != list(range(1, len(entries)+1)):
        raise ValueError('The catalogue must have consecutive numbers.')
    readme = (ROOT / 'README.md').read_text(encoding='utf-8')
    papers = re.split(r'^### Paper (\d+)$', readme, flags=re.MULTILINE)
    anchors = {h.lower().replace(' ', '-') for h in re.findall(r'^#{2,3} (.+)$', readme, re.MULTILINE)}
    if papers[1::2] != [str(e['id']) for e in entries]:
        raise ValueError('Paper numbers differ between README and inventory.')
    for e, section in zip(entries, papers[2::2], strict=True):
        if section.count('**Abstract.**') != 1 or section.count('**Formalization.**') != 1:
            raise ValueError(f"Missing abstract or formalization status for paper {e['id']}")
        check_sections(e)
        if f"**{e['title']}**" not in section:
            raise ValueError(f"Incorrect title for paper {e['id']}")
        if e['lean_guide']:
            if e['lean_guide'] not in section or e['formalization'].capitalize() + ' Lean proof' not in section:
                raise ValueError(f"Check Lean scope for paper {e['id']}")
        elif 'No formal proof is included.' not in section:
            raise ValueError(f"Check proof status for paper {e['id']}")
        for kind in ['pdf', 'tex']:
            file = ROOT / e[kind]
            if sha256(file.read_bytes()).hexdigest() != e[kind + '_sha256']:
                raise ValueError(f'Manuscript differs from the indexed file: {file}')
        for file in e['files']:
            if not (ROOT / e['folder'] / 'code' / file).is_file():
                raise FileNotFoundError(file)
    for ext, pattern in [('pdf','*/*.pdf'), ('tex','*/build/*.tex')]:
        if {str(p.relative_to(ROOT)) for p in (ROOT/'preprints').glob(pattern)} != {e[ext] for e in entries}:
            raise ValueError('Unindexed or missing preprint.')
    files = (HERE/'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    for line in files:
        h, rel = line.split('  ', 1)
        if sha256((ROOT/rel).read_bytes()).hexdigest() != h:
            raise ValueError(f'Checksum mismatch for {rel}')
    links = 0
    for doc in [ROOT/'README.md', ROOT/'lean/README.md', HERE/'README.md',
                *(ROOT/'lean/docs').glob('*.md'), *(ROOT/'preprints').rglob('*.md')]:
        for url in re.findall(r'\]\(([^()\s]+)\)', doc.read_text(encoding='utf-8')):
            if url.startswith(('https:', 'http:', 'mailto:')):
                continue
            name, _, fragment = url.partition('#')
            p = (doc.parent/name).resolve() if name else doc
            if not p.is_relative_to(ROOT) or not p.exists():
                raise FileNotFoundError(f'{doc.relative_to(ROOT)} links to {url}')
            if p == ROOT/'README.md' and fragment:
                if fragment not in anchors:
                    raise ValueError(f'Unknown README anchor in {url}')
            links += 1
    print(f'Checked {len(entries)} manuscripts, {len(files)} files and {links} local links.')


def checks(ids):
    count = 0
    for p in sorted((ROOT/'preprints').glob('*/code/*.py')):
        number = int(p.parents[1].name.split('-')[0])
        if ids and number not in ids:
            continue
        if p.name in ('rounding.py', 'sketch.py', 'triple_cover.py'):
            continue
        args = ['-m', 'unittest', '-v', p.stem] if p.name.startswith('test_') else [p.name]
        print(f'\n{p.relative_to(ROOT)}', flush=True)
        subprocess.run([sys.executable, '-B', *args], cwd=p.parent, check=True)
        count += 1
    if not count:
        raise SystemExit('No Python checks for the requested selection.')
    print(f'\nPassed {count} Python checks or test suites.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tests', action='store_true', help='Also run all Python checks. Paper 10 needs NumPy and SciPy.')
    parser.add_argument('--only', type=int, nargs='+', help='Run Python checks for just these paper numbers.')
    opts = parser.parse_args()
    validate()
    if opts.tests or opts.only:
        checks(opts.only)
