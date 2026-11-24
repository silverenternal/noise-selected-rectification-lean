#!/usr/bin/env python3
"""Recheck a QTDS working-review ZIP in an isolated temporary directory.

Usage: python3 check_review_bundle.py <review.zip> [expected-zip-sha256]
Requires pdflatex, pdftotext, pdftoppm, Python plus the figure scripts'
matplotlib, numpy, scipy and Pillow dependencies. This is a technical check,
not an independent proof review, author sign-off or submission authorization.
"""
from __future__ import annotations

import hashlib
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
from zipfile import ZipFile


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args: list[str], cwd: Path) -> str:
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        raise RuntimeError(f"Command failed ({result.returncode}): {args!r}\n{result.stdout[-6000:]}")
    return result.stdout


def verify_manifest(manifest: Path, root: Path) -> int:
    count = 0
    for line in manifest.read_text().splitlines():
        expected, filename = line.split('  ', 1)
        p = PurePosixPath(filename)
        if p.is_absolute() or '..' in p.parts or not re.fullmatch('[0-9a-f]{64}', expected):
            raise ValueError(f'Invalid checksum entry: {line}')
        if digest(root.joinpath(*p.parts)) != expected:
            raise ValueError(f'Checksum mismatch: {filename}')
        count += 1
    if not count:
        raise ValueError(f'Empty checksum manifest: {manifest}')
    return count


def main() -> None:
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    archive = Path(sys.argv[1]).resolve(strict=True)
    checksum = digest(archive)
    if len(sys.argv) == 3 and checksum != sys.argv[2].lower():
        raise ValueError('Review ZIP SHA-256 mismatch')
    print(f'Review ZIP SHA-256: {checksum}', flush=True)
    with tempfile.TemporaryDirectory(prefix='qtds-review-verify-') as temp:
        root = Path(temp)
        with ZipFile(archive) as z:
            names = z.namelist()
            if len(names) != len(set(names)) or z.testzip() is not None:
                raise ValueError('ZIP has duplicate paths or corrupt data')
            for name in names:
                p = PurePosixPath(name)
                if p.is_absolute() or '..' in p.parts:
                    raise ValueError(f'Unsafe ZIP path: {name}')
            z.extractall(root)
        review = root / 'review'
        nsrc = verify_manifest(review / 'SOURCE_SHA256.txt', review)
        nasset = verify_manifest(review / 'EXTRA_ASSET_SHA256.txt', root)
        print(f'Validated {nsrc} source and {nasset} additional asset checksums.', flush=True)
        for _ in range(3):
            output = run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'main.tex'], review)
        if re.search(r'LaTeX Warning|Overfull|undefined references', output, re.IGNORECASE):
            raise ValueError('Final LaTeX pass contains a warning, overfull box or undefined reference')
        pdf_candidates = [review/name for name in (
            'QTDS_Working_Review_20261124.pdf',
            'QTDS_QT12_Fallback_Review_NOT_FOR_SUBMISSION_20261124.pdf',
        ) if (review/name).is_file()]
        if len(pdf_candidates) != 1:
            raise ValueError('Expected exactly one recognized internal review PDF')
        original_pdf = pdf_candidates[0]
        original_text = run(['pdftotext', '-layout', str(original_pdf), '-'], review)
        rebuilt_text = run(['pdftotext', '-layout', 'main.pdf', '-'], review)
        if original_text != rebuilt_text:
            raise ValueError('Rebuilt PDF text differs from bundled review PDF')
        print('Three LaTeX passes succeeded; bundled and rebuilt PDF text match.', flush=True)
        # PDFs need not be byte-identical (e.g. creation timestamps), so also
        # check every rendered page, including plots not visible to pdftotext.
        from PIL import Image, ImageChops
        run(['pdftoppm', '-r', '85', '-png', str(original_pdf), str(root/'old-page')], root)
        run(['pdftoppm', '-r', '85', '-png', str(review/'main.pdf'), str(root/'new-page')], root)
        old_pages, new_pages = sorted(root.glob('old-page-*.png')), sorted(root.glob('new-page-*.png'))
        if not old_pages or len(old_pages) != len(new_pages):
            raise ValueError('Bundled and rebuilt PDFs have different rendered page counts')
        for old_page, new_page in zip(old_pages, new_pages):
            with Image.open(old_page) as a, Image.open(new_page) as b:
                aa, bb = a.convert('RGB'), b.convert('RGB')
                if aa.size != bb.size or ImageChops.difference(aa, bb).getbbox() is not None:
                    raise ValueError(f'Bundled and rebuilt PDF page render differs: {old_page.name}')
        print(f'All {len(old_pages)} rebuilt pages match at 85 dpi on this host.', flush=True)
        source = root / 'figure-source' 
        csvs = [source/'capture-diagram/capture_layers.csv', source/'qtds_bump_entrance.csv']
        originals = [p.read_bytes() for p in csvs]
        for script, args in [('build_fibre_selection_figure.py', ['--language', 'en']),
                             ('capture-diagram/capture_layers.py', []),
                             ('qtds_bump_entrance.py', [])]:
            run([sys.executable, str(source/script), *args], root)
        if originals != [p.read_bytes() for p in csvs]:
            raise ValueError('Regenerated CSV differs from bundled CSV')
        generated = [source/'Fig1.pdf', source/'capture-diagram/capture_layers.pdf',
                     source/'qtds_bump_entrance.pdf']
        for i, pdf in enumerate(generated, 1):
            old = root/f'fig{i}-old'
            new = root/f'fig{i}-new'
            run(['pdftoppm', '-r', '150', '-singlefile', '-png', str(review/f'Fig{i}.pdf'), str(old)], root)
            run(['pdftoppm', '-r', '150', '-singlefile', '-png', str(pdf), str(new)], root)
            with Image.open(old.with_suffix('.png')) as a, Image.open(new.with_suffix('.png')) as b:
                aa, bb = a.convert('RGB'), b.convert('RGB')
                if aa.size != bb.size or ImageChops.difference(aa, bb).getbbox() is not None:
                    raise ValueError(f'Figure {i} raster differs at 150 dpi')
        print('Both CSV files and all three 150-dpi figure renders match on this host.')
        print('This check does not establish proof correctness or author approval.')


if __name__ == '__main__':
    main()
