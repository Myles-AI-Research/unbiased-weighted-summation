# Rebuild the preprint

The source loads the [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with its preprint option. This is an independent manuscript. The style does not imply submission, acceptance or endorsement.

Use the unmodified [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) in the same directory as the main source. This archive excludes the style file. Run `python -B fetch_style.py` to download it from the pinned URL, or place it manually and run the same command to verify it. Preserve LF line endings. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The upstream file retains its own notices. The MIT terms in STYLE-LICENSE apply to the local helper scripts and blank starter only.

The tested engine is Tectonic 0.17.0. Install Tectonic on PATH and use Python 3.11 or newer. Run the following from the repository root. These commands leave the archived PDF intact.

~~~sh
python -m pip install -r requirements-pdf.txt
python -B fetch_style.py
python -B build.py paper.tex --output rebuilt.pdf
python -B check_pdf.py rebuilt.pdf
~~~

Tectonic fetches missing TeX components on first use. Run `python -B build.py paper.tex --output rebuilt.pdf --cached` to use a populated cache offline. The script puts intermediate files in a fresh, automatically disposed build directory. A failed build does not replace the previous PDF. Check any TeX warnings and inspect each page, especially wide equations, proofs, figures, citations and page breaks. The checker tests common PDF problems and cannot validate the mathematics or all visible text.

The archive was typeset with the AI4Math 2.0 starter, using Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1797984000`. The default build uses the source timestamp if the variable is absent. To replace the archived PDF intentionally, omit `--output rebuilt.pdf` and check `paper.pdf` instead. A changed binary will no longer match its release checksum. Rendered content and checksums may also depend on the engine and TeX bundle.

The official proof environment ends with a forced line break after a black square. The reference build reports underfull horizontal boxes at those proof endings. It has no overfull boxes or unresolved citations. The 22 pages, including the figure and table, were inspected visually. All figure geometry is embedded in the LaTeX file.
