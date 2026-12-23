"""Fetch the pinned official style and check its digest before writing it."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

from build import STYLE_SHA, STYLE_URL, verify_style


def main():
    folder = Path(__file__).resolve().parent
    dest = folder / "jmlr2e.sty"
    if dest.is_symlink():
        raise SystemExit("Use a regular style file.")
    if not dest.exists():
        with urlopen(STYLE_URL, timeout=45) as source:
            data = source.read(1024 * 1024)
        if sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Downloaded style failed verification. No file written.")
        with dest.open("xb") as stream:
            stream.write(data)
    verify_style(folder)
    print("Verified jmlr2e.sty", STYLE_SHA)


if __name__ == "__main__":
    main()
