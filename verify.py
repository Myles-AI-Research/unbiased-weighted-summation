"""Run from the release directory with python -B verify.py. Use --quick for stdlib only."""
from pathlib import Path
from hashlib import sha256
import sys
import subprocess

def verify():
    if not __debug__:raise RuntimeError("Do not use -O or PYTHONOPTIMIZE")
    root=Path(__file__).resolve().parent
    def check():
        for line in (root/'SHA256SUMS').read_text(encoding='ascii').splitlines():
            digest,file=line.split('  ',1)
            assert sha256((root/file).read_bytes()).hexdigest()==digest,file
        print('Release checksums match',flush=True)
    check()
    scripts=['four','four_live','padding','prior','test_sampler','test_sharp','families']
    if '--quick' not in sys.argv:
        scripts+=['bounds','sharp','design','analyze','audit','recheck']
        from make_upper import make as upper
        from make_sharp import make as sharp
        for name,gen,tail in [('Upper',upper,'scalar.inc'),('Sharp',sharp,'sharp.inc')]:
            actual=(root/(name+'.lean')).read_text(encoding='utf8')
            expected=gen()+(root/tail).read_text(encoding='utf8')
            assert actual==expected,name
            print('Regenerated',name,'in memory',flush=True)
    for script in scripts:
        print('Running',script,flush=True)
        subprocess.run([sys.executable,'-B','-X','utf8',script+'.py'],cwd=root,check=True)
    check()
    print('Passed',len(scripts),'Python checks. Lean and live model runs are separate.')
if __name__=='__main__':verify()
