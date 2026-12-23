"""Independent balanced addition instances and serial-cache control, CPU only."""
from probe import run, tasks, np, sys, Path
import re

def extra():
    grid=[r for r in tasks() if r[1].endswith('sum')]
    def key(s):
        m=re.search(r'(\d+)\+(\d+)',s)
        return tuple(sorted(map(int,m.groups())))
    seen={key(r[3]) for r in grid}
    rng=np.random.default_rng(675930)
    for i,(a,y) in enumerate(zip(rng.permutation(np.arange(11,75)),rng.permutation([0,1]*32))):
        while True:
            b=2*int(rng.integers(2,17))+((a+1-y)%2)
            stem=f"判断 {a}+{b} 的和是不是偶数。偶数用Y，奇数用N。"
            if key(stem) not in seen:break
        seen.add(key(stem))
        assert int((a+b)%2==0)==y
        yield i,'check_sum',int(y),stem,'0123',grid[0][5]
    # Reconstruct the same experiment with a permuted menu on 4 previous rows.
    for i,task,y,stem,letters,meaning in tasks():
        if (task,i) in {('test_sum',19),('test_sum',22),('test_minimum',7),('test_minimum',44)}:
            yield i,'reverse_'+task,y,stem,letters[::-1],meaning
if __name__=='__main__':run(Path(sys.argv[1]),extra())
