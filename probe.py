"""Two constrained decisions. Run on CPU with one local GGUF."""
import os
for key in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"):
    os.environ[key]="1"
import sys, hashlib, json
from time import perf_counter as clock
from pathlib import Path
import numpy as np
import llama_cpp as ll

def run(path,items=None):
    with open(path,"rb") as f:
        print("sha256",hashlib.file_digest(f,"sha256").hexdigest(),ll.__version__,np.__version__,file=sys.stderr)
    model=ll.Llama(model_path=str(path), n_threads=2,n_threads_batch=2,n_ctx=640,
                   n_batch=192,logits_all=False,n_gpu_layers=0,verbose=False,seed=156)
    def ids(s):
        return model.tokenize(s.encode(),add_bos=False,special=True)
    def single(c):
        t=ids(c)
        assert len(t)==1
        return t[0]
    def row(tks,choices):
        model.eval(tks)
        ix=[single(c) for c in choices]
        a,b=[np.ctypeslib.as_array(ptr,shape=(model.n_vocab(),))[ix]
             for ptr in (model._ctx.get_logits(),model._ctx.get_logits_ith(-1))]
        assert np.array_equal(a,b) and np.ptp(a)>0
        e=np.exp((a.astype(float)-a.max()))
        return (e/e.sum()).tolist()
    for k,task,y,stem,letters,meaning in (tasks() if items is None else items):
        def context(tail):
            return ids("<|im_start|>user\n"+stem+tail+"<|im_end|>\n<|im_start|>assistant\n")
        a=clock()
        model.reset()
        d=context("直接判断，只写一个字母。")
        direct=row(d,"YN")[0]
        t=[clock()-a]
        a=clock()
        model.reset()
        z=context("先写"+meaning+"，再写一个字母表示判断，中间不要空格。")
        w=row(z,letters)
        t.append(clock()-a)
        u=[]
        for c in letters+"?":
            a=clock()
            model.n_tokens=len(z)
            u.append(row([single(c)],"YN")[0])
            t.append(clock()-a)
        a=clock()
        model.reset()
        f=context("先写一个问号，再写一个字母表示判断，中间不要空格。")
        dummy=row(f+[single("?")],"YN")[0]
        t.append(clock()-a)
        print(json.dumps(dict(i=k,task=task,y=y,w=w,u=u[:4],direct=direct,forced=u[4],
                              dummy=dummy,nt=[len(d),len(z),len(f)],seconds=t)),flush=True)

def tasks():
    rng=np.random.default_rng(826741)
    for part in ["dev","test"]:
        for task in ["sum","minimum"]:
            grid=rng.permutation(np.arange(11,75))
            for i in range(16 if part=="dev" else 64):
                y=i%2
                if task=="sum":
                    a=int(rng.integers(2,10)) if part=="dev" else int(grid[i])
                    b=2*int(rng.integers(2,17))+((a+1-y)%2)
                    stem=f"判断 {a}+{b} 的和是不是偶数。偶数用Y，奇数用N。"
                    letters="0123"
                    meaning="和除以4的余数（0到3）"
                else:
                    a=2*int(rng.integers(1,8) if part=="dev" else rng.integers(9,30))+1-y
                    nums=rng.permutation([a, *rng.choice(range(a+1,99),3,replace=False)])
                    stem="，".join(f"{c}={n}" for c,n in zip("ABCD",nums))+"。判断最小的数是不是偶数。偶数用Y，奇数用N。"
                    letters="ABCD"
                    meaning="最小的数对应的字母"
                yield i,part+"_"+task,y,stem,letters,meaning
if __name__=="__main__":
    run(Path(sys.argv[1]))
