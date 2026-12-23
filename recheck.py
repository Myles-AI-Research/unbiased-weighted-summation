"""Secondary diagnostic. All thresholds come from the original development split."""
import json
from pathlib import Path
import numpy as np
from audit import labels,rows
from analyze import point

def check():
    data=list(map(json.loads,Path(__file__).with_name('holdout.jsonl').read_text().splitlines()))
    assert len(data)==68
    test=data[:64]
    control=data[64:]
    for r in control:
        old=rows[r['task'][8:],r['i']]
        err=max(abs(np.array(r['u'])[::-1]-old['u']))
        print('reverse',r['task'],r['i'],'max branch difference',err)
        assert err<1e-6
    dev=[rows['dev_sum',i] for i in range(16)]
    y=np.array([d['y'] for d in test])
    assert sum(y)==32
    def stats(t,v):
        auc=((v[y==1,None]>v[y==0])+0.5*(v[y==1,None]==v[y==0])).mean()
        return np.array([sum((v>.5)==y),sum((v>t)==y),auc,*np.mean([point(p,z) for p,z in zip(v,y)],0)[1:]])
    print('frozen raw/median count, AUC, Brier, log loss')
    for k in labels(dev[0]):
        threshold=np.median([labels(r)[k] for r in dev])
        v=np.array([labels(r)[k] for r in test])
        print(k,'threshold',threshold,'scores',stats(threshold,v))
    w=np.array([r['w'] for r in test]);u=np.array([r['u'] for r in test])
    t=np.median([labels(r)['full'] for r in dev])
    shifts=[stats(t,(np.roll(w,i,axis=0)*u).sum(1)) for i in range(1,64)]
    print('all cyclic mismatch shifts at the same frozen full threshold')
    print(np.quantile(shifts,[0,.5,1],axis=0))
if __name__=='__main__':check()
