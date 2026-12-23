"""Replay paired timings, the observable gate and teacher controls from archived rows."""
import json
from pathlib import Path
import numpy as np
from itertools import combinations
from analyze import policies,point
from design import fit,evaluate
from time import perf_counter

root=Path(__file__).parent
rows={(r['task'],r['i']):r for r in map(json.loads,(root/'rows.jsonl').read_text().splitlines())}
def labels(r):
    w,u=np.array(r['w']),np.array(r['u'])
    return dict(direct=r['direct'],dummy=r['dummy'],forced=r['forced'],uniform=u.mean(),full=w@u)

def methods(w,u):
    t=w@u
    fixed=fit(w,False)
    feedback=fit(w,True)
    tab=policies(w,u)
    tab.update(fixed=evaluate(fixed,u),feedback=evaluate(feedback,u))
    def loss(law):return sum(p*(z-t)**2 for p,z,_ in law)
    return {k:loss(law) for k,law in tab.items()},fixed['risk']/feedback['risk']-1

def run():
    assert len(rows)==160
    for task in ['sum','minimum']:
        dev=[rows['dev_'+task,i] for i in range(16)]
        test=[rows['test_'+task,i] for i in range(64)]
        print(task)
        y=np.array([r['y'] for r in test])
        for k in labels(dev[0]):
            threshold=np.median([labels(r)[k] for r in dev])
            x=np.array([labels(r)[k] for r in test])
            auc=((x[y==1,None]>x[y==0])+0.5*(x[y==1,None]==x[y==0])).mean()
            print(k,'raw and dev-median correct',sum((x>.5)==y),sum((x>threshold)==y),'AUC',round(auc,5))
        # This second diagnostic uses no hidden answers at application time.
        # Choose feedback versus head by a single threshold on the largest weight.
        data=dev+test
        t=perf_counter()
        a=[methods(np.array(r['w']),np.array(r['u'])) for r in data]
        w=np.array([max(r['w']) for r in data])
        fixed,fb,head=[np.array([d[k] for d,_ in a]) for k in ['fixed','feedback','head']]
        def err(t):return np.where(w>=t,fb,head)
        rule=min([0.,*sorted(w[:16]),1.],key=lambda t:err(t)[:16].mean())
        print('development threshold',round(rule,7),'development MSE',err(rule)[:16].mean())
        sel=w[16:]>=rule
        print('held-out decisions',sum(sel),'wins among these',sum(sel&(fb[16:]<head[16:]-1e-10)),
              'MSE',err(rule)[16:].mean(),'head',head[16:].mean(),'feedback',fb[16:].mean())
        print('per-input hindsight min (infeasible)',np.minimum(fb[16:],head[16:]).mean())
        print('vertex test positives',sum(r>1e-5 for d,r in a[16:]),'wins vs fixed',sum(fb[16:]<fixed[16:]-1e-10))
        print('fit and replay time for 80 instances',round(perf_counter()-t,3))
    batch=list(map(json.loads,(root/'batch.jsonl').read_text().splitlines()))
    assert batch[0][:2]==['dev_sum',0]
    b=batch[1:]
    assert {(k,i) for k,i,*_ in b}=={('test_'+k,i) for k in ('sum','minimum') for i in range(8)} and len(b)==16
    print('paired timings, milliseconds. Absolute discrepancies use the same prompt.')
    t={};dw=[];du=[]
    for k,i,w,rec in b:
        dw.append(np.max(abs(np.array(w)-rows[k,i]['w'])))
        du.append(np.max(abs(np.array(rec['full'][4])-rows[k,i]['u'])))
        w=np.array(w)
        for name,(total,post,fit_sec,z,obs) in rec.items():
            assert 0<=fit_sec<=post<=total and 0<=z<=1
            assert sum(x is not None for x in obs)==3+(name=='full')
            u=np.array([0 if x is None else x for x in obs])
            if name in ('fixed','feedback'):
                law=evaluate(fit(w,name=='feedback'),u)
            else:law=policies(w,u)[name]
            assert any((j==-1 or obs[j] is None) and abs(z-value)<1e-6 for p,value,j in law)
    print('serial vs batch max w and full u',max(dw),max(du))
    for name in b[0][3]:
        tm=np.array([r[name][:3] for k,i,w,r in b])*1000
        t[name]=tm
        discrepancy=[abs(u-v) for k,i,w,r in b for u,v in zip(r[name][4],r['full'][4]) if u is not None]
        print(name,'mean total, post-root, fit',np.round(tm.mean(0),3),
              'max branch difference vs batch full',round(max(discrepancy),7))
    for name in ['fixed','full','head']:
        diff=t['feedback']-t[name]
        print('feedback minus',name,'mean, median ms',np.round(diff[:,:2].mean(0),3),
              np.round(np.median(diff[:,:2],0),3),'faster total/post',np.sum(diff[:,:2]<0,0))
if __name__=='__main__':run()
