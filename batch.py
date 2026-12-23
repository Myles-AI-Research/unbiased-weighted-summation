"""Paired CPU timing. Local model only, no generated text or model weights saved."""
from probe import tasks,ll,sys,json,Path,np,clock
from design import fit, pairs
from llama_cpp._internals import LlamaContext
import contextlib
rng=np.random.default_rng(57)
def run(path,limit):
    import analyze
    model=ll.Llama(model_path=str(path),n_threads=2,n_threads_batch=2,n_ctx=1024,n_batch=192,
                   logits_all=False,n_gpu_layers=0,verbose=False,seed=156)
    model.context_params.n_seq_max=4
    model.context_params.kv_unified=True
    ctx=model._stack.enter_context(contextlib.closing(LlamaContext(model=model._model,params=model.context_params,verbose=False)))
    batch=model._batch
    def tokens(s):
        return model.tokenize(s.encode(),add_bos=False,special=True)
    def token(c):
        v=tokens(c);assert len(v)==1
        return v[0]
    def row(i,ids):
        r=ctx.get_logits_ith(i)
        z=np.array([r[j] for j in ids])
        v=np.exp(z-z.max())
        return v/v.sum()
    yn=list(map(token,'YN'))
    for i,task,y,stem,letters,meaning in tasks():
        if task.startswith('dev') and (i!=0 or task!='dev_sum'):continue
        if i>=limit:continue
        branches=list(map(token,letters))
        rec={}
        for method in rng.permutation(['fixed','feedback','head','top','pivotal','full','cache']):
            start=clock()
            prompt=tokens("<|im_start|>user\n"+stem+"先写"+meaning+"，再写一个字母表示判断，中间不要空格。<|im_end|>\n<|im_start|>assistant\n")
            ctx.kv_cache_clear()
            batch.set_batch(prompt,0,False)
            ctx.decode(batch)
            w=row(-1,branches)
            t=clock()
            u=np.full(4,np.nan)
            def query(js):
                batch.reset()
                for k,j in enumerate(js):
                    assert np.isnan(u[j])
                    if j:ctx.kv_cache_seq_cp(0,int(j),0,len(prompt))
                    batch.add_sequence([branches[j]],int(j),True)
                    batch.batch.pos[k]=len(prompt)
                ctx.decode(batch)
                for k,j in enumerate(js):u[j]=row(k,yn)[0]
            rank=np.argsort(-w)
            fit_time=0.
            if method in ['fixed','feedback']:
                d=fit(w,method=='feedback')
                fit_time=clock()-t
                if method=='feedback':
                    flow=d['flow'].clip(min=0)
                    mass=flow[:,0].sum(1)
                    a=rng.choice(6,p=mass/mass.sum())
                    k,l=pairs[a]
                    query([k,l])
                    diff=u[k]+u[l]-2*u[k]*u[l]
                    pi=(1-diff)*flow[a,0]+diff*flow[a,1]
                    j=rng.choice(sorted(set(range(4))-{k,l}),p=pi/pi.sum())
                    query([next(iter(set(range(4))-{k,l,j}))])
                else:
                    pi=d['p'][0].clip(min=0)
                    j=rng.choice(4,p=pi/pi.sum())
                    query([k for k in range(4) if k!=j])
                from design import X
                keep=[k for k in range(4) if k!=j]
                mask=X[:,j]==0
                coeff=np.prod(np.where(X[mask][:,keep],u[keep],1-u[keep]),axis=1)
                value=(coeff@d['u'][mask,j])/(coeff@d['p'][mask,j])
            elif method=='cache':
                from analyze import cached
                js=rng.choice(4,size=3,p=w,replace=False)
                query(js)
                j=next(iter(set(range(4))-set(js)))
                value=cached(w,u)[j][1]
            elif method=='head':
                k,l,a,b=rank
                j=rng.choice([a,b],p=w[rank[2:]]/w[rank[2:]].sum())
                query([k,l,j])
                value=w[k]*u[k]+w[l]*u[l]+(w[a]+w[b])*u[j]
            elif method=='pivotal':
                from analyze import pivotal
                omit=pivotal(w,np.zeros(4))
                p=[x[0] for x in omit]
                j=rng.choice([x[2] for x in omit],p=p/np.sum(p))
                js=[k for k in range(4) if k!=j]
                query(js)
                t0=min(sum(sorted(w)[:k+1])/k for k in range(1,4) if sum(sorted(w)[:k+1])/k>=sorted(w)[k])
                value=np.maximum(w[js],t0)@u[js]
            else:
                js=rank[:4 if method=='full' else 3]
                query(js)
                value=(w[js]@u[js])/w[js].sum()
            end=clock()
            assert np.isfinite(value) and -.00001<=value<=1.00001,(task,i,method,value)
            rec[method]=[end-start,end-t,fit_time,float(value),[None if np.isnan(x) else float(x) for x in u]]
        print(json.dumps([task,i,w.tolist(),rec]),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 8)
