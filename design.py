"""Small decision trees. Every row of P, U and V is indexed by the missing entry and visible bits."""
from itertools import combinations, product
import numpy as np
import scipy.sparse as sp
import clarabel as cl

J=range(4)
X=np.array(list(product(range(2),repeat=4)))
pairs=list(combinations(J,2))
def fit(w,adaptive=True):
    w=np.asarray(w,dtype=float)
    # The first pair has a value-independent law after complement symmetrization.
    # 6 pairs x 2 relations x 2 choices for the third query.
    n=24+32*3+1
    E=np.eye(n)
    flow=E[:24].reshape(6,2,2,n)
    P,U,V=E[24:-1].reshape(3,32,n)
    obj=E[-1]
    eq=[]; le=[]; cone=[]
    def key(x,j):
        return j*8+int(np.delete(x,j)@[4,2,1])
    eq.append((flow[:,0].sum((0,1)),1))
    for a in flow:
        eq.append((a[0].sum(0)-a[1].sum(0),0))
        if not adaptive:
            eq.append((a[0,0]-a[1,0],0))
    for x in X:
        indices=[key(x,j) for j in J]
        theta=x@w
        eq.append((U[indices].sum(0),theta))
        le.append((V[indices].sum(0)-obj,theta**2))
        for j in J:
            if x[j]:continue
            vec=P[key(x,j)].copy()
            for i,(k,l) in enumerate(pairs):
                if j in (k,l):continue
                vec-=flow[i,x[k]^x[l],sorted(set(J)-{k,l}).index(j)]
            eq.append((vec,0))
    for v in flow.reshape(-1,n):le.append((-v,0))
    for p,u,v in zip(P,U,V):
        le.extend([(-u,0),(u-p,0)])
        cone.extend([(-p-v,0),(-2*u,0),(v-p,0)])
    A,b=zip(*(eq+le+cone))
    K=[cl.ZeroConeT(len(eq)),cl.NonnegativeConeT(len(le))]+[cl.SecondOrderConeT(3) for _ in P]
    settings=cl.DefaultSettings()
    settings.verbose=False
    settings.max_threads=1
    settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=2e-10
    sol=cl.DefaultSolver(sp.csc_matrix((n,n)),obj,sp.csc_matrix(np.array(A)),np.array(b),K,settings).solve()
    assert str(sol.status) in ['Solved','AlmostSolved'],sol.status
    z=np.array(sol.x)
    out=np.array([[key(x,j) for j in J] for x in X])
    p=(P@z)[out]; u=(U@z)[out]
    assert p.min()>-2e-8 and (u-p).max()<2e-8 and u.min()>-2e-8
    assert np.max(abs(p.sum(1)-1))<2e-8 and np.max(abs(u.sum(1)-X@w))<2e-8
    nu=np.array(sol.z)[1+(1+int(not adaptive))*6:len(eq)]
    nu=nu[np.cumsum([0]+[1+sum(x==0) for x in X[:-1]])]
    lam=np.array(sol.z)[len(eq):len(eq)+16]
    return dict(nu=nu,lam=lam,risk=sol.obj_val,dual=sol.obj_val_dual,flow=flow@z,p=p,u=u)

def evaluate(d,observed):
    # Compute the conditional mean on each possible terminal set.
    # For replay only, one computes all four alternatives. A live run needs one.
    result=[]
    for j in J:
        keep=[k for k in J if k!=j]
        mask=(X[:,j]==0)
        coeff=np.prod(np.where(X[mask][:,keep],observed[keep],1-observed[keep]),axis=1)
        p=coeff@d["p"][mask,j]; u=coeff@d["u"][mask,j]
        if p>1e-12:result.append((p,np.clip(u/p,0.,1.),j))
    return result

def sample(d,read,rng):
    # Executable policy with an oracle that only returns a queried coordinate.
    law=d["flow"].clip(min=0)
    mass=law[:,0].sum(1)
    i=rng.choice(6,p=mass/mass.sum())
    k,l=pairs[i]
    u=np.full(4,np.nan)
    u[k],u[l]=read(k),read(l)
    diff=u[k]+u[l]-2*u[k]*u[l]
    prob=(1-diff)*law[i,0]+diff*law[i,1]
    j=rng.choice(sorted(set(J)-{k,l}),p=prob/prob.sum())
    rem=next(iter(set(J)-{j,k,l}))
    u[rem]=read(rem)
    keep=[k for k in J if k!=j]
    mask=X[:,j]==0
    coeff=np.prod(np.where(X[mask][:,keep],u[keep],1-u[keep]),axis=1)
    return np.clip((coeff@d["u"][mask,j])/(coeff@d["p"][mask,j]),0.,1.)

if __name__=="__main__":
    w=np.array([1,1,2,2])/6
    for a in (False,True):
        d=fit(w,a)
        print("adaptive",a,"primal",d["risk"],"dual",d["dual"])
        lo,hi=(.02014555,.02014574) if a else (.020221,.02022102)
        assert lo<d["dual"]<=d["risk"]+1e-9<hi
        rng=np.random.default_rng(245)
        for _ in range(100):
            u=rng.random(4)
            seen=set()
            def read(i):
                assert i not in seen
                seen.add(i)
                return u[i]
            z=sample(d,read,rng)
            assert len(seen)==3
            law=evaluate(d,u)
            assert any(abs(x-z)<1e-10 and j not in seen for p,x,j in law)
            assert abs(sum(p*x for p,x,j in law)-w@u)<1e-7
