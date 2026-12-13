"""Finite diagnostics for the six- and seven-level tests. No result is read by Lean."""
from itertools import combinations
from collections import deque
from pathlib import Path
import json
import argparse

VALUES = ["k","k^(8/7)","k^(6/5)","k^(5/4)","(k^4/log k)^(1/3)","k^(4/3)","sqrt(k^3/log k)"]


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x,y in edges:
        if not (0 <= x < n and 0 <= y < n and x != y):
            raise ValueError("Expected a simple graph on 0,...,n-1")
        adj[x].add(y)
        adj[y].add(x)
    return adj


def edges(A):
    return [(x,y) for x,s in enumerate(A) for y in sorted(s) if x<y]


def subsets(S):
    S = sorted(S)
    for r in range(1,len(S)+1):
        for t in combinations(S,r):
            yield set(t)


def dense(A):
    for T in subsets(range(len(A))):
        if len(T)<2:
            continue
        deg=[len(A[x]&T) for x in T]
        if sum(deg)+6>=4*len(T) and max(deg)<len(T)-1:
            return False
    return True


def tolls(A):
    H=set()
    for x,s in enumerate(A):
        pairs=[{y,z} for y,z in combinations(s,2) if z in A[y]]
        if pairs and not set.intersection(*pairs):
            H.add(x)
    t=[(x,y) for x,y in edges(A) if x in H and y in H and A[x]&A[y]]
    B={x for x in H if sum(x in e for e in t)>=2}
    return t,[e for e in t if set(e)<=B]


def match(menus):
    owner={}
    def augment(i,seen):
        for token in menus[i]:
            if token in seen:
                continue
            seen.add(token)
            if token not in owner or augment(owner[token],seen):
                owner[token]=i
                return True
        return False
    return all(augment(i,set()) for i in sorted(range(len(menus)),key=lambda i:len(menus[i])))


def move(A,T):
    for B in subsets(T):
        if any(len(A[x]&(T-B))>1 for x in B):
            continue
        internal=[(x,y) for x in B for y in A[x]&B if x<y]
        exits=[(2*x,) for x in B if A[x]&(T-B)]
        for R in [set(),*subsets(B)]:
            if sum(x in R and y in R for x,y in internal)>1:
                continue
            offers=[(-1,) if x in R and y in R else (2*x+(x in R),2*y+(y in R))
                    for x,y in internal]
            if match(exits+offers):
                return B,R
    return None


def peel(A):
    T=set(range(len(A)))
    history=[]
    while T:
        p=move(A,T)
        if p is None:
            break
        B,R=p
        history.append([sorted(B),sorted(R)])
        T-=B
    return sorted(T),history


def forest(A,T):
    T=set(T)
    q=deque(x for x in T if len(A[x]&T)<2)
    while q:
        x=q.popleft()
        if x in T:
            T.remove(x)
            q.extend(y for y in A[x]&T if len(A[y]&T)<2)
    return not T


def crown(A):
    X=set(range(len(A)))
    for Q in [set(),*subsets(X)]:
        if any(len(N&Q)>1 for N in A) or sum(len(A[x]&Q) for x in Q)>2:
            continue
        if forest(A,X-Q):
            return sorted(Q)
    return None


def budget(A):
    masks=[sum(1<<y for y in N) for N in A]
    count=[0]*(1<<len(A))
    for t in range(1,len(count)):
        b=t&-t
        count[t]=count[t-b]+(masks[b.bit_length()-1]&t).bit_count()
    tests=sorted(range(1,len(count)),key=lambda i:count[i]-i.bit_count(),reverse=True)
    for R in range(len(count)):
        for t in tests:
            m,r=t.bit_count(),(t&R).bit_count()
            e,u=count[t],count[t&R]
            if e-u>m or u>max(0,r-1) or e+r+1>2*m:
                break
        else:
            return [i for i in range(len(A)) if R>>i&1]
    return None


def profile(A):
    if forest(A,range(len(A))):
        return {"acyclic":True}
    if len(A)>18:
        raise ValueError("Exponential full search limited to 18 vertices. Use --relay for larger graphs.")
    t,d=tolls(A)
    core,history=peel(A)
    Q=crown(A)
    R=budget(A)
    flags=[dense(A),len(d)<=1,len(t)<=1,not core,Q is not None,R is not None,False]
    j=flags.index(False)
    old=(flags[:1]+flags[2:]).index(False)
    return dict(n=len(A),m=len(edges(A)),tests=flags[:-1],score=old,grade=j,ceiling=VALUES[j],
                toll=t,deep=d,core=core,moves=history,packing=Q,marks=R)


def relay(A):
    # Least fixed point of Sends. For each directed signal keep its first derivation.
    V=set(range(len(A)))
    for a,N in enumerate(A):
        O=V-N-{a}
        arms={z:[(x,u,v) for x in A[z]&N for u,v in combinations(A[x]&N,2)] for z in O}
        H={z for z in O if any(set(p).isdisjoint(q) for p,q in combinations(arms[z],2))}
        src={}
        for z in sorted(H):
            for h in sorted(A[z]&H):
                for w in sorted(A[z]&O-{h}):
                    src[z,w]=[h,z,w]
        queue=deque(src)
        while queue:
            y,z=queue.popleft()
            if z in H:
                return dict(root=a,terminal=z,trace=src[y,z])
            for h in sorted(A[z]&O-{y}):
                if (h,z) in src:
                    return dict(root=a,terminal=z,trace=src[y,z],other=src[h,z])
            if arms[z]:
                for h in sorted(A[z]&H-{y}):
                    for w in sorted(A[z]&O-{y,h}):
                        if (z,w) not in src:
                            src[z,w]=src[y,z]+[w]
                            queue.append((z,w))
    return None


def ladder(n):
    kept=[x for x in range(14*(n+1)+1) if not x or (x-1)%7<=3 or
          ((x-1)//7)%2 or (x-1)//7 in (0,2*n)]
    lab={x:i for i,x in enumerate(kept)}
    E=[]
    for x in kept[1:]:
        i,d=divmod(x-1,7)
        p=1+7*max(0,i+i%2-2) if not d else 1+7*i+(0 if d in (1,4) else 1 if d<4 else 4)
        if p<x:
            E.append((lab[p],lab[x]))
        if d:
            E.append((0,lab[x]))
    return graph(len(kept),E)


def samples():
    def tri(*args):
        return [e for t in args for e in combinations(t,2)]
    def diamond(x):
        return tri((x,x+1,x+2),(x,x+1,x+3))
    def D(x):
        return tri((x,x+1,x+2),(x,x+3,x+4),(x+5,x+6,x+7))+[(x,x+5)]
    yield "square of P6",graph(6,[(x,y) for x,y in combinations(range(6),2) if y-x<=2])
    for m in [6,5,4,3]:
        yield f"loose {m}",graph(2*m+1,tri(*[(2*i,2*i+1,2*i+2) for i in range(m)]))
    yield "cone over P7",graph(8,tri(*[(0,i,i+1) for i in range(1,7)]))
    yield "three-page book",graph(5,tri((0,1,2),(0,1,3),(0,1,4)))
    yield "diamond",graph(4,diamond(0))
    yield "two D8",graph(16,D(0)+D(8))
    yield "three diamonds",graph(12,diamond(0)+diamond(4)+diamond(8)+[(2,4),(3,8)])
    yield "three linked books",graph(11,[(0,i) for i in range(2,11)]+
        [(1,i) for i in (2,3,4)]+[(2+i//2,5+i) for i in range(6)])
    yield "triangle with three attached triangles",graph(9,tri((0,1,2),(0,3,4),(1,5,6),(2,7,8)))
    yield "three poles with extra pages",graph(8,[(i,j) for i in range(3) for j in range(3,8) if j!=5+i])


def batch():
    result={name:profile(A) for name,A in samples()}
    for n in (2,3,5,12,40):
        A=ladder(n)
        result[f"relay {n}"]={"n":len(A),"m":len(edges(A)),"signal":relay(A)}
    return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("graph",nargs="?",help='JSON file with n and edges, vertices numbered from 0')
    cli.add_argument("--relay",action="store_true",help="only search for directed obstructions")
    cli.add_argument("--check",action="store_true",help="compare built-in examples to recorded results")
    args=cli.parse_args()
    if args.graph:
        data=json.loads(Path(args.graph).read_text(encoding="utf8"))
        A=graph(data["n"],data["edges"])
        out=relay(A) if args.relay else profile(A)
    else:
        out=batch()
    data=json.dumps(out,indent=2,sort_keys=True)
    if args.check:
        if data!=(Path(__file__).parent/"verification/examples.json").read_text(encoding="utf8").strip():
            raise SystemExit("Mismatch")
        print("PASS finite examples")
    else:
        print(data)
