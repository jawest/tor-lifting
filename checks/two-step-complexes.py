"""Direct checks in F2[T]/T^M. No row normalization, no Lean computation."""
from itertools import product
from collections import Counter

def mul(x,y):
    s=0
    while x:
        if x&1:s^=y
        x>>=1
        y<<=1
    return s
def prod(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return mul(a,e)^mul(b,g),mul(a,f)^mul(b,h),mul(c,e)^mul(d,g),mul(c,f)^mul(d,h)
def truncate(A,N):
    return tuple(t&((1<<N)-1) for t in A)
def plus(A,B):
    return tuple(x^y for x,y in zip(A,B))
def all_jets(M,N=2):
    elems=range(1<<M)
    mm=[[mul(i,j)&((1<<M)-1) for j in elems] for i in elems]
    answer=set()
    # enumerate every A; build the possible B by two independent kernel columns
    for a,b,c,d in product(elems,repeat=4):
        ra,rb,rc,rd=mm[a],mm[b],mm[c],mm[d]
        cols={(i&3,j&3) for i in elems for j in elems if ra[i]==rb[j] and rc[i]==rd[j]}
        A=truncate((a,b,c,d),N)
        answer.update((A,(i,j,k,l)) for (i,k),(j,l) in product(cols,repeat=2))
    return answer

def obstruction(A,B):
    e=tuple(i>>2 for i in prod(A,B))
    spans={(0,0,0,0)}
    for left in range(2):
        for j in range(4):
            for c in [1,2]:
                H=tuple(c if i==j else 0 for i in range(4))
                v=truncate(prod(A,H) if left else prod(H,B),2)
                spans|={plus(u,v) for u in spans}
    return 4 if e in spans else 3 if any(not any(x&1 for x in plus(e,u)) for u in spans) else 2

two=all_jets(2)
three=all_jets(3)
four=all_jets(4)
pred={j:obstruction(*j) for j in two}
assert three=={j for j in two if pred[j]>=3}
assert four=={j for j in two if pred[j]>=4}
assert three==four
print('F2 complete 2x2, input N2, direct M=2/3/4 counts',len(two),len(three),len(four))
print('direct enumeration agrees with depth for every jet')

def tails(C,d):
    return (tuple(c+(h<<4) for c,h in zip(C,H)) for H in product(range(1<<d),repeat=len(C)))
A=(4,0,0,0)
for e in (0,1,2):
    B=((4<<e)&15,0,4,0)
    Bprime=list(tails(B,2))
    H=Counter()
    for C in tails(A,2):
        for D in Bprime:
            v=0
            for x in prod(C,D):v|=x&63
            H[(v&-v).bit_length()-1 if v else 6]+=1
    assert max(H)==4+e
    print('N4 pivot orders (2,4) twice, e',e,'raw valuations capped at 6',sorted(H.items()))
def row(A,B):
    a,b,c=A
    d,e,f,g,h,i=B
    return mul(a,d)^mul(b,f)^mul(c,h),mul(a,e)^mul(b,g)^mul(c,i)
A=(8,8,4)
B=(2,0,4,8,4,0)
assert row(A,B)==(32,64)
assert all(any(truncate(row(C,B),7)) for C in tails(A,3))
assert all(any(truncate(row(A,D),6)) for D in tails(B,2))
assert row((24,8,4),(2,0,4,8,4,16))==(0,0)
print('joint correction gives exact zero, no one-sided precision 7 with B fixed or 6 with A fixed')

