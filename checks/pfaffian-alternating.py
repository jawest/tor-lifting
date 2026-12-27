# Alternating congruences, recursive Pfaffians, kernel/image over prime fields.
from itertools import combinations,product
p,N=5,3
O=(0,)*N
def mono(i):return tuple(int(j==i) for j in range(N))
def add(x,y):return tuple((a+b)%p for a,b in zip(x,y))
def neg(x):return tuple(-a%p for a in x)
def mul(x,y):return tuple(sum(x[j]*y[i-j] for j in range(i+1))%p for i in range(N))
def dot(x,y):
 a=O
 for u,v in zip(x,y):a=add(a,mul(u,v))
 return a
def scale(x,y):return [mul(x,t) for t in y]
def flat(x):return [v for u in x for v in u]
def trans(A):return list(map(list,zip(*A)))
def mix(A):
 B=[row[:] for row in A]
 for i in range(len(A)):
  j=(i+1)%len(A)
  B[j]=[add(y,mul(x,(1,i%5,2))) for x,y in zip(B[i],B[j])]
 return B
def expand(columns):
 return [flat(scale(mono(i),c)) for c in columns for i in range(N)]
def kernel(cols):
 basis={};kernel=[]
 for i,x in enumerate(cols):
  y=x+[int(i==j) for j in range(len(cols))]
  for j in range(len(x)):
   if not y[j]:continue
   if j not in basis:
    basis[j]=[b*pow(y[j],-1,p)%p for b in y];break
   y=[(a-y[j]*b)%p for a,b in zip(y,basis[j])]
  else:kernel.append(y[len(x):])
 return list(basis.values()),kernel
def rank(cols):return len(kernel(cols)[0])
from itertools import combinations_with_replacement
def pf(A,I):
 if not I:return mono(0)
 x=O
 for j in range(1,len(I)):
  val=mul(A[I[0]][I[j]],pf(A,I[1:j]+I[j+1:]))
  x=add(x,val if j%2 else neg(val))
 return x
def test(r,orders,delta,prt=False):
 n=len(orders)*2+delta
 A=[[O for j in range(n)] for i in range(n)]
 for i,a in enumerate(orders):
  A[2*i][2*i+1]=mono(a)
  A[2*i+1][2*i]=neg(mono(a))
 # A -> L A L^t, using elementary row moves and exactly their transposes.
 A=trans(mix(trans(mix(A))))
 assert all(A[i][i]==O for i in range(n))
 assert all(A[i][j]==neg(A[j][i]) for i in range(n) for j in range(n))
 assert all(pf(A,I)==O for I in combinations(range(n),2*r+2))
 V=[];wrong=0
 for I in combinations(range(n),2*r+1):
  v=[O]*n
  for h,i in enumerate(I):
   val=pf(A,I[:h]+I[h+1:])
   v[i]=neg(val) if h%2 else val
  assert all(dot(row,v)==O for row in A)
  V.append(v[:])
  for i in I[1::2]:v[i]=neg(v[i])
  wrong+=int(any(dot(row,v)!=O for row in A))
 _,K=kernel(expand(trans(A)))
 D=expand(V);R=rank(D)
 def tk(x,k):return flat(scale(mono(k),[x[i:i+N] for i in range(0,len(x),N)]))
 dims=[rank(D+[tk(x,k) for x in K])-R for k in range(N+1)]
 ge=[a-b for a,b in zip(dims,dims[1:])]
 lengths=[sum(c>=n-i for c in ge) for i in range(n)]
 C=min(N,sum(orders[:r]))
 expected=[i+min(N,sum((orders[:j]+orders[j+1:])[:r]))-N for j,i in enumerate(orders) for _ in range(2)]+[C]*delta
 assert lengths==expected,(p,N,r,orders,n,lengths,expected)
 assert (lengths[2*r]==C)==(orders[r]==N)
 assert max(sum(lengths[0:2*r+1:2]),N+lengths[2*r])==sum(orders[:r+1])
 if prt:
  print((p,N,r,n),orders,'ker',len(K),'im',R,'dims',dims,'lengths',lengths,'unsigned failures',wrong)
 return wrong
for p in (2,5):
 hits=trials=0
 for N in (1,2,3):
  O=(0,)*N
  for m,r in [(2,1),(3,1),(3,2)]:
   for orders in combinations_with_replacement(range(N+1),m):
    if sum(orders[:r+1])<N:continue
    for delta in (0,1):
     tests=(m==2 and N==3 and orders in [(1,3),(2,2)])
     hits+=test(r,orders,delta,tests)
     trials+=1
 print('field',p,'profiles and sizes checked',trials,'bad unsigned columns',hits)
 assert (hits>0)==(p!=2)
# Exhaust arbitrary next digits of every independent entry of a rank-two
# locus 4x4 obstruction. The leading Pfaffian coefficient cannot move.
for p in (2,5):
 for a in (1,2):
  N=2*a+1
  O=(0,)*N
  for digits in product(range(p),repeat=6):
   A=[[O]*4 for _ in range(4)]
   for (i,j),digit in zip(combinations(range(4),2),digits):
    A[i][j]=add(mono(a) if i%2==0 and j==i+1 else O,tuple(digit*x for x in mono(a+1)))
   assert pf(A,(0,1,2,3))==mono(2*a)
  print('all',p**6,'next digits at jet length',a+1,'over F',p,'leave coefficient at',2*a,'equal to 1')

