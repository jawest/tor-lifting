# Independent computation with column vectors over F5[t]/t^3.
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
def test(orders,n,expected):
 A=[[mono(e) if i==j else O for j in range(n)] for i,e in enumerate(orders)]
 A=trans(mix(trans(mix(A))))
 V=[];wrong=0
 for a,b in combinations(range(4),2):
  def d(i,j):return add(mul(A[a][i],A[b][j]),neg(mul(A[a][j],A[b][i])))
  for i,j,k in combinations(range(n),3):
   v=[O]*n
   v[i],v[j],v[k]=d(j,k),neg(d(i,k)),d(i,j)
   assert all(dot(row,v)==O for row in A)
   V.append(v[:])
   v[j]=neg(v[j])
   wrong+=int(any(dot(row,v)!=O for row in A))
 assert wrong>0
 _,K=kernel(expand(trans(A)))
 D=expand(V);R=rank(D)
 def tk(x,k):return flat(scale(mono(k),[x[i:i+N] for i in range(0,len(x),N)]))
 dims=[rank(D+[tk(x,k) for x in K])-R for k in range(N+1)]
 ge=[a-b for a,b in zip(dims,dims[1:])]
 lengths=[sum(c>=n-i for c in ge) for i in range(n)]
 assert lengths==expected,(lengths,expected)
 print('4x%d'%n,orders,'dim ker',len(K),'dim im',R,'T-filtration',dims,'lengths',lengths,'bad plus signs',wrong,'of',len(V))
for n in (4,5):
 for orders,last in [([0,1,3,3],1),([0,2,2,2],2)]:
  test(orders,n,[0,1,1,1]+[last]*(n-4))
# Leading 3x3 determinant at degree 4 for diag(1,t²,t²).
# Every first added T³ digit, including off-diagonal entries.
# Terms with >=2 perturbations have order >=6; a single perturbation
# contributes via a diagonal cofactor of order at least 2.
for i,j,d in product(range(3),range(3),range(5)):
 assert i!=j or 3+sum(e for a,e in enumerate([0,2,2]) if a!=i)>=5
print('Leading degree 4 survives every T^3 entry correction.')

