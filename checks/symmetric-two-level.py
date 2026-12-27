# Independent elimination and all higher-coefficient tests for symmetric jets.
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

def reset(field,level):
 global p,N,O
 p,N=field,level
 O=(0,)*N
def hom(A):
 n=len(A[0]);cols=[]
 for row in A:
  for i,j in combinations(range(n),2):
   c=[O]*n
   c[i],c[j]=row[j],neg(row[i])
   assert all(dot(r,c)==O for r in A)
   cols.append(c)
 _,K=kernel(expand(trans(A)))
 D=expand(cols)
 R=rank(D)
 def tk(x,k):return flat(scale(mono(k),[x[i:i+N] for i in range(0,len(x),N)]))
 dims=[rank(D+[tk(x,k) for x in K])-R for k in range(N+1)]
 ge=[a-b for a,b in zip(dims,dims[1:])]
 lengths=[sum(c>=n-i for c in ge) for i in range(n)]
 return lengths
for level in (2,3):
 reset(2,level)
 for n in (2,3):
  good=[[O]*n for _ in range(n)]
  bad=[[O]*n for _ in range(n)]
  good[0][0]=mono(1)
  bad[0][1]=bad[1][0]=mono(2)
  print("F2 N",N,"size",n,"diagonal",hom(good),"cross",hom(bad))
  assert hom(good)==[1]*n
  assert hom(bad)==([2]*n if N==2 else [1,1]+[2]*(n-2))
  for A in (good,bad):
   assert hom(A)==hom(trans(mix(trans(mix(A)))))
# Modulo T^5 every possible correction to the 3-jet, symmetric or not.
reset(2,5)
counts={}
tail=list(product(range(2),repeat=2))
for a,b,c,d in product(tail,repeat=4):
 delta=add(mul((0,0,0)+a,(0,0,0)+d),neg(mul((0,0,1)+b,(0,0,1)+c)))
 assert delta==mono(4)
 key='symmetric' if b==c else 'nonsymmetric'
 counts[key]=counts.get(key,0)+1
print('Higher corrections, all residuals exactly T^4 mod T^5',counts)
# For every invertible 2 by 2 change over F2[T]/T^3 the hyperbolic jet
# remains non-diagonal. Its leading order 2 persists under congruence.
reset(2,3)
V=list(product(range(2),repeat=3))
cnt=0
for a,b,c,d in product(V,repeat=4):
 det=add(mul(a,d),neg(mul(b,c)))
 if det[0]==0:continue
 cnt+=1
 for x,y in ((a,c),(b,d)):
  assert add(mul(mul(x,y),mono(2)),mul(mul(y,x),mono(2)))==O
 assert mul(mono(2),det)==mono(2)
print('non-diagonal under all',cnt,'invertible congruences')
# In odd characteristic even the failed sign on a simple all-ones rank
# one matrix is detected.
reset(5,3)
ones=[[mono(0)]*2 for i in range(2)]
assert hom(ones)==[0,0]
assert dot(ones[0],ones[0])==(2,0,0)
print('F5 incorrect sign gives 2 rather than 0')

