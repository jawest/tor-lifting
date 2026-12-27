# D5. Independent linear algebra in F5[T]/T^10, without the loop formula.
p=5
n=10
o=(0,)*n
def t(i): return tuple(int(j==i) for j in range(n))
e=t(0)
def add(*v):return tuple(sum(a)%p for a in zip(*v))
def neg(a):return tuple((-v)%p for v in a)
def mul(x,y):
 return tuple(sum(x[k]*y[j-k] for k in range(j+1))%p for j in range(n))
def div(x,i,l):
 assert not any(x[:i])
 return x[i:i+l]+(0,)*(n-l)
def basis(d,k=1):
 return [tuple(t(j) if r==i else o for r in range(d)) for i in range(d) for j in range(k)]
def rank(vs):
 piv={}
 for v in vs:
  v=list(sum(v,()))
  for i in range(len(v)):
   if v[i]:
    if i in piv:v=[(a-v[i]*b)%p for a,b in zip(v,piv[i])]
    else:
     piv[i]=[(x*pow(v[i],-1,p))%p for x in v]
     break
 return len(piv)
def lin(M,v):
 return tuple(add(*(mul(x,y) for x,y in zip(r,v))) for r in zip(*M))
def sub(v,w):return tuple(add(a,neg(b)) for a,b in zip(v,w))
def divide(v,i,l):return tuple(div(a,i,l) for a in v)
def tr(v):return divide(v,0,2)
for c in [0,1,2,3,4]:
 x,y,z=t(9),add(t(6),*(t(8) for _ in range(c))),t(4)
 def diff(v,sg):
  a,b=v[:2]
  if len(v)==2:D=(o,mul(z,a))
  else:
   l,r=v[2:]
   # u=z, z*y=0
   D=(neg(mul(t(8),b)),mul(t(8),a),add(mul(y,a),mul(t(8),r)),add(mul(y,b),neg(mul(t(8),l))))
  return tuple(add(mul(x,k),m if sg==1 else neg(m)) for k,m in zip(v,D))
 def f(v):
  a,b=v
  return neg(mul(y,b)),o,neg(a),mul(z,b)
 def g(w):
  a,b,l,r=w
  return add(mul(z,b),neg(mul(y,l))),neg(a)
 def tau(w):
  a,b,l,r=w
  return neg(mul(z,l)),mul(z,r),neg(a),b
 # cycle graph solve by canceling z or y in the bottom rows
 def iz(b):return (mul(t(5),b),b)
 def mz(v):
  l,r=v
  inv=add(e,*(neg(t(2)) for _ in range(c)),*(t(4) for _ in range(c*c)),*(neg(t(6)) for _ in range(c**3)))
  return (mul(inv,add(mul(t(3),l),neg(mul(t(2),r)))),mul(inv,add(mul(t(3),r),mul(t(2),l))),l,r)
 def lift(v):
  d=len(v)//2
  w=iz(v[1]) if d==1 else mz(v[2:])
  return tuple(add(a,mul(t(6 if d==1 else 4),b)) for a,b in zip(w[:d],v[:d]))+v[d:]
 def read(v):
  d=len(v)//2
  w=iz(v[1]) if d==1 else mz(v[2:])
  return divide(sub(v[:d],w[:d]),6 if d==1 else 4,4 if d==1 else 6)+divide(v[d:],0,4 if d==1 else 6)
 for d,k in [(2,4),(4,6)]:
  raw=basis(d,n)
  image=[diff(v,1) for v in raw]
  cys=[lift(v) for v in basis(d,k)]
  assert all(diff(v,-1)==(o,)*d and read(v)==(o,)*d for v in image)
  assert all(diff(v,-1)==(o,)*d for v in cys)
  assert rank(image+cys)==rank(image)+d*k==d*n-rank([diff(v,-1) for v in raw])
  assert [read(v) for v in cys]==basis(d,k)
 F=[divide(read(f(lift(v))),4,2) for v in basis(2)]
 G=[divide(read(g(lift(v))),2,2) for v in basis(4)]
 T=[divide(read(tau(lift(v))),2,4) for v in basis(4)]
 assert [tr(lin(G,v)) for v in F]==basis(2)
 # Build a GL4 change with first two columns F and last two in ker G mod T^2.
 extra=[tr(sub(v,lin(F,lin(G,v)))) for v in basis(4)]
 B=F+[extra[0],extra[2]]
 assert rank([divide(v,0,1) for v in B])==4
 assert [tr(lin(G,v)) for v in B]==basis(2)+[(o,o)]*2
 loop=[tr(lin(G,lin(T,v))) for v in F]
 assert loop==[(t(1),o),(add(e,*(neg(e) for _ in range(2*c))),neg(t(1)))]
 print('D5 c=',c,'H1=4^2,6^4; pair=[I;0],[I,0] after division. Loop top-right=',loop[1][0][:2],'arc?',loop[1][0][0]==0)

