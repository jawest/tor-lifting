function q(alt, d,n,p,writeEdges=false){
const M=2**d*(n-1)+1, mod=i=>(i%p+p)%p, C=(x=0,i=0)=>Array.from({length:M},(_,j)=>j===i?mod(x):0), Z=C(), I=C(1);
const plus=(a,b)=>a.map((x,i)=>mod(x+b[i])), minus=(a,b)=>a.map((x,i)=>mod(x-b[i]));
const times=(a,b)=>{let r=C();for(let i=0;i<M;i++)if(a[i])for(let j=0;j<M-i;j++)if(b[j])r[i+j]=mod(r[i+j]+a[i]*b[j]);return r};
const X=(a,b)=>[0,1,2].map(i=>minus(times(a[(i+1)%3],b[(i+2)%3]),times(a[(i+2)%3],b[(i+1)%3])));
const dot=(a,b)=>a.map((x,i)=>times(x,b[i])).reduce(plus),v=a=>a.findIndex(x=>x!==0);
let points={O:[Z,Z,I],U:[I,Z,Z],V:[Z,I,Z],J:[I,I,I]},lines={},E=[];
function cross(dict1,dict2,o,a,b,isJoin){dict1[o]=X(dict2[a],dict2[b]);if(!dict1[o].some(x=>x[0]))throw new Error("nonprimitive "+o);E.push(isJoin?[o,a]:[a,o],isJoin?[o,b]:[b,o]);return o}
const j=(...a)=>cross(lines,points,...a,true),m=(...a)=>cross(points,lines,...a,false);
j("lx","O","U");j("ly","O","V");j("li","U","V");j("oneX","J","V");j("oneY","J","U");m("P","lx","oneX");m("Q","ly","oneY");j("pq","P","Q");m("D","pq","li");
points.x0=[C(1,n-1),Z,I];E.push(["lx","x0"]);let curr="x0", axis=0;
for(let r=1;r<=d;r++){
const side=["lx","ly"][axis],other=["ly","lx"][axis],along=["U","V"][axis],across=["V","U"][axis],unit=["oneX","oneY"][axis];
const a=j("a"+r,curr,"D"),b=m("b"+r,a,other),c=j("c"+r,b,along),e=m("e"+r,c,unit),f=j("f"+r,"O",e),h=j("h"+r,curr,across),B=m("B"+r,f,h);
if(r===d)E.push([side,B]);else{
const l=j("l"+r,B,along),x=m("x"+r,l,other);
if(alt){curr=x;axis=1-axis;}else{const g=j("g"+r,x,"D");curr=m("xx"+r,g,side);}
}
}
const raw=E.map(([l,x])=>v(dot(lines[l],points[x])));
const res=[alt,d,n,p,Object.keys(points).length,Object.keys(lines).length,E.length,raw.at(-1),raw.filter(v=>v!==-1).length];
if(res.at(-2)!==M-1||res.at(-1)!==1||new Set(E.map(x=>x.join("/"))).size!==E.length)throw Error(JSON.stringify({res,errors:E.filter((_,i)=>raw[i]!==-1)}));
const t=C(1,n), t2=C(2,n),u=plus(I,t);
for(const b of Object.values(points)){b[0]=plus(b[0],times(t,b[1]));b[2]=plus(b[2],times(t2,b[0]));for(let i=0;i<3;i++)b[i]=times(u,b[i]);}
for(const a of Object.values(lines)){a[1]=minus(a[1],times(t,a[0]));a[0]=minus(a[0],times(t2,a[2]));for(let i=0;i<3;i++)a[i]=times(u,a[i]);}
if(E.map(([l,x])=>v(dot(lines[l],points[x]))).join()!==raw.join())throw Error("moving frame");
if(writeEdges) return E;
return res;
}
if (process.argv.includes('--edges')) {
  console.log('outgoing_line,incoming_point');
  for (const [l,x] of q(true,2,3,2,true)) console.log(l+','+x);
} else {
  let total=0;
  for (const alt of [false,true]) for(const d of [1,2,3,4]) for(const n of [2,3,4]) for(const p of [2,3,5,7]) {
    const r=q(alt,d,n,p);
    const want=alt?[4*d+7,5*d+5,18*d+16]:[5*d+6,6*d+4,22*d+12];
    if (String(r.slice(4,7))!==String(want)) throw Error('graph count '+r);
    total++;
  }
  console.log('Passed '+total+' exact truncated-ring checks, including moving frames.');
  console.log('Alternating two-round F2, N=3 [columns,rows,edges,last,nonzero]: '+q(true,2,3,2).slice(4));
}
