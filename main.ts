import{readdirSync as ls,readFileSync as read,mkdirSync as mkdir,writeFileSync as write}from'node:fs'

const [V,N,D,R,A,U,C]=['#VALUE!','#NUM!','#DIV/0!','#REF!','#N/A','#NAME?','#CIRC!'].map(Symbol)
const T=x=>typeof x
const E=x=>T(x)==='symbol'
const S='string',B='boolean',F='number',tf={TRUE:true,FALSE:false}
const num=x=>{
 if(x===null)return 0
 if(T(x)===B)return +x
 if(T(x)!==S)return x
 const m=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i.exec(x)
 return m?+m[1]/(m[2]?100:1):V
}
const txt=x=>x===null?'':T(x)===F?String(+x.toPrecision(15)):T(x)===B?String(x).toUpperCase():x
const bool=x=>x===null?false:T(x)===F?x!==0:T(x)===S?tf[x.toUpperCase()]??V:x
const rank=x=>T(x)===F?0:T(x)===S?1:2
function cmp(x,y){
 x??=[0,'',false][rank(y)]
 y??=[0,'',false][rank(x)]
 const a=rank(x),b=rank(y)
 if(a!==b)return Math.sign(a-b)
 if(a===1){x=x.toLowerCase();y=y.toLowerCase()}
 return x<y?-1:x>y?1:0
}
const key=(c,r)=>r*32+c
const point=s=>[s.charCodeAt(0)-64,+s.slice(1)]
const ops=[['=','<>','<','>','<=','>='],['&'],['+','-'],['*','/'],['^']]
function parse(s){
 const re=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/gy
 const ts=[...s.trim().matchAll(re)]
 let i=0
 const op=()=>ts[i]?.[5]
 function atom(){
  if(op()==='+'||op()==='-')return [ts[i++][5]==='+'?'p':'n',atom()]
  const [,n,t,r,w,p]=ts[i++]
  if(n)return ['l',+n]
  if(t)return ['l',t.slice(1,-1).replaceAll('""','"')]
  if(r){
   const [a,b]=r.replaceAll('$','').split(':').map(point)
   if(!b)return ['r',[...a,...a]]
   return ['q',[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]]
  }
  if(p==='('){const a=expr();i++;return a}
  const name=w.toUpperCase()
  if(op()==='('){
   i++
   const args=[]
   if(op()!==')')do{args.push(expr())}while(op()===','&&++i)
   i++
   return ['f',name,args]
  }
  return ['l',tf[name]??U]
 }
 function expr(level=0){
  if(level===5){
   let a=atom()
   while(op()==='%'){i++;a=['%',a]}
   return a
  }
  let a=expr(level+1)
  while(ops[level].includes(op()))a=[ts[i++][5],a,expr(level+1)]
  return a
 }
 return expr()
}
const box=a=>a[0]==='r'||a[0]==='q'?a[1]:null
function* ids([c,r,d,s]){
 for(let y=r;y<=s;y++)for(let x=c;x<=d;x++)yield key(x,y)
}
const floor=Math.floor
const bad=n=>n<61||n>2958465
function date(y,m,d){
 if(y<1900||y>9999)return N
 const months=y*12+(m-1)
 y=floor(months/12)
 m=months-y*12+1
 y-=+(m<=2)
 const era=floor(y/400),a=y-era*400
 const z=era*146097+(a*365+floor(a/4)-floor(a/100)+floor((153*(m+(m>2?-3:9))+2)/5))-719468+(d-1)+25569
 return bad(z)?N:z
}
const arity={IF:23,INDEX:23,VLOOKUP:34,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11}
function book(s){
const vs=new Map,as=new Map,rs=[],ds=new Map
for(const l of s.split('\n'))if(l){
 const i=l.indexOf('\t'),r=l.slice(0,i),x=l.slice(i+1),k=key(...point(r))
 if(x[0]==='='){rs.push([r,k]);vs.delete(k);as.set(k,parse(x.slice(1)))}
 else{as.delete(k);vs.set(k,x[0]==="'"?x.slice(1):x==='TRUE'?true:x==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(x)?+x:x)}
}
function link(a,d){
 const q=box(a)
 if(q){for(const k of ids(q))if(as.has(k))d.add(k)}
 else for(const n of a)if(Array.isArray(n))link(n,d)
}
for(const [k,a] of as){const d=new Set;link(a,d);ds.set(k,d)}
for(const r of as.keys()){
 const s=new Set
 function reach(k){
  if(s.has(k))return false
  s.add(k)
  for(const n of ds.get(k))if(n===r||reach(n))return true
  return false
 }
 if(reach(r))vs.set(r,C)
}
function get(k){
 if(!vs.has(k)&&as.has(k))vs.set(k,ev(as.get(k))??0)
 return vs.get(k)??null
}
const vals=q=>Array.from(ids(q),get)
const int=a=>{const x=num(ev(a));return E(x)?x:Math.trunc(x)}
function call(f,args){
const n=args.length,[a,b,c,d]=args,j=arity[f]
if(j&&(n<floor(j/10)||n>j%10))return V
switch(f){
case 'SUM':case 'AVERAGE':case 'MIN':case 'MAX':case 'COUNT':case 'CONCAT':{
 let n=0,s=0,m=0,t=''
 const co=f==='COUNT',ca=f==='CONCAT'
 for(const a of args){
  const q=box(a)
  for(let x of q?vals(q):[ev(a)]){
   if(ca){if(E(x))return x;t+=txt(x);continue}
   if(!q&&(!co||x!==null))x=num(x)
   if(E(x)&&!co)return x
   if(T(x)!==F)continue
   if(!n||(f==='MIN'?x<m:x>m))m=x
   n++
   s+=x
  }
 }
 return co?n:ca?t:f[0]==='M'?m:f==='SUM'?fin(s):n?fin(s/n):D
}
case 'IF':{
 const x=bool(ev(a))
 return E(x)?x:x?ev(b):n===3?ev(c):false
}
case 'INDEX':{
 const q=box(a)
 if(!q)return V
 const [x,y,u,v]=q
 let r=int(b),l=1
 if(E(r))return r
 if(n===3)l=int(c)
 else if(y===v&&u>x){l=r;r=1}
 if(E(l))return l
 return r<1||l<1?V:r>v-y+1||l>u-x+1?R:get(key(x+l-1,y+r-1))
}
case 'MATCH':case 'VLOOKUP':{
 const x=ev(a),q=box(b),v=f[0]==='V'
 if(E(x))return x
 if(x===null)return A
 if(!q)return V
 const [l,r,h,z]=q,k=v?int(c):1
 if(E(k))return k
 let t=v?n===4?bool(ev(d)):1:n===3?int(c):1
 if(E(t))return t
 t=Math.sign(t)
 if(k<1)return V
 if(k>h-l+1)return R
 if(!v&&l!==h&&r!==z)return A
 const xs=vals(v?[l,r,l,z]:q)
 let p=-1
 for(let i=0;i<xs.length;i++){
  const y=xs[i]
  if(y===null||T(y)!==T(x))continue
  const o=cmp(y,x)
  if(t===0){if(o===0){p=i;break}}
  else if(t===1?o<=0:o>=0)p=i
  else break
 }
 return p<0?A:v?get(key(l+k-1,r+p)):p+1
}
case 'LEFT':case 'RIGHT':case 'LEN':{
 const x=txt(ev(a))
 if(E(x))return x
 if(f==='LEN')return x.length
 const j=n===2?int(b):1
 return E(j)?j:j<0?V:f==='LEFT'?x.slice(0,j):j===0?'':x.slice(-j)
}
case 'DATE':{
 const x=[]
 for(const a of args){const v=int(a);if(E(v))return v;x.push(v)}
 return date(...x)
}
case 'YEAR':case 'MONTH':case 'DAY':{
 const x=num(ev(a))
 if(E(x))return x
 const j=floor(x)
 if(bad(j))return N
 const d=new Date((j-25569)*86400000)
 return f==='YEAR'?d.getUTCFullYear():f==='MONTH'?d.getUTCMonth()+1:d.getUTCDate()
}
default:return U
}
}
function ev([o,a,b]){
switch(o){
case 'l':return a
case 'r':return get(key(a[0],a[1]))
case 'q':return V
case 'f':return call(a,b)
}
let x=ev(a)
if(o==='p'||E(x))return x
const i=ops[0].indexOf(o)
if(i>=0){
 const y=ev(b)
 if(E(y))return y
 const c=cmp(x,y)
 return [c===0,c!==0,c<0,c>0,c<=0,c>=0][i]
}
const cv=o==='&'?txt:num
x=cv(x)
if(E(x))return x
if(o==='n')return x===0?0:-x
if(o==='%')return x/100
const y=cv(ev(b))
if(E(y))return y
if(o==='&')return x+y
if(o==='/'&&y===0)return D
if(o==='^'&&x===0){if(y===0)return N;if(y<0)return D}
return fin(o==='+'?x+y:o==='-'?x-y:o==='*'?x*y:o==='/'?x/y:Math.pow(x,y))
}
return rs.map(([r,k])=>{
 const x=get(k)
 return r+'\t'+(E(x)?x.description:T(x)===S?JSON.stringify(x):T(x)===B?txt(x):x??0)+'\n'
}).join('')
}
const fin=x=>Number.isFinite(x)?x:N
const input=process.env.MAKEFUN_INPUT_DIR||'/input',output=process.env.MAKEFUN_OUTPUT_DIR||'/output'
for(const id of ls(input))if(/^i0(0[1-9]|10)$/.test(id)){
 const dir=output+'/'+id
 mkdir(dir,{recursive:true})
 write(dir+'/values.txt',book(read(input+'/'+id+'/workbook.txt','utf8')))
}
