import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'fs';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
const V={e:'#VALUE!'},U={e:'#NUM!'},A={e:'#N/A'},D={e:'#DIV/0!'},Y={e:'#REF!'};
const e=v=>typeof v?.e=='string';
let m,u,RS;
const OPS=['=<> < ><= >=','&','+-','*/','^'];
const at=s=>[s.charCodeAt()&31,+s.slice(1)];
const fin=x=>isFinite(x)?x:U;
const NR=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const N=v=>typeof v=='number'?v:v==null?0:e(v)?v:typeof v=='boolean'?v?1:0:(m=NR.exec(v))?+m[1]/(m[2]?100:1):V;
const T=v=>typeof v=='string'?v:v==null?'':e(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':+v.toPrecision(15)+'';
const B=v=>typeof v=='boolean'?v:e(v)?v:v==null?false:typeof v=='number'?v!==0:(u=v.toUpperCase(),{TRUE:true,FALSE:false}[u]??V);
const r=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const z=(v,o)=>v==null?[0,'',false][r(o)]:v;
const R=(a,b)=>{a=z(a,b);b=z(b,a);if(r(a)!==r(b))return r(a)<r(b)?-1:1;if(r(a)===1)a=a.toLowerCase(),b=b.toLowerCase();return a<b?-1:a>b?1:0};
const L=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x==null||e(x)||r(x)!==r(v))continue;const o=R(x,v);if(!t&&!o)return k;if(t){if(o*t>0)break;f=k}}return f};
const D0=-2209161600000;
function parse(src){RS=[];const TOK=/\s*(?:(\d+\.?\d*)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![\w.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y,ts=[];let i=0;while(m=TOK.exec(src))ts.push(m);
const op=v=>ts[i]?.[5]===v;
const prim=()=>{const[,a,b,c,d]=ts[i++];
if(a||b)return[0,a?+a:b.slice(1,-1).replace(/""/g,'"')];
if(c){const[p,q=p]=c.replaceAll('$','').split(':').map(at),n=[1,Math.min(p[0],q[0]),Math.min(p[1],q[1]),Math.max(p[0],q[0]),Math.max(p[1],q[1]),p===q];RS.push(n);return n}
if(d){const w=d.toUpperCase(),a=[];if(!op('('))return[0,{TRUE:true,FALSE:false}[w]??{e:'#NAME?'}];for(i++;!op(')');op(',')&&i++)a.push(ex(0));i++;return[2,w,a]}
const z=ex(0);i++;return z};
const un=()=>{let a=op('-')?[3,'-',[0,0],un(i++)]:op('+')?un(i++):prim();for(;op('%');i++)a=[3,'/',a,[0,100]];return a};
const ex=d=>{let a=d>4?un():ex(d+1);while(d<5&&OPS[d].includes(ts[i]?.[5]))a=[3,ts[i++][5],a,ex(d+1)];return a};
return ex(0)}
function workbook(text){
const cells={},forms=[];
for(const line of text.split('\n').slice(0,-1)){const[ref,s]=line.split('\t'),[c,r]=at(ref),x={c,r,ref};
if(s[0]==='='){x.f=1;x.ast=parse(s.slice(1));x.rs=RS;forms.push(x)}
else x.v=s[0]==="'"?s.slice(1):{TRUE:true,FALSE:false}[s]??(/^-?\d+(\.\d+)?$/.test(s)?+s:s);
cells[r*32+c]=x}
for(const f of forms){const o=[];for(const n of f.rs)for(const x of forms)if(!(x.c<n[1]||x.c>n[3]||x.r<n[2]||x.r>n[4]))o.push(x);f.dp=o}
for(const f of forms){const s=[f],q=[...f.dp];while(q.length){const w=q.pop();if(w===f){f.ci=1;break}if(!s.includes(w)){s.push(w);q.push(...w.dp)}}}
const g=(c,r)=>{const x=cells[r*32+c];return!x?null:!x.f?x.v:x.ci?{e:'#CIRC!'}:x.v??=ev(x.ast)??0};
const cs=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(g(c,r));return o};
const ns=a=>{const o=[];for(const n of a){for(const v of n[0]===1?cs(n):[N(ev(n))]){if(e(v))return v;typeof v=='number'&&o.push(v)}}return o};
const WN=x=>{const v=N(ev(x));return e(v)?v:v-v%1};
const K=(a,l,h)=>a.length>=l&&a.length<=h;
const S=(a,lf)=>{if(!K(a,1,2))return V;const t=T(ev(a[0]));if(e(t))return t;const n=a.length===2?WN(a[1]):1;if(e(n))return n;if(n<0)return V;return lf?t.slice(0,n):t.slice(-n||t.length)};
const P=(a,k)=>{if(!K(a,1,1))return V;let n=N(ev(a[0]));if(e(n))return n;n-=n%1;if(n<61||n>2958465)return U;const d=new Date(D0+n*864e5);return d['getUTC'+['FullYear','Month','Date'][k]]()+[0,1,0][k]};
let V2,Q;
const lk=(a,lo,hi)=>{V2=V;if(!K(a,lo,hi))return 1;V2=ev(a[0]);if(e(V2))return 1;if(V2==null){V2=A;return 1}Q=a[1][0]===1?a[1]:null;if(!Q)return V2=V,1;return 0};
const ag=f=>a=>{const x=ns(a);return e(x)?x:f(x)};
const F={
SUM:ag(x=>fin(x.reduce((s,v)=>s+v,0))),
AVERAGE:ag(x=>x.length?fin(x.reduce((s,v)=>s+v,0)/x.length):D),
MIN:ag(x=>x.length?Math.min(...x):0),
MAX:ag(x=>x.length?Math.max(...x):0),
COUNT:a=>{let n=0;for(const x of a){if(x[0]===1){for(const v of cs(x))n+=typeof v=='number'}else{const v=ev(x);n+=v==null||e(v)?0:!e(N(v))}}return n},
IF:a=>{if(!K(a,2,3))return V;const c=B(ev(a[0]));if(e(c))return c;return c?ev(a[1]):a.length===3?ev(a[2]):false},
VLOOKUP:a=>{if(lk(a,3,4))return V2;const c=WN(a[2]);if(e(c))return c;const p=a.length===4?B(ev(a[3])):true;if(e(p))return p;return c<1?V:c>Q[3]-Q[1]+1?Y:(a=L(V2,cs([0,Q[1],Q[2],Q[1],Q[4]]),p?1:0))<0?A:g(Q[1]+c-1,Q[2]+a)},
INDEX:a=>{if(!K(a,2,3))return V;const q=a[0][0]===1?a[0]:null;if(!q)return V;let r=WN(a[1]);if(e(r))return r;let c=1;if(a.length===3){c=WN(a[2]);if(e(c))return c}else if(q[2]===q[4]&&q[3]>q[1]){c=r;r=1}return r<1||c<1?V:r>q[4]-q[2]+1||c>q[3]-q[1]+1?Y:g(q[1]+c-1,q[2]+r-1)},
MATCH:a=>{if(lk(a,2,3))return V2;let t=1;if(a.length===3){t=WN(a[2]);if(e(t))return t}if(Q[2]!==Q[4]&&Q[1]!==Q[3])return A;return(t=L(V2,cs(Q),t))<0?A:t+1},
CONCAT:a=>{let s='';for(const x of a){for(const v of x[0]===1?cs(x):[ev(x)]){const t=T(v);if(e(t))return t;s+=t}}return s},
LEFT:a=>S(a,1),RIGHT:a=>S(a,0),
LEN:a=>{if(!K(a,1,1))return V;const t=T(ev(a[0]));return e(t)?t:t.length},
DATE:a=>{if(!K(a,3,3))return V;const p=a.map(WN);if(p.some(e))return p.find(e);const[y,mo,d]=p;if(y<1900||y>9999)return U;const s=(Date.UTC(y,mo-1,d)-D0)/864e5;return s<61||s>2958465?U:s},
YEAR:a=>P(a,0),MONTH:a=>P(a,1),DAY:a=>P(a,2)};
function ev(n){const k=n[0],op=n[1];
if(!k)return n[1];
if(k===1)return n[5]?g(n[1],n[2]):V;
if(k===2)return F[n[1]]?F[n[1]](n[2]):{e:'#NAME?'};
const a=ev(n[2]),b=ev(n[3]);
if(op==='&'){const s=T(a),t=T(b);return e(s)?s:e(t)?t:s+t}
if(!'+-*/^&'.includes(op)){if(e(a))return a;if(e(b))return b;const o=R(a,b);return op==='='?o===0:op==='<>'?o!==0:op==='<'?o<0:op==='>'?o>0:op==='<='?o<=0:o>=0}
const x=N(a);if(e(x))return x;const y=N(b);if(e(y))return y;
if(op==='/')return y===0?D:fin(x/y);
if(op==='^'){if(!x&&y<=0)return y?D:U;const p=x**y;return p!==p?U:fin(p)}
return fin(op==='+'?x+y:op==='-'?x-y:x*y)}
const fmt=v=>e(v)?v.e:typeof v=='string'?JSON.stringify(v):typeof v=='boolean'?v?'TRUE':'FALSE':v??0+'';
return forms.map(x=>x.ref+'\t'+fmt(g(x.c,x.r))+'\n').join('')}
readdirSync(I).map(id=>{mkdirSync(O+'/'+id,{recursive:true});writeFileSync(O+'/'+id+'/values.txt',workbook(readFileSync(I+'/'+id+'/workbook.txt','utf8')))})
