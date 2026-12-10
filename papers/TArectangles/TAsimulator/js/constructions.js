(function(root){
'use strict';
const TA=root.TA=root.TA||{};
const COLORS={address:'#64748b',activated:'#af79dd',digit:'#29a598',increment:'#4c85df',copy:'#77a7ee',control:'#dfaa47',signal:'#e87975',fill:'#a2bfc9',seed:'#e4b15f',passive:'#609cc1'};
class Builder{
 constructor(title,temperature=2,burnout=1){this.title=title;this.temperature=temperature;this.burnout=burnout;this.states=new Map();this.initial=new Set();this.aff=new Map();this.rules=new Map();this.seed=null;this.metadata={};}
 state(id,glues={},role='passive',initial=true,label=id){if(this.states.has(id))return id;this.states.set(id,{id,label,color:COLORS[role]||COLORS.passive,role,glues});if(initial)this.initial.add(id);return id;}
 affinity(o,a,b,strength){if(!strength)return;const k=JSON.stringify([o,a,b]);const old=this.aff.get(k);if(!old||old.strength<strength)this.aff.set(k,{orientation:o,first:a,second:b,strength});}
 rule(o,from,to,id){if(from.every((x,i)=>x===to[i]))return;const k=JSON.stringify([o,from,to]);if(!this.rules.has(k))this.rules.set(k,{id:id||`r${this.rules.size}`,orientation:o,from,to});}
 compileGlues(){for(const [o,d1,d2]of [['h','e','w'],['v','s','n']]){const groups=new Map();for(const st of this.states.values()){const g=st.glues[d2];if(g){if(!groups.has(g[0]))groups.set(g[0],[]);groups.get(g[0]).push([st.id,g[1]]);}}for(const st of this.states.values()){const g=st.glues[d1];if(g)for(const [other,str]of groups.get(g[0])||[])this.affinity(o,st.id,other,Math.min(g[1],str));}}}
 build(){this.compileGlues();return {format:'ta-system/v1',title:this.title,temperature:this.temperature,burnout:this.burnout,states:[...this.states.values()],initialStates:[...this.initial],affinities:[...this.aff.values()],transitions:[...this.rules.values()],seed:this.seed,metadata:this.metadata};}
 merge(s,transpose=false){for(const st of s.states){const gl={};for(const [side,g]of Object.entries(st.glues||{}))gl[transpose?({n:'e',e:'n',s:'w',w:'s'}[side]):side]=g;this.state(st.id,gl,st.role,s.initialStates.includes(st.id),st.label);}for(const a of s.affinities)this.affinity(transpose?(a.orientation==='h'?'v':'h'):a.orientation,transpose?a.second:a.first,transpose?a.first:a.second,a.strength);for(const t of s.transitions)this.rule(transpose?(t.orientation==='h'?'v':'h'):t.orientation,transpose?[t.from[1],t.from[0]]:t.from,transpose?[t.to[1],t.to[0]]:t.to,`${transpose?'v':'h'}-${t.id}`);}
}
const int=(n,min,max,name)=>{n=Number(n);if(!Number.isSafeInteger(n)||n<min||n>max)throw Error(`${name} must be an integer from ${min} to ${max}.`);return n;};
function strip(h,q,B,W,prefix){
 const b=new Builder('One-change address strip',2,1),id=s=>prefix+s,g=(s,v=1)=>[prefix+s,v],rows=[];
 const add=(s,gl,role='address',initial=true)=>b.state(id(s),gl,role,initial,s);
 const m=Math.floor(h/2),delta=h%2,v=q*q-m,a=Math.floor(v/q),r=v%q;
 for(let i=0;i<q;i++){
  add(`LC${i}`,{n:g(`u${i}`),e:g('t'),s:g(`v${i}`,2)});
  add(`RC${i}`,{n:g(`w${i}`,2),s:g(`z${i}`),w:g('t')});
  add(`RI${i}`,{n:g(`z${i}`),s:g(`w${(i-1+q)%q}`,2),w:g(`f${i===0?1:0}`)});
  for(let c=0;c<2;c++)if(i+c<q)add(`LI${i}_${c}`,{n:g(`v${i+c}`,2),e:g(`f${c}`),s:g(`u${i}`)});
 }
 add('H',{e:g('f1'),s:g(`u${q-1}`)});
 if(delta){add('UL',{n:g('alpha',2),e:g('eta',2)},'seed',false);add('UR',{n:g('beta'),w:g('eta',2)});add('AL',{n:g(`u${a}`),e:g('gamma'),s:g('alpha',2)});add('AR',{n:g(`w${r}`,2),s:g('beta'),w:g('gamma')});rows.push([id('UL'),id('UR')]);}
 else{add('AL',{n:g(`u${a}`),e:g('eta',2)},'seed',false);add('AR',{n:g(`w${r}`,2),w:g('eta',2)});}
 rows.push([id('AL'),id('AR')]);
 for(let j=1;j<=m;j++){const p=v+j-1,i=Math.floor(p/q),e=(p%q+1)%q,c=e===0?1:0;rows.push([id(j===m?'H':`LI${i}_${c}`),id(`RI${e}`)]);if(j<m)rows.push([id(`LC${Math.floor((v+j)/q)}`),id(`RC${(v+j)%q}`)]);}
 b.compileGlues();const baseAff=[...b.aff.values()],rep=new Map([...b.states.keys()].map(s=>[s,new Set([s])]));
 const hats=new Map();for(const [left]of rows)if(!hats.has(left)){if(left===id('H'))hats.set(left,left);else{const st=b.states.get(left),hat=left+'*';b.state(hat,{...st.glues},'activated',false,st.label+'′');hats.set(left,hat);rep.get(left).add(hat);}}
 const T= W===2?0:Math.floor((W-1)/2),epsilon=W===2?0:W-(2*T+1);let V= W===2?0n:BigInt(B)**BigInt(h)-BigInt(T);
 for(let d=0;d<B;d++)for(const role of ['b','m','t'])add(`D${d}${role}`,W===2?{}:{e:g(`cx${d}${role}`,role==='b'?2:1)},'digit',false);
 for(let row=0;row<h;row++){const [l,r]=rows[row],d=Number(V%BigInt(B));V/=BigInt(B);const D=id(`D${d}${row===0?'b':row===h-1?'t':'m'}`);rep.get(r).add(D);b.rule('h',[hats.get(l),r],[hats.get(l),D],`${prefix}decode-${row}`);if(row<h-1)b.rule('v',[hats.get(rows[row+1][0]),l],[hats.get(rows[row+1][0]),hats.get(l)],`${prefix}activate-${row}`);}
 for(const af of baseAff)for(const x of rep.get(af.first)||[])for(const y of rep.get(af.second)||[])b.affinity(af.orientation,x,y,af.strength);
 const top=new Set([id('H')]);for(let d=0;d<B;d++)top.add(id(`D${d}t`));
 if(W>2)for(let d=0;d<B;d++){
  for(let c=0;c<2;c++){const e=(d+c)%B,cp=Math.floor((d+c)/B),base={};if(c===1)add(`I${d}${c}b`,{n:g(`cc${cp}`),e:g(`cy${e}b`),w:g(`cx${d}b`,2)},'increment');
   add(`I${d}${c}m`,{n:g(`cc${cp}`),e:g(`cy${e}m`),s:g(`cc${c}`),w:g(`cx${d}m`)},'increment');
   const gl={s:g(`cc${c}`),w:g(`cx${d}t`)};if(!cp||epsilon)gl.e=g(`cz${e}${cp}`,2);const t=add(`I${d}${c}t`,gl,'increment');top.add(t);
  }
  for(let f=0;f<2;f++){top.add(add(`C${d}${f}t`,{e:g(`cx${d}t`),s:g(`cp${f}`),w:g(`cz${d}${f}`,2)},'copy'));add(`C${d}${f}m`,{n:g(`cp${f}`),e:g(`cx${d}m`),s:g(`cp${f}`),w:g(`cy${d}m`)},'copy');const gl={n:g(`cp${f}`),w:g(`cy${d}b`)};if(!f)gl.e=g(`cx${d}b`,2);add(`C${d}${f}b`,gl,'copy');}
 }
 const seed=id(delta?'UL':'AL');b.seed={state:seed,x:0,y:0};return {system:b.build(),seed,hatSeed:hats.get(seed),completion:id('H'),top:[...top],rows};
}
function thick(params={}){
 const N=int(params.N??32,3,200000,'Width N'),k=int(params.k??16,2,N,'Height k'),nominal=int(params.burnout??1,1,10000,'Burnout');
 const L=Math.log2(N),D=Math.log2(L)-Math.log2(Math.log2(L)),h=Math.ceil(2*L/D),q=Math.max(2,Math.ceil(Math.sqrt(Math.floor(h/2)))),B=Math.ceil(Math.sqrt(L/Math.log2(L)));
 if(k<h)throw Error(`For N=${N}, the paper's thick construction requires height k ≥ ${h}. Choose the thin construction for smaller heights.`);
 const v=strip(h,q,B,k,'V/'),b=new Builder(`Thick rectangle · ${k} × ${N}`,2,nominal);b.merge(v.system,true);b.seed={state:v.seed,x:0,y:0};const width=N-h;
 if(width>=2){const a=strip(h,q,B,width,'H/');b.merge(a.system);b.initial.add(a.seed);b.affinity('h',v.completion,a.seed,2);b.affinity('h',v.completion,a.hatSeed,2);if(k>h){b.state('F',{},'fill');for(const t of v.top)b.affinity('h',t,'F',1);for(const t of a.top)b.affinity('v','F',t,1);b.affinity('h','F','F',1);b.affinity('v','F','F',1);}}
 else if(width===1){b.state('P',{},'control');b.state('F',{},'fill');b.affinity('h',v.completion,'P',2);b.affinity('v','F','P',1);for(const t of v.top)b.affinity('h',t,'F',1);b.affinity('h','F','F',1);b.affinity('v','F','F',1);}
 b.metadata={family:'thick-one-change',paper:'Theorem 19; Section 5; Appendix C.2',parameters:{N,k,h,q,B,burnout:nominal},expected:{width:N,height:k},description:'Two address blocks decode counter start values. Each address tile changes at most once; passive counters grow the scaffolds, and cooperative filler completes the rectangle.',phases:['Address block','Activate and decode','Grow passive counters','Fill the rectangle'],nominalBurnout:1};return b.build();
}
TA.Builder=Builder;TA.strip=strip;TA.thick=thick;TA.int=int;TA.COLORS=COLORS;
if(typeof module!=='undefined'&&module.exports)module.exports=TA;
})(typeof globalThis!=='undefined'?globalThis:this);
