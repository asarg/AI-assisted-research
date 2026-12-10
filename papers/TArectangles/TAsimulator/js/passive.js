(function(root){
'use strict';const TA=root.TA=root.TA||{};
function passiveStrip(h,W,prefix){
 const b=new TA.Builder('Passive binary strip',2,0),id=x=>prefix+x,g=(x,s=1)=>[prefix+x,s],q=Math.max(2,Math.ceil(Math.sqrt(h))),start=q*q-h,a=Math.floor(start/q),j0=start%q;
 const T=W===2?0:Math.floor((W-1)/2),eps=W===2?0:W-(2*T+1),V=W===2?0n:2n**BigInt(h)-BigInt(T),digits=Array.from({length:h},(_,i)=>Number((V>>BigInt(i))&1n));
 const bit=(i,j)=>digits[i*q+j-start]||0,add=(name,d,role='m')=>b.state(id(name),d===undefined||W===2?{}:{e:g(`x/${d}/${role}`,role==='b'?2:1)},d===undefined?'address':'digit',name!=='A',name);
 const A=add('A'),B=add('B',digits[0],'b'),Z=add('Z'),stop=add('Zstop'),X=add('X',digits[h-1],'t');
 for(let j=0;j<=q-2;j++)add(`L${j}`);for(let i=1;i<q;i++)add(`R${i}`,bit(i,0));for(let i=0;i<q-1;i++)add(`E${i}`,bit(i,q-1));
 for(let i=0;i<q;i++)for(let d=0;d<2;d++){if(q>=4)add(`T${i}${d}`,d);if(q>=3)add(`U${i}${d}`,d);}
 const af=(o,s,t,v)=>b.affinity(o,id(s),id(t),v),endpoint=i=>i===q-1?'X':`E${i}`;
 for(let j=0;j<=q-3;j++)af('v',`L${j+1}`,`L${j}`,2);af('v','Z',`L${q-2}`,1);af('v','Zstop',`L${q-2}`,1);af('v','L0','Z',1);af('h','A','B',2);
 if(j0<q-2)af('v',`L${j0+1}`,'A',2);else if(j0===q-2){af('v','Z','A',1);af('v','Zstop','A',1);}else af('v','L0','A',1);
 for(let i=1;i<q;i++)af('h','L0',`R${i}`,1);
 for(let i=0;i<q;i++){
  for(let j=1;j<=q-3;j++)af('h',`L${j}`,`T${i}${bit(i,j)}`,1);
  if(q>=3)af('h',`L${q-2}`,`U${i}${bit(i,q-2)}`,1);
  if(i<q-1)af('h','Z',`E${i}`,1);
  if(q>=3){const pred=[];if(i>=1)pred.push(`R${i}`);if(q>=4)pred.push(`T${i}0`,`T${i}1`);if(i===a&&j0<q-2)pred.push('B');for(const pr of pred)for(let d=0;d<2;d++){if(q>=4)af('v',`T${i}${d}`,pr,1);af('v',`U${i}${d}`,pr,1);}for(let d=0;d<2;d++)af('v',endpoint(i),`U${i}${d}`,2);}
  if(i<q-1)af('v',`R${i+1}`,`E${i}`,2);
  if(q===2&&i>=1)af('v',endpoint(i),`R${i}`,2);
 }
 af('h','Zstop','X',1);if(j0===q-2)af('v',endpoint(a),'B',2);else if(j0===q-1)af('v',`R${a+1}`,'B',2);
 const top=[stop,X];
 if(W>2)for(let d=0;d<2;d++){
  for(let c=0;c<2;c++){const e=(d+c)%2,cp=Math.floor((d+c)/2);if(c===1)b.state(id(`ctr/I${d}${c}b`),{n:g(`c/${cp}`),e:g(`y/${e}/b`),w:g(`x/${d}/b`,2)},'increment');
   b.state(id(`ctr/I${d}${c}m`),{n:g(`c/${cp}`),e:g(`y/${e}/m`),s:g(`c/${c}`),w:g(`x/${d}/m`)},'increment');const gl={s:g(`c/${c}`),w:g(`x/${d}/t`)};if(!cp||eps)gl.e=g(`top/${e}/${cp}`,2);const t=b.state(id(`ctr/I${d}${c}t`),gl,'increment');top.push(t);
  }
  for(let f=0;f<2;f++){top.push(b.state(id(`ctr/C${d}${f}t`),{e:g(`x/${d}/t`),s:g(`flag/${f}`),w:g(`top/${d}/${f}`,2)},'copy'));b.state(id(`ctr/C${d}${f}m`),{n:g(`flag/${f}`),e:g(`x/${d}/m`),s:g(`flag/${f}`),w:g(`y/${d}/m`)},'copy');const gl={n:g(`flag/${f}`),w:g(`y/${d}/b`)};if(!f)gl.e=g(`x/${d}/b`,2);b.state(id(`ctr/C${d}${f}b`),gl,'copy');}
 }
 b.seed={state:A,x:0,y:0};return {system:b.build(),seed:A,completion:stop,top,q};
}
function passive(params={}){
 const N=TA.int(params.N??32,2,200000,'Width N'),k=TA.int(params.k??8,2,N,'Height k'),h=Math.max(2,Math.ceil(Math.log2(N))),burnout=TA.int(params.burnout??0,0,10000,'Burnout capacity');if(k<h)throw Error(`For N=${N}, the passive construction requires height k ≥ ${h}.`);
 const b=new TA.Builder(`Passive thick rectangle · ${k} × ${N}`,2,burnout),v=passiveStrip(h,k,'V0/');b.merge(v.system,true);b.seed={state:v.seed,x:0,y:0};const width=N-h;
 if(width>=2){const a=passiveStrip(h,width,'H0/');b.merge(a.system);b.initial.add(a.seed);b.affinity('h',v.completion,a.seed,2);if(k>h){b.state('F',{},'fill');for(const t of v.top)b.affinity('h',t,'F',1);for(const t of a.top)b.affinity('v','F',t,1);b.affinity('h','F','F',1);b.affinity('v','F','F',1);}}
 else if(width===1){b.state('P',{},'control');b.state('F',{},'fill');b.affinity('h',v.completion,'P',2);b.affinity('v','F','P',1);for(const t of v.top)b.affinity('h',t,'F',1);b.affinity('v','F','F',1);b.affinity('h','F','F',1);}
 b.metadata={family:'thick-passive',paper:'Theorem 21 (upper bound); Section 5; Aggarwal et al. (2005), Theorem 5.1; Appendix C.2.5 scaffold',parameters:{N,k,h,q:v.q,burnout},expected:{width:N,height:k},nominalBurnout:0,description:'Flexible affinities encode the bits of each counter start value in a compact two-column initializer. Binary counters and filler grow the rectangle without any state changes.',phases:['Read bits through flexible affinities','Grow binary counters','Fill the rectangle'],implementation:'Adds O(q) prepare-cap boundary variants to the cited initializer so the final address state is unique and can safely expose the scaffold completion port.'};return b.build();
}
TA.passiveStrip=passiveStrip;TA.passive=passive;
if(typeof module!=='undefined'&&module.exports)module.exports=TA;
})(typeof globalThis!=='undefined'?globalThis:this);
