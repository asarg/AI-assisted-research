(function(root){
'use strict'; const TA=root.TA=root.TA||{};
function thin(params={},exact=false){
 const k=TA.int(params.k??2,2,24,'Height k'),burn=TA.int(params.b??1,0,10,'Recursion level b');
 const N=exact?TA.int(params.N??53,1,200000,'Width N'):null;
 const exponent=burn*(k-1)+k;
 let n=exact?Math.max(2,Math.ceil(N**(1/exponent))):TA.int(params.n??2,2,32,'Counter base n');
 if(exact){while(BigInt(n-1)**BigInt(exponent)>=BigInt(N)&&n>2)n--;while(BigInt(n)**BigInt(exponent)<BigInt(N))n++;}
 const q=BigInt(n)**BigInt(k-1),capacity=BigInt(n)**BigInt(k),lengths=[2n*capacity+1n];for(let i=1;i<=burn;i++)lengths.push(1n+q*(lengths[i-1]+2n));
 if(!exact&&lengths[burn]>200000n)throw Error(`This parameter choice produces width ${lengths[burn]}. Choose smaller n, k, or b (interactive width limit: 200,000).`);
 const width=exact?N:Number(lengths[burn]),nominal=params.burnout===undefined?burn:TA.int(params.burnout,burn,10000,'Burnout capacity');
 const b=new TA.Builder(`${exact?'Exact-width':'Recursive thin'} rectangle · ${k} × ${width}`,2,nominal);
 const upper=new Map(),bottom=new Map(),active=[],source=[],controls=[];
 const gl=(s,v=1)=>[s,v],s=(id,g,role='control',init=true)=>b.state(id,g,role,init,id);
 const up=(id,g,d,p,r,t,kind,init=true)=>{s(id,g,kind==='D'?'digit':kind==='Zp'?'activated':kind==='I'?'increment':kind==='C'?'copy':'address',init);upper.set(id,{d,p,r,t,kind});if(kind==='D'||kind==='Zp')active.push(id);if(kind==='Z'||kind==='C')source.push(id);return id;};
 const bot=(id,g,level,role='control',init=true)=>{s(id,g,role,init);bottom.set(id,level);return id;};
 const roles=exact?['o','p']:['o'];
 // Shared upper digit/counter families. No recursion level is stored in these states.
 for(const r of roles)for(let p=0;p<2;p++)for(let d=0;d<n;d++)for(const t of ['m','t']){
  up(`D/${p}/${r}/${d}/${t}`,{e:gl(`d/${p}/${r}/${d}/${t}`)},d,p,r,t,'D',false);
  for(let c=0;c<2;c++){const e=(d+c)%n,cp=Math.floor((d+c)/n),g={w:gl(`d/${p}/${r}/${d}/${t}`),s:gl(`carry/${p}/${c}`)};
   if(t==='t')g.e=gl(`top/${p}/${r}/${e}/${cp}`,2);else{g.n=gl(`carry/${p}/${cp}`);g.e=gl(`out/${p}/${r}/${e}/m`);}
   up(`I/${p}/${r}/${d}/${c}/${t}`,g,e,p,r,t,'I');
  }
  for(let f=0;f<2;f++){const g={s:gl(`flag/${p}/${r}/${f}`),e:gl(`d/${p}/${r}/${d}/${t}`)};if(t==='t')g.w=gl(`top/${p}/${r}/${d}/${f}`,2);else{g.w=gl(`out/${p}/${r}/${d}/m`);g.n=gl(`flag/${p}/${r}/${f}`);}up(`C/${p}/${r}/${d}/${f}/${t}`,g,d,p,r,t,'C');}
 }
 // Decompose the exact width into at most one programmed block per level.
 const plan=[];
 const decompose=(i,M)=>{if(i===0){if(M<=2n){plan.push({type:'pad',width:Number(M)});return;}const t=(M-1n)/2n<capacity?(M-1n)/2n:capacity;plan.push({type:'base',i:0,t});const r=M-(1n+2n*t);if(r)plan.push({type:'pad',width:Number(r)});return;}
  const D=lengths[i-1]+2n,t=(M-1n)/D,r=(M-1n)%D;if(!t)decompose(i-1,M);else{plan.push({type:'rec',i,t});if(r)decompose(i-1,r);}};
 if(exact)decompose(burn,BigInt(N));
 const nextPort=index=>index+1<plan.length?`program/${index+1}`:null;
 const outGlue=port=>port?gl(port,2):undefined;
 const digits=(v,count)=>{const ds=[];for(let j=0;j<count;j++){ds.push(Number(v%BigInt(n)));v/=BigInt(n);}return ds;};
 // Passive base counters use distinct names from recursive counters; ordinary and programmed roles are shared.
 function base(role,t,input,output){const prefix=`base/${role}`,initial=digits(capacity-t,k);
  for(let row=0;row<k;row++){const d=initial[row],rt=row===0?'b':row===k-1?'t':'m',g={e:gl(`${prefix}/x/${d}/${rt}`,row===0?2:1)};
   if(row>0){g.s=gl(`${prefix}/init/${row}`,2);g.w=gl('z');}else if(input)g.w=gl(input,2);
   if(row<k-1)g.n=gl(`${prefix}/init/${row+1}`,2);
   if(!row)bot(`${prefix}/start`,g,0,'seed');else up(`${prefix}/Z${row}`,g,d,0,role,rt,'B');
  }
  for(let d=0;d<n;d++)for(const rt of ['b','m','t']){
   for(let c=0;c<2;c++){if(rt==='b'&&!c)continue;const e=(d+c)%n,cp=Math.floor((d+c)/n),g={w:gl(`${prefix}/x/${d}/${rt}`,rt==='b'?2:1)};
    if(rt!=='b')g.s=gl(`${prefix}/carry/${c}`);if(rt!=='t'){g.n=gl(`${prefix}/carry/${cp}`);g.e=gl(`${prefix}/y/${e}/${rt}`);}else g.e=gl(`${prefix}/top/${e}/${cp}`,2);
    const id=`${prefix}/I/${d}/${c}/${rt}`;if(rt==='b')bot(id,g,0,'increment');else up(id,g,e,0,role,rt,'B');
   }
   for(let f=0;f<2;f++){const g={};if(rt==='t'){g.w=gl(`${prefix}/top/${d}/${f}`,2);g.s=gl(`${prefix}/flag/${f}`);g.e=gl(`${prefix}/x/${d}/t`);}else{g.w=gl(`${prefix}/y/${d}/${rt}`);g.n=gl(`${prefix}/flag/${f}`);if(rt==='m'){g.s=gl(`${prefix}/flag/${f}`);g.e=gl(`${prefix}/x/${d}/m`);}else if(!f)g.e=gl(`${prefix}/x/${d}/b`,2);else if(output)g.e=gl(output,2);}
    const id=`${prefix}/C/${d}/${f}/${rt}`;if(rt==='b')bot(id,g,0,'copy');else up(id,g,d,0,role,rt,'B');
   }
  }
  return `${prefix}/start`;
 }
 const baseRoot=base('o',capacity,'x/0','y/0');
 function recursive(i,role,t,input,output,tag){const p=i%2,ds=digits(q-t,k-1),init=`init/${tag}`,S=`S/${tag}`,Sp=`S'/${tag}`,S2=`S2/${tag}`,S2p=`S2'/${tag}`,X=`X/${tag}`,E=`E/${i}`;
  const sg={w:gl(input,2),e:gl(`x/${i-1}`,2),n:gl(`${init}/1`)};
  bot(S,sg,i,'seed');bot(Sp,{...sg},i,'activated',false);
  bot(S2,{w:gl(`end/${i}`),n:gl(`flag/${p}/${role}/0`),e:gl(`x/${i-1}`,2)},i,'control');bot(S2p,{w:gl(`end/${i}`),n:gl(`flag/${p}/${role}/0`)},i,'activated',false);
  const xg={w:gl(`end/${i}`),n:gl(`flag/${p}/${role}/1`)};if(output)xg.e=gl(output,2);bot(X,xg,i,'control');
  if(!b.states.has(E))bot(E,{w:gl(`y/${i-1}`,2),e:gl(`end/${i}`),n:gl(`carry/${p}/1`)},i,'signal');
  for(let row=1;row<k;row++){const rt=row===k-1?'t':'m',d=ds[row-1],id=`Z/${tag}/${row}`,g={s:gl(`${init}/${row}`),w:gl('z'),e:gl('z')};if(row<k-1)g.n=gl(`${init}/${row+1}`);
   const ordinaryKey=role==='o'?`Z/shared/${p}/${row}`:id,prime=ordinaryKey+"'";
   // Ordinary source columns share their row-indexed states by parity.
   if(role==='o'){g.s=gl(`init/shared/${p}/${row}`);if(row<k-1)g.n=gl(`init/shared/${p}/${row+1}`);b.states.get(S).glues.n=gl(`init/shared/${p}/1`);b.states.get(Sp).glues.n=gl(`init/shared/${p}/1`);}
   if(!b.states.has(ordinaryKey)){up(ordinaryKey,g,d,p,role,rt,'Z');up(prime,{...g,e:gl(`d/${p}/${role}/${d}/${rt}`)},d,p,role,rt,'Zp',false);upper.get(ordinaryKey).prime=prime;}
  }
  b.rule('h',[S,E],[Sp,E]);b.rule('h',[S2,E],[S2p,E]);controls.push({i,p,role,Sp,S2p,E});return S;
 }
 const ordinaryRoots=[baseRoot];for(let i=1;i<=burn;i++)ordinaryRoots.push(recursive(i,'o',q,`x/${i}`,`y/${i}`,`o${i}`));
 let rootId=ordinaryRoots[burn];
 if(exact){const roots=[];for(let j=0;j<plan.length;j++){const block=plan[j],input=`program/${j}`,output=nextPort(j);if(block.type==='base')roots.push(base('p',block.t,input,output));else if(block.type==='rec')roots.push(recursive(block.i,'p',block.t,input,output,`p${block.i}`));else{
    const w=block.width;for(let x=0;x<w;x++)for(let y=0;y<k;y++){const id=`pad/${j}/${x}/${y}`,g={};if(x===0&&y===0)g.w=gl(input,2);if(x===0){if(y>0)g.s=gl(`pad/${j}/up/${y}`,2);if(y<k-1)g.n=gl(`pad/${j}/up/${y+1}`,2);else if(w===2)g.e=gl(`pad/${j}/turn`,2);}else{if(y===k-1)g.w=gl(`pad/${j}/turn`,2);else g.n=gl(`pad/${j}/down/${y+1}`,2);if(y>0)g.s=gl(`pad/${j}/down/${y}`,2);}s(id,g,'passive');}roots.push(`pad/${j}/0/0`);
   }}rootId=roots[0];
 }
 // Every guard below is an explicit state-pair rule. The engine has no construction-specific geometry.
 for(const c of controls){for(const [u,lev]of bottom)if(lev<c.i)b.rule('h',[u,c.E],[c.E,c.E]);for(const u of source){const d=upper.get(u);if(d.p!==c.p||d.r!==c.role)continue;const dest=d.prime||`D/${d.p}/${d.r}/${d.d}/${d.t}`;b.rule('v',[u,c.Sp],[dest,c.Sp]);b.rule('v',[u,c.S2p],[dest,c.S2p]);}}
 for(const a of active){const A=upper.get(a);for(const u of source){const U=upper.get(u);if(U.p===A.p&&U.r===A.r){const dest=U.prime||`D/${U.p}/${U.r}/${U.d}/${U.t}`;b.rule('v',[u,a],[dest,a]);}}
  for(const [u,U]of upper)if(U.p!==A.p){const dest=`D/${A.p}/${A.r}/${A.d}/${U.t}`;if(b.states.has(dest))b.rule('h',[a,u],[a,dest]);}
 }
 b.seed={state:rootId,x:0,y:0};b.initial.delete(rootId);b.metadata={family:exact?'thin-exact':'thin-recursive',paper:exact?'Theorem 12; Section 4.2; Appendix B.2':'Theorem 11; Section 4.1; Appendix B.1',parameters:{N:width,k,n,b:burn,burnout:nominal},expected:{width,height:k},nominalBurnout:burn,lengths:lengths.map(String),description:exact?'Programmed counters choose how many recursive blocks fit, then continue at a lower level to produce the exact width.':'Each level repeats the smaller rectangle using a shared digit counter. Completion sends a return signal, then copies digits through the finished child.',phases:['Grow a child rectangle','Return completion signal','Activate and copy digits','Increment, repeat, or finish'],implementation:'Explicit parity, top-boundary, source-initialization, and programmed-role variants complete the paper’s schematic rule families.'};
 return b.build();
}
TA.thin=(p)=>thin(p,false);TA.thinExact=(p)=>thin(p,true);
if(typeof module!=='undefined'&&module.exports)module.exports=TA;
})(typeof globalThis!=='undefined'?globalThis:this);
