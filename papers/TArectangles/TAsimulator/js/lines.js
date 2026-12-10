(function(root){
'use strict';
const TA=root.TA=root.TA||{};
const MAX_LENGTH=200000,MAX_AFFINITIES=100000;
const G=i=>`G_${i}`,S=i=>`S_${i}`;
const Cj=j=>`C^(${j})`,CH=j=>`C-hat^(${j})`;
const Sj=(i,j)=>`S_${i}^(${j})`,SH=(i,j)=>`S-hat_${i}^(${j})`;

// These generators only emit finite TA rules. No simulation step uses N.
function limits(states,affinities){
 if(states>6000)throw Error('This line needs more than 6,000 explicit states. Choose a shorter length or a larger burnout capacity.');
 if(affinities>MAX_AFFINITIES)throw Error(`This line needs ${affinities.toLocaleString()} explicit affinities. The line preset limit is ${MAX_AFFINITIES.toLocaleString()}; choose a smaller base/length or a larger burnout capacity.`);
}
function completeNoninitialAffinities(b){
 const ids=[...b.states.keys()].filter(id=>!b.initial.has(id));
 for(const a of ids)for(const c of ids)b.affinity('h',a,c,1);
}
function tail(b,endpoint,r){
 for(let i=1;i<=r;i++){
  const id=`R_${i}`;b.state(id,{},'fill');
  b.affinity('h',i===1?endpoint:`R_${i-1}`,id,1);
 }
}
function passiveChain(N,burnout){
 limits(N,N-1);const b=new TA.Builder(`Line · 1 × ${N}`,1,burnout);
 b.state('S',{},'seed',false);b.seed={state:'S',x:0,y:0};tail(b,'S',N-1);return b;
}
function finish(b,family,paper,parameters,N,description,phases,maximumChanges){
 b.metadata={family,paper,parameters,expected:{width:N,height:1},description,phases,nominalBurnout:maximumChanges};
 return b.build();
}
function squareCore(n,r=0){
 limits(2*n+3+r,(n+3)**2+4*n-1+r);
 const b=new TA.Builder(`Burnout-2 line · 1 × ${n*n+1+r}`,1,2);
 b.state('S',{},'seed',false);b.seed={state:'S',x:0,y:0};
 for(let i=1;i<=n;i++){b.state(G(i),{},'passive',true,`G${i}`);b.state(S(i),{},'digit',false,`S${i}`);}
 b.state('C',{},'signal',false);b.state('C^1',{},'control',false,'C¹');
 completeNoninitialAffinities(b);
 b.affinity('h','S',G(1),1);
 for(let i=1;i<n;i++){b.affinity('h',G(i),G(i+1),1);b.affinity('h',S(i),G(1),1);}
 for(let i=1;i<=n;i++){b.affinity('h',G(i),'C',1);b.affinity('h',G(i),'C^1',1);}
 b.rule('h',[G(n-1),G(n)],[G(n-1),'C'],'start-check');
 for(let i=2;i<n;i++)b.rule('h',[G(i),'C'],['C','C'],`check-${i}`);
 b.rule('h',[G(1),'C'],['C^1','C'],'check-first');
 b.rule('h',['S','C^1'],['S',S(1)],'seed-write');
 for(let i=1;i<n;i++)b.rule('h',[S(i),'C^1'],[S(i),S(i+1)],`increment-${i}`);
 for(let i=1;i<=n;i++)b.rule('h',[S(i),'C'],[S(i),S(i)],`copy-${i}`);
 tail(b,S(n),r);return b;
}
function lineBurnout2(params={}){
 const n=TA.int(params.n??4,2,447,'Base n'),N=n*n+1;
 return finish(squareCore(n),'line-b2','Theorem 1 · Section 3.1',{n,N,b:2,r:0},N,
  `Grow ${n} blocks of ${n} tiles, with a westward check and eastward copy after each block. Including the seed, N = n² + 1 = ${N}.`,
  ['Grow a block','Check west','Increment and copy east'],2);
}
function lineBurnout2Exact(params={}){
 const N=TA.int(params.N??20,1,MAX_LENGTH,'Length N');
 if(N<=4)return finish(passiveChain(N,2),'line-b2-exact','Theorem 2 · Section 3.1',{N,b:2,r:N-1,static:true},N,
  'For lengths 1 through 4, the paper uses a direct passive chain.',['Grow the passive chain'],0);
 const n=Math.floor(Math.sqrt(N-1)),r=N-(n*n+1);
 return finish(squareCore(n,r),'line-b2-exact','Theorem 2 · Section 3.1',{N,n,b:2,r},N,
  `Base n = floor(√(N−1)) = ${n}. Build n² + 1 = ${n*n+1} tiles, then append ${r} passive tail tile${r===1?'':'s'}.`,
  ['Grow a block','Check west','Increment and copy east','Append the passive tail'],2);
}
function recursiveCore(n,h,burnout,offsets=Array(h).fill(0),r=0){
 const noninitial=1+h*(2*n+2);
 limits(1+n+h*(2*n+2)+r,noninitial**2+n+h*(n-1)+2*n*h+r);
 const b=new TA.Builder('Recursive line',1,burnout);
 b.state('S',{},'seed',false);b.seed={state:'S',x:0,y:0};
 for(let i=1;i<=n;i++)b.state(G(i),{},'passive',true,`G${i}`);
 for(let j=1;j<=h;j++){
  b.state(Cj(j),{},'signal',false,`C(${j})`);b.state(CH(j),{},'control',false,`Ĉ(${j})`);
  for(let i=1;i<=n;i++){b.state(Sj(i,j),{},'digit',false,`S${i}(${j})`);b.state(SH(i,j),{},'activated',false,`Ŝ${i}(${j})`);}
 }
 completeNoninitialAffinities(b);
 b.affinity('h','S',G(1),1);
 for(let i=1;i<n;i++)b.affinity('h',G(i),G(i+1),1);
 for(let j=1;j<=h;j++)for(let i=1;i<=n;i++){
  if(i<n)b.affinity('h',SH(i,j),G(1),1);
  b.affinity('h',G(i),Cj(j),1);b.affinity('h',G(i),CH(j),1);
 }
 // Appendix A: start a check at the marked right endpoint.
 b.rule('h',[G(n-1),G(n)],[G(n-1),CH(1)],'start-level-1');
 for(let j=1;j<h;j++)b.rule('h',[Sj(n,j),SH(n,j)],[Sj(n,j),CH(j+1)],`start-level-${j+1}`);
 for(let j=1;j<=h;j++){
  // W_j omits the final marked endpoint: it already started this check.
  const west=[];
  if(j===1){for(let i=1;i<n;i++)west.push(G(i));}
  else for(let i=1;i<=n;i++){west.push(Sj(i,j-1));if(i<n)west.push(SH(i,j-1));}
  for(const X of west)for(const Y of [Cj(j),CH(j)])b.rule('h',[X,Y],[Cj(j),Y],`check-${j}-${X}-${Y}`);
  const write=(U,d,id)=>b.rule('h',[U,Cj(j)],[U,Sj(d,j)],id);
  // Exact N changes only these seed writes, not higher-level starting rules.
  write('S',offsets[j-1]+1,`seed-write-${j}`);
  for(let k=j+1;k<=h;k++)for(let i=1;i<n;i++)write(SH(i,k),1,`start-child-${j}-${k}-${i}`);
  for(let i=1;i<=n;i++){
   if(i<n)write(SH(i,j),i+1,`increment-${j}-${i}`);
   write(Sj(i,j),i,`copy-${j}-${i}`);
   b.rule('h',[Sj(i,j),CH(j)],[Sj(i,j),SH(i,j)],`mark-end-${j}-${i}`);
  }
 }
 tail(b,SH(n,h),r);return b;
}
function lineRecursive(params={}){
 const n=TA.int(params.n??2,1,MAX_LENGTH-1,'Base n'),b=TA.int(params.b??4,1,32,'Burnout b'),h=Math.floor(b/2);
 const length=BigInt(n)**BigInt(h+1)+1n;
 if(length>BigInt(MAX_LENGTH))throw Error(`N = n^(floor(b/2)+1) + 1 exceeds ${MAX_LENGTH.toLocaleString()}. Choose a smaller base or burnout capacity.`);
 const N=Number(length),simple=n===1||h===0,sys=simple?passiveChain(N,b):recursiveCore(n,h,b);
 sys.title=`Recursive line · 1 × ${N}`;
 return finish(sys,'line-recursive','Theorem 3 · Section 3.2; Appendix A.1',{n,N,b,h,static:simple},N,
  simple?'The paper uses a direct passive chain when n = 1 or b = 1.':
   `Each of ${h} counting levels repeats its child ${n} times. N = n^(h+1) + 1 = ${N}; every non-seed tile changes at most 2h = ${2*h} times.`,
  simple?['Grow the passive chain']:['Grow a block','Check west at the current level','Count and copy east','Return to the next level'],simple?0:2*h);
}
function ceilRoot(value,power){
 let n=Math.max(2,Math.ceil(value**(1/power)));const v=BigInt(value),p=BigInt(power);
 while(BigInt(n)**p<v)n++;
 while(n>2&&BigInt(n-1)**p>=v)n--;
 return n;
}
function lineRecursiveExact(params={}){
 const N=TA.int(params.N??30,1,MAX_LENGTH,'Length N'),b=TA.int(params.b??4,1,32,'Burnout b'),h=Math.floor(b/2);
 if(N<=2||h===0)return finish(passiveChain(N,b),'line-recursive-exact','Theorem 4 · Section 3.2; Appendix A.1',{N,b,h,static:true},N,
  'For N ≤ 2 or b = 1, the paper uses a direct passive chain.',['Grow the passive chain'],0);
 const n=ceilRoot(N-1,h+1),q=Math.floor((N-1)/n),r=(N-1)%n,K=BigInt(n)**BigInt(h)-BigInt(q),a=[];
 let digits=K;for(let j=1;j<=h;j++){a.push(Number(digits%BigInt(n)));digits/=BigInt(n);}
 const sys=recursiveCore(n,h,b,a,r);sys.title=`Exact-length recursive line · 1 × ${N}`;
 return finish(sys,'line-recursive-exact','Theorem 4 · Section 3.2; Appendix A.1',{N,b,h,n,q,r,skippedBlocks:K.toString(),seedDigits:a},N,
  `Base n = ${n}, depth h = ${h}. Seed digits [${a.join(', ')}] (lowest level first) skip ${K} blocks. Grow ${q} blocks of ${n} tiles and ${r} passive tail tile${r===1?'':'s'}, plus the seed: N = 1 + qn + r = ${N}.`,
  ['Grow a block','Check west','Write the initialized count east','Return to the next level','Append the passive tail'],2*h);
}
TA.lineBurnout2=lineBurnout2;TA.lineBurnout2Exact=lineBurnout2Exact;
TA.lineRecursive=lineRecursive;TA.lineRecursiveExact=lineRecursiveExact;
if(typeof module!=='undefined'&&module.exports)module.exports=TA;
})(typeof globalThis!=='undefined'?globalThis:this);
