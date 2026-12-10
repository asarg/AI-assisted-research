(function (root) {
'use strict';
const TA = root.TA = root.TA || {};
const key = (x,y) => `${x},${y}`;
const dirs = [[1,0],[-1,0],[0,1],[0,-1]];
const finiteInt = n => Number.isSafeInteger(n);
function validate(s) {
  const errors=[]; const err=m=>errors.push(m);
  if(!s || typeof s!=='object' || Array.isArray(s)) return ['System must be a JSON object.'];
  if(s.format!=='ta-system/v1') err('format must be "ta-system/v1".');
  if(s.title!==undefined&&typeof s.title!=='string')err('title must be a string.');
  if(s.metadata!==undefined&&(!s.metadata||typeof s.metadata!=='object'||Array.isArray(s.metadata)))err('metadata must be an object.');
  if(!finiteInt(s.temperature)||s.temperature<1) err('Temperature must be a positive safe integer.');
  if(!finiteInt(s.burnout)||s.burnout<0) err('Burnout must be a nonnegative safe integer.');
  if(s.metadata?.expected){const e=s.metadata.expected;if(!finiteInt(e.width)||!finiteInt(e.height)||e.width<1||e.height<1||e.width>1e9||e.height>1e9)err('Expected width and height must be integers from 1 to one billion.');}
  if(!Array.isArray(s.states)||!s.states.length) return errors.concat('Supply at least one state.');
  if(s.states.length>6000) err('This browser edition accepts at most 6,000 states.');
  const ids=new Set();
  for(const st of s.states){
    if(!st || typeof st.id!=='string'||!st.id.length||st.id.length>160) {err('Each state needs an ID of 1–160 characters.');continue;}
    if(ids.has(st.id))err(`Duplicate state: ${st.id}`);ids.add(st.id);
    if(st.label!==undefined&&typeof st.label!=='string')err(`State ${st.id}: label must be a string.`);
    if(st.role!==undefined&&typeof st.role!=='string')err(`State ${st.id}: role must be a string.`);
    if(st.color!==undefined&&!/^#[0-9a-f]{6}$/i.test(st.color))err(`State ${st.id}: color must be #RRGGBB.`);
  }
  if(!Array.isArray(s.initialStates))err('initialStates must be an array.');
  else {if(new Set(s.initialStates).size!==s.initialStates.length)err('Duplicate initial state.');for(const id of s.initialStates)if(!ids.has(id))err(`Unknown initial state: ${id}`);}
  if(!s.seed||!ids.has(s.seed.state)||!finiteInt(s.seed.x)||!finiteInt(s.seed.y)||Math.abs(s.seed.x)>1e9||Math.abs(s.seed.y)>1e9)err('Seed needs a known state and integer x,y coordinates within ±1 billion.');
  if(!Array.isArray(s.affinities))err('affinities must be an array.');
  else {const seen=new Set();if(s.affinities.length>1000000)err('At most one million affinity entries are supported.');for(const a of s.affinities){
    if(!a||!['h','v'].includes(a.orientation)||!ids.has(a.first)||!ids.has(a.second)||!finiteInt(a.strength)||a.strength<0) {err('Invalid affinity: use h/v, known first/second states and nonnegative integer strength.');continue;}
    const k=JSON.stringify([a.orientation,a.first,a.second]);if(seen.has(k))err(`Duplicate affinity: ${a.first}, ${a.second}, ${a.orientation}`);seen.add(k);
  }}
  if(!Array.isArray(s.transitions))err('transitions must be an array.');
  else {const seen=new Set(),names=new Set();if(s.transitions.length>200000)err('At most 200,000 transition rules are supported.');for(const t of s.transitions){
    if(!t||!['h','v'].includes(t.orientation)||!Array.isArray(t.from)||!Array.isArray(t.to)||t.from.length!==2||t.to.length!==2||![...t.from,...t.to].every(id=>ids.has(id))){err('Invalid transition: use h/v and two known input/output states.');continue;}
    if(t.from.every((v,i)=>v===t.to[i]))err('Identity transitions are not production steps.');
    const k=JSON.stringify([t.orientation,t.from,t.to]);if(seen.has(k))err('Duplicate transition rule.');seen.add(k);
    if(t.id!==undefined){if(typeof t.id!=='string'||names.has(t.id))err('Transition IDs must be distinct strings.');names.add(t.id);}
  }}
  return errors.slice(0,30);
}
class Engine {
  constructor(system,options={}){
    const errors=validate(system);if(errors.length)throw Error(errors.join('\n'));
    this.system=JSON.parse(JSON.stringify(system));this.record=options.record!==false;this.historyLimit=options.historyLimit??20000;
    this.initial=new Set(system.initialStates);this.states=new Map(system.states.map(s=>[s.id,s]));
    this.aff=new Map();this.neighbor=new Map();this.rules=new Map();
    for(const a of system.affinities){this.aff.set(JSON.stringify([a.orientation,a.first,a.second]),a.strength);if(!a.strength)continue;
      const add=(side,state,candidate)=>{if(!this.initial.has(candidate))return;const k=JSON.stringify([side,state]);if(!this.neighbor.has(k))this.neighbor.set(k,new Set());this.neighbor.get(k).add(candidate);};
      if(a.orientation==='h'){add('w',a.first,a.second);add('e',a.second,a.first);}else{add('n',a.first,a.second);add('s',a.second,a.first);}
    }
    system.transitions.forEach((r,i)=>{const k=JSON.stringify([r.orientation,...r.from]);if(!this.rules.has(k))this.rules.set(k,[]);this.rules.get(k).push({...r,index:i});});
    this.tiles=new Map();this.events=[];this.eventIndex=new Map();this.buckets=new Map();this.undoStack=[];
    this.rng=(Number(options.seed??1)>>>0)||1;this.seedValue=this.rng;this.steps=0;this.attachments=0;this.changes=0;this.transitionSteps=0;
    const p=system.seed;this.tiles.set(key(p.x,p.y),{x:p.x,y:p.y,state:p.state,remaining:system.burnout,used:0,history:this.record?[p.state]:undefined});
    this.bounds={minX:p.x,maxX:p.x,minY:p.y,maxY:p.y};this.refresh([p]);
  }
  affinity(o,a,b){return this.aff.get(JSON.stringify([o,a,b]))||0;}
  random(){let x=this.rng;x^=x<<13;x^=x>>>17;x^=x<<5;this.rng=x>>>0;return this.rng/4294967296;}
  addEvent(e,anchor){e.id=e.kind==='attach'?`a:${e.x},${e.y}:${e.state}`:`t:${e.orientation}:${e.x},${e.y}:${e.rule.index}`;if(this.eventIndex.has(e.id))return;
    this.eventIndex.set(e.id,this.events.length);this.events.push(e);if(!this.buckets.has(anchor))this.buckets.set(anchor,new Set());this.buckets.get(anchor).add(e.id);
  }
  removeEvent(id){const i=this.eventIndex.get(id);if(i===undefined)return;const last=this.events.pop();this.eventIndex.delete(id);if(i<this.events.length){this.events[i]=last;this.eventIndex.set(last.id,i);}}
  refresh(points){const dirty=new Set();for(const p of points){dirty.add(key(p.x,p.y));for(const [dx,dy]of dirs)dirty.add(key(p.x+dx,p.y+dy));}
    for(const k of dirty){for(const id of this.buckets.get(k)||[])this.removeEvent(id);this.buckets.delete(k);}
    for(const k of dirty){const [x,y]=k.split(',').map(Number),tile=this.tiles.get(k);
      if(!tile){const nb={w:this.tiles.get(key(x-1,y)),e:this.tiles.get(key(x+1,y)),n:this.tiles.get(key(x,y+1)),s:this.tiles.get(key(x,y-1))},candidate=new Set();
        for(const side of ['w','e','n','s'])if(nb[side])for(const id of this.neighbor.get(JSON.stringify([side,nb[side].state]))||[])candidate.add(id);
        for(const st of candidate){const strength=(nb.w?this.affinity('h',nb.w.state,st):0)+(nb.e?this.affinity('h',st,nb.e.state):0)+(nb.n?this.affinity('v',nb.n.state,st):0)+(nb.s?this.affinity('v',st,nb.s.state):0);
          if(strength>=this.system.temperature)this.addEvent({kind:'attach',x,y,state:st,strength},k);
        }
      }else for(const [o,dx,dy]of [['h',1,0],['v',0,-1]]){const second=this.tiles.get(key(x+dx,y+dy));if(!second)continue;
        for(const r of this.rules.get(JSON.stringify([o,tile.state,second.state]))||[]){if((r.to[0]!==tile.state&&tile.remaining===0)||(r.to[1]!==second.state&&second.remaining===0))continue;
          this.addEvent({kind:'transition',x,y,x2:x+dx,y2:y+dy,orientation:o,rule:r},k);
        }
      }
    }
  }
  choose(schedule='random'){
    if(!this.events.length)return null;if(schedule==='random')return this.events[Math.floor(this.random()*this.events.length)];
    const cmp=(a,b)=>a.x-b.x||a.y-b.y||(a.id<b.id?-1:a.id>b.id?1:0);let best=this.events[0];for(const e of this.events)if((schedule==='reverse'?cmp(e,best)>0:cmp(e,best)<0))best=e;return best;
  }
  step(schedule='random',eventId){const rngBefore=this.rng,e=eventId?this.events[this.eventIndex.get(eventId)]:this.choose(schedule);if(!e)return null;
    const points=e.kind==='attach'?[{x:e.x,y:e.y}]:[{x:e.x,y:e.y},{x:e.x2,y:e.y2}];
    const before=points.map(p=>{const t=this.tiles.get(key(p.x,p.y));return t?{...t,history:t.history?.slice()}:null;});
    const detail=e.kind==='attach'?{kind:e.kind,x:e.x,y:e.y,state:e.state,strength:e.strength}:{kind:e.kind,x:e.x,y:e.y,x2:e.x2,y2:e.y2,orientation:e.orientation,from:e.rule.from,to:e.rule.to,ruleId:e.rule.id||`rule-${e.rule.index}`};
    if(e.kind==='attach'){this.tiles.set(key(e.x,e.y),{x:e.x,y:e.y,state:e.state,remaining:this.system.burnout,used:0,history:this.record?[e.state]:undefined});this.attachments++;this.bounds.minX=Math.min(this.bounds.minX,e.x);this.bounds.maxX=Math.max(this.bounds.maxX,e.x);this.bounds.minY=Math.min(this.bounds.minY,e.y);this.bounds.maxY=Math.max(this.bounds.maxY,e.y);}
    else {for(let i=0;i<2;i++){const p=points[i],t=this.tiles.get(key(p.x,p.y));if(t.state!==e.rule.to[i]){t.state=e.rule.to[i];t.remaining--;t.used++;this.changes++;if(this.record)t.history.push(t.state);}}this.transitionSteps++;}
    this.steps++;if(this.record){this.undoStack.push({points,before,rngBefore,detail});if(this.undoStack.length>this.historyLimit)this.undoStack.shift();}
    this.lastEvent=detail;this.refresh(points);return detail;
  }
  undo(){const u=this.undoStack.pop();if(!u)return false;for(let i=0;i<u.points.length;i++){const p=u.points[i],k=key(p.x,p.y),t=this.tiles.get(k);if(u.before[i]){this.changes-=t.used-u.before[i].used;this.tiles.set(k,u.before[i]);}else{this.tiles.delete(k);this.attachments--;}}
    if(u.detail.kind==='transition')this.transitionSteps--;this.steps--;this.rng=u.rngBefore;this.lastEvent=this.undoStack.at(-1)?.detail||null;
    this.bounds={minX:Infinity,maxX:-Infinity,minY:Infinity,maxY:-Infinity};for(const t of this.tiles.values()){this.bounds.minX=Math.min(this.bounds.minX,t.x);this.bounds.maxX=Math.max(this.bounds.maxX,t.x);this.bounds.minY=Math.min(this.bounds.minY,t.y);this.bounds.maxY=Math.max(this.bounds.maxY,t.y);}this.refresh(u.points);return true;
  }
  summary(){const b=this.bounds;let maxUsed=0;for(const t of this.tiles.values())maxUsed=Math.max(maxUsed,t.used);
    const width=b.maxX-b.minX+1,height=b.maxY-b.minY+1,ex=this.system.metadata?.expected;
    return {steps:this.steps,tiles:this.tiles.size,attachments:this.attachments,transitionSteps:this.transitionSteps,stateChanges:this.changes,maxUsed,width,height,bounds:{...b},legalMoves:this.events.length,terminal:!this.events.length,rectangle:this.tiles.size===width*height,targetMatches:ex?width===ex.width&&height===ex.height&&this.tiles.size===ex.width*ex.height:null};
  }
  snapshot(){return {format:'ta-run/v1',system:this.system,randomSeed:this.seedValue,rng:this.rng,summary:this.summary(),tiles:[...this.tiles.values()],note:'Observation of one execution; not a proof of unique assembly or burnout robustness.'};}
}
TA.validate=validate;TA.Engine=Engine;TA.key=key;
if(typeof module!=='undefined'&&module.exports)module.exports=TA;
})(typeof globalThis!=='undefined'?globalThis:this);
