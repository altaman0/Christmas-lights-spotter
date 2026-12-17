/* Town route: a drive that covers every street in an area once, with as little doubling back as possible.
   Works on OpenStreetMap data from Overpass (out body; >; out skel). Respects one-way streets. */
(function(root){
"use strict";
const RAD=Math.PI/180;
function hav(a,b){const dl=(b[0]-a[0])*RAD,dn=(b[1]-a[1])*RAD,x=Math.sin(dl/2)**2+Math.cos(a[0]*RAD)*Math.cos(b[0]*RAD)*Math.sin(dn/2)**2;return 2*6371e3*Math.asin(Math.min(1,Math.sqrt(x)))}
const DRIVE=/^(trunk|primary|secondary|tertiary|unclassified|residential|living_street|trunk_link|primary_link|secondary_link|tertiary_link)$/;
const UNPAVED=/^(unpaved|gravel|dirt|ground|compacted|fine_gravel|grass|sand|earth|mud)$/;
function keepWay(t){if(!t||!DRIVE.test(t.highway||""))return false;
  if(/^(private|no)$/.test(t.access||"")||/^(private|no)$/.test(t.motor_vehicle||"")||/^(private|no)$/.test(t.vehicle||""))return false;
  if(t.area==="yes"||t.construction||t.highway==="construction")return false;
  if(t.highway==="unclassified"&&UNPAVED.test(t.surface||""))return false;
  return true}
function onewayOf(t){const o=String(t.oneway||"").toLowerCase();if(o==="yes"||o==="1"||o==="true")return 1;if(o==="-1"||o==="reverse")return -1;if(o==="no")return 0;if(t.junction==="roundabout"||t.junction==="circular")return 1;return 0}

/* ---------- graph ---------- */
function buildGraph(osm,bbox){const [S,W,N,E]=bbox;const nodes=new Map(),ways=[];
  for(const el of osm.elements||[]){if(el.type==="node")nodes.set(el.id,[el.lat,el.lon]);else if(el.type==="way"&&el.nodes&&keepWay(el.tags))ways.push(el)}
  const inB=id=>{const p=nodes.get(id);return !!p&&p[0]>=S&&p[0]<=N&&p[1]>=W&&p[1]<=E};
  const runs=[];
  for(const w of ways){let cur=[];for(const id of w.nodes){if(inB(id)){if(cur[cur.length-1]!==id)cur.push(id)}else{if(cur.length>1)runs.push({t:w.tags,ids:cur});cur=[]}}if(cur.length>1)runs.push({t:w.tags,ids:cur})}
  const use=new Map(),force=new Set();
  for(const r of runs){for(const id of r.ids)use.set(id,(use.get(id)||0)+1);force.add(r.ids[0]);force.add(r.ids[r.ids.length-1]);
    if(r.ids[0]===r.ids[r.ids.length-1]){const n=r.ids.length;force.add(r.ids[Math.floor(n/3)]);force.add(r.ids[Math.floor(2*n/3)])}}
  const vid=new Map(),V=[];const vx=id=>{let i=vid.get(id);if(i===undefined){i=V.length;vid.set(id,i);V.push(nodes.get(id))}return i};
  const isV=id=>force.has(id)||use.get(id)>1;
  const Ed=[];
  for(const r of runs){const ow=onewayOf(r.t),name=r.t.name||r.t.ref||"",hw=r.t.highway;let a=r.ids[0],c=[nodes.get(a)],len=0;
    for(let i=1;i<r.ids.length;i++){const id=r.ids[i],p=nodes.get(id);len+=hav(c[c.length-1],p);c.push(p);
      if(isV(id)){const A=vx(a),B=vx(id);if(A!==B&&len>0.5){if(ow===-1)Ed.push({a:B,b:A,len,c:c.slice().reverse(),name,ow:1,hw});else Ed.push({a:A,b:B,len,c,name,ow,hw})}a=id;c=[p];len=0}}}
  return keepStrong({V,E:Ed})}

function adjacency(G){const out=G.V.map(()=>[]),inn=G.V.map(()=>[]),und=G.V.map(()=>[]);
  G.E.forEach((e,i)=>{out[e.a].push([i,1,e.b]);inn[e.b].push([i,1,e.a]);und[e.a].push([i,1,e.b]);und[e.b].push([i,-1,e.a]);if(!e.ow){out[e.b].push([i,-1,e.a]);inn[e.a].push([i,-1,e.b])}});
  return {out,inn,und}}

/* keep the largest strongly connected piece, so every street can be reached and left without breaking a one-way rule */
function keepStrong(G){const n=G.V.length;if(!n)return G;const {out,inn}=adjacency(G);
  const seen=new Uint8Array(n),order=[];
  for(let s=0;s<n;s++){if(seen[s])continue;const st=[[s,0]];seen[s]=1;while(st.length){const top=st[st.length-1];const l=out[top[0]];if(top[1]<l.length){const w=l[top[1]++][2];if(!seen[w]){seen[w]=1;st.push([w,0])}}else{order.push(top[0]);st.pop()}}}
  const comp=new Int32Array(n).fill(-1);let nc=0;
  for(let k=order.length-1;k>=0;k--){const s=order[k];if(comp[s]>=0)continue;const st=[s];comp[s]=nc;while(st.length){const v=st.pop();for(const x of inn[v]){if(comp[x[2]]<0){comp[x[2]]=nc;st.push(x[2])}}}nc++}
  const size=new Float64Array(nc);for(const e of G.E)if(comp[e.a]===comp[e.b])size[comp[e.a]]+=e.len;
  let best=0;for(let i=1;i<nc;i++)if(size[i]>size[best])best=i;
  const map=new Int32Array(n).fill(-1),V=[];for(let i=0;i<n;i++)if(comp[i]===best){map[i]=V.length;V.push(G.V[i])}
  const E=[];for(const e of G.E)if(comp[e.a]===best&&comp[e.b]===best)E.push(Object.assign({},e,{a:map[e.a],b:map[e.b]}));
  return {V,E}}

/* ---------- shortest paths ---------- */
function heapPush(h,x){h.push(x);let i=h.length-1;while(i){const p=(i-1)>>1;if(h[p][0]<=h[i][0])break;[h[p],h[i]]=[h[i],h[p]];i=p}}
function heapPop(h){const top=h[0],last=h.pop();if(h.length){h[0]=last;let i=0;for(;;){const l=2*i+1,r=l+1;let m=i;if(l<h.length&&h[l][0]<h[m][0])m=l;if(r<h.length&&h[r][0]<h[m][0])m=r;if(m===i)break;[h[m],h[i]]=[h[i],h[m]];i=m}}return top}
function dijkstra(G,adj,src,stop){const n=G.V.length,d=new Float64Array(n).fill(Infinity),pe=new Int32Array(n).fill(-1),pd=new Int8Array(n),pv=new Int32Array(n).fill(-1);d[src]=0;const h=[[0,src]];
  while(h.length){const [dv,v]=heapPop(h);if(dv>d[v])continue;if(stop&&stop(v,dv))return {d,pe,pd,pv,hit:v};for(const [ei,dir,w] of adj[v]){const nd=dv+G.E[ei].len;if(nd<d[w]){d[w]=nd;pe[w]=ei;pd[w]=dir;pv[w]=v;heapPush(h,[nd,w])}}}
  return {d,pe,pd,pv,hit:-1}}
function pathSteps(sp,t){const s=[];let v=t;while(sp.pe[v]>=0){s.push([sp.pe[v],sp.pd[v]]);v=sp.pv[v]}return s.reverse()}
const allowed=(e,dir)=>!e.ow||dir===1;
const endOf=(e,dir)=>dir===1?e.b:e.a, startOf=(e,dir)=>dir===1?e.a:e.b;

/* ---------- method A: pair up odd junctions, then one Euler tour ---------- */
function methodA(G,adj,start,req){const n=G.V.length,deg=new Int32Array(n);
  const R=[];G.E.forEach((e,i)=>{if(!req||req[i])R.push(i)});const M=R.map(i=>({e:i,a:G.E[i].a,b:G.E[i].b,dup:false}));
  // join separate groups of streets with the shortest connecting drives
  const par=new Int32Array(n).map((_,i)=>i);const f=x=>{while(par[x]!==x){par[x]=par[par[x]];x=par[x]}return x};for(const i of R)par[f(G.E[i].a)]=f(G.E[i].b);
  const touched=new Uint8Array(n);for(const i of R){touched[G.E[i].a]=1;touched[G.E[i].b]=1}touched[start]=1;
  const inTree=new Set([f(start)]);const roots=new Set();for(let v=0;v<n;v++)if(touched[v])roots.add(f(v));
  while(inTree.size<roots.size){const d=new Float64Array(n).fill(Infinity),pe=new Int32Array(n).fill(-1),pv=new Int32Array(n).fill(-1),h=[];
    for(let v=0;v<n;v++)if(touched[v]&&inTree.has(f(v))){d[v]=0;h.push([0,v])}h.sort((a,b)=>a[0]-b[0]);let hit=-1;
    while(h.length){const [dv,v]=heapPop(h);if(dv>d[v])continue;if(touched[v]&&!inTree.has(f(v))){hit=v;break}for(const [ei,,w] of adj.und[v]){const nd=dv+G.E[ei].len;if(nd<d[w]){d[w]=nd;pe[w]=ei;pv[w]=v;heapPush(h,[nd,w])}}}
    if(hit<0)break;inTree.add(f(hit));let v=hit;while(pe[v]>=0){const e=G.E[pe[v]];M.push({e:pe[v],a:e.a,b:e.b,dup:true});v=pv[v]}}
  for(const x of M){deg[x.a]++;deg[x.b]++}
  const odd=[];for(let i=0;i<n;i++)if(deg[i]&1)odd.push(i);
  const m=odd.length,oi=new Int32Array(n).fill(-1);odd.forEach((v,i)=>oi[v]=i);
  const D=[];for(let i=0;i<m;i++){const sp=dijkstra(G,adj.und,odd[i]);const row=new Float64Array(m);for(let j=0;j<m;j++)row[j]=sp.d[odd[j]];D.push(row)}
  // greedy matching, then 2-opt swaps
  const pairs=[];for(let i=0;i<m;i++){const row=D[i];const idx=[];for(let j=0;j<m;j++)if(j!==i)idx.push(j);idx.sort((x,y)=>row[x]-row[y]);for(const j of idx.slice(0,25))if(i<j)pairs.push([row[j],i,j])}
  pairs.sort((x,y)=>x[0]-y[0]);const mate=new Int32Array(m).fill(-1);
  for(const [,i,j] of pairs)if(mate[i]<0&&mate[j]<0){mate[i]=j;mate[j]=i}
  for(let i=0;i<m;i++)if(mate[i]<0){let bj=-1,bd=Infinity;for(let j=0;j<m;j++)if(j!==i&&mate[j]<0&&D[i][j]<bd){bd=D[i][j];bj=j}if(bj>=0){mate[i]=bj;mate[bj]=i}}
  for(let pass=0,imp=true;imp&&pass<30;pass++){imp=false;for(let a=0;a<m;a++){const b=mate[a];if(b<a)continue;for(let c=a+1;c<m;c++){const d=mate[c];if(c===b||d<c)continue;const cur=D[a][b]+D[c][d];
      if(D[a][c]+D[b][d]+1e-6<cur){mate[a]=c;mate[c]=a;mate[b]=d;mate[d]=b;imp=true;break}
      if(D[a][d]+D[b][c]+1e-6<cur){mate[a]=d;mate[d]=a;mate[b]=c;mate[c]=b;imp=true;break}}}}
  for(let i=0;i<m;i++){const j=mate[i];if(j<0||j<i)continue;const t=odd[j];const sp=dijkstra(G,adj.und,odd[i],v=>v===t);for(const [ei] of pathSteps(sp,t)){const e=G.E[ei];M.push({e:ei,a:e.a,b:e.b,dup:true})}}
  const inc=G.V.map(()=>[]);M.forEach((x,k)=>{inc[x.a].push(k);inc[x.b].push(k)});const used=new Uint8Array(M.length),ptr=new Int32Array(n);
  // Hierholzer. The tour is built backwards, so prefer edges whose reverse use is legal.
  const st=[[start,-1,0]],circ=[];
  while(st.length){const top=st[st.length-1],v=top[0];const lst=inc[v];let pick=-1,pr=9;
    for(let q=ptr[v];q<lst.length;q++){const k=lst[q];if(used[k])continue;const x=M[k],e=G.E[x.e];const w=x.a===v?x.b:x.a;const dirFinal=(w===e.a&&v===e.b)?1:-1;const ok=allowed(e,dirFinal);const p=(ok?0:4)+(x.dup?1:0);if(p<pr){pr=p;pick=q;if(p===0)break}}
    while(ptr[v]<lst.length&&used[lst[ptr[v]]])ptr[v]++;
    if(pick<0){st.pop();if(top[1]>=0)circ.push([top[1],top[2]]);continue}
    const k=lst[pick];used[k]=1;const x=M[k],e=G.E[x.e];const w=x.a===v?x.b:x.a;const dirFinal=(w===e.a&&v===e.b)?1:-1;st.push([w,x.e,dirFinal])}
  // circ holds steps in final order? Steps were pushed when popped, i.e. reverse of construction = forward route from start.
  let steps=circ.slice();
  return fixRoute(G,adj,steps,start,req)}

/* replace illegal one-way moves, add missing one-way streets, trim the tail */
function fixRoute(G,adj,steps,start,req){let out=[];
  for(const [ei,dir] of steps){const e=G.E[ei];if(allowed(e,dir)){out.push([ei,dir]);continue}const u=startOf(e,dir),t=endOf(e,dir);const sp=dijkstra(G,adj.out,u,v=>v===t);out.push(...pathSteps(sp,t))}
  const cov=new Uint8Array(G.E.length);for(const [ei] of out)cov[ei]=1;
  for(let ei=0;ei<G.E.length;ei++){if(cov[ei]||(req&&!req[ei]))continue;const e=G.E[ei];const back=dijkstra(G,adj.out,e.b,v=>v===e.a);const loop=[[ei,1],...pathSteps(back,e.a)];
    let at=-1;for(let k=0;k<out.length;k++)if(endOf(G.E[out[k][0]],out[k][1])===e.a){at=k+1;break}if(at<0&&start===e.a)at=0;
    if(at<0){const sp=dijkstra(G,adj.out,endOf(G.E[out[out.length-1][0]],out[out.length-1][1]),v=>v===e.a);out.push(...pathSteps(sp,e.a),...loop)}else out.splice(at,0,...loop);for(const [x] of loop)cov[x]=1}
  return trim(G,out,req)}
function trim(G,out,req){const cnt=new Int32Array(G.E.length);for(const [ei] of out)cnt[ei]++;while(out.length&&(cnt[out[out.length-1][0]]>1||(req&&!req[out[out.length-1][0]]))){cnt[out[out.length-1][0]]--;out.pop()}return out}

/* ---------- method B: always take the nearest street not yet driven ---------- */
function methodB(G,adj,start,req){const n=G.V.length,cov=new Uint8Array(G.E.length),rem=new Int32Array(n);let left=0;
  G.E.forEach((e,i)=>{if(req&&!req[i]){cov[i]=1;return}rem[e.a]++;rem[e.b]++;left++});
  let v=start;const out=[];const take=(ei,dir)=>{out.push([ei,dir]);if(!cov[ei]){cov[ei]=1;left--;const e=G.E[ei];rem[e.a]--;rem[e.b]--}v=endOf(G.E[ei],dir)};
  let guard=0;while(left>0&&guard++<200000){let best=null,bs=Infinity;for(const [ei,dir,w] of adj.out[v]){if(cov[ei])continue;const r=rem[w]-1;const s=(r===0?2:r%2===1?0:1)+(G.E[ei].len/1e6);if(s<bs){bs=s;best=[ei,dir]}}
    if(best){take(best[0],best[1]);continue}
    const sp=dijkstra(G,adj.out,v,u=>rem[u]>0&&adj.out[u].some(x=>!cov[x[0]]));if(sp.hit<0)break;for(const [ei,dir] of pathSteps(sp,sp.hit))take(ei,dir)}
  return out}

const routeLen=(G,steps)=>steps.reduce((s,[ei])=>s+G.E[ei].len,0);

const RURAL=/^(trunk|primary|secondary|tertiary|unclassified)$/;
function xy(p,o){return [(p[1]-o[1])*RAD*6371e3*Math.cos(o[0]*RAD),(p[0]-o[0])*RAD*6371e3]}
/* split the streets into n areas of about equal length, by cutting the map in halves along its longer side */
function zones(G,ids,n,o){if(n<=1)return [ids];const it=ids.map(i=>{const e=G.E[i];const m=e.c[Math.floor(e.c.length/2)];return {i,q:xy(m,o),l:e.len}});
  let mx=[1e9,1e9],Mx=[-1e9,-1e9];for(const t of it){mx=[Math.min(mx[0],t.q[0]),Math.min(mx[1],t.q[1])];Mx=[Math.max(Mx[0],t.q[0]),Math.max(Mx[1],t.q[1])]}
  const ax=(Mx[0]-mx[0])>=(Mx[1]-mx[1])?0:1;it.sort((a,b)=>a.q[ax]-b.q[ax]);const tot=it.reduce((s,t)=>s+t.l,0),n1=Math.floor(n/2),want=tot*n1/n;
  let acc=0,k=0;while(k<it.length-1&&acc+it[k].l<=want){acc+=it[k].l;k++}
  return zones(G,it.slice(0,k).map(t=>t.i),n1,o).concat(zones(G,it.slice(k).map(t=>t.i),n-n1,o))}
function routeArea(G,adj,ids,startPt){const req=new Uint8Array(G.E.length);for(const i of ids)req[i]=1;
  const near=p=>{let bi=-1,bd=Infinity;for(const i of ids){const e=G.E[i];for(const v of [e.a,e.b]){const d=hav(p,G.V[v]);if(d<bd){bd=d;bi=v}}}return bi};
  const s=near(startPt);let best=methodB(G,adj,s,req),bl=routeLen(G,best),how="B";
  try{const st=methodA(G,adj,s,req);const la=routeLen(G,st);if(la<bl){best=st;bl=la;how="A"}}catch(e){}
  return {steps:best,how}}
function toPts(G,steps){const pts=[],seenE=new Uint8Array(G.E.length);let cum=0;
  steps.forEach(([ei,dir],k)=>{const e=G.E[ei];const c=dir===1?e.c:e.c.slice().reverse();const fresh=!seenE[ei];seenE[ei]=1;
    for(let i=pts.length?1:0;i<c.length;i++){if(pts.length)cum+=hav(pts[pts.length-1].p,c[i]);pts.push({p:c[i],d:cum,n:e.name,f:fresh})}});
  return {pts,total:cum}}
/* plan: n areas (1 = whole town in one drive). Long country roads at the edge are driven only when needed to get somewhere. */
function plan(osm,bbox,startPt,n){const G=buildGraph(osm,bbox);if(!G.E.length)throw new Error("No streets found in the area.");const adj=adjacency(G);
  const ids=[];G.E.forEach((e,i)=>{if(!(e.len>600&&RURAL.test(e.hw||"")))ids.push(i)});
  const o=G.V[0];const zs=zones(G,ids,Math.max(1,n|0),o);
  const parts=zs.map(z=>{const r=routeArea(G,adj,z,startPt);const t=toPts(G,r.steps);t.street=z.reduce((s,i)=>s+G.E[i].len,0);t.how=r.how;t._steps=r.steps;
    const c=t.pts.reduce((a,q)=>[a[0]+q.p[0],a[1]+q.p[1]],[0,0]);t.mid=[c[0]/t.pts.length,c[1]/t.pts.length];return t});
  // first part: the one nearest the start
  parts.sort((a,b)=>hav(startPt,a.pts[0].p)-hav(startPt,b.pts[0].p));
  return {parts,street:ids.reduce((s,i)=>s+G.E[i].len,0),total:parts.reduce((s,p)=>s+p.total,0),nEdges:ids.length,_G:G,_ids:ids}}

function gpx(r){const x=s=>String(s).replace(/[<&"]/g,c=>({"<":"&lt;","&":"&amp;",'"':"&quot;"}[c]));
  return '<?xml version="1.0" encoding="UTF-8"?>\n<gpx version="1.1" creator="Lights Spotter" xmlns="http://www.topografix.com/GPX/1/1">\n'+r.parts.map((p,i)=>'<trk><name>'+x("Yarrawonga streets, part "+(i+1))+'</name><trkseg>\n'+p.pts.map(q=>'<trkpt lat="'+q.p[0].toFixed(6)+'" lon="'+q.p[1].toFixed(6)+'"/>').join("\n")+'\n</trkseg></trk>').join("\n")+'\n</gpx>\n'}

root.TownRoute={plan,gpx,hav,buildGraph,keepWay,onewayOf};
})(typeof window!=="undefined"?window:globalThis);
