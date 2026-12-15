// FLV Operação — cache offline com atualização garantida.
// A página (index.html) é buscada primeiro na rede: se houver versão nova,
// ela entra na hora ao abrir/atualizar. Sem internet, usa a cópia guardada.
// Antes era o contrário (cache primeiro) e o app ficava preso na versão antiga.
const CACHE='flv-operacao-v4.10.0';
const FILES=['./','./index.html','./manifest.webmanifest','./icon-192.png','./icon-512.png'];
self.addEventListener('install',e=>{e.waitUntil(caches.open(CACHE).then(c=>c.addAll(FILES)).then(()=>self.skipWaiting()))});
self.addEventListener('activate',e=>{e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x!==CACHE).map(x=>caches.delete(x)))).then(()=>self.clients.claim()))});
self.addEventListener('fetch',e=>{
 if(e.request.method!=='GET')return;
 if(new URL(e.request.url).hostname==='api.github.com')return;
 const url=new URL(e.request.url);
 const isPage=e.request.mode==='navigate'||url.pathname.endsWith('/')||url.pathname.endsWith('/index.html');
 if(isPage){
  // Rede primeiro (sem cache HTTP), cópia guardada só se estiver offline
  e.respondWith(fetch(e.request,{cache:'no-store'}).then(r=>{
   if(r&&r.ok){const cp=r.clone();caches.open(CACHE).then(c=>c.put('./index.html',cp))}
   return r;
  }).catch(()=>caches.match('./index.html',{ignoreSearch:true})));
  return;
 }
 e.respondWith(caches.match(e.request,{ignoreSearch:true}).then(hit=>hit||fetch(e.request).then(r=>{
  if(r&&r.ok&&url.origin===location.origin){const cp=r.clone();caches.open(CACHE).then(c=>c.put(e.request,cp))}return r
 }).catch(()=>Response.error())));
});
