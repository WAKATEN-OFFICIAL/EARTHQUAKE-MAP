import sys,types,math,base64,asyncio,js
from pyodide.ffi import create_proxy as P
cv=js.document.getElementById('c');g=cv.getContext('2d');app_widgets=[]
class E:
    def __init__(s,*n):s.n=set(n)
    def __getattr__(s,k):
        v=E(k);setattr(s,k,v);return v
    def __or__(s,o):return E(*s.n,*o.n)
    def __call__(s,*a,**k):return E()
    def __bool__(s):return False
    def __and__(s,o):return False
    __rand__=__and__
    def __invert__(s):return s
Qt=E()
class Sig:
    def __init__(s):s.f=[]
    def connect(s,f):s.f.append(f)
    def emit(s,*a):
        for f in s.f:
            try:f(*a)
            except TypeError:f()
class D:
    def __init__(s,*a,**k):pass
    def __getattr__(s,k):
        if k.startswith('__'):raise AttributeError(k)
        return E()
class QPointF:
    def __init__(s,x=0,y=0):s._x,s._y=x,y
    def x(s):return s._x
    def y(s):return s._y
    def toPoint(s):return s
    def __add__(s,o):return QPointF(s._x+o._x,s._y+o._y)
    def __sub__(s,o):return QPointF(s._x-o._x,s._y-o._y)
class QRectF:
    def __init__(s,x=0,y=0,w=0,h=0):
        if isinstance(x,QPointF):x,y,w,h=x._x,x._y,y._x-x._x,y._y-x._y
        s.r=(x,y,w,h)
    def x(s):return s.r[0]
    def y(s):return s.r[1]
    left,top=x,y
    def width(s):return s.r[2]
    def height(s):return s.r[3]
    def right(s):return s.r[0]+s.r[2]
    def bottom(s):return s.r[1]+s.r[3]
    def center(s):return QPointF(s.x()+s.width()/2,s.y()+s.height()/2)
    def topLeft(s):return QPointF(s.x(),s.y())
    def adjusted(s,a,b,c,d):x,y,w,h=s.r;return QRectF(x+a,y+b,w-a+c,h-b+d)
    def translated(s,a,b=None):
        if b is None:a,b=a._x,a._y
        x,y,w,h=s.r;return QRectF(x+a,y+b,w,h)
    def contains(s,p):return s.x()<=p._x<=s.right() and s.y()<=p._y<=s.bottom()
    def united(s,o):
        x,y=min(s.x(),o.x()),min(s.y(),o.y());return QRectF(x,y,max(s.right(),o.right())-x,max(s.bottom(),o.bottom())-y)
class QPolygonF(list):pass
class QColor:
    def __init__(s,a=0,b=None,c=0,d=255):
        if isinstance(a,QColor):s.v=a.v[:]
        elif isinstance(a,str):
            h=a[1:];o=int(h[:2],16) if len(h)==8 else 255;h=h[-6:];s.v=[int(h[i:i+2],16) for i in (0,2,4)]+[o]
        else:s.v=[a,b or 0,c,d]
    def setAlpha(s,a):s.v[3]=a
    def lighter(s,f=150):return QColor(*[min(255,int(v*f/100)) for v in s.v[:3]],s.v[3])
    def darker(s,f=200):return s.lighter(10000/f)
    def css(s):r,gg,b,a=s.v;return f'rgba({r},{gg},{b},{a/255})'
class QLinearGradient:
    def __init__(s,*a):
        if len(a)==2:a=(a[0]._x,a[0]._y,a[1]._x,a[1]._y)
        s.a,s.s=a,[]
    def setColorAt(s,p,c):s.s.append((p,c))
    def css(s):
        o=g.createLinearGradient(*s.a)
        for p,c in s.s:o.addColorStop(p,c.css())
        return o
class QBrush:
    def __init__(s,c=None,*a):s.c=c if isinstance(c,(QColor,QLinearGradient)) else None
class QPen:
    def __init__(s,c=None,w=1,style=None,cap=None,join=None):
        s.none=isinstance(c,E);s.c=QColor(0,0,0) if c is None or s.none else c
        if isinstance(s.c,QBrush):s.c=s.c.c
        s.w,s.cos=w,False;s.cap='round' if cap and 'RoundCap' in cap.n else 'square';s.join='round' if join and 'RoundJoin' in join.n else 'miter'
    def setCosmetic(s,v):s.cos=v
    def setCapStyle(s,c):s.cap='round' if 'RoundCap' in c.n else 'square'
    def setJoinStyle(s,j):s.join='round' if 'RoundJoin' in j.n else 'miter'
class QPainterPath:
    def __init__(s,p=None):s.p=js.Path2D.new();s.rule='evenodd';s.rects=[];p and s.moveTo(p)
    def moveTo(s,a,b=None):s.p.moveTo(*((a,b) if b is not None else (a._x,a._y)))
    def lineTo(s,a,b=None):s.p.lineTo(*((a,b) if b is not None else (a._x,a._y)))
    def closeSubpath(s):s.p.closePath()
    def addRect(s,*a):r=a[0].r if len(a)==1 else a;s.rects.append(r);s.p.rect(*r)
    def united(s,o):
        R=sorted(s.rects+o.rects);n=QPainterPath();n.rects=R;x,y=R[0][:2]
        n.p.moveTo(x,y);n.p.lineTo(R[-1][0]+R[-1][2],y)
        for X,Y,w,h in reversed(R):n.p.lineTo(X+w,Y+h);n.p.lineTo(X,Y+h)
        n.p.closePath();return n
    def addPolygon(s,q):
        for i,p in enumerate(q):(s.lineTo if i else s.moveTo)(p)
    def addPath(s,o):s.p.addPath(o.p)
    def setFillRule(s,r):s.rule='evenodd' if 'OddEvenFill' in r.n else 'nonzero'
class QTransform:
    def __init__(s,a=1,b=0,c=0,d=1,e=0,f=0):s.m=js.DOMMatrix.new();s.m.a,s.m.b,s.m.c,s.m.d,s.m.e,s.m.f=a,b,c,d,e,f
    def translate(s,x,y):s.m.translateSelf(x,y);return s
    def scale(s,x,y):s.m.scaleSelf(x,y);return s
class QFont:
    Weight=E();StyleHint=E()
    def __init__(s,fam='',pt=12,weight=None,*a):s.px=pt*4/3;s.b=bool(weight is not None and (not isinstance(weight,E) or 'Bold' in weight.n))
    def setPixelSize(s,v):s.px=v
    def setPointSize(s,v):s.px=v*4/3
    def setPointSizeF(s,v):s.px=v*4/3
    def setBold(s,v):s.b=v
    def __getattr__(s,k):return E()
    def css(s):return f"{'bold ' if s.b else ''}{s.px}px 'Hiragino Sans','Hiragino Kaku Gothic ProN',sans-serif"
class Metrics:
    def __init__(s,f):s.f=f
    def horizontalAdvance(s,t):g.font=s.f.css();return g.measureText(t).width
    def ascent(s):return s.f.px*.9
    def descent(s):return s.f.px*.25
    def height(s):return s.f.px*1.2
class QPainter:
    RenderHint=E()
    def __init__(s,w=None):s.pen=QPen();s.br=None;s.font=QFont();s.st=[];s.clip=False;g.save()
    def end(s):
        s.setClipping(False);g.restore()
    def __del__(s):s.end()
    def setRenderHint(s,*a):pass
    def save(s):s.st.append((s.pen,s.br,s.font,s.clip));g.save();s.clip=False
    def restore(s):s.setClipping(False);g.restore();s.pen,s.br,s.font,s.clip=s.st.pop()
    def setPen(s,p):s.pen=p if isinstance(p,QPen) else QPen(p)
    def setBrush(s,b):s.br=b.c if isinstance(b,QBrush) else (None if isinstance(b,E) else b)
    def setFont(s,f):s.font=f
    def fontMetrics(s):return Metrics(s.font)
    def translate(s,a,b=None):g.translate(*((a,b) if b is not None else (a._x,a._y)))
    def scale(s,x,y):g.scale(x,y)
    def rotate(s,d):g.rotate(math.radians(d))
    def setOpacity(s,v):g.globalAlpha=v
    def setWorldTransform(s,t,combine=False):
        if not combine:g.setTransform(W.base)
        g.transform(t.m.a,t.m.b,t.m.c,t.m.d,t.m.e,t.m.f)
    def setClipRect(s,*a):s.setClipPath(None,*a)
    def setClipPath(s,path,*a):
        s.setClipping(False);g.save();s.clip=True
        if path:g.clip(path.p,path.rule)
        else:
            g.beginPath();g.rect(*(a[0].r if len(a)==1 or not isinstance(a[0],(int,float)) else a[:4]));g.clip()
    def setClipping(s,v):
        if not v and s.clip:g.restore();s.clip=False
    def drawPath(s,path):
        if s.br:g.fillStyle=s.br.css();g.fill(path.p,path.rule)
        p=s.pen
        if not p.none:
            g.strokeStyle=p.c.css();g.lineCap=p.cap;g.lineJoin=p.join
            g.lineWidth=(p.w or 1)/(abs(g.getTransform().a/W.base.a) if p.cos or not p.w else 1)
            g.stroke(path.p)
    def _shape(s,f):q=QPainterPath();f(q);s.drawPath(q)
    def drawRect(s,*a):s._shape(lambda q:q.addRect(*a))
    def drawRoundedRect(s,*a):
        r,rest=(a[0].r,a[1:]) if isinstance(a[0],QRectF) else (a[:4],a[4:])
        s._shape(lambda q:q.p.roundRect(*r,rest[0]))
    def drawEllipse(s,*a):
        if len(a)==3:c,rx,ry=a;x,y=c._x,c._y
        else:X,Y,w,h=a[0].r if len(a)==1 else a;rx,ry,x,y=w/2,h/2,X+w/2,Y+h/2
        s._shape(lambda q:q.p.ellipse(x,y,rx,ry,0,0,7))
    def drawPolygon(s,q,*a):s._shape(lambda o:(o.addPolygon(q),o.closeSubpath()))
    def drawPolyline(s,q):
        b,s.br=s.br,None;s._shape(lambda o:o.addPolygon(q));s.br=b
    def drawLine(s,*a):
        if len(a)==4:a=(QPointF(*a[:2]),QPointF(*a[2:]))
        s.drawPolyline(a)
    def fillRect(s,*a):
        r=a[0].r if len(a)==2 else a[:4];c=a[-1];c=c.c if isinstance(c,QBrush) else c
        g.fillStyle=c.css();g.fillRect(*r)
    def fillPath(s,path,c):g.fillStyle=(c.c if isinstance(c,QBrush) else c).css();g.fill(path.p,path.rule)
    def drawText(s,*a):
        g.font=s.font.css();g.fillStyle=s.pen.c.css();g.textAlign='left';g.textBaseline='alphabetic';t=a[-1]
        if len(a)==2:return g.fillText(t,a[0]._x,a[0]._y)
        if len(a)==3 and not isinstance(a[0],QRectF):return g.fillText(t,a[0],a[1])
        x,y,w,h=a[0].r if len(a)==3 else a[:4];n=a[-2].n
        al='center' if n&{'AlignCenter','AlignHCenter'} else 'right' if 'AlignRight' in n else 'left'
        g.textAlign=al;x+={'left':0,'center':w/2,'right':w}[al]
        L=t.split('\n');lh=s.font.px*1.25
        top=y+(h-lh*len(L))/2 if n&{'AlignCenter','AlignVCenter'} else y+h-lh*len(L) if 'AlignBottom' in n else y
        g.textBaseline='middle'
        for i,l in enumerate(L):g.fillText(l,x,top+lh*(i+.5))
class QWidget(D):
    def __init__(s,*a):s.dirty=True;app_widgets.append(s)
    def width(s):return W.w
    def height(s):return W.h
    def rect(s):return QRectF(0,0,W.w,W.h)
    def update(s,*a):s.dirty=True
    def show(s):
        if hasattr(s,'paintEvent'):W.main=s;tick()
    def isFullScreen(s):return True
    def isMaximized(s):return True
class W:main=None;base=None;w=960;h=540
def tick(*a):
    m=W.main
    if m and m.dirty:
        m.dirty=False;a=cv.width/cv.height
        W.w,W.h=(int(540*a),540) if a>1 else (540,int(540/a));k=cv.width/W.w
        g.setTransform(k,0,0,cv.height/W.h,0,0);W.base=g.getTransform();g.clearRect(0,0,W.w,W.h)
        try:m.paintEvent(None)
        except Exception:import traceback;traceback.print_exc()
    js.requestAnimationFrame(TICK)
TICK=P(tick)
class QTimer:
    def __init__(s,*a,singleShot=False,interval=0):s.timeout=Sig();s.h=None;s.ms=interval;s.one=singleShot;s.cb=P(s._fire)
    def _fire(s,*a):
        if s.one:s.h=None
        s.timeout.emit()
    def setSingleShot(s,v):s.one=v
    def setInterval(s,v):s.ms=v
    def start(s,ms=None):
        s.stop();s.ms=ms if ms is not None else s.ms
        s.h=(js.setTimeout if s.one else js.setInterval)(s.cb,s.ms)
    def stop(s):
        if s.h is not None:js.clearTimeout(s.h)
        s.h=None
    def isActive(s):return s.h is not None
    @staticmethod
    def singleShot(ms,f):asyncio.get_event_loop().call_later(ms/1000,f)
class QUrl(str):
    fromLocalFile=classmethod(lambda c,p:c(p))
    def toString(s):return str(s)
class QNetworkRequest(D):
    def __init__(s,u):s.u=str(u)
class Reply(D):
    def __init__(s):s.finished=Sig();s.data=b'';s.err=None
    def error(s):return QNetworkReply.NetworkError.NoError if s.err is None else s.err
    def errorString(s):return str(s.err)
    def readAll(s):return s.data
class QNetworkReply:NetworkError=E()
class QNetworkAccessManager(D):
    def __init__(s,*a):s.finished=Sig()
    def get(s,req):
        r=Reply()
        async def run():
            try:
                x=await js.fetch(req.u)
                if not x.ok:raise OSError(x.status)
                r.data=(await x.text()).encode()
            except Exception as e:r.err=e
            r.finished.emit();s.finished.emit(r)
        asyncio.ensure_future(run());return r
class QAbstractSocket:SocketState=E()
class QWebSocket(D):
    def __init__(s,*a):s.connected,s.disconnected,s.textMessageReceived,s.errorOccurred=Sig(),Sig(),Sig(),Sig();s.ws=None
    def open(s,u):
        s.ws and s.ws.close();w=s.ws=js.WebSocket.new(str(u))
        w.onopen=P(lambda e:s.connected.emit())
        w.onclose=P(lambda e:s.ws is w and s.disconnected.emit())
        w.onmessage=P(lambda e:s.textMessageReceived.emit(e.data))
    def close(s,*a):
        if s.ws:w,s.ws=s.ws,None;w.close();s.disconnected.emit()
    abort=close
    def state(s):return QAbstractSocket.SocketState.UnconnectedState if not s.ws or s.ws.readyState==3 else E()
    def errorString(s):return 'websocket'
class Audio(D):
    a=None;v=1
    def setSource(s,u):
        try:s.a=js.Audio.new('data:audio/'+{'mp3':'mpeg','m4a':'mp4','ogg':'ogg'}.get(str(u).split('.')[-1].lower(),'wav')+';base64,'+base64.b64encode(open(str(u),'rb').read()).decode())
        except OSError:s.a=None
    def play(s):
        if s.a:s.a.currentTime=0;s.a.play()
    def stop(s):s.a and s.a.pause()
class QAction(D):
    def __init__(s,text='',*a,checkable=False,checked=False):s.text=text if isinstance(text,str) else '';s.triggered,s.toggled=Sig(),Sig();s.ck,s.c=checkable,checked
    def setCheckable(s,v):s.ck=v
    def setChecked(s,v):s.c=v
    def isChecked(s):return s.c
    def pick(s,*a):
        if s.ck:s.c=not s.c;s.toggled.emit(s.c)
        s.triggered.emit(s.c)
class QMenu(D):
    def __init__(s,title='',*a):s.title=title if isinstance(title,str) else '';s.items=[]
    def addAction(s,a,f=None):
        a=a if isinstance(a,QAction) else QAction(a);f and a.triggered.connect(f);s.items.append(a);return a
    def addMenu(s,t):
        m=t if isinstance(t,QMenu) else QMenu(t);s.items.append(m);return m
    def exec(s,*a):
        def show(m):
            L=[]
            for i in m.items:
                if isinstance(i,QMenu):L.append((i.title+' ▶',lambda i=i:show(i)))
                else:L.append((('✓ ' if i.c else '')+i.text,i.pick))
            menu(L)
        show(s)
def menu(L):
    d=js.document.getElementById('m');d.innerHTML='';d.style.display='block'
    for t,f in [*L,('閉じる',lambda:None)]:
        b=js.document.createElement('button');b.textContent=t
        def go(e,f=f):d.style.display='none';f()
        b.onclick=P(go);d.appendChild(b)
class QPlainTextEdit(D):
    LineWrapMode=E()
    def setPlainText(s,t):menu([(l,lambda:None) for l in t.split('\n')[-80:]])
class QDialog(D):
    def exec(s):return 0
class QFileDialog(D):
    getOpenFileName=staticmethod(lambda *a:('',''))
class QApplication(D):
    quit=beep=staticmethod(lambda *a:None)
    def exec(s):return 0
def install():
    for n in ['','.QtCore','.QtGui','.QtNetwork','.QtWebSockets','.QtWidgets','.QtMultimedia']:
        m=types.ModuleType('PyQt6'+n);m.__dict__.update({k:v for k,v in globals().items() if k[0]=='Q'})
        m.QSoundEffect=m.QMediaPlayer=Audio;m.__getattr__=lambda k:D;sys.modules['PyQt6'+n]=m
