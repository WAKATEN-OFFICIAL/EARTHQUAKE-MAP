import sys,runpy,asyncio,qt
qt.install()
def patch(C):
    def ask(self):
        def pref():qt.menu([(p,lambda p=p:city(p)) for p in self.munis])
        def city(p):qt.menu([('（県全体）',lambda:self.set_location(p,None))]+[(c,lambda c=c:self.set_location(p,c)) for c in self.munis[p]])
        pref()
    C.ask_pref=ask
    C.show_log=lambda self:qt.menu([(t,lambda:None) for t in list(self.log_lines)[-80:]] or [('ログはまだありません',lambda:None)])
    def picker(key):
        def pick(self):
            i=qt.js.document.createElement('input');i.type='file';i.accept='audio/*,.wav,.mp3,.m4a'
            async def load():
                f=i.files.item(0);path='/data/'+key+'.'+f.name.split('.')[-1]
                open(path,'wb').write((await f.arrayBuffer()).to_bytes())
                self.settings[key]=path;sys.modules['__main__'].__dict__.get('save_settings',save)(self.settings)
            save=type(self).set_threshold.__globals__['save_settings']
            i.onchange=qt.P(lambda e:asyncio.ensure_future(load()));i.click();qt.keep=i
        return pick
    C.pick_sound=picker('sound');C.pick_ts_sound=picker('tsunami_sound')
    def idle(self,p,W,H):
        p.setPen(qt.QColor('#FFFFFF'));f=qt.QFont('',1,qt.QFont.Weight.Bold);f.setPixelSize(min(H*.055,W/21));p.setFont(f)
        p.drawText(qt.QRectF(0,0,W,H),qt.Qt.AlignmentFlag.AlignCenter,'緊急地震速報は発表されていません。')
    C._paint_idle=idle
    def press(*a):
        class V:
            def globalPos(s):return qt.QPointF()
            def pos(s):return qt.QPointF()
        W=qt.W.main;W.contextMenuEvent(V())
    qt.js.window.openMenu=qt.P(press)
init=qt.QWidget.__init__
def hooked(self,*a):
    if hasattr(self,'paintEvent'):patch(type(self))
    init(self,*a)
qt.QWidget.__init__=hooked
def resume():
    m=qt.W.main
    if m:
        m.ws.close();m.connected=False;m._connect();m._fetch_now();m.update()
qt.js.window.resume=qt.P(lambda *a:resume())
try:runpy.run_path('eew_display.py',run_name='__main__')
except SystemExit:pass
