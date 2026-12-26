import UIKit
import WebKit
class Files: NSObject, WKURLSchemeHandler {
  func webView(_ w: WKWebView, start t: WKURLSchemeTask) {
    let u = t.request.url!
    let f = Bundle.main.bundleURL.appendingPathComponent("Web" + u.path)
    let types = ["html":"text/html; charset=utf-8","js":"text/javascript","mjs":"text/javascript","wasm":"application/wasm","json":"application/json"]
    let d = (try? Data(contentsOf: f)) ?? Data()
    t.didReceive(HTTPURLResponse(url: u, statusCode: d.isEmpty ? 404 : 200, httpVersion: nil, headerFields: ["Content-Type": types[f.pathExtension] ?? "application/octet-stream"])!)
    t.didReceive(d); t.didFinish()
  }
  func webView(_ w: WKWebView, stop t: WKURLSchemeTask) {}
}
class VC: UIViewController {
  override var prefersStatusBarHidden: Bool { true }
  override func viewDidLoad() {
    let c = WKWebViewConfiguration()
    c.setURLSchemeHandler(Files(), forURLScheme: "app")
    c.mediaTypesRequiringUserActionForPlayback = []
    let w = WKWebView(frame: view.bounds, configuration: c)
    w.autoresizingMask = [.flexibleWidth, .flexibleHeight]
    view.addSubview(w)
    w.load(URLRequest(url: URL(string: "app://local/index.html")!))
  }
}
class App: UIResponder, UIApplicationDelegate {
  var window: UIWindow?
  func application(_ a: UIApplication, didFinishLaunchingWithOptions o: [UIApplication.LaunchOptionsKey: Any]?) -> Bool {
    a.isIdleTimerDisabled = true
    window = UIWindow(frame: UIScreen.main.bounds)
    window!.rootViewController = VC()
    window!.makeKeyAndVisible()
    return true
  }
}
UIApplicationMain(CommandLine.argc, CommandLine.unsafeArgv, nil, NSStringFromClass(App.self))
