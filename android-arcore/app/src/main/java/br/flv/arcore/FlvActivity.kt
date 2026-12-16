package br.flv.arcore

import android.Manifest
import android.app.Activity
import android.content.Intent
import android.content.pm.PackageManager
import android.os.Bundle
import android.webkit.JavascriptInterface
import android.webkit.PermissionRequest
import android.webkit.WebChromeClient
import android.webkit.WebView
import android.webkit.WebViewClient

// FLV integrado: o app web roda dentro do aplicativo e o scanner AR e
// uma tela de camera interna. Sem link, sem recarregar: o volume volta
// direto pra tela que chamou (treino/inventario), no passo certo.
class FlvActivity : Activity() {
    private lateinit var web: WebView

    inner class Bridge {
        @JavascriptInterface
        fun scan(produto: String, densidade: Double, origem: String) {
            runOnUiThread {
                val i = Intent(this@FlvActivity, MainActivity::class.java)
                i.putExtra("produto", produto)
                i.putExtra("densidade", densidade)
                i.putExtra("origem", origem)
                i.putExtra("integrado", true)
                @Suppress("DEPRECATION")
                startActivityForResult(i, 42)
            }
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        web = WebView(this)
        web.settings.javaScriptEnabled = true
        web.settings.domStorageEnabled = true
        web.settings.mediaPlaybackRequiresUserGesture = false
        web.webViewClient = WebViewClient()
        web.webChromeClient = object : WebChromeClient() {
            override fun onPermissionRequest(request: PermissionRequest) {
                runOnUiThread { request.grant(request.resources) }
            }
        }
        web.addJavascriptInterface(Bridge(), "FlvNative")
        setContentView(web)
        val need = arrayOf(Manifest.permission.CAMERA, Manifest.permission.RECORD_AUDIO)
            .filter { checkSelfPermission(it) != PackageManager.PERMISSION_GRANTED }
        if (need.isNotEmpty()) requestPermissions(need.toTypedArray(), 7)
        web.loadUrl("https://joaocarlooffice-source.github.io/FLV-OPERA-O-/")
    }

    @Deprecated("Deprecated in Java")
    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (requestCode == 42 && resultCode == RESULT_OK && data != null) {
            val vol = data.getDoubleExtra("volume", 0.0)
            val kg = data.getDoubleExtra("kg", 0.0)
            val alt = data.getDoubleExtra("altura", 0.0)
            val pico = data.getDoubleExtra("pico", 0.0)
            val dens = data.getDoubleExtra("densidadeCalibrada", 0.0)
            val produto = (data.getStringExtra("produto") ?: "").replace("'", "")
            val origem = (data.getStringExtra("origem") ?: "").replace("'", "")
            val js = "window.flvScanResult && window.flvScanResult({volume:$vol,kg:$kg,altura:$alt,pico:$pico,densidadeCalibrada:$dens,produto:'$produto',origem:'$origem'})"
            web.evaluateJavascript(js, null)
        }
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (web.canGoBack()) web.goBack() else super.onBackPressed()
    }
}
