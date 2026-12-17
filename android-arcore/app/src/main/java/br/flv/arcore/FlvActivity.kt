package br.flv.arcore

import android.Manifest
import android.app.Activity
import android.content.Intent
import android.content.pm.PackageManager
import android.net.Uri
import android.os.Bundle
import android.webkit.ValueCallback
import android.widget.Toast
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
    private var uploadCallback: ValueCallback<Array<Uri>>? = null
    private var pendingSaveContent: String? = null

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

        // Backup/exportacao dentro do app: download de blob nao funciona
        // em WebView sem isto. O usuario escolhe onde salvar (SAF).
        @JavascriptInterface
        fun saveFile(name: String, content: String, type: String) {
            runOnUiThread {
                pendingSaveContent = content
                val i = Intent(Intent.ACTION_CREATE_DOCUMENT)
                i.addCategory(Intent.CATEGORY_OPENABLE)
                i.type = if (type.isBlank()) "text/plain" else type
                i.putExtra(Intent.EXTRA_TITLE, name)
                @Suppress("DEPRECATION")
                startActivityForResult(i, 43)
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

            // Restaurar backup / importar XML / foto: sem isto o
            // <input type=file> nao abre nada dentro do app.
            override fun onShowFileChooser(
                view: WebView?,
                callback: ValueCallback<Array<Uri>>?,
                params: FileChooserParams?
            ): Boolean {
                uploadCallback?.onReceiveValue(null)
                uploadCallback = callback
                return try {
                    @Suppress("DEPRECATION")
                    startActivityForResult(params!!.createIntent(), 44)
                    true
                } catch (e: Exception) {
                    uploadCallback = null
                    false
                }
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
        if (requestCode == 44) {
            val result = if (resultCode == RESULT_OK)
                WebChromeClient.FileChooserParams.parseResult(resultCode, data) else null
            uploadCallback?.onReceiveValue(result)
            uploadCallback = null
            return
        }
        if (requestCode == 43) {
            val content = pendingSaveContent
            pendingSaveContent = null
            if (resultCode == RESULT_OK && data?.data != null && content != null) {
                try {
                    contentResolver.openOutputStream(data.data!!)?.use {
                        it.write(content.toByteArray(Charsets.UTF_8))
                    }
                    Toast.makeText(this, "Arquivo salvo", Toast.LENGTH_SHORT).show()
                } catch (e: Exception) {
                    Toast.makeText(this, "Nao consegui salvar o arquivo", Toast.LENGTH_LONG).show()
                }
            }
            return
        }
        if (requestCode == 42 && resultCode == RESULT_OK && data != null) {
            val vol = data.getDoubleExtra("volume", 0.0)
            val kg = data.getDoubleExtra("kg", 0.0)
            val alt = data.getDoubleExtra("altura", 0.0)
            val pico = data.getDoubleExtra("pico", 0.0)
            val dens = data.getDoubleExtra("densidadeCalibrada", 0.0)
            val produto = (data.getStringExtra("produto") ?: "").replace("'", "")
            val origem = (data.getStringExtra("origem") ?: "").replace("'", "")
            val malha = (data.getStringExtra("malha") ?: "").replace("'", "")
            val arranjo = (data.getStringExtra("arranjo") ?: "").replace("'", "")
            val js = "window.flvScanResult && window.flvScanResult({volume:$vol,kg:$kg,altura:$alt,pico:$pico,densidadeCalibrada:$dens,produto:'$produto',origem:'$origem',malha:'$malha',arranjo:'$arranjo'})"
            web.evaluateJavascript(js, null)
        }
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (web.canGoBack()) web.goBack() else super.onBackPressed()
    }
}
