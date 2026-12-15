package br.flv.arcore

import android.Manifest
import android.media.Image
import android.app.Activity
import android.content.Intent
import android.content.pm.PackageManager
import android.net.Uri
import android.opengl.GLES11Ext
import android.opengl.GLES20
import android.opengl.GLSurfaceView
import android.opengl.Matrix
import android.content.res.Configuration
import android.os.Bundle
import android.view.Gravity
import android.view.MotionEvent
import android.widget.Button
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.TextView
import android.widget.Toast
import com.google.ar.core.Anchor
import com.google.ar.core.DepthPoint
import com.google.ar.core.InstantPlacementPoint
import com.google.ar.core.Plane
import com.google.ar.core.Point
import com.google.ar.core.ArCoreApk
import com.google.ar.core.CameraConfig
import com.google.ar.core.CameraConfigFilter
import com.google.ar.core.Config
import com.google.ar.core.Coordinates2d
import com.google.ar.core.Frame
import com.google.ar.core.HitResult
import com.google.ar.core.Pose
import com.google.ar.core.Session
import com.google.ar.core.TrackingState
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.FloatBuffer
import javax.microedition.khronos.egl.EGLConfig
import javax.microedition.khronos.opengles.GL10
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sqrt
import java.util.EnumSet
import java.util.Locale

// FLV Scanner AR v1.6: relevo AO VIVO desde o 1o ponto, recortado (clip)
// pelo poligono dos cantos da banca. 1 ponto = marcador, 2 = linha,
// 3 = triangulo ja com relevo dentro, 4 = quadrilatero completo.
// Nenhum triangulo da malha sai do poligono (nada sobre corredor/vizinha).
// Amostragem celula->projecao (analise do Claude, 2026-12-15): cada celula
// da grade e projetada na tela e o depth e lido ali; filtros rejeitam fundo
// atras do plano da borda, ponto fora do poligono e altura implausivel.
// Nivel de referencia = BORDA da cuba; altura guardada = acima do FUNDO
// (borda + 0,04 m explicito). Volume = area do poligono x altura media das
// celulas validas de dentro; cobertura < 80% = "estimado", nao "medido".
class MainActivity : Activity(), GLSurfaceView.Renderer {
    private lateinit var glView: GLSurfaceView
    private lateinit var status: TextView
    private var session: Session? = null
    private var installRequested = false
    private var cameraTextureId = -1
    private val anchors = mutableListOf<Anchor>()
    private val tapQueue = mutableListOf<Pair<Float, Float>>()
    @Volatile private var lastResult: Triple<Double, Double, Double>? = null // vol, avgH, maxH
    private val gridX = 48
    private val gridY = 48 // grade densa 48x48 = 2.304 celulas (~1,9 cm cada)
    private val depthCells = FloatArray(gridX * gridY) { -1f }
    private val depthSamples = FloatArray(gridX * gridY * 8) { -1f } // janela temporal 8 frames
    private val depthSampleCount = IntArray(gridX * gridY)
    private val depthSampleIdx = IntArray(gridX * gridY)
    private val depthRejectStreak = IntArray(gridX * gridY)
    private val depthLocked = BooleanArray(gridX * gridY) // estavel (nao congelado)
    private var centerAnchor: Anchor? = null
    private fun resetDepth() {
        depthCells.fill(-1f); depthSamples.fill(-1f)
        depthSampleCount.fill(0); depthSampleIdx.fill(0)
        depthRejectStreak.fill(0); depthLocked.fill(false)
    }
    private var depthFrameCount = 0
    private var product = ""
    private var density = 350.0

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        product = intent?.data?.getQueryParameter("produto") ?: ""
        density = intent?.data?.getQueryParameter("densidade")?.toDoubleOrNull() ?: 350.0
        val root = FrameLayout(this)
        glView = GLSurfaceView(this)
        glView.preserveEGLContextOnPause = true
        glView.setEGLContextClientVersion(2)
        glView.setRenderer(this)
        glView.renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
        glView.setOnTouchListener { _, e ->
            if (e.action == MotionEvent.ACTION_DOWN) synchronized(tapQueue) { tapQueue.add(e.x to e.y) }
            true
        }
        root.addView(glView, glLayoutParams())
        status = TextView(this).apply {
            text = "Scanner v1.6 · Aponte os 4 cantos da BORDA da cuba (não em cima do produto).\nFique a 0,6–1,2 m da banca, câmera inclinada. O relevo nasce ao vivo a cada ponto."
            setTextColor(0xFFFFFFFF.toInt()); textSize = 15f
            setBackgroundColor(0x99000000.toInt()); setPadding(28, 20, 28, 20)
        }
        root.addView(status, FrameLayout.LayoutParams(-1, -2, Gravity.TOP))
        // Versao SEMPRE visivel na tela (inclusive no print): acaba a duvida
        // de qual APK esta rodando no aparelho.
        val versionBadge = TextView(this).apply {
            text = "Scanner v1.6"
            setTextColor(0xFFFFFFFF.toInt()); textSize = 16f
            setBackgroundColor(0xFF075E43.toInt()); setPadding(24, 10, 24, 10)
        }
        root.addView(versionBadge, FrameLayout.LayoutParams(-2, -2, Gravity.BOTTOM or Gravity.END).apply {
            setMargins(0, 0, 24, 170)
        })
        val bar = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER }
        val clear = Button(this).apply { text = "Limpar"; setOnClickListener { clearPoints() } }
        val undo = Button(this).apply { text = "Desfazer ponto"; setOnClickListener { undoPoint() } }
        val send = Button(this).apply { text = "Enviar volume ao FLV"; setOnClickListener { sendToFlv() } }
        bar.addView(clear); bar.addView(undo); bar.addView(send)
        root.addView(bar, FrameLayout.LayoutParams(-1, -2, Gravity.BOTTOM))
        setContentView(root)
        if (checkSelfPermission(Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED)
            requestPermissions(arrayOf(Manifest.permission.CAMERA), 1)
    }

    // imagem 3:4 em pe, 4:3 deitado: segue a orientacao do celular
    private fun glLayoutParams(): FrameLayout.LayoutParams {
        val dm = resources.displayMetrics
        val portrait = dm.heightPixels >= dm.widthPixels
        return if (portrait) FrameLayout.LayoutParams(dm.widthPixels, dm.widthPixels * 4 / 3, Gravity.CENTER)
        else FrameLayout.LayoutParams(dm.heightPixels * 4 / 3, dm.heightPixels, Gravity.CENTER)
    }
    override fun onConfigurationChanged(newConfig: Configuration) {
        super.onConfigurationChanged(newConfig)
        glView.layoutParams = glLayoutParams()
    }
    private fun clearPoints() {
        synchronized(anchors) { anchors.forEach { it.detach() }; anchors.clear() }
        centerAnchor?.detach(); centerAnchor = null
        resetDepth(); lastResult = null
        status.text = "Pontos limpos. Toque nos 4 cantos da BORDA da cuba, não no produto."
    }
    private fun undoPoint() {
        val total = synchronized(anchors) {
            if (anchors.isNotEmpty()) anchors.removeAt(anchors.size - 1).detach()
            anchors.size
        }
        // desfazer volta um estagio e o relevo recomeca na hora no poligono menor
        if (total < 4) { centerAnchor?.detach(); centerAnchor = null; resetDepth(); lastResult = null }
        updateStatus()
    }

    private fun sendToFlv() {
        val r = lastResult
        if (r == null) { Toast.makeText(this, "Marque os 4 cantos e gire em volta para mapear o relevo (ou toque 3 pontos da pilha)", Toast.LENGTH_LONG).show(); return }
        val kg = r.first * density
        val url = "https://joaocarlooffice-source.github.io/FLV-OPERA-O-/" +
            "?aba=balanco&abrirSessao=1&volume=${"%.3f".format(Locale.US, r.first)}&kg=${"%.1f".format(Locale.US, kg)}&altura=${"%.2f".format(Locale.US, r.second)}&pico=${"%.2f".format(Locale.US, r.third)}" +
            (if (product.isNotEmpty()) "&produto=${Uri.encode(product)}" else "") + "#balanco"
        startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(url)))
    }

    override fun onResume() {
        super.onResume()
        if (session == null) {
            try {
                when (ArCoreApk.getInstance().requestInstall(this, !installRequested)) {
                    ArCoreApk.InstallStatus.INSTALL_REQUESTED -> { installRequested = true; return }
                    else -> {}
                }
                session = Session(this).also { s ->
                    try {
                        val filter = CameraConfigFilter(s)
                            .setTargetFps(EnumSet.of(CameraConfig.TargetFps.TARGET_FPS_30))
                        val best = s.getSupportedCameraConfigs(filter)
                            .minByOrNull { kotlin.math.abs(it.imageSize.width.toFloat() / it.imageSize.height - 4f / 3f) }
                        if (best != null) s.cameraConfig = best
                    } catch (e: Exception) {}
                    val cfg = Config(s)
                    if (s.isDepthModeSupported(Config.DepthMode.AUTOMATIC))
                        cfg.depthMode = Config.DepthMode.AUTOMATIC
                    cfg.updateMode = Config.UpdateMode.LATEST_CAMERA_IMAGE
                    s.configure(cfg)
                }
            } catch (e: Exception) {
                status.text = "ARCore indisponível: ${e.message}"; return
            }
        }
        try { session?.resume() } catch (e: Exception) { status.text = "Erro ao iniciar AR: ${e.message}" }
        glView.onResume()
    }

    override fun onPause() { super.onPause(); glView.onPause(); session?.pause() }

    // ---------- render ----------
    private var bgProgram = 0; private var ptProgram = 0; private var meshProgram = 0; private var lineProgram = 0
    private val quadPos = floatArrayOf(-1f, -1f, 1f, -1f, -1f, 1f, 1f, 1f)
    private val quadUv = FloatArray(8)
    private val quad: FloatBuffer = floatBufferOf(-1f, -1f, 1f, -1f, -1f, 1f, 1f, 1f)
    private var quadUvBuf: FloatBuffer = floatBufferOf(0f, 0f, 1f, 0f, 0f, 1f, 1f, 1f)
    private val viewM = FloatArray(16); private val projM = FloatArray(16); private val mvpM = FloatArray(16)

    override fun onSurfaceCreated(gl: GL10?, cfg: EGLConfig?) {
        GLES20.glClearColor(0f, 0f, 0f, 1f)
        val tex = IntArray(1); GLES20.glGenTextures(1, tex, 0); cameraTextureId = tex[0]
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, cameraTextureId)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MIN_FILTER, GLES20.GL_LINEAR)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MAG_FILTER, GLES20.GL_LINEAR)
        session?.setCameraTextureName(cameraTextureId)
        bgProgram = program(
            "attribute vec4 aPos; attribute vec2 aUv; varying vec2 vUv;" +
            "void main(){gl_Position=aPos; vUv=aUv;}",
            "#extension GL_OES_EGL_image_external : require\nprecision mediump float;" +
            "uniform samplerExternalOES uTex; varying vec2 vUv;" +
            "void main(){gl_FragColor=texture2D(uTex,vUv);}")
        meshProgram = program(
            "attribute vec3 aPos; attribute vec4 aColor; uniform mat4 uMvp; varying vec4 vColor;" +
            "void main(){gl_Position=uMvp*vec4(aPos,1.0); vColor=aColor;}",
            "precision mediump float; varying vec4 vColor;" +
            "void main(){gl_FragColor=vColor;}")
        lineProgram = program(
            "attribute vec3 aPos; uniform mat4 uMvp;" +
            "void main(){gl_Position=uMvp*vec4(aPos,1.0);}",
            "precision mediump float; uniform vec4 uColor;" +
            "void main(){gl_FragColor=uColor;}")
        ptProgram = program(
            "attribute vec3 aPos; uniform mat4 uMvp;" +
            "void main(){gl_Position=uMvp*vec4(aPos,1.0); gl_PointSize=26.0;}",
            "precision mediump float; uniform vec4 uColor;" +
            "void main(){vec2 d=gl_PointCoord-vec2(0.5); if(dot(d,d)>0.25) discard; gl_FragColor=uColor;}")
    }

    override fun onSurfaceChanged(gl: GL10?, w: Int, h: Int) {
        GLES20.glViewport(0, 0, w, h)
        session?.setDisplayGeometry(windowManager.defaultDisplay.rotation, w, h)
    }

    override fun onDrawFrame(gl: GL10?) {
        GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT or GLES20.GL_DEPTH_BUFFER_BIT)
        val s = session ?: return
        if (cameraTextureId >= 0) s.setCameraTextureName(cameraTextureId)
        val frame: Frame = try { s.update() } catch (e: Exception) { return }
        handleTaps(frame)
        accumulateDepth(frame)
        // fundo da camera
        GLES20.glDisable(GLES20.GL_DEPTH_TEST)
        GLES20.glUseProgram(bgProgram)
        val aPos = GLES20.glGetAttribLocation(bgProgram, "aPos")
        val aUv = GLES20.glGetAttribLocation(bgProgram, "aUv")
        try {
            frame.transformCoordinates2d(
                Coordinates2d.OPENGL_NORMALIZED_DEVICE_COORDINATES, floatBufferOf(*quadPos),
                Coordinates2d.TEXTURE_NORMALIZED, quadUvBuf)
        } catch (e: Exception) {}
        quad.position(0); GLES20.glEnableVertexAttribArray(aPos)
        GLES20.glVertexAttribPointer(aPos, 2, GLES20.GL_FLOAT, false, 0, quad)
        quadUvBuf.position(0); GLES20.glEnableVertexAttribArray(aUv)
        GLES20.glVertexAttribPointer(aUv, 2, GLES20.GL_FLOAT, false, 0, quadUvBuf)
        GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, cameraTextureId)
        GLES20.glDrawArrays(GLES20.GL_TRIANGLE_STRIP, 0, 4)
        GLES20.glDisableVertexAttribArray(aPos); GLES20.glDisableVertexAttribArray(aUv)
        // pontos ancorados
        val cam = frame.camera
        if (cam.trackingState != TrackingState.TRACKING) return
        cam.getViewMatrix(viewM, 0); cam.getProjectionMatrix(projM, 0, 0.05f, 30f)
        Matrix.multiplyMM(mvpM, 0, projM, 0, viewM, 0)
        GLES20.glEnable(GLES20.GL_DEPTH_TEST)
        GLES20.glUseProgram(ptProgram)
        val pPos = GLES20.glGetAttribLocation(ptProgram, "aPos")
        val pMvp = GLES20.glGetUniformLocation(ptProgram, "uMvp")
        val pCol = GLES20.glGetUniformLocation(ptProgram, "uColor")
        GLES20.glUniformMatrix4fv(pMvp, 1, false, mvpM, 0)
        synchronized(anchors) {
            val cornerPts = anchors.map { it.pose.translation }
            val snapY = if (cornerPts.size >= 2) rimY(cornerPts) else null
            anchors.forEachIndexed { i, a ->
                if (a.trackingState != TrackingState.TRACKING) return@forEachIndexed
                val t = a.pose.translation
                // canto desenhado no nivel da borda (snap), nao flutuando no monte
                val drawY = if (i < 4 && snapY != null) snapY else t[1]
                val buf = floatBufferOf(t[0], drawY, t[2])
                GLES20.glEnableVertexAttribArray(pPos)
                GLES20.glVertexAttribPointer(pPos, 3, GLES20.GL_FLOAT, false, 0, buf)
                if (i < 4) GLES20.glUniform4f(pCol, 0.13f, 0.77f, 0.37f, 1f)
                else GLES20.glUniform4f(pCol, 0.94f, 0.27f, 0.27f, 1f)
                GLES20.glDrawArrays(GLES20.GL_POINTS, 0, 1)
                GLES20.glDisableVertexAttribArray(pPos)
            }
        }
        drawSheet()
    }

    // Relevo topografico 48x48 recortado pelo poligono, cor por altura em
    // gradiente (sem branco). Celula travada = solida; lendo = translucida.
    // Celulas cujo centro cai DENTRO do poligono da banca (clip).
    private fun insideCells(f: PolyFrame): BooleanArray {
        val mask = BooleanArray(gridX * gridY)
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val (u, v) = f.cellUV(x, y, gridX, gridY)
            val w = f.worldAt(u, v, 0f)
            mask[y * gridX + x] = f.insideXZ(w[0], w[2])
        }
        return mask
    }
    private fun filledHeights(f: PolyFrame): FloatArray {
        val mask = insideCells(f)
        val out = depthCells.copyOf()
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val i = y * gridX + x
            if (!mask[i]) { out[i] = -1f; continue }
            if (out[i] >= 0f) continue
            var sum = 0f; var n = 0
            for ((dx, dy) in listOf(1 to 0, -1 to 0, 0 to 1, 0 to -1, 1 to 1, 1 to -1, -1 to 1, -1 to -1)) {
                val nx = x + dx; val ny = y + dy
                if (nx in 0 until gridX && ny in 0 until gridY && mask[ny * gridX + nx] &&
                    depthCells[ny * gridX + nx] >= 0f) {
                    sum += depthCells[ny * gridX + nx]; n++
                }
            }
            if (n >= 3) out[i] = sum / n // micro-buraco cercado: media das vizinhas
        }
        // Suavizacao espacial: mediana 3x3 da malha antes de triangular
        // (mata spike isolado que fazia o lencol voar sobre o produto).
        val smooth = out.copyOf()
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val i = y * gridX + x
            if (!mask[i] || out[i] < 0f) continue
            val nb = mutableListOf<Float>()
            for (dy in -1..1) for (dx in -1..1) {
                val nx = x + dx; val ny = y + dy
                if (nx in 0 until gridX && ny in 0 until gridY && mask[ny * gridX + nx] &&
                    out[ny * gridX + nx] >= 0f) nb.add(out[ny * gridX + nx])
            }
            if (nb.size >= 5) smooth[i] = nb.sorted()[nb.size / 2]
        }
        return smooth
    }
    // Gradiente continuo p/ banca real (0-45 cm), SEM branco saturando:
    // marrom -> oliva -> verde -> verde-amarelo -> amarelo -> laranja -> vermelho.
    private fun sheetColor(h: Float, locked: Boolean): FloatArray {
        val a = if (locked) 0.90f else 0.45f
        val stops = listOf(
            0.00f to floatArrayOf(0.50f, 0.34f, 0.17f),
            0.08f to floatArrayOf(0.42f, 0.52f, 0.16f),
            0.16f to floatArrayOf(0.08f, 0.78f, 0.28f),
            0.24f to floatArrayOf(0.45f, 0.88f, 0.22f),
            0.32f to floatArrayOf(0.98f, 0.85f, 0.15f),
            0.40f to floatArrayOf(0.98f, 0.52f, 0.10f),
            0.45f to floatArrayOf(0.92f, 0.20f, 0.12f))
        val hc = h.coerceIn(0f, 0.45f)
        for (i in 0 until stops.size - 1) {
            val (h0, c0) = stops[i]; val (h1, c1) = stops[i + 1]
            if (hc <= h1) {
                val t = if (h1 > h0) (hc - h0) / (h1 - h0) else 0f
                return floatArrayOf(
                    c0[0] + (c1[0] - c0[0]) * t, c0[1] + (c1[1] - c0[1]) * t,
                    c0[2] + (c1[2] - c0[2]) * t, a)
            }
        }
        val c = stops.last().second
        return floatArrayOf(c[0], c[1], c[2], a)
    }
    // Contorno do poligono parcial ao vivo: 2 pontos = linha, 3+ = fecha o
    // contorno e pinta a base (fan triangulation) sob o relevo.
    private fun drawPolygon(pts: List<FloatArray>) {
        if (pts.size < 2) return
        val poly = orderedPolygon(pts)
        val baseY = rimY(pts) - 0.04f
        val ring = poly.map { floatArrayOf(it[0], baseY + 0.006f, it[2]) }
        GLES20.glEnable(GLES20.GL_BLEND)
        GLES20.glBlendFunc(GLES20.GL_SRC_ALPHA, GLES20.GL_ONE_MINUS_SRC_ALPHA)
        GLES20.glDisable(GLES20.GL_DEPTH_TEST)
        if (ring.size >= 3) { // preenchimento da base: leque de triangulos
            val verts = mutableListOf<Float>(); val colors = mutableListOf<Float>()
            for (i in 1 until ring.size - 1) {
                for (pt in listOf(ring[0], ring[i], ring[i + 1])) {
                    verts.add(pt[0]); verts.add(pt[1] - 0.004f); verts.add(pt[2])
                    colors.add(1f); colors.add(0.62f); colors.add(0.10f); colors.add(0.16f)
                }
            }
            drawMesh(verts.toFloatArray(), colors.toFloatArray(), null, GLES20.GL_TRIANGLES)
        }
        // contorno laranja fechado (ou linha aberta com 2 pontos)
        val linePts = if (ring.size >= 3) ring + ring.first() else ring
        val lv = FloatArray(linePts.size * 3)
        linePts.forEachIndexed { i, pt -> lv[i * 3] = pt[0]; lv[i * 3 + 1] = pt[1]; lv[i * 3 + 2] = pt[2] }
        GLES20.glUseProgram(lineProgram)
        val pPos = GLES20.glGetAttribLocation(lineProgram, "aPos")
        val pMvp = GLES20.glGetUniformLocation(lineProgram, "uMvp")
        val pCol = GLES20.glGetUniformLocation(lineProgram, "uColor")
        GLES20.glUniformMatrix4fv(pMvp, 1, false, mvpM, 0)
        GLES20.glUniform4f(pCol, 1f, 0.55f, 0.05f, 1f)
        val buf = floatBufferOf(*lv)
        GLES20.glEnableVertexAttribArray(pPos)
        GLES20.glVertexAttribPointer(pPos, 3, GLES20.GL_FLOAT, false, 0, buf)
        GLES20.glLineWidth(7f)
        GLES20.glDrawArrays(GLES20.GL_LINE_STRIP, 0, linePts.size)
        GLES20.glDisableVertexAttribArray(pPos)
        GLES20.glDisable(GLES20.GL_BLEND)
    }
    private fun drawMesh(verts: FloatArray, colors: FloatArray, idx: ShortArray?, mode: Int) {
        GLES20.glUseProgram(meshProgram)
        val mPos = GLES20.glGetAttribLocation(meshProgram, "aPos")
        val mCol = GLES20.glGetAttribLocation(meshProgram, "aColor")
        val mMvp = GLES20.glGetUniformLocation(meshProgram, "uMvp")
        GLES20.glUniformMatrix4fv(mMvp, 1, false, mvpM, 0)
        val vBuf = floatBufferOf(*verts); val cBuf = floatBufferOf(*colors)
        GLES20.glEnableVertexAttribArray(mPos)
        GLES20.glVertexAttribPointer(mPos, 3, GLES20.GL_FLOAT, false, 0, vBuf)
        GLES20.glEnableVertexAttribArray(mCol)
        GLES20.glVertexAttribPointer(mCol, 4, GLES20.GL_FLOAT, false, 0, cBuf)
        if (idx != null) {
            val iBuf = ByteBuffer.allocateDirect(idx.size * 2).order(ByteOrder.nativeOrder())
                .asShortBuffer().apply { put(idx); position(0) }
            GLES20.glDrawElements(mode, idx.size, GLES20.GL_UNSIGNED_SHORT, iBuf)
        } else {
            GLES20.glDrawArrays(mode, 0, verts.size / 3)
        }
        GLES20.glDisableVertexAttribArray(mPos); GLES20.glDisableVertexAttribArray(mCol)
    }
    // Malha de triangulos da grade RECORTADA pelo poligono: triangulo so
    // entra se os 3 vertices estao dentro da banca e com altura lida.
    private fun drawSheet() {
        val pts = synchronized(anchors) { anchors.map { it.pose.translation } }
        if (pts.size < 2) return
        drawPolygon(pts)
        if (pts.size < 3) return
        val f = polygonFrame(pts) ?: return
        val mask = insideCells(f)
        val heights = filledHeights(f)
        val verts = FloatArray(gridX * gridY * 3)
        val colors = FloatArray(gridX * gridY * 4)
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val i = y * gridX + x
            val h = max(0f, heights[i])
            val (u, v) = f.cellUV(x, y, gridX, gridY)
            val w = f.worldAt(u, v, h)
            verts[i * 3] = w[0]; verts[i * 3 + 1] = w[1]; verts[i * 3 + 2] = w[2]
            val c = sheetColor(h, depthLocked[i])
            colors[i * 4] = c[0]; colors[i * 4 + 1] = c[1]; colors[i * 4 + 2] = c[2]; colors[i * 4 + 3] = c[3]
        }
        val idx = mutableListOf<Short>()
        for (y in 0 until gridY - 1) for (x in 0 until gridX - 1) {
            val a = y * gridX + x; val b = a + 1; val c = a + gridX; val d = c + 1
            // dois triangulos da celula, cada um recortado por si
            if (mask[a] && mask[b] && mask[c] && heights[a] >= 0f && heights[b] >= 0f && heights[c] >= 0f) {
                idx.add(a.toShort()); idx.add(b.toShort()); idx.add(c.toShort())
            }
            if (mask[b] && mask[d] && mask[c] && heights[b] >= 0f && heights[d] >= 0f && heights[c] >= 0f) {
                idx.add(b.toShort()); idx.add(d.toShort()); idx.add(c.toShort())
            }
        }
        if (idx.isEmpty()) return
        GLES20.glEnable(GLES20.GL_BLEND)
        GLES20.glBlendFunc(GLES20.GL_SRC_ALPHA, GLES20.GL_ONE_MINUS_SRC_ALPHA)
        GLES20.glDisable(GLES20.GL_DEPTH_TEST)
        drawMesh(verts, colors, idx.toShortArray(), GLES20.GL_TRIANGLES)
        GLES20.glDisable(GLES20.GL_BLEND)
    }

    // Relevo denso por CELULA -> PROJECAO (analise do Claude): cada celula
    // da grade dentro do poligono e projetada na tela, o depth e lido ali e
    // comparado com o depth esperado do plano da borda. Fundo atras do plano
    // (geladeira, corredor, pessoa) e rejeitado, nao vira "produto alto".
    // NOTA: no ARCore o valor do depth e a projecao no eixo principal (z da
    // camera), NAO o comprimento do raio (doc oficial) — a desprojecao abaixo
    // usa z, que e o correto. Bug corrigido na v1.6: acquireDepthImage16Bits
    // (formato D_16) ja devolve mm direto; o codigo antigo fazia "raw ushr 3"
    // (formato velho DEPTH16) e dividia a profundidade por 8.
    private fun mmAt(img: Image, x: Int, y: Int): Int {
        if (x !in 0 until img.width || y !in 0 until img.height) return 0
        val plane = img.planes[0]
        val idx = y * plane.rowStride + x * plane.pixelStride
        val buf = plane.buffer
        return (buf.get(idx).toInt() and 0xFF) or ((buf.get(idx + 1).toInt() and 0xFF) shl 8)
    }
    private fun confAt(img: Image, x: Int, y: Int): Int {
        if (x !in 0 until img.width || y !in 0 until img.height) return 0
        val plane = img.planes[0]
        return plane.buffer.get(y * plane.rowStride + x * plane.pixelStride).toInt() and 0xFF
    }
    // Mediana de janela: raw depth com confianca quando houver, senao o
    // depth suavizado (cheio) na mesma janela.
    private fun sampleDepthMm(depth: Image, raw: Image?, conf: Image?,
                              cxPx: Double, cyPx: Double): Int {
        if (raw != null && conf != null) {
            val rx = (cxPx * raw.width / depth.width).toInt()
            val ry = (cyPx * raw.height / depth.height).toInt()
            val vals = mutableListOf<Int>()
            for (dy in -2..2) for (dx in -2..2) {
                val mm = mmAt(raw, rx + dx, ry + dy)
                val cf = confAt(conf,
                    ((rx + dx) * conf.width / raw.width), ((ry + dy) * conf.height / raw.height))
                if (mm in 250..3500 && cf >= 96) vals.add(mm)
            }
            if (vals.size >= 3) return vals.sorted()[vals.size / 2]
        }
        val vals = mutableListOf<Int>()
        for (dy in -1..1) for (dx in -1..1) {
            val mm = mmAt(depth, cxPx.toInt() + dx, cyPx.toInt() + dy)
            if (mm in 250..3500) vals.add(mm)
        }
        return if (vals.isEmpty()) 0 else vals.sorted()[vals.size / 2]
    }
    private fun accumulateDepth(frame: Frame) {
        val pts = synchronized(anchors) { anchors.map { it.pose.translation } }
        if (pts.size < 3) return // 3 pontos: triangulo ja acumula relevo ao vivo
        if (++depthFrameCount % 2 != 0) return
        val f = polygonFrame(pts) ?: return
        val depth = try { frame.acquireDepthImage16Bits() } catch (e: Exception) { return }
        var raw: Image? = null; var conf: Image? = null
        try { raw = frame.acquireRawDepthImage16Bits() } catch (e: Exception) {}
        if (raw != null) try { conf = frame.acquireRawDepthConfidenceImage() } catch (e: Exception) {}
        try {
            val intr = frame.camera.imageIntrinsics
            val fx = intr.focalLength[0]; val fy = intr.focalLength[1]
            val cx = intr.principalPoint[0]; val cy = intr.principalPoint[1]
            val iw = intr.imageDimensions[0].toFloat(); val ih = intr.imageDimensions[1].toFloat()
            val camPose = frame.camera.pose
            val invPose = camPose.inverse()
            val rimY = f.o[1] + 0.04f // nivel da borda (o = fundo da cuba)
            val mask = insideCells(f)
            for (gy in 0 until gridY) for (gx in 0 until gridX) {
                val cell = gy * gridX + gx
                if (!mask[cell]) continue
                val (u, v) = f.cellUV(gx, gy, gridX, gridY)
                val pBase = f.worldAt(u, v, 0.04f) // ponto da celula no nivel da borda
                val pc = invPose.transformPoint(pBase)
                val zPlano = -pc[2]
                if (zPlano < 0.25f || zPlano > 3.5f) continue
                val iu = cx + fx * pc[0] / zPlano
                val iv = cy - fy * pc[1] / zPlano
                if (iu < 0 || iv < 0 || iu >= iw || iv >= ih) continue
                val dxPx = iu.toDouble() * depth.width / iw
                val dyPx = iv.toDouble() * depth.height / ih
                val mm = sampleDepthMm(depth, raw, conf, dxPx, dyPx)
                if (mm == 0) continue
                val z = mm / 1000f
                // Atras do plano da borda = fundo/chao/geladeira: rejeita.
                if (z > zPlano + 0.03f) continue
                // Desprojecao correta: depth = z no eixo da camera.
                val pw = camPose.transformPoint(
                    floatArrayOf((iu - cx) * z / fx, -(iv - cy) * z / fy, -z))
                val hRim = pw[1] - rimY
                if (hRim < -0.06f || hRim > 0.50f) continue
                // O ponto lido tem que cair dentro da banca (margem 2 cm).
                if (!f.insideXZ(pw[0], pw[2], 0.02)) continue
                // Altura acima do FUNDO da cuba: +0,04 m explicito.
                val hf = max(0f, hRim + 0.04f)
                // Mediana temporal em janela deslizante de 8, SEM congelar:
                // outlier (>3 cm da mediana) e descartado, mas se persistir
                // (mudanca real), a janela recomeca em vez de travar no erro.
                val count = depthSampleCount[cell]
                if (count >= 3) {
                    val cur = (0 until count).map { depthSamples[cell * 8 + it] }.sorted()
                    val med = cur[count / 2]
                    if (abs(hf - med) > 0.03f) {
                        if (++depthRejectStreak[cell] < 8) continue
                        depthSampleCount[cell] = 0; depthSampleIdx[cell] = 0
                    }
                }
                depthRejectStreak[cell] = 0
                val slot = depthSampleIdx[cell]
                depthSamples[cell * 8 + slot] = hf
                depthSampleIdx[cell] = (slot + 1) % 8
                if (depthSampleCount[cell] < 8) depthSampleCount[cell]++
                val n = depthSampleCount[cell]
                val vals = (0 until n).map { depthSamples[cell * 8 + it] }.sorted()
                depthCells[cell] = vals[n / 2]
                depthLocked[cell] = n >= 5 && vals.last() - vals.first() < 0.02f
            }
            if (depthCells.count { it >= 0f } > 40) runOnUiThread { updateStatus() }
        } catch (e: Exception) {
        } finally {
            try { conf?.close() } catch (e: Exception) {}
            try { raw?.close() } catch (e: Exception) {}
            depth.close()
        }
    }

    // Poligono da banca em ordem de contorno: 3 pontos na ordem tocada,
    // 4+ ordenados em volta do centro (canto em qualquer ordem).
    private fun orderedPolygon(pts: List<FloatArray>): List<FloatArray> {
        val base = pts.take(min(4, pts.size))
        if (base.size < 4) return base
        val cx = base.map { it[0] }.average(); val cz = base.map { it[2] }.average()
        return base.sortedBy { kotlin.math.atan2((it[2] - cz).toDouble(), (it[0] - cx).toDouble()) }
    }
    private data class PolyFrame(
        val o: FloatArray, val ex: FloatArray, val ez: FloatArray, val up: FloatArray,
        val uMin: Double, val uMax: Double, val vMin: Double, val vMax: Double,
        val poly: List<FloatArray>, val area: Double, val lenX: Double, val lenZ: Double) {
        fun cellUV(x: Int, y: Int, gx: Int, gy: Int): Pair<Double, Double> =
            (uMin + (x + 0.5) / gx * (uMax - uMin)) to (vMin + (y + 0.5) / gy * (vMax - vMin))
        fun worldAt(u: Double, v: Double, h: Float): FloatArray = floatArrayOf(
            (o[0] + ex[0] * u + ez[0] * v + up[0] * h).toFloat(),
            (o[1] + ex[1] * u + ez[1] * v + up[1] * h).toFloat(),
            (o[2] + ex[2] * u + ez[2] * v + up[2] * h).toFloat())
        // point-in-polygon no plano horizontal (XZ), borda conta como dentro
        fun insideXZ(px: Float, pz: Float, margin: Double = 0.005): Boolean {
            var inside = false
            var j = poly.size - 1
            for (i in poly.indices) {
                val xi = poly[i][0].toDouble(); val zi = poly[i][2].toDouble()
                val xj = poly[j][0].toDouble(); val zj = poly[j][2].toDouble()
                // perto da aresta (<=5 mm): dentro, p/ nao serrilhar a borda
                val dx = xj - xi; val dz = zj - zi
                val len2 = dx * dx + dz * dz
                if (len2 > 1e-9) {
                    val t = (((px - xi) * dx + (pz - zi) * dz) / len2).coerceIn(0.0, 1.0)
                    val exx = xi + t * dx - px; val ezz = zi + t * dz - pz
                    if (exx * exx + ezz * ezz < margin * margin) return true
                }
                if ((zi > pz) != (zj > pz) &&
                    px < (xj - xi) * (pz - zi) / (zj - zi) + xi) inside = !inside
                j = i
            }
            return inside
        }
    }
    // Nivel da borda da cuba: 2o canto mais baixo (robusto se um toque cair
    // em cima do monte e subir a media, ou baixo demais na lateral).
    private fun rimY(pts: List<FloatArray>): Float {
        val ys = pts.take(min(4, pts.size)).map { it[1] }.sorted()
        return if (ys.size >= 4) ys[1] else ys.first()
    }
    private fun polygonFrame(pts: List<FloatArray>): PolyFrame? {
        if (pts.size < 3) return null
        val poly = orderedPolygon(pts)
        // Plano HORIZONTAL assentado na cuba: borda (rimY robusto) - 0,04 m
        // (fundo da cuba rasa). Toque em cima do monte nao levanta a base,
        // entao o relevo assenta EM CIMA do produto, sem flutuar.
        val o = floatArrayOf(poly[0][0], rimY(poly) - 0.04f, poly[0][2])
        val ex = norm(floatArrayOf(poly[1][0] - poly[0][0], 0f, poly[1][2] - poly[0][2]))
        val up = floatArrayOf(0f, 1f, 0f)
        // CORRECAO v1.4: ez apontando PARA DENTRO do poligono. Antes era
        // cross(up, ex), que joga o eixo p/ fora: a malha saia espelhada
        // sobre o corredor e o depth aceito vinha de fora da banca.
        var ez = norm(cross(ex, up))
        val centroid = floatArrayOf(
            poly.map { it[0] }.average().toFloat(), o[1],
            poly.map { it[2] }.average().toFloat())
        if (dot(sub(centroid, o), ez) < 0) ez = floatArrayOf(-ez[0], -ez[1], -ez[2])
        val us = poly.map { dot(sub(it, o), ex) }
        val vs = poly.map { dot(sub(it, o), ez) }
        val uMin = us.minOrNull()!!; val uMax = us.maxOrNull()!!; val vMin = vs.minOrNull()!!; val vMax = vs.maxOrNull()!!
        if (uMax - uMin < 0.05 || vMax - vMin < 0.05) return null
        var shoe = 0.0
        for (i in poly.indices) {
            val a = poly[i]; val b = poly[(i + 1) % poly.size]
            shoe += a[0].toDouble() * b[2] - b[0].toDouble() * a[2]
        }
        val area = abs(shoe) / 2
        if (area < 0.01) return null
        return PolyFrame(o, ex, ez, up, uMin, uMax, vMin, vMax, poly, area,
            uMax - uMin, vMax - vMin)
    }

    private fun handleTaps(frame: Frame) {
        val taps = synchronized(tapQueue) { val c = tapQueue.toList(); tapQueue.clear(); c }
        if (taps.isEmpty()) return
        if (frame.camera.trackingState != TrackingState.TRACKING) {
            runOnUiThread { status.text = "AR ainda mapeando: mova o celular devagar em volta da banca e toque de novo." }
            return
        }
        val camPos = frame.camera.pose.translation
        for ((x, y) in taps) {
            val isPile = synchronized(anchors) { anchors.size >= 4 }
            val hit = frame.hitTest(x, y)
                .filter { h ->
                    val t = h.trackable
                    t !is InstantPlacementPoint &&
                    t.trackingState == TrackingState.TRACKING &&
                    (t !is Plane || t.isPoseInPolygon(h.hitPose)) &&
                    dist(h.hitPose.translation, camPos) in 0.25..3.5
                }
                .minByOrNull { h ->
                    val typeScore = when (h.trackable) {
                        is DepthPoint -> if (isPile) 0 else 1
                        is Point -> 1
                        is Plane -> 2
                        else -> 3
                    }
                    typeScore * 10 + dist(h.hitPose.translation, camPos)
                }
            if (hit == null) {
                runOnUiThread { status.text = "Não achei superfície firme aí. Aproxime, mova devagar e toque de novo no mesmo lugar." }
                continue
            }
            // Canto 3/4: projeta o toque no plano horizontal da borda
            // (raio da camera x plano y=nivelBorda) p/ os cantos ficarem
            // coplanares mesmo tocando em cima do produto.
            var cornerAnchor: Anchor? = null
            val before = synchronized(anchors) { anchors.size }
            if (before in 2..3) {
                val level = synchronized(anchors) { anchors.map { it.pose.translation[1] } }.minOrNull()
                val hp = hit.hitPose.translation
                val ray = sub(hp, camPos)
                if (level != null && abs(ray[1]) > 1e-4f) {
                    val t = (level - camPos[1]) / ray[1]
                    if (t in 0.2f..1.5f) {
                        val px = camPos[0] + ray[0] * t
                        val pz = camPos[2] + ray[2] * t
                        val ddx = px - hp[0]; val ddz = pz - hp[2]
                        if (ddx * ddx + ddz * ddz < 0.35f * 0.35f) {
                            try {
                                cornerAnchor = session?.createAnchor(Pose(
                                    floatArrayOf(px, level, pz), floatArrayOf(0f, 0f, 0f, 1f)))
                            } catch (e: Exception) {}
                        }
                    }
                }
            }
            val total = synchronized(anchors) {
                anchors.add(cornerAnchor ?: hit.createAnchor()); anchors.size
            }
            if (total == 3) resetDepth() // triangulo fechado: relevo ao vivo comeca ja
            if (total == 4) { // base fechada: relevo do zero + UMA anchor fixa no centro
                resetDepth()
                val corners = synchronized(anchors) { anchors.map { it.pose.translation } }
                val cx = corners.map { it[0] }.average().toFloat()
                val cy = corners.map { it[1] }.average().toFloat()
                val cz = corners.map { it[2] }.average().toFloat()
                try {
                    centerAnchor?.detach()
                    centerAnchor = session?.createAnchor(
                        Pose(floatArrayOf(cx, cy, cz), floatArrayOf(0f, 0f, 0f, 1f)))
                } catch (e: Exception) {}
            }
            runOnUiThread { updateStatus() }
        }
    }

    private fun updateStatus() {
        val pts = synchronized(anchors) { anchors.map { it.pose.translation } }
        if (pts.size < 3) {
            status.text = when (pts.size) {
                0 -> "Toque no 1º canto da BORDA da cuba (não no produto)."
                1 -> "1º canto marcado. Toque no 2º canto da borda (a linha aparece)."
                else -> "Borda marcada. Toque no 3º canto da borda: o triângulo já nasce com relevo ao vivo."
            }
            return
        }
        val f = polygonFrame(pts)
        if (f == null) { status.text = "Pontos muito juntos ou alinhados. Desfaça e marque os cantos da cuba."; return }
        val mask = insideCells(f)
        val insideTotal = max(1, mask.count { it })
        val locked = depthLocked.indices.count { mask[it] && depthLocked[it] }
        val pct = locked * 100 / insideTotal
        if (pts.size == 3) {
            val r = denseVolume(pts)
            status.text = "Triângulo ao vivo (estimado) · Leitura: $pct% dentro da banca" +
                (if (r != null) "\naltura média parcial ${"%.2f".format(Locale.US, r.second)} m · pico ${"%.2f".format(Locale.US, r.third)} m" else "") +
                "\nMova devagar e toque no 4º canto p/ fechar a banca."
            return
        }
        val baseTxt = "Base ${"%.2f".format(Locale.US, f.lenX)} x ${"%.2f".format(Locale.US, f.lenZ)} m"
        val dense = denseVolume(pts)
        val r = dense ?: if (pts.size >= 7) computeVolume(pts) else null
        if (r == null) {
            status.text = "$baseTxt · Leitura: $pct%${if (pct >= 80) " OK" else " (estimado)"} ($locked/$insideTotal células da banca)\nGire devagar em volta da banca ou toque 3 pontos altos da pilha (${pts.size - 4}/3)."
            return
        }
        lastResult = r
        status.text = "Volume ${"%.3f".format(Locale.US, r.first)} m³ · ${"%.0f".format(Locale.US, r.first * density)} kg · Leitura: $pct%${if (pct >= 80) " OK" else " (estimado)"}\n" +
            "altura média ${"%.2f".format(Locale.US, r.second)} m · pico ${"%.2f".format(Locale.US, r.third)} m · $baseTxt"
    }

    private fun denseVolume(pts: List<FloatArray>): Triple<Double, Double, Double>? {
        val f = polygonFrame(pts) ?: return null
        val mask = insideCells(f)
        val insideTotal = mask.count { it }
        if (insideTotal == 0) return null
        val filled = filledHeights(f)
        val heights = filled.indices
            .filter { mask[it] && filled[it] >= 0f }
            .map { max(0f, filled[it]).toDouble() }.sorted()
        if (heights.size < insideTotal / 5) return null // menos de 20% da banca mapeada
        val avgH = heights.average()
        val maxH = heights[min(heights.size - 1, (heights.size * 0.98).toInt())] // pico = percentil 98
        // volume so da area do poligono (nao do retangulo em volta)
        return Triple(f.area * avgH, avgH, maxH)
    }

    // Reserva sem depth: pontos altos tocados, grade recortada pelo poligono.
    private fun computeVolume(pts: List<FloatArray>): Triple<Double, Double, Double>? {
        val f = polygonFrame(pts) ?: return null
        val mask = insideCells(f)
        val samples = pts.drop(4)
            .filter { f.insideXZ(it[0], it[2]) }
            .map { p ->
                val d = sub(p, f.o)
                Triple((dot(d, f.ex) - f.uMin) / (f.uMax - f.uMin),
                    (dot(d, f.ez) - f.vMin) / (f.vMax - f.vMin),
                    dot(d, f.up).coerceIn(0.0, 0.50))
            }.toMutableList()
        if (samples.isEmpty()) return null
        // borda da cuba = altura zero nos vertices e meios de aresta
        val ring = f.poly.map { p ->
            val d = sub(p, f.o)
            (dot(d, f.ex) - f.uMin) / (f.uMax - f.uMin) to (dot(d, f.ez) - f.vMin) / (f.vMax - f.vMin)
        }
        ring.forEach { samples.add(Triple(it.first, it.second, 0.04)) } // borda = fundo + 0,04
        for (i in ring.indices) {
            val a = ring[i]; val b = ring[(i + 1) % ring.size]
            samples.add(Triple((a.first + b.first) / 2, (a.second + b.second) / 2, 0.04))
        }
        var sum = 0.0; var maxH = 0.0; var cells = 0
        for (j in 0 until gridY) for (i in 0 until gridX) {
            if (!mask[j * gridX + i]) continue
            val u = (i + 0.5) / gridX; val v = (j + 0.5) / gridY
            var ws = 0.0; var hs = 0.0
            for (p in samples) {
                val w = 1.0 / ((p.first - u) * (p.first - u) + (p.second - v) * (p.second - v) + 0.002)
                ws += w; hs += w * p.third
            }
            val h = hs / ws; sum += h; maxH = max(maxH, h); cells++
        }
        if (cells == 0) return null
        val avgH = sum / cells
        return Triple(f.area * avgH, avgH, maxH)
    }

    private fun sub(a: FloatArray, b: FloatArray) = floatArrayOf(a[0] - b[0], a[1] - b[1], a[2] - b[2])
    private fun dot(a: FloatArray, b: FloatArray) = (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]).toDouble()
    private fun cross(a: FloatArray, b: FloatArray) = floatArrayOf(
        a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
    private fun norm(a: FloatArray): FloatArray {
        val l = sqrt((a[0] * a[0] + a[1] * a[1] + a[2] * a[2]).toDouble()).toFloat().coerceAtLeast(1e-6f)
        return floatArrayOf(a[0] / l, a[1] / l, a[2] / l)
    }
    private fun dist(a: FloatArray, b: FloatArray): Double {
        val d = sub(a, b); return sqrt(dot(d, d))
    }
    private fun floatBufferOf(vararg v: Float): FloatBuffer =
        ByteBuffer.allocateDirect(v.size * 4).order(ByteOrder.nativeOrder()).asFloatBuffer()
            .apply { put(v); position(0) }
    private fun program(vs: String, fs: String): Int {
        fun sh(type: Int, src: String): Int {
            val id = GLES20.glCreateShader(type); GLES20.glShaderSource(id, src); GLES20.glCompileShader(id); return id
        }
        val p = GLES20.glCreateProgram()
        GLES20.glAttachShader(p, sh(GLES20.GL_VERTEX_SHADER, vs))
        GLES20.glAttachShader(p, sh(GLES20.GL_FRAGMENT_SHADER, fs))
        GLES20.glLinkProgram(p); return p
    }
}
