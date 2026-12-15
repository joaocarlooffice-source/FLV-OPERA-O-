package br.flv.arcore

import android.Manifest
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

// FLV Scanner AR: 4 cantos da base + pontos da pilha ancorados no espaco.
// Altura = distancia do ponto ao plano da base (profundidade medida pelo
// ARCore). Volume = grade de alturas interpolada sobre a base.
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
    private val depthSamples = FloatArray(gridX * gridY * 7) { -1f }
    private val depthSampleCount = IntArray(gridX * gridY)
    private val depthLocked = BooleanArray(gridX * gridY)
    private var centerAnchor: Anchor? = null
    private fun resetDepth() {
        depthCells.fill(-1f); depthSamples.fill(-1f)
        depthSampleCount.fill(0); depthLocked.fill(false)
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
            text = "Aponte para a banca e mova devagar para o ARCore mapear.\nToque nos 4 cantos da base."
            setTextColor(0xFFFFFFFF.toInt()); textSize = 15f
            setBackgroundColor(0x99000000.toInt()); setPadding(28, 20, 28, 20)
        }
        root.addView(status, FrameLayout.LayoutParams(-1, -2, Gravity.TOP))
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
        status.text = "Pontos limpos. Toque nos 4 cantos da borda interna."
    }
    private fun undoPoint() {
        val total = synchronized(anchors) {
            if (anchors.isNotEmpty()) anchors.removeAt(anchors.size - 1).detach()
            anchors.size
        }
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
    private var bgProgram = 0; private var ptProgram = 0; private var meshProgram = 0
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
            anchors.forEachIndexed { i, a ->
                if (a.trackingState != TrackingState.TRACKING) return@forEachIndexed
                val t = a.pose.translation
                val buf = floatBufferOf(t[0], t[1], t[2])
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

    // Lencol 3D topografico: malha continua 48x48 sobre a pilha, cor por
    // altura (marrom no fundo, verde no meio, branco no topo). Celula
    // travada = solida; ainda lendo = semitransparente.
    private fun filledHeights(): FloatArray {
        val out = depthCells.copyOf()
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val i = y * gridX + x
            if (out[i] >= 0f) continue
            var sum = 0f; var n = 0
            for ((dx, dy) in listOf(1 to 0, -1 to 0, 0 to 1, 0 to -1, 1 to 1, 1 to -1, -1 to 1, -1 to -1)) {
                val nx = x + dx; val ny = y + dy
                if (nx in 0 until gridX && ny in 0 until gridY && depthCells[ny * gridX + nx] >= 0f) {
                    sum += depthCells[ny * gridX + nx]; n++
                }
            }
            if (n >= 3) out[i] = sum / n // micro-buraco cercado: media das vizinhas
        }
        return out
    }
    private fun sheetColor(h: Float, locked: Boolean): FloatArray {
        val a = if (locked) 0.88f else 0.38f
        return when {
            h < 0.06f -> floatArrayOf(0.55f, 0.38f, 0.20f, a)          // marrom/areia
            h < 0.12f -> floatArrayOf(0.45f, 0.55f, 0.18f, a)
            h <= 0.32f -> floatArrayOf(0.10f, 0.85f, 0.25f, a)         // verde vibrante
            h <= 0.35f -> floatArrayOf(0.55f, 0.95f, 0.55f, a)
            else -> floatArrayOf(1f, 1f, 1f, a)                          // branco no topo
        }
    }
    private fun drawSheet() {
        val pts = synchronized(anchors) { anchors.map { it.pose.translation } }
        if (pts.size < 4) return
        val base = baseFrame(pts.take(4)) ?: return
        val (o, ex, ez, up, lenX, lenZ) = base
        val heights = filledHeights()
        val verts = FloatArray(gridX * gridY * 3)
        val colors = FloatArray(gridX * gridY * 4)
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val i = y * gridX + x
            val h = max(0f, heights[i])
            val u = (x + 0.5f) / gridX * lenX.toFloat()
            val v = (y + 0.5f) / gridY * lenZ.toFloat()
            verts[i * 3] = o[0] + ex[0] * u + ez[0] * v + up[0] * h
            verts[i * 3 + 1] = o[1] + ex[1] * u + ez[1] * v + up[1] * h
            verts[i * 3 + 2] = o[2] + ex[2] * u + ez[2] * v + up[2] * h
            val c = sheetColor(h, depthLocked[i])
            colors[i * 4] = c[0]; colors[i * 4 + 1] = c[1]; colors[i * 4 + 2] = c[2]; colors[i * 4 + 3] = c[3]
        }
        val idx = mutableListOf<Short>()
        for (y in 0 until gridY - 1) for (x in 0 until gridX - 1) {
            val a = y * gridX + x; val b = a + 1; val c = a + gridX; val d = c + 1
            if (heights[a] < 0f || heights[b] < 0f || heights[c] < 0f || heights[d] < 0f) continue
            idx.add(a.toShort()); idx.add(b.toShort()); idx.add(c.toShort())
            idx.add(b.toShort()); idx.add(d.toShort()); idx.add(c.toShort())
        }
        if (idx.isEmpty()) return
        GLES20.glEnable(GLES20.GL_BLEND)
        GLES20.glBlendFunc(GLES20.GL_SRC_ALPHA, GLES20.GL_ONE_MINUS_SRC_ALPHA)
        GLES20.glDisable(GLES20.GL_DEPTH_TEST)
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
        val iBuf = ByteBuffer.allocateDirect(idx.size * 2).order(ByteOrder.nativeOrder())
            .asShortBuffer().apply { put(idx.toShortArray()); position(0) }
        GLES20.glDrawElements(GLES20.GL_TRIANGLES, idx.size, GLES20.GL_UNSIGNED_SHORT, iBuf)
        GLES20.glDisableVertexAttribArray(mPos); GLES20.glDisableVertexAttribArray(mCol)
        GLES20.glDisable(GLES20.GL_BLEND)
    }


    // Relevo denso: amostra o mapa de profundidade do ARCore, projeta cada
    // pixel para o mundo e guarda a maior altura de cada celula da base.
    // E isso que transforma poucos pontos tocados num mapa de relevo cheio.
    private fun accumulateDepth(frame: Frame) {
        val pts = synchronized(anchors) { anchors.map { it.pose.translation } }
        if (pts.size < 4) return
        if (++depthFrameCount % 3 != 0) return // grade pesada: leitura frequente
        val base = baseFrame(pts.take(4)) ?: return
        val (o, ex, ez, up, lenX, lenZ) = base
        val depth = try { frame.acquireDepthImage16Bits() } catch (e: Exception) { return }
        try {
            val intr = frame.camera.imageIntrinsics
            val fx = intr.focalLength[0]; val fy = intr.focalLength[1]
            val cx = intr.principalPoint[0]; val cy = intr.principalPoint[1]
            val iw = intr.imageDimensions[0].toFloat(); val ih = intr.imageDimensions[1].toFloat()
            val plane = depth.planes[0]
            val buf = plane.buffer; val rowStride = plane.rowStride; val pixStride = plane.pixelStride
            val camPose = frame.camera.pose
            var filled = 0
            var y = 0
            while (y < depth.height) {
                var x = 0
                while (x < depth.width) {
                    val idx = y * rowStride + x * pixStride
                    val raw = (buf.get(idx).toInt() and 0xFF) or ((buf.get(idx + 1).toInt() and 0xFF) shl 8)
                    val mm = raw ushr 3
                    if (mm in 200..6000) {
                        val z = mm / 1000f
                        val u = x * iw / depth.width; val v = y * ih / depth.height
                        val pc = floatArrayOf((u - cx) * z / fx, -(v - cy) * z / fy, -z)
                        val pw = camPose.transformPoint(pc)
                        val d = sub(pw, o)
                        val gu = dot(d, ex) / lenX; val gv = dot(d, ez) / lenZ
                        val h = dot(d, up)
                        if (gu in 0.0..1.0 && gv in 0.0..1.0 && h in 0.0..0.60) {
                            val gx = min(gridX - 1, (gu * gridX).toInt()); val gy = min(gridY - 1, (gv * gridY).toInt())
                            val cell = gy * gridX + gx
                            val hf = h.toFloat()
                            if (!depthLocked[cell]) {
                                val n = depthSampleCount[cell]
                                if (n < 7) {
                                    depthSamples[cell * 7 + n] = hf
                                    depthSampleCount[cell] = n + 1
                                }
                                val count = depthSampleCount[cell]
                                val vals = (0 until count).map { depthSamples[cell * 7 + it] }.sorted()
                                depthCells[cell] = vals[count / 2]
                                if (count >= 5) {
                                    val recent = vals.takeLast(5)
                                    if (recent.last() - recent.first() < 0.015f) {
                                        depthLocked[cell] = true
                                        depthCells[cell] = recent[2] // mediana, sem tremor
                                    } else if (count >= 7) {
                                        depthLocked[cell] = true // trava na mediana das 7
                                    }
                                }
                            }
                        }
                    }
                    x += 2
                }
                y += 2
            }
            filled = depthCells.count { it >= 0f }
            if (filled > gridX * gridY / 5) runOnUiThread { updateStatus() }
        } catch (e: Exception) {
        } finally { depth.close() }
    }

    private data class BaseFrame(val o: FloatArray, val ex: FloatArray, val ez: FloatArray,
                                 val up: FloatArray, val lenX: Double, val lenZ: Double)
    private fun baseFrame(c: List<FloatArray>): BaseFrame? {
        val cx = c.map { it[0] }.average(); val cz = c.map { it[2] }.average()
        val sorted = c.sortedBy { kotlin.math.atan2((it[2] - cz).toDouble(), (it[0] - cx).toDouble()) }
        // Plano perfeitamente HORIZONTAL (nivelado com a gravidade): a cuba e
        // rasa, ~4 cm da borda interna ao fundo. A altura de referencia e a
        // media dos 4 toques menos 0,04 m, entao um toque na ponta de uma
        // fruta nao inclina o plano nem faz o ponto voar.
        val avgY = c.map { it[1] }.average().toFloat()
        val o = floatArrayOf(sorted[0][0], avgY - 0.04f, sorted[0][2])
        val ex = norm(floatArrayOf(sorted[1][0] - o[0], 0f, sorted[1][2] - o[2]))
        val up = floatArrayOf(0f, 1f, 0f)
        val ez = norm(cross(up, ex))
        fun hDist(a: FloatArray, b: FloatArray): Double {
            val dx = (a[0] - b[0]).toDouble(); val dz = (a[2] - b[2]).toDouble()
            return sqrt(dx * dx + dz * dz)
        }
        val lenX = (hDist(sorted[1], sorted[0]) + hDist(sorted[2], sorted[3])) / 2
        val lenZ = (hDist(sorted[3], sorted[0]) + hDist(sorted[2], sorted[1])) / 2
        if (lenX < 0.05 || lenZ < 0.05) return null
        return BaseFrame(o, ex, ez, up, lenX, lenZ)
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
            val total = synchronized(anchors) { anchors.add(hit.createAnchor()); anchors.size }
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
        if (pts.size < 4) { status.text = "Canto ${pts.size} de 4 marcado. Continue nos cantos da cuba."; return }
        val base = baseFrame(pts.take(4))
        val baseTxt = if (base != null) "Base ${"%.2f".format(Locale.US, base.lenX)} x ${"%.2f".format(Locale.US, base.lenZ)} m" else "Base inválida"
        val dense = denseVolume(pts)
        val r = dense ?: if (pts.size >= 7) computeVolume(pts) else null
        if (r == null) {
            val filled = depthCells.count { it >= 0f }
            val locked = depthLocked.count { it }
            status.text = "$baseTxt · Leitura: ${locked * 100 / (gridX * gridY)}%${if (locked > 500) " OK" else ""} ($locked/${gridX * gridY} travadas)\nGire devagar em volta da banca ou toque 3 pontos altos da pilha (${pts.size - 4}/3)."
            return
        }
        lastResult = r
        val locked = depthLocked.count { it }
        status.text = "Volume ${"%.3f".format(Locale.US, r.first)} m³ · ${"%.0f".format(Locale.US, r.first * density)} kg · Leitura: ${locked * 100 / (gridX * gridY)}%${if (locked > 500) " OK" else ""}\n" +
            "altura média ${"%.2f".format(Locale.US, r.second)} m · pico ${"%.2f".format(Locale.US, r.third)} m · $baseTxt"
    }


    private fun denseVolume(pts: List<FloatArray>): Triple<Double, Double, Double>? {
        val heights = filledHeights().filter { it >= 0f }.map { max(0f, it).toDouble() }.sorted()
        if (heights.size < gridX * gridY / 5) return null // menos de 20% da base mapeada
        val base = baseFrame(pts.take(4)) ?: return null
        val avgH = heights.average()
        val maxH = heights[min(heights.size - 1, (heights.size * 0.98).toInt())]
        return Triple(base.lenX * base.lenZ * avgH, avgH, maxH)
    }

    // volume sobre a base: eixos pelos cantos, altura = distancia ao plano
    private fun computeVolume(pts: List<FloatArray>): Triple<Double, Double, Double>? {
        val base = baseFrame(pts.take(4)) ?: return null
        val (o, ex, ez, up, lenX, lenZ) = base
        val samples = pts.drop(4).map { p ->
            val d = sub(p, o)
            Triple(dot(d, ex) / lenX, dot(d, ez) / lenZ, dot(d, up).coerceIn(0.0, 0.60))
        }.toMutableList()
        listOf(0.0 to 0.0, 1.0 to 0.0, 1.0 to 1.0, 0.0 to 1.0, 0.5 to 0.0, 0.5 to 1.0, 0.0 to 0.5, 1.0 to 0.5)
            .forEach { samples.add(Triple(it.first, it.second, 0.0)) }
        val gx = gridX; val gy = gridY; var sum = 0.0; var maxH = 0.0
        for (j in 0 until gy) for (i in 0 until gx) {
            val u = (i + 0.5) / gx; val v = (j + 0.5) / gy
            var ws = 0.0; var hs = 0.0
            for (p in samples) {
                val w = 1.0 / ((p.first - u) * (p.first - u) + (p.second - v) * (p.second - v) + 0.002)
                ws += w; hs += w * p.third
            }
            val h = hs / ws; sum += h; maxH = max(maxH, h)
        }
        val avgH = sum / (gx * gy)
        return Triple(lenX * lenZ * avgH, avgH, maxH)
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
