package br.flv.arcore

import android.Manifest
import android.media.Image
import android.app.Activity
import android.app.AlertDialog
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
import android.widget.EditText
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
import java.nio.ShortBuffer
import java.util.concurrent.Executors
import java.util.concurrent.atomic.AtomicBoolean
import javax.microedition.khronos.egl.EGLConfig
import javax.microedition.khronos.opengles.GL10
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sqrt
import java.util.EnumSet
import java.util.Locale

// FLV Scanner AR v1.8: relevo AO VIVO desde o 1o ponto, recortado (clip)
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
    // Volume/leitura calculados na thread de fundo (junto da malha); a UI
    // so le e formata. Antes filledHeights+denseVolume rodavam na UI a
    // cada 250 ms e davam soluco.
    @Volatile private var bgVolume: Triple<Double, Double, Double>? = null
    @Volatile private var bgPct = 0
    @Volatile private var bgLocked = 0
    @Volatile private var bgInsideTotal = 0
    private val gridX = 32
    private val gridY = 32 // grade de medicao 32x32 = 1.024 celulas (~2,8 cm cada)
    private val depthCells = FloatArray(gridX * gridY) { -1f }
    private val depthSamples = FloatArray(gridX * gridY * 8) { -1f } // janela temporal 8 frames
    private val depthSampleCount = IntArray(gridX * gridY)
    private val depthSampleIdx = IntArray(gridX * gridY)
    private val depthRejectStreak = IntArray(gridX * gridY)
    private val depthLocked = BooleanArray(gridX * gridY) // estavel (nao congelado)
    // v1.8 (performance): medicao na grade 32x32 acima (era 48x48; a media
    // de alturas de um monte suave nao muda de forma relevante) e desenho
    // com poligonos ainda maiores, 16x16 celulas (17x17 vertices, ~5,7 cm
    // por celula na banca de 0,91 m, ~512 triangulos), reconstruido no
    // maximo a cada 125 ms numa thread de fundo, com double-buffer e
    // buffers GL pre-alocados. Volume/leitura tambem calculados nessa
    // thread; a UI so formata o texto. A camera desenha a cada frame.
    private val renderGridX = 16
    private val renderGridY = 16
    private val renderVertsX = renderGridX + 1
    private val renderVertsY = renderGridY + 1
    private val meshUpdateIntervalNs = 100_000_000L // malha 10x/s
    private val meshExecutor = Executors.newSingleThreadExecutor()
    private val meshBuildInFlight = AtomicBoolean(false)
    @Volatile private var meshGeneration = 0
    @Volatile private var meshDirty = true
    @Volatile private var baseClosedAtNs = 0L // nascimento em gradiente do scanner
    private var lastMeshBuildNs = 0L
    private var lastStatusNs = 0L
    private class MeshData(vertexCount: Int, indexCapacity: Int) {
        val verts = FloatArray(vertexCount * 3)
        val colors = FloatArray(vertexCount * 4)
        val wireColors = FloatArray(vertexCount * 4)
        val indices = ShortArray(indexCapacity)
        // Arestas do arame: GL_LINES le pares, entao a lista de triangulos
        // nao serve (faltariam lados). 5 arestas por celula = 10 indices.
        val wireIndices = ShortArray(indexCapacity / 6 * 10)
        val baseVerts = FloatArray(6 * 3)
        val baseColors = FloatArray(6 * 4)
        val lineVerts = FloatArray(5 * 3)
        @Volatile var generation = -1
        @Volatile var anchorCount = 0
        @Volatile var indexCount = 0
        @Volatile var wireIndexCount = 0
        @Volatile var baseVertexCount = 0
        @Volatile var lineVertexCount = 0
    }
    private val meshBuffers = arrayOf(
        MeshData(renderVertsX * renderVertsY, renderGridX * renderGridY * 6),
        MeshData(renderVertsX * renderVertsY, renderGridX * renderGridY * 6))
    @Volatile private var activeMeshIndex = 0
    private var uploadedMeshGeneration = -1
    private var uploadedMeshIndex = -1
    // Snapshot reutilizado p/ a thread da malha (sem alocar por rebuild).
    private val meshSnapshotDepth = FloatArray(gridX * gridY)
    private val meshSnapshotLocked = BooleanArray(gridX * gridY)
    private val meshSnapshotPts = FloatArray(4 * 3)
    private var meshSnapshotCount = 0
    private var meshSnapshotGeneration = -1
    // Scratch primitivo (sem listas/objetos por celula).
    private val workerMask = BooleanArray(gridX * gridY)
    private val workerFilled = FloatArray(gridX * gridY)
    private val workerSmooth = FloatArray(gridX * gridY)
    @Volatile private var lastSmooth: FloatArray? = null
    private val uiMask = BooleanArray(gridX * gridY)
    private val glMask = BooleanArray(gridX * gridY)
    private val workerMedian = FloatArray(9)
    private val colorStopH = floatArrayOf(0.00f, 0.08f, 0.16f, 0.24f, 0.32f, 0.40f, 0.45f)
    private val colorStopR = floatArrayOf(0.50f, 0.42f, 0.08f, 0.45f, 0.98f, 0.98f, 0.92f)
    private val colorStopG = floatArrayOf(0.34f, 0.52f, 0.78f, 0.88f, 0.85f, 0.52f, 0.20f)
    private val colorStopB = floatArrayOf(0.17f, 0.16f, 0.28f, 0.22f, 0.15f, 0.10f, 0.12f)
    private val sampleScratch = IntArray(25)
    private val temporalScratch = FloatArray(8)
    private val workerHeightScratch = FloatArray(gridX * gridY)
    private val camMatrix = FloatArray(16)
    private val invCamMatrix = FloatArray(16)
    // Intrinsics da camera em cache (imageIntrinsics e seus arrays alocavam
    // a cada amostragem; a config da camera e fixa na sessao).
    private var intrFx = 0f; private var intrFy = 0f
    private var intrCx = 0f; private var intrCy = 0f
    private var intrIw = 0f; private var intrIh = 0f
    private var intrCached = false
    private var anchorScratch = FloatArray(64 * 3)
    private var centerAnchor: Anchor? = null
    private fun resetDepth() {
        depthCells.fill(-1f); depthSamples.fill(-1f)
        depthSampleCount.fill(0); depthSampleIdx.fill(0)
        depthRejectStreak.fill(0); depthLocked.fill(false)
        accSumH.fill(0f); accSumW.fill(0f); accCount.fill(0); cellFrames.fill(0); cellLastFrame.fill(-1); cellSectors.fill(0); frameSeq = 0; lastRawTs = 0L
        bgVolume = null; bgPct = 0; bgLocked = 0; bgInsideTotal = 0
    }
    private var lastDepthNs = 0L
    private var product = ""
    private var origin = "" // por onde foi aberto: enviar volta pra origem
    private var density = 450.0
    private var priorDensity = 450.0
    private var halfBench = false
    private var stableVibrated = false
    private val volumeHistory = ArrayDeque<Pair<Long, Double>>()
    private var calibratedDensity = 0.0 // >0 apos calibracao guiada por caixas
    private var kgPerBox = 0.0
    private var arrangement = "arrumado"
    @Volatile private var frozenResult: Triple<Double, Double, Double>? = null
    private val recentVolumes = ArrayDeque<Triple<Double, Double, Double>>()
    @Volatile private var bgGuide = ""
    @Volatile private var camDistance = 0.0
    private var vibratedFull = false
    private var flashOn = false

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        product = intent?.data?.getQueryParameter("produto") ?: intent?.getStringExtra("produto") ?: ""
        origin = intent?.data?.getQueryParameter("origem") ?: intent?.getStringExtra("origem") ?: ""
        density = intent?.data?.getQueryParameter("densidade")?.toDoubleOrNull()
            ?: intent?.getDoubleExtra("densidade", 450.0) ?: 450.0
        val prefs0 = getSharedPreferences("flv-scanner", MODE_PRIVATE)
        priorDensity = density
        val savedDens = prefs0.getFloat("dens_${product}_arrumado", 0f)
        if (savedDens in 80f..900f && savedDens >= priorDensity * 0.6 && savedDens <= priorDensity * 1.45) {
            density = savedDens.toDouble(); calibratedDensity = density
        } else if (savedDens > 0f) prefs0.edit().remove("dens_${product}_arrumado").apply()
        kgPerBox = prefs0.getFloat("kgcx_$product", 0f).toDouble()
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
            text = "Scanner v2.6 · Aponte os 4 cantos da BORDA da cuba (não em cima do produto).\nFique a 0,6–1,2 m da banca, câmera inclinada. O relevo nasce ao vivo a cada ponto."
            setTextColor(0xFFFFFFFF.toInt()); textSize = 15f
            setBackgroundColor(0x99000000.toInt()); setPadding(28, 20, 28, 20)
        }
        root.addView(status, FrameLayout.LayoutParams(-1, -2, Gravity.TOP))
        // Versao SEMPRE visivel na tela (inclusive no print): acaba a duvida
        // de qual APK esta rodando no aparelho.
        val versionBadge = TextView(this).apply {
            text = "Scanner v2.6"
            setTextColor(0xFFFFFFFF.toInt()); textSize = 16f
            setBackgroundColor(0xFF075E43.toInt()); setPadding(24, 10, 24, 10)
        }
        root.addView(versionBadge, FrameLayout.LayoutParams(-2, -2, Gravity.BOTTOM or Gravity.END).apply {
            setMargins(0, 0, 24, 430)
        })
        // Botoes com peso igual: cabem na tela em qualquer largura.
        // Enviar ganha fileira propria, bem visivel (antes ficava cortado).
        fun rowOf(vararg btns: Button): LinearLayout {
            val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
            for (b in btns) row.addView(b, LinearLayout.LayoutParams(0, -2, 1f))
            return row
        }
        val clear = Button(this).apply { text = "Limpar"; setOnClickListener { clearPoints() } }
        val undo = Button(this).apply { text = "Desfazer ponto"; setOnClickListener { undoPoint() } }
        val calib = Button(this).apply { text = "Calibrar por caixas"; setOnClickListener { calibrateByBoxes() } }
        val freeze = Button(this).apply { text = "Congelar leitura"; setOnClickListener { freezeScan(this) } }
        val flash = Button(this).apply { text = "Lanterna"; setOnClickListener { toggleFlash() } }
        val hist = Button(this).apply { text = "Histórico"; setOnClickListener { showHistory() } }
        val half = Button(this).apply { text = "Meia banca"; setOnClickListener {
            halfBench = !halfBench; text = if (halfBench) "Meia: ON" else "Meia banca"
            Toast.makeText(this@MainActivity, if (halfBench) "Meia banca: 2 primeiros toques na borda de inox, 2 na divisa" else "Banca inteira", Toast.LENGTH_LONG).show()
        } }
        val send = Button(this).apply {
            text = if (intent?.getBooleanExtra("integrado", false) == true) "USAR VOLUME" else "ENVIAR"; textSize = 18f
            setOnClickListener { onSendClicked() }
        }
        val bars = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL }
        bars.addView(rowOf(freeze, flash, hist, half))
        bars.addView(rowOf(clear, undo, calib))
        bars.addView(send, LinearLayout.LayoutParams(-1, -2))
        root.addView(bars, FrameLayout.LayoutParams(-1, -2, Gravity.BOTTOM))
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
    private fun invalidateMesh() {
        meshGeneration++
        meshDirty = true
        lastMeshBuildNs = 0L
    }
    private fun clearPoints() {
        synchronized(anchors) { anchors.forEach { it.detach() }; anchors.clear() }
        centerAnchor?.detach(); centerAnchor = null; baseClosedAtNs = 0L
        resetDepth(); lastResult = null; frozenResult = null; vibratedFull = false; stableVibrated = false; synchronized(volumeHistory) { volumeHistory.clear() }; invalidateMesh()
        status.text = "Pontos limpos. Toque nos 4 cantos da BORDA da cuba, não no produto."
    }
    private fun undoPoint() {
        val total = synchronized(anchors) {
            if (anchors.isNotEmpty()) anchors.removeAt(anchors.size - 1).detach()
            anchors.size
        }
        // desfazer volta um estagio e o relevo recomeca na hora no poligono menor
        if (total < 4) { centerAnchor?.detach(); centerAnchor = null; baseClosedAtNs = 0L; resetDepth(); lastResult = null }
        invalidateMesh()
        updateStatus()
    }

    // Calibracao guiada: com a banca escaneada, Joao informa quantas caixas
    // tem nela e o kg liquido por caixa. Densidade real = kg total / volume.
    // Vale na hora para o kg da tela e vai junto no envio ao FLV, que guarda
    // como exemplo aprendido do produto.
    private fun calibrateByBoxes() {
        val r = lastResult
        if (r == null || r.first <= 0.005) {
            Toast.makeText(this, "Escaneie a banca primeiro (4 cantos + girar em volta)", Toast.LENGTH_LONG).show()
            return
        }
        val boxesInput = EditText(this).apply {
            hint = "Caixas na banca agora (ex.: 4)"; inputType = android.text.InputType.TYPE_CLASS_NUMBER
        }
        val kgInput = EditText(this).apply {
            hint = "Kg líquido por caixa (ex.: 19)"; inputType =
                android.text.InputType.TYPE_CLASS_NUMBER or android.text.InputType.TYPE_NUMBER_FLAG_DECIMAL
        }
        val box = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; setPadding(48, 24, 48, 8)
            addView(boxesInput); addView(kgInput)
            addView(android.widget.CheckBox(this@MainActivity).apply {
                text = "Banca bagunçada/mexida"; id = 9911
            })
        }
        AlertDialog.Builder(this)
            .setTitle("Calibrar densidade por caixas")
            .setMessage("Volume lido: ${"%.3f".format(java.util.Locale.US, r.first)} m³. Informe as caixas desta banca:")
            .setView(box)
            .setPositiveButton("Calibrar") { _, _ ->
                val boxes = boxesInput.text.toString().replace(',', '.').toDoubleOrNull() ?: 0.0
                val kgBox = kgInput.text.toString().replace(',', '.').toDoubleOrNull() ?: 0.0
                if (boxes > 0 && kgBox > 0) {
                    kgPerBox = kgBox
                    arrangement = if (box.findViewById<android.widget.CheckBox>(9911)?.isChecked == true)
                        "baguncado" else "arrumado"
                    val newDensity = boxes * kgBox / r.first
                    if (newDensity !in 80.0..900.0 || newDensity < priorDensity * 0.6 || newDensity > priorDensity * 1.45) {
                        Toast.makeText(this, "Calibração recusada: ${"%.0f".format(newDensity)} kg/m³ fora do esperado (${"%.0f".format(priorDensity * 0.6)}–${"%.0f".format(priorDensity * 1.45)}). Confira caixas e kg.", Toast.LENGTH_LONG).show()
                        return@setPositiveButton
                    }
                    calibratedDensity = newDensity
                    density = calibratedDensity
                    getSharedPreferences("flv-scanner", MODE_PRIVATE).edit()
                        .putFloat("dens_${product}_$arrangement", calibratedDensity.toFloat())
                        .putFloat("kgcx_$product", kgBox.toFloat()).apply()
                    Toast.makeText(this,
                        "Densidade calibrada: ${"%.0f".format(calibratedDensity)} kg/m³",
                        Toast.LENGTH_LONG).show()
                    updateStatus()
                } else Toast.makeText(this, "Informe caixas e kg por caixa", Toast.LENGTH_LONG).show()
            }
            .setNegativeButton("Cancelar", null)
            .show()
    }
    private fun freezeScan(btn: Button) {
        if (frozenResult != null) { frozenResult = null; btn.text = "Congelar leitura"; updateStatus(); return }
        val samples = synchronized(recentVolumes) { recentVolumes.toList() }
        val r = lastResult
        if (r == null) { Toast.makeText(this, "Escaneie a banca primeiro", Toast.LENGTH_LONG).show(); return }
        val use = if (samples.size >= 2) samples.takeLast(3) else listOf(r)
        frozenResult = Triple(use.map { it.first }.average(), use.map { it.second }.average(),
            use.map { it.third }.maxOrNull() ?: r.third)
        lastResult = frozenResult
        btn.text = "Descongelar"
        Toast.makeText(this, "Leitura congelada (média de ${use.size})", Toast.LENGTH_LONG).show()
        updateStatus()
    }
    private fun toggleFlash() {
        val s = session ?: return
        try {
            flashOn = !flashOn
            val cfg = Config(s)
            if (s.isDepthModeSupported(Config.DepthMode.AUTOMATIC)) cfg.depthMode = Config.DepthMode.AUTOMATIC
            cfg.updateMode = Config.UpdateMode.LATEST_CAMERA_IMAGE
            cfg.flashMode = if (flashOn) Config.FlashMode.TORCH else Config.FlashMode.OFF
            s.configure(cfg)
            Toast.makeText(this, if (flashOn) "Lanterna ligada" else "Lanterna desligada", Toast.LENGTH_SHORT).show()
        } catch (e: Exception) { Toast.makeText(this, "Lanterna indisponível: ${e.message}", Toast.LENGTH_LONG).show() }
    }
    private fun showHistory() {
        val prefs = getSharedPreferences("flv-scanner", MODE_PRIVATE)
        val hist = prefs.getString("historico", "") ?: ""
        AlertDialog.Builder(this).setTitle("Histórico de scans")
            .setMessage(if (hist.isEmpty()) "Nenhum scan enviado ainda." else hist)
            .setPositiveButton("Fechar", null).show()
    }
    // Malha 16x16 (alturas em cm) p/ o FLV salvar e mostrar o modelo 3D.
    private fun meshString(): String {
        val sb = StringBuilder()
        for (gy in 0 until 16) for (gx in 0 until 16) {
            var sum = 0f; var cnt = 0
            for (dy in 0..1) for (dx in 0..1) {
                val src = lastSmooth ?: depthCells
                val h = src[(gy * 2 + dy) * gridX + (gx * 2 + dx)]
                if (h >= 0f) { sum += h; cnt++ }
            }
            if (sb.isNotEmpty()) sb.append(',')
            sb.append(if (cnt > 0) Math.round(sum / cnt * 100) else 0)
        }
        return sb.toString()
    }
    // Botao ENVIAR: dentro do FLV (integrado) devolve direto, como sempre.
    // Fora, oferece o destino: aplicativo novo Balanço Hortifruti ou FLV.
    private fun onSendClicked() {
        if (intent?.getBooleanExtra("integrado", false) == true) { sendToFlv(); return }
        if (lastResult == null) { Toast.makeText(this, "Marque os 4 cantos e gire em volta para mapear o relevo (ou toque 3 pontos da pilha)", Toast.LENGTH_LONG).show(); return }
        AlertDialog.Builder(this)
            .setTitle("Enviar scan para onde?")
            .setItems(arrayOf<CharSequence>("Balanço Hortifruti (aplicativo novo)", "FLV")) { _, which ->
                if (which == 0) sendToBalanco() else sendToFlv()
            }
            .setNegativeButton("Cancelar", null)
            .show()
    }
    private fun recordHistory(r: Triple<Double, Double, Double>, kg: Double) {
        val prefs = getSharedPreferences("flv-scanner", MODE_PRIVATE)
        val entry = "${java.text.SimpleDateFormat("dd/MM HH:mm", java.util.Locale("pt", "BR")).format(java.util.Date())} · " +
            "${if (product.isEmpty()) "produto" else product} · ${"%.3f".format(Locale.US, r.first)} m³ · ${"%.0f".format(Locale.US, kg)} kg"
        val old = (prefs.getString("historico", "") ?: "").lines().filter { it.isNotBlank() }.take(19)
        prefs.edit().putString("historico", (listOf(entry) + old).joinToString("\n")).apply()
    }
    // Envio ao aplicativo novo Balanço Hortifruti: abre o app ja com a
    // leitura no link (volume, alturas, cobertura, base e malha 16x16 em
    // cm); la ele escolhe produto/estado e o kg sai da densidade aprendida.
    private fun sendToBalanco() {
        val r = lastResult
        if (r == null) { Toast.makeText(this, "Marque os 4 cantos e gire em volta para mapear o relevo (ou toque 3 pontos da pilha)", Toast.LENGTH_LONG).show(); return }
        val pts = synchronized(anchors) { anchors.map { it.pose.translation } }
        val f = polygonFrame(pts)
        val url = "https://joaocarlooffice-source.github.io/balanco-hortifruti/" +
            "?scan=1&volumeM3=${"%.3f".format(Locale.US, r.first)}" +
            "&avgHeightM=${"%.2f".format(Locale.US, r.second)}&peakM=${"%.2f".format(Locale.US, r.third)}" +
            "&coveragePct=$bgPct" +
            (if (f != null) "&baseComprimentoM=${"%.2f".format(Locale.US, f.lenX)}&baseLarguraM=${"%.2f".format(Locale.US, f.lenZ)}" else "") +
            "&mesh16x16=${meshString()}"
        recordHistory(r, r.first * density)
        startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(url)))
    }
    private fun sendToFlv() {
        val r = lastResult
        if (r == null) { Toast.makeText(this, "Marque os 4 cantos e gire em volta para mapear o relevo (ou toque 3 pontos da pilha)", Toast.LENGTH_LONG).show(); return }
        val kg = r.first * density
        val url = "https://joaocarlooffice-source.github.io/FLV-OPERA-O-/" +
            "?aba=balanco&abrirSessao=1&volume=${"%.3f".format(Locale.US, r.first)}&kg=${"%.1f".format(Locale.US, kg)}&altura=${"%.2f".format(Locale.US, r.second)}&pico=${"%.2f".format(Locale.US, r.third)}" +
            (if (product.isNotEmpty()) "&produto=${Uri.encode(product)}" else "") +
                (if (origin.isNotEmpty()) "&origem=${Uri.encode(origin)}" else "") +
                (if (calibratedDensity > 0) "&densidadeCalibrada=${"%.0f".format(java.util.Locale.US, calibratedDensity)}&arranjo=$arrangement" else "") + "#balanco"
        recordHistory(r, kg)
        if (intent?.getBooleanExtra("integrado", false) == true) {
            // Scanner dentro do FLV: devolve o volume pra tela que chamou,
            // sem link e sem recarregar a pagina.
            val out = Intent()
            out.putExtra("volume", r.first); out.putExtra("kg", kg)
            out.putExtra("altura", r.second); out.putExtra("pico", r.third)
            out.putExtra("produto", product); out.putExtra("origem", origin)
            out.putExtra("densidadeCalibrada", calibratedDensity)
            out.putExtra("arranjo", arrangement)
            out.putExtra("malha", meshString())
            setResult(RESULT_OK, out); finish(); return
        }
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
                    intrCached = false
                    try {
                        val filter = CameraConfigFilter(s)
                            .setTargetFps(EnumSet.of(CameraConfig.TargetFps.TARGET_FPS_30))
                        val best = s.getSupportedCameraConfigs(filter)
                            .minByOrNull { kotlin.math.abs(it.imageSize.width - 960) + kotlin.math.abs(it.imageSize.height - 720) } // camera 720 (960x720, formato da tela)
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
    override fun onDestroy() { meshExecutor.shutdownNow(); super.onDestroy() }

    // ---------- render ----------
    private var bgProgram = 0; private var ptProgram = 0; private var meshProgram = 0; private var lineProgram = 0
    private val quad: FloatBuffer = floatBufferOf(-1f, -1f, 1f, -1f, -1f, 1f, 1f, 1f)
    private var quadUvBuf: FloatBuffer = floatBufferOf(0f, 0f, 1f, 0f, 0f, 1f, 1f, 1f)
    private val viewM = FloatArray(16); private val projM = FloatArray(16); private val mvpM = FloatArray(16)
    // Locations em cache + buffers diretos pre-alocados (zero alocacao/frame).
    private var bgAPos = -1; private var bgAUv = -1
    private var ptAPos = -1; private var ptUMvp = -1; private var ptUColor = -1
    private var meshAPos = -1; private var meshAColor = -1; private var meshUMvp = -1
    private var lineAPos = -1; private var lineUMvp = -1; private var lineUColor = -1
    private val pointBuffer: FloatBuffer = directFloatBuffer(64 * 3)
    private val meshVertexBuffer: FloatBuffer = directFloatBuffer(renderVertsX * renderVertsY * 3)
    private val meshColorBuffer: FloatBuffer = directFloatBuffer(renderVertsX * renderVertsY * 4)
    private val wireColorBuffer: FloatBuffer = directFloatBuffer(renderVertsX * renderVertsY * 4)
    private val meshIndexBuffer: ShortBuffer = directShortBuffer(renderGridX * renderGridY * 6)
    private val wireIndexBuffer: ShortBuffer = directShortBuffer(renderGridX * renderGridY * 10)
    private val baseVertexBuffer: FloatBuffer = directFloatBuffer(6 * 3)
    private val baseColorBuffer: FloatBuffer = directFloatBuffer(6 * 4)
    private val lineVertexBuffer: FloatBuffer = directFloatBuffer(5 * 3)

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
        bgAPos = GLES20.glGetAttribLocation(bgProgram, "aPos")
        bgAUv = GLES20.glGetAttribLocation(bgProgram, "aUv")
        ptAPos = GLES20.glGetAttribLocation(ptProgram, "aPos")
        ptUMvp = GLES20.glGetUniformLocation(ptProgram, "uMvp")
        ptUColor = GLES20.glGetUniformLocation(ptProgram, "uColor")
        meshAPos = GLES20.glGetAttribLocation(meshProgram, "aPos")
        meshAColor = GLES20.glGetAttribLocation(meshProgram, "aColor")
        meshUMvp = GLES20.glGetUniformLocation(meshProgram, "uMvp")
        lineAPos = GLES20.glGetAttribLocation(lineProgram, "aPos")
        lineUMvp = GLES20.glGetUniformLocation(lineProgram, "uMvp")
        lineUColor = GLES20.glGetUniformLocation(lineProgram, "uColor")
        uploadedMeshGeneration = -1; uploadedMeshIndex = -1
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
        try {
            quad.position(0)
            frame.transformCoordinates2d(
                Coordinates2d.OPENGL_NORMALIZED_DEVICE_COORDINATES, quad,
                Coordinates2d.TEXTURE_NORMALIZED, quadUvBuf)
        } catch (e: Exception) {}
        quad.position(0); GLES20.glEnableVertexAttribArray(bgAPos)
        GLES20.glVertexAttribPointer(bgAPos, 2, GLES20.GL_FLOAT, false, 0, quad)
        quadUvBuf.position(0); GLES20.glEnableVertexAttribArray(bgAUv)
        GLES20.glVertexAttribPointer(bgAUv, 2, GLES20.GL_FLOAT, false, 0, quadUvBuf)
        GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, cameraTextureId)
        GLES20.glDrawArrays(GLES20.GL_TRIANGLE_STRIP, 0, 4)
        GLES20.glDisableVertexAttribArray(bgAPos); GLES20.glDisableVertexAttribArray(bgAUv)
        // pontos ancorados: um buffer so, no maximo 2 draw calls
        val cam = frame.camera
        if (cam.trackingState != TrackingState.TRACKING) return
        cam.getViewMatrix(viewM, 0); cam.getProjectionMatrix(projM, 0, 0.05f, 30f)
        Matrix.multiplyMM(mvpM, 0, projM, 0, viewM, 0)
        val anchorCount = snapshotAnchors()
        if (anchorCount > 0) {
            // canto desenhado no nivel da borda (snap), nao flutuando no monte
            if (anchorCount >= 2) {
                val snapY = rimYSnapshot(anchorScratch, anchorCount)
                val corners = min(4, anchorCount)
                for (i in 0 until corners) anchorScratch[i * 3 + 1] = snapY
            }
            val drawCount = min(64, anchorCount)
            pointBuffer.position(0); pointBuffer.put(anchorScratch, 0, drawCount * 3); pointBuffer.position(0)
            GLES20.glEnable(GLES20.GL_DEPTH_TEST)
            GLES20.glUseProgram(ptProgram)
            GLES20.glUniformMatrix4fv(ptUMvp, 1, false, mvpM, 0)
            GLES20.glEnableVertexAttribArray(ptAPos)
            GLES20.glVertexAttribPointer(ptAPos, 3, GLES20.GL_FLOAT, false, 0, pointBuffer)
            val cornerCount = min(4, drawCount)
            GLES20.glUniform4f(ptUColor, 0.13f, 0.77f, 0.37f, 1f)
            GLES20.glDrawArrays(GLES20.GL_POINTS, 0, cornerCount)
            if (drawCount > cornerCount) {
                GLES20.glUniform4f(ptUColor, 0.94f, 0.27f, 0.27f, 1f)
                GLES20.glDrawArrays(GLES20.GL_POINTS, cornerCount, drawCount - cornerCount)
            }
            GLES20.glDisableVertexAttribArray(ptAPos)
        }
        drawSheet()
    }

    // Copia as anchors p/ array primitivo reutilizado (sem map/listas/frame).
    private fun snapshotAnchors(): Int = synchronized(anchors) {
        if (anchors.size * 3 > anchorScratch.size) anchorScratch = FloatArray(anchors.size * 3)
        for (i in anchors.indices) {
            val t = anchors[i].pose.translation
            anchorScratch[i * 3] = t[0]; anchorScratch[i * 3 + 1] = t[1]; anchorScratch[i * 3 + 2] = t[2]
        }
        anchors.size
    }
    private fun rimYSnapshot(pts: FloatArray, count: Int): Float {
        val n = min(4, count)
        var a = pts[1]; var b = Float.MAX_VALUE
        for (i in 1 until n) {
            val y = pts[i * 3 + 1]
            if (y < a) { b = a; a = y } else if (y < b) b = y
        }
        return if (n >= 4) b else a
    }

    // Relevo topografico recortado pelo poligono, cor por altura em
    // gradiente (sem branco). Celula travada = solida; lendo = translucida.
    // Celulas cujo centro cai DENTRO do poligono da banca (clip).
    private fun insideCells(f: PolyFrame, mask: BooleanArray) {
        val du = (f.uMax - f.uMin) / gridX
        val dv = (f.vMax - f.vMin) / gridY
        for (y in 0 until gridY) {
            val v = f.vMin + (y + 0.5) * dv
            val baseX = f.o[0] + f.ez[0] * v
            val baseZ = f.o[2] + f.ez[2] * v
            for (x in 0 until gridX) {
                val u = f.uMin + (x + 0.5) * du
                val wx = (baseX + f.ex[0] * u).toFloat()
                val wz = (baseZ + f.ex[2] * u).toFloat()
                mask[y * gridX + x] = f.insideXZ(wx, wz)
            }
        }
    }
    // Mesma matematica da v1.6 (micro-buraco + mediana espacial 3x3), mas
    // com arrays primitivos reutilizados: nenhuma lista/objeto por celula.
    private fun filledHeights(f: PolyFrame, depth: FloatArray, mask: BooleanArray,
                              out: FloatArray, smooth: FloatArray, median: FloatArray) {
        insideCells(f, mask)
        System.arraycopy(depth, 0, out, 0, depth.size)
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val i = y * gridX + x
            if (!mask[i]) { out[i] = -1f; continue }
            if (out[i] >= 0f) continue
            var sum = 0f; var n = 0
            for (dy in -1..1) for (dx in -1..1) {
                if (dx == 0 && dy == 0) continue
                val nx = x + dx; val ny = y + dy
                if (nx in 0 until gridX && ny in 0 until gridY) {
                    val ni = ny * gridX + nx
                    if (mask[ni] && depth[ni] >= 0f) { sum += depth[ni]; n++ }
                }
            }
            if (n >= 3) out[i] = sum / n // micro-buraco cercado: media das vizinhas
        }
        System.arraycopy(out, 0, smooth, 0, out.size)
        for (y in 0 until gridY) for (x in 0 until gridX) {
            val i = y * gridX + x
            if (!mask[i] || out[i] < 0f) continue
            var n = 0
            for (dy in -1..1) for (dx in -1..1) {
                val nx = x + dx; val ny = y + dy
                if (nx in 0 until gridX && ny in 0 until gridY) {
                    val ni = ny * gridX + nx
                    if (mask[ni] && out[ni] >= 0f) median[n++] = out[ni]
                }
            }
            if (n >= 5) {
                // insertion sort primitivo (n <= 9), mediana igual a v1.6
                for (a in 1 until n) {
                    val v = median[a]; var b = a - 1
                    while (b >= 0 && median[b] > v) { median[b + 1] = median[b]; b-- }
                    median[b + 1] = v
                }
                smooth[i] = median[n / 2]
            }
        }
    }
    // Gradiente continuo p/ banca real (0-45 cm), SEM branco saturando.
    private fun sheetColorInto(h: Float, locked: Boolean, colors: FloatArray, offset: Int) {
        val hc = h.coerceIn(0f, 0.45f)
        var i = 0
        while (i < colorStopH.size - 2 && hc > colorStopH[i + 1]) i++
        val h0 = colorStopH[i]; val h1 = colorStopH[i + 1]
        val t = if (h1 > h0) (hc - h0) / (h1 - h0) else 0f
        colors[offset] = colorStopR[i] + (colorStopR[i + 1] - colorStopR[i]) * t
        colors[offset + 1] = colorStopG[i] + (colorStopG[i + 1] - colorStopG[i]) * t
        colors[offset + 2] = colorStopB[i] + (colorStopB[i + 1] - colorStopB[i]) * t
        colors[offset + 3] = if (locked) 0.90f else 0.45f
    }
    // Constroi a malha DESENHADA (16x16, poligonos maiores) a partir da grade de medicao
    // 32x32, na thread de fundo. Triangulo so entra se os 3 vertices estao
    // dentro da banca e com altura lida (mesmo clip da v1.6).
    private fun buildMeshData(data: MeshData, pts: List<FloatArray>,
                              depth: FloatArray, locked: BooleanArray) {
        data.indexCount = 0; data.baseVertexCount = 0; data.lineVertexCount = 0
        if (pts.size < 2) return
        val poly = orderedPolygon(pts)
        val baseY = rimY(pts) - 0.035f
        if (poly.size >= 3) { // preenchimento da base: leque de triangulos
            var vi = 0; var ci = 0
            for (i in 1 until poly.size - 1) {
                for (k in 0..2) {
                    val pt = when (k) { 0 -> poly[0]; 1 -> poly[i]; else -> poly[i + 1] }
                    data.baseVerts[vi++] = pt[0]; data.baseVerts[vi++] = baseY + 0.002f; data.baseVerts[vi++] = pt[2]
                    data.baseColors[ci++] = 1f; data.baseColors[ci++] = 0.62f
                    data.baseColors[ci++] = 0.10f; data.baseColors[ci++] = 0.16f
                }
            }
            data.baseVertexCount = vi / 3
        }
        var li = 0
        val lineCount = if (poly.size >= 3) poly.size + 1 else poly.size
        for (i in 0 until lineCount) {
            val pt = poly[i % poly.size]
            data.lineVerts[li++] = pt[0]; data.lineVerts[li++] = baseY + 0.006f; data.lineVerts[li++] = pt[2]
        }
        data.lineVertexCount = lineCount
        if (pts.size < 3) return
        val f = polygonFrame(pts) ?: return
        filledHeights(f, depth, workerMask, workerFilled, workerSmooth, workerMedian)
        lastSmooth = workerSmooth.copyOf()
        // Volume + leitura calculados aqui (thread de fundo), com a mesma
        // matematica do denseVolume antigo: altura media das celulas
        // validas de dentro x area do poligono; pico = percentil 98.
        // A UI so formata o texto a partir destes campos.
        var insideTotal = 0; var lockedCount = 0; var n = 0; var sum = 0.0
        for (i in workerMask.indices) {
            if (!workerMask[i]) continue
            insideTotal++
            if (locked[i]) lockedCount++
            if (workerSmooth[i] >= 0f) {
                val h = max(0f, workerSmooth[i])
                workerHeightScratch[n++] = h; sum += h.toDouble()
            }
        }
        bgInsideTotal = insideTotal; bgLocked = lockedCount
        bgPct = lockedCount * 100 / max(1, insideTotal)
        bgVolume = if (insideTotal == 0 || n < insideTotal / 5) null else {
            // menos de 20% da banca mapeada = sem volume ainda
            java.util.Arrays.sort(workerHeightScratch, 0, n)
            val avgH = sum / n
            val maxH = workerHeightScratch[min(n - 1, (n * 0.98).toInt())].toDouble()
            Triple(f.area * avgH, avgH, maxH)
        }
        if (pts.size >= 4) bgVolume?.let {
            if (frozenResult == null) lastResult = it
            synchronized(recentVolumes) {
                if (recentVolumes.isEmpty() || kotlin.math.abs(recentVolumes.last().first - it.first) > 0.001) {
                    recentVolumes.addLast(it); while (recentVolumes.size > 5) recentVolumes.removeFirst()
                }
            }
        }
        // Guia de cobertura: centroide das celulas ainda nao travadas
        var missX = 0.0; var missY = 0.0; var missN = 0
        for (i in workerMask.indices) if (workerMask[i] && !locked[i]) {
            missX += (i % gridX).toDouble() / gridX; missY += (i / gridX).toDouble() / gridY; missN++
        }
        bgGuide = if (missN == 0 || bgPct >= 95) "" else {
            val mx = missX / missN; val my = missY / missN
            val horiz = if (mx < 0.38) "para a esquerda" else if (mx > 0.62) "para a direita" else ""
            val vert = if (my < 0.38) "para a frente" else if (my > 0.62) "para o fundo" else ""
            val dir = listOf(horiz, vert).filter { it.isNotEmpty() }.joinToString(" e ")
            if (dir.isEmpty()) "Gire devagar em volta da banca" else "Falta leitura $dir: gire a câmera para lá"
        }
        val du = (f.uMax - f.uMin) / gridX
        val dv = (f.vMax - f.vMin) / gridY
        for (ry in 0 until renderVertsY) {
            val sy = (ry * (gridY - 1) + renderGridY / 2) / renderGridY
            val v = f.vMin + (sy + 0.5) * dv
            for (rx in 0 until renderVertsX) {
                val sx = (rx * (gridX - 1) + renderGridX / 2) / renderGridX
                val src = sy * gridX + sx
                val dst = ry * renderVertsX + rx
                val h = max(0f, workerSmooth[src])
                val u = f.uMin + (sx + 0.5) * du
                // Poligono por poligono, DA BORDA/BASE ATE O TOPO: apos o 4o
                // ponto fecha a base e a criacao comeca no anel da borda,
                // avanca para dentro e para cima, e o topo/centro nasce por
                // ultimo. Cada poligono sobe do fundo ate a sua altura.
                val elapsedMs = if (baseClosedAtNs == 0L) 9999f
                    else (System.nanoTime() - baseClosedAtNs) / 1_000_000f
                val dxn = (rx - renderGridX / 2f) / (renderGridX / 2f)
                val dyn = (ry - renderGridY / 2f) / (renderGridY / 2f)
                val distCenter = kotlin.math.sqrt(dxn * dxn + dyn * dyn) / 1.4142f
                val order = 1f - distCenter // borda = 0 (primeiro), centro/topo = 1
                val front = elapsedMs / 1600f * 1.30f
                var reveal = ((front - order) / 0.22f).coerceIn(0f, 1f)
                reveal = reveal * reveal * (3f - 2f * reveal) // smoothstep
                data.verts[dst * 3] = (f.o[0] + f.ex[0] * u + f.ez[0] * v).toFloat()
                data.verts[dst * 3 + 1] = f.o[1] + h * reveal // sobe da base
                data.verts[dst * 3 + 2] = (f.o[2] + f.ex[2] * u + f.ez[2] * v).toFloat()
                val lockedBoost = if (locked[src]) 1f else 0.55f
                data.colors[dst * 4] = 1f; data.colors[dst * 4 + 1] = 1f
                data.colors[dst * 4 + 2] = 1f
                data.colors[dst * 4 + 3] = 0.10f * reveal * lockedBoost
                data.wireColors[dst * 4] = 1f; data.wireColors[dst * 4 + 1] = 1f
                data.wireColors[dst * 4 + 2] = 1f
                data.wireColors[dst * 4 + 3] = 0.95f * reveal * lockedBoost
            }
        }
        var ii = 0
        var wi = 0
        for (ry in 0 until renderGridY) {
            val sy0 = (ry * (gridY - 1) + renderGridY / 2) / renderGridY
            val sy1 = ((ry + 1) * (gridY - 1) + renderGridY / 2) / renderGridY
            for (rx in 0 until renderGridX) {
                val sx0 = (rx * (gridX - 1) + renderGridX / 2) / renderGridX
                val sx1 = ((rx + 1) * (gridX - 1) + renderGridX / 2) / renderGridX
                val sa = sy0 * gridX + sx0; val sb = sy0 * gridX + sx1
                val sc = sy1 * gridX + sx0; val sd = sy1 * gridX + sx1
                val a = ry * renderVertsX + rx; val b = a + 1
                val c = a + renderVertsX; val d = c + 1
                if (workerMask[sa] && workerMask[sb] && workerMask[sc] &&
                    workerSmooth[sa] >= 0f && workerSmooth[sb] >= 0f && workerSmooth[sc] >= 0f) {
                    data.indices[ii++] = a.toShort(); data.indices[ii++] = b.toShort(); data.indices[ii++] = c.toShort()
                    // arestas a-b, b-c (diagonal) e c-a
                    data.wireIndices[wi++] = a.toShort(); data.wireIndices[wi++] = b.toShort()
                    data.wireIndices[wi++] = b.toShort(); data.wireIndices[wi++] = c.toShort()
                    data.wireIndices[wi++] = c.toShort(); data.wireIndices[wi++] = a.toShort()
                }
                if (workerMask[sb] && workerMask[sd] && workerMask[sc] &&
                    workerSmooth[sb] >= 0f && workerSmooth[sd] >= 0f && workerSmooth[sc] >= 0f) {
                    data.indices[ii++] = b.toShort(); data.indices[ii++] = d.toShort(); data.indices[ii++] = c.toShort()
                    // arestas b-d e d-c (a diagonal b-c ja entrou acima)
                    data.wireIndices[wi++] = b.toShort(); data.wireIndices[wi++] = d.toShort()
                    data.wireIndices[wi++] = d.toShort(); data.wireIndices[wi++] = c.toShort()
                }
            }
        }
        data.indexCount = ii
        data.wireIndexCount = wi
    }
    private fun scheduleMeshBuild(anchorCount: Int) {
        if (anchorCount < 2 || meshBuildInFlight.get()) return
        val now = System.nanoTime()
        if (!meshDirty && now - lastMeshBuildNs < meshUpdateIntervalNs) return
        if (!meshBuildInFlight.compareAndSet(false, true)) return
        lastMeshBuildNs = now; meshDirty = false
        meshSnapshotCount = min(4, anchorCount)
        meshSnapshotGeneration = meshGeneration
        System.arraycopy(anchorScratch, 0, meshSnapshotPts, 0, meshSnapshotCount * 3)
        System.arraycopy(depthCells, 0, meshSnapshotDepth, 0, depthCells.size)
        System.arraycopy(depthLocked, 0, meshSnapshotLocked, 0, depthLocked.size)
        val targetIndex = 1 - activeMeshIndex
        val target = meshBuffers[targetIndex]
        val generation = meshSnapshotGeneration
        val count = meshSnapshotCount
        try {
            meshExecutor.execute {
                try {
                    val pts = ArrayList<FloatArray>(count)
                    for (i in 0 until count) pts.add(floatArrayOf(
                        meshSnapshotPts[i * 3], meshSnapshotPts[i * 3 + 1], meshSnapshotPts[i * 3 + 2]))
                    buildMeshData(target, pts, meshSnapshotDepth, meshSnapshotLocked)
                    if (generation == meshGeneration) {
                        target.generation = generation
                        target.anchorCount = count
                        activeMeshIndex = targetIndex
                    }
                } catch (e: Exception) {
                } finally {
                    meshBuildInFlight.set(false)
                }
            }
        } catch (e: Exception) {
            meshBuildInFlight.set(false)
        }
    }
    // Desenha a malha ja pronta (double-buffer): 1 draw call indexado p/ o
    // manto + base + contorno. Upload p/ GPU so quando a malha muda.
    private fun drawSheet() {
        val anchorCount = snapshotAnchors()
        if (anchorCount < 2) return
        if (baseClosedAtNs != 0L && System.nanoTime() - baseClosedAtNs < 1_800_000_000L) meshDirty = true
        scheduleMeshBuild(anchorCount)
        val dataIndex = activeMeshIndex
        val data = meshBuffers[dataIndex]
        if (data.generation != meshGeneration || data.anchorCount < 2) return
        if (uploadedMeshGeneration != data.generation || uploadedMeshIndex != dataIndex) {
            meshVertexBuffer.position(0); meshVertexBuffer.put(data.verts); meshVertexBuffer.position(0)
            meshColorBuffer.position(0); meshColorBuffer.put(data.colors); meshColorBuffer.position(0)
            wireColorBuffer.position(0); wireColorBuffer.put(data.wireColors); wireColorBuffer.position(0)
            meshIndexBuffer.position(0)
            if (data.indexCount > 0) meshIndexBuffer.put(data.indices, 0, data.indexCount)
            meshIndexBuffer.position(0)
            wireIndexBuffer.position(0)
            if (data.wireIndexCount > 0) wireIndexBuffer.put(data.wireIndices, 0, data.wireIndexCount)
            wireIndexBuffer.position(0)
            baseVertexBuffer.position(0); baseVertexBuffer.put(data.baseVerts); baseVertexBuffer.position(0)
            baseColorBuffer.position(0); baseColorBuffer.put(data.baseColors); baseColorBuffer.position(0)
            lineVertexBuffer.position(0); lineVertexBuffer.put(data.lineVerts); lineVertexBuffer.position(0)
            uploadedMeshGeneration = data.generation; uploadedMeshIndex = dataIndex
        }
        GLES20.glEnable(GLES20.GL_BLEND)
        GLES20.glBlendFunc(GLES20.GL_SRC_ALPHA, GLES20.GL_ONE_MINUS_SRC_ALPHA)
        GLES20.glEnable(GLES20.GL_DEPTH_TEST) // malha se oculta como objeto 3D
        GLES20.glDepthMask(false)
        if (data.baseVertexCount > 0 || data.indexCount > 0) {
            GLES20.glUseProgram(meshProgram)
            GLES20.glUniformMatrix4fv(meshUMvp, 1, false, mvpM, 0)
            GLES20.glEnableVertexAttribArray(meshAPos)
            GLES20.glEnableVertexAttribArray(meshAColor)
            if (data.baseVertexCount > 0) {
                baseVertexBuffer.position(0); baseColorBuffer.position(0)
                GLES20.glVertexAttribPointer(meshAPos, 3, GLES20.GL_FLOAT, false, 0, baseVertexBuffer)
                GLES20.glVertexAttribPointer(meshAColor, 4, GLES20.GL_FLOAT, false, 0, baseColorBuffer)
                GLES20.glDrawArrays(GLES20.GL_TRIANGLES, 0, data.baseVertexCount)
            }
            // v1.10 anti-travamento: so o arame, sem fundo transparente
            GLES20.glDisableVertexAttribArray(meshAPos)
            GLES20.glDisableVertexAttribArray(meshAColor)
            if (data.wireIndexCount > 0) { // arestas brancas do arame triangular
                GLES20.glUseProgram(meshProgram)
                GLES20.glUniformMatrix4fv(meshUMvp, 1, false, mvpM, 0)
                meshVertexBuffer.position(0); wireColorBuffer.position(0); wireIndexBuffer.position(0)
                GLES20.glEnableVertexAttribArray(meshAPos)
                GLES20.glEnableVertexAttribArray(meshAColor)
                GLES20.glVertexAttribPointer(meshAPos, 3, GLES20.GL_FLOAT, false, 0, meshVertexBuffer)
                GLES20.glVertexAttribPointer(meshAColor, 4, GLES20.GL_FLOAT, false, 0, wireColorBuffer)
                GLES20.glLineWidth(4f) // arame mais grossinho p/ visualizacao
                GLES20.glDrawElements(GLES20.GL_LINES, data.wireIndexCount,
                    GLES20.GL_UNSIGNED_SHORT, wireIndexBuffer)
                GLES20.glDisableVertexAttribArray(meshAPos)
                GLES20.glDisableVertexAttribArray(meshAColor)
            }
        }
        GLES20.glDisable(GLES20.GL_DEPTH_TEST)
        if (data.lineVertexCount > 0) {
            GLES20.glUseProgram(lineProgram)
            GLES20.glUniformMatrix4fv(lineUMvp, 1, false, mvpM, 0)
            GLES20.glUniform4f(lineUColor, 1f, 0.55f, 0.05f, 1f)
            lineVertexBuffer.position(0)
            GLES20.glEnableVertexAttribArray(lineAPos)
            GLES20.glVertexAttribPointer(lineAPos, 3, GLES20.GL_FLOAT, false, 0, lineVertexBuffer)
            GLES20.glLineWidth(7f)
            GLES20.glDrawArrays(GLES20.GL_LINE_STRIP, 0, data.lineVertexCount)
            GLES20.glDisableVertexAttribArray(lineAPos)
        }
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
    // Acesso direto aos planos (buffer/strides extraidos 1x por frame de
    // depth): antes mmAt/confAt reabriam img.planes[0] a cada pixel.
    private fun mmAt(buf: ByteBuffer, rowStride: Int, pixelStride: Int,
                     width: Int, height: Int, x: Int, y: Int): Int {
        if (x !in 0 until width || y !in 0 until height) return 0
        val idx = y * rowStride + x * pixelStride
        return (buf.get(idx).toInt() and 0xFF) or ((buf.get(idx + 1).toInt() and 0xFF) shl 8)
    }
    private fun confAt(buf: ByteBuffer, rowStride: Int, pixelStride: Int,
                       width: Int, height: Int, x: Int, y: Int): Int {
        if (x !in 0 until width || y !in 0 until height) return 0
        return buf.get(y * rowStride + x * pixelStride).toInt() and 0xFF
    }
    // Mediana de janela: raw depth com confianca quando houver, senao o
    // depth suavizado (cheio) na mesma janela.
    private fun medianOfScratch(n: Int): Int {
        for (a in 1 until n) {
            val v = sampleScratch[a]; var b = a - 1
            while (b >= 0 && sampleScratch[b] > v) { sampleScratch[b + 1] = sampleScratch[b]; b-- }
            sampleScratch[b + 1] = v
        }
        return sampleScratch[n / 2]
    }
    private fun sampleDepthMm(depthPlane: Image.Plane, depthW: Int, depthH: Int,
                              rawPlane: Image.Plane?, rawW: Int, rawH: Int,
                              confPlane: Image.Plane?, confW: Int, confH: Int,
                              cxPx: Double, cyPx: Double): Int {
        if (rawPlane != null && confPlane != null) {
            val rx = (cxPx * rawW / depthW).toInt()
            val ry = (cyPx * rawH / depthH).toInt()
            var n = 0
            for (dy in -2..2) for (dx in -2..2) {
                val mm = mmAt(rawPlane.buffer, rawPlane.rowStride, rawPlane.pixelStride,
                    rawW, rawH, rx + dx, ry + dy)
                val cf = confAt(confPlane.buffer, confPlane.rowStride, confPlane.pixelStride,
                    confW, confH, ((rx + dx) * confW / rawW), ((ry + dy) * confH / rawH))
                if (mm in 250..3500 && cf >= 96) sampleScratch[n++] = mm
            }
            if (n >= 3) return medianOfScratch(n)
        }
        var n = 0
        for (dy in -1..1) for (dx in -1..1) {
            val mm = mmAt(depthPlane.buffer, depthPlane.rowStride, depthPlane.pixelStride,
                depthW, depthH, cxPx.toInt() + dx, cyPx.toInt() + dy)
            if (mm in 250..3500) sampleScratch[n++] = mm
        }
        return if (n == 0) 0 else medianOfScratch(n)
    }
    // Matriz 4x4 column-major da pose (camera->mundo) e sua inversa
    // (mundo->camera), direto do quaternion+translacao, nos arrays
    // reutilizados e sem alocar. Inversa de [R|t] rigida = [R^T|-R^T t].
    private fun poseMatrices(pose: Pose, m: FloatArray, inv: FloatArray) {
        val qx = pose.qx(); val qy = pose.qy(); val qz = pose.qz(); val qw = pose.qw()
        val tx = pose.tx(); val ty = pose.ty(); val tz = pose.tz()
        val xx = qx * qx; val yy = qy * qy; val zz = qz * qz
        val xy = qx * qy; val xz = qx * qz; val yz = qy * qz
        val wx = qw * qx; val wy = qw * qy; val wz = qw * qz
        m[0] = 1f - 2f * (yy + zz); m[1] = 2f * (xy + wz); m[2] = 2f * (xz - wy); m[3] = 0f
        m[4] = 2f * (xy - wz); m[5] = 1f - 2f * (xx + zz); m[6] = 2f * (yz + wx); m[7] = 0f
        m[8] = 2f * (xz + wy); m[9] = 2f * (yz - wx); m[10] = 1f - 2f * (xx + yy); m[11] = 0f
        m[12] = tx; m[13] = ty; m[14] = tz; m[15] = 1f
        inv[0] = m[0]; inv[1] = m[4]; inv[2] = m[8]; inv[3] = 0f
        inv[4] = m[1]; inv[5] = m[5]; inv[6] = m[9]; inv[7] = 0f
        inv[8] = m[2]; inv[9] = m[6]; inv[10] = m[10]; inv[11] = 0f
        inv[12] = -(m[0] * tx + m[1] * ty + m[2] * tz)
        inv[13] = -(m[4] * tx + m[5] * ty + m[6] * tz)
        inv[14] = -(m[8] * tx + m[9] * ty + m[10] * tz)
        inv[15] = 1f
    }
    // v1.14 (consenso Claude+Gemini+ChatGPT): FORWARD SPLATTING.
    // Antes: projetava a celula na tela, lia o depth e gravava a altura
    // naquela celula -- paralaxe: o raio bate no monte em outro X/Y e a
    // celula baixa herdava a altura do pico (malha flutuando).
    // Agora: desprojeta cada pixel do RAW depth (confianca >= 128, sem o
    // depth suavizado que inventa pixel no ar), transforma p/ o mundo e
    // so entao escolhe a celula onde o ponto caiu, no referencial da
    // banca. Acumulador ponderado por confianca x seno da elevacao
    // (angulo rasante < ~25 graus e rejeitado), correcao de altura pela
    // borda a cada quadro e rejeicao de outlier por celula.
    private val accSumH = FloatArray(gridX * gridY)
    private val accSumW = FloatArray(gridX * gridY)
    private val accCount = IntArray(gridX * gridY)
    private val cellFrames = IntArray(gridX * gridY)
    private val cellLastFrame = IntArray(gridX * gridY) { -1 }
    private val cellSectors = IntArray(gridX * gridY)
    private var frameSeq = 0
    private var lastRawTs = 0L
    private fun accumulateDepth(frame: Frame) {
        val pts = synchronized(anchors) { anchors.take(4).map { it.pose.translation } }
        if (pts.size < 4) return // base fechada: referencial rigido da banca
        val depthNow = System.nanoTime()
        if (depthNow - lastDepthNs < 150_000_000L) return
        lastDepthNs = depthNow
        if (frame.camera.trackingState != TrackingState.TRACKING) return
        val f = polygonFrame(pts) ?: return
        var raw: Image? = null; var conf: Image? = null
        try { raw = frame.acquireRawDepthImage16Bits() } catch (e: Exception) { return }
        try { conf = frame.acquireRawDepthConfidenceImage() } catch (e: Exception) {}
        if (raw == null || conf == null) {
            try { conf?.close() } catch (e: Exception) {}
            try { raw?.close() } catch (e: Exception) {}
            return
        }
        try {
            if (raw.timestamp == lastRawTs) return // depth reprojetado, nao e leitura nova
            lastRawTs = raw.timestamp
            val intr = frame.camera.textureIntrinsics
            val sx = raw.width.toFloat() / intr.imageDimensions[0]
            val sy = raw.height.toFloat() / intr.imageDimensions[1]
            val fx = intr.focalLength[0] * sx; val fy = intr.focalLength[1] * sy
            val cx = intr.principalPoint[0] * sx; val cy = intr.principalPoint[1] * sy
            poseMatrices(frame.camera.pose, camMatrix, invCamMatrix)
            centerAnchor?.let { camDistance = dist(floatArrayOf(camMatrix[12], camMatrix[13], camMatrix[14]), it.pose.translation) }
            val camY = camMatrix[13]
            val rp = raw.planes[0]; val cp = conf.planes[0]
            val rb = rp.buffer; val cb = cp.buffer
            val du = (f.uMax - f.uMin) / gridX
            val dv = (f.vMax - f.vMin) / gridY
            // 1a passada: pontos da borda (anel logo fora da cuba, na altura
            // da borda) p/ corrigir o zero de altura deste quadro.
            val rim = ArrayList<Float>(256)
            // buffer temporario de pontos aceitos: u, v, h, peso
            val buf = FloatArray(8192 * 4); var m = 0
            var py = 0
            while (py < raw.height) {
                var px = 0
                while (px < raw.width) {
                    val cf = cb.get(py * cp.rowStride + px * cp.pixelStride).toInt() and 0xFF
                    if (cf >= 128) {
                        val mm = ((rb.get(py * rp.rowStride + px * rp.pixelStride).toInt() and 0xFF) or
                            ((rb.get(py * rp.rowStride + px * rp.pixelStride + 1).toInt() and 0xFF) shl 8))
                        val z = mm / 1000f
                        if (z in 0.4f..1.8f) {
                            val lx = (px - cx) * z / fx
                            val ly = (cy - py) * z / fy
                            val lz = -z
                            val pwx = camMatrix[0] * lx + camMatrix[4] * ly + camMatrix[8] * lz + camMatrix[12]
                            val pwy = camMatrix[1] * lx + camMatrix[5] * ly + camMatrix[9] * lz + camMatrix[13]
                            val pwz = camMatrix[2] * lx + camMatrix[6] * ly + camMatrix[10] * lz + camMatrix[14]
                            val dxw = pwx - f.o[0]
                            val dyw = pwy - f.o[1]
                            val dzw = pwz - f.o[2]
                            val u = dxw * f.ex[0] + dzw * f.ex[2]
                            val v = dxw * f.ez[0] + dzw * f.ez[2]
                            val h = dyw // altura acima do fundo da cuba
                            val inU = u >= f.uMin && u < f.uMax
                            val inV = v >= f.vMin && v < f.vMax
                            if (!inU || !inV) {
                                // anel da borda: ate 4 cm fora, altura perto da borda (0,04)
                                val nearU = u >= f.uMin - 0.04 && u < f.uMax + 0.04
                                val nearV = v >= f.vMin - 0.04 && v < f.vMax + 0.04
                                if (nearU && nearV && abs(h - 0.035f) < 0.05f && rim.size < 512)
                                    rim.add(h - 0.035f)
                            } else if (h >= -0.02f && h <= 0.55f) {
                                val dist = sqrt(lx * lx + ly * ly + z * z)
                                val elevSin = (camY - pwy) / dist
                                if (elevSin >= 0.42f && m < buf.size - 4) {
                                    buf[m] = u.toFloat(); buf[m + 1] = v.toFloat()
                                    buf[m + 2] = h; buf[m + 3] = (cf / 255f) * elevSin
                                    m += 4
                                }
                            }
                        }
                    }
                    px += 2
                }
                py += 2
            }
            rim.sort()
            val off = if (rim.size > 60) rim[rim.size / 2] else 0f
            frameSeq++
            val centerX = pts.map { it[0] }.average(); val centerZ = pts.map { it[2] }.average()
            val azimuth = kotlin.math.atan2((camMatrix[14] - centerZ), (camMatrix[12] - centerX))
            val sector = (((azimuth + Math.PI) / (Math.PI / 4)).toInt()).coerceIn(0, 7)
            var i = 0
            while (i < m) {
                val gx = ((buf[i] - f.uMin) / du).toInt().coerceIn(0, gridX - 1)
                val gy = ((buf[i + 1] - f.vMin) / dv).toInt().coerceIn(0, gridY - 1)
                val cell = gy * gridX + gx
                val h = max(0f, buf[i + 2] - off)
                val w = buf[i + 3]
                if (accCount[cell] >= 20 && cellFrames[cell] >= 4) {
                    val mean = accSumH[cell] / accSumW[cell]
                    if (abs(h - mean) > 0.045f) { i += 4; continue }
                }
                accSumH[cell] += h * w; accSumW[cell] += w; accCount[cell]++
                if (cellLastFrame[cell] != frameSeq) { cellLastFrame[cell] = frameSeq; cellFrames[cell]++ }
                cellSectors[cell] = cellSectors[cell] or (1 shl sector)
                depthCells[cell] = accSumH[cell] / accSumW[cell]
                depthLocked[cell] = accCount[cell] >= 40 && cellFrames[cell] >= 4 &&
                    Integer.bitCount(cellSectors[cell]) >= 2
                i += 4
            }
            val now = System.nanoTime()
            if (now - lastStatusNs >= 250_000_000L) {
                var valid = 0
                for (hh in depthCells) if (hh >= 0f) valid++
                if (valid > 40) {
                    lastStatusNs = now
                    runOnUiThread { updateStatus() }
                }
            }
        } catch (e: Exception) {
        } finally {
            try { conf.close() } catch (e: Exception) {}
            try { raw.close() } catch (e: Exception) {}
        }
    }
    private fun sortFloats(a: FloatArray, n: Int) {
        for (i in 1 until n) {
            val v = a[i]; var j = i - 1
            while (j >= 0 && a[j] > v) { a[j + 1] = a[j]; j-- }
            a[j + 1] = v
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
        if (halfBench && pts.size >= 2) return (pts[0][1] + pts[1][1]) / 2f
        val ys = pts.take(min(4, pts.size)).map { it[1] }.sorted()
        return ys[ys.size / 2]
    }
    private fun polygonFrame(pts: List<FloatArray>): PolyFrame? {
        if (pts.size < 3) return null
        val poly = orderedPolygon(pts)
        // Plano HORIZONTAL assentado na cuba: borda (rimY robusto) - 0,04 m
        // (fundo da cuba rasa). Toque em cima do monte nao levanta a base,
        // entao o relevo assenta EM CIMA do produto, sem flutuar.
        val o = floatArrayOf(poly[0][0], rimY(pts) - 0.035f, poly[0][2])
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
        centerAnchor?.let { camDistance = dist(camPos, it.pose.translation) }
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
            // Ponto FIXO no espaco: anchor sempre criada pelo hit, presa a
            // superficie rastreada. Anchor solta (session.createAnchor) deriva.
            val total = synchronized(anchors) {
                anchors.add(hit.createAnchor()); anchors.size
            }
            if (total == 3) resetDepth() // triangulo fechado: relevo ao vivo comeca ja
            if (total == 4) { // base fechada: scanner nasce em gradiente + anchor central
                baseClosedAtNs = System.nanoTime(); meshDirty = true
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
            invalidateMesh()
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
        // Leitura/volume ja calculados na thread de fundo (bg*): aqui so
        // formata o texto, sem filledHeights/insideCells na UI.
        val insideTotal = max(1, bgInsideTotal)
        val locked = bgLocked
        val pct = bgPct
        if (pts.size == 3) {
            val r = bgVolume
            status.text = "Triângulo ao vivo (estimado) · Leitura: $pct% dentro da banca" +
                (if (r != null) "\naltura média parcial ${"%.2f".format(Locale.US, r.second)} m · pico ${"%.2f".format(Locale.US, r.third)} m" else "") +
                "\nMova devagar e toque no 4º canto p/ fechar a banca."
            return
        }
        val baseTxt = "Base ${"%.2f".format(Locale.US, f.lenX)} x ${"%.2f".format(Locale.US, f.lenZ)} m"
        val r = bgVolume ?: if (pts.size >= 7) computeVolume(pts) else null
        if (r == null) {
            status.text = "$baseTxt · Leitura: $pct%${if (pct >= 80) " OK" else " (estimado)"} ($locked/$insideTotal células da banca)\nGire devagar em volta da banca ou toque 3 pontos altos da pilha (${pts.size - 4}/3)."
            return
        }
        val rr = frozenResult ?: r
        if (frozenResult == null) lastResult = r
        if (pct >= 99 && !vibratedFull) {
            vibratedFull = true
            try { (getSystemService(VIBRATOR_SERVICE) as? android.os.Vibrator)
                ?.vibrate(android.os.VibrationEffect.createOneShot(120, android.os.VibrationEffect.DEFAULT_AMPLITUDE)) } catch (e: Exception) {}
        }
        val kgNow = rr.first * density
        val boxesTxt = if (kgPerBox > 0) " · ≈ ${"%.1f".format(Locale.US, kgNow / kgPerBox)} caixas" else ""
        val distTxt = when {
            camDistance in 0.01..0.55 -> "\nChega um pouco mais longe da banca"
            camDistance > 1.35 -> "\nChega mais perto da banca"
            else -> ""
        }
        val prodTxt = if (product.isNotEmpty()) "$product · ${"%.0f".format(density)} kg/m³ ${if (calibratedDensity > 0) "(calibrado)" else "(tabela)"}\n" else ""
        val nowMs = System.currentTimeMillis()
        synchronized(volumeHistory) {
            volumeHistory.addLast(nowMs to rr.first)
            while (volumeHistory.isNotEmpty() && nowMs - volumeHistory.first().first > 2000) volumeHistory.removeFirst()
            if (pct >= 88 && !stableVibrated && volumeHistory.size >= 4) {
                val oldV = volumeHistory.first()
                if (nowMs - oldV.first >= 1500 && oldV.second > 0 &&
                    kotlin.math.abs(rr.first - oldV.second) / oldV.second < 0.015) {
                    stableVibrated = true
                    try { (getSystemService(VIBRATOR_SERVICE) as? android.os.Vibrator)
                        ?.vibrate(android.os.VibrationEffect.createOneShot(180, android.os.VibrationEffect.DEFAULT_AMPLITUDE)) } catch (e: Exception) {}
                    Toast.makeText(this, "Leitura estável — pode enviar", Toast.LENGTH_SHORT).show()
                }
            }
        }
        status.text = prodTxt + "${if (frozenResult != null) "❄ " else ""}Volume ${"%.3f".format(Locale.US, rr.first)} m³ · ${"%.0f".format(Locale.US, kgNow)} kg$boxesTxt · Leitura: $pct%${if (pct >= 80) " OK" else " (estimado)"}\n" +
            "altura média ${"%.2f".format(Locale.US, rr.second)} m · pico ${"%.2f".format(Locale.US, rr.third)} m · $baseTxt" +
            (if (bgGuide.isNotEmpty()) "\n$bgGuide" else "") + distTxt
    }

    // Reserva sem depth: pontos altos tocados, grade recortada pelo poligono.
    private fun computeVolume(pts: List<FloatArray>): Triple<Double, Double, Double>? {
        val f = polygonFrame(pts) ?: return null
        insideCells(f, uiMask)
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
        ring.forEach { samples.add(Triple(it.first, it.second, 0.035)) } // borda = fundo + 0,035
        for (i in ring.indices) {
            val a = ring[i]; val b = ring[(i + 1) % ring.size]
            samples.add(Triple((a.first + b.first) / 2, (a.second + b.second) / 2, 0.035))
        }
        var sum = 0.0; var maxH = 0.0; var cells = 0
        for (j in 0 until gridY) for (i in 0 until gridX) {
            if (!uiMask[j * gridX + i]) continue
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
    private fun directFloatBuffer(capacity: Int): FloatBuffer =
        ByteBuffer.allocateDirect(capacity * 4).order(ByteOrder.nativeOrder()).asFloatBuffer()
    private fun directShortBuffer(capacity: Int): ShortBuffer =
        ByteBuffer.allocateDirect(capacity * 2).order(ByteOrder.nativeOrder()).asShortBuffer()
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
