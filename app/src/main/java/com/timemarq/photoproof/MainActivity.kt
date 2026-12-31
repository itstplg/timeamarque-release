package com.timemarq.photoproof

import android.Manifest
import android.annotation.SuppressLint
import android.content.ContentValues
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Matrix
import android.location.Geocoder
import android.location.Location
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.CountDownTimer
import android.os.Handler
import android.os.Looper
import android.provider.MediaStore
import android.view.ScaleGestureDetector
import android.view.HapticFeedbackConstants
import android.view.OrientationEventListener
import android.view.Surface
import android.view.View
import android.widget.EditText
import android.widget.ImageView
import android.graphics.Typeface
import android.view.ViewGroup
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.TextView
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AlertDialog
import androidx.appcompat.app.AppCompatActivity
import androidx.camera.core.AspectRatio
import androidx.camera.core.Camera
import androidx.camera.core.CameraSelector
import androidx.camera.core.FocusMeteringAction
import androidx.camera.core.ImageCapture
import androidx.camera.core.ImageCaptureException
import androidx.camera.core.CameraEffect
import androidx.camera.core.Preview
import androidx.camera.core.UseCaseGroup
import androidx.camera.effects.OverlayEffect
import androidx.camera.lifecycle.ProcessCameraProvider
import androidx.camera.video.FallbackStrategy
import androidx.camera.video.MediaStoreOutputOptions
import androidx.camera.video.Quality
import androidx.camera.video.QualitySelector
import androidx.camera.video.Recorder
import androidx.camera.video.Recording
import androidx.camera.video.VideoCapture
import androidx.camera.video.VideoRecordEvent
import androidx.core.content.ContextCompat
import androidx.exifinterface.media.ExifInterface
import androidx.lifecycle.lifecycleScope
import com.google.android.gms.location.FusedLocationProviderClient
import com.google.android.gms.location.LocationCallback
import com.google.android.gms.location.LocationRequest
import com.google.android.gms.location.LocationResult
import com.google.android.gms.location.LocationServices
import com.google.android.gms.location.Priority
import com.timemarq.photoproof.data.PhotoDatabase
import com.timemarq.photoproof.data.PhotoRecord
import com.timemarq.photoproof.data.PrefsManager
import com.timemarq.photoproof.data.WatermarkData
import com.timemarq.photoproof.data.WatermarkTemplate
import com.timemarq.photoproof.databinding.ActivityMainBinding
import com.timemarq.photoproof.util.CloudVerifyClient
import com.timemarq.photoproof.util.FilenameBuilder
import com.timemarq.photoproof.util.LocationHelper
import com.timemarq.photoproof.util.NetworkHelper
import com.timemarq.photoproof.util.OsmTileFetcher
import com.timemarq.photoproof.util.UpdateChecker
import com.timemarq.photoproof.util.ProofUtils
import com.timemarq.photoproof.util.SntpTimeProvider
import com.timemarq.photoproof.watermark.WatermarkRenderer
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import java.io.File
import java.io.FileOutputStream
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.concurrent.Executors

class MainActivity : AppCompatActivity() {

    private lateinit var binding: ActivityMainBinding
    private lateinit var prefs: PrefsManager
    private lateinit var db: PhotoDatabase
    private lateinit var fusedLocation: FusedLocationProviderClient

    private val cameraExecutor = Executors.newSingleThreadExecutor()
    private val uiHandler = Handler(Looper.getMainLooper())

    private var cameraProvider: ProcessCameraProvider? = null
    private var camera: Camera? = null
    private var imageCapture: ImageCapture? = null
    private var videoCapture: VideoCapture<Recorder>? = null
    private var activeRecording: Recording? = null

    private var lensFacing = CameraSelector.LENS_FACING_BACK
    private var flashMode = ImageCapture.FLASH_MODE_OFF
    private var isVideoMode = false
    private var recordSeconds = 0

    private var currentLocation: Location? = null
    private var currentAddress: String = "Mencari alamat GPS..."
    private var currentCity: String = ""
    private var lastGeocodedLat: Double = 0.0
    private var lastGeocodedLng: Double = 0.0
    private var lastMapLat: Double = 0.0
    private var lastMapLng: Double = 0.0
    private var currentMapBitmap: Bitmap? = null
    private var currentLocIntervalMs: Long = 4000L
    private var isCapturing: Boolean = false
    private var videoStartTimestampMs: Long = 0L
    @Volatile
    private var videoOverlayBitmap: Bitmap? = null
    private var videoOverlayEffect: OverlayEffect? = null
    private var focusRingView: View? = null
    private var shutterFlashView: View? = null
    private var lastObservedMinZoom: Float = 1.0f
    private var watermarkEditBox: View? = null
    private var editBoxAnimator: android.animation.ObjectAnimator? = null
    private var sensorManager: android.hardware.SensorManager? = null
    private var compassSensorListener: android.hardware.SensorEventListener? = null
    private var compassAccelValues: FloatArray? = null
    private var compassMagValues: FloatArray? = null
    private var currentCompassDegrees: Float? = null
    private var smoothedCompassDeg: Float? = null
    private var lastCompassUiUpdateMs: Long = 0L
    private var observedZoomState: androidx.lifecycle.LiveData<androidx.camera.core.ZoomState>? = null
    private var ultrawideCameraId: String? = null
    private var useUltrawideCamera: Boolean = false

    private data class CaptureSnapshot(
        val data: WatermarkData,
        val saveOriginalCopy: Boolean,
        val jpegQuality: Int,
        val maxPhotoDim: Int,
        val showLogo: Boolean,
        val showMap: Boolean,
        val mirrorFront: Boolean,
        val templateId: String
    )
    private var manualAttendanceMode: String? = null
    private var todayCheckInMillis: Long = 0L
    private var lastNonAttendanceTemplateId: String = WatermarkTemplate.CHECK_IN.id
    private var pendingDeleteSharedCode: String = ""
    private var pendingDeleteSharedUri: Uri? = null
    private var pendingDeleteSharedFile: File? = null
    private var shareLaunchedAtMs: Long = 0L
    private var isLaunchingInternalOrShare: Boolean = false
    private var activeTab: String = "photo"
    private var countdownTimer: CountDownTimer? = null
    private var orientationListener: OrientationEventListener? = null
    private var networkCallback: android.net.ConnectivityManager.NetworkCallback? = null
    private var gpsProviderReceiver: android.content.BroadcastReceiver? = null
    @Volatile private var currentDeviceRotation: Int = Surface.ROTATION_0

    private val clockRunnable = object : Runnable {
        override fun run() {
            if (activeRecording == null) {
                refreshOverlay()
            }
            val now = SntpTimeProvider.getCurrentTimeMillis()
            val delayMs = (60_000L - (now % 60_000L) + 150L).coerceIn(1_000L, 60_500L)
            uiHandler.postDelayed(this, delayMs)
        }
    }

    private val recordTimerRunnable = object : Runnable {
        override fun run() {
            if (activeRecording != null) {
                recordSeconds++
                val m = recordSeconds / 60
                val s = recordSeconds % 60
                binding.tvRecordTimer.text = String.format(Locale.US, "%02d:%02d", m, s)
                uiHandler.postDelayed(this, 1000L)
            }
        }
    }

    private val locationCallback = object : LocationCallback() {
        override fun onLocationResult(result: LocationResult) {
            val loc = result.lastLocation ?: return
            if (!LocationHelper.isFreshAndAccurate(loc)) return
            val prev = currentLocation
            currentLocation = loc
            if (prev != null && prev.distanceTo(loc) > 35f && lastGeocodedLat != 0.0) {
                currentAddress = "GPS: ${ProofUtils.formatCoords(loc.latitude, loc.longitude)} (memperbarui alamat...)"
            }
            maybeGeocodeAndFetchMap(loc)
            updateGpsStatusIcon()
            refreshOverlay()
            // Adaptive polling: slow down to 12s once accurate fix (<= 25m) is locked
            if (loc.hasAccuracy() && loc.accuracy <= 25f && currentLocIntervalMs < 15_000L) {
                currentLocIntervalMs = 15_000L
                scheduleLocationInterval(15_000L)
            }
        }
    }

    private val permissionLauncher = registerForActivityResult(
        ActivityResultContracts.RequestMultiplePermissions()
    ) { grants ->
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) {
            startCamera()
        } else {
            Toast.makeText(this, getString(R.string.permission_needed), Toast.LENGTH_LONG).show()
        }
        if (hasLocationPermission()) {
            startLocationUpdates()
        }
    }

    private var onLogoUpdatedCallback: (() -> Unit)? = null

    private val logoPickerLauncher = registerForActivityResult(
        ActivityResultContracts.GetContent()
    ) { uri: Uri? ->
        if (uri == null) return@registerForActivityResult
        lifecycleScope.launch(Dispatchers.IO) {
            try {
                val bounds = BitmapFactory.Options().apply { inJustDecodeBounds = true }
                contentResolver.openInputStream(uri)?.use { stream ->
                    BitmapFactory.decodeStream(stream, null, bounds)
                }
                val opts = BitmapFactory.Options().apply {
                    inSampleSize = ProofUtils.calculateInSampleSize(bounds.outWidth, bounds.outHeight, 256)
                }
                val bmp = contentResolver.openInputStream(uri)?.use { stream ->
                    BitmapFactory.decodeStream(stream, null, opts)
                }
                val ok = bmp != null && ProofUtils.saveResizedLogo(bmp, prefs.logoFile, 256)
                bmp?.recycle()
                withContext(Dispatchers.Main) {
                    if (ok) {
                        prefs.showLogo = true
                        binding.watermarkOverlay.logoBitmap = ProofUtils.loadLogoBitmap(prefs.logoFile)
                        refreshOverlay()
                        onLogoUpdatedCallback?.invoke()
                        Toast.makeText(this@MainActivity, "Logo berhasil dipasang!", Toast.LENGTH_SHORT).show()
                    } else {
                        Toast.makeText(this@MainActivity, "Gagal membaca gambar logo", Toast.LENGTH_SHORT).show()
                    }
                }
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    Toast.makeText(this@MainActivity, "Gagal memuat logo: ${e.message}", Toast.LENGTH_SHORT).show()
                }
            }
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        binding = ActivityMainBinding.inflate(layoutInflater)
        setContentView(binding.root)
        shutterFlashView = View(this).apply {
            setBackgroundColor(Color.WHITE)
            alpha = 0f
            isClickable = false
            isFocusable = false
        }
        focusRingView = View(this).apply {
            background = roundedBg("#00000000", 30, "#FACC15", 2)
            visibility = View.GONE
            isClickable = false
            isFocusable = false
        }
        addContentView(
            shutterFlashView,
            android.view.ViewGroup.LayoutParams(
                android.view.ViewGroup.LayoutParams.MATCH_PARENT,
                android.view.ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        addContentView(
            focusRingView,
            android.view.ViewGroup.LayoutParams(dp(58), dp(58))
        )
        // Subtle blinking dashed box around watermark area (Timemark-style tap-to-edit zone).
        // Outside this box, tapping anywhere on the screen triggers camera autofocus.
        val dashedBox = View(this).apply {
            background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.TRANSPARENT)
                cornerRadius = dp(10).toFloat()
                setStroke(dp(2), Color.parseColor("#E6FFFFFF"), dp(7).toFloat(), dp(5).toFloat())
            }
            alpha = 0.85f
            setOnClickListener { showEditTemplateSheet() }
        }
        val boxW = (resources.displayMetrics.widthPixels * 0.72f).toInt()
        val boxLp = android.widget.FrameLayout.LayoutParams(
            boxW,
            dp(136),
            android.view.Gravity.BOTTOM or android.view.Gravity.START
        ).apply {
            marginStart = dp(10)
            bottomMargin = dp(192)
        }
        binding.previewView.post {
            val parent = binding.watermarkOverlay.parent as? android.view.ViewGroup
            if (parent is androidx.constraintlayout.widget.ConstraintLayout) {
                val cLp = androidx.constraintlayout.widget.ConstraintLayout.LayoutParams(boxW, dp(192)).apply {
                    startToStart = binding.watermarkOverlay.id
                    bottomToBottom = binding.watermarkOverlay.id
                    marginStart = dp(4)
                    bottomMargin = dp(4)
                }
                parent.addView(dashedBox, cLp)
            } else {
                addContentView(dashedBox, boxLp)
            }
            watermarkEditBox = dashedBox
            startEditBoxBlink()
        }

        prefs = PrefsManager(this)
        db = PhotoDatabase(this)
        fusedLocation = LocationServices.getFusedLocationProviderClient(this)
        SntpTimeProvider.restoreCache(this, prefs)
        UpdateChecker.cleanupOldApks(this)
        com.timemarq.photoproof.watermark.WatermarkRenderer.preloadClockFont(this)

        binding.watermarkOverlay.prefsManager = prefs
        setupUi()
        orientationListener = object : OrientationEventListener(this) {
            override fun onOrientationChanged(orientation: Int) {
                if (orientation == ORIENTATION_UNKNOWN) return
                val rot = when (orientation) {
                    in 45..134 -> Surface.ROTATION_270
                    in 135..224 -> Surface.ROTATION_180
                    in 225..314 -> Surface.ROTATION_90
                    else -> Surface.ROTATION_0
                }
                currentDeviceRotation = rot
                imageCapture?.targetRotation = rot
                if (activeRecording == null) videoCapture?.targetRotation = rot
                val previewDeg = when (rot) {
                    Surface.ROTATION_90 -> 90
                    Surface.ROTATION_180 -> 180
                    Surface.ROTATION_270 -> 270
                    else -> 0
                }
                binding.watermarkOverlay.previewRotationDegrees = previewDeg
                updateEditBoxForRotation(previewDeg)
                videoCapture?.targetRotation = rot
            }
        }
        syncNtpTime(showToast = false)
        requestMissingPermissions()
        updateLastThumbnail()
        if (prefs.autoUpdateCheck && UpdateChecker.resolveRepo(prefs).isNotBlank()) {
            lifecycleScope.launch {
                UpdateChecker.checkAndPrompt(this@MainActivity, prefs, manual = false)
            }
        }
    }

    override fun onResume() {
        super.onResume()
        isLaunchingInternalOrShare = false
        TimeMarqApp.suppressAutoKill = false
        com.timemarq.photoproof.util.DataUsageTracker.sync(this)
        UpdateChecker.cleanupIfReturnedFromInstaller(this)
        if (pendingDeleteSharedCode.isNotBlank() && shareLaunchedAtMs > 0L &&
            System.currentTimeMillis() - shareLaunchedAtMs >= 1500L) {
            val delCode = pendingDeleteSharedCode
            val delUri = pendingDeleteSharedUri
            val delFile = pendingDeleteSharedFile
            pendingDeleteSharedCode = ""
            pendingDeleteSharedUri = null
            pendingDeleteSharedFile = null
            shareLaunchedAtMs = 0L
            lifecycleScope.launch(Dispatchers.IO) {
                try {
                    db.getAllRecords().firstOrNull { it.photoCode == delCode }?.let { db.deleteById(it.id) }
                } catch (_: Exception) {}
                try { if (delUri != null) contentResolver.delete(delUri, null, null) } catch (_: Exception) {}
                try { if (delFile != null && delFile.exists()) delFile.delete() } catch (_: Exception) {}
                withContext(Dispatchers.Main) {
                    updateLastThumbnail()
                    updateAttendanceButtonState()
                    Toast.makeText(this@MainActivity, "Foto dihapus otomatis setelah dibagikan", Toast.LENGTH_SHORT).show()
                }
            }
        }
        if (activeTab != "attendance" && prefs.templateId == WatermarkTemplate.ABSENSI.id) {
            prefs.templateId = if (lastNonAttendanceTemplateId == WatermarkTemplate.ABSENSI.id) WatermarkTemplate.CHECK_IN.id else lastNonAttendanceTemplateId
            prefs.statusTag = ""
        }
        binding.watermarkOverlay.mapBitmap = if (prefs.showMap) currentMapBitmap else null
        binding.watermarkOverlay.logoBitmap = ProofUtils.loadLogoBitmap(prefs.logoFile)
        applyGridVisibility()
        updateTopButtons()
        uiHandler.post(clockRunnable)
        orientationListener?.enable()
        startEditBoxBlink()
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED && activeRecording == null) {
            startCamera()
        }
        if (hasLocationPermission()) {
            startLocationUpdates()
        }
        updateLastThumbnail()
        registerStatusMonitors()
        if (prefs.showDirectionCompass) startCompassUpdates()
        if (NetworkHelper.isOnline(this)) flushPendingCloudSync()
    }

    override fun onPause() {
        super.onPause()
        // Immediately stop recording, release camera + mic + GPS + timers with ZERO delay
        releaseCameraAndMicNow()
        orientationListener?.disable()
        stopEditBoxBlink()
        uiHandler.removeCallbacks(clockRunnable)
        uiHandler.removeCallbacks(recordTimerRunnable)
        uiHandler.removeCallbacks(gpsTimeoutStopRunnable)
        try { fusedLocation.removeLocationUpdates(locationCallback) } catch (_: Exception) {}
        countdownTimer?.cancel()
        countdownTimer = null
        binding.tvCountdown.visibility = View.GONE
        uiHandler.removeCallbacks(clockRunnable)
        uiHandler.removeCallbacks(recordTimerRunnable)
        fusedLocation.removeLocationUpdates(locationCallback)
        unregisterStatusMonitors()
        stopCompassUpdates()
    }

    override fun onStop() {
        super.onStop()
        if (!isLaunchingInternalOrShare && !isCapturing && activeRecording == null && !isChangingConfigurations) {
            killAppNow()
            return
        }
        releaseCameraAndMicNow()
        try { fusedLocation.removeLocationUpdates(locationCallback) } catch (_: Exception) {}
    }

    private fun releaseCameraAndMicNow() {
        try { camera?.cameraControl?.enableTorch(false) } catch (_: Exception) {}
        try {
            activeRecording?.stop()
        } catch (_: Exception) {}
        activeRecording = null
        try {
            cameraProvider?.unbindAll()
        } catch (_: Exception) {}
        camera = null
        imageCapture = null
        videoCapture = null
        try {
            videoOverlayEffect?.close()
        } catch (_: Exception) {}
        videoOverlayEffect = null
        videoOverlayBitmap = null
    }


    private var lastEditBoxDeg: Int = -1

    private fun updateEditBoxForRotation(deg: Int) {
        val box = watermarkEditBox ?: return
        if (lastEditBoxDeg == deg) return
        lastEditBoxDeg = deg
        val lp = box.layoutParams as? androidx.constraintlayout.widget.ConstraintLayout.LayoutParams ?: return
        val parentId = binding.watermarkOverlay.id
        val screenW = resources.displayMetrics.widthPixels
        val boxShort = dp(180)
        val boxLong = (screenW - dp(84)).coerceAtLeast(dp(220))
        lp.startToStart = androidx.constraintlayout.widget.ConstraintLayout.LayoutParams.UNSET
        lp.endToEnd = androidx.constraintlayout.widget.ConstraintLayout.LayoutParams.UNSET
        lp.topToTop = androidx.constraintlayout.widget.ConstraintLayout.LayoutParams.UNSET
        lp.bottomToBottom = androidx.constraintlayout.widget.ConstraintLayout.LayoutParams.UNSET
        lp.marginStart = 0
        lp.marginEnd = 0
        lp.topMargin = 0
        lp.bottomMargin = 0
        when (deg) {
            90 -> {
                // Text sits along LEFT edge starting from top-left
                lp.width = boxShort
                lp.height = boxLong
                lp.startToStart = parentId
                lp.topToTop = parentId
                lp.marginStart = dp(4)
                lp.topMargin = dp(4)
            }
            180 -> {
                // Upside-down: text sits at TOP-RIGHT
                lp.width = boxLong
                lp.height = boxShort
                lp.endToEnd = parentId
                lp.topToTop = parentId
                lp.marginEnd = dp(4)
                lp.topMargin = dp(4)
            }
            270 -> {
                // Text sits along RIGHT edge starting from bottom-right (matches 223664.jpg)
                lp.width = boxShort
                lp.height = boxLong
                lp.endToEnd = parentId
                lp.bottomToBottom = parentId
                lp.marginEnd = dp(4)
                lp.bottomMargin = dp(4)
            }
            else -> {
                // Normal portrait: bottom-left
                lp.width = boxLong
                lp.height = dp(192)
                lp.startToStart = parentId
                lp.bottomToBottom = parentId
                lp.marginStart = dp(4)
                lp.bottomMargin = dp(4)
            }
        }
        box.layoutParams = lp
    }

    private fun startEditBoxBlink() {
        val box = watermarkEditBox ?: return
        editBoxAnimator?.cancel()
        editBoxAnimator = android.animation.ObjectAnimator.ofFloat(box, View.ALPHA, 0.25f, 0.90f).apply {
            duration = 950L
            repeatMode = android.animation.ValueAnimator.REVERSE
            repeatCount = android.animation.ValueAnimator.INFINITE
            start()
        }
    }

    private fun stopEditBoxBlink() {
        editBoxAnimator?.cancel()
        editBoxAnimator = null
    }

    private fun triggerShutterFlash() {
        val v = shutterFlashView ?: return
        v.animate().cancel()
        v.alpha = 0.65f
        v.animate().alpha(0f).setDuration(140L).start()
    }

    private fun showFocusRing(rawX: Float, rawY: Float) {
        val ring = focusRingView ?: return
        ring.animate().cancel()
        ring.x = rawX - dp(29)
        ring.y = rawY - dp(29)
        ring.scaleX = 1.25f
        ring.scaleY = 1.25f
        ring.alpha = 1f
        ring.visibility = View.VISIBLE
        ring.animate()
            .scaleX(1.0f).scaleY(1.0f)
            .setDuration(150L)
            .withEndAction {
                ring.animate().alpha(0f).setStartDelay(550L).setDuration(220L)
                    .withEndAction { ring.visibility = View.GONE }
                    .start()
            }.start()
    }

    private fun animateButtonPress(view: View) {
        view.performHapticFeedback(HapticFeedbackConstants.KEYBOARD_TAP)
        view.animate().scaleX(0.88f).scaleY(0.88f).setDuration(75L).withEndAction {
            view.animate().scaleX(1.0f).scaleY(1.0f).setDuration(110L).start()
        }.start()
    }

    override fun onTrimMemory(level: Int) {
        super.onTrimMemory(level)
        if (level >= android.content.ComponentCallbacks2.TRIM_MEMORY_RUNNING_LOW) {
            com.timemarq.photoproof.util.DataUsageTracker.sync(this)
        UpdateChecker.cleanupOldApks(this)
        OsmTileFetcher.clearCache()
            ProofUtils.clearLogoCache()
            currentMapBitmap = null
            binding.watermarkOverlay.mapBitmap = null
            if (level >= android.content.ComponentCallbacks2.TRIM_MEMORY_COMPLETE) {
                binding.watermarkOverlay.logoBitmap = null
            }
        }
    }

    override fun startActivity(intent: Intent?) {
        isLaunchingInternalOrShare = true
        TimeMarqApp.suppressAutoKill = true
        super.startActivity(intent)
    }

    override fun startActivity(intent: Intent?, options: Bundle?) {
        isLaunchingInternalOrShare = true
        TimeMarqApp.suppressAutoKill = true
        super.startActivity(intent, options)
    }

    private fun killAppNow() {
        releaseCameraAndMicNow()
        try { fusedLocation.removeLocationUpdates(locationCallback) } catch (_: Exception) {}
        orientationListener?.disable()
        stopEditBoxBlink()
        uiHandler.removeCallbacksAndMessages(null)
        OsmTileFetcher.clearCache()
        ProofUtils.clearLogoCache()
        currentMapBitmap = null
        binding.watermarkOverlay.logoBitmap = null
        binding.watermarkOverlay.mapBitmap = null
        TimeMarqApp.suppressAutoKill = false
        try {
            val am = getSystemService(android.app.ActivityManager::class.java)
            am?.appTasks?.forEach { task ->
                try { task.finishAndRemoveTask() } catch (_: Exception) {}
            }
        } catch (_: Exception) {}
        try { finishAndRemoveTask() } catch (_: Exception) { finishAffinity() }
        android.os.Process.killProcess(android.os.Process.myPid())
        kotlin.system.exitProcess(0)
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (activeRecording != null) {
            releaseCameraAndMicNow()
            return
        }
        if (isCapturing) {
            Toast.makeText(this, "Tunggu sebentar, foto sedang diproses...", Toast.LENGTH_SHORT).show()
            return
        }
        killAppNow()
    }

    override fun onDestroy() {
        stopEditBoxBlink()
        releaseCameraAndMicNow()
        countdownTimer?.cancel()
        orientationListener?.disable()
        observedZoomState?.removeObservers(this)
        observedZoomState = null
        uiHandler.removeCallbacksAndMessages(null)
        OsmTileFetcher.clearCache()
        ProofUtils.clearLogoCache()
        currentMapBitmap = null
        binding.watermarkOverlay.logoBitmap = null
        binding.watermarkOverlay.mapBitmap = null
        try {
            cameraExecutor.shutdownNow()
        } catch (_: Exception) {}
        super.onDestroy()
    }

    private fun applyZoom(target: Float, activeView: View) {
        binding.btnZoom2x.background = null
        binding.btnZoom1x.background = null
        binding.btnZoom06x.visibility = View.GONE
        activeView.setBackgroundResource(R.drawable.bg_circle_outline_white)

        val cam = camera ?: return
        val zs = cam.cameraInfo.zoomState.value
        val minZ = zs?.minZoomRatio ?: 1.0f
        val maxZ = zs?.maxZoomRatio ?: 4.0f
        cam.cameraControl.setZoomRatio(target.coerceIn(minZ, maxZ))
    }

    private fun updateZoomAvailability() {
        observedZoomState?.removeObservers(this)
        binding.btnZoom06x.visibility = View.GONE
        val info = camera?.cameraInfo ?: run {
            observedZoomState = null
            return
        }
        val state = info.zoomState
        observedZoomState = state
        state.observe(this) { zs ->
            lastObservedMinZoom = zs?.minZoomRatio ?: 1.0f
            binding.btnZoom06x.visibility = View.GONE
        }
    }

    private fun highlightMode(active: String) {
        val dark = Color.parseColor("#111827")
        val gray = Color.parseColor("#64748B")
        val red = Color.parseColor("#DC2626")
        fun styleCapsule(tab: View, icon: android.widget.ImageView, tv: TextView, isActive: Boolean, isVideo: Boolean = false) {
            if (isActive) {
                val bgHex = if (isVideo) "#FEE2E2" else "#FDE68A"
                val fg = if (isVideo) red else dark
                tab.background = roundedBg(bgHex, 20)
                tv.setTextColor(fg)
                icon.setColorFilter(fg)
            } else {
                tab.background = null
                tv.setTextColor(gray)
                icon.setColorFilter(gray)
            }
        }
        styleCapsule(binding.tabReport, binding.iconReport, binding.modeReport, active == "report")
        styleCapsule(binding.tabVideo, binding.iconVideo, binding.modeVideo, active == "video", isVideo = true)
        styleCapsule(binding.tabPhoto, binding.iconPhoto, binding.modePhoto, active == "photo")
        styleCapsule(binding.tabAttendance, binding.iconAttendance, binding.modeAttendance, active == "attendance")
        styleCapsule(binding.tabChecklist, binding.iconChecklist, binding.modeChecklist, active == "checklist")
        applyFlashAndTorch(recordingActive = activeRecording != null)
    }

    private fun setupUi() {
        binding.btnFlash.setOnClickListener {
            flashMode = when (flashMode) {
                ImageCapture.FLASH_MODE_OFF -> ImageCapture.FLASH_MODE_AUTO
                ImageCapture.FLASH_MODE_AUTO -> ImageCapture.FLASH_MODE_ON
                else -> ImageCapture.FLASH_MODE_OFF
            }
            applyFlashAndTorch(recordingActive = activeRecording != null)
            updateTopButtons()
        }

        binding.btnRatio.setOnClickListener {
            if (activeRecording != null) {
                Toast.makeText(this, "Hentikan rekaman dulu sebelum ganti rasio", Toast.LENGTH_SHORT).show()
                return@setOnClickListener
            }
            prefs.aspectRatioMode = if (prefs.aspectRatioMode == 0) 1 else 0
            updateTopButtons()
            startCamera()
        }

        binding.btnTimer.setOnClickListener {
            prefs.timerSeconds = when (prefs.timerSeconds) {
                0 -> 3
                3 -> 5
                5 -> 10
                else -> 0
            }
            updateTopButtons()
        }

        binding.btnGrid.setOnClickListener {
            prefs.showGrid = !prefs.showGrid
            applyGridVisibility()
            updateTopButtons()
        }

        binding.btnVerify.setOnClickListener {
            startActivity(Intent(this, VerifyActivity::class.java))
        }

        binding.btnSettings.setOnClickListener {
            startActivity(Intent(this, SettingsActivity::class.java))
        }

        binding.btnGallery.setOnClickListener {
            lifecycleScope.launch(Dispatchers.IO) {
                val latest = db.getAllRecords().firstOrNull {
                    (it.filePath.isNotBlank() && File(it.filePath).exists()) || it.mediaUri.isNotBlank()
                }
                withContext(Dispatchers.Main) {
                    if (latest != null) {
                        startActivity(Intent(this@MainActivity, PhotoDetailActivity::class.java).apply {
                            putExtra("record_id", latest.id)
                        })
                    } else {
                        startActivity(Intent(this@MainActivity, GalleryActivity::class.java))
                    }
                }
            }
        }

        binding.btnTemplate.setOnClickListener {
            if (activeRecording != null) return@setOnClickListener
            showTemplatePicker()
        }
        binding.btnTemplate.setOnLongClickListener {
            if (activeRecording != null) return@setOnLongClickListener true
            showEditTemplateSheet()
            true
        }

        binding.btnSyncTime.setOnClickListener {
            syncNtpTime(showToast = true)
        }

        binding.btnFlipCamera.setOnClickListener {
            if (activeRecording != null) { Toast.makeText(this, "Hentikan rekaman dulu sebelum ganti kamera", Toast.LENGTH_SHORT).show(); return@setOnClickListener }
            lensFacing = if (lensFacing == CameraSelector.LENS_FACING_BACK) {
                CameraSelector.LENS_FACING_FRONT
            } else {
                CameraSelector.LENS_FACING_BACK
            }
            startCamera()
        }

        binding.chipQuickNote.setOnClickListener { showQuickNoteDialog() }
        binding.chipTag.setOnClickListener {
            val loc = currentLocation
            if (loc != null) {
                lastGeocodedLat = 0.0
                lastGeocodedLng = 0.0
                maybeGeocodeAndFetchMap(loc)
                val mockNote = if (ProofUtils.isMockLocation(loc)) "\n⚠ LOKASI VIRTUAL TERDETEKSI" else ""
                Toast.makeText(
                    this,
                    "GPS diperbarui (±${loc.accuracy.toInt()}m)$mockNote",
                    Toast.LENGTH_SHORT
                ).show()
            } else {
                startLocationUpdates()
                Toast.makeText(this, "Mencari sinyal GPS...", Toast.LENGTH_SHORT).show()
            }
        }

        binding.btnTimesheet.setOnClickListener {
            startActivity(Intent(this, TimesheetActivity::class.java))
        }
        binding.btnAttendanceCapture.setOnClickListener {
            animateButtonPress(binding.btnAttendanceCapture)
            triggerPhotoCapture()
        }
        binding.btnToggleAttendanceType.setOnClickListener {
            manualAttendanceMode = if (prefs.statusTag == "ABSEN PULANG") "ABSEN MASUK" else "ABSEN PULANG"
            updateAttendanceButtonState()
        }

        binding.modePhoto.setOnClickListener {
            if (activeRecording != null) return@setOnClickListener
            activeTab = "photo"
            manualAttendanceMode = null
            showAttendancePanel(false)
            setVideoMode(false)
            if (lensFacing != CameraSelector.LENS_FACING_BACK) {
                lensFacing = CameraSelector.LENS_FACING_BACK
                startCamera()
            }
            prefs.statusTag = ""
            prefs.templateId = if (lastNonAttendanceTemplateId == WatermarkTemplate.ABSENSI.id) WatermarkTemplate.CHECK_IN.id else lastNonAttendanceTemplateId
            binding.watermarkOverlay.mapBitmap = if (prefs.showMap) currentMapBitmap else null
            highlightMode("photo")
            refreshOverlay()
        }
        binding.modeVideo.setOnClickListener {
            if (activeRecording != null) return@setOnClickListener
            activeTab = "video"
            manualAttendanceMode = null
            prefs.statusTag = ""
            showAttendancePanel(false)
            prefs.templateId = if (lastNonAttendanceTemplateId == WatermarkTemplate.ABSENSI.id) WatermarkTemplate.CHECK_IN.id else lastNonAttendanceTemplateId
            binding.watermarkOverlay.mapBitmap = if (prefs.showMap) currentMapBitmap else null
            if (lensFacing != CameraSelector.LENS_FACING_BACK) {
                lensFacing = CameraSelector.LENS_FACING_BACK
            }
            highlightMode("video")
            refreshOverlay()
            setVideoMode(true)
        }
        binding.modeAttendance.setOnClickListener {
            if (activeRecording != null) return@setOnClickListener
            activeTab = "attendance"
            highlightMode("attendance")
            setVideoMode(false)
            if (lensFacing != CameraSelector.LENS_FACING_FRONT) {
                useUltrawideCamera = false
                lensFacing = CameraSelector.LENS_FACING_FRONT
                startCamera()
            }
            if (prefs.templateId != WatermarkTemplate.ABSENSI.id) {
                lastNonAttendanceTemplateId = prefs.templateId
            }
            prefs.templateId = WatermarkTemplate.ABSENSI.id
            binding.watermarkOverlay.mapBitmap = if (prefs.showMap) currentMapBitmap else null
            showAttendancePanel(true)
            updateAttendanceButtonState()
            val locNow = currentLocation
            if (prefs.showMap && locNow != null && currentMapBitmap == null) {
                lifecycleScope.launch(Dispatchers.IO) {
                    val tile = OsmTileFetcher.fetchMiniMap(locNow.latitude, locNow.longitude)
                    if (tile != null) {
                        currentMapBitmap = tile
                        withContext(Dispatchers.Main) {
                            binding.watermarkOverlay.mapBitmap = tile
                            refreshOverlay()
                        }
                    }
                }
            }
            refreshOverlay()
        }
        binding.tvNtpIcon.setOnClickListener { syncNtpTime(showToast = true) }
        binding.statusGroupPill.setOnClickListener {
            syncNtpTime(showToast = true)
            startLocationUpdates()
            updateGpsStatusIcon()
        }
        binding.tabReport.setOnClickListener { binding.modeReport.performClick() }
        binding.tabVideo.setOnClickListener { binding.modeVideo.performClick() }
        binding.tabPhoto.setOnClickListener { binding.modePhoto.performClick() }
        binding.tabAttendance.setOnClickListener { binding.modeAttendance.performClick() }
        binding.tabChecklist.setOnClickListener { binding.modeChecklist.performClick() }
        binding.modeReport.setOnClickListener {
            startActivity(Intent(this, GalleryActivity::class.java))
        }
        binding.modeChecklist.setOnClickListener {
            activeTab = "checklist"
            manualAttendanceMode = null
            showAttendancePanel(false)
            highlightMode("checklist")
            setVideoMode(false)
            // Keep default template (CHECK_IN / last non-attendance template) with top-left tag
            prefs.templateId = if (lastNonAttendanceTemplateId == WatermarkTemplate.ABSENSI.id) {
                WatermarkTemplate.CHECK_IN.id
            } else {
                lastNonAttendanceTemplateId
            }
            prefs.showStatusTag = true
            if (prefs.statusTag.isBlank()) prefs.statusTag = "PERIKSA"
            binding.watermarkOverlay.mapBitmap = if (prefs.showMap) currentMapBitmap else null
            val steps = arrayOf("SEBELUM", "PROSES", "SESUDAH")
            AlertDialog.Builder(this, R.style.TimeMarqDialogTheme)
                .setTitle("Pilih Tahap Daftar Periksa")
                .setItems(steps) { _, which ->
                    prefs.statusTag = steps[which]
                    prefs.showStatusTag = true
                    refreshOverlay()
                }
                .setNegativeButton("Tutup", null)
                .show()
            refreshOverlay()
        }
        binding.btnZoom2x.setOnClickListener { applyZoom(2.0f, binding.btnZoom2x) }
        binding.btnZoom1x.setOnClickListener { applyZoom(1.0f, binding.btnZoom1x) }
        binding.btnZoom06x.visibility = View.GONE
        binding.btnZoom06x.setOnLongClickListener {
            val cm = getSystemService(android.content.Context.CAMERA_SERVICE) as android.hardware.camera2.CameraManager
            val ids = try { cm.cameraIdList.joinToString(",") } catch (_: Exception) { "?" }
            Toast.makeText(this, "Info 0.6x: IDs=[$ids] uwId=$ultrawideCameraId minZ=$lastObservedMinZoom", Toast.LENGTH_LONG).show()
            true
        }

        highlightMode("photo")
        binding.btnShutter.setOnClickListener {
            animateButtonPress(binding.btnShutter)
            if (isVideoMode) {
                toggleVideoRecording()
            } else {
                triggerPhotoCapture()
            }
        }

        // Pinch-to-zoom & tap-to-focus on viewfinder
        val scaleDetector = ScaleGestureDetector(
            this,
            object : ScaleGestureDetector.SimpleOnScaleGestureListener() {
                override fun onScale(detector: ScaleGestureDetector): Boolean {
                    val cam = camera ?: return false
                    val currentZoom = cam.cameraInfo.zoomState.value?.zoomRatio ?: 1f
                    cam.cameraControl.setZoomRatio(currentZoom * detector.scaleFactor)
                    return true
                }
            }
        )
        binding.previewView.setOnTouchListener { v, event ->
            scaleDetector.onTouchEvent(event)
            if (event.action == android.view.MotionEvent.ACTION_UP && !scaleDetector.isInProgress) {
                val factory = binding.previewView.meteringPointFactory
                val point = factory.createPoint(event.x, event.y)
                camera?.cameraControl?.startFocusAndMetering(FocusMeteringAction.Builder(point).build())
                showFocusRing(event.rawX, event.rawY)
                v.performClick()
            }
            true
        }
    }

    private fun setVideoMode(video: Boolean) {
        if (activeRecording != null) {
            Toast.makeText(this, "Hentikan rekaman terlebih dahulu", Toast.LENGTH_SHORT).show()
            return
        }
        val changed = (isVideoMode != video)
        isVideoMode = video
        binding.modePhoto.setTextColor(Color.parseColor(if (!video) "#111827" else "#64748B"))
        binding.modeVideo.setTextColor(Color.parseColor(if (video) "#DC2626" else "#64748B"))
        binding.modeAttendance.setTextColor(Color.parseColor("#64748B"))
        binding.shutterInner.background.setTint(
            ContextCompat.getColor(this, if (video) R.color.tm_red else R.color.white)
        )
        if (changed) {
            startCamera()
        }
    }


    private fun updateCloudStatusIcon(isServerOk: Boolean) {
        try {
            val res = if (isServerOk && NetworkHelper.isOnline(this)) {
                R.drawable.ic_cloud_ok
            } else {
                R.drawable.ic_cloud_off
            }
            binding.ivServerStatus.setImageResource(res)
        } catch (_: Exception) {}
    }

    private fun isGpsProviderOn(): Boolean {
        return try {
            val lm = getSystemService(android.content.Context.LOCATION_SERVICE) as android.location.LocationManager
            lm.isProviderEnabled(android.location.LocationManager.GPS_PROVIDER) ||
                lm.isProviderEnabled(android.location.LocationManager.NETWORK_PROVIDER)
        } catch (_: Exception) { false }
    }

    private fun updateGpsStatusIcon() {
        try {
            val gpsOn = isGpsProviderOn()
            val loc = currentLocation
            val colorHex = when {
                !gpsOn -> "#DC2626" // Red when GPS off
                loc != null -> "#16A34A" // Green when connected with fix
                else -> "#D97706" // Amber when GPS on and searching
            }
            binding.ivGpsStatus.setColorFilter(Color.parseColor(colorHex))
        } catch (_: Exception) {}
    }

    @Volatile
    private var isFlushingPendingSync = false

    private fun flushPendingCloudSync() {
        if (isFlushingPendingSync || !CloudVerifyClient.isConfigured() || !NetworkHelper.isOnline(this)) return
        val items = prefs.getPendingSyncItems()
        if (items.isEmpty()) return
        isFlushingPendingSync = true
        lifecycleScope.launch(Dispatchers.IO) {
            try {
                val records = db.getAllRecords().associateBy { it.photoCode.uppercase() }
                for ((code, dhash) in items) {
                    val rec = records[code.uppercase()]
                    if (rec == null) {
                        prefs.removePendingSync(code)
                        continue
                    }
                    val ok = CloudVerifyClient.registerProof(rec, dhash)
                    if (ok) prefs.removePendingSync(code)
                }
            } catch (_: Throwable) {
            } finally {
                isFlushingPendingSync = false
            }
        }
    }

    private fun computeVideoFirstFrameDHash(uri: Uri): String {
        val mmr = android.media.MediaMetadataRetriever()
        return try {
            val fdSet = try {
                contentResolver.openFileDescriptor(uri, "r")?.use { pfd ->
                    mmr.setDataSource(pfd.fileDescriptor)
                    true
                } ?: false
            } catch (_: Throwable) {
                false
            }
            if (!fdSet) mmr.setDataSource(this, uri)
            val raw = mmr.getFrameAtTime(0L, android.media.MediaMetadataRetriever.OPTION_CLOSEST_SYNC)
                ?: mmr.frameAtTime
                ?: return ""
            val hash = ProofUtils.computeDHashHex(raw)
            if (!raw.isRecycled) raw.recycle()
            hash
        } catch (_: Throwable) {
            ""
        } finally {
            try { mmr.release() } catch (_: Throwable) {}
        }
    }

    private fun registerStatusMonitors() {
        try {
            if (networkCallback == null) {
                val cm = getSystemService(android.content.Context.CONNECTIVITY_SERVICE) as android.net.ConnectivityManager
                val cb = object : android.net.ConnectivityManager.NetworkCallback() {
                    override fun onAvailable(network: android.net.Network) {
                        runOnUiThread {
                            updateCloudStatusIcon(SntpTimeProvider.isVerified)
                            syncNtpTime(showToast = false)
                            flushPendingCloudSync()
                        }
                    }
                    override fun onLost(network: android.net.Network) {
                        runOnUiThread {
                            updateCloudStatusIcon(false)
                        }
                    }
                }
                cm.registerDefaultNetworkCallback(cb)
                networkCallback = cb
            }
        } catch (_: Exception) {}

        try {
            if (gpsProviderReceiver == null) {
                val rx = object : android.content.BroadcastReceiver() {
                    override fun onReceive(context: android.content.Context?, intent: Intent?) {
                        updateGpsStatusIcon()
                        if (isGpsProviderOn() && hasLocationPermission()) {
                            startLocationUpdates()
                        }
                    }
                }
                registerReceiver(rx, android.content.IntentFilter(android.location.LocationManager.PROVIDERS_CHANGED_ACTION))
                gpsProviderReceiver = rx
            }
        } catch (_: Exception) {}
    }

    private fun startCompassUpdates() {
        if (compassSensorListener != null) return
        try {
            val sm = sensorManager ?: (getSystemService(android.content.Context.SENSOR_SERVICE) as? android.hardware.SensorManager).also {
                sensorManager = it
            } ?: return
            val rotVec = sm.getDefaultSensor(android.hardware.Sensor.TYPE_ROTATION_VECTOR)
            val accel = if (rotVec == null) sm.getDefaultSensor(android.hardware.Sensor.TYPE_ACCELEROMETER) else null
            val mag = if (rotVec == null) sm.getDefaultSensor(android.hardware.Sensor.TYPE_MAGNETIC_FIELD) else null
            if (rotVec == null && (accel == null || mag == null)) return

            val listener = object : android.hardware.SensorEventListener {
                override fun onSensorChanged(event: android.hardware.SensorEvent) {
                    val rotMatrix = FloatArray(9)
                    val rawDeg: Float = when (event.sensor.type) {
                        android.hardware.Sensor.TYPE_ROTATION_VECTOR -> {
                            android.hardware.SensorManager.getRotationMatrixFromVector(rotMatrix, event.values)
                            val remapped = FloatArray(9)
                            android.hardware.SensorManager.remapCoordinateSystem(
                                rotMatrix,
                                android.hardware.SensorManager.AXIS_X,
                                android.hardware.SensorManager.AXIS_Z,
                                remapped
                            )
                            val orient = FloatArray(3)
                            android.hardware.SensorManager.getOrientation(remapped, orient)
                            ((Math.toDegrees(orient[0].toDouble()).toFloat()) + 360f) % 360f
                        }
                        android.hardware.Sensor.TYPE_ACCELEROMETER -> {
                            compassAccelValues = event.values.clone()
                            val a = compassAccelValues ?: return
                            val m = compassMagValues ?: return
                            if (!android.hardware.SensorManager.getRotationMatrix(rotMatrix, null, a, m)) return
                            val orient = FloatArray(3)
                            android.hardware.SensorManager.getOrientation(rotMatrix, orient)
                            ((Math.toDegrees(orient[0].toDouble()).toFloat()) + 360f) % 360f
                        }
                        android.hardware.Sensor.TYPE_MAGNETIC_FIELD -> {
                            compassMagValues = event.values.clone()
                            val a = compassAccelValues ?: return
                            val m = compassMagValues ?: return
                            if (!android.hardware.SensorManager.getRotationMatrix(rotMatrix, null, a, m)) return
                            val orient = FloatArray(3)
                            android.hardware.SensorManager.getOrientation(rotMatrix, orient)
                            ((Math.toDegrees(orient[0].toDouble()).toFloat()) + 360f) % 360f
                        }
                        else -> return
                    }

                    val prev = smoothedCompassDeg
                    val smoothed = if (prev == null) {
                        rawDeg
                    } else {
                        var delta = rawDeg - prev
                        if (delta > 180f) delta -= 360f
                        if (delta < -180f) delta += 360f
                        (prev + delta * 0.25f + 360f) % 360f
                    }
                    smoothedCompassDeg = smoothed

                    val now = android.os.SystemClock.elapsedRealtime()
                    val oldDisp = currentCompassDegrees
                    val diff = if (oldDisp == null) 999f else {
                        val d = kotlin.math.abs(smoothed - oldDisp)
                        if (d > 180f) 360f - d else d
                    }
                    if (diff >= 2f && now - lastCompassUiUpdateMs >= 250L) {
                        currentCompassDegrees = smoothed
                        lastCompassUiUpdateMs = now
                        refreshOverlay()
                    }
                }

                override fun onAccuracyChanged(sensor: android.hardware.Sensor?, accuracy: Int) {}
            }

            if (rotVec != null) {
                sm.registerListener(listener, rotVec, android.hardware.SensorManager.SENSOR_DELAY_NORMAL)
            } else {
                sm.registerListener(listener, accel, android.hardware.SensorManager.SENSOR_DELAY_NORMAL)
                sm.registerListener(listener, mag, android.hardware.SensorManager.SENSOR_DELAY_NORMAL)
            }
            compassSensorListener = listener
        } catch (_: Exception) {}
    }

    private fun stopCompassUpdates() {
        try {
            compassSensorListener?.let { listener ->
                sensorManager?.unregisterListener(listener)
            }
        } catch (_: Exception) {}
        compassSensorListener = null
        compassAccelValues = null
        compassMagValues = null
    }

    private fun unregisterStatusMonitors() {
        try {
            networkCallback?.let { cb ->
                val cm = getSystemService(android.content.Context.CONNECTIVITY_SERVICE) as android.net.ConnectivityManager
                cm.unregisterNetworkCallback(cb)
            }
        } catch (_: Exception) {}
        networkCallback = null
        try {
            gpsProviderReceiver?.let { unregisterReceiver(it) }
        } catch (_: Exception) {}
        gpsProviderReceiver = null
    }

    private fun updateTopButtons() {
        updateCloudStatusIcon(SntpTimeProvider.isVerified && NetworkHelper.isOnline(this))
        updateGpsStatusIcon()
        binding.btnFlash.text = when (flashMode) {
            ImageCapture.FLASH_MODE_AUTO -> "⚡ Auto"
            ImageCapture.FLASH_MODE_ON -> "⚡ On"
            else -> "⚡ Off"
        }
        binding.btnRatio.text = if (prefs.aspectRatioMode == 1) "16:9" else "4:3"
        binding.btnTimer.text = "⏱ ${prefs.timerSeconds}s"
        binding.btnGrid.setTextColor(
            ContextCompat.getColor(this, if (prefs.showGrid) R.color.tm_amber else R.color.tm_text_secondary)
        )
        // chipTag is now crisp ImageView vector icon
        val ntpOk = SntpTimeProvider.isVerified
        binding.tvNtpIcon.setTextColor(ContextCompat.getColor(this, if (ntpOk) R.color.tm_green else R.color.tm_amber))
    }

    private fun applyFlashAndTorch(recordingActive: Boolean) {
        imageCapture?.flashMode = flashMode
        val cam = camera ?: return
        val hasFlash = try {
            cam.cameraInfo.hasFlashUnit() && lensFacing == CameraSelector.LENS_FACING_BACK
        } catch (_: Exception) { false }
        if (!hasFlash) {
            try { cam.cameraControl.enableTorch(false) } catch (_: Exception) {}
            return
        }
        val shouldTorchOn = when {
            isVideoMode && flashMode == ImageCapture.FLASH_MODE_ON -> true
            isVideoMode && flashMode == ImageCapture.FLASH_MODE_AUTO -> recordingActive
            else -> false
        }
        try {
            cam.cameraControl.enableTorch(shouldTorchOn)
        } catch (_: Exception) {}
    }

    private fun setShutterRecordingVisual(recording: Boolean) {
        val inner = binding.shutterInner
        val lp = inner.layoutParams
        if (recording) {
            val sz = (30 * resources.displayMetrics.density).toInt()
            lp.width = sz
            lp.height = sz
            inner.layoutParams = lp
            inner.setBackgroundResource(R.drawable.bg_shutter_stop)
            animateButtonPress(inner)
            binding.btnTemplate.isEnabled = false
            binding.btnTemplate.alpha = 0.40f
        } else {
            val sz = (56 * resources.displayMetrics.density).toInt()
            lp.width = sz
            lp.height = sz
            inner.layoutParams = lp
            inner.setBackgroundResource(R.drawable.bg_shutter_inner)
            animateButtonPress(inner)
            binding.btnTemplate.isEnabled = true
            binding.btnTemplate.alpha = 1.0f
        }
    }

    private fun pulseGalleryPreview() {
        binding.btnGallery.animate()
            .scaleX(0.84f).scaleY(0.84f)
            .setDuration(90L)
            .withEndAction {
                binding.btnGallery.animate()
                    .scaleX(1.06f).scaleY(1.06f)
                    .setDuration(110L)
                    .withEndAction {
                        binding.btnGallery.animate()
                            .scaleX(1.0f).scaleY(1.0f)
                            .setDuration(90L)
                            .start()
                    }.start()
            }.start()
    }

    private fun applyGridVisibility() {
        val v = if (prefs.showGrid) View.VISIBLE else View.GONE
        binding.gridV1.visibility = v
        binding.gridV2.visibility = v
        binding.gridH1.visibility = v
        binding.gridH2.visibility = v
    }

    private fun requestMissingPermissions() {
        val needed = mutableListOf<String>()
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
            needed.add(Manifest.permission.CAMERA)
        }
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.ACCESS_FINE_LOCATION) != PackageManager.PERMISSION_GRANTED) {
            needed.add(Manifest.permission.ACCESS_FINE_LOCATION)
        }
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.ACCESS_COARSE_LOCATION) != PackageManager.PERMISSION_GRANTED) {
            needed.add(Manifest.permission.ACCESS_COARSE_LOCATION)
        }
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.RECORD_AUDIO) != PackageManager.PERMISSION_GRANTED) {
            needed.add(Manifest.permission.RECORD_AUDIO)
        }
        if (Build.VERSION.SDK_INT <= Build.VERSION_CODES.P &&
            ContextCompat.checkSelfPermission(this, Manifest.permission.WRITE_EXTERNAL_STORAGE) != PackageManager.PERMISSION_GRANTED
        ) {
            needed.add(Manifest.permission.WRITE_EXTERNAL_STORAGE)
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
            if (ContextCompat.checkSelfPermission(this, Manifest.permission.READ_MEDIA_IMAGES) != PackageManager.PERMISSION_GRANTED) {
                needed.add(Manifest.permission.READ_MEDIA_IMAGES)
            }
            if (ContextCompat.checkSelfPermission(this, Manifest.permission.READ_MEDIA_VIDEO) != PackageManager.PERMISSION_GRANTED) {
                needed.add(Manifest.permission.READ_MEDIA_VIDEO)
            }
        } else {
            if (ContextCompat.checkSelfPermission(this, Manifest.permission.READ_EXTERNAL_STORAGE) != PackageManager.PERMISSION_GRANTED) {
                needed.add(Manifest.permission.READ_EXTERNAL_STORAGE)
            }
        }

        if (needed.isEmpty()) {
            startCamera()
            startLocationUpdates()
        } else {
            permissionLauncher.launch(needed.toTypedArray())
        }
    }

    private fun hasLocationPermission(): Boolean =
        ContextCompat.checkSelfPermission(this, Manifest.permission.ACCESS_FINE_LOCATION) == PackageManager.PERMISSION_GRANTED ||
            ContextCompat.checkSelfPermission(this, Manifest.permission.ACCESS_COARSE_LOCATION) == PackageManager.PERMISSION_GRANTED

    @androidx.annotation.OptIn(androidx.camera.camera2.interop.ExperimentalCamera2Interop::class)
    private fun getCameraIdSafe(info: androidx.camera.core.CameraInfo): String? = try {
        androidx.camera.camera2.interop.Camera2CameraInfo.from(info).cameraId
    } catch (_: Exception) {
        null
    }

    @androidx.annotation.OptIn(androidx.camera.camera2.interop.ExperimentalCamera2Interop::class)
    private fun detectPhysicalUltrawide(provider: ProcessCameraProvider) {
        try {
            val cm = getSystemService(android.content.Context.CAMERA_SERVICE) as android.hardware.camera2.CameraManager
            val candidateIds = linkedSetOf<String>()
            // 1) CameraX-exposed back cameras
            for (info in provider.availableCameraInfos) {
                if (info.lensFacing != CameraSelector.LENS_FACING_BACK) continue
                getCameraIdSafe(info)?.let { candidateIds.add(it) }
            }
            // 2) Raw CameraManager IDs + common hidden vendor IDs (0, 2, 3, 4, 5)
            val probeList = linkedSetOf<String>()
            probeList.addAll(cm.cameraIdList)
            probeList.addAll(listOf("0", "2", "3", "4", "5"))
            for (id in probeList) {
                val chars = try { cm.getCameraCharacteristics(id) } catch (_: Exception) { continue }
                val facing = chars.get(android.hardware.camera2.CameraCharacteristics.LENS_FACING)
                if (facing != android.hardware.camera2.CameraCharacteristics.LENS_FACING_BACK) continue
                candidateIds.add(id)
                // Check Android 11+ CONTROL_ZOOM_RATIO_RANGE for built-in logical ultrawide
                if (android.os.Build.VERSION.SDK_INT >= android.os.Build.VERSION_CODES.R) {
                    val range = chars.get(android.hardware.camera2.CameraCharacteristics.CONTROL_ZOOM_RATIO_RANGE)
                    if (range != null && range.lower < 0.95f) {
                        ultrawideCameraId = id
                        return
                    }
                }
                if (android.os.Build.VERSION.SDK_INT >= android.os.Build.VERSION_CODES.P) {
                    chars.physicalCameraIds.forEach { pid -> candidateIds.add(pid) }
                }
            }

            var widestFov = 0.0
            var minFov = Double.MAX_VALUE
            var widestFovId: String? = null
            var widestFocal = Float.MAX_VALUE
            var maxFocal = 0f
            var widestFocalId: String? = null

            for (id in candidateIds) {
                val chars = try { cm.getCameraCharacteristics(id) } catch (_: Exception) { continue }
                val facing = chars.get(android.hardware.camera2.CameraCharacteristics.LENS_FACING)
                if (facing != android.hardware.camera2.CameraCharacteristics.LENS_FACING_BACK) continue
                val focals = chars.get(android.hardware.camera2.CameraCharacteristics.LENS_INFO_AVAILABLE_FOCAL_LENGTHS)
                val f = focals?.firstOrNull() ?: continue
                if (f <= 0f) continue
                val sensorSize = chars.get(android.hardware.camera2.CameraCharacteristics.SENSOR_INFO_PHYSICAL_SIZE)
                if (sensorSize != null && sensorSize.width > 1.5f) {
                    val fovDeg = Math.toDegrees(2.0 * kotlin.math.atan((sensorSize.width / (2.0 * f))))
                    if (fovDeg < minFov) minFov = fovDeg
                    if (fovDeg > widestFov) {
                        widestFov = fovDeg
                        widestFovId = id
                    }
                }
                if (f > maxFocal) maxFocal = f
                if (f < widestFocal) {
                    widestFocal = f
                    widestFocalId = id
                }
            }

            ultrawideCameraId = when {
                widestFovId != null && minFov < Double.MAX_VALUE && widestFov > minFov + 10.0 && widestFov >= 78.0 -> widestFovId
                widestFocalId != null && maxFocal > 0f && widestFocal < maxFocal * 0.85f -> widestFocalId
                else -> null
            }
        } catch (_: Exception) {}
    }

    private fun startCamera() {
        val future = ProcessCameraProvider.getInstance(this)
        future.addListener({
            val provider = future.get()
            cameraProvider = provider

            val ratio = if (prefs.aspectRatioMode == 1) AspectRatio.RATIO_16_9 else AspectRatio.RATIO_4_3
            val preview = Preview.Builder()
                .setTargetAspectRatio(ratio)
                .build()
                .also { it.setSurfaceProvider(binding.previewView.surfaceProvider) }

            imageCapture = ImageCapture.Builder()
                .setCaptureMode(ImageCapture.CAPTURE_MODE_MINIMIZE_LATENCY)
                .setTargetAspectRatio(ratio)
                .setFlashMode(flashMode)
                .build()

            useUltrawideCamera = false
            val selector = CameraSelector.Builder().requireLensFacing(lensFacing).build()

            try {
                try { videoOverlayEffect?.close() } catch (_: Exception) {}
                videoOverlayEffect = null
                provider.unbindAll()
                if (isVideoMode) {
                    val dispRot = binding.previewView.display?.rotation ?: android.view.Surface.ROTATION_0
                    val recorder = Recorder.Builder()
                        .setQualitySelector(QualitySelector.from(Quality.HD, FallbackStrategy.lowerQualityOrHigherThan(Quality.SD)))
                        .build()
                    videoCapture = try {
                        VideoCapture.Builder(recorder)
                            .setTargetRotation(dispRot)
                            .setVideoStabilizationEnabled(true)
                            .build()
                    } catch (_: Exception) {
                        VideoCapture.Builder(recorder)
                            .setTargetRotation(dispRot)
                            .build()
                    }
                    camera = try {
                        val effect = OverlayEffect(
                            CameraEffect.VIDEO_CAPTURE,
                            0,
                            uiHandler
                        ) { /* ignore benign effect warnings */ }
                        effect.setOnDrawListener { frame ->
                            val canvas = frame.overlayCanvas
                            canvas.drawColor(Color.TRANSPARENT, android.graphics.PorterDuff.Mode.CLEAR)
                            val bmp = videoOverlayBitmap
                            if (bmp != null && !bmp.isRecycled) {
                                val rotDeg = try { frame.rotationDegrees } catch (_: Exception) { 0 }
                                val cw = canvas.width.toFloat()
                                val ch = canvas.height.toFloat()
                                val bw = bmp.width.toFloat().coerceAtLeast(1f)
                                val bh = bmp.height.toFloat().coerceAtLeast(1f)
                                if (rotDeg == 0) {
                                    val scale = minOf(cw / bw, ch / bh)
                                    val dw = bw * scale
                                    val dh = bh * scale
                                    val left = (cw - dw) / 2f
                                    val top = ch - dh
                                    canvas.drawBitmap(bmp, null, android.graphics.RectF(left, top, left + dw, top + dh), android.graphics.Paint(android.graphics.Paint.ANTI_ALIAS_FLAG or android.graphics.Paint.FILTER_BITMAP_FLAG))
                                } else {
                                    canvas.save()
                                    canvas.translate(cw / 2f, ch / 2f)
                                    canvas.rotate(-rotDeg.toFloat())
                                    val swap = (rotDeg == 90 || rotDeg == 270)
                                    val uw = if (swap) ch else cw
                                    val uh = if (swap) cw else ch
                                    val scale = minOf(uw / bw, uh / bh)
                                    val dw = bw * scale
                                    val dh = bh * scale
                                    canvas.drawBitmap(
                                        bmp,
                                        null,
                                        android.graphics.RectF(-dw / 2f, uh / 2f - dh, dw / 2f, uh / 2f),
                                        android.graphics.Paint(android.graphics.Paint.ANTI_ALIAS_FLAG or android.graphics.Paint.FILTER_BITMAP_FLAG)
                                    )
                                    canvas.restore()
                                }
                            }
                            true
                        }
                        videoOverlayEffect = effect
                        val group = UseCaseGroup.Builder()
                            .addUseCase(preview)
                            .addUseCase(videoCapture!!)
                            .addEffect(effect)
                            .build()
                        provider.bindToLifecycle(this, selector, group)
                    } catch (_: Exception) {
                        try { videoOverlayEffect?.close() } catch (_: Exception) {}
                        videoOverlayEffect = null
                        provider.bindToLifecycle(this, selector, preview, videoCapture!!)
                    }
                } else {
                    videoCapture = null
                    camera = provider.bindToLifecycle(this, selector, preview, imageCapture)
                }
                updateZoomAvailability()
            } catch (e: Exception) {
                if (useUltrawideCamera) {
                    useUltrawideCamera = false
                    try {
                        val fallbackSelector = CameraSelector.Builder().requireLensFacing(lensFacing).build()
                        provider.unbindAll()
                        videoCapture = null
                        camera = provider.bindToLifecycle(this, fallbackSelector, preview, imageCapture)
                        binding.btnZoom2x.background = null
                        binding.btnZoom06x.background = null
                        binding.btnZoom1x.setBackgroundResource(R.drawable.bg_circle_outline_white)
                        updateZoomAvailability()
                        Toast.makeText(this, "Lensa 0.6x dibatasi sistem HP ini, kembali ke 1.0x", Toast.LENGTH_SHORT).show()
                    } catch (e2: Exception) {
                        val msg = e2.localizedMessage ?: e2.javaClass.simpleName
                        Toast.makeText(this, "Gagal membuka kamera: $msg", Toast.LENGTH_SHORT).show()
                    }
                } else {
                    val msg = e.localizedMessage ?: e.javaClass.simpleName
                    Toast.makeText(this, "Gagal membuka kamera: $msg", Toast.LENGTH_SHORT).show()
                }
            }
        }, ContextCompat.getMainExecutor(this))
    }

    private val gpsTimeoutStopRunnable = Runnable {
        if (currentLocation?.let { it.hasAccuracy() && it.accuracy <= 25f } == true) {
            // Accurate enough — stop aggressive polling to save battery on 22nm CPUs
            try { fusedLocation.removeLocationUpdates(locationCallback) } catch (_: Exception) {}
        } else {
            // Indoors / slow GPS: drop to low-power 15s polling after 20s
            currentLocIntervalMs = 15000L
            scheduleLocationInterval(15000L)
        }
    }

    private fun restorePersistedLocationIfFresh() {
        if (currentLocation != null) return
        val savedTime = prefs.lastLocTime
        val savedLat = prefs.lastLocLat
        val savedLng = prefs.lastLocLng
        if (savedTime <= 0L || (savedLat == 0.0 && savedLng == 0.0)) return
        val ageMs = System.currentTimeMillis() - savedTime
        if (ageMs !in 0L..LocationHelper.STALE_FALLBACK_AGE_MS) return
        val savedAcc = prefs.lastLocAccuracy
        if (savedAcc > LocationHelper.MAX_FALLBACK_ACCURACY_M) return
        currentLocation = Location("cache").apply {
            latitude = savedLat
            longitude = savedLng
            accuracy = savedAcc
            time = savedTime
        }
        val savedAddr = prefs.lastLocAddress
        if (savedAddr.isNotBlank()) {
            currentAddress = savedAddr
            currentCity = prefs.lastLocCity
            lastGeocodedLat = savedLat
            lastGeocodedLng = savedLng
        }
        refreshOverlay()
    }

    @SuppressLint("MissingPermission")
    private fun startLocationUpdates() {
        if (!hasLocationPermission()) return
        restorePersistedLocationIfFresh()
        val fallbackLoc = LocationHelper.getBestLastKnownLocation(this)
        if (fallbackLoc != null && (currentLocation == null || LocationHelper.isBetterLocation(fallbackLoc, currentLocation!!))) {
            currentLocation = fallbackLoc
            maybeGeocodeAndFetchMap(fallbackLoc)
            refreshOverlay()
        }
        fusedLocation.lastLocation.addOnSuccessListener { loc ->
            if (LocationHelper.isFreshAndAccurate(loc)) {
                currentLocation = loc
                maybeGeocodeAndFetchMap(loc!!)
                refreshOverlay()
            }
        }
        // Start balanced (fast Wi-Fi/Cell lock, battery-friendly); cap polling after 20s
        currentLocIntervalMs = 15000L
        scheduleLocationInterval(15000L)
        uiHandler.removeCallbacks(gpsTimeoutStopRunnable)
        uiHandler.postDelayed(gpsTimeoutStopRunnable, 20_000L)
    }

    @SuppressLint("MissingPermission")
    private fun scheduleLocationInterval(intervalMs: Long) {
        if (!hasLocationPermission()) return
        val req = LocationRequest.Builder(
            if (intervalMs >= 10_000L) Priority.PRIORITY_BALANCED_POWER_ACCURACY else Priority.PRIORITY_HIGH_ACCURACY,
            intervalMs
        ).setMinUpdateIntervalMillis((intervalMs / 2L).coerceAtLeast(2000L))
            .setMinUpdateDistanceMeters(5f)
            .build()
        fusedLocation.requestLocationUpdates(req, locationCallback, Looper.getMainLooper())
    }

    private fun maybeGeocodeAndFetchMap(loc: Location) {
        val geoMoved = FloatArray(1)
        val needGeocode = if (lastGeocodedLat == 0.0 && lastGeocodedLng == 0.0) true else {
            Location.distanceBetween(lastGeocodedLat, lastGeocodedLng, loc.latitude, loc.longitude, geoMoved)
            geoMoved[0] >= 25f
        }
        val mapMoved = FloatArray(1)
        val mapActive = templateNeedsMap()
        val needMap = mapActive && if (lastMapLat == 0.0 && lastMapLng == 0.0) true else {
            Location.distanceBetween(lastMapLat, lastMapLng, loc.latitude, loc.longitude, mapMoved)
            mapMoved[0] >= 35f
        }
        if (!needGeocode && !needMap) return

        if (needGeocode) {
            lastGeocodedLat = loc.latitude
            lastGeocodedLng = loc.longitude
            lifecycleScope.launch(Dispatchers.IO) {
                val resolved = LocationHelper.resolveAddress(this@MainActivity, loc.latitude, loc.longitude)
                currentAddress = resolved.fullAddress
                if (resolved.city.isNotBlank()) currentCity = resolved.city
                prefs.saveLastLocationCommit(
                    lat = loc.latitude,
                    lng = loc.longitude,
                    accuracy = if (loc.hasAccuracy()) loc.accuracy else 999f,
                    timeMillis = System.currentTimeMillis(),
                    address = resolved.fullAddress,
                    city = resolved.city
                )
                withContext(Dispatchers.Main) { refreshOverlay() }
            }
        }
        if (needMap) {
            lastMapLat = loc.latitude
            lastMapLng = loc.longitude
            lifecycleScope.launch(Dispatchers.IO) {
                val tile = OsmTileFetcher.fetchMiniMap(loc.latitude, loc.longitude)
                if (tile != null) {
                    currentMapBitmap = tile
                    withContext(Dispatchers.Main) {
                        binding.watermarkOverlay.mapBitmap = currentMapBitmap
                        refreshOverlay()
                    }
                }
            }
        }
    }

    private fun buildWatermarkData(photoCode: String = "TM-PREVIEW"): WatermarkData {
        val loc = currentLocation
        return WatermarkData(
            timestampMillis = if (activeRecording != null && videoStartTimestampMs > 0L) videoStartTimestampMs else SntpTimeProvider.getCurrentTimeMillis(),
            ntpVerified = SntpTimeProvider.isVerified,
            latitude = loc?.latitude,
            longitude = loc?.longitude,
            altitude = if (loc != null && loc.hasAltitude()) loc.altitude else null,
            accuracy = if (loc != null && loc.hasAccuracy()) loc.accuracy else null,
            compassDegrees = if (prefs.showDirectionCompass) currentCompassDegrees else null,
            isMockLocation = ProofUtils.isMockLocation(loc),
            address = if (photoCode != "TM-PREVIEW" && currentAddress.startsWith("Mencari alamat")) {
                if (loc != null) "GPS: ${ProofUtils.formatCoords(loc.latitude, loc.longitude)}" else ""
            } else currentAddress,
            city = currentCity,
            project = prefs.projectName,
            employee = prefs.employeeName,
            note = prefs.lastNote,
            statusTag = if ((activeTab == "photo" || activeTab == "video") && prefs.statusTag.uppercase(Locale.US).contains("ABSEN")) "" else prefs.statusTag,
            photoCode = photoCode,
            attendanceInTime = if (todayCheckInMillis > 0L) ProofUtils.formatTime(todayCheckInMillis) else "",
            attendanceOutTime = if (prefs.statusTag.uppercase(Locale.US).contains("PULANG")) {
                ProofUtils.formatTime(if (activeRecording != null && videoStartTimestampMs > 0L) videoStartTimestampMs else SntpTimeProvider.getCurrentTimeMillis())
            } else "",
            attendanceDuration = run {
                val nowMs = if (activeRecording != null && videoStartTimestampMs > 0L) videoStartTimestampMs else SntpTimeProvider.getCurrentTimeMillis()
                val startMs = if (todayCheckInMillis > 0L) todayCheckInMillis else nowMs
                val diffMin = ((nowMs - startMs) / 60000L).coerceAtLeast(0L)
                val hrs = diffMin / 60L
                val mins = diffMin % 60L
                "$hrs h $mins mnt"
            },
            isLivePreview = (photoCode == "TM-PREVIEW")
        )
    }

    private fun templateNeedsMap(): Boolean {
        return prefs.showMap
    }

    private fun refreshOverlay() {
        if (prefs.showLogo && binding.watermarkOverlay.logoBitmap == null && prefs.logoFile.exists()) {
            binding.watermarkOverlay.logoBitmap = ProofUtils.loadLogoBitmap(prefs.logoFile)
        }
        if (!templateNeedsMap()) {
            binding.watermarkOverlay.mapBitmap = null
        } else if (currentMapBitmap != null && !currentMapBitmap!!.isRecycled) {
            binding.watermarkOverlay.mapBitmap = currentMapBitmap
        } else {
            val locNow = currentLocation
            if (locNow != null) {
                lifecycleScope.launch(Dispatchers.IO) {
                    val tile = OsmTileFetcher.fetchMiniMap(locNow.latitude, locNow.longitude)
                    if (tile != null) {
                        currentMapBitmap = tile
                        withContext(Dispatchers.Main) {
                            binding.watermarkOverlay.mapBitmap = tile
                            binding.watermarkOverlay.invalidate()
                        }
                    }
                }
            }
        }
        binding.watermarkOverlay.watermarkData = buildWatermarkData()
    }

    private fun syncNtpTime(showToast: Boolean) {
        lifecycleScope.launch {
            val ok = SntpTimeProvider.sync(this@MainActivity, prefs, force = showToast)
            updateTopButtons()
            refreshOverlay()
            if (showToast) {
                val msg = if (ok) "Waktu terverifikasi (${SntpTimeProvider.syncSource})!" else "Gagal sinkron waktu — cek koneksi internet"
                Toast.makeText(this@MainActivity, msg, Toast.LENGTH_SHORT).show()
            }
        }
    }

    private fun ensureOnlineReady(): Boolean {
        if (!NetworkHelper.isOnline(this)) {
            AlertDialog.Builder(this, R.style.TimeMarqDialogTheme)
                .setTitle("Wajib Koneksi Internet")
                .setMessage("Internet sedang mati. TimeMarq wajib terhubung ke internet dan server agar setiap foto tercatat dan terverifikasi.")
                .setPositiveButton("Coba Lagi") { _, _ ->
                    if (NetworkHelper.isOnline(this)) {
                        syncNtpTime(showToast = true)
                        startLocationUpdates()
                    } else {
                        Toast.makeText(this, "Masih offline — aktifkan Wi-Fi atau data seluler", Toast.LENGTH_SHORT).show()
                    }
                }
                .setNegativeButton("Tutup", null)
                .setCancelable(false)
                .show()
            return false
        }
        if (!SntpTimeProvider.isVerified) {
            syncNtpTime(showToast = true)
            Toast.makeText(this, "Menyambungkan ke server waktu, coba lagi sebentar...", Toast.LENGTH_SHORT).show()
            return false
        }
        if (!LocationHelper.isFreshAndAccurate(currentLocation)) {
            val cachedLoc = LocationHelper.getBestLastKnownLocation(this)
            if (cachedLoc != null) {
                currentLocation = cachedLoc
            }
        }
        if (!LocationHelper.isFreshAndAccurate(currentLocation)) {
            startLocationUpdates()
            AlertDialog.Builder(this, R.style.TimeMarqDialogTheme)
                .setTitle("Lokasi GPS Belum Terdeteksi")
                .setMessage("TimeMarq wajib mendapatkan lokasi GPS yang akurat dan terbaru sebelum mengambil foto. Pastikan GPS aktif dan coba lagi.")
                .setPositiveButton("Coba Lagi") { _, _ ->
                    startLocationUpdates()
                }
                .setNegativeButton("Tutup", null)
                .show()
            return false
        }
        return true
    }

    private fun triggerPhotoCapture() {
        if (isCapturing || countdownTimer != null) return
        if (!ensureOnlineReady()) return
        val sec = prefs.timerSeconds
        if (sec <= 0) {
            capturePhoto()
            return
        }
        binding.tvCountdown.visibility = View.VISIBLE
        countdownTimer = object : CountDownTimer(sec * 1000L, 1000L) {
            override fun onTick(millisUntilFinished: Long) {
                binding.tvCountdown.text = ((millisUntilFinished / 1000L) + 1).toString()
            }
            override fun onFinish() {
                countdownTimer = null
                binding.tvCountdown.visibility = View.GONE
                capturePhoto()
            }
        }.start()
    }

    private fun capturePhoto() {
        val cap = imageCapture
        if (cap == null || camera == null) {
            startCamera()
            Toast.makeText(this, "Kamera sedang dimuat ulang, coba tekan lagi", Toast.LENGTH_SHORT).show()
            return
        }
        if (isCapturing) return
        isCapturing = true
        binding.btnShutter.isEnabled = false
        val tempFile = File(cacheDir, "raw_${System.currentTimeMillis()}.jpg")
        val opts = ImageCapture.OutputFileOptions.Builder(tempFile).build()
        val photoCode = ProofUtils.generatePhotoCode()
        val snapshot = CaptureSnapshot(
            data = buildWatermarkData(photoCode),
            saveOriginalCopy = prefs.saveOriginalCopy,
            jpegQuality = prefs.jpegQuality,
            maxPhotoDim = prefs.maxPhotoDimension,
            showLogo = prefs.showLogo,
            showMap = prefs.showMap,
            mirrorFront = prefs.mirrorFrontCamera,
            templateId = prefs.templateId
        )

        try {
            cap.takePicture(opts, cameraExecutor, object : ImageCapture.OnImageSavedCallback {
            override fun onImageSaved(output: ImageCapture.OutputFileResults) {
                runOnUiThread { triggerShutterFlash() }
                lifecycleScope.launch(Dispatchers.IO) {
                    processAndSavePhoto(tempFile, snapshot)
                }
            }

            override fun onError(exception: ImageCaptureException) {
                tempFile.delete()
                runOnUiThread {
                    isCapturing = false
                    binding.btnShutter.isEnabled = true
                    Toast.makeText(this@MainActivity, "Gagal memotret: ${exception.message}", Toast.LENGTH_SHORT).show()
                }
            }
        })
        } catch (e: Exception) {
            isCapturing = false
            binding.btnShutter.isEnabled = true
            startCamera()
            Toast.makeText(this, "Kamera di-reset, silakan coba jepret lagi", Toast.LENGTH_SHORT).show()
        }
    }

    private suspend fun processAndSavePhoto(tempFile: File, snapshot: CaptureSnapshot) {
        val data = snapshot.data
        try {
            // Optional copy of raw original without watermark
            if (snapshot.saveOriginalCopy) {
                saveToMediaStore(tempFile, "TimeMarq_ORIG_${data.photoCode}.jpg", "DCIM/TimeMarq/Originals")
            }

            // Cap decode at 1920px to keep peak RAM low & encoding fast on 4GB RAM / 22nm CPU devices
            val raw = ProofUtils.decodeSampledBitmap(
                tempFile,
                maxDim = snapshot.maxPhotoDim,
                config = Bitmap.Config.ARGB_8888,
                mutable = true
            )
            if (raw == null) {
                tempFile.delete()
                withContext(Dispatchers.Main) {
                    Toast.makeText(this@MainActivity, "Gagal memproses foto (decode gagal). Silakan coba lagi.", Toast.LENGTH_LONG).show()
                }
                return
            }
            val rotated = rotateAndMirrorIfNeeded(tempFile, raw)
            val mutable = if (rotated.isMutable) {
                if (rotated !== raw) raw.recycle()
                rotated
            } else {
                val copy = rotated.copy(Bitmap.Config.ARGB_8888, true)
                if (rotated !== raw) raw.recycle()
                rotated.recycle()
                copy
            }

            val isAttendance = snapshot.templateId == WatermarkTemplate.ABSENSI.id
            val logo = if (snapshot.showLogo) ProofUtils.loadLogoBitmap(prefs.logoFile) else null
            val map = if (snapshot.showMap || isAttendance || snapshot.templateId == WatermarkTemplate.MAP_CAMERA.id || snapshot.templateId == WatermarkTemplate.CONSTRUCTION.id) currentMapBitmap ?: OsmTileFetcher.getCached() else null

            val canvas = Canvas(mutable)
            WatermarkRenderer.draw(canvas, mutable.width, mutable.height, data, prefs, logo, map)

            if (isAttendance) {
                withContext(Dispatchers.Main) {
                    showAttendanceConfirmDialog(mutable, tempFile, data, snapshot)
                }
                return
            }

            finalizeAndSaveBitmap(mutable, tempFile, data, snapshot, null)
        } catch (e: Exception) {
            tempFile.delete()
            withContext(Dispatchers.Main) {
                Toast.makeText(this@MainActivity, "Error simpan foto: ${e.message}", Toast.LENGTH_LONG).show()
            }
        } finally {
            withContext(Dispatchers.Main) {
                isCapturing = false
                binding.btnShutter.isEnabled = true
            }
        }
    }

    private suspend fun finalizeAndSaveBitmap(
        mutable: Bitmap,
        tempFile: File,
        data: WatermarkData,
        snapshot: CaptureSnapshot,
        onSaved: ((Uri?, File) -> Unit)?
    ) {
        val appPhotosDir = ProofUtils.ensureAppDir(this, "photos")
        val customName = FilenameBuilder.buildFromWatermark(prefs, data, "jpg")
        var finalFile = File(appPhotosDir, customName)
        if (finalFile.exists()) {
            val baseName = customName.removeSuffix(".jpg")
            finalFile = File(appPhotosDir, "${baseName}_${data.photoCode.takeLast(4)}.jpg")
        }
        val thumbScale = 160f / maxOf(mutable.width, mutable.height).coerceAtLeast(1)
        val dhashHex = ProofUtils.computeDHashHex(mutable)
        val fastThumb = Bitmap.createScaledBitmap(
            mutable,
            (mutable.width * thumbScale).toInt().coerceAtLeast(1),
            (mutable.height * thumbScale).toInt().coerceAtLeast(1),
            true
        )
        withContext(Dispatchers.Main) {
            binding.ivLastThumb.setImageBitmap(fastThumb)
            binding.ivLastThumb.scaleX = 0.72f
            binding.ivLastThumb.scaleY = 0.72f
            binding.ivLastThumb.animate()
                .scaleX(1.08f).scaleY(1.08f)
                .setDuration(110L)
                .withEndAction {
                    binding.ivLastThumb.animate().scaleX(1.0f).scaleY(1.0f).setDuration(90L).start()
                }.start()
        }

        FileOutputStream(finalFile).use { fos ->
            mutable.compress(Bitmap.CompressFormat.JPEG, snapshot.jpegQuality, fos)
        }
        mutable.recycle()
        tempFile.delete()

        writeExifProof(finalFile, data)
        val hash = ProofUtils.sha256(finalFile)
        val galleryUri = saveToMediaStore(finalFile, finalFile.name, "DCIM/TimeMarq")

        val record = PhotoRecord(
            photoCode = data.photoCode,
            mediaType = "PHOTO",
            filePath = finalFile.absolutePath,
            mediaUri = galleryUri?.toString() ?: "",
            capturedAtMillis = data.timestampMillis,
            ntpVerified = data.ntpVerified,
            latitude = data.latitude,
            longitude = data.longitude,
            altitude = data.altitude,
            accuracy = data.accuracy,
            isMockLocation = data.isMockLocation,
            address = data.address,
            project = data.project,
            employee = data.employee,
            note = data.note,
            statusTag = data.statusTag,
            templateId = snapshot.templateId,
            sha256Hash = hash
        )
        db.insertRecord(record)
        if (CloudVerifyClient.isConfigured()) {
            lifecycleScope.launch(Dispatchers.IO) {
                var uploaded = CloudVerifyClient.registerProof(record, dhashHex)
                if (!uploaded) {
                    kotlinx.coroutines.delay(1500L)
                    uploaded = CloudVerifyClient.registerProof(record, dhashHex)
                }
                if (!uploaded) {
                    prefs.addPendingSync(record.photoCode, dhashHex)
                    withContext(Dispatchers.Main) {
                        Toast.makeText(
                            this@MainActivity,
                            "⚠ Foto tersimpan di HP & masuk antrean sinkronisasi server.",
                            Toast.LENGTH_LONG
                        ).show()
                    }
                }
            }
        }
        withContext(Dispatchers.Main) {
            updateAttendanceButtonState()
            onSaved?.invoke(galleryUri, finalFile)
        }
    }

    private fun rotateAndMirrorIfNeeded(file: File, src: Bitmap): Bitmap {
        val exif = ExifInterface(file.absolutePath)
        val orientation = exif.getAttributeInt(ExifInterface.TAG_ORIENTATION, ExifInterface.ORIENTATION_NORMAL)
        val matrix = Matrix()
        when (orientation) {
            ExifInterface.ORIENTATION_ROTATE_90 -> matrix.postRotate(90f)
            ExifInterface.ORIENTATION_ROTATE_180 -> matrix.postRotate(180f)
            ExifInterface.ORIENTATION_ROTATE_270 -> matrix.postRotate(270f)
        }
        if (lensFacing == CameraSelector.LENS_FACING_FRONT && prefs.mirrorFrontCamera) {
            matrix.postScale(-1f, 1f)
        }
        return if (!matrix.isIdentity) {
            Bitmap.createBitmap(src, 0, 0, src.width, src.height, matrix, true)
        } else {
            src
        }
    }

    private fun writeExifProof(file: File, data: WatermarkData) {
        try {
            val exif = ExifInterface(file.absolutePath)
            val exifDate = SimpleDateFormat("yyyy:MM:dd HH:mm:ss", Locale.US).format(Date(data.timestampMillis))
            exif.setAttribute(ExifInterface.TAG_DATETIME_ORIGINAL, exifDate)
            exif.setAttribute(
                ExifInterface.TAG_USER_COMMENT,
                ProofUtils.buildExifComment(
                    photoCode = data.photoCode,
                    timestampMillis = data.timestampMillis,
                    ntpVerified = data.ntpVerified,
                    isMock = data.isMockLocation,
                    lat = data.latitude,
                    lng = data.longitude,
                    project = data.project,
                    note = data.note
                )
            )
            if (data.latitude != null && data.longitude != null) {
                exif.setLatLong(data.latitude, data.longitude)
            }
            exif.saveAttributes()
        } catch (_: Exception) {
            // Non-fatal
        }
    }

    private fun saveToMediaStore(source: File, displayName: String, relPath: String): Uri? {
        return try {
            val values = ContentValues().apply {
                put(MediaStore.MediaColumns.DISPLAY_NAME, displayName)
                put(MediaStore.MediaColumns.MIME_TYPE, "image/jpeg")
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                    put(MediaStore.MediaColumns.RELATIVE_PATH, relPath)
                }
            }
            val uri = contentResolver.insert(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, values) ?: return null
            contentResolver.openOutputStream(uri)?.use { out ->
                source.inputStream().use { it.copyTo(out) }
            }
            uri
        } catch (_: Exception) {
            null
        }
    }

    @SuppressLint("MissingPermission")
    private fun toggleVideoRecording() {
        val current = activeRecording
        if (current != null) {
            current.stop()
            activeRecording = null
            binding.recordingBadge.visibility = View.GONE
            uiHandler.removeCallbacks(recordTimerRunnable)
            return
        }

        if (!ensureOnlineReady()) return
        val vc = videoCapture ?: run {
            Toast.makeText(this, "Kamera video sedang disiapkan, coba lagi", Toast.LENGTH_SHORT).show()
            startCamera()
            return
        }
        val photoCode = ProofUtils.generatePhotoCode()
        val dataSnapshot = buildWatermarkData(photoCode)
        val name = "${photoCode}_${System.currentTimeMillis()}.mp4"
        val cv = ContentValues().apply {
            put(MediaStore.MediaColumns.DISPLAY_NAME, name)
            put(MediaStore.MediaColumns.MIME_TYPE, "video/mp4")
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                put(MediaStore.Video.Media.RELATIVE_PATH, "DCIM/TimeMarq")
            }
        }
        val output = MediaStoreOutputOptions.Builder(contentResolver, MediaStore.Video.Media.EXTERNAL_CONTENT_URI)
            .setContentValues(cv)
            .build()

        // Pre-render static watermark bitmap once BEFORE recording starts so frame 1 is stamped
        val stampedVideoTs = SntpTimeProvider.getCurrentTimeMillis()
        videoStartTimestampMs = stampedVideoTs
        val captureRot = currentDeviceRotation
        try { vc.targetRotation = captureRot } catch (_: Exception) {}
        val isLand = captureRot == android.view.Surface.ROTATION_90 || captureRot == android.view.Surface.ROTATION_270
        try {
            val shortSide = 720
            // CameraX Quality.HD always outputs 16:9 (720x1280 / 1280x720); match it 1:1 so watermark stays at bottom
            val longSide = 1280
            val vw = if (isLand) longSide else shortSide
            val vh = if (isLand) shortSide else longSide
            val bmp = Bitmap.createBitmap(vw, vh, Bitmap.Config.ARGB_8888)
            val snap = dataSnapshot.copy(timestampMillis = videoStartTimestampMs)
            val logo = if (prefs.showLogo) ProofUtils.loadLogoBitmap(prefs.logoFile) else null
            val map = if (prefs.showMap || templateNeedsMap()) currentMapBitmap ?: OsmTileFetcher.getCached() else null
            WatermarkRenderer.draw(Canvas(bmp), vw, vh, snap, prefs, logo, map, isVideoOverlay = true)
            videoOverlayBitmap = bmp
        } catch (_: Exception) {}

        var pending = vc.output.prepareRecording(this, output)
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.RECORD_AUDIO) == PackageManager.PERMISSION_GRANTED) {
            try { pending = pending.withAudioEnabled() } catch (_: Exception) {}
        }

        activeRecording = pending.start(ContextCompat.getMainExecutor(this)) { event ->
            when (event) {
                is VideoRecordEvent.Start -> {
                    window.addFlags(android.view.WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
                    applyFlashAndTorch(recordingActive = true)
                    setShutterRecordingVisual(true)
                    stopEditBoxBlink()
                    refreshOverlay()
                    recordSeconds = 0
                    binding.tvRecordTimer.text = "00:00"
                    binding.recordingBadge.visibility = View.VISIBLE
                    uiHandler.postDelayed(recordTimerRunnable, 1000L)
                }
                is VideoRecordEvent.Finalize -> {
                    window.clearFlags(android.view.WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
                    applyFlashAndTorch(recordingActive = false)
                    setShutterRecordingVisual(false)
                    startEditBoxBlink()
                    videoStartTimestampMs = 0L
                    videoOverlayBitmap = null
                    binding.recordingBadge.visibility = View.GONE
                    uiHandler.removeCallbacks(recordTimerRunnable)
                    activeRecording = null
                    if (!event.hasError()) {
                        val uri = event.outputResults.outputUri
                        val videoRecord = PhotoRecord(
                            photoCode = dataSnapshot.photoCode,
                            mediaType = "VIDEO",
                            filePath = "",
                            mediaUri = uri.toString(),
                            capturedAtMillis = stampedVideoTs,
                            ntpVerified = dataSnapshot.ntpVerified,
                            latitude = dataSnapshot.latitude,
                            longitude = dataSnapshot.longitude,
                            altitude = dataSnapshot.altitude,
                            accuracy = dataSnapshot.accuracy,
                            isMockLocation = dataSnapshot.isMockLocation,
                            address = dataSnapshot.address,
                            project = dataSnapshot.project,
                            employee = dataSnapshot.employee,
                            note = dataSnapshot.note,
                            statusTag = dataSnapshot.statusTag,
                            templateId = prefs.templateId,
                            sha256Hash = ""
                        )
                        db.insertRecord(videoRecord)
                        if (CloudVerifyClient.isConfigured()) {
                            lifecycleScope.launch(Dispatchers.IO) {
                                val videoDHash = computeVideoFirstFrameDHash(uri)
                                var uploaded = CloudVerifyClient.registerProof(videoRecord, videoDHash)
                                if (!uploaded) {
                                    kotlinx.coroutines.delay(1500L)
                                    uploaded = CloudVerifyClient.registerProof(videoRecord, videoDHash)
                                }
                                if (!uploaded) {
                                    prefs.addPendingSync(videoRecord.photoCode, videoDHash)
                                    withContext(Dispatchers.Main) {
                                        Toast.makeText(
                                            this@MainActivity,
                                            "⚠ Video tersimpan di HP & masuk antrean sinkronisasi server.",
                                            Toast.LENGTH_LONG
                                        ).show()
                                    }
                                }
                            }
                        }
                        pulseGalleryPreview()
                        uiHandler.postDelayed({ updateLastThumbnail() }, 350L)
                    } else {
                        Toast.makeText(this, "Gagal rekam video (kode ${event.error})", Toast.LENGTH_SHORT).show()
                    }
                }
            }
        }
    }

    private fun showTemplatePicker() {
        if (activeRecording != null) return
        val templates = WatermarkTemplate.entries
        val currentId = prefs.templateId

        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.WHITE)
            setPadding(dp(12), dp(8), dp(12), dp(8))
        }
        val scroll = android.widget.ScrollView(this).apply {
            setBackgroundColor(Color.WHITE)
            addView(root)
        }
        val dialog = AlertDialog.Builder(this)
            .setTitle("Template")
            .setView(scroll)
            .setPositiveButton("Edit Template") { _, _ ->
                showEditTemplateSheet()
            }
            .setNegativeButton("Tutup", null)
            .create()

        val previewBitmaps = mutableListOf<android.graphics.Bitmap>()
        dialog.setOnDismissListener {
            previewBitmaps.forEach { bmp ->
                if (!bmp.isRecycled) bmp.recycle()
            }
            previewBitmaps.clear()
        }

        val sampleData = WatermarkData(
            timestampMillis = System.currentTimeMillis(),
            ntpVerified = true,
            latitude = currentLocation?.latitude ?: -2.9761,
            longitude = currentLocation?.longitude ?: 104.7754,
            address = currentAddress.ifBlank { "Jl. Contoh No. 12, Palembang" },
            city = currentCity.ifBlank { "Palembang" },
            project = prefs.projectName.ifBlank { "PROYEK CONTOH" },
            employee = prefs.employeeName.ifBlank { "Petugas" },
            note = prefs.lastNote.ifBlank { "Contoh catatan lapangan" },
            statusTag = prefs.statusTag.ifBlank { "SESUDAH" },
            photoCode = "TM-SAMPLE",
            attendanceInTime = "08:00",
            attendanceOutTime = "17:00",
            attendanceDuration = "9 j 0 mnt",
            isLivePreview = false
        )
        val previewMap = currentMapBitmap ?: OsmTileFetcher.getCached()
        val previewLogo = if (prefs.showLogo && prefs.logoFile.exists()) ProofUtils.loadLogoBitmap(prefs.logoFile) else null

        var rowLayout: LinearLayout? = null
        templates.forEachIndexed { idx, tpl ->
            if (idx % 2 == 0) {
                rowLayout = LinearLayout(this).apply {
                    orientation = LinearLayout.HORIZONTAL
                    weightSum = 2f
                    val lp = LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT,
                        LinearLayout.LayoutParams.WRAP_CONTENT
                    )
                    lp.bottomMargin = dp(10)
                    layoutParams = lp
                }
                root.addView(rowLayout)
            }

            val selected = tpl.id == currentId
            val cell = LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                val lp = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
                if (idx % 2 == 0) lp.rightMargin = dp(5) else lp.leftMargin = dp(5)
                layoutParams = lp
            }

            val cardFrame = android.widget.FrameLayout(this).apply {
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    dp(112)
                )
                background = roundedBg(
                    "#334155",
                    8,
                    if (selected) "#0284C7" else "#CBD5E1",
                    if (selected) 2 else 1
                )
                clipToOutline = true
                setOnClickListener {
                    prefs.templateId = tpl.id
                    val isBuiltInMapTemplate = tpl == WatermarkTemplate.INSPECTION ||
                        tpl == WatermarkTemplate.LAPORAN_KUNJUNGAN ||
                        tpl == WatermarkTemplate.MAP_CAMERA
                    if (isBuiltInMapTemplate) {
                        if (!prefs.showMap) {
                            prefs.showMap = true
                            prefs.mapAutoEnabled = true
                        }
                        binding.watermarkOverlay.mapBitmap = currentMapBitmap ?: OsmTileFetcher.getCached()
                        val locNow = currentLocation
                        if (binding.watermarkOverlay.mapBitmap == null && locNow != null) {
                            lifecycleScope.launch(Dispatchers.IO) {
                                val tile = OsmTileFetcher.fetchMiniMap(locNow.latitude, locNow.longitude)
                                if (tile != null) {
                                    currentMapBitmap = tile
                                    withContext(Dispatchers.Main) {
                                        if (prefs.showMap) {
                                            binding.watermarkOverlay.mapBitmap = tile
                                            refreshOverlay()
                                        }
                                    }
                                }
                            }
                        }
                    } else if (prefs.mapAutoEnabled) {
                        prefs.showMap = false
                        prefs.mapAutoEnabled = false
                        binding.watermarkOverlay.mapBitmap = null
                    }
                    if (tpl == WatermarkTemplate.ABSENSI) {
                        activeTab = "attendance"
                        highlightMode("attendance")
                        showAttendancePanel(true)
                        binding.watermarkOverlay.mapBitmap = if (prefs.showMap) {
                            currentMapBitmap ?: OsmTileFetcher.getCached()
                        } else null
                    } else {
                        lastNonAttendanceTemplateId = tpl.id
                        if (activeTab == "attendance") {
                            activeTab = "photo"
                            showAttendancePanel(false)
                            highlightMode("photo")
                        }
                        binding.watermarkOverlay.mapBitmap = if (prefs.showMap || templateNeedsMap()) currentMapBitmap ?: OsmTileFetcher.getCached() else null
                    }
                    refreshOverlay()
                    dialog.dismiss()
                }
            }

            val previewBmp = try {
                val bmp = android.graphics.Bitmap.createBitmap(420, 280, android.graphics.Bitmap.Config.ARGB_8888)
                val c = android.graphics.Canvas(bmp)
                val bgPaint = android.graphics.Paint().apply {
                    shader = android.graphics.LinearGradient(
                        0f, 0f, 0f, 280f,
                        Color.parseColor("#64748B"),
                        Color.parseColor("#1E293B"),
                        android.graphics.Shader.TileMode.CLAMP
                    )
                }
                c.drawRect(0f, 0f, 420f, 280f, bgPaint)
                val tplData = if (tpl == WatermarkTemplate.ABSENSI) {
                    sampleData.copy(statusTag = "ABSEN MASUK")
                } else {
                    sampleData
                }
                WatermarkRenderer.draw(
                    canvas = c,
                    width = 420,
                    height = 280,
                    data = tplData,
                    prefs = prefs,
                    logoBitmap = if (previewLogo != null && !previewLogo.isRecycled) previewLogo else null,
                    mapBitmap = if (previewMap != null && !previewMap.isRecycled) previewMap else null,
                    templateOverride = tpl
                )
                previewBitmaps.add(bmp)
                bmp
            } catch (_: Throwable) {
                null
            }

            val ivPreview = android.widget.ImageView(this).apply {
                layoutParams = android.widget.FrameLayout.LayoutParams(
                    android.widget.FrameLayout.LayoutParams.MATCH_PARENT,
                    android.widget.FrameLayout.LayoutParams.MATCH_PARENT
                )
                scaleType = android.widget.ImageView.ScaleType.CENTER_CROP
                if (previewBmp != null) setImageBitmap(previewBmp)
            }
            cardFrame.addView(ivPreview)

            if (selected) {
                val btnEdit = TextView(this).apply {
                    text = "Sunting"
                    background = roundedBg("#0284C7", 12)
                    setTextColor(Color.WHITE)
                    textSize = 10f
                    setTypeface(null, android.graphics.Typeface.BOLD)
                    setPadding(dp(10), dp(4), dp(10), dp(4))
                    val blp = android.widget.FrameLayout.LayoutParams(
                        android.widget.FrameLayout.LayoutParams.WRAP_CONTENT,
                        android.widget.FrameLayout.LayoutParams.WRAP_CONTENT,
                        android.view.Gravity.TOP or android.view.Gravity.END
                    )
                    blp.topMargin = dp(6)
                    blp.rightMargin = dp(6)
                    layoutParams = blp
                    setOnClickListener {
                        dialog.dismiss()
                        showEditTemplateSheet()
                    }
                }
                cardFrame.addView(btnEdit)
            }

            val label = TextView(this).apply {
                text = tpl.displayName
                setTextColor(if (selected) Color.parseColor("#0284C7") else Color.parseColor("#1F2937"))
                textSize = 12f
                gravity = android.view.Gravity.CENTER
                maxLines = 1
                ellipsize = android.text.TextUtils.TruncateAt.END
                setTypeface(null, if (selected) android.graphics.Typeface.BOLD else android.graphics.Typeface.NORMAL)
                setPadding(0, dp(4), 0, 0)
            }

            cell.addView(cardFrame)
            cell.addView(label)
            rowLayout?.addView(cell)
        }
        dialog.show()
    }

    private fun dp(value: Int): Int =
        (value * resources.displayMetrics.density).toInt()

    private fun roundedBg(fillHex: String, radiusDp: Int, strokeHex: String? = null, strokeDp: Int = 1): android.graphics.drawable.GradientDrawable {
        return android.graphics.drawable.GradientDrawable().apply {
            setColor(Color.parseColor(fillHex))
            cornerRadius = dp(radiusDp).toFloat()
            if (strokeHex != null) setStroke(dp(strokeDp), Color.parseColor(strokeHex))
        }
    }

    private fun showEditTemplateSheet() {
        if (activeRecording != null) return
        val sheet = android.app.Dialog(this)
        sheet.requestWindowFeature(android.view.Window.FEATURE_NO_TITLE)
        sheet.window?.setBackgroundDrawable(android.graphics.drawable.ColorDrawable(Color.TRANSPARENT))

        val outer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.WHITE)
                cornerRadii = floatArrayOf(
                    dp(20).toFloat(), dp(20).toFloat(),
                    dp(20).toFloat(), dp(20).toFloat(),
                    0f, 0f, 0f, 0f
                )
            }
        }

        // Header: Edit template | Bagikan | X
        val header = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setPadding(dp(18), dp(14), dp(12), dp(12))
        }
        val tvTitle = TextView(this).apply {
            text = "Edit template"
            setTextColor(Color.parseColor("#111827"))
            textSize = 24f
            setTypeface(null, android.graphics.Typeface.BOLD)
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
        }
        val btnShare = TextView(this).apply {
            text = "↗ Bagikan"
            setTextColor(Color.parseColor("#374151"))
            textSize = 12.5f
            background = roundedBg("#F3F4F6", 16)
            setPadding(dp(12), dp(6), dp(12), dp(6))
            setOnClickListener {
                val summary = "Template TimeMarq: ${prefs.currentTemplate.displayName}\n" +
                    "Judul: ${prefs.statusTag.ifBlank { "-" }}\n" +
                    "Proyek: ${prefs.projectName.ifBlank { "-" }}\n" +
                    "Petugas: ${prefs.employeeName.ifBlank { "-" }}\n" +
                    "Catatan: ${prefs.lastNote.ifBlank { "-" }}"
                val send = Intent(Intent.ACTION_SEND).apply {
                    type = "text/plain"
                    putExtra(Intent.EXTRA_TEXT, summary)
                }
                startActivity(Intent.createChooser(send, "Bagikan Template"))
            }
        }
        val btnClose = TextView(this).apply {
            text = "✕"
            setTextColor(Color.parseColor("#374151"))
            textSize = 19f
            setPadding(dp(14), dp(4), dp(8), dp(4))
            setOnClickListener { sheet.dismiss() }
        }
        header.addView(tvTitle)
        header.addView(btnShare)
        header.addView(btnClose)
        outer.addView(header)

        outer.addView(View(this).apply {
            setBackgroundColor(Color.parseColor("#F1F5F9"))
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(1))
        })

        val listContainer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(16), dp(4), dp(16), dp(8))
        }
        val scroll = android.widget.ScrollView(this).apply {
            val maxH = (resources.displayMetrics.heightPixels * 0.56f).toInt()
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, maxH)
            addView(listContainer)
        }

        fun addDivider() {
            listContainer.addView(View(this).apply {
                setBackgroundColor(Color.parseColor("#F1F5F9"))
                layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(1))
            })
        }

        fun createToggle(checked: Boolean, onToggle: (Boolean) -> Unit): androidx.appcompat.widget.SwitchCompat {
            return androidx.appcompat.widget.SwitchCompat(this).apply {
                isChecked = checked
                setTrackResource(R.drawable.bg_switch_track)
                setThumbResource(R.drawable.bg_switch_thumb)
                showText = false
                setSwitchMinWidth(dp(48))
                setOnCheckedChangeListener { _, isNow ->
                    onToggle(isNow)
                    refreshOverlay()
                }
            }
        }

        fun addToggleRow(
            label: String,
            checked: Boolean,
            rightActionText: String? = null,
            rightActionBlue: Boolean = false,
            showRedDot: Boolean = false,
            onToggle: (Boolean) -> Unit,
            onRowAction: (() -> Unit)? = null
        ) {
            val row = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = android.view.Gravity.CENTER_VERTICAL
                setPadding(0, dp(13), 0, dp(13))
            }
            val sw = createToggle(checked, onToggle)
            val tv = TextView(this).apply {
                text = label
                setTextColor(if (checked) Color.parseColor("#111827") else Color.parseColor("#6B7280"))
                textSize = 16.5f
                maxLines = 1
                ellipsize = android.text.TextUtils.TruncateAt.END
                setPadding(dp(12), 0, dp(8), 0)
                layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
            }
            sw.setOnCheckedChangeListener { _, isNow ->
                onToggle(isNow)
                tv.setTextColor(if (isNow) Color.parseColor("#111827") else Color.parseColor("#6B7280"))
                refreshOverlay()
            }
            row.addView(sw)
            row.addView(tv)

            if (showRedDot) {
                val dot = View(this).apply {
                    background = roundedBg("#EF4444", 4)
                    layoutParams = LinearLayout.LayoutParams(dp(7), dp(7)).apply { rightMargin = dp(8) }
                }
                row.addView(dot)
            }
            if (rightActionText != null) {
                val action = TextView(this).apply {
                    text = rightActionText
                    setTextColor(if (rightActionBlue) Color.parseColor("#0284C7") else Color.parseColor("#9CA3AF"))
                    textSize = if (rightActionBlue) 15.5f else 20f
                    setTypeface(null, if (rightActionBlue) android.graphics.Typeface.BOLD else android.graphics.Typeface.NORMAL)
                    setPadding(dp(8), dp(4), dp(4), dp(4))
                    setOnClickListener { onRowAction?.invoke() }
                }
                row.addView(action)
            }
            if (onRowAction != null) {
                tv.setOnClickListener { onRowAction() }
            }
            listContainer.addView(row)
            addDivider()
        }

        // Rebuild rows easily when logo or text changes
        lateinit var rebuildRows: () -> Unit
        rebuildRows = {
            listContainer.removeAllViews()
            val hasLogo = prefs.logoFile.exists()
            val logoRow = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = android.view.Gravity.CENTER_VERTICAL
                setPadding(0, dp(10), 0, dp(10))
            }
            val logoSw = createToggle(prefs.showLogo && hasLogo) { on ->
                if (on && !hasLogo) {
                    showAddLogoDialog { rebuildRows() }
                } else {
                    prefs.showLogo = on
                    binding.watermarkOverlay.logoBitmap = if (on) ProofUtils.loadLogoBitmap(prefs.logoFile) else null
                    refreshOverlay()
                }
            }
            val logoTv = TextView(this).apply {
                text = "Logo"
                setTextColor(if (prefs.showLogo && hasLogo) Color.parseColor("#111827") else Color.parseColor("#6B7280"))
                textSize = 16.5f
                setPadding(dp(12), 0, dp(8), 0)
                layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
                setOnClickListener {
                    if (hasLogo) showLogoSettingsDialog { rebuildRows() } else showAddLogoDialog { rebuildRows() }
                }
            }
            logoRow.addView(logoSw)
            logoRow.addView(logoTv)
            if (hasLogo) {
                val thumbBmp = ProofUtils.loadLogoBitmap(prefs.logoFile)
                if (thumbBmp != null) {
                    val ivLogo = ImageView(this).apply {
                        setImageBitmap(thumbBmp)
                        scaleType = ImageView.ScaleType.CENTER_CROP
                        background = roundedBg("#F3F4F6", 16)
                        clipToOutline = true
                        layoutParams = LinearLayout.LayoutParams(dp(34), dp(34)).apply { rightMargin = dp(8) }
                        setOnClickListener { showLogoSettingsDialog { rebuildRows() } }
                    }
                    logoRow.addView(ivLogo)
                }
                logoRow.addView(TextView(this).apply {
                    text = "›"
                    setTextColor(Color.parseColor("#9CA3AF"))
                    textSize = 19f
                    setPadding(dp(4), dp(4), dp(4), dp(4))
                    setOnClickListener { showLogoSettingsDialog { rebuildRows() } }
                })
            } else {
                logoRow.addView(View(this).apply {
                    background = roundedBg("#EF4444", 4)
                    layoutParams = LinearLayout.LayoutParams(dp(7), dp(7)).apply { rightMargin = dp(8) }
                })
                logoRow.addView(TextView(this).apply {
                    text = "＋ Tambah"
                    setTextColor(Color.parseColor("#0284C7"))
                    textSize = 13.5f
                    setTypeface(null, android.graphics.Typeface.BOLD)
                    setPadding(dp(6), dp(4), dp(4), dp(4))
                    setOnClickListener { showAddLogoDialog { rebuildRows() } }
                })
            }
            listContainer.addView(logoRow)
            addDivider()

            val titleDisplay = prefs.projectName.ifBlank { "Kosong" }
            addToggleRow(
                label = "Judul / Proyek: $titleDisplay",
                checked = prefs.showTitle,
                rightActionText = "✎",
                onToggle = {
                    prefs.showTitle = it
                    if (!it) prefs.projectName = ""
                    refreshOverlay()
                },
                onRowAction = {
                    showQuickNoteDialog { rebuildRows() }
                }
            )

            if (prefs.statusTag.isBlank() && prefs.showStatusTag) prefs.showStatusTag = false
            addToggleRow(
                label = "Tag${if (prefs.statusTag.isNotBlank()) ": ${prefs.statusTag}" else ""}",
                checked = prefs.showStatusTag && prefs.statusTag.isNotBlank(),
                rightActionText = "›",
                onToggle = {
                    prefs.showStatusTag = it
                    if (!it) prefs.statusTag = ""
                    refreshOverlay()
                },
                onRowAction = {
                    showTagPicker()
                }
            )

            val liveTime = ProofUtils.formatDate(SntpTimeProvider.getCurrentTimeMillis()) + " " + ProofUtils.formatTime(SntpTimeProvider.getCurrentTimeMillis())
            addToggleRow(
                label = "Waktu: $liveTime",
                checked = prefs.showTime,
                rightActionText = "›",
                onToggle = {
                    prefs.showTime = it
                    prefs.showDate = it
                }
            )

            addToggleRow(
                label = "Alamat: ${currentAddress.take(28)}",
                checked = prefs.showAddress,
                rightActionText = "›",
                onToggle = { prefs.showAddress = it }
            )

            addToggleRow(
                label = "Koordinat",
                checked = prefs.showCoords,
                rightActionText = "›",
                onToggle = { prefs.showCoords = it }
            )

            addToggleRow(
                label = "Peta",
                checked = prefs.showMap,
                rightActionText = "›",
                onToggle = {
                    prefs.showMap = it
                    prefs.mapAutoEnabled = false
                    if (!it) binding.watermarkOverlay.mapBitmap = null
                    refreshOverlay()
                }
            )

            addToggleRow(
                label = "Ketinggian",
                checked = prefs.showAltitude,
                onToggle = { prefs.showAltitude = it }
            )

            addToggleRow(
                label = "Akurasi GPS",
                checked = prefs.showCompass,
                onToggle = { prefs.showCompass = it }
            )

            addToggleRow(
                label = "Kompas (arah mata angin)",
                checked = prefs.showDirectionCompass,
                onToggle = {
                    prefs.showDirectionCompass = it
                    if (it) startCompassUpdates() else stopCompassUpdates()
                    refreshOverlay()
                }
            )

            addToggleRow(
                label = if (prefs.lastNote.isNotBlank()) "Catatan: ${prefs.lastNote.take(22)}" else "Catatan",
                checked = prefs.showNote,
                rightActionText = "›",
                onToggle = {
                    prefs.showNote = it
                    if (!it) prefs.lastNote = ""
                    refreshOverlay()
                },
                onRowAction = { showNoteOnlyDialog { rebuildRows() } }
            )

            addToggleRow(
                label = "Kode Foto: verifikasi keaslian",
                checked = prefs.showPhotoCode,
                onToggle = {
                    prefs.showPhotoCode = it
                    prefs.showVerifiedBadge = it
                }
            )

            // "+ Tambahkan Catatan" action row
            val addNoteRow = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = android.view.Gravity.CENTER_VERTICAL
                setPadding(dp(2), dp(12), 0, dp(12))
                setOnClickListener { showNoteOnlyDialog { rebuildRows() } }
            }
            val plusBox = TextView(this).apply {
                text = "+"
                setTextColor(Color.parseColor("#0284C7"))
                textSize = 18f
                gravity = android.view.Gravity.CENTER
                background = roundedBg("#E0F2FE", 8)
                layoutParams = LinearLayout.LayoutParams(dp(34), dp(34))
            }
            val plusLabel = TextView(this).apply {
                text = "Tambahkan Catatan"
                setTextColor(Color.parseColor("#0284C7"))
                textSize = 16f
                setTypeface(null, android.graphics.Typeface.BOLD)
                setPadding(dp(12), 0, 0, 0)
            }
            addNoteRow.addView(plusBox)
            addNoteRow.addView(plusLabel)
            listContainer.addView(addNoteRow)
        }
        rebuildRows()
        outer.addView(scroll)

        // Bottom bar: Warna | Selesai
        val bottomBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setPadding(dp(16), dp(10), dp(16), dp(14))
            setBackgroundColor(Color.WHITE)
        }
        val btnColor = TextView(this).apply {
            text = "Warna"
            setTextColor(Color.parseColor("#374151"))
            textSize = 16f
            gravity = android.view.Gravity.CENTER
            background = roundedBg("#FFFFFF", 10, "#E5E7EB", 1)
            setPadding(dp(22), dp(12), dp(22), dp(12))
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, LinearLayout.LayoutParams.WRAP_CONTENT).apply {
                rightMargin = dp(10)
            }
            setOnClickListener { showAccentColorPicker() }
        }
        val btnDone = TextView(this).apply {
            text = "Selesai"
            setTextColor(Color.WHITE)
            textSize = 16f
            setTypeface(null, android.graphics.Typeface.BOLD)
            gravity = android.view.Gravity.CENTER
            background = roundedBg("#1A73E8", 10)
            setPadding(dp(22), dp(12), dp(22), dp(12))
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
            setOnClickListener {
                refreshOverlay()
                sheet.dismiss()
            }
        }
        bottomBar.addView(btnColor)
        bottomBar.addView(btnDone)
        outer.addView(bottomBar)

        sheet.setContentView(outer)
        val screenH = resources.displayMetrics.heightPixels
        val sheetH = (screenH * 0.64f).toInt()
        sheet.window?.let { win ->
            win.clearFlags(android.view.WindowManager.LayoutParams.FLAG_DIM_BEHIND)
            win.setDimAmount(0f)
            win.setLayout(android.view.ViewGroup.LayoutParams.MATCH_PARENT, sheetH)
            win.setGravity(android.view.Gravity.BOTTOM)
        }
        // Shift watermark overlay cleanly UP above the sheet for live preview (like Timemark)
        watermarkEditBox?.visibility = View.GONE
        binding.watermarkOverlay.post {
            val loc = IntArray(2)
            binding.watermarkOverlay.getLocationOnScreen(loc)
            val overlayBottomOnScreen = loc[1] + binding.watermarkOverlay.height
            val targetBottomOnScreen = screenH - sheetH - dp(8)
            val shiftY = (targetBottomOnScreen - overlayBottomOnScreen).toFloat().coerceAtMost(0f)
            binding.watermarkOverlay.animate().translationY(shiftY).setDuration(180).start()
        }
        sheet.setOnDismissListener {
            binding.watermarkOverlay.animate().translationY(0f).setDuration(180).start()
            watermarkEditBox?.visibility = View.VISIBLE
        }
        sheet.show()
    }

    private fun showAccentColorPicker() {
        val swatches = listOf(
            "Kuning" to "#F5A623",
            "Biru" to "#1A73E8",
            "Hijau" to "#10B981",
            "Merah" to "#EF4444",
            "Oranye" to "#F97316",
            "Abu Gelap" to "#334155"
        )
        val container = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.WHITE)
            setPadding(dp(18), dp(12), dp(18), dp(12))
        }
        val dlg = AlertDialog.Builder(this)
            .setTitle("Pilih Warna Template")
            .setView(container)
            .setNegativeButton("Tutup", null)
            .create()

        swatches.forEach { (label, hex) ->
            val row = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = android.view.Gravity.CENTER_VERTICAL
                setPadding(dp(8), dp(10), dp(8), dp(10))
                setOnClickListener {
                    prefs.accentColor = Color.parseColor(hex)
                    refreshOverlay()
                    dlg.dismiss()
                }
            }
            row.addView(View(this).apply {
                background = roundedBg(hex, 12)
                layoutParams = LinearLayout.LayoutParams(dp(24), dp(24)).apply { rightMargin = dp(12) }
            })
            row.addView(TextView(this).apply {
                text = label
                setTextColor(Color.parseColor("#111827"))
                textSize = 15f
            })
            container.addView(row)
        }
        dlg.show()
    }

    private fun showLogoSettingsDialog(onLogoChanged: () -> Unit) {
        val origAccent = prefs.accentColor
        val origPos = prefs.logoPosition
        val origCrop = prefs.logoCropMode
        val origScale = prefs.logoScale
        val origAlpha = prefs.logoAlpha
        val origStroke = prefs.logoStroke
        val origRounded = prefs.logoRounded
        var saved = false
        val dlg = android.app.Dialog(this, android.R.style.Theme_Light_NoTitleBar_Fullscreen)
        dlg.setOnDismissListener {
            if (!saved) {
                prefs.accentColor = origAccent
                prefs.logoPosition = origPos
                prefs.logoCropMode = origCrop
                prefs.logoScale = origScale
                prefs.logoAlpha = origAlpha
                prefs.logoStroke = origStroke
                prefs.logoRounded = origRounded
                refreshOverlay()
            }
        }
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#6B7280"))
        }

        // Top white bar: < | Pratinjau | Simpan
        val topBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setBackgroundColor(Color.WHITE)
            setPadding(dp(12), dp(12), dp(14), dp(12))
        }
        val btnBack = TextView(this).apply {
            text = "‹"
            setTextColor(Color.parseColor("#111827"))
            textSize = 30f
            setPadding(dp(8), 0, dp(16), 0)
            setOnClickListener { dlg.dismiss() }
        }
        val tvHeader = TextView(this).apply {
            text = "Pratinjau"
            setTextColor(Color.parseColor("#111827"))
            textSize = 18f
            setTypeface(null, android.graphics.Typeface.BOLD)
            gravity = android.view.Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
        }
        val btnSave = TextView(this).apply {
            text = "Simpan"
            setTextColor(Color.WHITE)
            textSize = 14f
            setTypeface(null, android.graphics.Typeface.BOLD)
            background = roundedBg("#1A73E8", 8)
            setPadding(dp(20), dp(8), dp(20), dp(8))
            setOnClickListener {
                saved = true
                refreshOverlay()
                onLogoChanged()
                dlg.dismiss()
            }
        }
        topBar.addView(btnBack)
        topBar.addView(tvHeader)
        topBar.addView(btnSave)
        root.addView(topBar)

        // Live preview area matching screenshot (logo above clock + vertical accent bar + address)
        val previewWrap = android.widget.FrameLayout(this).apply {
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f)
            setBackgroundColor(Color.parseColor("#736F5E"))
        }
        val previewStack = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = android.view.Gravity.START
            setPadding(dp(18), dp(18), dp(18), dp(20))
            layoutParams = android.widget.FrameLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT,
                android.view.Gravity.BOTTOM
            )
        }
        val ivPreview = ImageView(this).apply {
            setImageBitmap(ProofUtils.loadLogoBitmap(prefs.logoFile))
            scaleType = ImageView.ScaleType.FIT_CENTER
            layoutParams = LinearLayout.LayoutParams(dp(64), dp(64)).apply { bottomMargin = dp(10) }
        }
        val ivSidePreview = ImageView(this).apply {
            setImageBitmap(ProofUtils.loadLogoBitmap(prefs.logoFile))
            scaleType = ImageView.ScaleType.FIT_CENTER
            layoutParams = LinearLayout.LayoutParams(dp(50), dp(50)).apply { rightMargin = dp(10) }
            visibility = View.GONE
        }
        val ivCornerPreview = ImageView(this).apply {
            setImageBitmap(ProofUtils.loadLogoBitmap(prefs.logoFile))
            scaleType = ImageView.ScaleType.FIT_CENTER
            layoutParams = android.widget.FrameLayout.LayoutParams(dp(56), dp(56), android.view.Gravity.TOP or android.view.Gravity.END).apply {
                topMargin = dp(16)
                rightMargin = dp(16)
            }
        }
        val clockRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setPadding(0, 0, 0, dp(8))
        }
        val tvClock = TextView(this).apply {
            text = ProofUtils.formatTime(SntpTimeProvider.getCurrentTimeMillis())
            setTextColor(Color.WHITE)
            textSize = 26f
            setTypeface(null, android.graphics.Typeface.BOLD)
            setShadowLayer(4f, 0f, 1f, Color.argb(140, 0, 0, 0))
        }
        val accentBar = View(this).apply {
            layoutParams = LinearLayout.LayoutParams(dp(3), dp(34)).apply {
                leftMargin = dp(10)
                rightMargin = dp(10)
            }
        }
        val dateCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }
        dateCol.addView(TextView(this).apply {
            text = ProofUtils.formatDate(SntpTimeProvider.getCurrentTimeMillis())
            setTextColor(Color.WHITE)
            textSize = 12f
        })
        dateCol.addView(TextView(this).apply {
            text = ProofUtils.formatDay(SntpTimeProvider.getCurrentTimeMillis())
            setTextColor(Color.WHITE)
            textSize = 12f
        })
        clockRow.addView(ivSidePreview)
        clockRow.addView(tvClock)
        clockRow.addView(accentBar)
        clockRow.addView(dateCol)

        val tvAddrPreview = TextView(this).apply {
            text = currentAddress.ifBlank { "Jl. Contoh Alamat No. 1, Kota Palembang" }
            setTextColor(Color.WHITE)
            textSize = 14f
            setShadowLayer(4f, 0f, 1f, Color.argb(140, 0, 0, 0))
        }
        previewStack.addView(ivPreview)
        previewStack.addView(clockRow)
        previewStack.addView(tvAddrPreview)
        previewWrap.addView(previewStack)
        previewWrap.addView(ivCornerPreview)
        root.addView(previewWrap)

        // Optional inline slider panel (for Ukuran & Transparansi)
        val sliderPanel = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setBackgroundColor(Color.parseColor("#F8FAFC"))
            setPadding(dp(20), dp(12), dp(20), dp(12))
            visibility = View.GONE
        }
        val tvSliderLabel = TextView(this).apply {
            textSize = 13f
            setTextColor(Color.parseColor("#111827"))
            setTypeface(null, android.graphics.Typeface.BOLD)
            layoutParams = LinearLayout.LayoutParams(dp(96), LinearLayout.LayoutParams.WRAP_CONTENT)
        }
        val seekSlider = android.widget.SeekBar(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
        }
        val tvSliderVal = TextView(this).apply {
            textSize = 13f
            setTextColor(Color.parseColor("#1A73E8"))
            setTypeface(null, android.graphics.Typeface.BOLD)
            gravity = android.view.Gravity.END
            layoutParams = LinearLayout.LayoutParams(dp(48), LinearLayout.LayoutParams.WRAP_CONTENT)
        }
        sliderPanel.addView(tvSliderLabel)
        sliderPanel.addView(seekSlider)
        sliderPanel.addView(tvSliderVal)
        root.addView(sliderPanel)

        // Bottom white sheet matching screenshot: Warna Merek + Pengaturan Logo 4-col grid
        val bottomSheet = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.WHITE)
                cornerRadii = floatArrayOf(
                    dp(20).toFloat(), dp(20).toFloat(),
                    dp(20).toFloat(), dp(20).toFloat(),
                    0f, 0f, 0f, 0f
                )
            }
            setPadding(dp(20), dp(18), dp(20), dp(22))
        }

        // Warna Merek
        bottomSheet.addView(TextView(this).apply {
            text = "Warna Merek"
            setTextColor(Color.parseColor("#111827"))
            textSize = 17f
            setTypeface(null, android.graphics.Typeface.BOLD)
            setPadding(0, 0, 0, dp(12))
        })
        val swatchRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setPadding(0, 0, 0, dp(18))
        }
        val brandColors = intArrayOf(
            Color.parseColor("#F5B700"),
            Color.parseColor("#F8ECEC"),
            Color.parseColor("#18181B"),
            Color.parseColor("#334155"),
            Color.parseColor("#1A73E8"),
            Color.parseColor("#DC2626")
        )
        val swatchViews = mutableListOf<TextView>()

        fun updateSwatchUi() {
            swatchViews.forEachIndexed { idx, tv ->
                val c = brandColors[idx]
                val selected = c == prefs.accentColor
                tv.text = if (selected) "✓" else ""
                tv.setTextColor(if (c == Color.parseColor("#F8ECEC")) Color.parseColor("#111827") else Color.WHITE)
                tv.background = android.graphics.drawable.GradientDrawable().apply {
                    shape = android.graphics.drawable.GradientDrawable.OVAL
                    setColor(c)
                    if (selected) setStroke(dp(2), Color.parseColor("#1A73E8"))
                    else if (c == Color.parseColor("#F8ECEC")) setStroke(dp(1), Color.parseColor("#E5E7EB"))
                }
            }
            accentBar.setBackgroundColor(prefs.accentColor)
        }

        val tvPosLabel = TextView(this)
        val tvCropLabel = TextView(this)
        val tvStrokeLabel = TextView(this)
        val tvStrokeIcon = TextView(this)
        val tvRoundLabel = TextView(this)
        val tvRoundIcon = TextView(this)
        val tvBgIcon = TextView(this)
        val tvBgLabel = TextView(this)

        fun updatePreviewUi() {
            val logoBmp = ProofUtils.loadLogoBitmap(prefs.logoFile)
            ivPreview.setImageBitmap(logoBmp)
            ivSidePreview.setImageBitmap(logoBmp)
            ivCornerPreview.setImageBitmap(logoBmp)
            val szPx = dp((56 * prefs.logoScale).toInt().coerceIn(32, 112))
            val radiusPx = when {
                prefs.logoCropMode == 2 -> szPx / 2f
                prefs.logoRounded -> szPx * 0.16f
                else -> 0f
            }
            val bgShape = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.TRANSPARENT)
                cornerRadius = radiusPx
                if (prefs.logoStroke) setStroke(dp(2), Color.WHITE)
            }
            ivPreview.visibility = if (prefs.logoPosition == 0) View.VISIBLE else View.GONE
            ivCornerPreview.visibility = if (prefs.logoPosition == 1) View.VISIBLE else View.GONE
            ivSidePreview.visibility = if (prefs.logoPosition == 2) View.VISIBLE else View.GONE
            val targetView = when (prefs.logoPosition) {
                1 -> ivCornerPreview
                2 -> ivSidePreview
                else -> ivPreview
            }
            targetView.alpha = prefs.logoAlpha / 255f
            targetView.background = bgShape
            targetView.clipToOutline = radiusPx > 0f
            targetView.layoutParams = targetView.layoutParams.apply {
                width = szPx
                height = szPx
            }
            targetView.requestLayout()

            val posName = when (prefs.logoPosition) {
                1 -> "Kanan Atas"
                2 -> "Samping"
                else -> "Atas Jam"
            }
            tvPosLabel.text = "Posisi\n($posName)"
            val cropName = when (prefs.logoCropMode) {
                2 -> "Bulat"
                1 -> "1:1"
                else -> "Asli"
            }
            tvCropLabel.text = "Pangkas\n($cropName)"

            val blue = Color.parseColor("#1A73E8")
            val dark = Color.parseColor("#1F2937")
            val muted = Color.parseColor("#374151")
            tvStrokeIcon.setTextColor(if (prefs.logoStroke) blue else dark)
            tvStrokeLabel.setTextColor(if (prefs.logoStroke) blue else muted)
            tvRoundIcon.setTextColor(if (prefs.logoRounded) blue else dark)
            tvRoundLabel.setTextColor(if (prefs.logoRounded) blue else muted)
            tvRoundIcon.background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.TRANSPARENT)
                cornerRadius = dp(6).toFloat()
                setStroke(dp(2), if (prefs.logoRounded) blue else dark)
            }
            tvStrokeIcon.background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.TRANSPARENT)
                cornerRadius = dp(2).toFloat()
                if (prefs.logoStroke) setStroke(dp(2), blue)
            }
            updateSwatchUi()
        }

        brandColors.forEach { colorVal ->
            val sw = TextView(this).apply {
                gravity = android.view.Gravity.CENTER
                textSize = 18f
                setTypeface(null, android.graphics.Typeface.BOLD)
                layoutParams = LinearLayout.LayoutParams(dp(40), dp(40)).apply { rightMargin = dp(12) }
                setOnClickListener {
                    prefs.accentColor = colorVal
                    updateSwatchUi()
                    refreshOverlay()
                }
            }
            swatchViews.add(sw)
            swatchRow.addView(sw)
        }
        bottomSheet.addView(swatchRow)

        // Pengaturan Logo
        bottomSheet.addView(TextView(this).apply {
            text = "Pengaturan Logo"
            setTextColor(Color.parseColor("#111827"))
            textSize = 17f
            setTypeface(null, android.graphics.Typeface.BOLD)
            setPadding(0, 0, 0, dp(14))
        })

        fun makeGridCell(iconView: View, labelView: TextView, onClick: () -> Unit): LinearLayout {
            return LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                gravity = android.view.Gravity.CENTER_HORIZONTAL
                layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
                setPadding(dp(4), dp(8), dp(4), dp(12))
                setOnClickListener { onClick() }
                addView(iconView)
                labelView.apply {
                    textSize = 12f
                    setTextColor(Color.parseColor("#374151"))
                    gravity = android.view.Gravity.CENTER
                    setPadding(0, dp(6), 0, 0)
                }
                addView(labelView)
            }
        }

        fun iconTv(sym: String, size: Float = 22f): TextView = TextView(this).apply {
            text = sym
            textSize = size
            setTextColor(Color.parseColor("#1F2937"))
            gravity = android.view.Gravity.CENTER
            setPadding(dp(6), dp(2), dp(6), dp(2))
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(32))
        }

        var activeSliderMode = ""
        fun toggleSlider(mode: String) {
            if (sliderPanel.visibility == View.VISIBLE && activeSliderMode == mode) {
                sliderPanel.visibility = View.GONE
                activeSliderMode = ""
                return
            }
            activeSliderMode = mode
            sliderPanel.visibility = View.VISIBLE
            seekSlider.setOnSeekBarChangeListener(null)
            if (mode == "size") {
                tvSliderLabel.text = "Ukuran"
                seekSlider.max = 150 // 50%..200%
                val cur = ((prefs.logoScale * 100).toInt() - 50).coerceIn(0, 150)
                seekSlider.progress = cur
                tvSliderVal.text = "${cur + 50}%"
                seekSlider.setOnSeekBarChangeListener(object : android.widget.SeekBar.OnSeekBarChangeListener {
                    override fun onProgressChanged(sb: android.widget.SeekBar?, p: Int, fromUser: Boolean) {
                        val pct = p + 50
                        prefs.logoScale = pct / 100f
                        tvSliderVal.text = "$pct%"
                        updatePreviewUi()
                    }
                    override fun onStartTrackingTouch(sb: android.widget.SeekBar?) {}
                    override fun onStopTrackingTouch(sb: android.widget.SeekBar?) { refreshOverlay() }
                })
            } else {
                tvSliderLabel.text = "Transparansi"
                seekSlider.max = 80 // 20%..100%
                val cur = (((prefs.logoAlpha * 100f) / 255f).toInt() - 20).coerceIn(0, 80)
                seekSlider.progress = cur
                tvSliderVal.text = "${cur + 20}%"
                seekSlider.setOnSeekBarChangeListener(object : android.widget.SeekBar.OnSeekBarChangeListener {
                    override fun onProgressChanged(sb: android.widget.SeekBar?, p: Int, fromUser: Boolean) {
                        val pct = p + 20
                        prefs.logoAlpha = ((pct / 100f) * 255f).toInt().coerceIn(50, 255)
                        tvSliderVal.text = "$pct%"
                        updatePreviewUi()
                    }
                    override fun onStartTrackingTouch(sb: android.widget.SeekBar?) {}
                    override fun onStopTrackingTouch(sb: android.widget.SeekBar?) { refreshOverlay() }
                })
            }
        }

        val row1 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row1.addView(makeGridCell(iconTv("⧉"), tvPosLabel) {
            prefs.logoPosition = (prefs.logoPosition + 1) % 3
            updatePreviewUi()
            refreshOverlay()
        })
        row1.addView(makeGridCell(iconTv("⤢"), TextView(this).apply { text = "Ukuran" }) {
            toggleSlider("size")
        })
        row1.addView(makeGridCell(iconTv("◐"), TextView(this).apply { text = "Transparansi" }) {
            toggleSlider("alpha")
        })
        row1.addView(makeGridCell(iconTv("✂"), tvCropLabel) {
            prefs.logoCropMode = (prefs.logoCropMode + 1) % 3
            updatePreviewUi()
            refreshOverlay()
        })

        val row2 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        tvStrokeIcon.apply {
            text = "logo"
            textSize = 12f
            setTypeface(null, android.graphics.Typeface.BOLD)
            gravity = android.view.Gravity.CENTER
            setPadding(dp(8), dp(2), dp(8), dp(2))
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(30))
        }
        tvStrokeLabel.text = "Garis tepi"
        tvRoundIcon.apply {
            text = "logo"
            textSize = 12f
            setTypeface(null, android.graphics.Typeface.BOLD)
            gravity = android.view.Gravity.CENTER
            setPadding(dp(8), dp(2), dp(8), dp(2))
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(30))
        }
        tvRoundLabel.text = "Sudut Bulat"
        tvBgIcon.apply {
            text = "✦"
            textSize = 21f
            setTextColor(Color.parseColor("#1F2937"))
            gravity = android.view.Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(30))
        }
        tvBgLabel.text = "Hapus latar\nbelakang"

        row2.addView(makeGridCell(tvStrokeIcon, tvStrokeLabel) {
            prefs.logoStroke = !prefs.logoStroke
            updatePreviewUi()
            refreshOverlay()
        })
        row2.addView(makeGridCell(tvRoundIcon, tvRoundLabel) {
            prefs.logoRounded = !prefs.logoRounded
            updatePreviewUi()
            refreshOverlay()
        })
        row2.addView(makeGridCell(tvBgIcon, tvBgLabel) {
            tvBgLabel.text = "Memproses..."
            lifecycleScope.launch(Dispatchers.IO) {
                val ok = ProofUtils.removeLogoBackground(prefs.logoFile)
                withContext(Dispatchers.Main) {
                    tvBgLabel.text = "Hapus latar\nbelakang"
                    if (ok) {
                        updatePreviewUi()
                        refreshOverlay()
                        Toast.makeText(this@MainActivity, "Latar belakang logo dihapus", Toast.LENGTH_SHORT).show()
                    } else {
                        Toast.makeText(this@MainActivity, "Gagal memproses latar belakang logo", Toast.LENGTH_SHORT).show()
                    }
                }
            }
        })
        row2.addView(makeGridCell(iconTv("↺"), TextView(this).apply { text = "Ganti\nLogo" }) {
            dlg.dismiss()
            showAddLogoDialog(onLogoChanged)
        })

        bottomSheet.addView(row1)
        bottomSheet.addView(row2)
        root.addView(bottomSheet)

        updatePreviewUi()
        dlg.setContentView(root)
        dlg.show()
    }

    private fun showAddLogoDialog(onLogoChanged: () -> Unit) {
        val dlg = android.app.Dialog(this, android.R.style.Theme_Light_NoTitleBar_Fullscreen)
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#F5F6F8"))
            setPadding(dp(20), dp(16), dp(20), dp(20))
        }

        val btnBack = TextView(this).apply {
            text = "‹"
            setTextColor(Color.parseColor("#1F2937"))
            textSize = 30f
            setPadding(0, 0, dp(20), dp(16))
            setOnClickListener { dlg.dismiss() }
        }
        root.addView(btnBack)

        root.addView(TextView(this).apply {
            text = "Tambahkan logo"
            setTextColor(Color.parseColor("#1F2937"))
            textSize = 26f
            setTypeface(null, android.graphics.Typeface.BOLD)
            setPadding(0, dp(10), 0, dp(6))
        })
        root.addView(TextView(this).apply {
            text = "Buat foto Anda terlihat lebih profesional"
            setTextColor(Color.parseColor("#6B7280"))
            textSize = 14.5f
            setPadding(0, 0, 0, dp(24))
        })

        fun addOptionCard(iconText: String, iconBgHex: String, title: String, onClick: () -> Unit) {
            val card = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = android.view.Gravity.CENTER_VERTICAL
                background = roundedBg("#FFFFFF", 14)
                setPadding(dp(16), dp(18), dp(16), dp(18))
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply { bottomMargin = dp(14) }
                setOnClickListener { onClick() }
            }
            val iconBox = TextView(this).apply {
                text = iconText
                setTextColor(Color.WHITE)
                textSize = 18f
                gravity = android.view.Gravity.CENTER
                background = roundedBg(iconBgHex, 10)
                layoutParams = LinearLayout.LayoutParams(dp(42), dp(42))
            }
            val tvLabel = TextView(this).apply {
                text = title
                setTextColor(Color.parseColor("#374151"))
                textSize = 16f
                setTypeface(null, android.graphics.Typeface.BOLD)
                setPadding(dp(14), 0, dp(8), 0)
                layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
            }
            val arrow = TextView(this).apply {
                text = "›"
                setTextColor(Color.parseColor("#9CA3AF"))
                textSize = 22f
            }
            card.addView(iconBox)
            card.addView(tvLabel)
            card.addView(arrow)
            root.addView(card)
        }

        // Only the 2 requested options: Pilih dari album & Cari dari Web
        addOptionCard("▣", "#0EA5E9", "Pilih dari album") {
            onLogoUpdatedCallback = {
                onLogoChanged()
                dlg.dismiss()
            }
            isLaunchingInternalOrShare = true
            logoPickerLauncher.launch("image/*")
        }
        addOptionCard("⌕", "#F59E0B", "Cari dari Web") {
            showWebLogoDialog {
                onLogoChanged()
                dlg.dismiss()
            }
        }

        if (prefs.logoFile.exists()) {
            val btnRemove = TextView(this).apply {
                text = "Hapus logo saat ini"
                setTextColor(Color.parseColor("#DC2626"))
                textSize = 14f
                gravity = android.view.Gravity.CENTER
                setPadding(0, dp(16), 0, dp(8))
                setOnClickListener {
                    prefs.logoFile.delete()
                    prefs.showLogo = false
                    ProofUtils.clearLogoCache()
                    binding.watermarkOverlay.logoBitmap = null
                    refreshOverlay()
                    onLogoChanged()
                    dlg.dismiss()
                    Toast.makeText(this@MainActivity, "Logo dihapus", Toast.LENGTH_SHORT).show()
                }
            }
            root.addView(btnRemove)
        }

        dlg.setContentView(root)
        dlg.show()
    }

    private fun showWebLogoDialog(onSaved: () -> Unit) {
        val box = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(18), dp(10), dp(18), dp(4))
        }
        val etInput = EditText(this).apply {
            hint = "Tempel URL gambar (.png/.jpg) atau kata kunci"
            setTextColor(Color.parseColor("#111827"))
            setHintTextColor(Color.parseColor("#94A3B8"))
        }
        box.addView(etInput)

        AlertDialog.Builder(this)
            .setTitle("Cari Logo dari Web")
            .setMessage("Tempel link langsung gambar untuk langsung dipasang, atau ketik nama brand untuk mencari di browser.")
            .setView(box)
            .setPositiveButton("Unduh URL") { _, _ ->
                val raw = etInput.text.toString().trim()
                if (!raw.startsWith("http://") && !raw.startsWith("https://")) {
                    val query = java.net.URLEncoder.encode("$raw logo png", "UTF-8")
                    startActivity(Intent(Intent.ACTION_VIEW, Uri.parse("https://www.google.com/search?tbm=isch&q=$query")))
                    return@setPositiveButton
                }
                lifecycleScope.launch(Dispatchers.IO) {
                    try {
                        val conn = (java.net.URL(raw).openConnection() as java.net.HttpURLConnection).apply {
                            connectTimeout = 8000
                            readTimeout = 10000
                            instanceFollowRedirects = true
                        }
                        val bytes = conn.inputStream.use { it.readBytes() }
                        conn.disconnect()
                        val bounds = BitmapFactory.Options().apply { inJustDecodeBounds = true }
                        BitmapFactory.decodeByteArray(bytes, 0, bytes.size, bounds)
                        val opts = BitmapFactory.Options().apply {
                            inSampleSize = ProofUtils.calculateInSampleSize(bounds.outWidth, bounds.outHeight, 256)
                        }
                        val bmp = BitmapFactory.decodeByteArray(bytes, 0, bytes.size, opts)
                        val ok = bmp != null && ProofUtils.saveResizedLogo(bmp, prefs.logoFile, 256)
                        bmp?.recycle()
                        withContext(Dispatchers.Main) {
                            if (ok) {
                                prefs.showLogo = true
                                binding.watermarkOverlay.logoBitmap = ProofUtils.loadLogoBitmap(prefs.logoFile)
                                refreshOverlay()
                                onSaved()
                                Toast.makeText(this@MainActivity, "Logo dari web berhasil dipasang!", Toast.LENGTH_SHORT).show()
                            } else {
                                Toast.makeText(this@MainActivity, "URL bukan gambar yang valid", Toast.LENGTH_SHORT).show()
                            }
                        }
                    } catch (e: Exception) {
                        withContext(Dispatchers.Main) {
                            Toast.makeText(this@MainActivity, "Gagal mengunduh logo: ${e.message}", Toast.LENGTH_SHORT).show()
                        }
                    }
                }
            }
            .setNeutralButton("Cari di Google") { _, _ ->
                val q = etInput.text.toString().trim().ifBlank { "logo company" }
                val encoded = java.net.URLEncoder.encode("$q png", "UTF-8")
                startActivity(Intent(Intent.ACTION_VIEW, Uri.parse("https://www.google.com/search?tbm=isch&q=$encoded")))
            }
            .setNegativeButton("Batal", null)
            .show()
    }

    private fun showNoteOnlyDialog(onSaved: (() -> Unit)? = null) {
        val layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(48, 24, 48, 8)
        }
        val etNote = EditText(this).apply {
            hint = "Keterangan / catatan kerja"
            setTextColor(Color.parseColor("#111827"))
            setHintTextColor(Color.parseColor("#94A3B8"))
            setText(prefs.lastNote)
        }
        layout.addView(etNote)
        AlertDialog.Builder(this, R.style.TimeMarqDialogTheme)
            .setTitle("Catatan")
            .setView(layout)
            .setPositiveButton("Simpan") { _, _ ->
                val txt = etNote.text.toString().trim()
                prefs.lastNote = txt
                prefs.showNote = txt.isNotBlank()
                refreshOverlay()
                onSaved?.invoke()
            }
            .setNeutralButton("Hapus") { _, _ ->
                prefs.lastNote = ""
                prefs.showNote = false
                refreshOverlay()
                onSaved?.invoke()
            }
            .setNegativeButton("Batal", null)
            .show()
    }

    private fun showQuickNoteDialog(onSaved: (() -> Unit)? = null) {
        val layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(48, 24, 48, 8)
        }
        val etProject = EditText(this).apply {
            hint = "Nama Proyek / Outlet"
            setTextColor(Color.parseColor("#111827"))
            setHintTextColor(Color.parseColor("#94A3B8"))
            setText(prefs.projectName)
        }
        val etEmployee = EditText(this).apply {
            hint = "Nama Petugas / Pelaksana"
            setTextColor(Color.parseColor("#111827"))
            setHintTextColor(Color.parseColor("#94A3B8"))
            setText(prefs.employeeName)
        }
        val etTag = EditText(this).apply {
            hint = "Status / Tag (mis: PATROLI, SELESAI, VISIT)"
            setTextColor(Color.parseColor("#111827"))
            setHintTextColor(Color.parseColor("#94A3B8"))
            setText(prefs.statusTag)
        }
        val etNote = EditText(this).apply {
            hint = "Catatan lapangan (mis: Pengecekan AC unit 2)"
            setTextColor(Color.parseColor("#111827"))
            setHintTextColor(Color.parseColor("#94A3B8"))
            setText(prefs.lastNote)
        }
        layout.addView(etProject)
        layout.addView(etEmployee)
        layout.addView(etTag)
        layout.addView(etNote)

        AlertDialog.Builder(this, R.style.TimeMarqDialogTheme)
            .setTitle("Sunting Template & Catatan")
            .setView(layout)
            .setPositiveButton("Simpan") { _, _ ->
                prefs.projectName = etProject.text.toString().trim()
                prefs.employeeName = etEmployee.text.toString().trim()
                prefs.statusTag = etTag.text.toString().trim().uppercase(Locale.US)
                prefs.lastNote = etNote.text.toString().trim()
                refreshOverlay()
                onSaved?.invoke()
            }
            .setNegativeButton("Batal", null)
            .show()
    }

    private fun showTagPicker() {
        val tags = arrayOf("CHECK-IN", "CHECK-OUT", "SEBELUM", "PROSES", "SESUDAH", "(Tanpa Tag)")
        val container = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#161A22"))
            setPadding(24, 12, 24, 12)
        }
        val dialog = AlertDialog.Builder(this, R.style.TimeMarqDialogTheme)
            .setTitle("Pilih Status / Tag")
            .setView(container)
            .setNegativeButton("Tutup", null)
            .create()
        tags.forEachIndexed { which, label ->
            val tv = TextView(this).apply {
                text = label
                setTextColor(Color.parseColor("#F8FAFC"))
                textSize = 15f
                setPadding(28, 22, 28, 22)
                setOnClickListener {
                    prefs.statusTag = if (which == tags.lastIndex) "" else label
                    updateTopButtons()
                    refreshOverlay()
                    dialog.dismiss()
                }
            }
            container.addView(tv)
        }
        dialog.show()
    }

    private fun showAttendancePanel(show: Boolean) {
        binding.attendancePanel.visibility = if (show) View.VISIBLE else View.GONE
        binding.shutterRow.visibility = if (show) View.GONE else View.VISIBLE
    }

    private fun updateAttendanceButtonState() {
        lifecycleScope.launch(Dispatchers.IO) {
            val todayKey = java.text.SimpleDateFormat("yyyyMMdd", Locale.US).format(java.util.Date())
            val todayAttendance = db.getAllRecords().filter {
                val day = java.text.SimpleDateFormat("yyyyMMdd", Locale.US).format(java.util.Date(it.capturedAtMillis))
                day == todayKey && it.statusTag.uppercase(Locale.US).contains("ABSEN")
            }
            val earliestIn = todayAttendance
                .filter { !it.statusTag.uppercase(Locale.US).contains("PULANG") }
                .minByOrNull { it.capturedAtMillis }
            todayCheckInMillis = earliestIn?.capturedAtMillis ?: 0L
            val clockedIn = todayAttendance.isNotEmpty() && !todayAttendance.first().statusTag.uppercase(Locale.US).contains("PULANG")
            withContext(Dispatchers.Main) {
                if (activeTab == "attendance" && binding.attendancePanel.visibility == View.VISIBLE) {
                    val usePulang = when (manualAttendanceMode) {
                        "ABSEN PULANG" -> true
                        "ABSEN MASUK" -> false
                        else -> clockedIn
                    }
                    if (usePulang) {
                        prefs.statusTag = "ABSEN PULANG"
                        binding.btnAttendanceCapture.text = "📷  Absen Pulang"
                        binding.btnAttendanceCapture.setBackgroundColor(Color.parseColor("#007AFF"))
                        binding.btnToggleAttendanceType.text = "Ganti ke Absen Masuk ›"
                    } else {
                        prefs.statusTag = "ABSEN MASUK"
                        binding.btnAttendanceCapture.text = "📷  Absen Masuk"
                        binding.btnAttendanceCapture.setBackgroundColor(Color.parseColor("#00A854"))
                        binding.btnToggleAttendanceType.text = "Lupa absen pagi? Ganti ke Absen Pulang ›"
                    }
                    refreshOverlay()
                }
            }
        }
    }

    private fun showAttendanceConfirmDialog(
        previewBitmap: Bitmap,
        tempFile: File,
        data: WatermarkData,
        snapshot: CaptureSnapshot
    ) {
        val dialog = android.app.Dialog(this, android.R.style.Theme_Black_NoTitleBar_Fullscreen)
        val isPulangPreview = data.statusTag.uppercase(Locale.US).contains("PULANG")
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.BLACK)
            layoutParams = ViewGroup.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT)
        }

        // Top compact clock & status bar matching Timemark confirm preview
        val topClockBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setBackgroundColor(Color.parseColor("#111111"))
            setPadding(dp(16), dp(10), dp(16), dp(10))
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT)
        }
        topClockBar.addView(TextView(this).apply {
            text = ProofUtils.formatTime(data.timestampMillis)
            textSize = 16f
            setTypeface(null, Typeface.BOLD)
            setTextColor(Color.WHITE)
        })
        topClockBar.addView(TextView(this).apply {
            text = if (isPulangPreview) "  •  Konfirmasi Absen Pulang" else "  •  Konfirmasi Absen Masuk"
            textSize = 13.5f
            setTextColor(Color.parseColor(if (isPulangPreview) "#60A5FA" else "#4ADE80"))
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        })
        topClockBar.addView(TextView(this).apply {
            text = data.photoCode
            textSize = 11.5f
            setTextColor(Color.parseColor("#9CA3AF"))
        })
        root.addView(topClockBar)

        val imgWrap = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f)
        }
        val iv = ImageView(this).apply {
            scaleType = ImageView.ScaleType.FIT_CENTER
            setImageBitmap(previewBitmap)
            layoutParams = FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT)
        }
        imgWrap.addView(iv)
        root.addView(imgWrap)

        // Bottom white action area matching Timemark 223682.jpg / 223691.jpg
        val bottomBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER
            setBackgroundColor(Color.WHITE)
            setPadding(dp(24), dp(22), dp(24), dp(26))
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT)
        }

        fun makeCircleAction(label: String, iconText: String, bgColor: Int, strokeColor: Int, textColor: Int): LinearLayout {
            return LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                gravity = android.view.Gravity.CENTER
                layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
                val circle = TextView(this@MainActivity).apply {
                    text = iconText
                    textSize = 26f
                    setTextColor(textColor)
                    gravity = android.view.Gravity.CENTER
                    val sz = dp(66)
                    layoutParams = LinearLayout.LayoutParams(sz, sz)
                    background = android.graphics.drawable.GradientDrawable().apply {
                        shape = android.graphics.drawable.GradientDrawable.OVAL
                        setColor(bgColor)
                        if (strokeColor != 0) setStroke(dp(1), strokeColor)
                    }
                }
                val lbl = TextView(this@MainActivity).apply {
                    text = label
                    textSize = 14f
                    setTextColor(Color.parseColor("#374151"))
                    gravity = android.view.Gravity.CENTER
                    setPadding(0, dp(8), 0, 0)
                }
                addView(circle)
                addView(lbl)
            }
        }

        val btnCancel = makeCircleAction("Batal", "↩", Color.WHITE, Color.parseColor("#D1D5DB"), Color.parseColor("#111827"))
        val btnConfirm = makeCircleAction("Konfirmasi", "✓", Color.parseColor("#007AFF"), 0, Color.WHITE)

        bottomBar.addView(btnCancel)
        bottomBar.addView(btnConfirm)
        root.addView(bottomBar)

        dialog.setContentView(root)
        dialog.setCancelable(true)

        var handled = false
        fun discardAndDelete() {
            if (handled) return
            handled = true
            try { dialog.dismiss() } catch (_: Exception) {}
            try { if (!previewBitmap.isRecycled) previewBitmap.recycle() } catch (_: Exception) {}
            try { if (tempFile.exists()) tempFile.delete() } catch (_: Exception) {}
            try {
                cacheDir.listFiles()?.filter { it.name.startsWith("raw_") && it.name.endsWith(".jpg") }?.forEach { it.delete() }
            } catch (_: Exception) {}
            Toast.makeText(this, "Foto dibatalkan & dihapus", Toast.LENGTH_SHORT).show()
        }
        dialog.setOnCancelListener { discardAndDelete() }
        btnCancel.setOnClickListener { discardAndDelete() }
        btnConfirm.setOnClickListener {
            if (handled) return@setOnClickListener
            handled = true
            btnConfirm.isEnabled = false
            btnCancel.isEnabled = false
            val isPulang = data.statusTag.uppercase(Locale.US).contains("PULANG")
            dialog.dismiss()
            lifecycleScope.launch(Dispatchers.IO) {
                finalizeAndSaveBitmap(previewBitmap, tempFile, data, snapshot) { savedUri, savedFile ->
                    showAttendanceShareSheet(isPulang, data, savedUri, savedFile)
                }
            }
        }
        dialog.show()
    }

    private fun showAttendanceShareSheet(
        isPulang: Boolean,
        data: WatermarkData,
        savedUri: Uri?,
        savedFile: File
    ) {
        val sheet = com.google.android.material.bottomsheet.BottomSheetDialog(this)
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.WHITE)
                cornerRadii = floatArrayOf(
                    dp(20).toFloat(), dp(20).toFloat(),
                    dp(20).toFloat(), dp(20).toFloat(),
                    0f, 0f, 0f, 0f
                )
            }
            setPadding(dp(20), dp(14), dp(20), dp(26))
        }

        // Top close button row
        val topRow = FrameLayout(this).apply {
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT)
        }
        val btnClose = TextView(this).apply {
            text = "✕"
            textSize = 20f
            setTextColor(Color.parseColor("#6B7280"))
            setPadding(dp(8), dp(4), dp(4), dp(4))
            layoutParams = FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, android.view.Gravity.END)
            setOnClickListener { sheet.dismiss() }
        }
        topRow.addView(btnClose)
        root.addView(topRow)

        val accentColor = Color.parseColor(if (isPulang) "#007AFF" else "#00A854")
        // Big check circle
        val checkCircle = TextView(this).apply {
            text = "✓"
            textSize = 32f
            setTextColor(Color.WHITE)
            gravity = android.view.Gravity.CENTER
            val sz = dp(64)
            layoutParams = LinearLayout.LayoutParams(sz, sz).apply {
                gravity = android.view.Gravity.CENTER_HORIZONTAL
                topMargin = dp(4)
            }
            background = android.graphics.drawable.GradientDrawable().apply {
                shape = android.graphics.drawable.GradientDrawable.OVAL
                setColor(accentColor)
            }
        }
        root.addView(checkCircle)

        val title = TextView(this).apply {
            text = if (isPulang) "Sudah absen pulang" else "Sudah absen masuk"
            textSize = 21f
            setTypeface(null, Typeface.BOLD)
            setTextColor(Color.parseColor("#111827"))
            gravity = android.view.Gravity.CENTER
            setPadding(0, dp(14), 0, dp(18))
        }
        root.addView(title)

        // Divider
        root.addView(View(this).apply {
            setBackgroundColor(Color.parseColor("#E5E7EB"))
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(1))
        })

        // Bagikan ke label
        root.addView(TextView(this).apply {
            text = "Bagikan ke"
            textSize = 14f
            setTypeface(null, Typeface.BOLD)
            setTextColor(Color.parseColor("#374151"))
            setPadding(0, dp(14), 0, dp(12))
        })

        var includeCode = true

        fun sharePhoto(targetPkg: String?) {
            val uri = savedUri ?: androidx.core.content.FileProvider.getUriForFile(
                this, "${packageName}.fileprovider", savedFile
            )
            val intent = Intent(Intent.ACTION_SEND).apply {
                type = "image/jpeg"
                putExtra(Intent.EXTRA_STREAM, uri)
                addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
                if (includeCode) {
                    val jenis = if (isPulang) "Absen Pulang" else "Absen Masuk"
                    val wktStr = java.text.SimpleDateFormat("EEEE, d MMMM yyyy HH:mm", Locale("id", "ID")).format(java.util.Date(data.timestampMillis))
                    putExtra(Intent.EXTRA_TEXT, "$jenis TimeMarq\nWaktu: $wktStr\nKode Verifikasi: ${data.photoCode}")
                }
                if (targetPkg != null) setPackage(targetPkg)
            }
            if (prefs.deleteAfterShare) {
                pendingDeleteSharedCode = data.photoCode
                pendingDeleteSharedUri = savedUri
                pendingDeleteSharedFile = savedFile
                shareLaunchedAtMs = System.currentTimeMillis()
            }
            try {
                startActivity(if (targetPkg != null) intent else Intent.createChooser(intent, "Bagikan absensi"))
            } catch (_: Exception) {
                if (targetPkg != null) {
                    intent.setPackage(null)
                    startActivity(Intent.createChooser(intent, "Bagikan absensi"))
                } else {
                    Toast.makeText(this, "Tidak ada aplikasi berbagi yang tersedia", Toast.LENGTH_SHORT).show()
                }
            }
        }

        val shareRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT)
        }

        fun makeShareIcon(label: String, iconRes: Int?, badgeText: String, badgeBg: Int, onClick: () -> Unit): LinearLayout {
            return LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                gravity = android.view.Gravity.CENTER
                layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
                setPadding(dp(4), dp(4), dp(4), dp(4))
                if (iconRes != null) {
                    val ivIcon = ImageView(this@MainActivity).apply {
                        setImageResource(iconRes)
                        layoutParams = LinearLayout.LayoutParams(dp(50), dp(50))
                    }
                    addView(ivIcon)
                } else {
                    val tvIcon = TextView(this@MainActivity).apply {
                        text = badgeText
                        textSize = 20f
                        setTextColor(Color.WHITE)
                        gravity = android.view.Gravity.CENTER
                        layoutParams = LinearLayout.LayoutParams(dp(50), dp(50))
                        background = android.graphics.drawable.GradientDrawable().apply {
                            setColor(badgeBg)
                            cornerRadius = dp(12).toFloat()
                        }
                    }
                    addView(tvIcon)
                }
                addView(TextView(this@MainActivity).apply {
                    text = label
                    textSize = 12f
                    setTextColor(Color.parseColor("#374151"))
                    gravity = android.view.Gravity.CENTER
                    setPadding(0, dp(6), 0, 0)
                })
                setOnClickListener { onClick() }
            }
        }

        shareRow.addView(makeShareIcon("WhatsApp", R.drawable.ic_whatsapp, "", Color.TRANSPARENT) {
            sharePhoto("com.whatsapp")
        })
        shareRow.addView(makeShareIcon("Lainnya", null, "↗", Color.parseColor("#2563EB")) {
            sharePhoto(null)
        })
        shareRow.addView(makeShareIcon("Salin Kode", null, "⧉", Color.parseColor("#4B5563")) {
            val cm = getSystemService(android.content.ClipboardManager::class.java)
            cm?.setPrimaryClip(android.content.ClipData.newPlainText("Kode TimeMarq", data.photoCode))
            Toast.makeText(this, "Kode ${data.photoCode} disalin", Toast.LENGTH_SHORT).show()
        })
        root.addView(shareRow)

        // Segmented toggle: Hanya foto vs Dengan kode
        val toggleWrap = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(dp(3), dp(3), dp(3), dp(3))
            background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.parseColor("#F3F4F6"))
                cornerRadius = dp(10).toFloat()
            }
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                topMargin = dp(18)
            }
        }

        val tabPhotoOnly = TextView(this).apply {
            text = "Hanya foto"
            textSize = 13f
            gravity = android.view.Gravity.CENTER
            setPadding(0, dp(9), 0, dp(9))
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }
        val tabWithCode = TextView(this).apply {
            text = "Dengan kode"
            textSize = 13f
            gravity = android.view.Gravity.CENTER
            setPadding(0, dp(9), 0, dp(9))
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }

        fun updateToggleUi() {
            val activeBg = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.WHITE)
                cornerRadius = dp(8).toFloat()
            }
            tabPhotoOnly.background = if (!includeCode) activeBg else null
            tabPhotoOnly.setTextColor(Color.parseColor(if (!includeCode) "#111827" else "#6B7280"))
            tabPhotoOnly.setTypeface(null, if (!includeCode) Typeface.BOLD else Typeface.NORMAL)

            tabWithCode.background = if (includeCode) activeBg else null
            tabWithCode.setTextColor(Color.parseColor(if (includeCode) "#111827" else "#6B7280"))
            tabWithCode.setTypeface(null, if (includeCode) Typeface.BOLD else Typeface.NORMAL)
        }
        tabPhotoOnly.setOnClickListener { includeCode = false; updateToggleUi() }
        tabWithCode.setOnClickListener { includeCode = true; updateToggleUi() }
        updateToggleUi()

        toggleWrap.addView(tabPhotoOnly)
        toggleWrap.addView(tabWithCode)
        root.addView(toggleWrap)

        // Verification code preview bar at bottom
        val codeBox = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = android.view.Gravity.CENTER_VERTICAL
            setPadding(dp(12), dp(10), dp(12), dp(10))
            background = android.graphics.drawable.GradientDrawable().apply {
                setColor(Color.parseColor("#F9FAFB"))
                cornerRadius = dp(8).toFloat()
                setStroke(dp(1), Color.parseColor("#E5E7EB"))
            }
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                topMargin = dp(12)
            }
            setOnClickListener {
                val cm = getSystemService(android.content.ClipboardManager::class.java)
                cm?.setPrimaryClip(android.content.ClipData.newPlainText("Kode TimeMarq", data.photoCode))
                Toast.makeText(this@MainActivity, "Kode ${data.photoCode} disalin", Toast.LENGTH_SHORT).show()
            }
        }
        val codeText = TextView(this).apply {
            text = "Kode Verifikasi:\n${data.photoCode}"
            textSize = 12.5f
            setTextColor(Color.parseColor("#1D4ED8"))
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }
        val copyLbl = TextView(this).apply {
            text = "⧉"
            textSize = 16f
            setTextColor(Color.parseColor("#6B7280"))
        }
        codeBox.addView(codeText)
        codeBox.addView(copyLbl)
        root.addView(codeBox)

        sheet.setContentView(root)
        sheet.show()
    }

    private fun updateLastThumbnail() {
        lifecycleScope.launch(Dispatchers.IO) {
            val opts = BitmapFactory.Options().apply { inSampleSize = 8 }
            val latest = db.getAllRecords().firstOrNull()
            var bm: Bitmap? = if (latest != null) {
                val f = if (latest.filePath.isNotBlank()) File(latest.filePath) else null
                if (latest.mediaType == "VIDEO") {
                    val retriever = android.media.MediaMetadataRetriever()
                    try {
                        when {
                            f != null && f.exists() -> retriever.setDataSource(f.absolutePath)
                            latest.mediaUri.isNotBlank() -> retriever.setDataSource(this@MainActivity, Uri.parse(latest.mediaUri))
                            else -> null
                        }
                        val frame = retriever.getFrameAtTime(0L, android.media.MediaMetadataRetriever.OPTION_CLOSEST_SYNC)
                            ?: retriever.frameAtTime
                        if (frame != null) {
                            val sc = (240f / maxOf(frame.width, frame.height).coerceAtLeast(1)).coerceAtMost(1f)
                            val scaled = Bitmap.createScaledBitmap(frame, (frame.width * sc).toInt().coerceAtLeast(1), (frame.height * sc).toInt().coerceAtLeast(1), true)
                            if (scaled !== frame) frame.recycle()
                            scaled
                        } else null
                    } catch (_: Throwable) { null }
                    finally { try { retriever.release() } catch (_: Exception) {} }
                } else if (f != null && f.exists()) {
                    BitmapFactory.decodeFile(f.absolutePath, opts)
                } else if (latest.mediaUri.isNotBlank()) {
                    try {
                        contentResolver.openInputStream(Uri.parse(latest.mediaUri))?.use {
                            BitmapFactory.decodeStream(it, null, opts)
                        }
                    } catch (_: Exception) { null }
                } else null
            } else null
            if (bm == null) {
                try {
                    val sel = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                        "${MediaStore.MediaColumns.RELATIVE_PATH} LIKE ?"
                    } else {
                        @Suppress("DEPRECATION")
                        "${MediaStore.MediaColumns.DATA} LIKE ?"
                    }
                    val proj = arrayOf(MediaStore.MediaColumns._ID, MediaStore.MediaColumns.DISPLAY_NAME, MediaStore.MediaColumns.DATE_ADDED)
                    var bestUri: Uri? = null
                    var bestDate = -1L
                    var bestIsVideo = false
                    fun probe(collection: Uri, isVideo: Boolean) {
                        contentResolver.query(
                            collection, proj, sel, arrayOf("%TimeMarq%"),
                            "${MediaStore.MediaColumns.DATE_ADDED} DESC"
                        )?.use { c ->
                            while (c.moveToNext()) {
                                val name = c.getString(c.getColumnIndexOrThrow(MediaStore.MediaColumns.DISPLAY_NAME)) ?: continue
                                if (name.startsWith(".")) continue
                                val dt = c.getLong(c.getColumnIndexOrThrow(MediaStore.MediaColumns.DATE_ADDED))
                                if (dt > bestDate) {
                                    bestDate = dt
                                    val id = c.getLong(c.getColumnIndexOrThrow(MediaStore.MediaColumns._ID))
                                    bestUri = android.content.ContentUris.withAppendedId(collection, id)
                                    bestIsVideo = isVideo
                                }
                                break
                            }
                        }
                    }
                    probe(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, false)
                    probe(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, true)
                    val targetUri = bestUri
                    if (targetUri != null) {
                        bm = if (bestIsVideo) {
                            val retriever = android.media.MediaMetadataRetriever()
                            try {
                                retriever.setDataSource(this@MainActivity, targetUri)
                                val frame = retriever.getFrameAtTime(0L, android.media.MediaMetadataRetriever.OPTION_CLOSEST_SYNC)
                                    ?: retriever.frameAtTime
                                if (frame != null) {
                                    val sc = (240f / maxOf(frame.width, frame.height).coerceAtLeast(1)).coerceAtMost(1f)
                                    val scaled = Bitmap.createScaledBitmap(frame, (frame.width * sc).toInt().coerceAtLeast(1), (frame.height * sc).toInt().coerceAtLeast(1), true)
                                    if (scaled !== frame) frame.recycle()
                                    scaled
                                } else null
                            } catch (_: Throwable) { null }
                            finally { try { retriever.release() } catch (_: Exception) {} }
                        } else {
                            contentResolver.openInputStream(targetUri)?.use {
                                BitmapFactory.decodeStream(it, null, opts)
                            }
                        }
                    }
                } catch (_: Exception) {}
            }
            val finalBm = bm
            withContext(Dispatchers.Main) {
                if (isDestroyed || isFinishing) {
                    if (finalBm != null && !finalBm.isRecycled) finalBm.recycle()
                    return@withContext
                }
                if (finalBm != null) {
                    binding.ivLastThumb.setPadding(0, 0, 0, 0)
                    binding.ivLastThumb.scaleType = android.widget.ImageView.ScaleType.CENTER_CROP
                    binding.ivLastThumb.setBackgroundResource(R.drawable.bg_thumb_frame)
                    binding.ivLastThumb.setImageBitmap(finalBm)
                } else {
                    binding.ivLastThumb.setPadding(dp(11), dp(11), dp(11), dp(11))
                    binding.ivLastThumb.scaleType = android.widget.ImageView.ScaleType.CENTER_INSIDE
                    binding.ivLastThumb.setBackgroundResource(R.drawable.bg_thumb_frame)
                    binding.ivLastThumb.setImageResource(R.drawable.ic_empty_gallery)
                }
            }
        }
    }
}
