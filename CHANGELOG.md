# Changelog — TimeMarq

## v0.0.91.00
- **Optimasi performa & baterai (`MainActivity.kt`)**:
  - Mengubah kecepatan baca sensor Kompas dari `SENSOR_DELAY_UI` (~16 Hz) ke `SENSOR_DELAY_NORMAL` (~5 Hz).
  - Menghentikan animasi kedip `editBoxAnimator` saat merekam video (`stopEditBoxBlink()`) dan menyalakannya kembali saat rekaman selesai (`startEditBoxBlink()`).
  - Menambahkan `.setMinUpdateDistanceMeters(5f)` pada `LocationRequest` agar GPS tidak mengirim ulang koordinat yang sama saat pengguna diam.

## v0.0.xx.90
- Fix potensi *crash* `videoOverlayBitmap?.recycle()`, antrean *auto-sync* offline → online (`pending_sync_items`), header opsional `X-TimeMarq-Key`, `dhash_hex` frame awal video, dan gabungan `v0.0.xx.80-fix` untuk baca video dari galeri.
