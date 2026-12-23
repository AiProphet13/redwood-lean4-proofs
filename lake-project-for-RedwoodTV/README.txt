Pins for building RedwoodTV.lean: lean-toolchain (Lean 4.36.0-rc1), lakefile.toml (Mathlib tag v4.36.0-rc1), lake-manifest.json (the resolved packages).
Copy RedwoodTV.lean next to them, run `lake exe cache get`, then `lake env lean RedwoodTV.lean`.
