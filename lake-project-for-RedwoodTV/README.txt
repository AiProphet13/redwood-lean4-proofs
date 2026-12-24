The pin files for building RedwoodTV.lean are in the top folder of this repository, next to RedwoodTV.lean:
lean-toolchain (Lean 4.36.0-rc1), lakefile.toml (Mathlib tag v4.36.0-rc1), lake-manifest.json (the resolved packages).
In the top folder run `lake exe cache get`, then `lake env lean RedwoodTV.lean`.
This folder holds only this note.
