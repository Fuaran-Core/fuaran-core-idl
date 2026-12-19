# Stability

The contract and version record of `Fuaran-Core/fuaran-core-idl`. Every package in this repository (`Fuaran.Core.Idl`, `Fuaran.Core.Idl.Grammar`, `Fuaran.Core.Idl.Codegen`, and `Fuaran.Core.Idl.Cli`) ships at the single `<Version>` declared in `Directory.Build.props`.

## Versioning policy

While on `0.x`:

- **Breaking changes** advance the **minor** version (`0.49.0` -> `0.50.0`). These include removing or renaming a public type or function, changing a parameter or return type, adding a case to a published closed discriminated union, adding a field to a published record, changing canonical `idl.json` or `support.json` wire emission (`api/wire/`), or changing generated code in a way that breaks downstream callers classified as breaking by `docs/idl-stability-classes.md`.
- **Additive changes** advance the **minor** version when opening a new slot over a tagged release, or ride an already-open untagged draft slot.
- **Patch changes** (`0.49.0` -> `0.49.1`) fix defects without altering public signatures (`api/`) or canonical wire baselines (`api/wire/`).

## Public-surface baselines (`api/` and `api/wire/`)

- `api/Fuaran.Core.Idl.txt`, `api/Fuaran.Core.Idl.Grammar.txt`, `api/Fuaran.Core.Idl.Codegen.txt`, and `api/Fuaran.Core.Idl.Cli.txt` pin the managed .NET public surface rendered from compiled IL metadata (`PublicSurfaceTests`). Regenerate deliberately with `CORE_APPROVE_API=1 dotnet run --project tests/Fuaran.Core.Idl.Tests`.
- `api/wire/Fuaran.Core.Idl.txt` and `api/wire/Fuaran.Core.Idl.Codegen.txt` pin the canonical JSON wire bytes of `idl.json` (`Artifact.render`) and `support.json` (`SupportArtifact.render`) across reflection-derived exemplar sets (`WireSurfaceTests`). Regenerate deliberately with `CORE_APPROVE_WIRE=1 dotnet run --project tests/Fuaran.Core.Idl.Tests`.

## Fable cleanliness

`Fuaran.Core.Idl` and `Fuaran.Core.Idl.Grammar` are Fable-clean and pack their F# sources and project files under `fable/` (with forward-slash archive paths). `Fuaran.Core.Idl.Codegen` and `Fuaran.Core.Idl.Cli` are build-time `.NET`-only packages (`FuaranDotNetOnly=true`) and pack no `fable/` sources; `PackageTests` verifies the packed `.nupkg` and `.snupkg` archives on every gate run.

## 0.49.0 (Draft)

First standalone cut of `Fuaran-Core/fuaran-core-idl` ([`docs/releases/0.49.0.md`](docs/releases/0.49.0.md), [`docs/decisions/0001-repository-cut.md`](docs/decisions/0001-repository-cut.md), [`docs/decisions/0002-constrained-decoding-grammar-and-symbol-binding.md`](docs/decisions/0002-constrained-decoding-grammar-and-symbol-binding.md)):

- `Fuaran.Core.Idl`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Wire` `0.48.0`, `Fuaran.Core.Function` `0.48.0` (dual `.NET 10` + `fable/` source package).
- `Fuaran.Core.Idl.Grammar`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Idl` `0.49.0`, `Fuaran.Core.Wire` `0.48.0`, `Fuaran.Core.Function` `0.48.0` (dual `.NET 10` + `fable/` source package; bounded-depth $D \le 24$ constrained-decoding compilers for strict JSON Schema, GBNF, XGrammar EBNF, and LLGuidance Lark-JSON, runtime `SymbolTable` narrowing, and reference CFG recognizer).
- `Fuaran.Core.Idl.Codegen`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Idl` `0.49.0`, `Fuaran.Core.Wire` `0.48.0` (`.NET 10` build-time emitters for F#, TypeScript, JSON Schema, F\* proof models, trust boundary, and stability diff classifier; every generator entry takes a `CheckedIdl`).
- `Fuaran.Core.Idl.Cli`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Idl` `0.49.0`, `Fuaran.Core.Idl.Codegen` `0.49.0`, `Fuaran.Core.Wire` `0.48.0` (`fuaran-core-idl` dotnet tool).
