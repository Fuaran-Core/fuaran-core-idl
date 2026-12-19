# Fuaran.Core.Idl

Domain-neutral interface definition language (`idl.json`), constrained-decoding grammar compiler, multi-target code generator (F#, TypeScript, JSON Schema, and F\* proof models), stability diff classifier, CLI tool, and conformance suites over the Fuaran Core wire format.

## Packages

Every package in this repository ships at the standing `<Version>` in `Directory.Build.props` (`0.49.0`, continuing monotonically above `Fuaran-Core` `0.48.0`):

| Package | Target | Fable `fable/` sources | Description |
|---|---|---|---|
| `Fuaran.Core.Idl` | `net10.0` | Yes | Typed vocabulary AST (kinds, unions, enums, records, type parameters, four-way optionality, aliases, presence conditions, contracts, proposals), `Declare.check` (`CheckedIdl`), schema-driven canonical encoder/decoder, deterministic sampler, `idl.json` artifact codec, and sanitisation floor. |
| `Fuaran.Core.Idl.Grammar` | `net10.0` | Yes | Pure, total constrained-decoding grammar compiler over `CheckedIdl` + runtime `SymbolTable` bindings: emits bounded-depth ($D \le 24$) acyclic strict JSON Schema subsets, `llama.cpp` GBNF, `vLLM`/`SGLang` XGrammar EBNF, and LLGuidance Lark-JSON grammars, plus an in-process reference CFG recognizer. |
| `Fuaran.Core.Idl.Codegen` | `net10.0` | No (`.NET` build-time) | F#, TypeScript (`.mjs` + `.d.mts`), JSON Schema (Draft 2020-12), and F\* proof-model emitters (`Gen`, `FStarTarget`), `support.json` codec, codegen trust boundary (`Trust`), and `idl.json` revision stability classifier (`Diff`). |
| `Fuaran.Core.Idl.Cli` | `net10.0` (`dotnet tool`) | No (`.NET` CLI tool) | Command-line stability classifier and vocabulary proposal spike harness (`fuaran-core-idl`). |

## Verification

Run the full repository gate locally with PowerShell 7+, .NET 10 SDK (`global.json`), and Node 22+:

```powershell
pwsh ./verify.ps1
```

`verify.ps1` forwards directly to `run.ps1`, which runs:

1. `dotnet tool restore` (Fantomas `7.0.5`, Fable `5.0.0`)
2. `gates/check-publication-boundary.ps1` (publication-boundary sweep across tracked files and commit history)
3. `dotnet fantomas --check` over hand-authored F# sources
4. `dotnet build Fuaran.Core.Idl.slnx` (Debug or `-Configuration Release`)
5. `dotnet pack` of `Fuaran.Core.Idl`, `Fuaran.Core.Idl.Grammar`, `Fuaran.Core.Idl.Codegen`, and `Fuaran.Core.Idl.Cli` (verifying XML docs, `.snupkg` symbols, and `fable/` forward-slash entries)
6. `Fuaran.Core.Idl.Tests` (multi-host F# / TypeScript / JSON Schema conformance, Fable 5 / Node 22 constrained-grammar differential tests, `api/` and `api/wire/` surface baselines, cross-assembly `NoInlining` guard, and `Proofs.Ladder`)
7. `proofs/check.ps1` (SHA-256-pinned `proofs-kit-0.48.0.tar` on F\* `v2026.10.11`, cold-verifying `Twin`, `Limits`, `ListAlgebra`, `WireDecode`, all twenty-one generated `*Vocabulary*.fst` models, and `GrammarSoundness`)

 Targeted invocations supported by `verify.ps1` / `run.ps1`:

```powershell
pwsh ./verify.ps1 -Configuration Release -SkipProofs
pwsh ./verify.ps1 -Proofs
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`). Copyright 2026 Diametrical Ltd.
