# 0001 — Standalone repository cut for `Fuaran.Core.Idl`

- **Status:** Accepted
- **Date:** 2026-12-19

## Context

`Fuaran.Core.Idl`, `Fuaran.Core.Idl.Codegen`, and `Fuaran.Core.Idl.Cli` were developed inside `Fuaran-Core/fuaran-core` alongside the eighteen core spine packages. Because `Fuaran-Core` ships every package in its tree at a single repository `<Version>`, every breaking or additive change in the IDL compiler, code generator, or stability classifier advanced the version line of the entire core spine even when wire, tree, stream, column, and capability contracts were unchanged.

## Decision

1. **Standalone repository and version line.** Extract `Fuaran.Core.Idl`, `Fuaran.Core.Idl.Codegen`, and `Fuaran.Core.Idl.Cli`, together with their multi-host conformance suites, API/wire surface baselines, and twenty-one generated F\* vocabulary proof models, into `Fuaran-Core/fuaran-core-idl` from upstream `Fuaran-Core/fuaran-core` source commit `a4f47c9ad93448ab69fa4e55fb97b7739611e172`.
2. **Monotonic version floor (`0.49.0`).** `Fuaran-Core`'s last published `nuget.org` release carrying the three `Fuaran.Core.Idl*` package identifiers is `0.48.0`. This repository opens its independent version line at `<Version>0.49.0</Version>` — the next minor above `0.48.0` — so NuGet version floors never move backwards and package consumers transition seamlessly.
3. **Public substrate boundary (`FuaranCoreVersion` `0.48.0`).** All runtime and test dependencies on `Fuaran-Core` resolve strictly from `nuget.org` (`nuget.config` declares `https://api.nuget.org/v3/index.json` alone):
   - `Fuaran.Core.Idl` depends on `FSharp.Core` `10.1.300`, `Fuaran.Core.Wire` `0.48.0`, and `Fuaran.Core.Function` `0.48.0`, and packs its F# sources under `fable/` (forward-slash archive paths) alongside XML documentation and `.snupkg` symbols.
   - `Fuaran.Core.Idl.Codegen` (.NET build-time emitters, trust boundary, and diff classifier) depends on `FSharp.Core`, `Fuaran.Core.Idl`, and `Fuaran.Core.Wire` `0.48.0`.
   - `Fuaran.Core.Idl.Cli` (.NET `fuaran-core-idl` command-line tool) depends on `FSharp.Core`, `Fuaran.Core.Idl`, `Fuaran.Core.Idl.Codegen`, and `Fuaran.Core.Wire` `0.48.0`.
   - `Fuaran.Core.Idl.Tests` adds `Fuaran.Core.Conformance` `0.48.0`, `Expecto` `9.0.4`, and `JsonSchema.Net` `9.2.1`.
4. **SHA-256-pinned proof kit on the Custard leg.** Formal verification adopts `Fuaran-Core`'s released `proofs-kit-0.48.0.tar` asset pinned by SHA-256 (`f0c13381a3934def05613220441262aaa9681fb76f69977a441c81bbe2748584`) on the Custard prover leg (`F* v2026.10.11`), opening `Twin.fst` and `WireDecode.fst` read-only from the verified kit archive with zero copied kit scripts or models.
5. **Publication boundary from commit 1.** `gates/check-publication-boundary.ps1` sweeps every tracked file and every commit message on every local and CI gate run.

## Consequences

- `Fuaran.Core.Idl*` evolves and releases on its own cadence without forcing minor bumps across `Fuaran-Core`.
- Once `Fuaran-Core/fuaran-core-idl` publishes its first `v*` tag to `nuget.org` under Trusted Publishing, `Fuaran-Core` removes its in-tree `Fuaran.Core.Idl*` projects and adds a boundary test preventing their return.
