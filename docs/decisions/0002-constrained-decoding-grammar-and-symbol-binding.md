# 0002 — Constrained-decoding grammar compiler (`Fuaran.Core.Idl.Grammar`) and soundness model

- **Status:** Accepted
- **Date:** 2026-12-19

## Context

Structured-output and constrained-decoding engines fall into two families:

1. **Hosted strict JSON Schema decoders** (Anthropic, OpenAI, and Gemini `response_schema` endpoints), which require closed object schemas (`additionalProperties: false`), reject or cap recursive `$ref` cycles, and restrict unsupported Draft 2020-12 combinators (`not`, `$dynamicRef`, unbounded cyclic `$defs`).
2. **Token-mask context-free grammar (CFG) engines** (`llama.cpp` GBNF, `vLLM`/`SGLang` XGrammar EBNF, and LLGuidance Lark-in-JSON grammars), which mask logits at token-sampling time against an explicit context-free grammar.

While `Fuaran.Core.Idl.Codegen` emits recursive Draft 2020-12 JSON Schemas for build-time validation, runtime structured decoding also needs caller-supplied **symbol tables** (narrowing string fields, enums, union tags, node kinds, or tree operations to the active runtime set) and **bounded-depth unfolding** ($1 \le D \le 24$, aligned with `Limits.max_node_depth = 24` in `Fuaran-Core`'s wire specification) that is Fable-clean so browser/Node and `.NET 10` hosts compile identical grammars.

## Decision

1. **New Fable-clean package `Fuaran.Core.Idl.Grammar`.** Ship `Fuaran.Core.Idl.Grammar` at the repository `<Version>` (`0.49.0`), depending solely on `FSharp.Core`, `Fuaran.Core.Wire`, `Fuaran.Core.Function`, and `Fuaran.Core.Idl` public APIs (with `fable/` sources packed automatically and zero `InternalsVisibleTo` Coupling).
2. **Bounded-depth unfolding ($1 \le D \le 24$) and static inhabitability.**
   - `GrammarOptions.MaxDepth` defaults to `24` (`Limits.max_node_depth`) and refuses values outside `1..24` fail-closed (`GrammarError.InvalidMaxDepth`).
   - Recursive type and node entries (`TNode`, `TKind`, `TOp`, `TUnion`, `TRecord`, and nested `TJson` containers) decrement remaining depth on each structural entry. At depth `0`, recursive references reduce to the uninhabited node (`Empty`): uninhabitable union arms and optional fields are pruned cleanly, uninhabitable list/map elements narrow to empty `[]`/`{}`, and an uninhabitable root or required path fails closed (`GrammarError.Uninhabitable`).
3. **Runtime symbol-table binding (`SymbolTable`).**
   - Callers bind finite sets of runtime strings to scoped slots:
     - `FieldSymbols(owner, field)` and `AnyFieldSymbols(field)` narrow `TStr` fields (or `TStr` elements inside `TList`/`TSet`) to well-formed strings in $\Sigma$, and narrow `TEnum` fields to $\Sigma \cap \text{WireCases}$.
     - `EnumSymbols(enumName)`, `UnionCaseSymbols(unionName)`, `KindSymbols`, and `OpSymbols` narrow closed wire tag sets; any undeclared tag in $\Sigma$ is refused fail-closed (`GrammarError.UndeclaredSymbol`), and an empty admitted set ($\Sigma = \emptyset$) prunes that branch or refuses the root cleanly as uninhabitable.
4. **Four deterministic target emitters and an in-process reference recognizer.**
   - `Grammar.toStrictJsonSchema`: emits an acyclic, bounded-depth strict JSON Schema (`additionalProperties: false` on every fixed-shape object, zero `$ref` cycles, exact `ScalarText` and `HostedFormat` patterns, and Int32 bounds on `TInt`).
   - `Grammar.toGbnf`: emits `llama.cpp` GBNF (`root ::= ...`) enforcing canonical object member order (`KeyOrder.Sorted` ordinal code-point order or `KeyOrder.Declared` declaration order) in $O(n)$ rules per object, exact `$type` discriminator literals, UTF-16 surrogate-safe string escapes, exact Int32/Int53/ScalarText/HostedFormat lexical productions, and zero trailing tokens past root.
   - `Grammar.toXGrammar`: emits `vLLM`/`SGLang` XGrammar EBNF (`root ::= ...`) with strict `[A-Za-z_][A-Za-z0-9_]*` rule identifiers and unfolded character repetitions compatible with `xgrammar.Grammar.from_ebnf`.
   - `Grammar.toLlGuidance`: emits LLGuidance's `TopLevelGrammar` JSON specification (`{"grammars":[{"name":"root","lark_grammar":"start: root\n..."}]}`) using Lark nonterminals and lexical terminals.
   - `Grammar.compile` and `Grammar.recognize`: compile a `CheckedIdl` + `GrammarOptions` into a validated `CompiledGrammar` automaton and evaluate candidate UTF-8/string payloads in-process via a deterministic Earley/recursive-descent CFG recognizer without external LLM inference dependencies.
   - *Context-free boundary:* object member ordering and finite enum/symbol `TSet`/`TKeyedMap` ordering are enforced directly in the CFG; cross-element strict lexicographic `<` over unbounded `TSet`/`TKeyedMap` element domains is context-sensitive and remains enforced by `Fuaran.Core.Idl.Decode` post-parse.
5. **Mechanised soundness proof (`proofs/GrammarSoundness.fst`).**
   - Verify `GrammarSoundness.fst` on the pinned Custard proof kit (`proofs-kit-0.48.0.tar`, zero `admit` and zero `assume`, `3/3` `--quake`) over `Twin`, `Limits`, `ListAlgebra`, and `WireDecode`, proving `grammar_accepts_implies_wire_decode_ok` (every `jval` accepted by a compiled bounded-depth grammar at $D \le \text{Limits.max\_node\_depth}$ decodes to `Ok` under `WireDecode` within depth $D$) and `symbol_binding_soundness` (every symbol value accepted under table $\Sigma$ satisfies `ListAlgebra.mem s sigma == true`, and $\Sigma = []$ admits no symbol inhabitant).

## Consequences

- Downstream structured-output adapters, plan synthesisers, and air-gapped local decoders share one pure, Fable-clean, formally backed `Idl + SymbolTable -> ConstrainedGrammar` compiler.
- `Fuaran.Core.Idl.Grammar` is registered in `Fuaran.Core.Idl.slnx`, `run.ps1`, `gate-reads.json`, `api/Fuaran.Core.Idl.Grammar.txt`, `proofs/modules.json`, and `proofs.json`.
