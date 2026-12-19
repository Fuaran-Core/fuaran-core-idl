namespace Fuaran.Core.Idl.Grammar

open Fuaran.Core
open Fuaran.Core.Idl

/// Entry point of a vocabulary to compile into a constrained-decoding grammar.
[<RequireQualifiedAccess>]
type GrammarRoot =
    /// The vocabulary's enveloped `Node` root (`idl.Kinds` and `idl.NodeFields` under `idl.Wire`).
    | Node
    /// A bare `$type`-tagged `NodeKind` object (`idl.Kinds`).
    | Kind
    /// A `$type`-tagged `TreeOp` object (`idl.Ops`).
    | Op
    /// An explicit `IdlType` expression resolved against the vocabulary.
    | Type of target: IdlType
    /// The JSON object of arguments for a declared RPC contract method.
    | MethodArguments of contractName: string * methodId: string

/// Inter-token JSON whitespace policy for token-mask context-free grammars.
[<RequireQualifiedAccess>]
type WhitespaceMode =
    /// Exact compact canonical wire emission with zero inter-token whitespace.
    | Compact
    /// Optional RFC 8259 whitespace (` `, `\t`, `\n`, `\r`) around internal structural punctuation, with zero trailing tokens after the root value.
    | StandardJson

/// Scope within an IDL vocabulary to which a runtime symbol table narrows permitted strings or wire tags.
[<RequireQualifiedAccess>]
type SymbolScope =
    /// Narrows a named field on a specific owner (`Kind` tag, `Op` tag, `Record` name, or `Union.Case` name).
    | Field of owner: string * field: string
    /// Narrows every field with `field` across all owners unless overridden by a specific `SymbolScope.Field`.
    | AnyField of field: string
    /// Narrows the wire cases admitted for a declared `IdlEnum`.
    | EnumCases of enumName: string
    /// Narrows the wire case tags admitted for a declared `IdlUnion`.
    | UnionCases of unionName: string
    /// Narrows the `IdlKind` wire tags admitted at `TNode` and `TKind` positions.
    | Kinds
    /// Narrows the `IdlKind` wire tags admitted at `TOp` positions.
    | Ops

/// Caller-supplied runtime symbol tables narrowing string fields, enums, unions, kinds, or ops at grammar-compilation time.
type SymbolTable =
    {
        /// Scoped finite symbol sets keyed by `SymbolScope`.
        Entries: Map<SymbolScope, string list>
    }

/// Operations for constructing and combining runtime `SymbolTable` bindings.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module SymbolTable =

    /// An empty symbol table imposing no runtime narrowing beyond the `CheckedIdl` declaration.
    let empty: SymbolTable = { Entries = Map.empty }

    /// Binds `symbols` (deduplicated in canonical code-point order) at `scope`.
    let bind (scope: SymbolScope) (symbols: seq<string>) (table: SymbolTable) : SymbolTable =
        let sorted =
            symbols |> Seq.distinct |> Seq.toList |> List.sortWith ScalarText.compare

        { Entries = Map.add scope sorted table.Entries }

    /// Binds `symbols` to `field` on `owner` (`Kind` tag, `Op` tag, `Record` name, or `Union.Case`).
    let bindField (owner: string) (field: string) (symbols: seq<string>) (table: SymbolTable) : SymbolTable =
        bind (SymbolScope.Field(owner, field)) symbols table

    /// Binds `symbols` to every field named `field` across the vocabulary.
    let bindAnyField (field: string) (symbols: seq<string>) (table: SymbolTable) : SymbolTable =
        bind (SymbolScope.AnyField field) symbols table

    /// Narrows the admitted wire strings of `enumName` to `symbols`.
    let bindEnum (enumName: string) (symbols: seq<string>) (table: SymbolTable) : SymbolTable =
        bind (SymbolScope.EnumCases enumName) symbols table

    /// Narrows the admitted wire case tags of `unionName` to `symbols`.
    let bindUnionCases (unionName: string) (symbols: seq<string>) (table: SymbolTable) : SymbolTable =
        bind (SymbolScope.UnionCases unionName) symbols table

    /// Narrows the admitted `NodeKind` wire tags to `symbols`.
    let bindKinds (symbols: seq<string>) (table: SymbolTable) : SymbolTable = bind SymbolScope.Kinds symbols table

    /// Narrows the admitted `TreeOp` wire tags to `symbols`.
    let bindOps (symbols: seq<string>) (table: SymbolTable) : SymbolTable = bind SymbolScope.Ops symbols table

/// Configuration controlling bounded-depth grammar compilation and symbol narrowing.
type GrammarOptions =
    {
        /// Maximum structural recursion depth (`1 <= MaxDepth <= 24`, aligned with `Limits.max_node_depth`).
        MaxDepth: int
        /// Vocabulary root production to compile.
        Root: GrammarRoot
        /// Runtime symbol-table bindings narrowing string or tag slots.
        Symbols: SymbolTable
        /// Inter-token JSON whitespace mode for CFG outputs and the reference recognizer.
        Whitespace: WhitespaceMode
    }

/// Default `GrammarOptions` builders.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module GrammarOptions =

    /// Default options: `MaxDepth = 24`, `Root = GrammarRoot.Node`, `Symbols = SymbolTable.empty`, `Whitespace = WhitespaceMode.StandardJson`.
    let defaults: GrammarOptions =
        { MaxDepth = 24
          Root = GrammarRoot.Node
          Symbols = SymbolTable.empty
          Whitespace = WhitespaceMode.StandardJson }

    /// Options targeting `root` at depth `maxDepth` with `SymbolTable.empty`.
    let forRoot (maxDepth: int) (root: GrammarRoot) : GrammarOptions =
        { defaults with
            MaxDepth = maxDepth
            Root = root }

/// Typed fail-closed refusal returned when an IDL vocabulary and `GrammarOptions` cannot compile to a sound bounded grammar.
[<RequireQualifiedAccess>]
type GrammarError =
    /// `MaxDepth` lies outside `1..24`.
    | InvalidMaxDepth of requested: int * maxSupported: int
    /// A root, type reference, contract, method, or symbol scope names an undeclared entity.
    | UnknownReference of what: string * name: string
    /// A symbol binding for a closed tag set (`Enum`, `Union`, `Kinds`, `Ops`) contains a wire tag the IDL does not declare.
    | UndeclaredSymbol of scope: string * symbol: string
    /// A symbol binding contains an ill-formed UTF-16 string (such as an unpaired surrogate).
    | IllFormedSymbol of scope: string * detail: string
    /// A type parameter remained unbound or was applied with the wrong arity.
    | TypeApplicationFault of detail: string
    /// After bounded-depth unfolding and symbol narrowing, the root production admits zero finite wire inhabitants.
    | Uninhabitable of reason: string

/// Diagnostic helpers for `GrammarError`.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module GrammarError =

    /// Human-readable diagnostic sentence for `err`.
    let describe (err: GrammarError) : string =
        match err with
        | GrammarError.InvalidMaxDepth(req, cap) ->
            sprintf "invalid maxDepth %d: constrained grammars require 1 <= maxDepth <= %d" req cap
        | GrammarError.UnknownReference(what, name) -> sprintf "unknown %s '%s'" what name
        | GrammarError.UndeclaredSymbol(scope, sym) ->
            sprintf "symbol '%s' is not declared in closed scope %s" sym scope
        | GrammarError.IllFormedSymbol(scope, detail) -> sprintf "ill-formed symbol in scope %s: %s" scope detail
        | GrammarError.TypeApplicationFault detail -> sprintf "type application fault: %s" detail
        | GrammarError.Uninhabitable reason -> sprintf "grammar root has no finite inhabitant: %s" reason

/// Diagnostic returned when the reference CFG recognizer rejects an input payload.
type RecognitionFailure =
    {
        /// Zero-based character offset of the furthest frontier reached before rejection.
        Offset: int
        /// Human-readable summary of why recognition failed.
        Reason: string
    }

/// Inclusive UTF-16 code-unit range `[Lo .. Hi]` in a lexical character class (stored as `int` so Fable JS emission never writes unpaired surrogate literals).
type internal CharRange = { Lo: int; Hi: int }

/// Normalized context-free grammar expression shared by GBNF, XGrammar, LLGuidance, and the reference Earley recognizer.
[<RequireQualifiedAccess>]
type internal CfgExpr =
    | EmptySeq
    | Literal of string
    | CharClass of negated: bool * ranges: CharRange list
    | Ref of ruleName: string
    | Seq of CfgExpr list
    | Alt of CfgExpr list
    | Opt of CfgExpr
    | Star of CfgExpr
    | Plus of CfgExpr

/// Named production `Name ::= Body` in a normalized context-free grammar.
type internal CfgRule = { Name: string; Body: CfgExpr }

/// Validated, bounded-depth compiled grammar ready for deterministic emission or in-process recognition.
type CompiledGrammar =
    internal
        { MaxDepth: int
          RootRule: string
          Rules: CfgRule list
          RuleMap: Map<string, CfgExpr>
          StrictJsonSchema: JVal }

    /// Maximum recursion depth cap under which this grammar was compiled.
    member this.DepthCap: int = this.MaxDepth

    /// Count of normalized context-free production rules in this compiled grammar.
    member this.RuleCount: int = this.Rules.Length
