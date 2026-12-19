namespace Fuaran.Core.Idl

open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Idl.Emit

/// The source generators over an `Idl`: the F# structural layer (`fsharpTypes`,
/// `fsharpModuleWith`), the JSON schema, the TypeScript encoder and declarations, and the
/// scaffold values — each a source string a consumer compiles or publishes, refused as a
/// typed `CodegenError` wherever the vocabulary asks for something the backend cannot emit.
///
/// Revision 293 — a FACADE: every entry point is a one-line forward to the `internal` emitter
/// modules under `Emit/`, each over the one `Decl` resolution. The types it takes and answers
/// (`GenSupport`, `KindProjection`, `Derivation`) are declared in `Fuaran.Core.Idl.Codegen.Types`
/// since Revision 524, ahead of every emitter, so no emitter reads a mirror of them.
///
/// Revision 877 (DECISIONS.md D310) — every entry takes a [[CheckedIdl]], the vocabulary the declaration
/// check admitted, and none takes an `Idl`: a vocabulary the check refuses has no route to generated text,
/// and the check runs once for a vocabulary however many targets it is generated for.
module Gen =

    /// Which declarations are generic in `'Msg` — see `Decl.msgCarrying`.
    let internal msgCarrying (idl: Idl) : Set<string> = Decl.msgCarrying idl

    /// The F# type declarations for a whole vocabulary, from the one type emitter (Revision 293).
    let fsharpTypes (vocabulary: CheckedIdl) : Result<string, CodegenError> =
        FSharpTypes.fsharpTypes (Decl.declared vocabulary.Idl)

    /// Emit a compiling, self-contained F# encoder module (`moduleName`) for the named kinds,
    /// drawing in the enums/unions they transitively reference, under the declared support.
    /// The emitted text is LF-terminated whatever the generator was built from.
    let fsharpModuleWith
        (sup: GenSupport)
        (moduleName: string)
        (vocabulary: CheckedIdl)
        (kindTags: string list)
        : Result<string, CodegenError> =
        FSharpCodec.fsharpModuleWith sup moduleName (Decl.resolve vocabulary.Idl sup.KindProjections kindTags)

    /// `fsharpModuleWith` plus the requested structural derivations (Revision 374) and, under
    /// `Derivation.SpecDecoders`, the collecting decoders and public per-spec entries (Revision 377),
    /// appended after the module's existing members. A `Derivation.KindTable` reads the support's
    /// `KindTables` (Revision 689). The empty list emits exactly what `fsharpModuleWith` does.
    let fsharpModuleDerived
        (sup: GenSupport)
        (derivations: Derivation list)
        (moduleName: string)
        (vocabulary: CheckedIdl)
        (kindTags: string list)
        : Result<string, CodegenError> =
        Decl.resolve vocabulary.Idl sup.KindProjections kindTags
        |> FSharpCodec.fsharpModuleDerived sup derivations moduleName

    /// The pre-945 entry — `fsharpModuleWith` under an empty declared-support record,
    /// emitting byte-identically to the generator before the support channel existed.
    let fsharpModule
        (moduleName: string)
        (vocabulary: CheckedIdl)
        (kindTags: string list)
        : Result<string, CodegenError> =
        fsharpModuleWith GenSupport.Empty moduleName vocabulary kindTags

    /// Revision 550 — a CODEC-ONLY F# module over host-declared types (see [[CodecOnly]]): an abbreviation
    /// of each reached declaration's host type, the encoder and decoder groups the structural module
    /// prints, a strict-members walker beside each decoder, and per root the public `encode<Name>`,
    /// `decode<Name>` and `decode<Name>Strict`. Refused by name for a root the vocabulary does not
    /// declare, a reached declaration with no host type, a reached node, and type-declaring support.
    let fsharpCodecModule
        (sup: GenSupport)
        (request: CodecOnly)
        (moduleName: string)
        (vocabulary: CheckedIdl)
        : Result<string, CodegenError> =
        FSharpCodecOnly.fsharpCodecModule sup request moduleName vocabulary.Idl

    /// Revision 685 — `fsharpCodecModule` with a per-root visibility option: each root `internalWriters`
    /// names emits its `encode<Name>` `internal`, so a host type's writer stays inside its package
    /// while its `decode<Name>` and `decode<Name>Strict` are published. Every other entry is public,
    /// and an empty list emits exactly what `fsharpCodecModule` emits. Refused by name for a name that
    /// is not a root.
    let fsharpCodecModuleWith
        (sup: GenSupport)
        (request: CodecOnly)
        (internalWriters: string list)
        (moduleName: string)
        (vocabulary: CheckedIdl)
        : Result<string, CodegenError> =
        FSharpCodecOnly.fsharpCodecModuleWith sup request internalWriters moduleName vocabulary.Idl

    /// The JSON Schema (draft 2020-12) of the vocabulary's wire.
    let jsonSchema (vocabulary: CheckedIdl) : Result<string, CodegenError> =
        JsonSchema.jsonSchema (Decl.declared vocabulary.Idl)

    /// Revision 644 — the JSON Schema (draft 2020-12) of the arguments of every method of every
    /// contract, in the shape a tool definition takes: one object schema a method, keyed
    /// `<contract>.<method>`, contracts and methods in declared order. Empty for a vocabulary that
    /// declares no contract. Nothing a runtime needs is emitted: no client, server table,
    /// protocol, route, envelope or tool executor.
    let contractArgumentSchemas (vocabulary: CheckedIdl) : Result<(string * string) list, CodegenError> =
        let decl = Decl.declared vocabulary.Idl

        (Ok [],
         vocabulary.Idl.Contracts
         |> List.collect (fun c -> c.Methods |> List.map (fun m -> c, m)))
        ||> List.fold (fun acc (c, m) ->
            match acc, JsonSchema.methodArguments decl c m with
            | Error e, _
            | _, Error e -> Error e
            | Ok done_, Ok schema -> Ok(done_ @ [ c.Name + "." + m.Id, Fuaran.Core.Json.render schema ]))

    /// Revision 644 — the JSON Schema of one method's arguments, named `<contract>.<method>`; a name
    /// the vocabulary does not declare is refused.
    let methodArgumentsSchema (vocabulary: CheckedIdl) (method: string) : Result<string, CodegenError> =
        contractArgumentSchemas vocabulary
        |> Result.bind (fun all ->
            match all |> List.tryFind (fun (name, _) -> name = method) with
            | Some(_, schema) -> Ok schema
            | None ->
                Error(
                    CodegenError.UnsupportedConstruct(
                        sprintf "the contract method `%s`" method,
                        "the vocabulary declares no such method",
                        "name a method as `<contract>.<method>`"
                    )
                ))

    /// Revision 689 (DECISIONS.md D278) — the per-kind table lookup is emitted by the F# backend only, so the
    /// TypeScript backend refuses a `Derivation.KindTable` request by name rather than export nothing for it.
    let private tsDerives (derivations: Derivation list) : Result<unit, CodegenError> =
        match
            derivations
            |> List.tryPick (fun d ->
                match d with
                | Derivation.KindTable n ->
                    Some(
                        CodegenError.UnsupportedConstruct(
                            sprintf "the kind table `%s`" n,
                            "GP5: a backend applies a derivation or refuses it by name, never ignores it",
                            "emit the table's lookup with the F# backend (`fsharpModuleDerived`)"
                        )
                    )
                | _ -> None)
        with
        | None -> Ok()
        | Some e -> Error e

    /// The TypeScript structural encoder/decoder module for the named kinds. Revision 723 (DECISIONS.md
    /// D190, D288) — it applies a member's aliases, an enum case's aliases and every presence condition,
    /// as the interpreter and the F# codec do; the declarations leg is unaffected, since neither shape
    /// moves a type.
    let typescriptModule (vocabulary: CheckedIdl) (kindTags: string list) : Result<string, CodegenError> =
        TypeScriptCodec.typescriptModule (Decl.resolve vocabulary.Idl Map.empty kindTags)

    /// Revision 380 — `typescriptModule` plus the requested derivations, the TypeScript host's
    /// `fsharpModuleDerived`: the same requests, appended after the module's members with one
    /// further `export` naming them. The empty list emits exactly what `typescriptModule` does. A
    /// request is admitted by the one derivation admission the F# path performs, over this host's
    /// resolution — which declares no host projections, because a projection is F# source — and
    /// refused with that admission's error (Revision 511). `MapMsg` emits nothing here: this host holds a handler slot as its sentinel's `null`
    /// and carries no message type, so there is nothing to map.
    let typescriptModuleDerived
        (derivations: Derivation list)
        (vocabulary: CheckedIdl)
        (kindTags: string list)
        : Result<string, CodegenError> =
        tsDerives derivations
        |> Result.bind (fun () ->
            TypeScriptDerived.typescriptModuleDerived derivations (Decl.resolve vocabulary.Idl Map.empty kindTags))

    /// A TypeScript value literal for an authored value of a declared type, in the decoder's shape: the
    /// one printer of a value on this host, which also prints the literal a decoder restores at a default.
    let typescriptValue (vocabulary: CheckedIdl) (t: IdlType) (v: IdlValue) : Result<string, CodegenError> =
        TypeScriptCodec.typescriptValue vocabulary.Idl t v

    /// The TypeScript type declarations for the named kinds.
    let typescriptDeclarations (vocabulary: CheckedIdl) (kindTags: string list) : Result<string, CodegenError> =
        TypeScriptDeclarations.typescriptDeclarations (Decl.resolve vocabulary.Idl Map.empty kindTags)

    /// Revision 381 — `typescriptDeclarations` plus one declaration per member
    /// `typescriptModuleDerived` exports under the same requests, so the derived module and its
    /// declaration file agree: every exported name is declared and every declared name exported.
    /// The empty list emits exactly what `typescriptDeclarations` does; a request is admitted and
    /// refused exactly as `typescriptModuleDerived` admits and refuses it. `MapMsg` declares
    /// nothing, as the module exports nothing for it, and the file's header comment says why.
    let typescriptDeclarationsDerived
        (derivations: Derivation list)
        (vocabulary: CheckedIdl)
        (kindTags: string list)
        : Result<string, CodegenError> =
        tsDerives derivations
        |> Result.bind (fun () ->
            TypeScriptDerived.typescriptDeclarationsDerived
                derivations
                (Decl.resolve vocabulary.Idl Map.empty kindTags))

    /// An authored value as compilable F# source — the scaffold leg: an expression of type
    /// `Result<'T, DecodeError>` since Revision 384, a hosted slot's codec refusal its `Error`.
    let fsharpValue (vocabulary: CheckedIdl) (t: IdlType) (v: IdlValue) : Result<string, CodegenError> =
        Scaffold.fsharpValue vocabulary.Idl t v

    /// The provenance header every scaffold leg emits.
    let provenanceHeader (commentPrefix: string) (sourceWireHash: string) (actor: string) : string =
        Scaffold.provenanceHeader commentPrefix sourceWireHash actor
