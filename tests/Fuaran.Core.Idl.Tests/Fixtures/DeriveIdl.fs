module Fuaran.Core.Tests.DeriveIdl

open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

// ---------------------------------------------------------------------------
// Revision 374 — the derivations vocabulary. A small WORK-PLAN domain (sections, choices, tasks,
// notes) that is deliberately not a user-interface vocabulary, so every structural derivation
// the generator emits is shown generated, compiled and law-checked for a domain other than the
// one whose hand-written copies motivated it.
//
// It carries one instance of every construct a derivation is stated over:
//   - structural children: `Section.children` (a node list), `Choice.otherwise` (a node),
//     `Attempt.body` (a node beside a declared keyed one);
//   - a DECLARED keyed position (Revision 494): `Attempt.recovery`, a node the kind always carries
//     that the vocabulary marks keyed, so it leaves `children` and joins the keyed walk;
//   - keyed positions: `Choice.branches` (a CASE TABLE — a list of records each holding a node),
//     `Task.hint` (an optional node), `Task.extras` (a map of nodes), and the envelope's optional
//     `annotation` node;
//   - a self-recursive union `Rule`, recursing through a list, an option, a map, a direct field
//     and a record (`Guard`);
//   - a union generic in the message parameter, `Trigger<'Msg>`, through two covariant handler
//     signatures, which makes `TaskSpec`, `NodeKind` and `Node` generic in it;
//   - a field carried by SOME cases (`Trigger.owner`) and one carried by EVERY case
//     (`Measure.amount`);
//   - a fully defaulted kind (`Note`) and record (`Owner`), and kinds that are not.
//
// `DeriveGenerated.fs` is the F# emitted from it with every derivation requested, committed and
// checked for drift by `IdlDeriveTests`. Since Revision 377 that includes the collecting decoders and
// the public per-spec entries (`Derivation.SpecDecoders`), whose field-shape laws
// `IdlSpecDecoderTests` holds over this module.
// ---------------------------------------------------------------------------

let private field name ty opt =
    { Name = name
      Type = ty
      Opt = opt
      Aliases = []
      Keyed = false
      Presence = None
      Annotations = Annotations.Empty }

let private req name ty = field name ty Required
let private opt name ty = field name ty Optional

/// A node the kind always carries, DECLARED a keyed position (Revision 494).
let private keyed name ty =
    { field name ty Required with
        Keyed = true }

let private case tag fields =
    { Tag = tag
      Fields = fields
      Annotations = Annotations.Empty
      Hosted = None }

let private kind tag category fields =
    { Tag = tag
      Category = category
      Fields = fields
      Annotations = Annotations.Empty }

let private handler (arg: string) =
    TFn
        { FSharp = arg + " -> 'Msg"
          TypeScript = "(x: " + arg + ") => Msg"
          Placeholder = "(fun (_: " + arg + ") -> box \"<closure>\")" }

let private rule = TUnion("Rule", [])

/// The derivations vocabulary.
let deriveIdl: Idl =
    { Enums = [ Declare.enumOf "Priority" [ "Low"; "Normal"; "High" ] ]
      Unions =
        [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "Rule"
            Params = []
            Cases =
              [ case "Always" []
                case "Equals" [ req "key" TStr; req "value" TStr ]
                case "AllOf" [ req "rules" (TList rule) ]
                case "Not" [ req "rule" rule ]
                case "Maybe" [ opt "inner" rule ]
                case "Guarded" [ req "guard" (TRecord("Guard", [])) ]
                case "Named" [ req "rules" (TMap rule) ] ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged }
          { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "Trigger"
            Params = []
            Cases =
              [ case
                    "Timer"
                    [ req "owner" (TRecord("Owner", []))
                      req "every" TInt
                      req "fire" (handler "int") ]
                case
                    "Signal"
                    [ req "owner" (TRecord("Owner", []))
                      req "name" TStr
                      req "fire" (handler "string") ]
                case "Manual" [ req "label" TStr ] ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged }
          { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "Measure"
            Params = []
            Cases = [ case "Hours" [ req "amount" TFloat ]; case "Days" [ req "amount" TFloat ] ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged } ]
      Records =
        [ { Name = "Owner"
            Params = []
            Fields =
              [ opt "name" TStr
                field "priority" (TEnum "Priority") (OmitDefault(VEnum "Normal")) ]
            Annotations = Annotations.Empty
            Inline = false }
          { Name = "Branch"
            Params = []
            Fields = [ req "label" TStr; req "body" TNode ]
            Annotations = Annotations.Empty
            Inline = false }
          { Name = "Guard"
            Params = []
            Fields = [ req "rule" rule; opt "note" TStr ]
            Annotations = Annotations.Empty
            Inline = false } ]
      Kinds =
        [ kind
              "Section"
              "structure"
              [ req "title" TStr
                req "children" (TList TNode)
                opt "owner" (TRecord("Owner", []))
                opt "estimate" (TUnion("Measure", [])) ]
          kind
              "Choice"
              "structure"
              [ req "branches" (TList(TRecord("Branch", [])))
                req "otherwise" TNode
                req "rule" rule ]
          kind
              "Task"
              "work"
              [ req "name" TStr
                req "due" rule
                req "trigger" (TUnion("Trigger", []))
                opt "hint" TNode
                req "extras" (TMap TNode)
                req "owner" (TRecord("Owner", [])) ]
          kind "Attempt" "structure" [ req "body" TNode; keyed "recovery" TNode ]
          kind
              "Note"
              "work"
              [ req "text" TStr
                field "priority" (TEnum "Priority") (OmitDefault(VEnum "Normal")) ] ]
      Defaults =
        [ { Kind = "Note"
            Field = "text"
            Value = VStr "" } ]
      NodeFields = [ opt "annotation" TNode ]
      Ops = [ kind "Move" "op" [ req "target" TStr; req "index" TInt ] ]
      Wire = WireShape.Default
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

/// The module name the committed generated file declares.
[<Literal>]
let moduleName = "Fuaran.Core.Tests.DeriveGenerated"

/// The committed generated file, repository-relative.
[<Literal>]
let generatedFile = "tests/Fuaran.Core.Idl.Tests/DeriveGenerated.fs"

/// Every derivation, each stated over this vocabulary.
let derivations: Derivation list =
    [ Derivation.StructuralAccess
      Derivation.KeyedPositions
      Derivation.SlotsOf "Rule"
      Derivation.SlotsOf "Owner"
      Derivation.MapMsg
      Derivation.Fold "Rule"
      Derivation.Projections("Trigger", [ "owner" ])
      Derivation.Projections("Measure", [ "amount" ])
      Derivation.DefaultRecords
      Derivation.VocabularyConstants
      Derivation.SpecDecoders ]

/// The module text the generator emits for this vocabulary with every derivation requested.
let generate () : Result<string, CodegenError> =
    Gen.fsharpModuleDerived
        GenSupport.Empty
        derivations
        moduleName
        (checkedOf deriveIdl)
        (deriveIdl.Kinds |> List.map _.Tag)
