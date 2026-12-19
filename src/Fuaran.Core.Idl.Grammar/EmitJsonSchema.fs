namespace Fuaran.Core.Idl.Grammar

open Fuaran.Core
open Fuaran.Core.Idl

/// Pure emitter from `LoweredGrammar` to bounded-depth acyclic strict JSON Schema.
module internal EmitJsonSchema =

    let rec private emitNode (node: IrNode) : JVal =
        match node with
        | IrNode.Empty -> JBool false
        | IrNode.ConstJson(JStr s) -> JObj [ "type", JStr "string"; "const", JStr s ]
        | IrNode.ConstJson j -> JObj [ "const", j ]
        | IrNode.StringAny -> JObj [ "type", JStr "string" ]
        | IrNode.StringEnum syms -> JObj [ "type", JStr "string"; "enum", JArr(syms |> List.map JStr) ]
        | IrNode.StringScalar kind ->
            let pat =
                match kind with
                | StringScalarKind.Int64 -> Lexical.scalarRegexPattern TInt64 |> Option.defaultValue ""
                | StringScalarKind.Decimal -> Lexical.scalarRegexPattern TDecimal |> Option.defaultValue ""
                | StringScalarKind.Bytes -> Lexical.scalarRegexPattern TBytes |> Option.defaultValue ""
                | StringScalarKind.TimeOfDay -> Lexical.scalarRegexPattern TTimeOfDay |> Option.defaultValue ""
                | StringScalarKind.Duration -> Lexical.scalarRegexPattern TDuration |> Option.defaultValue ""
                | StringScalarKind.Hosted fmt -> Lexical.hostedFormatRegexPattern fmt

            JObj [ "type", JStr "string"; "pattern", JStr pat ]
        | IrNode.Int32 ->
            JObj
                [ "type", JStr "integer"
                  "minimum", JInt -2147483648
                  "maximum", JInt 2147483647 ]
        | IrNode.Float ->
            JObj
                [ "anyOf",
                  JArr
                      [ JObj [ "type", JStr "number" ]
                        JObj
                            [ "type", JStr "string"
                              "enum", JArr [ JStr "NaN"; JStr "Infinity"; JStr "-Infinity" ] ] ] ]
        | IrNode.FloatNumericOnly -> JObj [ "type", JStr "number" ]
        | IrNode.Bool -> JObj [ "type", JStr "boolean" ]
        | IrNode.Array(item, minItems, unique) ->
            let extras =
                (if minItems > 0 then [ "minItems", JInt minItems ] else [])
                @ (if unique then [ "uniqueItems", JBool true ] else [])

            JObj([ "type", JStr "array"; "items", emitNode item ] @ extras)
        | IrNode.Tuple [] -> JObj [ "type", JStr "array"; "maxItems", JInt 0 ]
        | IrNode.Tuple items ->
            JObj
                [ "type", JStr "array"
                  "prefixItems", JArr(items |> List.map emitNode)
                  "minItems", JInt items.Length
                  "maxItems", JInt items.Length ]
        | IrNode.MapObject value -> JObj [ "type", JStr "object"; "additionalProperties", emitNode value ]
        | IrNode.Object props ->
            let properties = props |> List.map (fun p -> p.Name, emitNode p.Value)
            let required = props |> List.filter _.Required |> List.map (fun p -> JStr p.Name)

            JObj
                [ "type", JStr "object"
                  "properties", JObj properties
                  "required", JArr required
                  "additionalProperties", JBool false ]
        | IrNode.Alt branches -> JObj [ "anyOf", JArr(branches |> List.map emitNode) ]
        | IrNode.Ref defName -> JObj [ "$ref", JStr("#/$defs/" + defName) ]

    /// Renders `lowered` as a strict JSON Schema `JVal`.
    let toJson (lowered: LoweredGrammar) : JVal =
        let defs = lowered.Defs |> List.map (fun (name, body) -> name, emitNode body)
        let rootBody = emitNode lowered.Root

        let rootPairs =
            match rootBody with
            | JObj fs -> fs
            | other -> [ "anyOf", JArr [ other ] ]

        let docPairs =
            ("$schema", JStr "https://json-schema.org/draft/2020-12/schema") :: rootPairs
            @ (if List.isEmpty defs then [] else [ "$defs", JObj defs ])

        JObj docPairs

    /// Renders `lowered` as canonical JSON text for a strict JSON Schema.
    let render (lowered: LoweredGrammar) : string =
        Canonical.write Rendering.CrossHost (toJson lowered)
