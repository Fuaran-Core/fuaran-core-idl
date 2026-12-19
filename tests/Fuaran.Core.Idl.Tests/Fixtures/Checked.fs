/// Revision 877 — a vocabulary the suite hands a generator entry is one the declaration check admitted.
[<AutoOpen>]
module Fuaran.Core.Tests.Checked

open Fuaran.Core.Idl

/// `idl` as the declaration check admits it. A vocabulary the check refuses fails the caller, naming
/// every fault, so a fixture that is not well-formed is reported where it is handed over.
let checkedOf (idl: Idl) : CheckedIdl =
    match Declare.check idl with
    | Ok admitted -> admitted
    | Error faults ->
        failwithf
            "the declaration check refuses the vocabulary: %s"
            (faults |> List.map VocabularyFault.describe |> String.concat "; ")

/// The faults the declaration check names for `idl`, each as the check describes it. A vocabulary the check
/// admits fails the caller: a test that expects a refusal of a vocabulary reads the check's.
let checkFaults (idl: Idl) : string list =
    match Declare.check idl with
    | Ok _ -> failwith "the declaration check admits the vocabulary"
    | Error faults -> faults |> List.map VocabularyFault.describe
