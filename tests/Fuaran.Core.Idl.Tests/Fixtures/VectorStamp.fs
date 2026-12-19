module Fuaran.Core.Tests.VectorOracle

open Fuaran.Core

type Answer =
    { Model: string
      LadderRow: string
      Cell: CorpusCell }

let stamp (_vectorId: string) (_reference: CorpusCell) (model: Answer option) : string * CorpusCell =
    match model with
    | None -> "answeredBy", CorpusCell.Value(JArr [ JStr "reference" ])
    | Some m -> "answeredBy", CorpusCell.Value(JArr [ JStr "reference"; JStr("model:" + m.Model) ])
