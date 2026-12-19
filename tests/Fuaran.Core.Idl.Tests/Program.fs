module Fuaran.Core.Tests.Program

open System
open System.IO
open System.Xml.Linq
open Expecto

module private Regen =
    let writeLf (path: string) (text: string) =
        let normalized = text.Replace("\r\n", "\n").Replace("\r", "\n")
        File.WriteAllText(path, normalized, Text.UTF8Encoding false)
        printfn "regenerated %s" path

    let standingVersion () : string =
        let props = File.ReadAllText(Snapshots.repoFile "Directory.Build.props")
        let doc = XDocument.Parse props

        doc.Descendants(XName.Get "Version") |> Seq.head |> (fun e -> e.Value.Trim())

    let runAll () : int =
        GeneratedModules.regen () |> ignore
        FStarModels.emit () |> ignore
        CertificationVectors.emitVectors () |> ignore

        writeLf (Snapshots.repoFile "conformance/idl/contracts.json") (ContractsCorpus.render ())

        writeLf (Snapshots.repoFile "conformance/idl/wider-universe.json") (WiderUniverseCorpus.render ())

        writeLf
            (Snapshots.repoFile "conformance/laws/canonical-form-laws.json")
            (CanonicalFormVectorExport.renderAt (standingVersion ()))

        0

[<EntryPoint>]
let main argv =
    if argv = [| "--regen-all" |] then
        Regen.runAll ()
    else
        runTestsInAssemblyWithCLIArgs [] argv
