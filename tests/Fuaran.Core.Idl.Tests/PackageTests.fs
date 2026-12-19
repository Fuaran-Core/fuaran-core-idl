module Fuaran.Core.Tests.PackageTests

open System
open System.IO
open System.IO.Compression
open System.Xml.Linq
open Expecto

let private standingVersion (root: string) : string =
    let props = File.ReadAllText(Path.Combine(root, "Directory.Build.props"))
    let doc = XDocument.Parse props

    doc.Descendants(XName.Get "Version") |> Seq.head |> (fun e -> e.Value.Trim())

[<Tests>]
let tests =
    testList
        "Package"
        [ test
              "packable roster equals Fuaran.Core.Idl, Fuaran.Core.Idl.Grammar, Fuaran.Core.Idl.Codegen, and Fuaran.Core.Idl.Cli, and probe-registry agrees" {
              let root = Snapshots.repoFile ""
              let roster = Roster.derive root |> List.map _.PackageId

              let expected =
                  [ "Fuaran.Core.Idl"
                    "Fuaran.Core.Idl.Cli"
                    "Fuaran.Core.Idl.Codegen"
                    "Fuaran.Core.Idl.Grammar" ]

              Expect.equal roster expected "derived packable roster"

              let probe = Path.Combine(root, ".github", "scripts", "probe-registry.ps1")

              match
                  ChildProcess.run (
                      ChildProcess.argv "pwsh" [ "-NoProfile"; "-File"; probe; "-ListRoster" ]
                      |> ChildProcess.inDir root
                  )
              with
              | Error why -> failtestf "probe-registry.ps1 could not be started: %s" why
              | Ok o ->
                  Expect.equal o.Exit 0 (sprintf "probe-registry.ps1 exited 0: %s" o.Stderr)

                  let probeIds =
                      o.Stdout.Replace("\r\n", "\n").Split('\n', StringSplitOptions.RemoveEmptyEntries)
                      |> Array.map _.Trim()
                      |> Array.toList

                  Expect.equal probeIds expected "probe-registry.ps1 derives the exact same roster"
          }

          test
              "packed nupkg and snupkg artefacts carry XML docs, forward-slash fable/ sources on Idl and Grammar only, and public dependencies only" {
              let root = Snapshots.repoFile ""
              let version = standingVersion root
              let packDir = Path.Combine(root, "artifacts", "pack")

              if not (Directory.Exists packDir) then
                  skiptest "artifacts/pack/ not present (run ./run.ps1 to pack before running the suite)"

              let allowedDeps =
                  set
                      [ "FSharp.Core"
                        "Fuaran.Core.Wire"
                        "Fuaran.Core.Function"
                        "Fuaran.Core.Idl"
                        "Fuaran.Core.Idl.Grammar"
                        "Fuaran.Core.Idl.Codegen" ]

              for pkg in
                  [ "Fuaran.Core.Idl"
                    "Fuaran.Core.Idl.Grammar"
                    "Fuaran.Core.Idl.Codegen"
                    "Fuaran.Core.Idl.Cli" ] do
                  let nupkg = Path.Combine(packDir, sprintf "%s.%s.nupkg" pkg version)
                  let snupkg = Path.Combine(packDir, sprintf "%s.%s.snupkg" pkg version)
                  Expect.isTrue (File.Exists nupkg) (sprintf "%s exists" nupkg)
                  Expect.isTrue (File.Exists snupkg) (sprintf "%s symbol package exists" snupkg)

                  use zip = ZipFile.OpenRead nupkg
                  let entries = zip.Entries |> Seq.map _.FullName |> Seq.toList

                  Expect.isFalse
                      (entries |> List.exists (fun e -> e.Contains '\\'))
                      (sprintf "%s contains no backslash zip entry paths" pkg)

                  Expect.isTrue
                      (entries
                       |> List.exists (fun e -> e.EndsWith(pkg + ".xml", StringComparison.Ordinal)))
                      (sprintf "%s carries its generated XML documentation file" pkg)

                  let fableEntries =
                      entries
                      |> List.filter (fun e ->
                          e.StartsWith("contentFiles/", StringComparison.Ordinal) = false
                          && e.StartsWith("fable/", StringComparison.Ordinal))

                  if pkg = "Fuaran.Core.Idl" then
                      Expect.isTrue
                          (fableEntries |> List.contains "fable/Fuaran.Core.Idl.fsproj")
                          "Fuaran.Core.Idl packs fable/Fuaran.Core.Idl.fsproj with forward slash"

                      Expect.isTrue
                          (fableEntries |> List.contains "fable/Idl.fs")
                          "Fuaran.Core.Idl packs fable/Idl.fs with forward slash"
                  elif pkg = "Fuaran.Core.Idl.Grammar" then
                      Expect.isTrue
                          (fableEntries |> List.contains "fable/Fuaran.Core.Idl.Grammar.fsproj")
                          "Fuaran.Core.Idl.Grammar packs fable/Fuaran.Core.Idl.Grammar.fsproj with forward slash"

                      Expect.isTrue
                          (fableEntries |> List.contains "fable/Grammar.fs")
                          "Fuaran.Core.Idl.Grammar packs fable/Grammar.fs with forward slash"
                  else
                      Expect.isEmpty fableEntries (sprintf "%s is .NET-only and packs no fable/ source files" pkg)

                  let nuspecEntry =
                      zip.Entries
                      |> Seq.find (fun e -> e.FullName.EndsWith(".nuspec", StringComparison.OrdinalIgnoreCase))

                  use stream = nuspecEntry.Open()
                  use reader = new StreamReader(stream)
                  let nuspec = XDocument.Parse(reader.ReadToEnd())

                  let deps =
                      nuspec.Descendants()
                      |> Seq.filter (fun x -> x.Name.LocalName = "dependency")
                      |> Seq.choose (fun x ->
                          let a = x.Attribute(XName.Get "id")
                          if isNull a then None else Some a.Value)
                      |> Seq.toList

                  for d in deps do
                      Expect.isTrue
                          (allowedDeps.Contains d)
                          (sprintf "%s nuspec dependency %s is in the allowed public package set" pkg d)
          } ]
