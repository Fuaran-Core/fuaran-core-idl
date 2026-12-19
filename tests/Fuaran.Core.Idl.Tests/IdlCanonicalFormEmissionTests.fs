module Fuaran.Core.Tests.IdlCanonicalFormEmissionTests

// ============================================================================
//  Revision 723 (DECISIONS.md D190, D288) — the TypeScript codec applies a member's
//  aliases, an enum case's aliases and every presence condition. A vocabulary
//  declaring none of them must see nothing: each fixture vocabulary of the
//  suite's library that declares none emits, from the TypeScript module entry,
//  its derived entry with the collecting decoders, and with the vocabulary
//  constants, the bytes it emitted before the phase (`dc5aa1b0`, measured on a
//  build of that commit), held here as SHA-256. Since the F* model carries them
//  too (D290), each also emits the F* model and proof script it emitted before
//  that change (`2efa084a`, measured on a build of that commit). Revision 745 (D305)
//  moved what every vocabulary reaching a presence-keyed union's synthesised
//  member emits, so the four layout fixtures holding one are pinned at that
//  phase's emission; the flat twins hold none and keep their pins. The mini
//  fixture was re-pinned at the 0.49.0 corpus pin, where it gained the node's
//  `style` member, on builds of the same two commits.
// ============================================================================

open Expecto
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

let private sha256 (s: string) : string =
    System.Text.Encoding.UTF8.GetBytes s
    |> System.Security.Cryptography.SHA256.HashData
    |> System.Convert.ToHexString
    |> fun h -> h.ToLowerInvariant()

/// Each fixture vocabulary's three emissions before Revision 723: the module, the module with the
/// collecting decoders, and the module with the vocabulary constants.
let private before: (string * (string * string * string)) list =
    [ "mini",
      ("3459cb75713bb5ed756df6cec33013b06dd47dd1f04d03aa009d27857a99367c",
       "1b3e897ed55d25b034cde48b3d35ca99f2a9c01981166b97315ecadd652ff242",
       "e75588099ac78d1e05430729d47d935e922f9403e47ae4a3351ba2cde24799ce")
      "document",
      ("3635eaa5c028c00452800f9d242f9f26c8d0aa83c4cc2cdcc56efdfd0aabe417",
       "ddb9556084195336ecf896d448301b9d45c3a7bbbc74b830f858b5a0bf1af6ca",
       "754c24bf69e246ff0f640e802e9ab65d40f3274b5f1c183d2c22eaafcb8b866d")
      "score",
      ("cc94fcf1cffe860a3facaaee3ea2b3ea3802bc335afc70cd209763c75c2f3cc6",
       "216187dfc49398d374452ca13c1139be8c3645ce89ba34c3928f499d8e39044b",
       "09596bf936ac4b49b0fce2a66119239d4d7d3444edc737e8b88aad90a9ac6791")
      "reference",
      ("a0d56e57c52101edede1d3c0e453673fdec804eb561896a30d11834b576a257e",
       "1edf5a63d5425cc467da1c60f8670f574cb8fbe451b61b96183c75a09459344c",
       "6ad56e73456f60e6b4d5c050e4662f531525c495a664dec0b8bb6b524850e094")
      "reference, value coverage",
      ("64790f1cb43603deee77443e0eb245864cb601bfb273b8c22fe6498d727f2ae6",
       "1224ebf143e61519158ada366ea4d9bd5bb97bf542387361c5da5e0d42e3306b",
       "518b644e1bae8639fecb69a19cbbec8b935afbdf0e4b64d21f6900978de87dbb")
      "reference, unsorted coverage",
      ("64790f1cb43603deee77443e0eb245864cb601bfb273b8c22fe6498d727f2ae6",
       "1224ebf143e61519158ada366ea4d9bd5bb97bf542387361c5da5e0d42e3306b",
       "518b644e1bae8639fecb69a19cbbec8b935afbdf0e4b64d21f6900978de87dbb")
      "contracts",
      ("68554f940c0411e905543f9c3b591ed48eceb082d5e54f2afe9d8dc1c5e1e5e3",
       "de09cb1b9277e0380c11e878f7d3bd4b75f39faa353cc3a45bdf1487175adfa4",
       "c701d9b443648ff288f30124855c4894350e81109d747b476ba9c122af978e96")
      "derive",
      ("80629eea4e550376d5ce9831777f351c8ae2cb08f41c60f5c341a2254b938183",
       "01d651727fd90d2222a436e83a299c935b03a88ac30c70b6224cbaa223cfb77b",
       "3b5c507494cb9c1f34f6b91574dfb23cd31a264a4d55312785654506bf046aae")
      "identity",
      ("6432af332141d81b1011460f40c13fc2233ae47a3f93ffe931ece6ac643a92ff",
       "2fd95988db402daffa4f641b95956eadf9acfe29514789b0b8dec3192d7bb59d",
       "380b2c74f5df9f949cf4ec1cba349905141255377b2b8a0e22a7a63c9dbb98ca")
      "layout",
      ("2f607bd0b94ae39443766141a3984623607be3e5ed58f7a3e36a5ea6026e7a65",
       "ffb9d23a1a7b5cbd575cdaa51b21a918879417ce05f9b258e82c8c8da828a177",
       "bfaff2c45d7d15affaf204cc6065fbbea095703e6b12496c32a32e0bc9ab3964")
      "layout, flat twin",
      ("e2c70553db691bad35a0383f2d763f856b5a58b9673478c93c76ee15a46fada9",
       "41ba139be3598de5f41284a64836a36fff3883925d137fcff91bd63a483aab8d",
       "e7a3632bf886e6133224489fc2da20f653d3c69b7c3cea5defe6bb6075c58628")
      "layout, declared order",
      ("f42e1adc5f790841a9718959e06d2c915a2f545dc6253739010becc3fc80abe6",
       "2693f74b341e0f21469498044ca90e1e30f71f0e92143236304cca7fdec52aef",
       "2be517e111bdebfeb732e5b96a1b6bf5779f225144b5de00a038a2ca8c05186a")
      "layout, flat twin in declared order",
      ("046a49eda17380427f249630dd2a5dbd3ca3bbdcf51026271e031597f6383f7c",
       "b42d908b9c562c062b6cef09cd6fea146f426331daaa19b4906e15156344fdee",
       "e546ee7e620ae645e90466275936b8b42d55314d857aa6d2ea29da9c25150763")
      "layout holders",
      ("ea1da7ab00678a2529e340736ae88693c3df9a9ceefe80789007873d52f591e7",
       "653c0ba3d759511bb025bf01e4c86aea1b0127a261dd595a46094fe1fc829623",
       "1dfb71d8b3de7a2fdc8b2caead067e375bff64359cfb0ba5347b9a496e5eb609")
      "layout derived",
      ("8586ec62052da2b65eed92d3526016e008ff2852a2ea4de4e12307b6d12fcd7a",
       "a4de1522d035d334b2158094fa42c9d1a8194fb6eb8a84e345295b85162ba587",
       "203caf07968e7cc82b3bd5b598e9015b63c698d470b62f741c1684797ac7604d")
      "omit when empty, plain",
      ("cd9a2e1eef52a7586c61f60276867b090230a53d28dda1d80f06d269ba5522cc",
       "bff3d445021a8a2e3a5dd5b6cc1cec4b62d8ed30711858d8f7759755df03b962",
       "f60b399b7c2901eecb7db5cd499f54426326bcd809c7a8503c489ea2bb87432f")
      "refusal corners",
      ("98249aa182e17e459fa7fa5e2a7299631e40c0bf722c06b15f7d19ee899f4f2c",
       "997a543dfeac9973342877b0cf7394a97871813c198db266fa193a96641feba4",
       "c05bae0f1710c88cc739c45ab68789ae13bed731a216c32279eae26e260f4978")
      "spec decoders",
      ("c52db876ab969ec360dcabd7cddcc145188366c0d84b901b8580c3e7a361ec0e",
       "4365ed28959cefff14d7dae9a59fe0cc6c287add54d0f5aca8c997785f26e080",
       "123cdc1a9f936775e66d36e8c26c5f741df3d83777c8454437467e3a6eb059b7")
      "wider defaults",
      ("4eb06d094528a9d094c30e40e735673aa1ec93cbae34f4a351254dc9f512139e",
       "6d7109e92e0704a744ebbcd22209a6afcc628905a7f9a2f43f587e602c80ecd1",
       "4c4d9170bd84b78ab951bc8ea00c86b433cf8a2a64d302b8930ae48ac0c963b9")
      "classify base",
      ("ca0fc0c37bd22d9ba8476ab0b34235bf4f919582f884f4f876d4a0dc1900d3db",
       "de58ab9ee24f5e26e3f303ba31635f39ab00fb17d288eb9ccf85389886656ac8",
       "4329ca18a5840482073c39eb272a209e0a0d88e02464b9fde25e2efdbee571bd")
      "parameterised records",
      ("f837708d6547c74f6a8380a6d19982624e1f39c59b5d8ee47fcc2794c0731bfe",
       "132672282fe20908fe2d04a259a32d264525068b7080fbc40d79e4e62faa8439",
       "ece6dacebf232165c3ab10dbe1b21707e0705a91bc2dc3c7405f7356ef5aeb95") ]

/// Each fixture vocabulary's F* model and proof script before the F* model carried the declarations
/// (D290), over the kinds it models (every kind, when it models none); `refused <sha>` is the SHA-256 of
/// the refusal's description.
let private fstarBefore: (string * (string * string)) list =
    [ "mini",
      ("0edc04529d1405ad4b1763a5b9d5d574d73ecbc82712fe3d413b4ce14276def6",
       "7af4f83ec41abfb4ffd61acdcccf733214b3e6be9af0e5b07fe20b6d40fb237d")
      "document",
      ("61d620bcf116ceb5778374cf0246205a39736c05dbbc8f5fc20501ca8952e487",
       "4250e13f3f2c65a45a12c48d7011c9190e425b495018fe3c6fe7335b8d4b5e90")
      "score",
      ("56e46949ffc01a0710da2e41c650b9522bf08f3c91e0a4d02c8c714b5f10def8",
       "fc3b79de406d68b893ab5f58e84e853d085efd9b3635e6a6a727c046311021d2")
      "reference",
      ("09482b4969f11b115a7bb6e06adab1981fcec30b1776d995d3b94d15d6fae1f3",
       "f722fd88720de41c79d35b64bbefc2c433f8190ba2de441df7583efd32dd5bab")
      "reference, value coverage",
      ("0d331ef08f41a83556500298e2898c299ce31d74390f3c1fa146ac9cb41c0222",
       "a4f942f1a617acae547cee4c9d8439fcb18dad9568aeeecadd75ce3b70ca7fff")
      "reference, unsorted coverage",
      ("0d331ef08f41a83556500298e2898c299ce31d74390f3c1fa146ac9cb41c0222",
       "a4f942f1a617acae547cee4c9d8439fcb18dad9568aeeecadd75ce3b70ca7fff")
      "contracts",
      ("d4b4f37b9eab2c2c487e1955e21d3ab81a695d2d1b668b6aea47b52bfa703a76",
       "85b2d543acca7be06723364154c8a3efe19fc4609e701beb1f6f61e5d3673efe")
      "derive",
      ("94013f179d2890587d046a2a2745c10dfa0b272e476aa5e02fc9186fa08dd0d2",
       "5998c2c39e4168b6a958ca5c51fc62fb6e26aaf94d45e1cad86b8961981aed3f")
      "identity",
      ("e2a8203ac28a862c92592163bb650896d60a209d4db31de980492982f51b23b6",
       "refused 9e9b542c9390f3fa98811aa17d075f7ad933f4599d94637b2a3ecc399307e6f2")
      "layout",
      ("801246be000774c286d6ca22eec0ae8667b126a308c03eff7ef4c7ed578a32bd",
       "4a398096e773277eb19ec7d948401fb8ca496bfb66c84f27ec311a19fd1be91f")
      "layout, flat twin",
      ("8fe981ed0ff7f0daa3f3367fc36340784d6363144617ce6c2e0f021cc00d5476",
       "fa9bade75d79c7a60040ebe6fdeac12c2a7a88db2e0de3cf841d6dc75d56b1a9")
      "layout, declared order",
      ("28f545ba1f72c399990c6c2b2543357a3aea77af0ac9cbf409f305bc2e47129d",
       "d781f74cdfb291352f58bf67af7bf61a156057725f2404abc6af7b866c698002")
      "layout, flat twin in declared order",
      ("829a8ad9bc79f290cf754959d650b5f34003df44f447fa2dc565cb1d5e15a56e",
       "4777d04f965b0a7fc58e0c3c39b29c2177dfe4c15be21249f56110d77de2f67b")
      "layout holders",
      ("e51ef447e9b89f46ab8123c19bc06c538c86c2a4d68ae737285f1d5be217491c",
       "a6e6d68c2a5557a18af546002d20981ffd796eb69905f26b96e23208522b0a4d")
      "layout derived",
      ("9b5a7e09e44ef9bb97fa482a8c934bbdfd45e21cd24a91c659c29fae27dc0200",
       "e9d65abe6625c919da2c46feb6017981f0557604a00506326325eadd6298139f")
      "omit when empty, plain",
      ("6016728166462c78773f9d315865b969586c837bb3b707588353a8e3246f7ff6",
       "5571e91c04d620d63406982579e2a11194fb89a38a4a5b3da7ff6fb8e3d42110")
      "refusal corners",
      ("0eef2a6de4d2b23841e58c863f1d1b0605745844b78df69549670baab45544b6",
       "fe4ac96b373fd6fe417d02c7fbf3d875f11b7902396ae6736857ba19bb5df836")
      "spec decoders",
      ("f9068dfec31ce4f4db510af78abb37e734ee05305991290f279afa12f705f5d3",
       "ec1599641030812b2a2985f7f0ed2b66a9a8222aaf4bba8d6d4826f24395e294")
      "wider defaults",
      ("e8128d084bab2334c033b43f401168d45af62df40e3b0c39e4f02bbb753d72f4",
       "5d3eb9652a9dea0883148423c0d948fef2e39b36f2faab6d61354ec77b00fb77")
      "classify base",
      ("cc30459abce54a99241d7c9d4db93977a3410874d4de0816b218c3d3c7c143b9",
       "2e8dcee74e073adf0b1e2dfc47a7c7d2aea99dd20e7d0c3d23b52caa413abf15")
      "parameterised records",
      ("f6cd7ae413a02dbe43d873cf8a22ab3eb15aeff72f19407b269beddf4951aa09",
       "d0fb1217755af835c43280c73ea154ce5bd0f2efd7ceb090474033ad24de8ed9") ]

/// Whether a vocabulary declares an alias, an enum case's alias or a presence condition.
let private declares (idl: Idl) : bool =
    let fields =
        (idl.Kinds |> List.collect _.Fields)
        @ (idl.Ops |> List.collect _.Fields)
        @ (idl.Records |> List.collect _.Fields)
        @ (idl.Unions |> List.collect (fun u -> u.Cases |> List.collect _.Fields))
        @ idl.NodeFields

    (fields
     |> List.exists (fun f -> not (List.isEmpty f.Aliases) || f.Presence.IsSome))
    || (idl.Enums
        |> List.exists (fun e -> e.Aliases |> List.exists (fun (_, a) -> not (List.isEmpty a))))

let private emitted (r: Result<string, CodegenError>) : string =
    match r with
    | Ok s -> sha256 s
    | Error e -> failtestf "refused: %s" (CodegenError.describe e)

/// An F* emission as its pin reads it: the module's SHA-256, or `refused` and the refusal's.
let private shown (r: Result<string, CodegenError>) : string =
    match r with
    | Ok s -> sha256 s
    | Error e -> "refused " + sha256 (CodegenError.describe e)

[<Tests>]
let tests =
    testList
        "Revision 723 — a vocabulary declaring no canonical-form declaration emits the TypeScript and the F* it emitted"
        [ testCase "every fixture vocabulary declaring none is pinned, and every pinned one declares none"
          <| fun _ ->
              let library =
                  ("parameterised records", ParameterisedRecordsIdl.idl)
                  :: IdlRecordParamsTests.fixtures

              let bare = library |> List.filter (snd >> declares >> not) |> List.map fst

              Expect.equal (List.sort bare) (before |> List.map fst |> List.sort) "one pin per bare fixture"

              Expect.isTrue
                  (library |> List.exists (snd >> declares))
                  "the library holds a declaring fixture, which is not pinned"

          testCase "each emits the bytes it emitted before the phase"
          <| fun _ ->
              let library =
                  ("parameterised records", ParameterisedRecordsIdl.idl)
                  :: IdlRecordParamsTests.fixtures
                  |> Map.ofList

              for name, (moduleSha, specSha, constantsSha) in before do
                  let idl = library[name]
                  let tags = idl.Kinds |> List.map _.Tag

                  Expect.equal (emitted (Gen.typescriptModule (checkedOf idl) tags)) moduleSha (name + ": the module")

                  Expect.equal
                      (emitted (Gen.typescriptModuleDerived [ Derivation.SpecDecoders ] (checkedOf idl) tags))
                      specSha
                      (name + ": the module with the collecting decoders")

                  Expect.equal
                      (emitted (Gen.typescriptModuleDerived [ Derivation.VocabularyConstants ] (checkedOf idl) tags))
                      constantsSha
                      (name + ": the module with the vocabulary constants")

          testCase "each emits the F* model and proof script it emitted before the F* model carried them"
          <| fun _ ->
              let library =
                  ("parameterised records", ParameterisedRecordsIdl.idl)
                  :: IdlRecordParamsTests.fixtures
                  |> Map.ofList

              Expect.equal
                  (fstarBefore |> List.map fst |> List.sort)
                  (before |> List.map fst |> List.sort)
                  "the same fixtures are pinned"

              for name, (modelSha, proofsSha) in fstarBefore do
                  let idl = library[name]

                  let tags =
                      match
                          FStarTarget.partition (checkedOf idl)
                          |> List.filter _.Refusal.IsNone
                          |> List.map _.Tag
                      with
                      | [] -> idl.Kinds |> List.map _.Tag
                      | modelled -> modelled

                  Expect.equal
                      (shown (FStarTarget.vocabularyModule "Probe" (checkedOf idl) tags))
                      modelSha
                      (name + ": the F* model")

                  Expect.equal
                      (shown (FStarTarget.proofsModule "ProbeProofs" "Probe" (checkedOf idl) tags))
                      proofsSha
                      (name + ": the F* proof script") ]
