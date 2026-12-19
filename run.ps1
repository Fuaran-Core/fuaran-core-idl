#Requires -Version 7.0
<#
.SYNOPSIS
    Check the Fuaran.Core.Idl repository: tools, publication boundary, Fantomas formatting check,
    build, package packing (XML docs, symbols, fable/ sources on Idl), multi-host & API/wire surface
    tests, and the F* proof leg.
#>
[CmdletBinding()]
param(
    [ValidateSet('Debug', 'Release')]
    [string] $Configuration = 'Debug',
    [string] $Lane = 'full',
    [switch] $Proofs,
    [switch] $SkipBoundary,
    [switch] $SkipFormat,
    [switch] $SkipBuild,
    [switch] $SkipTests,
    [switch] $SkipProofs,
    [ValidateRange(1, 9)]
    [int] $ProofRuns = 1,
    [switch] $Strict,
    [string] $KitAsset
)

$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)
$null = $Lane

function Write-Stage([string] $Name) { Write-Host "`n=== $Name ===" -ForegroundColor Cyan }
$skipped = [System.Collections.Generic.List[string]]::new()
function Write-Skip([string] $Name, [string] $Why) {
    $skipped.Add($Name)
    Write-Host "`n=== ${Name}: SKIPPED ($Why) ===" -ForegroundColor Yellow
}

function Stop-OnFailure([string] $Name) {
    if ($global:LASTEXITCODE -ne 0) {
        Write-Host "FAIL - $Name (exit $global:LASTEXITCODE)" -ForegroundColor Red
        exit $global:LASTEXITCODE
    }
    Write-Host "PASS - $Name" -ForegroundColor Green
}

$packages = @(
    'Fuaran.Core.Idl',
    'Fuaran.Core.Idl.Grammar',
    'Fuaran.Core.Idl.Codegen',
    'Fuaran.Core.Idl.Cli'
)

# When -Proofs is passed explicitly with no other stage flags, run the proof leg directly if requested,
# or ensure proofs are not skipped.
$runProofs = (-not $SkipProofs) -or $Proofs

# 1. tools
Write-Stage 'tools'
$global:LASTEXITCODE = 0
dotnet tool restore
Stop-OnFailure 'tools'

# 2. boundary
if ($SkipBoundary) {
    Write-Skip 'boundary' '-SkipBoundary'
}
else {
    Write-Stage 'boundary'
    $global:LASTEXITCODE = 0
    & (Join-Path $PSScriptRoot 'gates/check-publication-boundary.ps1')
    Stop-OnFailure 'boundary'
}

# 3. format
if ($SkipFormat) {
    Write-Skip 'format' '-SkipFormat'
}
else {
    Write-Stage 'format'
    $global:LASTEXITCODE = 0
    dotnet fantomas --check src tests
    Stop-OnFailure 'format'
}

# 4. build
if ($SkipBuild) {
    Write-Skip 'build' '-SkipBuild'
}
else {
    Write-Stage "build ($Configuration)"
    $global:LASTEXITCODE = 0
    dotnet build Fuaran.Core.Idl.slnx --nologo -c $Configuration -m:1 -nr:false -p:UseSharedCompilation=false
    Stop-OnFailure "build ($Configuration)"
}

# 5. pack & tests
if ($SkipTests) {
    Write-Skip 'tests' '-SkipTests'
}
else {
    Write-Stage "pack & tests ($Configuration)"
    $packOut = Join-Path 'artifacts' 'pack'
    if (Test-Path -LiteralPath $packOut) { Remove-Item -LiteralPath $packOut -Recurse -Force }
    foreach ($package in $packages) {
        $global:LASTEXITCODE = 0
        $project = Join-Path 'src' $package "$package.fsproj"
        if ($SkipBuild) {
            dotnet pack $project -c $Configuration -o $packOut --nologo -m:1 -nr:false -p:UseSharedCompilation=false
        }
        else {
            dotnet pack $project -c $Configuration -o $packOut --nologo --no-build -m:1 -nr:false -p:UseSharedCompilation=false
        }
        Stop-OnFailure "pack src/$package"
    }

    $global:LASTEXITCODE = 0
    if ($SkipBuild) {
        dotnet run --project tests/Fuaran.Core.Idl.Tests -c $Configuration -- --summary
    }
    else {
        dotnet run --project tests/Fuaran.Core.Idl.Tests -c $Configuration --no-build -- --summary
    }
    Stop-OnFailure 'tests (Fuaran.Core.Idl.Tests)'
}

# 6. proofs
if (-not $runProofs) {
    Write-Skip 'proofs' '-SkipProofs'
}
else {
    Write-Stage 'proofs'
    $legArgs = @('-Runs', $ProofRuns, '-SkipOracleHost')
    if ($Strict) { $legArgs += '-Strict' }
    if ($KitAsset) { $legArgs += @('-KitAsset', $KitAsset) }
    $global:LASTEXITCODE = 0
    pwsh -NoProfile -File (Join-Path 'proofs' 'check.ps1') @legArgs
    Stop-OnFailure 'proofs'
}

if ($skipped.Count -gt 0) {
    Write-Host "`nEvery stage that ran passed. SKIPPED, and not checked by this run: $($skipped -join ', ')." -ForegroundColor Yellow
}
else {
    Write-Host "`nEvery stage passed." -ForegroundColor Green
}
exit 0
