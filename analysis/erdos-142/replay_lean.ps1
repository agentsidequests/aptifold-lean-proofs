[CmdletBinding()]
param(
    [Parameter(Mandatory)]
    [string] $BuildDir
)

$ErrorActionPreference = 'Stop'
$lean = (Get-Command lean -CommandType Application | Select-Object -First 1).Source
$version = & $lean --version
if ($LASTEXITCODE -ne 0 -or $version -notmatch 'commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9') {
    throw 'This replay uses Lean 4.36.0 at commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.'
}
$version

$build = (New-Item -ItemType Directory -Path $BuildDir -Force).FullName
$oldLeanPath = $env:LEAN_PATH
$env:LEAN_PATH = "$build$([IO.Path]::PathSeparator)$oldLeanPath"
Push-Location -LiteralPath $PSScriptRoot
try {
    $first = & $lean -o (Join-Path $build 'PairedArcs.olean') PairedArcs.lean
    $firstExit = $LASTEXITCODE
    $first
    if ($firstExit -ne 0 -or $first -match 'sorryAx') {
        throw 'The paired-arc energy proof did not pass.'
    }
    $second = & $lean TorusTransfer.lean
    $secondExit = $LASTEXITCODE
    $second
    if ($secondExit -ne 0 -or $second -match 'sorryAx') {
        throw 'The torus area and integer transfer did not pass.'
    }
} finally {
    Pop-Location
    $env:LEAN_PATH = $oldLeanPath
}
