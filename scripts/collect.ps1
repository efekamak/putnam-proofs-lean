# Copies the proved proofs from a pbrun run into PutnamProofs\ and adds `#print axioms` to each.
param(
  [string]$Runs = "C:\unseen\math\PutnamSet\runs\base",
  [string]$Project = "C:\unseen\math"
)
$repo = Split-Path $PSScriptRoot -Parent
$out = Join-Path $repo "PutnamProofs"
New-Item -ItemType Directory -Force $out | Out-Null
Copy-Item (Join-Path $Project "lean-toolchain") $repo -Force
$n = 0
Get-ChildItem $Runs -Directory | ForEach-Object {
  $rec = Join-Path $_.FullName "record.json"
  if (-not (Test-Path $rec)) { return }
  $r = Get-Content $rec -Raw | ConvertFrom-Json
  if ($r.status -ne "proved") { return }
  $p = $r.problem
  $src = Join-Path $_.FullName "$p.plan.lean"
  $dst = Join-Path $out "$p.lean"
  $text = (Get-Content $src -Raw -Encoding UTF8).TrimEnd() + "`n`n#print axioms $p`n"
  [IO.File]::WriteAllText($dst, $text, (New-Object Text.UTF8Encoding $false))
  $n++
}
"$n proofs copied to $out"
"Lines to look at before publishing (paths, tool names, notes):"
Select-String -Path (Join-Path $out "*.lean") -Pattern 'unseen','C:\\','sorryfill','jev','TODO','sorry' -SimpleMatch |
  ForEach-Object { "  $($_.Filename):$($_.LineNumber): $($_.Line.Trim())" }

