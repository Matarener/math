param(
  [string]$LeanBin = 'D:\Math\tools\lean-4.33.1-windows\bin',
  [string]$CacheDir = 'D:\Math\cache'
)
$ErrorActionPreference = 'Stop'
$env:Path = "$LeanBin;$env:Path"
if ($CacheDir) { $env:MATHLIB_CACHE_DIR = $CacheDir }
Push-Location (Join-Path $PSScriptRoot 'lean')
try {
  lake exe cache get
  if ($LASTEXITCODE -ne 0) { throw 'Could not fetch the Mathlib cache.' }
  lake build
  if ($LASTEXITCODE -ne 0) { throw 'Lean rejected the formalization.' }
  $hits = Select-String -Path 'Magnif\*.lean','Magnif.lean' -Pattern '\bsorry\b'
  if ($hits) { throw "Found sorry: $hits" }
  Write-Host 'Lean build OK, no sorry.'
} finally { Pop-Location }
Push-Location (Join-Path $PSScriptRoot 'scripts')
try {
  python luw_char2.py 2 2 --slice
  python luw_char2.py 3 2
  python luw_char2.py 2 3
  python exponents.py
} finally { Pop-Location }
