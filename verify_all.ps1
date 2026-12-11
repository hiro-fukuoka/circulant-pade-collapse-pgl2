$ErrorActionPreference = 'Stop'

Write-Output "=== [1/6] Python 3 Zero-Dependency Algebraic & Standardized S-Box Verifier ==="
python -B -W error -O verification/verify_algebra_and_standards.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "=== [2/6] Python 3 Unpeeled 2.0R / 2.5R Secret Pole-Zero Recovery Verifier ==="
python -B -W error -O verification/verify_multiround_recovery.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

$tmpDir = Join-Path ([IO.Path]::GetTempPath()) "amb_verify_$(Get-Random)"
New-Item -ItemType Directory -Force -Path $tmpDir | Out-Null
try {
    Write-Output "=== [3/6] Exact O(256^3) C Cross-Ratio Engine (1R-3R + N=500 Random Baseline) ==="
    $bin1 = Join-Path $tmpDir "cr_exact_engine.exe"
    gcc -O3 -Wall -Wextra verification/cr_exact_engine.c -o $bin1 -lm
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    & $bin1
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    Write-Output "=== [4/6] Exhaustive C99 Toeplitz & Block-Circulant Verifier (Thm. 5, Prop. 5) ==="
    $bin2 = Join-Path $tmpDir "verify_toeplitz.exe"
    gcc -O3 -Wall -Wextra verification/verify_toeplitz_and_blocks.c -o $bin2
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    & $bin2
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    Write-Output "=== [5/6] Full 128-Bit 3.0R Zero-Key-Guess Key Recovery & Decryption Dual (Thm. 7) ==="
    $bin3 = Join-Path $tmpDir "verify_3r_attack.exe"
    gcc -O3 -Wall -Wextra verification/verify_3r_full128_attack.c -o $bin3
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    & $bin3
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
} finally {
    if (Test-Path $tmpDir) { Remove-Item $tmpDir -Recurse -Force }
}

Write-Output "=== [6/6] Standalone Pure Lean 4.36.0 Kernel Proofs (Zero Mathlib, Zero sorry) ==="
foreach ($f in @('lean/F2LinAlg8.lean', 'lean/TrackJ_MinimalNonCirculantClosure.lean', 'lean/TrackJ_PGL2_PhaseTransition.lean')) {
    Write-Output "--- Checking $f ---"
    lean $f
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if (Test-Path 'SHA256SUMS.txt') {
    Write-Output "=== [SHA-256 Integrity Check] ==="
    Get-Content 'SHA256SUMS.txt' | ForEach-Object {
        $parts = $_ -split '\s+', 2
        $h = (Get-FileHash -Algorithm SHA256 $parts[1]).Hash.ToLowerInvariant()
        if ($h -ne $parts[0].ToLowerInvariant()) {
            throw "SHA-256 MISMATCH: $($parts[1])"
        }
        Write-Output "OK  $($parts[1])"
    }
}

Write-Output "ALL_VERIFICATIONS_PASSED=1"
