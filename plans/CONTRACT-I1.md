# Contract out — I1 (Scaffold & convention lock, milestone M0)

**Status: DONE.** `lake build` is green and `sorry`-free (8660 jobs). The six
`native_decide` convention-lock checks in `LeanSchur/SixVertex/Examples.lean`
pass. This file is the interface the next instances (I2–I8) `import` and build on
— the Lean *signatures*, not the proofs. Read this plus your own section of
`WORK-BREAKDOWN-1.md`; you do **not** need to re-read the I1 proofs.

---

## How to build

```bash
cd ~/git/lean-schur
lake exe cache get      # once, if oleans are missing (downloads Mathlib cache)
lake build
```

- **Toolchain pin:** Lean `v4.32.0`, Mathlib `@ v4.32.0` (manifest commit
  `81a5d257c8e4`). This is the clean release of the recon's `v4.32.0-rc1` line
  (`unproven.md` §B0 / PLAN-1 §D8, recon commit `afaac56714`), so the §D8 symbol
  table applies essentially verbatim. **Do not bump the pin casually** — all
  instances share one `lake-manifest.json`. If a symbol you need is missing at
  this tag, re-verify against `v4.32.0` and note it, rather than silently moving.
- Each `LeanSchur/*` file does `import Mathlib` (whole library). First compile of
  each is ~75–90 s (environment load), fully cached thereafter. If you want
  faster iteration, trim to specific `Mathlib.*` imports — but beware the module
  paths moved since the recon (e.g. `Mathlib.Algebra.BigOperators.Group.Finset`
  and `Mathlib.Data.Matrix.Notation` do **not** exist under these names at
  v4.32.0). `import Mathlib` sidesteps that entirely.

---

## The locked convention (E1–E5) — the single source of truth

An edge carries `Occ := Bool`: **`true` = occupied** (black go-stone / path
step), **`false` = empty**. At a vertex the four edges are `(W, N, E, S)`. From
BHKW fig (1.13), p.5:

| ωᵢ | weight | W | N | E | S | picture            |
|----|--------|---|---|---|---|--------------------|
| ω₁ | 1      | ○ | ○ | ○ | ○ | empty              |
| ω₂ | bᵢ     | ● | ● | ● | ● | full               |
| ω₃ | 1      | ○ | ● | ○ | ● | vertical through   |
| ω₄ | aᵢ     | ● | ○ | ● | ○ | horizontal through |
| ω₅ | aᵢ+bᵢ  | ● | ○ | ○ | ● | turn W→S           |
| ω₆ | 1      | ○ | ● | ● | ○ | turn N→E           |

- Conservation `W + N = E + S` holds for all six (`isLegal_conserves`); paths
  flow **down and right** (in from N/W, out by S/E).
- Free-fermion: ω₁ω₂ + ω₃ω₄ − ω₅ω₆ = b + a − (a+b) = 0 (`freeFermion`).
- **Orientation.** `Config` rows are `Fin n`, top-to-bottom: row `i` has
  parameters `aᵢ, bᵢ`; its **north** edge is vertical level `i` and its **south**
  edge is level `i+1`. Vertical levels are `Fin (n+1)`, increasing downward:
  **`ver 0` is the top boundary (μ)**, **`ver (Fin.last n)` is the bottom
  boundary (λ)**. Both horizontal boundary edges (`hor · 0`, `hor · (Fin.last M)`)
  are empty.
- **Boundary = shifted partitions.** Column `κⱼ + 1 - j`; re-based nonneg in
  `occCols` as `κᵢ + (ℓ-1-i)` (0-based `i`). Only differences
  `λᵢ − μⱼ − i + j` matter downstream, and the re-base preserves them.

The `native_decide` lock (λ=(1), μ=∅, n=2 ⇒ Z = a₁+a₂+b₁+b₂ = s₍₁₎(a|b)) is the
regression guard that none of this drifts. If you change any weight, that test
goes red.

---

## API (final names)

All under `namespace LeanSchur.SixVertex` unless noted. `R` is any `CommRing`.

### `LeanSchur/SixVertex/Weights.lean`
```lean
abbrev Occ := Bool

structure Config (n M : ℕ) where
  hor : Fin n → Fin (M + 1) → Occ      -- hor i j : edge left of column j, row i
  ver : Fin (n + 1) → Fin M → Occ      -- ver i j : vertical level i, column j

def Config.vertexAt (C : Config n M) (i : Fin n) (j : Fin M) : Occ × Occ × Occ × Occ
  -- = (W, N, E, S) = (hor i j.castSucc, ver i.castSucc j, hor i j.succ, ver i.succ j)

def legalWeight (a b : R) : Occ → Occ → Occ → Occ → R   -- six weights; 0 off the six
def IsLegal : Occ → Occ → Occ → Occ → Prop              -- the six patterns; Decidable
instance (W N E S : Occ) : Decidable (IsLegal W N E S)

theorem isLegal_conserves {W N E S} (h : IsLegal W N E S) :
    W.toNat + N.toNat = E.toNat + S.toNat
theorem freeFermion (a b : R) :                         -- ω₁ω₂+ω₃ω₄−ω₅ω₆ = 0
    legalWeight a b false false false false * legalWeight a b true true true true
      + legalWeight a b false true false true * legalWeight a b true false true false
      - legalWeight a b true false false true * legalWeight a b false true true false = 0
theorem legalWeight_eq_zero_of_not_isLegal (a b : R) {W N E S}
    (h : ¬ IsLegal W N E S) : legalWeight a b W N E S = 0
```

### `LeanSchur/SixVertex/PartitionFunction.lean`
```lean
def Config.equivProd (n M) : Config n M ≃ (Fin n → Fin (M+1) → Occ) × (Fin (n+1) → Fin M → Occ)
instance : Fintype (Config n M)
instance : DecidableEq (Config n M)

def Config.weightAt (C : Config n M) (a b : Fin n → R) (i : Fin n) (j : Fin M) : R
def Config.weight   (C : Config n M) (a b : Fin n → R) : R        -- ∏ᵢ ∏ⱼ weightAt
def Config.Admissible (C : Config n M) : Prop                      -- every vertex IsLegal
instance (C : Config n M) : Decidable C.Admissible
theorem Config.weight_eq_zero_of_not_admissible (C) (a b) (h : ¬ C.Admissible) :
    C.weight a b = 0

def Config.Matches (C : Config n M) (top bot : Fin M → Occ) : Prop
  -- ver 0 = top (μ), ver (last) = bot (λ), hor · 0 = false, hor · (last) = false
instance (top bot) (C : Config n M) : Decidable (C.Matches top bot)

def Z (n M : ℕ) (a b : Fin n → R) (top bot : Fin M → Occ) : R      -- Σ_C [Matches] weight
theorem Z_eq_sum_filter (a b) (top bot) :
    Z n M a b top bot = ∑ C ∈ univ.filter (·.Matches top bot), C.weight a b
```

### `LeanSchur/Combinatorics/PartitionColumns.lean`  (shared with Plan 3)
```lean
namespace LeanSchur.Combinatorics
def occCols (ℓ M : ℕ) (w : Fin ℓ → ℕ) (j : Fin M) : Bool   -- occupied iff ∃ i, wᵢ+(ℓ-1-i)=j
theorem occCols_iff ... : occCols ℓ M w j = true ↔ ∃ i, w i + (ℓ-1-i) = j
```

---

## Notes & caveats for downstream

1. **`Z` has no admissibility filter** — `legalWeight = 0` off the six legal
   patterns, so `weight` already vanishes on inadmissible configs
   (`weight_eq_zero_of_not_admissible`). `Z` only filters on the boundary.
2. **Same particle number.** For `Z ≠ 0`, encode μ (top) and λ (bottom) with the
   **same `ℓ`** (pad with zero parts) and a window `M > w₀ + ℓ - 1`. Different ℓ
   ⇒ stone conservation fails globally ⇒ `Z = 0`.
3. **No symbolic `native_decide`.** `MvPolynomial`'s `CommRing`
   (`AddMonoidAlgebra.commRing`) is `noncomputable`; `decide`/`native_decide`
   cannot evaluate polynomial arithmetic. The convention lock is therefore point
   evaluation over `ℤ`. The genuine symbolic identity
   `Z 2 2 a b topMu botLam = a 0 + a 1 + b 0 + b 1` over arbitrary `R` is **I4**'s
   single-path evaluation, not a scaffold check.
4. **Axiom footprint.** `freeFermion` uses only `propext`. The `Examples`
   evaluations additionally use `Lean.ofReduceBool` (the `native_decide` axiom) —
   expected for a computational smoke test.
5. **Partition representation.** I1 uses the lightweight `w : Fin ℓ → ℕ` (parts,
   intended weakly decreasing). A bridge to Mathlib `YoungDiagram` / `Nat.Partition`
   is deferred; coordinate with whoever takes Plan 3 before fixing it, since
   `PartitionColumns` is shared.
6. **`M`-independence of `Z`** (above the bound) is stated nowhere yet; fix one
   `M` per use. Worth a lemma later if a proof needs to vary `M`.

## Not done in I1 (by design)
`hsuper` / `skewSchur` (I2), paths & the config↔paths bijection (I3), single-path
= hsuper (I4), LGV (I5), the determinant collapse (I6/I7), Yang–Baxter (I8). No
infinite Fock space, no Maya diagrams (that is Plan 3).
