import LeanSchur.SixVertex.Hsuper

/-!
# Layer 0: the skew Schur function, defined by the Jacobi–Trudi determinant

This is the second half of instance I2 of Plan 1. It is a **definition only** —
the theorem `Z = skewSchur` is milestones M1/M2 (instances I6/I7).

## Why we define `s_{λ/μ}` by the determinant

The recon (`unproven.md` §B0) confirmed Mathlib has no Schur *basis* to match
against, so there is no independent `s_{λ/μ}` to prove equal to the determinant.
Following the machine doc's recommendation, we therefore **define** the skew Schur
function to be the Jacobi–Trudi determinant

  `s_{λ/μ}(a | b) := det( h_{λᵢ − μⱼ − i + j}(a | b) )_{i,j}`

(BHKW Cor 1.5, machine-doc Theorem 3.2). This makes the final equality in Cor 1.5
definitional and sidesteps abstract Jacobi–Trudi (`unproven.md` §B1).

## The negative-index convention — a real obligation, not cosmetic

The determinant entry is indexed by `λᵢ − μⱼ − i + j`, which is **negative** below
the diagonal. Jacobi–Trudi genuinely requires `hₘ = 0` for `m < 0`. `ℕ`-truncated
subtraction would silently send those entries to `h₀ = 1` — a correctness bug. So
the index is computed in `ℤ` and `hsuper` is zero-extended to `ℤ` by `hsuperZ`.
This is a deliberate sharpening of the brief's loose `hsuper a b (λᵢ−μⱼ−i+j)`.

## Partition representation

Partitions are the lightweight `Fin ℓ → ℕ` (parts, intended weakly decreasing),
matching I1's `occCols`. A bridge to Mathlib `YoungDiagram` / `Nat.Partition` is
deferred to coordinate with Plan 3 (`plans/CONTRACT-I1.md` note 5).
-/

namespace LeanSchur.SixVertex

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `hsuper` extended to integer index by the Jacobi–Trudi convention `hₘ = 0` for
`m < 0`. (Note `(hsuper a b 0 = 1)`, so a negative index must *not* be routed
through `Int.toNat`, which would collapse to `0`.) -/
noncomputable def hsuperZ (a b : Fin n → R) (k : ℤ) : R :=
  if 0 ≤ k then hsuper a b k.toNat else 0

@[simp] theorem hsuperZ_ofNat (a b : Fin n → R) (k : ℕ) :
    hsuperZ a b (k : ℤ) = hsuper a b k := by
  rw [hsuperZ, if_pos (Int.natCast_nonneg k), Int.toNat_natCast]

@[simp] theorem hsuperZ_neg (a b : Fin n → R) {k : ℤ} (hk : k < 0) :
    hsuperZ a b k = 0 := by
  rw [hsuperZ, if_neg (not_le.mpr hk)]

/-- The skew Schur function `s_{λ/μ}(a | b)`, defined as the Jacobi–Trudi
determinant `det( h_{λᵢ − μⱼ − i + j}(a | b) )`. Entries below the diagonal with a
negative subscript vanish by the `hsuperZ` convention. -/
noncomputable def skewSchur (a b : Fin n → R) {ℓ : ℕ} (lam mu : Fin ℓ → ℕ) : R :=
  (Matrix.of fun i j : Fin ℓ =>
    hsuperZ a b ((lam i : ℤ) - (mu j : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ))).det

/-- The `1 × 1` case: `s_{(λ₀)/(μ₀)}(a | b) = h_{λ₀ − μ₀}(a | b)` (no negative index
when `μ₀ ≤ λ₀`). A sanity check that the indexing is wired up correctly. -/
theorem skewSchur_one (a b : Fin n → R) (lam mu : Fin 1 → ℕ) :
    skewSchur a b lam mu = hsuperZ a b ((lam 0 : ℤ) - (mu 0 : ℤ)) := by
  simp [skewSchur]

end LeanSchur.SixVertex
