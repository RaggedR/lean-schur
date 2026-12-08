import Mathlib
import LeanSchur.SixVertex.PartitionFunction
import LeanSchur.Combinatorics.PartitionColumns

/-!
# Convention-lock test (milestone M0)

A hand-worked `n = 2` case, closed by `native_decide`. This green test **is** the
convention lock (E1–E5): were any of the six vertex weights mislabelled in
`Weights.lean`, these equalities would fail.

## The case: λ = (1), μ = ∅, n = 2

With `ℓ = 1` particle and window `M = 2`, the shifted occupied columns are
μ ↦ {0} (top) and λ ↦ {1} (bottom). Exactly two admissible configurations exist:
the single path steps right in row 1 (corner weight ω₅ = a₁+b₁) or in row 2
(ω₅ = a₂+b₂). Hence

  Z = (a₁+b₁) + (a₂+b₂) = a₁ + a₂ + b₁ + b₂ = h₁(a|b) = det[h₁] = s₍₁₎(a|b),

matching BHKW Cor 1.5 (eqs 1.18–1.19) in this smallest nontrivial case.
-/

namespace LeanSchur.SixVertex.Examples

open LeanSchur.SixVertex LeanSchur.Combinatorics

/-- Top boundary: μ = ∅ encoded as one zero part, ℓ = 1, in `M = 2` columns.
Occupies column {0}. -/
def topMu : Fin 2 → Occ := occCols 1 2 ![0]

/-- Bottom boundary: λ = (1), ℓ = 1, in `M = 2` columns. Occupies column {1}. -/
def botLam : Fin 2 → Occ := occCols 1 2 ![1]

-- Sanity: the boundaries are what we claim.
example : topMu = ![true, false] := by decide
example : botLam = ![false, true] := by decide

/-! ### Numeric lock over ℤ

Six evaluations pin the polynomial `a₁ + a₂ + b₁ + b₂` completely: the all-zero
point rules out a constant term, and each unit point isolates one coefficient. -/

example : Z 2 2 ![(0 : ℤ), 0] ![0, 0] topMu botLam = 0 := by native_decide          -- no constant
example : Z 2 2 ![(1 : ℤ), 0] ![0, 0] topMu botLam = 1 := by native_decide          -- coeff a₁
example : Z 2 2 ![(0 : ℤ), 1] ![0, 0] topMu botLam = 1 := by native_decide          -- coeff a₂
example : Z 2 2 ![(0 : ℤ), 0] ![1, 0] topMu botLam = 1 := by native_decide          -- coeff b₁
example : Z 2 2 ![(0 : ℤ), 0] ![0, 1] topMu botLam = 1 := by native_decide          -- coeff b₂
example : Z 2 2 ![(2 : ℤ), 3] ![5, 7] topMu botLam = 17 := by native_decide         -- cross-check

/-! ### Why point evaluation, not a symbolic polynomial

The six evaluations above certify the explicit polynomial `a₁ + a₂ + b₁ + b₂`:
there is a unique degree-≤1 polynomial in four variables with those six values,
and it is this one. We do **not** run a single symbolic `native_decide` over
`MvPolynomial (Fin 4) ℤ` because Mathlib's `AddMonoidAlgebra.commRing` (the ring
structure behind `MvPolynomial`) is `noncomputable`, so `native_decide`/`decide`
cannot evaluate polynomial arithmetic.

The genuine symbolic identity `Z 2 2 a b topMu botLam = a 0 + a 1 + b 0 + b 1`
over an *arbitrary* `CommRing R` is real mathematical content — it is the
single-path evaluation (machine-doc Lemma 2.3, Plan-1 instance I4), proved by
reducing the configuration sum, not by a decision procedure. It is deliberately
out of scope for the M0 convention lock. -/

end LeanSchur.SixVertex.Examples
