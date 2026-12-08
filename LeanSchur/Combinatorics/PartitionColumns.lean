import Mathlib

/-!
# Partitions ↔ occupied boundary columns

The finite shadow of the Maya-diagram bijection (BHKW Fig 1.1), shared with
Plan 3. A partition is given here concretely by its parts `w : Fin ℓ → ℕ`
(intended weakly decreasing, padded with zeros to a common length `ℓ`). Its
**occupied boundary columns** inside a window of `M` columns are the shifted
parts `wᵢ + (ℓ-1-i)`.

The shift `+(ℓ-1-i)` is the nonneg re-base of BHKW's `κⱼ + 1 - j`
(ledger E4): for 1-based parts `κⱼ+1-j` ranges over `κ₁ ⟩ κ₂-1 ⟩ …`; here, with
0-based `i : Fin ℓ`, part `wᵢ` lands at `wᵢ + (ℓ-1-i)`, so the largest part
`w₀` is highest and `w_{ℓ-1}` lowest, and all positions are `≥ 0`. Only the
**differences** `λᵢ - μⱼ - i + j` matter downstream (they index `hsuper` in the
Jacobi–Trudi determinant), and those are preserved by the re-base.

For a nonzero partition function, μ (top) and λ (bottom) must be encoded with the
**same** `ℓ` (same particle number) and a window `M > w₀ + ℓ - 1`.
-/

namespace LeanSchur.Combinatorics

/-- Occupied boundary columns of the partition `w : Fin ℓ → ℕ` inside an
`M`-column window: column `j` is occupied iff some shifted part `wᵢ + (ℓ-1-i)`
equals `j`. Computable (the `∃ i : Fin ℓ` is a decidable, finite search). -/
def occCols (ℓ M : ℕ) (w : Fin ℓ → ℕ) (j : Fin M) : Bool :=
  decide (∃ i : Fin ℓ, w i + (ℓ - 1 - (i : ℕ)) = (j : ℕ))

@[simp] theorem occCols_iff (ℓ M : ℕ) (w : Fin ℓ → ℕ) (j : Fin M) :
    occCols ℓ M w j = true ↔ ∃ i : Fin ℓ, w i + (ℓ - 1 - (i : ℕ)) = (j : ℕ) := by
  simp [occCols]

end LeanSchur.Combinatorics
