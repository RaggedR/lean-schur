import Mathlib
import LeanSchur.SixVertex.Weights

/-!
# The partition function `Z`

Finiteness and decidability for the six-vertex model of `Weights.lean`, and the
partition function `Z` itself: the weighted sum over all boundary-matching
configurations.

Because `legalWeight` is `0` on illegal patterns (`Weights.lean`), a
configuration with any non-stone-conserving vertex contributes `0` to the sum.
So `Z` is automatically a sum over *admissible* configurations — no separate
admissibility filter is needed inside `Z`, only the boundary match.
-/

namespace LeanSchur.SixVertex

open scoped BigOperators

variable {n M : ℕ} {R : Type*} [CommRing R]

/-- A `Config` is the same data as a pair of edge-assignment functions. -/
def Config.equivProd (n M : ℕ) :
    Config n M ≃ (Fin n → Fin (M + 1) → Occ) × (Fin (n + 1) → Fin M → Occ) where
  toFun C := (C.hor, C.ver)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Config n M) := Fintype.ofEquiv _ (Config.equivProd n M).symm
instance : DecidableEq (Config n M) := (Config.equivProd n M).decidableEq

namespace Config

/-- The weight contributed by the vertex at `(i, j)`: the locked `legalWeight`
of its `(W, N, E, S)` pattern in a row with parameters `aᵢ, bᵢ`. -/
def weightAt (C : Config n M) (a b : Fin n → R) (i : Fin n) (j : Fin M) : R :=
  match C.vertexAt i j with
  | (W, N, E, S) => legalWeight (a i) (b i) W N E S

/-- The Boltzmann weight of a whole configuration: the product of the vertex
weights over the `n × M` grid. Illegal vertices zero it out. -/
def weight (C : Config n M) (a b : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j : Fin M, C.weightAt a b i j

/-- A configuration is admissible when every vertex is one of the six legal
(stone-conserving) patterns. `Z` needs no admissibility filter — `weight` already
vanishes off this set (`weight_eq_zero_of_not_admissible`) — but downstream work
(the path bijection, I3) wants it named. -/
def Admissible (C : Config n M) : Prop :=
  ∀ i j, IsLegal (C.hor i j.castSucc) (C.ver i.castSucc j) (C.hor i j.succ) (C.ver i.succ j)

instance (C : Config n M) : Decidable C.Admissible := by unfold Config.Admissible; infer_instance

/-- The weight vanishes on every non-admissible configuration: one illegal vertex
is a `0` factor in the product. -/
theorem weight_eq_zero_of_not_admissible (C : Config n M) (a b : Fin n → R)
    (h : ¬ C.Admissible) : C.weight a b = 0 := by
  unfold Config.Admissible at h
  simp only [not_forall] at h
  obtain ⟨i, j, hij⟩ := h
  rw [Config.weight]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  unfold Config.weightAt Config.vertexAt
  exact legalWeight_eq_zero_of_not_isLegal _ _ hij

/-- Boundary match: the top vertical level (`ver 0`) is `top` (encoding μ), the
bottom level (`ver n`) is `bot` (encoding λ), and both horizontal boundary edges
(`hor · 0` and `hor · M`) are empty — the finite truncation of BHKW's
`j ≪ -1` / `j ≫ 1` rule. -/
def Matches (C : Config n M) (top bot : Fin M → Occ) : Prop :=
  (∀ j, C.ver 0 j = top j) ∧
  (∀ j, C.ver (Fin.last n) j = bot j) ∧
  (∀ i, C.hor i 0 = false) ∧
  (∀ i, C.hor i (Fin.last M) = false)

instance (top bot : Fin M → Occ) (C : Config n M) : Decidable (C.Matches top bot) := by
  unfold Config.Matches; infer_instance

end Config

/-- The partition function `Z_{λ/μ}(a | b)`: the weighted sum over all
configurations whose boundary matches `top` (μ, above row 1) and `bot` (λ, below
row n). A finite element of `R`; no analysis, no limits. -/
def Z (n M : ℕ) (a b : Fin n → R) (top bot : Fin M → Occ) : R :=
  ∑ C : Config n M, if C.Matches top bot then C.weight a b else 0

/-- `Z` as a sum over the matching configurations only (same value, often handier
for rewriting). -/
theorem Z_eq_sum_filter (a b : Fin n → R) (top bot : Fin M → Occ) :
    Z n M a b top bot =
      ∑ C ∈ Finset.univ.filter (fun C : Config n M => C.Matches top bot), C.weight a b := by
  rw [Z, Finset.sum_filter]

end LeanSchur.SixVertex
