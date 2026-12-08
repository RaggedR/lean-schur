import Mathlib
import LeanSchur.SixVertex.Weights
import LeanSchur.SixVertex.PartitionFunction

/-!
# Lattice paths and the non-intersecting-sum form of `Z` at `b = 0`  (I3, b=0 slice)

This file is the `b = 0` slice of machine-doc **Lemma 2.2** (the config ↔ paths
step on Route A). It is the recommended first milestone (M1): at `b = 0` the whole
construction simplifies, because the "crossing" vertex carries weight `b`.

## The two structural facts

Paths flow **down and to the right** (in from N/W, out by S/E; `Weights.lean`).

* **Non-intersecting ⟺ no ω₂.** Two paths meet at a vertex only by both passing
  through it: two incoming (W and N) and two outgoing (E and S) edges all
  occupied — exactly the full pattern `ω₂ = (true, true, true, true)`. So
  "vertex-disjoint" is the *local, decidable* condition "ω₂ never occurs"
  (`Config.Nonintersecting`).
* At `b = 0` the weight of ω₂ is `b = 0`. So any configuration containing a
  crossing contributes `0` to `Z`. Together with I1's
  `weight_eq_zero_of_not_admissible`, a **nonzero-weight** boundary-matching
  configuration is automatically admissible *and* non-intersecting.

Hence the headline `Z_eq_nonintersecting_sum` is not a weighted bijection-with-
signs (that is only needed once `b ≠ 0`, via the free-fermion crossing resolution
of Naprienko Prop A.2 — deferred to I7 / I3b); at `b = 0` it is a **sum
restriction that drops zero terms** (`Finset.sum_subset`).

## A single path = a weakly-increasing column sequence

A down-right path crosses each of the `n+1` vertical levels exactly once, at a
column weakly increasing in the level. That is the `Path` encoding below; its
`b = 0` per-row weight is `aᵢ ^ (col (i+1) − col i)`, the shape I4 identifies
with the complete homogeneous `hₖ`.
-/

namespace LeanSchur.SixVertex

open scoped BigOperators

variable {n M : ℕ} {R : Type*} [CommRing R]

namespace Config

/-- A configuration **has a crossing** when some vertex is the full pattern
`ω₂ = (true, true, true, true)`: two paths passing through the same vertex.
This is the only way two down-right paths can share a vertex. -/
def HasCrossing (C : Config n M) : Prop :=
  ∃ i j, C.vertexAt i j = (true, true, true, true)

instance (C : Config n M) : Decidable C.HasCrossing := by
  unfold HasCrossing; infer_instance

/-- A configuration is **non-intersecting** when no vertex is the crossing ω₂:
the occupied edges form vertex-disjoint paths. -/
def Nonintersecting (C : Config n M) : Prop := ¬ C.HasCrossing

instance (C : Config n M) : Decidable C.Nonintersecting := by
  unfold Nonintersecting; infer_instance

end Config

/-- **ω₂ has weight `b`, which is `0` here.** The vertex contribution of a full
`(true, true, true, true)` vertex vanishes at `b = 0`. -/
theorem weightAt_eq_zero_of_full (C : Config n M) (a : Fin n → R) {i : Fin n}
    {j : Fin M} (h : C.vertexAt i j = (true, true, true, true)) :
    C.weightAt a (0 : Fin n → R) i j = 0 := by
  unfold Config.weightAt
  rw [h]
  simp [legalWeight]

/-- At `b = 0`, any configuration with a crossing contributes `0` to the weight:
the crossing vertex is a `0` factor in the product (mirror of I1's
`weight_eq_zero_of_not_admissible`). -/
theorem weight_eq_zero_of_hasCrossing (C : Config n M) (a : Fin n → R)
    (h : C.HasCrossing) : C.weight a (0 : Fin n → R) = 0 := by
  obtain ⟨i, j, hij⟩ := h
  rw [Config.weight]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  exact weightAt_eq_zero_of_full C a hij

/-- **The I3 contract (b = 0 slice).** The partition function at `b = 0` is the
weighted sum over boundary-matching configurations that are *admissible* and
*non-intersecting* — i.e. over non-intersecting families of lattice paths. The
configurations dropped by the stronger filter (inadmissible, or containing a
crossing) all have weight `0`, so the two sums agree. -/
theorem Z_eq_nonintersecting_sum (a : Fin n → R) (top bot : Fin M → Occ) :
    Z n M a (0 : Fin n → R) top bot =
      ∑ C ∈ Finset.univ.filter
          (fun C : Config n M => C.Matches top bot ∧ C.Admissible ∧ C.Nonintersecting),
        C.weight a (0 : Fin n → R) := by
  rw [Z_eq_sum_filter]
  refine (Finset.sum_subset ?_ ?_).symm
  · -- the stronger filter is a subset of `Matches`
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact hC.1
  · -- every dropped configuration has weight 0
    intro C hCt hCs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hCt hCs
    rw [not_and] at hCs
    have h2 := hCs hCt
    by_cases hadm : C.Admissible
    · have hcross : C.HasCrossing := by
        rw [not_and] at h2
        have hni := h2 hadm
        rwa [Config.Nonintersecting, not_not] at hni
      exact weight_eq_zero_of_hasCrossing C a hcross
    · exact Config.weight_eq_zero_of_not_admissible C a (0 : Fin n → R) hadm

/-! ## Lattice paths (vocabulary for I4 / I5)

A single down-right path crosses each of the `n+1` vertical levels exactly once,
at a column weakly increasing in the level. This is the encoding I4 uses to
identify a single-path weighted sum with the complete homogeneous `hₖ`, and the
object the LGV determinant of I5 is indexed by. These are definitions only; the
config ↔ path-family bridge is I3's stretch target / I3b. -/

/-- A single down-right lattice path on the `n × M` grid, encoded by the column
`col i` it occupies at vertical level `i : Fin (n+1)`. Weakly increasing because
the path only ever moves right. Level `0` is the top boundary, level `n` the
bottom. -/
structure Path (n M : ℕ) where
  /-- The column occupied at each vertical level. -/
  col : Fin (n + 1) → Fin M
  /-- The path moves only down and to the right. -/
  mono : Monotone col

namespace Path

/-- The source column: where the path meets the top boundary (level `0`). -/
def source (p : Path n M) : Fin M := p.col 0

/-- The sink column: where the path meets the bottom boundary (level `n`). -/
def sink (p : Path n M) : Fin M := p.col (Fin.last n)

/-- The `b = 0` Boltzmann weight of a single path: `∏ᵢ aᵢ ^ (colᵢ₊₁ − colᵢ)`.
In row `i` the path takes `col i.succ − col i.castSucc` horizontal steps, each of
weight `aᵢ` (the turn vertex ω₅ has weight `aᵢ + bᵢ = aᵢ` here). The `b`-correction
`(1 + z bᵢ)` is the generalisation handled by I4 / I7. -/
def weight (p : Path n M) (a : Fin n → R) : R :=
  ∏ i : Fin n, a i ^ ((p.col i.succ : ℕ) - (p.col i.castSucc : ℕ))

end Path

/-- A family of `ℓ` lattice paths, indexed by `Fin ℓ`. -/
abbrev PathFamily (n M ℓ : ℕ) := Fin ℓ → Path n M

namespace PathFamily

/-- A path family is **non-intersecting** (Lindström–Gessel–Viennot
vertex-disjoint) when, in every row `i`, the lower path's *bottom* column stays
strictly left of the upper path's *top* column: `(F k).col i.succ < (F k').col
i.castSucc` for `k < k'`. This "staircase"/drop condition is what forbids paths
*touching* between levels, not merely being ordered at each level.

**Note (correction).** This was previously stated as per-level strict order
`∀ i, StrictMono (k ↦ (F k).col i)`, which is **too weak**: e.g. the paths
`0→1` and `1→2` are strictly ordered at every level yet touch at column 1, and
counting such families breaks the LGV determinant identity (`det = 0` but the
family sum `≠ 0`; concretely `s₍₁,₁₎` of one variable is `0`). The drop condition
below is the correct one, and it implies per-level strict order for `n ≥ 1`
(by monotonicity: `col_k i < col_k i.succ < col_{k'} i`). -/
def Nonintersecting {ℓ : ℕ} (F : PathFamily n M ℓ) : Prop :=
  ∀ (i : Fin n) (k k' : Fin ℓ), k < k' → (F k).col i.succ < (F k').col i.castSucc

/-- The source columns of a family (its top-boundary occupied columns). -/
def sources {ℓ : ℕ} (F : PathFamily n M ℓ) : Fin ℓ → Fin M := fun k => (F k).source

/-- The sink columns of a family (its bottom-boundary occupied columns). -/
def sinks {ℓ : ℕ} (F : PathFamily n M ℓ) : Fin ℓ → Fin M := fun k => (F k).sink

/-- The `b = 0` weight of a path family: the product of its paths' weights. -/
def weight {ℓ : ℕ} (F : PathFamily n M ℓ) (a : Fin n → R) : R :=
  ∏ k : Fin ℓ, (F k).weight a

end PathFamily

/-! ## Smoke test (teeth): the `n = 2`, λ = (1), μ = ∅ case at `b = 0`

Reuses I1's convention-lock fixture (`Examples.lean`): μ ↦ column {0} on top,
λ ↦ column {1} on bottom. The hand-worked combinatorics say there are exactly two
boundary-matching admissible configurations — the single path turns right in row 1
or in row 2 — and both are non-intersecting (one particle cannot cross itself). So
the `Matches ∧ Admissible ∧ Nonintersecting` filter has card `2`, and at `b = 0`
the partition function loses its `b`-dependence: `Z = a₁ + a₂`. These are
*independent* of `Z_eq_nonintersecting_sum`: were `Nonintersecting` mis-specified,
the card would change. -/
section Smoke

/-- μ = ∅ (one zero part) in `M = 2` columns: occupied column {0}. -/
private def topMu : Fin 2 → Occ := ![true, false]
/-- λ = (1) in `M = 2` columns: occupied column {1}. -/
private def botLam : Fin 2 → Occ := ![false, true]

/-- Exactly two non-intersecting admissible matching configs — the two single
paths. Independent teeth on the `Nonintersecting` predicate. -/
example :
    (Finset.univ.filter (fun C : Config 2 2 =>
        C.Matches topMu botLam ∧ C.Admissible ∧ C.Nonintersecting)).card = 2 := by
  native_decide

/-- At `b = 0` the partition function is `a₁ + a₂` (the `b`-terms vanish). -/
example : Z 2 2 ![(2 : ℤ), 3] (0 : Fin 2 → ℤ) topMu botLam = 5 := by native_decide
example : Z 2 2 ![(1 : ℤ), 0] (0 : Fin 2 → ℤ) topMu botLam = 1 := by native_decide  -- coeff a₁
example : Z 2 2 ![(0 : ℤ), 1] (0 : Fin 2 → ℤ) topMu botLam = 1 := by native_decide  -- coeff a₂

end Smoke

end LeanSchur.SixVertex
