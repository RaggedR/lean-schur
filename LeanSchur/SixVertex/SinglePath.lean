import LeanSchur.SixVertex.Paths
import LeanSchur.SixVertex.SkewSchur

/-!
# Single-path evaluation = `hsuper`  (I4, machine-doc Lemma 2.3, b = 0 slice)

This is instance I4 of Plan 1 (see `plans/WORK-BREAKDOWN-1.md`). It identifies the
weighted sum over *single* down-right lattice paths from a fixed source column `s`
to a fixed sink column `t` with the complete homogeneous symmetric function
`hₖ(a)` — the `b = 0` degeneration of the supersymmetric `hsuper a b k` built in I2.

## The combinatorial content

A monotone path `col : Fin (n+1) → Fin M` is determined by its **step vector**
`stepᵢ = colᵢ₊₁ − colᵢ ≥ 0` (`Path.step`). The steps telescope: `∑ᵢ stepᵢ = t − s`
(`Path.sum_step`), and the `b = 0` weight `∏ᵢ aᵢ^(stepᵢ)` is a monomial. So summing
over all paths with source `s` and sink `t` is summing `∏ᵢ aᵢ^(dᵢ)` over all
compositions `d` of `t − s` into `n` nonnegative parts — exactly `hₖ(a)`.

Crucially the `Fin M` ceiling never bites: a monotone sequence from `s` up to `t`
stays inside `[s, t] ⊆ [0, M)`, so a path can be reconstructed from *any* step
vector summing to `t − s` (`recon`). That makes the correspondence a genuine
weight-preserving bijection

  `{p : Path | source = s, sink = t}  ≃  finsuppAntidiag univ (t − s)`

(`Finset.sum_bij'`), and the right-hand side is `hsuper a 0 (t − s)` once
`PowerSeries.coeff_prod` unfolds the coefficient of `∏ᵢ geomSeries aᵢ`.

## Contract out (for I6)

* `singlePathSum a s t` — the weighted sum over single paths `s → t`.
* `singlePath_eq_hsuper` — `singlePathSum a s t = hsuper a 0 (t − s)` when `s ≤ t`.
* `singlePathSum_eq_zero_of_lt` — `= 0` when `t < s` (no monotone path).
* `singlePathSum_eq_hsuperZ` — the combined, index-in-`ℤ` form matching the
  Jacobi–Trudi entry `hsuperZ a 0 (t − s)` of `skewSchur`. This is the LGV matrix
  entry I6 feeds to `Matrix.det`.
-/

open PowerSeries

namespace LeanSchur.SixVertex

variable {n M : ℕ} {R : Type*} [CommRing R]

/-! ## Fintype on `Path`, so `Finset.univ` makes sense -/

instance : DecidablePred (Monotone : (Fin (n + 1) → Fin M) → Prop) := fun _ =>
  decidable_of_iff _ Fin.monotone_iff_le_succ.symm

noncomputable instance instFintypePath : Fintype (Path n M) :=
  Fintype.ofInjective
    (fun p : Path n M => (⟨p.col, p.mono⟩ : {f : Fin (n + 1) → Fin M // Monotone f}))
    (by rintro ⟨pc, pm⟩ ⟨qc, qm⟩ h; simp only [Subtype.mk.injEq] at h; subst h; rfl)

/-- Two paths are equal once their columns agree (the `mono` field is a `Prop`). -/
theorem Path.ext' {p q : Path n M} (h : p.col = q.col) : p = q := by
  cases p; cases q; cases h; rfl

/-! ## The step vector of a path and its telescoping sum -/

/-- The number of rightward steps the path takes in row `i`: `colᵢ₊₁ − colᵢ`. -/
def Path.step (p : Path n M) (i : Fin n) : ℕ :=
  (p.col i.succ : ℕ) - (p.col i.castSucc : ℕ)

/-- The `b = 0` path weight is the product of `aᵢ` over the step vector. -/
theorem Path.weight_eq_prod_step (p : Path n M) (a : Fin n → R) :
    p.weight a = ∏ i, a i ^ Path.step p i := rfl

/-- The column values of a path, extended to all of `ℕ` by clamping the level at
`n`. Monotone, agreeing with `col` on `[0, n]`; the bridge to `ℕ`-indexed
telescoping (`Finset.sum_range_tsub`). -/
def colExt (p : Path n M) (k : ℕ) : ℕ :=
  (p.col ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ : ℕ)

theorem colExt_eq (p : Path n M) (k : ℕ) (hk : k < n + 1) :
    colExt p k = (p.col ⟨k, hk⟩ : ℕ) := by
  rw [show colExt p k
        = (p.col ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ : ℕ) from rfl,
      show (⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ : Fin (n + 1)) = ⟨k, hk⟩ from by
        apply Fin.ext; show min k n = k; omega]

theorem colExt_mono (p : Path n M) : Monotone (colExt p) :=
  fun k k' h => p.mono (show (⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ : Fin (n + 1))
      ≤ ⟨min k' n, Nat.lt_succ_of_le (Nat.min_le_right k' n)⟩ from by
        show min k n ≤ min k' n; omega)

theorem colExt_zero (p : Path n M) : colExt p 0 = (p.source : ℕ) := by
  rw [colExt_eq p 0 (Nat.succ_pos n)]
  simp only [Path.source]
  exact congrArg (fun z : Fin (n + 1) => (p.col z : ℕ))
    (show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from by apply Fin.ext; simp)

theorem colExt_n (p : Path n M) : colExt p n = (p.sink : ℕ) := by
  rw [colExt_eq p n (by omega)]
  simp only [Path.sink]
  exact congrArg (fun z : Fin (n + 1) => (p.col z : ℕ))
    (show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from by apply Fin.ext; simp [Fin.val_last])

theorem step_eq_colExt (p : Path n M) (i : Fin n) :
    Path.step p i = colExt p (i.val + 1) - colExt p i.val := by
  rw [Path.step, colExt_eq p (i.val + 1) (by omega), colExt_eq p i.val (by omega)]
  rfl

/-- **Telescoping.** The steps sum to the net displacement `sink − source`. -/
theorem Path.sum_step (p : Path n M) :
    ∑ i : Fin n, Path.step p i = (p.sink : ℕ) - (p.source : ℕ) :=
  calc ∑ i : Fin n, Path.step p i
      = ∑ i : Fin n, (colExt p (i.val + 1) - colExt p i.val) :=
        Finset.sum_congr rfl (fun i _ => step_eq_colExt p i)
    _ = ∑ k ∈ Finset.range n, (colExt p (k + 1) - colExt p k) :=
        Fin.sum_univ_eq_sum_range (fun k => colExt p (k + 1) - colExt p k) n
    _ = colExt p n - colExt p 0 := Finset.sum_range_tsub (colExt_mono p) n
    _ = (p.sink : ℕ) - (p.source : ℕ) := by rw [colExt_n, colExt_zero]

/-! ## Reconstructing a path from a step vector -/

/-- Prefix sum of a step vector `l : Fin n →₀ ℕ`, as a function `ℕ → ℕ`. -/
def preSum (l : Fin n →₀ ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (if h : i < n then l ⟨i, h⟩ else 0)

theorem preSum_zero (l : Fin n →₀ ℕ) : preSum l 0 = 0 := by simp [preSum]

theorem preSum_succ (l : Fin n →₀ ℕ) (k : ℕ) :
    preSum l (k + 1) = preSum l k + (if h : k < n then l ⟨k, h⟩ else 0) := by
  rw [preSum, Finset.sum_range_succ]; rfl

theorem preSum_mono (l : Fin n →₀ ℕ) : Monotone (preSum l) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [preSum_succ]
  exact Nat.le_add_right _ _

theorem preSum_n (l : Fin n →₀ ℕ) : preSum l n = ∑ i : Fin n, l i := by
  rw [preSum, ← Fin.sum_univ_eq_sum_range (fun k => if h : k < n then l ⟨k, h⟩ else 0) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if h : (i : ℕ) < n then l ⟨(i : ℕ), h⟩ else 0) = l i
  rw [dif_pos i.2, Fin.eta]

/-- Reconstruct the unique monotone path with source `s`, whose step vector is `l`
(hence sink `t`, since `∑ l = t − s`). The `Fin M` bound is free: the prefix sums
never exceed `t < M`. -/
def recon (s t : Fin M) (hst : (s : ℕ) ≤ t) (l : Fin n →₀ ℕ)
    (hl : ∑ i, l i = (t : ℕ) - (s : ℕ)) : Path n M where
  col := fun j => ⟨(s : ℕ) + preSum l j.val, by
    have h1 : preSum l j.val ≤ preSum l n := preSum_mono l (Nat.lt_succ_iff.mp j.2)
    rw [preSum_n, hl] at h1
    have h2 := t.2
    omega⟩
  mono := fun j j' hjj' => by
    have h := preSum_mono l (show (j : ℕ) ≤ j' from hjj')
    show (s : ℕ) + preSum l j.val ≤ (s : ℕ) + preSum l j'.val
    omega

variable (s t : Fin M) (hst : (s : ℕ) ≤ t) (l : Fin n →₀ ℕ) (hl : ∑ i, l i = (t : ℕ) - (s : ℕ))

theorem recon_source : (recon s t hst l hl).source = s := by
  apply Fin.ext
  show (s : ℕ) + preSum l (0 : Fin (n + 1)).val = (s : ℕ)
  simp [preSum_zero]

theorem recon_sink : (recon s t hst l hl).sink = t := by
  apply Fin.ext
  show (s : ℕ) + preSum l (Fin.last n).val = (t : ℕ)
  rw [Fin.val_last, preSum_n, hl]
  omega

theorem recon_step (i : Fin n) : Path.step (recon s t hst l hl) i = l i := by
  rw [Path.step]
  show ((s : ℕ) + preSum l i.succ.val) - ((s : ℕ) + preSum l i.castSucc.val) = l i
  rw [Fin.val_succ, Fin.val_castSucc, preSum_succ, dif_pos i.2]
  have he : l (⟨i.val, i.2⟩ : Fin n) = l i := congrArg l (Fin.eta i i.2)
  omega

/-! ## The step-vector Finsupp of a path -/

/-- The step vector of a path packaged as a `Finsupp` (for the antidiagonal). -/
noncomputable def stepFinsupp (p : Path n M) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Path.step p)

@[simp] theorem stepFinsupp_apply (p : Path n M) (i : Fin n) :
    stepFinsupp p i = Path.step p i := rfl

/-- The prefix sum of a path's step `Finsupp`, telescoped back to a column value. -/
theorem preSum_stepFinsupp (p : Path n M) (k : ℕ) (hk : k ≤ n) :
    preSum (stepFinsupp p) k = colExt p k - colExt p 0 := by
  have key : ∀ i ∈ Finset.range k,
      (if h : i < n then (stepFinsupp p) ⟨i, h⟩ else 0) = colExt p (i + 1) - colExt p i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dif_pos (show i < n by omega), stepFinsupp_apply]
    exact step_eq_colExt p ⟨i, by omega⟩
  rw [preSum, Finset.sum_congr rfl key, Finset.sum_range_tsub (colExt_mono p)]

/-! ## The single-path weighted sum and its evaluation -/

/-- The weighted sum over single down-right paths from source `s` to sink `t`. -/
noncomputable def singlePathSum (a : Fin n → R) (s t : Fin M) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : Path n M => p.source = s ∧ p.sink = t), p.weight a

/-- `hsuper a 0 k` unfolded as a sum over compositions: the coefficient of
`∏ᵢ geomSeries aᵢ`, via `PowerSeries.coeff_prod`. -/
theorem hsuper_zero_right_eq (a : Fin n → R) (k : ℕ) :
    hsuper a (0 : Fin n → R) k
      = ∑ l ∈ Finset.finsuppAntidiag Finset.univ k, ∏ i, (a i) ^ (l i) := by
  rw [hsuper, show (0 : Fin n → R) = (fun _ => 0) from rfl, hsuperSeries_zero_right, coeff_prod]
  refine Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => ?_
  rw [coeff_geomSeries]

/-- **I4 (b = 0 slice).** The single-path sum `s → t` equals the complete
homogeneous `hₖ(a) = hsuper a 0 (t − s)`. -/
theorem singlePath_eq_hsuper (a : Fin n → R) (s t : Fin M) (hst : s ≤ t) :
    singlePathSum a s t = hsuper a (0 : Fin n → R) ((t : ℕ) - (s : ℕ)) := by
  have hstn : (s : ℕ) ≤ (t : ℕ) := hst
  rw [singlePathSum, hsuper_zero_right_eq]
  refine Finset.sum_bij'
    (fun p _ => stepFinsupp p)
    (fun l hl => recon s t hstn l (by
        have h := (Finset.mem_finsuppAntidiag.mp hl).1
        simpa using h))
    ?hi ?hj ?left ?right ?h
  case hi =>
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hsrc, hsnk⟩ := hp
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have hsum : Finset.univ.sum (stepFinsupp p) = ∑ i, Path.step p i :=
      Finset.sum_congr rfl fun i _ => stepFinsupp_apply p i
    rw [hsum, Path.sum_step, hsnk, hsrc]
  case hj =>
    intro l hl
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, recon_source _ _ _ _ _, recon_sink _ _ _ _ _⟩
  case left =>
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hsrc, -⟩ := hp
    apply Path.ext'
    funext j
    apply Fin.ext
    show (s : ℕ) + preSum (stepFinsupp p) j.val = (p.col j : ℕ)
    rw [preSum_stepFinsupp p j.val (Nat.lt_succ_iff.mp j.2), colExt_eq p j.val j.2,
        show (p.col ⟨j.val, j.2⟩ : ℕ) = (p.col j : ℕ) from
          congrArg (fun z => (p.col z : ℕ)) (Fin.eta j j.2), colExt_zero]
    have e2 : (p.source : ℕ) = (s : ℕ) := by rw [hsrc]
    have hge0 : (p.source : ℕ) ≤ (p.col j : ℕ) := p.mono (Fin.zero_le j)
    omega
  case right =>
    intro l hl
    apply Finsupp.ext
    intro i
    rw [stepFinsupp_apply]
    exact recon_step _ _ _ _ _ i
  case h =>
    intro p _
    rw [Path.weight_eq_prod_step]
    exact Finset.prod_congr rfl fun i _ => by rw [stepFinsupp_apply]

/-- No monotone path has `sink < source`, so the single-path sum vanishes there. -/
theorem singlePathSum_eq_zero_of_lt (a : Fin n → R) (s t : Fin M) (hts : t < s) :
    singlePathSum a s t = 0 := by
  rw [singlePathSum]
  have hempty : Finset.univ.filter (fun p : Path n M => p.source = s ∧ p.sink = t) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _
    rintro ⟨hsrc, hsnk⟩
    have h0 : (p.source : Fin M) ≤ p.sink := p.mono (Fin.zero_le _)
    rw [hsrc, hsnk] at h0
    exact absurd h0 (not_le.mpr hts)
  rw [hempty, Finset.sum_empty]

/-- **The I6 contract.** The single-path sum equals the `ℤ`-indexed Jacobi–Trudi
entry `hsuperZ a 0 (t − s)` — with the negative case (`t < s`) folded in by
`hsuperZ`'s zero-extension. This is the LGV matrix entry. -/
theorem singlePathSum_eq_hsuperZ (a : Fin n → R) (s t : Fin M) :
    singlePathSum a s t = hsuperZ a (0 : Fin n → R) ((t : ℤ) - (s : ℤ)) := by
  by_cases h : s ≤ t
  · have hstn : (s : ℕ) ≤ (t : ℕ) := h
    rw [singlePath_eq_hsuper a s t h, hsuperZ, if_pos (by omega)]
    congr 1
    omega
  · have hts : t < s := not_le.mp h
    rw [singlePathSum_eq_zero_of_lt a s t hts, hsuperZ, if_neg (by
      have : (t : ℕ) < (s : ℕ) := hts
      omega)]

end LeanSchur.SixVertex
