import Mathlib
import LeanSchur.SixVertex.Paths
import LeanSchur.SixVertex.SinglePath

/-!
# Layer 3: the Lindström–Gessel–Viennot determinant collapse  (I5, machine-doc Lemma 3.1)

This file builds the **Lindström–Gessel–Viennot (LGV)** lemma for the lattice
paths of `Paths.lean` (I3): the determinant of the single-path matrix equals the
signed sum over non-intersecting path families, and — for sources/sinks in
general position — the *unsigned* sum over non-intersecting families. This is the
engine that turns I3's non-intersecting-family sum into the Jacobi–Trudi
determinant of I6 (Cor 1.5 at `b = 0`).

Mathlib `@ v4.32.0` has **no** LGV lemma (checked: no `lindstrom`/`gessel`/
`viennot`/`nonintersecting`). It is assembled here from `Matrix.det_apply`
(determinant = signed sum over permutations), `Finset.prod_sum` (distribute a
product of sums over the choice functions), and `Finset.sum_ninvolution` (the
sign-reversing involution that cancels the intersecting families). The
architecture — a path matrix, a determinant expansion into signed path families,
and an abstract sign-reversing-cancellation certificate — mirrors
`PerAlexandersson/LeanLGV` (Apache-2.0; studied, not vendored: it is pinned to
Lean 4.34, incompatible with our 4.32).

## The two-phase structure

* **`det_pathMatrix_eq_sum_signedSystem`** expands the determinant as a sum over
  *all* signed path systems. This is unconditional and is the "easy half".
* **`lgv_of_signReversing`** cancels the intersecting systems, given a
  sign-reversing involution on them as a hypothesis (the *certificate*). The
  concrete involution (the first-crossing column-suffix swap) is the hard
  geometric content; it is supplied in Phase 2 below / deferred to I5b.
* **`lgv`** is the general-position corollary: for strictly monotone sources and
  sinks, a non-intersecting system is forced to realise the identity
  permutation, so the signed sum collapses to the plain non-intersecting
  `PathFamily` sum of I3.

Everything is at `b = 0` only through I3's `Path.weight`; the determinant
collapse itself is weight-agnostic and is reused when `b` is turned on (I7).
-/

namespace LeanSchur.SixVertex

open scoped BigOperators
open Equiv (Perm)

variable {n M ℓ : ℕ} {R : Type*} [CommRing R]

/-! ## The single-path matrix

`Fintype (Path n M)` and `DecidablePred (Monotone)` are reused from
`SinglePath.lean` (I4), which defines the same instances for its `singlePathSum`.
We do not re-declare them here, so that there is a single canonical `Fintype`
instance on `Path` across I4 and I5 (a shared instance `Fintype (Path n M)` that
ideally belongs in I3's `Paths.lean`; see `CONTRACT-I5.md`). -/

/-- The **single-path matrix**: entry `(i, j)` is the sum of the `b = 0` weights
of all single paths from source column `s j` to sink column `t i`. Its
determinant is what LGV computes. -/
noncomputable def pathMatrix (s t : Fin ℓ → Fin M) (a : Fin n → R) :
    Matrix (Fin ℓ) (Fin ℓ) R :=
  Matrix.of fun i j =>
    ∑ p : {p : Path n M // p.source = s j ∧ p.sink = t i}, p.1.weight a

/-! ## Signed path systems

A **path system** for a permutation `σ` assigns to each sink index `i` a single
path from source `s i` to sink `t (σ i)` — exactly the shape produced by
expanding `∏ i, (pathMatrix) (σ i) i`. A **signed system** pairs `σ` with such a
system; its weight carries the sign of `σ`. -/

/-- A path system realising permutation `σ`: for each `i`, a path `s i ⟶ t (σ i)`.
`n` is explicit because it is not pinned by `s`, `t`, `σ` (which fix only `ℓ`, `M`). -/
abbrev PathSystem (n : ℕ) {M ℓ : ℕ} (s t : Fin ℓ → Fin M) (σ : Perm (Fin ℓ)) : Type :=
  ∀ i : Fin ℓ, {p : Path n M // p.source = s i ∧ p.sink = t (σ i)}

/-- A signed path system: a permutation together with a system realising it. -/
abbrev SignedSystem (n : ℕ) {M ℓ : ℕ} (s t : Fin ℓ → Fin M) : Type :=
  Σ σ : Perm (Fin ℓ), PathSystem n s t σ

/-- The signed weight of a signed system: `sign σ • ∏ᵢ weight(pathᵢ)`. -/
noncomputable def signedWeight (s t : Fin ℓ → Fin M) (a : Fin n → R)
    (F : SignedSystem n s t) : R :=
  Perm.sign F.1 • ∏ i, (F.2 i).1.weight a

/-! ## The determinant expansion (the unconditional "easy half")

Expanding the determinant by permutations (`Matrix.det_apply`) and distributing
each product of column sums over its choice functions (`Fintype.prod_sum`) writes
the determinant as a single signed sum over *all* path systems — intersecting or
not. No cancellation yet; this step is purely algebraic. -/

/-- `det (pathMatrix s t a) = ∑ signed systems, signedWeight`. -/
theorem det_pathMatrix_eq_sum_signedSystem (s t : Fin ℓ → Fin M) (a : Fin n → R) :
    (pathMatrix s t a).det = ∑ F : SignedSystem n s t, signedWeight s t a F := by
  classical
  rw [Matrix.det_apply]
  simp_rw [pathMatrix, Matrix.of_apply, Fintype.prod_sum, Finset.smul_sum]
  rw [Finset.sum_sigma', Finset.univ_sigma_univ]
  rfl

/-! ## The sign-reversing cancellation certificate

The intersecting systems cancel in pairs. Packaged abstractly: over any finite
type, a weight that is pairwise cancelled by a fixed-point-free involution sums to
zero. This is the additive sign-reversing-involution principle
(`Finset.sum_ninvolution`); it mirrors LeanLGV's
`sum_eq_zero_of_sign_reversing_involution`. The involution itself — the geometric
content — is supplied by the caller (Phase 2 / I5b). -/

/-- **Sign-reversing cancellation.** If `swap` pairs each `b` with one of opposite
weight (`w b + w (swap b) = 0`), is fixed-point-free wherever the weight is
nonzero, and is an involution, then `∑ b, w b = 0`. -/
theorem sum_eq_zero_of_signReversing {Bad : Type*} [Fintype Bad]
    (w : Bad → R) (swap : Bad → Bad)
    (hcancel : ∀ b, w b + w (swap b) = 0)
    (hfixed : ∀ b, w b ≠ 0 → swap b ≠ b)
    (hinvol : ∀ b, swap (swap b) = b) :
    ∑ b, w b = 0 := by
  classical
  exact Finset.sum_ninvolution swap hcancel hfixed (fun _ => Finset.mem_univ _) hinvol

/-! ## Non-intersecting signed systems -/

/-- `StrictMono` of a map out of `Fin ℓ` is decidable (a bounded `∀`). -/
instance decidableStrictMonoFin (g : Fin ℓ → Fin M) : Decidable (StrictMono g) :=
  decidable_of_iff (∀ a b : Fin ℓ, a < b → g a < g b)
    ⟨fun h _ _ hab => h _ _ hab, fun h _ _ hab => h hab⟩

instance decidableNonintersecting {ℓ : ℕ} (F : PathFamily n M ℓ) :
    Decidable F.Nonintersecting := by
  unfold PathFamily.Nonintersecting; infer_instance

/-- The underlying path family of a signed system: path `i` is the one ending at
sink index `i`, drawn from source `s i`. -/
def SignedSystem.family {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) :
    PathFamily n M ℓ := fun i => (F.2 i).1

/-- A signed system is **non-intersecting** when its underlying path family is
(I3's per-level strict-column condition). -/
def Nonint {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) : Prop :=
  (SignedSystem.family F).Nonintersecting

instance {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) : Decidable (Nonint F) := by
  unfold Nonint; infer_instance

/-! ## Lindström's lemma (Phase 1 headline)

Given the sign-reversing involution on the intersecting systems, the determinant
of the single-path matrix equals the signed sum over the *non-intersecting*
systems. This is the reusable core; only the involution hypothesis stands between
it and the unconditional LGV (supplied in Phase 2 / I5b). -/

/-- **LGV, conditional on a sign-reversing involution.** The determinant equals
the signed sum over non-intersecting path systems. -/
theorem lgv_of_signReversing (s t : Fin ℓ → Fin M) (a : Fin n → R)
    (swap : {F : SignedSystem n s t // ¬ Nonint F} → {F : SignedSystem n s t // ¬ Nonint F})
    (hcancel : ∀ F, signedWeight s t a F.1 + signedWeight s t a (swap F).1 = 0)
    (hfixed : ∀ F, signedWeight s t a F.1 ≠ 0 → swap F ≠ F)
    (hinvol : ∀ F, swap (swap F) = F) :
    (pathMatrix s t a).det
      = ∑ F ∈ Finset.univ.filter (fun F : SignedSystem n s t => Nonint F),
          signedWeight s t a F := by
  classical
  have hbad : ∑ F ∈ Finset.univ.filter (fun F : SignedSystem n s t => ¬ Nonint F),
      signedWeight s t a F = 0 := by
    rw [Finset.sum_subtype (p := fun F : SignedSystem n s t => ¬ Nonint F)
          (Finset.univ.filter (fun F : SignedSystem n s t => ¬ Nonint F))
          (fun F => by simp) (signedWeight s t a)]
    exact sum_eq_zero_of_signReversing (fun x => signedWeight s t a x.1) swap hcancel hfixed hinvol
  rw [det_pathMatrix_eq_sum_signedSystem,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun F : SignedSystem n s t => Nonint F) (signedWeight s t a),
      hbad, add_zero]

/-! ## General-position collapse to `PathFamily` (I5b, extension A)

For strictly monotone sources and sinks, a non-intersecting system is forced to
realise the identity permutation, so the signed sum over non-intersecting systems
becomes the *unsigned* sum over I3's plain non-intersecting `PathFamily`s with the
prescribed endpoints. This restates LGV in I3's own vocabulary. It does **not**
need the sign-reversing involution — that is extension B (still open). -/

/-- A strictly monotone permutation of `Fin ℓ` is the identity: it is an order
isomorphism, and `Fin ℓ ≃o Fin ℓ` is a subsingleton. -/
lemma perm_eq_one_of_strictMono {ℓ : ℕ} {σ : Equiv.Perm (Fin ℓ)}
    (hσ : StrictMono (σ : Fin ℓ → Fin ℓ)) : σ = 1 := by
  have hrefl : StrictMono.orderIsoOfSurjective (σ : Fin ℓ → Fin ℓ) hσ σ.surjective
      = OrderIso.refl (Fin ℓ) := Subsingleton.elim _ _
  have hcoe : (σ : Fin ℓ → Fin ℓ) = id := by
    have h := congrArg (fun e : Fin ℓ ≃o Fin ℓ => (e : Fin ℓ → Fin ℓ)) hrefl
    simpa using h
  refine Equiv.ext (fun i => ?_)
  simpa using congrFun hcoe i

/-- A non-intersecting signed system with strictly monotone sinks realises the
identity permutation: the sink columns `fun k => t (σ k)` are strictly increasing
(level `n` of the non-intersecting condition), and `t` is order-reflecting. -/
lemma signedSystem_perm_eq_one {s t : Fin ℓ → Fin M} (hn : 0 < n) (ht : StrictMono t)
    {F : SignedSystem n s t} (hF : Nonint F) : F.1 = 1 := by
  apply perm_eq_one_of_strictMono
  set i₀ : Fin n := ⟨n - 1, by omega⟩ with hi₀
  have hsucc : i₀.succ = Fin.last n := by
    apply Fin.ext; simp only [Fin.val_succ, Fin.val_last, hi₀]; omega
  -- sinks (level `n`) are strictly increasing, from the drop condition at the last row
  have hsink : StrictMono (fun k => (SignedSystem.family F k).col (Fin.last n)) := by
    intro k k' hkk'
    have hd := hF i₀ k k' hkk'
    rw [hsucc] at hd
    exact lt_of_lt_of_le hd ((SignedSystem.family F k').mono (Fin.le_last _))
  have hkey : (fun k => (SignedSystem.family F k).col (Fin.last n))
      = (fun k => t (F.1 k)) := by
    funext k
    simpa [SignedSystem.family, Path.sink] using (F.2 k).2.2
  rw [hkey] at hsink
  intro a b hab
  exact ht.lt_iff_lt.mp (hsink hab)

/-- Equality of signed systems from equal permutations and equal underlying paths
(the subtype proofs are irrelevant). -/
lemma signedSystem_eq {s t : Fin ℓ → Fin M} {F F' : SignedSystem n s t}
    (h1 : F.1 = F'.1) (h2 : ∀ k, (F.2 k).1 = (F'.2 k).1) : F = F' := by
  obtain ⟨σ, φ⟩ := F
  obtain ⟨σ', φ'⟩ := F'
  simp only at h1 h2
  subst h1
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  funext k
  exact Subtype.ext (h2 k)

/-- **General-position collapse.** For strictly monotone sinks, the signed sum
over non-intersecting systems is the unsigned sum over I3's non-intersecting
`PathFamily`s with the prescribed endpoints. Each term has `σ = 1` (so `sign = 1`)
and maps to its underlying family. -/
lemma sum_nonint_signed_eq_family {s t : Fin ℓ → Fin M} (hn : 0 < n) (ht : StrictMono t)
    (a : Fin n → R) :
    ∑ F ∈ Finset.univ.filter (fun F : SignedSystem n s t => Nonint F), signedWeight s t a F
      = ∑ G ∈ Finset.univ.filter
          (fun G : PathFamily n M ℓ => G.Nonintersecting ∧ G.sources = s ∧ G.sinks = t),
          G.weight a := by
  classical
  refine Finset.sum_bij (fun F _ => SignedSystem.family F) ?hi ?inj ?surj ?hw
  case hi =>
    intro F hF
    rw [Finset.mem_filter] at hF ⊢
    have hNonint : Nonint F := hF.2
    have hσ1 : F.1 = 1 := signedSystem_perm_eq_one hn ht hNonint
    refine ⟨Finset.mem_univ _, hNonint, ?_, ?_⟩
    · funext k; exact (F.2 k).2.1
    · funext k
      calc (SignedSystem.family F).sinks k
          = t (F.1 k) := (F.2 k).2.2
        _ = t k := by rw [hσ1]; simp
  case inj =>
    intro F₁ h₁ F₂ h₂ hfam
    rw [Finset.mem_filter] at h₁ h₂
    have e1 : F₁.1 = 1 := signedSystem_perm_eq_one hn ht h₁.2
    have e2 : F₂.1 = 1 := signedSystem_perm_eq_one hn ht h₂.2
    refine signedSystem_eq (e1.trans e2.symm) (fun k => ?_)
    exact congrFun hfam k
  case surj =>
    intro G hG
    rw [Finset.mem_filter] at hG
    obtain ⟨_, hni, hsrc, hsink⟩ := hG
    refine ⟨⟨1, fun k => ⟨G k, congrFun hsrc k,
      by rw [Equiv.Perm.one_apply]; exact congrFun hsink k⟩⟩, ?_, rfl⟩
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hni⟩
  case hw =>
    intro F hF
    rw [Finset.mem_filter] at hF
    have hσ1 : F.1 = 1 := signedSystem_perm_eq_one hn ht hF.2
    have hsign : Perm.sign F.1 = 1 := by rw [hσ1]; simp
    rw [signedWeight, hsign, one_smul]
    rfl

/-- **LGV in `PathFamily` form (conditional on the involution).** For strictly
monotone sources and sinks and a sign-reversing involution on the intersecting
systems, the determinant of the single-path matrix is the sum over I3's
non-intersecting path families with the prescribed endpoints. -/
theorem lgv (hn : 0 < n) (s t : Fin ℓ → Fin M) (ht : StrictMono t) (a : Fin n → R)
    (swap : {F : SignedSystem n s t // ¬ Nonint F} → {F : SignedSystem n s t // ¬ Nonint F})
    (hcancel : ∀ F, signedWeight s t a F.1 + signedWeight s t a (swap F).1 = 0)
    (hfixed : ∀ F, signedWeight s t a F.1 ≠ 0 → swap F ≠ F)
    (hinvol : ∀ F, swap (swap F) = F) :
    (pathMatrix s t a).det
      = ∑ G ∈ Finset.univ.filter
          (fun G : PathFamily n M ℓ => G.Nonintersecting ∧ G.sources = s ∧ G.sinks = t),
          G.weight a := by
  rw [lgv_of_signReversing s t a swap hcancel hfixed hinvol, sum_nonint_signed_eq_family hn ht]

/-! ## The concrete sign-reversing involution (I5b, extension B)

For a bad (intersecting) signed system we find the first row `i₀` and least
adjacent index `k₀` where the drop condition fails, and swap the two paths'
column-suffixes strictly above `i₀` (levels `≥ i₀.succ`). This flips the sign
(the sink permutation gains a transposition), preserves the family weight (a
per-row exponent-sum identity), and is an involution (`(i₀, k₀)` is preserved,
because the bad condition at `(i₀, k₀)` survives by monotonicity of the
swapped-in path). -/

/-- Splice two paths at level `m`: `p`'s columns strictly below `m`, `q`'s at and
above. -/
def spliceCol (p q : Path n M) (m : Fin (n + 1)) : Fin (n + 1) → Fin M :=
  fun j => if j < m then p.col j else q.col j

lemma spliceCol_mono (p q : Path n M) (m : Fin (n + 1))
    (hbdry : ∀ j, j < m → ∀ j', m ≤ j' → p.col j ≤ q.col j') :
    Monotone (spliceCol p q m) := by
  intro a b hab
  simp only [spliceCol]
  by_cases ha : a < m
  · by_cases hb : b < m
    · rw [if_pos ha, if_pos hb]; exact p.mono hab
    · rw [if_pos ha, if_neg hb]; exact hbdry a ha b (not_lt.mp hb)
  · have hb : ¬ b < m := fun h => ha (lt_of_le_of_lt hab h)
    rw [if_neg ha, if_neg hb]; exact q.mono hab

/-- Source of a splice (needs `0 < m`): the low path's source. -/
lemma spliceCol_zero (p q : Path n M) {m : Fin (n + 1)} (hm : 0 < m) :
    spliceCol p q m 0 = p.col 0 := by
  simp only [spliceCol]; rw [if_pos hm]

/-- Sink of a splice (needs `m ≤ last`): the high path's sink. -/
lemma spliceCol_last (p q : Path n M) {m : Fin (n + 1)} :
    spliceCol p q m (Fin.last n) = q.col (Fin.last n) := by
  simp only [spliceCol]; rw [if_neg (not_lt.mpr (Fin.le_last m))]

/-- The spliced path as a bundled `Path`. -/
def splicePath (p q : Path n M) (m : Fin (n + 1))
    (hbdry : ∀ j, j < m → ∀ j', m ≤ j' → p.col j ≤ q.col j') : Path n M :=
  ⟨spliceCol p q m, spliceCol_mono p q m hbdry⟩

/-- **First drop-violation.** For a bad family: the least row `i₀` and least
adjacent index `k₀` at which the drop condition fails, together with: the
violation at `(i₀, k₀)`, that all rows below `i₀` are good, and all adjacent
indices below `k₀` at row `i₀` are good. -/
lemma exists_firstBad {s t : Fin ℓ → Fin M} {F : SignedSystem n s t} (hbad : ¬ Nonint F) :
    ∃ (i₀ : Fin n) (k₀ : Fin ℓ) (h₁ : (k₀ : ℕ) + 1 < ℓ),
      (F.2 ⟨k₀ + 1, h₁⟩).1.col i₀.castSucc ≤ (F.2 k₀).1.col i₀.succ ∧
      (∀ i : Fin n, i < i₀ → ∀ k k' : Fin ℓ, k < k' →
        (F.2 k).1.col i.succ < (F.2 k').1.col i.castSucc) ∧
      (∀ (k : Fin ℓ) (hk : (k : ℕ) + 1 < ℓ), (k : ℕ) < k₀ →
        (F.2 k).1.col i₀.succ < (F.2 ⟨k + 1, hk⟩).1.col i₀.castSucc) := by
  sorry

/-- The sign-reversing column-suffix swap on bad signed systems. -/
noncomputable def columnSwap {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    {F : SignedSystem n s t // ¬ Nonint F} :=
  let e := exists_firstBad G.2
  let i₀ := e.choose
  let k₀ := e.choose_spec.choose
  let h₁ := e.choose_spec.choose_spec.choose
  let τ : Equiv.Perm (Fin ℓ) := Equiv.swap k₀ (⟨k₀ + 1, h₁⟩ : Fin ℓ)
  ⟨⟨G.1.1 * τ, fun i => ⟨splicePath (G.1.2 i).1 (G.1.2 (τ i)).1 i₀.succ (by sorry),
      by sorry, by sorry⟩⟩, by sorry⟩

/-- The swap reverses sign and preserves weight, so paired weights cancel. -/
lemma columnSwap_cancel {s t : Fin ℓ → Fin M} (hs : StrictMono s) (a : Fin n → R)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    signedWeight s t a G.1 + signedWeight s t a (columnSwap hs G).1 = 0 := by
  sorry

/-- The swap has no fixed points (it alters the sink permutation). -/
lemma columnSwap_fixed {s t : Fin ℓ → Fin M} (hs : StrictMono s) (a : Fin n → R)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    signedWeight s t a G.1 ≠ 0 → columnSwap hs G ≠ G := by
  sorry

/-- The swap is an involution (the first-violation `(i₀, k₀)` is preserved). -/
lemma columnSwap_invol {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    columnSwap hs (columnSwap hs G) = G := by
  sorry

/-- **LGV, unconditional** (for `0 < n`, strictly monotone sources and sinks):
the determinant of the single-path matrix is the sum over I3's non-intersecting
path families with the prescribed endpoints. -/
theorem lgv_unconditional {s t : Fin ℓ → Fin M} (hn : 0 < n) (hs : StrictMono s) (ht : StrictMono t)
    (a : Fin n → R) :
    (pathMatrix s t a).det
      = ∑ G ∈ Finset.univ.filter
          (fun G : PathFamily n M ℓ => G.Nonintersecting ∧ G.sources = s ∧ G.sinks = t),
          G.weight a :=
  lgv hn s t ht a (columnSwap hs) (columnSwap_cancel hs a) (columnSwap_fixed hs a)
    (columnSwap_invol hs)

/-! ## Teeth

A `ℓ = 1` sanity check: the `1 × 1` determinant is its single entry — the weighted
sum over all single paths from the one source to the one sink. This exercises the
`pathMatrix` wiring independently of the collapse; if the entry convention drifts
it goes red. -/

example (s t : Fin 1 → Fin M) (a : Fin n → R) :
    (pathMatrix s t a).det
      = ∑ p : {p : Path n M // p.source = s 0 ∧ p.sink = t 0}, p.1.weight a := by
  rw [Matrix.det_fin_one]
  rfl

end LeanSchur.SixVertex
