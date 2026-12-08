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

/-- Column of path `k` at level `i` in a signed system (abbreviation; cuts the
`(F.2 k).1.col` noise in the involution bookkeeping). -/
def syscol {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) (k : Fin ℓ) (i : Fin (n + 1)) : Fin M :=
  (F.2 k).1.col i

lemma syscol_mono {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) (k : Fin ℓ) :
    Monotone (syscol F k) := (F.2 k).1.mono

/-- `i.castSucc < i.succ` (this Mathlib only ships the `_iff` form). -/
lemma castSucc_lt_succ (i : Fin n) : (i.castSucc : Fin (n + 1)) < i.succ :=
  Fin.castSucc_lt_succ_iff.mpr le_rfl

/-- `Nonint` spelled out in `syscol`: the drop condition at every row. -/
lemma nonint_iff {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) :
    Nonint F ↔ ∀ (i : Fin n) (k k' : Fin ℓ), k < k' →
      syscol F k i.succ < syscol F k' i.castSucc := Iff.rfl

/-- **The canonical first drop-violation.** `(i₀, k₀)` is the least bad row and,
within it, the least *adjacent* violating index: the drop fails at `(i₀, k₀)`
(`col (k₀+1) i₀.cast ≤ col k₀ i₀.succ`), every row strictly below `i₀` is good,
and every adjacent index strictly below `k₀` at row `i₀` is good. These minimality
clauses make `(i₀, k₀)` unique (`isFirstBad_unique`), which is what makes the swap
an involution. -/
def IsFirstBad {s t : Fin ℓ → Fin M} (F : SignedSystem n s t)
    (i₀ : Fin n) (k₀ : Fin ℓ) (h₁ : (k₀ : ℕ) + 1 < ℓ) : Prop :=
  (syscol F ⟨(k₀ : ℕ) + 1, h₁⟩ i₀.castSucc ≤ syscol F k₀ i₀.succ) ∧
  (∀ i : Fin n, i < i₀ → ∀ k k' : Fin ℓ, k < k' →
      syscol F k i.succ < syscol F k' i.castSucc) ∧
  (∀ (k : Fin ℓ) (hk : (k : ℕ) + 1 < ℓ), (k : ℕ) < (k₀ : ℕ) →
      syscol F k i₀.succ < syscol F ⟨(k : ℕ) + 1, hk⟩ i₀.castSucc)

/-- **Telescoping.** At a fixed row `i`, if the drop holds for every *adjacent*
pair of indices then it holds for every pair: strict-at-adjacent plus the path's
own monotonicity (`i.castSucc ≤ i.succ`) chains up the gap. -/
lemma tele_row {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) (i : Fin n)
    (hadj : ∀ (j : ℕ) (hj : j + 1 < ℓ),
      syscol F ⟨j, by omega⟩ i.succ < syscol F ⟨j + 1, hj⟩ i.castSucc) :
    ∀ (k k' : Fin ℓ), k < k' → syscol F k i.succ < syscol F k' i.castSucc := by
  have aux : ∀ (d : ℕ) (k : ℕ) (hk : k + d + 1 < ℓ),
      syscol F ⟨k, by omega⟩ i.succ < syscol F ⟨k + d + 1, hk⟩ i.castSucc := by
    intro d
    induction d with
    | zero => intro k hk; simpa using hadj k (by omega)
    | succ d ih =>
      intro k hk
      have h1 : syscol F ⟨k, by omega⟩ i.succ < syscol F ⟨k + d + 1, by omega⟩ i.castSucc :=
        ih k (by omega)
      have h2 : syscol F ⟨k + d + 1, by omega⟩ i.castSucc
          ≤ syscol F ⟨k + d + 1, by omega⟩ i.succ :=
        syscol_mono F _ (le_of_lt (castSucc_lt_succ i))
      have h3 : syscol F ⟨k + d + 1, by omega⟩ i.succ
          < syscol F ⟨k + d + 1 + 1, by omega⟩ i.castSucc := hadj (k + d + 1) (by omega)
      rw [show (⟨k + (d + 1) + 1, hk⟩ : Fin ℓ) = ⟨k + d + 1 + 1, by omega⟩ from by
        apply Fin.ext; simp only []; omega]
      exact lt_trans (lt_of_lt_of_le h1 h2) h3
  intro k k' hkk'
  obtain ⟨kv, hkv⟩ := k
  obtain ⟨kv', hkv'⟩ := k'
  rw [Fin.mk_lt_mk] at hkk'
  have key := aux (kv' - kv - 1) kv (by omega)
  rw [show (⟨kv + (kv' - kv - 1) + 1, by omega⟩ : Fin ℓ) = ⟨kv', hkv'⟩ from by
    apply Fin.ext; simp only []; omega] at key
  exact key

/-- **First drop-violation exists** for a bad family, as `IsFirstBad` data. -/
lemma exists_firstBad {s t : Fin ℓ → Fin M} {F : SignedSystem n s t} (hbad : ¬ Nonint F) :
    ∃ (i₀ : Fin n) (k₀ : Fin ℓ) (h₁ : (k₀ : ℕ) + 1 < ℓ), IsFirstBad F i₀ k₀ h₁ := by
  classical
  rw [nonint_iff] at hbad
  push_neg at hbad
  obtain ⟨ib, kb, kb', hkk', hle⟩ := hbad
  let S := Finset.univ.filter
    (fun i : Fin n => ∃ k k' : Fin ℓ, k < k' ∧ syscol F k' i.castSucc ≤ syscol F k i.succ)
  have hne : S.Nonempty :=
    ⟨ib, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨kb, kb', hkk', hle⟩⟩
  let i₀ := S.min' hne
  have hi₀bad : ∃ k k' : Fin ℓ, k < k' ∧ syscol F k' i₀.castSucc ≤ syscol F k i₀.succ := by
    have := Finset.min'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hB : ∀ i : Fin n, i < i₀ → ∀ k k' : Fin ℓ, k < k' →
      syscol F k i.succ < syscol F k' i.castSucc := by
    intro i hi k k' hkk2
    have hnotmem : i ∉ S := fun hmem => absurd (Finset.min'_le S i hmem) (not_le.mpr hi)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
    push_neg at hnotmem
    exact hnotmem k k' hkk2
  have hadjExists : ∃ (j : ℕ) (hj : j + 1 < ℓ),
      syscol F ⟨j + 1, hj⟩ i₀.castSucc ≤ syscol F ⟨j, by omega⟩ i₀.succ := by
    by_contra hcon
    push_neg at hcon
    have hfull := tele_row F i₀ hcon
    obtain ⟨k, k', hk, hle2⟩ := hi₀bad
    exact absurd (hfull k k' hk) (not_lt.mpr hle2)
  have hP : ∃ m : ℕ, ∃ (hm : m + 1 < ℓ),
      syscol F ⟨m + 1, hm⟩ i₀.castSucc ≤ syscol F ⟨m, by omega⟩ i₀.succ := hadjExists
  obtain ⟨h₁, hviol⟩ := Nat.find_spec hP
  refine ⟨i₀, ⟨Nat.find hP, by omega⟩, h₁, hviol, hB, ?_⟩
  intro k hk hlt
  have hnp := Nat.find_min hP hlt
  push_neg at hnp
  exact hnp hk

/-- **Uniqueness of the canonical first-bad witness.** Any two `IsFirstBad`
witnesses for the same system agree: the badness clause of one and the
minimality clause of the other force both the row and the index to coincide.
This is what pins `columnSwap` down to a genuine involution. -/
lemma isFirstBad_unique {s t : Fin ℓ → Fin M} {F : SignedSystem n s t}
    {i₀ i₀' : Fin n} {k₀ k₀' : Fin ℓ} {h₁ : (k₀ : ℕ) + 1 < ℓ} {h₁' : (k₀' : ℕ) + 1 < ℓ}
    (H : IsFirstBad F i₀ k₀ h₁) (H' : IsFirstBad F i₀' k₀' h₁') :
    i₀ = i₀' ∧ (k₀ : ℕ) = (k₀' : ℕ) := by
  obtain ⟨hA, hB, hC⟩ := H
  obtain ⟨hA', hB', hC'⟩ := H'
  have hii : i₀ = i₀' := by
    rcases lt_trichotomy i₀ i₀' with h | h | h
    · exfalso
      have hk0lt : k₀ < (⟨(k₀ : ℕ) + 1, h₁⟩ : Fin ℓ) := by rw [Fin.lt_def]; simp
      exact absurd hA (not_le.mpr (hB' i₀ h k₀ ⟨(k₀ : ℕ) + 1, h₁⟩ hk0lt))
    · exact h
    · exfalso
      have hk0lt : k₀' < (⟨(k₀' : ℕ) + 1, h₁'⟩ : Fin ℓ) := by rw [Fin.lt_def]; simp
      exact absurd hA' (not_le.mpr (hB i₀' h k₀' ⟨(k₀' : ℕ) + 1, h₁'⟩ hk0lt))
  subst hii
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy (k₀ : ℕ) (k₀' : ℕ) with h | h | h
  · exact absurd hA (not_le.mpr (hC' k₀ h₁ h))
  · exact h
  · exact absurd hA' (not_le.mpr (hC k₀' h₁' h))

/-- Bundled canonical first-bad data, so the involution proofs project named
fields instead of threading `Exists.choose` by hand. -/
structure FirstBad {s t : Fin ℓ → Fin M} (F : SignedSystem n s t) where
  i₀ : Fin n
  k₀ : Fin ℓ
  h₁ : (k₀ : ℕ) + 1 < ℓ
  spec : IsFirstBad F i₀ k₀ h₁

/-- The canonical first-bad data of a bad system (via choice on `exists_firstBad`). -/
noncomputable def firstBad {s t : Fin ℓ → Fin M} {F : SignedSystem n s t} (hbad : ¬ Nonint F) :
    FirstBad F :=
  let e := exists_firstBad hbad
  ⟨e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.choose,
    e.choose_spec.choose_spec.choose_spec⟩

/-- If a pair is `IsFirstBad`, then `firstBad` selected exactly that pair. -/
lemma firstBad_eq {s t : Fin ℓ → Fin M} {F : SignedSystem n s t} (hbad : ¬ Nonint F)
    {i₀ : Fin n} {k₀ : Fin ℓ} {h₁ : (k₀ : ℕ) + 1 < ℓ} (H : IsFirstBad F i₀ k₀ h₁) :
    (firstBad hbad).i₀ = i₀ ∧ ((firstBad hbad).k₀ : ℕ) = (k₀ : ℕ) :=
  isFirstBad_unique (firstBad hbad).spec H

/-- **Per-level strict order at the top of the first bad row.** From the sources
being strictly increasing (`i₀ = 0`) or the drop condition one row above (`i₀ > 0`,
good since `i₀` is the first bad row), the columns at level `i₀.castSucc` are
strictly increasing in the path index. -/
lemma levelStrict_firstRow {s t : Fin ℓ → Fin M} (hs : StrictMono s) {F : SignedSystem n s t}
    {i₀ : Fin n}
    (hB : ∀ i : Fin n, i < i₀ → ∀ k k' : Fin ℓ, k < k' →
      syscol F k i.succ < syscol F k' i.castSucc) :
    ∀ k k' : Fin ℓ, k < k' → syscol F k i₀.castSucc < syscol F k' i₀.castSucc := by
  intro k k' hkk'
  rcases Nat.eq_zero_or_pos i₀.val with h0 | hpos
  · have hc : i₀.castSucc = (0 : Fin (n + 1)) := by
      apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_zero]; omega
    rw [hc]
    have hk : syscol F k 0 = s k := by
      have := (F.2 k).2.1; simpa [syscol, Path.source] using this
    have hk' : syscol F k' 0 = s k' := by
      have := (F.2 k').2.1; simpa [syscol, Path.source] using this
    rw [hk, hk']; exact hs hkk'
  · let i' : Fin n := ⟨i₀.val - 1, by omega⟩
    have hvi' : i'.val = i₀.val - 1 := rfl
    have hlt : i' < i₀ := by rw [Fin.lt_def, hvi']; omega
    have hsucc : i'.succ = i₀.castSucc := by
      apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc, hvi']; omega
    have hstep := hB i' hlt k k' hkk'
    rw [hsucc] at hstep
    refine lt_of_lt_of_le hstep (syscol_mono F k' ?_)
    rw [Fin.le_def]; simp only [Fin.val_castSucc, hvi']; omega

/-- **The splice boundary condition** for the swap at index `i`: the low path's
columns below `i₀.succ` stay weakly left of the high path's columns at/above it.
Case split on `i = k₀ / k₀+1 / else` (fact 1). The `k₀` case uses per-level
strictness at `i₀.castSucc`; the `k₀+1` case is exactly the badness `hA`. -/
lemma splice_hbdry {s t : Fin ℓ → Fin M} (hs : StrictMono s) {F : SignedSystem n s t}
    {i₀ : Fin n} {k₀ : Fin ℓ} {h₁ : (k₀ : ℕ) + 1 < ℓ} (H : IsFirstBad F i₀ k₀ h₁)
    (i : Fin ℓ) (j : Fin (n + 1)) (hj : j < i₀.succ) (j' : Fin (n + 1)) (hj' : i₀.succ ≤ j') :
    (F.2 i).1.col j ≤ (F.2 (Equiv.swap k₀ (⟨(k₀ : ℕ) + 1, h₁⟩ : Fin ℓ) i)).1.col j' := by
  obtain ⟨hA, hB, hC⟩ := H
  set kp : Fin ℓ := ⟨(k₀ : ℕ) + 1, h₁⟩ with hkpdef
  have hk₀kp : k₀ < kp := by rw [hkpdef, Fin.lt_def]; simp
  have hj_le : j ≤ i₀.castSucc := by
    rw [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def, Fin.val_succ] at hj; omega
  have hsucc_le : i₀.succ ≤ j' := hj'
  have hlev := levelStrict_firstRow hs hB
  by_cases hik₀ : i = k₀
  · rw [hik₀, Equiv.swap_apply_left]
    refine le_of_lt ?_
    calc (F.2 k₀).1.col j
        ≤ (F.2 k₀).1.col i₀.castSucc := (F.2 k₀).1.mono hj_le
      _ < (F.2 kp).1.col i₀.castSucc := hlev k₀ kp hk₀kp
      _ ≤ (F.2 kp).1.col j' := (F.2 kp).1.mono (le_trans (le_of_lt (castSucc_lt_succ i₀)) hj')
  · by_cases hikp : i = kp
    · rw [hikp, Equiv.swap_apply_right]
      calc (F.2 kp).1.col j
          ≤ (F.2 kp).1.col i₀.castSucc := (F.2 kp).1.mono hj_le
        _ ≤ (F.2 k₀).1.col i₀.succ := hA
        _ ≤ (F.2 k₀).1.col j' := (F.2 k₀).1.mono hj'
    · rw [Equiv.swap_apply_of_ne_of_ne hik₀ hikp]
      exact (F.2 i).1.mono (le_trans (le_of_lt hj) hj')

/-- The swapped signed system: post-compose the sink permutation with the
transposition `τ = (k₀ k₀+1)`, and splice the two swapped paths' column-suffixes
above `i₀`. Source and sink proofs are discharged from the splice endpoints. -/
noncomputable def swapSystem {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) : SignedSystem n s t :=
  let fb := firstBad G.2
  let τ : Equiv.Perm (Fin ℓ) := Equiv.swap fb.k₀ (⟨(fb.k₀ : ℕ) + 1, fb.h₁⟩ : Fin ℓ)
  ⟨G.1.1 * τ, fun i => ⟨splicePath (G.1.2 i).1 (G.1.2 (τ i)).1 fb.i₀.succ
      (fun j hj j' hj' => splice_hbdry hs fb.spec i j hj j' hj'),
    (by
      have h0 : spliceCol (G.1.2 i).1 (G.1.2 (τ i)).1 fb.i₀.succ 0 = (G.1.2 i).1.col 0 :=
        spliceCol_zero (G.1.2 i).1 (G.1.2 (τ i)).1 (Fin.succ_pos fb.i₀)
      exact h0.trans (G.1.2 i).2.1),
    (by
      have hl : spliceCol (G.1.2 i).1 (G.1.2 (τ i)).1 fb.i₀.succ (Fin.last n)
          = (G.1.2 (τ i)).1.col (Fin.last n) :=
        spliceCol_last (m := fb.i₀.succ) (G.1.2 i).1 (G.1.2 (τ i)).1
      rw [Equiv.Perm.mul_apply]
      exact hl.trans (G.1.2 (τ i)).2.2)⟩⟩

/-- `syscol` of the swapped system, unfolded to a `spliceCol` (definitional). -/
lemma swapSystem_col {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) (i : Fin ℓ) (j : Fin (n + 1)) :
    syscol (swapSystem hs G) i j
      = spliceCol (G.1.2 i).1 (G.1.2 (Equiv.swap (firstBad G.2).k₀
          (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) i)).1
          (firstBad G.2).i₀.succ j := rfl

/-- The swapped system's permutation is `σ * τ` (definitional). -/
lemma swapSystem_perm {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    (swapSystem hs G).1 = G.1.1 * Equiv.swap (firstBad G.2).k₀
      (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) := rfl

/-- The swapped system is still bad: the drop still fails at `(i₀, k₀)`, because
the swapped-in left column at `i₀.castSucc` is the old path `k₀+1`'s, so the
violation reduces to that path's own monotonicity (fact 3's badness preservation). -/
lemma swapped_notNonint {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) : ¬ Nonint (swapSystem hs G) := by
  rw [nonint_iff]; push_neg
  refine ⟨(firstBad G.2).i₀, (firstBad G.2).k₀,
    ⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩, by rw [Fin.lt_def]; simp, ?_⟩
  rw [swapSystem_col, swapSystem_col]
  simp only [spliceCol]
  rw [if_pos (castSucc_lt_succ _), if_neg (lt_irrefl _), Equiv.swap_apply_left]
  exact (G.1.2 _).1.mono (le_of_lt (castSucc_lt_succ _))

/-- The sign-reversing column-suffix swap on bad signed systems. -/
noncomputable def columnSwap {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    {F : SignedSystem n s t // ¬ Nonint F} :=
  ⟨swapSystem hs G, swapped_notNonint hs G⟩

/-- `.col`-form of `swapSystem_col` (for rewriting inside `Path.weight`). -/
lemma swapSystem_path_col {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) (i : Fin ℓ) (j : Fin (n + 1)) :
    ((swapSystem hs G).2 i).1.col j
      = spliceCol (G.1.2 i).1 (G.1.2 (Equiv.swap (firstBad G.2).k₀
          (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) i)).1
          (firstBad G.2).i₀.succ j := rfl

/-- Two products over `Fin ℓ` agree if the factors agree off `{k₀, kp}` and the
pair-products match. -/
lemma prod_eq_of_pair {β : Type*} [CommMonoid β] {ℓ : ℕ} (f g : Fin ℓ → β)
    (k₀ kp : Fin ℓ) (hne : k₀ ≠ kp)
    (hrest : ∀ i, i ≠ k₀ → i ≠ kp → f i = g i) (hpair : f k₀ * f kp = g k₀ * g kp) :
    ∏ i, f i = ∏ i, g i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase (Finset.univ.erase k₀) f
        (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
      ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase (Finset.univ.erase k₀) g
        (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
      ← mul_assoc, ← mul_assoc, hpair]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_erase, Finset.mem_erase] at hi
  exact hrest i hi.2.1 hi.1

/-- **Weight preservation** (fact 2): swapping the two paths' column-suffixes
leaves the family weight unchanged. Per row, the two exponents' *sum* is
invariant — for rows off `i₀` the two summands are merely reassigned, and at the
straddling row `i₀` the `ℕ`-subtraction identity holds because both the splice's
own monotonicity and the badness `hA` keep every subtraction untruncated. -/
lemma family_weight_swap_eq {s t : Fin ℓ → Fin M} (hs : StrictMono s) (a : Fin n → R)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    ∏ i, ((swapSystem hs G).2 i).1.weight a = ∏ i, (G.1.2 i).1.weight a := by
  obtain ⟨hA, hB, _⟩ := (firstBad G.2).spec
  have hlev := levelStrict_firstRow hs hB
  have hne : (firstBad G.2).k₀ ≠ (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) := by
    rw [Ne, Fin.ext_iff]; simp
  apply prod_eq_of_pair _ _ (firstBad G.2).k₀
    (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) hne
  · -- off the pair, the path (hence its weight) is unchanged
    intro i hik0 hikp
    have hcol : ((swapSystem hs G).2 i).1.col = (G.1.2 i).1.col := by
      funext j
      rw [swapSystem_path_col, Equiv.swap_apply_of_ne_of_ne hik0 hikp]
      simp only [spliceCol, ite_self]
    show ((swapSystem hs G).2 i).1.weight a = (G.1.2 i).1.weight a
    unfold Path.weight; rw [hcol]
  · -- the pair: exponent-sum invariance row by row
    show ((swapSystem hs G).2 (firstBad G.2).k₀).1.weight a
        * ((swapSystem hs G).2 (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ)).1.weight a
      = (G.1.2 (firstBad G.2).k₀).1.weight a
        * (G.1.2 (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ)).1.weight a
    unfold Path.weight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    simp only [swapSystem_path_col]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← pow_add, ← pow_add]
    congr 1
    rcases lt_trichotomy r.val (firstBad G.2).i₀.val with h | h | h
    · simp only [spliceCol,
        if_pos (show r.succ < (firstBad G.2).i₀.succ by
          rw [Fin.lt_def, Fin.val_succ, Fin.val_succ]; omega),
        if_pos (show r.castSucc < (firstBad G.2).i₀.succ by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
    · have hr : r = (firstBad G.2).i₀ := Fin.ext h
      subst hr
      simp only [spliceCol, if_neg (lt_irrefl (firstBad G.2).i₀.succ),
        if_pos (castSucc_lt_succ (firstBad G.2).i₀)]
      have hp0mono : ((G.1.2 (firstBad G.2).k₀).1.col (firstBad G.2).i₀.castSucc : ℕ)
          ≤ (G.1.2 (firstBad G.2).k₀).1.col (firstBad G.2).i₀.succ :=
        (G.1.2 (firstBad G.2).k₀).1.mono (le_of_lt (castSucc_lt_succ _))
      have hp1mono : ((G.1.2 (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ)).1.col
            (firstBad G.2).i₀.castSucc : ℕ)
          ≤ (G.1.2 (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ)).1.col
            (firstBad G.2).i₀.succ :=
        (G.1.2 _).1.mono (le_of_lt (castSucc_lt_succ _))
      have hcross1 : ((G.1.2 (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ)).1.col
            (firstBad G.2).i₀.castSucc : ℕ)
          ≤ (G.1.2 (firstBad G.2).k₀).1.col (firstBad G.2).i₀.succ := hA
      have hk0kp : (firstBad G.2).k₀ < (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) := by
        rw [Fin.lt_def]; simp
      have hlt : ((G.1.2 (firstBad G.2).k₀).1.col (firstBad G.2).i₀.castSucc : ℕ)
          < (G.1.2 (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ)).1.col
            (firstBad G.2).i₀.castSucc := hlev _ _ hk0kp
      omega
    · simp only [spliceCol,
        if_neg (show ¬ r.succ < (firstBad G.2).i₀.succ by
          rw [Fin.lt_def, Fin.val_succ, Fin.val_succ]; omega),
        if_neg (show ¬ r.castSucc < (firstBad G.2).i₀.succ by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
      omega

/-- The swap reverses sign and preserves weight, so paired weights cancel. -/
lemma columnSwap_cancel {s t : Fin ℓ → Fin M} (hs : StrictMono s) (a : Fin n → R)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    signedWeight s t a G.1 + signedWeight s t a (columnSwap hs G).1 = 0 := by
  have hne : (firstBad G.2).k₀ ≠ (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) := by
    rw [Ne, Fin.ext_iff]; simp
  have hW : ∏ i, ((swapSystem hs G).2 i).1.weight a = ∏ i, (G.1.2 i).1.weight a :=
    family_weight_swap_eq hs a G
  have hsgn : Perm.sign (swapSystem hs G).1 = - Perm.sign G.1.1 := by
    rw [swapSystem_perm, map_mul, Equiv.Perm.sign_swap hne, mul_neg_one]
  have hns : ∀ (u : ℤˣ) (x : R), (-u) • x = -(u • x) := by
    intro u x; rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_smul]
  show Perm.sign G.1.1 • (∏ i, (G.1.2 i).1.weight a)
      + Perm.sign (swapSystem hs G).1 • (∏ i, ((swapSystem hs G).2 i).1.weight a) = 0
  rw [hW, hsgn, hns, add_neg_cancel]

/-- The swap has no fixed points (it alters the sink permutation). -/
lemma columnSwap_fixed {s t : Fin ℓ → Fin M} (hs : StrictMono s) (a : Fin n → R)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    signedWeight s t a G.1 ≠ 0 → columnSwap hs G ≠ G := by
  intro _ hEq
  have hne : (firstBad G.2).k₀ ≠ (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) := by
    rw [Ne, Fin.ext_iff]; simp
  have hfst : (swapSystem hs G).1 = G.1.1 :=
    congrArg (fun x : {F : SignedSystem n s t // ¬ Nonint F} => x.1.1) hEq
  rw [swapSystem_perm] at hfst
  have hτ1 : Equiv.swap (firstBad G.2).k₀
      (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) = 1 := by
    apply mul_left_cancel (a := G.1.1); rw [mul_one]; exact hfst
  have hk := Equiv.ext_iff.mp hτ1 (firstBad G.2).k₀
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hk
  exact hne hk.symm

/-- The swap is an involution (the first-violation `(i₀, k₀)` is preserved). -/
lemma columnSwap_invol {s t : Fin ℓ → Fin M} (hs : StrictMono s)
    (G : {F : SignedSystem n s t // ¬ Nonint F}) :
    columnSwap hs (columnSwap hs G) = G := by
  -- Fact 3: the swapped system's canonical first-bad pair is the original `(i₀, k₀)`.
  have hIFB : IsFirstBad (swapSystem hs G) (firstBad G.2).i₀ (firstBad G.2).k₀ (firstBad G.2).h₁ := by
    obtain ⟨hA, hB, hC⟩ := (firstBad G.2).spec
    refine ⟨?_, ?_, ?_⟩
    · -- badness preserved (swapped-in left column is the old `k₀+1` path's)
      rw [swapSystem_col, swapSystem_col]
      simp only [spliceCol]
      rw [if_pos (castSucc_lt_succ _), if_neg (lt_irrefl _), Equiv.swap_apply_left]
      exact (G.1.2 _).1.mono (le_of_lt (castSucc_lt_succ _))
    · -- rows below `i₀` are untouched (both use the low path)
      intro i hi k k' hkk'
      rw [swapSystem_col, swapSystem_col]
      simp only [spliceCol]
      rw [if_pos (show i.succ < (firstBad G.2).i₀.succ by
            rw [Fin.lt_def, Fin.val_succ, Fin.val_succ]; rw [Fin.lt_def] at hi; omega),
          if_pos (show i.castSucc < (firstBad G.2).i₀.succ by
            rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; rw [Fin.lt_def] at hi; omega)]
      exact hB i hi k k' hkk'
    · -- adjacent indices below `k₀` at `i₀` are untouched (`τ` fixes them)
      intro k hk hlt
      have hkne0 : k ≠ (firstBad G.2).k₀ := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
      have hknep : k ≠ (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) :=
        Fin.ne_of_val_ne (by show (k : ℕ) ≠ ((firstBad G.2).k₀ : ℕ) + 1; omega)
      rw [swapSystem_col, swapSystem_col]
      simp only [spliceCol]
      rw [if_neg (lt_irrefl _), if_pos (castSucc_lt_succ _),
          Equiv.swap_apply_of_ne_of_ne hkne0 hknep]
      exact hC k hk hlt
  -- Uniqueness ⇒ the second swap re-selects the same pair, hence the same `τ`.
  have heq := firstBad_eq (columnSwap hs G).2 hIFB
  have hi_eq : (firstBad (columnSwap hs G).2).i₀ = (firstBad G.2).i₀ := heq.1
  have hk_eq : (firstBad (columnSwap hs G).2).k₀ = (firstBad G.2).k₀ := Fin.ext heq.2
  have hkval : ((firstBad (columnSwap hs G).2).k₀ : ℕ) = ((firstBad G.2).k₀ : ℕ) := heq.2
  have hb_eq : (⟨((firstBad (columnSwap hs G).2).k₀ : ℕ) + 1, (firstBad (columnSwap hs G).2).h₁⟩ : Fin ℓ)
             = (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) := by
    apply Fin.ext; show ((firstBad (columnSwap hs G).2).k₀ : ℕ) + 1 = ((firstBad G.2).k₀ : ℕ) + 1
    omega
  have hττ : Equiv.swap (firstBad (columnSwap hs G).2).k₀
        (⟨((firstBad (columnSwap hs G).2).k₀ : ℕ) + 1, (firstBad (columnSwap hs G).2).h₁⟩ : Fin ℓ)
      = Equiv.swap (firstBad G.2).k₀ (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) := by
    rw [hb_eq, hk_eq]
  apply Subtype.ext
  show swapSystem hs (columnSwap hs G) = G.1
  refine signedSystem_eq ?_ (fun k => ?_)
  · -- permutation: `σ * τ * τ = σ`
    show (swapSystem hs (columnSwap hs G)).1 = G.1.1
    rw [swapSystem_perm, hττ]
    show (swapSystem hs G).1 * Equiv.swap (firstBad G.2).k₀
        (⟨((firstBad G.2).k₀ : ℕ) + 1, (firstBad G.2).h₁⟩ : Fin ℓ) = G.1.1
    rw [swapSystem_perm, mul_assoc, Equiv.swap_mul_self, mul_one]
  · -- paths: the double splice collapses back to the original path
    apply Path.ext'
    funext j
    show ((swapSystem hs (columnSwap hs G)).2 k).1.col j = (G.1.2 k).1.col j
    rw [swapSystem_path_col, hi_eq, hττ, show (columnSwap hs G).1 = swapSystem hs G from rfl]
    simp only [swapSystem_path_col, spliceCol]
    by_cases hjm : j < (firstBad G.2).i₀.succ
    · simp only [if_pos hjm]
    · simp only [if_neg hjm]
      rw [Equiv.swap_apply_self]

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
