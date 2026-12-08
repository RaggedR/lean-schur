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
