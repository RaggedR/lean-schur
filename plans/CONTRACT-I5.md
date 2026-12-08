# Contract out — I5 (Lindström–Gessel–Viennot determinant collapse)

**Status: Phase 1 DONE, `sorry`-free.** `lake build` is green (8665 jobs).
`#print axioms` on all three headline results = `[propext, Classical.choice,
Quot.sound]` — no `sorryAx`, no `native_decide` axiom. Everything is in
`LeanSchur/SixVertex/LGV.lean`, namespace `LeanSchur.SixVertex`, `R` any
`CommRing`. Read this plus your section of `WORK-BREAKDOWN-1.md`.

Phase 1 is the **reusable determinant engine**: it reduces LGV to a single
geometric obligation — a sign-reversing involution on the intersecting path
systems — which it takes as a hypothesis. The concrete involution and the
general-position collapse to I3's `PathFamily` are **deferred to I5b** (spec
below), in the project's slice-and-defer style (cf. I3's `b = 0` slice).

---

## How to build
```bash
cd ~/git/lean-schur
lake build LeanSchur.SixVertex.LGV     # or `lake build` for the whole project
```
Toolchain unchanged: Lean `v4.32.0`, Mathlib `@ v4.32.0`. **Do not bump the pin.**
Mathlib has **no** LGV (verified at this tag: no `lindstrom`/`gessel`/`viennot`/
`nonintersecting`); this file builds it from `Matrix.det_apply`,
`Fintype.prod_sum`, and `Finset.sum_ninvolution`. Architecture mirrors
`PerAlexandersson/LeanLGV` (Apache-2.0; studied, not vendored — it is on Lean
4.34).

---

## Coordination note — `Fintype (Path n M)` is shared with I4

I4 (`SinglePath.lean`) already declares `instFintypePath : Fintype (Path n M)`
and `DecidablePred (Monotone …)`. I5 **reuses** them (it `import`s
`SinglePath`) rather than re-declaring, so there is exactly one canonical
`Fintype` instance on `Path`. **Both are really I3's to own**: the clean fix is
to move `instFintypePath` (and `DecidablePred Monotone`) into `Paths.lean` and
have I4/I5 drop their copies. Flagged for I3b / whoever consolidates. Until then,
`LeanSchur.SixVertex.LGV` depends on `LeanSchur.SixVertex.SinglePath`.

---

## API (final names)

```lean
variable {n M ℓ : ℕ} {R : Type*} [CommRing R]

/-- Single-path matrix: entry (i,j) = Σ over single paths `s j ⟶ t i` of `weight`. -/
noncomputable def pathMatrix (s t : Fin ℓ → Fin M) (a : Fin n → R) :
    Matrix (Fin ℓ) (Fin ℓ) R

/-- Path system for `σ`: for each sink index `i`, a path `s i ⟶ t (σ i)`. -/
abbrev PathSystem (n : ℕ) {M ℓ} (s t : Fin ℓ → Fin M) (σ : Equiv.Perm (Fin ℓ)) : Type
abbrev SignedSystem (n : ℕ) {M ℓ} (s t : Fin ℓ → Fin M) : Type   -- Σ σ, PathSystem n s t σ
noncomputable def signedWeight (s t) (a) (F : SignedSystem n s t) : R   -- sign σ • ∏ weights

/-- Underlying path family of a signed system (path `i` ends at sink index `i`). -/
def SignedSystem.family {s t} (F : SignedSystem n s t) : PathFamily n M ℓ
/-- Non-intersecting signed system = its family is (I3's per-level strict order). -/
def Nonint {s t} (F : SignedSystem n s t) : Prop            -- Decidable

/-- **Determinant expansion (unconditional).** -/
theorem det_pathMatrix_eq_sum_signedSystem (s t) (a) :
    (pathMatrix s t a).det = ∑ F : SignedSystem n s t, signedWeight s t a F

/-- **Sign-reversing cancellation certificate** (abstract, over any `Fintype`). -/
theorem sum_eq_zero_of_signReversing {Bad} [Fintype Bad] (w : Bad → R) (swap : Bad → Bad)
    (hcancel : ∀ b, w b + w (swap b) = 0) (hfixed : ∀ b, w b ≠ 0 → swap b ≠ b)
    (hinvol : ∀ b, swap (swap b) = b) : ∑ b, w b = 0

/-- **LGV, conditional on a sign-reversing involution** (the Phase-1 headline).
Given `swap` on the intersecting systems with the three certificate properties,
the determinant is the signed sum over the non-intersecting systems. -/
theorem lgv_of_signReversing (s t : Fin ℓ → Fin M) (a : Fin n → R)
    (swap : {F : SignedSystem n s t // ¬ Nonint F} → {F : SignedSystem n s t // ¬ Nonint F})
    (hcancel : ∀ F, signedWeight s t a F.1 + signedWeight s t a (swap F).1 = 0)
    (hfixed  : ∀ F, signedWeight s t a F.1 ≠ 0 → swap F ≠ F)
    (hinvol  : ∀ F, swap (swap F) = F) :
    (pathMatrix s t a).det
      = ∑ F ∈ Finset.univ.filter (fun F : SignedSystem n s t => Nonint F), signedWeight s t a F
```

Teeth: an `ℓ = 1` `example` (via `Matrix.det_fin_one`) pins the `pathMatrix`
entry convention independently of the collapse.

---

## Deferred to I5b (the rest of Lemma 3.1) — with a concrete roadmap

### (B) The concrete sign-reversing involution — the hard geometric core
Supply the `swap` that `lgv_of_signReversing` consumes, making the headline
**unconditional**. On I3's `Path` (a monotone `col : Fin (n+1) → Fin M`):

- For a bad (intersecting) signed system, take `i₀` = least level and `k₀` =
  least index with `(family F k₀).col i₀ ≥ (family F (k₀+1)).col i₀` (`Nat.find`
  over the decidable failure of per-level strict order), and exchange the two
  paths' `col`-suffixes at levels `≥ i₀`; equivalently post-compose `σ` with the
  adjacent transposition `Equiv.swap k₀ (k₀+1)` (so `sign` flips).
- **Monotonicity of the splice** holds: strict order holds below `i₀`, so the
  spliced `col` steps up across the cut.
- **Weight preservation is an exponent identity, not a geometric one.**
  `Path.weight = ∏ᵢ aᵢ^(colᵢ₊₁−colᵢ)`. Swapping suffixes of two paths leaves the
  *per-row sum of the two exponents* invariant (the straddling row's
  `colₖ₀(i₀)+colₖ₀₊₁(i₀)` total is unchanged), so
  `aᵢ^x·aᵢ^y = aᵢ^(x+y)` makes `∏family weight` invariant — **no shared-vertex
  hypothesis needed**. This is why the column model is friendlier than a generic
  DAG. (Watch `Fin M` truncated `Nat` subtraction in the `col` arithmetic.)
- Fixed-point-free on nonzero weight, and involutive (`i₀`, `k₀` are invariant
  under the swap). The `i₀`/`k₀` bookkeeping is the real variance.

### (A) General-position collapse to I3's `PathFamily`
State LGV in I3's own vocabulary. Add, for `hs : StrictMono s`, `ht : StrictMono t`:
```lean
theorem lgv (hs : StrictMono s) (ht : StrictMono t) (a) (swap + 3 props) :
    (pathMatrix s t a).det
      = ∑ F ∈ Finset.univ.filter (fun F : PathFamily n M ℓ =>
          F.Nonintersecting ∧ F.sources = s ∧ F.sinks = t), F.weight a
```
Route (all tools verified present at this pin):
1. `perm_eq_one_of_strictMono : StrictMono (σ : Perm (Fin ℓ)) → σ = 1`, via
   `StrictMono.orderIsoOfSurjective σ hσ σ.surjective : Fin ℓ ≃o Fin ℓ` and
   `Unique (Fin ℓ ≃o Fin ℓ)` (`unique_of_wellFoundedLT`, `Mathlib/Order/Hom/Set.lean`);
   or the `StrictMono.le_apply` double inequality.
2. A non-intersecting signed system has `σ = 1`: at level `Fin.last n` the
   non-intersecting condition says `fun i => t (σ i)` is `StrictMono`, so with
   `ht.lt_iff_lt` get `StrictMono σ`, then (1). Hence `signedWeight = family.weight`.
3. `Finset.sum_bij'` between `{nonint signed systems}` and
   `{plain families : Nonintersecting ∧ sources = s ∧ sinks = t}` (forward:
   `SignedSystem.family`; inverse: `⟨1, fun i => ⟨F' i, …⟩⟩`).

---

## Not done in I5 (by design)
The I5b items above. Also out of scope and unchanged: I3b's config↔`PathFamily`
bijection and I6's `Z = det(hsuper)` glue (I5 lives entirely on the path side);
the `b ≠ 0` free-fermion resolution (I7). I5's statements are weight-agnostic, so
the determinant engine is reused unchanged when `b` is turned on.
