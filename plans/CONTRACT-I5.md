# Contract out — I5 (Lindström–Gessel–Viennot determinant collapse)

**Status: Phase 1 + extension A DONE, `sorry`-free.** `lake build` is green (8665
jobs). `#print axioms` on every headline result = `[propext, Classical.choice,
Quot.sound]` — no `sorryAx`, no `native_decide` axiom. Everything is in
`LeanSchur/SixVertex/LGV.lean`, namespace `LeanSchur.SixVertex`, `R` any
`CommRing`. Read this plus your section of `WORK-BREAKDOWN-1.md`.

The file reduces LGV to a **single** geometric obligation — a sign-reversing
involution on the intersecting path systems — taken as a hypothesis, and already
states the result in I3's `PathFamily` vocabulary (the acceptance-test shape) via
the general-position collapse. The **only** thing left for an unconditional `lgv`
is constructing that involution (**extension B**, still open — spec below), in
the project's slice-and-defer style (cf. I3's `b = 0` slice).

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

/-- A strictly monotone permutation of `Fin ℓ` is the identity. -/
lemma perm_eq_one_of_strictMono {ℓ} {σ : Equiv.Perm (Fin ℓ)}
    (hσ : StrictMono (σ : Fin ℓ → Fin ℓ)) : σ = 1
/-- A non-intersecting system with strictly monotone sinks has `σ = 1`. -/
lemma signedSystem_perm_eq_one {s t} (ht : StrictMono t) {F} (hF : Nonint F) : F.1 = 1

/-- **General-position collapse**: signed non-intersecting-system sum = unsigned
I3-`PathFamily` sum with the prescribed endpoints. -/
lemma sum_nonint_signed_eq_family {s t} (ht : StrictMono t) (a) :
    ∑ F ∈ Finset.univ.filter (fun F : SignedSystem n s t => Nonint F), signedWeight s t a F
      = ∑ G ∈ Finset.univ.filter (fun G : PathFamily n M ℓ =>
          G.Nonintersecting ∧ G.sources = s ∧ G.sinks = t), G.weight a

/-- **LGV in `PathFamily` form** (conditional on the involution + strict-mono
endpoints) — the acceptance-test shape. -/
theorem lgv (s t : Fin ℓ → Fin M) (ht : StrictMono t) (a : Fin n → R)
    (swap : {F : SignedSystem n s t // ¬ Nonint F} → {F : SignedSystem n s t // ¬ Nonint F})
    (hcancel …) (hfixed …) (hinvol …) :
    (pathMatrix s t a).det
      = ∑ G ∈ Finset.univ.filter (fun G : PathFamily n M ℓ =>
          G.Nonintersecting ∧ G.sources = s ∧ G.sinks = t), G.weight a
```

Teeth: an `ℓ = 1` `example` (via `Matrix.det_fin_one`) pins the `pathMatrix`
entry convention independently of the collapse.

---

## Deferred to I5b — extension B only (extension A is now DONE above)

**→ See [`HANDOVER-I5b.md`](HANDOVER-I5b.md) for the full plan**, and branch
`i5b-involution-wip` for the validated scaffold (the entire unconditional
`lgv_unconditional` architecture, compiling end-to-end with `sorry` only in six
analytic obligations). The predicate bug is fixed on `main`; the involution's
correct construction (swap suffixes above the first bad row; canonical
first-bad selection ⇒ involutive) is worked out there. The notes below are the
original sketch, superseded by the handover.

### (B) The concrete sign-reversing involution — the hard geometric core
Supply the `swap` that `lgv_of_signReversing` consumes, making the headline
**unconditional**. On I3's `Path` (a monotone `col : Fin (n+1) → Fin M`):

- For a bad (intersecting) signed system, take `i₀` = least level where per-level
  strict order fails (`Nat.find`), and a canonical inverted pair `(k₀, j₀)` at
  `i₀`; exchange the two paths' `col`-suffixes at levels `≥ i₀`, equivalently
  post-compose `σ` with `Equiv.swap k₀ j₀` (so `sign` flips).
- **WARNING — the naive pair choice is NOT involutive.** Taking `(k₀, k₀+1)` =
  the least *adjacent* inversion fails: e.g. columns `(3,2,2)` → swap at `0` →
  `(2,3,2)`, whose least adjacent inversion is now at index `1`, and swapping
  *that* gives `(2,2,3) ≠ (3,2,2)`. You need the careful Gessel–Viennot choice
  (first index involved in *any* inversion, paired with a canonically chosen
  partner, with equal-column ties = shared vertices handled), whose involutivity
  proof is the real content (~2 pages on paper). This is why B is a dedicated
  multi-session effort, not a quick add.
- **Monotonicity of the splice** holds: strict order holds below `i₀`, so the
  spliced `col` steps up across the cut.
- **Weight preservation is an exponent identity, not a geometric one.**
  `Path.weight = ∏ᵢ aᵢ^(colᵢ₊₁−colᵢ)`. Swapping suffixes of two paths leaves the
  *per-row sum of the two exponents* invariant (the straddling row's
  `colₖ₀(i₀)+colₖ₀₊₁(i₀)` total is unchanged), so
  `aᵢ^x·aᵢ^y = aᵢ^(x+y)` makes `∏family weight` invariant — **no shared-vertex
  hypothesis needed**. This is why the column model is friendlier than a generic
  DAG. (Watch `Fin M` truncated `Nat` subtraction in the `col` arithmetic.)
- Then: cancel/fixed-point-free/involutive for the GV choice. The involutivity
  bookkeeping (that the chosen `(i₀, k₀, j₀)` is preserved by the swap) is the
  real variance — the whole point of the warning above.

### (A) General-position collapse — DONE (in `LGV.lean`)
`perm_eq_one_of_strictMono`, `signedSystem_perm_eq_one`, `signedSystem_eq`,
`sum_nonint_signed_eq_family`, and `lgv` are proved, `sorry`-free. So once B
supplies the involution, `lgv` is immediately unconditional in I3's `PathFamily`
vocabulary. (Route taken: `StrictMono.orderIsoOfSurjective` + `Unique (Fin ℓ ≃o
Fin ℓ)` for σ=1; `ht.lt_iff_lt` to get `StrictMono σ` from level `n`;
`Finset.sum_bij` with a `signedSystem_eq` injectivity helper.)

---

## Not done in I5 (by design)
The I5b items above. Also out of scope and unchanged: I3b's config↔`PathFamily`
bijection and I6's `Z = det(hsuper)` glue (I5 lives entirely on the path side);
the `b ≠ 0` free-fermion resolution (I7). I5's statements are weight-agnostic, so
the determinant engine is reused unchanged when `b` is turned on.
