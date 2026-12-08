# Handover — I5b: the concrete LGV involution (make `lgv` unconditional)

**Goal.** Discharge the sign-reversing involution so I5's `lgv` becomes
unconditional. All the hard *structural* work is done and type-checks; what
remains is filling six proof obligations whose maths is worked out below.

## State you inherit

- **`main`** (commit `9580a52`+): `LeanSchur/SixVertex/LGV.lean` is sorry-free.
  It has the determinant engine (`det_pathMatrix_eq_sum_signedSystem`), the
  cancellation certificate (`sum_eq_zero_of_signReversing`), Lindström
  conditional on an involution (`lgv_of_signReversing`), the general-position
  collapse (`sum_nonint_signed_eq_family`, `perm_eq_one_of_strictMono`,
  `signedSystem_perm_eq_one`), and `lgv` — **conditional** on being handed a
  sign-reversing `swap` + `0 < n` + `StrictMono t`.
- **The predicate is already correct.** `PathFamily.Nonintersecting` in
  `Paths.lean` is the *drop/staircase* condition
  `∀ i k k', k<k' → (F k).col i.succ < (F k').col i.castSucc`
  (the old per-level-strict version was wrong — see that file's note and the
  `s₍₁,₁₎` counterexample). Build everything against this.
- **Branch `i5b-involution-wip`** (commit `aca27d7`): the full involution
  **scaffold**, appended to `LGV.lean`, compiling end-to-end with `sorry` only
  in the six obligations. **Start from this branch** — do not re-architect. Fill
  the sorries, confirm sorry-free, then merge the completed file into `main`.

## Step 0 — read a reference proof first

The involution is classical; read a clean statement of it before coding, then
map it onto the col-model below. **Caveat:** references phrase non-crossing as a
*shared lattice vertex* ("an intersection point that is the endpoint of steps in
both paths" — "weakly non-intersecting"). Our `Path` records only the column at
each vertical level, so that shared vertex becomes the **drop/staircase**
condition and the swap happens **above row `i₀`** (worked out in "The
construction" below). Use the references for the *invariants* of the first-
intersection involution, not the exact encoding.

- **In this repo:** `papers/notes/naprienko.md` → the paper's own LGV is
  Naprienko **Appendix A** (the source `Z(𝔖_{λ/μ}) = det Z(…)` step); also
  `papers/notes/hardt.md` (Prop 5.4). These are the citations BHKW/our Plan 1
  actually lean on — start here.
- **Downloaded into `../papers/`** (so you don't need the network):
  - [`fulmek-determinants-nonintersecting-lattice-paths-bijectively-1010.3860.pdf`](../papers/fulmek-determinants-nonintersecting-lattice-paths-bijectively-1010.3860.pdf)
    (Fulmek) — a clean *bijective/involution* exposition of the Jacobi–Trudi
    case; **closest in spirit to what to formalize** — read this one first.
  - [`albion-skew-symplectic-orthogonal-characters-lattice-paths-2305.11730.pdf`](../papers/albion-skew-symplectic-orthogonal-characters-lattice-paths-2305.11730.pdf)
    (Albion) — skew characters via lattice paths; uses the tail-swap involution
    explicitly.
  - [Wikipedia: Lindström–Gessel–Viennot lemma](https://en.wikipedia.org/wiki/Lindström–Gessel–Viennot_lemma)
    — the involution figure (swap tails at the first intersection) is the
    clearest one-screen picture of fact 3.
  - Original: Gessel–Viennot, *Binomial determinants, paths, and hook length
    formulae* (1985); Lindström (1973).
  Do a fresh arXiv search too (`Lindström Gessel Viennot involution Jacobi-Trudi
  lattice paths`) — pick whichever writeup's invariant bookkeeping maps most
  directly onto "first bad row `i₀`, least adjacent `k₀`, swap suffix above
  `i₀`", since that is the version proved below.

## The construction (why it works)

A signed system is `F = ⟨σ, φ⟩ : Σ σ : Perm (Fin ℓ), ∀ i, {p : Path n M //
p.source = s i ∧ p.sink = t (σ i)}`. Write `col k i := (φ k).1.col i`. `Nonint F`
= drop condition on the family `k ↦ (φ k).1`. Bad = `¬ Nonint F`.

For a bad `F`, with `hs : StrictMono s`:
- **`i₀`** = least row where the drop condition fails; **`k₀`** = least index
  with an *adjacent* violation `col k₀ i₀.succ ≥ col (k₀+1) i₀.castSucc`. (An
  adjacent violation exists at the first bad row: a telescoping argument turns
  any `k<k'` violation into an adjacent one.) Both are canonical (least), hence
  **unique** — this is what makes the involution an involution.
- **Swap**: exchange the two paths `k₀, k₀+1` *column-suffixes at levels
  `≥ i₀.succ`* (i.e. strictly above row `i₀`), equivalently post-compose `σ`
  with `τ = Equiv.swap k₀ (k₀+1)`. New σ = `σ * τ`; sign flips.

Three facts make it a sign-reversing involution:
1. **Splice is monotone.** For `i = k₀+1` the boundary inequality `col (k₀+1) i₀
   ≤ col k₀ i₀.succ` is exactly the badness at `(i₀,k₀)`. For `i = k₀` it is
   `col k₀ i₀ ≤ col (k₀+1) i₀.succ`, which follows from per-level-strict at level
   `i₀` (from `hs` if `i₀ = 0`, else from the drop condition at row `i₀−1`,
   which holds since `i₀` is the *first* bad row) composed with monotonicity. For
   `i ∉ {k₀,k₀+1}`, `τ i = i` and `spliceCol p p m = p`, trivially monotone.
2. **Weight is preserved.** `Path.weight = ∏ᵢ aᵢ^(colᵢ₊₁−colᵢ)`. Swapping the two
   paths' suffixes leaves the *per-row sum of the two exponents* invariant — for
   the straddling row `i₀`, `col k₀ i₀.succ + col (k₀+1) i₀.succ` is unchanged
   (the two values are just reassigned), and every other row's pair is swapped
   wholesale. So `aᵢ^x·aᵢ^y = aᵢ^(x+y)` gives `∏(family) weight` invariant. With
   the sign flip, `signedWeight F + signedWeight (swap F) = 0`.
3. **Involutive.** `(i₀,k₀)` is preserved by the swap: levels `≤ i₀` are
   untouched, and the badness at `(i₀,k₀)` survives because `new col k₀ i₀.succ =
   old col (k₀+1) i₀.succ ≥ old col (k₀+1) i₀ = new col (k₀+1) i₀` by
   *monotonicity of the swapped-in path*. Minimality below `i₀`/`k₀` is also
   preserved (those cols are untouched). Since `(i₀,k₀)` is the unique canonical
   witness, the second swap re-selects it and undoes the first.

## The six obligations (branch `i5b-involution-wip`, in `LGV.lean`)

1. **`exists_firstBad`** (line ~344). Produce `i₀, k₀, h₁` + badness + "rows
   below `i₀` good" + "adjacent indices below `k₀` at `i₀` good". *Strategy:*
   `i₀` = `Finset.min'` of the (nonempty, from `hbad`) finset of bad rows;
   `k₀` via `Nat.find` over adjacent violations at `i₀`; minimality from
   `Finset.min'`-is-a-lower-bound and `Nat.find_min`. The telescoping lemma
   (adjacent violation exists ⟸ any violation) is needed to populate `k₀`.
   **Must be canonical** (least) — don't weaken to mere existence, or obligation
   6 breaks.
2. **`columnSwap` splice-`hbdry`** (line ~355, first `sorry`). The per-`i`
   monotonicity boundary condition; case on `i = k₀ / k₀+1 / else` as in fact 1.
   Uses `e.choose_spec` for badness + the per-level-strict-at-`i₀` sub-argument.
3. **`columnSwap` source** (line ~356, 2nd `sorry`). `(splicePath …).source = s i`
   via `spliceCol_zero _ _ (Fin.succ_pos i₀)` then `(G.1.2 i).2.1`. (Add a
   `splicePath_source` lemma independent of `hbdry`.)
4. **`columnSwap` sink** (line ~356, 3rd `sorry`). `(splicePath …).sink =
   t ((σ*τ) i)` via `spliceCol_last` then `(G.1.2 (τ i)).2.2`, with
   `(σ*τ) i = σ (τ i)` (`Equiv.Perm.mul_apply`).
5. **`columnSwap` ¬Nonint result** (line ~356, 4th `sorry`). The swapped family
   still violates the drop at `(i₀,k₀)` (fact 3's badness-preservation) ⇒
   `¬ Nonint`.
6. **`columnSwap_cancel`** (fact 2), **`columnSwap_fixed`** (σ changes:
   `σ*τ ≠ σ` since `τ ≠ 1`; independent of the weight), **`columnSwap_invol`**
   (fact 3 + uniqueness of the canonical witness ⇒ `choose (swap G) = (i₀,k₀)`,
   then `splice∘splice = id` on the two columns). `columnSwap_invol` is the
   hardest; budget most of the time here.

`lgv_unconditional` is already assembled from these — once the six are filled it
is sorry-free, and `#print axioms` should give `[propext, Classical.choice,
Quot.sound]`.

## Gotchas

- **Dependent `Σ`/subtype**: proving equalities of signed systems (for
  `columnSwap_invol`) needs `signedSystem_eq`-style transport (see `LGV.lean`);
  `subst` the permutation equality after `obtain ⟨σ,φ⟩`.
- **`Fin` adjacency**: `k₀+1` is `(⟨k₀.val+1, h₁⟩ : Fin ℓ)`; `Equiv.swap`
  needs `DecidableEq` (present). Reason about `.val` with `omega`.
- **ℕ-truncated subtraction** in `Path.weight` exponents: all `col` differences
  are over `col i ≤ col i.succ` (monotone), so no truncation — but the
  exponent-sum identity in fact 2 must be proved as a ℕ equation (`pow_add`),
  with each summand nonneg.
- Keep `0 < n` and `StrictMono s/t` threaded; `lgv_unconditional` already has
  them.

## Build

`lake build LeanSchur.SixVertex.LGV`. First compile ~90–130 s (imports
`Mathlib`); the live tree occasionally needs a retry on a spurious "unknown
target" (concurrent `lake` from other instances). Verify with `#print axioms
LeanSchur.SixVertex.lgv_unconditional`.
