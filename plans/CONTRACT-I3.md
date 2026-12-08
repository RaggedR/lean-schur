# Contract out — I3 (config ↔ non-intersecting paths, **b = 0 slice**)

**Status: DONE (b = 0 slice).** `lake build` is green and `sorry`-free (8663
jobs). `#print axioms Z_eq_nonintersecting_sum` = `[propext, Classical.choice,
Quot.sound]` — no `sorryAx`, no `native_decide` axiom. This file is the interface
I4 / I5 / I6 `import` and build on. Read this plus `WORK-BREAKDOWN-1.md`; you do
**not** need to re-read the I3 proofs.

The scope choice (b = 0 first) was deliberate and approved: it is the recommended
M1 milestone target, and it makes the hardest part of Lemma 2.2 evaporate (see
"Deferred" below). Everything here is in `LeanSchur/SixVertex/Paths.lean`,
namespace `LeanSchur.SixVertex`, `R` any `CommRing`.

---

## How to build
```bash
cd ~/git/lean-schur
lake build                       # whole project; or:
lake build LeanSchur.SixVertex.Paths
```
Toolchain unchanged: Lean `v4.32.0`, Mathlib `@ v4.32.0`. Do **not** bump the pin.

---

## The headline theorem (the named I3 contract)

```lean
theorem Z_eq_nonintersecting_sum (a : Fin n → R) (top bot : Fin M → Occ) :
    Z n M a (0 : Fin n → R) top bot =
      ∑ C ∈ Finset.univ.filter
          (fun C : Config n M => C.Matches top bot ∧ C.Admissible ∧ C.Nonintersecting),
        C.weight a (0 : Fin n → R)
```

At `b = 0`, `Z` is the weighted sum over boundary-matching configurations that are
admissible **and** non-intersecting — i.e. over non-intersecting lattice-path
families, realised here as the restricted set of configurations. Proof: restrict
the `Z_eq_sum_filter` sum via `Finset.sum_subset`; every dropped term is zero
(inadmissible ⇒ I1's `weight_eq_zero_of_not_admissible`; crossing ⇒
`weight_eq_zero_of_hasCrossing`).

## Supporting API (final names)

```lean
-- The "non-intersecting ⟺ no crossing" dictionary, on configs:
def Config.HasCrossing (C : Config n M) : Prop := ∃ i j, C.vertexAt i j = (true,true,true,true)
instance : Decidable C.HasCrossing
def Config.Nonintersecting (C : Config n M) : Prop := ¬ C.HasCrossing      -- Decidable

theorem weightAt_eq_zero_of_full (C) (a) {i j}
    (h : C.vertexAt i j = (true,true,true,true)) : C.weightAt a (0 : Fin n → R) i j = 0
theorem weight_eq_zero_of_hasCrossing (C) (a) (h : C.HasCrossing) : C.weight a (0 : Fin n → R) = 0

-- Path vocabulary (for I4's single-path = hₖ, and I5's LGV determinant index):
structure Path (n M : ℕ) where
  col  : Fin (n + 1) → Fin M        -- column at each vertical level
  mono : Monotone col               -- down-and-right
def Path.source (p : Path n M) : Fin M := p.col 0
def Path.sink   (p : Path n M) : Fin M := p.col (Fin.last n)
def Path.weight (p : Path n M) (a : Fin n → R) : R
  := ∏ i : Fin n, a i ^ ((p.col i.succ : ℕ) - (p.col i.castSucc : ℕ))   -- b = 0 weight

abbrev PathFamily (n M ℓ : ℕ) := Fin ℓ → Path n M
def PathFamily.Nonintersecting {ℓ} (F) : Prop := ∀ i, StrictMono (fun k => (F k).col i)
def PathFamily.sources {ℓ} (F) : Fin ℓ → Fin M := fun k => (F k).source
def PathFamily.sinks   {ℓ} (F) : Fin ℓ → Fin M := fun k => (F k).sink
def PathFamily.weight  {ℓ} (F) (a : Fin n → R) : R := ∏ k, (F k).weight a
```

---

## Notes & caveats for downstream

1. **The "path family" is the restricted config set.** `Z_eq_nonintersecting_sum`
   realises non-intersecting families as `{C | Matches ∧ Admissible ∧
   Nonintersecting}`, not yet as the explicit `PathFamily` type. The `Path` /
   `PathFamily` vocabulary is defined (for stating I4/I5), but the bijection
   `{nonint configs} ≃ {valid PathFamily}` is **not yet proved** — see Deferred.
   For now I5's LGV can be stated either on the restricted config set or, once the
   bijection lands, on `PathFamily`.
2. **Single-path weight convention.** `Path.weight` is the `b = 0` per-row product
   `aᵢ^(Δcol)`. In row `i` a path makes `col i.succ − col i.castSucc` rightward
   steps; the turn vertex ω₅ has weight `aᵢ + bᵢ = aᵢ` here, the through vertex ω₄
   weight `aᵢ`, the straight-down ω₃ weight `1 = aᵢ^0`. I4 must match this: a
   single path source `μⱼ` → sink `λᵢ` has weight `hₖ(a)` with `k = λᵢ − μⱼ − i + j`
   (ordinary complete homogeneous at `b = 0`), summing `Path.weight` over all
   monotone paths with the given endpoints.
3. **`Nonintersecting` on families is per-level strict order.** For down-right
   paths, pairwise vertex-disjoint ⟺ strictly increasing columns at every level
   (`PathFamily.Nonintersecting`). On configs it is the single local predicate "no
   ω₂". These two notions are reconciled by the (deferred) bijection.
4. **Teeth.** The `n = 2`, λ=(1), μ=∅ fixture: the `Matches ∧ Admissible ∧
   Nonintersecting` filter has card `2` (`native_decide`), and `Z … (b:=0) = a₁+a₂`.
   These are independent of the main theorem.

## Deferred (NOT done — the rest of Lemma 2.2)

- **The b ≠ 0 crossing resolution (→ I7 / M2).** When `b ≠ 0`, ω₂ has weight `b ≠ 0`,
  so crossing configs survive and `Z_eq_nonintersecting_sum` is **false** as stated.
  The fix is the free-fermion vertex-local resolution (Naprienko Prop A.2): rewrite
  each crossing as its two non-crossing resolutions using `freeFermion`
  (`ω₁ω₂+ω₃ω₄ = ω₅ω₆`). This is the single hardest sub-lemma in Plan 1 and is
  deliberately out of this slice.
- **The explicit bijection `{nonint configs} ≃ {valid PathFamily}` (→ I3b).** Two
  directions:
  - *encode* `PathFamily → Config` (light up `ver i j = ∃ k, (F k).col i = j`, and
    the half-open horizontal runs), prove it lands in `Admissible ∧ Nonintersecting`,
    is injective, and weight-preserving (`(encode F).weight a 0 = F.weight a 0`);
  - *decode* `Config → PathFamily` (path `k` = `k`-th smallest occupied column at
    each level, via `Finset.orderEmbOfFin`), needing the lemma that the number of
    occupied vertical edges is **level-independent** in a crossing-free admissible
    config (stone conservation summed over a row). Monotonicity of `col` then
    follows from no-crossing.
  Budget this as its own instance; it is the "1 (budget 2)" variance the work
  breakdown flagged for I3.

## Reused from I1 (unchanged)
`Config`, `vertexAt`, `legalWeight` (ω₂ = `b`), `weight`, `weightAt`, `Admissible`,
`Matches`, `Z`, `Z_eq_sum_filter`, `weight_eq_zero_of_not_admissible`, `freeFermion`.
