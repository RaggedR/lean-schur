# Contract out — I4 (single-path evaluation = `hsuper`, **b = 0 slice**)

**Status: DONE (b = 0 slice).** `lake build` is green and `sorry`-free (8664
jobs). `#print axioms singlePathSum_eq_hsuperZ` = `[propext, Classical.choice,
Quot.sound]` — no `sorryAx`, no `native_decide` axiom. Same for
`singlePath_eq_hsuper` and `singlePathSum_eq_zero_of_lt`. This file is the
interface I6 `import`s and builds on. Read this plus `CONTRACT-I3.md` and
`WORK-BREAKDOWN-1.md`; you do **not** need to re-read the I4 proofs.

Everything is in `LeanSchur/SixVertex/SinglePath.lean`, namespace
`LeanSchur.SixVertex`, `R` any `CommRing`. Depends on I2 (`hsuper`, `hsuperZ`) and
I3 (`Path`).

---

## How to build
```bash
cd ~/git/lean-schur
lake build                             # whole project; or:
lake build LeanSchur.SixVertex.SinglePath
```
Toolchain unchanged: Lean `v4.32.0`, Mathlib `@ v4.32.0`. Do **not** bump the pin.

---

## The headline theorem (the named I4 contract)

```lean
/-- The weighted sum over single down-right paths from source `s` to sink `t`. -/
noncomputable def singlePathSum (a : Fin n → R) (s t : Fin M) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : Path n M => p.source = s ∧ p.sink = t), p.weight a

/-- The I6 contract: the single-path sum is the ℤ-indexed Jacobi–Trudi entry. -/
theorem singlePathSum_eq_hsuperZ (a : Fin n → R) (s t : Fin M) :
    singlePathSum a s t = hsuperZ a (0 : Fin n → R) ((t : ℤ) - (s : ℤ))
```

`singlePathSum_eq_hsuperZ` is the single statement I6 feeds to `Matrix.det`: the
`(i,j)` entry of the Jacobi–Trudi matrix `hsuperZ a 0 (λᵢ − μⱼ − i + j)` is the
single-path sum from the shifted source column of `j` to the shifted sink column
of `i`, because that column difference (in `ℤ`) *is* `λᵢ − μⱼ − i + j`. The
negative-index case is already folded in (see below), so I6 does **not** branch.

The two one-sided lemmas behind it (also exported):

```lean
/-- b = 0: the single-path sum s → t is the complete homogeneous hₖ(a). -/
theorem singlePath_eq_hsuper (a : Fin n → R) (s t : Fin M) (hst : s ≤ t) :
    singlePathSum a s t = hsuper a (0 : Fin n → R) ((t : ℕ) - (s : ℕ))

/-- No monotone path has sink < source, so the sum vanishes there. -/
theorem singlePathSum_eq_zero_of_lt (a : Fin n → R) (s t : Fin M) (hts : t < s) :
    singlePathSum a s t = 0
```

Proof shape: a weight-preserving bijection (`Finset.sum_bij'`) between
`{p : Path | source = s, sink = t}` and `Finset.finsuppAntidiag univ (t − s)`
(step vector ↔ composition), whose right-hand side is
`hsuper a 0 (t − s) = coeff (t−s) (∏ᵢ geomSeries aᵢ)` via `PowerSeries.coeff_prod`.

## Supporting API (final names, reusable)

```lean
-- Fintype so `Finset.univ : Finset (Path n M)` makes sense:
noncomputable instance instFintypePath : Fintype (Path n M)
instance : DecidablePred (Monotone : (Fin (n + 1) → Fin M) → Prop)
theorem Path.ext' {p q : Path n M} (h : p.col = q.col) : p = q

-- the step vector of a path and its telescoping sum:
def Path.step (p : Path n M) (i : Fin n) : ℕ := (p.col i.succ : ℕ) - (p.col i.castSucc : ℕ)
theorem Path.weight_eq_prod_step (p) (a) : p.weight a = ∏ i, a i ^ Path.step p i   -- rfl
theorem Path.sum_step (p : Path n M) : ∑ i, Path.step p i = (p.sink : ℕ) - (p.source : ℕ)

-- hsuper at b = 0 as a sum over compositions (the RHS of the bijection):
theorem hsuper_zero_right_eq (a : Fin n → R) (k : ℕ) :
    hsuper a (0 : Fin n → R) k = ∑ l ∈ Finset.finsuppAntidiag Finset.univ k, ∏ i, (a i) ^ (l i)
```

Internal helpers (not part of the contract, but present): `colExt` (clamped
column extension `ℕ → ℕ`, monotone, for `Finset.sum_range_tsub` telescoping),
`preSum` (prefix sum of a step `Finsupp`), `recon` (rebuild the path from a step
vector), `stepFinsupp`, and the `recon_source/sink/step`, `preSum_*` lemmas.

---

## Notes & caveats for downstream (I6)

1. **Still the restricted config set, not `PathFamily`.** `singlePathSum` sums over
   the `Path` type directly. I3's deferred `{nonint configs} ≃ {valid PathFamily}`
   bijection (I3b) is still open; I6's LGV will index its determinant by single-path
   endpoints, which is all `singlePathSum_eq_hsuperZ` needs.
2. **Weight convention matched exactly.** `Path.weight` is I3's `b = 0` per-row
   product `∏ᵢ aᵢ^(Δcol)` (contract-I3 note 2). I4 confirms: summing it over all
   monotone paths `s → t` gives `hₖ(a)` with `k = t − s`, the *ordinary* complete
   homogeneous (= `hsuper a 0` by `hsuperSeries_zero_right`). The `b`-correction
   `(1 + z bᵢ)` is I7/M2.
3. **The `Fin M` ceiling is free.** A monotone path `s → t` stays in `[s, t] ⊆
   [0, M)`, so `recon` lands in `Fin M` with no obstruction — the bijection is onto
   *all* compositions of `t − s`, which is why the sum is the full `hₖ`, not a
   truncated/ballot count. If a future variant needs a bounded strip, this is the
   lemma that would change.
4. **Negative index = empty path set.** `hsuperZ`'s zero-extension (I2) and
   `singlePathSum_eq_zero_of_lt` agree on the `t < s` case, so the Jacobi–Trudi
   sub-diagonal entries are handled without a `max(0, ·)` hack.

## Deferred (NOT done — downstream of I4)

- **I5 (LGV).** The determinant = signed sum over non-intersecting families. Still
  standalone; it will consume `singlePathSum` as the single-path building block.
- **I6 (collapse at b = 0).** Assemble `Z_eq_nonintersecting_sum` (I3) + `lgv` (I5)
  + `singlePathSum_eq_hsuperZ` (I4) into `Z = skewSchur` at `b = 0`.
- **I7 (turn on b).** Generalise `Path.weight` and this lemma from `aᵢ^(Δcol)` to
  the two-term `(1 + z bᵢ)/(1 − z aᵢ)` series; prove the full `hsuper a b k`.

## Reused (unchanged)
From I2: `hsuper`, `hsuperSeries_zero_right`, `geomSeries`, `coeff_geomSeries`,
`hsuperZ`, `hsuperZ_ofNat`, `hsuperZ_neg`. From I3: `Path`, `Path.source`,
`Path.sink`, `Path.weight`.
