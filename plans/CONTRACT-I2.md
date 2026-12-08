# Contract out — I2 (`hsuper` + skew-Schur definition, Layer 0)

**Status: DONE.** `lake build` is green and `sorry`-free (8662 jobs). Axiom
footprint of the exported theorems is exactly `[propext, Classical.choice,
Quot.sound]` — the three standard Mathlib axioms, no `sorryAx`. This file is the
interface I4 / I6 / I7 `import` and build on — the Lean *signatures*, not the
proofs. You do **not** need to re-read the I2 proofs.

Two files, both `import`-able via `import LeanSchur.SixVertex.Hsuper` /
`import LeanSchur.SixVertex.SkewSchur`. Everything is under
`namespace LeanSchur.SixVertex`; `R` is any `CommRing`; `open PowerSeries`.

---

## `LeanSchur/SixVertex/Hsuper.lean`

The right-hand side of Cor 1.5: the supersymmetric complete homogeneous
`hₖ(a | b)`, defined as a `PowerSeries` coefficient. No division, no analysis.

```lean
-- the formal inverse of (1 − a·X), i.e. Σₖ aᵏXᵏ
noncomputable def geomSeries (a : R) : R⟦X⟧ := mk fun k => a ^ k
@[simp] theorem coeff_geomSeries (a : R) (k : ℕ) : coeff k (geomSeries a) = a ^ k
theorem geomSeries_eq (a : R) : geomSeries a = 1 + C a * (X * geomSeries a)
theorem one_sub_mul_geomSeries (a : R) : (1 - C a * X) * geomSeries a = 1

-- the generating series and its coefficients
noncomputable def hsuperSeries (a b : Fin n → R) : R⟦X⟧ :=
  ∏ i, (1 + C (b i) * X) * geomSeries (a i)
noncomputable def hsuper (a b : Fin n → R) (k : ℕ) : R := coeff k (hsuperSeries a b)
@[simp] theorem coeff_hsuperSeries (a b : Fin n → R) (k : ℕ) :
    coeff k (hsuperSeries a b) = hsuper a b k            -- rfl
theorem mk_hsuper (a b : Fin n → R) : (mk fun k => hsuper a b k) = hsuperSeries a b

-- Lemma 0.1, cleared-denominator form (holds over ANY CommRing)
theorem hsuper_genfun (a b : Fin n → R) :
    (∏ i, (1 - C (a i) * X)) * (mk fun k => hsuper a b k) = ∏ i, (1 + C (b i) * X)

-- single-pair closed form (the n = 1 computation I4 needs per row)
theorem hsuper_single_zero (a b : R) : hsuper (fun _ : Fin 1 => a) (fun _ => b) 0 = 1
theorem hsuper_single_succ (a b : R) (k : ℕ) :
    hsuper (fun _ : Fin 1 => a) (fun _ => b) (k + 1) = a ^ (k + 1) + b * a ^ k

-- b = 0 degeneration, the hook for milestone M1
theorem hsuperSeries_zero_right (a : Fin n → R) :
    hsuperSeries a (fun _ => 0) = ∏ i, geomSeries (a i)
```

## `LeanSchur/SixVertex/SkewSchur.lean`

The left-/middle-term of Cor 1.5: the skew Schur function, **defined** as the
Jacobi–Trudi determinant (recon §B0: no Schur basis in Mathlib to match, so this
is by definition, sidestepping §B1 abstract Jacobi–Trudi).

```lean
-- hsuper zero-extended to ℤ by the Jacobi–Trudi convention hₘ = 0 for m < 0
noncomputable def hsuperZ (a b : Fin n → R) (k : ℤ) : R :=
  if 0 ≤ k then hsuper a b k.toNat else 0
@[simp] theorem hsuperZ_ofNat (a b : Fin n → R) (k : ℕ) : hsuperZ a b (k : ℤ) = hsuper a b k
@[simp] theorem hsuperZ_neg (a b : Fin n → R) {k : ℤ} (hk : k < 0) : hsuperZ a b k = 0

-- s_{λ/μ}(a | b) := det( h_{λᵢ − μⱼ − i + j}(a | b) )
noncomputable def skewSchur (a b : Fin n → R) {ℓ : ℕ} (lam mu : Fin ℓ → ℕ) : R :=
  (Matrix.of fun i j : Fin ℓ =>
    hsuperZ a b ((lam i : ℤ) - (mu j : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ))).det
theorem skewSchur_one (a b : Fin n → R) (lam mu : Fin 1 → ℕ) :
    skewSchur a b lam mu = hsuperZ a b ((lam 0 : ℤ) - (mu 0 : ℤ))
```

---

## Notes & caveats for downstream

1. **`hsuper_genfun` is division-free on purpose.** The paper's
   `∏ (1+zbᵢ)/(1−zaᵢ)` is realised as `(∏ (1−aᵢX)) · Σ hₖ Xᵏ = ∏ (1+bᵢX)` — the
   identity you clear denominators to. If I4/I7 want the "series = product" shape,
   multiply through by `∏ geomSeries (a i)` (each factor is the inverse of
   `1 − aᵢX` by `one_sub_mul_geomSeries`), or work directly from `hsuperSeries`.

2. **The negative-index convention is load-bearing.** `skewSchur` computes the
   index in `ℤ` and routes it through `hsuperZ`, **not** `Int.toNat` on `hsuper`.
   Negative subscripts give `0` (`hsuperZ_neg`), nonneg ones give `hsuper`
   (`hsuperZ_ofNat`). Using `ℕ`-subtraction would wrongly give `h₀ = 1` below the
   diagonal. This is a deliberate sharpening of the brief's loose
   `hsuper a b (λᵢ−μⱼ−i+j)`.

3. **Single-pair is the per-row brick for I4.** `hsuper_single_{zero,succ}` give
   the two-term series `(1 + bX)(1 − aX)⁻¹ ↦ (1, a+b, a²+ba, …)` one row at a time
   (machine-doc Lemma 2.3 / Hardt Lemma 4.3). I4's job is to multiply these across
   rows and match a single lattice path.

4. **`b = 0` milestone (M1).** `hsuperSeries_zero_right` collapses the model to the
   five-vertex case: `hₖ(a | 0) = hₖ(a)` is `coeff k (∏ geomSeries aᵢ)`, the
   ordinary complete homogeneous. I6 should specialise here first.

5. **Partition representation.** `skewSchur` takes `lam mu : Fin ℓ → ℕ` (parts,
   intended weakly decreasing — not enforced). Same lightweight choice as I1's
   `occCols`; the `YoungDiagram` / `Nat.Partition` bridge is still deferred to
   Plan 3 (CONTRACT-I1 note 5). Keep `ℓ = max(ℓ(λ), ℓ(μ))`, pad with zero parts.

6. **`noncomputable` throughout** — forced by `PowerSeries`/`MvPolynomial` rings.
   Numeric sanity checks go via the closed-form lemmas + `norm_num`, not `decide`
   (CONTRACT-I1 note 3).

## Not done in I2 (by design)
Paths & the config↔paths bijection (I3), single-path = `hsuper` (I4), LGV (I5),
the determinant collapse at `b = 0` (I6) and full Cor 1.5 (I7). No proof yet that
`Z = skewSchur` — that is the whole point of I3–I7.
