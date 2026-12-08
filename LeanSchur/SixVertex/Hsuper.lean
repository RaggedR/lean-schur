import Mathlib

/-!
# Layer 0: the supersymmetric complete homogeneous functions `hsuper`

This is instance I2 of Plan 1 (see `plans/WORK-BREAKDOWN-1.md`). It builds the
right-hand side of the target Corollary 1.5: the symmetric functions the lattice
model will be shown to compute.

## The object

For two families of parameters `a b : Fin n → R` over a commutative ring `R`,
`hsuper a b k` is the `kth` coefficient of the formal power series

  `∏ᵢ (1 + bᵢ·X)·(1 − aᵢ·X)⁻¹ ∈ R⟦X⟧`

(the supersymmetric complete homogeneous function `hₖ(a | b)`; BHKW eq. 1.19,
machine-doc Object "Supersymmetric complete homogeneous", Lemma 0.1).

## No division: the geometric series *is* the inverse

Over a general `CommRing R` there is no `(1 − aᵢX)⁻¹`. Its formal inverse is the
geometric series `Σₖ aᵏ Xᵏ` (`geomSeries a`), justified by the ring identity
`(1 − a·X)·Σₖ aᵏXᵏ = 1` (`one_sub_mul_geomSeries`). We therefore *define* `hsuper`
through `geomSeries`, and state the generating-function identity (Lemma 0.1) in
its honest, inverse-free, "cleared-denominator" form

  `(∏ᵢ (1 − aᵢX)) · (Σₖ hₖ Xᵏ) = ∏ᵢ (1 + bᵢX)`      (`hsuper_genfun`)

which holds over any commutative ring. Nothing here is analytic.

## Contract out (for I4, I6, I7)

`hsuper`, `hsuper_genfun`, `hsuper_single_zero`, `hsuper_single_succ`. At `b = 0`
(`hsuper_zero_right`) this degenerates to the ordinary complete homogeneous `hₖ(a)`,
the `b = 0` milestone M1.
-/

open PowerSeries

namespace LeanSchur.SixVertex

variable {R : Type*} [CommRing R]

/-- The geometric power series `Σₖ aᵏ Xᵏ`, i.e. the formal inverse of `1 − a·X`. -/
noncomputable def geomSeries (a : R) : R⟦X⟧ := mk fun k => a ^ k

@[simp] theorem coeff_geomSeries (a : R) (k : ℕ) : coeff k (geomSeries a) = a ^ k := by
  rw [geomSeries, coeff_mk]

/-- The defining fixed-point equation of the geometric series:
`Σ aᵏXᵏ = 1 + a·X·(Σ aᵏXᵏ)`. -/
theorem geomSeries_eq (a : R) : geomSeries a = 1 + C a * (X * geomSeries a) := by
  ext m
  rcases m with _ | k
  · simp
  · simp [coeff_C_mul, coeff_succ_X_mul, pow_succ']

/-- `1 − a·X` times the geometric series is `1`: the series is the formal inverse. -/
theorem one_sub_mul_geomSeries (a : R) : (1 - C a * X) * geomSeries a = 1 := by
  have h := geomSeries_eq a
  rw [sub_mul, one_mul, mul_assoc]
  nth_rewrite 1 [h]
  ring

variable {n : ℕ}

/-- The power series `∏ᵢ (1 + bᵢ·X)·(1 − aᵢ·X)⁻¹`, with `(1 − aᵢX)⁻¹` realised as
`geomSeries aᵢ`. -/
noncomputable def hsuperSeries (a b : Fin n → R) : R⟦X⟧ :=
  ∏ i, (1 + C (b i) * X) * geomSeries (a i)

/-- `hsuper a b k = hₖ(a | b)`, the `kth` coefficient of `∏ᵢ (1 + bᵢX)(1 − aᵢX)⁻¹`. -/
noncomputable def hsuper (a b : Fin n → R) (k : ℕ) : R :=
  coeff k (hsuperSeries a b)

@[simp] theorem coeff_hsuperSeries (a b : Fin n → R) (k : ℕ) :
    coeff k (hsuperSeries a b) = hsuper a b k := rfl

/-- The generating series reassembled from its coefficients is `hsuperSeries`. -/
theorem mk_hsuper (a b : Fin n → R) : (mk fun k => hsuper a b k) = hsuperSeries a b := by
  ext k; rw [coeff_mk]; rfl

/-- **Lemma 0.1 (generating function), cleared-denominator form.**
`(∏ᵢ (1 − aᵢX)) · (Σₖ hₖ(a|b) Xᵏ) = ∏ᵢ (1 + bᵢX)` in `R⟦X⟧`. Division-free, so it
holds over any commutative ring. -/
theorem hsuper_genfun (a b : Fin n → R) :
    (∏ i, (1 - C (a i) * X)) * (mk fun k => hsuper a b k) = ∏ i, (1 + C (b i) * X) := by
  rw [mk_hsuper, hsuperSeries, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show (1 - C (a i) * X) * ((1 + C (b i) * X) * geomSeries (a i))
        = (1 + C (b i) * X) * ((1 - C (a i) * X) * geomSeries (a i)) by ring,
      one_sub_mul_geomSeries, mul_one]

/-! ### The single-pair closed form (Lemma 0.1, `n = 1`) -/

/-- For one pair `(a, b)`, `(1 + bX)(1 − aX)⁻¹ = geomSeries a + b·(X·geomSeries a)`. -/
private theorem hsuperSeries_single (a b : R) :
    hsuperSeries (fun _ : Fin 1 => a) (fun _ => b)
      = geomSeries a + C b * (X * geomSeries a) := by
  simp only [hsuperSeries, Fin.prod_univ_one]; ring

/-- `h₀(a | b) = 1`. -/
theorem hsuper_single_zero (a b : R) :
    hsuper (fun _ : Fin 1 => a) (fun _ => b) 0 = 1 := by
  rw [hsuper, hsuperSeries_single, map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero,
    add_zero, coeff_geomSeries, pow_zero]

/-- `h_{k+1}(a | b) = a^{k+1} + b·aᵏ`. -/
theorem hsuper_single_succ (a b : R) (k : ℕ) :
    hsuper (fun _ : Fin 1 => a) (fun _ => b) (k + 1) = a ^ (k + 1) + b * a ^ k := by
  rw [hsuper, hsuperSeries_single, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_geomSeries,
    coeff_geomSeries]

/-! ### The `b = 0` degeneration (milestone M1): ordinary complete homogeneous -/

/-- At `b = 0`, `∏ᵢ (1 + 0·X)·(1 − aᵢX)⁻¹ = ∏ᵢ geomSeries aᵢ`, so `hₖ(a | 0) = hₖ(a)`.
This is the hook the `b = 0` milestone hangs on. -/
theorem hsuperSeries_zero_right (a : Fin n → R) :
    hsuperSeries a (fun _ => 0) = ∏ i, geomSeries (a i) := by
  simp [hsuperSeries]

end LeanSchur.SixVertex
