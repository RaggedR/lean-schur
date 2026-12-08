# PLAN 4 (ROUGH) — Type B: Schur Q-functions, spin characters, Theorem 1.8

> **This is a rough plan, not the final one.** Produce
> `DETAILED-PLAN-4-type-B-schur-Q.md`. First read `~/.claude/AGENT.md`.
> Paper: [`../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf`](../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf)
> · arXiv:[2612.07760](https://arxiv.org/abs/2612.07760). Read §1.1 (type B), §1.5,
> Lemma 1.2 (eqs 1.11–1.12), eq 1.7 (Sergeev–Schur), Prop 1.7 (eq 1.23),
> **Theorem 1.8** (eq 1.25), §2.1 (marked shifted tableaux), §2.3, §4.6–4.11.

## Scope

The hardest layer: the type-B / projective-representation story. Schur's
Q-functions, the subring Γ = ℤ[q₁,q₃,q₅,…] ⊂ Λ, the twisted Heisenberg algebra,
the semi-infinite-lattice asymmetric six-vertex model over ℤ[½], Jing's vertex
operators, and the commuting square (Thm 1.8) tying R_A, R_B, Λ, Γ and the two
Fock spaces together. This is where almost no Mathlib substrate exists.

## Targets

1. **Strict partitions SP, marked shifted tableaux (§2.1), Γ ⊂ Λ** — Γ generated
   by the odd power sums / the qₙ with generating function Q(z) = Σ zⁿqₙ =
   ∏ᵢ(1+zxᵢ)/(1−zxᵢ) (eq 1.6).
2. **Schur Q-functions Q_λ, λ ∈ SP** (eq 1.7, Sergeev–Schur duality form):
   coefficients in the expansion of Q(z₁)…Q(zₙ)∏_{i<j}(zᵢ−zⱼ)/(zᵢ+zⱼ). Show
   {Q_λ} is a basis of Γ. Pfaffian (Schur's Pfaffian) formula for Q_λ.
3. **Twisted Heisenberg relations — Lemma 1.2 (eqs 1.11–1.12):**
   Q^⊥(z)Q(w) = (1+zw)/(1−zw) · Q(w)Q^⊥(z), Q(z)Q(−z)=Q^⊥(z)Q^⊥(−z)=1, etc.
4. **Semi-infinite lattice & 𝓕_B^(0) over ℤ[½]** (§4.6–4.9) — half-Maya diagrams
   / strict partitions, open boundary on the left, the model on [1,n]×ℤ>0.
   The factor 2^{−ℓ(λ)} (Prop 1.7) is why ℤ[½] is forced.
5. **Prop 1.7 (eq 1.23) & Jing's operators** — σ_B ∘ Q(z) = Q(z) ∘ σ_B; the
   product Q(z)Q^⊥(−z⁻¹) is a new presentation of Jing's vertex operators for
   Schur Q-functions over ℤ[½] (Cor 4.31).
6. **Theorem 1.8 (eq 1.25)** — the commuting diagram of ring homomorphisms over
   ℤ[½] linking R_A →^Π R_B, ch_A, ch_B, ch_A′, ch_B′, Λ →^π Γ, and 𝓕_A^(0),
   𝓕_B^(0), with π : hₙ ↦ qₙ and products given by the transfer matrices on the
   double / semi-infinite lattice.
7. **Spin characters of Sₙ (§4.11)** — the type-B characteristic map ch_B and the
   projective/spin character theory it computes (the Clifford–Hecke algebra 𝓗ₙ =
   Clₙ ⋊ ℂSₙ, Sergeev duality with the queer Lie superalgebra q(m)).

## Mathlib: have vs. missing

- **Have:** `CliffordAlgebra`, `Matrix.det`, graded modules, `ℤ[½]` as a
  localization. Pfaffians: **check** — `Matrix.Pfaffian` may be minimal or
  absent; if absent, building a usable Pfaffian theory is itself a sub-project.
- **From Plans 2 & 3:** Λ, Hall pairing, Fock space, σ_A, the transfer-matrix
  pattern. **Hard dependencies.**
- **Missing (this plan builds, and it is almost everything):** Γ and the Schur
  Q-basis; strict partitions / marked shifted tableaux; the twisted Heisenberg
  algebra; the semi-infinite lattice model over ℤ[½]; Jing's operators; and the
  entire projective/spin representation theory of Sₙ (Clifford–Hecke algebra,
  queer Lie superalgebra, Sergeev duality). **None of the type-B representation
  theory is in Mathlib**, and most of it has no partial substrate at all.

## Key difficulties

- **Scoping R_B and the spin characters.** As in Plan 3, decide whether to build
  R_B from honest projective/spin representation theory (very large — queer Lie
  superalgebra, Sergeev duality, Clifford–Hecke modules) or to **define Γ and its
  product combinatorially** and prove Thm 1.8 on the symmetric-function side,
  treating the representation-theoretic content as motivation. Strongly consider
  the combinatorial route for a first pass; the honest route is a multi-year
  project on its own.
- **Pfaffians over ℤ[½].** The ∗-product on 𝓕_B uses a Pfaffian (the square root
  of a determinant of transfer-matrix coefficients). Confirm Mathlib's Pfaffian
  API; if thin, this is a prerequisite build with its own expansion/identity
  lemmas.
- **The 2^{−ℓ(λ)} normalisations** force working over ℤ[½] throughout; integral
  bookkeeping is more delicate than type A. Track the powers of 2 carefully.
- **Saving grace still holds:** everything is graded, degreewise finite, no
  analysis. The semi-infinite lattice is a `DirectSum` over strict partitions.

## Dependencies

**Depends on Plan 2 and Plan 3.** This is the top of the tower — do not start it
until the type-A Fock-space / correspondence infrastructure exists, since type B
is explicitly "type A extended to a semi-infinite lattice with ℤ[½] coefficients".

## Deliverable

`DETAILED-PLAN-4-…md`: the R_B / spin-character scoping decision (combinatorial
vs. honest, with reasons and a recommended first-pass), a verified verdict on
Mathlib's Pfaffian support, the Γ / Schur-Q / twisted-Heisenberg definitions in
Lean-ish form, Theorem 1.8 stated precisely as a commuting diagram of ring maps,
and the full Mathlib-gap list. Estimate: the largest of the four; realistically a
multi-year effort if done honestly, materially shorter if Γ and R_B are treated
combinatorially for a first pass. Be explicit about which version your detailed
plan targets.
