# PLAN 3 (ROUGH) — Type A: Fock space, boson–fermion correspondence, Theorem 1.6

> **This is a rough plan, not the final one.** Produce
> `DETAILED-PLAN-3-type-A-fock-space.md`. First read `~/.claude/AGENT.md`.
> Paper: [`../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf`](../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf)
> · arXiv:[2612.07760](https://arxiv.org/abs/2612.07760). Read §1.2–1.4, §4.1–4.5,
> Prop 1.3 (eq 1.15), Cor 1.5, **Theorem 1.6** (eq 1.21), and the
> Murnaghan–Nakayama section §4.5.

## Scope

The type-A superstructure: fermionic Fock space on Maya diagrams, the
boson–fermion correspondence σ_A **over ℤ**, the identification of the
asymmetric six-vertex transfer matrix with the Bernstein operators (Prop 1.3),
and the combinatorial ∗-product realising the outer tensor product on the
Grothendieck ring R_A — i.e. a lattice-model description of **Littlewood–
Richardson coefficients** (Thm 1.6). This is where the paper's three worlds meet.

## Targets

1. **Maya diagrams & the charge-c Fock space 𝓕_A^(c)** — doubly-infinite
   black/white go-stone sequences stabilising at ±∞, identified with partitions
   of fixed charge (Fig 1.1, p. 5). Free ℤ-module on Maya diagrams, graded by
   charge/energy. **Build the Maya↔partition bijection here (shared with Plan 1).**
2. **The boson–fermion correspondence σ_A : 𝓕_A^(c) → Λ**, |λ⟩ ↦ s_λ, as a
   ℤ-module isomorphism (diagram 1.14). Push the Hall inner product across so σ_A
   is an isometry.
3. **Six-vertex transfer matrix A(a,b) ∈ End 𝓕_A^(c)** on the *infinite* lattice
   (§4.2–4.3), defined degreewise by its finite matrix elements ⟨λ|A(a,b)|μ⟩.
   The integral version of the correspondence (§4.3) is a genuine contribution —
   mirror its care.
4. **Prop 1.3 (eq 1.15)** — the intertwiner:
   ch_A′ ∘ H(a)E(b) = A(a,b) ∘ ch_A′ and σ_A ∘ A(a,b) = ∏ᵢ (1+bxᵢ)/(1−axᵢ) · σ_A.
   **This is the technical heart of type A.** It says the transfer matrix *is*
   the product of Bernstein current operators. Everything else follows.
5. **Cor 1.4 / 1.5 (infinite version)** — V(z), V^⊥(z) from transfer matrices are
   the Bernstein operators (eq 1.17); partition function = supersymmetric skew
   Schur = Hall pairing (eqs 1.18–1.19).
6. **Theorem 1.6 (eq 1.21)** — the ∗-product |λ⟩∗|μ⟩ := det(A_{(αᵢ,βⱼ)})|μ⟩ (α|β
   Frobenius coords) makes 𝓕_A^(c) a commutative ring and ch_A′ a ring iso with
   (R_A, ⊠); the matrix elements are the LR coefficients c^λ_{μν} ∈ ℤ≥0.
7. **Murnaghan–Nakayama from the lattice (§4.5)** — power-sum multiplication as
   border-strip addition, read off the six-vertex configurations.

## Mathlib: have vs. missing

- **Have:** `DirectSum`, free modules of finite rank per degree, `Matrix.det`,
  `PowerSeries`, `LinearMap` algebra. All the grading machinery needed.
- **From Plan 2:** Λ, Schur basis, Hall inner product, H(z)/H^⊥(z), Lemma 1.1.
  **Hard dependency — do not start step 2 onward without it.**
- **Missing (this plan builds it):** Maya diagrams, Fock space, σ_A, the transfer
  matrix as a graded operator, the whole boson–fermion dictionary over ℤ. None of
  this is in Mathlib.
- **The Grothendieck ring R_A** (eq 1.1, induction product ⊠, characteristic map
  ch_A). Theorem 1.6 *names* R_A. Two routes: (a) build R_A honestly from
  `Representation`/character theory of Sₙ (large, but Mathlib has the pieces:
  irreducibles, induction, characters); or (b) **define R_A combinatorially** as
  (⊕ₙ K₀, ⊠) via its known iso to Λ and treat the "representation-theoretic
  origin" as motivation, proving the ring statement on the symmetric-function
  side. Route (b) makes Thm 1.6 reachable without formalizing Specht-module
  theory; route (a) is truer to the paper's claim. **Decide this explicitly** —
  it is the biggest scoping decision in the plan.

## Key difficulty & the saving grace

- **Saving grace (restate it in your plan):** 𝓕_A^(c) is graded with finite-rank
  pieces; A(a,b) and the vertex operators are defined by *finite* matrix
  elements. No analysis, no completion, no topology. "Infinite lattice" = a
  `DirectSum` with a degreewise-defined endomorphism. If a step seems to need a
  limit, re-encode degreewise.
- **Real difficulty:** Prop 1.3. Proving ch_A′ intertwines H(a)E(b) with the
  transfer matrix means matching (i) the single-row six-vertex weighted sum
  against (ii) the Pieri-style action of H(a)E(b) on s_λ. This is a bijective /
  weight-preserving argument over configurations. Budget most of the effort here
  and isolate the core combinatorial lemma.

## Dependencies

**Depends on Plan 2** (Λ, Hall pairing, Bernstein operators). Shares the
Maya↔partition bijection with **Plan 1**. Is the prerequisite substrate for
**Plan 4** (type B reuses the Fock-space / correspondence pattern on a
semi-infinite lattice).

## Deliverable

`DETAILED-PLAN-3-…md`: the R_A scoping decision (route a vs b, with reasons), the
Fock-space and transfer-matrix definitions in Lean-ish form, Prop 1.3's core
lemma stated precisely with a proof strategy, the ∗-product/LR statement, and the
verified Mathlib gaps. Estimate: several months on top of Plan 2; Prop 1.3 is the
single largest proof obligation in type A.
