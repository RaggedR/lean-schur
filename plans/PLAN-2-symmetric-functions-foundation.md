# PLAN 2 (ROUGH) — Symmetric-functions foundation + Bernstein operators

> **This is a rough plan, not the final one.** Produce
> `DETAILED-PLAN-2-symmetric-functions-foundation.md`. First read
> `~/.claude/AGENT.md`.
> Paper: [`../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf`](../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf)
> · arXiv:[2612.07760](https://arxiv.org/abs/2612.07760). Read §1.1–1.4, Lemma
> 1.1, Cor 1.4 (eq 1.17).
> **Primary reference:** Robin's masters thesis
> [`../theses/langer-masters-2008-symmetric-functions-macdonald.pdf`](../theses/langer-masters-2008-symmetric-functions-macdonald.pdf)
> develops exactly this layer (Λ, Schur basis, Hall inner product, Jacobi–Trudi,
> Pieri) in a formalization-friendly style. Use it as the blueprint.

## Scope

Build the ring of symmetric functions Λ over ℤ as a *usable* object, then the
Bernstein vertex operators and the bosonic Heisenberg relations on it. This is
the foundation the whole type-A story (Plan 3) stands on, and it is the
long-standing Mathlib wishlist item — doing it well is independently valuable.

## Targets

1. **Λ over ℤ** as a graded ℤ-algebra: the inverse limit of symmetric
   polynomials, or (cleaner) the polynomial ring ℤ[h₁,h₂,…] with the grading
   deg hₙ = n. Establish the e/h/p/m bases and transition maps. (p-basis needs ℚ;
   keep the h/e bases integral.)
2. **Schur functions** s_λ via Jacobi–Trudi s_λ = det(h_{λᵢ−i+j}); prove they
   form a ℤ-basis of Λ. Pieri rules. Dual Jacobi–Trudi (e-version).
3. **Hall inner product** ⟨·,·⟩ : Λ × Λ → ℤ, with ⟨s_λ, s_μ⟩ = δ_{λμ} and the
   h/m duality. This is what makes the adjoints hₙ^⊥ meaningful.
4. **Multiplication / adjoint operators** hₙ = (· mult by hₙ) and hₙ^⊥ = its Hall
   adjoint; current operators H(z) = Σ hₙ zⁿ, H^⊥(z) = Σ hₙ^⊥ zⁿ (eq 1.8).
5. **Lemma 1.1** — the Heisenberg relations:
   H^⊥(z)H(w) = (1−zw)⁻¹ H(w)H^⊥(z), and H, H^⊥ each self-commute (eqs 1.9–1.10).
   These are formal-power-series-in-(z,w) identities over End Λ.
6. **Bernstein vertex operators** V(z), V^⊥(z) and their relation (eq 1.17):
   V(z)V^⊥(w) + (z/w)V^⊥(w)V(z) = Σₙ (z/w)ⁿ, acting to build s_λ from the vacuum.
   (Cor 1.4 — here realised on Λ directly; Plan 3 re-derives them from the lattice.)
7. The self-dual **Hopf algebra** structure on Λ (footnote 1: antipode
   S(s_λ)=(−1)^{|λ|}s_{λ′}) — optional but it is the clean home for the ω
   automorphism (h↔e) used throughout.

## Mathlib: have vs. missing

- **Have:** `MvPolynomial.IsSymmetric`, `esymm`, `psum`, Newton's identities,
  graded-ring and graded-module API, `PowerSeries`/bivariate formal series,
  `LinearMap` adjoint-style constructions, `Nat.Partition`, `YoungDiagram`.
- **Missing (this plan builds it):** Λ as a standalone graded ring with the
  Schur basis and the **Hall inner product**. Mathlib has symmetric *polynomials*
  in finitely many variables but not the stable ring Λ with a bilinear Schur-
  orthonormal pairing. Jacobi–Trudi over Λ, Pieri, and the h^⊥ adjoints are all
  absent.
- **Design fork to resolve in the detailed plan:** define Λ as `ℤ[h₁,h₂,…]`
  (free comm ℤ-algebra on countably many generators, graded) — avoids the inverse
  limit and makes hₙ, the grading, and the Hopf structure trivial; recover the
  "symmetric polynomial" picture via specialisation maps only when needed. This
  is almost certainly the right route for formalization and matches the masters
  thesis's generating-function approach. Justify or overturn it.

## Key difficulties

- Getting the **Hall inner product** to compute: define it via ⟨h_λ, m_μ⟩ =
  δ_{λμ} (dual bases) and *derive* Schur-orthonormality, rather than positing it.
  The thesis has the clean path.
- Keeping everything **over ℤ**. Power sums tempt you into ℚ; stay in the h/e/s
  world for integrality, use p only as a ℚ-side computation device.
- Lemma 1.1 is a bilinear formal-series identity — mechanical once H, H^⊥ exist,
  but the ⊥-adjoint bookkeeping is where sign/index errors hide. Isolate it.

## Dependencies

Independent of Plan 1 (though both touch tableau combinatorics — share code).
**Plan 3 and Plan 4 both depend on this.** This is the critical-path foundation;
prioritise a clean, reusable `LeanSchur.SymmetricFunctions` namespace.

## Deliverable

`DETAILED-PLAN-2-…md`: the Λ construction decision (with reasons), the file/def
order from generators → bases → Hall pairing → vertex operators, every lemma
named, Lemma 1.1 and eq 1.17 stated precisely in Lean-ish pseudocode, and a
verified Mathlib-gap list. Flag anything that could be upstreamed to Mathlib as
its own PR — Λ-with-Schur-basis is wanted by several of our projects. Estimate:
this is months of work and the main bottleneck for everything downstream.
