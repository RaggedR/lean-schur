# Unproven things — a risk ledger for Plan 1 (finite six-vertex → skew Schur)

What this file is: the things that are **asserted but not actually proved** in the
source literature, **imported as classical without proof**, **genuinely thin or
novel**, **known to be wrongly proved**, or **assumed about conventions but not
yet checked**. Every one of these is a place where the Lean formalization cannot
lean on a reference and must either prove it from scratch, find it in Mathlib, or
flag a gap. Keep this current as we go.

Target theorem (BHKW Cor 1.5):
`Z_{λ/μ}(a|b) = s_{λ/μ}(a|b) = det( h_{λᵢ−μⱼ−i+j}(a|b) )`, with
`∏ᵢ (1+z·bᵢ)/(1−z·aᵢ) = Σₙ zⁿ hₙ(a|b)`.

Sources abbreviated: BHKW = main paper (2612.07760); ZJ = Zinn-Justin habilitation
(0901.0665); ZJ-LR = Zinn-Justin LR tilings (0809.2392); Korff-6v = Korff
asymmetric six-vertex (1906.02565); Korff-walk = Korff walkers (1204.4109);
BBF = Brubaker–Bump–Friedberg (0912.0911); BMN = Bump–McNamara–Nakasuji
(1108.3087); ABPW = Aggarwal–Borodin–Petrov–Wheeler (2109.06718);
Naprienko (2301.12110); Hardt (2109.14597); JR = Jing–Rozhkovskaya (1411.4725).
Per-paper digests: `papers/notes/`.

---

## A. Asserted but omitted in the source — must be proved from scratch in Lean

### A1. Yang–Baxter equation for the free-fermion six-vertex R-matrix
- **Statement.** The R-matrix with weights ω₁=ω₃=ω₆=1, ω₂=b, ω₄=a, ω₅=a+b
  (BHKW eq. 3.9; R-matrix eq. 3.11) satisfies `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`
  (BHKW eq. 3.8).
- **Where.** BHKW Lemma 3.2 — proof is *"a somewhat tedious and lengthy, but
  straightforward, computation whose details we omit."* Korff-6v Prop 4.2 — cited
  to Baxter, *"straightforward but lengthy."* ZJ — only cited, never done. ABPW
  Prop 2.2 / Naprienko Thm 3.2 — done by brute entrywise comparison of 8×8 (or
  4×4) matrices.
- **Status.** Nowhere proved cleanly; universally omitted or delegated. **No
  reusable proof exists.**
- **Lean implication.** This is the crux lemma, but it is *mechanical, not
  conceptual*: a finite case-check over the 8-dim space V⊗V⊗V (equivalently the
  64 boundary configs in {0,1}⁶, most killed by stone-conservation),
  dischargeable by `ext; ring` / `field_simp` once the R-matrix is encoded over a
  commutative ring of parameters. Budget time for the bookkeeping, not for
  insight.

### A2. RTT relation / Baxter railroad (commuting monodromy matrices)
- **Statement.** `R₁₂(ω,ω′) T₁₃(ω) T₂₃(ω′) = T₂₃(ω′) T₁₃(ω) R₁₂(ω,ω′)` (BHKW
  eq. 3.7), from which transfer matrices at different parameters commute.
- **Where.** BHKW Lemma 3.4 — *"proved by a standard argument … the railroad or
  train track argument."* Not written out. BBF Lemma 4 and BMN run the railroad
  explicitly but as a slide-a-vertex induction, not a monodromy identity.
- **Status.** Standard, never written in full in any source read.
- **Lean implication.** Needed only for Route B (and for Theorem 1.6 later), NOT
  for Cor 1.5 via Route A. If pursued: an induction (`Finset.induction` over
  columns) on top of A1. If we take Route A, this is deferrable.

### A3. Generating-function definition of hₙ(a|b)
- **Statement.** `∏ᵢ (1+z·bᵢ)/(1−z·aᵢ) = Σₙ zⁿ hₙ(a|b)` genuinely defines the
  `hₙ(a|b)`, and the single-pair case gives `(1+zb)/(1−za) = Σ zⁿ hₙ` with
  `h₀=1`, `hₙ = aⁿ + b·aⁿ⁻¹` (n≥1).
- **Where.** Used by BHKW (eq. 1.19), Hardt (Lemma 4.3: single-row series
  `(1+yt)/(1−xt)`), ZJ (§1.2.3). ZJ flags the one-alphabet versions
  `Σ hₖ zᵏ = ∏ 1/(1−zxᵢ)`, `Σ eₖ zᵏ = ∏ (1+zxᵢ)` as pure algebra/induction.
- **Status.** Elementary but must be set up (formal power series over the
  parameter ring).
- **Lean implication.** Mathlib has `PowerSeries`; this is a small, honest lemma.
  Low risk.

---

## B. Imported as "classical" without proof — need Mathlib or must port

### B0. Mathlib reconnaissance result — 2026-12-08 (RESOLVED)
Checked against `~/git/mathlib4-local` @ `afaac56714` (2026-10-23), Lean
`v4.32.0-rc1` — a full standalone checkout (two older pinned copies also exist
under `.lake/packages/mathlib`).

| Need | Status | Symbol / location |
|------|--------|-------------------|
| LGV / Lindström–Gessel–Viennot (B2) | **ABSENT** | nothing matches lindstrom/gessel/viennot/nonintersecting |
| Skew Jacobi–Trudi / Schur basis (B1) | **ABSENT** | `Young/` has only `YoungDiagram`, `SemistandardYoungTableau`; no `jacobiTrudi`, no Schur polynomial |
| Complete homogeneous (one alphabet) | present | `MvPolynomial.hsymm`, `hsymmPart` (`Symmetric/Defs.lean`) — one alphabet only; `hsuper(a|b)` still bespoke |
| `esymm`, `psum`, `msymm`, Newton, fundamental thm | present | `Symmetric/{Defs,NewtonIdentities,FundamentalTheorem}.lean` |
| Supersymmetric / factorial Schur | **ABSENT** | none → define `hsuper` ourselves |
| Cauchy–Binet, rectangular (B4, Route C) | **ABSENT** | only square `Matrix.det_mul` |
| Polynomial interpolation uniqueness (Route D) | **present** | `Polynomial.eq_of_natDegree_lt_card_of_eval_eq` (`Algebra/Polynomial/Roots.lean`, needs `IsDomain`); `LinearAlgebra/Lagrange.lean` |
| PowerSeries + inverse of a constant-term-1 series (`hsuper`) | present | `PowerSeries.invOfUnit`, `coeff_invOfUnit`, `isUnit_iff_constantCoeff` (`PowerSeries/Inverse.lean`) |
| LGV *build* scaffolding | present | `Matrix.det_apply` (det = Σ_σ sign σ·∏…) + `Finset.sum_involution` — the pieces for the sign-reversing-involution proof |
| `Matrix.det`, `Fintype`, `Nat.Partition`, `MvPolynomial`, `YoungDiagram`, `SemistandardYoungTableau` | present | — |

**Implications.**
- **Route A (LGV) stays primary**, but LGV must be *built* (B2) — not from
  scratch though: `Matrix.det_apply` + `Finset.sum_involution` are exactly the
  ingredients, and the result is a reusable Mathlib-grade lemma.
- **Define `s_{λ/μ}(a|b)` by the determinant** (confirmed): no Schur basis exists
  to match against, so B1 is sidestepped by definition, not proof.
- **`hsuper` is bespoke but cheap**: `invOfUnit` on the constant-term-1 series
  `1 − aᵢ·X`. `hsymm` is one-alphabet, so it does not substitute — but it is a
  useful cross-check at `b = 0`.
- **Route D is a live fallback**: its engine (interpolation uniqueness over an
  integral domain + PowerSeries) is fully present, so the straight-shape `b = 0`
  case could be landed via the Izergin/Lagrange scheme *while LGV is built*, and
  reused as an independent cross-check. Route C (Cauchy–Binet) is weakest — its
  core lemma is absent too.


### B1. Classical Jacobi–Trudi determinant
- **Statement.** `s_{λ/μ} = det( h_{λᵢ−μⱼ−i+j} )` (and the dual with eₖ).
- **Where.** Korff-6v Lemma 3.8 — *one line citing the classical identity.* JR
  eq. 4.6 — *stated as known, "presumably Macdonald I.(5.5)".* Everyone cites
  Macdonald; nobody reproves it.
- **Status.** Classical, standard, but **not obviously in Mathlib.** Must check
  `Mathlib/Combinatorics/Young/` and the symmetric-function files for
  `jacobiTrudi` / skew Schur / `SemistandardYoungTableau` sum. If absent it is a
  flagship-scale build in its own right.
- **Lean implication.** This is the single biggest "is it in Mathlib?" question.
  Route A sidesteps the *abstract* Jacobi–Trudi by proving the determinant
  directly for the lattice model (see B2 + A-items), so we may not need the
  abstract symmetric-function theorem at all — decide this early.

### B2. Lindström–Gessel–Viennot lemma
- **Statement.** The weighted sum over non-intersecting path families equals the
  determinant of single-path weighted sums.
- **Where.** Naprienko Lemma A.1 (stated, standard). Hardt Prop 5.4 gives the
  six-vertex-specialised form `Z(𝔖_{λ/μ}) = det Z(𝔖_{(λᵢ)/(μⱼ)})` "for free."
- **Status.** Standard combinatorics; **Mathlib status unknown — must check.**
- **Lean implication.** This is the engine of Route A. If Mathlib has (or is
  near) an LGV / Gessel–Viennot formalization, Route A is cheap. If not, LGV is
  itself a substantial but well-understood target (determinant = signed sum over
  permutations + a sign-reversing involution on crossings).

### B4. Cauchy–Binet and polynomial-uniqueness (for the alternative determinant routes)
- **Statement.** (i) Cauchy–Binet: `det(AB) = Σ_S det(A_{·,S}) det(B_{S,·})`. (ii)
  A polynomial of degree `< N` vanishing at `N` points is zero
  (Lagrange-interpolation uniqueness).
- **Where.** The Betea–Wheeler(–Zinn-Justin) trilogy proves its determinant
  identities two ways that avoid both YBE and LGV: Part I Thm 1 by a *three-line
  Cauchy–Binet* expansion of the Cauchy kernel; Parts II/III by the
  *Izergin–Korepin scheme* — show both sides share four defining properties
  (symmetry, degree bound, one freezing recursion, a base case) and conclude by
  Lagrange-interpolation uniqueness.
- **Status.** Both are standard; **Mathlib status to check.** Cauchy–Binet may be
  present; polynomial-uniqueness is `Polynomial.eq_of_degree_lt_card_of_eval_eq`
  or similar (likely present).
- **Lean implication.** These give a *third* determinant route (Cauchy–Binet) and
  a *fourth* (Izergin–Korepin / Lagrange interpolation), distinct from LGV (B2)
  and abstract Jacobi–Trudi (B1). Worth knowing as fallbacks if LGV is painful in
  Mathlib — but note the caveat in D3.

### B3. BHKW Proposition 1.3 (A(a,b) = H(a)E(b); the σ_A intertwiner)
- **Statement.** The transfer matrix equals multiplication by the half-vertex
  operators under the characteristic map, and the boson–fermion map σ_A sends
  A(a,b) to `∏(1+bxᵢ)/(1−axᵢ)`.
- **Where.** BHKW Prop 1.3 — proved in the *infinite-lattice* §4 (Fock space,
  boson–fermion correspondence over ℤ).
- **Status.** Proved in BHKW, but via the heavy infinite-lattice apparatus.
- **Lean implication.** Needed only if we follow BHKW's *literal* operator
  derivation of Cor 1.5. Route A avoids it entirely (finite only). Recommend
  avoiding; this is a Plan 3 object, not a Plan 1 one.

---

## C. Genuinely thin or novel in the literature

### C1. Commuting transfer matrices with different per-row (aᵢ,bᵢ)
- **Statement.** `A(aᵢ,bᵢ)` and `A(aⱼ,bⱼ)` commute even when the pairs differ
  row-to-row (needed for hₙ(a|b) with distinct aᵢ,bᵢ).
- **Where.** Korff-6v Prop 4.15 — explicitly flagged *"possibly known to experts,
  but which I was unable to find in the literature"*; proof *"straightforward but
  lengthy, checking individual matrix elements"* (omitted). Reduced to
  commutativity of the vicious/osculating-walker five-vertex transfer matrices,
  whose proof is in the companion Korff-walk (1204.4109), not self-contained.
- **Status.** The thinnest point in the chain: asserted-novel, omitted here,
  proof lives in a different paper.
- **Lean implication.** Only on Route B. If pursued, read Korff-walk for the
  actual argument before committing. Another reason to prefer Route A for Cor 1.5.

---

## D. Known to be wrongly proved in the literature — do NOT port

### D1. Brubaker–Bump–Friedberg, Theorem 9 (domain-wall → Schur, power of a₁)
- **Issue.** Hardt (§6.3) documents that BBF's proof of their Thm 9 is **circular**
  — it drops the c₂-type vertices incorrectly when normalizing weights, giving
  the wrong power of a₁⁽ⁱ⁾. Hardt supplies the corrected statement/proof
  (Cor 6.8, via the Berele–Regev identity).
- **Status.** The *result* is essentially right once corrected; the *published
  proof* is not usable.
- **Lean implication.** If the domain-wall normalization factor is ever needed,
  use **Hardt's corrected version (Cor 6.8 / Thm 6.6)**, not BBF Thm 9. Do not
  transcribe BBF's weight-dropping step.

### D2. (Watch) BBF route proves only straight shape, via Weyl bialternant
- **Issue.** BBF and BMN prove `Z = (prefactor)·s_λ` for **μ = 0 only**, and get
  `s_λ` as a Weyl-character bialternant (ratio of alternants), **not** as a
  Jacobi–Trudi h-determinant. The skew case (μ ≠ 0) and the h-determinant form
  are not in those papers.
- **Status.** Not an error, but a scope gap: these are not sources for the skew
  Jacobi–Trudi statement we actually want.
- **Lean implication.** Use BBF/BMN as method templates only. For the skew
  h-determinant, use Hardt / Naprienko.

### D3. (Watch) The Cauchy/Littlewood trilogy is straight-shape only
- **Issue.** Betea–Wheeler(–Zinn-Justin) I/II/III only ever treat straight λ with
  μ = ∅ (domain-wall partition function); **no skew shape appears anywhere** in
  the trilogy. The skew λ/μ boundary (the product ∏(1+zbᵢ)/(1−zaᵢ) over a band)
  is BHKW's specific innovation.
- **Status.** Scope gap, not an error. The trilogy's determinant *techniques*
  (B4) transfer; its *statements* do not cover our target.
- **Lean implication.** Reuse the Cauchy–Binet / Izergin–Korepin machinery (B4) as
  a proof technique only. The skew h-determinant target still comes from
  Hardt / Naprienko (Route A).

---

## E. Conventions assumed but not yet verified against BHKW's own figure

These are not unproven theorems; they are unverified assumptions that would
silently break a formalization. Resolve each by reading BHKW's own vertex figure
before encoding anything.

- **E1. Weight labelling ω₅ ↔ ω₆.** Korff sets ω₅=1; BHKW set ω₆=1. Korff-6v
  judges the models coincide *up to this swap* but calls it "a notational trap."
  Pin the exact vertex-type correspondence against BHKW Fig (eq. 1.13 / 3.1).
- **E2. c₁ ↔ c₂.** ABPW had to swap these mid-paper to match BBF. Six-vertex
  weight numbering is not standardized across the literature.
- **E3. x = a, y = b (not swapped).** Hardt's `[x|y]` is BHKW's `(a|b)` with
  x=a, y=b and A=B=1; Hardt says "the algebra lines up" but did not check it
  against BHKW's figure. Confirm which spin config is ω₂ vs ω₄.
- **E4. ρ vs δ shift.** BMN uses ρ=(n,…,2,1) for the top-boundary labelling but
  δ=(n−1,…,1,0) inside the alternant — an off-by-one that is a likely indexing
  bug source.
- **E5. Column ordering / which spin is a "particle".** BBF and BMN number
  columns in descending order; Hardt uses "− = particle". Fix one convention and
  write a unit test against a small worked example (e.g. BMN's n=3, λ=(5,4,1)).

---

## Bottom line for Plan 1

- The **only genuinely un-sourced, must-build-from-scratch** item for Cor 1.5 is
  **A1 (Yang–Baxter)** — and it is *mechanical*, and *not even on the critical
  path* if we take Route A.
- The two **"is it in Mathlib?"** questions that most shape the effort are
  **B1 (abstract Jacobi–Trudi)** and **B2 (LGV)**. Answer these first.
- Prefer **Route A (free-fermion ⇒ LGV ⇒ determinant)** for Cor 1.5; it avoids
  A2, B3, and C1 entirely. Keep A1/A2 as a separable module that unlocks
  Theorem 1.6 later.
- Avoid **D1** (BBF Thm 9's proof); use Hardt's corrected version if the
  domain-wall factor is ever needed.

## Progress (keep current)

- **2026-12-08 — I3, b=0 slice landed.** `Z_eq_nonintersecting_sum` is machine-
  checked at `b = 0` (`LeanSchur/SixVertex/Paths.lean`, sorry-free; axioms
  `propext, Classical.choice, Quot.sound`). At `b = 0` the crossing vertex ω₂ has
  weight `b = 0`, so the paths-bijection step of Lemma 2.2 needs **no** free-fermion
  resolution — it is a sum restriction dropping zero terms. **Residual Lemma-2.2
  risk is now isolated to the `b ≠ 0` crossing resolution** (Naprienko Prop A.2),
  needed only for M2 (I7), plus the explicit config↔`PathFamily` bijection (I3b).
  See `plans/CONTRACT-I3.md`.

- **2026-12-08 — I4, b=0 slice landed (machine-doc Lemma 2.3).**
  `singlePathSum_eq_hsuperZ` is machine-checked (`LeanSchur/SixVertex/SinglePath.lean`,
  sorry-free; axioms `propext, Classical.choice, Quot.sound`). The single-path
  weighted sum `s → t` equals the Jacobi–Trudi entry `hsuperZ a 0 (t − s)` — i.e.
  the ordinary complete homogeneous `hₖ(a)` when `s ≤ t`, and `0` when `t < s`
  (no monotone path). Proof is a weight-preserving `Finset.sum_bij'` between
  `{paths s → t}` and `finsuppAntidiag univ (t−s)`, with the RHS identified via
  `PowerSeries.coeff_prod`. **A3 (generating-function `hₙ`) is fully discharged for
  `b = 0`**: `hₖ(a)` now has both its series definition (I2) and its combinatorial
  (sum-over-compositions) characterisation, proved equal. No new un-sourced risk;
  the `b`-correction `(1 + z bᵢ)` is still I7/M2. See `plans/CONTRACT-I4.md`.
  Next join point is I6 (needs I5/LGV, still open).
