# Aggarwal–Borodin–Petrov–Wheeler, "Free Fermion Six Vertex Model: Symmetric Functions and Random Domino Tilings" (arXiv:2109.06718)

Target: extract content usable for a Lean/Mathlib formalization of BHKW's finite six-vertex
→ skew Schur theorem (Corollary 1.5 of arXiv:2612.07760). This paper studies *exactly* the
free-fermion six-vertex model BHKW use, in fully inhomogeneous form, and builds two families of
symmetric rational functions F_λ, G_λ generalizing (factorial/supersymmetric/ordinary) Schur
polynomials. **Overall relevance: HIGH.** The vertex weights, YBE, row-operator commutation
relations, and the Jacobi–Trudi/determinant formula for G_λ are essentially BHKW's setup one
level more general (λ/μ skew case is in this paper too, Remark 1.1 / Def 3.2–3.3), so this is
close to a ready-made blueprint.

---

## (1) Free-fermion six-vertex weights, parametrization, free-fermion condition — HIGH

**Weights** (§2.1, eq 2.1, Fig. 4). Six-vertex (square ice) weights w₆V(i₁,j₁;i₂,j₂),
i₁,j₁,i₂,j₂ ∈ {0,1}, path-preserving (i₁+j₁ = i₂+j₂), with the usual six nonzero values

  w₆V(0,0;0,0) = a₁,  w₆V(1,1;1,1) = a₂,  w₆V(1,0;1,0) = b₁,
  w₆V(0,1;0,1) = b₂,  w₆V(1,0;0,1) = c₁,  w₆V(0,1;1,0) = c₂.

**Free-fermion condition** (eq 2.2):

  a₁a₂ + b₁b₂ = c₁c₂.

Equivalently Δ = (a₁a₂+b₁b₂−c₁c₂)/(2√(a₁a₂b₁b₂)) = 0. This leaves 5 of 6 parameters free;
after normalizing one weight to 1 (so repeated vertices contribute weight 1 in an infinite
product), 4 independent parameters remain: x, y, r, s. Two normalization conventions, giving
weight families **W** (a₁ = 1, eq 2.3) and **Ŵ** (b₂ = 1, eq 2.4):

  W(0,0;0,0)=1,                     W(1,1;1,1) = (r⁻²x−y)/(s⁻²y−x),
  W(1,0;1,0) = (s⁻²y−r⁻²x)/(s⁻²y−x), W(0,1;0,1) = (y−x)/(s⁻²y−x),
  W(1,0;0,1) = x(r⁻²−1)/(s⁻²y−x),   W(0,1;1,0) = y(s⁻²−1)/(s⁻²y−x);

  Ŵ(i,j;i',j') = W(i,j;i',j') / W(0,1;0,1)   (eq 2.5, so Ŵ(0,1;0,1)=1).

Each vertex carries a *row* parameter pair (x,r) and a *column* parameter pair (y,s): x, r are
constant along a row, y, s constant along a column — this is the "doubly inhomogeneous" six-vertex
model (cf. §1.2, Fig. 1). **Relation to BHKW's weights**: BHKW (per your message) use
ω1=ω3=ω6=1, ω2=bᵢ, ω4=aᵢ, ω5=aᵢ+bᵢ with free-fermion condition ω1ω2+ω3ω4−ω5ω6=0, i.e. in their
notation bᵢ + aᵢ − (aᵢ+bᵢ) = 0 trivially — so BHKW's condition is a *degenerate* (automatically
satisfied, rapidity-additive) special case of the present paper's 4-parameter free-fermion family.
**Convention mismatch to flag**: this paper's a₁a₂+b₁b₂=c₁c₂ uses the Baxter/Reshetikhin
labeling (a₁,a₂ = vertical-pass weights, b₁,b₂ = horizontal-pass, c₁,c₂ = turns); check which of
BHKW's ω's map to a's vs b's vs c's before reusing formulas verbatim — in §4.2 (Prop 4.10 proof)
the authors note they had to **swap c₁ ↔ c₂** themselves to match a different paper's ([BBF11])
convention, so sign/swap bookkeeping is a known hazard here.

## (2) R-matrix, Yang–Baxter equation at the free-fermion point — HIGH (the crux lemma)

**R-matrix / cross weights** (§2.2, eq 2.6, Fig. 5), depending only on (x₁,r₁),(x₂,r₂) — *not*
on y, s:

  R(0,0;0,0)=1,                              R(1,1;1,1) = (x₂−x₁r₁⁻²)/(x₁−x₂r₂⁻²),
  R(1,0;1,0) = (x₁r₁⁻²−x₂r₂⁻²)/(x₁−x₂r₂⁻²),  R(0,1;0,1) = (x₁−x₂)/(x₁−x₂r₂⁻²),
  R(1,0;0,1) = x₁(1−r₁⁻²)/(x₁−x₂r₂⁻²),       R(0,1;1,0) = x₂(1−r₂⁻²)/(x₁−x₂r₂⁻²).

**YBE** (Proposition 2.2, eq 2.7): for fixed boundary i₁,i₂,i₃,j₁,j₂,j₃ ∈ {0,1},

  Σ_{k₁,k₂,k₃} R(i₂,i₁;k₂,k₁) W(i₃,k₁;k₃,j₁|x₁;y;r₁;s) W(k₃,k₂;j₃,j₂|x₂;y;r₂;s)
    = Σ_{k₁',k₂',k₃'} R(k₂',k₁';j₂,j₁) W(i₃,i₂;k₃',k₂'|x₂;y;r₂;s) W(k₃',i₁;j₃,k₁'|x₁;y;r₁;s).

Crucially the same identity holds with one or both W's replaced by Ŵ (three further identities,
free via the normalization relation eq 2.5) — a cheap multiplicativity trick worth mirroring in
Lean (prove once for W, derive Ŵ versions by a ratio lemma rather than re-deriving YBE).

**Proof method (eq 2.7)**: "checked in a straightforward way" — i.e. a finite case-check over
i₁,i₂,i₃,j₁,j₂,j₃ ∈ {0,1}⁶ (64 configurations, most trivially 0=0 by path-conservation
constraints which kill most terms; genuinely nonzero identities are a modest handful). This is
exactly the shape of lemma that should be **fully automatable in Lean** via `decide`/`ring`/
`field_simp` after instantiating the rational-function identities, *provided* the path-counting
constraint (i+j=i'+j' at each vertex) is used first to cut the 2⁶ = 64 cases down to the ones with
nonzero LHS/RHS (the paper doesn't spell out which only to say "straightforward"; Fig. 6 gives the
pictorial form — a hexagon/braid move on a 3-line crossing).

**Does free-fermion make this especially clean?** Yes — explicitly and structurally:
*Remark 2.3*: "The Yang–Baxter equation of Proposition 2.2 is a consequence of the more general
U_q(𝔰𝔩(m|n)) statement... This may be considered a conceptual reason behind Prop 2.2 since our
weights are obtained from the ones in [ABW21] by **fusion**." And *Remark 2.1*: the free-fermion
six-vertex weights (2.3)–(2.4) "possess U_q(𝔰𝔩(1|1)) quantum affine superalgebra symmetry" — rank
1, i.e. the smallest possible nontrivial quantum affine superalgebra, which is exactly why the
model is "free" (no genuine interaction / Pfaffian-only combinatorics) and why YBE reduces to an
essentially linear-algebraic identity rather than needing the full machinery of higher-rank
representation theory. This is the free-fermion/fermionic-Fock-space reason the model is
"solvable by linear algebra" (determinants/Pfaffians) rather than by Bethe-ansatz eigenvalue
analysis.

## (3) Monodromy/transfer matrices A,B,C,D and commutation relations — HIGH

**Row operators** (§2.3, eq 2.8–2.9): fix sequences **s**=(s₁,s₂,…), **y**=(y₁,y₂,…); for x,r ∈ ℂ
define A=A(x,r), B=B(x,r), C=C(x,r), D=D(x,r) acting on V^(k) ≅ ℂ² (basis e₀^(k), e₁^(k)) via

  A e_i^(k) = W(i,1;i,1|x;y_k;r;s_k) e_i^(k);  B e_i^(k) = W(i,0;i−1,1|x;y_k;r;s_k) e_{i−1}^(k);
  C e_i^(k) = W(i,1;i+1,0|x;y_k;r;s_k) e_{i+1}^(k);  D e_i^(k) = W(i,0;i,0|x;y_k;r;s_k) e_i^(k),

extended to tensor products V^(k₁)⊗⋯⊗V^(k_n) by the usual "transfer matrix" coproduct formulas
(eq 2.9, Fig. 7) — e.g. A(v₁⊗v₂) = Cv₁⊗Bv₂ + Av₁⊗Av₂, etc. — built inductively. These A,B,C,D
are literally the finite inhomogeneous **monodromy-matrix entries** of algebraic Bethe ansatz for
this R-matrix; charge gradation: A: V_n→V_n, B: V_n→V_{n-1}, C: V_n→V_{n+1}, D: V_n→V_n (particle-
number-changing structure, consistent with B/C being path-creation/annihilation operators).

**Commutation relations** (Proposition 2.4, eq 2.10–2.20) — these are the quadratic RTT = TTR
relations, derived purely from YBE by a "zipper argument" (sequential application of YBE to slide
the cross-vertex through a horizontal chain, Fig. 8) + induction on tensor-factor count n. Key
ones for Jacobi–Trudi purposes:

  A(x₂,r₂)A(x₁,r₁) = A(x₁,r₁)A(x₂,r₂)                                          (2.10, commute)
  D(x₂,r₂)D(x₁,r₁) = D(x₁,r₁)D(x₂,r₂)                                          (2.13, commute)
  B(x₂,r₂)D(x₁,r₁) = (r₁⁻²x₁−x₂)/(x₁−x₂)·D(x₁,r₁)B(x₂,r₂)
                     + (1−r₂⁻²)x₂/(x₁−x₂)·D(x₂,r₂)B(x₁,r₁)                       (2.14, THE key relation)

Eq (2.14) is singled out in the Introduction (eq 1.14, restated for the dual Â,B̂,Ĉ,D̂ operators
built from Ŵ, eq 2.22–2.28) as the relation from which the **Cauchy identity** and hence the
**determinantal (Jacobi–Trudi) formula** are derived (see item 5 below) — it is literally
"D's commute past B's up to a 2×2 linear recombination with rational coefficients in x₁,x₂,r₁,r₂."
This is the finite-model analogue of the standard "AB/BA" commutation used in algebraic Bethe
ansatz to prove transfer-matrix commutativity ⇒ Jacobi–Trudi, matching what you said about BHKW's
commuting transfer matrices ⇒ Jacobi–Trudi chain.

**Free-fermionic (Wick/determinant) simplification**: the coefficient structure of (2.14) and
siblings (2.15)–(2.20) is exactly 2-term (not an infinite Bethe-ansatz sum) — a direct consequence
of rank-1 freeness. This is what ultimately gives Wick's theorem / the Andréief identity for
vacuum expectations (item 4, eq 1.22) instead of a nested-Bethe-ansatz computation.

## (4) Determinant/Pfaffian route to the symmetric functions — HIGH

Chain of results, all in Part I (no fermionic-Fock-space machinery needed for this part — that
only enters later for the *determinantal point process* computations in Part II, which are
secondary to your task):

1. **Definition as partition function** (Def 3.2–3.3, §3.2): G_{λ/μ} and F_{λ/μ} are partition
   functions of the vertex model on the half-strip ℤ_{≥1}×{1,…,k} with specified boundary paths
   encoding λ, μ via the "Maya diagram" map λ ↦ S(λ) = (λ₁+N, λ₂+N−1, …, λ_N+1) ⊂ ℤ_{≥1}
   (eq 3.1) — see item 6.

2. **Row-operator expression** (Prop 3.4): G_{λ/μ}(x₁,…,x_k;…) = coefficient of e_{S(λ)} in
   D(x_k,r_k)⋯D(x₁,r₁) e_{S(μ)}; F_{λ/μ} = coefficient of e_{S(μ)} in e_{S(λ)} paired against
   B̂(x_k,r_k)⋯B̂(x₁,r₁). I.e. **G_λ is literally a matrix element of a product of commuting
   transfer-matrix operators D**, directly paralleling "Z_{λ/μ} = ⟨λ| D(x_n)⋯D(x_1) |μ⟩" in
   BHKW/standard ABA language.

3. **Symmetry + Cauchy identity** (Prop 3.5, 3.7, Thm 3.8 = your Thm 1.3): proved by a YBE
   "sliding a cross-vertex to infinity" argument (insert R(0,0;0,0)=1 at the far left, Fig. 10,
   push it through using YBE termwise, boundary terms vanish under a convergence hypothesis
   (3.5) as L→∞). This is the finite/semi-infinite argument that could become the **direct Lean
   target** for a Cauchy-identity-flavored proof of BHKW's Cor 1.5, *if* you want the proof via
   YBE-sliding rather than via LGV/Lindström–Gessel–Viennot paths.

4. **Determinantal formula — the cleanest route to Jacobi–Trudi** (Thm 3.9 = your target shape):
   with φ_k(x) := φ_k(x|y;s) := (1/(y_{k+1}−x)) ∏_{j=1}^k (x−s_j⁻²y_j)/(x−y_j)  (eq 3.11,
   φ₀(x|y;s)=1/(y₁−x)),

     F_λ(x₁,…,x_N;y;r;s) = [∏ᵢ xᵢ(rᵢ⁻²−1) · ∏_{i<j} (rᵢ⁻²xᵢ−xⱼ)/(xᵢ−xⱼ)] · det[φ_{λⱼ+N−j}(xᵢ|y;s)]ᴺᵢ,ⱼ₌₁.
                                                                                      (eq 3.12)

   This is proved in Appendix A.1 by *induction on N via the row-operator commutation relations*
   — i.e., exactly the "commuting transfer matrices ⇒ Jacobi–Trudi determinant" chain, done
   completely explicitly with finite matrices (no infinite Fock space). **This Appendix A.1 proof
   is probably the single most directly reusable piece of mathematics in the paper for your Lean
   target** — go read Appendix A.1 pages (94ff) next if you want the literal induction steps.

5. **Jacobi–Trudi for G_λ via biorthogonality** (Prop 1.7/5.10, using dual functions ψ_k and a
   residue/biorthogonality identity (1.6)): produces
     G_λ(w;y;θ;s) = ∏_{i<j} (sᵢ⁻²yᵢ−yⱼ)/(yⱼ−yᵢ) · det[h_{λᵢ+N−i,j}(w;y;θ;s)]ᴺᵢ,ⱼ₌₁,
   with h_{k,m} a contour-integral "complete homogeneous" function — this is the F_λ/G_λ bilinear
   analogue of BHKW's single h_n generating function ∏(1+zbᵢ)/(1−zaᵢ) = Σ zⁿhₙ(a|b). **This is
   the determinant route for G_λ (the one with the extra factor), distinct from Sergeev–Pragacz
   (item 5 below); it is biorthogonality-based, not LGV-based.** No Pfaffian appears anywhere in
   Part I — the "free fermion ⇒ Pfaffian" slogan is realized later via fermionic Fock
   space/Wick's theorem (§7–8, eq 1.22 Wick determinantal formula, Andréief identity) for the
   *probabilistic correlation kernel*, not for F_λ, G_λ themselves. So: **no LGV non-intersecting
   paths argument appears explicitly** in this paper's derivation of the determinant formula —
   it's pure transfer-matrix/YBE induction, which is arguably easier to formalize than LGV.

6. **Direct specialization check to BHKW's exact statement**: Prop 4.4 + Cor 4.5 (pp 36–37) give
   an *independent, simpler* proof of the Thm 3.9 determinant formula in the factorial-Schur
   specialization, by directly matching both sides' known tableau/determinant formulas — this
   might be the cheapest finite sanity-check lemma to formalize first (small, self-contained,
   avoids the general induction).

## (5) Cleanest finite/combinatorial lemma to target directly — HIGH

**Theorem 3.9** (determinantal formula for F_λ) is the paper's closest analogue of BHKW Cor 1.5:
it is a genuine finite Jacobi–Trudi-type determinant identity for a partition function of a finite
(fully inhomogeneous) free-fermion six-vertex model, proved by finite induction from YBE-derived
commutation relations, with **no limits, no infinite Fock space, no probability** involved. Quote
again for convenience:

  F_λ(x;y;r;s) = (∏ᵢ xᵢ(rᵢ⁻²−1) · ∏_{i<j}(rᵢ⁻²xᵢ−xⱼ)/(xᵢ−xⱼ)) · det[φ_{λⱼ+N−j}(xᵢ|y;s)]ᴺᵢ,ⱼ₌₁.

Setting all sⱼ=s, yⱼ=y constant recovers ordinary Schur polynomials exactly as in your target
(Prop 4.10, eq 4.15–4.16): F_λ(x;1;r;s)/F_{0ᴺ}(x;1;r;s) = s_λ((1−s²x₁)/(s²(1−x₁)), …). The
**BHKW-exact statement you want** (constant-rapidity-sum weights ω₁=ω₃=ω₆=1 etc.) is presumably a
*further* degeneration of this 4-parameter family (fixing the relation between r,s and the a,b
rapidities) — worth deriving explicitly as a corollary rather than re-proving YBE from scratch.

Also flag **Theorem 3.10 / Prop 4.13** (Sergeev–Pragacz-type formula for G_λ, a double coset sum
over 𝔖_d×𝔖_d) as an *alternative* combinatorial target if BHKW's det formula for G/h_n side is
closer to this shape than to the biorthogonality-based Prop 1.7 — but it's visibly heavier (sum
over permutation pairs with sign) and probably not the first thing to formalize.

## (6) Lattice/boundary conventions; partition ↔ path/Maya encoding — MEDIUM (needed for setup)

- Signature λ=(λ₁≥…≥λ_N≥0) ↔ **Maya diagram** S(λ) = (λ₁+N, λ₂+N−1, …, λ_N+1) ⊂ ℤ_{≥1}
  (eq 3.1) — strictly decreasing-shifted encoding, standard "particle positions" convention.
- G_{λ/μ}: paths enter from the bottom at S(μ), exit vertically at top at S(λ), left/right
  boundaries empty (Def 3.2, Fig. 9 left). F_{λ/μ}: paths enter bottom at S(λ), exit top at
  S(μ), **and exit far right at every horizontal layer** (fully-packed right boundary) — note F
  and G have *swapped* roles of λ, μ relative to top/bottom (Def 3.3, Fig. 9 right) — a
  convention to double check against BHKW's boundary conditions before reusing (λ/μ for G enters
  bottom-to-top the "same way round" as a semistandard tableau; F is the complementary/fully
  packed convention — Lemma 4.2 explicitly connects the five-vertex specialization of F to
  semistandard Young tableaux with the *dual* convention w₆V(1,1;1,1) forbidden).
- Vertex weights W depend on (x,r) by **row** and (y,s) by **column**; R-matrix cross weights
  depend only on row parameters (x,r) of the two crossing lines, never on (y,s) — this
  asymmetry (row-only R-matrix) is what makes the symmetric functions symmetric specifically in
  the **row** variables (x,r) (Prop 3.5) and not simultaneously in (y,s).

## (7) Convention mismatches vs BHKW to watch for — MEDIUM

- **c₁↔c₂ swap**: the authors themselves had to swap c₁,c₂ in their own weights to match [BBF11]'s
  convention (§4.2 proof of Prop 4.10, eq 4.18 vs 2.1) — a very concrete illustration that
  "free-fermion six-vertex weight labeling" is not standardized across the literature; expect to
  need an explicit dictionary (which of a₁,a₂,b₁,b₂,c₁,c₂ ↔ BHKW's ω₁..ω₆) before any formula
  transfers verbatim.
- **Normalization choice**: two normalized weight families W (a₁=1) vs Ŵ (b₂=1) are both used,
  for F_λ vs G_λ respectively (Def 3.2 uses W, Def 3.3 uses Ŵ) — check which one matches BHKW's
  single normalization (they presumably use only one, fixed by ω's already being 1,1,1 at
  positions 1,3,6).
- **F vs G role swap**: as noted in (6), F_λ and G_λ have reversed roles of boundary (top vs
  bottom) and of which normalized weight family (W vs Ŵ) is used — if BHKW's Z_{λ/μ} matches one
  of F,G but not the other, get the direction right early, since the determinant formulas (3.12
  for F vs the biorthogonality-based one for G) are genuinely different in character.
- **r,s vs BHKW's single rapidity**: this paper's weights are parametrized by *four* independent
  parameters (x,y,r,s) per vertex-row/column, of which BHKW's rapidity-difference six-vertex
  model (ω's built from aᵢ,bᵢ with ω5=aᵢ+bᵢ) is a particular 2-parameter-per-line slice. The
  general r,s here are "spin parameters" additional to the rapidities x,y — expect that BHKW's
  model corresponds to setting r,s to specific constants (possibly 1, or related to aᵢ/bᵢ) rather
  than them being the free aᵢ,bᵢ themselves. This mapping is not written out anywhere in the
  pages read; it would need to be worked out by hand (comparing eq 1.2's W to BHKW's ω's via the
  free-fermion relation) before transcribing any formula.

---

## What was NOT read in depth (secondary per your instructions)

Sections 6–11 (FG measures/processes, fermionic operators in Fock space, correlation kernel,
domino tilings, bulk asymptotics, inhomogeneous discrete sine kernel) and Appendices A (full
proofs of Thm 3.9/3.10) and B (Eynard–Mehta kernel proof) were **not read** beyond their
statements quoted in the Introduction (§1.3–1.6, pp. 9–19). If you want the literal Lean-ready
induction steps for Theorem 3.9, **Appendix A.1 (starts ~p.94)** is the next thing to pull;
I did not have page budget to fetch it in this pass — flag this as a follow-up read if the F_λ
determinant formula becomes your actual Lean target rather than just a cross-check.
