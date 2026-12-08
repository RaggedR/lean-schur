# Betea–Wheeler(–Zinn-Justin) Refined Cauchy/Littlewood trilogy — notes for BHKW Lean formalization

Scope: these three papers are about *Hall–Littlewood* (t-deformed) Cauchy/Littlewood identities and six-vertex
partition functions, **not** the exact skew-Schur BHKW statement. But the vertex-model machinery
(weights, YBE, Izergin–Korepin technique, and — in part III — a cleaner algebraic/Bethe-ansatz-style
alternative to Izergin–Korepin) is directly reusable. Notation: Pᵢⱼ = (6-vertex domain-wall-type)
weights with asymmetric-six-vertex convention ωᵢ as in BHKW; below, "t" is the HL deformation
parameter (at t=0, all HL objects P_λ, K_λ degenerate to Schur sλ / symplectic spλ, and the lattice
weights reduce to BHKW's weights up to relabelling — see §6 "convention mismatches").

---

## Part I — Betea–Wheeler, *Refined Cauchy and Littlewood identities, plane partitions and
symmetry classes of alternating sign matrices* (1402.0229)

### (1) Six-vertex weights / R-matrix, parametrization

Six vertex types a±, b±, c± (Fig. 6), rapidities x (horizontal), y (vertical), weight depends only
on ratio x/y:
```
a₊(x,y) = (1 − t·x/y)/(1 − x/y)     a₋(x,y) = (1 − t·x/y)/(1 − x/y)
b₊(x,y) = 1                          b₋(x,y) = t
c₊(x,y) = (1−t)/(1 − x/y)            c₋(x,y) = (1−t)·x/y /(1 − x/y)
```
(eq. 27). At t = 0 these become the free-fermion weights relevant to BHKW: a± = 1, b₊=1, b₋=0,
c₊ = 1/(1−x/y), c₋ = x/y/(1−x/y) — i.e. this is literally the asymmetric-six-vertex free-fermion
point, matched to BHKW's ω's up to normalization (see mismatch note below). A **second, more
symmetric parametrization** is used later for U-turn lattices (eq. 59 of Part I, and eq. 46 of
Part III): a±(x,y) = (1−tx/y)/(1−x/y), b± = √t, c±(x,y) = (1−t)√(x/y)/(1−x/y) — note b's become
equal and rapidity-independent, convenient for reflection symmetry proofs.

### (2) YBE statement and proof method; transfer matrices

YBE stated graphically (Fig. 7): sum over 3 internal edges of a crossing of three rapidity lines
x,y,z equates two orderings — 2⁶ scalar identities among the Boltzmann weights (27). **No
proof of YBE is given in Part I** (asserted/cited to Baxter's book) — used only to conclude that
partition functions are symmetric in the rapidities (swap-adjacent-lines argument). This is the
*only* use of YBE in Part I: establishing symmetry of Z_ASM, Z_UASM, Z_OSASM in their rapidities.
No monodromy-matrix / commuting-transfer-matrix construction is built explicitly in Part I — it
is implicit in "the usual Izergin–Korepin technique" (cited, not spelled out).

### (3) Domain-wall / partition-function determinant (Izergin–Korepin) formulas

**Z_ASM (DWPF), eq. (28):**
```
Z_ASM(x₁..xₙ; y₁..yₙ; t) = ∏ᵢⱼ(1−txᵢyⱼ) / ∏_{i<j}(xᵢ−xⱼ)(yᵢ−yⱼ)
                            · det[ (1−t) / ((1−xᵢyⱼ)(1−txᵢyⱼ)) ]_{1≤i,j≤n}
```
Proof method ("Izergin–Korepin technique", used extensively and proved in detail in Part II/III,
only sketched in Part I): write down four/five defining properties of the partition function
(symmetry in each variable set, polynomiality of degree n−1 in the last variable after clearing
denominators, a recursion obtained by "freezing" a boundary rapidity to a special value — e.g.
xₙ = ȳₙ/t forces a c₋-free frozen region — and a base case at n=1 or n=0); show the proposed
determinant/Pfaffian satisfies the same properties; conclude equality by Lagrange interpolation
(the properties pin down the polynomial at enough points). **This is the single cleanest, most
reusable proof pattern for Lean**: no YBE computation needed beyond symmetry, just a recursion +
base case + polynomial-degree bound ⇒ Lagrange-interpolation uniqueness argument. See Lemma 2 /
Theorem 4 of Part II and Lemma 5 of Part III for fully spelled-out instances of this scheme.

**Z_UASM (U-turn ASM DWPF with reflecting boundary), eq. (45):**
```
Z_UASM(x,y,ȳ;t) = ∏(1−txᵢyⱼ)(1−txᵢȳⱼ) / [∏_{i<j}(xᵢ−xⱼ)(yᵢ−yⱼ)(1−txᵢxⱼ)(1−ȳᵢȳⱼ)]
                   · det[(1−t)/((1−xᵢyⱼ)(1−txᵢyⱼ)(1−xᵢȳⱼ)(1−txᵢȳⱼ))]
```
Due to Tsuchiya [28], uses Sklyanin reflection equation (boundary analogue of YBE, Fig. 12) plus
U-turn ("k±") boundary weights k±(x) = 1/(1−x²) (eq. 44) satisfying the reflection equation.

**Z_OSASM (off-diagonally-symmetric ASM, Pfaffian), eq. (59), due to Kuperberg:**
```
Z_OSASM(x₁..x₂ₙ;t) = ∏_{i<j}(1−txᵢxⱼ)/(xᵢ−xⱼ) · Pf[(xᵢ−xⱼ)(1−t)/((1−xᵢxⱼ)(1−txᵢxⱼ))]_{1≤i<j≤2n}
```
Uses *corner vertices* (Fig. 17, weight 1) plus a reflection-type equation for them (Fig. 18).

### (4) Direct partition-function = Schur/symmetric-function statements

Three **Theorems** give exactly "Jacobi–Trudi-style sum = DWPF/Pfaffian" at Schur level (t-free
refinements, i.e. with one extra (1−t^{λᵢ−i+n+1}) weight inserted — these specialize at t=0 to
genuine Cauchy identities, not literally BHKW's result, but structurally identical in shape):

- **Theorem 1** (eq. 24): `Σ_λ ∏ᵢ(1−t^{λᵢ−i+n+1}) sλ(x)sλ(y) = (1/Δ(x)Δ(y)) · det[(1−t)/((1−xᵢyⱼ)(1−txᵢyⱼ))]`.
  Proved by **pure formal-power-series + Cauchy–Binet** (no lattice model at all!): expand
  `det[(1−t)/((1−xᵢyⱼ)(1−txᵢyⱼ))] = det[Σₖ(1−t^{k+1})xᵢᵏyⱼᵏ]`, apply Cauchy–Binet to split into
  `det[xᵢ^{kⱼ}]·det[yⱼ^{kᵢ}]·∏(1−t^{kᵢ+1})`, reindex kᵢ=λᵢ−i+n. **This is the most Lean-friendly
  determinant proof in the whole trilogy** — see full derivation on p.8 of Part I; it is literally
  3 lines of algebra once Cauchy–Binet is in Mathlib.
- **Theorem 3** (symplectic analogue, eq. 41): same Cauchy–Binet technique, for sλ·spλ against a
  det whose right factor set is {y,ȳ}.
- **Theorem 4** (even-column Littlewood/Pfaffian analogue, eq. 56): same technique but using a
  **Pfaffian Cauchy–Binet identity** (Appendix A, eq. 61/62, "Ishikawa–Wakayama"): generalizes
  ordinary Cauchy–Binet to `Σ Pf[A_S]det[T_S] = Pf[Σ A_{kl}(T_{ik}T_{jl}−T_{il}T_{jk})]`. Useful if
  BHKW's Jacobi–Trudi determinant needs a Pfaffian variant anywhere (e.g. for symplectic/orthogonal
  Schur).

### (5) Single cleanest finite lemma for a Lean target

**Theorem 1's proof** (Part I, p.8, eq. 24) is the standout candidate: it is literally the
statement "finite-matrix power-series expansion of a rational Cauchy-type kernel, via
Cauchy–Binet, reindexes to a Jacobi–Trudi-shaped sum of Schur polynomials." If BHKW's Cor 1.5 is
proved by direct manipulation of a Cauchy-kernel determinant into the Izergin-type form rather
than by lattice freezing, this t=0 special case literally **is** (up to the extra (1−t) factors)
the skew/non-skew classical Cauchy identity in determinant form — worth having as a sanity-check
degenerate case in Lean (`t → 0` collapses the whole family to ordinary Schur Cauchy + Vandermonde
quotient).

### (6) Convention mismatches vs BHKW

- Part I's six-vertex weights (eq. 27) are parametrized by the **ratio x/y** and carry an extra
  `t`-deformation; BHKW's weights (ω₁=ω₃=ω₆=1, ω₂=bᵢ, ω₄=aᵢ, ω₅=aᵢ+bᵢ) are the **t=0, two-parameter
  (a,b)** free-fermion specialization, i.e. set t=0 and replace "x/y" by a genuine two-parameter
  rapidity pair (a_i,b_i) rather than a single ratio. Converting requires reading off a_i,b_i as
  the homogeneous-degree-1 piece of the x/y-dependence.
- Part I orders rapidities "horizontal = x, vertical = y" with a *reciprocated* vertical variable
  ȳⱼ=1/yⱼ convention baked into the DWPF diagrams (Fig. 8) — BHKW likely uses an un-reciprocated
  convention; must check signs/inversions before reusing any formula verbatim.
- Part I's determinant entries carry **both** (1−xᵢyⱼ) and (1−txᵢyⱼ) factors (an extra t-pole
  compared to BHKW's single-pole Izergin kernel) — set t=0 to match BHKW's kernel 1/((1−xᵢyⱼ)) type
  objects exactly.

**Relevance: MEDIUM.** The combinatorics (ASM/plane-partition interpretation) is irrelevant to
BHKW, but Theorem 1's Cauchy–Binet proof technique and the general "four defining properties +
Lagrange interpolation" Izergin-Korepin scheme are both directly transplantable proof strategies.

---

## Part II — Betea–Wheeler–Zinn-Justin, *... II. Proofs and new conjectures* (1405.7035)

### (1) Weights / R-matrix

Same six-vertex weights as Part I eq. 46 (relabelled eq. 27 of Part II): `a±(x,y)=(1−tx/y)/(1−x/y)`,
`b+(x,y)=√t`, `b₋(x,y)=√t` (note: here b₊=b₋=√t, the *symmetric* normalization used for U-turn
lattices), `c₊(x,y)=(1−t)/(1−x/y)`, `c₋(x,y)=(1−t)x/y/(1−x/y)`.

### (2) YBE / proof method — **independent, non-lattice proof technique** (important!)

Part II's **main technical contribution** is an *entirely lattice-model-free* alternative proof of
the refined Cauchy identity (§2), using only two classical HL symmetric-function facts:
- **Branching rule** (eq. 4): `P_λ(x₁..xₙ;t) = Σ_μ ψ_{λ/μ}(t) x_n^{|λ−μ|} P_μ(x₁..x_{n-1};t)`.
- **Pieri rule** (eq. 6): `e_k(x₁..xₙ)·P_μ(x₁..xₙ;t) = Σ_{λ:|λ−μ|=k} ψ'_{λ/μ}(t) P_λ(x₁..xₙ;t)`.

The proof strategy (§2.3, Theorem 1): define `F_n(x,y) = Σ_λ w_λ(n,t)P_λ(x;t)P_λ(y;t)`; show it
satisfies 4 properties — (1) symmetric, (2) polynomial of degree n−1 in xₙ after clearing
denominators, (3) obeys a one-step recursion Fₙ|_{xₙ=1/(tyₙ)} = −tⁿF_{n-1}, (4) base case F₁ known
explicitly — then invoke **uniqueness by Lagrange interpolation** to conclude F_n equals the
Izergin determinant RHS. This is a genuinely alternative, **lattice-free** route to the DWPF-type
determinant identities, built entirely from branching+Pieri recursions on symmetric functions —
**potentially the best match for a Lean formalization that wants to avoid YBE/lattice machinery
altogether**, if an analogous branching+Pieri pair can be set up for the skew-Schur/vertex-model
correspondence in BHKW.

### (3) Determinant/Pfaffian formulas (restated, now **proved**, not just conjectured)

- **Theorem 1** (= Part I's conjecture, now proved): HL Cauchy refinement = Izergin determinant
  (eq. 1 of Part II).
- **Theorem 2**: even-column HL refined Littlewood identity = Pfaffian (eq. 2), same 4-property +
  Lagrange-interpolation technique, this time with the **Pfaffian Cauchy–Binet** identity.
- **§3 Macdonald-level generalizations** (Theorem 3, "Warnaar"): a **u-deformed Cauchy identity**
  valid at full Macdonald level, proved by acting with Macdonald difference operators D_n(u) on the
  plain Macdonald Cauchy identity — gives (eq. 40):
  ```
  Σ_λ ∏ᵢ(1−uq^{λᵢ}tⁿ⁻ⁱ)bλ(q,t)Pλ(x;q,t)Pλ(y;q,t) =
      ∏(txᵢyⱼ;q)/(xᵢyⱼ;q) · ∏(1−xᵢxⱼ)/∏(xᵢ−xⱼ)(yᵢ−yⱼ) · det[(1−u+(u−t)xᵢyⱼ)/((1−xᵢyⱼ)(1−txᵢyⱼ))]
  ```
  This is a genuinely **new 2-parameter (t,u) deformation of the Cauchy determinant kernel** —
  worth flagging since BHKW's kernel `det(h_{λᵢ−μⱼ−i+j}(a|b))` might embed as a further special
  case/degeneration if a second spectral parameter is ever wanted.
- **§4–6**: specialize the u-parameter to connect with half-turn-symmetric ASMs (Z_HT, product of
  TWO determinants, eq. 49), doubly-off-diagonal ASMs (Z_OO, product of two Pfaffians, eq. 54), and
  double-U-turn ASMs (Z_UU, eq. 64) — all via the same 4-or-6-property+Lagrange-interpolation
  scheme, with explicit Yang–Baxter + Sklyanin reflection + "fish equations" (a third local move,
  Fig. 11, relating a U-turn vertex crossing a bulk vertex to a plain U-turn with a multiplicative
  factor) used to establish the needed symmetry/recursion properties.

### (4) Direct Schur-level statements

**Corollary 1** (eq. 50, t=0 case): `Σ_λ ∏ᵢ(1−utλᵢ⁻ⁱ⁺ⁿ)sλ(x)sλ(y) = det[(1−u+(u−t)xᵢyⱼ)/((1−xᵢyⱼ)(1−txᵢyⱼ))]/ (Δ(x)Δ(y))`
— proved purely by Cauchy–Binet (footnote: "possible to prove by completely elementary means").
**Theorem 9 / eq. 65** (symplectic Schur Cauchy, doubly-refined): proved again by the identical
Weyl-determinant + Cauchy–Binet trick (det entries involving y, ȳ=1/y).

### (5) Single cleanest finite lemma for Lean

**Theorem 1's proof scheme (§2.3)** — the branching-rule + Pieri-rule + 4-property +
Lagrange-interpolation argument — is the standout: it is *purely symmetric-function algebra*, no
lattice/vertex diagrams required to state or verify the 4 properties (though the paper phrases
property 3 using an "Izergin-style" recursion argument that is really just a one-variable
specialization identity). If BHKW's own proof is essentially "six-vertex YBE ⇒ Jacobi–Trudi
determinant," this gives a template for an *alternative* non-lattice Lean proof route via
branching+Pieri recursions on skew-Schur / skew-HL polynomials — likely substantially easier to
formalize than six-vertex combinatorics, if Mathlib's symmetric-function API is amenable.

### (6) Convention mismatches vs BHKW

Same x/y-ratio weight convention as Part I; the extra `u`-deformation parameter and the
`q`-Macdonald parameter are not used by BHKW at all (BHKW is pure t=0/Schur, no Macdonald lift) —
set q=0,u=t to recover the "plain" HL Cauchy identity, and t=0 additionally to reach genuine Schur.

**Relevance: MEDIUM-HIGH** — not for the Cauchy-identity combinatorics itself, but Part II supplies
(a) the cleanest fully-worked example of the "4 properties + Lagrange interpolation ⇒ determinant"
technique (reusable verbatim for the Izergin–Korepin/Jacobi–Trudi determinant target in BHKW), and
(b) a genuinely YBE-free alternative proof route via branching+Pieri rules.

---

## Part III — Wheeler–Zinn-Justin, *... III. Deformed bosons* (1508.02236)

### (1) Boltzmann weights / R-matrix — fully algebraic (operator) formulation

R-matrix (eq. 9), **multiplicative/trigonometric six-vertex R-matrix** in End(Wₐ⊗W_b), entries as a
function of z=x/y:
```
R(x/y) = diag-block [ (1−tz)/(1−z), t, (1−t)z/(1−z); (1−t)/(1−z), 1; (1−tz)/(1−z) ]
```
(components listed explicitly, eq. 9/10 — this is literally the same weight set as Parts I/II,
now packaged as a 4×4 matrix rather than six scalar Boltzmann weights). Satisfies YBE **and**
unitarity `R_{ab}(x/y)R_{ba}(y/x) = (y−tx)(x−ty)/((y−x)(x−y)) · Id` (eq. 11) — the unitarity
relation is new relative to Parts I/II and is used repeatedly as a cancellation tool.

**L-operator** (eq. 12): `L_a(x) = [[x, xφ†],[φ,1]]` acting on Wₐ⊗V, built from the t-boson algebra
`φφ† − tφ†φ = 1−t` (eq. 8) — this is the "deformed boson" realization of the HL vertex model (an
operator-algebra packaging of the same Boltzmann weights). Satisfies the **intertwining/RLL
equation**: `R_{ab}(x/y)L_a(x)L_b(y) = L_b(y)L_a(x)R_{ab}(x/y)` (eq. 14) — this *is* the YBE at the
level of L-operators, i.e. the standard quantum-inverse-scattering form. A dual L*-matrix (eq. 15)
and boundary K-covector / B-operators (reflection equation, eq. 23, and "fish equations", eq. 25)
are also introduced for the BCₙ (hyperoctahedral) extension.

### (2) YBE statement and proof method; monodromy/transfer-matrix setup

- **Row-to-row transfer matrices** T_a(x) = ∏ᵢ L_a(x,φᵢ,φᵢ†) (infinite product over lattice sites,
  eq. 19) and T*_a(x) (eq. 20) are genuine **monodromy matrices** in the algebraic-Bethe-ansatz
  sense — this is the one paper in the trilogy with an actual monodromy-matrix formalism.
- **Commutativity of transfer matrices is never separately invoked**; instead the RLL/intertwining
  equation (14) is applied *locally, vertex-by-vertex*, to slide R-matrices through L-matrices and
  freeze configurations — the proofs are direct manipulations of finite partition functions (as
  vacuum expectation values `⟨λ|𝒯(xₙ)...𝒯(x₁)|0⟩`), not abstract `[T(x),T(y)]=0` arguments. This is
  *closer in spirit to BHKW's own "commuting transfer matrices ⇒ Jacobi–Trudi" claim* than Parts
  I/II — worth comparing directly against BHKW's own proof if the latter also phrases things via
  vacuum expectation values of a product of transfer matrices (likely, given the "Maya diagram"
  parallel noted in the task context).
- **Theorem 1 / Lemma 2 (§3.1)**: identifies HL polynomials themselves as such v.e.v.'s:
  `P_λ(x₁..xₙ;t) = ⟨λ|𝒯(xₙ)...𝒯(x₁)|0⟩`, `Q_λ(x;t) = ⟨0|𝒯*(x₁)...𝒯*(xₙ)|λ⟩` (eq. 31/32) — proved
  by comparing matrix elements of individual L-tiles to the one-variable skew-HL branching
  coefficients ψ_{λ/μ}, φ_{λ/μ}. **This Theorem is the single most direct bridge to BHKW's
  Jacobi–Trudi/transfer-matrix result**: it literally states "Schur-type polynomial = finite
  product of transfer matrices sandwiched between vacuum states," the exact shape of a
  Lean-formalizable lemma if BHKW's skew-Schur polynomial is likewise defined/derived as a
  transfer-matrix matrix element.
- **Theorem 2 (§3.2, eq. 42)**: an explicit closed-form for a *twisted* column-to-column transfer
  matrix component, giving (Lemma 3, eq. 48) a derivation of the classical **permutation-sum
  formula** for HL polynomials, `P_λ(x;t) = Σ_{σ∈Sₙ/S_λ} σ(∏xᵢ^{λᵢ}∏_{λᵢ>λⱼ}(xᵢ−txⱼ)/(xᵢ−xⱼ))`
  (eq. 48) — i.e. derives the **Weyl-character/Bethe-ansatz-wavefunction formula directly from the
  lattice model**, via an F-matrix conjugation trick (Appendix A) that symmetrizes the transfer
  matrix. This gives a from-scratch, fully algebraic *proof* of the HL/Schur Weyl-type determinant
  formula using only R-matrix/intertwining relations — possibly the most self-contained piece of
  machinery in the trilogy for reconstructing BHKW's own determinant (set t=0: the permutation-sum
  formula collapses to the classical bialternant/Weyl formula for sλ, `det[xᵢ^{λⱼ+n−j}]/Δ(x)`,
  recovered as the symmetrization of the single dominant term).

### (3) Domain-wall / partition-function determinant formulas

**Lemma 5 (eq. 72) — Z_DW determinant**: identical in shape to Part I's Z_ASM/Theorem 1, but now
with the general u-deformation baked in from the start:
```
Z_DW(x,y;t,u) = ∏xᵢyᵢ·∏(1−txᵢyⱼ)/∏(xᵢ−xⱼ)(yᵢ−yⱼ) · det[(1−ut+(u−1)txᵢyⱼ)/((1−xᵢyⱼ)(1−txᵢyⱼ))]
```
Proof: the *same* "defining properties (symmetry, polynomial degree, one-step freezing recursion,
base case) + Lagrange interpolation" scheme as Parts I/II (Appendix B spells out the general
Lagrange-interpolation lemma used throughout). **Theorem 4 (eq. 65)** is the main refined-Cauchy
result: `Σ_λ ∏(1−ut^i)b_λ(t)P_λ(x;t)P_λ(y;t) = [∏(1−txᵢyⱼ)/∏(xᵢ−xⱼ)(yᵢ−yⱼ)]·det[(1−ut+(u−1)txᵢyⱼ)/((1−xᵢyⱼ)(1−txᵢyⱼ))]`,
now proved via the **operator route**: build a partition function 𝒫 (eq. 66) as a v.e.v.
`⟨0|T*_-(y₁)...T*_-(yₙ)T_+(xₙ)...T_+(x₁)|0⟩` directly contracted on its right edge with an n×n
block of R-matrices, then use the intertwining equation repeatedly to slide all R-matrices to the
*left* edge, where the partition function freezes trivially to 1, leaving a pure determinant
(Lemma 5) on one side and the HL-polynomial product (via Theorem 1 of §3) on the other. **No
freezing-by-hand "set xₙ to a special value" argument is needed for the main equality itself** —
the R-matrix-sliding argument does the full job; freezing is only used inside the *proof of Lemma
5* (the determinant's own defining properties). This is arguably the most systematic/automatable
proof architecture in the whole trilogy.

**Corollary 1 (§4.3)**: setting u=1 (α=0) recovers exactly the ordinary **domain wall partition
function** Z_DW(x,y;t) of the six-vertex model, i.e. literally the classical DWPF/Izergin-Korepin
object, now derived from pure R-matrix/t-boson algebra with *no combinatorial ASM argument at all*.
This is the determinant most structurally close to BHKW's target object.

**Lemma 7/Corollary 2, Lemma 8 (§5–6)**: analogous Pfaffian (Z_OS, off-diagonal-symmetric) and
determinant (Z_U, U-turn with reflecting boundary) evaluations for the BCₙ-Littlewood and
reflecting-Cauchy identities, by the same R-matrix-sliding technique plus boundary reflection/fish
equations.

### (4) Direct partition-function = Schur/symmetric-function statement

t=0 specialization of everything collapses P_λ→s_λ, Q_λ→s_λ, and Z_DW(x,y;0,1) is exactly the
classical domain-wall partition function = Izergin determinant for s_λ Cauchy identity. No
*skew*-Schur statement appears anywhere in Part III (skew-Schur is BHKW's specific innovation via
the λ/μ-indexed weight product ∏(1+zbᵢ)/(1−zaᵢ) — none of trilogy papers consider boundary
conditions giving a *skew* shape; they only ever get straight λ, μ=∅, via the standard DWPF).

### (5) Single cleanest finite lemma for a Lean target

**Theorem 4 (eq. 65) together with its proof architecture (§4.1–4.2, eqs. 66–72)** is the single
best candidate to mirror in Lean for BHKW's Corollary 1.5, because:
- it is proved by **pure intertwining-equation (RLL) manipulation of a finite partition function**,
  i.e. literally "transfer matrices commute (via local YBE) ⇒ freeze to determinant" — the exact
  logical shape BHKW presumably uses;
- the determinant evaluation itself (Lemma 5) reduces to a **4-property uniqueness + Lagrange
  interpolation** argument that is close to purely combinatorial/algebraic (symmetry, degree bound,
  one boundary recursion, one base case) — each property is individually a short, checkable finite
  statement, well suited to a sequence of small Lean lemmas culminating in a polynomial-uniqueness
  argument (`Polynomial.eq_of_degree_lt_card_of_eval_eq`-style).
- quote (eq. 65):
  ```
  Σ_λ ∏ᵢ₌₁ᵐ⁰⁽λ⁾(1−utⁱ)b_λ(t)P_λ(x₁..xₙ;t)P_λ(y₁..yₙ;t)
     = ∏ᵢⱼ(1−txᵢyⱼ) / ∏_{i<j}(xᵢ−xⱼ)(yᵢ−yⱼ) · det[(1−ut+(u−1)txᵢyⱼ)/((1−xᵢyⱼ)(1−txᵢyⱼ))]_{1≤i,j≤n}
  ```
  with u=1 giving the plain DWPF (Corollary 1) matching BHKW's free-fermion kernel at t=0.

### (6) Convention mismatches vs BHKW

- Same x/y-ratio-based six-vertex weights as Parts I/II (set t=0 to compare to BHKW's free-fermion
  point); Part III's weights (eq. 9/10) are given in 4×4-R-matrix form rather than six scalar
  Boltzmann weights — translating to BHKW's ω₁..ω₆ notation requires matching matrix entries to
  vertex types one at a time.
- Part III's "physical space" V is an **infinite** t-boson Fock space per site (occupation numbers
  0,1,2,… — i.e. this models *Hall–Littlewood*, which needs unbounded multiplicities), whereas
  BHKW's finite six-vertex model for Schur polynomials needs only a **2-state (spin-1/2) vertex
  model** per site (occupation 0/1). The t→0 limit of the t-boson algebra (`φφ†=1`, a genuine
  fermion/Pauli algebra) is exactly where this reduces to the finite-dimensional case BHKW uses —
  important to note if reusing any operator-algebra statement: must specialize t=0 (or better,
  restrict the Fock space to occupation ≤1) before any correspondence with BHKW's finite model is
  literal.
- The "u" and "q" deformation parameters throughout Part III are absent from BHKW; set u=1,q=0,t=0
  throughout to match.

**Relevance: HIGH.** Of the three, Part III is by far the most relevant: its R-matrix/L-operator/
intertwining-equation (RLL) formalism, its "slide R-matrices to freeze the partition function"
proof technique for Theorem 4, and especially its direct identification (§3, Theorem 1) of
symmetric polynomials as finite transfer-matrix vacuum expectation values, are structurally the
closest machinery in the literature to what a Lean formalization of BHKW's commuting-transfer-
matrix ⇒ Jacobi–Trudi argument would need — modulo throwing away the infinite-Fock-space
(t-boson) bosonic generality and specializing everywhere to the 2-state/t=0 fermionic point.
