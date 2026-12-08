# Brubaker–Bump–Friedberg, "Schur Polynomials and the Yang-Baxter Equation" (arXiv:0912.0911)

Read in full (35pp). Below: exact statements, unicode math, eq/thm numbers as in the PDF.

## 0. What this paper actually proves (headline)

A new proof (Baxter star-triangle / train-argument style, NOT Bethe ansatz) of an identity of Hamel–King
generalising Tokuyama's theorem: for a partition λ = (λ₁,…,λₙ),

  Z(𝔖_λ^Γ) = ∏_{i<j} (tᵢzⱼ + zᵢ) · s_λ(z₁,…,zₙ)     (Thm 5, eq. 3 LHS form)
  Z(𝔖_λ^Δ) = ∏_{i<j} (tⱼzⱼ + zᵢ) · s_λ(z₁,…,zₙ)     (Thm 11, eq. 3 RHS form)

where Z(𝔖_λ^Γ) is the partition function of a finite asymmetric six-vertex model ("Gamma ice") with
boundary conditions determined by λ, and s_λ is the ordinary Schur polynomial. This is the n→1
(single spectral/deformation-parameter-pair-per-row, NOT skew) ancestor of BHKW's Cor 1.5 — it proves
the straight-shape case s_λ (μ=0), via a genuinely different, non-Bethe-ansatz route: Baxter's
star-triangle relation applied as a "train argument" directly on the finite lattice, no transfer-matrix
diagonalisation, no analytic continuation, no limits.

Relevance to formalizing BHKW's skew Jacobi–Trudi Z = det(h_{λᵢ−μⱼ−i+j}): **HIGH**. This paper is the
proof-method template (star-triangle + train argument on *finite* ice, no Bethe ansatz) that BHKW most
plausibly generalises to the skew case. But note BBF proves symmetry + Weyl-character-formula
identification (an "honest" Vandermonde-quotient formula for s_λ, not a Jacobi–Trudi determinant) — see
§4 below for the precise gap vs. a Lean target that wants det(hᵢ).

---

## (1) Six-vertex Boltzmann weights, parametrization, relation to BHKW

**General six-vertex setup** (§1, pp.5–7). States = ± labels on lattice edges, even number of "−" at
each vertex (six nonzero local configurations out of 16). Weights organized into an R-matrix acting on
V⊗V, V = ℂ² with basis v₊,v₋:

  R = ⎛a₁      d₁⎞
      ⎜  b₁ c₁   ⎟     (eq. 5)
      ⎜  c₂ b₂   ⎟
      ⎝d₂      a₂⎠

indexed by spin quadruples (ν,β,γ,θ) ↔ R^{θγ}_{νβ} (eq. 6). This is the SAME matrix shape as BHKW's
Rᵢ(x) (their weights ω1..ω6 are literally a₁,a₂,b₁,b₂,c₁,c₂ with d₁=d₂=0 — six-vertex, not
eight-vertex). **BBF's "Gamma ice" is the concrete specialization used for the Schur application:**

  Γ(i) = ⎛1              ⎞
         ⎜  tᵢ  zᵢ(tᵢ+1)  ⎟     (p.13, unnumbered display before eq. 17)
         ⎜  1    zᵢ       ⎟
         ⎝            zᵢ  ⎠

i.e. (a₁,b₁,c₁,c₂,b₂,a₂) = (1, tᵢ, zᵢ(tᵢ+1), 1, zᵢ, zᵢ) — **wait, read off Table 1 directly** (cleanest
source, p.14):

  | vertex type          | weight        |
  |-----------------------|---------------|
  | a₁ (●+,+→+,+)         | 1             |
  | a₂                     | zᵢ            |
  | b₁                     | tᵢ            |
  | b₂                     | zᵢ            |
  | c₁                     | zᵢ(tᵢ+1)      |
  | c₂                     | 1             |

zᵢ = spectral parameter, tᵢ = deformation parameter, one pair (zᵢ,tᵢ) per ROW i of the lattice (i.e. per
vertex label, Gamma ice vertices in row i all carry label i and weights Γ(i)).

**Relation to BHKW weights** ω1=ω3=ω6=1, ω2=bᵢ, ω4=aᵢ, ω5=aᵢ+bᵢ (free-fermion point): BBF's Γ-ice is
**not** the free-fermion point in general — Δ(R) (eq. 9, the field-free Baxter invariant) is generically
nonzero for Γ-ice. The paper's whole point (Thm 2/3) is a DIFFERENT distinguished locus,
a₁a₂+b₁b₂−c₁c₂ = 0 (eq. 15/16), under which the *non-field-free* R-matrices compose into a group
≅ GL(2,ℂ)×GL(1,ℂ) (Thm 3). Checking Γ(i)'s weights: a₁a₂+b₁b₂−c₁c₂ = 1·zᵢ + tᵢ·zᵢ − zᵢ(tᵢ+1)·1 = zᵢ+tᵢzᵢ
−tᵢzᵢ−zᵢ = 0. ✓ So **Γ-ice sits exactly on this "a₁a₂+b₁b₂=c₁c₂" locus**, not on the free-fermion locus
ω1=ω3=ω6 of BHKW. BHKW's free-fermion point and BBF's "Type C" locus (§8, Thm 8) are DIFFERENT special
loci of the general 6V/8V weight space — both give solvable (Yang–Baxter-compatible) families but via
different mechanisms. **This is the single most important convention/structural mismatch to flag for
the Lean formalization** (see §7 below): BHKW's free-fermion condition ω1ω3+ω2ω4=ω5ω6 (⟺ Δ=0 field-free,
the honest Pfaffian/free-fermion condition) is NOT the same equation as BBF's a₁a₂+b₁b₂−c₁c₂=0 (their
Thm 2 locus), even though both ultimately connect to det/Pfaffian structures. One must check numerically
which locus BHKW's weights ω1..ω6 (with ω2=bᵢ,ω4=aᵢ,ω5=aᵢ+bᵢ) land on — it is presumably the genuine
free-fermion (Δ=0, field-free) locus, Baxter's classical Thm (p.8, between eq. 9 and Thm 1), NOT BBF's
non-field-free Thm 2 locus. These give different R-matrices and different group laws (GL(2)×GL(1) via
π(R) in eq 14 vs. Baxter's classical Δ(S)=Δ(T) composition) — **both routes are in this one paper**;
Gamma ice uses the Thm 2/3 (non-field-free, π-map) route, not the classical field-free Δ route.

---

## (2) R-matrix, Yang–Baxter / star-triangle: exact statement + proof method ("train argument")

**Star-triangle identity (Lemma 1, eq. 7–8)**, the master relation, stated for three endomorphisms
R,S,T of V⊗V via the "Yang-Baxter commutator"

  ⟦φ,ψ,χ⟧ := φ₁₂ψ₁₃χ₂₃ − χ₂₃ψ₁₃φ₁₂.

⟦R,S,T⟧=0 ⟺ the star-triangle identity (component form, eq. 8):

  Σ_{γ,μ,ν} R^{νμ}_{στ} S^{θγ}_{νβ} T^{ρα}_{μγ} = Σ_{δ,φ,ψ} T^{ψδ}_{τβ} S^{φα}_{σδ} R^{θρ}_{φψ}

for every fixed σ,τ,α,β,ρ,θ ∈ {+,−}. Proof is pure linear algebra: apply ⟦R,S,T⟧ to v_σ⊗v_τ⊗v_β and
expand both sides using (6) (p.7). **This is a completely elementary, finite, 6-index tensor identity —
an EXCELLENT direct Lean target** (see §5).

**How they get solvability (the actual "star-triangle"/Baxter mechanism, §1):**
- Thm 1 (p.8): in the field-free case with a₁=a₂=a(R) etc., Baxter's classical invariant
  Δ(R) = (a(R)²+b(R)²−c(R)²)/(2a(R)b(R)) (eq. 9). Given S,T with Δ(S)=Δ(T), ∃ R with ⟦R,S,T⟧=0.
  BBF generalize to the NON-field-free case: two invariants Δ₁(R), Δ₂(R) (unnumbered displays p.8); R
  exists with ⟦R,S,T⟧=0, c₁(R),c₂(R)≠0, iff Δ₁(S)=Δ₁(T) and Δ₂(S)=Δ₂(T) (**Theorem 1**). Explicit
  formulas for a₁(R),a₂(R) (eq. 10–11), b₁(R),b₂(R),c₁(R),c₂(R) (eq. 12–13) are GIVEN — fully explicit,
  no existence-only argument. A remarkable corollary: in this generality Δ(R)=Δ(S)=Δ(T) still holds
  (same invariant value propagates through composition) — stated right after the proof of Thm 1 (p.9).
- **Theorem 2 / π-map (p.10, the actual mechanism used for Gamma ice).** On the locus
  a₁a₂+b₁b₂−c₁c₂=0 (eq. 15), define π(R) ∈ GL(4,ℂ) by reshuffling R's 6 entries into a 2×2 block matrix
  (eq. 14):
    π(R) = π⎛a₁      ⎞ = ⎛c₁     ⎞
            ⎜ b₁ c₁  ⎟   ⎜  a₁ b₂ ⎟
            ⎜ c₂ b₂  ⎟   ⎜ −b₁ a₂⎟
            ⎝     a₂ ⎠   ⎝    c₂ ⎠
  Then R := π⁻¹(π(S)π(T)⁻¹) satisfies ⟦R,S,T⟧=0 (**explicit formula, a direct matrix computation**,
  proof via π(T)⁻¹ = (1/D)[stuff], D = a₁(T)a₂(T)+b₁(T)b₂(T) = c₁(T)c₂(T)). **This is the actual engine**:
  π turns the nonlinear star-triangle condition into ordinary matrix multiplication/inversion in
  GL(4,ℂ) (actually GL(2)×GL(1) image). 
- **Theorem 3** (p.11): the set ℛ* of such R's (c₁c₂≠0) forms a GROUP under composition R∘T := π⁻¹(π(R)π(T)),
  isomorphic to GL(2,ℂ)×GL(1,ℂ) via π. This is the "non-abelian parametrized Yang–Baxter equation" of
  the abstract: R₁₂(g)R₁₃(gh)R₂₃(h) = R₂₃(h)R₁₃(gh)R₁₂(g) for g,h ∈ G=GL(2,ℂ)×GL(1,ℂ) (eq. 2).

**The "train argument" proper (Lemma 4, pp.18–19) — THIS is the Baxter railroad technique, used to prove
symmetry of the partition function, not to prove Yang–Baxter itself.** Concretely:
1. Insert an extra Gamma-Gamma R-vertex (R_ΓΓ, defined via π_ΓΓ(i,j)=const×π_Γ(i)π_Γ(j)⁻¹, eq. 17–18)
   at the LEFT of rows k,k+1 of the lattice. Its Boltzmann weight (forced, since only one legal edge
   config at the new boundary) is tₖ₊₁zₖ+zₖ₊₁.
2. Apply the star-triangle identity (Thm 4, specializing Thm 2/Lemma 1 to Γ(i),Γ(j),R_ΓΓ(i,j)) repeatedly
   to SLIDE the R-vertex rightward through the lattice, one vertex at a time (each application is exactly
   the local eq. 7/8 relation with the R-vertex and the two Γ-vertices it crosses).
3. When the R-vertex reaches the far right boundary, only ONE legal edge configuration remains there, so
   its weight is forced to be tₖzₖ₊₁+zₖ — i.e. (zₖ,tₖ)↔(zₖ₊₁,tₖ₊₁) have been swapped.
4. Conclude: (tₖ₊₁zₖ+zₖ₊₁)·Z = (tₖzₖ₊₁+zₖ)·Z' where Z' is Z with (zₖ,tₖ)↔(zₖ₊₁,tₖ₊₁) swapped. **This is
   literally Baxter's "railroad"/train argument**: push a line (the R-vertex, representing an inserted
   particle/strand) all the way across the lattice using only local star-triangle moves, and read off a
   global symmetry from the forced boundary values at the two ends.
This mechanism (Lemma 4 ⇒ Prop 1: s_λ^Γ is a symmetric polynomial independent of t, p.19–20) is **exactly**
the method one expects BHKW to use to prove symmetry of their skew six-vertex partition function — the
crux computation to replicate in Lean is (a) the single local star-triangle swap (Thm 4/eq. 7), and
(b) the induction sliding it across n−1 columns, using forced boundary values at each end.

---

## (3) Monodromy matrix / commutation relations exploited

BBF does NOT explicitly build a monodromy matrix M(z) = A B / C D as in the algebraic Bethe ansatz — this
is its main departure from Korff/Zinn-Justin style papers. Instead:
- **Row-transfer matrices V(R)** are defined (p.9, between Thm 1 and Thm 2) as 2ⁿ×2ⁿ matrices built from
  periodic-boundary one-row configurations (picture on p.9, weight = product over Boltzmann weights of
  one periodic row). Baxter's classical argument: ⟦R,S,T⟧=0 ⇒ V(S),V(T) commute (commuting transfer
  matrices, stated but not re-proved; "we will not review Baxter's argument here").
- **Thm 7 (p.22, Gamma-Gamma ice Yang–Baxter, i.e. honest YBE not star-triangle):**
  Σ_{μ,ν,γ} R(j,k)^{ρα}_{μγ}R(i,k)^{θγ}_{νβ}R(i,j)^{νμ}_{στ} = Σ_{δ,φ,ψ} R(j,k)^{ψδ}_{τβ}R(i,k)^{φα}_{σδ}R(i,j)^{θρ}_{φψ},
  R=R_ΓΓ — this is the braid-relation form of YBE (three strands i,j,k crossing pairwise, same
  partition function for both crossing orders), proved as a corollary of Thm 3's group law:
  π_ΓΓ(i,j)π_ΓΓ(j,k) = const × π_ΓΓ(i,k) (associativity in the π-image). **This IS the closest thing to
  "the commutation relation they exploit"** — R_ΓΓ(i,j) is literally the operator that swaps strands i,j,
  and Thm 7 says these swaps satisfy the braid/YBE relation, which underlies commutativity of
  transfer-matrix-like objects built from them.
- Projective triangularity (eq. 25, §9): R_XY(zᵢ,tᵢ,zⱼ,tⱼ)⁻¹ = c_XY·P R_YX(zⱼ,tⱼ,zᵢ,tᵢ) P (P = antidiagonal
  flip) — the "unitarity" relation, used in building the Yang–Baxter *systems* (Thm 12/13) at the end.

Relevance: **MEDIUM** — no monodromy matrix / ABA formalism here at all; if BHKW uses A,B,C,D monodromy
operators (as stated in your CONTEXT), that machinery is NOT in this paper and must come from elsewhere
(Korff 1906.02565 is the natural source — flagged separately). What IS transferable is the braid-relation
form (Thm 7) as the thing that would replace "monodromy commutation" in a train-argument-only proof.

---

## (4) Z = Schur: exact lemma chain; is it an honest Jacobi–Trudi determinant?

**NO — this paper's route is symmetry + leading-term/Weyl-character-formula, NOT a Jacobi–Trudi
determinant expansion.** Exact chain (§§3–5):

1. Def: s_λ^Γ(z;t) := Z(𝔖_λ^Γ) / ∏_{i<j}(tᵢzⱼ+zᵢ)  (eq. 21/4).
2. **Lemma 4** (train argument, above): (tₖ₊₁zₖ+zₖ₊₁)Z(𝔖_λ^Γ) is invariant under (zₖ,tₖ)↔(zₖ₊₁,tₖ₊₁).
3. **Proposition 1** (p.19–20): chains Lemma 4 across all adjacent transpositions ⇒ s_λ^Γ is a
   polynomial (via unique factorization: Z divisible by ∏_{i<j}(tᵢzⱼ+zᵢ), using coprimality with the
   permuted factor and a degree count in tᵢ argument) AND is independent of t AND symmetric in the zᵢ.
4. **Finish (end of §5, p.20–21):** since s_λ^Γ is independent of t, set all tᵢ=−1. Denominator becomes
   ∏_{i<j}(zᵢ−zⱼ) (Vandermonde). Numerator Z(𝔖_λ^Γ)|_{t=−1} becomes skew-symmetric (vertex configuration
   ⊕−⊕/⊖ gets weight 0 at tᵢ=−1, killing all but the states ↔ strict GT patterns where lower rows just
   COPY entries from above — i.e. only n! "diagonal" states survive, indexed by σ∈Sₙ permuting the top
   row λ+ρ). Each surviving state has weight sgn(σ)·∏ⱼ z_j^{ρ_σ(j)+λ_σ(j)}. Summing:
     s_λ^Γ(z₁,…,zₙ) = [Σ_{σ∈Sₙ} sgn(σ)∏ⱼ z_j^{ρ_σ(j)+λ_σ(j)}] / ∏_{i<j}(z_j−z_i)
   which **IS the Weyl character formula / bialternant** for s_λ (Macdonald), by definition of s_λ. QED
   Thm 5.
5. **Tokuyama's theorem (Thm 6, p.21)** is then read off FOR FREE as a byproduct: the Boltzmann weight
   of the Gamma-ice state corresponding to GT pattern 𝔗 is EXACTLY Tokuyama's monomial-in-z times
   t^{l(𝔗)}(t+1)^{s(𝔗)} (left-leaning/special counts), so Z(𝔖_λ^Γ) as a sum over states = Tokuyama's sum
   over strict GT patterns with top row λ+ρ:
     Σ_𝔗 (∏ₖ z_k^{d_k(𝔗)−d_{k+1}(𝔗)}) t^{l(𝔗)}(t+1)^{s(𝔗)} = ∏_{i<j}(z_i+tz_j) s_λ(z₁,…,zₙ).
   Proof is immediate from Thm 5 + Lemma 3 (powers of z) + the vertex-weight dictionary.

**So: the honest combinatorial content proved is a sum-over-states = product-times-Schur identity (a
generating-function / Tokuyama-type identity), via Weyl-character-formula bialternant, NOT a det(hᵢ)
Jacobi–Trudi expansion.** BHKW's Jacobi–Trudi determinant det(h_{λᵢ−μᵢ−i+j}) for the SKEW case is a
different (though related) combinatorial fact — getting FROM "Z is symmetric + matches Weyl formula" to
"Z = det(h...)" requires an additional classical identity (bialternant ⇒ Jacobi–Trudi, i.e. the
dual Cauchy/complementary-minor identity, standard but not in this paper). **For skew shapes μ≠0 this
paper's train-argument route proves nothing directly — that extension is BHKW's actual new content**,
presumably combining this train-argument-for-symmetry technique with a direct determinantal evaluation
(the paper to look at for THAT step is more likely Hamel–King [11],[12] themselves, or BHKW directly).

---

## (5) Cleanest finite/combinatorial lemma — direct Lean target

**Candidate 1 (simplest, purely algebraic, 6-vertex-free): Lemma 1 (eq. 7–8).** A finite identity among
6-index families of complex numbers R,S,T : {+,−}⁴→ℂ (16 entries each, only 6 nonzero per matrix,
subject to the "ice" constraint of even # of −'s). Fully elementary — expand ⟦R,S,T⟧ on basis vectors,
check equality of two explicit sums of ≤8 terms per fixed boundary spin assignment. Good warm-up /
sanity-check Lean target, independent of partitions/Schur functions.

**Candidate 2 (the real target): Theorem 4 (p.13) specialized star-triangle for Gamma ice**, i.e. the
single "local move" instance of Lemma 1 used in the train argument, with R,S,T = Γ(i),Γ(j),R_ΓΓ(i,j) and
explicit weight table (Table 1). This is a finite check: 2 explicit 4×4 (or rather, the ⟦·,·,·⟧ 16-entry)
matrix families with entries being rational functions in (zᵢ,tᵢ,zⱼ,tⱼ) — Theorem 4's proof is "follows
from Theorem 2 since π_ΓΓ(i,j)=const×π_Γ(i)π_Γ(j)⁻¹" i.e. literally an algebraic identity among rational
functions provable by clearing denominators — eminently `ring`/`field_simp`-able in Lean once the weight
dictionary (Table 1) is encoded.

**Candidate 3 (the actual theorem worth formalizing, finite, concrete): Theorem 5 + Proposition 1
together**, i.e.:
> For fixed n and partition λ of length ≤ n, Z(𝔖_λ^Γ)(z,t) = ∏_{i<j}(tᵢzⱼ+zᵢ) · s_λ(z₁,…,zₙ),
where Z(𝔖_λ^Γ) is DEFINED as a finite sum over an explicitly-described finite set of lattice states
(bijective with strict GT patterns of top row λ+ρ, Lemma 2/§4) of products of the 6 Table-1 weights.
This is a genuinely finite combinatorial identity (finite sum = finite product × finite
determinant/bialternant) for each fixed n,λ — a very natural Lean formalization target, structurally
identical in shape to what you'd want for BHKW's skew Z=det(h) but one case simpler (μ=0, honest
Vandermonde/Weyl-formula target instead of a Jacobi–Trudi determinant).

**Recommendation for a FIRST Lean milestone**: Candidate 2 (Theorem 4, the local star-triangle move for
Gamma-ice specifically) — it is the true "crux computation," is pure algebra (no induction, no GT
patterns, no bijections), and is the lemma that, once in Lean, lets you build the train-argument
induction (Lemma 4) as a straightforward `Finset.induction`/sliding argument over columns.

---

## (6) Lattice/boundary conventions; path/tableau encoding

- **Lattice**: rectangular grid, n rows, λ₁+n columns, COLUMNS NUMBERED IN DESCENDING ORDER from
  λ₁+n−1 down to 0 (so leftmost column has highest number) (p.14). Gamma-ice row i vertices ALL carry
  label i (parameter pair (zᵢ,tᵢ)); for Delta ice (§8 the "second system"), labeling is reversed — top
  row gets label n, i.e. rows numbered top-down (p.26) — **this reversed labeling convention for Delta
  ice is a notable gotcha** if porting both ensembles into one Lean file.
- **Boundary conditions for Gamma ice** (p.14): left and bottom edges = +; right edges = −; top edge at
  column labeled λᵢ+n−i (for i=1..n, i.e. columns in λ+ρ) = −, all other top edges = +. (Domain-wall-like
  but NOT the symmetric DWBC of ASM literature — it's an asymmetric, λ-dependent boundary, genuinely a
  "skew-shape-ready" boundary condition generalizing the λ=0 DWBC case.)
- **Boundary conditions for Delta ice** (p.26): left edges = −; right and bottom edges = +; top edge at
  column λᵢ+n−i = −, else +. (Mirror image of Gamma, roughly — note left/right and vertex weight-table
  swapped relative to Gamma, cf. Table 2 vs Table 1.)
- **State ↔ Gelfand–Tsetlin pattern bijection** (§4, Lemma 2 + surrounding text, p.16–17): for Gamma ice,
  reading off the column-positions of "−" spins in each horizontal row of vertical edges gives rows
  α₁>α₂>…; Lemma 2 proves these INTERLEAVE between adjacent rows (⟺ GT pattern condition), using a
  "line conservation" argument (even # of + at each vertex ⇒ forced inequalities, proof by contradiction
  on the two illegal local configurations, p.16) — this interleaving lemma is itself a nice small finite
  Lean lemma, essentially elementary graph/counting combinatorics on the lattice. The resulting strict GT
  pattern 𝔗 (triangular array, strictly decreasing rows, interleaving, top row = λ+ρ) has row-sums
  d_k(𝔗); **Lemma 3** (p.17): weight μ_k = d_k(𝔗) − d_{k+1}(𝔗) for the state's monomial zᵘ. Left-leaning /
  right-leaning / special entry classification (p.21, before Thm 6) is Tokuyama's original vocabulary,
  carried over unchanged.
- **Degenerate λ=0 case / example worked out fully**: n=2, λ=(0,0), λ+ρ=(1,0); 𝔖₀^Γ has exactly 2 states,
  Z = t₁z₂+z₁ (p.15, explicit small example — useful as a Lean unit test / sanity check with n=2).

---

## (7) Convention mismatches vs BHKW — summary checklist for the formalizer

1. **Free-fermion locus mismatch (flagged in §1 above, the big one)**: BHKW's ω1ω3+ω2ω4=ω5ω6-type
   free-fermion condition (with ω2=bᵢ,ω4=aᵢ,ω5=aᵢ+bᵢ) vs BBF's a₁a₂+b₁b₂=c₁c₂ (Thm 2 locus used for
   Gamma ice). **Must verify numerically which locus BHKW's Rᵢ(x) actually sits on** before assuming
   BBF's π-map machinery (Thm 2/3) transfers directly — if BHKW is on the genuine Baxter field-free Δ=0
   locus instead, the relevant BBF machinery is Thm 1 (the Δ₁,Δ₂ composition law) not Thm 2/3's π-map,
   and the "group law" is different (Baxter's classical a₁(R) formula eq.10-11, not π(R)=π(S)π(T)⁻¹).
2. **Six-vertex vs eight-vertex**: BBF's Gamma/Delta ice IS six-vertex (d₁=d₂=0 throughout §§3–7); the
   eight-vertex generalization (d₁,d₂≠0, Thm 8, Type D) is a SEPARATE further result (§8) not needed for
   the Schur/Tokuyama application — don't accidentally port the Type-D machinery, it's irrelevant to
   BHKW's finite skew-Schur result unless BHKW explicitly needs d₁,d₂≠0 weights (it shouldn't, per your
   CONTEXT stating ω1=ω3=ω6=1 exactly, i.e. c₁=c₂=1-type normalization, six-vertex).
3. **One spectral parameter pair per ROW, not per column or per vertex independently**: Gamma ice fixes
   (zᵢ,tᵢ) to be constant along row i — this matches BHKW's "aᵢ,bᵢ" (one weight-pair per row/strand i)
   structure, good sign for direct portability, but confirm BHKW's rows ↔ BBF's rows (i.e. check which
   index — the n "strand" index vs the lattice-row index — carries the spectral parameter in BHKW's
   figures).
4. **No monodromy matrix / ABA formalism in BBF** (§3 above) — if BHKW's proof genuinely uses
   commuting-transfer-operators A,B,C,D monodromy language, that structure must be imported from
   elsewhere (most likely Korff 1906.02565, already in your papers/ directory) and grafted onto BBF's
   star-triangle skeleton, OR BHKW may in fact avoid ABA and use exactly BBF's train argument (their
   citing [4]=this paper as "foundational template" suggests the latter is likely — worth checking
   BHKW §where they cite [4] to see if they use Thm 7's braid-relation form instead of full ABA).
5. **μ=0 only**: this paper proves ONLY the straight-shape (λ, no inner shape μ) case. The skew
   generalization (μ≠0, BHKW's actual new content with the honest Jacobi–Trudi determinant
   det(h_{λᵢ−μⱼ−i+j})) is NOT in this paper at all — confirm whether BHKW's skew boundary conditions are
   a straightforward generalization of BBF's λ-dependent boundary (p.14, replace "top edges except at
   λᵢ+n−i are +" with some μ-dependent rule at the BOTTOM boundary too) or require fundamentally new
   ice/boundary bookkeeping.
6. **Delta-ice row-labeling reversal** (flagged in §6) — a convention trap if both ensembles end up
   encoded in one Lean structure.

---

## Overall relevance rating: **HIGH**

One-line reason: BBF is almost certainly the literal proof-method ancestor BHKW cites as foundational —
its train-argument/star-triangle technique (Lemma 1 ⇒ Thm 4 ⇒ Lemma 4 ⇒ Prop 1 ⇒ Thm 5) is exactly the
kind of finite, elementary, induction-over-columns argument that formalizes cleanly in Lean, and gives a
concrete, strictly-simpler μ=0 warm-up theorem (Thm 5/Tokuyama, Thm 6) to formalize before attempting
BHKW's full skew Jacobi–Trudi determinant — BUT it does NOT contain a Jacobi–Trudi determinant proof or
a monodromy-matrix apparatus, so those two pieces of BHKW's argument must come from elsewhere (classical
bialternant↔Jacobi–Trudi identity, and possibly Korff's ABA machinery respectively).
