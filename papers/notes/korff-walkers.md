# Korff, "Quantum Cohomology via Vicious and Osculating Walkers" (arXiv:1204.4109)

Target: extract content useful for formalizing BHKW Cor. 1.5 (finite six-vertex model → skew Schur,
Z_{λ/μ}(a|b) = s_{λ/μ}(a|b) = det(h_{λᵢ−μⱼ−i+j}(a|b))). Quantum-cohomology/cylindric material is
secondary; focus is the FINITE, non-cylindric (d=0, q=0) specialization of Korff's walker models,
which is a genuinely different (vertex-operator/Bethe-ansatz) route to the same partition-function
↔ Schur-function fact that BHKW prove by direct YBE + Jacobi–Trudi.

---

## (1) Boltzmann weights — vicious and osculating 5-vertex models

**Vicious walkers** (§3.1, Fig. 3.1). Lattice 𝕃 = {⟨i,j⟩ ∈ ℤ² : 0≤i≤n+1, 0≤j≤N+1}, N=n+k.
Edges labeled 0/1 (occupied/empty). Exactly 5 allowed vertex configurations (all others weight 0):
```
 NW\SE config          weight
 (0,0,0,0) empty         1
 (0,1,0,1) horiz-thru     1
 (1,0,1,0) vert-thru      1
 (1,0,0,1) turn           x_i
 (0,1,1,0) turn           x_i
```
(sixth configuration — both in AND out, i.e. a crossing — has weight **0**: this is exactly what
makes the walkers "vicious," no two paths may touch or cross). Weight x_i is attached to row i via
a per-row indeterminate — **only one alphabet (x₁,…,xₙ), not a two-parameter (a,b) family** — see
mismatch (7) below.

**Osculating walkers** (§3.3, Fig. 3.2), on the *transposed* k×N lattice 𝕃′. Identical 4 of the 5
vertices; the 5th (crossing) configuration is reinterpreted: osculating paths are allowed to
**touch but not cross** — "the paths of two osculating walkers can touch but they do not
intersect" (caption, Fig. 1.1). So vicious vs. osculating differ in exactly one vertex weight
(Fig. 3.2 caption: "this model differs from the vicious walker model in the last vertex
configuration only").

As matrices on V⊗V, V=ℂv₀⊕ℂv₁ (v₀=empty,v₁=occupied):
```
L(xᵢ)  = diag-block( 1, [[1,xᵢ],[1,0]], 0 )     — eq. (3.4), basis {00,01,10,11}
L′(xᵢ) = diag-block( 1, [[1,xᵢ],[1,0]], xᵢ )    — osculating, differs in bottom-right entry
```
(L has 0 in the (11,11) slot — forbidden crossing; L′ has xᵢ there — crossing is weighted, allowed.)

## (2) R-matrix and Yang–Baxter: exact statement + proof method

Vicious walkers (**Prop. 3.2**):
```
R₁₂(x,y) L₁₃(x) L₂₃(y) = L₂₃(y) L₁₃(x) R₁₂(x,y)          (3.5)
R(x,y) = [[1,0,0,0],[0,0,1,0],[0,y/x,1−y/x,0],[0,0,0,y/x]]   (3.6)
```
det R(x,y) = −y²/x² ⇒ R nonsingular for generic x,y. **Proof method: "A straightforward
computation."** — i.e. a finite case-check over the 16 (or really 4×4 effective) basis vectors of
V⊗V⊗V, exactly the style of brute-force verification that is mechanizable in Lean via `decide`/
`ring`/`Matrix` entrywise expansion, NOT a railroad/physical argument. **This is the crux for Lean**:
YBE here is a literal polynomial identity among 4×4 (resp. the induced 8×8 on V⊗³) matrices with
entries in ℂ[x,y], provable by `ring_nf`/`decide` after fixing a basis — no representation-theoretic
machinery needed.

Osculating walkers (**Prop. 3.14**): same shape,
```
R′₁₂(x,y) L′₁₃(x) L′₂₃(y) = L′₂₃(y) L′₁₃(x) R′₁₂(x,y)     (3.26)
R′(x,y) = [[1,0,0,0],[0,1−x/y,1,0],[0,1,0,0],[0,0,0,x/y]]    (3.27)
```
again nonsingular for generic x,y, proof omitted but same "straightforward computation" character.

A **third** YBE-type identity cross-links the two models (**Prop. 3.20**):
```
R″₁₂(x,y) L₁(x) L′₂(y) = L′₂(y) L₁(x) R″₁₂(x,y)            (3.36)
R″(x,y) = [[1+x/y,0,0,0],[0,1,x/y,0],[0,1,x/y,0],[0,0,0,0]]   (3.37)
```
R″ is **singular** (this is used in the proof of the H/E commutation functional identity below via a
W⊕W⊥ decomposition, not plain invertibility).

## (3) Transfer / monodromy matrix; A,B,C,D from walkers

Monodromy matrix (vicious model), **eq. (3.8)**:
```
T(x) = L₀ₙ(x)⋯L₀₂(x)L₀₁(x) = [[A(x),B(x)],[C(x),D(x)]] ∈ End(V(x)) ⊗ End(V^{⊗N})
```
Commutation relations from YBE (**eqs. (3.9)-(3.10)**), exactly BHKW's RTT relations:
```
A(x)A(y)=A(y)A(x),  D(x)D(y)=D(y)D(x),  B(x)B(y) = (y/x) B(y)B(x),  C(x)C(y) = (x/y) C(y)C(x)
xB(x)A(y) = xB(y)A(x) + (x−y)A(y)B(x)
yB(x)D(y) + (x−y)D(x)B(y) = yB(y)D(x)
```
Row-to-row transfer matrix of the vicious walker model on the cylinder is
```
H(x) = A(x) + qD(x),    H(x) = Tr₀ q^{σ⁺σ⁻}|₀ L₀ₙ(x)⋯L₀₁(x)      (3.21)-(3.22)
```
(q marks quasi-periodic winding = degree d of the associated cylindric/toric object; **q=0 is the
finite, non-cylindric case** — exactly what BHKW's Cor. 1.5 needs). Dually for osculating walkers,
```
E(x) = A′(x) + qD′(x) = Tr₀ q^{σ⁺σ⁻}|₀ L′₀ₙ(x)⋯L′₀₁(x)              (3.33)
```
A,B,C,D (resp. A′,B′,C′,D′) are expressed as explicit **noncommutative polynomials in "hopping
operators"** fᵢ := σ⁺ᵢ₊₁σ⁻ᵢ (i=1,…,N−1 finite; fₙ := qσ⁺₁σ⁻ₙ closes it into the **affine nil
Temperley–Lieb algebra**, relations uᵢ²=uᵢuᵢ₊₁uᵢ=uᵢ₊₁uᵢuᵢ₊₁=0, uᵢuⱼ=uⱼuᵢ for |i−j| mod N>1 — eq.
(3.14), Prop. 3.6):
```
A(x)  = (1+xf_{N−1})⋯(1+xf₁)                     (3.18)   — vicious:   horizontal strips
B(x)  = xA(x)σ₁⁺ ,  C(x) = σ_N⁻A(x) ,  D(x) = xσ_N⁻A(x)σ₁⁺
A′(x) = (1+xf₁)⋯(1+xf_{N−1})                     (3.29)   — osculating: vertical strips
```
This is the walker-model analogue of BHKW's transfer-matrix construction: **A(x) builds up a
horizontal strip of the Young diagram one box at a time** (vicious-walker rows), **A′(x) builds a
vertical strip** (osculating-walker columns) — the duality n↔k / transpose ↔ H↔E is **level-rank
duality**, Θ: V^{⊗N}→V^{⊗N} induced by complementing 01-words, with **Lemma 3.18**: Θ∘H_r = E_r∘Θ.

## (4) Partition function = Schur function: the derivation chain

Korff does **not** use the LGV (Lindström–Gessel–Viennot) non-intersecting-paths-to-determinant
argument directly to get the determinant/Jacobi–Trudi formula — the vicious-walker model IS an
instance of LGV paths (Fisher 1984), but the paper's actual route to Schur functions is via
**algebraic Bethe ansatz / vertex operators** (§4), which is algebraically equivalent but
structurally different from BHKW's determinant computation:

1. Combinatorial action of A,B,C,D on partition-indexed basis vectors |μ⟩, μ∈(n,k) (bijection
   partitions ↔ 01-words ↔ lattice paths, §2, eq. 2.2):
   - **Lemma 3.10** (horizontal strips): A(x)=ΣᵣxʳAᵣ; "Aᵣ act[s] on |μ⟩ by adding all possible
     horizontal r-strips to the Young diagram of μ... within the n×k bounding box."
   - **Lemma 3.11**: Bᵣ adds a horizontal (r−1)-strip then *removes the leftmost column*; Cᵣ adds a
     horizontal r-strip then *removes the top row*; Dᵣ adds a horizontal r-strip then subtracts a
     boundary N-ribbon (the cylindric/degree-d correction — **vanishes at q=0**, i.e. finite case).
   - **Lemma 3.13** (quasi-periodic/toric Pieri rule): Hᵣ|μ⟩ = Σ_{λ−μ=(r)} |λ⟩ + q·Σ_{λ[1]−μ=(r)} |λ⟩
     — **at q=0 this is literally the classical Pieri rule for hᵣ** (add a horizontal r-strip).
2. **Eq. (4.3)-(4.4)**, vertex-operator formula for Schur functions (this is the clean finite
   combinatorial target, see (5) below): with |0⟩,|N⟩ basis vectors of the 1-dim spaces V₀,V_N,
   ```
   B(x₁)⋯B(xₙ)|0⟩ = x^{δₙ} Σ_{λ∈(n,k)} s_λ(x) |λ⟩                          (4.3)
   C′(x₁)⋯C′(xₖ)|N⟩ = x^{ρₖ} Σ_{λ∈(n,k)} s_{λ′}(x) |λ⟩                     (4.4)
   ```
   where δₙ=(n,n−1,…,1), ρₖ=(k−1,…,1,0). Equivalently (**eq. 4.5**),
   ```
   s_λ(x₁,…,xₙ) = x^{−δ}⟨λ|B(x₁)⋯B(xₙ)|0⟩ = x^{−ρₙ}⟨λ′|C′(x₁)⋯C′(xₙ)|N⟩
   ```
   **Proof is graphical** (Claim 4.3, proved via a diagonal-line argument on Fig. 4.1): the vicious
   walker configurations contributing to ⟨λ|B(x₁)⋯B(xₙ)|0⟩ are shown to be in bijection with
   semistandard tableaux T of shape λ with weight x^{weight(T)}, by splitting the lattice along a
   diagonal and invoking the classical tableau sum formula s_λ(x)=Σ_{|T|=λ} x^T. **This diagonal
   bijection IS the closest thing in this paper to an LGV argument** — paths below the diagonal
   contribute a fixed monomial x₁ⁿx₂ⁿ⁻¹⋯xₙ, paths above it are read off as a tableau.
3. **§5**: the fully general (cylindric, degree-d) statement — lattice configurations Γ_{ν/d/μ} of
   the vicious (resp. Γ′ of osculating) walker model are in **bijection with toric skew tableaux**
   of shape ν/d/μ (**Prop. 5.8**), proved by exhibiting each toric tableau as a *sequence of
   cylindric-loop horizontal strips* (**Lemma 5.9**) — i.e. iterating the Pieri-rule combinatorics
   of Lemma 3.10 one row at a time; "the proof follows along very similar lines as in the case of
   ordinary tableaux... we omit it." At d=0 this is exactly: ordinary skew tableau = sequence of
   horizontal strips (classical, e.g. Macdonald/Stanley).
4. Path-counting identity (**eq. 5.5**): ⟨ν|H(x₁)⋯H(xₙ)|μ⟩ = Σ_{𝒞∈Γ_{ν,μ}} ∏wt(v_{i,j}) — the
   transfer-matrix product literally equals the lattice partition function by construction
   (telescoping the row-to-row transfer matrix).
5. **Theorem 1.2 / eq. (1.8)-(1.9)**: (Hⁿ)_{ν,μ} = Σ_{d,λ} K_{ν/d/μ,λ} = Σ_{d,λ} C^{ν,d}_{λμ}
   ∏_{s∈λ}(n+c(s))/h(s) — walker-count = quantum Kostka number = (hook-content formula) ×
   Gromov–Witten coefficient. **At q=0 (d=0 term only)** this collapses to the purely finite
   statement: *vicious-walker-count on the plain n×N lattice = ordinary Kostka number* K_{ν/μ,λ}.

## (5) Cleanest finite/combinatorial lemma — direct Lean target

**Best single target — Lemma 3.10 (horizontal strips)**, finite, no q, pure combinatorics on
partitions-as-01-words:

> Let μ∈(n,k), A(x) = Σ_{r≥0} xʳ Aᵣ with Aᵣ = Σ_{α⊢r} f_{N−1}^{α_{N−1}}⋯f₁^{α₁} (sum over
> compositions). Then Aᵣ|μ⟩ = Σ_{λ−μ=(r)} |λ⟩, the sum over all λ obtained from μ by adding a
> horizontal strip of size r that still fits in the n×k bounding box.

Its proof (p.13, directly after the lemma statement) is a **short, fully finite combinatorial
argument** about 01-words: "either fᵢ|μ⟩=|λ⟩ where λ is obtained by adding a box in the (i−n)-th
diagonal of the Young diagram of μ, or, if this is not possible, fᵢ|μ⟩=0. Consider now a
consecutive string f_{i+r′}⋯f_{i+1}fᵢ|μ⟩=|λ⟩ with r′≤r; suppose wᵢ(μ)=1, wⱼ(μ)=0 for i<j≤i+r′;
otherwise the action is trivial..." — this is exactly the sort of case-bash on finite 01-strings
that formalizes cleanly as a `List Bool`/`Fin N → Bool` induction, no analysis, no infinite
alphabets. **This — plus eq. (4.3)/(4.5), the graphical tableau bijection — is the pair of lemmas
most directly transplantable to a Lean proof of (a special case of) BHKW Cor. 1.5.**

Second candidate: **eqs. (3.9)-(3.10)**, the RTT commutation relations, are themselves finite
polynomial identities in noncommuting matrix entries over ℂ[x,y] (derivable from YBE by direct
expansion) — good unit-test-style lemmas once R, L are formalized as 4×4 matrices.

## (6) Lattice/boundary conventions; walker-path ↔ partition encoding

- Lattice 𝕃 = {⟨i,j⟩ : 0≤i≤n+1, 0≤j≤N+1}, rows i=1..n carry the vicious walkers, N=n+k columns.
  Osculating walkers live on the **transposed** k×N lattice 𝕃′ (rows ↔ columns swapped relative to
  vicious walkers) — reflecting level-rank duality n↔k.
- Partition ↔ 01-word bijection (n,k) → Wₙ (**eq. 2.2**): λ ↦ w(λ) = 0⋯010⋯010⋯0 with 1-letter
  positions ℓᵢ(λ) = λ_{n+1−i} + i (1≤ℓ₁<⋯<ℓₙ≤N), **periodic**: ℓ_{i+n}(λ)=ℓᵢ(λ)+N. Graphically: "go
  one box right for each letter 0 and one box up for each letter 1" traces the Young-diagram
  boundary in the n×k rectangle (Fig. 2.1). Start/end walker positions are read directly off the
  01-word's 1-letter positions ℓ₁(μ),…,ℓₙ(μ) (left edge) and ℓ₁(ν),…,ℓₙ(ν) (right edge) — "fixing
  start and end positions of the walkers in terms of partitions μ,ν∈(n,k) and identifying the left
  with the right lattice edge" is literally gluing the strip into a cylinder (§1.3).
- Weight λ of a toric tableau = number of horizontal path edges in each lattice row (i.e. each
  walker's horizontal-step count per row = tableau row-weight).
- Degree d = number of walkers crossing the boundary when gluing strip→cylinder = number of
  "outer" horizontal edges carrying weight q (eq. 3.21's Tr₀ q^{σ⁺σ⁻}). **d=0 ⇔ no boundary
  crossings ⇔ the finite, non-cylindric case** — this is the regime relevant to BHKW.
- Rotation operator Rot (eq. 2.5-2.6) and complement/conjugate maps ∨, ′, # (eq. 2.4) are cylindric
  bookkeeping, **not needed for the finite case**.

## (7) Convention mismatches vs. BHKW

- **Number of weight parameters.** BHKW's model is genuinely **two-parameter per row**
  (ωᵢ: 1,1,bᵢ,aᵢ,aᵢ+bᵢ,1 — six vertices, free-fermion point) producing the two-alphabet skew Schur
  s_{λ/μ}(a|b) and generating function ∏(1+zbᵢ)/(1−zaᵢ). Korff's **finite** vicious/osculating
  models here are genuinely **five-vertex, one parameter xᵢ per row** (3.4)/(3.25) — the sixth,
  "osculating/crossing" configuration either has weight 0 (vicious) or weight xᵢ (osculating, same
  xᵢ as the other weighted vertex, not an independent second parameter). Consequently Korff's bare
  partition function is the **single-alphabet** Schur polynomial s_λ(x), not a skew s_{λ/μ}(a|b)
  with independent a,b. The skew/two-alphabet structure only re-enters indirectly via the A,B,C,D
  raising/lowering operators acting on a left/right boundary partition pair (μ,ν) — i.e. BHKW's
  a|b two-alphabet generating function has **no literal counterpart** in this paper's finite
  5-vertex weights; it would need to be reconstructed by composing B-type (row with parameter aᵢ)
  and C-type or dual operators (row with parameter bᵢ), which Korff does not spell out explicitly
  for the finite case (he only does it with a single alphabet, §4).
- **Vertex numbering/orientation.** Korff reads edges "NW to SE... clockwise starting from the W
  edge" (§3.2) and places the spectral parameter on vertex weights as xᵢ (row-dependent, not
  column-dependent) — check against BHKW's row/column convention before reusing L-matrices
  verbatim.
- **R-matrix normalization.** Korff's R(x,y) (3.6) has a bare "1" in the (1,1) and other diagonal
  slots with ratio y/x elsewhere — compare entrywise against BHKW's R-matrix before assuming direct
  equality; the *shape* (YBE solvability, same 4×4 sparsity pattern) matches the free-fermion
  6-vertex family but exact normalization/parametrization may differ (BHKW likely uses (a/b)-ratios
  rather than this paper's bare x,y row-labels, since Korff only needs one parameter per row here).
- **"Vicious" terminology**: Korff's "vicious walkers" = Fisher's non-touching lattice paths
  (classical LGV setting); be aware BHKW's paper (per your framing) uses "asymmetric six-vertex at
  the free-fermion point" terminology, not vicious-walker language — the connection to Fisher/Brak
  is implicit, not an explicit citation target inside 1204.4109's finite sections (Brak's osculating
  model is cited, footnote p.8, as a *different*, six-vertex model with one additional allowed
  vertex — "we therefore adopt his nomenclature" but not his weights).
- **Degree-d / q grading**: Korff's q keeps track of GW degree (cylindric winding); BHKW's finite
  result presumably has no q at all. Setting q=0 throughout is the correct and sufficient
  specialization to strip Korff's results down to the finite case.

## Relevance rating

| Item | Rating | Reason |
|---|---|---|
| (1) Boltzmann weights | **MEDIUM** | Right vertex-model *shape* (5-vertex, YBE-solvable) but single-parameter, not BHKW's two-parameter (a,b) free-fermion weights — needs translation, not direct reuse. |
| (2) R-matrix/YBE + proof method | **HIGH** | Confirms YBE is proved by brute entrywise matrix computation ("straightforward computation") — directly tells you the Lean proof of YBE should be a `decide`/`ring` case-bash on 4×4 (resp. induced 16×16) matrices, not a structural argument. |
| (3) Transfer/monodromy/A,B,C,D | **HIGH** | Same RTT algebra shape as BHKW (A,B,C,D from monodromy, commutation relations derived from YBE) — a second independent source confirming this is the standard integrable-system scaffolding to formalize. |
| (4) Partition function → Schur chain | **MEDIUM** | Uses algebraic/vertex-operator Bethe ansatz, not LGV-determinant, to reach Schur functions — a genuinely different (harder to formalize, more machinery) route than BHKW's direct Jacobi–Trudi computation; useful as a cross-check / alternative proof strategy, not a template to transcribe. |
| (5) Single clean finite lemma | **HIGH** | Lemma 3.10 + its proof (finite 01-word case-bash) and eq. (4.3)/(4.5) + Claim 4.3's diagonal-bijection proof are concretely Lean-sized targets, fully finite, no cylindric correction needed. |
| (6) Lattice/partition conventions | **HIGH** | Precise, reusable 01-word ↔ partition ↔ lattice-path dictionary (eq. 2.2) — needed regardless of which paper's weight conventions you adopt. |
| (7) Convention mismatches | **HIGH** (as a warning) | The single- vs two-alphabet mismatch is the single most important gotcha: do not lift Korff's L-matrix/weights directly expecting BHKW's a,b generating function to fall out; the two-parameter structure must come from elsewhere (composing dual operator families) or from BHKW directly. |

**Overall**: this paper is a *good secondary source* for (a) confirming the brute-force
case-check nature of the YBE proof, (b) the finite partition↔01-word bijection, and (c) one clean,
fully-finite Pieri/horizontal-strip lemma (3.10) with a short combinatorial proof — but its own path
to Schur functions goes through algebraic Bethe ansatz / vertex operators rather than BHKW's direct
Jacobi–Trudi determinant, and its finite weights are one-parameter, not BHKW's two-parameter (a,b)
family. Treat it as confirmation/cross-reference material, not a source to transcribe wholesale.
