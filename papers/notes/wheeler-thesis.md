# Notes: Wheeler, "Free fermions in classical and quantum integrable models" (PhD thesis, 1110.6703)

Target: Lean formalization of BHKW Cor. 1.5 — finite asymmetric free-fermion six-vertex
Z_{λ/μ}(a|b) = s_{λ/μ}(a|b) = det(h_{λᵢ−μⱼ−i+j}(a|b)), via R-matrix/YBE ⇒ commuting transfer
matrices ⇒ Izergin-Korepin-type determinant.

Scope read: Ch.2 (generic QISM — R/L-matrix, YBE, monodromy, transfer matrix, algebraic Bethe
ansatz), Ch.5 (XXZ domain-wall partition function, Izergin determinant, Jacobi–Trudi link),
Ch.6.1–6.2 (free-fermion point of six-vertex; trigonometric Felderhof model = asymmetric
six-vertex with external fields p,q), Ch.1.1.9/1.3.4 and Ch.3.2.8/3.3 (Schur polynomials,
Jacobi–Trudi via fermions, skew Schur recursion). Skipped: Bethe-ansatz eigenvector/scalar-product
machinery for XXZ/q-boson/i-boson not needed for the partition-function result, BKP/plane-partition
material (Ch.1.4–1.7, Ch.3.3–3.8, Ch.4), elliptic/dynamical YBE (Ch.6.3–6.4).

---

## (1) Free-fermion six-vertex weights, parametrization, relation to BHKW

**HIGH.** Two distinct routes to "free fermion six-vertex" in the thesis — both relevant.

- **Route A (γ = πi/2 limit of XXZ six-vertex, §6.1.1).** Standard six-vertex R-matrix (5.1.21)
  specializes at crossing parameter γ = πi/2 (anisotropy Δ = 0) to
  ```
  R(u,v) = diag-block [⟨u−v⟩, [u−v], ⟨0⟩; ⟨0⟩, [u−v], ⟨u−v⟩]   (eq. 6.1.2)
  ```
  with `[u] = 2 sinh u`, `⟨u⟩ = 2i cosh u`, `[u+πi/2] = ⟨u⟩`. Hamiltonian reduces to the XX0
  model (eq. 6.1.1) — only σˣσˣ + σʸσʸ terms, i.e. the free-fermion (hopping) Hamiltonian.

- **Route B (trigonometric Felderhof model, §6.2.1, free fermion point at p=q=πi/4).** This is
  the structurally closer match to BHKW: an *inhomogeneous/asymmetric* six-vertex R-matrix
  carrying per-line **external field** parameters (p,q) in addition to rapidities (u,v):
  ```
  a±(u,p,v,q) = [±(u−v) + p+q]
  b±(u,p,v,q) = [u−v ± (q−p)]
  c±(u,p,v,q) = [2p]^{1/2}[2q]^{1/2}        (eqs. 6.2.2–6.2.4)
  ```
  "We recover the free fermion point of the six-vertex model by setting p = q = πi/4." This
  per-line-parameter structure (one external field attached to each horizontal AND vertical
  line) is exactly the shape of BHKW's per-spectral-parameter weights ωᵢ(aᵢ,bᵢ) — i.e. Felderhof's
  (u,p) ↔ BHKW's single spectral parameter aᵢ (or bⱼ) carries both a rapidity and a "field".

**Relation to BHKW's weights ω1=ω3=ω6=1, ω2=bᵢ, ω4=aᵢ, ω5=aᵢ+bᵢ:** Wheeler's parametrization is
multiplicative/trigonometric (sinh-based) and BHKW's is additive/rational — this is the single
most important convention mismatch (see §7). The free-fermion *condition* itself, however, is
parametrization-independent: it is the statement that the weights satisfy
`ω1ω3 = ω4ω5 − ω2·(cross term)` / equivalently a1·a2 + a5·a6 = a3·a4 for the 8 general weights,
which degenerates to the rational identity **ω1ω3 + ω4ω5 = ω2ω6 + (linear cross term)** that in
BHKW's free-fermion weights reduces to a trivial identity in a,b. Wheeler never writes the
general 8-weight free-fermion condition explicitly (he jumps straight to γ=πi/2 or p=q=πi/4
specializations) — so this thesis does **not** give a clean algebraic "free-fermion condition"
lemma to port; BHKW's own definition (likely their eq. 2.x) is the better anchor.

## (2) R-matrix / Yang–Baxter: exact statement, cleanest proof, crux Lean lemma

**HIGH — this is the best material in the thesis for Lean.**

General statement (§2.2.1, independent of model): R-matrix is a 4×4 matrix on `Vₐ⊗V_b` with the
six-vertex sparsity pattern
```
R(u,v) = diag(a₊, [[b₊,c₊],[c₋,b₋]], a₋)       (eq. 2.2.1)
```
and YBE
```
R_{ab}(u,v) R_{ac}(u,w) R_{bc}(v,w) = R_{bc}(v,w) R_{ac}(u,w) R_{ab}(u,v)     (eq. 2.2.2)
```
on `Vₐ⊗V_b⊗V_c`, for **all** rapidities u,v,w — an identity in `End(Vₐ⊗V_b⊗V_c)` ≅ 8×8 matrices.
In component form (eq. 2.2.3) it is 2⁶ = 64 scalar equations (reduces to a handful nonzero), one
of which (Example 1, eq. 2.2.4–2.2.5) is spelled out as a genuine scalar polynomial identity in
a±,b±,c±:
```
c₋(u,v)c₊(u,w)b₋(v,w) + b₋(u,v)a₋(u,w)c₊(v,w) = c₊(v,w)b₋(u,w)a₋(u,v)
```

**Felderhof's YBE (§6.2.1, eq. 6.2.5) is proved "by direct computation"** — no further structure
is offered; it is literally checking the finitely-many nonvanishing component equations by
substituting the explicit a±,b±,c± formulas and using trig identities for `[·]`. This is exactly
the shape a Lean proof would take: `decide`/`ring`/`field_simp` after substitution, NOT an
inductive or representation-theoretic argument. **Crux Lean lemma to port:** state the sparse
4×4 R-matrix, state YBE as the 8×8 matrix identity, reduce automatically to the ~6 independent
scalar polynomial identities (per Example 1's pattern), and discharge each via `ring`/`nlinarith`
after substituting the BHKW weight formulas. There is no "clever" proof to transcribe — the value
of this section is the precise *statement* and the confirmation that brute scalar verification is
the standard (and only) approach in the literature too.

## (3) Monodromy/transfer matrix, commutation, free-fermion structure

**HIGH.**

- **L-matrix & local intertwining (§2.2.3, eq. 2.2.6–2.2.7):** `Lₐₘ(u)` 2×2 matrix with entries in
  the local algebra `A_m`; `R_{ab}(u,v) Lₐₘ(u) L_{bm}(v) = L_{bm}(v) Lₐₘ(u) R_{ab}(u,v)`.
- **Monodromy matrix (§2.2.5, eq. 2.2.15–2.2.16):** `T_a(u) = L_{aM}(u)···L_{a1}(u) = [[A(u),B(u)],[C(u),D(u)]]`,
  satisfying the **global intertwining equation**
  ```
  R_{ab}(u,v) T_a(u) T_b(v) = T_b(v) T_a(u) R_{ab}(u,v)      (Lemma 1, eq. 2.2.17)
  ```
  **Proof is a clean induction/telescoping over the M lattice sites**, repeatedly applying the
  local intertwining relation (eq. 2.2.18–2.2.19) — genuinely the cleanest, most Lean-friendly
  proof in the whole thesis: `Rab Ta Tb = Rab (∏ Lam)(∏ Lbm) = (∏ commute pairwise via local
  relation) = Tb Ta Rab`. This is a textbook induction on a finite product and is **the single
  best target for a direct Lean lemma** (see §5).
- **Transfer matrix & commutativity (§2.2.7, Lemma 3, eq. 2.2.32–2.2.34):**
  `t(u) = tr_a T_a(u) = A(u)+D(u)`, and `[t(u),t(v)] = 0` for all u,v — proved by taking
  `tr_a tr_b` of the global intertwining equation and using cyclicity of trace plus
  `R_{ab}⁻¹(u,v) R_{ab}(u,v) = 1`. Also a short, clean, fully algebraic proof — second-best
  Lean target.
- No Wick/Pfaffian/determinant structure is derived *at the level of the transfer matrix itself*
  in this thesis; the determinant structure comes later, purely from Izergin's recursive
  characterization of the domain-wall partition function (§5.2.4) plus Jacobi–Trudi, not from
  any free-fermion operator identity on T(u). So "transfer matrix commuting ⇒ Jacobi–Trudi" in
  BHKW's own argument is NOT literally mirrored here — Wheeler's route to the determinant is
  via four *characterizing conditions* (vanishing/recursion/degree/normalization) uniquely
  pinning down Z_N, which Izergin's determinant formula is then checked to satisfy. This is the
  "Izergin-Korepin method," and it is the actual proof technique to port, not a free-fermion
  Wick-theorem argument.

## (4) Partition functions → determinants / Schur functions: lemma chain

**HIGH.**

Chain (§5.2, specialized at free-fermion point in §6.1.2):

1. **Definition.** `Z_N({v}_N,{w}_N) = ⟨⇓_N| ∏ᵢ B(vᵢ,{w}_N) |⇑_N⟩` (eq. 5.2.1) — B-operators
   commute, so order is immaterial.
2. **Korepin/Izergin characterizing conditions** (§5.2.3, Lemma 5, stated but not fully quoted
   above — four conditions: symmetry in {w}, polynomial degree bound, a one-variable recursion
   setting `v_N = w_N − γ`, and the N=1 base case `Z_1 = [γ]`).
3. **Izergin's determinant (Lemma 7, eq. 5.2.15):**
   ```
   Z̆_N({v}_N,{w}_N) = ( ∏ᵢⱼ [vᵢ−wⱼ+γ][vᵢ−wⱼ] / ∏_{i<j}[vᵢ−vⱼ][wⱼ−wᵢ] ) · det( [γ]/([vᵢ−wⱼ+γ][vᵢ−wⱼ]) )_{1≤i,j≤N}
   ```
   proved to satisfy the four Korepin conditions — **this is the Izergin–Korepin theorem**,
   proof by induction on N via the recursion (eq. 5.2.16–5.2.17), expanding the determinant
   along its last row.
4. **Rescale/change of variables (eq. 5.2.18–5.2.19)** turns the trig function `Z_N` into a
   genuine rational/polynomial `Z'_N(y,z)`, expressed as a Cauchy-type determinant
   `det((1+qyᵢzₖ)(1+yᵢzₖ))_{k≠j} / ∏(yᵢ−yⱼ)(zⱼ−zᵢ)`.
5. **Elementary symmetric function expansion (eq. 5.2.20–5.2.21)** writes each matrix entry as
   `Σₖ yᵢᵏ⁻¹ e_{k-1}({qẑⱼ}∪{ẑⱼ})`.
6. **Cauchy–Binet identity (Lemma 8, eq. 5.2.22)** converts the resulting sum-of-products
   determinant into a sum over strict partitions of a *product of two determinants*
   `det(yᵢ^{kⱼ-1}) · det(e_{kᵢ-1})`.
7. **Jacobi–Trudi identity (eq. 3.3.14):**
   ```
   s_μ{x} = det( h_{μᵢ-i+j}{x} )_{1≤i,j≤N} = det( xᵢ^{μⱼ-j+N} )_{1≤i,j≤N} / ∏_{i<j}(xᵢ-xⱼ)
   ```
   i.e. the ratio-of-alternants ("bialternant") form IS the Jacobi–Trudi determinant — this
   identifies the Vandermonde-quotient determinant from step 6 as a genuine Schur polynomial
   `s_μ{y}`.
8. **Result (eq. 5.2.25, 6.1.6):** `Z'_N = Σ_{μ⊆[N,N-1]} s_μ{y}·ζ_μ({z},q)` — a sum over Schur
   polynomials — and at the free-fermion point this collapses further to the fully factorized
   `Z_N|_{γ=πi/2} = ⟨0⟩^N ∏_{j<k}⟨vⱼ-vₖ⟩⟨wₖ-wⱼ⟩` (eq. 6.1.6), i.e. no genuine Jacobi–Trudi
   determinant survives in the single-domain-wall-function free-fermion case — the Schur/
   determinant content appears generically (general six-vertex) and *simplifies away* at the
   free-fermion point for Z_N itself. (BHKW's result keeps the Jacobi–Trudi determinant because
   they study the *skew* partition function Z_{λ/μ}, a richer object than the plain domain-wall
   Z_N — closer to Wheeler's scalar-product/Bethe-eigenvector material, §5.3–5.4, which does
   retain non-trivial Jacobi–Trudi-type determinants but was only lightly reviewed here since it
   targets XXZ, not six-vertex directly.)

**Caveat for the formalizer:** this chain proves `Z_N = s_μ` (ordinary, one-alphabet Schur
polynomial) for a *sum* over fixed-size partitions, not BHKW's direct skew two-alphabet
`s_{λ/μ}(a|b)` identity. The route from six-vertex partition function to a *single* skew Schur
function with weight ω5=a+b (free-fermion, asymmetric, two-parameter per site) is BHKW's own
contribution and is not reproduced step-by-step in this thesis. Wheeler's Jacobi–Trudi/Cauchy–
Binet technology (steps 6–7 above) is nonetheless the correct general-purpose toolkit.

## (5) Cleanest finite/combinatorial lemma — direct Lean target

**Recommendation: the global intertwining equation + its proof (Lemma 1, §2.2.5, eq. 2.2.15–2.2.19).**

```
Statement:  R_{ab}(u,v) T_a(u) T_b(v) = T_b(v) T_a(u) R_{ab}(u,v)
            where T_a(u) = L_{aM}(u)···L_{a1}(u)  (ordered product over M sites)

Proof:      R_{ab}(u,v) (∏_m L_{am}(u))(∏_m L_{bm}(v))
          = R_{ab}(u,v) ∏_m (L_{am}(u) L_{bm}(v))      [L's at different sites commute]
          = ∏_m (L_{bm}(v) L_{am}(u)) R_{ab}(u,v)       [apply local intertwining M times]
          = T_b(v) T_a(u) R_{ab}(u,v)
```
This is a clean finite induction on the number of lattice sites M, entirely combinatorial/
algebraic (no analysis, no limits, no special functions beyond whatever a±,b±,c± are
instantiated to), and is EXACTLY the step BHKW need to get commuting transfer matrices
`[t(u),t(v)]=0` (which then follow in 3 more lines via trace, Lemma 3 §2.2.7). This is the
natural first Lean theorem: state L-matrices/R-matrix as matrices over a commutative ring
(or over polynomial ring in a,b), state the local intertwining hypothesis, derive the global
one by `Finset.prod` induction, then derive `[t(u),t(v)]=0` by trace + cyclicity.

Second-best target: Izergin's recursion proof (Lemma 7, §5.2.4) — four conditions
(symmetry/degree/recursion/base case) uniquely characterizing a function, then the determinant
checked against them — this is the general Izergin–Korepin uniqueness-by-recursion argument and
is likely closer to what BHKW actually invoke for the skew case, but it is heavier (needs the
degree-counting and the cofactor/Laplace-expansion argument, eq. 5.2.16) than the transfer-matrix
commutation lemma.

## (6) Lattice/boundary conventions; state encoding

**MEDIUM.**

- Space of states `V = V_1⊗···⊗V_M` (one `Cⁿ` per site), dual `V*`; vacuum `|0⟩ = |0⟩₁⊗···⊗|0⟩_M`
  (bosonic models) or spin-up `|⇑⟩ = |↑⟩₁⊗···⊗|↑⟩_M` (fermionic models) — §2.1, §2.2.5 Lemma 2.
- Domain-wall boundary conditions (§5.2.1–5.2.2, Fig. 5.3): top row = all-up `|⇑_N⟩`, bottom row
  = all-down dual `⟨⇓_N|`, N×N lattice, each row = one `B(vᵢ,{w}_N)` operator acting on the
  columns indexed by `{w}_N`. This exactly matches BHKW's finite N×n rectangular lattice with
  fixed boundary (asymmetric six-vertex, domain wall b.c.) — same picture, same algebraic
  encoding (`Z_N = ⟨boundary| ∏ B(spectral params) |boundary⟩`).
- Graphical calculus (Fig. 2.1–2.6): arrows carry values ±1; incoming/outgoing per line relative
  to a chosen orientation; vertex = intersection of horizontal (rapidity u) and vertical
  (rapidity v) lines. R-matrix entry `R^{i2 j2}_{i1 j1}(u,v)` ↔ vertex with horizontal line-values
  (i1,j1), vertical line-values (i2,j2). This is the standard six-vertex graphical convention —
  useful for writing Lean docstrings/diagrams but not for the proof itself.
- Partitions encoded via "admissible basis vectors ↔ interlacing partitions" (§3.2.1–3.2.4, Fig.
  3.1–3.3) for the phase-model/plane-partition material — **not needed** for the six-vertex
  Jacobi–Trudi route; this is Maya-diagram-style bookkeeping specific to the boson models, not
  used in the Ch.2/Ch.5/Ch.6 chain that matters for BHKW.

## (7) Convention mismatches vs BHKW

**HIGH — flag before porting any formula.**

- **Trigonometric vs rational weights.** Wheeler's entire framework (Ch.5–6) uses
  `[u]=2sinh u`, `⟨u⟩=2i cosh u` — multiplicative/trigonometric six-vertex (XXZ-type). BHKW's
  stated weights `ω1=ω3=ω6=1, ω2=bᵢ, ω4=aᵢ, ω5=aᵢ+bᵢ` are **additive/rational** (free-fermion
  point of the *inhomogeneous rational* six-vertex, closer to the XX0/γ=πi/2 degenerate limit
  taken to its rational-parameter extreme, not the general trigonometric Felderhof model). Any
  formula copied from §6.2 (Felderhof) needs re-derivation in the rational limit, not direct
  substitution — the rational free-fermion six-vertex is best read off §6.1 after noting
  `[u]→u`, `⟨u⟩→1` type degenerations are NOT literally stated by Wheeler; he stays trigonometric
  throughout. Treat Ch.6 as a structural template (shape of YBE proof, shape of Izergin
  determinant), not a source of literal formulas.
- **Ordering/orientation of the monodromy product.** Wheeler flags this himself (footnote 2,
  p.91): Ch.2 defines `T_a(u) = L_{aM}(u)···L_{a1}(u)` (site M first) while Ch.5 uses the reverse
  ordering `T_a(u) = L_{a1}(u)···L_{aM}(u)`. BHKW's own convention must be checked against both
  before fixing a Lean definition — the global intertwining proof goes through identically either
  way, but B/C-operator left-right conventions in domain-wall formulas (which column vs row
  product) will flip.
- **Two-parameter-per-site vs one-parameter-per-site.** BHKW's weights are indexed by a single
  spectral parameter pair `(aᵢ,bᵢ)` per row *and* per column (n rows with aᵢ, n columns with bⱼ)
  — structurally this is Felderhof's `(u,p)` pattern (§6.2: rapidity + external field per line),
  NOT the plain XXZ R-matrix (§5.1, rapidity only). Confirms Felderhof (§6.2.1) is the right
  structural template for the R-matrix/YBE statement, even though the trig parametrization itself
  must be discarded (previous bullet).
- **h_n generating function sign/normalization.** BHKW's `∏ᵢ(1+zbᵢ)/(1−zaᵢ) = Σ zⁿ hₙ(a|b)` is a
  rational-function two-alphabet generating function. Wheeler's elementary/complete symmetric
  function conventions (eq. 5.2.20, `e_m{x} = Coeff_{z^m}[∏(1+xᵢz)]`) are single-alphabet and
  only elementary (not complete) symmetric functions are defined explicitly in the excerpted
  material — the `h_n(a|b)` two-alphabet generating function used by BHKW is not literally present
  in this thesis; it must be taken from the symmetric-function literature (e.g. Macdonald) or
  BHKW's own §2, not from Wheeler.

---

## Summary verdict

Chapters 2 and 5 (general QISM formalism + XXZ domain-wall partition function) are HIGH value:
they give the cleanest available statements and proofs of (a) global intertwining from local
intertwining via finite induction over sites [**best Lean target**], (b) transfer-matrix
commutativity from global intertwining via trace+cyclicity, and (c) the Izergin–Korepin
determinant-by-recursion method, plus the explicit Jacobi–Trudi bialternant identity and the
Cauchy–Binet lemma needed to connect a partition-function determinant to a Schur polynomial.
Chapter 6 (free-fermion six-vertex / trigonometric Felderhof) is HIGH for *structural* confirmation
(asymmetric six-vertex with external fields IS the right shape, YBE proved "by direct computation"
= brute scalar verification, exactly what a Lean proof should also do) but LOW-MEDIUM for literal
formula reuse, since Wheeler's parametrization is trigonometric while BHKW's is rational/additive.
The single biggest gap: Wheeler never proves a *skew*, two-alphabet Jacobi–Trudi/Schur identity for
a six-vertex partition function — his Schur-function results are for ordinary (non-skew) `s_μ{x}`
sums over fixed partitions. BHKW's skew generalization with `h_n(a|b)` is their own novel
contribution and must be sourced from their paper directly, using Wheeler only for the
intertwining/commutation/Izergin-recursion machinery.
