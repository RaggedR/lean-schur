# Naprienko, "Free Fermionic Schur Functions" (arXiv:2301.12110v3)

Target: extract content useful for formalizing BHKW Cor 1.5 (Z_{λ/μ} = s_{λ/μ}(a|b), Jacobi–Trudi det, free-fermionic six-vertex). This paper is a clean, modern, self-contained algebraic treatment: six-vertex model → row transfer operators → *refined* YBE → Jacobi–Trudi via LGV lemma. No infinite limits needed for the finite BHKW statement — Sections 3, 5.1–5.2 and Appendix A are the relevant core; Section 4 (infinite model) and the Cauchy identity (5.3) are extra generality BHKW doesn't need.

---

## (1) Free-fermionic Boltzmann weights; parametrization; relation to BHKW

Six vertex types a₁,a₂,b₁,b₂,c₁,c₂ (Baxter's naming, Fig. 2). Weights depend on **row** parameters (x,y) and **column** parameters (a,b) — note: TWO spectral parameters per row AND per column (this is the key structural difference from a 1-parameter-per-line model):

  a₁(x,y;a,b) = 1 − bx,  b₁(x,y;a,b) = 1 + by,  c₁(x,y;a,b) = 1 − ab,
  a₂(x,y;a,b) = y + a,   b₂(x,y;a,b) = x − a,   c₂(x,y;a,b) = x + y.    (eq 3.1)

Free-fermion condition (eq 3.2): **a₁a₂ + b₁b₂ = c₁c₂** for all vertices, checked directly (eq 3.3):
  (1−bx)(y+a) + (1+by)(x−a) = (1−ab)(x+y).

Relation to BHKW's weights (ω1=ω3=ω6=1, ω2=bᵢ, ω4=aᵢ, ω5=aᵢ+bᵢ): BHKW's model has only ONE spectral parameter per row (aᵢ, bᵢ are the per-row/column rapidities-plus-shift, not independent x,y AND a,b). Naprienko's model with **column parameters set to zero, or with the second row-parameter y eliminated**, degenerates to BHKW's single-parameter weights — this is exactly Theorem 5.7 degeneration (2): "s_{λ/μ;0,0}(x/y) = s_{λ/μ}(x/y): supersymmetric Schur functions" and more relevantly case (1): a=0,b=0 gives classical Schur functions s_{λ/μ}(x). **Relevance: HIGH** — confirms Naprienko's model is a strict two-parameter (two sequences a,b) generalization of exactly the free-fermionic weight structure BHKW use; setting a=b=0 recovers the BHKW weight pattern (c₂=x+y=ω5, a₂=y=ω2-analog, b₂=x=ω4-analog, a₁=b₁=c₁=1=ω1=ω3=ω6). This is the precise dictionary to port BHKW's R-matrix/weights into this paper's notation (or vice versa) for Lean definitions.

## (2) R-matrix and Yang–Baxter: exact statement, proof method, crux lemma

Three R-operators on V(x₁,y₁)⊗V(x₂,y₂) (2-dim spaces per row), **not acting on column space** — this is the refinement:

  R¹(x₁,y₁;x₂,y₂): V(x₁,y₁)⊗V(x₂,y₂) → V(x₂,y₁)⊗V(x₁,y₂)
  R²(x₁,y₁;x₂,y₂): V(x₁,y₁)⊗V(x₂,y₂) → V(x₁,y₂)⊗V(x₂,y₁)
  R(x₁,y₁;x₂,y₂):  V(x₁,y₁)⊗V(x₂,y₂) → V(x₂,y₂)⊗V(x₂,y₁)   [swaps BOTH params at once — classical YBE object]

Explicit 4×4 matrices given (p.12) in basis e₀⊗e₀,e₀⊗e₁,e₁⊗e₀,e₁⊗e₁. Key **factorization** (crux structural fact, generalizes WZJ18 §4.7):

  R(x₁,y₁;x₂,y₂) = (x₂+y₂)⁻¹ R¹(x₁,y₂;x₂,y₁) R²(x₁,y₁;x₂,y₂).

**Theorem 3.2 (refined Yang–Baxter equations)** — three RRR=RRR relations on V(x₁,y₁)⊗V(x₂,y₂)⊗V(x₃,y₃):
  R¹(x₁,y₁;x₂,y₂) R¹(x₁,y₁;x₃,y₃) R²(x₂,y₂;x₃,y₃) = R²(x₂,y₂;x₃,y₃) R¹(x₁,y₂;x₃,y₃) R¹(x₁,y₁;x₂,y₂),
  R²(x₁,y₁;x₂,y₂) R¹(x₁,y₁;x₃,y₃) R²(x₂,y₂;x₃,y₃) = R(x₁,y₂;x₃,y₃) R²(x₁,y₁;x₃,y₃) R²(x₁,y₁;x₂,y₂),
  R(x₁,y₁;x₂,y₂)  R(x₁,y₁;x₃,y₃)  R(x₂,y₂;x₃,y₃)  = R(x₂,y₂;x₃,y₃) R(x₁,y₁;x₃,y₃) R(x₁,y₁;x₂,y₂).

**Proof method: brute-force direct computation** ("direct computation and comparison of entries of two 8×8 matrices"; "the equation for R² and R² imply the equation for R thanks to the factorization"). I.e. NOT a railroad/graphical argument in the main text — purely algebraic polynomial-identity verification in x₁,y₁,x₂,y₂,x₃,y₃. **This is exactly the shape of lemma a `decide`/`ring`/`polyrith`-style tactic could discharge in Lean**: finitely many 8×8 (or 4×4) matrix entries, each a polynomial identity in 6 free variables, no case splits beyond matching entries. Crux Lean lemma target: state R¹,R²,R as explicit `Matrix (Fin 4) (Fin 4) F` (or `Fin 2 × Fin 2`-indexed) and prove the three matrix equations by `ext i j; ring` after `Matrix.mul_apply` expansion — this is the single most mechanizable high-value lemma in the whole paper for a first Lean milestone.

Also useful: **Prop 3.3** gives explicit inverses (R¹R¹ = (x₁+y₁)(x₂+y₁)·Id, etc.) — good sanity/regression lemmas to also discharge by `ring`, and useful if the Lean development wants invertibility of R.

**Remark 3.5**: R¹,R² simplify to R¹ = (x₁+y₁)I₄ − (x₁−x₂)E, R² = (x+y₂)I₄ + (y₁−y₂)E′ with explicit constant matrices E,E′ satisfying braid-type relations Eᵢ²=Eᵢ, Eᵢ'²=E'ᵢ², EᵢEᵢ₊₁Eᵢ=Eᵢ₊₁EᵢEᵢ₊₁ etc. — a "distant free-fermionic relative of Temperley-Lieb." Lower priority for the finite-Schur formalization target but notable structural decomposition if one wants a cleaner Lean proof via E,E' instead of raw 4×4 matrices.

## (3) Monodromy/transfer matrix + commutation relations

Row operator for a vertex: T(x,y;a,b): V(x,y)⊗W(a,b) → W(a,b)⊗V(x,y), explicit 4×4 matrix matching the six weights (p.7–8). For a full row with m columns: T(x,y;a,b) = T(x,y;a₁,b₁)⋯T(x,y;aₘ,bₘ): V(x,y)⊗W(a,b) → W(a,b)⊗V(x,y).

Monodromy matrix M(x,y;a,b) = T(x,y;a,b)P (P = swap) packaged as 2×2 block matrix of **row transfer operators** A,B,C,D (acting on W(a,b) only, boundary row edges fixed):
  M(x,y) = ( A(x,y)  B(x,y) ; C(x,y)  D(x,y) )   (eq 3.4)
with matrix-coefficient definitions via T (p.9, just below Fig 3).

**Lemma 3.1**: ⟨v|A(t,−t)|w⟩ = 0 unless v=w (the "cancellation property" seed — c₂ vertex weight vanishes when x=y=−t... here x=t,y=−t gives c₂=x+y=0).

**Theorem 3.6 (refined star-triangle / RTT=TTR)** — the key commutation engine, for single column params a,b:
  R¹(x₁,y₁;x₂,y₂) T(x₁,y₁)T(x₂,y₂) = T(x₂,y₁)T(x₁,y₂) R¹(x₁,y₁;x₂,y₂),
  R²(x₁,y₁;x₂,y₂) T(x₁,y₁)T(x₂,y₂) = T(x₁,y₂)T(x₂,y₁) R²(x₁,y₁;x₂,y₂),
  R(x₁,y₁;x₂,y₂)  T(x₁,y₁)T(x₂,y₂) = T(x₂,y₂)T(x₁,y₁) R(x₁,y₁;x₂,y₂).
Proof again "direct computation and comparison of entries of two 8×8 matrices." **Corollary 3.7** extends to T with arbitrarily many columns (a=(a₁..aₘ),b=(b₁..bₘ)) by repeated application — this is the mechanism that gives global commutation from a local (3-vertex) identity, i.e. induction on column count, straightforward in Lean once Thm 3.6 is available.

**Corollary 3.8 / Prop 3.9** translate RTT=TTR into monodromy-matrix language and extract the operator identities actually used downstream:
  A(x₁,y₁)A(x₂,y₂) = A(x₂,y₁)A(x₁,y₂) = A(x₁,y₂)A(x₂,y₁) = A(x₂,y₂)A(x₁,y₁)   [full symmetry in x's and y's separately]
  D similarly fully symmetric;
  B,C only *partially* symmetric (two relations each, eq Prop 3.9 bottom half).
These commutation relations (A(x,y) depends on x,y *separately* symmetrically — "cannot be derived from classical YBE which exchanges both at once") are precisely what underlies the Jacobi–Trudi determinant via LGV (non-intersecting paths governed by A operators).

**Relevance: HIGH.** The A-operator pairwise-commutation (Prop 3.9, first two lines) is the direct operator-algebra analogue of what BHKW need to get det(h_{...}) from a product of commuting transfer matrices. This is the standard "commuting transfer matrices ⇒ symmetric function" argument; in Lean, the cleanest route is likely still the LGV combinatorial lemma below (item 4), not fighting with 2^n-dim operator algebra — flag this as the key *design choice* for the Lean formalization.

## (4) Z = free-fermionic Schur function — the determinant identity and proof chain (HIGHEST VALUE)

Definition (eq 5.1): free fermionic Schur function
  s_{λ/μ;a,b}(x/y) := ⟨μ| A_{a,b}(x₁,y₁)⋯A_{a,b}(xₙ,yₙ) |λ⟩,
where A_{a,b}(x,y) is the (infinite-column, normalized) row-A-transfer operator from §4, acting on charged-partition basis vectors |λ;c⟩ (Maya diagrams). This is literally "Z = matrix coefficient of a product of commuting transfer operators," i.e. BHKW's setup verbatim but with the row operator normalized/extended to infinitely many columns.

**The determinant identity (the target, Theorem 5.9(1), Jacobi–Trudi):**
  s̃_{λ/μ;a,b} = det( τ^{μⱼ−j+1} s̃_{λᵢ−μⱼ−i+j; a,b} )_{i,j}     (normalized s̃ defined via eq. just above Thm 5.9: s̃ = ∏ᵢ∏ⱼ (1−b_{−j+1}xᵢ)/(1+b_{−j+1}yᵢ) · s).
τ^r shifts the integer sequences a,b by r. This is **exactly** the shape of BHKW Cor 1.5's det(h_{λᵢ−μⱼ−i+j}(a|b)) — Naprienko's h_{(k)} (one-row Schur fn = "complete homogeneous" analogue, eq Example 5.1/entry (5.9)) plays the role of BHKW's h_n(a|b), and the generating series Corollary 5.20 eq (5.9) is literally BHKW's defining identity ∏(1+zbᵢ)/(1−zaᵢ) = Σ zⁿhₙ(a|b) up to the extra y-variable/b-sequence bookkeeping (set y=0, use only one b-sequence appropriately — see mismatches below).

**Proof chain for Jacobi–Trudi (Thm 5.9 proof, p.29) — full lemma sequence:**
1. **LGV lemma for the six-vertex model** (Appendix A, Prop A.2): For a free-fermionic six-vertex model normalized so a₁(v)=1 everywhere, build an auxiliary **acyclic directed graph** (Fig. 8/9) by adding a diagonal edge at each vertex (NW→SE) so paths no longer cross (resolves the a₂-crossing and c₂ branch choice into disjoint non-intersecting path systems — the a₂ vertex contributes a single diagonal edge, the c₂ vertex contributes a 2-term sum of diagonal+non-diagonal, using the free-fermion identity a₁a₂+b₁b₂=c₁c₂ to match weights). Then the (normalized) partition function of the original model EQUALS det(Z_{Aᵢ→Bⱼ}) where Z_{Aᵢ→Bⱼ} is the one-path partition function in the derived non-crossing graph — a direct corollary of the classical LGV lemma (Lemma A.1, standard Lindström–Gessel–Viennot) applied to this constructed graph.
2. Apply LGV with paths entering at row-positions (μ₁,μ₂−1,…,μ_d−d+1) [d=ℓ(λ)=ℓ(μ)] and leaving at column-positions (λ₁,λ₂−1,…,λ_d−d+1): get
   s̃_{λ/μ;a,b}(x/y) = det( Z_{(μᵢ−i+1)→(λⱼ−j+1)} )_{i,j}.
3. Shift-invariance: Z_{(μᵢ−i+1)→(λⱼ−j+1)} = τ^{μᵢ−i+1} Z_{(0)→(λⱼ−j+1−μᵢ+i)} (translation covariance of the lattice model under simultaneous shift of row and column index by the same integer — a purely combinatorial/structural fact about the infinite lattice).
4. Identify the single-path partition function as the one-row Schur function: Z_{(0)→(k)} = s̃_{(k);a,b}(x/y) (this is the "h_k" of the theory — Example 5.1, an explicit finite product formula, no determinant needed).
5. Conclude s̃_{λ/μ;a,b} = det(τ^{μⱼ−j+1} s̃_{λᵢ−μⱼ−i+j;a,b})_{i,j} — this identifies with Macdonald's "ninth variation" determinant formulas (Mac92, eqs 9.6,9.6',9.7,9.9); the rest (Nägelsbach–Kostka, Giambelli, ribbon formula) are formal consequences of the ninth-variation formalism, not separately proved.

**Crux Lean-formalizable sub-lemmas, in order of leverage:**
 (a) LGV lemma itself (Lemma A.1) — pure graph-theoretic/combinatorial determinant identity, likely **already in or adjacent to Mathlib's territory** (permutation expansion of determinant + sign-reversing involution on path-crossings) — check Mathlib for an existing LGV/Gessel-Viennot formalization before reinventing.
 (b) The six-vertex-model → non-crossing-path-graph reduction (Prop A.2) — uses ONLY the free-fermion condition a₁a₂+b₁b₂=c₁c₂ (eq 3.2/A.1) at each vertex, a single polynomial identity, to split the c₂ weight into two terms matching b₁b₂/c₁ and a₂/c₁ edge-weights (Fig 9: edge weights c₁(v), 1, b₁(v), b₂(v)/c₁(v), a₂(v)/c₁(v)). Proof is purely local, vertex-by-vertex — very mechanizable.
 (c) Translation-covariance of Z under shifting row+column indices together (step 3) — likely requires setting up the infinite model (§4) or can be sidestepped for BHKW's *finite* n,finite-support-λ case by just working with a long-enough finite column range, avoiding Naprienko's heavier infinite-limit machinery in §4 (which handles subtleties of normalization/convergence that BHKW's finite theorem does not need at all).
 (d) Base case: one-row partition function = explicit product formula (Example 5.1 / Prop 3.14 "Zα" formula, a Vandermonde-type determinant degenerating to the single-row case) — this is itself proved via the operator relations (Prop 3.9, A,D symmetric) + a direct combinatorial argument (unique minimal-crossing state), see Prop 3.14 proof (p.16-17): uses polynomiality + co-primality + degree counting in y's to reduce to y=−x specialization, then direct enumeration. This is a slightly intricate but fully finite, elementary argument — good self-contained target.

**Relevance: HIGH, this is the paper's central deliverable and directly mirrors BHKW Cor 1.5's content and proof strategy** (commuting transfer matrices via YBE ⇒ LGV ⇒ Jacobi-Trudi det). Recommend treating Naprienko §3 + §5.1–5.2 + Appendix A as the primary Lean blueprint, skipping §4 (infinite limit) entirely if BHKW's statement is finite-n (it is, per the task description — finite six-vertex model).

## (5) Cleanest finite/combinatorial lemma for direct Lean target

Two candidates, best-to-worst for a FIRST concrete Lean milestone:

- **Best starter target**: Theorem 3.2 (refined YBE) as pure 8×8/4×4 matrix polynomial identities (item 2 above) — zero combinatorics, zero induction, just `Matrix.ext` + `ring`/`decide` on finite index types. Fully self-contained, doesn't require defining partitions/Maya diagrams/path models at all. Good warm-up proving the harness (spectral parameters as a commutative ring, matrices over that ring) works before tackling anything path-theoretic.
- **Best "real" target**: Proposition A.2 (LGV lemma for the six-vertex model) — the vertex-local reduction (b) above, i.e. prove that a single free-fermionic vertex's weighted state-sum equals the corresponding sum over the 2 (or 1) edge-disjoint path choices in the auxiliary acyclic graph, driven purely by the identity a₁a₂+b₁b�2=c₁c₂. This is the "crux Lean lemma" of the whole free-fermion-to-Schur pipeline: once it's proved vertex-by-vertex, the global LGV determinant identity is just the standard (reusable) Lindström–Gessel–Viennot theorem applied off the shelf.
- Prop 3.14 (explicit Zα formula, domain-wall-type) is a good secondary target: fully finite, uses only Prop 3.9 (A,D commute/symmetric) + elementary polynomial/degree arguments, no infinite limits, and is the direct ancestor of Theorem 3.17 (domain wall boundary conditions, a clean closed product formula) — useful regression test.

## (6) Lattice/boundary conventions; partition↔Maya/path encoding

- Grid: rows run left→right with paths entering from left/top, leaving right/bottom (Fig. 1); rows carry (x,y) pairs, columns carry (a,b) pairs — **both** row and column have 2 spectral parameters (asymmetric vs. e.g. BHKW's convention — confirm BHKW uses only 1 parameter per row/column, see mismatch note below).
- Six vertex types ↔ 0/1 occupied-edge configurations on 4 edges around a vertex, matching standard Baxter a₁,a₂,b₁,b₂,c₁,c₂ naming (Fig. 2); **dual** model (Fig. 4/5) reverses path direction (down+left instead of down+right), giving hatted types â₁,â₂,b̂₁,b̂₂,d̂₁,d̂₂ with weights (3.5) = (3.1) with a,b swapped-ish.
- Partition ↔ Maya diagram: standard Frobenius-coordinate / charged-partition encoding (§4.2, eq 4.2–4.3): for partition λ and integer charge c, α_c(λ) = {λᵢ−i+1+c}, β_c(λ) = {i−λ'ᵢ+c}, with α_c(λ) ⊔ β_c(λ) = ℤ (Maya diagram = indicator of α_c(λ) as the "1" positions). This is the standard boson-fermion-correspondence encoding — likely needs its own Mathlib-adjacent development (partitions already in Mathlib; Maya diagrams / charged partitions probably not) if the Lean proof goes through the infinite/charged-partition route. **If BHKW's theorem is genuinely finite** (finite λ,μ, finite n columns, no infinite Maya-diagram bookkeeping), this entire machinery (§4, charged partitions, Maya diagrams) can likely be SKIPPED — use Prop 3.14/Thm 3.17 finite partition-function formulas directly instead of the operator definition (5.1) that goes through infinite A_{a,b}.
- Ribbons: a connected skew shape with no 2×2 block (Lemma 4.4/Prop 4.8) — the combinatorial unit that each single-column-weight computation naturally produces; relevant if the Lean proof wants the "branching rule" / ribbon-factorization route (§5.1, Lemma 5.5/Cor 5.6) as an alternative to the determinant route. Lower priority than the LGV/determinant route for BHKW's specific corollary.

## (7) Convention mismatches vs BHKW

- **Parameter count per line**: Naprienko gives EVERY row a pair (x,y) and EVERY column a pair (a,b) — four independent spectral data per vertex. BHKW's six-vertex model (per the task brief) has weights ω1=ω3=ω6=1 (vertex-independent constants) and ω2=bᵢ, ω4=aᵢ, ω5=aᵢ+bᵢ depending only on a SINGLE pair (aᵢ,bᵢ) per row(?) with no separate column parameter, or possibly a,b ARE the column data and there's no separate row spectral parameter x,y at all. **This needs direct comparison against the BHKW PDF** (not available to me in this task) — my best read: Naprienko's model with row-y suppressed/specialized (e.g. y↦0 or y determined by x) and column (a,b) retained should reduce to something like BHKW's single-sequence weights, OR conversely BHKW's aᵢ,bᵢ correspond to Naprienko's ROW pair (x,y)=(aᵢ,bᵢ) with column params set to 0. Either way, Theorem 5.7's degenerations (esp. (1) and (2): a=0,b=0 ⇒ classical/supersymmetric Schur; and the hook/ribbon formula Example 5.4) give the exact dictionary — **recommend a follow-up pass that reads BHKW's actual weight/transfer-matrix section side-by-side with Naprienko §3 to pin the dictionary precisely**, since this note was written reading only Naprienko.
- **Normalization**: Naprienko works with a *normalized* s̃ (prefactor ∏(1−b_{−j+1}xᵢ)/(1+b_{−j+1}yᵢ)) for the determinant identities to come out clean (Thm 5.9) — BHKW's Cor 1.5 as stated (det(h_{λᵢ−μⱼ−i+j}(a|b))) looks like it's already in terms of UNNORMALIZED h_n(a|b) directly, i.e. closer to Naprienko's Prop 3.14/Thm 3.17 (raw partition function Zα) than to the normalized s̃. **Likely best match: BHKW Cor 1.5 ≈ Naprienko's finite Zα (Prop 3.14) specialized/ribboned down to the one-row case (Example 5.1), NOT the general s̃ Jacobi-Trudi (Thm 5.9) which carries extra normalization baggage from the infinite-column limit.**
- Sign/variable conventions (a vs a', b vs b', dual sequences) throughout §2/§5.3 are bookkeeping for the Cauchy-identity duality (not needed for BHKW's Cor 1.5, which has no dual/Cauchy-identity component) — safe to ignore entirely for this formalization target.

---

### Summary of relevance ratings
1. Weights/parametrization — **HIGH** (gives exact free-fermion identity + parametrization dictionary)
2. R-matrix/YBE — **HIGH** (crux mechanizable lemma, 8×8 matrix polynomial identity)
3. Monodromy/commutation — **HIGH** (A-operator symmetry is the engine; Lean should likely bypass full operator algebra and go straight to LGV)
4. Z=Schur det identity — **HIGH, highest overall value** (full proof chain: free-fermion ⇒ LGV ⇒ Jacobi-Trudi, directly mirrors BHKW Cor 1.5)
5. Best finite Lean target — **HIGH** (recommend: YBE matrices as warm-up, then Prop A.2 LGV-reduction as the real crux, then Prop 3.14/Thm 3.17 as the finite closed-form target closest to BHKW's actual statement)
6. Maya/partition conventions — **LOW-MEDIUM** (needed only if going through infinite/charged-partition route; likely skippable for a genuinely finite theorem)
7. BHKW convention match — **MEDIUM, flagged as unverified** (I did not have BHKW's PDF to cross-check; dictionary above is inferred from the task brief's weight list only)
