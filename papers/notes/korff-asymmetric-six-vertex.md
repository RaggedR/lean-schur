# Notes: Korff, "Cylindric Hecke Characters and Gromov–Witten Invariants via the Asymmetric Six-Vertex Model" (arXiv:1906.02565)

Read in full (45 pages). This is Korff's own earlier paper and the closest predecessor to BHKW — same asymmetric six-vertex model, same author. BHKW's Corollary 1.5 (the skew Schur = Z_{λ/μ} result we're formalizing) is essentially the *finite, non-cylindric, non-quantum* (q=0, d=0) special case of Korff's Theorem 1.1 here. **Relevance: HIGH overall.**

---

## (1) Boltzmann weights, parametrization, relation to BHKW

Korff works with a **general** 6-vertex model (§4.1, Fig 4.1): vertex weights ω₁,…,ω₆ assigned to the six allowed ice configurations (W,N,E,S edge values in {0,1}), with Ω(v) = ω_i for vertex type i. Generic weights are kept symbolic through most of §4 (R-matrix, YBE, monodromy) — the **specialization to Hecke/Schur characters is a late, specific choice**, introduced in two stages:

- **Eq (4.19)** (used to realize the half-vertex operator A(x;t) as the infinite-lattice transfer matrix):
  ω₁ = ω₃ = ω₅ = 1, ω₂ = −x, ω₄ = tx, ω₆ = (t−1)x.
- **Eq (4.21)** (for the inverse operator A⁻¹(x;t)):
  ω₁ = ω₃ = ω₅ = 1, ω₂ = −tx, ω₄ = x, ω₆ = (1−t)x.
- **The unifying family, Eq (4.27)** (used for the row-dependent transfer matrix τ(xᵢ;a,b) with quasi-periodic boundary conditions — THIS is the one that matches BHKW):
  ω₁ = ω₃ = ω₅ = 1, ω₂ = a xᵢ, ω₄ = b xᵢ, ω₆ = (a+b) xᵢ.
  Setting a=−1,b=t recovers (4.19); setting a=−t,b=1 recovers (4.21). Korff calls Δ=0 here (see (4.6)) "the free fermion point," Γ = ab xᵢ².

**Comparison with BHKW's ω1=ω3=ω6=1, ω2=bᵢ, ω4=aᵢ, ω5=aᵢ+bᵢ:** These are **NOT the same labelling convention** — Korff's ω5 (not ω6) is the one set to 1, and BHKW sets ω6=1 while Korff's ω6 is the "composite" weight a+b (resp. aᵢ+bᵢ in spirit). Concretely, matching Korff's (4.27) to BHKW's parametrization by **relabeling via the duality ω₅ ↔ ω₆ (a convention swap, not a new computation)**: Korff's five-vertex factorization (Prop 4.14) already shows ω5/ω6 play swapped roles for the two "vicious walker / osculating walker" sub-models. If one instead puts BHKW's ω6=1 (not ω5), the dictionary is: Korff {ω1,ω3,ω5}→1-type edges and {ω2,ω4,ω6}→(a,b,a+b)·x, whereas BHKW has {ω1,ω3,ω6}→1 and {ω2,ω4,ω5}→(bᵢ,aᵢ,aᵢ+bᵢ). So under the substitution ω5↔ω6 (i.e. swapping the "SW-NE domain wall" and "SE-NW domain wall" vertex labels — a relabeling of the two diagonal/crossing vertex types in Fig 4.1), **Korff's (a,b) ↔ BHKW's (bᵢ,aᵢ)** exactly: a↔b, ω2↔ω4 roles swap accordingly. This is consistent with Korff's own warning that ω5,ω6 are the two crossing-type vertices and which one is "ω5" vs "ω6" is a pure labelling choice (he even defines $\overline\Omega$ in (4.16) by swapping exactly (ω2,ω4,ω6)↔(ω4,ω2,ω5) — i.e. he already uses an ω5↔ω6-flavoured duality internally for the A vs D operator). **Verdict: the models coincide up to this relabeling; the R-matrix, YBE, and all weight identities carry over with ω5 and ω6 interchanged relative to Korff's Fig 4.1 conventions.** Double-check this swap carefully against BHKW's own Figure defining ω1..ω6 before encoding in Lean — it is a notational trap.

Weights are row-dependent: ωr = ωr(i) can vary with lattice row i (§4.1 last paragraph) — matches BHKW's aᵢ, bᵢ per-row spectral parameters.

## (2) The R-matrix and Yang–Baxter equation

**R-matrix (eq 4.2, 4.5):** Identify Boltzmann weights as matrix elements of R : ℂ[ω]⊗V⊗V → V⊗V,
R(ω) v_σ ⊗ v_σ' = Σ_{ρ,ρ'} Ω(σ,σ',ρ,ρ') v_ρ ⊗ v_ρ'.
With e_{01}=(0 1;0 0), e_{10}=(0 0;1 0), e_{00}=(1 0;0 0), e_{11}=(0 0;0 1) acting on V≅ℂ²:

  **R(ω) = ( ω₁e₀₀+ω₃e₁₁   ω₅e₁₀ ; ω₆e₀₁   ω₄e₀₀+ω₂e₁₁ )**  — a 4×4 matrix in block form (eq 4.5). This is the EXACT R-matrix the Lean formalization needs as its starting object — fully explicit, entrywise, in terms of ω1..ω6 only (no further unpacking needed).

**YBE statement (Prop 4.2 / eq 4.8):** For three weight-vectors ω,ω′,ω″ satisfying two scalar constraint equations (NOT free — see below),
  R₁₂(ω) R₁₃(ω′) R₂₃(ω″) = R₂₃(ω″) R₁₃(ω′) R₁₂(ω) in End(V⊗V⊗V).

**Proof method:** Korff does **NOT** give an explicit entrywise check in this paper — he cites Baxter's textbook [2] ("Exactly solved models in statistical mechanics") for "a straightforward but lengthy computation." This is the single biggest gap for direct Lean reuse: **no self-contained proof of YBE is given here**; it is asserted via external reference. For a Lean formalization this must either (a) be proved from scratch as a finite case-check over the 2×2×2 = 8 basis vectors of V⊗V⊗V (likely the most tractable route — R is a sparse 4×4 matrix so R₁₂R₁₃R₂₃ on an 8-dim space is a finite, decidable computation after fixing the weight constraints), or (b) sourced from Baxter directly.

**The precise constraints on (ω,ω′,ω″) for YBE to hold (crucial, and explicit — eq 4.6, 4.7):** Define
  Δ(ω) = (ω₁ω₂ + ω₃ω₄ − ω₅ω₆)/(2ω₁ω₃),  Γ(ω) = ω₂ω₄/(ω₁ω₃).
YBE (Prop 4.2) holds iff Δ(ω)=Δ(ω′)=Δ(ω″) AND Γ(ω)=Γ(ω′)=Γ(ω″) (eq 4.7) — i.e. **the three weight-sets must share the same values of the two invariants Δ,Γ.** This is the actual "spectral parametrization" content: ω(x) traces out a curve in weight-space with Δ,Γ constant, parametrized by the spectral variable x.

**Crucially for BHKW/free-fermion point:** under the specific choice (4.27) ω=(1,axᵢ,1,bxᵢ,1,(a+b)xᵢ), one computes **Δ=0 identically** (eq 4.27 paragraph) — this is literally "the free fermion point" terminology — while Γ = ab xᵢ² varies with i unless a,b fixed. Korff notes (Prop 4.15, the real payoff) that **even though Δ=0 for all rows but Γ differs row-to-row (different (a,b) per row), the YBE STILL holds** for a *different*, explicitly given R-matrix with mixed weights (eq 4.29–4.31):
  R₁₂(xᵢ,xⱼ) T₁(xᵢ;a,b) T₂(xⱼ;a′,b′) = T₂(xⱼ;a′,b′) T₁(xᵢ;a,b) R₁₂(xᵢ,xⱼ)
with R(xᵢ,xⱼ) = R(xᵢ,xⱼ;a,b,a′,b′) having weights
  ω₁=bxᵢ+a′xⱼ, ω₂=axᵢ+b′xⱼ, ω₃=−axᵢ+a′xⱼ, ω₄=bxᵢ−b′xⱼ, ω₅=(a′+b′)xⱼ, ω₆=(a+b)xᵢ.
Proof again "straightforward but lengthy, checking individual matrix elements" — omitted. **This Prop 4.15 is the result that directly underwrites BHKW's commuting transfer matrices with different (aᵢ,bᵢ) per site** — i.e. the actual theorem needed for Jacobi–Trudi. It is stated as new ("possibly known to experts, but which I was unable to find in the literature").

## (3) Monodromy/transfer matrix, RTT relation, commuting transfer matrices

**Monodromy matrix (Def, eq 4.9):** for 𝒱 = 𝕜⊗V^{⊗n} ("quantum space" with n = #columns),
  T(ω) = R_{0n}(ω)⋯R_{01}(ω) = e₀₀⊗A + e₀₁⊗B + e₁₀⊗C + e₁₁⊗D = (A B; C D),
acting on the auxiliary space V (the "0th" factor) — A,B,C,D : 𝒱→𝒱 generate the Yang–Baxter algebra.

**RTT relation (Cor 4.3, eq 4.10):** R₁₂(ω) T₁(ω′) T₂(ω″) = T₂(ω″) T₁(ω′) R₁₂(ω). This unpacks into 8 explicit commutation relations among A,B,C,D (eq 4.11–4.14) — e.g. ω₁A′B″ = ω₄A″B′+ω₅B″A′, etc. These are given in full and are exactly the "quadratic algebra" relations a Lean port would encode as lemmas about A,B,C,D (or could be derived directly from the R-matrix entries rather than stated as axioms — worth checking whether BHKW states these explicitly or only implicitly via YBE).

**Transfer matrix (row-to-row, Def 4.1 / Lemma 4.4):** T_{βα} = weighted sum over row configurations with fixed left/right horizontal boundary α,β; partition function (eq 4.15):
  Z = ⟨v^{σ′₁}⊗⋯⊗v^{σ′ₙ}, T_{β_k α_k}(ω)⋯T_{β₁α₁}(ω) v_{σ₁}⊗⋯⊗v_{σₙ}⟩.

**Commuting transfer matrices — for QUASI-PERIODIC boundary conditions:** τ = Σᵣ τᵣ = A + qD (eq 4.23) is the "row-to-row transfer matrix with quasi-periodic boundary conditions" (q = twist parameter tracking winding number around a cylinder). **Commutativity of τ(xᵢ)'s with DIFFERENT spectral parameters but the SAME (a,b)** follows from the standard RTT argument (R₁₂(xᵢ,xⱼ)τ₁(xᵢ)τ₂(xⱼ)=τ₂(xⱼ)τ₁(xᵢ)R₁₂(xᵢ,xⱼ) at Δ=Δ′, same a,b) — this is the symmetric-weight case, standard. The genuinely novel content for **different (aᵢ,bᵢ) per row** (needed for BHKW's h_n(a|b) with distinct aᵢ,bᵢ) is via the **factorization Prop 4.14** (eq 4.28):
  τ(xᵢ;a,b) = τ″(axᵢ) τ′(bxᵢ),
where τ′,τ″ are the (5-vertex) "vicious walker" and "osculating walker" transfer matrices at the degenerate points (a,b)=(0,1) and (1,0) respectively. **Remark 4.16** states explicitly: "one can show using (4.28) that the corresponding transfer matrices τ′(u) and τ″(v) commute for any pair of formal variables u,v" — citing [22] (Korff, "Quantum cohomology via vicious and osculating walkers," the OTHER paper in this folder) for the proof. So: **the commutativity A(x)A(y)=A(y)A(x) for different-weight rows is reduced to commutativity of the two 5-vertex (vicious/osculating walker) transfer matrices**, proved in a companion paper, not self-contained here. This is an important pointer: `korff-quantum-cohomology-vicious-osculating-walkers-1204.4109.pdf` (already in papers/) likely has the actual proof of this commutativity and may be a better primary Lean source for that specific lemma.

## (4) Partition function → (skew) Schur / Hecke character: full derivation chain

This is the heart of the paper and gives essentially a complete recipe, but via the **Hecke-character/boson-fermion route, not LGV non-intersecting paths**. Chain of results:

1. **Boson-fermion correspondence** (Thm 2.2, classical): ι : 𝓕 (fermionic Fock space, spanned by Maya diagrams/semi-infinite wedges) ≅ ℂ[z,z⁻¹]⊗Λ (symmetric functions), an isometry intertwining the Heisenberg action.
2. **Partitions ↔ Maya diagrams** (bijection (2.2)): σᵢ(λ,c) = 1 iff i = c+1+λⱼ−j for some j. Charge c of the Maya diagram ↔ shift/length ℓ(λ) data.
3. **Hecke boson-fermion correspondence** (Prop 1.2/3.2, eq 1.3/3.5): a *t*-deformation ι_t of the same map, with the Clifford algebra generators ψ^± t-deformed (eq 3.1–3.2, Lemma 3.1 commutation relations with factors of −t, −t⁻¹). Defines the **half-vertex operator A(x;t)** (eq 3.3) built from E_{ij}(t) = (1−t)ψ⁻ᵢ(t)ψ⁺ⱼ(t) ("broken rim hook" creation operators). KEY IDENTITY (Prop 1.2, eq 1.3):
   ι_t : σ(λ,c) ↦ s_λ[Y] = ⟨σ(λ,c), ∏ᵢ A(xᵢ;t) σ(∅,c)⟩(t−1)^{ℓ(λ)} x^α — **i.e. the Schur function is literally the matrix element of a product of transfer matrices acting on the fermionic vacuum.** This IS, essentially, BHKW's Z = s_λ claim, but phrased fermionically rather than as a direct ice-configuration sum.
4. **A(x;t) = transfer matrix of the asymmetric 6-vertex model** (Prop 4.9, eq 4.19–4.20): with weights (4.19), A(x;t) acting on Maya diagrams is literally the row-partition-function with those weights: ⟨σ′,A(x;t)σ⟩ = Σ_{𝒞(σ,σ′)} ∏ᵢ Ω(vᵢ). This is proved via the **bijection between six-vertex row configurations and broken rim hook tableaux** (Prop 4.5, proved by direct case analysis / "Rules 1–3" on vertex-weight sequences, NOT LGV paths — it's a direct combinatorial bijection argument, pages 23–24).
5. **Jacobi–Trudi comes in at Lemma 3.8**, via the identity A⁻¹_r(t) ↔ multiplication by h_r[(1−t)Y] (Lemma 3.4/3.6), and then σ_t(λ,c) := det(A⁻¹(t)_{λᵢ−i+j}) σ(∅,c) maps under ι_t to s_λ[(1−t)Y] — i.e. **Jacobi–Trudi is derived as the standard "Schur function = det of complete homog. symmetric functions" identity, imported directly from Macdonald [28, Ch.I], not re-derived combinatorially from the lattice model.** The lattice model's job is only to identify A, A⁻¹ with h_r, not to re-prove Jacobi–Trudi itself.
6. For the **finite/non-cylindric, Hecke-character case** specifically (d=0 slice of the paper's main theorem), the content collapses to: **Theorem 2.7 (Ram's formula)** — χ^λ_t(α) is computed by broken rim hook tableaux of shape λ, content α (eq 2.19, with explicit sign/weight formula (2.16)-(2.17)); and its skew generalization **Corollary 2.10 / eq (2.25)-(2.27)** defining skew Hecke characters χ^{λ/μ}_t via Littlewood-Richardson coefficients, dual to skew Schur functions. **At t→1 this Theorem 2.7/Cor 2.10 machinery degenerates exactly to the classical skew-Schur = LGV/Jacobi-Trudi story**, and the six-vertex bijection (Prop 4.5) becomes the standard rim-hook/ribbon tableau bijection.

**Bottom line on method:** NOT via LGV non-intersecting lattice paths at all (that's the Lindström-Gessel-Viennot framework used by e.g. Brubaker-Bump-Friedberg or BHKW possibly) — Korff's route is **boson-fermion correspondence + explicit broken-rim-hook-tableau ↔ ice-configuration bijection + classical Jacobi-Trudi imported as a black box**. If BHKW uses LGV instead, this paper will NOT directly supply that proof; it supplies an alternative (fermionic/vertex-operator) proof architecture for the same final identity.

## (5) Cleanest finite/combinatorial lemmas as direct Lean targets

- **Prop 4.5** (pages 23-24): the A,D-operator matrix elements of the transfer matrix equal explicit broken-rim-hook weights Ω(b) — a FINITE, fully elementary bijective statement with an explicit case-by-case combinatorial proof (Rules 1–3). This is the single most "Lean-shaped" lemma in the paper: finite data (binary strings of length n, partitions in P⁺_{ℓ,n}), explicit weight function (eq 4.16), explicit bijection proof.
- **Theorem 2.7(ii)+(iii) / Ram's formula** (eq 2.18–2.19): finite combinatorial sum formula for Hecke characters via broken rim hook tableaux — directly citable/portable, with weight function wt(𝒯) (eq 2.16-2.17) fully spelled out including signs (−1)^{r(h)−1} and t^{c(h)−1} per rim hook.
- **Corollary 2.10 (eq 2.26-2.27)**: the skew character identity — closest finite statement to BHKW Cor 1.5 at d=0 (non-cylindric): h_μ[(t−1)Y]/(t−1)^{ℓ(μ)} = Σ_λ χ^{λ/ν}_t(μ) s_λ[Y], and its Proof (half a page, using duality of h̄ and m̲ bases) is short, elementary, self-contained — a good proof-shape template.
- **Lemma 3.8 / Jacobi-Trudi for Hecke**: σ_t(λ,c) = det(A⁻¹(t)_{λᵢ−i+j}) σ(∅,c), proof is one line citing the classical Jacobi-Trudi det(h_{λᵢ−j+i}) identity — i.e. **the determinant structure itself is NOT reproved**, just imported, meaning a Lean formalization must separately have/port classical Jacobi-Trudi for Schur functions (likely already in Mathlib's symmetric-function material, worth checking).
- **Proposition 4.2 (YBE) itself** — if Lean needs YBE from scratch, the cleanest route is a direct `decide`-style finite check on V⊗V⊗V (dimension 8) given R(ω) as the explicit 4×4 matrix (4.5) and the constraint equations (4.6)-(4.7); this seems more tractable than reconstructing Baxter's general argument.

## (6) Lattice/boundary conventions; partition↔Maya encoding

- Lattice Γ ⊂ ℤ×ℤ, vertices v=(i,j), i = row ("rapidity"/spectral-parameter index, 1..k for finite lattice), j = column (1..n, "site"/edge index). Edges labelled W,N,E,S per vertex (Fig 4.1 shows the six allowed configs with assigned (W,N,E,S) ∈{0,1}⁴ patterns and weights ω₁..ω₆).
- **Maya diagram**: σ:ℤ→{0,1} eventually-1 at −∞, eventually-0 at +∞ (Def before eq 2.1); charge c(σ) defined by (2.1); bijection to partitions P⁺ via (2.2): σᵢ(λ,c)=1 iff i=c+1+λⱼ−j for some j∈ℕ, else 0. Empty partition ↔ σᵢ=1 for i≤c, 0 else.
- **Finite version** (§4.3, for n-site lattice): binary strings σ∈{0,1}^n of length n correspond to partitions that are **n-cores** living in P⁺_{k,n} = {λ : λ₁≤n−k, ℓ(λ)≤k} (λ ⊂ k×(n−k) rectangle), via the same positions-of-1-letters rule with c=k. This finite-core convention (P⁺_{k,n}, n-core bijection, Lemma 4.26) is the discretization relevant to a FIXED finite lattice (rows k, columns n) — i.e. exactly BHKW's finite setting (n×n or k×n grid, partitions λ,μ ⊂ k×(n−k) box). **This P⁺_{k,n} ↔ {0,1}^n bijection is likely the most directly reusable combinatorial object for a finite Lean formalization**, since it doesn't require the infinite Maya-diagram machinery at all.
- **Cylindric loop** (eq 4.24): λ[r], an infinite periodic path — only relevant once quasi-periodicity/cylinder (q≠0, d>0) enters; **NOT needed for BHKW's purely finite/non-cylindric Corollary 1.5** (that's the d=0 slice).

## (7) Convention mismatches vs BHKW — summary of traps

1. **ω5 vs ω6 role-swap** (detailed in (1) above) — Korff's "ω5=1" convention vs BHKW's "ω6=1" convention; need to pin down the exact Fig-4.1-vs-BHKW's-figure vertex-type correspondence before transcribing any R-matrix entry. Treat as unverified until checked against BHKW's own figure.
2. **Weight-labelling order is itself a choice**: Korff's R(ω) matrix (4.5) block-structure (ω₁e₀₀+ω₃e₁₁ in the (0,0)-block, ω₅e₁₀ off-diagonal, etc.) encodes a specific choice of which 2 bits index rows/cols of the 4×4 matrix (he uses (σ,σ′) as row index via e_{σσ′} acting on V, with the *implicit* edge ρ,ρ′ output) — BHKW may order their R-matrix differently (e.g. input/output transposed, or edges ordered N,S,E,W vs this paper's W,N,E,S). Must re-derive BHKW's exact R-matrix shape from their own figure rather than assuming it matches (4.5) verbatim.
3. **Row-dependent (a,b) convention**: Korff's (4.27) uses a single shared (a,b) multiplying xᵢ per row (i.e. "a,b" are the SAME across rows, xᵢ varies); but BHKW's aᵢ,bᵢ are PER-ROW parameters (both vary with i). Korff only reaches the fully general "different (a,b) per row" case later, in Prop 4.15 (eq 4.29-4.31), where a,b,a′,b′ differ between the two rows i,j — **this is the actually-matching generalization**, not (4.27). Use Prop 4.15's R-matrix/weights, not (4.19)/(4.21)/(4.27), as the real analogue of BHKW's per-row aᵢ,bᵢ setup.
4. **t-deformation layer**: Korff's whole paper carries an extra Hecke-algebra parameter t that is ABSENT from BHKW (which is about plain Schur polynomials/GL_n, not Hecke characters). To extract the t=generic-free "plain Schur" content relevant to BHKW, must specialize away the t-dependence — check whether BHKW's model literally has no "t" (i.e. corresponds to Korff's Schur case, which requires looking at how t enters A(x;t) vs the completely t-free, generic-(a,b) transfer matrix τ(x;a,b) of §4.6-4.7). It looks like **§4.6 onward (free fermion point, eq 4.27, weights ω=(1,ax,1,bx,1,(a+b)x)) is the t-INDEPENDENT, purely (a,b)-parametrized model** — this is almost certainly the right target section for BHKW-matching (no Hecke/t machinery needed), while §3 (half-vertex operators, Hecke chars) is the Hecke-specific generalization layered on top. **Recommend treating §4.6–4.8 (free fermion point, Bethe ansatz, quantum cohomology) as the comparison baseline for BHKW, and §§2-3 (Hecke/t-deformed) as orthogonal extra structure not needed for Cor 1.5.**

---

## Overall relevance rating: **HIGH**

Reason: same author, same asymmetric six-vertex model, explicit R-matrix (eq 4.5) and YBE constraint equations (eq 4.6-4.7), explicit monodromy/RTT relations (4.9-4.14), and — critically — **Prop 4.15 is precisely the per-row-(aᵢ,bᵢ) commuting-transfer-matrix result BHKW needs**, stated as novel here. However the YBE proof itself is NOT given (cited to Baxter), and the partition-function-to-Schur derivation goes through Hecke/boson-fermion machinery rather than a direct LGV argument, so it supplies structure and exact formulas but not a drop-in elementary proof of YBE, and requires care disentangling the t-deformed (Hecke) layer from the plain-Schur (a,b)-only layer that actually matches BHKW.
