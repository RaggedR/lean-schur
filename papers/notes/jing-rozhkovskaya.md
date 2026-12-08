# Jing–Rozhkovskaya, "Vertex Operators Arising from Jacobi–Trudi Identities" (arXiv:1411.4725v2)

Read in full (23 pp: sections 1–5 through the start of Lie-algebra applications; pp.17–23 on shifted Schur functions / linear-recurrence generalized Schur functions skimmed only by title, not re-read in detail — flag if needed).

## Overall relevance: **HIGH** for the fermion/Clifford-algebra machinery behind the collapse, **MEDIUM** for the literal det(hᵢⱼ) statement BHKW need (which this paper treats as *known classical background*, not something it re-proves)

The paper's own novelty is a *generalized* Jacobi–Trudi identity (used to manufacture new families of "symmetric functions" — Lie-algebra characters, shifted Schur functions, etc.). The plain classical skew Jacobi–Trudi identity that BHKW Cor. 1.5 needs is quoted from Macdonald [21]/[19] and reconstructed via adjoint operators in §4, not reproved from scratch. So: don't expect a ready-made Lean-shaped proof of det(h_{λᵢ−μⱼ−i+j}) here. What IS extremely useful is the clean, self-contained fermionic (Clifford algebra) derivation machinery — exactly "vertex operators whose products give Jacobi–Trudi" — stated with sharp, numbered equations.

---

## (1) Vertex operators and commutation relations

Fermionic Fock space 𝓕 = ⊕ₘ F⁽ᵐ⁾ built from semi-infinite wedges vᵢ∧vᵢ₋₁∧…. Clifford algebra generators: wedge (creation) operators ψₖ and contraction operators ψ*ₖ, k∈ℤ:

- ψₖ(v_{i₁}∧v_{i₂}∧…) = v_k∧v_{i₁}∧v_{i₂}∧… (eq. 2.1)
- ψ*ₖ(v_{i₁}∧v_{i₂}∧…) = δ_{k,i₁}v_{i₂}∧v_{i₃}∧⋯ − δ_{k,i₂}v_{i₁}∧v_{i₃}∧⋯ + … (eq. 2.2)

Clifford relations:
  ψₖψ*ₘ + ψ*ₘψₖ = δ_{k,m},  ψₖψₘ + ψₘψₖ = 0,  ψ*ₖψ*ₘ + ψ*ₘψ*ₖ = 0.

Generating functions (eq. 2.3): Ψ(u) = Σ_k ψₖuᵏ, Ψ*(u) = Σ_k ψ*ₖu^{−k}. Normal-ordered product α(u) := :Ψ(u)Ψ*(u): := Ψ(u)₊Ψ*(u) − Ψ*(u)Ψ(u)₋ gives Heisenberg-algebra coefficients: [1,α_k]=0, [α_k,α_m]=mδ_{m,−k} (relations of 𝒜, cf. Kac [17] 16.3).

On the **boson side** 𝓑⁽ᵐ⁾ = zᵐℂ[p₁,p₂,…] (power-sum polynomial ring), the same Heisenberg algebra acts by α_n = ∂/∂p_n, α_{−n} = n·p_n (n>0), α₀ = m (eq. 2.4). Boson–fermion correspondence = the 𝒜-module isomorphism 𝓑⁽ᵐ⁾ ≅ F⁽ᵐ⁾ sending zᵐs_λ ↔ v_λ.

**The paper's "first observation":** this whole correspondence is *equivalent to* the classical Jacobi–Trudi identity (3.2). I.e. in their view JT isn't a downstream consequence you derive from the fermion relations — it *is* the statement of the boson–fermion isomorphism, viewed through the h_k basis. This reframing (JT ⟺ existence of the Clifford action on Schur basis) is itself a possibly useful proof strategy for Lean: instead of "commuting transfer matrices ⇒ compute a determinant," one can try "define Clifford operators ψₖ by their action formula (4.1) below, check Clifford relations hold by a direct computation on the determinant-defined basis {s_λ}, done."

## (2) The exact Jacobi–Trudi identity proved, and how

Two versions appear:

- **Classical** (eq. 3.2, cited not reproved): s_λ = det[h_{λᵢ−i+j}]_{1≤i,j≤l}.
- **Generalized** (eq. 3.5, this is the paper's actual theorem/definition): given a graded family {h_k^{(r)}} (k,r∈ℤ) in a polynomial ring B with h_k^{(r)} ∈ B^{≤k+r}, boundary conditions h^{(k)}_{−k}=1, h_k^{(r)}=0 for k+r<0 (eq. 3.4), **define**
  s_λ := det[h^{(j−1)}_{λᵢ−i+j}]_{1≤i,j≤l}  (eq. 3.5)
  and *require* that {s_λ} (λ ranging over partitions) be a linear basis of B. Remark 3.1: classical case recovered by h_k^{(p)} := h_{k+p}.

So in this paper the Jacobi–Trudi/Giambelli identity for the *generalized* objects is **not proved from vertex-operator commutation** — it is imposed as the defining formula, and everything downstream (Clifford action, Newton's identity analogue (3.11)/Prop 3.1, Giambelli, vertex operators) is derived from that definition by direct matrix/determinant manipulation (Lemma 3.2 on minors of mutually-inverse matrices H,E with HE=Id, eq. 3.12; Corollary 3.1; Theorem 3.1). The proof method throughout is **elementary determinant/minor algebra** (expanding along rows, matching minors of inverse triangular matrices) — **not** Lindström–Gessel–Viennot, and not an explicit Wick's-theorem combinatorial expansion of a fermion product. (LGV is not mentioned anywhere in the paper.)

Proof skeleton of generalized Giambelli (Thm 3.1, the sharpest general statement): write s_λ as a minor of the bi-infinite matrix H(ℋ_{bp}=h^{(p)}_{−b}); its complementary minor in the inverse matrix E (ℰ_{pa}=(−1)^{a−p}e^{(−p)}_{−a}) is, by the minor-complementation Lemma 3.2 (for AB=c·Id, minors of A and complementary minors of B agree up to sign), exactly the determinant of e's in Frobenius/Giambelli form — giving s_{(α|β)} = det[e^{(i)}_{j−μⱼ}] in the "elementary" dual form (Cor 3.1), then the fully general mixed form (3.14) by the same row/column bookkeeping.

## (3) Precise statement matching BHKW's det(h) formula, and the lemma chain

**This is the match, found in §4, "classical symmetric functions" subsection, NOT in the generalized §3 machinery:**

  s_{μ/λ} = det[h_{μᵢ−λⱼ−i+j}]_{1≤i,j≤n}  (eq. 4.6)

derived from: scalar product ⟨s_λ,s_μ⟩=δ_{λμ} on symmetric functions, adjoint operator D_f defined by ⟨D_f g,w⟩=⟨g,fw⟩, setting D_λ:=D_{s_λ}; then ⟨D_λ s_μ, s_ν⟩ = ⟨s_μ, s_λ s_ν⟩ gives D_λ s_μ = s_{μ/λ} by definition of skew Schur functions, and **(4.6) is stated as the already-known classical determinant formula for s_{μ/λ}** (no proof given in this paper — treated as standard, presumably Macdonald I.(5.5) / (1.7)ff). This is literally BHKW's h_{λᵢ−μⱼ−i+j} formula (indices relabeled μ↔λ).

Lemma chain *they do* supply, building toward vertex-operator form of D_λ (not the determinant itself): generating functions H(u)=Σh_ku^k, E(u)=Σe_ku^k and their adjoints DH(u)=ΣD_{h_k}u^k, DE(u)=ΣD_{e_k}u^k, expressed via power-sum derivatives: DH(u)=exp(Σ∂_{p_k}uᵏ/k), DE(u)=exp(−Σ∂_{p_k}(−u)ᵏ/k) (using D_f=φ(∂_{p₁},∂_{p₂},…) when f=φ(p₁,2p₂,…)).

## (4) Cleanest lemma(s) for a direct Lean target

Two candidates, serving different purposes:

- **For the bare determinant identity itself** (what BHKW's Cor 1.5 literally needs): eq. (4.6), s_{μ/λ} = det[h_{μᵢ−λⱼ−i+j}]_{1≤i,j≤n}. This paper does not supply a from-scratch proof — cite Macdonald directly for that if you want the determinant fact alone; it is standard and well-formalizable (e.g. via the dual Jacobi–Trudi / Lindström–Gessel–Viennot or Wick's theorem route in any standard reference).

- **For the "commuting operators ⇒ collapse into the determinant" mechanism** (closest analogue to what BHKW's transfer-matrix argument is doing), the single cleanest quotable lemma is **Proposition 4.1(2)**, eq. (4.3):
  ψ_{λ_l+l}…ψ_{λ₂+2}ψ_{λ₁+1}(1) = s_λ z^l
  — i.e., a *product of single-row creation (vertex) operators applied to the vacuum assembles the full multi-row Schur function*. This is the direct structural analogue of BHKW's "product of commuting single-row transfer matrices = det(h)" collapse: one operator per row, composed, equals the determinant-defined object. If the Lean proof route is "define single-row vertex operators ψₖ by (4.1): ψₖ(s_λzᵐ) = s_{(k−m−1,λ)}z^{m+1}, show the Clifford commutation relations hold (Prop 4.1(1)), then iterate (4.1) ℓ times to build up λ row by row," (4.1)+(4.3) is the exact lemma pair to target. Proof of (4.1)/(4.2) is "a direct check on the basis elements {s_λzᵐ}" expanding the defining determinant (3.5) along its first row — mechanical, Lean-friendly.

- Generating-function (vertex operator) closed forms, if the Lean development wants the full VOA-style package: (4.7)–(4.11),
  Ψ(u,m) = u^{m+1}z·H(u)·DE(−1/u),  Ψ*(u,m) = u^{−m}z^{−1}·E(−u)·DH(1/u),
  and in power-sum/exponential form
  Ψ(u,m) = u^{m+1}z·exp(Σ_{j≥1} p_j u^j)·exp(−Σ_{j≥1} (∂_{p_j}/j) u^{−j}),
  Ψ*(u,m) = u^{−m}z^{−1}·exp(−Σ_{j≥1} p_j u^j)·exp(Σ_{j≥1} (∂_{p_j}/j) u^{−j}).
  These factor cleanly into "multiplication part" × "differentiation part" — useful if Lean needs the Bernstein-operator presentation, but likely more machinery than the collapse step requires.

## (5) Connection to a lattice/six-vertex model

**None.** "Vertex operator" here means the VOA/boson-fermion sense (generating function built from exponentials of Heisenberg generators), unrelated to transfer matrices of a 2D lattice model. The word "vertex" is purely terminological overlap with BHKW's six-vertex model — no R-matrix, no lattice, no Yang–Baxter equation anywhere in this paper. (The companion literature on genuine lattice/transfer-matrix routes to Jacobi–Trudi that *is* directly relevant — Brubaker–Bump–Friedberg, Bump–McNamara–Nakasuji on YBE, Korff's cylindric/asymmetric six-vertex papers — are the other PDFs already in this `papers/` directory; this one is a different, purely algebraic/VOA route.)

## (6) Convention mismatches vs BHKW

- BHKW's h_n(a|b) is defined via ∏ᵢ(1+zbᵢ)/(1−zaᵢ) = Σ zⁿhₙ(a|b) — a **two-alphabet (supersymmetric) complete homogeneous symmetric function**. This is exactly a classical hₙ evaluated on a formal "super-alphabet" (aᵢ | −bⱼ) in Macdonald's sense; it fits directly into the **classical** §2–§4 theory of this paper (single family hₖ, no need for the generalized h_k^{(r)} apparatus of §3). Do not reach for the generalized (p)-indexed machinery to formalize BHKW Cor. 1.5 — it is designed for genuinely different generalizations (Lie-algebra characters J_a, shifted Schur functions, recurrence-indexed symmetric functions) and is overkill/wrong tool here.
- Index convention: this paper's skew formula (4.6) is s_{μ/λ}=det[h_{μᵢ−λⱼ−i+j}], BHKW's is s_{λ/μ}=det(h_{λᵢ−μⱼ−i+j}) — same formula with μ,λ swapped; purely notational, not a mathematical mismatch.
- This paper works over an abstract polynomial ring B with an *assumed* linear-independence/basis property for {s_λ} (needed to even state the determinant identity as a *definition*); BHKW instead *start* from an explicit generating function and presumably must independently verify (or already know, citing Macdonald) that the resulting hₙ(a|b) satisfy the genuine classical Jacobi–Trudi theorem (not just a definitional identity) — i.e. for Lean purposes you likely want the classical Jacobi–Trudi *theorem* (proved via, e.g., LGV or minors of a Toeplitz-like matrix as in Macdonald), which this paper does not supply a proof of; it only supplies the *fermionic/operator restatement* of it once granted.

## Summary verdict for the formalization

- For the literal determinant fact BHKW need: this paper is **MEDIUM** — it states exactly the right formula (4.6) but cites it as known rather than proving it; go to Macdonald or a paper with an actual JT proof (LGV-style or minor-swap) for the base theorem.
- For the "commuting operators collapse into a determinant" *proof strategy* (closest in spirit to what BHKW's transfer-matrix argument needs formalized): **HIGH** — eqs. (2.1)–(2.3) [Clifford relations], (3.5) [determinant-as-definition], (4.1)–(4.3) [single-row vertex operator iterated to build s_λ], and the minor/inverse-matrix proof technique (Lemma 3.2) give a fully explicit, mechanically checkable toolkit that mirrors exactly the shape of claim needed ("product of simple row-operators = big determinant"), modulo swapping their abstract-ring setup for BHKW's concrete lattice-model transfer matrices.
