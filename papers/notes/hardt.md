# Notes on Hardt, "Lattice Models, Hamiltonian Operators, and Symmetric Functions" (arXiv:2109.14597v3)

Context: Hardt is a BHKW ([11] = Brubaker–Buciumas–Bump–Gustafsson in Hardt's refs) co-author. This paper develops the Hamiltonian-operator / Fock-space machinery underlying the transfer-matrix side of BHKW's six-vertex ↔ (skew) Schur theorem. The relevant "classical" (n=1, no charge) specialization of Hardt's Sections 2–6 is directly the machinery needed for BHKW Corollary 1.5. Sections 7–11 (charge, q-Fock space, metaplectic LLT) are the q-deformed generalization — not needed for the finite classical Jacobi–Trudi/Schur target, but useful context.

**Overall relevance: HIGH** for Sections 2–6 (exact Fock-space formalism, Wick's theorem, Jacobi–Trudi via determinant of ⟨μ|e^{H}|λ⟩, free-fermion criterion, domain-wall partition function = Schur function). **LOW** for Sections 7–11 (charge/q-Fock space machinery for metaplectic LLT — orthogonal to BHKW's finite classical six-vertex result).

---

## (1) Boltzmann weights; parametrization; relation to BHKW's weights

Six-vertex model 𝔖 (Figure 1, §3, p.14): spins ∈ {+,−}; − indicates particle. Row parameters x_i, y_i, A_i, B_i. Vertex weights (per row i):

- a₁⁽ⁱ⁾ = A_i   (vertex ++/++, "no particle passes")
- a₂⁽ⁱ⁾ = y_i A_i B_i   (vertex −−/−−)
- b₁⁽ⁱ⁾ = A_i B_i
- b₂⁽ⁱ⁾ = x_i A_i
- c₁⁽ⁱ⁾ = (x_i+y_i) A_i B_i
- c₂⁽ⁱ⁾ = A_i

(See Figure 1 for which spin-configuration each symbol denotes — standard six-vertex alphabet, a/b/c types, horizontal in/out ± and vertical in/out ±.)

Free-fermion condition (eq. right before Fig 1, §3 intro):
  a₁⁽ⁱ⁾a₂⁽ⁱ⁾ + b₁⁽ⁱ⁾b₂⁽ⁱ⁾ = c₁⁽ⁱ⁾c₂⁽ⁱ⁾   for all i.
Hardt's 𝔖 weights satisfy this identically: y_iA_i²B_i + x_iA_i²B_i − (x_i+y_i)A_i²B_i = 0 (p.15). Conversely *any* free-fermion weight set can be reparametrized this way: set A_i := a₁⁽ⁱ⁾, B_i := b₁⁽ⁱ⁾/a₁⁽ⁱ⁾, x_i := b₂⁽ⁱ⁾/a₁⁽ⁱ⁾, y_i := a₂⁽ⁱ⁾/b₁⁽ⁱ⁾ — so 𝔖(x,y,A,B) is the *universal* free-fermionic six-vertex family (4 row parameters). There is a dual family 𝔖* (Figure 2) with weights A_i⁻¹, x_iA_i⁻¹B_i⁻¹, A_i⁻¹B_i⁻¹, y_iA_i⁻¹, (x_i+y_i)A_i⁻¹, A_i⁻¹B_i⁻¹ — related to 𝔖 by explicit lattice transformations (Props 3.2–3.4, Cor 3.5): 180° rotation + vertical-spin flip + weight rescaling by A_i²B_i turns 𝔖 into 𝔖*.

Boundary conditions (p.15): N rows (bottom to top), M+1 columns (0..M, M≥max(λ₁,μ₁)); **left/right boundary edges are all +**; bottom boundary edges − on parts of λ, top boundary edges − on parts of μ. (This "empty side boundary" convention — not domain-wall — is what connects most directly to Hamiltonians; domain-wall boundary is treated separately in §6, see (5)/(6) below.)

Relation to BHKW: BHKW's asymmetric six-vertex free-fermion weights ω1=ω3=ω6=1, ω2=b_i, ω4=a_i, ω5=a_i+b_i correspond to a *normalized* slice of Hardt's 4-parameter family (A_i=B_i=1, i.e. a₁=c₂=1, giving a₂=y_i, b₁=1, b₂=x_i, c₁=x_i+y_i — matching BHKW's (ω1,…,ω6) up to renaming x_i↔a_i, y_i↔b_i). This is exactly the "Theorem 4.1 / Prop 4.2 with A_i=B_i=1" reduction Hardt does to simplify computations (p.19, "Set A_i=B_i=1 for all i"). **Convention check needed**: verify BHKW's labeling of which spin configuration is ω1 vs ω6 etc. matches Hardt's a₁ vs c₂ before reusing weight tables directly in Lean.

## (2) R-matrix / Yang–Baxter — NOT the proof method used for the *classical* (n=1) six-vertex result

Important structural point: Hardt's Theorem 4.1 (classical 𝔖 matches a Hamiltonian) is proved **without invoking the Yang–Baxter equation** — the proof uses Wick's theorem + direct computation of generating functions (branching argument via Miwa transform, see (4) below), not R-matrices. YBE/R-vertices only appear in **Section 9 (charged models)**, where they are the tool for the *solvability criterion* (Theorem 9.1), and that is for the charge-deformed (q-Fock) model, not the finite classical target. So: **no exact Hamiltonian = log-derivative-of-transfer-matrix statement is given for the n=1 case via YBE** — instead the match is a direct identity Z(𝔖) = ⟨μ|e^{H}|λ⟩ (eq. (7)/(10), see below), proved by Wick's theorem and an explicit matching of generating functions H(t) on both sides (Lemma 4.3, 4.4). For Lean purposes this is good news: **the finite-case proof path avoids YBE entirely.**

(For charged/q-deformed case: Yang–Baxter solvability is Theorem 9.1 — two cases, generalized-free-fermion condition (Table 1 R-weights) or the degenerate condition (26)+(27) (Table 2). Not needed for the finite classical target but documents how YBE *would* enter a q-deformed Lean formalization later.)

## (3) Transfer-matrix / Hamiltonian-operator definitions, commutation, operator formalism

Fock space 𝓕 (§2.2, p.7): Clifford algebra A = ⟨ψ*_i, ψ_i | i∈ℤ−½⟩ with ψ_iψ_j+ψ_jψ_i=0, ψ*_iψ*_j+ψ*_jψ*_i=0, ψ_iψ*_j+ψ*_jψ_i = δ_{i,j}. Basis vectors indexed by strict partitions λ:
  |λ⟩ := ψ*_{λ₁−½}ψ*_{λ₂−½}⋯ψ*_{λ_n−½}|0⟩,   ⟨λ| dual similarly.
Vacuum expectation value ⟨a⟩ := ⟨0|a|0⟩ (bilinear form 𝓕*⊗_A𝓕 → ℂ, ⟨λ|μ⟩=δ_{λμ}).

Current operators: J_n = Σ_{i∈ℤ−½} :ψ*_{i−n}ψ_i:, generating Heisenberg algebra ℋ=⟨J_m⟩, [J_m,J_n]=mδ_{m,−n}.

**Hamiltonian operator**: fix parameters s_k (k≠0); H_± = Σ_{k≥1} s_{±k}J_{±k}; e^{H_±} = Σ_m H_±^m/m!. With N "colors" of parameters s_k^(j), H_± = Σ_j φ_{±j}, φ_{±j}=Σ_k s_{±k}^{(j)}J_{±k} — all φ_j commute (key point: lets you factor e^H as a product e^{φ_N}⋯e^{φ_1}, giving the **branching/Miwa-transform argument**, Prop 10.1 proof style, p.22: ⟨μ|e^{H_+}|λ⟩ = Σ_{ν₁,…,ν_{N−1}} Z(𝔖¹_{ν_{N-1}/μ})⋯Z(𝔖¹_{λ/ν₁}) = Z(𝔖^N_{λ/μ}) — i.e. the N-row transfer matrix factors as a product of N single-row ("N=1") matrices, each of which is handled by Lemma 4.3/4.4.)

**Transfer matrix T** (row operator) defined by matching: ⟨μ|T|λ⟩ := Z(𝔖_{λ/μ}) for N=1 (p.18). The content of Theorem 4.1 is that T = e^{H_+} up to parameter dictionary (9), i.e. the Hamiltonian's time-evolution (one application of e^{H_+}) *literally equals* one row of the lattice transfer matrix.

**Matching condition** (eq. (7), the central "Hamiltonian = transfer matrix" definition, p.18):
  Z(𝔖_{λ/μ}) = ∏_i A_i^{M+1}B_i^{ℓ(λ)} · ⟨μ|e^{H_+}|λ⟩   for all strict partitions λ,μ and all M,N.
General version (eq. 8): Z(𝔖_{λ/μ}) = * · ⟨μ|e^H|λ⟩, * any easily-computed function of the Boltzmann weights independent of λ,μ.

## (4) Chain of lemmas: partition function = (skew) Schur / Jacobi–Trudi — EXACT STATEMENTS

This is the cleanest and most directly Lean-relevant chain.

- **Wick's Theorem** (Prop 2.2, p.9):
  ⟨ψ_{i_1}…ψ_{i_r} e^{H_±} ψ*_{j_1}…ψ*_{j_s}⟩ = det_{1≤p,q≤r}⟨ψ_{i_p} e^{H_±} ψ*_{j_q}⟩  if r=s, else 0.

- Specialization giving h_k (Lemma 2.5, eq. (3)): h_k := Σ_{λ⊢k} z_λ⁻¹p_λ satisfies **h_k = ⟨(0)|e^{H_+}|(k)⟩**. (And e_k = ⟨(k)|e^{H_-}|(0)⟩, eq.(5).) These are the generalized power-sum/complete/elementary symmetric functions built from the s_k parameters (§2.3, notation p·k, h·k, e·k via the standard Newton-identity formulas).

- **σ_{λ/μ} := ⟨μ+ρ|e^{H_+}|λ+ρ⟩** is called the *generalized Schur function* ("τ-function"), ρ-shift ρ_ℓ=(ℓ−1,…,1,0) used to convert partitions to strict partitions.

- **Jacobi–Trudi / Jacobi-Trudi–Von Nägelsbach–Kostka identity** (Proposition 2.8, p.12) — proved by Wick's theorem applied directly to σ_{λ/μ}:
  σ_{λ/μ} = det_{1≤i,j≤ℓ} h_{λ_i−μ_j−i+j} = det_{1≤i,j≤ℓ} e_{λ'_i−μ'_j−i+j}.
  (Proof: write σ_{λ/μ} = ⟨0|ψ_{μ_ℓ−½}…ψ_{μ_1−3/2} e^{H_+} ψ*_{λ_1+ℓ−3/2}…ψ*_{λ_ℓ−½}|0⟩ and apply Wick directly — the matrix entries are h_{λ_i−μ_j−i+j} by eq.(3).)

- **Supersymmetric Schur function specialization** (§5.1, Macdonald's definition reused): with two parameter sets x=(x_1..x_n), y=(y_1..y_n),
  [x|y]^r := (x+y_1)(x+y_2)⋯(x+y_r);  A_λ := det((x_i|y)^{λ_j});  s_λ[x|y] := A_{λ+ρ}/A_ρ (supersymmetric Schur polynomial, reduces to ordinary s_λ[x] at y=0);
  h_r[x|y] := s_{(r)}[x|y], e_r[x|y] := s_{(1^r)}[x|y];
  s_{λ/μ}[x|y] := det_{1≤i,j≤ℓ} h_{λ_i−μ_j−i+j}[x|y] = det e_{λ'_i−μ'_j−i+j}[x|y]  (skew supersymmetric Schur, Jacobi–Trudi again).

- **Proposition 5.1** (key bridge lemma, attributed to Brubaker–Schultz [17, §A.3.2]):
  (a) if s_k^{(j)} = (1/k)(x_j^k+(−1)^{k−1}y_j^k), then ⟨μ+ρ|e^{H_+}|λ+ρ⟩ = s_{λ/μ}[x_1,…,x_n|y_1,…,y_n].
  (b) dual statement with e^{H_-}.

- **Corollary 5.2 — the finite-lattice-model = Schur-function theorem** (this is the direct analogue of BHKW Cor 1.5, p.23):
  Z(𝔖_{λ+ρ/μ+ρ}) = ∏_{i=1}^N A_i^{M+1}B_i^{ℓ(λ)} · s_{λ/μ}[x_1,…,x_n | y_1,…,y_n],
  and dually Z(𝔖*_{λ+ρ/μ+ρ}) = ∏ A_i^{−(M+1)}B_i^{−ℓ(λ)} · s_{λ/μ}[y|x].
  Rewritten directly in vertex-weight notation (eqs. (13)/(14), p.24):
  Z(𝔖_{λ+ρ/μ+ρ}) = ∏_i a₁⁽ⁱ⁾^{M+1−ℓ(λ)} b₁⁽ⁱ⁾^{ℓ(λ)} · s_λ[ b₂⁽¹⁾/a₁⁽¹⁾,…,b₂^{(N)}/a₁^{(N)} | a₂⁽¹⁾/b₁⁽¹⁾,…,a₂^{(N)}/b₁^{(N)} ].

- **Six-vertex LGV Lemma** (Proposition 5.4, p.24) — the free-fermion six-vertex analogue of Lindström–Gessel–Viennot, obtained essentially "for free" from Jacobi–Trudi applied to the lattice model directly:
  Z(𝔖_{λ/μ}) = det_{1≤i,j≤ℓ(λ)} Z(𝔖_{(λ_i)/(μ_j)}).
  (Setting y_i=0, A_i=B_i=1 recovers ordinary LGV / non-intersecting-paths Jacobi–Trudi; x_i=1 too gives unweighted path counts.)

- **Theorem 6.6 — domain-wall boundary conditions ⇒ Schur function (times extra factor)** (p.29; this is Hardt's analogue of BHKW's domain-wall partition function identity). Two equivalent closed forms are given:
  (A) "empty/empty" boundary (= Cor 5.2 restated).
  (B) "ρ_N^+/∅" (one-sided domain wall) boundary:
  Z(𝔖^{ρ_N^+/∅}_{λ+ρ/μ+ρ}) = [ ∏_i a₁⁽ⁱ⁾^{M+1−ℓ}b₁⁽ⁱ⁾^{ℓ+N} · s_{λ̃/μ̃}[b₂⁽¹⁾/a₁⁽¹⁾,…|a₂⁽¹⁾/b₁⁽¹⁾,…] ] / [ ∏_k c₁⁽ᵏ⁾ · ∏_{i<j}(a₁⁽ʲ⁾a₂⁽ⁱ⁾+b₁⁽ʲ⁾b₂⁽ⁱ⁾) ]
  with (C),(D) the symmetric/doubled versions. **Theorem 1.2 of the paper's abstract (full domain-wall both sides) = this expressed as "a supersymmetric Schur polynomial times an extra factor, and as a Schur polynomial times a different extra factor" — both extra factors are explicit products of Boltzmann weights independent of λ,μ.**

- **Corollary 6.8 / Berele-Regev + Tokuyama's formula correction** (p.30–31): using the supertableau formula (17) for s_λ[x|y] and the Berele–Regev identity, Hardt derives
  Z_λ = ∏_i (a₁⁽ⁱ⁾)^{M+1−N} c₂⁽ⁱ⁾ · ∏_{i<j}(a₁⁽ʲ⁾a₂⁽ⁱ⁾+b₁⁽ʲ⁾b₂⁽ⁱ⁾) · s_τ[b₂⁽¹⁾/a₁⁽¹⁾,…,b₂^{(N)}/a₁^{(N)}]
  — this **corrects an error in Brubaker–Bump–Friedberg [15, Thm 9]** (the circular proof issue: they dropped c₂-type vertices incorrectly when normalizing weights; Hardt's §6.3 explains exactly why the naive argument is circular and fixes the power of a₁⁽ⁱ⁾). This specializes to the classical Tokuyama formula (Gelfand–Tsetlin sum = Schur function × deformed denominator) for Γ-weights.

## (5) Cleanest finite/combinatorial lemma — direct Lean target

**Proposition 2.8 (Jacobi–Trudi via Wick's theorem)** combined with **Proposition 5.1(a)** is the single cleanest finite statement to target:

  ⟨μ+ρ|e^{H_+}|λ+ρ⟩ = det_{1≤i,j≤ℓ} h_{λ_i−μ_j−i+j}[x|y] = s_{λ/μ}[x_1,…,x_n|y_1,…,y_n],

combined with the six-vertex evaluation **Corollary 5.2**:

  Z(𝔖_{λ+ρ/μ+ρ}(x,y,1,1)) = s_{λ/μ}[x_1,…,x_n|y_1,…,y_n]   (A_i=B_i=1 case — matches BHKW's weight normalization exactly).

This is literally "finite six-vertex partition function = det(h_{λ_i−μ_j−i+j}) = skew Schur polynomial" — BHKW Corollary 1.5 itself, modulo the y=0 (ordinary, non-supersymmetric) specialization and the R-matrix/transfer-matrix commutation argument BHKW uses instead of Wick's theorem. **For a Lean formalization avoiding the full Fock-space/Clifford-algebra apparatus**, the most tractable route is probably:
  (a) prove the finite Lindström–Gessel–Viennot-style determinant identity directly combinatorially (non-intersecting lattice paths ↔ Jacobi–Trudi, i.e. Prop 5.4 / classical LGV, Y_i=0,A_i=B_i=1 specialization) — this sidesteps Clifford algebras entirely and is pure finite combinatorics;
  (b) separately handle the free-fermion/Boltzmann-weight bookkeeping (6-vertex weights ↦ h_k[x|y] generating function, Lemma 4.3's explicit rational-function computation H(t) = (1+yt)/(1−xt)) as a lemma about formal power series / generating functions, which is finite algebra, not operator theory.

## (6) Lattice/boundary conventions; partition↔state encoding

- Spins ∈ {+,−}; **− = particle present**, + = no particle (p.14; opposite convention is possible elsewhere in the literature — flag for BHKW comparison, see (7)).
- Rows 1..N bottom-to-top; columns 0..M left-to-right (M ≥ max(λ₁,μ₁)); M+1 columns total (so "column 0..M" means M+1 slots — off-by-one trap for Lean indexing).
- **𝔖 boundary** (§3): left/right edges always +; bottom edges − exactly at parts of λ (bottom row, so smaller row index = bottom); top edges − exactly at parts of μ. Partition λ (resp. μ) ↔ the *set of column positions* where a − spin sits on the boundary (not a multiset/composition — this is why λ must be a *strict* partition, or rather after ρ-shifting a general partition becomes a strict one occupying distinct column positions 2.1).
- ρ-shift (Def 2.1, Lemma 2.1): λ±ρ := (λ_1±(ℓ−1), λ_2±(ℓ−2), …, λ_ℓ±0). λ is a partition ⟺ λ+ρ is a strict partition. This shift is how Jacobi–Trudi (stated for strict partitions / Maya-diagram positions) connects to ordinary partitions λ,μ in Cor 5.2/Theorem 6.6.
- Particle diagram / Maya diagram encoding (p.7): a strict partition λ = (λ₁>λ₂>…>λ_ℓ) ↔ the vector |λ⟩ = ψ*_{λ₁−½}⋯ψ*_{λ_ℓ−½}|0⟩, pictured as filled/unfilled circles at half-integer positions ...,−3/2,−1/2,1/2,3/2,... (filled where a part sits, standard "staircase stabilizes to all-filled on the negative side, all-empty on the positive side" Maya diagram, matching the usual partition↔Maya/fermion correspondence used across this literature, e.g. Naprienko, Korff).
- **Domain-wall boundary** (§6.1–6.2) is NOT the default; it's built by extra creation/annihilation operators e^{Φ_i} (Prop 6.1) acting at columns M+1 and −1, essentially padding the empty-boundary model with "ghost vertices," then correcting by dividing out their weight (the c₁/c₂-type ghost vertex factors, Lemma 6.4/Prop 6.5 give L(N), R(N) as explicit products over row parameters — these are exactly the kind of "simple factor" that BHKW's domain-wall normalization needs).

## (7) Convention mismatches vs BHKW — what to double check before reuse

- **Row vs column parameters**: Hardt's models depend on ROW parameters x_i,y_i,A_i,B_i only (no column parameters) — explicitly flagged (p.5, Author's Note 2021) as the main difference from Aggarwal–Borodin–Petrov–Wheeler [2]'s independent free-fermionic six-vertex paper, which uses column parameters. **Check which convention BHKW 2612.07760 actually uses** — if BHKW has column parameters (a_i per column, not per row), Hardt's results don't transfer verbatim; the "same" free-fermion condition and Jacobi–Trudi structure should still hold by a row/column transpose of the lattice, but statement translation is needed.
- **Supersymmetric vs ordinary Schur**: Hardt's natural output is the *supersymmetric* skew Schur function s_{λ/μ}[x|y] (two parameter families x,y), which reduces to the ordinary skew Schur polynomial s_{λ/μ}(x) only at y=0. BHKW Corollary 1.5 as stated by the team lead is the **ordinary** (not supersymmetric) skew Schur polynomial with a SINGLE combined parameter set a,b entering via ∏(1+zb_i)/(1−za_i) — this exactly matches Hardt's h_k[x|y] generating function H(t)=Σh_k t^k with S(t)=log H(t), i.e. BHKW's a_i,b_i ARE Hardt's x_i,y_i (not an x vs y=0 degenerate case) — so the "ordinary Schur polynomial" language in BHKW's statement should really be read as Hardt's "supersymmetric Schur polynomial" s_{λ/μ}(a|b) (Macdonald's notation, which BHKW's Cor 1.5 statement literally uses: s_{λ/μ}(a|b), matching Hardt's s_{λ/μ}[x|y] up to notation (a|b) vs [x|y]). **No mismatch here** — good, this is reassuring: the team lead's problem statement already uses Macdonald's (a|b) notation for supersymmetric Schur, consistent with Hardt.
- **det formula indexing**: BHKW's det(h_{λ_i−μ_j−i+j}) matches Hardt's Prop 2.8 exactly (same index convention i,j from 1 to ℓ, same −i+j shift). Good sign of a clean match.
- **Weight labeling**: Hardt's six weights a₁,a₂,b₁,b₂,c₁,c₂ (two of each of the 3 types a/b/c, by horizontal spin in/out) vs BHKW's ω1..ω6 — the correspondence (a₁=ω?, …) needs to be nailed down by comparing vertex pictures (Figure 1 in Hardt vs BHKW's figure) since numbering conventions for six-vertex types are not universally standardized (sometimes c1/c2 are the "non-free-fermion-breaking" vertices, sometimes a1/a2 are). Given BHKW's stated weights ω1=ω3=ω6=1, ω2=b_i, ω4=a_i, ω5=a_i+b_i — three of six weights equal to 1 is a stronger normalization than Hardt's generic 4-parameter (A_i,B_i,x_i,y_i) family. Setting A_i=B_i=1 in Hardt's family gives a₁=1, a₂=y_i, b₁=1, b₂=x_i, c₁=x_i+y_i, c₂=1 — **three weights equal to 1** (a₁,b₁,c₂), matching BHKW's count of three unit weights. So the identification is a₁↔ω1 or ω3 or ω6, b₁↔ (another of ω1,ω3,ω6), c₂↔ (the last one), a₂=y_i↔ω2=b_i, b₂=x_i↔ω4=a_i, c₁=x_i+y_i↔ω5=a_i+b_i. **This fixes x_i=a_i, y_i=b_i (Hardt's x,y ARE BHKW's a,b directly, not swapped)** — worth confirming against the actual vertex pictures (which spin configuration ω2 vs ω4 denotes) before committing to this in Lean, but the algebra lines up.

## Summary of what's reusable for the Lean formalization

1. The **Jacobi–Trudi-as-Wick's-theorem-determinant** proof (Prop 2.8) is elegant but routes through Clifford algebra / infinite wedge formalism — heavy for Lean. The **LGV-lemma route** (Prop 5.4, classical non-intersecting paths) proves the same determinant identity by pure finite combinatorics and is likely the better Lean target.
2. Hardt's Theorem 4.1 + Lemma 4.3/4.4 give an alternative, self-contained *finite* proof that the N=1-row transfer matrix generating function H(t) = (1+yt)/(1−xt) matches h_k[x|y]'s generating function exp(S(t)) — a clean finite rational-function computation (p.19-20), no infinite Fock space needed for this half once Prop 5.1 is granted. Could be ported as a standalone Lean lemma about generating functions.
3. Theorem 6.6 and Cor 6.8 (domain-wall, Berele–Regev correction) are the closest analogue to BHKW's actual domain-wall partition function statement, and come with an explicit warning about a documented error in [15]'s proof of the same type of statement — worth being careful about which boundary convention (empty-side vs domain-wall) BHKW actually formalizes, since the extra normalizing factor differs between them (Hardt gives it exactly, eq. (18)).
4. Sections 7–11 (charge, q-Fock space, metaplectic LLT, YBE solvability criterion) are not needed for the finite/classical target but are the natural next layer if the project later moves to q-deformations (LLT polynomials) — flagged LOW relevance for now, revisit if project scope expands.
