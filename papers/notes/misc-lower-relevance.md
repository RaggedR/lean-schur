# Triage notes: Borodin–Wheeler, Foda–Wheeler, Wan–Wang

Target: finite six-vertex model → skew Schur polynomial (BHKW, Cor 1.5),
`Z_{λ/μ}(a|b) = s_{λ/μ}(a|b) = det(h_{λᵢ−μⱼ−i+j}(a|b))`.

## 1. Borodin–Wheeler, "Nonsymmetric Macdonald polynomials via integrable vertex models" (1904.06804)

**Relevance: MEDIUM** — higher-rank coloured vertex model machinery that specialises
to the honest (uncoloured) six-vertex model at rank n=1, but the paper's actual target
is nonsymmetric Macdonald polynomials, not skew Schur determinants.

1. **R-matrix / YBE.** Eq (3.1)–(3.5): fundamental 𝔰𝔩ₙ₊₁ R-matrix for U_t(𝔰𝔩̂ₙ₊₁),
   explicit weights tabulated in (3.5). At rank n=1 these five weights reduce to the
   textbook stochastic six-vertex weights
   `1, t(1−z)/(1−tz), (1−z)/(1−tz), (1−t)/(1−tz), (1−t)z/(1−tz)`
   — i.e. this is literally the generic (not free-fermion-specialised) six-vertex
   R-matrix, parametrised by (t, z) rather than BHKW's (aᵢ, bᵢ). Useful as a
   cross-check of YBE in a different but equivalent convention; not directly reusable
   as stated since BHKW already fixes the free-fermion point ω1=ω3=ω6=1.
2. **Transfer-matrix / row-operator commutation.** §1.2–1.3: row operators 𝒞ᵢ(x) built
   by horizontally concatenating vertices (Fig. 1); satisfy exchange relation (1.4)
   `𝒞ᵢ(x)𝒞ⱼ(y) = (x−ty)/(x−y)·𝒞ⱼ(y)𝒞ᵢ(x) − (1−t)y/(x−y)·𝒞ⱼ(y)𝒞ᵢ(x)` — derived purely
   from YBE applied once to the product of two Lax matrices. **This proof pattern
   (YBE on one R-matrix insertion ⇒ global row/transfer-matrix commutation) is the
   generic template for the "commuting transfer matrices ⇒ Jacobi–Trudi" step in
   BHKW**, and is worth mirroring in the Lean proof architecture even though the
   concrete weights differ.
3. **Partition function = symmetric-function identity.** Theorem 1.3 / eq (1.8):
   `Ω_μ(q,t)⟨𝒞₁(x₁)···𝒞ₙ(xₙ)⟩_μ = f_μ(x₁,…,xₙ;q,t)` (nonsymmetric Macdonald, not Schur).
   Combinatorial match to Haglund–Haiman–Loehr tableau formula (1.9) is proved, but
   via a highly nontrivial *bijective* argument (Prop 1.2, Prop 4.17) — not a
   determinant identity, so no direct Jacobi–Trudi analogue to lift.
4. **Clean finite Lean target candidate:** none beyond the YBE identity itself (already
   covered by BHKW's own six-vertex R-matrix) — no small lemma here that isn't
   already more directly available in BHKW or the free-fermion-point papers.
5. **Convention notes vs BHKW:** uses reversed-alphabet convention (§2.2, Def 2.2) and
   two separate parameters (q boundary, t bulk) vs BHKW's single bulk parameter set
   {aᵢ,bᵢ}; compositions μ rather than partitions λ/μ; cylinder picture (Fig. 2) is
   the same topological device BHKW uses for its partition function, but drawn with
   n colours instead of BHKW's single-colour paths with inhomogeneities aᵢ,bᵢ.

## 2. Foda–Wheeler, "Hall–Littlewood plane partitions and KP" (0809.2138)

**Relevance: LOW.** This is a free-fermion Fock-space / vertex-operator (KP
τ-function) derivation of Hall–Littlewood plane-partition generating functions —
no finite lattice, no R-matrix, no YBE, no transfer matrix acting on a finite tensor
space, no determinant = partition-function identity for skew Schur/Hall–Littlewood.
The skew Hall–Littlewood identity (eq 36–37: `Γ₋(z,t)|μ⟩ = Σ_{λ≻μ} P_{λ/μ}(z,t)|λ⟩`)
is the closest structural analogue to BHKW's skew Schur partition function, but it's
proved via infinite t-deformed fermion anti-commutation relations (§1) acting on
semi-infinite Maya-diagram states, not via a finite six-vertex transfer matrix.
Machinery is a different (vertex-operator/Fock-space) route to the same symmetric
functions, not directly portable into a finite-vertex Lean formalization. Nothing
here is a smaller or more tractable version of what BHKW already supplies.

## 3. Wan–Wang, "Lectures on spin representation theory of symmetric groups" (1110.0263)

**Relevance: LOW (confirmed, dismiss).** Entirely about spin/projective
representations of 𝔖ₙ, the Hecke–Clifford superalgebra, Schur Q-functions, spin
Kostka polynomials, and Schur–Sergeev duality with 𝔮(n). No six-vertex model, no
R-matrix/YBE, no transfer matrices, no Jacobi–Trudi-type determinant for ordinary
or skew Schur polynomials. Type B/spin representation theory is orthogonal to the
finite six-vertex → type-A skew Schur formalization task. No reusable content.
