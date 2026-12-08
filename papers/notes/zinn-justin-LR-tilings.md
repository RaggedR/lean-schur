# Zinn-Justin, "Littlewood–Richardson coefficients and integrable tilings" (arXiv:0809.2392)

Read in full (30 pp). Notes keyed to the BHKW finite-six-vertex Lean formalization task.

## 0. What this paper actually is

Not a six-vertex model paper in BHKW's sense. It is a **triangular-lattice tiling model**
(8 tile types α±, β±,0, γ±,0 built from two triangles glued into a rhombus — Fig. 1), used to
re-derive LR-coefficient formulae of Knutson–Tao (puzzles, [10]/[11]) via **free-fermion Fock
space + transfer matrices + Yang–Baxter**, not via the asymmetric six-vertex R-matrix at the
free-fermion point directly. The six-vertex connection is only historical/structural (model is
"equivalent to" square-triangle random tiling, App. A), never used computationally in the paper.
This is BHKW's reference [40] because KT puzzles count LR coefficients and this paper gives the
integrability proof of the puzzle rules — not because it shares BHKW's R-matrix.

## (1) Boltzmann weights — tiling model, not six-vertex

Edges carry one of 3 (or 4) states: `−` (green line), `+` (red line), `0`/`0̃` (empty — two
"flavors" of empty depending on context, only relevant to the γ-tiles). Fig. 1 lists 8 paired
tile types:
- `α−, α+`: single green / single red line crossing a triangle, boundary tiles.
- `β−, β+, β0`: a rhombus (two triangles) where green and red lines interact — these always
  occur as the matched pair β±/β0 on adjacent triangles (dotted-line pairing in Fig. 1).
- `γ−, γ+, γ0`: *extra* tiles (not in the original model of Knutson–Tao [10]; ZJ "extends it
  slightly" by adding these) allowing green/red lines to pass each other without the usual
  interaction (simple crossing, or reversed-direction moves) — needed later for the
  "deformed"/inhomogeneous transfer matrices T̃±(u).

No scalar Boltzmann weight ω assigned to basic tiles in the *homogeneous* model (§2); weights
appear only once the **R-matrix** is defined in §4 with spectral parameter `x` (see (2) below),
and in the **inhomogeneous model** of §6 where spectral parameters `xᵢ`, `yᵢ`, `zᵢ` are attached
to lines and the weight of a crossing is `xᵢ − yⱼ` (§6.1, Fig. 9 caption) — this is the direct
analogue of BHKW's `aᵢ`, `bᵢ` parametrizing rapidities per row.

**Relation to BHKW's weights:** BHKW's asymmetric six-vertex weights ω1=ω3=ω6=1, ω2=bᵢ, ω4=aᵢ,
ω5=aᵢ+bᵢ live on a *square* lattice with 6 vertex configurations in `End(ℂ²⊗ℂ²)`. ZJ's tiles live
on a *triangular* lattice with 8 (4 after γ-tiles are set aside) tile types, each built from a
pair of triangles. There is no direct weight-for-weight correspondence stated in this paper;
instead the **free-fermion transfer matrix T_free(u)** (§3.4, the object that directly produces
Schur functions, Lemma 1) is the bridge: ZJ's T_free(u) assigns weight `u` to each rightward
move of a red line, which generates `h(x;u₁,...,uₘ/v₁,...,vₙ) = ∏(1+xvᵢ)/∏(1−xuᵢ)` — **this is
exactly BHKW's h_n(a|b) generating function**, `∏ᵢ(1+z·bᵢ)/(1−z·aᵢ) = Σ zⁿ hₙ(a|b)`, with ZJ's
`u` ↔ a single BHKW row-weight and ZJ's T_free the restriction of BHKW's full transfer matrix to
the free-fermion (non-interacting) regime. So: **ZJ's free-fermion sector (§3.4, not the tiling
model proper) is the real point of contact with BHKW, and it already assumes a single commuting
family with no Yang–Baxter needed (Remark 2, p.8) — YBE enters ZJ's paper only to extend from
plain Schur functions (free fermions) to the LR/puzzle (interacting-fermion) structure.**

## (2) R-matrix and Yang–Baxter — exact statement, how proved, and the 3×3 remark

**R-matrix (§4.1, Fig. 6, eq. 4.1).** Elementary block = rhombus made of 2 adjacent triangles
with edge labels in `{−,+,0}` (3 states, not 4 — the `0̃` label is absorbed/not needed here).
`R_{i,j,k,l}(x)`, a `3×3×3×3` tensor, i.e. as a matrix `R(x): ℂ³⊗ℂ³ → ℂ³⊗ℂ³` (eq 4.1, explicit
9×9 matrix with entries `1`, `x`, `0`). Only the **shaded tile pair** (weighted `x`) breaks the
otherwise-weight-1 tiles; which tile is shaded depends on which of 3 rotations of the rhombus is
chosen (the model is ℤ₃-rotation-symmetric in the triangular lattice — rotating 120° cycles which
tile-type gets the `x`-weight, giving 3 R-matrices used at different points, cf. also `R⋆(x)` in
§4.3, another 3×3×3×3 tensor for the *same-direction* commutation `[T̃±(u),T̃±(v)]=0`).

**Yang–Baxter equation — Proposition 1 (p.13), hexagon form:**
> Let x+y+z=0. Then (hexagon with `R(x)` type pieces arranged in two ways, Fig. caption)
> `[hexagon(x,y,z left orientation)] = [hexagon(y,x,z other orientation)]`
> for any boundary edge values, summing over internal (matching) tiles.

**Proof method — NOT railroad, NOT generic case-check over all 3⁶ boundary configurations.**
ZJ gives "a particularly compact version... suggested by A. Knutson" (p.13):
1. Note the equation is invariant under 120° cyclic rotation of (x,y,z) and the 6 edge labels
   (rotation ↔ cyclic permutation of variables; 180° rotation ↔ swapping LHS/RHS, since tile
   weights are 180°-rotation-invariant).
2. If no shaded tile appears on either side, the identity is **trivially true** (tile types
   distinguished only by the shading/weight, so with no shaded tiles both sides tautologically
   enumerate the same unweighted tiling count).
3. If shaded tiles *do* appear, one of the external boundary edges must be a specific sequence
   `−,+` read counterclockwise. Up to cyclic rotation there are only **3 possible boundary
   sequences**: (i) `−,+,−,+,−,+`, (ii) `−,+,+,−,+,+`, (iii) `−,+,−,+,−,+` [as printed, with
   note: cases (i),(ii) are 180°-rotation-invariant, so LHS=RHS is automatic (step 1); only case
   (iii) needs actual computation].
4. Case (iii) reduces, after the standard tile enumeration, to the single scalar identity
   `x + y + z = 0` — stated explicitly in the paper as a 3-term sum of weighted tile
   configurations equaling 0 (displayed equation, p.14, and again for `R⋆` in §4.3/App. A, p.29).

**This is the single finite/combinatorial lemma cleanest for Lean (see (5) below): the entire
YBE reduces, after symmetry reduction, to checking that three particular tiling-weight
enumerations sum to `x+y+z=0`, i.e. a finite polynomial identity, NOT an infinite or inductive
argument.** This is much more tractable than a brute 3⁶-case check and mirrors a "smart
symmetry + one scalar identity" proof strategy that should translate well to `decide`/`ring` in
Lean once the finite boundary-label enumeration is set up.

**BHKW's remark about a LARGER R-matrix in `End(ℂ³⊗ℂ³)` (their eq 4.1):** this is almost
certainly referring to exactly ZJ's `R(x)` of eq (4.1) above (9×9, i.e. acting on ℂ³⊗ℂ³, one
factor of 3 for each of the 3 edge-states `{−,+,0}`) — **not** a second independent R-matrix.
BHKW's own transfer matrix is the 2-state (`{0,1}`) asymmetric six-vertex R-matrix in
`End(ℂ²⊗ℂ²)` (4×4). ZJ needs the bigger 3-state space because the *tiling* model carries an
extra "empty" edge state absent from BHKW's plain path/no-path binary edges — **this is the
key structural difference**: ZJ's model is a 3-state ("green/red/empty") system because it is
tracking *two* interacting line colors plus vacancy on a triangular lattice, where BHKW's model
needs only "occupied/empty" (one color) on a square lattice since rows are processed one color
(one λ_i) at a time. The extra state is exactly what is needed to make LR (two-partition/skew)
combinatorics integrable in one shot, rather than BHKW's single-Schur-function free-fermion
setup. For a *purely* finite single-Schur (BHKW Cor 1.5, no LR coproduct) Lean target, you can
likely ignore ZJ's 3-state R-matrix entirely and only need ZJ's **free-fermion T_free(u)** and
Lemma 1 (next section) — the LR/puzzle machinery (§4–§6) is extra structure BHKW's finite
six-vertex result does not require.

## (3) Transfer/monodromy matrix and commutation

Two layers:
- **T_free(u), T̄_free(u)** (§3.4): the ordinary free-fermion transfer matrices (red lines move
  up / up-right with weight u; or green lines, mirror version). These commute among themselves
  for all u,v (Lemma 1, Remark 2) — this commutation is the free-fermion fact that directly
  underlies BHKW's Jacobi–Trudi determinant (see (4)).
- **T±(u) → T̃±(u)** (§3.5–3.6, §4.2): the *tiling-model* transfer matrices (with the extra
  γ-tiles), built as RTT-type objects `T^{a,b}_±(x)` labeled by boundary conditions `a,b ∈
  {−,+}`, with `T̃+(u) = T^{+,-}_−(u⁻¹)`, `T̃−(u) = T^{+,+}_+(u⁻¹)` etc (p.14). The **RTT
  relations** are derived by "unzipping" (repeated application of the hexagon YBE, Prop 1,
  moving an R-matrix insertion through a long product — standard integrable-systems technique,
  Fig. 7/the two displayed equation chains p.15) giving:
  - **Theorem 2** (p.15): `[T^{-,-}_+(x), T^{-,+}_-(y)] = [T^{-,-}_+(x), T^{+,+}_-(y)]
    = [T^{+,-}_+(x), T^{-,+}_-(y)] = [T^{+,-}_+(x), T^{+,+}_-(y)] = 0`.
  - **Theorem 3** (§4.3, p.16, via the second R-matrix `R⋆`): the matching same-sign
    commutations `[T^{-,-}_+(x),T^{-,-}_-(y)] = [T^{+,+}_+(x),T^{+,+}_-(y)]
    = [T^{+,-}_+(x),T^{+,-}_-(y)] = [T^{-,+}_+(x),T^{-,+}_-(y)] = 0`.
  - **Theorem 1** (p.12, central result, restated/proved by Thm 2+3): ALL of
    `T̃_ε(u), T̃_{ε'}(v), T` pairwise commute, ε,ε'∈{+,−}. This is the "two commuting families
    of transfer matrices" promised in the introduction.

## (4) Partition function = (skew) Schur / LR coefficient — the actual chain of reasoning

This is **not** proved via non-intersecting lattice paths (LGV) for the *interacting* part — LGV
is used only for the free-fermion base case:

- **Lemma 1 (p.8, proof via LGV):** `s_{λ/μ}(u₁,...,uₙ) = ⟨μ| ∏ᵢ T_free(uᵢ) |λ⟩` is proved by
  Lindström–Gessel–Viennot applied to the green lines, giving a determinant of single-line
  generating functions `h^{(i)}_j`, yielding exactly the **Jacobi–Trudi determinant**:
  `s_{λ/μ}(u₁,...,uₘ/v₁,...,vₙ) = det(h_{λⱼ−μᵢ−i+j}(u|v))_{1≤i,j≤λ'₁}`. This is the finite
  determinant identity — **directly BHKW's Cor 1.5 statement**, modulo notation
  (BHKW's `h_n(a|b)` = ZJ's supersymmetric `h_j(u.../v...)`).
- **Theorem 4 (p.16, the coproduct formula — LR coefficients from commuting transfer
  matrices, NOT from LGV or a tableau bijection):** the LR coefficients `c^λ_{μ,ν}` are defined
  purely algebraically as the expansion coefficients of `T^{2k}|λ⟩` in the "separated" basis
  `|μ⟩ ⊔ₖ |ν⟩` of the Fock space G (Lemma 4 + its Corollary, p.10). The proof chain is:
  1. Write `s_λ(u.../v...)` via Lemma 1 as a vacuum expectation of T_free/T̄_free.
  2. Replace T_free, T̄_free by T̃+, T̃− using Lemma 7 (`T̃_±(u)` restricted to the "no empty
     spots" subspace F agrees with T_free/T̄_free — a tiling-combinatorics identity, proved "by
     inspection", p.12).
  3. Insert a "fattening" trick: `⟨∅| = ⟨∅|⊔ₖ⟨∅|T^{2k}` (evolving the vacuum backwards in time
     by 2k steps returns the vacuum exactly, elementary finite check), then use the Theorem-1
     commutation to slide `T^{2k}` past the T̃± product.
  4. Apply the Corollary to Lemma 4 (existence/uniqueness of coefficients `c^λ_{μ,ν}` in
     `T^{2k}|λ⟩ = Σ c^λ_{μ,ν}|μ⟩⊔ₖ|ν⟩`, a purely linear-algebra/finite-support fact about G).
  5. Apply Lemma 6 (pushes T̃+ , T̃− through the ⊔ₖ-separated state onto its two factors
     individually, again "by inspection").
  6. Separate the bra-ket into a tensor product and apply Lemma 1 again (LGV) to each factor,
     landing on `s_λ(u.../v...) = Σ_{μ,ν} c^λ_{μ,ν} s_ν(u...) s_{μᵀ}(v...)`.
  7. Conclude by *uniqueness of expansion in the (dual) Schur basis* that `c^λ_{μ,ν}` are
     literally the Littlewood–Richardson coefficients (standard fact: `s_λ = Σ c^λ_{μ,ν} s_ν s_{μᵀ}`
     is one standard characterization of LR coefficients — ZJ invokes this as known, doesn't
     reprove it).

  So the chain is: **LGV (finite, elementary) for the free-fermion base case → algebraic
  "vacuum sandwich + commuting transfer matrix" manipulation (all finite, combinatorial Fock
  space identities, "by inspection") → identification with LR coefficients by uniqueness of
  Schur expansion.** No tableau bijection is used directly in this proof (tableaux/pipe dreams
  appear only in §5.2/§6.1 as an *alternative reading* of the same objects, for intuition and to
  connect to Knutson–Tao's own puzzle language, not as part of the proof).
- **§5.2 (p.18):** translates the infinite Fock-space picture back to the finite **triangle of
  size n = N+(λ) − N−(λ)** with boundary data (λ at bottom, μ,ν on the two upper sides), and
  identifies `c^λ_{μ,ν}` = number of **puzzle fillings** of that finite triangle — this
  re-derives the original Knutson–Tao puzzle-counting rule for LR coefficients, now *proved*
  rather than assumed.

## (5) Cleanest finite/combinatorial lemma for a direct Lean target

Two strong candidates, in increasing order of how close they sit to BHKW's actual Cor 1.5:

**(A) Best match to BHKW's target theorem — Lemma 1 (p.8):** the LGV-derived
Jacobi–Trudi/generating-function identity
```
h^{(i)}(x) = Σ_{j≥0} h_j^{(i)} x^j = ∏ᵢ(1+xvᵢ) / ∏ᵢ(1−xuᵢ),
s_{λ/μ}(u₁,...,uₘ/v₁,...,vₙ) = det(h_{λⱼ−μᵢ−i+j}(u.../v...))_{1≤i,j≤λ'₁}
```
is *exactly* BHKW's Cor 1.5 up to relabeling (`u`↔`a`, `v`↔`b`). ZJ's proof of this single lemma
(LGV + single-line generating function, p.8–9) is a strictly smaller, self-contained, and more
direct route to BHKW's finite result than anything involving the tiling model's YBE — **if the
Lean goal is literally BHKW Cor 1.5 and not the full LR/puzzle machinery, Lemma 1 alone
(bypassing all of §2–§6 tiling-model content) is the right-sized target**, and LGV-style
determinant lemmas of exactly this shape already exist in Mathlib's combinatorics library
(`Mathlib.Combinatorics.LindstromGesselViennot` or similar — worth checking) which would make
this close to free.

**(B) Cleanest standalone finite/combinatorial identity in the paper, for the YBE itself** (if
BHKW's larger-R-matrix structure is in fact wanted later): Proposition 1 reduced to its essential
content, p.14: *for any 3 variables x,y,z with x+y+z=0, the explicit weighted sum of the 3 tile
configurations consistent with boundary sequence `−,+,−,+,−,+` vanishes* — a finite sum of ≤3
terms, each a monomial in x,y,z, checkable by `ring`/`decide` once the 3×3×3×3 `R`-tensor
(eq 4.1) is encoded as a Lean function/finite table.

## (6) Lattice/boundary conventions; tiling ↔ path ↔ partition encoding

- Triangular lattice; horizontal lines numbered by half-integers; green particle = `−1`/green
  line, red = `+1`/red line, empty = `0` (§2.2, §3.1–3.2).
- Young diagrams ↔ Fock-space basis states of **zero charge** (`c(f)=0`), via 45°-rotated
  diagram boundary → green/red dot sequence (§3.1, picture p.5): this is the standard "Maya
  diagram" / Fermionic Fock space correspondence, same as BHKW's partitions-via-Maya-diagrams
  boundary-condition language mentioned in your CONTEXT.
- Finite triangle encoding (§5.2, p.18): a length-`n` binary string of `k` minuses and `n−k`
  pluses (read along an oriented edge) ↔ a Young diagram inside the `k×(n−k)` rectangle (each
  `−` = step up, each `+` = step right). λ is read off the bottom edge of the smallest sufficient
  triangle (height = `N+(λ) − N−(λ)` = number of nonzero parts of λ), μ, ν off the two upper
  edges — giving the **puzzle** picture: `c^λ_{μ,ν}` = number of fillings of this triangle with
  boundary λ (bottom), μ (left), ν (right).
- §6 extends everything to **inhomogeneous/equivariant** spectral parameters `xᵢ,yᵢ,zᵢ` attached
  to lines on the *dual* lattice (crossing weight = difference of the two crossing spectral
  parameters), producing **factorial Schur functions** `s_λ(x₁,...,xₖ|y₁,...,yₙ)` (§6.1, Fig 9) —
  directly the equivariant/double-Schubert-polynomial analogue, and MS-puzzles /
  "equivariant puzzles" (§6.2, Fig 10–11) generalizing the plain puzzle count to a
  polynomial-coefficient product formula (Molev–Sagan, §6.3; alternate solution §6.4;
  Knutson–Tao §6.5). **Not needed for BHKW's finite non-equivariant Cor 1.5**, but relevant if
  the Lean project ever wants the equivariant/double-Schur generalization.

## (7) Convention mismatches vs BHKW

- **Lattice geometry:** ZJ works on a **triangular** lattice with rhombus/triangle tiles; BHKW
  work on a **square** lattice with the standard 6-vertex R-matrix. These are genuinely
  different combinatorial models that happen to both compute Schur/LR data — not just notational
  variants. Translating ZJ's constructions into BHKW's framework (or vice versa) is nontrivial;
  the *results* overlap (both get Jacobi–Trudi/LR formulae) but the *proofs* and intermediate
  objects (3-state tiles vs 2-state vertices) do not transfer line-by-line.
- **Parameter roles:** ZJ's `u,v` (rapidities on T_free/T̄_free) correspond to BHKW's `a,b`, but
  with a reciprocal convention in places (`T̃±(u) = T^{±,·}_∓(u⁻¹)`, p.14) — sign/inverse
  conventions should be checked carefully if porting formulas directly.
  variants. Translating ZJ's constructions into BHKW's framework (or vice versa) is nontrivial.
- **"R-matrix" terminology overlap is a false friend:** ZJ's `R(x)` (9×9, tile-weight rhombus,
  eq 4.1) and `R⋆(x)` (§4.3) are specific to the *tiling* model's YBE, used to prove transfer
  matrix commutation — they are not the same mathematical object as BHKW's asymmetric
  six-vertex R-matrix at the free-fermion point, despite both living in `End(ℂ³⊗ℂ³)`-shaped
  spaces in the 3-state tiling case. Any claim that BHKW "use this R-matrix" should be read as
  "use an R-matrix of the same 3×3⊗3×3 shape for a structurally analogous but distinct model."
- **Scope:** this paper's actual deliverable (LR coefficients / puzzles / coproduct formula,
  Theorem 4 + §6) is strictly *more* than BHKW's Cor 1.5 (plain skew-Schur Jacobi–Trudi, no LR
  coproduct, no equivariance). Only Lemma 1 (and its LGV proof) is at the same scope as BHKW's
  target.

## Overall relevance: MEDIUM

Medium because: it does NOT share BHKW's R-matrix/lattice/model (different tiling geometry,
different proof technique for YBE — tile-symmetry + scalar identity rather than a direct
case-check), so it can't be mined for a drop-in Lean R-matrix or YBE proof. But it IS directly
useful because (a) its Lemma 1 is an independent, LGV-based, self-contained proof of exactly
BHKW's Jacobi–Trudi/Cor-1.5-shaped determinant identity — a good sanity-check / alternate
formalization route if the six-vertex R-matrix proof stalls, and (b) its YBE-proof strategy
(symmetry reduction + single scalar identity, Prop 1 p.13-14) is a reusable *proof pattern* worth
emulating for BHKW's own YBE, even though the concrete R-matrix differs.
