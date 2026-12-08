# PLAN 1 (ROUGH) — Finite six-vertex model → skew Schur polynomial

> **This is a rough plan, not the final one.** Your job is to turn it into a
> detailed plan (`DETAILED-PLAN-1-finite-six-vertex.md`): a concrete Lean file
> layout, the definitions in dependency order, every lemma named, and the one or
> two genuinely hard obligations isolated. First read `~/.claude/AGENT.md`.
> Paper: [`../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf`](../paper/brubaker-hardt-korff-wood-2612.07760v1.pdf)
> · arXiv:[2612.07760](https://arxiv.org/abs/2612.07760). Read §3 (pp. 13–30) and
> Cor 1.5 (p. 7) before expanding this.

## Start here — required reading, in order

> **The documents below were written after this rough plan and partly supersede
> it.** In particular, step 5 of the decomposition below calls the Yang–Baxter
> equation "the crux". `six-vertex-machine.pdf` and `unproven.md` correct that:
> YBE is a mechanical finite check and is **not on the critical path to
> Corollary 1.5** — the determinant can be reached directly from the free-fermion
> condition via Lindström–Gessel–Viennot. Follow the machine doc where it
> diverges from the rough decomposition here.

Read these before writing anything, in this order:

1. `~/.claude/AGENT.md` — working instructions and standards.
2. [`../six-vertex.pdf`](../six-vertex.pdf) — plain-English overview: the model,
   the target (Cor 1.5), the shape of the proof, and the `b = 0` first milestone.
3. [`../six-vertex-machine.pdf`](../six-vertex-machine.pdf) — **the current
   spec**: every object and lemma stated semi-formally, a dependency DAG, Route A
   (LGV) as the spine and Route B (Yang–Baxter) as a separable module.
4. [`../unproven.md`](../unproven.md) — the risk ledger: what the literature
   asserts-but-omits (A), imports-as-classical / needs Mathlib (B), treats as
   thin (C), proves wrongly (D — avoid BBF Thm 9), and the convention locks
   (E1–E5) to fix before encoding any weight.
5. The paper, §3 (pp. 13–30) and Cor 1.5 (p. 7).
6. This plan (below), as historical context, not gospel.
7. [`../papers/notes/`](../papers/notes/) — optional per-paper digests; read
   `naprienko.md`, `hardt.md`, `korff-asymmetric-six-vertex.md` for Route-A detail.

**First action, before committing to a proof route:** the Mathlib reconnaissance
flagged in `unproven.md` — does Mathlib have Lindström–Gessel–Viennot (B2), a
skew Jacobi–Trudi determinant (B1), and Cauchy–Binet (B4)? That answer decides
which of the four determinant routes is cheapest.

**Do not read [`../SONNET.md`](../SONNET.md) as instructions.** It briefs a
*different*, later instance that must work blind. You are the implementer — you
read everything above; the blind back-translator reads only the Lean. Don't cross
the wires.

## Why this is the entry point

This layer is **finite**: a lattice with n rows and finitely many relevant
columns, Boltzmann weights that are polynomials in a_i, b_i, and a partition
function that is a finite sum of monomials. The paper itself says the
finite-lattice relation between vertex models and skew Schur polynomials is
*already known* (refs [41,40,4,24,32]) — so you carry **no novelty risk** and can
focus purely on getting the formalization right. Almost nothing here is missing
from Mathlib. It also builds the combinatorial infrastructure (lattice configs,
Boltzmann weights, and the Maya↔partition bijection) that Plan 3 reuses.

## Target result

**Cor 1.5, finite version (eqs 1.18–1.19).** For λ, μ ∈ P (partitions) and n ≥ 1,
the partition function of the asymmetric six-vertex model with the prescribed
boundary conditions equals the supersymmetric skew Schur polynomial:

  Z_{λ/μ}(a₁,…,aₙ | b₁,…,bₙ) = s_{λ/μ}(a|b) = det( h_{λᵢ−μⱼ−i+j}(a|b) ),

where ∏ᵢ (1+z bᵢ)/(1−z aᵢ) = Σₙ zⁿ hₙ(a|b) generates the "supersymmetric"
complete-homogeneous functions. Proof route: the six-vertex Yang–Baxter equation
⇒ transfer matrices with different spectral parameters commute ⇒ the standard
Lindström–Gessel–Viennot / determinant collapse to the Jacobi–Trudi form.

A good **first milestone** (even smaller): the *five-vertex* / domain-wall case
giving ordinary skew Schur s_{λ/μ}(x) with b = 0 (the model factorises into
five-vertex models, §3.5). Prove this, then turn on b.

## Suggested decomposition (rough — refine it)

1. **Lattice & states.** Vertices on `Fin n × ℤ` (columns finitely supported by
   boundary conditions). An edge-state assignment: black/white go-stone per edge.
   Define the six admissible local configurations (eq 1.13). Keep columns finite
   via the j≪0 / j≫0 boundary conditions so weights are finite monomials.
2. **Boltzmann weights.** A function from an admissible local config + row index
   i to a monomial in `MvPolynomial (…) ℤ` (values 1, aᵢ, bᵢ, aᵢ+bᵢ). Weight of a
   configuration = product over vertices.
3. **Admissibility / matching.** Adjacent vertices must agree on the shared edge.
   The partition function Z = Σ over admissible configs of the weight.
4. **Transfer matrix.** `A(a,b) ∈ End(𝓕)` where 𝓕 is the free ℤ[a,b]-module on
   single-row boundary data; matrix element ⟨λ|A|μ⟩ = single-row weighted sum.
   Z_{λ/μ} = ⟨λ| A(b₁)…A(bₙ) |μ⟩ style product (get the exact form from §3.3).
5. **Yang–Baxter equation.** The R-matrix / RTT relation (§3.2) as a **finite
   matrix identity** — this is the one hard obligation. Likely a bounded case
   check: `decide`/`Finset.sum` + `ring`, or an explicit 6×6-ish computation.
   *Isolate this lemma; it is the crux.*
6. **Commuting transfer matrices.** From YBE, A(a,b)A(a′,b′) = A(a′,b′)A(a,b).
7. **Jacobi–Trudi collapse.** Commuting transfer matrices + the single-row
   evaluation ⇒ the determinant formula (1.19). Needs Mathlib's determinant API.
8. **Bijection with marked shifted / semistandard tableaux (§3.6).** Optional for
   this plan but worth stubbing: configs ↔ SSYT, tying Z to the tableau sum.

## Mathlib: what you have, what you need

- **Have:** `MvPolynomial`, `Matrix.det` and its API, `Finset.sum`,
  `YoungDiagram`, `SemistandardYoungTableau`, `Nat.Partition`.
- **Need to build (small, local):** the lattice-config type, Boltzmann weights,
  the transfer matrix, the YBE lemma, supersymmetric hₙ(a|b). None require
  anything missing from Mathlib — this is the appeal.
- **Decision to make:** *resolved below in §D2.* Use **both** encodings with a
  proved bridge — explicit edge-labelling for the definition of `Z` and the YBE
  module, lattice paths for the LGV determinant collapse.

## Dependencies

Essentially none. Shares the Maya↔partition bijection (Fig 1.1) with Plan 3 —
coordinate with whoever takes Plan 3 so the combinatorial core is written once.

## Deliverable

`DETAILED-PLAN-1-finite-six-vertex.md` with: final file list under a `LeanSchur/`
namespace, the def/lemma dependency DAG, the exact statement of the YBE lemma and
your chosen proof strategy for it, and a verified list of anything you found
missing from current Mathlib. Much of this is pre-filled in §D below; your job is
to confirm the Mathlib gaps (§D8) and turn §D3–D4 into a definition-by-definition
order. **The implementation is already split into per-instance sections in
[`WORK-BREAKDOWN-1.md`](WORK-BREAKDOWN-1.md)** (I1–I9, with contracts, acceptance
tests, dependencies, and parallelism) — if you are implementing, read your
instance's section there. Estimate: a determined person reaches the ordinary-skew-Schur milestone
(b=0) in a few weeks; full supersymmetric Cor 1.5 in ~2 months. Confidence ~70%.

---

# D. Detailed guidance (added after reading the 17 reference papers)

This part records concrete decisions and Lean-level detail distilled from the
reference literature (digests in [`../papers/notes/`](../papers/notes/)). It
resolves the "Decision to make" above and is meant to shorten the path to a
`DETAILED-PLAN-1` and to first code. Where it says "verify", the Mathlib symbol is
plausible but unconfirmed — see §D8.

## D1. Proof route — decided: Route A (free-fermion ⇒ non-intersecting paths ⇒ determinant)

Four routes to the determinant appear in the literature (`../unproven.md`
B1/B2/B4):

- **A — LGV.** The free-fermion condition `a₁a₂+b₁b₂=c₁c₂` resolves crossings;
  Lindström–Gessel–Viennot then gives the determinant of single-path sums.
  (Hardt Prop 5.4; Naprienko App. A.)
- **B — Yang–Baxter ⇒ commuting transfer matrices ⇒ determinant.** (Korff; the
  route the paper's title advertises.)
- **C — Cauchy–Binet.** Expand the Cauchy kernel; ~three lines. (Betea–Wheeler I,
  Thm 1.)
- **D — Izergin–Korepin / Lagrange interpolation.** Four defining properties pin
  the determinant. (Wheeler–Zinn-Justin II/III.)

**Take Route A for Cor 1.5.** (i) It reaches the skew determinant directly, our
exact target shape; (ii) it needs only the local free-fermion identity, not the
full YBE; (iii) Hardt (a BHKW co-author) and Naprienko both take it, and it avoids
the operator/Fock-space apparatus entirely; (iv) routes C and D only ever treat
*straight* shapes (μ=∅) in the literature (ledger D3), so they would need
independent skew generalisation. Build **Route B later, as a separable module**,
only for Theorem 1.6 (ring structure, Littlewood–Richardson) — it must not gate
Cor 1.5.

**Fallback, now confirmed live (recon §D8):** Mathlib has interpolation-uniqueness
and `PowerSeries` but *not* LGV and *not* Cauchy–Binet. So **Route D** (Izergin /
Lagrange) is the ready-made fallback — its engine is fully present. Concretely:
land the straight-shape `b = 0` case via Route D *while LGV is being assembled*,
then use Route D as an independent cross-check of the Route-A result. Route C
(Cauchy–Binet) is out until someone builds the rectangular lemma.

## D2. Representation — decided (resolves "Decision to make")

Use two representations, each where it is cheapest, with a proved bridge:

- **Primary — explicit edge-labelled configuration.** The object `Z` is a sum
  over; `Fintype`/`DecidablePred`-friendly, lets a small example be checked by
  `native_decide`. Use for `Z`, the convention lock (§D9), and the YBE module.
- **Secondary — lattice paths.** For the determinant collapse: prove a
  weight-preserving bijection to families of paths, then collapse on the path
  side (machine-doc Lemma 2.2 = Naprienko Prop A.2).

Edge encoding (orientation pinned in §D9):

```lean
-- false = empty edge, true = occupied by a stone / path step
abbrev Occ := Bool

-- A configuration on an n × M grid, including boundary edges.
-- hor i j : edge left of column j in row i (j : 0..M)
-- ver i j : edge below row i in column j (i : 0..n)
structure Config (n M : ℕ) where
  hor : Fin n → Fin (M + 1) → Occ
  ver : Fin (n + 1) → Fin M → Occ

-- The four edges at vertex (i, j), in a fixed W N E S order.
def Config.vertexAt (C : Config n M) (i : Fin n) (j : Fin M) :
    Occ × Occ × Occ × Occ :=
  (C.hor i j.castSucc, C.ver i.castSucc j, C.hor i j.succ, C.ver i.succ j)
```

Admissible = every `vertexAt` is one of the six legal (stone-conserving)
patterns. Boundary: `ver 0` encodes μ, `ver (Fin.last)` encodes λ, and the two
horizontal boundary columns `hor · 0`, `hor · (Fin.last)` are fixed by the
j≪0 / j≫0 rule. Any `M ≥ max(λ₁, μ₁)+…` works; `Z` is `M`-independent above the
bound (a lemma worth proving, but fix one `M` for a first pass).

Partitions in the finite box = a `Finset (Fin M)` of occupied boundary columns (or
a strictly-decreasing `List`). Do **not** use Maya diagrams / charged partitions
here — that is Plan 3 (anti-goal §D10).

## D3. Proposed file layout (`LeanSchur/SixVertex/`)

```
LeanSchur/SixVertex/
  Weights.lean          -- Occ, Config, the six legal vertices, weight, free-fermion lemma (2.1)
  PartitionFunction.lean-- Admissible, Matches (boundary ← partitions), Z; Fintype/finiteness (1.1)
  Hsuper.lean           -- hsuper via PowerSeries; gen-fn (0.1); single-pair (1+zb)/(1-za)
  Paths.lean            -- lattice paths, non-intersecting predicate, config↔paths bijection (2.2)
  SinglePath.lean       -- single-path weighted sum = hsuper (2.3)
  LGV.lean              -- Lindström–Gessel–Viennot (import if present, else build) + collapse (3.1)
  SkewSchur.lean        -- define s_{λ/μ}(a|b) := det(hsuper …); main theorem (3.2)
  Examples.lean         -- n=2 worked example by native_decide (the convention-lock test)
  YangBaxter.lean       -- (deferred, Route B) R-matrix, YBE check, RTT, commuting A
LeanSchur/Combinatorics/
  PartitionColumns.lean -- partition ↔ occupied-column encoding, shared with Plan 3 (§D11)
```

## D4. Lean skeletons for the two least-obvious objects

(The machine doc has the full near-Lean signatures and DAG; here is the syntax to
start typing for the two objects whose Mathlib API is fiddliest.)

```lean
open PowerSeries

/-- h_k(a|b): the z^k coefficient of ∏ᵢ (1 + bᵢ·X)/(1 - aᵢ·X). The factor
    (1 - aᵢ·X) has constant term 1, hence is a unit in R⟦X⟧. -/
noncomputable def hsuper (a b : Fin n → R) (k : ℕ) : R :=
  coeff R k (∏ i, (1 + C R (b i) * X) * (1 - C R (a i) * X)⁻¹)
  -- verify: the inverse via the constant-term-1 unit instance / invOfUnit
```

Prove first the single-pair closed form (easy, pure algebra; machine-doc 0.1):
`hsuper (![a]) (![b]) 0 = 1` and `hsuper (![a]) (![b]) (k+1) = a^(k+1) + b*a^k`.

```lean
/-- The determinant that we TAKE as the definition of the supersymmetric skew
    Schur polynomial, so that the final equality in Theorem 3.2 is definitional
    and abstract Jacobi–Trudi (ledger B1) is not needed in Plan 1. -/
noncomputable def skewSchur (a b : Fin n → R) (lam mu : Fin ℓ → ℤ) : R :=
  Matrix.det fun i j => hsuper a b ((lam i - mu j - i + j).toNat)
  -- index/shift bookkeeping (ρ vs δ) is a convention lock, §D9/E4
```

## D5. Milestone ladder, with acceptance tests

- **M0 — scaffolding + convention lock.** `Weights`, `PartitionFunction`,
  `Hsuper` compile. *Done when:* `Examples.lean` computes `Z` for a tiny case
  (n=2, chosen λ/μ) and `native_decide` confirms it equals the hand-computed
  polynomial. This smoke-tests the defs and locks conventions E1–E5.
- **M1 — b = 0, ordinary skew Schur.** Prove
  `Z_{λ/μ}(a|0) = det(h_{λᵢ−μⱼ−i+j}(a))`. Five-vertex model; paths are classical
  SSYT paths; LGV collapse. *Done when:* `sorry`-free for general n, λ, μ.
- **M2 — turn on b.** Prove the full `Z_{λ/μ}(a|b) = det(hsuper …)`. Only new
  content: the two-term single-row series. *Done when:* `sorry`-free.
- **M3 — (optional) Route B.** YBE check + RTT + commuting transfer matrices, the
  bridge to Theorem 1.6. Not required for Cor 1.5.

## D6. The determinant collapse, concretely (Route A)

Three lemmas, in order:

1. **Vertex-local resolution (Naprienko Prop A.2).** At each free-fermion vertex,
   rewrite the two crossing local weights as a sum of the two non-crossing
   resolutions with matching weight, using `a₁a₂+b₁b₂=c₁c₂` (Lemma 2.1) — a
   finite per-vertex `ring` identity. Turns the config sum into a sum over
   non-intersecting path families.
2. **LGV (Lemma 3.1).** Non-intersecting family sum = `det (P (sⱼ → tᵢ))`. If
   Mathlib lacks it (likely — §D8), build it: `Matrix.det` as a signed sum over
   `Equiv.Perm`, plus a sign-reversing involution pairing intersecting families
   and cancelling them, leaving the non-intersecting ones. Standard,
   self-contained, reusable well beyond this project.
3. **Single-path = hsuper (Lemma 2.3).** One-path weighted sum from source
   `μⱼ+1-j` to sink `λᵢ+1-i` equals `hsuper a b (λᵢ−μⱼ−i+j)`, via the per-row
   two-term series (Hardt Lemma 4.3).

Then **define** `s_{λ/μ}(a|b) := det(hsuper …)` (§D4), making the final equality
`Z = s_{λ/μ}` definitional. Agreement with Mathlib's symmetric-function Schur
basis, if ever needed, is a Plan 2 bridge lemma, not Plan 1's problem.

## D7. The Yang–Baxter module (Route B — deferred, for Theorem 1.6)

```lean
-- R(a,b,c,d) ∈ End(V⊗V), V = Fin 2 → R, i.e. a 4×4 matrix (BHKW eq. 3.11).
def Rmat (a b c d : R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R := …

theorem yang_baxter (a b c d : R) : R12 * R13 * R23 = R23 * R13 * R12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rmat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
```

*Expected pain:* the `fin_cases` over 8×8 is large but finite; most entries are
`0 = 0` by conservation. If `ring` times out, normalise the `Finset.sum` first.
Every source omits this as "tedious"; it is bookkeeping, not insight (ledger A1).

## D8. Mathlib reconnaissance — RESOLVED (2026-12-08)

Done against `~/git/mathlib4-local` @ `afaac56714` (2026-10-23), Lean
`v4.32.0-rc1`. Full table and implications in `../unproven.md` §B0. Summary:

- **LGV / Lindström–Gessel–Viennot — ABSENT.** Must build (§D6.2). *But not from
  scratch:* `Matrix.det_apply` (det = Σ_σ sign σ·∏) and `Finset.sum_involution`
  are both present — the two pieces of the sign-reversing-involution proof. So
  LGV is an assembly job yielding a reusable lemma, not a greenfield build.
- **Skew Jacobi–Trudi / Schur basis — ABSENT.** `Young/` has only `YoungDiagram`
  and `SemistandardYoungTableau`; no `jacobiTrudi`, no Schur polynomial. ⇒
  **define `skewSchur` by the determinant** (§D4) and the issue disappears.
- **Complete homogeneous `MvPolynomial.hsymm` — PRESENT** (one alphabet only;
  does not substitute for the two-alphabet `hsuper`, but cross-checks `b=0`).
  `esymm`, `psum`, Newton, fundamental theorem all present.
- **Supersymmetric / factorial Schur — ABSENT.** `hsuper` is ours to define.
- **PowerSeries inverse — PRESENT** (`invOfUnit`, `coeff_invOfUnit`,
  `isUnit_iff_constantCoeff`). `hsuper` is cheap to build.
- **Interpolation uniqueness — PRESENT** (`Polynomial.eq_of_natDegree_lt_card_of_eval_eq`,
  needs `IsDomain`; `LinearAlgebra/Lagrange.lean`). ⇒ **Route D's engine is fully
  available.**
- **Cauchy–Binet (rectangular) — ABSENT** (only square `Matrix.det_mul`). Route C
  would need it built; weakest option.
- `Matrix.det`, `Fintype`, `Nat.Partition`, `MvPolynomial`, `YoungDiagram`,
  `SemistandardYoungTableau` — present.

## D9. Convention lock — the literal first coding task

The six-vertex weight labelling is not standardised (ledger E1–E5; ABPW even swap
c₁↔c₂ mid-paper). Before any proof:
1. Open BHKW eq. 1.13 / 3.1 and fix, once: which `(W,N,E,S)` pattern is each of
   ω₁…ω₆, which spin is a "stone", the column order, and the ρ-vs-δ shift (E4).
2. Encode exactly that in `Weights.lean`.
3. Write `Examples.lean`: a hand-worked n=2 case; assert `Z = <explicit poly>` by
   `native_decide`. Keep it green — it is the regression test that conventions
   never silently drift.

## D10. Anti-goals (do NOT do these)

- **No infinite Fock space / boson–fermion correspondence.** That is Plan 3.
  Plan 1 is finite: `Finset.sum`, partitions in a box.
- **Do not port BBF Theorem 9's proof** (ledger D1) — it is circular; Hardt §6.3
  corrects it. Use Hardt's version if a domain-wall factor is ever needed.
- **Do not start with Yang–Baxter.** Off the critical path for Cor 1.5. Route A
  first; YBE is the M3 module.
- **Do not chase Schur Q / shifted tableaux / Pfaffians.** That is Plan 4 (the
  §3.6 type-B material). Plan 1 is type-A finite skew Schur.

## D11. Shared infrastructure with Plan 3

The partition ↔ occupied-boundary-column encoding (a binary string / strictly
decreasing set) is the finite shadow of Plan 3's partition ↔ Maya-diagram
bijection (Fig 1.1). Put it in `LeanSchur/Combinatorics/PartitionColumns.lean` so
Plan 3 reuses it; coordinate with whoever takes Plan 3.

## D12. Effort & confidence (per milestone)

- **M0** (scaffolding + convention lock): days. Confidence 90%.
- **M1** (b=0 skew Schur): LGV is **absent but assemblable** from `det_apply` +
  `Finset.sum_involution` (recon §D8) — budget ~2–3 weeks for a reusable LGV plus
  ~1 week for the collapse, ~3–4 weeks total. *Or* reach the same `b=0` result
  faster via **Route D** (engine present) and build LGV in parallel. Confidence
  75% on the math.
- **M2** (turn on b): ~1 week on top of M1; determinant structure unchanged.
  Confidence 80%.
- **M3** (YBE module): ~1–2 weeks of `fin_cases`/`ring` bookkeeping. Confidence
  70%. Not needed for Cor 1.5.

Overall for Cor 1.5 (M0–M2): ~1–2 months, with the LGV build the main variable.
The new information versus the original estimate is *where the risk sits* — the
Mathlib LGV gap, not the mathematics.
