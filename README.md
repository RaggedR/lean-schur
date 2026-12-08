# lean-schur

A staging ground for a **Lean 4 / Mathlib** formalization of

> **Vertex operators for Schur and Schur's Q-functions via exactly solvable lattice models**
> Ben Brubaker, Andrew Hardt, Christian Korff, Simon Wood.
> arXiv:[2612.07760v1](https://arxiv.org/abs/2612.07760) (4 Dec 2026), 54 pp.
> Local copy: [`paper/brubaker-hardt-korff-wood-2612.07760v1.pdf`](paper/brubaker-hardt-korff-wood-2612.07760v1.pdf)
> MSC 2000: 82B23, 05E05, 17B69 (secondary 37K10). math.CO / math-ph / math.RT / nlin.SI.

## What this repo is

Four **rough** plans, one per layer of the dependency tower the paper sits on.
They are deliberately not final. Each plan is a *brief* for an agent whose job is
to turn it into a **detailed** plan (and eventually Lean code). See
[`plans/`](plans/).

**Plan 1 (finite six-vertex) has been worked up further.** Its orientation set,
written from the paper plus a reading of the reference literature:
- [`six-vertex.pdf`](six-vertex.pdf) — plain-English overview of the first
  theorem to formalise (Cor 1.5).
- [`six-vertex-machine.pdf`](six-vertex-machine.pdf) — the lemma-by-lemma spec
  with a dependency DAG; the current blueprint for Plan 1.
- [`unproven.md`](unproven.md) — a risk ledger of everything the literature
  asserts-but-omits, imports-as-classical, or proves wrongly.
- [`papers/`](papers/) — 17 reference PDFs (Zinn-Justin, Korff, Wheeler, …) with
  a `MANIFEST.md`, and per-paper digests under [`papers/notes/`](papers/notes/).
- [`SONNET.md`](SONNET.md) — a briefing for a **separate, later** instance that
  will blind-back-translate the Lean; not for implementers (see "For agents").

**The Lean project exists (I1 / milestone M0 done).** A compiling, `sorry`-free
`lake` project lives at the repo root (`lakefile.toml`, `lean-toolchain`,
[`LeanSchur/`](LeanSchur/)), with the six-vertex model defined and the weight
convention pinned against BHKW fig (1.13) and locked by a green `native_decide`
test. Build with `lake exe cache get` then `lake build`. The interface for the
next instances (I2–I8) is [`plans/CONTRACT-I1.md`](plans/CONTRACT-I1.md).

**I3 (b=0 slice) done.** [`LeanSchur/SixVertex/Paths.lean`](LeanSchur/SixVertex/Paths.lean)
proves `Z_eq_nonintersecting_sum` at `b = 0` (the recommended M1 target): at `b = 0`
the crossing vertex ω₂ has weight `b = 0`, so every nonzero-weight config is already
non-intersecting and `Z` collapses to a sum over non-intersecting path families —
a `Finset.sum_subset` dropping zero terms, no free-fermion resolution needed. Adds
the `Path` / `PathFamily` vocabulary for I4/I5. The `b ≠ 0` crossing resolution and
the explicit config↔family bijection are deferred (I7 / I3b). Interface:
[`plans/CONTRACT-I3.md`](plans/CONTRACT-I3.md).

**Layer 0 is done (I2).** `LeanSchur/SixVertex/Hsuper.lean` builds the
supersymmetric complete homogeneous `hₖ(a|b)` as a `PowerSeries` coefficient
(division-free generating function, single-pair closed form, `b=0`
degeneration), and `SkewSchur.lean` defines `s_{λ/μ}(a|b)` as the Jacobi–Trudi
determinant (with `hₘ=0` for `m<0` as a real obligation, not `ℕ`-truncation).
Green, `sorry`-free, axioms `[propext, Classical.choice, Quot.sound]`. Interface:
[`plans/CONTRACT-I2.md`](plans/CONTRACT-I2.md).

**LGV engine done (I5, Phase 1).** [`LeanSchur/SixVertex/LGV.lean`](LeanSchur/SixVertex/LGV.lean)
builds the Lindström–Gessel–Viennot collapse for I3's paths: `det_pathMatrix_eq_sum_signedSystem`
expands `det` of the single-path matrix as a signed sum over all path systems
(`Matrix.det_apply` + `Fintype.prod_sum`), and `lgv_of_signReversing` cancels the
intersecting systems — reducing LGV to a single geometric obligation, a
sign-reversing involution, taken as a hypothesis. The general-position collapse
to I3's `PathFamily` is done too: `lgv` states `det = Σ` over non-intersecting
families with the prescribed endpoints (via "a strictly monotone permutation is
the identity"), conditional only on that involution. Green, `sorry`-free, axioms
`[propext, Classical.choice, Quot.sound]`. (The non-crossing predicate itself was
corrected here — per-level strict order was too weak; see `Paths.lean`.) The one
remaining piece for an unconditional result — the concrete sign-reversing
involution (swap column-suffixes above the first bad row; weight-invariant by an
exponent-sum identity; canonical first-bad selection makes it involutive) — is
fully architected and type-checks (compiling with `sorry` in six analytic
obligations) on branch `i5b-involution-wip`, with the plan in
[`plans/HANDOVER-I5b.md`](plans/HANDOVER-I5b.md). Interface:
[`plans/CONTRACT-I5.md`](plans/CONTRACT-I5.md).

## Robin's theses (local references)

Both are by Robin Langer and directly relevant to the foundation layers:

- [`theses/langer-masters-2008-symmetric-functions-macdonald.pdf`](theses/langer-masters-2008-symmetric-functions-macdonald.pdf)
  — *Symmetric Functions and Macdonald Polynomials* (M.Math by Research, Univ.
  Melbourne, 2008). A self-contained development of Λ, the Schur basis, the Hall
  inner product, Jacobi–Trudi and Pieri — i.e. a ready reference for **Plan 2**.
- [`theses/langer-phd-2013-cylindric-plane-partitions.pdf`](theses/langer-phd-2013-cylindric-plane-partitions.pdf)
  — *Cylindric plane partitions, Lambda determinants, Commutants in semicircular
  systems* (Docteur, Univ. Paris-Est, 2013; jury incl. Thibon, Hivert, Van
  Leeuwen). Cylindric / vertex-operator combinatorics adjacent to this paper and
  to the `~/git/lascoux` programme.

## The one-paragraph orientation

The paper realises the vertex (Bernstein / Jing) operators for Schur functions
(over ℤ) and Schur's Q-functions (over ℤ[½]) as **transfer matrices of the
asymmetric six-vertex model**. This ties three worlds together: integrable
lattice models, the ring of symmetric functions Λ (and its type-B subring Γ),
and the Grothendieck rings R_A, R_B of the linear and projective representations
of the symmetric groups. The headline results are a combinatorial description of
Littlewood–Richardson coefficients (Thm 1.6) and a commuting square of ring maps
relating all of the above over ℤ[½] (Thm 1.8).

## The single most important technical fact

**Everything is graded with finite-rank graded pieces.** Fock space is a direct
sum over Maya diagrams of fixed charge; every "infinite-dimensional" operator
(the vertex operators, the transfer matrices) is determined by its *finite*
matrix elements ⟨λ|A|μ⟩. **There is no analysis, no convergence, no topology
anywhere in the mathematical content.** In Lean this means `DirectSum` of
finite free ℤ-modules and ℤ-linear maps defined degreewise — not analytic
limits. The rigor the authors argue in English about "the infinite-lattice
limit" is, in Lean, mostly *forced by the types*. Keep this in mind: if a plan
ever seems to require a topology or a limit, something has been set up wrong.

## The dependency tower (why there are four plans)

```
  Plan 4  Type B: Schur Q-functions, Clifford–Hecke, spin characters,       (hardest)
          Theorem 1.8, Jing's operators over ℤ[½]
             ▲  depends on 2 and 3
  Plan 3  Type A superstructure: Fock space, Maya diagrams,
          boson–fermion correspondence over ℤ, the intertwiner (Prop 1.3),
          Theorem 1.6 (∗-product = outer tensor product, LR coefficients)
             ▲  depends on 2 (needs Λ, Schur basis, Hall pairing)
  Plan 2  Symmetric-functions foundation: Λ over ℤ, Schur basis,
          Hall inner product, Jacobi–Trudi, Pieri; Bernstein operators,
          Heisenberg relations (Lemma 1.1, Cor 1.4)
             ▲  shares combinatorics with 1; otherwise independent
  Plan 1  Finite six-vertex model → skew Schur polynomial                   (start here)
          (YBE, transfer matrices, Jacobi–Trudi), over ℤ[a,b].
          Self-contained. The paper flags this layer as "known" ⇒ no novelty risk.
```

Recommended entry point: **Plan 1**. It is pure finite combinatorics plus one
Yang–Baxter matrix identity, needs almost nothing missing from Mathlib, and
produces reusable infrastructure (lattice configs, Boltzmann weights, the
Maya↔partition bijection shared with Plan 3).

## Mathlib as of this writing — the ledger

**Present (free foundation):** `Nat.Partition`, `YoungDiagram`,
`SemistandardYoungTableau`, `MvPolynomial.IsSymmetric`, `esymm`/`psum`, Newton's
identities, `CliffordAlgebra`, the determinant API, `PowerSeries`, `DirectSum`,
group representation + character theory, Maschke.

**Missing (each is a flagship-scale contribution):** the ring Λ with a Schur
*basis* and the Hall inner product; bosonic/fermionic Fock space and the
boson–fermion correspondence over ℤ; the Grothendieck ring of Sₙ with the
characteristic map; and essentially the entire type-B substrate (Clifford–Hecke
algebra, spin representations, Schur Q-functions, Pfaffians over ℤ[½]).

**Every agent, before working from a plan, must verify the current Mathlib
state** — do not trust this ledger blindly; it is a snapshot and Mathlib moves.
Check `Mathlib/Combinatorics/Young/`, `Mathlib/RingTheory/MvPolynomial/`,
`Mathlib/RepresentationTheory/`, and search for `Pfaffian`, `SymmetricFunction`,
`FockSpace` before assuming anything is absent.

## For agents

1. **First, read `~/.claude/AGENT.md`** for working instructions and standards.
2. Read your assigned `plans/PLAN-n-*.md` in full, then the relevant sections of
   the PDF (plans cite exact theorem/equation numbers). **For Plan 1, the plan's
   header now carries an ordered required-reading list** — `six-vertex.pdf`,
   `six-vertex-machine.pdf`, and `unproven.md` were written after the rough plan
   and are the current spec; read them (in that order) before the rough plan, and
   prefer the machine doc where it diverges from it.
3. Your output is a **detailed** plan (`plans/DETAILED-PLAN-n-*.md`): concrete
   Lean file layout, definition-by-definition order, every lemma named, the hard
   obligations isolated, and a verified Mathlib-gap list. Not code yet.
4. These plans are rough on purpose. Where a plan is vague or wrong, fix it in
   your detailed plan and say what you changed and why.
5. **`SONNET.md` is not for you** unless you have been told explicitly that you
   are the blind back-translation instance. It instructs *that* instance to
   reconstruct the spec from the Lean alone, without reading any of the documents
   above. Implementers and planners read everything; the blind back-translator
   reads only the Lean. Don't cross the wires.
