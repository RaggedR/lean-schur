# Work breakdown — Plan 1 (finite six-vertex → skew Schur), by instance

How many instances, and who does what. An "instance" is one fresh Claude session
(one context window). The unit of work is a chunk that **ends compiling and
`sorry`-free for its own target**, and hands the next instance a **contract** —
the Lean *signatures* it produced, which the next instance may `import` and use
without re-reading the proofs. That contract-not-proof interface is what keeps
each instance inside one context window.

Read first (every instance): `../six-vertex.pdf`, `../six-vertex-machine.pdf`,
`../unproven.md`, and `PLAN-1-finite-six-vertex.md` §D. Then read **only your own
instance section below** plus the contracts of the instances you depend on.

## Headline estimate

- **Corollary 1.5 (the plan's actual target, M0–M2): ~7 instances**, realistically
  **8–10** with slippage. The uncertainty is concentrated in two combinatorial
  chunks — the config↔paths bijection (I3) and building LGV (I5) — each of which
  may spill into a second instance.
- **+1–2 instances** for the optional Route B / Yang–Baxter module (I8), needed
  only for Theorem 1.6, not for Cor 1.5.
- **+1 instance** for the blind verification pass (I9, per `../SONNET.md`).
- **All-in: ~10–13 instances.**

This is an estimate with real variance. The mathematics carries no novelty risk
(the result is known); the variance is Lean proof-engineering, dominated by I3
and I5.

## Dependency graph & parallelism

```
 I1 scaffold ─┬─> I2 hsuper ──────────────┐
              ├─> I3 paths ──> I4 single ──┤
              ├─> I5 LGV (standalone) ─────┤
              └─> I8 YBE (fully parallel)  │
                                           v
                          I6 collapse (b=0, M1) ──> I7 turn on b (M2) ──> I9 verify
```

Critical path: **I1 → I3 → I4 → I6 → I7** (~5 sequential). After I1, instances
**I2, I3, I5, I8 can run concurrently**. I6 is the first join point (needs I3,
I4, I5). So with parallel sessions the wall-clock is ~5–6 instance-rounds even
though the total work is ~8–10 instances.

---

## I1 — Scaffold & convention lock  (milestone M0)

**Goal.** A compiling Lean project with the model defined and conventions pinned.
No hard proofs.

**Produce.**
- project setup (`lakefile`, `LeanSchur` root, Mathlib dependency pinned to the
  recon toolchain: Lean `v4.32.0-rc1` / mathlib4 `afaac56714`, or newer if you
  re-run §D8).
- `LeanSchur/Combinatorics/PartitionColumns.lean` — partition ↔ occupied-column
  encoding (shared with Plan 3).
- `LeanSchur/SixVertex/Weights.lean` — `Occ`, `Config`, `Config.vertexAt`, the six
  legal vertex patterns, `weight`, and `freeFermion` (the `a₁a₂+b₁b₂=c₁c₂` lemma,
  proved by `ring`).
- `LeanSchur/SixVertex/PartitionFunction.lean` — `Config.Admissible`,
  `Config.Matches` (boundary ← partitions), `Z`; the `Fintype`/`DecidablePred`
  instances making `Z` a well-defined `Finset.sum`.
- `LeanSchur/SixVertex/Examples.lean` — a hand-worked `n = 2` case.

**Acceptance test.** Project builds. `Examples.lean` asserts `Z` of the `n=2`
case equals an explicit polynomial and `native_decide` (or `decide`) closes it.
This green test **is** the convention lock (E1–E5 of `../unproven.md`): document,
in `Weights.lean`, exactly which `(W,N,E,S)` pattern is each ωᵢ, which spin is a
stone, the column order, and the ρ-vs-δ shift — pinned against BHKW eq. 1.13/3.1.

**Contract out.** `Config`, `Config.Admissible`, `weight`, `Z`, `freeFermion`,
and the partition↔columns API, all with final names.

**Difficulty.** Low–medium (definitions, decidability, one `ring` lemma). 1
instance.

---

## I2 — `hsuper` and the skew-Schur definition  (Layer 0)

**Depends on.** I1 (parameter-ring conventions only). Parallel with I3/I5/I8.

**Produce.**
- `LeanSchur/SixVertex/Hsuper.lean` — `hsuper a b k` as the `z^k` coefficient of
  `∏ᵢ (1 + bᵢ·X)·(1 − aᵢ·X)⁻¹` via `PowerSeries.invOfUnit` (constant term 1 is a
  unit; recon §D8 confirms the API). Prove `hsuper_genfun` (machine-doc 0.1) and
  the single-pair closed form `h₀=1`, `h_{k+1}=a^{k+1}+b·a^k`.
- `LeanSchur/SixVertex/SkewSchur.lean` (**definition only**) —
  `skewSchur a b lam mu := Matrix.det (fun i j => hsuper a b (lam i - mu j - i + j))`.
  (Define `s` by the determinant — recon confirms no Schur basis exists to match,
  so this sidesteps abstract Jacobi–Trudi.)

**Acceptance test.** `hsuper_genfun` and the single-pair lemma `sorry`-free;
`skewSchur` type-checks; a tiny numeric `hsuper` value closed by `decide`.

**Contract out.** `hsuper`, `hsuper_genfun`, `hsuper_single`, `skewSchur`.

**Difficulty.** Medium (`PowerSeries` API wrangling). 1 instance.

---

## I3 — Lattice paths & the config↔paths bijection  (machine-doc Lemma 2.2)

**Depends on.** I1. Parallel with I2/I5/I8. **Highest-variance combinatorial
chunk — may spill to a second instance (I3b).**

**Produce.** `LeanSchur/SixVertex/Paths.lean` — a lattice-path type, the
`Nonintersecting` predicate on path families, and the weight-preserving bijection
turning an admissible `Config` into a non-intersecting path family, via the
vertex-local free-fermion resolution (Naprienko Prop A.2): rewrite each crossing
vertex as the sum of its two non-crossing resolutions using `freeFermion`.

**Acceptance test.** `configEquivPaths` (or `Z_eq_nonintersecting_sum`)
`sorry`-free: `Z lam mu = Σ over non-intersecting families, weight`.

**Contract out.** `PathFamily`, `Nonintersecting`, `Z_eq_nonintersecting_sum`.

**Difficulty.** High (bespoke combinatorics). 1 instance, budget a 2nd.

---

## I4 — Single-path evaluation = `hsuper`  (machine-doc Lemma 2.3)

**Depends on.** I2 (`hsuper`) and I3 (path setup).

**Produce.** `LeanSchur/SixVertex/SinglePath.lean` — the one-path weighted sum
from source `μⱼ+1−j` to sink `λᵢ+1−i` equals `hsuper a b (λᵢ−μⱼ−i+j)`, via the
per-row two-term series (Hardt Lemma 4.3).

**Acceptance test.** `singlePath_eq_hsuper` `sorry`-free.

**Contract out.** `singlePath_eq_hsuper`.

**Difficulty.** Medium. 1 instance.

---

## I5 — Build general Lindström–Gessel–Viennot  (machine-doc Lemma 3.1)

**Depends on.** I1 (needs the path/graph interface from I3's design, but is
otherwise a standalone graph lemma — can start from I3's signatures). Parallel
with I2/I4. **Second-highest-variance chunk — may spill to I5b.**

**Produce.** `LeanSchur/SixVertex/LGV.lean` — the LGV determinant lemma, assembled
from `Matrix.det_apply` (det = Σ_σ sign σ·∏) and `Finset.sum_involution` (the
sign-reversing involution cancelling intersecting families). Recon §D8 confirms
both ingredients exist, so this is assembly, not greenfield — and the result is a
reusable, Mathlib-grade lemma.

**Acceptance test.** `lgv : (Σ over non-intersecting families, wt) = Matrix.det
(fun i j => singlePathSum sⱼ tᵢ)` `sorry`-free, stated generally (not tied to
six-vertex specifics).

**Contract out.** `lgv`.

**Difficulty.** High (but bounded by existing infra). 1 instance, budget a 2nd.

**Fallback.** If I5 stalls, the b=0 milestone (I6) can instead be reached by
**Route D** (Izergin/Lagrange) — recon confirms its engine
(`eq_of_natDegree_lt_card_of_eval_eq`, `PowerSeries`) is present. Treat that as a
parallel safety track, not the default.

---

## I6 — Collapse & Corollary 1.5 at b = 0  (milestone M1)

**Depends on.** I3, I4, I5.

**Produce.** In `SkewSchur.lean`: assemble `Z_eq_nonintersecting_sum` (I3) +
`lgv` (I5) + `singlePath_eq_hsuper` (I4) into the b=0 theorem
`Z lam mu (a) 0 = skewSchur a 0 lam mu = det (h(a))`.

**Acceptance test.** `Z_eq_skewSchur_bzero` `sorry`-free for general `n, λ, μ`.

**Contract out.** `Z_eq_skewSchur_bzero`.

**Difficulty.** Medium (glue, given the pieces). 1 instance.

---

## I7 — Turn on b: full Corollary 1.5  (milestone M2 — the target)

**Depends on.** I6.

**Produce.** Generalise I4/I6 from the one-term `1/(1−za)` series to the two-term
`(1+zb)/(1−za)` already baked into `hsuper`; prove the full theorem.

**Acceptance test.** `Z_eq_skewSchur` `sorry`-free — **this is the Plan 1 target.**

**Contract out.** `Z_eq_skewSchur`.

**Difficulty.** Medium. 1 instance.

---

## I8 — (optional) Route B / Yang–Baxter module  (milestone M3)

**Depends on.** I1. Fully parallel; **not needed for Cor 1.5.** Build only for
Theorem 1.6 (ring structure, Littlewood–Richardson).

**Produce.** `LeanSchur/SixVertex/YangBaxter.lean` — `Rmat`, `yang_baxter`
(the finite `fin_cases <;> ring` check, ledger A1), `rtt`, and `commute_A`.

**Acceptance test.** `yang_baxter` `sorry`-free; `commute_A` `sorry`-free.

**Difficulty.** Medium, mostly `fin_cases`/`ring` bookkeeping that may time out
and need manual `Finset.sum` normalisation. 1 instance, budget a 2nd.

---

## I9 — Blind verification pass  (per `../SONNET.md`)

**Depends on.** I7 (there must be Lean to decompile). A **Sonnet** instance,
working strictly blind (it reads only the `.lean` sources and `SONNET.md`, none
of the human-facing docs), reconstructs `six-vertex-machine-sonnet.md` then
`six-vertex-sonnet.md`. A short follow-up (you or a non-blind instance) diffs the
reconstruction against the originals; divergences flag either a Lean gap or an
overclaim in the prose.

**Difficulty.** Low for the back-translation; the value is in the diff. 1
instance (+ a brief reconciliation).

---

## Summary table

| # | Section | Milestone | Depends on | Difficulty | Instances |
|---|---------|-----------|------------|------------|-----------|
| I1 | Scaffold & convention lock | M0 | — | low–med | 1 |
| I2 | `hsuper` + skewSchur def | L0 | I1 | med | 1 |
| I3 | Paths & config↔paths bijection | M1 | I1 | **high** | 1 (budget 2) |
| I4 | Single-path = `hsuper` | M1 | I2, I3 | med | 1 |
| I5 | Build LGV | M1 | I1/I3 | **high** | 1 (budget 2) |
| I6 | Collapse, Cor 1.5 at b=0 | M1 | I3,I4,I5 | med | 1 |
| I7 | Turn on b, full Cor 1.5 | M2 | I6 | med | 1 |
| I8 | Yang–Baxter (optional) | M3 | I1 | med | 1 (budget 2) |
| I9 | Blind verification | — | I7 | low | 1 |

**Cor 1.5 core (I1–I7): 7 instances, 8–10 realistic. All-in (+I8,+I9): 10–13.**
