import Mathlib

/-!
# The asymmetric six-vertex model: edges, vertices, and Boltzmann weights

This is the convention-lock file for Plan 1 (I1 / milestone M0). It fixes, once
and for all, the correspondence between the six legal local vertex
configurations and their Boltzmann weights, pinned against the figure in
Brubaker–Hardt–Korff–Wood, *Vertex operators via exactly solvable lattice
models* (arXiv:2612.07760v1), equation (1.13) on p.5.

## The locked convention (ledger E1–E5 of `unproven.md`)

An edge carries a go-stone: **black = occupied** (`true`, a path step),
**white = empty** (`false`). At a vertex the four edges are read in the fixed
order **(W, N, E, S)** = (west, north, east, south). Reading BHKW's figure
(1.13) left to right, the six legal patterns and their weights are:

| ωᵢ | weight | W | N | E | S | picture              |
|----|--------|---|---|---|---|----------------------|
| ω₁ | 1      | ○ | ○ | ○ | ○ | empty                |
| ω₂ | bᵢ     | ● | ● | ● | ● | full                 |
| ω₃ | 1      | ○ | ● | ○ | ● | vertical through     |
| ω₄ | aᵢ     | ● | ○ | ● | ○ | horizontal through   |
| ω₅ | aᵢ+bᵢ  | ● | ○ | ○ | ● | turn  W→S            |
| ω₆ | 1      | ○ | ● | ● | ○ | turn  N→E            |

Stone conservation holds in the form `W.toNat + N.toNat = E.toNat + S.toNat`
(W, N are the "incoming" edges, E, S the "outgoing"), see `isLegal_conserves`.
Paths therefore flow **down and to the right** (enter from N or W, leave by S or
E).

**Boundary orientation (BHKW p.6).** In the finite strip the top boundary (above
row 1) carries μ and the bottom boundary (below row n) carries λ, both as the
shifted occupied columns `κⱼ + 1 - j`. The far-left columns (j ≪ -1) are all ω₃
(vertical occupied, horizontal empty) and the far-right columns (j ≫ 1) are all
ω₁ (empty); in particular **both horizontal boundary edges are empty**
(`false`). We index rows top-to-bottom: row `i : Fin n` has weights `aᵢ, bᵢ`, its
north edge is vertical level `i` and its south edge is level `i+1`.

### Free-fermion point
ω₁ω₂ + ω₃ω₄ − ω₅ω₆ = 1·b + 1·a − (a+b)·1 = 0 (`freeFermion`). This single
identity is the engine of the whole Plan-1 proof (Route A).

### E1–E5 resolved
* **E1** (ω₅↔ω₆): ω₅ = turn W→S = aᵢ+bᵢ; ω₆ = turn N→E = 1, per the figure.
* **E2** (c₁↔c₂): the two "turn" vertices are ω₅ (weight aᵢ+bᵢ) and ω₆ (weight 1).
* **E3** (x=a, y=b): horizontal-through ω₄ = aᵢ, full ω₂ = bᵢ (not swapped).
* **E4** (ρ vs δ): shift is `κⱼ + 1 - j`; encoded in `occCols` as `κᵢ + (ℓ-1-i)`
  (a nonneg re-base of the same differences; see `Combinatorics/PartitionColumns`).
* **E5** (which spin is a particle / column order): black (`true`) = particle;
  columns indexed left-to-right increasing.

The green `native_decide` test in `Examples.lean` (Z of λ=(1), μ=∅, n=2 equals
a₁+a₂+b₁+b₂) is the regression guard that these never silently drift.
-/

namespace LeanSchur.SixVertex

/-- An edge state: `true` = occupied (black go-stone / path step),
`false` = empty (white go-stone). -/
abbrev Occ := Bool

/-- A six-vertex configuration on an `n × M` grid of vertices, including the
boundary edges.

* `hor i j` : the horizontal edge to the **left of column `j`** in row `i`
  (there are `M+1` of them per row, indices `0 .. M`).
* `ver i j` : the horizontal **vertical-edge level `i`** in column `j`
  (there are `n+1` levels, indices `0 .. n`; level `i` is the north edge of row
  `i` and the south edge of row `i-1`). -/
structure Config (n M : ℕ) where
  hor : Fin n → Fin (M + 1) → Occ
  ver : Fin (n + 1) → Fin M → Occ

namespace Config

variable {n M : ℕ}

/-- The four edges meeting at vertex `(i, j)`, in the fixed order `(W, N, E, S)`.
`W` is the edge left of column `j`, `E` the edge right of it; `N` is vertical
level `i` (above the row) and `S` is level `i+1` (below). -/
def vertexAt (C : Config n M) (i : Fin n) (j : Fin M) : Occ × Occ × Occ × Occ :=
  (C.hor i j.castSucc, C.ver i.castSucc j, C.hor i j.succ, C.ver i.succ j)

end Config

variable {R : Type*} [CommRing R]

/-- The Boltzmann weight of a local `(W, N, E, S)` pattern in a row with
parameters `a, b`. The six legal patterns get the locked weights of the table
above; **every illegal (non-stone-conserving) pattern gets weight `0`**, so a
product of `legalWeight`s over a configuration automatically vanishes unless the
configuration is admissible. -/
def legalWeight (a b : R) : Occ → Occ → Occ → Occ → R
  | false, false, false, false => 1        -- ω₁
  | true,  true,  true,  true   => b        -- ω₂
  | false, true,  false, true   => 1        -- ω₃
  | true,  false, true,  false  => a        -- ω₄
  | true,  false, false, true   => a + b    -- ω₅
  | false, true,  true,  false  => 1        -- ω₆
  | _,     _,     _,     _      => 0

/-- The six legal (stone-conserving) local patterns, as a predicate. -/
def IsLegal : Occ → Occ → Occ → Occ → Prop
  | false, false, false, false => True      -- ω₁
  | true,  true,  true,  true   => True      -- ω₂
  | false, true,  false, true   => True      -- ω₃
  | true,  false, true,  false  => True      -- ω₄
  | true,  false, false, true   => True      -- ω₅
  | false, true,  true,  false  => True      -- ω₆
  | _,     _,     _,     _      => False

instance (W N E S : Occ) : Decidable (IsLegal W N E S) := by
  cases W <;> cases N <;> cases E <;> cases S <;> unfold IsLegal <;> infer_instance

/-- Stone conservation `W + N = E + S` holds for every legal vertex. This records
that the six patterns of the locked convention really are the stone-conserving
ones (the "six" of six-vertex). -/
theorem isLegal_conserves {W N E S : Occ} (h : IsLegal W N E S) :
    W.toNat + N.toNat = E.toNat + S.toNat := by
  cases W <;> cases N <;> cases E <;> cases S <;> simp_all [IsLegal]

/-- **Free-fermion point.** Under the locked labelling,
`ω₁ω₂ + ω₃ω₄ − ω₅ω₆ = b + a − (a+b) = 0`. This is the one algebraic identity the
entire Route-A proof (non-intersecting paths ⇒ determinant) consumes. -/
theorem freeFermion (a b : R) :
    legalWeight a b false false false false * legalWeight a b true true true true
      + legalWeight a b false true false true * legalWeight a b true false true false
      - legalWeight a b true false false true * legalWeight a b false true true false = 0 := by
  simp only [legalWeight]
  ring

/-- An illegal (non-stone-conserving) pattern has weight `0`. This is the formal
statement of "admissibility is baked into the weight": a configuration with any
illegal vertex contributes `0` to `Z`. -/
theorem legalWeight_eq_zero_of_not_isLegal (a b : R) {W N E S : Occ}
    (h : ¬ IsLegal W N E S) : legalWeight a b W N E S = 0 := by
  cases W <;> cases N <;> cases E <;> cases S <;> simp_all [IsLegal, legalWeight]

end LeanSchur.SixVertex
