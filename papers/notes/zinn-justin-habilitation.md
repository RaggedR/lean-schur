# Zinn-Justin habilitation (arXiv:0901.0665) — notes for BHKW Lean formalization

Source: *Six-Vertex, Loop and Tiling models: Integrability and Combinatorics*, P. Zinn-Justin,
habilitation thesis. 79pp. Sections read: Introduction, §1 (free fermions / Schur functions /
plane partitions), §2.1–2.5 (six-vertex model, R-matrix, YBE, DWBC, Izergin's formula).
Skipped: §3 (loop models / Razumov–Stroganov), §4 (qKZ), §5 (geometry) — not relevant to the
finite BHKW combinatorial target.

## 0. Overall relevance: **HIGH**

This is the textbook development of exactly the machinery BHKW use (YBE → commuting transfer
matrices → Korepin-style recurrence → closed determinant formula), but ZJ does it for the
**domain-wall-boundary-condition (DWBC) partition function with Izergin's determinant**, not
directly for the **skew-Schur / Jacobi–Trudi** case BHKW need. The two live side by side in ZJ
(§1.2 derives Jacobi–Trudi via free fermions / LGV; §2 derives DWBC via YBE), but ZJ never
explicitly closes the loop "transfer matrix commutation ⇒ Jacobi–Trudi for the asymmetric model
at the free-fermion point" the way BHKW do. For Lean purposes, ZJ's biggest value is:
(a) a very clean, finite, checkable statement of Jacobi–Trudi via Wick's theorem / LGV
(§1.2.2, §1.2.6) that is a **direct, already-finite Lean target**, and
(b) the YBE/commuting-transfer-matrix argument in its most transparent form (§2.2), which is
the general pattern BHKW specialize to get their Corollary 1.5.

---

## 1. Boltzmann weights, parametrization, relation to BHKW

**Six vertex types** (Fig. 9, §2.1.2): weights $a_1,a_2,b_1,b_2,c_1,c_2$ assigned to the six
arrow-conservation-respecting configurations at a vertex. Partition function
$Z=\sum_{\text{configs}}\prod_{\text{vertex}}(\text{weight})$.

- Only the **product** $c^2=c_1c_2$ matters when boundary conditions are fixed (the difference
  in counts of the two $c$-types is a boundary invariant). Electric fields: $a_1=ae^{E_x+E_y}$,
  $a_2=ae^{-E_x-E_y}$, $b_1=be^{-E_x+E_y}$, $b_2=be^{E_x-E_y}$; "no field" case sets
  $a_1=a_2=a$, $b_1=b_2=b$, $c_1=c_2=c$ (eq. between (2.1)-ish, p.21).

- **Standard quantum-group parametrization** (§2.2.1, eq. 2.4):
  $$a = qx-q^{-1}x^{-1},\qquad b=x-x^{-1},\qquad c=q-q^{-1}$$
  with $x$ the spectral parameter (ratio of two line-attached spectral parameters) and $q$ fixed
  (related to anisotropy $\Delta=(q+q^{-1})/2$).

- **Free-fermion point is $\Delta=0$**, i.e. $q=\pm i$ (§2.4). At this point ZJ derives (§2.4.1,
  via a NILP/path recoding of vertex configurations, Fig. 11) a **4-parameter family**
  $\alpha,\beta,\gamma,\delta,\epsilon$ with
  $$a_1=\alpha\beta\delta,\quad a_2=1,\quad b_1=\beta\epsilon,\quad b_2=\alpha\gamma,\quad
  c_1=\delta+\epsilon\gamma,\quad c_2=\alpha\beta$$
  and the defining **free-fermion condition** $a_1a_2+b_1b_2-c_1c_2=0$ (only 4 of the 5 nominal
  parameters are independent). This free-fermion condition is the finite algebraic identity that
  replaces the full YBE at this special point, and it is exactly analogous to BHKW's
  $R(a,b,c,d)$ weights $a+d,\,b+c,\,d-b,\,a-c,\,a+b,\,c+d$ (their weights also satisfy a
  quadratic free-fermion relation — this is the hallmark of the free-fermion six-vertex family).
  **BHKW's own weights** ($\omega_1=\omega_3=\omega_6=1$, $\omega_2=b_i$, $\omega_4=a_i$,
  $\omega_5=a_i+b_i$, row-dependent) are a *row-inhomogeneous, asymmetric* instance of this
  free-fermion family — ZJ's §2 treatment is for the arrow-reversal-symmetric case
  ($a_1=a_2$ etc.) with a single spectral parameter per row, so **the exact dictionary between
  ZJ's $(\alpha,\beta,\gamma,\delta,\epsilon)$ and BHKW's $(a_i,b_i)$ is not spelled out in ZJ and
  would need to be worked out by hand** — flagged as a convention-mismatch item, see §7 below.

- **Five-vertex degenerations** (§2.4.3): send one of $a,b\to0$ (forbid one vertex type). Two
  sub-cases given explicitly (sending $a_1\to0$, resp. $b_1\to0$), each reducing to NILPs on the
  square lattice, matching §1.2.4's lattice-fermion transfer matrix. This is likely the cleanest
  bridge to BHKW, whose six-vertex model is literally asymmetric (row-dependent, only 5 of 6
  weights nonzero/nontrivial — $\omega_1=\omega_3=\omega_6=1$ is the "trivial" triple, so their
  model already **is** one of these degenerate free-fermion five-vertex families, just phrased
  without ZJ's $\alpha..\epsilon$ notation).

## 2. R-matrix and Yang–Baxter equation

**Statement** (§2.2, eq. between 2.3 and 2.4): $R(x)$ is the $4\times4$ matrix (eq. 2.1, basis
ordered $\to\uparrow,\to\downarrow,\leftarrow\uparrow,\leftarrow\downarrow$):
$$R=\begin{pmatrix}a&0&0&0\\0&b&c&0\\0&c&b&0\\0&0&0&a\end{pmatrix}$$
with $a,b,c$ as in §1 above (eq. 2.4, functions of spectral ratio $x$ and fixed $q$). The YBE is
$$R_{12}(x_2/x_1)\,R_{13}(x_3/x_1)\,R_{23}(x_3/x_2) = R_{23}(x_3/x_2)\,R_{13}(x_3/x_1)\,R_{12}(x_2/x_1)$$
acting on a triple tensor product (three auxiliary/quantum spaces), **exactly the braid-type
identity used for $S$-matrices of integrable field theories** — ZJ explicitly draws the analogy.

**Proof method**: ZJ does **not** give or reference an explicit finite case-check / 6×6 (or here
really a finite-dimensional, generically 8×8 acting on $(\mathbb{C}^2)^{\otimes3}$) brute
verification in this text — the YBE for the six-vertex $R$-matrix is simply *stated* as a known
identity (citing it as "remarkable," standard in the integrable-systems literature going back to
Baxter/Sutherland). **This means: for a Lean formalization, the YBE itself must be proved as a
raw algebraic/finite identity independent of ZJ** — i.e. by direct expansion of the matrix
product on $(\mathbb C^2)^{\otimes 3}$ (8-dimensional), checking it reduces to trigonometric/
rational identities in $a,b,c$ (or in $q,x_1,x_2,x_3$). This is realistically the single
best-suited finite lemma for a `decide`/`ring`-style Lean proof: fix the $4\times4$ $R(x)$ matrix
entries as rational functions of $x,q$, expand both sides of YBE as $8\times8$ matrices, and
check entrywise equality is a polynomial identity in $q,x_1,x_2,x_3$ (clearing denominators).
ZJ also states the companion **unitarity equation** (§2.2.1, after Fig. 10):
$$R_{12}(x)R_{21}(x^{-1}) = (qx-q^{-1}x^{-1})(qx^{-1}-q^{-1}x)\cdot I$$
— another clean finite polynomial identity, useful as a sanity-check lemma before tackling YBE.

## 3. Transfer matrix / monodromy matrix and RTT / commutation

**Transfer matrix** (eq. 2.2, 2.3, 2.5): with auxiliary space $0$ and $L$ "quantum" sites,
$$T_L(x) = \mathrm{tr}_0\big(R_{0L}(x)\cdots R_{02}(x)R_{01}(x)\,\Omega\big)$$
($\Omega$ a diagonal twist operator, trivial if untwisted). More generally the **inhomogeneous**
transfer matrix attaches a separate spectral parameter $y_i$ to each site $i$:
$$T_L(x;y_1,\dots,y_L) = \mathrm{tr}_0\big(R_{0L}(y_L/x)\cdots R_{02}(y_2/x)R_{01}(y_1/x)\,\Omega\big)$$
— **this inhomogeneous form is exactly BHKW's setup**, with their row parameters $a_i,b_i$ encoded
as the $y_i$'s (ZJ: "the same commutation relations hold for fixed $y_i$ and variable $x$").

**Commutation statement** (§2.2.2, no equation number, directly under eq. 2.5):
$$[T_L(x), T_L(x')] = 0$$
proved by **repeated application of the YBE** ("Baxter's railroad argument": insert
$R_{0'0}(x'/x)$, slide it through the whole row of $R$'s using YBE vertex-by-vertex, cancel at
the far end via unitarity/periodicity). ZJ states this is "well known" and that the full
structure is captured by the **RTT relations**
$$R_{12}(x/x')\,T_1(x)\,T_2(x') = T_2(x')\,T_1(x)\,R_{12}(x/x')$$
(monodromy matrices $T_1,T_2$ acting on auxiliary space 1, resp. 2, tensored over the full
quantum chain), of which $[T_L(x),T_L(x')]=0$ is the $\mathrm{tr}_1\mathrm{tr}_2$ corollary.
**No explicit finite proof of RTT is given in this text either** — it's asserted as standard
(citing the algebraic Bethe ansatz reference [31] = Faddeev–Sklyanin–Takhtajan). **For Lean**:
RTT itself, for fixed small $L$, reduces to an iterated application of the already-proven YBE —
so RTT is a *derived* lemma (by induction on $L$, sliding one $R$ matrix past $L$ others), not an
independent axiom. This induction is the single cleanest "crux lemma" candidate: prove
$R_{0'0}$ commutes past $\prod_i R_{0i}(y_i/x)R_{0'i}(y_i/x')$ one factor at a time using YBE.

## 4. Partition function = Schur / skew-Schur: the LGV route (this is in §1, not §2!)

ZJ's chain for Jacobi–Trudi (§1.2.1–1.2.6), independent of the vertex-model machinery of §2, is
the **cleanest existing finite argument** and maps directly onto a Lean proof strategy:

1. **Free-fermion definition** (1.13): $s_\lambda[t] = \langle \ell|e^{H[t]}|\lambda;\ell\rangle$,
   $H[t]=\sum_{q\ge1} t_qJ_q$ a sum of commuting currents.
2. **Wick's theorem** (1.16): since $H[t]$ is quadratic in the free fields, any fermionic
   correlator factors as a determinant of two-point functions:
   $$\langle\ell|\psi_{i_1}[0]\cdots\psi_{i_n}[0]\,\psi^\star_{j_1}[t]\cdots\psi^\star_{j_n}[t]|\ell\rangle
   = \det_{1\le p,q\le n}\langle\ell|\psi_{i_p}[0]\,\psi^\star_{j_q}[t]|\ell\rangle$$
3. Applying this to $s_{\lambda/\mu}[t]$ (padding $\lambda,\mu$ to $n$ parts) gives directly
   $$s_{\lambda/\mu}[t] = \det_{1\le p,q\le n}\big(h_{\lambda_q-\mu_p-q+p}[t]\big)\qquad(1.18)$$
   where $h_k[t]$ is a single two-point function
   $\langle1|e^{H[t]}\psi^\star_{k+1/2}|0\rangle$, with generating function
   $\sum_k h_k[t]z^k = \exp(\sum_{q\ge1}t_qz^q)$ (eq. 1.17).
4. **This is exactly BHKW's Corollary 1.5 target**: with $t_q=\frac1q\sum_i(a_i^q-(-b_i)^q)$ (the
   "supersymmetric"/two-alphabet Miwa variables, ZJ Remark 2 after eq. 1.23), the generating
   function becomes $\prod_i\frac{1+zb_i}{1-za_i}$ — **literally BHKW's defining identity for
   $h_n(a|b)$** quoted in the task context. So **ZJ's eq. (1.18)+(1.17)+Remark 2 is already,
   verbatim, BHKW's Corollary 1.5** (skew Jacobi–Trudi with two alphabets), just derived by free
   fermions rather than by the vertex model + YBE route. This is a strong hint for the Lean
   formalization: **the Wick-theorem/LGV proof of Jacobi–Trudi may be a shorter, more tractable
   path to BHKW's Cor 1.5 than going through the full YBE/transfer-matrix machinery**, if the
   goal is just the determinant identity and not the vertex-model interpretation per se.
5. **LGV restatement** (§1.2.6, eq. 1.25): the same determinant is cast as the
   Lindström–Gessel–Viennot formula for non-intersecting lattice paths (NILPs) on an explicit
   bipartite directed graph (Fig. 2): $N(i_1,\dots,i_n;j_1,\dots,j_n)=\det_{p,q}N(i_p;j_q)$,
   where $N(i;j)$ (single-path weighted sum) is computed in closed form as
   $\sum_k h_k(x_1,\dots,x_n)z^k=\prod_i(1-zx_i)^{-1}$ for particles (eq. after 1.25) and
   $\sum_k e_k(x_1,\dots,x_n)z^k = \prod_i(1+zx_i)$ for holes — **both single-variable rational
   generating-function identities, good candidates for direct finite Lean lemmas** (they are
   essentially the defining property of complete/elementary symmetric functions and provable by
   induction on $n$ or by `ring`/`field_simp` after clearing denominators).
6. **Sign rule in LGV** (§1.2.6, paragraph after 1.25): when path-sets realize an off-identity
   permutation $w$ of the pairing $i_k\to j_{w(k)}$, there's an extra sign $\mathrm{sgn}(w)$ —
   but for a **planar graph with non-crossing-forced boundary** (BHKW's situation, start/end
   points ordered so no two paths could swap endpoints), only the identity permutation
   contributes and the sign is always $+1$. This planarity argument ("no paths possible between
   them") is informal in ZJ — if BHKW's formalization needs the general LGV lemma this sign
   bookkeeping is a nontrivial side-condition to formalize, but if it only needs the planar
   special case it is comparatively easy (reduces to: any nonidentity permutation forces two
   path endpoints to cross, contradiction with lattice planarity + orientation).

## 5. Single clean finite/combinatorial lemma — best direct Lean targets

Two stand out as self-contained, already-finite statements:

- **(a) Generating function for $h_k$/$e_k$** (§1.2.6, no eq. number, directly before 1.25):
  $$\sum_{k\ge0}h_k(x_1,\dots,x_n)z^k=\prod_{i=1}^n\frac1{1-zx_i},\qquad
  \sum_{k\ge0}e_k(x_1,\dots,x_n)z^k=\prod_{i=1}^n(1+zx_i)$$
  — purely combinatorial/algebraic, no integrability needed, directly gives BHKW's defining
  equation $\prod_i(1+zb_i)/(1-za_i)=\sum_n z^nh_n(a|b)$ once alphabets are doubled.
- **(b) Jacobi–Trudi via Wick's theorem** (eq. 1.18/1.19): the determinant formula
  $s_{\lambda/\mu}[t]=\det(h_{\lambda_q-\mu_p-q+p}[t])$, provable purely by the finite
  Wick/Leibniz expansion (1.16) — this is BHKW's Cor 1.5 itself, modulo identifying their
  partition-function-equals-$s_{\lambda/\mu}$ statement with ZJ's bra-ket definition (1.14).

## 6. Lattice/boundary conventions, partition ↔ Maya/path encoding

- **Maya diagram / fermion encoding** (§1.1.1, implicit via eq. 1.6–1.7, used throughout):
  a partition $\lambda$ ↔ a half-infinite 0/1 sequence on $\mathbb{Z}+\tfrac12$ (particle/hole
  positions $\lambda_i-i+\tfrac12$), the standard Maya-diagram dictionary. Dual column lengths
  $\lambda'$ give the hole-picture via "particle-hole duality" (used to get the *dual*
  Jacobi–Trudi/eq. 1.21–1.22 from $e_k$ instead of $h_k$).
- **Path picture** (§1.2.4–1.2.6, Fig. 1–3): reading a semistandard Young tableau as a
  time-ordered sequence of lattice-fermion hops; **particle trajectories read row-by-row, hole
  trajectories read column-by-column** of the SSYT; each extra box = one right-move
  (particle) / left-move (hole). Skew SSYT = fermion trajectories with arbitrary (non-vacuum)
  initial state — this is the general $\lambda/\mu$ case BHKW need.
- **DWBC convention** (§2.5.1, Fig. 14): $n\times n$ grid, **all vertical external edges point
  outward, all horizontal external edges point inward**; spectral parameters $x_i$ on rows,
  $y_j$ on columns, weight of a configuration $\prod_{i,j}w(y_j/x_i)$ (ratio convention, as in
  the transfer matrix). This DWBC setup is the *other* finite ZJ target (closed Izergin
  determinant, §2.5.3, eq. 2.7) — structurally the same genre of result as Jacobi–Trudi
  (symmetric function of $x$'s and $y$'s, degree bound, recursion, closed determinant) but it is
  **a different theorem** (ASM/DWBC count, not skew Schur) — relevant only as a *methodological*
  parallel (Korepin's three defining properties → recursion → guess-and-check closed form, §2.5.2
  –2.5.3), not as a source of lemmas BHKW can cite directly.

## 7. Convention mismatches vs BHKW — risks for formalization

- **Symmetric vs asymmetric weights.** ZJ's §2 vertex model (the YBE/R-matrix/DWBC chapter) is
  the *arrow-reversal-symmetric*, single-spectral-parameter-per-line model ($a_1=a_2=a$ etc.).
  BHKW's model is **row-asymmetric** from the start (row-dependent $a_i,b_i$, and only
  $\omega_1=\omega_3=\omega_6=1$, i.e. genuinely 3 distinct nontrivial weights per row, not the
  symmetric 3-pair structure). The bridge is ZJ's **free-fermion point + five-vertex
  degenerations** (§2.4, esp. 2.4.3), not the generic-$q$ R-matrix of §2.2 — conflating the two
  would be a mistake: **the general YBE of §2.2 is for the symmetric, $q$-deformed model; BHKW
  sit at the free-fermion specialization where the relevant identity degenerates to the simple
  quadratic relation $a_1a_2+b_1b_2=c_1c_2$**, not the full trigonometric YBE.
- **Spectral parameter placement/normalization.** ZJ always uses **ratios** $x_j/x_i$ or
  $y_j/x_i$ (homogeneous, difference-type spectral parameters, natural for the multiplicative
  $q$-deformed R-matrix); BHKW's weights are stated **additively** ($a+d,\,b+c,\,d-b,\,a-c$,
  etc.) in the problem context — i.e. BHKW's model is the **rational / additive degeneration**
  of the trigonometric model ZJ parametrizes with $q,x$. This is a standard
  trigonometric-to-rational limit but is **not performed anywhere in this text** — it would need
  to be done by hand (the limit $q\to1$, $x\to1+\epsilon\cdot(\text{spectral param})$ of
  $a=qx-q^{-1}x^{-1}$ etc.) if one wants to derive BHKW's weights as a literal limit of ZJ's.
- **No explicit YBE/RTT finite proof anywhere in this text.** Both are *cited* as standard, not
  proved by brute force. A Lean formalization cannot lean on ZJ for the actual YBE
  verification — it must be done independently (see §2 above: recommend direct $8\times8$ matrix
  expansion as rational functions of $q,x_1,x_2,x_3$, cleared of denominators, checked by `ring`
  after full expansion — likely large but mechanical).
- **Sign/orientation of LGV.** ZJ's planar LGV argument that only the identity permutation
  contributes is stated informally ("no paths possible between them") — if the Lean proof needs
  this as a lemma rather than assuming planarity directly, it will need its own proof (e.g. by
  an explicit order/crossing argument on $\mathbb Z+\frac12$), not reusable from ZJ as stated.

## Bottom line for the formalizer

The **(1.18) Jacobi–Trudi-via-Wick + (§1.2.6) LGV generating-function** route is the most
directly Lean-able path to BHKW's Corollary 1.5 and may be *shorter* than going through YBE +
commuting transfer matrices at all, since BHKW's own six-vertex/R-matrix apparatus is really
scaffolding to re-derive exactly this determinant identity. If the goal is specifically to
formalize BHKW's **vertex-model proof** (not just the end result), the two genuine "crux
lemmas" needing original (non-ZJ-sourced) finite proofs are: (i) the $8\times8$ YBE identity for
the free-fermion-point $R$-matrix (or its rational-degeneration analogue matching BHKW's
weights), and (ii) the RTT-by-induction argument (§3 above) that promotes YBE to transfer-matrix
commutativity — both are mechanical but long, and ZJ gives the right shape of the argument
without supplying the actual algebra.
