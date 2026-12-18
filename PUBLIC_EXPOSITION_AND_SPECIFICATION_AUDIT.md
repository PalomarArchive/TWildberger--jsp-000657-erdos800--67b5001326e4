# Public Mathematical Exposition & Specification Audit: Erdős Problem #800 (`JSP-000657`)

**Title:** Alon's Linear Ramsey Theorem for Subdivided Graphs (`JSP-000657` / Erdős Problem #800)  
**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539))
and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*,
[ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` ·
`0` `sorry`s · `0` custom axioms · `0` `native_decide`

---

## 1. Historical & Mathematical Context: Burr–Erdős (1975) to Alon (1994)

For a finite simple graph $G$, its **diagonal two-colour Ramsey number** $R(G) = R(G, G)$ is the
least integer $N \ge 0$ such that every $2$-colouring of the edges of the complete graph $K_N$
contains a monochromatic (not necessarily induced) copy of $G$. While $R(K_n)$ grows exponentially
($2^{n/2} \le R(K_n) \le 4^n$), **Stefan A. Burr and Paul Erdős (1975)** launched a foundational
program (*"On the magnitude of generalized Ramsey numbers for graphs"*, *Colloq. Math. Soc. János
Bolyai* **10**, Vol. I, 215–240) classifying *Ramsey-linear* graph families—sparse families
$\mathcal{F}$ for which an absolute constant $C > 0$ satisfies $R(G) \le C |V(G)|$ for all
$G \in \mathcal{F}$.

Burr and Erdős conjectured that bounded-degree graphs (proved by Chvátal, Rödl, Szemerédi, and
Trotter in 1983 via Szemerédi's Regularity Lemma) and, far more generally, **$d$-degenerate**
graphs have linear Ramsey numbers. Because a $2$-degenerate graph can have unbounded maximum
degree, Burr and Erdős singled out a decisive test problem—catalogued as
**[Erdős Problem #800](https://www.erdosproblems.com/800)** (`JSP-000657`)—on $1$-subdivided
graphs and graphs without adjacent vertices of degree at least $3$:

> **Erdős Problem #800 (Burr–Erdős 1975; Alon 1994, Theorem 1.1):**  
> *Does there exist an absolute constant $C > 0$ such that every $n$-vertex simple graph $G$
> with no two adjacent vertices of degree $\ge 3$ satisfies*
> $$R(G) \le C n\,?$$

Erdős Problem #800 lies strictly beyond bounded-degree Ramsey theory for two reasons:
1. **Unbounded Hub Degrees:** An $n$-vertex graph $G$ in this class may contain hubs of degree up
   to $n - 1$ (stars $K_{1, n-1}$, $K_{2, n-2}$, windmills, or the $1$-subdivision of
   $K_{\lfloor\sqrt{2n}\rfloor}$, which has $\Theta(\sqrt{n})$ hubs each of degree $\Theta(\sqrt{n})$),
   where Regularity Lemma blow-up bounds are exponential in $\Delta(G)$.
2. **Non-Bipartiteness (Odd Cycles & Triangles):** $G$ need not be bipartite—for example, a
   windmill of triangles sharing a hub of degree $n - 1$ whose rim vertices have degree $2$, or
   odd cycles built by connecting high-degree hubs along paths of degree-$2$ vertices.

In *"Subdivided graphs have linear Ramsey numbers"* (*Journal of Graph Theory* **18**(4) (1994),
343–347), **Noga Alon** resolved Erdős Problem #800 in the affirmative via an early common-neighbor
second-moment technique that evolved into **Dependent Random Choice (DRC)** (Kostochka–Rödl 2001,
Fox–Sudakov 2011; Lee 2017 later settled the full Burr–Erdős $d$-degenerate conjecture).

---

## 2. Structural Anatomy & Component-Free Fixed-$H$ $3$-Colouring (`Erdos800/Coloring.lean`)

Let $G = (V, E)$ be an $n$-vertex simple graph with no two adjacent vertices of degree $\ge 3$.
Then $H_0 := \{v \in V : \deg_G(v) \ge 3\}$ is an **independent set** in $G$, and every vertex in
$L_0 := V \setminus H_0$ has $\deg_G(v) \le 2$.

Rather than decomposing $G[L_0]$ into path and cycle connected components—which requires walk/trail
classification boilerplate—`exists_three_coloring_erdos800` proves a **component-free strong
induction** on $m = |S \setminus H|$ for any active set $S \subseteq V$ and independent set
$H \subseteq S$ such that $\forall w \in S \setminus H,\ |N_G(w) \cap S| \le 2$:

1. **Base ($S \setminus H = \emptyset$):** Assign colour $0 \in \mathrm{Fin}\ 3$ to all vertices.
2. **Leaf/Path Step ($\exists w \in S \setminus H,\ |N_G(w) \cap (S \setminus H)| \le 1$):**
   Colour $(S \setminus \{w\}, H)$ by the induction hypothesis. Every neighbour of $w$ in $H$ has
   colour $0$, and $w$ has at most *one* neighbour in $S \setminus H$, leaving at least one colour
   in $\{1, 2\}$ free for $w$.
3. **Isolated-Cycle Absorption ($\forall w \in S \setminus H,\ |N_G(w) \cap (S \setminus H)| \ge 2$):**
   Pick $w_0 \in S \setminus H$. Since $|N_G(w_0) \cap (S \setminus H)| \ge 2 \ge |N_G(w_0) \cap S|$,
   we have $N_G(w_0) \cap (S \setminus H) = N_G(w_0) \cap S$. Thus $w_0$ has **zero** neighbours
   in $H$, so $H' := H \cup \{w_0\}$ remains independent in $G$ with $|S \setminus H'| = m - 1$.

Applying this at $(V, H_0)$ yields a proper $3$-colouring $c : V \to \mathrm{Fin}\ 3$ partitioning
$V = V_1 \sqcup V_2 \sqcup V_3$ ($V_i = c^{-1}(i - 1)$) such that **$H_0 \subseteq V_1$ and every
vertex $w \in V_2 \cup V_3$ satisfies $\deg_G(w) \le 2$**.

---

## 3. Dichotomy & Multi-Scale Dependent Random Choice (`C = 524288 = 2^{19}`)

Any proof of $R(G) \le C n$ for $3$-chromatic graphs must navigate two opposite $2$-colourings of
$K_N$ ($N = 524288 n$, $n \ge 1$):

| Host Colouring $(R, R^c)$ of $K_N$ | Behaviour of Majority Colour $\Gamma$ | How $G$ Embeds |
| :--- | :--- | :--- |
| $R = K_{N/2, N/2}$ (complete bipartite) | $\Gamma = R$ is triangle-free (bipartite) | Sparse-subset branch embeds $G \sqsubseteq \Gamma^c$ (cliques $K_{N/2}$) |
| $R \sim G(N, 1/2)$ (random colouring) | Both $R, R^c$ lack large cliques | Peeling + DRC embeds $G \sqsubseteq \Gamma$ via internal triangles in $A_1$ |
| Hamming-ball graph on $\{0,1\}^m$ | Constant-density DRC has $\Theta(|A|)$ bad degree | Multi-scale chain $\widetilde{A}_k$ ($Q_k = 96^k$) embeds $1$-subdivided $K_{\sqrt{2n}}$ |

### 3.1 Golden Embedding, Sparse-Subset Corollary & Density Peeling (`Erdos800/Coloring.lean`)

- **Golden Embedding Lemma (`isContained_of_bounded_compl_deg`):** If $W \subseteq \mathrm{Fin}\ N$
  has $|W| \ge 2k + n$ and every $x \in W$ has at most $k$ $\Gamma^c$-neighbours in $W$, applying
  `extend_independent_into_pool` across $V_1$, then $V_2$, then $V_3$ yields $G \sqsubseteq \Gamma$
  (each vertex in $V_2 \cup V_3$ has $\le 2$ prior neighbours, excluding $\le 2k + n - 1 < |W|$ slots).
- **Sparse-Subset Corollary (`twelve_mul_internalDegSum_gt_sq`):** If $\neg(G \sqsubseteq \Gamma^c)$
  and $M = |W| \ge 6n$, setting $k = \lfloor M / 6 \rfloor \ge n$ in the Golden Embedding Lemma on
  $\Gamma^c$ shows that $\{x \in W : \deg_{\Gamma[W]}(x) \le k\}$ has size $< 2k + n \le 3k \le M/2$.
  Thus $> M/2$ vertices in $W$ have internal $\Gamma$-degree $\ge k + 1 > M/6$, giving
  $12 \sum_{x \in W} \deg_{\Gamma[W]}(x) > M^2$.
- **Potential-Function Peeling (`exists_subset_min_internalDeg`):** Deleting any $x_0 \in S$ with
  $24 \deg_{\Gamma[S]}(x_0) \le M$ preserves $\Psi(S) = 12 D(S) + M(M - |S|) > M^2$, terminating at
  $A_1 \subseteq W$ with $12 |A_1| > M$ and **$\forall x \in A_1,\ 24 \deg_{\Gamma[A_1]}(x) > M$**.

### 3.2 Purely Deterministic Multi-Scale DRC Hierarchy (`Erdos800/DependentRandomChoice.lean`)

Let $\mathrm{isBad}(\Gamma, n, x, y) :\iff |N_\Gamma(x) \cap N_\Gamma(y)| < n$, and on $V_1$ define
$\mathrm{bridgeAdj}(u_1, u_2)$ iff $u_1 \neq u_2 \in V_1$ share a common neighbour $z \notin V_1$.
Since $\deg_G(z) \le 2$, $|(N_G(z) \cap V_1).\mathrm{offDiag}| \le 2$, so
$\sum_{u \in V_1} \mathrm{bridgeDeg}(u) \le 2n$ (`sum_bridgeDeg_le_two_mul_card`).

Why single-scale DRC fails: on the $1$-subdivision of $K_{\lfloor\sqrt{2n}\rfloor}$, the bridge
graph on $V_1$ contains a clique of size $\Theta(\sqrt{n})$, so a fixed bad-degree fraction
$\delta |A|$ fails as soon as $\delta \sqrt{n} \ge 1$. Instead, we select the majority colour
$\Gamma \in \{R, R^c\}$ ($4 \sum \deg_\Gamma \ge N^2$) and high-degree pool
$V^* = \{x : 8 \deg_\Gamma(x) \ge N\}$ ($8 |V^*| \ge N$). Our **Cauchy–Schwarz + Markov pruning
step (`step_drc`)** takes any nonempty $U \subseteq V^*$ with $Q_0 \cdot \mathrm{badPairs}(U) \le |U|^2$
and $512 Q_1 n \le Q_0 N$, averages $144 |U \cap N_\Gamma(z)|^2$ against
$|U|^2 + 576 Q_1 \cdot \mathrm{badPairs}(U \cap N_\Gamma(z))$ ($64 \times 576 = 36864 \le 80 \times 512$),
and prunes the top half of bad-degree vertices to obtain $U_{\mathrm{clean}} \subseteq U$ with
$|U| \le 24 |U_{\mathrm{clean}}|$, $Q_1 \cdot \mathrm{badPairs}(U_{\mathrm{clean}}) \le |U_{\mathrm{clean}}|^2$,
and $Q_1 \cdot \mathrm{badDeg}_{U_{\mathrm{clean}}}(x) \le |U_{\mathrm{clean}}|$.

1. Applying `step_drc` ($Q_0 = 1 \to Q_1 = 1000$) to $V^*$ yields $A_1''$ ($M = |A_1''| \ge 2730 n$).
   Assuming $\neg(G \sqsubseteq \Gamma^c)$, peeling $A_1''$ yields $A_1 \subseteq A_1''$ with
   $|A_1| \ge 227 n$, $24 \deg_{\Gamma[A_1]}(x) > M$, and $1000 \cdot \mathrm{badDeg}_{A_1}(x) \le M$.
2. Iterating `step_drc` from $\widetilde{A}_0 = A_1$ with **$Q_k = 96^k$** ($512 \times 96 n \le N$)
   yields $A_1 = \widetilde{A}_0 \supseteq \widetilde{A}_1 \supseteq \widetilde{A}_2 \supseteq \cdots$
   with $8n \le 24^{k-1} |\widetilde{A}_k|$ and
   $96^k \cdot \mathrm{badDeg}_{\widetilde{A}_k}(x) \le |\widetilde{A}_k|$ for all $k \ge 1$!

### 3.3 Three-Stage Embedding (`Erdos800/Embedding.lean`)

1. **Stage 1 (`stage1_embed_V1`):** For $S_k = \{u \in V_1 : \mathrm{bridgeDeg}(u) \ge 24^{k-1}\}$,
   Markov gives $24^{k-1} |S_k| \le 2n$, so $4 |S_k| \le |\widetilde{A}_k|$ and $S_{2n+2} = \emptyset$.
   Inducting downward from $k = 2n + 1$ to $1$, each $u \in S_k \setminus S_{k+1}$ has $< 24^k$
   already-embedded bridge neighbours in $\widetilde{A}_k$, forbidding at most
   $\frac{1}{4}|\widetilde{A}_k| + (24/96)^k |\widetilde{A}_k| \le \frac{1}{2}|\widetilde{A}_k|$
   slots! Isolated hubs $V_1 \setminus S_1$ then embed greedily into $A_1$.
2. **Stage 2 (`stage2_embed_V2prime`):** Split $V_2$ into
   $V_{2,\mathrm{bridge}} = \{v \in V_2 : |N_G(v) \cap V_1| \ge 2\}$ and
   $V_2' = \{v \in V_2 : |N_G(v) \cap V_1| \le 1\}$. Each $v \in V_2'$ has $\le 1$ neighbour in $V_1$
   (candidate pool in $A_1$ of size $> M / 24$) and $\le 2$ two-path partners through $V_3$ (each
   forbidding $\le M / 1000$ slots in $A_1$), leaving $> \frac{M}{24} - \frac{2M}{1000} - n > 0$
   choices in $A_1$ and certifying non-`isBad` for all common neighbours of $V_{2,\mathrm{bridge}} \cup V_3$.
3. **Stage 3 (`stage3_embed_rest`):** Every $z \in V_{2,\mathrm{bridge}}$ satisfies
   $N_G(z) \subseteq V_1$, so $V_{2,\mathrm{bridge}} \cup V_3$ is an **independent set** in $G$ of
   degree $\le 2$ into $V_1 \cup V_2'$. Every single neighbour has $\Gamma$-degree $\ge n$ and every
   pair of distinct neighbours has $\ge n$ common $\Gamma$-neighbours, completing $G \sqsubseteq \Gamma$.

---

## 4. Formal Specification & Zero-Vacuity Audit (`Challenge.lean` / `Solution.lean`)

| Exported Theorem (`Erdos800Challenge`) | Statement Summary | Status |
| :--- | :--- | :---: |
| `erdos_800` | $\exists C > 0,\ \forall n\ V\ G,\ |V| = n \to (\text{no adj deg} \ge 3) \to R(G) \le C n$ | Proved |
| `alon_1994_explicit` | $\forall n\ V\ G,\ |V| = n \to (\text{no adj deg} \ge 3) \to R(G) \le 524288\,n$ | Proved |
| `diagonalGraphRamsey_eq_multicolourRamsey_two` | $\forall V\ G,\ \mathrm{diagonalGraphRamsey}\ G = \mathrm{multicolourRamsey}\ G\ 2$ | Proved |
| `erdos_800_multicolour_two` | $\exists C > 0,\ \forall n\ V\ G,\ |V| = n \to (\text{no adj deg} \ge 3) \to R_2(G) \le C n$ | Proved |

1. **Exact `FormalConjectures` Fidelity:** `IsEdgeColouring`, `graphRamsey`, `diagonalGraphRamsey`,
   and `multicolourRamsey` match `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey`
   verbatim (`rfl` definitional equality verified in `Solution.lean`), and `erdos_800` matches
   `FormalConjectures/ErdosProblems/800.lean` token-for-token over universe-polymorphic `V : Type`.
2. **Zero `Nat.sInf` Empty-Set Junk-Value Collapse (`n = 0` & `n ≥ 1`):** Although
   `sInf (∅ : Set ℕ) = 0` in Mathlib, every upper bound in `Erdos800` invokes `Nat.sInf_le` on an
   explicitly constructed witness $N = 524288 n$ in the Ramsey set (`N = 0` when `n = 0` via
   `SimpleGraph.IsContained.of_isEmpty`), so the Ramsey set is demonstrably nonempty for all $G$.
3. **Non-Induced Subgraph Containment (`SimpleGraph.IsContained`, `G ⊑ H`):** Stock Mathlib's
   `Copy G H` (injective `SimpleGraph.Hom`) faithfully models standard graph-Ramsey containment
   without erroneously requiring induced subgraphs.
4. **Axiom & Six-Kernel Purity:** All four exported theorems use `[propext, Classical.choice,
   Quot.sound]` exclusively (`0` `sorryAx`, `0` `Lean.ofReduceBool` / `Lean.trustCompiler`) and pass
   all 6 independent proof kernels (`Lean v4.36.0`, `leanchecker`, `leanchecker-paranoid`,
   `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`).

---

## Acknowledgements

This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).
