# Erdos112LarsonMitchell

## Overview & Original Problem
This repository formalizes the **Larson–Mitchell (1997) quadratic upper bound** $k(n, 3) \le n^2$ for the directed Ramsey number $k(n, m)$ in [Erdős Problem #112](https://www.erdosproblems.com/112):

> For every $n \in \mathbb{N}$, every directed graph $G$ on $n^2$ vertices contains either an independent set of size $n$ (in the underlying undirected graph) or a transitive tournament of size $3$.

## Formalized Statement(s)
Target declaration and supporting definitions (`IsIndep`, `IsTransTournament`, `ErdosRadoProperty`, `dirRamsey`) adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/6c1210edb49f999eba27cd87f682a1dd5b5efe83/FormalConjectures/ErdosProblems/112.lean) (commit `6c1210edb49f999eba27cd87f682a1dd5b5efe83`):
- `Erdos112.erdos_112.variants.larson_mitchell`

- **Scope**: Complete proof of `Erdos112.erdos_112.variants.larson_mitchell` for all $n \in \mathbb{N}$ (`0` `sorry` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification). This repository does **not** determine the exact value `Erdos112.erdos_112` or prove Hunter's bounds (`ramsey_le`, `le_ramsey3`, `le_three_pow`).
- **Conditionality**: Unconditional (depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`).

## Mathematical Sources & Existing Formalizations
- **Original Proof**: Jean A. Larson and William J. Mitchell, *On a problem of Erdős and Rado*, Annals of Combinatorics **1** (1997), 245–252 ([DOI: 10.1007/BF02558478](https://doi.org/10.1007/BF02558478)).
- **Related Literature**: Ferdinand Ihringer, Deepak Rajendraprasad, and Tim Weinert, *New bounds on the Ramsey number $r(I_m, L_n)$*, Discrete Mathematics **344** (2021), 112268 ([arXiv:1707.09556](https://arxiv.org/abs/1707.09556), Lemma 2.1 and Corollary 2.2); Paul Erdős and Richard Rado, *Partition relations and transitivity domains of binary relations*, J. London Math. Soc. **42** (1967), 624–633; [Erdős Problem #112](https://www.erdosproblems.com/112).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/112.lean` (commit `6c1210edb49f999eba27cd87f682a1dd5b5efe83`).
- **Existing Lean Formalizations**: No prior public Lean 4 formalization of `Erdos112.erdos_112.variants.larson_mitchell` was found at the time of publication. Related work in the same file covers distinct declarations: Palomar entry [`PALOMAR-2026-12-19-000257`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000257) formalizes `erdos_112.variants.erdos_rado`, and upstream PR `#10677` targets Hunter's bounds (`ramsey_le`, `le_ramsey3`, `le_three_pow`).

## Proof Strategy
`Solution.lean` proves `ErdosRadoProperty n 3 (n ^ 2)` by induction on $n$ (`erdosRadoProperty_sq`) and concludes `dirRamsey n 3 ≤ n ^ 2` via `Nat.sInf_le`:
1. **Out- and In-Neighborhood Independence (`outNeighborhood_isIndep`, `inNeighborhood_isIndep`)**: In any digraph $G$ with no transitive 3-tournament ($TT_3$), any two distinct vertices $x, y$ in the strict out-neighborhood $N^+(v) = \{u \neq v \mid v \to u\}$ cannot be joined by an arc in either direction (else $[v, x, y]$ or $[v, y, x]$ is a $TT_3$), so $N^+(v)$ is an independent set in `G.toSimpleGraphInclusive`. Symmetrically, $N^-(v) = \{u \neq v \mid u \to v\}$ is also an independent set.
2. **Vertex Partition & Counting**: For $n + 1$, pick any vertex $v \in \mathrm{Fin}((n + 1)^2)$ and cover all vertices by $\{v\} \cup N^+(v) \cup N^-(v) \cup I(v)$, where $I(v)$ is the set of non-neighbors of $v$. If $G$ has neither an independent set of size $n + 1$ nor a $TT_3$, then $|N^+(v)| \le n$ and $|N^-(v)| \le n$ (`card_lt_of_no_indep`), forcing $|I(v)| \ge (n + 1)^2 - 1 - 2n = n^2$.
3. **Inductive Lifting**: Pulling $G$ back along an injection $\iota : \mathrm{Fin}(n^2) \hookrightarrow I(v)$ and applying the induction hypothesis yields either a $TT_3$ in $I(v)$ (which maps directly to a $TT_3$ in $G$) or an independent set $S \subseteq I(v)$ of size $n$, in which case `insert v (S.image ι)` is an independent set of size $n + 1$ in $G$.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## License
Apache-2.0 (see `LICENSE`).
