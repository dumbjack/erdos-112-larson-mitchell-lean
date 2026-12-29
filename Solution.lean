/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 112: Larson–Mitchell (1997) Quadratic Upper Bound $k(n, 3) \le n^2$

This file proves `Erdos112.erdos_112.variants.larson_mitchell`:
for every natural number $n$, $k(n, 3) \le n^2$, where $k(n, m)$ is the directed Ramsey number
(`dirRamsey n m`), the least $N$ such that every digraph on $N$ vertices contains either an
independent set of size $n$ (in the underlying undirected graph) or a transitive tournament
of size $m$.

The proof follows Larson & Mitchell (1997, Ann. Comb. 1, 245–252) and the clean neighborhood
partition exposition of Ihringer–Rajendraprasad–Weinert (2021, Discrete Math. 344, 112268,
Lemma 2.1 and Corollary 2.2):
1. In any digraph without a transitive 3-tournament ($TT_3$), both the out-neighborhood
   $N^+(v) = \{u \neq v \mid v \to u\}$ and the in-neighborhood $N^-(v) = \{u \neq v \mid u \to v\}$
   of any vertex $v$ are independent sets in the underlying undirected graph.
2. If $G$ on $(n + 1)^2$ vertices has neither an independent set of size $n + 1$ nor a $TT_3$,
   then $|N^+(v)| \le n$ and $|N^-(v)| \le n$, leaving at least $(n + 1)^2 - 1 - 2n = n^2$
   non-neighbors in $I(v)$.
3. By induction on $n$, the induced subdigraph on $I(v)$ contains either a $TT_3$ (lifting to $G$)
   or an independent set $S \subseteq I(v)$ of size $n$, in which case $S \cup \{v\}$ is an
   independent set of size $n + 1$ in $G$.
-/

namespace Erdos112

@[expose] public section

variable {V : Type*}

/-- `s` is independent in the underlying simple graph that records an edge whenever
either orientation is present in `G`. -/
def IsIndep (G : Digraph V) (s : Finset V) : Prop :=
  G.toSimpleGraphInclusive.IsIndepSet (s : Set V)

/-- The list `l` spans a transitive tournament in `G`: its vertices are distinct and every
earlier vertex has an arc to every later vertex. The tournament need not be induced. -/
def IsTransTournament (G : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.Pairwise G.Adj

/-- Every directed graph on `N` vertices contains an independent set of size `n` or a
transitive tournament of size `m`. -/
def ErdosRadoProperty (n m N : ℕ) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧ IsIndep G s) ∨
    (∃ l : List (Fin N), l.length = m ∧ IsTransTournament G l)

/-- $k(n,m)$: the least $N$ such that every directed graph on $N$ vertices contains an
independent set of size $n$ or a transitive tournament of size $m$. -/
noncomputable def dirRamsey (n m : ℕ) : ℕ := sInf {N | ErdosRadoProperty n m N}

end

section Helpers

/-- Any subset of an independent set is independent. -/
private lemma isIndep_subset {V : Type*} {G : Digraph V} {s t : Finset V}
    (hst : s ⊆ t) (ht : IsIndep G t) : IsIndep G s := by
  intro x hx y hy hxy
  exact ht (hst hx) (hst hy) hxy

/-- If a digraph has no independent set of size `k`, then every independent set has
cardinality strictly less than `k`. -/
private lemma card_lt_of_no_indep {V : Type*} {G : Digraph V} {k : ℕ}
    (hno : ¬ ∃ s : Finset V, s.card = k ∧ IsIndep G s)
    {t : Finset V} (ht : IsIndep G t) : t.card < k := by
  by_contra hge
  push Not at hge
  obtain ⟨s, hst, hscard⟩ := Finset.exists_subset_card_eq hge
  exact hno ⟨s, hscard, isIndep_subset hst ht⟩

/-- Three distinct vertices `a, b, c` with arcs `a → b`, `a → c`, `b → c` form a transitive
tournament of size 3. -/
private lemma isTransTournament_triple {V : Type*} {G : Digraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : G.Adj a b) (e2 : G.Adj a c) (e3 : G.Adj b c) :
    IsTransTournament G [a, b, c] := by
  refine ⟨?_, ?_⟩
  · simp [hab, hac, hbc]
  · simp [e1, e2, e3]

/-- In a digraph with no transitive 3-tournament, the strict out-neighborhood of any vertex `v`
is an independent set. -/
private lemma outNeighborhood_isIndep {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hnoT : ¬ ∃ l : List V, l.length = 3 ∧ IsTransTournament G l) (v : V) :
    IsIndep G (Finset.univ.filter fun u => u ≠ v ∧ G.Adj v u) := by
  intro x hx y hy hxy hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hxy_adj : G.Adj x y ∨ G.Adj y x := by
    simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hadj.2
  rcases hxy_adj with h1 | h2
  · exact hnoT ⟨[v, x, y], rfl, isTransTournament_triple hx.1.symm hy.1.symm hxy hx.2 hy.2 h1⟩
  · exact hnoT ⟨[v, y, x], rfl, isTransTournament_triple hy.1.symm hx.1.symm hxy.symm hy.2 hx.2 h2⟩

/-- In a digraph with no transitive 3-tournament, the strict in-neighborhood of any vertex `v`
is an independent set. -/
private lemma inNeighborhood_isIndep {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hnoT : ¬ ∃ l : List V, l.length = 3 ∧ IsTransTournament G l) (v : V) :
    IsIndep G (Finset.univ.filter fun u => u ≠ v ∧ G.Adj u v) := by
  intro x hx y hy hxy hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hxy_adj : G.Adj x y ∨ G.Adj y x := by
    simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hadj.2
  rcases hxy_adj with h1 | h2
  · exact hnoT ⟨[x, y, v], rfl, isTransTournament_triple hxy hx.1 hy.1 h1 hx.2 hy.2⟩
  · exact hnoT ⟨[y, x, v], rfl, isTransTournament_triple hxy.symm hy.1 hx.1 h2 hy.2 hx.2⟩

/-- Core induction (Larson–Mitchell 1997): for every `n : ℕ`, every digraph on `n ^ 2` vertices
contains an independent set of size `n` or a transitive tournament of size `3`. -/
private lemma erdosRadoProperty_sq (n : ℕ) : ErdosRadoProperty n 3 (n ^ 2) := by
  induction n with
  | zero =>
    intro G
    left
    refine ⟨∅, by simp, ?_⟩
    intro x hx
    simp at hx
  | succ n ih =>
    intro G
    classical
    by_contra hcontra
    push Not at hcontra
    obtain ⟨hnoI, hnoT⟩ := hcontra
    have hnoI' : ¬ ∃ s : Finset (Fin ((n + 1) ^ 2)), s.card = n + 1 ∧ IsIndep G s := by
      rintro ⟨s, hsc, hsi⟩
      exact hnoI s hsc hsi
    have hnoT' : ¬ ∃ l : List (Fin ((n + 1) ^ 2)), l.length = 3 ∧ IsTransTournament G l := by
      rintro ⟨l, hll, hlt⟩
      exact hnoT l hll hlt
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    let v : Fin ((n + 1) ^ 2) := ⟨0, hpos⟩
    let outN : Finset (Fin ((n + 1) ^ 2)) := Finset.univ.filter fun u => u ≠ v ∧ G.Adj v u
    let inN : Finset (Fin ((n + 1) ^ 2)) := Finset.univ.filter fun u => u ≠ v ∧ G.Adj u v
    let nonN : Finset (Fin ((n + 1) ^ 2)) :=
      Finset.univ.filter fun u => u ≠ v ∧ ¬ G.Adj v u ∧ ¬ G.Adj u v
    have hout_le : outN.card ≤ n :=
      Nat.lt_succ_iff.mp (card_lt_of_no_indep hnoI' (outNeighborhood_isIndep G hnoT' v))
    have hin_le : inN.card ≤ n :=
      Nat.lt_succ_iff.mp (card_lt_of_no_indep hnoI' (inNeighborhood_isIndep G hnoT' v))
    have hcover : (Finset.univ : Finset (Fin ((n + 1) ^ 2))) ⊆ ({v} ∪ outN) ∪ (inN ∪ nonN) := by
      intro u _
      by_cases huv : u = v
      · simp [huv]
      · by_cases h1 : G.Adj v u
        · simp [outN, huv, h1]
        · by_cases h2 : G.Adj u v
          · simp [inN, huv, h2]
          · simp [nonN, huv, h1, h2]
    have hcard_le : (n + 1) ^ 2 ≤ 1 + outN.card + inN.card + nonN.card := by
      have h1 : (Finset.univ : Finset (Fin ((n + 1) ^ 2))).card ≤
          (({v} ∪ outN) ∪ (inN ∪ nonN)).card := Finset.card_le_card hcover
      have h2 : (({v} ∪ outN) ∪ (inN ∪ nonN)).card ≤ ({v} ∪ outN).card + (inN ∪ nonN).card :=
        Finset.card_union_le _ _
      have h3 : ({v} ∪ outN).card ≤ ({v} : Finset _).card + outN.card := Finset.card_union_le _ _
      have h4 : (inN ∪ nonN).card ≤ inN.card + nonN.card := Finset.card_union_le _ _
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1 h3
      omega
    have hnonN_ge : n ^ 2 ≤ nonN.card := by
      have hexp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hnonN_ge
    let e : Fin (n ^ 2) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
    let ι : Fin (n ^ 2) → Fin ((n + 1) ^ 2) := fun i => (e i).1
    have hι_inj : Function.Injective ι := by
      intro i j hij
      exact e.injective (Subtype.ext hij)
    have hι_mem : ∀ i, ι i ∈ nonN := fun i => hS_sub (e i).2
    let G' : Digraph (Fin (n ^ 2)) := { Adj := fun i j => G.Adj (ι i) (ι j) }
    rcases ih G' with ⟨s, hscard, hsindep⟩ | ⟨l, hllen, hltrans⟩
    · let s' : Finset (Fin ((n + 1) ^ 2)) := insert v (s.image ι)
      have hv_notMem : v ∉ s.image ι := by
        intro hv
        rw [Finset.mem_image] at hv
        obtain ⟨i, _, hi⟩ := hv
        have hmem := hι_mem i
        simp only [nonN, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.1 hi
      have hs'_card : s'.card = n + 1 := by
        simp only [s', Finset.card_insert_of_notMem hv_notMem,
          Finset.card_image_of_injective _ hι_inj, hscard]
      have hs'_indep : IsIndep G s' := by
        intro x hx y hy hxy hadj
        simp only [s', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_image] at hx hy
        have hxy_adj : G.Adj x y ∨ G.Adj y x := by
          simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hadj.2
        rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
        · exact hxy rfl
        · have hmem := hι_mem j
          simp only [nonN, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hxy_adj with h1 | h2
          · exact hmem.2.1 h1
          · exact hmem.2.2 h2
        · have hmem := hι_mem i
          simp only [nonN, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hxy_adj with h1 | h2
          · exact hmem.2.2 h1
          · exact hmem.2.1 h2
        · have hij : i ≠ j := fun h => hxy (congrArg ι h)
          have hadj' : G'.toSimpleGraphInclusive.Adj i j := by
            simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨hij, hxy_adj⟩
          exact hsindep hi hj hij hadj'
      exact hnoI' ⟨s', hs'_card, hs'_indep⟩
    · refine hnoT' ⟨l.map ι, by simp [hllen], ?_, ?_⟩
      · exact hltrans.1.map hι_inj
      · exact hltrans.2.map ι (fun _ _ h => h)

end Helpers

/-- Larson and Mitchell [LaMi97] proved $k(n,3) \leq n^2$; see also [IRW21]. -/
public theorem erdos_112.variants.larson_mitchell (n : ℕ) : dirRamsey n 3 ≤ n ^ 2 :=
  Nat.sInf_le (erdosRadoProperty_sq n)

end Erdos112
