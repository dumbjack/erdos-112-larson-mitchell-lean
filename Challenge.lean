/-
Copyright 2026 The Formal Conjectures Authors.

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

@[expose] public section

namespace Erdos112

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

/-- Larson and Mitchell [LaMi97] proved $k(n,3) \leq n^2$; see also [IRW21]. -/
theorem erdos_112.variants.larson_mitchell (n : ℕ) : dirRamsey n 3 ≤ n ^ 2 := by
  sorry

end Erdos112
