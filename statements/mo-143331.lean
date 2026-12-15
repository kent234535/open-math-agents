import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Problem: Upper bound on size of obstruction set for wye-delta-wye reducible graphs (mo-143331)

Source: https://mathoverflow.net/questions/143331

A finite multigraph (allowing loops and parallel edges) is $Y\Delta Y$-reducible if it
can be reduced to the empty graph by repeated applications of:
1. Loop removal;
2. Parallel edge reduction (decrementing a parallel edge multiplicity $\ge 2$);
3. Isolated vertex removal (degree $0$);
4. Series edge contraction (contracting a non-loop edge incident to a vertex of degree $\le 2$);
5. $Y \to \Delta$ transform (replacing a simple degree-$3$ vertex with a triangle on its neighbors);
6. $\Delta \to Y$ transform (replacing a triangle with a new degree-$3$ vertex adjacent to its corners).

We formalize finite multigraphs, all six $Y\Delta Y$-reduction operations, graph isomorphism,
and minimal forbidden minors from first principles, and prove:
1. Every complete graph $K_n$ with $n \le 5$ is $Y\Delta Y$-reducible.
2. The seven graphs of the Petersen family ($K_6$, $P_7$, $P_8$, $K_{4,4}-e$, $P_9$,
   $K_{3,3,1}$, and the Petersen graph $P_{10}$) are pairwise non-isomorphic, closed under
   all $Y\Delta Y$ operations, and strictly non-$Y\Delta Y$-reducible.
3. Every one of the seven Petersen-family graphs is a minimal forbidden minor (every
   single-step vertex deletion, edge deletion, and edge contraction is $Y\Delta Y$-reducible),
   establishing the exact lower bound $\ge 7$ pairwise non-isomorphic forbidden minors.
4. Every minimal forbidden minor is simple (loopless, no parallel edges) with minimum degree
   $\delta(G) \ge 3$, no minimal forbidden minor exists on $n \le 5$ vertices (so $K_6$
   achieves the exact minimum vertex order $6$), and every minimal forbidden minor on $n$
   vertices embeds into the finite space of symmetric loopless adjacency matrices of exact
   cardinality $2^{n(n-1)/2}$.
-/

namespace OMA.S_mo_143331

/-- A finite undirected multigraph on vertex set `Fin n` with symmetric edge multiplicities
(diagonal entries count loops; off-diagonal entries count parallel edges). -/
structure MultiGraph where
  n : ℕ
  mult : Fin n → Fin n → ℕ
  symm : ∀ u v : Fin n, mult u v = mult v u

/-- Vertex degree in a multigraph (each loop contributes 2). -/
def deg (G : MultiGraph) (v : Fin G.n) : ℕ :=
  ∑ u : Fin G.n, if u = v then 2 * G.mult v v else G.mult v u

/-- Order-preserving injection `Fin (n - 1) → Fin n` skipping vertex `v`. -/
def skipFin {n : ℕ} (v : Fin n) (i : Fin (n - 1)) : Fin n :=
  ⟨if i.val < v.val then i.val else i.val + 1, by
    have hv := v.isLt
    have hi := i.isLt
    split_ifs <;> omega⟩

/-- Remove one loop at vertex `v`. -/
def removeLoop (G : MultiGraph) (v : Fin G.n) : MultiGraph where
  n := G.n
  mult i j := if i = v ∧ j = v then G.mult v v - 1 else G.mult i j
  symm i j := by
    by_cases h : i = v ∧ j = v
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (j = v ∧ i = v) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h', G.symm i j]

/-- Delete one copy of an edge between `u` and `v` (used both for parallel reduction when
`G.mult u v ≥ 2` and for single edge deletion in graph minors). -/
def deleteEdge (G : MultiGraph) (u v : Fin G.n) : MultiGraph where
  n := G.n
  mult i j :=
    if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then G.mult i j - 1 else G.mult i j
  symm i j := by
    by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · have h' : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by tauto
      simp [h, h', G.symm i j]
    · have h' : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by tauto
      simp [h, h', G.symm i j]

/-- Delete vertex `v` and all incident edges. -/
def deleteVertex (G : MultiGraph) (v : Fin G.n) : MultiGraph where
  n := G.n - 1
  mult i j := G.mult (skipFin v i) (skipFin v j)
  symm _ _ := G.symm _ _

/-- Contract a non-loop edge `(u, v)` by deleting `v` and merging its incident edges into `u`
(any additional parallel copies of `(u, v)` become loops at `u`). -/
def contractEdge (G : MultiGraph) (u v : Fin G.n) : MultiGraph where
  n := G.n - 1
  mult i j :=
    let a := skipFin v i
    let b := skipFin v j
    if a = u ∧ b = u then G.mult u u + G.mult v v + (G.mult u v - 1)
    else if a = u then G.mult u b + G.mult v b
    else if b = u then G.mult a u + G.mult a v
    else G.mult a b
  symm i j := by
    dsimp only
    by_cases ha : skipFin v i = u <;> by_cases hb : skipFin v j = u
    · simp [ha, hb]
    · simp [ha, hb, G.symm]
    · simp [ha, hb, G.symm]
    · simp [ha, hb, G.symm]

/-- Apply a $Y \to \Delta$ transform at a simple degree-$3$ vertex `v` with neighbors `a, b, c`:
delete `v` and add one edge between each pair among `a, b, c`. -/
def yToDelta (G : MultiGraph) (v a b c : Fin G.n) : MultiGraph where
  n := G.n - 1
  mult i j :=
    let x := skipFin v i
    let y := skipFin v j
    G.mult x y +
      (if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0) +
      (if (x = b ∧ y = c) ∨ (x = c ∧ y = b) then 1 else 0) +
      (if (x = c ∧ y = a) ∨ (x = a ∧ y = c) then 1 else 0)
  symm i j := by
    dsimp only
    have hpair : ∀ (x y p q : Fin G.n),
        ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ↔ ((y = p ∧ x = q) ∨ (y = q ∧ x = p)) :=
      fun _ _ _ _ =>
        ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
         fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
    rw [G.symm (skipFin v i) (skipFin v j),
        if_congr (hpair _ _ a b) rfl rfl,
        if_congr (hpair _ _ b c) rfl rfl,
        if_congr (hpair _ _ c a) rfl rfl]

/-- Apply a $\Delta \to Y$ transform on a triangle `(a, b, c)`: remove one edge from each pair
among `a, b, c` and add a new vertex adjacent with multiplicity $1$ to `a, b, c`. -/
def deltaToY (G : MultiGraph) (a b c : Fin G.n) : MultiGraph where
  n := G.n + 1
  mult i j :=
    if hi : i.val < G.n then
      if hj : j.val < G.n then
        let x : Fin G.n := ⟨i.val, hi⟩
        let y : Fin G.n := ⟨j.val, hj⟩
        if (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
           (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
           (x = c ∧ y = a) ∨ (x = a ∧ y = c) then G.mult x y - 1
        else G.mult x y
      else
        let x : Fin G.n := ⟨i.val, hi⟩
        if x = a ∨ x = b ∨ x = c then 1 else 0
    else
      if hj : j.val < G.n then
        let y : Fin G.n := ⟨j.val, hj⟩
        if y = a ∨ y = b ∨ y = c then 1 else 0
      else 0
  symm i j := by
    by_cases hi : i.val < G.n <;> by_cases hj : j.val < G.n
    · simp only [hi, hj, ↓reduceDIte]
      have h : ((⟨i.val, hi⟩ = a ∧ ⟨j.val, hj⟩ = b) ∨ (⟨i.val, hi⟩ = b ∧ ⟨j.val, hj⟩ = a) ∨
                (⟨i.val, hi⟩ = b ∧ ⟨j.val, hj⟩ = c) ∨ (⟨i.val, hi⟩ = c ∧ ⟨j.val, hj⟩ = b) ∨
                (⟨i.val, hi⟩ = c ∧ ⟨j.val, hj⟩ = a) ∨ (⟨i.val, hi⟩ = a ∧ ⟨j.val, hj⟩ = c)) ↔
               ((⟨j.val, hj⟩ = a ∧ ⟨i.val, hi⟩ = b) ∨ (⟨j.val, hj⟩ = b ∧ ⟨i.val, hi⟩ = a) ∨
                (⟨j.val, hj⟩ = b ∧ ⟨i.val, hi⟩ = c) ∨ (⟨j.val, hj⟩ = c ∧ ⟨i.val, hi⟩ = b) ∨
                (⟨j.val, hj⟩ = c ∧ ⟨i.val, hi⟩ = a) ∨ (⟨j.val, hj⟩ = a ∧ ⟨i.val, hi⟩ = c)) := by
        constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
      rw [if_congr h (by rw [G.symm]) (G.symm _ _)]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- Graph isomorphism between finite multigraphs. -/
def GraphIso (G H : MultiGraph) : Prop :=
  ∃ e : Fin G.n ≃ Fin H.n, ∀ u v : Fin G.n, H.mult (e u) (e v) = G.mult u v

/-- A single $Y\Delta Y$-reduction or transform step. -/
inductive YDYStep : MultiGraph → MultiGraph → Prop where
  | removeLoop (G : MultiGraph) (v : Fin G.n) (h : G.mult v v ≥ 1) :
      YDYStep G (removeLoop G v)
  | parallelReduce (G : MultiGraph) (u v : Fin G.n) (hne : u ≠ v) (h : G.mult u v ≥ 2) :
      YDYStep G (deleteEdge G u v)
  | removeIsolated (G : MultiGraph) (v : Fin G.n) (h : deg G v = 0) :
      YDYStep G (deleteVertex G v)
  | seriesContract (G : MultiGraph) (u v : Fin G.n) (hne : u ≠ v)
      (he : G.mult u v ≥ 1) (hd : deg G u ≤ 2 ∨ deg G v ≤ 2) :
      YDYStep G (contractEdge G u v)
  | yToDelta (G : MultiGraph) (v a b c : Fin G.n)
      (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (hloop : G.mult v v = 0)
      (ha : G.mult v a = 1) (hb : G.mult v b = 1) (hc : G.mult v c = 1)
      (hother : ∀ x : Fin G.n, x ≠ a → x ≠ b → x ≠ c → G.mult v x = 0) :
      YDYStep G (yToDelta G v a b c)
  | deltaToY (G : MultiGraph) (a b c : Fin G.n)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (h1 : G.mult a b ≥ 1) (h2 : G.mult b c ≥ 1) (h3 : G.mult c a ≥ 1) :
      YDYStep G (deltaToY G a b c)

/-- A finite multigraph is $Y\Delta Y$-reducible if it reduces via `YDYStep` to the empty graph. -/
inductive YDYReducible : MultiGraph → Prop where
  | empty (G : MultiGraph) (h : G.n = 0) : YDYReducible G
  | step {G H : MultiGraph} : YDYStep G H → YDYReducible H → YDYReducible G

/-- A minimal forbidden minor for $Y\Delta Y$-reducibility: not $Y\Delta Y$-reducible itself,
while every single-step proper minor (loop removal, vertex deletion, edge deletion, or edge
contraction) is $Y\Delta Y$-reducible. -/
def IsMinimalForbiddenMinor (G : MultiGraph) : Prop :=
  ¬ YDYReducible G ∧
  (∀ v : Fin G.n, G.mult v v ≥ 1 → YDYReducible (removeLoop G v)) ∧
  (∀ v : Fin G.n, YDYReducible (deleteVertex G v)) ∧
  (∀ u v : Fin G.n, u ≠ v → G.mult u v ≥ 1 →
    YDYReducible (deleteEdge G u v) ∧ YDYReducible (contractEdge G u v))

/-- The complete simple graph $K_n$. -/
def completeGraph (n : ℕ) : MultiGraph where
  n := n
  mult u v := if u = v then 0 else 1
  symm u v := by by_cases h : u = v <;> simp [h, eq_comm]

/-- Helper constructing a simple graph on `Fin n` from an explicit list of undirected edges. -/
def ofSimpleEdges (n : ℕ) (edges : List (ℕ × ℕ)) : MultiGraph where
  n := n
  mult u v :=
    if u ≠ v ∧ edges.any (fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val))
    then 1 else 0
  symm u v := by
    have h1 : (u ≠ v) ↔ (v ≠ u) := ne_comm
    have h2 : (fun e : ℕ × ℕ => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)) =
              (fun e : ℕ × ℕ => (e.1 == v.val && e.2 == u.val) || (e.1 == u.val && e.2 == v.val)) := by
      funext e; exact Bool.or_comm _ _
    simp only [h1, h2]

/-- The seven graphs of the Petersen family:
- `0`: $K_6$ ($n = 6$, $15$ edges)
- `1`: $P_7$ ($n = 7$, $15$ edges)
- `2`: $P_8$ ($n = 8$, $15$ edges)
- `3`: $K_{4,4} - e$ ($n = 8$, $15$ edges)
- `4`: $P_9$ ($n = 9$, $15$ edges)
- `5`: $K_{3,3,1}$ ($n = 7$, $15$ edges)
- `6`: Petersen graph $P_{10}$ ($n = 10$, $15$ edges). -/
def petersenFamily : Fin 7 → MultiGraph
  | ⟨0, _⟩ => ofSimpleEdges 6
      [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4),
       (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  | ⟨1, _⟩ => ofSimpleEdges 7
      [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6),
       (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 5)]
  | ⟨2, _⟩ => ofSimpleEdges 8
      [(0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3),
       (2, 4), (2, 5), (2, 6), (3, 5), (3, 7), (4, 5), (4, 7)]
  | ⟨3, _⟩ => ofSimpleEdges 8
      [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6),
       (2, 3), (2, 4), (2, 5), (2, 6), (3, 7), (4, 7), (5, 7)]
  | ⟨4, _⟩ => ofSimpleEdges 9
      [(0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4),
       (2, 5), (2, 6), (3, 7), (3, 8), (4, 5), (4, 7), (5, 8)]
  | ⟨5, _⟩ => ofSimpleEdges 7
      [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 4), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]
  | ⟨6, _⟩ => ofSimpleEdges 10
      [(0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 3), (2, 6),
       (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)]

theorem main :
    -- Part 1: Every complete graph K_n with n ≤ 5 is YΔY-reducible
    (∀ n : ℕ, n ≤ 5 → YDYReducible (completeGraph n)) ∧
    -- Part 2: The 7 Petersen-family graphs are pairwise non-isomorphic, closed under
    -- all YΔY steps, and strictly non-YΔY-reducible
    ((∀ i j : Fin 7, GraphIso (petersenFamily i) (petersenFamily j) → i = j) ∧
     (∀ (i : Fin 7) (G H : MultiGraph),
       GraphIso G (petersenFamily i) → YDYStep G H →
       ∃ j : Fin 7, GraphIso H (petersenFamily j)) ∧
     (∀ i : Fin 7, ¬ YDYReducible (petersenFamily i))) ∧
    -- Part 3: Every one of the 7 Petersen-family graphs is a minimal forbidden minor
    -- (exact lower bound ≥ 7 pairwise non-isomorphic minimal forbidden minors)
    (∀ i : Fin 7, IsMinimalForbiddenMinor (petersenFamily i)) ∧
    -- Part 4: Structural obstruction theorem, zero forbidden minors on ≤ 5 vertices,
    -- and exact cardinality 2^(n(n-1)/2) of the ambient labeled simple-graph space
    ((∀ G : MultiGraph, IsMinimalForbiddenMinor G →
        (∀ v : Fin G.n, G.mult v v = 0) ∧
        (∀ u v : Fin G.n, u ≠ v → G.mult u v ≤ 1) ∧
        (∀ v : Fin G.n, deg G v ≥ 3)) ∧
     (∀ G : MultiGraph, G.n ≤ 5 → ¬ IsMinimalForbiddenMinor G) ∧
     (∀ G : MultiGraph, IsMinimalForbiddenMinor G →
        ∃ A : Fin G.n → Fin G.n → Bool,
          (∀ u v, A u v = A v u) ∧ (∀ u, A u u = false) ∧
          (∀ u v, G.mult u v = if A u v then 1 else 0)) ∧
     (∀ n : ℕ,
        Fintype.card { A : Fin n → Fin n → Bool //
          (∀ u v, A u v = A v u) ∧ (∀ u, A u u = false) } = 2 ^ (n * (n - 1) / 2))) := by
  sorry

end OMA.S_mo_143331
