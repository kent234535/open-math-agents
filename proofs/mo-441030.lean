import OMAStatements.S_mo_441030

/-!
# Proof of MathOverflow 441030: Disproof of Lurie's Simplicial Pullback Claim & Exact Pushout Criterion

We prove all three parts of `OMA.S_mo_441030.main`:
1. The non-degenerate 2-simplex `tau_1 = ((0, y), (1, y), (1, infty))` of
   `P = Delta^1 x (Delta^0)^triangleright` lies outside both `A = Y * Delta^1` and
   `B = (Delta^1 x Y) cup (dDelta^1 x Y^triangleright)`.
2. For the Eilenberg-MacLane Kan complex `K(Z/2, 2) -> Delta^0` (proved from first principles
   to be an inner fibration) and the constant zero map `h : P -> K(Z/2, 2)`, the map `theta`
   is injective on 0-simplices while every 0-simplex fiber of `theta'` has at least two
   distinct elements (via the 1-cocycle shift on `A` vanishing on `A cap B`). Hence `theta`
   is not a pullback of `theta'` along any horizontal morphisms `u, v` in `SSet`.
3. Whenever `A cup B = P`, the canonical restriction square from `theta` to `theta'` is a
   pullback square in `SSet` for every `q : X -> S` and `h : P -> X`.
-/

namespace OMA.P_mo_441030

open OMA.S_mo_441030

/-! ### 0. Basic Extensionality Helpers -/

private theorem monoMap_ext {m n : Nat} {f g : MonoMap m n}
    (h : ∀ t : Fin (m + 1), (f.toFun t).val = (g.toFun t).val) : f = g := by
  cases f
  cases g
  congr 1
  funext t
  exact Fin.ext (h t)

private theorem ssetHom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ (n : Nat) (x : A.simplex n), f.onSimplex n x = g.onSimplex n x) : f = g := by
  cases f
  cases g
  congr 1
  funext n x
  exact h n x

private def ptSimplex (k : Nat) : ptSSet.simplex k where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  monotone := fun _ => Nat.le_refl 0

private theorem ptSimplex_eq {k : Nat} (x : ptSSet.simplex k) : x = ptSimplex k := by
  apply monoMap_ext
  intro t
  have h : (x.toFun t).val < 1 := (x.toFun t).isLt
  dsimp only [ptSimplex]
  omega

private theorem ptSSet_hom_eq {A : SSet} (f g : SSetHom A ptSSet) : f = g := by
  apply ssetHom_ext
  intro n x
  rw [ptSimplex_eq (f.onSimplex n x), ptSimplex_eq (g.onSimplex n x)]

/-! ### 1. Part 1: Failure of the Pushout Decomposition (`n = 1, Y = Delta^0`) -/

private def tau1Left : MonoMap 2 1 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  monotone := by
    intro i j hij
    split <;> split <;> dsimp only <;> omega

private def tau1Right : (rightCone ptSSet).simplex 2 :=
  JoinSimplex.mid 1 0 rfl (ptSimplex 1) (ptSimplex 0)

private def tau1 : (ssetProd (stdSimplex 1) (rightCone ptSSet)).simplex 2 :=
  (tau1Left, tau1Right)

private theorem tau1_not_mem_A : ¬ (joinInProdSub 1 ptSSet).mem tau1 := by
  intro hA
  have h1 := hA ⟨1, by omega⟩ ⟨ptSimplex 0, by
    change joinMap ({ toFun := fun _ => ⟨1, by omega⟩, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 2)
      tau1Right = JoinSimplex.inl (ptSimplex 0)
    rfl⟩
  change (tau1Left.toFun ⟨1, by decide⟩).val = 0 at h1
  simp [tau1Left] at h1

private theorem tau1_not_mem_B : ¬ (cylBoundarySub 1 ptSSet).mem tau1 := by
  intro hB
  rcases hB with ⟨y, hy⟩ | ⟨j, hj⟩
  · cases hy
  · by_cases hj0 : j.val = 0
    · have h0 := hj ⟨0, by decide⟩
      apply h0
      apply Fin.ext
      change (if (0 : Nat) = 0 then 0 else 1) = j.val
      simp only [↓reduceIte]; omega
    · have h1 := hj ⟨1, by decide⟩
      apply h1
      apply Fin.ext
      have hlt : j.val < 2 := j.isLt
      change (if (1 : Nat) = 0 then 0 else 1) = j.val
      simp only [Nat.one_ne_zero, ↓reduceIte]; omega

/-! ### 2. Part 2: Eilenberg-MacLane Kan Complex `K(Z/2, 2)` and Inner Fibration Proof -/

/-- A `k`-simplex of `K(Z/2, 2)`: a normalized `Z/2`-valued 2-cocycle on `Delta^k`. -/
private structure KZ2Simplex (k : Nat) where
  val : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Bool
  deg : ∀ a b c : Fin (k + 1), ¬ (a.val < b.val ∧ b.val < c.val) → val a b c = false
  cocycle : ∀ a b c d : Fin (k + 1),
    a.val < b.val → b.val < c.val → c.val < d.val →
    xor (xor (val b c d) (val a c d)) (xor (val a b d) (val a b c)) = false

private theorem kz2Simplex_ext {k : Nat} {x y : KZ2Simplex k}
    (h : ∀ a b c : Fin (k + 1), a.val < b.val → b.val < c.val → x.val a b c = y.val a b c) :
    x = y := by
  cases x with
  | mk vx dx cx =>
    cases y with
    | mk vy dy cy =>
      congr 1
      funext a b c
      by_cases hlt : a.val < b.val ∧ b.val < c.val
      · exact h a b c hlt.1 hlt.2
      · rw [dx a b c hlt, dy a b c hlt]

private def kz2Zero (k : Nat) : KZ2Simplex k where
  val := fun _ _ _ => false
  deg := fun _ _ _ _ => rfl
  cocycle := fun _ _ _ _ _ _ _ => rfl

private def kz2Add {k : Nat} (x y : KZ2Simplex k) : KZ2Simplex k where
  val := fun a b c => xor (x.val a b c) (y.val a b c)
  deg := fun a b c h => by rw [x.deg a b c h, y.deg a b c h]; rfl
  cocycle := fun a b c d hab hbc hcd => by
    have hx := x.cocycle a b c d hab hbc hcd
    have hy := y.cocycle a b c d hab hbc hcd
    generalize x.val b c d = x1 at hx ⊢
    generalize x.val a c d = x2 at hx ⊢
    generalize x.val a b d = x3 at hx ⊢
    generalize x.val a b c = x4 at hx ⊢
    generalize y.val b c d = y1 at hy ⊢
    generalize y.val a c d = y2 at hy ⊢
    generalize y.val a b d = y3 at hy ⊢
    generalize y.val a b c = y4 at hy ⊢
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;>
      cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> simp_all

private def kz2Map {m n : Nat} (f : MonoMap m n) (x : KZ2Simplex n) : KZ2Simplex m where
  val := fun a b c => x.val (f.toFun a) (f.toFun b) (f.toFun c)
  deg := fun a b c h => by
    apply x.deg
    intro ⟨h1, h2⟩
    apply h
    constructor
    · exact Decidable.byContradiction fun hna => by
        have hba : b.val ≤ a.val := Nat.le_of_not_lt hna
        have hfb := f.monotone hba
        omega
    · exact Decidable.byContradiction fun hnb => by
        have hcb : c.val ≤ b.val := Nat.le_of_not_lt hnb
        have hfc := f.monotone hcb
        omega
  cocycle := fun a b c d hab hbc hcd => by
    have h1 := f.monotone (Nat.le_of_lt hab)
    have h2 := f.monotone (Nat.le_of_lt hbc)
    have h3 := f.monotone (Nat.le_of_lt hcd)
    by_cases heq1 : (f.toFun a).val = (f.toFun b).val
    · have hfab : f.toFun a = f.toFun b := Fin.ext heq1
      rw [hfab]
      have hd1 : x.val (f.toFun b) (f.toFun b) (f.toFun d) = false := x.deg _ _ _ (by omega)
      have hd2 : x.val (f.toFun b) (f.toFun b) (f.toFun c) = false := x.deg _ _ _ (by omega)
      rw [hd1, hd2]
      cases x.val (f.toFun b) (f.toFun c) (f.toFun d) <;> rfl
    · by_cases heq2 : (f.toFun b).val = (f.toFun c).val
      · have hfbc : f.toFun b = f.toFun c := Fin.ext heq2
        rw [hfbc]
        have hd1 : x.val (f.toFun c) (f.toFun c) (f.toFun d) = false := x.deg _ _ _ (by omega)
        have hd2 : x.val (f.toFun a) (f.toFun c) (f.toFun c) = false := x.deg _ _ _ (by omega)
        rw [hd1, hd2]
        cases x.val (f.toFun a) (f.toFun c) (f.toFun d) <;> rfl
      · by_cases heq3 : (f.toFun c).val = (f.toFun d).val
        · have hfcd : f.toFun c = f.toFun d := Fin.ext heq3
          rw [hfcd]
          have hd1 : x.val (f.toFun b) (f.toFun d) (f.toFun d) = false := x.deg _ _ _ (by omega)
          have hd2 : x.val (f.toFun a) (f.toFun d) (f.toFun d) = false := x.deg _ _ _ (by omega)
          rw [hd1, hd2]
          cases x.val (f.toFun a) (f.toFun b) (f.toFun d) <;> rfl
        · exact x.cocycle (f.toFun a) (f.toFun b) (f.toFun c) (f.toFun d)
            (by omega) (by omega) (by omega)

/-- The Eilenberg-MacLane Kan complex `K(Z/2, 2)`. -/
private def kz2SSet : SSet where
  simplex := KZ2Simplex
  map := kz2Map
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

private def kz2ToPt : SSetHom kz2SSet ptSSet where
  onSimplex := fun k _ => ptSimplex k
  natural := fun _ _ => rfl

private def tripleMap {n : Nat} (a b c : Fin (n + 1)) (hab : a.val < b.val) (hbc : b.val < c.val) :
    MonoMap 2 n where
  toFun := fun t =>
    if t.val = 0 then a else if t.val = 1 then b else c
  monotone := by
    intro p q hpq
    rcases p with ⟨pv, hp⟩; rcases q with ⟨qv, hq⟩
    have hpv : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
    have hqv : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
    dsimp only at hpq
    rcases hpv with rfl | rfl | rfl <;> rcases hqv with rfl | rfl | rfl <;>
      simp only [↓reduceIte, Nat.reduceEqDiff, Nat.one_ne_zero] <;> omega

private def quadMap {n : Nat} (a b c d : Fin (n + 1))
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val) :
    MonoMap 3 n where
  toFun := fun t =>
    if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d
  monotone := by
    intro p q hpq
    rcases p with ⟨pv, hp⟩; rcases q with ⟨qv, hq⟩
    have hpv : pv = 0 ∨ pv = 1 ∨ pv = 2 ∨ pv = 3 := by omega
    have hqv : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 := by omega
    dsimp only at hpq
    rcases hpv with rfl | rfl | rfl | rfl <;> rcases hqv with rfl | rfl | rfl | rfl <;>
      simp only [↓reduceIte, Nat.reduceEqDiff, Nat.one_ne_zero] <;> omega

/-- Face inclusions `d_0, d_1, d_2, d_3 : [2] -> [3]`. -/
private def face3 (j : Fin 4) : MonoMap 2 3 where
  toFun := fun t =>
    if t.val < j.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  monotone := by
    intro p q hpq
    split <;> split <;> dsimp only <;> omega

private theorem tripleMap_factors_quad {n : Nat} (a b c d : Fin (n + 1))
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val) :
    monoComp (quadMap a b c d hab hbc hcd) (face3 ⟨0, by omega⟩) = tripleMap b c d hbc hcd ∧
    monoComp (quadMap a b c d hab hbc hcd) (face3 ⟨1, by omega⟩) = tripleMap a c d (Nat.lt_trans hab hbc) hcd ∧
    monoComp (quadMap a b c d hab hbc hcd) (face3 ⟨2, by omega⟩) = tripleMap a b d hab (Nat.lt_trans hbc hcd) ∧
    monoComp (quadMap a b c d hab hbc hcd) (face3 ⟨3, by omega⟩) = tripleMap a b c hab hbc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply monoMap_ext
    intro t
    rcases t with ⟨tv, ht⟩
    have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
    rcases htv with rfl | rfl | rfl <;> rfl

/-- Given a strict triple `a < b < c` in `Fin (n + 1)` with `n >= 4`, there exists `j != i`
outside `{a, b, c}`. -/
private theorem exists_miss_triple_ge4 {n : Nat} (hn : 4 ≤ n) (i a b c : Fin (n + 1)) :
    ∃ j : Fin (n + 1), j ≠ i ∧ ∀ t : Fin 3,
      (if t.val = 0 then a else if t.val = 1 then b else c) ≠ j := by
  have h5 : ∃ x : Fin 5,
      x.val ≠ i.val ∧ x.val ≠ a.val ∧ x.val ≠ b.val ∧ x.val ≠ c.val := by
    by_cases h0 : i.val = 0 ∨ a.val = 0 ∨ b.val = 0 ∨ c.val = 0
    · by_cases h1 : i.val = 1 ∨ a.val = 1 ∨ b.val = 1 ∨ c.val = 1
      · by_cases h2 : i.val = 2 ∨ a.val = 2 ∨ b.val = 2 ∨ c.val = 2
        · by_cases h3 : i.val = 3 ∨ a.val = 3 ∨ b.val = 3 ∨ c.val = 3
          · exact ⟨⟨4, by decide⟩, by dsimp only; omega⟩
          · exact ⟨⟨3, by decide⟩, by dsimp only; omega⟩
        · exact ⟨⟨2, by decide⟩, by dsimp only; omega⟩
      · exact ⟨⟨1, by decide⟩, by dsimp only; omega⟩
    · exact ⟨⟨0, by decide⟩, by dsimp only; omega⟩
  rcases h5 with ⟨x, hxi, hxa, hxb, hxc⟩
  have hxlt : x.val < 5 := x.isLt
  refine ⟨⟨x.val, by omega⟩, fun h => hxi (congrArg Fin.val h), fun t => ?_⟩
  rcases t with ⟨tv, ht⟩
  have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  rcases htv with rfl | rfl | rfl
  · intro h; exact hxa (congrArg Fin.val h).symm
  · intro h; exact hxb (congrArg Fin.val h).symm
  · intro h; exact hxc (congrArg Fin.val h).symm

/-- Given 4 elements in `Fin (n + 1)` with `n >= 5`, there exists `j != i` outside all 4. -/
private theorem exists_miss_quad_ge5 {n : Nat} (hn : 5 ≤ n) (i a b c d : Fin (n + 1)) :
    ∃ j : Fin (n + 1), j ≠ i ∧ ∀ t : Fin 4,
      (if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d) ≠ j := by
  have h6 : ∃ x : Fin 6,
      x.val ≠ i.val ∧ x.val ≠ a.val ∧ x.val ≠ b.val ∧ x.val ≠ c.val ∧ x.val ≠ d.val := by
    by_cases h0 : i.val = 0 ∨ a.val = 0 ∨ b.val = 0 ∨ c.val = 0 ∨ d.val = 0
    · by_cases h1 : i.val = 1 ∨ a.val = 1 ∨ b.val = 1 ∨ c.val = 1 ∨ d.val = 1
      · by_cases h2 : i.val = 2 ∨ a.val = 2 ∨ b.val = 2 ∨ c.val = 2 ∨ d.val = 2
        · by_cases h3 : i.val = 3 ∨ a.val = 3 ∨ b.val = 3 ∨ c.val = 3 ∨ d.val = 3
          · by_cases h4 : i.val = 4 ∨ a.val = 4 ∨ b.val = 4 ∨ c.val = 4 ∨ d.val = 4
            · exact ⟨⟨5, by decide⟩, by dsimp only; omega⟩
            · exact ⟨⟨4, by decide⟩, by dsimp only; omega⟩
          · exact ⟨⟨3, by decide⟩, by dsimp only; omega⟩
        · exact ⟨⟨2, by decide⟩, by dsimp only; omega⟩
      · exact ⟨⟨1, by decide⟩, by dsimp only; omega⟩
    · exact ⟨⟨0, by decide⟩, by dsimp only; omega⟩
  rcases h6 with ⟨x, hxi, hxa, hxb, hxc, hxd⟩
  have hxlt : x.val < 6 := x.isLt
  refine ⟨⟨x.val, by omega⟩, fun h => hxi (congrArg Fin.val h), fun t => ?_⟩
  rcases t with ⟨tv, ht⟩
  have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 ∨ tv = 3 := by omega
  rcases htv with rfl | rfl | rfl | rfl
  · intro h; exact hxa (congrArg Fin.val h).symm
  · intro h; exact hxb (congrArg Fin.val h).symm
  · intro h; exact hxc (congrArg Fin.val h).symm
  · intro h; exact hxd (congrArg Fin.val h).symm

/-- Every `d^2 = 0` identity on the 5 faces of `Delta^4`: if 4 of the 5 2-cocycle sums vanish,
the 5th vanishes as well. -/
private theorem delta4_cocycle_sum (t012 t013 t014 t023 t024 t034 t123 t124 t134 t234 : Bool) :
    let c0 := xor (xor t234 t134) (xor t124 t123)
    let c1 := xor (xor t234 t034) (xor t024 t023)
    let c2 := xor (xor t134 t034) (xor t014 t013)
    let c3 := xor (xor t124 t024) (xor t014 t012)
    let c4 := xor (xor t123 t023) (xor t013 t012)
    xor (xor c0 c1) (xor (xor c2 c3) c4) = false := by
  cases t012 <;> cases t013 <;> cases t014 <;> cases t023 <;> cases t024 <;>
    cases t034 <;> cases t123 <;> cases t124 <;> cases t134 <;> cases t234 <;> rfl

/-- Helper: if `z : KZ2Simplex n` agrees with `u : Lambda^n_i -> K(Z/2, 2)` on all strict
triples `a < b < c` that lie in `Lambda^n_i`, then the Yoneda morphism `Delta^n -> K(Z/2, 2)`
induced by `z` extends `u`. -/
private theorem kz2_yoneda_extends {n : Nat} (i : Fin (n + 1))
    (u : SSetHom (hornSub n i).toSSet kz2SSet) (z : KZ2Simplex n)
    (hagree : ∀ (a b c : Fin (n + 1)) (hab : a.val < b.val) (hbc : b.val < c.val)
      (hmem : (hornSub n i).mem (tripleMap a b c hab hbc)),
      z.val a b c = (u.onSimplex 2 ⟨tripleMap a b c hab hbc, hmem⟩).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) :
    let w : SSetHom (stdSimplex n) kz2SSet :=
      { onSimplex := fun _ σ => kz2Map σ z
        natural := fun _ _ => rfl }
    ssetComp (hornSub n i).incl w = u := by
  intro w
  apply ssetHom_ext
  intro k σ
  apply kz2Simplex_ext
  intro a b c hab hbc
  have hfa : (σ.1.toFun a).val < (σ.1.toFun b).val ∨ (σ.1.toFun a).val = (σ.1.toFun b).val :=
    Nat.lt_or_eq_of_le (σ.1.monotone (Nat.le_of_lt hab))
  have hfb : (σ.1.toFun b).val < (σ.1.toFun c).val ∨ (σ.1.toFun b).val = (σ.1.toFun c).val :=
    Nat.lt_or_eq_of_le (σ.1.monotone (Nat.le_of_lt hbc))
  -- Factor `tripleMap a b c` through `σ` via naturality of `u`
  let τ : MonoMap 2 k := tripleMap a b c hab hbc
  have hnat := u.natural τ σ
  have hval := congrArg (fun (x : KZ2Simplex 2) => x.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hnat
  dsimp only [kz2SSet, kz2Map] at hval
  have h0 : τ.toFun ⟨0, by omega⟩ = a := rfl
  have h1 : τ.toFun ⟨1, by omega⟩ = b := rfl
  have h2 : τ.toFun ⟨2, by omega⟩ = c := rfl
  rw [h0, h1, h2] at hval
  rw [← hval]
  rcases hfa with hfa_lt | hfa_eq
  · rcases hfb with hfb_lt | hfb_eq
    · have hcomp : monoComp σ.1 τ = tripleMap (σ.1.toFun a) (σ.1.toFun b) (σ.1.toFun c) hfa_lt hfb_lt := by
        apply monoMap_ext
        intro t
        rcases t with ⟨tv, ht⟩
        match tv with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      have hmem : (hornSub n i).mem (tripleMap (σ.1.toFun a) (σ.1.toFun b) (σ.1.toFun c) hfa_lt hfb_lt) := by
        rw [← hcomp]
        exact (hornSub n i).mem_map τ σ.2
      have hsub : (hornSub n i).toSSet.map τ σ =
          ⟨tripleMap (σ.1.toFun a) (σ.1.toFun b) (σ.1.toFun c) hfa_lt hfb_lt, hmem⟩ :=
        Subtype.ext hcomp
      rw [hsub]
      exact hagree (σ.1.toFun a) (σ.1.toFun b) (σ.1.toFun c) hfa_lt hfb_lt hmem
    · -- degenerate: σ b = σ c, so both sides are `false`
      have hlhs : (kz2Map σ.1 z).val a b c = false := by
        dsimp only [kz2Map]
        exact z.deg _ _ _ (by omega)
      -- Also `monoComp σ.1 τ` factors through `s₁ : MonoMap 2 1` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 1`)
      let s1 : MonoMap 2 1 :=
        { toFun := fun t => if t.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
          monotone := by intro p q hpq; split <;> split <;> dsimp only <;> omega }
      let e : MonoMap 1 n :=
        { toFun := fun t => if t.val = 0 then σ.1.toFun a else σ.1.toFun b
          monotone := by intro p q hpq; split <;> split <;> omega }
      have he_mem : (hornSub n i).mem e := by
        rcases σ.2 with ⟨j, hji, hj⟩
        refine ⟨j, hji, fun t => ?_⟩
        dsimp only [e]
        split
        · exact hj a
        · exact hj b
      have hfac : monoComp e s1 = monoComp σ.1 τ := by
        apply monoMap_ext
        intro t
        rcases t with ⟨tv, ht⟩
        have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
        rcases htv with rfl | rfl | rfl
        · rfl
        · rfl
        · exact hfb_eq
      have hsub : (hornSub n i).toSSet.map τ σ = (hornSub n i).toSSet.map s1 ⟨e, he_mem⟩ :=
        Subtype.ext hfac.symm
      have hunat := congrArg (fun x : KZ2Simplex 2 => x.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
        (u.natural s1 ⟨e, he_mem⟩)
      have hdeg := (u.onSimplex 1 ⟨e, he_mem⟩).deg (s1.toFun ⟨0, by decide⟩) (s1.toFun ⟨1, by decide⟩)
        (s1.toFun ⟨2, by decide⟩) (by dsimp only [s1]; decide)
      rw [hsub, hunat]
      exact hlhs.trans hdeg.symm
  · -- degenerate: σ a = σ b, so both sides are `false`
    have hlhs : (kz2Map σ.1 z).val a b c = false := by
      dsimp only [kz2Map]
      exact z.deg _ _ _ (by omega)
    let s0 : MonoMap 2 1 :=
      { toFun := fun t => if t.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
        monotone := by intro p q hpq; split <;> split <;> dsimp only <;> omega }
    let e : MonoMap 1 n :=
      { toFun := fun t => if t.val = 0 then σ.1.toFun a else σ.1.toFun c
        monotone := by
          intro p q hpq
          have hac := σ.1.monotone (Nat.le_of_lt (Nat.lt_trans hab hbc))
          split <;> split <;> omega }
    have he_mem : (hornSub n i).mem e := by
      rcases σ.2 with ⟨j, hji, hj⟩
      refine ⟨j, hji, fun t => ?_⟩
      dsimp only [e]
      split
      · exact hj a
      · exact hj c
    have hfac : monoComp e s0 = monoComp σ.1 τ := by
      apply monoMap_ext
      intro t
      rcases t with ⟨tv, ht⟩
      have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
      rcases htv with rfl | rfl | rfl
      · rfl
      · exact hfa_eq
      · rfl
    have hsub : (hornSub n i).toSSet.map τ σ = (hornSub n i).toSSet.map s0 ⟨e, he_mem⟩ :=
      Subtype.ext hfac.symm
    have hunat := congrArg (fun x : KZ2Simplex 2 => x.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
      (u.natural s0 ⟨e, he_mem⟩)
    have hdeg := (u.onSimplex 1 ⟨e, he_mem⟩).deg (s0.toFun ⟨0, by decide⟩) (s0.toFun ⟨1, by decide⟩)
      (s0.toFun ⟨2, by decide⟩) (by dsimp only [s0]; decide)
    rw [hsub, hunat]
    exact hlhs.trans hdeg.symm

/-- Helper: horn filling for `n = 2`. -/
private theorem kz2_lift_2 (i : Fin 3)
    (u : SSetHom (hornSub 2 i).toSSet kz2SSet) :
    ∃ z : KZ2Simplex 2,
      ∀ (a b c : Fin 3) (hab : a.val < b.val) (hbc : b.val < c.val)
        (hmem : (hornSub 2 i).mem (tripleMap a b c hab hbc)),
        z.val a b c = (u.onSimplex 2 ⟨tripleMap a b c hab hbc, hmem⟩).val
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  refine ⟨kz2Zero 2, fun a b c hab hbc hmem => ?_⟩
  rcases hmem with ⟨j, _, hj⟩
  have ha : a.val = 0 := by omega
  have hb : b.val = 1 := by omega
  have hc : c.val = 2 := by omega
  have hjlt : j.val < 3 := j.isLt
  by_cases hj0 : j.val = 0
  · exact False.elim (hj ⟨0, by decide⟩ (Fin.ext (by simp only [tripleMap, ↓reduceIte]; omega)))
  · by_cases hj1 : j.val = 1
    · exact False.elim (hj ⟨1, by decide⟩ (Fin.ext (by simp only [tripleMap, Nat.one_ne_zero, ↓reduceIte]; omega)))
    · exact False.elim (hj ⟨2, by decide⟩ (Fin.ext (by simp only [tripleMap, Nat.reduceEqDiff, ↓reduceIte]; omega)))

/-- Helper: horn filling for `n = 3`. -/
private theorem kz2_lift_3 (i : Fin 4) (hi0 : 0 < i.val) (hin : i.val < 3)
    (u : SSetHom (hornSub 3 i).toSSet kz2SSet) :
    ∃ z : KZ2Simplex 3,
      ∀ (a b c : Fin 4) (hab : a.val < b.val) (hbc : b.val < c.val)
        (hmem : (hornSub 3 i).mem (tripleMap a b c hab hbc)),
        z.val a b c = (u.onSimplex 2 ⟨tripleMap a b c hab hbc, hmem⟩).val
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  -- For `j ≠ i`, the `j`-th face `face3 j` lies in `hornSub 3 i`.
  have hface_mem : ∀ j : Fin 4, j ≠ i → (hornSub 3 i).mem (face3 j) := fun j hji => by
    refine ⟨j, hji, fun t h => ?_⟩
    dsimp only [face3] at h
    split at h
    · have := congrArg Fin.val h; dsimp only at this; omega
    · have := congrArg Fin.val h; dsimp only at this; omega
  let fval : Fin 4 → Bool := fun j =>
    if hji : j ≠ i then
      (u.onSimplex 2 ⟨face3 j, hface_mem j hji⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    else
      -- Missing face `i`: XOR of the other 3 faces
      let b0 := if h0 : (⟨0, by omega⟩ : Fin 4) ≠ i then
        (u.onSimplex 2 ⟨face3 ⟨0, by omega⟩, hface_mem _ h0⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        else false
      let b1 := if h1 : (⟨1, by omega⟩ : Fin 4) ≠ i then
        (u.onSimplex 2 ⟨face3 ⟨1, by omega⟩, hface_mem _ h1⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        else false
      let b2 := if h2 : (⟨2, by omega⟩ : Fin 4) ≠ i then
        (u.onSimplex 2 ⟨face3 ⟨2, by omega⟩, hface_mem _ h2⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        else false
      let b3 := if h3 : (⟨3, by omega⟩ : Fin 4) ≠ i then
        (u.onSimplex 2 ⟨face3 ⟨3, by omega⟩, hface_mem _ h3⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        else false
      xor (xor b0 b1) (xor b2 b3)
  have hfval_sum : xor (xor (fval ⟨0, by omega⟩) (fval ⟨1, by omega⟩))
      (xor (fval ⟨2, by omega⟩) (fval ⟨3, by omega⟩)) = false := by
    have hi_cases : i.val = 1 ∨ i.val = 2 := by omega
    have hbool1 : ∀ x0 x2 x3 : Bool,
        xor (xor x0 (xor (xor x0 false) (xor x2 x3))) (xor x2 x3) = false := by
      intro x0 x2 x3; cases x0 <;> cases x2 <;> cases x3 <;> rfl
    have hbool2 : ∀ x0 x1 x3 : Bool,
        xor (xor x0 x1) (xor (xor (xor x0 x1) (xor false x3)) x3) = false := by
      intro x0 x1 x3; cases x0 <;> cases x1 <;> cases x3 <;> rfl
    rcases hi_cases with hi1 | hi2
    · have hi_eq : i = ⟨1, by decide⟩ := Fin.ext hi1
      subst hi_eq
      have h01 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
      have h21 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
      have h31 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
      dsimp only [fval]
      rw [dif_pos h01, dif_neg (fun h => h rfl), dif_pos h21, dif_pos h31]
      exact hbool1 _ _ _
    · have hi_eq : i = ⟨2, by decide⟩ := Fin.ext hi2
      subst hi_eq
      have h02 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
      have h12 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
      have h32 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
      dsimp only [fval]
      rw [dif_pos h02, dif_pos h12, dif_neg (fun h => h rfl), dif_pos h32]
      exact hbool2 _ _ _
  let z : KZ2Simplex 3 :=
    { val := fun a b c =>
        if a.val < b.val ∧ b.val < c.val then
          if h : 6 - a.val - b.val - c.val < 4 then fval ⟨6 - a.val - b.val - c.val, h⟩ else false
        else false
      deg := fun a b c h => by rw [if_neg h]
      cocycle := fun a b c d hab hbc hcd => by
        have ha : a.val = 0 := by omega
        have hb : b.val = 1 := by omega
        have hc : c.val = 2 := by omega
        have hd : d.val = 3 := by omega
        have ha' : a = ⟨0, by decide⟩ := Fin.ext ha
        have hb' : b = ⟨1, by decide⟩ := Fin.ext hb
        have hc' : c = ⟨2, by decide⟩ := Fin.ext hc
        have hd' : d = ⟨3, by decide⟩ := Fin.ext hd
        rw [ha', hb', hc', hd']
        exact hfval_sum }
  refine ⟨z, fun a b c hab hbc hmem => ?_⟩
  rcases hmem with ⟨j, hji, hj⟩
  have hmiss : j.val = 6 - a.val - b.val - c.val := by
    have h0 := hj ⟨0, by omega⟩
    have h1 := hj ⟨1, by omega⟩
    have h2 := hj ⟨2, by omega⟩
    dsimp only [tripleMap] at h0 h1 h2
    have hja : a.val ≠ j.val := fun h => h0 (Fin.ext h)
    have hjb : b.val ≠ j.val := fun h => h1 (Fin.ext h)
    have hjc : c.val ≠ j.val := fun h => h2 (Fin.ext h)
    have := a.isLt; have := b.isLt; have := c.isLt; have := j.isLt
    omega
  have htf : tripleMap a b c hab hbc = face3 j := by
    apply monoMap_ext
    intro t
    rcases t with ⟨tv, ht⟩
    have := a.isLt; have := b.isLt; have := c.isLt; have := j.isLt
    have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
    rcases htv with rfl | rfl | rfl <;> (simp only [tripleMap, face3, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]; split <;> (dsimp only; omega))
  have hsub : (⟨tripleMap a b c hab hbc, ⟨j, hji, hj⟩⟩ : (hornSub 3 i).toSSet.simplex 2) =
      ⟨face3 j, hface_mem j hji⟩ := Subtype.ext htf
  rw [hsub]
  have hlt_cond : a.val < b.val ∧ b.val < c.val := ⟨hab, hbc⟩
  have h6 : 6 - a.val - b.val - c.val < 4 := by omega
  have hjeq : (⟨6 - a.val - b.val - c.val, h6⟩ : Fin 4) = j := Fin.ext hmiss.symm
  dsimp only [z]
  rw [if_pos hlt_cond, dif_pos h6, hjeq]
  dsimp only [fval]
  rw [dif_pos hji]

/-- Helper: horn filling for `n >= 4`. -/
private theorem kz2_lift_ge4 {n : Nat} (hn : 4 ≤ n) (i : Fin (n + 1))
    (u : SSetHom (hornSub n i).toSSet kz2SSet) :
    ∃ z : KZ2Simplex n,
      ∀ (a b c : Fin (n + 1)) (hab : a.val < b.val) (hbc : b.val < c.val)
        (hmem : (hornSub n i).mem (tripleMap a b c hab hbc)),
        z.val a b c = (u.onSimplex 2 ⟨tripleMap a b c hab hbc, hmem⟩).val
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  have htriple_mem : ∀ (a b c : Fin (n + 1)) (hab : a.val < b.val) (hbc : b.val < c.val),
      (hornSub n i).mem (tripleMap a b c hab hbc) := fun a b c _ _ =>
    exists_miss_triple_ge4 hn i a b c
  -- Cocycle identity whenever a 3-simplex `quadMap a b c d` lies in `hornSub n i`.
  have hquad_cocycle : ∀ (a b c d : Fin (n + 1))
      (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
      (hqmem : (hornSub n i).mem (quadMap a b c d hab hbc hcd)),
      let t0 := (u.onSimplex 2 ⟨tripleMap b c d hbc hcd, htriple_mem b c d hbc hcd⟩).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      let t1 := (u.onSimplex 2 ⟨tripleMap a c d (Nat.lt_trans hab hbc) hcd,
        htriple_mem a c d (Nat.lt_trans hab hbc) hcd⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      let t2 := (u.onSimplex 2 ⟨tripleMap a b d hab (Nat.lt_trans hbc hcd),
        htriple_mem a b d hab (Nat.lt_trans hbc hcd)⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      let t3 := (u.onSimplex 2 ⟨tripleMap a b c hab hbc, htriple_mem a b c hab hbc⟩).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      xor (xor t0 t1) (xor t2 t3) = false := by
    intro a b c d hab hbc hcd hqmem
    have hfac := tripleMap_factors_quad a b c d hab hbc hcd
    let qsim : (hornSub n i).toSSet.simplex 3 := ⟨quadMap a b c d hab hbc hcd, hqmem⟩
    have hc := (u.onSimplex 3 qsim).cocycle ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide)
    have h0 : (u.onSimplex 2 ⟨tripleMap b c d hbc hcd, htriple_mem b c d hbc hcd⟩).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
        (u.onSimplex 3 qsim).val ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
      have hs : (hornSub n i).toSSet.map (face3 ⟨0, by omega⟩) qsim =
          ⟨tripleMap b c d hbc hcd, htriple_mem b c d hbc hcd⟩ := Subtype.ext hfac.1
      rw [← hs, u.natural]; rfl
    have h1 : (u.onSimplex 2 ⟨tripleMap a c d (Nat.lt_trans hab hbc) hcd,
        htriple_mem a c d (Nat.lt_trans hab hbc) hcd⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
        (u.onSimplex 3 qsim).val ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
      have hs : (hornSub n i).toSSet.map (face3 ⟨1, by omega⟩) qsim =
          ⟨tripleMap a c d (Nat.lt_trans hab hbc) hcd, htriple_mem a c d (Nat.lt_trans hab hbc) hcd⟩ :=
        Subtype.ext hfac.2.1
      rw [← hs, u.natural]; rfl
    have h2 : (u.onSimplex 2 ⟨tripleMap a b d hab (Nat.lt_trans hbc hcd),
        htriple_mem a b d hab (Nat.lt_trans hbc hcd)⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
        (u.onSimplex 3 qsim).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ := by
      have hs : (hornSub n i).toSSet.map (face3 ⟨2, by omega⟩) qsim =
          ⟨tripleMap a b d hab (Nat.lt_trans hbc hcd), htriple_mem a b d hab (Nat.lt_trans hbc hcd)⟩ :=
        Subtype.ext hfac.2.2.1
      rw [← hs, u.natural]; rfl
    have h3 : (u.onSimplex 2 ⟨tripleMap a b c hab hbc, htriple_mem a b c hab hbc⟩).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
        (u.onSimplex 3 qsim).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      have hs : (hornSub n i).toSSet.map (face3 ⟨3, by omega⟩) qsim =
          ⟨tripleMap a b c hab hbc, htriple_mem a b c hab hbc⟩ := Subtype.ext hfac.2.2.2
      rw [← hs, u.natural]; rfl
    dsimp only
    rw [h0, h1, h2, h3]
    exact hc
  let z : KZ2Simplex n :=
    { val := fun a b c =>
        if h : a.val < b.val ∧ b.val < c.val then
          (u.onSimplex 2 ⟨tripleMap a b c h.1 h.2, htriple_mem a b c h.1 h.2⟩).val
            ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        else false
      deg := fun a b c h => by rw [dif_neg h]
      cocycle := fun a b c d hab hbc hcd => by
        rw [dif_pos ⟨hbc, hcd⟩, dif_pos ⟨Nat.lt_trans hab hbc, hcd⟩,
            dif_pos ⟨hab, Nat.lt_trans hbc hcd⟩, dif_pos ⟨hab, hbc⟩]
        by_cases hn5 : 5 ≤ n
        · exact hquad_cocycle a b c d hab hbc hcd (exists_miss_quad_ge5 hn5 i a b c d)
        · have hn4 : n = 4 := by omega
          subst hn4
          -- For `n = 4`, either `quadMap a b c d` misses some `j ≠ i`, or it misses `i`
          by_cases hmemq : (hornSub 4 i).mem (quadMap a b c d hab hbc hcd)
          · exact hquad_cocycle a b c d hab hbc hcd hmemq
          · -- The unique missing element of `{a, b, c, d} ⊂ Fin 5` must be `i`
            let v0 : Fin 5 := ⟨0, by decide⟩
            let v1 : Fin 5 := ⟨1, by decide⟩
            let v2 : Fin 5 := ⟨2, by decide⟩
            let v3 : Fin 5 := ⟨3, by decide⟩
            let v4 : Fin 5 := ⟨4, by decide⟩
            have hqmem_of_ne : ∀ (p q r s : Fin 5) (hpq : p.val < q.val) (hqr : q.val < r.val)
                (hrs : r.val < s.val) (m : Fin 5), m ≠ i →
                m ≠ p → m ≠ q → m ≠ r → m ≠ s →
                (hornSub 4 i).mem (quadMap p q r s hpq hqr hrs) := by
              intro p q r s hpq hqr hrs m hmi hmp hmq hmr hms
              refine ⟨m, hmi, fun t => ?_⟩
              rcases t with ⟨tv, ht⟩
              have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 ∨ tv = 3 := by omega
              rcases htv with rfl | rfl | rfl | rfl
              · exact hmp.symm
              · exact hmq.symm
              · exact hmr.symm
              · exact hms.symm
            have hsum := delta4_cocycle_sum
              ((u.onSimplex 2 ⟨tripleMap v0 v1 v2 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v0 v1 v3 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v0 v1 v4 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v0 v2 v3 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v0 v2 v4 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v0 v3 v4 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v1 v2 v3 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v1 v2 v4 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v1 v3 v4 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
              ((u.onSimplex 2 ⟨tripleMap v2 v3 v4 (by decide) (by decide), htriple_mem _ _ _ _ _⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
            have hi_not_in : i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
              have hlt_a := a.isLt; have hlt_b := b.isLt; have hlt_c := c.isLt; have hlt_d := d.isLt
              have hmiss_val : 10 - a.val - b.val - c.val - d.val < 5 := by omega
              let m : Fin 5 := ⟨10 - a.val - b.val - c.val - d.val, hmiss_val⟩
              have hma : m ≠ a := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
              have hmb : m ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
              have hmc : m ≠ c := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
              have hmd : m ≠ d := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
              have hmi : m = i := Decidable.byContradiction fun hne =>
                hmemq (hqmem_of_ne a b c d hab hbc hcd m hne hma hmb hmc hmd)
              subst hmi
              exact ⟨hma, hmb, hmc, hmd⟩
            have hlt_a := a.isLt; have hlt_b := b.isLt; have hlt_c := c.isLt; have hlt_d := d.isLt
            have hlt_i := i.isLt
            have hne_a : i.val ≠ a.val := fun h => hi_not_in.1 (Fin.ext h)
            have hne_b : i.val ≠ b.val := fun h => hi_not_in.2.1 (Fin.ext h)
            have hne_c : i.val ≠ c.val := fun h => hi_not_in.2.2.1 (Fin.ext h)
            have hne_d : i.val ≠ d.val := fun h => hi_not_in.2.2.2 (Fin.ext h)
            -- Case split on `i ∈ {v0, v1, v2, v3, v4}`
            have hi_cases : i = v0 ∨ i = v1 ∨ i = v2 ∨ i = v3 ∨ i = v4 := by
              have h5 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
              rcases h5 with h | h | h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
            rcases hi_cases with rfl | rfl | rfl | rfl | rfl
            · have ha : a = v1 := Fin.ext (show a.val = 1 by dsimp only [v0] at hne_a; omega)
              have hb : b = v2 := Fin.ext (show b.val = 2 by dsimp only [v0] at hne_a hne_b; omega)
              have hc : c = v3 := Fin.ext (show c.val = 3 by dsimp only [v0] at hne_a hne_b hne_c; omega)
              have hd : d = v4 := Fin.ext (show d.val = 4 by dsimp only [v0] at hne_a hne_b hne_c hne_d; omega)
              clear hi_not_in hne_a hne_b hne_c hne_d hlt_a hlt_b hlt_c hlt_d hlt_i; subst ha; subst hb; subst hc; subst hd
              have hc1 := hquad_cocycle v0 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v2 v3 v4 _ _ _ v1 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc2 := hquad_cocycle v0 v1 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v3 v4 _ _ _ v2 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc3 := hquad_cocycle v0 v1 v2 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v4 _ _ _ v3 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc4 := hquad_cocycle v0 v1 v2 v3 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v3 _ _ _ v4 (by decide) (by decide) (by decide) (by decide) (by decide))
              dsimp only at hsum hc1 hc2 hc3 hc4
              rw [hc1, hc2, hc3, hc4] at hsum
              simpa using hsum
            · have ha : a = v0 := Fin.ext (show a.val = 0 by dsimp only [v1] at hne_a hne_b hne_c hne_d; omega)
              have hb : b = v2 := Fin.ext (show b.val = 2 by dsimp only [v1] at hne_a hne_b hne_c hne_d; omega)
              have hc : c = v3 := Fin.ext (show c.val = 3 by dsimp only [v1] at hne_a hne_b hne_c hne_d; omega)
              have hd : d = v4 := Fin.ext (show d.val = 4 by dsimp only [v1] at hne_a hne_b hne_c hne_d; omega)
              clear hi_not_in hne_a hne_b hne_c hne_d hlt_a hlt_b hlt_c hlt_d hlt_i; subst ha; subst hb; subst hc; subst hd
              have hc0 := hquad_cocycle v1 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v1 v2 v3 v4 _ _ _ v0 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc2 := hquad_cocycle v0 v1 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v3 v4 _ _ _ v2 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc3 := hquad_cocycle v0 v1 v2 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v4 _ _ _ v3 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc4 := hquad_cocycle v0 v1 v2 v3 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v3 _ _ _ v4 (by decide) (by decide) (by decide) (by decide) (by decide))
              dsimp only at hsum hc0 hc2 hc3 hc4
              rw [hc0, hc2, hc3, hc4] at hsum
              simpa using hsum
            · have ha : a = v0 := Fin.ext (show a.val = 0 by dsimp only [v2] at hne_a hne_b hne_c hne_d; omega)
              have hb : b = v1 := Fin.ext (show b.val = 1 by dsimp only [v2] at hne_a hne_b hne_c hne_d; omega)
              have hc : c = v3 := Fin.ext (show c.val = 3 by dsimp only [v2] at hne_a hne_b hne_c hne_d; omega)
              have hd : d = v4 := Fin.ext (show d.val = 4 by dsimp only [v2] at hne_a hne_b hne_c hne_d; omega)
              clear hi_not_in hne_a hne_b hne_c hne_d hlt_a hlt_b hlt_c hlt_d hlt_i; subst ha; subst hb; subst hc; subst hd
              have hc0 := hquad_cocycle v1 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v1 v2 v3 v4 _ _ _ v0 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc1 := hquad_cocycle v0 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v2 v3 v4 _ _ _ v1 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc3 := hquad_cocycle v0 v1 v2 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v4 _ _ _ v3 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc4 := hquad_cocycle v0 v1 v2 v3 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v3 _ _ _ v4 (by decide) (by decide) (by decide) (by decide) (by decide))
              dsimp only at hsum hc0 hc1 hc3 hc4
              rw [hc0, hc1, hc3, hc4] at hsum
              simpa using hsum
            · have ha : a = v0 := Fin.ext (show a.val = 0 by dsimp only [v3] at hne_a hne_b hne_c hne_d; omega)
              have hb : b = v1 := Fin.ext (show b.val = 1 by dsimp only [v3] at hne_a hne_b hne_c hne_d; omega)
              have hc : c = v2 := Fin.ext (show c.val = 2 by dsimp only [v3] at hne_a hne_b hne_c hne_d; omega)
              have hd : d = v4 := Fin.ext (show d.val = 4 by dsimp only [v3] at hne_a hne_b hne_c hne_d; omega)
              clear hi_not_in hne_a hne_b hne_c hne_d hlt_a hlt_b hlt_c hlt_d hlt_i; subst ha; subst hb; subst hc; subst hd
              have hc0 := hquad_cocycle v1 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v1 v2 v3 v4 _ _ _ v0 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc1 := hquad_cocycle v0 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v2 v3 v4 _ _ _ v1 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc2 := hquad_cocycle v0 v1 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v3 v4 _ _ _ v2 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc4 := hquad_cocycle v0 v1 v2 v3 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v3 _ _ _ v4 (by decide) (by decide) (by decide) (by decide) (by decide))
              dsimp only at hsum hc0 hc1 hc2 hc4
              rw [hc0, hc1, hc2, hc4] at hsum
              simpa using hsum
            · have ha : a = v0 := Fin.ext (show a.val = 0 by dsimp only [v4] at hne_a hne_b hne_c hne_d; omega)
              have hb : b = v1 := Fin.ext (show b.val = 1 by dsimp only [v4] at hne_a hne_b hne_c hne_d; omega)
              have hc : c = v2 := Fin.ext (show c.val = 2 by dsimp only [v4] at hne_a hne_b hne_c hne_d; omega)
              have hd : d = v3 := Fin.ext (show d.val = 3 by dsimp only [v4] at hne_a hne_b hne_c hne_d; omega)
              clear hi_not_in hne_a hne_b hne_c hne_d hlt_a hlt_b hlt_c hlt_d hlt_i; subst ha; subst hb; subst hc; subst hd
              have hc0 := hquad_cocycle v1 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v1 v2 v3 v4 _ _ _ v0 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc1 := hquad_cocycle v0 v2 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v2 v3 v4 _ _ _ v1 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc2 := hquad_cocycle v0 v1 v3 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v3 v4 _ _ _ v2 (by decide) (by decide) (by decide) (by decide) (by decide))
              have hc3 := hquad_cocycle v0 v1 v2 v4 (by decide) (by decide) (by decide)
                (hqmem_of_ne v0 v1 v2 v4 _ _ _ v3 (by decide) (by decide) (by decide) (by decide) (by decide))
              dsimp only at hsum hc0 hc1 hc2 hc3
              rw [hc0, hc1, hc2, hc3] at hsum
              simpa using hsum }
  refine ⟨z, fun a b c hab hbc _ => ?_⟩
  dsimp only [z]
  rw [dif_pos ⟨hab, hbc⟩]

private theorem kz2ToPt_isInnerFibration : IsInnerFibration kz2ToPt := by
  intro n i hi0 hin u v _
  have hlift : ∃ z : KZ2Simplex n,
      ∀ (a b c : Fin (n + 1)) (hab : a.val < b.val) (hbc : b.val < c.val)
        (hmem : (hornSub n i).mem (tripleMap a b c hab hbc)),
        z.val a b c = (u.onSimplex 2 ⟨tripleMap a b c hab hbc, hmem⟩).val
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    by_cases hn2 : n = 2
    · subst hn2; exact kz2_lift_2 i u
    · by_cases hn3 : n = 3
      · subst hn3; exact kz2_lift_3 i hi0 hin u
      · exact kz2_lift_ge4 (by omega) i u
  rcases hlift with ⟨z, hz⟩
  refine ⟨{ onSimplex := fun _ σ => kz2Map σ z, natural := fun _ _ => rfl }, ?_, ?_⟩
  · exact kz2_yoneda_extends i u z hz
  · exact ptSSet_hom_eq _ v

/-! ### 3. Part 2 (Continued): Injectivity of `theta_0` and Non-Uniqueness of `theta'_0` Fibers -/

private def kz2ConstZero (K : SSet) : SSetHom K kz2SSet where
  onSimplex := fun k _ => kz2Zero k
  natural := fun _ _ => rfl

private def edgeMap {k : Nat} (p q : Fin (k + 1)) (hpq : p.val < q.val) : MonoMap 1 k where
  toFun := fun t => if t.val = 0 then p else q
  monotone := by
    intro a b hab
    split <;> split <;> omega

/-- Value of a 0-simplex `alpha` of `(K(Z/2, 2))_{0/}` on a 1-simplex `e` of `K`. -/
private def sliceEdgeVal {K : SSet} (α : (sliceSSet (kz2ConstZero K)).simplex 0) (e : K.simplex 1) :
    Bool :=
  (α.1.onSimplex 2 (JoinSimplex.mid 1 0 rfl e (ptSimplex 0))).val
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩

private theorem cutCount_triple_lt {n : Nat} (a b c : Fin (n + 1))
    (hab : a.val < b.val) (hbc : b.val < c.val) (i : Nat) :
    (c.val ≤ i → cutCount (tripleMap a b c hab hbc) i = 3) ∧
    (b.val ≤ i → i < c.val → cutCount (tripleMap a b c hab hbc) i = 2) ∧
    (a.val ≤ i → i < b.val → cutCount (tripleMap a b c hab hbc) i = 1) ∧
    (i < a.val → cutCount (tripleMap a b c hab hbc) i = 0) := by
  have hbase : cutCount (tripleMap a b c hab hbc) i =
      (if c.val ≤ i then 1 else 0) + ((if b.val ≤ i then 1 else 0) + ((if a.val ≤ i then 1 else 0) + 0)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc; rw [hbase, if_pos hc, if_pos (by omega), if_pos (by omega)]
  · intro hb hc; rw [hbase, if_neg (by omega), if_pos hb, if_pos (by omega)]
  · intro ha hb; rw [hbase, if_neg (by omega), if_neg (by omega), if_pos ha]
  · intro ha; rw [hbase, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A 0-simplex `alpha` of `(K(Z/2, 2))_{0/}` is uniquely determined by `sliceEdgeVal alpha`. -/
private theorem slice_kz2_ext {K : SSet} (α₁ α₂ : (sliceSSet (kz2ConstZero K)).simplex 0)
    (h : ∀ e : K.simplex 1, sliceEdgeVal α₁ e = sliceEdgeVal α₂ e) : α₁ = α₂ := by
  apply Subtype.ext
  apply ssetHom_ext
  intro k x
  apply kz2Simplex_ext
  intro a b c hab hbc
  cases x with
  | inl y =>
    have h1 := congrArg (fun φ : SSetHom K kz2SSet => (φ.onSimplex k y).val a b c) α₁.2
    have h2 := congrArg (fun φ : SSetHom K kz2SSet => (φ.onSimplex k y).val a b c) α₂.2
    exact h1.trans h2.symm
  | inr y =>
    -- `y : ptSSet.simplex k` is pulled back from `ptSimplex 0`
    let c0 : MonoMap k 0 := ptSimplex k
    have hy : (ssetJoin K (stdSimplex 0)).map c0 (JoinSimplex.inr (ptSimplex 0)) =
        JoinSimplex.inr y := by
      dsimp only [ssetJoin, joinMap]
      exact congrArg JoinSimplex.inr (ptSimplex_eq y).symm
    have hnat1 := congrArg (fun s : KZ2Simplex k => s.val a b c)
      (α₁.1.natural c0 (JoinSimplex.inr (ptSimplex 0)))
    have hnat2 := congrArg (fun s : KZ2Simplex k => s.val a b c)
      (α₂.1.natural c0 (JoinSimplex.inr (ptSimplex 0)))
    have hd1 := (α₁.1.onSimplex 0 (JoinSimplex.inr (ptSimplex 0))).deg
      (c0.toFun a) (c0.toFun b) (c0.toFun c) (by dsimp only [c0, ptSimplex]; omega)
    have hd2 := (α₂.1.onSimplex 0 (JoinSimplex.inr (ptSimplex 0))).deg
      (c0.toFun a) (c0.toFun b) (c0.toFun c) (by dsimp only [c0, ptSimplex]; omega)
    change (α₁.1.onSimplex k (JoinSimplex.inr y)).val a b c =
      (α₂.1.onSimplex k (JoinSimplex.inr y)).val a b c
    rw [← hy, hnat1, hnat2]
    exact hd1.trans hd2.symm
  | mid i j hij y z =>
    let τ : MonoMap 2 k := tripleMap a b c hab hbc
    have hn1 := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
      (α₁.1.natural τ (JoinSimplex.mid i j hij y z))
    have hn2 := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
      (α₂.1.natural τ (JoinSimplex.mid i j hij y z))
    dsimp only [kz2SSet, kz2Map] at hn1 hn2
    have h0 : τ.toFun ⟨0, by omega⟩ = a := rfl
    have h1 : τ.toFun ⟨1, by omega⟩ = b := rfl
    have h2 : τ.toFun ⟨2, by omega⟩ = c := rfl
    rw [h0, h1, h2] at hn1 hn2
    change (α₁.1.onSimplex k (JoinSimplex.mid i j hij y z)).val a b c =
      (α₂.1.onSimplex k (JoinSimplex.mid i j hij y z)).val a b c
    rw [← hn1, ← hn2]
    have hcuts := cutCount_triple_lt a b c hab hbc i
    by_cases hc : c.val ≤ i
    · have hcut : cutCount τ i = 3 := hcuts.1 hc
      let fL : MonoMap 2 i :=
        { toFun := fun t => ⟨(τ.toFun t).val, by
            rcases t with ⟨tv, ht⟩
            have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
            rcases htv with rfl | rfl | rfl <;> (simp only [τ, tripleMap, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]; omega)⟩
          monotone := fun h => τ.monotone h }
      have hjm : (ssetJoin K (stdSimplex 0)).map τ (JoinSimplex.mid i j hij y z) =
          JoinSimplex.inl (K.map fL y) := by
        dsimp only [ssetJoin, joinMap]
        rw [dif_neg (by omega), dif_pos hcut]
      rw [hjm]
      have hα1 := congrArg (fun φ : SSetHom K kz2SSet =>
        (φ.onSimplex 2 (K.map fL y)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) α₁.2
      have hα2 := congrArg (fun φ : SSetHom K kz2SSet =>
        (φ.onSimplex 2 (K.map fL y)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) α₂.2
      exact hα1.trans hα2.symm
    · by_cases hb : b.val ≤ i
      · have hcut : cutCount τ i = 2 := hcuts.2.1 hb (by omega)
        let eMap : MonoMap 1 i :=
          { toFun := fun t => ⟨(τ.toFun ⟨t.val, by omega⟩).val, by
              rcases t with ⟨tv, ht⟩
              have htv : tv = 0 ∨ tv = 1 := by omega
              rcases htv with rfl | rfl <;> (simp only [τ, tripleMap, ↓reduceIte, Nat.one_ne_zero]; omega)⟩
            monotone := fun h => τ.monotone h }
        have hjm : (ssetJoin K (stdSimplex 0)).map τ (JoinSimplex.mid i j hij y z) =
            JoinSimplex.mid 1 0 rfl (K.map eMap y) (ptSimplex 0) := by
          dsimp only [ssetJoin, joinMap]
          rw [dif_neg (by omega), dif_neg (by omega)]
          have h1e : cutCount τ i - 1 = 1 := by omega
          have h0e : 2 - cutCount τ i = 0 := by omega
          have hmid_gen : ∀ (i' j' : Nat) (hij' : i' + j' + 1 = 2)
              (fL : MonoMap i' i) (fR : MonoMap j' j),
              i' = 1 → j' = 0 →
              (∀ t : Fin (i' + 1), (fL.toFun t).val = (eMap.toFun ⟨t.val, by omega⟩).val) →
              JoinSimplex.mid i' j' hij' (K.map fL y) (ptSSet.map fR z) =
                JoinSimplex.mid 1 0 rfl (K.map eMap y) (ptSimplex 0) := by
            intro i' j' hij' fL fR hi' hj' hfL
            cases hi'; cases hj'
            rw [monoMap_ext hfL, ptSimplex_eq (ptSSet.map fR z)]
          exact hmid_gen _ _ _ _ _ h1e h0e (fun _ => rfl)
        rw [hjm]
        exact h (K.map eMap y)
      · by_cases ha : a.val ≤ i
        · have hcut : cutCount τ i = 1 := hcuts.2.2.1 ha (by omega)
          let vMap : MonoMap 0 i :=
            { toFun := fun _ => ⟨a.val, by omega⟩
              monotone := fun _ => Nat.le_refl _ }
          have hjm : (ssetJoin K (stdSimplex 0)).map τ (JoinSimplex.mid i j hij y z) =
              JoinSimplex.mid 0 1 rfl (K.map vMap y) (ptSimplex 1) := by
            dsimp only [ssetJoin, joinMap]
            rw [dif_neg (by omega), dif_neg (by omega)]
            have h0e : cutCount τ i - 1 = 0 := by omega
            have h1e : 2 - cutCount τ i = 1 := by omega
            have hmid_gen : ∀ (i' j' : Nat) (hij' : i' + j' + 1 = 2)
                (fL : MonoMap i' i) (fR : MonoMap j' j)
                (hi' : i' = 0) (hj' : j' = 1),
                (∀ t : Fin (i' + 1), (fL.toFun t).val = (vMap.toFun ⟨t.val, by omega⟩).val) →
                JoinSimplex.mid i' j' hij' (K.map fL y) (ptSSet.map fR z) =
                  JoinSimplex.mid 0 1 rfl (K.map vMap y) (ptSimplex 1) := by
              intro i' j' hij' fL fR hi' hj' hfL
              cases hi'; cases hj'
              rw [monoMap_ext hfL, ptSimplex_eq (ptSSet.map fR z)]
            apply hmid_gen _ _ _ _ _ h0e h1e
            intro t
            have ht0 : t.val = 0 := by omega
            change (τ.toFun ⟨t.val, _⟩).val = a.val
            have htf : (⟨t.val, by omega⟩ : Fin 3) = ⟨0, by omega⟩ := Fin.ext ht0
            rw [htf]; rfl
          rw [hjm]
          -- `.mid 0 1` is degenerate: pullback of `.mid 0 0` along `s1 : MonoMap 2 1`
          let s1 : MonoMap 2 1 :=
            { toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
              monotone := by intro p q hpq; split <;> split <;> dsimp only <;> omega }
          have hdeg_mid : (ssetJoin K (stdSimplex 0)).map s1
              (JoinSimplex.mid 0 0 rfl (K.map vMap y) (ptSimplex 0)) =
              JoinSimplex.mid 0 1 rfl (K.map vMap y) (ptSimplex 1) := by
            dsimp only [ssetJoin, joinMap]
            have hcs : cutCount s1 0 = 1 := rfl
            rw [dif_neg (by omega), dif_neg (by omega)]
            have hmid_s : ∀ (i' j' : Nat) (hij' : i' + j' + 1 = 2)
                (fL : MonoMap i' 0) (fR : MonoMap j' 0),
                i' = 0 → j' = 1 →
                JoinSimplex.mid i' j' hij' (K.map fL (K.map vMap y)) (ptSSet.map fR (ptSimplex 0)) =
                  JoinSimplex.mid 0 1 rfl (K.map vMap y) (ptSimplex 1) := by
              intro i' j' hij' fL fR hi' hj'
              cases hi'; cases hj'
              have hfL : fL = monoId 0 := by
                apply monoMap_ext; intro t; have := (fL.toFun t).isLt; have := t.isLt; omega
              rw [hfL, K.map_id, ptSimplex_eq (ptSSet.map fR (ptSimplex 0))]
            exact hmid_s _ _ _ _ _ (by omega) (by omega)
          have hnat1 := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
            (α₁.1.natural s1 (JoinSimplex.mid 0 0 rfl (K.map vMap y) (ptSimplex 0)))
          have hnat2 := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
            (α₂.1.natural s1 (JoinSimplex.mid 0 0 rfl (K.map vMap y) (ptSimplex 0)))
          have hd1 := (α₁.1.onSimplex 1 (JoinSimplex.mid 0 0 rfl (K.map vMap y) (ptSimplex 0))).deg
            (s1.toFun ⟨0, by decide⟩) (s1.toFun ⟨1, by decide⟩) (s1.toFun ⟨2, by decide⟩)
            (by simp [s1])
          have hd2 := (α₂.1.onSimplex 1 (JoinSimplex.mid 0 0 rfl (K.map vMap y) (ptSimplex 0))).deg
            (s1.toFun ⟨0, by decide⟩) (s1.toFun ⟨1, by decide⟩) (s1.toFun ⟨2, by decide⟩)
            (by simp [s1])
          rw [← hdeg_mid, hnat1, hnat2]
          exact hd1.trans hd2.symm
        · have hcut : cutCount τ i = 0 := hcuts.2.2.2 (by omega)
          have hjm : (ssetJoin K (stdSimplex 0)).map τ (JoinSimplex.mid i j hij y z) =
              JoinSimplex.inr (ptSimplex 2) := by
            dsimp only [ssetJoin, joinMap]
            rw [dif_pos hcut]
            exact congrArg JoinSimplex.inr (ptSimplex_eq _)
          rw [hjm]
          let c0 : MonoMap 2 0 := ptSimplex 2
          have hy : (ssetJoin K (stdSimplex 0)).map c0 (JoinSimplex.inr (ptSimplex 0)) =
              JoinSimplex.inr (ptSimplex 2) := by
            dsimp only [ssetJoin, joinMap]
            exact congrArg JoinSimplex.inr (ptSimplex_eq _).symm
          have hnat1 := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
            (α₁.1.natural c0 (JoinSimplex.inr (ptSimplex 0)))
          have hnat2 := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
            (α₂.1.natural c0 (JoinSimplex.inr (ptSimplex 0)))
          have hd1 := (α₁.1.onSimplex 0 (JoinSimplex.inr (ptSimplex 0))).deg
            (c0.toFun ⟨0, by decide⟩) (c0.toFun ⟨1, by decide⟩) (c0.toFun ⟨2, by decide⟩)
            (by simp [c0, ptSimplex])
          have hd2 := (α₂.1.onSimplex 0 (JoinSimplex.inr (ptSimplex 0))).deg
            (c0.toFun ⟨0, by decide⟩) (c0.toFun ⟨1, by decide⟩) (c0.toFun ⟨2, by decide⟩)
            (by simp [c0, ptSimplex])
          rw [← hy, hnat1, hnat2]
          exact hd1.trans hd2.symm

/-- 1-cocycle identity on a 2-simplex `σ` of `K` for any 0-simplex `α` of `(K(Z/2, 2))_{0/}`. -/
private theorem sliceEdgeVal_cocycle {K : SSet} (α : (sliceSSet (kz2ConstZero K)).simplex 0)
    (σ : K.simplex 2) :
    xor (xor (sliceEdgeVal α (K.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) σ))
             (sliceEdgeVal α (K.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) σ)))
        (sliceEdgeVal α (K.map (edgeMap ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) σ)) = false := by
  let big := JoinSimplex.mid 2 0 rfl σ (ptSimplex 0)
  have hc := (α.1.onSimplex 3 big).cocycle ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide)
  have hface_inl : (α.1.onSimplex 3 big).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = false := by
    let τ : MonoMap 2 3 := face3 ⟨3, by omega⟩
    have hn := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
      (α.1.natural τ big)
    dsimp only [kz2SSet, kz2Map] at hn
    have hjm : (ssetJoin K (stdSimplex 0)).map τ big = JoinSimplex.inl σ := by
      dsimp only [ssetJoin, joinMap, big]
      have hcut : cutCount τ 2 = 3 := rfl
      rw [dif_neg (by omega), dif_pos hcut]
      apply congrArg JoinSimplex.inl
      have h1 : ∀ f : MonoMap 2 2, (∀ t : Fin 3, (f.toFun t).val = t.val) → K.map f σ = σ := by
        intro f hf; have hfeq : f = monoId 2 := monoMap_ext hf; rw [hfeq, K.map_id]
      exact h1 _ (fun t => by
        rcases t with ⟨tv, ht⟩
        have htv : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
        rcases htv with rfl | rfl | rfl <;> rfl)
    rw [hjm] at hn
    have h0 : τ.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
    have h1 : τ.toFun ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
    have h2 : τ.toFun ⟨2, by decide⟩ = ⟨2, by decide⟩ := rfl
    rw [h0, h1, h2] at hn
    have hα := congrArg (fun φ : SSetHom K kz2SSet =>
      (φ.onSimplex 2 σ).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) α.2
    rw [← hn]
    exact hα
  have hface_mid : ∀ (p q : Fin 3) (hpq : p.val < q.val),
      (α.1.onSimplex 3 big).val ⟨p.val, by omega⟩ ⟨q.val, by omega⟩ ⟨3, by omega⟩ =
        sliceEdgeVal α (K.map (edgeMap p q hpq) σ) := by
    intro p q hpq
    let τ : MonoMap 2 3 := tripleMap ⟨p.val, by omega⟩ ⟨q.val, by omega⟩ ⟨3, by decide⟩
      (by dsimp only; exact hpq) (by dsimp only; omega)
    have hn := congrArg (fun s : KZ2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
      (α.1.natural τ big)
    dsimp only [kz2SSet, kz2Map] at hn
    have hjm : (ssetJoin K (stdSimplex 0)).map τ big =
        JoinSimplex.mid 1 0 rfl (K.map (edgeMap p q hpq) σ) (ptSimplex 0) := by
      dsimp only [ssetJoin, joinMap, big]
      have hcut : cutCount τ 2 = 2 := (cutCount_triple_lt _ _ _ _ _ 2).2.1 (by dsimp only; omega) (by dsimp only; omega)
      rw [dif_neg (by omega), dif_neg (by omega)]
      have hmid_gen : ∀ (i' j' : Nat) (hij' : i' + j' + 1 = 2)
          (fL : MonoMap i' 2) (fR : MonoMap j' 0),
          i' = 1 → j' = 0 →
          (∀ t : Fin (i' + 1), (fL.toFun t).val = ((edgeMap p q hpq).toFun ⟨t.val, by omega⟩).val) →
          JoinSimplex.mid i' j' hij' (K.map fL σ) (ptSSet.map fR (ptSimplex 0)) =
            JoinSimplex.mid 1 0 rfl (K.map (edgeMap p q hpq) σ) (ptSimplex 0) := by
        intro i' j' hij' fL fR hi' hj' hfL
        cases hi'; cases hj'
        rw [monoMap_ext hfL, ptSimplex_eq (ptSSet.map fR (ptSimplex 0))]
      apply hmid_gen _ _ _ _ _ (by omega) (by omega)
      intro t
      rcases t with ⟨tv, ht⟩
      have htv : tv = 0 ∨ tv = 1 := by omega
      rcases htv with rfl | rfl <;> rfl
    rw [hjm] at hn
    exact hn.symm
  rw [hface_inl,
      hface_mid ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
      hface_mid ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
      hface_mid ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)] at hc
  simpa [xor] using hc

/-- `theta.onSimplex 0` is injective for `P = Delta^1 x (Delta^0)^triangleright`, `X = K(Z/2, 2)`,
`S = Delta^0`, `h = 0`. -/
private theorem theta_zero_injective :
    let P := ssetProd (stdSimplex 1) (rightCone ptSSet)
    let B := cylBoundarySub 1 ptSSet
    let h := kz2ConstZero P
    let θ := sliceRelMap B kz2ToPt h
    ∀ (α₁ α₂ : (sliceSSet h).simplex 0),
      θ.onSimplex 0 α₁ = θ.onSimplex 0 α₂ → α₁ = α₂ := by
  intro P B h θ α₁ α₂ hθ
  have hB : (slicePre B.incl h).onSimplex 0 α₁ = (slicePre B.incl h).onSimplex 0 α₂ :=
    congrArg (fun p => p.1.1) hθ
  have hagree_B : ∀ (e : P.simplex 1), B.mem e → sliceEdgeVal α₁ e = sliceEdgeVal α₂ e := by
    intro e he
    have h1 := congrArg (fun s : (sliceSSet (ssetComp B.incl h)).simplex 0 =>
      (s.1.onSimplex 2 (JoinSimplex.mid 1 0 rfl ⟨e, he⟩ (ptSimplex 0))).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hB
    exact h1
  apply slice_kz2_ext
  intro e
  by_cases heB : B.mem e
  · exact hagree_B e heB
  · -- Any 1-simplex `e` of `P` not in `B` must be the diagonal `((0, y) -> (1, infty))`
    have hσ : e.1 = monoId 1 := by
      apply monoMap_ext
      intro t
      have h0 : (e.1.toFun ⟨0, by omega⟩).val = 0 := Decidable.byContradiction fun hne => by
        apply heB; right
        refine ⟨⟨0, by omega⟩, fun s hs => ?_⟩
        have hm := e.1.monotone (show (⟨0, by decide⟩ : Fin 2).val ≤ s.val from Nat.zero_le s.val)
        have hs' : (e.1.toFun s).val = 0 := congrArg Fin.val hs; omega
      have h1 : (e.1.toFun ⟨1, by omega⟩).val = 1 := Decidable.byContradiction fun hne => by
        apply heB; right
        refine ⟨⟨1, by omega⟩, fun s hs => ?_⟩
        have hm := e.1.monotone (show s.val ≤ (⟨1, by decide⟩ : Fin 2).val from Nat.le_of_lt_succ s.isLt)
        have hs' : (e.1.toFun s).val = 1 := congrArg Fin.val hs; have := (e.1.toFun ⟨1, by decide⟩).isLt; omega
      rcases t with ⟨tv, ht⟩
      have htv : tv = 0 ∨ tv = 1 := by omega
      rcases htv with rfl | rfl
      · exact h0
      · exact h1
    cases hc : e.2 with
    | inl y => exact False.elim (heB (Or.inl ⟨y, hc⟩))
    | inr z =>
      -- `e = ((0, infty) -> (1, infty))` is the `d₀`-face of `tau0 = ((0, y), (0, infty), (1, infty))`?
      -- Wait: `e = ((0, infty) -> (1, infty))` is NOT in `B` either!
      -- Wait: check `e_T = ((0, infty) -> (1, infty))`: it IS the `d₀`-face of `tau0` whose other two faces
      -- are `((0, y) -> (0, infty)) ∈ B` and `((0, y) -> (1, infty))`!
      -- Both `e_T` and `e_diag` are determined from `B` via `tau1` (gives `e_diag`) and `tau0` (gives `e_T`)!
      let tau0 : P.simplex 2 :=
        ({ toFun := fun t => if t.val = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
           monotone := by intro p q hpq; split <;> split <;> dsimp only <;> omega },
         JoinSimplex.mid 0 1 rfl (ptSimplex 0) (ptSimplex 1))
      have hd0_tau1_B : B.mem (P.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) := by
        right
        refine ⟨⟨0, by decide⟩, fun t ht => ?_⟩
        rcases t with ⟨tv, htv⟩
        have hv := congrArg Fin.val ht
        have hcases : tv = 0 ∨ tv = 1 := by omega
        rcases hcases with rfl | rfl <;>
          simp [P, ssetProd, stdSimplex, monoComp, tau1, tau1Left, edgeMap] at hv
      have hd2_tau1_B : B.mem (P.map (edgeMap ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tau1) := by
        left
        refine ⟨ptSimplex 1, ?_⟩
        rfl
      have hd2_tau0_B : B.mem (P.map (edgeMap ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tau0) := by
        right
        refine ⟨⟨1, by decide⟩, fun t ht => ?_⟩
        rcases t with ⟨tv, htv⟩
        have hv := congrArg Fin.val ht
        have hcases : tv = 0 ∨ tv = 1 := by omega
        rcases hcases with rfl | rfl <;>
          simp [P, ssetProd, stdSimplex, monoComp, tau0, edgeMap] at hv
      have hdiag_eq : P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1 =
          P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau0 := by
        apply Prod.ext
        · apply monoMap_ext
          intro t
          rcases t with ⟨tv, ht⟩
          have htv : tv = 0 ∨ tv = 1 := by omega
          rcases htv with rfl | rfl <;> rfl
        · rfl
      have hdiag : sliceEdgeVal α₁ (P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) =
          sliceEdgeVal α₂ (P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) := by
        have hc1 := sliceEdgeVal_cocycle α₁ tau1
        have hc2 := sliceEdgeVal_cocycle α₂ tau1
        rw [hagree_B _ hd0_tau1_B, hagree_B _ hd2_tau1_B] at hc1
        generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) = b0 at hc1 hc2
        generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tau1) = b2 at hc1 hc2
        generalize sliceEdgeVal α₁ (P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) = x1 at hc1 ⊢
        generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) = x2 at hc2 ⊢
        cases b0 <;> cases b2 <;> cases x1 <;> cases x2 <;> simp_all
      have he_eq : e = P.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tau0 := by
        apply Prod.ext
        · rw [hσ]
          apply monoMap_ext
          intro t
          rcases t with ⟨tv, ht⟩
          have htv : tv = 0 ∨ tv = 1 := by omega
          rcases htv with rfl | rfl <;> rfl
        · rw [hc, ptSimplex_eq z]
          rfl
      rw [he_eq]
      have hc1 := sliceEdgeVal_cocycle α₁ tau0
      have hc2 := sliceEdgeVal_cocycle α₂ tau0
      rw [← hdiag_eq] at hc1 hc2
      rw [hdiag, hagree_B _ hd2_tau0_B] at hc1
      generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) = b1 at hc1 hc2
      generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tau0) = b2 at hc1 hc2
      generalize sliceEdgeVal α₁ (P.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tau0) = x1 at hc1 ⊢
      generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tau0) = x2 at hc2 ⊢
      cases b1 <;> cases b2 <;> cases x1 <;> cases x2 <;> simp_all
    | mid i j hij y z =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      have hd0_tau1_B : B.mem (P.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) := by
        right
        refine ⟨⟨0, by decide⟩, fun t ht => ?_⟩
        rcases t with ⟨tv, htv⟩
        have hv := congrArg Fin.val ht
        have hcases : tv = 0 ∨ tv = 1 := by omega
        rcases hcases with rfl | rfl <;>
          simp [P, ssetProd, stdSimplex, monoComp, tau1, tau1Left, edgeMap] at hv
      have hd2_tau1_B : B.mem (P.map (edgeMap ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tau1) := by
        left
        refine ⟨ptSimplex 1, ?_⟩
        rfl
      have he_eq : e = P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1 := by
        apply Prod.ext
        · rw [hσ]
          apply monoMap_ext
          intro t
          rcases t with ⟨tv, ht⟩
          have htv : tv = 0 ∨ tv = 1 := by omega
          rcases htv with rfl | rfl <;> rfl
        · rw [hc, ptSimplex_eq y, ptSimplex_eq z]
          rfl
      rw [he_eq]
      have hc1 := sliceEdgeVal_cocycle α₁ tau1
      have hc2 := sliceEdgeVal_cocycle α₂ tau1
      rw [hagree_B _ hd0_tau1_B, hagree_B _ hd2_tau1_B] at hc1
      generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) = b0 at hc1 hc2
      generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tau1) = b2 at hc1 hc2
      generalize sliceEdgeVal α₁ (P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) = x1 at hc1 ⊢
      generalize sliceEdgeVal α₂ (P.map (edgeMap ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tau1) = x2 at hc2 ⊢
      cases b0 <;> cases b2 <;> cases x1 <;> cases x2 <;> simp_all

/-- Non-trivial 1-cocycle shift on `A * Delta^0` taking value `true` on `((0, infty) -> (1, infty))`
and vanishing on `(A cap B) * Delta^0` and on `A`. -/
private def shiftSliceA :
    SSetHom (ssetJoin (joinInProdSub 1 ptSSet).toSSet (stdSimplex 0)) kz2SSet where
  onSimplex := fun k x => match x with
    | .inl _ => kz2Zero k
    | .inr _ => kz2Zero k
    | .mid i _ hij a _ =>
      { val := fun p q r =>
          if h : p.val < q.val ∧ q.val ≤ i ∧ i < r.val then
            decide ((a.1.1.toFun ⟨p.val, by omega⟩).val = 0 ∧
                    (a.1.1.toFun ⟨q.val, by omega⟩).val = 1)
          else false
        deg := fun p q r h => by
          rw [dif_neg]
          intro ⟨hpq, hqi, hir⟩
          exact h ⟨hpq, Nat.lt_of_le_of_lt hqi hir⟩
        cocycle := fun p q r s hpq hqr hrs => by
          by_cases hsi : s.val ≤ i
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; rfl
          · by_cases hri : r.val ≤ i
            · rw [dif_pos ⟨hqr, hri, by omega⟩, dif_pos ⟨Nat.lt_trans hpq hqr, hri, by omega⟩,
                  dif_pos ⟨hpq, by omega, by omega⟩, dif_neg (by omega)]
              have hp_le := a.1.1.monotone
                (show (⟨p.val, by omega⟩ : Fin (i + 1)).val ≤ (⟨q.val, by omega⟩ : Fin (i + 1)).val from Nat.le_of_lt hpq)
              have hq_le := a.1.1.monotone
                (show (⟨q.val, by omega⟩ : Fin (i + 1)).val ≤ (⟨r.val, by omega⟩ : Fin (i + 1)).val from Nat.le_of_lt hqr)
              have hp2 := (a.1.1.toFun ⟨p.val, by omega⟩).isLt
              have hq2 := (a.1.1.toFun ⟨q.val, by omega⟩).isLt
              have hr2 := (a.1.1.toFun ⟨r.val, by omega⟩).isLt
              generalize (a.1.1.toFun ⟨p.val, by omega⟩).val = vp at hp_le hp2 ⊢
              generalize (a.1.1.toFun ⟨q.val, by omega⟩).val = vq at hp_le hq_le hq2 ⊢
              generalize (a.1.1.toFun ⟨r.val, by omega⟩).val = vr at hq_le hr2 ⊢
              match vp, vq, vr with
              | 0, 0, 0 => rfl
              | 0, 0, 1 => rfl
              | 0, 1, 1 => rfl
              | 1, 1, 1 => rfl
            · by_cases hqi : q.val ≤ i
              · rw [dif_neg (by omega), dif_neg (by omega),
                    dif_pos ⟨hpq, hqi, by omega⟩, dif_pos ⟨hpq, hqi, by omega⟩]
                cases decide ((a.1.1.toFun ⟨p.val, by omega⟩).val = 0 ∧
                              (a.1.1.toFun ⟨q.val, by omega⟩).val = 1) <;> rfl
              · rw [dif_neg (by omega), dif_neg (by omega),
                    dif_neg (by omega), dif_neg (by omega)]; rfl }
  natural := fun {m k} φ x => by
    cases x with
    | inl _ => rfl
    | inr _ => rfl
    | mid i j hij a b =>
      apply kz2Simplex_ext
      intro p q r hpq hqr
      dsimp only [ssetJoin, joinMap, kz2SSet, kz2Map]
      have hcut_iff : ∀ t : Fin (m + 1), t.val < cutCount φ i ↔ (φ.toFun t).val ≤ i := by
        intro t
        have hgo_le : ∀ s : Nat, cutCountGo φ i s ≤ s := by
          intro s; induction s with
          | zero => exact Nat.le_refl 0
          | succ s ih =>
            dsimp only [cutCountGo]
            split
            · split <;> omega
            · omega
        have hiff : ∀ s : Nat, s ≤ m + 1 →
            ∀ u : Fin (m + 1), u.val < s → (u.val < cutCountGo φ i s ↔ (φ.toFun u).val ≤ i) := by
          intro s; induction s with
          | zero => intro _ u hu; exact False.elim (Nat.not_lt_zero u.val hu)
          | succ s ih =>
            intro hs u hu
            have hsm : s < m + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hs
            have hsl : s ≤ m + 1 := Nat.le_of_lt hsm
            dsimp only [cutCountGo]; rw [dif_pos hsm]
            by_cases hfi : (φ.toFun ⟨s, hsm⟩).val ≤ i
            · rw [if_pos hfi]
              have hgo : cutCountGo φ i s = s := by
                clear ih
                suffices ∀ r' : Nat, r' ≤ s → cutCountGo φ i r' = r' from this s (Nat.le_refl s)
                intro r' hr'; induction r' with
                | zero => rfl
                | succ r' ihr =>
                  have hrm : r' < m + 1 := by omega
                  dsimp only [cutCountGo]
                  rw [dif_pos hrm,
                      if_pos (Nat.le_trans (φ.monotone (show (⟨r', hrm⟩ : Fin (m + 1)).val ≤ (⟨s, hsm⟩ : Fin (m + 1)).val by dsimp only; omega)) hfi),
                      ihr (Nat.le_of_succ_le hr')]
                  omega
              rw [hgo]
              exact ⟨fun _ => Nat.le_trans (φ.monotone (Nat.le_of_lt_succ hu)) hfi, fun _ => by omega⟩
            · rw [if_neg hfi]; simp only [Nat.zero_add]
              by_cases hus : u.val < s
              · exact ih hsl u hus
              · have hueq : u = ⟨s, hsm⟩ := Fin.ext (by dsimp only; omega)
                subst hueq
                exact ⟨fun hlt => False.elim (Nat.not_lt_of_ge (hgo_le s) hlt),
                       fun hle => False.elim (hfi hle)⟩
        exact hiff (m + 1) (Nat.le_refl _) t t.isLt
      by_cases h0 : cutCount φ i = 0
      · rw [dif_pos h0]
        dsimp only [kz2Zero]
        rw [dif_neg]
        intro ⟨_, hqi, _⟩
        have hlt := (hcut_iff q).mpr hqi
        omega
      · rw [dif_neg h0]
        by_cases hm : cutCount φ i = m + 1
        · rw [dif_pos hm]
          dsimp only [kz2Zero]
          rw [dif_neg]
          intro ⟨_, _, hir⟩
          have hle := (hcut_iff r).mp (by rw [hm]; exact r.isLt)
          omega
        · rw [dif_neg hm]
          dsimp only
          have hq_iff := hcut_iff q
          have hr_iff := hcut_iff r
          by_cases hcond : q.val ≤ cutCount φ i - 1 ∧ cutCount φ i - 1 < r.val
          · have hqi : (φ.toFun q).val ≤ i := hq_iff.mp (by omega)
            have hir : i < (φ.toFun r).val := Nat.lt_of_not_ge (fun h => by have := hr_iff.mpr h; omega)
            have hfp_le := φ.monotone (Nat.le_of_lt hpq)
            by_cases hfp_eq : (φ.toFun p).val = (φ.toFun q).val
            · rw [dif_pos ⟨hpq, hcond.1, hcond.2⟩, dif_neg (by omega)]
              change decide ((a.1.1.toFun ⟨(φ.toFun p).val, _⟩).val = 0 ∧
                             (a.1.1.toFun ⟨(φ.toFun q).val, _⟩).val = 1) = false
              have hfeq : (⟨(φ.toFun p).val, by omega⟩ : Fin (i + 1)) =
                  ⟨(φ.toFun q).val, by omega⟩ := Fin.ext hfp_eq
              rw [hfeq]
              generalize (a.1.1.toFun ⟨(φ.toFun q).val, by omega⟩).val = v
              cases v <;> rfl
            · rw [dif_pos ⟨hpq, hcond.1, hcond.2⟩, dif_pos ⟨by omega, hqi, hir⟩]
              rfl
          · rw [dif_neg (fun ⟨_, h1, h2⟩ => hcond ⟨h1, h2⟩)]
            rw [dif_neg]
            intro ⟨_, hqi, hir⟩
            have hqlt := hq_iff.mpr hqi
            have hrge : cutCount φ i ≤ r.val := Decidable.byContradiction fun h =>
              Nat.not_le_of_gt hir (hr_iff.mp (Nat.lt_of_not_ge h))
            exact hcond ⟨by omega, by omega⟩

private theorem theta'_fiber_ge2 :
    let P := ssetProd (stdSimplex 1) (rightCone ptSSet)
    let A := joinInProdSub 1 ptSSet
    let B := cylBoundarySub 1 ptSSet
    let h := kz2ConstZero P
    let θ' := sliceRelMap (A.restrict B) kz2ToPt (ssetComp A.incl h)
    ∀ (z₀ : (sliceSSet (ssetComp A.incl h)).simplex 0),
      ∃ z₁ : (sliceSSet (ssetComp A.incl h)).simplex 0,
        z₁ ≠ z₀ ∧ θ'.onSimplex 0 z₁ = θ'.onSimplex 0 z₀ := by
  intro P A B h θ' z₀
  let z₁Hom : SSetHom (ssetJoin A.toSSet (stdSimplex 0)) kz2SSet :=
    { onSimplex := fun k x => kz2Add (z₀.1.onSimplex k x) (shiftSliceA.onSimplex k x)
      natural := fun φ x => by
        rw [z₀.1.natural, shiftSliceA.natural]
        rfl }
  have hz₁_ext : ssetComp (joinInl A.toSSet (stdSimplex 0)) z₁Hom = ssetComp A.incl h := by
    apply ssetHom_ext
    intro k a
    have h0 := congrArg (fun φ : SSetHom A.toSSet kz2SSet => φ.onSimplex k a) z₀.2
    apply kz2Simplex_ext
    intro p q r hpq hqr
    change xor ((z₀.1.onSimplex k (JoinSimplex.inl a)).val p q r) false = _
    rw [Bool.xor_false]
    exact congrArg (fun s : KZ2Simplex k => s.val p q r) h0
  let z₁ : (sliceSSet (ssetComp A.incl h)).simplex 0 := ⟨z₁Hom, hz₁_ext⟩
  refine ⟨z₁, ?_, ?_⟩
  · intro heq
    -- Evaluate at `e_T = ((0, infty) -> (1, infty)) ∈ A`
    let eT : P.simplex 1 := (monoId 1, JoinSimplex.inr (ptSimplex 1))
    have heT_A : A.mem eT := by
      intro t ⟨y, hy⟩
      dsimp only [eT, rightCone, ssetJoin, joinMap] at hy
      cases hy
    let xT : (ssetJoin A.toSSet (stdSimplex 0)).simplex 2 :=
      JoinSimplex.mid 1 0 rfl ⟨eT, heT_A⟩ (ptSimplex 0)
    have hval := congrArg (fun s : (sliceSSet (ssetComp A.incl h)).simplex 0 =>
      (s.1.onSimplex 2 xT).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) heq
    change xor ((z₀.1.onSimplex 2 xT).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) true =
      (z₀.1.onSimplex 2 xT).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ at hval
    cases (z₀.1.onSimplex 2 xT).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ <;> simp at hval
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply ssetHom_ext
      intro k x
      apply kz2Simplex_ext
      intro p q r hpq hqr
      change xor ((z₀.1.onSimplex k _).val p q r) ((shiftSliceA.onSimplex k _).val p q r) =
        (z₀.1.onSimplex k _).val p q r
      have hsh : (shiftSliceA.onSimplex k (joinMapHom (A.restrict B).incl (ssetId (stdSimplex 0)) |>.onSimplex k x)).val p q r = false := by
        cases x with
        | inl _ => rfl
        | inr _ => rfl
        | mid i j hij a _ =>
          dsimp only [joinMapHom, SSetSub.incl, shiftSliceA]
          by_cases hc : p.val < q.val ∧ q.val ≤ i ∧ i < r.val
          · rw [dif_pos hc]
            have hnot : ¬ ((a.1.1.1.toFun ⟨p.val, by omega⟩).val = 0 ∧
                           (a.1.1.1.toFun ⟨q.val, by omega⟩).val = 1) := by
              intro ⟨hp0, hq1⟩
              rcases a.2 with ⟨y, hy⟩ | ⟨v, hv⟩
              · -- `a.1.1.2 = .inl y`, so vertex `q` lies in `Y`, contradicting `a.1.2 : A.mem`
                have hA := a.1.2 ⟨q.val, by omega⟩ ⟨ptSSet.map { toFun := fun _ => ⟨q.val, by omega⟩, monotone := fun _ => Nat.le_refl _ } y, by
                  dsimp only [rightCone, ssetJoin, joinMap]
                  rw [hy]⟩
                omega
              · have hv2 : v.val < 2 := v.isLt
                by_cases hv0 : v.val = 0
                · exact hv ⟨p.val, by omega⟩ (Fin.ext (by omega))
                · exact hv ⟨q.val, by omega⟩ (Fin.ext (by omega))
            exact decide_eq_false hnot
          · rw [dif_neg hc]
      rw [hsh, Bool.xor_false]
    · apply Subtype.ext
      exact ptSSet_hom_eq _ _

private theorem part2_disproof :
    ∃ (X S : SSet) (q : SSetHom X S)
      (h : SSetHom (ssetProd (stdSimplex 1) (rightCone ptSSet)) X),
      IsInnerFibration q ∧
      let A := joinInProdSub 1 ptSSet
      let B := cylBoundarySub 1 ptSSet
      let θ := sliceRelMap B q h
      let θ' := sliceRelMap (A.restrict B) q (ssetComp A.incl h)
      ∀ (u : SSetHom (sliceSSet h) (sliceSSet (ssetComp A.incl h)))
        (v : SSetHom
          (pullbackSSet (slicePost (ssetComp B.incl h) q) (slicePre B.incl (ssetComp h q)))
          (pullbackSSet
            (slicePost (ssetComp (A.restrict B).incl (ssetComp A.incl h)) q)
            (slicePre (A.restrict B).incl (ssetComp (ssetComp A.incl h) q)))),
        ¬ IsPullbackSquare θ θ' u v := by
  let P := ssetProd (stdSimplex 1) (rightCone ptSSet)
  refine ⟨kz2SSet, ptSSet, kz2ToPt, kz2ConstZero P, kz2ToPt_isInnerFibration, ?_⟩
  dsimp only
  intro u v hpb
  rcases hpb with ⟨hcomm, hbi⟩
  let w₀ : (sliceSSet (kz2ConstZero P)).simplex 0 :=
    ⟨kz2ConstZero (ssetJoin P (stdSimplex 0)), rfl⟩
  let y₀ := (sliceRelMap (cylBoundarySub 1 ptSSet) kz2ToPt (kz2ConstZero P)).onSimplex 0 w₀
  let z₀ := u.onSimplex 0 w₀
  have hcomm0 : v.onSimplex 0 y₀ =
      (sliceRelMap ((joinInProdSub 1 ptSSet).restrict (cylBoundarySub 1 ptSSet))
        kz2ToPt (ssetComp (joinInProdSub 1 ptSSet).incl (kz2ConstZero P))).onSimplex 0 z₀ :=
    congrArg (fun φ : SSetHom _ _ => φ.onSimplex 0 w₀) hcomm
  rcases theta'_fiber_ge2 z₀ with ⟨z₁, hz₁_ne, hz₁_eq⟩
  have hmatch : v.onSimplex 0 y₀ =
      (sliceRelMap ((joinInProdSub 1 ptSSet).restrict (cylBoundarySub 1 ptSSet))
        kz2ToPt (ssetComp (joinInProdSub 1 ptSSet).incl (kz2ConstZero P))).onSimplex 0 z₁ :=
    hcomm0.trans hz₁_eq.symm
  rcases (hbi 0).2 y₀ z₁ hmatch with ⟨w₁, hw₁y, hw₁z⟩
  have hw_eq : w₁ = w₀ := theta_zero_injective w₁ w₀ hw₁y
  rw [hw_eq] at hw₁z
  exact hz₁_ne hw₁z.symm

/-! ### 4. Part 3: Exact Pushout Criterion (Affirmative Converse) -/

private theorem part3_pushout_criterion
    (P X S : SSet) (A B : SSetSub P) (q : SSetHom X S) (h : SSetHom P X)
    (hcov : ∀ (k : Nat) (x : P.simplex k), A.mem x ∨ B.mem x) :
    IsPullbackSquare
      (sliceRelMap B q h)
      (sliceRelMap (A.restrict B) q (ssetComp A.incl h))
      (slicePre A.incl h)
      (sliceRelBaseMap A B q h) := by
  constructor
  · -- Commutativity of the square
    apply ssetHom_ext
    intro k α
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply ssetHom_ext
      intro n x
      cases x <;> rfl
    · apply Subtype.ext
      apply ssetHom_ext
      intro n x
      cases x <;> rfl
  · intro k
    constructor
    · -- Injectivity at level `k`
      intro w₁ w₂ hθ hu
      have hB : (slicePre B.incl h).onSimplex k w₁ = (slicePre B.incl h).onSimplex k w₂ :=
        congrArg (fun p => p.1.1) hθ
      apply Subtype.ext
      apply ssetHom_ext
      intro n x
      cases x with
      | inl p =>
        have h1 := congrArg (fun φ : SSetHom P X => φ.onSimplex n p) w₁.2
        have h2 := congrArg (fun φ : SSetHom P X => φ.onSimplex n p) w₂.2
        exact h1.trans h2.symm
      | inr σ =>
        exact congrArg (fun s : (sliceSSet (ssetComp A.incl h)).simplex k =>
          s.1.onSimplex n (JoinSimplex.inr σ)) hu
      | mid i j hij p σ =>
        rcases hcov i p with hpA | hpB
        · exact congrArg (fun s : (sliceSSet (ssetComp A.incl h)).simplex k =>
            s.1.onSimplex n (JoinSimplex.mid i j hij ⟨p, hpA⟩ σ)) hu
        · exact congrArg (fun s : (sliceSSet (ssetComp B.incl h)).simplex k =>
            s.1.onSimplex n (JoinSimplex.mid i j hij ⟨p, hpB⟩ σ)) hB
    · -- Surjectivity at level `k`
      intro y z hyz
      let αB := y.1.1
      let βP := y.1.2
      have hAB_eq : (slicePre (A.restrictToRight B) (ssetComp B.incl h)).onSimplex k αB =
          (slicePre (A.restrict B).incl (ssetComp A.incl h)).onSimplex k z :=
        congrArg (fun p => p.1.1) hyz
      have hqA_eq : (slicePre A.incl (ssetComp h q)).onSimplex k βP =
          (slicePost (ssetComp A.incl h) q).onSimplex k z :=
        congrArg (fun p => p.1.2) hyz
      have hqB_eq : (slicePost (ssetComp B.incl h) q).onSimplex k αB =
          (slicePre B.incl (ssetComp h q)).onSimplex k βP := y.2
      -- Agreement of `z` and `αB` on `A ∩ B` and on `.inr σ`
      have hmid_AB : ∀ {n i j : Nat} (hij : i + j + 1 = n) (p : P.simplex i)
          (hpA : A.mem p) (hpB : B.mem p) (σ : (stdSimplex k).simplex j),
          z.1.onSimplex n (JoinSimplex.mid i j hij ⟨p, hpA⟩ σ) =
          αB.1.onSimplex n (JoinSimplex.mid i j hij ⟨p, hpB⟩ σ) := by
        intro n i j hij p hpA hpB σ
        have h1 := congrArg (fun s : (sliceSSet (ssetComp (A.restrict B).incl (ssetComp A.incl h))).simplex k =>
          s.1.onSimplex n (JoinSimplex.mid i j hij ⟨⟨p, hpA⟩, hpB⟩ σ)) hAB_eq
        exact h1.symm
      have hinr_AB : ∀ {n : Nat} (σ : (stdSimplex k).simplex n),
          z.1.onSimplex n (JoinSimplex.inr σ) = αB.1.onSimplex n (JoinSimplex.inr σ) := by
        intro n σ
        have h1 := congrArg (fun s : (sliceSSet (ssetComp (A.restrict B).incl (ssetComp A.incl h))).simplex k =>
          s.1.onSimplex n (JoinSimplex.inr σ)) hAB_eq
        exact h1.symm
      -- Piecewise glued function `wFun` on `P * Delta^k`
      let wFun : ∀ n : Nat, (ssetJoin P (stdSimplex k)).simplex n → X.simplex n :=
        fun n x => match x with
          | .inl p => h.onSimplex n p
          | .inr σ => z.1.onSimplex n (.inr σ)
          | .mid i j hij p σ =>
            @dite _ (A.mem p) (Classical.propDecidable _)
              (fun hpA => z.1.onSimplex n (.mid i j hij ⟨p, hpA⟩ σ))
              (fun hpA => αB.1.onSimplex n (.mid i j hij ⟨p, (hcov i p).resolve_left hpA⟩ σ))
      have hw_on_A : ∀ (n : Nat) (x : (ssetJoin A.toSSet (stdSimplex k)).simplex n),
          wFun n ((joinMapHom A.incl (ssetId (stdSimplex k))).onSimplex n x) = z.1.onSimplex n x := by
        intro n x
        cases x with
        | inl a =>
          exact (congrArg (fun φ : SSetHom A.toSSet X => φ.onSimplex n a) z.2).symm
        | inr σ => rfl
        | mid i j hij a σ =>
          dsimp only [joinMapHom, SSetSub.incl, ssetId, wFun]
          rw [dif_pos a.2]
          cases a; rfl
      have hw_on_B : ∀ (n : Nat) (x : (ssetJoin B.toSSet (stdSimplex k)).simplex n),
          wFun n ((joinMapHom B.incl (ssetId (stdSimplex k))).onSimplex n x) = αB.1.onSimplex n x := by
        intro n x
        cases x with
        | inl b =>
          exact (congrArg (fun φ : SSetHom B.toSSet X => φ.onSimplex n b) αB.2).symm
        | inr σ => exact hinr_AB σ
        | mid i j hij b σ =>
          dsimp only [joinMapHom, SSetSub.incl, ssetId, wFun]
          by_cases hpA : A.mem b.1
          · rw [dif_pos hpA]
            exact hmid_AB hij b.1 hpA b.2 σ
          · rw [dif_neg hpA]
            cases b; rfl
      let wHom : SSetHom (ssetJoin P (stdSimplex k)) X :=
        { onSimplex := wFun
          natural := fun {m n} φ x => by
            cases x with
            | inl p => exact h.natural φ p
            | inr σ => exact z.1.natural φ (JoinSimplex.inr σ)
            | mid i j hij p σ =>
              rcases hcov i p with hpA | hpB
              · let xA : (ssetJoin A.toSSet (stdSimplex k)).simplex n :=
                  JoinSimplex.mid i j hij ⟨p, hpA⟩ σ
                have hfac : JoinSimplex.mid i j hij p σ =
                    (joinMapHom A.incl (ssetId (stdSimplex k))).onSimplex n xA := rfl
                rw [hfac, ← (joinMapHom A.incl (ssetId (stdSimplex k))).natural φ xA,
                    hw_on_A m _, hw_on_A n xA, z.1.natural φ xA]
              · let xB : (ssetJoin B.toSSet (stdSimplex k)).simplex n :=
                  JoinSimplex.mid i j hij ⟨p, hpB⟩ σ
                have hfac : JoinSimplex.mid i j hij p σ =
                    (joinMapHom B.incl (ssetId (stdSimplex k))).onSimplex n xB := rfl
                rw [hfac, ← (joinMapHom B.incl (ssetId (stdSimplex k))).natural φ xB,
                    hw_on_B m _, hw_on_B n xB, αB.1.natural φ xB] }
      let w : (sliceSSet h).simplex k := ⟨wHom, rfl⟩
      refine ⟨w, ?_, ?_⟩
      · apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          apply ssetHom_ext
          intro n x
          exact hw_on_B n x
        · apply Subtype.ext
          apply ssetHom_ext
          intro n x
          cases x with
          | inl p =>
            exact (congrArg (fun φ : SSetHom P S => φ.onSimplex n p) βP.2).symm
          | inr σ =>
            have h1 := congrArg (fun s : (sliceSSet (ssetComp (ssetComp A.incl h) q)).simplex k =>
              s.1.onSimplex n (JoinSimplex.inr σ)) hqA_eq
            exact h1.symm
          | mid i j hij p σ =>
            rcases hcov i p with hpA | hpB
            · change q.onSimplex n (wFun n ((joinMapHom A.incl (ssetId (stdSimplex k))).onSimplex n
                (JoinSimplex.mid i j hij ⟨p, hpA⟩ σ))) = _
              rw [hw_on_A n (JoinSimplex.mid i j hij ⟨p, hpA⟩ σ)]
              have h1 := congrArg (fun s : (sliceSSet (ssetComp (ssetComp A.incl h) q)).simplex k =>
                s.1.onSimplex n (JoinSimplex.mid i j hij ⟨p, hpA⟩ σ)) hqA_eq
              exact h1.symm
            · change q.onSimplex n (wFun n ((joinMapHom B.incl (ssetId (stdSimplex k))).onSimplex n
                (JoinSimplex.mid i j hij ⟨p, hpB⟩ σ))) = _
              rw [hw_on_B n (JoinSimplex.mid i j hij ⟨p, hpB⟩ σ)]
              have h1 := congrArg (fun s : (sliceSSet (ssetComp (ssetComp B.incl h) q)).simplex k =>
                s.1.onSimplex n (JoinSimplex.mid i j hij ⟨p, hpB⟩ σ)) hqB_eq
              exact h1
      · apply Subtype.ext
        apply ssetHom_ext
        intro n x
        exact hw_on_A n x

end OMA.P_mo_441030

theorem OMA.solution : type_of% @OMA.S_mo_441030.main :=
  ⟨⟨OMA.P_mo_441030.tau1, OMA.P_mo_441030.tau1_not_mem_A, OMA.P_mo_441030.tau1_not_mem_B⟩,
   OMA.P_mo_441030.part2_disproof,
   OMA.P_mo_441030.part3_pushout_criterion⟩
