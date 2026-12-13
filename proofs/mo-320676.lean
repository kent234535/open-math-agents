import OMAStatements.S_mo_320676

namespace OMA.P_mo_320676

open OMA.S_mo_320676

/-! ### 1. Basic `finSumInt` and `dot` bilinearity lemmas -/

private theorem finSumInt_zero (k : Nat) : finSumInt (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih]
    rfl

private theorem finSumInt_const (k : Nat) (a : Int) :
    finSumInt (fun _ : Fin k => a) = Int.ofNat k * a := by
  induction k with
  | zero =>
    dsimp [finSumInt]
    exact (Int.zero_mul a).symm
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih]
    change Int.ofNat k * a + a = (Int.ofNat k + 1) * a
    rw [Int.add_mul, Int.one_mul]

private theorem finSumInt_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem finSumInt_add {k : Nat} (f g : Fin k → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Int.add_assoc, Int.add_assoc]
    apply congrArg (Int.add (finSumInt (fun i => f i.castSucc)))
    rw [← Int.add_assoc, Int.add_comm (finSumInt (fun i => g i.castSucc)) (f (Fin.last k)),
        Int.add_assoc]

private theorem finSumInt_sub {k : Nat} (f g : Fin k → Int) :
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc, Int.add_assoc]
    apply congrArg (Int.add (finSumInt (fun i => f i.castSucc)))
    rw [← Int.add_assoc, Int.add_comm (-finSumInt (fun i => g i.castSucc)) (f (Fin.last k)),
        Int.add_assoc]

private theorem finSumInt_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction k with
  | zero =>
    dsimp [finSumInt]
    exact (Int.mul_zero c).symm
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem finSumInt_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction k with
  | zero =>
    dsimp [finSumInt]
    exact (Int.zero_mul c).symm
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem finSumInt_comm {k l : Nat} (F : Fin k → Fin l → Int) :
    finSumInt (fun i => finSumInt (fun j => F i j)) =
      finSumInt (fun j => finSumInt (fun i => F i j)) := by
  induction k with
  | zero =>
    dsimp [finSumInt]
    exact (finSumInt_zero l).symm
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i j => F i.castSucc j)]
    exact (finSumInt_add (fun j => finSumInt (fun i => F i.castSucc j))
      (fun j => F (Fin.last k) j)).symm

private theorem finSumInt_single {k : Nat} (i : Fin k) (v : Int) :
    finSumInt (fun j : Fin k => if j = i then v else 0) = v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    dsimp [finSumInt]
    refine Fin.lastCases ?_ ?_ i
    · have h0 : finSumInt (fun j : Fin k => if j.castSucc = Fin.last k then v else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero k
        · intro j
          have hne : j.castSucc ≠ Fin.last k := Fin.ne_of_lt j.isLt
          rw [if_neg hne]
      rw [h0, if_pos rfl, Int.zero_add]
    · intro i0
      have hne : Fin.last k ≠ i0.castSucc := (Fin.ne_of_lt i0.isLt).symm
      rw [if_neg hne, Int.add_zero]
      have hcongr :
          finSumInt (fun j : Fin k => if j.castSucc = i0.castSucc then v else 0) =
            finSumInt (fun j : Fin k => if j = i0 then v else 0) := by
        apply finSumInt_congr
        intro j
        by_cases hj : j = i0
        · rw [if_pos hj, if_pos (congrArg Fin.castSucc hj)]
        · rw [if_neg hj, if_neg (fun h => hj (Fin.castSucc_inj.mp h))]
      rw [hcongr, ih i0]

private theorem finSumInt_single_symm {k : Nat} (i : Fin k) (v : Int) :
    finSumInt (fun j : Fin k => if i = j then v else 0) = v := by
  have hc :
      finSumInt (fun j : Fin k => if i = j then v else 0) =
        finSumInt (fun j : Fin k => if j = i then v else 0) := by
    apply finSumInt_congr
    intro j
    by_cases h : j = i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  rw [hc]
  exact finSumInt_single i v

private theorem dot_add_left {n : Nat} (u1 u2 v : Fin n → Int) :
    dot (vecAdd u1 u2) v = dot u1 v + dot u2 v := by
  dsimp [dot, vecAdd]
  rw [← finSumInt_add]
  apply finSumInt_congr
  intro t
  exact Int.add_mul (u1 t) (u2 t) (v t)

private theorem dot_sub_left {n : Nat} (u1 u2 v : Fin n → Int) :
    dot (vecSub u1 u2) v = dot u1 v - dot u2 v := by
  dsimp [dot, vecSub]
  rw [← finSumInt_sub]
  apply finSumInt_congr
  intro t
  exact Int.sub_mul (u1 t) (u2 t) (v t)

private theorem dot_scale_left {n : Nat} (s : Int) (u v : Fin n → Int) :
    dot (vecScale s u) v = s * dot u v := by
  dsimp [dot, vecScale]
  rw [← finSumInt_mul_left]
  apply finSumInt_congr
  intro t
  exact Int.mul_assoc s (u t) (v t)

private theorem dot_add_right {n : Nat} (u v1 v2 : Fin n → Int) :
    dot u (vecAdd v1 v2) = dot u v1 + dot u v2 := by
  dsimp [dot, vecAdd]
  rw [← finSumInt_add]
  apply finSumInt_congr
  intro t
  exact Int.mul_add (u t) (v1 t) (v2 t)

private theorem dot_sub_right {n : Nat} (u v1 v2 : Fin n → Int) :
    dot u (vecSub v1 v2) = dot u v1 - dot u v2 := by
  dsimp [dot, vecSub]
  rw [← finSumInt_sub]
  apply finSumInt_congr
  intro t
  exact Int.mul_sub (u t) (v1 t) (v2 t)

private theorem dot_scale_right {n : Nat} (s : Int) (u v : Fin n → Int) :
    dot u (vecScale s v) = s * dot u v := by
  dsimp [dot, vecScale]
  rw [← finSumInt_mul_left]
  apply finSumInt_congr
  intro t
  rw [← Int.mul_assoc, Int.mul_comm (u t) s, Int.mul_assoc]

private theorem dot_linComb_left {k n : Nat} (u : Fin k → (Fin n → Int)) (c : Fin k → Int)
    (v : Fin n → Int) :
    dot (linComb u c) v = finSumInt (fun i => c i * dot (u i) v) := by
  dsimp [dot, linComb]
  calc
    finSumInt (fun t => finSumInt (fun i => c i * u i t) * v t)
        = finSumInt (fun t => finSumInt (fun i => (c i * u i t) * v t)) := by
          apply finSumInt_congr
          intro t
          exact (finSumInt_mul_right (fun i => c i * u i t) (v t)).symm
    _ = finSumInt (fun i => finSumInt (fun t => (c i * u i t) * v t)) := finSumInt_comm _
    _ = finSumInt (fun i => finSumInt (fun t => c i * (u i t * v t))) := by
          apply finSumInt_congr
          intro i
          apply finSumInt_congr
          intro t
          exact Int.mul_assoc (c i) (u i t) (v t)
    _ = finSumInt (fun i => c i * finSumInt (fun t => u i t * v t)) := by
          apply finSumInt_congr
          intro i
          exact finSumInt_mul_left (c i) (fun t => u i t * v t)

private theorem dot_linComb_right {k n : Nat} (u : Fin n → Int) (v : Fin k → (Fin n → Int))
    (c : Fin k → Int) :
    dot u (linComb v c) = finSumInt (fun j => c j * dot u (v j)) := by
  dsimp [dot, linComb]
  calc
    finSumInt (fun t => u t * finSumInt (fun j => c j * v j t))
        = finSumInt (fun t => finSumInt (fun j => u t * (c j * v j t))) := by
          apply finSumInt_congr
          intro t
          exact (finSumInt_mul_left (u t) (fun j => c j * v j t)).symm
    _ = finSumInt (fun j => finSumInt (fun t => u t * (c j * v j t))) := finSumInt_comm _
    _ = finSumInt (fun j => finSumInt (fun t => c j * (u t * v j t))) := by
          apply finSumInt_congr
          intro j
          apply finSumInt_congr
          intro t
          rw [← Int.mul_assoc, Int.mul_comm (u t) (c j), Int.mul_assoc]
    _ = finSumInt (fun j => c j * finSumInt (fun t => u t * v j t)) := by
          apply finSumInt_congr
          intro j
          exact finSumInt_mul_left (c j) (fun t => u t * v j t)

private theorem dot_stdBasis_left {k : Nat} (i : Fin k) (v : Fin k → Int) :
    dot (stdBasis i) v = v i := by
  dsimp [dot, stdBasis]
  have hc :
      finSumInt (fun j => (if j = i then (1 : Int) else 0) * v j) =
        finSumInt (fun j => if j = i then v i else 0) := by
    apply finSumInt_congr
    intro j
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, if_pos rfl, Int.one_mul]
    · rw [if_neg hj, if_neg hj, Int.zero_mul]
  rw [hc, finSumInt_single]

private theorem int_mul_left_cancel {a b c : Int} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [Int.mul_sub, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with ha0 | hbc0
  · exact absurd ha0 ha
  · calc
      b = (b - c) + c := (Int.sub_add_cancel b c).symm
      _ = 0 + c := by rw [hbc0]
      _ = c := Int.zero_add c

private theorem natAbs_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a.natAbs := by
  cases a with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl ha
    | succ k => exact Nat.zero_lt_succ k
  | negSucc k => exact Nat.zero_lt_succ k

private theorem natAbs_eq_sgn_mul (a : Int) :
    ∃ s : Int, Int.ofNat a.natAbs = s * a := by
  cases a with
  | ofNat k =>
    exact ⟨1, (Int.one_mul _).symm⟩
  | negSucc k =>
    refine ⟨-1, ?_⟩
    change Int.ofNat (k + 1) = (-1) * -(Int.ofNat (k + 1))
    rw [Int.neg_mul, Int.one_mul, Int.neg_neg]

/-! ### 2. Part 3 & Part 1: `centerPowerProj` and canonical isogeny `G → G^ad × G^ab` -/

private theorem centerPowerProj_inAb {n r : Nat} (D : SplitRootDatum n r) (w : Fin n → Int) :
    InAbChar D (centerPowerProj D w) := by
  intro k
  dsimp [centerPowerProj]
  rw [dot_sub_left, dot_scale_left, dot_linComb_left]
  have hsum :
      finSumInt (fun i =>
        finSumInt (fun j => dot w (D.coroot j) * D.adj j i) * dot (D.root i) (D.coroot k)) =
      D.detC * dot w (D.coroot k) := by
    calc
      finSumInt (fun i =>
          finSumInt (fun j => dot w (D.coroot j) * D.adj j i) * dot (D.root i) (D.coroot k))
          = finSumInt (fun i =>
              finSumInt (fun j =>
                (dot w (D.coroot j) * D.adj j i) * dot (D.root i) (D.coroot k))) := by
            apply finSumInt_congr
            intro i
            exact (finSumInt_mul_right _ _).symm
      _ = finSumInt (fun j =>
              finSumInt (fun i =>
                (dot w (D.coroot j) * D.adj j i) * dot (D.root i) (D.coroot k))) :=
            finSumInt_comm _
      _ = finSumInt (fun j =>
              dot w (D.coroot j) *
                finSumInt (fun i => D.adj j i * dot (D.root i) (D.coroot k))) := by
            apply finSumInt_congr
            intro j
            rw [← finSumInt_mul_left]
            apply finSumInt_congr
            intro i
            exact Int.mul_assoc _ _ _
      _ = finSumInt (fun j =>
              dot w (D.coroot j) * (if j = k then D.detC else 0)) := by
            apply finSumInt_congr
            intro j
            rw [D.adj_mul_cartan j k]
      _ = finSumInt (fun j => if j = k then dot w (D.coroot k) * D.detC else 0) := by
            apply finSumInt_congr
            intro j
            by_cases hjk : j = k
            · subst hjk
              rw [if_pos rfl, if_pos rfl]
            · rw [if_neg hjk, if_neg hjk, Int.mul_zero]
      _ = dot w (D.coroot k) * D.detC := finSumInt_single k _
      _ = D.detC * dot w (D.coroot k) := Int.mul_comm _ _
  rw [hsum, Int.sub_self]

private theorem centerPowerProj_vanish_root {n r : Nat} (D : SplitRootDatum n r) (c : Fin r → Int) :
    centerPowerProj D (linComb D.root c) = zeroVec n := by
  have hcoeff :
      ∀ i : Fin r,
        finSumInt (fun j => dot (linComb D.root c) (D.coroot j) * D.adj j i) = D.detC * c i := by
    intro i
    calc
      finSumInt (fun j => dot (linComb D.root c) (D.coroot j) * D.adj j i)
          = finSumInt (fun j =>
              finSumInt (fun l => c l * dot (D.root l) (D.coroot j)) * D.adj j i) := by
            apply finSumInt_congr
            intro j
            rw [dot_linComb_left]
      _ = finSumInt (fun j =>
              finSumInt (fun l => (c l * dot (D.root l) (D.coroot j)) * D.adj j i)) := by
            apply finSumInt_congr
            intro j
            exact (finSumInt_mul_right _ _).symm
      _ = finSumInt (fun l =>
              finSumInt (fun j => (c l * dot (D.root l) (D.coroot j)) * D.adj j i)) :=
            finSumInt_comm _
      _ = finSumInt (fun l =>
              c l * finSumInt (fun j => dot (D.root l) (D.coroot j) * D.adj j i)) := by
            apply finSumInt_congr
            intro l
            rw [← finSumInt_mul_left]
            apply finSumInt_congr
            intro j
            exact Int.mul_assoc _ _ _
      _ = finSumInt (fun l => c l * (if l = i then D.detC else 0)) := by
            apply finSumInt_congr
            intro l
            rw [D.cartan_mul_adj l i]
      _ = finSumInt (fun l => if l = i then c i * D.detC else 0) := by
            apply finSumInt_congr
            intro l
            by_cases hli : l = i
            · subst hli
              rw [if_pos rfl, if_pos rfl]
            · rw [if_neg hli, if_neg hli, Int.mul_zero]
      _ = c i * D.detC := finSumInt_single i _
      _ = D.detC * c i := Int.mul_comm _ _
  funext t
  dsimp [centerPowerProj, vecSub, vecScale, linComb, zeroVec]
  have h1 :
      finSumInt (fun i =>
        finSumInt (fun j => dot (linComb D.root c) (D.coroot j) * D.adj j i) * D.root i t) =
      D.detC * finSumInt (fun i => c i * D.root i t) := by
    rw [← finSumInt_mul_left]
    apply finSumInt_congr
    intro i
    rw [hcoeff i, Int.mul_assoc]
  rw [h1, Int.sub_self]

private theorem centerPowerProj_dot_center {n r : Nat} (D : SplitRootDatum n r)
    (w μ : Fin n → Int) (hμ : InCenterCochar D μ) :
    dot (centerPowerProj D w) μ = D.detC * dot w μ := by
  dsimp [centerPowerProj]
  rw [dot_sub_left, dot_scale_left, dot_linComb_left]
  have h0 :
      finSumInt (fun i =>
        finSumInt (fun j => dot w (D.coroot j) * D.adj j i) * dot (D.root i) μ) = 0 := by
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero r
    · intro i
      rw [hμ i, Int.mul_zero]
  rw [h0, Int.sub_zero]

private theorem part1_inj {n r : Nat} (D : SplitRootDatum n r)
    (c1 c2 : Fin r → Int) (χ1 χ2 : Fin n → Int)
    (hχ1 : InAbChar D χ1) (hχ2 : InAbChar D χ2)
    (heq : isogenyCharMap D c1 χ1 = isogenyCharMap D c2 χ2) :
    c1 = c2 ∧ χ1 = χ2 := by
  have hdot : ∀ j : Fin r,
      finSumInt (fun i => c1 i * dot (D.root i) (D.coroot j)) =
        finSumInt (fun i => c2 i * dot (D.root i) (D.coroot j)) := by
    intro j
    have h1 := congrArg (fun v => dot v (D.coroot j)) heq
    dsimp [isogenyCharMap] at h1
    rw [dot_add_left, dot_add_left, hχ1 j, hχ2 j, Int.add_zero, Int.add_zero,
        dot_linComb_left, dot_linComb_left] at h1
    exact h1
  have hc : c1 = c2 := by
    funext l
    have hmul :
        finSumInt (fun j => finSumInt (fun i => c1 i * dot (D.root i) (D.coroot j)) * D.adj j l) =
          finSumInt (fun j => finSumInt (fun i => c2 i * dot (D.root i) (D.coroot j)) * D.adj j l) := by
      apply finSumInt_congr
      intro j
      rw [hdot j]
    have hred : ∀ c : Fin r → Int,
        finSumInt (fun j => finSumInt (fun i => c i * dot (D.root i) (D.coroot j)) * D.adj j l) =
          D.detC * c l := by
      intro c
      calc
        finSumInt (fun j => finSumInt (fun i => c i * dot (D.root i) (D.coroot j)) * D.adj j l)
            = finSumInt (fun j =>
                finSumInt (fun i => (c i * dot (D.root i) (D.coroot j)) * D.adj j l)) := by
              apply finSumInt_congr
              intro j
              exact (finSumInt_mul_right _ _).symm
        _ = finSumInt (fun i =>
                finSumInt (fun j => (c i * dot (D.root i) (D.coroot j)) * D.adj j l)) :=
              finSumInt_comm _
        _ = finSumInt (fun i =>
                c i * finSumInt (fun j => dot (D.root i) (D.coroot j) * D.adj j l)) := by
              apply finSumInt_congr
              intro i
              rw [← finSumInt_mul_left]
              apply finSumInt_congr
              intro j
              exact Int.mul_assoc _ _ _
        _ = finSumInt (fun i => c i * (if i = l then D.detC else 0)) := by
              apply finSumInt_congr
              intro i
              rw [D.cartan_mul_adj i l]
        _ = finSumInt (fun i => if i = l then c l * D.detC else 0) := by
              apply finSumInt_congr
              intro i
              by_cases hil : i = l
              · subst hil
                rw [if_pos rfl, if_pos rfl]
              · rw [if_neg hil, if_neg hil, Int.mul_zero]
        _ = c l * D.detC := finSumInt_single l _
        _ = D.detC * c l := Int.mul_comm _ _
    rw [hred c1, hred c2] at hmul
    exact int_mul_left_cancel D.detC_ne_zero hmul
  refine ⟨hc, ?_⟩
  subst hc
  funext t
  have ht : linComb D.root c1 t + χ1 t = linComb D.root c1 t + χ2 t := congrFun heq t
  calc
    χ1 t = (linComb D.root c1 t + χ1 t) - linComb D.root c1 t := by
            rw [Int.add_comm, Int.add_sub_cancel]
    _ = (linComb D.root c1 t + χ2 t) - linComb D.root c1 t := by rw [ht]
    _ = χ2 t := by rw [Int.add_comm, Int.add_sub_cancel]

private theorem part1_coker {n r : Nat} (D : SplitRootDatum n r) (w : Fin n → Int) :
    ∃ c : Fin r → Int, ∃ χ : Fin n → Int,
      InAbChar D χ ∧ vecScale (Int.ofNat D.detC.natAbs) w = isogenyCharMap D c χ := by
  rcases natAbs_eq_sgn_mul D.detC with ⟨s, hs⟩
  let w' := vecScale s w
  let c : Fin r → Int := fun i => finSumInt (fun j => dot w' (D.coroot j) * D.adj j i)
  let χ : Fin n → Int := centerPowerProj D w'
  refine ⟨c, χ, centerPowerProj_inAb D w', ?_⟩
  funext t
  dsimp [vecScale, isogenyCharMap, vecAdd, χ, centerPowerProj, vecSub, w']
  have hs' : (D.detC.natAbs : Int) = s * D.detC := hs
  rw [hs', Int.mul_comm s D.detC, Int.mul_assoc]
  rw [Int.add_comm (linComb D.root c t), Int.sub_add_cancel]

/-! ### 3. Part 2: Dual central isogeny `G^der × Z(G)^∘ → G` -/

private theorem part2_inj {n r : Nat} (D : SplitRootDatum n r)
    (c1 c2 : Fin r → Int) (μ1 μ2 : Fin n → Int)
    (hμ1 : InCenterCochar D μ1) (hμ2 : InCenterCochar D μ2)
    (heq : dualIsogenyCocharMap D c1 μ1 = dualIsogenyCocharMap D c2 μ2) :
    c1 = c2 ∧ μ1 = μ2 := by
  have hdot : ∀ i : Fin r,
      finSumInt (fun j => c1 j * dot (D.root i) (D.coroot j)) =
        finSumInt (fun j => c2 j * dot (D.root i) (D.coroot j)) := by
    intro i
    have h1 := congrArg (fun v => dot (D.root i) v) heq
    dsimp [dualIsogenyCocharMap] at h1
    rw [dot_add_right, dot_add_right, hμ1 i, hμ2 i, Int.add_zero, Int.add_zero,
        dot_linComb_right, dot_linComb_right] at h1
    exact h1
  have hc : c1 = c2 := by
    funext l
    have hmul :
        finSumInt (fun i => D.adj l i * finSumInt (fun j => c1 j * dot (D.root i) (D.coroot j))) =
          finSumInt (fun i => D.adj l i * finSumInt (fun j => c2 j * dot (D.root i) (D.coroot j))) := by
      apply finSumInt_congr
      intro i
      rw [hdot i]
    have hred : ∀ c : Fin r → Int,
        finSumInt (fun i => D.adj l i * finSumInt (fun j => c j * dot (D.root i) (D.coroot j))) =
          D.detC * c l := by
      intro c
      calc
        finSumInt (fun i => D.adj l i * finSumInt (fun j => c j * dot (D.root i) (D.coroot j)))
            = finSumInt (fun i =>
                finSumInt (fun j => D.adj l i * (c j * dot (D.root i) (D.coroot j)))) := by
              apply finSumInt_congr
              intro i
              exact (finSumInt_mul_left _ _).symm
        _ = finSumInt (fun j =>
                finSumInt (fun i => D.adj l i * (c j * dot (D.root i) (D.coroot j)))) :=
              finSumInt_comm _
        _ = finSumInt (fun j =>
                c j * finSumInt (fun i => D.adj l i * dot (D.root i) (D.coroot j))) := by
              apply finSumInt_congr
              intro j
              rw [← finSumInt_mul_left]
              apply finSumInt_congr
              intro i
              rw [← Int.mul_assoc, Int.mul_comm (D.adj l i) (c j), Int.mul_assoc]
        _ = finSumInt (fun j => c j * (if l = j then D.detC else 0)) := by
              apply finSumInt_congr
              intro j
              rw [D.adj_mul_cartan l j]
        _ = finSumInt (fun j => if l = j then c l * D.detC else 0) := by
              apply finSumInt_congr
              intro j
              by_cases hlj : l = j
              · subst hlj
                rw [if_pos rfl, if_pos rfl]
              · rw [if_neg hlj, if_neg hlj, Int.mul_zero]
        _ = c l * D.detC := finSumInt_single_symm l _
        _ = D.detC * c l := Int.mul_comm _ _
    rw [hred c1, hred c2] at hmul
    exact int_mul_left_cancel D.detC_ne_zero hmul
  refine ⟨hc, ?_⟩
  subst hc
  funext t
  have ht : linComb D.coroot c1 t + μ1 t = linComb D.coroot c1 t + μ2 t := congrFun heq t
  calc
    μ1 t = (linComb D.coroot c1 t + μ1 t) - linComb D.coroot c1 t := by
            rw [Int.add_comm, Int.add_sub_cancel]
    _ = (linComb D.coroot c1 t + μ2 t) - linComb D.coroot c1 t := by rw [ht]
    _ = μ2 t := by rw [Int.add_comm, Int.add_sub_cancel]

private theorem part2_coker {n r : Nat} (D : SplitRootDatum n r) (v : Fin n → Int) :
    ∃ c : Fin r → Int, ∃ μ : Fin n → Int,
      InCenterCochar D μ ∧ vecScale (Int.ofNat D.detC.natAbs) v = dualIsogenyCocharMap D c μ := by
  rcases natAbs_eq_sgn_mul D.detC with ⟨s, hs⟩
  let v' := vecScale s v
  let c : Fin r → Int := fun j => finSumInt (fun i => D.adj j i * dot (D.root i) v')
  let μ : Fin n → Int := vecSub (vecScale D.detC v') (linComb D.coroot c)
  have hμ : InCenterCochar D μ := by
    intro k
    dsimp [μ]
    rw [dot_sub_right, dot_scale_right, dot_linComb_right]
    have hsum :
        finSumInt (fun j => c j * dot (D.root k) (D.coroot j)) = D.detC * dot (D.root k) v' := by
      dsimp [c]
      calc
        finSumInt (fun j =>
            finSumInt (fun i => D.adj j i * dot (D.root i) v') * dot (D.root k) (D.coroot j))
            = finSumInt (fun j =>
                finSumInt (fun i =>
                  (D.adj j i * dot (D.root i) v') * dot (D.root k) (D.coroot j))) := by
              apply finSumInt_congr
              intro j
              exact (finSumInt_mul_right _ _).symm
        _ = finSumInt (fun i =>
                finSumInt (fun j =>
                  (D.adj j i * dot (D.root i) v') * dot (D.root k) (D.coroot j))) :=
              finSumInt_comm _
        _ = finSumInt (fun i =>
                dot (D.root i) v' *
                  finSumInt (fun j => dot (D.root k) (D.coroot j) * D.adj j i)) := by
              apply finSumInt_congr
              intro i
              rw [← finSumInt_mul_left]
              apply finSumInt_congr
              intro j
              rw [Int.mul_comm (D.adj j i) (dot (D.root i) v'), Int.mul_assoc,
                  Int.mul_comm (D.adj j i) (dot (D.root k) (D.coroot j))]
        _ = finSumInt (fun i => dot (D.root i) v' * (if k = i then D.detC else 0)) := by
              apply finSumInt_congr
              intro i
              rw [D.cartan_mul_adj k i]
        _ = finSumInt (fun i => if k = i then dot (D.root k) v' * D.detC else 0) := by
              apply finSumInt_congr
              intro i
              by_cases hki : k = i
              · subst hki
                rw [if_pos rfl, if_pos rfl]
              · rw [if_neg hki, if_neg hki, Int.mul_zero]
        _ = dot (D.root k) v' * D.detC := finSumInt_single_symm k _
        _ = D.detC * dot (D.root k) v' := Int.mul_comm _ _
    rw [hsum, Int.sub_self]
  refine ⟨c, μ, hμ, ?_⟩
  funext t
  dsimp [vecScale, dualIsogenyCocharMap, vecAdd, μ, vecSub, v']
  have hs' : (D.detC.natAbs : Int) = s * D.detC := hs
  rw [hs', Int.mul_comm s D.detC, Int.mul_assoc]
  rw [Int.add_comm (linComb D.coroot c t), Int.sub_add_cancel]

/-! ### 4. Part 4: Concrete `GL_n → PGL_n × G_m` for all `n ≥ 2` -/

private theorem finSumInt_glnRoot (n : Nat) (i : Fin (n - 1)) :
    finSumInt (glnRoot n i) = 0 := by
  have hi1 : i.val < n := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)
  have hi2 : i.val + 1 < n := by
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 1) (Nat.le_of_eq (Nat.sub_add_cancel hpos))
  let t0 : Fin n := ⟨i.val, hi1⟩
  let t1 : Fin n := ⟨i.val + 1, hi2⟩
  have hsplit :
      finSumInt (glnRoot n i) =
        finSumInt (fun t : Fin n => (if t = t0 then (1 : Int) else 0) +
          (if t = t1 then (-1 : Int) else 0)) := by
    apply finSumInt_congr
    intro t
    dsimp [glnRoot, t0, t1]
    by_cases h0 : t.val = i.val
    · have ht0 : t = ⟨i.val, hi1⟩ := Fin.ext h0
      have ht1 : t ≠ ⟨i.val + 1, hi2⟩ := by
        intro h
        have hv : t.val = i.val + 1 := congrArg Fin.val h
        rw [h0] at hv
        exact Nat.ne_of_lt (Nat.lt_succ_self i.val) hv
      rw [if_pos h0, if_pos ht0, if_neg ht1, Int.add_zero]
    · have ht0 : t ≠ ⟨i.val, hi1⟩ := fun h => h0 (congrArg Fin.val h)
      rw [if_neg h0, if_neg ht0, Int.zero_add]
      by_cases h1 : t.val = i.val + 1
      · have ht1 : t = ⟨i.val + 1, hi2⟩ := Fin.ext h1
        rw [if_pos h1, if_pos ht1]
      · have ht1 : t ≠ ⟨i.val + 1, hi2⟩ := fun h => h1 (congrArg Fin.val h)
        rw [if_neg h1, if_neg ht1]
  rw [hsplit, finSumInt_add, finSumInt_single, finSumInt_single]
  rfl

private theorem finSumInt_glnIsogeny (n : Nat) (c : Fin (n - 1) → Int) (m : Int) :
    finSumInt (glnIsogenyCharMap n c m) = Int.ofNat n * m := by
  change finSumInt (fun t : Fin n =>
      finSumInt (fun i : Fin (n - 1) => c i * glnRoot n i t) + m * 1) = Int.ofNat n * m
  rw [finSumInt_add]
  have h0 : finSumInt (fun t : Fin n => finSumInt (fun i : Fin (n - 1) => c i * glnRoot n i t)) = 0 := by
    rw [finSumInt_comm]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero (n - 1)
    · intro i
      rw [finSumInt_mul_left, finSumInt_glnRoot n i, Int.mul_zero]
  have h1 : finSumInt (fun _ : Fin n => m * 1) = Int.ofNat n * m := by
    rw [finSumInt_congr (g := fun _ => m) (fun _ => Int.mul_one m), finSumInt_const]
  rw [h0, h1, Int.zero_add]

private theorem linComb_glnRoot_eval (n : Nat) (c : Fin (n - 1) → Int) (t : Fin n) :
    linComb (glnRoot n) c t =
      (if h : t.val < n - 1 then c ⟨t.val, h⟩ else 0) -
      (if h : 0 < t.val then
        c ⟨t.val - 1, Nat.sub_lt_right_of_lt_add h (by rw [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)]; exact t.isLt)⟩
      else 0) := by
  dsimp [linComb]
  have hterm :
      finSumInt (fun i : Fin (n - 1) => c i * glnRoot n i t) =
        finSumInt (fun i : Fin (n - 1) =>
          (if t.val = i.val then c i else 0) - (if t.val = i.val + 1 then c i else 0)) := by
    apply finSumInt_congr
    intro i
    dsimp [glnRoot]
    by_cases h0 : t.val = i.val
    · have h1 : t.val ≠ i.val + 1 := by
        rw [h0]
        exact Nat.ne_of_lt (Nat.lt_succ_self i.val)
      rw [if_pos h0, if_pos h0, if_neg h1, Int.mul_one, Int.sub_zero]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : t.val = i.val + 1
      · rw [if_pos h1, if_pos h1, Int.mul_neg, Int.mul_one, Int.zero_sub]
      · rw [if_neg h1, if_neg h1, Int.mul_zero, Int.sub_self]
  rw [hterm, finSumInt_sub]
  have hfirst :
      finSumInt (fun i : Fin (n - 1) => if t.val = i.val then c i else 0) =
        if h : t.val < n - 1 then c ⟨t.val, h⟩ else 0 := by
    by_cases h : t.val < n - 1
    · rw [dif_pos h]
      have hc :
          finSumInt (fun i : Fin (n - 1) => if t.val = i.val then c i else 0) =
            finSumInt (fun i : Fin (n - 1) => if i = ⟨t.val, h⟩ then c ⟨t.val, h⟩ else 0) := by
        apply finSumInt_congr
        intro i
        by_cases hi : i = ⟨t.val, h⟩
        · subst hi
          rw [if_pos rfl, if_pos rfl]
        · have hv : t.val ≠ i.val := fun heq => hi (Fin.ext heq.symm)
          rw [if_neg hv, if_neg hi]
      rw [hc, finSumInt_single]
    · rw [dif_neg h]
      rw [finSumInt_congr (g := fun _ => 0)]
      · exact finSumInt_zero (n - 1)
      · intro i
        have hv : t.val ≠ i.val := fun heq => h (heq ▸ i.isLt)
        rw [if_neg hv]
  have hsecond :
      finSumInt (fun i : Fin (n - 1) => if t.val = i.val + 1 then c i else 0) =
        if h : 0 < t.val then
          c ⟨t.val - 1, Nat.sub_lt_right_of_lt_add h (by rw [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)]; exact t.isLt)⟩
        else 0 := by
    by_cases h : 0 < t.val
    · rw [dif_pos h]
      have hlt : t.val - 1 < n - 1 :=
        Nat.sub_lt_right_of_lt_add h
          (by rw [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)]; exact t.isLt)
      have hc :
          finSumInt (fun i : Fin (n - 1) => if t.val = i.val + 1 then c i else 0) =
            finSumInt (fun i : Fin (n - 1) => if i = ⟨t.val - 1, hlt⟩ then c ⟨t.val - 1, hlt⟩ else 0) := by
        apply finSumInt_congr
        intro i
        by_cases hi : i = ⟨t.val - 1, hlt⟩
        · subst hi
          have hv : t.val = t.val - 1 + 1 := (Nat.sub_add_cancel h).symm
          rw [if_pos hv, if_pos rfl]
        · have hv : t.val ≠ i.val + 1 := by
            intro heq
            apply hi
            apply Fin.ext
            dsimp
            rw [heq]
            exact (Nat.add_sub_cancel i.val 1).symm
          rw [if_neg hv, if_neg hi]
      rw [hc, finSumInt_single]
    · rw [dif_neg h]
      rw [finSumInt_congr (g := fun _ => 0)]
      · exact finSumInt_zero (n - 1)
      · intro i
        have hv : t.val ≠ i.val + 1 := by
          intro heq
          exact h (heq ▸ Nat.zero_lt_succ i.val)
        rw [if_neg hv]
  rw [hfirst, hsecond]

private def partialSum {n : Nat} (f : Fin n → Int) : (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk => partialSum f k (Nat.le_of_lt hk) + f ⟨k, hk⟩

private theorem partialSum_full {n : Nat} (f : Fin n → Int) :
    partialSum f n (Nat.le_refl n) = finSumInt f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [partialSum, finSumInt]
    have hprev :
        ∀ (k : Nat) (hk : k ≤ n),
          partialSum f k (Nat.le_trans hk (Nat.le_succ n)) =
            partialSum (fun i : Fin n => f i.castSucc) k hk := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        dsimp [partialSum]
        rw [ihk (Nat.le_of_lt hk)]
    rw [hprev n (Nat.le_refl n), ih (fun i => f i.castSucc)]
    rfl

private theorem partialSum_eq_of_eq {n : Nat} (f : Fin n → Int)
    {k1 k2 : Nat} (h1 : k1 ≤ n) (h2 : k2 ≤ n) (heq : k1 = k2) :
    partialSum f k1 h1 = partialSum f k2 h2 := by
  subst heq; rfl

private theorem part4_gln (n : Nat) (hn : 2 ≤ n) :
    (∀ c1 c2 m1 m2,
      glnIsogenyCharMap n c1 m1 = glnIsogenyCharMap n c2 m2 → c1 = c2 ∧ m1 = m2) ∧
    (∀ w : Fin n → Int,
      (∃ c m, w = glnIsogenyCharMap n c m) ↔
      (∃ q : Int, finSumInt w = Int.ofNat n * q)) ∧
    (∀ w : Fin n → Int, ∃ c m, vecScale (Int.ofNat n) w = glnIsogenyCharMap n c m) ∧
    (¬ ∃ c m, stdBasis (⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ : Fin n) =
      glnIsogenyCharMap n c m) ∧
    dot (glnDet n) (glnDet n) = Int.ofNat n := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hn_ne : Int.ofNat n ≠ 0 := by
    intro h
    have : n = 0 := Int.ofNat.inj h
    rw [this] at hn_pos
    exact Nat.lt_irrefl 0 hn_pos
  have hinj : ∀ c1 c2 m1 m2,
      glnIsogenyCharMap n c1 m1 = glnIsogenyCharMap n c2 m2 → c1 = c2 ∧ m1 = m2 := by
    intro c1 c2 m1 m2 heq
    have hm_eq : Int.ofNat n * m1 = Int.ofNat n * m2 := by
      rw [← finSumInt_glnIsogeny n c1 m1, ← finSumInt_glnIsogeny n c2 m2, heq]
    have hm : m1 = m2 := int_mul_left_cancel hn_ne hm_eq
    subst hm
    have hlc : ∀ t : Fin n, linComb (glnRoot n) c1 t = linComb (glnRoot n) c2 t := by
      intro t
      have ht := congrFun heq t
      dsimp [glnIsogenyCharMap, vecAdd] at ht
      calc
        linComb (glnRoot n) c1 t
            = (linComb (glnRoot n) c1 t + vecScale m1 (glnDet n) t) - vecScale m1 (glnDet n) t :=
              (Int.add_sub_cancel _ _).symm
        _ = (linComb (glnRoot n) c2 t + vecScale m1 (glnDet n) t) - vecScale m1 (glnDet n) t := by
              rw [ht]
        _ = linComb (glnRoot n) c2 t := Int.add_sub_cancel _ _
    have hc_aux : ∀ (k : Nat) (hk : k < n - 1), c1 ⟨k, hk⟩ = c2 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := hlc ⟨0, hn_pos⟩
        rw [linComb_glnRoot_eval, linComb_glnRoot_eval] at h0
        dsimp at h0
        rw [dif_pos hk, dif_pos hk, Int.sub_zero, Int.sub_zero] at h0
        exact h0
      | succ k ih =>
        intro hk
        have hkn : k + 1 < n := Nat.lt_of_lt_of_le hk (Nat.sub_le n 1)
        have hprev : k < n - 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_of_lt hk)
        have hstep := hlc ⟨k + 1, hkn⟩
        rw [linComb_glnRoot_eval, linComb_glnRoot_eval] at hstep
        dsimp at hstep
        rw [dif_pos hk, dif_pos hk] at hstep
        have hih : c1 ⟨k, hprev⟩ = c2 ⟨k, hprev⟩ := ih hprev
        have hsub_eq : c1 ⟨k + 1, hk⟩ - c1 ⟨k, hprev⟩ = c2 ⟨k + 1, hk⟩ - c2 ⟨k, hprev⟩ := hstep
        rw [hih] at hsub_eq
        calc
          c1 ⟨k + 1, hk⟩ = (c1 ⟨k + 1, hk⟩ - c2 ⟨k, hprev⟩) + c2 ⟨k, hprev⟩ :=
                (Int.sub_add_cancel _ _).symm
          _ = (c2 ⟨k + 1, hk⟩ - c2 ⟨k, hprev⟩) + c2 ⟨k, hprev⟩ := by rw [hsub_eq]
          _ = c2 ⟨k + 1, hk⟩ := Int.sub_add_cancel _ _
    refine ⟨?_, rfl⟩
    funext i
    exact hc_aux i.val i.isLt
  have himg : ∀ w : Fin n → Int,
      (∃ c m, w = glnIsogenyCharMap n c m) ↔ (∃ q : Int, finSumInt w = Int.ofNat n * q) := by
    intro w
    constructor
    · rintro ⟨c, m, rfl⟩
      exact ⟨m, finSumInt_glnIsogeny n c m⟩
    · rintro ⟨q, hq⟩
      let f : Fin n → Int := fun t => w t - q
      let c : Fin (n - 1) → Int := fun i =>
        partialSum f (i.val + 1)
          (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 1) (Nat.le_of_eq (Nat.sub_add_cancel hn_pos))))
      refine ⟨c, q, ?_⟩
      funext t
      dsimp [glnIsogenyCharMap, vecAdd, vecScale, glnDet]
      rw [linComb_glnRoot_eval, Int.mul_one]
      by_cases hlt : t.val < n - 1
      · rw [dif_pos hlt]
        by_cases hpos : 0 < t.val
        · rw [dif_pos hpos]
          have ht1 : t.val - 1 + 1 = t.val := Nat.sub_add_cancel hpos
          have hstep :
              c ⟨t.val, hlt⟩ =
                partialSum f t.val (Nat.le_of_lt t.isLt) + f t := rfl
          have hprev :
              c ⟨t.val - 1, Nat.sub_lt_right_of_lt_add hpos
                (by rw [Nat.sub_add_cancel hn_pos]; exact t.isLt)⟩ =
              partialSum f t.val (Nat.le_of_lt t.isLt) :=
            partialSum_eq_of_eq f _ _ ht1
          rw [hstep, hprev, Int.add_comm _ (f t), Int.add_sub_cancel]
          dsimp [f]
          exact (Int.sub_add_cancel (w t) q).symm
        · rw [dif_neg hpos, Int.sub_zero]
          have ht0 : t.val = 0 := Nat.eq_zero_of_not_pos hpos
          have hteq : t = ⟨0, hn_pos⟩ := Fin.ext ht0
          have h0 : c ⟨t.val, hlt⟩ = f t := by
            have h1 : c ⟨t.val, hlt⟩ = partialSum f 1 hn_pos :=
              partialSum_eq_of_eq f _ hn_pos (congrArg (· + 1) ht0)
            rw [h1]
            dsimp [partialSum]
            rw [Int.zero_add, hteq]
          rw [h0]
          dsimp [f]
          exact (Int.sub_add_cancel (w t) q).symm
      · rw [dif_neg hlt]
        have ht_last : t.val = n - 1 :=
          Nat.le_antisymm (Nat.le_sub_one_of_lt t.isLt) (Nat.le_of_not_lt hlt)
        have hpos : 0 < t.val := by
          rw [ht_last]
          exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hn)
        rw [dif_pos hpos, Int.zero_sub]
        have hfsum : finSumInt f = 0 := by
          dsimp [f]
          rw [finSumInt_sub, hq, finSumInt_const, Int.sub_self]
        have hfull : partialSum f n (Nat.le_refl n) = 0 := by
          rw [partialSum_full, hfsum]
        have hsplit : partialSum f n (Nat.le_refl n) =
            partialSum f (n - 1) (Nat.sub_le n 1) + f t := by
          have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
          have hteq : t = ⟨n - 1, Nat.sub_lt hn_pos (by decide)⟩ := Fin.ext ht_last
          rw [partialSum_eq_of_eq f (Nat.le_refl n) (Nat.le_of_eq hsub) hsub.symm]
          dsimp [partialSum]
          rw [hteq]
        have hprev :
            c ⟨t.val - 1, Nat.sub_lt_right_of_lt_add hpos
              (by rw [Nat.sub_add_cancel hn_pos]; exact t.isLt)⟩ =
            partialSum f (n - 1) (Nat.sub_le n 1) :=
          partialSum_eq_of_eq f _ _ (by rw [Nat.sub_add_cancel hpos, ht_last])
        rw [hprev]
        have hneg : -(partialSum f (n - 1) (Nat.sub_le n 1)) = f t := by
          rw [hsplit] at hfull
          calc
            -(partialSum f (n - 1) (Nat.sub_le n 1))
                = -(partialSum f (n - 1) (Nat.sub_le n 1)) + 0 := (Int.add_zero _).symm
            _ = -(partialSum f (n - 1) (Nat.sub_le n 1)) +
                  (partialSum f (n - 1) (Nat.sub_le n 1) + f t) := by rw [hfull]
            _ = (-(partialSum f (n - 1) (Nat.sub_le n 1)) +
                  partialSum f (n - 1) (Nat.sub_le n 1)) + f t := (Int.add_assoc _ _ _).symm
            _ = 0 + f t := by rw [Int.add_left_neg]
            _ = f t := Int.zero_add _
        rw [hneg]
        dsimp [f]
        exact (Int.sub_add_cancel (w t) q).symm
  have hscale : ∀ w : Fin n → Int, ∃ c m, vecScale (Int.ofNat n) w = glnIsogenyCharMap n c m := by
    intro w
    apply (himg (vecScale (Int.ofNat n) w)).mpr
    refine ⟨finSumInt w, ?_⟩
    dsimp [vecScale]
    exact finSumInt_mul_left (Int.ofNat n) w
  have hnot : ¬ ∃ c m, stdBasis (⟨0, hn_pos⟩ : Fin n) = glnIsogenyCharMap n c m := by
    intro hex
    rcases (himg (stdBasis (⟨0, hn_pos⟩ : Fin n))).mp hex with ⟨q, hq⟩
    have hsum1 : finSumInt (stdBasis (⟨0, hn_pos⟩ : Fin n)) = 1 :=
      finSumInt_single ⟨0, hn_pos⟩ 1
    rw [hsum1] at hq
    have hmod : ((1 : Int) % Int.ofNat n) = (Int.ofNat n * q) % Int.ofNat n :=
      congrArg (fun z => z % Int.ofNat n) hq
    rw [Int.mul_emod_right] at hmod
    have h1lt : (1 : Nat) < n := Nat.lt_of_lt_of_le (by decide) hn
    have hmod1 : (1 : Int) % Int.ofNat n = 1 := by
      change Int.ofNat (1 % n) = Int.ofNat 1
      rw [Nat.mod_eq_of_lt h1lt]
    rw [hmod1] at hmod
    cases hmod
  have hdet : dot (glnDet n) (glnDet n) = Int.ofNat n := by
    dsimp [dot, glnDet]
    rw [finSumInt_congr (g := fun _ => (1 : Int)) (fun _ => rfl), finSumInt_const, Int.mul_one]; rfl
  exact ⟨hinj, himg, hscale, hnot, hdet⟩

end OMA.P_mo_320676

open OMA.S_mo_320676 OMA.P_mo_320676 in
theorem OMA.solution : type_of% @OMA.S_mo_320676.main := by
  refine ⟨?_, ?_, ?_, part4_gln⟩
  · intro n r D
    refine ⟨part1_inj D, ⟨natAbs_pos_of_ne_zero D.detC_ne_zero, part1_coker D⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      funext t
      dsimp [isogenyCharMap, vecAdd, zeroVec, linComb, stdBasis]
      rw [Int.add_zero]
      have hc :
          finSumInt (fun j => (if j = i then (1 : Int) else 0) * D.root j t) =
            finSumInt (fun j => if j = i then D.root i t else 0) := by
        apply finSumInt_congr
        intro j
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl, if_pos rfl, Int.one_mul]
        · rw [if_neg hj, if_neg hj, Int.zero_mul]
      rw [hc, finSumInt_single]
    · intro j
      rfl
    · intro i j
      exact dot_stdBasis_left i (adCoroot D j)
    · intro i
      rw [dot_stdBasis_left i (adCoroot D i)]
      exact D.pairing_diag i
    · intro c v
      dsimp [isogenyCharMap]
      have hz : vecAdd (linComb D.root c) (zeroVec n) = linComb D.root c := by
        funext t; exact Int.add_zero _
      rw [hz, dot_linComb_left]
      rfl
  · intro n r D
    exact ⟨part2_inj D, part2_coker D⟩
  · intro n r D
    exact ⟨centerPowerProj_inAb D, centerPowerProj_vanish_root D, centerPowerProj_dot_center D⟩
