import OMAStatements.S_mo_394882

open OMA.S_mo_394882

private lemma chQ_ext {u v : ChQ}
    (hr : u.rk = v.rk) (hc1 : u.c1 = v.c1) (hc2 : u.ch2 = v.ch2) : u = v := by
  cases u; cases v; simp only at hr hc1 hc2; subst hr; subst hc1; subst hc2; rfl

private lemma hilbBiPoly_rk_zero (u : ChQ) (hrk : u.rk = 0) (x y : Int) :
    hilbBiPoly u x y = u.c1.2 * x + u.c1.1 * y + hrrChi u := by
  unfold hilbBiPoly hrrChi chMul chLine toddQ picAdd picScale interQ
  simp only [hrk, Int.zero_mul, Int.zero_add, Int.one_mul, Int.mul_one]
  omega

private lemma support_unique_of_linear {a b chi0 m n t : Int}
    (h : ∀ x y : Int, b * x + a * y + chi0 = m * x + n * y + t) :
    (a, b) = (n, m) ∧ chi0 = t := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero] at h00 h10 h01
  have ha : a = n := by omega
  have hb : b = m := by omega
  exact ⟨Prod.ext ha hb, h00⟩

private lemma part1 (a b x y : Int) :
    hilbBiPoly (chLine (a, b)) x y = (a + x + 1) * (b + y + 1) ∧
    hilbBiPoly (chIdealCurve (a, b)) x y = b * x + a * y + (a + b - a * b) ∧
    1 - hrrChi (chIdealCurve (a, b)) = (a - 1) * (b - 1) ∧
    interQ (a, b) (1, 0) = b ∧
    interQ (a, b) (0, 1) = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold hilbBiPoly hrrChi chMul chLine toddQ picAdd picScale interQ
    simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.mul_add]
    have hxb : x * b = b * x := Int.mul_comm x b
    omega
  · unfold hilbBiPoly hrrChi chIdealCurve chSub chMul chLine toddQ picAdd picSub picScale interQ
    simp only [Int.zero_sub, Int.sub_self, Int.zero_mul, Int.mul_zero, Int.zero_add,
      Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · unfold hrrChi chIdealCurve chSub chMul chLine toddQ picAdd picSub picScale interQ
    simp only [Int.zero_sub, Int.sub_self, Int.mul_zero, Int.zero_add,
      Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg,
      Int.sub_mul, Int.mul_sub]
    omega
  · unfold interQ; simp only [Int.mul_zero, Int.mul_one, Int.zero_add]
  · unfold interQ; simp only [Int.mul_zero, Int.mul_one, Int.add_zero]

private lemma part2 (r c20 c21 : Int) (c10 c11 : PicQ) :
    let uF := chSub (chBundle r c10 c20) (chBundle r c11 c21)
    let CF := picSub c10 c11
    (∀ x y : Int, hilbBiPoly uF x y = CF.2 * x + CF.1 * y + hrrChi uF) ∧
    (∀ m n t : Int, (∀ x y : Int, hilbBiPoly uF x y = m * x + n * y + t) →
      CF = (n, m) ∧ hrrChi uF = t) ∧
    CF.2 = hilbBiPoly uF 1 0 - hilbBiPoly uF 0 0 ∧
    CF.1 = hilbBiPoly uF 0 1 - hilbBiPoly uF 0 0 := by
  intro uF CF
  have hrk : uF.rk = 0 := by
    change r - r = 0
    exact Int.sub_self r
  have hc1 : uF.c1 = CF := rfl
  have hlin : ∀ x y : Int, hilbBiPoly uF x y = CF.2 * x + CF.1 * y + hrrChi uF := by
    intro x y
    have h := hilbBiPoly_rk_zero uF hrk x y
    rw [hc1] at h
    exact h
  refine ⟨hlin, ?_, ?_, ?_⟩
  · intro m n t hEq
    have hcomb : ∀ x y : Int, CF.2 * x + CF.1 * y + hrrChi uF = m * x + n * y + t := by
      intro x y
      rw [← hlin x y]
      exact hEq x y
    exact support_unique_of_linear hcomb
  · rw [hlin 1 0, hlin 0 0]
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
    omega
  · rw [hlin 0 1, hlin 0 0]
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
    omega

private lemma chCycle_rk (cy : List (Nat × PicQ)) : (chCycle cy).rk = 0 := by
  induction cy with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, D⟩
    unfold chCycle chAdd chScale chIdealCurve chSub chLine
    simp only [Int.sub_self, Int.mul_zero, Int.zero_add]
    exact ih

private lemma chCycle_c1 (cy : List (Nat × PicQ)) : (chCycle cy).c1 = cycleClass cy := by
  induction cy with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, D⟩
    unfold chCycle cycleClass chAdd chScale chIdealCurve chSub chLine picAdd picSub picScale
    simp only [Int.zero_sub, Int.sub_neg, Int.zero_add]
    rw [ih]

private lemma cycleClass_nonneg (cy : List (Nat × PicQ))
    (heff : ∀ p ∈ cy, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    0 ≤ (cycleClass cy).1 ∧ 0 ≤ (cycleClass cy).2 := by
  induction cy with
  | nil =>
    unfold cycleClass
    exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | cons hd tl ih =>
    rcases hd with ⟨r, D⟩
    have hhd := heff (r, D) (List.Mem.head tl)
    have htl := ih (fun p hp => heff p (List.Mem.tail (r, D) hp))
    unfold cycleClass picAdd picScale
    have hr : (0 : Int) ≤ (r : Int) := Int.natCast_nonneg r
    have h1 : 0 ≤ (r : Int) * D.1 := Int.mul_nonneg hr hhd.1
    have h2 : 0 ≤ (r : Int) * D.2 := Int.mul_nonneg hr hhd.2
    exact ⟨Int.add_nonneg h1 htl.1, Int.add_nonneg h2 htl.2⟩

private lemma part3 (cy : List (Nat × PicQ)) (len : Int) :
    let u := chAdd (chCycle cy) (chZeroDim len)
    let D := cycleClass cy
    u.rk = 0 ∧
    u.c1 = D ∧
    (∀ x y : Int, hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u) ∧
    (∀ m n t : Int, (∀ x y : Int, hilbBiPoly u x y = m * x + n * y + t) →
      D = (n, m) ∧
      ((∀ p ∈ cy, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) → 0 ≤ n ∧ 0 ≤ m)) := by
  intro u D
  have hrk : u.rk = 0 := by
    change (chCycle cy).rk + 0 = 0
    rw [chCycle_rk cy, Int.add_zero]
  have hc1 : u.c1 = D := by
    change ((chCycle cy).c1.1 + 0, (chCycle cy).c1.2 + 0) = cycleClass cy
    rw [chCycle_c1 cy, Int.add_zero, Int.add_zero]
  have hlin : ∀ x y : Int, hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u := by
    intro x y
    have h := hilbBiPoly_rk_zero u hrk x y
    rw [hc1] at h
    exact h
  refine ⟨hrk, hc1, hlin, ?_⟩
  intro m n t hEq
  have hcomb : ∀ x y : Int, D.2 * x + D.1 * y + hrrChi u = m * x + n * y + t := by
    intro x y
    rw [← hlin x y]
    exact hEq x y
  have hD : D = (n, m) := (support_unique_of_linear hcomb).1
  refine ⟨hD, ?_⟩
  intro heff
  have hnn := cycleClass_nonneg cy heff
  change 0 ≤ D.1 ∧ 0 ≤ D.2 at hnn
  rw [hD] at hnn
  exact hnn

private lemma chMul_comm (u v : ChQ) : chMul u v = chMul v u := by
  apply chQ_ext
  · exact Int.mul_comm u.rk v.rk
  · unfold chMul picAdd picScale
    exact Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  · unfold chMul interQ
    dsimp only
    have h1 : u.c1.1 * v.c1.2 = v.c1.2 * u.c1.1 := Int.mul_comm _ _
    have h2 : u.c1.2 * v.c1.1 = v.c1.1 * u.c1.2 := Int.mul_comm _ _
    omega

private lemma chMul_assoc (u v w : ChQ) : chMul (chMul u v) w = chMul u (chMul v w) := by
  apply chQ_ext
  · exact Int.mul_assoc u.rk v.rk w.rk
  · unfold chMul picAdd picScale
    apply Prod.ext
    · simp only [Int.mul_add, Int.mul_assoc]
      have h1 : u.rk * (w.rk * v.c1.1) = w.rk * (u.rk * v.c1.1) := by
        rw [← Int.mul_assoc, Int.mul_comm u.rk w.rk, Int.mul_assoc]
      have h2 : v.rk * (w.rk * u.c1.1) = w.rk * (v.rk * u.c1.1) := by
        rw [← Int.mul_assoc, Int.mul_comm v.rk w.rk, Int.mul_assoc]
      omega
    · simp only [Int.mul_add, Int.mul_assoc]
      have h1 : u.rk * (w.rk * v.c1.2) = w.rk * (u.rk * v.c1.2) := by
        rw [← Int.mul_assoc, Int.mul_comm u.rk w.rk, Int.mul_assoc]
      have h2 : v.rk * (w.rk * u.c1.2) = w.rk * (v.rk * u.c1.2) := by
        rw [← Int.mul_assoc, Int.mul_comm v.rk w.rk, Int.mul_assoc]
      omega
  · unfold chMul interQ picAdd picScale
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have t1 : u.rk * (w.rk * v.ch2) = w.rk * (u.rk * v.ch2) := by
      rw [← Int.mul_assoc, Int.mul_comm u.rk w.rk, Int.mul_assoc]
    have t2 : u.rk * (v.c1.2 * w.c1.1) = v.c1.2 * (u.rk * w.c1.1) := by
      rw [← Int.mul_assoc, Int.mul_comm u.rk v.c1.2, Int.mul_assoc]
    have t3 : u.c1.1 * (v.rk * w.c1.2) = v.rk * (u.c1.1 * w.c1.2) := by
      rw [← Int.mul_assoc, Int.mul_comm u.c1.1 v.rk, Int.mul_assoc]
    have t4 : u.c1.1 * (w.rk * v.c1.2) = w.rk * (u.c1.1 * v.c1.2) := by
      rw [← Int.mul_assoc, Int.mul_comm u.c1.1 w.rk, Int.mul_assoc]
    have t5 : u.c1.2 * (v.rk * w.c1.1) = v.rk * (u.c1.2 * w.c1.1) := by
      rw [← Int.mul_assoc, Int.mul_comm u.c1.2 v.rk, Int.mul_assoc]
    have t6 : u.c1.2 * (w.rk * v.c1.1) = w.rk * (u.c1.2 * v.c1.1) := by
      rw [← Int.mul_assoc, Int.mul_comm u.c1.2 w.rk, Int.mul_assoc]
    have t7 : v.rk * (w.rk * u.ch2) = w.rk * (v.rk * u.ch2) := by
      rw [← Int.mul_assoc, Int.mul_comm v.rk w.rk, Int.mul_assoc]
    omega

private lemma chMul_one (u : ChQ) : chMul u (chLine (0, 0)) = u := by
  apply chQ_ext
  · exact Int.mul_one u.rk
  · unfold chMul chLine picAdd picScale
    simp only [Int.mul_zero, Int.one_mul, Int.zero_add]
  · unfold chMul chLine interQ
    simp only [Int.mul_zero, Int.one_mul, Int.zero_add]

private lemma chMul_chLine (D E : PicQ) :
    chMul (chLine D) (chLine E) = chLine (picAdd D E) := by
  apply chQ_ext
  · exact Int.mul_one 1
  · unfold chMul chLine picAdd picScale
    simp only [Int.one_mul]
    exact Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  · unfold chMul chLine picAdd interQ
    simp only [Int.one_mul, Int.add_mul, Int.mul_add]
    have h1 : D.2 * E.1 = E.1 * D.2 := Int.mul_comm _ _
    omega

private lemma part4 :
    (∀ u v : ChQ, chMul u v = chMul v u) ∧
    (∀ u v w : ChQ, chMul (chMul u v) w = chMul u (chMul v w)) ∧
    (∀ u : ChQ, chMul u (chLine (0, 0)) = u) ∧
    (∀ D E : PicQ, chMul (chLine D) (chLine E) = chLine (picAdd D E)) ∧
    (∀ (u : ChQ) (x1 y1 x2 y2 : Int),
        hilbBiPoly (chMul u (chLine (x1, y1))) x2 y2 = hilbBiPoly u (x1 + x2) (y1 + y2)) ∧
    (∀ D E : PicQ, interQ D E = interQ E D) ∧
    (∀ D : PicQ, interQ D D = 2 * (D.1 * D.2)) ∧
    (∀ D : PicQ, (∀ E : PicQ, interQ D E = 0) → D = (0, 0)) ∧
    (∀ D : PicQ, 2 * hilbBiPoly (chLine D) 0 0 = 2 + interQ D (picSub D canonicalQ)) := by
  refine ⟨chMul_comm, chMul_assoc, chMul_one, chMul_chLine, ?_, ?_, ?_, ?_, ?_⟩
  · intro u x1 y1 x2 y2
    unfold hilbBiPoly
    rw [chMul_assoc, chMul_chLine]
    rfl
  · intro D E
    unfold interQ
    have h1 : D.1 * E.2 = E.2 * D.1 := Int.mul_comm _ _
    have h2 : D.2 * E.1 = E.1 * D.2 := Int.mul_comm _ _
    omega
  · intro D
    unfold interQ
    have h1 : D.2 * D.1 = D.1 * D.2 := Int.mul_comm _ _
    omega
  · intro D h0
    have h1 := h0 (1, 0)
    have h2 := h0 (0, 1)
    unfold interQ at h1 h2
    simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero] at h1 h2
    exact Prod.ext h2 h1
  · intro D
    unfold hilbBiPoly hrrChi chMul chLine toddQ interQ picAdd picSub picScale canonicalQ
    simp only [Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add,
      Int.add_zero, Int.sub_neg, Int.mul_add]
    have h1 : D.2 * D.1 = D.1 * D.2 := Int.mul_comm _ _
    omega

theorem OMA.solution : type_of% @OMA.S_mo_394882.main :=
  ⟨part1, part2, part3, part4⟩
