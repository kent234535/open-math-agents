import OMAStatements.S_mo_297232

/-!
# Proof of Linear Sections of `Gr(V, 2)` (MathOverflow 297232)

Purely constructive proof (`[propext]`, zero `Classical.choice`, zero `Quot.sound`,
zero extra imports beyond `OMAStatements.S_mo_297232`).
-/

namespace OMA.P_mo_297232

open OMA.S_mo_297232

private theorem part1 (x y z : ChowGr24) :
    ChowGr24.add (ChowGr24.add x y) z = ChowGr24.add x (ChowGr24.add y z) ∧
    ChowGr24.add x y = ChowGr24.add y x ∧
    ChowGr24.mul (ChowGr24.mul x y) z = ChowGr24.mul x (ChowGr24.mul y z) ∧
    ChowGr24.mul x y = ChowGr24.mul y x ∧
    ChowGr24.mul schub1 x = x ∧
    ChowGr24.mul x (ChowGr24.add y z) = ChowGr24.add (ChowGr24.mul x y) (ChowGr24.mul x z) := by
  rcases x with ⟨x0, x1, x2, x11, x21, x22⟩
  rcases y with ⟨y0, y1, y2, y11, y21, y22⟩
  rcases z with ⟨z0, z1, z2, z11, z21, z22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [ChowGr24.add]; congr 1 <;> exact Int.add_assoc _ _ _
  · dsimp [ChowGr24.add]; congr 1 <;> exact Int.add_comm _ _
  · dsimp [ChowGr24.mul]; congr 1 <;> ((try simp only [Int.add_mul, Int.mul_add]); ac_rfl)
  · dsimp [ChowGr24.mul]; congr 1 <;> ac_rfl
  · dsimp [ChowGr24.mul, schub1]
    congr 1 <;> simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
  · dsimp [ChowGr24.mul, ChowGr24.add]
    congr 1 <;> (simp only [Int.add_mul, Int.mul_add]; try ac_rfl)

private theorem part2 :
    schub_s1.pow 2 = ChowGr24.add schub_s2 schub_s11 ∧
    schub_s1.pow 3 = ChowGr24.add schub_s21 schub_s21 ∧
    schub_s1.pow 4 = ChowGr24.add schub_s22 schub_s22 ∧
    ChowGr24.mul schub_s2 schub_s11 = ⟨0, 0, 0, 0, 0, 0⟩ ∧
    ChowGr24.mul schub_s2 schub_s2 = schub_s22 ∧
    ChowGr24.mul schub_s11 schub_s11 = schub_s22 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem part3 (c : PluckerVec Int)
    (h : ∀ p : PluckerVec Int, pluckerQuadric p = 0 → linearForm c p = 0) :
    c = ⟨0, 0, 0, 0, 0, 0⟩ := by
  have h12 : c.p12 = 0 := by
    have hv := h ⟨1, 0, 0, 0, 0, 0⟩ rfl
    dsimp [linearForm] at hv
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero] at hv
    exact hv
  have h13 : c.p13 = 0 := by
    have hv := h ⟨0, 1, 0, 0, 0, 0⟩ rfl
    dsimp [linearForm] at hv
    simp only [Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero] at hv
    exact hv
  have h14 : c.p14 = 0 := by
    have hv := h ⟨0, 0, 1, 0, 0, 0⟩ rfl
    dsimp [linearForm] at hv
    simp only [Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero] at hv
    exact hv
  have h23 : c.p23 = 0 := by
    have hv := h ⟨0, 0, 0, 1, 0, 0⟩ rfl
    dsimp [linearForm] at hv
    simp only [Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero] at hv
    exact hv
  have h24 : c.p24 = 0 := by
    have hv := h ⟨0, 0, 0, 0, 1, 0⟩ rfl
    dsimp [linearForm] at hv
    simp only [Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero] at hv
    exact hv
  have h34 : c.p34 = 0 := by
    have hv := h ⟨0, 0, 0, 0, 0, 1⟩ rfl
    dsimp [linearForm] at hv
    simp only [Int.mul_one, Int.mul_zero, Int.zero_add] at hv
    exact hv
  rcases c with ⟨c12, c13, c14, c23, c24, c34⟩
  dsimp at h12 h13 h14 h23 h24 h34
  subst h12 h13 h14 h23 h24 h34
  rfl

private theorem part4 :
    ∃ q1 q2 : PluckerVec Int,
      pluckerQuadric q1 = 0 ∧ pluckerQuadric q2 = 0 ∧
      q1.p13 = q1.p24 ∧ q1.p14 = 0 ∧ q1.p23 = 0 ∧ q1.p12 = q1.p34 ∧
      q2.p13 = q2.p24 ∧ q2.p14 = 0 ∧ q2.p23 = 0 ∧ q2.p12 = q2.p34 ∧
      q1 ≠ ⟨0, 0, 0, 0, 0, 0⟩ ∧ q2 ≠ ⟨0, 0, 0, 0, 0, 0⟩ ∧
      ∀ a b : Int, a ≠ 0 → b ≠ 0 →
        (⟨a * q1.p12, a * q1.p13, a * q1.p14, a * q1.p23, a * q1.p24, a * q1.p34⟩ : PluckerVec Int) ≠
        ⟨b * q2.p12, b * q2.p13, b * q2.p14, b * q2.p23, b * q2.p24, b * q2.p34⟩ := by
  let q1 : PluckerVec Int := ⟨1, 1, 0, 0, 1, 1⟩
  let q2 : PluckerVec Int := ⟨1, -1, 0, 0, -1, 1⟩
  refine ⟨q1, q2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    have hx := congrArg PluckerVec.p12 h
    cases hx
  · intro h
    have hx := congrArg PluckerVec.p12 h
    cases hx
  · intro a b ha _ heq
    have h1 : a * 1 = b * 1 := congrArg PluckerVec.p12 heq
    have h2 : a * 1 = b * (-1) := congrArg PluckerVec.p13 heq
    omega

private theorem part5 :
    (∀ p : PluckerVec Int, p.p23 = 0 → p.p24 = 0 → p.p34 = 0 → pluckerQuadric p = 0) ∧
    (∀ p : PluckerVec Int, p.p12 = 0 → p.p13 = 0 → p.p14 = 0 → pluckerQuadric p = 0) ∧
    (∀ p : PluckerVec Int,
      p.p23 = 0 → p.p24 = 0 → p.p34 = 0 →
      p.p12 = 0 → p.p13 = 0 → p.p14 = 0 →
      p = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    schub_s2 ≠ schub_s1.pow 3 ∧
    schub_s11 ≠ schub_s1.pow 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p h23 h24 h34
    dsimp [pluckerQuadric]
    rw [h23, h24, h34, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.sub_self, Int.add_zero]
  · intro p h12 h13 h14
    dsimp [pluckerQuadric]
    rw [h12, h13, h14, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.sub_self, Int.add_zero]
  · intro p h23 h24 h34 h12 h13 h14
    rcases p with ⟨p12, p13, p14, p23, p24, p34⟩
    dsimp at h23 h24 h34 h12 h13 h14
    subst h23 h24 h34 h12 h13 h14
    rfl
  · intro h
    have hx := congrArg ChowGr24.c2 h
    cases hx
  · intro h
    have hx := congrArg ChowGr24.c11 h
    cases hx

end OMA.P_mo_297232

/-- Complete proof of `OMA.S_mo_297232.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_297232.main :=
  ⟨OMA.P_mo_297232.part1,
   OMA.P_mo_297232.part2,
   OMA.P_mo_297232.part3,
   OMA.P_mo_297232.part4,
   OMA.P_mo_297232.part5⟩
