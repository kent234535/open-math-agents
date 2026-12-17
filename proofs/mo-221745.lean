import OMAStatements.S_mo_221745

namespace OMA.S_mo_221745

private theorem v2_odd_spec (n : Nat) (hn : 1 ≤ n) :
    2 ^ v2Nat n * oddPartNat n = n ∧ oddPartNat n % 2 = 1 := by
  have hne0 : n ≠ 0 := Nat.ne_of_gt hn
  have hlt2 : n % 2 < 2 := Nat.mod_lt n (by decide)
  cases hm : n % 2 with
  | zero =>
    have hnot : ¬ (n = 0 ∨ n % 2 = 1) := by
      intro h
      cases h with
      | inl h0 => exact hne0 h0
      | inr h1 => rw [hm] at h1; cases h1
    have h2div : 2 * (n / 2) = n := by
      have h := Nat.div_add_mod n 2
      rw [hm, Nat.add_zero] at h
      exact h
    have hdiv_pos : 1 ≤ n / 2 := by
      cases hq : n / 2 with
      | zero => rw [hq, Nat.mul_zero] at h2div; exact absurd h2div.symm hne0
      | succ _ => exact Nat.succ_pos _
    have ⟨hrec, hodd⟩ := v2_odd_spec (n / 2) hdiv_pos
    have hv : v2Nat n = 1 + v2Nat (n / 2) := by
      rw [v2Nat, dif_neg hnot]
    have ho : oddPartNat n = oddPartNat (n / 2) := by
      rw [oddPartNat, dif_neg hnot]
    rw [hv, ho]
    refine ⟨?_, hodd⟩
    rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (2 ^ v2Nat (n / 2)) 2,
        Nat.mul_assoc, hrec, h2div]
  | succ r =>
    cases r with
    | zero =>
      have hcond : n = 0 ∨ n % 2 = 1 := Or.inr hm
      have hv : v2Nat n = 0 := by rw [v2Nat, dif_pos hcond]
      have ho : oddPartNat n = n := by rw [oddPartNat, dif_pos hcond]
      rw [hv, ho, Nat.pow_zero, Nat.one_mul]
      exact ⟨rfl, hm⟩
    | succ r' =>
      rw [hm] at hlt2
      exact absurd hlt2 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))))
termination_by n
decreasing_by
  exact Nat.div_lt_self hn (by decide)

private theorem v2_unique :
    ∀ v1 v2 m1 m2 : Nat,
      2 ^ v1 * m1 = 2 ^ v2 * m2 → m1 % 2 = 1 → m2 % 2 = 1 → v1 = v2 ∧ m1 = m2
  | 0, 0, m1, m2, heq, _, _ => by
    simp only [Nat.pow_zero, Nat.one_mul] at heq
    exact ⟨rfl, heq⟩
  | 0, v2 + 1, m1, m2, heq, hm1, _ => by
    simp only [Nat.pow_zero, Nat.one_mul] at heq
    have hmod : m1 % 2 = 0 := by
      rw [heq, Nat.pow_succ, Nat.mul_comm (2 ^ v2) 2, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hm1] at hmod
    cases hmod
  | v1 + 1, 0, m1, m2, heq, _, hm2 => by
    simp only [Nat.pow_zero, Nat.one_mul] at heq
    have hmod : m2 % 2 = 0 := by
      rw [← heq, Nat.pow_succ, Nat.mul_comm (2 ^ v1) 2, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hm2] at hmod
    cases hmod
  | v1 + 1, v2 + 1, m1, m2, heq, hm1, hm2 => by
    have heq' : 2 * (2 ^ v1 * m1) = 2 * (2 ^ v2 * m2) := by
      have h1 : 2 ^ (v1 + 1) * m1 = 2 * (2 ^ v1 * m1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ v1) 2, Nat.mul_assoc]
      have h2 : 2 ^ (v2 + 1) * m2 = 2 * (2 ^ v2 * m2) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ v2) 2, Nat.mul_assoc]
      rw [← h1, ← h2, heq]
    have hcancel : 2 ^ v1 * m1 = 2 ^ v2 * m2 := Nat.eq_of_mul_eq_mul_left (by decide) heq'
    have ⟨hv, hm⟩ := v2_unique v1 v2 m1 m2 hcancel hm1 hm2
    exact ⟨congrArg Nat.succ hv, hm⟩

private theorem natSum_v2_map :
    ∀ xs : List Nat, (∀ x ∈ xs, 1 ≤ x) →
      natSum (xs.map (fun a => 2 ^ v2Nat a * oddPartNat a)) = natSum xs
  | [], _ => rfl
  | x :: xs, hall => by
    have hx := (v2_odd_spec x (hall x (List.Mem.head xs))).1
    have ih := natSum_v2_map xs (fun y hy => hall y (List.Mem.tail x hy))
    simp only [List.map_cons, natSum, hx, ih]

private theorem part1_hypergeom_v2 :
    (∀ n : Nat, 1 ≤ n →
      2 ^ v2Nat n * oddPartNat n = n ∧
      oddPartNat n % 2 = 1 ∧
      ∀ v m : Nat, 2 ^ v * m = n → m % 2 = 1 → v = v2Nat n ∧ m = oddPartNat n) ∧
    (∀ as bs : List Nat,
      (∀ a ∈ as, 1 ≤ a) → (∀ b ∈ bs, 1 ≤ b) →
      natSum as = natSum bs →
      natSum (as.map (fun a => 2 ^ v2Nat a * oddPartNat a)) =
      natSum (bs.map (fun b => 2 ^ v2Nat b * oddPartNat b))) := by
  constructor
  · intro n hn
    have ⟨hfac, hodd⟩ := v2_odd_spec n hn
    refine ⟨hfac, hodd, ?_⟩
    intro v m heq hm
    exact v2_unique v (v2Nat n) m (oddPartNat n) (heq.trans hfac.symm) hm hodd
  · intro as bs has hbs hbal
    rw [natSum_v2_map as has, natSum_v2_map bs hbs, hbal]

private theorem int_mod2_cases (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by
  have hnn : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
  have hlt : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
  cases hm : x % 2 with
  | ofNat k =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k' =>
      cases k' with
      | zero => exact Or.inr rfl
      | succ k'' =>
        rw [hm] at hlt
        have hltNat : k'' + 2 < 2 := Int.ofNat_lt.mp hlt
        exact absurd hltNat (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k''))))
  | negSucc k =>
    rw [hm] at hnn
    cases hnn

private theorem redInt2_add (x y : Int) : redInt2 (x + y) = xor (redInt2 x) (redInt2 y) := by
  unfold redInt2
  rw [Int.add_emod]
  cases int_mod2_cases x with
  | inl hx =>
    cases int_mod2_cases y with
    | inl hy => rw [hx, hy]; decide
    | inr hy => rw [hx, hy]; decide
  | inr hx =>
    cases int_mod2_cases y with
    | inl hy => rw [hx, hy]; decide
    | inr hy => rw [hx, hy]; decide

private theorem redInt2_sub (x y : Int) : redInt2 (x - y) = xor (redInt2 x) (redInt2 y) := by
  unfold redInt2
  rw [Int.sub_emod]
  cases int_mod2_cases x with
  | inl hx =>
    cases int_mod2_cases y with
    | inl hy => rw [hx, hy]; decide
    | inr hy => rw [hx, hy]; decide
  | inr hx =>
    cases int_mod2_cases y with
    | inl hy => rw [hx, hy]; decide
    | inr hy => rw [hx, hy]; decide

private theorem redInt2_mul (x y : Int) : redInt2 (x * y) = (redInt2 x && redInt2 y) := by
  unfold redInt2
  rw [Int.mul_emod]
  cases int_mod2_cases x with
  | inl hx =>
    cases int_mod2_cases y with
    | inl hy => rw [hx, hy]; decide
    | inr hy => rw [hx, hy]; decide
  | inr hx =>
    cases int_mod2_cases y with
    | inl hy => rw [hx, hy]; decide
    | inr hy => rw [hx, hy]; decide

private theorem bool_dot_assoc (a1 a2 b1 b2 b3 b4 c1 c2 : Bool) :
    xor (xor (a1 && b1) (a2 && b3) && c1) (xor (a1 && b2) (a2 && b4) && c2) =
    xor (a1 && xor (b1 && c1) (b2 && c2)) (a2 && xor (b3 && c1) (b4 && c2)) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
  cases b3 <;> cases b4 <;> cases c1 <;> cases c2 <;> rfl

private theorem mat2F2_mul_assoc :
    ∀ A B C : Mat2F2, mat2F2Mul (mat2F2Mul A B) C = mat2F2Mul A (mat2F2Mul B C) := by
  intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩
  simp only [mat2F2Mul, bool_dot_assoc]

private theorem mat2F2_id_mul : ∀ A : Mat2F2, mat2F2Mul mat2F2Id A = A := by
  intro ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

private theorem mat2F2_mul_id : ∀ A : Mat2F2, mat2F2Mul A mat2F2Id = A := by
  intro ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

private theorem mat2F2_inv_comm :
    ∀ P Q : Mat2F2, mat2F2Mul P Q = mat2F2Id → mat2F2Mul Q P = mat2F2Id := by
  intro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
  cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;> decide

private theorem mat2F2_tr_mul_comm :
    ∀ A B : Mat2F2, mat2F2Tr (mat2F2Mul A B) = mat2F2Tr (mat2F2Mul B A) := by
  intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private theorem mat2F2_det_mul :
    ∀ A B : Mat2F2, mat2F2Det (mat2F2Mul A B) = (mat2F2Det A && mat2F2Det B) := by
  intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private theorem part2_mod2_reduction :
    (redMat2 mat2ZId = mat2F2Id) ∧
    (∀ A B : Mat2Z, redMat2 (mat2ZMul A B) = mat2F2Mul (redMat2 A) (redMat2 B)) ∧
    (∀ A : Mat2Z, mat2F2Tr (redMat2 A) = redInt2 (mat2ZTr A) ∧
                  mat2F2Det (redMat2 A) = redInt2 (mat2ZDet A)) ∧
    (∀ P Q A : Mat2F2, mat2F2Mul P Q = mat2F2Id →
      mat2F2Tr (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Tr A ∧
      mat2F2Det (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Det A) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro A B
    simp only [redMat2, mat2ZMul, mat2F2Mul, redInt2_add, redInt2_mul]
  · intro A
    simp only [redMat2, mat2ZTr, mat2ZDet, mat2F2Tr, mat2F2Det, redInt2_add, redInt2_sub, redInt2_mul]
    exact ⟨trivial, trivial⟩
  · intro P Q A hPQ
    have hQP : mat2F2Mul Q P = mat2F2Id := mat2F2_inv_comm P Q hPQ
    constructor
    · rw [mat2F2_tr_mul_comm (mat2F2Mul P A) Q, ← mat2F2_mul_assoc, hQP, mat2F2_id_mul]
    · rw [mat2F2_det_mul, mat2F2_det_mul, Bool.and_assoc, Bool.and_comm (mat2F2Det A) (mat2F2Det Q),
          ← Bool.and_assoc, ← mat2F2_det_mul, hPQ]
      simp only [mat2F2Det, mat2F2Id, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.true_and]

private theorem part3_gl2f2_classification :
    ∀ M : Mat2F2, mat2F2Det M = true →
      (mat2F2Tr M = false → mat2F2Mul M M = mat2F2Id) ∧
      (mat2F2Tr M = true → M ≠ mat2F2Id ∧ mat2F2Pow M 3 = mat2F2Id) ∧
      mat2F2Pow M 6 = mat2F2Id := by
  intro ⟨m1, m2, m3, m4⟩
  cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> decide

private theorem part4_residual_image (G : Type) (mulG : G → G → G) (rhoBar : G → Mat2F2)
    (hhom : ∀ g h : G, rhoBar (mulG g h) = mat2F2Mul (rhoBar g) (rhoBar h))
    (hdet : ∀ g : G, mat2F2Det (rhoBar g) = true) :
    ((∀ g : G, mat2F2Tr (rhoBar g) = false) →
      (∀ g : G, mat2F2Mul (rhoBar g) (rhoBar g) = mat2F2Id) ∧
      (∀ g h : G, mat2F2Mul (rhoBar g) (rhoBar h) = mat2F2Mul (rhoBar h) (rhoBar g))) ∧
    (∀ g : G, mat2F2Tr (rhoBar g) = true →
      rhoBar g ≠ mat2F2Id ∧ mat2F2Pow (rhoBar g) 3 = mat2F2Id) := by
  constructor
  · intro heven
    have hsq : ∀ g : G, mat2F2Mul (rhoBar g) (rhoBar g) = mat2F2Id :=
      fun g => (part3_gl2f2_classification (rhoBar g) (hdet g)).1 (heven g)
    refine ⟨hsq, ?_⟩
    intro g h
    have hgh : mat2F2Mul (mat2F2Mul (rhoBar g) (rhoBar h)) (mat2F2Mul (rhoBar g) (rhoBar h)) = mat2F2Id := by
      rw [← hhom g h]
      exact hsq (mulG g h)
    have hstep1 : mat2F2Mul (rhoBar g) (mat2F2Mul (rhoBar h) (mat2F2Mul (rhoBar g) (rhoBar h))) = mat2F2Id := by
      rw [← mat2F2_mul_assoc]
      exact hgh
    have hstep2 : mat2F2Mul (rhoBar h) (mat2F2Mul (rhoBar g) (rhoBar h)) = rhoBar g := by
      have hmul := congrArg (mat2F2Mul (rhoBar g)) hstep1
      rw [← mat2F2_mul_assoc, hsq g, mat2F2_id_mul, mat2F2_mul_id] at hmul
      exact hmul
    have hstep3 := congrArg (fun X => mat2F2Mul X (rhoBar h)) hstep2
    rw [mat2F2_mul_assoc, mat2F2_mul_assoc, hsq h, mat2F2_mul_id] at hstep3
    exact hstep3.symm
  · intro g hodd
    exact (part3_gl2f2_classification (rhoBar g) (hdet g)).2.1 hodd

end OMA.S_mo_221745

theorem OMA.solution : type_of% @OMA.S_mo_221745.main :=
  ⟨OMA.S_mo_221745.part1_hypergeom_v2,
   OMA.S_mo_221745.part2_mod2_reduction,
   OMA.S_mo_221745.part3_gl2f2_classification,
   OMA.S_mo_221745.part4_residual_image⟩
