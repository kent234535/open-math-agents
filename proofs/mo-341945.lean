import OMAStatements.S_mo_341945

open OMA.S_mo_341945

private theorem den_pos (b : Nat) : (0 : Int) < (b + 1 : Int) := by
  omega

private theorem den_sub_pos (a den : Int) (h : a < den) :
    (((den - a).toNat - 1 : Nat) : Int) + 1 = den - a := by
  omega

private theorem int_mul_le_mul_of_pos_right {x y c : Int} (h : x ≤ y) (hc : 0 < c) :
    x * c ≤ y * c :=
  Int.mul_le_mul_of_nonneg_right h (by omega)

private theorem int_mul_lt_mul_of_pos_right {x y c : Int} (h : x < y) (hc : 0 < c) :
    x * c < y * c :=
  Int.mul_lt_mul_of_pos_right h hc

private theorem int_lt_of_mul_lt_mul_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) :
    x < y :=
  if hxy : x < y then hxy
  else
    have hyx : y ≤ x := by omega
    have hmul : y * c ≤ x * c := int_mul_le_mul_of_pos_right hyx hc
    by omega

private theorem int_eq_of_mul_eq_mul_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) :
    x = y :=
  if hlt : x < y then
    have := int_mul_lt_mul_of_pos_right hlt hc
    by omega
  else if hgt : y < x then
    have := int_mul_lt_mul_of_pos_right hgt hc
    by omega
  else by omega

private theorem int_sq_nonneg (s : Int) : 0 ≤ s * s :=
  if hs : 0 ≤ s then
    Int.mul_nonneg hs hs
  else by
    have hns : 0 ≤ -s := by omega
    have hmul : 0 ≤ (-s) * (-s) := Int.mul_nonneg hns hns
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem rayEq_refl (x : LiftedRay) : rayEq x x := by
  cases x with
  | mk s c =>
    cases c with
    | horiz => exact ⟨rfl, trivial⟩
    | slope a b => exact ⟨rfl, rfl⟩

private theorem rayEq_trans {x y z : LiftedRay} (hxy : rayEq x y) (hyz : rayEq y z) :
    rayEq x z := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  cases z with | mk sz cz =>
  rcases hxy with ⟨hsxy, hcxy⟩
  rcases hyz with ⟨hsyz, hcyz⟩
  dsimp only at hsxy hsyz hcxy hcyz
  have hsxz : sx = sz := by omega
  cases cx <;> cases cy <;> cases cz
  · exact ⟨hsxz, trivial⟩
  · exact False.elim hcyz
  · exact False.elim hcxy
  · exact False.elim hcxy
  · exact False.elim hcxy
  · exact False.elim hcxy
  · exact False.elim hcyz
  · rename_i a₁ b₁ a₂ b₂ a₃ b₃
    refine ⟨hsxz, ?_⟩
    dsimp only
    have h1 : a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) = a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) := by
      rw [hcxy]
    have h2 : a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) = a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) := by
      rw [hcyz]
    have h3 : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) = a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
      have hl : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) = a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((b₃ + 1 : Int)) ((b₂ + 1 : Int)), ← Int.mul_assoc]
      have hm : a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) = a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((b₁ + 1 : Int)) ((b₃ + 1 : Int)), ← Int.mul_assoc]
      have hr : a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) = a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((b₂ + 1 : Int)) ((b₁ + 1 : Int)), ← Int.mul_assoc]
      rw [hl, h1, hm, h2, hr]
    exact int_eq_of_mul_eq_mul_pos (den_pos b₂) h3

private theorem rayLt_trans {x y z : LiftedRay} (hxy : rayLt x y) (hyz : rayLt y z) :
    rayLt x z := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  cases z with | mk sz cz =>
  rcases hxy with hlt1 | ⟨heq1, hc1⟩
  · rcases hyz with hlt2 | ⟨heq2, _⟩
    · dsimp only at hlt1 hlt2; exact Or.inl (by dsimp only; omega)
    · dsimp only at hlt1 heq2; exact Or.inl (by dsimp only; omega)
  · rcases hyz with hlt2 | ⟨heq2, hc2⟩
    · dsimp only at heq1 hlt2; exact Or.inl (by dsimp only; omega)
    · dsimp only at heq1 heq2 hc1 hc2
      refine Or.inr ⟨by dsimp only; omega, ?_⟩
      cases cx <;> cases cy <;> cases cz
      · exact False.elim hc1
      · exact False.elim hc1
      · exact False.elim hc2
      · exact trivial
      · exact False.elim hc1
      · exact False.elim hc1
      · exact False.elim hc2
      · rename_i a₁ b₁ a₂ b₂ a₃ b₃
        have h1 : a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) < a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) :=
          int_mul_lt_mul_of_pos_right hc1 (den_pos b₃)
        have h2 : a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) < a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) :=
          int_mul_lt_mul_of_pos_right hc2 (den_pos b₁)
        have h3 : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) < a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
          have hl : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) = a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((b₃ + 1 : Int)) ((b₂ + 1 : Int)), ← Int.mul_assoc]
          have hm : a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) = a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((b₁ + 1 : Int)) ((b₃ + 1 : Int)), ← Int.mul_assoc]
          have hr : a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) = a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((b₂ + 1 : Int)) ((b₁ + 1 : Int)), ← Int.mul_assoc]
          omega
        exact int_lt_of_mul_lt_mul_pos (den_pos b₂) h3

private theorem rayLt_of_rayLt_of_rayEq {x y z : LiftedRay} (hxy : rayLt x y) (hyz : rayEq y z) :
    rayLt x z := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  cases z with | mk sz cz =>
  rcases hyz with ⟨hsyz, hcyz⟩
  dsimp only at hsyz hcyz
  rcases hxy with hlt1 | ⟨heq1, hc1⟩
  · dsimp only at hlt1; exact Or.inl (by dsimp only; omega)
  · dsimp only at heq1 hc1
    refine Or.inr ⟨by dsimp only; omega, ?_⟩
    cases cx <;> cases cy <;> cases cz
    · exact False.elim hc1
    · exact False.elim hc1
    · exact False.elim hcyz
    · exact trivial
    · exact False.elim hc1
    · exact False.elim hc1
    · exact False.elim hcyz
    · rename_i a₁ b₁ a₂ b₂ a₃ b₃
      have h1 : a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) < a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) :=
        int_mul_lt_mul_of_pos_right hc1 (den_pos b₃)
      have h2 : a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) = a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) := by
        rw [hcyz]
      have h3 : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) < a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
        have hl : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) = a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) := by
          rw [Int.mul_assoc, Int.mul_comm ((b₃ + 1 : Int)) ((b₂ + 1 : Int)), ← Int.mul_assoc]
        have hm : a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) = a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) := by
          rw [Int.mul_assoc, Int.mul_comm ((b₁ + 1 : Int)) ((b₃ + 1 : Int)), ← Int.mul_assoc]
        have hr : a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) = a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
          rw [Int.mul_assoc, Int.mul_comm ((b₂ + 1 : Int)) ((b₁ + 1 : Int)), ← Int.mul_assoc]
        omega
      exact int_lt_of_mul_lt_mul_pos (den_pos b₂) h3

private theorem rayLt_of_rayEq_of_rayLt {x y z : LiftedRay} (hxy : rayEq x y) (hyz : rayLt y z) :
    rayLt x z := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  cases z with | mk sz cz =>
  rcases hxy with ⟨hsxy, hcxy⟩
  dsimp only at hsxy hcxy
  rcases hyz with hlt2 | ⟨heq2, hc2⟩
  · dsimp only at hlt2; exact Or.inl (by dsimp only; omega)
  · dsimp only at heq2 hc2
    refine Or.inr ⟨by dsimp only; omega, ?_⟩
    cases cx <;> cases cy <;> cases cz
    · exact False.elim hc2
    · exact trivial
    · exact False.elim hcxy
    · exact False.elim hcxy
    · exact False.elim hcxy
    · exact False.elim hcxy
    · exact False.elim hc2
    · rename_i a₁ b₁ a₂ b₂ a₃ b₃
      have h1 : a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) = a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) := by
        rw [hcxy]
      have h2 : a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) < a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) :=
        int_mul_lt_mul_of_pos_right hc2 (den_pos b₁)
      have h3 : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) < a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
        have hl : a₁ * (b₃ + 1 : Int) * (b₂ + 1 : Int) = a₁ * (b₂ + 1 : Int) * (b₃ + 1 : Int) := by
          rw [Int.mul_assoc, Int.mul_comm ((b₃ + 1 : Int)) ((b₂ + 1 : Int)), ← Int.mul_assoc]
        have hm : a₂ * (b₁ + 1 : Int) * (b₃ + 1 : Int) = a₂ * (b₃ + 1 : Int) * (b₁ + 1 : Int) := by
          rw [Int.mul_assoc, Int.mul_comm ((b₁ + 1 : Int)) ((b₃ + 1 : Int)), ← Int.mul_assoc]
        have hr : a₃ * (b₂ + 1 : Int) * (b₁ + 1 : Int) = a₃ * (b₁ + 1 : Int) * (b₂ + 1 : Int) := by
          rw [Int.mul_assoc, Int.mul_comm ((b₂ + 1 : Int)) ((b₁ + 1 : Int)), ← Int.mul_assoc]
        omega
      exact int_lt_of_mul_lt_mul_pos (den_pos b₂) h3

private theorem rayLe_trans {x y z : LiftedRay} (hxy : rayLe x y) (hyz : rayLe y z) :
    rayLe x z := by
  rcases hxy with hlt1 | heq1
  · rcases hyz with hlt2 | heq2
    · exact Or.inl (rayLt_trans hlt1 hlt2)
    · exact Or.inl (rayLt_of_rayLt_of_rayEq hlt1 heq2)
  · rcases hyz with hlt2 | heq2
    · exact Or.inl (rayLt_of_rayEq_of_rayLt heq1 hlt2)
    · exact Or.inr (rayEq_trans heq1 heq2)

private theorem sheet_le_of_rayLe {x y : LiftedRay} (h : rayLe x y) : x.sheet ≤ y.sheet := by
  rcases h with hlt | heq
  · rcases hlt with hs | ⟨hs, _⟩ <;> omega
  · have hs : x.sheet = y.sheet := heq.1
    omega

private theorem shift1_add (d₁ d₂ : Int) (x : LiftedRay) :
    shift1 d₁ (shift1 d₂ x) = shift1 (d₁ + d₂) x := by
  cases x with | mk s c =>
  simp only [shift1]
  congr 1
  omega

private theorem shift1_rayEq {d : Int} {x y : LiftedRay} (h : rayEq x y) :
    rayEq (shift1 d x) (shift1 d y) := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  rcases h with ⟨hs, hc⟩
  dsimp only at hs hc
  refine ⟨?_, hc⟩
  simp only [shift1]
  omega

private theorem twistGammaPow_shift1 (q d : Int) (x : LiftedRay) :
    twistGammaPow q (shift1 d x) = shift1 d (twistGammaPow q x) := by
  cases x with | mk s c =>
  cases c <;> rfl

private theorem twistC_shift1 (d : Int) (x : LiftedRay) :
    twistC (shift1 d x) = shift1 d (twistC x) := by
  cases x with | mk s c =>
  cases c with
  | horiz => rfl
  | slope a b =>
    simp only [shift1, twistC]
    split
    · rfl
    · split
      · congr 1; dsimp only; omega
      · congr 1; dsimp only; omega

private theorem stab_shift1 (q d : Int) (x : LiftedRay) :
    stab q (shift1 d x) = shift1 d (stab q x) := by
  simp only [stab, twistGammaPow_shift1, twistC_shift1]

private theorem iterRay_shift1 (q d : Int) :
    ∀ (m : Nat) (x : LiftedRay), iterRay (stab q) m (shift1 d x) = shift1 d (iterRay (stab q) m x)
  | 0, _ => rfl
  | m + 1, x => by
    simp only [iterRay, iterRay_shift1 q d m x, stab_shift1]

private theorem iterRay_add (f : LiftedRay → LiftedRay) (m : Nat) :
    ∀ (n : Nat) (x : LiftedRay), iterRay f (n + m) x = iterRay f n (iterRay f m x)
  | 0, _ => by simp only [Nat.zero_add, iterRay]
  | n + 1, x => by
    rw [Nat.succ_add, iterRay, iterRay, iterRay_add f m n x]

private theorem twistGammaPow_rayEq (q : Int) {x y : LiftedRay} (h : rayEq x y) :
    rayEq (twistGammaPow q x) (twistGammaPow q y) := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  rcases h with ⟨hs, hc⟩
  dsimp only at hs hc
  cases cx <;> cases cy
  · exact ⟨hs, trivial⟩
  · exact False.elim hc
  · exact False.elim hc
  · rename_i a₁ b₁ a₂ b₂
    refine ⟨hs, ?_⟩
    dsimp only [twistGammaPow]
    rw [Int.add_mul, Int.add_mul, hc]
    have hcomm : q * (b₁ + 1 : Int) * (b₂ + 1 : Int) = q * (b₂ + 1 : Int) * (b₁ + 1 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((b₁ + 1 : Int)) ((b₂ + 1 : Int)), ← Int.mul_assoc]
    rw [hcomm]

private theorem twistGammaPow_rayLt (q : Int) {x y : LiftedRay} (h : rayLt x y) :
    rayLt (twistGammaPow q x) (twistGammaPow q y) := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  rcases h with hlt | ⟨heq, hc⟩
  · dsimp only at hlt
    cases cx <;> cases cy <;> exact Or.inl hlt
  · dsimp only at heq hc
    cases cx <;> cases cy
    · exact False.elim hc
    · exact Or.inr ⟨heq, trivial⟩
    · exact False.elim hc
    · rename_i a₁ b₁ a₂ b₂
      refine Or.inr ⟨heq, ?_⟩
      dsimp only [twistGammaPow]
      rw [Int.add_mul, Int.add_mul]
      have hcomm : q * (b₁ + 1 : Int) * (b₂ + 1 : Int) = q * (b₂ + 1 : Int) * (b₁ + 1 : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((b₁ + 1 : Int)) ((b₂ + 1 : Int)), ← Int.mul_assoc]
      omega

private theorem twistC_sheet_eq (x : LiftedRay) :
    (twistC x).sheet = x.sheet ∨ (twistC x).sheet = x.sheet + 1 := by
  cases x with | mk s c =>
  cases c with
  | horiz => exact Or.inl rfl
  | slope a b =>
    simp only [twistC]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · exact Or.inr rfl

private theorem twistC_rayEq {x y : LiftedRay} (h : rayEq x y) :
    rayEq (twistC x) (twistC y) := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  rcases h with ⟨hs, hc⟩
  dsimp only at hs hc
  cases cx <;> cases cy
  · exact ⟨hs, rfl⟩
  · exact False.elim hc
  · exact False.elim hc
  · rename_i a₁ b₁ a₂ b₂
    have hd₁ : (0 : Int) < (b₁ + 1 : Int) := den_pos b₁
    have hd₂ : (0 : Int) < (b₂ + 1 : Int) := den_pos b₂
    have hcommd : (b₁ + 1 : Int) * (b₂ + 1 : Int) = (b₂ + 1 : Int) * (b₁ + 1 : Int) :=
      Int.mul_comm _ _
    simp only [twistC]
    if h₁ : a₁ < (b₁ + 1 : Int) then
      have h₂ : a₂ < (b₂ + 1 : Int) := by
        have hm1 : a₁ * (b₂ + 1 : Int) < (b₁ + 1 : Int) * (b₂ + 1 : Int) :=
          int_mul_lt_mul_of_pos_right h₁ hd₂
        have hm2 : a₂ * (b₁ + 1 : Int) < (b₂ + 1 : Int) * (b₁ + 1 : Int) := by omega
        exact int_lt_of_mul_lt_mul_pos hd₁ hm2
      simp only [if_pos h₁, if_pos h₂]
      refine ⟨hs, ?_⟩
      dsimp only
      rw [den_sub_pos a₁ (b₁ + 1 : Int) h₁, den_sub_pos a₂ (b₂ + 1 : Int) h₂]
      rw [Int.mul_sub, Int.mul_sub, hc, Int.mul_comm a₁ a₂]
    else if h₁e : a₁ = (b₁ + 1 : Int) then
      have h₂e : a₂ = (b₂ + 1 : Int) := by
        have hm1 : a₁ * (b₂ + 1 : Int) = (b₁ + 1 : Int) * (b₂ + 1 : Int) := by rw [h₁e]
        have hm2 : a₂ * (b₁ + 1 : Int) = (b₂ + 1 : Int) * (b₁ + 1 : Int) := by omega
        exact int_eq_of_mul_eq_mul_pos hd₁ hm2
      have h₂n : ¬ (a₂ < (b₂ + 1 : Int)) := by omega
      simp only [if_neg h₁, if_pos h₁e, if_neg h₂n, if_pos h₂e]
      exact ⟨by dsimp only; omega, trivial⟩
    else
      have h₁g : (b₁ + 1 : Int) < a₁ := by omega
      have h₂g : (b₂ + 1 : Int) < a₂ := by
        have hm1 : (b₁ + 1 : Int) * (b₂ + 1 : Int) < a₁ * (b₂ + 1 : Int) :=
          int_mul_lt_mul_of_pos_right h₁g hd₂
        have hm2 : (b₂ + 1 : Int) * (b₁ + 1 : Int) < a₂ * (b₁ + 1 : Int) := by omega
        exact int_lt_of_mul_lt_mul_pos hd₁ hm2
      have h₂n : ¬ (a₂ < (b₂ + 1 : Int)) := by omega
      have h₂ne : ¬ (a₂ = (b₂ + 1 : Int)) := by omega
      simp only [if_neg h₁, if_neg h₁e, if_neg h₂n, if_neg h₂ne]
      refine ⟨by dsimp only; omega, ?_⟩
      dsimp only
      rw [den_sub_pos (b₁ + 1 : Int) a₁ h₁g, den_sub_pos (b₂ + 1 : Int) a₂ h₂g]
      rw [Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul,
        hc, Int.mul_comm a₁ a₂]

private theorem twistC_rayLt {x y : LiftedRay} (h : rayLt x y) :
    rayLt (twistC x) (twistC y) := by
  cases x with | mk sx cx =>
  cases y with | mk sy cy =>
  rcases h with hlt | ⟨heq, hc⟩
  · dsimp only at hlt
    if hgap : sx + 1 < sy then
      have hx := twistC_sheet_eq ⟨sx, cx⟩
      have hy := twistC_sheet_eq ⟨sy, cy⟩
      dsimp only at hx hy
      exact Or.inl (by omega)
    else
      have hsy : sy = sx + 1 := by omega
      subst hsy
      cases cx with
      | horiz =>
        have hx : (twistC ⟨sx, .horiz⟩).sheet = sx := rfl
        have hy := twistC_sheet_eq ⟨sx + 1, cy⟩
        dsimp only at hy
        exact Or.inl (by omega)
      | slope a₁ b₁ =>
        if h₁lt : a₁ < (b₁ + 1 : Int) then
          have hx : (twistC ⟨sx, .slope a₁ b₁⟩).sheet = sx := by
            simp only [twistC, if_pos h₁lt]
          have hy := twistC_sheet_eq ⟨sx + 1, cy⟩
          dsimp only at hy
          exact Or.inl (by omega)
        else if h₁eq : a₁ = (b₁ + 1 : Int) then
          simp only [twistC, if_neg h₁lt, if_pos h₁eq]
          cases cy with
          | horiz => exact Or.inr ⟨rfl, trivial⟩
          | slope a₂ b₂ =>
            if h₂lt : a₂ < (b₂ + 1 : Int) then
              simp only [if_pos h₂lt]
              exact Or.inr ⟨rfl, trivial⟩
            else if h₂eq : a₂ = (b₂ + 1 : Int) then
              simp only [if_neg h₂lt, if_pos h₂eq]
              exact Or.inl (by dsimp only; omega)
            else
              simp only [if_neg h₂lt, if_neg h₂eq]
              exact Or.inl (by dsimp only; omega)
        else
          have h₁g : (b₁ + 1 : Int) < a₁ := by omega
          simp only [twistC, if_neg h₁lt, if_neg h₁eq]
          cases cy with
          | horiz =>
            refine Or.inr ⟨rfl, ?_⟩
            dsimp only
            rw [den_sub_pos (b₁ + 1 : Int) a₁ h₁g]
            have hd₁ : (0 : Int) < (b₁ + 1 : Int) := den_pos b₁
            omega
          | slope a₂ b₂ =>
            if h₂lt : a₂ < (b₂ + 1 : Int) then
              simp only [if_pos h₂lt]
              refine Or.inr ⟨rfl, ?_⟩
              dsimp only
              rw [den_sub_pos (b₁ + 1 : Int) a₁ h₁g, den_sub_pos a₂ (b₂ + 1 : Int) h₂lt]
              have hd₁ : (0 : Int) < (b₁ + 1 : Int) := den_pos b₁
              have hd₂ : (0 : Int) < (b₂ + 1 : Int) := den_pos b₂
              have hmul1 : a₂ * (b₁ + 1 : Int) < (b₂ + 1 : Int) * (b₁ + 1 : Int) :=
                int_mul_lt_mul_of_pos_right h₂lt hd₁
              have hmul2 : (b₁ + 1 : Int) * (b₂ + 1 : Int) < a₁ * (b₂ + 1 : Int) :=
                int_mul_lt_mul_of_pos_right h₁g hd₂
              have hcomm1 : (b₁ + 1 : Int) * (b₂ + 1 : Int) = (b₂ + 1 : Int) * (b₁ + 1 : Int) :=
                Int.mul_comm _ _
              have hcomm2 : a₁ * a₂ = a₂ * a₁ := Int.mul_comm _ _
              rw [Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul]
              omega
            else if h₂eq : a₂ = (b₂ + 1 : Int) then
              simp only [if_neg h₂lt, if_pos h₂eq]
              exact Or.inl (by dsimp only; omega)
            else
              simp only [if_neg h₂lt, if_neg h₂eq]
              exact Or.inl (by dsimp only; omega)
  · dsimp only at heq hc
    subst heq
    cases cx <;> cases cy
    · exact False.elim hc
    · rename_i a₂ b₂
      simp only [twistC]
      if h₂lt : a₂ < (b₂ + 1 : Int) then
        simp only [if_pos h₂lt]
        refine Or.inr ⟨rfl, ?_⟩
        dsimp only
        rw [den_sub_pos a₂ (b₂ + 1 : Int) h₂lt]
        have hd₂ : (0 : Int) < (b₂ + 1 : Int) := den_pos b₂
        omega
      else if h₂eq : a₂ = (b₂ + 1 : Int) then
        simp only [if_neg h₂lt, if_pos h₂eq]
        exact Or.inl (by dsimp only; omega)
      else
        simp only [if_neg h₂lt, if_neg h₂eq]
        exact Or.inl (by dsimp only; omega)
    · exact False.elim hc
    · rename_i a₁ b₁ a₂ b₂
      have hd₁ : (0 : Int) < (b₁ + 1 : Int) := den_pos b₁
      have hd₂ : (0 : Int) < (b₂ + 1 : Int) := den_pos b₂
      have hcommd : (b₁ + 1 : Int) * (b₂ + 1 : Int) = (b₂ + 1 : Int) * (b₁ + 1 : Int) :=
        Int.mul_comm _ _
      simp only [twistC]
      if h₁ : a₁ < (b₁ + 1 : Int) then
        if h₂ : a₂ < (b₂ + 1 : Int) then
          simp only [if_pos h₁, if_pos h₂]
          refine Or.inr ⟨rfl, ?_⟩
          dsimp only
          rw [den_sub_pos a₁ (b₁ + 1 : Int) h₁, den_sub_pos a₂ (b₂ + 1 : Int) h₂]
          rw [Int.mul_sub, Int.mul_sub, Int.mul_comm a₁ a₂]
          omega
        else if h₂e : a₂ = (b₂ + 1 : Int) then
          simp only [if_pos h₁, if_neg h₂, if_pos h₂e]
          exact Or.inl (by dsimp only; omega)
        else
          simp only [if_pos h₁, if_neg h₂, if_neg h₂e]
          exact Or.inl (by dsimp only; omega)
      else if h₁e : a₁ = (b₁ + 1 : Int) then
        have h₂g : (b₂ + 1 : Int) < a₂ := by
          have hm1 : a₁ * (b₂ + 1 : Int) = (b₁ + 1 : Int) * (b₂ + 1 : Int) := by rw [h₁e]
          have hm2 : (b₂ + 1 : Int) * (b₁ + 1 : Int) < a₂ * (b₁ + 1 : Int) := by omega
          exact int_lt_of_mul_lt_mul_pos hd₁ hm2
        have h₂n : ¬ (a₂ < (b₂ + 1 : Int)) := by omega
        have h₂ne : ¬ (a₂ = (b₂ + 1 : Int)) := by omega
        simp only [if_neg h₁, if_pos h₁e, if_neg h₂n, if_neg h₂ne]
        exact Or.inr ⟨rfl, trivial⟩
      else
        have h₁g : (b₁ + 1 : Int) < a₁ := by omega
        have h₂g : (b₂ + 1 : Int) < a₂ := by
          have hm1 : (b₁ + 1 : Int) * (b₂ + 1 : Int) < a₁ * (b₂ + 1 : Int) :=
            int_mul_lt_mul_of_pos_right h₁g hd₂
          have hm2 : (b₂ + 1 : Int) * (b₁ + 1 : Int) < a₂ * (b₁ + 1 : Int) := by omega
          exact int_lt_of_mul_lt_mul_pos hd₁ hm2
        have h₂n : ¬ (a₂ < (b₂ + 1 : Int)) := by omega
        have h₂ne : ¬ (a₂ = (b₂ + 1 : Int)) := by omega
        simp only [if_neg h₁, if_neg h₁e, if_neg h₂n, if_neg h₂ne]
        refine Or.inr ⟨rfl, ?_⟩
        dsimp only
        rw [den_sub_pos (b₁ + 1 : Int) a₁ h₁g, den_sub_pos (b₂ + 1 : Int) a₂ h₂g]
        rw [Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul,
          Int.mul_comm a₁ a₂]
        omega

private theorem stab_rayEq (q : Int) {x y : LiftedRay} (h : rayEq x y) :
    rayEq (stab q x) (stab q y) :=
  twistC_rayEq (twistGammaPow_rayEq q h)

private theorem stab_rayLt (q : Int) {x y : LiftedRay} (h : rayLt x y) :
    rayLt (stab q x) (stab q y) :=
  twistC_rayLt (twistGammaPow_rayLt q h)

private theorem stab_rayLe (q : Int) {x y : LiftedRay} (h : rayLe x y) :
    rayLe (stab q x) (stab q y) := by
  rcases h with hlt | heq
  · exact Or.inl (stab_rayLt q hlt)
  · exact Or.inr (stab_rayEq q heq)

private theorem iterRay_rayEq (q : Int) :
    ∀ (m : Nat) {x y : LiftedRay}, rayEq x y → rayEq (iterRay (stab q) m x) (iterRay (stab q) m y)
  | 0, _, _, h => h
  | m + 1, _, _, h => stab_rayEq q (iterRay_rayEq q m h)

private theorem iterRay_rayLe (q : Int) :
    ∀ (m : Nat) {x y : LiftedRay}, rayLe x y → rayLe (iterRay (stab q) m x) (iterRay (stab q) m y)
  | 0, _, _, h => h
  | m + 1, _, _, h => stab_rayLe q (iterRay_rayLe q m h)

private theorem braid_relation (x : LiftedRay) :
    rayEq (twistGammaPow 1 (twistC (twistGammaPow 1 x)))
          (twistC (twistGammaPow 1 (twistC x))) := by
  cases x with | mk s c =>
  cases c with
  | horiz =>
    refine ⟨rfl, ?_⟩
    rfl
  | slope a b =>
    have hd : (0 : Int) < (b + 1 : Int) := den_pos b
    if ha0 : a < 0 then
      have h1 : a + 1 * (b + 1 : Int) < (b + 1 : Int) := by omega
      have h2 : a < (b + 1 : Int) := by omega
      simp only [twistGammaPow, twistC, if_pos h1, if_pos h2]
      have hden1 : ((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1 = -a := by
        omega
      have hden2 : ((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1 = (b + 1 : Int) - a := by
        omega
      have h3 : a + 1 * (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1) <
          (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1) := by
        omega
      simp only [if_pos h3]
      refine ⟨rfl, ?_⟩
      dsimp only
      have hden3 :
          (((((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1) -
            (a + 1 * (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) + 1 =
          -a := by
        omega
      rw [hden1, hden3, hden2]
      have hlhs : a + 1 * (b + 1 : Int) + 1 * -a = (b + 1 : Int) := by omega
      have hrhs : a + 1 * ((b + 1 : Int) - a) = (b + 1 : Int) := by omega
      rw [hlhs, hrhs]
    else if haeq : a = 0 then
      subst haeq
      have h1n : ¬ ((0 : Int) + 1 * (b + 1 : Int) < (b + 1 : Int)) := by omega
      have h1e : (0 : Int) + 1 * (b + 1 : Int) = (b + 1 : Int) := by omega
      have h2 : (0 : Int) < (b + 1 : Int) := by omega
      simp only [twistGammaPow, twistC, if_neg h1n, if_pos h1e, if_pos h2]
      have h3n : ¬ ((0 : Int) + 1 * (((((b + 1 : Int) - 0).toNat - 1 : Nat) : Int) + 1) <
          (((((b + 1 : Int) - 0).toNat - 1 : Nat) : Int) + 1)) := by
        omega
      have h3e : (0 : Int) + 1 * (((((b + 1 : Int) - 0).toNat - 1 : Nat) : Int) + 1) =
          (((((b + 1 : Int) - 0).toNat - 1 : Nat) : Int) + 1) := by
        omega
      simp only [if_neg h3n, if_pos h3e]
      exact ⟨rfl, trivial⟩
    else
      have hapos : 0 < a := by omega
      have h1n : ¬ (a + 1 * (b + 1 : Int) < (b + 1 : Int)) := by omega
      have h1ne : ¬ (a + 1 * (b + 1 : Int) = (b + 1 : Int)) := by omega
      simp only [twistGammaPow, twistC, if_neg h1n, if_neg h1ne]
      have hdenL : (((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1 = a := by
        omega
      if had : a < (b + 1 : Int) then
        simp only [if_pos had]
        have hden2 : ((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1 = (b + 1 : Int) - a := by
          omega
        have h3n : ¬ (a + 1 * (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1) <
            (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1)) := by
          omega
        have h3ne : ¬ (a + 1 * (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1) =
            (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1)) := by
          omega
        simp only [if_neg h3n, if_neg h3ne]
        refine ⟨rfl, ?_⟩
        dsimp only
        have hdenR :
            ((((a + 1 * (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1) -
              (((((b + 1 : Int) - a).toNat - 1 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1) =
            a := by
          omega
        rw [hdenL, hdenR, hden2]
        have hlhs : -(a + 1 * (b + 1 : Int)) + 1 * a = -(b + 1 : Int) := by omega
        have hrhs : -(a + 1 * ((b + 1 : Int) - a)) = -(b + 1 : Int) := by omega
        rw [hlhs, hrhs]
      else if haeqd : a = (b + 1 : Int) then
        simp only [if_neg had, if_pos haeqd]
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [hdenL]
        omega
      else
        have hagt : (b + 1 : Int) < a := by omega
        simp only [if_neg had, if_neg haeqd]
        have hden2 : (((a - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1 = a - (b + 1 : Int) := by
          omega
        have h3 : -a + 1 * ((((a - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) <
            ((((a - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) := by
          omega
        simp only [if_pos h3]
        refine ⟨rfl, ?_⟩
        dsimp only
        have hdenR :
            ((((((((a - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) -
              (-a + 1 * ((((a - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) =
            a := by
          omega
        rw [hdenL, hdenR, hden2]
        have hlhs : -(a + 1 * (b + 1 : Int)) + 1 * a = -(b + 1 : Int) := by omega
        have hrhs : -a + 1 * (a - (b + 1 : Int)) = -(b + 1 : Int) := by omega
        rw [hlhs, hrhs]

private theorem stab1_cube_step_neg_den (s a b : Int) (hd : 0 < b + 1)
    (hsum : a + (b + 1) < 0) :
    rayEq (iterRay (stab 1) 3 ⟨s, .slope a b.toNat⟩) (shift1 1 ⟨s, .slope a b.toNat⟩) := by
  have hb_eq : (b.toNat : Int) = b := by omega
  have h1 : a + 1 * ((b.toNat : Int) + 1) < (b.toNat : Int) + 1 := by omega
  simp only [iterRay, stab, twistGammaPow, twistC, shift1, if_pos h1]
  have hden1 : ((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1 = -a := by
    omega
  have h2 : a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) <
      (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) := by
    omega
  simp only [if_pos h2]
  have hden2 :
      (((((((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
        (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) =
      -a - (b + 1) := by
    omega
  have h3n : ¬ (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) +
      1 * (((((((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
        (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) <
      (((((((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
        (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1)) := by
    omega
  have h3ne : ¬ (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) +
      1 * (((((((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
        (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) =
      (((((((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
        (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1)) := by
    omega
  simp only [if_neg h3n, if_neg h3ne]
  refine ⟨rfl, ?_⟩
  dsimp only
  have hden3 :
      ((((a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) +
        1 * (((((((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
          (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
        (((((((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1) -
          (a + 1 * ((b.toNat : Int) + 1) + 1 * (((((b.toNat : Int) + 1 - (a + 1 * ((b.toNat : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1) =
      b + 1 := by
    omega
  rw [hden3, hden2, hden1, hb_eq]
  have hnum : -(a + 1 * (b + 1) + 1 * -a + 1 * (-a - (b + 1))) = a := by omega
  rw [hnum]

private theorem stab1_cube (x : LiftedRay) :
    rayEq (iterRay (stab 1) 3 x) (shift1 1 x) := by
  cases x with | mk s c =>
  cases c with
  | horiz =>
    refine ⟨rfl, trivial⟩
  | slope a b =>
    have hd : (0 : Int) < (b + 1 : Int) := den_pos b
    if ha0 : a < 0 then
      if hsum : a + (b + 1 : Int) < 0 then
        have h := stab1_cube_step_neg_den s a (b : Int) hd hsum
        simpa only [Int.toNat_natCast] using h
      else if hsumeq : a + (b + 1 : Int) = 0 then
        have h1 : a + 1 * (b + 1 : Int) < (b + 1 : Int) := by omega
        simp only [iterRay, stab, twistGammaPow, twistC, shift1, if_pos h1]
        have hden1 : ((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1 = -a := by
          omega
        have h2n : ¬ (a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) <
            (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)) := by
          omega
        have h2e : a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) =
            (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) := by
          omega
        simp only [if_neg h2n, if_pos h2e]
        refine ⟨rfl, ?_⟩
        dsimp only
        omega
      else
        have hsumpos : 0 < a + (b + 1 : Int) := by omega
        have h1 : a + 1 * (b + 1 : Int) < (b + 1 : Int) := by omega
        simp only [iterRay, stab, twistGammaPow, twistC, shift1, if_pos h1]
        have hden1 : ((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1 = -a := by
          omega
        have h2n : ¬ (a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) <
            (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)) := by
          omega
        have h2ne : ¬ (a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) =
            (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)) := by
          omega
        simp only [if_neg h2n, if_neg h2ne]
        have hden2 :
            ((((a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) -
              (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1) =
            a + (b + 1 : Int) := by
          omega
        have h3 : -(a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)) +
            1 * ((((a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) -
              (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1) <
            ((((a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) -
              (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1) := by
          omega
        simp only [if_pos h3]
        refine ⟨rfl, ?_⟩
        dsimp only
        have hden3 :
            ((((((((a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) -
              (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1) -
              (-(a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)) +
              1 * ((((a + 1 * (b + 1 : Int) + 1 * (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1) -
              (((((b + 1 : Int) - (a + 1 * (b + 1 : Int))).toNat - 1 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) =
            (b + 1 : Int) := by
          omega
        rw [hden3, hden2, hden1]
        have hnum : -(a + 1 * (b + 1 : Int) + 1 * -a) + 1 * (a + (b + 1 : Int)) = a := by omega
        rw [hnum]
    else if haeq : a = 0 then
      subst haeq
      have h1n : ¬ ((0 : Int) + 1 * (b + 1 : Int) < (b + 1 : Int)) := by omega
      have h1e : (0 : Int) + 1 * (b + 1 : Int) = (b + 1 : Int) := by omega
      have h2lt : (-1 : Int) + 1 * (((0 : Nat) : Int) + 1) < ((0 : Nat) : Int) + 1 := by omega
      simp only [iterRay, stab, twistGammaPow, twistC, shift1, if_neg h1n, if_pos h1e, if_pos h2lt]
      refine ⟨rfl, ?_⟩
      dsimp only
      omega
    else
      have hapos : 0 < a := by omega
      have h1n : ¬ (a + 1 * (b + 1 : Int) < (b + 1 : Int)) := by omega
      have h1ne : ¬ (a + 1 * (b + 1 : Int) = (b + 1 : Int)) := by omega
      simp only [iterRay, stab, twistGammaPow, twistC, shift1, if_neg h1n, if_neg h1ne]
      have hden1 : (((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1 = a := by
        omega
      have h2 : -(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) <
          ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) := by
        omega
      simp only [if_pos h2]
      have hden2 :
          ((((((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) -
            (-(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) =
          a + (b + 1 : Int) := by
        omega
      have h3 : -(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) +
          1 * ((((((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) -
            (-(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) <
          ((((((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) -
            (-(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1) := by
        omega
      simp only [if_pos h3]
      refine ⟨rfl, ?_⟩
      dsimp only
      have hden3 :
          ((((((((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) -
            (-(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1 -
            (-(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) +
            1 * ((((((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1) -
            (-(a + 1 * (b + 1 : Int)) + 1 * ((((a + 1 * (b + 1 : Int) - (b + 1 : Int)).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1))).toNat - 1 : Nat) : Int) + 1 =
          (b + 1 : Int) := by
        omega
      rw [hden3, hden2, hden1]
      have hnum : -(a + 1 * (b + 1 : Int)) + 1 * a + 1 * (a + (b + 1 : Int)) = a := by omega
      rw [hnum]

private theorem stab1_six (x : LiftedRay) :
    rayEq (iterRay (stab 1) 6 x) (shiftFull x) := by
  have hsplit : iterRay (stab 1) 6 x = iterRay (stab 1) 3 (iterRay (stab 1) 3 x) :=
    iterRay_add (stab 1) 3 3 x
  rw [hsplit]
  have h1 : rayEq (iterRay (stab 1) 3 (iterRay (stab 1) 3 x))
                  (iterRay (stab 1) 3 (shift1 1 x)) :=
    iterRay_rayEq 1 3 (stab1_cube x)
  rw [iterRay_shift1] at h1
  have h2 : rayEq (shift1 1 (iterRay (stab 1) 3 x)) (shift1 1 (shift1 1 x)) :=
    shift1_rayEq (stab1_cube x)
  have h3 : shift1 1 (shift1 1 x) = shiftFull x := by
    rw [shift1_add]
    rfl
  rw [h3] at h2
  exact rayEq_trans h1 h2

private theorem fdtc_unique (f : LiftedRay → LiftedRay) (p₁ p₂ : Int) (d₁ d₂ : Nat)
    (h₁ : HasFDTC f p₁ d₁) (h₂ : HasFDTC f p₂ d₂) :
    p₁ * (d₂ : Int) = p₂ * (d₁ : Int) := by
  rcases h₁ with ⟨hd₁, hb₁⟩
  rcases h₂ with ⟨hd₂, hb₂⟩
  let m : Nat := 2 * d₁ * d₂ + 1
  have hm : 1 ≤ m := by omega
  let x₀ : LiftedRay := ⟨0, .horiz⟩
  let delta : Int := (iterRay f m x₀).sheet - x₀.sheet
  have b1 := hb₁ x₀ m hm
  have b2 := hb₂ x₀ m hm
  have hd₁_pos : (0 : Int) < (d₁ : Int) := by omega
  have hd₂_pos : (0 : Int) < (d₂ : Int) := by omega
  have b1L : -(2 * (d₁ : Int)) * (d₂ : Int) ≤ ((d₁ : Int) * delta - 2 * (m : Int) * p₁) * (d₂ : Int) :=
    int_mul_le_mul_of_pos_right b1.1 hd₂_pos
  have b1R : ((d₁ : Int) * delta - 2 * (m : Int) * p₁) * (d₂ : Int) ≤ 2 * (d₁ : Int) * (d₂ : Int) :=
    int_mul_le_mul_of_pos_right b1.2 hd₂_pos
  have b2L : -(2 * (d₂ : Int)) * (d₁ : Int) ≤ ((d₂ : Int) * delta - 2 * (m : Int) * p₂) * (d₁ : Int) :=
    int_mul_le_mul_of_pos_right b2.1 hd₁_pos
  have b2R : ((d₂ : Int) * delta - 2 * (m : Int) * p₂) * (d₁ : Int) ≤ 2 * (d₂ : Int) * (d₁ : Int) :=
    int_mul_le_mul_of_pos_right b2.2 hd₁_pos
  have heq1 : ((d₁ : Int) * delta - 2 * (m : Int) * p₁) * (d₂ : Int) =
      (d₁ : Int) * (d₂ : Int) * delta - 2 * (m : Int) * (p₁ * (d₂ : Int)) := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm delta (d₂ : Int), ← Int.mul_assoc,
      Int.mul_assoc (2 * (m : Int)) p₁ (d₂ : Int)]
  have heq2 : ((d₂ : Int) * delta - 2 * (m : Int) * p₂) * (d₁ : Int) =
      (d₁ : Int) * (d₂ : Int) * delta - 2 * (m : Int) * (p₂ * (d₁ : Int)) := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm delta (d₁ : Int), ← Int.mul_assoc,
      Int.mul_comm (d₂ : Int) (d₁ : Int), Int.mul_assoc (2 * (m : Int)) p₂ (d₁ : Int)]
  have hcomm : (d₁ : Int) * (d₂ : Int) = (d₂ : Int) * (d₁ : Int) := Int.mul_comm _ _
  have hm_int : (m : Int) = 2 * ((d₁ : Int) * (d₂ : Int)) + 1 := by
    simp only [m, Int.natCast_add, Int.natCast_mul, Int.mul_assoc]
    rfl
  let diff : Int := p₁ * (d₂ : Int) - p₂ * (d₁ : Int)
  have hdiff_eq : 2 * (m : Int) * diff =
      ((d₁ : Int) * (d₂ : Int) * delta - 2 * (m : Int) * (p₂ * (d₁ : Int))) -
      ((d₁ : Int) * (d₂ : Int) * delta - 2 * (m : Int) * (p₁ * (d₂ : Int))) := by
    dsimp only [diff]
    rw [Int.mul_sub]
    omega
  have hn1 : -(2 * (d₁ : Int)) * (d₂ : Int) = -(2 * ((d₁ : Int) * (d₂ : Int))) := by
    rw [Int.neg_mul, Int.mul_assoc]
  have hn2 : -(2 * (d₂ : Int)) * (d₁ : Int) = -(2 * ((d₁ : Int) * (d₂ : Int))) := by
    rw [Int.neg_mul, Int.mul_assoc, hcomm]
  have hp1 : 2 * (d₁ : Int) * (d₂ : Int) = 2 * ((d₁ : Int) * (d₂ : Int)) := Int.mul_assoc _ _ _
  have hp2 : 2 * (d₂ : Int) * (d₁ : Int) = 2 * ((d₁ : Int) * (d₂ : Int)) := by
    rw [Int.mul_assoc, hcomm]
  rw [heq1, hn1] at b1L
  rw [heq1, hp1] at b1R
  rw [heq2, hn2] at b2L
  rw [heq2, hp2] at b2R
  have hboundL : -(4 * ((d₁ : Int) * (d₂ : Int))) ≤ 2 * (m : Int) * diff := by
    rw [hdiff_eq]
    omega
  have hboundR : 2 * (m : Int) * diff ≤ 4 * ((d₁ : Int) * (d₂ : Int)) := by
    rw [hdiff_eq]
    omega
  have hm_pos : (0 : Int) < (m : Int) := by omega
  if hgt : 1 ≤ diff then
    have hge : (m : Int) * 1 ≤ (m : Int) * diff := by
      rw [Int.mul_comm (m : Int) 1, Int.mul_comm (m : Int) diff]
      exact int_mul_le_mul_of_pos_right hgt hm_pos
    have h2ge : 2 * (m : Int) * diff = 2 * ((m : Int) * diff) := Int.mul_assoc _ _ _
    omega
  else if hlt : diff ≤ -1 then
    have hle : (m : Int) * diff ≤ (m : Int) * (-1) := by
      rw [Int.mul_comm (m : Int) diff, Int.mul_comm (m : Int) (-1)]
      exact int_mul_le_mul_of_pos_right hlt hm_pos
    have h2le : 2 * (m : Int) * diff = 2 * ((m : Int) * diff) := Int.mul_assoc _ _ _
    omega
  else
    dsimp only [diff] at hgt hlt
    omega

private theorem hasFDTC_of_basepoint (q p : Int) (d : Nat) (hd : 0 < d)
    (x₀ : LiftedRay) (hx₀ : x₀.sheet = 0)
    (hbase : ∀ m : Nat, 1 ≤ m →
      -(d : Int) ≤ (d : Int) * (iterRay (stab q) m x₀).sheet - 2 * (m : Int) * p ∧
      (d : Int) * (iterRay (stab q) m x₀).sheet - 2 * (m : Int) * p ≤ (d : Int)) :
    HasFDTC (stab q) p d := by
  refine ⟨hd, fun x m hm => ?_⟩
  have hlo : rayLe (shift1 (x.sheet - 1) x₀) x := by
    left; left
    simp only [shift1, hx₀]
    omega
  have hhi : rayLe x (shift1 (x.sheet + 1) x₀) := by
    left; left
    simp only [shift1, hx₀]
    omega
  have hlo_m := iterRay_rayLe q m hlo
  have hhi_m := iterRay_rayLe q m hhi
  rw [iterRay_shift1] at hlo_m hhi_m
  have slo := sheet_le_of_rayLe hlo_m
  have shi := sheet_le_of_rayLe hhi_m
  simp only [shift1] at slo shi
  have hdiffL : (iterRay (stab q) m x₀).sheet - 1 ≤ (iterRay (stab q) m x).sheet - x.sheet := by
    omega
  have hdiffR : (iterRay (stab q) m x).sheet - x.sheet ≤ (iterRay (stab q) m x₀).sheet + 1 := by
    omega
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hmulL : ((iterRay (stab q) m x₀).sheet - 1) * (d : Int) ≤
      ((iterRay (stab q) m x).sheet - x.sheet) * (d : Int) :=
    int_mul_le_mul_of_pos_right hdiffL hd_pos
  have hmulR : ((iterRay (stab q) m x).sheet - x.sheet) * (d : Int) ≤
      ((iterRay (stab q) m x₀).sheet + 1) * (d : Int) :=
    int_mul_le_mul_of_pos_right hdiffR hd_pos
  rw [Int.sub_mul, Int.one_mul, Int.mul_comm _ (d : Int), Int.mul_comm _ (d : Int)] at hmulL
  rw [Int.add_mul, Int.one_mul, Int.mul_comm _ (d : Int), Int.mul_comm _ (d : Int)] at hmulR
  have hb := hbase m hm
  omega

private theorem hasFDTC_le_zero (q : Int) (hq : q ≤ 0) : HasFDTC (stab q) 0 1 := by
  apply hasFDTC_of_basepoint q 0 1 (by omega) ⟨0, .horiz⟩ rfl
  have hinv : ∀ m : Nat,
      rayLe ⟨0, .horiz⟩ (iterRay (stab q) m ⟨0, .horiz⟩) ∧
      rayLe (iterRay (stab q) m ⟨0, .horiz⟩) ⟨0, .slope 0 0⟩ := by
    intro m
    induction m with
    | zero =>
      refine ⟨Or.inr (rayEq_refl _), Or.inl (Or.inr ⟨rfl, trivial⟩)⟩
    | succ m ih =>
      simp only [iterRay]
      have hlo0 : rayLe ⟨0, .horiz⟩ (stab q ⟨0, .horiz⟩) :=
        Or.inl (Or.inr ⟨rfl, trivial⟩)
      have hhi0 : rayLe (stab q ⟨0, .slope 0 0⟩) ⟨0, .slope 0 0⟩ := by
        have hlt : (0 : Int) + q * (((0 : Nat) : Int) + 1) < ((0 : Nat) : Int) + 1 := by omega
        simp only [stab, twistGammaPow, twistC, if_pos hlt]
        if hq0 : q = 0 then
          right
          refine ⟨rfl, ?_⟩
          dsimp only
          subst hq0
          decide
        else
          left
          refine Or.inr ⟨rfl, ?_⟩
          dsimp only
          omega
      exact ⟨rayLe_trans hlo0 (stab_rayLe q ih.1), rayLe_trans (stab_rayLe q ih.2) hhi0⟩
  intro m _
  have h1 := sheet_le_of_rayLe (hinv m).1
  have h2 := sheet_le_of_rayLe (hinv m).2
  dsimp only at h1 h2
  omega

private theorem hasFDTC_one : HasFDTC (stab 1) 1 6 := by
  apply hasFDTC_of_basepoint 1 1 6 (by omega) ⟨0, .horiz⟩ rfl
  have hper : ∀ k : Nat, iterRay (stab 1) (3 * k) ⟨0, .horiz⟩ = shift1 (k : Int) ⟨0, .horiz⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hsplit : 3 * (k + 1) = 3 + 3 * k := by omega
      rw [hsplit, iterRay_add, ih, iterRay_shift1]
      have h3 : iterRay (stab 1) 3 ⟨0, .horiz⟩ = shift1 1 ⟨0, .horiz⟩ := rfl
      rw [h3, shift1_add]
      congr 1
  intro m _
  have hdiv : m = m % 3 + 3 * (m / 3) := by omega
  rw [hdiv, iterRay_add, hper (m / 3), iterRay_shift1]
  simp only [shift1]
  have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · rw [hr]; simp only [iterRay]; omega
  · rw [hr]; have hs : (iterRay (stab 1) 1 ⟨0, .horiz⟩).sheet = 0 := rfl
    rw [hs]; omega
  · rw [hr]; have hs : (iterRay (stab 1) 2 ⟨0, .horiz⟩).sheet = 0 := rfl
    rw [hs]; omega

private theorem hasFDTC_two : HasFDTC (stab 2) 1 4 := by
  apply hasFDTC_of_basepoint 2 1 4 (by omega) ⟨0, .horiz⟩ rfl
  have hper : ∀ k : Nat, iterRay (stab 2) (2 * k) ⟨0, .horiz⟩ = shift1 (k : Int) ⟨0, .horiz⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hsplit : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [hsplit, iterRay_add, ih, iterRay_shift1]
      have h2 : iterRay (stab 2) 2 ⟨0, .horiz⟩ = shift1 1 ⟨0, .horiz⟩ := rfl
      rw [h2, shift1_add]
      congr 1
  intro m _
  have hdiv : m = m % 2 + 2 * (m / 2) := by omega
  rw [hdiv, iterRay_add, hper (m / 2), iterRay_shift1]
  simp only [shift1]
  have hrem : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hrem with hr | hr
  · rw [hr]; simp only [iterRay]; omega
  · rw [hr]; have hs : (iterRay (stab 2) 1 ⟨0, .horiz⟩).sheet = 0 := rfl
    rw [hs]; omega

private theorem hasFDTC_three : HasFDTC (stab 3) 1 3 := by
  apply hasFDTC_of_basepoint 3 1 3 (by omega) ⟨0, .horiz⟩ rfl
  have hper : ∀ k : Nat, iterRay (stab 3) (3 * k) ⟨0, .horiz⟩ = shift1 (2 * (k : Int)) ⟨0, .horiz⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hsplit : 3 * (k + 1) = 3 + 3 * k := by omega
      rw [hsplit, iterRay_add, ih, iterRay_shift1]
      have h3 : iterRay (stab 3) 3 ⟨0, .horiz⟩ = shift1 2 ⟨0, .horiz⟩ := rfl
      rw [h3, shift1_add]
      congr 1
  intro m _
  have hdiv : m = m % 3 + 3 * (m / 3) := by omega
  rw [hdiv, iterRay_add, hper (m / 3), iterRay_shift1]
  simp only [shift1]
  have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · rw [hr]; simp only [iterRay]; omega
  · rw [hr]; have hs : (iterRay (stab 3) 1 ⟨0, .horiz⟩).sheet = 0 := rfl
    rw [hs]; omega
  · rw [hr]; have hs : (iterRay (stab 3) 2 ⟨0, .horiz⟩).sheet = 1 := rfl
    rw [hs]; omega

private theorem hasFDTC_ge_four (q : Int) (hq : 4 ≤ q) : HasFDTC (stab q) 1 2 := by
  apply hasFDTC_of_basepoint q 1 2 (by omega) ⟨0, .slope (-2) 0⟩ rfl
  have hinv : ∀ m : Nat,
      rayLe ⟨(m : Int), .slope (-2) 0⟩ (iterRay (stab q) m ⟨0, .slope (-2) 0⟩) ∧
      rayLe (iterRay (stab q) m ⟨0, .slope (-2) 0⟩) ⟨(m : Int), .slope (-1) 0⟩ := by
    intro m
    induction m with
    | zero =>
      refine ⟨Or.inr (rayEq_refl _), Or.inl (Or.inr ⟨rfl, by dsimp only [iterRay]; omega⟩)⟩
    | succ m ih =>
      simp only [iterRay]
      have hlo0 : rayLe ⟨((m + 1 : Nat) : Int), .slope (-2) 0⟩
                        (stab q ⟨(m : Int), .slope (-2) 0⟩) := by
        have h1n : ¬ ((-2 : Int) + q * (((0 : Nat) : Int) + 1) < ((0 : Nat) : Int) + 1) := by omega
        have h1ne : ¬ ((-2 : Int) + q * (((0 : Nat) : Int) + 1) = ((0 : Nat) : Int) + 1) := by omega
        simp only [stab, twistGammaPow, twistC, if_neg h1n, if_neg h1ne]
        have hden : ((((-2 : Int) + q * (((0 : Nat) : Int) + 1) - (((0 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1 = q - 3 := by
          omega
        if hq4 : q = 4 then
          right
          refine ⟨by dsimp only; omega, ?_⟩
          dsimp only
          rw [hden]
          omega
        else
          left
          refine Or.inr ⟨by dsimp only; omega, ?_⟩
          dsimp only
          rw [hden]
          omega
      have hhi0 : rayLe (stab q ⟨(m : Int), .slope (-1) 0⟩)
                        ⟨((m + 1 : Nat) : Int), .slope (-1) 0⟩ := by
        have h1n : ¬ ((-1 : Int) + q * (((0 : Nat) : Int) + 1) < ((0 : Nat) : Int) + 1) := by omega
        have h1ne : ¬ ((-1 : Int) + q * (((0 : Nat) : Int) + 1) = ((0 : Nat) : Int) + 1) := by omega
        simp only [stab, twistGammaPow, twistC, if_neg h1n, if_neg h1ne]
        have hden : ((((-1 : Int) + q * (((0 : Nat) : Int) + 1) - (((0 : Nat) : Int) + 1)).toNat - 1 : Nat) : Int) + 1 = q - 2 := by
          omega
        left
        refine Or.inr ⟨by dsimp only; omega, ?_⟩
        dsimp only
        rw [hden]
        omega
      exact ⟨rayLe_trans hlo0 (stab_rayLe q ih.1), rayLe_trans (stab_rayLe q ih.2) hhi0⟩
  intro m _
  have h1 := sheet_le_of_rayLe (hinv m).1
  have h2 := sheet_le_of_rayLe (hinv m).2
  dsimp only at h1 h2
  omega

private theorem fdtc_in_half (q : Int) :
    ∃ p : Int, ∃ d : Nat, HasFDTC (stab q) p d ∧ 0 ≤ p ∧ 2 * p ≤ (d : Int) :=
  if h0 : q ≤ 0 then ⟨0, 1, hasFDTC_le_zero q h0, by omega, by omega⟩
  else if h1 : q = 1 then by subst h1; exact ⟨1, 6, hasFDTC_one, by omega, by omega⟩
  else if h2 : q = 2 then by subst h2; exact ⟨1, 4, hasFDTC_two, by omega, by omega⟩
  else if h3 : q = 3 then by subst h3; exact ⟨1, 3, hasFDTC_three, by omega, by omega⟩
  else ⟨1, 2, hasFDTC_ge_four q (by omega), by omega, by omega⟩

private theorem strictly_right_veering_of_pos (q : Int) (hq : 0 < q) :
    IsStrictlyRightVeering (stab q) := by
  intro x
  cases x with | mk s c =>
  cases c with
  | horiz => exact Or.inr ⟨rfl, trivial⟩
  | slope a b =>
    have hd : (0 : Int) < (b + 1 : Int) := den_pos b
    simp only [stab, twistGammaPow, twistC]
    if hlt : a + q * (b + 1 : Int) < (b + 1 : Int) then
      simp only [if_pos hlt]
      refine Or.inr ⟨rfl, ?_⟩
      dsimp only
      let d : Int := (b + 1 : Int)
      let u : Int := a + q * d
      have hden : (((d - u).toNat - 1 : Nat) : Int) + 1 = d - u := den_sub_pos u d hlt
      change a * ((((d - u).toNat - 1 : Nat) : Int) + 1) < u * d
      rw [hden]
      have hdu : 0 < d - u := by omega
      have hsq : 0 ≤ u * u := int_sq_nonneg u
      have hpos : 0 < q * d * (d - u) := Int.mul_pos (Int.mul_pos hq hd) hdu
      have ha_eq : a = u - q * d := by dsimp only [u]; omega
      have hid : u * d - a * (d - u) = u * u + q * d * (d - u) := by
        rw [ha_eq, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hcomm1 : u * d = d * u := Int.mul_comm _ _
        have hcomm2 : q * d * d - q * d * u = q * d * (d - u) := (Int.mul_sub _ _ _).symm
        omega
      omega
    else if heq : a + q * (b + 1 : Int) = (b + 1 : Int) then
      simp only [if_neg hlt, if_pos heq]
      exact Or.inl (by dsimp only; omega)
    else
      simp only [if_neg hlt, if_neg heq]
      exact Or.inl (by dsimp only; omega)

private theorem right_veering_of_nonneg (q : Int) (hq : 0 ≤ q) :
    IsRightVeering (stab q) :=
  if hpos : 0 < q then
    fun x => Or.inl (strictly_right_veering_of_pos q hpos x)
  else by
    have hq0 : q = 0 := by omega
    subst hq0
    intro x
    cases x with | mk s c =>
    cases c with
    | horiz => exact Or.inl (Or.inr ⟨rfl, trivial⟩)
    | slope a b =>
      simp only [stab, twistGammaPow, twistC]
      have ha0 : a + 0 * (b + 1 : Int) = a := by omega
      rw [ha0]
      if hlt : a < (b + 1 : Int) then
        simp only [if_pos hlt]
        let d : Int := (b + 1 : Int)
        have hden : (((d - a).toNat - 1 : Nat) : Int) + 1 = d - a := den_sub_pos a d hlt
        if ha : a = 0 then
          right
          refine ⟨rfl, ?_⟩
          dsimp only
          change a * ((((d - a).toNat - 1 : Nat) : Int) + 1) = a * d
          rw [hden, ha]
          omega
        else
          left
          refine Or.inr ⟨rfl, ?_⟩
          dsimp only
          change a * ((((d - a).toNat - 1 : Nat) : Int) + 1) < a * d
          rw [hden]
          have hid : a * d - a * (d - a) = a * a := by
            rw [Int.mul_sub]
            omega
          have ha2 : 0 < a * a :=
            if hap : 0 < a then Int.mul_pos hap hap
            else by
              have han : 0 < -a := by omega
              have hm : 0 < (-a) * (-a) := Int.mul_pos han han
              rw [Int.neg_mul_neg] at hm
              exact hm
          omega
      else if heq : a = (b + 1 : Int) then
        simp only [if_neg hlt, if_pos heq]
        exact Or.inl (Or.inl (by dsimp only; omega))
      else
        simp only [if_neg hlt, if_neg heq]
        exact Or.inl (Or.inl (by dsimp only; omega))

private theorem not_right_veering_of_neg (q : Int) (hq : q < 0) :
    ¬ IsRightVeering (stab q) := by
  intro hrv
  have h := hrv ⟨0, .slope 0 0⟩
  have hlt : (0 : Int) + q * (((0 : Nat) : Int) + 1) < ((0 : Nat) : Int) + 1 := by omega
  simp only [stab, twistGammaPow, twistC, if_pos hlt] at h
  rcases h with hlt' | heq'
  · rcases hlt' with hs | ⟨_, hc⟩
    · dsimp only at hs; omega
    · dsimp only at hc; omega
  · rcases heq' with ⟨_, hc⟩
    dsimp only at hc; omega

private theorem not_strictly_right_veering_of_nonpos (q : Int) (hq : q ≤ 0) :
    ¬ IsStrictlyRightVeering (stab q) := by
  intro hsrv
  have h := hsrv ⟨0, .slope 0 0⟩
  have hlt : (0 : Int) + q * (((0 : Nat) : Int) + 1) < ((0 : Nat) : Int) + 1 := by omega
  simp only [stab, twistGammaPow, twistC, if_pos hlt] at h
  rcases h with hs | ⟨_, hc⟩
  · dsimp only at hs; omega
  · dsimp only at hc; omega

theorem OMA.solution : type_of% @OMA.S_mo_341945.main := by
  refine ⟨⟨braid_relation, stab1_six, stab_shift1, fun q _ _ h => stab_rayLt q h⟩,
          fdtc_unique,
          ⟨hasFDTC_le_zero, hasFDTC_one, hasFDTC_two, hasFDTC_three, hasFDTC_ge_four, fdtc_in_half⟩,
          ⟨fun q => ⟨fun hrv =>
              if h : 0 ≤ q then h
              else False.elim (not_right_veering_of_neg q (by omega) hrv),
            right_veering_of_nonneg q⟩,
           fun q => ⟨fun hsrv =>
              if h : 0 < q then h
              else False.elim (not_strictly_right_veering_of_nonpos q (by omega) hsrv),
            strictly_right_veering_of_pos q⟩⟩,
          ⟨hasFDTC_le_zero (-5) (by omega), not_right_veering_of_neg (-5) (by omega)⟩⟩
