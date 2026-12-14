import OMAStatements.S_mo_325529

namespace OMA.P_mo_325529

open OMA.S_mo_325529

private lemma gcd_eq_one_of_omega_one (α β : Int × Int) (h : torusOmega α β = 1) :
    Int.gcd α.1 α.2 = 1 := by
  have hd1 : (Int.gcd α.1 α.2 : Int) ∣ α.1 := Int.gcd_dvd_left α.1 α.2
  have hd2 : (Int.gcd α.1 α.2 : Int) ∣ α.2 := Int.gcd_dvd_right α.1 α.2
  have hd : (Int.gcd α.1 α.2 : Int) ∣ 1 := by
    rw [← h]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hd1) (Int.dvd_mul_of_dvd_left hd2)
  have hd_nat : Int.gcd α.1 α.2 ∣ 1 := Int.ofNat_dvd.mp hd
  exact Nat.dvd_one.mp hd_nat

private lemma exists_omega_one_of_gcd_one (α : Int × Int) (h : Int.gcd α.1 α.2 = 1) :
    ∃ β : Int × Int, torusOmega α β = 1 := by
  refine ⟨(-Int.gcdB α.1 α.2, Int.gcdA α.1 α.2), ?_⟩
  have hbez := Int.gcd_eq_gcd_ab α.1 α.2
  rw [h] at hbez
  dsimp [torusOmega]
  rw [Int.mul_neg]
  omega

private lemma torusDehnStep1_of_omega_one (α γ : Int × Int) (h : torusOmega α γ = 1) :
    TorusDehnStep 1 α γ := by
  refine ⟨(γ.1 - α.1, γ.2 - α.2), ?_, ?_⟩
  · left
    dsimp [torusOmega] at h ⊢
    rw [Int.mul_sub, Int.mul_sub]
    have hcomm : α.1 * α.2 = α.2 * α.1 := Int.mul_comm α.1 α.2
    omega
  · have hω : torusOmega α (γ.1 - α.1, γ.2 - α.2) = 1 := by
      dsimp [torusOmega] at h ⊢
      rw [Int.mul_sub, Int.mul_sub]
      have hcomm : α.1 * α.2 = α.2 * α.1 := Int.mul_comm α.1 α.2
      omega
    rw [hω]
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private lemma torusDehn1_of_omega_neg_one (α γ : Int × Int) (h : torusOmega α γ = -1) :
    Relation.ReflTransGen (TorusDehnStep 1) α γ := by
  have h1 : torusOmega α (-γ.1, -γ.2) = 1 := by
    dsimp [torusOmega] at h ⊢
    rw [Int.mul_neg, Int.mul_neg]
    omega
  have h2 : torusOmega (-γ.1, -γ.2) (-α.1, -α.2) = 1 := by
    dsimp [torusOmega] at h ⊢
    rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm γ.1 α.2, Int.mul_comm γ.2 α.1]
    omega
  have h3 : torusOmega (-α.1, -α.2) γ = 1 := by
    dsimp [torusOmega] at h ⊢
    rw [Int.neg_mul, Int.neg_mul]
    omega
  exact Relation.ReflTransGen.head (torusDehnStep1_of_omega_one _ _ h1)
    (Relation.ReflTransGen.head (torusDehnStep1_of_omega_one _ _ h2)
      (Relation.ReflTransGen.single (torusDehnStep1_of_omega_one _ _ h3)))

private lemma part1_torus_dehn1 :
    ∀ α : Int × Int, Int.gcd α.1 α.2 = 1 →
      Relation.ReflTransGen (TorusDehnStep 1) α (1, 0) := by
  have hmain : ∀ n : Nat, ∀ α : Int × Int, α.2.natAbs = n → Int.gcd α.1 α.2 = 1 →
      Relation.ReflTransGen (TorusDehnStep 1) α (1, 0) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro α hn hgcd
      rcases α with ⟨a, b⟩
      dsimp at hn hgcd
      by_cases hb0 : b = 0
      · subst hb0
        have ha_abs : a.natAbs = 1 := by simpa using hgcd
        have ha : a = 1 ∨ a = -1 := by omega
        rcases ha with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · have s1 : TorusDehnStep 1 (-1, 0) (0, -1) :=
            torusDehnStep1_of_omega_one (-1, 0) (0, -1) (by decide)
          have s2 : TorusDehnStep 1 (0, -1) (1, 0) :=
            torusDehnStep1_of_omega_one (0, -1) (1, 0) (by decide)
          exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2)
      · by_cases hb1 : b = 1
        · subst hb1
          exact torusDehn1_of_omega_neg_one (a, 1) (1, 0) (by dsimp [torusOmega]; omega)
        · by_cases hbm1 : b = -1
          · subst hbm1
            exact Relation.ReflTransGen.single
              (torusDehnStep1_of_omega_one (a, -1) (1, 0) (by dsimp [torusOmega]; omega))
          · obtain ⟨⟨x, y⟩, hω⟩ := exists_omega_one_of_gcd_one (a, b) hgcd
            let B : Int := (b.natAbs : Int)
            have hBpos : 0 < B := by omega
            let q0 : Int := y / B
            let q : Int := if b = B then q0 else -q0
            let x' : Int := x - q * a
            let y' : Int := y - q * b
            have hqb : q * b = B * q0 := by
              have hb_cases : b = B ∨ b = -B := by omega
              rcases hb_cases with hbB | hbB
              · have hq : q = q0 := if_pos hbB
                rw [hq, hbB, Int.mul_comm]
              · have hne : b ≠ B := by omega
                have hq : q = -q0 := if_neg hne
                rw [hq, hbB, Int.neg_mul_neg, Int.mul_comm]
            have hy'_eq : y' = y % B := by
              have hdiv : B * q0 + y % B = y := Int.mul_ediv_add_emod y B
              dsimp [y']
              rw [hqb]
              omega
            have hω' : torusOmega (a, b) (x', y') = 1 := by
              dsimp [torusOmega, x', y'] at hω ⊢
              rw [Int.mul_sub, Int.mul_sub]
              have hassoc : a * (q * b) = b * (q * a) := by
                rw [← Int.mul_assoc, Int.mul_comm a q, Int.mul_assoc, Int.mul_comm a b,
                    ← Int.mul_assoc, Int.mul_comm q b, Int.mul_assoc, Int.mul_comm q a]
              omega
            have hstep : TorusDehnStep 1 (a, b) (x', y') :=
              torusDehnStep1_of_omega_one (a, b) (x', y') hω'
            have hgcd' : Int.gcd x' y' = 1 := by
              apply gcd_eq_one_of_omega_one (x', y') (-a, -b)
              dsimp [torusOmega] at hω' ⊢
              rw [Int.mul_neg, Int.mul_neg, Int.mul_comm x' b, Int.mul_comm y' a]
              omega
            have hlt : y'.natAbs < n := by
              rw [← hn, hy'_eq]
              have hnn : 0 ≤ y % B := Int.emod_nonneg y (by omega)
              have hmod_lt : y % B < B := Int.emod_lt_of_pos y hBpos
              omega
            exact Relation.ReflTransGen.head hstep (ih y'.natAbs hlt (x', y') rfl hgcd')
  intro α hgcd
  exact hmain α.2.natAbs α rfl hgcd

private lemma torusDehnStep2_of_omega_one (α β : Int × Int) (h : torusOmega α β = 1) :
    TorusDehnStep 2 α (α.1 + 2 * β.1, α.2 + 2 * β.2) := by
  refine ⟨β, Or.inl h, ?_⟩
  rw [h]
  rfl

private lemma torusDehnStep2_of_omega_neg_one (α β : Int × Int) (h : torusOmega α β = -1) :
    TorusDehnStep 2 α (α.1 - 2 * β.1, α.2 - 2 * β.2) := by
  refine ⟨β, Or.inr h, ?_⟩
  rw [h]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private lemma dehn2_row_pos_sub2 (a : Int) :
    TorusDehnStep 2 (a, 1) (a - 2, 1) := by
  have h := torusDehnStep2_of_omega_neg_one (a, 1) (1, 0) (by dsimp [torusOmega]; omega)
  simpa using h

private lemma dehn2_row_neg_add2 (a : Int) :
    TorusDehnStep 2 (a, -1) (a + 2, -1) := by
  have h := torusDehnStep2_of_omega_one (a, -1) (1, 0) (by dsimp [torusOmega]; omega)
  simpa using h

private lemma dehn2_row_pos_add4 (a : Int) :
    Relation.ReflTransGen (TorusDehnStep 2) (a, 1) (a + 4, 1) := by
  have s1 : TorusDehnStep 2 (a, 1) (-a - 2, -1) := by
    have h := torusDehnStep2_of_omega_neg_one (a, 1) (a + 1, 1) (by dsimp [torusOmega]; omega)
    have heq : (a - 2 * (a + 1), (1 : Int) - 2 * 1) = (-a - 2, -1) :=
      Prod.ext (by dsimp; omega) rfl
    rwa [heq] at h
  have s2 : TorusDehnStep 2 (-a - 2, -1) (a + 4, 1) := by
    have h := torusDehnStep2_of_omega_neg_one (-a - 2, -1) (-a - 3, -1)
      (by dsimp [torusOmega]; omega)
    have heq : (-a - 2 - 2 * (-a - 3), (-1 : Int) - 2 * (-1)) = (a + 4, 1) :=
      Prod.ext (by dsimp; omega) rfl
    rwa [heq] at h
  exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2)

private lemma dehn2_row_neg_sub4 (a : Int) :
    Relation.ReflTransGen (TorusDehnStep 2) (a, -1) (a - 4, -1) := by
  have s1 : TorusDehnStep 2 (a, -1) (2 - a, 1) := by
    have h := torusDehnStep2_of_omega_neg_one (a, -1) (a - 1, -1) (by dsimp [torusOmega]; omega)
    have heq : (a - 2 * (a - 1), (-1 : Int) - 2 * (-1)) = (2 - a, 1) :=
      Prod.ext (by dsimp; omega) rfl
    rwa [heq] at h
  have s2 : TorusDehnStep 2 (2 - a, 1) (a - 4, -1) := by
    have h := torusDehnStep2_of_omega_neg_one (2 - a, 1) (3 - a, 1) (by dsimp [torusOmega]; omega)
    have heq : (2 - a - 2 * (3 - a), (1 : Int) - 2 * 1) = (a - 4, -1) :=
      Prod.ext (by dsimp; omega) rfl
    rwa [heq] at h
  exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2)

private lemma dehn2_row_pos_nonneg (k : Nat) :
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
      Relation.ReflTransGen (TorusDehnStep 2) ((k : Int), 1) γ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact ⟨(0, 1), by decide, Relation.ReflTransGen.refl⟩
    | 1 => exact ⟨(1, 1), by decide, Relation.ReflTransGen.refl⟩
    | m + 2 =>
      obtain ⟨γ, hγ, hreach⟩ := ih m (by omega)
      have hstep : TorusDehnStep 2 (((m + 2 : Nat) : Int), 1) ((m : Int), 1) := by
        have h := dehn2_row_pos_sub2 ((m + 2 : Nat) : Int)
        have heq : (((m + 2 : Nat) : Int) - 2, (1 : Int)) = ((m : Int), 1) :=
          Prod.ext (by dsimp; omega) rfl
        rwa [heq] at h
      exact ⟨γ, hγ, Relation.ReflTransGen.head hstep hreach⟩

private lemma dehn2_row_pos (a : Int) :
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
      Relation.ReflTransGen (TorusDehnStep 2) (a, 1) γ := by
  have haux : ∀ n : Nat, ∀ a : Int, (-a).toNat = n →
      ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
        Relation.ReflTransGen (TorusDehnStep 2) (a, 1) γ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a hn
      by_cases ha : 0 ≤ a
      · have ha_eq : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
        obtain ⟨γ, hγ, hreach⟩ := dehn2_row_pos_nonneg a.toNat
        rw [ha_eq] at hreach
        exact ⟨γ, hγ, hreach⟩
      · have hlt : (-(a + 4)).toNat < n := by omega
        obtain ⟨γ, hγ, hreach⟩ := ih (-(a + 4)).toNat hlt (a + 4) rfl
        exact ⟨γ, hγ, Relation.ReflTransGen.trans (dehn2_row_pos_add4 a) hreach⟩
  exact haux (-a).toNat a rfl

private lemma dehn2_zero_neg_one :
    Relation.ReflTransGen (TorusDehnStep 2) (0, -1) (0, 1) := by
  have s1 : TorusDehnStep 2 (0, -1) (2, 1) := by
    have h := torusDehnStep2_of_omega_one (0, -1) (1, 1) (by decide)
    simpa using h
  have s2 : TorusDehnStep 2 (2, 1) (0, 1) := by
    have h := dehn2_row_pos_sub2 2
    simpa using h
  exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2)

private lemma dehn2_one_neg_one :
    Relation.ReflTransGen (TorusDehnStep 2) (1, -1) (1, 1) := by
  have s1 : TorusDehnStep 2 (1, -1) (1, 1) := by
    have h := torusDehnStep2_of_omega_one (1, -1) (0, 1) (by decide)
    simpa using h
  exact Relation.ReflTransGen.single s1

private lemma dehn2_row_neg_nonpos (k : Nat) :
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
      Relation.ReflTransGen (TorusDehnStep 2) (-(k : Int), -1) γ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact ⟨(0, 1), by decide, by simpa using dehn2_zero_neg_one⟩
    | 1 =>
      have s1 : TorusDehnStep 2 (-1, -1) (1, -1) := by
        have h := dehn2_row_neg_add2 (-1)
        simpa using h
      exact ⟨(1, 1), by decide,
        by simpa using Relation.ReflTransGen.head s1 dehn2_one_neg_one⟩
    | m + 2 =>
      obtain ⟨γ, hγ, hreach⟩ := ih m (by omega)
      have hstep : TorusDehnStep 2 (-((m + 2 : Nat) : Int), -1) (-(m : Int), -1) := by
        have h := dehn2_row_neg_add2 (-((m + 2 : Nat) : Int))
        have heq : (-((m + 2 : Nat) : Int) + 2, (-1 : Int)) = (-(m : Int), -1) :=
          Prod.ext (by dsimp; omega) rfl
        rwa [heq] at h
      exact ⟨γ, hγ, Relation.ReflTransGen.head hstep hreach⟩

private lemma dehn2_row_neg (a : Int) :
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
      Relation.ReflTransGen (TorusDehnStep 2) (a, -1) γ := by
  have haux : ∀ n : Nat, ∀ a : Int, a.toNat = n →
      ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
        Relation.ReflTransGen (TorusDehnStep 2) (a, -1) γ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a hn
      by_cases ha : a ≤ 0
      · have ha_eq : -((-a).toNat : Int) = a := by omega
        obtain ⟨γ, hγ, hreach⟩ := dehn2_row_neg_nonpos (-a).toNat
        rw [ha_eq] at hreach
        exact ⟨γ, hγ, hreach⟩
      · have hlt : (a - 4).toNat < n := by omega
        obtain ⟨γ, hγ, hreach⟩ := ih (a - 4).toNat hlt (a - 4) rfl
        exact ⟨γ, hγ, Relation.ReflTransGen.trans (dehn2_row_neg_sub4 a) hreach⟩
  exact haux a.toNat a rfl

private lemma part2_torus_dehn2_upper :
    ∀ α : Int × Int, Int.gcd α.1 α.2 = 1 →
      ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
        Relation.ReflTransGen (TorusDehnStep 2) α γ := by
  have hmain : ∀ n : Nat, ∀ α : Int × Int, α.2.natAbs = n → Int.gcd α.1 α.2 = 1 →
      ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
        Relation.ReflTransGen (TorusDehnStep 2) α γ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro α hn hgcd
      rcases α with ⟨a, b⟩
      dsimp at hn hgcd
      by_cases hb0 : b = 0
      · subst hb0
        have ha_abs : a.natAbs = 1 := by simpa using hgcd
        have ha : a = 1 ∨ a = -1 := by omega
        rcases ha with rfl | rfl
        · exact ⟨(1, 0), by decide, Relation.ReflTransGen.refl⟩
        · have s1 : TorusDehnStep 2 (-1, 0) (1, -2) := by
            have h := torusDehnStep2_of_omega_one (-1, 0) (1, -1) (by decide)
            simpa using h
          have s2 : TorusDehnStep 2 (1, -2) (1, 0) := by
            have h := torusDehnStep2_of_omega_one (1, -2) (0, 1) (by decide)
            simpa using h
          exact ⟨(1, 0), by decide,
            Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2)⟩
      · by_cases hb1 : b = 1
        · subst hb1
          exact dehn2_row_pos a
        · by_cases hbm1 : b = -1
          · subst hbm1
            exact dehn2_row_neg a
          · obtain ⟨⟨x, y⟩, hω⟩ := exists_omega_one_of_gcd_one (a, b) hgcd
            let B : Int := (b.natAbs : Int)
            have hB2 : 2 ≤ B := by omega
            have h2B_pos : 0 < 2 * B := by omega
            let c : Int := 2 * y + b
            let q : Int := c / (2 * B)
            let r : Int := c % (2 * B)
            have hdiv : (2 * B) * q + r = c := Int.mul_ediv_add_emod c (2 * B)
            have hr_nn : 0 ≤ r := Int.emod_nonneg c (by omega)
            have hr_lt : r < 2 * B := Int.emod_lt_of_pos c h2B_pos
            have hr_ne_B : r ≠ B := by
              intro hrB
              have h2Bq : (2 * B) * q = 2 * (B * q) := Int.mul_assoc 2 B q
              have hb_cases : b = B ∨ b = -B := by omega
              rcases hb_cases with hbB | hbB
              · have hyB : y = B * q := by
                  have hdiv' : 2 * (B * q) + B = 2 * y + B := by
                    have := hdiv
                    rw [h2Bq, hrB] at this
                    dsimp [c] at this
                    rw [hbB] at this
                    exact this
                  omega
                have hd : B ∣ 1 := by
                  have h1 : a * y - b * x = 1 := hω
                  rw [hyB, hbB] at h1
                  refine ⟨a * q - x, ?_⟩
                  rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm B a, Int.mul_assoc]
                  exact h1.symm
                have hle : B ≤ 1 := Int.le_of_dvd (by decide) hd
                omega
              · have hyB : y = B * (q + 1) := by
                  have hdiv' : 2 * (B * q) + B = 2 * y + (-B) := by
                    have := hdiv
                    rw [h2Bq, hrB] at this
                    dsimp [c] at this
                    rw [hbB] at this
                    exact this
                  have hmul2 : B * (q + 1) = B * q + B := by rw [Int.mul_add, Int.mul_one]
                  omega
                have hd : B ∣ 1 := by
                  have h1 : a * y - b * x = 1 := hω
                  rw [hyB, hbB] at h1
                  refine ⟨a * (q + 1) + x, ?_⟩
                  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm B a, Int.mul_assoc]
                  rw [Int.neg_mul] at h1
                  omega
                have hle : B ≤ 1 := Int.le_of_dvd (by decide) hd
                omega
            let s : Int := if r < B then q else q + 1
            let m : Int := if b = B then -s else s
            let β : Int × Int := (x + m * a, y + m * b)
            have hωβ : torusOmega (a, b) β = 1 := by
              dsimp [torusOmega, β] at hω ⊢
              rw [Int.mul_add, Int.mul_add]
              have hassoc : a * (m * b) = b * (m * a) := by
                rw [← Int.mul_assoc, Int.mul_comm a m, Int.mul_assoc, Int.mul_comm a b,
                    ← Int.mul_assoc, Int.mul_comm m b, Int.mul_assoc, Int.mul_comm m a]
              omega
            let α' : Int × Int := (a + 2 * β.1, b + 2 * β.2)
            have hstep : TorusDehnStep 2 (a, b) α' :=
              torusDehnStep2_of_omega_one (a, b) β hωβ
            have hgcd' : Int.gcd α'.1 α'.2 = 1 := by
              apply gcd_eq_one_of_omega_one α' β
              dsimp [torusOmega, α'] at hωβ ⊢
              rw [Int.add_mul, Int.add_mul]
              have hcomm : 2 * β.1 * β.2 = 2 * β.2 * β.1 := by
                rw [Int.mul_assoc, Int.mul_comm β.1 β.2, ← Int.mul_assoc]
              omega
            have hlt : α'.2.natAbs < n := by
              have hmb : m * (2 * b) = -(2 * B * s) := by
                have hb_cases : b = B ∨ b = -B := by omega
                rcases hb_cases with hbB | hbB
                · have hm : m = -s := if_pos hbB
                  rw [hm, hbB, Int.neg_mul, Int.mul_comm s (2 * B)]
                · have hne : b ≠ B := by omega
                  have hm : m = s := if_neg hne
                  rw [hm, hbB, Int.mul_neg, Int.mul_neg, Int.mul_comm s (2 * B)]
              have hα'2 : α'.2 = c - 2 * B * s := by
                dsimp [α', β, c]
                rw [Int.mul_add]
                have h2mb : 2 * (m * b) = m * (2 * b) := by
                  rw [← Int.mul_assoc, Int.mul_comm 2 m, Int.mul_assoc]
                rw [h2mb, hmb]
                omega
              have hltB : α'.2.natAbs < b.natAbs := by
                by_cases hrl : r < B
                · have hs : s = q := if_pos hrl
                  rw [hα'2, hs]
                  have : c - 2 * B * q = r := by omega
                  rw [this]
                  omega
                · have hs : s = q + 1 := if_neg hrl
                  rw [hα'2, hs]
                  have hmul : 2 * B * (q + 1) = 2 * B * q + 2 * B := by
                    rw [Int.mul_add, Int.mul_one]
                  have : c - 2 * B * (q + 1) = r - 2 * B := by omega
                  rw [this]
                  omega
              omega
            obtain ⟨γ, hγ, hreach⟩ := ih α'.2.natAbs hlt α' rfl hgcd'
            exact ⟨γ, hγ, Relation.ReflTransGen.head hstep hreach⟩
  intro α hgcd
  exact hmain α.2.natAbs α rfl hgcd

private lemma torusDehnStep2_mod2 (α γ : Int × Int) (h : TorusDehnStep 2 α γ) :
    α.1 % 2 = γ.1 % 2 ∧ α.2 % 2 = γ.2 % 2 := by
  rcases h with ⟨β, _, hγ⟩
  rw [hγ]
  dsimp
  have h1 : 2 * torusOmega α β * β.1 = 2 * (torusOmega α β * β.1) := Int.mul_assoc _ _ _
  have h2 : 2 * torusOmega α β * β.2 = 2 * (torusOmega α β * β.2) := Int.mul_assoc _ _ _
  rw [h1, h2]
  constructor <;> omega

private lemma torusDehn2_mod2 (α γ : Int × Int)
    (h : Relation.ReflTransGen (TorusDehnStep 2) α γ) :
    α.1 % 2 = γ.1 % 2 ∧ α.2 % 2 = γ.2 % 2 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hstep ih =>
    have hs := torusDehnStep2_mod2 _ _ hstep
    exact ⟨ih.1.trans hs.1, ih.2.trans hs.2⟩

private lemma part3_torus_dehn2_lower :
    ∀ S : Finset (Int × Int),
      (∀ α : Int × Int, Int.gcd α.1 α.2 = 1 →
        ∃ γ ∈ S, Relation.ReflTransGen (TorusDehnStep 2) α γ) →
      3 ≤ S.card := by
  intro S hS
  obtain ⟨γ1, hγ1S, hγ1⟩ := hS (1, 0) (by decide)
  obtain ⟨γ2, hγ2S, hγ2⟩ := hS (0, 1) (by decide)
  obtain ⟨γ3, hγ3S, hγ3⟩ := hS (1, 1) (by decide)
  have hm1 := torusDehn2_mod2 _ _ hγ1
  have hm2 := torusDehn2_mod2 _ _ hγ2
  have hm3 := torusDehn2_mod2 _ _ hγ3
  have h12 : γ1 ≠ γ2 := by intro heq; rw [heq] at hm1; omega
  have h13 : γ1 ≠ γ3 := by intro heq; rw [heq] at hm1; omega
  have h23 : γ2 ≠ γ3 := by intro heq; rw [heq] at hm2; omega
  have hsub : ({γ1, γ2, γ3} : Finset (Int × Int)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({γ1, γ2, γ3} : Finset (Int × Int)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h23
    · simp [h12, h13]
  calc 3 = ({γ1, γ2, γ3} : Finset (Int × Int)).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

private def mod2H1 (g : Nat) (α : Fin g → Int × Int) : Fin g → Bool × Bool :=
  fun i => (decide ((α i).1 % 2 = 1), decide ((α i).2 % 2 = 1))

private lemma genusDehnSqStep_mod2 (g : Nat) (α γ : Fin g → Int × Int)
    (h : GenusDehnSqStep g α γ) :
    mod2H1 g α = mod2H1 g γ := by
  rcases h with ⟨β, _, hγ⟩
  funext i
  dsimp [mod2H1]
  rw [hγ i]
  dsimp
  have h1 : 2 * genusOmega g α β * (β i).1 = 2 * (genusOmega g α β * (β i).1) :=
    Int.mul_assoc _ _ _
  have h2 : 2 * genusOmega g α β * (β i).2 = 2 * (genusOmega g α β * (β i).2) :=
    Int.mul_assoc _ _ _
  rw [h1, h2]
  have he1 : ((α i).1 + 2 * (genusOmega g α β * (β i).1)) % 2 = (α i).1 % 2 := by omega
  have he2 : ((α i).2 + 2 * (genusOmega g α β * (β i).2)) % 2 = (α i).2 % 2 := by omega
  rw [he1, he2]

private lemma genusDehnSq_mod2 (g : Nat) (α γ : Fin g → Int × Int)
    (h : Relation.ReflTransGen (GenusDehnSqStep g) α γ) :
    mod2H1 g α = mod2H1 g γ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (genusDehnSqStep_mod2 g _ _ hstep)

private lemma exists_primitive_of_nonzero_mod2 (g : Nat) (v : Fin g → Bool × Bool)
    (hv : v ≠ fun _ => (false, false)) :
    ∃ α : Fin g → Int × Int, IsPrimitiveH1 g α ∧ mod2H1 g α = v := by
  let α : Fin g → Int × Int :=
    fun i => (if (v i).1 then 1 else 0, if (v i).2 then 1 else 0)
  have hbit : ∀ b : Bool, decide ((if b then (1 : Int) else 0) % 2 = 1) = b := by
    intro b
    cases b <;> decide
  have hmod : mod2H1 g α = v := by
    funext i
    dsimp [mod2H1, α]
    exact Prod.ext (hbit (v i).1) (hbit (v i).2)
  have hex : ∃ i₀ : Fin g, v i₀ ≠ (false, false) := by
    by_contra hall
    apply hv
    funext i
    by_contra hne
    exact hall ⟨i, hne⟩
  obtain ⟨i₀, hi₀⟩ := hex
  let β : Fin g → Int × Int :=
    fun i => if i = i₀ then (if (v i₀).1 then (0, 1) else (-1, 0)) else (0, 0)
  have hprim : IsPrimitiveH1 g α := by
    refine ⟨β, ?_⟩
    dsimp [genusOmega]
    rw [Finset.sum_eq_single i₀]
    · dsimp [α, β]
      simp only [↓reduceIte]
      cases h1 : (v i₀).1
      · cases h2 : (v i₀).2
        · exfalso
          exact hi₀ (Prod.ext h1 h2)
        · simp
      · simp
    · intro j _ hj
      dsimp [β]
      simp [hj]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  exact ⟨α, hprim, hmod⟩

private lemma part4_genus_dehn2_lower :
    ∀ (g : Nat) (S : Finset (Fin g → Int × Int)),
      (∀ α : Fin g → Int × Int, IsPrimitiveH1 g α →
        ∃ γ ∈ S, Relation.ReflTransGen (GenusDehnSqStep g) α γ) →
      2 ^ (2 * g) - 1 ≤ S.card := by
  intro g S hS
  let z : Fin g → Bool × Bool := fun _ => (false, false)
  let T : Finset (Fin g → Bool × Bool) := Finset.univ.erase z
  have hsurj : Set.SurjOn (mod2H1 g) (S : Set (Fin g → Int × Int))
      (T : Set (Fin g → Bool × Bool)) := by
    intro v hv
    have hvne : v ≠ z := (Finset.mem_erase.mp hv).1
    obtain ⟨α, hprim, hmod⟩ := exists_primitive_of_nonzero_mod2 g v hvne
    obtain ⟨γ, hγS, hreach⟩ := hS α hprim
    refine ⟨γ, hγS, ?_⟩
    rw [← genusDehnSq_mod2 g α γ hreach, hmod]
  have hle : T.card ≤ S.card := Finset.card_le_card_of_surjOn (mod2H1 g) hsurj
  have hTcard : T.card = 2 ^ (2 * g) - 1 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hpow : (2 * 2) ^ g = 2 ^ (2 * g) := by
      rw [Nat.pow_mul]
    rw [hpow]
  omega

end OMA.P_mo_325529

theorem OMA.solution : type_of% @OMA.S_mo_325529.main :=
  ⟨OMA.P_mo_325529.part1_torus_dehn1,
   OMA.P_mo_325529.part2_torus_dehn2_upper,
   OMA.P_mo_325529.part3_torus_dehn2_lower,
   OMA.P_mo_325529.part4_genus_dehn2_lower⟩
