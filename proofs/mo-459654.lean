import OMAStatements.S_mo_459654

namespace OMA.S_mo_459654

/-! ### Part 1: Hurwitz 84(g - 1) Bound and (2, 3, 7) Characterization -/

private lemma muDen_pos (m : List Nat) (hm : ∀ x ∈ m, 2 ≤ x) : 0 < muDen m := by
  induction m with
  | nil => simp [muDen]
  | cons x xs ih =>
    have hx : 2 ≤ x := hm x (by simp)
    have hxs : 0 < muDen xs := ih (fun y hy => hm y (by simp [hy]))
    simp only [muDen]
    exact Nat.mul_pos (by omega) hxs

private lemma branchNum_ge_half_mul_len (m : List Nat) (hm : ∀ x ∈ m, 2 ≤ x) :
    m.length * muDen m ≤ 2 * branchNum m := by
  induction m with
  | nil => simp [muDen, branchNum]
  | cons x xs ih =>
    have hx : 2 ≤ x := hm x (by simp)
    have hxs := ih (fun y hy => hm y (by simp [hy]))
    simp only [List.length_cons, muDen, branchNum]
    have h1 : x * muDen xs ≤ 2 * ((x - 1) * muDen xs) := by
      have h2x : x ≤ 2 * (x - 1) := by omega
      calc x * muDen xs ≤ (2 * (x - 1)) * muDen xs := Nat.mul_le_mul_right _ h2x
        _ = 2 * ((x - 1) * muDen xs) := by rw [Nat.mul_assoc]
    have h2 : xs.length * (x * muDen xs) ≤ 2 * (x * branchNum xs) := by
      calc xs.length * (x * muDen xs) = x * (xs.length * muDen xs) := by
            rw [Nat.mul_left_comm]
        _ ≤ x * (2 * branchNum xs) := Nat.mul_le_mul_left x hxs
        _ = 2 * (x * branchNum xs) := by rw [Nat.mul_left_comm]
    calc (xs.length + 1) * (x * muDen xs)
        = xs.length * (x * muDen xs) + x * muDen xs := by
            rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 * (x * branchNum xs) + 2 * ((x - 1) * muDen xs) := Nat.add_le_add h2 h1
      _ = 2 * ((x - 1) * muDen xs + x * branchNum xs) := by
            rw [Nat.mul_add, Nat.add_comm]

private lemma muNum_triple_formula (a b c : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    muNum 0 [a, b, c] =
      (a : Int) * ((b : Int) * c) - (b : Int) * c - (a : Int) * c - (a : Int) * b := by
  simp only [muNum, muDen, branchNum, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have ha1 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
  have hb1 : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
  have hc1 : ((c - 1 : Nat) : Int) = (c : Int) - 1 := by omega
  push_cast
  rw [ha1, hb1, hc1]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  omega

private lemma muNum_quad_formula (a b c d : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) :
    muNum 0 [a, b, c, d] =
      2 * ((a : Int) * ((b : Int) * ((c : Int) * d))) - (b : Int) * ((c : Int) * d) -
        (a : Int) * ((c : Int) * d) - (a : Int) * ((b : Int) * d) - (a : Int) * ((b : Int) * c) := by
  simp only [muNum, muDen, branchNum, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have ha1 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
  have hb1 : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
  have hc1 : ((c - 1 : Nat) : Int) = (c : Int) - 1 := by omega
  have hd1 : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
  push_cast
  rw [ha1, hb1, hc1, hd1]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  omega

private lemma hurwitz_sorted_triple (x y z : Nat)
    (hx : 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hpos : 0 < (x : Int) * ((y : Int) * z) - (y : Int) * z - (x : Int) * z - (x : Int) * y) :
    (x : Int) * ((y : Int) * z) ≤
      42 * ((x : Int) * ((y : Int) * z) - (y : Int) * z - (x : Int) * z - (x : Int) * y) ∧
    (42 * ((x : Int) * ((y : Int) * z) - (y : Int) * z - (x : Int) * z - (x : Int) * y) =
      (x : Int) * ((y : Int) * z) ↔ x = 2 ∧ y = 3 ∧ z = 7) := by
  have hxyz_pos : 0 < x * (y * z) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hxyz_i : (0 : Int) < (x : Int) * ((y : Int) * z) := by exact_mod_cast hxyz_pos
  by_cases hx4 : 4 ≤ x
  · have h1 : 4 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right _ hx4
    have h2 : 4 * (x * z) ≤ x * (y * z) := by
      calc 4 * (x * z) = x * (4 * z) := by rw [Nat.mul_left_comm]
        _ ≤ x * (y * z) := Nat.mul_le_mul_left x (Nat.mul_le_mul_right z (by omega))
    have h3 : 4 * (x * y) ≤ x * (y * z) := by
      calc 4 * (x * y) = x * (y * 4) := by rw [Nat.mul_comm 4 (x * y), Nat.mul_assoc]
        _ ≤ x * (y * z) := Nat.mul_le_mul_left x (Nat.mul_le_mul_left y (by omega))
    have h1i : 4 * ((y : Int) * z) ≤ (x : Int) * ((y : Int) * z) := by exact_mod_cast h1
    have h2i : 4 * ((x : Int) * z) ≤ (x : Int) * ((y : Int) * z) := by exact_mod_cast h2
    have h3i : 4 * ((x : Int) * y) ≤ (x : Int) * ((y : Int) * z) := by exact_mod_cast h3
    refine ⟨by omega, ?_⟩
    exact ⟨fun heq => by omega, fun h => by omega⟩
  · by_cases hx3 : x = 3
    · subst hx3
      by_cases hy3 : y = 3
      · subst hy3
        have hz4 : 4 ≤ z := by omega
        refine ⟨by omega, ?_⟩
        exact ⟨fun heq => by omega, fun h => by omega⟩
      · have hy4 : 4 ≤ y := by omega
        have hz4 : 4 ≤ z := by omega
        have h1 : 12 * y ≤ 3 * (y * z) := by
          calc 12 * y = 3 * (y * 4) := by rw [Nat.mul_comm y 4, ← Nat.mul_assoc]
            _ ≤ 3 * (y * z) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left y hz4)
        have h2 : 12 * z ≤ 3 * (y * z) := by
          calc 12 * z = 3 * (4 * z) := by rw [← Nat.mul_assoc]
            _ ≤ 3 * (y * z) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right z hy4)
        have h1i : 12 * (y : Int) ≤ 3 * ((y : Int) * z) := by exact_mod_cast h1
        have h2i : 12 * (z : Int) ≤ 3 * ((y : Int) * z) := by exact_mod_cast h2
        refine ⟨by omega, ?_⟩
        exact ⟨fun heq => by omega, fun h => by omega⟩
    · have hx2 : x = 2 := by omega
      subst hx2
      by_cases hy2 : y = 2
      · subst hy2; omega
      · by_cases hy3 : y = 3
        · subst hy3
          have hz7 : 7 ≤ z := by omega
          refine ⟨by omega, ?_⟩
          exact ⟨fun heq => ⟨rfl, rfl, by omega⟩, fun ⟨_, _, hz⟩ => by subst hz; omega⟩
        · by_cases hy4 : y = 4
          · subst hy4
            have hz5 : 5 ≤ z := by omega
            refine ⟨by omega, ?_⟩
            exact ⟨fun heq => by omega, fun h => by omega⟩
          · have hy5 : 5 ≤ y := by omega
            have hz5 : 5 ≤ z := by omega
            have h1 : 10 * y ≤ 2 * (y * z) := by
              calc 10 * y = 2 * (y * 5) := by rw [Nat.mul_comm y 5, ← Nat.mul_assoc]
                _ ≤ 2 * (y * z) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left y hz5)
            have h2 : 10 * z ≤ 2 * (y * z) := by
              calc 10 * z = 2 * (5 * z) := by rw [← Nat.mul_assoc]
                _ ≤ 2 * (y * z) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right z hy5)
            have h1i : 10 * (y : Int) ≤ 2 * ((y : Int) * z) := by exact_mod_cast h1
            have h2i : 10 * (z : Int) ≤ 2 * ((y : Int) * z) := by exact_mod_cast h2
            refine ⟨by omega, ?_⟩
            exact ⟨fun heq => by omega, fun h => by omega⟩

private lemma triple_perm_identities (a b c : Int) :
    (a * (b * c) = a * (c * b) ∧
      a * (b * c) = b * (a * c) ∧
      a * (b * c) = b * (c * a) ∧
      a * (b * c) = c * (a * b) ∧
      a * (b * c) = c * (b * a)) ∧
    (a * b = b * a ∧ a * c = c * a ∧ b * c = c * b) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Int.mul_comm a b, Int.mul_comm a c, Int.mul_comm b c⟩
  · rw [Int.mul_comm b c]
  · rw [Int.mul_left_comm]
  · rw [Int.mul_left_comm, Int.mul_comm a c]
  · rw [Int.mul_comm a (b * c), Int.mul_comm b c, Int.mul_assoc, Int.mul_comm b a]
  · rw [Int.mul_comm a (b * c), Int.mul_comm b c, Int.mul_assoc]

private lemma hurwitz_triple (a b c : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hpos : 0 < muNum 0 [a, b, c]) :
    (muDen [a, b, c] : Int) ≤ 42 * muNum 0 [a, b, c] ∧
    (42 * muNum 0 [a, b, c] = (muDen [a, b, c] : Int) ↔ isHurwitzTriple [a, b, c]) := by
  rw [muNum_triple_formula a b c ha hb hc] at hpos ⊢
  have hden : (muDen [a, b, c] : Int) = (a : Int) * ((b : Int) * c) := by
    simp only [muDen, Nat.mul_one]; push_cast; rfl
  rw [hden]
  obtain ⟨⟨hacb, hbac, hbca, hcab, hcba⟩, hab_c, hac_c, hbc_c⟩ :=
    triple_perm_identities (a : Int) (b : Int) (c : Int)
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · have h := hurwitz_sorted_triple a b c ha hab hbc hpos
      refine ⟨h.1, h.2.trans ?_⟩
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact Or.inl rfl
      · rintro (h1 | h1 | h1 | h1 | h1 | h1) <;> cases h1 <;> omega
    · by_cases hac : a ≤ c
      · have hpos' : 0 < (a : Int) * ((c : Int) * b) - (c : Int) * b - (a : Int) * b - (a : Int) * c := by
          omega
        have h := hurwitz_sorted_triple a c b ha hac (by omega) hpos'
        refine ⟨by omega, ?_⟩
        have hiff : 42 * ((a : Int) * ((b : Int) * c) - (b : Int) * c - (a : Int) * c - (a : Int) * b) =
            (a : Int) * ((b : Int) * c) ↔
            42 * ((a : Int) * ((c : Int) * b) - (c : Int) * b - (a : Int) * b - (a : Int) * c) =
            (a : Int) * ((c : Int) * b) := by omega
        refine hiff.trans (h.2.trans ?_)
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inl rfl)
        · rintro (h3 | h3 | h3 | h3 | h3 | h3) <;> cases h3 <;> omega
      · have hpos' : 0 < (c : Int) * ((a : Int) * b) - (a : Int) * b - (c : Int) * b - (c : Int) * a := by
          omega
        have h := hurwitz_sorted_triple c a b hc (by omega) hab hpos'
        refine ⟨by omega, ?_⟩
        have hiff : 42 * ((a : Int) * ((b : Int) * c) - (b : Int) * c - (a : Int) * c - (a : Int) * b) =
            (a : Int) * ((b : Int) * c) ↔
            42 * ((c : Int) * ((a : Int) * b) - (a : Int) * b - (c : Int) * b - (c : Int) * a) =
            (c : Int) * ((a : Int) * b) := by omega
        refine hiff.trans (h.2.trans ?_)
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rintro (h3 | h3 | h3 | h3 | h3 | h3) <;> cases h3 <;> omega
  · by_cases hac : a ≤ c
    · have hpos' : 0 < (b : Int) * ((a : Int) * c) - (a : Int) * c - (b : Int) * c - (b : Int) * a := by
        omega
      have h := hurwitz_sorted_triple b a c hb (by omega) hac hpos'
      refine ⟨by omega, ?_⟩
      have hiff : 42 * ((a : Int) * ((b : Int) * c) - (b : Int) * c - (a : Int) * c - (a : Int) * b) =
          (a : Int) * ((b : Int) * c) ↔
          42 * ((b : Int) * ((a : Int) * c) - (a : Int) * c - (b : Int) * c - (b : Int) * a) =
          (b : Int) * ((a : Int) * c) := by omega
      refine hiff.trans (h.2.trans ?_)
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (h3 | h3 | h3 | h3 | h3 | h3) <;> cases h3 <;> omega
    · by_cases hbc : b ≤ c
      · have hpos' : 0 < (b : Int) * ((c : Int) * a) - (c : Int) * a - (b : Int) * a - (b : Int) * c := by
          omega
        have h := hurwitz_sorted_triple b c a hb hbc (by omega) hpos'
        refine ⟨by omega, ?_⟩
        have hiff : 42 * ((a : Int) * ((b : Int) * c) - (b : Int) * c - (a : Int) * c - (a : Int) * b) =
            (a : Int) * ((b : Int) * c) ↔
            42 * ((b : Int) * ((c : Int) * a) - (c : Int) * a - (b : Int) * a - (b : Int) * c) =
            (b : Int) * ((c : Int) * a) := by omega
        refine hiff.trans (h.2.trans ?_)
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rintro (h3 | h3 | h3 | h3 | h3 | h3) <;> cases h3 <;> omega
      · have hpos' : 0 < (c : Int) * ((b : Int) * a) - (b : Int) * a - (c : Int) * a - (c : Int) * b := by
          omega
        have h := hurwitz_sorted_triple c b a hc (by omega) (by omega) hpos'
        refine ⟨by omega, ?_⟩
        have hiff : 42 * ((a : Int) * ((b : Int) * c) - (b : Int) * c - (a : Int) * c - (a : Int) * b) =
            (a : Int) * ((b : Int) * c) ↔
            42 * ((c : Int) * ((b : Int) * a) - (b : Int) * a - (c : Int) * a - (c : Int) * b) =
            (c : Int) * ((b : Int) * a) := by omega
        refine hiff.trans (h.2.trans ?_)
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · rintro (h3 | h3 | h3 | h3 | h3 | h3) <;> cases h3 <;> omega

private lemma quad_mul_bound_a (a b c d k : Nat) (h : k ≤ a) :
    k * (b * (c * d)) ≤ a * (b * (c * d)) :=
  Nat.mul_le_mul_right _ h

private lemma quad_mul_bound_b (a b c d k : Nat) (h : k ≤ b) :
    k * (a * (c * d)) ≤ a * (b * (c * d)) := by
  calc k * (a * (c * d)) = a * (k * (c * d)) := by rw [Nat.mul_left_comm]
    _ ≤ a * (b * (c * d)) := Nat.mul_le_mul_left a (Nat.mul_le_mul_right _ h)

private lemma quad_mul_bound_c (a b c d k : Nat) (h : k ≤ c) :
    k * (a * (b * d)) ≤ a * (b * (c * d)) := by
  calc k * (a * (b * d)) = a * (b * (k * d)) := by
        rw [Nat.mul_left_comm, Nat.mul_left_comm k b d]
    _ ≤ a * (b * (c * d)) :=
        Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (Nat.mul_le_mul_right d h))

private lemma quad_mul_bound_d (a b c d k : Nat) (h : k ≤ d) :
    k * (a * (b * c)) ≤ a * (b * (c * d)) := by
  calc k * (a * (b * c)) = a * (b * (c * k)) := by
        rw [Nat.mul_left_comm, Nat.mul_left_comm k b c, Nat.mul_comm k c]
    _ ≤ a * (b * (c * d)) :=
        Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (Nat.mul_le_mul_left c h))

private lemma hurwitz_quad_strict (a b c d : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (hpos : 0 < muNum 0 [a, b, c, d]) :
    (muDen [a, b, c, d] : Int) < 42 * muNum 0 [a, b, c, d] := by
  rw [muNum_quad_formula a b c d ha hb hc hd] at hpos ⊢
  have hden : (muDen [a, b, c, d] : Int) = (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    simp only [muDen, Nat.mul_one]; push_cast; rfl
  rw [hden]
  have hden_pos : 0 < a * (b * (c * d)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  have hden_i : (0 : Int) < (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast hden_pos
  have ha2 : 2 * (b * (c * d)) ≤ a * (b * (c * d)) := quad_mul_bound_a a b c d 2 ha
  have hb2 : 2 * (a * (c * d)) ≤ a * (b * (c * d)) := quad_mul_bound_b a b c d 2 hb
  have hc2 : 2 * (a * (b * d)) ≤ a * (b * (c * d)) := quad_mul_bound_c a b c d 2 hc
  have hd2 : 2 * (a * (b * c)) ≤ a * (b * (c * d)) := quad_mul_bound_d a b c d 2 hd
  have ha2i : 2 * ((b : Int) * ((c : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast ha2
  have hb2i : 2 * ((a : Int) * ((c : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast hb2
  have hc2i : 2 * ((a : Int) * ((b : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast hc2
  have hd2i : 2 * ((a : Int) * ((b : Int) * c)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast hd2
  by_cases ha3 : 3 ≤ a
  · have h3 : 3 * (b * (c * d)) ≤ a * (b * (c * d)) := quad_mul_bound_a a b c d 3 ha3
    have h3i : 3 * ((b : Int) * ((c : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
      exact_mod_cast h3
    omega
  · by_cases hb3 : 3 ≤ b
    · have h3 : 3 * (a * (c * d)) ≤ a * (b * (c * d)) := quad_mul_bound_b a b c d 3 hb3
      have h3i : 3 * ((a : Int) * ((c : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
        exact_mod_cast h3
      omega
    · by_cases hc3 : 3 ≤ c
      · have h3 : 3 * (a * (b * d)) ≤ a * (b * (c * d)) := quad_mul_bound_c a b c d 3 hc3
        have h3i : 3 * ((a : Int) * ((b : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
          exact_mod_cast h3
        omega
      · by_cases hd3 : 3 ≤ d
        · have h3 : 3 * (a * (b * c)) ≤ a * (b * (c * d)) := quad_mul_bound_d a b c d 3 hd3
          have h3i : 3 * ((a : Int) * ((b : Int) * c)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
            exact_mod_cast h3
          omega
        · have hae : a = 2 := by omega
          have hbe : b = 2 := by omega
          have hce : c = 2 := by omega
          have hde : d = 2 := by omega
          subst hae hbe hce hde
          omega

private lemma hurwitz_mu_bound (h : Nat) (m : List Nat) (hm : ∀ x ∈ m, 2 ≤ x)
    (hpos : 0 < muNum h m) :
    (muDen m : Int) ≤ 42 * muNum h m ∧
    (42 * muNum h m = (muDen m : Int) ↔ h = 0 ∧ isHurwitzTriple m) := by
  have hden_pos : 0 < muDen m := muDen_pos m hm
  have hden_i : (0 : Int) < (muDen m : Int) := by exact_mod_cast hden_pos
  by_cases hh2 : 2 ≤ h
  · have hmu : 2 * (muDen m : Int) ≤ muNum h m := by
      simp only [muNum]
      have h1 : 2 * (muDen m : Int) ≤ (2 * (h : Int) - 2) * (muDen m : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : (0 : Int) ≤ (branchNum m : Int) := Int.natCast_nonneg _
      omega
    exact ⟨by omega, ⟨fun heq => by omega, fun ⟨hh0, _⟩ => by omega⟩⟩
  · by_cases hh1 : h = 1
    · subst hh1
      cases m with
      | nil => simp [muNum, muDen, branchNum] at hpos
      | cons x xs =>
        have hlen := branchNum_ge_half_mul_len (x :: xs) hm
        have h1 : muDen (x :: xs) ≤ 2 * branchNum (x :: xs) := by
          calc muDen (x :: xs) = 1 * muDen (x :: xs) := (Nat.one_mul _).symm
            _ ≤ (x :: xs).length * muDen (x :: xs) := Nat.mul_le_mul_right _ (by simp)
            _ ≤ 2 * branchNum (x :: xs) := hlen
        have h1i : (muDen (x :: xs) : Int) ≤ 2 * (branchNum (x :: xs) : Int) := by
          exact_mod_cast h1
        have h2mu : (muDen (x :: xs) : Int) ≤ 2 * muNum 1 (x :: xs) := by
          simp only [muNum]; omega
        exact ⟨by omega, ⟨fun heq => by omega, fun ⟨hh0, _⟩ => by omega⟩⟩
    · have hh0 : h = 0 := by omega
      subst hh0
      match m with
      | [] => simp [muNum, muDen, branchNum] at hpos
      | [a] =>
        have ha : 2 ≤ a := hm a (by simp)
        simp [muNum, muDen, branchNum] at hpos
        omega
      | [a, b] =>
        have ha : 2 ≤ a := hm a (by simp)
        have hb : 2 ≤ b := hm b (by simp)
        simp only [muNum, muDen, branchNum, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hpos
        have ha1 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
        have hb1 : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
        push_cast at hpos
        rw [ha1, hb1] at hpos
        simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul] at hpos
        omega
      | [a, b, c] =>
        have ha : 2 ≤ a := hm a (by simp)
        have hb : 2 ≤ b := hm b (by simp)
        have hc : 2 ≤ c := hm c (by simp)
        have ht := hurwitz_triple a b c ha hb hc hpos
        exact ⟨ht.1, ht.2.trans ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩⟩
      | [a, b, c, d] =>
        have ha : 2 ≤ a := hm a (by simp)
        have hb : 2 ≤ b := hm b (by simp)
        have hc : 2 ≤ c := hm c (by simp)
        have hd : 2 ≤ d := hm d (by simp)
        have hq := hurwitz_quad_strict a b c d ha hb hc hd hpos
        refine ⟨by omega, ?_⟩
        constructor
        · intro heq; omega
        · rintro ⟨_, ht⟩
          rcases ht with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
      | a :: b :: c :: d :: e :: rest =>
        have hlen := branchNum_ge_half_mul_len (a :: b :: c :: d :: e :: rest) hm
        have h5 : 5 * muDen (a :: b :: c :: d :: e :: rest) ≤
            2 * branchNum (a :: b :: c :: d :: e :: rest) := by
          calc 5 * muDen (a :: b :: c :: d :: e :: rest)
              ≤ (a :: b :: c :: d :: e :: rest).length * muDen (a :: b :: c :: d :: e :: rest) :=
                Nat.mul_le_mul_right _ (by simp)
            _ ≤ 2 * branchNum (a :: b :: c :: d :: e :: rest) := hlen
        have h5i : 5 * (muDen (a :: b :: c :: d :: e :: rest) : Int) ≤
            2 * (branchNum (a :: b :: c :: d :: e :: rest) : Int) := by
          exact_mod_cast h5
        have h2mu : (muDen (a :: b :: c :: d :: e :: rest) : Int) ≤
            2 * muNum 0 (a :: b :: c :: d :: e :: rest) := by
          simp only [muNum]; omega
        refine ⟨by omega, ?_⟩
        constructor
        · intro heq; omega
        · rintro ⟨_, ht⟩
          rcases ht with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1

private lemma muNum_pos_of_data (d : SurfaceGroupActionData) :
    0 < muNum d.quotientGenus d.branchOrders := by
  have hden_pos : (0 : Int) < (muDen d.branchOrders : Int) := by
    exact_mod_cast muDen_pos d.branchOrders d.branch_ge_two
  have hg_pos : (0 : Int) < 2 * (d.genus : Int) - 2 := by
    have := d.genus_ge_two; omega
  have hprod_pos : 0 < (d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders := by
    rw [← d.riemannHurwitz]
    exact Int.mul_pos hg_pos hden_pos
  have hN_nonneg : (0 : Int) ≤ (d.groupOrder : Int) := Int.natCast_nonneg _
  by_cases hlt : 0 < muNum d.quotientGenus d.branchOrders
  · exact hlt
  · have hle : muNum d.quotientGenus d.branchOrders ≤ 0 := by omega
    have : (d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hN_nonneg hle
    omega

private lemma hurwitz_theorem (d : SurfaceGroupActionData) :
    d.groupOrder ≤ 84 * (d.genus - 1) ∧
      (d.groupOrder = 84 * (d.genus - 1) ↔
        d.quotientGenus = 0 ∧ isHurwitzTriple d.branchOrders) := by
  have hden_pos : (0 : Int) < (muDen d.branchOrders : Int) := by
    exact_mod_cast muDen_pos d.branchOrders d.branch_ge_two
  have hN_pos : (0 : Int) < (d.groupOrder : Int) := by
    exact_mod_cast d.groupOrder_pos
  have hmu_pos := muNum_pos_of_data d
  have hbound := hurwitz_mu_bound d.quotientGenus d.branchOrders d.branch_ge_two hmu_pos
  have hg1 : ((d.genus - 1 : Nat) : Int) = (d.genus : Int) - 1 := by
    have := d.genus_ge_two; omega
  have h84_eq : (84 * ((d.genus - 1 : Nat) : Int)) * (muDen d.branchOrders : Int) =
      (d.groupOrder : Int) * (42 * muNum d.quotientGenus d.branchOrders) := by
    have hrh := d.riemannHurwitz
    calc (84 * ((d.genus - 1 : Nat) : Int)) * (muDen d.branchOrders : Int)
        = 42 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by
            rw [hg1]; simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega
      _ = 42 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by rw [hrh]
      _ = (d.groupOrder : Int) * (42 * muNum d.quotientGenus d.branchOrders) := by
            rw [Int.mul_left_comm]
  have hle_int : (d.groupOrder : Int) ≤ 84 * ((d.genus - 1 : Nat) : Int) := by
    have hmul : (d.groupOrder : Int) * (muDen d.branchOrders : Int) ≤
        (84 * ((d.genus - 1 : Nat) : Int)) * (muDen d.branchOrders : Int) := by
      rw [h84_eq]
      exact Int.mul_le_mul_of_nonneg_left hbound.1 (by omega)
    exact Int.le_of_mul_le_mul_right hmul hden_pos
  refine ⟨by exact_mod_cast hle_int, ?_⟩
  constructor
  · intro heq
    have heq_int : (d.groupOrder : Int) = 84 * ((d.genus - 1 : Nat) : Int) := by
      exact_mod_cast heq
    have h42 : (d.groupOrder : Int) * (42 * muNum d.quotientGenus d.branchOrders) =
        (d.groupOrder : Int) * (muDen d.branchOrders : Int) := by
      rw [← h84_eq, heq_int]
    have h42' : 42 * muNum d.quotientGenus d.branchOrders = (muDen d.branchOrders : Int) :=
      Int.eq_of_mul_eq_mul_left (by omega) h42
    exact hbound.2.mp h42'
  · intro hchar
    have h42' : 42 * muNum d.quotientGenus d.branchOrders = (muDen d.branchOrders : Int) :=
      hbound.2.mpr hchar
    have hmul : (84 * ((d.genus - 1 : Nat) : Int)) * (muDen d.branchOrders : Int) =
        (d.groupOrder : Int) * (muDen d.branchOrders : Int) := by
      rw [h84_eq, h42']
    have heq_int : (d.groupOrder : Int) = 84 * ((d.genus - 1 : Nat) : Int) :=
      (Int.eq_of_mul_eq_mul_right (by omega) hmul).symm
    exact_mod_cast heq_int

/-! ### Part 2: Wiman's 4g + 2 Cyclic Bound and Sharpness -/

private lemma coprime_of_lcm_eq {a b d₁ d₂ N : Nat} (hN : 0 < N)
    (ha : a * d₁ = N) (hb : b * d₂ = N) (hlcm : Nat.lcm a b = N) :
    Nat.Coprime d₁ d₂ := by
  set k := Nat.gcd d₁ d₂
  rcases Nat.gcd_dvd_left d₁ d₂ with ⟨q₁, hq₁⟩
  rcases Nat.gcd_dvd_right d₁ d₂ with ⟨q₂, hq₂⟩
  have hk_pos : 0 < k := by
    cases hk : k with
    | zero =>
      dsimp only [k] at hk
      rw [hk, Nat.zero_mul] at hq₁
      rw [hq₁, Nat.mul_zero] at ha
      omega
    | succ _ => exact Nat.zero_lt_succ _
  have heq : k * (a * q₁) = k * (b * q₂) := by
    calc k * (a * q₁) = a * (k * q₁) := by rw [Nat.mul_left_comm]
      _ = a * d₁ := by rw [← hq₁]
      _ = N := ha
      _ = b * d₂ := hb.symm
      _ = b * (k * q₂) := by rw [hq₂]
      _ = k * (b * q₂) := by rw [Nat.mul_left_comm]
  have hM : a * q₁ = b * q₂ := Nat.eq_of_mul_eq_mul_left hk_pos heq
  have hlcmM : N ∣ a * q₁ := by
    rw [← hlcm]
    exact Nat.lcm_dvd ⟨q₁, rfl⟩ ⟨q₂, hM⟩
  have hN_eq : N = k * (a * q₁) := by
    calc N = a * d₁ := ha.symm
      _ = a * (k * q₁) := by rw [hq₁]
      _ = k * (a * q₁) := by rw [Nat.mul_left_comm]
  have hM_pos : 0 < a * q₁ := by
    cases hm : a * q₁ with
    | zero => rw [hm, Nat.mul_zero] at hN_eq; omega
    | succ _ => exact Nat.zero_lt_succ _
  have hle : k * (a * q₁) ≤ a * q₁ := by
    rw [← hN_eq]
    exact Nat.le_of_dvd hM_pos hlcmM
  have hk_le : k ≤ 1 := by
    by_cases h1 : k ≤ 1
    · exact h1
    · have : 2 * (a * q₁) ≤ k * (a * q₁) := Nat.mul_le_mul_right _ (by omega)
      omega
  exact show Nat.gcd d₁ d₂ = 1 by omega

private lemma wiman_sorted_d (x y z N : Nat)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz2 : 2 * z ≤ N)
    (hcop12 : Nat.Coprime x y) (hcop23 : Nat.Coprime y z)
    (hprod : x * y * z ≤ N) :
    2 * (x + y + z) ≤ N + 6 := by
  by_cases hx1 : x = 1
  · subst hx1
    by_cases hy1 : y = 1
    · subst hy1; omega
    · by_cases hy2 : y = 2
      · subst hy2; omega
      · have hy3 : 3 ≤ y := by omega
        have hz4 : 4 ≤ z := by
          by_cases h4 : 4 ≤ z
          · exact h4
          · have hy3' : y = 3 := by omega
            have hz3' : z = 3 := by omega
            subst hy3' hz3'
            have h33 : Nat.gcd 3 3 = 3 := by decide
            have : Nat.gcd 3 3 = 1 := hcop23
            omega
        have h1 : 2 * y + 2 * z ≤ y * z + 4 := by
          have hmul : 2 ≤ (y - 2) * (z - 2) := by
            calc 2 = 1 * 2 := rfl
              _ ≤ (y - 2) * (z - 2) := Nat.mul_le_mul (by omega) (by omega)
          have hy2' : ((y - 2 : Nat) : Int) = (y : Int) - 2 := by omega
          have hz2' : ((z - 2 : Nat) : Int) = (z : Int) - 2 := by omega
          have hmuli : (2 : Int) ≤ ((y - 2 : Nat) : Int) * ((z - 2 : Nat) : Int) := by
            exact_mod_cast hmul
          rw [hy2', hz2'] at hmuli
          simp only [Int.mul_sub, Int.sub_mul] at hmuli
          have : 2 * (y : Int) + 2 * (z : Int) ≤ (y : Int) * z + 4 := by omega
          exact_mod_cast this
        have h2 : y * z ≤ N := by simpa using hprod
        omega
  · have hx2 : 2 ≤ x := by omega
    have hy3 : 3 ≤ y := by
      by_cases h3 : 3 ≤ y
      · exact h3
      · have hx2' : x = 2 := by omega
        have hy2' : y = 2 := by omega
        subst hx2' hy2'
        have h22 : Nat.gcd 2 2 = 2 := by decide
        have : Nat.gcd 2 2 = 1 := hcop12
        omega
    have hxy6 : 6 ≤ x * y := Nat.mul_le_mul hx2 hy3
    have h1 : 6 * z ≤ x * y * z := Nat.mul_le_mul_right z hxy6
    omega

private lemma wiman_triple_d (d₁ d₂ d₃ N : Nat)
    (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) (h3 : 1 ≤ d₃)
    (hd1 : 2 * d₁ ≤ N) (hd2 : 2 * d₂ ≤ N) (hd3 : 2 * d₃ ≤ N)
    (hc12 : Nat.Coprime d₁ d₂) (hc13 : Nat.Coprime d₁ d₃) (hc23 : Nat.Coprime d₂ d₃)
    (hprod : d₁ * d₂ * d₃ ≤ N) :
    2 * (d₁ + d₂ + d₃) ≤ N + 6 := by
  by_cases h12 : d₁ ≤ d₂
  · by_cases h23 : d₂ ≤ d₃
    · exact wiman_sorted_d d₁ d₂ d₃ N h1 h12 h23 hd3 hc12 hc23 hprod
    · by_cases h13 : d₁ ≤ d₃
      · have := wiman_sorted_d d₁ d₃ d₂ N h1 h13 (by omega) hd2 hc13 hc23.symm
          (by calc d₁ * d₃ * d₂ = d₁ * d₂ * d₃ := by rw [Nat.mul_right_comm]
            _ ≤ N := hprod)
        omega
      · have := wiman_sorted_d d₃ d₁ d₂ N h3 (by omega) h12 hd2 hc13.symm hc12
          (by calc d₃ * d₁ * d₂ = d₁ * d₂ * d₃ := by rw [Nat.mul_comm d₃ d₁, Nat.mul_right_comm]
            _ ≤ N := hprod)
        omega
  · by_cases h13 : d₁ ≤ d₃
    · have := wiman_sorted_d d₂ d₁ d₃ N h2 (by omega) h13 hd3 hc12.symm hc13
        (by calc d₂ * d₁ * d₃ = d₁ * d₂ * d₃ := by rw [Nat.mul_comm d₂ d₁]
          _ ≤ N := hprod)
      omega
    · by_cases h23 : d₂ ≤ d₃
      · have := wiman_sorted_d d₂ d₃ d₁ N h2 h23 (by omega) hd1 hc23 hc13.symm
          (by calc d₂ * d₃ * d₁ = d₁ * d₂ * d₃ := by rw [Nat.mul_comm (d₂ * d₃) d₁, ← Nat.mul_assoc]
            _ ≤ N := hprod)
        omega
      · have := wiman_sorted_d d₃ d₂ d₁ N h3 (by omega) (by omega) hd1 hc23.symm hc12.symm
          (by
            have hmul : d₃ * d₂ * d₁ = d₁ * d₂ * d₃ := by
              rw [Nat.mul_comm d₃ d₂, Nat.mul_comm (d₂ * d₃) d₁, ← Nat.mul_assoc]
            omega)
        omega

private lemma quad_three_ge_three (a b c d : Nat) (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hd : 3 ≤ d) :
    2 * ((b : Int) * ((c : Int) * d) + (a : Int) * ((c : Int) * d) +
      (a : Int) * ((b : Int) * d) + (a : Int) * ((b : Int) * c)) ≤
      3 * ((a : Int) * ((b : Int) * ((c : Int) * d))) := by
  have h1 : 2 * (b * (c * d)) ≤ a * (b * (c * d)) := quad_mul_bound_a a b c d 2 ha
  have h2 : 3 * (a * (c * d)) ≤ a * (b * (c * d)) := quad_mul_bound_b a b c d 3 hb
  have h3 : 3 * (a * (b * d)) ≤ a * (b * (c * d)) := quad_mul_bound_c a b c d 3 hc
  have h4 : 3 * (a * (b * c)) ≤ a * (b * (c * d)) := quad_mul_bound_d a b c d 3 hd
  have h1i : 2 * ((b : Int) * ((c : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast h1
  have h2i : 3 * ((a : Int) * ((c : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast h2
  have h3i : 3 * ((a : Int) * ((b : Int) * d)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast h3
  have h4i : 3 * ((a : Int) * ((b : Int) * c)) ≤ (a : Int) * ((b : Int) * ((c : Int) * d)) := by
    exact_mod_cast h4
  omega

private lemma quad_two_twos (x y N : Nat) (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hl1 : Nat.lcm 2 y = N) (hl2 : Nat.lcm 2 x = N)
    (hlt : (x : Int) * y < 2 * (x : Int) + 2 * (y : Int)) :
    N ≤ 6 := by
  have hxy : (x - 2) * (y - 2) < 4 := by
    have hx' : ((x - 2 : Nat) : Int) = (x : Int) - 2 := by omega
    have hy' : ((y - 2 : Nat) : Int) = (y : Int) - 2 := by omega
    have hprod : ((x - 2 : Nat) : Int) * ((y - 2 : Nat) : Int) < 4 := by
      rw [hx', hy']
      simp only [Int.mul_sub, Int.sub_mul]
      omega
    exact_mod_cast hprod
  have hcases : (x = 3 ∧ y = 3) ∨ (x = 3 ∧ y = 4) ∨ (x = 3 ∧ y = 5) ∨
      (x = 4 ∧ y = 3) ∨ (x = 5 ∧ y = 3) := by
    by_cases hx3 : x = 3
    · subst hx3
      have : y - 2 < 4 := by simpa using hxy
      omega
    · by_cases hy3 : y = 3
      · subst hy3
        have : x - 2 < 4 := by simpa using hxy
        omega
      · exfalso
        have : 4 ≤ (x - 2) * (y - 2) := Nat.mul_le_mul (show 2 ≤ x - 2 by omega) (show 2 ≤ y - 2 by omega)
        omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : N = 6 := by rw [← hl1]; decide
    omega
  · exfalso; rw [← hl1] at hl2; revert hl2; decide
  · exfalso; rw [← hl1] at hl2; revert hl2; decide
  · exfalso; rw [← hl1] at hl2; revert hl2; decide
  · exfalso; rw [← hl1] at hl2; revert hl2; decide

private lemma wiman_quad (a b c d N : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hda : a ∣ N) (hdb : b ∣ N) (hdc : c ∣ N) (hdd : d ∣ N)
    (hl0 : Nat.lcm b (Nat.lcm c d) = N)
    (hl1 : Nat.lcm a (Nat.lcm c d) = N)
    (hl2 : Nat.lcm a (Nat.lcm b d) = N)
    (hl3 : Nat.lcm a (Nat.lcm b c) = N)
    (hpos : 0 < muNum 0 [a, b, c, d]) :
    (muDen [a, b, c, d] : Int) ≤ 2 * muNum 0 [a, b, c, d] ∨ N ≤ 6 := by
  by_cases hhalf : (muDen [a, b, c, d] : Int) ≤ 2 * muNum 0 [a, b, c, d]
  · exact Or.inl hhalf
  · right
    rw [muNum_quad_formula a b c d ha hb hc hd] at hhalf hpos
    have hden : (muDen [a, b, c, d] : Int) = (a : Int) * ((b : Int) * ((c : Int) * d)) := by
      simp only [muDen, Nat.mul_one]; push_cast; rfl
    rw [hden] at hhalf
    have hlt : 3 * ((a : Int) * ((b : Int) * ((c : Int) * d))) <
        2 * ((b : Int) * ((c : Int) * d) + (a : Int) * ((c : Int) * d) +
          (a : Int) * ((b : Int) * d) + (a : Int) * ((b : Int) * c)) := by
      omega
    by_cases ha2 : a = 2
    · subst ha2
      simp only [Nat.cast_ofNat] at hlt
      by_cases hb2 : b = 2
      · subst hb2
        simp only [Nat.cast_ofNat] at hlt
        by_cases hc2 : c = 2
        · subst hc2
          have hd3 : 3 ≤ d := by omega
          have hN2 : N = 2 := by rw [← hl3]; decide
          rw [hN2] at hdd
          have : d ≤ 2 := Nat.le_of_dvd (by decide) hdd
          omega
        · by_cases hd2 : d = 2
          · subst hd2
            have hN2 : N = 2 := by rw [← hl2]; decide
            rw [hN2] at hdc
            have : c ≤ 2 := Nat.le_of_dvd (by decide) hdc
            omega
          · have hlc : Nat.lcm 2 c = N := by
              have : Nat.lcm 2 (Nat.lcm 2 c) = Nat.lcm 2 c := by
                rw [← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl3
            have hld : Nat.lcm 2 d = N := by
              have : Nat.lcm 2 (Nat.lcm 2 d) = Nat.lcm 2 d := by
                rw [← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl2
            have hlt' : (c : Int) * d < 2 * (c : Int) + 2 * (d : Int) := by
              have h1 : (2 : Int) * (2 * ((c : Int) * d)) = 4 * ((c : Int) * d) := by
                rw [← Int.mul_assoc]; rfl
              have h2 : (2 : Int) * (2 * (d : Int)) = 4 * d := by rw [← Int.mul_assoc]; rfl
              have h3 : (2 : Int) * (2 * (c : Int)) = 4 * c := by rw [← Int.mul_assoc]; rfl
              omega
            exact quad_two_twos c d N (by omega) (by omega) hld hlc hlt'
      · by_cases hc2 : c = 2
        · subst hc2
          simp only [Nat.cast_ofNat] at hlt
          by_cases hd2 : d = 2
          · subst hd2
            have hN2 : N = 2 := by rw [← hl1]; decide
            rw [hN2] at hdb
            have : b ≤ 2 := Nat.le_of_dvd (by decide) hdb
            omega
          · have hlb : Nat.lcm 2 b = N := by
              have : Nat.lcm 2 (Nat.lcm b 2) = Nat.lcm 2 b := by
                rw [Nat.lcm_comm b 2, ← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl3
            have hld : Nat.lcm 2 d = N := by
              have : Nat.lcm 2 (Nat.lcm 2 d) = Nat.lcm 2 d := by
                rw [← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl1
            have hlt' : (b : Int) * d < 2 * (b : Int) + 2 * (d : Int) := by
              have h1 : (b : Int) * (2 * (d : Int)) = 2 * ((b : Int) * d) := by
                rw [Int.mul_left_comm]
              have h2 : (2 : Int) * (2 * ((b : Int) * d)) = 4 * ((b : Int) * d) := by
                rw [← Int.mul_assoc]; rfl
              have h3 : (2 : Int) * (2 * (d : Int)) = 4 * d := by rw [← Int.mul_assoc]; rfl
              have h4 : (2 : Int) * ((b : Int) * 2) = 4 * b := by
                rw [Int.mul_comm (b : Int) 2, ← Int.mul_assoc]; rfl
              omega
            exact quad_two_twos b d N (by omega) (by omega) hld hlb hlt'
        · by_cases hd2 : d = 2
          · subst hd2
            simp only [Nat.cast_ofNat] at hlt
            have hlb : Nat.lcm 2 b = N := by
              have : Nat.lcm 2 (Nat.lcm b 2) = Nat.lcm 2 b := by
                rw [Nat.lcm_comm b 2, ← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl2
            have hlc : Nat.lcm 2 c = N := by
              have : Nat.lcm 2 (Nat.lcm c 2) = Nat.lcm 2 c := by
                rw [Nat.lcm_comm c 2, ← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl1
            have hlt' : (b : Int) * c < 2 * (b : Int) + 2 * (c : Int) := by
              have h1 : (b : Int) * ((c : Int) * 2) = 2 * ((b : Int) * c) := by
                rw [Int.mul_comm (c : Int) 2, Int.mul_left_comm]
              have h2 : (2 : Int) * (2 * ((b : Int) * c)) = 4 * ((b : Int) * c) := by
                rw [← Int.mul_assoc]; rfl
              have h3 : (2 : Int) * ((c : Int) * 2) = 4 * c := by
                rw [Int.mul_comm (c : Int) 2, ← Int.mul_assoc]; rfl
              have h4 : (2 : Int) * ((b : Int) * 2) = 4 * b := by
                rw [Int.mul_comm (b : Int) 2, ← Int.mul_assoc]; rfl
              omega
            exact quad_two_twos b c N (by omega) (by omega) hlc hlb hlt'
          · exfalso
            have h3 := quad_three_ge_three 2 b c d (by omega) (by omega) (by omega) (by omega)
            simp only [Nat.cast_ofNat] at h3
            omega
    · by_cases hb2 : b = 2
      · subst hb2
        simp only [Nat.cast_ofNat] at hlt
        by_cases hc2 : c = 2
        · subst hc2
          simp only [Nat.cast_ofNat] at hlt
          by_cases hd2 : d = 2
          · subst hd2
            have hN2 : N = 2 := by rw [← hl0]; decide
            rw [hN2] at hda
            have : a ≤ 2 := Nat.le_of_dvd (by decide) hda
            omega
          · have hla : Nat.lcm 2 a = N := by
              have : Nat.lcm a (Nat.lcm 2 2) = Nat.lcm 2 a := by
                rw [Nat.lcm_self, Nat.lcm_comm]
              rwa [this] at hl3
            have hld : Nat.lcm 2 d = N := by
              have : Nat.lcm 2 (Nat.lcm 2 d) = Nat.lcm 2 d := by
                rw [← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl0
            have hlt' : (a : Int) * d < 2 * (a : Int) + 2 * (d : Int) := by
              have h1 : (a : Int) * (2 * (2 * (d : Int))) = 4 * ((a : Int) * d) := by
                rw [Int.mul_left_comm (a : Int) 2, Int.mul_left_comm (a : Int) 2, ← Int.mul_assoc]; rfl
              have h2 : (a : Int) * (2 * (d : Int)) = 2 * ((a : Int) * d) := by
                rw [Int.mul_left_comm]
              have h3 : (2 : Int) * (2 * (d : Int)) = 4 * d := by rw [← Int.mul_assoc]; rfl
              have h4 : (a : Int) * (2 * (2 : Int)) = 4 * a := by
                rw [Int.mul_comm (a : Int) (2 * 2)]; rfl
              omega
            exact quad_two_twos a d N (by omega) (by omega) hld hla hlt'
        · by_cases hd2 : d = 2
          · subst hd2
            simp only [Nat.cast_ofNat] at hlt
            have hla : Nat.lcm 2 a = N := by
              have : Nat.lcm a (Nat.lcm 2 2) = Nat.lcm 2 a := by
                rw [Nat.lcm_self, Nat.lcm_comm]
              rwa [this] at hl2
            have hlc : Nat.lcm 2 c = N := by
              have : Nat.lcm 2 (Nat.lcm c 2) = Nat.lcm 2 c := by
                rw [Nat.lcm_comm c 2, ← Nat.lcm_assoc, Nat.lcm_self]
              rwa [this] at hl0
            have hlt' : (a : Int) * c < 2 * (a : Int) + 2 * (c : Int) := by
              have h1 : (a : Int) * (2 * ((c : Int) * 2)) = 4 * ((a : Int) * c) := by
                rw [Int.mul_comm (c : Int) 2, Int.mul_left_comm (a : Int) 2,
                  Int.mul_left_comm (a : Int) 2, ← Int.mul_assoc]; rfl
              have h2 : (a : Int) * ((c : Int) * 2) = 2 * ((a : Int) * c) := by
                rw [Int.mul_comm (c : Int) 2, Int.mul_left_comm]
              have h3 : (a : Int) * (2 * (c : Int)) = 2 * ((a : Int) * c) := by
                rw [Int.mul_left_comm]
              have h4 : (a : Int) * (2 * (2 : Int)) = 4 * a := by
                rw [Int.mul_comm (a : Int) (2 * 2)]; rfl
              have h5 : (2 : Int) * ((c : Int) * 2) = 4 * c := by
                rw [Int.mul_comm (c : Int) 2, ← Int.mul_assoc]; rfl
              omega
            exact quad_two_twos a c N (by omega) (by omega) hlc hla hlt'
          · exfalso
            have h3 := quad_three_ge_three 2 a c d (by omega) (by omega) (by omega) (by omega)
            simp only [Nat.cast_ofNat] at h3
            have h1 : (a : Int) * (2 * ((c : Int) * d)) = 2 * ((a : Int) * ((c : Int) * d)) := by
              rw [Int.mul_left_comm]
            have h2 : (a : Int) * (2 * (d : Int)) = 2 * ((a : Int) * d) := by
              rw [Int.mul_left_comm]
            have h4 : (a : Int) * (2 * (c : Int)) = 2 * ((a : Int) * c) := by
              rw [Int.mul_left_comm]
            omega
      · by_cases hc2 : c = 2
        · subst hc2
          simp only [Nat.cast_ofNat] at hlt
          by_cases hd2 : d = 2
          · subst hd2
            simp only [Nat.cast_ofNat] at hlt
            have hla : Nat.lcm 2 a = N := by
              have : Nat.lcm a (Nat.lcm 2 2) = Nat.lcm 2 a := by
                rw [Nat.lcm_self, Nat.lcm_comm]
              rwa [this] at hl1
            have hlb : Nat.lcm 2 b = N := by
              have : Nat.lcm b (Nat.lcm 2 2) = Nat.lcm 2 b := by
                rw [Nat.lcm_self, Nat.lcm_comm]
              rwa [this] at hl0
            have hlt' : (a : Int) * b < 2 * (a : Int) + 2 * (b : Int) := by
              have h1 : (a : Int) * ((b : Int) * (2 * 2)) = 4 * ((a : Int) * b) := by
                rw [Int.mul_comm (b : Int) (2 * 2), Int.mul_left_comm]; rfl
              have h2 : (a : Int) * ((b : Int) * 2) = 2 * ((a : Int) * b) := by
                rw [Int.mul_comm (b : Int) 2, Int.mul_left_comm]
              have h3 : (b : Int) * (2 * (2 : Int)) = 4 * b := by
                rw [Int.mul_comm (b : Int) (2 * 2)]; rfl
              have h4 : (a : Int) * (2 * (2 : Int)) = 4 * a := by
                rw [Int.mul_comm (a : Int) (2 * 2)]; rfl
              omega
            exact quad_two_twos a b N (by omega) (by omega) hlb hla hlt'
          · exfalso
            have h3 := quad_three_ge_three 2 a b d (by omega) (by omega) (by omega) (by omega)
            simp only [Nat.cast_ofNat] at h3
            have h1 : (a : Int) * ((b : Int) * (2 * (d : Int))) =
                2 * ((a : Int) * ((b : Int) * d)) := by
              rw [Int.mul_left_comm (b : Int) 2, Int.mul_left_comm]
            have h2 : (b : Int) * (2 * (d : Int)) = 2 * ((b : Int) * d) := by
              rw [Int.mul_left_comm]
            have h4 : (a : Int) * (2 * (d : Int)) = 2 * ((a : Int) * d) := by
              rw [Int.mul_left_comm]
            have h5 : (a : Int) * ((b : Int) * 2) = 2 * ((a : Int) * b) := by
              rw [Int.mul_comm (b : Int) 2, Int.mul_left_comm]
            omega
        · exfalso
          have h3 := quad_three_ge_three d a b c hd (by omega) (by omega) (by omega)
          have h1 : (a : Int) * ((b : Int) * ((c : Int) * d)) =
              (d : Int) * ((a : Int) * ((b : Int) * c)) := by
            rw [Int.mul_comm (c : Int) d, Int.mul_left_comm (b : Int) d,
              Int.mul_left_comm (a : Int) d]
          have h2 : (b : Int) * ((c : Int) * d) = (d : Int) * ((b : Int) * c) := by
            rw [Int.mul_comm (c : Int) d, Int.mul_left_comm]
          have h4 : (a : Int) * ((c : Int) * d) = (d : Int) * ((a : Int) * c) := by
            rw [Int.mul_comm (c : Int) d, Int.mul_left_comm]
          have h5 : (a : Int) * ((b : Int) * d) = (d : Int) * ((a : Int) * b) := by
            rw [Int.mul_comm (b : Int) d, Int.mul_left_comm]
          omega

private lemma wiman_bound (d : SurfaceGroupActionData) (hcyc : isCyclicSurfaceAction d) :
    d.groupOrder ≤ 4 * d.genus + 2 := by
  have hden_pos : (0 : Int) < (muDen d.branchOrders : Int) := by
    exact_mod_cast muDen_pos d.branchOrders d.branch_ge_two
  have hg_ge : 2 ≤ d.genus := d.genus_ge_two
  have hN_pos : 0 < d.groupOrder := d.groupOrder_pos
  have hmu_pos := muNum_pos_of_data d
  have from_half : (muDen d.branchOrders : Int) ≤ 2 * muNum d.quotientGenus d.branchOrders →
      d.groupOrder ≤ 4 * d.genus + 2 := by
    intro hhalf
    have h1 : (d.groupOrder : Int) * (muDen d.branchOrders : Int) ≤
        (d.groupOrder : Int) * (2 * muNum d.quotientGenus d.branchOrders) :=
      Int.mul_le_mul_of_nonneg_left hhalf (Int.natCast_nonneg _)
    have h2 : (d.groupOrder : Int) * (2 * muNum d.quotientGenus d.branchOrders) =
        (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by
      have hrh := d.riemannHurwitz
      calc (d.groupOrder : Int) * (2 * muNum d.quotientGenus d.branchOrders)
          = 2 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by
              rw [Int.mul_left_comm]
        _ = 2 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by rw [← hrh]
        _ = (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by
              simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega
    rw [h2] at h1
    have h3 : (d.groupOrder : Int) ≤ 4 * (d.genus : Int) - 4 :=
      Int.le_of_mul_le_mul_right h1 hden_pos
    omega
  by_cases hh2 : 2 ≤ d.quotientGenus
  · apply from_half
    simp only [muNum]
    have h1 : 2 * (muDen d.branchOrders : Int) ≤
        (2 * (d.quotientGenus : Int) - 2) * (muDen d.branchOrders : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (0 : Int) ≤ (branchNum d.branchOrders : Int) := Int.natCast_nonneg _
    omega
  · by_cases hh1 : d.quotientGenus = 1
    · apply from_half
      cases hbr : d.branchOrders with
      | nil =>
        rw [hh1, hbr] at hmu_pos
        simp [muNum, muDen, branchNum] at hmu_pos
      | cons x xs =>
        have hlen := branchNum_ge_half_mul_len d.branchOrders d.branch_ge_two
        have h1 : muDen d.branchOrders ≤ 2 * branchNum d.branchOrders := by
          calc muDen d.branchOrders = 1 * muDen d.branchOrders := (Nat.one_mul _).symm
            _ ≤ d.branchOrders.length * muDen d.branchOrders :=
                Nat.mul_le_mul_right _ (by rw [hbr]; simp)
            _ ≤ 2 * branchNum d.branchOrders := hlen
        have h1i : (muDen d.branchOrders : Int) ≤ 2 * (branchNum d.branchOrders : Int) := by
          exact_mod_cast h1
        rw [hh1]
        rw [hbr] at h1i
        simp only [muNum, Nat.cast_one]
        omega
    · have hh0 : d.quotientGenus = 0 := by omega
      have hdiv := hcyc.1
      have hlcm := hcyc.2 hh0
      rcases d with ⟨g, hg2, N, hNpos, hq, m, hbr, hrh⟩
      dsimp only at hh0 hdiv hlcm hden_pos hmu_pos from_half ⊢
      subst hh0
      match m with
      | [] =>
        simp [muNum, muDen, branchNum] at hmu_pos
      | [a] =>
        have ha : 2 ≤ a := hbr a (by simp)
        simp [muNum, muDen, branchNum] at hmu_pos
        omega
      | [a, b] =>
        have ha : 2 ≤ a := hbr a (by simp)
        have hb : 2 ≤ b := hbr b (by simp)
        simp only [muNum, muDen, branchNum, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hmu_pos
        have ha1 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
        have hb1 : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
        push_cast at hmu_pos
        rw [ha1, hb1] at hmu_pos
        simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul] at hmu_pos
        omega
      | [a, b, c] =>
        have ha : 2 ≤ a := hbr a (by simp)
        have hb : 2 ≤ b := hbr b (by simp)
        have hc : 2 ≤ c := hbr c (by simp)
        rcases hdiv a (by simp) with ⟨d₁, hd₁⟩
        rcases hdiv b (by simp) with ⟨d₂, hd₂⟩
        rcases hdiv c (by simp) with ⟨d₃, hd₃⟩
        have hl0 : Nat.lcm b c = N := by
          have := hlcm ⟨0, by simp⟩
          simpa [listLcm, eraseAt] using this
        have hl1 : Nat.lcm a c = N := by
          have := hlcm ⟨1, by simp⟩
          simpa [listLcm, eraseAt] using this
        have hl2 : Nat.lcm a b = N := by
          have := hlcm ⟨2, by simp⟩
          simpa [listLcm, eraseAt] using this
        have hc12 : Nat.Coprime d₁ d₂ := coprime_of_lcm_eq hNpos hd₁.symm hd₂.symm hl2
        have hc13 : Nat.Coprime d₁ d₃ := coprime_of_lcm_eq hNpos hd₁.symm hd₃.symm hl1
        have hc23 : Nat.Coprime d₂ d₃ := coprime_of_lcm_eq hNpos hd₂.symm hd₃.symm hl0
        have hd1_pos : 1 ≤ d₁ := by
          cases h : d₁ with
          | zero => rw [h, Nat.mul_zero] at hd₁; omega
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hd2_pos : 1 ≤ d₂ := by
          cases h : d₂ with
          | zero => rw [h, Nat.mul_zero] at hd₂; omega
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hd3_pos : 1 ≤ d₃ := by
          cases h : d₃ with
          | zero => rw [h, Nat.mul_zero] at hd₃; omega
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have h2d1 : 2 * d₁ ≤ N := by
          calc 2 * d₁ ≤ a * d₁ := Nat.mul_le_mul_right d₁ ha
            _ = N := hd₁.symm
        have h2d2 : 2 * d₂ ≤ N := by
          calc 2 * d₂ ≤ b * d₂ := Nat.mul_le_mul_right d₂ hb
            _ = N := hd₂.symm
        have h2d3 : 2 * d₃ ≤ N := by
          calc 2 * d₃ ≤ c * d₃ := Nat.mul_le_mul_right d₃ hc
            _ = N := hd₃.symm
        have hd1N : d₁ ∣ N := ⟨a, by rw [hd₁, Nat.mul_comm]⟩
        have hd2N : d₂ ∣ N := ⟨b, by rw [hd₂, Nat.mul_comm]⟩
        have hd3N : d₃ ∣ N := ⟨c, by rw [hd₃, Nat.mul_comm]⟩
        have hd12N : d₁ * d₂ ∣ N := hc12.mul_dvd_of_dvd_of_dvd hd1N hd2N
        have hd123N : d₁ * d₂ * d₃ ∣ N :=
          (hc13.mul_left hc23).mul_dvd_of_dvd_of_dvd hd12N hd3N
        have hprod_le : d₁ * d₂ * d₃ ≤ N := Nat.le_of_dvd hNpos hd123N
        have hsum_le := wiman_triple_d d₁ d₂ d₃ N hd1_pos hd2_pos hd3_pos
          h2d1 h2d2 h2d3 hc12 hc13 hc23 hprod_le
        rw [muNum_triple_formula a b c ha hb hc] at hrh
        have hden : (muDen [a, b, c] : Int) = (a : Int) * ((b : Int) * c) := by
          simp only [muDen, Nat.mul_one]; push_cast; rfl
        rw [hden] at hrh
        have h1 : (N : Int) = (a : Int) * d₁ := by exact_mod_cast hd₁
        have h2 : (N : Int) = (b : Int) * d₂ := by exact_mod_cast hd₂
        have h3 : (N : Int) = (c : Int) * d₃ := by exact_mod_cast hd₃
        have ht1 : (N : Int) * ((b : Int) * c) = (d₁ : Int) * ((a : Int) * ((b : Int) * c)) := by
          rw [h1, Int.mul_comm (a : Int) d₁, Int.mul_assoc]
        have ht2 : (N : Int) * ((a : Int) * c) = (d₂ : Int) * ((a : Int) * ((b : Int) * c)) := by
          rw [h2, Int.mul_comm (b : Int) d₂, Int.mul_assoc, Int.mul_left_comm (b : Int) (a : Int)]
        have ht3 : (N : Int) * ((a : Int) * b) = (d₃ : Int) * ((a : Int) * ((b : Int) * c)) := by
          rw [h3, Int.mul_comm (c : Int) d₃, Int.mul_assoc,
            Int.mul_comm (c : Int) ((a : Int) * b), Int.mul_assoc]
        have hrh_d : (2 * (g : Int) - 2) * ((a : Int) * ((b : Int) * c)) =
            ((N : Int) - (d₁ : Int) - (d₂ : Int) - (d₃ : Int)) *
              ((a : Int) * ((b : Int) * c)) := by
          rw [hrh]
          simp only [Int.mul_sub, Int.sub_mul]
          rw [ht1, ht2, ht3]
        have habc_pos : 0 < a * (b * c) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
        have habc_i : (0 : Int) < (a : Int) * ((b : Int) * c) := by exact_mod_cast habc_pos
        have h2g : 2 * (g : Int) - 2 = (N : Int) - (d₁ : Int) - (d₂ : Int) - (d₃ : Int) :=
          Int.eq_of_mul_eq_mul_right (by omega) hrh_d
        omega
      | [a, b, c, d] =>
        have ha : 2 ≤ a := hbr a (by simp)
        have hb : 2 ≤ b := hbr b (by simp)
        have hc : 2 ≤ c := hbr c (by simp)
        have hd : 2 ≤ d := hbr d (by simp)
        have hl0 : Nat.lcm b (Nat.lcm c d) = N := by
          have := hlcm ⟨0, by simp⟩; simpa [listLcm, eraseAt] using this
        have hl1 : Nat.lcm a (Nat.lcm c d) = N := by
          have := hlcm ⟨1, by simp⟩; simpa [listLcm, eraseAt] using this
        have hl2 : Nat.lcm a (Nat.lcm b d) = N := by
          have := hlcm ⟨2, by simp⟩; simpa [listLcm, eraseAt] using this
        have hl3 : Nat.lcm a (Nat.lcm b c) = N := by
          have := hlcm ⟨3, by simp⟩; simpa [listLcm, eraseAt] using this
        rcases wiman_quad a b c d N ha hb hc hd
          (hdiv a (by simp)) (hdiv b (by simp)) (hdiv c (by simp)) (hdiv d (by simp))
          hl0 hl1 hl2 hl3 hmu_pos with hhalf | hN6
        · exact from_half hhalf
        · omega
      | a :: b :: c :: d :: e :: rest =>
        apply from_half
        have hlen := branchNum_ge_half_mul_len (a :: b :: c :: d :: e :: rest) hbr
        have h5 : 5 * muDen (a :: b :: c :: d :: e :: rest) ≤
            2 * branchNum (a :: b :: c :: d :: e :: rest) := by
          calc 5 * muDen (a :: b :: c :: d :: e :: rest)
              ≤ (a :: b :: c :: d :: e :: rest).length * muDen (a :: b :: c :: d :: e :: rest) :=
                Nat.mul_le_mul_right _ (by simp)
            _ ≤ 2 * branchNum (a :: b :: c :: d :: e :: rest) := hlen
        have h5i : 5 * (muDen (a :: b :: c :: d :: e :: rest) : Int) ≤
            2 * (branchNum (a :: b :: c :: d :: e :: rest) : Int) := by
          exact_mod_cast h5
        simp only [muNum]
        omega

private lemma wiman_sharp (g : Nat) (hg : 2 ≤ g) :
    ∃ d : SurfaceGroupActionData,
      d.genus = g ∧
      d.groupOrder = 4 * g + 2 ∧
      isCyclicSurfaceAction d ∧
      rankKG0 d.branchOrders = 6 * g + 4 ∧
      rankKG1 d.quotientGenus = 0 := by
  have hrh : (2 * (g : Int) - 2) * (muDen [4 * g + 2, 2 * g + 1, 2] : Int) =
      ((4 * g + 2 : Nat) : Int) * muNum 0 [4 * g + 2, 2 * g + 1, 2] := by
    rw [muNum_triple_formula (4 * g + 2) (2 * g + 1) 2 (by omega) (by omega) (by omega)]
    simp only [muDen, Nat.mul_one]
    set q : Int := 2 * (g : Int) + 1
    have h4 : ((4 * g + 2 : Nat) : Int) = 2 * q := by push_cast; omega
    have h2 : ((2 * g + 1 : Nat) : Int) = q := by push_cast; omega
    have h2g : 2 * (g : Int) - 2 = q - 3 := by omega
    have h2n : ((2 : Nat) : Int) = 2 := rfl
    rw [Nat.cast_mul, Nat.cast_mul, h4, h2, h2n, h2g]
    have hq2 : q * 2 = 2 * q := Int.mul_comm q 2
    have hq2q : (2 * q) * (q * 2) = 4 * (q * q) := by
      rw [hq2, Int.mul_left_comm (2 * q) 2 q, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    have hqq : (2 * q) * q = 2 * (q * q) := by rw [Int.mul_assoc]
    have hq4 : (2 * q) * 2 = 4 * q := by rw [Int.mul_comm (2 * q) 2, ← Int.mul_assoc]; rfl
    rw [hq2q, hq2, hq4, hqq]
    have hlhs : (q - 3) * (4 * (q * q)) = 4 * (q * (q * q)) - 12 * (q * q) := by
      rw [Int.sub_mul, Int.mul_left_comm q 4, ← Int.mul_assoc 3 4]; rfl
    have hrhs : (2 * q) * (4 * (q * q) - 2 * q - 4 * q - 2 * (q * q)) =
        4 * (q * (q * q)) - 12 * (q * q) := by
      have hmid : 4 * (q * q) - 2 * q - 4 * q - 2 * (q * q) = 2 * (q * q) - 6 * q := by omega
      rw [hmid, Int.mul_sub, Int.mul_assoc 2 q (2 * (q * q)), Int.mul_left_comm q 2 (q * q),
        ← Int.mul_assoc 2 2, Int.mul_assoc 2 q (6 * q), Int.mul_left_comm q 6 q,
        ← Int.mul_assoc 2 6]
      rfl
    rw [hlhs, hrhs]
  refine ⟨{
    genus := g
    genus_ge_two := hg
    groupOrder := 4 * g + 2
    groupOrder_pos := by omega
    quotientGenus := 0
    branchOrders := [4 * g + 2, 2 * g + 1, 2]
    branch_ge_two := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    riemannHurwitz := hrh
  }, rfl, rfl, ?_, ?_, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro x hx
      dsimp only at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
      · exact ⟨2 * g + 1, by omega⟩
    · intro _ i
      have hlcm0 : Nat.lcm (2 * g + 1) 2 = 4 * g + 2 := by
        have hcop : Nat.Coprime (2 * g + 1) 2 := by
          rw [Nat.Coprime, Nat.gcd_comm]
          rw [Nat.gcd_rec]
          have hmod : (2 * g + 1) % 2 = 1 := by omega
          rw [hmod]; decide
        rw [hcop.lcm_eq_mul]; omega
      have hlcm1 : Nat.lcm (4 * g + 2) 2 = 4 * g + 2 :=
        Nat.lcm_eq_left ⟨2 * g + 1, by omega⟩
      have hlcm2 : Nat.lcm (4 * g + 2) (2 * g + 1) = 4 * g + 2 :=
        Nat.lcm_eq_left ⟨2, by omega⟩
      rcases i with ⟨iv, hiv⟩
      have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by simp at hiv; omega
      rcases hcases with rfl | rfl | rfl
      · simpa [listLcm, eraseAt] using hlcm0
      · simpa [listLcm, eraseAt] using hlcm1
      · simpa [listLcm, eraseAt] using hlcm2
  · simp only [rankKG0, isotropyExcess, List.foldr]
    omega

/-! ### Part 3: Exact Mayer-Vietoris Computation of Equivariant K-Theory -/

private lemma finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (0 + ·) ih

private lemma finSum_split_head {k : Nat} (hk : 1 ≤ k) (f : Fin k → Int) :
    finSum f = f ⟨0, hk⟩ + finSum (fun j : Fin (k - 1) => f ⟨j.val + 1, by omega⟩) := by
  cases k with
  | zero => omega
  | succ n => rfl

private lemma finSum_split_last {k : Nat} (hk : 1 ≤ k) (f : Fin k → Int) :
    finSum f = finSum (fun j : Fin (k - 1) => f ⟨j.val, by omega⟩) + f ⟨k - 1, by omega⟩ := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [finSum, Nat.add_sub_cancel]
      omega
    | succ m =>
      have h1 : finSum f = f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i : Fin (m + 1) => f i.succ) :=
        rfl
      have h2 := ih (by omega) (fun i : Fin (m + 1) => f i.succ)
      have h3 : finSum (fun j : Fin (m + 1) => f ⟨j.val, by omega⟩) =
          f ⟨0, Nat.zero_lt_succ _⟩ +
          finSum (fun j : Fin m => f ⟨j.val + 1, by omega⟩) := rfl
      rw [h1, h2]
      change f ⟨0, _⟩ + (finSum (fun j : Fin m => f ⟨j.val + 1, by omega⟩) + f ⟨m + 1, by omega⟩) =
        finSum (fun j : Fin (m + 1) => f ⟨j.val, by omega⟩) + f ⟨m + 1, by omega⟩
      rw [h3]
      omega

private lemma mvEven_surjective (r : Nat) (m : Fin r → Nat) (hm : ∀ i : Fin r, 2 ≤ m i) :
    Function.Surjective (mvEvenMap r m) := by
  intro y
  refine ⟨(0, fun i k => if k.val = 0 then -y i else 0), ?_⟩
  funext i
  change (0 : Int) - finSum (fun k : Fin (m i) => if k.val = 0 then -y i else 0) = y i
  have hmi : 1 ≤ m i := by have := hm i; omega
  rw [finSum_split_head hmi]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [finSum_zero]
  omega

private def mvEvenKerEquiv (r : Nat) (m : Fin r → Nat) (hm : ∀ i : Fin r, 2 ≤ m i) :
    (mvEvenMap r m).ker ≃+ (Int × ((i : Fin r) → Fin (m i - 1) → Int)) where
  toFun x := (x.val.1, fun i j => x.val.2 i ⟨j.val + 1, by have := hm i; omega⟩)
  invFun y :=
    ⟨(y.1, fun i k =>
      if hk : k.val = 0 then y.1 - finSum (y.2 i)
      else y.2 i ⟨k.val - 1, by have := hm i; omega⟩), by
      change mvEvenMap r m _ = 0
      funext i
      change y.1 - finSum (fun k : Fin (m i) =>
        if hk : k.val = 0 then y.1 - finSum (y.2 i)
        else y.2 i ⟨k.val - 1, by have := hm i; omega⟩) = 0
      have hmi : 1 ≤ m i := by have := hm i; omega
      rw [finSum_split_head hmi]
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have htail : (fun j : Fin (m i - 1) => y.2 i ⟨j.val, j.isLt⟩) = y.2 i := by
        funext j; rfl
      rw [htail]
      omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i k
      dsimp only
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte]
        have hx : x.val.1 - finSum (x.val.2 i) = 0 := congrFun x.property i
        have hmi : 1 ≤ m i := by have := hm i; omega
        rw [finSum_split_head hmi] at hx
        have hk0 : k = ⟨0, hmi⟩ := Fin.ext hk
        rw [hk0]
        omega
      · simp only [hk, ↓reduceDIte]
        exact congrArg (x.val.2 i) (Fin.ext (by dsimp only; omega))
  right_inv y := by
    apply Prod.ext
    · rfl
    · funext i j
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  map_add' _ _ := rfl

private def mvOddKerEquiv (h r : Nat) :
    (mvOddMap h r).ker ≃+ (Fin (2 * h) → Int) where
  toFun x := x.val.1
  invFun w :=
    ⟨(w, 0), by
      change mvOddMap h r (w, 0) = 0
      funext i
      change (if hi : i.val < r - 1 then (0 : Fin (r - 1) → Int) ⟨i.val, hi⟩
        else -finSum (0 : Fin (r - 1) → Int)) = 0
      by_cases hi : i.val < r - 1
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        change -finSum (fun _ : Fin (r - 1) => (0 : Int)) = 0
        rw [finSum_zero]
        rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext j
      have hx := congrFun x.property ⟨j.val, by omega⟩
      change (if hi : j.val < r - 1 then x.val.2 ⟨j.val, hi⟩ else -finSum x.val.2) = 0 at hx
      simp only [j.isLt, ↓reduceDIte] at hx
      exact hx.symm
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma coordSum_surjective (r : Nat) (hr : 1 ≤ r) :
    Function.Surjective (coordSum r) := by
  intro k
  refine ⟨fun i => if i.val = 0 then k else 0, ?_⟩
  change finSum (fun i : Fin r => if i.val = 0 then k else 0) = k
  rw [finSum_split_head hr]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [finSum_zero]
  omega

private lemma coordSum_eq_zero_iff_mem_range (h r : Nat) (hr : 1 ≤ r) (y : Fin r → Int) :
    coordSum r y = 0 ↔ ∃ x, mvOddMap h r x = y := by
  constructor
  · intro hy
    refine ⟨(0, fun j => y ⟨j.val, by omega⟩), ?_⟩
    funext i
    change (if hi : i.val < r - 1 then y ⟨i.val, by omega⟩
      else -finSum (fun j : Fin (r - 1) => y ⟨j.val, by omega⟩)) = y i
    by_cases hi : i.val < r - 1
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hyi : y i = y ⟨r - 1, by omega⟩ := congrArg y (Fin.ext (by dsimp only; omega))
      rw [hyi]
      have hsum : finSum y = 0 := hy
      rw [finSum_split_last hr] at hsum
      omega
  · rintro ⟨x, rfl⟩
    change finSum (mvOddMap h r x) = 0
    rw [finSum_split_last hr]
    have h1 : (fun j : Fin (r - 1) => mvOddMap h r x ⟨j.val, by omega⟩) = x.2 := by
      funext j
      change (if hi : j.val < r - 1 then x.2 ⟨j.val, hi⟩ else -finSum x.2) = x.2 j
      simp [j.isLt]
    have h2 : mvOddMap h r x ⟨r - 1, by omega⟩ = -finSum x.2 := by
      change (if hi : r - 1 < r - 1 then x.2 ⟨r - 1, hi⟩ else -finSum x.2) = -finSum x.2
      simp
    rw [h1, h2]
    omega

end OMA.S_mo_459654

theorem OMA.solution : type_of% @OMA.S_mo_459654.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_459654.hurwitz_theorem
  · exact ⟨OMA.S_mo_459654.wiman_bound, OMA.S_mo_459654.wiman_sharp⟩
  · intro h r hr m hm
    exact ⟨OMA.S_mo_459654.mvEven_surjective r m hm,
      ⟨OMA.S_mo_459654.mvEvenKerEquiv r m hm⟩,
      ⟨OMA.S_mo_459654.mvOddKerEquiv h r⟩,
      OMA.S_mo_459654.coordSum_surjective r hr,
      OMA.S_mo_459654.coordSum_eq_zero_iff_mem_range h r hr⟩
  · refine ⟨?_, ?_⟩
    · intro h m
      simp only [OMA.S_mo_459654.rankKG0, OMA.S_mo_459654.rankKG1, OMA.S_mo_459654.bredonEulerChar]
      omega
    · intro m hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
