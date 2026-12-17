import OMAStatements.S_mo_338858

open OMA.S_mo_338858

private theorem part1_bruhat_logic :
    ∀ {W : Type} (le : W → W → Prop) (len : W → Nat) (extDim : W → W → Nat → Nat),
      (∀ y w : W, le y w → len y ≤ len w) →
      (∀ y w : W, ∀ j : Nat, extDim y w j ≠ 0 → le y w ∧ (j + len y) % 2 = len w % 2) →
      ∀ y w : W, len w < len y → ∀ j : Nat, extDim y w j = 0 := by
  intro W le len extDim hmono hprop y w hlt j
  cases h : extDim y w j with
  | zero => rfl
  | succ n =>
    have hne : extDim y w j ≠ 0 := by omega
    have hle : le y w := (hprop y w j hne).1
    have hlen : len y ≤ len w := hmono y w hle
    omega

private theorem part2_a2_coxeter :
    (∀ u v : Fin 6, ∀ i : Fin 3, s3Perm (s3Mul u v) i = s3Perm u (s3Perm v i)) ∧
    (∀ u v : Fin 6, s3Bruhat u v = true → s3Len u ≤ s3Len v) ∧
    (inWI 0 = true ∧ inWI 2 = true ∧ inWI 4 = true ∧ s3Len 0 < s3Len 2 ∧ s3Len 0 < s3Len 4) ∧
    (∀ y : Fin 6, inWI y = true → s3Len (s3Mul 1 y) = s3Len 1 + s3Len y) ∧
    (∀ y w : Fin 6, inWI y = true → inWI w = true →
      s3Bruhat y w = true → s3Bruhat (s3Mul 1 y) (s3Mul 1 w) = true) ∧
    (dotAction (s3Mul 1 0) (-2, 0, 2) = (-1, -1, 2) ∧
      dotAction (s3Mul 1 2) (-2, 0, 2) = (0, -1, 1) ∧
      dotAction (s3Mul 1 4) (-2, 0, 2) = (0, 0, 0)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma klR_eq_zero_of_ge4 (u v : Fin 6) (k : Nat) (hk : 4 ≤ k) :
    klR u v k = 0 := by
  unfold klR
  have h0 : (k == 0) = false := by
    cases k with | zero => omega | succ _ => rfl
  have h1 : (k == 1) = false := by
    cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ _ => rfl
  have h2 : (k == 2) = false := by
    cases k with
    | zero => omega
    | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
  have h3 : (k == 3) = false := by
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        cases k2 with
        | zero => omega
        | succ k3 => cases k3 with | zero => omega | succ _ => rfl
  by_cases huv : (u == v) = true
  · simp [huv, h0]
  · simp only [huv, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : s3Bruhat u v = true
    · simp only [hb, ↓reduceIte]
      rcases s3Len v - s3Len u with _ | d
      · rfl
      · rcases d with _ | d
        · simp [h0, h1]
        · rcases d with _ | d
          · simp [h0, h1, h2]
          · rcases d with _ | _
            · simp [h0, h1, h2, h3]
            · rfl
    · simp [hb]

private theorem part3a_klR_recursion :
    ∀ u v s : Fin 6, ∀ k : Nat,
      (s = 1 ∨ s = 2) → s3Len (s3Mul s v) < s3Len v →
      klR u v k =
        if s3Len (s3Mul s u) < s3Len u then
          klR (s3Mul s u) (s3Mul s v) k
        else
          (if k = 0 then 0 else klR (s3Mul s u) (s3Mul s v) (k - 1)) +
            ((if k = 0 then 0 else klR u (s3Mul s v) (k - 1)) - klR u (s3Mul s v) k) := by
  intro u v s k
  match k with
  | 0 => revert u v s; decide
  | 1 => revert u v s; decide
  | 2 => revert u v s; decide
  | 3 => revert u v s; decide
  | 4 => revert u v s; decide
  | k + 5 =>
    intro _ _
    have h1 := klR_eq_zero_of_ge4 u v (k + 5) (by omega)
    have h2 := klR_eq_zero_of_ge4 (s3Mul s u) (s3Mul s v) (k + 5) (by omega)
    have h3 := klR_eq_zero_of_ge4 (s3Mul s u) (s3Mul s v) (k + 4) (by omega)
    have h4 := klR_eq_zero_of_ge4 u (s3Mul s v) (k + 4) (by omega)
    have h5 := klR_eq_zero_of_ge4 u (s3Mul s v) (k + 5) (by omega)
    split
    · rw [h1, h2]
    · simp [h1, h3, h4, h5]

private lemma s3Bruhat_len_lt :
    ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v → s3Len u < s3Len v := by
  decide

private lemma klDualityRHS_zero_foldl (P : Fin 6 → Fin 6 → Nat → Int) (u v : Fin 6)
    (hih : ∀ z : Fin 6, s3Bruhat u z = true → u ≠ z → s3Bruhat z v = true → P z v 0 = 1) :
    ∀ (l : List (Fin 6)) (acc : Int),
      l.foldl
        (fun a z =>
          if s3Bruhat u z && u != z && s3Bruhat z v then
            a + polyMul (klR u z) (P z v) 0
          else a)
        acc =
      l.foldl
        (fun a z =>
          if s3Bruhat u z && u != z && s3Bruhat z v then
            a + polyMul (klR u z) (fun _ => 1) 0
          else a)
        acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons z zs ih =>
    intro acc
    simp only [List.foldl_cons]
    by_cases hcond : (s3Bruhat u z && u != z && s3Bruhat z v) = true
    · simp only [hcond, ↓reduceIte]
      have huz : s3Bruhat u z = true := by
        cases h1 : s3Bruhat u z <;> simp [h1] at hcond; rfl
      have hne : u ≠ z := by
        intro heq
        subst heq
        simp at hcond
      have hzv : s3Bruhat z v = true := by
        cases h2 : s3Bruhat z v <;> simp [h2] at hcond; rfl
      have hp : P z v 0 = 1 := hih z huz hne hzv
      have hpm : polyMul (klR u z) (P z v) 0 = polyMul (klR u z) (fun _ => 1) 0 := by
        unfold polyMul
        simp [hp]
      rw [hpm]
      exact ih _
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih acc

private lemma klDualityRHS_const_neg_one :
    ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v →
      klDualityRHS u v (fun _ _ _ => 1) 0 = -1 := by
  decide

private theorem part3b_universal_P0 :
    ∀ P : Fin 6 → Fin 6 → Nat → Int,
      (∀ u, P u u 0 = 1) →
      (∀ u v k, s3Bruhat u v = true → u ≠ v → s3Len v - s3Len u ≤ 2 * k → P u v k = 0) →
      (∀ u v k, s3Bruhat u v = true → u ≠ v →
        (if k ≤ s3Len v - s3Len u then P u v (s3Len v - s3Len u - k) else 0) - P u v k =
          klDualityRHS u v P k) →
      ∀ u v, s3Bruhat u v = true → P u v 0 = 1 := by
  intro P hdiag hdeg hdual
  have hstrong : ∀ d : Nat, ∀ u v : Fin 6,
      s3Len v - s3Len u ≤ d → s3Bruhat u v = true → P u v 0 = 1 := by
    intro d
    induction d with
    | zero =>
      intro u v hle huv
      by_cases h : u = v
      · subst h; exact hdiag u
      · have hlt := s3Bruhat_len_lt u v huv h
        omega
    | succ d ih =>
      intro u v hle huv
      by_cases h : u = v
      · subst h; exact hdiag u
      · have hlt := s3Bruhat_len_lt u v huv h
        have htop : P u v (s3Len v - s3Len u) = 0 :=
          hdeg u v (s3Len v - s3Len u) huv h (by omega)
        have hdu := hdual u v 0 huv h
        have hih : ∀ z : Fin 6, s3Bruhat u z = true → u ≠ z → s3Bruhat z v = true → P z v 0 = 1 := by
          intro z huz hnez hzv
          have hltz := s3Bruhat_len_lt u z huz hnez
          exact ih z v (by omega) hzv
        have hrhs : klDualityRHS u v P 0 = -1 := by
          unfold klDualityRHS
          rw [klDualityRHS_zero_foldl P u v hih]
          exact klDualityRHS_const_neg_one u v huv h
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, htop, hrhs] at hdu
        omega
  intro u v huv
  exact hstrong (s3Len v - s3Len u) u v (Nat.le_refl _) huv

private def klP (u v : Fin 6) (k : Nat) : Int :=
  if s3Bruhat u v && k == 0 then 1 else 0

private lemma polyMul_klR_klP_eq_zero_of_ge4 (u z v : Fin 6) (k : Nat) (hk : 4 ≤ k) :
    polyMul (klR u z) (klP z v) k = 0 := by
  unfold polyMul
  have hfold : ∀ (l : List Nat), (∀ i ∈ l, i ≤ k) →
      l.foldl (fun acc i => acc + klR u z i * klP z v (k - i)) 0 = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i is ih =>
      intro hmem
      simp only [List.foldl_cons]
      have hik : i ≤ k := hmem i (by simp)
      have hterm : klR u z i * klP z v (k - i) = 0 := by
        by_cases hi : i < k
        · have hne : (k - i == 0) = false := by
            cases hsub : k - i with
            | zero => omega
            | succ _ => rfl
          unfold klP
          simp [hne]
        · have heq : i = k := by omega
          subst heq
          rw [klR_eq_zero_of_ge4 u z i hk]
          simp
      rw [hterm]
      have hz : (0 : Int) + 0 = 0 := rfl
      rw [hz]
      exact ih (fun j hj => hmem j (by simp [hj]))
  exact hfold (List.range (k + 1)) (fun i hi => by
    rw [List.mem_range] at hi
    omega)

private lemma klDualityRHS_klP_eq_zero_of_ge4 (u v : Fin 6) (k : Nat) (hk : 4 ≤ k) :
    klDualityRHS u v klP k = 0 := by
  unfold klDualityRHS
  have hfold : ∀ (l : List (Fin 6)),
      l.foldl
        (fun acc z =>
          if s3Bruhat u z && u != z && s3Bruhat z v then
            acc + polyMul (klR u z) (klP z v) k
          else acc)
        0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.foldl_cons]
      by_cases hcond : (s3Bruhat u z && u != z && s3Bruhat z v) = true
      · simp only [hcond, ↓reduceIte, polyMul_klR_klP_eq_zero_of_ge4 u z v k hk]
        exact ih
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih
  exact hfold (List.finRange 6)

private lemma s3Len_le_three : ∀ v : Fin 6, s3Len v ≤ 3 := by decide

private theorem part3c_existential_refutation :
    ∃ P : Fin 6 → Fin 6 → Nat → Int,
      (∀ u k, P u u k = if k = 0 then 1 else 0) ∧
      (∀ u v k, s3Bruhat u v = false → P u v k = 0) ∧
      (∀ u v k, s3Bruhat u v = true → u ≠ v → s3Len v - s3Len u ≤ 2 * k → P u v k = 0) ∧
      (∀ u v k, s3Bruhat u v = true → u ≠ v →
        (if k ≤ s3Len v - s3Len u then P u v (s3Len v - s3Len u - k) else 0) - P u v k =
          klDualityRHS u v P k) ∧
      (∀ y w : Fin 6, ∀ j : Nat,
        parabolicExtDim P y w j ≠ 0 →
          s3Bruhat y w = true ∧ (j + s3Len y) % 2 = s3Len w % 2) ∧
      (∀ w : Fin 6, inWI w = true → s3Len 0 < s3Len w →
        P (s3Mul 1 0) (s3Mul 1 w) 0 = 1 ∧
        ∃ r : Nat, parabolicExtDim P 0 w r = 1) := by
  refine ⟨klP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u k
    have hrefl : ∀ x : Fin 6, s3Bruhat x x = true := by decide
    unfold klP
    cases k with
    | zero => simp [hrefl u]
    | succ _ => simp [hrefl u]
  · intro u v k hf
    unfold klP
    simp [hf]
  · intro u v k huv hne h2k
    have hlt := s3Bruhat_len_lt u v huv hne
    unfold klP
    cases k with
    | zero => omega
    | succ _ => simp
  · intro u v k
    match k with
    | 0 => revert u v; decide
    | 1 => revert u v; decide
    | 2 => revert u v; decide
    | 3 => revert u v; decide
    | k + 4 =>
      intro _ _
      have hv := s3Len_le_three v
      have hgt : ¬ (k + 4 ≤ s3Len v - s3Len u) := by omega
      have hkl : klP u v (k + 4) = 0 := by unfold klP; simp
      rw [if_neg hgt, hkl, klDualityRHS_klP_eq_zero_of_ge4 u v (k + 4) (by omega)]
      rfl
  · intro y w j hne
    unfold parabolicExtDim at hne
    by_cases hcond : (s3Bruhat y w && decide (j ≤ s3Len w - s3Len y) &&
        decide ((s3Len w - s3Len y - j) % 2 = 0)) = true
    · have hb : s3Bruhat y w = true := by
        cases h1 : s3Bruhat y w <;> simp [h1] at hcond; rfl
      have hle : j ≤ s3Len w - s3Len y := by
        have h2 : decide (j ≤ s3Len w - s3Len y) = true := by
          cases h1 : decide (j ≤ s3Len w - s3Len y) <;> simp [h1] at hcond; rfl
        exact of_decide_eq_true h2
      have hmod : (s3Len w - s3Len y - j) % 2 = 0 := by
        have h3 : decide ((s3Len w - s3Len y - j) % 2 = 0) = true := by
          cases h1 : decide ((s3Len w - s3Len y - j) % 2 = 0) <;> simp [h1] at hcond; rfl
        exact of_decide_eq_true h3
      have hlen : s3Len y ≤ s3Len w := part2_a2_coxeter.2.1 y w hb
      exact ⟨hb, by omega⟩
    · simp [hcond] at hne
  · intro w hwi hlt
    refine ⟨?_, s3Len w, ?_⟩
    · revert w hwi hlt; decide
    · revert w hwi hlt; decide

theorem OMA.solution : type_of% @OMA.S_mo_338858.main :=
  ⟨part1_bruhat_logic, part2_a2_coxeter,
    ⟨part3a_klR_recursion, part3b_universal_P0, part3c_existential_refutation⟩⟩
