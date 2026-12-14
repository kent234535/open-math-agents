import OMAStatements.S_mo_44627

namespace OMA.S_mo_44627

/-! ### Index manipulation lemmas for `skipIdx`, `swapFin`, and `consIdx` -/

private theorem consIdx_zero {n q : ℕ} (j : Fin n) (J : Fin q → Fin n) :
    consIdx j J 0 = j := rfl

private theorem consIdx_succ {n q : ℕ} (j : Fin n) (J : Fin q → Fin n) (i : Fin q) :
    consIdx j J i.succ = J i := rfl

private theorem skipIdx_val {q : ℕ} (r : Fin (q + 1)) (s : Fin q) :
    (skipIdx r s).1 = if s.1 < r.1 then s.1 else s.1 + 1 := by
  unfold skipIdx
  split_ifs <;> rfl

/-! ### Auxiliary lemmas for `finSum` -/

private theorem finSum_congr {m : ℕ} {f g : Fin m → ℂ} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change f 0 + finSum (fun i => f i.succ) = g 0 + finSum (fun i => g i.succ)
    rw [h 0, ih (fun i => h i.succ)]

private theorem finSum_zero {m : ℕ} :
    finSum (fun _ : Fin m => (0 : ℂ)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (0 : ℂ) + finSum (fun _ : Fin m => (0 : ℂ)) = 0
    rw [ih, add_zero]

private theorem finSum_add {m : ℕ} (f g : Fin m → ℂ) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    change (f 0 + g 0) + finSum (fun i => f i.succ + g i.succ) =
      (f 0 + finSum (fun i => f i.succ)) + (g 0 + finSum (fun i => g i.succ))
    rw [ih]
    ring

private theorem finSum_neg {m : ℕ} (f : Fin m → ℂ) :
    finSum (fun i => -f i) = -finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    change -f 0 + finSum (fun i => -f i.succ) = -(f 0 + finSum (fun i => f i.succ))
    rw [ih, neg_add]

private theorem finSum_mul_left {m : ℕ} (c : ℂ) (f : Fin m → ℂ) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    change c * f 0 + finSum (fun i => c * f i.succ) =
      c * (f 0 + finSum (fun i => f i.succ))
    rw [ih, mul_add]

private theorem finSum_mul_right {m : ℕ} (f : Fin m → ℂ) (c : ℂ) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    change f 0 * c + finSum (fun i => f i.succ * c) =
      (f 0 + finSum (fun i => f i.succ)) * c
    rw [ih, add_mul]

private theorem finSum_comm {m k : ℕ} (f : Fin m → Fin k → ℂ) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : ℂ) = finSum (fun _ : Fin k => (0 : ℂ))
    exact finSum_zero.symm
  | succ m ih =>
    change finSum (fun j => f 0 j) + finSum (fun i => finSum (fun j => f i.succ j)) =
      finSum (fun j => f 0 j + finSum (fun i => f i.succ j))
    rw [ih, finSum_add]

private theorem finSum_eq_single {m : ℕ} (a : Fin m) (f : Fin m → ℂ)
    (h : ∀ i, i ≠ a → f i = 0) : finSum f = f a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases a using Fin.cases with
    | zero =>
      change f 0 + finSum (fun i => f i.succ) = f 0
      have hz : finSum (fun i => f i.succ) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun i => h i.succ (Fin.succ_ne_zero i)), finSum_zero]
      rw [hz, add_zero]
    | succ a' =>
      change f 0 + finSum (fun i => f i.succ) = f a'.succ
      rw [h 0 (Fin.succ_ne_zero a').symm, zero_add]
      exact ih a' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

private theorem finSum_split_two {m : ℕ} (a b : Fin m) (hab : a ≠ b) (f : Fin m → ℂ) :
    finSum f = f a + f b + finSum (fun i => if i = a ∨ i = b then 0 else f i) := by
  have hdec : ∀ i : Fin m,
      f i = (if i = a then f a else 0) + (if i = b then f b else 0) +
        (if i = a ∨ i = b then 0 else f i) := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [hab]
    · by_cases hib : i = b
      · subst hib
        simp [hia]
      · simp [hia, hib]
  rw [finSum_congr hdec, finSum_add, finSum_add]
  have ha : finSum (fun i : Fin m => if i = a then f a else 0) = f a := by
    rw [finSum_eq_single a _ (fun i hi => if_neg hi)]
    simp
  have hb : finSum (fun i : Fin m => if i = b then f b else 0) = f b := by
    rw [finSum_eq_single b _ (fun i hi => if_neg hi)]
    simp
  rw [ha, hb]

private theorem finSum_skip {m : ℕ} (a : Fin (m + 1)) (F : Fin (m + 1) → ℂ)
    (ha : F a = 0) : finSum F = finSum (fun s : Fin m => F (skipIdx a s)) := by
  induction m with
  | zero =>
    have ha0 : a = 0 := Fin.ext (by omega)
    subst ha0
    change F 0 + 0 = 0
    rw [ha, add_zero]
  | succ m ih =>
    cases a using Fin.cases with
    | zero =>
      change F 0 + finSum (fun i => F i.succ) = finSum (fun s => F (skipIdx 0 s))
      rw [ha, zero_add]
      apply finSum_congr
      intro s
      congr 1
    | succ a' =>
      change F 0 + finSum (fun i => F i.succ) =
        F (skipIdx a'.succ 0) + finSum (fun s => F (skipIdx a'.succ s.succ))
      have h0 : skipIdx a'.succ 0 = 0 := by
        apply Fin.ext
        rw [skipIdx_val]
        simp
      rw [h0]
      congr 1
      rw [ih a' (fun i => F i.succ) ha]
      apply finSum_congr
      intro s
      congr 1
      apply Fin.ext
      simp only [skipIdx_val, Fin.val_succ]
      split_ifs <;> omega

private theorem finSum_swap_cancel {m : ℕ} (f : Fin m → Fin m → ℂ)
    (hskew : ∀ i j, f j i = -f i j) :
    finSum (fun i => finSum (fun j => f i j)) = 0 := by
  set S : ℂ := finSum (fun i => finSum (fun j => f i j))
  have hneg : S = -S := by
    calc
      S = finSum (fun j => finSum (fun i => f i j)) := finSum_comm f
      _ = finSum (fun j => finSum (fun i => -f j i)) := by
        apply finSum_congr; intro j; apply finSum_congr; intro i
        rw [hskew i j, neg_neg]
      _ = finSum (fun j => -finSum (fun i => f j i)) := by
        apply finSum_congr; intro j; exact finSum_neg _
      _ = -S := finSum_neg _
  have h2 : (2 : ℂ) * S = 0 := by
    calc
      (2 : ℂ) * S = S + S := two_mul S
      _ = S + (-S) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel S
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  exact (mul_eq_zero.mp h2).resolve_left h2ne

/-! ### More index manipulation lemmas -/

private theorem swapFin_symm {m : ℕ} (a b i : Fin m) :
    swapFin a b i = swapFin b a i := by
  simp only [swapFin]
  by_cases hia : i = a
  · subst hia; by_cases hab : i = b <;> simp [hab]
  · by_cases hib : i = b <;> simp [hia, hib]

private theorem skipIdx_ne {q : ℕ} (r : Fin (q + 1)) (s : Fin q) :
    skipIdx r s ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipIdx_val] at hv
  split_ifs at hv <;> omega

private theorem skipIdx_inj {q : ℕ} (r : Fin (q + 1)) {s₁ s₂ : Fin q}
    (h : skipIdx r s₁ = skipIdx r s₂) : s₁ = s₂ := by
  have hv := congrArg Fin.val h
  rw [skipIdx_val, skipIdx_val] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private theorem exists_skipIdx_eq {q : ℕ} (r a : Fin (q + 1)) (h : a ≠ r) :
    ∃ s : Fin q, skipIdx r s = a := by
  have hne : a.1 ≠ r.1 := fun heq => h (Fin.ext heq)
  by_cases hlt : a.1 < r.1
  · refine ⟨⟨a.1, by omega⟩, ?_⟩
    apply Fin.ext; rw [skipIdx_val]; simp [hlt]
  · refine ⟨⟨a.1 - 1, by omega⟩, ?_⟩
    apply Fin.ext; rw [skipIdx_val]
    have hge : ¬ (a.1 - 1 < r.1) := by omega
    simp only [hge, ↓reduceIte]
    omega

private theorem skipIdx_skipIdx_lt {q : ℕ} (a b : Fin (q + 2)) (hab : a.1 < b.1) (t : Fin q) :
    skipIdx a (skipIdx ⟨b.1 - 1, by omega⟩ t) = skipIdx b (skipIdx ⟨a.1, by omega⟩ t) := by
  apply Fin.ext
  simp only [skipIdx_val]
  split_ifs <;> omega

private def rotRight {q : ℕ} (i k : ℕ) (hik : i + k < q) (s : Fin q) : Fin q :=
  if s.1 < i then s
  else if h2 : s.1 < i + k then ⟨s.1 + 1, by omega⟩
  else if s.1 = i + k then ⟨i, by omega⟩
  else s

private theorem rotRight_val {q : ℕ} (i k : ℕ) (hik : i + k < q) (s : Fin q) :
    (rotRight i k hik s).1 =
      if s.1 < i then s.1
      else if s.1 < i + k then s.1 + 1
      else if s.1 = i + k then i
      else s.1 := by
  unfold rotRight
  split_ifs <;> rfl

private theorem alt_rotRight {n q : ℕ} {ω : (Fin q → Fin n) → ℂ} (hω : IsAlt n q ω)
    (K : Fin q → Fin n) (i k : ℕ) (hik : i + k < q) :
    ω (fun s => K (rotRight i k hik s)) = (-1 : ℂ) ^ k * ω K := by
  induction k with
  | zero =>
    have heq : (fun s => K (rotRight i 0 hik s)) = K := by
      funext s; congr 1; apply Fin.ext
      rw [rotRight_val]
      split_ifs <;> omega
    rw [heq, pow_zero, one_mul]
  | succ k ih =>
    have hik' : i + k < q := by omega
    let a : Fin q := ⟨i + k, hik'⟩
    let b : Fin q := ⟨i + k + 1, hik⟩
    have hab : a ≠ b := by
      intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
    have hcomp : (fun s => K (rotRight i (k + 1) hik s)) =
        fun s => K (rotRight i k hik' (swapFin a b s)) := by
      funext s; congr 1; apply Fin.ext
      rw [rotRight_val, rotRight_val]
      by_cases hsa : s = a
      · subst hsa
        have hsw : swapFin a b a = b := by simp [swapFin]
        rw [hsw]
        dsimp only [a, b]
        split_ifs <;> omega
      · by_cases hsb : s = b
        · subst hsb
          have hsw : swapFin a b b = a := by simp [swapFin, hab.symm]
          rw [hsw]
          dsimp only [a, b]
          split_ifs <;> omega
        · have hsw : swapFin a b s = s := by simp [swapFin, hsa, hsb]
          rw [hsw]
          have h1 : s.1 ≠ i + k := fun h => hsa (Fin.ext h)
          have h2 : s.1 ≠ i + k + 1 := fun h => hsb (Fin.ext h)
          split_ifs <;> omega
    rw [hcomp, hω.2 (fun s => K (rotRight i k hik' s)) a b hab, ih hik', pow_succ]
    ring

private theorem alt_skipIdx_shift {n q : ℕ} {ω : (Fin q → Fin n) → ℂ} (hω : IsAlt n q ω)
    (J J' : Fin (q + 1) → Fin n) (a b : Fin (q + 1)) (hab : a.1 < b.1)
    (hother : ∀ i, i ≠ a → i ≠ b → J' i = J i) (hswap : J' a = J b) :
    ω (fun s => J (skipIdx a s)) =
      (-1 : ℂ) ^ (b.1 - a.1 - 1) * ω (fun s => J' (skipIdx b s)) := by
  have hik : a.1 + (b.1 - a.1 - 1) < q := by omega
  have hrel : (fun s => J (skipIdx a s)) =
      fun s => J' (skipIdx b (rotRight a.1 (b.1 - a.1 - 1) hik s)) := by
    funext s
    by_cases h1 : s.1 < a.1
    · have hr : rotRight a.1 (b.1 - a.1 - 1) hik s = s := by
        apply Fin.ext; rw [rotRight_val]; simp [h1]
      rw [hr]
      have hne1 : skipIdx a s ≠ a := skipIdx_ne a s
      have hne2 : skipIdx a s ≠ b := by
        intro h; have hv := congrArg Fin.val h; rw [skipIdx_val] at hv; simp [h1] at hv; omega
      have hsk : skipIdx b s = skipIdx a s := by
        apply Fin.ext; rw [skipIdx_val, skipIdx_val]; split_ifs <;> omega
      rw [hsk, hother _ hne1 hne2]
    · by_cases h2 : s.1 < a.1 + (b.1 - a.1 - 1)
      · have hr : rotRight a.1 (b.1 - a.1 - 1) hik s = ⟨s.1 + 1, by omega⟩ := by
          apply Fin.ext; rw [rotRight_val]; dsimp only; split_ifs; omega
        rw [hr]
        have hsk : skipIdx b ⟨s.1 + 1, by omega⟩ = skipIdx a s := by
          apply Fin.ext; rw [skipIdx_val, skipIdx_val]; dsimp only; split_ifs <;> omega
        rw [hsk]
        have hne1 : skipIdx a s ≠ a := skipIdx_ne a s
        have hne2 : skipIdx a s ≠ b := by
          intro h; have hv := congrArg Fin.val h; rw [skipIdx_val] at hv; simp [h1] at hv; omega
        exact (hother _ hne1 hne2).symm
      · by_cases h3 : s.1 = a.1 + (b.1 - a.1 - 1)
        · have hr : rotRight a.1 (b.1 - a.1 - 1) hik s = ⟨a.1, by omega⟩ := by
            apply Fin.ext; rw [rotRight_val]; dsimp only; split_ifs; omega
          rw [hr]
          have hsk1 : skipIdx a s = b := by
            apply Fin.ext; rw [skipIdx_val]; split_ifs; omega
          have hsk2 : skipIdx b ⟨a.1, by omega⟩ = a := by
            apply Fin.ext; rw [skipIdx_val]; dsimp only; split_ifs; omega
          rw [hsk1, hsk2, hswap]
        · have hr : rotRight a.1 (b.1 - a.1 - 1) hik s = s := by
            apply Fin.ext; rw [rotRight_val]; split_ifs; omega
          rw [hr]
          have hsk : skipIdx b s = skipIdx a s := by
            apply Fin.ext; rw [skipIdx_val, skipIdx_val]; split_ifs <;> omega
          rw [hsk]
          have hne1 : skipIdx a s ≠ a := skipIdx_ne a s
          have hne2 : skipIdx a s ≠ b := by
            intro h; have hv := congrArg Fin.val h; rw [skipIdx_val] at hv; simp [h1] at hv; omega
          exact (hother _ hne1 hne2).symm
  rw [hrel]
  exact alt_rotRight hω (fun s => J' (skipIdx b s)) a.1 (b.1 - a.1 - 1) hik

/-! ### Part 1: Exterior multiplication, `∂̄² = 0`, and Koszul/Cartan homotopy -/

private theorem isAlt_wedge01 {n q : ℕ} (α : Fin n → ℂ)
    {ω : (Fin q → Fin n) → ℂ} (hω : IsAlt n q ω) :
    IsAlt n (q + 1) (wedge01 α ω) := by
  constructor
  · intro J a b hab hJab
    have hmain : ∀ (x y : Fin (q + 1)), x.1 < y.1 → J x = J y → wedge01 α ω J = 0 := by
      intro x y hxy hJxy
      have hne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ hxy
      unfold wedge01
      rw [finSum_split_two x y hne]
      have hrest : finSum (fun r : Fin (q + 1) =>
          if r = x ∨ r = y then 0
          else (-1 : ℂ) ^ (r : ℕ) * α (J r) * ω (fun s => J (skipIdx r s))) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun r => by
          by_cases hrx : r = x ∨ r = y
          · simp [hrx]
          · rcases not_or.mp hrx with ⟨hrx1, hrx2⟩
            simp only [hrx1, hrx2, or_self, ↓reduceIte]
            rcases exists_skipIdx_eq r x (Ne.symm hrx1) with ⟨sx, hsx⟩
            rcases exists_skipIdx_eq r y (Ne.symm hrx2) with ⟨sy, hsy⟩
            have hsne : sx ≠ sy := fun h => hne (by rw [← hsx, ← hsy, h])
            have hJeq : J (skipIdx r sx) = J (skipIdx r sy) := by rw [hsx, hsy, hJxy]
            rw [hω.1 _ sx sy hsne hJeq, mul_zero]), finSum_zero]
      rw [hrest, add_zero]
      have hsh := alt_skipIdx_shift hω J J x y hxy (fun _ _ _ => rfl) hJxy
      rw [hsh, hJxy]
      have hpow : (-1 : ℂ) ^ x.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1) + (-1 : ℂ) ^ y.1 = 0 := by
        rw [← pow_add]
        have hy : y.1 = (x.1 + (y.1 - x.1 - 1)) + 1 := by omega
        nth_rw 2 [hy]
        rw [pow_succ]
        ring
      calc
        (-1 : ℂ) ^ x.1 * α (J y) * ((-1 : ℂ) ^ (y.1 - x.1 - 1) * ω (fun s => J (skipIdx y s))) +
            (-1 : ℂ) ^ y.1 * α (J y) * ω (fun s => J (skipIdx y s))
          = ((-1 : ℂ) ^ x.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1) + (-1 : ℂ) ^ y.1) *
              (α (J y) * ω (fun s => J (skipIdx y s))) := by ring
        _ = 0 := by rw [hpow, zero_mul]
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact hmain a b hlt hJab
    · exact hmain b a hgt hJab.symm
  · intro J a b hab
    have hmain : ∀ (x y : Fin (q + 1)), x.1 < y.1 →
        wedge01 α ω (fun i => J (swapFin x y i)) = -wedge01 α ω J := by
      intro x y hxy
      have hne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ hxy
      let J' : Fin (q + 1) → Fin n := fun i => J (swapFin x y i)
      have hother : ∀ i, i ≠ x → i ≠ y → J' i = J i := by
        intro i hix hiy; simp [J', swapFin, hix, hiy]
      have hJ'x : J' x = J y := by simp [J', swapFin]
      have hJ'y : J' y = J x := by simp [J', swapFin, hne.symm]
      change wedge01 α ω J' = -wedge01 α ω J
      unfold wedge01
      have hsplitL := finSum_split_two x y hne (fun r : Fin (q + 1) =>
        (-1 : ℂ) ^ (r : ℕ) * α (J' r) * ω (fun s => J' (skipIdx r s)))
      have hsplitR := finSum_split_two x y hne (fun r : Fin (q + 1) =>
        (-1 : ℂ) ^ (r : ℕ) * α (J r) * ω (fun s => J (skipIdx r s)))
      rw [hsplitL, hsplitR]
      have hrest :
          finSum (fun r : Fin (q + 1) =>
            if r = x ∨ r = y then 0
            else (-1 : ℂ) ^ (r : ℕ) * α (J' r) * ω (fun s => J' (skipIdx r s))) =
          -finSum (fun r : Fin (q + 1) =>
            if r = x ∨ r = y then 0
            else (-1 : ℂ) ^ (r : ℕ) * α (J r) * ω (fun s => J (skipIdx r s))) := by
        rw [← finSum_neg]
        apply finSum_congr
        intro r
        by_cases hrx : r = x ∨ r = y
        · simp [hrx]
        · rcases not_or.mp hrx with ⟨hrx1, hrx2⟩
          simp only [hrx1, hrx2, or_self, ↓reduceIte]
          rw [hother r hrx1 hrx2]
          rcases exists_skipIdx_eq r x (Ne.symm hrx1) with ⟨sx, hsx⟩
          rcases exists_skipIdx_eq r y (Ne.symm hrx2) with ⟨sy, hsy⟩
          have hsne : sx ≠ sy := fun h => hne (by rw [← hsx, ← hsy, h])
          have hcomp : (fun s => J' (skipIdx r s)) =
              fun s => J (skipIdx r (swapFin sx sy s)) := by
            funext s
            by_cases h1 : s = sx
            · subst h1; simp [swapFin, hsx, hsy, hJ'x]
            · by_cases h2 : s = sy
              · subst h2; simp [swapFin, h1, hsx, hsy, hJ'y]
              · have hr1 : skipIdx r s ≠ x := fun h => h1 (skipIdx_inj r (h.trans hsx.symm))
                have hr2 : skipIdx r s ≠ y := fun h => h2 (skipIdx_inj r (h.trans hsy.symm))
                simp [swapFin, h1, h2, hother _ hr1 hr2]
          have hnegω := hω.2 (fun s => J (skipIdx r s)) sx sy hsne
          rw [hcomp, hnegω]
          ring
      have hsh1 : ω (fun s => J' (skipIdx x s)) =
          (-1 : ℂ) ^ (y.1 - x.1 - 1) * ω (fun s => J (skipIdx y s)) :=
        alt_skipIdx_shift hω J' J x y hxy (fun i h1 h2 => (hother i h1 h2).symm) hJ'y.symm
      have hsh2 : ω (fun s => J (skipIdx x s)) =
          (-1 : ℂ) ^ (y.1 - x.1 - 1) * ω (fun s => J' (skipIdx y s)) :=
        alt_skipIdx_shift hω J J' x y hxy hother hJ'x
      have hsign1 : (-1 : ℂ) ^ x.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1) = -((-1 : ℂ) ^ y.1) := by
        rw [← pow_add]
        have hy : y.1 = (x.1 + (y.1 - x.1 - 1)) + 1 := by omega
        nth_rw 2 [hy]; rw [pow_succ]; ring
      have hsign2 : (-1 : ℂ) ^ y.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1) = -((-1 : ℂ) ^ x.1) := by
        have hsq : ((-1 : ℂ) ^ (y.1 - x.1 - 1)) * ((-1 : ℂ) ^ (y.1 - x.1 - 1)) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℂ) ^ y.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1)
            = -((-1 : ℂ) ^ x.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1)) * (-1 : ℂ) ^ (y.1 - x.1 - 1) := by
              rw [hsign1, neg_neg]
          _ = -((-1 : ℂ) ^ x.1 * (((-1 : ℂ) ^ (y.1 - x.1 - 1)) * ((-1 : ℂ) ^ (y.1 - x.1 - 1)))) := by
              ring
          _ = -((-1 : ℂ) ^ x.1) := by rw [hsq, mul_one]
      have hterm1 : (-1 : ℂ) ^ x.1 * α (J' x) * ω (fun s => J' (skipIdx x s)) =
          -((-1 : ℂ) ^ y.1 * α (J y) * ω (fun s => J (skipIdx y s))) := by
        rw [hJ'x, hsh1]
        calc
          (-1 : ℂ) ^ x.1 * α (J y) * ((-1 : ℂ) ^ (y.1 - x.1 - 1) * ω (fun s => J (skipIdx y s)))
            = ((-1 : ℂ) ^ x.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1)) *
                (α (J y) * ω (fun s => J (skipIdx y s))) := by ring
          _ = -((-1 : ℂ) ^ y.1 * α (J y) * ω (fun s => J (skipIdx y s))) := by
              rw [hsign1]; ring
      have hterm2 : (-1 : ℂ) ^ y.1 * α (J' y) * ω (fun s => J' (skipIdx y s)) =
          -((-1 : ℂ) ^ x.1 * α (J x) * ω (fun s => J (skipIdx x s))) := by
        rw [hJ'y, hsh2]
        have hsq : ((-1 : ℂ) ^ (y.1 - x.1 - 1)) * ((-1 : ℂ) ^ (y.1 - x.1 - 1)) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℂ) ^ y.1 * α (J x) * ω (fun s => J' (skipIdx y s))
            = ((-1 : ℂ) ^ y.1 * (-1 : ℂ) ^ (y.1 - x.1 - 1)) *
                ((-1 : ℂ) ^ (y.1 - x.1 - 1) * α (J x) * ω (fun s => J' (skipIdx y s))) := by
              calc
                (-1 : ℂ) ^ y.1 * α (J x) * ω (fun s => J' (skipIdx y s))
                  = (-1 : ℂ) ^ y.1 * (((-1 : ℂ) ^ (y.1 - x.1 - 1)) * ((-1 : ℂ) ^ (y.1 - x.1 - 1))) *
                      α (J x) * ω (fun s => J' (skipIdx y s)) := by rw [hsq, mul_one]
                _ = _ := by ring
          _ = -((-1 : ℂ) ^ x.1 * α (J x) *
                ((-1 : ℂ) ^ (y.1 - x.1 - 1) * ω (fun s => J' (skipIdx y s)))) := by
              rw [hsign2]; ring
      rw [hrest, hterm1, hterm2]
      ring
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact hmain a b hlt
    · have hsw : (fun i => J (swapFin a b i)) = fun i => J (swapFin b a i) := by
        funext i; rw [swapFin_symm]
      rw [hsw]
      exact hmain b a hgt

private theorem wedge01_wedge01 {n q : ℕ} (α : Fin n → ℂ) (ω : (Fin q → Fin n) → ℂ) :
    wedge01 α (wedge01 α ω) = fun _ => 0 := by
  funext J
  let g : Fin (q + 2) → Fin (q + 2) → ℂ := fun a b =>
    if hlt : a.1 < b.1 then
      (-1 : ℂ) ^ (a.1 + b.1 - 1) * α (J a) * α (J b) *
        ω (fun t => J (skipIdx a (skipIdx ⟨b.1 - 1, by omega⟩ t)))
    else if hgt : b.1 < a.1 then
      (-1 : ℂ) ^ (a.1 + b.1) * α (J a) * α (J b) *
        ω (fun t => J (skipIdx a (skipIdx ⟨b.1, by omega⟩ t)))
    else 0
  have hskew : ∀ a b : Fin (q + 2), g b a = -g a b := by
    intro a b
    by_cases hlt : a.1 < b.1
    · have hgt : ¬ (b.1 < a.1) := by omega
      simp only [g, hlt, hgt, ↓reduceDIte]
      have hfn : (fun t => J (skipIdx a (skipIdx ⟨b.1 - 1, by omega⟩ t))) =
          (fun t => J (skipIdx b (skipIdx ⟨a.1, by omega⟩ t))) :=
        funext (fun t => congrArg J (skipIdx_skipIdx_lt a b hlt t))
      rw [hfn]
      have hexp : b.1 + a.1 = (a.1 + b.1 - 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · by_cases hgt : b.1 < a.1
      · simp only [g, hlt, hgt, ↓reduceDIte]
        have hfn : (fun t => J (skipIdx b (skipIdx ⟨a.1 - 1, by omega⟩ t))) =
            (fun t => J (skipIdx a (skipIdx ⟨b.1, by omega⟩ t))) :=
          funext (fun t => congrArg J (skipIdx_skipIdx_lt b a hgt t))
        rw [hfn]
        have hexp : a.1 + b.1 = (b.1 + a.1 - 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · simp only [g, hlt, hgt, ↓reduceDIte, neg_zero]
  have heq : wedge01 α (wedge01 α ω) J = finSum (fun a => finSum (fun b => g a b)) := by
    unfold wedge01
    apply finSum_congr
    intro a
    rw [← finSum_mul_left]
    have ha0 : g a a = 0 := by simp [g]
    rw [finSum_skip a (g a) ha0]
    apply finSum_congr
    intro s
    by_cases hlt : s.1 < a.1
    · have hsk : (skipIdx a s).1 = s.1 := by rw [skipIdx_val]; simp [hlt]
      have h1 : ¬ (a.1 < (skipIdx a s).1) := by omega
      have h2 : (skipIdx a s).1 < a.1 := by omega
      simp only [g, h1, h2, ↓reduceDIte]
      have hidx : (⟨(skipIdx a s).1, by omega⟩ : Fin (q + 1)) = s := Fin.ext hsk
      rw [hidx, hsk, pow_add]
      ring
    · have hsk : (skipIdx a s).1 = s.1 + 1 := by rw [skipIdx_val]; simp [hlt]
      have h1 : a.1 < (skipIdx a s).1 := by omega
      simp only [g, h1, ↓reduceDIte]
      have hidx : (⟨(skipIdx a s).1 - 1, by omega⟩ : Fin (q + 1)) = s :=
        Fin.ext (by dsimp only; omega)
      have hexp : a.1 + (skipIdx a s).1 - 1 = a.1 + s.1 := by omega
      rw [hidx, hexp, pow_add]
      ring
  rw [heq]
  exact finSum_swap_cancel g hskew

private theorem isAlt_contract01 {n q : ℕ} (v : Fin n → ℂ)
    {ω : (Fin (q + 1) → Fin n) → ℂ} (hω : IsAlt n (q + 1) ω) :
    IsAlt n q (contract01 v ω) := by
  constructor
  · intro J a b hab hJab
    unfold contract01
    rw [finSum_congr (g := fun _ => 0) (fun j => by
      have hne : a.succ ≠ b.succ := fun h => hab (Fin.succ_inj.mp h)
      have heq : consIdx j J a.succ = consIdx j J b.succ := hJab
      rw [hω.1 _ a.succ b.succ hne heq, mul_zero]), finSum_zero]
  · intro J a b hab
    unfold contract01
    rw [← finSum_neg]
    apply finSum_congr
    intro j
    have hne : a.succ ≠ b.succ := fun h => hab (Fin.succ_inj.mp h)
    have hcomp : consIdx j (fun i => J (swapFin a b i)) =
        fun i => consIdx j J (swapFin a.succ b.succ i) := by
      funext i
      cases i using Fin.cases with
      | zero =>
        have h1 : (0 : Fin (q + 1)) ≠ a.succ := (Fin.succ_ne_zero a).symm
        have h2 : (0 : Fin (q + 1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
        simp only [swapFin, h1, h2, ↓reduceIte, consIdx_zero]
      | succ i' =>
        rw [consIdx_succ]
        by_cases h1 : i' = a
        · subst h1
          simp only [swapFin, ↓reduceIte, consIdx_succ]
        · by_cases h2 : i' = b
          · subst h2
            have hs1 : i'.succ ≠ a.succ := fun h => h1 (Fin.succ_inj.mp h)
            simp only [swapFin, h1, hs1, ↓reduceIte, consIdx_succ]
          · have hs1 : i'.succ ≠ a.succ := fun h => h1 (Fin.succ_inj.mp h)
            have hs2 : i'.succ ≠ b.succ := fun h => h2 (Fin.succ_inj.mp h)
            simp only [swapFin, h1, h2, hs1, hs2, ↓reduceIte, consIdx_succ]
    rw [hcomp, hω.2 _ a.succ b.succ hne, mul_neg]

private theorem contract01_wedge01_zero {n : ℕ} (α v : Fin n → ℂ)
    (ω : (Fin 0 → Fin n) → ℂ) (J : Fin 0 → Fin n) :
    contract01 v (wedge01 α ω) J = finSum (fun j => α j * v j) * ω J := by
  unfold contract01 wedge01
  rw [← finSum_mul_right]
  apply finSum_congr
  intro j
  change v j * ((-1 : ℂ) ^ 0 * α j * ω (fun s => consIdx j J (skipIdx 0 s)) + 0) =
    α j * v j * ω J
  have hJ : (fun s : Fin 0 => consIdx j J (skipIdx 0 s)) = J := funext (fun s => Fin.elim0 s)
  rw [hJ, pow_zero, one_mul, add_zero]
  ring

private theorem cartan_homotopy01 {n q : ℕ} (α v : Fin n → ℂ)
    (ω : (Fin (q + 1) → Fin n) → ℂ) (J : Fin (q + 1) → Fin n) :
    wedge01 α (contract01 v ω) J + contract01 v (wedge01 α ω) J =
      finSum (fun j => α j * v j) * ω J := by
  have hcw : contract01 v (wedge01 α ω) J =
      finSum (fun j => α j * v j) * ω J - wedge01 α (contract01 v ω) J := by
    unfold contract01 wedge01
    have hsplit : ∀ j : Fin n,
        v j * finSum (fun r : Fin (q + 2) =>
          (-1 : ℂ) ^ (r : ℕ) * α (consIdx j J r) *
            ω (fun s => consIdx j J (skipIdx r s))) =
        (α j * v j * ω J) +
          finSum (fun r : Fin (q + 1) =>
            -((-1 : ℂ) ^ (r : ℕ) * α (J r) * (v j * ω (consIdx j (fun s => J (skipIdx r s)))))) := by
      intro j
      change v j * (((-1 : ℂ) ^ 0 * α j * ω (fun s => consIdx j J (skipIdx 0 s))) +
        finSum (fun r : Fin (q + 1) =>
          (-1 : ℂ) ^ (r.succ : ℕ) * α (consIdx j J r.succ) *
            ω (fun s => consIdx j J (skipIdx r.succ s)))) = _
      have h0 : (fun s : Fin (q + 1) => consIdx j J (skipIdx 0 s)) = J := by
        funext s
        have hsk : skipIdx (0 : Fin (q + 2)) s = s.succ := by
          apply Fin.ext; rw [skipIdx_val]; simp
        rw [hsk, consIdx_succ]
      rw [h0, pow_zero, one_mul, mul_add, ← finSum_mul_left]
      congr 1
      · ring
      · apply finSum_congr
        intro r
        have hskip : (fun s : Fin (q + 1) => consIdx j J (skipIdx r.succ s)) =
            consIdx j (fun t => J (skipIdx r t)) := by
          funext s
          cases s using Fin.cases with
          | zero =>
            have hsk : skipIdx r.succ (0 : Fin (q + 1)) = 0 := by
              apply Fin.ext; rw [skipIdx_val]; simp
            rw [hsk, consIdx_zero, consIdx_zero]
          | succ s' =>
            have hsk : skipIdx r.succ s'.succ = (skipIdx r s').succ := by
              apply Fin.ext
              simp only [skipIdx_val, Fin.val_succ]
              split_ifs <;> omega
            rw [hsk, consIdx_succ, consIdx_succ]
        rw [hskip, consIdx_succ, Fin.val_succ, pow_succ]
        ring
    rw [finSum_congr hsplit, finSum_add, finSum_mul_right, finSum_comm]
    have hneg : finSum (fun r : Fin (q + 1) => finSum (fun j : Fin n =>
        -((-1 : ℂ) ^ (r : ℕ) * α (J r) * (v j * ω (consIdx j (fun s => J (skipIdx r s))))))) =
        -finSum (fun r : Fin (q + 1) =>
          (-1 : ℂ) ^ (r : ℕ) * α (J r) *
            finSum (fun j : Fin n => v j * ω (consIdx j (fun s => J (skipIdx r s))))) := by
      rw [← finSum_neg]
      apply finSum_congr
      intro r
      rw [finSum_neg, finSum_mul_left]
    rw [hneg, sub_eq_add_neg]
  rw [hcw]
  ring

private theorem isBidegreeAlt_wedgeForm {n p q : ℕ} (α : Fin n → ℂ)
    {ω : (Fin p → Fin n) → (Fin q → Fin n) → ℂ} (hω : IsBidegreeAlt n p q ω) :
    IsBidegreeAlt n p (q + 1) (wedgeForm α ω) := by
  constructor
  · intro J
    constructor
    · intro I a b hab hIab
      dsimp only [wedgeForm, wedge01]
      rw [finSum_congr (g := fun _ => 0) (fun r => by
        have h0 := (hω.1 (fun s => J (skipIdx r s))).1 I a b hab hIab
        dsimp only at h0
        rw [h0, mul_zero]), finSum_zero]
    · intro I a b hab
      dsimp only [wedgeForm, wedge01]
      rw [← finSum_neg]
      apply finSum_congr
      intro r
      have h2 := (hω.1 (fun s => J (skipIdx r s))).2 I a b hab
      dsimp only at h2
      rw [h2, mul_neg]
  · intro I
    exact isAlt_wedge01 α (hω.2 I)

private theorem isBidegreeAlt_contractForm {n p q : ℕ} (v : Fin n → ℂ)
    {ω : (Fin p → Fin n) → (Fin (q + 1) → Fin n) → ℂ} (hω : IsBidegreeAlt n p (q + 1) ω) :
    IsBidegreeAlt n p q (contractForm v ω) := by
  constructor
  · intro J
    constructor
    · intro I a b hab hIab
      dsimp only [contractForm, contract01]
      rw [finSum_congr (g := fun _ => 0) (fun j => by
        have h0 := (hω.1 (consIdx j J)).1 I a b hab hIab
        dsimp only at h0
        rw [h0, mul_zero]), finSum_zero]
    · intro I a b hab
      dsimp only [contractForm, contract01]
      rw [← finSum_neg]
      apply finSum_congr
      intro j
      have h2 := (hω.1 (consIdx j J)).2 I a b hab
      dsimp only at h2
      rw [h2, mul_neg]
  · intro I
    exact isAlt_contract01 v (hω.2 I)

private theorem isBidegreeAlt_zero {n p q : ℕ} :
    IsBidegreeAlt n p q (fun _ _ => 0) := by
  constructor
  · intro _; exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simp⟩
  · intro _; exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simp⟩

private theorem isBidegreeAlt_smul {n p q : ℕ} (c : ℂ)
    {ω : (Fin p → Fin n) → (Fin q → Fin n) → ℂ} (hω : IsBidegreeAlt n p q ω) :
    IsBidegreeAlt n p q (fun I J => c * ω I J) := by
  constructor
  · intro J
    constructor
    · intro I a b hab h
      have h0 := (hω.1 J).1 I a b hab h
      dsimp only at h0 ⊢
      rw [h0, mul_zero]
    · intro I a b hab
      have h2 := (hω.1 J).2 I a b hab
      dsimp only at h2 ⊢
      rw [h2, mul_neg]
  · intro I
    constructor
    · intro J a b hab h
      have h0 := (hω.2 I).1 J a b hab h
      dsimp only at h0 ⊢
      rw [h0, mul_zero]
    · intro J a b hab
      have h2 := (hω.2 I).2 J a b hab
      dsimp only at h2 ⊢
      rw [h2, mul_neg]

private theorem isBidegreeAlt_sub {n p q : ℕ}
    {ω₁ ω₂ : (Fin p → Fin n) → (Fin q → Fin n) → ℂ}
    (h₁ : IsBidegreeAlt n p q ω₁) (h₂ : IsBidegreeAlt n p q ω₂) :
    IsBidegreeAlt n p q (fun I J => ω₁ I J - ω₂ I J) := by
  constructor
  · intro J
    constructor
    · intro I a b hab h
      have ha := (h₁.1 J).1 I a b hab h
      have hb := (h₂.1 J).1 I a b hab h
      dsimp only at ha hb ⊢
      rw [ha, hb, sub_self]
    · intro I a b hab
      have ha := (h₁.1 J).2 I a b hab
      have hb := (h₂.1 J).2 I a b hab
      dsimp only at ha hb ⊢
      rw [ha, hb]
      ring
  · intro I
    constructor
    · intro J a b hab h
      have ha := (h₁.2 I).1 J a b hab h
      have hb := (h₂.2 I).1 J a b hab h
      dsimp only at ha hb ⊢
      rw [ha, hb, sub_self]
    · intro J a b hab
      have ha := (h₁.2 I).2 J a b hab
      have hb := (h₂.2 I).2 J a b hab
      dsimp only at ha hb ⊢
      rw [ha, hb]
      ring

private theorem wedge01_zero_covector {n q : ℕ} (ω : (Fin q → Fin n) → ℂ) :
    wedge01 (fun _ => 0) ω = fun _ => 0 := by
  funext J
  unfold wedge01
  rw [finSum_congr (g := fun _ => 0) (fun _ => by simp), finSum_zero]

private theorem wedge01_smul {n q : ℕ} (α : Fin n → ℂ) (c : ℂ) (ω : (Fin q → Fin n) → ℂ)
    (J : Fin (q + 1) → Fin n) :
    wedge01 α (fun K => c * ω K) J = c * wedge01 α ω J := by
  unfold wedge01
  rw [← finSum_mul_left]
  apply finSum_congr
  intro r
  ring

private theorem wedge01_sub {n q : ℕ} (α : Fin n → ℂ) (ω₁ ω₂ : (Fin q → Fin n) → ℂ)
    (J : Fin (q + 1) → Fin n) :
    wedge01 α (fun K => ω₁ K - ω₂ K) J = wedge01 α ω₁ J - wedge01 α ω₂ J := by
  unfold wedge01
  rw [sub_eq_add_neg, ← finSum_neg, ← finSum_add]
  apply finSum_congr
  intro r
  ring

/-! ### Part 2 & 3: Nonzero-mode contraction, average cohomology, and translation exactness -/

private theorem part_avg_cohomology
    (Γ : Type) [DecidableEq Γ] (z₀ : Γ) (n p : ℕ) (lam : Γ → Fin n → ℂ)
    (hSpec : IsNondegSpectrum Γ z₀ n lam) :
    (∀ (ω : Γ → (Fin p → Fin n) → (Fin 0 → Fin n) → ℂ),
      IsPeriodicForm Γ n p 0 ω →
      dbar lam ω = (fun _ _ _ => 0) →
      ω = avgForm z₀ ω) ∧
    (∀ (q : ℕ) (ω : Γ → (Fin p → Fin n) → (Fin (q + 1) → Fin n) → ℂ),
      IsPeriodicForm Γ n p (q + 1) ω →
      dbar lam ω = (fun _ _ _ => 0) →
      ∃ η : Γ → (Fin p → Fin n) → (Fin q → Fin n) → ℂ,
        IsPeriodicForm Γ n p q η ∧ dbar lam η = subForm ω (avgForm z₀ ω)) := by
  constructor
  · intro ω _ hclosed
    funext k I J
    by_cases hk : k = z₀
    · simp [avgForm, constForm, hk]
    · simp only [avgForm, constForm, hk, ↓reduceIte]
      rcases hSpec.2 k hk with ⟨j₀, hj₀⟩
      let v : Fin n → ℂ := fun j => if j = j₀ then (lam k j₀)⁻¹ else 0
      have hv_dot : finSum (fun j => lam k j * v j) = 1 := by
        rw [finSum_eq_single j₀ _ (fun j hj => by simp [v, hj])]
        simp [v, mul_inv_cancel₀ hj₀]
      have hcw := contract01_wedge01_zero (lam k) v (ω k I) J
      have hzk : wedge01 (lam k) (ω k I) = fun _ => 0 := by
        funext K
        exact congrFun (congrFun (congrFun hclosed k) I) K
      rw [hzk, hv_dot, one_mul] at hcw
      have hc0 : contract01 v (fun _ => 0) J = 0 := by
        unfold contract01
        rw [finSum_congr (g := fun _ => 0) (fun _ => mul_zero _), finSum_zero]
      rw [hc0] at hcw
      exact hcw.symm
  · intro q ω hper hclosed
    let η : Γ → (Fin p → Fin n) → (Fin q → Fin n) → ℂ := fun k =>
      if hk : k = z₀ then (fun _ _ => 0)
      else
        let j₀ : Fin n := Classical.choose (hSpec.2 k hk)
        let v : Fin n → ℂ := fun j => if j = j₀ then (lam k j₀)⁻¹ else 0
        contractForm v (ω k)
    refine ⟨η, ?_, ?_⟩
    · intro k
      by_cases hk : k = z₀
      · simp only [η, hk, ↓reduceDIte]
        exact isBidegreeAlt_zero
      · simp only [η, hk, ↓reduceDIte]
        exact isBidegreeAlt_contractForm _ (hper k)
    · funext k I J
      by_cases hk : k = z₀
      · subst hk
        simp only [dbar, wedgeForm, η, ↓reduceDIte, subForm, avgForm, constForm, ↓reduceIte,
          sub_self]
        rw [hSpec.1, wedge01_zero_covector]
      · simp only [dbar, wedgeForm, η, hk, ↓reduceDIte, subForm, avgForm, constForm, ↓reduceIte,
          sub_zero]
        set j₀ : Fin n := Classical.choose (hSpec.2 k hk)
        have hj₀ : lam k j₀ ≠ 0 := Classical.choose_spec (hSpec.2 k hk)
        let v : Fin n → ℂ := fun j => if j = j₀ then (lam k j₀)⁻¹ else 0
        have hv_dot : finSum (fun j => lam k j * v j) = 1 := by
          rw [finSum_eq_single j₀ _ (fun j hj => by simp [v, hj])]
          simp [v, mul_inv_cancel₀ hj₀]
        have hhom := cartan_homotopy01 (lam k) v (ω k I) J
        have hzk : wedge01 (lam k) (ω k I) = fun _ => 0 := by
          funext K
          exact congrFun (congrFun (congrFun hclosed k) I) K
        have hc0 : contract01 v (wedge01 (lam k) (ω k I)) J = 0 := by
          rw [hzk]
          unfold contract01
          rw [finSum_congr (g := fun _ => 0) (fun _ => mul_zero _), finSum_zero]
        rw [hc0, add_zero, hv_dot, one_mul] at hhom
        exact hhom

private theorem part_translation_exact
    (Γ : Type) [DecidableEq Γ] (z₀ : Γ) (n p : ℕ) (lam : Γ → Fin n → ℂ)
    (phase : Γ → ℂ) (hSpec : IsNondegSpectrum Γ z₀ n lam) (hph : phase z₀ = 1) :
    (∀ (ω : Γ → (Fin p → Fin n) → (Fin 0 → Fin n) → ℂ),
      IsPeriodicForm Γ n p 0 ω →
      dbar lam ω = (fun _ _ _ => 0) →
      subForm (translateForm phase ω) ω = (fun _ _ _ => 0)) ∧
    (∀ (q : ℕ) (ω : Γ → (Fin p → Fin n) → (Fin (q + 1) → Fin n) → ℂ),
      IsPeriodicForm Γ n p (q + 1) ω →
      dbar lam ω = (fun _ _ _ => 0) →
      ∃ η : Γ → (Fin p → Fin n) → (Fin q → Fin n) → ℂ,
        IsPeriodicForm Γ n p q η ∧ dbar lam η = subForm (translateForm phase ω) ω) := by
  have hAvg := part_avg_cohomology Γ z₀ n p lam hSpec
  constructor
  · intro ω hper hclosed
    have hconst := hAvg.1 ω hper hclosed
    funext k I J
    have hk_eq := congrFun (congrFun (congrFun hconst k) I) J
    simp only [subForm, translateForm]
    rw [hk_eq]
    by_cases hk : k = z₀
    · subst hk; simp [avgForm, constForm, hph]
    · simp [avgForm, constForm, hk]
  · intro q ω hper hclosed
    rcases hAvg.2 q ω hper hclosed with ⟨η, hηper, hηeq⟩
    refine ⟨subForm (translateForm phase η) η, ?_, ?_⟩
    · intro k
      exact isBidegreeAlt_sub (isBidegreeAlt_smul (phase k) (hηper k)) (hηper k)
    · funext k I J
      have hstep : dbar lam η k I J = subForm ω (avgForm z₀ ω) k I J :=
        congrFun (congrFun (congrFun hηeq k) I) J
      change wedge01 (lam k) (fun K => phase k * η k I K - η k I K) J =
        phase k * ω k I J - ω k I J
      rw [wedge01_sub, wedge01_smul]
      change phase k * dbar lam η k I J - dbar lam η k I J = phase k * ω k I J - ω k I J
      rw [hstep]
      by_cases hk : k = z₀
      · subst hk; simp [subForm, avgForm, constForm, hph]
      · simp [subForm, avgForm, constForm, hk]

private theorem part_injectivity_and_std
    (Γ : Type) [DecidableEq Γ] (z₀ : Γ) (n p q : ℕ) (lam : Γ → Fin n → ℂ)
    (hSpec : IsNondegSpectrum Γ z₀ n lam) :
    (∀ (c₁ c₂ : (Fin p → Fin n) → (Fin (q + 1) → Fin n) → ℂ)
      (η : Γ → (Fin p → Fin n) → (Fin q → Fin n) → ℂ),
      dbar lam η = subForm (constForm z₀ c₁) (constForm z₀ c₂) → c₁ = c₂) ∧
    IsNondegSpectrum ((Fin n → ℤ) × (Fin n → ℤ)) (fun _ => 0, fun _ => 0) n (stdSpectrum n) := by
  constructor
  · intro c₁ c₂ η h
    funext I J
    have hz := congrFun (congrFun (congrFun h z₀) I) J
    simp only [dbar, wedgeForm, hSpec.1, wedge01_zero_covector, subForm, constForm, ↓reduceIte] at hz
    exact (sub_eq_zero.mp hz.symm)
  · constructor
    · funext j
      simp [stdSpectrum]
    · intro k hk
      by_contra hall
      apply hk
      apply Prod.ext
      · funext j
        have hzero : stdSpectrum n k j = 0 := by
          by_contra hne
          exact hall ⟨j, hne⟩
        have him := congrArg Complex.im hzero
        simp [stdSpectrum] at him
        exact Int.cast_eq_zero.mp him
      · funext j
        have hzero : stdSpectrum n k j = 0 := by
          by_contra hne
          exact hall ⟨j, hne⟩
        have hre := congrArg Complex.re hzero
        simp [stdSpectrum] at hre
        exact Int.cast_eq_zero.mp hre

end OMA.S_mo_44627

theorem OMA.solution : type_of% @OMA.S_mo_44627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p q α ω hω
    refine ⟨OMA.S_mo_44627.isBidegreeAlt_wedgeForm α hω, ?_⟩
    funext I J
    exact congrFun (OMA.S_mo_44627.wedge01_wedge01 α (ω I)) J
  · intro n p α v ω I J
    exact OMA.S_mo_44627.contract01_wedge01_zero α v (ω I) J
  · intro n p q α v ω hω
    exact ⟨OMA.S_mo_44627.isBidegreeAlt_contractForm v hω,
      fun I J => OMA.S_mo_44627.cartan_homotopy01 α v (ω I) J⟩
  · exact OMA.S_mo_44627.part_avg_cohomology
  · exact OMA.S_mo_44627.part_translation_exact
  · exact OMA.S_mo_44627.part_injectivity_and_std
