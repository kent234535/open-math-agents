import OMAStatements.S_mo_88569

/-!
# Proof for MathOverflow 88569: Deformation of the product of symmetric functions

Proof of all four parts of `OMA.S_mo_88569.main` with zero extra imports.
-/

open OMA.S_mo_88569

/-! ### 1. Antitonicity, Durfee square, and sum helpers -/

private theorem antitone_le {f : Nat → Nat} (hanti : ∀ i, f (i + 1) ≤ f i) :
    ∀ {a b : Nat}, a ≤ b → f b ≤ f a := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    rw [ha]
  | succ b ih =>
    rcases Decidable.em (a ≤ b) with h | h
    · exact Nat.le_trans (hanti b) (ih h)
    · have ha : a = b + 1 := by omega
      rw [ha]

private theorem durfeeUpTo_le (f : Nat → Nat) : ∀ n : Nat, durfeeUpTo f n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    dsimp [durfeeUpTo]
    split
    · exact Nat.le_refl (k + 1)
    · exact Nat.le_trans (durfeeUpTo_le f k) (Nat.le_succ k)

private theorem durfeeUpTo_aux {f : Nat → Nat} (hanti : ∀ i, f (i + 1) ≤ f i) :
    ∀ n : Nat,
      (∀ i : Nat, i < durfeeUpTo f n → durfeeUpTo f n ≤ f i) ∧
      (∀ k : Nat, durfeeUpTo f n ≤ k → k < n → f k ≤ k)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    have ⟨ih1, ih2⟩ := durfeeUpTo_aux hanti n
    dsimp [durfeeUpTo]
    rcases Decidable.em (n + 1 ≤ f n) with h | h
    · rw [if_pos h]
      refine ⟨?_, fun k hk1 hk2 => by omega⟩
      intro i hi
      exact Nat.le_trans h (antitone_le hanti (by omega))
    · rw [if_neg h]
      refine ⟨ih1, ?_⟩
      intro k hk1 hk2
      rcases Decidable.em (k < n) with hkn | hkn
      · exact ih2 k hk1 hkn
      · have hkeq : k = n := by omega
        rw [hkeq]
        omega

private theorem durfee_spec {f : Nat → Nat} {N : Nat} (hf : IsPartition f N) :
    (∀ i : Nat, i < durfeeUpTo f N → durfeeUpTo f N ≤ f i) ∧ f (durfeeUpTo f N) ≤ durfeeUpTo f N := by
  let p := durfeeUpTo f N
  have ⟨h1, h2⟩ := durfeeUpTo_aux hf.1 N
  refine ⟨h1, ?_⟩
  rcases Decidable.em (p < N) with hp | hp
  · exact h2 p (Nat.le_refl p) hp
  · have hge : N ≤ p := by omega
    rw [hf.2 p hge]
    exact Nat.zero_le p

private theorem durfee_unique {f : Nat → Nat} {p q : Nat}
    (hp : (∀ i : Nat, i < p → p ≤ f i) ∧ f p ≤ p)
    (hq : (∀ i : Nat, i < q → q ≤ f i) ∧ f q ≤ q) : q = p := by
  rcases Decidable.em (q < p) with hlt | hlt
  · have h1 := hp.1 q hlt
    have h2 := hq.2
    omega
  · rcases Decidable.em (p < q) with hgt | hgt
    · have h1 := hq.1 p hgt
      have h2 := hp.2
      omega
    · omega

private theorem sumUpTo_lamPlus_lt (f : Nat → Nat) (p : Nat) :
    ∀ m : Nat, m ≤ p → sumUpTo (lamPlusParts f p) m = sumUpTo f m + m
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := sumUpTo_lamPlus_lt f p m (by omega)
    dsimp [sumUpTo, lamPlusParts]
    rw [if_pos (by omega), ih]
    omega

private theorem sumUpTo_lamPlus (f : Nat → Nat) (p : Nat) :
    ∀ N : Nat, p ≤ N → sumUpTo (lamPlusParts f p) (N + 1) = sumUpTo f N + 2 * p + 1 := by
  intro N hN
  induction N with
  | zero =>
    have hp : p = 0 := Nat.eq_zero_of_le_zero hN
    rw [hp]
    dsimp [sumUpTo, lamPlusParts]
  | succ N ih =>
    rcases Decidable.em (p ≤ N) with h | h
    · have hih := ih h
      change sumUpTo (lamPlusParts f p) (N + 1) + lamPlusParts f p (N + 1) =
          sumUpTo f N + f N + 2 * p + 1
      have hlp : lamPlusParts f p (N + 1) = f N := by
        dsimp [lamPlusParts]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hlp, hih]
      omega
    · have hp : p = N + 1 := by omega
      rw [hp]
      change sumUpTo (lamPlusParts f (N + 1)) (N + 1) + lamPlusParts f (N + 1) (N + 1) =
          sumUpTo f (N + 1) + 2 * (N + 1) + 1
      have hlp : lamPlusParts f (N + 1) (N + 1) = N + 1 + 1 := by
        dsimp [lamPlusParts]
        rw [if_neg (by omega), if_pos rfl]
      rw [hlp, sumUpTo_lamPlus_lt f (N + 1) (N + 1) (Nat.le_refl _)]
      omega

/-! ### 2. Part 1: Durfee characterization, validity, cell-pushing law & box count -/

private theorem part1_lamPlus (f : Nat → Nat) (N : Nat) (hf : IsPartition f N) :
    let p := durfeeUpTo f N
    ((∀ i : Nat, i < p → p ≤ f i) ∧ f p ≤ p) ∧
    (∀ q : Nat, (∀ i : Nat, i < q → q ≤ f i) ∧ f q ≤ q → q = p) ∧
    IsPartition (lamPlusParts f p) (N + 1) ∧
    (∀ i j : Nat, InDiag (lamPlusParts f p) i j ↔
      (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨
      (i = p ∧ j ≤ p) ∨
      (p < i ∧ InDiag f (i - 1) j)) ∧
    durfeeUpTo (lamPlusParts f p) (N + 1) = p + 1 ∧
    sumUpTo (lamPlusParts f p) (N + 1) = sumUpTo f N + 2 * p + 1 := by
  intro p
  have hp : (∀ i : Nat, i < p → p ≤ f i) ∧ f p ≤ p := durfee_spec hf
  have hpN : p ≤ N := durfeeUpTo_le f N
  have hpart : IsPartition (lamPlusParts f p) (N + 1) := by
    refine ⟨?_, ?_⟩
    · intro i
      dsimp [lamPlusParts]
      rcases Decidable.em (i + 1 < p) with hi1 | hi1
      · rw [if_pos hi1, if_pos (by omega)]
        exact Nat.succ_le_succ (hf.1 i)
      · rcases Decidable.em (i + 1 = p) with hi2 | hi2
        · rw [if_neg hi1, if_pos hi2, if_pos (by omega)]
          have := hp.1 i (by omega)
          omega
        · rcases Decidable.em (i = p) with hi3 | hi3
          · rw [if_neg hi1, if_neg hi2, if_neg (by omega), if_pos hi3, hi3]
            exact Nat.le_trans hp.2 (Nat.le_succ p)
          · rw [if_neg hi1, if_neg hi2, if_neg (by omega), if_neg hi3]
            have h1 : i = (i - 1) + 1 := by omega
            rw [h1]
            exact hf.1 (i - 1)
    · intro i hi
      dsimp [lamPlusParts]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hf.2 (i - 1) (by omega)
  have hcell : ∀ i j : Nat, InDiag (lamPlusParts f p) i j ↔
      (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨
      (i = p ∧ j ≤ p) ∨
      (p < i ∧ InDiag f (i - 1) j) := by
    intro i j
    dsimp [InDiag, lamPlusParts]
    rcases Decidable.em (i < p) with h1 | h1
    · rw [if_pos h1]
      constructor
      · intro hj
        left
        refine ⟨h1, ?_⟩
        rcases Decidable.em (j = 0) with hj0 | hj0
        · left; exact hj0
        · right; omega
      · rintro (⟨_, hj0 | hj⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩)
        · omega
        · omega
        · omega
        · omega
    · rcases Decidable.em (i = p) with h2 | h2
      · rw [if_neg h1, if_pos h2]
        constructor
        · intro hj; right; left; exact ⟨h2, by omega⟩
        · rintro (⟨hlt, _⟩ | ⟨_, hle⟩ | ⟨hgt, _⟩) <;> omega
      · rw [if_neg h1, if_neg h2]
        constructor
        · intro hj; right; right; exact ⟨by omega, hj⟩
        · rintro (⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, hj⟩)
          · omega
          · omega
          · exact hj
  have hdurf : durfeeUpTo (lamPlusParts f p) (N + 1) = p + 1 := by
    apply durfee_unique (f := lamPlusParts f p)
    · refine ⟨?_, ?_⟩
      · intro i hi
        dsimp [lamPlusParts]
        rcases Decidable.em (i < p) with h1 | h1
        · rw [if_pos h1]
          have := hp.1 i h1
          omega
        · have h2 : i = p := by omega
          rw [if_neg h1, if_pos h2]
      · dsimp [lamPlusParts]
        rw [if_neg (by omega), if_neg (by omega)]
        exact Nat.le_trans hp.2 (Nat.le_succ p)
    · exact durfee_spec hpart
  exact ⟨hp, fun q hq => durfee_unique hp hq, hpart, hcell, hdurf, sumUpTo_lamPlus f p N hpN⟩

/-! ### 3. Part 2: Diagonal (conjugation) symmetry `(lam')_+ = (lam_+)'` -/

private theorem conjParts_le (f : Nat → Nat) (j : Nat) : ∀ n : Nat, conjParts f n j ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    dsimp [conjParts]
    have ih := conjParts_le f j n
    split <;> omega

private theorem conjParts_eq_full {f : Nat → Nat} (hanti : ∀ i, f (i + 1) ≤ f i) (j : Nat) :
    ∀ n : Nat, (∀ k : Nat, k < n → j < f k) → conjParts f n j = n
  | 0, _ => rfl
  | n + 1, h => by
    dsimp [conjParts]
    rw [if_pos (h n (Nat.lt_succ_self n)),
        conjParts_eq_full hanti j n (fun k hk => h k (Nat.lt_succ_of_lt hk))]

private theorem conjParts_lt_iff {f : Nat → Nat} (hanti : ∀ i, f (i + 1) ≤ f i) (j : Nat) :
    ∀ (n i : Nat), i < conjParts f n j ↔ i < n ∧ j < f i
  | 0, i => by
    dsimp [conjParts]
    omega
  | n + 1, i => by
    dsimp [conjParts]
    rcases Decidable.em (j < f n) with h | h
    · rw [if_pos h]
      have hfull : conjParts f n j = n :=
        conjParts_eq_full hanti j n (fun k hk => Nat.lt_of_lt_of_le h (antitone_le hanti (by omega)))
      rw [hfull]
      constructor
      · intro hi
        exact ⟨hi, Nat.lt_of_lt_of_le h (antitone_le hanti (by omega))⟩
      · intro ⟨hi, _⟩
        exact hi
    · rw [if_neg h, Nat.add_zero, conjParts_lt_iff hanti j n i]
      constructor
      · intro ⟨hin, hji⟩
        exact ⟨Nat.lt_succ_of_lt hin, hji⟩
      · intro ⟨hin, hji⟩
        refine ⟨?_, hji⟩
        rcases Decidable.em (i = n) with heq | heq
        · rw [heq] at hji
          exact absurd hji h
        · omega

private theorem conjParts_antitone (f : Nat → Nat) :
    ∀ (n j : Nat), conjParts f n (j + 1) ≤ conjParts f n j
  | 0, _ => Nat.le_refl 0
  | n + 1, j => by
    dsimp [conjParts]
    have ih := conjParts_antitone f n j
    rcases Decidable.em (j + 1 < f n) with h1 | h1
    · rw [if_pos h1, if_pos (by omega)]
      exact Nat.succ_le_succ ih
    · rw [if_neg h1]
      split <;> omega

private theorem conjParts_vanish {f : Nat → Nat} (hanti : ∀ i, f (i + 1) ≤ f i) :
    ∀ (n j : Nat), f 0 ≤ j → conjParts f n j = 0
  | 0, _, _ => rfl
  | n + 1, j, hj => by
    dsimp [conjParts]
    have hfn : f n ≤ f 0 := antitone_le hanti (Nat.zero_le n)
    rw [if_neg (by omega), conjParts_vanish hanti n j hj]

private theorem nat_eq_of_lt_iff {a b : Nat} (h : ∀ i : Nat, i < a ↔ i < b) : a = b := by
  rcases Decidable.em (a < b) with h1 | h1
  · exact absurd ((h a).mpr h1) (Nat.lt_irrefl a)
  · rcases Decidable.em (b < a) with h2 | h2
    · exact absurd ((h b).mp h2) (Nat.lt_irrefl b)
    · omega

private theorem part2_conj_sym (f : Nat → Nat) (N : Nat) (hf : IsPartition f N) :
    let p := durfeeUpTo f N
    IsPartition (conjParts f N) (f 0) ∧
    (∀ i j : Nat, InDiag (conjParts f N) j i ↔ InDiag f i j) ∧
    durfeeUpTo (conjParts f N) (f 0) = p ∧
    (∀ j : Nat, lamPlusParts (conjParts f N) p j = conjParts (lamPlusParts f p) (N + 1) j) := by
  intro p
  have hp : (∀ i : Nat, i < p → p ≤ f i) ∧ f p ≤ p := durfee_spec hf
  have hpart1 := (part1_lamPlus f N hf).2.2.1
  have hcell_f := (part1_lamPlus f N hf).2.2.2.1
  have hconj_part : IsPartition (conjParts f N) (f 0) :=
    ⟨conjParts_antitone f N, conjParts_vanish hf.1 N⟩
  have hdual : ∀ i j : Nat, InDiag (conjParts f N) j i ↔ InDiag f i j := by
    intro i j
    dsimp [InDiag]
    rw [conjParts_lt_iff hf.1 j N i]
    constructor
    · exact fun ⟨_, h⟩ => h
    · intro hji
      refine ⟨?_, hji⟩
      rcases Decidable.em (N ≤ i) with hge | hge
      · rw [hf.2 i hge] at hji
        exact absurd hji (Nat.not_lt_zero _)
      · omega
  have hdurf_conj : durfeeUpTo (conjParts f N) (f 0) = p := by
    apply durfee_unique (f := conjParts f N)
    · refine ⟨?_, ?_⟩
      · intro j hj
        rcases Decidable.em (p = 0) with hp0 | hp0
        · omega
        · have hlt : p - 1 < conjParts f N j := by
            show InDiag (conjParts f N) j (p - 1)
            rw [hdual (p - 1) j]
            dsimp [InDiag]
            have := hp.1 (p - 1) (by omega)
            omega
          omega
      · rcases Decidable.em (p < conjParts f N p) with hlt | hlt
        · have hji : InDiag f p p := (hdual p p).mp hlt
          dsimp [InDiag] at hji
          have := hp.2
          omega
        · omega
    · exact durfee_spec hconj_part
  have hcell_conj := (part1_lamPlus (conjParts f N) (f 0) hconj_part).2.2.2.1
  rw [hdurf_conj] at hcell_conj
  have hdual_plus : ∀ i j : Nat,
      InDiag (conjParts (lamPlusParts f p) (N + 1)) j i ↔ InDiag (lamPlusParts f p) i j := by
    intro i j
    dsimp [InDiag]
    rw [conjParts_lt_iff hpart1.1 j (N + 1) i]
    constructor
    · exact fun ⟨_, h⟩ => h
    · intro hji
      refine ⟨?_, hji⟩
      rcases Decidable.em (N + 1 ≤ i) with hge | hge
      · rw [hpart1.2 i hge] at hji
        exact absurd hji (Nat.not_lt_zero _)
      · omega
  refine ⟨hconj_part, hdual, hdurf_conj, ?_⟩
  intro j
  apply nat_eq_of_lt_iff
  intro i
  change InDiag (lamPlusParts (conjParts f N) p) j i ↔
      InDiag (conjParts (lamPlusParts f p) (N + 1)) j i
  rw [hcell_conj j i, hdual_plus i j, hcell_f i j]
  rcases Decidable.em (i < p) with hi1 | hi1
  · rcases Decidable.em (j < p) with hj1 | hj1
    · constructor
      · intro _
        left
        refine ⟨hi1, ?_⟩
        rcases Decidable.em (j = 0) with hj0 | hj0
        · left; exact hj0
        · right
          dsimp [InDiag]
          have := hp.1 i hi1
          omega
      · intro _
        left
        refine ⟨hj1, ?_⟩
        rcases Decidable.em (i = 0) with hi0 | hi0
        · left; exact hi0
        · right
          rw [hdual (i - 1) j]
          dsimp [InDiag]
          have := hp.1 (i - 1) (by omega)
          omega
    · rcases Decidable.em (j = p) with hj2 | hj2
      · constructor
        · intro _
          left
          refine ⟨hi1, ?_⟩
          right
          dsimp [InDiag]
          have := hp.1 i hi1
          omega
        · intro _
          right; left; exact ⟨hj2, by omega⟩
      · have hjgt : p < j := by omega
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · omega
          · omega
          · left
            exact ⟨hi1, Or.inr ((hdual i (j - 1)).mp h)⟩
        · rintro (⟨_, hj0 | h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · omega
          · right; right; exact ⟨hjgt, (hdual i (j - 1)).mpr h⟩
          · omega
          · omega
  · rcases Decidable.em (i = p) with hi2 | hi2
    · rcases Decidable.em (j < p) with hj1 | hj1
      · constructor
        · intro _
          right; left; exact ⟨hi2, by omega⟩
        · intro _
          left
          refine ⟨hj1, ?_⟩
          right
          rw [hdual (i - 1) j]
          dsimp [InDiag]
          have := hp.1 (i - 1) (by omega)
          omega
      · rcases Decidable.em (j = p) with hj2 | hj2
        · constructor
          · intro _; right; left; exact ⟨hi2, by omega⟩
          · intro _; right; left; exact ⟨hj2, by omega⟩
        · have hjgt : p < j := by omega
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · omega
            · omega
            · have hfp : InDiag f p (j - 1) := by
                rw [← hi2]
                exact (hdual i (j - 1)).mp h
              dsimp [InDiag] at hfp
              have := hp.2
              omega
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> omega
    · have higt : p < i := by omega
      rcases Decidable.em (j < p) with hj1 | hj1
      · constructor
        · rintro (⟨_, hi0 | h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · omega
          · right; right; exact ⟨higt, (hdual (i - 1) j).mp h⟩
          · omega
          · omega
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · omega
          · omega
          · left; exact ⟨hj1, Or.inr ((hdual (i - 1) j).mpr h)⟩
      · rcases Decidable.em (j = p) with hj2 | hj2
        · constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> omega
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · omega
            · omega
            · dsimp [InDiag] at h
              have hle : f (i - 1) ≤ f p := antitone_le hf.1 (by omega)
              have := hp.2
              omega
        · have hjgt : p < j := by omega
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · omega
            · omega
            · have hfij : InDiag f i (j - 1) := (hdual i (j - 1)).mp h
              dsimp [InDiag] at hfij
              have hle : f i ≤ f p := antitone_le hf.1 (by omega)
              have := hp.2
              omega
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · omega
            · omega
            · dsimp [InDiag] at h
              have hle : f (i - 1) ≤ f p := antitone_le hf.1 (by omega)
              have := hp.2
              omega

/-! ### 4. Part 3: Relation to classical Pieri and `K`-theory inner-corner rule -/

private theorem sumUpTo_le_of_sub {f g : Nat → Nat} (hsub : ∀ i, f i ≤ g i) :
    ∀ n : Nat, sumUpTo f n ≤ sumUpTo g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumUpTo_le_of_sub hsub n) (hsub n)

private theorem sumUpTo_eq_add_one {f g : Nat → Nat} (hsub : ∀ i, f i ≤ g i) :
    ∀ n : Nat, sumUpTo g n = sumUpTo f n + 1 →
      (∀ i : Nat, i < n → g i ≤ f i + 1) ∧
      (∀ i j : Nat, i < n → j < n → g i = f i + 1 → i ≠ j → g j = f j)
  | 0, h => by dsimp [sumUpTo] at h; omega
  | n + 1, h => by
    dsimp [sumUpTo] at h
    have hle_sum : sumUpTo f n ≤ sumUpTo g n := sumUpTo_le_of_sub hsub n
    have hle_n : f n ≤ g n := hsub n
    rcases Decidable.em (g n = f n) with hgn | hgn
    · have hsum' : sumUpTo g n = sumUpTo f n + 1 := by omega
      have ⟨ih1, ih2⟩ := sumUpTo_eq_add_one hsub n hsum'
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases Decidable.em (i < n) with hin | hin
        · exact ih1 i hin
        · have hieq : i = n := by omega
          rw [hieq, hgn]
          omega
      · intro i j hi hj hgi hne
        rcases Decidable.em (i < n) with hin | hin
        · rcases Decidable.em (j < n) with hjn | hjn
          · exact ih2 i j hin hjn hgi hne
          · have hjeq : j = n := by omega
            rw [hjeq, hgn]
        · have hieq : i = n := by omega
          rw [hieq, hgn] at hgi
          omega
    · have hgn1 : g n = f n + 1 := by omega
      have hsum_eq : sumUpTo g n = sumUpTo f n := by omega
      have hall_eq : ∀ k : Nat, k < n → g k = f k := by
        clear h hle_sum hle_n hgn hgn1
        induction n with
        | zero => intro k hk; omega
        | succ m ihm =>
          dsimp [sumUpTo] at hsum_eq
          have h1 := sumUpTo_le_of_sub hsub m
          have h2 := hsub m
          intro k hk
          rcases Decidable.em (k < m) with hkm | hkm
          · exact ihm (by omega) k hkm
          · have hkeq : k = m := by omega
            rw [hkeq]
            omega
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases Decidable.em (i < n) with hin | hin
        · rw [hall_eq i hin]; omega
        · have hieq : i = n := by omega
          rw [hieq, hgn1]
      · intro i j hi hj hgi hne
        rcases Decidable.em (i < n) with hin | hin
        · rw [hall_eq i hin] at hgi; omega
        · have hjn : j < n := by omega
          exact hall_eq j hjn

private theorem part3_pieri_and_ktheory (f : Nat → Nat) (N : Nat) (hf : IsPartition f N) :
    let p := durfeeUpTo f N
    IsPartition (lamInnerParts f) (N + 1) ∧
    StrictSubDiag f (lamPlusParts f p) ∧
    SubDiag (lamInnerParts f) (lamPlusParts f p) ∧
    (∀ g : Nat → Nat, IsPartition g (N + 1) →
      StrictSubDiag f g →
      sumUpTo g (N + 1) = sumUpTo f N + 1 →
      SubDiag g (lamInnerParts f) ∧ SubDiag g (lamPlusParts f p)) := by
  intro p
  have hp : (∀ i : Nat, i < p → p ≤ f i) ∧ f p ≤ p := durfee_spec hf
  have hinner_part : IsPartition (lamInnerParts f) (N + 1) := by
    refine ⟨?_, ?_⟩
    · intro i
      dsimp [lamInnerParts]
      have h1 : f (i + 1) ≤ f i := hf.1 i
      rcases Decidable.em (i = 0) with hi0 | hi0
      · subst hi0
        rw [if_pos rfl]
        have h1' : f 1 ≤ f 0 := h1
        rcases Decidable.em (f 1 < f 0) with hlt | hlt
        · rw [if_pos hlt]; omega
        · rw [if_neg hlt]; omega
      · rw [if_neg hi0]
        rcases Decidable.em (f (i + 1) < f i) with hlt1 | hlt1
        · rw [if_pos hlt1]
          rcases Decidable.em (f i < f (i - 1)) with hlt2 | hlt2
          · rw [if_pos hlt2]; omega
          · rw [if_neg hlt2]; omega
        · rw [if_neg hlt1]
          rcases Decidable.em (f i < f (i - 1)) with hlt2 | hlt2
          · rw [if_pos hlt2]; omega
          · rw [if_neg hlt2]; omega
    · intro i hi
      dsimp [lamInnerParts]
      rw [if_neg (by omega), hf.2 i (by omega), hf.2 (i - 1) (by omega), if_neg (by omega)]
  have hsub_inner_plus : SubDiag (lamInnerParts f) (lamPlusParts f p) := by
    intro i
    dsimp [lamInnerParts, lamPlusParts]
    rcases Decidable.em (i < p) with h1 | h1
    · rw [if_pos h1]
      rcases Decidable.em (i = 0) with hi0 | hi0
      · rw [if_pos hi0, hi0]
      · rw [if_neg hi0]
        split <;> omega
    · rcases Decidable.em (i = p) with h2 | h2
      · rw [if_neg h1, if_pos h2]
        have hfp : f p ≤ p := hp.2
        rcases Decidable.em (i = 0) with hi0 | hi0
        · rw [if_pos hi0]
          have hp0 : p = 0 := by omega
          rw [← hp0]
          omega
        · rw [if_neg hi0, h2]
          split <;> omega
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]
        have hle := hf.1 (i - 1)
        have heq : i - 1 + 1 = i := by omega
        rw [heq] at hle
        split <;> omega
  have hstrict : StrictSubDiag f (lamPlusParts f p) := by
    refine ⟨?_, p, ?_⟩
    · intro i
      have h1 : f i ≤ lamInnerParts f i := by
        dsimp [lamInnerParts]
        rcases Decidable.em (i = 0) with hi0 | hi0
        · rw [if_pos hi0, hi0]; omega
        · rw [if_neg hi0]
          split <;> omega
      exact Nat.le_trans h1 (hsub_inner_plus i)
    · dsimp [lamPlusParts]
      rw [if_neg (by omega), if_pos rfl]
      have := hp.2
      omega
  refine ⟨hinner_part, hstrict, hsub_inner_plus, ?_⟩
  intro g hg hfg hsum
  have hsum_f : sumUpTo f (N + 1) = sumUpTo f N := by
    dsimp [sumUpTo]
    rw [hf.2 N (Nat.le_refl N), Nat.add_zero]
  have hsum' : sumUpTo g (N + 1) = sumUpTo f (N + 1) + 1 := by omega
  have ⟨hle1, huniq⟩ := sumUpTo_eq_add_one hfg.1 (N + 1) hsum'
  have hg_inner : SubDiag g (lamInnerParts f) := by
    intro i
    rcases Decidable.em (i < N + 1) with hi | hi
    · have hle := hle1 i hi
      have hge := hfg.1 i
      rcases Decidable.em (g i = f i + 1) with hgi | hgi
      · dsimp [lamInnerParts]
        rcases Decidable.em (i = 0) with hi0 | hi0
        · rw [if_pos hi0, hi0]
          rw [hi0] at hgi
          omega
        · rw [if_neg hi0]
          have hprev : g (i - 1) = f (i - 1) :=
            huniq i (i - 1) hi (by omega) hgi (by omega)
          have hanti_g : g i ≤ g (i - 1) := by
            have := hg.1 (i - 1)
            have heq : i - 1 + 1 = i := by omega
            rw [heq] at this
            exact this
          have hlt : f i < f (i - 1) := by omega
          rw [if_pos hlt]
          omega
      · have hgeq : g i = f i := by omega
        rw [hgeq]
        dsimp [lamInnerParts]
        rcases Decidable.em (i = 0) with hi0 | hi0
        · rw [if_pos hi0, hi0]; omega
        · rw [if_neg hi0]; split <;> omega
    · rw [hg.2 i (by omega)]
      exact Nat.zero_le _
  exact ⟨hg_inner, fun i => Nat.le_trans (hg_inner i) (hsub_inner_plus i)⟩

/-! ### 5. Part 4: Explicit verification of the three prompt examples -/

private theorem part4_examples :
    (∀ k : Nat, 1 ≤ k →
      durfeeUpTo (singleRow k) 1 = 1 ∧
      (∀ i : Nat, lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i) ∧
      (∀ i : Nat, lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i) ∧
      StrictSubDiag (lamInnerParts (singleRow k)) (lamPlusParts (singleRow k) 1)) ∧
    (durfeeUpTo ex311 3 = 1 ∧
      ∀ i : Nat, lamPlusParts ex311 1 i = fourRow 4 2 1 1 i) ∧
    (durfeeUpTo ex331 3 = 2 ∧
      (∀ i : Nat, lamPlusParts ex331 2 i = fourRow 4 4 3 1 i) ∧
      (∀ i : Nat, lamInnerParts ex331 i = fourRow 4 3 2 1 i) ∧
      StrictSubDiag (lamInnerParts ex331) (lamPlusParts ex331 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hdurf : durfeeUpTo (singleRow k) 1 = 1 := by
      dsimp [durfeeUpTo, singleRow]
      simp only [hk, ↓reduceIte]
    have hplus : ∀ i : Nat, lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i := by
      intro i
      match i with
      | 0 => rfl
      | 1 => rfl
      | n + 2 =>
        dsimp [lamPlusParts, twoRow, singleRow]
    have hinner : ∀ i : Nat, lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i := by
      intro i
      match i with
      | 0 => rfl
      | 1 =>
        dsimp [lamInnerParts, singleRow, twoRow]
        have hk0 : 0 < k := by omega
        simp only [hk0, ↓reduceIte]
      | n + 2 =>
        dsimp [lamInnerParts, singleRow, twoRow]
    refine ⟨hdurf, hplus, hinner, ?_, 1, ?_⟩
    · intro i
      rw [hinner i, hplus i]
      match i with
      | 0 => exact Nat.le_refl _
      | 1 => dsimp [twoRow]; omega
      | n + 2 => exact Nat.le_refl 0
    · rw [hinner 1, hplus 1]
      dsimp [twoRow]
      omega
  · refine ⟨rfl, ?_⟩
    intro i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | n + 4 =>
      dsimp [lamPlusParts, fourRow, ex311]
  · refine ⟨rfl, ?_, ?_, ?_, 1, ?_⟩
    · intro i
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | n + 4 =>
        dsimp [lamPlusParts, fourRow, ex331]
        rw [if_neg (by omega)]
    · intro i
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | n + 4 =>
        dsimp [lamInnerParts, ex331, fourRow]
    · intro i
      match i with
      | 0 | 1 | 2 | 3 => decide
      | n + 4 =>
        dsimp [lamInnerParts, lamPlusParts, ex331]
        exact Nat.le_refl 0
    · decide

/-! ### 6. Final solution theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_88569.main :=
  ⟨part1_lamPlus, part2_conj_sym, part3_pieri_and_ktheory, part4_examples⟩
