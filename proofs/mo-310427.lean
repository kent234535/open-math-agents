import OMAStatements.S_mo_310427

namespace OMA.P_mo_310427

open OMA.S_mo_310427

/-! ### Section 1: Finite Integer Sums & Basic Picard Lattice Algebra -/

private theorem isum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    isum k f = isum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [isum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem isum_add {k : Nat} (f g : Fin k → Int) :
    isum k (fun i => f i + g i) = isum k f + isum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [isum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem isum_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    isum k (fun i => c * f i) = c * isum k f := by
  induction k with
  | zero => simp [isum]
  | succ m ih =>
    dsimp [isum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

private theorem isum_const (k : Nat) (c : Int) :
    isum k (fun _ => c) = (k : Int) * c := by
  induction k with
  | zero => simp [isum]
  | succ m ih =>
    dsimp [isum]
    rw [ih]
    rw [Int.add_mul, Int.one_mul]

private theorem isum_zero {k : Nat} (f : Fin k → Int) (h : ∀ i, f i = 0) :
    isum k f = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [isum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _), h _, Int.add_zero]

private theorem isum_single {k : Nat} (a : Fin k) (c : Int) :
    isum k (fun i => if i = a then c else 0) = c := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    dsimp [isum]
    by_cases ham : a.val = m
    · have haeq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = a := Fin.ext ham.symm
      have h0 : isum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then c else 0) = 0 := by
        apply isum_zero; intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
          fun h => Nat.ne_of_lt i.isLt ((congrArg Fin.val h).trans ham)
        rw [if_neg hne]
      rw [h0, Int.zero_add, if_pos haeq]
    · have halt : a.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) ham
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a :=
        fun h => ham (congrArg Fin.val h).symm
      have hsub : isum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then c else 0) =
                  isum m (fun i => if i = ⟨a.val, halt⟩ then c else 0) := by
        apply isum_congr; intro i
        by_cases hia : i = ⟨a.val, halt⟩
        · subst hia; simp
        · have hne' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
            fun h => hia (Fin.ext (show i.val = a.val from congrArg Fin.val h))
          rw [if_neg hne', if_neg hia]
      rw [hsub, ih ⟨a.val, halt⟩, if_neg hne, Int.add_zero]

private theorem isum_pair {k : Nat} {a b : Fin k} (hab : a ≠ b) (f : Fin k → Int) :
    isum k (fun i => if i = a ∨ i = b then f i else 0) = f a + f b := by
  have h : isum k (fun i => if i = a ∨ i = b then f i else 0) =
      isum k (fun i => (if i = a then f a else 0) + (if i = b then f b else 0)) := by
    apply isum_congr; intro i
    by_cases ha : i = a
    · subst ha; rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hab, Int.add_zero]
    · by_cases hb : i = b
      · subst hb; rw [if_pos (Or.inr rfl), if_neg ha, if_pos rfl, Int.zero_add]
      · rw [if_neg (fun h => h.elim ha hb), if_neg ha, if_neg hb, Int.add_zero]
  rw [h, isum_add, isum_single, isum_single]

private theorem isum_triple {k : Nat} {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin k → Int) :
    isum k (fun i => if i = a ∨ i = b ∨ i = c then f i else 0) = f a + f b + f c := by
  have h : isum k (fun i => if i = a ∨ i = b ∨ i = c then f i else 0) =
      isum k (fun i => ((if i = a then f a else 0) + (if i = b then f b else 0)) +
                        (if i = c then f c else 0)) := by
    apply isum_congr; intro i
    by_cases ha : i = a
    · subst ha
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hab, if_neg hac, Int.add_zero, Int.add_zero]
    · by_cases hb : i = b
      · subst hb
        rw [if_pos (Or.inr (Or.inl rfl)), if_neg ha, if_pos rfl, if_neg hbc, Int.zero_add, Int.add_zero]
      · by_cases hc : i = c
        · subst hc
          rw [if_pos (Or.inr (Or.inr rfl)), if_neg ha, if_neg hb, if_pos rfl, Int.add_zero, Int.zero_add]
        · rw [if_neg (fun h => h.elim ha (fun h' => h'.elim hb hc)),
              if_neg ha, if_neg hb, if_neg hc, Int.add_zero, Int.add_zero]
  rw [h, isum_add, isum_add, isum_single, isum_single, isum_single]

private theorem picDiv_ext {k : Nat} {D₁ D₂ : PicDiv k}
    (hd : D₁.deg = D₂.deg) (hm : ∀ i, D₁.mult i = D₂.mult i) : D₁ = D₂ := by
  cases D₁; cases D₂
  dsimp at hd hm
  subst hd
  have hfun : _ = _ := funext hm
  subst hfun
  rfl

private theorem inter_comm {k : Nat} (D₁ D₂ : PicDiv k) : inter D₁ D₂ = inter D₂ D₁ := by
  dsimp [inter]
  rw [Int.mul_comm D₁.deg D₂.deg, isum_congr (fun i => Int.mul_comm (D₁.mult i) (D₂.mult i))]

private theorem inter_add_left {k : Nat} (D₁ D₂ D₃ : PicDiv k) :
    inter (picAdd D₁ D₂) D₃ = inter D₁ D₃ + inter D₂ D₃ := by
  dsimp [inter, picAdd]
  rw [Int.add_mul]
  have h : isum k (fun i => (D₁.mult i + D₂.mult i) * D₃.mult i) =
      isum k (fun i => D₁.mult i * D₃.mult i) + isum k (fun i => D₂.mult i * D₃.mult i) := by
    rw [← isum_add]
    exact isum_congr (fun i => Int.add_mul _ _ _)
  rw [h]; omega

private theorem inter_add_right {k : Nat} (D₁ D₂ D₃ : PicDiv k) :
    inter D₁ (picAdd D₂ D₃) = inter D₁ D₂ + inter D₁ D₃ := by
  rw [inter_comm, inter_add_left, inter_comm D₂, inter_comm D₃]

private theorem inter_smul_left {k : Nat} (c : Int) (D₁ D₂ : PicDiv k) :
    inter (picSmul c D₁) D₂ = c * inter D₁ D₂ := by
  dsimp [inter, picSmul]
  have h : isum k (fun i => c * D₁.mult i * D₂.mult i) = c * isum k (fun i => D₁.mult i * D₂.mult i) := by
    rw [← isum_mul_left]
    exact isum_congr (fun i => Int.mul_assoc _ _ _)
  rw [Int.mul_assoc, h, Int.mul_sub]

private theorem inter_smul_right {k : Nat} (c : Int) (D₁ D₂ : PicDiv k) :
    inter D₁ (picSmul c D₂) = c * inter D₁ D₂ := by
  rw [inter_comm, inter_smul_left, inter_comm]

private theorem inter_antiCanonK_eq_neg_canonK {k : Nat} (D : PicDiv k) :
    inter D (antiCanonK k) = -inter D (canonK k) := by
  have h : antiCanonK k = picSmul (-1) (canonK k) := by
    apply picDiv_ext <;> simp [antiCanonK, canonK, picSmul]
  rw [h, inter_smul_right]; omega

private theorem inter_canonK_canonK (k : Nat) :
    inter (canonK k) (canonK k) = 9 - (k : Int) := by
  dsimp [inter, canonK]
  rw [isum_const, Int.mul_one]

private theorem inter_antiCanonK_antiCanonK (k : Nat) :
    inter (antiCanonK k) (antiCanonK k) = 9 - (k : Int) := by
  rw [inter_antiCanonK_eq_neg_canonK, inter_comm, inter_antiCanonK_eq_neg_canonK,
      inter_canonK_canonK]
  omega

private theorem even_mul_succ (x : Int) : 2 ∣ x * (x + 1) := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h0 | h1
  · refine ⟨(x / 2) * (x + 1), ?_⟩
    have hx : x = 2 * (x / 2) := by omega
    have h1 : x * (x + 1) = (2 * (x / 2)) * (x + 1) := by rw [← hx]
    rw [h1, Int.mul_assoc]
  · refine ⟨x * ((x + 1) / 2), ?_⟩
    have hx : x + 1 = 2 * ((x + 1) / 2) := by omega
    have h1 : x * (x + 1) = x * (2 * ((x + 1) / 2)) := by rw [← hx]
    rw [h1, ← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]

private theorem two_dvd_isum_mul_succ {k : Nat} (f : Fin k → Int) :
    2 ∣ isum k (fun i => f i * (f i + 1)) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    dsimp [isum]
    rcases ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨a, ha⟩
    rcases even_mul_succ (f ⟨m, Nat.lt_succ_self m⟩) with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [ha, hb, Int.mul_add]

private theorem two_dvd_inter_add_antiCanonK {k : Nat} (D : PicDiv k) :
    2 ∣ inter D (picAdd D (antiCanonK k)) := by
  dsimp [inter, picAdd, antiCanonK]
  rcases even_mul_succ (D.deg + 1) with ⟨a, ha⟩
  rcases two_dvd_isum_mul_succ D.mult with ⟨b, hb⟩
  have hdeg : D.deg * (D.deg + 3) = (D.deg + 1) * (D.deg + 1 + 1) - 2 := by
    rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  refine ⟨a - 1 - b, ?_⟩
  rw [hdeg, ha, hb]
  omega

private theorem two_mul_chiRR_eq {k : Nat} (D : PicDiv k) :
    2 * chiRR D = 2 + inter D (picAdd D (antiCanonK k)) := by
  dsimp [chiRR]
  have hdvd := two_dvd_inter_add_antiCanonK D
  have hmul : 2 * (inter D (picAdd D (antiCanonK k)) / 2) = inter D (picAdd D (antiCanonK k)) :=
    Int.mul_ediv_cancel' hdvd
  rw [Int.mul_add, Int.mul_one, hmul]

private theorem part1a_picard_rr :
    ∀ (k : Nat) (D : PicDiv k),
      inter (canonK k) (canonK k) = 9 - (k : Int) ∧
      2 * chiRR D = (D.deg + 2) * (D.deg + 1) - isum k (fun i => (D.mult i + 1) * D.mult i) := by
  intro k D
  refine ⟨inter_canonK_canonK k, ?_⟩
  rw [two_mul_chiRR_eq]
  dsimp [inter, picAdd, antiCanonK]
  have hsum : isum k (fun i => D.mult i * (D.mult i + 1)) =
              isum k (fun i => (D.mult i + 1) * D.mult i) :=
    isum_congr (fun i => Int.mul_comm _ _)
  rw [hsum]
  have hdeg : 2 + D.deg * (D.deg + 3) = (D.deg + 2) * (D.deg + 1) := by
    rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
    omega
  omega

/-! ### Section 2: Quadratic Cremona Reflections `s_{a,b,c}` -/

private def rootClass {k : Nat} (a b c : Fin k) : PicDiv k where
  deg := 1
  mult := fun i => if i = a ∨ i = b ∨ i = c then 1 else 0

private theorem inter_rootClass {k : Nat} {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (D : PicDiv k) :
    inter D (rootClass a b c) = D.deg - D.mult a - D.mult b - D.mult c := by
  dsimp [inter, rootClass]
  rw [Int.mul_one]
  have hsum : isum k (fun i => D.mult i * (if i = a ∨ i = b ∨ i = c then 1 else 0)) =
      isum k (fun i => if i = a ∨ i = b ∨ i = c then D.mult i else 0) := by
    apply isum_congr; intro i
    by_cases h : i = a ∨ i = b ∨ i = c
    · rw [if_pos h, if_pos h, Int.mul_one]
    · rw [if_neg h, if_neg h, Int.mul_zero]
  rw [hsum, isum_triple hab hac hbc]
  omega

private theorem rootClass_isRoot {k : Nat} {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsRootClass (rootClass a b c) := by
  constructor
  · rw [inter_rootClass hab hac hbc]
    dsimp [rootClass]
    rw [if_pos (Or.inl rfl), if_pos (Or.inr (Or.inl rfl)), if_pos (Or.inr (Or.inr rfl))]
    omega
  · rw [inter_comm, inter_rootClass hab hac hbc]; rfl

private theorem cremona_eq_refl {k : Nat} {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (D : PicDiv k) :
    cremona a b c D = picAdd D (picSmul (inter D (rootClass a b c)) (rootClass a b c)) := by
  apply picDiv_ext
  · dsimp [cremona, picAdd, picSmul]
    rw [inter_rootClass hab hac hbc]
    dsimp [rootClass]
    rw [Int.mul_one]
  · intro i
    dsimp [cremona, picAdd, picSmul]
    rw [inter_rootClass hab hac hbc]
    dsimp [rootClass]
    by_cases h : i = a ∨ i = b ∨ i = c
    · rw [if_pos h, if_pos h, Int.mul_one]
    · rw [if_neg h, if_neg h, Int.mul_zero, Int.add_zero]

private theorem part1b_cremona_invariance :
    ∀ (k : Nat) (a b c : Fin k), a ≠ b → a ≠ c → b ≠ c →
      (∀ D : PicDiv k, cremona a b c (cremona a b c D) = D) ∧
      (∀ D₁ D₂ : PicDiv k, inter (cremona a b c D₁) (cremona a b c D₂) = inter D₁ D₂) ∧
      cremona a b c (canonK k) = canonK k ∧
      (∀ E : PicDiv k, IsMinusOneClass (cremona a b c E) ↔ IsMinusOneClass E) ∧
      (∀ R : PicDiv k, IsRootClass (cremona a b c R) ↔ IsRootClass R) ∧
      (∀ D : PicDiv k, chiRR (cremona a b c D) = chiRR D) := by
  intro k a b c hab hac hbc
  have hroot := rootClass_isRoot hab hac hbc
  have hrr : inter (rootClass a b c) (rootClass a b c) = -2 := hroot.1
  have hrK : inter (rootClass a b c) (canonK k) = 0 := hroot.2
  have hinvol : ∀ D : PicDiv k, cremona a b c (cremona a b c D) = D := by
    intro D
    have hneg : inter (cremona a b c D) (rootClass a b c) = -inter D (rootClass a b c) := by
      rw [cremona_eq_refl hab hac hbc, inter_add_left, inter_smul_left, hrr]
      omega
    rw [cremona_eq_refl hab hac hbc (cremona a b c D), hneg, cremona_eq_refl hab hac hbc D]
    apply picDiv_ext
    · dsimp [picAdd, picSmul]; rw [Int.neg_mul]; omega
    · intro i; dsimp [picAdd, picSmul]; rw [Int.neg_mul]; omega
  have hisom : ∀ D₁ D₂ : PicDiv k, inter (cremona a b c D₁) (cremona a b c D₂) = inter D₁ D₂ := by
    intro D₁ D₂
    rw [cremona_eq_refl hab hac hbc D₁, cremona_eq_refl hab hac hbc D₂,
        inter_add_left, inter_add_right, inter_add_right,
        inter_smul_left, inter_smul_right, inter_smul_left, inter_smul_right, hrr]
    rw [inter_comm (rootClass a b c) D₂]
    have h1 : inter D₁ (rootClass a b c) * (inter D₂ (rootClass a b c) * -2) =
              -(2 * (inter D₁ (rootClass a b c) * inter D₂ (rootClass a b c))) := by
      rw [← Int.mul_assoc]
      have : ∀ x : Int, x * -2 = -(2 * x) := fun x => by omega
      exact this _
    rw [h1, Int.mul_comm (inter D₂ (rootClass a b c)) (inter D₁ (rootClass a b c))]; omega
  have hfixK : cremona a b c (canonK k) = canonK k := by
    rw [cremona_eq_refl hab hac hbc, inter_comm, hrK]
    apply picDiv_ext
    · dsimp [picAdd, picSmul]; omega
    · intro i; dsimp [picAdd, picSmul]; omega
  have hfixAntiK : cremona a b c (antiCanonK k) = antiCanonK k := by
    rw [cremona_eq_refl hab hac hbc, inter_comm, inter_antiCanonK_eq_neg_canonK, hrK]
    apply picDiv_ext
    · dsimp [picAdd, picSmul]; omega
    · intro i; dsimp [picAdd, picSmul]; omega
  refine ⟨hinvol, hisom, hfixK, ?_, ?_, ?_⟩
  · intro E
    dsimp [IsMinusOneClass]
    have hEK : inter (cremona a b c E) (canonK k) = inter E (canonK k) := by
      have h1 : inter (cremona a b c E) (canonK k) = inter (cremona a b c E) (cremona a b c (canonK k)) := by
        rw [hfixK]
      rw [h1, hisom]
    rw [hisom E E, hEK]
  · intro R
    dsimp [IsRootClass]
    have hRK : inter (cremona a b c R) (canonK k) = inter R (canonK k) := by
      have h1 : inter (cremona a b c R) (canonK k) = inter (cremona a b c R) (cremona a b c (canonK k)) := by
        rw [hfixK]
      rw [h1, hisom]
    rw [hisom R R, hRK]
  · intro D
    dsimp [chiRR]
    have hadd : picAdd (cremona a b c D) (antiCanonK k) = cremona a b c (picAdd D (antiCanonK k)) := by
      rw [cremona_eq_refl hab hac hbc D, cremona_eq_refl hab hac hbc (picAdd D (antiCanonK k)),
          inter_add_left, inter_comm (antiCanonK k), inter_antiCanonK_eq_neg_canonK, hrK, Int.neg_zero, Int.add_zero]
      apply picDiv_ext
      · dsimp [picAdd, picSmul]; omega
      · intro i; dsimp [picAdd, picSmul]; omega
    rw [hadd, hisom]

/-! ### Section 3: Concrete `(-1)`-Curves & Part 2 (Del Pezzo Threshold `1 ≤ k ≤ 6`) -/

private def excE (k : Nat) (i : Fin k) : PicDiv k where
  deg := 0
  mult := fun j => if j = i then -1 else 0

private theorem inter_excE {k : Nat} (D : PicDiv k) (i : Fin k) :
    inter D (excE k i) = D.mult i := by
  dsimp [inter, excE]
  rw [Int.mul_zero, Int.zero_sub]
  have h : isum k (fun j => D.mult j * (if j = i then -1 else 0)) =
           isum k (fun j => if j = i then -D.mult i else 0) := by
    apply isum_congr; intro j
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl, if_pos rfl]; omega
    · rw [if_neg hj, if_neg hj, Int.mul_zero]
  rw [h, isum_single]; omega

private theorem excE_isMinusOne {k : Nat} (i : Fin k) : IsMinusOneClass (excE k i) := by
  constructor
  · rw [inter_excE]; dsimp [excE]; rw [if_pos rfl]
  · rw [inter_comm, inter_excE]; rfl

private def lineL (k : Nat) (a b : Fin k) : PicDiv k where
  deg := 1
  mult := fun i => if i = a ∨ i = b then 1 else 0

private theorem inter_lineL {k : Nat} {a b : Fin k} (hab : a ≠ b) (D : PicDiv k) :
    inter D (lineL k a b) = D.deg - D.mult a - D.mult b := by
  dsimp [inter, lineL]
  rw [Int.mul_one]
  have h : isum k (fun i => D.mult i * (if i = a ∨ i = b then 1 else 0)) =
           isum k (fun i => if i = a ∨ i = b then D.mult i else 0) := by
    apply isum_congr; intro i
    by_cases hi : i = a ∨ i = b
    · rw [if_pos hi, if_pos hi, Int.mul_one]
    · rw [if_neg hi, if_neg hi, Int.mul_zero]
  rw [h, isum_pair hab]; omega

private theorem lineL_isMinusOne {k : Nat} {a b : Fin k} (hab : a ≠ b) :
    IsMinusOneClass (lineL k a b) := by
  constructor
  · rw [inter_lineL hab]; dsimp [lineL]
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]; omega
  · rw [inter_comm, inter_lineL hab]; rfl

private def conic5 (k : Nat) : PicDiv k where
  deg := 2
  mult := fun i => if i.val < 5 then 1 else 0

private theorem inter_conic5_all {k : Nat} (hk : 5 ≤ k) (D : PicDiv k) :
    inter D (conic5 k) =
      2 * D.deg - (D.mult ⟨0, by omega⟩ + D.mult ⟨1, by omega⟩ + D.mult ⟨2, by omega⟩ +
                   D.mult ⟨3, by omega⟩ + D.mult ⟨4, by omega⟩) := by
  dsimp [inter, conic5]
  have hsplit : ∀ (m : Nat) (hm : 5 ≤ m) (f : Fin m → Int),
      isum m (fun i => f i * (if i.val < 5 then 1 else 0)) =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      intro f
      by_cases hr5 : r = 4
      · subst hr5
        have h5 : isum 5 (fun i => f i * (if i.val < 5 then 1 else 0)) =
            ((((0 + f ⟨0, by omega⟩ * 1) + f ⟨1, by omega⟩ * 1) + f ⟨2, by omega⟩ * 1) +
              f ⟨3, by omega⟩ * 1) + f ⟨4, by omega⟩ * 1 := rfl
        rw [h5]; omega
      · have h5r : 5 ≤ r := by omega
        dsimp [isum]
        have hnot : ¬ r < 5 := by omega
        rw [if_neg hnot, Int.mul_zero, Int.add_zero]
        exact ih h5r (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  rw [hsplit k hk D.mult]
  omega

private theorem conic5_isMinusOne {k : Nat} (hk : 5 ≤ k) : IsMinusOneClass (conic5 k) := by
  constructor
  · rw [inter_conic5_all hk]; rfl
  · rw [inter_comm, inter_conic5_all hk]; rfl

private def conic6Skip (skip : Fin 6) : PicDiv 6 where
  deg := 2
  mult := fun i => if i = skip then 0 else 1

private theorem inter_conic6Skip (skip : Fin 6) (D : PicDiv 6) :
    inter D (conic6Skip skip) = 2 * D.deg - (isum 6 D.mult - D.mult skip) := by
  dsimp [inter, conic6Skip]
  have hsum : isum 6 (fun i => D.mult i * (if i = skip then 0 else 1)) +
              isum 6 (fun i => if i = skip then D.mult skip else 0) = isum 6 D.mult := by
    rw [← isum_add]
    apply isum_congr; intro i
    by_cases h : i = skip
    · subst h; rw [if_pos rfl, if_pos rfl, Int.mul_zero, Int.zero_add]
    · rw [if_neg h, if_neg h, Int.mul_one, Int.add_zero]
  rw [isum_single] at hsum
  omega

private theorem conic6Skip_isMinusOne (skip : Fin 6) : IsMinusOneClass (conic6Skip skip) := by
  constructor
  · rw [inter_conic6Skip]
    have hsum : isum 6 (conic6Skip skip).mult = 5 := by
      have h : isum 6 (conic6Skip skip).mult + isum 6 (fun i => if i = skip then (1 : Int) else 0) =
               isum 6 (fun _ => (1 : Int)) := by
        rw [← isum_add]
        apply isum_congr; intro i
        dsimp [conic6Skip]
        by_cases h : i = skip
        · subst h; rw [if_pos rfl, if_pos rfl]; omega
        · rw [if_neg h, if_neg h]; omega
      rw [isum_single, isum_const] at h; omega
    rw [hsum]
    dsimp [conic6Skip]
    rw [if_pos rfl]; omega
  · rw [inter_comm, inter_conic6Skip]
    dsimp [canonK]
    rw [isum_const]; omega

private theorem chiRR_ge4_of_ample_antiK_ge4 {k : Nat} {D : PicDiv k}
    (hpos : 0 < inter D D) (hK : 4 ≤ inter D (antiCanonK k)) : 4 ≤ chiRR D := by
  have h2 := two_mul_chiRR_eq D
  rw [inter_add_right] at h2
  have hdvd := two_dvd_inter_add_antiCanonK D
  rw [inter_add_right] at hdvd
  rcases hdvd with ⟨q, hq⟩
  omega

private theorem part2a_antiCanon_ample :
    ∀ k : Nat, 1 ≤ k → k ≤ 8 →
      IsNumericallyAmpleDP k (antiCanonK k) ∧
      chiRR (antiCanonK k) = 10 - (k : Int) := by
  intro k hk1 hk8
  constructor
  · refine ⟨by dsimp [antiCanonK]; omega, ?_, ?_⟩
    · rw [inter_antiCanonK_antiCanonK]; omega
    · intro E hE
      rw [inter_comm, inter_antiCanonK_eq_neg_canonK, hE.2]; omega
  · have h2 := two_mul_chiRR_eq (antiCanonK k)
    rw [inter_add_right, inter_antiCanonK_antiCanonK] at h2
    omega

private theorem inter_antiCanonK_formula {k : Nat} (D : PicDiv k) :
    inter D (antiCanonK k) = 3 * D.deg - isum k D.mult := by
  dsimp [inter, antiCanonK]
  rw [isum_congr (fun i => Int.mul_one (D.mult i))]
  omega

private theorem part2b_del_pezzo_threshold :
    ∀ k : Nat, 1 ≤ k → k ≤ 6 → ∀ D : PicDiv k,
      IsNumericallyAmpleDP k D →
      3 ≤ inter D (antiCanonK k) ∧ 4 ≤ chiRR D := by
  intro k hk1 hk6 D ⟨hdeg, hsq, hm1⟩
  have hmult : ∀ i : Fin k, 1 ≤ D.mult i := by
    intro i; have := hm1 (excE k i) (excE_isMinusOne i); rwa [inter_excE] at this
  have hline : ∀ i j : Fin k, i ≠ j → 1 ≤ D.deg - D.mult i - D.mult j := by
    intro i j hij; have := hm1 (lineL k i j) (lineL_isMinusOne hij); rwa [inter_lineL hij] at this
  match k with
  | 1 =>
    have hm0 := hmult ⟨0, by decide⟩
    have hsq1 : D.deg * D.deg - D.mult ⟨0, by decide⟩ * D.mult ⟨0, by decide⟩ > 0 := by
      have h : inter D D = D.deg * D.deg - (0 + D.mult ⟨0, by decide⟩ * D.mult ⟨0, by decide⟩) := rfl
      rw [h] at hsq; omega
    have hdm : D.mult ⟨0, by decide⟩ < D.deg := by
      by_cases hlt : D.mult ⟨0, by decide⟩ < D.deg
      · exact hlt
      · have hge : D.deg ≤ D.mult ⟨0, by decide⟩ := by omega
        have hmul : D.deg * D.deg ≤ D.mult ⟨0, by decide⟩ * D.mult ⟨0, by decide⟩ := by
          have h1 : D.deg * D.deg ≤ D.deg * D.mult ⟨0, by decide⟩ :=
            Int.mul_le_mul_of_nonneg_left hge (by omega)
          have h2 : D.deg * D.mult ⟨0, by decide⟩ ≤ D.mult ⟨0, by decide⟩ * D.mult ⟨0, by decide⟩ :=
            Int.mul_le_mul_of_nonneg_right hge (by omega)
          exact Int.le_trans h1 h2
        omega
    have hK : 4 ≤ inter D (antiCanonK 1) := by
      rw [inter_antiCanonK_formula]
      have hs : isum 1 D.mult = 0 + D.mult ⟨0, by decide⟩ := rfl
      rw [hs]; omega
    exact ⟨by omega, chiRR_ge4_of_ample_antiK_ge4 hsq hK⟩
  | 2 =>
    have hm0 := hmult ⟨0, by decide⟩
    have hm1' := hmult ⟨1, by decide⟩
    have hl01 := hline ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hK : 4 ≤ inter D (antiCanonK 2) := by
      rw [inter_antiCanonK_formula]
      have hs : isum 2 D.mult = (0 + D.mult ⟨0, by decide⟩) + D.mult ⟨1, by decide⟩ := rfl
      rw [hs]; omega
    exact ⟨by omega, chiRR_ge4_of_ample_antiK_ge4 hsq hK⟩
  | 3 =>
    have hm0 := hmult ⟨0, by decide⟩
    have hm1' := hmult ⟨1, by decide⟩
    have hm2 := hmult ⟨2, by decide⟩
    have hl01 := hline ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hl02 := hline ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have hl12 := hline ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have hK : 4 ≤ inter D (antiCanonK 3) := by
      rw [inter_antiCanonK_formula]
      have hs : isum 3 D.mult = ((0 + D.mult ⟨0, by decide⟩) + D.mult ⟨1, by decide⟩) +
          D.mult ⟨2, by decide⟩ := rfl
      rw [hs]; omega
    exact ⟨by omega, chiRR_ge4_of_ample_antiK_ge4 hsq hK⟩
  | 4 =>
    have hm0 := hmult ⟨0, by decide⟩
    have hm2 := hmult ⟨2, by decide⟩
    have hl01 := hline ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hl23 := hline ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have hl02 := hline ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have hK : 4 ≤ inter D (antiCanonK 4) := by
      rw [inter_antiCanonK_formula]
      have hs : isum 4 D.mult = (((0 + D.mult ⟨0, by decide⟩) + D.mult ⟨1, by decide⟩) +
          D.mult ⟨2, by decide⟩) + D.mult ⟨3, by decide⟩ := rfl
      rw [hs]; omega
    exact ⟨by omega, chiRR_ge4_of_ample_antiK_ge4 hsq hK⟩
  | 5 =>
    have hm0 := hmult ⟨0, by decide⟩
    have hm1' := hmult ⟨1, by decide⟩
    have hl01 := hline ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hc5 := hm1 (conic5 5) (conic5_isMinusOne (by decide))
    rw [inter_conic5_all (by decide)] at hc5
    have hK : 4 ≤ inter D (antiCanonK 5) := by
      rw [inter_antiCanonK_formula]
      have hs : isum 5 D.mult = ((((0 + D.mult ⟨0, by decide⟩) + D.mult ⟨1, by decide⟩) +
          D.mult ⟨2, by decide⟩) + D.mult ⟨3, by decide⟩) + D.mult ⟨4, by decide⟩ := rfl
      rw [hs]; omega
    exact ⟨by omega, chiRR_ge4_of_ample_antiK_ge4 hsq hK⟩
  | 6 =>
    have hge3 : 3 ≤ inter D (antiCanonK 6) := by
      have hc0 := hm1 (conic6Skip ⟨0, by decide⟩) (conic6Skip_isMinusOne ⟨0, by decide⟩)
      rw [inter_conic6Skip] at hc0
      have hl01 := hline ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      have hm1' := hmult ⟨1, by decide⟩
      rw [inter_antiCanonK_formula]; omega
    refine ⟨hge3, ?_⟩
    by_cases h4 : 4 ≤ inter D (antiCanonK 6)
    · exact chiRR_ge4_of_ample_antiK_ge4 hsq h4
    · -- D · (-K_6) = 3 forces D = -K_6, hence χ(D) = 4
      have hK3 : inter D (antiCanonK 6) = 3 := by omega
      have hmi1 : ∀ i : Fin 6, D.mult i = 1 := by
        intro i
        let j : Fin 6 := if i = 0 then 1 else 0
        have hij : j ≠ i := by
          dsimp [j]; by_cases h : i = 0
          · subst h; decide
          · rw [if_neg h]; exact Ne.symm h
        have hcj := hm1 (conic6Skip j) (conic6Skip_isMinusOne j)
        rw [inter_conic6Skip] at hcj
        have hlji := hline j i hij
        have hmi := hmult i
        rw [inter_antiCanonK_formula] at hK3
        omega
      have hDeq : D = antiCanonK 6 := by
        apply picDiv_ext
        · rw [inter_antiCanonK_formula, isum_congr hmi1, isum_const] at hK3
          dsimp [antiCanonK]; omega
        · intro i; exact hmi1 i
      rw [hDeq]
      have := (part2a_antiCanon_ample 6 (by decide) (by decide)).2
      omega
  | 0 => omega
  | _ + 7 => omega

/-! ### Section 4: Part 3 — Exact Obstruction Classification on `X_7` and `X_8` -/

private def geiser7 (i : Fin 7) : PicDiv 7 :=
  picAdd (antiCanonK 7) (picSmul (-1) (excE 7 i))

private theorem geiser7_isMinusOne (i : Fin 7) : IsMinusOneClass (geiser7 i) := by
  have he := excE_isMinusOne i
  have hK7 := inter_antiCanonK_antiCanonK 7
  have heK : inter (excE 7 i) (antiCanonK 7) = 1 := by
    rw [inter_antiCanonK_eq_neg_canonK, he.2]; omega
  constructor
  · dsimp [geiser7]
    rw [inter_add_left, inter_add_right, inter_add_right,
        inter_smul_left, inter_smul_right, inter_smul_left, inter_smul_right,
        hK7, inter_comm (antiCanonK 7), heK, he.1]
    omega
  · dsimp [geiser7]
    rw [inter_add_left, inter_smul_left, inter_comm (antiCanonK 7),
        inter_antiCanonK_eq_neg_canonK, inter_canonK_canonK 7, he.2]
    omega

private theorem part3a_x7_classification :
    ∀ D : PicDiv 7,
      (IsNumericallyAmpleDP 7 D → 2 ≤ inter D (antiCanonK 7)) ∧
      ((IsNumericallyAmpleDP 7 D ∧ inter D (antiCanonK 7) ≤ 2) ↔ D = antiCanonK 7) := by
  intro D
  have hge2 : IsNumericallyAmpleDP 7 D → 2 ≤ inter D (antiCanonK 7) := by
    intro ⟨_, _, hm1⟩
    have hc5 := hm1 (conic5 7) (conic5_isMinusOne (by decide))
    rw [inter_conic5_all (by decide)] at hc5
    have hl56 := hm1 (lineL 7 ⟨5, by decide⟩ ⟨6, by decide⟩) (lineL_isMinusOne (by decide))
    rw [inter_lineL (by decide)] at hl56
    rw [inter_antiCanonK_formula]
    have hs7 : isum 7 D.mult =
        ((((((0 + D.mult ⟨0, by decide⟩) + D.mult ⟨1, by decide⟩) + D.mult ⟨2, by decide⟩) +
          D.mult ⟨3, by decide⟩) + D.mult ⟨4, by decide⟩) + D.mult ⟨5, by decide⟩) +
          D.mult ⟨6, by decide⟩ := rfl
    rw [hs7]
    omega
  refine ⟨hge2, ?_⟩
  constructor
  · rintro ⟨hamp, hle2⟩
    have hK2 : inter D (antiCanonK 7) = 2 := by have := hge2 hamp; omega
    have hmi1 : ∀ i : Fin 7, D.mult i = 1 := by
      intro i
      have h1 := hamp.2.2 (excE 7 i) (excE_isMinusOne i)
      rw [inter_excE] at h1
      have h2 := hamp.2.2 (geiser7 i) (geiser7_isMinusOne i)
      dsimp [geiser7] at h2
      rw [inter_add_right, inter_smul_right, inter_excE, hK2] at h2
      omega
    apply picDiv_ext
    · rw [inter_antiCanonK_formula, isum_congr hmi1, isum_const] at hK2
      dsimp [antiCanonK]; omega
    · intro i; exact hmi1 i
  · intro hD
    subst hD
    refine ⟨(part2a_antiCanon_ample 7 (by decide) (by decide)).1, ?_⟩
    rw [inter_antiCanonK_antiCanonK 7]; omega

private theorem part3a_x7_invariants :
    inter (antiCanonK 7) (antiCanonK 7) = 2 ∧ chiRR (antiCanonK 7) = 3 := by
  exact ⟨inter_antiCanonK_antiCanonK 7, (part2a_antiCanon_ample 7 (by decide) (by decide)).2⟩

private def bertini8 (i : Fin 8) : PicDiv 8 :=
  picAdd (picSmul 2 (antiCanonK 8)) (picSmul (-1) (excE 8 i))

private theorem bertini8_isMinusOne (i : Fin 8) : IsMinusOneClass (bertini8 i) := by
  have he := excE_isMinusOne i
  have hK8 := inter_antiCanonK_antiCanonK 8
  have heK : inter (excE 8 i) (antiCanonK 8) = 1 := by
    rw [inter_antiCanonK_eq_neg_canonK, he.2]; omega
  constructor
  · dsimp [bertini8]
    rw [inter_add_left, inter_add_right, inter_add_right,
        inter_smul_left, inter_smul_right, inter_smul_left, inter_smul_right,
        inter_smul_left, inter_smul_right, inter_smul_left, inter_smul_right,
        hK8, inter_comm (antiCanonK 8), heK, he.1]
    omega
  · dsimp [bertini8]
    rw [inter_add_left, inter_smul_left, inter_smul_left, inter_comm (antiCanonK 8),
        inter_antiCanonK_eq_neg_canonK, inter_canonK_canonK 8, he.2]
    omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rwa [heq] at hmul

private theorem isum_8 (f : Fin 8 → Int) :
    isum 8 f =
      ((f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + (f ⟨2, by decide⟩ + f ⟨3, by decide⟩)) +
      ((f ⟨4, by decide⟩ + f ⟨5, by decide⟩) + (f ⟨6, by decide⟩ + f ⟨7, by decide⟩)) := by
  have h : isum 8 f =
      (((((((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩) +
        f ⟨4, by decide⟩) + f ⟨5, by decide⟩) + f ⟨6, by decide⟩) + f ⟨7, by decide⟩ := rfl
  rw [h]; omega

private theorem cauchy_schwarz_8 (x : Fin 8 → Int) :
    (isum 8 x) * (isum 8 x) ≤ 8 * isum 8 (fun i => x i * x i) := by
  let a0 := x ⟨0, by decide⟩; let a1 := x ⟨1, by decide⟩
  let a2 := x ⟨2, by decide⟩; let a3 := x ⟨3, by decide⟩
  let a4 := x ⟨4, by decide⟩; let a5 := x ⟨5, by decide⟩
  let a6 := x ⟨6, by decide⟩; let a7 := x ⟨7, by decide⟩
  have h2 : ∀ u v : Int, 2 * (u * v) ≤ u * u + v * v := by
    intro u v
    have h := sq_nonneg (u - v)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u] at h
    omega
  have hpair : ∀ u v : Int, (u + v) * (u + v) ≤ 2 * (u * u + v * v) := by
    intro u v
    have h := h2 u v
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
    omega
  have h01 := hpair a0 a1
  have h23 := hpair a2 a3
  have h45 := hpair a4 a5
  have h67 := hpair a6 a7
  have h0123 := hpair (a0 + a1) (a2 + a3)
  have h4567 := hpair (a4 + a5) (a6 + a7)
  have hall := hpair ((a0 + a1) + (a2 + a3)) ((a4 + a5) + (a6 + a7))
  have hs : isum 8 x = ((a0 + a1) + (a2 + a3)) + ((a4 + a5) + (a6 + a7)) := by
    exact isum_8 x
  have hsq : isum 8 (fun i => x i * x i) =
      ((a0 * a0 + a1 * a1) + (a2 * a2 + a3 * a3)) +
      ((a4 * a4 + a5 * a5) + (a6 * a6 + a7 * a7)) := by
    exact isum_8 (fun i => x i * x i)
  rw [hs, hsq]; omega

private theorem e8_orth_neg_def_and_even (v : PicDiv 8) (horth : inter v (antiCanonK 8) = 0) :
    inter v v ≤ 0 ∧ (inter v v = 0 → v.deg = 0 ∧ ∀ i : Fin 8, v.mult i = 0) ∧ 2 ∣ inter v v := by
  have h3d : 3 * v.deg = isum 8 v.mult := by
    rw [inter_antiCanonK_formula] at horth; omega
  have hcs := cauchy_schwarz_8 v.mult
  rw [← h3d] at hcs
  have h9 : (3 * v.deg) * (3 * v.deg) = 9 * (v.deg * v.deg) := by
    rw [Int.mul_assoc, Int.mul_left_comm v.deg 3 v.deg, ← Int.mul_assoc]; rfl
  rw [h9] at hcs
  have hdv : 0 ≤ v.deg * v.deg := sq_nonneg v.deg
  have hle0 : inter v v ≤ 0 := by
    dsimp [inter]; omega
  refine ⟨hle0, ?_, ?_⟩
  · intro hv0
    dsimp [inter] at hv0
    have hdeg0 : v.deg = 0 := by
      have hsq0 : v.deg * v.deg = 0 := by omega
      by_cases h : v.deg = 0
      · exact h
      · have hpos : 0 < v.deg * v.deg := by
          by_cases hp : 0 < v.deg
          · exact Int.mul_pos hp hp
          · have hn : 0 < -v.deg := by omega
            have h1 := Int.mul_pos hn hn
            have h2 : (-v.deg) * (-v.deg) = v.deg * v.deg := by
              rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            rwa [h2] at h1
        omega
    have hsum0 : isum 8 (fun i => v.mult i * v.mult i) = 0 := by
      rw [hdeg0] at hv0; omega
    refine ⟨hdeg0, ?_⟩
    intro i
    have hnonneg : ∀ j : Fin 8, 0 ≤ v.mult j * v.mult j := fun j => sq_nonneg (v.mult j)
    have h0 := hnonneg ⟨0, by decide⟩; have h1 := hnonneg ⟨1, by decide⟩
    have h2 := hnonneg ⟨2, by decide⟩; have h3 := hnonneg ⟨3, by decide⟩
    have h4 := hnonneg ⟨4, by decide⟩; have h5 := hnonneg ⟨5, by decide⟩
    have h6 := hnonneg ⟨6, by decide⟩; have h7 := hnonneg ⟨7, by decide⟩
    rw [isum_8] at hsum0
    have hsqi : v.mult i * v.mult i = 0 := by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
      | _ + 8 => omega
    by_cases h : v.mult i = 0
    · exact h
    · have hpos : 0 < v.mult i * v.mult i := by
        by_cases hp : 0 < v.mult i
        · exact Int.mul_pos hp hp
        · have hn : 0 < -v.mult i := by omega
          have ha := Int.mul_pos hn hn
          have hb : (-v.mult i) * (-v.mult i) = v.mult i * v.mult i := by
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rwa [hb] at ha
      omega
  · have h2 := two_dvd_inter_add_antiCanonK v
    rw [inter_add_right, horth, Int.add_zero] at h2
    exact h2

private theorem part3b_x8_invariants :
    inter (antiCanonK 8) (antiCanonK 8) = 1 ∧ chiRR (antiCanonK 8) = 2 ∧
    IsNumericallyAmpleDP 8 (picSmul 2 (antiCanonK 8)) ∧
    inter (picSmul 2 (antiCanonK 8)) (antiCanonK 8) = 2 ∧
    inter (picSmul 2 (antiCanonK 8)) (picSmul 2 (antiCanonK 8)) = 4 ∧
    chiRR (picSmul 2 (antiCanonK 8)) = 4 := by
  have hK8 := part2a_antiCanon_ample 8 (by decide) (by decide)
  have hself : inter (antiCanonK 8) (antiCanonK 8) = 1 := inter_antiCanonK_antiCanonK 8
  have h2K_K : inter (picSmul 2 (antiCanonK 8)) (antiCanonK 8) = 2 := by
    rw [inter_smul_left, hself]; rfl
  have h2K_2K : inter (picSmul 2 (antiCanonK 8)) (picSmul 2 (antiCanonK 8)) = 4 := by
    rw [inter_smul_left, inter_smul_right, hself]; rfl
  have h2K_amp : IsNumericallyAmpleDP 8 (picSmul 2 (antiCanonK 8)) := by
    refine ⟨by dsimp [picSmul, antiCanonK]; omega, by rw [h2K_2K]; omega, ?_⟩
    intro E hE
    rw [inter_smul_left, inter_comm, inter_antiCanonK_eq_neg_canonK, hE.2]; omega
  have h2K_chi : chiRR (picSmul 2 (antiCanonK 8)) = 4 := by
    have h := two_mul_chiRR_eq (picSmul 2 (antiCanonK 8))
    rw [inter_add_right, h2K_2K, h2K_K] at h
    omega
  exact ⟨hself, hK8.2, h2K_amp, h2K_K, h2K_2K, h2K_chi⟩

private theorem inter_lin_comb {k : Nat} (c1 c2 : Int) (X v : PicDiv k) :
    inter (picAdd (picSmul c1 X) v) (picAdd (picSmul c2 X) v) =
      c1 * (c2 * inter X X) + (c1 + c2) * inter v X + inter v v := by
  rw [inter_add_left, inter_add_right, inter_add_right,
      inter_smul_left, inter_smul_right, inter_smul_left, inter_smul_right,
      inter_comm X v, Int.add_mul]
  omega

private theorem part3b_x8_classification :
    ∀ D : PicDiv 8,
      (IsNumericallyAmpleDP 8 D → 1 ≤ inter D (antiCanonK 8)) ∧
      ((IsNumericallyAmpleDP 8 D ∧ inter D (antiCanonK 8) ≤ 2) ↔
        D = antiCanonK 8 ∨ D = picSmul 2 (antiCanonK 8)) := by
  intro D
  have hge1 : IsNumericallyAmpleDP 8 D → 1 ≤ inter D (antiCanonK 8) := by
    intro ⟨_, _, hm1⟩
    have h1 := hm1 (excE 8 0) (excE_isMinusOne 0)
    rw [inter_excE] at h1
    have h2 := hm1 (bertini8 0) (bertini8_isMinusOne 0)
    dsimp [bertini8] at h2
    rw [inter_add_right, inter_smul_right, inter_smul_right, inter_excE] at h2
    omega
  refine ⟨hge1, ?_⟩
  constructor
  · rintro ⟨hamp, hle2⟩
    let a := inter D (antiCanonK 8)
    have ha1 : 1 ≤ a := hge1 hamp
    have ha2 : a ≤ 2 := hle2
    let v : PicDiv 8 := picAdd D (picSmul (-a) (antiCanonK 8))
    have hK8 : inter (antiCanonK 8) (antiCanonK 8) = 1 := inter_antiCanonK_antiCanonK 8
    have horth : inter v (antiCanonK 8) = 0 := by
      dsimp [v]
      rw [inter_add_left, inter_smul_left, hK8]
      omega
    have hDeq : D = picAdd (picSmul a (antiCanonK 8)) v := by
      apply picDiv_ext
      · dsimp [v, picAdd, picSmul]; rw [Int.neg_mul]; omega
      · intro i; dsimp [v, picAdd, picSmul]; rw [Int.neg_mul]; omega
    have hDsq : inter D D = a * a + inter v v := by
      have hDD : inter D D = inter (picAdd (picSmul a (antiCanonK 8)) v) (picAdd (picSmul a (antiCanonK 8)) v) := by
        rw [← hDeq]
      rw [hDD, inter_lin_comb, hK8, horth, Int.mul_one]
      omega
    have ⟨hvle, hv0_imp, hveven⟩ := e8_orth_neg_def_and_even v horth
    have hpos := hamp.2.1
    rw [hDsq] at hpos
    by_cases ha_eq1 : a = 1
    · left
      have hv0 : inter v v = 0 := by rw [ha_eq1] at hpos; omega
      have ⟨hvd, hvm⟩ := hv0_imp hv0
      rw [hDeq, ha_eq1]
      apply picDiv_ext
      · dsimp [picAdd, picSmul]; rw [hvd]; omega
      · intro i; dsimp [picAdd, picSmul]; rw [hvm i]; omega
    · right
      have ha_eq2 : a = 2 := by omega
      rcases hveven with ⟨q, hq⟩
      have hv_cases : inter v v = 0 ∨ inter v v = -2 := by rw [ha_eq2] at hpos; omega
      rcases hv_cases with hv0 | hv2
      · have ⟨hvd, hvm⟩ := hv0_imp hv0
        rw [hDeq, ha_eq2]
        apply picDiv_ext
        · dsimp [picAdd, picSmul]; rw [hvd]; omega
        · intro i; dsimp [picAdd, picSmul]; rw [hvm i]; omega
      · -- E = -K_8 + v is a (-1)-class with D · E = 2 - 2 = 0, contradicting ampleness
        let E : PicDiv 8 := picAdd (picSmul 1 (antiCanonK 8)) v
        have hE_m1 : IsMinusOneClass E := by
          constructor
          · dsimp [E]
            rw [inter_lin_comb, hK8, horth, hv2]
            omega
          · dsimp [E]
            rw [inter_add_left, inter_smul_left, inter_comm (antiCanonK 8),
                inter_antiCanonK_eq_neg_canonK, inter_canonK_canonK 8]
            have hvK : inter v (canonK 8) = 0 := by
              have := inter_antiCanonK_eq_neg_canonK v; omega
            rw [hvK]; omega
        have hDE_pos := hamp.2.2 E hE_m1
        have hDE_zero : inter D E = 0 := by
          have hDE : inter D E = inter (picAdd (picSmul 2 (antiCanonK 8)) v) (picAdd (picSmul 1 (antiCanonK 8)) v) := by
            rw [hDeq, ha_eq2]
          rw [hDE, inter_lin_comb, hK8, horth, hv2]
          omega
        omega
  · rintro (rfl | rfl)
    · refine ⟨(part2a_antiCanon_ample 8 (by decide) (by decide)).1, ?_⟩
      rw [inter_antiCanonK_antiCanonK 8]; omega
    · refine ⟨part3b_x8_invariants.2.2.1, ?_⟩
      rw [part3b_x8_invariants.2.2.2.1]; omega

/-! ### Section 5: Part 4 — Breakdown at `k = 9` & Universal High-Degree Family -/

private theorem part4a_k9_breakdown :
    0 < (antiCanonK 9).deg ∧
    (∀ E : PicDiv 9, IsMinusOneClass E → 1 ≤ inter (antiCanonK 9) E) ∧
    inter (antiCanonK 9) (antiCanonK 9) = 0 ∧
    ¬ IsNumericallyAmpleDP 9 (antiCanonK 9) := by
  have hself : inter (antiCanonK 9) (antiCanonK 9) = 0 := inter_antiCanonK_antiCanonK 9
  refine ⟨by dsimp [antiCanonK]; omega, ?_, hself, ?_⟩
  · intro E hE
    rw [inter_comm, inter_antiCanonK_eq_neg_canonK, hE.2]; omega
  · intro hamp
    have := hamp.2.1
    rw [hself] at this; omega

private theorem part4b_universal_family :
    ∀ k : Nat, 1 ≤ k →
      0 < (ampleFamily k).deg ∧
      0 < inter (ampleFamily k) (ampleFamily k) ∧
      5 ≤ inter (ampleFamily k) (antiCanonK k) ∧
      4 ≤ chiRR (ampleFamily k) := by
  intro k hk
  have hdeg : 0 < (ampleFamily k).deg := by dsimp [ampleFamily]; omega
  have hsq : inter (ampleFamily k) (ampleFamily k) = ((k : Int) + 1) * ((k : Int) + 1) - (k : Int) := by
    dsimp [inter, ampleFamily]
    rw [isum_const, Int.mul_one]
  have hsq_pos : 0 < inter (ampleFamily k) (ampleFamily k) := by
    rw [hsq]
    have h1 : (k : Int) * (k : Int) ≥ 1 := by
      have hk' : (1 : Int) ≤ (k : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_left hk' (by omega : (0 : Int) ≤ (k : Int))
      omega
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have hK : inter (ampleFamily k) (antiCanonK k) = 2 * (k : Int) + 3 := by
    rw [inter_antiCanonK_formula]
    dsimp [ampleFamily]
    rw [isum_const, Int.mul_one]; omega
  have hK5 : 5 ≤ inter (ampleFamily k) (antiCanonK k) := by rw [hK]; omega
  exact ⟨hdeg, hsq_pos, hK5, chiRR_ge4_of_ample_antiK_ge4 hsq_pos (by omega)⟩

end OMA.P_mo_310427

theorem OMA.solution : type_of% @OMA.S_mo_310427.main :=
  ⟨OMA.P_mo_310427.part1a_picard_rr,
   OMA.P_mo_310427.part1b_cremona_invariance,
   OMA.P_mo_310427.part2a_antiCanon_ample,
   OMA.P_mo_310427.part2b_del_pezzo_threshold,
   OMA.P_mo_310427.part3a_x7_classification,
   OMA.P_mo_310427.part3a_x7_invariants,
   OMA.P_mo_310427.part3b_x8_classification,
   OMA.P_mo_310427.part3b_x8_invariants,
   OMA.P_mo_310427.part4a_k9_breakdown,
   OMA.P_mo_310427.part4b_universal_family⟩
