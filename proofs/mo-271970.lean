import OMAStatements.S_mo_271970

namespace OMA

open OMA.S_mo_271970

/-! ### 1. Finite sums, vectors, and permutations on `Fin k` -/

private theorem finSumInt_zero (k : Nat) : finSumInt (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih]
    rfl

private theorem finSumInt_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem finSumInt_add {k : Nat} (f g : Fin k → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Int.add_assoc, Int.add_assoc]
    apply congrArg (Int.add (finSumInt (fun i => f i.castSucc)))
    rw [← Int.add_assoc, Int.add_comm (finSumInt (fun i => g i.castSucc)) (f (Fin.last k)),
        Int.add_assoc]

private theorem finSumInt_sub {k : Nat} (f g : Fin k → Int) :
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc, Int.add_assoc]
    apply congrArg (Int.add (finSumInt (fun i => f i.castSucc)))
    rw [← Int.add_assoc, Int.add_comm (-finSumInt (fun i => g i.castSucc)) (f (Fin.last k)),
        Int.add_assoc]

private theorem finSumInt_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction k with
  | zero =>
    dsimp [finSumInt]
    exact (Int.mul_zero c).symm
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem finSumInt_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction k with
  | zero =>
    dsimp [finSumInt]
    exact (Int.zero_mul c).symm
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem finSumInt_comm {k l : Nat} (F : Fin k → Fin l → Int) :
    finSumInt (fun i => finSumInt (fun j => F i j)) =
      finSumInt (fun j => finSumInt (fun i => F i j)) := by
  induction k with
  | zero =>
    dsimp [finSumInt]
    exact (finSumInt_zero l).symm
  | succ k ih =>
    dsimp [finSumInt]
    rw [ih (fun i j => F i.castSucc j)]
    exact (finSumInt_add (fun j => finSumInt (fun i => F i.castSucc j))
      (fun j => F (Fin.last k) j)).symm

private theorem finSumInt_single {k : Nat} (i : Fin k) (v : Int) :
    finSumInt (fun j : Fin k => if j = i then v else 0) = v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    dsimp [finSumInt]
    refine Fin.lastCases ?_ ?_ i
    · have h0 : finSumInt (fun j : Fin k => if j.castSucc = Fin.last k then v else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero k
        · intro j
          have hne : j.castSucc ≠ Fin.last k := Fin.ne_of_lt j.isLt
          rw [if_neg hne]
      rw [h0, if_pos rfl, Int.zero_add]
    · intro i0
      have hne : Fin.last k ≠ i0.castSucc := (Fin.ne_of_lt i0.isLt).symm
      rw [if_neg hne, Int.add_zero]
      have hcongr :
          finSumInt (fun j : Fin k => if j.castSucc = i0.castSucc then v else 0) =
            finSumInt (fun j : Fin k => if j = i0 then v else 0) := by
        apply finSumInt_congr
        intro j
        by_cases hj : j = i0
        · rw [if_pos hj, if_pos (congrArg Fin.castSucc hj)]
        · rw [if_neg hj, if_neg (fun h => hj (Fin.castSucc_inj.mp h))]
      rw [hcongr, ih i0]

private theorem finSumInt_pair {k : Nat} {i j : Fin k} (hne : j ≠ i) (a b : Int) :
    finSumInt (fun t : Fin k => if t = i then a else if t = j then b else 0) = a + b := by
  have hsplit :
      finSumInt (fun t : Fin k => if t = i then a else if t = j then b else 0) =
        finSumInt (fun t : Fin k => (if t = i then a else 0) + (if t = j then b else 0)) := by
    apply finSumInt_congr
    intro t
    by_cases hti : t = i
    · subst hti
      rw [if_pos rfl, if_pos rfl, if_neg hne.symm, Int.add_zero]
    · rw [if_neg hti, if_neg hti, Int.zero_add]
  rw [hsplit, finSumInt_add, finSumInt_single, finSumInt_single]

private theorem finSumInt_update {k : Nat} (f : Fin k → Int) (p : Fin k) (v : Int) :
    finSumInt (fun j => if j = p then v else f j) + f p = finSumInt f + v := by
  have hdiff :
      finSumInt (fun j => (if j = p then v else f j) - f j) = v - f p := by
    have hc :
        finSumInt (fun j => (if j = p then v else f j) - f j) =
          finSumInt (fun j => if j = p then v - f p else 0) := by
      apply finSumInt_congr
      intro j
      by_cases hj : j = p
      · subst hj
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hj, if_neg hj, Int.sub_self]
    rw [hc, finSumInt_single]
  rw [finSumInt_sub] at hdiff
  calc
    finSumInt (fun j => if j = p then v else f j) + f p
        = (finSumInt (fun j => if j = p then v else f j) - finSumInt f) + finSumInt f + f p := by
            rw [Int.sub_add_cancel]
    _ = (v - f p) + finSumInt f + f p := by rw [hdiff]
    _ = finSumInt f + ((v - f p) + f p) := by
            rw [Int.add_comm (v - f p) (finSumInt f), Int.add_assoc]
    _ = finSumInt f + v := by rw [Int.sub_add_cancel]

private theorem finSumInt_perm {k : Nat} (f : Fin k → Int) (σ τ : Fin k → Fin k)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) :
    finSumInt (fun i => f (σ i)) = finSumInt f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumInt]
    let p : Fin (k + 1) := τ (Fin.last k)
    let σ' : Fin k → Fin k := fun i =>
      if h : σ i.castSucc = Fin.last k then
        ⟨(σ (Fin.last k)).val, by
          have hne : σ (Fin.last k) ≠ Fin.last k := by
            intro heq
            have h1 : τ (σ (Fin.last k)) = τ (σ i.castSucc) := by rw [heq, h]
            rw [hτσ, hτσ] at h1
            exact Fin.ne_of_lt i.isLt h1.symm
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ (Fin.last k)).isLt)
            (fun hv => hne (Fin.ext hv))⟩
      else
        ⟨(σ i.castSucc).val,
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ i.castSucc).isLt)
            (fun hv => h (Fin.ext hv))⟩
    let τ' : Fin k → Fin k := fun j =>
      if h : τ j.castSucc = Fin.last k then
        ⟨p.val, by
          have hne : p ≠ Fin.last k := by
            intro heq
            have h1 : σ p = σ (τ j.castSucc) := by rw [heq, h]
            rw [hστ, hστ] at h1
            exact Fin.ne_of_lt j.isLt h1.symm
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt)
            (fun hv => hne (Fin.ext hv))⟩
      else
        ⟨(τ j.castSucc).val,
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ j.castSucc).isLt)
            (fun hv => h (Fin.ext hv))⟩
    have hσ'τ' : ∀ j : Fin k, σ' (τ' j) = j := by
      intro j
      dsimp [σ', τ']
      by_cases hj : τ j.castSucc = Fin.last k
      · rw [dif_pos hj]
        have hp_lt : p.val < k := by
          have hne : p ≠ Fin.last k := by
            intro heq
            have h1 : σ p = σ (τ j.castSucc) := by rw [heq, hj]
            rw [hστ, hστ] at h1
            exact Fin.ne_of_lt j.isLt h1.symm
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun hv => hne (Fin.ext hv))
        have hcast : (⟨p.val, hp_lt⟩ : Fin k).castSucc = p := Fin.ext rfl
        have hsp : σ (⟨p.val, hp_lt⟩ : Fin k).castSucc = Fin.last k := by
          rw [hcast]
          exact hστ (Fin.last k)
        rw [dif_pos hsp]
        apply Fin.ext
        dsimp
        have : σ (Fin.last k) = j.castSucc := by
          rw [← hj, hστ]
        exact congrArg Fin.val this
      · rw [dif_neg hj]
        have hlt_j : (τ j.castSucc).val < k :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ j.castSucc).isLt) (fun hv => hj (Fin.ext hv))
        have hcast : (⟨(τ j.castSucc).val, hlt_j⟩ : Fin k).castSucc = τ j.castSucc := Fin.ext rfl
        have hne : σ (⟨(τ j.castSucc).val, hlt_j⟩ : Fin k).castSucc ≠ Fin.last k := by
          rw [hcast, hστ]
          exact Fin.ne_of_lt j.isLt
        rw [dif_neg hne]
        apply Fin.ext
        dsimp
        rw [hστ]
        rfl
    have hτ'σ' : ∀ i : Fin k, τ' (σ' i) = i := by
      intro i
      dsimp [σ', τ']
      by_cases hi : σ i.castSucc = Fin.last k
      · rw [dif_pos hi]
        have hlt_s : (σ (Fin.last k)).val < k := by
          have hne : σ (Fin.last k) ≠ Fin.last k := by
            intro heq
            have h1 : τ (σ (Fin.last k)) = τ (σ i.castSucc) := by rw [heq, hi]
            rw [hτσ, hτσ] at h1
            exact Fin.ne_of_lt i.isLt h1.symm
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ (Fin.last k)).isLt) (fun hv => hne (Fin.ext hv))
        have hcast : (⟨(σ (Fin.last k)).val, hlt_s⟩ : Fin k).castSucc = σ (Fin.last k) := Fin.ext rfl
        have hts : τ (⟨(σ (Fin.last k)).val, hlt_s⟩ : Fin k).castSucc = Fin.last k := by
          rw [hcast, hτσ]
        rw [dif_pos hts]
        apply Fin.ext
        dsimp [p]
        rw [← hi, hτσ]
        rfl
      · rw [dif_neg hi]
        have hlt_i : (σ i.castSucc).val < k :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ i.castSucc).isLt) (fun hv => hi (Fin.ext hv))
        have hcast : (⟨(σ i.castSucc).val, hlt_i⟩ : Fin k).castSucc = σ i.castSucc := Fin.ext rfl
        have hne : τ (⟨(σ i.castSucc).val, hlt_i⟩ : Fin k).castSucc ≠ Fin.last k := by
          rw [hcast, hτσ]
          exact Fin.ne_of_lt i.isLt
        rw [dif_neg hne]
        apply Fin.ext
        dsimp
        rw [hτσ]
        rfl
    by_cases hlast : σ (Fin.last k) = Fin.last k
    · have hcongr :
          finSumInt (fun i : Fin k => f (σ i.castSucc)) =
            finSumInt (fun i : Fin k => f (σ' i).castSucc) := by
        apply finSumInt_congr
        intro i
        have hne : σ i.castSucc ≠ Fin.last k := by
          intro h
          have h1 : τ (σ i.castSucc) = τ (σ (Fin.last k)) := by rw [h, hlast]
          rw [hτσ, hτσ] at h1
          exact Fin.ne_of_lt i.isLt h1
        dsimp [σ']
        rw [dif_neg hne]
        exact congrArg f (Fin.ext rfl)
      rw [hcongr, ih (fun j => f j.castSucc) σ' τ' hσ'τ' hτ'σ', hlast]
    · let q : Fin k := ⟨(σ (Fin.last k)).val,
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ (Fin.last k)).isLt)
          (fun hv => hlast (Fin.ext hv))⟩
      have hqcast : q.castSucc = σ (Fin.last k) := Fin.ext rfl
      have hcongr :
          finSumInt (fun i : Fin k => f (σ i.castSucc)) =
            finSumInt (fun i : Fin k =>
              if σ' i = q then f (Fin.last k) else f (σ' i).castSucc) := by
        apply finSumInt_congr
        intro i
        by_cases hi : σ i.castSucc = Fin.last k
        · have hσi : σ' i = q := by
            dsimp [σ', q]
            rw [dif_pos hi]
          rw [if_pos hσi, hi]
        · have hσi : σ' i ≠ q := by
            intro heq
            have h1 : (σ' i).castSucc = q.castSucc := congrArg Fin.castSucc heq
            have h2 : (σ' i).castSucc = σ i.castSucc := by
              dsimp [σ']
              rw [dif_neg hi]
              exact Fin.ext rfl
            rw [h2, hqcast] at h1
            have h3 : τ (σ i.castSucc) = τ (σ (Fin.last k)) := congrArg τ h1
            rw [hτσ, hτσ] at h3
            exact Fin.ne_of_lt i.isLt h3
          rw [if_neg hσi]
          have h2 : (σ' i).castSucc = σ i.castSucc := by
            dsimp [σ']
            rw [dif_neg hi]
            exact Fin.ext rfl
          rw [h2]
      rw [hcongr, ih (fun j => if j = q then f (Fin.last k) else f j.castSucc) σ' τ' hσ'τ' hτ'σ']
      rw [← hqcast]
      exact finSumInt_update (fun j => f j.castSucc) q (f (Fin.last k))

/-! ### 2. `finAny`, `FinGaloisGroup`, finite-order pigeonhole, and orbits -/

private theorem finAny_eq_true_iff {m : Nat} (p : Fin m → Bool) :
    finAny p = true ↔ ∃ i : Fin m, p i = true := by
  induction m with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    dsimp [finAny]
    constructor
    · intro h
      cases h1 : finAny (fun i : Fin m => p i.castSucc)
      · rw [h1, Bool.false_or] at h
        exact ⟨Fin.last m, h⟩
      · rcases (ih (fun i => p i.castSucc)).mp h1 with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases ?_ ?_ i hi
      · intro hlast
        rw [hlast, Bool.or_true]
      · intro i0 hi0
        have h1 : finAny (fun j : Fin m => p j.castSucc) = true :=
          (ih (fun j => p j.castSucc)).mpr ⟨i0, hi0⟩
        rw [h1, Bool.true_or]

private theorem finAny_eq_false_iff {m : Nat} (p : Fin m → Bool) :
    finAny p = false ↔ ∀ i : Fin m, p i = false := by
  constructor
  · intro h i
    cases hi : p i
    · rfl
    · have ht : finAny p = true := (finAny_eq_true_iff p).mpr ⟨i, hi⟩
      rw [h] at ht
      cases ht
  · intro h
    cases ha : finAny p
    · rfl
    · rcases (finAny_eq_true_iff p).mp ha with ⟨i, hi⟩
      rw [h i] at hi
      cases hi

private theorem g_mul_inv (G : FinGaloisGroup) (a : Fin G.m) : G.mul a (G.inv a) = G.one := by
  calc
    G.mul a (G.inv a)
        = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [G.inv_mul]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) := G.mul_assoc _ _ _
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by rw [G.mul_assoc]
    _ = G.mul (G.inv (G.inv a)) (G.mul G.one (G.inv a)) := by rw [G.inv_mul]
    _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.one_mul]
    _ = G.one := G.inv_mul _

private theorem g_mul_one (G : FinGaloisGroup) (a : Fin G.m) : G.mul a G.one = a := by
  calc
    G.mul a G.one = G.mul a (G.mul (G.inv a) a) := by rw [G.inv_mul]
    _ = G.mul (G.mul a (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [g_mul_inv]
    _ = a := G.one_mul _

private theorem g_inv_mul_eq (G : FinGaloisGroup) (a b : Fin G.m) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  calc
    G.inv (G.mul a b)
        = G.mul (G.inv (G.mul a b)) G.one := (g_mul_one G _).symm
    _ = G.mul (G.inv (G.mul a b)) (G.mul a (G.inv a)) := by rw [g_mul_inv]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a G.one) (G.inv a)) := by rw [g_mul_one]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a (G.mul b (G.inv b))) (G.inv a)) := by
          rw [g_mul_inv]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul (G.mul a b) (G.inv b)) (G.inv a)) := by
          rw [← G.mul_assoc a b (G.inv b)]
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) := by
          rw [G.mul_assoc]
    _ = G.mul (G.mul (G.inv (G.mul a b)) (G.mul a b)) (G.mul (G.inv b) (G.inv a)) :=
          (G.mul_assoc _ _ _).symm
    _ = G.mul G.one (G.mul (G.inv b) (G.inv a)) := by rw [G.inv_mul]
    _ = G.mul (G.inv b) (G.inv a) := G.one_mul _

private def gpow (G : FinGaloisGroup) (a : Fin G.m) : Nat → Fin G.m
  | 0 => G.one
  | k + 1 => G.mul (gpow G a k) a

private theorem gpow_add (G : FinGaloisGroup) (a : Fin G.m) (j k : Nat) :
    gpow G a (j + k) = G.mul (gpow G a j) (gpow G a k) := by
  induction k with
  | zero =>
    change gpow G a j = G.mul (gpow G a j) G.one
    exact (g_mul_one G _).symm
  | succ k ih =>
    change G.mul (gpow G a (j + k)) a = G.mul (gpow G a j) (G.mul (gpow G a k) a)
    rw [ih, G.mul_assoc]

/-- Constructive pigeonhole principle on `Fin (m + 1) → Fin m`. -/
private theorem pigeonhole_fin :
    ∀ {m : Nat} (f : Fin (m + 1) → Fin m),
      ∃ a b : Fin (m + 1), a.val < b.val ∧ f a = f b
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    by_cases hlast : ∃ i : Fin (m + 1), f i.castSucc = f (Fin.last (m + 1))
    · rcases hlast with ⟨i, hi⟩
      exact ⟨i.castSucc, Fin.last (m + 1), i.isLt, hi⟩
    · let g : Fin (m + 1) → Fin m := fun i =>
        if h : (f i.castSucc).val < (f (Fin.last (m + 1))).val then
          ⟨(f i.castSucc).val,
            Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (f (Fin.last (m + 1))).isLt)⟩
        else
          ⟨(f i.castSucc).val - 1, by
            have hne : (f i.castSucc).val ≠ (f (Fin.last (m + 1))).val := by
              intro heq
              exact hlast ⟨i, Fin.ext heq⟩
            have hgt : (f (Fin.last (m + 1))).val < (f i.castSucc).val :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) hne.symm
            have hpos : 0 < (f i.castSucc).val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
            have hlt1 : (f i.castSucc).val < 1 + m := by
              rw [Nat.add_comm 1 m]; exact (f i.castSucc).isLt
            exact Nat.sub_lt_left_of_lt_add hpos hlt1⟩
      rcases pigeonhole_fin g with ⟨a, b, hab, hgab⟩
      refine ⟨a.castSucc, b.castSucc, hab, ?_⟩
      have hne_a : (f a.castSucc).val ≠ (f (Fin.last (m + 1))).val := fun heq =>
        hlast ⟨a, Fin.ext heq⟩
      have hne_b : (f b.castSucc).val ≠ (f (Fin.last (m + 1))).val := fun heq =>
        hlast ⟨b, Fin.ext heq⟩
      have hval : (g a).val = (g b).val := congrArg Fin.val hgab
      dsimp [g] at hval
      by_cases ha : (f a.castSucc).val < (f (Fin.last (m + 1))).val
      · rw [dif_pos ha] at hval
        by_cases hb : (f b.castSucc).val < (f (Fin.last (m + 1))).val
        · rw [dif_pos hb] at hval
          exact Fin.ext hval
        · rw [dif_neg hb] at hval
          have hgt : (f (Fin.last (m + 1))).val < (f b.castSucc).val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb) hne_b.symm
          have hle : (f (Fin.last (m + 1))).val ≤ (f b.castSucc).val - 1 :=
            Nat.le_sub_one_of_lt hgt
          have hlt : (f a.castSucc).val < (f a.castSucc).val := by
            calc
              (f a.castSucc).val < (f (Fin.last (m + 1))).val := ha
              _ ≤ (f b.castSucc).val - 1 := hle
              _ = (f a.castSucc).val := hval.symm
          exact absurd hlt (Nat.lt_irrefl _)
      · rw [dif_neg ha] at hval
        by_cases hb : (f b.castSucc).val < (f (Fin.last (m + 1))).val
        · rw [dif_pos hb] at hval
          have hgt : (f (Fin.last (m + 1))).val < (f a.castSucc).val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt ha) hne_a.symm
          have hle : (f (Fin.last (m + 1))).val ≤ (f a.castSucc).val - 1 :=
            Nat.le_sub_one_of_lt hgt
          have hlt : (f b.castSucc).val < (f b.castSucc).val := by
            calc
              (f b.castSucc).val < (f (Fin.last (m + 1))).val := hb
              _ ≤ (f a.castSucc).val - 1 := hle
              _ = (f b.castSucc).val := hval
          exact absurd hlt (Nat.lt_irrefl _)
        · rw [dif_neg hb] at hval
          have hgt_a : (f (Fin.last (m + 1))).val < (f a.castSucc).val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt ha) hne_a.symm
          have hgt_b : (f (Fin.last (m + 1))).val < (f b.castSucc).val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb) hne_b.symm
          have ha1 : (f a.castSucc).val - 1 + 1 = (f a.castSucc).val :=
            Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_a)
          have hb1 : (f b.castSucc).val - 1 + 1 = (f b.castSucc).val :=
            Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_b)
          dsimp at hval
          apply Fin.ext
          rw [← ha1, ← hb1, hval]

private theorem gpow_finite_order (G : FinGaloisGroup) (h : Fin G.m) :
    ∃ k : Nat, 0 < k ∧ gpow G h k = G.one := by
  rcases pigeonhole_fin (fun i : Fin (G.m + 1) => gpow G h i.val) with ⟨a, b, hab, heq⟩
  refine ⟨b.val - a.val, Nat.sub_pos_of_lt hab, ?_⟩
  have hsplit : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le (Nat.le_of_lt hab)
  have h1 : G.mul (gpow G h a.val) (gpow G h (b.val - a.val)) = gpow G h a.val := by
    rw [← gpow_add, hsplit, heq]
  calc
    gpow G h (b.val - a.val)
        = G.mul G.one (gpow G h (b.val - a.val)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (gpow G h a.val)) (gpow G h a.val)) (gpow G h (b.val - a.val)) := by
          rw [G.inv_mul]
    _ = G.mul (G.inv (gpow G h a.val)) (G.mul (gpow G h a.val) (gpow G h (b.val - a.val))) :=
          G.mul_assoc _ _ _
    _ = G.mul (G.inv (gpow G h a.val)) (gpow G h a.val) := by rw [h1]
    _ = G.one := G.inv_mul _

private theorem sameOrbit_iff {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i j : Fin r) :
    sameOrbitBool D.perm i j = true ↔ ∃ g : Fin G.m, D.perm g i = j := by
  dsimp [sameOrbitBool]
  rw [finAny_eq_true_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, eq_of_beq hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, beq_iff_eq.mpr hg⟩

private theorem sameOrbit_refl {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : sameOrbitBool D.perm i i = true :=
  (sameOrbit_iff D i i).mpr ⟨G.one, D.perm_one i⟩

private theorem sameOrbit_symm_imp {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    {i j : Fin r} (h : sameOrbitBool D.perm i j = true) :
    sameOrbitBool D.perm j i = true := by
  rcases (sameOrbit_iff D i j).mp h with ⟨g, hg⟩
  refine (sameOrbit_iff D j i).mpr ⟨G.inv g, ?_⟩
  rw [← hg, ← D.perm_mul, G.inv_mul, D.perm_one]

private theorem sameOrbit_symm {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i j : Fin r) : sameOrbitBool D.perm i j = sameOrbitBool D.perm j i := by
  cases hij : sameOrbitBool D.perm i j
  · cases hji : sameOrbitBool D.perm j i
    · rfl
    · have := sameOrbit_symm_imp D hji
      rw [hij] at this
      cases this
  · exact (sameOrbit_symm_imp D hij).symm

private theorem sameOrbit_trans {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    {i j k : Fin r} (hij : sameOrbitBool D.perm i j = true)
    (hjk : sameOrbitBool D.perm j k = true) :
    sameOrbitBool D.perm i k = true := by
  rcases (sameOrbit_iff D i j).mp hij with ⟨g1, hg1⟩
  rcases (sameOrbit_iff D j k).mp hjk with ⟨g2, hg2⟩
  refine (sameOrbit_iff D i k).mpr ⟨G.mul g2 g1, ?_⟩
  rw [D.perm_mul, hg1, hg2]

private theorem sameOrbit_perm {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) (i j : Fin r) :
    sameOrbitBool D.perm i (D.perm g j) = sameOrbitBool D.perm i j := by
  cases h : sameOrbitBool D.perm i j
  · cases h2 : sameOrbitBool D.perm i (D.perm g j)
    · rfl
    · have h3 : sameOrbitBool D.perm (D.perm g j) j = true :=
        (sameOrbit_iff D _ _).mpr ⟨G.inv g, by rw [← D.perm_mul, G.inv_mul, D.perm_one]⟩
      have h4 := sameOrbit_trans D h2 h3
      rw [h] at h4
      cases h4
  · have h3 : sameOrbitBool D.perm j (D.perm g j) = true :=
      (sameOrbit_iff D _ _).mpr ⟨g, rfl⟩
    exact sameOrbit_trans D h h3

/-! ### 3. Linearity of `D.act`, `dot`, and `linComb` -/

private theorem act_zero {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) : D.act g (zeroVec n) = zeroVec n := by
  have h1 : vecAdd (zeroVec n) (zeroVec n) = zeroVec n := by
    funext t; exact Int.add_zero 0
  have h2 : D.act g (zeroVec n) = vecAdd (D.act g (zeroVec n)) (D.act g (zeroVec n)) := by
    conv_lhs => rw [← h1]
    exact D.act_add g (zeroVec n) (zeroVec n)
  funext t
  have ht : D.act g (zeroVec n) t = D.act g (zeroVec n) t + D.act g (zeroVec n) t :=
    congrFun h2 t
  have hsub : D.act g (zeroVec n) t - D.act g (zeroVec n) t =
      (D.act g (zeroVec n) t + D.act g (zeroVec n) t) - D.act g (zeroVec n) t :=
    congrArg (fun z => z - D.act g (zeroVec n) t) ht
  rw [Int.sub_self, Int.add_sub_cancel] at hsub
  exact hsub.symm

private theorem act_neg {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) (v : Fin n → Int) :
    D.act g (fun t => -v t) = fun t => -(D.act g v t) := by
  have h0 : vecAdd v (fun t => -v t) = zeroVec n := by
    funext t; exact Int.add_right_neg (v t)
  have h1 : vecAdd (D.act g v) (D.act g (fun t => -v t)) = zeroVec n := by
    rw [← D.act_add, h0, act_zero]
  funext t
  have ht : D.act g v t + D.act g (fun t => -v t) t = 0 := congrFun h1 t
  calc
    D.act g (fun t => -v t) t
        = 0 + D.act g (fun t => -v t) t := (Int.zero_add _).symm
    _ = (-(D.act g v t) + D.act g v t) + D.act g (fun t => -v t) t := by
          rw [Int.add_left_neg]
    _ = -(D.act g v t) + (D.act g v t + D.act g (fun t => -v t) t) := Int.add_assoc _ _ _
    _ = -(D.act g v t) + 0 := by rw [ht]
    _ = -(D.act g v t) := Int.add_zero _

private theorem act_sub {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) (u v : Fin n → Int) :
    D.act g (vecSub u v) = vecSub (D.act g u) (D.act g v) := by
  have hs : vecSub u v = vecAdd u (fun t => -v t) := by
    funext t; exact Int.sub_eq_add_neg
  rw [hs, D.act_add, act_neg]
  funext t
  exact Int.sub_eq_add_neg.symm

private theorem act_scale_nat {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) (k : Nat) (v : Fin n → Int) :
    D.act g (vecScale (Int.ofNat k) v) = vecScale (Int.ofNat k) (D.act g v) := by
  induction k with
  | zero =>
    have hz1 : vecScale (Int.ofNat 0) v = zeroVec n := by funext t; exact Int.zero_mul (v t)
    have hz2 : vecScale (Int.ofNat 0) (D.act g v) = zeroVec n := by
      funext t; exact Int.zero_mul (D.act g v t)
    rw [hz1, hz2, act_zero]
  | succ k ih =>
    have hs1 : vecScale (Int.ofNat (k + 1)) v = vecAdd (vecScale (Int.ofNat k) v) v := by
      funext t
      dsimp [vecScale, vecAdd]
      rw [Int.add_mul, Int.one_mul]
    have hs2 : vecScale (Int.ofNat (k + 1)) (D.act g v) =
        vecAdd (vecScale (Int.ofNat k) (D.act g v)) (D.act g v) := by
      funext t
      dsimp [vecScale, vecAdd]
      rw [Int.add_mul, Int.one_mul]
    rw [hs1, D.act_add, ih, hs2]

private theorem act_scale {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) (c : Int) (v : Fin n → Int) :
    D.act g (vecScale c v) = vecScale c (D.act g v) := by
  cases c with
  | ofNat k => exact act_scale_nat D g k v
  | negSucc k =>
    have hs1 : vecScale (Int.negSucc k) v = fun t => -(vecScale (Int.ofNat (k + 1)) v t) := by
      funext t
      dsimp [vecScale]
      change -(Int.ofNat (k + 1)) * v t = -(Int.ofNat (k + 1) * v t)
      exact Int.neg_mul _ _
    have hs2 : vecScale (Int.negSucc k) (D.act g v) =
        fun t => -(vecScale (Int.ofNat (k + 1)) (D.act g v) t) := by
      funext t
      dsimp [vecScale]
      change -(Int.ofNat (k + 1)) * D.act g v t = -(Int.ofNat (k + 1) * D.act g v t)
      exact Int.neg_mul _ _
    rw [hs1, act_neg, act_scale_nat, hs2]

private theorem act_finSum {G : FinGaloisGroup} {n r k : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) (F : Fin k → (Fin n → Int)) :
    D.act g (fun t => finSumInt (fun j => F j t)) =
      fun t => finSumInt (fun j => D.act g (F j) t) := by
  induction k with
  | zero =>
    exact act_zero D g
  | succ k ih =>
    have hsplit : (fun t => finSumInt (fun j : Fin (k + 1) => F j t)) =
        vecAdd (fun t => finSumInt (fun j : Fin k => F j.castSucc t)) (F (Fin.last k)) := by
      funext t; rfl
    rw [hsplit, D.act_add, ih (fun j => F j.castSucc)]
    funext t; rfl

private theorem act_linComb_coroot {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (g : Fin G.m) (c : Fin r → Int) :
    D.act g (linComb D.coroot c) = linComb D.coroot (fun j => c (D.perm (G.inv g) j)) := by
  have h1 : D.act g (linComb D.coroot c) =
      fun t => finSumInt (fun j => c j * D.coroot (D.perm g j) t) := by
    have hfs := act_finSum D g (fun j => vecScale (c j) (D.coroot j))
    change D.act g (fun t => finSumInt (fun j => vecScale (c j) (D.coroot j) t)) = _
    rw [hfs]
    funext t
    apply finSumInt_congr
    intro j
    rw [act_scale, D.act_coroot]
    rfl
  rw [h1]
  funext t
  have hστ : ∀ j : Fin r, D.perm (G.inv g) (D.perm g j) = j := by
    intro j; rw [← D.perm_mul, G.inv_mul, D.perm_one]
  have hτσ : ∀ j : Fin r, D.perm g (D.perm (G.inv g) j) = j := by
    intro j; rw [← D.perm_mul, g_mul_inv, D.perm_one]
  calc
    finSumInt (fun j => c j * D.coroot (D.perm g j) t)
        = finSumInt (fun j =>
            (fun u => c (D.perm (G.inv g) u) * D.coroot u t) (D.perm g j)) := by
          apply finSumInt_congr
          intro j
          dsimp only
          rw [hστ j]
    _ = finSumInt (fun u => c (D.perm (G.inv g) u) * D.coroot u t) :=
          finSumInt_perm (fun u => c (D.perm (G.inv g) u) * D.coroot u t)
            (D.perm g) (D.perm (G.inv g)) hτσ hστ

private theorem linComb_sub {k n : Nat} (v : Fin k → (Fin n → Int)) (c1 c2 : Fin k → Int) :
    vecSub (linComb v c1) (linComb v c2) = linComb v (fun j => c1 j - c2 j) := by
  funext t
  dsimp [vecSub, linComb]
  rw [← finSumInt_sub]
  apply finSumInt_congr
  intro j
  exact (Int.sub_mul (c1 j) (c2 j) (v j t)).symm

private theorem linComb_add {k n : Nat} (v : Fin k → (Fin n → Int)) (c1 c2 : Fin k → Int) :
    vecAdd (linComb v c1) (linComb v c2) = linComb v (fun j => c1 j + c2 j) := by
  funext t
  dsimp [vecAdd, linComb]
  rw [← finSumInt_add]
  apply finSumInt_congr
  intro j
  exact (Int.add_mul (c1 j) (c2 j) (v j t)).symm

private theorem linComb_scale {k n : Nat} (v : Fin k → (Fin n → Int)) (s : Int) (c : Fin k → Int) :
    vecScale s (linComb v c) = linComb v (fun j => s * c j) := by
  funext t
  dsimp [vecScale, linComb]
  rw [← finSumInt_mul_left]
  apply finSumInt_congr
  intro j
  exact (Int.mul_assoc s (c j) (v j t)).symm

private theorem coroot_coeff_unique {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    {c1 c2 : Fin r → Int} (h : linComb D.coroot c1 = linComb D.coroot c2) :
    ∀ i : Fin r, c1 i = c2 i := by
  have h0 : linComb D.coroot (fun j => c1 j - c2 j) = zeroVec n := by
    rw [← linComb_sub, h]
    funext t
    exact Int.sub_self _
  intro i
  have hi : c1 i - c2 i = 0 := D.coroot_indep (fun j => c1 j - c2 j) h0 i
  calc
    c1 i = (c1 i - c2 i) + c2 i := (Int.sub_add_cancel (c1 i) (c2 i)).symm
    _ = 0 + c2 i := by rw [hi]
    _ = c2 i := Int.zero_add _

private theorem galois_fixed_coeff_const {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) {c : Fin r → Int}
    (hfix : IsGaloisFixed D (linComb D.coroot c))
    {i j : Fin r} (horb : sameOrbitBool D.perm i j = true) :
    c i = c j := by
  rcases (sameOrbit_iff D i j).mp horb with ⟨g, hg⟩
  have hact : linComb D.coroot (fun k => c (D.perm (G.inv g) k)) = linComb D.coroot c := by
    rw [← act_linComb_coroot]
    exact hfix g
  have hj := coroot_coeff_unique D hact j
  have hinv : D.perm (G.inv g) j = i := by
    rw [← hg, ← D.perm_mul, G.inv_mul, D.perm_one]
  rw [hinv] at hj
  exact hj

private theorem dot_linComb {k n : Nat} (χ : Fin n → Int) (v : Fin k → (Fin n → Int))
    (c : Fin k → Int) :
    dot χ (linComb v c) = finSumInt (fun j => c j * dot χ (v j)) := by
  dsimp [dot, linComb]
  calc
    finSumInt (fun t => χ t * finSumInt (fun j => c j * v j t))
        = finSumInt (fun t => finSumInt (fun j => χ t * (c j * v j t))) := by
          apply finSumInt_congr
          intro t
          exact (finSumInt_mul_left (χ t) (fun j => c j * v j t)).symm
    _ = finSumInt (fun j => finSumInt (fun t => χ t * (c j * v j t))) := finSumInt_comm _
    _ = finSumInt (fun j => finSumInt (fun t => c j * (χ t * v j t))) := by
          apply finSumInt_congr
          intro j
          apply finSumInt_congr
          intro t
          rw [← Int.mul_assoc, Int.mul_comm (χ t) (c j), Int.mul_assoc]
    _ = finSumInt (fun j => c j * finSumInt (fun t => χ t * v j t)) := by
          apply finSumInt_congr
          intro j
          exact finSumInt_mul_left (c j) (fun t => χ t * v j t)

private theorem dot_add_left {n : Nat} (χ1 χ2 v : Fin n → Int) :
    dot (vecAdd χ1 χ2) v = dot χ1 v + dot χ2 v := by
  dsimp [dot, vecAdd]
  rw [← finSumInt_add]
  apply finSumInt_congr
  intro t
  exact Int.add_mul (χ1 t) (χ2 t) (v t)

private theorem dot_scale_right {n : Nat} (χ v : Fin n → Int) (s : Int) :
    dot χ (vecScale s v) = s * dot χ v := by
  dsimp [dot, vecScale]
  rw [← finSumInt_mul_left]
  apply finSumInt_congr
  intro t
  rw [← Int.mul_assoc, Int.mul_comm (χ t) s, Int.mul_assoc]

/-! ### 4. Orbit minimums and constructive representatives -/

private def isOrbitMin {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : Bool :=
  !(finAny (fun j => sameOrbitBool D.perm i j && decide (j.val < i.val)))

private def findOrbitMinAux {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : (k : Nat) → k ≤ r → Fin r
  | 0, _ => i
  | k + 1, hk =>
    let prev := findOrbitMinAux D i k (Nat.le_of_lt hk)
    let cur : Fin r := ⟨k, hk⟩
    if sameOrbitBool D.perm i cur && decide (cur.val < prev.val) then cur else prev

private theorem findOrbitMinAux_spec {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i : Fin r) :
    ∀ (k : Nat) (hk : k ≤ r),
      sameOrbitBool D.perm i (findOrbitMinAux D i k hk) = true ∧
      (∀ j : Fin r, j.val < k → sameOrbitBool D.perm i j = true →
        (findOrbitMinAux D i k hk).val ≤ j.val)
  | 0, _ => ⟨sameOrbit_refl D i, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    have ih := findOrbitMinAux_spec D i k (Nat.le_of_lt hk)
    dsimp [findOrbitMinAux]
    let prev := findOrbitMinAux D i k (Nat.le_of_lt hk)
    let cur : Fin r := ⟨k, hk⟩
    by_cases hcond : (sameOrbitBool D.perm i cur && decide (cur.val < prev.val)) = true
    · rw [if_pos hcond]
      have horb : sameOrbitBool D.perm i cur = true := (Bool.and_eq_true _ _).mp hcond |>.1
      have hlt : cur.val < prev.val := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond |>.2)
      refine ⟨horb, ?_⟩
      intro j hj hjorb
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
      · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih.2 j hjlt hjorb))
      · rw [hjeq]
    · have hfalse : (sameOrbitBool D.perm i cur && decide (cur.val < prev.val)) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [if_neg hcond]
      refine ⟨ih.1, ?_⟩
      intro j hj hjorb
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
      · exact ih.2 j hjlt hjorb
      · have hjcur : j = cur := Fin.ext hjeq
        rw [hjcur] at hjorb
        rw [hjorb, Bool.true_and] at hfalse
        have hnotlt : ¬ (cur.val < prev.val) := by
          intro hlt
          have hdec : decide (cur.val < prev.val) = true := decide_eq_true hlt
          rw [hdec] at hfalse
          cases hfalse
        rw [hjcur]
        exact Nat.le_of_not_lt hnotlt

private def orbitMin {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : Fin r :=
  findOrbitMinAux D i r (Nat.le_refl r)

private theorem orbitMin_sameOrbit {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i : Fin r) :
    sameOrbitBool D.perm i (orbitMin D i) = true :=
  (findOrbitMinAux_spec D i r (Nat.le_refl r)).1

private theorem orbitMin_le {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i j : Fin r) (h : sameOrbitBool D.perm i j = true) :
    (orbitMin D i).val ≤ j.val :=
  (findOrbitMinAux_spec D i r (Nat.le_refl r)).2 j j.isLt h

private theorem orbitMin_isOrbitMin {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i : Fin r) :
    isOrbitMin D (orbitMin D i) = true := by
  dsimp [isOrbitMin]
  have hf : finAny (fun j => sameOrbitBool D.perm (orbitMin D i) j &&
      decide (j.val < (orbitMin D i).val)) = false := by
    rw [finAny_eq_false_iff]
    intro j
    cases horb : sameOrbitBool D.perm (orbitMin D i) j
    · rfl
    · rw [Bool.true_and]
      have hle : (orbitMin D i).val ≤ j.val :=
        orbitMin_le D i j (sameOrbit_trans D (orbitMin_sameOrbit D i) horb)
      exact decide_eq_false (Nat.not_lt_of_ge hle)
  rw [hf]
  rfl

private theorem orbitMin_unique {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) {i k : Fin r}
    (horb : sameOrbitBool D.perm i k = true) (hmin : isOrbitMin D i = true) :
    i = orbitMin D k := by
  have hle1 : (orbitMin D k).val ≤ i.val :=
    orbitMin_le D k i (sameOrbit_symm_imp D horb)
  have hle2 : i.val ≤ (orbitMin D k).val := by
    dsimp [isOrbitMin] at hmin
    have hf : finAny (fun j => sameOrbitBool D.perm i j && decide (j.val < i.val)) = false := by
      cases hx : finAny (fun j => sameOrbitBool D.perm i j && decide (j.val < i.val))
      · rfl
      · rw [hx] at hmin; cases hmin
    have h1 := (finAny_eq_false_iff _).mp hf (orbitMin D k)
    have horb2 : sameOrbitBool D.perm i (orbitMin D k) = true :=
      sameOrbit_trans D horb (orbitMin_sameOrbit D k)
    rw [horb2, Bool.true_and] at h1
    exact Nat.le_of_not_lt (fun hlt => by rw [decide_eq_true hlt] at h1; cases h1)
  exact Fin.ext (Nat.le_antisymm hle2 hle1)

private theorem orbitMin_eq_of_sameOrbit {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) {i j : Fin r} (h : sameOrbitBool D.perm i j = true) :
    orbitMin D i = orbitMin D j :=
  orbitMin_unique D (sameOrbit_trans D (sameOrbit_symm_imp D (orbitMin_sameOrbit D i)) h)
    (orbitMin_isOrbitMin D i)

/-! ### 5. Part 1: Relative coroots, pairings, `ℤ`-lattice and `ℚ`-span equality -/

private theorem fullRelCoroot_fixed {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i : Fin r) :
    IsGaloisFixed D (fullRelCoroot D i) := by
  intro g
  dsimp [fullRelCoroot]
  rw [act_linComb_coroot]
  funext t
  dsimp [linComb]
  apply finSumInt_congr
  intro j
  rw [sameOrbit_perm]

private theorem fullRelCoroot_inAbs {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i : Fin r) :
    InAbsCorootLattice D (fullRelCoroot D i) :=
  ⟨fun j => if sameOrbitBool D.perm i j then 1 else 0, rfl⟩

private theorem fullRelCoroot_pairing {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i : Fin r) :
    (isTypeII D i = false ∧ dot (D.root i) (fullRelCoroot D i) = 2) ∨
    (isTypeII D i = true ∧ dot (D.root i) (redRelCoroot D i) = 2 ∧
      ∃ j : Fin r, sameOrbitBool D.perm i j = true ∧ j ≠ i ∧
        dot (vecAdd (D.root i) (D.root j)) (fullRelCoroot D i) = 2) := by
  rcases D.orbit_dichotomy i with hI | ⟨j, hjorb, hjne, huniq, hij, hji⟩
  · left
    have htype : isTypeII D i = false := by
      dsimp [isTypeII]
      rw [finAny_eq_false_iff]
      intro k
      cases horb : sameOrbitBool D.perm i k
      · rfl
      · by_cases hki : k = i
        · subst hki
          simp
        · have hne_b : (k != i) = true := bne_iff_ne.mpr hki
          have hdot : dot (D.root i) (D.coroot k) = 0 := hI k horb hki
          rw [Bool.true_and, hne_b, Bool.true_and, hdot]
          rfl
    have hdot : dot (D.root i) (fullRelCoroot D i) = 2 := by
      dsimp [fullRelCoroot]
      rw [dot_linComb]
      have hc :
          finSumInt (fun k => (if sameOrbitBool D.perm i k then (1 : Int) else 0) *
              dot (D.root i) (D.coroot k)) =
            finSumInt (fun k => if k = i then (2 : Int) else 0) := by
        apply finSumInt_congr
        intro k
        by_cases hki : k = i
        · subst hki
          rw [if_pos rfl, sameOrbit_refl, if_pos rfl, Int.one_mul, D.pairing_diag]
        · rw [if_neg hki]
          cases horb : sameOrbitBool D.perm i k
          · simp
          · rw [if_pos rfl, Int.one_mul, hI k horb hki]
      rw [hc, finSumInt_single]
    exact ⟨htype, hdot⟩
  · right
    have htype : isTypeII D i = true := by
      dsimp [isTypeII]
      rw [finAny_eq_true_iff]
      refine ⟨j, ?_⟩
      rw [hjorb, Bool.true_and, bne_iff_ne.mpr hjne, Bool.true_and, hij]
      rfl
    have hdot_i : dot (D.root i) (fullRelCoroot D i) = 1 := by
      dsimp [fullRelCoroot]
      rw [dot_linComb]
      have hc :
          finSumInt (fun k => (if sameOrbitBool D.perm i k then (1 : Int) else 0) *
              dot (D.root i) (D.coroot k)) =
            finSumInt (fun k => if k = i then (2 : Int) else if k = j then (-1 : Int) else 0) := by
        apply finSumInt_congr
        intro k
        by_cases hki : k = i
        · subst hki
          rw [if_pos rfl, sameOrbit_refl, if_pos rfl, Int.one_mul, D.pairing_diag]
        · rw [if_neg hki]
          by_cases hkj : k = j
          · subst hkj
            rw [if_pos rfl, hjorb, if_pos rfl, Int.one_mul, hij]
          · rw [if_neg hkj]
            cases horb : sameOrbitBool D.perm i k
            · simp
            · rcases huniq k horb with rfl | rfl
              · exact absurd rfl hki
              · exact absurd rfl hkj
      rw [hc, finSumInt_pair hjne]
      rfl
    have hdot_j : dot (D.root j) (fullRelCoroot D i) = 1 := by
      dsimp [fullRelCoroot]
      rw [dot_linComb]
      have hc :
          finSumInt (fun k => (if sameOrbitBool D.perm i k then (1 : Int) else 0) *
              dot (D.root j) (D.coroot k)) =
            finSumInt (fun k => if k = i then (-1 : Int) else if k = j then (2 : Int) else 0) := by
        apply finSumInt_congr
        intro k
        by_cases hki : k = i
        · subst hki
          rw [if_pos rfl, sameOrbit_refl, if_pos rfl, Int.one_mul, hji]
        · rw [if_neg hki]
          by_cases hkj : k = j
          · subst hkj
            rw [if_pos rfl, hjorb, if_pos rfl, Int.one_mul, D.pairing_diag]
          · rw [if_neg hkj]
            cases horb : sameOrbitBool D.perm i k
            · simp
            · rcases huniq k horb with rfl | rfl
              · exact absurd rfl hki
              · exact absurd rfl hkj
      rw [hc, finSumInt_pair hjne]
      rfl
    have hred : dot (D.root i) (redRelCoroot D i) = 2 := by
      dsimp [redRelCoroot]
      rw [htype, if_pos rfl, dot_scale_right, hdot_i]
      rfl
    have hsum : dot (vecAdd (D.root i) (D.root j)) (fullRelCoroot D i) = 2 := by
      rw [dot_add_left, hdot_i, hdot_j]
      rfl
    exact ⟨htype, hred, j, hjorb, hjne, hsum⟩

private theorem fullRel_subset_abs {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) {α : Fin n → Int}
    (h : InFullRelCorootLattice D α) : InAbsCorootLattice D α := by
  rcases h with ⟨c, rfl⟩
  refine ⟨fun k => finSumInt (fun i => c i * (if sameOrbitBool D.perm i k then 1 else 0)), ?_⟩
  funext t
  dsimp [linComb, fullRelCoroot]
  calc
    finSumInt (fun i => c i * finSumInt (fun k =>
        (if sameOrbitBool D.perm i k then (1 : Int) else 0) * D.coroot k t))
        = finSumInt (fun i => finSumInt (fun k =>
            c i * ((if sameOrbitBool D.perm i k then (1 : Int) else 0) * D.coroot k t))) := by
          apply finSumInt_congr
          intro i
          exact (finSumInt_mul_left (c i) _).symm
    _ = finSumInt (fun k => finSumInt (fun i =>
            c i * ((if sameOrbitBool D.perm i k then (1 : Int) else 0) * D.coroot k t))) :=
          finSumInt_comm _
    _ = finSumInt (fun k => finSumInt (fun i =>
            (c i * (if sameOrbitBool D.perm i k then (1 : Int) else 0)) * D.coroot k t)) := by
          apply finSumInt_congr
          intro k
          apply finSumInt_congr
          intro i
          exact (Int.mul_assoc _ _ _).symm
    _ = finSumInt (fun k =>
            finSumInt (fun i => c i * (if sameOrbitBool D.perm i k then (1 : Int) else 0)) *
              D.coroot k t) := by
          apply finSumInt_congr
          intro k
          exact finSumInt_mul_right _ (D.coroot k t)

private theorem redRel_subset_abs {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) {α : Fin n → Int}
    (h : InRedRelCorootLattice D α) : InAbsCorootLattice D α := by
  rcases h with ⟨c, rfl⟩
  apply fullRel_subset_abs D
  refine ⟨fun i => c i * (if isTypeII D i then 2 else 1), ?_⟩
  funext t
  dsimp [linComb, redRelCoroot, vecScale]
  apply finSumInt_congr
  intro i
  cases isTypeII D i
  · simp [Int.mul_one]
  · simp [vecScale, Int.mul_assoc]

private theorem abs_to_fullRel_of_fixed {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) {α : Fin n → Int}
    (hfix : IsGaloisFixed D α) (habs : InAbsCorootLattice D α) :
    InFullRelCorootLattice D α := by
  rcases habs with ⟨c, rfl⟩
  let c' : Fin r → Int := fun i => if isOrbitMin D i then c i else 0
  refine ⟨c', ?_⟩
  have hexp : linComb (fullRelCoroot D) c' =
      linComb D.coroot (fun k => finSumInt (fun i => c' i * (if sameOrbitBool D.perm i k then 1 else 0))) := by
    funext t
    dsimp [linComb, fullRelCoroot]
    calc
      finSumInt (fun i => c' i * finSumInt (fun k =>
          (if sameOrbitBool D.perm i k then (1 : Int) else 0) * D.coroot k t))
          = finSumInt (fun i => finSumInt (fun k =>
              c' i * ((if sameOrbitBool D.perm i k then (1 : Int) else 0) * D.coroot k t))) := by
            apply finSumInt_congr
            intro i
            exact (finSumInt_mul_left (c' i) _).symm
      _ = finSumInt (fun k => finSumInt (fun i =>
              c' i * ((if sameOrbitBool D.perm i k then (1 : Int) else 0) * D.coroot k t))) :=
            finSumInt_comm _
      _ = finSumInt (fun k => finSumInt (fun i =>
              (c' i * (if sameOrbitBool D.perm i k then (1 : Int) else 0)) * D.coroot k t)) := by
            apply finSumInt_congr
            intro k
            apply finSumInt_congr
            intro i
            exact (Int.mul_assoc _ _ _).symm
      _ = finSumInt (fun k =>
              finSumInt (fun i => c' i * (if sameOrbitBool D.perm i k then (1 : Int) else 0)) *
                D.coroot k t) := by
            apply finSumInt_congr
            intro k
            exact finSumInt_mul_right _ (D.coroot k t)
  rw [hexp]
  funext t
  dsimp [linComb]
  apply finSumInt_congr
  intro k
  have hcoeff :
      finSumInt (fun i => c' i * (if sameOrbitBool D.perm i k then 1 else 0)) = c k := by
    have hc :
        finSumInt (fun i => c' i * (if sameOrbitBool D.perm i k then 1 else 0)) =
          finSumInt (fun i => if i = orbitMin D k then c (orbitMin D k) else 0) := by
      apply finSumInt_congr
      intro i
      by_cases hi : i = orbitMin D k
      · subst hi
        have horb : sameOrbitBool D.perm (orbitMin D k) k = true :=
          sameOrbit_symm_imp D (orbitMin_sameOrbit D k)
        dsimp [c']
        rw [if_pos rfl, orbitMin_isOrbitMin D k, if_pos rfl, horb, if_pos rfl, Int.mul_one]
      · rw [if_neg hi]
        cases hmin : isOrbitMin D i
        · dsimp [c']
          rw [hmin, if_neg Bool.false_ne_true, Int.zero_mul]
        · cases horb : sameOrbitBool D.perm i k
          · simp
          · exact absurd (orbitMin_unique D horb hmin) hi
    rw [hc, finSumInt_single]
    exact (galois_fixed_coeff_const D hfix (orbitMin_sameOrbit D k)).symm
  rw [hcoeff]

private theorem fullRel_scale2_inRed {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) {α : Fin n → Int}
    (h : InFullRelCorootLattice D α) : InRedRelCorootLattice D (vecScale 2 α) := by
  rcases h with ⟨c, rfl⟩
  refine ⟨fun i => (if isTypeII D i then 1 else 2) * c i, ?_⟩
  funext t
  dsimp [vecScale, linComb, redRelCoroot]
  rw [← finSumInt_mul_left]
  apply finSumInt_congr
  intro i
  cases isTypeII D i
  · simp [Int.mul_assoc]
  · simp [vecScale, Int.one_mul, Int.mul_left_comm]

/-! ### 6. Part 2: Constructive Shapiro's lemma `H^1(Γ, Q^∨) = 0` -/

/-- Constructive finite choice on `Fin k` (stays inside `Prop`, zero `Classical.choice`). -/
private theorem fin_choice {α : Type} :
    ∀ {k : Nat} (P : Fin k → α → Prop),
      (∀ i : Fin k, ∃ a : α, P i a) →
      ∃ f : Fin k → α, ∀ i : Fin k, P i (f i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1, P, h => by
    rcases fin_choice (fun i : Fin k => P i.castSucc) (fun i => h i.castSucc) with ⟨f0, hf0⟩
    rcases h (Fin.last k) with ⟨alast, hlast⟩
    refine ⟨fun i =>
      if hlt : i.val < k then f0 ⟨i.val, hlt⟩ else alast, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · have hnot : ¬ ((Fin.last k).val < k) := Nat.lt_irrefl k
      dsimp only
      rw [dif_neg hnot]
      exact hlast
    · intro i0
      dsimp only
      have hlt : i0.castSucc.val < k := i0.isLt
      rw [dif_pos hlt]
      exact hf0 i0

private def findPermAux {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i0 i : Fin r) : (k : Nat) → k ≤ G.m → Fin G.m
  | 0, _ => G.one
  | k + 1, hk =>
    let cur : Fin G.m := ⟨k, hk⟩
    if D.perm cur i0 == i then cur else findPermAux D i0 i k (Nat.le_of_lt hk)

private theorem findPermAux_spec {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i0 i : Fin r) :
    ∀ (k : Nat) (hk : k ≤ G.m),
      (∃ g : Fin G.m, g.val < k ∧ D.perm g i0 = i) →
      D.perm (findPermAux D i0 i k hk) i0 = i
  | 0, _, ⟨g, hg, _⟩ => absurd hg (Nat.not_lt_zero _)
  | k + 1, hk, ⟨g, hg, hgi⟩ => by
    dsimp [findPermAux]
    let cur : Fin G.m := ⟨k, hk⟩
    by_cases hcur : (D.perm cur i0 == i) = true
    · rw [if_pos hcur]
      exact eq_of_beq hcur
    · rw [if_neg hcur]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hg) with hlt | heq
      · exact findPermAux_spec D i0 i k (Nat.le_of_lt hk) ⟨g, hlt, hgi⟩
      · have hgcur : g = cur := Fin.ext heq
        rw [hgcur] at hgi
        exact absurd (beq_iff_eq.mpr hgi) hcur

private def orbitRep {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : Fin G.m :=
  findPermAux D (orbitMin D i) i G.m (Nat.le_refl G.m)

private theorem orbitRep_spec {G : FinGaloisGroup} {n r : Nat}
    (D : QuasiSplitRootDatum G n r) (i : Fin r) :
    D.perm (orbitRep D i) (orbitMin D i) = i := by
  have horb : sameOrbitBool D.perm (orbitMin D i) i = true :=
    sameOrbit_symm_imp D (orbitMin_sameOrbit D i)
  rcases (sameOrbit_iff D (orbitMin D i) i).mp horb with ⟨g, hg⟩
  exact findPermAux_spec D (orbitMin D i) i G.m (Nat.le_refl G.m) ⟨g, g.isLt, hg⟩

private theorem part2_shapiro {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (x : Fin n → Int) (hcoc : ∀ g : Fin G.m, InAbsCorootLattice D (vecSub (D.act g x) x)) :
    ∃ x' : Fin n → Int, IsGaloisFixed D x' ∧ InAbsCorootLattice D (vecSub x x') := by
  rcases fin_choice (fun g c => vecSub (D.act g x) x = linComb D.coroot c) hcoc with ⟨C, hC⟩
  have hC_one : ∀ i : Fin r, C G.one i = 0 := by
    have h0 : linComb D.coroot (C G.one) = zeroVec n := by
      rw [← hC G.one, D.act_one]
      funext t
      exact Int.sub_self (x t)
    exact D.coroot_indep (C G.one) h0
  have hC_mul : ∀ (g1 g2 : Fin G.m) (i : Fin r),
      C (G.mul g1 g2) i = C g1 i + C g2 (D.perm (G.inv g1) i) := by
    intro g1 g2
    have heq : linComb D.coroot (C (G.mul g1 g2)) =
        linComb D.coroot (fun i => C g1 i + C g2 (D.perm (G.inv g1) i)) := by
      rw [← hC (G.mul g1 g2), ← linComb_add, ← act_linComb_coroot, ← hC g1, ← hC g2,
          act_sub, ← D.act_mul]
      funext t
      dsimp [vecSub, vecAdd]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.add_comm (D.act g1 x t + -x t), Int.add_assoc,
          ← Int.add_assoc (-D.act g1 x t), Int.add_left_neg, Int.zero_add]
    exact coroot_coeff_unique D heq
  have hC_stab : ∀ (h : Fin G.m) (i : Fin r), D.perm h i = i → C h i = 0 := by
    intro h i hfix_i
    have hinv_fix : D.perm (G.inv h) i = i := by
      calc
        D.perm (G.inv h) i = D.perm (G.inv h) (D.perm h i) := by rw [hfix_i]
        _ = D.perm (G.mul (G.inv h) h) i := (D.perm_mul _ _ _).symm
        _ = D.perm G.one i := by rw [G.inv_mul]
        _ = i := D.perm_one i
    have hpow_fix : ∀ k : Nat, D.perm (gpow G h k) i = i := by
      intro k
      induction k with
      | zero => exact D.perm_one i
      | succ k ih =>
        change D.perm (G.mul (gpow G h k) h) i = i
        rw [D.perm_mul, hfix_i, ih]
    have hpow_inv_fix : ∀ k : Nat, D.perm (G.inv (gpow G h k)) i = i := by
      intro k
      calc
        D.perm (G.inv (gpow G h k)) i
            = D.perm (G.inv (gpow G h k)) (D.perm (gpow G h k) i) := by rw [hpow_fix k]
        _ = D.perm (G.mul (G.inv (gpow G h k)) (gpow G h k)) i := (D.perm_mul _ _ _).symm
        _ = D.perm G.one i := by rw [G.inv_mul]
        _ = i := D.perm_one i
    have hC_pow : ∀ k : Nat, C (gpow G h k) i = Int.ofNat k * C h i := by
      intro k
      induction k with
      | zero =>
        change C G.one i = 0 * C h i
        rw [hC_one i, Int.zero_mul]
      | succ k ih =>
        change C (G.mul (gpow G h k) h) i = Int.ofNat (k + 1) * C h i
        rw [hC_mul, hpow_inv_fix k, ih]
        have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        rw [h1, Int.add_mul, Int.one_mul]
    rcases gpow_finite_order G h with ⟨k, hkpos, hkeq⟩
    have hzero : Int.ofNat k * C h i = 0 := by
      rw [← hC_pow k, hkeq, hC_one i]
    rcases Int.mul_eq_zero.mp hzero with hk0 | hch0
    · exfalso
      have : k = 0 := Int.ofNat.inj hk0
      rw [this] at hkpos
      exact Nat.lt_irrefl 0 hkpos
    · exact hch0
  have hC_indep_rep : ∀ (g1 g2 : Fin G.m) (i0 : Fin r),
      D.perm g1 i0 = D.perm g2 i0 → C g1 (D.perm g1 i0) = C g2 (D.perm g2 i0) := by
    intro g1 g2 i0 heq
    let h := G.mul (G.inv g1) g2
    have hstab : D.perm h i0 = i0 := by
      dsimp [h]
      rw [D.perm_mul, ← heq, ← D.perm_mul, G.inv_mul, D.perm_one]
    have hg2 : g2 = G.mul g1 h := by
      dsimp [h]
      rw [← G.mul_assoc, g_mul_inv, G.one_mul]
    have hinv_g1 : D.perm (G.inv g1) (D.perm g1 i0) = i0 := by
      rw [← D.perm_mul, G.inv_mul, D.perm_one]
    rw [← heq]
    conv_rhs => rw [hg2]
    rw [hC_mul g1 h (D.perm g1 i0), hinv_g1, hC_stab h i0 hstab, Int.add_zero]
  let y_coeff : Fin r → Int := fun i => -(C (orbitRep D i) i)
  have hcobound : ∀ (g : Fin G.m) (i : Fin r),
      C g i = y_coeff (D.perm (G.inv g) i) - y_coeff i := by
    intro g i
    let j := D.perm (G.inv g) i
    have horb_ij : sameOrbitBool D.perm i j = true :=
      (sameOrbit_iff D i j).mpr ⟨G.inv g, rfl⟩
    have hmin_eq : orbitMin D j = orbitMin D i :=
      (orbitMin_eq_of_sameOrbit D horb_ij).symm
    let i0 := orbitMin D i
    let g1 := orbitRep D i
    let g2 := G.mul g (orbitRep D j)
    have hp1 : D.perm g1 i0 = i := orbitRep_spec D i
    have hp2 : D.perm g2 i0 = i := by
      dsimp [g2, i0]
      rw [D.perm_mul, ← hmin_eq, orbitRep_spec D j]
      dsimp [j]
      rw [← D.perm_mul, g_mul_inv, D.perm_one]
    have hrep_eq : C g1 i = C g2 i := by
      have h := hC_indep_rep g1 g2 i0 (by rw [hp1, hp2])
      rw [hp1, hp2] at h
      exact h
    have hexp : C g2 i = C g i + C (orbitRep D j) j := hC_mul g (orbitRep D j) i
    rw [hexp] at hrep_eq
    dsimp [y_coeff]
    calc
      C g i = (C g i + C (orbitRep D j) j) - C (orbitRep D j) j := (Int.add_sub_cancel _ _).symm
      _ = C g1 i - C (orbitRep D j) j := by rw [← hrep_eq]
      _ = -(C (orbitRep D j) j) - -(C g1 i) := by
            rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_neg, Int.add_comm]
  let y := linComb D.coroot y_coeff
  let x' := vecSub x y
  refine ⟨x', ?_, ?_⟩
  · intro g
    have hact_y : vecSub (D.act g y) y = vecSub (D.act g x) x := by
      dsimp [y]
      rw [act_linComb_coroot, linComb_sub, hC g]
      funext t
      dsimp [linComb]
      apply finSumInt_congr
      intro i
      rw [hcobound g i]
    dsimp [x']
    rw [act_sub]
    funext t
    have ht : D.act g y t - y t = D.act g x t - x t := congrFun hact_y t
    dsimp [vecSub]
    calc
      D.act g x t - D.act g y t
          = (D.act g x t - x t) + x t - D.act g y t := by rw [Int.sub_add_cancel]
      _ = (D.act g y t - y t) + x t - D.act g y t := by rw [← ht]
      _ = x t - y t := by
            rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
                Int.add_comm (D.act g y t + -y t) (x t), Int.add_assoc,
                Int.add_comm (D.act g y t) (-y t), Int.add_assoc,
                Int.add_right_neg, Int.add_zero]
  · refine ⟨y_coeff, ?_⟩
    funext t
    dsimp [x', vecSub]
    rw [Int.sub_sub_self]

/-! ### 7. Part 3: Central split torus vanishing -/

private theorem part3_central {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (hcartan : ∀ c : Fin r → Int,
      (∀ i : Fin r, finSumInt (fun j => dot (D.root i) (D.coroot j) * c j) = 0) →
      ∀ j : Fin r, c j = 0)
    (α : Fin n → Int) (horth : ∀ i : Fin r, dot (D.root i) α = 0)
    (habs : InAbsCorootLattice D α) : α = zeroVec n := by
  rcases habs with ⟨c, rfl⟩
  have hc0 : ∀ j : Fin r, c j = 0 := by
    apply hcartan c
    intro i
    have hdot := horth i
    rw [dot_linComb] at hdot
    have hcomm :
        finSumInt (fun j => dot (D.root i) (D.coroot j) * c j) =
          finSumInt (fun j => c j * dot (D.root i) (D.coroot j)) := by
      apply finSumInt_congr
      intro j
      exact Int.mul_comm _ _
    rw [hcomm]
    exact hdot
  funext t
  dsimp [linComb, zeroVec]
  rw [finSumInt_congr (g := fun _ => 0)]
  · exact finSumInt_zero r
  · intro j
    rw [hc0 j, Int.zero_mul]

/-! ### 8. Part 4: Concrete quasi-split `SU_3` (`^2 A_2`) witness -/

private def su3Datum : QuasiSplitRootDatum z2Group 3 2 where
  root := su3Simple
  coroot := su3Simple
  act := su3Act
  perm := su3Perm
  pairing_diag := by
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => rfl
    | 1, _ => rfl
  coroot_indep := by
    intro c h0
    have h_0 : linComb su3Simple c ⟨0, by decide⟩ = 0 := congrFun h0 ⟨0, by decide⟩
    have h_2 : linComb su3Simple c ⟨2, by decide⟩ = 0 := congrFun h0 ⟨2, by decide⟩
    have hev0 : linComb su3Simple c ⟨0, by decide⟩ =
        0 + c ⟨0, by decide⟩ * 1 + c ⟨1, by decide⟩ * 0 := rfl
    have hev2 : linComb su3Simple c ⟨2, by decide⟩ =
        0 + c ⟨0, by decide⟩ * 0 + c ⟨1, by decide⟩ * (-1) := rfl
    rw [hev0, Int.zero_add, Int.mul_one, Int.mul_zero, Int.add_zero] at h_0
    rw [hev2, Int.zero_add, Int.mul_zero, Int.zero_add, Int.mul_neg, Int.mul_one] at h_2
    have hc1 : c ⟨1, by decide⟩ = 0 := by
      calc
        c ⟨1, by decide⟩ = -(-(c ⟨1, by decide⟩)) := (Int.neg_neg _).symm
        _ = -0 := by rw [h_2]
        _ = 0 := rfl
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => exact h_0
    | 1, _ => exact hc1
  act_add := by
    intro g u v
    rcases g with ⟨gv, hgv⟩
    match gv, hgv with
    | 0, _ => rfl
    | 1, _ =>
      funext t
      rcases t with ⟨tv, htv⟩
      match tv, htv with
      | 0, _ => exact Int.neg_add
      | 1, _ => exact Int.neg_add
      | 2, _ => exact Int.neg_add
  act_one := by
    intro v; rfl
  act_mul := by
    intro g h v
    rcases g with ⟨gv, hgv⟩
    rcases h with ⟨hv, hhv⟩
    match gv, hgv, hv, hhv with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ =>
      funext t
      rcases t with ⟨tv, htv⟩
      match tv, htv with
      | 0, _ => dsimp [su3Act, z2Group]; exact (Int.neg_neg (v ⟨0, by decide⟩)).symm
      | 1, _ => dsimp [su3Act, z2Group]; exact (Int.neg_neg (v ⟨1, by decide⟩)).symm
      | 2, _ => dsimp [su3Act, z2Group]; exact (Int.neg_neg (v ⟨2, by decide⟩)).symm
  perm_one := by decide
  perm_mul := by decide
  act_coroot := by
    intro g i
    rcases g with ⟨gv, hgv⟩
    rcases i with ⟨iv, hiv⟩
    match gv, hgv, iv, hiv with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ =>
      funext t
      rcases t with ⟨tv, htv⟩
      match tv, htv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    | 1, _, 1, _ =>
      funext t
      rcases t with ⟨tv, htv⟩
      match tv, htv with
      | 0, _ => dsimp [su3Act, su3Simple, su3Perm]; rfl
      | 1, _ => dsimp [su3Act, su3Simple, su3Perm]; rfl
      | 2, _ => dsimp [su3Act, su3Simple, su3Perm]; rfl
  orbit_dichotomy := by
    intro i
    right
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      refine ⟨⟨1, by decide⟩, (by dsimp [sameOrbitBool, finAny, su3Perm]; rfl),
        (fun h => by cases h), ?_, rfl, rfl⟩
      intro k _
      rcases k with ⟨kv, hkv⟩
      match kv, hkv with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr rfl
    | 1, _ =>
      refine ⟨⟨0, by decide⟩, (by dsimp [sameOrbitBool, finAny, su3Perm]; rfl),
        (fun h => by cases h), ?_, rfl, rfl⟩
      intro k _
      rcases k with ⟨kv, hkv⟩
      match kv, hkv with
      | 0, _ => exact Or.inr rfl
      | 1, _ => exact Or.inl rfl

private theorem part4_su3 :
    ∃ D : QuasiSplitRootDatum z2Group 3 2,
      (∀ i, D.root i = su3Simple i) ∧ (∀ i, D.coroot i = su3Simple i) ∧
      (∀ g v, D.act g v = su3Act g v) ∧ (∀ g i, D.perm g i = su3Perm g i) ∧
      IsGaloisFixed D su3Eta ∧
      InAbsCorootLattice D su3Eta ∧
      InFullRelCorootLattice D su3Eta ∧
      ¬ InRedRelCorootLattice D su3Eta ∧
      InRedRelCorootLattice D (vecScale 2 su3Eta) := by
  refine ⟨su3Datum, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rcases g with ⟨gv, hgv⟩
    match gv, hgv with
    | 0, _ => rfl
    | 1, _ =>
      funext t
      rcases t with ⟨tv, htv⟩
      match tv, htv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
  · refine ⟨fun _ => 1, ?_⟩
    funext t
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · refine ⟨fun i => if i.val = 0 then 1 else 0, ?_⟩
    funext t
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · rintro ⟨c, hc⟩
    have h0 : su3Eta ⟨0, by decide⟩ = linComb (redRelCoroot su3Datum) c ⟨0, by decide⟩ :=
      congrFun hc ⟨0, by decide⟩
    have hr0 : redRelCoroot su3Datum ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 := rfl
    have hr1 : redRelCoroot su3Datum ⟨1, by decide⟩ ⟨0, by decide⟩ = 2 := rfl
    have hval : linComb (redRelCoroot su3Datum) c ⟨0, by decide⟩ =
        c ⟨0, by decide⟩ * 2 + c ⟨1, by decide⟩ * 2 := by
      change 0 + c ⟨0, by decide⟩ * redRelCoroot su3Datum ⟨0, by decide⟩ ⟨0, by decide⟩ +
          c ⟨1, by decide⟩ * redRelCoroot su3Datum ⟨1, by decide⟩ ⟨0, by decide⟩ = _
      rw [hr0, hr1, Int.zero_add]
    rw [hval] at h0
    have heven : (1 : Int) = 2 * (c ⟨0, by decide⟩ + c ⟨1, by decide⟩) := by
      calc
        (1 : Int) = c ⟨0, by decide⟩ * 2 + c ⟨1, by decide⟩ * 2 := h0
        _ = (c ⟨0, by decide⟩ + c ⟨1, by decide⟩) * 2 := (Int.add_mul _ _ 2).symm
        _ = 2 * (c ⟨0, by decide⟩ + c ⟨1, by decide⟩) := Int.mul_comm _ 2
    have hmod : ((1 : Int) % 2) = (2 * (c ⟨0, by decide⟩ + c ⟨1, by decide⟩)) % 2 :=
      congrArg (fun z => z % 2) heven
    rw [Int.mul_emod_right] at hmod
    cases hmod
  · refine ⟨fun i => if i.val = 0 then 1 else 0, ?_⟩
    funext t
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

/-! ### 9. Final assembly -/

end OMA

open OMA OMA.S_mo_271970 in
theorem OMA.solution : type_of% @OMA.S_mo_271970.main := by
  refine ⟨?_, ?_, ?_, part4_su3⟩
  · intro G n r D
    refine ⟨?_, ?_⟩
    · intro i
      exact ⟨fullRelCoroot_fixed D i, fullRelCoroot_inAbs D i, fullRelCoroot_pairing D i⟩
    · intro α hfix
      have hiff : InAbsCorootLattice D α ↔ InFullRelCorootLattice D α :=
        ⟨abs_to_fullRel_of_fixed D hfix, fullRel_subset_abs D⟩
      have h2 : InAbsCorootLattice D α → InRedRelCorootLattice D (vecScale 2 α) :=
        fun habs => fullRel_scale2_inRed D (hiff.mp habs)
      have hrat :
          (∃ d : Nat, 0 < d ∧ InAbsCorootLattice D (vecScale (Int.ofNat d) α)) ↔
          (∃ d : Nat, 0 < d ∧ InRedRelCorootLattice D (vecScale (Int.ofNat d) α)) := by
        constructor
        · rintro ⟨d, hdpos, hdabs⟩
          have hdfix : IsGaloisFixed D (vecScale (Int.ofNat d) α) := by
            intro g
            rw [act_scale, hfix g]
          have h2d := fullRel_scale2_inRed D (abs_to_fullRel_of_fixed D hdfix hdabs)
          refine ⟨2 * d, Nat.mul_pos (by decide) hdpos, ?_⟩
          have hsc : vecScale (Int.ofNat (2 * d)) α = vecScale 2 (vecScale (Int.ofNat d) α) := by
            funext t
            dsimp [vecScale]
            exact Int.mul_assoc 2 (Int.ofNat d) (α t)
          rw [hsc]
          exact h2d
        · rintro ⟨d, hdpos, hdred⟩
          exact ⟨d, hdpos, redRel_subset_abs D hdred⟩
      exact ⟨hiff, h2, hrat⟩
  · intro G n r D
    refine ⟨part2_shapiro D, ?_⟩
    intro x1 x2 hx1 hx2
    have hfix_sub : IsGaloisFixed D (vecSub x1 x2) := by
      intro g
      rw [act_sub, hx1 g, hx2 g]
    exact ⟨abs_to_fullRel_of_fixed D hfix_sub, fullRel_subset_abs D⟩
  · intro G n r D hcartan α horth habs
    exact part3_central D hcartan α horth habs


