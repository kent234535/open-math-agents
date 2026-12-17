import OMAStatements.S_mo_365501

open OMA.S_mo_365501

-- ============================================================================
-- Helper Lemmas for Group Actions
-- ============================================================================

private lemma gGroup_act_one {G A : Type*} [Group G] [Group A] (ga : GGroup G A) (g : G) :
    ga.act g 1 = 1 := by
  have h := ga.act_mul g 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

private lemma gGroup_act_inv {G A : Type*} [Group G] [Group A] (ga : GGroup G A) (g : G) (a : A) :
    ga.act g a⁻¹ = (ga.act g a)⁻¹ := by
  have h := ga.act_mul g a a⁻¹
  rw [mul_inv_cancel, gGroup_act_one] at h
  exact mul_left_cancel (h.symm.trans (mul_inv_cancel (ga.act g a)).symm)

private lemma nAct_one {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (n : N) : cm.nAct n 1 = 1 := by
  have h := cm.nAct_mul n 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

private lemma nAct_inv {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (n : N) (m : M) : cm.nAct n m⁻¹ = (cm.nAct n m)⁻¹ := by
  have h := cm.nAct_mul n m m⁻¹
  rw [mul_inv_cancel, nAct_one] at h
  exact mul_left_cancel (h.symm.trans (mul_inv_cancel (cm.nAct n m)).symm)

-- ============================================================================
-- Part 1: Section Groupoid of a Group Extension
-- ============================================================================

private def sectionAutEquivH0 {E G : Type} [Group E] [Group G]
    (p : E →* G) (s₀ : SectionObj p) :
    SectionAut s₀ ≃* NonAbelianH0 (sectionGGroup s₀) where
  toFun x := ⟨x.1, fun g => Subtype.ext (by
    change s₀.1 g * x.1.1 * (s₀.1 g)⁻¹ = x.1.1
    have h := x.2 g
    calc s₀.1 g * x.1.1 * (s₀.1 g)⁻¹
        = (x.1.1 * s₀.1 g * x.1.1⁻¹) * x.1.1 * (s₀.1 g)⁻¹ := by rw [h]
      _ = x.1.1 := by simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one])⟩
  invFun a := ⟨a.1, fun g => by
    have h : s₀.1 g * a.1.1 * (s₀.1 g)⁻¹ = a.1.1 := congrArg Subtype.val (a.2 g)
    calc a.1.1 * s₀.1 g * a.1.1⁻¹
        = (s₀.1 g * a.1.1 * (s₀.1 g)⁻¹) * s₀.1 g * a.1.1⁻¹ := by rw [h]
      _ = s₀.1 g := by simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private def sectionToZ1 {E G : Type} [Group E] [Group G]
    {p : E →* G} (s₀ : SectionObj p) (s : SectionObj p) :
    NonAbelianZ1 (sectionGGroup s₀) :=
  ⟨fun g => ⟨s.1 g * (s₀.1 g)⁻¹, by rw [map_mul, map_inv, s.2 g, s₀.2 g, mul_inv_cancel]⟩,
   fun g h => Subtype.ext (by
     change s.1 (g * h) * (s₀.1 (g * h))⁻¹ =
       (s.1 g * (s₀.1 g)⁻¹) * (s₀.1 g * (s.1 h * (s₀.1 h)⁻¹) * (s₀.1 g)⁻¹)
     rw [map_mul, map_mul, mul_inv_rev]
     simp only [mul_assoc, inv_mul_cancel_left])⟩

private def z1ToSection {E G : Type} [Group E] [Group G]
    {p : E →* G} (s₀ : SectionObj p) (c : NonAbelianZ1 (sectionGGroup s₀)) :
    SectionObj p :=
  ⟨{ toFun := fun g => (c.1 g).1 * s₀.1 g
     map_one' := by
       have h1 : (c.1 1).1 = 1 := by
         have hc := congrArg Subtype.val (c.2 1 1)
         change (c.1 (1 * 1)).1 = (c.1 1).1 * (s₀.1 1 * (c.1 1).1 * (s₀.1 1)⁻¹) at hc
         rw [mul_one, map_one, inv_one, one_mul, mul_one] at hc
         exact mul_left_cancel (hc.symm.trans (mul_one _).symm)
       rw [h1, map_one, mul_one]
     map_mul' := fun g h => by
       have hc : (c.1 (g * h)).1 = (c.1 g).1 * (s₀.1 g * (c.1 h).1 * (s₀.1 g)⁻¹) :=
         congrArg Subtype.val (c.2 g h)
       rw [hc, map_mul]
       simp only [mul_assoc, inv_mul_cancel_left] },
   fun g => by
     change p ((c.1 g).1 * s₀.1 g) = g
     rw [map_mul, (c.1 g).2, s₀.2 g, one_mul]⟩

private lemma sectionPi0_equiv_h1 {E G : Type} [Group E] [Group G]
    (p : E →* G) (s₀ : SectionObj p) :
    ∃ e : SectionPi0 p ≃ NonAbelianH1 (sectionGGroup s₀),
      e (Quotient.mk (sectionPi0Setoid p) s₀) = nonAbelianH1Base (sectionGGroup s₀) := by
  let toFun : SectionPi0 p → NonAbelianH1 (sectionGGroup s₀) :=
    Quotient.lift (fun s => Quotient.mk (nonAbelianH1Setoid (sectionGGroup s₀)) (sectionToZ1 s₀ s))
      (fun s₁ s₂ ⟨⟨a, ha⟩⟩ => Quotient.sound ⟨a, fun g => Subtype.ext (by
        change s₂.1 g * (s₀.1 g)⁻¹ =
          a.1 * (s₁.1 g * (s₀.1 g)⁻¹) * (s₀.1 g * a.1 * (s₀.1 g)⁻¹)⁻¹
        rw [← ha g, mul_inv_rev, mul_inv_rev, inv_inv]
        simp only [mul_assoc, inv_mul_cancel_left])⟩)
  let invFun : NonAbelianH1 (sectionGGroup s₀) → SectionPi0 p :=
    Quotient.lift (fun c => Quotient.mk (sectionPi0Setoid p) (z1ToSection s₀ c))
      (fun c₁ c₂ ⟨a, ha⟩ => Quotient.sound ⟨⟨a, fun g => by
        have hg : (c₂.1 g).1 = a.1 * (c₁.1 g).1 * (s₀.1 g * a.1 * (s₀.1 g)⁻¹)⁻¹ :=
          congrArg Subtype.val (ha g)
        change a.1 * ((c₁.1 g).1 * s₀.1 g) * a.1⁻¹ = (c₂.1 g).1 * s₀.1 g
        rw [hg, mul_inv_rev, mul_inv_rev, inv_inv]
        simp only [mul_assoc, inv_mul_cancel, mul_one]⟩⟩)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro x
    refine Quotient.inductionOn x fun s => congrArg (Quotient.mk _) (Subtype.ext ?_)
    ext g
    change s.1 g * (s₀.1 g)⁻¹ * s₀.1 g = s.1 g
    rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro y
    refine Quotient.inductionOn y fun c => congrArg (Quotient.mk _) (Subtype.ext ?_)
    funext g
    apply Subtype.ext
    change (c.1 g).1 * s₀.1 g * (s₀.1 g)⁻¹ = (c.1 g).1
    rw [mul_assoc, mul_inv_cancel, mul_one]
  · apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext g
    apply Subtype.ext
    change s₀.1 g * (s₀.1 g)⁻¹ = 1
    exact mul_inv_cancel _

-- ============================================================================
-- Part 2: Bar Cochain Complex (d ∘ d = 0) and Non-Connective Ω-Spectrum
-- ============================================================================

private lemma smul_altSum {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (g : G) :
    ∀ {m : ℕ} (u : Fin m → A), M.smul g (altSum u) = altSum (fun i => M.smul g (u i))
  | 0, _ => by
      have h := M.smul_add g 0 0
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | _ + 1, u => by
      have hneg : ∀ a : A, M.smul g (-a) = -M.smul g a := fun a => by
        have h0 : M.smul g 0 = 0 := by
          have h := M.smul_add g 0 0
          rw [add_zero] at h
          exact add_left_cancel (h.symm.trans (add_zero _).symm)
        have h := M.smul_add g a (-a)
        rw [add_neg_cancel, h0] at h
        exact add_left_cancel (h.symm.trans (add_neg_cancel _).symm)
      simp only [altSum, sub_eq_add_neg, M.smul_add, hneg, smul_altSum]

private lemma altSum_sub {A : Type*} [AddCommGroup A] :
    ∀ {m : ℕ} (u v : Fin m → A), altSum (fun i => u i - v i) = altSum u - altSum v
  | 0, _, _ => (sub_zero 0).symm
  | _ + 1, u, v => by
      simp only [altSum, altSum_sub]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, neg_add_rev, neg_neg]
      simp only [add_assoc]
      congr 1
      rw [add_comm (-v 0), add_assoc, add_comm (-altSum (fun i => u i.succ)) (-v 0),
        ← add_assoc]
      exact add_comm _ (-altSum (fun i => u i.succ))

private lemma double_altSum_zero {A : Type*} [AddCommGroup A] :
    ∀ {m : ℕ} (F : Fin (m + 1) → Fin m → A),
      (∀ (i j : Fin m), i.val ≤ j.val → F i.castSucc j = F j.succ i) →
      altSum (fun i => altSum (F i)) = 0
  | 0, _, _ => by simp only [altSum, sub_zero]
  | m + 1, F, hsym => by
      have h00 : F 0 0 = F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ 0 :=
        hsym 0 0 (Nat.le_refl 0)
      have hrow : (fun j : Fin m => F 0 j.succ) = (fun j : Fin m => F j.succ.succ 0) := by
        funext j
        exact hsym 0 j.succ (Nat.zero_le _)
      have hih : altSum (fun i : Fin (m + 1) => altSum (fun j : Fin m => F i.succ j.succ)) = 0 :=
        double_altSum_zero (fun i j => F i.succ j.succ) (fun i j hij =>
          hsym i.succ j.succ (Nat.succ_le_succ hij))
      have h1 : altSum (fun i : Fin (m + 1) => altSum (F i.succ)) =
          altSum (fun i : Fin (m + 1) => F i.succ 0) -
          altSum (fun i : Fin (m + 1) => altSum (fun j : Fin m => F i.succ j.succ)) := by
        have heq : (fun i : Fin (m + 1) => altSum (F i.succ)) =
            (fun i : Fin (m + 1) => F i.succ 0 - altSum (fun j : Fin m => F i.succ j.succ)) := by
          funext i; rfl
        rw [heq, altSum_sub]
      change (F 0 0 - altSum (fun j : Fin m => F 0 j.succ)) -
        altSum (fun i : Fin (m + 1) => altSum (F i.succ)) = 0
      rw [h1, hih, sub_zero]
      change (F 0 0 - altSum (fun j : Fin m => F 0 j.succ)) -
        (F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ 0 -
          altSum (fun j : Fin m => F j.succ.succ 0)) = 0
      rw [h00, hrow, sub_self]

private def doubleFaceTerm {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) {n : ℕ}
    (f : Cochain G A n) (g : Fin (n + 2) → G) (i : Fin (n + 3)) (j : Fin (n + 2)) : A :=
  if hi0 : i.val = 0 then
    M.smul (g ⟨0, Nat.zero_lt_succ (n + 1)⟩) (faceTerm M f (fun r => g r.succ) j)
  else if hin : i.val ≤ n + 1 then
    faceTerm M f (mergeTuple ⟨i.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hi0) Nat.zero_lt_one) hin⟩ g) j
  else
    faceTerm M f (fun r => g ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩) j

private lemma faceTerm_coboundary {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) {n : ℕ}
    (f : Cochain G A n) (g : Fin (n + 2) → G) (i : Fin (n + 3)) :
    faceTerm M (coboundary M f) g i = altSum (doubleFaceTerm M f g i) := by
  unfold faceTerm doubleFaceTerm
  split_ifs with hi0 hin
  · exact smul_altSum M _ _
  · rfl
  · rfl

private lemma doubleFaceTerm_symm {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) {n : ℕ}
    (f : Cochain G A n) (g : Fin (n + 2) → G) (i j : Fin (n + 2)) (hij : i.val ≤ j.val) :
    doubleFaceTerm M f g i.castSucc j = doubleFaceTerm M f g j.succ i := by
  have hi_lt : i.val < n + 2 := i.isLt
  have hj_lt : j.val < n + 2 := j.isLt
  by_cases hi0 : i.val = 0
  · -- Case i = 0
    have hlhs : doubleFaceTerm M f g i.castSucc j =
        M.smul (g ⟨0, Nat.zero_lt_succ (n + 1)⟩) (faceTerm M f (fun r => g r.succ) j) := by
      simp only [doubleFaceTerm, Fin.val_castSucc, hi0, ↓reduceDIte]
    rw [hlhs]
    by_cases hj0 : j.val = 0
    · -- Subcase i = 0, j = 0: both equal M.smul (g 0 * g 1) (f (r ↦ g (r+2)))
      have hj1 : j.succ.val = 1 := by simp [hj0]
      have hne0 : j.succ.val ≠ 0 := by omega
      have hle : j.succ.val ≤ n + 1 := by omega
      have hrhs : doubleFaceTerm M f g j.succ i =
          faceTerm M f (mergeTuple ⟨0, Nat.zero_lt_succ n⟩ g) i := by
        simp only [doubleFaceTerm, hne0, hle, ↓reduceDIte]
        have hidx : (⟨j.succ.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.zero_lt_one) hle⟩ : Fin (n + 1)) =
            ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by simp [hj0])
        rw [hidx]
      rw [hrhs]
      simp only [faceTerm, hj0, hi0, ↓reduceDIte, ← M.mul_smul]
      congr 1
    · by_cases hjn : j.val ≤ n
      · -- Subcase i = 0, 1 ≤ j ≤ n
        have hne0 : j.succ.val ≠ 0 := by simp
        have hle : j.succ.val ≤ n + 1 := by simp; omega
        have hrhs : doubleFaceTerm M f g j.succ i =
            faceTerm M f (mergeTuple ⟨j.val, by omega⟩ g) i := by
          simp only [doubleFaceTerm, hne0, hle, ↓reduceDIte]
          have hidx : (⟨j.succ.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.zero_lt_one) hle⟩ : Fin (n + 1)) =
              ⟨j.val, by omega⟩ := Fin.ext (by simp)
          rw [hidx]
        rw [hrhs]
        simp only [faceTerm, hi0, hj0, hjn, ↓reduceDIte]
        congr 1
        · simp only [mergeTuple]
          have hlt : 0 < j.val := by omega
          simp only [hlt, ↓reduceIte]
        · congr 1
          funext r
          simp only [mergeTuple, Fin.val_succ]
          by_cases hr1 : r.val < j.val - 1
          · have h1 : r.val + 1 < j.val := by omega
            simp only [hr1, h1, ↓reduceIte]
            exact congrArg g (Fin.ext (by simp))
          · by_cases hr2 : r.val = j.val - 1
            · have h0 : ¬ (j.val - 1 < j.val - 1) := by omega
              have h2 : j.val - 1 + 1 = j.val := by omega
              have h3 : ¬ (j.val < j.val) := by omega
              simp only [hr2, h0, h2, h3, ↓reduceIte]
              refine congrArg₂ (· * ·) (congrArg g (Fin.ext ?_)) (congrArg g (Fin.ext ?_))
              · simp only [Fin.val_succ]; omega
              · simp only [Fin.val_succ]
            · have h1 : ¬ (r.val + 1 < j.val) := by omega
              have h2 : ¬ (r.val + 1 = j.val) := by omega
              simp only [hr1, hr2, h1, h2, ↓reduceIte]
              exact congrArg g (Fin.ext (by simp))
      · -- Subcase i = 0, j = n + 1
        have hne0 : j.succ.val ≠ 0 := by simp
        have hnotle : ¬ (j.succ.val ≤ n + 1) := by simp; omega
        have hrhs : doubleFaceTerm M f g j.succ i =
            faceTerm M f (fun r => g ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩) i := by
          simp only [doubleFaceTerm, hne0, hnotle, ↓reduceDIte]
        rw [hrhs]
        simp only [faceTerm, hi0, hj0, hjn, ↓reduceDIte]
        congr 1
  · -- Case 1 ≤ i ≤ n + 1
    have hile : i.castSucc.val ≤ n + 1 := by simp only [Fin.val_castSucc]; omega
    have hi_ne0 : i.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; exact hi0
    have hlhs : doubleFaceTerm M f g i.castSucc j =
        faceTerm M f (mergeTuple ⟨i.val - 1, by omega⟩ g) j := by
      simp only [doubleFaceTerm, hi_ne0, hile, ↓reduceDIte]
      have hidx : (⟨i.castSucc.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hi_ne0) Nat.zero_lt_one) hile⟩ : Fin (n + 1)) =
          ⟨i.val - 1, by omega⟩ := Fin.ext (by simp)
      rw [hidx]
    rw [hlhs]
    have hj0 : j.val ≠ 0 := by omega
    by_cases hjn : j.val ≤ n
    · -- Subcase 1 ≤ i ≤ j ≤ n
      have hne0 : j.succ.val ≠ 0 := by simp
      have hle : j.succ.val ≤ n + 1 := by simp; omega
      have hrhs : doubleFaceTerm M f g j.succ i =
          faceTerm M f (mergeTuple ⟨j.val, by omega⟩ g) i := by
        simp only [doubleFaceTerm, hne0, hle, ↓reduceDIte]
        have hidx : (⟨j.succ.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.zero_lt_one) hle⟩ : Fin (n + 1)) =
            ⟨j.val, by omega⟩ := Fin.ext (by simp)
        rw [hidx]
      rw [hrhs]
      have hin : i.val ≤ n := by omega
      simp only [faceTerm, hj0, hjn, hi0, hin, ↓reduceDIte]
      congr 1
      funext r
      simp only [mergeTuple]
      by_cases hij_eq : i.val = j.val
      · -- Adjacent merge associativity: (g_{i-1} * g_i) * g_{i+1} = g_{i-1} * (g_i * g_{i+1})
        simp only [← hij_eq]
        by_cases hr1 : r.val < i.val - 1
        · have h2 : r.val < i.val := by omega
          simp only [hr1, h2, ↓reduceIte]
        · by_cases hr2 : r.val = i.val - 1
          · have h5 : i.val - 1 < i.val := by omega
            have h7 : i.val - 1 + 1 = i.val := by omega
            have h8 : ¬ (i.val - 1 < i.val - 1) := by omega
            have h11 : ¬ (i.val < i.val - 1) := by omega
            have h12 : ¬ (i.val = i.val - 1) := by omega
            have h13 : ¬ (i.val < i.val) := by omega
            simp only [hr2, h5, h7, h8, h11, h12, h13, ↓reduceIte]
            rw [mul_assoc]
          · have h5 : ¬ (r.val + 1 < i.val - 1) := by omega
            have h6 : ¬ (r.val + 1 = i.val - 1) := by omega
            have h7 : ¬ (r.val + 1 < i.val) := by omega
            have h8 : ¬ (r.val + 1 = i.val) := by omega
            simp only [hr1, hr2, h5, h6, h7, h8, ↓reduceIte]
      · -- Non-adjacent merges (i < j): disjoint indices commute
        have hij_lt : i.val < j.val := by omega
        by_cases hr1 : r.val < i.val - 1
        · have h1 : r.val < j.val - 1 := by omega
          have h2 : r.val < j.val := by omega
          simp only [hr1, h1, h2, ↓reduceIte]
        · by_cases hr2 : r.val = i.val - 1
          · have h1 : i.val - 1 < j.val - 1 := by omega
            have h2 : i.val - 1 < j.val := by omega
            have h3 : i.val - 1 + 1 < j.val := by omega
            have h4 : ¬ (i.val - 1 < i.val - 1) := by omega
            simp only [hr2, h1, h2, h3, h4, ↓reduceIte]
          · by_cases hr3 : r.val < j.val - 1
            · have h2 : r.val + 1 < j.val := by omega
              simp only [hr1, hr2, hr3, h2, ↓reduceIte]
            · by_cases hr4 : r.val = j.val - 1
              · have h0 : ¬ (j.val - 1 < j.val - 1) := by omega
                have h3 : ¬ (j.val - 1 < i.val - 1) := by omega
                have h4 : ¬ (j.val - 1 = i.val - 1) := by omega
                have h5 : ¬ (j.val < i.val - 1) := by omega
                have h6 : ¬ (j.val = i.val - 1) := by omega
                have h7 : ¬ (j.val < j.val) := by omega
                have h8 : j.val - 1 + 1 = j.val := by omega
                simp only [hr4, h0, h3, h4, h8, h5, h6, h7, ↓reduceIte]
              · have h3 : ¬ (r.val + 1 < i.val - 1) := by omega
                have h4 : ¬ (r.val + 1 = i.val - 1) := by omega
                have h5 : ¬ (r.val + 1 < j.val) := by omega
                have h6 : ¬ (r.val + 1 = j.val) := by omega
                simp only [hr1, hr2, hr3, hr4, h3, h4, h5, h6, ↓reduceIte]
    · -- Subcase 1 ≤ i ≤ n + 1, j = n + 1
      have hne0 : j.succ.val ≠ 0 := by simp
      have hnotle : ¬ (j.succ.val ≤ n + 1) := by simp; omega
      have hrhs : doubleFaceTerm M f g j.succ i =
          faceTerm M f (fun r => g ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩) i := by
        simp only [doubleFaceTerm, hne0, hnotle, ↓reduceDIte]
      rw [hrhs]
      by_cases hin : i.val ≤ n
      · simp only [faceTerm, hj0, hjn, hi0, hin, ↓reduceDIte]
        congr 1
      · -- i = n + 1, j = n + 1: dropping last after merging last two vs dropping last twice
        simp only [faceTerm, hj0, hjn, hi0, hin, ↓reduceDIte]
        congr 1
        funext r
        simp only [mergeTuple]
        have hlt : r.val < i.val - 1 := by omega
        simp only [hlt, ↓reduceIte]

private lemma coboundary_comp_coboundary {G A : Type*} [Group G] [AddCommGroup A]
    (M : GModule G A) {n : ℕ} (f : Cochain G A n) :
    coboundary M (coboundary M f) = 0 := by
  funext g
  change altSum (faceTerm M (coboundary M f) g) = 0
  have h : faceTerm M (coboundary M f) g = fun i => altSum (doubleFaceTerm M f g i) := by
    funext i
    exact faceTerm_coboundary M f g i
  rw [h]
  exact double_altSum_zero (doubleFaceTerm M f g) (doubleFaceTerm_symm M f g)

private def spectrumPiDeloop {G A : Type*} [Group G] [AddCommGroup A]
    (M : GModule G A) (n : ℕ) :
    ∀ k : ℕ, SpectrumPi M (n + 1) (k + 1) ≃+ SpectrumPi M n k
  | 0 =>
    { toFun := Quotient.lift (fun x => Quotient.mk (specPiSetoid M n 0) x) (by
        intro x y ⟨z, hz⟩
        exact Quotient.sound ⟨z, hz⟩)
      invFun := Quotient.lift (fun x => Quotient.mk (specPiSetoid M (n + 1) 1) x) (by
        intro x y ⟨z, hz⟩
        exact Quotient.sound ⟨z, hz⟩)
      left_inv := fun x => Quotient.inductionOn x fun _ => rfl
      right_inv := fun x => Quotient.inductionOn x fun _ => rfl
      map_add' := fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl }
  | k + 1 =>
    { toFun := Quotient.lift (fun x => Quotient.mk (specPiSetoid M n (k + 1)) x) (by
        intro x y ⟨z, hz⟩
        exact Quotient.sound ⟨z, hz⟩)
      invFun := Quotient.lift (fun x => Quotient.mk (specPiSetoid M (n + 1) (k + 2)) x) (by
        intro x y ⟨z, hz⟩
        exact Quotient.sound ⟨z, hz⟩)
      left_inv := fun x => Quotient.inductionOn x fun _ => rfl
      right_inv := fun x => Quotient.inductionOn x fun _ => rfl
      map_add' := fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl }

private def spectrumPiZeroEquivCohom {G A : Type*} [Group G] [AddCommGroup A]
    (M : GModule G A) (i : ℕ) :
    SpectrumPi M i 0 ≃+ GroupCohomology M i where
  toFun := Quotient.lift (fun x => Quotient.mk (cohomSetoid M i) x) (by
    intro x y ⟨z, hz⟩
    apply Quotient.sound
    cases i with
    | zero =>
        change x.1 - y.1 = (0 : Cochain G A 0) at hz
        exact Subtype.ext (sub_eq_zero.mp hz)
    | succ m => exact ⟨z, hz⟩)
  invFun := Quotient.lift (fun x => Quotient.mk (specPiSetoid M i 0) x) (by
    intro x y hxy
    apply Quotient.sound
    cases i with
    | zero =>
        subst hxy
        exact ⟨PUnit.unit, sub_self _⟩
    | succ m =>
        rcases hxy with ⟨u, hu⟩
        exact ⟨u, hu⟩)
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv x := Quotient.inductionOn x fun _ => rfl
  map_add' x y := Quotient.inductionOn₂ x y fun _ _ => rfl

private def spectrumPiEquivCohom {G A : Type*} [Group G] [AddCommGroup A]
    (M : GModule G A) :
    ∀ (n i : ℕ), i ≤ n → SpectrumPi M n (n - i) ≃+ GroupCohomology M i
  | 0, i, hi => by
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      exact spectrumPiZeroEquivCohom M 0
  | n + 1, i, hi => by
      by_cases heq : i = n + 1
      · subst heq
        rw [Nat.sub_self]
        exact spectrumPiZeroEquivCohom M (n + 1)
      · have hle : i ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi heq)
        have hsub : n + 1 - i = (n - i) + 1 := Nat.succ_sub hle
        rw [hsub]
        exact (spectrumPiDeloop M n (n - i)).trans (spectrumPiEquivCohom M n i hle)

-- ============================================================================
-- Part 3: Single-Loop-Space Analogue — G-Crossed Modules
-- ============================================================================

private lemma ker_central {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) {a : M} (ha : cm.bdry a = 1) (m : M) :
    a * m = m * a := by
  have hp := cm.peiffer a m
  rw [ha, cm.one_nAct] at hp
  calc a * m = a * m * a⁻¹ * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = m * a := by rw [← hp]

private lemma crossedH0_exists_commGroup {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) :
    ∃ inst : CommGroup (CrossedH0 cm),
      ∀ x y : CrossedH0 cm, (@Mul.mul _ inst.toMul x y).1 = x.1 * y.1 := by
  let inst : CommGroup (CrossedH0 cm) :=
    {
  mul x y := ⟨x.1 * y.1, map_mul cm.bdry x.1 y.1 |>.trans (by rw [x.2.1, y.2.1, mul_one]),
    fun g => by rw [cm.actM.act_mul, x.2.2 g, y.2.2 g]⟩
  one := ⟨1, map_one cm.bdry, fun g => gGroup_act_one cm.actM g⟩
  inv x := ⟨x.1⁻¹, map_inv cm.bdry x.1 |>.trans (by rw [x.2.1, inv_one]),
    fun g => by rw [gGroup_act_inv, x.2.2 g]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (inv_mul_cancel x.1)
  mul_comm x y := Subtype.ext (by
    have hp := cm.peiffer x.1 y.1
    rw [x.2.1, cm.one_nAct] at hp
    calc x.1 * y.1 = x.1 * y.1 * x.1⁻¹ * x.1 := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = y.1 * x.1 := by rw [← hp]) }
  exact ⟨inst, fun _ _ => rfl⟩

private def crossed1One {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) : Crossed1Cocycle cm :=
  ⟨(1, fun _ => 1),
    ⟨fun g => by rw [map_one, gGroup_act_one, inv_one, mul_one],
     fun g _ => by rw [gGroup_act_one, mul_one]⟩⟩

private def crossed1Inv {G M N : Type*} [Group G] [Group M] [Group N]
    {cm : GCrossedModule G M N} (x : Crossed1Cocycle cm) : Crossed1Cocycle cm :=
  ⟨(x.1.1⁻¹, fun g => cm.nAct (cm.actN.act g x.1.1⁻¹) (x.1.2 g)⁻¹),
    ⟨fun g => by
      dsimp only
      rw [cm.equivar, map_inv, x.2.1 g, gGroup_act_inv, mul_inv_rev, inv_inv]
      simp only [inv_mul_cancel_left],
     fun g h => by
      dsimp only
      rw [x.2.2 g h, mul_inv_rev, cm.nAct_mul]
      have hcomm : cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹ *
          cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (x.1.2 g)⁻¹ =
          cm.nAct (cm.actN.act g x.1.1⁻¹) (x.1.2 g)⁻¹ *
          cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹ := by
        have hp := cm.peiffer (cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹)
          (cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (x.1.2 g)⁻¹)
        rw [cm.equivar, map_inv, cm.bdry_equiv, x.2.1 h, cm.actN.act_mul, mul_inv_rev,
          gGroup_act_inv, inv_inv, cm.actN.mul_act, gGroup_act_inv, inv_inv] at hp
        have hsimpl : (cm.actN.act g (cm.actN.act h x.1.1))⁻¹ *
            (cm.actN.act g (cm.actN.act h x.1.1) * (cm.actN.act g x.1.1)⁻¹) *
            cm.actN.act g (cm.actN.act h x.1.1) * (cm.actN.act g (cm.actN.act h x.1.1))⁻¹ =
            (cm.actN.act g x.1.1)⁻¹ := by
          simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
        rw [← cm.mul_nAct] at hp
        rw [hsimpl] at hp
        calc cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹ *
              cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (x.1.2 g)⁻¹
            = cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹ *
              cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (x.1.2 g)⁻¹ *
              (cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹)⁻¹ *
              cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹ := by
                rw [mul_assoc, inv_mul_cancel, mul_one]
          _ = cm.nAct (cm.actN.act g x.1.1⁻¹) (x.1.2 g)⁻¹ *
              cm.nAct (cm.actN.act (g * h) x.1.1⁻¹) (cm.actM.act g (x.1.2 h))⁻¹ := by
                rw [gGroup_act_inv cm.actN (g * h) x.1.1, cm.actN.mul_act,
                  gGroup_act_inv cm.actN g x.1.1, ← hp]
      rw [hcomm, cm.nAct_equiv, gGroup_act_inv, ← cm.actN.mul_act, ← gGroup_act_inv,
        gGroup_act_inv cm.actM g (x.1.2 h)]⟩⟩

private def crossed1Delta {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (m : M) : Crossed1Cocycle cm :=
  ⟨(cm.bdry m, fun g => m * (cm.actM.act g m)⁻¹),
    ⟨fun g => by rw [map_mul, map_inv, cm.bdry_equiv],
     fun g h => by
       dsimp only
       rw [cm.actM.act_mul, gGroup_act_inv, cm.actM.mul_act]
       simp only [mul_assoc, inv_mul_cancel_left]⟩⟩

private lemma crossed1Mul_assoc {G M N : Type*} [Group G] [Group M] [Group N]
    {cm : GCrossedModule G M N} (x y z : Crossed1Cocycle cm) :
    crossed1Mul (crossed1Mul x y) z = crossed1Mul x (crossed1Mul y z) := by
  apply Subtype.ext
  apply Prod.ext
  · exact mul_assoc x.1.1 y.1.1 z.1.1
  · funext g
    change x.1.2 g * cm.nAct (cm.actN.act g x.1.1) (y.1.2 g) *
        cm.nAct (cm.actN.act g (x.1.1 * y.1.1)) (z.1.2 g) =
      x.1.2 g * cm.nAct (cm.actN.act g x.1.1)
        (y.1.2 g * cm.nAct (cm.actN.act g y.1.1) (z.1.2 g))
    rw [cm.actN.act_mul, cm.mul_nAct, cm.nAct_mul, mul_assoc]

private lemma crossed1Mul_one_left {G M N : Type*} [Group G] [Group M] [Group N]
    {cm : GCrossedModule G M N} (x : Crossed1Cocycle cm) :
    crossed1Mul (crossed1One cm) x = x := by
  apply Subtype.ext
  apply Prod.ext
  · exact one_mul x.1.1
  · funext g
    change 1 * cm.nAct (cm.actN.act g 1) (x.1.2 g) = x.1.2 g
    rw [gGroup_act_one, cm.one_nAct, one_mul]

private lemma crossed1Mul_one_right {G M N : Type*} [Group G] [Group M] [Group N]
    {cm : GCrossedModule G M N} (x : Crossed1Cocycle cm) :
    crossed1Mul x (crossed1One cm) = x := by
  apply Subtype.ext
  apply Prod.ext
  · exact mul_one x.1.1
  · funext g
    change x.1.2 g * cm.nAct (cm.actN.act g x.1.1) 1 = x.1.2 g
    rw [nAct_one, mul_one]

private lemma crossed1Mul_inv_left {G M N : Type*} [Group G] [Group M] [Group N]
    {cm : GCrossedModule G M N} (x : Crossed1Cocycle cm) :
    crossed1Mul (crossed1Inv x) x = crossed1One cm := by
  apply Subtype.ext
  apply Prod.ext
  · exact inv_mul_cancel x.1.1
  · funext g
    change cm.nAct (cm.actN.act g x.1.1⁻¹) (x.1.2 g)⁻¹ *
      cm.nAct (cm.actN.act g x.1.1⁻¹) (x.1.2 g) = 1
    rw [← cm.nAct_mul, inv_mul_cancel, nAct_one]

private lemma crossed1Delta_mul {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (m₁ m₂ : M) :
    crossed1Mul (crossed1Delta cm m₁) (crossed1Delta cm m₂) = crossed1Delta cm (m₁ * m₂) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (map_mul cm.bdry m₁ m₂).symm
  · funext g
    change m₁ * (cm.actM.act g m₁)⁻¹ *
        cm.nAct (cm.actN.act g (cm.bdry m₁)) (m₂ * (cm.actM.act g m₂)⁻¹) =
      m₁ * m₂ * (cm.actM.act g (m₁ * m₂))⁻¹
    rw [← cm.bdry_equiv, cm.peiffer, cm.actM.act_mul, mul_inv_rev]
    simp only [mul_assoc, inv_mul_cancel_left]

private lemma crossed1Delta_conj {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (x : Crossed1Cocycle cm) (m : M) :
    crossed1Mul x (crossed1Delta cm m) = crossed1Mul (crossed1Delta cm (cm.nAct x.1.1 m)) x := by
  apply Subtype.ext
  apply Prod.ext
  · change x.1.1 * cm.bdry m = cm.bdry (cm.nAct x.1.1 m) * x.1.1
    rw [cm.equivar, mul_assoc, inv_mul_cancel, mul_one]
  · funext g
    change x.1.2 g * cm.nAct (cm.actN.act g x.1.1) (m * (cm.actM.act g m)⁻¹) =
      cm.nAct x.1.1 m * (cm.actM.act g (cm.nAct x.1.1 m))⁻¹ *
        cm.nAct (cm.actN.act g (cm.bdry (cm.nAct x.1.1 m))) (x.1.2 g)
    rw [cm.nAct_mul, nAct_inv, ← cm.bdry_equiv, cm.peiffer, ← cm.nAct_equiv]
    have hcomm : x.1.2 g * cm.nAct (cm.actN.act g x.1.1) m = cm.nAct x.1.1 m * x.1.2 g := by
      have hp := cm.peiffer (x.1.2 g) (cm.nAct (cm.actN.act g x.1.1) m)
      rw [x.2.1 g, ← cm.mul_nAct, mul_assoc, inv_mul_cancel, mul_one] at hp
      calc x.1.2 g * cm.nAct (cm.actN.act g x.1.1) m
          = x.1.2 g * cm.nAct (cm.actN.act g x.1.1) m * (x.1.2 g)⁻¹ * x.1.2 g := by
              rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = cm.nAct x.1.1 m * x.1.2 g := by rw [← hp]
    calc x.1.2 g * (cm.nAct (cm.actN.act g x.1.1) m * (cm.actM.act g (cm.nAct x.1.1 m))⁻¹)
        = (x.1.2 g * cm.nAct (cm.actN.act g x.1.1) m) * (cm.actM.act g (cm.nAct x.1.1 m))⁻¹ := by
            rw [mul_assoc]
      _ = cm.nAct x.1.1 m * x.1.2 g * (cm.actM.act g (cm.nAct x.1.1 m))⁻¹ := by rw [hcomm]
      _ = cm.nAct x.1.1 m * (cm.actM.act g (cm.nAct x.1.1 m))⁻¹ *
            (cm.actM.act g (cm.nAct x.1.1 m) * x.1.2 g * (cm.actM.act g (cm.nAct x.1.1 m))⁻¹) := by
              simp only [mul_assoc, inv_mul_cancel_left]

private lemma crossed1Rel_iff {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (x y : Crossed1Cocycle cm) :
    Crossed1Rel cm x y ↔ ∃ m : M, x = crossed1Mul (crossed1Delta cm m) y := by
  constructor
  · rintro ⟨m, h1, h2⟩
    refine ⟨m, Subtype.ext (Prod.ext h1 (funext h2))⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, rfl, fun _ => rfl⟩

private lemma crossed1Rel_equiv {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) : Equivalence (Crossed1Rel cm) where
  refl x := (crossed1Rel_iff cm x x).mpr ⟨1, by
    have h1 : crossed1Delta cm 1 = crossed1One cm := by
      apply Subtype.ext; apply Prod.ext
      · exact map_one cm.bdry
      · funext g; change 1 * (cm.actM.act g 1)⁻¹ = 1; rw [gGroup_act_one, inv_one, mul_one]
    rw [h1, crossed1Mul_one_left]⟩
  symm {x y} h := by
    rcases (crossed1Rel_iff cm x y).mp h with ⟨m, rfl⟩
    refine (crossed1Rel_iff cm y _).mpr ⟨m⁻¹, ?_⟩
    rw [← crossed1Mul_assoc, crossed1Delta_mul, inv_mul_cancel]
    have h1 : crossed1Delta cm 1 = crossed1One cm := by
      apply Subtype.ext; apply Prod.ext
      · exact map_one cm.bdry
      · funext g; change 1 * (cm.actM.act g 1)⁻¹ = 1; rw [gGroup_act_one, inv_one, mul_one]
    rw [h1, crossed1Mul_one_left]
  trans {x y z} h1 h2 := by
    rcases (crossed1Rel_iff cm x y).mp h1 with ⟨m₁, rfl⟩
    rcases (crossed1Rel_iff cm y z).mp h2 with ⟨m₂, rfl⟩
    refine (crossed1Rel_iff cm _ z).mpr ⟨m₁ * m₂, ?_⟩
    rw [← crossed1Delta_mul, crossed1Mul_assoc]

private def crossed1EquivH1M {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) [Subsingleton N] :
    Quotient (Setoid.mk (Crossed1Rel cm) (crossed1Rel_equiv cm)) ≃ NonAbelianH1 cm.actM :=
  let s := Setoid.mk (Crossed1Rel cm) (crossed1Rel_equiv cm)
  { toFun := Quotient.lift (fun x => Quotient.mk (nonAbelianH1Setoid cm.actM) ⟨x.1.2, x.2.2⟩) (by
      intro x y ⟨m, _, h2⟩
      apply Quotient.sound
      refine ⟨m⁻¹, fun g => ?_⟩
      have hb : cm.actN.act g (cm.bdry m) = 1 := Subsingleton.elim _ _
      have hg := h2 g
      rw [hb, cm.one_nAct] at hg
      change y.1.2 g = m⁻¹ * x.1.2 g * (cm.actM.act g m⁻¹)⁻¹
      rw [hg, gGroup_act_inv, inv_inv]
      have hcomm : (cm.actM.act g m)⁻¹ * y.1.2 g = y.1.2 g * (cm.actM.act g m)⁻¹ :=
        ker_central cm (Subsingleton.elim _ _) (y.1.2 g)
      calc y.1.2 g = y.1.2 g * ((cm.actM.act g m)⁻¹ * cm.actM.act g m) := by
            rw [inv_mul_cancel, mul_one]
        _ = (cm.actM.act g m)⁻¹ * y.1.2 g * cm.actM.act g m := by
            rw [← mul_assoc, hcomm]
        _ = m⁻¹ * (m * (cm.actM.act g m)⁻¹ * y.1.2 g) * cm.actM.act g m := by
            simp only [mul_assoc, inv_mul_cancel_left])
    invFun := Quotient.lift (fun c => Quotient.mk s ⟨(1, c.1),
      ⟨fun g => Subsingleton.elim _ _, c.2⟩⟩) (by
      intro c₁ c₂ ⟨a, ha⟩
      apply Quotient.sound
      refine ⟨a⁻¹, Subsingleton.elim _ _, fun g => ?_⟩
      have hb : cm.actN.act g (cm.bdry a⁻¹) = 1 := Subsingleton.elim _ _
      change c₁.1 g = a⁻¹ * (cm.actM.act g a⁻¹)⁻¹ * cm.nAct (cm.actN.act g (cm.bdry a⁻¹)) (c₂.1 g)
      rw [hb, cm.one_nAct, ha g, gGroup_act_inv, inv_inv]
      have hcomm : cm.actM.act g a * (a * c₁.1 g) = (a * c₁.1 g) * cm.actM.act g a :=
        ker_central cm (Subsingleton.elim _ _) (a * c₁.1 g)
      calc c₁.1 g = a⁻¹ * (a * c₁.1 g * (cm.actM.act g a * (cm.actM.act g a)⁻¹)) := by
            rw [mul_inv_cancel, mul_one, inv_mul_cancel_left]
        _ = a⁻¹ * (cm.actM.act g a * (a * c₁.1 g) * (cm.actM.act g a)⁻¹) := by
            rw [← mul_assoc (a * c₁.1 g), ← hcomm]
        _ = a⁻¹ * cm.actM.act g a * (a * c₁.1 g * (cm.actM.act g a)⁻¹) := by
            simp only [mul_assoc])
    left_inv := fun x => Quotient.inductionOn x fun a => by
      apply congrArg (Quotient.mk s)
      apply Subtype.ext; apply Prod.ext
      · exact Subsingleton.elim _ _
      · rfl
    right_inv := fun y => Quotient.inductionOn y fun _ => rfl }


private lemma crossed1_group_and_specializations {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) :
    ∃ (heq : Equivalence (Crossed1Rel cm))
      (inst : Group (Quotient (Setoid.mk (Crossed1Rel cm) heq))),
      (∀ x y : Crossed1Cocycle cm,
        @Mul.mul _ inst.toMul
          (Quotient.mk (Setoid.mk (Crossed1Rel cm) heq) x)
          (Quotient.mk (Setoid.mk (Crossed1Rel cm) heq) y) =
          Quotient.mk (Setoid.mk (Crossed1Rel cm) heq) (crossed1Mul x y)) ∧
      (Subsingleton M →
        Nonempty (@MulEquiv (Quotient (Setoid.mk (Crossed1Rel cm) heq))
          (NonAbelianH0 cm.actN) inst.toMul inferInstance)) ∧
      (Subsingleton N →
        Nonempty (Quotient (Setoid.mk (Crossed1Rel cm) heq) ≃ NonAbelianH1 cm.actM)) := by
  let s := Setoid.mk (Crossed1Rel cm) (crossed1Rel_equiv cm)
  let inst : Group (Quotient s) :=
  { mul := Quotient.lift₂ (fun x y => Quotient.mk s (crossed1Mul x y)) (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      rcases (crossed1Rel_iff cm a₁ a₂).mp ha with ⟨m₁, rfl⟩
      rcases (crossed1Rel_iff cm b₁ b₂).mp hb with ⟨m₂, rfl⟩
      refine (crossed1Rel_iff cm _ _).mpr ⟨m₁ * cm.nAct a₂.1.1 m₂, ?_⟩
      calc crossed1Mul (crossed1Mul (crossed1Delta cm m₁) a₂) (crossed1Mul (crossed1Delta cm m₂) b₂)
          = crossed1Mul (crossed1Delta cm m₁) (crossed1Mul (crossed1Mul a₂ (crossed1Delta cm m₂)) b₂) := by
              rw [crossed1Mul_assoc, ← crossed1Mul_assoc a₂]
        _ = crossed1Mul (crossed1Delta cm m₁)
              (crossed1Mul (crossed1Mul (crossed1Delta cm (cm.nAct a₂.1.1 m₂)) a₂) b₂) := by
              rw [crossed1Delta_conj]
        _ = crossed1Mul (crossed1Delta cm (m₁ * cm.nAct a₂.1.1 m₂)) (crossed1Mul a₂ b₂) := by
              rw [← crossed1Delta_mul, crossed1Mul_assoc, crossed1Mul_assoc])
    one := Quotient.mk s (crossed1One cm)
    inv := Quotient.lift (fun x => Quotient.mk s (crossed1Inv x)) (by
      intro a₁ a₂ ha
      apply Quotient.sound
      rcases (crossed1Rel_iff cm a₁ a₂).mp ha with ⟨m, rfl⟩
      refine (crossed1Rel_iff cm _ _).mpr ⟨cm.nAct a₂.1.1⁻¹ m⁻¹, ?_⟩
      have hlhs : crossed1Mul (crossed1Inv (crossed1Mul (crossed1Delta cm m) a₂))
          (crossed1Mul (crossed1Delta cm m) a₂) = crossed1One cm := crossed1Mul_inv_left _
      have hrhs : crossed1Mul (crossed1Mul (crossed1Delta cm (cm.nAct a₂.1.1⁻¹ m⁻¹)) (crossed1Inv a₂))
          (crossed1Mul (crossed1Delta cm m) a₂) = crossed1One cm := by
        rw [crossed1Mul_assoc, ← crossed1Mul_assoc (crossed1Inv a₂), crossed1Delta_conj,
          ← crossed1Mul_assoc, ← crossed1Mul_assoc, crossed1Delta_mul]
        change crossed1Mul (crossed1Mul (crossed1Delta cm (cm.nAct a₂.1.1⁻¹ m⁻¹ * cm.nAct a₂.1.1⁻¹ m))
          (crossed1Inv a₂)) a₂ = crossed1One cm
        rw [← cm.nAct_mul, inv_mul_cancel, nAct_one]
        have h1 : crossed1Delta cm 1 = crossed1One cm := by
          apply Subtype.ext; apply Prod.ext
          · exact map_one cm.bdry
          · funext g; change 1 * (cm.actM.act g 1)⁻¹ = 1; rw [gGroup_act_one, inv_one, mul_one]
        rw [h1, crossed1Mul_one_left, crossed1Mul_inv_left]
      have hcancel : ∀ u v w : Crossed1Cocycle cm,
          crossed1Mul u w = crossed1Mul v w → u = v := fun u v w huv => by
        have := congrArg (fun t => crossed1Mul t (crossed1Inv w)) huv
        -- multiply on right by w⁻¹ using left inverse trick:
        have hwr : crossed1Mul w (crossed1Inv w) = crossed1One cm := by
          have h1 := crossed1Mul_inv_left (crossed1Inv w)
          have h2 := congrArg (fun t => crossed1Mul t w) h1
          rw [crossed1Mul_one_left] at h2
          have h3 : crossed1Inv (crossed1Inv w) = w := by
            have := congrArg (fun t => crossed1Mul (crossed1Inv (crossed1Inv w)) t) (crossed1Mul_inv_left w)
            rw [← crossed1Mul_assoc, crossed1Mul_inv_left, crossed1Mul_one_left, crossed1Mul_one_right] at this
            exact this.symm
          rw [h3] at h1
          exact h1
        rw [crossed1Mul_assoc, crossed1Mul_assoc, hwr, crossed1Mul_one_right, crossed1Mul_one_right] at this
        exact this
      exact hcancel _ _ _ (hlhs.trans hrhs.symm))
    mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      congrArg (Quotient.mk s) (crossed1Mul_assoc a b c)
    one_mul := fun x => Quotient.inductionOn x fun a =>
      congrArg (Quotient.mk s) (crossed1Mul_one_left a)
    mul_one := fun x => Quotient.inductionOn x fun a =>
      congrArg (Quotient.mk s) (crossed1Mul_one_right a)
    inv_mul_cancel := fun x => Quotient.inductionOn x fun a =>
      congrArg (Quotient.mk s) (crossed1Mul_inv_left a) }
  refine ⟨crossed1Rel_equiv cm, inst, fun _ _ => rfl, ?_, ?_⟩
  · intro hM
    let _ : Subsingleton M := hM
    let e : @MulEquiv (Quotient s) (NonAbelianH0 cm.actN) inst.toMul inferInstance :=
      { toFun := Quotient.lift (fun x => ⟨x.1.1, fun g => by
          have hm : x.1.2 g = 1 := Subsingleton.elim _ _
          have h := x.2.1 g
          rw [hm, map_one] at h
          calc cm.actN.act g x.1.1 = 1 * cm.actN.act g x.1.1 := (one_mul _).symm
            _ = x.1.1 * (cm.actN.act g x.1.1)⁻¹ * cm.actN.act g x.1.1 := by rw [h]
            _ = x.1.1 := by rw [mul_assoc, inv_mul_cancel, mul_one]⟩) (by
          intro x y ⟨m, hm, _⟩
          apply Subtype.ext
          change x.1.1 = y.1.1
          have hm1 : m = 1 := Subsingleton.elim _ _
          rw [hm, hm1, map_one, one_mul])
        invFun := fun b => Quotient.mk s ⟨(b.1, fun _ => 1),
          ⟨fun g => by rw [map_one, b.2 g, mul_inv_cancel],
           fun g _ => by rw [gGroup_act_one, mul_one]⟩⟩
        left_inv := fun x => Quotient.inductionOn x fun a => by
          apply congrArg (Quotient.mk s)
          apply Subtype.ext; apply Prod.ext
          · rfl
          · funext g; exact Subsingleton.elim _ _
        right_inv := fun _ => Subtype.ext rfl
        map_mul' := fun x y => Quotient.inductionOn₂ x y fun _ _ => Subtype.ext rfl }
    exact ⟨e⟩
  · intro hN
    let _ : Subsingleton N := hN
    exact ⟨crossed1EquivH1M cm⟩

private lemma crossed2Rel_equiv {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) : Equivalence (Crossed2Rel cm) where
  refl x := ⟨fun _ => 1,
    fun g => by rw [map_one, one_mul],
    fun g h => by rw [gGroup_act_one, nAct_one, inv_one, one_mul, one_mul, mul_one]⟩
  symm {x y} := by
    rintro ⟨u, hu1, hu2⟩
    refine ⟨fun g => (u g)⁻¹, fun g => ?_, fun g h => ?_⟩
    · rw [hu1 g, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
    · rw [hu1 g, cm.mul_nAct, cm.peiffer, hu2 g h, gGroup_act_inv, nAct_inv, inv_inv]
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  trans {x y z} := by
    rintro ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩
    refine ⟨fun g => v g * u g, fun g => ?_, fun g h => ?_⟩
    · rw [hv1 g, hu1 g, map_mul, mul_assoc]
    · rw [hv2 g h, hu1 g, hu2 g h, cm.mul_nAct, cm.peiffer, cm.actM.act_mul, cm.nAct_mul,
        mul_inv_rev]
      simp only [mul_assoc, inv_mul_cancel_left]

private lemma crossed2Cocycle_nonempty {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) : Nonempty (Crossed2Cocycle cm) :=
  ⟨⟨(fun _ => 1, fun _ _ => 1),
    ⟨fun g _ => by rw [map_one, gGroup_act_one, mul_one],
     fun g _ _ => by rw [gGroup_act_one, nAct_one, mul_one]⟩⟩⟩


private def vec2 {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private lemma obstruction3_is_cocycle {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (f : G → N) (c : G → G → M)
    (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) :
    coboundary (twistedKerGModule cm f c hlift) (obstruction3 cm f c hlift) = 0 := by
  funext tup
  let g := tup ⟨0, by decide⟩
  let h := tup ⟨1, by decide⟩
  let k := tup ⟨2, by decide⟩
  let l := tup ⟨3, by decide⟩
  let T := twistedKerGModule cm f c hlift
  let o := obstruction3 cm f c hlift
  let e0 : KerBdryAdd cm := T.smul g (o (vec3 (h) (k) (l)))
  let e1 : KerBdryAdd cm := o (vec3 (g * h) (k) (l))
  let e2 : KerBdryAdd cm := o (vec3 (g) (h * k) (l))
  let e3 : KerBdryAdd cm := o (vec3 (g) (h) (k * l))
  let e4 : KerBdryAdd cm := o (vec3 (g) (h) (k))
  have hcb : coboundary T o tup = e0 - (e1 - (e2 - (e3 - (e4 - 0)))) := by
    simp only [coboundary, altSum, faceTerm]
    rfl
  rw [hcb]
  -- Clean direct abelian group cancellation:
  have hval : e0.1 * e2.1 * e4.1 = e3.1 * e1.1 := by
    let A := c g h
    let B := c (g * h) k
    let C := c (g * h * k) l
    let D := cm.nAct (f g) (cm.actM.act g (c h k))
    let E := c g (h * k)
    let F := c g (h * k * l)
    let B' := c (g * h) (k * l)
    let X := cm.nAct (f (g * h)) (cm.actM.act (g * h) (c k l))
    let Y := cm.nAct (f g) (cm.actM.act g (c (h * k) l))
    let Z := cm.nAct (f g) (cm.actM.act g (c h (k * l)))
    let W := cm.nAct (f g) (cm.actM.act g (cm.nAct (f h) (cm.actM.act h (c k l))))
    have hWA : W * A = A * X := by
      have hp := cm.peiffer A X
      have hWX : W = cm.nAct (cm.bdry A) X := by
        simp only [W, A, X]
        rw [cm.nAct_equiv, ← cm.mul_nAct, ← hlift g h, cm.mul_nAct, cm.actM.mul_act]
      rw [hWX, hp, mul_assoc, inv_mul_cancel, mul_one]
    have hDE : D * E = e4.1 * A * B := by
      have he4 : e4.1 = D * E * B⁻¹ * A⁻¹ := rfl
      rw [he4]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    have hZF : Z * F = e3.1 * A * B' := by
      have he3 : e3.1 = Z * F * B'⁻¹ * A⁻¹ := by
        change cm.nAct (f g) (cm.actM.act g (c h (k * l))) * c g (h * (k * l)) *
          (c (g * h) (k * l))⁻¹ * (c g h)⁻¹ = _
        rw [← mul_assoc h k l]
      rw [he3]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    have hYF : Y * F = e2.1 * E * C := by
      have he2 : e2.1 = Y * F * C⁻¹ * E⁻¹ := by
        change cm.nAct (f g) (cm.actM.act g (c (h * k) l)) * c g (h * k * l) *
          (c (g * (h * k)) l)⁻¹ * (c g (h * k))⁻¹ = _
        rw [← mul_assoc g h k]
      rw [he2]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    have hXB' : X * B' = e1.1 * B * C := by
      have he1 : e1.1 = X * B' * C⁻¹ * B⁻¹ := rfl
      rw [he1]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    have hWZ : W * Z = e0.1 * D * Y := by
      have he0 : e0.1 = W * Z * Y⁻¹ * D⁻¹ := by
        change cm.nAct (f g) (cm.actM.act g (cm.nAct (f h) (cm.actM.act h (c k l)) *
          c h (k * l) * (c (h * k) l)⁻¹ * (c h k)⁻¹)) = _
        simp only [cm.actM.act_mul, cm.nAct_mul, gGroup_act_inv, nAct_inv, W, Z, Y, D]
      rw [he0]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    have hway1 : W * Z * F = e3.1 * e1.1 * (A * B * C) := by
      calc W * Z * F = W * (Z * F) := mul_assoc W Z F
        _ = W * (e3.1 * A * B') := by rw [hZF]
        _ = e3.1 * (W * A) * B' := by
            simp only [mul_assoc]
            rw [← mul_assoc W e3.1, ← ker_central cm e3.2 W]; simp only [mul_assoc]
        _ = e3.1 * A * (X * B') := by rw [hWA]; simp only [mul_assoc]
        _ = e3.1 * A * (e1.1 * B * C) := by rw [hXB']
        _ = e3.1 * e1.1 * (A * B * C) := by
            simp only [mul_assoc]
            rw [← mul_assoc A e1.1, ← ker_central cm e1.2 A]; simp only [mul_assoc]
    have hway2 : W * Z * F = e0.1 * e2.1 * e4.1 * (A * B * C) := by
      calc W * Z * F = e0.1 * D * Y * F := by rw [hWZ]
        _ = e0.1 * D * (Y * F) := by simp only [mul_assoc]
        _ = e0.1 * D * (e2.1 * E * C) := by rw [hYF]
        _ = e0.1 * e2.1 * (D * E) * C := by
            simp only [mul_assoc]
            rw [← mul_assoc D e2.1, ← ker_central cm e2.2 D]; simp only [mul_assoc]
        _ = e0.1 * e2.1 * (e4.1 * A * B) * C := by rw [hDE]
        _ = e0.1 * e2.1 * e4.1 * (A * B * C) := by simp only [mul_assoc]
    exact mul_right_cancel (hway2.symm.trans hway1)
  have heq : e0 + e2 + e4 = e3 + e1 := (KerBdryAdd.mk.injEq _ _ _ _).mpr hval
  rw [sub_zero, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    neg_add_rev, neg_neg, neg_add_rev, neg_neg]
  have hrearr : e0 + (e2 + (e4 + -e3) + -e1) = (e0 + e2 + e4) - (e3 + e1) := by
    rw [sub_eq_add_neg, neg_add_rev]
    simp only [add_assoc]
    congr 1
    congr 1
    congr 1
    exact add_comm (-e3) (-e1)
  rw [hrearr, heq, sub_self]
  rfl

private lemma obstruction3_vanishes_iff {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) (f : G → N) (c : G → G → M)
    (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) :
    (∃ c' : G → G → M, IsCrossed2Cocycle cm f c') ↔
      ∃ a : Cochain G (KerBdryAdd cm) 2,
        obstruction3 cm f c hlift = coboundary (twistedKerGModule cm f c hlift) a := by
  let T := twistedKerGModule cm f c hlift
  have hd2 : ∀ (a : Cochain G (KerBdryAdd cm) 2) (g h k : G),
      (coboundary T a (vec3 (g) (h) (k))).1 =
        (T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g * h) (k))).1⁻¹ * (a (vec2 (g) (h * k))).1 * (a (vec2 (g) (h))).1⁻¹ := by
    intro a g h k
    have h0 : (fun i : Fin 2 => vec3 g h k i.succ) = vec2 h k := by
      funext i; rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl
    have h1 : mergeTuple ⟨0, by decide⟩ (vec3 g h k) = vec2 (g * h) k := by
      funext i; rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl
    have h2 : mergeTuple ⟨1, by decide⟩ (vec3 g h k) = vec2 g (h * k) := by
      funext i; rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl
    have h3 : (fun i : Fin 2 => vec3 g h k ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩) = vec2 g h := by
      funext i; rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl
    have hcb : coboundary T a (vec3 g h k) =
        T.smul g (a (vec2 h k)) - (a (vec2 (g * h) k) - (a (vec2 g (h * k)) - (a (vec2 g h) - 0))) := by
      change faceTerm T a (vec3 g h k) ⟨0, by decide⟩ -
        (faceTerm T a (vec3 g h k) ⟨1, by decide⟩ -
          (faceTerm T a (vec3 g h k) ⟨2, by decide⟩ -
            (faceTerm T a (vec3 g h k) ⟨3, by decide⟩ - 0))) = _
      dsimp only [faceTerm]
      rw [dif_pos rfl, dif_neg (by decide), dif_pos (by decide),
        dif_neg (by decide), dif_pos (by decide), dif_neg (by decide), dif_neg (by decide)]
      rw [h0, h1, h2, h3]
      rfl
    rw [hcb, sub_zero, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
    change (T.smul g (a (vec2 h k))).1 * ((a (vec2 g (h * k))).1 * (a (vec2 g h)).1⁻¹ * (a (vec2 (g * h) k)).1⁻¹) = _
    rw [mul_assoc (a (vec2 g (h * k))).1 (a (vec2 g h)).1⁻¹,
      ker_central cm (by rw [map_inv, (a (vec2 g h)).2, inv_one]) (a (vec2 (g * h) k)).1⁻¹,
      ← mul_assoc (a (vec2 g (h * k))).1,
      ker_central cm (a (vec2 g (h * k))).2 (a (vec2 (g * h) k)).1⁻¹]
    simp only [mul_assoc]
  constructor
  · rintro ⟨c', hc'1, hc'2⟩
    let a : Cochain G (KerBdryAdd cm) 2 := fun tup =>
      let g := tup ⟨0, by decide⟩
      let h := tup ⟨1, by decide⟩
      ⟨c g h * (c' g h)⁻¹, by
        have hb : cm.bdry (c g h) = cm.bdry (c' g h) :=
          mul_right_cancel ((hlift g h).trans (hc'1 g h).symm)
        rw [map_mul, map_inv, hb, mul_inv_cancel]⟩
    refine ⟨a, funext fun tup => ?_⟩
    have htup : tup = (vec3 (tup ⟨0, by decide⟩) (tup ⟨1, by decide⟩) (tup ⟨2, by decide⟩)) := by
      funext i; rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [htup]
    suffices hval : (obstruction3 cm f c hlift (vec3 (tup ⟨0, by decide⟩) (tup ⟨1, by decide⟩) (tup ⟨2, by decide⟩))).1 =
        (coboundary T a (vec3 (tup ⟨0, by decide⟩) (tup ⟨1, by decide⟩) (tup ⟨2, by decide⟩))).1 by
      exact (KerBdryAdd.mk.injEq _ _ _ _).mpr hval
    rw [hd2]
    let g := tup ⟨0, by decide⟩
    let h := tup ⟨1, by decide⟩
    let k := tup ⟨2, by decide⟩
    have hc_eq : ∀ x y : G, c x y = (a (vec2 (x) (y))).1 * c' x y := fun x y => by
      change c x y = c x y * (c' x y)⁻¹ * c' x y
      rw [mul_assoc, inv_mul_cancel, mul_one]
    change cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k) * (c (g * h) k)⁻¹ * (c g h)⁻¹ =
      (T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g * h) (k))).1⁻¹ * (a (vec2 (g) (h * k))).1 * (a (vec2 (g) (h))).1⁻¹
    rw [hc_eq h k, hc_eq g (h * k), hc_eq (g * h) k, hc_eq g h,
      cm.actM.act_mul, cm.nAct_mul,
      mul_inv_rev (a (vec2 (g * h) k)).1 (c' (g * h) k),
      mul_inv_rev (a (vec2 g h)).1 (c' g h)]
    have hact_a : cm.nAct (f g) (cm.actM.act g (a (vec2 (h) (k))).1) = (T.smul g (a (vec2 (h) (k)))).1 := rfl
    rw [hact_a]
    -- Pull all central elements in ker ∂ to the left
    have hc1 : cm.nAct (f g) (cm.actM.act g (c' h k)) * (a (vec2 (g) (h * k))).1 =
        (a (vec2 (g) (h * k))).1 * cm.nAct (f g) (cm.actM.act g (c' h k)) :=
      (ker_central cm (a (vec2 (g) (h * k))).2 _).symm
    have hc2 : ∀ m : M, m * (a (vec2 (g * h) (k))).1⁻¹ = (a (vec2 (g * h) (k))).1⁻¹ * m := fun m =>
      (ker_central cm (by rw [map_inv, (a (vec2 (g * h) (k))).2, inv_one]) m).symm
    have hc3 : ∀ m : M, m * (a (vec2 (g) (h))).1⁻¹ = (a (vec2 (g) (h))).1⁻¹ * m := fun m =>
      (ker_central cm (by rw [map_inv, (a (vec2 (g) (h))).2, inv_one]) m).symm
    calc (T.smul g (a (vec2 (h) (k)))).1 * cm.nAct (f g) (cm.actM.act g (c' h k)) *
          ((a (vec2 (g) (h * k))).1 * c' g (h * k)) * ((c' (g * h) k)⁻¹ * (a (vec2 (g * h) (k))).1⁻¹) *
          ((c' g h)⁻¹ * (a (vec2 (g) (h))).1⁻¹)
        = (T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g) (h * k))).1 *
          (cm.nAct (f g) (cm.actM.act g (c' h k)) * c' g (h * k)) *
          (c' (g * h) k)⁻¹ * (a (vec2 (g * h) (k))).1⁻¹ * (c' g h)⁻¹ * (a (vec2 (g) (h))).1⁻¹ := by
            simp only [mul_assoc]
            rw [← mul_assoc (cm.nAct (f g) (cm.actM.act g (c' h k))) (a (vec2 (g) (h * k))).1, hc1]
            simp only [mul_assoc]
      _ = (T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g) (h * k))).1 * (c' g h * c' (g * h) k) *
          (c' (g * h) k)⁻¹ * (a (vec2 (g * h) (k))).1⁻¹ * (c' g h)⁻¹ * (a (vec2 (g) (h))).1⁻¹ := by
            rw [hc'2 g h k]
      _ = (T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g) (h * k))).1 * (a (vec2 (g * h) (k))).1⁻¹ * (a (vec2 (g) (h))).1⁻¹ := by
            rw [mul_assoc ((T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g) (h * k))).1),
              mul_assoc (c' g h), mul_inv_cancel, mul_one,
              mul_assoc ((T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g) (h * k))).1) (c' g h),
              hc2 (c' g h), ← mul_assoc, mul_assoc _ (c' g h), mul_inv_cancel, mul_one]
      _ = (T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g * h) (k))).1⁻¹ * (a (vec2 (g) (h * k))).1 * (a (vec2 (g) (h))).1⁻¹ := by
            rw [mul_assoc (T.smul g (a (vec2 (h) (k)))).1,
              ker_central cm (a (vec2 (g) (h * k))).2 (a (vec2 (g * h) (k))).1⁻¹, ← mul_assoc]
  · rintro ⟨a, ha⟩
    let c' : G → G → M := fun g h => (a (vec2 (g) (h))).1⁻¹ * c g h
    refine ⟨c', fun g h => ?_, fun g h k => ?_⟩
    · simp only [c', map_mul, map_inv, (a (vec2 (g) (h))).2, inv_one, one_mul, hlift g h]
    · have hval : (obstruction3 cm f c hlift (vec3 (g) (h) (k))).1 = (coboundary T a (vec3 (g) (h) (k))).1 :=
        congrArg KerBdryAdd.val (congrFun ha (vec3 (g) (h) (k)))
      rw [hd2] at hval
      change cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k) * (c (g * h) k)⁻¹ * (c g h)⁻¹ =
        (T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g * h) (k))).1⁻¹ * (a (vec2 (g) (h * k))).1 * (a (vec2 (g) (h))).1⁻¹ at hval
      simp only [c', cm.actM.act_mul, cm.nAct_mul, gGroup_act_inv, nAct_inv]
      have hact_a : cm.nAct (f g) (cm.actM.act g (a (vec2 (h) (k))).1) = (T.smul g (a (vec2 (h) (k)))).1 := rfl
      rw [hact_a]
      have hc_eq : cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k) =
          (T.smul g (a (vec2 h k))).1 * (a (vec2 (g * h) k)).1⁻¹ * (a (vec2 g (h * k))).1 * (a (vec2 g h)).1⁻¹ *
          c g h * c (g * h) k := by
        rw [← hval]
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      have hk1 : cm.bdry (a (vec2 g (h * k))).1⁻¹ = 1 := by
        rw [map_inv, (a (vec2 g (h * k))).2, inv_one]
      have hk2 : cm.bdry (a (vec2 (g * h) k)).1⁻¹ = 1 := by
        rw [map_inv, (a (vec2 (g * h) k)).2, inv_one]
      calc (T.smul g (a (vec2 h k))).1⁻¹ * cm.nAct (f g) (cm.actM.act g (c h k)) *
            ((a (vec2 g (h * k))).1⁻¹ * c g (h * k))
          = (T.smul g (a (vec2 h k))).1⁻¹ * (a (vec2 g (h * k))).1⁻¹ *
            (cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k)) := by
              simp only [mul_assoc]
              rw [← mul_assoc (cm.nAct (f g) (cm.actM.act g (c h k))) (a (vec2 g (h * k))).1⁻¹,
                ← ker_central cm hk1]
              simp only [mul_assoc]
        _ = (T.smul g (a (vec2 h k))).1⁻¹ * (a (vec2 g (h * k))).1⁻¹ *
            ((T.smul g (a (vec2 h k))).1 * (a (vec2 (g * h) k)).1⁻¹ * (a (vec2 g (h * k))).1 * (a (vec2 g h)).1⁻¹ *
              c g h * c (g * h) k) := by rw [hc_eq]
        _ = (a (vec2 g h)).1⁻¹ * c g h * ((a (vec2 (g * h) k)).1⁻¹ * c (g * h) k) := by
            have h1 : (T.smul g (a (vec2 h k))).1⁻¹ * (a (vec2 g (h * k))).1⁻¹ *
                ((T.smul g (a (vec2 h k))).1 * (a (vec2 (g * h) k)).1⁻¹ * (a (vec2 g (h * k))).1 * (a (vec2 g h)).1⁻¹) =
                (a (vec2 g h)).1⁻¹ * (a (vec2 (g * h) k)).1⁻¹ := by
              simp only [mul_assoc]
              rw [← mul_assoc (a (vec2 g (h * k))).1⁻¹ (T.smul g (a (vec2 h k))).1,
                ker_central cm hk1 (T.smul g (a (vec2 h k))).1,
                mul_assoc (T.smul g (a (vec2 h k))).1,
                ← mul_assoc (T.smul g (a (vec2 h k))).1⁻¹, inv_mul_cancel, one_mul,
                ← mul_assoc (a (vec2 g (h * k))).1⁻¹ (a (vec2 (g * h) k)).1⁻¹,
                ker_central cm hk1 (a (vec2 (g * h) k)).1⁻¹,
                mul_assoc (a (vec2 (g * h) k)).1⁻¹,
                ← mul_assoc (a (vec2 g (h * k))).1⁻¹ (a (vec2 g (h * k))).1, inv_mul_cancel, one_mul,
                ker_central cm hk2 (a (vec2 g h)).1⁻¹]
            calc (T.smul g (a (vec2 (h) (k)))).1⁻¹ * (a (vec2 (g) (h * k))).1⁻¹ *
                  ((T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g * h) (k))).1⁻¹ * (a (vec2 (g) (h * k))).1 * (a (vec2 (g) (h))).1⁻¹ *
                    c g h * c (g * h) k)
                = ((T.smul g (a (vec2 (h) (k)))).1⁻¹ * (a (vec2 (g) (h * k))).1⁻¹ *
                    ((T.smul g (a (vec2 (h) (k)))).1 * (a (vec2 (g * h) (k))).1⁻¹ * (a (vec2 (g) (h * k))).1 * (a (vec2 (g) (h))).1⁻¹)) *
                    c g h * c (g * h) k := by simp only [mul_assoc]
              _ = (a (vec2 (g) (h))).1⁻¹ * (a (vec2 (g * h) (k))).1⁻¹ * c g h * c (g * h) k := by rw [h1]
              _ = (a (vec2 (g) (h))).1⁻¹ * c g h * ((a (vec2 (g * h) (k))).1⁻¹ * c (g * h) k) := by
                    simp only [mul_assoc]
                    congr 1
                    rw [← mul_assoc (a (vec2 (g * h) (k))).1⁻¹ (c g h),
                      ker_central cm (by rw [map_inv, (a (vec2 (g * h) (k))).2, inv_one]) (c g h),
                      mul_assoc]

-- ============================================================================
-- Main Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_365501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E G _ _ p s₀
    exact ⟨⟨sectionAutEquivH0 p s₀⟩, sectionPi0_equiv_h1 p s₀⟩
  · intro G A _ _ M
    refine ⟨fun n f => coboundary_comp_coboundary M f,
      fun n k => ⟨spectrumPiDeloop M n k⟩,
      fun n i hi => ⟨spectrumPiEquivCohom M n i hi⟩⟩
  · intro G M N _ _ _ cm
    exact ⟨crossedH0_exists_commGroup cm, crossed1_group_and_specializations cm,
      ⟨crossed2Rel_equiv cm, crossed2Cocycle_nonempty cm⟩,
      fun f c hlift => ⟨obstruction3_is_cocycle cm f c hlift, obstruction3_vanishes_iff cm f c hlift⟩⟩
