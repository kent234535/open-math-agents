import OMAStatements.S_mo_112241

open Polynomial

namespace NagaoProof

abbrev GL2 (S : Type) [CommRing S] := Matrix.GeneralLinearGroup (Fin 2) S

private def mapGL2 {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂] (φ : S₁ →+* S₂) :
    GL2 S₁ →* GL2 S₂ where
  toFun g :=
    { val := Matrix.map g.1 φ
      inv := Matrix.map g.2 φ
      val_inv := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, g.val_inv, map_one]
      inv_val := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, g.inv_val, map_one] }
  map_one' := by
    apply Units.ext
    change Matrix.map (1 : Matrix (Fin 2) (Fin 2) S₁) φ = 1
    rw [← RingHom.mapMatrix_apply, map_one]
  map_mul' g h := by
    apply Units.ext
    change Matrix.map (g.1 * h.1) φ = Matrix.map g.1 φ * Matrix.map h.1 φ
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul]

private theorem fg_of_surjective {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : Group.FG G) : Group.FG H := by
  classical
  rcases hG with ⟨S, hS⟩
  refine ⟨S.image f, ?_⟩
  rw [eq_top_iff]
  intro y hy
  clear hy
  rcases hf y with ⟨x, rfl⟩
  have hx : x ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hg))
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul g₁ g₂ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
  | inv g _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

section OverPoly

variable {F : Type} [Field F]

private def IsConst (g : GL2 (Polynomial F)) : Prop :=
  ∀ i j, (g.1 i j).degree ≤ 0

private def IsUpper (g : GL2 (Polynomial F)) : Prop :=
  g.1 1 0 = 0

private def IsB0 (g : GL2 (Polynomial F)) : Prop :=
  IsConst g ∧ IsUpper g

private def IsUpperBd (D : Nat) (g : GL2 (Polynomial F)) : Prop :=
  IsUpper g ∧ (g.1 0 1).natDegree ≤ D

private theorem isConst_one : IsConst (1 : GL2 (Polynomial F)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem isUpper_one : IsUpper (1 : GL2 (Polynomial F)) := by
  simp [IsUpper]

private theorem isB0_one : IsB0 (1 : GL2 (Polynomial F)) :=
  ⟨isConst_one, isUpper_one⟩

private theorem isConst_mul {g h : GL2 (Polynomial F)} (hg : IsConst g) (hh : IsConst h) :
    IsConst (g * h) := by
  intro i j
  change (∑ k : Fin 2, g.1 i k * h.1 k j).degree ≤ 0
  rw [Fin.sum_univ_two]
  exact le_trans (Polynomial.degree_add_le _ _)
    (max_le (le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add (hg i 0) (hh 0 j)))
            (le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add (hg i 1) (hh 1 j))))

private theorem isUpper_diag_units {g : GL2 (Polynomial F)} (hg : IsUpper g) :
    IsUnit (g.1 0 0) ∧ IsUnit (g.1 1 1) ∧ g.2 1 0 = 0 := by
  have h10 : (g.1 * g.2) 1 0 = 0 := by
    rw [g.val_inv]; simp
  have h11 : (g.1 * g.2) 1 1 = 1 := by
    rw [g.val_inv]; simp
  have h00 : (g.1 * g.2) 0 0 = 1 := by
    rw [g.val_inv]; simp
  rw [Matrix.mul_apply, Fin.sum_univ_two, hg, zero_mul, zero_add] at h10 h11
  have hu1 : IsUnit (g.1 1 1) := isUnit_iff_exists_inv.mpr ⟨_, h11⟩
  have hg210 : g.2 1 0 = 0 := by
    rcases mul_eq_zero.mp h10 with h0 | h0
    · exact absurd (h0 ▸ hu1) not_isUnit_zero
    · exact h0
  rw [Matrix.mul_apply, Fin.sum_univ_two, hg210, mul_zero, add_zero] at h00
  exact ⟨isUnit_iff_exists_inv.mpr ⟨_, h00⟩, hu1, hg210⟩

private theorem isUnit_poly_const {p : Polynomial F} (hp : IsUnit p) :
    ∃ c : F, c ≠ 0 ∧ p = Polynomial.C c := by
  rw [Polynomial.isUnit_iff] at hp
  rcases hp with ⟨c, hc, hpc⟩
  exact ⟨c, hc.ne_zero, hpc.symm⟩

private theorem isUpper_diag_const {g : GL2 (Polynomial F)} (hg : IsUpper g) :
    (∃ u : F, u ≠ 0 ∧ g.1 0 0 = Polynomial.C u) ∧
    (∃ v : F, v ≠ 0 ∧ g.1 1 1 = Polynomial.C v) := by
  rcases isUpper_diag_units hg with ⟨hu0, hu1, _⟩
  exact ⟨isUnit_poly_const hu0, isUnit_poly_const hu1⟩

private theorem isUpper_mul {g h : GL2 (Polynomial F)} (hg : IsUpper g) (hh : IsUpper h) :
    IsUpper (g * h) := by
  change (g.1 * h.1) 1 0 = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, hg, hh, zero_mul, mul_zero, add_zero]

private theorem isUpperBd_mul {D : Nat} {g h : GL2 (Polynomial F)}
    (hg : IsUpperBd D g) (hh : IsUpperBd D h) : IsUpperBd D (g * h) := by
  refine ⟨isUpper_mul hg.1 hh.1, ?_⟩
  rcases isUpper_diag_const hg.1 with ⟨⟨u, _, hu⟩, _⟩
  rcases isUpper_diag_const hh.1 with ⟨_, ⟨v, _, hv⟩⟩
  change ((g.1 * h.1) 0 1).natDegree ≤ D
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hu, hv]
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (le_trans (Polynomial.natDegree_C_mul_le u _) hh.2)
            (le_trans (Polynomial.natDegree_mul_C_le _ v) hg.2))

private theorem isUpperBd_inv {D : Nat} {g : GL2 (Polynomial F)}
    (hg : IsUpperBd D g) : IsUpperBd D g⁻¹ := by
  rcases isUpper_diag_units hg.1 with ⟨_, _, hg210⟩
  rcases isUpper_diag_const hg.1 with ⟨⟨u, hu0, hu⟩, ⟨v, hv0, hv⟩⟩
  refine ⟨hg210, ?_⟩
  have h01 : (g.1 * g.2) 0 1 = 0 := by
    rw [g.val_inv]; simp
  have h11 : (g.1 * g.2) 1 1 = 1 := by
    rw [g.val_inv]; simp
  rw [Matrix.mul_apply, Fin.sum_univ_two, hg.1, zero_mul, zero_add, hv] at h11
  have hg211 : g.2 1 1 = Polynomial.C v⁻¹ := by
    have := congrArg (fun t => Polynomial.C v⁻¹ * t) h11
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv0, map_one, one_mul, mul_one] at this
    exact this
  rw [Matrix.mul_apply, Fin.sum_univ_two, hu, hg211] at h01
  have hg201 : g.2 0 1 = Polynomial.C (-u⁻¹) * (g.1 0 1 * Polynomial.C v⁻¹) := by
    have hsub : Polynomial.C u * g.2 0 1 = -(g.1 0 1 * Polynomial.C v⁻¹) := eq_neg_of_add_eq_zero_left h01
    have := congrArg (fun t => Polynomial.C u⁻¹ * t) hsub
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu0, map_one, one_mul] at this
    rw [this, map_neg, neg_mul, mul_neg]
  change (g.2 0 1).natDegree ≤ D
  rw [hg201]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (Polynomial.natDegree_mul_C_le _ _) hg.2)

private theorem isConst_inv {g : GL2 (Polynomial F)} (hg : IsConst g) : IsConst g⁻¹ := by
  have hdet_u : IsUnit (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by
    have hdet : g.1.det * g.2.det = 1 := by
      rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    have hu : IsUnit g.1.det := isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    rwa [Matrix.det_fin_two] at hu
  rcases isUnit_poly_const hdet_u with ⟨d, hd0, hdet_eq⟩
  have hinv_eq : g.2 = Matrix.of ![![Polynomial.C d⁻¹ * g.1 1 1, Polynomial.C (-d⁻¹) * g.1 0 1],
      ![Polynomial.C (-d⁻¹) * g.1 1 0, Polynomial.C d⁻¹ * g.1 0 0]] := by
    have hmul : g.1 * Matrix.of ![![Polynomial.C d⁻¹ * g.1 1 1, Polynomial.C (-d⁻¹) * g.1 0 1],
        ![Polynomial.C (-d⁻¹) * g.1 1 0, Polynomial.C d⁻¹ * g.1 0 0]] = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · have h : g.1 0 0 * (Polynomial.C d⁻¹ * g.1 1 1) + -(g.1 0 1 * (Polynomial.C d⁻¹ * g.1 1 0)) =
            Polynomial.C d⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
        rw [h, hdet_eq, ← map_mul, inv_mul_cancel₀ hd0, map_one]
      · ring
      · ring
      · have h : -(g.1 1 0 * (Polynomial.C d⁻¹ * g.1 0 1)) + g.1 1 1 * (Polynomial.C d⁻¹ * g.1 0 0) =
            Polynomial.C d⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
        rw [h, hdet_eq, ← map_mul, inv_mul_cancel₀ hd0, map_one]
    have hleft := congrArg (fun M => g.2 * M) hmul
    rw [← Matrix.mul_assoc, g.inv_val, Matrix.one_mul, Matrix.mul_one] at hleft
    exact hleft.symm
  intro i j
  change (g.2 i j).degree ≤ 0
  rw [hinv_eq]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · exact le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add Polynomial.degree_C_le (hg 1 1))
  · exact le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add Polynomial.degree_C_le (hg 0 1))
  · exact le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add Polynomial.degree_C_le (hg 1 0))
  · exact le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add Polynomial.degree_C_le (hg 0 0))

private theorem isB0_mul {g h : GL2 (Polynomial F)} (hg : IsB0 g) (hh : IsB0 h) : IsB0 (g * h) :=
  ⟨isConst_mul hg.1 hh.1, isUpper_mul hg.2 hh.2⟩

private theorem isB0_inv {g : GL2 (Polynomial F)} (hg : IsB0 g) : IsB0 g⁻¹ :=
  ⟨isConst_inv hg.1, (isUpper_diag_units hg.2).2.2⟩

private theorem isB0_to_upperBd {D : Nat} {g : GL2 (Polynomial F)} (hg : IsB0 g) : IsUpperBd D g :=
  ⟨hg.2, le_trans (Polynomial.natDegree_le_of_degree_le (by simpa using hg.1 0 1)) (Nat.zero_le D)⟩

private theorem isUpper_and_not_const {g : GL2 (Polynomial F)} (hu : IsUpper g) (hnc : ¬ IsConst g) :
    0 < (g.1 0 1).degree := by
  by_contra hle
  push Not at hle
  apply hnc
  rcases isUpper_diag_const hu with ⟨⟨u, _, hu0⟩, ⟨v, _, hv0⟩⟩
  intro i j
  fin_cases i <;> fin_cases j
  · change (g.1 0 0).degree ≤ 0; rw [hu0]; exact Polynomial.degree_C_le
  · exact hle
  · change (g.1 1 0).degree ≤ 0; rw [hu]; simp
  · change (g.1 1 1).degree ≤ 0; rw [hv0]; exact Polynomial.degree_C_le

private noncomputable def swapJ : GL2 (Polynomial F) where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem swapJ_isConst : IsConst (swapJ (F := F)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [swapJ]

private noncomputable def elemU (q : Polynomial F) : GL2 (Polynomial F) where
  val := Matrix.of ![![1, q], ![0, 1]]
  inv := Matrix.of ![![1, -q], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem elemU_isUpperBd (q : Polynomial F) : IsUpperBd q.natDegree (elemU q) :=
  ⟨rfl, le_rfl⟩

private noncomputable def GD (D : Nat) : Subgroup (GL2 (Polynomial F)) :=
  Subgroup.closure { g : GL2 (Polynomial F) | IsConst g ∨ IsUpperBd D g }

private theorem GD_mono {D₁ D₂ : Nat} (h : D₁ ≤ D₂) : GD (F := F) D₁ ≤ GD D₂ := by
  apply Subgroup.closure_mono
  intro g hg
  rcases hg with hc | ⟨hu, hdeg⟩
  · exact Or.inl hc
  · exact Or.inr ⟨hu, le_trans hdeg h⟩

private theorem mem_GD_of_euclid (g : GL2 (Polynomial F)) : ∃ D : Nat, g ∈ GD D := by
  classical
  suffices ∀ n : Nat, ∀ g : GL2 (Polynomial F), (g.1 1 0).natDegree ≤ n → ∃ D : Nat, g ∈ GD D from
    this (g.1 1 0).natDegree g le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g hdeg
    by_cases h10 : g.1 1 0 = 0
    · exact ⟨(g.1 0 1).natDegree, Subgroup.subset_closure (Or.inr ⟨h10, le_rfl⟩)⟩
    · by_cases h00 : g.1 0 0 = 0
      · let g₁ : GL2 (Polynomial F) := swapJ * g
        have hg₁10 : g₁.1 1 0 = 0 := by
          change ((swapJ (F := F)).1 * g.1) 1 0 = 0
          simp [swapJ, Matrix.mul_apply, Fin.sum_univ_two, h00]
        refine ⟨(g₁.1 0 1).natDegree, ?_⟩
        have hswap : swapJ ∈ GD (F := F) (g₁.1 0 1).natDegree :=
          Subgroup.subset_closure (Or.inl swapJ_isConst)
        have hg₁_mem : g₁ ∈ GD (g₁.1 0 1).natDegree :=
          Subgroup.subset_closure (Or.inr ⟨hg₁10, le_rfl⟩)
        have heq : g = swapJ * g₁ := by
          change g = swapJ * (swapJ * g)
          rw [← mul_assoc]
          have hjj : (swapJ : GL2 (Polynomial F)) * swapJ = 1 := by
            apply Units.ext
            exact swapJ.val_inv
          rw [hjj, one_mul]
        rw [heq]
        exact Subgroup.mul_mem _ hswap hg₁_mem
      · by_cases hlt : (g.1 0 0).natDegree < (g.1 1 0).natDegree
        · let g₁ : GL2 (Polynomial F) := swapJ * g
          have hg₁10 : g₁.1 1 0 = g.1 0 0 := by
            change ((swapJ (F := F)).1 * g.1) 1 0 = g.1 0 0
            simp [swapJ, Matrix.mul_apply, Fin.sum_univ_two]
          have hlt' : (g₁.1 1 0).natDegree < n := by
            rw [hg₁10]; exact lt_of_lt_of_le hlt hdeg
          rcases ih (g₁.1 1 0).natDegree hlt' g₁ le_rfl with ⟨D, hD⟩
          refine ⟨D, ?_⟩
          have hswap : swapJ ∈ GD (F := F) D := Subgroup.subset_closure (Or.inl swapJ_isConst)
          have heq : g = swapJ * g₁ := by
            change g = swapJ * (swapJ * g)
            rw [← mul_assoc]
            have hjj : (swapJ : GL2 (Polynomial F)) * swapJ = 1 := by
              apply Units.ext
              exact swapJ.val_inv
            rw [hjj, one_mul]
          rw [heq]
          exact Subgroup.mul_mem _ hswap hD
        · let q : Polynomial F := g.1 0 0 / g.1 1 0
          let r : Polynomial F := g.1 0 0 % g.1 1 0
          have hdiv : g.1 0 0 - q * g.1 1 0 = r := by
            have h := EuclideanDomain.div_add_mod (g.1 0 0) (g.1 1 0)
            have h' : g.1 1 0 * q + r = g.1 0 0 := h
            rw [mul_comm] at h'
            exact sub_eq_of_eq_add' h'.symm
          let g₂ : GL2 (Polynomial F) := swapJ * (elemU (-q) * g)
          have hg₂10 : g₂.1 1 0 = r := by
            change ((swapJ (F := F)).1 * ((elemU (-q)).1 * g.1)) 1 0 = r
            simp only [swapJ, elemU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
              zero_add, add_zero, neg_mul]
            rw [← sub_eq_add_neg]
            exact hdiv
          have hmem_g₂ : ∃ D₁ : Nat, g₂ ∈ GD D₁ := by
            by_cases hr0 : r = 0
            · exact ⟨(g₂.1 0 1).natDegree, Subgroup.subset_closure (Or.inr ⟨hg₂10.trans hr0, le_rfl⟩)⟩
            · have hr_deg : r.degree < (g.1 1 0).degree := Polynomial.degree_mod_lt (g.1 0 0) h10
              have hr_lt : r.natDegree < (g.1 1 0).natDegree := by
                rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree h10] at hr_deg
                exact WithBot.coe_lt_coe.mp hr_deg
              have hr_lt_n : r.natDegree < n := lt_of_lt_of_le hr_lt hdeg
              exact ih r.natDegree hr_lt_n g₂ (by rw [hg₂10])
          rcases hmem_g₂ with ⟨D₁, hD₁⟩
          refine ⟨max D₁ q.natDegree, ?_⟩
          have heq : g = elemU q * (swapJ * g₂) := by
            change g = elemU q * (swapJ * (swapJ * (elemU (-q) * g)))
            have hjj : (swapJ : GL2 (Polynomial F)) * swapJ = 1 := by
              apply Units.ext; exact swapJ.val_inv
            have huu : elemU q * elemU (-q) = 1 := by
              apply Units.ext; exact (elemU q).val_inv
            rw [← mul_assoc swapJ swapJ, hjj, one_mul, ← mul_assoc (elemU q), huu, one_mul]
          rw [heq]
          apply Subgroup.mul_mem
          · exact GD_mono (le_max_right D₁ q.natDegree)
              (Subgroup.subset_closure (Or.inr (elemU_isUpperBd q)))
          · apply Subgroup.mul_mem
            · exact Subgroup.subset_closure (Or.inl swapJ_isConst)
            · exact GD_mono (le_max_left D₁ q.natDegree) hD₁

private inductive WTag
  | onlyB0
  | headA
  | headB
  deriving DecidableEq

private inductive AltWord (F : Type) [Field F] (D : Nat) : WTag → Type
  | base (c : GL2 (Polynomial F)) (hc : IsB0 c) : AltWord F D .onlyB0
  | consA (a : GL2 (Polynomial F)) (ha : IsConst a) (hnu : ¬ IsUpper a)
      {t : WTag} (ht : t ≠ .headA) (w : AltWord F D t) : AltWord F D .headA
  | consB (b : GL2 (Polynomial F)) (hb : IsUpperBd D b) (hnc : ¬ IsConst b)
      {t : WTag} (ht : t ≠ .headB) (w : AltWord F D t) : AltWord F D .headB

private noncomputable def evalW {D : Nat} : ∀ {t : WTag}, AltWord F D t → GL2 (Polynomial F)
  | _, .base c _ => c
  | _, .consA a _ _ _ w => a * evalW w
  | _, .consB b _ _ _ w => b * evalW w

private noncomputable def mulB0 {D : Nat} (c : GL2 (Polynomial F)) (hc : IsB0 c) :
    ∀ {t : WTag}, AltWord F D t → AltWord F D t
  | _, .base c' hc' => .base (c * c') (isB0_mul hc hc')
  | _, .consA a ha hnu ht w =>
    .consA (c * a) (isConst_mul hc.1 ha)
      (fun hu => hnu (by
        have : a = c⁻¹ * (c * a) := (inv_mul_cancel_left c a).symm
        rw [this]
        exact isUpper_mul (isB0_inv hc).2 hu))
      ht w
  | _, .consB b hb hnc ht w =>
    .consB (c * b) (isUpperBd_mul (isB0_to_upperBd hc) hb)
      (fun hco => hnc (by
        have : b = c⁻¹ * (c * b) := (inv_mul_cancel_left c b).symm
        rw [this]
        exact isConst_mul (isB0_inv hc).1 hco))
      ht w

private theorem evalW_mulB0 {D : Nat} (c : GL2 (Polynomial F)) (hc : IsB0 c) :
    ∀ {t : WTag} (w : AltWord F D t), evalW (mulB0 c hc w) = c * evalW w
  | _, .base _ _ => rfl
  | _, .consA _ _ _ _ _ => mul_assoc _ _ _
  | _, .consB _ _ _ _ _ => mul_assoc _ _ _

private theorem exists_mulA {D : Nat} (a : GL2 (Polynomial F)) (ha : IsConst a)
    {t : WTag} (w : AltWord F D t) :
    ∃ (t' : WTag) (w' : AltWord F D t'), evalW w' = a * evalW w := by
  by_cases hu : IsUpper a
  · exact ⟨t, mulB0 a ⟨ha, hu⟩ w, evalW_mulB0 a ⟨ha, hu⟩ w⟩
  · cases w with
    | base c hc => exact ⟨.headA, .consA a ha hu (by decide) (.base c hc), rfl⟩
    | consB b hb hnc ht w' => exact ⟨.headA, .consA a ha hu (by decide) (.consB b hb hnc ht w'), rfl⟩
    | consA a' ha' _ ht' w' =>
      have ha'' : IsConst (a * a') := isConst_mul ha ha'
      by_cases hu'' : IsUpper (a * a')
      · have hb0 : IsB0 (a * a') := ⟨ha'', hu''⟩
        exact ⟨_, mulB0 (a * a') hb0 w', by rw [evalW_mulB0, evalW, mul_assoc]⟩
      · exact ⟨.headA, .consA (a * a') ha'' hu'' ht' w', by rw [evalW, evalW, mul_assoc]⟩

private theorem exists_mulB {D : Nat} (b : GL2 (Polynomial F)) (hb : IsUpperBd D b)
    {t : WTag} (w : AltWord F D t) :
    ∃ (t' : WTag) (w' : AltWord F D t'), evalW w' = b * evalW w := by
  by_cases hc : IsConst b
  · exact ⟨t, mulB0 b ⟨hc, hb.1⟩ w, evalW_mulB0 b ⟨hc, hb.1⟩ w⟩
  · cases w with
    | base c hc' => exact ⟨.headB, .consB b hb hc (by decide) (.base c hc'), rfl⟩
    | consA a ha hnu ht w' => exact ⟨.headB, .consB b hb hc (by decide) (.consA a ha hnu ht w'), rfl⟩
    | consB b' hb' _ ht' w' =>
      have hb'' : IsUpperBd D (b * b') := isUpperBd_mul hb hb'
      by_cases hc'' : IsConst (b * b')
      · have hb0 : IsB0 (b * b') := ⟨hc'', hb''.1⟩
        exact ⟨_, mulB0 (b * b') hb0 w', by rw [evalW_mulB0, evalW, mul_assoc]⟩
      · exact ⟨.headB, .consB (b * b') hb'' hc'' ht' w', by rw [evalW, evalW, mul_assoc]⟩

private theorem exists_word_of_mem_GD {D : Nat} {g : GL2 (Polynomial F)} (hg : g ∈ GD D) :
    ∃ (t : WTag) (w : AltWord F D t), evalW w = g := by
  have hact :
      (∀ (t : WTag) (w : AltWord F D t), ∃ (t' : WTag) (w' : AltWord F D t'), evalW w' = g * evalW w) ∧
      (∀ (t : WTag) (w : AltWord F D t), ∃ (t' : WTag) (w' : AltWord F D t'), evalW w' = g⁻¹ * evalW w) := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨?_, ?_⟩
      · intro t w
        rcases hx with ha | hb
        · exact exists_mulA x ha w
        · exact exists_mulB x hb w
      · intro t w
        rcases hx with ha | hb
        · exact exists_mulA x⁻¹ (isConst_inv ha) w
        · exact exists_mulB x⁻¹ (isUpperBd_inv hb) w
    | one =>
      refine ⟨fun t w => ⟨t, w, (one_mul _).symm⟩, fun t w => ⟨t, w, by simp⟩⟩
    | mul x y _ _ ihx ihy =>
      refine ⟨?_, ?_⟩
      · intro t w
        rcases ihy.1 t w with ⟨t₁, w₁, hw₁⟩
        rcases ihx.1 t₁ w₁ with ⟨t₂, w₂, hw₂⟩
        exact ⟨t₂, w₂, by rw [hw₂, hw₁, mul_assoc]⟩
      · intro t w
        rcases ihx.2 t w with ⟨t₁, w₁, hw₁⟩
        rcases ihy.2 t₁ w₁ with ⟨t₂, w₂, hw₂⟩
        exact ⟨t₂, w₂, by rw [hw₂, hw₁, mul_inv_rev, mul_assoc]⟩
    | inv x _ ihx =>
      exact ⟨ihx.2, fun t w => by simpa [inv_inv] using ihx.1 t w⟩
  rcases hact.1 .onlyB0 (.base 1 isB0_one) with ⟨t', w', hw'⟩
  exact ⟨t', w', by simpa [evalW] using hw'⟩

private theorem stepA_col1 {a : GL2 (Polynomial F)} (ha : IsConst a) (hnu : ¬ IsUpper a)
    {p r : Polynomial F} (hlt : r.degree < p.degree) :
    let p' := a.1 0 0 * p + a.1 0 1 * r
    let r' := a.1 1 0 * p + a.1 1 1 * r
    r' ≠ 0 ∧ p'.degree ≤ r'.degree := by
  dsimp only
  have h10_ne : a.1 1 0 ≠ 0 := hnu
  have h10_eq : a.1 1 0 = Polynomial.C ((a.1 1 0).coeff 0) :=
    Polynomial.eq_C_of_degree_le_zero (ha 1 0)
  have hγ_ne : (a.1 1 0).coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h10_eq
    exact h10_ne h10_eq
  have hdeg_γp : (a.1 1 0 * p).degree = p.degree := by
    rw [h10_eq, Polynomial.degree_C_mul hγ_ne]
  have hdeg_δr : (a.1 1 1 * r).degree < p.degree :=
    lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add (ha 1 1) (le_refl r.degree))) hlt
  have hdeg_r' : (a.1 1 0 * p + a.1 1 1 * r).degree = p.degree := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (hdeg_γp ▸ hdeg_δr), hdeg_γp]
  have hr'_ne : a.1 1 0 * p + a.1 1 1 * r ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero] at hdeg_r'
    exact not_lt_bot (hdeg_r' ▸ hlt)
  refine ⟨hr'_ne, ?_⟩
  rw [hdeg_r']
  have h00p : (a.1 0 0 * p).degree ≤ p.degree :=
    le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add (ha 0 0) (le_refl p.degree))
  have h01r : (a.1 0 1 * r).degree ≤ p.degree :=
    le_of_lt (lt_of_le_of_lt (le_trans (Polynomial.degree_mul_le _ _) (by simpa using add_le_add (ha 0 1) (le_refl r.degree))) hlt)
  exact le_trans (Polynomial.degree_add_le _ _) (max_le h00p h01r)

private theorem stepB_col1 {D : Nat} {b : GL2 (Polynomial F)} (hb : IsUpperBd D b) (hnc : ¬ IsConst b)
    {p r : Polynomial F} (hr : r ≠ 0) (hle : p.degree ≤ r.degree) :
    let p' := b.1 0 0 * p + b.1 0 1 * r
    let r' := b.1 1 0 * p + b.1 1 1 * r
    r' ≠ 0 ∧ r'.degree < p'.degree := by
  dsimp only
  rcases isUpper_diag_const hb.1 with ⟨⟨u, hu0, hu⟩, ⟨v, hv0, hv⟩⟩
  have hpos : 0 < (b.1 0 1).degree := isUpper_and_not_const hb.1 hnc
  have hr'_eq : b.1 1 0 * p + b.1 1 1 * r = Polynomial.C v * r := by
    rw [hb.1, zero_mul, zero_add, hv]
  have hr'_ne : b.1 1 0 * p + b.1 1 1 * r ≠ 0 := by
    rw [hr'_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hv0) hr
  have hr'_deg : (b.1 1 0 * p + b.1 1 1 * r).degree = r.degree := by
    rw [hr'_eq, Polynomial.degree_C_mul hv0]
  have hup_deg : (b.1 0 0 * p).degree ≤ r.degree := by
    rw [hu, Polynomial.degree_C_mul hu0]; exact hle
  have hfr_deg : r.degree < (b.1 0 1 * r).degree := by
    rw [Polynomial.degree_mul]
    have hr_bot : r.degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr hr
    rcases WithBot.ne_bot_iff_exists.mp hr_bot with ⟨dr, hdr⟩
    have h01_bot : (b.1 0 1).degree ≠ ⊥ := ne_of_gt (lt_trans (WithBot.bot_lt_coe 0) hpos)
    rcases WithBot.ne_bot_iff_exists.mp h01_bot with ⟨df, hdf⟩
    rw [← hdf] at hpos
    rw [← hdr, ← hdf, ← WithBot.coe_add]
    have hdf_pos : 0 < df := WithBot.coe_lt_coe.mp hpos
    exact WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_left hdf_pos)
  have hp'_deg : (b.1 0 0 * p + b.1 0 1 * r).degree = (b.1 0 1 * r).degree :=
    Polynomial.degree_add_eq_right_of_degree_lt (lt_of_le_of_lt hup_deg hfr_deg)
  refine ⟨hr'_ne, ?_⟩
  rw [hr'_deg, hp'_deg]
  exact hfr_deg

private theorem evalW_structure {D : Nat} :
    ∀ {t : WTag} (w : AltWord F D t),
      match t with
      | .onlyB0 => IsUpperBd D (evalW w)
      | .headA => (evalW w).1 1 0 ≠ 0 ∧ ((evalW w).1 0 0).degree ≤ ((evalW w).1 1 0).degree
      | .headB => IsUpperBd D (evalW w) ∨
          ((evalW w).1 1 0 ≠ 0 ∧ ((evalW w).1 1 0).degree < ((evalW w).1 0 0).degree)
  | _, .base c hc => isB0_to_upperBd hc
  | _, .consA a ha hnu ht w => by
    have ih := evalW_structure w
    have hcol : ((evalW w).1 1 0).degree < ((evalW w).1 0 0).degree := by
      cases w with
      | base c hc =>
        rcases isUpper_diag_const hc.2 with ⟨⟨u, hu0, hu⟩, _⟩
        change (c.1 1 0).degree < (c.1 0 0).degree
        rw [hc.2, hu, Polynomial.degree_zero, Polynomial.degree_C hu0]
        exact WithBot.bot_lt_coe 0
      | consA _ _ _ _ _ => exact absurd rfl ht
      | consB b hb hnc ht' w' =>
        rcases ih with hup | ⟨_, hlt⟩
        · rcases isUpper_diag_const hup.1 with ⟨⟨u, hu0, hu⟩, _⟩
          rw [hup.1, hu, Polynomial.degree_zero, Polynomial.degree_C hu0]
          exact WithBot.bot_lt_coe 0
        · exact hlt
    have hstep := stepA_col1 ha hnu hcol
    simpa [evalW, Matrix.mul_apply, Fin.sum_univ_two] using hstep
  | _, .consB b hb hnc ht w => by
    have ih := evalW_structure w
    cases w with
    | base c hc =>
      left
      exact isUpperBd_mul hb (isB0_to_upperBd hc)
    | consB _ _ _ _ _ => exact absurd rfl ht
    | consA a ha hnu ht' w' =>
      right
      have hstep := stepB_col1 hb hnc ih.1 ih.2
      simpa [evalW, Matrix.mul_apply, Fin.sum_univ_two] using hstep

private theorem upper_mem_GD_bound {D : Nat} {g : GL2 (Polynomial F)}
    (hg : g ∈ GD D) (hu : IsUpper g) : (g.1 0 1).natDegree ≤ D := by
  rcases exists_word_of_mem_GD hg with ⟨t, w, rfl⟩
  have hs := evalW_structure w
  cases t with
  | onlyB0 => exact hs.2
  | headA => exact absurd hu hs.1
  | headB =>
    rcases hs with hbd | ⟨hne, _⟩
    · exact hbd.2
    · exact absurd hu hne

private theorem not_fg_GL2_poly : ¬ Group.FG (GL2 (Polynomial F)) := by
  classical
  rintro ⟨S, hS⟩
  have hfin : ∀ T : Finset (GL2 (Polynomial F)), ∃ D : Nat, ∀ g ∈ T, g ∈ GD D := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert g s _ ih =>
      rcases ih with ⟨D₁, hD₁⟩
      rcases mem_GD_of_euclid g with ⟨D₂, hD₂⟩
      refine ⟨max D₁ D₂, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact GD_mono (le_max_right D₁ D₂) hD₂
      · exact GD_mono (le_max_left D₁ D₂) (hD₁ x hxs)
  rcases hfin S with ⟨D, hDS⟩
  have hle : Subgroup.closure (S : Set (GL2 (Polynomial F))) ≤ GD D :=
    (Subgroup.closure_le (GD D)).mpr (fun g hg => hDS g (Finset.mem_coe.mp hg))
  let target : GL2 (Polynomial F) := elemU (Polynomial.X ^ (D + 1))
  have hmem : target ∈ GD D := hle (by rw [hS]; trivial)
  have hbd : (target.1 0 1).natDegree ≤ D := upper_mem_GD_bound hmem rfl
  have hdeg : (target.1 0 1).natDegree = D + 1 := by
    change (Polynomial.X ^ (D + 1) : Polynomial F).natDegree = D + 1
    exact Polynomial.natDegree_X_pow (D + 1)
  omega

end OverPoly

end NagaoProof

theorem OMA.solution : type_of% @OMA.S_mo_112241.main := by
  intro F _ m hm hfg
  let i₀ : Fin m := ⟨0, by omega⟩
  let eval1 : MvPolynomial (Fin m) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = i₀ then Polynomial.X else 0)
  let inc1 : Polynomial F →+* MvPolynomial (Fin m) F :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀)
  have hcomp : ∀ p : Polynomial F, eval1 (inc1 p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | monomial n a =>
      change eval1 (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i₀) (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      have hC : eval1 (MvPolynomial.C a) = Polynomial.C a := MvPolynomial.eval₂Hom_C _ _ a
      have hX : eval1 (MvPolynomial.X i₀) = Polynomial.X := by simp [eval1]
      rw [hC, hX]
      exact Polynomial.C_mul_X_pow_eq_monomial
  have hsurj : Function.Surjective (NagaoProof.mapGL2 eval1) := by
    intro g
    refine ⟨NagaoProof.mapGL2 inc1 g, ?_⟩
    apply Units.ext
    exact Matrix.ext fun i j => hcomp (g.1 i j)
  exact NagaoProof.not_fg_GL2_poly (NagaoProof.fg_of_surjective _ hsurj hfg)
