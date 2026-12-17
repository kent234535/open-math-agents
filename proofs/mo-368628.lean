import OMAStatements.S_mo_368628

namespace OMA.P_mo_368628

open OMA.S_mo_368628

private def mulEquivOfHomInv {A B : Type*} [MulOneClass A] [MulOneClass B]
    (f : A →* B) (g : B →* A) (hfg : g.comp f = MonoidHom.id A)
    (hgf : f.comp g = MonoidHom.id B) : A ≃* B where
  toFun := f
  invFun := g
  left_inv x := congrFun (congrArg DFunLike.coe hfg) x
  right_inv y := congrFun (congrArg DFunLike.coe hgf) y
  map_mul' := f.map_mul

private lemma foldr_freeGroup_lift {h : ℕ} {F : Type*} [Group F]
    (a b : Fin h → F) (l : List (Fin h)) :
    FreeGroup.lift (Sum.elim a b)
      (l.foldr
        (fun k acc =>
          let x : FreeGroup (Fin h ⊕ Fin h) := FreeGroup.of (Sum.inl k)
          let y : FreeGroup (Fin h ⊕ Fin h) := FreeGroup.of (Sum.inr k)
          (x * y * x⁻¹ * y⁻¹) * acc) 1) =
    l.foldr (fun k acc => (a k * b k * (a k)⁻¹ * (b k)⁻¹) * acc) 1 := by
  induction l with
  | nil => simp
  | cons k ks ih => simp [ih]

private lemma foldr_comm_one {h : ℕ} {C : Type*} [CommGroup C]
    (a b : Fin h → C) (l : List (Fin h)) :
    l.foldr (fun k acc => (a k * b k * (a k)⁻¹ * (b k)⁻¹) * acc) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldr_cons, ih, mul_one]
    have h1 : a k * b k * (a k)⁻¹ * (b k)⁻¹ = (a k * (a k)⁻¹) * (b k * (b k)⁻¹) := by
      ac_rfl
    rw [h1, mul_inv_cancel, mul_inv_cancel, mul_one]

private def surfaceHomEquiv (h : ℕ) (F : Type*) [Group F] :
    (SurfaceGroup h →* F) ≃ SurfaceTuples h F where
  toFun f :=
    ⟨(fun i => f (PresentedGroup.of (Sum.inl i)), fun i => f (PresentedGroup.of (Sum.inr i))), by
      have hrel : PresentedGroup.mk ({surfaceRelator h} : Set (FreeGroup (Fin h ⊕ Fin h)))
          (surfaceRelator h) = 1 :=
        PresentedGroup.one_of_mem (Set.mem_singleton _)
      have hcomp : f.comp (PresentedGroup.mk {surfaceRelator h}) =
          FreeGroup.lift (Sum.elim (fun i => f (PresentedGroup.of (Sum.inl i)))
            (fun i => f (PresentedGroup.of (Sum.inr i)))) := by
        apply FreeGroup.ext_hom
        intro x
        cases x <;> simp [PresentedGroup.of]
      have h1 : f (PresentedGroup.mk {surfaceRelator h} (surfaceRelator h)) = 1 := by
        rw [hrel, map_one]
      have h2 : (f.comp (PresentedGroup.mk {surfaceRelator h})) (surfaceRelator h) = 1 := h1
      rw [hcomp] at h2
      simpa [surfaceRelator, foldr_freeGroup_lift] using h2⟩
  invFun ab :=
    PresentedGroup.toGroup (rels := {surfaceRelator h}) (f := Sum.elim ab.1.1 ab.1.2) (by
      rintro r hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      exact (foldr_freeGroup_lift ab.1.1 ab.1.2 (List.finRange h)).trans ab.2)
  left_inv f := by
    apply PresentedGroup.ext
    intro x
    cases x with
    | inl i => simp [PresentedGroup.toGroup.of]
    | inr i => simp [PresentedGroup.toGroup.of]
  right_inv ab := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [PresentedGroup.toGroup.of]

private lemma foldr_zpow_mul {h : ℕ} {C : Type*} [CommGroup C]
    (u v : Fin h ⊕ Fin h → ℤ) (g₁ g₂ : Fin h → C) (l : List (Fin h)) :
    l.foldr (fun i acc => (g₁ i ^ (u (Sum.inl i) + v (Sum.inl i)) *
        g₂ i ^ (u (Sum.inr i) + v (Sum.inr i))) * acc) 1 =
      l.foldr (fun i acc => (g₁ i ^ u (Sum.inl i) * g₂ i ^ u (Sum.inr i)) * acc) 1 *
      l.foldr (fun i acc => (g₁ i ^ v (Sum.inl i) * g₂ i ^ v (Sum.inr i)) * acc) 1 := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih, zpow_add, zpow_add]
    ac_rfl

private lemma foldr_zpow_zero {h : ℕ} {C : Type*} [CommGroup C]
    (g₁ g₂ : Fin h → C) (l : List (Fin h)) :
    l.foldr (fun i acc => (g₁ i ^ (0 : ℤ) * g₂ i ^ (0 : ℤ)) * acc) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldr_cons, ih, zpow_zero, zpow_zero, mul_one, mul_one]

private lemma foldr_zpow_single_inl {h : ℕ} {C : Type*} [CommGroup C]
    (g₁ g₂ : Fin h → C) (i₀ : Fin h) (l : List (Fin h)) (hl : l.Nodup) :
    l.foldr (fun i acc =>
      (g₁ i ^ (if (Sum.inl i : Fin h ⊕ Fin h) = Sum.inl i₀ then (1 : ℤ) else 0) *
       g₂ i ^ (if (Sum.inr i : Fin h ⊕ Fin h) = Sum.inl i₀ then (1 : ℤ) else 0)) * acc) 1 =
    if i₀ ∈ l then g₁ i₀ else 1 := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2]
    by_cases hk : k = i₀
    · subst hk
      simp [hl.1]
    · have hk' : i₀ ≠ k := Ne.symm hk
      simp [hk, hk']

private lemma foldr_zpow_single_inr {h : ℕ} {C : Type*} [CommGroup C]
    (g₁ g₂ : Fin h → C) (i₀ : Fin h) (l : List (Fin h)) (hl : l.Nodup) :
    l.foldr (fun i acc =>
      (g₁ i ^ (if (Sum.inl i : Fin h ⊕ Fin h) = Sum.inr i₀ then (1 : ℤ) else 0) *
       g₂ i ^ (if (Sum.inr i : Fin h ⊕ Fin h) = Sum.inr i₀ then (1 : ℤ) else 0)) * acc) 1 =
    if i₀ ∈ l then g₂ i₀ else 1 := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2]
    by_cases hk : k = i₀
    · subst hk
      simp [hl.1]
    · have hk' : i₀ ≠ k := Ne.symm hk
      simp [hk, hk']

private lemma foldr_eval_coord {h : ℕ} (v : Fin h ⊕ Fin h → ℤ)
    (y : Fin h ⊕ Fin h) (l : List (Fin h)) (hl : l.Nodup) :
    Multiplicative.toAdd
      (l.foldr (fun i (acc : Multiplicative (Fin h ⊕ Fin h → ℤ)) =>
        (Multiplicative.ofAdd (fun z : Fin h ⊕ Fin h => if z = Sum.inl i then (1 : ℤ) else 0) ^
            v (Sum.inl i) *
         Multiplicative.ofAdd (fun z : Fin h ⊕ Fin h => if z = Sum.inr i then (1 : ℤ) else 0) ^
            v (Sum.inr i)) * acc) 1) y =
    match y with
    | Sum.inl i₀ => if i₀ ∈ l then v (Sum.inl i₀) else 0
    | Sum.inr i₀ => if i₀ ∈ l then v (Sum.inr i₀) else 0 := by
  induction l with
  | nil => cases y <;> simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, toAdd_mul, Pi.add_apply, ih hl.2]
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, Pi.add_apply,
      Pi.smul_apply, zsmul_eq_mul, mul_ite, mul_one, mul_zero]
    cases y with
    | inl i₀ =>
      by_cases hk : i₀ = k
      · subst hk
        simp [hl.1]
      · simp [hk]
    | inr i₀ =>
      by_cases hk : i₀ = k
      · subst hk
        simp [hl.1]
      · simp [hk]

private def surfaceAbelianizationEquiv (h : ℕ) :
    Abelianization (SurfaceGroup h) ≃* Multiplicative (Fin h ⊕ Fin h → ℤ) := by
  let genToVec : Fin h ⊕ Fin h → Multiplicative (Fin h ⊕ Fin h → ℤ) :=
    fun x => Multiplicative.ofAdd (fun y => if y = x then (1 : ℤ) else 0)
  let toVec : SurfaceGroup h →* Multiplicative (Fin h ⊕ Fin h → ℤ) :=
    PresentedGroup.toGroup (rels := {surfaceRelator h}) (f := genToVec) (by
      rintro r hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      have h1 : FreeGroup.lift genToVec (surfaceRelator h) =
          FreeGroup.lift (Sum.elim (fun i => genToVec (Sum.inl i)) (fun i => genToVec (Sum.inr i)))
            (surfaceRelator h) := by
        congr 2; funext x; cases x <;> rfl
      rw [h1, surfaceRelator, foldr_freeGroup_lift]
      exact foldr_comm_one _ _ _)
  let fwd : Abelianization (SurfaceGroup h) →* Multiplicative (Fin h ⊕ Fin h → ℤ) :=
    Abelianization.lift toVec
  let bwd : Multiplicative (Fin h ⊕ Fin h → ℤ) →* Abelianization (SurfaceGroup h) :=
    { toFun := fun v =>
        (List.finRange h).foldr (fun i acc =>
          (Abelianization.of (PresentedGroup.of (Sum.inl i)) ^ (Multiplicative.toAdd v (Sum.inl i)) *
           Abelianization.of (PresentedGroup.of (Sum.inr i)) ^ (Multiplicative.toAdd v (Sum.inr i))) *
          acc) 1
      map_one' := by
        simp only [toAdd_one, Pi.zero_apply]
        exact foldr_zpow_zero
          (fun i => Abelianization.of (PresentedGroup.of (Sum.inl i) : SurfaceGroup h))
          (fun i => Abelianization.of (PresentedGroup.of (Sum.inr i) : SurfaceGroup h))
          (List.finRange h)
      map_mul' := fun u v => by
        simpa [toAdd_mul] using foldr_zpow_mul (Multiplicative.toAdd u) (Multiplicative.toAdd v)
          (fun i => Abelianization.of (PresentedGroup.of (Sum.inl i) : SurfaceGroup h))
          (fun i => Abelianization.of (PresentedGroup.of (Sum.inr i) : SurfaceGroup h))
          (List.finRange h) }
  refine mulEquivOfHomInv fwd bwd ?_ ?_
  · apply Abelianization.hom_ext
    apply PresentedGroup.ext
    intro x
    cases x with
    | inl i₀ =>
      change bwd (fwd (Abelianization.of (PresentedGroup.of (Sum.inl i₀)))) =
        Abelianization.of (PresentedGroup.of (Sum.inl i₀))
      have hfv : fwd (Abelianization.of (PresentedGroup.of (Sum.inl i₀))) =
          genToVec (Sum.inl i₀) := by
        simp [fwd, toVec, Abelianization.lift_apply_of, PresentedGroup.toGroup.of]
      rw [hfv]
      have hsingle := foldr_zpow_single_inl
        (fun i => Abelianization.of (PresentedGroup.of (Sum.inl i) : SurfaceGroup h))
        (fun i => Abelianization.of (PresentedGroup.of (Sum.inr i) : SurfaceGroup h))
        i₀ (List.finRange h) (List.nodup_finRange h)
      simpa [bwd, genToVec, List.mem_finRange] using hsingle
    | inr i₀ =>
      change bwd (fwd (Abelianization.of (PresentedGroup.of (Sum.inr i₀)))) =
        Abelianization.of (PresentedGroup.of (Sum.inr i₀))
      have hfv : fwd (Abelianization.of (PresentedGroup.of (Sum.inr i₀))) =
          genToVec (Sum.inr i₀) := by
        simp [fwd, toVec, Abelianization.lift_apply_of, PresentedGroup.toGroup.of]
      rw [hfv]
      have hsingle := foldr_zpow_single_inr
        (fun i => Abelianization.of (PresentedGroup.of (Sum.inl i) : SurfaceGroup h))
        (fun i => Abelianization.of (PresentedGroup.of (Sum.inr i) : SurfaceGroup h))
        i₀ (List.finRange h) (List.nodup_finRange h)
      simpa [bwd, genToVec, List.mem_finRange] using hsingle
  · apply MonoidHom.ext
    intro v
    apply Multiplicative.toAdd.injective
    funext y
    have hmap : ∀ l : List (Fin h),
        fwd (l.foldr (fun i acc =>
          (Abelianization.of (PresentedGroup.of (Sum.inl i)) ^ (Multiplicative.toAdd v (Sum.inl i)) *
           Abelianization.of (PresentedGroup.of (Sum.inr i)) ^ (Multiplicative.toAdd v (Sum.inr i))) *
          acc) 1) =
        l.foldr (fun i acc =>
          (genToVec (Sum.inl i) ^ (Multiplicative.toAdd v (Sum.inl i)) *
           genToVec (Sum.inr i) ^ (Multiplicative.toAdd v (Sum.inr i))) * acc) 1 := by
      intro l
      induction l with
      | nil => simp
      | cons k ks ih =>
        simp only [List.foldr_cons, map_mul, map_zpow, ih]
        congr 2 <;> simp [fwd, toVec, Abelianization.lift_apply_of, PresentedGroup.toGroup.of]
    change Multiplicative.toAdd (fwd ((List.finRange h).foldr (fun i acc =>
      (Abelianization.of (PresentedGroup.of (Sum.inl i)) ^ (Multiplicative.toAdd v (Sum.inl i)) *
       Abelianization.of (PresentedGroup.of (Sum.inr i)) ^ (Multiplicative.toAdd v (Sum.inr i))) *
      acc) 1)) y = Multiplicative.toAdd v y
    rw [hmap]
    have hev := foldr_eval_coord (Multiplicative.toAdd v) y (List.finRange h) (List.nodup_finRange h)
    cases y with
    | inl i₀ => simpa [genToVec, List.mem_finRange] using hev
    | inr i₀ => simpa [genToVec, List.mem_finRange] using hev

private lemma fiberPreserving_iff {N Q : Type} [Group N] [Group Q]
    (φ₁ φ₂ : Q →* MulAut N) :
    (∃ Φ : N ⋊[φ₁] Q ≃* N ⋊[φ₂] Q,
      (∀ n : N, (Φ (SemidirectProduct.inl n)).right = 1) ∧
      (∀ n : N, (Φ.symm (SemidirectProduct.inl n)).right = 1)) ↔
    (∃ (α : MulAut N) (β : MulAut Q) (c : Q → N),
      (∀ q₁ q₂ : Q, c (q₁ * q₂) = c q₁ * φ₂ (β q₁) (c q₂)) ∧
      (∀ (q : Q) (n : N), α (φ₁ q n) = c q * φ₂ (β q) (α n) * (c q)⁻¹)) := by
  constructor
  · rintro ⟨Φ, hΦ, hΦs⟩
    have hΦ_inl : ∀ n : N, Φ (SemidirectProduct.inl n) =
        SemidirectProduct.inl (Φ (SemidirectProduct.inl n)).left := fun n => by
      ext
      · rfl
      · exact hΦ n
    have hΦs_inl : ∀ n : N, Φ.symm (SemidirectProduct.inl n) =
        SemidirectProduct.inl (Φ.symm (SemidirectProduct.inl n)).left := fun n => by
      ext
      · rfl
      · exact hΦs n
    let α : MulAut N :=
      { toFun := fun n => (Φ (SemidirectProduct.inl n)).left
        invFun := fun n => (Φ.symm (SemidirectProduct.inl n)).left
        left_inv := fun n => by
          have h1 := congrArg SemidirectProduct.left (Φ.symm_apply_apply (SemidirectProduct.inl n))
          rw [hΦ_inl n] at h1
          exact h1
        right_inv := fun n => by
          have h1 := congrArg SemidirectProduct.left (Φ.apply_symm_apply (SemidirectProduct.inl n))
          rw [hΦs_inl n] at h1
          exact h1
        map_mul' := fun n₁ n₂ => by
          have h1 := congrArg SemidirectProduct.left (map_mul Φ (SemidirectProduct.inl n₁)
            (SemidirectProduct.inl n₂))
          rw [← map_mul SemidirectProduct.inl] at h1
          simp only [SemidirectProduct.mul_left, hΦ, map_one, MulAut.one_apply] at h1
          exact h1 }
    have hΦ_right_mul : ∀ (n : N) (q : Q),
        (Φ (SemidirectProduct.mk n q)).right = (Φ (SemidirectProduct.inr q)).right := fun n q => by
      have hdecomp : SemidirectProduct.mk (φ := φ₁) n q =
          SemidirectProduct.inl n * SemidirectProduct.inr q := by
        ext <;> simp
      rw [hdecomp, map_mul, SemidirectProduct.mul_right, hΦ n, one_mul]
    have hΦs_right_mul : ∀ (n : N) (q : Q),
        (Φ.symm (SemidirectProduct.mk n q)).right = (Φ.symm (SemidirectProduct.inr q)).right :=
      fun n q => by
        have hdecomp : SemidirectProduct.mk (φ := φ₂) n q =
            SemidirectProduct.inl n * SemidirectProduct.inr q := by
          ext <;> simp
        rw [hdecomp, map_mul, SemidirectProduct.mul_right, hΦs n, one_mul]
    let β : MulAut Q :=
      { toFun := fun q => (Φ (SemidirectProduct.inr q)).right
        invFun := fun q => (Φ.symm (SemidirectProduct.inr q)).right
        left_inv := fun q => by
          have h1 := congrArg SemidirectProduct.right (Φ.symm_apply_apply (SemidirectProduct.inr q))
          rw [hΦs_right_mul] at h1
          exact h1
        right_inv := fun q => by
          have h1 := congrArg SemidirectProduct.right (Φ.apply_symm_apply (SemidirectProduct.inr q))
          rw [hΦ_right_mul] at h1
          exact h1
        map_mul' := fun q₁ q₂ => by
          have h1 := congrArg SemidirectProduct.right (map_mul Φ (SemidirectProduct.inr q₁)
            (SemidirectProduct.inr q₂))
          rw [← map_mul SemidirectProduct.inr] at h1
          exact h1 }
    let c : Q → N := fun q => (Φ (SemidirectProduct.inr q)).left
    refine ⟨α, β, c, ?_, ?_⟩
    · intro q₁ q₂
      have h1 := congrArg SemidirectProduct.left (map_mul Φ (SemidirectProduct.inr q₁)
        (SemidirectProduct.inr q₂))
      rw [← map_mul SemidirectProduct.inr] at h1
      exact h1
    · intro q n
      have hrel : SemidirectProduct.inl (φ := φ₁) (φ₁ q n) * SemidirectProduct.inr q =
          SemidirectProduct.inr q * SemidirectProduct.inl n := by
        ext <;> simp
      have h1 := congrArg (fun x => (Φ x).left) hrel
      simp only [map_mul, SemidirectProduct.mul_left, hΦ, map_one, MulAut.one_apply] at h1
      have h1' : α (φ₁ q n) * c q = c q * φ₂ (β q) (α n) := h1
      exact eq_mul_inv_of_mul_eq h1'
  · rintro ⟨α, β, c, hc, hconj⟩
    let toF : N ⋊[φ₁] Q → N ⋊[φ₂] Q := fun x => ⟨α x.left * c x.right, β x.right⟩
    let invF : N ⋊[φ₂] Q → N ⋊[φ₁] Q :=
      fun y => ⟨α.symm (y.left * (c (β.symm y.right))⁻¹), β.symm y.right⟩
    let Φ : N ⋊[φ₁] Q ≃* N ⋊[φ₂] Q :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => by
          ext <;> simp [toF, invF]
        right_inv := fun y => by
          ext <;> simp [toF, invF]
        map_mul' := fun x₁ x₂ => by
          ext
          · change α (x₁.left * φ₁ x₁.right x₂.left) * c (x₁.right * x₂.right) =
              (α x₁.left * c x₁.right) * φ₂ (β x₁.right) (α x₂.left * c x₂.right)
            rw [map_mul, hc, map_mul, hconj]
            simp only [mul_assoc, inv_mul_cancel_left]
          · change β (x₁.right * x₂.right) = β x₁.right * β x₂.right
            exact map_mul β x₁.right x₂.right }
    refine ⟨Φ, ?_, ?_⟩
    · intro n
      change β 1 = 1
      exact map_one β
    · intro n
      change β.symm 1 = 1
      exact map_one β.symm

private def abelianizationSemidirectEquiv {N Q : Type} [Group N] [Group Q]
    (φ : Q →* MulAut N) :
    Abelianization (N ⋊[φ] Q) ≃*
      (Abelianization N ⧸ coinvariantSubgroup φ) × Abelianization Q := by
  let fN : N →* (Abelianization N ⧸ coinvariantSubgroup φ) × Abelianization Q :=
    MonoidHom.inl (Abelianization N ⧸ coinvariantSubgroup φ) (Abelianization Q)
      |>.comp ((QuotientGroup.mk' (coinvariantSubgroup φ)).comp Abelianization.of)
  let fQ : Q →* (Abelianization N ⧸ coinvariantSubgroup φ) × Abelianization Q :=
    MonoidHom.inr (Abelianization N ⧸ coinvariantSubgroup φ) (Abelianization Q)
      |>.comp Abelianization.of
  have hcompat : ∀ q : Q, fN.comp (φ q).toMonoidHom =
      (MulAut.conj (fQ q)).toMonoidHom.comp fN := by
    intro q
    apply MonoidHom.ext
    intro n
    apply Prod.ext
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        fN, fQ, MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.fst_mul, Prod.fst_inv,
        one_mul, inv_one, mul_one, QuotientGroup.mk'_apply]
      rw [eq_comm, QuotientGroup.eq]
      have hmem : Abelianization.of (φ q n) * (Abelianization.of n)⁻¹ ∈ coinvariantSubgroup φ :=
        Subgroup.subset_closure ⟨q, n, rfl⟩
      simpa [mul_comm] using hmem
    · simp [fN, fQ]
  let fwd : Abelianization (N ⋊[φ] Q) →*
      (Abelianization N ⧸ coinvariantSubgroup φ) × Abelianization Q :=
    Abelianization.lift (SemidirectProduct.lift fN fQ hcompat)
  let gN : Abelianization N ⧸ coinvariantSubgroup φ →* Abelianization (N ⋊[φ] Q) :=
    QuotientGroup.lift (coinvariantSubgroup φ)
      (Abelianization.map (SemidirectProduct.inl (φ := φ))) (by
      have hle : coinvariantSubgroup φ ≤
          (Abelianization.map (SemidirectProduct.inl (φ := φ))).ker := by
        rw [coinvariantSubgroup, Subgroup.closure_le]
        rintro _ ⟨q, n, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, Abelianization.map_of,
          Abelianization.map_of]
        have hconj : SemidirectProduct.inl (φ := φ) (φ q n) =
            SemidirectProduct.inr q * SemidirectProduct.inl n * (SemidirectProduct.inr q)⁻¹ := by
          ext <;> simp
        rw [hconj, map_mul, map_mul, map_inv]
        have hcomm : Abelianization.of (SemidirectProduct.inr (φ := φ) q) *
            Abelianization.of (SemidirectProduct.inl n) *
            (Abelianization.of (SemidirectProduct.inr q))⁻¹ =
            Abelianization.of (SemidirectProduct.inl n) := by
          rw [mul_comm _ (Abelianization.of (SemidirectProduct.inl n)), mul_assoc,
            mul_inv_cancel, mul_one]
        rw [hcomm, mul_inv_cancel]
      exact fun x hx => hle hx)
  let gQ : Abelianization Q →* Abelianization (N ⋊[φ] Q) :=
    Abelianization.map (SemidirectProduct.inr (φ := φ))
  let bwd : (Abelianization N ⧸ coinvariantSubgroup φ) × Abelianization Q →*
      Abelianization (N ⋊[φ] Q) :=
    { toFun := fun p => gN p.1 * gQ p.2
      map_one' := by simp
      map_mul' := fun p₁ p₂ => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        ac_rfl }
  refine mulEquivOfHomInv fwd bwd ?_ ?_
  · apply Abelianization.hom_ext
    apply SemidirectProduct.hom_ext
    · apply MonoidHom.ext
      intro n
      change bwd (fwd (Abelianization.of (SemidirectProduct.inl n))) =
        Abelianization.of (SemidirectProduct.inl n)
      simp [fwd, bwd, fN, gN, Abelianization.lift_apply_of, Abelianization.map_of]
    · apply MonoidHom.ext
      intro q
      change bwd (fwd (Abelianization.of (SemidirectProduct.inr q))) =
        Abelianization.of (SemidirectProduct.inr q)
      simp [fwd, bwd, fQ, gQ, Abelianization.lift_apply_of, Abelianization.map_of]
  · apply MonoidHom.ext
    rintro ⟨qn, qq⟩
    induction qn using QuotientGroup.induction_on with | H an =>
    induction an using QuotientGroup.induction_on with | H n =>
    induction qq using QuotientGroup.induction_on with | H q =>
    change fwd (gN (QuotientGroup.mk' (coinvariantSubgroup φ) (Abelianization.of n)) *
        gQ (Abelianization.of q)) =
      (QuotientGroup.mk' (coinvariantSubgroup φ) (Abelianization.of n), Abelianization.of q)
    simp [fwd, gN, gQ, fN, fQ, Abelianization.map_of, Abelianization.lift_apply_of]

private def torusEquiv : SurfaceGroup 1 ≃* Multiplicative (ℤ × ℤ) := by
  let a : SurfaceGroup 1 := PresentedGroup.of (Sum.inl 0)
  let b : SurfaceGroup 1 := PresentedGroup.of (Sum.inr 0)
  have hcomm : a * b = b * a := by
    have hrel : PresentedGroup.mk ({surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1)))
        (surfaceRelator 1) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    have hrel' : PresentedGroup.mk ({surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1)))
        (FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inr 0) *
          (FreeGroup.of (Sum.inl 0))⁻¹ * (FreeGroup.of (Sum.inr 0))⁻¹) = 1 := by
      simpa [surfaceRelator, List.finRange_succ, List.finRange_zero] using hrel
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := by
      simpa [a, b, PresentedGroup.of, map_mul, map_inv] using hrel'
    have h2 : a * b * a⁻¹ = b := eq_of_mul_inv_eq_one h1
    exact eq_mul_of_mul_inv_eq h2
  have hcomm_inv_left : a⁻¹ * b = b * a⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul]
    exact (by rw [← mul_assoc, hcomm, mul_assoc, mul_inv_cancel, mul_one] : a * (b * a⁻¹) = b).symm
  have hcomm_zpow_right : ∀ n : ℤ, b * a ^ n = a ^ n * b := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add, zpow_one, ← mul_assoc, ih, mul_assoc, hcomm.symm, ← mul_assoc]
    | pred k ih =>
      rw [zpow_sub, zpow_one, ← mul_assoc, ih, mul_assoc, hcomm_inv_left.symm, ← mul_assoc]
  have hcomm_inv_right : ∀ n : ℤ, b⁻¹ * a ^ n = a ^ n * b⁻¹ := fun n => by
    rw [inv_mul_eq_iff_eq_mul]
    exact (by
      rw [← mul_assoc, hcomm_zpow_right n, mul_assoc, mul_inv_cancel, mul_one] :
        b * (a ^ n * b⁻¹) = a ^ n).symm
  have hcomm_zpow : ∀ m n : ℤ, b ^ m * a ^ n = a ^ n * b ^ m := fun m n => by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add, zpow_one, mul_assoc, hcomm_zpow_right n, ← mul_assoc, ih, mul_assoc]
    | pred k ih => rw [zpow_sub, zpow_one, mul_assoc, hcomm_inv_right n, ← mul_assoc, ih, mul_assoc]
  let fwd : SurfaceGroup 1 →* Multiplicative (ℤ × ℤ) :=
    PresentedGroup.toGroup (rels := {surfaceRelator 1})
      (f := Sum.elim (fun _ => Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
                     (fun _ => Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))) (by
      rintro r hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      rw [surfaceRelator, foldr_freeGroup_lift]
      exact foldr_comm_one _ _ _)
  let bwd : Multiplicative (ℤ × ℤ) →* SurfaceGroup 1 :=
    { toFun := fun p => a ^ (Multiplicative.toAdd p).1 * b ^ (Multiplicative.toAdd p).2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        calc
          a ^ (Multiplicative.toAdd p).1 * a ^ (Multiplicative.toAdd q).1 *
              (b ^ (Multiplicative.toAdd p).2 * b ^ (Multiplicative.toAdd q).2)
            = a ^ (Multiplicative.toAdd p).1 *
                (a ^ (Multiplicative.toAdd q).1 * b ^ (Multiplicative.toAdd p).2) *
                b ^ (Multiplicative.toAdd q).2 := by simp only [mul_assoc]
          _ = a ^ (Multiplicative.toAdd p).1 *
                (b ^ (Multiplicative.toAdd p).2 * a ^ (Multiplicative.toAdd q).1) *
                b ^ (Multiplicative.toAdd q).2 := by
                rw [hcomm_zpow (Multiplicative.toAdd p).2 (Multiplicative.toAdd q).1]
          _ = (a ^ (Multiplicative.toAdd p).1 * b ^ (Multiplicative.toAdd p).2) *
                (a ^ (Multiplicative.toAdd q).1 * b ^ (Multiplicative.toAdd q).2) := by
                simp only [mul_assoc] }
  refine mulEquivOfHomInv fwd bwd ?_ ?_
  · apply PresentedGroup.ext
    intro x
    cases x with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change bwd (fwd a) = a
      simp [fwd, bwd, a, PresentedGroup.toGroup.of]
    | inr i =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change bwd (fwd b) = b
      simp [fwd, bwd, b, PresentedGroup.toGroup.of]
  · apply MonoidHom.ext
    intro p
    apply Multiplicative.toAdd.injective
    have ha : fwd a = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) := by
      simp [fwd, a, PresentedGroup.toGroup.of]
    have hb : fwd b = Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) := by
      simp [fwd, b, PresentedGroup.toGroup.of]
    change Multiplicative.toAdd (fwd (a ^ (Multiplicative.toAdd p).1 *
      b ^ (Multiplicative.toAdd p).2)) = Multiplicative.toAdd p
    rw [map_mul, map_zpow, map_zpow, ha, hb]
    apply Prod.ext <;> simp

private lemma iso_preserves_invariants {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    (∀ (F : Type) [Group F], Nonempty ((G₁ →* F) ≃ (G₂ →* F))) ∧
    (commutator G₁ ≤ Subgroup.center G₁ ↔ commutator G₂ ≤ Subgroup.center G₂) := by
  refine ⟨fun F _ => ⟨{ toFun := fun f => f.comp e.symm.toMonoidHom
                        invFun := fun g => g.comp e.toMonoidHom
                        left_inv := fun f => by ext x; simp
                        right_inv := fun g => by ext y; simp }⟩, ?_⟩
  have hdir : ∀ {H₁ H₂ : Type} [Group H₁] [Group H₂] (φ : H₁ ≃* H₂),
      commutator H₁ ≤ Subgroup.center H₁ → commutator H₂ ≤ Subgroup.center H₂ := by
    intro H₁ H₂ _ _ φ h1
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro z
    have hmem : @Bracket.bracket H₁ H₁ commutatorElement (φ.symm x) (φ.symm y) ∈ commutator H₁ := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨φ.symm x, φ.symm y, rfl⟩
    have hcent := (Subgroup.mem_center_iff.mp (h1 hmem)) (φ.symm z)
    have hmap := congrArg φ hcent
    simpa [commutatorElement_def, map_mul, map_inv] using hmap
  exact ⟨hdir e, hdir e.symm⟩

private def semidirectSurfaceHomEquiv {g b : ℕ}
    (φ : SurfaceGroup b →* MulAut (SurfaceGroup g)) (F : Type) [Group F] :
    (SurfaceGroup g ⋊[φ] SurfaceGroup b →* F) ≃ EquivariantSurfaceTuples φ F where
  toFun f :=
    ⟨(surfaceHomEquiv g F (f.comp SemidirectProduct.inl),
      surfaceHomEquiv b F (f.comp SemidirectProduct.inr)), by
      intro j i
      have hleft : PresentedGroup.toGroup (rels := {surfaceRelator g})
          (f := Sum.elim (surfaceHomEquiv g F (f.comp SemidirectProduct.inl)).1.1
                         (surfaceHomEquiv g F (f.comp SemidirectProduct.inl)).1.2)
          (by
            rintro r hr
            rcases Set.mem_singleton_iff.mp hr with rfl
            exact (foldr_freeGroup_lift _ _ (List.finRange g)).trans
              (surfaceHomEquiv g F (f.comp SemidirectProduct.inl)).2) =
          f.comp SemidirectProduct.inl :=
        (surfaceHomEquiv g F).left_inv (f.comp SemidirectProduct.inl)
      rw [hleft]
      have hrel : SemidirectProduct.inl (φ := φ) (φ (PresentedGroup.of j) (PresentedGroup.of i)) =
          SemidirectProduct.inr (PresentedGroup.of j) *
            SemidirectProduct.inl (PresentedGroup.of i) *
            (SemidirectProduct.inr (PresentedGroup.of j))⁻¹ := by
        ext <;> simp
      change f (SemidirectProduct.inl (φ (PresentedGroup.of j) (PresentedGroup.of i))) = _
      rw [hrel, map_mul, map_mul, map_inv]
      cases j <;> cases i <;> rfl⟩
  invFun p :=
    let fN : SurfaceGroup g →* F := (surfaceHomEquiv g F).symm p.1.1
    let fQ : SurfaceGroup b →* F := (surfaceHomEquiv b F).symm p.1.2
    SemidirectProduct.lift fN fQ (by
      intro q
      induction q using PresentedGroup.induction_on with | _ w =>
      induction w using FreeGroup.induction_on with
      | C1 =>
        apply MonoidHom.ext
        intro n
        simp
      | of j =>
        apply PresentedGroup.ext
        intro i
        change fN (φ (PresentedGroup.of j) (PresentedGroup.of i)) =
          fQ (PresentedGroup.of j) * fN (PresentedGroup.of i) * (fQ (PresentedGroup.of j))⁻¹
        have hfQ : fQ (PresentedGroup.of j) = Sum.elim p.1.2.1.1 p.1.2.1.2 j :=
          PresentedGroup.toGroup.of (by
            rintro r hr
            rcases Set.mem_singleton_iff.mp hr with rfl
            exact (foldr_freeGroup_lift _ _ (List.finRange b)).trans p.1.2.2)
        have hfN : fN (PresentedGroup.of i) = Sum.elim p.1.1.1.1 p.1.1.1.2 i :=
          PresentedGroup.toGroup.of (by
            rintro r hr
            rcases Set.mem_singleton_iff.mp hr with rfl
            exact (foldr_freeGroup_lift _ _ (List.finRange g)).trans p.1.1.2)
        rw [hfQ, hfN]
        exact p.2 j i
      | inv_of j hj =>
        apply MonoidHom.ext
        intro n
        change fN (φ (PresentedGroup.of j)⁻¹ n) =
          fQ (PresentedGroup.of j)⁻¹ * fN n * (fQ (PresentedGroup.of j)⁻¹)⁻¹
        have h1 : fN (φ (PresentedGroup.of j) (φ (PresentedGroup.of j)⁻¹ n)) =
            fQ (PresentedGroup.of j) * fN (φ (PresentedGroup.of j)⁻¹ n) *
              (fQ (PresentedGroup.of j))⁻¹ :=
          congrFun (congrArg DFunLike.coe hj) (φ (PresentedGroup.of j)⁻¹ n)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
        rw [map_inv fQ, inv_inv]
        calc
          fN (φ (PresentedGroup.of j)⁻¹ n)
            = (fQ (PresentedGroup.of j))⁻¹ *
                (fQ (PresentedGroup.of j) * fN (φ (PresentedGroup.of j)⁻¹ n) *
                  (fQ (PresentedGroup.of j))⁻¹) *
                fQ (PresentedGroup.of j) := by
              simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
          _ = (fQ (PresentedGroup.of j))⁻¹ * fN n * fQ (PresentedGroup.of j) := by
              rw [← h1]
      | mul w₁ w₂ hw₁ hw₂ =>
        apply MonoidHom.ext
        intro n
        have h1 : fN (φ (PresentedGroup.mk _ w₁) (φ (PresentedGroup.mk _ w₂) n)) =
            fQ (PresentedGroup.mk _ w₁) * fN (φ (PresentedGroup.mk _ w₂) n) *
              (fQ (PresentedGroup.mk _ w₁))⁻¹ :=
          congrFun (congrArg DFunLike.coe hw₁) (φ (PresentedGroup.mk _ w₂) n)
        have h2 : fN (φ (PresentedGroup.mk _ w₂) n) =
            fQ (PresentedGroup.mk _ w₂) * fN n * (fQ (PresentedGroup.mk _ w₂))⁻¹ :=
          congrFun (congrArg DFunLike.coe hw₂) n
        change fN (φ (PresentedGroup.mk _ (w₁ * w₂)) n) =
          fQ (PresentedGroup.mk _ (w₁ * w₂)) * fN n * (fQ (PresentedGroup.mk _ (w₁ * w₂)))⁻¹
        rw [map_mul (PresentedGroup.mk _), map_mul φ, MulAut.mul_apply, h1, h2, map_mul fQ,
          mul_inv_rev]
        simp only [mul_assoc])
  left_inv f := by
    apply SemidirectProduct.hom_ext
    · simpa only [SemidirectProduct.lift_comp_inl] using
        (surfaceHomEquiv g F).symm_apply_apply (f.comp SemidirectProduct.inl)
    · simpa only [SemidirectProduct.lift_comp_inr] using
        (surfaceHomEquiv b F).symm_apply_apply (f.comp SemidirectProduct.inr)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · simpa only [SemidirectProduct.lift_comp_inl] using
        (surfaceHomEquiv g F).apply_symm_apply p.1.1
    · simpa only [SemidirectProduct.lift_comp_inr] using
        (surfaceHomEquiv b F).apply_symm_apply p.1.2

private theorem witnessExample :
    ∃ φ₁ φ₂ : SurfaceGroup 1 →* MulAut (SurfaceGroup 1),
      Nonempty (Abelianization (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1) ≃*
        Abelianization (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1)) ∧
      (commutator (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1) ≤
        Subgroup.center (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1)) ∧
      ¬ (commutator (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1) ≤
        Subgroup.center (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1)) ∧
      IsEmpty (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1 ≃*
        SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1) := by
  let T := Multiplicative (ℤ × ℤ)
  -- Action ψ₁ on T = ℤ × ℤ: (p, q) acts by (u, v) ↦ (u + 2 * p * v, v)
  let ψ₁ : T →* MulAut T :=
    { toFun := fun pq =>
        { toFun := fun uv =>
            Multiplicative.ofAdd ((Multiplicative.toAdd uv).1 +
              2 * (Multiplicative.toAdd pq).1 * (Multiplicative.toAdd uv).2,
              (Multiplicative.toAdd uv).2)
          invFun := fun uv =>
            Multiplicative.ofAdd ((Multiplicative.toAdd uv).1 -
              2 * (Multiplicative.toAdd pq).1 * (Multiplicative.toAdd uv).2,
              (Multiplicative.toAdd uv).2)
          left_inv := fun uv => by
            apply Multiplicative.toAdd.injective; apply Prod.ext <;> simp
          right_inv := fun uv => by
            apply Multiplicative.toAdd.injective; apply Prod.ext <;> simp
          map_mul' := fun uv₁ uv₂ => by
            apply Multiplicative.toAdd.injective
            apply Prod.ext
            · simp only [T, toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add]
              rw [mul_add]
              ac_rfl
            · simp [T] }
      map_one' := by
        apply MulEquiv.ext; intro uv
        apply Multiplicative.toAdd.injective; apply Prod.ext <;> simp [T]
      map_mul' := fun pq₁ pq₂ => by
        apply MulEquiv.ext; intro uv
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · change (Multiplicative.toAdd uv).1 +
              2 * ((Multiplicative.toAdd pq₁).1 + (Multiplicative.toAdd pq₂).1) *
                (Multiplicative.toAdd uv).2 =
            ((Multiplicative.toAdd uv).1 +
              2 * (Multiplicative.toAdd pq₂).1 * (Multiplicative.toAdd uv).2) +
              2 * (Multiplicative.toAdd pq₁).1 * (Multiplicative.toAdd uv).2
          rw [mul_add, add_mul]
          ac_rfl
        · rfl }
  have hψ₁ : ∀ pq uv : T, Multiplicative.toAdd (ψ₁ pq uv) =
      ((Multiplicative.toAdd uv).1 + 2 * (Multiplicative.toAdd pq).1 * (Multiplicative.toAdd uv).2,
       (Multiplicative.toAdd uv).2) := fun _ _ => rfl
  -- Action ψ₂ on T = ℤ × ℤ: (p, q) acts by (u, v) ↦ (u, (-1)^p * v)
  let sgn : ℤ → ℤ := fun p => if p % 2 = 0 then 1 else -1
  have hsgn_zero : sgn 0 = 1 := rfl
  have hsgn_sq : ∀ p : ℤ, sgn p * sgn p = 1 := fun p => by
    dsimp only [sgn]; split_ifs <;> rfl
  have hsgn_add : ∀ p₁ p₂ : ℤ, sgn (p₁ + p₂) = sgn p₁ * sgn p₂ := fun p₁ p₂ => by
    rcases Int.emod_two_eq_zero_or_one p₁ with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one p₂ with h2 | h2 <;>
      simp [sgn, Int.add_emod, h1, h2]
  let ψ₂ : T →* MulAut T :=
    { toFun := fun pq =>
        { toFun := fun uv =>
            Multiplicative.ofAdd ((Multiplicative.toAdd uv).1,
              sgn (Multiplicative.toAdd pq).1 * (Multiplicative.toAdd uv).2)
          invFun := fun uv =>
            Multiplicative.ofAdd ((Multiplicative.toAdd uv).1,
              sgn (Multiplicative.toAdd pq).1 * (Multiplicative.toAdd uv).2)
          left_inv := fun uv => by
            apply Multiplicative.toAdd.injective
            apply Prod.ext
            · simp
            · simp only [toAdd_ofAdd, ← mul_assoc, hsgn_sq, one_mul]
          right_inv := fun uv => by
            apply Multiplicative.toAdd.injective
            apply Prod.ext
            · simp
            · simp only [toAdd_ofAdd, ← mul_assoc, hsgn_sq, one_mul]
          map_mul' := fun uv₁ uv₂ => by
            apply Multiplicative.toAdd.injective
            apply Prod.ext
            · simp [T]
            · simp only [T, toAdd_mul, toAdd_ofAdd, Prod.snd_add]
              exact mul_add _ _ _ }
      map_one' := by
        apply MulEquiv.ext; intro uv
        apply Multiplicative.toAdd.injective; apply Prod.ext <;> simp [T, hsgn_zero]
      map_mul' := fun pq₁ pq₂ => by
        apply MulEquiv.ext; intro uv
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · rfl
        · change sgn ((Multiplicative.toAdd pq₁).1 + (Multiplicative.toAdd pq₂).1) *
              (Multiplicative.toAdd uv).2 =
            sgn (Multiplicative.toAdd pq₁).1 *
              (sgn (Multiplicative.toAdd pq₂).1 * (Multiplicative.toAdd uv).2)
          rw [hsgn_add, mul_assoc] }
  have hψ₂ : ∀ pq uv : T, Multiplicative.toAdd (ψ₂ pq uv) =
      ((Multiplicative.toAdd uv).1,
       sgn (Multiplicative.toAdd pq).1 * (Multiplicative.toAdd uv).2) := fun _ _ => rfl
  -- Transport ψ₁, ψ₂ to SurfaceGroup 1 via torusEquiv
  let conjAut : MulAut T →* MulAut (SurfaceGroup 1) :=
    { toFun := fun α => (torusEquiv.trans α).trans torusEquiv.symm
      map_one' := by apply MulEquiv.ext; intro x; simp
      map_mul' := fun α β => by apply MulEquiv.ext; intro x; simp }
  let φ₁ : SurfaceGroup 1 →* MulAut (SurfaceGroup 1) := conjAut.comp (ψ₁.comp torusEquiv.toMonoidHom)
  let φ₂ : SurfaceGroup 1 →* MulAut (SurfaceGroup 1) := conjAut.comp (ψ₂.comp torusEquiv.toMonoidHom)
  let e₁ : SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1 ≃* T ⋊[ψ₁] T :=
    { toFun := fun x => ⟨torusEquiv x.left, torusEquiv x.right⟩
      invFun := fun y => ⟨torusEquiv.symm y.left, torusEquiv.symm y.right⟩
      left_inv := fun x => by apply SemidirectProduct.ext <;> simp
      right_inv := fun y => by apply SemidirectProduct.ext <;> simp
      map_mul' := fun x₁ x₂ => by
        apply SemidirectProduct.ext
        · change torusEquiv (x₁.left * torusEquiv.symm (ψ₁ (torusEquiv x₁.right) (torusEquiv x₂.left))) =
            torusEquiv x₁.left * ψ₁ (torusEquiv x₁.right) (torusEquiv x₂.left)
          simp
        · exact map_mul torusEquiv x₁.right x₂.right }
  let e₂ : SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1 ≃* T ⋊[ψ₂] T :=
    { toFun := fun x => ⟨torusEquiv x.left, torusEquiv x.right⟩
      invFun := fun y => ⟨torusEquiv.symm y.left, torusEquiv.symm y.right⟩
      left_inv := fun x => by apply SemidirectProduct.ext <;> simp
      right_inv := fun y => by apply SemidirectProduct.ext <;> simp
      map_mul' := fun x₁ x₂ => by
        apply SemidirectProduct.ext
        · change torusEquiv (x₁.left * torusEquiv.symm (ψ₂ (torusEquiv x₁.right) (torusEquiv x₂.left))) =
            torusEquiv x₁.left * ψ₂ (torusEquiv x₁.right) (torusEquiv x₂.left)
          simp
        · exact map_mul torusEquiv x₁.right x₂.right }
  -- 1. Isomorphic abelianizations via coordinate swap on T
  have hab : Nonempty (Abelianization (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1) ≃*
      Abelianization (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1)) := by
    let swap : T ≃* T :=
      { toFun := fun uv => Multiplicative.ofAdd ((Multiplicative.toAdd uv).2, (Multiplicative.toAdd uv).1)
        invFun := fun uv => Multiplicative.ofAdd ((Multiplicative.toAdd uv).2, (Multiplicative.toAdd uv).1)
        left_inv := fun uv => by apply Multiplicative.toAdd.injective; apply Prod.ext <;> simp
        right_inv := fun uv => by apply Multiplicative.toAdd.injective; apply Prod.ext <;> simp
        map_mul' := fun u v => by apply Multiplicative.toAdd.injective; apply Prod.ext <;> simp [T] }
    have hmem1 : ∀ x : Abelianization T, x ∈ coinvariantSubgroup ψ₁ ↔
        ∃ k : ℤ, x = Abelianization.of (Multiplicative.ofAdd ((2 * k : ℤ), (0 : ℤ))) := by
      intro x
      constructor
      · intro hx
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨pq, uv, rfl⟩
          refine ⟨(Multiplicative.toAdd pq).1 * (Multiplicative.toAdd uv).2, ?_⟩
          rw [← map_inv, ← map_mul]
          congr 1
          apply Multiplicative.toAdd.injective
          apply Prod.ext
          · simp only [T, toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.fst_add, Prod.fst_neg, hψ₁]
            rw [add_comm (Multiplicative.toAdd uv).1, add_assoc, add_neg_cancel, add_zero, mul_assoc]
          · simp [T, hψ₁]
        · exact ⟨0, by simp [T]; rfl⟩
        · rintro _ _ _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
          refine ⟨k₁ + k₂, ?_⟩
          rw [← map_mul]
          congr 1
          apply Multiplicative.toAdd.injective
          apply Prod.ext
          · simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add]
            exact (mul_add 2 k₁ k₂).symm
          · simp
        · rintro _ _ ⟨k, rfl⟩
          refine ⟨-k, ?_⟩
          rw [← map_inv]
          congr 1
          apply Multiplicative.toAdd.injective
          apply Prod.ext
          · simp only [toAdd_inv, toAdd_ofAdd, Prod.fst_neg]
            exact (mul_neg 2 k).symm
          · simp
      · rintro ⟨k, rfl⟩
        have hgen : Abelianization.of (Multiplicative.ofAdd ((2 * k : ℤ), (0 : ℤ))) =
            Abelianization.of (ψ₁ (Multiplicative.ofAdd ((k : ℤ), (0 : ℤ)))
              (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))) *
            (Abelianization.of (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))⁻¹ := by
          rw [← map_inv, ← map_mul]
          congr 1
          apply Multiplicative.toAdd.injective
          apply Prod.ext <;> simp [T, hψ₁]
        rw [hgen]
        exact Subgroup.subset_closure ⟨Multiplicative.ofAdd (k, 0), Multiplicative.ofAdd (0, 1), rfl⟩
    have hmem2 : ∀ x : Abelianization T, x ∈ coinvariantSubgroup ψ₂ ↔
        ∃ k : ℤ, x = Abelianization.of (Multiplicative.ofAdd ((0 : ℤ), (2 * k : ℤ))) := by
      intro x
      constructor
      · intro hx
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨pq, uv, rfl⟩
          by_cases he : (Multiplicative.toAdd pq).1 % 2 = 0
          · refine ⟨0, ?_⟩
            rw [← map_inv, ← map_mul]
            congr 1
            apply Multiplicative.toAdd.injective
            apply Prod.ext <;> simp [T, hψ₂, sgn, he]
          · refine ⟨-(Multiplicative.toAdd uv).2, ?_⟩
            rw [← map_inv, ← map_mul]
            congr 1
            apply Multiplicative.toAdd.injective
            apply Prod.ext
            · simp [T, hψ₂]
            · simp only [T, toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.snd_add, Prod.snd_neg,
                hψ₂, sgn, he, ↓reduceIte, neg_one_mul, two_mul, mul_neg]
              rw [neg_add]
        · exact ⟨0, by simp [T]; rfl⟩
        · rintro _ _ _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
          refine ⟨k₁ + k₂, ?_⟩
          rw [← map_mul]
          congr 1
          apply Multiplicative.toAdd.injective
          apply Prod.ext
          · simp
          · simp only [toAdd_mul, toAdd_ofAdd, Prod.snd_add]
            exact (mul_add 2 k₁ k₂).symm
        · rintro _ _ ⟨k, rfl⟩
          refine ⟨-k, ?_⟩
          rw [← map_inv]
          congr 1
          apply Multiplicative.toAdd.injective
          apply Prod.ext
          · simp
          · simp only [toAdd_inv, toAdd_ofAdd, Prod.snd_neg]
            exact (mul_neg 2 k).symm
      · rintro ⟨k, rfl⟩
        have hnot : (1 : ℤ) % 2 ≠ 0 := by decide
        have hgen : Abelianization.of (Multiplicative.ofAdd ((0 : ℤ), (2 * k : ℤ))) =
            Abelianization.of (ψ₂ (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
              (Multiplicative.ofAdd ((0 : ℤ), (-k : ℤ)))) *
            (Abelianization.of (Multiplicative.ofAdd ((0 : ℤ), (-k : ℤ))))⁻¹ := by
          rw [← map_inv, ← map_mul]
          congr 1
          apply Multiplicative.toAdd.injective
          apply Prod.ext
          · simp [T, hψ₂]
          · simp only [T, toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.snd_add, Prod.snd_neg,
              hψ₂, sgn, hnot, ↓reduceIte, neg_one_mul, neg_neg, two_mul]
        rw [hgen]
        exact Subgroup.subset_closure ⟨Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, -k), rfl⟩
    let swapAb : Abelianization T ≃* Abelianization T := MulEquiv.abelianizationCongr swap
    have hmap_sub : (coinvariantSubgroup ψ₁).map swapAb.toMonoidHom = coinvariantSubgroup ψ₂ := by
      ext y
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases (hmem1 x).1 hx with ⟨k, rfl⟩
        rw [hmem2]
        refine ⟨k, ?_⟩
        change Abelianization.map swap.toMonoidHom
          (Abelianization.of (Multiplicative.ofAdd (2 * k, 0))) = _
        rw [Abelianization.map_of]
        rfl
      · intro hy
        rcases (hmem2 y).1 hy with ⟨k, rfl⟩
        refine ⟨Abelianization.of (Multiplicative.ofAdd (2 * k, 0)),
          (hmem1 _).2 ⟨k, rfl⟩, ?_⟩
        change Abelianization.map swap.toMonoidHom
          (Abelianization.of (Multiplicative.ofAdd (2 * k, 0))) = _
        rw [Abelianization.map_of]
        rfl
    let qEq : (Abelianization T ⧸ coinvariantSubgroup ψ₁) ≃*
        (Abelianization T ⧸ coinvariantSubgroup ψ₂) :=
      QuotientGroup.congr (coinvariantSubgroup ψ₁) (coinvariantSubgroup ψ₂) swapAb hmap_sub
    exact ⟨((MulEquiv.abelianizationCongr e₁).trans (abelianizationSemidirectEquiv ψ₁)).trans
      ((MulEquiv.prodCongr qEq (MulEquiv.refl _)).trans
        ((abelianizationSemidirectEquiv ψ₂).symm.trans (MulEquiv.abelianizationCongr e₂.symm)))⟩
  -- 2. G₁ is 2-step nilpotent: [G₁, G₁] ≤ Z(G₁)
  have hnilp1 : commutator (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1) ≤
      Subgroup.center (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1) := by
    rw [(iso_preserves_invariants e₁).2]
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro z
    have hcomm_right : (x * y * x⁻¹ * y⁻¹).right = 1 := by
      simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      have hT : x.right * y.right * x.right⁻¹ * y.right⁻¹ = 1 := by
        rw [mul_comm x.right y.right, mul_assoc, mul_assoc y.right, mul_inv_cancel_left,
          mul_inv_cancel]
      exact hT
    have hcomm_snd : (Multiplicative.toAdd (x * y * x⁻¹ * y⁻¹).left).2 = 0 := by
      simp only [T, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        toAdd_mul, Prod.snd_add, hψ₁, toAdd_inv, Prod.snd_neg]
      rw [add_assoc (Multiplicative.toAdd x.left).2,
        add_comm (Multiplicative.toAdd y.left).2, ← add_assoc,
        add_neg_cancel, zero_add, add_neg_cancel]
    rw [commutatorElement_def]
    generalize x * y * x⁻¹ * y⁻¹ = w at hcomm_right hcomm_snd ⊢
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, hcomm_right, map_one, MulAut.one_apply]
      apply Multiplicative.toAdd.injective
      apply Prod.ext
      · simp only [T, toAdd_mul, Prod.fst_add, hψ₁, hcomm_snd, mul_zero, add_zero]
        exact add_comm _ _
      · simp only [T, toAdd_mul, Prod.snd_add, hψ₁, hcomm_snd, add_zero, zero_add]
    · simp only [SemidirectProduct.mul_right, hcomm_right, mul_one, one_mul]
  -- 3. G₂ is NOT 2-step nilpotent: ¬ ([G₂, G₂] ≤ Z(G₂))
  have hnotnilp2 : ¬ (commutator (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1) ≤
      Subgroup.center (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1)) := by
    rw [(iso_preserves_invariants e₂).2]
    intro hle
    let x : T ⋊[ψ₂] T := ⟨1, Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))⟩
    let y : T ⋊[ψ₂] T := ⟨Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)), 1⟩
    have hmem : @Bracket.bracket (T ⋊[ψ₂] T) (T ⋊[ψ₂] T) commutatorElement x y ∈
        commutator (T ⋊[ψ₂] T) := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨x, y, rfl⟩
    have hcent := (Subgroup.mem_center_iff.mp (hle hmem)) x
    have hleft := congrArg (fun g : T ⋊[ψ₂] T => (Multiplicative.toAdd g.left).2) hcent
    have hnot1 : (1 : ℤ) % 2 ≠ 0 := by decide
    have hnotm1 : (-1 : ℤ) % 2 ≠ 0 := by decide
    simp only [T, commutatorElement_def, x, y, SemidirectProduct.mul_left,
      SemidirectProduct.inv_left, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      toAdd_mul, toAdd_inv, toAdd_one, toAdd_ofAdd, hψ₂, sgn, Prod.fst_add, Prod.fst_neg,
      Prod.fst_zero, Prod.snd_add, Prod.snd_neg, Prod.snd_zero, hnot1, hnotm1,
      ↓reduceIte] at hleft
    exact absurd hleft (by decide)
  -- 4. Therefore G₁ ≄* G₂
  have hne : IsEmpty (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1 ≃*
      SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1) :=
    ⟨fun e => hnotnilp2 ((iso_preserves_invariants e).2.mp hnilp1)⟩
  exact ⟨φ₁, φ₂, hab, hnilp1, hnotnilp2, hne⟩

private theorem proof_main :
    (∀ (h : ℕ),
      (∀ (F : Type) [Group F], Nonempty ((SurfaceGroup h →* F) ≃ SurfaceTuples h F)) ∧
      Nonempty (Abelianization (SurfaceGroup h) ≃* Multiplicative (Fin h ⊕ Fin h → ℤ))) ∧
    (∀ (N Q : Type) [Group N] [Group Q] (φ₁ φ₂ : Q →* MulAut N),
      ((∃ Φ : N ⋊[φ₁] Q ≃* N ⋊[φ₂] Q,
        (∀ n : N, (Φ (SemidirectProduct.inl n)).right = 1) ∧
        (∀ n : N, (Φ.symm (SemidirectProduct.inl n)).right = 1)) ↔
        (∃ (α : MulAut N) (β : MulAut Q) (c : Q → N),
          (∀ q₁ q₂ : Q, c (q₁ * q₂) = c q₁ * φ₂ (β q₁) (c q₂)) ∧
          (∀ (q : Q) (n : N), α (φ₁ q n) = c q * φ₂ (β q) (α n) * (c q)⁻¹))) ∧
      (∀ (α : MulAut N) (β : MulAut Q),
        (∀ (q : Q) (n : N), α (φ₁ q n) = φ₂ (β q) (α n)) →
        Nonempty (N ⋊[φ₁] Q ≃* N ⋊[φ₂] Q))) ∧
    ((∀ (N Q : Type) [Group N] [Group Q] (φ : Q →* MulAut N),
        Nonempty (Abelianization (N ⋊[φ] Q) ≃*
          (Abelianization N ⧸ coinvariantSubgroup φ) × Abelianization Q)) ∧
      (∃ φ₁ φ₂ : SurfaceGroup 1 →* MulAut (SurfaceGroup 1),
        Nonempty (Abelianization (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1) ≃*
          Abelianization (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1)) ∧
        (commutator (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1) ≤
          Subgroup.center (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1)) ∧
        ¬ (commutator (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1) ≤
          Subgroup.center (SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1)) ∧
        IsEmpty (SurfaceGroup 1 ⋊[φ₁] SurfaceGroup 1 ≃*
          SurfaceGroup 1 ⋊[φ₂] SurfaceGroup 1))) ∧
    ((∀ (g b : ℕ) (φ : SurfaceGroup b →* MulAut (SurfaceGroup g)) (F : Type) [Group F],
        Nonempty ((SurfaceGroup g ⋊[φ] SurfaceGroup b →* F) ≃
          EquivariantSurfaceTuples φ F)) ∧
      (∀ (G₁ G₂ : Type) [Group G₁] [Group G₂],
        Nonempty (G₁ ≃* G₂) →
        (∀ (F : Type) [Group F], Nonempty ((G₁ →* F) ≃ (G₂ →* F))) ∧
        (commutator G₁ ≤ Subgroup.center G₁ ↔ commutator G₂ ≤ Subgroup.center G₂))) := by
  refine ⟨fun h => ⟨fun F _ => ⟨surfaceHomEquiv h F⟩, ⟨surfaceAbelianizationEquiv h⟩⟩,
    fun N Q _ _ φ₁ φ₂ => ⟨fiberPreserving_iff φ₁ φ₂, fun α β h => by
      rcases (fiberPreserving_iff φ₁ φ₂).2 ⟨α, β, fun _ => 1, by simp, by simp [h]⟩ with ⟨Φ, _, _⟩
      exact ⟨Φ⟩⟩,
    ⟨fun N Q _ _ φ => ⟨abelianizationSemidirectEquiv φ⟩, witnessExample⟩,
    ⟨fun g b φ F _ => ⟨semidirectSurfaceHomEquiv φ F⟩,
      fun G₁ G₂ _ _ ⟨e⟩ => iso_preserves_invariants e⟩⟩

end OMA.P_mo_368628

theorem OMA.solution : type_of% @OMA.S_mo_368628.main :=
  OMA.P_mo_368628.proof_main
