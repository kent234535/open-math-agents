import OMAStatements.S_mo_267562

/-!
# MathOverflow 267562 — Definition of an Attractor of a Stack under an Action of Gₘ

Complete proof of `OMA.S_mo_267562.main`.
-/

namespace OMA.P_mo_267562

open CategoryTheory OMA.S_mo_267562

abbrev equivMapGroupoid {G X Z : Type*} [Group G] [MulAction G X] [Groupoid Z]
    (act : G → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
    (μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h)) :
    Groupoid (EquivMapObj (X := X) act u μ) where
  Hom p q := EquivMapHom (X := X) p q
  id p := ⟨fun x => 𝟙 (p.1.1 x), fun g x => by simp⟩
  comp η₁ η₂ :=
    ⟨fun x => η₁.1 x ≫ η₂.1 x,
     fun g x => by
       rw [Functor.map_comp, ← Category.assoc, η₁.2 g x, Category.assoc, η₂.2 g x, Category.assoc]⟩
  id_comp η := Subtype.ext (funext fun x => Category.id_comp (η.1 x))
  comp_id η := Subtype.ext (funext fun x => Category.comp_id (η.1 x))
  assoc η₁ η₂ η₃ := Subtype.ext (funext fun x => Category.assoc (η₁.1 x) (η₂.1 x) (η₃.1 x))
  inv {p q} η :=
    ⟨fun x => Groupoid.inv (η.1 x),
     fun g x => by
       have h1 : (act g).map (η.1 x) ≫ (act g).map (Groupoid.inv (η.1 x)) =
           𝟙 ((act g).obj (p.1.1 x)) := by
         rw [← CategoryTheory.Functor.map_comp, Groupoid.comp_inv, CategoryTheory.Functor.map_id]
       calc
         q.1.2 g x ≫ (act g).map (Groupoid.inv (η.1 x))
             = 𝟙 (q.1.1 (g • x)) ≫ q.1.2 g x ≫ (act g).map (Groupoid.inv (η.1 x)) := by
                 rw [Category.id_comp]
         _ = (Groupoid.inv (η.1 (g • x)) ≫ η.1 (g • x)) ≫
               q.1.2 g x ≫ (act g).map (Groupoid.inv (η.1 x)) := by
                 rw [Groupoid.inv_comp]
         _ = Groupoid.inv (η.1 (g • x)) ≫ (η.1 (g • x) ≫ q.1.2 g x) ≫
               (act g).map (Groupoid.inv (η.1 x)) := by
                 simp only [Category.assoc]
         _ = Groupoid.inv (η.1 (g • x)) ≫ (p.1.2 g x ≫ (act g).map (η.1 x)) ≫
               (act g).map (Groupoid.inv (η.1 x)) := by
                 rw [← η.2 g x]
         _ = Groupoid.inv (η.1 (g • x)) ≫ p.1.2 g x ≫
               ((act g).map (η.1 x) ≫ (act g).map (Groupoid.inv (η.1 x))) := by
                 simp only [Category.assoc]
         _ = Groupoid.inv (η.1 (g • x)) ≫ p.1.2 g x := by
                 rw [h1, Category.comp_id]⟩
  inv_comp η := Subtype.ext (funext fun x => Groupoid.inv_comp (η.1 x))
  comp_inv η := Subtype.ext (funext fun x => Groupoid.comp_inv (η.1 x))

lemma equivMap_eqToHom_apply {G X Z : Type*} [Group G] [MulAction G X] [Groupoid Z]
    {act : G → Z ⥤ Z} {u : 𝟭 Z ≅ act 1}
    {μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h)}
    {p q : EquivMapObj (X := X) act u μ} (h : p = q) (x : X) :
    letI := equivMapGroupoid (X := X) act u μ
    (eqToHom h).1 x = eqToHom (congrArg (fun r => r.1.1 x) h) := by
  subst h
  rfl

lemma eqToHom_comp_theta {G X Z : Type*} [Group G] [MulAction G X] [Groupoid Z]
    {act : G → Z ⥤ Z} {u : 𝟭 Z ≅ act 1}
    {μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h)}
    (p : EquivMapObj (X := X) act u μ) (g : G) {y₁ y₂ : X} (hy : y₁ = y₂) :
    eqToHom (congrArg (fun y => p.1.1 (g • y)) hy) ≫ p.1.2 g y₂ =
      p.1.2 g y₁ ≫ (act g).map (eqToHom (congrArg p.1.1 hy)) := by
  subst hy
  simp

lemma eqToHom_comp_eta {G X Z : Type*} [Group G] [MulAction G X] [Groupoid Z]
    {act : G → Z ⥤ Z} {u : 𝟭 Z ≅ act 1}
    {μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h)}
    {p q : EquivMapObj (X := X) act u μ} (η : EquivMapHom (X := X) p q)
    {y₁ y₂ : X} (hy : y₁ = y₂) :
    eqToHom (congrArg p.1.1 hy) ≫ η.1 y₂ = η.1 y₁ ≫ eqToHom (congrArg q.1.1 hy) := by
  subst hy
  simp

def pullbackFunctor {G X₁ X₂ Z : Type*} [Group G] [MulAction G X₁] [MulAction G X₂] [Groupoid Z]
    (act : G → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
    (μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h))
    (φ : X₁ → X₂) (hφ : ∀ (g : G) (x : X₁), φ (g • x) = g • φ x) :
    letI := equivMapGroupoid (X := X₂) act u μ
    letI := equivMapGroupoid (X := X₁) act u μ
    EquivMapObj (X := X₂) act u μ ⥤ EquivMapObj (X := X₁) act u μ :=
  letI := equivMapGroupoid (X := X₂) act u μ
  letI := equivMapGroupoid (X := X₁) act u μ
  { obj := fun p =>
      ⟨⟨fun x => p.1.1 (φ x),
        fun g x => eqToHom (congrArg p.1.1 (hφ g x)) ≫ p.1.2 g (φ x)⟩,
       ⟨fun x => by
          rw [← Category.assoc, eqToHom_trans]
          exact p.2.1 (φ x),
        fun g h x => by
          have hslide := eqToHom_comp_theta p g (hφ h x)
          calc
            eqToHom (congrArg (fun t => p.1.1 (φ t)) (mul_smul g h x)) ≫
                (eqToHom (congrArg p.1.1 (hφ g (h • x))) ≫ p.1.2 g (φ (h • x))) ≫
                (act g).map (eqToHom (congrArg p.1.1 (hφ h x)) ≫ p.1.2 h (φ x)) ≫
                (μ g h).hom.app (p.1.1 (φ x))
                = (eqToHom (congrArg (fun t => p.1.1 (φ t)) (mul_smul g h x)) ≫
                    eqToHom (congrArg p.1.1 (hφ g (h • x)))) ≫
                    (p.1.2 g (φ (h • x)) ≫ (act g).map (eqToHom (congrArg p.1.1 (hφ h x)))) ≫
                    (act g).map (p.1.2 h (φ x)) ≫ (μ g h).hom.app (p.1.1 (φ x)) := by
                      rw [Functor.map_comp]
                      simp only [Category.assoc]
            _ = (eqToHom (congrArg (fun t => p.1.1 (φ t)) (mul_smul g h x)) ≫
                    eqToHom (congrArg p.1.1 (hφ g (h • x)))) ≫
                    (eqToHom (congrArg (fun y => p.1.1 (g • y)) (hφ h x)) ≫ p.1.2 g (h • φ x)) ≫
                    (act g).map (p.1.2 h (φ x)) ≫ (μ g h).hom.app (p.1.1 (φ x)) := by
                      rw [← hslide]
            _ = eqToHom (congrArg p.1.1 (hφ (g * h) x)) ≫
                    eqToHom (congrArg p.1.1 (mul_smul g h (φ x))) ≫
                    p.1.2 g (h • φ x) ≫ (act g).map (p.1.2 h (φ x)) ≫
                    (μ g h).hom.app (p.1.1 (φ x)) := by
                      simp only [← Category.assoc, eqToHom_trans]
            _ = eqToHom (congrArg p.1.1 (hφ (g * h) x)) ≫ p.1.2 (g * h) (φ x) := by
                      rw [p.2.2 g h (φ x)]⟩⟩
    map := fun {p q} η =>
      ⟨fun x => η.1 (φ x),
       fun g x => by
         calc
           (eqToHom (congrArg p.1.1 (hφ g x)) ≫ p.1.2 g (φ x)) ≫ (act g).map (η.1 (φ x))
               = eqToHom (congrArg p.1.1 (hφ g x)) ≫ (p.1.2 g (φ x) ≫ (act g).map (η.1 (φ x))) := by
                   rw [Category.assoc]
           _ = eqToHom (congrArg p.1.1 (hφ g x)) ≫ (η.1 (g • φ x) ≫ q.1.2 g (φ x)) := by
                   rw [η.2 g (φ x)]
           _ = (eqToHom (congrArg p.1.1 (hφ g x)) ≫ η.1 (g • φ x)) ≫ q.1.2 g (φ x) := by
                   rw [Category.assoc]
           _ = (η.1 (φ (g • x)) ≫ eqToHom (congrArg q.1.1 (hφ g x))) ≫ q.1.2 g (φ x) := by
                   rw [eqToHom_comp_eta η (hφ g x)]
           _ = η.1 (φ (g • x)) ≫ eqToHom (congrArg q.1.1 (hφ g x)) ≫ q.1.2 g (φ x) := by
                   rw [Category.assoc]⟩
    map_id := fun _ => Subtype.ext (funext fun _ => rfl)
    map_comp := fun _ _ => Subtype.ext (funext fun _ => rfl) }

noncomputable def gradedLiftAddHom {A R : Type*} [CommRing A] [CommRing R]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    (ψ' : A →+* R) : A →+ Polynomial R :=
  (DirectSum.toAddMonoid (fun n : ℤ =>
    { toFun := fun x : 𝒜 n =>
        if 0 ≤ n then Polynomial.monomial n.toNat (ψ' x.1) else 0
      map_zero' := by
        split_ifs
        · simp
        · rfl
      map_add' := fun x y => by
        split_ifs
        · simp [map_add]
        · simp })).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

lemma gradedLiftAddHom_of_mem {A R : Type*} [CommRing A] [CommRing R]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    (ψ' : A →+* R) (n : ℤ) (a : A) (ha : a ∈ 𝒜 n) :
    gradedLiftAddHom 𝒜 ψ' a =
      if 0 ≤ n then Polynomial.monomial n.toNat (ψ' a) else 0 := by
  simp only [gradedLiftAddHom, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, DirectSum.decomposeAddEquiv_apply, DirectSum.decompose_of_mem 𝒜 ha,
    DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

lemma graded_induction_on {A : Type*} [CommRing A]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {motive : A → Prop} (h0 : motive 0)
    (hof : ∀ (n : ℤ) (x : 𝒜 n), motive x.1)
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) (a : A) : motive a := by
  have h : (DirectSum.decomposeAddEquiv 𝒜).symm (DirectSum.decomposeAddEquiv 𝒜 a) = a :=
    (DirectSum.decomposeAddEquiv 𝒜).symm_apply_apply a
  rw [← h]
  refine DirectSum.induction_on (DirectSum.decomposeAddEquiv 𝒜 a) ?_ ?_ ?_
  · simpa using h0
  · intro n x
    simpa [DirectSum.decomposeAddEquiv_symm_apply] using hof n x
  · intro x y hx hy
    simpa [map_add] using hadd _ _ hx hy

noncomputable def gradedLiftRingHom {A R : Type*} [CommRing A] [CommRing R]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    (ψ : (A ⧸ negDegIdeal 𝒜) →+* R) : A →+* Polynomial R :=
  let ψ' : A →+* R := ψ.comp (Ideal.Quotient.mk (negDegIdeal 𝒜))
  have hneg : ∀ (n : ℤ) (a : A), n < 0 → a ∈ 𝒜 n → ψ' a = 0 := by
    intro n a hn ha
    have hmem : a ∈ negDegIdeal 𝒜 := Ideal.subset_span ⟨n, hn, ha⟩
    simp only [ψ', RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  { toAddMonoidHom := gradedLiftAddHom 𝒜 ψ'
    map_one' := by
      have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
      change gradedLiftAddHom 𝒜 ψ' 1 = 1
      rw [gradedLiftAddHom_of_mem 𝒜 ψ' 0 1 h1]
      simp
    map_mul' := fun a b => by
      refine graded_induction_on 𝒜
        (motive := fun x => gradedLiftAddHom 𝒜 ψ' (x * b) =
          gradedLiftAddHom 𝒜 ψ' x * gradedLiftAddHom 𝒜 ψ' b) ?_ ?_ ?_ a
      · simp
      · intro n x
        refine graded_induction_on 𝒜
          (motive := fun y => gradedLiftAddHom 𝒜 ψ' (x.1 * y) =
            gradedLiftAddHom 𝒜 ψ' x.1 * gradedLiftAddHom 𝒜 ψ' y) ?_ ?_ ?_ b
        · simp
        · intro m y
          have hxy : x.1 * y.1 ∈ 𝒜 (n + m) := SetLike.GradedMul.mul_mem x.2 y.2
          rw [gradedLiftAddHom_of_mem 𝒜 ψ' (n + m) (x.1 * y.1) hxy,
            gradedLiftAddHom_of_mem 𝒜 ψ' n x.1 x.2,
            gradedLiftAddHom_of_mem 𝒜 ψ' m y.1 y.2]
          by_cases hn : 0 ≤ n
          · by_cases hm : 0 ≤ m
            · have hnm : 0 ≤ n + m := add_nonneg hn hm
              have htoNat : (n + m).toNat = n.toNat + m.toNat := by omega
              rw [if_pos hnm, if_pos hn, if_pos hm, htoNat, map_mul, Polynomial.monomial_mul_monomial]
            · have hm' : m < 0 := not_le.mp hm
              have hy0 : ψ' y.1 = 0 := hneg m y.1 hm' y.2
              rw [if_neg hm, mul_zero, map_mul, hy0, mul_zero]
              split_ifs <;> simp
          · have hn' : n < 0 := not_le.mp hn
            have hx0 : ψ' x.1 = 0 := hneg n x.1 hn' x.2
            rw [if_neg hn, zero_mul, map_mul, hx0, zero_mul]
            split_ifs <;> simp
        · intro y₁ y₂ hy₁ hy₂
          rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      · intro x₁ x₂ hx₁ hx₂
        rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂] }

noncomputable def gradedToQuotient {A R : Type*} [CommRing A] [CommRing R]
    (𝒜 : ℤ → AddSubgroup A) (φ : GradedAttrHom (R := R) 𝒜) :
    (A ⧸ negDegIdeal 𝒜) →+* R :=
  Ideal.Quotient.lift (negDegIdeal 𝒜) ((Polynomial.evalRingHom 1).comp φ.1) (by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro x ⟨n, hn, hx⟩
      simp [(φ.2 n x hx).1 hn]
    · simp
    · intro x y _ _ hx hy
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom] at hx hy ⊢
      simp [hx, hy]
    · intro r x _ hx
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom] at hx ⊢
      simp [hx])

noncomputable def gradedAttrEquiv {A R : Type*} [CommRing A] [CommRing R]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] :
    GradedAttrHom (R := R) 𝒜 ≃ ((A ⧸ negDegIdeal 𝒜) →+* R) where
  toFun := gradedToQuotient 𝒜
  invFun ψ :=
    ⟨gradedLiftRingHom 𝒜 ψ, by
      intro n a ha
      have heval : gradedLiftRingHom 𝒜 ψ a =
          if 0 ≤ n then Polynomial.monomial n.toNat (ψ (Ideal.Quotient.mk (negDegIdeal 𝒜) a))
          else 0 :=
        gradedLiftAddHom_of_mem 𝒜 (ψ.comp (Ideal.Quotient.mk (negDegIdeal 𝒜))) n a ha
      refine ⟨fun hn => ?_, fun m hm => ?_⟩
      · rw [heval, if_neg (not_le.mpr hn)]
      · subst hm
        refine ⟨ψ (Ideal.Quotient.mk (negDegIdeal 𝒜) a), ?_⟩
        rw [heval, if_pos (Int.natCast_nonneg m), Int.toNat_natCast]⟩
  left_inv φ := by
    apply Subtype.ext
    apply RingHom.ext
    intro a
    refine graded_induction_on 𝒜
      (motive := fun x => gradedLiftRingHom 𝒜 (gradedToQuotient 𝒜 φ) x = φ.1 x) ?_ ?_ ?_ a
    · simp
    · intro n x
      have heval : gradedLiftRingHom 𝒜 (gradedToQuotient 𝒜 φ) x.1 =
          if 0 ≤ n then Polynomial.monomial n.toNat (Polynomial.eval 1 (φ.1 x.1)) else 0 :=
        gradedLiftAddHom_of_mem 𝒜 ((gradedToQuotient 𝒜 φ).comp (Ideal.Quotient.mk (negDegIdeal 𝒜)))
          n x.1 x.2
      rw [heval]
      by_cases hn : 0 ≤ n
      · rw [if_pos hn]
        have hnat : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn).symm
        rcases (φ.2 n x.1 x.2).2 n.toNat hnat with ⟨r, hr⟩
        rw [hr, Polynomial.eval_monomial, one_pow, mul_one]
      · rw [if_neg hn, (φ.2 n x.1 x.2).1 (not_le.mp hn)]
    · intro x₁ x₂ hx₁ hx₂
      rw [map_add, map_add, hx₁, hx₂]
  right_inv ψ := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    refine graded_induction_on 𝒜
      (motive := fun x => Polynomial.eval 1 (gradedLiftRingHom 𝒜 ψ x) =
        ψ (Ideal.Quotient.mk (negDegIdeal 𝒜) x)) ?_ ?_ ?_ a
    · simp
    · intro n x
      have heval : gradedLiftRingHom 𝒜 ψ x.1 =
          if 0 ≤ n then Polynomial.monomial n.toNat (ψ (Ideal.Quotient.mk (negDegIdeal 𝒜) x.1))
          else 0 :=
        gradedLiftAddHom_of_mem 𝒜 (ψ.comp (Ideal.Quotient.mk (negDegIdeal 𝒜))) n x.1 x.2
      rw [heval]
      by_cases hn : 0 ≤ n
      · rw [if_pos hn, Polynomial.eval_monomial, one_pow, mul_one]
      · rw [if_neg hn, Polynomial.eval_zero]
        have hmem : x.1 ∈ negDegIdeal 𝒜 := Ideal.subset_span ⟨n, not_le.mp hn, x.2⟩
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    · intro x₁ x₂ hx₁ hx₂
      rw [map_add, Polynomial.eval_add, map_add, map_add, hx₁, hx₂]

end OMA.P_mo_267562

open CategoryTheory OMA.S_mo_267562 OMA.P_mo_267562 in
theorem OMA.solution : type_of% @OMA.S_mo_267562.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Groupoid structure on Map(X, Z)^G
    intro G X Z _ _ _ act u μ
    exact ⟨equivMapGroupoid (X := X) act u μ, fun _ _ => ⟨Equiv.refl _⟩⟩
  · -- Part 2: Recovery of ordinary Map(X, Z₀)^G for discrete groupoids
    intro G X Z₀ _ _ _
    let : Groupoid (Discrete Z₀) := discreteGroupoid Z₀
    refine ⟨fun _ _ => ⟨fun η₁ η₂ => Subtype.ext (funext fun x => Subsingleton.elim _ _)⟩, ?_⟩
    refine ⟨{
      toFun := fun p => ⟨fun x => (p.1.1 x).as, fun g x => Discrete.eq_of_hom (p.1.2 g x)⟩
      invFun := fun f =>
        ⟨⟨fun x => Discrete.mk (f.1 x), fun g x => Discrete.eqToHom (f.2 g x)⟩,
         ⟨fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext g x
        exact Subsingleton.elim _ _
      right_inv := fun _ => rfl }⟩
  · -- Part 3: Attractor groupoid Z⁺(R), limit ev₀, constant section const, and evaluation ev₁
    intro R Z _ _ act u μ
    refine ⟨equivMapGroupoid (X := R) act u μ, equivMapGroupoid (X := PUnit) act u μ, ?_⟩
    let := equivMapGroupoid (X := R) act u μ
    let := equivMapGroupoid (X := PUnit) act u μ
    let ev₀ := pullbackFunctor (X₁ := PUnit) (X₂ := R) act u μ
      (fun _ => (0 : R)) (fun g _ => by show (0 : R) = (g : R) * 0; rw [mul_zero])
    let const := pullbackFunctor (X₁ := R) (X₂ := PUnit) act u μ
      (fun _ => PUnit.unit) (fun _ _ => rfl)
    let ev₁ : EquivMapObj (X := R) act u μ ⥤ Z :=
      { obj := fun p => p.1.1 1
        map := fun η => η.1 1
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨ev₀, const, ev₁, ?_, fun _ => rfl, fun _ => rfl⟩
    have hobj : ∀ p : EquivMapObj (X := PUnit) act u μ, (const ⋙ ev₀).obj p = p := by
      intro p
      apply Subtype.ext
      refine Sigma.ext (funext fun x => by cases x; rfl) (heq_of_eq ?_)
      funext g x
      cases x
      simp [ev₀, const, pullbackFunctor]
    refine CategoryTheory.Functor.ext hobj (fun p q η => ?_)
    apply Subtype.ext
    funext x
    cases x
    have h1 : Subtype.val (eqToHom (hobj p)) PUnit.unit = 𝟙 (p.1.1 PUnit.unit) :=
      equivMap_eqToHom_apply (X := PUnit) (hobj p) PUnit.unit
    have h2 : Subtype.val (eqToHom (hobj q).symm) PUnit.unit = 𝟙 (q.1.1 PUnit.unit) :=
      equivMap_eqToHom_apply (X := PUnit) (hobj q).symm PUnit.unit
    change η.1 PUnit.unit =
      Subtype.val (eqToHom (hobj p)) PUnit.unit ≫ η.1 PUnit.unit ≫
        Subtype.val (eqToHom (hobj q).symm) PUnit.unit
    rw [h1, h2]
    exact (by simp : η.1 PUnit.unit = 𝟙 (p.1.1 PUnit.unit) ≫ η.1 PUnit.unit ≫ 𝟙 (q.1.1 PUnit.unit))
  · -- Part 4: Stacky automorphisms on the classifying stack B H = SingleObj H
    intro R H _ _ act u μ
    let p₀ : EquivMapObj (X := PUnit) act u μ :=
      ⟨⟨fun _ => SingleObj.star H, fun _ _ => 𝟙 (SingleObj.star H)⟩,
       ⟨fun _ => by simp [u], fun _ _ _ => by simp [act, μ]⟩⟩
    let pA : EquivMapObj (X := R) act u μ :=
      ⟨⟨fun _ => SingleObj.star H, fun _ _ => 𝟙 (SingleObj.star H)⟩,
       ⟨fun _ => by simp [u], fun _ _ _ => by simp [act, μ]⟩⟩
    refine ⟨p₀, pA, ⟨{
      toFun := fun η => η.1 PUnit.unit
      invFun := fun h => ⟨fun _ => h, fun _ _ => by simp [p₀, act]⟩
      left_inv := fun η => Subtype.ext (funext fun x => by cases x; rfl)
      right_inv := fun _ => rfl }⟩,
      fun h => ⟨fun _ => h, fun _ _ => by simp [pA, act]⟩,
      fun h₁ h₂ hh => by
        have := congrArg (fun η : EquivMapHom (X := R) pA pA => η.1 0) hh
        exact this⟩
  · -- Part 5: Affine Gₘ-scheme specialization (Drinfeld's attractor theorem)
    intro A R _ _ 𝒜 _
    exact ⟨gradedAttrEquiv (R := R) 𝒜⟩
