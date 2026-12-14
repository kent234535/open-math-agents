import OMAStatements.S_mo_256445

open OMA.S_mo_256445

/-!
# Proof for mo-256445: Intrinsic Notions of Formally Étale Morphisms
-/

/-! ## Pullback Square Calculus -/

private lemma isPullbackSquare_comp_horz {A B C D E F : Type}
    {f : A → B} {g₁ : A → C} {h₁ : B → D} {k : C → D}
    {g₂ : C → E} {h₂ : D → F} {m : E → F}
    (hL : IsPullbackSquare f g₁ h₁ k)
    (hR : IsPullbackSquare k g₂ h₂ m) :
    IsPullbackSquare f (g₂ ∘ g₁) (h₂ ∘ h₁) m := by
  refine ⟨fun a => ?_, fun b e hbe => ?_⟩
  · dsimp only [Function.comp_apply]
    rw [hL.1 a, hR.1 (g₁ a)]
  · obtain ⟨c, ⟨hc1, hc2⟩, hc_uniq⟩ := hR.2 (h₁ b) e hbe
    obtain ⟨a, ⟨ha1, ha2⟩, ha_uniq⟩ := hL.2 b c hc1.symm
    refine ⟨a, ⟨ha1, by dsimp only [Function.comp_apply]; rw [ha2, hc2]⟩, ?_⟩
    rintro a' ⟨ha'1, ha'2⟩
    have hca' : g₁ a' = c := hc_uniq (g₁ a') ⟨by rw [← hL.1 a', ha'1], ha'2⟩
    exact ha_uniq a' ⟨ha'1, hca'⟩

private lemma isPullbackSquare_cancel_left {A B C D E F : Type}
    {f : A → B} {g₁ : A → C} {h₁ : B → D} {k : C → D}
    {g₂ : C → E} {h₂ : D → F} {m : E → F}
    (hcommL : ∀ a, h₁ (f a) = k (g₁ a))
    (hR : IsPullbackSquare k g₂ h₂ m)
    (hOuter : IsPullbackSquare f (g₂ ∘ g₁) (h₂ ∘ h₁) m) :
    IsPullbackSquare f g₁ h₁ k := by
  refine ⟨hcommL, fun b c hbc => ?_⟩
  have hbe : h₂ (h₁ b) = m (g₂ c) := by rw [hbc, hR.1 c]
  obtain ⟨a, ⟨ha1, ha2⟩, ha_uniq⟩ := hOuter.2 b (g₂ c) hbe
  have hga : g₁ a = c := by
    have h1 := hR.2 (h₁ b) (g₂ c) hbe
    exact h1.unique ⟨by rw [← hcommL a, ha1], ha2⟩ ⟨hbc.symm, rfl⟩
  refine ⟨a, ⟨ha1, hga⟩, ?_⟩
  rintro a' ⟨ha'1, ha'2⟩
  exact ha_uniq a' ⟨ha'1, by dsimp only [Function.comp_apply]; rw [ha'2]⟩

private lemma isPullbackSquare_comp_vert {A B C D E F : Type}
    {f₁ : A → B} {f₂ : B → C} {g₁ : A → D} {g₂ : B → E} {g₃ : C → F}
    {h₁ : D → E} {h₂ : E → F}
    (hTop : IsPullbackSquare f₁ g₁ g₂ h₁)
    (hBot : IsPullbackSquare f₂ g₂ g₃ h₂) :
    IsPullbackSquare (f₂ ∘ f₁) g₁ g₃ (h₂ ∘ h₁) := by
  refine ⟨fun a => ?_, fun c d hcd => ?_⟩
  · dsimp only [Function.comp_apply]
    rw [hBot.1 (f₁ a), hTop.1 a]
  · obtain ⟨b, ⟨hb1, hb2⟩, hb_uniq⟩ := hBot.2 c (h₁ d) hcd
    obtain ⟨a, ⟨ha1, ha2⟩, ha_uniq⟩ := hTop.2 b d hb2
    refine ⟨a, ⟨by dsimp only [Function.comp_apply]; rw [ha1, hb1], ha2⟩, ?_⟩
    rintro a' ⟨ha'1, ha'2⟩
    have hba' : f₁ a' = b := hb_uniq (f₁ a') ⟨ha'1, by rw [hTop.1 a', ha'2]⟩
    exact ha_uniq a' ⟨hba', ha'2⟩

private lemma isPullbackSquare_cancel_top {A B C D E F : Type}
    {f₁ : A → B} {f₂ : B → C} {g₁ : A → D} {g₂ : B → E} {g₃ : C → F}
    {h₁ : D → E} {h₂ : E → F}
    (hcommTop : ∀ a, g₂ (f₁ a) = h₁ (g₁ a))
    (hBot : IsPullbackSquare f₂ g₂ g₃ h₂)
    (hOuter : IsPullbackSquare (f₂ ∘ f₁) g₁ g₃ (h₂ ∘ h₁)) :
    IsPullbackSquare f₁ g₁ g₂ h₁ := by
  refine ⟨hcommTop, fun b d hbd => ?_⟩
  have hcd : g₃ (f₂ b) = h₂ (h₁ d) := by rw [hBot.1 b, hbd]
  obtain ⟨a, ⟨ha1, ha2⟩, ha_uniq⟩ := hOuter.2 (f₂ b) d hcd
  have hfa : f₁ a = b := by
    have h1 := hBot.2 (f₂ b) (h₁ d) hcd
    exact h1.unique ⟨ha1, by rw [hcommTop a, ha2]⟩ ⟨rfl, hbd⟩
  refine ⟨a, ⟨hfa, ha2⟩, ?_⟩
  rintro a' ⟨ha'1, ha'2⟩
  exact ha_uniq a' ⟨by dsimp only [Function.comp_apply]; rw [ha'1], ha'2⟩

private lemma isPullbackSquare_of_bijective {A B C D : Type}
    {f : A → B} {g : A → C} {h : B → D} {k : C → D}
    (hcomm : ∀ a, h (f a) = k (g a))
    (hg : Function.Bijective g) (hh : Function.Bijective h) :
    IsPullbackSquare f g h k := by
  refine ⟨hcomm, fun b c hbc => ?_⟩
  obtain ⟨a, ha⟩ := hg.2 c
  refine ⟨a, ⟨hh.1 (by rw [hcomm a, ha, hbc]), ha⟩, ?_⟩
  rintro a' ⟨_, ha'2⟩
  exact hg.1 (ha'2.trans ha.symm)

private lemma isPullbackSquare_congr_right {A B C C' D D' : Type}
    {f : A → B} {g : A → C} {h : B → D} {k : C → D}
    {g' : A → C'} {h' : B → D'} {k' : C' → D'}
    (eC : C ≃ C') (eD : D ≃ D')
    (hg : ∀ a, g' a = eC (g a))
    (hh : ∀ b, h' b = eD (h b))
    (hk : ∀ c, k' (eC c) = eD (k c))
    (hPB : IsPullbackSquare f g h k) :
    IsPullbackSquare f g' h' k' := by
  refine ⟨fun a => ?_, fun b c' hbc' => ?_⟩
  · rw [hh (f a), hg a, hk (g a), hPB.1 a]
  · have hbc : h b = k (eC.symm c') := by
      apply eD.injective
      rw [← hh b, ← hk (eC.symm c'), eC.apply_symm_apply]
      exact hbc'
    obtain ⟨a, ⟨ha1, ha2⟩, ha_uniq⟩ := hPB.2 b (eC.symm c') hbc
    refine ⟨a, ⟨ha1, ?_⟩, ?_⟩
    · rw [hg a, ha2, eC.apply_symm_apply]
    · rintro a' ⟨ha'1, ha'2⟩
      apply ha_uniq a' ⟨ha'1, ?_⟩
      apply eC.injective
      rw [← hg a', ha'2, eC.apply_symm_apply]

/-! ## Part 1: Benchmark `Π₀ ⊣ H` and Trivial Coverings -/

private lemma part1_pi0_adj (X : SetoidObj) (S : Type) :
    Function.Bijective (fun (g : pi0Obj X → S) =>
      (⟨fun x => g ((pi0Unit X).toFun x), fun h => congrArg g ((pi0Unit X).map_rel h)⟩ :
        SetoidHom X (discObj S))) := by
  constructor
  · intro g₁ g₂ h
    funext q
    refine Quotient.inductionOn' q (fun x => ?_)
    have hx := congrFun (congrArg SetoidHom.toFun h) x
    exact hx
  · intro f
    refine ⟨Quotient.lift f.toFun (fun _ _ h => f.map_rel h), ?_⟩
    cases f
    rfl

private lemma part1_pi0_pullback_iff (X Y : SetoidObj) (f : SetoidHom X Y) :
    IsPullbackSquare f.toFun (pi0Unit X).toFun (pi0Unit Y).toFun (pi0Map f) ↔
      IsTrivialCovering f := by
  constructor
  · intro hPB x y hxy
    have heq : (pi0Unit Y).toFun y = pi0Map f ((pi0Unit X).toFun x) :=
      Quotient.sound (Y.rel.symm hxy)
    obtain ⟨x', ⟨hx'1, hx'2⟩, hx'_uniq⟩ := hPB.2 y ((pi0Unit X).toFun x) heq
    refine ⟨x', ⟨X.rel.symm (Quotient.exact hx'2), hx'1⟩, ?_⟩
    rintro x'' ⟨hr, hf⟩
    exact hx'_uniq x'' ⟨hf, Quotient.sound (X.rel.symm hr)⟩
  · intro hcov
    refine ⟨fun a => rfl, fun y q hq => ?_⟩
    refine Quotient.inductionOn' q (fun x hx => ?_) hq
    have hrel : Y.rel.r (f.toFun x) y := Y.rel.symm (Quotient.exact hx)
    obtain ⟨x', ⟨hr, hf⟩, huniq⟩ := hcov x y hrel
    refine ⟨x', ⟨hf, Quotient.sound (X.rel.symm hr)⟩, ?_⟩
    rintro x'' ⟨hf'', hq''⟩
    exact huniq x'' ⟨X.rel.symm (Quotient.exact hq''), hf''⟩

/-! ## Part 2: Reduction Adjunction `red ⊣ incl` and de Rham Adjunction `ℑ ⊣ ι` -/

private lemma part2_red_adj (R : NilCommRing) (S : RedCommRing) :
    Function.Bijective (fun (g : R.red.carrier →+* S.carrier) => g.comp R.redMap) := by
  constructor
  · intro g₁ g₂ h
    exact Ideal.Quotient.ringHom_ext h
  · intro φ
    refine ⟨Ideal.Quotient.lift (nilradicalIdeal R.carrier) φ (fun r hr => ?_), ?_⟩
    · rcases hr with ⟨n, hn⟩
      exact S.isReduced (φ r) ⟨n, by rw [← map_pow, hn, map_zero]⟩
    · ext r
      rfl

private def redIdemInv (R : NilCommRing) : R.red.toNil.red.toNil.carrier →+* R.red.toNil.carrier :=
  Ideal.Quotient.lift (nilradicalIdeal R.red.toNil.carrier) (RingHom.id R.red.toNil.carrier)
    (fun x hx => R.red.isReduced x hx)

private lemma redIdemInv_comp_redMap (R : NilCommRing) :
    (redIdemInv R).comp R.red.toNil.redMap = RingHom.id R.red.toNil.carrier := by
  ext x
  rfl

private lemma redMap_comp_redIdemInv (R : NilCommRing) :
    R.red.toNil.redMap.comp (redIdemInv R) = RingHom.id R.red.toNil.red.toNil.carrier := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  rfl

private lemma mapRed_redMap_eq (R : NilCommRing) :
    NilCommRing.mapRed R.redMap = R.red.toNil.redMap := by
  apply Ideal.Quotient.ringHom_ext
  ext r
  rfl

private lemma part2_deRham_local (X : AlgPresheaf) : IsDeRhamLocal (deRham X) := by
  intro R
  have hcomp1 : ∀ x : (deRham X).obj R,
      X.map (redIdemInv R) ((deRhamUnit (deRham X)).app R x) = x := fun x => by
    let x' : X.obj R.red.toNil := x
    change X.map (redIdemInv R) (X.map (NilCommRing.mapRed R.redMap) x') = x'
    rw [mapRed_redMap_eq, ← X.map_comp, redIdemInv_comp_redMap, X.map_id]
  have hcomp2 : ∀ y : (deRham (deRham X)).obj R,
      (deRhamUnit (deRham X)).app R (X.map (redIdemInv R) y) = y := fun y => by
    let y' : X.obj R.red.toNil.red.toNil := y
    change X.map (NilCommRing.mapRed R.redMap) (X.map (redIdemInv R) y') = y'
    rw [mapRed_redMap_eq, ← X.map_comp, redMap_comp_redIdemInv, X.map_id]
  exact ⟨Function.LeftInverse.injective hcomp1, Function.RightInverse.surjective hcomp2⟩

private lemma algNatTrans_ext {X Y : AlgPresheaf} {f g : AlgNatTrans X Y}
    (h : ∀ R x, f.app R x = g.app R x) : f = g := by
  cases f; cases g
  congr
  funext R x
  exact h R x

private lemma part2_deRham_adj (X Y : AlgPresheaf) (hY : IsDeRhamLocal Y) :
    Function.Bijective (fun (g : AlgNatTrans (deRham X) Y) => g.comp (deRhamUnit X)) := by
  constructor
  · intro g₁ g₂ h
    apply algNatTrans_ext
    intro R x
    have hred_eq : ∀ y : X.obj R.red.toNil,
        g₁.app R.red.toNil (X.map R.red.toNil.redMap y) =
          g₂.app R.red.toNil (X.map R.red.toNil.redMap y) := fun y => by
      have hy := congrFun (congrFun (congrArg AlgNatTrans.app h) R.red.toNil) y
      exact hy
    have hnat1 := g₁.naturality R.redMap x
    have hnat2 := g₂.naturality R.redMap x
    apply (hY R).1
    change Y.map R.redMap (g₁.app R x) = Y.map R.redMap (g₂.app R x)
    rw [← hnat1, ← hnat2]
    change g₁.app R.red.toNil (X.map (NilCommRing.mapRed R.redMap) x) =
      g₂.app R.red.toNil (X.map (NilCommRing.mapRed R.redMap) x)
    rw [mapRed_redMap_eq]
    exact hred_eq x
  · intro f
    let invY : ∀ R : NilCommRing, Y.obj R.red.toNil → Y.obj R :=
      fun R => (Equiv.ofBijective ((deRhamUnit Y).app R) (hY R)).symm
    have hinv_right : ∀ (R : NilCommRing) (y : Y.obj R.red.toNil),
        Y.map R.redMap (invY R y) = y := fun R y =>
      (Equiv.ofBijective ((deRhamUnit Y).app R) (hY R)).apply_symm_apply y
    let g : AlgNatTrans (deRham X) Y :=
      { app := fun R x => invY R (f.app R.red.toNil x)
        naturality := fun {R S} φ x => by
          apply (hY S).1
          change Y.map S.redMap (invY S (f.app S.red.toNil (X.map (NilCommRing.mapRed φ) x))) =
            Y.map S.redMap (Y.map φ (invY R (f.app R.red.toNil x)))
          rw [hinv_right S, f.naturality (NilCommRing.mapRed φ) x]
          have hcomm : S.redMap.comp φ = (NilCommRing.mapRed φ).comp R.redMap := by
            ext r; rfl
          rw [← Y.map_comp, hcomm, Y.map_comp, hinv_right R] }
    refine ⟨g, ?_⟩
    apply algNatTrans_ext
    intro R x
    apply (hY R).1
    change Y.map R.redMap (invY R (f.app R.red.toNil (X.map R.redMap x))) =
      Y.map R.redMap (f.app R x)
    rw [hinv_right R, f.naturality R.redMap x]

/-! ## Part 3: Intrinsic Characterization of Formal Étaleness -/

private lemma nilpotent_ideal_le_nilradical {R : Type} [CommRing R]
    {I : Ideal R} (hI : ∃ n : ℕ, I ^ n = ⊥) : I ≤ nilradicalIdeal R := by
  intro r hr
  rcases hI with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hpow : r ^ n ∈ I ^ n := Ideal.pow_mem_pow hr n
  rw [hn] at hpow
  exact hpow

private def quotRedEquiv (R : NilCommRing) (I : Ideal R.carrier) (hI : ∃ n : ℕ, I ^ n = ⊥) :
    (quotNilCommRing R I hI).red.toNil.carrier ≃+* R.red.toNil.carrier := by
  let R' := quotNilCommRing R I hI
  let toBase : R'.carrier →+* R.red.toNil.carrier :=
    Ideal.Quotient.lift I R.redMap (fun r hr =>
      Ideal.Quotient.eq_zero_iff_mem.2 (nilpotent_ideal_le_nilradical hI hr))
  let toF : R'.red.toNil.carrier →+* R.red.toNil.carrier :=
    Ideal.Quotient.lift (nilradicalIdeal R'.carrier) toBase (fun y hy => by
      rcases hy with ⟨n, hn⟩
      exact R.red.isReduced (toBase y) ⟨n, by rw [← map_pow, hn, map_zero]⟩)
  let invF : R.red.toNil.carrier →+* R'.red.toNil.carrier :=
    NilCommRing.mapRed (R := R) (S := R') (Ideal.Quotient.mk I)
  have h1 : invF.comp toF = RingHom.id R'.red.toNil.carrier := by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    ext r; rfl
  have h2 : toF.comp invF = RingHom.id R.red.toNil.carrier := by
    apply Ideal.Quotient.ringHom_ext
    ext r; rfl
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => RingHom.congr_fun h1 x
      right_inv := fun y => RingHom.congr_fun h2 y
      map_mul' := toF.map_mul
      map_add' := toF.map_add }

private lemma quotRedEquiv_comp (R : NilCommRing) (I : Ideal R.carrier) (hI : ∃ n : ℕ, I ^ n = ⊥) :
    (quotRedEquiv R I hI).toRingHom.comp
      ((quotNilCommRing R I hI).redMap.comp (Ideal.Quotient.mk I)) = R.redMap := by
  ext r
  rfl

private def presheaf_map_ringEquiv {X : AlgPresheaf} {R S : NilCommRing}
    (e : R.carrier ≃+* S.carrier) :
    X.obj R ≃ X.obj S :=
  { toFun := X.map e.toRingHom
    invFun := X.map e.symm.toRingHom
    left_inv := fun x => by
      rw [← X.map_comp]
      have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R.carrier := by
        ext r; exact e.symm_apply_apply r
      rw [hid, X.map_id]
    right_inv := fun y => by
      rw [← X.map_comp]
      have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id S.carrier := by
        ext s; exact e.apply_symm_apply s
      rw [hid, X.map_id] }

private lemma deRhamEtale_to_nilpotent {X Y : AlgPresheaf} (f : AlgNatTrans X Y)
    (hf : IsDeRhamEtale f) : IsNilpotentFormallyEtale f := by
  intro R I hI
  let R' := quotNilCommRing R I hI
  let e : R'.red.toNil.carrier ≃+* R.red.toNil.carrier := quotRedEquiv R I hI
  let eX : X.obj R'.red.toNil ≃ X.obj R.red.toNil := presheaf_map_ringEquiv e
  let eY : Y.obj R'.red.toNil ≃ Y.obj R.red.toNil := presheaf_map_ringEquiv e
  have hR'_pb : IsPullbackSquare (f.app R') (X.map R'.redMap) (Y.map R'.redMap) (f.app R'.red.toNil) :=
    hf R'
  let qI : R.carrier →+* R'.carrier := Ideal.Quotient.mk I
  have hR'_pb' : IsPullbackSquare (f.app R')
      (X.map (e.toRingHom.comp R'.redMap)) (Y.map (e.toRingHom.comp R'.redMap)) (f.app R.red.toNil) := by
    refine isPullbackSquare_congr_right eX eY
      (fun a => X.map_comp e.toRingHom R'.redMap a)
      (fun b => Y.map_comp e.toRingHom R'.redMap b)
      (fun c => f.naturality e.toRingHom c)
      hR'_pb
  have hOuter : IsPullbackSquare (f.app R)
      (X.map (e.toRingHom.comp R'.redMap) ∘ X.map qI)
      (Y.map (e.toRingHom.comp R'.redMap) ∘ Y.map qI)
      (f.app R.red.toNil) := by
    have hXcomp : X.map (e.toRingHom.comp R'.redMap) ∘ X.map qI = X.map R.redMap := by
      funext x
      dsimp only [Function.comp_apply]
      rw [← X.map_comp, RingHom.comp_assoc, quotRedEquiv_comp]
    have hYcomp : Y.map (e.toRingHom.comp R'.redMap) ∘ Y.map qI = Y.map R.redMap := by
      funext y
      dsimp only [Function.comp_apply]
      rw [← Y.map_comp, RingHom.comp_assoc, quotRedEquiv_comp]
    rw [hXcomp, hYcomp]
    exact hf R
  exact isPullbackSquare_cancel_left
    (fun a => (f.naturality (S := R') qI a).symm)
    hR'_pb'
    hOuter

private lemma nilpotent_to_deRhamEtale {X Y : AlgPresheaf} (f : AlgNatTrans X Y)
    (hf : IsNilpotentFormallyEtale f) : IsDeRhamEtale f := by
  intro R
  let I := nilradicalIdeal R.carrier
  have hI := R.nilpotent_nilradicalIdeal
  exact hf R I hI

private def quotBotEquiv (R : NilCommRing) (I : Ideal R.carrier) (hbot : I = ⊥) :
    R.carrier ≃+* (R.carrier ⧸ I) := by
  let toF : R.carrier →+* (R.carrier ⧸ I) := Ideal.Quotient.mk I
  let invF : (R.carrier ⧸ I) →+* R.carrier :=
    Ideal.Quotient.lift I (RingHom.id R.carrier) (fun r hr => by rw [hbot] at hr; exact hr)
  have h1 : invF.comp toF = RingHom.id R.carrier := by ext r; rfl
  have h2 : toF.comp invF = RingHom.id (R.carrier ⧸ I) := by
    apply Ideal.Quotient.ringHom_ext; ext r; rfl
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => RingHom.congr_fun h1 x
      right_inv := fun y => RingHom.congr_fun h2 y
      map_mul' := toF.map_mul
      map_add' := toF.map_add }

private def quotQuotEquiv (R : NilCommRing) (I J : Ideal R.carrier) (hJI : J ≤ I) :
    ((R.carrier ⧸ J) ⧸ Ideal.map (Ideal.Quotient.mk J) I) ≃+* (R.carrier ⧸ I) := by
  let qJ : R.carrier →+* R.carrier ⧸ J := Ideal.Quotient.mk J
  let qI : R.carrier →+* R.carrier ⧸ I := Ideal.Quotient.mk I
  let qIJ : (R.carrier ⧸ J) →+* ((R.carrier ⧸ J) ⧸ Ideal.map qJ I) :=
    Ideal.Quotient.mk (Ideal.map qJ I)
  let step1 : (R.carrier ⧸ J) →+* (R.carrier ⧸ I) :=
    Ideal.Quotient.lift J qI (fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (hJI hr))
  let toF : ((R.carrier ⧸ J) ⧸ Ideal.map qJ I) →+* (R.carrier ⧸ I) :=
    Ideal.Quotient.lift (Ideal.map qJ I) step1 (fun y hy => by
      have hle : Ideal.map qJ I ≤ RingHom.ker step1 := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        change step1 (qJ r) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 hr
      exact hle hy)
  let invF : (R.carrier ⧸ I) →+* ((R.carrier ⧸ J) ⧸ Ideal.map qJ I) :=
    Ideal.Quotient.lift I (qIJ.comp qJ) (fun r hr =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem qJ hr))
  have h1 : invF.comp toF = RingHom.id ((R.carrier ⧸ J) ⧸ Ideal.map qJ I) := by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    ext r; rfl
  have h2 : toF.comp invF = RingHom.id (R.carrier ⧸ I) := by
    apply Ideal.Quotient.ringHom_ext
    ext r; rfl
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => RingHom.congr_fun h1 x
      right_inv := fun y => RingHom.congr_fun h2 y
      map_mul' := toF.map_mul
      map_add' := toF.map_add }

private lemma squareZero_to_nilpotent_aux {X Y : AlgPresheaf} (f : AlgNatTrans X Y)
    (hf : IsSquareZeroFormallyEtale f) :
    ∀ (n : ℕ) (R : NilCommRing) (I : Ideal R.carrier) (hI : I ^ n = ⊥),
      IsPullbackSquare (f.app R) (X.map (Ideal.Quotient.mk I))
        (Y.map (Ideal.Quotient.mk I)) (f.app (quotNilCommRing R I ⟨n, hI⟩)) := by
  intro n
  induction n with
  | zero =>
    intro R I hI
    have hbot : I = ⊥ := by
      have htop : (⊤ : Ideal R.carrier) = ⊥ := by simpa [pow_zero] using hI
      exact le_antisymm (le_trans le_top (le_of_eq htop)) bot_le
    let R' := quotNilCommRing R I ⟨0, hI⟩
    let e : R.carrier ≃+* R'.carrier := quotBotEquiv R I hbot
    exact isPullbackSquare_of_bijective
      (fun a => (f.naturality (S := R') (Ideal.Quotient.mk I) a).symm)
      (presheaf_map_ringEquiv (X := X) e).bijective
      (presheaf_map_ringEquiv (X := Y) e).bijective
  | succ k ih =>
    intro R I hI
    cases k with
    | zero =>
      have hbot : I = ⊥ := by simpa [pow_one] using hI
      let R' := quotNilCommRing R I ⟨1, hI⟩
      let e : R.carrier ≃+* R'.carrier := quotBotEquiv R I hbot
      exact isPullbackSquare_of_bijective
        (fun a => (f.naturality (S := R') (Ideal.Quotient.mk I) a).symm)
        (presheaf_map_ringEquiv (X := X) e).bijective
        (presheaf_map_ringEquiv (X := Y) e).bijective
    | succ m =>
      let J : Ideal R.carrier := I ^ (m + 1)
      have hJ2 : J ^ 2 = ⊥ := by
        rw [← pow_mul, eq_bot_iff]
        have hle : m + 2 ≤ (m + 1) * 2 := by omega
        calc I ^ ((m + 1) * 2) ≤ I ^ (m + 2) := Ideal.pow_le_pow_right hle
          _ = ⊥ := hI
      have hJI : J ≤ I := by
        calc J = I ^ (m + 1) := rfl
          _ ≤ I ^ 1 := Ideal.pow_le_pow_right (by omega)
          _ = I := pow_one I
      let R₁ := quotNilCommRing R J ⟨2, hJ2⟩
      let I₁ : Ideal R₁.carrier := Ideal.map (Ideal.Quotient.mk J) I
      have hI₁ : I₁ ^ (m + 1) = ⊥ := by
        change (Ideal.map (Ideal.Quotient.mk J) I) ^ (m + 1) = ⊥
        rw [← Ideal.map_pow]
        rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
        intro r hr
        change Ideal.Quotient.mk J r = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 hr
      let R₂ := quotNilCommRing R₁ I₁ ⟨m + 1, hI₁⟩
      let R' := quotNilCommRing R I ⟨m + 2, hI⟩
      have hLeft : IsPullbackSquare (f.app R) (X.map (Ideal.Quotient.mk J))
          (Y.map (Ideal.Quotient.mk J)) (f.app R₁) := hf R J hJ2
      have hRight : IsPullbackSquare (f.app R₁) (X.map (Ideal.Quotient.mk I₁))
          (Y.map (Ideal.Quotient.mk I₁)) (f.app R₂) := ih R₁ I₁ hI₁
      have hComp := isPullbackSquare_comp_horz hLeft hRight
      let e : R₂.carrier ≃+* R'.carrier := quotQuotEquiv R I J hJI
      let qJ : R.carrier →+* R₁.carrier := Ideal.Quotient.mk J
      let qI₁ : R₁.carrier →+* R₂.carrier := Ideal.Quotient.mk I₁
      let qI : R.carrier →+* R'.carrier := Ideal.Quotient.mk I
      have he_comp : (e.toRingHom.comp qI₁).comp qJ = qI := by
        ext r; rfl
      refine isPullbackSquare_congr_right
        (presheaf_map_ringEquiv (X := X) e)
        (presheaf_map_ringEquiv (X := Y) e)
        (fun x => by
          change X.map qI x = X.map e.toRingHom (X.map qI₁ (X.map qJ x))
          rw [← X.map_comp, ← X.map_comp, he_comp])
        (fun y => by
          change Y.map qI y = Y.map e.toRingHom (Y.map qI₁ (Y.map qJ y))
          rw [← Y.map_comp, ← Y.map_comp, he_comp])
        (fun c => f.naturality e.toRingHom c)
        hComp

private lemma part3_iff (X Y : AlgPresheaf) (f : AlgNatTrans X Y) :
    (IsDeRhamEtale f ↔ IsNilpotentFormallyEtale f) ∧
    (IsNilpotentFormallyEtale f ↔ IsSquareZeroFormallyEtale f) := by
  refine ⟨⟨deRhamEtale_to_nilpotent f, nilpotent_to_deRhamEtale f⟩, ⟨?_, ?_⟩⟩
  · intro hf R I hI
    exact hf R I ⟨2, hI⟩
  · intro hf R I ⟨n, hI⟩
    exact squareZero_to_nilpotent_aux f hf n R I hI

private lemma part3_comp (X Y Z : AlgPresheaf) (f : AlgNatTrans X Y) (g : AlgNatTrans Y Z)
    (hf : IsDeRhamEtale f) (hg : IsDeRhamEtale g) : IsDeRhamEtale (g.comp f) := fun R =>
  isPullbackSquare_comp_vert
    (f₁ := f.app R) (f₂ := g.app R)
    (g₁ := (deRhamUnit X).app R) (g₂ := (deRhamUnit Y).app R) (g₃ := (deRhamUnit Z).app R)
    (h₁ := (deRhamMap f).app R) (h₂ := (deRhamMap g).app R)
    (hf R) (hg R)

private lemma part3_cancel (X Y Z : AlgPresheaf) (f : AlgNatTrans X Y) (g : AlgNatTrans Y Z)
    (hg : IsDeRhamEtale g) (hgf : IsDeRhamEtale (g.comp f)) : IsDeRhamEtale f := fun R =>
  isPullbackSquare_cancel_top
    (f₁ := f.app R) (f₂ := g.app R)
    (g₁ := (deRhamUnit X).app R) (g₂ := (deRhamUnit Y).app R) (g₃ := (deRhamUnit Z).app R)
    (h₁ := (deRhamMap f).app R) (h₂ := (deRhamMap g).app R)
    (fun a => (f.naturality R.redMap a).symm)
    (hg R) (hgf R)

/-! ## Part 4: Affine Specialization and Concrete Examples -/

private lemma part4_spec_iff (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) :
    IsDeRhamEtale (specMap φ) ↔ RingHomFormallyEtaleOnNil φ := by
  rw [(part3_iff (specPresheaf B) (specPresheaf A) (specMap φ)).1,
      (part3_iff (specPresheaf B) (specPresheaf A) (specMap φ)).2]
  constructor
  · intro hf R I hI g hBar hcomm
    exact (hf R I hI).2 g hBar hcomm.symm
  · intro hf R I hI
    refine ⟨fun h => RingHom.ext (fun _ => rfl), fun g hBar hcomm => hf R I hI g hBar hcomm.symm⟩

private lemma part4_invertTwo_etale : IsDeRhamEtale invertTwoToTerminal := by
  rw [(part3_iff invertTwoPresheaf terminalPresheaf invertTwoToTerminal).1,
      (part3_iff invertTwoPresheaf terminalPresheaf invertTwoToTerminal).2]
  intro R I hI
  refine ⟨fun _ => rfl, fun _ uBar _ => ?_⟩
  rcases uBar with ⟨u0, hu0⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u0
  have hmem : (2 : R.carrier) * a - 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.1
    rw [map_sub, map_mul, map_ofNat, map_one, ha]
    let u0' : R.carrier ⧸ I := u0
    have hu0' : (2 : R.carrier ⧸ I) * u0' = 1 := hu0
    change (2 : R.carrier ⧸ I) * u0' - 1 = 0
    rw [hu0', sub_self]
  let x : R.carrier := 2 * a - 1
  have hx2 : x * x = 0 := by
    have hpow : x ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hmem 2
    rw [hI] at hpow
    have h0 : x ^ 2 = 0 := hpow
    rwa [sq] at h0
  let u : R.carrier := a * (1 - x)
  have hu : (2 : R.carrier) * u = 1 := by
    have h2a : (2 : R.carrier) * a = 1 + x := by
      dsimp only [x]
      rw [add_sub_cancel]
    calc (2 : R.carrier) * (a * (1 - x))
        = ((2 : R.carrier) * a) * (1 - x) := (mul_assoc _ _ _).symm
      _ = (1 + x) * (1 - x) := by rw [h2a]
      _ = 1 - x * x := by
          rw [add_mul, one_mul, mul_sub, mul_one, sub_add_sub_cancel]
      _ = 1 := by rw [hx2, sub_zero]
  have hu_bar : invertTwoPresheaf.map (Ideal.Quotient.mk I) ⟨u, hu⟩ = ⟨u0, hu0⟩ := by
    apply Subtype.ext
    change Ideal.Quotient.mk I (a * (1 - x)) = u0
    have hmx : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
    rw [map_mul, map_sub, map_one, ha, hmx, sub_zero]
    exact mul_one (M := R.carrier ⧸ I) u0
  refine ⟨⟨u, hu⟩, ⟨rfl, hu_bar⟩, ?_⟩
  rintro ⟨v, hv⟩ ⟨_, _⟩
  apply Subtype.ext
  calc v = v * 1 := (mul_one v).symm
    _ = v * ((2 : R.carrier) * u) := by rw [hu]
    _ = ((2 : R.carrier) * v) * u := by rw [← mul_assoc, mul_comm v 2]
    _ = 1 * u := by rw [hv]
    _ = u := one_mul u

/-- The ring of dual numbers `ℤ[ε]/(ε²)` realized explicitly on `ℤ × ℤ`. -/
private structure DualInt where
  re : ℤ
  im : ℤ

private lemma DualInt.ext {x y : DualInt} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : CommRing DualInt where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  mul x y := ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩
  nsmul n x := ⟨(n : ℤ) * x.re, (n : ℤ) * x.im⟩
  zsmul z x := ⟨z * x.re, z * x.im⟩
  add_assoc x y z := DualInt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := DualInt.ext (zero_add _) (zero_add _)
  add_zero x := DualInt.ext (add_zero _) (add_zero _)
  nsmul_zero x := DualInt.ext
    (by change ((0 : ℕ) : ℤ) * x.re = 0; rw [Nat.cast_zero, zero_mul])
    (by change ((0 : ℕ) : ℤ) * x.im = 0; rw [Nat.cast_zero, zero_mul])
  nsmul_succ n x := DualInt.ext
    (by change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul])
    (by change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul])
  zsmul_zero' x := DualInt.ext
    (by change (0 : ℤ) * x.re = 0; rw [zero_mul])
    (by change (0 : ℤ) * x.im = 0; rw [zero_mul])
  zsmul_succ' n x := DualInt.ext
    (by change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul])
    (by change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul])
  zsmul_neg' n x := DualInt.ext
    (by change (Int.negSucc n) * x.re = -(((n + 1 : ℕ) : ℤ) * x.re)
        rw [Int.negSucc_eq, neg_mul]; rfl)
    (by change (Int.negSucc n) * x.im = -(((n + 1 : ℕ) : ℤ) * x.im)
        rw [Int.negSucc_eq, neg_mul]; rfl)
  neg_add_cancel x := DualInt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := DualInt.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := DualInt.ext (mul_add _ _ _) (by
    change x.re * (y.im + z.im) + x.im * (y.re + z.re) =
      (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re)
    rw [mul_add, mul_add]
    ac_rfl)
  right_distrib x y z := DualInt.ext (add_mul _ _ _) (by
    change (x.re + y.re) * z.im + (x.im + y.im) * z.re =
      (x.re * z.im + x.im * z.re) + (y.re * z.im + y.im * z.re)
    rw [add_mul, add_mul]
    ac_rfl)
  zero_mul x := DualInt.ext (zero_mul _) (by
    change (0 : ℤ) * x.im + 0 * x.re = 0
    rw [zero_mul, zero_mul, add_zero])
  mul_zero x := DualInt.ext (mul_zero _) (by
    change x.re * (0 : ℤ) + x.im * 0 = 0
    rw [mul_zero, mul_zero, add_zero])
  mul_assoc x y z := DualInt.ext (mul_assoc _ _ _) (by
    change (x.re * y.re) * z.im + (x.re * y.im + x.im * y.re) * z.re =
      x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re)
    rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc])
  one_mul x := DualInt.ext (one_mul _) (by
    change (1 : ℤ) * x.im + 0 * x.re = x.im
    rw [one_mul, zero_mul, add_zero])
  mul_one x := DualInt.ext (mul_one _) (by
    change x.re * (0 : ℤ) + x.im * 1 = x.im
    rw [mul_zero, mul_one, zero_add])
  mul_comm x y := DualInt.ext (mul_comm _ _) (by
    change x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re
    rw [mul_comm x.re y.im, mul_comm x.im y.re, add_comm])

private lemma int_pow_eq_zero {a : ℤ} {n : ℕ} (h : a ^ n = 0) : a = 0 := by
  induction n with
  | zero => exact absurd h (by rw [pow_zero]; exact one_ne_zero)
  | succ k ih =>
    rw [pow_succ] at h
    rcases Int.mul_eq_zero.1 h with hk | ha
    · exact ih hk
    · exact ha

private lemma dualInt_pow_re (x : DualInt) (n : ℕ) : (x ^ n).re = x.re ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change (x ^ k).re * x.re = x.re ^ k * x.re
    rw [ih]

private def dualIntNil : NilCommRing where
  carrier := DualInt
  ring := inferInstance
  nilpotent_nilradicalIdeal := by
    refine ⟨2, ?_⟩
    rw [eq_bot_iff, sq]
    refine Ideal.mul_le.2 (fun x hx y hy => ?_)
    rcases hx with ⟨nx, hnx⟩
    rcases hy with ⟨ny, hny⟩
    have hxre : x.re = 0 := by
      have h0 : x.re ^ nx = 0 := by
        rw [← dualInt_pow_re, hnx]
        rfl
      exact int_pow_eq_zero h0
    have hyre : y.re = 0 := by
      have h0 : y.re ^ ny = 0 := by
        rw [← dualInt_pow_re, hny]
        rfl
      exact int_pow_eq_zero h0
    change x * y = (0 : DualInt)
    apply DualInt.ext
    · change x.re * y.re = 0; rw [hxre, zero_mul]
    · change x.re * y.im + x.im * y.re = 0; rw [hxre, hyre, zero_mul, mul_zero, add_zero]

private lemma part4_affineLine_not_etale : ¬ IsDeRhamEtale affineLineToTerminal := by
  intro hEt
  have hpb := hEt dualIntNil
  let eps : DualInt := ⟨0, 1⟩
  have heps_nil : eps ∈ nilradicalIdeal DualInt := by
    refine ⟨2, ?_⟩
    rw [sq]
    apply DualInt.ext <;> rfl
  have heps_red : dualIntNil.redMap eps = dualIntNil.redMap 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 heps_nil
  have huniq := hpb.2 PUnit.unit (dualIntNil.redMap 0) rfl
  have h0_sat : affineLineToTerminal.app dualIntNil (0 : DualInt) = PUnit.unit ∧
      (deRhamUnit affineLinePresheaf).app dualIntNil (0 : DualInt) = dualIntNil.redMap 0 :=
    ⟨rfl, rfl⟩
  have heps_sat : affineLineToTerminal.app dualIntNil eps = PUnit.unit ∧
      (deRhamUnit affineLinePresheaf).app dualIntNil eps = dualIntNil.redMap 0 :=
    ⟨rfl, heps_red⟩
  have hzero : eps = 0 := huniq.unique heps_sat h0_sat
  have h10 : (1 : ℤ) = 0 := congrArg DualInt.im hzero
  exact one_ne_zero h10

/-! ## Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_256445.main :=
  ⟨⟨part1_pi0_adj, part1_pi0_pullback_iff⟩,
   ⟨part2_red_adj, part2_deRham_local, part2_deRham_adj⟩,
   ⟨part3_iff, part3_comp, part3_cancel⟩,
   ⟨part4_spec_iff, part4_invertTwo_etale, part4_affineLine_not_etale⟩⟩
