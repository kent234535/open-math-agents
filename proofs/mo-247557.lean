import OMAStatements.S_mo_247557

open OMA.S_mo_247557

namespace OMA.P_mo_247557

-- General topological and principal-bundle helpers

private lemma isOpenMap_orbit_quotient {X K : Type} [TopologicalSpace X] [Group K]
    (act : X → K → X) (hcont : ∀ k : K, Continuous (fun x => act x k))
    (h1 : ∀ x, act x 1 = x) (hmul : ∀ x k₁ k₂, act (act x k₁) k₂ = act x (k₁ * k₂))
    (s : Setoid X) (hs : ∀ x y, s.r x y ↔ ∃ k : K, act x k = y) :
    IsOpenMap (Quotient.mk s) := by
  intro U hU
  rw [isOpen_coinduced]
  have heq : Quotient.mk s ⁻¹' (Quotient.mk s '' U) =
      ⋃ k : K, (fun x => act x k) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨k, hk⟩ := (hs y x).mp (Quotient.exact hxy)
      refine ⟨k⁻¹, ?_⟩
      have hx : act x k⁻¹ = y := by
        rw [← hk, hmul, mul_inv_cancel, h1]
      rw [hx]
      exact hy
    · rintro ⟨k, hk⟩
      refine ⟨act x k, hk, Quotient.sound ((hs _ _).mpr ⟨k⁻¹, ?_⟩)⟩
      rw [hmul, mul_inv_cancel, h1]
  change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U))
  rw [heq]
  exact isOpen_iUnion fun k => hU.preimage (hcont k)

private lemma continuous_of_isOpenMap_surj {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {q : X → Y} {f : Y → Z} (hopen : IsOpenMap q) (hsurj : Function.Surjective q)
    (hcomp : Continuous (f ∘ q)) : Continuous f := by
  rw [continuous_def]
  intro U hU
  have hpre : IsOpen (q ⁻¹' (f ⁻¹' U)) := hcomp.isOpen_preimage U hU
  have himg : f ⁻¹' U = q '' (q ⁻¹' (f ⁻¹' U)) := (Set.image_preimage_eq _ hsurj).symm
  rw [himg]
  exact hopen _ hpre

private lemma isOpenMap_restrict_preimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq_cont : Continuous q) (hq_open : IsOpenMap q)
    {W : Set Y} (hW : IsOpen W) :
    IsOpenMap (fun x : {x : X // q x ∈ W} => (⟨q x.1, x.2⟩ : {y : Y // y ∈ W})) := by
  intro U hU
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨U', hU', rfl⟩
  have hU'' : IsOpen (U' ∩ q ⁻¹' W) := hU'.inter (hq_cont.isOpen_preimage W hW)
  have hqimg : IsOpen (q '' (U' ∩ q ⁻¹' W)) := hq_open _ hU''
  have heq : (fun x : {x : X // q x ∈ W} => (⟨q x.1, x.2⟩ : {y : Y // y ∈ W})) ''
      (Subtype.val ⁻¹' U') = Subtype.val ⁻¹' (q '' (U' ∩ q ⁻¹' W)) := by
    ext ⟨y, hy⟩
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨x, hxW⟩, hxU', hxy⟩
      have hqxy : q x = y := congrArg Subtype.val hxy
      exact ⟨x, ⟨hxU', hxW⟩, hqxy⟩
    · rintro ⟨x, ⟨hxU', hxW⟩, hqxy⟩
      exact ⟨⟨x, hxW⟩, hxU', Subtype.ext hqxy⟩
  rw [heq]
  exact hqimg.preimage continuous_subtype_val

private lemma principal_equiv_symm {P B G : Type} [TopologicalSpace P] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] {act : P → G → P} {p : P → B}
    (hP : IsPrincipalBundle act p) {U : Set B}
    (φ : {x : P // p x ∈ U} ≃ₜ {y : B // y ∈ U} × G)
    (heq : ∀ (x : {x : P // p x ∈ U}) (g : G) (hx : p (act x.1 g) ∈ U),
      φ ⟨act x.1 g, hx⟩ = ((φ x).1, (φ x).2 * g))
    (u : {y : B // y ∈ U}) (g₁ g₂ : G) :
    (φ.symm (u, g₁ * g₂)).1 = act (φ.symm (u, g₁)).1 g₂ := by
  have hx : p (act (φ.symm (u, g₁)).1 g₂) ∈ U := by
    rw [hP.2.2.2.2.1]
    exact (φ.symm (u, g₁)).2
  have hsub : φ.symm (u, g₁ * g₂) = ⟨act (φ.symm (u, g₁)).1 g₂, hx⟩ := by
    apply φ.injective
    rw [φ.apply_symm_apply, heq, φ.apply_symm_apply]
  exact congrArg Subtype.val hsub

private lemma contractible_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ContractibleSpace X) (hY : ContractibleSpace Y) : ContractibleSpace (X × Y) := by
  rw [contractible_iff_id_nullhomotopic] at hX hY ⊢
  rcases hX with ⟨x₀, ⟨Hx⟩⟩
  rcases hY with ⟨y₀, ⟨Hy⟩⟩
  refine ⟨(x₀, y₀), ⟨{
    toFun := fun p => (Hx (p.1, p.2.1), Hy (p.1, p.2.2))
    continuous_toFun :=
      (Hx.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (Hy.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    map_zero_left := fun p => Prod.ext (Hx.map_zero_left p.1) (Hy.map_zero_left p.2)
    map_one_left := fun p => Prod.ext (Hx.map_one_left p.1) (Hy.map_one_left p.2) }⟩⟩

-- Part 1: EG → EG / H is a universal principal H-bundle (Mitchell, Proposition 3.5)

private theorem part1 {G EG BG : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG]
    (actG : EG → G → EG) (pG : EG → BG)
    (hH : IsPrincipalBundle (fun (g : G) (h : H) => g * (h : G)) (QuotientGroup.mk : G → G ⧸ H))
    (hEG : ContractibleSpace EG) (hPG : IsPrincipalBundle actG pG) :
    ContractibleSpace EG ∧
    IsPrincipalBundle (fun (e : EG) (h : H) => actG e (h : G))
      (Quotient.mk (subOrbitSetoid hPG H)) := by
  refine ⟨hEG, ?_, hPG.2.1, fun e h₁ h₂ => hPG.2.2.1 e h₁ h₂,
    continuous_quotient_mk', fun e h => Eq.symm (Quotient.sound ⟨h, rfl⟩), ?_⟩
  · exact hPG.1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro q₀
    obtain ⟨e₀, rfl⟩ := Quotient.exists_rep q₀
    obtain ⟨U, hU_open, he₀U, φ, hφ_proj, hφ_eq⟩ := hPG.2.2.2.2.2 (pG e₀)
    let g₀ : G := (φ ⟨e₀, he₀U⟩).2
    obtain ⟨V, hV_open, hg₀V, ψ, hψ_proj, hψ_eq⟩ := hH.2.2.2.2.2 (QuotientGroup.mk g₀)
    let qH : EG → Quotient (subOrbitSetoid hPG H) := Quotient.mk (subOrbitSetoid hPG H)
    have hqH_open : IsOpenMap qH :=
      isOpenMap_orbit_quotient (fun (e : EG) (h : H) => actG e (h : G))
        (fun h => hPG.1.comp (continuous_id.prodMk continuous_const))
        hPG.2.1 (fun e h₁ h₂ => hPG.2.2.1 e h₁ h₂) (subOrbitSetoid hPG H) (fun _ _ => Iff.rfl)
    let O_sub : Set {e : EG // pG e ∈ U} := (fun x => QuotientGroup.mk (φ x).2) ⁻¹' V
    have hO_sub_open : IsOpen O_sub :=
      hV_open.preimage (QuotientGroup.continuous_mk.comp (continuous_snd.comp φ.continuous))
    let O : Set EG := Subtype.val '' O_sub
    have hO_open : IsOpen O :=
      (hPG.2.2.2.1.isOpen_preimage U hU_open).isOpenMap_subtype_val O_sub hO_sub_open
    have hO_mem : ∀ e, e ∈ O ↔ ∃ hU : pG e ∈ U, QuotientGroup.mk (φ ⟨e, hU⟩).2 ∈ V := by
      intro e
      constructor
      · rintro ⟨⟨e', he'U⟩, he'V, rfl⟩
        exact ⟨he'U, he'V⟩
      · rintro ⟨heU, heV⟩
        exact ⟨⟨e, heU⟩, heV, rfl⟩
    have hO_sat : ∀ e (h : H), e ∈ O → actG e (h : G) ∈ O := by
      intro e h heO
      obtain ⟨heU, heV⟩ := (hO_mem e).mp heO
      have heU' : pG (actG e (h : G)) ∈ U := by rw [hPG.2.2.2.2.1]; exact heU
      refine (hO_mem _).mpr ⟨heU', ?_⟩
      rw [hφ_eq ⟨e, heU⟩ (h : G) heU']
      dsimp only
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]
      exact heV
    let W : Set (Quotient (subOrbitSetoid hPG H)) := qH '' O
    have hW_open : IsOpen W := hqH_open O hO_open
    have hq₀W : qH e₀ ∈ W := ⟨e₀, (hO_mem e₀).mpr ⟨he₀U, hg₀V⟩, rfl⟩
    have hpreW : ∀ e, qH e ∈ W ↔ e ∈ O := by
      intro e
      constructor
      · rintro ⟨e', he'O, he'e⟩
        obtain ⟨h, hh⟩ := Quotient.exact he'e
        rw [← hh]
        exact hO_sat e' h he'O
      · intro heO
        exact ⟨e, heO, rfl⟩
    have heU_of_W : ∀ x : {e : EG // qH e ∈ W}, pG x.1 ∈ U :=
      fun x => ((hO_mem x.1).mp ((hpreW x.1).mp x.2)).1
    have heV_of_W : ∀ x : {e : EG // qH e ∈ W},
        QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2 ∈ V :=
      fun x => ((hO_mem x.1).mp ((hpreW x.1).mp x.2)).2
    have hqH_W_open : IsOpenMap (fun x : {e : EG // qH e ∈ W} => (⟨qH x.1, x.2⟩ : {w // w ∈ W})) :=
      isOpenMap_restrict_preimage continuous_quotient_mk' hqH_open hW_open
    have hqH_W_surj : Function.Surjective
        (fun x : {e : EG // qH e ∈ W} => (⟨qH x.1, x.2⟩ : {w // w ∈ W})) := by
      rintro ⟨w, hw⟩
      obtain ⟨e, rfl⟩ := Quotient.exists_rep w
      exact ⟨⟨e, hw⟩, rfl⟩
    have hα_wd : ∀ (x y : {e : EG // qH e ∈ W}), qH x.1 = qH y.1 →
        ((φ ⟨x.1, heU_of_W x⟩).1, (⟨QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩ : {v // v ∈ V})) =
        ((φ ⟨y.1, heU_of_W y⟩).1, (⟨QuotientGroup.mk (φ ⟨y.1, heU_of_W y⟩).2, heV_of_W y⟩ : {v // v ∈ V})) := by
      intro x y hxy
      obtain ⟨h, hh⟩ := Quotient.exact hxy
      have hyx : (⟨y.1, heU_of_W y⟩ : {e // pG e ∈ U}) = ⟨actG x.1 (h : G), by
          rw [hh]; exact heU_of_W y⟩ := Subtype.ext hh.symm
      apply Prod.ext
      · dsimp only
        rw [hyx, hφ_eq ⟨x.1, heU_of_W x⟩ (h : G)]
      · apply Subtype.ext
        change QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2 = QuotientGroup.mk (φ ⟨y.1, heU_of_W y⟩).2
        rw [hyx, hφ_eq ⟨x.1, heU_of_W x⟩ (h : G)]
        dsimp only
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]
    let α : {w // w ∈ W} → {y : BG // y ∈ U} × {v : G ⧸ H // v ∈ V} := fun w =>
      let e := Classical.choose (hqH_W_surj w)
      ((φ ⟨e.1, heU_of_W e⟩).1, ⟨QuotientGroup.mk (φ ⟨e.1, heU_of_W e⟩).2, heV_of_W e⟩)
    have hα_eq : ∀ x : {e : EG // qH e ∈ W},
        α ⟨qH x.1, x.2⟩ =
          ((φ ⟨x.1, heU_of_W x⟩).1, ⟨QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩) := by
      intro x
      exact hα_wd (Classical.choose (hqH_W_surj ⟨qH x.1, x.2⟩)) x
        (congrArg Subtype.val (Classical.choose_spec (hqH_W_surj ⟨qH x.1, x.2⟩)))
    have hα_cont : Continuous α := by
      refine continuous_of_isOpenMap_surj hqH_W_open hqH_W_surj ?_
      have hcomp : α ∘ (fun x : {e : EG // qH e ∈ W} => (⟨qH x.1, x.2⟩ : {w // w ∈ W})) =
          fun x => ((φ ⟨x.1, heU_of_W x⟩).1,
            ⟨QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩) :=
        funext hα_eq
      rw [hcomp]
      have hφx : Continuous (fun x : {e : EG // qH e ∈ W} => φ ⟨x.1, heU_of_W x⟩) :=
        φ.continuous.comp (continuous_subtype_val.subtype_mk _)
      exact (continuous_fst.comp hφx).prodMk
        ((QuotientGroup.continuous_mk.comp (continuous_snd.comp hφx)).subtype_mk _)
    have hinv_mem : ∀ p : {w // w ∈ W} × H,
        qH (φ.symm ((α p.1).1, (ψ.symm ((α p.1).2, p.2)).1)).1 ∈ W := by
      intro p
      refine (hpreW _).mpr ((hO_mem _).mpr ⟨(φ.symm ((α p.1).1, (ψ.symm ((α p.1).2, p.2)).1)).2, ?_⟩)
      rw [φ.apply_symm_apply]
      exact (ψ.symm ((α p.1).2, p.2)).2
    refine ⟨W, hW_open, hq₀W, {
      toFun := fun x => (⟨qH x.1, x.2⟩, (ψ ⟨(φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩).2)
      invFun := fun p => ⟨(φ.symm ((α p.1).1, (ψ.symm ((α p.1).2, p.2)).1)).1, hinv_mem p⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (φ.symm ((α ⟨qH x.1, x.2⟩).1,
          (ψ.symm ((α ⟨qH x.1, x.2⟩).2,
            (ψ ⟨(φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩).2)).1)).1 = x.1
        rw [hα_eq x]
        have hψ1 : (ψ ⟨(φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩).1 =
            ⟨QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩ :=
          Subtype.ext (hψ_proj _)
        rw [← hψ1, Prod.mk.eta, ψ.symm_apply_apply, Prod.mk.eta, φ.symm_apply_apply]
      right_inv := fun ⟨w, h⟩ => by
        obtain ⟨x, rfl⟩ := hqH_W_surj w
        let e' : {e : EG // qH e ∈ W} :=
          ⟨(φ.symm ((α ⟨qH x.1, x.2⟩).1, (ψ.symm ((α ⟨qH x.1, x.2⟩).2, h)).1)).1,
            hinv_mem (⟨qH x.1, x.2⟩, h)⟩
        have hφe' : φ ⟨e'.1, heU_of_W e'⟩ =
            ((φ ⟨x.1, heU_of_W x⟩).1, (ψ.symm (⟨QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩, h)).1) := by
          have hsub : (⟨e'.1, heU_of_W e'⟩ : {e : EG // pG e ∈ U}) =
              φ.symm ((α ⟨qH x.1, x.2⟩).1, (ψ.symm ((α ⟨qH x.1, x.2⟩).2, h)).1) := rfl
          rw [hsub, φ.apply_symm_apply, hα_eq x]
        apply Prod.ext
        · apply Subtype.ext
          change qH e'.1 = qH x.1
          have hqeq : (QuotientGroup.mk (φ ⟨e'.1, heU_of_W e'⟩).2 : G ⧸ H) =
              QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2 := by
            rw [hφe']
            dsimp only
            have h1 := hψ_proj (ψ.symm (⟨QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩, h))
            rw [ψ.apply_symm_apply] at h1
            exact h1.symm
          have hmemH : (φ ⟨e'.1, heU_of_W e'⟩).2⁻¹ * (φ ⟨x.1, heU_of_W x⟩).2 ∈ H :=
            QuotientGroup.eq.mp hqeq
          refine Quotient.sound ⟨⟨(φ ⟨e'.1, heU_of_W e'⟩).2⁻¹ * (φ ⟨x.1, heU_of_W x⟩).2, hmemH⟩, ?_⟩
          have hmul_g : (φ ⟨e'.1, heU_of_W e'⟩).2 *
              ((φ ⟨e'.1, heU_of_W e'⟩).2⁻¹ * (φ ⟨x.1, heU_of_W x⟩).2) =
              (φ ⟨x.1, heU_of_W x⟩).2 := by
            rw [← mul_assoc, mul_inv_cancel, one_mul]
          have hsym := principal_equiv_symm hPG φ hφ_eq (φ ⟨e'.1, heU_of_W e'⟩).1
            (φ ⟨e'.1, heU_of_W e'⟩).2 ((φ ⟨e'.1, heU_of_W e'⟩).2⁻¹ * (φ ⟨x.1, heU_of_W x⟩).2)
          rw [hmul_g, Prod.mk.eta, φ.symm_apply_apply] at hsym
          have h1eq : (φ ⟨e'.1, heU_of_W e'⟩).1 = (φ ⟨x.1, heU_of_W x⟩).1 := by
            rw [hφe']
          rw [h1eq, Prod.mk.eta, φ.symm_apply_apply] at hsym
          exact hsym.symm
        · change (ψ ⟨(φ ⟨e'.1, heU_of_W e'⟩).2, heV_of_W e'⟩).2 = h
          have hsub : (⟨(φ ⟨e'.1, heU_of_W e'⟩).2, heV_of_W e'⟩ : {g : G // QuotientGroup.mk g ∈ V}) =
              ψ.symm (⟨QuotientGroup.mk (φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩, h) := by
            apply Subtype.ext
            exact congrArg Prod.snd hφe'
          rw [hsub, ψ.apply_symm_apply]
      continuous_toFun := by
        have hφx : Continuous (fun x : {e : EG // qH e ∈ W} => φ ⟨x.1, heU_of_W x⟩) :=
          φ.continuous.comp (continuous_subtype_val.subtype_mk _)
        refine ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _).prodMk ?_
        exact continuous_snd.comp (ψ.continuous.comp ((continuous_snd.comp hφx).subtype_mk _))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_subtype_val.comp (φ.symm.continuous.comp ?_)
        refine (continuous_fst.comp (hα_cont.comp continuous_fst)).prodMk ?_
        exact continuous_subtype_val.comp (ψ.symm.continuous.comp
          ((continuous_snd.comp (hα_cont.comp continuous_fst)).prodMk continuous_snd)) },
      fun _ => rfl, ?_⟩
    · intro x h hx
      apply Prod.ext
      · apply Subtype.ext
        exact Eq.symm (Quotient.sound ⟨h, rfl⟩)
      · change (ψ ⟨(φ ⟨actG x.1 (h : G), heU_of_W ⟨actG x.1 (h : G), hx⟩⟩).2, _⟩).2 =
            (ψ ⟨(φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩).2 * h
        have hφact : (φ ⟨actG x.1 (h : G), heU_of_W ⟨actG x.1 (h : G), hx⟩⟩).2 =
            (φ ⟨x.1, heU_of_W x⟩).2 * (h : G) :=
          congrArg Prod.snd (hφ_eq ⟨x.1, heU_of_W x⟩ (h : G) _)
        have hsub : (⟨(φ ⟨actG x.1 (h : G), heU_of_W ⟨actG x.1 (h : G), hx⟩⟩).2,
            heV_of_W ⟨actG x.1 (h : G), hx⟩⟩ : {g : G // QuotientGroup.mk g ∈ V}) =
            ⟨(φ ⟨x.1, heU_of_W x⟩).2 * (h : G), by rw [← hφact]; exact heV_of_W ⟨actG x.1 (h : G), hx⟩⟩ :=
          Subtype.ext hφact
        rw [hsub]
        exact congrArg Prod.snd (hψ_eq ⟨(φ ⟨x.1, heU_of_W x⟩).2, heV_of_W x⟩ h _)

-- Part 2: Universal principal G-bundle EG × EQ → B'G and fiber bundle B'G → BG

private lemma isOpenMap_qDiag {G EG BG EQ BQ : Type}
    [Group G] [TopologicalSpace G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
    {actG : EG → G → EG} {pG : EG → BG} {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ) :
    IsOpenMap (Quotient.mk (diagOrbitSetoid hPG hPQ)) := by
  refine isOpenMap_orbit_quotient (diagAct actG actQ) ?_ ?_ ?_ (diagOrbitSetoid hPG hPQ)
    (fun _ _ => Iff.rfl)
  · intro g
    exact (hPG.1.comp (continuous_fst.prodMk continuous_const)).prodMk
      (hPQ.1.comp (continuous_snd.prodMk continuous_const))
  · intro p
    exact Prod.ext (hPG.2.1 p.1) (by
      change actQ p.2 (QuotientGroup.mk (1 : G)) = p.2
      rw [QuotientGroup.mk_one, hPQ.2.1])
  · intro p g₁ g₂
    exact Prod.ext (hPG.2.2.1 p.1 g₁ g₂) (by
      change actQ (actQ p.2 (QuotientGroup.mk g₁)) (QuotientGroup.mk g₂) =
        actQ p.2 (QuotientGroup.mk (g₁ * g₂))
      rw [hPQ.2.2.1, QuotientGroup.mk_mul])

private noncomputable def rTriv {G EG BG EQ BQ : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
    {actG : EG → G → EG} {pG : EG → BG} {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ)
    {U : Set BG} (hU_open : IsOpen U)
    (φ : {e : EG // pG e ∈ U} ≃ₜ {y : BG // y ∈ U} × G)
    (hφ_eq : ∀ (x : {e : EG // pG e ∈ U}) (g : G) (hx : pG (actG x.1 g) ∈ U),
      φ ⟨actG x.1 g, hx⟩ = ((φ x).1, (φ x).2 * g)) :
    {z : Quotient (diagOrbitSetoid hPG hPQ) // projToBG hPG hPQ z ∈ U} ≃ₜ
      {y : BG // y ∈ U} × EQ := by
  let qD : EG × EQ → Quotient (diagOrbitSetoid hPG hPQ) := Quotient.mk (diagOrbitSetoid hPG hPQ)
  have hqD_open : IsOpenMap qD := isOpenMap_qDiag H hPG hPQ
  have hr_cont : Continuous (projToBG hPG hPQ) :=
    (hPG.2.2.2.1.comp continuous_fst).quotient_lift _
  let W : Set (Quotient (diagOrbitSetoid hPG hPQ)) := projToBG hPG hPQ ⁻¹' U
  have hW_open : IsOpen W := hr_cont.isOpen_preimage U hU_open
  have hqW_open : IsOpenMap (fun p : {p : EG × EQ // qD p ∈ W} => (⟨qD p.1, p.2⟩ : {z // z ∈ W})) :=
    isOpenMap_restrict_preimage continuous_quotient_mk' hqD_open hW_open
  have hqW_surj : Function.Surjective
      (fun p : {p : EG × EQ // qD p ∈ W} => (⟨qD p.1, p.2⟩ : {z // z ∈ W})) := by
    rintro ⟨z, hz⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep z
    exact ⟨⟨p, hz⟩, rfl⟩
  have hwd : ∀ p₁ p₂ : {p : EG × EQ // qD p ∈ W}, qD p₁.1 = qD p₂.1 →
      ((φ ⟨p₁.1.1, p₁.2⟩).1, actQ p₁.1.2 (QuotientGroup.mk (φ ⟨p₁.1.1, p₁.2⟩).2)⁻¹) =
      ((φ ⟨p₂.1.1, p₂.2⟩).1, actQ p₂.1.2 (QuotientGroup.mk (φ ⟨p₂.1.1, p₂.2⟩).2)⁻¹) := by
    intro p₁ p₂ h12
    obtain ⟨g, hg⟩ := Quotient.exact h12
    have h1 : actG p₁.1.1 g = p₂.1.1 := congrArg Prod.fst hg
    have h2 : actQ p₁.1.2 (QuotientGroup.mk g) = p₂.1.2 := congrArg Prod.snd hg
    have hsub : (⟨p₂.1.1, p₂.2⟩ : {e : EG // pG e ∈ U}) =
        ⟨actG p₁.1.1 g, by rw [h1]; exact p₂.2⟩ := Subtype.ext h1.symm
    apply Prod.ext
    · rw [hsub, hφ_eq ⟨p₁.1.1, p₁.2⟩ g]
    · rw [← h2, hsub, hφ_eq ⟨p₁.1.1, p₁.2⟩ g]
      dsimp only
      rw [QuotientGroup.mk_mul, mul_inv_rev, hPQ.2.2.1, ← mul_assoc, mul_inv_cancel, one_mul]
  let toF : {z // z ∈ W} → {y : BG // y ∈ U} × EQ := fun z =>
    let p := Classical.choose (hqW_surj z)
    ((φ ⟨p.1.1, p.2⟩).1, actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)⁻¹)
  have htoF_eq : ∀ p : {p : EG × EQ // qD p ∈ W},
      toF ⟨qD p.1, p.2⟩ = ((φ ⟨p.1.1, p.2⟩).1, actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)⁻¹) := by
    intro p
    exact hwd (Classical.choose (hqW_surj ⟨qD p.1, p.2⟩)) p
      (congrArg Subtype.val (Classical.choose_spec (hqW_surj ⟨qD p.1, p.2⟩)))
  have htoF_cont : Continuous toF := by
    refine continuous_of_isOpenMap_surj hqW_open hqW_surj ?_
    have hcomp : toF ∘ (fun p : {p : EG × EQ // qD p ∈ W} => (⟨qD p.1, p.2⟩ : {z // z ∈ W})) =
        fun p => ((φ ⟨p.1.1, p.2⟩).1, actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)⁻¹) :=
      funext htoF_eq
    rw [hcomp]
    have hφp : Continuous (fun p : {p : EG × EQ // qD p ∈ W} => φ ⟨p.1.1, p.2⟩) :=
      φ.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    refine (continuous_fst.comp hφp).prodMk ?_
    exact hPQ.1.comp ((continuous_snd.comp continuous_subtype_val).prodMk
      ((QuotientGroup.continuous_mk.comp (continuous_snd.comp hφp)).inv))
  let invF : {y : BG // y ∈ U} × EQ → {z // z ∈ W} := fun q =>
    ⟨qD ((φ.symm (q.1, 1)).1, q.2), (φ.symm (q.1, 1)).2⟩
  have hinvF_cont : Continuous invF :=
    (continuous_quotient_mk'.comp
      ((continuous_subtype_val.comp (φ.symm.continuous.comp
        (continuous_fst.prodMk continuous_const))).prodMk continuous_snd)).subtype_mk _
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun z => by
        obtain ⟨p, rfl⟩ := hqW_surj z
        apply Subtype.ext
        change qD ((φ.symm ((toF ⟨qD p.1, p.2⟩).1, 1)).1, (toF ⟨qD p.1, p.2⟩).2) = qD p.1
        rw [htoF_eq p]
        dsimp only
        refine Quotient.sound ⟨(φ ⟨p.1.1, p.2⟩).2, Prod.ext ?_ ?_⟩
        · have hsym := principal_equiv_symm hPG φ hφ_eq (φ ⟨p.1.1, p.2⟩).1 1 (φ ⟨p.1.1, p.2⟩).2
          rw [one_mul, Prod.mk.eta, φ.symm_apply_apply] at hsym
          exact hsym.symm
        · change actQ (actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)⁻¹)
            (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2) = p.1.2
          rw [hPQ.2.2.1, inv_mul_cancel, hPQ.2.1]
      right_inv := fun ⟨u, x⟩ => by
        change toF ⟨qD ((φ.symm (u, 1)).1, x), (φ.symm (u, 1)).2⟩ = (u, x)
        rw [htoF_eq ⟨((φ.symm (u, 1)).1, x), (φ.symm (u, 1)).2⟩]
        dsimp only
        rw [φ.apply_symm_apply]
        dsimp only
        rw [QuotientGroup.mk_one, inv_one, hPQ.2.1]
      continuous_toFun := htoF_cont
      continuous_invFun := hinvF_cont }

private lemma rTriv_fst {G EG BG EQ BQ : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
    {actG : EG → G → EG} {pG : EG → BG} {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ)
    {U : Set BG} (hU_open : IsOpen U)
    (φ : {e : EG // pG e ∈ U} ≃ₜ {y : BG // y ∈ U} × G)
    (hφ_proj : ∀ x, (φ x).1.1 = pG x.1)
    (hφ_eq : ∀ (x : {e : EG // pG e ∈ U}) (g : G) (hx : pG (actG x.1 g) ∈ U),
      φ ⟨actG x.1 g, hx⟩ = ((φ x).1, (φ x).2 * g))
    (z : {z : Quotient (diagOrbitSetoid hPG hPQ) // projToBG hPG hPQ z ∈ U}) :
    (rTriv H hPG hPQ hU_open φ hφ_eq z).1.1 = projToBG hPG hPQ z.1 := by
  have hinv := (rTriv H hPG hPQ hU_open φ hφ_eq).left_inv z
  have hval := congrArg (fun w => projToBG hPG hPQ w.1) hinv
  change pG (φ.symm ((rTriv H hPG hPQ hU_open φ hφ_eq z).1, 1)).1 =
    projToBG hPG hPQ z.1 at hval
  rw [← hφ_proj, φ.apply_symm_apply] at hval
  exact hval

private theorem part2 {G EG BG EQ BQ : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
    (actG : EG → G → EG) (pG : EG → BG)
    (actQ : EQ → (G ⧸ H) → EQ) (pQ : EQ → BQ)
    (hEG : ContractibleSpace EG) (hPG : IsPrincipalBundle actG pG)
    (hEQ : ContractibleSpace EQ) (hPQ : IsPrincipalBundle actQ pQ) :
    ContractibleSpace (EG × EQ) ∧
    IsPrincipalBundle (diagAct actG actQ) (Quotient.mk (diagOrbitSetoid hPG hPQ)) ∧
    IsFiberBundle (F := EQ) (projToBG hPG hPQ) := by
  have hr_cont : Continuous (projToBG hPG hPQ) :=
    (hPG.2.2.2.1.comp continuous_fst).quotient_lift _
  refine ⟨contractible_prod hEG hEQ, ?_, hr_cont, ?_⟩
  · refine ⟨?_, ?_, ?_, continuous_quotient_mk', fun x g => Eq.symm (Quotient.sound ⟨g, rfl⟩), ?_⟩
    · exact (hPG.1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (hPQ.1.comp ((continuous_snd.comp continuous_fst).prodMk
          (QuotientGroup.continuous_mk.comp continuous_snd)))
    · intro x
      exact Prod.ext (hPG.2.1 x.1) (by
        change actQ x.2 (QuotientGroup.mk (1 : G)) = x.2
        rw [QuotientGroup.mk_one, hPQ.2.1])
    · intro x g₁ g₂
      exact Prod.ext (hPG.2.2.1 x.1 g₁ g₂) (by
        change actQ (actQ x.2 (QuotientGroup.mk g₁)) (QuotientGroup.mk g₂) =
          actQ x.2 (QuotientGroup.mk (g₁ * g₂))
        rw [hPQ.2.2.1, QuotientGroup.mk_mul])
    · intro z₀
      obtain ⟨U, hU_open, hz₀U, φ, hφ_proj, hφ_eq⟩ := hPG.2.2.2.2.2 (projToBG hPG hPQ z₀)
      let W : Set (Quotient (diagOrbitSetoid hPG hPQ)) := projToBG hPG hPQ ⁻¹' U
      have hW_open : IsOpen W := hr_cont.isOpen_preimage U hU_open
      let R := rTriv H hPG hPQ hU_open φ hφ_eq
      let qD : EG × EQ → Quotient (diagOrbitSetoid hPG hPQ) := Quotient.mk (diagOrbitSetoid hPG hPQ)
      have hinv_mem : ∀ q : {z // z ∈ W} × G,
          qD ((φ.symm ((R q.1).1, q.2)).1, actQ (R q.1).2 (QuotientGroup.mk q.2)) ∈ W :=
        fun q => (φ.symm ((R q.1).1, q.2)).2
      refine ⟨W, hW_open, hz₀U, {
        toFun := fun p => (⟨qD p.1, p.2⟩, (φ ⟨p.1.1, p.2⟩).2)
        invFun := fun q => ⟨((φ.symm ((R q.1).1, q.2)).1, actQ (R q.1).2 (QuotientGroup.mk q.2)),
          hinv_mem q⟩
        left_inv := fun p => by
          apply Subtype.ext
          change ((φ.symm ((R ⟨qD p.1, p.2⟩).1, (φ ⟨p.1.1, p.2⟩).2)).1,
            actQ (R ⟨qD p.1, p.2⟩).2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)) = p.1
          have hR_eq : R ⟨qD p.1, p.2⟩ =
              ((φ ⟨p.1.1, p.2⟩).1, actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)⁻¹) := by
            apply R.symm.injective
            rw [R.symm_apply_apply]
            apply Subtype.ext
            change qD p.1 = qD ((φ.symm ((φ ⟨p.1.1, p.2⟩).1, 1)).1,
              actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)⁻¹)
            refine Quotient.sound ⟨(φ ⟨p.1.1, p.2⟩).2⁻¹, Prod.ext ?_ ?_⟩
            · have hsym := principal_equiv_symm hPG φ hφ_eq (φ ⟨p.1.1, p.2⟩).1
                (φ ⟨p.1.1, p.2⟩).2 (φ ⟨p.1.1, p.2⟩).2⁻¹
              rw [mul_inv_cancel, Prod.mk.eta, φ.symm_apply_apply] at hsym
              exact hsym.symm
            · change actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2⁻¹) =
                actQ p.1.2 (QuotientGroup.mk (φ ⟨p.1.1, p.2⟩).2)⁻¹
              rw [QuotientGroup.mk_inv]
          rw [hR_eq]
          dsimp only
          apply Prod.ext
          · rw [Prod.mk.eta, φ.symm_apply_apply]
          · rw [hPQ.2.2.1, inv_mul_cancel, hPQ.2.1]
        right_inv := fun ⟨z, g⟩ => by
          apply Prod.ext
          · apply Subtype.ext
            change qD ((φ.symm ((R z).1, g)).1, actQ (R z).2 (QuotientGroup.mk g)) = z.1
            have h1 : qD ((φ.symm ((R z).1, 1)).1, (R z).2) = z.1 :=
              congrArg Subtype.val (R.left_inv z)
            rw [← h1]
            refine Quotient.sound ⟨g⁻¹, Prod.ext ?_ ?_⟩
            · have hsym := principal_equiv_symm hPG φ hφ_eq (R z).1 g g⁻¹
              rw [mul_inv_cancel] at hsym
              exact hsym.symm
            · change actQ (actQ (R z).2 (QuotientGroup.mk g)) (QuotientGroup.mk g⁻¹) = (R z).2
              rw [QuotientGroup.mk_inv, hPQ.2.2.1, mul_inv_cancel, hPQ.2.1]
          · change (φ ⟨(φ.symm ((R z).1, g)).1, (φ.symm ((R z).1, g)).2⟩).2 = g
            rw [φ.apply_symm_apply]
        continuous_toFun :=
          ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp (φ.continuous.comp
              ((continuous_fst.comp continuous_subtype_val).subtype_mk _)))
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          refine (continuous_subtype_val.comp (φ.symm.continuous.comp
            ((continuous_fst.comp (R.continuous.comp continuous_fst)).prodMk continuous_snd))).prodMk ?_
          exact hPQ.1.comp ((continuous_snd.comp (R.continuous.comp continuous_fst)).prodMk
            (QuotientGroup.continuous_mk.comp continuous_snd)) },
        fun _ => rfl, ?_⟩
      · intro p g hp
        apply Prod.ext
        · apply Subtype.ext
          exact Eq.symm (Quotient.sound ⟨g, rfl⟩)
        · change (φ ⟨actG p.1.1 g, hp⟩).2 = (φ ⟨p.1.1, p.2⟩).2 * g
          exact congrArg Prod.snd (hφ_eq ⟨p.1.1, p.2⟩ g hp)
  · intro b₀
    obtain ⟨U, hU_open, hb₀U, φ, hφ_proj, hφ_eq⟩ := hPG.2.2.2.2.2 b₀
    exact ⟨U, hU_open, hb₀U, rTriv H hPG hPQ hU_open φ hφ_eq,
      rTriv_fst H hPG hPQ hU_open φ hφ_proj hφ_eq⟩

-- Part 3: Fiber bundle Bρ : B'G → B(G ⧸ H) with fiber BH = EG / H

private lemma bProjTriv {G EG BG EQ BQ : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
    {actG : EG → G → EG} {pG : EG → BG} {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hH : IsPrincipalBundle (fun (g : G) (h : H) => g * (h : G)) (QuotientGroup.mk : G → G ⧸ H))
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ)
    {V : Set BQ} (hV_open : IsOpen V)
    (θ : {x : EQ // pQ x ∈ V} ≃ₜ {v : BQ // v ∈ V} × (G ⧸ H))
    (hθ_proj : ∀ x, (θ x).1.1 = pQ x.1)
    (hθ_eq : ∀ (x : {x : EQ // pQ x ∈ V}) (q : G ⧸ H) (hx : pQ (actQ x.1 q) ∈ V),
      θ ⟨actQ x.1 q, hx⟩ = ((θ x).1, (θ x).2 * q)) :
    ∃ T : {z : Quotient (diagOrbitSetoid hPG hPQ) // mapBProj hPG hPQ z ∈ V} ≃ₜ
        {v : BQ // v ∈ V} × Quotient (subOrbitSetoid hPG H),
      (∀ z, (T z).1.1 = mapBProj hPG hPQ z.1) ∧
      (∀ (v : {v : BQ // v ∈ V}) (e : EG),
        (T.symm (v, Quotient.mk (subOrbitSetoid hPG H) e)).1 =
          Quotient.mk (diagOrbitSetoid hPG hPQ) (e, (θ.symm (v, 1)).1)) := by
  let qH : EG → Quotient (subOrbitSetoid hPG H) := Quotient.mk (subOrbitSetoid hPG H)
  let qD : EG × EQ → Quotient (diagOrbitSetoid hPG hPQ) := Quotient.mk (diagOrbitSetoid hPG hPQ)
  have hqH_open : IsOpenMap qH :=
    isOpenMap_orbit_quotient (fun (e : EG) (h : H) => actG e (h : G))
      (fun h => hPG.1.comp (continuous_id.prodMk continuous_const))
      hPG.2.1 (fun e h₁ h₂ => hPG.2.2.1 e h₁ h₂) (subOrbitSetoid hPG H) (fun _ _ => Iff.rfl)
  have hqD_open : IsOpenMap qD := isOpenMap_qDiag H hPG hPQ
  have hBρ_cont : Continuous (mapBProj hPG hPQ) :=
    (hPQ.2.2.2.1.comp continuous_snd).quotient_lift _
  let W : Set (Quotient (diagOrbitSetoid hPG hPQ)) := mapBProj hPG hPQ ⁻¹' V
  have hW_open : IsOpen W := hBρ_cont.isOpen_preimage V hV_open
  have hqW_open : IsOpenMap (fun p : {p : EG × EQ // qD p ∈ W} => (⟨qD p.1, p.2⟩ : {z // z ∈ W})) :=
    isOpenMap_restrict_preimage continuous_quotient_mk' hqD_open hW_open
  have hqW_surj : Function.Surjective
      (fun p : {p : EG × EQ // qD p ∈ W} => (⟨qD p.1, p.2⟩ : {z // z ∈ W})) := by
    rintro ⟨z, hz⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep z
    exact ⟨⟨p, hz⟩, rfl⟩
  have hquot_same : ∀ (e : EG) (g₁ g₂ : G),
      (QuotientGroup.mk g₁ : G ⧸ H) = QuotientGroup.mk g₂ →
      qH (actG e g₁⁻¹) = qH (actG e g₂⁻¹) := by
    intro e g₁ g₂ h12
    have hmem : g₁ * g₂⁻¹ ∈ H := by
      have : QuotientGroup.mk (g₁ * g₂⁻¹) = (1 : G ⧸ H) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h12, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp this
    refine Quotient.sound ⟨⟨g₁ * g₂⁻¹, hmem⟩, ?_⟩
    rw [hPG.2.2.1, ← mul_assoc, inv_mul_cancel, one_mul]
  have hwd : ∀ p₁ p₂ : {p : EG × EQ // qD p ∈ W}, qD p₁.1 = qD p₂.1 →
      ((θ ⟨p₁.1.2, p₁.2⟩).1, qH (actG p₁.1.1 (Quotient.out (θ ⟨p₁.1.2, p₁.2⟩).2)⁻¹)) =
      ((θ ⟨p₂.1.2, p₂.2⟩).1, qH (actG p₂.1.1 (Quotient.out (θ ⟨p₂.1.2, p₂.2⟩).2)⁻¹)) := by
    intro p₁ p₂ h12
    obtain ⟨g, hg⟩ := Quotient.exact h12
    have h1 : actG p₁.1.1 g = p₂.1.1 := congrArg Prod.fst hg
    have h2 : actQ p₁.1.2 (QuotientGroup.mk g) = p₂.1.2 := congrArg Prod.snd hg
    have hsub : (⟨p₂.1.2, p₂.2⟩ : {x : EQ // pQ x ∈ V}) =
        ⟨actQ p₁.1.2 (QuotientGroup.mk g), by rw [h2]; exact p₂.2⟩ := Subtype.ext h2.symm
    apply Prod.ext
    · rw [hsub, hθ_eq ⟨p₁.1.2, p₁.2⟩ (QuotientGroup.mk g)]
    · let g₁ : G := Quotient.out (θ ⟨p₁.1.2, p₁.2⟩).2
      let g₂ : G := Quotient.out (θ ⟨p₂.1.2, p₂.2⟩).2
      have hg₁ : QuotientGroup.mk g₁ = (θ ⟨p₁.1.2, p₁.2⟩).2 := Quotient.out_eq _
      have hg₂ : QuotientGroup.mk g₂ = (θ ⟨p₂.1.2, p₂.2⟩).2 := Quotient.out_eq _
      have hθ2 : (θ ⟨p₂.1.2, p₂.2⟩).2 = (θ ⟨p₁.1.2, p₁.2⟩).2 * QuotientGroup.mk g := by
        rw [hsub, hθ_eq ⟨p₁.1.2, p₁.2⟩ (QuotientGroup.mk g)]
      have hmem : g₁ * g * g₂⁻¹ ∈ H := by
        have : QuotientGroup.mk (g₁ * g * g₂⁻¹) = (1 : G ⧸ H) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            hg₁, hg₂, ← hθ2, mul_inv_cancel]
        exact (QuotientGroup.eq_one_iff _).mp this
      refine Quotient.sound ⟨⟨g₁ * g * g₂⁻¹, hmem⟩, ?_⟩
      change actG (actG p₁.1.1 g₁⁻¹) (g₁ * g * g₂⁻¹) = actG p₂.1.1 g₂⁻¹
      rw [← h1, hPG.2.2.1, hPG.2.2.1, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  let toF : {z // z ∈ W} → {v : BQ // v ∈ V} × Quotient (subOrbitSetoid hPG H) := fun z =>
    let p := Classical.choose (hqW_surj z)
    ((θ ⟨p.1.2, p.2⟩).1, qH (actG p.1.1 (Quotient.out (θ ⟨p.1.2, p.2⟩).2)⁻¹))
  have htoF_eq : ∀ p : {p : EG × EQ // qD p ∈ W},
      toF ⟨qD p.1, p.2⟩ =
        ((θ ⟨p.1.2, p.2⟩).1, qH (actG p.1.1 (Quotient.out (θ ⟨p.1.2, p.2⟩).2)⁻¹)) := by
    intro p
    exact hwd (Classical.choose (hqW_surj ⟨qD p.1, p.2⟩)) p
      (congrArg Subtype.val (Classical.choose_spec (hqW_surj ⟨qD p.1, p.2⟩)))
  have htoF_cont : Continuous toF := by
    refine continuous_of_isOpenMap_surj hqW_open hqW_surj ?_
    have hcomp : toF ∘ (fun p : {p : EG × EQ // qD p ∈ W} => (⟨qD p.1, p.2⟩ : {z // z ∈ W})) =
        fun p => ((θ ⟨p.1.2, p.2⟩).1, qH (actG p.1.1 (Quotient.out (θ ⟨p.1.2, p.2⟩).2)⁻¹)) :=
      funext htoF_eq
    rw [hcomp, continuous_iff_continuousAt]
    intro p₀
    obtain ⟨U', hU'_open, hp₀U', ψ, hψ_proj, _⟩ := hH.2.2.2.2.2 (θ ⟨p₀.1.2, p₀.2⟩).2
    let θp : {p : EG × EQ // qD p ∈ W} → {v : BQ // v ∈ V} × (G ⧸ H) :=
      fun p => θ ⟨p.1.2, p.2⟩
    have hθp_cont : Continuous θp :=
      θ.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    let N : Set {p : EG × EQ // qD p ∈ W} := (fun p => (θp p).2) ⁻¹' U'
    have hN_open : IsOpen N := hU'_open.preimage (continuous_snd.comp hθp_cont)
    have hp₀N : p₀ ∈ N := hp₀U'
    let locF : {p : {p : EG × EQ // qD p ∈ W} // p ∈ N} →
        {v : BQ // v ∈ V} × Quotient (subOrbitSetoid hPG H) := fun p =>
      ((θp p.1).1, qH (actG p.1.1.1 (ψ.symm (⟨(θp p.1).2, p.2⟩, 1)).1⁻¹))
    have hlocF_cont : Continuous locF := by
      refine (continuous_fst.comp (hθp_cont.comp continuous_subtype_val)).prodMk ?_
      refine continuous_quotient_mk'.comp
        (hPG.1.comp (f := fun p : {p // p ∈ N} =>
          (p.1.1.1, (ψ.symm (⟨(θp p.1).2, p.2⟩, 1)).1⁻¹)) ?_)
      refine (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk ?_
      refine Continuous.inv ?_
      exact continuous_subtype_val.comp (ψ.symm.continuous.comp
        (((continuous_snd.comp (hθp_cont.comp continuous_subtype_val)).subtype_mk _).prodMk
          continuous_const))
    have hloc_eq : ∀ (p : {p : EG × EQ // qD p ∈ W}) (hpN : p ∈ N),
        ((θp p).1, qH (actG p.1.1 (Quotient.out (θp p).2)⁻¹)) = locF ⟨p, hpN⟩ := by
      intro p hpN
      refine Prod.ext rfl ?_
      refine hquot_same p.1.1 _ _ ?_
      have hq : (QuotientGroup.mk (Quotient.out (θp p).2) : G ⧸ H) = (θp p).2 := Quotient.out_eq _
      rw [hq]
      have h1 := hψ_proj (ψ.symm (⟨(θp p).2, hpN⟩, 1))
      rw [ψ.apply_symm_apply] at h1
      exact h1
    have hcontOn : ContinuousOn
        (fun p : {p : EG × EQ // qD p ∈ W} =>
          ((θp p).1, qH (actG p.1.1 (Quotient.out (θp p).2)⁻¹))) N := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hrestr : N.domRestrict (fun p : {p : EG × EQ // qD p ∈ W} =>
          ((θp p).1, qH (actG p.1.1 (Quotient.out (θp p).2)⁻¹))) = locF := by
        funext ⟨p, hpN⟩
        exact hloc_eq p hpN
      rw [hrestr]
      exact hlocF_cont
    exact hcontOn.continuousAt (hN_open.mem_nhds hp₀N)
  have hinv_wd : ∀ (v : {v : BQ // v ∈ V}) (e₁ e₂ : EG),
      (subOrbitSetoid hPG H).r e₁ e₂ →
      (⟨qD (e₁, (θ.symm (v, 1)).1), (θ.symm (v, 1)).2⟩ : {z // z ∈ W}) =
      ⟨qD (e₂, (θ.symm (v, 1)).1), (θ.symm (v, 1)).2⟩ := by
    intro v e₁ e₂ ⟨h, hh⟩
    apply Subtype.ext
    refine Quotient.sound ⟨(h : G), Prod.ext hh ?_⟩
    change actQ (θ.symm (v, 1)).1 (QuotientGroup.mk (h : G)) = (θ.symm (v, 1)).1
    rw [(QuotientGroup.eq_one_iff (h : G)).mpr h.2, hPQ.2.1]
  let invF : {v : BQ // v ∈ V} × Quotient (subOrbitSetoid hPG H) → {z // z ∈ W} := fun q =>
    Quotient.lift (fun e => (⟨qD (e, (θ.symm (q.1, 1)).1), (θ.symm (q.1, 1)).2⟩ : {z // z ∈ W}))
      (hinv_wd q.1) q.2
  have hinvF_cont : Continuous invF := by
    refine continuous_of_isOpenMap_surj (IsOpenMap.id.prodMap hqH_open)
      (Function.surjective_id.prodMap Quotient.exists_rep) ?_
    have hcomp : invF ∘ Prod.map id qH =
        fun p : {v : BQ // v ∈ V} × EG =>
          (⟨qD (p.2, (θ.symm (p.1, 1)).1), (θ.symm (p.1, 1)).2⟩ : {z // z ∈ W}) := by
      funext ⟨v, e⟩; rfl
    rw [hcomp]
    exact (continuous_quotient_mk'.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp
        (θ.symm.continuous.comp (continuous_fst.prodMk continuous_const))))).subtype_mk _
  refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun z => by
        obtain ⟨p, rfl⟩ := hqW_surj z
        apply Subtype.ext
        change (invF (toF ⟨qD p.1, p.2⟩)).1 = qD p.1
        rw [htoF_eq p]
        change qD (actG p.1.1 (Quotient.out (θ ⟨p.1.2, p.2⟩).2)⁻¹,
          (θ.symm ((θ ⟨p.1.2, p.2⟩).1, 1)).1) = qD p.1
        let g₁ : G := Quotient.out (θ ⟨p.1.2, p.2⟩).2
        have hg₁ : QuotientGroup.mk g₁ = (θ ⟨p.1.2, p.2⟩).2 := Quotient.out_eq _
        refine Quotient.sound ⟨g₁, Prod.ext ?_ ?_⟩
        · change actG (actG p.1.1 g₁⁻¹) g₁ = p.1.1
          rw [hPG.2.2.1, inv_mul_cancel, hPG.2.1]
        · change actQ (θ.symm ((θ ⟨p.1.2, p.2⟩).1, 1)).1 (QuotientGroup.mk g₁) = p.1.2
          have hsym := principal_equiv_symm hPQ θ hθ_eq (θ ⟨p.1.2, p.2⟩).1 1 (QuotientGroup.mk g₁)
          rw [one_mul, hg₁, Prod.mk.eta, θ.symm_apply_apply] at hsym
          rw [hg₁]
          exact hsym.symm
      right_inv := fun ⟨v, y⟩ => by
        obtain ⟨e, rfl⟩ := Quotient.exists_rep y
        change toF ⟨qD (e, (θ.symm (v, 1)).1), (θ.symm (v, 1)).2⟩ = (v, qH e)
        rw [htoF_eq ⟨(e, (θ.symm (v, 1)).1), (θ.symm (v, 1)).2⟩]
        dsimp only
        rw [θ.apply_symm_apply]
        dsimp only
        refine Prod.ext rfl ?_
        have h1 : (QuotientGroup.mk (Quotient.out (1 : G ⧸ H)) : G ⧸ H) = QuotientGroup.mk (1 : G) := by
          have hq : (QuotientGroup.mk (Quotient.out (1 : G ⧸ H)) : G ⧸ H) = 1 := Quotient.out_eq _
          rw [hq, QuotientGroup.mk_one]
        rw [hquot_same e (Quotient.out (1 : G ⧸ H)) 1 h1, inv_one, hPG.2.1]
      continuous_toFun := htoF_cont
      continuous_invFun := hinvF_cont }, ?_, fun _ _ => rfl⟩
  intro z
  obtain ⟨p, rfl⟩ := hqW_surj z
  change (toF ⟨qD p.1, p.2⟩).1.1 = pQ p.1.2
  rw [htoF_eq p]
  exact hθ_proj ⟨p.1.2, p.2⟩

private theorem part3 {G EG BG EQ BQ : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
    (actG : EG → G → EG) (pG : EG → BG)
    (actQ : EQ → (G ⧸ H) → EQ) (pQ : EQ → BQ)
    (hH : IsPrincipalBundle (fun (g : G) (h : H) => g * (h : G)) (QuotientGroup.mk : G → G ⧸ H))
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ) :
    IsFiberBundle (F := Quotient (subOrbitSetoid hPG H)) (mapBProj hPG hPQ) := by
  refine ⟨(hPQ.2.2.2.1.comp continuous_snd).quotient_lift _, ?_⟩
  intro b₀
  obtain ⟨V, hV_open, hb₀V, θ, hθ_proj, hθ_eq⟩ := hPQ.2.2.2.2.2 b₀
  obtain ⟨T, hT_fst, _⟩ := bProjTriv H hH hPG hPQ hV_open θ hθ_proj hθ_eq
  exact ⟨V, hV_open, hb₀V, T, hT_fst⟩

-- Part 4: Exactness and functoriality of BH → B'G → B(G ⧸ H)

private theorem part4 {G EG BG EQ BQ : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal]
    [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
    (actG : EG → G → EG) (pG : EG → BG)
    (actQ : EQ → (G ⧸ H) → EQ) (pQ : EQ → BQ) (x₀ : EQ)
    (hH : IsPrincipalBundle (fun (g : G) (h : H) => g * (h : G)) (QuotientGroup.mk : G → G ⧸ H))
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ) :
    Continuous (mapBIncl hPG hPQ x₀) ∧
    (∀ y, mapBProj hPG hPQ (mapBIncl hPG hPQ x₀ y) = pQ x₀) ∧
    (∀ e, projToBG hPG hPQ (mapBIncl hPG hPQ x₀ (Quotient.mk (subOrbitSetoid hPG H) e)) = pG e) ∧
    ∃ φ : Quotient (subOrbitSetoid hPG H) ≃ₜ
        {z : Quotient (diagOrbitSetoid hPG hPQ) // mapBProj hPG hPQ z = pQ x₀},
      ∀ y, (φ y).1 = mapBIncl hPG hPQ x₀ y := by
  have hBi_cont : Continuous (mapBIncl hPG hPQ x₀) :=
    (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).quotient_lift _
  have hcomp_b : ∀ y, mapBProj hPG hPQ (mapBIncl hPG hPQ x₀ y) = pQ x₀ :=
    fun y => Quotient.inductionOn y fun _ => rfl
  refine ⟨hBi_cont, hcomp_b, fun _ => rfl, ?_⟩
  obtain ⟨V, hV_open, hx₀V, θ, hθ_proj, hθ_eq⟩ := hPQ.2.2.2.2.2 (pQ x₀)
  obtain ⟨T, hT_fst, hT_symm⟩ := bProjTriv H hH hPG hPQ hV_open θ hθ_proj hθ_eq
  let g₀ : G := Quotient.out (θ ⟨x₀, hx₀V⟩).2
  let qH : EG → Quotient (subOrbitSetoid hPG H) := Quotient.mk (subOrbitSetoid hPG H)
  let qD : EG × EQ → Quotient (diagOrbitSetoid hPG hPQ) := Quotient.mk (diagOrbitSetoid hPG hPQ)
  let rightMul : Quotient (subOrbitSetoid hPG H) → Quotient (subOrbitSetoid hPG H) :=
    Quotient.lift (fun e => qH (actG e g₀)) <| by
      intro e₁ e₂ ⟨h, hh⟩
      have hconj : g₀⁻¹ * (h : G) * g₀ ∈ H := by
        have h1 : (QuotientGroup.mk (g₀⁻¹ * (h : G) * g₀) : G ⧸ H) = 1 := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one, inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      refine Quotient.sound ⟨⟨g₀⁻¹ * (h : G) * g₀, hconj⟩, ?_⟩
      rw [← hh, hPG.2.2.1, hPG.2.2.1, ← mul_assoc, ← mul_assoc g₀ g₀⁻¹, mul_inv_cancel, one_mul]
  have hrm_cont : Continuous rightMul :=
    (continuous_quotient_mk'.comp (hPG.1.comp (continuous_id.prodMk continuous_const))).quotient_lift _
  have hT_incl : ∀ e : EG,
      T ⟨qD (e, x₀), hx₀V⟩ = (⟨pQ x₀, hx₀V⟩, qH (actG e g₀⁻¹)) := by
    intro e
    apply T.symm.injective
    rw [T.symm_apply_apply]
    apply Subtype.ext
    rw [hT_symm ⟨pQ x₀, hx₀V⟩ (actG e g₀⁻¹)]
    refine Quotient.sound ⟨g₀⁻¹, Prod.ext rfl ?_⟩
    change actQ x₀ (QuotientGroup.mk g₀⁻¹) = (θ.symm (⟨pQ x₀, hx₀V⟩, 1)).1
    have hg₀ : QuotientGroup.mk g₀ = (θ ⟨x₀, hx₀V⟩).2 := Quotient.out_eq _
    have hsym := principal_equiv_symm hPQ θ hθ_eq (θ ⟨x₀, hx₀V⟩).1 (θ ⟨x₀, hx₀V⟩).2 (QuotientGroup.mk g₀⁻¹)
    rw [QuotientGroup.mk_inv, hg₀, mul_inv_cancel, Prod.mk.eta, θ.symm_apply_apply] at hsym
    have hθ1 : (θ ⟨x₀, hx₀V⟩).1 = ⟨pQ x₀, hx₀V⟩ := Subtype.ext (hθ_proj ⟨x₀, hx₀V⟩)
    rw [hθ1] at hsym
    rw [QuotientGroup.mk_inv, hg₀]
    exact hsym.symm
  let toF : Quotient (subOrbitSetoid hPG H) →
      {z : Quotient (diagOrbitSetoid hPG hPQ) // mapBProj hPG hPQ z = pQ x₀} :=
    fun y => ⟨mapBIncl hPG hPQ x₀ y, hcomp_b y⟩
  let invF : {z : Quotient (diagOrbitSetoid hPG hPQ) // mapBProj hPG hPQ z = pQ x₀} →
      Quotient (subOrbitSetoid hPG H) :=
    fun z => rightMul (T ⟨z.1, z.2.symm ▸ hx₀V⟩).2
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun y => Quotient.inductionOn y fun e => by
      change rightMul (T ⟨qD (e, x₀), hx₀V⟩).2 = qH e
      rw [hT_incl e]
      change qH (actG (actG e g₀⁻¹) g₀) = qH e
      rw [hPG.2.2.1, inv_mul_cancel, hPG.2.1]
    right_inv := fun ⟨z, hz⟩ => by
      apply Subtype.ext
      obtain ⟨e, he⟩ := Quotient.exists_rep (T ⟨z, hz.symm ▸ hx₀V⟩).2
      have hT_z : T ⟨z, hz.symm ▸ hx₀V⟩ = (⟨pQ x₀, hx₀V⟩, qH e) := by
        apply Prod.ext
        · apply Subtype.ext
          rw [hT_fst, hz]
        · exact he.symm
      have hT_e : T ⟨qD (actG e g₀, x₀), hx₀V⟩ = (⟨pQ x₀, hx₀V⟩, qH e) := by
        rw [hT_incl (actG e g₀), hPG.2.2.1, mul_inv_cancel, hPG.2.1]
      have hsame : (⟨qD (actG e g₀, x₀), hx₀V⟩ :
          {w : Quotient (diagOrbitSetoid hPG hPQ) // mapBProj hPG hPQ w ∈ V}) =
          ⟨z, hz.symm ▸ hx₀V⟩ :=
        T.injective (hT_e.trans hT_z.symm)
      change mapBIncl hPG hPQ x₀ (rightMul (T ⟨z, hz.symm ▸ hx₀V⟩).2) = z
      rw [hT_z]
      exact congrArg Subtype.val hsame
    continuous_toFun := hBi_cont.subtype_mk _
    continuous_invFun := hrm_cont.comp (continuous_snd.comp
      (T.continuous.comp (continuous_subtype_val.subtype_mk _))) },
    fun _ => rfl⟩

end OMA.P_mo_247557

theorem OMA.solution : type_of% @OMA.S_mo_247557.main := by
  intro G EG BG EQ BQ _ _ _ H _ _ _ _ _ actG pG actQ pQ x₀ hH hEG hPG hEQ hPQ
  exact
    ⟨OMA.P_mo_247557.part1 H actG pG hH hEG hPG,
     OMA.P_mo_247557.part2 H actG pG actQ pQ hEG hPG hEQ hPQ,
     OMA.P_mo_247557.part3 H actG pG actQ pQ hH hPG hPQ,
     OMA.P_mo_247557.part4 H actG pG actQ pQ x₀ hH hPG hPQ⟩
