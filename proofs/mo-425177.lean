import OMAStatements.S_mo_425177

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_425177.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Left adjoint from arbitrary Serre functors (no Calabi-Yau assumption)
    intro k _ C D _ _ _ _ _ _ F G adj S_C S_D serreC serreD
      hC_left hC_right hD_left hD_right hD_add hD_smul hadj_add hadj_smul
    let L : C ⥤ D := S_C.functor ⋙ G ⋙ S_D.inverse
    let psi : ∀ (A : C) (Y : D),
        (Y ⟶ S_D.functor.obj (L.obj A)) ≃ₗ[k] (F.obj Y ⟶ S_C.functor.obj A) := fun A Y =>
      { toFun := fun h =>
          (adj.homEquiv Y (S_C.functor.obj A)).symm
            (h ≫ S_D.counitIso.hom.app (G.obj (S_C.functor.obj A)))
        map_add' := fun h₁ h₂ => by
          rw [hD_add, hadj_add]
        map_smul' := fun c h => by
          rw [hD_smul, hadj_smul]
          rfl
        invFun := fun w =>
          adj.homEquiv Y (S_C.functor.obj A) w ≫
            S_D.counitIso.inv.app (G.obj (S_C.functor.obj A))
        left_inv := fun h => by
          dsimp only
          rw [(adj.homEquiv Y (S_C.functor.obj A)).apply_symm_apply,
            Category.assoc, S_D.counitIso.hom_inv_id_app]
          exact Category.comp_id h
        right_inv := fun w => by
          dsimp only
          rw [Category.assoc, S_D.counitIso.inv_hom_id_app]
          dsimp only [Functor.id_obj]
          rw [Category.comp_id, (adj.homEquiv Y (S_C.functor.obj A)).symm_apply_apply] }
    let he : ∀ (A : C) (Y : D), (L.obj A ⟶ Y) ≃ (A ⟶ F.obj Y) := fun A Y =>
      { toFun := fun f =>
          (serreC A (F.obj Y)).symm ((serreD (L.obj A) Y f).comp (psi A Y).symm.toLinearMap)
        invFun := fun g =>
          (serreD (L.obj A) Y).symm ((serreC A (F.obj Y) g).comp (psi A Y).toLinearMap)
        left_inv := fun f => by
          apply (serreD (L.obj A) Y).injective
          rw [(serreD (L.obj A) Y).apply_symm_apply]
          ext h
          change serreC A (F.obj Y)
              ((serreC A (F.obj Y)).symm
                ((serreD (L.obj A) Y f).comp (psi A Y).symm.toLinearMap)) (psi A Y h) =
            serreD (L.obj A) Y f h
          rw [(serreC A (F.obj Y)).apply_symm_apply]
          change serreD (L.obj A) Y f ((psi A Y).symm (psi A Y h)) = serreD (L.obj A) Y f h
          rw [(psi A Y).symm_apply_apply]
        right_inv := fun g => by
          apply (serreC A (F.obj Y)).injective
          rw [(serreC A (F.obj Y)).apply_symm_apply]
          ext w
          change serreD (L.obj A) Y
              ((serreD (L.obj A) Y).symm
                ((serreC A (F.obj Y) g).comp (psi A Y).toLinearMap)) ((psi A Y).symm w) =
            serreC A (F.obj Y) g w
          rw [(serreD (L.obj A) Y).apply_symm_apply]
          change serreC A (F.obj Y) g (psi A Y ((psi A Y).symm w)) = serreC A (F.obj Y) g w
          rw [(psi A Y).apply_symm_apply] }
    refine ⟨Adjunction.mkOfHomEquiv
      { homEquiv := he
        homEquiv_naturality_left_symm := fun {A' A Y} a g => by
          apply (serreD (L.obj A') Y).injective
          ext h
          change serreD (L.obj A') Y
              ((serreD (L.obj A') Y).symm
                ((serreC A' (F.obj Y) (a ≫ g)).comp (psi A' Y).toLinearMap)) h =
            serreD (L.obj A') Y (L.map a ≫ (he A Y).symm g) h
          rw [(serreD (L.obj A') Y).apply_symm_apply, hD_left]
          change serreC A' (F.obj Y) (a ≫ g) (psi A' Y h) =
            serreD (L.obj A) Y
              ((serreD (L.obj A) Y).symm
                ((serreC A (F.obj Y) g).comp (psi A Y).toLinearMap))
              (h ≫ S_D.functor.map (L.map a))
          rw [(serreD (L.obj A) Y).apply_symm_apply, hC_left]
          change serreC A (F.obj Y) g (psi A' Y h ≫ S_C.functor.map a) =
            serreC A (F.obj Y) g (psi A Y (h ≫ S_D.functor.map (L.map a)))
          congr 1
          change (adj.homEquiv Y (S_C.functor.obj A')).symm
              (h ≫ S_D.counitIso.hom.app (G.obj (S_C.functor.obj A'))) ≫ S_C.functor.map a =
            (adj.homEquiv Y (S_C.functor.obj A)).symm
              ((h ≫ S_D.functor.map (S_D.inverse.map (G.map (S_C.functor.map a)))) ≫
                S_D.counitIso.hom.app (G.obj (S_C.functor.obj A)))
          have hnat := S_D.counitIso.hom.naturality (G.map (S_C.functor.map a))
          dsimp only [Functor.comp_map, Functor.id_map] at hnat
          rw [Category.assoc, hnat, ← Category.assoc, ← adj.homEquiv_naturality_right_symm]
        homEquiv_naturality_right := fun {A Y Y'} f y => by
          apply (serreC A (F.obj Y')).injective
          ext w
          change serreC A (F.obj Y')
              ((serreC A (F.obj Y')).symm
                ((serreD (L.obj A) Y' (f ≫ y)).comp (psi A Y').symm.toLinearMap)) w =
            serreC A (F.obj Y') (he A Y f ≫ F.map y) w
          rw [(serreC A (F.obj Y')).apply_symm_apply, hC_right]
          change serreD (L.obj A) Y' (f ≫ y) ((psi A Y').symm w) =
            serreC A (F.obj Y)
              ((serreC A (F.obj Y)).symm
                ((serreD (L.obj A) Y f).comp (psi A Y).symm.toLinearMap)) (F.map y ≫ w)
          rw [(serreC A (F.obj Y)).apply_symm_apply, hD_right]
          change serreD (L.obj A) Y f (y ≫ (psi A Y').symm w) =
            serreD (L.obj A) Y f ((psi A Y).symm (F.map y ≫ w))
          congr 1
          change y ≫ (adj.homEquiv Y' (S_C.functor.obj A) w ≫
              S_D.counitIso.inv.app (G.obj (S_C.functor.obj A))) =
            adj.homEquiv Y (S_C.functor.obj A) (F.map y ≫ w) ≫
              S_D.counitIso.inv.app (G.obj (S_C.functor.obj A))
          rw [adj.homEquiv_naturality_left, Category.assoc] }⟩
  · -- Part 2: Local regular codimension-1 closed immersion via Koszul duality
    intro R _ f hreg
    refine ⟨?_, ?_, ?_⟩
    · intro r₁ r₂ h
      have hsub : f * (r₁ - r₂) = 0 := by rw [mul_sub, h, sub_self]
      exact sub_eq_zero.mp (hreg (r₁ - r₂) hsub)
    · intro M _ _ d hd
      let sgn : ℤ → R := fun m => if m % 2 = 0 then 1 else -1
      have hsgn_succ : ∀ m : ℤ, sgn (m + 1) = - sgn m := by
        intro m
        dsimp only [sgn]
        by_cases h₁ : (m + 1) % 2 = 0 <;> by_cases h₂ : m % 2 = 0
        · omega
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · omega
      have hsgn_sq : ∀ m : ℤ, sgn m * sgn m = 1 := by
        intro m
        dsimp only [sgn]
        split_ifs <;> simp
      refine ⟨fun n =>
        { toFun := fun p => (p.1, (-sgn n) • p.2)
          map_add' := fun p q => by
            ext <;> simp [smul_add]
          map_smul' := fun r p => by
            ext
            · rfl
            · change (-sgn n) • (r • p.2) = r • ((-sgn n) • p.2)
              rw [smul_comm]
          invFun := fun p => (p.1, (-sgn n) • p.2)
          left_inv := fun p => by
            ext
            · rfl
            · change (-sgn n) • ((-sgn n) • p.2) = p.2
              rw [smul_smul, neg_mul_neg, hsgn_sq, one_smul]
          right_inv := fun p => by
            ext
            · rfl
            · change (-sgn n) • ((-sgn n) • p.2) = p.2
              rw [smul_smul, neg_mul_neg, hsgn_sq, one_smul] }, ?_⟩
      intro n x
      refine ⟨?_, ?_, ?_⟩
      · ext
        · change d (n + 1) (d n x.1 - sgn n • (f • x.2)) -
              sgn (n + 1) • (f • d (n + 1) x.2) = 0
          rw [map_sub, hd, zero_sub, map_smul, map_smul, hsgn_succ, neg_smul,
            sub_neg_eq_add, neg_add_cancel]
        · change d (n + 1 + 1) (d (n + 1) x.2) = 0
          exact hd (n + 1) x.2
      · ext
        · change d (n + 1) (d n x.1 + f • x.2) + f • (-d (n + 1) x.2) = 0
          rw [map_add, hd, zero_add, map_smul, smul_neg, add_neg_cancel]
        · change -d (n + 1 + 1) (-d (n + 1) x.2) = 0
          rw [map_neg, hd, neg_zero, neg_zero]
      · ext
        · change d n x.1 - sgn n • (f • x.2) = d n x.1 + f • ((-sgn n) • x.2)
          rw [smul_comm, neg_smul, smul_neg, sub_eq_add_neg]
        · change (-sgn (n + 1)) • d (n + 1) x.2 = -d (n + 1) ((-sgn n) • x.2)
          rw [hsgn_succ, neg_neg, map_smul, neg_smul, neg_neg]
    · intro M₀ N _ _ _ _ hN
      let K := LinearMap.ker (f • (LinearMap.id : M₀ →ₗ[R] M₀))
      refine ⟨
        { toFun := fun u =>
            { toFun := fun x => ⟨u x, by
                rw [LinearMap.mem_ker]
                change f • u x = 0
                rw [← map_smul, hN x, map_zero]⟩
              map_add' := fun x y => by ext; exact map_add u x y
              map_smul' := fun r x => by ext; exact map_smul u r x }
          map_add' := fun u v => by ext x; rfl
          map_smul' := fun r u => by ext x; rfl
          invFun := fun v => K.subtype.comp v
          left_inv := fun u => by ext x; rfl
          right_inv := fun v => by ext x; rfl }⟩
  · -- Part 3: Obstruction for non-regular closed immersion Spec(k) ↪ Spec(k[ε]/(ε²))
    intro k _ _
    have hfst_eps : TrivSqZeroExt.fst (DualNumber.eps (R := k)) = 0 :=
      DualNumber.fst_eps
    have hsnd_eps : TrivSqZeroExt.snd (DualNumber.eps (R := k)) = 1 :=
      DualNumber.snd_eps
    have hfstHom_eps : TrivSqZeroExt.fstHom k k k (DualNumber.eps (R := k)) = 0 :=
      hfst_eps
    have hmul_eps : ∀ x : DualNumber k, DualNumber.eps * x = TrivSqZeroExt.inr (TrivSqZeroExt.fst x) := by
      intro x
      ext
      · rw [TrivSqZeroExt.fst_mul, hfst_eps, zero_mul, TrivSqZeroExt.fst_inr]
      · rw [TrivSqZeroExt.snd_mul, hfst_eps, hsnd_eps, TrivSqZeroExt.snd_inr,
          zero_smul, zero_add, op_smul_eq_smul, smul_eq_mul, mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, DualNumber.eps_mul_eps⟩
      intro h
      have h1 : (1 : k) = 0 := by
        have hs := congrArg TrivSqZeroExt.snd h
        rw [hsnd_eps, TrivSqZeroExt.snd_zero] at hs
        exact hs
      exact one_ne_zero h1
    · intro x
      constructor
      · intro hx
        rw [hmul_eps] at hx
        have hfst : TrivSqZeroExt.fst x = 0 := by
          have hs := congrArg TrivSqZeroExt.snd hx
          simpa using hs
        refine ⟨TrivSqZeroExt.inl (TrivSqZeroExt.snd x), ?_⟩
        rw [hmul_eps]
        ext
        · simpa using hfst.symm
        · simp
      · rintro ⟨y, rfl⟩
        rw [← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
    · refine ⟨?_, ?_⟩
      · intro x
        constructor
        · intro hx
          have hfst : TrivSqZeroExt.fst x = 0 := by simpa using hx
          refine ⟨TrivSqZeroExt.inl (TrivSqZeroExt.snd x), ?_⟩
          rw [hmul_eps]
          ext
          · simpa using hfst.symm
          · simp
        · rintro ⟨y, rfl⟩
          rw [hmul_eps]
          simp
      · intro a
        exact ⟨TrivSqZeroExt.inl a, by simp⟩
    · refine ⟨1, ?_, ?_⟩
      · rw [hfstHom_eps, zero_mul]
      · rintro ⟨y, hy⟩
        rw [hfstHom_eps, zero_mul] at hy
        exact zero_ne_one hy
    · refine ⟨?_, ?_⟩
      · intro φ hφ x
        rw [hφ DualNumber.eps x, hfstHom_eps, zero_mul]
      · refine ⟨fun x => TrivSqZeroExt.fstHom k k k x, ?_, ?_⟩
        · intro r x
          exact map_mul (TrivSqZeroExt.fstHom k k k) r x
        · dsimp only
          rw [map_one]
          exact one_ne_zero
