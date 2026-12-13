import OMAStatements.S_mo_358878

open OMA.S_mo_358878

private lemma natIso_comp {Obj : Type} {Hom : Obj → Obj → Type}
    {X Y Z : Obj → Type}
    {mapX : ∀ A B : Obj, Hom A B → X B → X A}
    {mapY : ∀ A B : Obj, Hom A B → Y B → Y A}
    {mapZ : ∀ A B : Obj, Hom A B → Z B → Z A}
    {η₁ : ∀ T : Obj, X T → Y T} {η₂ : ∀ T : Obj, Y T → Z T}
    (h₁ : IsNatIso mapX mapY η₁) (h₂ : IsNatIso mapY mapZ η₂) :
    IsNatIso mapX mapZ (fun T x => η₂ T (η₁ T x)) := by
  rcases h₁ with ⟨hη₁, θ₁, hθ₁, hθ₁η₁, hη₁θ₁⟩
  rcases h₂ with ⟨hη₂, θ₂, hθ₂, hθ₂η₂, hη₂θ₂⟩
  refine ⟨?_, fun T z => θ₁ T (θ₂ T z), ?_, ?_, ?_⟩
  · intro A B f x
    dsimp only
    rw [hη₁ A B f x, hη₂ A B f (η₁ B x)]
  · intro A B f z
    dsimp only
    rw [hθ₂ A B f z, hθ₁ A B f (θ₂ B z)]
  · intro T x
    dsimp only
    rw [hθ₂η₂ T (η₁ T x), hθ₁η₁ T x]
  · intro T z
    dsimp only
    rw [hη₁θ₁ T (θ₂ T z), hη₂θ₂ T z]

private def castRight {Y : Type} {Iso : Y → Y → Type} {u v : Y}
    (h : u = v) (α : Iso u u) : Iso u v :=
  Eq.rec (motive := fun w _ => Iso u w) α h

private lemma discrete_cast_eq {Y : Type} {Iso : Y → Y → Type}
    (idIso : ∀ u : Y, Iso u u)
    (hunique : ∀ u : Y, ∀ α : Iso u u, α = idIso u)
    {u v : Y} (h : u = v) (α : Iso u v) : castRight h (idIso u) = α := by
  cases h
  exact (hunique u α).symm

theorem OMA.solution : type_of% @OMA.S_mo_358878.main := by
  intro Obj Hom cid ccomp X Y Z mapX mapY mapZ hCat hX hY hZ
  rcases hCat with ⟨hcat_id_l, hcat_id_r, hcat_assoc⟩
  rcases hX with ⟨_, hX_comp⟩
  rcases hY with ⟨_, hY_comp⟩
  rcases hZ with ⟨_, hZ_comp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (1) Yoneda correspondence
  · intro F hF S G hG
    have hG_eq : ∀ T : Obj, ∀ f : Hom T S, G T f = mapY T S f (G S (cid S)) := by
      intro T f
      have h := hG T S f (cid S)
      dsimp only at h
      rw [hcat_id_l T S f] at h
      exact h
    have hy : IsNatTrans (fun A B f g => ccomp A B S g f) mapY
        (fun T f => mapY T S f (G S (cid S))) := by
      intro A B f g
      exact hY_comp A B S g f (G S (cid S))
    refine ⟨hG_eq, hy,
      fun T p => ⟨p.1, p.2.trans (hG_eq T p.1.2)⟩,
      ?_, fun T q => ⟨q.1, q.2.trans (hG_eq T q.1.2).symm⟩, ?_, ?_, ?_⟩
    · intro A B f p
      exact Subtype.ext rfl
    · intro A B f q
      exact Subtype.ext rfl
    · intro T p
      exact Subtype.ext rfl
    · intro T q
      exact Subtype.ext rfl
  -- (2) Identity morphism is representable
  · intro hid S x hx
    refine ⟨S, fun _ p => p.1.2, ?_, fun T f => ⟨(mapX T S f x, f), rfl⟩, ?_, ?_, ?_⟩
    · intro A B f p
      rfl
    · intro A B f g
      apply Subtype.ext
      exact Prod.ext (hX_comp A B S g f x) rfl
    · intro T p
      apply Subtype.ext
      exact Prod.ext p.2.symm rfl
    · intro T f
      rfl
  -- (3) Base change stability of representable morphisms
  · intro F hF H hH hπ hRepF S z hz
    have hy : IsNatTrans (fun A B f g => ccomp A B S g f) mapY
        (fun T f => mapY T S f (H S z)) := by
      intro A B f g
      exact hY_comp A B S g f (H S z)
    rcases hRepF S (H S z) hy with ⟨U, ηF, hηF⟩
    let toP : ∀ T : Obj,
        FibProd (FibProd X Y Z F H) Z (fun U => Hom U S) (fun _ p => p.1.2)
          (fun U f => mapZ U S f z) T →
        FibProd X Y (fun U => Hom U S) F (fun U f => mapY U S f (H S z)) T :=
      fun T p => ⟨(p.1.1.1.1, p.1.2), by
        dsimp only; rw [p.1.1.2, ← hH T S p.1.2 z]; exact congrArg (H T) p.2⟩
    let ofP : ∀ T : Obj,
        FibProd X Y (fun U => Hom U S) F (fun U f => mapY U S f (H S z)) T →
        FibProd (FibProd X Y Z F H) Z (fun U => Hom U S) (fun _ p => p.1.2)
          (fun U f => mapZ U S f z) T :=
      fun T q => ⟨(⟨(q.1.1, mapZ T S q.1.2 z), by
        rw [q.2, hH T S q.1.2 z]⟩, q.1.2), rfl⟩
    have hP_iso : IsNatIso
        (fibProdMap (fibProdMap mapX mapY mapZ F H hF hH) mapZ
          (fun A B f g => ccomp A B S g f) (fun _ p => p.1.2)
          (fun U f => mapZ U S f z) hπ hz)
        (fibProdMap mapX mapY (fun A B f g => ccomp A B S g f) F
          (fun U f => mapY U S f (H S z)) hF hy)
        toP := by
      refine ⟨?_, ofP, ?_, ?_, ?_⟩
      · intro A B f p
        exact Subtype.ext rfl
      · intro A B f q
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact Prod.ext rfl (hZ_comp A B S q.1.2 f z)
        · rfl
      · intro T p
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact Prod.ext rfl p.2.symm
        · rfl
      · intro T q
        exact Subtype.ext rfl
    exact ⟨U, fun T p => ηF T (toP T p), natIso_comp hP_iso hηF⟩
  -- (4) Composition stability of representable morphisms
  · intro F hF G hG hGF hRepF hRepG S z hz
    rcases hRepG S z hz with ⟨U, ηG, hηG_nat, θG, hθG_nat, hθGηG, hηGθG⟩
    let pU := θG U (cid U)
    let yU : Y U := pU.1.1
    let uS : Hom U S := pU.1.2
    have hθG_eq : ∀ (T : Obj) (g : Hom T U),
        θG T g = fibProdMap mapY mapZ (fun A B f k => ccomp A B S k f) G
          (fun W f => mapZ W S f z) hG hz T U g pU := by
      intro T g
      have h := hθG_nat T U g (cid U)
      dsimp only at h
      rw [hcat_id_l T U g] at h
      exact h
    have hyU : IsNatTrans (fun A B f g => ccomp A B U g f) mapY
        (fun T g => mapY T U g yU) := by
      intro A B f g
      exact hY_comp A B U g f yU
    rcases hRepF U yU hyU with ⟨V, ηF, hηF⟩
    let toP : ∀ T : Obj,
        FibProd X Z (fun W => Hom W S) (fun W x => G W (F W x))
          (fun W f => mapZ W S f z) T →
        FibProd X Y (fun W => Hom W U) F (fun W g => mapY W U g yU) T :=
      fun T p =>
        let q : FibProd Y Z (fun W => Hom W S) G (fun W f => mapZ W S f z) T :=
          ⟨(F T p.1.1, p.1.2), p.2⟩
        let g : Hom T U := ηG T q
        have hq : θG T g = q := hθGηG T q
        have hFx : F T p.1.1 = mapY T U g yU := by
          have h1 : q.1.1 = (θG T g).1.1 := congrArg (fun r => r.1.1) hq.symm
          rw [hθG_eq T g] at h1
          exact h1
        ⟨(p.1.1, g), hFx⟩
    let ofP : ∀ T : Obj,
        FibProd X Y (fun W => Hom W U) F (fun W g => mapY W U g yU) T →
        FibProd X Z (fun W => Hom W S) (fun W x => G W (F W x))
          (fun W f => mapZ W S f z) T :=
      fun T r =>
        ⟨(r.1.1, ccomp T U S uS r.1.2), by
          dsimp only; rw [r.2]; dsimp only; rw [hG T U r.1.2 yU, pU.2, ← hZ_comp T U S uS r.1.2 z]⟩
    have hP_iso : IsNatIso
        (fibProdMap mapX mapZ (fun A B f k => ccomp A B S k f)
          (fun W x => G W (F W x)) (fun W f => mapZ W S f z) hGF hz)
        (fibProdMap mapX mapY (fun A B f k => ccomp A B U k f) F
          (fun W g => mapY W U g yU) hF hyU)
        toP := by
      refine ⟨?_, ofP, ?_, ?_, ?_⟩
      · intro A B f p
        apply Subtype.ext
        apply Prod.ext
        · rfl
        have hq : (⟨(F A (mapX A B f p.1.1), ccomp A B S p.1.2 f), by
            dsimp only; rw [hF A B f p.1.1, hG A B f (F B p.1.1), hZ_comp A B S p.1.2 f z]; exact congrArg (mapZ A B f) p.2⟩ :
            FibProd Y Z (fun W => Hom W S) G (fun W k => mapZ W S k z) A) =
          fibProdMap mapY mapZ (fun A B f k => ccomp A B S k f) G
            (fun W k => mapZ W S k z) hG hz A B f ⟨(F B p.1.1, p.1.2), p.2⟩ := by
          apply Subtype.ext
          exact Prod.ext (hF A B f p.1.1) rfl
        change ηG A ⟨(F A (mapX A B f p.1.1), ccomp A B S p.1.2 f), _⟩ =
          ccomp A B U (ηG B ⟨(F B p.1.1, p.1.2), p.2⟩) f
        rw [hq, hηG_nat A B f ⟨(F B p.1.1, p.1.2), p.2⟩]
      · intro A B f r
        apply Subtype.ext
        exact Prod.ext rfl (hcat_assoc A B U S uS r.1.2 f)
      · intro T p
        apply Subtype.ext
        apply Prod.ext
        · rfl
        let q : FibProd Y Z (fun W => Hom W S) G (fun W f => mapZ W S f z) T :=
          ⟨(F T p.1.1, p.1.2), p.2⟩
        have hq : θG T (ηG T q) = q := hθGηG T q
        have h2 : (θG T (ηG T q)).1.2 = p.1.2 := congrArg (fun r => r.1.2) hq
        rw [hθG_eq T (ηG T q)] at h2
        exact h2
      · intro T r
        apply Subtype.ext
        apply Prod.ext
        · rfl
        have hq : (⟨(F T r.1.1, ccomp T U S uS r.1.2), by
            dsimp only; rw [r.2]; dsimp only; rw [hG T U r.1.2 yU, pU.2, ← hZ_comp T U S uS r.1.2 z]⟩ :
            FibProd Y Z (fun W => Hom W S) G (fun W k => mapZ W S k z) T) =
          θG T r.1.2 := by
          rw [hθG_eq T r.1.2]
          apply Subtype.ext
          exact Prod.ext r.2 rfl
        change ηG T ⟨(F T r.1.1, ccomp T U S uS r.1.2), _⟩ = r.1.2
        rw [hq, hηGθG T r.1.2]
    exact ⟨V, fun T p => ηF T (toP T p), natIso_comp hP_iso hηF⟩
  -- (5) Discrete 2-fiber product reduction
  · intro F S y Iso idIso hiso_eq hunique T
    refine ⟨fun p => ⟨p.1, hiso_eq T _ _ p.2⟩,
      fun q => ⟨q.1, castRight q.2 (idIso T (F T q.1.1))⟩, ?_, ?_⟩
    · rintro ⟨p, α⟩
      dsimp only
      exact congrArg (Sigma.mk p)
        (discrete_cast_eq (idIso T) (hunique T) (hiso_eq T _ _ α) α)
    · intro q
      exact Subtype.ext rfl
