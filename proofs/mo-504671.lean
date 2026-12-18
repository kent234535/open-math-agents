import OMAStatements.S_mo_504671

open OMA.S_mo_504671

universe u u₁ u₂ u₃

/-!
# Proof of MathOverflow 504671: The unstraightening of the unstraightening functor

All auxiliary definitions and lemmas are `private` and reachable from `OMA.solution`.
-/

private theorem reidx_heq {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    HEq (C.reidx hX hY f) f := by
  cases hX; cases hY; rfl

private theorem map_heq {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} (G : CatFunctor C D)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂} (hf : HEq f₁ f₂) :
    HEq (G.map f₁) (G.map f₂) := by
  cases hX; cases hY; cases eq_of_heq hf; rfl

private theorem comp_heq {C : SmallCat.{u}} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    {g₁ : C.Hom Y₁ Z₁} {g₂ : C.Hom Y₂ Z₂} {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂}
    (hg : HEq g₁ g₂) (hf : HEq f₁ f₂) :
    HEq (C.comp g₁ f₁) (C.comp g₂ f₂) := by
  cases hX; cases hY; cases hZ; cases eq_of_heq hg; cases eq_of_heq hf; rfl

private theorem sigma_heq {γ : Type u₁} {δ : γ → Type u₂}
    {a₁ a₂ : γ} {b₁ : δ a₁} {b₂ : δ a₂}
    (ha : a₁ = a₂) (hb : HEq b₁ b₂) :
    (⟨a₁, b₁⟩ : Sigma δ) = ⟨a₂, b₂⟩ := by
  cases ha; cases eq_of_heq hb; rfl

private theorem sigma_snd_heq {γ : Type u₁} {δ : γ → Type u₂}
    {p q : Sigma δ} (h : p = q) : HEq p.2 q.2 := by
  cases h; rfl

private theorem id_heq {C : SmallCat.{u}} {X Y : C.Obj} (h : X = Y) :
    HEq (C.id X) (C.id Y) := by
  cases h; rfl

private theorem functor_ext {C : SmallCat.{u₁}} {D : SmallCat.{u₂}}
    {F G : CatFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y : C.Obj} (f : C.Hom X Y), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F; cases G
  dsimp at hobj hmap
  subst hobj
  congr
  funext X Y f
  exact eq_of_heq (hmap f)

private theorem isIso_of_heq {C : SmallCat.{u}} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂}
    (hf : HEq f₁ f₂) (hiso : C.IsIso f₁) : C.IsIso f₂ := by
  cases hX; cases hY; cases eq_of_heq hf; exact hiso

private theorem isIso_id {C : SmallCat.{u}} (X : C.Obj) : C.IsIso (C.id X) :=
  ⟨C.id X, C.id_comp (C.id X), C.id_comp (C.id X)⟩

/-! ### Part 3: Composition of coCartesian fibrations and characterization in `∫_B F` -/

private theorem isCoCartesian_of_heq {E : SmallCat.{u₁}} {B : SmallCat.{u₂}}
    (p : CatFunctor E B) {x y₁ y₂ : E.Obj} (hy : y₁ = y₂)
    {f₁ : E.Hom x y₁} {f₂ : E.Hom x y₂} (hf : HEq f₁ f₂)
    (hc : IsCoCartesian p f₁) : IsCoCartesian p f₂ := by
  cases hy; cases eq_of_heq hf; exact hc

private theorem isCoCartesian_comp {E : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (p : CatFunctor E D) (q : CatFunctor D B)
    {x y : E.Obj} (f : E.Hom x y)
    (hp : IsCoCartesian p f) (hq : IsCoCartesian q (p.map f)) :
    IsCoCartesian (CatFunctor.comp q p) f := by
  intro z g w hw
  have hqLift := hq (p.obj z) (p.map g) w hw
  rcases hqLift.1 with ⟨k, hkf, hqk⟩
  have hpLift := hp z g k hkf
  rcases hpLift.1 with ⟨h, hhf, hph⟩
  refine ⟨⟨h, hhf, ?_⟩, ?_⟩
  · change q.map (p.map h) = w
    rw [hph, hqk]
  · intro h₁ h₂ hh₁ hp₁ hh₂ hp₂
    have hk₁ : p.map h₁ = k := by
      apply hqLift.2 (p.map h₁) k
      · rw [← p.map_comp, hh₁]
      · exact hp₁
      · exact hkf
      · exact hqk
    have hk₂ : p.map h₂ = k := by
      apply hqLift.2 (p.map h₂) k
      · rw [← p.map_comp, hh₂]
      · exact hp₂
      · exact hkf
      · exact hqk
    exact hpLift.2 h₁ h₂ hh₁ hk₁ hh₂ hk₂

private theorem isCoCartesianFibration_comp
    {E : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (p : CatFunctor E D) (q : CatFunctor D B)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (CatFunctor.comp q p) := by
  intro x b u
  rcases hq (p.obj x) b u with ⟨d, hd, v, hqv, hv_cocart⟩
  rcases hp x d v with ⟨y, hy, f, hpf, hf_cocart⟩
  refine ⟨y, ?_, f, ?_, ?_⟩
  · change q.obj (p.obj y) = b
    rw [hy, hd]
  · have h1 : HEq (p.map f) v := by
      have hre := reidx_heq (C := D) rfl hy (p.map f)
      rw [hpf] at hre
      exact HEq.symm hre
    have h2 : HEq (q.map (p.map f)) (q.map v) := map_heq q rfl hy h1
    have h3 : HEq (q.map v) u := by
      have hre := reidx_heq (C := B) rfl hd (q.map v)
      rw [hqv] at hre
      exact HEq.symm hre
    have h4 : HEq (B.reidx rfl (show q.obj (p.obj y) = b by rw [hy, hd]) (q.map (p.map f)))
        (q.map (p.map f)) := reidx_heq rfl _ _
    exact eq_of_heq (HEq.trans h4 (HEq.trans h2 h3))
  · apply isCoCartesian_comp p q f hf_cocart
    have h1 : HEq v (p.map f) := by
      have hre := reidx_heq (C := D) rfl hy (p.map f)
      rw [hpf] at hre
      exact hre
    exact isCoCartesian_of_heq q hy.symm h1 hv_cocart

private theorem grothendieck_isCoCartesian_of_isIso
    {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u}))
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q)
    (hiso : (F.obj q.1).IsIso α.2) :
    IsCoCartesian (Grothendieck.proj F) α := by
  cases p with
  | mk b x =>
    cases q with
    | mk b' y =>
      cases α with
      | mk u φ =>
        rcases hiso with ⟨φ_inv, hinvL, hinvR⟩
        intro r β v hv
        cases r with
        | mk b'' z =>
          cases β with
          | mk w ψ =>
            dsimp [Grothendieck.proj] at v hv
            -- Construct the lift h = ⟨v, ψ ∘ reidx ((F.map v).map φ_inv)⟩
            have hobj_eq : (F.map v).down.obj ((F.map u).down.obj x) = (F.map w).down.obj x := by
              rw [← hv, F.map_comp]; rfl
            let χ : (F.obj b'').Hom ((F.map v).down.obj y) z :=
              (F.obj b'').comp ψ ((F.obj b'').reidx rfl hobj_eq ((F.map v).down.map φ_inv))
            have hlift_comp : (Grothendieck F).comp ⟨v, χ⟩ ⟨u, φ⟩ = ⟨w, ψ⟩ := by
              refine sigma_heq hv ?_
              have hre1 : HEq
                  ((F.obj b'').reidx (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl
                    ((F.map v).down.map φ))
                  ((F.map v).down.map φ) := reidx_heq _ rfl _
              have hre2 : HEq
                  ((F.obj b'').reidx rfl hobj_eq ((F.map v).down.map φ_inv))
                  ((F.map v).down.map φ_inv) := reidx_heq rfl _ _
              have hmid :
                  (F.obj b'').comp
                    ((F.obj b'').reidx rfl hobj_eq ((F.map v).down.map φ_inv))
                    ((F.obj b'').reidx (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl
                      ((F.map v).down.map φ)) =
                  (F.obj b'').reidx
                    (congrArg (fun G => G.down.obj x) (congrArg F.map hv)).symm rfl
                    ((F.obj b'').id ((F.map w).down.obj x)) := by
                apply eq_of_heq
                have hc := comp_heq
                  (congrArg (fun G => G.down.obj x) (F.map_comp v u)) rfl hobj_eq.symm
                  hre2 hre1
                have hfc : (F.obj b'').comp ((F.map v).down.map φ_inv) ((F.map v).down.map φ) =
                    (F.obj b'').id ((F.map v).down.obj ((F.map u).down.obj x)) := by
                  rw [← (F.map v).down.map_comp, hinvL, (F.map v).down.map_id]
                have hid_heq : HEq ((F.obj b'').id ((F.map v).down.obj ((F.map u).down.obj x)))
                    ((F.obj b'').id ((F.map w).down.obj x)) := id_heq hobj_eq
                exact HEq.trans hc (HEq.trans (heq_of_eq hfc)
                  (HEq.trans hid_heq (HEq.symm (reidx_heq _ rfl _))))
              have hassoc := (F.obj b'').assoc ψ
                ((F.obj b'').reidx rfl hobj_eq ((F.map v).down.map φ_inv))
                ((F.obj b'').reidx (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl
                  ((F.map v).down.map φ))
              change HEq
                ((F.obj b'').comp
                  ((F.obj b'').comp ψ ((F.obj b'').reidx rfl hobj_eq ((F.map v).down.map φ_inv)))
                  ((F.obj b'').reidx (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl
                    ((F.map v).down.map φ)))
                ψ
              rw [hassoc, hmid]
              have hre3 := reidx_heq
                (congrArg (fun G => G.down.obj x) (congrArg F.map hv)).symm rfl
                ((F.obj b'').id ((F.map w).down.obj x))
              have hc2 := comp_heq
                (congrArg (fun G => G.down.obj x) (congrArg F.map hv)) rfl rfl
                (HEq.refl ψ) hre3
              exact HEq.trans hc2 (heq_of_eq ((F.obj b'').comp_id ψ))
            refine ⟨⟨⟨v, χ⟩, hlift_comp, rfl⟩, ?_⟩
            intro h₁ h₂ hh₁ hp₁ hh₂ hp₂
            cases h₁ with
            | mk v₁ χ₁ =>
              cases h₂ with
              | mk v₂ χ₂ =>
                dsimp [Grothendieck.proj] at hp₁ hp₂
                subst v₁; subst v₂
                apply congrArg (Sigma.mk v)
                -- Both χ₁ and χ₂ satisfy χ_i ∘ (F.map v).map φ = ψ (up to reidx)
                have hcomp_eq :
                    (F.obj b'').comp χ₁ ((F.map v).down.map φ) =
                    (F.obj b'').comp χ₂ ((F.map v).down.map φ) := by
                  have h12 := hh₁.trans hh₂.symm
                  have h12_snd : HEq
                      ((F.obj b'').comp χ₁
                        ((F.obj b'').reidx (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl
                          ((F.map v).down.map φ)))
                      ((F.obj b'').comp χ₂
                        ((F.obj b'').reidx (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl
                          ((F.map v).down.map φ))) := by
                    exact heq_of_eq (eq_of_heq (by
                      exact sigma_snd_heq h12))
                  have hre1 := reidx_heq
                    (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl
                    ((F.map v).down.map φ)
                  have hcL := comp_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)) rfl rfl
                    (HEq.refl χ₁) hre1
                  have hcR := comp_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)) rfl rfl
                    (HEq.refl χ₂) hre1
                  exact eq_of_heq (HEq.trans (HEq.symm hcL) (HEq.trans h12_snd hcR))
                have hcancel := congrArg (fun t => (F.obj b'').comp t ((F.map v).down.map φ_inv)) hcomp_eq
                rw [(F.obj b'').assoc, (F.obj b'').assoc, ← (F.map v).down.map_comp,
                    hinvR, (F.map v).down.map_id, (F.obj b'').comp_id, (F.obj b'').comp_id] at hcancel
                exact hcancel

private theorem grothendieck_isIso_of_isCoCartesian
    {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u}))
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q)
    (hc : IsCoCartesian (Grothendieck.proj F) α) :
    (F.obj q.1).IsIso α.2 := by
  cases p with
  | mk b x =>
    cases q with
    | mk b' y =>
      cases α with
      | mk u φ =>
        let z : (Grothendieck F).Obj := ⟨b', (F.map u).down.obj x⟩
        let g : (Grothendieck F).Hom ⟨b, x⟩ z := ⟨u, (F.obj b').id ((F.map u).down.obj x)⟩
        have hlift := hc z g (B.id b') (B.id_comp u)
        rcases hlift.1 with ⟨⟨v, ψ⟩, hcomp, hv⟩
        dsimp [Grothendieck.proj] at hv
        subst hv
        -- Transport ψ along (F.map (B.id b')).down = id to get φ_inv : y → (F.map u).down.obj x
        have hid_fun : (F.map (B.id b')).down = CatFunctor.id (F.obj b') :=
          congrArg ULift.down (F.map_id b')
        have hid_y : (F.map (B.id b')).down.obj y = y := congrArg (fun G => G.obj y) hid_fun
        let φ_inv : (F.obj b').Hom y ((F.map u).down.obj x) :=
          (F.obj b').reidx hid_y rfl ψ
        have hψ_heq : HEq ψ φ_inv := HEq.symm (reidx_heq hid_y rfl ψ)
        have hmap_id_φ : HEq ((F.map (B.id b')).down.map φ) φ := by
          generalize hG : (F.map (B.id b')).down = G
          rw [hG] at hid_fun
          cases hid_fun
          rfl
        -- Left inverse: φ_inv ∘ φ = id
        have hinvL : (F.obj b').comp φ_inv φ = (F.obj b').id ((F.map u).down.obj x) := by
          have hcomp_snd : HEq
              ((F.obj b').comp ψ
                ((F.obj b').reidx (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') u)).symm rfl
                  ((F.map (B.id b')).down.map φ)))
              ((F.obj b').id ((F.map u).down.obj x)) := by
            exact sigma_snd_heq hcomp
          have hre := reidx_heq
            (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') u)).symm rfl
            ((F.map (B.id b')).down.map φ)
          have harg := HEq.trans hre hmap_id_φ
          have hdom : (F.map (B.comp (B.id b') u)).down.obj x = (F.map u).down.obj x :=
            congrArg (fun G => G.down.obj x) (congrArg F.map (B.id_comp u))
          have hcEq := comp_heq hdom hid_y rfl hψ_heq harg
          exact eq_of_heq (HEq.trans (HEq.symm hcEq) hcomp_snd)
        -- Right inverse: φ ∘ φ_inv = id via uniqueness of lift for α itself
        have hinvR : (F.obj b').comp φ φ_inv = (F.obj b').id y := by
          let h₁ : (Grothendieck F).Hom ⟨b', y⟩ ⟨b', y⟩ :=
            ⟨B.id b', (F.obj b').reidx hid_y.symm rfl ((F.obj b').comp φ φ_inv)⟩
          let h₂ : (Grothendieck F).Hom ⟨b', y⟩ ⟨b', y⟩ := (Grothendieck F).id ⟨b', y⟩
          have huniq := (hc ⟨b', y⟩ ⟨u, φ⟩ (B.id b') (B.id_comp u)).2 h₁ h₂
          have hh₁ : (Grothendieck F).comp h₁ ⟨u, φ⟩ = ⟨u, φ⟩ := by
            refine sigma_heq (B.id_comp u) ?_
            have hre1 := reidx_heq hid_y.symm rfl ((F.obj b').comp φ φ_inv)
            have hre2 := reidx_heq
              (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') u)).symm rfl
              ((F.map (B.id b')).down.map φ)
            have hdom : (F.map (B.comp (B.id b') u)).down.obj x = (F.map u).down.obj x :=
              congrArg (fun G => G.down.obj x) (congrArg F.map (B.id_comp u))
            have hc1 := comp_heq hdom hid_y rfl hre1 (HEq.trans hre2 hmap_id_φ)
            have hcalc : (F.obj b').comp ((F.obj b').comp φ φ_inv) φ = φ := by
              rw [(F.obj b').assoc, hinvL, (F.obj b').comp_id]
            exact HEq.trans hc1 (heq_of_eq hcalc)
          have hh₂ : (Grothendieck F).comp h₂ ⟨u, φ⟩ = ⟨u, φ⟩ :=
            (Grothendieck F).id_comp ⟨u, φ⟩
          have heq12 : h₁ = h₂ := huniq hh₁ rfl hh₂ rfl
          have hsnd : HEq
              ((F.obj b').reidx hid_y.symm rfl ((F.obj b').comp φ φ_inv))
              ((F.obj b').reidx (congrArg (fun G => G.down.obj y) (F.map_id b')).symm rfl
                ((F.obj b').id y)) := by
            exact sigma_snd_heq heq12
          exact eq_of_heq (HEq.trans (HEq.symm (reidx_heq hid_y.symm rfl _))
            (HEq.trans hsnd (reidx_heq _ rfl _)))
        exact ⟨φ_inv, hinvL, hinvR⟩

private theorem grothendieck_isCoCartesian_iff
    {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u}))
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    IsCoCartesian (Grothendieck.proj F) α ↔ (F.obj q.1).IsIso α.2 :=
  ⟨grothendieck_isIso_of_isCoCartesian F α, grothendieck_isCoCartesian_of_isIso F α⟩

private theorem grothendieck_isCoCartesianFibration
    {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) :
    IsCoCartesianFibration (Grothendieck.proj F) := by
  intro p b u
  refine ⟨⟨b, (F.map u).down.obj p.2⟩, rfl, ⟨u, (F.obj b).id ((F.map u).down.obj p.2)⟩, rfl, ?_⟩
  exact grothendieck_isCoCartesian_of_isIso F _ (isIso_id _)

private theorem prodCat_fst_isCoCartesianFibration (A : SmallCat.{u₁}) (K : SmallCat.{u₂}) :
    IsCoCartesianFibration (ProdCat.fst A K) := by
  intro p a u
  refine ⟨(a, p.2), rfl, (u, K.id p.2), rfl, ?_⟩
  intro q g v hv
  refine ⟨⟨(v, g.2), Prod.ext hv (K.comp_id g.2), rfl⟩, ?_⟩
  intro h₁ h₂ hh₁ hp₁ hh₂ hp₂
  apply Prod.ext
  · exact hp₁.trans hp₂.symm
  · have h1 : K.comp h₁.2 (K.id p.2) = g.2 := congrArg Prod.snd hh₁
    have h2 : K.comp h₂.2 (K.id p.2) = g.2 := congrArg Prod.snd hh₂
    rw [K.comp_id] at h1 h2
    exact h1.trans h2.symm

/-! ### General `CoCartIso` preservation/reflection and `Grothendieck` isomorphism characterization -/

private theorem iso_over_preserves_cocart
    {E₁ : SmallCat.{u₁}} {E₂ : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    {p₁ : CatFunctor E₁ B} {p₂ : CatFunctor E₂ B}
    (toFun : CatFunctor E₁ E₂) (invFun : CatFunctor E₂ E₁)
    (hleft : CatFunctor.comp invFun toFun = CatFunctor.id E₁)
    (hright : CatFunctor.comp toFun invFun = CatFunctor.id E₂)
    (hcomm_to : CatFunctor.comp p₂ toFun = p₁)
    (hcomm_inv : CatFunctor.comp p₁ invFun = p₂)
    {x y : E₁.Obj} (f : E₁.Hom x y) (hc : IsCoCartesian p₁ f) :
    IsCoCartesian p₂ (toFun.map f) := by
  have hLobj : ∀ a : E₁.Obj, invFun.obj (toFun.obj a) = a :=
    fun a => congrArg (fun G => G.obj a) hleft
  have hRobj : ∀ b : E₂.Obj, toFun.obj (invFun.obj b) = b :=
    fun b => congrArg (fun G => G.obj b) hright
  have hLmap : ∀ {a b : E₁.Obj} (m : E₁.Hom a b), HEq (invFun.map (toFun.map m)) m := by
    intro a b m
    change HEq ((CatFunctor.comp invFun toFun).map m) ((CatFunctor.id E₁).map m)
    rw [hleft]
  have hRmap : ∀ {a b : E₂.Obj} (m : E₂.Hom a b), HEq (toFun.map (invFun.map m)) m := by
    intro a b m
    change HEq ((CatFunctor.comp toFun invFun).map m) ((CatFunctor.id E₂).map m)
    rw [hright]
  have hp1_eq : ∀ a : E₁.Obj, p₂.obj (toFun.obj a) = p₁.obj a :=
    fun a => congrArg (fun G => G.obj a) hcomm_to
  have hp2_eq : ∀ b : E₂.Obj, p₁.obj (invFun.obj b) = p₂.obj b :=
    fun b => congrArg (fun G => G.obj b) hcomm_inv
  have hp1_map : ∀ {a b : E₁.Obj} (m : E₁.Hom a b), HEq (p₂.map (toFun.map m)) (p₁.map m) := by
    intro a b m
    change HEq ((CatFunctor.comp p₂ toFun).map m) (p₁.map m)
    rw [hcomm_to]
  have hp2_map : ∀ {a b : E₂.Obj} (m : E₂.Hom a b), HEq (p₁.map (invFun.map m)) (p₂.map m) := by
    intro a b m
    change HEq ((CatFunctor.comp p₁ invFun).map m) (p₂.map m)
    rw [hcomm_inv]
  intro z g v hv
  -- Pull back g and v to E₁
  let g₁ : E₁.Hom x (invFun.obj z) := E₁.reidx (hLobj x) rfl (invFun.map g)
  let v₁ : B.Hom (p₁.obj y) (p₁.obj (invFun.obj z)) :=
    B.reidx (hp1_eq y) (hp2_eq z).symm v
  have hv₁ : B.comp v₁ (p₁.map f) = p₁.map g₁ := by
    apply eq_of_heq
    have hc1 := comp_heq (hp1_eq x).symm (hp1_eq y).symm (hp2_eq z)
      (reidx_heq (hp1_eq y) (hp2_eq z).symm v) (HEq.symm (hp1_map f))
    have hpg : HEq (p₁.map g₁) (p₂.map g) :=
      HEq.trans (map_heq p₁ (hLobj x).symm rfl (reidx_heq (hLobj x) rfl (invFun.map g))) (hp2_map g)
    exact HEq.trans hc1 (HEq.trans (heq_of_eq hv) (HEq.symm hpg))
  have hlift := hc (invFun.obj z) g₁ v₁ hv₁
  rcases hlift.1 with ⟨h₁, hh₁_comp, hh₁_proj⟩
  let h₂ : E₂.Hom (toFun.obj y) z := E₂.reidx rfl (hRobj z) (toFun.map h₁)
  have hh₂_comp : E₂.comp h₂ (toFun.map f) = g := by
    apply eq_of_heq
    have hc2 := comp_heq rfl rfl (hRobj z).symm (reidx_heq rfl (hRobj z) (toFun.map h₁))
      (HEq.refl (toFun.map f))
    have hm : E₂.comp (toFun.map h₁) (toFun.map f) = toFun.map (E₁.comp h₁ f) :=
      (toFun.map_comp h₁ f).symm
    have htg : HEq (toFun.map g₁) g :=
      HEq.trans (map_heq toFun (hLobj x).symm rfl (reidx_heq (hLobj x) rfl (invFun.map g))) (hRmap g)
    exact HEq.trans hc2 (HEq.trans (heq_of_eq (by rw [hm, hh₁_comp])) htg)
  have hh₂_proj : p₂.map h₂ = v := by
    apply eq_of_heq
    have hp_re := map_heq p₂ rfl (hRobj z).symm (reidx_heq rfl (hRobj z) (toFun.map h₁))
    exact HEq.trans hp_re (HEq.trans (hp1_map h₁)
      (HEq.trans (heq_of_eq hh₁_proj) (reidx_heq (hp1_eq y) (hp2_eq z).symm v)))
  refine ⟨⟨h₂, hh₂_comp, hh₂_proj⟩, ?_⟩
  intro k₁ k₂ hk₁ hpk₁ hk₂ hpk₂
  let k₁' : E₁.Hom y (invFun.obj z) := E₁.reidx (hLobj y) rfl (invFun.map k₁)
  let k₂' : E₁.Hom y (invFun.obj z) := E₁.reidx (hLobj y) rfl (invFun.map k₂)
  have hcheck : ∀ (k : E₂.Hom (toFun.obj y) z),
      E₂.comp k (toFun.map f) = g → p₂.map k = v →
      E₁.comp (E₁.reidx (hLobj y) rfl (invFun.map k)) f = g₁ ∧
      p₁.map (E₁.reidx (hLobj y) rfl (invFun.map k)) = v₁ := by
    intro k hk hpk
    constructor
    · apply eq_of_heq
      have hc := comp_heq (hLobj x).symm (hLobj y).symm rfl
        (reidx_heq (hLobj y) rfl (invFun.map k)) (HEq.symm (hLmap f))
      have hm : E₁.comp (invFun.map k) (invFun.map (toFun.map f)) =
          invFun.map (E₂.comp k (toFun.map f)) := (invFun.map_comp k (toFun.map f)).symm
      exact HEq.trans hc (HEq.trans (heq_of_eq (by rw [hm, hk]))
        (HEq.symm (reidx_heq (hLobj x) rfl (invFun.map g))))
    · apply eq_of_heq
      have hp := map_heq p₁ (hLobj y).symm rfl (reidx_heq (hLobj y) rfl (invFun.map k))
      exact HEq.trans hp (HEq.trans (hp2_map k)
        (HEq.trans (heq_of_eq hpk) (HEq.symm (reidx_heq (hp1_eq y) (hp2_eq z).symm v))))
  have hc₁ := hcheck k₁ hk₁ hpk₁
  have hc₂ := hcheck k₂ hk₂ hpk₂
  have hk' : k₁' = k₂' := hlift.2 k₁' k₂' hc₁.1 hc₁.2 hc₂.1 hc₂.2
  have hinv_eq : invFun.map k₁ = invFun.map k₂ :=
    eq_of_heq (HEq.trans (HEq.symm (reidx_heq (hLobj y) rfl (invFun.map k₁)))
      (HEq.trans (heq_of_eq hk') (reidx_heq (hLobj y) rfl (invFun.map k₂))))
  exact eq_of_heq (HEq.trans (HEq.symm (hRmap k₁))
    (HEq.trans (heq_of_eq (congrArg toFun.map hinv_eq)) (hRmap k₂)))

private theorem grothendieck_isIso_iff
    {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u}))
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    (Grothendieck F).IsIso α ↔ B.IsIso α.1 ∧ (F.obj q.1).IsIso α.2 := by
  cases p with
  | mk b x =>
    cases q with
    | mk b' y =>
      cases α with
      | mk u φ =>
        constructor
        · rintro ⟨⟨u_inv, ψ⟩, hL, hR⟩
          have huL : B.comp u_inv u = B.id b := congrArg Sigma.fst hL
          have huR : B.comp u u_inv = B.id b' := congrArg Sigma.fst hR
          -- φ_inv := (F.map u).map ψ (reindexed)
          have hdom_y : (F.map u).down.obj ((F.map u_inv).down.obj y) = y := by
            have h1 : (F.map (B.comp u u_inv)).down.obj y =
                (F.map u).down.obj ((F.map u_inv).down.obj y) :=
              congrArg (fun G => G.down.obj y) (F.map_comp u u_inv)
            have h2 : (F.map (B.comp u u_inv)).down.obj y = y := by
              rw [huR]; exact congrArg (fun G => G.down.obj y) (F.map_id b')
            exact h1.symm.trans h2
          let φ_inv : (F.obj b').Hom y ((F.map u).down.obj x) :=
            (F.obj b').reidx hdom_y rfl ((F.map u).down.map ψ)
          have hR_snd : HEq
              ((F.obj b').comp φ
                ((F.obj b').reidx (congrArg (fun G => G.down.obj y) (F.map_comp u u_inv)).symm rfl
                  ((F.map u).down.map ψ)))
              ((F.obj b').id y) := by
            have h1 : HEq
                ((F.obj b').comp φ
                  ((F.obj b').reidx (congrArg (fun G => G.down.obj y) (F.map_comp u u_inv)).symm rfl
                    ((F.map u).down.map ψ)))
                ((F.obj b').reidx (congrArg (fun G => G.down.obj y) (F.map_id b')).symm rfl
                  ((F.obj b').id y)) := sigma_snd_heq hR
            exact HEq.trans h1 (reidx_heq _ rfl _)
          have hφR : (F.obj b').comp φ φ_inv = (F.obj b').id y := by
            apply eq_of_heq
            have hre1 := reidx_heq hdom_y rfl ((F.map u).down.map ψ)
            have hre2 := reidx_heq
              (congrArg (fun G => G.down.obj y) (F.map_comp u u_inv)).symm rfl
              ((F.map u).down.map ψ)
            have hc := comp_heq
              (by rw [huR]; exact (congrArg (fun G => G.down.obj y) (F.map_id b')).symm) rfl rfl
              (HEq.refl φ) (HEq.trans hre1 (HEq.symm hre2))
            exact HEq.trans hc hR_snd
          have hL_snd : HEq
              ((F.obj b).comp ψ
                ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)).symm rfl
                  ((F.map u_inv).down.map φ)))
              ((F.obj b).id x) := by
            have h1 : HEq
                ((F.obj b).comp ψ
                  ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)).symm rfl
                    ((F.map u_inv).down.map φ)))
                ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl
                  ((F.obj b).id x)) := sigma_snd_heq hL
            exact HEq.trans h1 (reidx_heq _ rfl _)
          have hφL : (F.obj b').comp φ_inv φ = (F.obj b').id ((F.map u).down.obj x) := by
            -- Apply (F.map u) to hL_snd and use (F.map u).map ((F.map u_inv).map φ) = φ (conjugating by hdom)
            have hdom_x : (F.map (B.comp u_inv u)).down.obj x = x := by
              rw [huL]; exact congrArg (fun G => G.down.obj x) (F.map_id b)
            have hmapL : HEq
                ((F.map u).down.map
                  ((F.obj b).comp ψ
                    ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)).symm rfl
                      ((F.map u_inv).down.map φ))))
                ((F.obj b').id ((F.map u).down.obj x)) :=
              HEq.trans (map_heq (F.map u).down hdom_x rfl hL_snd)
                (heq_of_eq ((F.map u).down.map_id x))
            have hmc_u : HEq
                ((F.map u).down.map
                  ((F.obj b).comp ψ
                    ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)).symm rfl
                      ((F.map u_inv).down.map φ))))
                ((F.obj b').comp ((F.map u).down.map ψ)
                  ((F.map u).down.map ((F.map u_inv).down.map φ))) := by
              have ha := map_heq (F.map u).down
                (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)) rfl
                (comp_heq (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)) rfl rfl
                  (HEq.refl ψ)
                  (reidx_heq (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)).symm rfl
                    ((F.map u_inv).down.map φ)))
              exact HEq.trans ha (heq_of_eq ((F.map u).down.map_comp ψ ((F.map u_inv).down.map φ)))
            have hu_uinv_id : CatFunctor.comp (F.map u).down (F.map u_inv).down =
                CatFunctor.id (F.obj b') := by
              have h1 : CatFunctor.comp (F.map u).down (F.map u_inv).down =
                  (F.map (B.comp u u_inv)).down := (congrArg ULift.down (F.map_comp u u_inv)).symm
              rw [h1, huR]
              exact congrArg ULift.down (F.map_id b')
            have hφ_eq : HEq ((F.map u).down.map ((F.map u_inv).down.map φ)) φ := by
              change HEq ((CatFunctor.comp (F.map u).down (F.map u_inv).down).map φ) φ
              generalize hM : CatFunctor.comp (F.map u).down (F.map u_inv).down = M
              rw [hM] at hu_uinv_id
              cases hu_uinv_id
              rfl
            have hdom_ux : (F.map u).down.obj ((F.map u_inv).down.obj ((F.map u).down.obj x)) =
                (F.map u).down.obj x :=
              congrArg (fun G => G.obj ((F.map u).down.obj x)) hu_uinv_id
            have hcEq := comp_heq hdom_ux hdom_y rfl
              (HEq.symm (reidx_heq hdom_y rfl ((F.map u).down.map ψ))) hφ_eq
            exact eq_of_heq (HEq.trans (HEq.symm hcEq) (HEq.trans (HEq.symm hmc_u) hmapL))
          exact ⟨⟨u_inv, huL, huR⟩, ⟨φ_inv, hφL, hφR⟩⟩
        · rintro ⟨⟨u_inv, huL, huR⟩, ⟨φ_inv, hφL, hφR⟩⟩
          -- Construct inverse ⟨u_inv, reidx ((F.map u_inv).map φ_inv)⟩
          have hdom_x : (F.map u_inv).down.obj ((F.map u).down.obj x) = x := by
            have h1 : (F.map (B.comp u_inv u)).down.obj x =
                (F.map u_inv).down.obj ((F.map u).down.obj x) :=
              congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)
            rw [huL] at h1
            exact h1.symm.trans (congrArg (fun G => G.down.obj x) (F.map_id b))
          let ψ : (F.obj b).Hom ((F.map u_inv).down.obj y) x :=
            (F.obj b).reidx rfl hdom_x ((F.map u_inv).down.map φ_inv)
          refine ⟨⟨u_inv, ψ⟩, ?_, ?_⟩
          · refine sigma_heq huL ?_
            have hre1 := reidx_heq rfl hdom_x ((F.map u_inv).down.map φ_inv)
            have hre2 := reidx_heq
              (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)).symm rfl
              ((F.map u_inv).down.map φ)
            have hc := comp_heq (congrArg (fun G => G.down.obj x) (F.map_comp u_inv u)) rfl hdom_x.symm
              hre1 hre2
            have hcalc : (F.obj b).comp ((F.map u_inv).down.map φ_inv) ((F.map u_inv).down.map φ) =
                (F.obj b).id ((F.map u_inv).down.obj ((F.map u).down.obj x)) := by
              rw [← (F.map u_inv).down.map_comp, hφL, (F.map u_inv).down.map_id]
            have hid_eq : HEq ((F.obj b).id ((F.map u_inv).down.obj ((F.map u).down.obj x)))
                ((F.obj b).id x) := id_heq hdom_x
            exact HEq.trans hc (HEq.trans (heq_of_eq hcalc)
              (HEq.trans hid_eq (HEq.symm (reidx_heq _ rfl _))))
          · refine sigma_heq huR ?_
            have hu_uinv_id : CatFunctor.comp (F.map u).down (F.map u_inv).down =
                CatFunctor.id (F.obj b') := by
              have h1 : CatFunctor.comp (F.map u).down (F.map u_inv).down =
                  (F.map (B.comp u u_inv)).down := (congrArg ULift.down (F.map_comp u u_inv)).symm
              rw [h1, huR]
              exact congrArg ULift.down (F.map_id b')
            have hdom_y : (F.map u).down.obj ((F.map u_inv).down.obj y) = y :=
              congrArg (fun G => G.obj y) hu_uinv_id
            have hre1 := reidx_heq
              (congrArg (fun G => G.down.obj y) (F.map_comp u u_inv)).symm rfl
              ((F.map u).down.map ψ)
            have hm1 := map_heq (F.map u).down rfl hdom_x.symm
              (reidx_heq rfl hdom_x ((F.map u_inv).down.map φ_inv))
            have hφinv_eq : HEq ((F.map u).down.map ((F.map u_inv).down.map φ_inv)) φ_inv := by
              change HEq ((CatFunctor.comp (F.map u).down (F.map u_inv).down).map φ_inv) φ_inv
              generalize hM : CatFunctor.comp (F.map u).down (F.map u_inv).down = M
              rw [hM] at hu_uinv_id
              cases hu_uinv_id
              rfl
            have hc := comp_heq
              ((congrArg (fun G => G.down.obj y) (F.map_comp u u_inv)).trans hdom_y) rfl rfl
              (HEq.refl φ) (HEq.trans hre1 (HEq.trans hm1 hφinv_eq))
            exact HEq.trans hc (HEq.trans (heq_of_eq hφR) (HEq.symm (reidx_heq _ rfl _)))

/-! ### Part 1: General iterated unstraightening (Fubini) theorem -/

private theorem fubini_map_eq {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u}))
    {a a' : A.Obj} {k k' : K.Obj} (f : A.Hom a a') (u : K.Hom k k') :
    CatFunctor.comp (E.map (X := (a', k)) (Y := (a', k')) (A.id a', u)).down
      (E.map (X := (a, k)) (Y := (a', k)) (f, K.id k)).down =
    (E.map (X := (a, k)) (Y := (a', k')) (f, u)).down := by
  have h1 : (ProdCat A K).comp (X := (a, k)) (Y := (a', k)) (Z := (a', k'))
      (A.id a', u) (f, K.id k) = (f, u) :=
    Prod.ext (A.id_comp f) (K.comp_id u)
  have h2 := congrArg ULift.down (E.map_comp (X := (a, k)) (Y := (a', k)) (Z := (a', k'))
    (A.id a', u) (f, K.id k))
  rw [h1] at h2
  exact h2.symm

private def fubiniToFun {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CatFunctor (Grothendieck (CurriedGrothendieck E)) (Grothendieck E) where
  obj p := ⟨(p.1, p.2.1), p.2.2⟩
  map {p q} α :=
    ⟨(α.1, α.2.1),
      (E.obj (q.1, q.2.1)).reidx
        (congrArg (fun G => G.obj p.2.2) (fubini_map_eq E α.1 α.2.1)) rfl α.2.2⟩
  map_id p := by
    cases p with
    | mk a q =>
      cases q with
      | mk k x =>
        refine sigma_heq (congrArg (Prod.mk (A.id a)) ((iteratedProjK E).map_id ⟨a, ⟨k, x⟩⟩)) ?_
        have hre1 := reidx_heq
          (congrArg (fun G => G.obj x) (fubini_map_eq E (A.id a) _)) rfl
          (((Grothendieck (CurriedGrothendieck E)).id ⟨a, ⟨k, x⟩⟩).2.2)
        -- Extract the 2nd component of the reindexed identity in Grothendieck (sliceFunctor E a)
        have hre_outer : ∀ {p₁ p₂ : (Grothendieck (sliceFunctor E a)).Obj}
            (hp : p₁ = p₂) (m : (Grothendieck (sliceFunctor E a)).Hom p₁ ⟨k, x⟩),
            HEq ((Grothendieck (sliceFunctor E a)).reidx hp rfl m).2 m.2 :=
          fun hp _ => by cases hp; rfl
        have h2 := hre_outer
          (congrArg (fun G => G.down.obj ⟨k, x⟩) ((CurriedGrothendieck E).map_id a)).symm
          ((Grothendieck (sliceFunctor E a)).id ⟨k, x⟩)
        have h3 := reidx_heq
          (congrArg (fun G => G.down.obj x) ((sliceFunctor E a).map_id k)).symm rfl
          ((E.obj (a, k)).id x)
        have h4 := reidx_heq
          (congrArg (fun G => G.down.obj x) (E.map_id (a, k))).symm rfl
          ((E.obj (a, k)).id x)
        exact HEq.trans hre1 (HEq.trans h2 (HEq.trans h3 (HEq.symm h4)))
  map_comp {p q r} β α := by
    cases p with
    | mk a₀ p' =>
      cases p' with
      | mk k₀ x₀ =>
        cases q with
        | mk a₁ q' =>
          cases q' with
          | mk k₁ x₁ =>
            cases r with
            | mk a₂ r' =>
              cases r' with
              | mk k₂ x₂ =>
                cases β with
                | mk g β' =>
                  cases β' with
                  | mk v ψ =>
                    cases α with
                    | mk f α' =>
                      cases α' with
                      | mk u φ =>
                        have hfst_eq : (A.comp g f,
                            ((Grothendieck (CurriedGrothendieck E)).comp
                              ⟨g, ⟨v, ψ⟩⟩ ⟨f, ⟨u, φ⟩⟩).2.1) =
                            (A.comp g f, K.comp v u) := by
                          apply congrArg (Prod.mk (A.comp g f))
                          exact (iteratedProjK E).map_comp ⟨g, ⟨v, ψ⟩⟩ ⟨f, ⟨u, φ⟩⟩
                        refine sigma_heq hfst_eq ?_
                        -- LHS reduces to (E.obj (a₂, k₂)).comp ψ ((E.map (g, v)).map φ)
                        have hL1 := reidx_heq
                          (congrArg (fun G => G.obj x₀)
                            (fubini_map_eq E (A.comp g f) _)) rfl
                          (((Grothendieck (CurriedGrothendieck E)).comp
                            ⟨g, ⟨v, ψ⟩⟩ ⟨f, ⟨u, φ⟩⟩).2.2)
                        -- Unpack the inner Grothendieck.comp in sliceFunctor E a₂
                        have hre_outer : ∀ {z₁ z₂ : (Grothendieck (sliceFunctor E a₂)).Obj}
                            (hz : z₁ = z₂)
                            (m : (Grothendieck (sliceFunctor E a₂)).Hom z₁
                              (((CurriedGrothendieck E).map g).down.obj ⟨k₁, x₁⟩)),
                            HEq ((Grothendieck (sliceFunctor E a₂)).reidx hz rfl m).2 m.2 :=
                          fun hz _ => by cases hz; rfl
                        have hinner_snd := hre_outer
                          (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                            ((CurriedGrothendieck E).map_comp g f)).symm
                          (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)
                        have hinner_re := reidx_heq
                          (congrArg (fun G => G.down.obj (((sliceNatTrans E f).app k₀).down.obj x₀))
                            ((sliceNatTrans E g).naturality u)) rfl
                          ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ)
                        have hinner := HEq.trans hinner_snd hinner_re
                        -- Now compute the map of (sliceFunctor E a₂).map v on the reindexed morphism
                        have hdom_inner :
                            ((Grothendieck (sliceFunctor E a₂)).reidx
                              (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                                ((CurriedGrothendieck E).map_comp g f)).symm rfl
                              (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).1 = u := by
                          have hfst : ∀ {z₁ z₂ : (Grothendieck (sliceFunctor E a₂)).Obj}
                              (hz : z₁ = z₂)
                              (m : (Grothendieck (sliceFunctor E a₂)).Hom z₁
                                (((CurriedGrothendieck E).map g).down.obj ⟨k₁, x₁⟩)),
                              HEq ((Grothendieck (sliceFunctor E a₂)).reidx hz rfl m).1 m.1 :=
                            fun hz _ => by cases hz; rfl
                          exact eq_of_heq (hfst _ _)
                        have hmap_inner : HEq
                            (((sliceFunctor E a₂).map v).down.map
                              ((Grothendieck (sliceFunctor E a₂)).reidx
                                (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                                  ((CurriedGrothendieck E).map_comp g f)).symm rfl
                                (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).2)
                            ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map φ) := by
                          have h1 : HEq
                              (((sliceFunctor E a₂).map v).down.map
                                ((Grothendieck (sliceFunctor E a₂)).reidx
                                  (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                                    ((CurriedGrothendieck E).map_comp g f)).symm rfl
                                  (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).2)
                              (((sliceFunctor E a₂).map v).down.map
                                ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ)) := by
                            apply map_heq ((sliceFunctor E a₂).map v).down _ rfl hinner
                            have hEq1 :
                                (((CurriedGrothendieck E).map (A.comp g f)).down.obj ⟨k₀, x₀⟩).2 =
                                (E.map (X := (a₀, k₀)) (Y := (a₂, k₀)) (A.comp g f, K.id k₀)).down.obj x₀ := rfl
                            have hEq2 := congrArg (fun G => G.down.obj x₀)
                              (E.map_comp (X := (a₀, k₀)) (Y := (a₁, k₀)) (Z := (a₂, k₀))
                                (g, K.id k₀) (f, K.id k₀))
                            have hEq3 : (ProdCat A K).comp (X := (a₀, k₀)) (Y := (a₁, k₀)) (Z := (a₂, k₀))
                                (g, K.id k₀) (f, K.id k₀) = (A.comp g f, K.id k₀) :=
                              Prod.ext rfl (K.id_comp (K.id k₀))
                            rw [hEq3] at hEq2
                            have hEq5 :
                                ((sliceFunctor E a₂).map
                                  ((Grothendieck (sliceFunctor E a₂)).reidx
                                    (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                                      ((CurriedGrothendieck E).map_comp g f)).symm rfl
                                    (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).1).down.obj
                                  (((CurriedGrothendieck E).map (A.comp g f)).down.obj ⟨k₀, x₀⟩).2 =
                                ((sliceFunctor E a₂).map u).down.obj
                                  ((E.map (X := (a₁, k₀)) (Y := (a₂, k₀)) (g, K.id k₀)).down.obj
                                    ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀)) := by
                              rw [hdom_inner, hEq1, hEq2]; rfl
                            have hEq6 := congrArg (fun G => G.down.obj
                                ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀))
                              ((sliceNatTrans E g).naturality u)
                            exact hEq5.trans hEq6.symm
                          have h2 : HEq
                              (((sliceFunctor E a₂).map v).down.map
                                ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ))
                              ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map φ) := by
                            have hfub : CatFunctor.comp
                                (E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down
                                (E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down =
                                (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down :=
                              fubini_map_eq E g v
                            change HEq
                              ((CatFunctor.comp (E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down
                                (E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down).map φ)
                              ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map φ)
                            generalize hM : CatFunctor.comp
                              (E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down
                              (E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down = M
                            rw [hM] at hfub
                            cases hfub
                            rfl
                          exact HEq.trans h1 h2
                        have hψ_dom :
                            ((E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down.obj
                              ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.obj x₁)) =
                            (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj x₁ :=
                          congrArg (fun G : CatFunctor (E.obj (a₁, k₁)) (E.obj (a₂, k₂)) => G.obj x₁)
                            (fubini_map_eq E g v)
                        have hL2 : HEq
                            (((Grothendieck (CurriedGrothendieck E)).comp
                              ⟨g, ⟨v, ψ⟩⟩ ⟨f, ⟨u, φ⟩⟩).2.2)
                            ((E.obj (a₂, k₂)).comp
                              ((E.obj (a₂, k₂)).reidx hψ_dom rfl ψ)
                              ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map φ)) := by
                          have hre_mid := reidx_heq
                            (congrArg (fun G => G.down.obj
                              (((CurriedGrothendieck E).map (A.comp g f)).down.obj ⟨k₀, x₀⟩).2)
                              ((sliceFunctor E a₂).map_comp v _)).symm rfl
                            (((sliceFunctor E a₂).map v).down.map
                              ((Grothendieck (sliceFunctor E a₂)).reidx
                                (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                                  ((CurriedGrothendieck E).map_comp g f)).symm rfl
                                (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).2)
                          have hdomL :
                              ((sliceFunctor E a₂).map
                                (K.comp v ((Grothendieck (sliceFunctor E a₂)).reidx
                                  (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                                    ((CurriedGrothendieck E).map_comp g f)).symm rfl
                                  (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).1)).down.obj
                                (((CurriedGrothendieck E).map (A.comp g f)).down.obj ⟨k₀, x₀⟩).2 =
                              (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj
                                ((E.map (X := (a₀, k₀)) (Y := (a₁, k₁)) (f, u)).down.obj x₀) := by
                            have h1 : (E.map (X := (a₀, k₀)) (Y := (a₂, k₂)) (A.comp g f, K.comp v u)).down.obj x₀ =
                                (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj
                                  ((E.map (X := (a₀, k₀)) (Y := (a₁, k₁)) (f, u)).down.obj x₀) :=
                              congrArg (fun G => G.down.obj x₀)
                                (E.map_comp (X := (a₀, k₀)) (Y := (a₁, k₁)) (Z := (a₂, k₂)) (g, v) (f, u))
                            have h2 := congrArg (fun G => G.obj x₀)
                              (fubini_map_eq E (A.comp g f) (K.comp v u))
                            have h3 : ((sliceFunctor E a₂).map
                                  (K.comp v ((Grothendieck (sliceFunctor E a₂)).reidx
                                    (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩)
                                      ((CurriedGrothendieck E).map_comp g f)).symm rfl
                                    (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).1)).down.obj
                                  (((CurriedGrothendieck E).map (A.comp g f)).down.obj ⟨k₀, x₀⟩).2 =
                                (E.map (X := (a₂, k₀)) (Y := (a₂, k₂)) (A.id a₂, K.comp v u)).down.obj
                                  ((E.map (X := (a₀, k₀)) (Y := (a₂, k₀)) (A.comp g f, K.id k₀)).down.obj x₀) := by
                              rw [hdom_inner]; rfl
                            exact h3.trans (h2.trans h1)
                          have hdomMid :
                              ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj
                                ((E.map (X := (a₀, k₀)) (Y := (a₁, k₁)) (f, u)).down.obj x₀)) =
                              ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj
                                ((E.map (X := (a₁, k₀)) (Y := (a₁, k₁)) (A.id a₁, u)).down.obj
                                  ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀))) :=
                            congrArg (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj
                              (congrArg (fun G => G.obj x₀) (fubini_map_eq E f u)).symm
                          exact comp_heq (hdomL.trans hdomMid)
                            (congrArg (fun G => G.obj x₁) (fubini_map_eq E g v)) rfl
                            (HEq.symm (reidx_heq (congrArg (fun G => G.obj x₁) (fubini_map_eq E g v)) rfl ψ))
                            (HEq.trans hre_mid hmap_inner)
                        -- RHS also reduces to comp (reidx ψ) ((E.map (g, v)).map φ)
                        have hφ_dom :
                            ((E.map (X := (a₁, k₀)) (Y := (a₁, k₁)) (A.id a₁, u)).down.obj
                              ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀)) =
                            (E.map (X := (a₀, k₀)) (Y := (a₁, k₁)) (f, u)).down.obj x₀ :=
                          congrArg (fun G : CatFunctor (E.obj (a₀, k₀)) (E.obj (a₁, k₁)) => G.obj x₀)
                            (fubini_map_eq E f u)
                        have hR_φ1 := reidx_heq
                          (congrArg (fun G => G.down.obj x₀)
                            (E.map_comp (X := (a₀, k₀)) (Y := (a₁, k₁)) (Z := (a₂, k₂)) (g, v) (f, u))).symm rfl
                          ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map
                            ((E.obj (a₁, k₁)).reidx hφ_dom rfl φ))
                        have hR_φ2 := map_heq (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down
                          hφ_dom.symm rfl
                          (reidx_heq hφ_dom rfl φ)
                        have hdomR :
                            (E.map (X := (a₀, k₀)) (Y := (a₂, k₂)) (A.comp g f, K.comp v u)).down.obj x₀ =
                            (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj
                              ((E.map (X := (a₁, k₀)) (Y := (a₁, k₁)) (A.id a₁, u)).down.obj
                                ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀)) := by
                          have h1 := congrArg (fun G => G.down.obj x₀)
                            (E.map_comp (X := (a₀, k₀)) (Y := (a₁, k₁)) (Z := (a₂, k₂)) (g, v) (f, u))
                          have h2 := congrArg (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj
                            hφ_dom.symm
                          exact h1.trans h2
                        have hR := comp_heq hdomR rfl rfl
                          (HEq.refl ((E.obj (a₂, k₂)).reidx hψ_dom rfl ψ))
                          (HEq.trans hR_φ1 hR_φ2)
                        exact HEq.trans hL1 (HEq.trans hL2 (HEq.symm hR))

private def fubiniInvFun {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CatFunctor (Grothendieck E) (Grothendieck (CurriedGrothendieck E)) where
  obj p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  map {p q} α :=
    ⟨α.1.1, ⟨α.1.2,
      (E.obj (q.1.1, q.1.2)).reidx
        (congrArg (fun G => G.obj p.2) (fubini_map_eq E α.1.1 α.1.2)).symm rfl α.2⟩⟩
  map_id p := by
    cases p with
    | mk ak x =>
      cases ak with
      | mk a k =>
        apply congrArg (Sigma.mk (A.id a))
        have hfst : ((Grothendieck (CurriedGrothendieck E)).id ⟨a, ⟨k, x⟩⟩).2.1 = K.id k :=
          (iteratedProjK E).map_id ⟨a, ⟨k, x⟩⟩
        refine sigma_heq hfst.symm ?_
        have h1 := reidx_heq
          (congrArg (fun G => G.obj x) (fubini_map_eq E (A.id a) (K.id k))).symm rfl
          ((E.obj (a, k)).reidx (congrArg (fun G => G.down.obj x) (E.map_id (a, k))).symm rfl
            ((E.obj (a, k)).id x))
        have h2 := reidx_heq (congrArg (fun G => G.down.obj x) (E.map_id (a, k))).symm rfl
          ((E.obj (a, k)).id x)
        have hre_outer : ∀ {p₁ p₂ : (Grothendieck (sliceFunctor E a)).Obj}
            (hp : p₁ = p₂) (m : (Grothendieck (sliceFunctor E a)).Hom p₁ ⟨k, x⟩),
            HEq ((Grothendieck (sliceFunctor E a)).reidx hp rfl m).2 m.2 :=
          fun hp _ => by cases hp; rfl
        have h3 := hre_outer
          (congrArg (fun G => G.down.obj ⟨k, x⟩) ((CurriedGrothendieck E).map_id a)).symm
          ((Grothendieck (sliceFunctor E a)).id ⟨k, x⟩)
        have h4 := reidx_heq
          (congrArg (fun G => G.down.obj x) ((sliceFunctor E a).map_id k)).symm rfl
          ((E.obj (a, k)).id x)
        exact HEq.trans h1 (HEq.trans h2 (HEq.symm (HEq.trans h3 h4)))
  map_comp {p q r} β α := by
    cases p with | mk ak₀ x₀ => cases ak₀ with | mk a₀ k₀ =>
    cases q with | mk ak₁ x₁ => cases ak₁ with | mk a₁ k₁ =>
    cases r with | mk ak₂ x₂ => cases ak₂ with | mk a₂ k₂ =>
    cases β with | mk gv ψ => cases gv with | mk g v =>
    cases α with | mk fu φ => cases fu with | mk f u =>
    let mβ : (Grothendieck (CurriedGrothendieck E)).Hom ⟨a₁, ⟨k₁, x₁⟩⟩ ⟨a₂, ⟨k₂, x₂⟩⟩ :=
      ⟨g, ⟨v, (E.obj (a₂, k₂)).reidx (congrArg (fun G => G.obj x₁) (fubini_map_eq E g v)).symm rfl ψ⟩⟩
    let mα : (Grothendieck (CurriedGrothendieck E)).Hom ⟨a₀, ⟨k₀, x₀⟩⟩ ⟨a₁, ⟨k₁, x₁⟩⟩ :=
      ⟨f, ⟨u, (E.obj (a₁, k₁)).reidx (congrArg (fun G => G.obj x₀) (fubini_map_eq E f u)).symm rfl φ⟩⟩
    have hto_β : (fubiniToFun E).map mβ = ⟨(g, v), ψ⟩ := by
      apply congrArg (Sigma.mk (g, v))
      exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
    have hto_α : (fubiniToFun E).map mα = ⟨(f, u), φ⟩ := by
      apply congrArg (Sigma.mk (f, u))
      exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
    have hto_comp : (fubiniToFun E).map ((Grothendieck (CurriedGrothendieck E)).comp mβ mα) =
        (Grothendieck E).comp ⟨(g, v), ψ⟩ ⟨(f, u), φ⟩ := by
      rw [(fubiniToFun E).map_comp mβ mα]
      rw [hto_β, hto_α]
      rfl
    have h2 : K.comp v u = ((Grothendieck (CurriedGrothendieck E)).comp mβ mα).2.1 :=
      ((iteratedProjK E).map_comp mβ mα).symm
    apply congrArg (Sigma.mk (A.comp g f))
    refine sigma_heq h2 ?_
    have hsnd : HEq ((Grothendieck E).comp ⟨(g, v), ψ⟩ ⟨(f, u), φ⟩).2
        ((fubiniToFun E).map ((Grothendieck (CurriedGrothendieck E)).comp mβ mα)).2 :=
      sigma_snd_heq hto_comp.symm
    exact HEq.trans (reidx_heq _ rfl _) (HEq.trans hsnd (reidx_heq _ rfl _))

private def fubiniCoCartIso {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CoCartIso (Grothendieck.proj (CurriedGrothendieck E))
      (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) := by
  have hleft : CatFunctor.comp (fubiniInvFun E) (fubiniToFun E) =
      CatFunctor.id (Grothendieck (CurriedGrothendieck E)) := by
    refine functor_ext (by funext p; cases p with | mk a p' => cases p'; rfl) ?_
    intro p q α
    cases p with
    | mk a p' =>
      cases p' with
      | mk k x =>
        cases q with
        | mk a' q' =>
          cases q' with
          | mk k' y =>
            cases α with
            | mk f α' =>
              cases α' with
              | mk u φ =>
                apply heq_of_eq
                apply congrArg (Sigma.mk f)
                apply congrArg (Sigma.mk u)
                exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
  have hright : CatFunctor.comp (fubiniToFun E) (fubiniInvFun E) =
      CatFunctor.id (Grothendieck E) := by
    refine functor_ext (by funext p; cases p with | mk ak x => cases ak; rfl) ?_
    intro p q α
    cases p with
    | mk ak x =>
      cases ak with
      | mk a k =>
        cases q with
        | mk ak' y =>
          cases ak' with
          | mk a' k' =>
            cases α with
            | mk fu φ =>
              cases fu with
              | mk f u =>
                apply heq_of_eq
                apply congrArg (Sigma.mk (f, u))
                exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
  have hcomm_to : CatFunctor.comp (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E))
      (fubiniToFun E) = Grothendieck.proj (CurriedGrothendieck E) :=
    functor_ext rfl (fun _ => HEq.rfl)
  have hcomm_inv : CatFunctor.comp (Grothendieck.proj (CurriedGrothendieck E))
      (fubiniInvFun E) = CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E) :=
    functor_ext rfl (fun _ => HEq.rfl)
  refine
    { toFun := fubiniToFun E
      invFun := fubiniInvFun E
      left_inv := hleft
      right_inv := hright
      comm_to := hcomm_to
      comm_inv := hcomm_inv
      preserves_cocart := fun f hc =>
        iso_over_preserves_cocart (fubiniToFun E) (fubiniInvFun E)
          hleft hright hcomm_to hcomm_inv f hc
      reflects_cocart := fun f hc => by
        have h1 := iso_over_preserves_cocart (fubiniInvFun E) (fubiniToFun E)
          hright hleft hcomm_inv hcomm_to ((fubiniToFun E).map f) hc
        have hEq : HEq ((fubiniInvFun E).map ((fubiniToFun E).map f)) f := by
          change HEq ((CatFunctor.comp (fubiniInvFun E) (fubiniToFun E)).map f) f
          rw [hleft]; rfl
        have hobj : ∀ a, (fubiniInvFun E).obj ((fubiniToFun E).obj a) = a :=
          fun a => congrArg (fun G => G.obj a) hleft
        have h2 : ∀ {x y : (Grothendieck (CurriedGrothendieck E)).Obj}
            (m : (Grothendieck (CurriedGrothendieck E)).Hom x y),
            IsCoCartesian (Grothendieck.proj (CurriedGrothendieck E))
              ((fubiniInvFun E).map ((fubiniToFun E).map m)) →
            IsCoCartesian (Grothendieck.proj (CurriedGrothendieck E)) m := by
          intro x y m hm
          cases x with
          | mk a x' =>
            cases x' with
            | mk k x'' =>
              cases y with
              | mk a' y' =>
                cases y' with
                | mk k' y'' =>
                  exact isCoCartesian_of_heq (Grothendieck.proj (CurriedGrothendieck E)) rfl
                    (by
                      change HEq ((CatFunctor.comp (fubiniInvFun E) (fubiniToFun E)).map m) m
                      rw [hleft]; rfl) hm
        exact h2 f h1 }

private theorem fubini_cocart_iff {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u}))
    {p q : (Grothendieck E).Obj} (α : (Grothendieck E).Hom p q) :
    IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) α ↔
      K.IsIso α.1.2 ∧ (E.obj q.1).IsIso α.2 := by
  let Φ := fubiniCoCartIso E
  have h1 : IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) α ↔
      IsCoCartesian (Grothendieck.proj (CurriedGrothendieck E)) (Φ.invFun.map α) := by
    constructor
    · intro hc
      exact iso_over_preserves_cocart Φ.invFun Φ.toFun Φ.right_inv Φ.left_inv
        Φ.comm_inv Φ.comm_to α hc
    · intro hc
      have h2 := Φ.preserves_cocart (Φ.invFun.map α) hc
      cases p with
      | mk ak x =>
        cases ak with
        | mk a k =>
          cases q with
          | mk ak' y =>
            cases ak' with
            | mk a' k' =>
              exact isCoCartesian_of_heq _ rfl (by
                change HEq ((CatFunctor.comp Φ.toFun Φ.invFun).map α) α
                rw [Φ.right_inv]; rfl) h2
  rw [h1, grothendieck_isCoCartesian_iff, grothendieck_isIso_iff]
  constructor
  · rintro ⟨hu, hφ⟩
    refine ⟨hu, isIso_of_heq ?_ rfl (reidx_heq _ rfl α.2) hφ⟩
    exact congrArg (fun G => G.obj p.2) (fubini_map_eq E α.1.1 α.1.2)
  · rintro ⟨hu, hφ⟩
    refine ⟨hu, isIso_of_heq ?_ rfl (HEq.symm (reidx_heq _ rfl α.2)) hφ⟩
    exact (congrArg (fun G => G.obj p.2) (fubini_map_eq E α.1.1 α.1.2)).symm

/-! ### Part 2: Direct isomorphism `∫ P_K ≅ ∫ ev_K` over `Fun(K, Cat)` and fiber isomorphisms -/

private def unstraightenToFun (K : SmallCat.{u}) :
    CatFunctor (Grothendieck (UnstraightenFunctor K)) (Grothendieck (EvalFunctor K)) where
  obj p := ⟨(p.1, p.2.1), p.2.2⟩
  map α := ⟨(α.1, α.2.1), α.2.2⟩
  map_id p := by
    cases p with
    | mk F q =>
      cases q with
      | mk k x =>
        have hfst : ((Grothendieck (UnstraightenFunctor K)).id ⟨F, ⟨k, x⟩⟩).2.1 = K.id k :=
          (unstraightenProjK K).map_id ⟨F, ⟨k, x⟩⟩
        refine sigma_heq (congrArg (Prod.mk ((FunCat K (CatCat.{u})).id F)) hfst) ?_
        have hre_outer : ∀ {p₁ p₂ : (Grothendieck F).Obj}
            (hp : p₁ = p₂) (m : (Grothendieck F).Hom p₁ ⟨k, x⟩),
            HEq ((Grothendieck F).reidx hp rfl m).2 m.2 :=
          fun hp _ => by cases hp; rfl
        have h1 := hre_outer
          (congrArg (fun G => G.down.obj ⟨k, x⟩) ((UnstraightenFunctor K).map_id F)).symm
          ((Grothendieck F).id ⟨k, x⟩)
        have h2 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_id k)).symm rfl
          ((F.obj k).id x)
        have h3 := reidx_heq (congrArg (fun G => G.down.obj x) ((EvalFunctor K).map_id (F, k))).symm rfl
          ((F.obj k).id x)
        exact HEq.trans h1 (HEq.trans h2 (HEq.symm h3))
  map_comp {p q r} β α := by
    cases p with
    | mk F p' =>
      cases p' with
      | mk k₀ x₀ =>
        cases q with
        | mk G q' =>
          cases q' with
          | mk k₁ x₁ =>
            cases r with
            | mk H r' =>
              cases r' with
              | mk k₂ x₂ =>
                cases β with
                | mk θ β' =>
                  cases β' with
                  | mk v ψ =>
                    cases α with
                    | mk η α' =>
                      cases α' with
                      | mk u φ =>
                        have hfst :
                            ((Grothendieck (UnstraightenFunctor K)).comp ⟨θ, ⟨v, ψ⟩⟩ ⟨η, ⟨u, φ⟩⟩).2.1 =
                            K.comp v u :=
                          (unstraightenProjK K).map_comp ⟨θ, ⟨v, ψ⟩⟩ ⟨η, ⟨u, φ⟩⟩
                        refine sigma_heq (congrArg (Prod.mk (CatNatTrans.comp θ η)) hfst) ?_
                        have hre_outer : ∀ {z₁ z₂ : (Grothendieck H).Obj}
                            (hz : z₁ = z₂)
                            (m : (Grothendieck H).Hom z₁ ⟨k₁, (θ.app k₁).down.obj x₁⟩),
                            HEq ((Grothendieck H).reidx hz rfl m).2 m.2 :=
                          fun hz _ => by cases hz; rfl
                        have hinner_snd := hre_outer
                          (congrArg (fun M => M.down.obj ⟨k₀, x₀⟩)
                            ((UnstraightenFunctor K).map_comp θ η)).symm
                          ((Grothendieck.map θ).map ⟨u, φ⟩)
                        have hinner_re := reidx_heq
                          (congrArg (fun M => M.down.obj ((η.app k₀).down.obj x₀)) (θ.naturality u)) rfl
                          ((θ.app k₁).down.map φ)
                        have hinner := HEq.trans hinner_snd hinner_re
                        have hdom_inner :
                            ((Grothendieck H).reidx
                              (congrArg (fun M => M.down.obj ⟨k₀, x₀⟩)
                                ((UnstraightenFunctor K).map_comp θ η)).symm rfl
                              ((Grothendieck.map θ).map ⟨u, φ⟩)).1 = u := by
                          have hfst' : ∀ {z₁ z₂ : (Grothendieck H).Obj}
                              (hz : z₁ = z₂)
                              (m : (Grothendieck H).Hom z₁ ⟨k₁, (θ.app k₁).down.obj x₁⟩),
                              HEq ((Grothendieck H).reidx hz rfl m).1 m.1 :=
                            fun hz _ => by cases hz; rfl
                          exact eq_of_heq (hfst' _ _)
                        have hmap_inner : HEq
                            ((H.map v).down.map
                              ((Grothendieck H).reidx
                                (congrArg (fun M => M.down.obj ⟨k₀, x₀⟩)
                                  ((UnstraightenFunctor K).map_comp θ η)).symm rfl
                                ((Grothendieck.map θ).map ⟨u, φ⟩)).2)
                            ((H.map v).down.map ((θ.app k₁).down.map φ)) := by
                          apply map_heq (H.map v).down _ rfl hinner
                          have hEq1 :
                              (H.map ((Grothendieck H).reidx
                                (congrArg (fun M => M.down.obj ⟨k₀, x₀⟩)
                                  ((UnstraightenFunctor K).map_comp θ η)).symm rfl
                                ((Grothendieck.map θ).map ⟨u, φ⟩)).1).down.obj
                                ((θ.app k₀).down.obj ((η.app k₀).down.obj x₀)) =
                              (H.map u).down.obj ((θ.app k₀).down.obj ((η.app k₀).down.obj x₀)) :=
                            congrArg (fun w => (H.map w).down.obj ((θ.app k₀).down.obj ((η.app k₀).down.obj x₀)))
                              hdom_inner
                          exact hEq1.trans
                            (congrArg (fun M => M.down.obj ((η.app k₀).down.obj x₀))
                              (θ.naturality u)).symm
                        have hre_L := reidx_heq
                          (congrArg (fun M => M.down.obj ((θ.app k₀).down.obj ((η.app k₀).down.obj x₀)))
                            (H.map_comp v _)).symm rfl
                          ((H.map v).down.map
                            ((Grothendieck H).reidx
                              (congrArg (fun M => M.down.obj ⟨k₀, x₀⟩)
                                ((UnstraightenFunctor K).map_comp θ η)).symm rfl
                              ((Grothendieck.map θ).map ⟨u, φ⟩)).2)
                        have hre_R := reidx_heq
                          (congrArg (fun M => M.down.obj x₀)
                            ((EvalFunctor K).map_comp (X := (F, k₀)) (Y := (G, k₁)) (Z := (H, k₂))
                              (θ, v) (η, u))).symm rfl
                          ((H.map v).down.map ((θ.app k₁).down.map φ))
                        have hdom_eq :
                            (H.map (K.comp v ((Grothendieck H).reidx
                              (congrArg (fun M => M.down.obj ⟨k₀, x₀⟩)
                                ((UnstraightenFunctor K).map_comp θ η)).symm rfl
                              ((Grothendieck.map θ).map ⟨u, φ⟩)).1)).down.obj
                              ((θ.app k₀).down.obj ((η.app k₀).down.obj x₀)) =
                            (H.map (K.comp v u)).down.obj
                              ((θ.app k₀).down.obj ((η.app k₀).down.obj x₀)) :=
                          congrArg (fun w => (H.map (K.comp v w)).down.obj ((θ.app k₀).down.obj ((η.app k₀).down.obj x₀)))
                            hdom_inner
                        exact comp_heq hdom_eq rfl rfl (HEq.refl ψ)
                          (HEq.trans hre_L (HEq.trans hmap_inner (HEq.symm hre_R)))

private def unstraightenInvFun (K : SmallCat.{u}) :
    CatFunctor (Grothendieck (EvalFunctor K)) (Grothendieck (UnstraightenFunctor K)) where
  obj p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  map α := ⟨α.1.1, ⟨α.1.2, α.2⟩⟩
  map_id p := by
    cases p with
    | mk Fk x =>
      cases Fk with
      | mk F k =>
        apply congrArg (Sigma.mk (CatNatTrans.id F))
        have hfst : ((Grothendieck (UnstraightenFunctor K)).id ⟨F, ⟨k, x⟩⟩).2.1 = K.id k :=
          (unstraightenProjK K).map_id ⟨F, ⟨k, x⟩⟩
        refine sigma_heq hfst.symm ?_
        have h1 := reidx_heq
          (congrArg (fun G => G.down.obj x) ((EvalFunctor K).map_id (F, k))).symm rfl
          ((F.obj k).id x)
        have hre_outer : ∀ {p₁ p₂ : (Grothendieck F).Obj}
            (hp : p₁ = p₂) (m : (Grothendieck F).Hom p₁ ⟨k, x⟩),
            HEq ((Grothendieck F).reidx hp rfl m).2 m.2 :=
          fun hp _ => by cases hp; rfl
        have h2 := hre_outer
          (congrArg (fun G => G.down.obj ⟨k, x⟩) ((UnstraightenFunctor K).map_id F)).symm
          ((Grothendieck F).id ⟨k, x⟩)
        have h3 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_id k)).symm rfl
          ((F.obj k).id x)
        exact HEq.trans h1 (HEq.symm (HEq.trans h2 h3))
  map_comp {p q r} β α := by
    cases p with | mk Fk₀ x₀ => cases Fk₀ with | mk F k₀ =>
    cases q with | mk Gk₁ x₁ => cases Gk₁ with | mk G k₁ =>
    cases r with | mk Hk₂ x₂ => cases Hk₂ with | mk H k₂ =>
    cases β with | mk θv ψ => cases θv with | mk θ v =>
    cases α with | mk ηu φ => cases ηu with | mk η u =>
    let mβ : (Grothendieck (UnstraightenFunctor K)).Hom ⟨G, ⟨k₁, x₁⟩⟩ ⟨H, ⟨k₂, x₂⟩⟩ := ⟨θ, ⟨v, ψ⟩⟩
    let mα : (Grothendieck (UnstraightenFunctor K)).Hom ⟨F, ⟨k₀, x₀⟩⟩ ⟨G, ⟨k₁, x₁⟩⟩ := ⟨η, ⟨u, φ⟩⟩
    have hto : (unstraightenToFun K).map ((Grothendieck (UnstraightenFunctor K)).comp mβ mα) =
        (Grothendieck (EvalFunctor K)).comp ⟨(θ, v), ψ⟩ ⟨(η, u), φ⟩ :=
      (unstraightenToFun K).map_comp mβ mα
    have hfst : ((Grothendieck (UnstraightenFunctor K)).comp mβ mα).2.1 = K.comp v u :=
      (unstraightenProjK K).map_comp mβ mα
    apply congrArg (Sigma.mk (CatNatTrans.comp θ η))
    refine sigma_heq hfst.symm ?_
    exact sigma_snd_heq hto.symm

private def unstraightenCoCartIso (K : SmallCat.{u}) :
    CoCartIso (Grothendieck.proj (UnstraightenFunctor K))
      (CatFunctor.comp (ProdCat.fst (FunCat K CatCat) K)
        (Grothendieck.proj (EvalFunctor K))) := by
  have hleft : CatFunctor.comp (unstraightenInvFun K) (unstraightenToFun K) =
      CatFunctor.id (Grothendieck (UnstraightenFunctor K)) := by
    refine functor_ext (by funext p; cases p with | mk F p' => cases p'; rfl) ?_
    intro p q α
    cases p with | mk F p' => cases p' with | mk k x =>
      cases q with | mk G q' => cases q' with | mk k' y =>
        cases α with | mk η α' => cases α'; rfl
  have hright : CatFunctor.comp (unstraightenToFun K) (unstraightenInvFun K) =
      CatFunctor.id (Grothendieck (EvalFunctor K)) := by
    refine functor_ext (by funext p; cases p with | mk Fk x => cases Fk; rfl) ?_
    intro p q α
    cases p with | mk Fk x => cases Fk with | mk F k =>
      cases q with | mk Gk' y => cases Gk' with | mk G k' =>
        cases α with | mk ηu φ => cases ηu; rfl
  have hcomm_to : CatFunctor.comp
      (CatFunctor.comp (ProdCat.fst (FunCat K CatCat) K) (Grothendieck.proj (EvalFunctor K)))
      (unstraightenToFun K) = Grothendieck.proj (UnstraightenFunctor K) :=
    functor_ext rfl (fun _ => HEq.rfl)
  have hcomm_inv : CatFunctor.comp (Grothendieck.proj (UnstraightenFunctor K))
      (unstraightenInvFun K) =
      CatFunctor.comp (ProdCat.fst (FunCat K CatCat) K) (Grothendieck.proj (EvalFunctor K)) :=
    functor_ext rfl (fun _ => HEq.rfl)
  refine
    { toFun := unstraightenToFun K
      invFun := unstraightenInvFun K
      left_inv := hleft
      right_inv := hright
      comm_to := hcomm_to
      comm_inv := hcomm_inv
      preserves_cocart := fun f hc =>
        iso_over_preserves_cocart (unstraightenToFun K) (unstraightenInvFun K)
          hleft hright hcomm_to hcomm_inv f hc
      reflects_cocart := fun f hc => by
        have h1 := iso_over_preserves_cocart (unstraightenInvFun K) (unstraightenToFun K)
          hright hleft hcomm_inv hcomm_to ((unstraightenToFun K).map f) hc
        have h2 : ∀ {x y : (Grothendieck (UnstraightenFunctor K)).Obj}
            (m : (Grothendieck (UnstraightenFunctor K)).Hom x y),
            IsCoCartesian (Grothendieck.proj (UnstraightenFunctor K))
              ((unstraightenInvFun K).map ((unstraightenToFun K).map m)) →
            IsCoCartesian (Grothendieck.proj (UnstraightenFunctor K)) m := by
          intro x y m hm
          cases x with | mk F x' => cases x' with | mk k x'' =>
            cases y with | mk G y' => cases y' with | mk k' y'' =>
              exact isCoCartesian_of_heq _ rfl (by
                change HEq ((CatFunctor.comp (unstraightenInvFun K) (unstraightenToFun K)).map m) m
                rw [hleft]; rfl) hm
        exact h2 f h1 }

/-! ### Fiber isomorphisms -/

private def fiberGrothendieckIso {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (b : B.Obj) :
    CatIso (FiberCat (Grothendieck.proj F) b) (F.obj b) := by
  let toFun : CatFunctor (FiberCat (Grothendieck.proj F) b) (F.obj b) :=
    { obj := fun x => x.2 ▸ x.1.2
      map := fun {x y} f =>
        by
          cases x with
          | mk px hx =>
            cases px with
            | mk bx xx =>
              cases y with
              | mk py hy =>
                cases py with
                | mk by_ yy =>
                  dsimp [Grothendieck.proj] at hx hy
                  subst bx; subst by_
                  cases f with
                  | mk α hα =>
                    cases α with
                    | mk u φ =>
                      have hu : u = B.id b := hα
                      exact (F.obj b).reidx
                        (by rw [hu]; exact congrArg (fun G => G.down.obj xx) (F.map_id b)) rfl φ
      map_id := fun x => by
        cases x with
        | mk px hx =>
          cases px with
          | mk bx xx =>
            dsimp [Grothendieck.proj] at hx
            subst bx
            exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
      map_comp := fun {x y z} g f => by
        cases x with
        | mk px hx =>
          cases px with
          | mk bx xx =>
            cases y with
            | mk py hy =>
              cases py with
              | mk by_ yy =>
                cases z with
                | mk pz hz =>
                  cases pz with
                  | mk bz zz =>
                    dsimp [Grothendieck.proj] at hx hy hz
                    subst bx; subst by_; subst bz
                    cases g with
                    | mk β hβ =>
                      cases β with
                      | mk v ψ =>
                        cases f with
                        | mk α hα =>
                          cases α with
                          | mk u φ =>
                            have hv : v = B.id b := hβ
                            have hu : u = B.id b := hα
                            cases hv; cases hu
                            apply eq_of_heq
                            have hdom_x : (F.map (B.comp (B.id b) (B.id b))).down.obj xx = xx := by
                              rw [B.id_comp]; exact congrArg (fun G => G.down.obj xx) (F.map_id b)
                            have hL1 := reidx_heq hdom_x rfl
                              ((F.obj b).comp ψ
                                ((F.obj b).reidx
                                  (congrArg (fun G => G.down.obj xx) (F.map_comp (B.id b) (B.id b))).symm rfl
                                  ((F.map (B.id b)).down.map φ)))
                            have hre_φ := reidx_heq
                              (congrArg (fun G => G.down.obj xx) (F.map_comp (B.id b) (B.id b))).symm rfl
                              ((F.map (B.id b)).down.map φ)
                            have hmap_φ : HEq ((F.map (B.id b)).down.map φ) φ := by
                              have hgen : ∀ (M : CatFunctor (F.obj b) (F.obj b))
                                  (_ : M = CatFunctor.id (F.obj b))
                                  (m : (F.obj b).Hom (M.obj xx) yy),
                                  HEq (M.map m) m := by
                                intro M hM m; cases hM; rfl
                              exact hgen (F.map (B.id b)).down (congrArg ULift.down (F.map_id b)) φ
                            have hL2 := comp_heq hdom_x
                              (congrArg (fun G => G.down.obj yy) (F.map_id b)) rfl
                              (HEq.symm (reidx_heq (congrArg (fun G => G.down.obj yy) (F.map_id b)) rfl ψ))
                              (HEq.trans hre_φ (HEq.trans hmap_φ
                                (HEq.symm (reidx_heq (congrArg (fun G => G.down.obj xx) (F.map_id b)) rfl φ))))
                            exact HEq.trans hL1 hL2 }
  let invFun : CatFunctor (F.obj b) (FiberCat (Grothendieck.proj F) b) :=
    { obj := fun x => ⟨⟨b, x⟩, rfl⟩
      map := fun {x y} φ =>
        ⟨⟨B.id b, (F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl φ⟩, rfl⟩
      map_id := fun _ => rfl
      map_comp := fun {x y z} ψ φ => by
        apply Subtype.ext
        refine sigma_heq (B.id_comp (B.id b)).symm ?_
        have hre_ψ := reidx_heq (congrArg (fun G => G.down.obj y) (F.map_id b)).symm rfl ψ
        have hre_φ1 := reidx_heq
          (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b) (B.id b))).symm rfl
          ((F.map (B.id b)).down.map
            ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl φ))
        have hmap_φ1 := map_heq (F.map (B.id b)).down
          (congrArg (fun G => G.down.obj x) (F.map_id b)) rfl
          (reidx_heq (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl φ)
        have hmap_φ2 : HEq ((F.map (B.id b)).down.map φ) φ := by
          have hid : (F.map (B.id b)).down = CatFunctor.id (F.obj b) :=
            congrArg ULift.down (F.map_id b)
          generalize hM : (F.map (B.id b)).down = M
          rw [hM] at hid
          cases hid
          rfl
        have hdom_x : (F.map (B.comp (B.id b) (B.id b))).down.obj x = x := by
          rw [B.id_comp]; exact congrArg (fun G => G.down.obj x) (F.map_id b)
        have hφ_chain : HEq
            ((F.obj b).reidx
              (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b) (B.id b))).symm rfl
              ((F.map (B.id b)).down.map
                ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl φ)))
            φ :=
          HEq.trans hre_φ1 (HEq.trans hmap_φ1 hmap_φ2)
        have hc := comp_heq hdom_x
          (congrArg (fun G => G.down.obj y) (F.map_id b)) rfl
          hre_ψ hφ_chain
        exact HEq.trans (reidx_heq _ rfl _) (HEq.symm hc) }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · refine functor_ext (by
      funext x
      cases x with
      | mk px hx =>
        cases px with
        | mk bx xx =>
          dsimp [Grothendieck.proj] at hx
          subst bx
          rfl) ?_
    intro x y f
    cases x with
    | mk px hx =>
      cases px with
      | mk bx xx =>
        cases y with
        | mk py hy =>
          cases py with
          | mk by_ yy =>
            dsimp [Grothendieck.proj] at hx hy
            subst bx; subst by_
            cases f with
            | mk α hα =>
              cases α with
              | mk u φ =>
                have hu : u = B.id b := hα
                cases hu
                apply heq_of_eq
                apply Subtype.ext
                apply congrArg (Sigma.mk (B.id b))
                exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
  · refine functor_ext rfl ?_
    intro x y φ
    dsimp only [CatFunctor.comp, CatFunctor.id, toFun, invFun]
    exact HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _)

private def fiberIsoOfCoCartIso {E₁ : SmallCat.{u₁}} {E₂ : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    {p₁ : CatFunctor E₁ B} {p₂ : CatFunctor E₂ B}
    (Φ : CoCartIso p₁ p₂) (b : B.Obj) :
    CatIso (FiberCat p₂ b) (FiberCat p₁ b) := by
  have hp_inv : ∀ x : E₂.Obj, p₁.obj (Φ.invFun.obj x) = p₂.obj x :=
    fun x => congrArg (fun G => G.obj x) Φ.comm_inv
  have hp_to : ∀ x : E₁.Obj, p₂.obj (Φ.toFun.obj x) = p₁.obj x :=
    fun x => congrArg (fun G => G.obj x) Φ.comm_to
  have hpmap_inv : ∀ {x y : E₂.Obj} (f : E₂.Hom x y), HEq (p₁.map (Φ.invFun.map f)) (p₂.map f) := by
    intro x y f
    change HEq ((CatFunctor.comp p₁ Φ.invFun).map f) (p₂.map f)
    rw [Φ.comm_inv]
  have hpmap_to : ∀ {x y : E₁.Obj} (f : E₁.Hom x y), HEq (p₂.map (Φ.toFun.map f)) (p₁.map f) := by
    intro x y f
    change HEq ((CatFunctor.comp p₂ Φ.toFun).map f) (p₁.map f)
    rw [Φ.comm_to]
  let toF : CatFunctor (FiberCat p₂ b) (FiberCat p₁ b) :=
    { obj := fun x => ⟨Φ.invFun.obj x.1, (hp_inv x.1).trans x.2⟩
      map := fun {x y} f => ⟨Φ.invFun.map f.1, by
        apply eq_of_heq
        have h1 := reidx_heq ((hp_inv x.1).trans x.2) ((hp_inv y.1).trans y.2) (p₁.map (Φ.invFun.map f.1))
        have h2 := reidx_heq x.2 y.2 (p₂.map f.1)
        exact HEq.trans h1 (HEq.trans (hpmap_inv f.1) (HEq.trans (HEq.symm h2) (heq_of_eq f.2)))⟩
      map_id := fun x => Subtype.ext (Φ.invFun.map_id x.1)
      map_comp := fun g f => Subtype.ext (Φ.invFun.map_comp g.1 f.1) }
  let invF : CatFunctor (FiberCat p₁ b) (FiberCat p₂ b) :=
    { obj := fun x => ⟨Φ.toFun.obj x.1, (hp_to x.1).trans x.2⟩
      map := fun {x y} f => ⟨Φ.toFun.map f.1, by
        apply eq_of_heq
        have h1 := reidx_heq ((hp_to x.1).trans x.2) ((hp_to y.1).trans y.2) (p₂.map (Φ.toFun.map f.1))
        have h2 := reidx_heq x.2 y.2 (p₁.map f.1)
        exact HEq.trans h1 (HEq.trans (hpmap_to f.1) (HEq.trans (HEq.symm h2) (heq_of_eq f.2)))⟩
      map_id := fun x => Subtype.ext (Φ.toFun.map_id x.1)
      map_comp := fun g f => Subtype.ext (Φ.toFun.map_comp g.1 f.1) }
  refine
    { toFun := toF
      invFun := invF
      left_inv := ?_
      right_inv := ?_ }
  · refine functor_ext (by
      funext x
      apply Subtype.ext
      exact congrArg (fun G => G.obj x.1) Φ.right_inv) ?_
    intro x y f
    have hR : HEq (Φ.toFun.map (Φ.invFun.map f.1)) f.1 := by
      change HEq ((CatFunctor.comp Φ.toFun Φ.invFun).map f.1) f.1
      rw [Φ.right_inv]; rfl
    have hsub : ∀ {a₁ a₂ b₁ b₂ : (FiberCat p₂ b).Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (m₁ : (FiberCat p₂ b).Hom a₁ b₁) (m₂ : (FiberCat p₂ b).Hom a₂ b₂),
        HEq m₁.1 m₂.1 → HEq m₁ m₂ := by
      intro a₁ a₂ b₁ b₂ ha hb m₁ m₂ hm
      cases ha; cases hb
      exact heq_of_eq (Subtype.ext (eq_of_heq hm))
    exact hsub (Subtype.ext (congrArg (fun G => G.obj x.1) Φ.right_inv))
      (Subtype.ext (congrArg (fun G => G.obj y.1) Φ.right_inv)) _ _ hR
  · refine functor_ext (by
      funext x
      apply Subtype.ext
      exact congrArg (fun G => G.obj x.1) Φ.left_inv) ?_
    intro x y f
    have hL : HEq (Φ.invFun.map (Φ.toFun.map f.1)) f.1 := by
      change HEq ((CatFunctor.comp Φ.invFun Φ.toFun).map f.1) f.1
      rw [Φ.left_inv]; rfl
    have hsub : ∀ {a₁ a₂ b₁ b₂ : (FiberCat p₁ b).Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (m₁ : (FiberCat p₁ b).Hom a₁ b₁) (m₂ : (FiberCat p₁ b).Hom a₂ b₂),
        HEq m₁.1 m₂.1 → HEq m₁ m₂ := by
      intro a₁ a₂ b₁ b₂ ha hb m₁ m₂ hm
      cases ha; cases hb
      exact heq_of_eq (Subtype.ext (eq_of_heq hm))
    exact hsub (Subtype.ext (congrArg (fun G => G.obj x.1) Φ.left_inv))
      (Subtype.ext (congrArg (fun G => G.obj y.1) Φ.left_inv)) _ _ hL

private def catIsoComp {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {E : SmallCat.{u₃}}
    (i₂ : CatIso D E) (i₁ : CatIso C D) : CatIso C E where
  toFun := CatFunctor.comp i₂.toFun i₁.toFun
  invFun := CatFunctor.comp i₁.invFun i₂.invFun
  left_inv := by
    refine functor_ext (by
      funext x
      have h2 : i₂.invFun.obj (i₂.toFun.obj (i₁.toFun.obj x)) = i₁.toFun.obj x :=
        congrArg (fun G => G.obj (i₁.toFun.obj x)) i₂.left_inv
      have h1 : i₁.invFun.obj (i₁.toFun.obj x) = x :=
        congrArg (fun G => G.obj x) i₁.left_inv
      change i₁.invFun.obj (i₂.invFun.obj (i₂.toFun.obj (i₁.toFun.obj x))) = x
      rw [h2, h1]) ?_
    intro x y f
    have h2 : HEq (i₂.invFun.map (i₂.toFun.map (i₁.toFun.map f))) (i₁.toFun.map f) := by
      change HEq ((CatFunctor.comp i₂.invFun i₂.toFun).map (i₁.toFun.map f)) (i₁.toFun.map f)
      rw [i₂.left_inv]; rfl
    have h1 : HEq (i₁.invFun.map (i₁.toFun.map f)) f := by
      change HEq ((CatFunctor.comp i₁.invFun i₁.toFun).map f) f
      rw [i₁.left_inv]; rfl
    have h2x : i₂.invFun.obj (i₂.toFun.obj (i₁.toFun.obj x)) = i₁.toFun.obj x :=
      congrArg (fun G => G.obj (i₁.toFun.obj x)) i₂.left_inv
    have h2y : i₂.invFun.obj (i₂.toFun.obj (i₁.toFun.obj y)) = i₁.toFun.obj y :=
      congrArg (fun G => G.obj (i₁.toFun.obj y)) i₂.left_inv
    exact HEq.trans (map_heq i₁.invFun h2x h2y h2) h1
  right_inv := by
    refine functor_ext (by
      funext x
      have h1 : i₁.toFun.obj (i₁.invFun.obj (i₂.invFun.obj x)) = i₂.invFun.obj x :=
        congrArg (fun G => G.obj (i₂.invFun.obj x)) i₁.right_inv
      have h2 : i₂.toFun.obj (i₂.invFun.obj x) = x :=
        congrArg (fun G => G.obj x) i₂.right_inv
      change i₂.toFun.obj (i₁.toFun.obj (i₁.invFun.obj (i₂.invFun.obj x))) = x
      rw [h1, h2]) ?_
    intro x y f
    have h1 : HEq (i₁.toFun.map (i₁.invFun.map (i₂.invFun.map f))) (i₂.invFun.map f) := by
      change HEq ((CatFunctor.comp i₁.toFun i₁.invFun).map (i₂.invFun.map f)) (i₂.invFun.map f)
      rw [i₁.right_inv]; rfl
    have h2 : HEq (i₂.toFun.map (i₂.invFun.map f)) f := by
      change HEq ((CatFunctor.comp i₂.toFun i₂.invFun).map f) f
      rw [i₂.right_inv]; rfl
    have h1x : i₁.toFun.obj (i₁.invFun.obj (i₂.invFun.obj x)) = i₂.invFun.obj x :=
      congrArg (fun G => G.obj (i₂.invFun.obj x)) i₁.right_inv
    have h1y : i₁.toFun.obj (i₁.invFun.obj (i₂.invFun.obj y)) = i₂.invFun.obj y :=
      congrArg (fun G => G.obj (i₂.invFun.obj y)) i₁.right_inv
    exact HEq.trans (map_heq i₂.toFun h1x h1y h1) h2

/-! ### Part 4: Non-degenerate concrete instance over `WalkingArrow` -/

private def unitSmallCat : SmallCat.{0} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def constUnitFunctor : CatFunctor WalkingArrow (CatCat.{0}) where
  obj _ := unitSmallCat
  map _ := ULift.up (CatFunctor.id unitSmallCat)
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem walkingArrow_witness :
    ∃ (p q₁ q₂ : (Grothendieck (EvalFunctor WalkingArrow)).Obj)
      (φ₁ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₁)
      (φ₂ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₂),
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₁ ∧
      IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₁ ∧
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₂ ∧
      ¬ IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₂ := by
  let p : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(constUnitFunctor, false), PUnit.unit⟩
  let q₁ : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(constUnitFunctor, false), PUnit.unit⟩
  let q₂ : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(constUnitFunctor, true), PUnit.unit⟩
  let φ₁ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₁ :=
    ⟨(CatNatTrans.id constUnitFunctor, WalkingArrow.id false), PUnit.unit⟩
  let φ₂ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₂ :=
    ⟨(CatNatTrans.id constUnitFunctor, ⟨Or.inl rfl⟩), PUnit.unit⟩
  refine ⟨p, q₁, q₂, φ₁, φ₂, ?_, ?_, ?_, ?_⟩
  · exact (grothendieck_isCoCartesian_iff (EvalFunctor WalkingArrow) φ₁).2 (isIso_id (C := unitSmallCat) PUnit.unit)
  · exact (fubini_cocart_iff (EvalFunctor WalkingArrow) φ₁).2
      ⟨isIso_id (C := WalkingArrow) false, isIso_id (C := unitSmallCat) PUnit.unit⟩
  · exact (grothendieck_isCoCartesian_iff (EvalFunctor WalkingArrow) φ₂).2 (isIso_id (C := unitSmallCat) PUnit.unit)
  · intro hc
    have hiso := ((fubini_cocart_iff (EvalFunctor WalkingArrow) φ₂).1 hc).1
    rcases hiso with ⟨g, _, _⟩
    cases g.down with
    | inl h => cases h
    | inr h => cases h

/-! ### Final assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_504671.main := by
  refine ⟨?_, ?_, ?_, walkingArrow_witness⟩
  · -- Part 1: General iterated unstraightening (Fubini) theorem
    intro A K E
    refine ⟨grothendieck_isCoCartesianFibration (CurriedGrothendieck E),
      isCoCartesianFibration_comp (Grothendieck.proj E) (ProdCat.fst A K)
        (grothendieck_isCoCartesianFibration E) (prodCat_fst_isCoCartesianFibration A K),
      ⟨fubiniCoCartIso E, functor_ext rfl (fun _ => HEq.rfl)⟩,
      fun α => fubini_cocart_iff E α⟩
  · -- Part 2: Direct answer to MO 504671
    intro K
    refine ⟨grothendieck_isCoCartesianFibration (UnstraightenFunctor K),
      isCoCartesianFibration_comp (Grothendieck.proj (EvalFunctor K))
        (ProdCat.fst (FunCat K CatCat) K)
        (grothendieck_isCoCartesianFibration (EvalFunctor K))
        (prodCat_fst_isCoCartesianFibration _ K),
      ⟨unstraightenCoCartIso K, functor_ext rfl (fun _ => HEq.rfl)⟩, ?_⟩
    intro F
    refine ⟨⟨fiberGrothendieckIso (UnstraightenFunctor K) F⟩,
      ⟨catIsoComp (fiberGrothendieckIso (UnstraightenFunctor K) F)
        (fiberIsoOfCoCartIso (unstraightenCoCartIso K) F)⟩⟩
  · -- Part 3: Composition and characterization
    exact ⟨fun p q hp hq => isCoCartesianFibration_comp p q hp hq,
      fun {_} F {_ _} α => grothendieck_isCoCartesian_iff F α⟩
