import OMAStatements.S_mo_472789

namespace OMA.S_mo_472789

/-! ## 1. Auxiliary Torsor Division and Fppf-Separatedness -/

private noncomputable def torsorDiv {S : SiteData} {G : GroupSheaf S} {T U : S.Obj}
    (E : GTorsor G T) {f : S.Hom U T} (x y : E.presheaf.Sect f) : G.Sect U :=
  Classical.choose (E.act_surj x y)

private theorem torsor_act_div {S : SiteData} {G : GroupSheaf S} {T U : S.Obj}
    (E : GTorsor G T) {f : S.Hom U T} (x y : E.presheaf.Sect f) :
    E.act x (torsorDiv E x y) = y :=
  Classical.choose_spec (E.act_surj x y)

private theorem torsor_div_act {S : SiteData} {G : GroupSheaf S} {T U : S.Obj}
    (E : GTorsor G T) {f : S.Hom U T} (x : E.presheaf.Sect f) (a : G.Sect U) :
    torsorDiv E x (E.act x a) = a :=
  E.act_inj x (torsor_act_div E x (E.act x a))

private theorem torsor_div_self {S : SiteData} {G : GroupSheaf S} {T U : S.Obj}
    (E : GTorsor G T) {f : S.Hom U T} (x : E.presheaf.Sect f) :
    torsorDiv E x x = G.one := by
  apply E.act_inj x
  rw [torsor_act_div, E.act_one]

private theorem torsor_div_nat {S : SiteData} {G : GroupSheaf S} {T U V : S.Obj}
    (E : GTorsor G T) {f : S.Hom U T} {g : S.Hom V T}
    (h : S.Hom U V) (hgf : S.comp h g = f) (x y : E.presheaf.Sect g) :
    G.res h (torsorDiv E x y) =
      torsorDiv E (E.presheaf.res h hgf x) (E.presheaf.res h hgf y) := by
  apply E.act_inj (E.presheaf.res h hgf x)
  rw [← E.act_nat h hgf x (torsorDiv E x y), torsor_act_div, torsor_act_div]

private theorem torsor_div_act_right {S : SiteData} {G : GroupSheaf S} {T U : S.Obj}
    (E : GTorsor G T) {f : S.Hom U T} (x y : E.presheaf.Sect f) (a : G.Sect U) :
    torsorDiv E x (E.act y a) = G.mul (torsorDiv E x y) a := by
  apply E.act_inj x
  rw [torsor_act_div, ← E.act_mul, torsor_act_div]

private theorem torsor_fppf_sep {S : SiteData} {G : GroupSheaf S} {T U V : S.Obj}
    (E : GTorsor G T) {f : S.Hom U T} {g : S.Hom V T}
    (u : S.Hom U V) (hug : S.comp u g = f) (hu : S.isFppfCover u)
    {x y : E.presheaf.Sect g}
    (hxy : E.presheaf.res u hug x = E.presheaf.res u hug y) : x = y := by
  have h1 : G.res u (torsorDiv E x y) = G.res u G.one := by
    rw [torsor_div_nat E u hug x y, hxy, torsor_div_self, G.res_one]
  have h2 : torsorDiv E x y = G.one := G.sheaf_sep u (torsorDiv E x y) G.one hu h1
  have h3 := torsor_act_div E x y
  rw [h2, E.act_one] at h3
  exact h3

private theorem localTorsorMor_ext {S : SiteData} {G : GroupSheaf S} {T U : S.Obj}
    {E₁ E₂ : GTorsor G T} {f : S.Hom U T} {φ ψ : LocalTorsorMor E₁ E₂ f}
    (h : ∀ {W : S.Obj} (k : S.Hom W U) {kf : S.Hom W T} (hkf : S.comp k f = kf)
      (x : E₁.presheaf.Sect kf), φ.map k hkf x = ψ.map k hkf x) : φ = ψ := by
  cases φ with
  | mk m1 n1 a1 =>
    cases ψ with
    | mk m2 n2 a2 =>
      have hm : @m1 = @m2 := by
        funext W k kf hkf x
        exact h k hkf x
      subst hm
      rfl

/-! ## 2. Presheaf Isomorphism Combinators -/

private def presheafIso_symm {S : SiteData} {T : S.Obj} {F₁ F₂ : Presheaf S T}
    (e : PresheafIso F₁ F₂) : PresheafIso F₂ F₁ where
  toFun := e.invFun
  invFun := e.toFun
  toFun_nat := e.invFun_nat
  invFun_nat := e.toFun_nat
  left_inv := e.right_inv
  right_inv := e.left_inv

private def presheafIso_trans {S : SiteData} {T : S.Obj} {F₁ F₂ F₃ : Presheaf S T}
    (e₁ : PresheafIso F₁ F₂) (e₂ : PresheafIso F₂ F₃) : PresheafIso F₁ F₃ where
  toFun := fun f x => e₂.toFun f (e₁.toFun f x)
  invFun := fun f z => e₁.invFun f (e₂.invFun f z)
  toFun_nat := fun h hgf x => by rw [e₁.toFun_nat h hgf x, e₂.toFun_nat h hgf]
  invFun_nat := fun h hgf z => by rw [e₂.invFun_nat h hgf z, e₁.invFun_nat h hgf]
  left_inv := fun f x => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun f z => by rw [e₁.right_inv, e₂.right_inv]

private def pullback_id_iso {S : SiteData} {T : S.Obj} (F : Presheaf S T) :
    PresheafIso F (pullbackPresheaf F (S.id T)) where
  toFun := fun {U} f x => F.res (S.id U) (by rw [S.id_comp, S.comp_id]) x
  invFun := fun {U} f y => F.res (S.id U) (by rw [S.id_comp, S.comp_id]) y
  toFun_nat := fun {U V} {f g} h hgf x => by
    dsimp only [pullbackPresheaf]
    rw [F.res_comp, F.res_comp]
    congr 1
    rw [S.id_comp, S.comp_id]
  invFun_nat := fun {U V} {f g} h hgf y => by
    dsimp only [pullbackPresheaf] at y ⊢
    rw [F.res_comp, F.res_comp]
    congr 1
    rw [S.id_comp, S.comp_id]
  left_inv := fun {U} f x => by
    rw [F.res_comp]
    have hid : S.comp (S.id U) (S.id U) = S.id U := S.id_comp (S.id U)
    simpa only [hid] using F.res_id x
  right_inv := fun {U} f y => by
    dsimp only [pullbackPresheaf] at y ⊢
    rw [F.res_comp]
    have hid : S.comp (S.id U) (S.id U) = S.id U := S.id_comp (S.id U)
    simpa only [hid] using F.res_id y

private def groupPresheaf_pullback_iso {S : SiteData} (G : GroupSheaf S)
    {T' T : S.Obj} (u : S.Hom T' T) :
    PresheafIso (groupPresheaf G T') (pullbackPresheaf (groupPresheaf G T) u) where
  toFun := fun _ x => x
  invFun := fun _ x => x
  toFun_nat := fun _ _ _ => rfl
  invFun_nat := fun _ _ _ => rfl
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

/-! ## 3. Trivialization of `Isom_T(E₁, E₂)` Over a Common Trivializing Cover -/

private noncomputable def pullback_isom_iso_group {S : SiteData} {G : GroupSheaf S}
    {T' T : S.Obj} (E₁ E₂ : GTorsor G T) (u : S.Hom T' T)
    (e₁ : E₁.presheaf.Sect u) (e₂ : E₂.presheaf.Sect u) :
    PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G T') where
  toFun := fun {U} f φ =>
    let x₁ : E₁.presheaf.Sect (S.comp f u) := E₁.presheaf.res f rfl e₁
    let x₂ : E₂.presheaf.Sect (S.comp f u) := E₂.presheaf.res f rfl e₂
    torsorDiv E₂ x₂ (φ.map (S.id U) (S.id_comp (S.comp f u)) x₁)
  invFun := fun {U} f a =>
    { map := fun {W} k {kf} hkf x =>
        have hku : S.comp (S.comp k f) u = kf := by rw [S.comp_assoc, hkf]
        let y₁ : E₁.presheaf.Sect kf := E₁.presheaf.res (S.comp k f) hku e₁
        let y₂ : E₂.presheaf.Sect kf := E₂.presheaf.res (S.comp k f) hku e₂
        E₂.act y₂ (G.mul (G.res k a) (torsorDiv E₁ y₁ x))
      map_nat := by
        intro W₁ W₂ k₁ k₂ kf₁ kf₂ m hmk hkf₁ hkf₂ x
        dsimp only [groupPresheaf] at a
        have hku₁ : S.comp (S.comp k₁ f) u = kf₁ := by rw [S.comp_assoc, hkf₁]
        have hku₂ : S.comp (S.comp k₂ f) u = kf₂ := by rw [S.comp_assoc, hkf₂]
        have hm : S.comp m kf₂ = kf₁ := by rw [← hkf₂, ← S.comp_assoc, hmk, hkf₁]
        have hm1 : S.comp m (S.comp k₂ f) = S.comp k₁ f := by rw [← S.comp_assoc, hmk]
        have hga : G.res (S.comp m k₂) a = G.res k₁ a := congrArg (fun t => G.res t a) hmk
        rw [E₂.act_nat m hm, G.res_mul, G.res_comp, hga, torsor_div_nat E₁ m hm,
            E₁.presheaf.res_comp, E₂.presheaf.res_comp]
        have hy₁ : E₁.presheaf.res (S.comp m (S.comp k₂ f)) (by rw [S.comp_assoc, hku₂, hm]) e₁ =
            E₁.presheaf.res (S.comp k₁ f) hku₁ e₁ := by
          congr 1
        have hy₂ : E₂.presheaf.res (S.comp m (S.comp k₂ f)) (by rw [S.comp_assoc, hku₂, hm]) e₂ =
            E₂.presheaf.res (S.comp k₁ f) hku₁ e₂ := by
          congr 1
        rw [hy₁, hy₂]
      map_act := by
        intro W k kf hkf x b
        dsimp only
        rw [torsor_div_act_right, ← G.mul_assoc, ← E₂.act_mul] }
  toFun_nat := by
    intro U V f g h hgf φ
    dsimp only [pullbackPresheaf, isomPresheaf, resLocalTorsorMor, groupPresheaf]
    have h1 : S.comp h (S.comp g u) = S.comp f u := by rw [← S.comp_assoc, hgf]
    rw [torsor_div_nat E₂ h h1]
    have hx₂ : E₂.presheaf.res h h1 (E₂.presheaf.res g rfl e₂) = E₂.presheaf.res f rfl e₂ := by
      rw [E₂.presheaf.res_comp]
      congr 1
    have hx₁ : E₁.presheaf.res h h1 (E₁.presheaf.res g rfl e₁) = E₁.presheaf.res f rfl e₁ := by
      rw [E₁.presheaf.res_comp]
      congr 1
    have hnat := φ.map_nat (k₁ := S.comp (S.id U) h) (k₂ := S.id V) h
      (by rw [S.comp_id, S.id_comp])
      (by rw [S.comp_assoc, h1, S.id_comp])
      (S.id_comp (S.comp g u))
      (E₁.presheaf.res g rfl e₁)
    rw [hx₂, ← hnat, hx₁]
  invFun_nat := by
    intro U V f g h hgf a
    dsimp only [pullbackPresheaf, isomPresheaf, resLocalTorsorMor, groupPresheaf] at a ⊢
    apply localTorsorMor_ext
    intro W k kf hkf x
    dsimp only
    have h1 : S.comp k (S.comp h g) = S.comp k f := by rw [hgf]
    have h2 : S.comp (S.comp k h) g = S.comp k f := by rw [S.comp_assoc, hgf]
    rw [G.res_comp]
    have hy₁ : E₁.presheaf.res (S.comp (S.comp k h) g) (by rw [h2, S.comp_assoc, hkf]) e₁ =
        E₁.presheaf.res (S.comp k f) (by rw [S.comp_assoc, hkf]) e₁ := by
      congr 1
    have hy₂ : E₂.presheaf.res (S.comp (S.comp k h) g) (by rw [h2, S.comp_assoc, hkf]) e₂ =
        E₂.presheaf.res (S.comp k f) (by rw [S.comp_assoc, hkf]) e₂ := by
      congr 1
    rw [hy₁, hy₂]
  left_inv := by
    intro U f φ
    dsimp only [pullbackPresheaf, isomPresheaf]
    apply localTorsorMor_ext
    intro W k kf hkf x
    dsimp only
    have hku : S.comp (S.comp k f) u = kf := by rw [S.comp_assoc, hkf]
    let x₁ : E₁.presheaf.Sect (S.comp f u) := E₁.presheaf.res f rfl e₁
    let x₂ : E₂.presheaf.Sect (S.comp f u) := E₂.presheaf.res f rfl e₂
    let y₁ : E₁.presheaf.Sect kf := E₁.presheaf.res (S.comp k f) hku e₁
    let y₂ : E₂.presheaf.Sect kf := E₂.presheaf.res (S.comp k f) hku e₂
    have hy₁ : E₁.presheaf.res k hkf x₁ = y₁ := by
      change E₁.presheaf.res k hkf (E₁.presheaf.res f rfl e₁) = y₁
      rw [E₁.presheaf.res_comp]
    have hy₂ : E₂.presheaf.res k hkf x₂ = y₂ := by
      change E₂.presheaf.res k hkf (E₂.presheaf.res f rfl e₂) = y₂
      rw [E₂.presheaf.res_comp]
    have hnat := φ.map_nat (k₁ := k) (k₂ := S.id U) k (S.comp_id k) hkf
      (S.id_comp (S.comp f u)) x₁
    rw [hy₁] at hnat
    have hstep : E₂.act y₂ (G.res k (torsorDiv E₂ x₂ (φ.map (S.id U) (S.id_comp (S.comp f u)) x₁))) =
        φ.map k hkf y₁ := by
      rw [← hy₂, ← E₂.act_nat k hkf x₂, torsor_act_div, ← hnat]
    rw [← E₂.act_mul, hstep, ← φ.map_act k hkf y₁ (torsorDiv E₁ y₁ x), torsor_act_div]
  right_inv := by
    intro U f a
    dsimp only [groupPresheaf] at a ⊢
    have hid₁ : E₁.presheaf.res (S.comp (S.id U) f) (by rw [S.comp_assoc, S.id_comp]) e₁ =
        E₁.presheaf.res f rfl e₁ := by
      congr 1
      exact S.id_comp f
    have hid₂ : E₂.presheaf.res (S.comp (S.id U) f) (by rw [S.comp_assoc, S.id_comp]) e₂ =
        E₂.presheaf.res f rfl e₂ := by
      congr 1
      exact S.id_comp f
    rw [hid₁, hid₂, torsor_div_self, G.res_id, G.mul_one, torsor_div_act]

private noncomputable def trivial_isom_iso_group {S : SiteData} (G : GroupSheaf S) (T : S.Obj) :
    PresheafIso (isomPresheaf (trivialTorsor G T) (trivialTorsor G T)) (groupPresheaf G T) :=
  presheafIso_trans
    (pullback_id_iso (isomPresheaf (trivialTorsor G T) (trivialTorsor G T)))
    (pullback_isom_iso_group (trivialTorsor G T) (trivialTorsor G T) (S.id T) G.one G.one)

private theorem fppf_local_trivial_isom {S : SiteData} {G : GroupSheaf S} {T : S.Obj}
    (E₁ E₂ : GTorsor G T) :
    ∃ (T' : S.Obj) (u : S.Hom T' T),
      S.isFppfCover u ∧
      Nonempty (PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G T')) := by
  rcases E₁.fppf_nonempty with ⟨T₁, u₁, hu₁, ⟨e₁⟩⟩
  rcases E₂.fppf_nonempty with ⟨T₂, u₂, hu₂, ⟨e₂⟩⟩
  rcases S.fppf_pullback u₁ u₂ hu₁ with ⟨T', p₁, p₂, hcomm, hp₂⟩
  let u : S.Hom T' T := S.comp p₂ u₂
  have hu : S.isFppfCover u := S.fppf_comp hp₂ hu₂
  let e₁' : E₁.presheaf.Sect u := E₁.presheaf.res p₁ hcomm e₁
  let e₂' : E₂.presheaf.Sect u := E₂.presheaf.res p₂ rfl e₂
  exact ⟨T', u, hu, ⟨pullback_isom_iso_group E₁ E₂ u e₁' e₂'⟩⟩

/-! ## 4. Commutative / Abelian Case: `Isom_T(E₁, E₂)` Is a `G`-Torsor -/

private def actLocalTorsorMor {S : SiteData} {G : GroupSheaf S}
    (hcomm : isCommutativeGroupSheaf G) {T U : S.Obj} {E₁ E₂ : GTorsor G T}
    {f : S.Hom U T} (φ : LocalTorsorMor E₁ E₂ f) (a : G.Sect U) :
    LocalTorsorMor E₁ E₂ f where
  map := fun {_} k {_} hkf x => E₂.act (φ.map k hkf x) (G.res k a)
  map_nat := by
    intro W₁ W₂ k₁ k₂ kf₁ kf₂ m hmk hkf₁ hkf₂ x
    have hm : S.comp m kf₂ = kf₁ := by rw [← hkf₂, ← S.comp_assoc, hmk, hkf₁]
    have hga : G.res (S.comp m k₂) a = G.res k₁ a := congrArg (fun t => G.res t a) hmk
    rw [φ.map_nat m hmk hkf₁ hkf₂ x, E₂.act_nat m hm, G.res_comp, hga]
  map_act := by
    intro W k kf hkf x b
    rw [φ.map_act k hkf x b, E₂.act_mul, E₂.act_mul, hcomm W b (G.res k a)]

private noncomputable def commutative_isom_torsor {S : SiteData} {G : GroupSheaf S}
    (hcomm : isCommutativeGroupSheaf G) {T : S.Obj} (E₁ E₂ : GTorsor G T) :
    GTorsor G T where
  presheaf := isomPresheaf E₁ E₂
  act := fun φ a => actLocalTorsorMor hcomm φ a
  act_one := by
    intro U f φ
    apply localTorsorMor_ext
    intro W k kf hkf x
    dsimp only [actLocalTorsorMor]
    rw [G.res_one, E₂.act_one]
  act_mul := by
    intro U f φ a b
    apply localTorsorMor_ext
    intro W k kf hkf x
    dsimp only [actLocalTorsorMor]
    rw [E₂.act_mul, G.res_mul]
  act_nat := by
    intro U V f g h hgf φ a
    apply localTorsorMor_ext
    intro W k kf hkf x
    dsimp only [isomPresheaf, resLocalTorsorMor, actLocalTorsorMor]
    rw [G.res_comp]
  act_inj := by
    intro U f φ a b hab
    rcases E₁.fppf_nonempty with ⟨T₁, u₁, hu₁, ⟨e₁⟩⟩
    rcases S.fppf_pullback u₁ f hu₁ with ⟨U', p₁, v, hsq, hv⟩
    let x : E₁.presheaf.Sect (S.comp v f) := E₁.presheaf.res p₁ hsq e₁
    have hval : (actLocalTorsorMor hcomm φ a).map v rfl x =
        (actLocalTorsorMor hcomm φ b).map v rfl x := by
      rw [hab]
    dsimp only [actLocalTorsorMor] at hval
    exact G.sheaf_sep v a b hv (E₂.act_inj (φ.map v rfl x) hval)
  act_surj := by
    intro U f φ ψ
    rcases E₁.fppf_nonempty with ⟨T₁, u₁, hu₁, ⟨e₁⟩⟩
    rcases S.fppf_pullback u₁ f hu₁ with ⟨U', p₁, v, hsq, hv⟩
    let x : E₁.presheaf.Sect (S.comp v f) := E₁.presheaf.res p₁ hsq e₁
    let s : G.Sect U' := torsorDiv E₂ (φ.map v rfl x) (ψ.map v rfl x)
    have hcocycle : ∀ {W : S.Obj} (q₁ q₂ : S.Hom W U'),
        S.comp q₁ v = S.comp q₂ v → G.res q₁ s = G.res q₂ s := by
      intro W q₁ q₂ hq
      have hq1f : S.comp q₁ (S.comp v f) = S.comp (S.comp q₁ v) f := (S.comp_assoc q₁ v f).symm
      have hq2f : S.comp q₂ (S.comp v f) = S.comp (S.comp q₁ v) f := by
        rw [← S.comp_assoc, hq]
      let x₁ : E₁.presheaf.Sect (S.comp (S.comp q₁ v) f) := E₁.presheaf.res q₁ hq1f x
      let x₂ : E₁.presheaf.Sect (S.comp (S.comp q₁ v) f) := E₁.presheaf.res q₂ hq2f x
      have hφ1 : E₂.presheaf.res q₁ hq1f (φ.map v rfl x) = φ.map (S.comp q₁ v) rfl x₁ :=
        (φ.map_nat q₁ rfl rfl rfl x).symm
      have hψ1 : E₂.presheaf.res q₁ hq1f (ψ.map v rfl x) = ψ.map (S.comp q₁ v) rfl x₁ :=
        (ψ.map_nat q₁ rfl rfl rfl x).symm
      have hφ2 : E₂.presheaf.res q₂ hq2f (φ.map v rfl x) = φ.map (S.comp q₁ v) rfl x₂ :=
        (φ.map_nat q₂ hq.symm rfl rfl x).symm
      have hψ2 : E₂.presheaf.res q₂ hq2f (ψ.map v rfl x) = ψ.map (S.comp q₁ v) rfl x₂ :=
        (ψ.map_nat q₂ hq.symm rfl rfl x).symm
      rw [torsor_div_nat E₂ q₁ hq1f, hφ1, hψ1, torsor_div_nat E₂ q₂ hq2f, hφ2, hψ2]
      rcases E₁.act_surj x₁ x₂ with ⟨c, hc⟩
      rw [← hc, φ.map_act, ψ.map_act]
      apply E₂.act_inj (E₂.act (φ.map (S.comp q₁ v) rfl x₁) c)
      rw [torsor_act_div, E₂.act_mul, hcomm W c _, ← E₂.act_mul, torsor_act_div]
    rcases G.sheaf_glue v s hv hcocycle with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply localTorsorMor_ext
    intro W k kf hkf y
    dsimp only [actLocalTorsorMor]
    rcases S.fppf_pullback v k hv with ⟨W', r₁, r₂, hr, hr₂⟩
    have hrf : S.comp r₂ kf = S.comp (S.comp r₂ k) f := by rw [S.comp_assoc, hkf]
    have hr1f : S.comp r₁ (S.comp v f) = S.comp (S.comp r₂ k) f := by
      rw [← S.comp_assoc, hr]
    apply torsor_fppf_sep E₂ r₂ hrf hr₂
    rw [E₂.act_nat r₂ hrf, G.res_comp]
    have hφy : E₂.presheaf.res r₂ hrf (φ.map k hkf y) =
        φ.map (S.comp r₂ k) rfl (E₁.presheaf.res r₂ hrf y) :=
      (φ.map_nat r₂ rfl rfl hkf y).symm
    have hψy : E₂.presheaf.res r₂ hrf (ψ.map k hkf y) =
        ψ.map (S.comp r₂ k) rfl (E₁.presheaf.res r₂ hrf y) :=
      (ψ.map_nat r₂ rfl rfl hkf y).symm
    rw [hφy, hψy]
    let x' : E₁.presheaf.Sect (S.comp (S.comp r₂ k) f) := E₁.presheaf.res r₁ hr1f x
    rcases E₁.act_surj x' (E₁.presheaf.res r₂ hrf y) with ⟨c, hc⟩
    rw [← hc, φ.map_act, ψ.map_act, E₂.act_mul, hcomm W' c (G.res (S.comp r₂ k) a), ← E₂.act_mul]
    have ha' : G.res (S.comp r₂ k) a = G.res r₁ s := by
      rw [← hr, ← G.res_comp, ha]
    rw [ha']
    have hφx : φ.map (S.comp r₂ k) rfl x' = E₂.presheaf.res r₁ hr1f (φ.map v rfl x) :=
      φ.map_nat r₁ hr rfl rfl x
    have hψx : ψ.map (S.comp r₂ k) rfl x' = E₂.presheaf.res r₁ hr1f (ψ.map v rfl x) :=
      ψ.map_nat r₁ hr rfl rfl x
    rw [hφx, hψx, ← E₂.act_nat r₁ hr1f, torsor_act_div]
  fppf_nonempty := by
    rcases fppf_local_trivial_isom E₁ E₂ with ⟨T', u, hu, ⟨iso⟩⟩
    have φ0 : LocalTorsorMor E₁ E₂ (S.comp (S.id T') u) := iso.invFun (S.id T') G.one
    exact ⟨T', u, hu, ⟨resLocalTorsorMor (S.id T') (by rw [S.id_comp, S.id_comp]) φ0⟩⟩

/-! ## 5. Main Equivalence and Assembly -/

private theorem separatedBG_iff_properG {S : SiteData} (P : ProperNotion S) (G : GroupSheaf S) :
    isSeparatedBG P G ↔ P.isProper S.base (groupPresheaf G S.base) := by
  constructor
  · intro hsep
    have htriv := hsep S.base (trivialTorsor G S.base) (trivialTorsor G S.base)
    exact P.proper_of_iso (presheafIso_symm (trivial_isom_iso_group G S.base)) htriv
  · intro hG T E₁ E₂
    rcases fppf_local_trivial_isom E₁ E₂ with ⟨T', u, hu, ⟨iso⟩⟩
    have hbase : P.isProper T' (pullbackPresheaf (groupPresheaf G S.base) (S.toBase T')) :=
      P.proper_base_change (S.toBase T') (groupPresheaf G S.base) hG
    have hGT' : P.isProper T' (groupPresheaf G T') :=
      P.proper_of_iso (groupPresheaf_pullback_iso G (S.toBase T')) hbase
    have hpull : P.isProper T' (pullbackPresheaf (isomPresheaf E₁ E₂) u) :=
      P.proper_of_iso iso hGT'
    exact P.proper_fppf_local u (isomPresheaf E₁ E₂) hu hpull

theorem main_proof :
    ∀ (S : SiteData) (P : ProperNotion S) (G : GroupSheaf S),
      (∀ (T : S.Obj),
        Nonempty (PresheafIso
          (isomPresheaf (trivialTorsor G T) (trivialTorsor G T))
          (groupPresheaf G T))) ∧
      (∀ (T : S.Obj) (E₁ E₂ : GTorsor G T),
        ∃ (T' : S.Obj) (u : S.Hom T' T),
          S.isFppfCover u ∧
          Nonempty (PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G T'))) ∧
      (isCommutativeGroupSheaf G →
        ∀ (T : S.Obj) (E₁ E₂ : GTorsor G T),
          ∃ (I : GTorsor G T), I.presheaf = isomPresheaf E₁ E₂) ∧
      (isSeparatedBG P G ↔ P.isProper S.base (groupPresheaf G S.base)) ∧
      (isAbelianVariety P G →
        isSeparatedBG P G ∧
        ∀ (T : S.Obj) (E₁ E₂ : GTorsor G T),
          P.isProper T (isomPresheaf E₁ E₂) ∧
          ∃ (I : GTorsor G T), I.presheaf = isomPresheaf E₁ E₂) := by
  intro S P G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T
    exact ⟨trivial_isom_iso_group G T⟩
  · intro T E₁ E₂
    exact fppf_local_trivial_isom E₁ E₂
  · intro hcomm T E₁ E₂
    exact ⟨commutative_isom_torsor hcomm E₁ E₂, rfl⟩
  · exact separatedBG_iff_properG P G
  · intro ⟨hcomm, hprop⟩
    have hsep : isSeparatedBG P G := (separatedBG_iff_properG P G).mpr hprop
    refine ⟨hsep, ?_⟩
    intro T E₁ E₂
    exact ⟨hsep T E₁ E₂, commutative_isom_torsor hcomm E₁ E₂, rfl⟩

end OMA.S_mo_472789

theorem OMA.solution : type_of% @OMA.S_mo_472789.main := OMA.S_mo_472789.main_proof
