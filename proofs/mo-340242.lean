import OMAStatements.S_mo_340242

namespace OMA.S_mo_340242

/-! ## 1. Separatedness and Étale-Cover Descent of `G`-Torsors -/

private theorem torsor_toGen_inj {E : EtSiteData} {G : AbelianSchemeData E}
    (T : EtaleGTorsor G) {V : E.Obj} {s₁ s₂ : T.Sect V}
    (h : T.toGen s₁ = T.toGen s₂) : s₁ = s₂ := by
  rcases T.act_surj s₁ s₂ with ⟨a, ha⟩
  have h1 : T.genAct (T.toGen s₁) (G.toGen a) = T.genAct (T.toGen s₁) G.genOne := by
    rw [← T.toGen_act s₁ a, ha, ← h, T.genAct_one]
  have h2 : G.toGen a = G.toGen G.one := by
    rw [G.toGen_one]
    exact T.genAct_inj (T.toGen s₁) h1
  have h3 : a = G.one := G.toGen_inj h2
  rw [← ha, h3, T.act_one]

private theorem torsor_res_etale_inj {E : EtSiteData} {G : AbelianSchemeData E}
    (T : EtaleGTorsor G) {U V : E.Obj} (u : E.Hom U V) (hu : E.isEtaleCover u)
    {s₁ s₂ : T.Sect V} (h : T.res u s₁ = T.res u s₂) : s₁ = s₂ := by
  rcases T.act_surj s₁ s₂ with ⟨a, ha⟩
  have h1 : T.act (T.res u s₁) (G.res u a) = T.act (T.res u s₁) G.one := by
    rw [← T.act_nat u s₁ a, ha, ← h, T.act_one]
  have h2 : G.res u a = G.res u G.one := by
    rw [G.res_one]
    exact T.act_inj (T.res u s₁) h1
  have h3 : a = G.one := G.res_etale_inj u hu h2
  rw [← ha, h3, T.act_one]

private theorem torsor_etale_nonempty_over {E : EtSiteData} {G : AbelianSchemeData E}
    (T : EtaleGTorsor G) (V : E.Obj) :
    ∃ (U : E.Obj) (u : E.Hom U V), E.isEtaleCover u ∧ Nonempty (T.Sect U) := by
  rcases T.etale_nonempty with ⟨U0, u0, hu0, ⟨e0⟩⟩
  rcases E.etale_pullback u0 (E.toBase V) hu0 with ⟨U, p1, u, _, hu⟩
  exact ⟨U, u, hu, ⟨T.res p1 e0⟩⟩

/-! ## 2. Unique Extension of Generic Sections (Main Theorem) -/

private theorem torsor_extend_generic {E : EtSiteData} {G : AbelianSchemeData E}
    (T : EtaleGTorsor G) (V : E.Obj) (sη : T.GenSect V) :
    ∃ s : T.Sect V, T.toGen s = sη ∧ ∀ s' : T.Sect V, T.toGen s' = sη → s' = s := by
  rcases torsor_etale_nonempty_over T V with ⟨U, u, hu, ⟨e⟩⟩
  -- Compare pullback of sη with e on η_U to get a rational map η_U → G
  rcases T.genAct_surj (T.toGen e) (T.genRes u sη) with ⟨gη, hgη⟩
  -- Apply Weil's extension theorem for the abelian scheme G on the smooth cover U
  rcases G.weil_ext gη with ⟨gU, hgU⟩
  let sU : T.Sect U := T.act e gU
  have hsU_gen : T.toGen sU = T.genRes u sη := by
    change T.toGen (T.act e gU) = T.genRes u sη
    rw [T.toGen_act, hgU, hgη]
  -- Verify descent cocycle on U ×_V U using separatedness of T
  have hdesc : ∀ {W : E.Obj} (p1 p2 : E.Hom W U),
      E.comp p1 u = E.comp p2 u → T.res p1 sU = T.res p2 sU := by
    intro W p1 p2 hp
    apply torsor_toGen_inj T
    rw [← T.toGen_nat p1 sU, ← T.toGen_nat p2 sU, hsU_gen,
        T.genRes_comp, T.genRes_comp, hp]
  -- Descend sU from U to V via étale sheaf gluing
  rcases T.sheaf_glue u sU hu hdesc with ⟨s, hs⟩
  -- Check that s restricts to sη on η_V (via separatedness on the étale cover U → V)
  have hs_gen : T.toGen s = sη := by
    rcases T.genAct_surj (T.toGen s) sη with ⟨aη, haη⟩
    rcases G.weil_ext aη with ⟨aV, haV⟩
    have hs_eq : T.res u (T.act s aV) = T.res u s := by
      apply torsor_toGen_inj T
      rw [← T.toGen_nat u (T.act s aV), T.toGen_act, haV, haη, hs, hsU_gen]
    have hs_act : T.act s aV = s := torsor_res_etale_inj T u hu hs_eq
    have haV_one : aV = G.one := by
      apply T.act_inj s
      rw [hs_act, T.act_one]
    rw [← haη, ← haV, haV_one, G.toGen_one, T.genAct_one]
  refine ⟨s, hs_gen, ?_⟩
  intro s' hs'
  exact torsor_toGen_inj T (hs'.trans hs_gen.symm)

private theorem torsor_split_iff {E : EtSiteData} {G : AbelianSchemeData E}
    (T : EtaleGTorsor G) :
    Nonempty (T.Sect E.base) ↔ Nonempty (T.GenSect E.base) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨T.toGen s⟩
  · rintro ⟨sη⟩
    rcases torsor_extend_generic T E.base sη with ⟨s, _, _⟩
    exact ⟨s⟩

/-! ## 3. Injectivity on Torsor Classes (`H^1_et(S, G) → H^1_et(η, G)`) -/

private theorem generic_torsor_mor_inj {E : EtSiteData} {G : AbelianSchemeData E}
    {T₁ T₂ : EtaleGTorsor G} (φ : GenericTorsorMor T₁ T₂) {V : E.Obj}
    {x₁ x₂ : T₁.GenSect V} (h : φ.map x₁ = φ.map x₂) : x₁ = x₂ := by
  rcases T₁.genAct_surj x₁ x₂ with ⟨a, ha⟩
  have h1 : T₂.genAct (φ.map x₁) a = T₂.genAct (φ.map x₁) G.genOne := by
    rw [← φ.map_act x₁ a, ha, ← h, T₂.genAct_one]
  have h2 : a = G.genOne := T₂.genAct_inj (φ.map x₁) h1
  rw [← ha, h2, T₁.genAct_one]

private theorem generic_torsor_mor_lift {E : EtSiteData} {G : AbelianSchemeData E}
    (T₁ T₂ : EtaleGTorsor G) (φ : GenericTorsorMor T₁ T₂) :
    (∀ (V : E.Obj) (x : T₁.Sect V), ∃ y : T₂.Sect V,
      T₂.toGen y = φ.map (T₁.toGen x) ∧
      ∀ y' : T₂.Sect V, T₂.toGen y' = φ.map (T₁.toGen x) → y' = y) ∧
    (∀ (V : E.Obj) (y : T₂.Sect V), ∃ x : T₁.Sect V,
      T₂.toGen y = φ.map (T₁.toGen x) ∧
      ∀ x' : T₁.Sect V, T₂.toGen y = φ.map (T₁.toGen x') → x' = x) ∧
    (∀ (U V : E.Obj) (f : E.Hom U V) (x : T₁.Sect V) (y : T₂.Sect V),
      T₂.toGen y = φ.map (T₁.toGen x) →
      T₂.toGen (T₂.res f y) = φ.map (T₁.toGen (T₁.res f x))) ∧
    (∀ (V : E.Obj) (x : T₁.Sect V) (y : T₂.Sect V) (a : G.Sect V),
      T₂.toGen y = φ.map (T₁.toGen x) →
      T₂.toGen (T₂.act y a) = φ.map (T₁.toGen (T₁.act x a))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V x
    exact torsor_extend_generic T₂ V (φ.map (T₁.toGen x))
  · intro V y
    rcases torsor_etale_nonempty_over T₁ V with ⟨U, u, hu, ⟨e₁⟩⟩
    rcases T₂.genAct_surj (φ.map (T₁.toGen e₁)) (T₂.genRes u (T₂.toGen y)) with ⟨aη, haη⟩
    rcases G.weil_ext aη with ⟨aU, haU⟩
    let xU : T₁.Sect U := T₁.act e₁ aU
    have hxU : φ.map (T₁.toGen xU) = T₂.genRes u (T₂.toGen y) := by
      change φ.map (T₁.toGen (T₁.act e₁ aU)) = T₂.genRes u (T₂.toGen y)
      rw [T₁.toGen_act, φ.map_act, haU, haη]
    have hdesc : ∀ {W : E.Obj} (p1 p2 : E.Hom W U),
        E.comp p1 u = E.comp p2 u → T₁.res p1 xU = T₁.res p2 xU := by
      intro W p1 p2 hp
      apply torsor_toGen_inj T₁
      apply generic_torsor_mor_inj φ
      rw [← T₁.toGen_nat p1 xU, ← T₁.toGen_nat p2 xU, φ.map_nat, φ.map_nat, hxU,
          T₂.genRes_comp, T₂.genRes_comp, hp]
    rcases T₁.sheaf_glue u xU hu hdesc with ⟨x, hx⟩
    rcases torsor_extend_generic T₂ V (φ.map (T₁.toGen x)) with ⟨y', hy', _⟩
    have hy_eq : T₂.res u y' = T₂.res u y := by
      apply torsor_toGen_inj T₂
      rw [← T₂.toGen_nat u y', ← T₂.toGen_nat u y, hy', ← φ.map_nat, T₁.toGen_nat, hx, hxU]
    have hy'y : y' = y := torsor_res_etale_inj T₂ u hu hy_eq
    have hxy : T₂.toGen y = φ.map (T₁.toGen x) := by
      rw [← hy'y, hy']
    refine ⟨x, hxy, ?_⟩
    intro x' hx'
    apply torsor_toGen_inj T₁
    apply generic_torsor_mor_inj φ
    exact hx'.symm.trans hxy
  · intro U V f x y hxy
    rw [← T₂.toGen_nat f y, hxy, ← φ.map_nat, T₁.toGen_nat]
  · intro V x y a hxy
    rw [T₂.toGen_act, hxy, T₁.toGen_act, φ.map_act]

/-! ## 4. Sharpness: Nodal Rational Curve Counterexample -/

private theorem nodal_counterexample (A : GroupData) (a : A.Carrier) (ha : a ≠ A.one) :
    nodalGenericSection A ∧ ¬ nodalGlobalSection A a := by
  refine ⟨⟨fun _ => A.one⟩, ?_⟩
  rintro ⟨f, hconst, hglue⟩
  have heq : f true = f false := hconst true false
  rw [heq] at hglue
  have h1 : A.mul (A.inv (f false)) (f false) =
      A.mul (A.inv (f false)) (A.mul (f false) a) :=
    congrArg (A.mul (A.inv (f false))) hglue
  rw [A.inv_mul, ← A.mul_assoc, A.inv_mul, A.one_mul] at h1
  exact ha h1.symm

/-! ## 5. Main Proof Assembly -/

theorem main_proof :
    (∀ (E : EtSiteData) (G : AbelianSchemeData E) (T : EtaleGTorsor G),
      (∀ (V : E.Obj) (s₁ s₂ : T.Sect V), T.toGen s₁ = T.toGen s₂ → s₁ = s₂) ∧
      (∀ (V : E.Obj) (sη : T.GenSect V), ∃ s : T.Sect V,
        T.toGen s = sη ∧ ∀ s' : T.Sect V, T.toGen s' = sη → s' = s) ∧
      (Nonempty (T.Sect E.base) ↔ Nonempty (T.GenSect E.base))) ∧
    (∀ (E : EtSiteData) (G : AbelianSchemeData E) (T₁ T₂ : EtaleGTorsor G)
      (φ : GenericTorsorMor T₁ T₂),
      (∀ (V : E.Obj) (x : T₁.Sect V), ∃ y : T₂.Sect V,
        T₂.toGen y = φ.map (T₁.toGen x) ∧
        ∀ y' : T₂.Sect V, T₂.toGen y' = φ.map (T₁.toGen x) → y' = y) ∧
      (∀ (V : E.Obj) (y : T₂.Sect V), ∃ x : T₁.Sect V,
        T₂.toGen y = φ.map (T₁.toGen x) ∧
        ∀ x' : T₁.Sect V, T₂.toGen y = φ.map (T₁.toGen x') → x' = x) ∧
      (∀ (U V : E.Obj) (f : E.Hom U V) (x : T₁.Sect V) (y : T₂.Sect V),
        T₂.toGen y = φ.map (T₁.toGen x) →
        T₂.toGen (T₂.res f y) = φ.map (T₁.toGen (T₁.res f x))) ∧
      (∀ (V : E.Obj) (x : T₁.Sect V) (y : T₂.Sect V) (a : G.Sect V),
        T₂.toGen y = φ.map (T₁.toGen x) →
        T₂.toGen (T₂.act y a) = φ.map (T₁.toGen (T₁.act x a)))) ∧
    (∀ (A : GroupData) (a : A.Carrier), a ≠ A.one →
      nodalGenericSection A ∧ ¬ nodalGlobalSection A a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E G T
    exact ⟨fun _ _ _ h => torsor_toGen_inj T h, torsor_extend_generic T, torsor_split_iff T⟩
  · intro E G T₁ T₂ φ
    exact generic_torsor_mor_lift T₁ T₂ φ
  · exact nodal_counterexample

end OMA.S_mo_340242

theorem OMA.solution : type_of% @OMA.S_mo_340242.main := OMA.S_mo_340242.main_proof
