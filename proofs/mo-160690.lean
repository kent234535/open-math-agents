import OMAStatements.S_mo_160690

open OMA.S_mo_160690

/-! ### Part 1: Hom-Categories `H(x, y)` from a 2-Truncated Quasicategory -/

private theorem cell2_ext {X : TwoTruncatedQuasicat} {x y : X.S0} {f f' : Arrow1 X x y}
    {α β : Cell2 X f f'} (h : α.simp = β.simp) : α = β := by
  cases α; cases β; cases h; rfl

private theorem arrow1_ext {X : TwoTruncatedQuasicat} {x y : X.S0}
    {f g : Arrow1 X x y} (h : f.edge = g.edge) : f = g := by
  cases f; cases g; cases h; rfl

/-- Identity 2-cell `id_f = s¹₁(f) : f ⇒ f`. -/
private def cell2Id (X : TwoTruncatedQuasicat) {x y : X.S0} (f : Arrow1 X x y) :
    Cell2 X f f where
  simp := X.s1_1 f.edge
  src_edge := X.d2_2_s1_1 f.edge
  tgt_edge := X.d2_1_s1_1 f.edge
  deg_edge := by rw [X.d2_0_s1_1, f.tgt]

/-- Unique `Λ³₂`-horn filler witnessing vertical composition `β • α`. -/
private def vertFill (X : TwoTruncatedQuasicat) {x y : X.S0} {f g h : Arrow1 X x y}
    (β : Cell2 X g h) (α : Cell2 X f g) : X.S3 :=
  X.fill3_2 (X.s1_0 (X.s0_0 y)) β.simp α.simp
    (by rw [β.deg_edge, X.d2_0_s1_0])
    (by rw [α.deg_edge, X.d2_2_s1_0, X.d1_1_s0_0])
    (by rw [α.tgt_edge, β.src_edge])

private theorem vertFill_d0 (X : TwoTruncatedQuasicat) {x y : X.S0} {f g h : Arrow1 X x y}
    (β : Cell2 X g h) (α : Cell2 X f g) :
    X.d3_0 (vertFill X β α) = X.s1_0 (X.s0_0 y) :=
  X.fill3_2_d0 _ _ _ _ _ _

private theorem vertFill_d1 (X : TwoTruncatedQuasicat) {x y : X.S0} {f g h : Arrow1 X x y}
    (β : Cell2 X g h) (α : Cell2 X f g) :
    X.d3_1 (vertFill X β α) = β.simp :=
  X.fill3_2_d1 _ _ _ _ _ _

private theorem vertFill_d3 (X : TwoTruncatedQuasicat) {x y : X.S0} {f g h : Arrow1 X x y}
    (β : Cell2 X g h) (α : Cell2 X f g) :
    X.d3_3 (vertFill X β α) = α.simp :=
  X.fill3_2_d3 _ _ _ _ _ _

/-- Vertical composition `β • α : f ⇒ h` in `H(x, y)`. -/
private def cell2Comp (X : TwoTruncatedQuasicat) {x y : X.S0} {f g h : Arrow1 X x y}
    (β : Cell2 X g h) (α : Cell2 X f g) : Cell2 X f h where
  simp := X.d3_2 (vertFill X β α)
  src_edge := by rw [← X.d2_2_d3_3, vertFill_d3, α.src_edge]
  tgt_edge := by rw [X.d2_1_d3_2, vertFill_d1, β.tgt_edge]
  deg_edge := by rw [X.d2_0_d3_2, vertFill_d0, X.d2_1_s1_0]

private theorem cell2_id_comp (X : TwoTruncatedQuasicat) {x y : X.S0} {f g : Arrow1 X x y}
    (α : Cell2 X f g) : cell2Comp X (cell2Id X g) α = α := by
  apply cell2_ext
  have hθ : vertFill X (cell2Id X g) α = X.s2_2 α.simp := by
    apply X.fill3_2_uniq
    · rw [vertFill_d0, X.d3_0_s2_2, α.deg_edge, X.s1_1_s0_0]
    · rw [vertFill_d1, X.d3_1_s2_2, α.tgt_edge]; rfl
    · rw [vertFill_d3, X.d3_3_s2_2]
  change X.d3_2 (vertFill X (cell2Id X g) α) = α.simp
  rw [hθ, X.d3_2_s2_2]

private theorem cell2_comp_id (X : TwoTruncatedQuasicat) {x y : X.S0} {f g : Arrow1 X x y}
    (α : Cell2 X f g) : cell2Comp X α (cell2Id X f) = α := by
  apply cell2_ext
  have hθ : vertFill X α (cell2Id X f) = X.s2_1 α.simp := by
    apply X.fill3_2_uniq
    · rw [vertFill_d0, X.d3_0_s2_1, α.deg_edge]
    · rw [vertFill_d1, X.d3_1_s2_1]
    · rw [vertFill_d3, X.d3_3_s2_1, α.src_edge]; rfl
  change X.d3_2 (vertFill X α (cell2Id X f)) = α.simp
  rw [hθ, X.d3_2_s2_1]

private theorem cell2_comp_assoc (X : TwoTruncatedQuasicat) {x y : X.S0}
    {f g h k : Arrow1 X x y}
    (γ : Cell2 X h k) (β : Cell2 X g h) (α : Cell2 X f g) :
    cell2Comp X (cell2Comp X γ β) α = cell2Comp X γ (cell2Comp X β α) := by
  apply cell2_ext
  have h4 := X.horn4_2_fill
    (X.s2_0 (X.s1_0 (X.s0_0 y)))
    (vertFill X γ β)
    (vertFill X (cell2Comp X γ β) α)
    (vertFill X β α)
    (by rw [vertFill_d0, X.d3_0_s2_0])
    (by rw [vertFill_d0, X.d3_2_s2_0, X.d2_1_s1_0])
    (by rw [vertFill_d0, X.d3_3_s2_0, X.d2_2_s1_0, X.d1_1_s0_0])
    (by rw [vertFill_d1]; rfl)
    (by rw [vertFill_d1, vertFill_d3])
    (by rw [vertFill_d3, vertFill_d3])
  rcases h4 with ⟨θ2, hd0, hd1, hd2, hd3⟩
  have hθ2 : θ2 = vertFill X γ (cell2Comp X β α) := by
    apply X.fill3_2_uniq
    · rw [hd0, X.d3_1_s2_0, vertFill_d0]
    · rw [hd1, vertFill_d1, vertFill_d1]
    · rw [hd3, vertFill_d3]; rfl
  change X.d3_2 (vertFill X (cell2Comp X γ β) α) = X.d3_2 (vertFill X γ (cell2Comp X β α))
  rw [← hθ2, ← hd2]

/-- Hom-category operations on `(Arrow1 X x y, Cell2 X)`. -/
private def homCatOps (X : TwoTruncatedQuasicat) (x y : X.S0) :
    CatOps (Arrow1 X x y) (Cell2 X) where
  id := cell2Id X
  comp := cell2Comp X
  id_comp := cell2_id_comp X
  comp_id := cell2_comp_id X
  comp_assoc := cell2_comp_assoc X

/-! ### Part 2: Choice-Free Composition Anafunctor `Comp(x, y, z)` -/

/-- Specification category operations on `CompSpec X x y z`. -/
private def compSpecOps (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    CatOps (CompSpec X x y z)
      (fun σ₁ σ₂ => Cell2 X σ₁.edge12 σ₂.edge12 × Cell2 X σ₁.edge01 σ₂.edge01) where
  id σ := (cell2Id X σ.edge12, cell2Id X σ.edge01)
  comp m₂ m₁ := (cell2Comp X m₂.1 m₁.1, cell2Comp X m₂.2 m₁.2)
  id_comp _ := Prod.ext (cell2_id_comp X _) (cell2_id_comp X _)
  comp_id _ := Prod.ext (cell2_comp_id X _) (cell2_comp_id X _)
  comp_assoc _ _ _ := Prod.ext (cell2_comp_assoc X _ _ _) (cell2_comp_assoc X _ _ _)

/-- Step 1 of `q.map`: unique `Λ³₂`-horn filler whiskering `α : f ⇒ f'` against `σ' : (f', g'; h')`. -/
private def whiskerLFill (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) : X.S3 :=
  X.fill3_2 (X.s1_0 σ'.edge12.edge) σ'.simp α.simp
    (by rw [X.d2_0_s1_0]; rfl)
    (by
      rw [α.deg_edge, X.d2_2_s1_0]
      exact congrArg X.s0_0 σ'.edge12.src.symm)
    (by rw [α.tgt_edge]; rfl)

private theorem whiskerLFill_d0 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) :
    X.d3_0 (whiskerLFill X σ' α) = X.s1_0 σ'.edge12.edge :=
  X.fill3_2_d0 _ _ _ _ _ _

private theorem whiskerLFill_d1 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) :
    X.d3_1 (whiskerLFill X σ' α) = σ'.simp :=
  X.fill3_2_d1 _ _ _ _ _ _

private theorem whiskerLFill_d3 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) :
    X.d3_3 (whiskerLFill X σ' α) = α.simp :=
  X.fill3_2_d3 _ _ _ _ _ _

private def whiskerL (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) :
    CompSpec X x y z where
  simp := X.d3_2 (whiskerLFill X σ' α)
  v0 := by rw [← X.d2_2_d3_3, whiskerLFill_d3, α.src_edge, f.src]
  v1 := by rw [← X.d2_2_d3_3, whiskerLFill_d3, α.src_edge, f.tgt]
  v2 := by
    rw [X.d2_0_d3_2, whiskerLFill_d0, X.d2_1_s1_0]
    exact σ'.v2

private theorem whiskerL_edge01 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) :
    (whiskerL X σ' α).edge01 = f := by
  apply arrow1_ext
  change X.d2_2 (X.d3_2 (whiskerLFill X σ' α)) = f.edge
  rw [← X.d2_2_d3_3, whiskerLFill_d3, α.src_edge]

private theorem whiskerL_edge12 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) :
    (whiskerL X σ' α).edge12 = σ'.edge12 := by
  apply arrow1_ext
  change X.d2_0 (X.d3_2 (whiskerLFill X σ' α)) = X.d2_0 σ'.simp
  rw [X.d2_0_d3_2, whiskerLFill_d0, X.d2_1_s1_0]; rfl

private theorem whiskerL_edge02 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ' : CompSpec X x y z) {f : Arrow1 X x y} (α : Cell2 X f σ'.edge01) :
    (whiskerL X σ' α).edge02.edge = σ'.edge02.edge := by
  change X.d2_1 (X.d3_2 (whiskerLFill X σ' α)) = X.d2_1 σ'.simp
  rw [X.d2_1_d3_2, whiskerLFill_d1]

/-- Step 2 of `q.map`: unique `Λ³₁`-horn filler comparing `σ` and `τ` along `β`. -/
private def compRFill (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ τ : CompSpec X x y z) (h01 : σ.edge01.edge = τ.edge01.edge)
    (β : Cell2 X σ.edge12 τ.edge12) : X.S3 :=
  X.fill3_1 β.simp τ.simp σ.simp
    (by rw [β.tgt_edge]; rfl)
    (by rw [β.src_edge]; rfl)
    h01

private theorem compRFill_d0 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ τ : CompSpec X x y z) (h01 : σ.edge01.edge = τ.edge01.edge)
    (β : Cell2 X σ.edge12 τ.edge12) :
    X.d3_0 (compRFill X σ τ h01 β) = β.simp :=
  X.fill3_1_d0 _ _ _ _ _ _

private theorem compRFill_d2 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ τ : CompSpec X x y z) (h01 : σ.edge01.edge = τ.edge01.edge)
    (β : Cell2 X σ.edge12 τ.edge12) :
    X.d3_2 (compRFill X σ τ h01 β) = τ.simp :=
  X.fill3_1_d2 _ _ _ _ _ _

private theorem compRFill_d3 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ τ : CompSpec X x y z) (h01 : σ.edge01.edge = τ.edge01.edge)
    (β : Cell2 X σ.edge12 τ.edge12) :
    X.d3_3 (compRFill X σ τ h01 β) = σ.simp :=
  X.fill3_1_d3 _ _ _ _ _ _

/-- Action of the right leg `q` of `Comp(x, y, z)` on morphisms `(β, α)`. -/
private def compQMap (X : TwoTruncatedQuasicat) {x y z : X.S0} {σ σ' : CompSpec X x y z}
    (m : Cell2 X σ.edge12 σ'.edge12 × Cell2 X σ.edge01 σ'.edge01) :
    Cell2 X σ.edge02 σ'.edge02 :=
  let τ := whiskerL X σ' m.2
  let β' : Cell2 X σ.edge12 τ.edge12 := (whiskerL_edge12 X σ' m.2).symm ▸ m.1
  let Φ := compRFill X σ τ (congrArg Arrow1.edge (whiskerL_edge01 X σ' m.2)).symm β'
  { simp := X.d3_1 Φ
    src_edge := by rw [← X.d2_1_d3_3, compRFill_d3]; rfl
    tgt_edge := by rw [← X.d2_1_d3_2, compRFill_d2]; exact whiskerL_edge02 X σ' m.2
    deg_edge := by rw [X.d2_0_d3_1, compRFill_d0]; exact β'.deg_edge }

private theorem cast_cell2_simp {X : TwoTruncatedQuasicat} {x y : X.S0}
    {f g₁ g₂ : Arrow1 X x y} (heq : g₁ = g₂) (c : Cell2 X f g₂) :
    (heq.symm ▸ c : Cell2 X f g₁).simp = c.simp := by
  cases heq; rfl

private theorem compQMap_id (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ : CompSpec X x y z) :
    compQMap X (cell2Id X σ.edge12, cell2Id X σ.edge01) = cell2Id X σ.edge02 := by
  apply cell2_ext
  have hwFill : whiskerLFill X σ (cell2Id X σ.edge01) = X.s2_1 σ.simp := by
    apply X.fill3_2_uniq
    · rw [whiskerLFill_d0, X.d3_0_s2_1]; rfl
    · rw [whiskerLFill_d1, X.d3_1_s2_1]
    · rw [whiskerLFill_d3, X.d3_3_s2_1]; rfl
  have hwSimp : (whiskerL X σ (cell2Id X σ.edge01)).simp = σ.simp := by
    change X.d3_2 (whiskerLFill X σ (cell2Id X σ.edge01)) = σ.simp
    rw [hwFill, X.d3_2_s2_1]
  have hΦ :
      compRFill X σ (whiskerL X σ (cell2Id X σ.edge01))
        (congrArg Arrow1.edge (whiskerL_edge01 X σ (cell2Id X σ.edge01))).symm
        ((whiskerL_edge12 X σ (cell2Id X σ.edge01)).symm ▸ cell2Id X σ.edge12) =
      X.s2_2 σ.simp := by
    apply X.fill3_1_uniq
    · rw [compRFill_d0, cast_cell2_simp (whiskerL_edge12 X σ (cell2Id X σ.edge01)), X.d3_0_s2_2]; rfl
    · rw [compRFill_d2, hwSimp, X.d3_2_s2_2]
    · rw [compRFill_d3, X.d3_3_s2_2]
  change X.d3_1 _ = X.s1_1 (X.d2_1 σ.simp)
  rw [hΦ, X.d3_1_s2_2]

private theorem compQMap_comp (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ σ' σ'' : CompSpec X x y z}
    (m₂ : Cell2 X σ'.edge12 σ''.edge12 × Cell2 X σ'.edge01 σ''.edge01)
    (m₁ : Cell2 X σ.edge12 σ'.edge12 × Cell2 X σ.edge01 σ'.edge01) :
    compQMap X (cell2Comp X m₂.1 m₁.1, cell2Comp X m₂.2 m₁.2) =
      cell2Comp X (compQMap X m₂) (compQMap X m₁) := by
  apply cell2_ext
  let α₁ := m₁.2
  let α₂ := m₂.2
  let α₂₁ := cell2Comp X α₂ α₁
  let β₁ := m₁.1
  let β₂ := m₂.1
  let β₂₁ := cell2Comp X β₂ β₁
  let τ₁ := whiskerL X σ' α₁
  let τ₂ := whiskerL X σ'' α₂
  let τ₂₁ := whiskerL X σ'' α₂₁
  let α₁' : Cell2 X σ.edge01 τ₂.edge01 := (whiskerL_edge01 X σ'' α₂).symm ▸ α₁
  have hα₁'_simp : α₁'.simp = α₁.simp := cast_cell2_simp (whiskerL_edge01 X σ'' α₂) α₁
  -- 4-simplex A: Λ⁴₂ on (x, y, y, y, z)
  have h4A := X.horn4_2_fill
    (X.s2_0 (X.s1_0 σ''.edge12.edge))
    (whiskerLFill X σ'' α₂)
    (whiskerLFill X τ₂ α₁')
    (vertFill X α₂ α₁)
    (by rw [whiskerLFill_d0, X.d3_0_s2_0])
    (by
      rw [whiskerLFill_d0, X.d3_2_s2_0, X.d2_1_s1_0]
      exact congrArg X.s1_0 (congrArg Arrow1.edge (whiskerL_edge12 X σ'' α₂)))
    (by
      rw [vertFill_d0, X.d3_3_s2_0, X.d2_2_s1_0]
      exact congrArg X.s1_0 (congrArg X.s0_0 σ''.edge12.src.symm))
    (by rw [whiskerLFill_d1]; rfl)
    (by rw [vertFill_d1, whiskerLFill_d3])
    (by rw [vertFill_d3, whiskerLFill_d3, hα₁'_simp])
  rcases h4A with ⟨Θ₂A, h2A_d0, h2A_d1, h2A_d2, h2A_d3⟩
  have hΘ₂A_eq : Θ₂A = whiskerLFill X σ'' α₂₁ := by
    apply X.fill3_2_uniq
    · rw [h2A_d0, X.d3_1_s2_0, whiskerLFill_d0]
    · rw [h2A_d1, whiskerLFill_d1, whiskerLFill_d1]
    · rw [h2A_d3, whiskerLFill_d3]; rfl
  have hτ₂₁_eq : X.d3_2 (whiskerLFill X τ₂ α₁') = τ₂₁.simp := by
    rw [← h2A_d2, hΘ₂A_eq]; rfl
  -- Extract Φ₁, Φ₂, Φ₂₁
  let Φ₁ := compRFill X σ τ₁ (congrArg Arrow1.edge (whiskerL_edge01 X σ' α₁)).symm
    ((whiskerL_edge12 X σ' α₁).symm ▸ β₁)
  let Φ₂ := compRFill X σ' τ₂ (congrArg Arrow1.edge (whiskerL_edge01 X σ'' α₂)).symm
    ((whiskerL_edge12 X σ'' α₂).symm ▸ β₂)
  let Φ₂₁ := compRFill X σ τ₂₁ (congrArg Arrow1.edge (whiskerL_edge01 X σ'' α₂₁)).symm
    ((whiskerL_edge12 X σ'' α₂₁).symm ▸ β₂₁)
  have hΦ₁_d0 : X.d3_0 Φ₁ = β₁.simp := by rw [compRFill_d0, cast_cell2_simp (whiskerL_edge12 X σ' α₁)]
  have hΦ₂_d0 : X.d3_0 Φ₂ = β₂.simp := by rw [compRFill_d0, cast_cell2_simp (whiskerL_edge12 X σ'' α₂)]
  have hΦ₂₁_d0 : X.d3_0 Φ₂₁ = β₂₁.simp := by rw [compRFill_d0, cast_cell2_simp (whiskerL_edge12 X σ'' α₂₁)]
  -- 4-simplex B: Λ⁴₂ on (x, y, y, z, z) interchanges β₂ and α₁
  have h4B := X.horn4_2_fill
    (X.s2_0 β₂.simp)
    Φ₂
    (whiskerLFill X τ₂ α₁')
    (whiskerLFill X σ' α₁)
    (by rw [hΦ₂_d0, X.d3_0_s2_0])
    (by
      rw [whiskerLFill_d0, X.d3_2_s2_0, β₂.tgt_edge]
      exact congrArg X.s1_0 (congrArg Arrow1.edge (whiskerL_edge12 X σ'' α₂)))
    (by rw [whiskerLFill_d0, X.d3_3_s2_0, β₂.src_edge])
    (by rw [whiskerLFill_d1, compRFill_d2])
    (by rw [whiskerLFill_d1, compRFill_d3])
    (by rw [whiskerLFill_d3, whiskerLFill_d3, hα₁'_simp])
  rcases h4B with ⟨Θ₂B, h2B_d0, h2B_d1, h2B_d2, h2B_d3⟩
  -- 4-simplex C: Λ⁴₁ on (x, y, z, z, z) combines Φ₁, Θ₂B, Φ₂₁ into vertFill γ₂ γ₁
  have h4C := X.horn4_1_fill
    (vertFill X β₂ β₁)
    Θ₂B
    Φ₂₁
    Φ₁
    (by rw [h2B_d0, X.d3_1_s2_0, vertFill_d1])
    (by rw [hΦ₂₁_d0]; rfl)
    (by rw [hΦ₁_d0, vertFill_d3])
    (by rw [compRFill_d2, h2B_d2, hτ₂₁_eq])
    (by rw [compRFill_d2, h2B_d3]; rfl)
    (by rw [compRFill_d3, compRFill_d3])
  rcases h4C with ⟨Θ₁C, h1C_d0, h1C_d1, h1C_d2, h1C_d3⟩
  have hΘ₁C_eq : Θ₁C = vertFill X (compQMap X m₂) (compQMap X m₁) := by
    apply X.fill3_2_uniq
    · rw [h1C_d0, vertFill_d0, vertFill_d0]
    · rw [h1C_d1, h2B_d1, vertFill_d1]; rfl
    · rw [h1C_d3, vertFill_d3]; rfl
  change X.d3_1 Φ₂₁ = X.d3_2 (vertFill X (compQMap X m₂) (compQMap X m₁))
  rw [← hΘ₁C_eq, ← h1C_d2]

/-- Choice-free Makkai composition anafunctor `Comp(x, y, z) : H(y, z) × H(x, y) ↛ H(x, z)`. -/
private def compAnafunctor (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    Anafunctor (prodCat (homCatOps X y z).toCat (homCatOps X x y).toCat)
      (homCatOps X x z).toCat where
  Spec := (compSpecOps X x y z).toCat
  p :=
    { obj := fun σ => (σ.edge12, σ.edge01)
      map := fun m => m
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  q :=
    { obj := fun σ => σ.edge02
      map := compQMap X
      map_id := compQMap_id X
      map_comp := compQMap_comp X }
  p_ffsurj :=
    { surj_obj := fun ⟨g, f⟩ => by
        have hfg : X.d1_0 f.edge = X.d1_1 g.edge := f.tgt.trans g.src.symm
        rcases X.horn2_1_exists f.edge g.edge hfg with ⟨σ, h2, h0⟩
        refine ⟨⟨σ, by rw [h2, f.src], by rw [h2, f.tgt], by rw [h0, g.tgt]⟩, ?_⟩
        exact Prod.ext (arrow1_ext h0) (arrow1_ext h2)
      full := fun f => ⟨f, rfl⟩
      faithful := fun _ _ h => h }

/-! ### Part 3: Choice-Free Associator and Independence of Splitting -/

private def eqToIso (C : Cat) {X Y : C.Obj} (h : X = Y) : Iso C X Y :=
  h ▸ { hom := C.id X, inv := C.id X, hom_inv := C.id_comp _, inv_hom := C.id_comp _ }

/-- Any two `CompSpec`s with the same `(edge12, edge01)` have canonically isomorphic `edge02`. -/
private def sameLegsIso (X : TwoTruncatedQuasicat) {x y z : X.S0}
    (σ₁ σ₂ : CompSpec X x y z)
    (h12 : σ₁.edge12 = σ₂.edge12) (h01 : σ₁.edge01 = σ₂.edge01) :
    Iso (homCatOps X x z).toCat σ₁.edge02 σ₂.edge02 :=
  let e12 := eqToIso (homCatOps X y z).toCat h12
  let e01 := eqToIso (homCatOps X x y).toCat h01
  { hom := compQMap X (e12.hom, e01.hom)
    inv := compQMap X (e12.inv, e01.inv)
    hom_inv := by
      have h1 : cell2Comp X e12.hom e12.inv = cell2Id X σ₂.edge12 := e12.hom_inv
      have h2 : cell2Comp X e01.hom e01.inv = cell2Id X σ₂.edge01 := e01.hom_inv
      change cell2Comp X (compQMap X (e12.hom, e01.hom)) (compQMap X (e12.inv, e01.inv)) =
        cell2Id X σ₂.edge02
      rw [← compQMap_comp X (e12.hom, e01.hom) (e12.inv, e01.inv)]
      dsimp only
      rw [h1, h2, compQMap_id]
    inv_hom := by
      have h1 : cell2Comp X e12.inv e12.hom = cell2Id X σ₁.edge12 := e12.inv_hom
      have h2 : cell2Comp X e01.inv e01.hom = cell2Id X σ₁.edge01 := e01.inv_hom
      change cell2Comp X (compQMap X (e12.inv, e01.inv)) (compQMap X (e12.hom, e01.hom)) =
        cell2Id X σ₁.edge02
      rw [← compQMap_comp X (e12.inv, e01.inv) (e12.hom, e01.hom)]
      dsimp only
      rw [h1, h2, compQMap_id] }

private theorem associator_iso (X : TwoTruncatedQuasicat)
    (x y z w : X.S0)
    (τ₁ : CompSpec X x y z) (τ₂ : CompSpec X x z w)
    (σ₁ : CompSpec X y z w) (σ₂ : CompSpec X x y w)
    (h1 : τ₁.edge01 = σ₂.edge01)
    (h2 : τ₁.edge12 = σ₁.edge01)
    (h3 : τ₂.edge12 = σ₁.edge12)
    (h4 : τ₂.edge01 = τ₁.edge02)
    (h5 : σ₂.edge12 = σ₁.edge02) :
    Nonempty (Iso (homCatOps X x w).toCat τ₂.edge02 σ₂.edge02) := by
  let Θ := X.fill3_2 σ₁.simp τ₂.simp τ₁.simp
    (congrArg Arrow1.edge h3)
    (congrArg Arrow1.edge h2)
    (congrArg Arrow1.edge h4.symm)
  have hΘ_d0 : X.d3_0 Θ = σ₁.simp := X.fill3_2_d0 _ _ _ _ _ _
  have hΘ_d1 : X.d3_1 Θ = τ₂.simp := X.fill3_2_d1 _ _ _ _ _ _
  have hΘ_d3 : X.d3_3 Θ = τ₁.simp := X.fill3_2_d3 _ _ _ _ _ _
  let σ₂' : CompSpec X x y w :=
    { simp := X.d3_2 Θ
      v0 := by rw [← X.d2_2_d3_3, hΘ_d3]; exact τ₁.v0
      v1 := by rw [← X.d2_2_d3_3, hΘ_d3]; exact τ₁.v1
      v2 := by rw [X.d2_0_d3_2, hΘ_d0, X.d1_0_d2_1]; exact σ₁.v2 }
  have h01 : σ₂'.edge01 = σ₂.edge01 := by
    apply arrow1_ext
    change X.d2_2 (X.d3_2 Θ) = X.d2_2 σ₂.simp
    rw [← X.d2_2_d3_3, hΘ_d3]
    exact congrArg Arrow1.edge h1
  have h12 : σ₂'.edge12 = σ₂.edge12 := by
    apply arrow1_ext
    change X.d2_0 (X.d3_2 Θ) = X.d2_0 σ₂.simp
    rw [X.d2_0_d3_2, hΘ_d0]
    exact congrArg Arrow1.edge h5.symm
  have h02 : σ₂'.edge02 = τ₂.edge02 := by
    apply arrow1_ext
    change X.d2_1 (X.d3_2 Θ) = X.d2_1 τ₂.simp
    rw [X.d2_1_d3_2, hΘ_d1]
  exact ⟨h02 ▸ sameLegsIso X σ₂' σ₂ h12 h01⟩

private theorem splitting_natIso (X : TwoTruncatedQuasicat) (x y z : X.S0)
    (s₁ s₂ : AnafunctorSplitting (compAnafunctor X x y z)) :
    Nonempty (NatIso
      (compFunctor (compAnafunctor X x y z).q s₁.sect)
      (compFunctor (compAnafunctor X x y z).q s₂.sect)) := by
  let P := prodCat (homCatOps X y z).toCat (homCatOps X x y).toCat
  let C := compAnafunctor X x y z
  let appSpec : ∀ a, C.Spec.Hom (s₁.sect.obj a) (s₂.sect.obj a) := fun a =>
    let h12 : (s₁.sect.obj a).edge12 = (s₂.sect.obj a).edge12 :=
      (congrArg Prod.fst (s₁.p_sect_obj a)).trans (congrArg Prod.fst (s₂.p_sect_obj a)).symm
    let h01 : (s₁.sect.obj a).edge01 = (s₂.sect.obj a).edge01 :=
      (congrArg Prod.snd (s₁.p_sect_obj a)).trans (congrArg Prod.snd (s₂.p_sect_obj a)).symm
    ((eqToIso (homCatOps X y z).toCat h12).hom, (eqToIso (homCatOps X x y).toCat h01).hom)
  have hnat_spec : ∀ {a b} (f : P.Hom a b),
      C.Spec.comp (appSpec b) (s₁.sect.map f) = C.Spec.comp (s₂.sect.map f) (appSpec a) := by
    intro a b f
    have hp1 := s₁.p_sect_map f
    have hp2 := s₂.p_sect_map f
    have h1a := s₁.p_sect_obj a
    have h1b := s₁.p_sect_obj b
    have h2a := s₂.p_sect_obj a
    have h2b := s₂.p_sect_obj b
    have key : ∀ {A : Cat} {X1 X2 Y1 Y2 a0 b0 : A.Obj}
        (hX1 : X1 = a0) (hX2 : X2 = a0) (hY1 : Y1 = b0) (hY2 : Y2 = b0)
        (u : A.Hom X1 Y1) (v : A.Hom X2 Y2) (f0 : A.Hom a0 b0),
        (hX1 ▸ hY1 ▸ u = f0) → (hX2 ▸ hY2 ▸ v = f0) →
        A.comp (eqToIso A (hY1.trans hY2.symm)).hom u =
        A.comp v (eqToIso A (hX1.trans hX2.symm)).hom := by
      intro A X1 X2 Y1 Y2 a0 b0 hX1 hX2 hY1 hY2 u v f0 hu hv
      cases hX1; cases hX2; cases hY1; cases hY2
      dsimp [eqToIso] at hu hv ⊢
      rw [A.id_comp, A.comp_id, hu, hv]
    have hres := key (A := P) h1a h2a h1b h2b
      (C.p.map (s₁.sect.map f)) (C.p.map (s₂.sect.map f)) f hp1 hp2
    have hid_eq : ∀ {u1 u2 : P.Obj} (heq : u1 = u2),
        (eqToIso P heq).hom =
        ((eqToIso (homCatOps X y z).toCat (congrArg Prod.fst heq)).hom,
         (eqToIso (homCatOps X x y).toCat (congrArg Prod.snd heq)).hom) := by
      intro u1 u2 heq; cases heq; rfl
    apply C.p_ffsurj.faithful
    rw [C.p.map_comp, C.p.map_comp]
    have happ : ∀ c, C.p.map (appSpec c) = (eqToIso P ((s₁.p_sect_obj c).trans (s₂.p_sect_obj c).symm)).hom := by
      intro c
      rw [hid_eq]
      rfl
    rw [happ b, happ a]
    exact hres
  refine ⟨{ app := fun a =>
              sameLegsIso X (s₁.sect.obj a) (s₂.sect.obj a)
                ((congrArg Prod.fst (s₁.p_sect_obj a)).trans
                  (congrArg Prod.fst (s₂.p_sect_obj a)).symm)
                ((congrArg Prod.snd (s₁.p_sect_obj a)).trans
                  (congrArg Prod.snd (s₂.p_sect_obj a)).symm),
            naturality := fun {a b} f => by
              change (homCatOps X x z).toCat.comp (C.q.map (appSpec b)) (C.q.map (s₁.sect.map f)) =
                (homCatOps X x z).toCat.comp (C.q.map (s₂.sect.map f)) (C.q.map (appSpec a))
              rw [← C.q.map_comp, ← C.q.map_comp, hnat_spec f] }⟩

/-! ### Part 4: Converse (Anafunctor Nerve Inner 2-Horn Filling) -/

private theorem ana_nerve_horn2_1 (A : AnaCompSystem) (x y z : A.Obj)
    (g : (A.H y z).Obj) (f : (A.H x y).Obj) :
    (∃ σ : (A.Comp x y z).Spec.Obj, (A.Comp x y z).p.obj σ = (g, f)) ∧
    (∀ σ₁ σ₂ : (A.Comp x y z).Spec.Obj,
      (A.Comp x y z).p.obj σ₁ = (g, f) →
      (A.Comp x y z).p.obj σ₂ = (g, f) →
      Nonempty (Iso (A.H x z) ((A.Comp x y z).q.obj σ₁) ((A.Comp x y z).q.obj σ₂))) := by
  let F := A.Comp x y z
  refine ⟨F.p_ffsurj.surj_obj (g, f), ?_⟩
  intro σ₁ σ₂ h₁ h₂
  have hp : F.p.obj σ₁ = F.p.obj σ₂ := h₁.trans h₂.symm
  let P := prodCat (A.H y z) (A.H x y)
  let e := eqToIso P hp
  have huv : P.comp e.hom e.inv = P.id (F.p.obj σ₂) := e.hom_inv
  have hvu : P.comp e.inv e.hom = P.id (F.p.obj σ₁) := e.inv_hom
  rcases F.p_ffsurj.full e.hom with ⟨m₁, hm₁⟩
  rcases F.p_ffsurj.full e.inv with ⟨m₂, hm₂⟩
  have hm12 : F.Spec.comp m₁ m₂ = F.Spec.id σ₂ := by
    apply F.p_ffsurj.faithful
    rw [F.p.map_comp, F.p.map_id, hm₁, hm₂, huv]
  have hm21 : F.Spec.comp m₂ m₁ = F.Spec.id σ₁ := by
    apply F.p_ffsurj.faithful
    rw [F.p.map_comp, F.p.map_id, hm₂, hm₁, hvu]
  exact ⟨{ hom := F.q.map m₁
           inv := F.q.map m₂
           hom_inv := by rw [← F.q.map_comp, hm12, F.q.map_id]
           inv_hom := by rw [← F.q.map_comp, hm21, F.q.map_id] }⟩

/-! ### Main Theorem Proof -/

theorem OMA.solution : type_of% @OMA.S_mo_160690.main := by
  refine ⟨?_, ana_nerve_horn2_1⟩
  intro X
  refine ⟨homCatOps X, compAnafunctor X, ?_, ?_, associator_iso X, splitting_natIso X⟩
  · intro x y z
    exact ⟨compSpecOps X x y z, rfl⟩
  · intro x y z σ hEq
    exact ⟨rfl, rfl⟩
