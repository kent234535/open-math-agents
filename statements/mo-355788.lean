import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Instances.AddCircle.Real

namespace OMA.S_mo_355788

/-!
# A Jacobian of the Cayley Graph (MO 355788)

Given a group `G`, a generating index type `S`, and an epimorphism `φ : FreeGroup S →* G`
with kernel `K = φ.ker`, the relation module `K^ab = Abelianization φ.ker` carries a canonical
left `G`-action by conjugation and identifies `G`-equivariantly with the first cellular homology
group `H₁(Γ(G, S); ℤ)` of the Cayley graph via the Fox–Magnus derivation. Its Pontryagin dual
`T = Hom(K^ab, ℝ/ℤ)` is a compact Hausdorff topological abelian group with a continuous left
`G`-action, topologically and `G`-equivariantly isomorphic to the first cohomology torus
`H¹(Γ(G, S); ℝ/ℤ) = C¹(Γ; ℝ/ℤ) / B¹(Γ; ℝ/ℤ)` (the Jacobian of the Cayley graph). Moreover,
`C¹(Γ; ℝ/ℤ)` splits topologically as `T × (ℝ/ℤ)^(G \ {1})`, and whenever `G` is infinite and
`K^ab` is nontrivial, `K^ab` is infinitely generated (containing `ℤ^(ℕ)`) and `T` surjects
continuously onto the infinite-dimensional torus `(ℝ/ℤ)^ℕ`.
-/

/-- Left translation action of `G` on Cayley 0-chains `C₀(Γ) = G →₀ ℤ`. -/
noncomputable def vertexAction {G : Type*} [Group G] (g : G) :
    (G →₀ ℤ) →+ (G →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (fun h => g * h)

/-- Left translation action of `G` on Cayley 1-chains `C₁(Γ) = (G × S) →₀ ℤ`. -/
noncomputable def edgeAction {S G : Type*} [Group G] (g : G) :
    ((G × S) →₀ ℤ) →+ ((G × S) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (fun e : G × S => (g * e.1, e.2))

/-- Augmentation map `ε : C₀(Γ) →+ ℤ`, summing coefficients over vertices. -/
def augmentation {G : Type*} : (G →₀ ℤ) →+ ℤ where
  toFun z := z.sum (fun _ m => m)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Cellular boundary map `∂₁ : C₁(Γ) →+ C₀(Γ)` of the Cayley graph `Γ(G, S)`,
sending the directed edge `(g, s)` from `g` to `g * φ (of s)` to `δ_{g * φ(of s)} - δ_g`. -/
noncomputable def cayleyBoundary {S G : Type*} [Group G] (φ : FreeGroup S →* G) :
    ((G × S) →₀ ℤ) →+ (G →₀ ℤ) where
  toFun c := c.sum (fun e m =>
    m • (Finsupp.single (e.1 * φ (FreeGroup.of e.2)) (1 : ℤ) - Finsupp.single e.1 (1 : ℤ)))
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)

/-- The twisted product `G ⋉ C₁(Γ)` used to define the Fox–Magnus 1-cocycle via `FreeGroup.lift`. -/
structure MagnusGroup (S G : Type*) where
  /-- Group component in `G`. -/
  fst : G
  /-- Cayley 1-chain component in `C₁(Γ) = (G × S) →₀ ℤ`. -/
  snd : (G × S) →₀ ℤ

/-- Group structure on `MagnusGroup S G` given by `(g₁, c₁) * (g₂, c₂) = (g₁ * g₂, c₁ + g₁ · c₂)`. -/
noncomputable instance instGroupMagnusGroup {S G : Type*} [Group G] : Group (MagnusGroup S G) where
  mul x y := ⟨x.fst * y.fst, x.snd + edgeAction x.fst y.snd⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.fst⁻¹, -edgeAction x.fst⁻¹ x.snd⟩
  mul_assoc x y z := by
    cases x with | mk g₁ c₁ =>
    cases y with | mk g₂ c₂ =>
    cases z with | mk g₃ c₃ =>
    change MagnusGroup.mk ((g₁ * g₂) * g₃) ((c₁ + edgeAction g₁ c₂) + edgeAction (g₁ * g₂) c₃) =
      MagnusGroup.mk (g₁ * (g₂ * g₃)) (c₁ + edgeAction g₁ (c₂ + edgeAction g₂ c₃))
    congr 1
    · exact mul_assoc g₁ g₂ g₃
    · rw [map_add, add_assoc]
      congr 1; congr 1
      change Finsupp.mapDomain (fun e : G × S => (g₁ * g₂ * e.1, e.2)) c₃ =
        Finsupp.mapDomain (fun e : G × S => (g₁ * e.1, e.2))
          (Finsupp.mapDomain (fun e : G × S => (g₂ * e.1, e.2)) c₃)
      rw [← Finsupp.mapDomain_comp]
      congr 1; ext e <;> simp [mul_assoc]
  one_mul x := by
    cases x with | mk g c =>
    change MagnusGroup.mk (1 * g) (0 + edgeAction (1 : G) c) = MagnusGroup.mk g c
    congr 1
    · exact one_mul g
    · rw [zero_add]
      change Finsupp.mapDomain (fun e : G × S => (1 * e.1, e.2)) c = c
      have h : (fun e : G × S => (1 * e.1, e.2)) = id := by ext e <;> simp
      rw [h, Finsupp.mapDomain_id]
  mul_one x := by
    cases x with | mk g c =>
    change MagnusGroup.mk (g * 1) (c + edgeAction g 0) = MagnusGroup.mk g c
    congr 1
    · exact mul_one g
    · rw [map_zero, add_zero]
  inv_mul_cancel x := by
    cases x with | mk g c =>
    change MagnusGroup.mk (g⁻¹ * g) (-edgeAction g⁻¹ c + edgeAction g⁻¹ c) = MagnusGroup.mk 1 0
    congr 1
    · exact inv_mul_cancel g
    · exact neg_add_cancel _

/-- The Magnus homomorphism `FreeGroup S →* MagnusGroup S G` sending `of s` to `(φ (of s), δ_{(1,s)})`. -/
noncomputable def magnusHom {S G : Type*} [Group G] (φ : FreeGroup S →* G) :
    FreeGroup S →* MagnusGroup S G :=
  FreeGroup.lift (fun s => ⟨φ (FreeGroup.of s), Finsupp.single ((1 : G), s) (1 : ℤ)⟩)

/-- The Fox–Magnus derivation `d : FreeGroup S → C₁(Γ)` obtained as the second coordinate
of `magnusHom φ`. -/
noncomputable def foxDeriv {S G : Type*} [Group G] (φ : FreeGroup S →* G) (u : FreeGroup S) :
    (G × S) →₀ ℤ :=
  (magnusHom φ u).snd

/-- The Fox–Magnus homomorphism `K →* Multiplicative C₁(Γ)` obtained by restricting `foxDeriv φ`
to `K = φ.ker`. -/
noncomputable def foxKerHom {S G : Type*} [Group G] (φ : FreeGroup S →* G) :
    φ.ker →* Multiplicative ((G × S) →₀ ℤ) where
  toFun k := Multiplicative.ofAdd (foxDeriv φ k.1)
  map_one' := by
    change Multiplicative.ofAdd (magnusHom φ 1).snd = Multiplicative.ofAdd 0
    rw [map_one]; rfl
  map_mul' k₁ k₂ := by
    have h1 : ∀ u : FreeGroup S, (magnusHom φ u).fst = φ u := by
      intro u
      let proj : MagnusGroup S G →* G :=
        { toFun := MagnusGroup.fst, map_one' := rfl, map_mul' := fun _ _ => rfl }
      change proj (magnusHom φ u) = φ u
      have heq : proj.comp (magnusHom φ) = φ := by
        apply FreeGroup.ext_hom
        intro s
        change (FreeGroup.lift
          (fun s => (⟨φ (FreeGroup.of s), Finsupp.single ((1 : G), s) (1 : ℤ)⟩ : MagnusGroup S G))
          (FreeGroup.of s)).fst = φ (FreeGroup.of s)
        simp
      exact DFunLike.congr_fun heq u
    have hk1 : (magnusHom φ k₁.1).fst = 1 := by rw [h1]; exact k₁.2
    change Multiplicative.ofAdd (magnusHom φ (k₁.1 * k₂.1)).snd =
      Multiplicative.ofAdd (foxDeriv φ k₁.1 + foxDeriv φ k₂.1)
    rw [map_mul]
    show Multiplicative.ofAdd
      ((magnusHom φ k₁.1).snd + edgeAction (magnusHom φ k₁.1).fst (magnusHom φ k₂.1).snd) = _
    rw [hk1]
    have hact : edgeAction (1 : G) (magnusHom φ k₂.1).snd = (magnusHom φ k₂.1).snd := by
      change Finsupp.mapDomain (fun e : G × S => (1 * e.1, e.2)) _ = _
      have h : (fun e : G × S => (1 * e.1, e.2)) = id := by ext e <;> simp
      rw [h, Finsupp.mapDomain_id]
    rw [hact]; rfl

/-- The Fox–Magnus map `ι : Additive (Abelianization φ.ker) →+ C₁(Γ)` induced on the
relation module `K^ab`. -/
noncomputable def foxMap {S G : Type*} [Group G] (φ : FreeGroup S →* G) :
    Additive (Abelianization φ.ker) →+ ((G × S) →₀ ℤ) :=
  MonoidHom.toAdditive (Abelianization.lift (foxKerHom φ))

/-- Conjugation endomorphism of `φ.ker` by an element `u : FreeGroup S`. -/
def kerConjHom {S G : Type*} [Group G] (φ : FreeGroup S →* G) (u : FreeGroup S) :
    φ.ker →* φ.ker where
  toFun k := ⟨u * k.1 * u⁻¹, by
    have hk : φ k.1 = 1 := k.2
    simp [MonoidHom.mem_ker, hk]⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

/-- Canonical left `G`-action on `Abelianization φ.ker` induced by conjugation in `FreeGroup S`. -/
noncomputable def conjAction {S G : Type*} [Group G] (φ : FreeGroup S →* G)
    (hφ : Function.Surjective φ) (g : G) :
    Abelianization φ.ker →* Abelianization φ.ker :=
  Abelianization.lift (Abelianization.of.comp (kerConjHom φ (Classical.choose (hφ g))))

/-- The subgroup of group characters `Additive (Abelianization φ.ker) →+ AddCircle 1`
inside the compact Hausdorff product group `Additive (Abelianization φ.ker) → AddCircle 1`. -/
def characterSubgroup {S G : Type*} [Group G] (φ : FreeGroup S →* G) :
    AddSubgroup (Additive (Abelianization φ.ker) → AddCircle (1 : ℝ)) where
  carrier := { f | f 0 = 0 ∧ ∀ x y, f (x + y) = f x + f y }
  zero_mem' := ⟨rfl, fun _ _ => (add_zero 0).symm⟩
  add_mem' {f g} hf hg := ⟨by simp [hf.1, hg.1], fun x y => by
    simp only [Pi.add_apply, hf.2, hg.2]; abel⟩
  neg_mem' {f} hf := ⟨by simp [hf.1], fun x y => by
    simp only [Pi.neg_apply, hf.2]; abel⟩

/-- The Pontryagin dual `T = Hom(K^ab, ℝ/ℤ)` equipped with the subspace topology of
pointwise convergence and induced topological abelian group structure. -/
abbrev PontryaginDual {S G : Type*} [Group G] (φ : FreeGroup S →* G) :=
  characterSubgroup φ

/-- The dual left `G`-action on `T = PontryaginDual φ` given by `(g · χ)(x) = χ(g⁻¹ · x)`. -/
noncomputable def dualAction {S G : Type*} [Group G] (φ : FreeGroup S →* G)
    (hφ : Function.Surjective φ) (g : G) (χ : PontryaginDual φ) : PontryaginDual φ :=
  ⟨fun x => χ.1 (Additive.ofMul (conjAction φ hφ g⁻¹ (Additive.toMul x))),
    ⟨by
      change χ.1 (Additive.ofMul (conjAction φ hφ g⁻¹ 1)) = 0
      rw [map_one]; exact χ.2.1,
     fun x y => by
      change χ.1 (Additive.ofMul (conjAction φ hφ g⁻¹ (Additive.toMul x * Additive.toMul y))) = _
      rw [map_mul]; exact χ.2.2 _ _⟩⟩

/-- Left shift action of `G` on Cayley 1-cochains `C¹(Γ; ℝ/ℤ) = (G × S) → AddCircle 1`. -/
def cochainAction {S G : Type*} [Group G] (g : G)
    (α : (G × S) → AddCircle (1 : ℝ)) : (G × S) → AddCircle (1 : ℝ) :=
  fun e => α (g⁻¹ * e.1, e.2)

/-- The 1-coboundary subgroup `B¹(Γ; ℝ/ℤ) ≤ C¹(Γ; ℝ/ℤ)` consisting of cochains
`δf(g, s) = f(g * φ(of s)) - f(g)` for `f : G → AddCircle 1`. -/
def coboundarySubgroup {S G : Type*} [Group G] (φ : FreeGroup S →* G) :
    AddSubgroup ((G × S) → AddCircle (1 : ℝ)) where
  carrier := { α | ∃ f : G → AddCircle (1 : ℝ),
    ∀ g s, α (g, s) = f (g * φ (FreeGroup.of s)) - f g }
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' {α β} hα hβ := by
    rcases hα with ⟨f, hf⟩
    rcases hβ with ⟨h, hh⟩
    refine ⟨f + h, fun g s => ?_⟩
    simp only [Pi.add_apply, hf, hh]
    abel
  neg_mem' {α} hα := by
    rcases hα with ⟨f, hf⟩
    refine ⟨-f, fun g s => ?_⟩
    simp only [Pi.neg_apply, hf]
    abel

/-- The dual Fox map `ι* : C¹(Γ; ℝ/ℤ) →+ PontryaginDual φ` evaluating a 1-cochain on the
Fox–Magnus 1-cycle of an element of `K^ab`. -/
noncomputable def dualFox {S G : Type*} [Group G] (φ : FreeGroup S →* G) :
    ((G × S) → AddCircle (1 : ℝ)) →+ PontryaginDual φ where
  toFun α :=
    ⟨fun x => (foxMap φ x).sum (fun e m => m • α e),
      ⟨by dsimp only; rw [map_zero, Finsupp.sum_zero_index],
       fun x y => by
        dsimp only
        rw [map_add]
        exact Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)⟩⟩
  map_zero' := by
    ext x
    change (foxMap φ x).sum (fun _ m => m • (0 : AddCircle (1 : ℝ))) = 0
    simp
  map_add' α β := by
    ext x
    change (foxMap φ x).sum (fun e m => m • (α e + β e)) =
      (foxMap φ x).sum (fun e m => m • α e) + (foxMap φ x).sum (fun e m => m • β e)
    simp only [smul_add, Finsupp.sum_add]

/-- Main theorem for MO 355788 (A Jacobian of the Cayley graph):
For any group `G`, generating set `S`, and epimorphism `φ : FreeGroup S →* G` with kernel
`K = φ.ker`, the relation module `K^ab = Abelianization φ.ker` and its Pontryagin dual
`T = PontryaginDual φ` satisfy:
1. **Crowell–Lyndon–Magnus Theorem**: The conjugation `G`-action on `K^ab` is independent of
   lifts and satisfies the group action laws; `0 → K^ab → C₁(Γ) → I(G) → 0` is a `G`-equivariant
   short exact sequence identifying `K^ab` with `H₁(Γ(G, S); ℤ) = ker ∂₁`.
2. **Compact Topological `G`-Action**: `T` is a compact Hausdorff topological abelian group on
   which `G` acts by continuous additive automorphisms.
3. **Jacobian of the Cayley Graph**: `dualFox φ : C¹(Γ; ℝ/ℤ) →+ T` is continuous, surjective,
   `G`-equivariant, with kernel `B¹(Γ; ℝ/ℤ)`, inducing a `G`-equivariant topological group
   isomorphism `H¹(Γ(G, S); ℝ/ℤ) = C¹(Γ; ℝ/ℤ) ⧸ B¹(Γ; ℝ/ℤ) ≃ₜ,₊ T`.
4. **Topological Torus Splitting**: `C¹(Γ; ℝ/ℤ) ≃ₜ,₊ T × (ℝ/ℤ)^(G \ {1})` with first projection
   `dualFox φ`.
5. **Infinite Generation & Infinite-Dimensional Torus**: Whenever `G` is infinite and `K^ab` is
   nontrivial, `K^ab` is not finitely generated, contains a copy of `ℤ^(ℕ)`, and `T` admits a
   continuous surjective group homomorphism onto the infinite-dimensional torus `(ℝ/ℤ)^ℕ`. -/
theorem main : ∀ {S G : Type*} [Group G] (φ : FreeGroup S →* G) (hφ : Function.Surjective φ),
    -- (1) Conjugation G-action and G-equivariant Crowell–Lyndon–Magnus exact sequence
    ((∀ (u : FreeGroup S) (k : φ.ker),
        conjAction φ hφ (φ u) (Abelianization.of k) = Abelianization.of (kerConjHom φ u k)) ∧
     (∀ x, conjAction φ hφ 1 x = x) ∧
     (∀ g₁ g₂ x, conjAction φ hφ (g₁ * g₂) x = conjAction φ hφ g₁ (conjAction φ hφ g₂ x)) ∧
     Function.Injective (foxMap φ) ∧
     (∀ c : (G × S) →₀ ℤ, cayleyBoundary φ c = 0 ↔ c ∈ Set.range (foxMap φ)) ∧
     (∀ z : G →₀ ℤ, augmentation z = 0 ↔ z ∈ Set.range (cayleyBoundary φ)) ∧
     (∀ g x, foxMap φ (Additive.ofMul (conjAction φ hφ g (Additive.toMul x))) =
        edgeAction g (foxMap φ x)) ∧
     (∀ g c, cayleyBoundary φ (edgeAction g c) = vertexAction g (cayleyBoundary φ c))) ∧
    -- (2) Compactness of the Pontryagin dual T and continuous left G-action
    (CompactSpace (PontryaginDual φ) ∧
     (∀ g, Continuous (dualAction φ hφ g)) ∧
     (∀ χ, dualAction φ hφ 1 χ = χ) ∧
     (∀ g₁ g₂ χ, dualAction φ hφ (g₁ * g₂) χ = dualAction φ hφ g₁ (dualAction φ hφ g₂ χ)) ∧
     (∀ g χ₁ χ₂, dualAction φ hφ g (χ₁ + χ₂) = dualAction φ hφ g χ₁ + dualAction φ hφ g χ₂)) ∧
    -- (3) Jacobian of the Cayley graph: T ≃ H¹(Γ(G, S); ℝ/ℤ) = C¹(Γ; ℝ/ℤ) / B¹(Γ; ℝ/ℤ)
    (Continuous (dualFox φ) ∧
     Function.Surjective (dualFox φ) ∧
     (∀ g α, dualFox φ (cochainAction g α) = dualAction φ hφ g (dualFox φ α)) ∧
     (∀ α, dualFox φ α = 0 ↔ α ∈ coboundarySubgroup φ) ∧
     ∃ e : (((G × S) → AddCircle (1 : ℝ)) ⧸ coboundarySubgroup φ) ≃+ PontryaginDual φ,
       Continuous e ∧ Continuous e.symm ∧
       (∀ α, e (QuotientAddGroup.mk α) = dualFox φ α) ∧
       (∀ g α, e (QuotientAddGroup.mk (cochainAction g α)) =
          dualAction φ hφ g (e (QuotientAddGroup.mk α)))) ∧
    -- (4) Topological torus splitting C¹(Γ; ℝ/ℤ) ≃ T × (ℝ/ℤ)^(G \ {1})
    (∃ e : ((G × S) → AddCircle (1 : ℝ)) ≃+
        (PontryaginDual φ × ({ g : G // g ≠ 1 } → AddCircle (1 : ℝ))),
      Continuous e ∧ Continuous e.symm ∧ ∀ α, (e α).1 = dualFox φ α) ∧
    -- (5) Infinite generation of K^ab and infinite-dimensionality of T
    (Infinite G → Nontrivial (Abelianization φ.ker) →
      (∀ B : Finset (Additive (Abelianization φ.ker)),
        AddSubgroup.closure (B : Set (Additive (Abelianization φ.ker))) ≠ ⊤) ∧
      (∃ f : (ℕ →₀ ℤ) →+ Additive (Abelianization φ.ker), Function.Injective f) ∧
      (∃ p : PontryaginDual φ →+ (ℕ → AddCircle (1 : ℝ)),
        Continuous p ∧ Function.Surjective p)) := by
  sorry

end OMA.S_mo_355788
