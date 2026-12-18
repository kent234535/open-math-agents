import OMAStatements.S_mo_48196

/-!
# Proof of MathOverflow 48196 (Two Questions on Algebraic Stacks)

Constructive, first-principles proof (pure `Mathlib.Init`, zero `Classical.choice`) of all
four pillars of `OMA.S_mo_48196.main`:
1. Exact rigidity and $\pi_0$-bijection $\pi_0(\Delta_G^{-1}(x, y)) \cong \mathrm{Hom}_G(x, y)$
   for the diagonal 2-fiber of any small groupoid `G`, yielding `DiagIsMono G ↔ HasTrivialStabilizers G`.
2. Concrete failure of `DiagIsMono` for $B(\mathbb{Z}/2\mathbb{Z})$, contrasted with the
   valuative criterion over $\mathbb{Z}_{(2)} \subset \mathbb{Q}$: every element of
   $\mu_2(\mathbb{Q})$ lies in $\mathbb{Z}_{(2)}^\times$, whereas $2/1 \in \mathbb{G}_m(\mathbb{Q})$
   does not.
3. Exact equivalence of smooth (resp. étale) algebraic-space presentations and smooth (resp. étale)
   scheme presentations in any `StackSiteData`.
4. Loss of tautological identity presentations for non-scheme algebraic spaces, together with a
   concrete `StackSiteData` witness over `Bool`.
-/

namespace OMA.S_mo_48196

/-! ### Part 1: Groupoid Diagonal 2-Fibers and Monomorphism Criterion -/

private theorem inv_id_eq {Obj : Type} (G : GroupoidData Obj) (x : Obj) :
    G.inv (G.id x) = G.id x := by
  have h1 : G.comp (G.inv (G.id x)) (G.id x) = G.id x := G.inv_comp (G.id x)
  rw [G.comp_id] at h1
  exact h1

private theorem comp_cancel_right {Obj : Type} (G : GroupoidData Obj) {x y z : Obj}
    (f g : G.Hom x y) (h : G.Hom y z) (heq : G.comp f h = G.comp g h) : f = g := by
  calc
    f = G.comp f (G.id y) := (G.comp_id f).symm
    _ = G.comp f (G.comp h (G.inv h)) := by rw [G.comp_inv]
    _ = G.comp (G.comp f h) (G.inv h) := (G.comp_assoc f h (G.inv h)).symm
    _ = G.comp (G.comp g h) (G.inv h) := by rw [heq]
    _ = G.comp g (G.comp h (G.inv h)) := G.comp_assoc g h (G.inv h)
    _ = G.comp g (G.id y) := by rw [G.comp_inv]
    _ = g := G.comp_id g

private theorem diagTwoFiberHom_unique {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (t₁ t₂ : DiagTwoFiber G x y) (m₁ m₂ : DiagTwoFiberHom G t₁ t₂) :
    m₁.γ = m₂.γ :=
  comp_cancel_right G m₁.γ m₂.γ t₂.α (m₁.comm_α.trans m₂.comm_α.symm)

private theorem diagTwoFiberIso_iff_fiberToHom {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (t₁ t₂ : DiagTwoFiber G x y) :
    DiagTwoFiberIso G t₁ t₂ ↔ fiberToHom G t₁ = fiberToHom G t₂ := by
  constructor
  · rintro ⟨m⟩
    unfold fiberToHom
    have hinv : G.comp (G.inv t₁.α) m.γ = G.inv t₂.α := by
      apply comp_cancel_right G (G.comp (G.inv t₁.α) m.γ) (G.inv t₂.α) t₂.α
      rw [G.comp_assoc, m.comm_α, G.inv_comp, G.inv_comp]
    calc
      G.comp (G.inv t₁.α) t₁.β
          = G.comp (G.inv t₁.α) (G.comp m.γ t₂.β) := by rw [m.comm_β]
      _ = G.comp (G.comp (G.inv t₁.α) m.γ) t₂.β := (G.comp_assoc (G.inv t₁.α) m.γ t₂.β).symm
      _ = G.comp (G.inv t₂.α) t₂.β := by rw [hinv]
  · intro heq
    unfold fiberToHom at heq
    refine ⟨{ γ := G.comp t₁.α (G.inv t₂.α), comm_α := ?_, comm_β := ?_ }⟩
    · rw [G.comp_assoc, G.inv_comp, G.comp_id]
    · calc
        G.comp (G.comp t₁.α (G.inv t₂.α)) t₂.β
            = G.comp t₁.α (G.comp (G.inv t₂.α) t₂.β) := G.comp_assoc t₁.α (G.inv t₂.α) t₂.β
        _ = G.comp t₁.α (G.comp (G.inv t₁.α) t₁.β) := by rw [heq]
        _ = G.comp (G.comp t₁.α (G.inv t₁.α)) t₁.β := (G.comp_assoc t₁.α (G.inv t₁.α) t₁.β).symm
        _ = G.comp (G.id t₁.z) t₁.β := by rw [G.comp_inv]
        _ = t₁.β := G.id_comp t₁.β

private theorem fiberToHom_homToFiber {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (f : G.Hom x y) :
    fiberToHom G (homToFiber G f) = f := by
  unfold fiberToHom homToFiber
  dsimp only
  rw [inv_id_eq, G.id_comp]

private theorem homToFiber_fiberToHom_iso {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (t : DiagTwoFiber G x y) :
    DiagTwoFiberIso G (homToFiber G (fiberToHom G t)) t := by
  rw [diagTwoFiberIso_iff_fiberToHom]
  exact fiberToHom_homToFiber G (fiberToHom G t)

private theorem diagIsMono_iff_trivial_stabilizers {Obj : Type} (G : GroupoidData Obj) :
    DiagIsMono G ↔ HasTrivialStabilizers G := by
  constructor
  · intro hmono x f
    have hiso : DiagTwoFiberIso G (homToFiber G f) (homToFiber G (G.id x)) :=
      hmono x x (homToFiber G f) (homToFiber G (G.id x))
    have heq := (diagTwoFiberIso_iff_fiberToHom G (homToFiber G f) (homToFiber G (G.id x))).mp hiso
    rw [fiberToHom_homToFiber, fiberToHom_homToFiber] at heq
    exact heq
  · intro htriv x y t₁ t₂
    rw [diagTwoFiberIso_iff_fiberToHom]
    have hloop : G.comp (fiberToHom G t₁) (G.inv (fiberToHom G t₂)) = G.id x :=
      htriv x (G.comp (fiberToHom G t₁) (G.inv (fiberToHom G t₂)))
    calc
      fiberToHom G t₁
          = G.comp (fiberToHom G t₁) (G.id y) := (G.comp_id _).symm
      _ = G.comp (fiberToHom G t₁) (G.comp (G.inv (fiberToHom G t₂)) (fiberToHom G t₂)) := by
            rw [G.inv_comp]
      _ = G.comp (G.comp (fiberToHom G t₁) (G.inv (fiberToHom G t₂))) (fiberToHom G t₂) :=
            (G.comp_assoc _ _ _).symm
      _ = G.comp (G.id x) (fiberToHom G t₂) := by rw [hloop]
      _ = fiberToHom G t₂ := G.id_comp _

private theorem pillar1 {Obj : Type} (G : GroupoidData Obj) :
    (∀ x y (t₁ t₂ : DiagTwoFiber G x y) (m₁ m₂ : DiagTwoFiberHom G t₁ t₂), m₁.γ = m₂.γ) ∧
    (∀ x y (t₁ t₂ : DiagTwoFiber G x y),
      DiagTwoFiberIso G t₁ t₂ ↔ fiberToHom G t₁ = fiberToHom G t₂) ∧
    (∀ x y (f : G.Hom x y), fiberToHom G (homToFiber G f) = f) ∧
    (∀ x y (t : DiagTwoFiber G x y), DiagTwoFiberIso G (homToFiber G (fiberToHom G t)) t) ∧
    (DiagIsMono G ↔ HasTrivialStabilizers G) :=
  ⟨fun _ _ t₁ t₂ m₁ m₂ => diagTwoFiberHom_unique G t₁ t₂ m₁ m₂,
   fun _ _ t₁ t₂ => diagTwoFiberIso_iff_fiberToHom G t₁ t₂,
   fun _ _ f => fiberToHom_homToFiber G f,
   fun _ _ t => homToFiber_fiberToHom_iso G t,
   diagIsMono_iff_trivial_stabilizers G⟩

/-! ### Part 2: Classifying Stacks `B(μ₂)` vs. `B(𝔾_m)` over `ℤ_{(2)}` -/

private theorem classifyingZ2_not_diagIsMono : ¬ DiagIsMono classifyingZ2 := by
  intro hmono
  have htriv : HasTrivialStabilizers classifyingZ2 :=
    (diagIsMono_iff_trivial_stabilizers classifyingZ2).mp hmono
  have htf : true = false := htriv () true
  cases htf

private theorem int_sq_eq_sq_iff (n d : Int) (h : n * n = d * d) : n = d ∨ n = -d := by
  have hfac : (n - d) * (n + d) = 0 := by
    have h1 : (n - d) * (n + d) = n * n - d * d := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm d n]
      omega
    rw [h1, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hfac with hsub | hadd
  · left; omega
  · right; omega

private theorem mu2_subset_dvrUnit2 (x : QNz) (hx : InMu2 x) : InDVRUnit2 x := by
  unfold InMu2 qEq qMul qOne at hx
  dsimp only at hx
  rw [Int.mul_one, Int.one_mul] at hx
  rcases int_sq_eq_sq_iff x.num x.den hx with hpos | hneg
  · refine ⟨1, 1, by decide, by decide, ?_⟩
    rw [Int.mul_one, Int.one_mul, hpos]
  · refine ⟨-1, 1, by decide, by decide, ?_⟩
    rw [Int.mul_one, hneg]
    omega

private theorem qTwo_not_dvrUnit2 : ¬ InDVRUnit2 qTwo := by
  rintro ⟨a, b, ha, _, heq⟩
  unfold qTwo at heq
  dsimp only at heq
  omega

private theorem pillar2 :
    ¬ DiagIsMono classifyingZ2 ∧
    (∀ x : QNz, InMu2 x → InDVRUnit2 x) ∧
    ¬ InDVRUnit2 qTwo :=
  ⟨classifyingZ2_not_diagIsMono, mu2_subset_dvrUnit2, qTwo_not_dvrUnit2⟩

/-! ### Part 3: Algebraic-Space vs. Scheme Presentations -/

private theorem scheme_is_algSpace {Obj : Type} (S : StackSiteData Obj) (X : Obj)
    (hX : S.IsScheme X) : IsAlgSpace S X :=
  ⟨X, hX, S.id X, S.etale_id X⟩

private theorem smooth_pres_iff {Obj : Type} (S : StackSiteData Obj) (X : Obj) :
    HasSmoothAlgSpacePres S X ↔ HasSmoothSchemePres S X := by
  constructor
  · rintro ⟨A, ⟨U, hU, e, he⟩, p, hp⟩
    exact ⟨U, hU, S.comp e p, S.smooth_comp (S.etale_imp_smooth he) hp⟩
  · rintro ⟨U, hU, p, hp⟩
    exact ⟨U, scheme_is_algSpace S U hU, p, hp⟩

private theorem etale_pres_iff {Obj : Type} (S : StackSiteData Obj) (X : Obj) :
    HasEtaleAlgSpacePres S X ↔ HasEtaleSchemePres S X := by
  constructor
  · rintro ⟨A, ⟨U, hU, e, he⟩, p, hp⟩
    exact ⟨U, hU, S.comp e p, S.etale_comp he hp⟩
  · rintro ⟨U, hU, p, hp⟩
    exact ⟨U, scheme_is_algSpace S U hU, p, hp⟩

private theorem pillar3 {Obj : Type} (S : StackSiteData Obj) (X : Obj) :
    (S.IsScheme X → IsAlgSpace S X) ∧
    (HasSmoothAlgSpacePres S X ↔ HasSmoothSchemePres S X) ∧
    (HasEtaleAlgSpacePres S X ↔ HasEtaleSchemePres S X) :=
  ⟨scheme_is_algSpace S X, smooth_pres_iff S X, etale_pres_iff S X⟩

/-! ### Part 4: Loss of Tautological Identity Presentations & Concrete Witness -/

private theorem nonscheme_algSpace_no_iso_scheme_pres {Obj : Type} (S : StackSiteData Obj) (X : Obj)
    (_hA : IsAlgSpace S X) (hns : ¬ S.IsScheme X) :
    S.IsEtaleSurj (S.id X) ∧ S.IsSmoothSurj (S.id X) ∧
    ∀ U, S.IsScheme U → ∀ p : S.Hom U X, ¬ IsSiteIso S p := by
  refine ⟨S.etale_id X, S.etale_imp_smooth (S.etale_id X), ?_⟩
  intro U hU p hiso
  rcases hiso with ⟨q, hpq, hqp⟩
  exact hns (S.scheme_iso_inv p q hpq hqp hU)

private def miniHom : Bool → Bool → Type
  | false, false => Unit
  | false, true => Unit
  | true, true => Unit
  | true, false => Empty

private def miniId : ∀ b : Bool, miniHom b b
  | false => ()
  | true => ()

private def miniComp : ∀ {a b c : Bool}, miniHom a b → miniHom b c → miniHom a c
  | false, false, false, _, _ => ()
  | false, false, true, _, _ => ()
  | false, true, true, _, _ => ()
  | true, true, true, _, _ => ()
  | false, true, false, _, g => Empty.elim g
  | true, false, false, f, _ => Empty.elim f
  | true, false, true, f, _ => Empty.elim f
  | true, true, false, _, g => Empty.elim g

private def concreteSite : StackSiteData Bool where
  Hom := miniHom
  id := miniId
  comp := miniComp
  id_comp := by
    intro a b f
    cases a <;> cases b <;> cases f <;> rfl
  comp_id := by
    intro a b f
    cases a <;> cases b <;> cases f <;> rfl
  IsScheme b := b = false
  IsEtaleSurj _ := True
  IsSmoothSurj _ := True
  etale_id _ := trivial
  etale_comp _ _ := trivial
  etale_imp_smooth _ := trivial
  smooth_comp _ _ := trivial
  scheme_iso_inv := by
    intro X Y _ g _ _ hX
    cases hX
    cases Y with
    | false => rfl
    | true => exact Empty.elim g

private theorem concrete_nonscheme_witness :
    ∃ (Obj : Type) (S : StackSiteData Obj) (X₀ : Obj),
      IsAlgSpace S X₀ ∧ ¬ S.IsScheme X₀ ∧ HasEtaleSchemePres S X₀ := by
  refine ⟨Bool, concreteSite, true, ?_, ?_, ?_⟩
  · exact ⟨false, rfl, (), trivial⟩
  · intro h
    cases h
  · exact ⟨false, rfl, (), trivial⟩

private theorem pillar4 :
    (∀ {Obj : Type} (S : StackSiteData Obj) (X : Obj),
      IsAlgSpace S X → ¬ S.IsScheme X →
      S.IsEtaleSurj (S.id X) ∧ S.IsSmoothSurj (S.id X) ∧
      ∀ U, S.IsScheme U → ∀ p : S.Hom U X, ¬ IsSiteIso S p) ∧
    (∃ (Obj : Type) (S : StackSiteData Obj) (X₀ : Obj),
      IsAlgSpace S X₀ ∧ ¬ S.IsScheme X₀ ∧ HasEtaleSchemePres S X₀) :=
  ⟨fun S X hA hns => nonscheme_algSpace_no_iso_scheme_pres S X hA hns, concrete_nonscheme_witness⟩

end OMA.S_mo_48196

theorem OMA.solution : type_of% @OMA.S_mo_48196.main :=
  ⟨fun G => OMA.S_mo_48196.pillar1 G,
   OMA.S_mo_48196.pillar2,
   fun S X => OMA.S_mo_48196.pillar3 S X,
   OMA.S_mo_48196.pillar4⟩
