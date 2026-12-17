import OMAStatements.S_mse_2728171

namespace OMA.P_mse_2728171

open OMA.S_mse_2728171

-- Helper lemma: inverse of identity in a groupoid
private lemma gpd_inv_id (G : SmallGroupoid) (x : G.Obj) :
    G.inv (G.id x) = G.id x := by
  calc
    G.inv (G.id x) = G.comp (G.inv (G.id x)) (G.id x) := (G.comp_id _).symm
    _ = G.id x := G.inv_comp (G.id x)

-- Part 1: Groupoid action invertibility
private lemma gpd_act_inv (G : SmallGroupoid) (F : GpdAction G) {x y : G.Obj} (g : G.Hom x y) :
    (∀ s, F.act (G.inv g) (F.act g s) = s) ∧
    (∀ t, F.act g (F.act (G.inv g) t) = t) := by
  constructor
  · intro s
    rw [← F.act_comp, G.inv_comp, F.act_id]
  · intro t
    rw [← F.act_comp, G.comp_inv, F.act_id]

-- Part 2: Morita equivalence BG ≃ Bπ₁(G, x₀)
private lemma gpd_action_hom_ext {G : SmallGroupoid} {F₁ F₂ : GpdAction G}
    {f₁ f₂ : GpdActionHom F₁ F₂} (h : ∀ x s, f₁.app x s = f₂.app x s) :
    f₁ = f₂ := by
  cases f₁
  cases f₂
  congr
  funext x s
  exact h x s

private lemma morita_res_ind (G : SmallGroupoid) (x₀ : G.Obj) (γ : ∀ x, G.Hom x₀ x)
    (hγ : γ x₀ = G.id x₀) (S : GpdAction (VertexGroup G x₀)) :
    ∃ (φ : GpdActionHom (resAction G x₀ (indAction G x₀ γ S)) S)
      (ψ : GpdActionHom S (resAction G x₀ (indAction G x₀ γ S))),
      (∀ u s, ψ.app u (φ.app u s) = s) ∧ (∀ u s, φ.app u (ψ.app u s) = s) := by
  have hloop : ∀ g : G.Hom x₀ x₀,
      G.comp (G.inv (γ x₀)) (G.comp g (γ x₀)) = g := by
    intro g
    rw [hγ, gpd_inv_id, G.comp_id, G.id_comp]
  refine ⟨⟨fun _ s => s, ?_⟩, ⟨fun _ s => s, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro (u : Unit) (v : Unit) g s
    cases u; cases v
    change S.act (x := ()) (y := ()) (G.comp (G.inv (γ x₀)) (G.comp g (γ x₀))) s =
      S.act (x := ()) (y := ()) g s
    rw [hloop g]
  · intro (u : Unit) (v : Unit) g s
    cases u; cases v
    change S.act (x := ()) (y := ()) g s =
      S.act (x := ()) (y := ()) (G.comp (G.inv (γ x₀)) (G.comp g (γ x₀))) s
    rw [hloop g]

private lemma morita_ind_res (G : SmallGroupoid) (x₀ : G.Obj) (γ : ∀ x, G.Hom x₀ x)
    (F : GpdAction G) :
    ∃ (η : GpdActionHom (indAction G x₀ γ (resAction G x₀ F)) F)
      (ε : GpdActionHom F (indAction G x₀ γ (resAction G x₀ F))),
      (∀ x s, ε.app x (η.app x s) = s) ∧ (∀ x s, η.app x (ε.app x s) = s) := by
  refine ⟨⟨fun x s => F.act (γ x) s, ?_⟩, ⟨fun x s => F.act (G.inv (γ x)) s, ?_⟩, ?_, ?_⟩
  · intro x y g (s : F.stalk x₀)
    change F.act (γ y) (F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) s) =
      F.act g (F.act (γ x) s)
    rw [← F.act_comp, G.comp_assoc, G.comp_inv, G.id_comp, F.act_comp]
  · intro x y g s
    change F.act (G.inv (γ y)) (F.act g s) =
      F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) (F.act (G.inv (γ x)) s)
    rw [← F.act_comp, ← F.act_comp, ← G.comp_assoc (G.inv (γ y)), ← G.comp_assoc g,
      G.comp_inv, G.comp_id]
  · intro x s
    exact (gpd_act_inv G F (γ x)).1 s
  · intro x s
    exact (gpd_act_inv G F (γ x)).2 s

private lemma morita_hom_equiv (G : SmallGroupoid) (x₀ : G.Obj) (γ : ∀ x, G.Hom x₀ x)
    (hγ : γ x₀ = G.id x₀) (F₁ F₂ : GpdAction G) :
    ∃ (toV : GpdActionHom F₁ F₂ → GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂))
      (fromV : GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂) → GpdActionHom F₁ F₂),
      (∀ f, fromV (toV f) = f) ∧ (∀ g, toV (fromV g) = g) := by
  let toV : GpdActionHom F₁ F₂ → GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂) :=
    fun f => ⟨fun _ s => f.app x₀ s, fun g s => f.equivar g s⟩
  let fromV : GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂) → GpdActionHom F₁ F₂ :=
    fun h =>
      { app := fun x s => F₂.act (γ x) (h.app () (F₁.act (G.inv (γ x)) s))
        equivar := by
          intro x y g s
          have heq := h.equivar (x := ()) (y := ())
            (G.comp (G.inv (γ y)) (G.comp g (γ x))) (F₁.act (G.inv (γ x)) s)
          have h1 : (resAction G x₀ F₁).act (x := ()) (y := ())
              (G.comp (G.inv (γ y)) (G.comp g (γ x)))
              (F₁.act (G.inv (γ x)) s) = F₁.act (G.inv (γ y)) (F₁.act g s) := by
            change F₁.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) (F₁.act (G.inv (γ x)) s) =
              F₁.act (G.inv (γ y)) (F₁.act g s)
            rw [← F₁.act_comp, ← F₁.act_comp, ← G.comp_assoc (G.inv (γ y)), ← G.comp_assoc g,
              G.comp_inv, G.comp_id]
          rw [h1] at heq
          rw [heq]
          let t : F₂.stalk x₀ := h.app () (F₁.act (G.inv (γ x)) s)
          change F₂.act (γ y) (F₂.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) t) =
            F₂.act g (F₂.act (γ x) t)
          rw [← F₂.act_comp, G.comp_assoc, G.comp_inv, G.id_comp, F₂.act_comp] }
  refine ⟨toV, fromV, ?_, ?_⟩
  · intro f
    apply gpd_action_hom_ext
    intro x s
    change F₂.act (γ x) (f.app x₀ (F₁.act (G.inv (γ x)) s)) = f.app x s
    rw [f.equivar, ← F₂.act_comp, G.comp_inv, F₂.act_id]
  · intro h
    apply gpd_action_hom_ext
    intro (u : Unit) (s : F₁.stalk x₀)
    cases u
    change F₂.act (γ x₀) (h.app () (F₁.act (G.inv (γ x₀)) s)) = h.app () s
    rw [hγ, gpd_inv_id, F₁.act_id]
    exact F₂.act_id x₀ (h.app () s)

-- Part 3: Galois orbit-stabilizer correspondence
private lemma galois_stabilizer (G : SmallGroupoid) (x₀ : G.Obj)
    (S : GpdAction (VertexGroup G x₀)) (s₀ : S.stalk ()) :
    S.act (G.id x₀) s₀ = s₀ ∧
    (∀ g₁ g₂ : G.Hom x₀ x₀, S.act g₁ s₀ = s₀ → S.act g₂ s₀ = s₀ →
      S.act (G.comp g₁ g₂) s₀ = s₀) ∧
    (∀ g : G.Hom x₀ x₀, S.act g s₀ = s₀ → S.act (G.inv g) s₀ = s₀) ∧
    (∀ g₁ g₂ : G.Hom x₀ x₀, S.act (y := ()) g₁ s₀ = S.act (y := ()) g₂ s₀ ↔
      S.act (G.comp (G.inv g₂) g₁) s₀ = s₀) := by
  refine ⟨S.act_id () s₀, ?_, ?_, ?_⟩
  · intro g₁ g₂ h₁ h₂
    have hc := S.act_comp (x := ()) (y := ()) (z := ()) g₁ g₂ s₀
    change S.act (G.comp g₁ g₂) s₀ = S.act g₁ (S.act g₂ s₀) at hc
    rw [hc, h₂, h₁]
  · intro g hg
    have hinv := (gpd_act_inv (VertexGroup G x₀) S (x := ()) (y := ()) g).1 s₀
    change S.act (G.inv g) (S.act g s₀) = s₀ at hinv
    rw [hg] at hinv
    exact hinv
  · intro g₁ g₂
    constructor
    · intro heq
      have hc := S.act_comp (x := ()) (y := ()) (z := ()) (G.inv g₂) g₁ s₀
      change S.act (G.comp (G.inv g₂) g₁) s₀ = S.act (G.inv g₂) (S.act g₁ s₀) at hc
      rw [hc, heq]
      exact (gpd_act_inv (VertexGroup G x₀) S (x := ()) (y := ()) g₂).1 s₀
    · intro hstab
      have hc := S.act_comp (x := ()) (y := ()) (z := ()) g₂ (G.comp (G.inv g₂) g₁) s₀
      change S.act (G.comp g₂ (G.comp (G.inv g₂) g₁)) s₀ =
        S.act g₂ (S.act (G.comp (G.inv g₂) g₁) s₀) at hc
      rw [hstab, G.comp_assoc, G.comp_inv, G.id_comp] at hc
      exact hc

-- Part 4: Explicit 2-object connected groupoid for Spec ℝ with π₁ = ℤ/2ℤ
private def G_Real : SmallGroupoid where
  Obj := Bool
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun h g => xor h g
  inv := fun g => g
  id_comp := fun g => by cases g <;> rfl
  comp_id := fun g => by cases g <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  inv_comp := fun g => by cases g <;> rfl
  comp_inv := fun g => by cases g <;> rfl

private def F_Complex : GpdAction G_Real where
  stalk := fun _ => Bool
  act := fun g s => xor g s
  act_id := fun _ s => by cases s <;> rfl
  act_comp := fun h g s => by cases h <;> cases g <;> cases s <;> rfl

private def F_SplitReal : GpdAction G_Real where
  stalk := fun _ => Bool
  act := fun _ s => s
  act_id := fun _ _ => rfl
  act_comp := fun _ _ _ => rfl

private lemma spec_real_example :
    ∃ (G : SmallGroupoid) (x₀ x₁ : G.Obj) (F_C F_triv : GpdAction G),
      x₀ ≠ x₁ ∧
      (∀ a b : F_C.stalk x₀, ∃ g : G.Hom x₀ x₀, F_C.act g a = b) ∧
      (∀ g : G.Hom x₀ x₀, (∃ a : F_C.stalk x₀, F_C.act g a = a) → g = G.id x₀) ∧
      (∃ a b : F_triv.stalk x₀, a ≠ b ∧ ∀ g : G.Hom x₀ x₀, F_triv.act g a = a) ∧
      ¬ ∃ (φ : GpdActionHom F_C F_triv) (ψ : GpdActionHom F_triv F_C),
        ∀ x s, ψ.app x (φ.app x s) = s := by
  refine ⟨G_Real, false, true, F_Complex, F_SplitReal, fun h => Bool.noConfusion h, ?_, ?_, ?_, ?_⟩
  · intro (a : Bool) (b : Bool)
    refine ⟨xor a b, ?_⟩
    change xor (xor a b) a = b
    cases a <;> cases b <;> rfl
  · intro (g : Bool) ⟨(a : Bool), ha⟩
    change xor g a = a at ha
    cases g <;> cases a <;> first | rfl | cases ha
  · refine ⟨false, true, fun h => Bool.noConfusion h, fun _ => rfl⟩
  · rintro ⟨φ, ψ, hinv⟩
    have heq := φ.equivar (x := false) (y := false) true false
    change φ.app false true = φ.app false false at heq
    have h1 := hinv false true
    have h2 := hinv false false
    rw [heq] at h1
    rw [h1] at h2
    cases h2

end OMA.P_mse_2728171

theorem OMA.solution : type_of% @OMA.S_mse_2728171.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mse_2728171.gpd_act_inv
  · intro G x₀ γ hγ
    exact ⟨OMA.P_mse_2728171.morita_res_ind G x₀ γ hγ,
      OMA.P_mse_2728171.morita_ind_res G x₀ γ,
      OMA.P_mse_2728171.morita_hom_equiv G x₀ γ hγ⟩
  · exact OMA.P_mse_2728171.galois_stabilizer
  · exact OMA.P_mse_2728171.spec_real_example
