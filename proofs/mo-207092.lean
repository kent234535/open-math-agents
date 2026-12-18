import OMAStatements.S_mo_207092

namespace OMA.P_mo_207092

open OMA.S_mo_207092

/-! ### Section 1: Extensionality and Auxiliary Simplicial Maps -/

private theorem pshHom_ext {C : SmallCat} {G H : Presheaf C}
    {α β : PShHom C G H} (h : ∀ (U : C.Obj) (x : G.obj U), α.app U x = β.app U x) :
    α = β := by
  cases α with
  | mk app₁ nat₁ =>
    cases β with
    | mk app₂ nat₂ =>
      have happ : app₁ = app₂ := by
        funext U x
        exact h U x
      subst happ
      rfl

private theorem simpHom_ext {F₁ F₂ : SimpPSh}
    {α β : SimpHom F₁ F₂} (h : ∀ (n : Nat) (x : F₁.obj n), α.app n x = β.app n x) :
    α = β := by
  cases α with
  | mk app₁ nat₁ =>
    cases β with
    | mk app₂ nat₂ =>
      have happ : app₁ = app₂ := by
        funext n x
        exact h n x
      subst happ
      rfl

private theorem simpMap_ext {m n : Nat} {φ ψ : SimpMap m n}
    (h : ∀ i : Fin (m + 1), φ.fn i = ψ.fn i) : φ = ψ := by
  cases φ with
  | mk fn₁ mono₁ =>
    cases ψ with
    | mk fn₂ mono₂ =>
      have hfn : fn₁ = fn₂ := by
        funext i
        exact h i
      subst hfn
      rfl

private def simpIota (n : Nat) : SimpMap 0 n where
  fn _ := ⟨0, Nat.zero_lt_succ n⟩
  mono _ := Nat.le_refl 0

private def simpPair {n : Nat} (k : Fin (n + 1)) : SimpMap 1 n where
  fn i := if i.val = 0 then ⟨0, Nat.zero_lt_succ n⟩ else k
  mono {i j} hij := by
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      exact Nat.zero_le _
    · have hi1 : i.val = 1 := by
        have hlt : i.val < 2 := i.isLt
        omega
      have hj1 : j.val = 1 := by
        have hlt : j.val < 2 := j.isLt
        omega
      have hj0 : j.val ≠ 0 := by omega
      simp only [hi, hj0, ↓reduceIte]
      exact Nat.le_refl k.val

private theorem simpIota_zero : simpIota 0 = simpId 0 := by
  apply simpMap_ext
  intro i
  apply Fin.ext
  have hlt : i.val < 1 := i.isLt
  omega

private theorem simpPair_comp_d0 {m n : Nat} (φ : SimpMap m n) :
    simpComp (simpPair (φ.fn ⟨0, Nat.zero_lt_succ m⟩)) simpD0 =
      simpComp φ (simpIota m) := by
  apply simpMap_ext
  intro i
  rfl

private theorem simpPair_comp_d1 {m n : Nat} (φ : SimpMap m n) :
    simpComp (simpPair (φ.fn ⟨0, Nat.zero_lt_succ m⟩)) simpD1 = simpIota n := by
  apply simpMap_ext
  intro i
  rfl

private theorem simp_eq_const_map (F : SimpPSh) (s : SimpEq F)
    {m n : Nat} (φ : SimpMap m n) :
    F.map (simpComp φ (simpIota m)) s.val = F.map (simpIota n) s.val := by
  rw [← simpPair_comp_d0 φ, F.map_comp, s.property, ← F.map_comp, simpPair_comp_d1 φ]

/-! ### Section 2: Part 1 — True Right Adjoint via Right Kan Extension -/

private def adjTrueToFun {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (F : SimpPSh) (Φ : SimpHom (epsStar H G) F) :
    PShHom C G (epsShriekTrue H F) where
  app U g :=
    { app := fun n u => Φ.app n (G.map u g)
      naturality := fun {m n} φ u =>
        (congrArg (Φ.app n) (G.map_comp u (H.smap φ) g)).trans
          (Φ.naturality φ (G.map u g)) }
  naturality f g := by
    apply simpHom_ext
    intro n u
    exact congrArg (Φ.app n) (G.map_comp f u g).symm

private def adjTrueInvFun {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (F : SimpPSh) (Ψ : PShHom C G (epsShriekTrue H F)) :
    SimpHom (epsStar H G) F where
  app n x := (Ψ.app (H.X n) x).app n (C.id (H.X n))
  naturality {m n} φ x := by
    have h1 : (Ψ.app (H.X n) (G.map (H.smap φ) x)).app n (C.id (H.X n)) =
        (Ψ.app (H.X m) x).app n (C.comp (H.smap φ) (C.id (H.X n))) :=
      congrArg (fun (χ : SimpHom (epsStar H (yoneda C (H.X n))) F) =>
        χ.app n (C.id (H.X n))) (Ψ.naturality (H.smap φ) x)
    have h2 : (Ψ.app (H.X m) x).app n (C.comp (H.smap φ) (C.id (H.X n))) =
        (Ψ.app (H.X m) x).app n (C.comp (C.id (H.X m)) (H.smap φ)) :=
      congrArg ((Ψ.app (H.X m) x).app n) ((C.comp_id (H.smap φ)).trans (C.id_comp (H.smap φ)).symm)
    have h3 : (Ψ.app (H.X m) x).app n (C.comp (C.id (H.X m)) (H.smap φ)) =
        F.map φ ((Ψ.app (H.X m) x).app m (C.id (H.X m))) :=
      (Ψ.app (H.X m) x).naturality φ (C.id (H.X m))
    exact (h1.trans h2).trans h3

private def adjTrueBij {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (F : SimpPSh) :
    Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekTrue H F)) where
  toFun := adjTrueToFun H G F
  invFun := adjTrueInvFun H G F
  left_inv Φ := by
    apply simpHom_ext
    intro n x
    exact congrArg (Φ.app n) (G.map_id (H.X n) x)
  right_inv Ψ := by
    apply pshHom_ext
    intro U g
    apply simpHom_ext
    intro n u
    have h1 : (Ψ.app (H.X n) (G.map u g)).app n (C.id (H.X n)) =
        (Ψ.app U g).app n (C.comp u (C.id (H.X n))) :=
      congrArg (fun (χ : SimpHom (epsStar H (yoneda C (H.X n))) F) =>
        χ.app n (C.id (H.X n))) (Ψ.naturality u g)
    have h2 : (Ψ.app U g).app n (C.comp u (C.id (H.X n))) = (Ψ.app U g).app n u :=
      congrArg ((Ψ.app U g).app n) (C.comp_id u)
    exact h1.trans h2

private theorem part1_true_right_adjoint (C : SmallCat) (H : SimpHypercover C) :
    ∃ (adj : ∀ (G : Presheaf C) (F : SimpPSh),
        Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekTrue H F))),
      (∀ {G' G : Presheaf C} {F : SimpPSh} (α : PShHom C G' G)
          (Φ : SimpHom (epsStar H G) F),
        (adj G' F).toFun (simpCompHom Φ (epsStarMap H α)) =
          pshCompHom ((adj G F).toFun Φ) α) ∧
      (∀ {G : Presheaf C} {F F' : SimpPSh} (β : SimpHom F F')
          (Φ : SimpHom (epsStar H G) F),
        (adj G F').toFun (simpCompHom β Φ) =
          pshCompHom (epsShriekTrueMap H β) ((adj G F).toFun Φ)) ∧
      (∀ (G : Presheaf C) (U : C.Obj) (g : G.obj U) (n : Nat) (u : C.Hom (H.X n) U),
        (((adj G (epsStar H G)).toFun (simpIdHom (epsStar H G))).app U g).app n u =
          G.map u g) ∧
      (∀ (F : SimpPSh) (n : Nat) (Φ : SimpHom (epsStar H (yoneda C (H.X n))) F),
        ((adj (epsShriekTrue H F) F).invFun (pshIdHom C (epsShriekTrue H F))).app n Φ =
          Φ.app n (C.id (H.X n))) ∧
      (∀ (G : Presheaf C),
        simpCompHom
          ((adj (epsShriekTrue H (epsStar H G)) (epsStar H G)).invFun
            (pshIdHom C (epsShriekTrue H (epsStar H G))))
          (epsStarMap H ((adj G (epsStar H G)).toFun (simpIdHom (epsStar H G)))) =
          simpIdHom (epsStar H G)) ∧
      (∀ (F : SimpPSh),
        pshCompHom
          (epsShriekTrueMap H
            ((adj (epsShriekTrue H F) F).invFun (pshIdHom C (epsShriekTrue H F))))
          ((adj (epsShriekTrue H F) (epsStar H (epsShriekTrue H F))).toFun
            (simpIdHom (epsStar H (epsShriekTrue H F)))) =
          pshIdHom C (epsShriekTrue H F)) := by
  refine ⟨adjTrueBij H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G' G F α Φ
    apply pshHom_ext
    intro U g'
    apply simpHom_ext
    intro n u
    exact congrArg (Φ.app n) (α.naturality u g')
  · intro G F F' β Φ
    apply pshHom_ext
    intro U g
    apply simpHom_ext
    intro n u
    rfl
  · intro G U g n u
    rfl
  · intro F n Φ
    rfl
  · intro G
    apply simpHom_ext
    intro n x
    exact G.map_id (H.X n) x
  · intro F
    apply pshHom_ext
    intro U Φ
    apply simpHom_ext
    intro n u
    exact congrArg (Φ.app n) (C.comp_id u)

/-! ### Section 3: Part 2 — LMB Equalizer Functor on Cartesian Presheaves -/

private def constCartesianStr (C : SmallCat) (A : Type) : CartesianStr C (constPSh C A) where
  inv _ a := a
  left_inv _ _ := rfl
  right_inv _ _ := rfl

private def cartToX0 {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (hG : CartesianStr C G) (U : C.Obj) (g : G.obj U) :
    G.obj (H.X 0) :=
  G.map (H.toBase (H.X 0)) (hG.inv (H.toBase U) g)

private theorem cart_map_inv_toBase {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (hG : CartesianStr C G) {U V : C.Obj} (f : C.Hom U V) (g : G.obj V) :
    hG.inv (H.toBase U) (G.map f g) = hG.inv (H.toBase V) g := by
  have h1 : G.map f g = G.map (H.toBase U) (hG.inv (H.toBase V) g) :=
    calc
      G.map f g = G.map f (G.map (H.toBase V) (hG.inv (H.toBase V) g)) :=
        congrArg (G.map f) (hG.right_inv (H.toBase V) g).symm
      _ = G.map (C.comp (H.toBase V) f) (hG.inv (H.toBase V) g) :=
        (G.map_comp (H.toBase V) f (hG.inv (H.toBase V) g)).symm
      _ = G.map (H.toBase U) (hG.inv (H.toBase V) g) := by
        rw [H.toBase_uniq (C.comp (H.toBase V) f) (H.toBase U)]
  rw [h1, hG.left_inv]

private theorem cartToX0_map {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (hG : CartesianStr C G) {U V : C.Obj} (f : C.Hom U V) (g : G.obj V) :
    cartToX0 H G hG U (G.map f g) = cartToX0 H G hG V g := by
  unfold cartToX0
  rw [cart_map_inv_toBase H G hG f g]

private theorem cart_d0_eq_d1 {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (hG : CartesianStr C G) (x : G.obj (H.X 0)) :
    G.map (H.smap simpD0) x = G.map (H.smap simpD1) x := by
  let y := hG.inv (H.toBase (H.X 0)) x
  have hx : x = G.map (H.toBase (H.X 0)) y :=
    (hG.right_inv (H.toBase (H.X 0)) x).symm
  calc
    G.map (H.smap simpD0) x
      = G.map (H.smap simpD0) (G.map (H.toBase (H.X 0)) y) :=
        congrArg (G.map (H.smap simpD0)) hx
    _ = G.map (C.comp (H.toBase (H.X 0)) (H.smap simpD0)) y :=
        (G.map_comp (H.toBase (H.X 0)) (H.smap simpD0) y).symm
    _ = G.map (H.toBase (H.X 1)) y := by
        rw [H.toBase_uniq (C.comp (H.toBase (H.X 0)) (H.smap simpD0)) (H.toBase (H.X 1))]
    _ = G.map (C.comp (H.toBase (H.X 0)) (H.smap simpD1)) y := by
        rw [H.toBase_uniq (C.comp (H.toBase (H.X 0)) (H.smap simpD1)) (H.toBase (H.X 1))]
    _ = G.map (H.smap simpD1) (G.map (H.toBase (H.X 0)) y) :=
        G.map_comp (H.toBase (H.X 0)) (H.smap simpD1) y
    _ = G.map (H.smap simpD1) x :=
        congrArg (G.map (H.smap simpD1)) hx.symm

private theorem cart_iota_cartToX0 {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (hG : CartesianStr C G) (n : Nat) (x : G.obj (H.X n)) :
    G.map (H.smap (simpIota n)) (cartToX0 H G hG (H.X n) x) = x := by
  unfold cartToX0
  rw [← G.map_comp, H.toBase_uniq (C.comp (H.toBase (H.X 0)) (H.smap (simpIota n))) (H.toBase (H.X n))]
  exact hG.right_inv (H.toBase (H.X n)) x

private def adjLMBToFun {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (hG : CartesianStr C G) (F : SimpPSh)
    (Φ : SimpHom (epsStar H G) F) : PShHom C G (epsShriekLMB C F) where
  app U g :=
    ⟨Φ.app 0 (cartToX0 H G hG U g),
      calc
        F.map simpD0 (Φ.app 0 (cartToX0 H G hG U g))
          = Φ.app 1 (G.map (H.smap simpD0) (cartToX0 H G hG U g)) :=
            (Φ.naturality simpD0 (cartToX0 H G hG U g)).symm
        _ = Φ.app 1 (G.map (H.smap simpD1) (cartToX0 H G hG U g)) :=
            congrArg (Φ.app 1) (cart_d0_eq_d1 H G hG (cartToX0 H G hG U g))
        _ = F.map simpD1 (Φ.app 0 (cartToX0 H G hG U g)) :=
            Φ.naturality simpD1 (cartToX0 H G hG U g)⟩
  naturality f g := by
    apply Subtype.ext
    exact congrArg (Φ.app 0) (cartToX0_map H G hG f g)

private def adjLMBInvFun {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (F : SimpPSh)
    (Ψ : PShHom C G (epsShriekLMB C F)) : SimpHom (epsStar H G) F where
  app n x := F.map (simpIota n) (Ψ.app (H.X n) x).val
  naturality {m n} φ x := by
    change F.map (simpIota n) (Ψ.app (H.X n) (G.map (H.smap φ) x)).val =
      F.map φ (F.map (simpIota m) (Ψ.app (H.X m) x).val)
    rw [Ψ.naturality (H.smap φ) x, ← F.map_comp]
    exact (simp_eq_const_map F (Ψ.app (H.X m) x) φ).symm

private def adjLMBBij {C : SmallCat} (H : SimpHypercover C)
    (G : Presheaf C) (hG : CartesianStr C G) (F : SimpPSh) :
    Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekLMB C F)) where
  toFun := adjLMBToFun H G hG F
  invFun := adjLMBInvFun H G F
  left_inv Φ := by
    apply simpHom_ext
    intro n x
    calc
      F.map (simpIota n) (Φ.app 0 (cartToX0 H G hG (H.X n) x))
        = Φ.app n (G.map (H.smap (simpIota n)) (cartToX0 H G hG (H.X n) x)) :=
          (Φ.naturality (simpIota n) (cartToX0 H G hG (H.X n) x)).symm
      _ = Φ.app n x :=
          congrArg (Φ.app n) (cart_iota_cartToX0 H G hG n x)
  right_inv Ψ := by
    apply pshHom_ext
    intro U g
    apply Subtype.ext
    change F.map (simpIota 0) (Ψ.app (H.X 0) (cartToX0 H G hG U g)).val = (Ψ.app U g).val
    rw [simpIota_zero, F.map_id]
    unfold cartToX0
    rw [Ψ.naturality (H.toBase (H.X 0))]
    change (Ψ.app H.base (hG.inv (H.toBase U) g)).val = (Ψ.app U g).val
    have hnat : Ψ.app U (G.map (H.toBase U) (hG.inv (H.toBase U) g)) =
        Ψ.app H.base (hG.inv (H.toBase U) g) :=
      Ψ.naturality (H.toBase U) (hG.inv (H.toBase U) g)
    rw [← hnat, hG.right_inv]

private theorem cartToX0_nat {C : SmallCat} (H : SimpHypercover C)
    {G' G : Presheaf C} (hG' : CartesianStr C G') (hG : CartesianStr C G)
    (α : PShHom C G' G) (U : C.Obj) (g' : G'.obj U) :
    cartToX0 H G hG U (α.app U g') = α.app (H.X 0) (cartToX0 H G' hG' U g') := by
  unfold cartToX0
  rw [α.naturality (H.toBase (H.X 0))]
  apply congrArg (G.map (H.toBase (H.X 0)))
  have h1 : α.app U g' = G.map (H.toBase U) (α.app H.base (hG'.inv (H.toBase U) g')) := by
    rw [← α.naturality (H.toBase U), hG'.right_inv]
  rw [h1, hG.left_inv]

private theorem part2_lmb_cartesian_adjoint (C : SmallCat) (H : SimpHypercover C) :
    (∀ F : SimpPSh, Nonempty (CartesianStr C (epsShriekLMB C F))) ∧
    (∃ (adjLMB : ∀ (G : Presheaf C), CartesianStr C G → ∀ (F : SimpPSh),
          Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekLMB C F))),
      (∀ {G' G : Presheaf C} (hG' : CartesianStr C G') (hG : CartesianStr C G)
          {F : SimpPSh} (α : PShHom C G' G) (Φ : SimpHom (epsStar H G) F),
        (adjLMB G' hG' F).toFun (simpCompHom Φ (epsStarMap H α)) =
          pshCompHom ((adjLMB G hG F).toFun Φ) α) ∧
      (∀ {G : Presheaf C} (hG : CartesianStr C G) {F F' : SimpPSh}
          (β : SimpHom F F') (Φ : SimpHom (epsStar H G) F),
        (adjLMB G hG F').toFun (simpCompHom β Φ) =
          pshCompHom (epsShriekLMBMap C β) ((adjLMB G hG F).toFun Φ))) := by
  refine ⟨fun F => ⟨constCartesianStr C (SimpEq F)⟩, adjLMBBij H, ?_, ?_⟩
  · intro G' G hG' hG F α Φ
    apply pshHom_ext
    intro U g'
    apply Subtype.ext
    change Φ.app 0 (α.app (H.X 0) (cartToX0 H G' hG' U g')) =
      Φ.app 0 (cartToX0 H G hG U (α.app U g'))
    rw [cartToX0_nat H hG' hG α U g']
  · intro G hG F F' β Φ
    apply pshHom_ext
    intro U g
    apply Subtype.ext
    rfl

/-! ### Section 4: Part 3 — Concrete Non-Cartesian Counterexample on `AffinePowCat` -/

private theorem repA1_not_cartesian :
    ¬ Nonempty (CartesianStr AffinePowCat repA1) := by
  intro ⟨h⟩
  let id1 : repA1.obj (1 : Nat) := AffinePowCat.id (1 : Nat)
  let u : repA1.obj (0 : Nat) := h.inv (cechHypercover.toBase (1 : Nat)) id1
  have hu : repA1.map (cechHypercover.toBase (1 : Nat)) u = id1 :=
    h.right_inv (cechHypercover.toBase (1 : Nat)) id1
  have hfalse : u (fun i => Fin.elim0 i) ⟨0, Nat.zero_lt_succ 0⟩ = false :=
    congrFun (congrFun hu (fun _ => false)) ⟨0, Nat.zero_lt_succ 0⟩
  have htrue : u (fun i => Fin.elim0 i) ⟨0, Nat.zero_lt_succ 0⟩ = true :=
    congrFun (congrFun hu (fun _ => true)) ⟨0, Nat.zero_lt_succ 0⟩
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

private theorem simpEq_repA1_const
    (s : SimpEq (epsStar cechHypercover repA1)) (v : Fin 1 → Bool) :
    s.val v ⟨0, Nat.zero_lt_succ 0⟩ =
      s.val (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩ := by
  let f : (Fin 1 → Bool) → (Fin 1 → Bool) := s.val
  let w : Fin 2 → Bool := fun i => if i.val = 0 then false else v ⟨0, Nat.zero_lt_succ 0⟩
  have h : f (fun i => w (simpD0.fn i)) ⟨0, Nat.zero_lt_succ 0⟩ =
      f (fun i => w (simpD1.fn i)) ⟨0, Nat.zero_lt_succ 0⟩ :=
    congrFun (congrFun s.property w) ⟨0, Nat.zero_lt_succ 0⟩
  have hw0 : (fun i : Fin 1 => w (simpD0.fn i)) = v := by
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := by
      apply Fin.ext
      have hlt : i.val < 1 := i.isLt
      omega
    subst hi
    rfl
  have hw1 : (fun i : Fin 1 => w (simpD1.fn i)) = (fun _ => false) := by
    funext i
    rfl
  calc
    f v ⟨0, Nat.zero_lt_succ 0⟩
      = f (fun i => w (simpD0.fn i)) ⟨0, Nat.zero_lt_succ 0⟩ :=
        congrArg (fun g => f g ⟨0, Nat.zero_lt_succ 0⟩) hw0.symm
    _ = f (fun i => w (simpD1.fn i)) ⟨0, Nat.zero_lt_succ 0⟩ := h
    _ = f (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩ :=
        congrArg (fun g => f g ⟨0, Nat.zero_lt_succ 0⟩) hw1

private theorem simpEq_repA1_ext
    {s₁ s₂ : SimpEq (epsStar cechHypercover repA1)}
    (h : s₁.val (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩ =
      s₂.val (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩) : s₁ = s₂ := by
  apply Subtype.ext
  funext v i
  have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := by
    apply Fin.ext
    have hlt : i.val < 1 := i.isLt
    omega
  subst hi
  rw [simpEq_repA1_const s₁ v, simpEq_repA1_const s₂ v, h]

private def pshToBool
    (Ψ : PShHom AffinePowCat repA1
      (epsShriekLMB AffinePowCat (epsStar cechHypercover repA1))) : Bool :=
  (Ψ.app (1 : Nat) (AffinePowCat.id (1 : Nat))).val (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩

private theorem pshToBool_injective
    {Ψ₁ Ψ₂ : PShHom AffinePowCat repA1
      (epsShriekLMB AffinePowCat (epsStar cechHypercover repA1))}
    (h : pshToBool Ψ₁ = pshToBool Ψ₂) : Ψ₁ = Ψ₂ := by
  let oneObj : AffinePowCat.Obj := (1 : Nat)
  have h1 : Ψ₁.app oneObj (AffinePowCat.id oneObj) =
      Ψ₂.app oneObj (AffinePowCat.id oneObj) :=
    simpEq_repA1_ext h
  apply pshHom_ext
  intro U u
  have hnat1 : Ψ₁.app U u = Ψ₁.app oneObj (AffinePowCat.id oneObj) :=
    Ψ₁.naturality u (AffinePowCat.id oneObj)
  have hnat2 : Ψ₂.app U u = Ψ₂.app oneObj (AffinePowCat.id oneObj) :=
    Ψ₂.naturality u (AffinePowCat.id oneObj)
  exact (hnat1.trans h1).trans hnat2.symm

private def endId :
    SimpHom (epsStar cechHypercover repA1) (epsStar cechHypercover repA1) :=
  simpIdHom (epsStar cechHypercover repA1)

private def endFalse :
    SimpHom (epsStar cechHypercover repA1) (epsStar cechHypercover repA1) where
  app _ _ _ _ := false
  naturality _ _ := rfl

private def endTrue :
    SimpHom (epsStar cechHypercover repA1) (epsStar cechHypercover repA1) where
  app _ _ _ _ := true
  naturality _ _ := rfl

private theorem endId_ne_endFalse : endId ≠ endFalse := by
  intro h
  have h0 : endId.app 0 (AffinePowCat.id (1 : Nat)) (fun _ => true) ⟨0, Nat.zero_lt_succ 0⟩ =
      endFalse.app 0 (AffinePowCat.id (1 : Nat)) (fun _ => true) ⟨0, Nat.zero_lt_succ 0⟩ := by
    rw [h]
  exact Bool.false_ne_true h0.symm

private theorem endId_ne_endTrue : endId ≠ endTrue := by
  intro h
  have h0 : endId.app 0 (AffinePowCat.id (1 : Nat)) (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩ =
      endTrue.app 0 (AffinePowCat.id (1 : Nat)) (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩ := by
    rw [h]
  exact Bool.false_ne_true h0

private theorem endFalse_ne_endTrue : endFalse ≠ endTrue := by
  intro h
  have h0 : endFalse.app 0 (AffinePowCat.id (1 : Nat)) (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩ =
      endTrue.app 0 (AffinePowCat.id (1 : Nat)) (fun _ => false) ⟨0, Nat.zero_lt_succ 0⟩ := by
    rw [h]
  exact Bool.false_ne_true h0

private theorem part3_no_lmb_bijection
    (B : Bijection
      (SimpHom (epsStar cechHypercover repA1) (epsStar cechHypercover repA1))
      (PShHom AffinePowCat repA1
        (epsShriekLMB AffinePowCat (epsStar cechHypercover repA1)))) : False := by
  let f : SimpHom (epsStar cechHypercover repA1) (epsStar cechHypercover repA1) → Bool :=
    fun Φ => pshToBool (B.toFun Φ)
  have hf : ∀ {Φ₁ Φ₂}, f Φ₁ = f Φ₂ → Φ₁ = Φ₂ := by
    intro Φ₁ Φ₂ h
    have hB : B.toFun Φ₁ = B.toFun Φ₂ := pshToBool_injective h
    calc
      Φ₁ = B.invFun (B.toFun Φ₁) := (B.left_inv Φ₁).symm
      _ = B.invFun (B.toFun Φ₂) := congrArg B.invFun hB
      _ = Φ₂ := B.left_inv Φ₂
  cases h1 : f endId <;> cases h2 : f endFalse <;> cases h3 : f endTrue
  · exact endId_ne_endFalse (hf (h1.trans h2.symm))
  · exact endId_ne_endFalse (hf (h1.trans h2.symm))
  · exact endId_ne_endTrue (hf (h1.trans h3.symm))
  · exact endFalse_ne_endTrue (hf (h2.trans h3.symm))
  · exact endFalse_ne_endTrue (hf (h2.trans h3.symm))
  · exact endId_ne_endTrue (hf (h1.trans h3.symm))
  · exact endId_ne_endFalse (hf (h1.trans h2.symm))
  · exact endId_ne_endFalse (hf (h1.trans h2.symm))

end OMA.P_mo_207092

theorem OMA.solution : type_of% @OMA.S_mo_207092.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_207092.part1_true_right_adjoint
  · exact OMA.P_mo_207092.part2_lmb_cartesian_adjoint
  · exact ⟨OMA.P_mo_207092.repA1_not_cartesian,
      ⟨OMA.P_mo_207092.constCartesianStr OMA.S_mo_207092.AffinePowCat Bool⟩,
      OMA.P_mo_207092.part3_no_lmb_bijection⟩
