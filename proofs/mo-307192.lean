import OMAStatements.S_mo_307192

namespace OMA.S_mo_307192

section Helpers

/-! ### 1. Basic `CatChain` extensionality and nerve simplex constructors -/

private theorem catChain_ext {C : SmallCat} {n : Nat} {σ₁ σ₂ : CatChain C n}
    (hobj : σ₁.obj = σ₂.obj)
    (hmor : ∀ (i j : Fin (n + 1)) (h : i.val ≤ j.val),
      HEq (σ₁.mor i j h) (σ₂.mor i j h)) : σ₁ = σ₂ := by
  cases σ₁ with
  | mk o1 m1 id1 c1 =>
    cases σ₂ with
    | mk o2 m2 id2 c2 =>
      dsimp only at hobj hmor
      subst hobj
      have hm : m1 = m2 := by
        funext i j h
        exact eq_of_heq (hmor i j h)
      subst hm
      rfl

private theorem catChain0_ext {C : SmallCat} {σ₁ σ₂ : CatChain C 0}
    (h0 : σ₁.obj ⟨0, by omega⟩ = σ₂.obj ⟨0, by omega⟩) : σ₁ = σ₂ := by
  apply catChain_ext
  · funext ⟨v, hv⟩
    cases v with
    | zero => exact h0
    | succ _ => omega
  · intro ⟨i, hi⟩ ⟨j, hj⟩ _
    cases i with
    | zero =>
      cases j with
      | zero =>
        rw [σ₁.mor_id ⟨0, by omega⟩, σ₂.mor_id ⟨0, by omega⟩]
        exact h0 ▸ HEq.rfl
      | succ _ => omega
    | succ _ => omega

private theorem catChain1_ext {C : SmallCat} {σ₁ σ₂ : CatChain C 1}
    (h0 : σ₁.obj ⟨0, by omega⟩ = σ₂.obj ⟨0, by omega⟩)
    (h1 : σ₁.obj ⟨1, by omega⟩ = σ₂.obj ⟨1, by omega⟩)
    (h01 : HEq (σ₁.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
               (σ₂.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))) : σ₁ = σ₂ := by
  apply catChain_ext
  · funext ⟨v, hv⟩
    cases v with
    | zero => exact h0
    | succ v' =>
      cases v' with
      | zero => exact h1
      | succ _ => omega
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij_nat : i ≤ j := hij
    cases i with
    | zero =>
      cases j with
      | zero =>
        rw [σ₁.mor_id ⟨0, by omega⟩, σ₂.mor_id ⟨0, by omega⟩]
        exact h0 ▸ HEq.rfl
      | succ j' =>
        cases j' with
        | zero => exact h01
        | succ _ => omega
    | succ i' =>
      cases i' with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero =>
            rw [σ₁.mor_id ⟨1, by omega⟩, σ₂.mor_id ⟨1, by omega⟩]
            exact h1 ▸ HEq.rfl
          | succ _ => omega
      | succ _ => omega

private def constChain (C : SmallCat) (n : Nat) (X : C.Obj) : CatChain C n where
  obj := fun _ => X
  mor := fun _ _ _ => C.id X
  mor_id := fun _ => rfl
  mor_comp := fun _ _ _ _ _ => C.id_comp (C.id X)

private def arrowChain (C : SmallCat) {X Y : C.Obj} (f : C.Hom X Y) : CatChain C 1 where
  obj := fun i => if i.val = 0 then X else Y
  mor := fun i j h =>
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id X
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id Y
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd (show 1 ≤ 0 from h) (by omega)
    | ⟨_ + 2, hi⟩, _, _ => absurd hi (by omega)
    | _, ⟨_ + 2, hj⟩, _ => absurd hj (by omega)
  mor_id := fun ⟨v, hv⟩ => by
    cases v with
    | zero => rfl
    | succ v' =>
      cases v' with
      | zero => rfl
      | succ _ => omega
  mor_comp := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk => by
    have hij_nat : i ≤ j := hij
    have hjk_nat : j ≤ k := hjk
    cases i with
    | zero =>
      cases j with
      | zero =>
        cases k with
        | zero => exact C.id_comp (C.id X)
        | succ k' =>
          cases k' with
          | zero => exact C.comp_id f
          | succ _ => omega
      | succ j' =>
        cases j' with
        | zero =>
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => exact C.id_comp f
            | succ _ => omega
        | succ _ => omega
    | succ i' =>
      cases i' with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero =>
            cases k with
            | zero => omega
            | succ k' =>
              cases k' with
              | zero => exact C.id_comp (C.id Y)
              | succ _ => omega
          | succ _ => omega
      | succ _ => omega

private def triChain (C : SmallCat) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) : CatChain C 2 where
  obj := fun i =>
    match i.val with
    | 0 => X
    | 1 => Y
    | _ => Z
  mor := fun i j h =>
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id X
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨0, _⟩, ⟨2, _⟩, _ => C.comp g f
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id Y
    | ⟨1, _⟩, ⟨2, _⟩, _ => g
    | ⟨2, _⟩, ⟨2, _⟩, _ => C.id Z
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd (show 1 ≤ 0 from h) (by omega)
    | ⟨2, _⟩, ⟨0, _⟩, h => absurd (show 2 ≤ 0 from h) (by omega)
    | ⟨2, _⟩, ⟨1, _⟩, h => absurd (show 2 ≤ 1 from h) (by omega)
    | ⟨_ + 3, hi⟩, _, _ => absurd hi (by omega)
    | _, ⟨_ + 3, hj⟩, _ => absurd hj (by omega)
  mor_id := fun ⟨v, hv⟩ => by
    cases v with
    | zero => rfl
    | succ v' =>
      cases v' with
      | zero => rfl
      | succ v'' =>
        cases v'' with
        | zero => rfl
        | succ _ => omega
  mor_comp := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk => by
    have hij_nat : i ≤ j := hij
    have hjk_nat : j ≤ k := hjk
    match i, j, k with
    | 0, 0, 0 => exact C.id_comp (C.id X)
    | 0, 0, 1 => exact C.comp_id f
    | 0, 0, 2 => exact C.comp_id (C.comp g f)
    | 0, 1, 1 => exact C.id_comp f
    | 0, 1, 2 => rfl
    | 0, 2, 2 => exact C.id_comp (C.comp g f)
    | 1, 1, 1 => exact C.id_comp (C.id Y)
    | 1, 1, 2 => exact C.comp_id g
    | 1, 2, 2 => exact C.id_comp g
    | 2, 2, 2 => exact C.id_comp (C.id Z)
    | 1, 0, _ | 2, 0, _ | 2, 1, _ | _, 1, 0 | _, 2, 0 | _, 2, 1 => omega
    | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

/-! ### 2. Pillar 1: Minimal Kan Criterion and Rigidity for Groupoid Nerves -/

private theorem nerve_isMinimalKan_iff_isSkeletal (G : SmallGrpd) :
    IsMinimalKan (nerve G) ↔ IsSkeletal G := by
  constructor
  · intro hmin X Y f
    have h0 : HomotRelBdry (nerve G) 0
        (constChain G.toCat 0 X) (constChain G.toCat 0 Y) := by
      refine ⟨arrowChain G.toCat f, ?_, ?_⟩
      · apply catChain0_ext; rfl
      · apply catChain0_ext; rfl
    have heq := hmin 0 _ _ h0
    exact congrArg (fun σ => σ.obj ⟨0, by omega⟩) heq
  · intro hskel n x y hrel
    cases n with
    | zero =>
      rcases hrel with ⟨e, he1, he0⟩
      have hX : e.obj ⟨0, by omega⟩ = x.obj ⟨0, by omega⟩ :=
        congrArg (fun σ => σ.obj ⟨0, by omega⟩) he1
      have hY : e.obj ⟨1, by omega⟩ = y.obj ⟨0, by omega⟩ :=
        congrArg (fun σ => σ.obj ⟨0, by omega⟩) he0
      have hxy : e.obj ⟨0, by omega⟩ = e.obj ⟨1, by omega⟩ :=
        hskel _ _ (e.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
      exact catChain0_ext (hX.symm.trans (hxy.trans hY))
    | succ m =>
      rcases hrel with ⟨hfaces, h, hh1, hh2, hhi⟩
      have hobj : x.obj = y.obj := by
        funext ⟨a, ha⟩
        cases a with
        | zero =>
          have hf := hfaces ⟨1, by omega⟩
          exact congrArg (fun σ => σ.obj ⟨0, by omega⟩) hf
        | succ a' =>
          have hf := hfaces ⟨0, by omega⟩
          exact congrArg (fun σ => σ.obj ⟨a', by omega⟩) hf
      cases m with
      | zero =>
        have h0 : x.obj ⟨0, by omega⟩ = y.obj ⟨0, by omega⟩ := congrFun hobj ⟨0, by omega⟩
        have h1 : x.obj ⟨1, by omega⟩ = y.obj ⟨1, by omega⟩ := congrFun hobj ⟨1, by omega⟩
        have hx02 : HEq (h.mor ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2))
            (x.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
          cases hh1
          exact HEq.rfl
        have hy01 : HEq (h.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
            (y.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
          cases hh2
          exact HEq.rfl
        have hd0 := hhi ⟨0, by omega⟩
        have h1' : h.obj ⟨1, by omega⟩ = x.obj ⟨1, by omega⟩ :=
          congrArg (fun σ => σ.obj ⟨0, by omega⟩) hd0
        have h2' : h.obj ⟨2, by omega⟩ = x.obj ⟨1, by omega⟩ :=
          congrArg (fun σ => σ.obj ⟨1, by omega⟩) hd0
        have hobj12 : h.obj ⟨1, by omega⟩ = h.obj ⟨2, by omega⟩ := h1'.trans h2'.symm
        have h12 : HEq (h.mor ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1))
            (G.id (h.obj ⟨1, by omega⟩)) := by
          have heq_m : HEq (((nerve G).face ⟨0, by omega⟩ h).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
              (((nerve G).degen ⟨0, by omega⟩ ((nerve G).face ⟨0, by omega⟩ x)).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
            rw [hd0]
          have hmor_id : ((nerve G).degen ⟨0, by omega⟩ ((nerve G).face ⟨0, by omega⟩ x)).mor
              ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) = G.id (x.obj ⟨1, by omega⟩) :=
            x.mor_id ⟨1, by omega⟩
          have hid : HEq (G.id (h.obj ⟨1, by omega⟩)) (G.id (x.obj ⟨1, by omega⟩)) :=
            h1' ▸ HEq.rfl
          exact (heq_m.trans (heq_of_eq hmor_id)).trans hid.symm
        have hcomp_id_heq : ∀ {A B C : G.Obj} (hBC : B = C) (u : G.Hom A B) (v : G.Hom B C),
            HEq v (G.id B) → HEq u (G.comp v u) := by
          intro A B C hBC u v hv
          subst hBC
          rw [eq_of_heq hv, G.id_comp]
        have hcomp' : HEq (h.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
            (h.mor ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) :=
          (hcomp_id_heq hobj12 _ _ h12).trans
            (heq_of_eq (h.mor_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (Nat.zero_le 1) (Nat.le_succ 1)))
        exact catChain1_ext h0 h1 (hx02.symm.trans (hcomp'.symm.trans hy01))
      | succ m' =>
        apply catChain_ext hobj
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have hij_nat : i ≤ j := hij
        have hpick : ∃ k : Fin (m' + 3), k.val ≠ i ∧ k.val ≠ j := by
          cases i with
          | zero =>
            cases j with
            | zero => exact ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
            | succ j' =>
              cases j' with
              | zero => exact ⟨⟨2, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
              | succ _ => exact ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
          | succ i' =>
            cases j with
            | zero => omega
            | succ _ => exact ⟨⟨0, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
        rcases hpick with ⟨k, hki, hkj⟩
        have hpre : ∀ (u : Fin (m' + 3)), u.val ≠ k.val →
            ∃ u' : Fin (m' + 2), coface k u' = u := by
          intro ⟨u, hu⟩ hne
          have hne' : u ≠ k.val := hne
          if hlt : u < k.val then
            exact ⟨⟨u, by omega⟩, by simp [coface, hlt]⟩
          else
            refine ⟨⟨u - 1, by omega⟩, ?_⟩
            have hnot : ¬ (u - 1 < k.val) := by omega
            simp only [coface, hnot, ↓reduceDIte]
            apply Fin.ext; dsimp only; omega
        rcases hpre ⟨i, hi⟩ (Ne.symm hki) with ⟨i', hi'⟩
        rcases hpre ⟨j, hj⟩ (Ne.symm hkj) with ⟨j', hj'⟩
        have hij' : i'.val ≤ j'.val := by
          have hvi : (coface k i').val = i := congrArg Fin.val hi'
          have hvj : (coface k j').val = j := congrArg Fin.val hj'
          unfold coface at hvi hvj
          split at hvi <;> split at hvj <;> dsimp only at hvi hvj <;> omega
        have hf := hfaces k
        have hmf : HEq (((nerve G).face k x).mor i' j' hij')
            (((nerve G).face k y).mor i' j' hij') := by
          rw [hf]
        have hmor_congr : ∀ (τ : (nerve G).S (m' + 2))
            {a₁ a₂ b₁ b₂ : Fin (m' + 3)} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
            HEq (τ.mor a₁ b₁ h₁) (τ.mor a₂ b₂ h₂) := by
          intro τ a₁ a₂ b₁ b₂ ha hb h₁ h₂
          cases ha; cases hb; exact HEq.rfl
        have hx_eq : HEq (x.mor ⟨i, hi⟩ ⟨j, hj⟩ hij)
            (((nerve G).face k x).mor i' j' hij') :=
          hmor_congr x hi'.symm hj'.symm _ _
        have hy_eq : HEq (((nerve G).face k y).mor i' j' hij')
            (y.mor ⟨i, hi⟩ ⟨j, hj⟩ hij) :=
          hmor_congr y hi' hj' _ _
        exact hx_eq.trans (hmf.trans hy_eq)

private theorem minimal_nerve_rigidity
    (G₁ G₂ : SmallGrpd) (f : SSetMap (nerve G₁) (nerve G₂))
    (_hskel1 : IsSkeletal G₁) (hskel2 : IsSkeletal G₂)
    (h0_surj : ∀ y : (nerve G₂).S 0, ∃ x : (nerve G₁).S 0, f.map 0 x = y)
    (h0_inj : ∀ x₁ x₂ : (nerve G₁).S 0, f.map 0 x₁ = f.map 0 x₂ → x₁ = x₂)
    (h1_surj : ∀ (x : (nerve G₁).S 0) (e₂ : (nerve G₂).S 1),
      (nerve G₂).face ⟨1, by omega⟩ e₂ = f.map 0 x →
      (nerve G₂).face ⟨0, by omega⟩ e₂ = f.map 0 x →
      ∃ e₁ : (nerve G₁).S 1,
        (nerve G₁).face ⟨1, by omega⟩ e₁ = x ∧
        (nerve G₁).face ⟨0, by omega⟩ e₁ = x ∧
        f.map 1 e₁ = e₂)
    (h1_inj : ∀ (e₁ e₁' : (nerve G₁).S 1), f.map 1 e₁ = f.map 1 e₁' → e₁ = e₁') :
    IsSSetIso f := by
  -- Construct inverse map on 0-simplices and 1-simplices via Classical.choose
  let g0 : (nerve G₂).S 0 → (nerve G₁).S 0 := fun y => Classical.choose (h0_surj y)
  have fg0 : ∀ y, f.map 0 (g0 y) = y := fun y => Classical.choose_spec (h0_surj y)
  have gf0 : ∀ x, g0 (f.map 0 x) = x := fun x => h0_inj _ _ (fg0 (f.map 0 x))
  have h1_surj_all : ∀ e₂ : (nerve G₂).S 1, ∃ e₁ : (nerve G₁).S 1, f.map 1 e₁ = e₂ := by
    intro e₂
    have hxy : e₂.obj ⟨0, by omega⟩ = e₂.obj ⟨1, by omega⟩ :=
      hskel2 _ _ (e₂.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
    let y : (nerve G₂).S 0 := (nerve G₂).face ⟨1, by omega⟩ e₂
    have hy0 : (nerve G₂).face ⟨0, by omega⟩ e₂ = y := catChain0_ext hxy.symm
    have hspec := h1_surj (g0 y) e₂ (fg0 y).symm (hy0.trans (fg0 y).symm)
    rcases hspec with ⟨e₁, _, _, hfe⟩
    exact ⟨e₁, hfe⟩
  let g1 : (nerve G₂).S 1 → (nerve G₁).S 1 := fun e₂ => Classical.choose (h1_surj_all e₂)
  have fg1 : ∀ e₂, f.map 1 (g1 e₂) = e₂ := fun e₂ => Classical.choose_spec (h1_surj_all e₂)
  have gf1 : ∀ e₁, g1 (f.map 1 e₁) = e₁ := fun e₁ => h1_inj _ _ (fg1 (f.map 1 e₁))
  -- Helper: extract 1-simplex from n-simplex along i <= j
  let seg {G : SmallGrpd} {n : Nat} (σ : (nerve G).S n) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
      (nerve G).S 1 :=
    arrowChain G.toCat (σ.mor i j h)
  -- Helper: f.map commutes with extracting 0-simplices
  have hobj_eq : ∀ {n : Nat} (σ : (nerve G₁).S n) (i : Fin (n + 1)),
      constChain G₂.toCat 0 ((f.map n σ).obj i) = f.map 0 (constChain G₁.toCat 0 (σ.obj i)) := by
    intro n
    induction n with
    | zero =>
      intro σ ⟨i, hi⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have hσ : constChain G₁.toCat 0 (σ.obj ⟨0, hi⟩) = σ := catChain0_ext rfl
      rw [hσ]
      exact catChain0_ext rfl
    | succ m ih =>
      intro σ ⟨i, hi⟩
      cases i with
      | zero =>
        have hface := f.map_face ⟨1, by omega⟩ σ
        have h1 := ih ((nerve G₁).face ⟨1, by omega⟩ σ) ⟨0, by omega⟩
        rw [hface] at h1
        exact h1
      | succ i' =>
        have hface := f.map_face ⟨0, by omega⟩ σ
        have h1 := ih ((nerve G₁).face ⟨0, by omega⟩ σ) ⟨i', by omega⟩
        rw [hface] at h1
        exact h1
  -- Helper: f.map commutes with extracting 1-simplices
  have hseg_eq : ∀ {n : Nat} (σ : (nerve G₁).S n) (i j : Fin (n + 1)) (h : i.val ≤ j.val),
      seg (f.map n σ) i j h = f.map 1 (seg σ i j h) := by
    intro n
    induction n with
    | zero =>
      intro σ ⟨i, hi⟩ ⟨j, hj⟩ _
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      have h1 : seg σ ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0) =
          (nerve G₁).degen ⟨0, by omega⟩ σ :=
        catChain1_ext rfl rfl HEq.rfl
      have h2 : seg (f.map 0 σ) ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0) =
          (nerve G₂).degen ⟨0, by omega⟩ (f.map 0 σ) :=
        catChain1_ext rfl rfl HEq.rfl
      rw [h1, h2, f.map_degen]
    | succ m ih =>
      intro σ ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij_nat : i ≤ j := hij
      cases m with
      | zero =>
        cases i with
        | zero =>
          cases j with
          | zero =>
            have hface := f.map_face ⟨1, by omega⟩ σ
            have h0 := ih ((nerve G₁).face ⟨1, by omega⟩ σ) ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0)
            rw [hface] at h0
            exact h0
          | succ j' =>
            cases j' with
            | zero =>
              have h1 : seg σ ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) = σ :=
                catChain1_ext rfl rfl HEq.rfl
              have h2 : seg (f.map 1 σ) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) = f.map 1 σ :=
                catChain1_ext rfl rfl HEq.rfl
              rw [h1, h2]
            | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              cases j' with
              | zero =>
                have hface := f.map_face ⟨0, by omega⟩ σ
                have h0 := ih ((nerve G₁).face ⟨0, by omega⟩ σ) ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0)
                rw [hface] at h0
                exact h0
              | succ _ => omega
          | succ _ => omega
      | succ m' =>
        have hpick : ∃ k : Fin (m' + 3), k.val ≠ i ∧ k.val ≠ j := by
          cases i with
          | zero =>
            cases j with
            | zero => exact ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
            | succ j' =>
              cases j' with
              | zero => exact ⟨⟨2, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
              | succ n => exact ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' => exact ⟨⟨0, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
        rcases hpick with ⟨k, hki, hkj⟩
        have hpre : ∀ (u : Fin (m' + 3)), u.val ≠ k.val →
            ∃ u' : Fin (m' + 2), coface k u' = u := by
          intro ⟨u, hu⟩ hne
          have hne' : u ≠ k.val := hne
          if hlt : u < k.val then
            exact ⟨⟨u, by omega⟩, by simp [coface, hlt]⟩
          else
            refine ⟨⟨u - 1, by omega⟩, ?_⟩
            have hnot : ¬ (u - 1 < k.val) := by omega
            simp only [coface, hnot, ↓reduceDIte]
            apply Fin.ext; dsimp only; omega
        rcases hpre ⟨i, hi⟩ (Ne.symm hki) with ⟨i', hi'⟩
        rcases hpre ⟨j, hj⟩ (Ne.symm hkj) with ⟨j', hj'⟩
        have hij' : i'.val ≤ j'.val := by
          have hvi : (coface k i').val = i := congrArg Fin.val hi'
          have hvj : (coface k j').val = j := congrArg Fin.val hj'
          unfold coface at hvi hvj
          split at hvi <;> split at hvj <;> dsimp only at hvi hvj <;> omega
        have hface := f.map_face k σ
        have h0 := ih ((nerve G₁).face k σ) i' j' hij'
        rw [hface] at h0
        have hseg_congr : ∀ {G : SmallGrpd} {n : Nat} (τ : (nerve G).S n)
            {a₁ a₂ b₁ b₂ : Fin (n + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
            seg τ a₁ b₁ h₁ = seg τ a₂ b₂ h₂ := by
          intro G n τ a₁ a₂ b₁ b₂ ha hb h₁ h₂
          cases ha; cases hb; rfl
        have hl : seg ((nerve G₂).face k (f.map (m' + 2) σ)) i' j' hij' =
            seg (f.map (m' + 2) σ) ⟨i, hi⟩ ⟨j, hj⟩ hij :=
          hseg_congr (f.map (m' + 2) σ) hi' hj' _ _
        have hr : seg ((nerve G₁).face k σ) i' j' hij' = seg σ ⟨i, hi⟩ ⟨j, hj⟩ hij :=
          hseg_congr σ hi' hj' _ _
        rw [hl, hr] at h0
        exact h0
  -- Helper: g0 and g1 give a groupoid functor G₂ -> G₁
  let FObj : G₂.Obj → G₁.Obj := fun Y => (g0 (constChain G₂.toCat 0 Y)).obj ⟨0, by omega⟩
  have hg1_obj0 : ∀ (e₂ : (nerve G₂).S 1),
      (g1 e₂).obj ⟨0, by omega⟩ = FObj (e₂.obj ⟨0, by omega⟩) := by
    intro e₂
    have h1 : f.map 0 ((nerve G₁).face ⟨1, by omega⟩ (g1 e₂)) =
        (nerve G₂).face ⟨1, by omega⟩ e₂ := by
      rw [f.map_face, fg1]
    have h2 : (nerve G₁).face ⟨1, by omega⟩ (g1 e₂) = g0 ((nerve G₂).face ⟨1, by omega⟩ e₂) := by
      rw [← h1, gf0]
    have h3 : (nerve G₂).face ⟨1, by omega⟩ e₂ = constChain G₂.toCat 0 (e₂.obj ⟨0, by omega⟩) :=
      catChain0_ext rfl
    rw [h3] at h2
    exact congrArg (fun σ => σ.obj ⟨0, by omega⟩) h2
  have hg1_obj1 : ∀ (e₂ : (nerve G₂).S 1),
      (g1 e₂).obj ⟨1, by omega⟩ = FObj (e₂.obj ⟨1, by omega⟩) := by
    intro e₂
    have h1 : f.map 0 ((nerve G₁).face ⟨0, by omega⟩ (g1 e₂)) =
        (nerve G₂).face ⟨0, by omega⟩ e₂ := by
      rw [f.map_face, fg1]
    have h2 : (nerve G₁).face ⟨0, by omega⟩ (g1 e₂) = g0 ((nerve G₂).face ⟨0, by omega⟩ e₂) := by
      rw [← h1, gf0]
    have h3 : (nerve G₂).face ⟨0, by omega⟩ e₂ = constChain G₂.toCat 0 (e₂.obj ⟨1, by omega⟩) :=
      catChain0_ext rfl
    rw [h3] at h2
    exact congrArg (fun σ => σ.obj ⟨0, by omega⟩) h2
  let FMor : ∀ {X Y : G₂.Obj}, G₂.Hom X Y → G₁.Hom (FObj X) (FObj Y) := fun {X Y} φ =>
    let e := g1 (arrowChain G₂.toCat φ)
    (hg1_obj0 (arrowChain G₂.toCat φ)) ▸ (hg1_obj1 (arrowChain G₂.toCat φ)) ▸
      e.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
  have hFMor_arrow : ∀ {X Y : G₂.Obj} (φ : G₂.Hom X Y),
      arrowChain G₁.toCat (FMor φ) = g1 (arrowChain G₂.toCat φ) := by
    intro X Y φ
    have h0 := hg1_obj0 (arrowChain G₂.toCat φ)
    have h1 := hg1_obj1 (arrowChain G₂.toCat φ)
    apply catChain1_ext h0.symm h1.symm
    dsimp only [arrowChain, FMor]
    have hrec2 : ∀ {A₁ A₂ B₁ B₂ : G₁.Obj} (p : A₁ = A₂) (q : B₁ = B₂) (u : G₁.Hom A₁ B₁),
        HEq (p ▸ q ▸ u : G₁.Hom A₂ B₂) u := fun p q u => by cases p; cases q; exact HEq.rfl
    exact hrec2 h0 h1 _
  have FId : ∀ X : G₂.Obj, FMor (G₂.id X) = G₁.id (FObj X) := by
    intro X
    have h1 : f.map 1 (arrowChain G₁.toCat (G₁.id (FObj X))) =
        arrowChain G₂.toCat (G₂.id X) := by
      have ha1 : arrowChain G₁.toCat (G₁.id (FObj X)) =
          (nerve G₁).degen ⟨0, by omega⟩ (g0 (constChain G₂.toCat 0 X)) := by
        refine catChain1_ext rfl rfl ?_
        dsimp only [arrowChain, nerve, FObj]
        exact heq_of_eq ((g0 (constChain G₂.toCat 0 X)).mor_id ⟨0, by omega⟩).symm
      have ha2 : arrowChain G₂.toCat (G₂.id X) =
          (nerve G₂).degen ⟨0, by omega⟩ (constChain G₂.toCat 0 X) := by
        refine catChain1_ext rfl rfl ?_
        rfl
      exact ((congrArg (f.map 1) ha1).trans
        ((f.map_degen ⟨0, by omega⟩ _).trans
          (congrArg ((nerve G₂).degen ⟨0, by omega⟩) (fg0 _)))).trans ha2.symm
    have h2 : arrowChain G₁.toCat (FMor (G₂.id X)) =
        arrowChain G₁.toCat (G₁.id (FObj X)) :=
      (hFMor_arrow (G₂.id X)).trans ((congrArg g1 h1.symm).trans (gf1 _))
    have h3 : HEq ((arrowChain G₁.toCat (FMor (G₂.id X))).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
        ((arrowChain G₁.toCat (G₁.id (FObj X))).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
      rw [h2]
    exact eq_of_heq h3
  have FComp : ∀ {X Y Z : G₂.Obj} (b : G₂.Hom Y Z) (a : G₂.Hom X Y),
      FMor (G₂.comp b a) = G₁.comp (FMor b) (FMor a) := by
    intro X Y Z b a
    let τ : (nerve G₁).S 2 := triChain G₁.toCat (FMor b) (FMor a)
    let hfτ : (nerve G₂).S 2 := f.map 2 τ
    have hd2 : seg hfτ ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) = arrowChain G₂.toCat a := by
      have h := hseg_eq τ ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      have ht : seg τ ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) = arrowChain G₁.toCat (FMor a) := rfl
      exact (h.trans (congrArg (f.map 1) (ht.trans (hFMor_arrow a)))).trans (fg1 _)
    have hd0 : seg hfτ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) = arrowChain G₂.toCat b := by
      have h := hseg_eq τ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)
      have ht : seg τ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) = arrowChain G₁.toCat (FMor b) := rfl
      exact (h.trans (congrArg (f.map 1) (ht.trans (hFMor_arrow b)))).trans (fg1 _)
    have hd1 : seg hfτ ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2) =
        f.map 1 (arrowChain G₁.toCat (G₁.comp (FMor b) (FMor a))) := by
      have h := hseg_eq τ ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)
      exact h
    have hX : hfτ.obj ⟨0, by omega⟩ = X := congrArg (fun σ => σ.obj ⟨0, by omega⟩) hd2
    have hY : hfτ.obj ⟨1, by omega⟩ = Y := congrArg (fun σ => σ.obj ⟨1, by omega⟩) hd2
    have hZ : hfτ.obj ⟨2, by omega⟩ = Z := congrArg (fun σ => σ.obj ⟨1, by omega⟩) hd0
    have hcomp_eq : f.map 1 (arrowChain G₁.toCat (G₁.comp (FMor b) (FMor a))) =
        arrowChain G₂.toCat (G₂.comp b a) := by
      rw [← hd1]
      apply catChain1_ext hX hZ
      dsimp only [seg, arrowChain]
      rw [← hfτ.mor_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 1) (Nat.le_succ 1)]
      have hm01 : HEq (hfτ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) a := by
        have : HEq ((seg hfτ ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
            ((arrowChain G₂.toCat a).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
          rw [hd2]
        exact this
      have hm12 : HEq (hfτ.mor ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) b := by
        have : HEq ((seg hfτ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
            ((arrowChain G₂.toCat b).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
          rw [hd0]
        exact this
      have hcomp_heq : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : G₂.Obj}
          (pA : A₁ = A₂) (pB : B₁ = B₂) (pC : C₁ = C₂)
          (u₁ : G₂.Hom A₁ B₁) (v₁ : G₂.Hom B₁ C₁)
          (u₂ : G₂.Hom A₂ B₂) (v₂ : G₂.Hom B₂ C₂),
          HEq u₁ u₂ → HEq v₁ v₂ → HEq (G₂.comp v₁ u₁) (G₂.comp v₂ u₂) := by
        intro A₁ A₂ B₁ B₂ C₁ C₂ pA pB pC u₁ v₁ u₂ v₂ hu hv
        cases pA; cases pB; cases pC
        rw [eq_of_heq hu, eq_of_heq hv]
      exact hcomp_heq hX hY hZ _ _ a b hm01 hm12
    have h2 : arrowChain G₁.toCat (FMor (G₂.comp b a)) =
        arrowChain G₁.toCat (G₁.comp (FMor b) (FMor a)) :=
      (hFMor_arrow (G₂.comp b a)).trans ((congrArg g1 hcomp_eq.symm).trans (gf1 _))
    have h3 : HEq ((arrowChain G₁.toCat (FMor (G₂.comp b a))).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
        ((arrowChain G₁.toCat (G₁.comp (FMor b) (FMor a))).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
      rw [h2]
    exact eq_of_heq h3
  let g : SSetMap (nerve G₂) (nerve G₁) := nerveMap FObj FMor FId FComp
  refine ⟨g, ?_, ?_⟩
  · intro n σ
    apply catChain_ext
    · funext i
      have h1 := hobj_eq σ i
      have h2 := (congrArg g0 h1).trans (gf0 (constChain G₁.toCat 0 (σ.obj i)))
      exact congrArg (fun τ => τ.obj ⟨0, by omega⟩) h2
    · intro i j hij
      have h1 := hseg_eq σ i j hij
      have h2 := (congrArg g1 h1).trans (gf1 (seg σ i j hij))
      have h3 : arrowChain G₁.toCat ((g.map n (f.map n σ)).mor i j hij) =
          arrowChain G₁.toCat (σ.mor i j hij) :=
        (hFMor_arrow ((f.map n σ).mor i j hij)).trans h2
      have h4 : HEq ((arrowChain G₁.toCat ((g.map n (f.map n σ)).mor i j hij)).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
          ((arrowChain G₁.toCat (σ.mor i j hij)).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
        rw [h3]
      exact h4
  · intro n σ
    apply catChain_ext
    · funext i
      have h1 := hobj_eq (g.map n σ) i
      have h2 : constChain G₁.toCat 0 ((g.map n σ).obj i) =
          g0 (constChain G₂.toCat 0 (σ.obj i)) := catChain0_ext rfl
      have h1' : constChain G₂.toCat 0 ((f.map n (g.map n σ)).obj i) =
          constChain G₂.toCat 0 (σ.obj i) :=
        h1.trans ((congrArg (f.map 0) h2).trans (fg0 _))
      exact congrArg (fun τ => τ.obj ⟨0, by omega⟩) h1'
    · intro i j hij
      have h1 := hseg_eq (g.map n σ) i j hij
      have h2 : seg (g.map n σ) i j hij = g1 (seg σ i j hij) := hFMor_arrow (σ.mor i j hij)
      have h1' : seg (f.map n (g.map n σ)) i j hij = seg σ i j hij :=
        h1.trans ((congrArg (f.map 1) h2).trans (fg1 _))
      have h3 : HEq ((seg (f.map n (g.map n σ)) i j hij).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
          ((seg σ i j hij).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
        rw [h1']
      exact h3

/-! ### 3. Pillar 2: Rezk Classification Diagram Path Lifting and Completeness -/

private theorem chainIso0_heq {C : SmallCat} {A₁ A₂ B₁ B₂ : CatChain C 0}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (u : ChainIso C 0 A₁ B₁) (v : ChainIso C 0 A₂ B₂)
    (h0 : HEq (u.comp ⟨0, by omega⟩) (v.comp ⟨0, by omega⟩)) : HEq u v := by
  subst hA; subst hB
  cases u; cases v
  apply heq_of_eq
  congr 1
  funext ⟨i, hi⟩
  cases i with
  | zero => exact eq_of_heq h0
  | succ _ => omega

private theorem rezkNerve_hasPathLifting (C : SmallCat) :
    HasPathLifting (matching1 (rezkNerve C)) := by
  intro e₀ ⟨b1, b0⟩ hb
  have hb1 : (nerve (ChainGrpd C 0)).face ⟨1, by omega⟩ b1 =
      ((rezkNerve C).hFace ⟨1, by omega⟩).map 0 e₀ := congrArg Prod.fst hb
  have hb0 : (nerve (ChainGrpd C 0)).face ⟨1, by omega⟩ b0 =
      ((rezkNerve C).hFace ⟨0, by omega⟩).map 0 e₀ := congrArg Prod.snd hb
  let F : CatChain C 1 := e₀.obj ⟨0, by omega⟩
  have hX : (b1.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩ = F.obj ⟨0, by omega⟩ :=
    congrArg (fun σ => (σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) hb1
  have hY : (b0.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩ = F.obj ⟨1, by omega⟩ :=
    congrArg (fun σ => (σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) hb0
  let α : CatIso C (F.obj ⟨0, by omega⟩) ((b1.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩) :=
    hX ▸ (b1.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩
  let β : CatIso C (F.obj ⟨1, by omega⟩) ((b0.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩) :=
    hY ▸ (b0.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩
  let f' : C.Hom ((b1.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩)
                 ((b0.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩) :=
    C.comp β.hom (C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) α.inv)
  let F' : CatChain C 1 := arrowChain C f'
  let γ : ChainIso C 1 F F' :=
    { comp := fun ⟨i, hi⟩ =>
        match i with
        | 0 => α
        | 1 => β
        | _ + 2 => absurd hi (by omega)
      nat := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        cases i with
        | zero =>
          cases j with
          | zero =>
            rw [F.mor_id ⟨0, by omega⟩, F'.mor_id ⟨0, by omega⟩, C.comp_id, C.id_comp]
          | succ j' =>
            cases j' with
            | zero =>
              have h1 : C.comp (C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) α.inv) α.hom =
                  F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) := by
                rw [C.comp_assoc, α.inv_hom, C.comp_id]
              exact ((C.comp_assoc β.hom _ α.hom).trans (congrArg (C.comp β.hom) h1)).symm
            | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => dsimp only at hij; omega
            | succ j' =>
              cases j' with
              | zero =>
                rw [F.mor_id ⟨1, by omega⟩, F'.mor_id ⟨1, by omega⟩, C.comp_id, C.id_comp]
              | succ _ => omega
          | succ _ => omega }
  refine ⟨arrowChain (ChainGrpd C 1).toCat γ, ?_, ?_⟩
  · apply catChain0_ext; rfl
  · apply Prod.ext
    · have hA : (((rezkNerve C).hFace ⟨1, by omega⟩).map 1 (arrowChain (ChainGrpd C 1).toCat γ)).obj ⟨0, by omega⟩ =
          b1.obj ⟨0, by omega⟩ := catChain0_ext hX.symm
      have hB : (((rezkNerve C).hFace ⟨1, by omega⟩).map 1 (arrowChain (ChainGrpd C 1).toCat γ)).obj ⟨1, by omega⟩ =
          b1.obj ⟨1, by omega⟩ := catChain0_ext rfl
      apply catChain1_ext hA hB
      apply chainIso0_heq hA hB
      dsimp only [rezkNerve, nerveMap, arrowChain, γ, α]
      have hrec : ∀ {A B D : C.Obj} (h : A = B) (u : CatIso C A D),
          HEq (h ▸ u : CatIso C B D) u := fun h u => by cases h; exact HEq.rfl
      exact hrec hX ((b1.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩)
    · have hA : (((rezkNerve C).hFace ⟨0, by omega⟩).map 1 (arrowChain (ChainGrpd C 1).toCat γ)).obj ⟨0, by omega⟩ =
          b0.obj ⟨0, by omega⟩ := catChain0_ext hY.symm
      have hB : (((rezkNerve C).hFace ⟨0, by omega⟩).map 1 (arrowChain (ChainGrpd C 1).toCat γ)).obj ⟨1, by omega⟩ =
          b0.obj ⟨1, by omega⟩ := catChain0_ext rfl
      apply catChain1_ext hA hB
      apply chainIso0_heq hA hB
      dsimp only [rezkNerve, nerveMap, arrowChain, γ, β]
      have hrec : ∀ {A B D : C.Obj} (h : A = B) (u : CatIso C A D),
          HEq (h ▸ u : CatIso C B D) u := fun h u => by cases h; exact HEq.rfl
      exact hrec hY ((b0.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩)

private theorem rezkNerve_complete_iso (C : SmallCat)
    (σ : ((rezkNerve C).level 1).S 0)
    (hiso : ∃ inv : C.Hom ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)
                          ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩),
      C.comp inv ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) =
        C.id ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) ∧
      C.comp ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) inv =
        C.id ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)) :
    ∃ (x : ((rezkNerve C).level 0).S 0),
      HomotRelBdry ((rezkNerve C).level 1) 0
        (((rezkNerve C).hDegen ⟨0, by omega⟩).map 0 x) σ := by
  rcases hiso with ⟨inv, hinv1, hinv2⟩
  let F : CatChain C 1 := σ.obj ⟨0, by omega⟩
  let X : C.Obj := F.obj ⟨0, by omega⟩
  let x : ((rezkNerve C).level 0).S 0 := constChain (ChainGrpd C 0).toCat 0 (constChain C 0 X)
  let dx : CatChain C 1 := (((rezkNerve C).hDegen ⟨0, by omega⟩).map 0 x).obj ⟨0, by omega⟩
  let φ : CatIso C X (F.obj ⟨1, by omega⟩) :=
    ⟨F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1), inv, hinv1, hinv2⟩
  let α : ChainIso C 1 dx F :=
    { comp := fun ⟨i, hi⟩ =>
        match i with
        | 0 => (Core C).id X
        | 1 => φ
        | _ + 2 => absurd hi (by omega)
      nat := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        cases i with
        | zero =>
          cases j with
          | zero =>
            rw [dx.mor_id ⟨0, by omega⟩, F.mor_id ⟨0, by omega⟩, C.comp_id, C.id_comp]
          | succ j' =>
            cases j' with
            | zero =>
              rfl
            | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => dsimp only at hij; omega
            | succ j' =>
              cases j' with
              | zero =>
                rw [dx.mor_id ⟨1, by omega⟩, F.mor_id ⟨1, by omega⟩, C.comp_id, C.id_comp]
              | succ _ => omega
          | succ _ => omega }
  refine ⟨x, arrowChain (ChainGrpd C 1).toCat α, ?_, ?_⟩
  · apply catChain0_ext; rfl
  · apply catChain0_ext; rfl

/-! ### 4. Pillar 3: Universal Reedy-Fibrancy Obstruction & `B(Z/2)` -/

private theorem universal_reedy_obstruction
    (M₀ M₁ : SSet) (d₀ d₁ : SSetMap M₁ M₀) (s₀ : SSetMap M₀ M₁)
    (hd0 : ∀ n x, d₀.map n (s₀.map n x) = x)
    (hd1 : ∀ n x, d₁.map n (s₀.map n x) = x)
    (hiso : IsSSetIso s₀)
    (hloop : ∃ (x : M₀.S 0) (γ : M₀.S 1),
      M₀.face ⟨1, by omega⟩ γ = x ∧
      M₀.face ⟨0, by omega⟩ γ = x ∧
      γ ≠ M₀.degen ⟨0, by omega⟩ x) :
    ¬ HasPathLifting (SSetMap.pair d₁ d₀) := by
  rcases hiso with ⟨g, _, hsg⟩
  rcases hloop with ⟨x, γ, hγ1, _, hne⟩
  have hd_eq : ∀ n (u : M₁.S n), d₁.map n u = d₀.map n u := by
    intro n u
    rw [← hsg n u, hd1 n (g.map n u), hd0 n (g.map n u)]
  intro hlift
  let e₀ : M₁.S 0 := s₀.map 0 x
  let b : (M₀.prod M₀).S 1 := (γ, M₀.degen ⟨0, by omega⟩ x)
  have hb : (M₀.prod M₀).face ⟨1, by omega⟩ b = (SSetMap.pair d₁ d₀).map 0 e₀ := by
    apply Prod.ext
    · exact hγ1.trans (hd1 0 x).symm
    · exact (M₀.face1_degen0 x).trans (hd0 0 x).symm
  rcases hlift e₀ b hb with ⟨e, _, hpe⟩
  have h1 : d₁.map 1 e = γ := congrArg Prod.fst hpe
  have h0 : d₀.map 1 e = M₀.degen ⟨0, by omega⟩ x := congrArg Prod.snd hpe
  exact hne (h1.symm.trans ((hd_eq 1 e).trans h0))

private theorem bz2_isMinimalKan : IsMinimalKan (nerve BZ2) :=
  (nerve_isMinimalKan_iff_isSkeletal BZ2).2 (fun _ _ _ => rfl)

private theorem bz2_rezk_level1_not_minimal :
    ¬ IsMinimalKan ((rezkNerve BZ2.toCat).level 1) := by
  intro hmin
  have hskel := (nerve_isMinimalKan_iff_isSkeletal (ChainGrpd BZ2.toCat 1)).1 hmin
  let F₀ : CatChain BZ2.toCat 1 := arrowChain BZ2.toCat (X := ()) (Y := ()) false
  let F₁ : CatChain BZ2.toCat 1 := arrowChain BZ2.toCat (X := ()) (Y := ()) true
  let α : ChainIso BZ2.toCat 1 F₀ F₁ :=
    { comp := fun ⟨i, hi⟩ =>
        match i with
        | 0 => ⟨false, false, rfl, rfl⟩
        | 1 => ⟨true, true, rfl, rfl⟩
        | _ + 2 => absurd hi (by omega)
      nat := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            cases j' with
            | zero => rfl
            | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => dsimp only at hij; omega
            | succ j' =>
              cases j' with
              | zero => rfl
              | succ _ => omega
          | succ _ => omega }
  have heq : F₀ = F₁ := hskel F₀ F₁ α
  have hbool : false = true :=
    congrArg (fun F => F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) heq
  cases hbool

private theorem bz2_universal_no_reedy
    (M₁ : SSet) (d₀ d₁ : SSetMap M₁ (nerve BZ2)) (s₀ : SSetMap (nerve BZ2) M₁)
    (hd0 : ∀ n x, d₀.map n (s₀.map n x) = x)
    (hd1 : ∀ n x, d₁.map n (s₀.map n x) = x)
    (hiso : IsSSetIso s₀) :
    ¬ HasPathLifting (SSetMap.pair d₁ d₀) := by
  apply universal_reedy_obstruction (nerve BZ2) M₁ d₀ d₁ s₀ hd0 hd1 hiso
  refine ⟨constChain BZ2.toCat 0 (), arrowChain BZ2.toCat (X := ()) (Y := ()) true, ?_, ?_, ?_⟩
  · apply catChain0_ext; rfl
  · apply catChain0_ext; rfl
  · intro heq
    have hbool : true = false :=
      congrArg (fun σ => σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) heq
    cases hbool

/-! ### 5. Pillar 4: Levelwise Minimal Replacement of `rezkNerve G.toCat` -/

private theorem skeletal_grpd_levelwise_minimal_replacement
    (G : SmallGrpd) (hskel : IsSkeletal G) (p : Nat) :
    IsMinimalKan ((constMinimal G).level p) ∧
    ∃ (ι : SSetMap ((constMinimal G).level p) ((rezkNerve G.toCat).level p))
      (r : SSetMap ((rezkNerve G.toCat).level p) ((constMinimal G).level p)),
      (∀ n x, r.map n (ι.map n x) = x) ∧
      NerveHomotopic (SSetMap.comp ι r) (SSetMap.id ((rezkNerve G.toCat).level p)) := by
  refine ⟨(nerve_isMinimalKan_iff_isSkeletal G).2 hskel, ?_⟩
  let ι : SSetMap (nerve G) (nerve (ChainGrpd G.toCat p)) :=
    nerveMap
      (fun X => constChain G.toCat p X)
      (fun {X Y} f =>
        { comp := fun _ => ⟨f, G.inv f, G.inv_comp f, G.comp_inv f⟩
          nat := fun _ _ _ => by
            dsimp only [constChain, SmallGrpd.toCat]
            rw [G.comp_id, G.id_comp] })
      (fun X => by
        congr 1
        funext _
        have hinv : G.inv (G.id X) = G.id X := by
          have h := G.comp_id (G.inv (G.id X))
          rw [G.inv_comp] at h
          exact h.symm
        dsimp only [ChainGrpd, Core, constChain, SmallGrpd.toCat]
        congr 1)
      (fun {X Y Z} g f => by
        congr 1
        funext _
        have hinv : G.inv (G.comp g f) = G.comp (G.inv f) (G.inv g) := by
          have h1 : G.comp (G.inv (G.comp g f)) (G.comp g f) = G.id X := G.inv_comp _
          have h2 := congrArg (fun u => G.comp u (G.comp (G.inv f) (G.inv g))) h1
          rw [G.id_comp, G.comp_assoc, G.comp_assoc g f, ← G.comp_assoc f (G.inv f), G.comp_inv,
              G.id_comp, G.comp_inv, G.comp_id] at h2
          exact h2
        dsimp only [ChainGrpd, Core, constChain, SmallGrpd.toCat]
        congr 1)
  let r : SSetMap (nerve (ChainGrpd G.toCat p)) (nerve G) :=
    nerveMap
      (fun F => F.obj ⟨0, by omega⟩)
      (fun α => (α.comp ⟨0, by omega⟩).hom)
      (fun _ => rfl)
      (fun _ _ => rfl)
  refine ⟨ι, r, ?_, ?_⟩
  · intro n σ
    apply catChain_ext rfl
    intro _ _ _
    exact HEq.rfl
  · intro x
    let F : CatChain G.toCat p := x.obj ⟨0, by omega⟩
    let η : ChainIso G.toCat p (constChain G.toCat p (F.obj ⟨0, by omega⟩)) F :=
      { comp := fun i =>
          let m := F.mor ⟨0, by omega⟩ i (Nat.zero_le _)
          ⟨m, G.inv m, G.inv_comp m, G.comp_inv m⟩
        nat := fun i j hij =>
          (G.comp_id _).trans (F.mor_comp ⟨0, by omega⟩ i j (Nat.zero_le _) hij).symm }
    refine ⟨arrowChain (ChainGrpd G.toCat p).toCat η, ?_, ?_⟩
    · apply catChain0_ext; rfl
    · apply catChain0_ext; rfl

/-! ### 6. Pillar 5: Positive Reedy-Fibrant Case (Discrete-Core Categories) -/

private theorem discrete_core_rezk_minimal (C : SmallCat) (hdisc : IsDiscreteGrpd (Core C)) :
    (∀ p : Nat, IsMinimalKan ((rezkNerve C).level p)) ∧
    HasPathLifting (matching1 (rezkNerve C)) := by
  refine ⟨?_, rezkNerve_hasPathLifting C⟩
  intro p
  apply (nerve_isMinimalKan_iff_isSkeletal (ChainGrpd C p)).2
  intro F₁ F₂ α
  cases F₁ with
  | mk o1 m1 id1 c1 =>
    cases F₂ with
    | mk o2 m2 id2 c2 =>
      have hobj : o1 = o2 := by
        funext i
        exact hdisc.1 _ _ (α.comp i)
      subst hobj
      congr 1
      funext i j hij
      have hi : (α.comp i).hom = C.id (o1 i) := congrArg CatIso.hom (hdisc.2 (o1 i) (α.comp i))
      have hj : (α.comp j).hom = C.id (o1 j) := congrArg CatIso.hom (hdisc.2 (o1 j) (α.comp j))
      have hnat := α.nat i j hij
      dsimp only at hnat
      rw [hi, hj, C.id_comp, C.comp_id] at hnat
      exact hnat

private theorem walkingArrow_discrete_core : IsDiscreteGrpd (Core WalkingArrow) := by
  refine ⟨?_, ?_⟩
  · intro X Y φ
    cases X with
    | false =>
      cases Y with
      | false => rfl
      | true =>
        cases φ.inv with
        | up h => simp at h
    | true =>
      cases Y with
      | false =>
        cases φ.hom with
        | up h => simp at h
      | true => rfl
  · intro X φ
    cases φ with
    | mk h i ih hi =>
      cases h; cases i
      rfl

end Helpers

end OMA.S_mo_307192

theorem OMA.solution : type_of% @OMA.S_mo_307192.main := by
  refine ⟨⟨OMA.S_mo_307192.nerve_isMinimalKan_iff_isSkeletal,
           OMA.S_mo_307192.minimal_nerve_rigidity⟩,
          fun C => ⟨OMA.S_mo_307192.rezkNerve_hasPathLifting C,
                    OMA.S_mo_307192.rezkNerve_complete_iso C⟩,
          ⟨OMA.S_mo_307192.universal_reedy_obstruction,
           OMA.S_mo_307192.bz2_isMinimalKan,
           OMA.S_mo_307192.bz2_rezk_level1_not_minimal,
           OMA.S_mo_307192.bz2_universal_no_reedy⟩,
          OMA.S_mo_307192.skeletal_grpd_levelwise_minimal_replacement,
          ⟨OMA.S_mo_307192.discrete_core_rezk_minimal,
           OMA.S_mo_307192.walkingArrow_discrete_core,
           (OMA.S_mo_307192.discrete_core_rezk_minimal OMA.S_mo_307192.WalkingArrow
             OMA.S_mo_307192.walkingArrow_discrete_core).1,
           (OMA.S_mo_307192.discrete_core_rezk_minimal OMA.S_mo_307192.WalkingArrow
             OMA.S_mo_307192.walkingArrow_discrete_core).2⟩⟩
