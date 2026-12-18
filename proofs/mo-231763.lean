import OMAStatements.S_mo_231763

/-!
# Proof of `OMA.S_mo_231763.main`

Complete first-principles proof of all five conjuncts of `OMA.S_mo_231763.main`
(*t-structures on the tensor product of stable ∞-categories*, MathOverflow 231763).
-/

namespace OMA.P_mo_231763

open OMA.S_mo_231763

/-! ## Section 1: Abelian Group, Module, and K-Vector Space Linear Algebra Toolkit -/

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h1 := A.zero_add (A.neg A.zero)
  have h2 : A.add A.zero (A.neg A.zero) = A.zero := by
    rw [A.add_comm]; exact A.add_left_neg A.zero
  exact h1.symm.trans h2

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm]; exact A.add_left_neg a

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (fun x => A.add x a) (A.add_left_neg (A.neg a))
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h
  exact h

private theorem ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hsum : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a,
        A.add_assoc a, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 := congrArg (fun x => A.add x (A.neg (A.add a b))) hsum
  rw [A.add_assoc, ab_add_right_neg, A.add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_eq_of_sub_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (fun x => A.add (A.neg a) x) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem mod_act_zero {A : Ring} (M : Mod A) (r : A.Carrier) :
    M.act r M.zero = M.zero :=
  ((ModHom.zero M M).map_act r M.zero).symm

private theorem mod_zero_act {A : Ring} (M : Mod A) (m : M.Carrier) :
    M.act A.zero m = M.zero := by
  have h0 : M.add (M.act A.zero m) (M.act A.zero m) = M.act A.zero m := by
    rw [← M.add_act, A.zero_add]
  have h1 : M.add (M.act A.zero m) (M.act A.zero m) = M.add (M.act A.zero m) M.zero := by
    rw [M.add_zero]; exact h0
  exact ab_add_left_cancel M.toAbGroup h1

private theorem mod_act_neg {A : Ring} (M : Mod A) (r : A.Carrier) (m : M.Carrier) :
    M.act r (M.neg m) = M.neg (M.act r m) := by
  have h0 : M.add (M.act r m) (M.act r (M.neg m)) = M.zero := by
    rw [← M.act_add, ab_add_right_neg M.toAbGroup, mod_act_zero]
  have h1 := congrArg (fun x => M.add (M.neg (M.act r m)) x) h0
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_zero] at h1
  exact h1

private theorem modHom_ext {A : Ring} {M N : Mod A} {f g : ModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk fAb fAct =>
    cases g with
    | mk gAb gAct =>
      cases fAb
      cases gAb
      congr
      funext x
      exact h x

private theorem kvec_smul_zero {K : KField} (V : KVec K) (c : K.Carrier) :
    V.smul c V.zero = V.zero := by
  have h0 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.add (V.smul c V.zero) V.zero := by
    rw [V.add_zero]; exact h0
  exact ab_add_left_cancel V.toAbGroup h1

private theorem kvec_zero_smul {K : KField} (V : KVec K) (v : V.Carrier) :
    V.smul K.zero v = V.zero := by
  have h0 : V.add (V.smul K.zero v) (V.smul K.zero v) = V.smul K.zero v := by
    rw [← V.add_smul, K.zero_add]
  have h1 : V.add (V.smul K.zero v) (V.smul K.zero v) = V.add (V.smul K.zero v) V.zero := by
    rw [V.add_zero]; exact h0
  exact ab_add_left_cancel V.toAbGroup h1

private theorem kvec_neg_one_smul {K : KField} (V : KVec K) (v : V.Carrier) :
    V.smul (K.neg K.one) v = V.neg v := by
  have h0 : V.add v (V.smul (K.neg K.one) v) = V.zero := by
    have h1s : V.add v (V.smul (K.neg K.one) v) = V.add (V.smul K.one v) (V.smul (K.neg K.one) v) := by
      rw [V.one_smul]
    rw [h1s, ← V.add_smul, ab_add_right_neg K.toAbGroup, kvec_zero_smul]
  have h1 := congrArg (fun x => V.add (V.neg v) x) h0
  rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_zero] at h1
  exact h1

private theorem kTensorPure_zero_left {K : KField} (V W : KVec K) (w : W.Carrier) :
    @kTensorPure K V W V.zero w = (KTensorAb K V W).zero := by
  let U := KTensorAb K V W
  have h1 : @kTensorPure K V W V.zero w = U.add (@kTensorPure K V W V.zero w) (@kTensorPure K V W V.zero w) := by
    have hr := Quot.sound (AbCong.rel (KBilinRel.add_left V.zero V.zero w))
    rw [V.zero_add] at hr; exact hr
  have h2 := congrArg (U.add (U.neg (@kTensorPure K V W V.zero w))) h1
  rw [U.add_left_neg, ← U.add_assoc, U.add_left_neg, U.zero_add] at h2
  exact h2.symm

private theorem kTensorPure_zero_right {K : KField} (V W : KVec K) (v : V.Carrier) :
    @kTensorPure K V W v W.zero = (KTensorAb K V W).zero := by
  let U := KTensorAb K V W
  have h1 : @kTensorPure K V W v W.zero = U.add (@kTensorPure K V W v W.zero) (@kTensorPure K V W v W.zero) := by
    have hr := Quot.sound (AbCong.rel (KBilinRel.add_right v W.zero W.zero))
    rw [W.zero_add] at hr; exact hr
  have h2 := congrArg (U.add (U.neg (@kTensorPure K V W v W.zero))) h1
  rw [U.add_left_neg, ← U.add_assoc, U.add_left_neg, U.zero_add] at h2
  exact h2.symm

/-! ### Self-Contained Zorn's Lemma and K-Vector Space Complements -/

private theorem zorn_poset {α : Type} (le : α → α → Prop)
    (le_refl : ∀ x, le x x)
    (le_antisymm : ∀ x y, le x y → le y x → x = y)
    (le_trans : ∀ x y z, le x y → le y z → le x z)
    (chain_ub : ∀ C : α → Prop,
      (∀ x y, C x → C y → le x y ∨ le y x) → ∃ u, ∀ x, C x → le x u) :
    ∃ m : α, ∀ x, le m x → x = m := by
  apply Classical.byContradiction; intro hno
  have hstep : ∀ x : α, ∃ y : α, le x y ∧ y ≠ x := by
    intro x
    apply Classical.byContradiction; intro hmax
    apply hno
    refine ⟨x, fun y hxy => ?_⟩
    apply Classical.byContradiction; intro hne
    exact hmax ⟨y, hxy, hne⟩
  let next : α → α := fun x => Classical.choose (hstep x)
  have hnext_le : ∀ x, le x (next x) := fun x => (Classical.choose_spec (hstep x)).1
  have hnext_ne : ∀ x, next x ≠ x := fun x => (Classical.choose_spec (hstep x)).2
  let lt : α → α → Prop := fun x y => le x y ∧ x ≠ y
  have hlt_trans : ∀ {x y z}, lt x y → lt y z → lt x z := fun {x y z} h1 h2 =>
    ⟨le_trans x y z h1.1 h2.1, fun heq => h1.2 (le_antisymm x y h1.1 (heq ▸ h2.1))⟩
  let g : ∀ C : α → Prop, (∀ x y, C x → C y → le x y ∨ le y x) → α :=
    fun C hC => next (Classical.choose (chain_ub C hC))
  have hg_gt : ∀ (C : α → Prop) (hC : ∀ x y, C x → C y → le x y ∨ le y x) (x : α),
      C x → lt x (g C hC) := by
    intro C hC x hx
    let u := Classical.choose (chain_ub C hC)
    have hu : le x u := Classical.choose_spec (chain_ub C hC) x hx
    refine ⟨le_trans x u (next u) hu (hnext_le u), fun heq => hnext_ne u ?_⟩
    have hle : le (next u) u := by change le (g C hC) u; rw [← heq]; exact hu
    exact le_antisymm (next u) u hle (hnext_le u)
  have hg_congr : ∀ (C₁ C₂ : α → Prop) h₁ h₂, (∀ x, C₁ x ↔ C₂ x) → g C₁ h₁ = g C₂ h₂ := by
    intro C₁ C₂ h₁ h₂ heq
    have hfun : C₁ = C₂ := funext fun x => propext (heq x)
    subst hfun
    rfl
  let IsChain : (α → Prop) → Prop := fun A => ∀ x y, A x → A y → le x y ∨ le y x
  let IsWO : (α → Prop) → Prop := fun A =>
    ∀ S : α → Prop, (∀ x, S x → A x) → (∃ x, S x) → ∃ m, S m ∧ ∀ x, S x → le m x
  let Conformal : (α → Prop) → Prop := fun A =>
    IsChain A ∧ IsWO A ∧
    ∀ x, A x → ∀ hseg : IsChain (fun y => A y ∧ lt y x), x = g (fun y => A y ∧ lt y x) hseg
  have hinit : ∀ A B, Conformal A → Conformal B →
      (∀ x, A x → B x) ∨ (∀ x, B x → A x) := by
    intro A B hA hB
    let I : α → Prop := fun x => A x ∧ B x ∧ ∀ y, (A y ∧ lt y x ↔ B y ∧ lt y x)
    have hI_chain : IsChain I := fun x y hx hy => hA.1 x y hx.1 hy.1
    by_cases hAsub : ∀ x, A x → I x
    · exact Or.inl (fun x hx => (hAsub x hx).2.1)
    · by_cases hBsub : ∀ x, B x → I x
      · exact Or.inr (fun x hx => (hBsub x hx).1)
      · exfalso
        have hAne : ∃ x, A x ∧ ¬ I x := by
          apply Classical.byContradiction; intro h; exact hAsub (fun x hx => by apply Classical.byContradiction; intro hni; exact h ⟨x, hx, hni⟩)
        have hBne : ∃ x, B x ∧ ¬ I x := by
          apply Classical.byContradiction; intro h; exact hBsub (fun x hx => by apply Classical.byContradiction; intro hni; exact h ⟨x, hx, hni⟩)
        rcases hA.2.1 (fun x => A x ∧ ¬ I x) (fun _ h => h.1) hAne with ⟨a, ⟨haA, haNI⟩, haMin⟩
        rcases hB.2.1 (fun x => B x ∧ ¬ I x) (fun _ h => h.1) hBne with ⟨b, ⟨hbB, hbNI⟩, hbMin⟩
        have hsegA : ∀ y, (A y ∧ lt y a) ↔ I y := by
          intro y
          constructor
          · intro ⟨hyA, hyLt⟩
            apply Classical.byContradiction; intro hyNI
            have hle := haMin y ⟨hyA, hyNI⟩
            exact hyLt.2 (le_antisymm y a hyLt.1 hle)
          · intro hyI
            refine ⟨hyI.1, ?_⟩
            rcases hA.1 y a hyI.1 haA with hya | hay
            · exact ⟨hya, fun heq => haNI (heq ▸ hyI)⟩
            · exfalso
              have hlt : lt a y := ⟨hay, fun heq => haNI (heq ▸ hyI)⟩
              have haB : B a := (hyI.2.2 a).mp ⟨haA, hlt⟩ |>.1
              apply haNI
              refine ⟨haA, haB, fun z => ?_⟩
              constructor
              · intro ⟨hzA, hza⟩
                have hzy : lt z y := hlt_trans hza hlt
                exact ⟨((hyI.2.2 z).mp ⟨hzA, hzy⟩).1, hza⟩
              · intro ⟨hzB, hza⟩
                have hzy : lt z y := hlt_trans hza hlt
                exact ⟨((hyI.2.2 z).mpr ⟨hzB, hzy⟩).1, hza⟩
        have hsegB : ∀ y, (B y ∧ lt y b) ↔ I y := by
          intro y
          constructor
          · intro ⟨hyB, hyLt⟩
            apply Classical.byContradiction; intro hyNI
            have hle := hbMin y ⟨hyB, hyNI⟩
            exact hyLt.2 (le_antisymm y b hyLt.1 hle)
          · intro hyI
            refine ⟨hyI.2.1, ?_⟩
            rcases hB.1 y b hyI.2.1 hbB with hyb | hby
            · exact ⟨hyb, fun heq => hbNI (heq ▸ hyI)⟩
            · exfalso
              have hlt : lt b y := ⟨hby, fun heq => hbNI (heq ▸ hyI)⟩
              have hbA : A b := (hyI.2.2 b).mpr ⟨hbB, hlt⟩ |>.1
              apply hbNI
              refine ⟨hbA, hbB, fun z => ?_⟩
              constructor
              · intro ⟨hzA, hzb⟩
                have hzy : lt z y := hlt_trans hzb hlt
                exact ⟨((hyI.2.2 z).mp ⟨hzA, hzy⟩).1, hzb⟩
              · intro ⟨hzB, hzb⟩
                have hzy : lt z y := hlt_trans hzb hlt
                exact ⟨((hyI.2.2 z).mpr ⟨hzB, hzy⟩).1, hzb⟩
        have hca : IsChain (fun y => A y ∧ lt y a) := fun x y hx hy => hA.1 x y hx.1 hy.1
        have hcb : IsChain (fun y => B y ∧ lt y b) := fun x y hx hy => hB.1 x y hx.1 hy.1
        have haEq : a = g I hI_chain := (hA.2.2 a haA hca).trans (hg_congr _ _ hca hI_chain hsegA)
        have hbEq : b = g I hI_chain := (hB.2.2 b hbB hcb).trans (hg_congr _ _ hcb hI_chain hsegB)
        have hab : a = b := haEq.trans hbEq.symm
        apply haNI
        refine ⟨haA, hab ▸ hbB, fun z => ?_⟩
        rw [hab]
        exact (hab ▸ hsegA z).trans (hsegB z).symm
  have hseg_closed : ∀ A B, Conformal A → Conformal B → (∀ x, A x → B x) →
      ∀ x y, A x → B y → lt y x → A y := by
    intro A B hA hB hAB x y hxA hyB hyx
    apply Classical.byContradiction; intro hyNA
    rcases hB.2.1 (fun z => B z ∧ ¬ A z) (fun _ h => h.1) ⟨y, hyB, hyNA⟩ with ⟨b, ⟨hbB, hbNA⟩, hbMin⟩
    have hlt_bx : lt b x := by
      have hle_by := hbMin y ⟨hyB, hyNA⟩
      exact ⟨le_trans b y x hle_by hyx.1, fun heq => hbNA (heq ▸ hxA)⟩
    have hseg_b : ∀ z, (B z ∧ lt z b) ↔ (A z ∧ lt z b) := by
      intro z
      constructor
      · intro ⟨hzB, hzb⟩
        refine ⟨?_, hzb⟩
        apply Classical.byContradiction; intro hzNA
        exact hzb.2 (le_antisymm z b hzb.1 (hbMin z ⟨hzB, hzNA⟩))
      · intro ⟨hzA, hzb⟩; exact ⟨hAB z hzA, hzb⟩
    have hA_below : ∀ z, A z → lt z b → A z ∧ lt z x := fun z hz hzb => ⟨hz, hlt_trans hzb hlt_bx⟩
    -- Actually even simpler: compare `A` and `B` directly via `A_above_b`
    have hAne : ∃ z, A z ∧ lt b z := ⟨x, hxA, hlt_bx⟩
    rcases hA.2.1 (fun z => A z ∧ lt b z) (fun _ h => h.1) hAne with ⟨a, ⟨haA, hba⟩, haMin⟩
    have hseg_eq : ∀ z, (A z ∧ lt z a) ↔ (B z ∧ lt z b) := by
      intro z
      constructor
      · intro ⟨hzA, hza⟩
        refine ⟨hAB z hzA, ?_⟩
        rcases hB.1 z b (hAB z hzA) hbB with hzb | hbz
        · exact ⟨hzb, fun heq => hbNA (heq ▸ hzA)⟩
        · exfalso
          have hlt_bz : lt b z := ⟨hbz, fun heq => hbNA (heq ▸ hzA)⟩
          exact hza.2 (le_antisymm z a hza.1 (haMin z ⟨hzA, hlt_bz⟩))
      · intro ⟨hzB, hzb⟩
        have hzA : A z := ((hseg_b z).mp ⟨hzB, hzb⟩).1
        exact ⟨hzA, hlt_trans hzb hba⟩
    have hca : IsChain (fun z => A z ∧ lt z a) := fun u v hu hv => hA.1 u v hu.1 hv.1
    have hcb : IsChain (fun z => B z ∧ lt z b) := fun u v hu hv => hB.1 u v hu.1 hv.1
    have heq : a = b := (hA.2.2 a haA hca).trans
      ((hg_congr _ _ hca hcb hseg_eq).trans (hB.2.2 b hbB hcb).symm)
    exact hbNA (heq ▸ haA)
  let U : α → Prop := fun x => ∃ A, Conformal A ∧ A x
  have hU_chain : IsChain U := by
    intro x y ⟨A, hA, hxA⟩ ⟨B, hB, hyB⟩
    rcases hinit A B hA hB with hAB | hBA
    · exact hB.1 x y (hAB x hxA) hyB
    · exact hA.1 x y hxA (hBA y hyB)
  have hU_wo : IsWO U := by
    intro S hSU ⟨x₀, hx₀S⟩
    rcases hSU x₀ hx₀S with ⟨A, hA, hx₀A⟩
    rcases hA.2.1 (fun y => A y ∧ S y) (fun _ h => h.1) ⟨x₀, hx₀A, hx₀S⟩ with ⟨m, ⟨hmA, hmS⟩, hmMin⟩
    refine ⟨m, hmS, fun y hyS => ?_⟩
    rcases hSU y hyS with ⟨B, hB, hyB⟩
    rcases hinit A B hA hB with hAB | hBA
    · rcases hB.1 m y (hAB m hmA) hyB with hmy | hym
      · exact hmy
      · by_cases heq : y = m
        · exact heq ▸ le_refl m
        · have hyA : A y := hseg_closed A B hA hB hAB m y hmA hyB ⟨hym, heq⟩
          exact hmMin y ⟨hyA, hyS⟩
    · exact hmMin y ⟨hBA y hyB, hyS⟩
  have hU_conf : Conformal U := by
    refine ⟨hU_chain, hU_wo, fun x ⟨A, hA, hxA⟩ hsegU => ?_⟩
    have hseg_eq : ∀ y, (U y ∧ lt y x) ↔ (A y ∧ lt y x) := by
      intro y
      constructor
      · intro ⟨⟨B, hB, hyB⟩, hyx⟩
        rcases hinit A B hA hB with hAB | hBA
        · exact ⟨hseg_closed A B hA hB hAB x y hxA hyB hyx, hyx⟩
        · exact ⟨hBA y hyB, hyx⟩
      · intro ⟨hyA, hyx⟩; exact ⟨⟨A, hA, hyA⟩, hyx⟩
    have hsegA : IsChain (fun y => A y ∧ lt y x) := fun u v hu hv => hA.1 u v hu.1 hv.1
    exact (hA.2.2 x hxA hsegA).trans (hg_congr _ _ hsegA hsegU (fun y => (hseg_eq y).symm))
  let m := g U hU_chain
  have hm_gt : ∀ x, U x → lt x m := fun x hx => hg_gt U hU_chain x hx
  let U' : α → Prop := fun x => U x ∨ x = m
  have hU'_conf : Conformal U' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hx hy
      rcases hx with hxU | rfl
      · rcases hy with hyU | rfl
        · exact hU_chain x y hxU hyU
        · exact Or.inl (hm_gt x hxU).1
      · rcases hy with hyU | rfl
        · exact Or.inr (hm_gt y hyU).1
        · exact Or.inl (le_refl m)
    · intro S hSU' ⟨x₀, hx₀S⟩
      by_cases hUmeet : ∃ y, S y ∧ U y
      · rcases hU_wo (fun y => S y ∧ U y) (fun _ h => h.2) hUmeet with ⟨a, ⟨haS, haU⟩, haMin⟩
        refine ⟨a, haS, fun y hyS => ?_⟩
        rcases hSU' y hyS with hyU | rfl
        · exact haMin y ⟨hyS, hyU⟩
        · exact (hm_gt a haU).1
      · refine ⟨m, ?_, fun y hyS => ?_⟩
        · rcases hSU' x₀ hx₀S with hx₀U | rfl
          · exact absurd ⟨x₀, hx₀S, hx₀U⟩ hUmeet
          · exact hx₀S
        · rcases hSU' y hyS with hyU | rfl
          · exact absurd ⟨y, hyS, hyU⟩ hUmeet
          · exact le_refl m
    · intro x hx hseg
      rcases hx with hxU | rfl
      · have hseg_eq : ∀ y, (U' y ∧ lt y x) ↔ (U y ∧ lt y x) := by
          intro y
          constructor
          · intro ⟨hyU', hyx⟩
            rcases hyU' with hyU | rfl
            · exact ⟨hyU, hyx⟩
            · exfalso
              have hlt_mm := hlt_trans (hm_gt x hxU) hyx
              exact hlt_mm.2 rfl
          · intro ⟨hyU, hyx⟩; exact ⟨Or.inl hyU, hyx⟩
        have hsegU : IsChain (fun y => U y ∧ lt y x) := fun u v hu hv => hU_chain u v hu.1 hv.1
        exact (hU_conf.2.2 x hxU hsegU).trans (hg_congr _ _ hsegU hseg (fun y => (hseg_eq y).symm))
      · have hseg_eq : ∀ y, (U' y ∧ lt y m) ↔ U y := by
          intro y
          constructor
          · intro ⟨hyU', hym⟩
            rcases hyU' with hyU | rfl
            · exact hyU
            · exact absurd rfl hym.2
          · intro hyU; exact ⟨Or.inl hyU, hm_gt y hyU⟩
        exact hg_congr U _ hU_chain hseg (fun y => (hseg_eq y).symm)
  have hmU : U m := ⟨U', hU'_conf, Or.inr rfl⟩
  exact (hm_gt m hmU).2 rfl

private structure KSubspace (K : KField) (V : KVec K) where
  mem : V.Carrier → Prop
  zero_mem : mem V.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (V.add x y)
  smul_mem : ∀ (c : K.Carrier) {x}, mem x → mem (V.smul c x)

private theorem kSubspace_neg_mem {K : KField} {V : KVec K} (U : KSubspace K V)
    {x : V.Carrier} (hx : U.mem x) : U.mem (V.neg x) := by
  rw [← kvec_neg_one_smul V x]
  exact U.smul_mem (K.neg K.one) hx

private theorem kSubspace_ext {K : KField} {V : KVec K} {U₁ U₂ : KSubspace K V}
    (h : ∀ x, U₁.mem x ↔ U₂.mem x) : U₁ = U₂ := by
  cases U₁; cases U₂
  congr
  funext x
  exact propext (h x)

private theorem kVec_complement {K : KField} {V : KVec K} (U : KSubspace K V) :
    ∃ W : KSubspace K V,
      (∀ x, U.mem x → W.mem x → x = V.zero) ∧
      (∀ v : V.Carrier, ∃ u w, U.mem u ∧ W.mem w ∧ v = V.add u w) := by
  let Disj := { W : KSubspace K V // ∀ x, U.mem x → W.mem x → x = V.zero }
  let le : Disj → Disj → Prop := fun A B => ∀ x, A.1.mem x → B.1.mem x
  have hle_refl : ∀ A, le A A := fun _ _ h => h
  have hle_antisymm : ∀ A B, le A B → le B A → A = B := fun A B h1 h2 =>
    Subtype.ext (kSubspace_ext fun x => ⟨h1 x, h2 x⟩)
  have hle_trans : ∀ A B C, le A B → le B C → le A C := fun _ _ _ h1 h2 x hx => h2 x (h1 x hx)
  have hchain_ub : ∀ C : Disj → Prop, (∀ A B, C A → C B → le A B ∨ le B A) →
      ∃ M : Disj, ∀ A, C A → le A M := by
    intro C hC
    by_cases hne : ∃ A, C A
    · rcases hne with ⟨A₀, hA₀⟩
      let Msub : KSubspace K V :=
        { mem := fun x => ∃ A, C A ∧ A.1.mem x
          zero_mem := ⟨A₀, hA₀, A₀.1.zero_mem⟩
          add_mem := fun {x y} ⟨A, hA, hx⟩ ⟨B, hB, hy⟩ => by
            rcases hC A B hA hB with hAB | hBA
            · exact ⟨B, hB, B.1.add_mem (hAB x hx) hy⟩
            · exact ⟨A, hA, A.1.add_mem hx (hBA y hy)⟩
          smul_mem := fun c {x} ⟨A, hA, hx⟩ => ⟨A, hA, A.1.smul_mem c hx⟩ }
      refine ⟨⟨Msub, fun x hxU ⟨A, _, hxA⟩ => A.2 x hxU hxA⟩, fun A hA x hx => ⟨A, hA, hx⟩⟩
    · let Zsub : KSubspace K V :=
        { mem := fun x => x = V.zero
          zero_mem := rfl
          add_mem := fun {x y} hx hy => by rw [hx, hy, V.zero_add]
          smul_mem := fun c {x} hx => by rw [hx, kvec_smul_zero] }
      refine ⟨⟨Zsub, fun _ _ hx => hx⟩, fun A hA => absurd ⟨A, hA⟩ hne⟩
  rcases zorn_poset le hle_refl hle_antisymm hle_trans hchain_ub with ⟨W, hWmax⟩
  refine ⟨W.1, W.2, fun v => ?_⟩
  apply Classical.byContradiction; intro hnot
  let Wplus : KSubspace K V :=
    { mem := fun x => ∃ w c, W.1.mem w ∧ x = V.add w (V.smul c v)
      zero_mem := ⟨V.zero, K.zero, W.1.zero_mem, by rw [kvec_zero_smul, V.zero_add]⟩
      add_mem := fun {x y} ⟨w₁, c₁, hw₁, hx⟩ ⟨w₂, c₂, hw₂, hy⟩ =>
        ⟨V.add w₁ w₂, K.add c₁ c₂, W.1.add_mem hw₁ hw₂, by
          rw [hx, hy, V.add_smul, V.add_assoc, ← V.add_assoc (V.smul c₁ v),
              V.add_comm (V.smul c₁ v) w₂, V.add_assoc w₂, ← V.add_assoc]⟩
      smul_mem := fun d {x} ⟨w, c, hw, hx⟩ =>
        ⟨V.smul d w, K.mul d c, W.1.smul_mem d hw, by rw [hx, V.smul_add, V.mul_smul]⟩ }
  have hdisj : ∀ x, U.mem x → Wplus.mem x → x = V.zero := by
    intro x hxU ⟨w, c, hw, hxw⟩
    by_cases hc : c = K.zero
    · rw [hc, kvec_zero_smul, V.add_zero] at hxw
      exact W.2 x hxU (hxw ▸ hw)
    · exfalso
      apply hnot
      have hcinv : K.mul (K.inv c) c = K.one := by
        rw [K.mul_comm]; exact K.mul_inv_cancel c hc
      have hcv : V.smul c v = V.add x (V.neg w) := by
        have h1 := congrArg (fun z => V.add z (V.neg w)) hxw
        rw [V.add_comm w (V.smul c v), V.add_assoc, ab_add_right_neg V.toAbGroup, V.add_zero] at h1
        exact h1.symm
      have hv : v = V.add (V.smul (K.inv c) x) (V.smul (K.inv c) (V.neg w)) := by
        have h1 := congrArg (V.smul (K.inv c)) hcv
        rw [← V.mul_smul, hcinv, V.one_smul, V.smul_add] at h1
        exact h1
      exact ⟨V.smul (K.inv c) x, V.smul (K.inv c) (V.neg w),
        U.smul_mem (K.inv c) hxU, W.1.smul_mem (K.inv c) (kSubspace_neg_mem W.1 hw), hv⟩
  have hleW : le W ⟨Wplus, hdisj⟩ := fun x hx =>
    ⟨x, K.zero, hx, by rw [kvec_zero_smul, V.add_zero]⟩
  have heq : (⟨Wplus, hdisj⟩ : Disj) = W := hWmax ⟨Wplus, hdisj⟩ hleW
  have hvW : W.1.mem v := by
    have hvWp : Wplus.mem v := ⟨V.zero, K.one, W.1.zero_mem, by rw [V.one_smul, V.zero_add]⟩
    have hmem : (⟨Wplus, hdisj⟩ : Disj).1.mem v := hvWp
    rw [heq] at hmem
    exact hmem
  exact hnot ⟨V.zero, v, U.zero_mem, hvW, (V.zero_add v).symm⟩

private structure KLinMap {K : KField} (V W : KVec K) extends AbHom V.toAbGroup W.toAbGroup where
  map_smul : ∀ c v, toFun (V.smul c v) = W.smul c (toFun v)

private theorem kVec_split_proj {K : KField} {V : KVec K} (U W : KSubspace K V)
    (hdisj : ∀ x, U.mem x → W.mem x → x = V.zero)
    (hspan : ∀ v, ∃ u w, U.mem u ∧ W.mem w ∧ v = V.add u w) :
    ∃ π : KLinMap V V,
      (∀ v, U.mem (π.toFun v)) ∧
      (∀ v, W.mem (V.add v (V.neg (π.toFun v)))) ∧
      (∀ u, U.mem u → π.toFun u = u) ∧
      (∀ w, W.mem w → π.toFun w = V.zero) := by
  have huniq : ∀ v u₁ w₁ u₂ w₂, U.mem u₁ → W.mem w₁ → U.mem u₂ → W.mem w₂ →
      v = V.add u₁ w₁ → v = V.add u₂ w₂ → u₁ = u₂ ∧ w₁ = w₂ := by
    intro v u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ h1 h2
    have hdiff : V.add u₁ (V.neg u₂) = V.add w₂ (V.neg w₁) := by
      have heq : V.add u₁ w₁ = V.add u₂ w₂ := h1.symm.trans h2
      have h3 := congrArg (fun z => V.add (V.add z (V.neg u₂)) (V.neg w₁)) heq
      have hl : V.add (V.add (V.add u₁ w₁) (V.neg u₂)) (V.neg w₁) = V.add u₁ (V.neg u₂) := by
        rw [V.add_assoc u₁, V.add_comm w₁ (V.neg u₂), ← V.add_assoc u₁, V.add_assoc,
            ab_add_right_neg V.toAbGroup, V.add_zero]
      have hr : V.add (V.add (V.add u₂ w₂) (V.neg u₂)) (V.neg w₁) = V.add w₂ (V.neg w₁) := by
        rw [V.add_comm u₂ w₂, V.add_assoc w₂ u₂, ab_add_right_neg V.toAbGroup, V.add_zero]
      rw [hl, hr] at h3; exact h3
    have hzero : V.add u₁ (V.neg u₂) = V.zero :=
      hdisj _ (U.add_mem hu₁ (kSubspace_neg_mem U hu₂))
        (hdiff ▸ W.add_mem hw₂ (kSubspace_neg_mem W hw₁))
    have hu : u₁ = u₂ := ab_eq_of_sub_zero V.toAbGroup hzero
    have hw : w₂ = w₁ := ab_eq_of_sub_zero V.toAbGroup (hdiff.symm.trans hzero)
    exact ⟨hu, hw.symm⟩
  let fU : V.Carrier → V.Carrier := fun v => Classical.choose (hspan v)
  let fW : V.Carrier → V.Carrier := fun v => Classical.choose (Classical.choose_spec (hspan v))
  have hf_spec : ∀ v, U.mem (fU v) ∧ W.mem (fW v) ∧ v = V.add (fU v) (fW v) :=
    fun v => Classical.choose_spec (Classical.choose_spec (hspan v))
  have hf_char : ∀ v u w, U.mem u → W.mem w → v = V.add u w → fU v = u ∧ fW v = w :=
    fun v u w hu hw hv => huniq v (fU v) (fW v) u w (hf_spec v).1 (hf_spec v).2.1 hu hw (hf_spec v).2.2 hv
  let π : KLinMap V V :=
    { toFun := fU
      map_zero := (hf_char V.zero V.zero V.zero U.zero_mem W.zero_mem (V.zero_add V.zero).symm).1
      map_add := fun a b => by
        have h := hf_char (V.add a b) (V.add (fU a) (fU b)) (V.add (fW a) (fW b))
          (U.add_mem (hf_spec a).1 (hf_spec b).1) (W.add_mem (hf_spec a).2.1 (hf_spec b).2.1) (by
            conv => lhs; rw [(hf_spec a).2.2, (hf_spec b).2.2]
            rw [V.add_assoc, ← V.add_assoc (fW a), V.add_comm (fW a) (fU b),
                V.add_assoc (fU b), ← V.add_assoc])
        exact h.1
      map_neg := fun a => by
        have h := hf_char (V.neg a) (V.neg (fU a)) (V.neg (fW a))
          (kSubspace_neg_mem U (hf_spec a).1) (kSubspace_neg_mem W (hf_spec a).2.1) (by
            conv => lhs; rw [(hf_spec a).2.2]
            exact ab_neg_add V.toAbGroup (fU a) (fW a))
        exact h.1
      map_smul := fun c a => by
        have h := hf_char (V.smul c a) (V.smul c (fU a)) (V.smul c (fW a))
          (U.smul_mem c (hf_spec a).1) (W.smul_mem c (hf_spec a).2.1) (by
            conv => lhs; rw [(hf_spec a).2.2]
            exact V.smul_add c (fU a) (fW a))
        exact h.1 }
  refine ⟨π, fun v => (hf_spec v).1, fun v => ?_, fun u hu => ?_, fun w hw => ?_⟩
  · have h : V.add v (V.neg (fU v)) = fW v := by
      have h1 : V.add v (V.neg (fU v)) = V.add (V.add (fU v) (fW v)) (V.neg (fU v)) := by
        rw [← (hf_spec v).2.2]
      rw [h1, V.add_comm (fU v) (fW v), V.add_assoc, ab_add_right_neg V.toAbGroup, V.add_zero]
    rw [h]; exact (hf_spec v).2.1
  · exact (hf_char u u V.zero hu W.zero_mem (V.add_zero u).symm).1
  · exact (hf_char w V.zero w U.zero_mem hw (V.zero_add w).symm).1

private theorem kVec_functional_sep {K : KField} {V : KVec K} (U : KSubspace K V)
    (v₀ : V.Carrier) (hv₀ : ¬ U.mem v₀) :
    ∃ lam : KLinMap V K.toKAlg.toKVec,
      (∀ u, U.mem u → lam.toFun u = K.zero) ∧ lam.toFun v₀ = K.one := by
  let U1 : KSubspace K V :=
    { mem := fun x => ∃ u c, U.mem u ∧ x = V.add u (V.smul c v₀)
      zero_mem := ⟨V.zero, K.zero, U.zero_mem, by rw [kvec_zero_smul, V.zero_add]⟩
      add_mem := fun {x y} ⟨u₁, c₁, hu₁, hx⟩ ⟨u₂, c₂, hu₂, hy⟩ =>
        ⟨V.add u₁ u₂, K.add c₁ c₂, U.add_mem hu₁ hu₂, by
          rw [hx, hy, V.add_smul, V.add_assoc, ← V.add_assoc (V.smul c₁ v₀),
              V.add_comm (V.smul c₁ v₀) u₂, V.add_assoc u₂, ← V.add_assoc]⟩
      smul_mem := fun d {x} ⟨u, c, hu, hx⟩ =>
        ⟨V.smul d u, K.mul d c, U.smul_mem d hu, by rw [hx, V.smul_add, V.mul_smul]⟩ }
  rcases kVec_complement U1 with ⟨W, hWdisj, hWspan⟩
  rcases kVec_split_proj U1 W hWdisj hWspan with ⟨π, hπU1, _, hπ_id, _⟩
  have huniq : ∀ x u₁ c₁ u₂ c₂, U.mem u₁ → U.mem u₂ →
      x = V.add u₁ (V.smul c₁ v₀) → x = V.add u₂ (V.smul c₂ v₀) → c₁ = c₂ := by
    intro x u₁ c₁ u₂ c₂ hu₁ hu₂ h1 h2
    apply Classical.byContradiction; intro hne
    have hdiff_ne : K.add c₁ (K.neg c₂) ≠ K.zero := fun hz =>
      hne (ab_eq_of_sub_zero K.toAbGroup hz)
    have hcv : V.smul (K.add c₁ (K.neg c₂)) v₀ = V.add u₂ (V.neg u₁) := by
      have heq : V.add u₁ (V.smul c₁ v₀) = V.add u₂ (V.smul c₂ v₀) := h1.symm.trans h2
      rw [V.add_smul]
      have hneg : V.smul (K.neg c₂) v₀ = V.neg (V.smul c₂ v₀) := by
        have h0 : V.add (V.smul c₂ v₀) (V.smul (K.neg c₂) v₀) = V.zero := by
          rw [← V.add_smul, ab_add_right_neg K.toAbGroup, kvec_zero_smul]
        have h3 := congrArg (fun z => V.add (V.neg (V.smul c₂ v₀)) z) h0
        rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_zero] at h3
        exact h3
      rw [hneg]
      have h4 := congrArg (fun z => V.add (V.add z (V.neg u₁)) (V.neg (V.smul c₂ v₀))) heq
      have hl : V.add (V.add (V.add u₁ (V.smul c₁ v₀)) (V.neg u₁)) (V.neg (V.smul c₂ v₀)) =
          V.add (V.smul c₁ v₀) (V.neg (V.smul c₂ v₀)) := by
        rw [V.add_comm u₁, V.add_assoc (V.smul c₁ v₀) u₁, ab_add_right_neg V.toAbGroup, V.add_zero]
      have hr : V.add (V.add (V.add u₂ (V.smul c₂ v₀)) (V.neg u₁)) (V.neg (V.smul c₂ v₀)) =
          V.add u₂ (V.neg u₁) := by
        rw [V.add_assoc u₂, V.add_comm (V.smul c₂ v₀) (V.neg u₁), ← V.add_assoc u₂,
            V.add_assoc, ab_add_right_neg V.toAbGroup, V.add_zero]
      rw [hl, hr] at h4; exact h4
    have hv_mem : U.mem v₀ := by
      have hinv : K.mul (K.inv (K.add c₁ (K.neg c₂))) (K.add c₁ (K.neg c₂)) = K.one := by
        rw [K.mul_comm]; exact K.mul_inv_cancel _ hdiff_ne
      have h5 := congrArg (V.smul (K.inv (K.add c₁ (K.neg c₂)))) hcv
      rw [← V.mul_smul, hinv, V.one_smul] at h5
      rw [h5]
      exact U.smul_mem _ (U.add_mem hu₂ (kSubspace_neg_mem U hu₁))
    exact hv₀ hv_mem
  let coord : V.Carrier → K.Carrier := fun v =>
    Classical.choose (Classical.choose_spec (hπU1 v))
  have hcoord_spec : ∀ v, ∃ u, U.mem u ∧ π.toFun v = V.add u (V.smul (coord v) v₀) := fun v =>
    ⟨Classical.choose (hπU1 v), Classical.choose_spec (Classical.choose_spec (hπU1 v))⟩
  have hcoord_char : ∀ v u c, U.mem u → π.toFun v = V.add u (V.smul c v₀) → coord v = c := by
    intro v u c hu hpi
    rcases hcoord_spec v with ⟨u', hu', hpi'⟩
    exact huniq (π.toFun v) u' (coord v) u c hu' hu hpi' hpi
  let lam : KLinMap V K.toKAlg.toKVec :=
    { toFun := coord
      map_zero := hcoord_char V.zero V.zero K.zero U.zero_mem
        (by rw [π.map_zero, kvec_zero_smul, V.zero_add])
      map_add := fun a b => by
        rcases hcoord_spec a with ⟨ua, hua, hpa⟩
        rcases hcoord_spec b with ⟨ub, hub, hpb⟩
        exact hcoord_char (V.add a b) (V.add ua ub) (K.add (coord a) (coord b))
          (U.add_mem hua hub) (by
            rw [π.map_add, hpa, hpb, V.add_smul, V.add_assoc, ← V.add_assoc (V.smul (coord a) v₀),
                V.add_comm (V.smul (coord a) v₀) ub, V.add_assoc ub, ← V.add_assoc])
      map_neg := fun a => by
        rcases hcoord_spec a with ⟨ua, hua, hpa⟩
        have hneg_smul : V.smul (K.neg (coord a)) v₀ = V.neg (V.smul (coord a) v₀) := by
          have h0 : V.add (V.smul (coord a) v₀) (V.smul (K.neg (coord a)) v₀) = V.zero := by
            rw [← V.add_smul, ab_add_right_neg K.toAbGroup, kvec_zero_smul]
          have h3 := congrArg (fun z => V.add (V.neg (V.smul (coord a) v₀)) z) h0
          rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_zero] at h3
          exact h3
        exact hcoord_char (V.neg a) (V.neg ua) (K.neg (coord a)) (kSubspace_neg_mem U hua)
          (by rw [π.map_neg, hpa, ab_neg_add V.toAbGroup, hneg_smul])
      map_smul := fun d a => by
        rcases hcoord_spec a with ⟨ua, hua, hpa⟩
        exact hcoord_char (V.smul d a) (V.smul d ua) (K.mul d (coord a)) (U.smul_mem d hua)
          (by rw [π.map_smul, hpa, V.smul_add, V.mul_smul]) }
  refine ⟨lam, fun u hu => ?_, ?_⟩
  · have huU1 : U1.mem u := ⟨u, K.zero, hu, by rw [kvec_zero_smul, V.add_zero]⟩
    exact hcoord_char u u K.zero hu (by rw [hπ_id u huU1, kvec_zero_smul, V.add_zero])
  · have hvU1 : U1.mem v₀ := ⟨V.zero, K.one, U.zero_mem, by rw [V.one_smul, V.zero_add]⟩
    exact hcoord_char v₀ V.zero K.one U.zero_mem (by rw [hπ_id v₀ hvU1, V.one_smul, V.zero_add])

private theorem kTensor_eq_zero_of_functionals {K : KField} {V W : KVec K}
    (z : (KTensorAb K V W).Carrier)
    (h : ∀ lam : KLinMap W K.toKAlg.toKVec,
      (kTensorLift (fun v w => V.smul (lam.toFun w) v)
        (fun v₁ v₂ w => V.smul_add (lam.toFun w) v₁ v₂)
        (fun v w₁ w₂ => by
          rw [lam.map_add]
          exact V.add_smul (lam.toFun w₁) (lam.toFun w₂) v)
        (fun c v w => by
          rw [lam.map_smul]
          exact (V.mul_smul (lam.toFun w) c v).symm.trans
            (congrArg (fun r => V.smul r v) (K.mul_comm (lam.toFun w) c)))).toFun z = V.zero) :
    z = (KTensorAb K V W).zero := by
  let evalList : List (V.Carrier × W.Carrier) → (KTensorAb K V W).Carrier :=
    fun L => L.foldr (fun p acc => (KTensorAb K V W).add (kTensorPure p.1 p.2) acc) (KTensorAb K V W).zero
  have evalList_nil : evalList [] = (KTensorAb K V W).zero := rfl
  have evalList_cons : ∀ p L, evalList (p :: L) = (KTensorAb K V W).add (kTensorPure p.1 p.2) (evalList L) :=
    fun _ _ => rfl
  have hexists_list : ∀ x : (KTensorAb K V W).Carrier, ∃ L, x = evalList L := by
    intro x
    induction x using Quot.ind with | _ a =>
    induction a using Quot.ind with | _ t =>
    induction t with
    | zero => exact ⟨[], rfl⟩
    | of p => exact ⟨[p], ((KTensorAb K V W).add_zero _).symm⟩
    | add t₁ t₂ ih1 ih2 =>
      rcases ih1 with ⟨L₁, hL₁⟩
      rcases ih2 with ⟨L₂, hL₂⟩
      refine ⟨L₁ ++ L₂, ?_⟩
      change (KTensorAb K V W).add (Quot.mk _ (Quot.mk _ t₁)) (Quot.mk _ (Quot.mk _ t₂)) = _
      rw [hL₁, hL₂]
      clear hL₁ hL₂ t₁ t₂
      induction L₁ with
      | nil => rw [evalList_nil, List.nil_append, (KTensorAb K V W).zero_add]
      | cons p rest ih =>
        rw [evalList_cons, List.cons_append, evalList_cons, (KTensorAb K V W).add_assoc, ih]
    | neg t ih =>
      rcases ih with ⟨L, hL⟩
      refine ⟨L.map (fun p => (V.neg p.1, p.2)), ?_⟩
      change (KTensorAb K V W).neg (Quot.mk _ (Quot.mk _ t)) = _
      rw [hL]
      clear hL t
      induction L with
      | nil => exact ab_neg_zero (KTensorAb K V W)
      | cons p rest ih =>
        rw [evalList_cons, List.map_cons, evalList_cons, ab_neg_add (KTensorAb K V W), ih]
        congr 1
        have hneg : (KTensorAb K V W).add (kTensorPure p.1 p.2) (kTensorPure (V.neg p.1) p.2) =
            (KTensorAb K V W).zero := by
          have hr : kTensorPure (V.add p.1 (V.neg p.1)) p.2 =
              (KTensorAb K V W).add (kTensorPure p.1 p.2) (kTensorPure (V.neg p.1) p.2) :=
            Quot.sound (AbCong.rel (KBilinRel.add_left p.1 (V.neg p.1) p.2))
          rw [ab_add_right_neg V.toAbGroup, kTensorPure_zero_left] at hr
          exact hr.symm
        have h2 := congrArg (fun q => (KTensorAb K V W).add ((KTensorAb K V W).neg (kTensorPure p.1 p.2)) q) hneg
        rw [← (KTensorAb K V W).add_assoc, (KTensorAb K V W).add_left_neg,
            (KTensorAb K V W).zero_add, (KTensorAb K V W).add_zero] at h2
        exact h2.symm
  have hphi_list : ∀ (lam : KLinMap W K.toKAlg.toKVec) (L : List (V.Carrier × W.Carrier)),
      (kTensorLift (fun v w => V.smul (lam.toFun w) v)
        (fun v₁ v₂ w => V.smul_add (lam.toFun w) v₁ v₂)
        (fun v w₁ w₂ => by
          rw [lam.map_add]
          exact V.add_smul (lam.toFun w₁) (lam.toFun w₂) v)
        (fun c v w => by
          rw [lam.map_smul]
          exact (V.mul_smul (lam.toFun w) c v).symm.trans
            (congrArg (fun r => V.smul r v) (K.mul_comm (lam.toFun w) c)))).toFun (evalList L) =
      L.foldr (fun p acc => V.add (V.smul (lam.toFun p.2) p.1) acc) V.zero := by
    intro lam L
    induction L with
    | nil => rfl
    | cons p rest ih =>
      rw [evalList_cons, AbHom.map_add, ih]
      rfl
  let listSpan : List W.Carrier → KSubspace K W := fun ws =>
    { mem := fun w => ∃ cs : List K.Carrier,
        w = (cs.zip ws).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero
      zero_mem := ⟨[], rfl⟩
      add_mem := fun {x y} ⟨cs₁, hx⟩ ⟨cs₂, hy⟩ => by
        -- Pad shorter list with zeros to length of ws
        let pad : List K.Carrier → List W.Carrier → List K.Carrier :=
          fun cs us => us.zipWith (fun _ c => c) (cs ++ List.replicate us.length K.zero)
        have hpad_sum : ∀ (us : List W.Carrier) (cs : List K.Carrier),
            ((cs.zip us).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero) =
            ((pad cs us).zip us).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero := by
          intro us
          induction us with
          | nil => intro cs; simp [pad]
          | cons u rest ih =>
            intro cs
            cases cs with
            | nil =>
              dsimp only [pad, List.zip_nil_left, List.foldr_nil, List.nil_append, List.length_cons,
                List.replicate_succ, List.zipWith_cons_cons, List.zip_cons_cons, List.foldr_cons]
              rw [kvec_zero_smul, W.zero_add]
              clear ih
              have hzero_rep : ∀ (rs : List W.Carrier) (k : Nat),
                  ((rs.zipWith (fun _ c => c) (List.replicate k K.zero)).zip rs).foldr
                    (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero = W.zero := by
                intro rs
                induction rs with
                | nil => intro k; simp
                | cons r rs' ihr =>
                  intro k
                  cases k with
                  | zero => simp
                  | succ k' =>
                    simp [List.replicate_succ, kvec_zero_smul, W.zero_add, ihr k']
              exact (hzero_rep rest rest.length).symm
            | cons c cs' =>
              dsimp only [pad, List.cons_append, List.length_cons, List.replicate_succ,
                List.zipWith_cons_cons, List.zip_cons_cons, List.foldr_cons]
              congr 1
              -- pad (c :: cs') (u :: rest) tail is zipWith on cs' ++ replicate (rest.length + 1) 0
              have htail : ∀ (rs : List W.Carrier) (ds : List K.Carrier) (k : Nat),
                  rs.length ≤ k →
                  ((ds.zip rs).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero) =
                  ((rs.zipWith (fun _ c => c) (ds ++ List.replicate k K.zero)).zip rs).foldr
                    (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero := by
                intro rs
                induction rs with
                | nil => intro ds k _; simp
                | cons r rs' ihr =>
                  intro ds k hk
                  cases ds with
                  | nil =>
                    cases k with
                    | zero => simp at hk
                    | succ k' =>
                      simp only [List.zip_nil_left, List.foldr_nil, List.nil_append,
                        List.replicate_succ, List.zipWith_cons_cons, List.zip_cons_cons, List.foldr_cons]
                      rw [kvec_zero_smul, W.zero_add]
                      exact ihr [] k' (by simp at hk; omega)
                  | cons d ds' =>
                    simp only [List.cons_append, List.zipWith_cons_cons, List.zip_cons_cons, List.foldr_cons]
                    congr 1
                    exact ihr ds' k (by simp at hk; omega)
              exact htail rest cs' (rest.length + 1) (by omega)
        have hadd_zip : ∀ (us : List W.Carrier) (as bs : List K.Carrier),
            as.length = us.length → bs.length = us.length →
            W.add ((as.zip us).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero)
                  ((bs.zip us).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero) =
            (((as.zipWith K.add bs).zip us).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero) := by
          intro us
          induction us with
          | nil =>
            intro as bs ha hb
            cases as <;> cases bs <;> simp at ha hb ⊢
            exact W.zero_add W.zero
          | cons u rest ih =>
            intro as bs ha hb
            cases as with
            | nil => simp at ha
            | cons a as' =>
              cases bs with
              | nil => simp at hb
              | cons b bs' =>
                simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.foldr_cons]
                rw [W.add_smul, W.add_assoc, ← W.add_assoc (List.foldr _ _ _),
                    W.add_comm (List.foldr _ _ _) (W.smul b u), W.add_assoc (W.smul b u),
                    ← W.add_assoc, ih as' bs' (by simp at ha; exact ha) (by simp at hb; exact hb)]
        have hpad_len : ∀ (cs : List K.Carrier) (us : List W.Carrier),
            (pad cs us).length = us.length := by
          intro cs us
          dsimp only [pad]
          simp [List.length_zipWith]
        refine ⟨(pad cs₁ ws).zipWith K.add (pad cs₂ ws), ?_⟩
        rw [hx, hy, hpad_sum ws cs₁, hpad_sum ws cs₂]
        exact hadd_zip ws (pad cs₁ ws) (pad cs₂ ws) (hpad_len cs₁ ws) (hpad_len cs₂ ws)
      smul_mem := fun c {x} ⟨cs, hx⟩ => by
        refine ⟨cs.map (K.mul c), ?_⟩
        rw [hx]
        have hsmul : ∀ (ds : List K.Carrier) (us : List W.Carrier),
            W.smul c ((ds.zip us).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero) =
            ((ds.map (K.mul c)).zip us).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero := by
          intro ds
          induction ds with
          | nil => intro us; simp [kvec_smul_zero]
          | cons a ds' ih =>
            intro us
            cases us with
            | nil => simp [kvec_smul_zero]
            | cons u rest =>
              simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons]
              rw [W.smul_add, W.mul_smul, ih rest]
        exact hsmul cs ws }
  have hmem_head_or_tail : ∀ (w : W.Carrier) (ws : List W.Carrier), w ∈ ws → (listSpan ws).mem w := by
    intro w ws hw
    induction ws with
    | nil => cases hw
    | cons u rest ih =>
      cases hw with
      | head =>
        exact ⟨[K.one], by simp [W.one_smul, W.add_zero]⟩
      | tail _ hmem =>
        rcases ih hmem with ⟨cs, hcs⟩
        exact ⟨K.zero :: cs, by simp [kvec_zero_smul, W.zero_add, hcs]⟩
  have hstrong : ∀ (n : Nat) (L : List (V.Carrier × W.Carrier)), L.length ≤ n →
      (∀ lam : KLinMap W K.toKAlg.toKVec,
        L.foldr (fun p acc => V.add (V.smul (lam.toFun p.2) p.1) acc) V.zero = V.zero) →
      evalList L = (KTensorAb K V W).zero := by
    intro n
    induction n with
    | zero =>
      intro L hlen _
      cases L with
      | nil => rfl
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro L hlen hlam
      cases L with
      | nil => rfl
      | cons p₀ rest =>
        rcases p₀ with ⟨v₀, w₀⟩
        let ws := rest.map Prod.snd
        by_cases hspan : (listSpan ws).mem w₀
        · rcases hspan with ⟨cs, hcs⟩
          -- Rewrite v₀ ⊗ w₀ into rest by distributing into rest
          have hadd_into : ∀ (rs : List (V.Carrier × W.Carrier)) (ds : List K.Carrier),
              ∃ rs' : List (V.Carrier × W.Carrier),
                rs'.length = rs.length ∧
                evalList rs' = (KTensorAb K V W).add
                  (kTensorPure v₀ ((ds.zip (rs.map Prod.snd)).foldr (fun q acc => W.add (W.smul q.1 q.2) acc) W.zero))
                  (evalList rs) := by
            intro rs
            induction rs with
            | nil =>
              intro ds
              refine ⟨[], rfl, ?_⟩
              rw [List.map_nil, List.zip_nil_right, List.foldr_nil, kTensorPure_zero_right,
                  evalList_nil, (KTensorAb K V W).zero_add]
            | cons q rs' ihr =>
              intro ds
              cases ds with
              | nil =>
                refine ⟨q :: rs', rfl, ?_⟩
                rw [List.zip_nil_left, List.foldr_nil, kTensorPure_zero_right, (KTensorAb K V W).zero_add]
              | cons d ds' =>
                rcases ihr ds' with ⟨rs'', hlen'', hev''⟩
                refine ⟨(V.add (V.smul d v₀) q.1, q.2) :: rs'', by simp [hlen''], ?_⟩
                rw [evalList_cons, evalList_cons, List.map_cons, List.zip_cons_cons, List.foldr_cons]
                have hsplit1 : kTensorPure v₀ (W.add (W.smul d q.2)
                    ((ds'.zip (rs'.map Prod.snd)).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero)) =
                    (KTensorAb K V W).add (kTensorPure v₀ (W.smul d q.2))
                      (kTensorPure v₀ ((ds'.zip (rs'.map Prod.snd)).foldr (fun p acc => W.add (W.smul p.1 p.2) acc) W.zero)) :=
                  Quot.sound (AbCong.rel (KBilinRel.add_right v₀ _ _))
                have hmid : kTensorPure (V.smul d v₀) q.2 = kTensorPure v₀ (W.smul d q.2) :=
                  Quot.sound (AbCong.rel (KBilinRel.smul_mid d v₀ q.2))
                have hsplit2 : kTensorPure (V.add (V.smul d v₀) q.1) q.2 =
                    (KTensorAb K V W).add (kTensorPure (V.smul d v₀) q.2) (kTensorPure q.1 q.2) :=
                  Quot.sound (AbCong.rel (KBilinRel.add_left _ _ _))
                rw [hsplit2, hmid, hev'', hsplit1]
                let T := KTensorAb K V W
                rw [T.add_assoc, ← T.add_assoc (kTensorPure q.1 q.2),
                    T.add_comm (kTensorPure q.1 q.2) (kTensorPure v₀ _),
                    T.add_assoc (kTensorPure v₀ _), ← T.add_assoc]
          rcases hadd_into rest cs with ⟨rest', hlen', hev'⟩
          have heq_eval : evalList ((v₀, w₀) :: rest) = evalList rest' := by
            rw [evalList_cons, hcs, hev']
          rw [heq_eval]
          apply ih rest' (by simp at hlen; omega)
          intro lam
          rw [← hphi_list lam rest', ← heq_eval, hphi_list lam ((v₀, w₀) :: rest)]
          exact hlam lam
        · rcases kVec_functional_sep (listSpan ws) w₀ hspan with ⟨lam, hlamU, hlam1⟩
          have hrest0 : rest.foldr (fun p acc => V.add (V.smul (lam.toFun p.2) p.1) acc) V.zero = V.zero := by
            have hgo : ∀ (rs : List (V.Carrier × W.Carrier)),
                (∀ p : V.Carrier × W.Carrier, p ∈ rs → (listSpan ws).mem p.2) →
                rs.foldr (fun p acc => V.add (V.smul (lam.toFun p.2) p.1) acc) V.zero = V.zero := by
              intro rs
              induction rs with
              | nil => intro _; rfl
              | cons q rs' ihr =>
                intro hmem
                dsimp only [List.foldr_cons]
                rw [hlamU q.2 (hmem q (List.Mem.head _)), kvec_zero_smul, V.zero_add]
                exact ihr (fun p hp => hmem p (List.Mem.tail _ hp))
            exact hgo rest (fun p hp => hmem_head_or_tail p.2 ws (List.mem_map_of_mem hp))
          have hv0 : v₀ = V.zero := by
            have h0 := hlam lam
            dsimp only [List.foldr_cons] at h0
            rw [hlam1, V.one_smul, hrest0, V.add_zero] at h0
            exact h0
          rw [evalList_cons, hv0, kTensorPure_zero_left, (KTensorAb K V W).zero_add]
          apply ih rest (by simp at hlen; omega)
          intro lam'
          have h0 := hlam lam'
          dsimp only [List.foldr_cons] at h0
          rw [hv0, kvec_smul_zero V (lam'.toFun w₀), V.zero_add] at h0
          exact h0
  rcases hexists_list z with ⟨L, hL⟩
  rw [hL]
  apply hstrong L.length L (Nat.le_refl _)
  intro lam
  rw [← hphi_list lam L, ← hL]
  exact h lam

/-! ## Section 2: Conjuncts 1 & 2 (Stable Categories, t-Structures, and FunLe0) -/

private theorem part1_tstructure_orth_unique (C : StableCat) (t : TStructure C) :
    (∀ Y, t.leNeg1 Y ↔ ∀ X, t.ge0 X → ∀ f : C.Hom X Y, f = C.zero X Y) ∧
    (∀ X, t.ge0 X ↔ ∀ Y, t.leNeg1 Y → ∀ f : C.Hom X Y, f = C.zero X Y) ∧
    (∀ t' : TStructure C, (∀ X, t.ge0 X ↔ t'.ge0 X) → (∀ Y, t.le0 Y ↔ t'.le0 Y)) := by
  have hleNeg1 : ∀ Y, t.leNeg1 Y ↔ ∀ X, t.ge0 X → ∀ f : C.Hom X Y, f = C.zero X Y := by
    intro Y
    constructor
    · intro hY X hX f
      exact t.orth X Y hX hY f
    · intro hY
      rcases t.trunc Y with ⟨t0, f0, u, v, w, ht0, hf0, hdist⟩
      have hu : u = C.zero t0 Y := hY t0 ht0 u
      have hcomp : C.comp (C.id Y) u = C.zero t0 Y := by
        rw [hu, C.comp_zero_right]
      rcases C.hom_contra_exact hdist (C.id Y) hcomp with ⟨g, hgv⟩
      have hret : IsCatRetract C (C.shift Y) (C.shift f0) :=
        ⟨C.shiftMap v, C.shiftMap g, by rw [← C.shiftMap_comp, hgv, C.shiftMap_id]⟩
      exact t.le0_retract (C.shift Y) (C.shift f0) hret hf0
  have hge0 : ∀ X, t.ge0 X ↔ ∀ Y, t.leNeg1 Y → ∀ f : C.Hom X Y, f = C.zero X Y := by
    intro X
    constructor
    · intro hX Y hY f
      exact t.orth X Y hX hY f
    · intro hX
      rcases t.trunc X with ⟨t0, f0, u, v, w, ht0, hf0, hdist⟩
      have hv : v = C.zero X f0 := hX f0 hf0 v
      have hcomp : C.comp v (C.id X) = C.zero X f0 := by
        rw [hv, C.comp_zero_left]
      rcases C.hom_cov_exact hdist (C.id X) hcomp with ⟨g, hug⟩
      exact t.ge0_retract X t0 ⟨g, u, hug⟩ ht0
  refine ⟨hleNeg1, hge0, fun t' hge => fun Y => ?_⟩
  have hshift : C.shift (C.shiftInv Y) = Y := C.shift_inv Y
  have hle1 : t.le0 Y ↔ t.leNeg1 (C.shiftInv Y) := by
    dsimp only [TStructure.leNeg1]; rw [hshift]
  have hle2 : t'.le0 Y ↔ t'.leNeg1 (C.shiftInv Y) := by
    dsimp only [TStructure.leNeg1]; rw [hshift]
  have hleNeg1_t' : t'.leNeg1 (C.shiftInv Y) ↔
      ∀ X, t'.ge0 X → ∀ f : C.Hom X (C.shiftInv Y), f = C.zero X (C.shiftInv Y) := by
    constructor
    · intro hY X hX f; exact t'.orth X (C.shiftInv Y) hX hY f
    · intro hY
      rcases t'.trunc (C.shiftInv Y) with ⟨t0, f0, u, v, w, ht0, hf0, hdist⟩
      have hu : u = C.zero t0 (C.shiftInv Y) := hY t0 ht0 u
      have hcomp : C.comp (C.id (C.shiftInv Y)) u = C.zero t0 (C.shiftInv Y) := by
        rw [hu, C.comp_zero_right]
      rcases C.hom_contra_exact hdist (C.id (C.shiftInv Y)) hcomp with ⟨g, hgv⟩
      have hret : IsCatRetract C (C.shift (C.shiftInv Y)) (C.shift f0) :=
        ⟨C.shiftMap v, C.shiftMap g, by rw [← C.shiftMap_comp, hgv, C.shiftMap_id]⟩
      exact t'.le0_retract (C.shift (C.shiftInv Y)) (C.shift f0) hret hf0
  rw [hle1, hle2, hleNeg1, hleNeg1_t']
  constructor
  · intro h X hX f; exact h X ((hge X).mpr hX) f
  · intro h X hX f; exact h X ((hge X).mp hX) f

private theorem part2_funLe0_props (C D : StableCat) (tC : TStructure C) (tD : TStructure D) :
    (∀ F : ExactContraFunctor C D, FunLe0 tC tD F →
      ∀ X, tC.ge0 X → tD.le0 (D.shiftInv (F.obj X))) ∧
    (∀ (F₁ F F₂ : ExactContraFunctor C D),
      FunLe0 tC tD F₁ → FunLe0 tC tD F₂ →
      (∀ X, ∃ u v w, D.DistTriangle (F₁.obj X) (F.obj X) (F₂.obj X) u v w) →
      FunLe0 tC tD F) ∧
    (∀ (F : ExactContraFunctor C D), FunLe0 tC tD F →
      ∀ (X : C.Obj) (Y : D.Obj), tC.ge0 X → tD.ge0 Y →
      ∀ f : D.Hom (D.shift Y) (F.obj X), f = D.zero (D.shift Y) (F.obj X)) := by
  have hchar := (part1_tstructure_orth_unique D tD).1
  refine ⟨?_, ?_, ?_⟩
  · intro F hF X hX
    exact tD.le0_shiftInv (F.obj X) (hF X hX)
  · intro F₁ F F₂ hF₁ hF₂ htri X hX
    rcases htri X with ⟨u, v, w, hdist⟩
    rcases D.dist_shiftInv hdist with ⟨w', hdist'⟩
    have hleNeg : tD.leNeg1 (D.shiftInv (F.obj X)) := by
      rw [hchar]
      intro W hW f
      have hle2 : tD.leNeg1 (D.shiftInv (F₂.obj X)) := by
        dsimp only [TStructure.leNeg1]; rw [D.shift_inv]; exact hF₂ X hX
      have hle1 : tD.leNeg1 (D.shiftInv (F₁.obj X)) := by
        dsimp only [TStructure.leNeg1]; rw [D.shift_inv]; exact hF₁ X hX
      have hvf : D.comp (D.shiftInvMap v) f = D.zero W (D.shiftInv (F₂.obj X)) :=
        tD.orth W (D.shiftInv (F₂.obj X)) hW hle2 (D.comp (D.shiftInvMap v) f)
      rcases D.hom_cov_exact hdist' f hvf with ⟨g, hgu⟩
      have hg0 : g = D.zero W (D.shiftInv (F₁.obj X)) :=
        tD.orth W (D.shiftInv (F₁.obj X)) hW hle1 g
      rw [← hgu, hg0, D.comp_zero_right]
    dsimp only [TStructure.leNeg1] at hleNeg
    rw [D.shift_inv] at hleNeg
    exact hleNeg
  · intro F hF X Y hX hY f
    apply D.shiftInvMap_inj
    rw [D.shiftInvMap_zero]
    have hle : tD.leNeg1 (D.shiftInv (F.obj X)) := by
      dsimp only [TStructure.leNeg1]; rw [D.shift_inv]; exact hF X hX
    have hinv : D.shiftInv (D.shift Y) = Y := D.inv_shift Y
    have hge_inv : tD.ge0 (D.shiftInv (D.shift Y)) := by rw [hinv]; exact hY
    exact tD.orth (D.shiftInv (D.shift Y)) (D.shiftInv (F.obj X)) hge_inv hle (D.shiftInvMap f)

/-! ## Section 3: Conjunct 3 (General Torsion Pair Generation & Extremal Tensor Torsion Pairs) -/

private structure SubMod {A : Ring} (M : Mod A) where
  mem : M.Carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  act_mem : ∀ (r : A.Carrier) {x}, mem x → mem (M.act r x)

private abbrev subModToMod {A : Ring} {M : Mod A} (N : SubMod M) : Mod A where
  Carrier := { x : M.Carrier // N.mem x }
  zero := ⟨M.zero, N.zero_mem⟩
  add := fun a b => ⟨M.add a.1 b.1, N.add_mem a.2 b.2⟩
  neg := fun a => ⟨M.neg a.1, N.neg_mem a.2⟩
  add_assoc := fun a b c => Subtype.ext (M.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (M.zero_add a.1)
  add_zero := fun a => Subtype.ext (M.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (M.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (M.add_comm a.1 b.1)
  act := fun r a => ⟨M.act r a.1, N.act_mem r a.2⟩
  act_add := fun r a b => Subtype.ext (M.act_add r a.1 b.1)
  add_act := fun r s a => Subtype.ext (M.add_act r s a.1)
  mul_act := fun r s a => Subtype.ext (M.mul_act r s a.1)
  one_act := fun a => Subtype.ext (M.one_act a.1)

private def subModIncl {A : Ring} {M : Mod A} (N : SubMod M) : ModHom (subModToMod N) M where
  toFun := Subtype.val
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def subModQuotRel {A : Ring} {M : Mod A} (N : SubMod M) (x y : M.Carrier) : Prop :=
  N.mem (M.add x (M.neg y))

private def quotMod {A : Ring} {M : Mod A} (N : SubMod M) : Mod A where
  toAbGroup := AbQuot M.toAbGroup (subModQuotRel N)
  act := fun r => Quot.lift (fun x => Quot.mk _ (M.act r x)) (by
    intro x y h
    induction h with
    | rel hxy =>
      rename_i x' y'
      apply Quot.sound; apply AbCong.rel
      change N.mem (M.add (M.act r x') (M.neg (M.act r y')))
      rw [← mod_act_neg M r y', ← M.act_add]
      exact N.act_mem r hxy
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 =>
      change Quot.mk _ (M.act r (M.add _ _)) = Quot.mk _ (M.act r (M.add _ _))
      rw [M.act_add, M.act_add]
      change (AbQuot M.toAbGroup (subModQuotRel N)).add (Quot.mk _ _) (Quot.mk _ _) = _
      rw [ih1, ih2]
    | neg_congr _ ih =>
      change Quot.mk _ (M.act r (M.neg _)) = Quot.mk _ (M.act r (M.neg _))
      rw [mod_act_neg, mod_act_neg]
      exact congrArg (AbQuot M.toAbGroup (subModQuotRel N)).neg ih)
  act_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) (M.act_add r x y)
  add_act := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.add_act r s x)
  mul_act := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.mul_act r s x)
  one_act := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.one_act x)

private def quotModProj {A : Ring} {M : Mod A} (N : SubMod M) : ModHom M (quotMod N) where
  toFun := Quot.mk _
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private theorem abCong_subMod_mem {A : Ring} {M : Mod A} (N : SubMod M) {x y : M.Carrier}
    (h : AbCong M.toAbGroup (subModQuotRel N) x y) : N.mem (M.add x (M.neg y)) := by
  induction h with
  | rel hxy => exact hxy
  | refl a => rw [ab_add_right_neg M.toAbGroup]; exact N.zero_mem
  | symm h_ab ih =>
    rename_i a b
    clear h_ab
    have heq : M.add b (M.neg a) = M.neg (M.add a (M.neg b)) := by
      rw [ab_neg_add M.toAbGroup, ab_neg_neg M.toAbGroup, M.add_comm]
    rw [heq]; exact N.neg_mem ih
  | trans h_ab h_bc ih1 ih2 =>
    rename_i a b c
    clear h_ab h_bc
    have hsum : M.add a (M.neg c) = M.add (M.add a (M.neg b)) (M.add b (M.neg c)) := by
      rw [M.add_assoc, ← M.add_assoc (M.neg b), M.add_left_neg, M.zero_add]
    rw [hsum]; exact N.add_mem ih1 ih2
  | add_congr _ _ ih1 ih2 =>
    rename_i x₁ x₂ y₁ y₂ _ _
    have hsum : M.add (M.add x₁ y₁) (M.neg (M.add x₂ y₂)) =
        M.add (M.add x₁ (M.neg x₂)) (M.add y₁ (M.neg y₂)) := by
      rw [ab_neg_add M.toAbGroup, M.add_assoc, ← M.add_assoc y₁,
          M.add_comm y₁ (M.neg x₂), M.add_assoc (M.neg x₂), ← M.add_assoc]
    rw [hsum]; exact N.add_mem ih1 ih2
  | neg_congr _ ih =>
    rename_i x₁ x₂ _
    have heq : M.add (M.neg x₁) (M.neg (M.neg x₂)) = M.neg (M.add x₁ (M.neg x₂)) := by
      rw [ab_neg_add M.toAbGroup]
    rw [heq]; exact N.neg_mem ih

private theorem quotMod_eq_zero_iff {A : Ring} {M : Mod A} (N : SubMod M) (x : M.Carrier) :
    (quotModProj N).toFun x = (quotMod N).zero ↔ N.mem x := by
  constructor
  · intro h
    let P : (quotMod N).Carrier → Prop := Quot.lift (fun y => N.mem (M.add x (M.neg y))) (by
      intro y₁ y₂ hr
      have h12 := abCong_subMod_mem N hr
      apply propext; constructor
      · intro hx1
        have hsum : M.add x (M.neg y₂) = M.add (M.add x (M.neg y₁)) (M.add y₁ (M.neg y₂)) := by
          rw [M.add_assoc, ← M.add_assoc (M.neg y₁), M.add_left_neg, M.zero_add]
        rw [hsum]; exact N.add_mem hx1 h12
      · intro hx2
        have h21 : N.mem (M.add y₂ (M.neg y₁)) := by
          have heq : M.add y₂ (M.neg y₁) = M.neg (M.add y₁ (M.neg y₂)) := by
            rw [ab_neg_add M.toAbGroup, ab_neg_neg M.toAbGroup, M.add_comm]
          rw [heq]; exact N.neg_mem h12
        have hsum : M.add x (M.neg y₁) = M.add (M.add x (M.neg y₂)) (M.add y₂ (M.neg y₁)) := by
          rw [M.add_assoc, ← M.add_assoc (M.neg y₂), M.add_left_neg, M.zero_add]
        rw [hsum]; exact N.add_mem hx2 h21)
    have hPx : P ((quotModProj N).toFun x) := by
      change N.mem (M.add x (M.neg x))
      rw [ab_add_right_neg M.toAbGroup]; exact N.zero_mem
    rw [h] at hPx
    change N.mem (M.add x (M.neg M.zero)) at hPx
    rw [ab_neg_zero M.toAbGroup, M.add_zero] at hPx
    exact hPx
  · intro hx
    apply Quot.sound; apply AbCong.rel
    change N.mem (M.add x (M.neg M.zero))
    rw [ab_neg_zero M.toAbGroup, M.add_zero]
    exact hx

private theorem subMod_ses {A : Ring} {M : Mod A} (N : SubMod M) :
    IsModShortExact (subModIncl N) (quotModProj N) := by
  refine ⟨fun x₁ x₂ h => Subtype.ext h, ?_, fun m => ?_⟩
  · intro y
    induction y using Quot.ind with | _ m =>
    exact ⟨m, rfl⟩
  · rw [quotMod_eq_zero_iff]
    constructor
    · intro hm; exact ⟨⟨m, hm⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx

private theorem orthLeft_ext_closed {A : Ring} (F : Mod A → Prop)
    {L M N : Mod A} (i : ModHom L M) (p : ModHom M N)
    (hses : IsModShortExact i p)
    (hL : OrthLeft F L) (hN : OrthLeft F N) : OrthLeft F M := by
  intro Y hY f
  have hfi : ModHom.comp f i = ModHom.zero L Y := hL Y hY (ModHom.comp f i)
  have hker : ∀ m, p.toFun m = N.zero → f.toFun m = Y.zero := by
    intro m hm
    rcases (hses.2.2 m).mp hm with ⟨l, rfl⟩
    exact congrArg (fun g => g.toFun l) hfi
  let gFun : N.Carrier → Y.Carrier := fun n => f.toFun (Classical.choose (hses.2.1 n))
  have hg_well : ∀ n m, p.toFun m = n → f.toFun m = gFun n := by
    intro n m hm
    let m0 := Classical.choose (hses.2.1 n)
    have hm0 : p.toFun m0 = n := Classical.choose_spec (hses.2.1 n)
    have hdiff : p.toFun (M.add m (M.neg m0)) = N.zero := by
      rw [p.map_add, p.map_neg, hm, hm0, ab_add_right_neg N.toAbGroup]
    have hfdiff : f.toFun (M.add m (M.neg m0)) = Y.zero := hker _ hdiff
    rw [f.map_add, f.map_neg] at hfdiff
    exact ab_eq_of_sub_zero Y.toAbGroup hfdiff
  let g : ModHom N Y :=
    { toFun := gFun
      map_zero := (hg_well N.zero M.zero p.map_zero).symm.trans f.map_zero
      map_add := fun n₁ n₂ => by
        rcases hses.2.1 n₁ with ⟨m₁, hm₁⟩
        rcases hses.2.1 n₂ with ⟨m₂, hm₂⟩
        rw [← hg_well n₁ m₁ hm₁, ← hg_well n₂ m₂ hm₂, ← f.map_add]
        exact (hg_well (N.add n₁ n₂) (M.add m₁ m₂) (by rw [p.map_add, hm₁, hm₂])).symm
      map_neg := fun n => by
        rcases hses.2.1 n with ⟨m, hm⟩
        rw [← hg_well n m hm, ← f.map_neg]
        exact (hg_well (N.neg n) (M.neg m) (by rw [p.map_neg, hm])).symm
      map_act := fun r n => by
        rcases hses.2.1 n with ⟨m, hm⟩
        rw [← hg_well n m hm, ← f.map_act]
        exact (hg_well (N.act r n) (M.act r m) (by rw [p.map_act, hm])).symm }
  have hg0 : g = ModHom.zero N Y := hN Y hY g
  apply modHom_ext
  intro m
  rw [hg_well (p.toFun m) m rfl]
  exact congrArg (fun h => h.toFun (p.toFun m)) hg0

private theorem part3a_general_torsion (A : Ring) (S : Mod A → Prop) :
    ∃ p : TorsionPair A, p.T = OrthLeft (OrthRight S) ∧ p.F = OrthRight S := by
  let T : Mod A → Prop := OrthLeft (OrthRight S)
  let F : Mod A → Prop := OrthRight S
  have hS_sub_T : ∀ X, S X → T X := fun X hX Y hY f => hY X hX f
  have hses_all : ∀ M : Mod A, ∃ (t f : Mod A) (i : ModHom t M) (p : ModHom M f),
      T t ∧ F f ∧ IsModShortExact i p := by
    intro M
    -- Torsion submodule t(M) = smallest submodule containing all images of morphisms from T-modules
    let IsTorsImg : M.Carrier → Prop := fun x =>
      ∃ (N : Mod A) (f : ModHom N M) (n : N.Carrier), T N ∧ f.toFun n = x
    let TorsMem : M.Carrier → Prop := fun x =>
      ∀ U : SubMod M, (∀ y, IsTorsImg y → U.mem y) → U.mem x
    let tSub : SubMod M :=
      { mem := TorsMem
        zero_mem := fun U _ => U.zero_mem
        add_mem := fun hx hy U hU => U.add_mem (hx U hU) (hy U hU)
        neg_mem := fun hx U hU => U.neg_mem (hx U hU)
        act_mem := fun r {x} hx U hU => U.act_mem r (hx U hU) }
    have hT_sub : T (subModToMod tSub) := by
      intro Y hY g
      let Ksub : SubMod M :=
        { mem := fun x => ∃ hx : TorsMem x, g.toFun ⟨x, hx⟩ = Y.zero
          zero_mem := ⟨tSub.zero_mem, g.map_zero⟩
          add_mem := fun ⟨hx, hgx⟩ ⟨hy, hgy⟩ =>
            ⟨tSub.add_mem hx hy, by
              change g.toFun ((subModToMod tSub).add ⟨_, hx⟩ ⟨_, hy⟩) = Y.zero
              rw [g.map_add, hgx, hgy, Y.zero_add]⟩
          neg_mem := fun ⟨hx, hgx⟩ =>
            ⟨tSub.neg_mem hx, by
              change g.toFun ((subModToMod tSub).neg ⟨_, hx⟩) = Y.zero
              rw [g.map_neg, hgx, ab_neg_zero Y.toAbGroup]⟩
          act_mem := fun r {x} ⟨hx, hgx⟩ =>
            ⟨tSub.act_mem r hx, by
              change g.toFun ((subModToMod tSub).act r ⟨x, hx⟩) = Y.zero
              rw [g.map_act, hgx, mod_act_zero]⟩ }
      have hK_all : ∀ y, IsTorsImg y → Ksub.mem y := by
        rintro y ⟨N, f, n, hTN, rfl⟩
        have hf_mem : ∀ u : N.Carrier, TorsMem (f.toFun u) := fun u U hU =>
          hU (f.toFun u) ⟨N, f, u, hTN, rfl⟩
        let fLift : ModHom N (subModToMod tSub) :=
          { toFun := fun u => ⟨f.toFun u, hf_mem u⟩
            map_zero := Subtype.ext f.map_zero
            map_add := fun a b => Subtype.ext (f.map_add a b)
            map_neg := fun a => Subtype.ext (f.map_neg a)
            map_act := fun r a => Subtype.ext (f.map_act r a) }
        have hcomp : ModHom.comp g fLift = ModHom.zero N Y := hTN Y hY (ModHom.comp g fLift)
        exact ⟨hf_mem n, congrArg (fun h => h.toFun n) hcomp⟩
      apply modHom_ext
      intro ⟨x, hx⟩
      rcases hx Ksub hK_all with ⟨_, hgx⟩
      exact hgx
    have hF_quot : F (quotMod tSub) := by
      intro N hSN h
      have hTN : T N := hS_sub_T N hSN
      -- Form pullback P = { (n, m) ∈ N × M | proj(m) = h(n) }
      let P : Mod A :=
        { Carrier := { p : N.Carrier × M.Carrier // (quotModProj tSub).toFun p.2 = h.toFun p.1 }
          zero := ⟨(N.zero, M.zero), by rw [(quotModProj tSub).map_zero, h.map_zero]⟩
          add := fun a b => ⟨(N.add a.1.1 b.1.1, M.add a.1.2 b.1.2), by
            rw [(quotModProj tSub).map_add, h.map_add, a.2, b.2]⟩
          neg := fun a => ⟨(N.neg a.1.1, M.neg a.1.2), by
            rw [(quotModProj tSub).map_neg, h.map_neg, a.2]⟩
          add_assoc := fun a b c => Subtype.ext (Prod.ext (N.add_assoc _ _ _) (M.add_assoc _ _ _))
          zero_add := fun a => Subtype.ext (Prod.ext (N.zero_add _) (M.zero_add _))
          add_zero := fun a => Subtype.ext (Prod.ext (N.add_zero _) (M.add_zero _))
          add_left_neg := fun a => Subtype.ext (Prod.ext (N.add_left_neg _) (M.add_left_neg _))
          add_comm := fun a b => Subtype.ext (Prod.ext (N.add_comm _ _) (M.add_comm _ _))
          act := fun r a => ⟨(N.act r a.1.1, M.act r a.1.2), by
            rw [(quotModProj tSub).map_act, h.map_act, a.2]⟩
          act_add := fun r a b => Subtype.ext (Prod.ext (N.act_add _ _ _) (M.act_add _ _ _))
          add_act := fun r s a => Subtype.ext (Prod.ext (N.add_act _ _ _) (M.add_act _ _ _))
          mul_act := fun r s a => Subtype.ext (Prod.ext (N.mul_act _ _ _) (M.mul_act _ _ _))
          one_act := fun a => Subtype.ext (Prod.ext (N.one_act _) (M.one_act _)) }
      let iP : ModHom (subModToMod tSub) P :=
        { toFun := fun x => ⟨(N.zero, x.1), by rw [h.map_zero, (quotMod_eq_zero_iff tSub x.1).mpr x.2]⟩
          map_zero := Subtype.ext rfl
          map_add := fun a b => Subtype.ext (Prod.ext (N.zero_add N.zero).symm rfl)
          map_neg := fun a => Subtype.ext (Prod.ext (ab_neg_zero N.toAbGroup).symm rfl)
          map_act := fun r a => Subtype.ext (Prod.ext (mod_act_zero N r).symm rfl) }
      let pP : ModHom P N :=
        { toFun := fun x => x.1.1
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_neg := fun _ => rfl
          map_act := fun _ _ => rfl }
      have hsesP : IsModShortExact iP pP := by
        refine ⟨fun a b hab => ?_, fun n => ?_, fun ⟨⟨n, m⟩, hnm⟩ => ?_⟩
        · have h2 := congrArg (fun z => z.1.2) hab
          exact Subtype.ext h2
        · rcases (subMod_ses tSub).2.1 (h.toFun n) with ⟨m, hm⟩
          exact ⟨⟨(n, m), hm⟩, rfl⟩
        · constructor
          · intro hn
            change n = N.zero at hn
            have hm0 : (quotModProj tSub).toFun m = (quotMod tSub).zero := by
              rw [hnm, hn, h.map_zero]
            have hmT : tSub.mem m := (quotMod_eq_zero_iff tSub m).mp hm0
            refine ⟨⟨m, hmT⟩, Subtype.ext (Prod.ext hn.symm rfl)⟩
          · rintro ⟨x, hx⟩
            exact (congrArg (fun z => z.1.1) hx).symm
      have hTP : T P := orthLeft_ext_closed F iP pP hsesP hT_sub hTN
      let pi2 : ModHom P M :=
        { toFun := fun x => x.1.2
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_neg := fun _ => rfl
          map_act := fun _ _ => rfl }
      apply modHom_ext
      intro n
      rcases (subMod_ses tSub).2.1 (h.toFun n) with ⟨m, hm⟩
      have hmT : tSub.mem m := fun U hU => hU m ⟨P, pi2, ⟨(n, m), hm⟩, hTP, rfl⟩
      rw [← hm]
      exact (quotMod_eq_zero_iff tSub m).mpr hmT
    exact ⟨subModToMod tSub, quotMod tSub, subModIncl tSub, quotModProj tSub,
      hT_sub, hF_quot, subMod_ses tSub⟩
  refine ⟨{ T := T
            F := F
            orth := fun X Y hX hY f => hX Y hY f
            max_T := fun X hX => hX
            max_F := fun Y hY X hSX f => hY X (hS_sub_T X hSX) f
            ses := hses_all }, rfl, rfl⟩

private theorem pure_tensor_orth {K : KField} {R S : KAlg K}
    (pR : TorsionPair R.toRing) (pS : TorsionPair S.toRing)
    (X X' : Mod R.toRing) (Y Y' : Mod S.toRing)
    (hX : pR.T X) (_hY : pS.T Y) (hX' : pR.F X') (_hY' : pS.F Y')
    (f : ModHom (ModTensor K X Y) (ModTensor K X' Y')) :
    f = ModHom.zero (ModTensor K X Y) (ModTensor K X' Y') := by
  have hpure : ∀ (x : X.Carrier) (y : Y.Carrier),
      f.toFun (@kTensorPure K X.toKVec Y.toKVec x y) = (ModTensor K X' Y').zero := by
    intro x y
    apply kTensor_eq_zero_of_functionals (V := X'.toKVec) (W := Y'.toKVec)
    intro lam
    let phiAb : AbHom (KTensorAb K X'.toKVec Y'.toKVec) X'.toAbGroup :=
      kTensorLift (fun x' y' => X'.toKVec.smul (lam.toFun y') x')
        (fun x1 x2 y' => X'.toKVec.smul_add (lam.toFun y') x1 x2)
        (fun x' y1 y2 => by
          rw [lam.map_add]
          exact X'.toKVec.add_smul (lam.toFun y1) (lam.toFun y2) x')
        (fun c x' y' => by
          rw [lam.map_smul]
          exact (X'.toKVec.mul_smul (lam.toFun y') c x').symm.trans
            (congrArg (fun r => X'.toKVec.smul r x') (K.mul_comm (lam.toFun y') c)))
    have hphi_act : ∀ (r : R.Carrier) (z : (ModTensor K X' Y').Carrier),
        phiAb.toFun ((ModTensor K X' Y').act (@kTensorPure K R.toKVec S.toKVec r S.one) z) =
        X'.act r (phiAb.toFun z) := fun r z =>
      (kTensor_eq_of_pure
        (AbHom.comp phiAb (modTensorActPure X' Y' r S.one))
        { toFun := fun w => X'.act r (phiAb.toFun w)
          map_zero := by rw [phiAb.map_zero, mod_act_zero]
          map_add := fun u v => by rw [phiAb.map_add, X'.act_add]
          map_neg := fun u => by rw [phiAb.map_neg, mod_act_neg] }
        (fun x' y' => by
          change X'.act (R.smul (lam.toFun (Y'.act S.one y')) R.one) (X'.act r x') =
            X'.act r (X'.act (R.smul (lam.toFun y') R.one) x')
          rw [Y'.one_act, ← X'.mul_act, ← X'.mul_act]
          congr 1
          rw [R.smul_mul_left (lam.toFun y') R.one r, R.one_mul,
              R.smul_mul_right (lam.toFun y') r R.one, R.mul_one])).down z
    let g : ModHom X X' :=
      { toFun := fun u => phiAb.toFun (f.toFun (@kTensorPure K X.toKVec Y.toKVec u y))
        map_zero := by rw [kTensorPure_zero_left, f.map_zero, phiAb.map_zero]
        map_add := fun u₁ u₂ => by
          have hadd : @kTensorPure K X.toKVec Y.toKVec (X.add u₁ u₂) y =
              (ModTensor K X Y).add (@kTensorPure K X.toKVec Y.toKVec u₁ y) (@kTensorPure K X.toKVec Y.toKVec u₂ y) :=
            Quot.sound (AbCong.rel (@KBilinRel.add_left K X.toKVec Y.toKVec u₁ u₂ y))
          rw [hadd, f.map_add, phiAb.map_add]
        map_neg := fun u => by
          have hneg : @kTensorPure K X.toKVec Y.toKVec (X.neg u) y =
              (ModTensor K X Y).neg (@kTensorPure K X.toKVec Y.toKVec u y) := by
            have hsum : (ModTensor K X Y).add (@kTensorPure K X.toKVec Y.toKVec u y)
                (@kTensorPure K X.toKVec Y.toKVec (X.neg u) y) = (ModTensor K X Y).zero := by
              have hr : @kTensorPure K X.toKVec Y.toKVec (X.add u (X.neg u)) y =
                  (ModTensor K X Y).add (@kTensorPure K X.toKVec Y.toKVec u y)
                    (@kTensorPure K X.toKVec Y.toKVec (X.neg u) y) :=
                Quot.sound (AbCong.rel (@KBilinRel.add_left K X.toKVec Y.toKVec u (X.neg u) y))
              rw [ab_add_right_neg X.toAbGroup, kTensorPure_zero_left X.toKVec Y.toKVec y] at hr
              exact hr.symm
            have h2 := congrArg (fun q => (ModTensor K X Y).add ((ModTensor K X Y).neg (@kTensorPure K X.toKVec Y.toKVec u y)) q) hsum
            rw [← (ModTensor K X Y).add_assoc, (ModTensor K X Y).add_left_neg,
                (ModTensor K X Y).zero_add, (ModTensor K X Y).add_zero] at h2
            exact h2
          rw [hneg, f.map_neg, phiAb.map_neg]
        map_act := fun r u => by
          have hact : @kTensorPure K X.toKVec Y.toKVec (X.act r u) y =
              (ModTensor K X Y).act (@kTensorPure K R.toKVec S.toKVec r S.one) (@kTensorPure K X.toKVec Y.toKVec u y) := by
            change @kTensorPure K X.toKVec Y.toKVec (X.act r u) y =
              @kTensorPure K X.toKVec Y.toKVec (X.act r u) (Y.act S.one y)
            rw [Y.one_act]
          rw [hact]
          have hf := f.map_act (@kTensorPure K R.toKVec S.toKVec r S.one) (@kTensorPure K X.toKVec Y.toKVec u y)
          rw [hf, hphi_act] }
    have hg0 : g = ModHom.zero X X' := pR.orth X X' hX hX' g
    exact congrArg (fun h => h.toFun x) hg0
  apply modHom_ext
  intro z
  exact (kTensor_eq_of_pure f.toAbHom (ModHom.zero (ModTensor K X Y) (ModTensor K X' Y')).toAbHom hpure).down z

private theorem part3b_tensor_torsion (K : KField) (R S : KAlg K)
    (pR : TorsionPair R.toRing) (pS : TorsionPair S.toRing) :
    (∃ pMin : TorsionPair (AlgTensor K R S).toRing,
      pMin.T = TensorTorsMin pR pS ∧ pMin.F = TensorFreeMax pR pS ∧
      ∀ X Y, pR.T X → pS.T Y → pMin.T (ModTensor K X Y)) ∧
    (∃ pMax : TorsionPair (AlgTensor K R S).toRing,
      pMax.T = TensorTorsMax pR pS ∧ pMax.F = TensorFreeMin pR pS ∧
      ∀ X Y, pR.F X → pS.F Y → pMax.F (ModTensor K X Y)) ∧
    (∀ M, TensorTorsMin pR pS M → TensorTorsMax pR pS M) ∧
    (∀ M, TensorFreeMin pR pS M → TensorFreeMax pR pS M) := by
  rcases part3a_general_torsion (AlgTensor K R S).toRing (PureTensorClass K pR.T pS.T) with ⟨pMin, hMinT, hMinF⟩
  rcases part3a_general_torsion (AlgTensor K R S).toRing (TensorTorsMax pR pS) with ⟨pMax, hMaxT, hMaxF⟩
  have hMaxT_eq : pMax.T = TensorTorsMax pR pS := by
    rw [hMaxT]
    funext M
    apply propext
    constructor
    · intro hM Z hZ f
      have hZ_in : OrthRight (TensorTorsMax pR pS) Z := fun W hW g => hW Z hZ g
      exact hM Z hZ_in f
    · intro hM Z hZ f
      exact hZ M hM f
  have hFF_in_FMax : ∀ Z, PureTensorClass K pR.F pS.F Z → TensorFreeMax pR pS Z := by
    rintro Z ⟨X', Y', hX', hY', rfl⟩ W ⟨X, Y, hX, hY, rfl⟩ f
    exact pure_tensor_orth pR pS X X' Y Y' hX hY hX' hY' f
  have hTMin_sub_TMax : ∀ M, TensorTorsMin pR pS M → TensorTorsMax pR pS M := by
    intro M hM Z hZ f
    exact hM Z (hFF_in_FMax Z hZ) f
  have hFMin_sub_FMax : ∀ M, TensorFreeMin pR pS M → TensorFreeMax pR pS M := by
    rintro M hM Z ⟨X, Y, hX, hY, rfl⟩ f
    have hZ_TMin : TensorTorsMin pR pS (ModTensor K X Y) := fun W hW g =>
      hW (ModTensor K X Y) ⟨X, Y, hX, hY, rfl⟩ g
    exact hM (ModTensor K X Y) (hTMin_sub_TMax _ hZ_TMin) f
  refine ⟨⟨pMin, hMinT, hMinF, fun X Y hX hY => ?_⟩,
          ⟨pMax, hMaxT_eq, hMaxF, fun X Y hX hY => ?_⟩,
          hTMin_sub_TMax, hFMin_sub_FMax⟩
  · rw [hMinT]
    intro Z hZ f
    exact hZ (ModTensor K X Y) ⟨X, Y, hX, hY, rfl⟩ f
  · rw [hMaxF]
    intro W hW f
    exact hW (ModTensor K X Y) ⟨X, Y, hX, hY, rfl⟩ f

/-! ## Section 4: Conjunct 4 (Strict Non-Uniqueness on Deligne Tensor Product) -/

private def prodModLeft : Mod (ProdAlg F2Field).toRing where
  toAbGroup := F2Field.toAbGroup
  act := fun r x => Bool.and r.1 x
  act_add := fun ⟨r1, r2⟩ x y => by cases r1 <;> cases x <;> cases y <;> rfl
  add_act := fun ⟨r1, r2⟩ ⟨s1, s2⟩ x => by cases r1 <;> cases s1 <;> cases x <;> rfl
  mul_act := fun ⟨r1, r2⟩ ⟨s1, s2⟩ x => by cases r1 <;> cases s1 <;> cases x <;> rfl
  one_act := fun x => by cases x <;> rfl

private def prodModRight : Mod (ProdAlg F2Field).toRing where
  toAbGroup := F2Field.toAbGroup
  act := fun r x => Bool.and r.2 x
  act_add := fun ⟨r1, r2⟩ x y => by cases r2 <;> cases x <;> cases y <;> rfl
  add_act := fun ⟨r1, r2⟩ ⟨s1, s2⟩ x => by cases r2 <;> cases s2 <;> cases x <;> rfl
  mul_act := fun ⟨r1, r2⟩ ⟨s1, s2⟩ x => by cases r2 <;> cases s2 <;> cases x <;> rfl
  one_act := fun x => by cases x <;> rfl

private theorem part4_nonuniqueness :
    ∃ pSplit : TorsionPair (ProdAlg F2Field).toRing,
      pSplit.T = splitT ∧ pSplit.F = splitF ∧
      (∃ M, pSplit.T M ∧ ¬ IsZeroMod M) ∧
      (∃ N, pSplit.F N ∧ ¬ IsZeroMod N) ∧
      (∃ Z : Mod (AlgTensor F2Field (ProdAlg F2Field) (ProdAlg F2Field)).toRing,
        TensorTorsMax pSplit pSplit Z ∧
        TensorFreeMax pSplit pSplit Z ∧
        ¬ TensorTorsMin pSplit pSplit Z) := by
  let A := (ProdAlg F2Field).toRing
  let e1 : A.Carrier := (true, false)
  let e2 : A.Carrier := (false, true)
  have he12_sum : A.add e1 e2 = A.one := rfl
  have he12_mul : A.mul e1 e2 = A.zero := rfl
  have he21_mul : A.mul e2 e1 = A.zero := rfl
  have he1_idem : A.mul e1 e1 = e1 := rfl
  have he2_idem : A.mul e2 e2 = e2 := rfl
  have hT_e1 : ∀ (M : Mod A), splitT M → ∀ m, M.act e1 m = m := by
    intro M hM m
    have h1 := M.one_act m
    rw [← he12_sum, M.add_act, hM m, M.add_zero] at h1
    exact h1
  have hF_e2 : ∀ (M : Mod A), splitF M → ∀ m, M.act e2 m = m := by
    intro M hM m
    have h1 := M.one_act m
    rw [← he12_sum, M.add_act, hM m, M.zero_add] at h1
    exact h1
  have hSplit_ses : ∀ M : Mod A, ∃ (t f : Mod A) (i : ModHom t M) (p : ModHom M f),
      splitT t ∧ splitF f ∧ IsModShortExact i p := by
    intro M
    let tSub : SubMod M :=
      { mem := fun x => M.act e2 x = M.zero
        zero_mem := mod_act_zero M e2
        add_mem := fun hx hy => by rw [M.act_add, hx, hy, M.zero_add]
        neg_mem := fun hx => by rw [mod_act_neg, hx, ab_neg_zero M.toAbGroup]
        act_mem := fun r {x} hx => by
          have hcomm : A.mul e2 r = A.mul r e2 := by
            rcases r with ⟨r1, r2⟩; cases r1 <;> cases r2 <;> rfl
          rw [← M.mul_act, hcomm, M.mul_act, hx, mod_act_zero] }
    have hT : splitT (subModToMod tSub) := fun x => Subtype.ext x.2
    have hF : splitF (quotMod tSub) := fun y => by
      induction y using Quot.ind with | _ m =>
      change (quotModProj tSub).toFun (M.act e1 m) = (quotMod tSub).zero
      rw [quotMod_eq_zero_iff]
      change M.act e2 (M.act e1 m) = M.zero
      rw [← M.mul_act, he21_mul, mod_zero_act]
    exact ⟨subModToMod tSub, quotMod tSub, subModIncl tSub, quotModProj tSub,
      hT, hF, subMod_ses tSub⟩
  let pSplit : TorsionPair A :=
    { T := splitT
      F := splitF
      orth := fun X Y hX hY f => by
        apply modHom_ext; intro x
        rw [← hT_e1 X hX x, f.map_act]
        exact hY (f.toFun x)
      max_T := fun X hX => by
        rcases hSplit_ses X with ⟨t, f, i, p, ht, hf, hses⟩
        have hp0 : p = ModHom.zero X f := hX f hf p
        intro x
        have hpx : p.toFun x = f.zero := congrArg (fun g => g.toFun x) hp0
        rcases (hses.2.2 x).mp hpx with ⟨u, rfl⟩
        have hi := i.map_act (false, true) u
        rw [← hi, ht u, i.map_zero]
      max_F := fun Y hY => by
        rcases hSplit_ses Y with ⟨t, f, i, p, ht, hf, hses⟩
        have hi0 : i = ModHom.zero t Y := hY t ht i
        intro y
        have hpy : p.toFun (Y.act e1 y) = f.zero := by
          rw [p.map_act]; exact hf (p.toFun y)
        rcases (hses.2.2 (Y.act e1 y)).mp hpy with ⟨u, hu⟩
        rw [← hu]
        exact congrArg (fun g => g.toFun u) hi0
      ses := hSplit_ses }
  have hM1_T : pSplit.T prodModLeft := fun _ => rfl
  have hM1_nz : ¬ IsZeroMod prodModLeft := fun h => Bool.noConfusion (h true)
  have hM2_F : pSplit.F prodModRight := fun _ => rfl
  have hM2_nz : ¬ IsZeroMod prodModRight := fun h => Bool.noConfusion (h true)
  let Z := ModTensor F2Field prodModLeft prodModRight
  have hZ_e11_zero : ∀ z : Z.Carrier,
      Z.act (@kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e1 e1) z = Z.zero :=
    fun z => (kTensor_eq_of_pure
      (modTensorActPure prodModLeft prodModRight e1 e1)
      (ModHom.zero Z Z).toAbHom
      (fun m n => by
        change @kTensorPure F2Field prodModLeft.toKVec prodModRight.toKVec
          (prodModLeft.act e1 m) (prodModRight.act e1 n) = Z.zero
        have hn : prodModRight.act e1 n = prodModRight.zero := rfl
        rw [hn]
        exact kTensorPure_zero_right prodModLeft.toKVec prodModRight.toKVec _)).down z
  have hZ_e22_zero : ∀ z : Z.Carrier,
      Z.act (@kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e2 e2) z = Z.zero :=
    fun z => (kTensor_eq_of_pure
      (modTensorActPure prodModLeft prodModRight e2 e2)
      (ModHom.zero Z Z).toAbHom
      (fun m n => by
        change @kTensorPure F2Field prodModLeft.toKVec prodModRight.toKVec
          (prodModLeft.act e2 m) (prodModRight.act e2 n) = Z.zero
        have hm : prodModLeft.act e2 m = prodModLeft.zero := rfl
        rw [hm]
        exact kTensorPure_zero_left prodModLeft.toKVec prodModRight.toKVec _)).down z
  have hZ_e12_id : ∀ z : Z.Carrier,
      Z.act (@kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e1 e2) z = z :=
    fun z => (kTensor_eq_of_pure
      (modTensorActPure prodModLeft prodModRight e1 e2)
      (ModHom.id Z).toAbHom
      (fun m n => by
        change @kTensorPure F2Field prodModLeft.toKVec prodModRight.toKVec
          (prodModLeft.act e1 m) (prodModRight.act e2 n) =
          @kTensorPure F2Field prodModLeft.toKVec prodModRight.toKVec m n
        have hm : prodModLeft.act e1 m = m := by cases m <;> rfl
        have hn : prodModRight.act e2 n = n := by cases n <;> rfl
        rw [hm, hn])).down z
  have hZ_TMax : TensorTorsMax pSplit pSplit Z := by
    rintro W ⟨X, Y, hX, hY, rfl⟩ f
    have hW_e22_id : ∀ w : (ModTensor F2Field X Y).Carrier,
        (ModTensor F2Field X Y).act
          (@kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e2 e2) w = w :=
      fun w => (kTensor_eq_of_pure
        (modTensorActPure X Y e2 e2)
        (ModHom.id (ModTensor F2Field X Y)).toAbHom
        (fun x y => by
          change @kTensorPure F2Field X.toKVec Y.toKVec (X.act e2 x) (Y.act e2 y) =
            @kTensorPure F2Field X.toKVec Y.toKVec x y
          rw [hF_e2 X hX x, hF_e2 Y hY y])).down w
    apply modHom_ext; intro z
    rw [← hW_e22_id (f.toFun z)]
    have hf := f.map_act (@kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e2 e2) z
    rw [← hf, hZ_e22_zero z, f.map_zero]; rfl
  have hZ_FMax : TensorFreeMax pSplit pSplit Z := by
    rintro W ⟨X, Y, hX, hY, rfl⟩ f
    have hW_e11_id : ∀ w : (ModTensor F2Field X Y).Carrier,
        (ModTensor F2Field X Y).act
          (@kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e1 e1) w = w :=
      fun w => (kTensor_eq_of_pure
        (modTensorActPure X Y e1 e1)
        (ModHom.id (ModTensor F2Field X Y)).toAbHom
        (fun x y => by
          change @kTensorPure F2Field X.toKVec Y.toKVec (X.act e1 x) (Y.act e1 y) =
            @kTensorPure F2Field X.toKVec Y.toKVec x y
          rw [hT_e1 X hX x, hT_e1 Y hY y])).down w
    apply modHom_ext; intro w
    rw [← hW_e11_id w]
    have hf := f.map_act (@kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e1 e1) w
    rw [hf, hZ_e11_zero (f.toFun w)]; rfl
  have hZ_not_TMin : ¬ TensorTorsMin pSplit pSplit Z := by
    intro hTMin
    have hid0 : ModHom.id Z = ModHom.zero Z Z := hTMin Z hZ_FMax (ModHom.id Z)
    have hpure0 : @kTensorPure F2Field prodModLeft.toKVec prodModRight.toKVec true true = Z.zero :=
      congrArg (fun g => g.toFun (@kTensorPure F2Field prodModLeft.toKVec prodModRight.toKVec true true)) hid0
    let ev : AbHom (KTensorAb F2Field prodModLeft.toKVec prodModRight.toKVec) F2Field.toAbGroup :=
      kTensorLift (fun a b => Bool.and a b)
        (fun a₁ a₂ b => by cases a₁ <;> cases a₂ <;> cases b <;> rfl)
        (fun a b₁ b₂ => by cases a <;> cases b₁ <;> cases b₂ <;> rfl)
        (fun c a b => by cases c <;> cases a <;> cases b <;> rfl)
    have htf : ev.toFun (@kTensorPure F2Field prodModLeft.toKVec prodModRight.toKVec true true) =
        ev.toFun Z.zero := congrArg ev.toFun hpure0
    rw [ev.map_zero] at htf
    exact Bool.noConfusion htf
  exact ⟨pSplit, rfl, rfl, ⟨prodModLeft, hM1_T, hM1_nz⟩, ⟨prodModRight, hM2_F, hM2_nz⟩,
    ⟨Z, hZ_TMax, hZ_FMax, hZ_not_TMin⟩⟩

/-! ## Section 5: Conjunct 5a (HRS Tilted t-Structures on ℤ-Graded Chain Complexes) -/

private theorem zeroMod_in_T {A : Ring} (p : TorsionPair A) (M : Mod A) (hM : IsZeroMod M) : p.T M :=
  p.max_T M (fun Y _ f => modHom_ext fun x => by rw [hM x, f.map_zero]; rfl)

private theorem zeroMod_in_F {A : Ring} (p : TorsionPair A) (M : Mod A) (hM : IsZeroMod M) : p.F M :=
  p.max_F M (fun _ _ f => modHom_ext fun x => hM (f.toFun x))

private theorem mod_surj_T {A : Ring} (p : TorsionPair A) {M N : Mod A}
    (f : ModHom M N) (hsurj : ∀ y, ∃ x, f.toFun x = y) (hM : p.T M) : p.T N :=
  p.max_T N (fun Y hY h => by
    have hcomp : ModHom.comp h f = ModHom.zero M Y := p.orth M Y hM hY (ModHom.comp h f)
    apply modHom_ext; intro y
    rcases hsurj y with ⟨x, rfl⟩
    exact congrArg (fun k => k.toFun x) hcomp)

private theorem mod_inj_F {A : Ring} (p : TorsionPair A) {M N : Mod A}
    (g : ModHom N M) (hinj : ∀ x₁ x₂, g.toFun x₁ = g.toFun x₂ → x₁ = x₂) (hM : p.F M) : p.F N :=
  p.max_F N (fun X hX h => by
    have hcomp : ModHom.comp g h = ModHom.zero X M := p.orth X M hX hM (ModHom.comp g h)
    apply modHom_ext; intro x
    apply hinj
    change g.toFun (h.toFun x) = g.toFun N.zero
    rw [g.map_zero]
    exact congrArg (fun k => k.toFun x) hcomp)

private def zeroMod (A : Ring) : Mod A where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  act := fun _ _ => PUnit.unit
  act_add := fun _ _ _ => rfl
  add_act := fun _ _ _ => rfl
  mul_act := fun _ _ _ => rfl
  one_act := fun _ => rfl

private theorem zHomology_eq_zero_of_boundary {A : Ring} (C : ZChainCx A) (n : Int)
    (z : (ZCycles C n).Carrier) (w : (C.obj (n + 1)).Carrier)
    (hw : z.1 = Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n))
      ((C.d (n + 1)).toFun w)) :
    (Quot.mk (AbCong (ZCycles C n).toAbGroup (ZBoundaryRel C n)) z : (ZHomology C n).Carrier) =
      (ZHomology C n).zero := by
  apply Quot.sound; apply AbCong.rel
  refine ⟨w, ?_⟩
  change z.1 = (C.obj n).add (C.obj n).zero _
  rw [(C.obj n).zero_add]
  exact hw

private theorem zBoundary_of_zHomology_zero {A : Ring} (C : ZChainCx A) (n : Int)
    (z : (ZCycles C n).Carrier)
    (hz : (Quot.mk (AbCong (ZCycles C n).toAbGroup (ZBoundaryRel C n)) z : (ZHomology C n).Carrier) =
      (ZHomology C n).zero) :
    ∃ w : (C.obj (n + 1)).Carrier,
      z.1 = Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n))
        ((C.d (n + 1)).toFun w) := by
  let BSub : SubMod (ZCycles C n) :=
    { mem := fun u => ∃ w : (C.obj (n + 1)).Carrier,
        u.1 = Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n))
          ((C.d (n + 1)).toFun w)
      zero_mem := ⟨(C.obj (n + 1)).zero, by
        have h0 : ∀ (m : Int) (hm : m = n),
            (C.obj n).zero = Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) (C.obj m).zero := by
          intro m hm; subst hm; rfl
        rw [(C.d (n + 1)).map_zero]
        exact h0 (n + 1 - 1) (by omega)⟩
      add_mem := fun {u₁ u₂} ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ => ⟨(C.obj (n + 1)).add w₁ w₂, by
        have hadd : ∀ (m : Int) (hm : m = n) (a b : (C.obj m).Carrier),
            (C.obj n).add (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) a)
              (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) b) =
            Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) ((C.obj m).add a b) := by
          intro m hm a b; subst hm; rfl
        change (C.obj n).add u₁.1 u₂.1 = _
        rw [hw₁, hw₂, (C.d (n + 1)).map_add]
        exact hadd (n + 1 - 1) (by omega) _ _⟩
      neg_mem := fun {u} ⟨w, hw⟩ => ⟨(C.obj (n + 1)).neg w, by
        have hneg : ∀ (m : Int) (hm : m = n) (a : (C.obj m).Carrier),
            (C.obj n).neg (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) a) =
            Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) ((C.obj m).neg a) := by
          intro m hm a; subst hm; rfl
        change (C.obj n).neg u.1 = _
        rw [hw, (C.d (n + 1)).map_neg]
        exact hneg (n + 1 - 1) (by omega) _⟩
      act_mem := fun r {u} ⟨w, hw⟩ => ⟨(C.obj (n + 1)).act r w, by
        have hact : ∀ (m : Int) (hm : m = n) (a : (C.obj m).Carrier),
            (C.obj n).act r (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) a) =
            Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) ((C.obj m).act r a) := by
          intro m hm a; subst hm; rfl
        change (C.obj n).act r u.1 = _
        rw [hw, (C.d (n + 1)).map_act]
        exact hact (n + 1 - 1) (by omega) _⟩ }
  have hrel_to_sub : ∀ {u₁ u₂ : (ZCycles C n).Carrier},
      AbCong (ZCycles C n).toAbGroup (ZBoundaryRel C n) u₁ u₂ →
      AbCong (ZCycles C n).toAbGroup (subModQuotRel BSub) u₁ u₂ := by
    intro u₁ u₂ h
    induction h with
    | rel hrel =>
      rename_i a b
      rcases hrel with ⟨w, hw⟩
      apply AbCong.rel
      refine ⟨w, ?_⟩
      change (C.obj n).add a.1 ((C.obj n).neg b.1) = _
      rw [hw, (C.obj n).add_comm b.1, (C.obj n).add_assoc,
          ab_add_right_neg (C.obj n).toAbGroup, (C.obj n).add_zero]
    | refl x => exact AbCong.refl x
    | symm _ ih => exact AbCong.symm ih
    | trans _ _ ih1 ih2 => exact AbCong.trans ih1 ih2
    | add_congr _ _ ih1 ih2 => exact AbCong.add_congr ih1 ih2
    | neg_congr _ ih => exact AbCong.neg_congr ih
  let toQ : (ZHomology C n).Carrier → (quotMod BSub).Carrier :=
    Quot.lift (fun u => Quot.mk _ u) (fun _ _ hr => Quot.sound (hrel_to_sub hr))
  have hqz : (quotModProj BSub).toFun z = (quotMod BSub).zero := by
    change toQ (Quot.mk _ z) = toQ (ZHomology C n).zero
    exact congrArg toQ hz
  exact (quotMod_eq_zero_iff BSub z).mp hqz

private theorem zHomology_shiftZCx_zero {A : Ring} (C : ZChainCx A) (n : Int)
    (h : IsZeroMod (ZHomology C (n - 1))) : IsZeroMod (ZHomology (shiftZCx C) n) := by
  intro x
  induction x using Quot.ind with | _ z =>
  have hzC : (C.d (n - 1)).toFun z.1 = (C.obj (n - 1 - 1)).zero := by
    have hneg0 := z.2
    change (C.obj (n - 1 - 1)).neg ((C.d (n - 1)).toFun z.1) = (C.obj (n - 1 - 1)).zero at hneg0
    have h1 := congrArg (C.obj (n - 1 - 1)).neg hneg0
    rw [ab_neg_neg (C.obj (n - 1 - 1)).toAbGroup, ab_neg_zero (C.obj (n - 1 - 1)).toAbGroup] at h1
    exact h1
  let zC : (ZCycles C (n - 1)).Carrier := ⟨z.1, hzC⟩
  have hzeroC : (Quot.mk _ zC : (ZHomology C (n - 1)).Carrier) = (ZHomology C (n - 1)).zero :=
    h (Quot.mk _ zC)
  rcases zBoundary_of_zHomology_zero C (n - 1) zC hzeroC with ⟨w, hw⟩
  let w' : ((shiftZCx C).obj (n + 1)).Carrier :=
    Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n - 1 + 1 = n + 1 - 1))
      ((C.obj (n - 1 + 1)).neg w)
  apply zHomology_eq_zero_of_boundary (shiftZCx C) n z w'
  have hfinal : ∀ (a b : Int) (ha : a = n - 1 + 1) (hb : b = n - 1) (hc : a - 1 = b)
      (hd : n + 1 - 1 = n) (u : (C.obj (n - 1 + 1)).Carrier),
      Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n - 1 + 1 - 1 = n - 1))
        ((C.d (n - 1 + 1)).toFun u) =
      Eq.mp (congrArg (fun k => (C.obj (k - 1)).Carrier) hd)
        ((C.obj (n + 1 - 1 - 1)).neg
          ((C.d (n + 1 - 1)).toFun
            (Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n - 1 + 1 = n + 1 - 1))
              ((C.obj (n - 1 + 1)).neg u)))) := by
    intro a b ha hb hc hd u
    have hgen : ∀ (p q : Int) (hpq : p = q) (hp1 : p - 1 = q - 1) (v : (C.obj p).Carrier),
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) hp1) ((C.d p).toFun v) =
        (C.obj (q - 1)).neg ((C.d q).toFun
          (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hpq) ((C.obj p).neg v))) := by
      intro p q hpq hp1 v; subst hpq
      change (C.d p).toFun v = (C.obj (p - 1)).neg ((C.d p).toFun ((C.obj p).neg v))
      rw [(C.d p).map_neg, ab_neg_neg (C.obj (p - 1)).toAbGroup]
    have h1 := hgen (n - 1 + 1) (n + 1 - 1) (by omega) (by omega) u
    have htr2 : ∀ (p q : Int) (hpq : p = q) (v : (C.obj (p - 1)).Carrier),
        Eq.mp (congrArg (fun k => (C.obj (k - 1)).Carrier) hpq) v =
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : p - 1 = q - 1)) v := by
      intro p q hpq v; subst hpq; rfl
    rw [htr2 (n + 1 - 1) n hd, ← h1]
    have htr_comp : ∀ (p q r : Int) (h1 : p = q) (h2 : q = r) (v : (C.obj p).Carrier),
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) h2)
          (Eq.mp (congrArg (fun k => (C.obj k).Carrier) h1) v) =
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) (h1.trans h2)) v := by
      intro p q r h1 h2 v; subst h1; subst h2; rfl
    exact (htr_comp (n - 1 + 1 - 1) (n + 1 - 1 - 1) (n - 1) (by omega) (by omega) _).symm
  exact hw.trans (hfinal (n + 1 - 1) (n - 1) (by omega) rfl (by omega) (by omega) w)

private theorem zHomology_shiftInvZCx_zero {A : Ring} (C : ZChainCx A) (n : Int)
    (h : IsZeroMod (ZHomology C (n + 1))) : IsZeroMod (ZHomology (shiftInvZCx C) n) := by
  intro x
  induction x using Quot.ind with | _ z =>
  have hzC : (C.d (n + 1)).toFun z.1 = (C.obj (n + 1 - 1)).zero := by
    have h0 := z.2
    change (modCastHom C.obj (by omega : n + 1 - 1 = n - 1 + 1)).toFun
      ((C.obj (n + 1 - 1)).neg ((C.d (n + 1)).toFun z.1)) = (C.obj (n - 1 + 1)).zero at h0
    have hcast_inj : ∀ (p q : Int) (hpq : p = q) (u : (C.obj p).Carrier),
        (modCastHom C.obj hpq).toFun u = (C.obj q).zero → u = (C.obj p).zero := by
      intro p q hpq u hu; subst hpq; exact hu
    have hneg0 := hcast_inj (n + 1 - 1) (n - 1 + 1) (by omega) _ h0
    have h1 := congrArg (C.obj (n + 1 - 1)).neg hneg0
    rw [ab_neg_neg (C.obj (n + 1 - 1)).toAbGroup, ab_neg_zero (C.obj (n + 1 - 1)).toAbGroup] at h1
    exact h1
  let zC : (ZCycles C (n + 1)).Carrier := ⟨z.1, hzC⟩
  have hzeroC : (Quot.mk _ zC : (ZHomology C (n + 1)).Carrier) = (ZHomology C (n + 1)).zero :=
    h (Quot.mk _ zC)
  rcases zBoundary_of_zHomology_zero C (n + 1) zC hzeroC with ⟨w, hw⟩
  let w' : ((shiftInvZCx C).obj (n + 1)).Carrier := (C.obj (n + 1 + 1)).neg w
  apply zHomology_eq_zero_of_boundary (shiftInvZCx C) n z w'
  have hfinal : ∀ (u : (C.obj (n + 1 + 1)).Carrier),
      Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 + 1 - 1 = n + 1))
        ((C.d (n + 1 + 1)).toFun u) =
      Eq.mp (congrArg (fun k => (C.obj (k + 1)).Carrier) (by omega : n + 1 - 1 = n))
        ((modCastHom C.obj (by omega : n + 1 + 1 - 1 = n + 1 - 1 + 1)).toFun
          ((C.obj (n + 1 + 1 - 1)).neg ((C.d (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg u)))) := by
    intro u
    rw [(C.d (n + 1 + 1)).map_neg, ab_neg_neg (C.obj (n + 1 + 1 - 1)).toAbGroup]
    have htr : ∀ (a b c : Int) (hab : a = b + 1) (hbc : b = c) (v : (C.obj a).Carrier),
        Eq.mp (congrArg (fun k => (C.obj (k + 1)).Carrier) hbc)
          ((modCastHom C.obj hab).toFun v) =
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : a = c + 1)) v := by
      intro a b c hab hbc v; subst hbc; subst hab; rfl
    exact (htr (n + 1 + 1 - 1) (n + 1 - 1) n (by omega) (by omega) _).symm
  exact hw.trans (hfinal w)

private theorem part5a_hrs_tilt (A : Ring) (p : TorsionPair A) :
    (∀ C, HRSTiltGe0 p C → HRSTiltGe0 p (shiftZCx C)) ∧
    (∀ C, HRSTiltLeNeg1 p C → HRSTiltLeNeg1 p (shiftInvZCx C)) ∧
    (∀ C, ∃ (C₁ C₂ : ZChainCx A) (i : ZChainHom C₁ C) (q : ZChainHom C C₂),
      HRSTiltGe0 p C₁ ∧ HRSTiltLeNeg1 p C₂ ∧ IsZChainShortExact i q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C ⟨hconn, _⟩
    refine ⟨fun n hn => zHomology_shiftZCx_zero C n (hconn (n - 1) (by omega)), ?_⟩
    exact zeroMod_in_T p (ZHomology (shiftZCx C) 0)
      (zHomology_shiftZCx_zero C 0 (hconn (0 - 1) (by omega)))
  · intro C ⟨hcoconn, _⟩
    refine ⟨fun n hn => zHomology_shiftInvZCx_zero C n (hcoconn (n + 1) (by omega)), ?_⟩
    exact zeroMod_in_F p (ZHomology (shiftInvZCx C) 0)
      (zHomology_shiftInvZCx_zero C 0 (hcoconn (0 + 1) (by omega)))
  · intro C
    rcases p.ses (ZHomology C 0) with ⟨T0, F0, i0, q0, hT0, hF0, hses0⟩
    let S0 : SubMod (C.obj 0) :=
      { mem := fun x => ∃ hz : (C.d 0).toFun x = (C.obj (0 - 1)).zero,
          q0.toFun (Quot.mk _ ⟨x, hz⟩) = F0.zero
        zero_mem := ⟨(C.d 0).map_zero, q0.map_zero⟩
        add_mem := fun {x y} ⟨hx, hqx⟩ ⟨hy, hqy⟩ =>
          ⟨by rw [(C.d 0).map_add, hx, hy, (C.obj (0 - 1)).zero_add], by
            exact (q0.map_add (Quot.mk _ ⟨x, hx⟩) (Quot.mk _ ⟨y, hy⟩)).trans (by rw [hqx, hqy, F0.zero_add])⟩
        neg_mem := fun {x} ⟨hx, hqx⟩ =>
          ⟨by rw [(C.d 0).map_neg, hx, ab_neg_zero (C.obj (0 - 1)).toAbGroup], by
            exact (q0.map_neg (Quot.mk _ ⟨x, hx⟩)).trans (by rw [hqx, ab_neg_zero F0.toAbGroup])⟩
        act_mem := fun r {x} ⟨hx, hqx⟩ =>
          ⟨by rw [(C.d 0).map_act, hx, mod_act_zero], by
            exact (q0.map_act r (Quot.mk _ ⟨x, hx⟩)).trans (by rw [hqx, mod_act_zero])⟩ }
    have hd1_mem : ∀ w : (C.obj 1).Carrier, S0.mem ((C.d 1).toFun w) := by
      intro w
      have hcy : (C.d 0).toFun ((C.d 1).toFun w) = (C.obj (0 - 1)).zero := C.d_sq 1 w
      refine ⟨hcy, ?_⟩
      have hbd : (Quot.mk (AbCong (ZCycles C 0).toAbGroup (ZBoundaryRel C 0))
          ⟨(C.d 1).toFun w, hcy⟩ : (ZHomology C 0).Carrier) = (ZHomology C 0).zero :=
        zHomology_eq_zero_of_boundary C 0 ⟨(C.d 1).toFun w, hcy⟩ w rfl
      rw [hbd, q0.map_zero]
    let C1Obj : Int → Mod A := fun n =>
      if 0 < n then C.obj n else if n = 0 then subModToMod S0 else zeroMod A
    let C2Obj : Int → Mod A := fun n =>
      if 0 < n then zeroMod A else if n = 0 then quotMod S0 else C.obj n
    have hC1_pos : ∀ n, 0 < n → C1Obj n = C.obj n := fun n hn => by simp [C1Obj, hn]
    have hC1_zero : C1Obj 0 = subModToMod S0 := rfl
    have hC1_neg : ∀ n, n < 0 → C1Obj n = zeroMod A := fun n hn => by
      have h1 : ¬ (0 < n) := by omega
      have h2 : n ≠ 0 := by omega
      simp [C1Obj, h1, h2]
    have hC2_pos : ∀ n, 0 < n → C2Obj n = zeroMod A := fun n hn => by simp [C2Obj, hn]
    have hC2_zero : C2Obj 0 = quotMod S0 := rfl
    have hC2_neg : ∀ n, n < 0 → C2Obj n = C.obj n := fun n hn => by
      have h1 : ¬ (0 < n) := by omega
      have h2 : n ≠ 0 := by omega
      simp [C2Obj, h1, h2]
    let castM : ∀ {M N : Mod A}, M = N → ModHom M N := fun h => h ▸ ModHom.id _
    let d1Fun : ∀ n : Int, ModHom (C1Obj n) (C1Obj (n - 1)) := fun n =>
      if hgt1 : 1 < n then
        ModHom.comp (castM (hC1_pos (n - 1) (by omega)).symm)
          (ModHom.comp (C.d n) (castM (hC1_pos n (by omega))))
      else if heq1 : n = 1 then
        let d1S : ModHom (C.obj 1) (subModToMod S0) :=
          { toFun := fun w => ⟨(C.d 1).toFun w, hd1_mem w⟩
            map_zero := Subtype.ext (C.d 1).map_zero
            map_add := fun a b => Subtype.ext ((C.d 1).map_add a b)
            map_neg := fun a => Subtype.ext ((C.d 1).map_neg a)
            map_act := fun r a => Subtype.ext ((C.d 1).map_act r a) }
        ModHom.comp (castM (by subst heq1; exact hC1_zero.symm))
          (ModHom.comp d1S (castM (by subst heq1; exact hC1_pos 1 (by omega))))
      else
        ModHom.zero (C1Obj n) (C1Obj (n - 1))
    let C1 : ZChainCx A :=
      { obj := C1Obj
        d := d1Fun
        d_sq := fun n x => by
          by_cases hgt2 : 2 < n
          · have h1 : 1 < n := by omega
            have h2 : 1 < n - 1 := by omega
            dsimp only [d1Fun]
            rw [dif_pos h1, dif_pos h2]
            have hcomp : ∀ (M1 M2 M3 M4 M5 M6 : Mod A)
                (e1 : M1 = M2) (e2 : M3 = M4) (e3 : M5 = M6)
                (f1 : ModHom M2 M3) (f2 : ModHom M4 M5) (u : M1.Carrier),
                (forall v : M2.Carrier, f2.toFun ((castM e2).toFun (f1.toFun v)) = M5.zero) →
                (castM e3).toFun (f2.toFun ((castM e2).toFun (f1.toFun ((castM e1).toFun u)))) = M6.zero := by
              intro M1 M2 M3 M4 M5 M6 e1 e2 e3 f1 f2 u h0
              subst e1; subst e2; subst e3
              exact h0 u
            have hcancel : ∀ {M N : Mod A} (e : M = N) (u : N.Carrier),
                (castM e).toFun ((castM e.symm).toFun u) = u := by
              intro M N e u; subst e; rfl
            change (castM _).toFun ((C.d (n - 1)).toFun ((castM _).toFun ((castM _).toFun ((C.d n).toFun ((castM _).toFun x))))) = _
            rw [hcancel, C.d_sq n]
            exact (castM _).map_zero
          · by_cases heq2 : n = 2
            · subst heq2
              dsimp only [d1Fun]
              have h1 : (1 : Int) < 2 := by omega
              have h2 : ¬ ((1 : Int) < 2 - 1) := by omega
              have h3 : (2 : Int) - 1 = 1 := by omega
              rw [dif_pos h1, dif_neg h2, dif_pos h3]
              have hcancel : ∀ {M N : Mod A} (e : M = N) (u : N.Carrier),
                  (castM e).toFun ((castM e.symm).toFun u) = u := by
                intro M N e u; subst e; rfl
              have harg : (castM (hC1_pos 1 (by omega))).toFun ((castM (hC1_pos 1 (by omega)).symm).toFun
                  ((C.d 2).toFun ((castM (hC1_pos 2 (by omega))).toFun x))) =
                  (C.d 2).toFun ((castM (hC1_pos 2 (by omega))).toFun x) := hcancel (hC1_pos 1 (by omega)) _
              have hsub0 : (⟨(C.d 1).toFun ((castM (hC1_pos 1 (by omega))).toFun ((castM (hC1_pos 1 (by omega)).symm).toFun
                  ((C.d 2).toFun ((castM (hC1_pos 2 (by omega))).toFun x)))), hd1_mem _⟩ :
                  (subModToMod S0).Carrier) = (subModToMod S0).zero :=
                Subtype.ext (by rw [harg]; exact C.d_sq 2 _)
              change (castM hC1_zero.symm).toFun ⟨(C.d 1).toFun ((castM (hC1_pos 1 (by omega))).toFun ((castM (hC1_pos 1 (by omega)).symm).toFun
                ((C.d 2).toFun ((castM (hC1_pos 2 (by omega))).toFun x)))), hd1_mem _⟩ = _
              rw [hsub0]
              exact (castM hC1_zero.symm).map_zero
            · have hnot1 : ¬ (1 < n - 1) := by omega
              have hne1 : n - 1 ≠ 1 := by omega
              dsimp only [d1Fun]
              rw [dif_neg hnot1, dif_neg hne1]
              rfl }
    let d2Fun : ∀ n : Int, ModHom (C2Obj n) (C2Obj (n - 1)) := fun n =>
      if hneg : n < 0 then
        ModHom.comp (castM (hC2_neg (n - 1) (by omega)).symm)
          (ModHom.comp (C.d n) (castM (hC2_neg n hneg)))
      else if heq0 : n = 0 then
        let d0Q : ModHom (quotMod S0) (C.obj (0 - 1)) :=
          { toAbHom := abQuotLift (C.d 0).toAbHom (fun x y hxy => by
              rcases hxy with ⟨hcy, _⟩
              rw [(C.d 0).map_add, (C.d 0).map_neg] at hcy
              exact ab_eq_of_sub_zero (C.obj (0 - 1)).toAbGroup hcy)
            map_act := fun r u => by
              induction u using Quot.ind with | _ m =>
              exact (C.d 0).map_act r m }
        ModHom.comp (castM (by subst heq0; exact (hC2_neg (0 - 1) (by omega)).symm))
          (ModHom.comp d0Q (castM (by subst heq0; exact hC2_zero)))
      else
        ModHom.zero (C2Obj n) (C2Obj (n - 1))
    let C2 : ZChainCx A :=
      { obj := C2Obj
        d := d2Fun
        d_sq := fun n x => by
          by_cases hneg : n < 0
          · have hneg1 : n - 1 < 0 := by omega
            dsimp only [d2Fun]
            rw [dif_pos hneg, dif_pos hneg1]
            have hcancel : ∀ {M N : Mod A} (e : M = N) (u : N.Carrier),
                (castM e).toFun ((castM e.symm).toFun u) = u := by
              intro M N e u; subst e; rfl
            change (castM _).toFun ((C.d (n - 1)).toFun ((castM _).toFun ((castM _).toFun ((C.d n).toFun ((castM _).toFun x))))) = _
            rw [hcancel, C.d_sq n]
            exact (castM _).map_zero
          · by_cases heq0 : n = 0
            · subst heq0
              have hneg1 : (0 : Int) - 1 < 0 := by omega
              dsimp only [d2Fun]
              rw [dif_neg hneg, dif_pos rfl, dif_pos hneg1]
              have hcancel : ∀ {M N : Mod A} (e : M = N) (u : N.Carrier),
                  (castM e).toFun ((castM e.symm).toFun u) = u := by
                intro M N e u; subst e; rfl
              have hd0_well : ∀ a b : (C.obj 0).Carrier, subModQuotRel S0 a b → (C.d 0).toFun a = (C.d 0).toFun b := by
                intro a b hab
                rcases hab with ⟨hcy, _⟩
                rw [(C.d 0).map_add, (C.d 0).map_neg] at hcy
                exact ab_eq_of_sub_zero (C.obj (0 - 1)).toAbGroup hcy
              change (castM (hC2_neg (0 - 1 - 1) (by omega)).symm).toFun
                ((C.d (0 - 1)).toFun ((castM (hC2_neg (0 - 1) hneg1)).toFun ((castM (hC2_neg (0 - 1) hneg1).symm).toFun
                  ((abQuotLift (C.d 0).toAbHom hd0_well).toFun ((castM hC2_zero).toFun x))))) = _
              rw [hcancel (hC2_neg (0 - 1) hneg1)]
              have hq0 : ∀ v : (quotMod S0).Carrier,
                  (C.d (0 - 1)).toFun ((abQuotLift (C.d 0).toAbHom hd0_well).toFun v) = (C.obj (0 - 1 - 1)).zero := by
                intro v
                induction v using Quot.ind with | _ m =>
                exact C.d_sq 0 m
              rw [hq0, (castM (hC2_neg (0 - 1 - 1) (by omega)).symm).map_zero]
            · have hpos : 0 < n := by omega
              dsimp only [d2Fun]
              rw [dif_neg hneg, dif_neg heq0]
              exact (d2Fun (n - 1)).map_zero }
    let iApp : ∀ n : Int, ModHom (C1.obj n) (C.obj n) := fun n =>
      if hpos : 0 < n then castM (hC1_pos n hpos)
      else if h0 : n = 0 then
        ModHom.comp (castM (by subst h0; rfl)) (ModHom.comp (subModIncl S0) (castM (by subst h0; exact hC1_zero)))
      else ModHom.zero (C1.obj n) (C.obj n)
    let qApp : ∀ n : Int, ModHom (C.obj n) (C2.obj n) := fun n =>
      if hpos : 0 < n then ModHom.zero (C.obj n) (C2.obj n)
      else if h0 : n = 0 then
        ModHom.comp (castM (by subst h0; exact hC2_zero.symm)) (ModHom.comp (quotModProj S0) (castM (by subst h0; rfl)))
      else castM (hC2_neg n (by omega)).symm
    have hcancel : ∀ {M N : Mod A} (e : M = N) (u : N.Carrier),
        (castM e).toFun ((castM e.symm).toFun u) = u := by
      intro M N e u; subst e; rfl
    let iHom : ZChainHom C1 C :=
      { app := iApp
        comm := fun n x => by
          by_cases hgt1 : 1 < n
          · have hpos : 0 < n := by omega
            have hpos1 : 0 < n - 1 := by omega
            dsimp only [iApp, C1, d1Fun]
            rw [dif_pos hpos1, dif_pos hgt1, dif_pos hpos]
            exact hcancel (hC1_pos (n - 1) hpos1) _
          · by_cases heq1 : n = 1
            · subst heq1
              have hpos : (0 : Int) < 1 := by omega
              have hnotpos : ¬ ((0 : Int) < 1 - 1) := by omega
              have h0 : (1 : Int) - 1 = 0 := by omega
              dsimp only [iApp, C1, d1Fun]
              rw [dif_neg hnotpos, dif_pos h0, dif_neg hgt1, dif_pos rfl, dif_pos hpos]
              have htr : ∀ {M N : Mod A} (e : M = N) (u : N.Carrier),
                  (castM e).toFun ((castM e.symm).toFun u) = u := by intro _ _ e u; subst e; rfl
              change (subModIncl S0).toFun ((castM hC1_zero).toFun ((castM hC1_zero.symm).toFun _)) = _
              rw [htr hC1_zero]; rfl
            · by_cases heq0 : n = 0
              · subst heq0
                have hnotpos : ¬ ((0 : Int) < 0) := by omega
                have hnotpos1 : ¬ ((0 : Int) < 0 - 1) := by omega
                have hne01 : (0 : Int) - 1 ≠ 0 := by omega
                dsimp only [iApp, C1, d1Fun]
                rw [dif_neg hnotpos1, dif_neg hne01, dif_neg hgt1, dif_neg heq1, dif_neg hnotpos, dif_pos rfl]
                exact ((castM hC1_zero).toFun x).2.1.symm
              · have hneg : n < 0 := by omega
                have hnotpos : ¬ (0 < n) := by omega
                have hnotpos1 : ¬ (0 < n - 1) := by omega
                have hne01 : n - 1 ≠ 0 := by omega
                dsimp only [iApp, C1, d1Fun]
                rw [dif_neg hnotpos1, dif_neg hne01, dif_neg hnotpos, dif_neg heq0]
                exact (C.d n).map_zero.symm }
    let qHom : ZChainHom C C2 :=
      { app := qApp
        comm := fun n x => by
          by_cases hgt1 : 1 < n
          · have hpos : 0 < n := by omega
            have hpos1 : 0 < n - 1 := by omega
            dsimp only [qApp, C2, d2Fun]
            rw [dif_pos hpos1, dif_pos hpos, dif_neg (by omega), dif_neg (by omega)]
            rfl
          · by_cases heq1 : n = 1
            · subst heq1
              have hnp1 : ¬ ((0 : Int) < 1 - 1) := by omega
              have heq10 : (1 : Int) - 1 = 0 := by omega
              have hp1 : (0 : Int) < 1 := by omega
              have hnn1 : ¬ ((1 : Int) < 0) := by omega
              have hne10 : (1 : Int) ≠ 0 := by omega
              dsimp only [qApp, C2, d2Fun]
              rw [dif_neg hnp1, dif_pos heq10, dif_pos hp1, dif_neg hnn1, dif_neg hne10]
              change (castM hC2_zero.symm).toFun ((quotModProj S0).toFun ((C.d 1).toFun x)) = (C2Obj 0).zero
              rw [(quotMod_eq_zero_iff S0 _).mpr (hd1_mem x)]
              exact (castM hC2_zero.symm).map_zero
            · by_cases heq0 : n = 0
              · subst heq0
                dsimp only [qApp, C2, d2Fun]
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl,
                    dif_neg (by omega), dif_pos rfl]
                change (castM (hC2_neg (0 - 1) (by omega)).symm).toFun ((C.d 0).toFun x) =
                  (castM (hC2_neg (0 - 1) (by omega)).symm).toFun
                    ((abQuotLift (C.d 0).toAbHom (fun a b hab => by rcases hab with ⟨hcy, _⟩; rw [(C.d 0).map_add, (C.d 0).map_neg] at hcy; exact ab_eq_of_sub_zero (C.obj (0 - 1)).toAbGroup hcy)).toFun ((castM hC2_zero).toFun ((castM hC2_zero.symm).toFun (Quot.mk _ x))))
                rfl
              · have hneg : n < 0 := by omega
                have hnp1 : ¬ (0 < n - 1) := by omega
                have hne1 : n - 1 ≠ 0 := by omega
                have hnp : ¬ (0 < n) := by omega
                dsimp only [qApp, C2, d2Fun]
                rw [dif_neg hnp1, dif_neg hne1, dif_neg hnp, dif_neg heq0, dif_pos hneg]
                change (castM (hC2_neg (n - 1) (by omega)).symm).toFun ((C.d n).toFun x) =
                  (castM (hC2_neg (n - 1) (by omega)).symm).toFun
                    ((C.d n).toFun ((castM (hC2_neg n hneg)).toFun ((castM (hC2_neg n hneg).symm).toFun x)))
                rw [hcancel (hC2_neg n hneg)] }
    have hses_cx : IsZChainShortExact iHom qHom := by
      intro n
      by_cases hpos : 0 < n
      · dsimp only [iHom, qHom, iApp, qApp]
        rw [dif_pos hpos, dif_pos hpos]
        have hzero2 : IsZeroMod (C2.obj n) := by
          change IsZeroMod (C2Obj n); rw [hC2_pos n hpos]; intro u; cases u; rfl
        have hcast_inj : ∀ {M N : Mod A} (e : M = N) (a b : M.Carrier),
            (castM e).toFun a = (castM e).toFun b → a = b := by
          intro _ _ e a b hab; subst e; exact hab
        have hcast_surj : ∀ {M N : Mod A} (e : M = N) (y : N.Carrier),
            ∃ x : M.Carrier, (castM e).toFun x = y := by
          intro _ _ e y; subst e; exact ⟨y, rfl⟩
        refine ⟨hcast_inj _, fun y => ⟨(C.obj n).zero, (hzero2 y).symm⟩, fun m => ?_⟩
        constructor
        · intro _; exact hcast_surj _ m
        · intro _; rfl
      · by_cases heq0 : n = 0
        · subst heq0
          dsimp only [iHom, qHom, iApp, qApp]
          rw [dif_neg hpos, dif_pos rfl]
          exact subMod_ses S0
        · have hneg : n < 0 := by omega
          dsimp only [iHom, qHom, iApp, qApp]
          rw [dif_neg hpos, dif_neg heq0, dif_neg hpos, dif_neg heq0]
          have hzero1 : IsZeroMod (C1.obj n) := by
            change IsZeroMod (C1Obj n); rw [hC1_neg n hneg]; intro u; cases u; rfl
          have hcast_inj : ∀ {M N : Mod A} (e : M = N) (a b : M.Carrier),
              (castM e).toFun a = (castM e).toFun b → a = b := by
            intro _ _ e a b hab; subst e; exact hab
          have hcast_surj : ∀ {M N : Mod A} (e : M = N) (y : N.Carrier),
              ∃ x : M.Carrier, (castM e).toFun x = y := by
            intro _ _ e y; subst e; exact ⟨y, rfl⟩
          refine ⟨fun a b _ => (hzero1 a).trans (hzero1 b).symm, hcast_surj (hC2_neg n hneg).symm, fun m => ?_⟩
          constructor
          · intro hm
            have hm0 : m = (C.obj n).zero :=
              hcast_inj (hC2_neg n hneg).symm m (C.obj n).zero (hm.trans (castM _).map_zero.symm)
            exact ⟨(C1.obj n).zero, hm0.symm⟩
          · rintro ⟨_, rfl⟩; exact (castM _).map_zero
    have hC1_ge0 : HRSTiltGe0 p C1 := by
      refine ⟨fun n hn => ?_, ?_⟩
      · intro x
        induction x using Quot.ind with | _ z =>
        have hzero : IsZeroMod (C1.obj n) := by
          change IsZeroMod (C1Obj n); rw [hC1_neg n hn]; intro u; cases u; rfl
        have hz0 : z = (ZCycles C1 n).zero := Subtype.ext (hzero z.1)
        rw [hz0]; rfl
      · -- Surjection from T0 onto ZHomology C1 0
        have hlift : ∀ t : T0.Carrier, ∃ u : (ZCycles C1 0).Carrier,
            (Quot.mk _ ⟨u.1.1, u.1.2.1⟩ : (ZHomology C 0).Carrier) = i0.toFun t := by
          intro t
          have hsurj_q : ∀ h : (ZHomology C 0).Carrier, ∃ z : (ZCycles C 0).Carrier, Quot.mk _ z = h := by
            intro h; induction h using Quot.ind with | _ z => exact ⟨z, rfl⟩
          rcases hsurj_q (i0.toFun t) with ⟨z, hz⟩
          have hqz : q0.toFun (Quot.mk _ z) = F0.zero := by
            rw [hz]; exact (hses0.2.2 (i0.toFun t)).mpr ⟨t, rfl⟩
          refine ⟨⟨⟨z.1, z.2, hqz⟩, rfl⟩, hz⟩
        have hwell : ∀ (u₁ u₂ : (ZCycles C1 0).Carrier),
            (Quot.mk _ ⟨u₁.1.1, u₁.1.2.1⟩ : (ZHomology C 0).Carrier) =
            (Quot.mk _ ⟨u₂.1.1, u₂.1.2.1⟩ : (ZHomology C 0).Carrier) →
            (Quot.mk _ u₁ : (ZHomology C1 0).Carrier) = (Quot.mk _ u₂ : (ZHomology C1 0).Carrier) := by
          intro u₁ u₂ heq
          have hdiff0 : (Quot.mk _ ((ZCycles C 0).add ⟨u₁.1.1, u₁.1.2.1⟩ ((ZCycles C 0).neg ⟨u₂.1.1, u₂.1.2.1⟩)) :
              (ZHomology C 0).Carrier) = (ZHomology C 0).zero := by
            change (ZHomology C 0).add (Quot.mk _ ⟨u₁.1.1, u₁.1.2.1⟩) ((ZHomology C 0).neg (Quot.mk _ ⟨u₂.1.1, u₂.1.2.1⟩)) = _
            rw [heq]; exact ab_add_right_neg (ZHomology C 0).toAbGroup _
          rcases zBoundary_of_zHomology_zero C 0 _ hdiff0 with ⟨w, hw⟩
          apply Quot.sound; apply AbCong.rel
          refine ⟨(castM (hC1_pos 1 (by omega)).symm).toFun w, ?_⟩
          apply Subtype.ext
          change u₁.1.1 = (C.obj 0).add u₂.1.1
            ((C.d 1).toFun ((castM (hC1_pos 1 (by omega))).toFun ((castM (hC1_pos 1 (by omega)).symm).toFun w)))
          rw [hcancel (hC1_pos 1 (by omega)) w]
          change (C.obj 0).add u₁.1.1 ((C.obj 0).neg u₂.1.1) = (C.d 1).toFun w at hw
          have h1 := congrArg (fun q => (C.obj 0).add q u₂.1.1) hw
          rw [(C.obj 0).add_assoc, (C.obj 0).add_left_neg, (C.obj 0).add_zero, (C.obj 0).add_comm] at h1
          exact h1
        let fT : ModHom T0 (ZHomology C1 0) :=
          { toFun := fun t => Quot.mk _ (Classical.choose (hlift t))
            map_zero := by
              apply hwell _ (ZCycles C1 0).zero
              rw [Classical.choose_spec (hlift T0.zero), i0.map_zero]; rfl
            map_add := fun a b => by
              change Quot.mk _ _ = Quot.mk _ ((ZCycles C1 0).add _ _)
              apply hwell
              rw [Classical.choose_spec (hlift (T0.add a b)), i0.map_add]
              exact (congrArg (fun x => (ZHomology C 0).add x (i0.toFun b))
                (Classical.choose_spec (hlift a)).symm).trans
                (congrArg ((ZHomology C 0).add _) (Classical.choose_spec (hlift b)).symm)
            map_neg := fun a => by
              change Quot.mk _ _ = Quot.mk _ ((ZCycles C1 0).neg _)
              apply hwell
              rw [Classical.choose_spec (hlift (T0.neg a)), i0.map_neg]
              exact congrArg (ZHomology C 0).neg (Classical.choose_spec (hlift a)).symm
            map_act := fun r a => by
              change Quot.mk _ _ = Quot.mk _ ((ZCycles C1 0).act r _)
              apply hwell
              rw [Classical.choose_spec (hlift (T0.act r a)), i0.map_act]
              exact congrArg ((ZHomology C 0).act r) (Classical.choose_spec (hlift a)).symm }
        apply mod_surj_T p fT _ hT0
        intro y
        induction y using Quot.ind with | _ u =>
        rcases (hses0.2.2 (Quot.mk _ ⟨u.1.1, u.1.2.1⟩)).mp u.1.2.2 with ⟨t, ht⟩
        refine ⟨t, hwell (Classical.choose (hlift t)) u ((Classical.choose_spec (hlift t)).trans ht)⟩
    have hC2_leNeg1 : HRSTiltLeNeg1 p C2 := by
      refine ⟨fun n hn => ?_, ?_⟩
      · intro x
        induction x using Quot.ind with | _ z =>
        have hzero : IsZeroMod (C2.obj n) := by
          change IsZeroMod (C2Obj n); rw [hC2_pos n hn]; intro u; cases u; rfl
        have hz0 : z = (ZCycles C2 n).zero := Subtype.ext (hzero z.1)
        rw [hz0]; rfl
      · -- Injection from ZHomology C2 0 into F0
        have hcy_of_quot : ∀ u : (ZCycles C2 0).Carrier, ∀ m : (C.obj 0).Carrier,
            (quotModProj S0).toFun m = u.1 → (C.d 0).toFun m = (C.obj (0 - 1)).zero := by
          intro u m hm
          have hd0 := u.2
          change (castM (hC2_neg (0 - 1) (by omega)).symm).toFun ((abQuotLift (C.d 0).toAbHom (fun a b hab => by rcases hab with ⟨hcy, _⟩; rw [(C.d 0).map_add, (C.d 0).map_neg] at hcy; exact ab_eq_of_sub_zero (C.obj (0 - 1)).toAbGroup hcy)).toFun u.1) =
            (C2.obj (0 - 1)).zero at hd0
          rw [← hm] at hd0
          change (castM (hC2_neg (0 - 1) (by omega)).symm).toFun ((C.d 0).toFun m) = (C2Obj (0 - 1)).zero at hd0
          have hinj : ∀ {M N : Mod A} (e : M = N) (a : M.Carrier),
              (castM e).toFun a = N.zero → a = M.zero := by intro _ _ e a ha; subst e; exact ha
          exact hinj (hC2_neg (0 - 1) (by omega)).symm _ hd0
        let _ : ∀ m : (C.obj 0).Carrier, Decidable ((C.d 0).toFun m = (C.obj (0 - 1)).zero) :=
          fun _ => Classical.propDecidable _
        let cyMap : (ZCycles C2 0).Carrier → F0.Carrier := fun u =>
          Quot.lift (fun m => if hm : (C.d 0).toFun m = (C.obj (0 - 1)).zero then q0.toFun (Quot.mk _ ⟨m, hm⟩) else F0.zero)
            (by
              intro m₁ m₂ hr
              have hmem := abCong_subMod_mem S0 hr
              rcases hmem with ⟨hdiff_cy, hdiff_q0⟩
              by_cases h1 : (C.d 0).toFun m₁ = (C.obj (0 - 1)).zero
              · have h2 : (C.d 0).toFun m₂ = (C.obj (0 - 1)).zero := by
                  rw [(C.d 0).map_add, (C.d 0).map_neg, h1, (C.obj (0 - 1)).zero_add] at hdiff_cy
                  have hneg := congrArg (C.obj (0 - 1)).neg hdiff_cy
                  rw [ab_neg_neg (C.obj (0 - 1)).toAbGroup, ab_neg_zero (C.obj (0 - 1)).toAbGroup] at hneg
                  exact hneg
                rw [dif_pos h1, dif_pos h2]
                have h12 : q0.toFun (Quot.mk _ ⟨(C.obj 0).add m₁ ((C.obj 0).neg m₂), hdiff_cy⟩) =
                    F0.add (q0.toFun (Quot.mk _ ⟨m₁, h1⟩)) (F0.neg (q0.toFun (Quot.mk _ ⟨m₂, h2⟩))) :=
                  (q0.map_add (Quot.mk _ ⟨m₁, h1⟩) ((ZHomology C 0).neg (Quot.mk _ ⟨m₂, h2⟩))).trans
                    (congrArg (F0.add _) (q0.map_neg (Quot.mk _ ⟨m₂, h2⟩)))
                rw [h12] at hdiff_q0
                exact ab_eq_of_sub_zero F0.toAbGroup hdiff_q0
              · have h2 : ¬ ((C.d 0).toFun m₂ = (C.obj (0 - 1)).zero) := by
                  intro hm2
                  apply h1
                  rw [(C.d 0).map_add, (C.d 0).map_neg, hm2, ab_neg_zero (C.obj (0 - 1)).toAbGroup,
                      (C.obj (0 - 1)).add_zero] at hdiff_cy
                  exact hdiff_cy
                rw [dif_neg h1, dif_neg h2]) u.1
        have hcyMap_eq : ∀ (u : (ZCycles C2 0).Carrier) (m : (C.obj 0).Carrier) (hm : (quotModProj S0).toFun m = u.1),
            cyMap u = q0.toFun (Quot.mk _ ⟨m, hcy_of_quot u m hm⟩) := by
          intro u m hm
          dsimp only [cyMap]
          rw [← hm]
          exact dif_pos (hcy_of_quot u m hm)
        let gF : ModHom (ZHomology C2 0) F0 :=
          { toFun := Quot.lift cyMap (by
              intro u₁ u₂ hr
              induction hr with
              | rel hrel =>
                rename_i v₁ v₂
                rcases hrel with ⟨w, hw⟩
                have hzero1 : IsZeroMod (C2.obj (0 + 1)) := by
                  change IsZeroMod (C2Obj 1); rw [hC2_pos 1 (by omega)]; intro u; cases u; rfl
                have hw0 : w = (C2.obj (0 + 1)).zero := hzero1 w
                have hzero_d : (C2.d (0 + 1)).toFun w = (C2.obj (0 + 1 - 1)).zero := by
                  rw [hw0, (C2.d (0 + 1)).map_zero]
                have hu_eq : v₁ = v₂ := by
                  apply Subtype.ext
                  rw [hw, hzero_d]
                  have htr : Eq.mp (congrArg (fun k => (C2.obj k).Carrier) (by omega : (0 : Int) + 1 - 1 = 0))
                      (C2.obj (0 + 1 - 1)).zero = (C2.obj 0).zero := rfl
                  rw [htr, (C2.obj 0).add_zero]
                rw [hu_eq]
              | refl _ => rfl
              | symm _ ih => exact ih.symm
              | trans _ _ ih1 ih2 => exact ih1.trans ih2
              | add_congr _ _ ih1 ih2 =>
                rename_i a₁ a₂ b₁ b₂ _ _
                rcases (subMod_ses S0).2.1 a₁.1 with ⟨m1, hm1⟩
                rcases (subMod_ses S0).2.1 b₁.1 with ⟨n1, hn1⟩
                rcases (subMod_ses S0).2.1 a₂.1 with ⟨m2, hm2⟩
                rcases (subMod_ses S0).2.1 b₂.1 with ⟨n2, hn2⟩
                have hadd1 : cyMap ((ZCycles C2 0).add a₁ b₁) = F0.add (cyMap a₁) (cyMap b₁) := by
                  rw [hcyMap_eq ((ZCycles C2 0).add a₁ b₁) ((C.obj 0).add m1 n1) (by rw [(quotModProj S0).map_add, hm1, hn1]; rfl),
                      hcyMap_eq a₁ m1 hm1, hcyMap_eq b₁ n1 hn1]
                  exact q0.map_add (Quot.mk _ ⟨m1, hcy_of_quot a₁ m1 hm1⟩) (Quot.mk _ ⟨n1, hcy_of_quot b₁ n1 hn1⟩)
                have hadd2 : cyMap ((ZCycles C2 0).add a₂ b₂) = F0.add (cyMap a₂) (cyMap b₂) := by
                  rw [hcyMap_eq ((ZCycles C2 0).add a₂ b₂) ((C.obj 0).add m2 n2) (by rw [(quotModProj S0).map_add, hm2, hn2]; rfl),
                      hcyMap_eq a₂ m2 hm2, hcyMap_eq b₂ n2 hn2]
                  exact q0.map_add (Quot.mk _ ⟨m2, hcy_of_quot a₂ m2 hm2⟩) (Quot.mk _ ⟨n2, hcy_of_quot b₂ n2 hn2⟩)
                rw [hadd1, hadd2, ih1, ih2]
              | neg_congr _ ih =>
                rename_i a₁ a₂ _
                rcases (subMod_ses S0).2.1 a₁.1 with ⟨m1, hm1⟩
                rcases (subMod_ses S0).2.1 a₂.1 with ⟨m2, hm2⟩
                have hneg1 : cyMap ((ZCycles C2 0).neg a₁) = F0.neg (cyMap a₁) := by
                  rw [hcyMap_eq ((ZCycles C2 0).neg a₁) ((C.obj 0).neg m1) (by rw [(quotModProj S0).map_neg, hm1]; rfl),
                      hcyMap_eq a₁ m1 hm1]
                  exact q0.map_neg (Quot.mk _ ⟨m1, hcy_of_quot a₁ m1 hm1⟩)
                have hneg2 : cyMap ((ZCycles C2 0).neg a₂) = F0.neg (cyMap a₂) := by
                  rw [hcyMap_eq ((ZCycles C2 0).neg a₂) ((C.obj 0).neg m2) (by rw [(quotModProj S0).map_neg, hm2]; rfl),
                      hcyMap_eq a₂ m2 hm2]
                  exact q0.map_neg (Quot.mk _ ⟨m2, hcy_of_quot a₂ m2 hm2⟩)
                rw [hneg1, hneg2, ih])
            map_zero := by
              change cyMap (ZCycles C2 0).zero = F0.zero
              rw [hcyMap_eq (ZCycles C2 0).zero (C.obj 0).zero rfl]
              exact q0.map_zero
            map_add := fun a b => by
              induction a using Quot.ind with | _ u₁ =>
              induction b using Quot.ind with | _ u₂ =>
              rcases (subMod_ses S0).2.1 u₁.1 with ⟨m1, hm1⟩
              rcases (subMod_ses S0).2.1 u₂.1 with ⟨m2, hm2⟩
              change cyMap ((ZCycles C2 0).add u₁ u₂) = F0.add (cyMap u₁) (cyMap u₂)
              rw [hcyMap_eq ((ZCycles C2 0).add u₁ u₂) ((C.obj 0).add m1 m2) (by rw [(quotModProj S0).map_add, hm1, hm2]; rfl),
                  hcyMap_eq u₁ m1 hm1, hcyMap_eq u₂ m2 hm2]
              exact q0.map_add (Quot.mk _ ⟨m1, hcy_of_quot u₁ m1 hm1⟩) (Quot.mk _ ⟨m2, hcy_of_quot u₂ m2 hm2⟩)
            map_neg := fun a => by
              induction a using Quot.ind with | _ u =>
              rcases (subMod_ses S0).2.1 u.1 with ⟨m, hm⟩
              change cyMap ((ZCycles C2 0).neg u) = F0.neg (cyMap u)
              rw [hcyMap_eq ((ZCycles C2 0).neg u) ((C.obj 0).neg m) (by rw [(quotModProj S0).map_neg, hm]; rfl),
                  hcyMap_eq u m hm]
              exact q0.map_neg (Quot.mk _ ⟨m, hcy_of_quot u m hm⟩)
            map_act := fun r a => by
              induction a using Quot.ind with | _ u =>
              rcases (subMod_ses S0).2.1 u.1 with ⟨m, hm⟩
              change cyMap ((ZCycles C2 0).act r u) = F0.act r (cyMap u)
              rw [hcyMap_eq ((ZCycles C2 0).act r u) ((C.obj 0).act r m) (by rw [(quotModProj S0).map_act, hm]; rfl),
                  hcyMap_eq u m hm]
              exact q0.map_act r (Quot.mk _ ⟨m, hcy_of_quot u m hm⟩) }
        apply mod_inj_F p gF _ hF0
        intro x₁ x₂ hgx
        induction x₁ using Quot.ind with | _ u₁ =>
        induction x₂ using Quot.ind with | _ u₂ =>
        rcases (subMod_ses S0).2.1 u₁.1 with ⟨m1, hm1⟩
        rcases (subMod_ses S0).2.1 u₂.1 with ⟨m2, hm2⟩
        change cyMap u₁ = cyMap u₂ at hgx
        rw [hcyMap_eq u₁ m1 hm1, hcyMap_eq u₂ m2 hm2] at hgx
        have hdiff_cy : (C.d 0).toFun ((C.obj 0).add m1 ((C.obj 0).neg m2)) = (C.obj (0 - 1)).zero := by
          rw [(C.d 0).map_add, (C.d 0).map_neg, hcy_of_quot u₁ m1 hm1, hcy_of_quot u₂ m2 hm2,
              ab_neg_zero (C.obj (0 - 1)).toAbGroup, (C.obj (0 - 1)).zero_add]
        have hdiff_q0 : q0.toFun (Quot.mk _ ⟨(C.obj 0).add m1 ((C.obj 0).neg m2), hdiff_cy⟩) = F0.zero := by
          have h1 := q0.map_add (Quot.mk _ ⟨m1, hcy_of_quot u₁ m1 hm1⟩)
            ((ZHomology C 0).neg (Quot.mk _ ⟨m2, hcy_of_quot u₂ m2 hm2⟩))
          have h2 := q0.map_neg (Quot.mk _ ⟨m2, hcy_of_quot u₂ m2 hm2⟩)
          exact h1.trans (by rw [h2, hgx]; exact ab_add_right_neg F0.toAbGroup _)
        have hmemS : S0.mem ((C.obj 0).add m1 ((C.obj 0).neg m2)) := ⟨hdiff_cy, hdiff_q0⟩
        have hu_eq : u₁ = u₂ := by
          apply Subtype.ext
          rw [← hm1, ← hm2]
          exact Quot.sound (AbCong.rel hmemS)
        rw [hu_eq]
    exact ⟨C1, C2, iHom, qHom, hC1_ge0, hC2_leNeg1, hses_cx⟩

/-! ## Section 6: Conjuncts 5b & 5c (External Tensor Product Homotopy Splitting & Mixed-Sign Witness) -/

private structure CxKVecSplit {K : KField} {R : KAlg K} (C : ZChainCx R.toRing) where
  P : ∀ n : Int, KLinMap (C.obj n).toKVec (C.obj n).toKVec
  s : ∀ n : Int, KLinMap (C.obj n).toKVec (C.obj (n + 1)).toKVec
  P_cycle : ∀ (n : Int) (x : (C.obj n).Carrier), (C.d n).toFun ((P n).toFun x) = (C.obj (n - 1)).zero
  P_bdry : ∀ (n : Int) (x : (C.obj (n + 1)).Carrier),
    (P n).toFun ((modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun x)) = (C.obj n).zero
  P_zero_of_H0 : ∀ (n : Int), IsZeroMod (ZHomology C n) → ∀ x, (P n).toFun x = (C.obj n).zero
  homotopy : ∀ (n : Int) (x : (C.obj n).Carrier),
    (C.obj n).add
      ((modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun ((s n).toFun x)))
      ((modCastHom C.obj (by omega : n - 1 + 1 = n)).toFun ((s (n - 1)).toFun ((C.d n).toFun x))) =
    (C.obj n).add x ((C.obj n).neg ((P n).toFun x))

private def kSubspaceToVec {K : KField} {V : KVec K} (U : KSubspace K V) : KVec K where
  Carrier := { x : V.Carrier // U.mem x }
  zero := ⟨V.zero, U.zero_mem⟩
  add := fun a b => ⟨V.add a.1 b.1, U.add_mem a.2 b.2⟩
  neg := fun a => ⟨V.neg a.1, kSubspace_neg_mem U a.2⟩
  add_assoc := fun a b c => Subtype.ext (V.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (V.zero_add a.1)
  add_zero := fun a => Subtype.ext (V.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (V.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (V.add_comm a.1 b.1)
  smul := fun c a => ⟨V.smul c a.1, U.smul_mem c a.2⟩
  smul_add := fun c a b => Subtype.ext (V.smul_add c a.1 b.1)
  add_smul := fun c₁ c₂ a => Subtype.ext (V.add_smul c₁ c₂ a.1)
  mul_smul := fun c₁ c₂ a => Subtype.ext (V.mul_smul c₁ c₂ a.1)
  one_smul := fun a => Subtype.ext (V.one_smul a.1)

private theorem cx_kvec_splitting {K : KField} {R : KAlg K} (C : ZChainCx R.toRing) :
    Nonempty (CxKVecSplit C) := by
  let ZSub : ∀ n : Int, KSubspace K (C.obj n).toKVec := fun n =>
    { mem := fun x => (C.d n).toFun x = (C.obj (n - 1)).zero
      zero_mem := (C.d n).map_zero
      add_mem := fun hx hy => by rw [(C.d n).map_add, hx, hy, (C.obj (n - 1)).zero_add]
      smul_mem := fun c {x} hx => by rw [(C.d n).map_act, hx, mod_act_zero] }
  let BInZ : ∀ n : Int, KSubspace K (kSubspaceToVec (ZSub n)) := fun n =>
    { mem := fun x => ∃ y : (C.obj (n + 1)).Carrier,
        x.1 = (modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun y)
      zero_mem := ⟨(C.obj (n + 1)).zero, by
        change (C.obj n).zero = _
        rw [(C.d (n + 1)).map_zero, (modCastHom C.obj _).map_zero]⟩
      add_mem := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => ⟨(C.obj (n + 1)).add y₁ y₂, by
        change (C.obj n).add _ _ = _
        rw [(C.d (n + 1)).map_add, (modCastHom C.obj _).map_add, hy₁, hy₂]⟩
      smul_mem := fun c {x} ⟨y, hy⟩ => ⟨(C.obj (n + 1)).act (R.smul c R.one) y, by
        change (C.obj n).act (R.smul c R.one) _ = _
        rw [(C.d (n + 1)).map_act, (modCastHom C.obj _).map_act, hy]⟩ }
  -- 1. Split C_n = Z_n ⊕ W_n
  let W_ex : ∀ n : Int, ∃ W : KSubspace K (C.obj n).toKVec,
      (∀ x, (ZSub n).mem x → W.mem x → x = (C.obj n).zero) ∧
      (∀ v, ∃ z w, (ZSub n).mem z ∧ W.mem w ∧ v = (C.obj n).add z w) :=
    fun n => kVec_complement (ZSub n)
  let W : ∀ n : Int, KSubspace K (C.obj n).toKVec := fun n => Classical.choose (W_ex n)
  have hW_disj : ∀ n x, (ZSub n).mem x → (W n).mem x → x = (C.obj n).zero :=
    fun n => (Classical.choose_spec (W_ex n)).1
  have hW_span : ∀ n v, ∃ z w, (ZSub n).mem z ∧ (W n).mem w ∧ v = (C.obj n).add z w :=
    fun n => (Classical.choose_spec (W_ex n)).2
  let projZ_ex : ∀ n : Int, ∃ π : KLinMap (C.obj n).toKVec (C.obj n).toKVec,
      (∀ v, (ZSub n).mem (π.toFun v)) ∧
      (∀ v, (W n).mem ((C.obj n).add v ((C.obj n).neg (π.toFun v)))) ∧
      (∀ z, (ZSub n).mem z → π.toFun z = z) ∧
      (∀ w, (W n).mem w → π.toFun w = (C.obj n).zero) :=
    fun n => kVec_split_proj (ZSub n) (W n) (hW_disj n) (hW_span n)
  let projZ : ∀ n : Int, KLinMap (C.obj n).toKVec (C.obj n).toKVec :=
    fun n => Classical.choose (projZ_ex n)
  have hprojZ : ∀ n, (∀ v, (ZSub n).mem ((projZ n).toFun v)) ∧
      (∀ v, (W n).mem ((C.obj n).add v ((C.obj n).neg ((projZ n).toFun v)))) ∧
      (∀ z, (ZSub n).mem z → (projZ n).toFun z = z) ∧
      (∀ w, (W n).mem w → (projZ n).toFun w = (C.obj n).zero) :=
    fun n => Classical.choose_spec (projZ_ex n)
  -- 2. Split Z_n = B_n ⊕ H_n inside Z_n
  let H_ex : ∀ n : Int, ∃ H : KSubspace K (kSubspaceToVec (ZSub n)),
      (∀ x, (BInZ n).mem x → H.mem x → x = (kSubspaceToVec (ZSub n)).zero) ∧
      (∀ v, ∃ b h, (BInZ n).mem b ∧ H.mem h ∧ v = (kSubspaceToVec (ZSub n)).add b h) :=
    fun n => kVec_complement (BInZ n)
  let H : ∀ n : Int, KSubspace K (kSubspaceToVec (ZSub n)) := fun n => Classical.choose (H_ex n)
  have hH_disj : ∀ n x, (BInZ n).mem x → (H n).mem x → x = (kSubspaceToVec (ZSub n)).zero :=
    fun n => (Classical.choose_spec (H_ex n)).1
  have hH_span : ∀ n v, ∃ b h, (BInZ n).mem b ∧ (H n).mem h ∧ v = (kSubspaceToVec (ZSub n)).add b h :=
    fun n => (Classical.choose_spec (H_ex n)).2
  let projB_ex : ∀ n : Int, ∃ π : KLinMap (kSubspaceToVec (ZSub n)) (kSubspaceToVec (ZSub n)),
      (∀ v, (BInZ n).mem (π.toFun v)) ∧
      (∀ v, (H n).mem ((kSubspaceToVec (ZSub n)).add v ((kSubspaceToVec (ZSub n)).neg (π.toFun v)))) ∧
      (∀ b, (BInZ n).mem b → π.toFun b = b) ∧
      (∀ h, (H n).mem h → π.toFun h = (kSubspaceToVec (ZSub n)).zero) :=
    fun n => kVec_split_proj (BInZ n) (H n) (hH_disj n) (hH_span n)
  let projB : ∀ n : Int, KLinMap (kSubspaceToVec (ZSub n)) (kSubspaceToVec (ZSub n)) :=
    fun n => Classical.choose (projB_ex n)
  have hprojB : ∀ n, (∀ v, (BInZ n).mem ((projB n).toFun v)) ∧
      (∀ v, (H n).mem ((kSubspaceToVec (ZSub n)).add v ((kSubspaceToVec (ZSub n)).neg ((projB n).toFun v)))) ∧
      (∀ b, (BInZ n).mem b → (projB n).toFun b = b) ∧
      (∀ h, (H n).mem h → (projB n).toFun h = (kSubspaceToVec (ZSub n)).zero) :=
    fun n => Classical.choose_spec (projB_ex n)
  -- Helper: lift projZ v into kSubspaceToVec (ZSub n)
  let toZ : ∀ n : Int, (C.obj n).Carrier → (kSubspaceToVec (ZSub n)).Carrier :=
    fun n v => ⟨(projZ n).toFun v, (hprojZ n).1 v⟩
  -- Define P n : C_n → C_n as v ↦ projZ(v) - projB(projZ(v)) ∈ H_n ⊆ Z_n
  let P : ∀ n : Int, KLinMap (C.obj n).toKVec (C.obj n).toKVec := fun n =>
    { toFun := fun v =>
        (C.obj n).add ((projZ n).toFun v) ((C.obj n).neg ((projB n).toFun (toZ n v)).1)
      map_zero := by
        have hz : toZ n (C.obj n).zero = (kSubspaceToVec (ZSub n)).zero := Subtype.ext (projZ n).map_zero
        rw [(projZ n).map_zero, hz, (projB n).map_zero]
        change (C.obj n).add (C.obj n).zero ((C.obj n).neg (C.obj n).zero) = (C.obj n).zero
        rw [ab_neg_zero (C.obj n).toAbGroup, (C.obj n).zero_add]
      map_add := fun a b => by
        have hadd : toZ n ((C.obj n).add a b) = (kSubspaceToVec (ZSub n)).add (toZ n a) (toZ n b) :=
          Subtype.ext ((projZ n).map_add a b)
        rw [(projZ n).map_add, hadd, (projB n).map_add]
        change (C.obj n).add ((C.obj n).add _ _) ((C.obj n).neg ((C.obj n).add _ _)) = _
        rw [ab_neg_add (C.obj n).toAbGroup]
        let M := C.obj n
        rw [M.add_assoc, ← M.add_assoc ((projZ n).toFun b),
            M.add_comm ((projZ n).toFun b) (M.neg ((projB n).toFun (toZ n a)).1),
            M.add_assoc (M.neg ((projB n).toFun (toZ n a)).1), ← M.add_assoc]
      map_neg := fun a => by
        have hneg : toZ n ((C.obj n).neg a) = (kSubspaceToVec (ZSub n)).neg (toZ n a) :=
          Subtype.ext ((projZ n).map_neg a)
        rw [(projZ n).map_neg, hneg, (projB n).map_neg]
        change (C.obj n).add ((C.obj n).neg _) ((C.obj n).neg ((C.obj n).neg _)) = _
        rw [ab_neg_add (C.obj n).toAbGroup]
      map_smul := fun c a => by
        have hsmul : toZ n ((C.obj n).toKVec.smul c a) = (kSubspaceToVec (ZSub n)).smul c (toZ n a) :=
          Subtype.ext ((projZ n).map_smul c a)
        rw [(projZ n).map_smul, hsmul, (projB n).map_smul]
        change (C.obj n).add ((C.obj n).toKVec.smul c _) ((C.obj n).neg ((C.obj n).toKVec.smul c _)) =
          (C.obj n).toKVec.smul c ((C.obj n).add ((projZ n).toFun a) ((C.obj n).neg ((projB n).toFun (toZ n a)).1))
        rw [(C.obj n).toKVec.smul_add]
        congr 1
        exact (mod_act_neg (C.obj n) (R.smul c R.one) _).symm }
  -- 3. Define s n : C_n → C_{n+1} by inverting d_{n+1} : W_{n+1} ≃ B_n on projB(projZ(v))
  have hd_surj_W : ∀ (n : Int) (b : (kSubspaceToVec (ZSub n)).Carrier), (BInZ n).mem b →
      ∃ w : (C.obj (n + 1)).Carrier, (W (n + 1)).mem w ∧
        (modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun w) = b.1 := by
    intro n b ⟨y, hy⟩
    rcases hW_span (n + 1) y with ⟨z, w, hz, hw, hyzw⟩
    refine ⟨w, hw, ?_⟩
    rw [hy, hyzw, (C.d (n + 1)).map_add, hz, (C.obj (n + 1 - 1)).zero_add]
  have hd_inj_W : ∀ (n : Int) (w₁ w₂ : (C.obj (n + 1)).Carrier),
      (W (n + 1)).mem w₁ → (W (n + 1)).mem w₂ →
      (modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun w₁) =
      (modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun w₂) →
      w₁ = w₂ := by
    intro n w₁ w₂ hw₁ hw₂ heq
    have hcast_inj : ∀ {M N : Mod R.toRing} (e : M = N) (a b : M.Carrier),
        (e ▸ ModHom.id M : ModHom M N).toFun a = (e ▸ ModHom.id M : ModHom M N).toFun b → a = b := by
      intro _ _ e a b hab; subst e; exact hab
    have hd_eq : (C.d (n + 1)).toFun w₁ = (C.d (n + 1)).toFun w₂ := by
      have htr : ∀ (i j : Int) (hij : i = j) (a b : (C.obj i).Carrier),
          (modCastHom C.obj hij).toFun a = (modCastHom C.obj hij).toFun b → a = b := by
        intro i j hij a b hab; subst hij; exact hab
      exact htr (n + 1 - 1) n (by omega) _ _ heq
    have hdiff_Z : (ZSub (n + 1)).mem ((C.obj (n + 1)).add w₁ ((C.obj (n + 1)).neg w₂)) := by
      change (C.d (n + 1)).toFun ((C.obj (n + 1)).add w₁ ((C.obj (n + 1)).neg w₂)) = _
      rw [(C.d (n + 1)).map_add, (C.d (n + 1)).map_neg, hd_eq,
          ab_add_right_neg (C.obj (n + 1 - 1)).toAbGroup]
    have hdiff_W : (W (n + 1)).mem ((C.obj (n + 1)).add w₁ ((C.obj (n + 1)).neg w₂)) :=
      (W (n + 1)).add_mem hw₁ (kSubspace_neg_mem (W (n + 1)) hw₂)
    exact ab_eq_of_sub_zero (C.obj (n + 1)).toAbGroup (hW_disj (n + 1) _ hdiff_Z hdiff_W)
  let sFun : ∀ n : Int, (C.obj n).Carrier → (C.obj (n + 1)).Carrier := fun n v =>
    Classical.choose (hd_surj_W n ((projB n).toFun (toZ n v)) ((hprojB n).1 (toZ n v)))
  have hs_spec : ∀ (n : Int) (v : (C.obj n).Carrier),
      (W (n + 1)).mem (sFun n v) ∧
      (modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun (sFun n v)) =
        ((projB n).toFun (toZ n v)).1 :=
    fun n v => Classical.choose_spec (hd_surj_W n ((projB n).toFun (toZ n v)) ((hprojB n).1 (toZ n v)))
  let s : ∀ n : Int, KLinMap (C.obj n).toKVec (C.obj (n + 1)).toKVec := fun n =>
    { toFun := sFun n
      map_zero := hd_inj_W n (sFun n (C.obj n).zero) (C.obj (n + 1)).zero
        (hs_spec n _).1 (W (n + 1)).zero_mem (by
          rw [(hs_spec n _).2, (C.d (n + 1)).map_zero, (modCastHom C.obj _).map_zero]
          have hz : toZ n (C.obj n).zero = (kSubspaceToVec (ZSub n)).zero := Subtype.ext (projZ n).map_zero
          rw [hz, (projB n).map_zero]; rfl)
      map_add := fun a b => hd_inj_W n (sFun n ((C.obj n).add a b)) ((C.obj (n + 1)).add (sFun n a) (sFun n b))
        (hs_spec n _).1 ((W (n + 1)).add_mem (hs_spec n a).1 (hs_spec n b).1) (by
          rw [(hs_spec n _).2, (C.d (n + 1)).map_add, (modCastHom C.obj _).map_add,
              (hs_spec n a).2, (hs_spec n b).2]
          have hadd : toZ n ((C.obj n).add a b) = (kSubspaceToVec (ZSub n)).add (toZ n a) (toZ n b) :=
            Subtype.ext ((projZ n).map_add a b)
          rw [hadd, (projB n).map_add]; rfl)
      map_neg := fun a => hd_inj_W n (sFun n ((C.obj n).neg a)) ((C.obj (n + 1)).neg (sFun n a))
        (hs_spec n _).1 (kSubspace_neg_mem (W (n + 1)) (hs_spec n a).1) (by
          rw [(hs_spec n _).2, (C.d (n + 1)).map_neg, (modCastHom C.obj _).map_neg, (hs_spec n a).2]
          have hneg : toZ n ((C.obj n).neg a) = (kSubspaceToVec (ZSub n)).neg (toZ n a) :=
            Subtype.ext ((projZ n).map_neg a)
          rw [hneg, (projB n).map_neg]; rfl)
      map_smul := fun c a => hd_inj_W n (sFun n ((C.obj n).toKVec.smul c a))
        ((C.obj (n + 1)).toKVec.smul c (sFun n a))
        (hs_spec n _).1 ((W (n + 1)).smul_mem c (hs_spec n a).1) (by
          rw [(hs_spec n _).2, (C.d (n + 1)).map_act, (modCastHom C.obj _).map_act, (hs_spec n a).2]
          have hsmul : toZ n ((C.obj n).toKVec.smul c a) = (kSubspaceToVec (ZSub n)).smul c (toZ n a) :=
            Subtype.ext ((projZ n).map_smul c a)
          rw [hsmul, (projB n).map_smul]; rfl) }
  refine ⟨{ P := P, s := s, P_cycle := ?_, P_bdry := ?_, P_zero_of_H0 := ?_, homotopy := ?_ }⟩
  · intro n x
    change (C.d n).toFun ((C.obj n).add ((projZ n).toFun x) ((C.obj n).neg ((projB n).toFun (toZ n x)).1)) = _
    rw [(C.d n).map_add, (C.d n).map_neg, (hprojZ n).1 x, ((projB n).toFun (toZ n x)).2,
        ab_neg_zero (C.obj (n - 1)).toAbGroup, (C.obj (n - 1)).zero_add]
  · intro n x
    let y := (modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun x)
    have hyZ : (ZSub n).mem y := by
      have hsq : ∀ (i j : Int) (hij : i - 1 = j) (u : (C.obj i).Carrier),
          (C.d j).toFun ((modCastHom C.obj hij).toFun ((C.d i).toFun u)) = (C.obj (j - 1)).zero := by
        intro i j hij u; subst hij; exact C.d_sq i u
      exact hsq (n + 1) n (by omega) x
    have hyB : (BInZ n).mem (toZ n y) := ⟨x, (hprojZ n).2.2.1 y hyZ⟩
    change (C.obj n).add ((projZ n).toFun y) ((C.obj n).neg ((projB n).toFun (toZ n y)).1) = _
    rw [(hprojB n).2.2.1 (toZ n y) hyB]
    exact ab_add_right_neg (C.obj n).toAbGroup _
  · intro n hH0 x
    let u := (kSubspaceToVec (ZSub n)).add (toZ n x) ((kSubspaceToVec (ZSub n)).neg ((projB n).toFun (toZ n x)))
    have huH : (H n).mem u := (hprojB n).2.1 (toZ n x)
    have huB : (BInZ n).mem u := by
      let zc : (ZCycles C n).Carrier := ⟨u.1, u.2⟩
      have hz0 : (Quot.mk _ zc : (ZHomology C n).Carrier) = (ZHomology C n).zero := hH0 (Quot.mk _ zc)
      rcases zBoundary_of_zHomology_zero C n zc hz0 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have htr : ∀ (i j : Int) (hij : i = j) (a : (C.obj i).Carrier),
          Eq.mp (congrArg (fun k => (C.obj k).Carrier) hij) a = (modCastHom C.obj hij).toFun a := by
        intro i j hij a; subst hij; rfl
      rw [← htr (n + 1 - 1) n (by omega)]
      exact hw
    have hu0 : u = (kSubspaceToVec (ZSub n)).zero := hH_disj n u huB huH
    exact congrArg Subtype.val hu0
  · intro n x
    -- First term: d_{n+1}(s_n(x)) = projB(projZ(x))
    have h1 : (modCastHom C.obj (by omega : n + 1 - 1 = n)).toFun ((C.d (n + 1)).toFun ((s n).toFun x)) =
        ((projB n).toFun (toZ n x)).1 := (hs_spec n x).2
    -- Second term: s_{n-1}(d_n(x)) = x - projZ(x) ∈ W_n
    let wx := (C.obj n).add x ((C.obj n).neg ((projZ n).toFun x))
    have hwxW : (W n).mem wx := (hprojZ n).2.1 x
    have hdx_eq : (C.d n).toFun wx = (C.d n).toFun x := by
      dsimp only [wx]
      rw [(C.d n).map_add, (C.d n).map_neg, (hprojZ n).1 x,
          ab_neg_zero (C.obj (n - 1)).toAbGroup, (C.obj (n - 1)).add_zero]
    have h2 : (modCastHom C.obj (by omega : n - 1 + 1 = n)).toFun ((s (n - 1)).toFun ((C.d n).toFun x)) = wx := by
      -- Transport wx to degree (n - 1) + 1 and apply hd_inj_W (n - 1)
      have hcast_eq : ∀ (m : Int) (hm : m + 1 = n) (u : (C.obj (m + 1)).Carrier) (v : (C.obj n).Carrier),
          u = (modCastHom C.obj hm.symm).toFun v → (modCastHom C.obj hm).toFun u = v := by
        intro m hm u v huv; subst hm; exact huv
      apply hcast_eq (n - 1) (by omega)
      apply hd_inj_W (n - 1) (sFun (n - 1) ((C.d n).toFun x)) ((modCastHom C.obj (by omega : n = n - 1 + 1)).toFun wx)
        (hs_spec (n - 1) _).1
      · have hW_tr : ∀ (i j : Int) (hij : i = j) (u : (C.obj i).Carrier),
            (W i).mem u → (W j).mem ((modCastHom C.obj hij).toFun u) := by
          intro i j hij u hu; subst hij; exact hu
        exact hW_tr n (n - 1 + 1) (by omega) wx hwxW
      · rw [(hs_spec (n - 1) _).2]
        have hdx_Z : (ZSub (n - 1)).mem ((C.d n).toFun x) := C.d_sq n x
        have hdx_B : (BInZ (n - 1)).mem (toZ (n - 1) ((C.d n).toFun x)) := by
          refine ⟨(modCastHom C.obj (by omega : n = n - 1 + 1)).toFun wx, ?_⟩
          change (projZ (n - 1)).toFun ((C.d n).toFun x) = _
          rw [(hprojZ (n - 1)).2.2.1 _ hdx_Z, ← hdx_eq]
          have htr : ∀ (a b c : Int) (hab : a = b) (hbc : b - 1 = c) (hac : a - 1 = c) (u : (C.obj a).Carrier),
              (C.d a).toFun u = (modCastHom C.obj hac.symm).toFun
                ((modCastHom C.obj hbc).toFun ((C.d b).toFun ((modCastHom C.obj hab).toFun u))) := by
            intro a b c hab hbc hac u; subst hab; subst hbc; rfl
          have htr2 : ∀ (a b : Int) (hab : a = b) (hba : b - 1 = a - 1) (u : (C.obj a).Carrier),
              (C.d a).toFun u = (modCastHom C.obj hba).toFun ((C.d b).toFun ((modCastHom C.obj hab).toFun u)) := by
            intro a b hab hba u; subst hab; rfl
          exact htr2 n (n - 1 + 1) (by omega) (by omega) wx
        rw [(hprojB (n - 1)).2.2.1 _ hdx_B]
        change (projZ (n - 1)).toFun ((C.d n).toFun x) = _
        rw [(hprojZ (n - 1)).2.2.1 _ hdx_Z, ← hdx_eq]
        have htr2 : ∀ (a b : Int) (hab : a = b) (hba : b - 1 = a - 1) (u : (C.obj a).Carrier),
            (C.d a).toFun u = (modCastHom C.obj hba).toFun ((C.d b).toFun ((modCastHom C.obj hab).toFun u)) := by
          intro a b hab hba u; subst hab; rfl
        exact htr2 n (n - 1 + 1) (by omega) (by omega) wx
    rw [h1, h2]
    dsimp only [wx, P]
    let M := C.obj n
    rw [ab_neg_add M.toAbGroup, ab_neg_neg M.toAbGroup, M.add_comm ((projB n).toFun (toZ n x)).1,
        M.add_assoc x, M.add_comm (M.neg ((projZ n).toFun x)), ← M.add_assoc x]

private theorem kTensor_homotopy_step {K : KField} {R S : KAlg K}
    (C : ZChainCx R.toRing) (D : ZChainCx S.toRing)
    (spC : CxKVecSplit C) (spD : CxKVecSplit D) (n : Int)
    (hvanish : ∀ p : Int,
      (∀ c, (spC.P p).toFun c = (C.obj p).zero) ∨
      (∀ d, (spD.P (n - p)).toFun d = (D.obj (n - p)).zero)) :
    IsZeroMod (ZHomology (chainTensor C D) n) := by
  let kTenK : ∀ {V₁ V₂ W₁ W₂ : KVec K} (f : KLinMap V₁ V₂) (g : KLinMap W₁ W₂),
      AbHom (KTensorAb K V₁ W₁) (KTensorAb K V₂ W₂) :=
    fun f g => kTensorMap f.toAbHom g.toAbHom f.map_smul g.map_smul
  let idK : ∀ (V : KVec K), KLinMap V V := fun V =>
    { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl,
      map_neg := fun _ => rfl, map_smul := fun _ _ => rfl }
  let castK : ∀ {A : KAlg K} (F : Int → Mod A.toRing) {i j : Int} (h : i = j),
      KLinMap (F i).toKVec (F j).toKVec := fun {_} F {_ _} h =>
    { toAbHom := (modCastHom F h).toAbHom
      map_smul := fun c x => (modCastHom F h).map_act _ x }
  let dK : ∀ {A : KAlg K} (X : ZChainCx A.toRing) (m : Int),
      KLinMap (X.obj m).toKVec (X.obj (m - 1)).toKVec := fun X m =>
    { toAbHom := (X.d m).toAbHom
      map_smul := fun c x => (X.d m).map_act _ x }
  let compK : ∀ {U V W : KVec K}, KLinMap V W → KLinMap U V → KLinMap U W := fun {U _ W} g f =>
    { toAbHom := AbHom.comp g.toAbHom f.toAbHom
      map_smul := fun c x => by
        change g.toFun (f.toFun (U.smul c x)) = W.smul c (g.toFun (f.toFun x))
        rw [f.map_smul, g.map_smul] }
  -- Define homotopy h : (C ⊗ D)_n → (C ⊗ D)_{n+1}
  let hLeft : ∀ p : Int,
      AbHom (ModTensor K (C.obj (p - 1)) (D.obj (n - (p - 1)))).toAbGroup
            (ModTensor K (C.obj p) (D.obj (n + 1 - p))).toAbGroup := fun p =>
    kTenK (compK (castK C.obj (by omega : p - 1 + 1 = p)) (spC.s (p - 1)))
          (castK D.obj (by omega : n - (p - 1) = n + 1 - p))
  let hRight : ∀ p : Int,
      AbHom (ModTensor K (C.obj p) (D.obj (n - p))).toAbGroup
            (ModTensor K (C.obj p) (D.obj (n + 1 - p))).toAbGroup := fun p =>
    kTenK (spC.P p)
          (compK (castK D.obj (by omega : n - p + 1 = n + 1 - p)) (spD.s (n - p)))
  have hsign_flip : ∀ p : Int, signEven (p + 1) = !signEven p := fun p => by
    dsimp only [signEven]
    have hmod : (p + 1) % 2 = if p % 2 = 0 then 1 else 0 := by omega
    rw [hmod]
    by_cases h : p % 2 = 0
    · simp [h]
    · simp [h]
  have hsign_zero : ∀ {A : Ring} (M : Mod A) (q : Int), applySign M q M.zero = M.zero := fun M q => by
    dsimp only [applySign]; cases signEven q with
    | true => rfl
    | false => exact ab_neg_zero M.toAbGroup
  have hsign_add : ∀ {A : Ring} (M : Mod A) (q : Int) (u v : M.Carrier),
      applySign M q (M.add u v) = M.add (applySign M q u) (applySign M q v) := fun M q u v => by
    dsimp only [applySign]; cases signEven q with
    | true => rfl
    | false => exact ab_neg_add M.toAbGroup u v
  have hsign_map : ∀ {A : Ring} {M₁ M₂ : Mod A} (g : AbHom M₁.toAbGroup M₂.toAbGroup) (q : Int) (u : M₁.Carrier),
      g.toFun (applySign M₁ q u) = applySign M₂ q (g.toFun u) := fun g q u => by
    dsimp only [applySign]; cases signEven q with
    | true => rfl
    | false => exact g.map_neg u
  have hsign_self : ∀ {A : Ring} (M : Mod A) (q : Int) (u : M.Carrier),
      applySign M q (applySign M q u) = u := fun M q u => by
    dsimp only [applySign]; cases signEven q with
    | true => rfl
    | false => exact ab_neg_neg M.toAbGroup u
  have hsign_cancel : ∀ {A : Ring} (M : Mod A) (q : Int) (u : M.Carrier),
      M.add (applySign M (q + 1) u) (applySign M q u) = M.zero := fun M q u => by
    dsimp only [applySign]; rw [hsign_flip q]
    cases signEven q with
    | true => exact M.add_left_neg u
    | false => exact ab_add_right_neg M.toAbGroup u
  -- Now prove every cycle z in degree n is a boundary d(h(z))!
  intro x
  induction x using Quot.ind with | _ z =>
  let f := z.1
  have hdf : ((chainTensor C D).d n).toFun f = ((chainTensor C D).obj (n - 1)).zero := z.2
  have hdf_p : ∀ p : Int,
      (ModTensor K (C.obj p) (D.obj (n - 1 - p))).add
        ((chainTensorDiffLeft C D n p).toFun (f.1 (p + 1)))
        (applySign (ModTensor K (C.obj p) (D.obj (n - 1 - p))) p
          ((chainTensorDiffRight C D n p).toFun (f.1 p))) =
      (ModTensor K (C.obj p) (D.obj (n - 1 - p))).zero := fun p =>
    congrArg (fun u => u.1 p) hdf
  -- Build w = h(f) in degree n + 1
  let w : ((chainTensor C D).obj (n + 1)).Carrier :=
    ⟨fun p =>
      (ModTensor K (C.obj p) (D.obj (n + 1 - p))).add
        ((hLeft p).toFun (f.1 (p - 1)))
        (applySign (ModTensor K (C.obj p) (D.obj (n + 1 - p))) p ((hRight p).toFun (f.1 p))),
     by
      rcases f.2 with ⟨M, hM⟩
      refine ⟨M + 1, fun p hp => ?_⟩
      have hp1 : (M : Int) < p - 1 ∨ p - 1 < -(M : Int) := by omega
      have hp0 : (M : Int) < p ∨ p < -(M : Int) := by omega
      let T := ModTensor K (C.obj p) (D.obj (n + 1 - p))
      change T.add ((hLeft p).toFun (f.1 (p - 1))) (applySign T p ((hRight p).toFun (f.1 p))) = T.zero
      rw [hM (p - 1) hp1, hM p hp0, (hLeft p).map_zero, (hRight p).map_zero, hsign_zero, T.zero_add]⟩
  apply zHomology_eq_zero_of_boundary (chainTensor C D) n z w
  -- Prove coordinatewise at every p : Int that d_{n+1}(w)_p = f_p!
  apply Subtype.ext
  funext p
  have hcast_coord : ∀ (m : Int) (hm : m = n) (u : ((chainTensor C D).obj m).Carrier),
      (Eq.mp (congrArg (fun k => ((chainTensor C D).obj k).Carrier) hm) u).1 p =
      (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) hm).toFun (u.1 p) := by
    intro m hm u; subst hm; rfl
  rw [hcast_coord (n + 1 - 1) (by omega)]
  -- Also transport the homotopy equations along n + 1 - 1 = n
  let Tp := ModTensor K (C.obj p) (D.obj (n - p))
  let Tp1 := ModTensor K (C.obj p) (D.obj (n + 1 - 1 - p))
  have hcast_eq_d : ∀ (a : Int) (ha : a = n) (u : (ModTensor K (C.obj p) (D.obj (a - p))).Carrier),
      (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) ha).toFun u =
      (modTensorMap (ModHom.id (C.obj p)) (modCastHom D.obj (by omega : a - p = n - p))).toFun u := by
    intro a ha u; subst ha
    exact (kTensor_eq_of_pure (ModHom.id (ModTensor K (C.obj p) (D.obj (a - p)))).toAbHom
      (modTensorMap (ModHom.id (C.obj p)) (modCastHom D.obj rfl)).toAbHom (fun _ _ => rfl)).down u
  rw [hcast_eq_d (n + 1 - 1) (by omega)]
  let castN : ModHom Tp1 Tp := modTensorMap (ModHom.id (C.obj p)) (modCastHom D.obj (by omega : n + 1 - 1 - p = n - p))
  -- Expand d_{n+1}(w) at coordinate p:
  -- castN (dLeft (w_{p+1}) + sign p (dRight (w_p)))
  -- where w_{p+1} = hLeft (p+1) (f_p) + sign (p+1) (hRight (p+1) (f_{p+1}))
  -- and   w_p     = hLeft p (f_{p-1}) + sign p (hRight p (f_p))
  change f.1 p = castN.toFun (Tp1.add
    ((chainTensorDiffLeft C D (n + 1) p).toFun
      ((ModTensor K (C.obj (p + 1)) (D.obj (n + 1 - (p + 1)))).add
        ((hLeft (p + 1)).toFun (f.1 (p + 1 - 1)))
        (applySign _ (p + 1) ((hRight (p + 1)).toFun (f.1 (p + 1))))))
    (applySign Tp1 p ((chainTensorDiffRight C D (n + 1) p).toFun
      ((ModTensor K (C.obj p) (D.obj (n + 1 - p))).add
        ((hLeft p).toFun (f.1 (p - 1)))
        (applySign _ p ((hRight p).toFun (f.1 p)))))))
  -- Rewrite the four terms using linearity!
  rw [(chainTensorDiffLeft C D (n + 1) p).map_add,
      (chainTensorDiffRight C D (n + 1) p).map_add,
      hsign_add Tp1 p,
      castN.map_add, castN.map_add, castN.map_add,
      hsign_map (chainTensorDiffLeft C D (n + 1) p).toAbHom,
      hsign_map castN.toAbHom,
      hsign_map (chainTensorDiffRight C D (n + 1) p).toAbHom,
      hsign_self Tp1 p,
      hsign_map castN.toAbHom]
  -- Now we have 4 terms:
  -- T1 = castN (dLeft (hLeft (p+1) (f (p+1-1))))  = (d_C s_C ⊗ id_D)(f_p)
  -- T2 = sign (p+1) (castN (dLeft (hRight (p+1) (f (p+1))))) = sign (p+1) ((d_C P_C ⊗ s_D)(f_{p+1})) = 0 !!
  -- T3 = sign p (castN (dRight (hLeft p (f (p-1))))) = sign p ((s_C ⊗ d_D)(f_{p-1}))
  -- T4 = castN (dRight (hRight p (f_p))) = (P_C ⊗ d_D s_D)(f_p)
  -- Wait: T2 = 0 because d_C ∘ P_C = 0!!
  have hT2_zero : ∀ u, castN.toFun ((chainTensorDiffLeft C D (n + 1) p).toFun ((hRight (p + 1)).toFun u)) = Tp.zero := by
    intro u
    exact (kTensor_eq_of_pure
      (AbHom.comp castN.toAbHom (AbHom.comp (chainTensorDiffLeft C D (n + 1) p).toAbHom (hRight (p + 1))))
      (ModHom.zero (ModTensor K (C.obj (p + 1)) (D.obj (n - (p + 1)))) Tp).toAbHom
      (fun c d => by
        change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((spC.P (p + 1)).toFun c))) _ = Tp.zero
        rw [spC.P_cycle (p + 1) c, (modCastHom C.obj _).map_zero]
        exact kTensorPure_zero_left _ _ _)).down u
  rw [hT2_zero, hsign_zero Tp (p + 1), Tp.add_zero]
  -- Also use the cycle equations hdf_p (p - 1) and hdf_p p!
  -- From hdf_p (p - 1): dLeft (f_p) + sign (p - 1) (dRight (f_{p-1})) = 0
  -- Apply hS_left := (s_C(p-1) ⊗ id_D) to hdf_p (p - 1)!
  let hS_left : AbHom (ModTensor K (C.obj (p - 1)) (D.obj (n - 1 - (p - 1)))).toAbGroup Tp.toAbGroup :=
    kTenK (compK (castK C.obj (by omega : p - 1 + 1 = p)) (spC.s (p - 1)))
          (castK D.obj (by omega : n - 1 - (p - 1) = n - p))
  have hcyc1 : Tp.add (hS_left.toFun ((chainTensorDiffLeft C D n (p - 1)).toFun (f.1 (p - 1 + 1))))
      (applySign Tp (p - 1) (hS_left.toFun ((chainTensorDiffRight C D n (p - 1)).toFun (f.1 (p - 1))))) = Tp.zero := by
    have h0 := congrArg hS_left.toFun (hdf_p (p - 1))
    rw [hS_left.map_add, hsign_map hS_left, hS_left.map_zero] at h0
    exact h0
  -- Compare T3 with the second term of hcyc1:
  have hT3_eq : ∀ u, castN.toFun ((chainTensorDiffRight C D (n + 1) p).toFun ((hLeft p).toFun u)) =
      hS_left.toFun ((chainTensorDiffRight C D n (p - 1)).toFun u) := fun u =>
    (kTensor_eq_of_pure
      (AbHom.comp castN.toAbHom (AbHom.comp (chainTensorDiffRight C D (n + 1) p).toAbHom (hLeft p)))
      (AbHom.comp hS_left (chainTensorDiffRight C D n (p - 1)).toAbHom)
      (fun c d => by
        change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec _ _ =
               @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec _ _
        apply congrArg (kTensorPure _)
        change (modCastHom D.obj (by omega : n + 1 - 1 - p = n - p)).toFun
            ((modCastHom D.obj (by omega : n + 1 - p - 1 = n + 1 - 1 - p)).toFun
              ((D.d (n + 1 - p)).toFun ((modCastHom D.obj (by omega : n - (p - 1) = n + 1 - p)).toFun d))) =
          (modCastHom D.obj (by omega : n - 1 - (p - 1) = n - p)).toFun
            ((modCastHom D.obj (by omega : n - (p - 1) - 1 = n - 1 - (p - 1))).toFun
              ((D.d (n - (p - 1))).toFun d))
        have htr : ∀ (a b c e : Int) (hab : a = b) (hbc : b - 1 = c) (hce : c = e)
            (hae : a - 1 = e) (v : (D.obj a).Carrier),
            (modCastHom D.obj hce).toFun ((modCastHom D.obj hbc).toFun ((D.d b).toFun ((modCastHom D.obj hab).toFun v))) =
            (modCastHom D.obj hae).toFun ((D.d a).toFun v) := by
          intro a b c e hab hbc hce hae v; subst hab; subst hbc; subst hce; rfl
        have htr2 : ∀ (a b c : Int) (hab : a - 1 = b) (hbc : b = c) (hac : a - 1 = c) (v : (D.obj a).Carrier),
            (modCastHom D.obj hbc).toFun ((modCastHom D.obj hab).toFun ((D.d a).toFun v)) =
            (modCastHom D.obj hac).toFun ((D.d a).toFun v) := by
          intro a b c hab hbc hac v; subst hab; subst hbc; rfl
        rw [htr (n - (p - 1)) (n + 1 - p) (n + 1 - 1 - p) (n - p) (by omega) (by omega) (by omega) (by omega),
            htr2 (n - (p - 1)) (n - 1 - (p - 1)) (n - p) (by omega) (by omega) (by omega)])).down u
  -- Note sign p and sign (p - 1) are opposite, so T3 = hS_left (dLeft (f_p))!
  have hT3_val : applySign Tp p (castN.toFun ((chainTensorDiffRight C D (n + 1) p).toFun ((hLeft p).toFun (f.1 (p - 1))))) =
      hS_left.toFun ((chainTensorDiffLeft C D n (p - 1)).toFun (f.1 (p - 1 + 1))) := by
    rw [hT3_eq]
    have hflip : applySign Tp p (hS_left.toFun ((chainTensorDiffRight C D n (p - 1)).toFun (f.1 (p - 1)))) =
        Tp.neg (applySign Tp (p - 1) (hS_left.toFun ((chainTensorDiffRight C D n (p - 1)).toFun (f.1 (p - 1))))) := by
      have hsc := hsign_cancel Tp (p - 1) (hS_left.toFun ((chainTensorDiffRight C D n (p - 1)).toFun (f.1 (p - 1))))
      have heq : p - 1 + 1 = p := by omega
      rw [heq] at hsc
      have h1 := congrArg (fun q => Tp.add q (Tp.neg (applySign Tp (p - 1) (hS_left.toFun ((chainTensorDiffRight C D n (p - 1)).toFun (f.1 (p - 1))))))) hsc
      rw [Tp.add_assoc, ab_add_right_neg Tp.toAbGroup, Tp.add_zero, Tp.zero_add] at h1
      exact h1
    rw [hflip]
    have h2 := congrArg (fun q => Tp.add q (Tp.neg (applySign Tp (p - 1) (hS_left.toFun ((chainTensorDiffRight C D n (p - 1)).toFun (f.1 (p - 1))))))) hcyc1
    rw [Tp.add_assoc, ab_add_right_neg Tp.toAbGroup, Tp.add_zero, Tp.zero_add] at h2
    exact h2.symm
  rw [hT3_val]
  -- Also from hdf_p p: dLeft (f_{p+1}) + sign p (dRight (f_p)) = 0
  -- Apply hP_sD := (P_C(p) ⊗ s_D(n-1-p)) to hdf_p p!
  let hP_sD : AbHom (ModTensor K (C.obj p) (D.obj (n - 1 - p))).toAbGroup Tp.toAbGroup :=
    kTenK (spC.P p)
          (compK (castK D.obj (by omega : n - 1 - p + 1 = n - p)) (spD.s (n - 1 - p)))
  have hP_dLeft_zero : ∀ u, hP_sD.toFun ((chainTensorDiffLeft C D n p).toFun u) = Tp.zero := fun u =>
    (kTensor_eq_of_pure
      (AbHom.comp hP_sD (chainTensorDiffLeft C D n p).toAbHom)
      (ModHom.zero (ModTensor K (C.obj (p + 1)) (D.obj (n - (p + 1)))) Tp).toAbHom
      (fun c d => by
        change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((spC.P p).toFun ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun c))) _ = Tp.zero
        rw [spC.P_bdry p c]
        exact kTensorPure_zero_left _ _ _)).down u
  have hcyc2 : hP_sD.toFun ((chainTensorDiffRight C D n p).toFun (f.1 p)) = Tp.zero := by
    have h0 := congrArg hP_sD.toFun (hdf_p p)
    rw [hP_sD.map_add, hP_dLeft_zero, Tp.zero_add, hsign_map hP_sD, hP_sD.map_zero] at h0
    have h1 := congrArg (applySign Tp p) h0
    rw [hsign_self Tp p, hsign_zero Tp p] at h1
    exact h1
  -- So we can add hP_sD (dRight (f_p)) = 0 to T4!
  -- Now unify f.1 (p + 1 - 1) and f.1 (p - 1 + 1) with f.1 p!
  have hf_eq1 : ∀ (q : Int) (hq : q = p) (g : AbHom (ModTensor K (C.obj q) (D.obj (n - q))).toAbGroup Tp.toAbGroup),
      g.toFun (f.1 q) = (AbHom.comp g (modTensorMap (modCastHom C.obj hq.symm) (modCastHom D.obj (by omega : n - p = n - q))).toAbHom).toFun (f.1 p) := by
    intro q hq g; subst hq
    have hid : (modTensorMap (modCastHom C.obj rfl) (modCastHom D.obj rfl)).toFun (f.1 q) = f.1 q :=
      (kTensor_eq_of_pure (modTensorMap (modCastHom C.obj rfl) (modCastHom D.obj rfl)).toAbHom
        (ModHom.id (ModTensor K (C.obj q) (D.obj (n - q)))).toAbHom (fun _ _ => rfl)).down (f.1 q)
    change g.toFun (f.1 q) = g.toFun ((modTensorMap (modCastHom C.obj rfl) (modCastHom D.obj rfl)).toFun (f.1 q))
    rw [hid]
  have h_t1 := hf_eq1 (p + 1 - 1) (by omega)
    (AbHom.comp castN.toAbHom (AbHom.comp (chainTensorDiffLeft C D (n + 1) p).toAbHom (hLeft (p + 1))))
  have h_t3 := hf_eq1 (p - 1 + 1) (by omega)
    (AbHom.comp hS_left (chainTensorDiffLeft C D n (p - 1)).toAbHom)
  change f.1 p = Tp.add
    ((AbHom.comp castN.toAbHom (AbHom.comp (chainTensorDiffLeft C D (n + 1) p).toAbHom (hLeft (p + 1)))).toFun (f.1 (p + 1 - 1)))
    (Tp.add
      ((AbHom.comp hS_left (chainTensorDiffLeft C D n (p - 1)).toAbHom).toFun (f.1 (p - 1 + 1)))
      (castN.toFun ((chainTensorDiffRight C D (n + 1) p).toFun ((hRight p).toFun (f.1 p)))))
  rw [h_t1, h_t3]
  -- Add 0 = hP_sD (dRight (f.1 p)) to the RHS
  have hadd0 : ∀ a : Tp.Carrier, a = Tp.add a (hP_sD.toFun ((chainTensorDiffRight C D n p).toFun (f.1 p))) := fun a => by
    rw [hcyc2, Tp.add_zero]
  rw [hadd0 (Tp.add _ _)]
  -- Now both sides are AbHom Tp → Tp evaluated at (f.1 p)! Check equality on pure tensors c ⊗ d!
  let rhsHom : AbHom Tp.toAbGroup Tp.toAbGroup :=
    let F1 := AbHom.comp castN.toAbHom
      (AbHom.comp (chainTensorDiffLeft C D (n + 1) p).toAbHom
        (AbHom.comp (hLeft (p + 1)) (modTensorMap (modCastHom C.obj (by omega : p = p + 1 - 1)) (modCastHom D.obj (by omega : n - p = n - (p + 1 - 1)))).toAbHom))
    let F2 := AbHom.comp hS_left
      (AbHom.comp (chainTensorDiffLeft C D n (p - 1)).toAbHom
        (modTensorMap (modCastHom C.obj (by omega : p = p - 1 + 1)) (modCastHom D.obj (by omega : n - p = n - (p - 1 + 1)))).toAbHom)
    let F3 := AbHom.comp castN.toAbHom (AbHom.comp (chainTensorDiffRight C D (n + 1) p).toAbHom (hRight p))
    let F4 := AbHom.comp hP_sD (chainTensorDiffRight C D n p).toAbHom
    { toFun := fun u => Tp.add (Tp.add (F1.toFun u) (Tp.add (F2.toFun u) (F3.toFun u))) (F4.toFun u)
      map_zero := by rw [F1.map_zero, F2.map_zero, F3.map_zero, F4.map_zero, Tp.zero_add, Tp.zero_add, Tp.zero_add]
      map_add := fun a b => by
        rw [F1.map_add, F2.map_add, F3.map_add, F4.map_add]
        have hswap : ∀ x1 x2 y1 y2 : Tp.Carrier,
            Tp.add (Tp.add x1 x2) (Tp.add y1 y2) = Tp.add (Tp.add x1 y1) (Tp.add x2 y2) := fun x1 x2 y1 y2 => by
          rw [Tp.add_assoc, ← Tp.add_assoc x2, Tp.add_comm x2 y1, Tp.add_assoc y1, ← Tp.add_assoc]
        rw [hswap (F2.toFun a), hswap (F1.toFun a), hswap]
      map_neg := fun a => by
        rw [F1.map_neg, F2.map_neg, F3.map_neg, F4.map_neg,
            ab_neg_add Tp.toAbGroup, ab_neg_add Tp.toAbGroup, ab_neg_add Tp.toAbGroup] }
  exact (kTensor_eq_of_pure (ModHom.id Tp).toAbHom rhsHom (fun c d => by
    -- Evaluate F1, F2, F3, F4 on c ⊗ d:
    -- F1(c ⊗ d) = (d_{p+1}(s_p(c))) ⊗ d
    -- F2(c ⊗ d) = (s_{p-1}(d_p(c))) ⊗ d
    -- F3(c ⊗ d) = P_C(c) ⊗ (d_{n-p+1}(s_{n-p}(d)))
    -- F4(c ⊗ d) = P_C(c) ⊗ (s_{n-p-1}(d_{n-p}(d)))
    have hF1 : (AbHom.comp castN.toAbHom
      (AbHom.comp (chainTensorDiffLeft C D (n + 1) p).toAbHom
        (AbHom.comp (hLeft (p + 1)) (modTensorMap (modCastHom C.obj (by omega : p = p + 1 - 1)) (modCastHom D.obj (by omega : n - p = n - (p + 1 - 1)))).toAbHom))).toFun
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d) =
      @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((spC.s p).toFun c))) d := by
      have hC_tr : ∀ (q : Int) (hq : p = q) (hq1 : q + 1 = p + 1),
          (modCastHom C.obj hq1).toFun ((spC.s q).toFun ((modCastHom C.obj hq).toFun c)) = (spC.s p).toFun c := by
        intro q hq hq1; subst hq; rfl
      have hD_tr : ∀ (a b e : Int) (h1 : n - p = a) (h2 : a = b) (h3 : b = e) (h4 : e = n - p),
          (modCastHom D.obj h4).toFun ((modCastHom D.obj h3).toFun ((modCastHom D.obj h2).toFun ((modCastHom D.obj h1).toFun d))) = d := by
        intro a b e h1 h2 h3 h4; subst h1; subst h2; subst h3; rfl
      change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun
          ((C.d (p + 1)).toFun
            ((modCastHom C.obj (by omega : p + 1 - 1 + 1 = p + 1)).toFun
              ((spC.s (p + 1 - 1)).toFun ((modCastHom C.obj (by omega : p = p + 1 - 1)).toFun c)))))
        ((modCastHom D.obj (by omega : n + 1 - 1 - p = n - p)).toFun
          ((modCastHom D.obj (by omega : n + 1 - (p + 1) = n + 1 - 1 - p)).toFun
            ((modCastHom D.obj (by omega : n - (p + 1 - 1) = n + 1 - (p + 1))).toFun
              ((modCastHom D.obj (by omega : n - p = n - (p + 1 - 1))).toFun d)))) = _
      rw [hC_tr (p + 1 - 1) (by omega) (by omega),
          hD_tr (n - (p + 1 - 1)) (n + 1 - (p + 1)) (n + 1 - 1 - p) (by omega) (by omega) (by omega) (by omega)]
    have hF2 : (AbHom.comp hS_left
      (AbHom.comp (chainTensorDiffLeft C D n (p - 1)).toAbHom
        (modTensorMap (modCastHom C.obj (by omega : p = p - 1 + 1)) (modCastHom D.obj (by omega : n - p = n - (p - 1 + 1)))).toAbHom)).toFun
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d) =
      @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((spC.s (p - 1)).toFun ((C.d p).toFun c))) d := by
      have hC_tr : ∀ (q : Int) (hq : p = q) (hq1 : q - 1 = p - 1),
          (modCastHom C.obj hq1).toFun ((C.d q).toFun ((modCastHom C.obj hq).toFun c)) = (C.d p).toFun c := by
        intro q hq hq1; subst hq; rfl
      have hD_tr : ∀ (a b : Int) (h1 : n - p = a) (h2 : a = b) (h3 : b = n - p),
          (modCastHom D.obj h3).toFun ((modCastHom D.obj h2).toFun ((modCastHom D.obj h1).toFun d)) = d := by
        intro a b h1 h2 h3; subst h1; subst h2; rfl
      change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun
          ((spC.s (p - 1)).toFun
            ((modCastHom C.obj (by omega : p - 1 + 1 - 1 = p - 1)).toFun
              ((C.d (p - 1 + 1)).toFun ((modCastHom C.obj (by omega : p = p - 1 + 1)).toFun c)))))
        ((modCastHom D.obj (by omega : n - 1 - (p - 1) = n - p)).toFun
          ((modCastHom D.obj (by omega : n - (p - 1 + 1) = n - 1 - (p - 1))).toFun
            ((modCastHom D.obj (by omega : n - p = n - (p - 1 + 1))).toFun d))) = _
      rw [hC_tr (p - 1 + 1) (by omega) (by omega),
          hD_tr (n - (p - 1 + 1)) (n - 1 - (p - 1)) (by omega) (by omega) (by omega)]
    have hF3 : (AbHom.comp castN.toAbHom (AbHom.comp (chainTensorDiffRight C D (n + 1) p).toAbHom (hRight p))).toFun
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d) =
      @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((spC.P p).toFun c)
        ((modCastHom D.obj (by omega : n - p + 1 - 1 = n - p)).toFun ((D.d (n - p + 1)).toFun ((spD.s (n - p)).toFun d))) := by
      have hD_tr : ∀ (a b : Int) (h1 : n - p + 1 = a) (h2 : a - 1 = b) (h3 : b = n - p)
          (u : (D.obj (n - p + 1)).Carrier),
          (modCastHom D.obj h3).toFun ((modCastHom D.obj h2).toFun ((D.d a).toFun ((modCastHom D.obj h1).toFun u))) =
          (modCastHom D.obj (by omega : n - p + 1 - 1 = n - p)).toFun ((D.d (n - p + 1)).toFun u) := by
        intro a b h1 h2 h3 u; subst h1; subst h2; rfl
      change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((spC.P p).toFun c)
        ((modCastHom D.obj (by omega : n + 1 - 1 - p = n - p)).toFun
          ((modCastHom D.obj (by omega : n + 1 - p - 1 = n + 1 - 1 - p)).toFun
            ((D.d (n + 1 - p)).toFun
              ((modCastHom D.obj (by omega : n - p + 1 = n + 1 - p)).toFun ((spD.s (n - p)).toFun d))))) = _
      rw [hD_tr (n + 1 - p) (n + 1 - 1 - p) (by omega) (by omega) (by omega)]
    have hF4 : (AbHom.comp hP_sD (chainTensorDiffRight C D n p).toAbHom).toFun
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d) =
      @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((spC.P p).toFun c)
        ((modCastHom D.obj (by omega : n - p - 1 + 1 = n - p)).toFun ((spD.s (n - p - 1)).toFun ((D.d (n - p)).toFun d))) := by
      have hD_tr : ∀ (q : Int) (hq : n - p - 1 = q) (hq1 : q + 1 = n - p)
          (u : (D.obj (n - p - 1)).Carrier),
          (modCastHom D.obj hq1).toFun ((spD.s q).toFun ((modCastHom D.obj hq).toFun u)) =
          (modCastHom D.obj (by omega : n - p - 1 + 1 = n - p)).toFun ((spD.s (n - p - 1)).toFun u) := by
        intro q hq hq1 u; subst hq; rfl
      change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((spC.P p).toFun c)
        ((modCastHom D.obj (by omega : n - 1 - p + 1 = n - p)).toFun
          ((spD.s (n - 1 - p)).toFun
            ((modCastHom D.obj (by omega : n - p - 1 = n - 1 - p)).toFun ((D.d (n - p)).toFun d)))) = _
      rw [hD_tr (n - 1 - p) (by omega) (by omega)]
    dsimp only [rhsHom]
    change @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d = _
    rw [hF1, hF2, hF3, hF4]
    -- Group (F1 + F2) and (F3 + F4)
    have hregroup : ∀ a1 a2 b1 b2 : Tp.Carrier,
        Tp.add (Tp.add a1 (Tp.add a2 b1)) b2 = Tp.add (Tp.add a1 a2) (Tp.add b1 b2) := fun a1 a2 b1 b2 => by
      rw [← Tp.add_assoc a1 a2 b1, Tp.add_assoc (Tp.add a1 a2) b1 b2]
    rw [hregroup]
    have hsumC : Tp.add
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((spC.s p).toFun c))) d)
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((spC.s (p - 1)).toFun ((C.d p).toFun c))) d) =
      @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((C.obj p).add c ((C.obj p).neg ((spC.P p).toFun c))) d := by
      rw [← spC.homotopy p c]
      exact (Quot.sound (AbCong.rel (@KBilinRel.add_left K (C.obj p).toKVec (D.obj (n - p)).toKVec _ _ d))).symm
    have hsumD : Tp.add
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((spC.P p).toFun c)
          ((modCastHom D.obj (by omega : n - p + 1 - 1 = n - p)).toFun ((D.d (n - p + 1)).toFun ((spD.s (n - p)).toFun d))))
        (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((spC.P p).toFun c)
          ((modCastHom D.obj (by omega : n - p - 1 + 1 = n - p)).toFun ((spD.s (n - p - 1)).toFun ((D.d (n - p)).toFun d)))) =
      @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((spC.P p).toFun c) ((D.obj (n - p)).add d ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d))) := by
      rw [← spD.homotopy (n - p) d]
      exact (Quot.sound (AbCong.rel (@KBilinRel.add_right K (C.obj p).toKVec (D.obj (n - p)).toKVec _ _ _))).symm
    rw [hsumC, hsumD]
    have hvan : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((spC.P p).toFun c) ((spD.P (n - p)).toFun d) = Tp.zero := by
      rcases hvanish p with hC0 | hD0
      · rw [hC0 c]; exact kTensorPure_zero_left _ _ _
      · rw [hD0 d]; exact kTensorPure_zero_right _ _ _
    have hsplitL : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((C.obj p).add c ((C.obj p).neg ((spC.P p).toFun c))) d =
      Tp.add (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d)
             (Tp.neg (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) d)) := by
      have haddL : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((C.obj p).add c ((C.obj p).neg ((spC.P p).toFun c))) d =
        Tp.add (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d)
               (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((C.obj p).neg ((spC.P p).toFun c)) d) :=
        Quot.sound (AbCong.rel (@KBilinRel.add_left K (C.obj p).toKVec (D.obj (n - p)).toKVec c _ d))
      rw [haddL]
      congr 1
      have hneg : Tp.add (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) d)
          (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((C.obj p).neg ((spC.P p).toFun c)) d) = Tp.zero := by
        have hr : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
            ((C.obj p).add ((spC.P p).toFun c) ((C.obj p).neg ((spC.P p).toFun c))) d =
          Tp.add (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) d)
                 (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((C.obj p).neg ((spC.P p).toFun c)) d) :=
          Quot.sound (AbCong.rel (@KBilinRel.add_left K (C.obj p).toKVec (D.obj (n - p)).toKVec
            ((spC.P p).toFun c) ((C.obj p).neg ((spC.P p).toFun c)) d))
        rw [ab_add_right_neg (C.obj p).toAbGroup, kTensorPure_zero_left] at hr
        exact hr.symm
      have h2 := congrArg (fun q => Tp.add (Tp.neg (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) d)) q) hneg
      rw [← Tp.add_assoc, Tp.add_left_neg, Tp.zero_add, Tp.add_zero] at h2
      exact h2
    have hsplitR : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
        ((spC.P p).toFun c) ((D.obj (n - p)).add d ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d))) =
      @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) d := by
      have haddR : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((spC.P p).toFun c) ((D.obj (n - p)).add d ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d))) =
        Tp.add (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) d)
               (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d))) :=
        Quot.sound (AbCong.rel (@KBilinRel.add_right K (C.obj p).toKVec (D.obj (n - p)).toKVec _ d _))
      rw [haddR]
      have hneg0 : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((spC.P p).toFun c) ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d)) = Tp.zero := by
        have hr : @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec
            ((spC.P p).toFun c) ((D.obj (n - p)).add ((spD.P (n - p)).toFun d) ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d))) =
          Tp.add (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) ((spD.P (n - p)).toFun d))
                 (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec ((spC.P p).toFun c) ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d))) :=
          Quot.sound (AbCong.rel (@KBilinRel.add_right K (C.obj p).toKVec (D.obj (n - p)).toKVec
            ((spC.P p).toFun c) ((spD.P (n - p)).toFun d) ((D.obj (n - p)).neg ((spD.P (n - p)).toFun d))))
        rw [ab_add_right_neg (D.obj (n - p)).toAbGroup, kTensorPure_zero_right, hvan, Tp.zero_add] at hr
        exact hr.symm
      rw [hneg0, Tp.add_zero]
    rw [hsplitL, hsplitR, Tp.add_assoc, Tp.add_left_neg, Tp.add_zero])).down (f.1 p)

private theorem part5b_chainTensor_conn_coconn (K : KField) (R S : KAlg K)
    (C : ZChainCx R.toRing) (D : ZChainCx S.toRing) :
    (IsConnective C → IsConnective D → IsConnective (chainTensor C D)) ∧
    (IsCoconnective C → IsCoconnective D → IsCoconnective (chainTensor C D)) := by
  rcases cx_kvec_splitting C with ⟨spC⟩
  rcases cx_kvec_splitting D with ⟨spD⟩
  refine ⟨fun hC hD n hn => ?_, fun hC hD n hn => ?_⟩
  · apply kTensor_homotopy_step C D spC spD n
    intro p
    by_cases hp : p < 0
    · exact Or.inl (spC.P_zero_of_H0 p (hC p hp))
    · exact Or.inr (spD.P_zero_of_H0 (n - p) (hD (n - p) (by omega)))
  · apply kTensor_homotopy_step C D spC spD n
    intro p
    by_cases hp : 0 < p
    · exact Or.inl (spC.P_zero_of_H0 p (hC p hp))
    · exact Or.inr (spD.P_zero_of_H0 (n - p) (hD (n - p) (by omega)))

private def f2SelfMod : Mod F2Field.toKAlg.toRing where
  toAbGroup := F2Field.toAbGroup
  act := Bool.and
  act_add := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_act := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_act := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_act := fun a => by cases a <;> rfl

private def f2ShiftCx (k : Int) : ZChainCx F2Field.toKAlg.toRing where
  obj := fun n => if n = k then f2SelfMod else zeroMod F2Field.toKAlg.toRing
  d := fun _ => ModHom.zero _ _
  d_sq := fun _ _ => rfl

private theorem part5c_mixed_sign_witness :
    ∃ (C D : ZChainCx F2Field.toKAlg.toRing),
      IsConnective C ∧ IsStrictlyCoconnective D ∧
      IsConnective (chainTensor C D) ∧ IsCoconnective (chainTensor C D) ∧
      ¬ IsZeroMod (ZHomology (chainTensor C D) 0) := by
  let C := f2ShiftCx 1
  let D := f2ShiftCx (-1)
  have hC_conn : IsConnective C := fun n hn x => by
    induction x using Quot.ind with | _ z =>
    have hne : n ≠ 1 := by omega
    have hz0 : z = (ZCycles C n).zero := by
      apply Subtype.ext
      have hzero : IsZeroMod (C.obj n) := by
        change IsZeroMod (if n = 1 then f2SelfMod else zeroMod F2Field.toKAlg.toRing)
        rw [if_neg hne]; intro u; cases u; rfl
      exact hzero z.1
    rw [hz0]; rfl
  have hD_scoconn : IsStrictlyCoconnective D := fun n hn x => by
    induction x using Quot.ind with | _ z =>
    have hne : n ≠ -1 := by omega
    have hz0 : z = (ZCycles D n).zero := by
      apply Subtype.ext
      have hzero : IsZeroMod (D.obj n) := by
        change IsZeroMod (if n = -1 then f2SelfMod else zeroMod F2Field.toKAlg.toRing)
        rw [if_neg hne]; intro u; cases u; rfl
      exact hzero z.1
    rw [hz0]; rfl
  have hCD_zero_ne : ∀ n : Int, n ≠ 0 → IsZeroMod ((chainTensor C D).obj n) := by
    intro n hn f
    apply Subtype.ext; funext p
    by_cases hp : p = 1
    · subst hp
      have hq : n - 1 ≠ -1 := by omega
      have hD0 : IsZeroMod (D.obj (n - 1)) := by
        change IsZeroMod (if n - 1 = -1 then f2SelfMod else zeroMod F2Field.toKAlg.toRing)
        rw [if_neg hq]; intro u; cases u; rfl
      exact (kTensor_eq_of_pure (ModHom.id (ModTensor F2Field (C.obj 1) (D.obj (n - 1)))).toAbHom
        (ModHom.zero (ModTensor F2Field (C.obj 1) (D.obj (n - 1))) (ModTensor F2Field (C.obj 1) (D.obj (n - 1)))).toAbHom (fun c d => by
        change @kTensorPure F2Field (C.obj 1).toKVec (D.obj (n - 1)).toKVec c d = _
        rw [hD0 d]; exact kTensorPure_zero_right _ _ _)).down (f.1 1)
    · have hC0 : IsZeroMod (C.obj p) := by
        change IsZeroMod (if p = 1 then f2SelfMod else zeroMod F2Field.toKAlg.toRing)
        rw [if_neg hp]; intro u; cases u; rfl
      exact (kTensor_eq_of_pure (ModHom.id (ModTensor F2Field (C.obj p) (D.obj (n - p)))).toAbHom
        (ModHom.zero (ModTensor F2Field (C.obj p) (D.obj (n - p))) (ModTensor F2Field (C.obj p) (D.obj (n - p)))).toAbHom (fun c d => by
        change @kTensorPure F2Field (C.obj p).toKVec (D.obj (n - p)).toKVec c d = _
        rw [hC0 c]; exact kTensorPure_zero_left _ _ _)).down (f.1 p)
  have hCD_conn : IsConnective (chainTensor C D) := fun n hn x => by
    induction x using Quot.ind with | _ z =>
    have hz0 : z = (ZCycles (chainTensor C D) n).zero :=
      Subtype.ext (hCD_zero_ne n (by omega) z.1)
    rw [hz0]; rfl
  have hCD_coconn : IsCoconnective (chainTensor C D) := fun n hn x => by
    induction x using Quot.ind with | _ z =>
    have hz0 : z = (ZCycles (chainTensor C D) n).zero :=
      Subtype.ext (hCD_zero_ne n (by omega) z.1)
    rw [hz0]; rfl
  have hCD_H0_nz : ¬ IsZeroMod (ZHomology (chainTensor C D) 0) := by
    intro h0
    let elem : ((chainTensor C D).obj 0).Carrier :=
      ⟨fun p =>
        if hp : p = 1 then
          hp ▸ (@kTensorPure F2Field f2SelfMod.toKVec f2SelfMod.toKVec true true :
            (ModTensor F2Field (C.obj 1) (D.obj (0 - 1))).Carrier)
        else (ModTensor F2Field (C.obj p) (D.obj (0 - p))).zero,
       ⟨2, fun p hp => by
          have hne : p ≠ 1 := by omega
          exact dif_neg hne⟩⟩
    have helem_cy : ((chainTensor C D).d 0).toFun elem = ((chainTensor C D).obj (0 - 1)).zero :=
      hCD_zero_ne (0 - 1) (by omega) _
    let z0 : (ZCycles (chainTensor C D) 0).Carrier := ⟨elem, helem_cy⟩
    have hz0 : (Quot.mk _ z0 : (ZHomology (chainTensor C D) 0).Carrier) = (ZHomology (chainTensor C D) 0).zero :=
      h0 (Quot.mk _ z0)
    rcases zBoundary_of_zHomology_zero (chainTensor C D) 0 z0 hz0 with ⟨w, hw⟩
    have hw0 : w = ((chainTensor C D).obj (0 + 1)).zero := hCD_zero_ne (0 + 1) (by omega) w
    have helem0 : elem = ((chainTensor C D).obj 0).zero := by
      change elem = _ at hw
      rw [hw, hw0, ((chainTensor C D).d (0 + 1)).map_zero]
      have htr : ∀ (m : Int) (hm : m = 0),
          Eq.mp (congrArg (fun k => ((chainTensor C D).obj k).Carrier) hm) ((chainTensor C D).obj m).zero =
          ((chainTensor C D).obj 0).zero := by intro m hm; subst hm; rfl
      exact htr (0 + 1 - 1) (by omega)
    have hp1 : elem.1 1 = (ModTensor F2Field (C.obj 1) (D.obj (0 - 1))).zero :=
      congrArg (fun u => u.1 1) helem0
    change @kTensorPure F2Field f2SelfMod.toKVec f2SelfMod.toKVec true true =
      (KTensorAb F2Field f2SelfMod.toKVec f2SelfMod.toKVec).zero at hp1
    let ev : AbHom (KTensorAb F2Field f2SelfMod.toKVec f2SelfMod.toKVec) F2Field.toAbGroup :=
      kTensorLift (fun a b => Bool.and a b)
        (fun a₁ a₂ b => by cases a₁ <;> cases a₂ <;> cases b <;> rfl)
        (fun a b₁ b₂ => by cases a <;> cases b₁ <;> cases b₂ <;> rfl)
        (fun c a b => by cases c <;> cases a <;> cases b <;> rfl)
    have htf := congrArg ev.toFun hp1
    rw [ev.map_zero] at htf
    exact Bool.noConfusion htf
  exact ⟨C, D, hC_conn, hD_scoconn, hCD_conn, hCD_coconn, hCD_H0_nz⟩

end OMA.P_mo_231763

theorem OMA.solution : type_of% @OMA.S_mo_231763.main :=
  ⟨OMA.P_mo_231763.part1_tstructure_orth_unique,
   OMA.P_mo_231763.part2_funLe0_props,
   ⟨OMA.P_mo_231763.part3a_general_torsion, OMA.P_mo_231763.part3b_tensor_torsion⟩,
   OMA.P_mo_231763.part4_nonuniqueness,
   ⟨OMA.P_mo_231763.part5a_hrs_tilt,
    OMA.P_mo_231763.part5b_chainTensor_conn_coconn,
    OMA.P_mo_231763.part5c_mixed_sign_witness⟩⟩
