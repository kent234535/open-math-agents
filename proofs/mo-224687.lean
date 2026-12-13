import OMAStatements.S_mo_224687

namespace OMA.P_mo_224687

open OMA.S_mo_224687

/-! ## Helper lemmas for `AbCat` -/

private lemma add_zero {C : AbCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private lemma comp_homSum {C : AbCat} {X Y Z : C.Obj} (g : C.Hom Y Z) :
    ∀ {d : Nat} (f : Fin d → C.Hom X Y),
      C.comp g (homSum C f) = homSum C (fun i => C.comp g (f i))
  | 0, _ => C.comp_zero g
  | _ + 1, f => by
    simp only [homSum]
    rw [C.comp_add, comp_homSum g (fun i => f i.succ)]

private lemma homSum_comp {C : AbCat} {X Y Z : C.Obj} (g : C.Hom X Y) :
    ∀ {d : Nat} (f : Fin d → C.Hom Y Z),
      C.comp (homSum C f) g = homSum C (fun i => C.comp (f i) g)
  | 0, _ => C.zero_comp g
  | _ + 1, f => by
    simp only [homSum]
    rw [C.add_comp, homSum_comp g (fun i => f i.succ)]

/-- Tuple morphism `W -> M^d` built from a family `c : Fin d -> Hom W M`. -/
private def tupleMor (C : AbCat) {W M : C.Obj} :
    ∀ {d : Nat}, (Fin d → C.Hom W M) → C.Hom W (finPow C M d)
  | 0, _ => C.zero W C.zeroObj
  | _ + 1, c =>
    C.add (C.comp (C.inl M _) (c ⟨0, by omega⟩))
      (C.comp (C.inr M _) (tupleMor C (fun i => c i.succ)))

private lemma evalMor_comp_tupleMor (C : AbCat) {W M N : C.Obj} :
    ∀ {d : Nat} (φ : Fin d → C.Hom M N) (c : Fin d → C.Hom W M),
      C.comp (evalMor C φ) (tupleMor C c) = homSum C (fun i => C.comp (φ i) (c i))
  | 0, _, _ => C.zero_comp _
  | d + 1, φ, c => by
    simp only [finPow, evalMor, tupleMor, homSum]
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [C.comp_assoc, ← C.comp_assoc (C.fst M _) (C.inl M _), C.fst_inl, C.id_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.fst M _) (C.inr M _), C.fst_inr, C.zero_comp, C.comp_zero]
    rw [add_zero]
    rw [C.comp_assoc, ← C.comp_assoc (C.snd M _) (C.inl M _), C.snd_inl, C.zero_comp, C.comp_zero]
    rw [C.zero_add]
    rw [C.comp_assoc, ← C.comp_assoc (C.snd M _) (C.inr M _), C.snd_inr, C.id_comp]
    rw [evalMor_comp_tupleMor C (fun i => φ i.succ) (fun i => c i.succ)]

/-- If every `M -> N` factors through `f : M₁ -> N`, then every `M^d -> N` factors through `f`. -/
private lemma lift_finPow {C : AbCat} {M M₁ N : C.Obj} {f : C.Hom M₁ N}
    (hlift : ∀ g : C.Hom M N, ∃ h : C.Hom M M₁, C.comp f h = g) :
    ∀ (d : Nat) (g : C.Hom (finPow C M d) N),
      ∃ h : C.Hom (finPow C M d) M₁, C.comp f h = g
  | 0, g => by
    dsimp only [finPow] at g ⊢
    refine ⟨C.zero C.zeroObj M₁, ?_⟩
    rw [C.comp_zero]
    exact (C.from_zeroObj_unique g).symm
  | d + 1, g => by
    dsimp only [finPow] at g ⊢
    obtain ⟨h₁, hh₁⟩ := hlift (C.comp g (C.inl M (finPow C M d)))
    obtain ⟨h₂, hh₂⟩ := lift_finPow hlift d (C.comp g (C.inr M (finPow C M d)))
    refine ⟨C.add (C.comp h₁ (C.fst M (finPow C M d))) (C.comp h₂ (C.snd M (finPow C M d))), ?_⟩
    rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc, hh₁, hh₂,
      C.comp_assoc, C.comp_assoc, ← C.comp_add, C.biproduct_id, C.comp_id]

private lemma inAdd_finPow (C : AbCat) (M : C.Obj) (d : Nat) : InAdd C M (finPow C M d) :=
  ⟨d, C.id _, C.id _, C.id_comp _⟩

private lemma inAdd_self (C : AbCat) (M : C.Obj) : InAdd C M M :=
  ⟨1, C.inl M C.zeroObj, C.fst M C.zeroObj, C.fst_inl M C.zeroObj⟩

private lemma inAdd_summand {C : AbCat} {M X Y : C.Obj}
    (hY : InAdd C M Y) (s : C.Hom X Y) (r : C.Hom Y X) (hrs : C.comp r s = C.id X) :
    InAdd C M X := by
  obtain ⟨d, sY, rY, hrY⟩ := hY
  refine ⟨d, C.comp sY s, C.comp r rY, ?_⟩
  rw [C.comp_assoc, ← C.comp_assoc rY sY s, hrY, C.id_comp, hrs]

/-! ## Part 1: Evaluation construction & generator surjectivity -/

private theorem evalMor_isRightApprox (C : AbCat) (M N : C.Obj) {d : Nat}
    (φ : Fin d → C.Hom M N) (hgen : EndGenerates C φ) :
    IsRightApprox C (InAdd C M) (evalMor C φ) := by
  refine ⟨inAdd_finPow C M d, ?_⟩
  have hliftM : ∀ g : C.Hom M N, ∃ h : C.Hom M (finPow C M d), C.comp (evalMor C φ) h = g := by
    intro g
    obtain ⟨c, hc⟩ := hgen g
    refine ⟨tupleMor C c, ?_⟩
    rw [evalMor_comp_tupleMor, ← hc]
  intro W g ⟨k, s, r, hrs⟩
  obtain ⟨h, hh⟩ := lift_finPow hliftM k (C.comp g r)
  refine ⟨C.comp h s, ?_⟩
  rw [← C.comp_assoc, hh, C.comp_assoc, hrs, C.comp_id]

private theorem generator_rightApprox_isEpi (C : AbCat) (M M₁ N : C.Obj)
    (f : C.Hom M₁ N) (hgen : IsGenerator C M) (happrox : IsRightApprox C (InAdd C M) f) :
    IsEpi f := by
  obtain ⟨M', e, hM', hepi⟩ := hgen N
  obtain ⟨h, hh⟩ := happrox.2 e hM'
  intro W a b hab
  apply hepi a b
  rw [← hh, ← C.comp_assoc, ← C.comp_assoc, hab]

/-! ## Part 2: Rigid-generator trick (no minimality needed!) -/

private lemma ext1_zeroObj (C : AbCat) (M : C.Obj) : Ext1Vanishes C M C.zeroObj := by
  intro E u _ _
  refine ⟨C.zero E C.zeroObj, ?_⟩
  rw [C.zero_comp]
  exact (C.to_zeroObj_unique (C.id C.zeroObj)).symm

private lemma ext1_biproduct {C : AbCat} {M A B : C.Obj}
    (hA : Ext1Vanishes C M A) (hB : Ext1Vanishes C M B) :
    Ext1Vanishes C M (C.biproduct A B) := by
  intro E u v hses
  obtain ⟨P₁, j₁, q₁, α₁, hses₁, hsq₁, _, _⟩ := C.pushout_ses (C.fst A B) hses
  obtain ⟨r₁, hr₁⟩ := hA hses₁
  obtain ⟨P₂, j₂, q₂, α₂, hses₂, hsq₂, _, _⟩ := C.pushout_ses (C.snd A B) hses
  obtain ⟨r₂, hr₂⟩ := hB hses₂
  refine ⟨C.add (C.comp (C.inl A B) (C.comp r₁ α₁)) (C.comp (C.inr A B) (C.comp r₂ α₂)), ?_⟩
  rw [C.add_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
    hsq₁, hsq₂, ← C.comp_assoc r₁ j₁, hr₁, C.id_comp,
    ← C.comp_assoc r₂ j₂, hr₂, C.id_comp, C.biproduct_id]

private lemma ext1_finPow {C : AbCat} {M : C.Obj} (hM : Ext1Vanishes C M M) :
    ∀ d : Nat, Ext1Vanishes C M (finPow C M d)
  | 0 => ext1_zeroObj C M
  | d + 1 => ext1_biproduct hM (ext1_finPow hM d)

private theorem ext1_inAdd (C : AbCat) (M M₁ : C.Obj)
    (hM : Ext1Vanishes C M M) (hM₁ : InAdd C M M₁) :
    Ext1Vanishes C M M₁ := by
  obtain ⟨d, s, r₀, hrs⟩ := hM₁
  intro E u v hses
  obtain ⟨P, j, q, α, hsesP, hsq, _, _⟩ := C.pushout_ses s hses
  obtain ⟨rP, hrP⟩ := ext1_finPow hM d hsesP
  refine ⟨C.comp r₀ (C.comp rP α), ?_⟩
  rw [C.comp_assoc, C.comp_assoc, hsq, ← C.comp_assoc rP j, hrP, C.id_comp, hrs]

private theorem rigid_rightApprox_ext1_kernel (C : AbCat) (M K M₁ N : C.Obj)
    (ι : C.Hom K M₁) (f : C.Hom M₁ N)
    (hM : Ext1Vanishes C M M) (hses : C.IsSES ι f) (happrox : IsRightApprox C (InAdd C M) f) :
    Ext1Vanishes C M K := by
  have hM₁ : Ext1Vanishes C M M₁ := ext1_inAdd C M M₁ hM happrox.1
  intro E u v huv
  obtain ⟨P, j, q, α, hsesP, hsq, _, huniv⟩ := C.pushout_ses ι huv
  obtain ⟨π, hπj, hπα⟩ := huniv f (C.ses_comp_zero hses)
  obtain ⟨r, hrj⟩ := hM₁ hsesP
  obtain ⟨s, hqs, hsplit⟩ := C.ses_retract_to_split hsesP r hrj
  obtain ⟨h, hfh⟩ := happrox.2 (C.comp π s) (inAdd_self C M)
  let r' : C.Hom P M₁ := C.add r (C.comp h q)
  have hfr' : C.comp f r' = π := by
    change C.comp f (C.add r (C.comp h q)) = π
    rw [C.comp_add, ← C.comp_assoc, hfh, ← hπj, C.comp_assoc, C.comp_assoc,
      ← C.comp_add, hsplit, C.comp_id]
  have hf_r'α : C.comp f (C.comp r' α) = C.zero E N := by
    rw [← C.comp_assoc, hfr', hπα]
  obtain ⟨t, ht⟩ := C.ses_ker_univ hses (C.comp r' α) hf_r'α
  refine ⟨t, ?_⟩
  apply C.ses_mono hses
  rw [← C.comp_assoc, ht, C.comp_assoc, hsq]
  change C.comp (C.add r (C.comp h q)) (C.comp j ι) = C.comp ι (C.id K)
  rw [C.add_comp, ← C.comp_assoc, hrj, C.id_comp, C.comp_assoc h q,
    ← C.comp_assoc q j, C.ses_comp_zero hsesP, C.zero_comp, C.comp_zero,
    add_zero, C.comp_id]

/-! ## Part 3: Wakamatsu's Lemma in full generality -/

private theorem wakamatsu_lemma (C : AbCat) (X : C.Obj → Prop) (K M₁ N : C.Obj)
    (ι : C.Hom K M₁) (f : C.Hom M₁ N)
    (hext : ExtClosed C X) (hses : C.IsSES ι f)
    (happrox : IsRightApprox C X f) (hmin : IsRightMinimal f) :
    ∀ W : C.Obj, X W → Ext1Vanishes C W K := by
  intro W hW E u v huv
  obtain ⟨P, j, q, α, hsesP, hsq, _, huniv⟩ := C.pushout_ses ι huv
  obtain ⟨π, hπj, hπα⟩ := huniv f (C.ses_comp_zero hses)
  have hPX : X P := hext hsesP happrox.1 hW
  obtain ⟨s, hfs⟩ := happrox.2 π hPX
  have hfsj : C.comp f (C.comp s j) = f := by
    rw [← C.comp_assoc, hfs, hπj]
  obtain ⟨g, hgsj, _⟩ := hmin (C.comp s j) hfsj
  let r : C.Hom P M₁ := C.comp g s
  have hrj : C.comp r j = C.id M₁ := by
    change C.comp (C.comp g s) j = C.id M₁
    rw [C.comp_assoc, hgsj]
  have hfg : C.comp f g = f := by
    have h1 : C.comp f (C.comp (C.comp s j) g) = C.comp f g := by
      rw [← C.comp_assoc, hfsj]
    have h2 : C.comp (C.comp s j) g = C.id M₁ := by
      obtain ⟨g', hg'l, hg'r⟩ := hmin (C.comp s j) hfsj
      have hgg' : g = g' := by
        calc g = C.comp g (C.id M₁) := (C.comp_id g).symm
          _ = C.comp g (C.comp (C.comp s j) g') := by rw [hg'r]
          _ = C.comp (C.comp g (C.comp s j)) g' := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.id M₁) g' := by rw [hgsj]
          _ = g' := C.id_comp g'
      rw [hgg', hg'r]
    rw [h2, C.comp_id] at h1
    exact h1.symm
  have hf_rα : C.comp f (C.comp r α) = C.zero E N := by
    change C.comp f (C.comp (C.comp g s) α) = C.zero E N
    rw [← C.comp_assoc, ← C.comp_assoc, hfg, hfs, hπα]
  obtain ⟨t, ht⟩ := C.ses_ker_univ hses (C.comp r α) hf_rα
  refine ⟨t, ?_⟩
  apply C.ses_mono hses
  rw [← C.comp_assoc, ht, C.comp_assoc, hsq, ← C.comp_assoc, hrj, C.id_comp, C.comp_id]

/-! ## Part 4: Kernel summand reduction & minimality criterion -/

private theorem kernel_summand_reduction (C : AbCat) (M M₀ M' N : C.Obj)
    (f : C.Hom (C.biproduct M₀ M') N)
    (happrox : IsRightApprox C (InAdd C M) f)
    (hker : C.comp f (C.inr M₀ M') = C.zero M' N) :
    IsRightApprox C (InAdd C M) (C.comp f (C.inl M₀ M')) ∧
    (IsRightMinimal f → IsIso (C.zero M' C.zeroObj)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨inAdd_summand happrox.1 (C.inl M₀ M') (C.fst M₀ M') (C.fst_inl M₀ M'), ?_⟩
    intro W g hW
    obtain ⟨h, hh⟩ := happrox.2 g hW
    refine ⟨C.comp (C.fst M₀ M') h, ?_⟩
    have hsplit : C.comp f (C.comp (C.inl M₀ M') (C.comp (C.fst M₀ M') h)) = C.comp f h := by
      have h1 : C.comp f (C.add (C.comp (C.inl M₀ M') (C.fst M₀ M'))
          (C.comp (C.inr M₀ M') (C.snd M₀ M'))) = f := by
        rw [C.biproduct_id, C.comp_id]
      rw [C.comp_add, ← C.comp_assoc f (C.inr M₀ M'), hker, C.zero_comp, add_zero] at h1
      rw [← C.comp_assoc (C.inl M₀ M'), ← C.comp_assoc f, h1]
    rw [C.comp_assoc, hsplit, hh]
  · intro hmin
    let e : C.Hom (C.biproduct M₀ M') (C.biproduct M₀ M') :=
      C.comp (C.inl M₀ M') (C.fst M₀ M')
    have hfe : C.comp f e = f := by
      have h1 : C.comp f (C.add e (C.comp (C.inr M₀ M') (C.snd M₀ M'))) = f := by
        rw [C.biproduct_id, C.comp_id]
      rw [C.comp_add, ← C.comp_assoc f (C.inr M₀ M'), hker, C.zero_comp, add_zero] at h1
      exact h1
    obtain ⟨g, hge, _⟩ := hmin e hfe
    have hidM' : C.id M' = C.zero M' M' := by
      calc C.id M' = C.comp (C.snd M₀ M') (C.inr M₀ M') := (C.snd_inr M₀ M').symm
        _ = C.comp (C.snd M₀ M') (C.comp (C.id _) (C.inr M₀ M')) := by rw [C.id_comp]
        _ = C.comp (C.snd M₀ M') (C.comp (C.comp g e) (C.inr M₀ M')) := by rw [hge]
        _ = C.comp (C.snd M₀ M') (C.comp g (C.comp e (C.inr M₀ M'))) := by rw [C.comp_assoc]
        _ = C.comp (C.snd M₀ M') (C.comp g (C.comp (C.inl M₀ M') (C.comp (C.fst M₀ M') (C.inr M₀ M')))) := by
              rw [C.comp_assoc]
        _ = C.zero M' M' := by
              rw [C.fst_inr, C.comp_zero, C.comp_zero, C.comp_zero]
    refine ⟨C.zero C.zeroObj M', ?_, ?_⟩
    · rw [C.zero_comp, hidM']
    · rw [C.zero_comp]
      exact (C.to_zeroObj_unique (C.id C.zeroObj)).symm

/-! ## Part 5: Concrete finite-dimensional `F_2[x]/(x^2)`-module category (zero `Classical.choice`) -/

private def findInList {α : Type} (pred : α → Bool) :
    ∀ (l : List α), (∃ a ∈ l, pred a = true) → { a : α // pred a = true }
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; cases hm)
  | a :: t, h =>
    if hp : pred a = true then ⟨a, hp⟩
    else findInList pred t (by
      rcases h with ⟨x, hx, hpx⟩
      cases hx with
      | head => exact False.elim (hp hpx)
      | tail _ hxt => exact ⟨x, hxt, hpx⟩)

/-- Finite-dimensional `F_2[x]/(x^2)`-module with explicit finite enumeration and decidable equality. -/
private structure FinDualMod where
  V : Type
  zero : V
  add : V → V → V
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  act : V → V
  act_zero : act zero = zero
  act_add : ∀ a b, act (add a b) = add (act a) (act b)
  act_sq : ∀ a, act (act a) = zero
  enum : List V
  mem_enum : ∀ v, v ∈ enum
  decEq : DecidableEq V

private lemma FinDualMod.add_zero (X : FinDualMod) (a : X.V) : X.add a X.zero = a := by
  rw [X.add_comm, X.zero_add]

private lemma FinDualMod.eq_of_add_eq_zero (X : FinDualMod) {a b : X.V}
    (h : X.add a b = X.zero) : a = b := by
  calc a = X.add a X.zero := (X.add_zero a).symm
    _ = X.add a (X.add b b) := by rw [X.add_self]
    _ = X.add (X.add a b) b := (X.add_assoc a b b).symm
    _ = X.add X.zero b := by rw [h]
    _ = b := X.zero_add b

private structure FinDualHom (X Y : FinDualMod) where
  fn : X.V → Y.V
  map_zero : fn X.zero = Y.zero
  map_add : ∀ a b, fn (X.add a b) = Y.add (fn a) (fn b)
  map_act : ∀ a, fn (X.act a) = Y.act (fn a)

private lemma FinDualHom.ext {X Y : FinDualMod} {f g : FinDualHom X Y}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  rcases f with ⟨fn₁, _, _, _⟩
  rcases g with ⟨fn₂, _, _, _⟩
  have hf : fn₁ = fn₂ := funext h
  subst hf
  rfl

private def finDualZero : FinDualMod where
  V := Unit
  zero := ()
  add _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_self _ := rfl
  act _ := ()
  act_zero := rfl
  act_add _ _ := rfl
  act_sq _ := rfl
  enum := [()]
  mem_enum x := by cases x; exact List.Mem.head _
  decEq := inferInstance

private def finDualProd (X Y : FinDualMod) : FinDualMod where
  V := X.V × Y.V
  zero := (X.zero, Y.zero)
  add p q := (X.add p.1 q.1, Y.add p.2 q.2)
  add_assoc a b c := Prod.ext (X.add_assoc _ _ _) (Y.add_assoc _ _ _)
  add_comm a b := Prod.ext (X.add_comm _ _) (Y.add_comm _ _)
  zero_add a := Prod.ext (X.zero_add _) (Y.zero_add _)
  add_self a := Prod.ext (X.add_self _) (Y.add_self _)
  act p := (X.act p.1, Y.act p.2)
  act_zero := Prod.ext X.act_zero Y.act_zero
  act_add a b := Prod.ext (X.act_add _ _) (Y.act_add _ _)
  act_sq a := Prod.ext (X.act_sq _) (Y.act_sq _)
  enum := X.enum.flatMap (fun x => Y.enum.map (fun y => (x, y)))
  mem_enum p := by
    rw [List.mem_flatMap]
    exact ⟨p.1, X.mem_enum p.1, List.mem_map.mpr ⟨p.2, Y.mem_enum p.2, rfl⟩⟩
  decEq := fun a b => by
    letI := X.decEq
    letI := Y.decEq
    exact inferInstanceAs (Decidable (a = b))

/-- Exactness of `0 -> K --u--> E --v--> N -> 0` in `FinDualMod`. -/
private def FinDualSES {K E N : FinDualMod} (u : FinDualHom K E) (v : FinDualHom E N) : Prop :=
  (∀ k₁ k₂, u.fn k₁ = u.fn k₂ → k₁ = k₂) ∧
  (∀ n, ∃ e, v.fn e = n) ∧
  (∀ k, v.fn (u.fn k) = N.zero) ∧
  (∀ e, v.fn e = N.zero → ∃ k, u.fn k = e)

/-- Equivalence relation on `E × L` defining the pushout of `u : K -> E` along `g : K -> L`. -/
private def pushoutRel {K E L : FinDualMod} (u : FinDualHom K E) (g : FinDualHom K L)
    (p q : E.V × L.V) : Prop :=
  ∃ k : K.V, E.add p.1 q.1 = u.fn k ∧ L.add p.2 q.2 = g.fn k

private def pushoutSetoid {K E L : FinDualMod} (u : FinDualHom K E) (g : FinDualHom K L) :
    Setoid (E.V × L.V) where
  r := pushoutRel u g
  iseqv := {
    refl := fun p => ⟨K.zero, by rw [E.add_self, u.map_zero], by rw [L.add_self, g.map_zero]⟩
    symm := fun ⟨k, h1, h2⟩ => ⟨k, by rw [E.add_comm, h1], by rw [L.add_comm, h2]⟩
    trans := fun {a b c} ⟨k₁, h1e, h1l⟩ ⟨k₂, h2e, h2l⟩ =>
      ⟨K.add k₁ k₂,
        by
          rw [u.map_add, ← h1e, ← h2e, E.add_assoc, ← E.add_assoc b.1 b.1 c.1,
            E.add_self, E.zero_add],
        by
          rw [g.map_add, ← h1l, ← h2l, L.add_assoc, ← L.add_assoc b.2 b.2 c.2,
            L.add_self, L.zero_add]⟩
  }

private def pushoutMod {K E L : FinDualMod} (u : FinDualHom K E) (g : FinDualHom K L) :
    FinDualMod where
  V := Quotient (pushoutSetoid u g)
  zero := Quotient.mk (pushoutSetoid u g) (E.zero, L.zero)
  add := Quotient.lift₂
    (fun p q => Quotient.mk (pushoutSetoid u g) (E.add p.1 q.1, L.add p.2 q.2))
    (fun p₁ q₁ p₂ q₂ ⟨k₁, h1e, h1l⟩ ⟨k₂, h2e, h2l⟩ => by
      apply Quotient.sound
      refine ⟨K.add k₁ k₂, ?_, ?_⟩
      · rw [u.map_add, ← h1e, ← h2e, E.add_assoc, ← E.add_assoc q₁.1 p₂.1 q₂.1,
          E.add_comm q₁.1 p₂.1, E.add_assoc p₂.1 q₁.1 q₂.1, ← E.add_assoc]
      · rw [g.map_add, ← h1l, ← h2l, L.add_assoc, ← L.add_assoc q₁.2 p₂.2 q₂.2,
          L.add_comm q₁.2 p₂.2, L.add_assoc p₂.2 q₁.2 q₂.2, ← L.add_assoc])
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
    apply congrArg (Quotient.mk (pushoutSetoid u g))
    exact Prod.ext (E.add_assoc _ _ _) (L.add_assoc _ _ _)
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    apply congrArg (Quotient.mk (pushoutSetoid u g))
    exact Prod.ext (E.add_comm _ _) (L.add_comm _ _)
  zero_add a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply congrArg (Quotient.mk (pushoutSetoid u g))
    exact Prod.ext (E.zero_add _) (L.zero_add _)
  add_self a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply congrArg (Quotient.mk (pushoutSetoid u g))
    exact Prod.ext (E.add_self _) (L.add_self _)
  act := Quotient.lift
    (fun p => Quotient.mk (pushoutSetoid u g) (E.act p.1, L.act p.2))
    (fun p q ⟨k, he, hl⟩ => by
      apply Quotient.sound
      exact ⟨K.act k, by rw [← E.act_add, he, u.map_act], by rw [← L.act_add, hl, g.map_act]⟩)
  act_zero := by
    apply congrArg (Quotient.mk (pushoutSetoid u g))
    exact Prod.ext E.act_zero L.act_zero
  act_add a b := by
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    apply congrArg (Quotient.mk (pushoutSetoid u g))
    exact Prod.ext (E.act_add _ _) (L.act_add _ _)
  act_sq a := by
    refine Quotient.inductionOn a (fun p => ?_)
    apply congrArg (Quotient.mk (pushoutSetoid u g))
    exact Prod.ext (E.act_sq _) (L.act_sq _)
  enum := (E.enum.flatMap (fun e => L.enum.map (fun l => Quotient.mk (pushoutSetoid u g) (e, l))))
  mem_enum x := by
    refine Quotient.inductionOn x (fun p => ?_)
    rw [List.mem_flatMap]
    exact ⟨p.1, E.mem_enum p.1, List.mem_map.mpr ⟨p.2, L.mem_enum p.2, rfl⟩⟩
  decEq := fun a b => by
    letI := E.decEq
    letI := L.decEq
    have hdec : ∀ p q : E.V × L.V, Decidable (pushoutRel u g p q) := fun p q =>
      if h : K.enum.any (fun k => decide (E.add p.1 q.1 = u.fn k ∧ L.add p.2 q.2 = g.fn k)) = true then
        isTrue (by
          rw [List.any_eq_true] at h
          rcases h with ⟨k, _, hk⟩
          rw [decide_eq_true_eq] at hk
          exact ⟨k, hk⟩)
      else
        isFalse (fun ⟨k, hk⟩ => h (by
          rw [List.any_eq_true]
          exact ⟨k, K.mem_enum k, decide_eq_true_eq.mpr hk⟩))
    let hlift : Quotient (pushoutSetoid u g) → Quotient (pushoutSetoid u g) → Bool :=
      Quotient.lift₂ (fun p q => @decide (pushoutRel u g p q) (hdec p q))
        (fun p₁ q₁ p₂ q₂ hp hq => by
          have hiff : pushoutRel u g p₁ q₁ ↔ pushoutRel u g p₂ q₂ :=
            ⟨fun h => (pushoutSetoid u g).iseqv.trans ((pushoutSetoid u g).iseqv.symm hp)
                ((pushoutSetoid u g).iseqv.trans h hq),
             fun h => (pushoutSetoid u g).iseqv.trans hp
                ((pushoutSetoid u g).iseqv.trans h ((pushoutSetoid u g).iseqv.symm hq))⟩
          cases h1 : @decide (pushoutRel u g p₁ q₁) (hdec p₁ q₁) <;>
          cases h2 : @decide (pushoutRel u g p₂ q₂) (hdec p₂ q₂)
          · rfl
          · exfalso
            have h2' : pushoutRel u g p₂ q₂ := of_decide_eq_true h2
            have h1' : ¬pushoutRel u g p₁ q₁ := of_decide_eq_false h1
            exact h1' (hiff.mpr h2')
          · exfalso
            have h1' : pushoutRel u g p₁ q₁ := of_decide_eq_true h1
            have h2' : ¬pushoutRel u g p₂ q₂ := of_decide_eq_false h2
            exact h2' (hiff.mp h1')
          · rfl)
    if hb : hlift a b = true then
      exact isTrue (by
        refine Quotient.inductionOn₂ a b (fun p q h => ?_) hb
        exact Quotient.sound (@of_decide_eq_true (pushoutRel u g p q) (hdec p q) h))
    else
      exact isFalse (fun hab => hb (by
        subst hab
        refine Quotient.inductionOn a (fun p => ?_)
        exact @decide_eq_true (pushoutRel u g p p) (hdec p p) ((pushoutSetoid u g).iseqv.refl p)))

/-- The concrete abelian category of finite-dimensional `F_2[x]/(x^2)`-modules. -/
private def finDualAbCat : AbCat where
  Obj := FinDualMod
  Hom := FinDualHom
  id X := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ => rfl⟩
  comp g f := ⟨fun x => g.fn (f.fn x),
    by rw [f.map_zero, g.map_zero],
    fun a b => by rw [f.map_add, g.map_add],
    fun a => by rw [f.map_act, g.map_act]⟩
  zero X Y := ⟨fun _ => Y.zero, rfl, fun _ _ => (Y.zero_add Y.zero).symm, fun _ => Y.act_zero.symm⟩
  add {_ Y} f g := ⟨fun x => Y.add (f.fn x) (g.fn x),
    by rw [f.map_zero, g.map_zero, Y.zero_add],
    fun a b => by
      rw [f.map_add, g.map_add, Y.add_assoc, ← Y.add_assoc (f.fn b),
        Y.add_comm (f.fn b) (g.fn a), Y.add_assoc (g.fn a), ← Y.add_assoc],
    fun a => by rw [f.map_act, g.map_act, Y.act_add]⟩
  neg f := f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  add_assoc {_ Y} _ _ _ := FinDualHom.ext (fun _ => Y.add_assoc _ _ _)
  add_comm {_ Y} _ _ := FinDualHom.ext (fun _ => Y.add_comm _ _)
  zero_add {_ Y} _ := FinDualHom.ext (fun _ => Y.zero_add _)
  add_neg {_ Y} _ := FinDualHom.ext (fun _ => Y.add_self _)
  comp_zero f := FinDualHom.ext (fun _ => f.map_zero)
  zero_comp _ := rfl
  comp_add h _ _ := FinDualHom.ext (fun _ => h.map_add _ _)
  add_comp _ _ _ := rfl
  zeroObj := finDualZero
  to_zeroObj_unique _ := FinDualHom.ext (fun _ => rfl)
  from_zeroObj_unique f := FinDualHom.ext (fun x => by cases x; exact f.map_zero)
  biproduct := finDualProd
  inl X Y := ⟨fun x => (x, Y.zero), rfl,
    fun _ _ => Prod.ext rfl (Y.zero_add Y.zero).symm,
    fun _ => Prod.ext rfl Y.act_zero.symm⟩
  inr X Y := ⟨fun y => (X.zero, y), rfl,
    fun _ _ => Prod.ext (X.zero_add X.zero).symm rfl,
    fun _ => Prod.ext X.act_zero.symm rfl⟩
  fst X Y := ⟨fun p => p.1, rfl, fun _ _ => rfl, fun _ => rfl⟩
  snd X Y := ⟨fun p => p.2, rfl, fun _ _ => rfl, fun _ => rfl⟩
  fst_inl _ _ := rfl
  snd_inr _ _ := rfl
  fst_inr _ _ := rfl
  snd_inl _ _ := rfl
  biproduct_id X Y := FinDualHom.ext (fun p =>
    Prod.ext (X.add_zero p.1) (Y.zero_add p.2))
  IsSES := FinDualSES
  ses_mono := fun {_ _ _ _ _} hses {_} a b hab => FinDualHom.ext (fun w =>
    hses.1 (a.fn w) (b.fn w) (congrArg (fun φ => φ.fn w) hab))
  ses_epi := fun {_ _ _ _ _} hses {_} a b hab => FinDualHom.ext (fun n => by
    obtain ⟨e, he⟩ := hses.2.1 n
    rw [← he]
    exact congrArg (fun φ => φ.fn e) hab)
  ses_comp_zero hses := FinDualHom.ext (fun k => hses.2.2.1 k)
  ses_ker_univ {K E N} {u v} hses {W} h hv := by
    let _ := E.decEq
    have hex : ∀ w : W.V, ∃ k ∈ K.enum, decide (u.fn k = h.fn w) = true := fun w => by
      obtain ⟨k, hk⟩ := hses.2.2.2 (h.fn w) (congrArg (fun φ => φ.fn w) hv)
      exact ⟨k, K.mem_enum k, decide_eq_true hk⟩
    let tfn : W.V → K.V := fun w => (findInList (fun k => decide (u.fn k = h.fn w)) K.enum (hex w)).val
    have ht_spec : ∀ w, u.fn (tfn w) = h.fn w := fun w =>
      of_decide_eq_true (findInList (fun k => decide (u.fn k = h.fn w)) K.enum (hex w)).property
    refine ⟨⟨tfn, ?_, ?_, ?_⟩, FinDualHom.ext ht_spec⟩
    · apply hses.1
      rw [ht_spec, h.map_zero, u.map_zero]
    · intro a b
      apply hses.1
      rw [ht_spec, h.map_add, u.map_add, ht_spec, ht_spec]
    · intro a
      apply hses.1
      rw [ht_spec, h.map_act, u.map_act, ht_spec]
  pushout_ses {K E X L} {u v} g hses := by
    let P := pushoutMod u g
    let j : FinDualHom L P := ⟨fun l => Quotient.mk (pushoutSetoid u g) (E.zero, l),
      rfl,
      fun a b => by
        apply congrArg (Quotient.mk (pushoutSetoid u g))
        exact Prod.ext (E.zero_add E.zero).symm rfl,
      fun a => by
        apply congrArg (Quotient.mk (pushoutSetoid u g))
        exact Prod.ext E.act_zero.symm rfl⟩
    let q : FinDualHom P X := ⟨
      Quotient.lift (fun p => v.fn p.1) (fun p₁ p₂ ⟨k, he, _⟩ => by
        apply X.eq_of_add_eq_zero
        rw [← v.map_add, he, hses.2.2.1 k]),
      v.map_zero,
      fun a b => Quotient.inductionOn₂ a b (fun p₁ p₂ => v.map_add p₁.1 p₂.1),
      fun a => Quotient.inductionOn a (fun p => v.map_act p.1)⟩
    let α : FinDualHom E P := ⟨fun e => Quotient.mk (pushoutSetoid u g) (e, L.zero),
      rfl,
      fun a b => by
        apply congrArg (Quotient.mk (pushoutSetoid u g))
        exact Prod.ext rfl (L.zero_add L.zero).symm,
      fun a => by
        apply congrArg (Quotient.mk (pushoutSetoid u g))
        exact Prod.ext rfl L.act_zero.symm⟩
    refine ⟨P, j, q, α, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · -- j injective
      intro l₁ l₂ hjl
      obtain ⟨k, he, hl⟩ := Quotient.exact hjl
      rw [E.zero_add] at he
      have hk : k = K.zero := hses.1 k K.zero (by rw [← he, u.map_zero])
      rw [hk, g.map_zero] at hl
      exact L.eq_of_add_eq_zero hl
    · -- q surjective
      intro x
      obtain ⟨e, he⟩ := hses.2.1 x
      exact ⟨Quotient.mk (pushoutSetoid u g) (e, L.zero), he⟩
    · -- q ∘ j = 0
      intro l
      exact v.map_zero
    · -- ker q ⊆ im j
      intro p hp
      refine Quotient.inductionOn p (fun pair hpair => ?_) hp
      obtain ⟨k, hk⟩ := hses.2.2.2 pair.1 hpair
      refine ⟨L.add pair.2 (g.fn k), ?_⟩
      apply Quotient.sound
      refine ⟨k, ?_, ?_⟩
      · rw [E.zero_add, hk]
      · rw [L.add_comm (L.add pair.2 (g.fn k)) pair.2, ← L.add_assoc, L.add_self, L.zero_add]
    · -- α ∘ u = j ∘ g
      apply FinDualHom.ext
      intro k
      apply Quotient.sound
      exact ⟨k, by rw [E.add_zero], by rw [L.zero_add]⟩
    · -- q ∘ α = v
      exact FinDualHom.ext (fun _ => rfl)
    · -- universal property
      intro N f hfg
      refine ⟨⟨
        Quotient.lift (fun p => f.fn p.2) (fun p₁ p₂ ⟨k, _, hl⟩ => by
          apply N.eq_of_add_eq_zero
          rw [← f.map_add, hl]
          exact congrArg (fun φ => φ.fn k) hfg),
        f.map_zero,
        fun a b => Quotient.inductionOn₂ a b (fun p₁ p₂ => f.map_add p₁.2 p₂.2),
        fun a => Quotient.inductionOn a (fun p => f.map_act p.2)⟩,
        FinDualHom.ext (fun _ => rfl),
        FinDualHom.ext (fun _ => f.map_zero)⟩
  ses_retract_to_split {A P B} {j q} hses r hrj := by
    let _ := B.decEq
    let _ := A.decEq
    have hex : ∀ b : B.V, ∃ p ∈ P.enum, decide (q.fn p = b ∧ r.fn p = A.zero) = true := fun b => by
      obtain ⟨p₀, hp₀⟩ := hses.2.1 b
      let p := P.add p₀ (j.fn (r.fn p₀))
      refine ⟨p, P.mem_enum p, decide_eq_true ⟨?_, ?_⟩⟩
      · rw [q.map_add, hp₀, hses.2.2.1, B.add_zero]
      · rw [r.map_add, congrArg (fun φ => φ.fn (r.fn p₀)) hrj, A.add_self]
    let sfn : B.V → P.V := fun b =>
      (findInList (fun p => decide (q.fn p = b ∧ r.fn p = A.zero)) P.enum (hex b)).val
    have hs_spec : ∀ b, q.fn (sfn b) = b ∧ r.fn (sfn b) = A.zero := fun b =>
      of_decide_eq_true
        (findInList (fun p => decide (q.fn p = b ∧ r.fn p = A.zero)) P.enum (hex b)).property
    have huniq : ∀ p₁ p₂ : P.V, q.fn p₁ = q.fn p₂ → r.fn p₁ = r.fn p₂ → p₁ = p₂ := by
      intro p₁ p₂ hq hr
      have hq0 : q.fn (P.add p₁ p₂) = B.zero := by rw [q.map_add, hq, B.add_self]
      obtain ⟨a, ha⟩ := hses.2.2.2 _ hq0
      have ha0 : a = A.zero := by
        have h1 : r.fn (j.fn a) = a := congrArg (fun φ => φ.fn a) hrj
        rw [← h1, ha, r.map_add, hr, A.add_self]
      rw [ha0, j.map_zero] at ha
      exact P.eq_of_add_eq_zero ha.symm
    let s : FinDualHom B P := ⟨sfn,
      huniq (sfn B.zero) P.zero
        (by rw [(hs_spec B.zero).1, q.map_zero])
        (by rw [(hs_spec B.zero).2, r.map_zero]),
      fun b₁ b₂ => huniq (sfn (B.add b₁ b₂)) (P.add (sfn b₁) (sfn b₂))
        (by rw [(hs_spec _).1, q.map_add, (hs_spec b₁).1, (hs_spec b₂).1])
        (by rw [(hs_spec _).2, r.map_add, (hs_spec b₁).2, (hs_spec b₂).2, A.zero_add]),
      fun b => huniq (sfn (B.act b)) (P.act (sfn b))
        (by rw [(hs_spec _).1, q.map_act, (hs_spec b).1])
        (by rw [(hs_spec _).2, r.map_act, (hs_spec b).2, A.act_zero])⟩
    refine ⟨s, FinDualHom.ext (fun b => (hs_spec b).1), FinDualHom.ext (fun p => ?_)⟩
    apply huniq
    · change q.fn (P.add (j.fn (r.fn p)) (sfn (q.fn p))) = q.fn p
      rw [q.map_add, hses.2.2.1, B.zero_add, (hs_spec _).1]
    · change r.fn (P.add (j.fn (r.fn p)) (sfn (q.fn p))) = r.fn p
      rw [r.map_add, congrArg (fun φ => φ.fn (r.fn p)) hrj, (hs_spec _).2, A.add_zero]

/-- Regular `F_2[x]/(x^2)`-module `A = Bool × Bool` with `act (a, b) = (false, a)`. -/
private def regMod : FinDualMod where
  V := Bool × Bool
  zero := (false, false)
  add p q := (xor p.1 q.1, xor p.2 q.2)
  add_assoc a b c := by cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> cases c.1 <;> cases c.2 <;> rfl
  add_comm a b := by cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> rfl
  zero_add a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_self a := by cases a.1 <;> cases a.2 <;> rfl
  act p := (false, p.1)
  act_zero := rfl
  act_add a b := by cases a.1 <;> cases b.1 <;> rfl
  act_sq _ := rfl
  enum := [(false, false), (false, true), (true, false), (true, true)]
  mem_enum p := by
    cases p with
    | mk a b => cases a <;> cases b <;> simp
  decEq := inferInstance

/-- Simple `F_2[x]/(x^2)`-module `S = Bool` with trivial `act`. -/
private def simpleMod : FinDualMod where
  V := Bool
  zero := false
  add := xor
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_self a := by cases a <;> rfl
  act _ := false
  act_zero := rfl
  act_add _ _ := rfl
  act_sq _ := rfl
  enum := [false, true]
  mem_enum b := by cases b <;> simp
  decEq := inferInstance

/-- `regMod` is projective in `finDualAbCat`, hence `Ext^1(A, Y) = 0` for all `Y`. -/
private lemma regMod_ext1_all (Y : FinDualMod) : Ext1Vanishes finDualAbCat regMod Y := by
  intro E u v hses
  change FinDualMod at E
  change FinDualHom Y E at u
  change FinDualHom E regMod at v
  change FinDualSES u v at hses
  obtain ⟨e, he⟩ := hses.2.1 (true, false)
  let s : FinDualHom regMod E := {
    fn := fun p => E.add (if p.1 then e else E.zero) (if p.2 then E.act e else E.zero)
    map_zero := E.zero_add E.zero
    map_add := fun a b => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [regMod, E.zero_add, E.add_zero, E.add_self]
      · exact E.add_comm e (E.act e)
      · rw [E.add_comm e (E.act e), ← E.add_assoc, E.add_self, E.zero_add]
      · rw [← E.add_assoc, E.add_self, E.zero_add]
      · rw [E.add_assoc, E.add_self, E.add_zero]
      · rw [E.add_comm e (E.act e), E.add_assoc, E.add_self, E.add_zero]
    map_act := fun a => by
      rcases a with ⟨a1, a2⟩
      cases a1 <;> cases a2 <;>
      simp [regMod, E.zero_add, E.add_zero, E.act_zero, E.act_add, E.act_sq]
  }
  have hvs : ∀ p : Bool × Bool, v.fn (s.fn p) = p := fun p => by
    rcases p with ⟨p1, p2⟩
    cases p1 <;> cases p2 <;>
    simp [s, E.zero_add, E.add_zero, v.map_zero, v.map_add, v.map_act, he] <;>
    rfl
  let _ := E.decEq
  have hex : ∀ x : E.V, ∃ y ∈ Y.enum, decide (u.fn y = E.add x (s.fn (v.fn x))) = true := fun x => by
    have hv0 : v.fn (E.add x (s.fn (v.fn x))) = (false, false) := by
      rw [v.map_add, hvs (v.fn x), regMod.add_self]
      rfl
    obtain ⟨y, hy⟩ := hses.2.2.2 _ hv0
    exact ⟨y, Y.mem_enum y, decide_eq_true hy⟩
  let rfn : E.V → Y.V := fun x =>
    (findInList (fun y => decide (u.fn y = E.add x (s.fn (v.fn x)))) Y.enum (hex x)).val
  have hr_spec : ∀ x, u.fn (rfn x) = E.add x (s.fn (v.fn x)) := fun x =>
    of_decide_eq_true
      (findInList (fun y => decide (u.fn y = E.add x (s.fn (v.fn x)))) Y.enum (hex x)).property
  refine ⟨⟨rfn, ?_, ?_, ?_⟩, FinDualHom.ext (fun y => ?_)⟩
  · apply hses.1
    rw [hr_spec, v.map_zero, s.map_zero, E.zero_add, u.map_zero]
  · intro a b
    apply hses.1
    rw [hr_spec, v.map_add, s.map_add, u.map_add, hr_spec, hr_spec,
      E.add_assoc, ← E.add_assoc b (s.fn (v.fn a)), E.add_comm b (s.fn (v.fn a)),
      E.add_assoc (s.fn (v.fn a)), ← E.add_assoc]
  · intro a
    apply hses.1
    rw [u.map_act, hr_spec, hr_spec, E.act_add, v.map_act, s.map_act]
  · apply hses.1
    change u.fn (rfn (u.fn y)) = u.fn y
    rw [hr_spec, hses.2.2.1, s.map_zero, E.add_zero]

/-- `simpleMod` has a non-split self-extension `0 -> S -> A -> S -> 0`, so `¬Ext^1(S, S) = 0`. -/
private lemma simpleMod_not_ext1 : ¬Ext1Vanishes finDualAbCat simpleMod simpleMod := by
  intro hExt
  let u : FinDualHom simpleMod regMod := ⟨fun b => (false, b), rfl,
    fun a b => by cases a <;> cases b <;> rfl,
    fun a => by cases a <;> rfl⟩
  let v : FinDualHom regMod simpleMod := ⟨fun p => p.1, rfl,
    fun _ _ => rfl, fun _ => rfl⟩
  have hses : FinDualSES u v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b₁ b₂ h; exact congrArg Prod.snd h
    · intro b; exact ⟨(b, false), rfl⟩
    · intro _; rfl
    · intro p hp; exact ⟨p.2, Prod.ext hp.symm rfl⟩
  obtain ⟨r, hru⟩ := hExt hses
  have hr1 : r.fn (false, true) = true := congrArg (fun φ => φ.fn true) hru
  have hact : r.fn (regMod.act (true, false)) = simpleMod.act (r.fn (true, false)) :=
    r.map_act (true, false)
  change r.fn (false, true) = false at hact
  rw [hr1] at hact
  cases hact

private theorem concrete_quiver_witness :
    ∃ (C : AbCat) (A S K₁ : C.Obj) (ι₁ : C.Hom K₁ (C.biproduct A A))
      (f₁ : C.Hom (C.biproduct A A) S)
      (K₂ : C.Obj) (ι₂ : C.Hom K₂ S) (f₂ : C.Hom S C.zeroObj),
      Ext1Vanishes C A A ∧
      C.IsSES ι₁ f₁ ∧ IsRightApprox C (InAdd C A) f₁ ∧ ¬IsRightMinimal f₁ ∧
      IsEpi f₁ ∧ Ext1Vanishes C A K₁ ∧
      ¬Ext1Vanishes C S S ∧
      C.IsSES ι₂ f₂ ∧ IsRightApprox C (InAdd C S) f₂ ∧ ¬Ext1Vanishes C S K₂ := by
  let A := regMod
  let S := simpleMod
  let K₁ := finDualProd S A
  let ι₁ : FinDualHom K₁ (finDualProd A A) := {
    fn := fun p => ((false, p.1), p.2)
    map_zero := rfl
    map_add := fun a b => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases a1 <;> cases b1 <;> rfl
    map_act := fun a => by cases a.1 <;> rfl
  }
  let f₁ : FinDualHom (finDualProd A A) S := {
    fn := fun p => p.1.1
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_act := fun _ => rfl
  }
  have hses₁ : FinDualSES ι₁ f₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q h
      exact Prod.ext (congrArg (fun x => x.1.2) h) (congrArg (fun x => x.2) h)
    · intro b
      exact ⟨((b, false), (false, false)), rfl⟩
    · intro _
      rfl
    · intro p hp
      exact ⟨(p.1.2, p.2), Prod.ext (Prod.ext hp.symm rfl) rfl⟩
  have happrox₁ : IsRightApprox finDualAbCat (InAdd finDualAbCat A) f₁ := by
    have hA2 : InAdd finDualAbCat A (finDualProd A A) :=
      ⟨2,
        ⟨fun p => (p.1, (p.2, ())), rfl, fun _ _ => rfl, fun _ => rfl⟩,
        ⟨fun p => (p.1, p.2.1), rfl, fun _ _ => rfl, fun _ => rfl⟩,
        rfl⟩
    refine ⟨hA2, ?_⟩
    have hliftA : ∀ g : FinDualHom A S, ∃ h : FinDualHom A (finDualProd A A),
        finDualAbCat.comp f₁ h = g := by
      intro g
      let c : Bool := g.fn (true, false)
      have hg_act : g.fn (false, true) = false := by
        have h := g.map_act (true, false)
        exact h
      refine ⟨⟨fun p => ((if c then p else (false, false)), (false, false)),
        by cases c <;> rfl,
        fun a b => by cases c <;> rfl,
        fun a => by cases c <;> rfl⟩, FinDualHom.ext (fun p => ?_)⟩
      change (if c then p else (false, false)).1 = g.fn p
      cases p with
      | mk a b =>
        have hdecomp : (a, b) = A.add (if a then (true, false) else (false, false))
            (if b then (false, true) else (false, false)) := by
          cases a <;> cases b <;> rfl
        have hg0 : g.fn (false, false) = false := g.map_zero
        rw [hdecomp, g.map_add]
        cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, hg0, hg_act] <;>
        cases hc : g.fn (true, false) <;> simp [c, hc] <;> rfl
    intro W g ⟨d, s, r, hrs⟩
    obtain ⟨h, hh⟩ := lift_finPow hliftA d (finDualAbCat.comp g r)
    refine ⟨finDualAbCat.comp h s, ?_⟩
    calc finDualAbCat.comp f₁ (finDualAbCat.comp h s)
        = finDualAbCat.comp (finDualAbCat.comp f₁ h) s := rfl
      _ = finDualAbCat.comp (finDualAbCat.comp g r) s := by rw [hh]
      _ = finDualAbCat.comp g (finDualAbCat.comp r s) := rfl
      _ = g := by rw [hrs]; rfl
  have hnotmin₁ : ¬IsRightMinimal (C := finDualAbCat) f₁ := by
    intro hmin
    let proj : FinDualHom (finDualProd A A) (finDualProd A A) :=
      ⟨fun p => (p.1, (false, false)), rfl, fun _ _ => rfl, fun _ => rfl⟩
    have hfp : finDualAbCat.comp f₁ proj = f₁ := rfl
    obtain ⟨g, hgp, _⟩ := hmin proj hfp
    have h1 := congrArg (fun φ => φ.fn ((false, false), (true, false))) hgp
    have h2 : g.fn ((false, false), (false, false)) = ((false, false), (false, false)) := g.map_zero
    change g.fn ((false, false), (false, false)) = ((false, false), (true, false)) at h1
    rw [h2] at h1
    cases congrArg (fun x => x.2.1) h1
  have hepi₁ : IsEpi (C := finDualAbCat) f₁ := finDualAbCat.ses_epi hses₁
  let ι₂ : FinDualHom S S := finDualAbCat.id S
  let f₂ : FinDualHom S finDualZero := finDualAbCat.zero S finDualZero
  have hses₂ : FinDualSES ι₂ f₂ :=
    ⟨fun _ _ h => h, fun u => by cases u; exact ⟨false, rfl⟩, fun _ => rfl, fun e _ => ⟨e, rfl⟩⟩
  have happrox₂ : IsRightApprox finDualAbCat (InAdd finDualAbCat S) f₂ :=
    ⟨inAdd_self finDualAbCat S, fun {W} g _ => ⟨finDualAbCat.zero W S, FinDualHom.ext (fun _ => rfl)⟩⟩
  exact ⟨finDualAbCat, A, S, K₁, ι₁, f₁, S, ι₂, f₂,
    regMod_ext1_all A, hses₁, happrox₁, hnotmin₁, hepi₁, regMod_ext1_all K₁,
    simpleMod_not_ext1, hses₂, happrox₂, simpleMod_not_ext1⟩

/-! ## Assembly of `main` -/

theorem main_proof : type_of% @OMA.S_mo_224687.main :=
  ⟨fun C M N _ φ hgen => evalMor_isRightApprox C M N φ hgen,
   fun C M M₁ N f hgen happrox => generator_rightApprox_isEpi C M M₁ N f hgen happrox,
   fun C M M₁ hM hM₁ => ext1_inAdd C M M₁ hM hM₁,
   fun C M K M₁ N ι f hM hses happrox => rigid_rightApprox_ext1_kernel C M K M₁ N ι f hM hses happrox,
   fun C X K M₁ N ι f hext hses happrox hmin => wakamatsu_lemma C X K M₁ N ι f hext hses happrox hmin,
   fun C M M₀ M' N f happrox hker => kernel_summand_reduction C M M₀ M' N f happrox hker,
   concrete_quiver_witness⟩

end OMA.P_mo_224687

theorem OMA.solution : type_of% @OMA.S_mo_224687.main :=
  OMA.P_mo_224687.main_proof
