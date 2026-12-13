import OMAStatements.S_mo_267808

namespace OMA.P_mo_267808

open OMA.S_mo_267808

universe u v w

-- ============================================================================
-- 1. General Category & Finite-Set Helpers
-- ============================================================================

private def iso_comp {Obj : Type v} (C : Cat.{v, u} Obj) {X Y Z : Obj}
    (e₂ : Iso C Y Z) (e₁ : Iso C X Y) : Iso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by rw [C.comp_assoc, ← C.comp_assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]
  inv_hom := by rw [C.comp_assoc, ← C.comp_assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]

private def iso_symm {Obj : Type v} (C : Cat.{v, u} Obj) {X Y : Obj}
    (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private theorem dirColim_iso {Obj : Type v} (C : Cat.{v, u} Obj) {I : DirPoset.{u}}
    {D : DirDiag C I} {c₁ c₂ : DirCocone C D}
    (h₁ : IsDirColim C c₁) (h₂ : IsDirColim C c₂) :
    ∃ (e : Iso C c₁.pt c₂.pt),
      (∀ i, C.comp e.hom (c₁.ι i) = c₂.ι i) ∧ (∀ i, C.comp e.inv (c₂.ι i) = c₁.ι i) := by
  rcases h₁ c₂ with ⟨f, hf, _⟩
  rcases h₂ c₁ with ⟨g, hg, _⟩
  rcases h₁ c₁ with ⟨u₁, _, hu₁⟩
  rcases h₂ c₂ with ⟨u₂, _, hu₂⟩
  have hfg : C.comp f g = C.id c₂.pt := by
    have h1 : C.comp f g = u₂ := hu₂ (C.comp f g) (fun i => by rw [C.comp_assoc, hg i, hf i])
    have h2 : C.id c₂.pt = u₂ := hu₂ (C.id c₂.pt) (fun i => C.id_comp _)
    exact Eq.trans h1 h2.symm
  have hgf : C.comp g f = C.id c₁.pt := by
    have h1 : C.comp g f = u₁ := hu₁ (C.comp g f) (fun i => by rw [C.comp_assoc, hf i, hg i])
    have h2 : C.id c₁.pt = u₁ := hu₁ (C.id c₁.pt) (fun i => C.id_comp _)
    exact Eq.trans h1 h2.symm
  exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩

private theorem fin_inj_le : ∀ {a b : Nat} (f : Fin a → Fin b),
    (∀ x y, f x = f y → x = y) → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => (f ⟨0, Nat.zero_lt_succ a⟩).elim0
  | a + 1, b + 1, f, hf => by
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let g : Fin a → Fin b := fun x =>
      let fx := f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
      if h : fx.val < b then
        ⟨fx.val, h⟩
      else
        -- fx.val = b, so f last ≠ fx implies (f last).val < b
        ⟨(f last).val, by
          have hne : f last ≠ fx := fun heq => by
            have h1 := hf last ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ heq
            have h2 : a = x.val := congrArg Fin.val h1
            exact Nat.ne_of_lt x.isLt h2.symm
          have hfx_eq : fx.val = b :=
            Nat.le_antisymm (Nat.le_of_lt_succ fx.isLt) (Nat.not_lt.mp h)
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (f last).isLt) with hlt | heq
          · exact hlt
          · exfalso
            exact hne (Fin.ext (Eq.trans heq hfx_eq.symm))⟩
    have hg : ∀ x y : Fin a, g x = g y → x = y := fun x y hxy => by
      dsimp only [g] at hxy
      rcases Decidable.em ((f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < b) with hx | hx
      · rcases Decidable.em ((f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < b) with hy | hy
        · rw [dif_pos hx, dif_pos hy] at hxy
          have hval := congrArg Fin.val hxy
          have h1 := hf _ _ (Fin.ext hval)
          have h1val := congrArg Fin.val h1
          exact Fin.ext h1val
        · rw [dif_pos hx, dif_neg hy] at hxy
          have hval := congrArg Fin.val hxy
          have h1 := hf _ _ (Fin.ext hval)
          have h1val := congrArg Fin.val h1
          exact absurd h1val (Nat.ne_of_lt x.isLt)
      · rcases Decidable.em ((f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < b) with hy | hy
        · rw [dif_neg hx, dif_pos hy] at hxy
          have hval := congrArg Fin.val hxy
          have h1 := hf _ _ (Fin.ext hval)
          have h1val := congrArg Fin.val h1
          exact absurd h1val.symm (Nat.ne_of_lt y.isLt)
        · have hx_eq : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = b :=
            Nat.le_antisymm (Nat.le_of_lt_succ (f _).isLt) (Nat.not_lt.mp hx)
          have hy_eq : (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val = b :=
            Nat.le_antisymm (Nat.le_of_lt_succ (f _).isLt) (Nat.not_lt.mp hy)
          have h1 := hf _ _ (Fin.ext (Eq.trans hx_eq hy_eq.symm))
          have h1val := congrArg Fin.val h1
          exact Fin.ext h1val
    exact Nat.succ_le_succ (fin_inj_le g hg)

private theorem fin_surj_equiv : ∀ (m : Nat) (Q : Type u) (f : Fin m → Q),
    (∀ q : Q, ∃ k : Fin m, f k = q) →
    ∃ (r : Nat) (_hr : r ≤ m) (e : Fin r → Q) (e' : Q → Fin r),
      (∀ k, e' (e k) = k) ∧ (∀ q, e (e' q) = q)
  | 0, Q, f, hsurj =>
    ⟨0, Nat.le_refl 0, fun k => k.elim0,
     fun q => (Classical.choose (hsurj q)).elim0,
     fun k => k.elim0,
     fun q => (Classical.choose (hsurj q)).elim0⟩
  | m + 1, Q, f, hsurj => by
    let f' : Fin m → Q := fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    let Q' : Type u := { q : Q // ∃ k : Fin m, f' k = q }
    let g : Fin m → Q' := fun k => ⟨f' k, k, rfl⟩
    have hg : ∀ q : Q', ∃ k : Fin m, g k = q := fun ⟨q, k, hk⟩ => ⟨k, Subtype.ext hk⟩
    rcases fin_surj_equiv m Q' g hg with ⟨r, hr, e, e', he'e, hee'⟩
    let q₀ : Q := f ⟨m, Nat.lt_succ_self m⟩
    by_cases hmem : ∃ k : Fin m, f' k = q₀
    · have hall : ∀ q : Q, ∃ k : Fin m, f' k = q := fun q => by
        rcases hsurj q with ⟨k, hk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp k.isLt with hlt | heq
        · exact ⟨⟨k.val, hlt⟩, hk⟩
        · have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
          rw [hk'] at hk
          rcases hmem with ⟨k₁, hk₁⟩
          exact ⟨k₁, Eq.trans hk₁ hk⟩
      refine ⟨r, Nat.le_trans hr (Nat.le_succ m),
        fun k => (e k).val,
        fun q => e' ⟨q, hall q⟩,
        fun k => by
          dsimp only
          have heq : (⟨(e k).val, hall (e k).val⟩ : Q') = e k := Subtype.ext rfl
          rw [heq, he'e k],
        fun q => congrArg Subtype.val (hee' ⟨q, hall q⟩)⟩
    · let e1 : Fin (r + 1) → Q := fun k =>
        if hk : k.val < r then (e ⟨k.val, hk⟩).val else q₀
      let : ∀ q : Q, Decidable (∃ k : Fin m, f' k = q) := fun q => Classical.propDecidable _
      let e1' : Q → Fin (r + 1) := fun q =>
        if hq : ∃ k : Fin m, f' k = q then
          ⟨(e' ⟨q, hq⟩).val, Nat.lt_succ_of_lt (e' ⟨q, hq⟩).isLt⟩
        else
          ⟨r, Nat.lt_succ_self r⟩
      refine ⟨r + 1, Nat.succ_le_succ hr, e1, e1', ?_, ?_⟩
      · intro k
        dsimp only [e1, e1']
        by_cases hk : k.val < r
        · rw [dif_pos hk]
          have hq : ∃ j : Fin m, f' j = (e ⟨k.val, hk⟩).val := (e ⟨k.val, hk⟩).property
          rw [dif_pos hq]
          apply Fin.ext
          have heq : (⟨(e ⟨k.val, hk⟩).val, hq⟩ : Q') = e ⟨k.val, hk⟩ := Subtype.ext rfl
          rw [heq, he'e ⟨k.val, hk⟩]
        · rw [dif_neg hk, dif_neg hmem]
          apply Fin.ext
          rcases Nat.lt_succ_iff_lt_or_eq.mp k.isLt with hlt | heq
          · exact absurd hlt hk
          · exact heq.symm
      · intro q
        dsimp only [e1, e1']
        by_cases hq : ∃ j : Fin m, f' j = q
        · rw [dif_pos hq, dif_pos (e' ⟨q, hq⟩).isLt]
          exact congrArg Subtype.val (hee' ⟨q, hq⟩)
        · rw [dif_neg hq, dif_neg (Nat.lt_irrefl r)]
          rcases hsurj q with ⟨k, hk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp k.isLt with hlt | heq
          · exact absurd ⟨⟨k.val, hlt⟩, hk⟩ hq
          · have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
            rw [hk'] at hk
            exact hk

-- ============================================================================
-- 2. Directed Colimits in `SetCat`
-- ============================================================================

private def SetColimRel {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I)
    (p q : Σ i : I.Idx, D.obj i) : Prop :=
  ∃ (k : I.Idx) (h₁ : I.le p.1 k) (h₂ : I.le q.1 k), D.map h₁ p.2 = D.map h₂ q.2

private theorem setColimRel_refl {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I)
    (p : Σ i : I.Idx, D.obj i) : SetColimRel D p p :=
  ⟨p.1, I.refl p.1, I.refl p.1, rfl⟩

private theorem setColimRel_symm {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I)
    {p q : Σ i : I.Idx, D.obj i} (h : SetColimRel D p q) : SetColimRel D q p := by
  rcases h with ⟨k, h₁, h₂, heq⟩
  exact ⟨k, h₂, h₁, heq.symm⟩

private theorem setColimRel_trans {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I)
    {p q r : Σ i : I.Idx, D.obj i}
    (hpq : SetColimRel D p q) (hqr : SetColimRel D q r) : SetColimRel D p r := by
  rcases hpq with ⟨k₁, hp₁, hq₁, heq₁⟩
  rcases hqr with ⟨k₂, hq₂, hr₂, heq₂⟩
  rcases I.directed k₁ k₂ with ⟨l, hk₁, hk₂⟩
  refine ⟨l, I.trans hp₁ hk₁, I.trans hr₂ hk₂, ?_⟩
  have h1 := congrFun (D.map_trans hp₁ hk₁) p.2
  have h2 := congrFun (D.map_trans hq₁ hk₁) q.2
  have h3 := congrFun (D.map_trans hq₂ hk₂) q.2
  have h4 := congrFun (D.map_trans hr₂ hk₂) r.2
  dsimp only [SetCat] at h1 h2 h3 h4
  rw [h1, heq₁, ← h2, h3, heq₂, ← h4]

private def SetColimObj {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) : Type u :=
  Quot (SetColimRel D)

private theorem setColimRel_exact {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I)
    {p q : Σ i : I.Idx, D.obj i}
    (h : (Quot.mk (SetColimRel D) p : SetColimObj D) = Quot.mk _ q) :
    SetColimRel D p q := by
  let P : SetColimObj D → Prop := Quot.lift (SetColimRel D p)
    (fun _ _ hab => propext ⟨fun hpa => setColimRel_trans D hpa hab,
                             fun hpb => setColimRel_trans D hpb (setColimRel_symm D hab)⟩)
  have hp : P (Quot.mk _ p) := setColimRel_refl D p
  rw [h] at hp
  exact hp

private def setColimCocone {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) :
    DirCocone SetCat.{u} D where
  pt := SetColimObj D
  ι := fun i x => Quot.mk _ ⟨i, x⟩
  comm := fun {i j} h => funext fun x =>
    Quot.sound ⟨j, I.refl j, h, by
      have hr := congrFun (D.map_refl j) (D.map h x)
      exact hr⟩

private theorem setColim_isDirColim {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) :
    IsDirColim SetCat.{u} (setColimCocone D) := by
  intro c'
  let u : SetColimObj D → c'.pt := Quot.lift (fun p => c'.ι p.1 p.2)
    (fun p q ⟨k, h₁, h₂, heq⟩ => by
      have c1 := congrFun (c'.comm h₁) p.2
      have c2 := congrFun (c'.comm h₂) q.2
      dsimp only [SetCat] at c1 c2
      rw [← c1, ← c2, heq])
  refine ⟨u, fun i => rfl, fun u' hu' => funext fun q => ?_⟩
  induction q using Quot.ind with | _ p =>
  exact congrFun (hu' p.1) p.2

private theorem part2_set_hasDirColims : HasDirColims SetCat.{u} :=
  fun _ D => ⟨setColimCocone D, setColim_isDirColim D⟩

private theorem setDirColim_surj {I : DirPoset.{u}} {D : DirDiag SetCat.{u} I}
    {c : DirCocone SetCat.{u} D} (hc : IsDirColim SetCat.{u} c) (y : c.pt) :
    ∃ (i : I.Idx) (x : D.obj i), c.ι i x = y := by
  rcases dirColim_iso SetCat.{u} (setColim_isDirColim D) hc with ⟨e, he, _⟩
  have hinv : e.hom (e.inv y) = y := congrFun e.hom_inv y
  generalize hq : e.inv y = q
  rw [hq] at hinv
  induction q using Quot.ind with | _ p =>
  refine ⟨p.1, p.2, ?_⟩
  have h1 := congrFun (he p.1) p.2
  dsimp only [SetCat, setColimCocone] at h1
  rw [← h1, hinv]

private theorem setDirColim_eq {I : DirPoset.{u}} {D : DirDiag SetCat.{u} I}
    {c : DirCocone SetCat.{u} D} (hc : IsDirColim SetCat.{u} c)
    {i : I.Idx} {x₁ x₂ : D.obj i} (h : c.ι i x₁ = c.ι i x₂) :
    ∃ (j : I.Idx) (hij : I.le i j), D.map hij x₁ = D.map hij x₂ := by
  rcases dirColim_iso SetCat.{u} (setColim_isDirColim D) hc with ⟨e, _, heinv⟩
  have h1 := congrFun (heinv i) x₁
  have h2 := congrFun (heinv i) x₂
  dsimp only [SetCat, setColimCocone] at h1 h2
  have hq : (Quot.mk (SetColimRel D) ⟨i, x₁⟩ : SetColimObj D) = Quot.mk _ ⟨i, x₂⟩ := by
    rw [← h1, ← h2, h]
  rcases setColimRel_exact D hq with ⟨j, h₁, h₂, heq⟩
  exact ⟨j, h₁, heq⟩

private theorem dir_fin_lift_set {I : DirPoset.{u}} {D : DirDiag SetCat.{u} I}
    {c : DirCocone SetCat.{u} D} (hc : IsDirColim SetCat.{u} c) :
    ∀ (m : Nat) (f : Fin m → c.pt),
      ∃ (i : I.Idx) (g : Fin m → D.obj i), ∀ k : Fin m, c.ι i (g k) = f k
  | 0, _ => by
    let ⟨i₀⟩ := I.nonempty
    exact ⟨i₀, fun k => k.elim0, fun k => k.elim0⟩
  | m + 1, f => by
    rcases dir_fin_lift_set hc m (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with ⟨i₁, g₁, hg₁⟩
    rcases setDirColim_surj hc (f ⟨m, Nat.lt_succ_self m⟩) with ⟨i₂, x₂, hx₂⟩
    rcases I.directed i₁ i₂ with ⟨j, hj₁, hj₂⟩
    let g : Fin (m + 1) → D.obj j := fun k =>
      if hk : k.val < m then D.map hj₁ (g₁ ⟨k.val, hk⟩) else D.map hj₂ x₂
    refine ⟨j, g, fun k => ?_⟩
    dsimp only [g]
    by_cases hk : k.val < m
    · rw [dif_pos hk]
      have hcomm := congrFun (c.comm hj₁) (g₁ ⟨k.val, hk⟩)
      dsimp only [SetCat] at hcomm
      rw [hcomm, hg₁ ⟨k.val, hk⟩]
    · rw [dif_neg hk]
      have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by
        rcases Nat.lt_succ_iff_lt_or_eq.mp k.isLt with hlt | heq
        · exact absurd hlt hk
        · exact heq)
      subst hkeq
      have hcomm := congrFun (c.comm hj₂) x₂
      dsimp only [SetCat] at hcomm
      rw [hcomm, hx₂]

private theorem dir_fin_eq_set {I : DirPoset.{u}} {D : DirDiag SetCat.{u} I}
    {c : DirCocone SetCat.{u} D} (hc : IsDirColim SetCat.{u} c) :
    ∀ (m : Nat) (i : I.Idx) (g₁ g₂ : Fin m → D.obj i),
      (∀ k : Fin m, c.ι i (g₁ k) = c.ι i (g₂ k)) →
      ∃ (j : I.Idx) (hij : I.le i j), ∀ k : Fin m, D.map hij (g₁ k) = D.map hij (g₂ k)
  | 0, i, _, _, _ => ⟨i, I.refl i, fun k => k.elim0⟩
  | m + 1, i, g₁, g₂, heq => by
    rcases dir_fin_eq_set hc m i
      (fun k => g₁ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (fun k => g₂ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (fun k => heq ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with ⟨j₁, hj₁, h1⟩
    rcases setDirColim_eq hc (heq ⟨m, Nat.lt_succ_self m⟩) with ⟨j₂, hj₂, h2⟩
    rcases I.directed j₁ j₂ with ⟨l, hl₁, hl₂⟩
    refine ⟨l, I.trans hj₁ hl₁, fun k => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp k.isLt with hlt | hkeq
    · have ht1 := congrFun (D.map_trans hj₁ hl₁) (g₁ k)
      have ht2 := congrFun (D.map_trans hj₁ hl₁) (g₂ k)
      dsimp only [SetCat] at ht1 ht2
      rw [ht1, ht2, h1 ⟨k.val, hlt⟩]
    · have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hkeq
      subst hk'
      have ht1 := congrFun (D.map_trans hj₂ hl₂) (g₁ ⟨m, Nat.lt_succ_self m⟩)
      have ht2 := congrFun (D.map_trans hj₂ hl₂) (g₂ ⟨m, Nat.lt_succ_self m⟩)
      dsimp only [SetCat] at ht1 ht2
      rw [ht1, ht2, h2]

-- ============================================================================
-- 3. Part 1: `FinSetLe n` Admits Directed Colimits & Every Functor Preserves Them
-- ============================================================================

private theorem finSetLe_surj_stage_aux (n : Nat) {I : DirPoset.{u}}
    (D : DirDiag (FinSetLe.{u} n) I) :
    ∀ r : Nat,
      (∃ k : I.Idx, ∀ q : SetColimObj (mapDirDiag (finSetLeToSet.{u} n) D),
        ∃ x : Fin (D.obj k).down.val, (setColimCocone (mapDirDiag (finSetLeToSet.{u} n) D)).ι k (ULift.up x) = q) ∨
      (∃ (k : I.Idx) (pts : Fin r → Fin (D.obj k).down.val),
        ∀ a b : Fin r,
          (setColimCocone (mapDirDiag (finSetLeToSet.{u} n) D)).ι k (ULift.up (pts a)) =
          (setColimCocone (mapDirDiag (finSetLeToSet.{u} n) D)).ι k (ULift.up (pts b)) → a = b)
  | 0 => by
    let ⟨i₀⟩ := I.nonempty
    exact Or.inr ⟨i₀, fun a => a.elim0, fun a => a.elim0⟩
  | r + 1 => by
    let DS := mapDirDiag (finSetLeToSet.{u} n) D
    let cQ := setColimCocone DS
    rcases finSetLe_surj_stage_aux n D r with hsurj | ⟨k, pts, hinj⟩
    · exact Or.inl hsurj
    · by_cases hsk : ∀ q : SetColimObj DS, ∃ x : Fin (D.obj k).down.val, cQ.ι k (ULift.up x) = q
      · exact Or.inl ⟨k, hsk⟩
      · have hex : ∃ q : SetColimObj DS, ∀ x : Fin (D.obj k).down.val, cQ.ι k (ULift.up x) ≠ q :=
          Classical.byContradiction fun hall =>
            hsk fun q => Classical.byContradiction fun hnone =>
              hall ⟨q, fun x hx => hnone ⟨x, hx⟩⟩
        rcases hex with ⟨q, hq⟩
        rcases setDirColim_surj (setColim_isDirColim DS) q with ⟨k₁, x₁, hx₁⟩
        rcases I.directed k k₁ with ⟨k', hk, hk₁⟩
        let pts' : Fin (r + 1) → Fin (D.obj k').down.val := fun a =>
          if ha : a.val < r then (D.map hk).down (pts ⟨a.val, ha⟩) else (D.map hk₁).down x₁.down
        refine Or.inr ⟨k', pts', fun a b hab => ?_⟩
        have hval_lt : ∀ (c : Fin (r + 1)) (hc : c.val < r),
            cQ.ι k' (ULift.up (pts' c)) = cQ.ι k (ULift.up (pts ⟨c.val, hc⟩)) := fun c hc => by
          have hpts : pts' c = (D.map hk).down (pts ⟨c.val, hc⟩) := dif_pos hc
          rw [hpts]
          exact congrFun (cQ.comm hk) (ULift.up (pts ⟨c.val, hc⟩))
        have hval_ge : ∀ (c : Fin (r + 1)) (hc : ¬ c.val < r),
            cQ.ι k' (ULift.up (pts' c)) = q := fun c hc => by
          have hpts : pts' c = (D.map hk₁).down x₁.down := dif_neg hc
          rw [hpts]
          have h1 := congrFun (cQ.comm hk₁) x₁
          dsimp only [SetCat, DS, mapDirDiag, finSetLeToSet] at h1
          exact Eq.trans h1 hx₁
        by_cases ha : a.val < r
        · by_cases hb : b.val < r
          · have hab' : cQ.ι k (ULift.up (pts ⟨a.val, ha⟩)) = cQ.ι k (ULift.up (pts ⟨b.val, hb⟩)) :=
              Eq.trans (hval_lt a ha).symm (Eq.trans hab (hval_lt b hb))
            have hval := congrArg Fin.val (hinj ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab'); exact Fin.ext hval
          · have hab' : cQ.ι k (ULift.up (pts ⟨a.val, ha⟩)) = q :=
              Eq.trans (hval_lt a ha).symm (Eq.trans hab (hval_ge b hb))
            exact absurd hab' (hq (pts ⟨a.val, ha⟩))
        · by_cases hb : b.val < r
          · have hab' : cQ.ι k (ULift.up (pts ⟨b.val, hb⟩)) = q :=
              Eq.trans (hval_lt b hb).symm (Eq.trans hab.symm (hval_ge a ha))
            exact absurd hab' (hq (pts ⟨b.val, hb⟩))
          · have hae : a.val = r := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp a.isLt with h1 | h2
              · exact absurd h1 ha
              · exact h2
            have hbe : b.val = r := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp b.isLt with h1 | h2
              · exact absurd h1 hb
              · exact h2
            exact Fin.ext (Eq.trans hae hbe.symm)

private theorem finSetLe_surj_stage (n : Nat) {I : DirPoset.{u}}
    (D : DirDiag (FinSetLe.{u} n) I) :
    ∃ k : I.Idx, ∀ q : SetColimObj (mapDirDiag (finSetLeToSet.{u} n) D),
      ∃ x : Fin (D.obj k).down.val,
        (setColimCocone (mapDirDiag (finSetLeToSet.{u} n) D)).ι k (ULift.up x) = q := by
  rcases finSetLe_surj_stage_aux n D (n + 1) with hsurj | ⟨k, pts, hinj⟩
  · exact hsurj
  · exfalso
    have hpts_inj : ∀ a b : Fin (n + 1), pts a = pts b → a = b := fun a b hab =>
      hinj a b (congrArg (fun x => (setColimCocone (mapDirDiag (finSetLeToSet.{u} n) D)).ι k (ULift.up x)) hab)
    have hle : n + 1 ≤ (D.obj k).down.val := fin_inj_le pts hpts_inj
    exact Nat.not_succ_le_self n (Nat.le_trans hle (D.obj k).down.property)

private theorem finSetLe_hasDirColims_with_set (n : Nat) {I : DirPoset.{u}}
    (D : DirDiag (FinSetLe.{u} n) I) :
    ∃ c : DirCocone (FinSetLe.{u} n) D,
      IsDirColim (FinSetLe.{u} n) c ∧ IsDirColim SetCat.{u} (mapDirCocone (finSetLeToSet.{u} n) c) := by
  let DS := mapDirDiag (finSetLeToSet.{u} n) D
  let cQ := setColimCocone DS
  rcases finSetLe_surj_stage n D with ⟨k, hk⟩
  rcases fin_surj_equiv (D.obj k).down.val (SetColimObj DS)
    (fun x => cQ.ι k (ULift.up x)) hk with ⟨r, hr, e, e', he'e, hee'⟩
  let ptObj : FinObj.{u} n := ULift.up ⟨r, Nat.le_trans hr (D.obj k).down.property⟩
  let c : DirCocone (FinSetLe.{u} n) D := {
    pt := ptObj
    ι := fun i => ULift.up (fun x => e' (cQ.ι i (ULift.up x)))
    comm := fun {i j} h => by
      dsimp only [FinSetLe]
      apply congrArg ULift.up
      funext x
      have h1 := congrFun (cQ.comm h) (ULift.up x)
      dsimp only [SetCat, DS, mapDirDiag, finSetLeToSet] at h1
      exact congrArg e' h1
  }
  have hcSet : IsDirColim SetCat.{u} (mapDirCocone (finSetLeToSet.{u} n) c) := by
    intro c'
    rcases setColim_isDirColim DS c' with ⟨uQ, huQ, huQ_uniq⟩
    let u : ULift.{u} (Fin r) → c'.pt := fun x => uQ (e x.down)
    refine ⟨u, fun i => funext fun x => ?_, fun u' hu' => funext fun x => ?_⟩
    · dsimp only [SetCat, mapDirCocone, finSetLeToSet, c, u]
      have h1 := hee' (cQ.ι i (ULift.up x.down))
      dsimp only [cQ, DS] at h1
      rw [h1]
      exact congrFun (huQ i) x
    · let uQ' : SetColimObj DS → c'.pt := fun q => u' (ULift.up (e' q))
      have huQ' : ∀ i, SetCat.comp uQ' (cQ.ι i) = c'.ι i := fun i => funext fun y => by
        exact congrFun (hu' i) y
      have heqQ := huQ_uniq uQ' huQ'
      have h1 := congrFun heqQ (e x.down)
      dsimp only [uQ', u] at h1 ⊢
      rw [he'e x.down] at h1
      exact h1
  have hcFin : IsDirColim (FinSetLe.{u} n) c := by
    intro c'
    rcases hcSet (mapDirCocone (finSetLeToSet.{u} n) c') with ⟨uS, huS, huS_uniq⟩
    let u : (FinSetLe.{u} n).Hom c.pt c'.pt := ULift.up (fun x => (uS (ULift.up x)).down)
    refine ⟨u, fun i => ?_, fun u' hu' => ?_⟩
    · apply congrArg ULift.up
      funext x
      have h1 := congrFun (huS i) (ULift.up x)
      exact congrArg ULift.down h1
    · have h2 : (finSetLeToSet.{u} n).map u' = uS :=
        huS_uniq ((finSetLeToSet.{u} n).map u') (fun i => by
          change SetCat.comp ((finSetLeToSet.{u} n).map u') ((finSetLeToSet.{u} n).map (c.ι i)) =
            (finSetLeToSet.{u} n).map (c'.ι i)
          rw [← (finSetLeToSet.{u} n).map_comp, hu' i])
      cases u' with | up f' =>
      apply congrArg ULift.up
      funext x
      exact congrArg ULift.down (congrFun h2 (ULift.up x))
  exact ⟨c, hcFin, hcSet⟩

private theorem part1_finSetLe_hasDirColims (n : Nat) : HasDirColims (FinSetLe.{u} n) :=
  fun _ D =>
    let ⟨c, hc, _⟩ := finSetLe_hasDirColims_with_set n D
    ⟨c, hc⟩

private theorem part1_finSetLe_abs_preserves {ObjE : Type v} (E : Cat.{v, u} ObjE)
    (n : Nat) (F : Functor (FinSetLe.{u} n) E) : PreservesDirColims F := by
  intro I D c hc
  rcases finSetLe_hasDirColims_with_set n D with ⟨c₀, hc₀, hc₀Set⟩
  rcases dirColim_iso (FinSetLe.{u} n) hc₀ hc with ⟨e, he, heinv⟩
  -- Transfer `hc₀Set` along `e` to get `IsDirColim SetCat (mapDirCocone (finSetLeToSet n) c)`
  have hcSet : IsDirColim SetCat.{u} (mapDirCocone (finSetLeToSet.{u} n) c) := by
    intro c'
    rcases hc₀Set c' with ⟨u₀, hu₀, hu₀_uniq⟩
    let u : ULift.{u} (Fin c.pt.down.val) → c'.pt :=
      SetCat.comp u₀ ((finSetLeToSet.{u} n).map e.inv)
    refine ⟨u, fun i => ?_, fun u' hu' => ?_⟩
    · change SetCat.comp (SetCat.comp u₀ ((finSetLeToSet.{u} n).map e.inv))
          ((finSetLeToSet.{u} n).map (c.ι i)) = c'.ι i
      erw [SetCat.comp_assoc]; rw [← (finSetLeToSet.{u} n).map_comp, heinv i]
      exact hu₀ i
    · have h1 := hu₀_uniq (SetCat.comp u' ((finSetLeToSet.{u} n).map e.hom)) (fun i => by
        change SetCat.comp (SetCat.comp u' ((finSetLeToSet.{u} n).map e.hom))
            ((finSetLeToSet.{u} n).map (c₀.ι i)) = c'.ι i
        erw [SetCat.comp_assoc]; rw [← (finSetLeToSet.{u} n).map_comp, he i]
        exact hu' i)
      have h2 := congrArg (fun g => SetCat.comp g ((finSetLeToSet.{u} n).map e.inv)) h1
      dsimp only [u]
      erw [SetCat.comp_assoc] at h2
      erw [← (finSetLeToSet.{u} n).map_comp, e.hom_inv, (finSetLeToSet.{u} n).map_id, SetCat.comp_id] at h2
      exact h2
  -- Lift `id : Fin c.pt.down.val → c.pt` to a stage `kStar` via `dir_fin_lift_set`
  rcases dir_fin_lift_set hcSet c.pt.down.val (fun y => ULift.up y) with ⟨kStar, sRaw, hsRaw⟩
  let s : (FinSetLe.{u} n).Hom c.pt (D.obj kStar) := ULift.up (fun y => (sRaw y).down)
  have hcs : (FinSetLe.{u} n).comp (c.ι kStar) s = (FinSetLe.{u} n).id c.pt := by
    apply congrArg ULift.up
    funext y
    exact congrArg ULift.down (hsRaw y)
  intro c'
  let u : E.Hom (F.obj c.pt) c'.pt := E.comp (c'.ι kStar) (F.map s)
  refine ⟨u, fun i => ?_, fun u' hu' => ?_⟩
  · rcases I.directed kStar i with ⟨j, hkj, hij⟩
    have hEq_at_j : ∀ x : Fin (D.obj i).down.val,
        (mapDirCocone (finSetLeToSet.{u} n) c).ι j
          (ULift.up (((D.map hkj).down (s.down ((c.ι i).down x))))) =
        (mapDirCocone (finSetLeToSet.{u} n) c).ι j
          (ULift.up ((D.map hij).down x)) := fun x => by
      have h1 := congrArg (fun f : (FinSetLe.{u} n).Hom (D.obj kStar) c.pt =>
        f.down (s.down ((c.ι i).down x))) (c.comm hkj)
      have h2 := congrArg (fun f : (FinSetLe.{u} n).Hom (D.obj i) c.pt =>
        f.down x) (c.comm hij)
      have h3 := congrArg (fun f : (FinSetLe.{u} n).Hom c.pt c.pt =>
        f.down ((c.ι i).down x)) hcs
      dsimp only [mapDirCocone, finSetLeToSet, FinSetLe] at h1 h2 h3 ⊢
      exact congrArg ULift.up (Eq.trans h1 (Eq.trans h3 h2.symm))
    rcases dir_fin_eq_set hcSet (D.obj i).down.val j
      (fun x => ULift.up ((D.map hkj).down (s.down ((c.ι i).down x))))
      (fun x => ULift.up ((D.map hij).down x)) hEq_at_j with ⟨j', hjj', hj'⟩
    have hmap_eq :
        (FinSetLe.{u} n).comp (D.map (I.trans hkj hjj')) ((FinSetLe.{u} n).comp s (c.ι i)) =
        D.map (I.trans hij hjj') := by
      apply congrArg ULift.up
      funext x
      have h1 := congrArg (fun f : (FinSetLe.{u} n).Hom (D.obj kStar) (D.obj j') =>
        f.down (s.down ((c.ι i).down x))) (D.map_trans hkj hjj')
      have h2 := congrArg (fun f : (FinSetLe.{u} n).Hom (D.obj i) (D.obj j') =>
        f.down x) (D.map_trans hij hjj')
      have h3 := congrArg ULift.down (hj' x)
      dsimp only [FinSetLe, mapDirDiag, finSetLeToSet] at h1 h2 h3 ⊢
      exact Eq.trans h1 (Eq.trans h3 h2.symm)
    dsimp only [mapDirCocone, u]
    erw [E.comp_assoc, ← F.map_comp, ← c'.comm (I.trans hkj hjj'), E.comp_assoc]
    dsimp only [mapDirDiag]
    rw [← F.map_comp, hmap_eq]
    exact c'.comm (I.trans hij hjj')
  · have h1 := hu' kStar
    dsimp only [mapDirCocone] at h1
    have h2 := congrArg (fun f => E.comp f (F.map s)) h1
    erw [E.comp_assoc, ← F.map_comp, hcs, F.map_id, E.comp_id] at h2
    exact h2

-- ============================================================================
-- 4. Part 2: `SetCat` as the Colimit of `(FinSetLe n)` in `Cat^{big}(ω)`
-- ============================================================================

private def castHom {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    {X Y X' Y' : ObjE} (hX : X = X') (hY : Y = Y') (f : E.Hom X Y) : E.Hom X' Y' :=
  hY ▸ hX ▸ f

private theorem castHom_rfl {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    {X Y : ObjE} (hX : X = X) (hY : Y = Y) (f : E.Hom X Y) :
    castHom E hX hY f = f := rfl

private theorem castHom_comp {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    {X Y Z X' Y' Z' : ObjE} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (g : E.Hom Y Z) (f : E.Hom X Y) :
    E.comp (castHom E hY hZ g) (castHom E hX hY f) = castHom E hX hZ (E.comp g f) := by
  cases hX; cases hY; cases hZ; rfl

private theorem castHom_trans {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    {X Y X' Y' X'' Y'' : ObjE}
    (hX₁ : X = X') (hY₁ : Y = Y') (hX₂ : X' = X'') (hY₂ : Y' = Y'') (f : E.Hom X Y) :
    castHom E hX₂ hY₂ (castHom E hX₁ hY₁ f) = castHom E (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  cases hX₁; cases hY₁; cases hX₂; cases hY₂; rfl

private def finSelf (m : Nat) : FinObj.{u} m := ULift.up ⟨m, Nat.le_refl m⟩

private theorem functor_eq_map {Obj₁ : Type w} {Obj₂ : Type v}
    {C : Cat.{w, u} Obj₁} {D : Cat.{v, u} Obj₂}
    {F₁ F₂ : Functor C D} (h : F₁ = F₂) {X Y : Obj₁} (f : C.Hom X Y) :
    (congrFun (congrArg Functor.obj h) Y ▸ congrFun (congrArg Functor.obj h) X ▸ F₁.map f) = F₂.map f := by
  cases h; rfl

private theorem fCompat_obj {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    {n m : Nat} (h : n ≤ m) (X : FinObj.{u} n) :
    (F m).obj ((finSetLeIncl.{u} h).obj X) = (F n).obj X :=
  congrFun (congrArg Functor.obj (hFcompat n m h)) X

private theorem fCompat_map {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    {n m : Nat} (h : n ≤ m) {X Y : FinObj.{u} n} (f : (FinSetLe.{u} n).Hom X Y) :
    castHom E (fCompat_obj F hFcompat h X) (fCompat_obj F hFcompat h Y)
      ((F m).map (X := (finSetLeIncl.{u} h).obj X) (Y := (finSetLeIncl.{u} h).obj Y) f) =
      (F n).map f :=
  functor_eq_map (hFcompat n m h) f

-- Assemble `F_n` into `F0 : FinSet → E`
private def f0Obj {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E) (m : Nat) : ObjE :=
  (F m).obj (finSelf.{u} m)

private def f0Map {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    {a b : Nat} (f : Fin a → Fin b) : E.Hom (f0Obj F a) (f0Obj F b) :=
  let M := Nat.max a b
  castHom E
    (fCompat_obj F hFcompat (Nat.le_max_left a b) (finSelf.{u} a))
    (fCompat_obj F hFcompat (Nat.le_max_right a b) (finSelf.{u} b))
    ((F M).map (X := (finSetLeIncl.{u} (Nat.le_max_left a b)).obj (finSelf.{u} a))
               (Y := (finSetLeIncl.{u} (Nat.le_max_right a b)).obj (finSelf.{u} b))
               (ULift.up f))

private theorem f0Map_eq_in {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) (f : Fin a → Fin b) :
    f0Map F hFcompat f =
      castHom E
        (fCompat_obj F hFcompat ha (finSelf.{u} a))
        (fCompat_obj F hFcompat hb (finSelf.{u} b))
        ((F n).map (X := (finSetLeIncl.{u} ha).obj (finSelf.{u} a))
                   (Y := (finSetLeIncl.{u} hb).obj (finSelf.{u} b))
                   (ULift.up f)) := by
  let M := Nat.max a b
  have hMn : M ≤ n := Nat.max_le.mpr ⟨ha, hb⟩
  dsimp only [f0Map]
  have h1 := fCompat_map F hFcompat hMn
    (X := (finSetLeIncl.{u} (Nat.le_max_left a b)).obj (finSelf.{u} a))
    (Y := (finSetLeIncl.{u} (Nat.le_max_right a b)).obj (finSelf.{u} b))
    (ULift.up f)
  rw [← h1]
  exact castHom_trans E _ _ _ _ _

private theorem f0Map_id {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (a : Nat) : f0Map F hFcompat (fun x : Fin a => x) = E.id (f0Obj F a) := by
  rw [f0Map_eq_in F hFcompat (Nat.le_refl a) (Nat.le_refl a)]
  have h1 : (F a).map (X := (finSetLeIncl.{u} (Nat.le_refl a)).obj (finSelf.{u} a))
      (Y := (finSetLeIncl.{u} (Nat.le_refl a)).obj (finSelf.{u} a))
      (ULift.up (fun x : Fin a => x)) = E.id (f0Obj F a) := (F a).map_id (finSelf.{u} a)
  rw [h1]
  exact castHom_rfl E _ _ (E.id (f0Obj F a))

private theorem f0Map_comp {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    {a b c : Nat} (g : Fin b → Fin c) (f : Fin a → Fin b) :
    f0Map F hFcompat (fun x => g (f x)) = E.comp (f0Map F hFcompat g) (f0Map F hFcompat f) := by
  let N := Nat.max (Nat.max a b) c
  have ha : a ≤ N := Nat.le_trans (Nat.le_max_left a b) (Nat.le_max_left _ c)
  have hb : b ≤ N := Nat.le_trans (Nat.le_max_right a b) (Nat.le_max_left _ c)
  have hc : c ≤ N := Nat.le_max_right _ c
  rw [f0Map_eq_in F hFcompat ha hc, f0Map_eq_in F hFcompat hb hc, f0Map_eq_in F hFcompat ha hb]
  have hmc : (F N).map (X := (finSetLeIncl.{u} ha).obj (finSelf.{u} a))
      (Y := (finSetLeIncl.{u} hc).obj (finSelf.{u} c)) (ULift.up (fun x => g (f x))) =
      E.comp ((F N).map (X := (finSetLeIncl.{u} hb).obj (finSelf.{u} b))
                (Y := (finSetLeIncl.{u} hc).obj (finSelf.{u} c)) (ULift.up g))
             ((F N).map (X := (finSetLeIncl.{u} ha).obj (finSelf.{u} a))
                (Y := (finSetLeIncl.{u} hb).obj (finSelf.{u} b)) (ULift.up f)) :=
    (F N).map_comp (X := (finSetLeIncl.{u} ha).obj (finSelf.{u} a)) (Y := (finSetLeIncl.{u} hb).obj (finSelf.{u} b)) (Z := (finSetLeIncl.{u} hc).obj (finSelf.{u} c)) (ULift.up g) (ULift.up f)
  erw [hmc]
  exact (castHom_comp E _ _ _ _ _).symm

-- Finite subsets directed poset `finSubPoset X`
private def FinSub (X : Type u) : Type u :=
  { s : X → Prop // ∃ (m : Nat) (e : Fin m → X), ∀ x, s x ↔ ∃ k : Fin m, e k = x }

private def finSubEmpty (X : Type u) : FinSub X :=
  ⟨fun _ => False, 0, fun k => k.elim0, fun _ => ⟨False.elim, fun ⟨k, _⟩ => k.elim0⟩⟩

private def finSubUnion {X : Type u} (S₁ S₂ : FinSub X) : FinSub X :=
  ⟨fun x => S₁.val x ∨ S₂.val x, by
    rcases S₁.property with ⟨m₁, e₁, he₁⟩
    rcases S₂.property with ⟨m₂, e₂, he₂⟩
    refine ⟨m₁ + m₂, fun k =>
      if hk : k.val < m₁ then e₁ ⟨k.val, hk⟩
      else e₂ ⟨k.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hk) k.isLt⟩, fun x => ?_⟩
    constructor
    · rintro (h1 | h2)
      · rcases (he₁ x).mp h1 with ⟨k, hk⟩
        refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m₁ m₂)⟩, ?_⟩
        dsimp only; rw [dif_pos k.isLt]; exact hk
      · rcases (he₂ x).mp h2 with ⟨k, hk⟩
        refine ⟨⟨m₁ + k.val, Nat.add_lt_add_left k.isLt m₁⟩, ?_⟩
        have hnot : ¬ m₁ + k.val < m₁ := Nat.not_lt.mpr (Nat.le_add_right m₁ k.val)
        dsimp only; rw [dif_neg hnot]
        have hsub : (⟨m₁ + k.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hnot)
            (Nat.add_lt_add_left k.isLt m₁)⟩ : Fin m₂) = k :=
          Fin.ext (Nat.add_sub_cancel_left m₁ k.val)
        rw [hsub]; exact hk
    · rintro ⟨k, hk⟩
      dsimp only at hk
      by_cases hlt : k.val < m₁
      · rw [dif_pos hlt] at hk
        exact Or.inl ((he₁ x).mpr ⟨⟨k.val, hlt⟩, hk⟩)
      · rw [dif_neg hlt] at hk
        exact Or.inr ((he₂ x).mpr ⟨⟨k.val - m₁, _⟩, hk⟩)⟩

private def finSubPoset (X : Type u) : DirPoset.{u} where
  Idx := FinSub X
  le := fun S₁ S₂ => ∀ x, S₁.val x → S₂.val x
  nonempty := ⟨finSubEmpty X⟩
  refl := fun _ _ h => h
  trans := fun h₁ h₂ x hx => h₂ x (h₁ x hx)
  directed := fun S₁ S₂ => ⟨finSubUnion S₁ S₂, fun _ h => Or.inl h, fun _ h => Or.inr h⟩

private def finSubSingleton {X : Type u} (x₀ : X) : FinSub X :=
  ⟨fun x => x = x₀, 1, fun _ => x₀, fun _ => ⟨fun h => ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩⟩

private def finSubImg {X Y : Type u} (f : X → Y) (S : FinSub X) : FinSub Y :=
  ⟨fun y => ∃ x, S.val x ∧ f x = y, by
    rcases S.property with ⟨m, e, he⟩
    refine ⟨m, fun k => f (e k), fun y => ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (he x).mp hx with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e k, (he (e k)).mpr ⟨k, rfl⟩, rfl⟩⟩

private def finSubOfMap {X : Type u} (m : Nat) (e : Fin m → X) : FinSub X :=
  ⟨fun x => ∃ k : Fin m, e k = x, m, e, fun _ => Iff.rfl⟩

-- Canonical enumeration of each `S : FinSub X` via `fin_surj_equiv`
private structure FinSubEnum {X : Type u} (S : FinSub X) where
  sz : Nat
  toSub : Fin sz → { x : X // S.val x }
  ofSub : { x : X // S.val x } → Fin sz
  of_to : ∀ k, ofSub (toSub k) = k
  to_of : ∀ x, toSub (ofSub x) = x

private noncomputable def getFinSubEnum {X : Type u} (S : FinSub X) : FinSubEnum S := by
  have hex : ∃ (sz : Nat) (toSub : Fin sz → { x : X // S.val x })
      (ofSub : { x : X // S.val x } → Fin sz),
      (∀ k, ofSub (toSub k) = k) ∧ (∀ x, toSub (ofSub x) = x) := by
    rcases S.property with ⟨m, e, he⟩
    let g : Fin m → { x : X // S.val x } := fun k => ⟨e k, (he (e k)).mpr ⟨k, rfl⟩⟩
    have hg : ∀ y : { x : X // S.val x }, ∃ k : Fin m, g k = y := fun ⟨x, hx⟩ => by
      rcases (he x).mp hx with ⟨k, hk⟩
      exact ⟨k, Subtype.ext hk⟩
    rcases fin_surj_equiv m { x : X // S.val x } g hg with ⟨r, _, e1, e1', h1, h2⟩
    exact ⟨r, e1, e1', h1, h2⟩
  let sz := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let toSub := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let ofSub := Classical.choose h2
  let h3 := Classical.choose_spec h2
  exact ⟨sz, toSub, ofSub, h3.1, h3.2⟩

private noncomputable def finSubInclFn {X : Type u} {S₁ S₂ : FinSub X}
    (h : (finSubPoset X).le S₁ S₂) :
    Fin (getFinSubEnum S₁).sz → Fin (getFinSubEnum S₂).sz :=
  fun k => (getFinSubEnum S₂).ofSub ⟨((getFinSubEnum S₁).toSub k).val, h _ ((getFinSubEnum S₁).toSub k).property⟩

private noncomputable def finSubMapFn {X Y : Type u} (f : X → Y) (S : FinSub X) :
    Fin (getFinSubEnum S).sz → Fin (getFinSubEnum (finSubImg f S)).sz :=
  fun k => (getFinSubEnum (finSubImg f S)).ofSub
    ⟨f ((getFinSubEnum S).toSub k).val, ((getFinSubEnum S).toSub k).val, ((getFinSubEnum S).toSub k).property, rfl⟩

private noncomputable def finSubSetDiag (X : Type u) : DirDiag SetCat.{u} (finSubPoset X) where
  obj := fun S => ULift.{u} (Fin (getFinSubEnum S).sz)
  map := fun h k => ULift.up (finSubInclFn h k.down)
  map_refl := fun S => funext fun k => by
    dsimp only [finSubInclFn, SetCat]
    apply congrArg ULift.up
    have h1 : (⟨((getFinSubEnum S).toSub k.down).val, ((getFinSubEnum S).toSub k.down).property⟩ :
        { x : X // S.val x }) = (getFinSubEnum S).toSub k.down := rfl
    rw [h1, (getFinSubEnum S).of_to]
  map_trans := fun {S₁ S₂ S₃} h₁ h₂ => funext fun k => by
    dsimp only [finSubInclFn, SetCat]
    apply congrArg ULift.up
    have h1 : ((getFinSubEnum S₂).toSub ((getFinSubEnum S₂).ofSub
        ⟨((getFinSubEnum S₁).toSub k.down).val, h₁ _ ((getFinSubEnum S₁).toSub k.down).property⟩)).val =
        ((getFinSubEnum S₁).toSub k.down).val :=
      congrArg Subtype.val ((getFinSubEnum S₂).to_of _)
    congr 1
    exact Subtype.ext h1.symm

private noncomputable def finSubSetCocone (X : Type u) :
    DirCocone SetCat.{u} (finSubSetDiag X) where
  pt := X
  ι := fun S k => ((getFinSubEnum S).toSub k.down).val
  comm := fun {S₁ S₂} h => funext fun k => by
    dsimp only [SetCat, finSubSetDiag, finSubInclFn]
    exact congrArg Subtype.val ((getFinSubEnum S₂).to_of _)

private theorem finSubSetCocone_isDirColim (X : Type u) :
    IsDirColim SetCat.{u} (finSubSetCocone X) := by
  intro c'
  let u : X → c'.pt := fun x =>
    c'.ι (finSubSingleton x) (ULift.up ((getFinSubEnum (finSubSingleton x)).ofSub ⟨x, rfl⟩))
  refine ⟨u, fun S => funext fun k => ?_, fun u' hu' => funext fun x => ?_⟩
  · dsimp only [SetCat, finSubSetCocone, u]
    let x := ((getFinSubEnum S).toSub k.down).val
    have hle : (finSubPoset X).le (finSubSingleton x) S := fun y hy => by
      rw [hy]; exact ((getFinSubEnum S).toSub k.down).property
    have hcomm := congrFun (c'.comm hle) (ULift.up ((getFinSubEnum (finSubSingleton x)).ofSub ⟨x, rfl⟩))
    dsimp only [SetCat, finSubSetDiag, finSubInclFn] at hcomm
    have hpt : ((getFinSubEnum (finSubSingleton x)).toSub
        ((getFinSubEnum (finSubSingleton x)).ofSub ⟨x, rfl⟩)).val = x :=
      congrArg Subtype.val ((getFinSubEnum (finSubSingleton x)).to_of ⟨x, rfl⟩)
    have hsub : (⟨((getFinSubEnum (finSubSingleton x)).toSub
        ((getFinSubEnum (finSubSingleton x)).ofSub ⟨x, rfl⟩)).val,
        hle _ ((getFinSubEnum (finSubSingleton x)).toSub
          ((getFinSubEnum (finSubSingleton x)).ofSub ⟨x, rfl⟩)).property⟩ : { y : X // S.val y }) =
        (getFinSubEnum S).toSub k.down := Subtype.ext hpt
    rw [← hcomm, hsub, (getFinSubEnum S).of_to]; rfl
  · have h1 := congrFun (hu' (finSubSingleton x))
      (ULift.up ((getFinSubEnum (finSubSingleton x)).ofSub ⟨x, rfl⟩))
    dsimp only [SetCat, finSubSetCocone, u] at h1 ⊢
    have hpt : ((getFinSubEnum (finSubSingleton x)).toSub
        ((getFinSubEnum (finSubSingleton x)).ofSub ⟨x, rfl⟩)).val = x :=
      congrArg Subtype.val ((getFinSubEnum (finSubSingleton x)).to_of ⟨x, rfl⟩)
    exact Eq.trans (congrArg u' hpt.symm) h1

private noncomputable def finSubEDiag {ObjE : Type (u + 1)} {E : Cat.{u + 1, u} ObjE}
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (X : Type u) : DirDiag E (finSubPoset X) where
  obj := fun S => f0Obj F (getFinSubEnum S).sz
  map := fun h => f0Map F hFcompat (finSubInclFn h)
  map_refl := fun S => by
    have hfn : finSubInclFn ((finSubPoset X).refl S) = fun k => k := funext fun k => by
      dsimp only [finSubInclFn]
      exact (getFinSubEnum S).of_to k
    rw [hfn, f0Map_id]
  map_trans := fun {S₁ S₂ S₃} h₁ h₂ => by
    have hfn : finSubInclFn ((finSubPoset X).trans h₁ h₂) =
        fun k => finSubInclFn h₂ (finSubInclFn h₁ k) := funext fun k => by
      dsimp only [finSubInclFn]
      congr 1
      apply Subtype.ext
      exact (congrArg Subtype.val ((getFinSubEnum S₂).to_of
        ⟨((getFinSubEnum S₁).toSub k).val, h₁ _ ((getFinSubEnum S₁).toSub k).property⟩)).symm
    rw [hfn, f0Map_comp]

private theorem finSubMap_comm {X Y : Type u} (f : X → Y) {S₁ S₂ : FinSub X}
    (h : (finSubPoset X).le S₁ S₂) :
    (fun k => finSubMapFn f S₂ (finSubInclFn h k)) =
    (fun k => finSubInclFn (S₁ := finSubImg f S₁) (S₂ := finSubImg f S₂) (fun _ ⟨x, hx, heq⟩ => ⟨x, h x hx, heq⟩) (finSubMapFn f S₁ k)) := by
  funext k
  dsimp only [finSubMapFn, finSubInclFn]
  congr 1
  apply Subtype.ext
  have h1 : ((getFinSubEnum S₂).toSub ((getFinSubEnum S₂).ofSub
      ⟨((getFinSubEnum S₁).toSub k).val, h _ ((getFinSubEnum S₁).toSub k).property⟩)).val =
      ((getFinSubEnum S₁).toSub k).val :=
    congrArg Subtype.val ((getFinSubEnum S₂).to_of
      ⟨((getFinSubEnum S₁).toSub k).val, h _ ((getFinSubEnum S₁).toSub k).property⟩)
  have hmem : (finSubImg f S₁).val (f ((getFinSubEnum S₁).toSub k).val) :=
    Exists.intro ((getFinSubEnum S₁).toSub k).val ⟨((getFinSubEnum S₁).toSub k).property, rfl⟩
  have h2 : ((getFinSubEnum (finSubImg f S₁)).toSub ((getFinSubEnum (finSubImg f S₁)).ofSub
      ⟨f ((getFinSubEnum S₁).toSub k).val, hmem⟩)).val =
      f ((getFinSubEnum S₁).toSub k).val :=
    congrArg Subtype.val ((getFinSubEnum (finSubImg f S₁)).to_of
      ⟨f ((getFinSubEnum S₁).toSub k).val, hmem⟩)
  exact Eq.trans (congrArg f h1) h2.symm

-- Build `G : Functor SetCat E` and verify all properties
private theorem part2_colimit_exists
    (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE) (hE : HasDirColims E)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n) :
    ∃ (G : Functor SetCat.{u} E),
      PreservesDirColims G ∧ CoconeNatIso E F hFcompat G := by
  let colX : ∀ X : Type u, DirCocone E (finSubEDiag F hFcompat X) :=
    fun X => Classical.choose (hE (finSubPoset X) (finSubEDiag F hFcompat X))
  let hcolX : ∀ X : Type u, IsDirColim E (colX X) :=
    fun X => Classical.choose_spec (hE (finSubPoset X) (finSubEDiag F hFcompat X))
  let mapCocone : ∀ {X Y : Type u} (f : X → Y), DirCocone E (finSubEDiag F hFcompat X) :=
    fun {X Y} f => {
      pt := (colX Y).pt
      ι := fun S => E.comp ((colX Y).ι (finSubImg f S)) (f0Map F hFcompat (finSubMapFn f S))
      comm := fun {S₁ S₂} h => by
        dsimp only [finSubEDiag]
        rw [E.comp_assoc, ← f0Map_comp, finSubMap_comm f h, f0Map_comp, ← E.comp_assoc]
        have hle : (finSubPoset Y).le (finSubImg f S₁) (finSubImg f S₂) :=
          fun _ ⟨x, hx, heq⟩ => ⟨x, h x hx, heq⟩
        have hc := (colX Y).comm hle
        dsimp only [finSubEDiag] at hc
        rw [hc]
    }
  let Gmap : ∀ {X Y : Type u} (f : X → Y), E.Hom (colX X).pt (colX Y).pt :=
    fun {X Y} f => Classical.choose (hcolX X (mapCocone f))
  have hGmap_comm : ∀ {X Y : Type u} (f : X → Y) (S : FinSub X),
      E.comp (Gmap f) ((colX X).ι S) =
        E.comp ((colX Y).ι (finSubImg f S)) (f0Map F hFcompat (finSubMapFn f S)) :=
    fun {X _} f S => (Classical.choose_spec (hcolX X (mapCocone f))).1 S
  have hGmap_uniq : ∀ {X Y : Type u} (f : X → Y) (u' : E.Hom (colX X).pt (colX Y).pt),
      (∀ S, E.comp u' ((colX X).ι S) =
        E.comp ((colX Y).ι (finSubImg f S)) (f0Map F hFcompat (finSubMapFn f S))) →
      u' = Gmap f :=
    fun {X _} f u' hu' => (Classical.choose_spec (hcolX X (mapCocone f))).2 u' hu'
  let G : Functor SetCat.{u} E := {
    obj := fun X => (colX X).pt
    map := fun f => Gmap f
    map_id := fun X => by
      symm
      apply hGmap_uniq (SetCat.id X) (E.id (colX X).pt)
      intro S
      rw [E.id_comp]
      have hle : (finSubPoset X).le (finSubImg (SetCat.id X) S) S := fun x ⟨x', hx', heq⟩ => by
        dsimp only [SetCat] at heq; rw [← heq]; exact hx'
      have hfn : (fun k => finSubInclFn hle (finSubMapFn (SetCat.id X) S k)) = fun k => k := by
        funext k
        dsimp only [finSubInclFn, finSubMapFn, SetCat]
        have hm : (finSubImg (SetCat.id X) S).val ((getFinSubEnum S).toSub k).val :=
          ⟨((getFinSubEnum S).toSub k).val, ((getFinSubEnum S).toSub k).property, rfl⟩
        have h1 := congrArg Subtype.val ((getFinSubEnum (finSubImg (SetCat.id X) S)).to_of ⟨_, hm⟩)
        have h2 : (⟨((getFinSubEnum (finSubImg (SetCat.id X) S)).toSub
            ((getFinSubEnum (finSubImg (SetCat.id X) S)).ofSub ⟨_, hm⟩)).val,
            hle _ ((getFinSubEnum (finSubImg (SetCat.id X) S)).toSub
              ((getFinSubEnum (finSubImg (SetCat.id X) S)).ofSub ⟨_, hm⟩)).property⟩ : { x : X // S.val x }) =
            (getFinSubEnum S).toSub k := Subtype.ext h1
        rw [h2, (getFinSubEnum S).of_to]
      have hc := (colX X).comm hle
      dsimp only [finSubEDiag] at hc
      rw [← hc]; erw [E.comp_assoc, ← f0Map_comp, hfn, f0Map_id, E.comp_id]
    map_comp := fun {X Y Z} g f => by
      symm
      apply hGmap_uniq (SetCat.comp g f) (E.comp (Gmap g) (Gmap f))
      intro S
      erw [E.comp_assoc]; rw [hGmap_comm f S]; erw [← E.comp_assoc]
      rw [hGmap_comm g (finSubImg f S)]; erw [E.comp_assoc, ← f0Map_comp]
      have hle : (finSubPoset Z).le (finSubImg (SetCat.comp g f) S) (finSubImg g (finSubImg f S)) :=
        fun z ⟨x, hx, heq⟩ => ⟨f x, ⟨x, hx, rfl⟩, heq⟩
      have hfn : (fun k => finSubInclFn hle (finSubMapFn (SetCat.comp g f) S k)) =
          (fun k => finSubMapFn g (finSubImg f S) (finSubMapFn f S k)) := by
        funext k
        dsimp only [finSubInclFn, finSubMapFn, SetCat]
        congr 1
        apply Subtype.ext
        have hm1 : (finSubImg (SetCat.comp g f) S).val (g (f ((getFinSubEnum S).toSub k).val)) :=
          ⟨((getFinSubEnum S).toSub k).val, ((getFinSubEnum S).toSub k).property, rfl⟩
        have hm2 : (finSubImg f S).val (f ((getFinSubEnum S).toSub k).val) :=
          ⟨((getFinSubEnum S).toSub k).val, ((getFinSubEnum S).toSub k).property, rfl⟩
        have h1 := congrArg Subtype.val ((getFinSubEnum (finSubImg (SetCat.comp g f) S)).to_of ⟨_, hm1⟩)
        have h2 := congrArg Subtype.val ((getFinSubEnum (finSubImg f S)).to_of ⟨_, hm2⟩)
        exact Eq.trans h1 (congrArg g h2.symm)
      have hc := (colX Z).comm hle
      dsimp only [finSubEDiag] at hc
      rw [← hc]; erw [E.comp_assoc, ← f0Map_comp, hfn]; rfl
  }
  -- Helper: any map `m : Fin k → X` induces a canonical map `f0Obj F k → G.obj X`
  let mapFromFin : ∀ {X : Type u} {k : Nat} (e : Fin k → X), E.Hom (f0Obj F k) (G.obj X) :=
    fun {X} {k} e =>
      let S := finSubOfMap k e
      E.comp ((colX X).ι S) (f0Map F hFcompat (fun j => (getFinSubEnum S).ofSub ⟨e j, j, rfl⟩))
  have hMapFromFin_nat : ∀ {X Y : Type u} {k : Nat} (f : X → Y) (e : Fin k → X),
      E.comp (G.map f) (mapFromFin e) = mapFromFin (fun j => f (e j)) := fun {X Y} {k} f e => by
    dsimp only [G, mapFromFin]
    erw [← E.comp_assoc, hGmap_comm f (finSubOfMap k e), E.comp_assoc, ← f0Map_comp]
    let S₁ := finSubImg f (finSubOfMap k e)
    let S₂ := finSubOfMap k (fun j => f (e j))
    have hle : (finSubPoset Y).le S₁ S₂ := fun y ⟨x, ⟨j, hj⟩, heq⟩ => ⟨j, by dsimp only; rw [hj, heq]⟩
    have hc := (colX Y).comm hle
    dsimp only [finSubEDiag] at hc
    rw [← hc]; erw [E.comp_assoc, ← f0Map_comp]
    congr 1
    congr 1
    funext j
    dsimp only [finSubInclFn, finSubMapFn]
    congr 1
    apply Subtype.ext
    have hm0 : (finSubOfMap k e).val (e j) := ⟨j, rfl⟩
    have h2 := congrArg Subtype.val ((getFinSubEnum (finSubOfMap k e)).to_of ⟨e j, hm0⟩)
    let x' := ((getFinSubEnum (finSubOfMap k e)).toSub ((getFinSubEnum (finSubOfMap k e)).ofSub ⟨e j, hm0⟩))
    have hm1 : S₁.val (f x'.val) := ⟨x'.val, x'.property, rfl⟩
    have h1 := congrArg Subtype.val ((getFinSubEnum S₁).to_of ⟨f x'.val, hm1⟩)
    exact Eq.trans h1 (congrArg f h2)
  have hMapFromFin_pre : ∀ {X : Type u} {k₁ k₂ : Nat} (e : Fin k₂ → X) (g : Fin k₁ → Fin k₂),
      E.comp (mapFromFin e) (f0Map F hFcompat g) = mapFromFin (fun j => e (g j)) :=
    fun {X} {k₁ k₂} e g => by
      dsimp only [mapFromFin]
      erw [E.comp_assoc, ← f0Map_comp]
      let S₁ := finSubOfMap k₁ (fun j => e (g j))
      let S₂ := finSubOfMap k₂ e
      have hle : (finSubPoset X).le S₁ S₂ := fun x ⟨j, hj⟩ => ⟨g j, hj⟩
      have hc := (colX X).comm hle
      dsimp only [finSubEDiag] at hc
      rw [← hc]; erw [E.comp_assoc, ← f0Map_comp]
      congr 1
      congr 1
      funext j
      dsimp only [finSubInclFn]
      congr 1
      apply Subtype.ext
      exact (congrArg Subtype.val ((getFinSubEnum S₁).to_of ⟨e (g j), j, rfl⟩)).symm
  have hMapFromFin_enum : ∀ {X : Type u} (S : FinSub X),
      mapFromFin (fun j => ((getFinSubEnum S).toSub j).val) = (colX X).ι S := fun {X} S => by
    dsimp only [mapFromFin]
    let S' := finSubOfMap (getFinSubEnum S).sz (fun j => ((getFinSubEnum S).toSub j).val)
    have hle : (finSubPoset X).le S' S := fun x ⟨j, hj⟩ => by
      rw [← hj]; exact ((getFinSubEnum S).toSub j).property
    have hc := (colX X).comm hle
    dsimp only [finSubEDiag] at hc
    rw [← hc]; erw [E.comp_assoc, ← f0Map_comp]
    have hfn : (fun j => finSubInclFn hle ((getFinSubEnum S').ofSub
        ⟨((getFinSubEnum S).toSub j).val, j, rfl⟩)) = fun j => j := by
      funext j
      dsimp only [finSubInclFn]
      have hm : S'.val ((getFinSubEnum S).toSub j).val := ⟨j, rfl⟩
      have h1 := congrArg Subtype.val ((getFinSubEnum S').to_of ⟨_, hm⟩)
      have h2 : (⟨((getFinSubEnum S').toSub ((getFinSubEnum S').ofSub ⟨_, hm⟩)).val,
          hle _ ((getFinSubEnum S').toSub ((getFinSubEnum S').ofSub ⟨_, hm⟩)).property⟩ : { x : X // S.val x }) =
          (getFinSubEnum S).toSub j := Subtype.ext h1
      rw [h2, (getFinSubEnum S).of_to]
    rw [hfn, f0Map_id, E.comp_id]
  -- 1. Prove `PreservesDirColims G`
  have hGpres : PreservesDirColims G := by
    intro I D c hc ψ
    let liftPhi : ∀ (S : FinSub c.pt), E.Hom (f0Obj F (getFinSubEnum S).sz) ψ.pt := fun S =>
      let hex := dir_fin_lift_set hc (getFinSubEnum S).sz (fun j => ((getFinSubEnum S).toSub j).val)
      let i := Classical.choose hex
      let u := Classical.choose (Classical.choose_spec hex)
      E.comp (ψ.ι i) (mapFromFin u)
    have hLiftIndep : ∀ (S : FinSub c.pt) (i : I.Idx) (u : Fin (getFinSubEnum S).sz → D.obj i),
        (∀ j, c.ι i (u j) = ((getFinSubEnum S).toSub j).val) →
        E.comp (ψ.ι i) (mapFromFin u) = liftPhi S := fun S i u hu => by
      dsimp only [liftPhi]
      let hex := dir_fin_lift_set hc (getFinSubEnum S).sz (fun j => ((getFinSubEnum S).toSub j).val)
      let i₀ := Classical.choose hex
      let u₀ := Classical.choose (Classical.choose_spec hex)
      have hu₀ : ∀ j, c.ι i₀ (u₀ j) = ((getFinSubEnum S).toSub j).val :=
        Classical.choose_spec (Classical.choose_spec hex)
      rcases I.directed i i₀ with ⟨l, hl, hl₀⟩
      have hEq_l : ∀ j, c.ι l (D.map hl (u j)) = c.ι l (D.map hl₀ (u₀ j)) := fun j => by
        have h1 := congrFun (c.comm hl) (u j)
        have h2 := congrFun (c.comm hl₀) (u₀ j)
        dsimp only [SetCat] at h1 h2
        rw [h1, h2, hu j, hu₀ j]
      rcases dir_fin_eq_set hc (getFinSubEnum S).sz l
        (fun j => D.map hl (u j)) (fun j => D.map hl₀ (u₀ j)) hEq_l with ⟨l', hll', hl'⟩
      have hfn : (fun j => D.map (I.trans hl hll') (u j)) =
          (fun j => D.map (I.trans hl₀ hll') (u₀ j)) := funext fun j => by
        have ht1 := congrFun (D.map_trans hl hll') (u j)
        have ht2 := congrFun (D.map_trans hl₀ hll') (u₀ j)
        dsimp only [SetCat] at ht1 ht2
        rw [ht1, ht2, hl' j]
      have hc1 := ψ.comm (I.trans hl hll')
      have hc2 := ψ.comm (I.trans hl₀ hll')
      dsimp only [mapDirDiag] at hc1 hc2
      rw [← hc1]; erw [E.comp_assoc, hMapFromFin_nat, ← hc2, E.comp_assoc, hMapFromFin_nat, hfn]
    let coc : DirCocone E (finSubEDiag F hFcompat c.pt) := {
      pt := ψ.pt
      ι := liftPhi
      comm := fun {S₁ S₂} h => by
        dsimp only [finSubEDiag]
        rcases dir_fin_lift_set hc (getFinSubEnum S₂).sz (fun j => ((getFinSubEnum S₂).toSub j).val)
          with ⟨i, u₂, hu₂⟩
        rw [← hLiftIndep S₂ i u₂ hu₂]; erw [E.comp_assoc, hMapFromFin_pre]
        apply hLiftIndep S₁ i (fun j => u₂ (finSubInclFn h j))
        intro j
        rw [hu₂ (finSubInclFn h j)]
        exact congrArg Subtype.val ((getFinSubEnum S₂).to_of _)
    }
    rcases hcolX c.pt coc with ⟨h, hh, hh_uniq⟩
    refine ⟨h, fun i => ?_, fun h' hh' => ?_⟩
    · rcases hcolX (D.obj i) {
        pt := ψ.pt
        ι := fun S => E.comp (ψ.ι i) ((colX (D.obj i)).ι S)
        comm := fun hij => by erw [E.comp_assoc, (colX (D.obj i)).comm hij]
      } with ⟨u0, _, hu0_uniq⟩
      have h1 : E.comp h (G.map (c.ι i)) = u0 := hu0_uniq (E.comp h (G.map (c.ι i))) (fun S => by
        erw [E.comp_assoc, hGmap_comm (c.ι i) S, ← E.comp_assoc, hh (finSubImg (c.ι i) S)]
        dsimp only [coc]
        let T := finSubImg (c.ι i) S
        let uT : Fin (getFinSubEnum T).sz → D.obj i := fun k =>
          Classical.choose ((getFinSubEnum T).toSub k).property
        have huT : ∀ k, c.ι i (uT k) = ((getFinSubEnum T).toSub k).val := fun k =>
          (Classical.choose_spec ((getFinSubEnum T).toSub k).property).2
        rw [← hLiftIndep T i uT huT]; erw [E.comp_assoc, hMapFromFin_pre]
        have hEq_i : ∀ j : Fin (getFinSubEnum S).sz,
            c.ι i (uT (finSubMapFn (c.ι i) S j)) = c.ι i ((getFinSubEnum S).toSub j).val := fun j => by
          rw [huT (finSubMapFn (c.ι i) S j)]
          dsimp only [finSubMapFn]
          exact congrArg Subtype.val ((getFinSubEnum T).to_of
            ⟨c.ι i ((getFinSubEnum S).toSub j).val,
             ⟨((getFinSubEnum S).toSub j).val, ((getFinSubEnum S).toSub j).property, rfl⟩⟩)
        rcases dir_fin_eq_set hc (getFinSubEnum S).sz i
          (fun j => uT (finSubMapFn (c.ι i) S j))
          (fun j => ((getFinSubEnum S).toSub j).val) hEq_i with ⟨l, hil, hl⟩
        have hψ := ψ.comm hil
        dsimp only [mapDirDiag] at hψ
        rw [← hψ]; erw [E.comp_assoc, hMapFromFin_nat, funext hl, ← hMapFromFin_nat, ← E.comp_assoc, hψ, hMapFromFin_enum S]; rfl)
      have h2 : ψ.ι i = u0 := hu0_uniq (ψ.ι i) (fun _ => rfl)
      exact Eq.trans h1 h2.symm
    · apply hh_uniq h'
      intro S
      dsimp only [coc]
      rcases dir_fin_lift_set hc (getFinSubEnum S).sz (fun j => ((getFinSubEnum S).toSub j).val)
        with ⟨i, u, hu⟩
      rw [← hLiftIndep S i u hu]
      have hcomm := hh' i
      dsimp only [mapDirCocone] at hcomm
      rw [← hcomm]; erw [E.comp_assoc, hMapFromFin_nat]
      have hfn : (fun j => c.ι i (u j)) = fun j => ((getFinSubEnum S).toSub j).val := funext hu
      rw [hfn, hMapFromFin_enum S]; rfl
  -- 2. Prove `CoconeNatIso E F hFcompat G`
  let cocF0 : ∀ m : Nat, DirCocone E (finSubEDiag F hFcompat (ULift.{u} (Fin m))) := fun m => {
    pt := f0Obj F m
    ι := fun S => f0Map F hFcompat (fun j => ((getFinSubEnum S).toSub j).val.down)
    comm := fun {S₁ S₂} h => by
      dsimp only [finSubEDiag]
      rw [← f0Map_comp]
      congr 1
      funext j
      dsimp only [finSubInclFn]
      exact congrArg (fun x : { x : ULift.{u} (Fin m) // S₂.val x } => x.val.down)
        ((getFinSubEnum S₂).to_of
          ⟨((getFinSubEnum S₁).toSub j).val, h _ ((getFinSubEnum S₁).toSub j).property⟩)
  }
  let toF0 : ∀ m : Nat, E.Hom (G.obj (ULift.{u} (Fin m))) (f0Obj F m) := fun m =>
    Classical.choose (hcolX (ULift.{u} (Fin m)) (cocF0 m))
  have hToF0_comm : ∀ (m : Nat) (S : FinSub (ULift.{u} (Fin m))),
      E.comp (toF0 m) ((colX (ULift.{u} (Fin m))).ι S) =
        f0Map F hFcompat (fun j => ((getFinSubEnum S).toSub j).val.down) :=
    fun m S => (Classical.choose_spec (hcolX (ULift.{u} (Fin m)) (cocF0 m))).1 S
  let ofF0 : ∀ m : Nat, E.Hom (f0Obj F m) (G.obj (ULift.{u} (Fin m))) := fun m =>
    mapFromFin (fun j : Fin m => ULift.up j)
  let hIsoF0 : ∀ m : Nat, Iso E (G.obj (ULift.{u} (Fin m))) (f0Obj F m) := fun m => {
    hom := toF0 m
    inv := ofF0 m
    hom_inv := by
      dsimp only [ofF0, mapFromFin]
      erw [← E.comp_assoc, hToF0_comm, ← f0Map_comp]
      have hfn : (fun j : Fin m => ((getFinSubEnum (finSubOfMap m (fun k => ULift.up k))).toSub
          ((getFinSubEnum (finSubOfMap m (fun k => ULift.up k))).ofSub ⟨ULift.up j, j, rfl⟩)).val.down) =
          fun j => j := funext fun j =>
        congrArg (fun x : { x : ULift.{u} (Fin m) // _ } => x.val.down)
          ((getFinSubEnum (finSubOfMap m (fun k => ULift.up k))).to_of ⟨ULift.up j, j, rfl⟩)
      rw [hfn, f0Map_id]
    inv_hom := by
      rcases hcolX (ULift.{u} (Fin m)) (colX (ULift.{u} (Fin m))) with ⟨u0, _, hu0_uniq⟩
      have h1 : E.comp (ofF0 m) (toF0 m) = u0 := hu0_uniq (E.comp (ofF0 m) (toF0 m)) (fun S => by
        erw [E.comp_assoc, hToF0_comm]
        dsimp only [ofF0]
        erw [hMapFromFin_pre]
        exact hMapFromFin_enum S)
      have h2 : E.id (G.obj (ULift.{u} (Fin m))) = u0 := hu0_uniq _ (fun S => E.id_comp _)
      exact Eq.trans h1 h2.symm
  }
  have hToF0_nat : ∀ {a b : Nat} (f : Fin a → Fin b),
      E.comp (toF0 b) (G.map (fun x : ULift.{u} (Fin a) => ULift.up (f x.down))) =
      E.comp (f0Map F hFcompat f) (toF0 a) := fun {a b} f => by
    rcases hcolX (ULift.{u} (Fin a)) {
      pt := f0Obj F b
      ι := fun S => f0Map F hFcompat (fun j => f ((getFinSubEnum S).toSub j).val.down)
      comm := fun {S₁ S₂} h => by
        dsimp only [finSubEDiag]
        rw [← f0Map_comp]
        congr 1
        funext j
        dsimp only [finSubInclFn]
        exact congrArg (fun x : { x : ULift.{u} (Fin a) // S₂.val x } => f x.val.down)
          ((getFinSubEnum S₂).to_of
            ⟨((getFinSubEnum S₁).toSub j).val, h _ ((getFinSubEnum S₁).toSub j).property⟩)
    } with ⟨u0, _, hu0_uniq⟩
    have h1 := hu0_uniq (E.comp (toF0 b) (G.map (fun x => ULift.up (f x.down)))) (fun S => by
      erw [E.comp_assoc, hGmap_comm, ← E.comp_assoc, hToF0_comm, ← f0Map_comp]
      congr 1
      funext j
      dsimp only [finSubMapFn]
      have hm : (finSubImg (fun x : ULift.{u} (Fin a) => ULift.up (f x.down)) S).val
          (ULift.up (f ((getFinSubEnum S).toSub j).val.down)) :=
        ⟨((getFinSubEnum S).toSub j).val, ((getFinSubEnum S).toSub j).property, rfl⟩
      exact congrArg (fun x : { x : ULift.{u} (Fin b) // _ } => x.val.down)
        ((getFinSubEnum (finSubImg (fun x : ULift.{u} (Fin a) => ULift.up (f x.down)) S)).to_of ⟨_, hm⟩))
    have h2 := hu0_uniq (E.comp (f0Map F hFcompat f) (toF0 a)) (fun S => by
      erw [E.comp_assoc, hToF0_comm, ← f0Map_comp])
    exact Eq.trans h1 h2.symm
  let castIsoR : ∀ {A B B' : ObjE} (_h : B = B'), Iso E A B → Iso E A B' :=
    fun {A B B'} h e => h ▸ e
  have hCastIsoR_nat : ∀ {A₁ A₂ B₁ B₂ B₁' B₂' : ObjE}
      (h₁ : B₁ = B₁') (h₂ : B₂ = B₂')
      (e₁ : Iso E A₁ B₁) (e₂ : Iso E A₂ B₂)
      (gA : E.Hom A₁ A₂) (gB : E.Hom B₁' B₂'),
      E.comp e₂.hom gA = E.comp (castHom E h₁.symm h₂.symm gB) e₁.hom →
      E.comp (castIsoR h₂ e₂).hom gA = E.comp gB (castIsoR h₁ e₁).hom := by
    intro A₁ A₂ B₁ B₂ B₁' B₂' h₁ h₂ e₁ e₂ gA gB hnat
    cases h₁; cases h₂; exact hnat
  have hCastIsoR_trans : ∀ {A B B' B'' : ObjE} (h₁ : B = B') (h₂ : B' = B'') (e : Iso E A B),
      (h₂ ▸ (castIsoR h₁ e).hom) = (castIsoR (Eq.trans h₁ h₂) e).hom := by
    intro A B B' B'' h₁ h₂ e; cases h₁; cases h₂; rfl
  let α : ∀ n : Nat, NatIso (functorComp G (finSetLeToSet.{u} n)) (F n) := fun n => {
    app := fun X =>
      castIsoR (fCompat_obj F hFcompat X.down.property (finSelf.{u} X.down.val)).symm
        (hIsoF0 X.down.val)
    naturality := fun {X Y} f => by
      dsimp only [functorComp, finSetLeToSet]
      have hnat := hToF0_nat f.down
      have hf := f0Map_eq_in F hFcompat X.down.property Y.down.property f.down
      rw [hf] at hnat
      exact hCastIsoR_nat
        (fCompat_obj F hFcompat X.down.property (finSelf.{u} X.down.val)).symm
        (fCompat_obj F hFcompat Y.down.property (finSelf.{u} Y.down.val)).symm
        (hIsoF0 X.down.val) (hIsoF0 Y.down.val)
        (G.map (fun x : ULift.{u} (Fin X.down.val) => ULift.up (f.down x.down)))
        ((F n).map f) hnat
  }
  refine ⟨G, hGpres, α, fun n m h X => ?_⟩
  dsimp only [α]
  exact hCastIsoR_trans
    (fCompat_obj F hFcompat (Nat.le_trans X.down.property h) (finSelf.{u} X.down.val)).symm
    (fCompat_obj F hFcompat h X)
    (hIsoF0 X.down.val)

-- Uniqueness of `G` up to `NatIso`
private theorem part2_colimit_unique
    (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (G₁ G₂ : Functor SetCat.{u} E)
    (hG₁ : PreservesDirColims G₁) (hG₂ : PreservesDirColims G₂)
    (hα₁ : CoconeNatIso E F hFcompat G₁) (hα₂ : CoconeNatIso E F hFcompat G₂) :
    Nonempty (NatIso G₁ G₂) := by
  rcases hα₁ with ⟨α₁, hcompat₁⟩
  rcases hα₂ with ⟨α₂, hcompat₂⟩
  let γ : ∀ m : Nat, Iso E (G₁.obj (ULift.{u} (Fin m))) (G₂.obj (ULift.{u} (Fin m))) := fun m =>
    iso_comp E (iso_symm E ((α₂ m).app (finSelf.{u} m))) ((α₁ m).app (finSelf.{u} m))
  have hγ_eq : ∀ {m M : Nat} (h : m ≤ M),
      (γ m).hom =
        E.comp ((α₂ M).app ((finSetLeIncl.{u} h).obj (finSelf.{u} m))).inv
               ((α₁ M).app ((finSetLeIncl.{u} h).obj (finSelf.{u} m))).hom := fun {m M} h => by
    dsimp only [γ, iso_comp, iso_symm]
    have hIsoCompCast : ∀ {X Y₁ Y₂ Z : ObjE} (heq : Y₁ = Y₂)
        (e₁ : Iso E X Y₁) (e₂ : Iso E X Y₂) (f₁ : Iso E Z Y₁) (f₂ : Iso E Z Y₂),
        (heq ▸ e₁.hom) = e₂.hom → (heq ▸ f₁.hom) = f₂.hom →
        E.comp f₂.inv e₂.hom = E.comp f₁.inv e₁.hom := by
      intro X Y₁ Y₂ Z heq e₁ e₂ f₁ f₂ he hf
      cases heq
      dsimp only at he hf
      have hfinv : f₂.inv = f₁.inv := by
        calc f₂.inv = E.comp (E.id Z) f₂.inv := (E.id_comp _).symm
          _ = E.comp (E.comp f₁.inv f₁.hom) f₂.inv := by rw [f₁.inv_hom]
          _ = E.comp f₁.inv (E.comp f₁.hom f₂.inv) := E.comp_assoc _ _ _
          _ = E.comp f₁.inv (E.comp f₂.hom f₂.inv) := by rw [hf]
          _ = E.comp f₁.inv (E.id Y₁) := by rw [f₂.hom_inv]
          _ = f₁.inv := E.comp_id _
      rw [hfinv, he]
    exact hIsoCompCast (fCompat_obj F hFcompat h (finSelf.{u} m))
      ((α₁ M).app ((finSetLeIncl.{u} h).obj (finSelf.{u} m))) ((α₁ m).app (finSelf.{u} m))
      ((α₂ M).app ((finSetLeIncl.{u} h).obj (finSelf.{u} m))) ((α₂ m).app (finSelf.{u} m))
      (hcompat₁ m M h (finSelf.{u} m)) (hcompat₂ m M h (finSelf.{u} m))
  have hγ_nat : ∀ {a b : Nat} (f : Fin a → Fin b),
      E.comp (γ b).hom (G₁.map (fun x : ULift.{u} (Fin a) => ULift.up (f x.down))) =
      E.comp (G₂.map (fun x : ULift.{u} (Fin a) => ULift.up (f x.down))) (γ a).hom := fun {a b} f => by
    let M := Nat.max a b
    have ha : a ≤ M := Nat.le_max_left a b
    have hb : b ≤ M := Nat.le_max_right a b
    rw [hγ_eq ha, hγ_eq hb]
    have hn1 := (α₁ M).naturality (X := (finSetLeIncl.{u} ha).obj (finSelf.{u} a))
      (Y := (finSetLeIncl.{u} hb).obj (finSelf.{u} b)) (ULift.up f)
    have hn2 := (α₂ M).naturality (X := (finSetLeIncl.{u} ha).obj (finSelf.{u} a))
      (Y := (finSetLeIncl.{u} hb).obj (finSelf.{u} b)) (ULift.up f)
    dsimp only [functorComp, finSetLeToSet] at hn1 hn2
    erw [E.comp_assoc, hn1, ← E.comp_assoc]
    have hn2' : E.comp ((α₂ M).app ((finSetLeIncl.{u} hb).obj (finSelf.{u} b))).inv
        ((F M).map (X := (finSetLeIncl.{u} ha).obj (finSelf.{u} a))
                   (Y := (finSetLeIncl.{u} hb).obj (finSelf.{u} b)) (ULift.up f)) =
        E.comp (G₂.map (fun x : ULift.{u} (Fin a) => ULift.up (f x.down)))
          ((α₂ M).app ((finSetLeIncl.{u} ha).obj (finSelf.{u} a))).inv := by
      have h1 := congrArg (fun g => E.comp ((α₂ M).app _).inv (E.comp g ((α₂ M).app _).inv)) hn2
      erw [E.comp_assoc ((α₂ M).app _).hom, ← E.comp_assoc ((α₂ M).app _).inv ((α₂ M).app _).hom, ((α₂ M).app _).inv_hom, E.id_comp] at h1
      erw [E.comp_assoc ((F M).map _), ((α₂ M).app _).hom_inv, E.comp_id] at h1
      exact h1.symm
    erw [hn2', E.comp_assoc]; rfl
  -- Now extend `γ` to all `X : Type u` using `finSubSetCocone X` and `hG₁, hG₂`
  let col1 : ∀ X : Type u, DirCocone E (mapDirDiag G₁ (finSubSetDiag X)) :=
    fun X => mapDirCocone G₁ (finSubSetCocone X)
  let col2 : ∀ X : Type u, DirCocone E (mapDirDiag G₂ (finSubSetDiag X)) :=
    fun X => mapDirCocone G₂ (finSubSetCocone X)
  have hcol1 : ∀ X : Type u, IsDirColim E (col1 X) :=
    fun X => hG₁ _ _ _ (finSubSetCocone_isDirColim X)
  have hcol2 : ∀ X : Type u, IsDirColim E (col2 X) :=
    fun X => hG₂ _ _ _ (finSubSetCocone_isDirColim X)
  let coc12 : ∀ X : Type u, DirCocone E (mapDirDiag G₁ (finSubSetDiag X)) := fun X => {
    pt := G₂.obj X
    ι := fun S => E.comp ((col2 X).ι S) (γ (getFinSubEnum S).sz).hom
    comm := fun {S₁ S₂} h => by
      dsimp only [mapDirDiag, finSubSetDiag]
      erw [E.comp_assoc]; rw [hγ_nat (finSubInclFn h)]; erw [← E.comp_assoc]
      exact congrArg (fun g => E.comp g (γ _).hom) ((col2 X).comm h)
  }
  let coc21 : ∀ X : Type u, DirCocone E (mapDirDiag G₂ (finSubSetDiag X)) := fun X => {
    pt := G₁.obj X
    ι := fun S => E.comp ((col1 X).ι S) (γ (getFinSubEnum S).sz).inv
    comm := fun {S₁ S₂} h => by
      dsimp only [mapDirDiag, finSubSetDiag]
      have hinv_nat : E.comp (γ (getFinSubEnum S₂).sz).inv
          (G₂.map (fun x : ULift.{u} (Fin (getFinSubEnum S₁).sz) => ULift.up (finSubInclFn h x.down))) =
          E.comp (G₁.map (fun x : ULift.{u} (Fin (getFinSubEnum S₁).sz) => ULift.up (finSubInclFn h x.down)))
            (γ (getFinSubEnum S₁).sz).inv := by
        have h1 := congrArg (fun g => E.comp (γ _).inv (E.comp g (γ _).inv)) (hγ_nat (finSubInclFn h))
        erw [E.comp_assoc (γ _).hom, ← E.comp_assoc (γ _).inv (γ _).hom, (γ _).inv_hom, E.id_comp] at h1
        erw [E.comp_assoc (G₂.map _), (γ _).hom_inv, E.comp_id] at h1
        exact h1.symm
      erw [E.comp_assoc]; rw [hinv_nat]; erw [← E.comp_assoc]
      exact congrArg (fun g => E.comp g (γ _).inv) ((col1 X).comm h)
  }
  let η : ∀ X : Type u, E.Hom (G₁.obj X) (G₂.obj X) :=
    fun X => Classical.choose (hcol1 X (coc12 X))
  have hη : ∀ (X : Type u) (S : FinSub X),
      E.comp (η X) ((col1 X).ι S) = E.comp ((col2 X).ι S) (γ (getFinSubEnum S).sz).hom :=
    fun X S => (Classical.choose_spec (hcol1 X (coc12 X))).1 S
  let ηInv : ∀ X : Type u, E.Hom (G₂.obj X) (G₁.obj X) :=
    fun X => Classical.choose (hcol2 X (coc21 X))
  have hηInv : ∀ (X : Type u) (S : FinSub X),
      E.comp (ηInv X) ((col2 X).ι S) = E.comp ((col1 X).ι S) (γ (getFinSubEnum S).sz).inv :=
    fun X S => (Classical.choose_spec (hcol2 X (coc21 X))).1 S
  refine ⟨{
    app := fun X => {
      hom := η X
      inv := ηInv X
      hom_inv := by
        rcases hcol2 X (col2 X) with ⟨u0, _, hu0⟩
        have h1 := hu0 (E.comp (η X) (ηInv X)) (fun S => by
          erw [E.comp_assoc, hηInv X S, ← E.comp_assoc, hη X S, E.comp_assoc, (γ _).hom_inv, E.comp_id])
        have h2 := hu0 (E.id (G₂.obj X)) (fun S => E.id_comp _)
        exact Eq.trans h1 h2.symm
      inv_hom := by
        rcases hcol1 X (col1 X) with ⟨u0, _, hu0⟩
        have h1 := hu0 (E.comp (ηInv X) (η X)) (fun S => by
          erw [E.comp_assoc, hη X S, ← E.comp_assoc, hηInv X S, E.comp_assoc, (γ _).inv_hom, E.comp_id])
        have h2 := hu0 (E.id (G₁.obj X)) (fun S => E.id_comp _)
        exact Eq.trans h1 h2.symm
    }
    naturality := fun {X Y} f => by
      rcases hcol1 X {
        pt := G₂.obj Y
        ι := fun S => E.comp (G₂.map f) (E.comp ((col2 X).ι S) (γ (getFinSubEnum S).sz).hom)
        comm := fun {S₁ S₂} h => by
          dsimp only [mapDirDiag, finSubSetDiag]
          erw [E.comp_assoc, E.comp_assoc, hγ_nat (finSubInclFn h), ← E.comp_assoc ((col2 X).ι S₂)]
          have hc := (col2 X).comm h
          dsimp only [mapDirDiag, finSubSetDiag] at hc
          erw [hc]; rfl
      } with ⟨u0, _, hu0⟩
      have h1 := hu0 (E.comp (η Y) (G₁.map f)) (fun S => by
        dsimp only [col1, col2, mapDirCocone]
        have hcomm : SetCat.comp f ((finSubSetCocone X).ι S) =
            SetCat.comp ((finSubSetCocone Y).ι (finSubImg f S))
              (fun k : ULift.{u} (Fin (getFinSubEnum S).sz) => ULift.up (finSubMapFn f S k.down)) := by
          funext k
          dsimp only [SetCat, finSubSetCocone, finSubMapFn]
          exact (congrArg Subtype.val ((getFinSubEnum (finSubImg f S)).to_of ⟨f ((getFinSubEnum S).toSub k.down).val, ⟨((getFinSubEnum S).toSub k.down).val, ((getFinSubEnum S).toSub k.down).property, rfl⟩⟩)).symm
        erw [E.comp_assoc, ← G₁.map_comp, hcomm, G₁.map_comp, ← E.comp_assoc, hη Y (finSubImg f S), E.comp_assoc, hγ_nat (finSubMapFn f S), ← E.comp_assoc]
        dsimp only [col2, mapDirCocone]
        erw [← G₂.map_comp, ← hcomm, G₂.map_comp, E.comp_assoc]; rfl)
      have h2 := hu0 (E.comp (G₂.map f) (η X)) (fun S => by
        erw [E.comp_assoc, hη X S]; rfl)
      exact Eq.trans h1 h2.symm
  }⟩

-- ============================================================================
-- 5. Part 3: `SetCat` is Not Essentially Small (Cantor Diagonalization)
-- ============================================================================

private theorem part3_set_not_essSmall : ¬ IsEssSmall SetCat.{u} := by
  rintro ⟨A, f, hf⟩
  let Big : Type u := (Σ a : A, f a) → Prop
  rcases hf Big with ⟨a₀, ⟨e⟩⟩
  let P : Big := fun p => ∀ (h : p.1 = a₀), ¬ e.hom (h ▸ p.2) p
  let y : f a₀ := e.inv P
  have hey : e.hom y = P := congrFun e.hom_inv P
  have hiff : e.hom y ⟨a₀, y⟩ ↔ ¬ e.hom y ⟨a₀, y⟩ := by
    constructor
    · intro h
      have hP : P ⟨a₀, y⟩ := hey ▸ h
      intro h'; exact hP rfl h'
    · intro h
      have hP : P ⟨a₀, y⟩ := fun heq => by cases heq; exact h
      exact hey.symm ▸ hP
  exact (fun h => (hiff.mp h) h) (hiff.mpr (fun h => (hiff.mp h) h))

-- ============================================================================
-- 6. Part 4: Small Directed Colimit of Small Categories in `Cat^{big}`
-- ============================================================================

private def CatObjRel {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    (p q : Σ i : I.Idx, D.Obj i) : Prop :=
  ∃ (k : I.Idx) (h₁ : I.le p.1 k) (h₂ : I.le q.1 k),
    (D.map h₁).obj p.2 = (D.map h₂).obj q.2

private theorem catObjRel_refl {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    (p : Σ i : I.Idx, D.Obj i) : CatObjRel D p p :=
  ⟨p.1, I.refl p.1, I.refl p.1, rfl⟩

private theorem catObjRel_symm {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {p q : Σ i : I.Idx, D.Obj i} (h : CatObjRel D p q) : CatObjRel D q p := by
  rcases h with ⟨k, h₁, h₂, heq⟩
  exact ⟨k, h₂, h₁, heq.symm⟩

private theorem catObjRel_trans {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {p q r : Σ i : I.Idx, D.Obj i}
    (hpq : CatObjRel D p q) (hqr : CatObjRel D q r) : CatObjRel D p r := by
  rcases hpq with ⟨k₁, hp₁, hq₁, heq₁⟩
  rcases hqr with ⟨k₂, hq₂, hr₂, heq₂⟩
  rcases I.directed k₁ k₂ with ⟨l, hk₁, hk₂⟩
  refine ⟨l, I.trans hp₁ hk₁, I.trans hr₂ hk₂, ?_⟩
  rw [D.map_trans_obj hp₁ hk₁, heq₁, ← D.map_trans_obj hq₁ hk₁,
      D.map_trans_obj hq₂ hk₂, heq₂, ← D.map_trans_obj hr₂ hk₂]

private def CatColimObj {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I) : Type u :=
  Quot (CatObjRel D)

private theorem catObjRel_exact {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {p q : Σ i : I.Idx, D.Obj i}
    (h : (Quot.mk (CatObjRel D) p : CatColimObj D) = Quot.mk _ q) :
    CatObjRel D p q := by
  let P : CatColimObj D → Prop := Quot.lift (CatObjRel D p)
    (fun _ _ hab => propext ⟨fun hpa => catObjRel_trans D hpa hab,
                             fun hpb => catObjRel_trans D hpb (catObjRel_symm D hab)⟩)
  have hp : P (Quot.mk _ p) := catObjRel_refl D p
  rw [h] at hp
  exact hp

private structure CatMorRaw {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    (a b : CatColimObj D) where
  idx : I.Idx
  dom : D.Obj idx
  cod : D.Obj idx
  hom : (D.cat idx).Hom dom cod
  dom_eq : Quot.mk (CatObjRel D) ⟨idx, dom⟩ = a
  cod_eq : Quot.mk (CatObjRel D) ⟨idx, cod⟩ = b

private def CatMorRel {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {a b : CatColimObj D} (t₁ t₂ : CatMorRaw D a b) : Prop :=
  ∃ (l : I.Idx) (h₁ : I.le t₁.idx l) (h₂ : I.le t₂.idx l)
    (eX : (D.map h₁).obj t₁.dom = (D.map h₂).obj t₂.dom)
    (eY : (D.map h₁).obj t₁.cod = (D.map h₂).obj t₂.cod),
    (eY ▸ eX ▸ (D.map h₁).map t₁.hom) = (D.map h₂).map t₂.hom

private def CatColimHom {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    (a b : CatColimObj D) : Type u :=
  Quot (CatMorRel D (a := a) (b := b))

private theorem cast_hom_symm {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ B₁ B₂ : Obj} (eA : A₁ = A₂) (eB : B₁ = B₂)
    (f : C.Hom A₁ B₁) (g : C.Hom A₂ B₂)
    (h : (eB ▸ eA ▸ f) = g) : (eB.symm ▸ eA.symm ▸ g) = f := by
  cases eA; cases eB; exact h.symm

private theorem cast_hom_comp {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ B₁ B₂ C₁ C₂ : Obj}
    (eA : A₁ = A₂) (eB : B₁ = B₂) (eC : C₁ = C₂)
    (u₁ : C.Hom B₁ C₁) (v₁ : C.Hom A₁ B₁)
    (u₂ : C.Hom B₂ C₂) (v₂ : C.Hom A₂ B₂)
    (hu : (eC ▸ eB ▸ u₁) = u₂) (hv : (eB ▸ eA ▸ v₁) = v₂) :
    (eC ▸ eA ▸ C.comp u₁ v₁) = C.comp u₂ v₂ := by
  cases eA; cases eB; cases eC; dsimp only at hu hv ⊢; rw [hu, hv]

private theorem cast_hom_chain {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ A₃ B₁ B₂ B₃ : Obj}
    (eA₁ : A₁ = A₂) (eA₂ : A₃ = A₂) (eB₁ : B₁ = B₂) (eB₂ : B₃ = B₂)
    (eA : A₁ = A₃) (eB : B₁ = B₃)
    (f : C.Hom A₁ B₁) (g : C.Hom A₃ B₃) (h : C.Hom A₂ B₂)
    (hf : (eB₁ ▸ eA₁ ▸ f) = h) (hg : (eB₂ ▸ eA₂ ▸ g) = h) :
    (eB ▸ eA ▸ f) = g := by
  cases eA₁; cases eA₂; cases eB₁; cases eB₂; exact Eq.trans hf hg.symm

private theorem cast_hom_chain_mid {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ A₃ B₁ B₂ B₃ B₁' B₃' : Obj}
    (eA₁ : A₁ = A₂) (eA₂ : A₃ = A₂) (eB₁ : B₁ = B₂) (eB₂ : B₃ = B₂)
    (eM₁ : B₁ = B₁') (eM₂ : B₃ = B₃')
    (eA : A₁ = A₃) (eM : B₁' = B₃')
    (f : C.Hom A₁ B₁) (g : C.Hom A₃ B₃) (h : C.Hom A₂ B₂)
    (hf : (eB₁ ▸ eA₁ ▸ f) = h) (hg : (eB₂ ▸ eA₂ ▸ g) = h) :
    (eM ▸ eA ▸ (eM₁ ▸ f)) = (eM₂ ▸ g) := by
  cases eA₁; cases eA₂; cases eB₁; cases eB₂; cases eM₁; cases eM₂
  exact Eq.trans hf hg.symm

private theorem cast_hom_bridge_left {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ A₁' A₂' B₁ B₂ B₁' B₂' M : Obj}
    (ea1 : A₁ = A₁') (eb1 : B₁ = B₁') (ea2 : A₂ = A₂') (eb2 : B₂ = B₂')
    (eA' : A₁' = A₂') (eB' : B₁' = B₂')
    (eA : A₁ = A₂) (hm1 : B₁ = M) (hm2 : B₂ = M)
    (f₁ : C.Hom A₁ B₁) (f₁' : C.Hom A₁' B₁')
    (f₂ : C.Hom A₂ B₂) (f₂' : C.Hom A₂' B₂')
    (h1 : (eb1 ▸ ea1 ▸ f₁) = f₁')
    (h2 : (eb2 ▸ ea2 ▸ f₂) = f₂')
    (h12 : (eB' ▸ eA' ▸ f₁') = f₂') :
    (eA ▸ (hm1 ▸ f₁)) = (hm2 ▸ f₂) := by
  cases ea1; cases eb1; cases ea2; cases eb2; cases eA'; cases eB'; cases hm1
  dsimp only at h1 h2 h12 ⊢
  rw [h1, h2]; exact h12

private theorem cast_hom_bridge_right {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ A₁' A₂' B₁ B₂ B₁' B₂' M : Obj}
    (ea1 : A₁ = A₁') (eb1 : B₁ = B₁') (ea2 : A₂ = A₂') (eb2 : B₂ = B₂')
    (eA' : A₁' = A₂') (eB' : B₁' = B₂')
    (eB : B₁ = B₂) (hm1 : M = A₁) (hm2 : M = A₂)
    (g₁ : C.Hom A₁ B₁) (g₁' : C.Hom A₁' B₁')
    (g₂ : C.Hom A₂ B₂) (g₂' : C.Hom A₂' B₂')
    (h1 : (eb1 ▸ ea1 ▸ g₁) = g₁')
    (h2 : (eb2 ▸ ea2 ▸ g₂) = g₂')
    (h12 : (eB' ▸ eA' ▸ g₁') = g₂') :
    (eB ▸ (Eq.trans hm1.symm hm2) ▸ g₁) = g₂ := by
  cases ea1; cases eb1; cases ea2; cases eb2; cases eA'; cases eB'; cases hm1
  dsimp only at h1 h2 h12 ⊢
  rw [h1, h2]; exact h12

private theorem cast_hom_mid_eq {Obj : Type v} (C : Cat.{v, w} Obj)
    {A B M₁ M₂ : Obj} (hm1 : B = M₁) (hm2 : B = M₂) (f : C.Hom A B) :
    ((Eq.trans hm1.symm hm2) ▸ (hm1 ▸ f)) = (hm2 ▸ f) := by
  cases hm1; cases hm2; rfl

private theorem cast_hom_id {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ B₁ B₂ : Obj} (e₁ : A₁ = B₁) (e₂ : A₂ = B₂)
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂)
    (hf : (hA ▸ f) = C.id A₂) (hg : (hB ▸ g) = C.id B₂) :
    (e₂ ▸ e₁ ▸ f) = g := by
  cases hA; cases hB; cases e₁; cases e₂
  dsimp only at hf hg ⊢
  exact Eq.trans hf hg.symm

private theorem cast_hom_functor {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂} (F : Functor C D)
    {A₁ A₂ B₁ B₂ : Obj₁} (eA : A₁ = A₂) (eB : B₁ = B₂) (f : C.Hom A₁ B₁) :
    (congrArg F.obj eB ▸ congrArg F.obj eA ▸ F.map f) = F.map (eB ▸ eA ▸ f) := by
  cases eA; cases eB; rfl

private theorem catColim_assoc_helper {Obj : Type v} (C : Cat.{v, w} Obj)
    {A A' B₁ B₂ B₂' C₁ C₁' C₂ D D' : Obj}
    (eA : A' = A) (eB : B₂' = B₂) (eC : C₁' = C₁) (eD : D' = D)
    (e1 : B₁ = B₂) (e2 : C₁ = C₂)
    (heL : B₁ = B₂') (heR : C₁' = C₂)
    (f : C.Hom A B₁) (g : C.Hom B₂ C₁) (h : C.Hom C₂ D)
    (hg' : C.Hom B₂' D') (gf' : C.Hom A' C₁')
    (hhg : (eD ▸ eB ▸ hg') = C.comp h (e2 ▸ g))
    (hgf : (eC ▸ eA ▸ gf') = C.comp g (e1 ▸ f)) :
    (eD ▸ eA.symm ▸ C.comp hg' (heL ▸ f)) = C.comp h (heR ▸ gf') := by
  cases eA; cases eB; cases eC; cases eD; cases e1; cases e2
  dsimp only at hhg hgf ⊢
  rw [hhg, hgf, C.comp_assoc]

private theorem cast_hom_eq_target {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' T₁ T₂ : Obj}
    (f1d : A₁' = A₁) (f1c : B₁' = B₁) (f2d : A₂' = A₂) (f2c : B₂' = B₂)
    (eX : A₁' = A₂') (eY : B₁' = B₂')
    (hd1 : A₁ = T₁) (hc1 : B₁ = T₂) (hd2 : A₂ = T₁) (hc2 : B₂ = T₂)
    (u₁ : C.Hom A₁ B₁) (u₂ : C.Hom A₂ B₂)
    (v₁ : C.Hom A₁' B₁') (v₂ : C.Hom A₂' B₂')
    (h1 : (f1c ▸ f1d ▸ v₁) = u₁)
    (h2 : (f2c ▸ f2d ▸ v₂) = u₂)
    (h12 : (eY ▸ eX ▸ v₁) = v₂) :
    (hc1 ▸ hd1 ▸ u₁) = (hc2 ▸ hd2 ▸ u₂) := by
  cases f1d; cases f1c; cases f2d; cases f2c; cases eX; cases eY; cases hd1; cases hc1
  rw [← h1, ← h2, h12]

private theorem cast_hom_map_comp_helper {Obj : Type v} (C : Cat.{v, w} Obj)
    {A₁ A₁' B₁ B₁' B₂ B₂' C₂ C₂' Ta Tb Tc : Obj}
    (f1d : A₁' = A₁) (f1c : B₁' = B₁) (g2d : B₂' = B₂) (g2c : C₂' = C₂)
    (heq : B₁' = B₂')
    (hda : A₁ = Ta) (hdb1 : B₁ = Tb) (hdb2 : B₂ = Tb) (hdc : C₂ = Tc)
    (hda' : A₁' = Ta) (hdc' : C₂' = Tc)
    (u₁ : C.Hom A₁ B₁) (u₂ : C.Hom B₂ C₂)
    (v₁ : C.Hom A₁' B₁') (v₂ : C.Hom B₂' C₂')
    (h1 : (f1c ▸ f1d ▸ v₁) = u₁)
    (h2 : (g2c ▸ g2d ▸ v₂) = u₂) :
    (hdc' ▸ hda' ▸ C.comp v₂ (heq ▸ v₁)) = C.comp (hdc ▸ hdb2 ▸ u₂) (hdb1 ▸ hda ▸ u₁) := by
  cases f1d; cases f1c; cases g2d; cases g2c; cases heq; cases hda; cases hdb1; cases hdc
  rw [← h1, ← h2]

private theorem functor_ext {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂}
    (F G : Functor C D)
    (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y : Obj₁} (f : C.Hom X Y),
      (congrFun hobj Y ▸ congrFun hobj X ▸ F.map f) = G.map f) :
    F = G := by
  cases F with | mk o1 m1 mi1 mc1 =>
  cases G with | mk o2 m2 mi2 mc2 =>
  dsimp only at hobj hmap
  subst hobj
  congr 1
  funext X Y f
  exact hmap f

private theorem catMorRel_same_idx {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {a b : CatColimObj D} {m : I.Idx}
    {X₁ Y₁ X₂ Y₂ : D.Obj m}
    {f₁ : (D.cat m).Hom X₁ Y₁} {f₂ : (D.cat m).Hom X₂ Y₂}
    {hd₁ hc₁ hd₂ hc₂}
    (eX : X₁ = X₂) (eY : Y₁ = Y₂)
    (h : (eY ▸ eX ▸ f₁) = f₂) :
    CatMorRel D (⟨m, X₁, Y₁, f₁, hd₁, hc₁⟩ : CatMorRaw D a b)
                ⟨m, X₂, Y₂, f₂, hd₂, hc₂⟩ := by
  cases eX; cases eY; cases h
  exact ⟨m, I.refl m, I.refl m, rfl, rfl, rfl⟩

private theorem catColimHom_cast_mk {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {a₁ a₂ b₁ b₂ : CatColimObj D} (ea : a₁ = a₂) (eb : b₁ = b₂)
    (t : CatMorRaw D a₁ b₁) :
    (eb ▸ ea ▸ (Quot.mk (CatMorRel D) t : CatColimHom D a₁ b₁)) =
      Quot.mk (CatMorRel D) ⟨t.idx, t.dom, t.cod, t.hom, Eq.trans t.dom_eq ea, Eq.trans t.cod_eq eb⟩ := by
  cases ea; cases eb; rfl

private theorem catMorRel_push {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {a b : CatColimObj D} (t : CatMorRaw D a b) {j : I.Idx} (h : I.le t.idx j) :
    CatMorRel D t ⟨j, (D.map h).obj t.dom, (D.map h).obj t.cod, (D.map h).map t.hom,
      Eq.trans (Quot.sound ⟨j, I.refl j, h, D.map_refl_obj j _⟩) t.dom_eq,
      Eq.trans (Quot.sound ⟨j, I.refl j, h, D.map_refl_obj j _⟩) t.cod_eq⟩ :=
  ⟨j, h, I.refl j, (D.map_refl_obj j _).symm, (D.map_refl_obj j _).symm,
    cast_hom_symm (D.cat j) _ _ _ _ (D.map_refl_map j ((D.map h).map t.hom))⟩

private noncomputable def catColimCompRaw {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {a b c : CatColimObj D} (g : CatMorRaw D b c) (f : CatMorRaw D a b) : CatMorRaw D a c :=
  let hex := catObjRel_exact D (Eq.trans f.cod_eq g.dom_eq.symm)
  let l := Classical.choose hex
  let hl := Classical.choose_spec hex
  let h₁ : I.le f.idx l := Classical.choose hl
  let hl' := Classical.choose_spec hl
  let h₂ : I.le g.idx l := Classical.choose hl'
  let heq : (D.map h₁).obj f.cod = (D.map h₂).obj g.dom := Classical.choose_spec hl'
  { idx := l
    dom := (D.map h₁).obj f.dom
    cod := (D.map h₂).obj g.cod
    hom := (D.cat l).comp ((D.map h₂).map g.hom) (heq ▸ (D.map h₁).map f.hom)
    dom_eq := Eq.trans (Quot.sound ⟨l, I.refl l, h₁, D.map_refl_obj l _⟩) f.dom_eq
    cod_eq := Eq.trans (Quot.sound ⟨l, I.refl l, h₂, D.map_refl_obj l _⟩) g.cod_eq }

private theorem catColimCompRaw_eq {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {a b c : CatColimObj D} (g : CatMorRaw D b c) (f : CatMorRaw D a b)
    (l : I.Idx) (h₁ : I.le f.idx l) (h₂ : I.le g.idx l)
    (heq : (D.map h₁).obj f.cod = (D.map h₂).obj g.dom) :
    (Quot.mk (CatMorRel D) (catColimCompRaw D g f) : CatColimHom D a c) =
      Quot.mk _ ⟨l, (D.map h₁).obj f.dom, (D.map h₂).obj g.cod,
        (D.cat l).comp ((D.map h₂).map g.hom) (heq ▸ (D.map h₁).map f.hom),
        Eq.trans (Quot.sound ⟨l, I.refl l, h₁, D.map_refl_obj l _⟩) f.dom_eq,
        Eq.trans (Quot.sound ⟨l, I.refl l, h₂, D.map_refl_obj l _⟩) g.cod_eq⟩ := by
  dsimp only [catColimCompRaw]
  let hex := catObjRel_exact D (Eq.trans f.cod_eq g.dom_eq.symm)
  let l₀ := Classical.choose hex
  let h₁₀ : I.le f.idx l₀ := Classical.choose (Classical.choose_spec hex)
  let h₂₀ : I.le g.idx l₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  have heq₀ : (D.map h₁₀).obj f.cod = (D.map h₂₀).obj g.dom :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  rcases I.directed l₀ l with ⟨m, hm₀, hm⟩
  apply Quot.sound
  have eX : (D.map hm₀).obj ((D.map h₁₀).obj f.dom) = (D.map hm).obj ((D.map h₁).obj f.dom) := by
    rw [← D.map_trans_obj h₁₀ hm₀, ← D.map_trans_obj h₁ hm]
  have eY : (D.map hm₀).obj ((D.map h₂₀).obj g.cod) = (D.map hm).obj ((D.map h₂).obj g.cod) := by
    rw [← D.map_trans_obj h₂₀ hm₀, ← D.map_trans_obj h₂ hm]
  have hmid : (D.map hm₀).obj ((D.map h₂₀).obj g.dom) = (D.map hm).obj ((D.map h₂).obj g.dom) := by
    rw [← D.map_trans_obj h₂₀ hm₀, ← D.map_trans_obj h₂ hm]
  refine ⟨m, hm₀, hm, eX, eY, ?_⟩
  rw [(D.map hm₀).map_comp, (D.map hm).map_comp]
  apply cast_hom_comp (D.cat m) eX hmid eY
  · exact cast_hom_chain (D.cat m)
      (D.map_trans_obj h₂₀ hm₀ g.dom).symm (D.map_trans_obj h₂ hm g.dom).symm
      (D.map_trans_obj h₂₀ hm₀ g.cod).symm (D.map_trans_obj h₂ hm g.cod).symm
      hmid eY _ _ ((D.map (I.trans h₂₀ hm₀)).map g.hom)
      (cast_hom_symm (D.cat m) _ _ _ _ (D.map_trans_map h₂₀ hm₀ g.hom))
      (cast_hom_symm (D.cat m) _ _ _ _ (D.map_trans_map h₂ hm g.hom))
  · rw [← cast_hom_functor (D.map hm₀) rfl heq₀, ← cast_hom_functor (D.map hm) rfl heq]
    exact cast_hom_chain_mid (D.cat m)
      (D.map_trans_obj h₁₀ hm₀ f.dom).symm (D.map_trans_obj h₁ hm f.dom).symm
      (D.map_trans_obj h₁₀ hm₀ f.cod).symm (D.map_trans_obj h₁ hm f.cod).symm
      (congrArg (D.map hm₀).obj heq₀) (congrArg (D.map hm).obj heq)
      eX hmid _ _ ((D.map (I.trans h₁₀ hm₀)).map f.hom)
      (cast_hom_symm (D.cat m) _ _ _ _ (D.map_trans_map h₁₀ hm₀ f.hom))
      (cast_hom_symm (D.cat m) _ _ _ _ (D.map_trans_map h₁ hm f.hom))

private noncomputable def catColimComp {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    {a b c : CatColimObj D} : CatColimHom D b c → CatColimHom D a b → CatColimHom D a c :=
  Quot.lift
    (fun g => Quot.lift
      (fun f => Quot.mk _ (catColimCompRaw D g f))
      (fun f₁ f₂ ⟨l, h₁, h₂, eX, eY, hf⟩ => by
        rcases catObjRel_exact D (Eq.trans f₂.cod_eq g.dom_eq.symm) with ⟨l', hl', hg', heq'⟩
        rcases I.directed l l' with ⟨m, hm, hm'⟩
        have h1m : I.le f₁.idx m := I.trans h₁ hm
        have h2m : I.le f₂.idx m := I.trans h₂ hm
        have hgm : I.le g.idx m := I.trans hg' hm'
        have hmid2 : (D.map h2m).obj f₂.cod = (D.map hgm).obj g.dom := by
          rw [D.map_trans_obj hl' hm', heq', ← D.map_trans_obj hg' hm']
        have hmid1 : (D.map h1m).obj f₁.cod = (D.map hgm).obj g.dom := by
          rw [D.map_trans_obj h₁ hm, eY, ← D.map_trans_obj h₂ hm, hmid2]
        erw [catColimCompRaw_eq D g f₁ m h1m hgm hmid1,
             catColimCompRaw_eq D g f₂ m h2m hgm hmid2]
        apply Quot.sound
        have eXm : (D.map h1m).obj f₁.dom = (D.map h2m).obj f₂.dom := by
          rw [D.map_trans_obj h₁ hm, eX, ← D.map_trans_obj h₂ hm]
        apply catMorRel_same_idx D eXm rfl
        apply cast_hom_comp (D.cat m) eXm rfl rfl
        · rfl
        · have hpush := cast_hom_functor (D.map hm) eX eY ((D.map h₁).map f₁.hom)
          rw [hf] at hpush
          exact cast_hom_bridge_left (D.cat m)
            (D.map_trans_obj h₁ hm f₁.dom) (D.map_trans_obj h₁ hm f₁.cod)
            (D.map_trans_obj h₂ hm f₂.dom) (D.map_trans_obj h₂ hm f₂.cod)
            (congrArg (D.map hm).obj eX) (congrArg (D.map hm).obj eY)
            eXm hmid1 hmid2 _ _ _ _
            (D.map_trans_map h₁ hm f₁.hom) (D.map_trans_map h₂ hm f₂.hom) hpush))
    (fun g₁ g₂ ⟨l, h₁, h₂, eX, eY, hg⟩ => funext fun fQ => by
      induction fQ using Quot.ind with | _ f =>
      rcases catObjRel_exact D (Eq.trans f.cod_eq g₂.dom_eq.symm) with ⟨l', hf', hl', heq'⟩
      rcases I.directed l l' with ⟨m, hm, hm'⟩
      have h1m : I.le g₁.idx m := I.trans h₁ hm
      have h2m : I.le g₂.idx m := I.trans h₂ hm
      have hfm : I.le f.idx m := I.trans hf' hm'
      have hmid2 : (D.map hfm).obj f.cod = (D.map h2m).obj g₂.dom := by
        rw [D.map_trans_obj hf' hm', heq', ← D.map_trans_obj hl' hm']
      have hmid1 : (D.map hfm).obj f.cod = (D.map h1m).obj g₁.dom := by
        rw [hmid2, D.map_trans_obj h₂ hm, ← eX, ← D.map_trans_obj h₁ hm]
      dsimp only
      erw [catColimCompRaw_eq D g₁ f m hfm h1m hmid1,
           catColimCompRaw_eq D g₂ f m hfm h2m hmid2]
      apply Quot.sound
      have eYm : (D.map h1m).obj g₁.cod = (D.map h2m).obj g₂.cod := by
        rw [D.map_trans_obj h₁ hm, eY, ← D.map_trans_obj h₂ hm]
      apply catMorRel_same_idx D rfl eYm
      apply cast_hom_comp (D.cat m) rfl (Eq.trans hmid1.symm hmid2) eYm
      · have hpush := cast_hom_functor (D.map hm) eX eY ((D.map h₁).map g₁.hom)
        rw [hg] at hpush
        exact cast_hom_bridge_right (D.cat m)
          (D.map_trans_obj h₁ hm g₁.dom) (D.map_trans_obj h₁ hm g₁.cod)
          (D.map_trans_obj h₂ hm g₂.dom) (D.map_trans_obj h₂ hm g₂.cod)
          (congrArg (D.map hm).obj eX) (congrArg (D.map hm).obj eY)
          eYm hmid1 hmid2 _ _ _ _
          (D.map_trans_map h₁ hm g₁.hom) (D.map_trans_map h₂ hm g₂.hom) hpush
      · exact cast_hom_mid_eq (D.cat m) hmid1 hmid2 ((D.map hfm).map f.hom))

private noncomputable def catColimId {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    (a : CatColimObj D) : CatColimHom D a a :=
  let p := Classical.choose (Quot.exists_rep a)
  let hp : Quot.mk (CatObjRel D) p = a := Classical.choose_spec (Quot.exists_rep a)
  Quot.mk _ ⟨p.1, p.2, p.2, (D.cat p.1).id p.2, hp, hp⟩

private theorem catColimId_eq {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)
    (i : I.Idx) (X : D.Obj i) :
    catColimId D (Quot.mk _ ⟨i, X⟩) = Quot.mk _ ⟨i, X, X, (D.cat i).id X, rfl, rfl⟩ := by
  dsimp only [catColimId]
  rcases catObjRel_exact D (Classical.choose_spec (Quot.exists_rep (Quot.mk (CatObjRel D) ⟨i, X⟩))) with
    ⟨l, h₁, h₂, heq⟩
  apply Quot.sound
  refine ⟨l, h₁, h₂, heq, heq, ?_⟩
  exact cast_hom_id (D.cat l) heq heq rfl rfl _ _
    ((D.map h₁).map_id _) ((D.map h₂).map_id _)

private theorem part4_small_colimit (I : DirPoset.{u}) (D : SmallCatDirSys.{u} I) :
    ∃ (ObjC : Type u) (C : Cat.{u, u} ObjC)
      (ι : ∀ i : I.Idx, Functor (D.cat i) C),
      (∀ {i j} (h : I.le i j), functorComp (ι j) (D.map h) = ι i) ∧
      (∀ (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE)
        (F : ∀ i : I.Idx, Functor (D.cat i) E)
        (_hF : ∀ {i j} (h : I.le i j), functorComp (F j) (D.map h) = F i),
        ∃ (G : Functor C E),
          (∀ i, functorComp G (ι i) = F i) ∧
          (∀ (G' : Functor C E), (∀ i, functorComp G' (ι i) = F i) → G' = G)) := by
  let C : Cat.{u, u} (CatColimObj D) := {
    Hom := CatColimHom D
    id := catColimId D
    comp := catColimComp D
    comp_assoc := fun hQ gQ fQ => by
      induction hQ using Quot.ind with | _ h =>
      induction gQ using Quot.ind with | _ g =>
      induction fQ using Quot.ind with | _ f =>
      rcases catObjRel_exact D (Eq.trans f.cod_eq g.dom_eq.symm) with ⟨l₁, hf₁, hg₁, heq₁⟩
      rcases catObjRel_exact D (Eq.trans g.cod_eq h.dom_eq.symm) with ⟨l₂, hg₂, hh₂, heq₂⟩
      rcases I.directed l₁ l₂ with ⟨m, hm₁, hm₂⟩
      have hfm : I.le f.idx m := I.trans hf₁ hm₁
      have hgm : I.le g.idx m := I.trans hg₁ hm₁
      have hhm : I.le h.idx m := I.trans hh₂ hm₂
      have e1 : (D.map hfm).obj f.cod = (D.map hgm).obj g.dom := by
        rw [D.map_trans_obj hf₁ hm₁, heq₁, ← D.map_trans_obj hg₁ hm₁]
      have e2 : (D.map hgm).obj g.cod = (D.map hhm).obj h.dom := by
        rw [D.map_trans_obj hg₂ hm₂, heq₂, ← D.map_trans_obj hh₂ hm₂]
      change catColimComp D (catColimComp D (Quot.mk _ h) (Quot.mk _ g)) (Quot.mk _ f) =
        catColimComp D (Quot.mk _ h) (catColimComp D (Quot.mk _ g) (Quot.mk _ f))
      have hhg : catColimComp D (Quot.mk _ h) (Quot.mk _ g) =
          Quot.mk _ ⟨m, (D.map hgm).obj g.dom, (D.map hhm).obj h.cod,
            (D.cat m).comp ((D.map hhm).map h.hom) (e2 ▸ (D.map hgm).map g.hom),
            Eq.trans (Quot.sound ⟨m, I.refl m, hgm, D.map_refl_obj m _⟩) g.dom_eq,
            Eq.trans (Quot.sound ⟨m, I.refl m, hhm, D.map_refl_obj m _⟩) h.cod_eq⟩ :=
        catColimCompRaw_eq D h g m hgm hhm e2
      have hgf : catColimComp D (Quot.mk _ g) (Quot.mk _ f) =
          Quot.mk _ ⟨m, (D.map hfm).obj f.dom, (D.map hgm).obj g.cod,
            (D.cat m).comp ((D.map hgm).map g.hom) (e1 ▸ (D.map hfm).map f.hom),
            Eq.trans (Quot.sound ⟨m, I.refl m, hfm, D.map_refl_obj m _⟩) f.dom_eq,
            Eq.trans (Quot.sound ⟨m, I.refl m, hgm, D.map_refl_obj m _⟩) g.cod_eq⟩ :=
        catColimCompRaw_eq D g f m hfm hgm e1
      rw [hhg, hgf]
      have heL : (D.map hfm).obj f.cod = (D.map (I.refl m)).obj ((D.map hgm).obj g.dom) := by
        rw [D.map_refl_obj]; exact e1
      have heR : (D.map (I.refl m)).obj ((D.map hgm).obj g.cod) = (D.map hhm).obj h.dom := by
        rw [D.map_refl_obj]; exact e2
      change Quot.mk (CatMorRel D) (catColimCompRaw D _ f) = Quot.mk (CatMorRel D) (catColimCompRaw D h _)
      erw [catColimCompRaw_eq D _ f m hfm (I.refl m) heL,
           catColimCompRaw_eq D h _ m (I.refl m) hhm heR]
      apply Quot.sound
      apply catMorRel_same_idx D
        (D.map_refl_obj m ((D.map hfm).obj f.dom)).symm
        (D.map_refl_obj m ((D.map hhm).obj h.cod))
      exact catColim_assoc_helper (D.cat m)
        (D.map_refl_obj m ((D.map hfm).obj f.dom))
        (D.map_refl_obj m ((D.map hgm).obj g.dom))
        (D.map_refl_obj m ((D.map hgm).obj g.cod))
        (D.map_refl_obj m ((D.map hhm).obj h.cod))
        e1 e2 heL heR
        ((D.map hfm).map f.hom) ((D.map hgm).map g.hom) ((D.map hhm).map h.hom)
        _ _
        (D.map_refl_map m ((D.cat m).comp ((D.map hhm).map h.hom) (e2 ▸ (D.map hgm).map g.hom)))
        (D.map_refl_map m ((D.cat m).comp ((D.map hgm).map g.hom) (e1 ▸ (D.map hfm).map f.hom)))
    id_comp := fun fQ => by
      induction fQ using Quot.ind with | _ f =>
      rcases f with ⟨i, X₀, Y₀, hom, rfl, rfl⟩
      rw [catColimId_eq D i Y₀]
      change Quot.mk (CatMorRel D) (catColimCompRaw D _ _) = _
      erw [catColimCompRaw_eq D _ _ i (I.refl i) (I.refl i) rfl]
      apply Quot.sound
      apply catMorRel_same_idx D (D.map_refl_obj i X₀) (D.map_refl_obj i Y₀)
      rw [(D.map (I.refl i)).map_id, (D.cat i).id_comp]
      exact D.map_refl_map i hom
    comp_id := fun fQ => by
      induction fQ using Quot.ind with | _ f =>
      rcases f with ⟨i, X₀, Y₀, hom, rfl, rfl⟩
      rw [catColimId_eq D i X₀]
      change Quot.mk (CatMorRel D) (catColimCompRaw D _ _) = _
      erw [catColimCompRaw_eq D _ _ i (I.refl i) (I.refl i) rfl]
      apply Quot.sound
      apply catMorRel_same_idx D (D.map_refl_obj i X₀) (D.map_refl_obj i Y₀)
      rw [(D.map (I.refl i)).map_id, (D.cat i).comp_id]
      exact D.map_refl_map i hom
  }
  let ι : ∀ i : I.Idx, Functor (D.cat i) C := fun i => {
    obj := fun X => Quot.mk _ ⟨i, X⟩
    map := fun f => Quot.mk _ ⟨i, _, _, f, rfl, rfl⟩
    map_id := fun X => (catColimId_eq D i X).symm
    map_comp := fun g f => by
      change Quot.mk (CatMorRel D) _ = Quot.mk (CatMorRel D) (catColimCompRaw D _ _)
      erw [catColimCompRaw_eq D _ _ i (I.refl i) (I.refl i) rfl]
      apply Quot.sound
      apply catMorRel_same_idx D (D.map_refl_obj i _).symm (D.map_refl_obj i _).symm
      rw [← (D.map (I.refl i)).map_comp]
      exact cast_hom_symm (D.cat i) _ _ _ _ (D.map_refl_map i ((D.cat i).comp g f))
  }
  refine ⟨CatColimObj D, C, ι, fun {i j} h => ?_, fun ObjE E F hF => ?_⟩
  · have hobj : (functorComp (ι j) (D.map h)).obj = (ι i).obj := funext fun X =>
      Quot.sound ⟨j, I.refl j, h, D.map_refl_obj j _⟩
    apply functor_ext (functorComp (ι j) (D.map h)) (ι i) hobj
    intro X Y f
    dsimp only [functorComp, ι]
    erw [catColimHom_cast_mk]
    exact (Quot.sound (catMorRel_push D ⟨i, X, Y, f, rfl, rfl⟩ h)).symm
  · -- Universal property into any large category `E`
    let Gobj : CatColimObj D → ObjE := Quot.lift (fun p => (F p.1).obj p.2)
      (fun p q ⟨k, h₁, h₂, heq⟩ => by
        have hF1 := congrFun (congrArg Functor.obj (hF h₁)) p.2
        have hF2 := congrFun (congrArg Functor.obj (hF h₂)) q.2
        dsimp only [functorComp] at hF1 hF2
        rw [← hF1, ← hF2, heq])
    let Gmap : ∀ {a b : CatColimObj D}, C.Hom a b → E.Hom (Gobj a) (Gobj b) :=
      fun {a b} => Quot.lift
        (fun t =>
          have hd : (F t.idx).obj t.dom = Gobj a := congrArg Gobj t.dom_eq
          have hc : (F t.idx).obj t.cod = Gobj b := congrArg Gobj t.cod_eq
          hc ▸ hd ▸ (F t.idx).map t.hom)
        (fun t₁ t₂ ⟨l, h₁, h₂, eX, eY, hEq⟩ => by
          have hF1 := functor_eq_map (hF h₁) t₁.hom
          have hF2 := functor_eq_map (hF h₂) t₂.hom
          dsimp only [functorComp] at hF1 hF2
          have hFl : (congrArg (F l).obj eY ▸ congrArg (F l).obj eX ▸ (F l).map ((D.map h₁).map t₁.hom)) =
              (F l).map ((D.map h₂).map t₂.hom) := by
            rw [← hEq]; exact cast_hom_functor (F l) eX eY _
          exact cast_hom_eq_target E
            (congrFun (congrArg Functor.obj (hF h₁)) t₁.dom)
            (congrFun (congrArg Functor.obj (hF h₁)) t₁.cod)
            (congrFun (congrArg Functor.obj (hF h₂)) t₂.dom)
            (congrFun (congrArg Functor.obj (hF h₂)) t₂.cod)
            (congrArg (F l).obj eX) (congrArg (F l).obj eY)
            (congrArg Gobj t₁.dom_eq) (congrArg Gobj t₁.cod_eq)
            (congrArg Gobj t₂.dom_eq) (congrArg Gobj t₂.cod_eq)
            ((F t₁.idx).map t₁.hom) ((F t₂.idx).map t₂.hom)
            ((F l).map ((D.map h₁).map t₁.hom)) ((F l).map ((D.map h₂).map t₂.hom))
            hF1 hF2 hFl)
    let G : Functor C E := {
      obj := Gobj
      map := Gmap
      map_id := fun a => by
        induction a using Quot.ind with | _ p =>
        dsimp only [C, Gmap, Gobj]
        rw [catColimId_eq D p.1 p.2]
        exact (F p.1).map_id p.2
      map_comp := fun {a b c} gQ fQ => by
        induction gQ using Quot.ind with | _ g =>
        induction fQ using Quot.ind with | _ f =>
        rcases catObjRel_exact D (Eq.trans f.cod_eq g.dom_eq.symm) with ⟨l, h₁, h₂, heq⟩
        dsimp only [C, catColimComp]
        erw [catColimCompRaw_eq D g f l h₁ h₂ heq]
        dsimp only [Gmap]
        have hF1 := functor_eq_map (hF h₁) f.hom
        have hF2 := functor_eq_map (hF h₂) g.hom
        dsimp only [functorComp] at hF1 hF2
        rw [(F l).map_comp, ← cast_hom_functor (F l) rfl heq]
        exact cast_hom_map_comp_helper E
          (congrFun (congrArg Functor.obj (hF h₁)) f.dom)
          (congrFun (congrArg Functor.obj (hF h₁)) f.cod)
          (congrFun (congrArg Functor.obj (hF h₂)) g.dom)
          (congrFun (congrArg Functor.obj (hF h₂)) g.cod)
          (congrArg (F l).obj heq)
          (congrArg Gobj f.dom_eq) (congrArg Gobj f.cod_eq)
          (congrArg Gobj g.dom_eq) (congrArg Gobj g.cod_eq)
          _ _
          ((F f.idx).map f.hom) ((F g.idx).map g.hom)
          ((F l).map ((D.map h₁).map f.hom)) ((F l).map ((D.map h₂).map g.hom))
          hF1 hF2
    }
    refine ⟨G, fun i => rfl, fun G' hG' => ?_⟩
    have hobj : G'.obj = G.obj := funext fun a => by
      induction a using Quot.ind with | _ p =>
      exact congrFun (congrArg Functor.obj (hG' p.1)) p.2
    apply functor_ext G' G hobj
    intro a b fQ
    induction fQ using Quot.ind with | _ t =>
    rcases t with ⟨i, X₀, Y₀, hom, rfl, rfl⟩
    have h1 := functor_eq_map (hG' i) hom
    dsimp only [functorComp, ι] at h1
    exact h1

end OMA.P_mo_267808

-- ============================================================================
-- 7. Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_267808.main :=
  ⟨⟨OMA.P_mo_267808.part1_finSetLe_hasDirColims,
    fun _ m h => OMA.P_mo_267808.part1_finSetLe_abs_preserves (OMA.S_mo_267808.FinSetLe m) _
      (OMA.S_mo_267808.finSetLeIncl h),
    fun n => OMA.P_mo_267808.part1_finSetLe_abs_preserves OMA.S_mo_267808.SetCat n
      (OMA.S_mo_267808.finSetLeToSet n),
    fun _ E n F => OMA.P_mo_267808.part1_finSetLe_abs_preserves E n F⟩,
   ⟨OMA.P_mo_267808.part2_set_hasDirColims,
    fun ObjE E hE F hFcompat =>
      ⟨OMA.P_mo_267808.part2_colimit_exists ObjE E hE F hFcompat,
       fun G₁ G₂ h₁ h₂ hα₁ hα₂ =>
         OMA.P_mo_267808.part2_colimit_unique ObjE E F hFcompat G₁ G₂ h₁ h₂ hα₁ hα₂⟩⟩,
   OMA.P_mo_267808.part3_set_not_essSmall,
   OMA.P_mo_267808.part4_small_colimit⟩
