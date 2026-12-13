import OMAStatements.S_mo_283395

namespace OMA.S_mo_283395

private noncomputable def evalEquiv {G Z X Y : Type} [Group G]
    (D : RegularCoverData G Z X Y) (z : Z) :
    D.HomSet ≃ {x : X // D.f x = D.p z} :=
  Equiv.ofBijective
    (fun h : D.HomSet => (⟨h.1 z, D.hom_over h.1 h.2 z⟩ : {x : X // D.f x = D.p z}))
    (D.eval_bij z)

private noncomputable def pullbackInv {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z)
    (v : (sumPullback D V).fiber z) : (pushforward D.f V).fiber (D.p z) :=
  fun x =>
    let h := (evalEquiv D z).symm x
    have hx : h.1 z = x.1 := congrArg Subtype.val ((evalEquiv D z).apply_symm_apply x)
    cast (congrArg V.fiber hx) (v h)

private lemma pullbackComparison_inv {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z)
    (v : (sumPullback D V).fiber z) :
    pullbackComparison D V z (pullbackInv D V z v) = v := by
  funext h
  dsimp [pullbackComparison, pullbackInv]
  have hsymm : (evalEquiv D z).symm ⟨h.1 z, D.hom_over h.1 h.2 z⟩ = h :=
    (evalEquiv D z).symm_apply_apply h
  exact eq_of_heq ((cast_heq _ _).trans (by rw [hsymm]))

private lemma pullbackInv_comparison {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z)
    (w : (pushforward D.f V).fiber (D.p z)) :
    pullbackInv D V z (pullbackComparison D V z w) = w := by
  funext x
  dsimp [pullbackInv, pullbackComparison]
  have hx : (⟨((evalEquiv D z).symm x).1 z,
      D.hom_over ((evalEquiv D z).symm x).1 ((evalEquiv D z).symm x).2 z⟩ :
      {x' : X // D.f x' = D.p z}) = x :=
    (evalEquiv D z).apply_symm_apply x
  exact eq_of_heq ((cast_heq _ _).trans (by change HEq (w ⟨_, _⟩) (w x); rw [hx]))

private lemma pullbackComparison_equivariant {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z)
    (g : G) (w : (pushforward D.f V).fiber (D.p z)) :
    fiberAct D V g z (pullbackComparison D V z w) =
      pullbackComparison D V (D.act g z)
        (fun x => w ⟨x.1, x.2.trans ((D.p_orbit z (D.act g z)).mpr ⟨g, rfl⟩).symm⟩) := by
  funext h'
  rfl

private noncomputable def totalPhi {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X)
    (e : TotalSpace (sumPullback D V)) : TotalSpace (pushforward D.f V) :=
  ⟨D.p e.1, pullbackInv D V e.1 e.2⟩

private lemma totalPhi_inv {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X)
    (g : G) (e : TotalSpace (sumPullback D V)) :
    totalPhi D V (totalAct D V g e) = totalPhi D V e := by
  rcases e with ⟨z, v⟩
  let w : (pushforward D.f V).fiber (D.p z) := pullbackInv D V z v
  have hw : pullbackComparison D V z w = v := pullbackComparison_inv D V z v
  have hp : D.p z = D.p (D.act g z) := (D.p_orbit z (D.act g z)).mpr ⟨g, rfl⟩
  let w' : (pushforward D.f V).fiber (D.p (D.act g z)) :=
    fun x => w ⟨x.1, x.2.trans hp.symm⟩
  have hact : fiberAct D V g z v = pullbackComparison D V (D.act g z) w' := by
    rw [← hw]
    exact pullbackComparison_equivariant D V z g w
  dsimp [totalPhi, totalAct]
  rw [hact, pullbackInv_comparison D V (D.act g z) w']
  have hsigma : ∀ (y : Y) (hy : D.p z = y),
      (⟨y, fun x : {x : X // D.f x = y} => w ⟨x.1, x.2.trans hy.symm⟩⟩ :
        TotalSpace (pushforward D.f V)) = ⟨D.p z, w⟩ := by
    intro y hy
    subst hy
    rfl
  exact hsigma (D.p (D.act g z)) hp

private lemma part1 :
    ∀ (k G Z X Y : Type) [CommRing k] [Group G]
      (D : RegularCoverData G Z X Y) (V : VecBundle k X),
      ∃ Φ : QuotientBundle D V → TotalSpace (pushforward D.f V),
        Function.Bijective Φ ∧
        (∀ q : QuotientBundle D V, (Φ q).1 = quotientProj D V q) ∧
        (∀ (z : Z) (v : (sumPullback D V).fiber z),
          ∃ w : (pushforward D.f V).fiber (D.p z),
            Φ ⟦⟨z, v⟩⟧ = ⟨D.p z, w⟩ ∧ pullbackComparison D V z w = v) ∧
        (∀ (z : Z) (w : (pushforward D.f V).fiber (D.p z)),
          Φ ⟦⟨z, pullbackComparison D V z w⟩⟧ = ⟨D.p z, w⟩) := by
  intro k G Z X Y _ _ D V
  let Φ : QuotientBundle D V → TotalSpace (pushforward D.f V) :=
    Quotient.lift (totalPhi D V) (fun e₁ e₂ ⟨g, hg⟩ => by
      subst hg
      exact (totalPhi_inv D V g e₁).symm)
  refine ⟨Φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun e₁ e₂ h => ?_) hq
    rcases e₁ with ⟨z₁, v₁⟩
    rcases e₂ with ⟨z₂, v₂⟩
    have hp : D.p z₁ = D.p z₂ := congrArg Sigma.fst h
    rcases (D.p_orbit z₁ z₂).mp hp with ⟨g, hg⟩
    have hinv : totalPhi D V (totalAct D V g ⟨z₁, v₁⟩) = totalPhi D V ⟨z₂, v₂⟩ := by
      rw [totalPhi_inv D V g ⟨z₁, v₁⟩]
      exact h
    have heq : totalAct D V g ⟨z₁, v₁⟩ = ⟨z₂, v₂⟩ := by
      dsimp [totalAct] at hinv ⊢
      have hstep : ∀ (z' : Z) (hz' : z' = z₂) (v' : (sumPullback D V).fiber z'),
          totalPhi D V ⟨z', v'⟩ = totalPhi D V ⟨z₂, v₂⟩ →
          (⟨z', v'⟩ : TotalSpace (sumPullback D V)) = ⟨z₂, v₂⟩ := by
        intro z' hz' v' hphi
        subst hz'
        have hfib : pullbackInv D V z' v' = pullbackInv D V z' v₂ :=
          eq_of_heq (Sigma.mk.inj hphi).2
        congr 1
        rw [← pullbackComparison_inv D V z' v', ← pullbackComparison_inv D V z' v₂, hfib]
      exact hstep (D.act g z₁) hg (fiberAct D V g z₁ v₁) hinv
    exact Quotient.sound ⟨g, heq⟩
  · rintro ⟨y, w⟩
    rcases D.p_surj y with ⟨z, rfl⟩
    refine ⟨⟦⟨z, pullbackComparison D V z w⟩⟧, ?_⟩
    change totalPhi D V ⟨z, pullbackComparison D V z w⟩ = ⟨D.p z, w⟩
    dsimp [totalPhi]
    rw [pullbackInv_comparison D V z w]
  · intro q
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro z v
    exact ⟨pullbackInv D V z v, rfl, pullbackComparison_inv D V z v⟩
  · intro z w
    change totalPhi D V ⟨z, pullbackComparison D V z w⟩ = ⟨D.p z, w⟩
    dsimp [totalPhi]
    rw [pullbackInv_comparison D V z w]

private lemma part2 :
    ∀ (k G Z X Y : Type) [CommRing k] [Group G]
      (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z),
      Function.Bijective (pullbackComparison D V z) ∧
      ∀ (g : G) (w : (pushforward D.f V).fiber (D.p z)),
        fiberAct D V g z (pullbackComparison D V z w) =
          pullbackComparison D V (D.act g z)
            (fun x => w ⟨x.1, x.2.trans ((D.p_orbit z (D.act g z)).mpr ⟨g, rfl⟩).symm⟩) := by
  intro k G Z X Y _ _ D V z
  refine ⟨⟨?_, ?_⟩, pullbackComparison_equivariant D V z⟩
  · intro w₁ w₂ hw
    rw [← pullbackInv_comparison D V z w₁, ← pullbackInv_comparison D V z w₂, hw]
  · intro v
    exact ⟨pullbackInv D V z v, pullbackComparison_inv D V z v⟩

private lemma part3 :
    ∀ (k G Z X Y : Type) [CommRing k] [Group G]
      (D : RegularCoverData G Z X Y) (V : VecBundle k X) (y : Y),
      Function.Bijective (pushforwardToInvSections D V y) := by
  intro k G Z X Y _ _ D V y
  rcases D.p_surj y with ⟨z₀, rfl⟩
  constructor
  · intro w₁ w₂ hw
    have hval : (pushforwardToInvSections D V (D.p z₀) w₁).1 ⟨z₀, rfl⟩ =
        (pushforwardToInvSections D V (D.p z₀) w₂).1 ⟨z₀, rfl⟩ :=
      congrArg (fun s => s.1 ⟨z₀, rfl⟩) hw
    have hcomp : pullbackComparison D V z₀ w₁ = pullbackComparison D V z₀ w₂ := hval
    rw [← pullbackInv_comparison D V z₀ w₁, ← pullbackInv_comparison D V z₀ w₂, hcomp]
  · intro s
    let w : (pushforward D.f V).fiber (D.p z₀) := pullbackInv D V z₀ (s.1 ⟨z₀, rfl⟩)
    refine ⟨w, ?_⟩
    apply Subtype.ext
    funext ⟨z, hz⟩
    rcases (D.p_orbit z₀ z).mp hz.symm with ⟨g, hg⟩
    have hs := s.2 g ⟨z₀, rfl⟩
    have hcomp : pullbackComparison D V z₀ w = s.1 ⟨z₀, rfl⟩ :=
      pullbackComparison_inv D V z₀ (s.1 ⟨z₀, rfl⟩)
    have hstep : ∀ (z' : Z) (hz' : D.p z' = D.p z₀) (heq : D.act g z₀ = z'),
        (pushforwardToInvSections D V (D.p z₀) w).1 ⟨z', hz'⟩ = s.1 ⟨z', hz'⟩ := by
      intro z' hz' heq
      subst heq
      rw [hs, ← hcomp]
      funext h'
      rfl
    exact hstep z hz hg

private lemma part4 :
    ∀ (G Z : Type) [Group G] (act : G → Z → Z)
      (act_one : ∀ z : Z, act 1 z = z)
      (act_mul : ∀ (g₁ g₂ : G) (z : Z), act (g₁ * g₂) z = act g₁ (act g₂ z)),
      (∀ (g : G) (z : Z), act g z = z → g = 1) →
      ∀ H : Subgroup G,
        ∃ D : RegularCoverData G Z
          (Quotient (subgroupOrbitSetoid act act_one act_mul H))
          (Quotient (groupOrbitSetoid act act_one act_mul)),
          D.act = act ∧
          (∀ z : Z, D.p z = Quotient.mk (groupOrbitSetoid act act_one act_mul) z) ∧
          (∀ z : Z, D.f (Quotient.mk (subgroupOrbitSetoid act act_one act_mul H) z) = D.p z) := by
  intro G Z _ act act_one act_mul hfree H
  let sH := subgroupOrbitSetoid act act_one act_mul H
  let sG := groupOrbitSetoid act act_one act_mul
  let p : Z → Quotient sG := Quotient.mk sG
  let f : Quotient sH → Quotient sG :=
    Quotient.lift p (fun z₁ z₂ ⟨h, hh⟩ => Quotient.sound (s := sG) ⟨h.1, hh⟩)
  let HomSet : Set (Z → Quotient sH) :=
    { h | ∃ g : G, ∀ z : Z, h z = Quotient.mk sH (act g z) }
  have hp_orbit : ∀ z₁ z₂ : Z, p z₁ = p z₂ ↔ ∃ g : G, act g z₁ = z₂ := by
    intro z₁ z₂
    constructor
    · intro h
      exact Quotient.exact (s := sG) h
    · intro h
      exact Quotient.sound (s := sG) h
  have hhom_over : ∀ h ∈ HomSet, ∀ z : Z, f (h z) = p z := by
    rintro h ⟨g, hg⟩ z
    rw [hg z]
    change p (act g z) = p z
    exact Quotient.sound (s := sG) ⟨g⁻¹, by rw [← act_mul, inv_mul_cancel, act_one]⟩
  have hhom_act : ∀ h ∈ HomSet, ∀ g : G, (fun z => h (act g z)) ∈ HomSet := by
    rintro h ⟨g₀, hg₀⟩ g
    refine ⟨g₀ * g, fun z => ?_⟩
    dsimp only
    rw [hg₀ (act g z), act_mul]
  have heval_bij : ∀ z : Z,
      Function.Bijective
        (fun h : HomSet => (⟨h.1 z, hhom_over h.1 h.2 z⟩ : {x : Quotient sH // f x = p z})) := by
    intro z
    constructor
    · rintro ⟨h₁, ⟨g₁, hg₁⟩⟩ ⟨h₂, ⟨g₂, hg₂⟩⟩ heq
      have hval : h₁ z = h₂ z := congrArg Subtype.val heq
      rw [hg₁ z, hg₂ z] at hval
      rcases Quotient.exact (s := sH) hval with ⟨k, hk⟩
      have hfix : act (g₂⁻¹ * (k.1 * g₁)) z = z := by
        rw [act_mul, act_mul, hk, ← act_mul, inv_mul_cancel, act_one]
      have h1 : g₂⁻¹ * (k.1 * g₁) = 1 := hfree _ z hfix
      have hg2 : g₂ = k.1 * g₁ := by
        have := congrArg (fun t => g₂ * t) h1
        simpa [mul_assoc] using this.symm
      apply Subtype.ext
      funext w
      change h₁ w = h₂ w
      rw [hg₁ w, hg₂ w, hg2, act_mul]
      exact Quotient.sound (s := sH) ⟨k, rfl⟩
    · rintro ⟨x, hx⟩
      refine Quotient.inductionOn x (fun z' hz' => ?_) hx
      rcases (hp_orbit z z').mp hz'.symm with ⟨g, hg⟩
      refine ⟨⟨fun w => Quotient.mk sH (act g w), ⟨g, fun _ => rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change Quotient.mk sH (act g z) = Quotient.mk sH z'
      rw [hg]
  refine ⟨{
    act := act
    act_one := act_one
    act_mul := act_mul
    p := p
    f := f
    p_surj := Quotient.mk_surjective
    p_orbit := hp_orbit
    HomSet := HomSet
    hom_over := hhom_over
    hom_act_mem := hhom_act
    eval_bij := heval_bij
  }, rfl, fun _ => rfl, fun _ => rfl⟩

end OMA.S_mo_283395

theorem OMA.solution : type_of% @OMA.S_mo_283395.main := by
  exact ⟨OMA.S_mo_283395.part1, OMA.S_mo_283395.part2,
    OMA.S_mo_283395.part3, OMA.S_mo_283395.part4⟩
