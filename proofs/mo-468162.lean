import OMAStatements.S_mo_468162
import Mathlib.Logic.Basic

namespace OMA.S_mo_468162

universe u

/-! ## Section 1: General Category & HTT Proposition 5.5.6.26 Helpers -/

private theorem isTrunc_le {C : PostnikovCat.{u}} {m n : Nat} {X : C.Obj}
    (hmn : m ≤ n) (hX : C.IsTrunc m X) : C.IsTrunc n X := by
  induction hmn with
  | refl => exact hX
  | step _ ih => exact C.isTrunc_mono ih

private theorem preTowerMor_ext {C : PostnikovCat.{u}} {S T : PostnikovPretower C}
    {f g : PretowerMor S T} (h : ∀ n : Nat, f.app n = g.app n) : f = g := by
  cases f with
  | mk af cf =>
    cases g with
    | mk ag cg =>
      have hap : af = ag := funext h
      cases hap
      rfl

private theorem isIso_id {C : Cat.{u}} (X : C.Obj) : IsIso (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

private theorem isIso_comp {C : Cat.{u}} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsIso g) (hf : IsIso f) : IsIso (C.comp g f) := by
  obtain ⟨g', hgg1, hgg2⟩ := hg
  obtain ⟨f', hff1, hff2⟩ := hf
  refine ⟨C.comp f' g', ?_, ?_⟩
  · calc C.comp (C.comp f' g') (C.comp g f)
        = C.comp f' (C.comp g' (C.comp g f)) := C.assoc _ _ _
      _ = C.comp f' (C.comp (C.comp g' g) f) := by rw [C.assoc]
      _ = C.comp f' (C.comp (C.id Y) f) := by rw [hgg1]
      _ = C.comp f' f := by rw [C.id_comp]
      _ = C.id X := hff1
  · calc C.comp (C.comp g f) (C.comp f' g')
        = C.comp g (C.comp f (C.comp f' g')) := C.assoc _ _ _
      _ = C.comp g (C.comp (C.comp f f') g') := by rw [C.assoc]
      _ = C.comp g (C.comp (C.id Y) g') := by rw [hff2]
      _ = C.comp g g' := by rw [C.id_comp]
      _ = C.id Z := hgg2

private theorem exhibitsTrunc_comp_iso {C : PostnikovCat.{u}} {n : Nat} {X Y Y' : C.Obj}
    {p : C.Hom X Y} {e : C.Hom Y Y'} (hp : ExhibitsTrunc C n p) (he : IsIso e)
    (hY' : C.IsTrunc n Y') : ExhibitsTrunc C n (C.comp e p) := by
  obtain ⟨eInv, he1, he2⟩ := he
  refine ⟨hY', fun Z hZ f => ?_⟩
  obtain ⟨g, hgp, hguniq⟩ := hp.2 Z hZ f
  refine ⟨C.comp g eInv, ?_, fun g' hg' => ?_⟩
  · rw [C.assoc, ← C.assoc eInv e p, he1, C.id_comp, hgp]
  · have h1 : C.comp (C.comp g' e) p = f := by rw [C.assoc, hg']
    have h2 : C.comp g' e = g := hguniq (C.comp g' e) h1
    calc g' = C.comp g' (C.id Y') := (C.comp_id g').symm
      _ = C.comp g' (C.comp e eInv) := by rw [he2]
      _ = C.comp (C.comp g' e) eInv := (C.assoc _ _ _).symm
      _ = C.comp g eInv := by rw [h2]

private theorem exhibitsTrunc_iso_between {C : PostnikovCat.{u}} {n : Nat} {X Y₁ Y₂ : C.Obj}
    {p₁ : C.Hom X Y₁} {p₂ : C.Hom X Y₂}
    (h₁ : ExhibitsTrunc C n p₁) (h₂ : ExhibitsTrunc C n p₂) :
    ∃ e : C.Hom Y₁ Y₂, C.comp e p₁ = p₂ ∧ IsIso e := by
  obtain ⟨e, he, _⟩ := h₁.2 Y₂ h₂.1 p₂
  obtain ⟨d, hd, _⟩ := h₂.2 Y₁ h₁.1 p₁
  refine ⟨e, he, d, ?_, ?_⟩
  · have hcomp : C.comp (C.comp d e) p₁ = p₁ := by rw [C.assoc, he, hd]
    have hid : C.comp (C.id Y₁) p₁ = p₁ := C.id_comp p₁
    obtain ⟨g, _, huniq⟩ := h₁.2 Y₁ h₁.1 p₁
    exact (huniq (C.comp d e) hcomp).trans (huniq (C.id Y₁) hid).symm
  · have hcomp : C.comp (C.comp e d) p₂ = p₂ := by rw [C.assoc, hd, he]
    have hid : C.comp (C.id Y₂) p₂ = p₂ := C.id_comp p₂
    obtain ⟨g, _, huniq⟩ := h₂.2 Y₂ h₂.1 p₂
    exact (huniq (C.comp e d) hcomp).trans (huniq (C.id Y₂) hid).symm

private theorem isLimitCone_limCone {C : PostnikovCat.{u}} (T : Tower C.toCat) :
    IsLimitCone (C.limCone T) :=
  fun _ d => ⟨C.limLift d, C.limLift_comp d, C.limLift_uniq d⟩

private theorem isLimitCone_of_iso {C : Cat.{u}} {T : Tower C} {L₁ L₂ : C.Obj}
    {c₁ : Cone T L₁} {c₂ : Cone T L₂} (hc₂ : IsLimitCone c₂)
    (u : C.Hom L₁ L₂) (hu : ∀ n, C.comp (c₂.leg n) u = c₁.leg n) (hiso : IsIso u) :
    IsLimitCone c₁ := by
  obtain ⟨v, hvu, huv⟩ := hiso
  intro W d
  obtain ⟨w, hw, hwuniq⟩ := hc₂ W d
  refine ⟨C.comp v w, fun n => ?_, fun w' hw' => ?_⟩
  · calc C.comp (c₁.leg n) (C.comp v w)
        = C.comp (C.comp (c₂.leg n) u) (C.comp v w) := by rw [hu n]
      _ = C.comp (c₂.leg n) (C.comp u (C.comp v w)) := C.assoc _ _ _
      _ = C.comp (c₂.leg n) (C.comp (C.comp u v) w) := by rw [C.assoc]
      _ = C.comp (c₂.leg n) (C.comp (C.id L₂) w) := by rw [huv]
      _ = C.comp (c₂.leg n) w := by rw [C.id_comp]
      _ = d.leg n := hw n
  · have h2 : ∀ n, C.comp (c₂.leg n) (C.comp u w') = d.leg n := fun n => by
      rw [← C.assoc, hu n, hw' n]
    have heq : C.comp u w' = w := hwuniq (C.comp u w') h2
    calc w' = C.comp (C.id L₁) w' := (C.id_comp w').symm
      _ = C.comp (C.comp v u) w' := by rw [hvu]
      _ = C.comp v (C.comp u w') := C.assoc _ _ _
      _ = C.comp v w := by rw [heq]

private theorem limitCone_comparison_iso {C : Cat.{u}} {T : Tower C} {L₁ L₂ : C.Obj}
    {c₁ : Cone T L₁} {c₂ : Cone T L₂} (hc₁ : IsLimitCone c₁) (hc₂ : IsLimitCone c₂)
    (u : C.Hom L₁ L₂) (hu : ∀ n, C.comp (c₂.leg n) u = c₁.leg n) : IsIso u := by
  obtain ⟨v, hv, _⟩ := hc₁ L₂ c₂
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨w, _, hwuniq⟩ := hc₁ L₁ c₁
    have h1 : ∀ n, C.comp (c₁.leg n) (C.comp v u) = c₁.leg n := fun n => by
      rw [← C.assoc, hv n, hu n]
    have h2 : ∀ n, C.comp (c₁.leg n) (C.id L₁) = c₁.leg n := fun n => C.comp_id _
    exact (hwuniq (C.comp v u) h1).trans (hwuniq (C.id L₁) h2).symm
  · obtain ⟨w, _, hwuniq⟩ := hc₂ L₂ c₂
    have h1 : ∀ n, C.comp (c₂.leg n) (C.comp u v) = c₂.leg n := fun n => by
      rw [← C.assoc, hu n, hv n]
    have h2 : ∀ n, C.comp (c₂.leg n) (C.id L₂) = c₂.leg n := fun n => C.comp_id _
    exact (hwuniq (C.comp u v) h1).trans (hwuniq (C.id L₂) h2).symm

private def canonPostTower (C : PostnikovCat.{u}) (X : C.Obj) : PostnikovPretower C where
  toTower :=
    { obj := fun n => C.truncObj n X
      proj := fun n => C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X) }
  exhibits := fun n =>
    ⟨C.trunc_isTrunc n X, fun Z hZ f => by
      let g := C.truncLift n hZ (C.comp f (C.truncUnit (n + 1) X))
      have hg : C.comp g (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)) = f := by
        have hcomp : C.comp (C.comp g (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)))
            (C.truncUnit (n + 1) X) = C.comp f (C.truncUnit (n + 1) X) := by
          rw [C.assoc, C.truncLift_comp, C.truncLift_comp]
        have hf : C.comp f (C.truncUnit (n + 1) X) = C.comp f (C.truncUnit (n + 1) X) := rfl
        exact (C.truncLift_uniq (n + 1) (C.isTrunc_mono hZ) _ _ hcomp).trans
          (C.truncLift_uniq (n + 1) (C.isTrunc_mono hZ) _ f hf).symm
      refine ⟨g, hg, fun g' hg' => ?_⟩
      have h1 : C.comp g' (C.truncUnit n X) = C.comp f (C.truncUnit (n + 1) X) := by
        calc C.comp g' (C.truncUnit n X)
            = C.comp g' (C.comp (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X))
                (C.truncUnit (n + 1) X)) := by rw [C.truncLift_comp]
          _ = C.comp (C.comp g' (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)))
                (C.truncUnit (n + 1) X) := (C.assoc _ _ _).symm
          _ = C.comp f (C.truncUnit (n + 1) X) := by rw [hg']
      exact C.truncLift_uniq n hZ _ g' h1⟩

private def canonPostCone (C : PostnikovCat.{u}) (X : C.Obj) : Cone (canonPostTower C X).toTower X where
  leg := fun n => C.truncUnit n X
  comm := fun n => C.truncLift_comp (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)

private theorem canonPostCone_isTower (C : PostnikovCat.{u}) (X : C.Obj) :
    IsPostnikovTowerCone C (canonPostCone C X) :=
  fun n => ⟨C.trunc_isTrunc n X, fun _ hZ f =>
    ⟨C.truncLift n hZ f, C.truncLift_comp n hZ f, C.truncLift_uniq n hZ f⟩⟩

private theorem convergent_implies_ff (C : PostnikovCat.{u}) (hConv : PostnikovConvergent C)
    (X Y : C.Obj) (S T : PostnikovPretower C)
    (cX : Cone S.toTower X) (cY : Cone T.toTower Y)
    (_hcX : IsPostnikovTowerCone C cX) (hcY : IsPostnikovTowerCone C cY) :
    (∀ f g : C.Hom X Y,
      (∀ n : Nat, C.comp (cY.leg n) f = C.comp (cY.leg n) g) → f = g) ∧
    (∀ m : PretowerMor S T,
      ∃ f : C.Hom X Y, ∀ n : Nat, C.comp (m.app n) (cX.leg n) = C.comp (cY.leg n) f) := by
  have hLimY : IsLimitCone cY := hConv Y T cY hcY
  constructor
  · intro f g hfg
    let d : Cone T.toTower X :=
      { leg := fun n => C.comp (cY.leg n) f
        comm := fun n => by rw [← C.assoc, cY.comm n] }
    obtain ⟨u, _, huniq⟩ := hLimY X d
    exact (huniq f (fun _ => rfl)).trans (huniq g (fun n => (hfg n).symm)).symm
  · intro m
    let d : Cone T.toTower X :=
      { leg := fun n => C.comp (m.app n) (cX.leg n)
        comm := fun n => by rw [← C.assoc, m.comm n, C.assoc, cX.comm n] }
    obtain ⟨f, hf, _⟩ := hLimY X d
    exact ⟨f, fun n => (hf n).symm⟩

private theorem htt_5_5_6_26 (C : PostnikovCat.{u}) :
    PostnikovEquiv C ↔ PostnikovConvergent C ∧ PretowersEffective C := by
  constructor
  · rintro ⟨F, c, hc, hUnit, hCounit, _⟩
    constructor
    · intro X T c' hc'
      obtain ⟨u, hu, hiso⟩ := hUnit X
      have hcLim : IsLimitCone (c X) :=
        isLimitCone_of_iso (isLimitCone_limCone (F X).toTower) u hu hiso
      have hLevelIso : ∀ n : Nat, ∃ e : C.Hom ((F X).toTower.obj n) (T.toTower.obj n),
          C.comp e ((c X).leg n) = c'.leg n ∧ IsIso e :=
        fun n => exhibitsTrunc_iso_between (hc X n) (hc' n)
      intro W d
      let dFX : Cone (F X).toTower W :=
        { leg := fun n =>
            let e := Classical.choose (hLevelIso n)
            let eInv := Classical.choose (Classical.choose_spec (hLevelIso n)).2
            C.comp eInv (d.leg n)
          comm := fun n => by
            dsimp only
            let e0 := Classical.choose (hLevelIso n)
            let he0 := Classical.choose_spec (hLevelIso n)
            let e0Inv := Classical.choose he0.2
            let he0Inv := Classical.choose_spec he0.2
            let e1 := Classical.choose (hLevelIso (n + 1))
            let he1 := Classical.choose_spec (hLevelIso (n + 1))
            let e1Inv := Classical.choose he1.2
            let he1Inv := Classical.choose_spec he1.2
            have hcomm_e : C.comp (T.toTower.proj n) e1 = C.comp e0 ((F X).toTower.proj n) := by
              have h1 : C.comp (C.comp (T.toTower.proj n) e1) ((c X).leg (n + 1)) = c'.leg n := by
                rw [C.assoc, he1.1, c'.comm n]
              have h2 : C.comp (C.comp e0 ((F X).toTower.proj n)) ((c X).leg (n + 1)) = c'.leg n := by
                rw [C.assoc, (c X).comm n, he0.1]
              obtain ⟨g, _, huniq⟩ := (hc X (n + 1)).2 (T.toTower.obj n) (C.isTrunc_mono (hc' n).1) (c'.leg n)
              exact (huniq _ h1).trans (huniq _ h2).symm
            have hcomm_inv : C.comp ((F X).toTower.proj n) e1Inv = C.comp e0Inv (T.toTower.proj n) := by
              calc C.comp ((F X).toTower.proj n) e1Inv
                  = C.comp (C.id _) (C.comp ((F X).toTower.proj n) e1Inv) := (C.id_comp _).symm
                _ = C.comp (C.comp e0Inv e0) (C.comp ((F X).toTower.proj n) e1Inv) := by rw [he0Inv.1]
                _ = C.comp e0Inv (C.comp (C.comp e0 ((F X).toTower.proj n)) e1Inv) := by rw [C.assoc, C.assoc]
                _ = C.comp e0Inv (C.comp (C.comp (T.toTower.proj n) e1) e1Inv) := by rw [← hcomm_e]
                _ = C.comp e0Inv (C.comp (T.toTower.proj n) (C.comp e1 e1Inv)) := by rw [C.assoc]
                _ = C.comp e0Inv (C.comp (T.toTower.proj n) (C.id _)) := by rw [he1Inv.2]
                _ = C.comp e0Inv (T.toTower.proj n) := by rw [C.comp_id]
            calc C.comp ((F X).toTower.proj n) (C.comp e1Inv (d.leg (n + 1)))
                = C.comp (C.comp ((F X).toTower.proj n) e1Inv) (d.leg (n + 1)) := (C.assoc _ _ _).symm
              _ = C.comp (C.comp e0Inv (T.toTower.proj n)) (d.leg (n + 1)) := by rw [hcomm_inv]
              _ = C.comp e0Inv (C.comp (T.toTower.proj n) (d.leg (n + 1))) := C.assoc _ _ _
              _ = C.comp e0Inv (d.leg n) := by rw [d.comm n] }
      obtain ⟨w, hw, hwuniq⟩ := hcLim W dFX
      refine ⟨w, fun n => ?_, fun w' hw' => ?_⟩
      · let e := Classical.choose (hLevelIso n)
        let he := Classical.choose_spec (hLevelIso n)
        let eInv := Classical.choose he.2
        let heInv := Classical.choose_spec he.2
        calc C.comp (c'.leg n) w
            = C.comp (C.comp e ((c X).leg n)) w := by rw [he.1]
          _ = C.comp e (C.comp ((c X).leg n) w) := C.assoc _ _ _
          _ = C.comp e (C.comp eInv (d.leg n)) := by rw [hw n]
          _ = C.comp (C.comp e eInv) (d.leg n) := (C.assoc _ _ _).symm
          _ = C.comp (C.id _) (d.leg n) := by rw [heInv.2]
          _ = d.leg n := C.id_comp _
      · apply hwuniq w'
        intro n
        let e := Classical.choose (hLevelIso n)
        let he := Classical.choose_spec (hLevelIso n)
        let eInv := Classical.choose he.2
        let heInv := Classical.choose_spec he.2
        calc C.comp ((c X).leg n) w'
            = C.comp (C.id _) (C.comp ((c X).leg n) w') := (C.id_comp _).symm
          _ = C.comp (C.comp eInv e) (C.comp ((c X).leg n) w') := by rw [heInv.1]
          _ = C.comp eInv (C.comp (C.comp e ((c X).leg n)) w') := by rw [C.assoc, C.assoc]
          _ = C.comp eInv (C.comp (c'.leg n) w') := by rw [he.1]
          _ = C.comp eInv (d.leg n) := by rw [hw' n]
    · intro T n
      obtain ⟨ε, hεcomm, ⟨η, hηε, hεη⟩⟩ := hCounit T
      have hIsoN : IsIso (ε.app n) :=
        ⟨η.app n, congrFun (congrArg PretowerMor.app hηε) n, congrFun (congrArg PretowerMor.app hεη) n⟩
      have hEq : C.comp (ε.app n) ((c (C.limObj T.toTower)).leg n) = (C.limCone T.toTower).leg n :=
        hεcomm n
      rw [← hEq]
      exact exhibitsTrunc_comp_iso (hc (C.limObj T.toTower) n) hIsoN (T.exhibits n).1
  · rintro ⟨hConv, hEff⟩
    refine ⟨canonPostTower C, canonPostCone C, canonPostCone_isTower C, ?_, ?_, ?_⟩
    · intro X
      refine ⟨C.limLift (canonPostCone C X), C.limLift_comp (canonPostCone C X), ?_⟩
      exact limitCone_comparison_iso
        (hConv X (canonPostTower C X) (canonPostCone C X) (canonPostCone_isTower C X))
        (isLimitCone_limCone (canonPostTower C X).toTower)
        (C.limLift (canonPostCone C X)) (C.limLift_comp (canonPostCone C X))
    · intro T
      let L := C.limObj T.toTower
      let ε : PretowerMor (canonPostTower C L) T :=
        { app := fun n => C.truncLift n (T.exhibits n).1 ((C.limCone T.toTower).leg n)
          comm := fun n => by
            have h1 : C.comp (C.comp (T.toTower.proj n) (C.truncLift (n + 1) (T.exhibits (n + 1)).1
                ((C.limCone T.toTower).leg (n + 1)))) (C.truncUnit (n + 1) L) =
                (C.limCone T.toTower).leg n := by
              rw [C.assoc, C.truncLift_comp, (C.limCone T.toTower).comm n]
            have h2 : C.comp (C.comp (C.truncLift n (T.exhibits n).1 ((C.limCone T.toTower).leg n))
                ((canonPostTower C L).toTower.proj n)) (C.truncUnit (n + 1) L) =
                (C.limCone T.toTower).leg n := by
              dsimp only [canonPostTower]
              rw [C.assoc, C.truncLift_comp, C.truncLift_comp]
            exact (C.truncLift_uniq (n + 1) (C.isTrunc_mono (T.exhibits n).1) _ _ h1).trans
              (C.truncLift_uniq (n + 1) (C.isTrunc_mono (T.exhibits n).1) _ _ h2).symm }
      refine ⟨ε, fun n => C.truncLift_comp n (T.exhibits n).1 ((C.limCone T.toTower).leg n), ?_⟩
      have hInv : ∀ n : Nat, ∃ ηn : C.Hom (T.toTower.obj n) (C.truncObj n L),
          C.comp ηn ((C.limCone T.toTower).leg n) = C.truncUnit n L ∧
          C.comp ηn (ε.app n) = C.id (C.truncObj n L) ∧ C.comp (ε.app n) ηn = C.id (T.toTower.obj n) := by
        intro n
        obtain ⟨ηn, hηn, _⟩ := (hEff T n).2 _ (C.trunc_isTrunc n L) (C.truncUnit n L)
        refine ⟨ηn, hηn, ?_, ?_⟩
        · have h1 : C.comp (C.comp ηn (ε.app n)) (C.truncUnit n L) = C.truncUnit n L :=
            (C.assoc ηn (ε.app n) (C.truncUnit n L)).trans
              ((congrArg (C.comp ηn) (C.truncLift_comp n (T.exhibits n).1 ((C.limCone T.toTower).leg n))).trans hηn)
          have h2 : C.comp (C.id (C.truncObj n L)) (C.truncUnit n L) = C.truncUnit n L := C.id_comp _
          exact (C.truncLift_uniq n (C.trunc_isTrunc n L) _ _ h1).trans
            (C.truncLift_uniq n (C.trunc_isTrunc n L) _ _ h2).symm
        · obtain ⟨_, _, huniq⟩ := (hEff T n).2 _ (T.exhibits n).1 ((C.limCone T.toTower).leg n)
          have h1 : C.comp (C.comp (ε.app n) ηn) ((C.limCone T.toTower).leg n) = (C.limCone T.toTower).leg n :=
            (C.assoc (ε.app n) ηn ((C.limCone T.toTower).leg n)).trans
              ((congrArg (C.comp (ε.app n)) hηn).trans (C.truncLift_comp n (T.exhibits n).1 ((C.limCone T.toTower).leg n)))
          have h2 : C.comp (C.id (T.toTower.obj n)) ((C.limCone T.toTower).leg n) = (C.limCone T.toTower).leg n :=
            C.id_comp _
          exact (huniq _ h1).trans (huniq _ h2).symm
      let η : PretowerMor T (canonPostTower C L) :=
        { app := fun n => Classical.choose (hInv n)
          comm := fun n => by
            let η0 := Classical.choose (hInv n)
            let hη0 := Classical.choose_spec (hInv n)
            let η1 := Classical.choose (hInv (n + 1))
            let hη1 := Classical.choose_spec (hInv (n + 1))
            obtain ⟨_, _, huniq⟩ :=
              (hEff T (n + 1)).2 _ (C.isTrunc_mono (C.trunc_isTrunc n L)) (C.truncUnit n L)
            have h1 : C.comp (C.comp ((canonPostTower C L).toTower.proj n) η1)
                ((C.limCone T.toTower).leg (n + 1)) = C.truncUnit n L := by
              dsimp only [canonPostTower]
              rw [C.assoc, hη1.1, C.truncLift_comp]
            have h2 : C.comp (C.comp η0 (T.toTower.proj n))
                ((C.limCone T.toTower).leg (n + 1)) = C.truncUnit n L := by
              rw [C.assoc, (C.limCone T.toTower).comm n, hη0.1]
            exact (huniq _ h1).trans (huniq _ h2).symm }
      refine ⟨η, preTowerMor_ext (fun n => (Classical.choose_spec (hInv n)).2.1),
        preTowerMor_ext (fun n => (Classical.choose_spec (hInv n)).2.2)⟩
    · intro X Y
      exact convergent_implies_ff C hConv X Y (canonPostTower C X) (canonPostTower C Y)
        (canonPostCone C X) (canonPostCone C Y) (canonPostCone_isTower C X) (canonPostCone_isTower C Y)

/-! ## Section 2: Separation Counterexample (`(1) => (2)` Holds, `(2) => (1)` Fails) -/

private def finTrunc (n : Nat) (S : Nat → Prop) : Nat → Prop :=
  fun k => S k ∨ (n ≤ k ∧ ∀ M : Nat, ∃ m : Nat, M ≤ m ∧ S m)

private def finStabCat : PostnikovCat.{0} where
  Obj := Nat → Prop
  Hom := fun A B => PLift (∀ k : Nat, A k → B k)
  id := fun _ => PLift.up (fun _ h => h)
  comp := fun g f => PLift.up (fun k h => g.down k (f.down k h))
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  IsTrunc := fun n S => ∀ k : Nat, finTrunc n S k → S k
  isTrunc_mono := fun {n S} hS k hk => by
    apply hS k
    rcases hk with hSk | ⟨hnk, hunb⟩
    · exact Or.inl hSk
    · exact Or.inr ⟨Nat.le_trans (Nat.le_succ n) hnk, hunb⟩
  truncObj := finTrunc
  trunc_isTrunc := fun n S k hk => by
    rcases hk with h1 | ⟨hnk, hunb⟩
    · exact h1
    · right
      refine ⟨hnk, fun M => ?_⟩
      obtain ⟨m, hMm, hm⟩ := hunb (Nat.max M n)
      rcases hm with hSm | ⟨_, hSunb⟩
      · exact ⟨m, Nat.le_trans (Nat.le_max_left M n) hMm, hSm⟩
      · exact hSunb M
  truncUnit := fun _ _ => PLift.up (fun _ h => Or.inl h)
  truncLift := fun n {_ Y} hY f =>
    PLift.up (fun k hk => by
      apply hY k
      rcases hk with hSk | ⟨hnk, hunb⟩
      · exact Or.inl (f.down k hSk)
      · exact Or.inr ⟨hnk, fun M =>
          let ⟨m, hMm, hSm⟩ := hunb M
          ⟨m, hMm, f.down m hSm⟩⟩)
  truncLift_comp := fun _ {_ _} _ _ => rfl
  truncLift_uniq := fun _ {_ _} _ _ _ _ => rfl
  limObj := fun T k => ∀ n : Nat, T.obj n k
  limCone := fun _ =>
    { leg := fun n => PLift.up (fun _ h => h n)
      comm := fun _ => rfl }
  limLift := fun d => PLift.up (fun k h n => (d.leg n).down k h)
  limLift_comp := fun _ _ => rfl
  limLift_uniq := fun _ _ _ => rfl

private theorem finStabCat_convergent : PostnikovConvergent finStabCat := by
  intro S T c hc W d
  have hSub : ∀ (n k : Nat), T.toTower.obj n k → finTrunc n S k := by
    intro n
    obtain ⟨g, _, _⟩ := (hc n).2 (finTrunc n S) (finStabCat.trunc_isTrunc n S)
      (finStabCat.truncUnit n S)
    exact g.down
  refine ⟨PLift.up (fun k hk => ?_), fun _ => rfl, fun _ _ => rfl⟩
  have hkn : finTrunc (k + 1) S k := hSub (k + 1) k ((d.leg (k + 1)).down k hk)
  rcases hkn with hSk | ⟨hle, _⟩
  · exact hSk
  · exact False.elim (Nat.not_succ_le_self k hle)

private def tailPretower : PostnikovPretower finStabCat where
  toTower :=
    { obj := fun n k => n ≤ k
      proj := fun n => PLift.up (fun _ h => Nat.le_trans (Nat.le_succ n) h) }
  exhibits := fun n =>
    ⟨fun _ hk => by
      rcases hk with h | ⟨h, _⟩ <;> exact h,
     fun Z hZ f =>
      ⟨PLift.up (fun k hnk => by
        apply hZ k
        right
        refine ⟨hnk, fun M => ⟨Nat.max M (n + 1), Nat.le_max_left M (n + 1),
          f.down _ (Nat.le_max_right M (n + 1))⟩⟩),
       rfl, fun _ _ => rfl⟩⟩

private theorem finStabCat_separation :
    PostnikovConvergent finStabCat ∧
    ¬ PretowersEffective finStabCat ∧
    ¬ PostnikovEquiv finStabCat ∧
    ∃ T : PostnikovPretower finStabCat,
      ∀ n : Nat, ¬ ExhibitsTrunc finStabCat n ((finStabCat.limCone T.toTower).leg n) := by
  have hFail : ∀ n : Nat,
      ¬ ExhibitsTrunc finStabCat n ((finStabCat.limCone tailPretower.toTower).leg n) := by
    intro n hEx
    have hEmptyTrunc : finStabCat.IsTrunc n (fun _ => False) := by
      intro _ hk
      rcases hk with h | ⟨_, hunb⟩
      · exact h
      · obtain ⟨_, _, hf⟩ := hunb 0
        exact hf
    have hToEmpty : finStabCat.Hom (finStabCat.limObj tailPretower.toTower) (fun _ => False) :=
      PLift.up (fun k hk => Nat.not_succ_le_self k (hk (k + 1)))
    obtain ⟨g, _, _⟩ := hEx.2 (fun _ => False) hEmptyTrunc hToEmpty
    exact g.down n (Nat.le_refl n)
  have hNotEff : ¬ PretowersEffective finStabCat := fun hEff => hFail 0 (hEff tailPretower 0)
  have hNotEq : ¬ PostnikovEquiv finStabCat := fun hEq =>
    hNotEff ((htt_5_5_6_26 finStabCat).mp hEq).2
  exact ⟨finStabCat_convergent, hNotEff, hNotEq, tailPretower, hFail⟩

/-! ## Section 3: Positive Benchmarks (0-Topos `PostnikovCat.{0}` and Non-Thin `GrAb` `PostnikovCat.{1}`) -/

private def stdPowCat : PostnikovCat.{0} where
  Obj := Nat → Prop
  Hom := fun A B => PLift (∀ k : Nat, A k → B k)
  id := fun _ => PLift.up (fun _ h => h)
  comp := fun g f => PLift.up (fun k h => g.down k (f.down k h))
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  IsTrunc := fun n S => ∀ k : Nat, n ≤ k → S k
  isTrunc_mono := fun {n _} hS k hk => hS k (Nat.le_trans (Nat.le_succ n) hk)
  truncObj := fun n S k => S k ∨ n ≤ k
  trunc_isTrunc := fun _ _ _ hk => Or.inr hk
  truncUnit := fun _ _ => PLift.up (fun _ h => Or.inl h)
  truncLift := fun _ {_ _} hY f =>
    PLift.up (fun k hk => Or.elim hk (f.down k) (hY k))
  truncLift_comp := fun _ {_ _} _ _ => rfl
  truncLift_uniq := fun _ {_ _} _ _ _ _ => rfl
  limObj := fun T k => ∀ n : Nat, T.obj n k
  limCone := fun _ =>
    { leg := fun n => PLift.up (fun _ h => h n)
      comm := fun _ => rfl }
  limLift := fun d => PLift.up (fun k h n => (d.leg n).down k h)
  limLift_comp := fun _ _ => rfl
  limLift_uniq := fun _ _ _ => rfl

private theorem stdPowCat_benchmark :
    PostnikovEquiv stdPowCat ∧ ∃ X : stdPowCat.Obj, ¬ stdPowCat.IsTrunc 0 X := by
  have hConv : PostnikovConvergent stdPowCat := by
    intro S T c hc W d
    have hSub : ∀ (n k : Nat), T.toTower.obj n k → S k ∨ n ≤ k := fun n =>
      let ⟨g, _, _⟩ := (hc n).2 (fun k => S k ∨ n ≤ k) (fun _ h => Or.inr h) (PLift.up (fun _ h => Or.inl h))
      g.down
    refine ⟨PLift.up (fun k hk => ?_), fun _ => rfl, fun _ _ => rfl⟩
    rcases hSub (k + 1) k ((d.leg (k + 1)).down k hk) with hSk | hle
    · exact hSk
    · exact False.elim (Nat.not_succ_le_self k hle)
  have hEff : PretowersEffective stdPowCat := by
    intro T n
    refine ⟨(T.exhibits n).1, fun Z hZ f => ?_⟩
    have hStep : ∀ (m k : Nat), T.toTower.obj m k → T.toTower.obj (m + 1) k ∨ m ≤ k := by
      intro m
      obtain ⟨g, _, _⟩ := (T.exhibits m).2 (fun k => T.toTower.obj (m + 1) k ∨ m ≤ k)
        (fun _ h => Or.inr h) (PLift.up (fun _ h => Or.inl h))
      exact g.down
    have hUp : ∀ (d m k : Nat), k < m → T.toTower.obj m k → T.toTower.obj (m + d) k := by
      intro d
      induction d with
      | zero => intro _ _ _ h; exact h
      | succ d ih =>
        intro m k hkm hmk
        have h1 : T.toTower.obj (m + d) k := ih m k hkm hmk
        rcases hStep (m + d) k h1 with h2 | hle
        · exact h2
        · exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hkm (Nat.le_add_right m d)) hle)
    have hDown : ∀ (d m k : Nat), T.toTower.obj (m + d) k → T.toTower.obj m k := by
      intro d
      induction d with
      | zero => intro _ _ h; exact h
      | succ d ih =>
        intro m k h
        exact ih m k ((T.toTower.proj (m + d)).down k h)
    refine ⟨PLift.up (fun k hnk => ?_), rfl, fun _ _ => rfl⟩
    by_cases hkn : n ≤ k
    · exact hZ k hkn
    · have hlt : k < n := Nat.lt_of_not_ge hkn
      apply f.down k
      intro m
      by_cases hmn : m ≤ n
      · have hEq : m + (n - m) = n := Nat.add_sub_of_le hmn
        exact hDown (n - m) m k (hEq.symm ▸ hnk)
      · have hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hmn)
        have hEq : n + (m - n) = m := Nat.add_sub_of_le hnm
        exact hEq ▸ hUp (m - n) n k hlt hnk
  refine ⟨(htt_5_5_6_26 stdPowCat).mpr ⟨hConv, hEff⟩, (fun _ => False), fun h => h 0 (Nat.le_refl 0)⟩

private structure AbGrp where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_left_neg : ∀ a : G, add (neg a) a = zero
  add_comm : ∀ a b : G, add a b = add b a

private structure AbGrpHom (A B : AbGrp) where
  toFun : A.G → B.G
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y : A.G, toFun (A.add x y) = B.add (toFun x) (toFun y)

private theorem abGrpHom_ext {A B : AbGrp} {f g : AbGrpHom A B}
    (h : ∀ x : A.G, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem abGrpHom_neg {A B : AbGrp} (f : AbGrpHom A B) (x : A.G) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have hsum : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  calc f.toFun (A.neg x)
      = B.add B.zero (f.toFun (A.neg x)) := (B.zero_add _).symm
    _ = B.add (B.add (B.neg (f.toFun x)) (f.toFun x)) (f.toFun (A.neg x)) := by rw [B.add_left_neg]
    _ = B.add (B.neg (f.toFun x)) (B.add (f.toFun x) (f.toFun (A.neg x))) := B.add_assoc _ _ _
    _ = B.add (B.neg (f.toFun x)) (B.add (f.toFun (A.neg x)) (f.toFun x)) := by rw [B.add_comm (f.toFun x)]
    _ = B.add (B.neg (f.toFun x)) B.zero := by rw [hsum]
    _ = B.neg (f.toFun x) := by rw [B.add_comm, B.zero_add]

private def z2AbGrp : AbGrp where
  G := Bool
  zero := false
  add := fun a b => xor a b
  neg := fun a => a
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

private def grAbCat : Cat.{1} where
  Obj := Nat → AbGrp
  Hom := fun A B => ULift.{1, 0} (∀ k : Nat, AbGrpHom (A k) (B k))
  id := fun _ => ULift.up (fun _ => { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl })
  comp := fun g f => ULift.up (fun k =>
    { toFun := fun x => (g.down k).toFun ((f.down k).toFun x)
      map_zero := by rw [(f.down k).map_zero, (g.down k).map_zero]
      map_add := fun x y => by rw [(f.down k).map_add, (g.down k).map_add] })
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

private theorem grAbHom_ext {A B : grAbCat.Obj} {f g : grAbCat.Hom A B}
    (h : ∀ (k : Nat) (x : (A k).G), (f.down k).toFun x = (g.down k).toFun x) : f = g := by
  cases f with
  | up f =>
    cases g with
    | up g =>
      congr 1
      funext k
      exact abGrpHom_ext (h k)

private def grAbLimAt (T : Tower grAbCat) (k : Nat) : AbGrp where
  G := { s : ∀ n : Nat, (T.obj n k).G // ∀ n : Nat, ((T.proj n).down k).toFun (s (n + 1)) = s n }
  zero := ⟨fun n => (T.obj n k).zero, fun n => ((T.proj n).down k).map_zero⟩
  add := fun a b =>
    ⟨fun n => (T.obj n k).add (a.1 n) (b.1 n),
     fun n => by rw [((T.proj n).down k).map_add, a.2 n, b.2 n]⟩
  neg := fun a =>
    ⟨fun n => (T.obj n k).neg (a.1 n),
     fun n => by rw [abGrpHom_neg, a.2 n]⟩
  add_assoc := fun a b c => Subtype.ext (funext fun n => (T.obj n k).add_assoc (a.1 n) (b.1 n) (c.1 n))
  zero_add := fun a => Subtype.ext (funext fun n => (T.obj n k).zero_add (a.1 n))
  add_left_neg := fun a => Subtype.ext (funext fun n => (T.obj n k).add_left_neg (a.1 n))
  add_comm := fun a b => Subtype.ext (funext fun n => (T.obj n k).add_comm (a.1 n) (b.1 n))

private def grAbTruncObj (n : Nat) (A : Nat → AbGrp) (k : Nat) : AbGrp where
  G := { x : (A k).G // k ≤ n ∨ x = (A k).zero }
  zero := ⟨(A k).zero, Or.inr rfl⟩
  add := fun a b =>
    ⟨(A k).add a.1 b.1, by
      rcases a.2 with h | ha
      · exact Or.inl h
      · rcases b.2 with h | hb
        · exact Or.inl h
        · exact Or.inr (by rw [ha, hb, (A k).zero_add])⟩
  neg := fun a =>
    ⟨(A k).neg a.1, by
      rcases a.2 with h | ha
      · exact Or.inl h
      · exact Or.inr (by
          rw [ha]
          have h1 : (A k).add ((A k).neg (A k).zero) (A k).zero = (A k).zero := (A k).add_left_neg _
          rw [(A k).add_comm, (A k).zero_add] at h1
          exact h1)⟩
  add_assoc := fun a b c => Subtype.ext ((A k).add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext ((A k).zero_add a.1)
  add_left_neg := fun a => Subtype.ext ((A k).add_left_neg a.1)
  add_comm := fun a b => Subtype.ext ((A k).add_comm a.1 b.1)

private def grAbPostCat : PostnikovCat.{1} where
  toCat := grAbCat
  IsTrunc := fun n A => ∀ k : Nat, n < k → ∀ x : (A k).G, x = (A k).zero
  isTrunc_mono := fun {n _} hA k hk => hA k (Nat.lt_trans (Nat.lt_succ_self n) hk)
  truncObj := grAbTruncObj
  trunc_isTrunc := fun n A k hnk x => by
    apply Subtype.ext
    rcases x.2 with hle | hz
    · exact False.elim (Nat.not_le_of_gt hnk hle)
    · exact hz
  truncUnit := fun n A => ULift.up (fun k =>
    if hkn : k ≤ n then
      { toFun := fun x => ⟨x, Or.inl hkn⟩
        map_zero := rfl
        map_add := fun _ _ => rfl }
    else
      { toFun := fun _ => ⟨(A k).zero, Or.inr rfl⟩
        map_zero := rfl
        map_add := fun _ _ => Subtype.ext ((A k).zero_add (A k).zero).symm })
  truncLift := fun _ {_ _} _ f => ULift.up (fun k =>
    { toFun := fun x => (f.down k).toFun x.1
      map_zero := (f.down k).map_zero
      map_add := fun x y => (f.down k).map_add x.1 y.1 })
  truncLift_comp := fun n {_ B} hB f => by
    apply grAbHom_ext
    intro k x
    by_cases hkn : k ≤ n
    · simp only [grAbCat, hkn, dite_true]
    · simp only [grAbCat, hkn, dite_false]
      rw [(f.down k).map_zero]
      exact (hB k (Nat.lt_of_not_ge hkn) ((f.down k).toFun x)).symm
  truncLift_uniq := fun n {A B} hB f g hg => by
    apply grAbHom_ext
    intro k x
    by_cases hkn : k ≤ n
    · have hgk := congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hg) k)) x.1
      simp only [grAbCat, hkn, dite_true] at hgk
      exact hgk
    · have hgt : n < k := Nat.lt_of_not_ge hkn
      exact (hB k hgt _).trans (hB k hgt _).symm
  limObj := grAbLimAt
  limCone := fun _ =>
    { leg := fun n => ULift.up (fun _ =>
        { toFun := fun s => s.1 n
          map_zero := rfl
          map_add := fun _ _ => rfl })
      comm := fun n => by
        apply grAbHom_ext
        intro k s
        exact s.2 n }
  limLift := fun d => ULift.up (fun k =>
    { toFun := fun x => ⟨fun n => ((d.leg n).down k).toFun x, fun n =>
        congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down (d.comm n)) k)) x⟩
      map_zero := Subtype.ext (funext fun n => ((d.leg n).down k).map_zero)
      map_add := fun x y => Subtype.ext (funext fun n => ((d.leg n).down k).map_add x y) })
  limLift_comp := fun _ _ => rfl
  limLift_uniq := fun d u hu => by
    apply grAbHom_ext
    intro k x
    apply Subtype.ext
    funext n
    exact congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down (hu n)) k)) x

private theorem grAbPostCat_benchmark :
    PostnikovEquiv grAbPostCat ∧
    (∃ X : grAbPostCat.Obj, ¬ grAbPostCat.IsTrunc 0 X) ∧
    (∃ (X Y : grAbPostCat.Obj) (f g : grAbPostCat.Hom X Y), f ≠ g) := by
  have hConv : PostnikovConvergent grAbPostCat := by
    intro A T c hc
    have hIso : ∀ n : Nat, ∃ e : grAbPostCat.Hom (grAbPostCat.truncObj n A) (T.toTower.obj n),
        grAbPostCat.comp e (grAbPostCat.truncUnit n A) = c.leg n ∧ IsIso e :=
      fun n => exhibitsTrunc_iso_between
        (canonPostCone_isTower grAbPostCat A n) (hc n)
    intro W d
    have hLeg : ∀ k : Nat, ∃ u : AbGrpHom (W k) (A k),
        ∀ (n : Nat), k ≤ n →
          ∀ x : (W k).G,
            let e := Classical.choose (hIso n)
            (e.down k).toFun (((grAbPostCat.truncUnit n A).down k).toFun (u.toFun x)) =
              ((d.leg n).down k).toFun x := by
      intro k
      let e := Classical.choose (hIso k)
      let he := Classical.choose_spec (hIso k)
      let eInv := Classical.choose he.2
      let heInv := Classical.choose_spec he.2
      let uk : AbGrpHom (W k) (A k) :=
        { toFun := fun x => ((eInv.down k).toFun (((d.leg k).down k).toFun x)).1
          map_zero := by
            rw [((d.leg k).down k).map_zero, (eInv.down k).map_zero]
            rfl
          map_add := fun x y => by
            rw [((d.leg k).down k).map_add, (eInv.down k).map_add]
            rfl }
      refine ⟨uk, fun n hkn x => ?_⟩
      have hBase : ∀ y : (W k).G,
          (e.down k).toFun (((grAbPostCat.truncUnit k A).down k).toFun (uk.toFun y)) =
            ((d.leg k).down k).toFun y := by
        intro y
        have hkk : k ≤ k := Nat.le_refl k
        have h1 : ((grAbPostCat.truncUnit k A).down k).toFun (uk.toFun y) =
            (eInv.down k).toFun (((d.leg k).down k).toFun y) := by
          apply Subtype.ext
          simp only [grAbPostCat, hkk, dite_true, uk]
        rw [h1]
        exact congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down heInv.2) k))
          (((d.leg k).down k).toFun y)
      have hStep : ∀ (m : Nat), k ≤ m →
          (∀ y : (W k).G, ((Classical.choose (hIso m)).down k).toFun
            (((grAbPostCat.truncUnit m A).down k).toFun (uk.toFun y)) = ((d.leg m).down k).toFun y) →
          (∀ y : (W k).G, ((Classical.choose (hIso (m + 1))).down k).toFun
            (((grAbPostCat.truncUnit (m + 1) A).down k).toFun (uk.toFun y)) = ((d.leg (m + 1)).down k).toFun y) := by
        intro m hkm hm y
        let em := Classical.choose (hIso m)
        let hem := Classical.choose_spec (hIso m)
        let em1 := Classical.choose (hIso (m + 1))
        let hem1 := Classical.choose_spec (hIso (m + 1))
        let em1Inv := Classical.choose hem1.2
        let hem1Inv := Classical.choose_spec hem1.2
        let emInv := Classical.choose hem.2
        let hemInv := Classical.choose_spec hem.2
        have hproj_comm : grAbPostCat.comp (T.toTower.proj m) em1 =
            grAbPostCat.comp em ((canonPostTower grAbPostCat A).toTower.proj m) := by
          have h1 : grAbPostCat.comp (grAbPostCat.comp (T.toTower.proj m) em1)
              (grAbPostCat.truncUnit (m + 1) A) = c.leg m := by
            rw [grAbPostCat.assoc, hem1.1, c.comm m]
          have h2 : grAbPostCat.comp (grAbPostCat.comp em ((canonPostTower grAbPostCat A).toTower.proj m))
              (grAbPostCat.truncUnit (m + 1) A) = c.leg m := by
            dsimp only [canonPostTower]
            rw [grAbPostCat.assoc, grAbPostCat.truncLift_comp, hem.1]
          exact (grAbPostCat.truncLift_uniq (m + 1) (grAbPostCat.isTrunc_mono (hc m).1) _ _ h1).trans
            (grAbPostCat.truncLift_uniq (m + 1) (grAbPostCat.isTrunc_mono (hc m).1) _ _ h2).symm
        have hEqProj : ((T.toTower.proj m).down k).toFun ((em1.down k).toFun
            (((grAbPostCat.truncUnit (m + 1) A).down k).toFun (uk.toFun y))) =
            ((T.toTower.proj m).down k).toFun (((d.leg (m + 1)).down k).toFun y) := by
          have hL : ((T.toTower.proj m).down k).toFun ((em1.down k).toFun
              (((grAbPostCat.truncUnit (m + 1) A).down k).toFun (uk.toFun y))) =
              (em.down k).toFun ((((canonPostTower grAbPostCat A).toTower.proj m).down k).toFun
                (((grAbPostCat.truncUnit (m + 1) A).down k).toFun (uk.toFun y))) :=
            congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hproj_comm) k))
              (((grAbPostCat.truncUnit (m + 1) A).down k).toFun (uk.toFun y))
          have hR : ((T.toTower.proj m).down k).toFun (((d.leg (m + 1)).down k).toFun y) =
              ((d.leg m).down k).toFun y :=
            congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down (d.comm m)) k)) y
          have hC : (((canonPostTower grAbPostCat A).toTower.proj m).down k).toFun
              (((grAbPostCat.truncUnit (m + 1) A).down k).toFun (uk.toFun y)) =
              ((grAbPostCat.truncUnit m A).down k).toFun (uk.toFun y) :=
            congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down ((canonPostCone grAbPostCat A).comm m)) k))
              (uk.toFun y)
          rw [hL, hC, hm y, ← hR]
        have hInj : ∀ y₁ y₂ : (T.toTower.obj (m + 1) k).G,
            ((T.toTower.proj m).down k).toFun y₁ = ((T.toTower.proj m).down k).toFun y₂ → y₁ = y₂ := by
          intro y₁ y₂ hy
          have h1 : (emInv.down k).toFun (((T.toTower.proj m).down k).toFun y₁) =
              (emInv.down k).toFun (((T.toTower.proj m).down k).toFun y₂) := congrArg (emInv.down k).toFun hy
          have hEqOn : ∀ z : (T.toTower.obj (m + 1) k).G,
              ((emInv.down k).toFun (((T.toTower.proj m).down k).toFun z)).1 =
              ((em1Inv.down k).toFun z).1 := by
            intro z
            have hz1 : (em1.down k).toFun ((em1Inv.down k).toFun z) = z :=
              congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hem1Inv.2) k)) z
            have hp1 : ((T.toTower.proj m).down k).toFun ((em1.down k).toFun ((em1Inv.down k).toFun z)) =
                (em.down k).toFun ((((canonPostTower grAbPostCat A).toTower.proj m).down k).toFun ((em1Inv.down k).toFun z)) :=
              congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hproj_comm) k)) ((em1Inv.down k).toFun z)
            have he0 : (emInv.down k).toFun ((em.down k).toFun
                ((((canonPostTower grAbPostCat A).toTower.proj m).down k).toFun ((em1Inv.down k).toFun z))) =
                (((canonPostTower grAbPostCat A).toTower.proj m).down k).toFun ((em1Inv.down k).toFun z) :=
              congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hemInv.1) k))
                ((((canonPostTower grAbPostCat A).toTower.proj m).down k).toFun ((em1Inv.down k).toFun z))
            have hA : (emInv.down k).toFun (((T.toTower.proj m).down k).toFun z) =
                (((canonPostTower grAbPostCat A).toTower.proj m).down k).toFun ((em1Inv.down k).toFun z) := by
              rw [← he0, ← hp1, hz1]
            rw [hA]
            simp only [canonPostTower, grAbPostCat, hkm, dite_true]
          have h2 : (em1Inv.down k).toFun y₁ = (em1Inv.down k).toFun y₂ :=
            Subtype.ext ((hEqOn y₁).symm.trans ((congrArg Subtype.val h1).trans (hEqOn y₂)))
          have h3 := congrArg (em1.down k).toFun h2
          have hy1 : (em1.down k).toFun ((em1Inv.down k).toFun y₁) = y₁ :=
            congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hem1Inv.2) k)) y₁
          have hy2 : (em1.down k).toFun ((em1Inv.down k).toFun y₂) = y₂ :=
            congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hem1Inv.2) k)) y₂
          rw [hy1, hy2] at h3
          exact h3
        exact hInj _ _ hEqProj
      have hInd : ∀ (t : Nat) (y : (W k).G),
          ((Classical.choose (hIso (k + t))).down k).toFun
            (((grAbPostCat.truncUnit (k + t) A).down k).toFun (uk.toFun y)) = ((d.leg (k + t)).down k).toFun y := by
        intro t
        induction t with
        | zero => exact hBase
        | succ t ih => exact hStep (k + t) (Nat.le_add_right k t) ih
      have hGen : ∀ (r : Nat), k + (n - k) = r →
          ((Classical.choose (hIso r)).down k).toFun
            (((grAbPostCat.truncUnit r A).down k).toFun (uk.toFun x)) = ((d.leg r).down k).toFun x := by
        intro r hr
        subst hr
        exact hInd (n - k) x
      exact hGen n (Nat.add_sub_of_le hkn)
    let u : grAbPostCat.Hom W A := ULift.up (fun k => Classical.choose (hLeg k))
    refine ⟨u, fun n => ?_, fun u' hu' => ?_⟩
    · apply grAbHom_ext
      intro k x
      by_cases hkn : k ≤ n
      · have hcomm : ((Classical.choose (hIso n)).down k).toFun
            (((grAbPostCat.truncUnit n A).down k).toFun ((u.down k).toFun x)) =
            ((c.leg n).down k).toFun ((u.down k).toFun x) :=
          congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down (Classical.choose_spec (hIso n)).1) k))
            ((u.down k).toFun x)
        have hleg := Classical.choose_spec (hLeg k) n hkn x
        show ((c.leg n).down k).toFun ((u.down k).toFun x) = ((d.leg n).down k).toFun x
        rw [← hcomm]
        exact hleg
      · have hgt : n < k := Nat.lt_of_not_ge hkn
        have h1 : (((c.leg n).down k).toFun ((u.down k).toFun x)) = (T.toTower.obj n k).zero :=
          (hc n).1 k hgt _
        have h2 : ((d.leg n).down k).toFun x = (T.toTower.obj n k).zero :=
          (hc n).1 k hgt _
        exact h1.trans h2.symm
    · apply grAbHom_ext
      intro k x
      have h1 := congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down (hu' k)) k)) x
      have h2 := Classical.choose_spec (hLeg k) k (Nat.le_refl k) x
      let ek := Classical.choose (hIso k)
      let hek := Classical.choose_spec (hIso k)
      let ekInv := Classical.choose hek.2
      let hekInv := Classical.choose_spec hek.2
      have h1' : ((c.leg k).down k).toFun ((u'.down k).toFun x) = ((d.leg k).down k).toFun x := h1
      have h3 : (ek.down k).toFun (((grAbPostCat.truncUnit k A).down k).toFun ((u'.down k).toFun x)) =
          ((c.leg k).down k).toFun ((u'.down k).toFun x) :=
        congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hek.1) k)) ((u'.down k).toFun x)
      have h4 : (ek.down k).toFun (((grAbPostCat.truncUnit k A).down k).toFun ((u'.down k).toFun x)) =
          (ek.down k).toFun (((grAbPostCat.truncUnit k A).down k).toFun ((u.down k).toFun x)) := by
        rw [h3, h1', ← h2]
      have h5 := congrArg (ekInv.down k).toFun h4
      have hi1 : (ekInv.down k).toFun ((ek.down k).toFun (((grAbPostCat.truncUnit k A).down k).toFun ((u'.down k).toFun x))) =
          ((grAbPostCat.truncUnit k A).down k).toFun ((u'.down k).toFun x) :=
        congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hekInv.1) k))
          (((grAbPostCat.truncUnit k A).down k).toFun ((u'.down k).toFun x))
      have hi2 : (ekInv.down k).toFun ((ek.down k).toFun (((grAbPostCat.truncUnit k A).down k).toFun ((u.down k).toFun x))) =
          ((grAbPostCat.truncUnit k A).down k).toFun ((u.down k).toFun x) :=
        congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hekInv.1) k))
          (((grAbPostCat.truncUnit k A).down k).toFun ((u.down k).toFun x))
      rw [hi1, hi2] at h5
      have hkk : k ≤ k := Nat.le_refl k
      have hval := congrArg Subtype.val h5
      simp only [grAbPostCat, hkk, dite_true] at hval
      exact hval
  have hEff : PretowersEffective grAbPostCat := by
    intro T n
    have hProjIso : ∀ m : Nat,
        ∃ e : grAbPostCat.Hom (grAbPostCat.truncObj m (T.toTower.obj (m + 1))) (T.toTower.obj m),
          grAbPostCat.comp e (grAbPostCat.truncUnit m (T.toTower.obj (m + 1))) = T.toTower.proj m ∧
          IsIso e :=
      fun m => exhibitsTrunc_iso_between
        (canonPostCone_isTower grAbPostCat (T.toTower.obj (m + 1)) m) (T.exhibits m)
    have hStepInv : ∀ (m k : Nat), k ≤ m →
        ∃ q : AbGrpHom (T.toTower.obj m k) (T.toTower.obj (m + 1) k),
          (∀ x, ((T.toTower.proj m).down k).toFun (q.toFun x) = x) ∧
          (∀ y, q.toFun (((T.toTower.proj m).down k).toFun y) = y) := by
      intro m k hkm
      let e := Classical.choose (hProjIso m)
      let he := Classical.choose_spec (hProjIso m)
      let eInv := Classical.choose he.2
      let heInv := Classical.choose_spec he.2
      let q : AbGrpHom (T.toTower.obj m k) (T.toTower.obj (m + 1) k) :=
        { toFun := fun x => ((eInv.down k).toFun x).1
          map_zero := by rw [(eInv.down k).map_zero]; rfl
          map_add := fun x y => by rw [(eInv.down k).map_add]; rfl }
      refine ⟨q, fun x => ?_, fun y => ?_⟩
      · have hp : (e.down k).toFun (((grAbPostCat.truncUnit m (T.toTower.obj (m + 1))).down k).toFun (q.toFun x)) =
            ((T.toTower.proj m).down k).toFun (q.toFun x) :=
          congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down he.1) k)) (q.toFun x)
        have h1 : ((grAbPostCat.truncUnit m (T.toTower.obj (m + 1))).down k).toFun (q.toFun x) =
            (eInv.down k).toFun x := by
          apply Subtype.ext
          simp only [grAbPostCat, hkm, dite_true, q]
        rw [← hp, h1]
        exact congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down heInv.2) k)) x
      · have hp : (e.down k).toFun (((grAbPostCat.truncUnit m (T.toTower.obj (m + 1))).down k).toFun y) =
            ((T.toTower.proj m).down k).toFun y :=
          congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down he.1) k)) y
        have hi : (eInv.down k).toFun ((e.down k).toFun (((grAbPostCat.truncUnit m (T.toTower.obj (m + 1))).down k).toFun y)) =
            ((grAbPostCat.truncUnit m (T.toTower.obj (m + 1))).down k).toFun y :=
          congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down heInv.1) k))
            (((grAbPostCat.truncUnit m (T.toTower.obj (m + 1))).down k).toFun y)
        have h1 : (eInv.down k).toFun (((T.toTower.proj m).down k).toFun y) =
            ((grAbPostCat.truncUnit m (T.toTower.obj (m + 1))).down k).toFun y := by
          rw [← hp, hi]
        have hval := congrArg Subtype.val h1
        simp only [grAbPostCat, hkm, dite_true] at hval
        exact hval
    have hLiftThread : ∀ (k : Nat), k ≤ n →
        ∃ s : AbGrpHom (T.toTower.obj n k) (grAbLimAt T.toTower k),
          (∀ x, (s.toFun x).1 n = x) ∧
          (∀ t : (grAbLimAt T.toTower k).G, s.toFun (t.1 n) = t) := by
      intro k hkn
      let upFun : ∀ (d : Nat), AbGrpHom (T.toTower.obj n k) (T.toTower.obj (n + d) k) :=
        Nat.rec
          { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }
          (fun d prev =>
            let q := Classical.choose (hStepInv (n + d) k (Nat.le_trans hkn (Nat.le_add_right n d)))
            { toFun := fun x => q.toFun (prev.toFun x)
              map_zero := by rw [prev.map_zero, q.map_zero]; rfl
              map_add := fun x y => by rw [prev.map_add, q.map_add]; rfl })
      let downFun : ∀ (d m : Nat), AbGrpHom (T.toTower.obj (m + d) k) (T.toTower.obj m k) :=
        Nat.rec
          (fun _ => { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl })
          (fun d prev m =>
            { toFun := fun x => (prev m).toFun (((T.toTower.proj (m + d)).down k).toFun x)
              map_zero := by
                change (prev m).toFun (((T.toTower.proj (m + d)).down k).toFun (T.toTower.obj (m + d + 1) k).zero) = _
                rw [((T.toTower.proj (m + d)).down k).map_zero, (prev m).map_zero]
              map_add := fun x y => by
                change (prev m).toFun (((T.toTower.proj (m + d)).down k).toFun ((T.toTower.obj (m + d + 1) k).add x y)) = _
                rw [((T.toTower.proj (m + d)).down k).map_add, (prev m).map_add] })
      have hUpProj : ∀ (d : Nat) (x : (T.toTower.obj n k).G),
          ((T.toTower.proj (n + d)).down k).toFun ((upFun (d + 1)).toFun x) = (upFun d).toFun x := fun d x =>
        (Classical.choose_spec (hStepInv (n + d) k (Nat.le_trans hkn (Nat.le_add_right n d)))).1 _
      have hDownProj : ∀ (d m r : Nat) (hEq : m + 1 + d = r) (x : (T.toTower.obj r k).G),
          ((T.toTower.proj m).down k).toFun ((downFun d (m + 1)).toFun (hEq.symm ▸ x)) =
            (downFun (d + 1) m).toFun (((Nat.add_right_comm m d 1).trans hEq).symm ▸ x) := by
        intro d
        induction d with
        | zero =>
          intro m r hEq x
          subst hEq
          rfl
        | succ d ih =>
          intro m r hEq x
          subst hEq
          have hStep := ih m (m + 1 + d) rfl (((T.toTower.proj (m + 1 + d)).down k).toFun x)
          have hCast : ∀ (s : Nat) (hs : m + d + 1 = s) (hsucc : m + (d + 2) = s + 1)
              (y : (T.toTower.obj (s + 1) k).G),
              (downFun (d + 1) m).toFun (hs.symm ▸ (((T.toTower.proj s).down k).toFun y)) =
                (downFun (d + 2) m).toFun (hsucc.symm ▸ y) := by
            intro s hs hsucc y
            subst hs
            rfl
          exact hStep.trans (hCast (m + 1 + d) (Nat.add_right_comm m d 1)
            (Nat.add_right_comm m (d + 1) 1) x)
      let castElem : ∀ {a b : Nat}, a = b → AbGrpHom (T.toTower.obj a k) (T.toTower.obj b k) :=
        fun h =>
          { toFun := fun x => h ▸ x
            map_zero := by subst h; rfl
            map_add := fun x y => by subst h; rfl }
      let hCompAt : ∀ (m : Nat), AbGrpHom (T.toTower.obj n k) (T.toTower.obj m k) := fun m =>
        if hm : m ≤ n then
          let hEq : m + (n - m) = n := Nat.add_sub_of_le hm
          { toFun := fun x => (downFun (n - m) m).toFun ((castElem hEq.symm).toFun x)
            map_zero := by rw [(castElem hEq.symm).map_zero, (downFun (n - m) m).map_zero]
            map_add := fun x y => by rw [(castElem hEq.symm).map_add, (downFun (n - m) m).map_add] }
        else
          let hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hm)
          let hEq : n + (m - n) = m := Nat.add_sub_of_le hnm
          { toFun := fun x => (castElem hEq).toFun ((upFun (m - n)).toFun x)
            map_zero := by rw [(upFun (m - n)).map_zero, (castElem hEq).map_zero]
            map_add := fun x y => by rw [(upFun (m - n)).map_add, (castElem hEq).map_add] }
      have hCompCoh : ∀ (m : Nat) (x : (T.toTower.obj n k).G),
          ((T.toTower.proj m).down k).toFun ((hCompAt (m + 1)).toFun x) = (hCompAt m).toFun x := by
        intro m x
        by_cases h1 : m + 1 ≤ n
        · have h0 : m ≤ n := Nat.le_trans (Nat.le_succ m) h1
          simp only [hCompAt, h1, h0, dite_true, castElem]
          have hsub : n - m = (n - (m + 1)) + 1 := by
            have := Nat.sub_add_cancel h1; omega
          have hGen : ∀ (d1 d0 : Nat) (hd : d0 = d1 + 1) (hEq1 : m + 1 + d1 = n) (hEq0 : m + d0 = n),
              ((T.toTower.proj m).down k).toFun ((downFun d1 (m + 1)).toFun (hEq1.symm ▸ x)) =
                (downFun d0 m).toFun (hEq0.symm ▸ x) := by
            intro d1 d0 hd hEq1 hEq0
            subst hd
            exact hDownProj d1 m n hEq1 x
          exact hGen (n - (m + 1)) (n - m) hsub (Nat.add_sub_of_le h1) (Nat.add_sub_of_le h0)
        · by_cases h0 : m ≤ n
          · have hmn : m = n := Nat.le_antisymm h0 (Nat.le_of_not_lt (fun hlt => h1 hlt))
            subst hmn
            simp only [hCompAt, Nat.le_refl, Nat.not_succ_le_self, dite_true, dite_false, castElem]
            have hGen : ∀ (d0 d1 : Nat) (hd0 : d0 = 0) (hd1 : d1 = 1) (hEq1 : m + d1 = m + 1) (hEq0 : m + d0 = m),
                ((T.toTower.proj m).down k).toFun (hEq1 ▸ (upFun d1).toFun x) =
                  (downFun d0 m).toFun (hEq0.symm ▸ x) := by
              intro d0 d1 hd0 hd1 hEq1 hEq0
              subst hd0; subst hd1
              exact hUpProj 0 x
            exact hGen (m - m) (m + 1 - m) (Nat.sub_self m) (Nat.add_sub_cancel_left m 1)
              (Nat.add_sub_of_le (Nat.le_succ m)) (Nat.add_sub_of_le (Nat.le_refl m))
          · simp only [hCompAt, h1, h0, dite_false, castElem]
            have hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge h0)
            have hsub : m + 1 - n = (m - n) + 1 := Nat.succ_sub hnm
            have hGen : ∀ (d0 d1 : Nat) (hd : d1 = d0 + 1) (hEq0 : n + d0 = m) (hEq1 : n + d1 = m + 1),
                ((T.toTower.proj m).down k).toFun (hEq1 ▸ (upFun d1).toFun x) =
                  hEq0 ▸ (upFun d0).toFun x := by
              intro d0 d1 hd hEq0 hEq1
              subst hd; subst hEq0
              exact hUpProj d0 x
            exact hGen (m - n) (m + 1 - n) hsub (Nat.add_sub_of_le hnm)
              (Nat.add_sub_of_le (Nat.le_trans hnm (Nat.le_succ m)))
      let s : AbGrpHom (T.toTower.obj n k) (grAbLimAt T.toTower k) :=
        { toFun := fun x => ⟨fun m => (hCompAt m).toFun x, fun m => hCompCoh m x⟩
          map_zero := Subtype.ext (funext fun m => (hCompAt m).map_zero)
          map_add := fun x y => Subtype.ext (funext fun m => (hCompAt m).map_add x y) }
      refine ⟨s, fun x => ?_, fun t => ?_⟩
      · simp only [s, hCompAt, Nat.le_refl, dite_true, castElem]
        have hGen : ∀ (d : Nat) (hd : d = 0) (hEq : n + d = n),
            (downFun d n).toFun (hEq.symm ▸ x) = x := by
          intro d hd hEq; subst hd; rfl
        exact hGen (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (Nat.le_refl n))
      · apply Subtype.ext
        funext m
        have hEqUp : ∀ (d : Nat), (upFun d).toFun (t.1 n) = t.1 (n + d) := by
          intro d
          induction d with
          | zero => rfl
          | succ d ih =>
            have hq := (Classical.choose_spec (hStepInv (n + d) k
              (Nat.le_trans hkn (Nat.le_add_right n d)))).2 (t.1 (n + d + 1))
            show (Classical.choose (hStepInv (n + d) k (Nat.le_trans hkn (Nat.le_add_right n d)))).toFun
              ((upFun d).toFun (t.1 n)) = t.1 (n + d + 1)
            rw [ih, ← t.2 (n + d), hq]
        have hEqDown : ∀ (d r : Nat), (downFun d r).toFun (t.1 (r + d)) = t.1 r := by
          intro d
          induction d with
          | zero => intro _; rfl
          | succ d ih =>
            intro r
            show (downFun d r).toFun (((T.toTower.proj (r + d)).down k).toFun (t.1 (r + d + 1))) = t.1 r
            rw [t.2 (r + d), ih r]
        by_cases hm : m ≤ n
        · simp only [s, hCompAt, hm, dite_true, castElem]
          have hGen : ∀ (r : Nat) (hEq : m + (n - m) = r) (y : (T.toTower.obj r k).G),
              y = t.1 r → (downFun (n - m) m).toFun (hEq.symm ▸ y) = t.1 m := by
            intro r hEq y hy
            subst hEq; subst hy
            exact hEqDown (n - m) m
          exact hGen n (Nat.add_sub_of_le hm) (t.1 n) rfl
        · simp only [s, hCompAt, hm, dite_false, castElem]
          have hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hm)
          have hGen : ∀ (r : Nat) (hEq : n + (m - n) = r),
              hEq ▸ (upFun (m - n)).toFun (t.1 n) = t.1 r := by
            intro r hEq
            subst hEq
            exact hEqUp (m - n)
          exact hGen m (Nat.add_sub_of_le hnm)
    refine ⟨(T.exhibits n).1, fun Z hZ f => ?_⟩
    let g : grAbPostCat.Hom (T.toTower.obj n) Z := ULift.up (fun k =>
      if hkn : k ≤ n then
        let s := Classical.choose (hLiftThread k hkn)
        { toFun := fun x => (f.down k).toFun (s.toFun x)
          map_zero := by rw [s.map_zero]; exact (f.down k).map_zero
          map_add := fun x y => by rw [s.map_add]; exact (f.down k).map_add _ _ }
      else
        { toFun := fun _ => (Z k).zero
          map_zero := rfl
          map_add := fun _ _ => ((Z k).zero_add _).symm })
    refine ⟨g, ?_, fun g' hg' => ?_⟩
    · apply grAbHom_ext
      intro k t
      by_cases hkn : k ≤ n
      · simp only [grAbPostCat, grAbCat, g, hkn, dite_true]
        rw [(Classical.choose_spec (hLiftThread k hkn)).2 t]
      · simp only [grAbPostCat, grAbCat, g, hkn, dite_false]
        exact (hZ k (Nat.lt_of_not_ge hkn) ((f.down k).toFun t)).symm
    · apply grAbHom_ext
      intro k x
      by_cases hkn : k ≤ n
      · let s := Classical.choose (hLiftThread k hkn)
        have hs1 := (Classical.choose_spec (hLiftThread k hkn)).1 x
        have hcomp := congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down hg') k)) (s.toFun x)
        simp only [grAbPostCat, grAbCat, g, hkn, dite_true] at hcomp ⊢
        rw [hs1] at hcomp
        exact hcomp
      · simp only [g, hkn, dite_false]
        exact hZ k (Nat.lt_of_not_ge hkn) ((g'.down k).toFun x)
  let X : grAbPostCat.Obj := fun _ => z2AbGrp
  have hNotTrunc : ¬ grAbPostCat.IsTrunc 0 X := fun h =>
    Bool.noConfusion (h 1 (Nat.lt_succ_self 0) true)
  let fId : grAbPostCat.Hom X X := grAbPostCat.id X
  let fZero : grAbPostCat.Hom X X := ULift.up (fun _ =>
    { toFun := fun _ => false, map_zero := rfl, map_add := fun _ _ => rfl })
  have hNe : fId ≠ fZero := fun h =>
    Bool.noConfusion (congrFun (congrArg AbGrpHom.toFun (congrFun (congrArg ULift.down h) 0)) true)
  exact ⟨(htt_5_5_6_26 grAbPostCat).mpr ⟨hConv, hEff⟩, ⟨X, hNotTrunc⟩, ⟨X, X, fId, fZero, hNe⟩⟩

/-! ## Section 4: Postnikov Completion Property of `PostCat C` (SAG Warning A.7.2.2) -/

private def castHom {C : Cat.{u}} {A B A' B' : C.Obj} (hA : A = A') (hB : B = B')
    (f : C.Hom A B) : C.Hom A' B' :=
  hA ▸ hB ▸ f

private theorem castHom_rfl {C : Cat.{u}} {A B : C.Obj} (f : C.Hom A B) :
    castHom rfl rfl f = f := rfl

private theorem castHom_castHom {C : Cat.{u}} {A B A' B' A'' B'' : C.Obj}
    (hA : A = A') (hB : B = B') (hA' : A' = A'') (hB' : B' = B'') (f : C.Hom A B) :
    castHom hA' hB' (castHom hA hB f) = castHom (hA.trans hA') (hB.trans hB') f := by
  cases hA; cases hB; cases hA'; cases hB'; rfl

private theorem comp_castHom_mid {C : Cat.{u}} {A B D A' B' D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (g : C.Hom B D) (f : C.Hom A B) :
    C.comp (castHom hB hD g) (castHom hA hB f) = castHom hA hD (C.comp g f) := by
  cases hA; cases hB; cases hD; rfl

private theorem castHom_comp_id_right {C : Cat.{u}} {A B B' : C.Obj}
    (hB : B = B') (f : C.Hom B' A) :
    C.comp f (castHom rfl hB (C.id B)) = castHom hB.symm rfl f := by
  cases hB; exact C.comp_id f

private theorem castHom_comp_id_left {C : Cat.{u}} {A A' B : C.Obj}
    (hA : A = A') (f : C.Hom B A) :
    C.comp (castHom rfl hA (C.id A)) f = castHom rfl hA f := by
  cases hA; exact C.id_comp f

private theorem castHom_comp_left {C : Cat.{u}} {A B D D' : C.Obj}
    (hD : D = D') (g : C.Hom B D) (f : C.Hom A B) :
    C.comp (castHom rfl hD g) f = castHom rfl hD (C.comp g f) := by
  cases hD; rfl

private theorem castHom_comp_right {C : Cat.{u}} {A B B' D : C.Obj}
    (hB : B = B') (g : C.Hom B' D) (f : C.Hom A B) :
    C.comp g (castHom rfl hB f) = C.comp (castHom hB.symm rfl g) f := by
  cases hB; rfl

private theorem exhibitsTrunc_castHom {C : PostnikovCat.{u}} {n : Nat} {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') {f : C.Hom A B} (hf : ExhibitsTrunc C n f) :
    ExhibitsTrunc C n (castHom hA hB f) := by
  cases hA; cases hB; exact hf

private theorem isIso_castHom {C : Cat.{u}} {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') {f : C.Hom A B} (hf : IsIso f) :
    IsIso (castHom hA hB f) := by
  cases hA; cases hB; exact hf

private theorem fam_cast_eq {C : Cat.{u}} {A B : Nat → C.Obj}
    (f : ∀ n : Nat, C.Hom (A n) (B n)) {n₁ n₂ : Nat} (h : n₁ = n₂) :
    castHom (congrArg A h) (congrArg B h) (f n₁) = f n₂ := by
  cases h; rfl

private theorem fam_cast_eq_symm {C : Cat.{u}} {A B : Nat → C.Obj}
    (f : ∀ n : Nat, C.Hom (A n) (B n)) {n₁ n₂ : Nat} (h : n₁ = n₂) :
    f n₂ = castHom (congrArg A h) (congrArg B h) (f n₁) := by
  cases h; rfl

private theorem preMor_assoc {C : PostnikovCat.{u}} {S T U V : PostnikovPretower C}
    (h : PretowerMor U V) (g : PretowerMor T U) (f : PretowerMor S T) :
    PretowerMor.comp (PretowerMor.comp h g) f = PretowerMor.comp h (PretowerMor.comp g f) :=
  preTowerMor_ext (fun m => C.assoc (h.app m) (g.app m) (f.app m))

private theorem preMor_id_comp {C : PostnikovCat.{u}} {S T : PostnikovPretower C}
    (f : PretowerMor S T) : PretowerMor.comp (PretowerMor.id T) f = f :=
  preTowerMor_ext (fun m => C.id_comp (f.app m))

private theorem preMor_comp_id {C : PostnikovCat.{u}} {S T : PostnikovPretower C}
    (f : PretowerMor S T) : PretowerMor.comp f (PretowerMor.id S) = f :=
  preTowerMor_ext (fun m => C.comp_id (f.app m))

private def towerIter {C : Cat.{u}} (T : Tower C) :
    ∀ (m d : Nat), C.Hom (T.obj (m + d)) (T.obj m)
  | m, 0 => C.id (T.obj m)
  | m, d + 1 => C.comp (towerIter T m d) (T.proj (m + d))

private theorem castHom_id {C : Cat.{u}} {A B : C.Obj} (h : A = B) :
    castHom h h (C.id A) = C.id B := by
  subst h; rfl

private theorem towerIter_d0 {C : Cat.{u}} (T : Tower C) {m d : Nat}
    (hd : d = 0) (h1 : m + d = m) :
    castHom (congrArg T.obj h1) rfl (towerIter T m d) = C.id (T.obj m) := by
  subst hd; rfl

private theorem towerIter_zero_cast {C : Cat.{u}} (T : Tower C) {m a : Nat}
    (ha : a = m) (h1 : a + (m - a) = m) :
    castHom (congrArg T.obj h1) rfl (towerIter T a (m - a)) =
      castHom rfl (congrArg T.obj ha.symm) (C.id (T.obj m)) := by
  subst ha
  exact towerIter_d0 T (Nat.sub_self a) h1

private theorem towerIter_shift_cast {C : Cat.{u}} (T : Tower C) {m a k : Nat}
    (ha : a = k) (h1 : a + (m - a) = m) (h2 : k + (m - k) = m) :
    castHom (congrArg T.obj h1) rfl (towerIter T a (m - a)) =
      castHom (congrArg T.obj h2) (congrArg T.obj ha.symm) (towerIter T k (m - k)) := by
  subst ha; rfl

private theorem towerIter_congr_d {C : Cat.{u}} (T : Tower C) {k d₁ d₂ : Nat}
    (hd : d₁ = d₂) {A : C.Obj} (h1 : T.obj (k + d₁) = A) (h2 : T.obj (k + d₂) = A)
    {B : C.Obj} (hB : T.obj k = B) :
    castHom h1 hB (towerIter T k d₁) = castHom h2 hB (towerIter T k d₂) := by
  subst hd; rfl

private theorem pretowerMor_comm_iter {C : PostnikovCat.{u}} {S T : PostnikovPretower C}
    (f : PretowerMor S T) (k : Nat) :
    ∀ d : Nat,
      C.comp (towerIter T.toTower k d) (f.app (k + d)) =
        C.comp (f.app k) (towerIter S.toTower k d) := by
  intro d
  induction d with
  | zero =>
    show C.comp (C.id _) (f.app k) = C.comp (f.app k) (C.id _)
    rw [C.id_comp, C.comp_id]
  | succ d ih =>
    calc C.comp (C.comp (towerIter T.toTower k d) (T.toTower.proj (k + d))) (f.app (k + d + 1))
        = C.comp (towerIter T.toTower k d) (C.comp (T.toTower.proj (k + d)) (f.app (k + d + 1))) := C.assoc _ _ _
      _ = C.comp (towerIter T.toTower k d) (C.comp (f.app (k + d)) (S.toTower.proj (k + d))) := by rw [f.comm]
      _ = C.comp (C.comp (towerIter T.toTower k d) (f.app (k + d))) (S.toTower.proj (k + d)) := (C.assoc _ _ _).symm
      _ = C.comp (C.comp (f.app k) (towerIter S.toTower k d)) (S.toTower.proj (k + d)) := by rw [ih]
      _ = C.comp (f.app k) (C.comp (towerIter S.toTower k d) (S.toTower.proj (k + d))) := C.assoc _ _ _

private def postStab (C : PostnikovCat.{u}) (k : Nat) (S : PostnikovPretower C) :
    PostnikovPretower C where
  toTower :=
    { obj := fun m => S.toTower.obj (Nat.min m k)
      proj := fun m =>
        if h : m < k then
          castHom (congrArg S.toTower.obj (Nat.min_eq_left h).symm)
            (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_of_lt h)).symm)
            (S.toTower.proj m)
        else
          have hkm : k ≤ m := Nat.le_of_not_lt h
          castHom (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_trans hkm (Nat.le_succ m))).symm)
            (congrArg S.toTower.obj (Nat.min_eq_right hkm).symm)
            (C.id (S.toTower.obj k)) }
  exhibits := fun m => by
    by_cases h : m < k
    · simp only [h, dite_true]
      exact exhibitsTrunc_castHom _ _ (S.exhibits m)
    · have hkm : k ≤ m := Nat.le_of_not_lt h
      simp only [h, dite_false]
      exact exhibitsTrunc_castHom _ _
        ⟨isTrunc_le hkm (S.exhibits k).1, fun Z _ f =>
          ⟨f, C.comp_id f, fun g' hg' => (C.comp_id g').symm.trans hg'⟩⟩

private theorem postStab_isTrunc (C : PostnikovCat.{u}) (k : Nat) (S : PostnikovPretower C) :
    IsPostTrunc k (postStab C k S) := by
  intro m hkm
  have hnot : ¬ m < k := Nat.not_lt_of_ge hkm
  simp only [postStab, hnot, dite_false]
  exact isIso_castHom _ _ (isIso_id _)

private def postStabUnit (C : PostnikovCat.{u}) (k : Nat) (S : PostnikovPretower C) :
    PretowerMor S (postStab C k S) where
  app := fun m =>
    castHom (congrArg S.toTower.obj (Nat.add_sub_of_le (Nat.min_le_left m k))) rfl
      (towerIter S.toTower (Nat.min m k) (m - Nat.min m k))
  comm := fun m => by
    by_cases h : m < k
    · simp only [postStab, h, dite_true]
      rw [towerIter_zero_cast S.toTower (Nat.min_eq_left h) (Nat.add_sub_of_le (Nat.min_le_left (m + 1) k)),
        towerIter_zero_cast S.toTower (Nat.min_eq_left (Nat.le_of_lt h)) (Nat.add_sub_of_le (Nat.min_le_left m k)),
        comp_castHom_mid, C.comp_id, castHom_comp_id_left]
    · have hkm : k ≤ m := Nat.le_of_not_lt h
      simp only [postStab, h, dite_false]
      rw [towerIter_shift_cast S.toTower (Nat.min_eq_right (Nat.le_trans hkm (Nat.le_succ m)))
          (Nat.add_sub_of_le (Nat.min_le_left (m + 1) k))
          (Nat.add_sub_of_le (Nat.le_trans hkm (Nat.le_succ m))),
        towerIter_shift_cast S.toTower (Nat.min_eq_right hkm)
          (Nat.add_sub_of_le (Nat.min_le_left m k)) (Nat.add_sub_of_le hkm),
        comp_castHom_mid, C.id_comp]
      have hsub : m + 1 - k = (m - k) + 1 := Nat.succ_sub hkm
      have hEqm : k + (m - k) = m := Nat.add_sub_of_le hkm
      rw [towerIter_congr_d S.toTower hsub _ (congrArg S.toTower.obj (congrArg Nat.succ hEqm)) _]
      have hproj : S.toTower.proj m =
          castHom (congrArg S.toTower.obj (congrArg Nat.succ hEqm)) (congrArg S.toTower.obj hEqm)
            (S.toTower.proj (k + (m - k))) :=
        fam_cast_eq_symm (fun n => S.toTower.proj n) hEqm
      exact (comp_castHom_mid (congrArg S.toTower.obj (congrArg Nat.succ hEqm))
        (congrArg S.toTower.obj hEqm) (congrArg S.toTower.obj (Nat.min_eq_right hkm).symm)
        (towerIter S.toTower k (m - k)) (S.toTower.proj (k + (m - k)))).symm.trans
        (congrArg (C.comp _) hproj.symm)

private theorem postStabUnit_app_le (C : PostnikovCat.{u}) (k : Nat) (S : PostnikovPretower C)
    (m : Nat) (hmk : m ≤ k) :
    (postStabUnit C k S).app m =
      castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left hmk).symm) (C.id (S.toTower.obj m)) :=
  towerIter_zero_cast S.toTower (Nat.min_eq_left hmk) (Nat.add_sub_of_le (Nat.min_le_left m k))

private theorem postStabUnit_app_ge (C : PostnikovCat.{u}) (k : Nat) (S : PostnikovPretower C)
    (m : Nat) (hkm : k ≤ m) :
    (postStabUnit C k S).app m =
      castHom (congrArg S.toTower.obj (Nat.add_sub_of_le hkm))
        (congrArg S.toTower.obj (Nat.min_eq_right hkm).symm) (towerIter S.toTower k (m - k)) :=
  towerIter_shift_cast S.toTower (Nat.min_eq_right hkm) (Nat.add_sub_of_le (Nat.min_le_left m k)) (Nat.add_sub_of_le hkm)

private theorem postStabUnit_exhibits (C : PostnikovCat.{u}) (k : Nat) (S : PostnikovPretower C) :
    ExhibitsPostTrunc k (postStabUnit C k S) := by
  refine ⟨postStab_isTrunc C k S, fun Z hZ f => ?_⟩
  have hIsoUp : ∀ (d : Nat),
      ∃ q : C.Hom (Z.toTower.obj k) (Z.toTower.obj (k + d)),
        C.comp (towerIter Z.toTower k d) q = C.id _ ∧
        C.comp q (towerIter Z.toTower k d) = C.id _ := by
    intro d
    induction d with
    | zero => exact ⟨C.id _, C.id_comp _, C.id_comp _⟩
    | succ d ih =>
      obtain ⟨q, hq1, hq2⟩ := ih
      obtain ⟨r, hr1, hr2⟩ := hZ (k + d) (Nat.le_add_right k d)
      refine ⟨C.comp r q, ?_, ?_⟩
      · calc C.comp (C.comp (towerIter Z.toTower k d) (Z.toTower.proj (k + d))) (C.comp r q)
            = C.comp (towerIter Z.toTower k d) (C.comp (C.comp (Z.toTower.proj (k + d)) r) q) := by
                rw [C.assoc, C.assoc]
          _ = C.comp (towerIter Z.toTower k d) (C.comp (C.id _) q) := by rw [hr2]
          _ = C.comp (towerIter Z.toTower k d) q := by rw [C.id_comp]
          _ = C.id _ := hq1
      · calc C.comp (C.comp r q) (C.comp (towerIter Z.toTower k d) (Z.toTower.proj (k + d)))
            = C.comp r (C.comp (C.comp q (towerIter Z.toTower k d)) (Z.toTower.proj (k + d))) := by
                rw [C.assoc, C.assoc]
          _ = C.comp r (C.comp (C.id _) (Z.toTower.proj (k + d))) := by rw [hq2]
          _ = C.comp r (Z.toTower.proj (k + d)) := by rw [C.id_comp]
          _ = C.id _ := hr1
  have hChooseCongr : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂) {A B : C.Obj}
      (hA : S.toTower.obj k = A) (hB1 : Z.toTower.obj (k + d₁) = B) (hB2 : Z.toTower.obj (k + d₂) = B),
      castHom hA hB1 (C.comp (Classical.choose (hIsoUp d₁)) (f.app k)) =
        castHom hA hB2 (C.comp (Classical.choose (hIsoUp d₂)) (f.app k)) := by
    intro d₁ d₂ hd A B hA hB1 hB2
    subst hd; rfl
  let gApp : ∀ m : Nat, C.Hom ((postStab C k S).toTower.obj m) (Z.toTower.obj m) := fun m =>
    if h : m < k then
      castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_of_lt h)).symm) rfl (f.app m)
    else
      have hkm : k ≤ m := Nat.le_of_not_lt h
      castHom (congrArg S.toTower.obj (Nat.min_eq_right hkm).symm)
        (congrArg Z.toTower.obj (Nat.add_sub_of_le hkm))
        (C.comp (Classical.choose (hIsoUp (m - k))) (f.app k))
  let g : PretowerMor (postStab C k S) Z :=
    { app := gApp
      comm := fun m => by
        by_cases h1 : m + 1 < k
        · have h0 : m < k := Nat.lt_trans (Nat.lt_succ_self m) h1
          simp only [gApp, postStab, h1, h0, dite_true]
          have hL : C.comp (Z.toTower.proj m)
              (castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_of_lt h1)).symm) rfl (f.app (m + 1))) =
              castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_of_lt h1)).symm) rfl
                (C.comp (Z.toTower.proj m) (f.app (m + 1))) :=
            comp_castHom_mid _ rfl rfl (Z.toTower.proj m) (f.app (m + 1))
          rw [hL, comp_castHom_mid, f.comm m]
        · by_cases h0 : m < k
          · have hmk : m + 1 = k := Nat.le_antisymm h0 (Nat.le_of_not_lt h1)
            subst hmk
            simp only [gApp, postStab, h0, h1, dite_true, dite_false]
            have hq0 : Classical.choose (hIsoUp 0) = C.id (Z.toTower.obj (m + 1)) := by
              have hspec := Classical.choose_spec (hIsoUp 0)
              exact (C.id_comp _).symm.trans hspec.1
            rw [hChooseCongr (Nat.sub_self (m + 1)) _ _ rfl, hq0, C.id_comp]
            have hL : C.comp (Z.toTower.proj m)
                (castHom (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_refl (m + 1))).symm) rfl (f.app (m + 1))) =
                castHom (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_refl (m + 1))).symm) rfl
                  (C.comp (Z.toTower.proj m) (f.app (m + 1))) :=
              comp_castHom_mid _ rfl rfl (Z.toTower.proj m) (f.app (m + 1))
            rw [hL, comp_castHom_mid, f.comm m]
          · have hkm : k ≤ m := Nat.le_of_not_lt h0
            simp only [gApp, postStab, h1, h0, dite_false]
            rw [comp_castHom_mid, C.comp_id]
            have hsub : m + 1 - k = (m - k) + 1 := Nat.succ_sub hkm
            have hEqm : k + (m - k) = m := Nat.add_sub_of_le hkm
            have hZproj : Z.toTower.proj m =
                castHom (congrArg Z.toTower.obj (congrArg Nat.succ hEqm)) (congrArg Z.toTower.obj hEqm)
                  (Z.toTower.proj (k + (m - k))) :=
              fam_cast_eq_symm (fun n => Z.toTower.proj n) hEqm
            rw [hChooseCongr hsub _ _ (congrArg Z.toTower.obj (congrArg Nat.succ hEqm))]
            have hL := (congrArg (fun p => C.comp p _) hZproj).trans
              (comp_castHom_mid (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_trans hkm (Nat.le_succ m))).symm)
                (congrArg Z.toTower.obj (congrArg Nat.succ hEqm)) (congrArg Z.toTower.obj hEqm)
                (Z.toTower.proj (k + (m - k))) (C.comp (Classical.choose (hIsoUp ((m - k) + 1))) (f.app k)))
            rw [hL]
            let qd := Classical.choose (hIsoUp (m - k))
            let hqd := Classical.choose_spec (hIsoUp (m - k))
            let qd1 := Classical.choose (hIsoUp ((m - k) + 1))
            let hqd1 := Classical.choose_spec (hIsoUp ((m - k) + 1))
            have hqstep : C.comp (Z.toTower.proj (k + (m - k))) qd1 = qd := by
              calc C.comp (Z.toTower.proj (k + (m - k))) qd1
                  = C.comp (C.id _) (C.comp (Z.toTower.proj (k + (m - k))) qd1) := (C.id_comp _).symm
                _ = C.comp (C.comp qd (towerIter Z.toTower k (m - k))) (C.comp (Z.toTower.proj (k + (m - k))) qd1) := by
                      rw [hqd.2]
                _ = C.comp qd (C.comp (C.comp (towerIter Z.toTower k (m - k)) (Z.toTower.proj (k + (m - k)))) qd1) := by
                      rw [C.assoc, C.assoc]
                _ = C.comp qd (C.id _) := congrArg (C.comp qd) hqd1.1
                _ = qd := C.comp_id _
            rw [← C.assoc, hqstep] }
  have hgComp : PretowerMor.comp g (postStabUnit C k S) = f := preTowerMor_ext (fun m => by
    show C.comp (gApp m) ((postStabUnit C k S).app m) = f.app m
    by_cases h : m < k
    · simp only [gApp, h, dite_true]
      rw [postStabUnit_app_le C k S m (Nat.le_of_lt h)]
      dsimp only [postStab]
      rw [comp_castHom_mid, C.comp_id, castHom_rfl]
    · have hkm : k ≤ m := Nat.le_of_not_lt h
      simp only [gApp, h, dite_false]
      rw [postStabUnit_app_ge C k S m hkm]
      dsimp only [postStab]
      rw [comp_castHom_mid]
      let d := m - k
      let qd := Classical.choose (hIsoUp d)
      let hqd := Classical.choose_spec (hIsoUp d)
      have hcalc : C.comp (C.comp qd (f.app k)) (towerIter S.toTower k d) = f.app (k + d) := by
        calc C.comp (C.comp qd (f.app k)) (towerIter S.toTower k d)
            = C.comp qd (C.comp (f.app k) (towerIter S.toTower k d)) := C.assoc _ _ _
          _ = C.comp qd (C.comp (towerIter Z.toTower k d) (f.app (k + d))) := by rw [← pretowerMor_comm_iter f k d]
          _ = C.comp (C.comp qd (towerIter Z.toTower k d)) (f.app (k + d)) := (C.assoc _ _ _).symm
          _ = C.comp (C.id _) (f.app (k + d)) := by rw [hqd.2]
          _ = f.app (k + d) := C.id_comp _
      rw [hcalc]
      exact fam_cast_eq (fun r => f.app r) (Nat.add_sub_of_le hkm))
  refine ⟨g, hgComp, fun g' hg' => preTowerMor_ext (fun m => ?_)⟩
  by_cases h : m < k
  · have h1 := congrFun (congrArg PretowerMor.app hg') m
    change C.comp (g'.app m) ((postStabUnit C k S).app m) = f.app m at h1
    rw [postStabUnit_app_le C k S m (Nat.le_of_lt h)] at h1
    dsimp only [postStab] at h1
    rw [castHom_comp_id_right] at h1
    change g'.app m = gApp m
    simp only [gApp, h, dite_true]
    have h2 := congrArg (castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_of_lt h)).symm) rfl) h1
    rw [castHom_castHom, castHom_rfl] at h2
    exact h2
  · have hkm : k ≤ m := Nat.le_of_not_lt h
    have hgk : g'.app k = g.app k := by
      have h1k := congrFun (congrArg PretowerMor.app hg') k
      have h1g := congrFun (congrArg PretowerMor.app hgComp) k
      change C.comp (g'.app k) ((postStabUnit C k S).app k) = f.app k at h1k
      change C.comp (g.app k) ((postStabUnit C k S).app k) = f.app k at h1g
      have hEq := h1k.trans h1g.symm
      rw [postStabUnit_app_le C k S k (Nat.le_refl k)] at hEq
      dsimp only [postStab] at hEq
      rw [castHom_comp_id_right, castHom_comp_id_right] at hEq
      have h2 := congrArg (castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl k)).symm) rfl) hEq
      rw [castHom_castHom, castHom_castHom, castHom_rfl, castHom_rfl] at h2
      exact h2
    have hEqm : k + (m - k) = m := Nat.add_sub_of_le hkm
    have hAt : ∀ d : Nat, g'.app (k + d) = g.app (k + d) := by
      intro d
      let qd := Classical.choose (hIsoUp d)
      let hqd := Classical.choose_spec (hIsoUp d)
      calc g'.app (k + d)
          = C.comp (C.id _) (g'.app (k + d)) := (C.id_comp _).symm
        _ = C.comp (C.comp qd (towerIter Z.toTower k d)) (g'.app (k + d)) := by rw [hqd.2]
        _ = C.comp qd (C.comp (towerIter Z.toTower k d) (g'.app (k + d))) := C.assoc _ _ _
        _ = C.comp qd (C.comp (g'.app k) (towerIter (postStab C k S).toTower k d)) := by
              rw [pretowerMor_comm_iter g' k d]
        _ = C.comp qd (C.comp (g.app k) (towerIter (postStab C k S).toTower k d)) := by rw [hgk]
        _ = C.comp qd (C.comp (towerIter Z.toTower k d) (g.app (k + d))) := by
              rw [← pretowerMor_comm_iter g k d]
        _ = C.comp (C.comp qd (towerIter Z.toTower k d)) (g.app (k + d)) := (C.assoc _ _ _).symm
        _ = C.comp (C.id _) (g.app (k + d)) := by rw [hqd.2]
        _ = g.app (k + d) := C.id_comp _
    have h2 := hAt (m - k)
    have h3 : castHom (congrArg (postStab C k S).toTower.obj hEqm) (congrArg Z.toTower.obj hEqm) (g'.app (k + (m - k))) =
        castHom (congrArg (postStab C k S).toTower.obj hEqm) (congrArg Z.toTower.obj hEqm) (g.app (k + (m - k))) :=
      congrArg _ h2
    rw [fam_cast_eq (fun r => g'.app r) hEqm, fam_cast_eq (fun r => g.app r) hEqm] at h3
    exact h3

private theorem postStab_self_convergent (C : PostnikovCat.{u}) (S : PostnikovPretower C) :
    ∃ (τ : Tower (PostCat C)) (c : Cone τ S),
      (∀ k : Nat, ExhibitsPostTrunc k (τ.proj k)) ∧
      (∀ k : Nat, ExhibitsPostTrunc k (c.leg k)) ∧
      IsLimitCone c := by
  have hProj : ∀ k : Nat,
      ∃ p : PretowerMor (postStab C (k + 1) S) (postStab C k S),
        PretowerMor.comp p (postStabUnit C (k + 1) S) = postStabUnit C k S := by
    intro k
    have hTrunc : IsPostTrunc (k + 1) (postStab C k S) := fun m hm =>
      postStab_isTrunc C k S m (Nat.le_trans (Nat.le_succ k) hm)
    obtain ⟨p, hp, _⟩ := (postStabUnit_exhibits C (k + 1) S).2 (postStab C k S) hTrunc (postStabUnit C k S)
    exact ⟨p, hp⟩
  let τ : Tower (PostCat C) :=
    { obj := fun k => postStab C k S
      proj := fun k => Classical.choose (hProj k) }
  let c : Cone τ S :=
    { leg := fun k => postStabUnit C k S
      comm := fun k => Classical.choose_spec (hProj k) }
  refine ⟨τ, c, fun k => ?_, fun k => postStabUnit_exhibits C k S, fun W d => ?_⟩
  · refine ⟨postStab_isTrunc C k S, fun Z hZ f => ?_⟩
    have hZ1 : IsPostTrunc (k + 1) Z := fun m hm => hZ m (Nat.le_trans (Nat.le_succ k) hm)
    obtain ⟨g, hg, hguniq⟩ := (postStabUnit_exhibits C k S).2 Z hZ (PretowerMor.comp f (postStabUnit C (k + 1) S))
    have hgp : PretowerMor.comp g (τ.proj k) = f := by
      have h1 : PretowerMor.comp (PretowerMor.comp g (τ.proj k)) (postStabUnit C (k + 1) S) =
          PretowerMor.comp f (postStabUnit C (k + 1) S) :=
        (preMor_assoc g (τ.proj k) (postStabUnit C (k + 1) S)).trans
          ((congrArg (PretowerMor.comp g) (Classical.choose_spec (hProj k))).trans hg)
      obtain ⟨_, _, hu⟩ := (postStabUnit_exhibits C (k + 1) S).2 Z hZ1
        (PretowerMor.comp f (postStabUnit C (k + 1) S))
      exact (hu _ h1).trans (hu f rfl).symm
    refine ⟨g, hgp, fun g' hg' => ?_⟩
    apply hguniq g'
    have hcomm : PretowerMor.comp (τ.proj k) (postStabUnit C (k + 1) S) = postStabUnit C k S :=
      Classical.choose_spec (hProj k)
    calc PretowerMor.comp g' (postStabUnit C k S)
        = PretowerMor.comp g' (PretowerMor.comp (τ.proj k) (postStabUnit C (k + 1) S)) := by rw [← hcomm]
      _ = PretowerMor.comp (PretowerMor.comp g' (τ.proj k)) (postStabUnit C (k + 1) S) :=
            (preMor_assoc g' (τ.proj k) (postStabUnit C (k + 1) S)).symm
      _ = PretowerMor.comp f (postStabUnit C (k + 1) S) := by rw [hg']
  · dsimp only [PostCat] at W d ⊢
    have hProjId : ∀ (r m : Nat) (hmr : m ≤ r),
        ((τ.proj r).app m) =
          castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_trans hmr (Nat.le_succ r))).symm)
            (congrArg S.toTower.obj (Nat.min_eq_left hmr).symm) (C.id (S.toTower.obj m)) := by
      intro r m hmr
      have hpr := congrFun (congrArg PretowerMor.app (Classical.choose_spec (hProj r))) m
      change C.comp ((τ.proj r).app m) ((postStabUnit C (r + 1) S).app m) = (postStabUnit C r S).app m at hpr
      rw [postStabUnit_app_le C (r + 1) S m (Nat.le_trans hmr (Nat.le_succ r)),
        postStabUnit_app_le C r S m hmr] at hpr
      dsimp only [τ, postStab] at hpr
      rw [castHom_comp_id_right] at hpr
      have h2 := congrArg
        (castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_trans hmr (Nat.le_succ r))).symm) rfl) hpr
      rw [castHom_castHom, castHom_rfl, castHom_castHom] at h2
      exact h2
    let u : PretowerMor W S :=
      { app := fun m =>
          castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl m))) ((d.leg m).app m)
        comm := fun m => by
          have hcm := congrFun (congrArg PretowerMor.app (d.comm m)) m
          change C.comp ((τ.proj m).app m) ((d.leg (m + 1)).app m) = (d.leg m).app m at hcm
          rw [hProjId m m (Nat.le_refl m)] at hcm
          have hdm := (d.leg (m + 1)).comm m
          have hstab : (postStab C (m + 1) S).toTower.proj m =
              castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl (m + 1))).symm)
                (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_succ m)).symm)
                (S.toTower.proj m) := by
            simp only [postStab, Nat.lt_succ_self, dite_true]
          change C.comp ((postStab C (m + 1) S).toTower.proj m) ((d.leg (m + 1)).app (m + 1)) =
              C.comp ((d.leg (m + 1)).app m) (W.toTower.proj m) at hdm
          rw [hstab] at hdm
          have hdm2 := congrArg (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_succ m)))) hdm
          have hL : castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_succ m)))
              (C.comp (castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl (m + 1))).symm)
                (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_succ m)).symm) (S.toTower.proj m))
                ((d.leg (m + 1)).app (m + 1))) =
              C.comp (S.toTower.proj m)
                (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl (m + 1))))
                  ((d.leg (m + 1)).app (m + 1))) := by
            dsimp only [τ, postStab]
            rw [← castHom_comp_left, castHom_castHom, ← castHom_comp_right]
          have hcm2 := congrArg (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl m)))) hcm
          dsimp only [τ, postStab] at hcm2
          rw [← castHom_comp_left, castHom_castHom] at hcm2
          have hcm3 : castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_succ m))) ((d.leg (m + 1)).app m) =
              castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl m))) ((d.leg m).app m) := by
            rw [← hcm2]
            have h3 : C.comp (castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_succ m)).symm) rfl (C.id (S.toTower.obj m)))
                ((d.leg (m + 1)).app m) =
                castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_succ m))) ((d.leg (m + 1)).app m) := by
              dsimp only [τ, postStab]
              rw [← castHom_comp_right, C.id_comp]
            exact h3.symm
          dsimp only [τ, postStab] at hdm2 hL hcm3 ⊢
          rw [hL, ← castHom_comp_left, hcm3] at hdm2
          exact hdm2 }
    have hComp : ∀ k : Nat, (PostCat C).comp (c.leg k) u = d.leg k := by
      intro k
      apply preTowerMor_ext
      intro m
      show C.comp ((postStabUnit C k S).app m) (u.app m) = (d.leg k).app m
      by_cases hmk : m ≤ k
      · rw [postStabUnit_app_le C k S m hmk]
        have hInd : ∀ t : Nat,
            castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_add_right m t))) ((d.leg (m + t)).app m) =
            castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl m))) ((d.leg m).app m) := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have hstep := congrFun (congrArg PretowerMor.app (d.comm (m + t))) m
            change C.comp ((τ.proj (m + t)).app m) ((d.leg (m + t + 1)).app m) = (d.leg (m + t)).app m at hstep
            rw [hProjId (m + t) m (Nat.le_add_right m t)] at hstep
            have h2 := congrArg (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_add_right m t)))) hstep
            dsimp only [τ, postStab] at h2
            rw [← castHom_comp_left, castHom_castHom] at h2
            have h3 : C.comp (castHom (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_add_right m (t + 1))).symm) rfl
                (C.id (S.toTower.obj m))) ((d.leg (m + t + 1)).app m) =
                castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_add_right m (t + 1))))
                  ((d.leg (m + t + 1)).app m) := by
              dsimp only [τ, postStab]
              rw [← castHom_comp_right, C.id_comp]
            rw [h3] at h2
            exact h2.trans ih
        have hEq : m + (k - m) = k := Nat.add_sub_of_le hmk
        have hres : castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left hmk)) ((d.leg k).app m) =
            castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl m))) ((d.leg m).app m) := by
          have h0 := hInd (k - m)
          have hleg : castHom rfl (congrArg (fun r => S.toTower.obj (Nat.min m r)) hEq) ((d.leg (m + (k - m))).app m) =
              (d.leg k).app m := fam_cast_eq (fun r => (d.leg r).app m) hEq
          dsimp only [τ, postStab] at hleg ⊢
          rw [← hleg, castHom_castHom]
          exact h0
        show C.comp (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left hmk).symm) (C.id (S.toTower.obj m)))
            (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl m))) ((d.leg m).app m)) =
            (d.leg k).app m
        dsimp only [τ, postStab] at hres ⊢
        rw [← hres, castHom_comp_id_left, castHom_castHom, castHom_rfl]
      · have hkm : k ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hmk)
        rw [postStabUnit_app_ge C k S m hkm]
        have hdm : ∀ r : Nat,
            castHom rfl (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_add_right k r)))
              ((d.leg k).app (k + r)) =
            C.comp (u.app k) (towerIter W.toTower k r) := by
          intro r
          induction r with
          | zero =>
            show castHom rfl (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_refl k))) ((d.leg k).app k) =
              C.comp (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl k))) ((d.leg k).app k))
                (C.id _)
            rw [C.comp_id]
          | succ r ih =>
            have hc := (d.leg k).comm (k + r)
            have hnot : ¬ k + r < k := Nat.not_lt_of_ge (Nat.le_add_right k r)
            change C.comp ((postStab C k S).toTower.proj (k + r)) ((d.leg k).app (k + r + 1)) =
                C.comp ((d.leg k).app (k + r)) (W.toTower.proj (k + r)) at hc
            simp only [postStab, hnot, dite_false] at hc
            have hc2 := congrArg (castHom rfl (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_add_right k r)))) hc
            dsimp only [τ, postStab] at hc2
            rw [← castHom_comp_left, castHom_castHom, ← castHom_comp_left] at hc2
            have hL : C.comp (castHom (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_add_right k (r + 1))).symm) rfl
                (C.id (S.toTower.obj k))) ((d.leg k).app (k + r + 1)) =
                castHom rfl (congrArg S.toTower.obj (Nat.min_eq_right (Nat.le_add_right k (r + 1))))
                  ((d.leg k).app (k + r + 1)) := by
              dsimp only [τ, postStab]
              rw [← castHom_comp_right, C.id_comp]
            rw [hL] at hc2
            exact hc2.trans ((congrArg (fun p => C.comp p (W.toTower.proj (k + r))) ih).trans (C.assoc _ _ _))
        have hEq : k + (m - k) = m := Nat.add_sub_of_le hkm
        have h1 : C.comp (castHom (congrArg S.toTower.obj hEq)
            (congrArg S.toTower.obj (Nat.min_eq_right hkm).symm) (towerIter S.toTower k (m - k))) (u.app m) =
            castHom (congrArg W.toTower.obj hEq) (congrArg S.toTower.obj (Nat.min_eq_right hkm).symm)
              (C.comp (towerIter S.toTower k (m - k)) (u.app (k + (m - k)))) := by
          have huCast : u.app m = castHom (congrArg W.toTower.obj hEq) (congrArg S.toTower.obj hEq) (u.app (k + (m - k))) :=
            fam_cast_eq_symm (fun r => u.app r) hEq
          exact (congrArg (C.comp _) huCast).trans (comp_castHom_mid _ _ _ _ _)
        dsimp only [τ, postStab] at h1 ⊢
        exact h1.trans ((congrArg (castHom (congrArg W.toTower.obj hEq)
            (congrArg S.toTower.obj (Nat.min_eq_right hkm).symm))
          ((pretowerMor_comm_iter u k (m - k)).trans (hdm (m - k)).symm)).trans
          ((castHom_castHom _ _ _ _ _).trans (fam_cast_eq (fun r => (d.leg k).app r) hEq)))
    refine ⟨u, hComp, fun u' hu' => preTowerMor_ext (fun m => ?_)⟩
    have hm := congrFun (congrArg PretowerMor.app (hu' m)) m
    change C.comp ((postStabUnit C m S).app m) (u'.app m) = (d.leg m).app m at hm
    rw [postStabUnit_app_le C m S m (Nat.le_refl m)] at hm
    dsimp only [τ, postStab] at hm
    rw [castHom_comp_id_left] at hm
    change u'.app m = castHom rfl (congrArg S.toTower.obj (Nat.min_eq_left (Nat.le_refl m))) ((d.leg m).app m)
    rw [← hm, castHom_castHom, castHom_rfl]

private theorem towerIter_postCat_step_left {C : PostnikovCat.{u}} (τ : Tower (PostCat C)) :
    ∀ (d k r : Nat),
      C.comp ((τ.proj k).app r) ((towerIter τ (k + 1) d).app r) =
        castHom (congrArg (fun s => (τ.obj s).toTower.obj r) (Nat.add_right_comm k d 1)) rfl
          ((towerIter τ k (d + 1)).app r) := by
  intro d
  induction d with
  | zero =>
    intro k r
    show C.comp ((τ.proj k).app r) (C.id _) = castHom rfl rfl (C.comp (C.id _) ((τ.proj k).app r))
    rw [C.comp_id, C.id_comp, castHom_rfl]
  | succ d ih =>
    intro k r
    have hEq : k + d + 1 = k + 1 + d := Nat.add_right_comm k d 1
    have hProjCast : (τ.proj (k + 1 + d)).app r =
        castHom (congrArg (fun s => (τ.obj s).toTower.obj r) (congrArg Nat.succ hEq))
          (congrArg (fun s => (τ.obj s).toTower.obj r) hEq)
          ((τ.proj (k + d + 1)).app r) :=
      fam_cast_eq_symm (fun s => (τ.proj s).app r) hEq
    calc C.comp ((τ.proj k).app r) (C.comp ((towerIter τ (k + 1) d).app r) ((τ.proj (k + 1 + d)).app r))
        = C.comp (C.comp ((τ.proj k).app r) ((towerIter τ (k + 1) d).app r)) ((τ.proj (k + 1 + d)).app r) :=
            (C.assoc _ _ _).symm
      _ = C.comp (castHom (congrArg (fun s => (τ.obj s).toTower.obj r) hEq) rfl ((towerIter τ k (d + 1)).app r))
            (castHom (congrArg (fun s => (τ.obj s).toTower.obj r) (congrArg Nat.succ hEq))
              (congrArg (fun s => (τ.obj s).toTower.obj r) hEq) ((τ.proj (k + d + 1)).app r)) := by
            rw [ih k r, hProjCast]
      _ = castHom (congrArg (fun s => (τ.obj s).toTower.obj r) (congrArg Nat.succ hEq)) rfl
            (C.comp ((towerIter τ k (d + 1)).app r) ((τ.proj (k + d + 1)).app r)) :=
            comp_castHom_mid _ _ _ _ _

private theorem postCat_pretowers_effective (C : PostnikovCat.{u}) (τ : Tower (PostCat C))
    (hτ : ∀ k : Nat, ExhibitsPostTrunc k (τ.proj k)) :
    ∃ (D : PostnikovPretower C) (c : Cone τ D),
      IsLimitCone c ∧ ∀ k : Nat, ExhibitsPostTrunc k (c.leg k) := by
  have hStepIso : ∀ k : Nat,
      ∃ e : PretowerMor (postStab C k (τ.obj (k + 1))) (τ.obj k),
        PretowerMor.comp e (postStabUnit C k (τ.obj (k + 1))) = τ.proj k ∧
        IsPretowerIso e := by
    intro k
    obtain ⟨e, he, _⟩ := (postStabUnit_exhibits C k (τ.obj (k + 1))).2 (τ.obj k) (hτ k).1 (τ.proj k)
    obtain ⟨d, hd, _⟩ := (hτ k).2 (postStab C k (τ.obj (k + 1))) (postStab_isTrunc C k (τ.obj (k + 1)))
      (postStabUnit C k (τ.obj (k + 1)))
    refine ⟨e, he, d, ?_, ?_⟩
    · obtain ⟨_, _, hu⟩ := (postStabUnit_exhibits C k (τ.obj (k + 1))).2 _
        (postStab_isTrunc C k (τ.obj (k + 1))) (postStabUnit C k (τ.obj (k + 1)))
      have h1 : PretowerMor.comp (PretowerMor.comp d e) (postStabUnit C k (τ.obj (k + 1))) =
          postStabUnit C k (τ.obj (k + 1)) :=
        (preMor_assoc d e (postStabUnit C k (τ.obj (k + 1)))).trans
          ((congrArg (PretowerMor.comp d) he).trans hd)
      exact (hu _ h1).trans (hu (PretowerMor.id _) (preMor_id_comp _)).symm
    · obtain ⟨_, _, hu⟩ := (hτ k).2 _ (hτ k).1 (τ.proj k)
      have h1 : PretowerMor.comp (PretowerMor.comp e d) (τ.proj k) = τ.proj k :=
        (preMor_assoc e d (τ.proj k)).trans
          ((congrArg (PretowerMor.comp e) hd).trans he)
      exact (hu _ h1).trans (hu (PretowerMor.id _) (preMor_id_comp _)).symm
  have hAppIso : ∀ (k m : Nat), m ≤ k → IsIso ((τ.proj k).app m) := by
    intro k m hmk
    obtain ⟨e, he, ⟨d, hde, hed⟩⟩ := hStepIso k
    have hEq := congrFun (congrArg PretowerMor.app he) m
    change C.comp (e.app m) ((postStabUnit C k (τ.obj (k + 1))).app m) = (τ.proj k).app m at hEq
    rw [postStabUnit_app_le C k (τ.obj (k + 1)) m hmk] at hEq
    have hIsoE : IsIso (e.app m) :=
      ⟨d.app m, congrFun (congrArg PretowerMor.app hde) m, congrFun (congrArg PretowerMor.app hed) m⟩
    rw [← hEq]
    exact isIso_comp hIsoE (isIso_castHom _ _ (isIso_id _))
  let D : PostnikovPretower C :=
    { toTower :=
        { obj := fun m => (τ.obj m).toTower.obj m
          proj := fun m => C.comp ((τ.proj m).app m) ((τ.obj (m + 1)).toTower.proj m) }
      exhibits := fun m =>
        exhibitsTrunc_comp_iso ((τ.obj (m + 1)).exhibits m)
          (hAppIso m m (Nat.le_refl m)) ((τ.obj m).exhibits m).1 }
  have hTauDownIso : ∀ (m d : Nat), IsIso ((towerIter τ m d).app m) := by
    intro m d
    induction d with
    | zero => exact isIso_id _
    | succ d ih => exact isIso_comp ih (hAppIso (m + d) m (Nat.le_add_right m d))
  have hInvCongr : ∀ (m : Nat) {d₁ d₂ : Nat} (hd : d₁ = d₂) {B : C.Obj}
      (h1 : (τ.obj (m + d₁)).toTower.obj m = B) (h2 : (τ.obj (m + d₂)).toTower.obj m = B),
      castHom rfl h1 (Classical.choose (hTauDownIso m d₁)) =
        castHom rfl h2 (Classical.choose (hTauDownIso m d₂)) := by
    intro m d₁ d₂ hd B h1 h2
    subst hd; rfl
  have hIterAppCongr : ∀ (k : Nat) {d₁ d₂ : Nat} (hd : d₁ = d₂) {A B : C.Obj}
      (hA1 : (τ.obj (k + d₁)).toTower.obj (k + d₁) = A) (hA2 : (τ.obj (k + d₂)).toTower.obj (k + d₂) = A)
      (hB1 : (τ.obj k).toTower.obj (k + d₁) = B) (hB2 : (τ.obj k).toTower.obj (k + d₂) = B),
      castHom hA1 hB1 ((towerIter τ k d₁).app (k + d₁)) =
        castHom hA2 hB2 ((towerIter τ k d₂).app (k + d₂)) := by
    intro k d₁ d₂ hd A B hA1 hA2 hB1 hB2
    subst hd; rfl
  have hInvZero : ∀ m : Nat, Classical.choose (hTauDownIso m 0) = C.id ((τ.obj m).toTower.obj m) := by
    intro m
    have hs := Classical.choose_spec (hTauDownIso m 0)
    exact (C.comp_id _).symm.trans hs.1
  let legApp : ∀ (k m : Nat), C.Hom (D.toTower.obj m) ((τ.obj k).toTower.obj m) := fun k m =>
    if hmk : m ≤ k then
      castHom rfl (congrArg (fun r => (τ.obj r).toTower.obj m) (Nat.add_sub_of_le hmk))
        (Classical.choose (hTauDownIso m (k - m)))
    else
      have hkm : k ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hmk)
      castHom (congrArg (fun r => (τ.obj r).toTower.obj r) (Nat.add_sub_of_le hkm))
        (congrArg (fun r => (τ.obj k).toTower.obj r) (Nat.add_sub_of_le hkm))
        ((towerIter τ k (m - k)).app (k + (m - k)))
  have hLegComm : ∀ (k m : Nat),
      C.comp ((τ.obj k).toTower.proj m) (legApp k (m + 1)) = C.comp (legApp k m) (D.toTower.proj m) := by
    intro k m
    by_cases h1 : m + 1 ≤ k
    · have h0 : m ≤ k := Nat.le_trans (Nat.le_succ m) h1
      simp only [legApp, h1, h0, dite_true]
      have hsub : k - m = (k - (m + 1)) + 1 := by
        have := Nat.sub_add_cancel h1; omega
      have hEq1 : m + 1 + (k - (m + 1)) = k := Nat.add_sub_of_le h1
      let d := k - (m + 1)
      have hEq2 : m + (d + 1) = m + 1 + d := Nat.add_right_comm m d 1
      rw [hInvCongr m hsub _ (congrArg (fun r => (τ.obj r).toTower.obj m) (hEq2.trans hEq1))]
      have hStepMain : C.comp ((τ.obj (m + 1 + d)).toTower.proj m) (Classical.choose (hTauDownIso (m + 1) d)) =
          C.comp (castHom rfl (congrArg (fun r => (τ.obj r).toTower.obj m) hEq2)
            (Classical.choose (hTauDownIso m (d + 1)))) (D.toTower.proj m) := by
        let inv0 := Classical.choose (hTauDownIso m (d + 1))
        let hinv0 := Classical.choose_spec (hTauDownIso m (d + 1))
        let inv1 := Classical.choose (hTauDownIso (m + 1) d)
        let hinv1 := Classical.choose_spec (hTauDownIso (m + 1) d)
        have hcommDown := (towerIter τ (m + 1) d).comm m
        have htd' : C.comp ((τ.proj m).app m) ((towerIter τ (m + 1) d).app m) =
            castHom (congrArg (fun r => (τ.obj r).toTower.obj m) hEq2) rfl
              ((towerIter τ m (d + 1)).app m) :=
          towerIter_postCat_step_left τ d m m
        have h1' : C.comp (castHom rfl (congrArg (fun r => (τ.obj r).toTower.obj m) hEq2) inv0)
            (C.comp ((τ.proj m).app m) ((towerIter τ (m + 1) d).app m)) =
            C.id ((τ.obj (m + 1 + d)).toTower.obj m) := by
          rw [htd', comp_castHom_mid, hinv0.1, castHom_id]
        have h2' : C.comp (C.comp ((towerIter τ (m + 1) d).app m) ((τ.obj (m + 1 + d)).toTower.proj m)) inv1 =
            (τ.obj (m + 1)).toTower.proj m := by
          rw [← hcommDown, C.assoc, hinv1.2, C.comp_id]
        calc C.comp ((τ.obj (m + 1 + d)).toTower.proj m) inv1
            = C.comp (C.id _) (C.comp ((τ.obj (m + 1 + d)).toTower.proj m) inv1) := (C.id_comp _).symm
          _ = C.comp (C.comp (castHom rfl (congrArg (fun r => (τ.obj r).toTower.obj m) hEq2) inv0)
                (C.comp ((τ.proj m).app m) ((towerIter τ (m + 1) d).app m)))
                (C.comp ((τ.obj (m + 1 + d)).toTower.proj m) inv1) := by rw [← h1']
          _ = C.comp (castHom rfl (congrArg (fun r => (τ.obj r).toTower.obj m) hEq2) inv0)
                (C.comp ((τ.proj m).app m)
                  (C.comp (C.comp ((towerIter τ (m + 1) d).app m) ((τ.obj (m + 1 + d)).toTower.proj m)) inv1)) := by
                rw [C.assoc, C.assoc, C.assoc, ← C.assoc ((towerIter τ (m + 1) d).app m)]
          _ = C.comp (castHom rfl (congrArg (fun r => (τ.obj r).toTower.obj m) hEq2) inv0)
                (D.toTower.proj m) := by rw [h2']
      have hprojK : (τ.obj k).toTower.proj m =
          castHom (congrArg (fun r => (τ.obj r).toTower.obj (m + 1)) hEq1)
            (congrArg (fun r => (τ.obj r).toTower.obj m) hEq1) ((τ.obj (m + 1 + d)).toTower.proj m) :=
        fam_cast_eq_symm (fun r => (τ.obj r).toTower.proj m) hEq1
      have hL := (congrArg (fun p => C.comp p _) hprojK).trans
        (comp_castHom_mid rfl (congrArg (fun r => (τ.obj r).toTower.obj (m + 1)) hEq1)
          (congrArg (fun r => (τ.obj r).toTower.obj m) hEq1)
          ((τ.obj (m + 1 + d)).toTower.proj m) (Classical.choose (hTauDownIso (m + 1) d)))
      rw [hL, hStepMain, ← castHom_comp_left, castHom_castHom]
    · by_cases h0 : m ≤ k
      · have hmk : m = k := Nat.le_antisymm h0 (Nat.le_of_not_lt h1)
        subst hmk
        simp only [legApp, Nat.le_refl, Nat.not_succ_le_self, dite_true, dite_false]
        rw [hInvCongr m (Nat.sub_self m) _ rfl, hInvZero m, castHom_rfl, C.id_comp]
        rw [hIterAppCongr m (Nat.add_sub_cancel_left m 1) _ rfl _ rfl, castHom_rfl]
        have h1step : (towerIter τ m 1).app (m + 1) = (τ.proj m).app (m + 1) := C.id_comp _
        rw [h1step]
        exact (τ.proj m).comm m
      · have hkm : k ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge h0)
        simp only [legApp, h1, h0, dite_false]
        have hsub : m + 1 - k = (m - k) + 1 := Nat.succ_sub hkm
        have hEq0 : k + (m - k) = m := Nat.add_sub_of_le hkm
        let d := m - k
        rw [hIterAppCongr k hsub _ (congrArg (fun r => (τ.obj r).toTower.obj r) (congrArg Nat.succ hEq0))
            _ (congrArg (fun r => (τ.obj k).toTower.obj r) (congrArg Nat.succ hEq0))]
        have hprojK : (τ.obj k).toTower.proj m =
            castHom (congrArg (fun r => (τ.obj k).toTower.obj r) (congrArg Nat.succ hEq0))
              (congrArg (fun r => (τ.obj k).toTower.obj r) hEq0) ((τ.obj k).toTower.proj (k + d)) :=
          fam_cast_eq_symm (fun r => (τ.obj k).toTower.proj r) hEq0
        have hprojD : D.toTower.proj m =
            castHom (congrArg (fun r => (τ.obj r).toTower.obj r) (congrArg Nat.succ hEq0))
              (congrArg (fun r => (τ.obj r).toTower.obj r) hEq0) (D.toTower.proj (k + d)) :=
          fam_cast_eq_symm (fun r => D.toTower.proj r) hEq0
        have hL : C.comp ((τ.obj k).toTower.proj m)
            (castHom (congrArg (fun r => (τ.obj r).toTower.obj r) (congrArg Nat.succ hEq0))
              (congrArg (fun r => (τ.obj k).toTower.obj r) (congrArg Nat.succ hEq0))
              ((towerIter τ k (d + 1)).app (k + d + 1))) =
            castHom (congrArg (fun r => (τ.obj r).toTower.obj r) (congrArg Nat.succ hEq0))
              (congrArg (fun r => (τ.obj k).toTower.obj r) hEq0)
              (C.comp ((τ.obj k).toTower.proj (k + d)) ((towerIter τ k (d + 1)).app (k + d + 1))) :=
          (congrArg (fun p => C.comp p _) hprojK).trans (comp_castHom_mid _ _ _ _ _)
        have hR : C.comp (castHom (congrArg (fun r => (τ.obj r).toTower.obj r) hEq0)
              (congrArg (fun r => (τ.obj k).toTower.obj r) hEq0) ((towerIter τ k d).app (k + d)))
            (D.toTower.proj m) =
            castHom (congrArg (fun r => (τ.obj r).toTower.obj r) (congrArg Nat.succ hEq0))
              (congrArg (fun r => (τ.obj k).toTower.obj r) hEq0)
              (C.comp ((towerIter τ k d).app (k + d)) (D.toTower.proj (k + d))) :=
          (congrArg (C.comp _) hprojD).trans (comp_castHom_mid _ _ _ _ _)
        exact hL.trans ((congrArg (castHom _ _) (by
          calc C.comp ((τ.obj k).toTower.proj (k + d)) ((towerIter τ k (d + 1)).app (k + d + 1))
              = C.comp ((towerIter τ k (d + 1)).app (k + d)) ((τ.obj (k + d + 1)).toTower.proj (k + d)) :=
                  (towerIter τ k (d + 1)).comm (k + d)
            _ = C.comp ((towerIter τ k d).app (k + d)) (D.toTower.proj (k + d)) := C.assoc _ _ _)).trans hR.symm)
  let c : Cone τ D :=
    { leg := fun k => { app := legApp k, comm := hLegComm k }
      comm := fun k => preTowerMor_ext (fun m => by
        show C.comp ((τ.proj k).app m) (legApp (k + 1) m) = legApp k m
        by_cases h1 : m ≤ k
        · have h2 : m ≤ k + 1 := Nat.le_trans h1 (Nat.le_succ k)
          simp only [legApp, h1, h2, dite_true]
          have hsub : k + 1 - m = (k - m) + 1 := Nat.succ_sub h1
          have hEq0 : m + (k - m) = k := Nat.add_sub_of_le h1
          let d := k - m
          rw [hInvCongr m hsub _ (congrArg (fun r => (τ.obj r).toTower.obj m) (congrArg Nat.succ hEq0))]
          have hprojK : (τ.proj k).app m =
              castHom (congrArg (fun r => (τ.obj r).toTower.obj m) (congrArg Nat.succ hEq0))
                (congrArg (fun r => (τ.obj r).toTower.obj m) hEq0) ((τ.proj (m + d)).app m) :=
            fam_cast_eq_symm (fun r => (τ.proj r).app m) hEq0
          have hL := (congrArg (fun p => C.comp p _) hprojK).trans
            (comp_castHom_mid rfl (congrArg (fun r => (τ.obj r).toTower.obj m) (congrArg Nat.succ hEq0))
              (congrArg (fun r => (τ.obj r).toTower.obj m) hEq0)
              ((τ.proj (m + d)).app m) (Classical.choose (hTauDownIso m (d + 1))))
          rw [hL]
          congr 1
          let inv0 := Classical.choose (hTauDownIso m d)
          let hinv0 := Classical.choose_spec (hTauDownIso m d)
          let inv1 := Classical.choose (hTauDownIso m (d + 1))
          let hinv1 := Classical.choose_spec (hTauDownIso m (d + 1))
          calc C.comp ((τ.proj (m + d)).app m) inv1
              = C.comp (C.id _) (C.comp ((τ.proj (m + d)).app m) inv1) := (C.id_comp _).symm
            _ = C.comp (C.comp inv0 ((towerIter τ m d).app m)) (C.comp ((τ.proj (m + d)).app m) inv1) := by
                  rw [hinv0.1]
            _ = C.comp inv0 (C.comp (C.comp ((towerIter τ m d).app m) ((τ.proj (m + d)).app m)) inv1) := by
                  rw [C.assoc, C.assoc]
            _ = C.comp inv0 (C.id _) := congrArg (C.comp inv0) hinv1.2
            _ = inv0 := C.comp_id _
        · by_cases h2 : m ≤ k + 1
          · have hmk : m = k + 1 := Nat.le_antisymm h2 (Nat.lt_of_not_ge h1)
            subst hmk
            simp only [legApp, Nat.le_refl, Nat.not_succ_le_self, dite_true, dite_false]
            rw [hInvCongr (k + 1) (Nat.sub_self (k + 1)) _ rfl, hInvZero (k + 1), castHom_rfl, C.comp_id]
            rw [hIterAppCongr k (Nat.add_sub_cancel_left k 1) _ rfl _ rfl, castHom_rfl]
            exact (C.id_comp _).symm
          · have hkm : k + 1 ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge h2)
            simp only [legApp, h1, h2, dite_false]
            have hsub : m - k = (m - (k + 1)) + 1 := by
              have := Nat.sub_add_cancel hkm; omega
            have hEq1 : k + 1 + (m - (k + 1)) = m := Nat.add_sub_of_le hkm
            let d := m - (k + 1)
            have hEq2 : k + (d + 1) = k + 1 + d := Nat.add_right_comm k d 1
            rw [hIterAppCongr k hsub _ (congrArg (fun r => (τ.obj r).toTower.obj r) (hEq2.trans hEq1))
                _ (congrArg (fun r => (τ.obj k).toTower.obj r) (hEq2.trans hEq1))]
            have hprojM : (τ.proj k).app m =
                castHom (congrArg (fun r => (τ.obj (k + 1)).toTower.obj r) hEq1)
                  (congrArg (fun r => (τ.obj k).toTower.obj r) hEq1) ((τ.proj k).app (k + 1 + d)) :=
              fam_cast_eq_symm (fun r => (τ.proj k).app r) hEq1
            have hL := (congrArg (fun p => C.comp p _) hprojM).trans
              (comp_castHom_mid (congrArg (fun r => (τ.obj r).toTower.obj r) hEq1)
                (congrArg (fun r => (τ.obj (k + 1)).toTower.obj r) hEq1)
                (congrArg (fun r => (τ.obj k).toTower.obj r) hEq1)
                ((τ.proj k).app (k + 1 + d)) ((towerIter τ (k + 1) d).app (k + 1 + d)))
            rw [hL]
            have hc := towerIter_postCat_step_left τ d k (k + 1 + d)
            have hIterCast : (towerIter τ k (d + 1)).app (k + 1 + d) =
                castHom (congrArg (fun r => (τ.obj (k + (d + 1))).toTower.obj r) hEq2)
                  (congrArg (fun r => (τ.obj k).toTower.obj r) hEq2) ((towerIter τ k (d + 1)).app (k + (d + 1))) :=
              fam_cast_eq_symm (fun r => (towerIter τ k (d + 1)).app r) hEq2
            rw [hc, hIterCast, castHom_castHom, castHom_castHom]) }
  have hLegIsoStab : ∀ k : Nat,
      ∃ e : PretowerMor (postStab C k D) (τ.obj k),
        PretowerMor.comp e (postStabUnit C k D) = c.leg k ∧ IsPretowerIso e := by
    intro k
    have hTruncK : IsPostTrunc k (τ.obj k) := (hτ k).1
    obtain ⟨e, he, _⟩ := (postStabUnit_exhibits C k D).2 (τ.obj k) hTruncK (c.leg k)
    have hEmIso : ∀ m : Nat, m ≤ k → IsIso (e.app m) := by
      intro m hmk
      have hEq := congrFun (congrArg PretowerMor.app he) m
      change C.comp (e.app m) ((postStabUnit C k D).app m) = (c.leg k).app m at hEq
      rw [postStabUnit_app_le C k D m hmk] at hEq
      dsimp only [postStab] at hEq
      rw [castHom_comp_id_right] at hEq
      have hLegIso : IsIso ((c.leg k).app m) := by
        show IsIso (legApp k m)
        simp only [legApp, hmk, dite_true]
        apply isIso_castHom
        exact ⟨(towerIter τ m (k - m)).app m, (Classical.choose_spec (hTauDownIso m (k - m))).2,
          (Classical.choose_spec (hTauDownIso m (k - m))).1⟩
      have h2 := congrArg (castHom (congrArg D.toTower.obj (Nat.min_eq_left hmk).symm) rfl) hEq
      rw [castHom_castHom, castHom_rfl] at h2
      rw [h2]
      exact isIso_castHom _ _ hLegIso
    have hAllIso : ∀ m : Nat, IsIso (e.app m) := by
      intro m
      by_cases hmk : m ≤ k
      · exact hEmIso m hmk
      · have hkm : k ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hmk)
        have hAt : ∀ d : Nat, IsIso (e.app (k + d)) := by
          intro d
          induction d with
          | zero => exact hEmIso k (Nat.le_refl k)
          | succ d ih =>
            have hP1 : IsIso ((τ.obj k).toTower.proj (k + d)) := hTruncK (k + d) (Nat.le_add_right k d)
            have hP2 : IsIso ((postStab C k D).toTower.proj (k + d)) :=
              postStab_isTrunc C k D (k + d) (Nat.le_add_right k d)
            obtain ⟨p1Inv, hp11, hp12⟩ := hP1
            obtain ⟨eInv, he1, he2⟩ := ih
            obtain ⟨p2Inv, hp21, hp22⟩ := hP2
            refine ⟨C.comp p2Inv (C.comp eInv ((τ.obj k).toTower.proj (k + d))), ?_, ?_⟩
            · calc C.comp (C.comp p2Inv (C.comp eInv ((τ.obj k).toTower.proj (k + d)))) (e.app (k + d + 1))
                  = C.comp p2Inv (C.comp eInv (C.comp ((τ.obj k).toTower.proj (k + d)) (e.app (k + d + 1)))) := by
                      rw [C.assoc, C.assoc]
                _ = C.comp p2Inv (C.comp eInv (C.comp (e.app (k + d)) ((postStab C k D).toTower.proj (k + d)))) := by
                      rw [e.comm]
                _ = C.comp p2Inv (C.comp (C.comp eInv (e.app (k + d))) ((postStab C k D).toTower.proj (k + d))) := by
                      rw [C.assoc]
                _ = C.comp p2Inv ((postStab C k D).toTower.proj (k + d)) := by rw [he1, C.id_comp]
                _ = C.id _ := hp21
            · have hstep : C.comp (e.app (k + d + 1)) p2Inv = C.comp p1Inv (e.app (k + d)) := by
                calc C.comp (e.app (k + d + 1)) p2Inv
                    = C.comp (C.id _) (C.comp (e.app (k + d + 1)) p2Inv) := (C.id_comp _).symm
                  _ = C.comp (C.comp p1Inv ((τ.obj k).toTower.proj (k + d))) (C.comp (e.app (k + d + 1)) p2Inv) := by
                        rw [hp11]
                  _ = C.comp p1Inv (C.comp (C.comp ((τ.obj k).toTower.proj (k + d)) (e.app (k + d + 1))) p2Inv) := by
                        rw [C.assoc, C.assoc]
                  _ = C.comp p1Inv (C.comp (C.comp (e.app (k + d)) ((postStab C k D).toTower.proj (k + d))) p2Inv) := by
                        rw [e.comm]
                  _ = C.comp p1Inv (C.comp (e.app (k + d)) (C.comp ((postStab C k D).toTower.proj (k + d)) p2Inv)) := by
                        rw [C.assoc]
                  _ = C.comp p1Inv (e.app (k + d)) := by rw [hp22, C.comp_id]
              calc C.comp (e.app (k + d + 1)) (C.comp p2Inv (C.comp eInv ((τ.obj k).toTower.proj (k + d))))
                  = C.comp (C.comp (e.app (k + d + 1)) p2Inv) (C.comp eInv ((τ.obj k).toTower.proj (k + d))) :=
                      (C.assoc _ _ _).symm
                _ = C.comp (C.comp p1Inv (e.app (k + d))) (C.comp eInv ((τ.obj k).toTower.proj (k + d))) := by
                      rw [hstep]
                _ = C.comp p1Inv (C.comp (C.comp (e.app (k + d)) eInv) ((τ.obj k).toTower.proj (k + d))) := by
                      rw [C.assoc, C.assoc]
                _ = C.comp p1Inv ((τ.obj k).toTower.proj (k + d)) := by rw [he2, C.id_comp]
                _ = C.id _ := hp11
        have hEq : k + (m - k) = m := Nat.add_sub_of_le hkm
        rw [← fam_cast_eq (fun r => e.app r) hEq]
        exact isIso_castHom _ _ (hAt (m - k))
    let eInv : PretowerMor (τ.obj k) (postStab C k D) :=
      { app := fun m => Classical.choose (hAllIso m)
        comm := fun m => by
          let inv0 := Classical.choose (hAllIso m)
          let hinv0 := Classical.choose_spec (hAllIso m)
          let inv1 := Classical.choose (hAllIso (m + 1))
          let hinv1 := Classical.choose_spec (hAllIso (m + 1))
          calc C.comp ((postStab C k D).toTower.proj m) inv1
              = C.comp (C.id _) (C.comp ((postStab C k D).toTower.proj m) inv1) := (C.id_comp _).symm
            _ = C.comp (C.comp inv0 (e.app m)) (C.comp ((postStab C k D).toTower.proj m) inv1) := by rw [hinv0.1]
            _ = C.comp inv0 (C.comp (C.comp (e.app m) ((postStab C k D).toTower.proj m)) inv1) := by
                  rw [C.assoc, C.assoc]
            _ = C.comp inv0 (C.comp (C.comp ((τ.obj k).toTower.proj m) (e.app (m + 1))) inv1) := by rw [← e.comm]
            _ = C.comp inv0 (C.comp ((τ.obj k).toTower.proj m) (C.comp (e.app (m + 1)) inv1)) := by rw [C.assoc]
            _ = C.comp inv0 ((τ.obj k).toTower.proj m) := by rw [hinv1.2, C.comp_id] }
    refine ⟨e, he, eInv,
      preTowerMor_ext (fun m => (Classical.choose_spec (hAllIso m)).1),
      preTowerMor_ext (fun m => (Classical.choose_spec (hAllIso m)).2)⟩
  have hEx : ∀ k : Nat, ExhibitsPostTrunc k (c.leg k) := by
    intro k
    obtain ⟨e, he, ⟨eInv, he1, he2⟩⟩ := hLegIsoStab k
    rw [← he]
    refine ⟨(hτ k).1, fun Z hZ f => ?_⟩
    obtain ⟨g, hg, hguniq⟩ := (postStabUnit_exhibits C k D).2 Z hZ f
    refine ⟨PretowerMor.comp g eInv, ?_, fun g' hg' => ?_⟩
    · calc PretowerMor.comp (PretowerMor.comp g eInv) (PretowerMor.comp e (postStabUnit C k D))
          = PretowerMor.comp g (PretowerMor.comp (PretowerMor.comp eInv e) (postStabUnit C k D)) :=
              (preMor_assoc g eInv _).trans (congrArg (PretowerMor.comp g) (preMor_assoc eInv e _).symm)
        _ = PretowerMor.comp g (PretowerMor.comp (PretowerMor.id _) (postStabUnit C k D)) := by rw [he1]
        _ = PretowerMor.comp g (postStabUnit C k D) := by rw [preMor_id_comp]
        _ = f := hg
    · have h1 : PretowerMor.comp (PretowerMor.comp g' e) (postStabUnit C k D) = f :=
        (preMor_assoc g' e (postStabUnit C k D)).trans hg'
      have h2 : PretowerMor.comp g' e = g := hguniq _ h1
      calc g' = PretowerMor.comp g' (PretowerMor.id _) := (preMor_comp_id g').symm
        _ = PretowerMor.comp g' (PretowerMor.comp e eInv) := by rw [he2]
        _ = PretowerMor.comp (PretowerMor.comp g' e) eInv := (preMor_assoc g' e eInv).symm
        _ = PretowerMor.comp g eInv := by rw [h2]
  have hLim : IsLimitCone c := by
    obtain ⟨τS, cS, _, hcS, hLimS⟩ := postStab_self_convergent C D
    have hIsoS : ∀ k : Nat, ∃ e : PretowerMor (τS.obj k) (τ.obj k),
        PretowerMor.comp e (cS.leg k) = c.leg k ∧ IsPretowerIso e := by
      intro k
      obtain ⟨e, he, _⟩ := (hcS k).2 (τ.obj k) (hEx k).1 (c.leg k)
      obtain ⟨d, hd, _⟩ := (hEx k).2 (τS.obj k) (hcS k).1 (cS.leg k)
      refine ⟨e, he, d, ?_, ?_⟩
      · obtain ⟨_, _, hu⟩ := (hcS k).2 _ (hcS k).1 (cS.leg k)
        have h1 : PretowerMor.comp (PretowerMor.comp d e) (cS.leg k) = cS.leg k :=
          (preMor_assoc d e (cS.leg k)).trans ((congrArg (PretowerMor.comp d) he).trans hd)
        exact (hu _ h1).trans (hu (PretowerMor.id _) (preMor_id_comp _)).symm
      · obtain ⟨_, _, hu⟩ := (hEx k).2 _ (hEx k).1 (c.leg k)
        have h1 : PretowerMor.comp (PretowerMor.comp e d) (c.leg k) = c.leg k :=
          (preMor_assoc e d (c.leg k)).trans ((congrArg (PretowerMor.comp e) hd).trans he)
        exact (hu _ h1).trans (hu (PretowerMor.id _) (preMor_id_comp _)).symm
    intro W d
    dsimp only [PostCat] at W d ⊢
    let dS : Cone τS W :=
      { leg := fun k =>
          let eInv := Classical.choose (Classical.choose_spec (hIsoS k)).2
          PretowerMor.comp eInv (d.leg k)
        comm := fun k => by
          dsimp only
          let e0 := Classical.choose (hIsoS k)
          let he0 := Classical.choose_spec (hIsoS k)
          let e0Inv := Classical.choose he0.2
          let he0Inv := Classical.choose_spec he0.2
          let e1 := Classical.choose (hIsoS (k + 1))
          let he1 := Classical.choose_spec (hIsoS (k + 1))
          let e1Inv := Classical.choose he1.2
          let he1Inv := Classical.choose_spec he1.2
          have hZ1 : IsPostTrunc (k + 1) (τ.obj k) := fun m hm =>
            (hEx k).1 m (Nat.le_trans (Nat.le_succ k) hm)
          have hcomm_e : PretowerMor.comp (τ.proj k) e1 = PretowerMor.comp e0 (τS.proj k) := by
            obtain ⟨_, _, hu⟩ := (hcS (k + 1)).2 (τ.obj k) hZ1 (c.leg k)
            have h1 : PretowerMor.comp (PretowerMor.comp (τ.proj k) e1) (cS.leg (k + 1)) = c.leg k :=
              (preMor_assoc (τ.proj k) e1 (cS.leg (k + 1))).trans
                ((congrArg (PretowerMor.comp (τ.proj k)) he1.1).trans (c.comm k))
            have h2 : PretowerMor.comp (PretowerMor.comp e0 (τS.proj k)) (cS.leg (k + 1)) = c.leg k :=
              (preMor_assoc e0 (τS.proj k) (cS.leg (k + 1))).trans
                ((congrArg (PretowerMor.comp e0) (cS.comm k)).trans he0.1)
            exact (hu _ h1).trans (hu _ h2).symm
          have hcomm_inv : PretowerMor.comp (τS.proj k) e1Inv = PretowerMor.comp e0Inv (τ.proj k) := by
            calc PretowerMor.comp (τS.proj k) e1Inv
                = PretowerMor.comp (PretowerMor.id _) (PretowerMor.comp (τS.proj k) e1Inv) :=
                    (preMor_id_comp _).symm
              _ = PretowerMor.comp (PretowerMor.comp e0Inv e0) (PretowerMor.comp (τS.proj k) e1Inv) := by
                    rw [he0Inv.1]
              _ = PretowerMor.comp e0Inv (PretowerMor.comp (PretowerMor.comp e0 (τS.proj k)) e1Inv) :=
                    (preMor_assoc e0Inv e0 _).trans (congrArg (PretowerMor.comp e0Inv) (preMor_assoc e0 (τS.proj k) e1Inv).symm)
              _ = PretowerMor.comp e0Inv (PretowerMor.comp (PretowerMor.comp (τ.proj k) e1) e1Inv) := by
                    rw [← hcomm_e]
              _ = PretowerMor.comp e0Inv (PretowerMor.comp (τ.proj k) (PretowerMor.comp e1 e1Inv)) :=
                    congrArg (PretowerMor.comp e0Inv) (preMor_assoc (τ.proj k) e1 e1Inv)
              _ = PretowerMor.comp e0Inv (PretowerMor.comp (τ.proj k) (PretowerMor.id _)) := by rw [he1Inv.2]
              _ = PretowerMor.comp e0Inv (τ.proj k) :=
                    congrArg (PretowerMor.comp e0Inv) (preMor_comp_id (τ.proj k))
          have hdc : PretowerMor.comp (τ.proj k) (d.leg (k + 1)) = d.leg k := d.comm k
          calc PretowerMor.comp (τS.proj k) (PretowerMor.comp e1Inv (d.leg (k + 1)))
              = PretowerMor.comp (PretowerMor.comp (τS.proj k) e1Inv) (d.leg (k + 1)) :=
                  (preMor_assoc (τS.proj k) e1Inv (d.leg (k + 1))).symm
            _ = PretowerMor.comp (PretowerMor.comp e0Inv (τ.proj k)) (d.leg (k + 1)) := by rw [hcomm_inv]
            _ = PretowerMor.comp e0Inv (PretowerMor.comp (τ.proj k) (d.leg (k + 1))) :=
                  preMor_assoc e0Inv (τ.proj k) (d.leg (k + 1))
            _ = PretowerMor.comp e0Inv (d.leg k) := congrArg (PretowerMor.comp e0Inv) hdc }
    obtain ⟨u, hu, huuniq⟩ := hLimS W dS
    refine ⟨u, fun k => ?_, fun u' hu' => ?_⟩
    · let e := Classical.choose (hIsoS k)
      let he := Classical.choose_spec (hIsoS k)
      let eInv := Classical.choose he.2
      let heInv := Classical.choose_spec he.2
      have huk : PretowerMor.comp (cS.leg k) u = PretowerMor.comp eInv (d.leg k) := hu k
      calc PretowerMor.comp (c.leg k) u
          = PretowerMor.comp (PretowerMor.comp e (cS.leg k)) u := by rw [he.1]
        _ = PretowerMor.comp e (PretowerMor.comp (cS.leg k) u) := preMor_assoc e (cS.leg k) u
        _ = PretowerMor.comp e (PretowerMor.comp eInv (d.leg k)) := congrArg (PretowerMor.comp e) huk
        _ = PretowerMor.comp (PretowerMor.comp e eInv) (d.leg k) := (preMor_assoc e eInv (d.leg k)).symm
        _ = PretowerMor.comp (PretowerMor.id _) (d.leg k) := by rw [heInv.2]
        _ = d.leg k := preMor_id_comp (d.leg k)
    · apply huuniq u'
      intro k
      let e := Classical.choose (hIsoS k)
      let he := Classical.choose_spec (hIsoS k)
      let eInv := Classical.choose he.2
      let heInv := Classical.choose_spec he.2
      have hu'k : PretowerMor.comp (c.leg k) u' = d.leg k := hu' k
      calc PretowerMor.comp (cS.leg k) u'
          = PretowerMor.comp (PretowerMor.id _) (PretowerMor.comp (cS.leg k) u') := (preMor_id_comp _).symm
        _ = PretowerMor.comp (PretowerMor.comp eInv e) (PretowerMor.comp (cS.leg k) u') := by rw [heInv.1]
        _ = PretowerMor.comp eInv (PretowerMor.comp (PretowerMor.comp e (cS.leg k)) u') :=
              (preMor_assoc eInv e _).trans (congrArg (PretowerMor.comp eInv) (preMor_assoc e (cS.leg k) u').symm)
        _ = PretowerMor.comp eInv (PretowerMor.comp (c.leg k) u') := by rw [he.1]
        _ = PretowerMor.comp eInv (d.leg k) := congrArg (PretowerMor.comp eInv) hu'k
  exact ⟨D, c, hLim, hEx⟩

end OMA.S_mo_468162

theorem OMA.solution : type_of% @OMA.S_mo_468162.main := by
  refine ⟨?_, ⟨OMA.S_mo_468162.finStabCat, OMA.S_mo_468162.finStabCat_separation⟩,
    ⟨OMA.S_mo_468162.stdPowCat, OMA.S_mo_468162.stdPowCat_benchmark⟩,
    ⟨OMA.S_mo_468162.grAbPostCat, OMA.S_mo_468162.grAbPostCat_benchmark⟩, ?_⟩
  · intro C
    exact ⟨fun X => ⟨OMA.S_mo_468162.canonPostTower C X, OMA.S_mo_468162.canonPostCone C X,
        OMA.S_mo_468162.canonPostCone_isTower C X⟩,
      OMA.S_mo_468162.convergent_implies_ff C,
      OMA.S_mo_468162.htt_5_5_6_26 C⟩
  · intro C
    exact ⟨OMA.S_mo_468162.postStab_self_convergent C,
      OMA.S_mo_468162.postCat_pretowers_effective C⟩
