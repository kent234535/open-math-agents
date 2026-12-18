import OMAStatements.S_mo_263737

open OMA.S_mo_263737

namespace OMA.P_mo_263737

/-!
## Part 1: Induced Grothendieck Topology under Covering Density (C1)
-/

private theorem sieve_ext {S : SpaceCat} {C : InftyCat S} {c : C.Obj}
    {R T : Sieve C c} (h : ∀ {x : C.Obj} (f : C.hHom x c), R.mem f ↔ T.mem f) : R = T := by
  cases R
  cases T
  congr
  funext x f
  exact propext (h f)

private theorem covering_mono {S : SpaceCat} {C : InftyCat S} (τ : GrothendieckTopology C)
    {c : C.Obj} {R T : Sieve C c}
    (hsub : ∀ {x : C.Obj} (f : C.hHom x c), R.mem f → T.mem f)
    (hR : τ.IsCovering c R) : τ.IsCovering c T := by
  apply τ.covering_trans R T hR
  intro x f hf
  have heq : pullbackSieve f T = maximalSieve C x := by
    apply sieve_ext
    intro y g
    constructor
    · intro _; trivial
    · intro _; exact hsub (C.hcomp f g) (R.closed g hf)
  rw [heq]
  exact τ.covering_max x

private theorem generated_mono {S : SpaceCat} {C : InftyCat S} (i : FullSubCat C)
    {d : i.D.Obj} {R T : Sieve i.D d}
    (hsub : ∀ {x : i.D.Obj} (f : i.D.hHom x d), R.mem f → T.mem f)
    {x : C.Obj} (f : C.hHom x (i.obj d))
    (hf : (generatedSieve i R).mem f) : (generatedSieve i T).mem f := by
  rcases hf with ⟨d', g, r, hr, hfeq⟩
  exact ⟨d', g, r, hsub r hr, hfeq⟩

private theorem generated_restricted_covering {S : SpaceCat} {C : InftyCat S}
    (i : FullSubCat C) (τ : GrothendieckTopology C) (hDense : IsCoveringDense i τ)
    {d : i.D.Obj} (T : Sieve C (i.obj d)) (hT : τ.IsCovering (i.obj d) T) :
    τ.IsCovering (i.obj d) (generatedSieve i (restrictedSieve i T)) := by
  apply τ.covering_trans T (generatedSieve i (restrictedSieve i T)) hT
  intro x f hf
  apply covering_mono τ _ (hDense x)
  intro y u hu
  rcases hu with ⟨d', g, h, hueq⟩
  let r : i.D.hHom d' d := i.preimageH (C.hcomp f h)
  have hr_map : i.mapH r = C.hcomp f h := i.mapH_preimageH (C.hcomp f h)
  have hr_mem : (restrictedSieve i T).mem r := by
    change T.mem (i.mapH r)
    rw [hr_map]
    exact T.closed h hf
  refine ⟨d', g, r, hr_mem, ?_⟩
  rw [hueq, hr_map, C.hassoc]

private theorem induced_covering_max {S : SpaceCat} {C : InftyCat S}
    (i : FullSubCat C) (τ : GrothendieckTopology C) (d : i.D.Obj) :
    InducedCovering i τ d (maximalSieve i.D d) := by
  change τ.IsCovering (i.obj d) (generatedSieve i (maximalSieve i.D d))
  have heq : generatedSieve i (maximalSieve i.D d) = maximalSieve C (i.obj d) := by
    apply sieve_ext
    intro x f
    constructor
    · intro _; trivial
    · intro _
      refine ⟨d, f, i.D.hid d, trivial, ?_⟩
      rw [i.mapH_id, C.hid_left]
  rw [heq]
  exact τ.covering_max (i.obj d)

private theorem induced_covering_pullback {S : SpaceCat} {C : InftyCat S}
    (i : FullSubCat C) (τ : GrothendieckTopology C) (hDense : IsCoveringDense i τ)
    {d d' : i.D.Obj} (f : i.D.hHom d' d) (R : Sieve i.D d)
    (hR : InducedCovering i τ d R) :
    InducedCovering i τ d' (pullbackSieve f R) := by
  change τ.IsCovering (i.obj d') (generatedSieve i (pullbackSieve f R))
  let T : Sieve C (i.obj d') := pullbackSieve (i.mapH f) (generatedSieve i R)
  have hT : τ.IsCovering (i.obj d') T := τ.covering_pullback (i.mapH f) (generatedSieve i R) hR
  have hgenT : τ.IsCovering (i.obj d') (generatedSieve i (restrictedSieve i T)) :=
    generated_restricted_covering i τ hDense T hT
  apply covering_mono τ _ hgenT
  intro x u hu
  apply generated_mono i _ u hu
  intro d'' h hh
  change R.mem (i.D.hcomp f h)
  have hh' : (generatedSieve i R).mem (C.hcomp (i.mapH f) (i.mapH h)) := hh
  rcases hh' with ⟨d''', g, r, hr, hcomp_eq⟩
  let g' : i.D.hHom d'' d''' := i.preimageH g
  have hg' : i.mapH g' = g := i.mapH_preimageH g
  have hmap_eq : i.mapH (i.D.hcomp f h) = i.mapH (i.D.hcomp r g') := by
    rw [i.mapH_comp, i.mapH_comp, hg']
    exact hcomp_eq
  have hfh : i.D.hcomp f h = i.D.hcomp r g' := by
    have h1 := congrArg i.preimageH hmap_eq
    rw [i.preimageH_mapH, i.preimageH_mapH] at h1
    exact h1
  rw [hfh]
  exact R.closed g' hr

private theorem induced_covering_trans {S : SpaceCat} {C : InftyCat S}
    (i : FullSubCat C) (τ : GrothendieckTopology C)
    {d : i.D.Obj} (R T : Sieve i.D d)
    (hR : InducedCovering i τ d R)
    (hT : ∀ (x : i.D.Obj) (f : i.D.hHom x d), R.mem f → InducedCovering i τ x (pullbackSieve f T)) :
    InducedCovering i τ d T := by
  change τ.IsCovering (i.obj d) (generatedSieve i T)
  apply τ.covering_trans (generatedSieve i R) (generatedSieve i T) hR
  intro x f hf
  rcases hf with ⟨d', g, r, hr, hfeq⟩
  have hcov_pb : τ.IsCovering (i.obj d') (generatedSieve i (pullbackSieve r T)) := hT d' r hr
  have hcov_g : τ.IsCovering x (pullbackSieve g (generatedSieve i (pullbackSieve r T))) :=
    τ.covering_pullback g (generatedSieve i (pullbackSieve r T)) hcov_pb
  apply covering_mono τ _ hcov_g
  intro y u hu
  change (generatedSieve i T).mem (C.hcomp f u)
  rcases hu with ⟨d'', k, t, ht, hgueq⟩
  refine ⟨d'', k, i.D.hcomp r t, ht, ?_⟩
  rw [hfeq, ← C.hassoc, hgueq, C.hassoc, ← i.mapH_comp]

private theorem part1_induced_topology
    (S : SpaceCat) (C : InftyCat S) (i : FullSubCat C) (τ : GrothendieckTopology C)
    (hDense : IsCoveringDense i τ) :
    ∃ τD : GrothendieckTopology i.D,
      ∀ (d : i.D.Obj) (R : Sieve i.D d), τD.IsCovering d R ↔ InducedCovering i τ d R := by
  refine ⟨{
    IsCovering := InducedCovering i τ
    covering_max := induced_covering_max i τ
    covering_pullback := fun f R hR => induced_covering_pullback i τ hDense f R hR
    covering_trans := fun R T hR hT => induced_covering_trans i τ R T hR hT
  }, ?_⟩
  intro d R
  exact Iff.rfl

/-!
## Part 2: Sufficiency of the Comparison Lemma (C1 + C2 ⇒ Sh_τ(C) ≃ Sh_{τ|_D}(D))
-/

private theorem iBangMap_precomp_equiv {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
    {PC : PShCat S C} {PD : PShCat S i.D} (K : KanTriple i PC PD)
    {X Y : PD.Obj} (f : PD.Hom X Y) (hf : PShEquiv PD f) (Z : PC.Obj) :
    S.IsEquiv (PC.precomp (K.iBangMap f) Z) := by
  have hnat := K.adjBang_nat_left f Z
  have h1 : S.IsEquiv (S.comp (PD.precomp f (K.iStar Z)) (K.adjBang Y Z)) :=
    S.equiv_comp (K.adjBang_equiv Y Z) (hf (K.iStar Z)).1
  rw [hnat] at h1
  exact S.equiv_of_comp_left h1 (K.adjBang_equiv X Z)

private theorem iStar_preserves_sheaves {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
    {PC : PShCat S C} {PD : PShCat S i.D} (K : KanTriple i PC PD)
    (τ : GrothendieckTopology C) (τD : GrothendieckTopology i.D)
    (hτD : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hKan : IsLocallyKanDense K τ)
    (F : PC.Obj) (hF : IsSheaf PC τ F) :
    IsSheaf PD τD (K.iStar F) := by
  intro d R hR
  have hR' : τ.IsCovering (i.obj d) (generatedSieve i R) := (hτD d R).mp hR
  have h_sieve_gen : S.IsEquiv (PC.precomp (PC.sieveIncl (generatedSieve i R)) F) :=
    hF (i.obj d) (generatedSieve i R) hR'
  have h_eps_all : ∀ X : PC.Obj, IsLocalEquiv PC τ (K.epsBang X) :=
    K.epsBang_local_of_yoneda τ hKan
  have h_eps_dom : S.IsEquiv (PC.precomp (K.epsBang (K.iBang (PD.sieveObj R))) F) :=
    h_eps_all (K.iBang (PD.sieveObj R)) F hF
  have h_eps_cod : S.IsEquiv (PC.precomp (K.epsBang (PC.sieveObj (generatedSieve i R))) F) :=
    h_eps_all (PC.sieveObj (generatedSieve i R)) F hF
  have h_bang_star :
      S.IsEquiv (PC.precomp (K.iBangMap (K.iStarMap (K.sieveFactor R))) F) :=
    iBangMap_precomp_equiv K (K.iStarMap (K.sieveFactor R)) (K.sieveFactor_iStar_equiv R) F
  have h_nat_eps := congrArg (fun u => PC.precomp u F) (K.epsBang_nat (K.sieveFactor R))
  rw [PC.precomp_comp, PC.precomp_comp] at h_nat_eps
  have h_rhs_equiv :
      S.IsEquiv (S.comp (PC.precomp (K.iBangMap (K.iStarMap (K.sieveFactor R))) F)
        (PC.precomp (K.epsBang (PC.sieveObj (generatedSieve i R))) F)) :=
    S.equiv_comp h_eps_cod h_bang_star
  rw [← h_nat_eps] at h_rhs_equiv
  have h_factor : S.IsEquiv (PC.precomp (K.sieveFactor R) F) :=
    S.equiv_of_comp_left h_rhs_equiv h_eps_dom
  have h_comm := congrArg (fun u => PC.precomp u F) (K.sieveFactor_comm R)
  rw [PC.precomp_comp, PC.precomp_comp] at h_comm
  have h_lhs_equiv :
      S.IsEquiv (S.comp (PC.precomp (K.sieveFactor R) F)
        (PC.precomp (PC.sieveIncl (generatedSieve i R)) F)) :=
    S.equiv_comp h_sieve_gen h_factor
  rw [h_comm] at h_lhs_equiv
  have h_bang_incl : S.IsEquiv (PC.precomp (K.iBangMap (PD.sieveIncl R)) F) :=
    S.equiv_of_comp_right h_lhs_equiv (K.yonedaComp_equiv d F).1
  have h_adj := K.adjBang_nat_left (PD.sieveIncl R) F
  have h_adj_rhs :
      S.IsEquiv (S.comp (K.adjBang (PD.sieveObj R) F)
        (PC.precomp (K.iBangMap (PD.sieveIncl R)) F)) :=
    S.equiv_comp h_bang_incl (K.adjBang_equiv (PD.sieveObj R) F)
  rw [← h_adj] at h_adj_rhs
  exact S.equiv_of_comp_right h_adj_rhs (K.adjBang_equiv (PD.yoneda d) F)

private theorem iLower_preserves_sheaves {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
    {PC : PShCat S C} {PD : PShCat S i.D} (K : KanTriple i PC PD)
    (τ : GrothendieckTopology C) (τD : GrothendieckTopology i.D)
    (hτD : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hDense : IsCoveringDense i τ)
    (G : PD.Obj) (hG : IsSheaf PD τD G) :
    IsSheaf PC τ (K.iLower G) := by
  intro c R hR
  have h_iStar : S.IsEquiv (PD.precomp (K.iStarMap (PC.sieveIncl R)) G) := by
    apply K.sieve_pullback_descent c R G
    intro d f
    apply hG d (restrictedSieve i (pullbackSieve f R))
    rw [hτD]
    exact generated_restricted_covering i τ hDense (pullbackSieve f R) (τ.covering_pullback f R hR)
  have h_adj := K.adjLower_nat_left (PC.sieveIncl R) G
  have h_lhs : S.IsEquiv (S.comp (PD.precomp (K.iStarMap (PC.sieveIncl R)) G)
      (K.adjLower (PC.yoneda c) G)) :=
    S.equiv_comp (K.adjLower_equiv (PC.yoneda c) G) h_iStar
  rw [h_adj] at h_lhs
  exact S.equiv_of_comp_left h_lhs (K.adjLower_equiv (PC.sieveObj R) G)

private theorem unit_equiv_on_sheaves {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
    {PC : PShCat S C} {PD : PShCat S i.D} (K : KanTriple i PC PD)
    (τ : GrothendieckTopology C) (hKan : IsLocallyKanDense K τ)
    (F : PC.Obj) (hF : IsSheaf PC τ F) :
    PShEquiv PC (K.etaLower F) := by
  apply PC.yoneda_detects_equiv (K.etaLower F)
  intro c
  have h_eps : S.IsEquiv (PC.precomp (K.epsBang (PC.yoneda c)) F) := hKan c F hF
  have h_lhs :
      S.IsEquiv (S.comp (K.adjBang (K.iStar (PC.yoneda c)) F)
        (PC.precomp (K.epsBang (PC.yoneda c)) F)) :=
    S.equiv_comp h_eps (K.adjBang_equiv (K.iStar (PC.yoneda c)) F)
  rw [K.mate_identity (PC.yoneda c) F] at h_lhs
  exact S.equiv_of_comp_left h_lhs (K.adjLower_equiv (PC.yoneda c) (K.iStar F))

private theorem part2_comparison_lemma
    (S : SpaceCat) (C : InftyCat S) (i : FullSubCat C) (τ : GrothendieckTopology C)
    (PC : PShCat S C) (PD : PShCat S i.D) (K : KanTriple i PC PD)
    (τD : GrothendieckTopology i.D)
    (hτD : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hDense : IsCoveringDense i τ)
    (hKan : IsLocallyKanDense K τ) :
    SheafEquivalence K τ τD := by
  refine {
    iStar_preserves := fun F hF => iStar_preserves_sheaves K τ τD hτD hKan F hF
    iLower_preserves := fun G hG => iLower_preserves_sheaves K τ τD hτD hDense G hG
    unit_equiv := fun F hF => unit_equiv_on_sheaves K τ hKan F hF
    counit_equiv := fun G _ => K.epsLower_equiv G
    iStar_fully_faithful := ?_
    iLower_fully_faithful := ?_
  }
  · intro F1 F2 _ hF2
    rw [← K.iStarMapSpace_eq F1 F2]
    have h_unit := (unit_equiv_on_sheaves K τ hKan F2 hF2 F1).2
    exact S.equiv_comp h_unit (K.adjLower_equiv F1 (K.iStar F2))
  · intro G1 G2 _ _
    have h_eq := K.iLowerMapSpace_eq G1 G2
    have h_counit : S.IsEquiv (PD.precomp (K.epsLower G1) G2) := (K.epsLower_equiv G1 G2).1
    rw [← h_eq] at h_counit
    exact S.equiv_of_comp_left h_counit (K.adjLower_equiv (K.iLower G1) G2)

/-!
## Part 3: Necessity of Local Kan Density (C2)
-/

private theorem part3_necessity
    (S : SpaceCat) (C : InftyCat S) (i : FullSubCat C) (τ : GrothendieckTopology C)
    (PC : PShCat S C) (PD : PShCat S i.D) (K : KanTriple i PC PD)
    (τD : GrothendieckTopology i.D)
    (hEq : SheafEquivalence K τ τD) :
    IsLocallyKanDense K τ := by
  intro c F hF
  have h_unit : S.IsEquiv (PC.postcomp (K.etaLower F) (PC.yoneda c)) :=
    (hEq.unit_equiv F hF (PC.yoneda c)).2
  have h_rhs :
      S.IsEquiv (S.comp (K.adjLower (PC.yoneda c) (K.iStar F))
        (PC.postcomp (K.etaLower F) (PC.yoneda c))) :=
    S.equiv_comp h_unit (K.adjLower_equiv (PC.yoneda c) (K.iStar F))
  rw [← K.mate_identity (PC.yoneda c) F] at h_rhs
  exact S.equiv_of_comp_left h_rhs (K.adjBang_equiv (K.iStar (PC.yoneda c)) F)

/-!
## Part 4: Hypercomplete Descent Automaticity
-/

private theorem part4_hypercomplete
    (S : SpaceCat) (C : InftyCat S) (i : FullSubCat C) (τ : GrothendieckTopology C)
    (PC : PShCat S C) (PD : PShCat S i.D) (K : KanTriple i PC PD)
    (τD : GrothendieckTopology i.D)
    (hτD : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hDense : IsCoveringDense i τ)
    (hHyp : IsHypercompleteDescent K τ) :
    IsLocallyKanDense K τ ∧ SheafEquivalence K τ τD := by
  have hKan : IsLocallyKanDense K τ := by
    intro c
    apply hHyp (K.epsBang (PC.yoneda c))
    intro Z
    have htri := K.triangle_bang (PC.yoneda c)
    constructor
    · have h1 := congrArg (fun u => PD.precomp u Z) htri
      rw [PD.precomp_comp, PD.precomp_id] at h1
      have h_id : S.IsEquiv (S.id (PD.Map (K.iStar (PC.yoneda c)) Z)) :=
        S.equiv_id (PD.Map (K.iStar (PC.yoneda c)) Z)
      rw [← h1] at h_id
      exact S.equiv_of_comp_left h_id (K.etaBang_equiv (K.iStar (PC.yoneda c)) Z).1
    · have h2 := congrArg (fun u => PD.postcomp u Z) htri
      rw [PD.postcomp_comp, PD.postcomp_id] at h2
      have h_id : S.IsEquiv (S.id (PD.Map Z (K.iStar (PC.yoneda c)))) :=
        S.equiv_id (PD.Map Z (K.iStar (PC.yoneda c)))
      rw [← h2] at h_id
      exact S.equiv_of_comp_right h_id (K.etaBang_equiv (K.iStar (PC.yoneda c)) Z).2
  exact ⟨hKan, part2_comparison_lemma S C i τ PC PD K τD hτD hDense hKan⟩

/-!
## Part 5: Concrete Non-Vacuous Realization (2-Object Site with Proper Dense Subsite)
-/

private def IsBij {A B : Type 0} (f : A → B) : Prop :=
  (∀ a1 a2, f a1 = f a2 → a1 = a2) ∧ (∀ b, ∃ a, f a = b)

private def concreteSpaceCat : SpaceCat where
  Space := Type 0
  Hom := fun A B => A → B
  id := fun _ x => x
  comp := fun g f x => g (f x)
  IsEquiv := fun f => IsBij f
  equiv_id := fun _ => ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
  equiv_comp := fun {_ _ _} {f g} hf hg =>
    ⟨fun a1 a2 h => hf.1 a1 a2 (hg.1 (f a1) (f a2) h),
     fun z =>
       let ⟨y, hy⟩ := hg.2 z
       let ⟨x, hx⟩ := hf.2 y
       ⟨x, Eq.trans (congrArg g hx) hy⟩⟩
  equiv_of_comp_right := fun {_ _ _} {f g} hgf hf =>
    ⟨fun y1 y2 h =>
       let ⟨x1, hx1⟩ := hf.2 y1
       let ⟨x2, hx2⟩ := hf.2 y2
       have h' : g (f x1) = g (f x2) := by rw [hx1, hx2]; exact h
       have hx : x1 = x2 := hgf.1 x1 x2 h'
       by rw [← hx1, ← hx2, hx],
     fun z =>
       let ⟨x, hx⟩ := hgf.2 z
       ⟨f x, hx⟩⟩
  equiv_of_comp_left := fun {_ _ _} {f g} hgf hg =>
    ⟨fun x1 x2 h => hgf.1 x1 x2 (congrArg g h),
     fun y =>
       let ⟨x, hx⟩ := hgf.2 (g y)
       ⟨x, hg.1 (f x) y hx⟩⟩

private def concreteC : InftyCat concreteSpaceCat where
  Obj := Bool
  hHom := fun a b => PLift (a = false ∨ b = true)
  hid := fun a =>
    match a with
    | false => ⟨Or.inl rfl⟩
    | true => ⟨Or.inr rfl⟩
  hcomp := fun {x y z} g f =>
    match x, y, z, g, f with
    | false, _, _, _, _ => ⟨Or.inl rfl⟩
    | true, _, true, _, _ => ⟨Or.inr rfl⟩
    | true, false, false, _, ⟨h⟩ =>
      False.elim (match h with | Or.inl h1 => Bool.noConfusion h1 | Or.inr h2 => Bool.noConfusion h2)
    | true, true, false, ⟨h⟩, _ =>
      False.elim (match h with | Or.inl h1 => Bool.noConfusion h1 | Or.inr h2 => Bool.noConfusion h2)
  hid_left := fun {x y} f => by
    cases x <;> cases y <;> cases f with
    | up _ => rfl
  hid_right := fun {x y} f => by
    cases x <;> cases y <;> cases f with
    | up _ => rfl
  hassoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;> cases h <;> cases g <;> cases f <;> rfl
  Map := fun a b => PLift (a = false ∨ b = true)

private def concreteD : InftyCat concreteSpaceCat where
  Obj := PUnit
  hHom := fun _ _ => PUnit
  hid := fun _ => PUnit.unit
  hcomp := fun _ _ => PUnit.unit
  hid_left := fun _ => rfl
  hid_right := fun _ => rfl
  hassoc := fun _ _ _ => rfl
  Map := fun _ _ => PUnit

private def concreteInc : FullSubCat concreteC where
  D := concreteD
  obj := fun _ => false
  mapH := fun _ => ⟨Or.inl rfl⟩
  mapH_id := fun _ => rfl
  mapH_comp := fun _ _ => rfl
  preimageH := fun _ => PUnit.unit
  mapH_preimageH := fun f => by cases f; rfl
  preimageH_mapH := fun f => by cases f; rfl
  mapSpace := fun _ _ _ => ⟨Or.inl rfl⟩
  mapSpace_equiv := fun _ _ =>
    ⟨fun a1 a2 _ => by cases a1; cases a2; rfl,
     fun b => ⟨PUnit.unit, by cases b; rfl⟩⟩

private def concreteTop : GrothendieckTopology concreteC where
  IsCovering := fun c R => R.mem (⟨Or.inl rfl⟩ : concreteC.hHom false c)
  covering_max := fun _ => trivial
  covering_pullback := fun {c c'} f R hR => by
    change R.mem (concreteC.hcomp f ⟨Or.inl rfl⟩)
    have hcomp_eq : concreteC.hcomp f ⟨Or.inl rfl⟩ = (⟨Or.inl rfl⟩ : concreteC.hHom false c) := by
      cases c <;> cases c' <;> cases f <;> rfl
    rw [hcomp_eq]
    exact hR
  covering_trans := fun {c} R T hR hT => by
    have h0 : (pullbackSieve (⟨Or.inl rfl⟩ : concreteC.hHom false c) T).mem
        (⟨Or.inl rfl⟩ : concreteC.hHom false false) := hT false ⟨Or.inl rfl⟩ hR
    have hcomp_eq :
        concreteC.hcomp (⟨Or.inl rfl⟩ : concreteC.hHom false c) (⟨Or.inl rfl⟩ : concreteC.hHom false false) =
          (⟨Or.inl rfl⟩ : concreteC.hHom false c) := by
      cases c <;> rfl
    change T.mem (concreteC.hcomp (⟨Or.inl rfl⟩ : concreteC.hHom false c) ⟨Or.inl rfl⟩) at h0
    rw [hcomp_eq] at h0
    exact h0

private structure PShCObj : Type 1 where
  F0 : Type 0
  F1 : Type 0
  res : F1 → F0

private structure PShCHom (X Y : PShCObj) : Type 0 where
  f0 : X.F0 → Y.F0
  f1 : X.F1 → Y.F1
  comm : ∀ x, f0 (X.res x) = Y.res (f1 x)

private theorem pshCHom_ext {X Y : PShCObj} {α β : PShCHom X Y}
    (h0 : ∀ x, α.f0 x = β.f0 x) (h1 : ∀ x, α.f1 x = β.f1 x) : α = β := by
  cases α
  cases β
  congr
  · funext x; exact h0 x
  · funext x; exact h1 x

private def pshCId (X : PShCObj) : PShCHom X X where
  f0 := fun x => x
  f1 := fun x => x
  comm := fun _ => rfl

private def pshCComp {X Y Z : PShCObj} (g : PShCHom Y Z) (f : PShCHom X Y) : PShCHom X Z where
  f0 := fun x => g.f0 (f.f0 x)
  f1 := fun x => g.f1 (f.f1 x)
  comm := fun x => Eq.trans (congrArg g.f0 (f.comm x)) (g.comm (f.f1 x))

private def pshCYoneda (c : Bool) : PShCObj :=
  match c with
  | false => ⟨PUnit, Empty, Empty.elim⟩
  | true => ⟨PUnit, PUnit, fun x => x⟩

private theorem pshCSieve_res_aux {c : Bool} (R : Sieve concreteC c)
    (hex : ∃ h : concreteC.hHom true c, R.mem h) :
    R.mem (⟨Or.inl rfl⟩ : concreteC.hHom false c) := by
  rcases hex with ⟨h, hm⟩
  have hcomp_eq : concreteC.hcomp h (⟨Or.inl rfl⟩ : concreteC.hHom false true) =
      (⟨Or.inl rfl⟩ : concreteC.hHom false c) := by
    cases c <;> cases h <;> rfl
  exact Eq.mp (congrArg R.mem hcomp_eq) (R.closed ⟨Or.inl rfl⟩ hm)

private theorem pshCSieve_false_empty (R : Sieve concreteC false)
    (hex : ∃ h : concreteC.hHom true false, R.mem h) : False := by
  rcases hex with ⟨h, _⟩
  cases h with
  | up hp =>
    cases hp with
    | inl h1 => exact Bool.noConfusion h1
    | inr h2 => exact Bool.noConfusion h2

private def pshCSieveObj {c : Bool} (R : Sieve concreteC c) : PShCObj where
  F0 := PLift (R.mem (⟨Or.inl rfl⟩ : concreteC.hHom false c))
  F1 := PLift (∃ h : concreteC.hHom true c, R.mem h)
  res := fun ⟨hex⟩ => ⟨pshCSieve_res_aux R hex⟩

private def pshCSieveIncl {c : Bool} (R : Sieve concreteC c) :
    PShCHom (pshCSieveObj R) (pshCYoneda c) :=
  match c with
  | false => {
      f0 := fun _ => PUnit.unit
      f1 := fun ⟨hex⟩ => False.elim (pshCSieve_false_empty R hex)
      comm := fun ⟨hex⟩ => False.elim (pshCSieve_false_empty R hex)
    }
  | true => {
      f0 := fun _ => PUnit.unit
      f1 := fun _ => PUnit.unit
      comm := fun _ => rfl
    }

private def concretePC : PShCat concreteSpaceCat concreteC where
  Obj := PShCObj
  Hom := PShCHom
  id := pshCId
  comp := pshCComp
  Map := PShCHom
  precomp := fun f _ g => pshCComp g f
  postcomp := fun f _ g => pshCComp f g
  precomp_id := fun _ _ => by funext g; exact pshCHom_ext (fun _ => rfl) (fun _ => rfl)
  precomp_comp := fun _ _ _ => by funext h; exact pshCHom_ext (fun _ => rfl) (fun _ => rfl)
  postcomp_id := fun _ _ => by funext g; exact pshCHom_ext (fun _ => rfl) (fun _ => rfl)
  postcomp_comp := fun _ _ _ => by funext h; exact pshCHom_ext (fun _ => rfl) (fun _ => rfl)
  yoneda := pshCYoneda
  sieveObj := pshCSieveObj
  sieveIncl := pshCSieveIncl
  yoneda_detects_equiv := fun {F G} α hY => by
    have h0 : IsBij α.f0 := by
      have hf := hY false
      constructor
      · intro a1 a2 ha
        let u1 : PShCHom (pshCYoneda false) F := ⟨fun _ => a1, Empty.elim, fun e => Empty.elim e⟩
        let u2 : PShCHom (pshCYoneda false) F := ⟨fun _ => a2, Empty.elim, fun e => Empty.elim e⟩
        have heq : pshCComp α u1 = pshCComp α u2 :=
          pshCHom_ext (fun _ => ha) (fun e => Empty.elim e)
        exact congrArg (fun u => u.f0 PUnit.unit) (hf.1 u1 u2 heq)
      · intro b
        let v : PShCHom (pshCYoneda false) G := ⟨fun _ => b, Empty.elim, fun e => Empty.elim e⟩
        rcases hf.2 v with ⟨u, hu⟩
        exact ⟨u.f0 PUnit.unit, congrArg (fun w => w.f0 PUnit.unit) hu⟩
    have h1 : IsBij α.f1 := by
      have ht := hY true
      constructor
      · intro a1 a2 ha
        let u1 : PShCHom (pshCYoneda true) F := ⟨fun _ => F.res a1, fun _ => a1, fun _ => rfl⟩
        let u2 : PShCHom (pshCYoneda true) F := ⟨fun _ => F.res a2, fun _ => a2, fun _ => rfl⟩
        have heq : pshCComp α u1 = pshCComp α u2 :=
          pshCHom_ext (fun _ => by change α.f0 (F.res a1) = α.f0 (F.res a2); rw [α.comm, α.comm, ha])
            (fun _ => ha)
        exact congrArg (fun u => u.f1 PUnit.unit) (ht.1 u1 u2 heq)
      · intro b
        let v : PShCHom (pshCYoneda true) G := ⟨fun _ => G.res b, fun _ => b, fun _ => rfl⟩
        rcases ht.2 v with ⟨u, hu⟩
        exact ⟨u.f1 PUnit.unit, congrArg (fun w => w.f1 PUnit.unit) hu⟩
    let inv0 : G.F0 → F.F0 := fun b => Classical.choose (h0.2 b)
    have hinv0_r : ∀ b, α.f0 (inv0 b) = b := fun b => Classical.choose_spec (h0.2 b)
    have hinv0_l : ∀ a, inv0 (α.f0 a) = a := fun a => h0.1 _ _ (hinv0_r (α.f0 a))
    let inv1 : G.F1 → F.F1 := fun b => Classical.choose (h1.2 b)
    have hinv1_r : ∀ b, α.f1 (inv1 b) = b := fun b => Classical.choose_spec (h1.2 b)
    have hinv1_l : ∀ a, inv1 (α.f1 a) = a := fun a => h1.1 _ _ (hinv1_r (α.f1 a))
    let β : PShCHom G F := {
      f0 := inv0
      f1 := inv1
      comm := fun y => by
        apply h0.1
        rw [hinv0_r, α.comm, hinv1_r]
    }
    have hβα : pshCComp β α = pshCId F := pshCHom_ext hinv0_l hinv1_l
    have hαβ : pshCComp α β = pshCId G := pshCHom_ext hinv0_r hinv1_r
    intro Z
    constructor
    · refine ⟨fun u1 u2 hu => ?_, fun v => ⟨pshCComp v β, ?_⟩⟩
      · have := congrArg (fun w => pshCComp w β) hu
        change pshCComp (pshCComp u1 α) β = pshCComp (pshCComp u2 α) β at this
        have h_assoc1 : pshCComp (pshCComp u1 α) β = pshCComp u1 (pshCComp α β) :=
          pshCHom_ext (fun _ => rfl) (fun _ => rfl)
        have h_assoc2 : pshCComp (pshCComp u2 α) β = pshCComp u2 (pshCComp α β) :=
          pshCHom_ext (fun _ => rfl) (fun _ => rfl)
        rw [h_assoc1, h_assoc2, hαβ] at this
        exact pshCHom_ext (fun x => congrArg (fun w => w.f0 x) this)
          (fun x => congrArg (fun w => w.f1 x) this)
      · change pshCComp (pshCComp v β) α = v
        have h_assoc : pshCComp (pshCComp v β) α = pshCComp v (pshCComp β α) :=
          pshCHom_ext (fun _ => rfl) (fun _ => rfl)
        rw [h_assoc, hβα]
        exact pshCHom_ext (fun _ => rfl) (fun _ => rfl)
    · refine ⟨fun u1 u2 hu => ?_, fun v => ⟨pshCComp β v, ?_⟩⟩
      · have := congrArg (fun w => pshCComp β w) hu
        change pshCComp β (pshCComp α u1) = pshCComp β (pshCComp α u2) at this
        have h_assoc1 : pshCComp β (pshCComp α u1) = pshCComp (pshCComp β α) u1 :=
          pshCHom_ext (fun _ => rfl) (fun _ => rfl)
        have h_assoc2 : pshCComp β (pshCComp α u2) = pshCComp (pshCComp β α) u2 :=
          pshCHom_ext (fun _ => rfl) (fun _ => rfl)
        rw [h_assoc1, h_assoc2, hβα] at this
        exact pshCHom_ext (fun x => congrArg (fun w => w.f0 x) this)
          (fun x => congrArg (fun w => w.f1 x) this)
      · change pshCComp α (pshCComp β v) = v
        have h_assoc : pshCComp α (pshCComp β v) = pshCComp (pshCComp α β) v :=
          pshCHom_ext (fun _ => rfl) (fun _ => rfl)
        rw [h_assoc, hαβ]
        exact pshCHom_ext (fun _ => rfl) (fun _ => rfl)

private def concretePD : PShCat concreteSpaceCat concreteD where
  Obj := Type 0
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  Map := fun X Y => X → Y
  precomp := fun f _ g x => g (f x)
  postcomp := fun f _ g x => f (g x)
  precomp_id := fun _ _ => rfl
  precomp_comp := fun _ _ _ => rfl
  postcomp_id := fun _ _ => rfl
  postcomp_comp := fun _ _ _ => rfl
  yoneda := fun _ => PUnit
  sieveObj := fun {d} R => PLift (@Sieve.mem concreteSpaceCat concreteD d R PUnit.unit PUnit.unit)
  sieveIncl := fun {_} _ _ => PUnit.unit
  yoneda_detects_equiv := fun {F G} α hY => by
    have hbij : IsBij α := by
      have hp := hY PUnit.unit
      constructor
      · intro a1 a2 ha
        have heq : (fun (_ : PUnit) => α a1) = (fun _ => α a2) := by funext _; exact ha
        exact congrArg (fun u => u PUnit.unit) (hp.1 (fun _ => a1) (fun _ => a2) heq)
      · intro b
        rcases hp.2 (fun _ => b) with ⟨u, hu⟩
        exact ⟨u PUnit.unit, congrArg (fun w => w PUnit.unit) hu⟩
    let inv : G → F := fun b => Classical.choose (hbij.2 b)
    have hinv_r : ∀ b, α (inv b) = b := fun b => Classical.choose_spec (hbij.2 b)
    have hinv_l : ∀ a, inv (α a) = a := fun a => hbij.1 _ _ (hinv_r (α a))
    intro Z
    constructor
    · refine ⟨fun u1 u2 hu => ?_, fun v => ⟨fun b => v (inv b), ?_⟩⟩
      · funext b
        have := congrArg (fun w => w (inv b)) hu
        change u1 (α (inv b)) = u2 (α (inv b)) at this
        rw [hinv_r] at this
        exact this
      · funext a; exact congrArg v (hinv_l a)
    · refine ⟨fun u1 u2 hu => ?_, fun v => ⟨fun z => inv (v z), ?_⟩⟩
      · funext z
        exact hbij.1 _ _ (congrArg (fun w => w z) hu)
      · funext z; exact hinv_r (v z)

private theorem concrete_subsite_true_no1
    (hex : ∃ h : concreteC.hHom true true, (subsiteSieve concreteInc true).mem h) : False := by
  rcases hex with ⟨_, hm⟩
  rcases hm with ⟨_, g, _, _⟩
  cases g with
  | up hp =>
    cases hp with
    | inl h1 => exact Bool.noConfusion h1
    | inr h2 => exact Bool.noConfusion h2

private theorem concrete_sheaf_res_bij (F : PShCObj)
    (hF : IsSheaf concretePC concreteTop F) : IsBij F.res := by
  have hcov : concreteTop.IsCovering true (subsiteSieve concreteInc true) :=
    ⟨PUnit.unit, ⟨Or.inl rfl⟩, ⟨Or.inl rfl⟩, rfl⟩
  have hbij := hF true (subsiteSieve concreteInc true) hcov
  have hmem0 : (subsiteSieve concreteInc true).mem (⟨Or.inl rfl⟩ : concreteC.hHom false true) :=
    ⟨PUnit.unit, ⟨Or.inl rfl⟩, ⟨Or.inl rfl⟩, rfl⟩
  constructor
  · intro x1 x2 hx
    let u1 : PShCHom (pshCYoneda true) F := ⟨fun _ => F.res x1, fun _ => x1, fun _ => rfl⟩
    let u2 : PShCHom (pshCYoneda true) F := ⟨fun _ => F.res x2, fun _ => x2, fun _ => rfl⟩
    have heq : pshCComp u1 (pshCSieveIncl (subsiteSieve concreteInc true)) =
        pshCComp u2 (pshCSieveIncl (subsiteSieve concreteInc true)) :=
      pshCHom_ext (fun _ => hx) (fun ⟨hex⟩ => False.elim (concrete_subsite_true_no1 hex))
    exact congrArg (fun u => u.f1 PUnit.unit) (hbij.1 u1 u2 heq)
  · intro y
    let v : PShCHom (pshCSieveObj (subsiteSieve concreteInc true)) F := {
      f0 := fun _ => y
      f1 := fun ⟨hex⟩ => False.elim (concrete_subsite_true_no1 hex)
      comm := fun ⟨hex⟩ => False.elim (concrete_subsite_true_no1 hex)
    }
    rcases hbij.2 v with ⟨u, hu⟩
    refine ⟨u.f1 PUnit.unit, ?_⟩
    have h0 := congrArg (fun w => w.f0 ⟨hmem0⟩) hu
    change u.f0 PUnit.unit = y at h0
    rw [← u.comm PUnit.unit]
    exact h0

private theorem concrete_epsBang_bij_of_res_bij (X F : PShCObj) (hres : IsBij F.res) :
    IsBij (concretePC.precomp (⟨fun x => x, Empty.elim, fun e => Empty.elim e⟩ :
      PShCHom ⟨X.F0, Empty, Empty.elim⟩ X) F) := by
  let inv : F.F0 → F.F1 := fun y => Classical.choose (hres.2 y)
  have hinv_r : ∀ y, F.res (inv y) = y := fun y => Classical.choose_spec (hres.2 y)
  constructor
  · intro u1 u2 hu
    have h0 : ∀ x, u1.f0 x = u2.f0 x := fun x => congrArg (fun w => w.f0 x) hu
    apply pshCHom_ext h0
    intro x
    apply hres.1
    rw [← u1.comm x, ← u2.comm x, h0]
  · intro v
    let u : PShCHom X F := {
      f0 := v.f0
      f1 := fun x => inv (v.f0 (X.res x))
      comm := fun x => (hinv_r (v.f0 (X.res x))).symm
    }
    refine ⟨u, pshCHom_ext (fun _ => rfl) (fun e => Empty.elim e)⟩

private def concreteK : KanTriple concreteInc concretePC concretePD where
  iBang := fun X => ⟨X, Empty, Empty.elim⟩
  iStar := fun F => F.F0
  iLower := fun G => ⟨G, G, fun x => x⟩
  iBangMap := fun f => ⟨f, Empty.elim, fun e => Empty.elim e⟩
  iStarMap := fun f => f.f0
  iLowerMap := fun f => ⟨f, f, fun _ => rfl⟩
  iStarMapSpace := fun _ _ α => α.f0
  iLowerMapSpace := fun _ _ f => ⟨f, f, fun _ => rfl⟩
  adjBang := fun _ _ α => α.f0
  adjBang_equiv := fun _ _ =>
    ⟨fun a1 a2 h => pshCHom_ext (fun x => congrArg (fun u => u x) h) (fun e => Empty.elim e),
     fun f => ⟨⟨f, Empty.elim, fun e => Empty.elim e⟩, rfl⟩⟩
  adjBang_nat_left := fun _ _ => rfl
  etaBang := fun _ x => x
  epsBang := fun _ => ⟨fun x => x, Empty.elim, fun e => Empty.elim e⟩
  epsBang_nat := fun _ => pshCHom_ext (fun _ => rfl) (fun e => Empty.elim e)
  triangle_bang := fun _ => rfl
  adjLower := fun _ _ α => α.f0
  adjLower_equiv := fun X _ =>
    ⟨fun a1 a2 h => by
       have h0 : ∀ x, a1.f0 x = a2.f0 x := fun x => congrArg (fun u => u x) h
       apply pshCHom_ext h0
       intro x
       have c1 := a1.comm x
       have c2 := a2.comm x
       change a1.f0 (X.res x) = a1.f1 x at c1
       change a2.f0 (X.res x) = a2.f1 x at c2
       rw [← c1, ← c2, h0],
     fun f => ⟨⟨f, fun x => f (X.res x), fun _ => rfl⟩, rfl⟩⟩
  adjLower_nat_left := fun _ _ => rfl
  etaLower := fun F => ⟨fun x => x, F.res, fun _ => rfl⟩
  epsLower := fun _ x => x
  etaBang_equiv := fun _ _ =>
    ⟨⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩, ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩⟩
  epsLower_equiv := fun _ _ =>
    ⟨⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩, ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩⟩
  iStarMapSpace_eq := fun _ _ => rfl
  iLowerMapSpace_eq := fun _ _ => rfl
  mate_identity := fun _ _ => rfl
  sieve_pullback_descent := fun c R G hG => by
    have h0 := hG PUnit.unit (⟨Or.inl rfl⟩ : concreteC.hHom false c)
    have heq : @Sieve.mem concreteSpaceCat concreteD PUnit.unit
        (@restrictedSieve concreteSpaceCat concreteC concreteInc PUnit.unit
          (pullbackSieve (⟨Or.inl rfl⟩ : concreteC.hHom false c) R)) PUnit.unit PUnit.unit ↔
        R.mem (⟨Or.inl rfl⟩ : concreteC.hHom false c) := by
      have hcomp_eq :
          concreteC.hcomp (⟨Or.inl rfl⟩ : concreteC.hHom false c) (⟨Or.inl rfl⟩ : concreteC.hHom false false) =
            (⟨Or.inl rfl⟩ : concreteC.hHom false c) := by
        cases c <;> rfl
      change R.mem (concreteC.hcomp (⟨Or.inl rfl⟩ : concreteC.hHom false c) ⟨Or.inl rfl⟩) ↔ _
      rw [hcomp_eq]
    cases c
    · change IsBij (fun (g : PUnit → G) (x : PLift (R.mem ⟨Or.inl rfl⟩)) => g PUnit.unit)
      constructor
      · intro u1 u2 hu
        apply h0.1
        funext ⟨hm⟩
        exact congrArg (fun w => w ⟨heq.mp hm⟩) hu
      · intro v
        rcases h0.2 (fun ⟨hm⟩ => v ⟨heq.mp hm⟩) with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        funext ⟨hm⟩
        exact congrArg (fun w => w ⟨heq.mpr hm⟩) hu
    · change IsBij (fun (g : PUnit → G) (x : PLift (R.mem ⟨Or.inl rfl⟩)) => g PUnit.unit)
      constructor
      · intro u1 u2 hu
        apply h0.1
        funext ⟨hm⟩
        exact congrArg (fun w => w ⟨heq.mp hm⟩) hu
      · intro v
        rcases h0.2 (fun ⟨hm⟩ => v ⟨heq.mp hm⟩) with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        funext ⟨hm⟩
        exact congrArg (fun w => w ⟨heq.mpr hm⟩) hu
  yonedaComp := fun _ => pshCId (pshCYoneda false)
  yonedaComp_equiv := fun _ _ =>
    ⟨⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩, ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩⟩
  sieveFactor := fun {d} R =>
    match d with
    | PUnit.unit => {
        f0 := fun ⟨hm⟩ => ⟨⟨PUnit.unit, ⟨Or.inl rfl⟩, PUnit.unit, hm, rfl⟩⟩
        f1 := Empty.elim
        comm := fun e => Empty.elim e
      }
  sieveFactor_comm := fun {d} _ => by
    cases d
    exact pshCHom_ext (fun _ => rfl) (fun e => Empty.elim e)
  sieveFactor_iStar_equiv := fun {d} R Z => by
    cases d
    have heq : @Sieve.mem concreteSpaceCat concreteD PUnit.unit R PUnit.unit PUnit.unit ↔
        (generatedSieve concreteInc R).mem (⟨Or.inl rfl⟩ : concreteC.hHom false false) := by
      constructor
      · intro hm; exact ⟨PUnit.unit, ⟨Or.inl rfl⟩, PUnit.unit, hm, rfl⟩
      · intro ⟨d', _, r, hr, _⟩; cases d'; cases r; exact hr
    constructor
    · refine ⟨fun u1 u2 hu => ?_, fun v => ⟨fun ⟨hm⟩ => v ⟨heq.mpr hm⟩, ?_⟩⟩
      · funext ⟨hm⟩
        exact congrArg (fun w => w ⟨heq.mpr hm⟩) hu
      · funext ⟨hm⟩; rfl
    · refine ⟨fun u1 u2 hu => ?_, fun v => ⟨fun z => ⟨heq.mpr (v z).down⟩, ?_⟩⟩
      · funext z
        have hz := congrArg (fun w => w z) hu
        cases u1 z; cases u2 z; rfl
      · funext z; cases v z; rfl
  epsBang_local_of_yoneda := fun _ hYon X F hF => by
    have ht := hYon true F hF
    have hres : IsBij F.res := by
      constructor
      · intro x1 x2 hx
        let u1 : PShCHom (pshCYoneda true) F := ⟨fun _ => F.res x1, fun _ => x1, fun _ => rfl⟩
        let u2 : PShCHom (pshCYoneda true) F := ⟨fun _ => F.res x2, fun _ => x2, fun _ => rfl⟩
        have heq : pshCComp u1 (⟨fun x => x, Empty.elim, fun e => Empty.elim e⟩ :
            PShCHom ⟨PUnit, Empty, Empty.elim⟩ (pshCYoneda true)) =
            pshCComp u2 (⟨fun x => x, Empty.elim, fun e => Empty.elim e⟩ :
            PShCHom ⟨PUnit, Empty, Empty.elim⟩ (pshCYoneda true)) :=
          pshCHom_ext (fun _ => hx) (fun e => Empty.elim e)
        exact congrArg (fun u => u.f1 PUnit.unit) (ht.1 u1 u2 heq)
      · intro y
        let v : PShCHom ⟨PUnit, Empty, Empty.elim⟩ F :=
          ⟨fun _ => y, Empty.elim, fun e => Empty.elim e⟩
        rcases ht.2 v with ⟨u, hu⟩
        refine ⟨u.f1 PUnit.unit, ?_⟩
        rw [← u.comm PUnit.unit]
        exact congrArg (fun w => w.f0 PUnit.unit) hu
    exact concrete_epsBang_bij_of_res_bij X F hres

private theorem part5_concrete_realization :
    ∃ (S : SpaceCat) (C : InftyCat S) (i : FullSubCat C) (τ : GrothendieckTopology C)
      (PC : PShCat S C) (PD : PShCat S i.D) (K : KanTriple i PC PD),
      (∃ c : C.Obj, ∀ d : i.D.Obj, i.obj d ≠ c) ∧
      IsCoveringDense i τ ∧
      IsLocallyKanDense K τ := by
  refine ⟨concreteSpaceCat, concreteC, concreteInc, concreteTop, concretePC, concretePD, concreteK, ?_, ?_, ?_⟩
  · exact ⟨true, fun _ h => Bool.noConfusion h⟩
  · intro c
    exact ⟨PUnit.unit, ⟨Or.inl rfl⟩, ⟨Or.inl rfl⟩, by cases c <;> rfl⟩
  · intro c F hF
    exact concrete_epsBang_bij_of_res_bij (pshCYoneda c) F (concrete_sheaf_res_bij F hF)

end OMA.P_mo_263737

theorem OMA.solution : type_of% @OMA.S_mo_263737.main :=
  ⟨OMA.P_mo_263737.part1_induced_topology,
   OMA.P_mo_263737.part2_comparison_lemma,
   OMA.P_mo_263737.part3_necessity,
   OMA.P_mo_263737.part4_hypercomplete,
   OMA.P_mo_263737.part5_concrete_realization⟩
