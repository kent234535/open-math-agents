import OMAStatements.S_mo_155690
import Mathlib.Init

open OMA.S_mo_155690

/-! ### Part 1 Proofs: `A¹`-Invariance, Inverted projections & `𝔾_a` vs. `𝔾_m` (All `private`) -/

private theorem a1_invariance_iff_i0_inv {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) :
    IsA1Invariant F ↔
      ∀ X : Obj,
        (∀ a : F.val X, F.map (S.i0 X) (F.map (S.proj X) a) = a) ∧
        (∀ b : F.val (S.cyl X), F.map (S.proj X) (F.map (S.i0 X) b) = b) := by
  constructor
  · intro hInv X
    have hleft : ∀ a : F.val X, F.map (S.i0 X) (F.map (S.proj X) a) = a := by
      intro a
      rw [← F.map_comp, S.proj_i0, F.map_id]
    refine ⟨hleft, ?_⟩
    intro b
    rcases (hInv X).2 b with ⟨a, ha⟩
    rw [← ha, hleft a]
  · intro hBoth X
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 := congrArg (F.map (S.i0 X)) hab
      rw [(hBoth X).1 a, (hBoth X).1 b] at h1
      exact h1
    · intro b
      exact ⟨F.map (S.i0 X) b, (hBoth X).2 b⟩

private theorem a1_invariance_homotopy {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S)
    (hInv : IsA1Invariant F) :
    (∀ (X : Obj) (b : F.val (S.cyl X)), F.map (S.i0 X) b = F.map (S.i1 X) b) ∧
    (∀ {X Y : Obj} (f g : S.Hom X Y),
      ElemA1Homotopic f g → ∀ a : F.val Y, F.map f a = F.map g a) := by
  have hi0i1 : ∀ (X : Obj) (b : F.val (S.cyl X)), F.map (S.i0 X) b = F.map (S.i1 X) b := by
    intro X b
    rcases (hInv X).2 b with ⟨a, ha⟩
    rw [← ha, ← F.map_comp, ← F.map_comp, S.proj_i0, S.proj_i1]
  refine ⟨hi0i1, ?_⟩
  intro X Y f g hHom a
  rcases hHom with ⟨H, h0, h1⟩
  rw [← h0, ← h1, F.map_comp, F.map_comp]
  exact hi0i1 X (F.map H a)

private theorem projections_inverted_implies_a1_invariant {Obj : Type}
    (S : A1SiteData Obj) (F : Presheaf S) (hProj : ProjectionsInverted S) :
    IsA1Invariant F := by
  intro X
  rcases hProj X with ⟨s, hps, hsp⟩
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h1 := congrArg (F.map s) hab
    rw [← F.map_comp, ← F.map_comp, hps, F.map_id, F.map_id] at h1
    exact h1
  · intro b
    refine ⟨F.map s b, ?_⟩
    rw [← F.map_comp, hsp, F.map_id]

private theorem polyT_not_const : ¬ ∃ c : Int, (constPoly c).coeff = polyT.coeff := by
  intro ⟨c, hc⟩
  have h1 := congrFun hc 1
  change (0 : Int) = 1 at h1
  cases h1

private theorem int_mul_eq_one_cases (p q : Int) (h : p * q = 1) : p = 1 ∨ p = -1 := by
  have habs : p.natAbs * q.natAbs = 1 := by
    rw [← Int.natAbs_mul, h]
    rfl
  have hp1 : p.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
  cases p with
  | ofNat m =>
    have hm : m = 1 := hp1
    subst hm
    exact Or.inl rfl
  | negSucc m =>
    have hm : m + 1 = 1 := hp1
    have hm0 : m = 0 := Nat.succ.inj hm
    subst hm0
    exact Or.inr rfl

private theorem part1_proof : Part1A1Invariance := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ S F
    exact ⟨a1_invariance_iff_i0_inv S F, a1_invariance_homotopy S F⟩
  · intro _ S F hProj
    exact projections_inverted_implies_a1_invariant S F hProj
  · exact ⟨polyT_not_const, int_mul_eq_one_cases, fun _ _ => rfl⟩

/-! ### Part 2 Proofs: Pointed vs. Unpointed Motivic Spaces (All `private`) -/

private theorem pointedMap_ext {X Y : PointedType} {f g : PointedMap X Y}
    (h : ∀ x : X.Carrier, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk tf hf =>
    cases g with
    | mk tg hg =>
      have hfun : tf = tg := funext h
      subst hfun
      rfl

private def addBasepointAdj (X : Type) (Y : PointedType) :
    Bijection (PointedMap (addBasepoint X) Y) (X → Y.Carrier) where
  toFun f := fun x => f.toFun (some x)
  invFun g := ⟨fun o => match o with | none => Y.pt | some x => g x, rfl⟩
  left_inv f := by
    apply pointedMap_ext
    intro o
    cases o with
    | none => exact f.map_pt.symm
    | some _ => rfl
  right_inv _ := rfl

private theorem ptUnit_zero_object (X : PointedType) :
    (∃ f : PointedMap ptUnit X, ∀ g : PointedMap ptUnit X, g = f) ∧
    (∃ f : PointedMap X ptUnit, ∀ g : PointedMap X ptUnit, g = f) := by
  refine ⟨⟨⟨fun _ => X.pt, rfl⟩, ?_⟩, ⟨⟨fun _ => (), rfl⟩, ?_⟩⟩
  · intro g
    apply pointedMap_ext
    intro u
    cases u
    exact g.map_pt
  · intro g
    apply pointedMap_ext
    intro _
    rfl

private def smashLeftUnit (X : PointedType) :
    Bijection (smashProd sphereZero X).Carrier X.Carrier where
  toFun :=
    Quot.lift
      (fun p : Option Unit × X.Carrier =>
        match p.1 with
        | none => X.pt
        | some () => p.2)
      (fun a b hrel => by
        rcases hrel with rfl | ⟨ha, hb⟩
        · rfl
        · have ha' : (match a.1 with | none => X.pt | some () => a.2) = X.pt := by
            rcases a with ⟨oa, xa⟩
            rcases ha with h1 | h2
            · rw [h1]; rfl
            · cases oa with
              | none => rfl
              | some u => cases u; exact h2
          have hb' : (match b.1 with | none => X.pt | some () => b.2) = X.pt := by
            rcases b with ⟨ob, xb⟩
            rcases hb with h1 | h2
            · rw [h1]; rfl
            · cases ob with
              | none => rfl
              | some u => cases u; exact h2
          exact ha'.trans hb'.symm)
  invFun := fun x => Quot.mk (SmashRel sphereZero X) (some (), x)
  left_inv q := by
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨op, xp⟩
      cases op with
      | none =>
        apply Quot.sound
        exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
      | some u =>
        cases u
        rfl
  right_inv _ := rfl

private def addBasepointMonoidal (X Y : Type) :
    Bijection (addBasepoint (X × Y)).Carrier
              (smashProd (addBasepoint X) (addBasepoint Y)).Carrier where
  toFun := fun o =>
    match o with
    | none => (smashProd (addBasepoint X) (addBasepoint Y)).pt
    | some (x, y) => Quot.mk (SmashRel (addBasepoint X) (addBasepoint Y)) (some x, some y)
  invFun :=
    Quot.lift
      (fun p : Option X × Option Y =>
        match p with
        | (some x, some y) => some (x, y)
        | _ => none)
      (fun a b hrel => by
        rcases hrel with rfl | ⟨ha, hb⟩
        · rfl
        · have ha' : (match a with | (some x, some y) => some (x, y) | _ => none) = none := by
            rcases a with ⟨ox, oy⟩
            rcases ha with h1 | h2
            · dsimp at h1; rw [h1]; rfl
            · dsimp at h2; rw [h2]; cases ox <;> rfl
          have hb' : (match b with | (some x, some y) => some (x, y) | _ => none) = none := by
            rcases b with ⟨ox, oy⟩
            rcases hb with h1 | h2
            · dsimp at h1; rw [h1]; rfl
            · dsimp at h2; rw [h2]; cases ox <;> rfl
          exact ha'.trans hb'.symm)
  left_inv o := by
    cases o with
    | none => rfl
    | some p => cases p; rfl
  right_inv q := by
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨ox, oy⟩
      cases ox with
      | none =>
        apply Quot.sound
        exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
      | some x =>
        cases oy with
        | none =>
          apply Quot.sound
          exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
        | some y => rfl

private theorem s3_assoc (a b c : S3) : s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem s3_mul_inv (a : S3) : s3Mul a (s3Inv a) = S3.id := by
  cases a <;> rfl

private theorem part2_proof : Part2PointedVsUnpointed := by
  refine ⟨fun X Y => ⟨addBasepointAdj X Y⟩, ⟨ptUnit_zero_object, ?_⟩,
          ⟨fun X => ⟨smashLeftUnit X⟩, fun X Y => ⟨addBasepointMonoidal X Y⟩⟩,
          ⟨s3_assoc, s3_mul_inv, ?_, ⟨S3.r, rfl⟩⟩⟩
  · intro ⟨f⟩
    exact Empty.elim (f ())
  · intro h
    exact S3.noConfusion h

/-! ### Main Solution (`mo-155690`) -/

theorem OMA.solution : type_of% @OMA.S_mo_155690.main :=
  ⟨part1_proof, part2_proof⟩
