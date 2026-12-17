import OMAStatements.S_mo_425664

namespace OMA.P_mo_425664

open OMA.S_mo_425664

/-! ### Section 1: Equivalence & Quotient Infrastructure -/

private theorem suspRel_equiv (J : IntervalData) (X : PointedType) :
    Equivalence (SuspRel J X) where
  refl x := Or.inl rfl
  symm h := by
    cases h with
    | inl h => exact Or.inl h.symm
    | inr h => exact Or.inr ⟨h.2, h.1⟩
  trans h1 h2 := by
    cases h1 with
    | inl h1 =>
      subst h1
      exact h2
    | inr h1 =>
      cases h2 with
      | inl h2 =>
        subst h2
        exact Or.inr h1
      | inr h2 =>
        exact Or.inr ⟨h1.1, h2.2⟩

private theorem quot_exact {α : Type} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (fun x => r a x)
    (fun _ _ hxy => propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩)
  have ha : f (Quot.mk r a) := hr.refl a
  rw [h] at ha
  exact ha

/-! ### Section 2: Spectrum Gluing Map σ : Σ F*(X, k) →* F*(Σ X, k) -/

private theorem suspDiagRaw_mem (J : IntervalData) (X : PointedType) (k : Nat)
    (t : J.I) (xs : (ConfStar X k).carrier) :
    IsConfStarTuple (ReducedSusp J X) k (suspDiagRaw J X k (t, xs)) := by
  by_cases ht0 : t = J.i0
  · refine Or.inr (fun i => ?_)
    change Quot.mk (SuspRel J X) (t, xs.val i) = Quot.mk (SuspRel J X) (J.i0, X.pt)
    exact Quot.sound (Or.inr ⟨Or.inl ht0, Or.inl rfl⟩)
  · by_cases ht1 : t = J.i1
    · refine Or.inr (fun i => ?_)
      change Quot.mk (SuspRel J X) (t, xs.val i) = Quot.mk (SuspRel J X) (J.i0, X.pt)
      exact Quot.sound (Or.inr ⟨Or.inr (Or.inl ht1), Or.inl rfl⟩)
    · cases xs.property with
      | inr hconst =>
        refine Or.inr (fun i => ?_)
        change Quot.mk (SuspRel J X) (t, xs.val i) = Quot.mk (SuspRel J X) (J.i0, X.pt)
        exact Quot.sound (Or.inr ⟨Or.inr (Or.inr (hconst i)), Or.inl rfl⟩)
      | inl hinj =>
        refine Or.inl (fun i j hij => ?_)
        have hrel : SuspRel J X (t, xs.val i) (t, xs.val j) :=
          quot_exact (suspRel_equiv J X) hij
        cases hrel with
        | inl heq =>
          have hval : xs.val i = xs.val j := congrArg Prod.snd heq
          exact hinj i j hval
        | inr hbase =>
          have hxi : xs.val i = X.pt := by
            cases hbase.1 with
            | inl h => exact absurd h ht0
            | inr h =>
              cases h with
              | inl h => exact absurd h ht1
              | inr h => exact h
          have hxj : xs.val j = X.pt := by
            cases hbase.2 with
            | inl h => exact absurd h ht0
            | inr h =>
              cases h with
              | inl h => exact absurd h ht1
              | inr h => exact h
          exact hinj i j (hxi.trans hxj.symm)

private def suspDiag (J : IntervalData) (X : PointedType) (k : Nat)
    (p : J.I × (ConfStar X k).carrier) : (ConfStar (ReducedSusp J X) k).carrier :=
  ⟨suspDiagRaw J X k p, suspDiagRaw_mem J X k p.1 p.2⟩

private theorem suspDiag_base (J : IntervalData) (X : PointedType) (k : Nat)
    (p : J.I × (ConfStar X k).carrier)
    (hp : IsSuspBase J (ConfStar X k) p) :
    suspDiag J X k p = (ConfStar (ReducedSusp J X) k).pt := by
  apply Subtype.ext
  funext i
  change Quot.mk (SuspRel J X) (p.1, p.2.val i) = Quot.mk (SuspRel J X) (J.i0, X.pt)
  apply Quot.sound
  refine Or.inr ⟨?_, Or.inl rfl⟩
  cases hp with
  | inl h => exact Or.inl h
  | inr h =>
    cases h with
    | inl h => exact Or.inr (Or.inl h)
    | inr h =>
      refine Or.inr (Or.inr ?_)
      exact congrArg (fun z : (ConfStar X k).carrier => z.val i) h

private def glueMap (J : IntervalData) (X : PointedType) (k : Nat) :
    PointedMap (ReducedSusp J (ConfStar X k)) (ConfStar (ReducedSusp J X) k) where
  toFun := Quot.lift (suspDiag J X k) (fun p q hpq => by
    cases hpq with
    | inl heq =>
      subst heq
      rfl
    | inr hbase =>
      rw [suspDiag_base J X k p hbase.1, suspDiag_base J X k q hbase.2])
  map_pt := suspDiag_base J X k (J.i0, (ConfStar X k).pt) (Or.inl rfl)

private theorem glueMap_spec (J : IntervalData) (X : PointedType) (k : Nat) :
    ∃ σ : PointedMap (ReducedSusp J (ConfStar X k)) (ConfStar (ReducedSusp J X) k),
      ∀ (t : J.I) (xs : (ConfStar X k).carrier),
        (σ.toFun (Quot.mk (SuspRel J (ConfStar X k)) (t, xs))).val =
          suspDiagRaw J X k (t, xs) :=
  ⟨glueMap J X k, fun _ _ => rfl⟩

private theorem confStarSpectrum_exists (J : IntervalData) (X : PointedType) (k : Nat) :
    ∃ S : PointedSpectrum J, ∀ n, S.level n = ConfStar (iterSusp J n X) k :=
  ⟨{
    level := fun n => ConfStar (iterSusp J n X) k
    glue := fun n => glueMap J (iterSusp J n X) k
  }, fun _ => rfl⟩

/-! ### Section 3: k = 1 Equivalences & Disjoint Basepoint Separation -/

private theorem confStar_one_iso (X : PointedType) : PointedIso (ConfStar X 1) X := by
  let f : PointedMap (ConfStar X 1) X := {
    toFun := fun xs => xs.val ⟨0, Nat.zero_lt_succ 0⟩
    map_pt := rfl
  }
  let g : PointedMap X (ConfStar X 1) := {
    toFun := fun x => ⟨fun _ => x, Or.inl (fun i j _ => Fin.ext (by omega))⟩
    map_pt := by
      apply Subtype.ext
      funext i
      rfl
  }
  refine ⟨f, g, ?_, ?_⟩
  · intro xs
    apply Subtype.ext
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hi]
  · intro x
    rfl

private theorem confStar_disjoint_one_iso (Y : Type) :
    PointedIso (ConfStar (withDisjointPt Y) 1) (withDisjointPt (ClassicalConf Y 1)) := by
  let f : PointedMap (ConfStar (withDisjointPt Y) 1) (withDisjointPt (ClassicalConf Y 1)) := {
    toFun := fun xs =>
      match xs.val ⟨0, Nat.zero_lt_succ 0⟩ with
      | none => none
      | some y => some ⟨fun _ => y, fun i j _ => Fin.ext (by omega)⟩
    map_pt := rfl
  }
  let g : PointedMap (withDisjointPt (ClassicalConf Y 1)) (ConfStar (withDisjointPt Y) 1) := {
    toFun := fun o =>
      match o with
      | none => (ConfStar (withDisjointPt Y) 1).pt
      | some ys => ⟨fun i => some (ys.val i), Or.inl (fun i j _ => Fin.ext (by omega))⟩
    map_pt := rfl
  }
  refine ⟨f, g, ?_, ?_⟩
  · intro xs
    dsimp only [f, g]
    cases h : xs.val ⟨0, Nat.zero_lt_succ 0⟩ with
    | none =>
      apply Subtype.ext
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hi, h]
      rfl
    | some y =>
      apply Subtype.ext
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hi, h]
  · intro o
    dsimp only [f, g]
    cases o with
    | none => rfl
    | some ys =>
      dsimp only
      apply congrArg some
      apply Subtype.ext
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hi]

private theorem disjoint_two_strict :
    (∃ x : (ConfStar (withDisjointPt Unit) 2).carrier,
      x ≠ (ConfStar (withDisjointPt Unit) 2).pt) ∧
    (ClassicalConf Unit 2 → False) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨fun i => if i.val = 0 then some () else none,
      Or.inl (fun i j hij => ?_)⟩, ?_⟩
    · apply Fin.ext
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      cases iv with
      | zero =>
        cases jv with
        | zero => rfl
        | succ _ => simp at hij
      | succ _ =>
        cases jv with
        | zero => simp at hij
        | succ _ => dsimp only; omega
    · intro heq
      have h0 := congrArg (fun z : (ConfStar (withDisjointPt Unit) 2).carrier =>
        z.val ⟨0, Nat.zero_lt_succ 1⟩) heq
      change some () = none at h0
      cases h0
  · intro ys
    have h01 := ys.property ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      (by rfl)
    have hval := congrArg Fin.val h01
    simp at hval

/-! ### Section 4: Non-Surjectivity of Gluing Map for k = 2 on S0 -/

private theorem non_surjective_k2_s0 :
    ∃ (σ : PointedMap (ReducedSusp I4 (ConfStar S0 2)) (ConfStar (ReducedSusp I4 S0) 2))
      (y : (ConfStar (ReducedSusp I4 S0) 2).carrier),
      (∀ t xs, (σ.toFun (Quot.mk (SuspRel I4 (ConfStar S0 2)) (t, xs))).val =
        suspDiagRaw I4 S0 2 (t, xs)) ∧
      (∀ z : (ReducedSusp I4 (ConfStar S0 2)).carrier, σ.toFun z ≠ y) := by
  let p1 : Fin 4 × Bool := (⟨1, by decide⟩, true)
  let p2 : Fin 4 × Bool := (⟨2, by decide⟩, true)
  have hp1_not_base : ¬ IsSuspBase I4 S0 p1 := by
    intro h
    cases h with
    | inl h =>
      have hv := congrArg Fin.val h
      simp [I4, p1] at hv
    | inr h =>
      cases h with
      | inl h =>
        have hv := congrArg Fin.val h
        simp [I4, p1] at hv
        omega
      | inr h =>
        simp [S0, p1] at h
  have hp2_not_base : ¬ IsSuspBase I4 S0 p2 := by
    intro h
    cases h with
    | inl h =>
      have hv := congrArg Fin.val h
      simp [I4, p2] at hv
    | inr h =>
      cases h with
      | inl h =>
        have hv := congrArg Fin.val h
        simp [I4, p2] at hv
        omega
      | inr h =>
        simp [S0, p2] at h
  let yRaw : Fin 2 → SuspCarrier I4 S0 := fun i =>
    if i.val = 0 then Quot.mk (SuspRel I4 S0) p1 else Quot.mk (SuspRel I4 S0) p2
  have hyTuple : IsConfStarTuple (ReducedSusp I4 S0) 2 yRaw := by
    refine Or.inl (fun i j hij => ?_)
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    have hij' : yRaw ⟨iv, hiv⟩ = yRaw ⟨jv, hjv⟩ := hij
    cases iv with
    | zero =>
      cases jv with
      | zero => rfl
      | succ jv' =>
        have hj0 : jv' = 0 := by omega
        subst hj0
        have hrel := quot_exact (suspRel_equiv I4 S0) hij'
        cases hrel with
        | inl heq =>
          have hv := congrArg (fun z : Fin 4 × Bool => z.1.val) heq
          simp [p1, p2] at hv
        | inr hb =>
          exact absurd hb.1 hp1_not_base
    | succ iv' =>
      have hi0 : iv' = 0 := by omega
      subst hi0
      cases jv with
      | zero =>
        have hrel := quot_exact (suspRel_equiv I4 S0) hij'
        cases hrel with
        | inl heq =>
          have hv := congrArg (fun z : Fin 4 × Bool => z.1.val) heq
          simp [p1, p2] at hv
        | inr hb =>
          exact absurd hb.2 hp1_not_base
      | succ jv' =>
        have hj0 : jv' = 0 := by omega
        subst hj0
        rfl
  let y : (ConfStar (ReducedSusp I4 S0) 2).carrier := ⟨yRaw, hyTuple⟩
  refine ⟨glueMap I4 S0 2, y, (fun _ _ => rfl), ?_⟩
  intro z hz
  induction z using Quot.ind with
  | _ p =>
    rcases p with ⟨t, xs⟩
    have h0 := congrArg (fun w : (ConfStar (ReducedSusp I4 S0) 2).carrier =>
      w.val ⟨0, Nat.zero_lt_succ 1⟩) hz
    have h1 := congrArg (fun w : (ConfStar (ReducedSusp I4 S0) 2).carrier =>
      w.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) hz
    change Quot.mk (SuspRel I4 S0) (t, xs.val ⟨0, Nat.zero_lt_succ 1⟩) =
      Quot.mk (SuspRel I4 S0) p1 at h0
    change Quot.mk (SuspRel I4 S0) (t, xs.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) =
      Quot.mk (SuspRel I4 S0) p2 at h1
    have r0 := quot_exact (suspRel_equiv I4 S0) h0
    have r1 := quot_exact (suspRel_equiv I4 S0) h1
    have ht1 : t.val = 1 := by
      cases r0 with
      | inl heq =>
        have hv := congrArg (fun w : Fin 4 × Bool => w.1.val) heq
        simp [p1] at hv
        exact hv
      | inr hb =>
        exact absurd hb.2 hp1_not_base
    have ht2 : t.val = 2 := by
      cases r1 with
      | inl heq =>
        have hv := congrArg (fun w : Fin 4 × Bool => w.1.val) heq
        simp [p2] at hv
        exact hv
      | inr hb =>
        exact absurd hb.2 hp2_not_base
    omega

/-! ### Section 5: Final Assembly -/

theorem main_proof : type_of% @OMA.S_mo_425664.main :=
  ⟨glueMap_spec, confStarSpectrum_exists, confStar_one_iso,
    confStar_disjoint_one_iso, disjoint_two_strict, non_surjective_k2_s0⟩

end OMA.P_mo_425664

theorem OMA.solution : type_of% @OMA.S_mo_425664.main :=
  OMA.P_mo_425664.main_proof
