import OMAStatements.S_mo_401067

namespace OMA.P_mo_401067

open OMA.S_mo_401067

/-! ### Abelian Group Lemmas -/

private lemma ab_add_zero {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.add x G.zero = x := by
  rw [hG.add_comm, hG.zero_add]

private lemma ab_neg_add {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.add (G.neg x) x = G.zero := by
  rw [hG.add_comm, hG.add_neg]

private lemma ab_add_left_cancel {G : RawAbGrp} (hG : IsAbGrp G) {a b c : G.car}
    (h : G.add a b = G.add a c) : b = c := by
  calc
    b = G.add G.zero b := (hG.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [ab_neg_add hG]
    _ = G.add (G.neg a) (G.add a b) := hG.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (hG.add_assoc _ _ _).symm
    _ = G.add G.zero c := by rw [ab_neg_add hG]
    _ = c := hG.zero_add c

private lemma ab_eq_neg_of_add_eq_zero {G : RawAbGrp} (hG : IsAbGrp G) {a b : G.car}
    (h : G.add a b = G.zero) : b = G.neg a := by
  apply ab_add_left_cancel hG (a := a)
  rw [h, hG.add_neg]

private lemma ab_neg_zero {G : RawAbGrp} (hG : IsAbGrp G) :
    G.neg G.zero = G.zero := by
  symm
  apply ab_eq_neg_of_add_eq_zero hG
  exact hG.zero_add G.zero

private lemma ab_neg_neg {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.neg (G.neg x) = x := by
  symm
  apply ab_eq_neg_of_add_eq_zero hG
  exact ab_neg_add hG x

private lemma ab_add_four {G : RawAbGrp} (hG : IsAbGrp G) (a b c d : G.car) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc
    G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := hG.add_assoc _ _ _
    _ = G.add a (G.add (G.add b c) d) := by rw [hG.add_assoc]
    _ = G.add a (G.add (G.add c b) d) := by rw [hG.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [hG.add_assoc]
    _ = G.add (G.add a c) (G.add b d) := (hG.add_assoc _ _ _).symm

private lemma ab_neg_add_distrib {G : RawAbGrp} (hG : IsAbGrp G) (x y : G.car) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply ab_eq_neg_of_add_eq_zero hG
  rw [ab_add_four hG, hG.add_neg, hG.add_neg, hG.zero_add]

private lemma ab_eq_of_add_neg_eq_zero {G : RawAbGrp} (hG : IsAbGrp G) {a b : G.car}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 : G.neg b = G.neg a := ab_eq_neg_of_add_eq_zero hG h
  calc
    a = G.neg (G.neg a) := (ab_neg_neg hG a).symm
    _ = G.neg (G.neg b) := by rw [h1]
    _ = b := ab_neg_neg hG b

private lemma hom_map_zero {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    {f : AbHom G H} (hf : IsAbHom f) : f.fn G.zero = H.zero := by
  have h1 : H.add (f.fn G.zero) (f.fn G.zero) = H.add (f.fn G.zero) H.zero := by
    rw [← hf G.zero G.zero, hG.zero_add, ab_add_zero hH]
  exact ab_add_left_cancel hH h1

private lemma hom_map_neg {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    {f : AbHom G H} (hf : IsAbHom f) (x : G.car) : f.fn (G.neg x) = H.neg (f.fn x) := by
  apply ab_eq_neg_of_add_eq_zero hH
  rw [← hf x (G.neg x), hG.add_neg, hom_map_zero hG hH hf]

/-! ### Koszul Sign Lemmas -/

private lemma signedApply_zero {G : RawAbGrp} (hG : IsAbGrp G) (p : Nat) :
    signedApply G p G.zero = G.zero := by
  unfold signedApply
  split
  · rfl
  · exact ab_neg_zero hG

private lemma signedApply_add {G : RawAbGrp} (hG : IsAbGrp G) (p : Nat) (x y : G.car) :
    signedApply G p (G.add x y) = G.add (signedApply G p x) (signedApply G p y) := by
  unfold signedApply
  split
  · rfl
  · exact ab_neg_add_distrib hG x y

private lemma signedApply_hom {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    {f : AbHom G H} (hf : IsAbHom f) (p : Nat) (x : G.car) :
    f.fn (signedApply G p x) = signedApply H p (f.fn x) := by
  unfold signedApply
  split
  · rfl
  · exact hom_map_neg hG hH hf x

private lemma mod_two_cases (p : Nat) : p % 2 = 0 ∨ p % 2 = 1 := by
  induction p with
  | zero => exact Or.inl rfl
  | succ p ih =>
    cases ih with
    | inl h =>
      right
      rw [Nat.add_mod, h]
    | inr h =>
      left
      rw [Nat.add_mod, h]

private lemma signedApply_succ {G : RawAbGrp} (hG : IsAbGrp G) (p : Nat) (x : G.car) :
    signedApply G (p + 1) x = G.neg (signedApply G p x) := by
  unfold signedApply
  cases mod_two_cases p with
  | inl hp =>
    have hp1 : (p + 1) % 2 = 1 := by rw [Nat.add_mod, hp]
    simp [hp, hp1]
  | inr hp =>
    have hp1 : (p + 1) % 2 = 0 := by rw [Nat.add_mod, hp]
    simp [hp, hp1, ab_neg_neg hG]

/-! ### Total Complex Construction and d_Tot^2 = 0 -/

private lemma totGrp_isAb (K : DoubleCpx) (n : Nat) : IsAbGrp (totGrp K n) where
  add_assoc x y z := by
    funext p q h
    exact (K.isAb p q).add_assoc _ _ _
  zero_add x := by
    funext p q h
    exact (K.isAb p q).zero_add _
  add_neg x := by
    funext p q h
    exact (K.isAb p q).add_neg _
  add_comm x y := by
    funext p q h
    exact (K.isAb p q).add_comm _ _

private lemma totDiff_isAbHom (K : DoubleCpx) (n : Nat) : IsAbHom (totDiff K n) := by
  intro x y
  funext p q h
  change totDiffFn K n ((totGrp K n).add x y) p q h =
    (K.obj p q).add (totDiffFn K n x p q h) (totDiffFn K n y p q h)
  unfold totDiffFn
  dsimp only
  cases p with
  | zero =>
    cases q with
    | zero => cases h
    | succ q' =>
      simp only [totGrp]
      rw [ab_add_four (K.isAb 0 (q' + 1)), (K.isAb 0 (q' + 1)).zero_add,
        (K.isAb 0 (q' + 1)).zero_add, (K.isAb 0 (q' + 1)).zero_add,
        K.dv_hom 0 q', signedApply_add (K.isAb 0 (q' + 1))]
  | succ p' =>
    cases q with
    | zero =>
      simp only [totGrp]
      rw [ab_add_four (K.isAb (p' + 1) 0), (K.isAb (p' + 1) 0).zero_add,
        ab_add_zero (K.isAb (p' + 1) 0), ab_add_zero (K.isAb (p' + 1) 0), K.dh_hom p' 0]
    | succ q' =>
      simp only [totGrp]
      rw [ab_add_four (K.isAb (p' + 1) (q' + 1)), K.dh_hom p' (q' + 1),
        K.dv_hom (p' + 1) q', signedApply_add (K.isAb (p' + 1) (q' + 1))]

private lemma totDiff_sq (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) :
    (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero := by
  funext p q h
  change totDiffFn K (n + 1) (totDiffFn K n x) p q h = (K.obj p q).zero
  cases p with
  | zero =>
    cases q with
    | zero => cases h
    | succ q' =>
      cases q' with
      | zero => cases h
      | succ q'' =>
        unfold totDiffFn
        dsimp only
        rw [(K.isAb 0 (q'' + 2)).zero_add, (K.isAb 0 (q'' + 1)).zero_add]
        simp only [signedApply, Nat.zero_mod, ↓reduceIte]
        exact K.dv_sq 0 q'' _
  | succ p' =>
    cases q with
    | zero =>
      cases p' with
      | zero => cases h
      | succ p'' =>
        unfold totDiffFn
        dsimp only
        rw [ab_add_zero (K.isAb (p'' + 2) 0), ab_add_zero (K.isAb (p'' + 1) 0)]
        exact K.dh_sq p'' 0 _
    | succ q' =>
      cases p' with
      | zero =>
        cases q' with
        | zero =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom 0 1, hom_map_zero (K.isAb 0 1) (K.isAb 1 1) (K.dh_hom 0 1),
            (K.isAb 1 1).zero_add, K.dv_hom 1 0, signedApply_add (K.isAb 1 1),
            hom_map_zero (K.isAb 1 0) (K.isAb 1 1) (K.dv_hom 1 0),
            signedApply_zero (K.isAb 1 1), ab_add_zero (K.isAb 1 1),
            signedApply_hom (K.isAb 0 1) (K.isAb 1 1) (K.dh_hom 0 1),
            K.comm 0 0, signedApply_succ (K.isAb 1 1)]
          exact (K.isAb 1 1).add_neg _
        | succ q'' =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom 0 (q'' + 2), hom_map_zero (K.isAb 0 (q'' + 2)) (K.isAb 1 (q'' + 2)) (K.dh_hom 0 (q'' + 2)),
            (K.isAb 1 (q'' + 2)).zero_add, K.dv_hom 1 (q'' + 1), signedApply_add (K.isAb 1 (q'' + 2)),
            signedApply_hom (K.isAb 1 (q'' + 1)) (K.isAb 1 (q'' + 2)) (K.dv_hom 1 (q'' + 1)),
            K.dv_sq 1 q'', signedApply_zero (K.isAb 1 (q'' + 2)), signedApply_zero (K.isAb 1 (q'' + 2)),
            ab_add_zero (K.isAb 1 (q'' + 2)),
            signedApply_hom (K.isAb 0 (q'' + 2)) (K.isAb 1 (q'' + 2)) (K.dh_hom 0 (q'' + 2)),
            K.comm 0 (q'' + 1), signedApply_succ (K.isAb 1 (q'' + 2))]
          exact (K.isAb 1 (q'' + 2)).add_neg _
      | succ p'' =>
        cases q' with
        | zero =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom (p'' + 1) 1, K.dh_sq p'' 1, (K.isAb (p'' + 2) 1).zero_add,
            K.dv_hom (p'' + 2) 0, signedApply_add (K.isAb (p'' + 2) 1),
            hom_map_zero (K.isAb (p'' + 2) 0) (K.isAb (p'' + 2) 1) (K.dv_hom (p'' + 2) 0),
            signedApply_zero (K.isAb (p'' + 2) 1), ab_add_zero (K.isAb (p'' + 2) 1),
            signedApply_hom (K.isAb (p'' + 1) 1) (K.isAb (p'' + 2) 1) (K.dh_hom (p'' + 1) 1),
            K.comm (p'' + 1) 0, signedApply_succ (K.isAb (p'' + 2) 1) (p'' + 1)]
          exact (K.isAb (p'' + 2) 1).add_neg _
        | succ q'' =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom (p'' + 1) (q'' + 2), K.dh_sq p'' (q'' + 2),
            (K.isAb (p'' + 2) (q'' + 2)).zero_add,
            K.dv_hom (p'' + 2) (q'' + 1), signedApply_add (K.isAb (p'' + 2) (q'' + 2)),
            signedApply_hom (K.isAb (p'' + 2) (q'' + 1)) (K.isAb (p'' + 2) (q'' + 2)) (K.dv_hom (p'' + 2) (q'' + 1)),
            K.dv_sq (p'' + 2) q'', signedApply_zero (K.isAb (p'' + 2) (q'' + 2)),
            signedApply_zero (K.isAb (p'' + 2) (q'' + 2)),
            ab_add_zero (K.isAb (p'' + 2) (q'' + 2)),
            signedApply_hom (K.isAb (p'' + 1) (q'' + 2)) (K.isAb (p'' + 2) (q'' + 2)) (K.dh_hom (p'' + 1) (q'' + 2)),
            K.comm (p'' + 1) (q'' + 1), signedApply_succ (K.isAb (p'' + 2) (q'' + 2)) (p'' + 1)]
          exact (K.isAb (p'' + 2) (q'' + 2)).add_neg _

/-! ### Induced Maps on Cohomology, Column-0 Projection, and d_1 -/

private lemma cochainMap_cocycle {A B : CochainCpx} (φ : CochainMap A B) (n : Nat)
    (c : Cocycle A n) : IsCocycle B n ((φ.f n).fn c.1) := by
  unfold IsCocycle
  rw [φ.comm n c.1, c.2]
  exact hom_map_zero (A.isAb (n + 1)) (B.isAb (n + 1)) (φ.f_hom (n + 1))

private def cochainMap_cohom {A B : CochainCpx} (φ : CochainMap A B) (n : Nat) :
    Cohom A n → Cohom B n :=
  Quot.lift
    (fun c : Cocycle A n => cohomClass B n ⟨(φ.f n).fn c.1, cochainMap_cocycle φ n c⟩)
    (by
      intro x y hrel
      cases hrel with
      | coboundary x y b hb =>
        apply Quot.sound
        refine CohomRel.coboundary _ _ ((φ.f _).fn b) ?_
        dsimp only
        rw [← hom_map_neg (A.isAb _) (B.isAb _) (φ.f_hom _),
          ← φ.f_hom _ x.1 ((A.obj _).neg y.1), hb, ← φ.comm])

private def col0ProjMap (K : DoubleCpx)
    (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero) :
    CochainMap (mkTotCpx K hAb hHom hSq) (colCpx K 0) where
  f n := ⟨projCol0Fn K n⟩
  f_hom _ _ _ := rfl
  comm n x := by
    change (K.dv 0 n).fn (x 0 n (Nat.zero_add n)) = totDiffFn K n x 0 (n + 1) (Nat.zero_add (n + 1))
    unfold totDiffFn
    dsimp only
    rw [(K.isAb 0 (n + 1)).zero_add]
    simp only [signedApply, Nat.zero_mod, ↓reduceIte]

private def dhCol0Map (K : DoubleCpx) : CochainMap (colCpx K 0) (colCpx K 1) where
  f n := K.dh 0 n
  f_hom n := K.dh_hom 0 n
  comm n x := (K.comm 0 n x).symm

private lemma d1_comp_eV_eq_zero (K : DoubleCpx)
    (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
    (n : Nat)
    (hz1 : IsCocycle (colCpx K 1) n ((K.obj 1 n).zero))
    (c : Cohom (mkTotCpx K hAb hHom hSq) n) :
    cochainMap_cohom (dhCol0Map K) n (cochainMap_cohom (col0ProjMap K hAb hHom hSq) n c) =
      cohomZero (colCpx K 1) n hz1 := by
  induction c using Quot.ind with
  | _ x =>
  change cohomClass (colCpx K 1) n ⟨(K.dh 0 n).fn (projCol0Fn K n x.1), _⟩ =
    cohomClass (colCpx K 1) n ⟨(K.obj 1 n).zero, hz1⟩
  cases n with
  | zero =>
    have hx : totDiffFn K 0 x.1 1 0 rfl = (K.obj 1 0).zero := congrFun (congrFun (congrFun x.2 1) 0) rfl
    unfold totDiffFn at hx
    dsimp only at hx
    rw [ab_add_zero (K.isAb 1 0)] at hx
    have hval : (K.dh 0 0).fn (projCol0Fn K 0 x.1) = (K.obj 1 0).zero := hx
    congr 1
    exact Subtype.ext hval
  | succ n' =>
    have hx : totDiffFn K (n' + 1) x.1 1 (n' + 1) (Nat.add_comm 1 (n' + 1)) =
        (K.obj 1 (n' + 1)).zero :=
      congrFun (congrFun (congrFun x.2 1) (n' + 1)) (Nat.add_comm 1 (n' + 1))
    unfold totDiffFn at hx
    dsimp only at hx
    simp only [signedApply, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] at hx
    have hval : (K.dh 0 (n' + 1)).fn (projCol0Fn K (n' + 1) x.1) =
        (K.dv 1 n').fn (x.1 1 n' (Nat.succ_inj.mp (Nat.add_comm 1 (n' + 1)))) :=
      ab_eq_of_add_neg_eq_zero (K.isAb 1 (n' + 1)) hx
    apply Quot.sound
    refine CohomRel.coboundary _ _ (x.1 1 n' (Nat.succ_inj.mp (Nat.add_comm 1 (n' + 1)))) ?_
    change (K.obj 1 (n' + 1)).add ((K.dh 0 (n' + 1)).fn (projCol0Fn K (n' + 1) x.1))
        ((K.obj 1 (n' + 1)).neg (K.obj 1 (n' + 1)).zero) =
      (K.dv 1 n').fn (x.1 1 n' (Nat.succ_inj.mp (Nat.add_comm 1 (n' + 1))))
    rw [ab_neg_zero (K.isAb 1 (n' + 1)), ab_add_zero (K.isAb 1 (n' + 1))]
    exact hval

/-! ### Horizontal Edge Cocycle Lift -/

private def horizEdgeElem (K : DoubleCpx) (p : Nat) (z : (K.obj p 0).car) :
    (totGrp K p).car :=
  fun p' q' h =>
    match q', h with
    | 0, h => Eq.rec (motive := fun r _ => (K.obj r 0).car) z (Eq.trans (Nat.add_zero p').symm h).symm
    | _ + 1, _ => (K.obj p' _).zero

private lemma horizEdgeElem_cocycle (K : DoubleCpx)
    (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
    (p : Nat) (z : (K.obj p 0).car)
    (hdv : (K.dv p 0).fn z = (K.obj p 1).zero)
    (hdh : (K.dh p 0).fn z = (K.obj (p + 1) 0).zero) :
    IsCocycle (mkTotCpx K hAb hHom hSq) p (horizEdgeElem K p z) := by
  funext r s hrs
  change totDiffFn K p (horizEdgeElem K p z) r s hrs = (K.obj r s).zero
  cases s with
  | zero =>
    cases r with
    | zero => cases hrs
    | succ r' =>
      have hr : r' = p := Nat.succ_inj.mp (Eq.trans (Nat.add_zero (r' + 1)).symm hrs)
      subst hr
      unfold totDiffFn horizEdgeElem
      dsimp only
      rw [ab_add_zero (K.isAb (r' + 1) 0)]
      exact hdh
  | succ s' =>
    cases s' with
    | zero =>
      have hr : r = p := Nat.succ_inj.mp hrs
      subst hr
      cases r with
      | zero =>
        unfold totDiffFn horizEdgeElem
        dsimp only
        rw [(K.isAb 0 1).zero_add, hdv, signedApply_zero (K.isAb 0 1)]
      | succ p' =>
        unfold totDiffFn horizEdgeElem
        dsimp only
        rw [hom_map_zero (K.isAb p' 1) (K.isAb (p' + 1) 1) (K.dh_hom p' 1),
          (K.isAb (p' + 1) 1).zero_add, hdv, signedApply_zero (K.isAb (p' + 1) 1)]
    | succ s'' =>
      cases r with
      | zero =>
        unfold totDiffFn horizEdgeElem
        dsimp only
        rw [(K.isAb 0 (s'' + 2)).zero_add,
          hom_map_zero (K.isAb 0 (s'' + 1)) (K.isAb 0 (s'' + 2)) (K.dv_hom 0 (s'' + 1)),
          signedApply_zero (K.isAb 0 (s'' + 2))]
      | succ p' =>
        unfold totDiffFn horizEdgeElem
        dsimp only
        rw [hom_map_zero (K.isAb p' (s'' + 2)) (K.isAb (p' + 1) (s'' + 2)) (K.dh_hom p' (s'' + 2)),
          (K.isAb (p' + 1) (s'' + 2)).zero_add,
          hom_map_zero (K.isAb (p' + 1) (s'' + 1)) (K.isAb (p' + 1) (s'' + 2)) (K.dv_hom (p' + 1) (s'' + 1)),
          signedApply_zero (K.isAb (p' + 1) (s'' + 2))]

/-! ### Part 1 Proof -/

private theorem prove_part1 : part1_total_complex_and_edge_morphisms := by
  intro K
  refine ⟨totGrp_isAb K, totDiff_isAbHom K, totDiff_sq K, ?_, ?_⟩
  · refine ⟨col0ProjMap K (totGrp_isAb K) (totDiff_isAbHom K) (totDiff_sq K),
      fun _ _ => rfl, ?_⟩
    intro n
    have hz1 : IsCocycle (colCpx K 1) n ((K.obj 1 n).zero) :=
      hom_map_zero (K.isAb 1 n) (K.isAb 1 (n + 1)) (K.dv_hom 1 n)
    refine ⟨cochainMap_cohom (col0ProjMap K (totGrp_isAb K) (totDiff_isAbHom K) (totDiff_sq K)) n,
      cochainMap_cohom (dhCol0Map K) n, hz1, ?_, ?_, ?_⟩
    · intro c
      exact ⟨cochainMap_cocycle (col0ProjMap K (totGrp_isAb K) (totDiff_isAbHom K) (totDiff_sq K)) n c, rfl⟩
    · intro z
      exact ⟨cochainMap_cocycle (dhCol0Map K) n z, rfl⟩
    · intro c
      exact d1_comp_eV_eq_zero K (totGrp_isAb K) (totDiff_isAbHom K) (totDiff_sq K) n hz1 c
  · intro p z hdv hdh
    refine ⟨⟨horizEdgeElem K p z,
      horizEdgeElem_cocycle K (totGrp_isAb K) (totDiff_isAbHom K) (totDiff_sq K) p z hdv hdh⟩,
      rfl, ?_⟩
    intro p' q' h hq
    cases q' with
    | zero => exact False.elim (hq rfl)
    | succ _ => rfl

/-! ### Part 2 Proof: Derived-Category Truncation & Naturality -/

private def totMapOfDoubleMap {K L : DoubleCpx} (φ : DoubleCpxMap K L)
    (hAbK : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHomK : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSqK : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
    (hAbL : ∀ n : Nat, IsAbGrp (totGrp L n))
    (hHomL : ∀ n : Nat, IsAbHom (totDiff L n))
    (hSqL : ∀ (n : Nat) (x : (totGrp L n).car),
      (totDiff L (n + 1)).fn ((totDiff L n).fn x) = (totGrp L (n + 2)).zero) :
    CochainMap (mkTotCpx K hAbK hHomK hSqK) (mkTotCpx L hAbL hHomL hSqL) where
  f n := ⟨fun x p q h => (φ.f p q).fn (x p q h)⟩
  f_hom n x y := by
    funext p q h
    exact φ.f_hom p q _ _
  comm n x := by
    funext p q h
    change totDiffFn L n (fun p' q' h' => (φ.f p' q').fn (x p' q' h')) p q h =
      (φ.f p q).fn (totDiffFn K n x p q h)
    cases p with
    | zero =>
      cases q with
      | zero => cases h
      | succ q' =>
        unfold totDiffFn
        dsimp only
        rw [φ.f_hom 0 (q' + 1), hom_map_zero (K.isAb 0 (q' + 1)) (L.isAb 0 (q' + 1)) (φ.f_hom 0 (q' + 1)),
          φ.comm_v 0 q', signedApply_hom (K.isAb 0 (q' + 1)) (L.isAb 0 (q' + 1)) (φ.f_hom 0 (q' + 1))]
    | succ p' =>
      cases q with
      | zero =>
        unfold totDiffFn
        dsimp only
        rw [φ.f_hom (p' + 1) 0, hom_map_zero (K.isAb (p' + 1) 0) (L.isAb (p' + 1) 0) (φ.f_hom (p' + 1) 0),
          φ.comm_h p' 0]
      | succ q' =>
        unfold totDiffFn
        dsimp only
        rw [φ.f_hom (p' + 1) (q' + 1), φ.comm_h p' (q' + 1), φ.comm_v (p' + 1) q',
          signedApply_hom (K.isAb (p' + 1) (q' + 1)) (L.isAb (p' + 1) (q' + 1)) (φ.f_hom (p' + 1) (q' + 1))]

private def col0MapOfDoubleMap {K L : DoubleCpx} (φ : DoubleCpxMap K L) :
    CochainMap (colCpx K 0) (colCpx L 0) where
  f q := φ.f 0 q
  f_hom q := φ.f_hom 0 q
  comm q y := φ.comm_v 0 q y

private theorem prove_part2 : part2_derived_truncation_identification := by
  constructor
  · intro A I F hAb hHom hSq
    constructor
    · intro x
      refine ⟨fun p q h =>
        match p, q, h with
        | 0, 0, _ => (I.aug 0).fn x
        | 0, _ + 1, h => False.elim (Nat.noConfusion h)
        | _ + 1, _ , h => False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add _ _).symm h)), rfl, rfl⟩
    · exact ⟨col0ProjMap (applyFunctorDouble F I.res) hAb hHom hSq, fun _ _ => rfl⟩
  · intro K L φ hAbK hHomK hSqK hAbL hHomL hSqL
    exact ⟨totMapOfDoubleMap φ hAbK hHomK hSqK hAbL hHomL hSqL,
      col0MapOfDoubleMap φ, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Part 3 Proof: Concrete Non-Degenerate Witnesses over Int -/

private lemma zeroIsAb : IsAbGrp zeroAbGrp where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl

private lemma intIsAb : IsAbGrp intAbGrp where
  add_assoc x y z := Int.add_assoc x y z
  zero_add x := Int.zero_add x
  add_neg x := Int.add_right_neg x
  add_comm x y := Int.add_comm x y

private def witnessObjA (p q : Nat) : RawAbGrp :=
  match p, q with
  | 0, 1 => intAbGrp
  | _, _ => zeroAbGrp

private def witnessA : DoubleCpx where
  obj := witnessObjA
  isAb p q := match p, q with
    | 0, 1 => intIsAb
    | 0, 0 => zeroIsAb
    | 0, _ + 2 => zeroIsAb
    | _ + 1, _ => zeroIsAb
  dh p q := ⟨fun _ => (witnessObjA (p + 1) q).zero⟩
  dv p q := ⟨fun _ => (witnessObjA p (q + 1)).zero⟩
  dh_hom p q _ _ := by
    cases p <;> cases q <;> rfl
  dv_hom p q _ _ := by
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ _ => rfl
    | succ _ => rfl
  dh_sq _ _ _ := rfl
  dv_sq _ _ _ := rfl
  comm _ _ _ := rfl

private def witnessObjB (p q : Nat) : RawAbGrp :=
  match p, q with
  | 0, 1 => intAbGrp
  | 1, 1 => intAbGrp
  | _, _ => zeroAbGrp

private def witnessB : DoubleCpx where
  obj := witnessObjB
  isAb p q := match p, q with
    | 0, 1 => intIsAb
    | 1, 1 => intIsAb
    | 0, 0 => zeroIsAb
    | 0, _ + 2 => zeroIsAb
    | 1, 0 => zeroIsAb
    | 1, _ + 2 => zeroIsAb
    | _ + 2, _ => zeroIsAb
  dh p q := match p, q with
    | 0, 1 => abId intAbGrp
    | p, q => ⟨fun _ => (witnessObjB (p + 1) q).zero⟩
  dv p q := ⟨fun _ => (witnessObjB p (q + 1)).zero⟩
  dh_hom p q _ _ := by
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q' =>
        cases q' <;> rfl
    | succ p' =>
      cases p' <;> cases q <;> rfl
  dv_hom p q _ _ := by
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ _ => rfl
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => rfl
        | succ _ => rfl
      | succ _ => rfl
  dh_sq p q _ := by
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q' =>
        cases q' <;> rfl
    | succ p' =>
      cases p' <;> cases q <;> rfl
  dv_sq p q _ := by
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ _ => rfl
    | succ p' =>
      cases p' <;> cases q <;> rfl
  comm p q _ := by
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q' =>
        cases q' <;> rfl
    | succ p' =>
      cases p' <;> cases q <;> rfl

private def cohomValCol0A : Cohom (colCpx witnessA 0) 1 → Int :=
  Quot.lift (fun c : Cocycle (colCpx witnessA 0) 1 => c.1)
    (by
      intro x y hrel
      cases hrel with
      | coboundary x y b hb =>
        have h1 : Int.add x.1 (Int.neg y.1) = 0 := hb
        exact ab_eq_of_add_neg_eq_zero intIsAb h1)

private def cohomValCol0B : Cohom (colCpx witnessB 0) 1 → Int :=
  Quot.lift (fun c : Cocycle (colCpx witnessB 0) 1 => c.1)
    (by
      intro x y hrel
      cases hrel with
      | coboundary x y b hb =>
        have h1 : Int.add x.1 (Int.neg y.1) = 0 := hb
        exact ab_eq_of_add_neg_eq_zero intIsAb h1)

private def cohomValCol1B : Cohom (colCpx witnessB 1) 1 → Int :=
  Quot.lift (fun c : Cocycle (colCpx witnessB 1) 1 => c.1)
    (by
      intro x y hrel
      cases hrel with
      | coboundary x y b hb =>
        have h1 : Int.add x.1 (Int.neg y.1) = 0 := hb
        exact ab_eq_of_add_neg_eq_zero intIsAb h1)

private theorem prove_part3 : part3_concrete_witnesses := by
  constructor
  · -- (3A) Nonzero vertical edge morphism e_V^1 on witnessA
    let hAb := totGrp_isAb witnessA
    let hHom := totDiff_isAbHom witnessA
    let hSq := totDiff_sq witnessA
    let totA := mkTotCpx witnessA hAb hHom hSq
    let pi0A := col0ProjMap witnessA hAb hHom hSq
    let eV1 := cochainMap_cohom pi0A 1
    have hz0 : IsCocycle (colCpx witnessA 0) 1 ((witnessA.obj 0 1).zero) := rfl
    refine ⟨witnessA, hAb, hHom, hSq, eV1, hz0, ?_, ?_⟩
    · intro c
      exact ⟨cochainMap_cocycle pi0A 1 c, rfl⟩
    · let x1 : (totGrp witnessA 1).car := fun p q h =>
        match p, q, h with
        | 0, 1, _ => (1 : Int)
        | 1, 0, _ => PUnit.unit
        | 0, 0, h => False.elim (Nat.noConfusion h)
        | 0, _ + 2, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.zero_add _).symm h)))
        | 1, _ + 1, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 _).symm h)))
        | n + 2, q, h => False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add n q).symm (Nat.succ_inj.mp (Eq.trans (Nat.succ_add (n + 1) q).symm h))))
      have hx1 : IsCocycle totA 1 x1 := by
        funext p q h
        change totDiffFn witnessA 1 x1 p q h = (witnessA.obj p q).zero
        cases p with
        | zero =>
          cases q with
          | zero => cases h
          | succ q' =>
            cases q' with
            | zero => cases h
            | succ _ => rfl
        | succ p' =>
          cases p' with
          | zero =>
            cases q with
            | zero => cases h
            | succ q' =>
              cases q' with
              | zero => rfl
              | succ q'' =>
                have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
                exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
          | succ p'' =>
            cases q with
            | zero => rfl
            | succ q' =>
              have h1 : (p'' + 1) + (q' + 1) = 1 :=
                Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 1) (q' + 1)).symm h)
              exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add p'' (q' + 1)).symm h1)))
      refine ⟨cohomClass totA 1 ⟨x1, hx1⟩, ?_⟩
      intro heq
      have hval : cohomValCol0A (eV1 (cohomClass totA 1 ⟨x1, hx1⟩)) =
          cohomValCol0A (cohomZero (colCpx witnessA 0) 1 hz0) :=
        congrArg cohomValCol0A heq
      change (1 : Int) = (0 : Int) at hval
      exact absurd hval (by decide)
  · -- (3B) Strict obstruction E_2^{0,1} ⊂ E_1^{0,1} on witnessB
    let hAb := totGrp_isAb witnessB
    let hHom := totDiff_isAbHom witnessB
    let hSq := totDiff_sq witnessB
    let totB := mkTotCpx witnessB hAb hHom hSq
    let pi0B := col0ProjMap witnessB hAb hHom hSq
    let eV1 := cochainMap_cohom pi0B 1
    have hz0 : IsCocycle (colCpx witnessB 0) 1 ((witnessB.obj 0 1).zero) := rfl
    have hz1 : IsCocycle (colCpx witnessB 1) 1 ((witnessB.obj 1 1).zero) := rfl
    refine ⟨witnessB, hAb, hHom, hSq, eV1, hz0, ?_, ?_⟩
    · intro c
      exact ⟨cochainMap_cocycle pi0B 1 c, rfl⟩
    · let z1 : Cohom (colCpx witnessB 0) 1 :=
        cohomClass (colCpx witnessB 0) 1 ⟨(1 : Int), rfl⟩
      refine ⟨z1, ?_, ?_⟩
      · intro heq
        have hval := congrArg cohomValCol0B heq
        change (1 : Int) = (0 : Int) at hval
        exact absurd hval (by decide)
      · intro c heq
        have hd1 : cochainMap_cohom (dhCol0Map witnessB) 1 (eV1 c) =
            cohomZero (colCpx witnessB 1) 1 hz1 :=
          d1_comp_eV_eq_zero witnessB hAb hHom hSq 1 hz1 c
        rw [heq] at hd1
        have hval := congrArg cohomValCol1B hd1
        change (1 : Int) = (0 : Int) at hval
        exact absurd hval (by decide)

end OMA.P_mo_401067

theorem OMA.solution : type_of% @OMA.S_mo_401067.main :=
  ⟨OMA.P_mo_401067.prove_part1, OMA.P_mo_401067.prove_part2, OMA.P_mo_401067.prove_part3⟩
