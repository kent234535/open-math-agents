import OMAStatements.S_mo_437628

/-!
# Proof of Base Change for Relative THH and BMS2 Prop 11.10 (MathOverflow 437628)

Constructive (zero `Classical.choice`, axioms `[propext, Quot.sound]`) proof of
all four pillars of `OMA.S_mo_437628.main`:
1. Base change `T(B/A) ⊗_A A' ≅ T((B ⊗_A A') / A')` via pushout pasting.
2. Transitivity `T(E/A) ⊗_{T(B/A)} B ≅ T(E/B)` via pushout pasting.
3. Exact BMS2 Prop 11.10 calculation `π_* THH(O_K / S[z]; ℤ_p) ≅ O_K[u]` from
   Bockstein exactness, Bökstedt's theorem, and `π`-adic separatedness/completeness.
4. Concrete non-collapsing (`Ab` with `T(M) = M ⊕ M`, `T(ℤ/0) ≅ ℤ ⊕ ℤ ≇ ℤ`) and
   non-vacuity (`ℤ[[π]]` and `ℤ[[π]][u]`) witnesses.
-/

namespace OMA.S_mo_437628

/-! ## Section 1: Pillars 1 & 2 — Base Change & Transitivity of Relative THH -/

private def relTHH_baseChange {C : PushoutCat} (T : AugmentedPushoutFunctor C)
    {A B A' : C.Obj} (u : C.Hom A B) (f : C.Hom A A') :
    let P := C.pushout u f
    CatIso (C := C.toCat)
      (C.pushout (relTHHUnit T u) f).pt
      (relTHH T P.inr) := by
  intro P
  let R := relTHHPushout T u
  let Q := C.pushout (relTHHUnit T u) f
  let S := relTHHPushout T P.inr
  let TP := C.pushout (T.map u) (T.map f)
  let isoTP := T.preservesPushout u f
  have h_inv_inl : C.comp isoTP.inv (T.map P.inl) = TP.inl := by
    rw [← T.preservesPushout_inl u f, ← C.comp_assoc, isoTP.inv_hom, C.id_comp]
  have h_inv_inr : C.comp isoTP.inv (T.map P.inr) = TP.inr := by
    rw [← T.preservesPushout_inr u f, ← C.comp_assoc, isoTP.inv_hom, C.id_comp]
  -- Forward map `Q.pt → S.pt`
  have hg1_compat :
      C.comp (C.comp S.inl (T.map P.inl)) (T.map u) =
      C.comp (C.comp S.inr f) (T.aug A) := by
    rw [C.comp_assoc, ← T.map_comp, P.comm, T.map_comp, ← C.comp_assoc, S.comm,
      C.comp_assoc, T.aug_nat f, ← C.comp_assoc]
  let g1 : C.Hom R.pt S.pt := R.desc (C.comp S.inl (T.map P.inl)) (C.comp S.inr f) hg1_compat
  have hfwd_compat : C.comp g1 (relTHHUnit T u) = C.comp S.inr f :=
    R.desc_inr (C.comp S.inl (T.map P.inl)) (C.comp S.inr f) hg1_compat
  let fwd : C.Hom Q.pt S.pt := Q.desc g1 S.inr hfwd_compat
  -- Backward map `S.pt → Q.pt`
  have hg2'_compat :
      C.comp (C.comp Q.inl R.inl) (T.map u) =
      C.comp (C.comp Q.inr (T.aug A')) (T.map f) := by
    rw [C.comp_assoc, R.comm, ← C.comp_assoc]
    change C.comp (C.comp Q.inl (relTHHUnit T u)) (T.aug A) = _
    rw [Q.comm, C.comp_assoc, ← T.aug_nat f, ← C.comp_assoc]
  let g2' : C.Hom TP.pt Q.pt := TP.desc (C.comp Q.inl R.inl) (C.comp Q.inr (T.aug A')) hg2'_compat
  let g2 : C.Hom (T.obj P.pt) Q.pt := C.comp g2' isoTP.inv
  have hbwd_compat : C.comp g2 (T.map P.inr) = C.comp Q.inr (T.aug A') := by
    change C.comp (C.comp g2' isoTP.inv) (T.map P.inr) = _
    rw [C.comp_assoc, h_inv_inr]
    exact TP.desc_inr (C.comp Q.inl R.inl) (C.comp Q.inr (T.aug A')) hg2'_compat
  let bwd : C.Hom S.pt Q.pt := S.desc g2 Q.inr hbwd_compat
  refine
    { hom := fwd
      inv := bwd
      inv_hom := ?_
      hom_inv := ?_ }
  · apply Q.desc_uniq
    · rw [C.comp_assoc, Q.desc_inl, C.id_comp]
      apply R.desc_uniq
      · rw [C.comp_assoc, R.desc_inl, ← C.comp_assoc, S.desc_inl]
        change C.comp (C.comp g2' isoTP.inv) (T.map P.inl) = C.comp Q.inl R.inl
        rw [C.comp_assoc, h_inv_inl]
        exact TP.desc_inl (C.comp Q.inl R.inl) (C.comp Q.inr (T.aug A')) hg2'_compat
      · rw [C.comp_assoc, R.desc_inr, ← C.comp_assoc, S.desc_inr]
        exact Q.comm.symm
    · rw [C.comp_assoc, Q.desc_inr, S.desc_inr, C.id_comp]
  · apply S.desc_uniq
    · rw [C.comp_assoc, S.desc_inl, C.id_comp]
      have hTP : C.comp (C.comp fwd g2') (C.id TP.pt) = C.comp S.inl isoTP.hom := by
        rw [C.comp_id]
        apply TP.desc_uniq
        · rw [C.comp_assoc, TP.desc_inl, ← C.comp_assoc, Q.desc_inl, R.desc_inl,
            C.comp_assoc, T.preservesPushout_inl u f]
        · rw [C.comp_assoc, TP.desc_inr, ← C.comp_assoc, Q.desc_inr,
            C.comp_assoc, T.preservesPushout_inr u f, S.comm]
      rw [C.comp_id] at hTP
      calc C.comp fwd (C.comp g2' isoTP.inv)
          = C.comp (C.comp fwd g2') isoTP.inv := (C.comp_assoc fwd g2' isoTP.inv).symm
        _ = C.comp (C.comp S.inl isoTP.hom) isoTP.inv := by rw [hTP]
        _ = C.comp S.inl (C.comp isoTP.hom isoTP.inv) := C.comp_assoc S.inl isoTP.hom isoTP.inv
        _ = C.comp S.inl (C.id (T.obj P.pt)) := by rw [isoTP.hom_inv]
        _ = S.inl := C.comp_id S.inl
    · rw [C.comp_assoc, S.desc_inr, Q.desc_inr, C.id_comp]

private def relTHH_transitivity {C : PushoutCat} (T : AugmentedPushoutFunctor C)
    {A B E : C.Obj} (u : C.Hom A B) (v : C.Hom B E) :
    CatIso (C := C.toCat)
      (C.pushout (relTHHMap T u v) (relTHHAug T u)).pt
      (relTHH T v) := by
  let R1 := relTHHPushout T u
  let R2 := relTHHPushout T (C.comp v u)
  let R3 := relTHHPushout T v
  let Q := C.pushout (relTHHMap T u v) (relTHHAug T u)
  -- Forward map `Q.pt → R3.pt`
  have hg1_compat :
      C.comp R3.inl (T.map (C.comp v u)) = C.comp (C.comp R3.inr u) (T.aug A) := by
    rw [T.map_comp, ← C.comp_assoc, R3.comm, C.comp_assoc, T.aug_nat u, ← C.comp_assoc]
  let g1 : C.Hom R2.pt R3.pt := R2.desc R3.inl (C.comp R3.inr u) hg1_compat
  have hfwd_compat : C.comp g1 (relTHHMap T u v) = C.comp R3.inr (relTHHAug T u) := by
    apply R1.desc_uniq
    · rw [C.comp_assoc]
      change C.comp g1 (C.comp (relTHHMap T u v) R1.inl) = _
      unfold relTHHMap
      rw [R1.desc_inl, ← C.comp_assoc, R2.desc_inl, R3.comm, C.comp_assoc]
      unfold relTHHAug
      rw [R1.desc_inl]
    · rw [C.comp_assoc]
      unfold relTHHMap relTHHAug
      rw [R1.desc_inr, R2.desc_inr, C.comp_assoc, R1.desc_inr]
  let fwd : C.Hom Q.pt R3.pt := Q.desc g1 R3.inr hfwd_compat
  -- Backward map `R3.pt → Q.pt`
  have hbwd_compat : C.comp (C.comp Q.inl R2.inl) (T.map v) = C.comp Q.inr (T.aug B) := by
    have h1 : C.comp R2.inl (T.map v) = C.comp (relTHHMap T u v) R1.inl := by
      unfold relTHHMap
      exact (R1.desc_inl _ _ _).symm
    have h2 : C.comp (relTHHAug T u) R1.inl = T.aug B := by
      unfold relTHHAug
      exact R1.desc_inl _ _ _
    rw [C.comp_assoc, h1, ← C.comp_assoc, Q.comm, C.comp_assoc, h2]
  let bwd : C.Hom R3.pt Q.pt := R3.desc (C.comp Q.inl R2.inl) Q.inr hbwd_compat
  refine
    { hom := fwd
      inv := bwd
      inv_hom := ?_
      hom_inv := ?_ }
  · apply Q.desc_uniq
    · rw [C.comp_assoc, Q.desc_inl, C.id_comp]
      apply R2.desc_uniq
      · rw [C.comp_assoc, R2.desc_inl, R3.desc_inl]
      · rw [C.comp_assoc, R2.desc_inr, ← C.comp_assoc, R3.desc_inr]
        have h1 : C.comp (relTHHMap T u v) R1.inr = R2.inr := by
          unfold relTHHMap
          exact R1.desc_inr _ _ _
        have h2 : C.comp (relTHHAug T u) R1.inr = u := by
          unfold relTHHAug
          exact R1.desc_inr _ _ _
        calc C.comp Q.inr u
            = C.comp Q.inr (C.comp (relTHHAug T u) R1.inr) := by rw [h2]
          _ = C.comp (C.comp Q.inr (relTHHAug T u)) R1.inr := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp Q.inl (relTHHMap T u v)) R1.inr := by rw [← Q.comm]
          _ = C.comp Q.inl (C.comp (relTHHMap T u v) R1.inr) := C.comp_assoc _ _ _
          _ = C.comp Q.inl R2.inr := by rw [h1]
    · rw [C.comp_assoc, Q.desc_inr, R3.desc_inr, C.id_comp]
  · apply R3.desc_uniq
    · rw [C.comp_assoc, R3.desc_inl, ← C.comp_assoc, Q.desc_inl, R2.desc_inl, C.id_comp]
    · rw [C.comp_assoc, R3.desc_inr, Q.desc_inr, C.id_comp]

/-! ## Section 2: Pillar 3 — BMS2 Prop 11.10 Calculation -/

private theorem r_add_zero (R : CommRingData) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (R : CommRingData) (a : R.carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel (R : CommRingData) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h' := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h'
  exact h'

private theorem r_mul_zero (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply r_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, r_add_zero]

private theorem r_zero_mul (R : CommRingData) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_right_distrib (R : CommRingData) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_sub_eq_zero (R : CommRingData) {a b : R.carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h' := congrArg (fun z => R.add z b) h
  rw [R.add_assoc, r_neg_add, r_add_zero, R.zero_add] at h'
  exact h'

private theorem m_add_zero {R : CommRingData} (M : GradedAlg R) {d : Nat} (x : M.deg d) :
    M.add x (M.zero d) = x := by
  rw [M.add_comm, M.zero_add]

private theorem m_neg_add {R : CommRingData} (M : GradedAlg R) {d : Nat} (x : M.deg d) :
    M.add (M.neg x) x = M.zero d := by
  rw [M.add_comm, M.add_neg]

private theorem m_add_left_cancel {R : CommRingData} (M : GradedAlg R) {d : Nat}
    {x y z : M.deg d} (h : M.add x y = M.add x z) : y = z := by
  have h' := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, m_neg_add, M.zero_add, M.zero_add] at h'
  exact h'

private theorem m_neg_eq_of_add_zero {R : CommRingData} (M : GradedAlg R) {d : Nat}
    {x y : M.deg d} (h : M.add x y = M.zero d) : y = M.neg x := by
  apply m_add_left_cancel M (x := x)
  rw [h, M.add_neg]

private theorem m_sub_eq_zero {R : CommRingData} (M : GradedAlg R) {d : Nat}
    {x y : M.deg d} (h : M.add x (M.neg y) = M.zero d) : x = y := by
  have h' := congrArg (fun z => M.add z y) h
  rw [M.add_assoc, m_neg_add, m_add_zero, M.zero_add] at h'
  exact h'

private theorem m_zero_smul {R : CommRingData} (M : GradedAlg R) {d : Nat} (x : M.deg d) :
    M.smul R.zero x = M.zero d := by
  apply m_add_left_cancel M (x := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, m_add_zero]

private theorem m_smul_zero {R : CommRingData} (M : GradedAlg R) {d : Nat} (r : R.carrier) :
    M.smul r (M.zero d) = M.zero d := by
  apply m_add_left_cancel M (x := M.smul r (M.zero d))
  rw [← M.smul_add, M.zero_add, m_add_zero]

private theorem m_neg_smul {R : CommRingData} (M : GradedAlg R) {d : Nat}
    (r : R.carrier) (x : M.deg d) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply m_neg_eq_of_add_zero M
  rw [← M.add_smul, R.add_neg, m_zero_smul]

private theorem m_smul_neg {R : CommRingData} (M : GradedAlg R) {d : Nat}
    (r : R.carrier) (x : M.deg d) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply m_neg_eq_of_add_zero M
  rw [← M.smul_add, M.add_neg, m_smul_zero]

private theorem bockstein_q_neg {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) {d : Nat} (x : M.deg d) :
    B.q d (M.neg x) = B.K.neg (B.q d x) := by
  apply m_neg_eq_of_add_zero B.K
  rw [← B.q_add, M.add_neg, B.q_zero]

private theorem bockstein_q_powDeg2 {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (uLift : M.deg 2) (hu : B.q 2 uLift = B.u) :
    ∀ n : Nat, B.q (2 * n) (powDeg2 M uLift n) = powDeg2 B.K B.u n
  | 0 => B.q_one
  | n + 1 => by
      change B.q (2 * n + 2) (M.mul (powDeg2 M uLift n) uLift) =
        B.K.mul (powDeg2 B.K B.u n) B.u
      rw [B.q_mul, bockstein_q_powDeg2 B uLift hu n, hu]

private theorem bms_odd_vanish {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (hModSep : IsPiSeparatedMod M pi) (n : Nat) :
    ∀ x : M.deg (2 * n + 1), x = M.zero (2 * n + 1) := by
  have hsurj : ∀ z : M.deg (2 * n + 1), ∃ w : M.deg (2 * n + 1), z = M.smul pi w := by
    intro z
    exact (B.exact_q_pi (2 * n + 1) z).mp (B.K_odd_zero n (B.q (2 * n + 1) z))
  intro x
  apply hModSep (2 * n + 1) x
  intro m
  induction m with
  | zero =>
      exact ⟨x, (M.one_smul x).symm⟩
  | succ k ih =>
      rcases ih with ⟨y, hy⟩
      rcases hsurj y with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      change x = M.smul (R.mul pi (ringPow R pi k)) w
      rw [hy, hw, ← M.mul_smul, R.mul_comm (ringPow R pi k) pi]

private theorem bms_even_pi_inj {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (n : Nat) :
    ∀ x y : M.deg (2 * n), M.smul pi x = M.smul pi y → x = y := by
  intro x y hxy
  have h0 : M.smul pi (M.add x (M.neg y)) = M.zero (2 * n) := by
    rw [M.smul_add, m_smul_neg, hxy, M.add_neg]
  rcases (B.exact_pi_bdry (2 * n) (M.add x (M.neg y))).mp h0 with ⟨z, hz⟩
  have hz0 : z = B.K.zero (2 * n + 1) := B.K_odd_zero n z
  rw [hz0, B.bdry_zero] at hz
  exact m_sub_eq_zero M hz.symm

private theorem bms_even_pi_pow_inj {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (n : Nat) :
    ∀ (m : Nat) (x : M.deg (2 * n)),
      M.smul (ringPow R pi m) x = M.zero (2 * n) → x = M.zero (2 * n)
  | 0, x, h => by
      change M.smul R.one x = M.zero (2 * n) at h
      rw [M.one_smul] at h
      exact h
  | m + 1, x, h => by
      change M.smul (R.mul pi (ringPow R pi m)) x = M.zero (2 * n) at h
      rw [M.mul_smul] at h
      have h1 : M.smul (ringPow R pi m) x = M.zero (2 * n) := by
        apply bms_even_pi_inj B n
        rw [h, m_smul_zero]
      exact bms_even_pi_pow_inj B n m x h1

private theorem bms_even_q_surj {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (hModSep : IsPiSeparatedMod M pi) :
    ∀ (n : Nat) (y : B.K.deg (2 * n)), ∃ x : M.deg (2 * n), B.q (2 * n) x = y
  | 0, y => B.q0_surj y
  | n + 1, y => by
      have hbdry : B.bdry (2 * n + 1) y = M.zero (2 * n + 1) :=
        bms_odd_vanish B hModSep n (B.bdry (2 * n + 1) y)
      exact (B.exact_bdry_q (2 * n + 1) y).mp hbdry

private theorem bms_poly_inj {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (hRingSep : IsPiSeparatedRing R pi)
    (uLift : M.deg 2) (hu : B.q 2 uLift = B.u) (n : Nat) :
    ∀ r s : R.carrier,
      M.smul r (powDeg2 M uLift n) = M.smul s (powDeg2 M uLift n) → r = s := by
  intro r s hrs
  have hdiff : M.smul (R.add r (R.neg s)) (powDeg2 M uLift n) = M.zero (2 * n) := by
    rw [M.add_smul, m_neg_smul, hrs, M.add_neg]
  apply r_sub_eq_zero R
  apply hRingSep (R.add r (R.neg s))
  intro m
  induction m with
  | zero =>
      exact ⟨R.add r (R.neg s), (R.one_mul _).symm⟩
  | succ k ih =>
      rcases ih with ⟨t, ht⟩
      have ht0 : M.smul (ringPow R pi k) (M.smul t (powDeg2 M uLift n)) = M.zero (2 * n) := by
        rw [← M.mul_smul, ← ht]
        exact hdiff
      have htu0 : M.smul t (powDeg2 M uLift n) = M.zero (2 * n) :=
        bms_even_pi_pow_inj B n k _ ht0
      have hqt : B.K.smul t (powDeg2 B.K B.u n) = B.K.zero (2 * n) := by
        rw [← bockstein_q_powDeg2 B uLift hu n, ← B.q_smul, htu0, B.q_zero]
      rcases B.K_even_free n t hqt with ⟨t', ht'⟩
      refine ⟨t', ?_⟩
      change R.add r (R.neg s) = R.mul (R.mul pi (ringPow R pi k)) t'
      rw [ht, ht', ← R.mul_assoc, R.mul_comm (ringPow R pi k) pi]

private theorem bms_poly_dense {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (uLift : M.deg 2) (hu : B.q 2 uLift = B.u)
    (n : Nat) (x : M.deg (2 * n)) :
    ∀ m : Nat, ∃ r : R.carrier, ∃ y : M.deg (2 * n),
      x = M.add (M.smul r (powDeg2 M uLift n)) (M.smul (ringPow R pi m) y)
  | 0 => ⟨R.zero, x, by
      change x = M.add (M.smul R.zero (powDeg2 M uLift n)) (M.smul R.one x)
      rw [m_zero_smul, M.zero_add, M.one_smul]⟩
  | m + 1 => by
      rcases bms_poly_dense B uLift hu n x m with ⟨r, y, hxy⟩
      rcases B.K_even_gen n (B.q (2 * n) y) with ⟨c, hc⟩
      have hq0 : B.q (2 * n) (M.add y (M.neg (M.smul c (powDeg2 M uLift n)))) =
          B.K.zero (2 * n) := by
        rw [B.q_add, bockstein_q_neg, B.q_smul, bockstein_q_powDeg2 B uLift hu n, hc, B.K.add_neg]
      rcases (B.exact_q_pi (2 * n) _).mp hq0 with ⟨y', hy'⟩
      have hy : y = M.add (M.smul c (powDeg2 M uLift n)) (M.smul pi y') := by
        have h1 := congrArg (fun z => M.add z (M.smul c (powDeg2 M uLift n))) hy'
        rw [M.add_assoc, m_neg_add, m_add_zero, M.add_comm (M.smul pi y')] at h1
        exact h1
      refine ⟨R.add r (R.mul (ringPow R pi m) c), y', ?_⟩
      change x = M.add (M.smul (R.add r (R.mul (ringPow R pi m) c)) (powDeg2 M uLift n))
        (M.smul (R.mul pi (ringPow R pi m)) y')
      rw [hxy, hy, M.smul_add, ← M.add_assoc, ← M.mul_smul, ← M.add_smul, ← M.mul_smul,
        R.mul_comm (ringPow R pi m) pi]

private def bmsLiftStep {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    {B : BocksteinBokstedtData R pi M} (L : PiCompleteLift B)
    (uLift : M.deg 2) (hu : B.q 2 uLift = B.u) (n : Nat) (x : M.deg (2 * n)) :
    R.carrier × M.deg (2 * n) :=
  let c := L.resLift n (B.q (2 * n) x)
  let d := M.add x (M.neg (M.smul c (powDeg2 M uLift n)))
  have hd : B.q (2 * n) d = B.K.zero (2 * n) := by
    show B.q (2 * n) (M.add x (M.neg (M.smul c (powDeg2 M uLift n)))) = B.K.zero (2 * n)
    rw [B.q_add, bockstein_q_neg, B.q_smul, bockstein_q_powDeg2 B uLift hu n,
      ← L.resLift_spec n (B.q (2 * n) x), B.K.add_neg]
  (c, (L.divPi (2 * n) d hd).val)

private theorem bmsLiftStep_spec {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    {B : BocksteinBokstedtData R pi M} (L : PiCompleteLift B)
    (uLift : M.deg 2) (hu : B.q 2 uLift = B.u) (n : Nat) (x : M.deg (2 * n)) :
    x = M.add (M.smul (bmsLiftStep L uLift hu n x).1 (powDeg2 M uLift n))
              (M.smul pi (bmsLiftStep L uLift hu n x).2) := by
  let c := L.resLift n (B.q (2 * n) x)
  let d := M.add x (M.neg (M.smul c (powDeg2 M uLift n)))
  have hd : B.q (2 * n) d = B.K.zero (2 * n) := by
    show B.q (2 * n) (M.add x (M.neg (M.smul c (powDeg2 M uLift n)))) = B.K.zero (2 * n)
    rw [B.q_add, bockstein_q_neg, B.q_smul, bockstein_q_powDeg2 B uLift hu n,
      ← L.resLift_spec n (B.q (2 * n) x), B.K.add_neg]
  have hdiv : d = M.smul pi (L.divPi (2 * n) d hd).val := (L.divPi (2 * n) d hd).property
  have h1 := congrArg (fun z => M.add z (M.smul c (powDeg2 M uLift n))) hdiv
  change M.add (M.add x (M.neg (M.smul c (powDeg2 M uLift n))))
      (M.smul c (powDeg2 M uLift n)) =
    M.add (M.smul pi (bmsLiftStep L uLift hu n x).2)
      (M.smul (bmsLiftStep L uLift hu n x).1 (powDeg2 M uLift n)) at h1
  rw [M.add_assoc, m_neg_add, m_add_zero, M.add_comm] at h1
  exact h1

private def bmsLiftIter {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    {B : BocksteinBokstedtData R pi M} (L : PiCompleteLift B)
    (uLift : M.deg 2) (hu : B.q 2 uLift = B.u) (n : Nat) (x : M.deg (2 * n)) :
    Nat → M.deg (2 * n)
  | 0 => x
  | m + 1 => (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).2

private theorem bmsLiftIter_eq {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    {B : BocksteinBokstedtData R pi M} (L : PiCompleteLift B)
    (uLift : M.deg 2) (hu : B.q 2 uLift = B.u) (n : Nat) (x : M.deg (2 * n)) :
    ∀ m : Nat,
      x = M.add (M.smul (piPartialSum R pi
            (fun j => (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x j)).1) m)
            (powDeg2 M uLift n))
          (M.smul (ringPow R pi m) (bmsLiftIter L uLift hu n x m))
  | 0 => by
      change x = M.add (M.smul R.zero (powDeg2 M uLift n)) (M.smul R.one x)
      rw [m_zero_smul, M.zero_add, M.one_smul]
  | m + 1 => by
      have ih := bmsLiftIter_eq L uLift hu n x m
      have hstep := bmsLiftStep_spec L uLift hu n (bmsLiftIter L uLift hu n x m)
      change x = M.add
        (M.smul (R.add (piPartialSum R pi _ m)
          (R.mul (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).1 (ringPow R pi m)))
          (powDeg2 M uLift n))
        (M.smul (R.mul pi (ringPow R pi m))
          (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).2)
      calc x
          = M.add (M.smul (piPartialSum R pi _ m) (powDeg2 M uLift n))
              (M.smul (ringPow R pi m) (bmsLiftIter L uLift hu n x m)) := ih
        _ = M.add (M.smul (piPartialSum R pi _ m) (powDeg2 M uLift n))
              (M.smul (ringPow R pi m)
                (M.add (M.smul (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).1 (powDeg2 M uLift n))
                  (M.smul pi (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).2))) :=
            congrArg (fun z => M.add _ (M.smul (ringPow R pi m) z)) hstep
        _ = M.add (M.smul (R.add (piPartialSum R pi _ m)
              (R.mul (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).1 (ringPow R pi m)))
              (powDeg2 M uLift n))
            (M.smul (R.mul pi (ringPow R pi m))
              (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).2) := by
            rw [M.smul_add, ← M.add_assoc, ← M.mul_smul,
              R.mul_comm (ringPow R pi m) (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x m)).1,
              ← M.add_smul, ← M.mul_smul, R.mul_comm (ringPow R pi m) pi]

private theorem bms_poly_surj {R : CommRingData} {pi : R.carrier} {M : GradedAlg R}
    (B : BocksteinBokstedtData R pi M) (hModSep : IsPiSeparatedMod M pi)
    (L : PiCompleteLift B) (uLift : M.deg 2) (hu : B.q 2 uLift = B.u)
    (n : Nat) (x : M.deg (2 * n)) :
    ∃ r : R.carrier, x = M.smul r (powDeg2 M uLift n) := by
  let c : Nat → R.carrier := fun j => (bmsLiftStep L uLift hu n (bmsLiftIter L uLift hu n x j)).1
  refine ⟨L.piSum c, ?_⟩
  apply m_sub_eq_zero M
  apply hModSep (2 * n)
  intro m
  rcases L.piSum_approx c m with ⟨t, ht⟩
  refine ⟨M.add (bmsLiftIter L uLift hu n x m) (M.neg (M.smul t (powDeg2 M uLift n))), ?_⟩
  have hx := bmsLiftIter_eq L uLift hu n x m
  have hneg_add : ∀ {d : Nat} (a b : M.deg d),
      M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
    intro d a b
    apply (m_neg_eq_of_add_zero M _).symm
    rw [M.add_assoc, ← M.add_assoc b (M.neg a), M.add_comm b (M.neg a),
      M.add_assoc (M.neg a) b, M.add_neg, m_add_zero, M.add_neg]
  calc M.add x (M.neg (M.smul (L.piSum c) (powDeg2 M uLift n)))
      = M.add (M.add (M.smul (piPartialSum R pi c m) (powDeg2 M uLift n))
          (M.smul (ringPow R pi m) (bmsLiftIter L uLift hu n x m)))
          (M.neg (M.smul (L.piSum c) (powDeg2 M uLift n))) := congrArg (fun z => M.add z _) hx
    _ = M.smul (ringPow R pi m)
          (M.add (bmsLiftIter L uLift hu n x m) (M.neg (M.smul t (powDeg2 M uLift n)))) := by
        rw [ht, M.add_smul, M.smul_add, m_smul_neg, ← M.mul_smul, hneg_add]
        rw [M.add_assoc, ← M.add_assoc (M.smul (ringPow R pi m) _),
          M.add_comm (M.smul (ringPow R pi m) _) (M.neg (M.smul (piPartialSum R pi c m) _)),
          ← M.add_assoc (M.smul (piPartialSum R pi c m) _),
          ← M.add_assoc (M.smul (piPartialSum R pi c m) _), M.add_neg, M.zero_add]

/-! ## Section 3: Pillar 4a — Non-Collapsing Witness (`(ℕ, ≥) × B(ℤ)` with `T(n) = n + 1`) -/

private abbrev natGrpCat : Cat where
  Obj := Nat
  Hom := fun m n => PLift (n ≤ m) × Int
  id := fun _ => (⟨Nat.le_refl _⟩, 0)
  comp := fun g f => (⟨Nat.le_trans g.1.down f.1.down⟩, g.2 + f.2)
  id_comp := fun f => Prod.ext rfl (Int.zero_add f.2)
  comp_id := fun f => Prod.ext rfl (Int.add_zero f.2)
  comp_assoc := fun h g f => Prod.ext rfl (Int.add_assoc h.2 g.2 f.2)

private abbrev natGrpPushout {a b d : Nat}
    (u : natGrpCat.Hom a b) (f : natGrpCat.Hom a d) :
    Pushout (C := natGrpCat) u f where
  pt := Nat.min b d
  inl := (⟨Nat.min_le_left b d⟩, 0)
  inr := (⟨Nat.min_le_right b d⟩, u.2 - f.2)
  comm := by
    apply Prod.ext
    · rfl
    · change 0 + u.2 = (u.2 - f.2) + f.2
      rw [Int.zero_add, Int.sub_add_cancel]
  desc := fun {x} g h _ => (⟨Nat.le_min.mpr ⟨g.1.down, h.1.down⟩⟩, g.2)
  desc_inl := fun {x} g _ _ => Prod.ext rfl (Int.add_zero g.2)
  desc_inr := fun {x} g h w => by
    apply Prod.ext
    · rfl
    · have hw : g.2 + u.2 = h.2 + f.2 := congrArg Prod.snd w
      change g.2 + (u.2 - f.2) = h.2
      omega
  desc_uniq := fun {x} k1 k2 h1 _ => by
    apply Prod.ext
    · cases k1.1; cases k2.1; rfl
    · have hk := congrArg Prod.snd h1
      change k1.2 + 0 = k2.2 + 0 at hk
      rw [Int.add_zero, Int.add_zero] at hk
      exact hk

private abbrev natGrpPushoutCat : PushoutCat where
  toCat := natGrpCat
  pushout := fun u f => natGrpPushout u f

private theorem nat_min_succ (b d : Nat) : Nat.min (b + 1) (d + 1) = Nat.min b d + 1 := by
  apply Nat.le_antisymm
  · rcases Decidable.em (p := b ≤ d) with h | h
    · have h1 : b ≤ Nat.min b d := Nat.le_min.mpr ⟨Nat.le_refl b, h⟩
      exact Nat.le_trans (Nat.min_le_left (b + 1) (d + 1)) (Nat.succ_le_succ h1)
    · have h' : d ≤ b := by omega
      have h1 : d ≤ Nat.min b d := Nat.le_min.mpr ⟨h', Nat.le_refl d⟩
      exact Nat.le_trans (Nat.min_le_right (b + 1) (d + 1)) (Nat.succ_le_succ h1)
  · exact Nat.le_min.mpr ⟨Nat.succ_le_succ (Nat.min_le_left b d),
      Nat.succ_le_succ (Nat.min_le_right b d)⟩

private def natShiftFunctor : AugmentedPushoutFunctor natGrpPushoutCat where
  obj := fun n => n + 1
  map := fun f => (⟨Nat.succ_le_succ f.1.down⟩, f.2)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  aug := fun n => (⟨Nat.le_succ n⟩, 0)
  aug_nat := fun f => Prod.ext rfl (by change 0 + f.2 = f.2 + 0; rw [Int.zero_add, Int.add_zero])
  preservesPushout := fun {_ b d} _ _ =>
    { hom := (⟨by change Nat.min b d + 1 ≤ Nat.min (b + 1) (d + 1); rw [nat_min_succ]; exact Nat.le_refl _⟩, 0)
      inv := (⟨by change Nat.min (b + 1) (d + 1) ≤ Nat.min b d + 1; rw [nat_min_succ]; exact Nat.le_refl _⟩, 0)
      inv_hom := rfl
      hom_inv := rfl }
  preservesPushout_inl := fun _ _ => Prod.ext rfl (Int.zero_add 0)
  preservesPushout_inr := fun _ _ => Prod.ext rfl (Int.zero_add _)

private theorem non_collapsing_witness :
    ∃ (C : PushoutCat) (T : AugmentedPushoutFunctor C) (A B : C.Obj) (u : C.Hom A B),
      ¬ Nonempty (CatIso (C := C.toCat) (relTHH T u) B) := by
  let u0 : natGrpCat.Hom 2 0 := (⟨Nat.zero_le 2⟩, 0)
  refine ⟨natGrpPushoutCat, natShiftFunctor, 2, 0, u0, ?_⟩
  rintro ⟨iso⟩
  have hle : (1 : Nat) ≤ 0 := iso.inv.1.down
  omega

/-! ## Section 4: Pillar 4b — Non-Vacuity BMS2 Witness (`ℤ[[π]]` & `ℤ[[π]][u]`) -/

private def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => intSum m f + f m

private theorem intSum_congr : ∀ (m : Nat) (f g : Nat → Int),
    (∀ i, i < m → f i = g i) → intSum m f = intSum m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      change intSum m f + f m = intSum m g + g m
      rw [intSum_congr m f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem intSum_add : ∀ (m : Nat) (f g : Nat → Int),
    intSum m (fun i => f i + g i) = intSum m f + intSum m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
      change intSum m (fun i => f i + g i) + (f m + g m) = (intSum m f + f m) + (intSum m g + g m)
      rw [intSum_add m f g, Int.add_assoc, ← Int.add_assoc (intSum m g),
        Int.add_comm (intSum m g) (f m), Int.add_assoc (f m), ← Int.add_assoc]

private theorem intSum_mul_left (c : Int) : ∀ (m : Nat) (f : Nat → Int),
    intSum m (fun i => c * f i) = c * intSum m f
  | 0, _ => (Int.mul_zero c).symm
  | m + 1, f => by
      change intSum m (fun i => c * f i) + c * f m = c * (intSum m f + f m)
      rw [intSum_mul_left c m f, Int.mul_add]

private theorem intSum_mul_right (c : Int) : ∀ (m : Nat) (f : Nat → Int),
    intSum m (fun i => f i * c) = intSum m f * c
  | 0, _ => (Int.zero_mul c).symm
  | m + 1, f => by
      change intSum m (fun i => f i * c) + f m * c = (intSum m f + f m) * c
      rw [intSum_mul_right c m f, Int.add_mul]

private theorem intSum_zero : ∀ m : Nat, intSum m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by change intSum m (fun _ => 0) + 0 = 0; rw [intSum_zero m, Int.add_zero]

private theorem intSum_split_head : ∀ (m : Nat) (f : Nat → Int),
    intSum (m + 1) f = f 0 + intSum m (fun i => f (i + 1))
  | 0, f => by change (0 + f 0) = f 0 + 0; rw [Int.zero_add, Int.add_zero]
  | m + 1, f => by
      change intSum (m + 1) f + f (m + 1) = f 0 + (intSum m (fun i => f (i + 1)) + f (m + 1))
      rw [intSum_split_head m f, Int.add_assoc]

private theorem intSum_rev : ∀ (n : Nat) (f : Nat → Int),
    intSum (n + 1) (fun i => f (n - i)) = intSum (n + 1) f
  | 0, _ => rfl
  | n + 1, f => by
      rw [intSum_split_head (n + 1) (fun i => f (n + 1 - i))]
      have h0 : n + 1 - 0 = n + 1 := rfl
      rw [h0]
      have hrest : intSum (n + 1) (fun i => f (n + 1 - (i + 1))) = intSum (n + 1) (fun i => f (n - i)) :=
        intSum_congr (n + 1) _ _ (fun i _ => by congr 1; omega)
      rw [hrest, intSum_rev n f, Int.add_comm]
      rfl

private theorem intSum_tri_swap (G : Nat → Nat → Int) : ∀ n : Nat,
    intSum (n + 1) (fun k => intSum (k + 1) (fun i => G i (k - i))) =
    intSum (n + 1) (fun i => intSum (n + 1 - i) (fun j => G i j))
  | 0 => rfl
  | n + 1 => by
      change intSum (n + 1) (fun k => intSum (k + 1) (fun i => G i (k - i))) +
          intSum (n + 2) (fun i => G i (n + 1 - i)) =
        intSum (n + 1) (fun i => intSum (n + 2 - i) (fun j => G i j)) +
          intSum (n + 2 - (n + 1)) (fun j => G (n + 1) j)
      rw [intSum_tri_swap G n]
      have hsplit : intSum (n + 1) (fun i => intSum (n + 2 - i) (fun j => G i j)) =
          intSum (n + 1) (fun i => intSum (n + 1 - i) (fun j => G i j)) +
          intSum (n + 1) (fun i => G i (n + 1 - i)) := by
        rw [← intSum_add]
        apply intSum_congr
        intro i hi
        have hsub : n + 2 - i = (n + 1 - i) + 1 := by omega
        rw [hsub]
        rfl
      have htail : intSum (n + 2 - (n + 1)) (fun j => G (n + 1) j) = G (n + 1) 0 := by
        have h1 : n + 2 - (n + 1) = 1 := by omega
        rw [h1]
        exact Int.zero_add (G (n + 1) 0)
      rw [hsplit, htail, Int.add_assoc]
      congr 1
      change intSum (n + 1) (fun i => G i (n + 1 - i)) + G (n + 1) (n + 1 - (n + 1)) = _
      have h0 : n + 1 - (n + 1) = 0 := by omega
      rw [h0]

private def fpsMul (f g : Nat → Int) (n : Nat) : Int :=
  intSum (n + 1) (fun i => f i * g (n - i))

private abbrev fpsRing : CommRingData where
  carrier := Nat → Int
  zero := fun _ => 0
  one := fun n => if n = 0 then 1 else 0
  add := fun f g n => f n + g n
  neg := fun f n => -f n
  mul := fpsMul
  add_assoc := fun a b c => funext fun n => Int.add_assoc (a n) (b n) (c n)
  zero_add := fun a => funext fun n => Int.zero_add (a n)
  add_comm := fun a b => funext fun n => Int.add_comm (a n) (b n)
  add_neg := fun a => funext fun n => Int.add_right_neg (a n)
  mul_assoc := fun a b c => funext fun n => by
    unfold fpsMul
    have hL : intSum (n + 1) (fun k => intSum (k + 1) (fun i => a i * b (k - i)) * c (n - k)) =
        intSum (n + 1) (fun k => intSum (k + 1) (fun i => (a i * b (k - i)) * c (n - (i + (k - i))))) := by
      apply intSum_congr
      intro k hk
      rw [← intSum_mul_right (c (n - k)) (k + 1)]
      apply intSum_congr
      intro i hi
      have hik : i + (k - i) = k := by omega
      rw [hik]
    rw [hL, intSum_tri_swap (fun i j => (a i * b j) * c (n - (i + j))) n]
    apply intSum_congr
    intro i hi
    have hsub1 : n - i + 1 = n + 1 - i := by omega
    rw [hsub1, ← intSum_mul_left (a i)]
    apply intSum_congr
    intro j hj
    have hsub2 : n - (i + j) = (n - i) - j := by omega
    rw [hsub2, Int.mul_assoc]
  one_mul := fun a => funext fun n => by
    unfold fpsMul
    rw [intSum_split_head n (fun i => (if i = 0 then (1 : Int) else 0) * a (n - i))]
    have htail : intSum n (fun i => (if i + 1 = 0 then (1 : Int) else 0) * a (n - (i + 1))) = 0 := by
      have hz : intSum n (fun i => (if i + 1 = 0 then (1 : Int) else 0) * a (n - (i + 1))) =
          intSum n (fun _ => 0) :=
        intSum_congr n _ _ (fun i _ => Int.zero_mul _)
      rw [hz, intSum_zero]
    rw [htail, Int.add_zero]
    exact Int.one_mul (a n)
  mul_comm := fun a b => funext fun n => by
    unfold fpsMul
    rw [← intSum_rev n (fun i => b i * a (n - i))]
    apply intSum_congr
    intro i hi
    have hsub : n - (n - i) = i := by omega
    rw [hsub, Int.mul_comm]
  left_distrib := fun a b c => funext fun n => by
    unfold fpsMul
    rw [← intSum_add]
    apply intSum_congr
    intro i _
    exact Int.mul_add (a i) (b (n - i)) (c (n - i))

private def fpsPi : Nat → Int := fun n => if n = 1 then 1 else 0

private theorem fpsPi_ne_zero : fpsPi ≠ fpsRing.zero := by
  intro h
  have h1 : (1 : Int) = 0 := congrFun h 1
  omega

private theorem fpsPi_mul (f : Nat → Int) :
    (fpsMul fpsPi f 0 = 0) ∧ (∀ n, fpsMul fpsPi f (n + 1) = f n) := by
  constructor
  · unfold fpsMul fpsPi
    change 0 + (0 : Int) * f 0 = 0
    rw [Int.zero_mul, Int.zero_add]
  · intro n
    unfold fpsMul
    rw [intSum_split_head (n + 1)]
    have h0 : fpsPi 0 * f (n + 1 - 0) = 0 := Int.zero_mul _
    rw [h0, Int.zero_add, intSum_split_head n]
    have h1 : fpsPi 1 * f (n + 1 - 1) = f n := Int.one_mul (f n)
    have hrest : intSum n (fun i => fpsPi (i + 1 + 1) * f (n + 1 - (i + 1 + 1))) = 0 := by
      have hz : intSum n (fun i => fpsPi (i + 1 + 1) * f (n + 1 - (i + 1 + 1))) =
          intSum n (fun _ => 0) :=
        intSum_congr n _ _ (fun i _ => Int.zero_mul _)
      rw [hz, intSum_zero]
    rw [h1, hrest, Int.add_zero]

private theorem fpsPi_pow_mul : ∀ (m : Nat) (f : Nat → Int) (k : Nat),
    (k < m → fpsRing.mul (ringPow fpsRing fpsPi m) f k = 0) ∧
    (m ≤ k → fpsRing.mul (ringPow fpsRing fpsPi m) f k = f (k - m))
  | 0, f, k => by
      have hone : fpsRing.mul fpsRing.one f = f := fpsRing.one_mul f
      constructor
      · intro h; omega
      · intro _; exact congrFun hone k
  | m + 1, f, k => by
      have hassoc : fpsRing.mul (ringPow fpsRing fpsPi (m + 1)) f =
          fpsMul fpsPi (fpsRing.mul (ringPow fpsRing fpsPi m) f) :=
        fpsRing.mul_assoc fpsPi (ringPow fpsRing fpsPi m) f
      rw [hassoc]
      cases k with
      | zero =>
          constructor
          · intro _; exact (fpsPi_mul _).1
          · intro h; omega
      | succ j =>
          have hstep := (fpsPi_mul (fpsRing.mul (ringPow fpsRing fpsPi m) f)).2 j
          rw [hstep]
          constructor
          · intro hj; exact (fpsPi_pow_mul m f j).1 (by omega)
          · intro hj
            have hsub : j + 1 - (m + 1) = j - m := by omega
            rw [hsub]
            exact (fpsPi_pow_mul m f j).2 (by omega)

private theorem fps_pi_separated : IsPiSeparatedRing fpsRing fpsPi := by
  intro f hf
  funext k
  rcases hf (k + 1) with ⟨g, hg⟩
  have hk := congrFun hg k
  rw [(fpsPi_pow_mul (k + 1) g k).1 (Nat.lt_succ_self k)] at hk
  exact hk

private def fpsShift (f : Nat → Int) : Nat → Int := fun n => f (n + 1)

private theorem fps_eq_pi_mul_shift (f : Nat → Int) (h0 : f 0 = 0) :
    f = fpsRing.mul fpsPi (fpsShift f) := by
  funext n
  cases n with
  | zero => rw [h0]; exact (fpsPi_mul (fpsShift f)).1.symm
  | succ k => exact ((fpsPi_mul (fpsShift f)).2 k).symm

/-- Even-concentrated graded carrier: `A` in even degrees, `{z}` in odd degrees. -/
private structure EvenDeg (A : Type) (z : A) (d : Nat) where
  val : A
  odd_eq : d % 2 = 1 → val = z

private theorem evenDeg_ext {A : Type} {z : A} {d : Nat} {x y : EvenDeg A z d}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private def fpsPolyAlg : GradedAlg fpsRing where
  deg := EvenDeg (Nat → Int) fpsRing.zero
  zero := fun _ => ⟨fpsRing.zero, fun _ => rfl⟩
  add := fun x y =>
    ⟨fpsRing.add x.val y.val, fun h => by rw [x.odd_eq h, y.odd_eq h, fpsRing.zero_add]⟩
  neg := fun x =>
    ⟨fpsRing.neg x.val, fun h => by
      rw [x.odd_eq h]
      funext _; rfl⟩
  smul := fun r x =>
    ⟨fpsRing.mul r x.val, fun h => by rw [x.odd_eq h, r_mul_zero]⟩
  add_assoc := fun x y z => evenDeg_ext (fpsRing.add_assoc x.val y.val z.val)
  zero_add := fun x => evenDeg_ext (fpsRing.zero_add x.val)
  add_comm := fun x y => evenDeg_ext (fpsRing.add_comm x.val y.val)
  add_neg := fun x => evenDeg_ext (fpsRing.add_neg x.val)
  one_smul := fun x => evenDeg_ext (fpsRing.one_mul x.val)
  mul_smul := fun r s x => evenDeg_ext (fpsRing.mul_assoc r s x.val)
  smul_add := fun r x y => evenDeg_ext (fpsRing.left_distrib r x.val y.val)
  add_smul := fun r s x => evenDeg_ext (r_right_distrib fpsRing r s x.val)
  one := ⟨fpsRing.one, fun h => by omega⟩
  mul := fun {i j} x y =>
    ⟨fpsRing.mul x.val y.val, fun hij => by
      rcases Decidable.em (p := i % 2 = 1) with hi | hi
      · rw [x.odd_eq hi]; exact r_zero_mul fpsRing y.val
      · have hj : j % 2 = 1 := by omega
        rw [y.odd_eq hj]; exact r_mul_zero fpsRing x.val⟩
  smul_mul := fun r x y => evenDeg_ext (fpsRing.mul_assoc r x.val y.val)

private def fpsResAlg : GradedAlg fpsRing where
  deg := EvenDeg Int 0
  zero := fun _ => ⟨0, fun _ => rfl⟩
  add := fun x y =>
    ⟨x.val + y.val, fun h => by rw [x.odd_eq h, y.odd_eq h]; rfl⟩
  neg := fun x =>
    ⟨-x.val, fun h => by rw [x.odd_eq h]; rfl⟩
  smul := fun r x =>
    ⟨r 0 * x.val, fun h => by rw [x.odd_eq h, Int.mul_zero]⟩
  add_assoc := fun x y z => evenDeg_ext (Int.add_assoc x.val y.val z.val)
  zero_add := fun x => evenDeg_ext (Int.zero_add x.val)
  add_comm := fun x y => evenDeg_ext (Int.add_comm x.val y.val)
  add_neg := fun x => evenDeg_ext (Int.add_right_neg x.val)
  one_smul := fun x => evenDeg_ext (Int.one_mul x.val)
  mul_smul := fun r s x => evenDeg_ext (by
    change (0 + r 0 * s 0) * x.val = r 0 * (s 0 * x.val)
    rw [Int.zero_add, Int.mul_assoc])
  smul_add := fun r x y => evenDeg_ext (Int.mul_add (r 0) x.val y.val)
  add_smul := fun r s x => evenDeg_ext (Int.add_mul (r 0) (s 0) x.val)
  one := ⟨1, fun h => by omega⟩
  mul := fun {i j} x y =>
    ⟨x.val * y.val, fun hij => by
      rcases Decidable.em (p := i % 2 = 1) with hi | hi
      · rw [x.odd_eq hi, Int.zero_mul]
      · have hj : j % 2 = 1 := by omega
        rw [y.odd_eq hj, Int.mul_zero]⟩
  smul_mul := fun r x y => evenDeg_ext (Int.mul_assoc (r 0) x.val y.val)

private def fpsU : fpsResAlg.deg 2 := ⟨1, fun h => by omega⟩

private theorem fpsRes_powDeg2_val :
    ∀ n : Nat, (powDeg2 fpsResAlg fpsU n).val = 1
  | 0 => rfl
  | n + 1 => by
      change (powDeg2 fpsResAlg fpsU n).val * 1 = 1
      rw [fpsRes_powDeg2_val n]
      rfl

private def fpsBockstein : BocksteinBokstedtData fpsRing fpsPi fpsPolyAlg where
  K := fpsResAlg
  q := fun _ x => ⟨x.val 0, fun h => by rw [x.odd_eq h]⟩
  q_zero := fun _ => rfl
  q_add := fun _ _ _ => rfl
  q_smul := fun _ r x => evenDeg_ext (by
    change 0 + r 0 * x.val 0 = r 0 * x.val 0
    exact Int.zero_add _)
  q_one := rfl
  q_mul := fun _ _ x y => evenDeg_ext (by
    change 0 + x.val 0 * y.val 0 = x.val 0 * y.val 0
    exact Int.zero_add _)
  bdry := fun d _ => fpsPolyAlg.zero d
  bdry_zero := fun _ => rfl
  exact_q_pi := fun d x => by
    constructor
    · intro h0
      have hval0 : x.val 0 = 0 := congrArg EvenDeg.val h0
      refine ⟨⟨fpsShift x.val, fun hodd => by
        funext k; unfold fpsShift; rw [x.odd_eq hodd]⟩, ?_⟩
      exact evenDeg_ext (fps_eq_pi_mul_shift x.val hval0)
    · rintro ⟨y, hy⟩
      apply evenDeg_ext
      have hv := congrArg EvenDeg.val hy
      change x.val 0 = 0
      rw [hv]
      exact (fpsPi_mul y.val).1
  exact_bdry_q := fun d y => by
    constructor
    · intro _
      refine ⟨⟨fun n => if n = 0 then y.val else 0, fun hodd => by
        funext n
        rcases Decidable.em (p := n = 0) with hn | hn
        · rw [if_pos hn, y.odd_eq hodd]
        · rw [if_neg hn]⟩, rfl⟩
    · intro _; rfl
  exact_pi_bdry := fun d x => by
    constructor
    · intro h0
      refine ⟨fpsResAlg.zero (d + 1), ?_⟩
      apply evenDeg_ext
      funext k
      have hv : fpsMul fpsPi x.val (k + 1) = 0 := congrFun (congrArg EvenDeg.val h0) (k + 1)
      rw [(fpsPi_mul x.val).2 k] at hv
      exact hv.symm
    · rintro ⟨_, hx⟩
      apply evenDeg_ext
      change fpsRing.mul fpsPi x.val = fpsRing.zero
      rw [← congrArg EvenDeg.val hx]
      exact r_mul_zero fpsRing fpsPi
  q0_surj := fun y => ⟨⟨fun n => if n = 0 then y.val else 0, fun h => by omega⟩, rfl⟩
  K_odd_zero := fun n y => evenDeg_ext (y.odd_eq (by omega))
  u := fpsU
  K_even_gen := fun n y => by
    refine ⟨fun k => if k = 0 then y.val else 0, ?_⟩
    apply evenDeg_ext
    change y.val = y.val * (powDeg2 fpsResAlg fpsU n).val
    rw [fpsRes_powDeg2_val n, Int.mul_one]
  K_even_free := fun n r hr => by
    have hv := congrArg EvenDeg.val hr
    change r 0 * (powDeg2 fpsResAlg fpsU n).val = 0 at hv
    rw [fpsRes_powDeg2_val n, Int.mul_one] at hv
    exact ⟨fpsShift r, fps_eq_pi_mul_shift r hv⟩

private theorem fpsPoly_pi_separated : IsPiSeparatedMod fpsPolyAlg fpsPi := by
  intro d x hx
  apply evenDeg_ext
  apply fps_pi_separated x.val
  intro m
  rcases hx m with ⟨y, hy⟩
  exact ⟨y.val, congrArg EvenDeg.val hy⟩

private def fpsPiSum (c : Nat → Nat → Int) (k : Nat) : Int :=
  intSum (k + 1) (fun j => c j (k - j))

private theorem fpsPartialSum_eval (c : Nat → Nat → Int) :
    ∀ (m k : Nat),
      piPartialSum fpsRing fpsPi c m k =
        intSum m (fun j => if j ≤ k then c j (k - j) else 0)
  | 0, _ => rfl
  | m + 1, k => by
      change piPartialSum fpsRing fpsPi c m k +
          fpsRing.mul (c m) (ringPow fpsRing fpsPi m) k =
        intSum m (fun j => if j ≤ k then c j (k - j) else 0) +
          (if m ≤ k then c m (k - m) else 0)
      rw [fpsPartialSum_eval c m k, fpsRing.mul_comm (c m) (ringPow fpsRing fpsPi m)]
      congr 1
      rcases Decidable.em (p := m ≤ k) with hmk | hmk
      · rw [if_pos hmk, (fpsPi_pow_mul m (c m) k).2 hmk]
      · rw [if_neg hmk, (fpsPi_pow_mul m (c m) k).1 (by omega)]

private def fpsPiCompleteLift : PiCompleteLift fpsBockstein where
  piSum := fpsPiSum
  piSum_approx := fun c m => by
    refine ⟨fun r => intSum (r + 1) (fun i => c (m + i) (r - i)), ?_⟩
    funext k
    change fpsPiSum c k =
      piPartialSum fpsRing fpsPi c m k +
      fpsRing.mul (ringPow fpsRing fpsPi m) (fun r => intSum (r + 1) (fun i => c (m + i) (r - i))) k
    rw [fpsPartialSum_eval c m k]
    rcases Decidable.em (p := m ≤ k) with hmk | hmk
    · rw [(fpsPi_pow_mul m _ k).2 hmk]
      unfold fpsPiSum
      have hsplit : ∀ (a b : Nat) (g : Nat → Int),
          intSum (a + b) g = intSum a g + intSum b (fun i => g (a + i)) := by
        intro a b g
        induction b with
        | zero => exact (Int.add_zero _).symm
        | succ b ih =>
            change intSum (a + b) g + g (a + b) = intSum a g + (intSum b (fun i => g (a + i)) + g (a + b))
            rw [ih, Int.add_assoc]
      have hkm : k + 1 = m + (k - m + 1) := by omega
      rw [hkm, hsplit m (k - m + 1)]
      congr 1
      · apply intSum_congr
        intro j hj
        rw [if_pos (by omega)]
      · apply intSum_congr
        intro i hi
        have hsub : k - (m + i) = k - m - i := by omega
        rw [hsub]
    · rw [(fpsPi_pow_mul m _ k).1 (by omega), Int.add_zero]
      unfold fpsPiSum
      have htrunc : ∀ (a b : Nat) (g : Nat → Int),
          (∀ j, a ≤ j → g j = 0) → intSum (a + b) g = intSum a g := by
        intro a b g hg
        induction b with
        | zero => rfl
        | succ b ih =>
            change intSum (a + b) g + g (a + b) = intSum a g
            rw [hg (a + b) (by omega), Int.add_zero, ih]
      have hm_eq : m = (k + 1) + (m - (k + 1)) := by omega
      rw [hm_eq, htrunc (k + 1) (m - (k + 1)) _ (fun j hj => by rw [if_neg (by omega)])]
      apply intSum_congr
      intro j hj
      rw [if_pos (by omega)]
  resLift := fun _ y k => if k = 0 then y.val else 0
  resLift_spec := fun n y => by
    apply evenDeg_ext
    change y.val = y.val * (powDeg2 fpsResAlg fpsU n).val
    rw [fpsRes_powDeg2_val n, Int.mul_one]
  divPi := fun d x hx =>
    ⟨⟨fpsShift x.val, fun hodd => by
       funext k; unfold fpsShift; rw [x.odd_eq hodd]⟩,
     evenDeg_ext (fps_eq_pi_mul_shift x.val (congrArg EvenDeg.val hx))⟩

private theorem bms_witness :
    ∃ (R : CommRingData) (pi : R.carrier) (M : GradedAlg R)
      (B : BocksteinBokstedtData R pi M),
      pi ≠ R.zero ∧ IsPiSeparatedRing R pi ∧ IsPiSeparatedMod M pi ∧
      Nonempty (PiCompleteLift B) :=
  ⟨fpsRing, fpsPi, fpsPolyAlg, fpsBockstein,
   fpsPi_ne_zero, fps_pi_separated, fpsPoly_pi_separated, ⟨fpsPiCompleteLift⟩⟩

end OMA.S_mo_437628

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_437628.main :=
  ⟨fun _ T {_ _ _} u f => ⟨OMA.S_mo_437628.relTHH_baseChange T u f⟩,
   fun _ T {_ _ _} u v => ⟨OMA.S_mo_437628.relTHH_transitivity T u v⟩,
   fun _ _ _ B hRingSep hModSep =>
     ⟨fun n => OMA.S_mo_437628.bms_odd_vanish B hModSep n,
      fun n => OMA.S_mo_437628.bms_even_pi_inj B n,
      fun n => OMA.S_mo_437628.bms_even_q_surj B hModSep n,
      let ⟨uLift, hu⟩ := OMA.S_mo_437628.bms_even_q_surj B hModSep 1 B.u
      ⟨uLift, hu,
       fun n => OMA.S_mo_437628.bms_poly_inj B hRingSep uLift hu n,
       fun n x m => OMA.S_mo_437628.bms_poly_dense B uLift hu n x m,
       fun L n x => OMA.S_mo_437628.bms_poly_surj B hModSep L uLift hu n x⟩⟩,
   ⟨OMA.S_mo_437628.non_collapsing_witness, OMA.S_mo_437628.bms_witness⟩⟩
