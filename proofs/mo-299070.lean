import OMAStatements.S_mo_299070

open OMA.S_mo_299070

/-! ### 1. Basic Abelian Group and Homomorphism Lemmas -/

private theorem ab_add_right_neg (A : AbGroup) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_neg (A : AbGroup) (a : A.carrier) : A.neg (A.neg a) = a := by
  apply ab_add_left_cancel A (a := A.neg a)
  rw [ab_add_right_neg, A.add_left_neg]

private theorem ab_neg_add (A : AbGroup) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_left_cancel A (a := A.add a b)
  rw [ab_add_right_neg]
  rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
      A.add_assoc (A.neg a) b (A.neg b), ab_add_right_neg, A.add_zero, ab_add_right_neg]

private theorem ab_eq_add_of_eq_add_neg (A : AbGroup) {a b c : A.carrier}
    (h : b = A.add a c) : a = A.add b (A.neg c) := by
  rw [h, A.add_assoc, ab_add_right_neg, A.add_zero]

private theorem ab_sub_eq_zero_iff (A : AbGroup) (a b : A.carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => A.add t b) h
    rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
    exact h1
  · intro h
    rw [h, ab_add_right_neg]

private theorem hom_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [B.add_zero]
  exact h.symm

private theorem hom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, ab_add_right_neg, hom_map_zero, ab_add_right_neg]

/-! ### 2. Equivalence Relation Extraction for Quotients -/

private theorem quot_exact_of_equiv {α : Type} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z) {a b : α}
    (h : Quot.mk R a = Quot.mk R b) : R a b := by
  have hP : Quot.lift (fun x => R a x)
      (fun x y hxy => propext ⟨fun hax => htrans a x y hax hxy,
        fun hay => htrans a y x hay (hsym x y hxy)⟩) (Quot.mk R a) := hrefl a
  rw [h] at hP
  exact hP

private theorem b1TotRel_of_eq (K : FirstQuadBicomplex) {z z' : Z1Tot K}
    (h : (Quot.mk (B1TotRel K) z : H1Tot K) = Quot.mk (B1TotRel K) z') :
    B1TotRel K z z' := by
  apply quot_exact_of_equiv
  · intro x
    exact ⟨(K.obj 0 0).zero, by rw [hom_map_zero, (K.obj 1 0).add_zero],
      by rw [hom_map_zero, (K.obj 0 1).add_zero]⟩
  · intro x y ⟨a, h1, h2⟩
    exact ⟨(K.obj 0 0).neg a,
      by rw [hom_map_neg]; exact ab_eq_add_of_eq_add_neg (K.obj 1 0) h1,
      by rw [hom_map_neg]; exact ab_eq_add_of_eq_add_neg (K.obj 0 1) h2⟩
  · intro x y w ⟨a1, h11, h12⟩ ⟨a2, h21, h22⟩
    exact ⟨(K.obj 0 0).add a1 a2,
      by rw [(K.dh 0 0).map_add, ← (K.obj 1 0).add_assoc, ← h11, h21],
      by rw [(K.dv 0 0).map_add, ← (K.obj 0 1).add_assoc, ← h12, h22]⟩
  · exact h

private theorem b2TotRel_of_eq (K : FirstQuadBicomplex) {z z' : Z2Tot K}
    (h : (Quot.mk (B2TotRel K) z : H2Tot K) = Quot.mk (B2TotRel K) z') :
    B2TotRel K z z' := by
  apply quot_exact_of_equiv
  · intro x
    refine ⟨(K.obj 1 0).zero, (K.obj 0 1).zero, ?_, ?_, ?_⟩
    · rw [hom_map_zero, (K.obj 2 0).add_zero]
    · rw [hom_map_zero, hom_map_zero, ab_neg_zero, (K.obj 1 1).zero_add, (K.obj 1 1).add_zero]
    · rw [hom_map_zero, (K.obj 0 2).add_zero]
  · intro x y ⟨a10, a01, h20, h11, h02⟩
    refine ⟨(K.obj 1 0).neg a10, (K.obj 0 1).neg a01, ?_, ?_, ?_⟩
    · rw [hom_map_neg]; exact ab_eq_add_of_eq_add_neg (K.obj 2 0) h20
    · have hneg : (K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun ((K.obj 1 0).neg a10)))
          ((K.dh 0 1).toFun ((K.obj 0 1).neg a01)) =
          (K.obj 1 1).neg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun a10))
            ((K.dh 0 1).toFun a01)) := by
        rw [hom_map_neg, hom_map_neg, ab_neg_add]
      rw [hneg]
      exact ab_eq_add_of_eq_add_neg (K.obj 1 1) h11
    · rw [hom_map_neg]; exact ab_eq_add_of_eq_add_neg (K.obj 0 2) h02
  · intro x y w ⟨a10, a01, h1_20, h1_11, h1_02⟩ ⟨b10, b01, h2_20, h2_11, h2_02⟩
    refine ⟨(K.obj 1 0).add a10 b10, (K.obj 0 1).add a01 b01, ?_, ?_, ?_⟩
    · rw [(K.dh 1 0).map_add, ← (K.obj 2 0).add_assoc, ← h1_20, h2_20]
    · rw [h2_11, h1_11, (K.dv 1 0).map_add, ab_neg_add, (K.dh 0 1).map_add]
      rw [(K.obj 1 1).add_assoc]
      apply congrArg ((K.obj 1 1).add x.x11)
      rw [(K.obj 1 1).add_assoc ((K.obj 1 1).neg ((K.dv 1 0).toFun a10)),
          ← (K.obj 1 1).add_assoc ((K.dh 0 1).toFun a01),
          (K.obj 1 1).add_comm ((K.dh 0 1).toFun a01) ((K.obj 1 1).neg ((K.dv 1 0).toFun b10)),
          (K.obj 1 1).add_assoc ((K.obj 1 1).neg ((K.dv 1 0).toFun b10)),
          ← (K.obj 1 1).add_assoc ((K.obj 1 1).neg ((K.dv 1 0).toFun a10))]
    · rw [(K.dv 0 1).map_add, ← (K.obj 0 2).add_assoc, ← h1_02, h2_02]
  · exact h

private theorem bE2_10Rel_of_eq (K : FirstQuadBicomplex) {x x' : Z_E2_10 K}
    (h : (Quot.mk (B_E2_10Rel K) x : E2_10 K) = Quot.mk (B_E2_10Rel K) x') :
    B_E2_10Rel K x x' := by
  apply quot_exact_of_equiv
  · intro u
    exact ⟨(K.obj 0 0).zero, hom_map_zero (K.dv 0 0),
      by rw [hom_map_zero, (K.obj 1 0).add_zero]⟩
  · intro u v ⟨a, hdv, ha⟩
    exact ⟨(K.obj 0 0).neg a, by rw [hom_map_neg, hdv, ab_neg_zero],
      by rw [hom_map_neg]; exact ab_eq_add_of_eq_add_neg (K.obj 1 0) ha⟩
  · intro u v w ⟨a1, hdv1, ha1⟩ ⟨a2, hdv2, ha2⟩
    exact ⟨(K.obj 0 0).add a1 a2,
      by rw [(K.dv 0 0).map_add, hdv1, hdv2, (K.obj 0 1).zero_add],
      by rw [(K.dh 0 0).map_add, ← (K.obj 1 0).add_assoc, ← ha1, ha2]⟩
  · exact h

private theorem bE2_01Rel_of_eq (K : FirstQuadBicomplex) {x x' : Z_E2_01 K}
    (h : (Quot.mk (B_E2_01Rel K) x : E2_01 K) = Quot.mk (B_E2_01Rel K) x') :
    B_E2_01Rel K x x' := by
  apply quot_exact_of_equiv
  · intro u
    exact ⟨(K.obj 0 0).zero, by rw [hom_map_zero, (K.obj 0 1).add_zero]⟩
  · intro u v ⟨a, ha⟩
    exact ⟨(K.obj 0 0).neg a,
      by rw [hom_map_neg]; exact ab_eq_add_of_eq_add_neg (K.obj 0 1) ha⟩
  · intro u v w ⟨a1, ha1⟩ ⟨a2, ha2⟩
    exact ⟨(K.obj 0 0).add a1 a2,
      by rw [(K.dv 0 0).map_add, ← (K.obj 0 1).add_assoc, ← ha1, ha2]⟩
  · exact h

private theorem bE2_20Rel_of_eq (K : FirstQuadBicomplex) {x x' : Z_E2_20 K}
    (h : (Quot.mk (B_E2_20Rel K) x : E2_20 K) = Quot.mk (B_E2_20Rel K) x') :
    B_E2_20Rel K x x' := by
  apply quot_exact_of_equiv
  · intro u
    exact ⟨(K.obj 1 0).zero, hom_map_zero (K.dv 1 0),
      by rw [hom_map_zero, (K.obj 2 0).add_zero]⟩
  · intro u v ⟨a, hdv, ha⟩
    exact ⟨(K.obj 1 0).neg a, by rw [hom_map_neg, hdv, ab_neg_zero],
      by rw [hom_map_neg]; exact ab_eq_add_of_eq_add_neg (K.obj 2 0) ha⟩
  · intro u v w ⟨a1, hdv1, ha1⟩ ⟨a2, hdv2, ha2⟩
    exact ⟨(K.obj 1 0).add a1 a2,
      by rw [(K.dv 1 0).map_add, hdv1, hdv2, (K.obj 1 1).zero_add],
      by rw [(K.dh 1 0).map_add, ← (K.obj 2 0).add_assoc, ← ha1, ha2]⟩
  · exact h

/-! ### 3. Group Operations on `H1Tot`, `E2_10`, `E2_01` -/

/-- Zero element of `H1Tot K`. -/
private def zeroH1Tot (K : FirstQuadBicomplex) : H1Tot K :=
  Quot.mk _ {
    x10 := (K.obj 1 0).zero
    x01 := (K.obj 0 1).zero
    dh10_eq := by
      have h := (K.dh 1 0).map_add (K.obj 1 0).zero (K.obj 1 0).zero
      rw [(K.obj 1 0).zero_add] at h
      have h2 := congrArg ((K.obj 2 0).add ((K.obj 2 0).neg ((K.dh 1 0).toFun (K.obj 1 0).zero))) h
      rw [(K.obj 2 0).add_left_neg, ← (K.obj 2 0).add_assoc, (K.obj 2 0).add_left_neg, (K.obj 2 0).zero_add] at h2
      exact h2.symm
    cross_eq := by
      have h1 := (K.dh 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
      rw [(K.obj 0 1).zero_add] at h1
      have h1' := congrArg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dh 0 1).toFun (K.obj 0 1).zero))) h1
      rw [(K.obj 1 1).add_left_neg, ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_left_neg, (K.obj 1 1).zero_add] at h1'
      have h2 := (K.dv 1 0).map_add (K.obj 1 0).zero (K.obj 1 0).zero
      rw [(K.obj 1 0).zero_add] at h2
      have h2' := congrArg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun (K.obj 1 0).zero))) h2
      rw [(K.obj 1 1).add_left_neg, ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_left_neg, (K.obj 1 1).zero_add] at h2'
      rw [← h1', ← h2']
    dv01_eq := by
      have h := (K.dv 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
      rw [(K.obj 0 1).zero_add] at h
      have h2 := congrArg ((K.obj 0 2).add ((K.obj 0 2).neg ((K.dv 0 1).toFun (K.obj 0 1).zero))) h
      rw [(K.obj 0 2).add_left_neg, ← (K.obj 0 2).add_assoc, (K.obj 0 2).add_left_neg, (K.obj 0 2).zero_add] at h2
      exact h2.symm
  }

private def negH1Tot (K : FirstQuadBicomplex) : H1Tot K → H1Tot K :=
  Quot.lift
    (fun z => Quot.mk _ {
      x10 := (K.obj 1 0).neg z.x10
      x01 := (K.obj 0 1).neg z.x01
      dh10_eq := by rw [hom_map_neg, z.dh10_eq, ab_neg_zero]
      cross_eq := by rw [hom_map_neg, hom_map_neg, z.cross_eq]
      dv01_eq := by rw [hom_map_neg, z.dv01_eq, ab_neg_zero]
    })
    (fun _ _ ⟨a, ha1, ha2⟩ => Quot.sound ⟨(K.obj 0 0).neg a, by
      simp only
      rw [ha1, ab_neg_add, hom_map_neg], by
      simp only
      rw [ha2, ab_neg_add, hom_map_neg]⟩)

private theorem addH1Tot_assoc (K : FirstQuadBicomplex) (a b c : H1Tot K) :
    addH1Tot K (addH1Tot K a b) c = addH1Tot K a (addH1Tot K b c) := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      induction c using Quot.ind with
      | _ z =>
        refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
        · simp only
          rw [hom_map_zero, (K.obj 1 0).add_zero, (K.obj 1 0).add_assoc]
        · simp only
          rw [hom_map_zero, (K.obj 0 1).add_zero, (K.obj 0 1).add_assoc]

private theorem addH1Tot_zero_right (K : FirstQuadBicomplex) (a : H1Tot K) :
    addH1Tot K a (zeroH1Tot K) = a := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · simp only
      rw [hom_map_zero, (K.obj 1 0).add_zero, (K.obj 1 0).add_zero]
    · simp only
      rw [hom_map_zero, (K.obj 0 1).add_zero, (K.obj 0 1).add_zero]

private theorem addH1Tot_right_neg (K : FirstQuadBicomplex) (a : H1Tot K) :
    addH1Tot K a (negH1Tot K a) = zeroH1Tot K := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · simp only
      rw [hom_map_zero, (K.obj 1 0).add_zero, ab_add_right_neg]
    · simp only
      rw [hom_map_zero, (K.obj 0 1).add_zero, ab_add_right_neg]

private theorem addH1Tot_left_neg (K : FirstQuadBicomplex) (a : H1Tot K) :
    addH1Tot K (negH1Tot K a) a = zeroH1Tot K := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · simp only
      rw [hom_map_zero, (K.obj 1 0).add_zero, (K.obj 1 0).add_left_neg]
    · simp only
      rw [hom_map_zero, (K.obj 0 1).add_zero, (K.obj 0 1).add_left_neg]

private theorem addH1Tot_zero_left (K : FirstQuadBicomplex) (a : H1Tot K) :
    addH1Tot K (zeroH1Tot K) a = a := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · simp only
      rw [hom_map_zero, (K.obj 1 0).zero_add, (K.obj 1 0).add_zero]
    · simp only
      rw [hom_map_zero, (K.obj 0 1).zero_add, (K.obj 0 1).add_zero]

private theorem addE2_10_zero_right (K : FirstQuadBicomplex) (a : E2_10 K) :
    addE2_10 K a (zeroE2_10 K) = a := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, hom_map_zero (K.dv 0 0), ?_⟩
    simp only
    rw [hom_map_zero, (K.obj 1 0).add_zero, (K.obj 1 0).add_zero]

private theorem addE2_10_zero_left (K : FirstQuadBicomplex) (a : E2_10 K) :
    addE2_10 K (zeroE2_10 K) a = a := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, hom_map_zero (K.dv 0 0), ?_⟩
    simp only
    rw [hom_map_zero, (K.obj 1 0).zero_add, (K.obj 1 0).add_zero]

private theorem addE2_01_zero_right (K : FirstQuadBicomplex) (a : E2_01 K) :
    addE2_01 K a (zeroE2_01 K) = a := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
    simp only
    rw [hom_map_zero, (K.obj 0 1).add_zero, (K.obj 0 1).add_zero]

private theorem addE2_01_zero_left (K : FirstQuadBicomplex) (a : E2_01 K) :
    addE2_01 K (zeroE2_01 K) a = a := by
  induction a using Quot.ind with
  | _ x =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
    simp only
    rw [hom_map_zero, (K.obj 0 1).zero_add, (K.obj 0 1).add_zero]

private theorem inf1_zero (K : FirstQuadBicomplex) :
    inf1 K (zeroE2_10 K) = zeroH1Tot K := by
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
  · simp only
    rw [hom_map_zero, (K.obj 1 0).add_zero]
  · simp only
    rw [hom_map_zero, (K.obj 0 1).add_zero]

private theorem inf2_zero (K : FirstQuadBicomplex) :
    inf2 K (zeroE2_20 K) = zeroH2Tot K := by
  refine Quot.sound ⟨(K.obj 1 0).zero, (K.obj 0 1).zero, ?_, ?_, ?_⟩
  · simp only
    rw [hom_map_zero, (K.obj 2 0).add_zero]
  · simp only
    rw [hom_map_zero, hom_map_zero, ab_neg_zero, (K.obj 1 1).zero_add, (K.obj 1 1).add_zero]
  · simp only
    rw [hom_map_zero, (K.obj 0 2).add_zero]

/-! ### 4. Part 1: Five-Term Exact Sequence for Any First-Quadrant Bicomplex -/

private theorem inf1_injective (K : FirstQuadBicomplex) :
    ∀ x y : E2_10 K, inf1 K x = inf1 K y → x = y := by
  intro x y h
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      obtain ⟨a, ha1, ha2⟩ := b1TotRel_of_eq K h
      simp only at ha1 ha2
      rw [(K.obj 0 1).zero_add] at ha2
      exact Quot.sound ⟨a, ha2.symm, ha1⟩

private theorem inf1_add (K : FirstQuadBicomplex) :
    ∀ x y : E2_10 K, inf1 K (addE2_10 K x y) = addH1Tot K (inf1 K x) (inf1 K y) := by
  intro x y
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
      · simp only
        rw [hom_map_zero, (K.obj 1 0).add_zero]
      · simp only
        rw [hom_map_zero, (K.obj 0 1).zero_add]

private theorem edge_add (K : FirstQuadBicomplex) :
    ∀ x y : H1Tot K, edge K (addH1Tot K x y) = addE2_01 K (edge K x) (edge K y) := by
  intro x y
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
      simp only
      rw [hom_map_zero, (K.obj 0 1).add_zero]

private theorem edge_eq_zero_iff (K : FirstQuadBicomplex) :
    ∀ x : H1Tot K, edge K x = zeroE2_01 K ↔ ∃ y : E2_10 K, inf1 K y = x := by
  intro x
  induction x using Quot.ind with
  | _ z =>
    constructor
    · intro h
      obtain ⟨a, ha⟩ := bE2_01Rel_of_eq K h
      simp only at ha
      let yz : Z_E2_10 K := {
        val := (K.obj 1 0).add z.x10 ((K.dh 0 0).toFun a)
        dv_eq := by
          rw [(K.dv 1 0).map_add, ← z.cross_eq, ← K.dh_dv 0 0 a, ← (K.dh 0 1).map_add,
              ← ha, hom_map_zero]
        dh_eq := by
          rw [(K.dh 1 0).map_add, z.dh10_eq, K.dh_dh 0 0 a, (K.obj 2 0).zero_add]
      }
      refine ⟨Quot.mk _ yz, ?_⟩
      refine Quot.sound ⟨(K.obj 0 0).neg a, ?_, ?_⟩
      · simp only [yz]
        rw [hom_map_neg, (K.obj 1 0).add_assoc, ab_add_right_neg, (K.obj 1 0).add_zero]
      · simp only
        rw [hom_map_neg, (K.obj 0 1).zero_add]
        have h' := ab_eq_add_of_eq_add_neg (K.obj 0 1) ha
        rw [(K.obj 0 1).zero_add] at h'
        exact h'
    · rintro ⟨y, hy⟩
      induction y using Quot.ind with
      | _ u =>
        rw [← hy]
        refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
        simp only
        rw [hom_map_zero, (K.obj 0 1).add_zero]

private theorem d2Rel_total_unique (K : FirstQuadBicomplex) :
    ∀ z : E2_01 K, ∃ w : E2_20 K, d2Rel K z w ∧ ∀ w' : E2_20 K, d2Rel K z w' → w' = w := by
  intro z
  induction z using Quot.ind with
  | _ x01 =>
    obtain ⟨x10, hx10⟩ := x01.dh_in_im_dv
    let x20 : Z_E2_20 K := {
      val := (K.dh 1 0).toFun x10
      dv_eq := by rw [← K.dh_dv 1 0 x10, hx10, K.dh_dh 0 1 x01.val]
      dh_eq := K.dh_dh 1 0 x10
    }
    refine ⟨Quot.mk _ x20, ⟨x01, x10, x20, rfl, rfl, hx10, rfl⟩, ?_⟩
    intro w' ⟨x01', x10', x20', hz', hw', hx10', hx20'⟩
    obtain ⟨a00, ha00⟩ := bE2_01Rel_of_eq K hz'
    let a10 := (K.obj 1 0).add x10 ((K.obj 1 0).neg ((K.obj 1 0).add x10' ((K.obj 1 0).neg ((K.dh 0 0).toFun a00))))
    have hdv_a10 : (K.dv 1 0).toFun a10 = (K.obj 1 1).zero := by
      simp only [a10]
      rw [(K.dv 1 0).map_add, hom_map_neg, (K.dv 1 0).map_add, hom_map_neg,
          hx10, hx10', ← K.dh_dv 0 0 a00, ha00, (K.dh 0 1).map_add,
          (K.obj 1 1).add_assoc, ab_add_right_neg, (K.obj 1 1).add_zero, ab_add_right_neg]
    have hdh_a10 : x20.val = (K.obj 2 0).add x20'.val ((K.dh 1 0).toFun a10) := by
      simp only [a10, x20]
      rw [(K.dh 1 0).map_add, hom_map_neg, (K.dh 1 0).map_add, hom_map_neg,
          K.dh_dh 0 0 a00, ab_neg_zero, (K.obj 2 0).add_zero, hx20',
          (K.obj 2 0).add_comm ((K.dh 1 0).toFun x10),
          ← (K.obj 2 0).add_assoc, ab_add_right_neg, (K.obj 2 0).zero_add]
    rw [hw']
    exact Quot.sound ⟨a10, hdv_a10, hdh_a10⟩

private theorem d2Rel_add (K : FirstQuadBicomplex) :
    ∀ z1 z2 : E2_01 K, ∀ w1 w2 : E2_20 K,
      d2Rel K z1 w1 → d2Rel K z2 w2 → d2Rel K (addE2_01 K z1 z2) (addE2_20 K w1 w2) := by
  intro z1 z2 w1 w2 ⟨x01_1, x10_1, x20_1, hz1, hw1, h1, hw1_val⟩
    ⟨x01_2, x10_2, x20_2, hz2, hw2, h2, hw2_val⟩
  subst hz1; subst hw1; subst hz2; subst hw2
  let x01_sum : Z_E2_01 K := {
    val := (K.obj 0 1).add x01_1.val x01_2.val
    dv_eq := by rw [(K.dv 0 1).map_add, x01_1.dv_eq, x01_2.dv_eq, (K.obj 0 2).zero_add]
    dh_in_im_dv := ⟨(K.obj 1 0).add x10_1 x10_2, by
      rw [(K.dv 1 0).map_add, (K.dh 0 1).map_add, h1, h2]⟩
  }
  let x20_sum : Z_E2_20 K := {
    val := (K.obj 2 0).add x20_1.val x20_2.val
    dv_eq := by rw [(K.dv 2 0).map_add, x20_1.dv_eq, x20_2.dv_eq, (K.obj 2 1).zero_add]
    dh_eq := by rw [(K.dh 2 0).map_add, x20_1.dh_eq, x20_2.dh_eq, (K.obj 3 0).zero_add]
  }
  refine ⟨x01_sum, (K.obj 1 0).add x10_1 x10_2, x20_sum, rfl, rfl, ?_, ?_⟩
  · simp only [x01_sum]
    rw [(K.dv 1 0).map_add, (K.dh 0 1).map_add, h1, h2]
  · simp only [x20_sum]
    rw [(K.dh 1 0).map_add, hw1_val, hw2_val]

private theorem d2Rel_zero_iff (K : FirstQuadBicomplex) :
    ∀ z : E2_01 K, d2Rel K z (zeroE2_20 K) ↔ ∃ x : H1Tot K, edge K x = z := by
  intro z
  constructor
  · rintro ⟨x01, x10, x20, hz, hw, hx10, hx20⟩
    obtain ⟨a10, hdv_a10, ha10⟩ := bE2_20Rel_of_eq K hw.symm
    simp only at ha10
    let y10 := (K.obj 1 0).add x10 a10
    let ztot : Z1Tot K := {
      x10 := y10
      x01 := x01.val
      dh10_eq := by
        simp only [y10]
        rw [(K.dh 1 0).map_add, ← hx20, ← ha10]
      cross_eq := by
        simp only [y10]
        rw [(K.dv 1 0).map_add, hx10, hdv_a10, (K.obj 1 1).add_zero]
      dv01_eq := x01.dv_eq
    }
    refine ⟨Quot.mk _ ztot, ?_⟩
    rw [hz]
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
    simp only [ztot]
    rw [hom_map_zero, (K.obj 0 1).add_zero]
  · rintro ⟨x, hx⟩
    induction x using Quot.ind with
    | _ ztot =>
      let x01 : Z_E2_01 K := {
        val := ztot.x01
        dv_eq := ztot.dv01_eq
        dh_in_im_dv := ⟨ztot.x10, ztot.cross_eq.symm⟩
      }
      refine ⟨x01, ztot.x10, {
        val := (K.obj 2 0).zero
        dv_eq := hom_map_zero (K.dv 2 0)
        dh_eq := hom_map_zero (K.dh 2 0)
      }, hx.symm, rfl, ztot.cross_eq.symm, ztot.dh10_eq.symm⟩

private theorem inf2_eq_zero_iff (K : FirstQuadBicomplex) :
    ∀ w : E2_20 K, inf2 K w = zeroH2Tot K ↔ ∃ z : E2_01 K, d2Rel K z w := by
  intro w
  induction w using Quot.ind with
  | _ x20 =>
    constructor
    · intro h
      obtain ⟨a10, a01, h20, h11, h02⟩ := b2TotRel_of_eq K h
      simp only at h20 h11 h02
      rw [(K.obj 0 2).zero_add] at h02
      rw [(K.obj 1 1).zero_add] at h11
      have hdv01 : (K.dv 0 1).toFun ((K.obj 0 1).neg a01) = (K.obj 0 2).zero := by
        rw [hom_map_neg, ← h02, ab_neg_zero]
      have hcross : (K.dv 1 0).toFun ((K.obj 1 0).neg a10) =
          (K.dh 0 1).toFun ((K.obj 0 1).neg a01) := by
        rw [hom_map_neg, hom_map_neg]
        have h11' : (K.obj 1 1).add ((K.dh 0 1).toFun a01) ((K.obj 1 1).neg ((K.dv 1 0).toFun a10)) =
            (K.obj 1 1).zero := by
          rw [(K.obj 1 1).add_comm]
          exact h11.symm
        have heq := (ab_sub_eq_zero_iff (K.obj 1 1) _ _).mp h11'
        rw [heq]
      have hx20_eq : x20.val = (K.dh 1 0).toFun ((K.obj 1 0).neg a10) := by
        rw [hom_map_neg]
        have h20' := ab_eq_add_of_eq_add_neg (K.obj 2 0) h20
        rw [(K.obj 2 0).zero_add] at h20'
        exact h20'
      let x01 : Z_E2_01 K := {
        val := (K.obj 0 1).neg a01
        dv_eq := hdv01
        dh_in_im_dv := ⟨(K.obj 1 0).neg a10, hcross⟩
      }
      exact ⟨Quot.mk _ x01, x01, (K.obj 1 0).neg a10, x20, rfl, rfl, hcross, hx20_eq⟩
    · rintro ⟨z, x01, x10, x20', _, hw, hx10, hx20'⟩
      obtain ⟨b10, hdv_b10, hb10⟩ := bE2_20Rel_of_eq K hw
      let a10 := (K.obj 1 0).add ((K.obj 1 0).neg x10) b10
      let a01 := (K.obj 0 1).neg x01.val
      refine Quot.sound ⟨a10, a01, ?_, ?_, ?_⟩
      · simp only [a10]
        rw [(K.dh 1 0).map_add, hom_map_neg, ← hx20', (K.obj 2 0).add_comm ((K.obj 2 0).neg x20'.val),
            ← (K.obj 2 0).add_assoc, ← hb10, ab_add_right_neg]
      · simp only [a10, a01]
        rw [(K.dv 1 0).map_add, hom_map_neg, hdv_b10, (K.obj 1 1).add_zero, ab_neg_neg,
            hom_map_neg, hx10, ab_add_right_neg, (K.obj 1 1).zero_add]
      · simp only [a01]
        rw [hom_map_neg, x01.dv_eq, ab_neg_zero, (K.obj 0 2).zero_add]

/-! ### 5. Part 2: Section-Induced Vanishing of `d_2^{0,1}` and Canonical Splitting -/

private theorem eStar2_inf2 {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    ∀ w : E2_20 K, eStar2 R (inf2 K w) = w := by
  intro w
  induction w using Quot.ind with
  | _ x20 =>
    refine Quot.sound ⟨(K.obj 1 0).zero, hom_map_zero (K.dv 1 0), ?_⟩
    simp only
    rw [R.e2_retr x20, hom_map_zero, (K.obj 2 0).add_zero]

private theorem inf2_injective_of_section {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    ∀ w1 w2 : E2_20 K, inf2 K w1 = inf2 K w2 → w1 = w2 := by
  intro w1 w2 h
  have h1 := congrArg (eStar2 R) h
  rw [eStar2_inf2 R w1, eStar2_inf2 R w2] at h1
  exact h1

private theorem d2Rel_zero_of_section {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    ∀ z : E2_01 K, d2Rel K z (zeroE2_20 K) := by
  intro z
  obtain ⟨w, hzw, _⟩ := d2Rel_total_unique K z
  have hinf : inf2 K w = zeroH2Tot K := (inf2_eq_zero_iff K w).mpr ⟨z, hzw⟩
  have hw : w = zeroE2_20 K :=
    inf2_injective_of_section R w (zeroE2_20 K) (by rw [hinf, inf2_zero])
  rw [← hw]
  exact hzw

private theorem edge_surjective_of_section {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    ∀ z : E2_01 K, ∃ x : H1Tot K, edge K x = z := by
  intro z
  exact (d2Rel_zero_iff K z).mp (d2Rel_zero_of_section R z)

private theorem eStar1_inf1 {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    ∀ y : E2_10 K, eStar1 R (inf1 K y) = y := by
  intro y
  induction y using Quot.ind with
  | _ x10 =>
    refine Quot.sound ⟨(K.obj 0 0).zero, hom_map_zero (K.dv 0 0), ?_⟩
    simp only
    rw [R.e1_retr x10, hom_map_zero, (K.obj 1 0).add_zero]

private theorem eStar1_add {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    ∀ x y : H1Tot K, eStar1 R (addH1Tot K x y) = addE2_10 K (eStar1 R x) (eStar1 R y) := by
  intro x y
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      refine Quot.sound ⟨(K.obj 0 0).zero, hom_map_zero (K.dv 0 0), ?_⟩
      simp only
      rw [R.e1_add (u.x10, u.x01) (v.x10, v.x01), hom_map_zero, (K.obj 1 0).add_zero]

private theorem unique_normalized_lift {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    ∀ z : E2_01 K, ∃ x : H1Tot K,
      edge K x = z ∧ eStar1 R x = zeroE2_10 K ∧
      ∀ x' : H1Tot K, edge K x' = z → eStar1 R x' = zeroE2_10 K → x' = x := by
  intro z
  obtain ⟨x0, hx0⟩ := edge_surjective_of_section R z
  let y0 := eStar1 R x0
  let x := addH1Tot K x0 (negH1Tot K (inf1 K y0))
  have hedge_neg : edge K (negH1Tot K (inf1 K y0)) = zeroE2_01 K := by
    induction y0 using Quot.ind with
    | _ u =>
      refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
      simp only
      rw [hom_map_zero, ab_neg_zero, (K.obj 0 1).zero_add]
  have hx_edge : edge K x = z := by
    simp only [x]
    rw [edge_add, hx0, hedge_neg, addE2_01_zero_right]
  have hx_split : eStar1 R x = zeroE2_10 K := by
    have h1 : addE2_10 K (eStar1 R x) y0 = y0 := by
      have hsum : addH1Tot K x (inf1 K y0) = x0 := by
        simp only [x]
        rw [addH1Tot_assoc, addH1Tot_left_neg, addH1Tot_zero_right]
      calc addE2_10 K (eStar1 R x) y0
          = addE2_10 K (eStar1 R x) (eStar1 R (inf1 K y0)) := by rw [eStar1_inf1]
        _ = eStar1 R (addH1Tot K x (inf1 K y0)) := (eStar1_add R x (inf1 K y0)).symm
        _ = eStar1 R x0 := by rw [hsum]
        _ = y0 := rfl
    have h2 : inf1 K (addE2_10 K (eStar1 R x) y0) = inf1 K y0 := congrArg (inf1 K) h1
    rw [inf1_add] at h2
    have h3 : addH1Tot K (addH1Tot K (inf1 K (eStar1 R x)) (inf1 K y0)) (negH1Tot K (inf1 K y0)) =
        addH1Tot K (inf1 K y0) (negH1Tot K (inf1 K y0)) :=
      congrArg (fun t => addH1Tot K t (negH1Tot K (inf1 K y0))) h2
    rw [addH1Tot_assoc, addH1Tot_right_neg, addH1Tot_zero_right, ← inf1_zero K] at h3
    exact inf1_injective K _ _ h3
  refine ⟨x, hx_edge, hx_split, ?_⟩
  intro x' hx'_edge hx'_split
  let diff := addH1Tot K x' (negH1Tot K x)
  have hdiff_edge : edge K diff = zeroE2_01 K := by
    have hsum : addH1Tot K diff x = x' := by
      simp only [diff]
      rw [addH1Tot_assoc, addH1Tot_left_neg, addH1Tot_zero_right]
    have h1 : addE2_01 K (edge K diff) z = z := by
      calc addE2_01 K (edge K diff) z
          = addE2_01 K (edge K diff) (edge K x) := by rw [hx_edge]
        _ = edge K (addH1Tot K diff x) := (edge_add K diff x).symm
        _ = edge K x' := by rw [hsum]
        _ = z := hx'_edge
    have h2 : addE2_01 K (edge K diff) (edge K x) = addE2_01 K (zeroE2_01 K) (edge K x) := by
      rw [hx_edge, h1, addE2_01_zero_left]
    -- cancel edge K x using representatives
    revert h2
    induction diff using Quot.ind with
    | _ d =>
      induction x using Quot.ind with
      | _ u =>
        intro h2
        obtain ⟨a, ha⟩ := bE2_01Rel_of_eq K h2
        simp only at ha
        rw [(K.obj 0 1).zero_add] at ha
        have ha' : (K.obj 0 1).zero = (K.obj 0 1).add d.x01 ((K.dv 0 0).toFun a) := by
          apply ab_add_left_cancel (K.obj 0 1) (a := u.x01)
          rw [(K.obj 0 1).add_zero, (K.obj 0 1).add_comm u.x01, (K.obj 0 1).add_assoc,
              (K.obj 0 1).add_comm ((K.dv 0 0).toFun a) u.x01, ← (K.obj 0 1).add_assoc]
          exact ha
        exact Quot.sound ⟨a, ha'⟩
  obtain ⟨y, hy⟩ := (edge_eq_zero_iff K diff).mp hdiff_edge
  have hy_zero : y = zeroE2_10 K := by
    have hsum : addH1Tot K diff x = x' := by
      simp only [diff]
      rw [addH1Tot_assoc, addH1Tot_left_neg, addH1Tot_zero_right]
    have h1 := congrArg (eStar1 R) hsum
    rw [eStar1_add, ← hy, eStar1_inf1, hx_split, hx'_split, addE2_10_zero_right] at h1
    exact h1
  have hdiff_zero : diff = zeroH1Tot K := by
    rw [← hy, hy_zero, inf1_zero]
  calc x' = addH1Tot K diff x := by
            simp only [diff]
            rw [addH1Tot_assoc, addH1Tot_left_neg, addH1Tot_zero_right]
       _ = addH1Tot K (zeroH1Tot K) x := by rw [hdiff_zero]
       _ = x := addH1Tot_zero_left K x

/-! ### 6. Part 3: Transport to the Elliptic Curve Leray Short Exact Sequence -/

private theorem map_zero_of_add {A : Type} {zA : A} {addA : A → A → A}
    (hzA : addA zA zA = zA) (B : AbGroup) (f : A → B.carrier)
    (hf : ∀ x y, f (addA x y) = B.add (f x) (f y)) :
    f zA = B.zero := by
  have h := hf zA zA
  rw [hzA] at h
  apply ab_add_left_cancel B (a := f zA)
  rw [B.add_zero]
  exact h.symm

private theorem elliptic_leray_exact_and_split (D : EllipticLerayData) :
    (∀ x y : D.Ext1_S_H.carrier, ellipticInf D x = ellipticInf D y → x = y) ∧
    (∀ x y : D.Ext1_S_H.carrier,
      ellipticInf D (D.Ext1_S_H.add x y) = D.Ext1_G_piH.add (ellipticInf D x) (ellipticInf D y)) ∧
    (∀ x y : D.Ext1_G_piH.carrier,
      ellipticEdge D (D.Ext1_G_piH.add x y) = D.Hom_S_Hdual_H.add (ellipticEdge D x) (ellipticEdge D y)) ∧
    (∀ x : D.Ext1_G_piH.carrier,
      ellipticEdge D x = D.Hom_S_Hdual_H.zero ↔ ∃ y : D.Ext1_S_H.carrier, ellipticInf D y = x) ∧
    (∀ u : D.Hom_S_Hdual_H.carrier, ∃ x : D.Ext1_G_piH.carrier, ellipticEdge D x = u) ∧
    (∀ y : D.Ext1_S_H.carrier, ellipticSplit D (ellipticInf D y) = y) ∧
    (∀ u : D.Hom_S_Hdual_H.carrier, ∃ x : D.Ext1_G_piH.carrier,
      ellipticEdge D x = u ∧ ellipticSplit D x = D.Ext1_S_H.zero ∧
      ∀ x' : D.Ext1_G_piH.carrier,
        ellipticEdge D x' = u → ellipticSplit D x' = D.Ext1_S_H.zero → x' = x) := by
  have hS_zero : D.E2_10_to_Ext1S (zeroE2_10 D.K) = D.Ext1_S_H.zero :=
    map_zero_of_add (addE2_10_zero_left D.K (zeroE2_10 D.K)) D.Ext1_S_H
      D.E2_10_to_Ext1S D.E2_10_map_add
  have hH_zero : D.E2_01_to_HomS (zeroE2_01 D.K) = D.Hom_S_Hdual_H.zero :=
    map_zero_of_add (addE2_01_zero_left D.K (zeroE2_01 D.K)) D.Hom_S_Hdual_H
      D.E2_01_to_HomS D.E2_01_map_add
  have hS_inv_add : ∀ a b,
      D.Ext1S_to_E2_10 (D.Ext1_S_H.add a b) = addE2_10 D.K (D.Ext1S_to_E2_10 a) (D.Ext1S_to_E2_10 b) := by
    intro a b
    have h := congrArg D.Ext1S_to_E2_10 (D.E2_10_map_add (D.Ext1S_to_E2_10 a) (D.Ext1S_to_E2_10 b))
    rw [D.E2_10_left_inv, D.E2_10_right_inv, D.E2_10_right_inv] at h
    exact h.symm
  have hG_inv_add : ∀ a b,
      D.Ext1G_to_H1Tot (D.Ext1_G_piH.add a b) = addH1Tot D.K (D.Ext1G_to_H1Tot a) (D.Ext1G_to_H1Tot b) := by
    intro a b
    have h := congrArg D.Ext1G_to_H1Tot (D.H1Tot_map_add (D.Ext1G_to_H1Tot a) (D.Ext1G_to_H1Tot b))
    rw [D.H1Tot_left_inv, D.H1Tot_right_inv, D.H1Tot_right_inv] at h
    exact h.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [ellipticInf] at h
    have h1 := congrArg D.Ext1G_to_H1Tot h
    rw [D.H1Tot_left_inv, D.H1Tot_left_inv] at h1
    have h2 := inf1_injective D.K _ _ h1
    have h3 := congrArg D.E2_10_to_Ext1S h2
    rw [D.E2_10_right_inv, D.E2_10_right_inv] at h3
    exact h3
  · intro x y
    simp only [ellipticInf]
    rw [hS_inv_add, inf1_add, D.H1Tot_map_add]
  · intro x y
    simp only [ellipticEdge]
    rw [hG_inv_add, edge_add, D.E2_01_map_add]
  · intro x
    simp only [ellipticEdge, ellipticInf]
    constructor
    · intro h
      have h1 := congrArg D.HomS_to_E2_01 (h.trans hH_zero.symm)
      rw [D.E2_01_left_inv, D.E2_01_left_inv] at h1
      obtain ⟨y0, hy0⟩ := (edge_eq_zero_iff D.K (D.Ext1G_to_H1Tot x)).mp h1
      refine ⟨D.E2_10_to_Ext1S y0, ?_⟩
      rw [D.E2_10_left_inv, hy0, D.H1Tot_right_inv]
    · rintro ⟨y, hy⟩
      rw [← hy, D.H1Tot_left_inv]
      have h0 : edge D.K (inf1 D.K (D.Ext1S_to_E2_10 y)) = zeroE2_01 D.K :=
        (edge_eq_zero_iff D.K _).mpr ⟨D.Ext1S_to_E2_10 y, rfl⟩
      rw [h0, hH_zero]
  · intro u
    obtain ⟨x0, hx0⟩ := edge_surjective_of_section D.sectionRetr (D.HomS_to_E2_01 u)
    refine ⟨D.H1Tot_to_Ext1G x0, ?_⟩
    simp only [ellipticEdge]
    rw [D.H1Tot_left_inv, hx0, D.E2_01_right_inv]
  · intro y
    simp only [ellipticSplit, ellipticInf]
    rw [D.H1Tot_left_inv, eStar1_inf1, D.E2_10_right_inv]
  · intro u
    obtain ⟨x0, hx0_edge, hx0_split, hx0_uniq⟩ :=
      unique_normalized_lift D.sectionRetr (D.HomS_to_E2_01 u)
    refine ⟨D.H1Tot_to_Ext1G x0, ?_, ?_, ?_⟩
    · simp only [ellipticEdge]
      rw [D.H1Tot_left_inv, hx0_edge, D.E2_01_right_inv]
    · simp only [ellipticSplit]
      rw [D.H1Tot_left_inv, hx0_split, hS_zero]
    · intro x' hx'_edge hx'_split
      simp only [ellipticEdge, ellipticSplit] at hx'_edge hx'_split
      have he1 : edge D.K (D.Ext1G_to_H1Tot x') = D.HomS_to_E2_01 u := by
        have h := congrArg D.HomS_to_E2_01 hx'_edge
        rw [D.E2_01_left_inv] at h
        exact h
      have hs1 : eStar1 D.sectionRetr (D.Ext1G_to_H1Tot x') = zeroE2_10 D.K := by
        have h := congrArg D.Ext1S_to_E2_10 (hx'_split.trans hS_zero.symm)
        rw [D.E2_10_left_inv, D.E2_10_left_inv] at h
        exact h
      have heq := hx0_uniq (D.Ext1G_to_H1Tot x') he1 hs1
      have hfinal := congrArg D.H1Tot_to_Ext1G heq
      rw [D.H1Tot_right_inv] at hfinal
      exact hfinal

/-! ### 7. Part 4: Concrete Split Witness (`ellipticProductBicomplex`) -/

private def ellipticProductSection : SectionRetraction ellipticProductBicomplex where
  e0 a := a
  e1 x := x.1
  e2 x := x.1
  e0_dv _ := rfl
  e1_dv _ := rfl
  e2_dv _ := rfl
  e1_add _ _ := rfl
  e2_add _ _ := rfl
  e1_dh_of_cocycle _ := rfl
  e2_dh_of_cocycle _ := rfl
  e1_d0 _ := rfl
  e2_d1 _ _ := rfl
  e1_retr _ := rfl
  e2_retr _ := rfl

private theorem elliptic_product_witness :
    Nonempty (SectionRetraction ellipticProductBicomplex) ∧
    (∃ y : E2_10 ellipticProductBicomplex, y ≠ zeroE2_10 ellipticProductBicomplex) ∧
    (∃ z1 z2 : E2_01 ellipticProductBicomplex,
      z1 ≠ zeroE2_01 ellipticProductBicomplex ∧
      z2 ≠ zeroE2_01 ellipticProductBicomplex ∧
      z1 ≠ z2) ∧
    (∃ w : E2_20 ellipticProductBicomplex, w ≠ zeroE2_20 ellipticProductBicomplex) := by
  refine ⟨⟨ellipticProductSection⟩, ?_, ?_, ?_⟩
  · refine ⟨Quot.mk _ { val := (1 : Int), dv_eq := rfl, dh_eq := rfl }, ?_⟩
    intro h
    obtain ⟨_, _, ha⟩ := bE2_10Rel_of_eq ellipticProductBicomplex h
    change (0 : Int) = (1 : Int) + (0 : Int) at ha
    omega
  · let z1 : Z_E2_01 ellipticProductBicomplex :=
      { val := ((1 : Int), (0 : Int)), dv_eq := rfl, dh_in_im_dv := ⟨(0 : Int), rfl⟩ }
    let z2 : Z_E2_01 ellipticProductBicomplex :=
      { val := ((0 : Int), (1 : Int)), dv_eq := rfl, dh_in_im_dv := ⟨(0 : Int), rfl⟩ }
    refine ⟨Quot.mk _ z1, Quot.mk _ z2, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨_, ha⟩ := bE2_01Rel_of_eq ellipticProductBicomplex h
      have h1 := congrArg Prod.fst ha
      change (0 : Int) = (1 : Int) + (0 : Int) at h1
      omega
    · intro h
      obtain ⟨_, ha⟩ := bE2_01Rel_of_eq ellipticProductBicomplex h
      have h2 := congrArg Prod.snd ha
      change (0 : Int) = (1 : Int) + (0 : Int) at h2
      omega
    · intro h
      obtain ⟨_, ha⟩ := bE2_01Rel_of_eq ellipticProductBicomplex h
      have h1 := congrArg Prod.fst ha
      change (0 : Int) = (1 : Int) + (0 : Int) at h1
      omega
  · refine ⟨Quot.mk _ { val := (1 : Int), dv_eq := rfl, dh_eq := rfl }, ?_⟩
    intro h
    obtain ⟨_, _, ha⟩ := bE2_20Rel_of_eq ellipticProductBicomplex h
    change (0 : Int) = (1 : Int) + (0 : Int) at ha
    omega

/-! ### 8. Part 5: Concrete Non-Split Witness Without Section (`twistedBicomplex`) -/

private theorem twisted_witness :
    (∃ (z : E2_01 twistedBicomplex) (w : E2_20 twistedBicomplex),
      d2Rel twistedBicomplex z w ∧
      w ≠ zeroE2_20 twistedBicomplex ∧
      ∀ x : H1Tot twistedBicomplex, edge twistedBicomplex x ≠ z) ∧
    (SectionRetraction twistedBicomplex → False) := by
  let x01 : Z_E2_01 twistedBicomplex :=
    { val := (1 : Int), dv_eq := rfl, dh_in_im_dv := ⟨(1 : Int), rfl⟩ }
  let x20 : Z_E2_20 twistedBicomplex :=
    { val := (1 : Int), dv_eq := rfl, dh_eq := rfl }
  have hd2 : d2Rel twistedBicomplex (Quot.mk _ x01) (Quot.mk _ x20) :=
    ⟨x01, (1 : Int), x20, rfl, rfl, rfl, rfl⟩
  have hne : (Quot.mk _ x20 : E2_20 twistedBicomplex) ≠ zeroE2_20 twistedBicomplex := by
    intro h
    obtain ⟨a10, hdv, ha⟩ := bE2_20Rel_of_eq twistedBicomplex h
    let a : Int := a10
    have hdv' : a = 0 := hdv
    have ha' : (0 : Int) = 1 + a := ha
    omega
  have hnot_zero : ¬ d2Rel twistedBicomplex (Quot.mk _ x01) (zeroE2_20 twistedBicomplex) := by
    intro hz
    obtain ⟨w, _, huniq⟩ := d2Rel_total_unique twistedBicomplex (Quot.mk _ x01)
    have h1 := huniq (Quot.mk _ x20) hd2
    have h2 := huniq (zeroE2_20 twistedBicomplex) hz
    exact hne (h1.trans h2.symm)
  refine ⟨⟨Quot.mk _ x01, Quot.mk _ x20, hd2, hne, ?_⟩, ?_⟩
  · intro x hx
    exact hnot_zero ((d2Rel_zero_iff twistedBicomplex (Quot.mk _ x01)).mpr ⟨x, hx⟩)
  · intro R
    exact hnot_zero (d2Rel_zero_of_section R (Quot.mk _ x01))

/-! ### 9. Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_299070.main := by
  refine ⟨?_, ?_, ?_, elliptic_product_witness, twisted_witness⟩
  · intro K
    exact ⟨inf1_injective K, inf1_add K, edge_add K, edge_eq_zero_iff K,
      d2Rel_total_unique K, d2Rel_add K, d2Rel_zero_iff K, inf2_eq_zero_iff K⟩
  · intro K R
    exact ⟨eStar2_inf2 R, inf2_injective_of_section R, d2Rel_zero_of_section R,
      edge_surjective_of_section R, eStar1_inf1 R, unique_normalized_lift R⟩
  · intro D
    exact elliptic_leray_exact_and_split D

