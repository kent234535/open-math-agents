import OMAStatements.S_mo_294406

open OMA.S_mo_294406

/-!
## Section 1: Commutative Ring & Finite Sum Infrastructure
-/

private theorem r_add_zero (R : CommRingData) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (R : CommRingData) (a : R.carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_mul_one (R : CommRingData) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (R : CommRingData) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_add_left_cancel (R : CommRingData) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_mul_zero (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply r_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, r_add_zero]

private theorem r_zero_mul (R : CommRingData) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_neg_unique (R : CommRingData) {a b : R.carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, R.add_neg]

private theorem r_neg_zero (R : CommRingData) : R.neg R.zero = R.zero :=
  (r_neg_unique R (R.zero_add R.zero)).symm

private theorem r_neg_neg (R : CommRingData) (a : R.carrier) : R.neg (R.neg a) = a :=
  (r_neg_unique R (r_neg_add R a)).symm

private theorem r_neg_add_distrib (R : CommRingData) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply (r_neg_unique R _).symm
  calc
    R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add a (R.add (R.add b (R.neg a)) (R.neg b)) := by rw [R.add_assoc, R.add_assoc]
    _ = R.add a (R.add (R.add (R.neg a) b) (R.neg b)) := by rw [R.add_comm b (R.neg a)]
    _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by rw [R.add_assoc]
    _ = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by rw [← R.add_assoc]
    _ = R.zero := by rw [R.add_neg, R.add_neg, R.zero_add]

private theorem r_mul_neg (R : CommRingData) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_neg_unique R
  rw [← R.left_distrib, R.add_neg, r_mul_zero]

private theorem r_neg_mul (R : CommRingData) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_sub_self (R : CommRingData) (a : R.carrier) : R.sub a a = R.zero :=
  R.add_neg a

private theorem r_sub_add_cancel (R : CommRingData) (a b : R.carrier) :
    R.add (R.sub a b) b = a := by
  simp only [CommRingData.sub]
  rw [R.add_assoc, r_neg_add, r_add_zero]

private theorem r_add_sub_cancel (R : CommRingData) (a b : R.carrier) :
    R.sub (R.add a b) b = a := by
  simp only [CommRingData.sub]
  rw [R.add_assoc, R.add_neg, r_add_zero]

private theorem r_sub_eq_iff (R : CommRingData) (a b c : R.carrier) :
    R.sub a b = c ↔ a = R.add c b := by
  constructor
  · intro h
    rw [← h, r_sub_add_cancel]
  · intro h
    rw [h, r_add_sub_cancel]

private theorem r_add_four (R : CommRingData) (a b c d : R.carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem hom_map_neg {R S : CommRingData} (φ : RingHomData R S) (a : R.carrier) :
    φ.toFun (R.neg a) = S.neg (φ.toFun a) := by
  apply r_neg_unique S
  rw [← φ.map_add, R.add_neg, φ.map_zero]

private theorem hom_map_sub {R S : CommRingData} (φ : RingHomData R S) (a b : R.carrier) :
    φ.toFun (R.sub a b) = S.sub (φ.toFun a) (φ.toFun b) := by
  simp only [CommRingData.sub]
  rw [φ.map_add, hom_map_neg]

/-!
## Section 2: `finSum`, Matrix-Vector Algebra, and Ideal Membership
-/

private theorem finSum_congr (R : CommRingData) :
    ∀ {n : Nat} {f g : Fin n → R.carrier}, (∀ i, f i = g i) → finSum R n f = finSum R n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr R (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero (R : CommRingData) :
    ∀ (n : Nat), finSum R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
      simp only [finSum, finSum_zero R n, R.zero_add]

private theorem finSum_add (R : CommRingData) :
    ∀ (n : Nat) (f g : Fin n → R.carrier),
      finSum R n (fun i => R.add (f i) (g i)) = R.add (finSum R n f) (finSum R n g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add R n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      exact r_add_four R _ _ _ _

private theorem finSum_neg (R : CommRingData) :
    ∀ (n : Nat) (f : Fin n → R.carrier),
      finSum R n (fun i => R.neg (f i)) = R.neg (finSum R n f)
  | 0, _ => (r_neg_zero R).symm
  | n + 1, f => by
      simp only [finSum]
      rw [finSum_neg R n (fun i => f i.castSucc), r_neg_add_distrib]

private theorem finSum_mul_left (R : CommRingData) (a : R.carrier) :
    ∀ (n : Nat) (f : Fin n → R.carrier),
      R.mul a (finSum R n f) = finSum R n (fun i => R.mul a (f i))
  | 0, _ => r_mul_zero R a
  | n + 1, f => by
      simp only [finSum]
      rw [R.left_distrib, finSum_mul_left R a n (fun i => f i.castSucc)]

private theorem finSum_mul_right (R : CommRingData) (a : R.carrier) (n : Nat)
    (f : Fin n → R.carrier) :
    R.mul (finSum R n f) a = finSum R n (fun i => R.mul (f i) a) := by
  rw [R.mul_comm, finSum_mul_left]
  exact finSum_congr R (fun i => R.mul_comm a (f i))

private theorem finSum_comm (R : CommRingData) :
    ∀ (m n : Nat) (f : Fin m → Fin n → R.carrier),
      finSum R m (fun i => finSum R n (fun j => f i j)) =
        finSum R n (fun j => finSum R m (fun i => f i j))
  | 0, n, _ => (finSum_zero R n).symm
  | m + 1, n, f => by
      simp only [finSum]
      rw [finSum_comm R m n (fun i j => f i.castSucc j)]
      exact (finSum_add R n (fun j => finSum R m (fun i => f i.castSucc j))
        (fun j => f (Fin.last m) j)).symm

private theorem map_finSum {R S : CommRingData} (φ : RingHomData R S) :
    ∀ (n : Nat) (f : Fin n → R.carrier),
      φ.toFun (finSum R n f) = finSum S n (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | n + 1, f => by
      simp only [finSum]
      rw [φ.map_add, map_finSum φ n (fun i => f i.castSucc)]

private theorem matVec_add_right (R : CommRingData) (c : Nat) (A : Mat R c) (u v : Vec R c) :
    matVec R c A (vecAdd R c u v) = vecAdd R c (matVec R c A u) (matVec R c A v) := by
  funext i
  simp only [matVec, vecAdd]
  rw [← finSum_add]
  exact finSum_congr R (fun j => R.left_distrib (A i j) (u j) (v j))

private theorem matVec_add_left (R : CommRingData) (c : Nat) (A B : Mat R c) (v : Vec R c) :
    matVec R c (matAdd R c A B) v = vecAdd R c (matVec R c A v) (matVec R c B v) := by
  funext i
  simp only [matVec, matAdd, vecAdd]
  rw [← finSum_add]
  exact finSum_congr R (fun j => r_right_distrib R (A i j) (B i j) (v j))

private theorem matVec_neg_right (R : CommRingData) (c : Nat) (A : Mat R c) (v : Vec R c) :
    matVec R c A (vecNeg R c v) = vecNeg R c (matVec R c A v) := by
  funext i
  simp only [matVec, vecNeg]
  rw [← finSum_neg]
  exact finSum_congr R (fun j => r_mul_neg R (A i j) (v j))

private theorem matVec_smul_left (R : CommRingData) (c : Nat) (a : R.carrier)
    (A : Mat R c) (v : Vec R c) :
    matVec R c (matSmul R c a A) v = vecSmul R c a (matVec R c A v) := by
  funext i
  simp only [matVec, matSmul, vecSmul]
  rw [finSum_mul_left]
  exact finSum_congr R (fun j => R.mul_assoc a (A i j) (v j))

private theorem matVec_smul_right (R : CommRingData) (c : Nat) (a : R.carrier)
    (A : Mat R c) (v : Vec R c) :
    matVec R c A (vecSmul R c a v) = vecSmul R c a (matVec R c A v) := by
  funext i
  simp only [matVec, vecSmul]
  rw [finSum_mul_left]
  refine finSum_congr R (fun j => ?_)
  rw [← R.mul_assoc, R.mul_comm (A i j) a, R.mul_assoc]

private theorem matVec_matMul (R : CommRingData) (c : Nat) (A B : Mat R c) (v : Vec R c) :
    matVec R c (matMul R c A B) v = matVec R c A (matVec R c B v) := by
  funext i
  simp only [matVec, matMul]
  calc
    finSum R c (fun k => R.mul (finSum R c (fun j => R.mul (A i j) (B j k))) (v k))
      = finSum R c (fun k => finSum R c (fun j => R.mul (R.mul (A i j) (B j k)) (v k))) :=
          finSum_congr R (fun k => finSum_mul_right R (v k) c _)
    _ = finSum R c (fun j => finSum R c (fun k => R.mul (R.mul (A i j) (B j k)) (v k))) :=
          finSum_comm R c c _
    _ = finSum R c (fun j => finSum R c (fun k => R.mul (A i j) (R.mul (B j k) (v k)))) :=
          finSum_congr R (fun j => finSum_congr R (fun k => R.mul_assoc (A i j) (B j k) (v k)))
    _ = finSum R c (fun j => R.mul (A i j) (finSum R c (fun k => R.mul (B j k) (v k)))) :=
          finSum_congr R (fun j => (finSum_mul_left R (A i j) c _).symm)

private theorem mapVec_matVec {R S : CommRingData} (φ : RingHomData R S) (c : Nat)
    (A : Mat R c) (v : Vec R c) :
    mapVec φ c (matVec R c A v) = matVec S c (mapMat φ c A) (mapVec φ c v) := by
  funext i
  simp only [mapVec, matVec, mapMat]
  rw [map_finSum]
  exact finSum_congr S (fun j => φ.map_mul (A i j) (v j))

private theorem mapVec_vecAdd {R S : CommRingData} (φ : RingHomData R S) (c : Nat)
    (u v : Vec R c) :
    mapVec φ c (vecAdd R c u v) = vecAdd S c (mapVec φ c u) (mapVec φ c v) := by
  funext i
  exact φ.map_add (u i) (v i)

private theorem mapVec_vecNeg {R S : CommRingData} (φ : RingHomData R S) (c : Nat)
    (u : Vec R c) :
    mapVec φ c (vecNeg R c u) = vecNeg S c (mapVec φ c u) := by
  funext i
  exact hom_map_neg φ (u i)

private theorem inIdeal_add (R : CommRingData) (c : Nat) (f : Vec R c) {x y : R.carrier}
    (hx : InIdeal R c f x) (hy : InIdeal R c f y) : InIdeal R c f (R.add x y) := by
  rcases hx with ⟨rx, hrx⟩
  rcases hy with ⟨ry, hry⟩
  refine ⟨vecAdd R c rx ry, ?_⟩
  rw [← hrx, ← hry]
  simp only [vecDot, vecAdd]
  rw [← finSum_add]
  exact finSum_congr R (fun i => r_right_distrib R (rx i) (ry i) (f i))

private theorem inIdeal_neg (R : CommRingData) (c : Nat) (f : Vec R c) {x : R.carrier}
    (hx : InIdeal R c f x) : InIdeal R c f (R.neg x) := by
  rcases hx with ⟨r, hr⟩
  refine ⟨vecNeg R c r, ?_⟩
  rw [← hr]
  simp only [vecDot, vecNeg]
  rw [← finSum_neg]
  exact finSum_congr R (fun i => r_neg_mul R (r i) (f i))

private theorem inIdeal_sub (R : CommRingData) (c : Nat) (f : Vec R c) {x y : R.carrier}
    (hx : InIdeal R c f x) (hy : InIdeal R c f y) : InIdeal R c f (R.sub x y) :=
  inIdeal_add R c f hx (inIdeal_neg R c f hy)

private theorem inIdeal_mul_left (R : CommRingData) (c : Nat) (f : Vec R c)
    (a : R.carrier) {x : R.carrier} (hx : InIdeal R c f x) :
    InIdeal R c f (R.mul a x) := by
  rcases hx with ⟨r, hr⟩
  refine ⟨vecSmul R c a r, ?_⟩
  rw [← hr]
  simp only [vecDot, vecSmul]
  rw [finSum_mul_left]
  exact finSum_congr R (fun i => R.mul_assoc a (r i) (f i))

private theorem inIdeal_matVec (R : CommRingData) (c : Nat) (M : Mat R c) (f : Vec R c)
    (α : Fin c) : InIdeal R c f (matVec R c M f α) :=
  ⟨M α, rfl⟩

private theorem fin_choice {β : Type} :
    ∀ {n : Nat} {P : Fin n → β → Prop},
      (∀ i : Fin n, ∃ b : β, P i b) → ∃ f : Fin n → β, ∀ i, P i (f i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, P, h => by
      rcases fin_choice (n := n) (P := fun i b => P i.castSucc b)
        (fun i => h i.castSucc) with ⟨f0, hf0⟩
      rcases h (Fin.last n) with ⟨blast, hlast⟩
      refine ⟨fun i => Fin.lastCases blast f0 i, fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · simpa using hlast
      · intro j
        simpa using hf0 j

/-!
## Section 3: Proof of Part 1 (Cocycle Condition & Canonical Well-Definedness)
-/

private theorem part1_cocycle (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X) :
    IsCech1Cocycle X (obstructionCocycle X φ) := by
  intro i j l α
  let R3 := X.R3 i j l
  let A12 := mapMat (X.res12 i j l) X.c (X.A i j)
  let A23 := mapMat (X.res23 i j l) X.c (X.A j l)
  let A13 := mapMat (X.res13 i j l) X.c (X.A i l)
  let B12 := mapMat (X.res12 i j l) X.c (φ.B i j)
  let B23 := mapMat (X.res23 i j l) X.c (φ.B j l)
  let B13 := mapMat (X.res13 i j l) X.c (φ.B i l)
  let fl := mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (X.f l))
  let gl := mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (φ.g l))
  let fj := mapVec (X.res12 i j l) X.c (mapVec (X.resR i j) X.c (X.f j))
  let gj := mapVec (X.res12 i j l) X.c (mapVec (X.resR i j) X.c (φ.g j))
  let gi := mapVec (X.res12 i j l) X.c (mapVec (X.resL i j) X.c (φ.g i))
  have hfl_eq : mapVec (X.res23 i j l) X.c (mapVec (X.resR j l) X.c (X.f l)) = fl := by
    funext β; exact X.res_compat_R i j l (X.f l β)
  have hgl_eq : mapVec (X.res23 i j l) X.c (mapVec (X.resR j l) X.c (φ.g l)) = gl := by
    funext β; exact X.res_compat_R i j l (φ.g l β)
  have hfj_eq : mapVec (X.res23 i j l) X.c (mapVec (X.resL j l) X.c (X.f j)) = fj := by
    funext β; exact (X.res_compat_M i j l (X.f j β)).symm
  have hgj_eq : mapVec (X.res23 i j l) X.c (mapVec (X.resL j l) X.c (φ.g j)) = gj := by
    funext β; exact (X.res_compat_M i j l (φ.g j β)).symm
  have hgi_eq : mapVec (X.res13 i j l) X.c (mapVec (X.resL i l) X.c (φ.g i)) = gi := by
    funext β; exact (X.res_compat_L i j l (φ.g i β)).symm
  have hA_coc : A13 = matMul R3 X.c A12 A23 := X.A_cocycle i j l
  have hfj_trans : fj = matVec R3 X.c A23 fl := by
    rw [← hfj_eq, X.f_transition j l, mapVec_matVec, hfl_eq]
  have hgj_trans : gj = vecAdd R3 X.c (matVec R3 X.c A23 gl) (matVec R3 X.c B23 fl) := by
    rw [← hgj_eq, φ.transition j l, mapVec_vecAdd, mapVec_matVec, mapVec_matVec, hgl_eq, hfl_eq]
  have hgi_12 : gi = vecAdd R3 X.c (matVec R3 X.c A12 gj) (matVec R3 X.c B12 fj) := by
    change mapVec (X.res12 i j l) X.c (mapVec (X.resL i j) X.c (φ.g i)) = _
    rw [φ.transition i j, mapVec_vecAdd, mapVec_matVec, mapVec_matVec]
  have hgi_13 : gi = vecAdd R3 X.c (matVec R3 X.c A13 gl) (matVec R3 X.c B13 fl) := by
    rw [← hgi_eq, φ.transition i l, mapVec_vecAdd, mapVec_matVec, mapVec_matVec]
  -- Define the syzygy row r_β = (B12*A23 + A12*B23 - B13)_{α, β}
  let M : Mat R3 X.c := fun p q =>
    R3.sub (R3.add (matMul R3 X.c B12 A23 p q) (matMul R3 X.c A12 B23 p q)) (B13 p q)
  have hsyz : vecDot R3 X.c (M α) fl = R3.zero := by
    have h1 : matVec R3 X.c M fl α =
        R3.sub
          (R3.add (matVec R3 X.c (matMul R3 X.c B12 A23) fl α)
                  (matVec R3 X.c (matMul R3 X.c A12 B23) fl α))
          (matVec R3 X.c B13 fl α) := by
      simp only [matVec, M]
      rw [finSum_congr R3 (fun q => by
        simp only [CommRingData.sub]
        rw [r_right_distrib, r_right_distrib, r_neg_mul])]
      rw [finSum_add, finSum_add, finSum_neg]
      rfl
    change matVec R3 X.c M fl α = R3.zero
    rw [h1, matVec_matMul, matVec_matMul, ← hfj_trans]
    -- Show (B12 fj + A12 B23 fl) = B13 fl from hgi_12 and hgi_13
    have hgi_eq_alpha :
        R3.add (matVec R3 X.c A13 gl α) (matVec R3 X.c B13 fl α) =
        R3.add (matVec R3 X.c A13 gl α)
          (R3.add (matVec R3 X.c A12 (matVec R3 X.c B23 fl) α) (matVec R3 X.c B12 fj α)) := by
      have := congrFun (hgi_13.symm.trans hgi_12) α
      simp only [vecAdd] at this
      rw [hgj_trans, matVec_add_right, ← matVec_matMul, ← hA_coc] at this
      simp only [vecAdd] at this
      rw [R3.add_assoc] at this
      exact this
    have hcancel := r_add_left_cancel R3 hgi_eq_alpha
    rw [R3.add_comm (matVec R3 X.c B12 fj α) (matVec R3 X.c A12 (matVec R3 X.c B23 fl) α),
        ← hcancel, r_sub_self]
  have hflat := φ.flat3 i j l (M α) hsyz
  -- Express target as - (vecDot (M α) gl) - (matVec (matMul B12 B23) fl α)
  have hMgl : vecDot R3 X.c (M α) gl =
      R3.sub
        (R3.add (matVec R3 X.c B12 (matVec R3 X.c A23 gl) α)
                (matVec R3 X.c A12 (matVec R3 X.c B23 gl) α))
        (matVec R3 X.c B13 gl α) := by
    change matVec R3 X.c M gl α = _
    simp only [matVec, M]
    rw [finSum_congr R3 (fun q => by
      simp only [CommRingData.sub]
      rw [r_right_distrib, r_right_distrib, r_neg_mul])]
    rw [finSum_add, finSum_add, finSum_neg]
    have h1 : finSum R3 X.c (fun q => R3.mul (matMul R3 X.c B12 A23 α q) (gl q)) =
              matVec R3 X.c B12 (matVec R3 X.c A23 gl) α :=
      congrFun (matVec_matMul R3 X.c B12 A23 gl) α
    have h2 : finSum R3 X.c (fun q => R3.mul (matMul R3 X.c A12 B23 α q) (gl q)) =
              matVec R3 X.c A12 (matVec R3 X.c B23 gl) α :=
      congrFun (matVec_matMul R3 X.c A12 B23 gl) α
    rw [h1, h2]
    rfl
  have htarget_eq :
      R3.sub
        (R3.add
          (mapVec (X.res12 i j l) X.c (obstructionCocycle X φ i j) α)
          (matVec R3 X.c A12
            (mapVec (X.res23 i j l) X.c (obstructionCocycle X φ j l)) α))
        (mapVec (X.res13 i j l) X.c (obstructionCocycle X φ i l) α)
      = R3.sub (R3.neg (vecDot R3 X.c (M α) gl))
               (matVec R3 X.c (matMul R3 X.c B12 B23) fl α) := by
    have h12 : mapVec (X.res12 i j l) X.c (obstructionCocycle X φ i j) α =
        R3.neg (matVec R3 X.c B12 gj α) := by
      simp only [obstructionCocycle]
      rw [mapVec_vecNeg, mapVec_matVec]
      rfl
    have h23 : matVec R3 X.c A12
        (mapVec (X.res23 i j l) X.c (obstructionCocycle X φ j l)) α =
        R3.neg (matVec R3 X.c A12 (matVec R3 X.c B23 gl) α) := by
      simp only [obstructionCocycle]
      rw [mapVec_vecNeg, mapVec_matVec, hgl_eq, matVec_neg_right]
      rfl
    have h13 : mapVec (X.res13 i j l) X.c (obstructionCocycle X φ i l) α =
        R3.neg (matVec R3 X.c B13 gl α) := by
      simp only [obstructionCocycle]
      rw [mapVec_vecNeg, mapVec_matVec]
      rfl
    rw [h12, h23, h13, hgj_trans, matVec_add_right, matVec_matMul, hMgl]
    simp only [vecAdd, CommRingData.sub]
    rw [r_neg_add_distrib, r_neg_add_distrib, r_neg_add_distrib, r_neg_neg]
    -- Both sides are sums of (-a), (-b), (-c), (+d)
    let a := matVec R3 X.c B12 (matVec R3 X.c A23 gl) α
    let b := matVec R3 X.c B12 (matVec R3 X.c B23 fl) α
    let c := matVec R3 X.c A12 (matVec R3 X.c B23 gl) α
    let d := matVec R3 X.c B13 gl α
    change R3.add (R3.add (R3.add (R3.neg a) (R3.neg b)) (R3.neg c)) d =
           R3.add (R3.add (R3.add (R3.neg a) (R3.neg c)) d) (R3.neg b)
    calc
      R3.add (R3.add (R3.add (R3.neg a) (R3.neg b)) (R3.neg c)) d
        = R3.add (R3.add (R3.neg a) (R3.add (R3.neg b) (R3.neg c))) d := by
            rw [R3.add_assoc (R3.neg a)]
      _ = R3.add (R3.add (R3.neg a) (R3.add (R3.neg c) (R3.neg b))) d := by
            rw [R3.add_comm (R3.neg b) (R3.neg c)]
      _ = R3.add (R3.add (R3.add (R3.neg a) (R3.neg c)) (R3.neg b)) d := by rw [← R3.add_assoc]
      _ = R3.add (R3.add (R3.neg a) (R3.neg c)) (R3.add (R3.neg b) d) := by rw [R3.add_assoc]
      _ = R3.add (R3.add (R3.neg a) (R3.neg c)) (R3.add d (R3.neg b)) := by
            rw [R3.add_comm (R3.neg b) d]
      _ = R3.add (R3.add (R3.add (R3.neg a) (R3.neg c)) d) (R3.neg b) := by rw [← R3.add_assoc]
  rw [htarget_eq]
  exact inIdeal_sub R3 X.c fl (inIdeal_neg R3 X.c fl hflat)
    (inIdeal_matVec R3 X.c (matMul R3 X.c B12 B23) fl α)

private theorem part1_indep_of_B (X : EmbeddedSubvarietyAtlas)
    (φ₁ φ₂ : FirstOrderEmbeddedDef X) (hg : ∀ i, φ₁.g i = φ₂.g i)
    (i j : X.ι) (α : Fin X.c) :
    InIdeal (X.R2 i j) X.c (mapVec (X.resR i j) X.c (X.f j))
      ((X.R2 i j).sub (obstructionCocycle X φ₁ i j α) (obstructionCocycle X φ₂ i j α)) := by
  let R2 := X.R2 i j
  let fj := mapVec (X.resR i j) X.c (X.f j)
  let gj := mapVec (X.resR i j) X.c (φ₁.g j)
  let r : Vec R2 X.c := fun β => R2.sub (φ₂.B i j α β) (φ₁.B i j α β)
  have hsyz : vecDot R2 X.c r fj = R2.zero := by
    have h1 := congrFun (φ₁.transition i j) α
    have h2 := congrFun (φ₂.transition i j) α
    rw [hg i, hg j] at h1
    have heq : matVec R2 X.c (φ₁.B i j) fj α = matVec R2 X.c (φ₂.B i j) fj α := by
      apply r_add_left_cancel R2 (a := matVec R2 X.c (X.A i j) (mapVec (X.resR i j) X.c (φ₂.g j)) α)
      exact h1.symm.trans h2
    simp only [vecDot, r]
    rw [finSum_congr R2 (fun β => by
      simp only [CommRingData.sub]
      rw [r_right_distrib, r_neg_mul])]
    rw [finSum_add, finSum_neg]
    change R2.sub (matVec R2 X.c (φ₂.B i j) fj α) (matVec R2 X.c (φ₁.B i j) fj α) = R2.zero
    rw [heq, r_sub_self]
  have hflat := φ₁.flat2 i j r hsyz
  have hsub_eq :
      R2.sub (obstructionCocycle X φ₁ i j α) (obstructionCocycle X φ₂ i j α) =
        vecDot R2 X.c r gj := by
    simp only [obstructionCocycle, vecNeg, vecDot, r]
    rw [finSum_congr R2 (fun β => by
      simp only [CommRingData.sub]
      rw [r_right_distrib, r_neg_mul])]
    rw [finSum_add, finSum_neg]
    change R2.sub (R2.neg (matVec R2 X.c (φ₁.B i j) gj α))
                  (R2.neg (matVec R2 X.c (φ₂.B i j) (mapVec (X.resR i j) X.c (φ₂.g j)) α)) =
           R2.sub (matVec R2 X.c (φ₂.B i j) gj α) (matVec R2 X.c (φ₁.B i j) gj α)
    rw [← hg j]
    simp only [CommRingData.sub]
    rw [r_neg_neg, R2.add_comm]
  rw [hsub_eq]
  exact hflat

private theorem part1_indep_of_rep (X : EmbeddedSubvarietyAtlas)
    (φ₁ φ₂ : FirstOrderEmbeddedDef X) (hsame : SameNormalSection X φ₁ φ₂) :
    CechH1Eq X (obstructionCocycle X φ₂) (obstructionCocycle X φ₁) := by
  rcases hsame with ⟨M, hM⟩
  refine ⟨fun i => vecNeg (X.R i) X.c (matVec (X.R i) X.c (M i) (φ₁.g i)), ?_⟩
  intro i j α
  let R2 := X.R2 i j
  let Aij := X.A i j
  let fj := mapVec (X.resR i j) X.c (X.f j)
  let fi := mapVec (X.resL i j) X.c (X.f i)
  let g1i := mapVec (X.resL i j) X.c (φ₁.g i)
  let g1j := mapVec (X.resR i j) X.c (φ₁.g j)
  let g2i := mapVec (X.resL i j) X.c (φ₂.g i)
  let g2j := mapVec (X.resR i j) X.c (φ₂.g j)
  let Mi := mapMat (X.resL i j) X.c (M i)
  let Mj := mapMat (X.resR i j) X.c (M j)
  have hg2i : g2i = vecAdd R2 X.c g1i (matVec R2 X.c Mi fi) := by
    funext β
    have h := congrArg (X.resL i j).toFun (hM i β)
    rw [hom_map_sub, r_sub_eq_iff, R2.add_comm] at h
    change (X.resL i j).toFun (φ₂.g i β) = R2.add (g1i β) (matVec R2 X.c Mi fi β)
    rw [h]
    congr 1
    exact congrFun (mapVec_matVec (X.resL i j) X.c (M i) (X.f i)) β
  have hg2j : g2j = vecAdd R2 X.c g1j (matVec R2 X.c Mj fj) := by
    funext β
    have h := congrArg (X.resR i j).toFun (hM j β)
    rw [hom_map_sub, r_sub_eq_iff, R2.add_comm] at h
    change (X.resR i j).toFun (φ₂.g j β) = R2.add (g1j β) (matVec R2 X.c Mj fj β)
    rw [h]
    congr 1
    exact congrFun (mapVec_matVec (X.resR i j) X.c (M j) (X.f j)) β
  have hfi : fi = matVec R2 X.c Aij fj := X.f_transition i j
  -- Construct B'' = B1 + Mi*Aij - Aij*Mj
  let B'' : Mat R2 X.c := fun p q =>
    R2.sub (R2.add (φ₁.B i j p q) (matMul R2 X.c Mi Aij p q)) (matMul R2 X.c Aij Mj p q)
  have hB''_fj : matVec R2 X.c B'' fj =
      vecSub R2 X.c
        (vecAdd R2 X.c (matVec R2 X.c (φ₁.B i j) fj) (matVec R2 X.c Mi fi))
        (matVec R2 X.c Aij (matVec R2 X.c Mj fj)) := by
    funext p
    simp only [matVec, B'', vecSub, vecAdd]
    rw [finSum_congr R2 (fun q => by
      simp only [CommRingData.sub]
      rw [r_right_distrib, r_right_distrib, r_neg_mul])]
    rw [finSum_add, finSum_add, finSum_neg]
    have hm1 : finSum R2 X.c (fun q => R2.mul (matMul R2 X.c Mi Aij p q) (fj q)) =
               matVec R2 X.c Mi (matVec R2 X.c Aij fj) p :=
      congrFun (matVec_matMul R2 X.c Mi Aij fj) p
    have hm2 : finSum R2 X.c (fun q => R2.mul (matMul R2 X.c Aij Mj p q) (fj q)) =
               matVec R2 X.c Aij (matVec R2 X.c Mj fj) p :=
      congrFun (matVec_matMul R2 X.c Aij Mj fj) p
    rw [hm1, hm2, ← hfi]
    rfl
  -- Row of (B'' - φ₂.B i j) is a syzygy of fj
  let r : Vec R2 X.c := fun q => R2.sub (B'' α q) (φ₂.B i j α q)
  have hsyz : vecDot R2 X.c r fj = R2.zero := by
    have h1 := congrFun (φ₁.transition i j) α
    have h2 := congrFun (φ₂.transition i j) α
    have h3 : matVec R2 X.c B'' fj α = matVec R2 X.c (φ₂.B i j) fj α := by
      have hB'' := congrFun hB''_fj α
      simp only [vecSub, vecAdd] at hB''
      apply r_add_left_cancel R2 (a := matVec R2 X.c Aij g2j α)
      simp only [vecAdd] at h1 h2
      rw [← h2]
      change R2.add (matVec R2 X.c Aij g2j α) (matVec R2 X.c B'' fj α) = g2i α
      rw [hg2i, hg2j, matVec_add_right]
      simp only [vecAdd]
      change R2.add (R2.add (matVec R2 X.c Aij g1j α) (matVec R2 X.c Aij (matVec R2 X.c Mj fj) α))
                    (matVec R2 X.c B'' fj α) =
             R2.add (mapVec (X.resL i j) X.c (φ₁.g i) α) (matVec R2 X.c Mi fi α)
      rw [h1, hB'']
      let x := matVec R2 X.c Aij g1j α
      let y := matVec R2 X.c Aij (matVec R2 X.c Mj fj) α
      let z := matVec R2 X.c (φ₁.B i j) fj α
      let w := matVec R2 X.c Mi fi α
      change R2.add (R2.add x y) (R2.sub (R2.add z w) y) = R2.add (R2.add x z) w
      simp only [CommRingData.sub]
      calc
        R2.add (R2.add x y) (R2.add (R2.add z w) (R2.neg y))
          = R2.add x (R2.add y (R2.add (R2.neg y) (R2.add z w))) := by
              rw [R2.add_assoc, R2.add_comm (R2.add z w) (R2.neg y)]
        _ = R2.add x (R2.add (R2.add y (R2.neg y)) (R2.add z w)) := by
              rw [← R2.add_assoc y (R2.neg y)]
        _ = R2.add x (R2.add z w) := by rw [R2.add_neg, R2.zero_add]
        _ = R2.add (R2.add x z) w := by rw [← R2.add_assoc]
    simp only [vecDot, r]
    rw [finSum_congr R2 (fun q => by
      simp only [CommRingData.sub]
      rw [r_right_distrib, r_neg_mul])]
    rw [finSum_add, finSum_neg]
    change R2.sub (matVec R2 X.c B'' fj α) (matVec R2 X.c (φ₂.B i j) fj α) = R2.zero
    rw [h3, r_sub_self]
  have hflat := φ₂.flat2 i j r hsyz
  -- So (-φ₂.B g2j) - (-B'' g2j) = vecDot r g2j ∈ InIdeal fj
  have hdiff1 : InIdeal R2 X.c fj
      (R2.sub (R2.neg (matVec R2 X.c (φ₂.B i j) g2j α)) (R2.neg (matVec R2 X.c B'' g2j α))) := by
    have heq : R2.sub (R2.neg (matVec R2 X.c (φ₂.B i j) g2j α))
                      (R2.neg (matVec R2 X.c B'' g2j α)) = vecDot R2 X.c r g2j := by
      simp only [vecDot, r]
      rw [finSum_congr R2 (fun q => by
        simp only [CommRingData.sub]
        rw [r_right_distrib, r_neg_mul])]
      rw [finSum_add, finSum_neg]
      change R2.sub (R2.neg (matVec R2 X.c (φ₂.B i j) g2j α))
                    (R2.neg (matVec R2 X.c B'' g2j α)) =
             R2.sub (matVec R2 X.c B'' g2j α) (matVec R2 X.c (φ₂.B i j) g2j α)
      simp only [CommRingData.sub]
      rw [r_neg_neg, R2.add_comm]
    rw [heq]; exact hflat
  -- Also (-B'' g2j) - (-B'' g1j) = - B'' (Mj fj) ∈ InIdeal fj
  have hdiff2 : InIdeal R2 X.c fj
      (R2.sub (R2.neg (matVec R2 X.c B'' g2j α)) (R2.neg (matVec R2 X.c B'' g1j α))) := by
    have heq : R2.sub (R2.neg (matVec R2 X.c B'' g2j α)) (R2.neg (matVec R2 X.c B'' g1j α)) =
        R2.neg (matVec R2 X.c (matMul R2 X.c B'' Mj) fj α) := by
      rw [hg2j, matVec_add_right, matVec_matMul]
      simp only [vecAdd, CommRingData.sub]
      rw [r_neg_add_distrib, r_neg_neg, R2.add_comm (R2.neg (matVec R2 X.c B'' g1j α)),
          R2.add_assoc, r_neg_add, r_add_zero]
    rw [heq]
    exact inIdeal_neg R2 X.c fj (inIdeal_matVec R2 X.c (matMul R2 X.c B'' Mj) fj α)
  -- Finally, (-B'' g1j) - (-B1 g1j) - (δ_i - Aij δ_j) = Mi (B1 fj) ∈ InIdeal fj
  let δi := mapVec (X.resL i j) X.c (vecNeg (X.R i) X.c (matVec (X.R i) X.c (M i) (φ₁.g i))) α
  let Aδj := matVec R2 X.c Aij
    (mapVec (X.resR i j) X.c (vecNeg (X.R j) X.c (matVec (X.R j) X.c (M j) (φ₁.g j)))) α
  have hδi : δi = R2.neg (matVec R2 X.c Mi g1i α) := by
    simp only [δi]
    rw [mapVec_vecNeg, mapVec_matVec]
    rfl
  have hAδj : Aδj = R2.neg (matVec R2 X.c Aij (matVec R2 X.c Mj g1j) α) := by
    simp only [Aδj]
    rw [mapVec_vecNeg, mapVec_matVec, matVec_neg_right]
    rfl
  have hdiff3 : InIdeal R2 X.c fj
      (R2.sub (R2.sub (R2.neg (matVec R2 X.c B'' g1j α)) (R2.neg (matVec R2 X.c (φ₁.B i j) g1j α)))
              (R2.sub δi Aδj)) := by
    have hB''_g1 : matVec R2 X.c B'' g1j α =
        R2.sub
          (R2.add (matVec R2 X.c (φ₁.B i j) g1j α)
                  (matVec R2 X.c Mi (matVec R2 X.c Aij g1j) α))
          (matVec R2 X.c Aij (matVec R2 X.c Mj g1j) α) := by
      simp only [matVec, B'']
      rw [finSum_congr R2 (fun q => by
        simp only [CommRingData.sub]
        rw [r_right_distrib, r_right_distrib, r_neg_mul])]
      rw [finSum_add, finSum_add, finSum_neg]
      have hm1 : finSum R2 X.c (fun q => R2.mul (matMul R2 X.c Mi Aij α q) (g1j q)) =
                 matVec R2 X.c Mi (matVec R2 X.c Aij g1j) α :=
        congrFun (matVec_matMul R2 X.c Mi Aij g1j) α
      have hm2 : finSum R2 X.c (fun q => R2.mul (matMul R2 X.c Aij Mj α q) (g1j q)) =
                 matVec R2 X.c Aij (matVec R2 X.c Mj g1j) α :=
        congrFun (matVec_matMul R2 X.c Aij Mj g1j) α
      rw [hm1, hm2]
      rfl
    have hMig1 : matVec R2 X.c Mi g1i α =
        R2.add (matVec R2 X.c Mi (matVec R2 X.c Aij g1j) α)
               (matVec R2 X.c (matMul R2 X.c Mi (φ₁.B i j)) fj α) := by
      have ht : g1i = vecAdd R2 X.c (matVec R2 X.c Aij g1j) (matVec R2 X.c (φ₁.B i j) fj) :=
        φ₁.transition i j
      rw [ht, matVec_add_right, matVec_matMul]
      rfl
    have heq :
        R2.sub (R2.sub (R2.neg (matVec R2 X.c B'' g1j α))
                       (R2.neg (matVec R2 X.c (φ₁.B i j) g1j α)))
               (R2.sub δi Aδj) =
        matVec R2 X.c (matMul R2 X.c Mi (φ₁.B i j)) fj α := by
      rw [hB''_g1, hδi, hAδj, hMig1]
      let p := matVec R2 X.c (φ₁.B i j) g1j α
      let q := matVec R2 X.c Mi (matVec R2 X.c Aij g1j) α
      let s := matVec R2 X.c Aij (matVec R2 X.c Mj g1j) α
      let t := matVec R2 X.c (matMul R2 X.c Mi (φ₁.B i j)) fj α
      change R2.sub (R2.sub (R2.neg (R2.sub (R2.add p q) s)) (R2.neg p))
                    (R2.sub (R2.neg (R2.add q t)) (R2.neg s)) = t
      simp only [CommRingData.sub]
      rw [r_neg_add_distrib, r_neg_add_distrib, r_neg_neg, r_neg_neg,
          r_neg_add_distrib, r_neg_neg]
      calc
        R2.add (R2.add (R2.add (R2.add (R2.neg p) (R2.neg q)) s) p) (R2.add (R2.add q t) (R2.neg s))
          = R2.add (R2.add (R2.add (R2.neg p) p) (R2.add (R2.neg q) s))
                   (R2.add (R2.add q t) (R2.neg s)) := by
              congr 1
              rw [R2.add_assoc (R2.neg p), R2.add_assoc (R2.neg p), R2.add_comm (R2.add (R2.neg q) s) p,
                  ← R2.add_assoc]
        _ = R2.add (R2.add (R2.neg q) s) (R2.add (R2.add q t) (R2.neg s)) := by
              rw [r_neg_add, R2.zero_add]
        _ = R2.add (R2.add (R2.neg q) (R2.add q t)) (R2.add s (R2.neg s)) := by
              exact r_add_four R2 (R2.neg q) s (R2.add q t) (R2.neg s)
        _ = R2.add (R2.add (R2.add (R2.neg q) q) t) R2.zero := by
              rw [R2.add_neg, ← R2.add_assoc]
        _ = t := by rw [r_neg_add, R2.zero_add, r_add_zero]
    rw [heq]
    exact inIdeal_matVec R2 X.c (matMul R2 X.c Mi (φ₁.B i j)) fj α
  -- Combine hdiff1 + hdiff2 + hdiff3
  have hcomb := inIdeal_add R2 X.c fj (inIdeal_add R2 X.c fj hdiff1 hdiff2) hdiff3
  have hgoal_eq :
      R2.sub (cech1Sub X (obstructionCocycle X φ₂) (obstructionCocycle X φ₁) i j α)
             (R2.sub δi Aδj) =
      R2.add
        (R2.add
          (R2.sub (R2.neg (matVec R2 X.c (φ₂.B i j) g2j α)) (R2.neg (matVec R2 X.c B'' g2j α)))
          (R2.sub (R2.neg (matVec R2 X.c B'' g2j α)) (R2.neg (matVec R2 X.c B'' g1j α))))
        (R2.sub (R2.sub (R2.neg (matVec R2 X.c B'' g1j α)) (R2.neg (matVec R2 X.c (φ₁.B i j) g1j α)))
                (R2.sub δi Aδj)) := by
    let u2 := R2.neg (matVec R2 X.c (φ₂.B i j) g2j α)
    let v2 := R2.neg (matVec R2 X.c B'' g2j α)
    let v1 := R2.neg (matVec R2 X.c B'' g1j α)
    let u1 := R2.neg (matVec R2 X.c (φ₁.B i j) g1j α)
    let d := R2.sub δi Aδj
    change R2.sub (R2.sub u2 u1) d =
      R2.add (R2.add (R2.sub u2 v2) (R2.sub v2 v1)) (R2.sub (R2.sub v1 u1) d)
    simp only [CommRingData.sub]
    have htel1 : R2.add (R2.add u2 (R2.neg v2)) (R2.add v2 (R2.neg v1)) = R2.add u2 (R2.neg v1) := by
      rw [R2.add_assoc, ← R2.add_assoc (R2.neg v2) v2, r_neg_add, R2.zero_add]
    rw [htel1, ← R2.add_assoc, R2.add_assoc u2 (R2.neg v1), ← R2.add_assoc (R2.neg v1) v1,
        r_neg_add, R2.zero_add]
  change InIdeal R2 X.c fj
    (R2.sub (cech1Sub X (obstructionCocycle X φ₂) (obstructionCocycle X φ₁) i j α)
            (R2.sub δi Aδj))
  rw [hgoal_eq]
  exact hcomb

/-!
## Section 4: Proof of Part 2 (Exact Second-Order Extension Criterion)
-/

private theorem order2FinSum_components (R : CommRingData) :
    ∀ (n : Nat) (u : Fin n → Order2Elem R),
      (order2FinSum R n u).c0 = finSum R n (fun i => (u i).c0) ∧
      (order2FinSum R n u).c1 = finSum R n (fun i => (u i).c1) ∧
      (order2FinSum R n u).c2 = finSum R n (fun i => (u i).c2)
  | 0, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, u => by
      rcases order2FinSum_components R n (fun i => u i.castSucc) with ⟨h0, h1, h2⟩
      exact ⟨congrArg (fun x => R.add x (u (Fin.last n)).c0) h0,
             congrArg (fun x => R.add x (u (Fin.last n)).c1) h1,
             congrArg (fun x => R.add x (u (Fin.last n)).c2) h2⟩

private theorem order2MatVec_components (R : CommRingData) (c : Nat)
    (A B C : Mat R c) (f g h : Vec R c) (α : Fin c) :
    (order2MatVec R c A B C f g h α).c0 = matVec R c A f α ∧
    (order2MatVec R c A B C f g h α).c1 = R.add (matVec R c A g α) (matVec R c B f α) ∧
    (order2MatVec R c A B C f g h α).c2 =
      R.add (R.add (matVec R c A h α) (matVec R c B g α)) (matVec R c C f α) := by
  rcases order2FinSum_components R c
    (fun j => order2Mul R ⟨A α j, B α j, C α j⟩ ⟨f j, g j, h j⟩) with ⟨h0, h1, h2⟩
  refine ⟨h0, ?_, ?_⟩
  · simp only [order2MatVec]
    rw [h1]
    simp only [order2Mul]
    exact finSum_add R c (fun j => R.mul (A α j) (g j)) (fun j => R.mul (B α j) (f j))
  · simp only [order2MatVec]
    rw [h2]
    simp only [order2Mul]
    rw [finSum_add R c (fun j => R.add (R.mul (A α j) (h j)) (R.mul (B α j) (g j)))
                       (fun j => R.mul (C α j) (f j))]
    rw [finSum_add R c (fun j => R.mul (A α j) (h j)) (fun j => R.mul (B α j) (g j))]
    rfl

private theorem part2_iff (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X) :
    HasSecondOrderExtension X φ ↔ IsCech1Coboundary X (obstructionCocycle X φ) := by
  constructor
  · rintro ⟨h, hC⟩
    refine ⟨fun i => vecNeg (X.R i) X.c (h i), ?_⟩
    intro i j α
    rcases hC i j with ⟨C, hEq⟩
    let R2 := X.R2 i j
    have hc2 : (X.resL i j).toFun (h i α) =
        R2.add
          (R2.add (matVec R2 X.c (X.A i j) (mapVec (X.resR i j) X.c (h j)) α)
                  (matVec R2 X.c (φ.B i j) (mapVec (X.resR i j) X.c (φ.g j)) α))
          (matVec R2 X.c C (mapVec (X.resR i j) X.c (X.f j)) α) := by
      have hcomp := congrArg Order2Elem.c2 (hEq α)
      have hmv := (order2MatVec_components R2 X.c (X.A i j) (φ.B i j) C
        (mapVec (X.resR i j) X.c (X.f j))
        (mapVec (X.resR i j) X.c (φ.g j))
        (mapVec (X.resR i j) X.c (h j)) α).2.2
      exact hcomp.trans hmv
    refine ⟨C α, ?_⟩
    change matVec R2 X.c C (mapVec (X.resR i j) X.c (X.f j)) α =
      R2.sub (obstructionCocycle X φ i j α)
        (R2.sub (mapVec (X.resL i j) X.c (vecNeg (X.R i) X.c (h i)) α)
                (matVec R2 X.c (X.A i j)
                  (mapVec (X.resR i j) X.c (vecNeg (X.R j) X.c (h j))) α))
    rw [mapVec_vecNeg, mapVec_vecNeg, matVec_neg_right]
    simp only [obstructionCocycle, vecNeg, mapVec]
    rw [hc2]
    let a := matVec R2 X.c (X.A i j) (mapVec (X.resR i j) X.c (h j)) α
    let b := matVec R2 X.c (φ.B i j) (mapVec (X.resR i j) X.c (φ.g j)) α
    let d := matVec R2 X.c C (mapVec (X.resR i j) X.c (X.f j)) α
    change d = R2.sub (R2.neg b) (R2.sub (R2.neg (R2.add (R2.add a b) d)) (R2.neg a))
    simp only [CommRingData.sub]
    rw [r_neg_add_distrib, r_neg_neg, r_neg_neg]
    calc
      d = R2.add R2.zero d := (R2.zero_add d).symm
      _ = R2.add (R2.add (R2.neg b) b) d := by rw [r_neg_add]
      _ = R2.add (R2.neg b) (R2.add b d) := by rw [R2.add_assoc]
      _ = R2.add (R2.neg b) (R2.add (R2.add R2.zero b) d) := by rw [R2.zero_add]
      _ = R2.add (R2.neg b) (R2.add (R2.add (R2.add a (R2.neg a)) b) d) := by rw [R2.add_neg]
      _ = R2.add (R2.neg b) (R2.add (R2.add (R2.add a b) d) (R2.neg a)) := by
            congr 1
            rw [R2.add_assoc a (R2.neg a) b, R2.add_comm (R2.neg a) b, ← R2.add_assoc a b (R2.neg a),
                R2.add_assoc (R2.add a b) (R2.neg a) d, R2.add_comm (R2.neg a) d,
                ← R2.add_assoc (R2.add a b) d (R2.neg a)]
  · rintro ⟨δ, hδ⟩
    refine ⟨fun i => vecNeg (X.R i) X.c (δ i), ?_⟩
    intro i j
    let R2 := X.R2 i j
    rcases fin_choice (hδ i j) with ⟨C, hC⟩
    refine ⟨C, fun α => ?_⟩
    have hcomp := order2MatVec_components R2 X.c (X.A i j) (φ.B i j) C
      (mapVec (X.resR i j) X.c (X.f j))
      (mapVec (X.resR i j) X.c (φ.g j))
      (mapVec (X.resR i j) X.c (vecNeg (X.R j) X.c (δ j))) α
    have hc0 : (X.resL i j).toFun (X.f i α) =
        (order2MatVec R2 X.c (X.A i j) (φ.B i j) C
          (mapVec (X.resR i j) X.c (X.f j))
          (mapVec (X.resR i j) X.c (φ.g j))
          (mapVec (X.resR i j) X.c (vecNeg (X.R j) X.c (δ j))) α).c0 := by
      rw [hcomp.1]
      exact congrFun (X.f_transition i j) α
    have hc1 : (X.resL i j).toFun (φ.g i α) =
        (order2MatVec R2 X.c (X.A i j) (φ.B i j) C
          (mapVec (X.resR i j) X.c (X.f j))
          (mapVec (X.resR i j) X.c (φ.g j))
          (mapVec (X.resR i j) X.c (vecNeg (X.R j) X.c (δ j))) α).c1 := by
      rw [hcomp.2.1]
      exact congrFun (φ.transition i j) α
    have hc2 : (X.resL i j).toFun (vecNeg (X.R i) X.c (δ i) α) =
        (order2MatVec R2 X.c (X.A i j) (φ.B i j) C
          (mapVec (X.resR i j) X.c (X.f j))
          (mapVec (X.resR i j) X.c (φ.g j))
          (mapVec (X.resR i j) X.c (vecNeg (X.R j) X.c (δ j))) α).c2 := by
      rw [hcomp.2.2, mapVec_vecNeg, matVec_neg_right]
      have hCα := hC α
      change matVec R2 X.c C (mapVec (X.resR i j) X.c (X.f j)) α =
        R2.sub (R2.neg (matVec R2 X.c (φ.B i j) (mapVec (X.resR i j) X.c (φ.g j)) α))
          (R2.sub ((X.resL i j).toFun (δ i α))
                  (matVec R2 X.c (X.A i j) (mapVec (X.resR i j) X.c (δ j)) α)) at hCα
      rw [hCα]
      change (X.resL i j).toFun ((X.R i).neg (δ i α)) = _
      rw [hom_map_neg]
      let a := matVec R2 X.c (X.A i j) (mapVec (X.resR i j) X.c (δ j)) α
      let b := matVec R2 X.c (φ.B i j) (mapVec (X.resR i j) X.c (φ.g j)) α
      let d := (X.resL i j).toFun (δ i α)
      change R2.neg d = R2.add (R2.add (R2.neg a) b) (R2.sub (R2.neg b) (R2.sub d a))
      simp only [CommRingData.sub]
      rw [r_neg_add_distrib, r_neg_neg]
      calc
        R2.neg d
          = R2.add R2.zero (R2.neg d) := (R2.zero_add _).symm
        _ = R2.add (R2.add (R2.neg a) a) (R2.neg d) := by rw [r_neg_add]
        _ = R2.add (R2.add (R2.neg a) (R2.add R2.zero a)) (R2.neg d) := by rw [R2.zero_add]
        _ = R2.add (R2.add (R2.neg a) (R2.add (R2.add b (R2.neg b)) a)) (R2.neg d) := by
              rw [R2.add_neg]
        _ = R2.add (R2.add (R2.neg a) b) (R2.add (R2.neg b) (R2.add (R2.neg d) a)) := by
              rw [R2.add_assoc, R2.add_assoc, R2.add_assoc, R2.add_assoc]
              congr 1
              congr 1
              congr 1
              rw [R2.add_comm a (R2.neg d)]
    cases hres : order2MatVec R2 X.c (X.A i j) (φ.B i j) C
        (mapVec (X.resR i j) X.c (X.f j))
        (mapVec (X.resR i j) X.c (φ.g j))
        (mapVec (X.resR i j) X.c (vecNeg (X.R j) X.c (δ j))) α with
    | mk r0 r1 r2 =>
      rw [hres] at hc0 hc1 hc2
      rw [hc0, hc1, hc2]

/-!
## Section 5: Proof of Part 3 (Quadraticity & Symmetric Bilinear Polarization)
-/

private theorem part3_smul (X : EmbeddedSubvarietyAtlas) (a : X.base.carrier)
    (φ : FirstOrderEmbeddedDef X) :
    ∃ (hflat2 : _) (hflat3 : _) (htrans : _),
      obstructionCocycle X (smulDef X a φ hflat2 hflat3 htrans) =
        cech1Smul X (X.base.mul a a) (obstructionCocycle X φ) := by
  have hflat2 : ∀ i j,
      IsFlatFirstOrder (X.R2 i j) X.c
        (mapVec (X.resR i j) X.c (X.f j))
        (mapVec (X.resR i j) X.c
          (vecSmul (X.R j) X.c ((X.alg j).toFun a) (φ.g j))) := by
    intro i j r hsyz
    have h := φ.flat2 i j r hsyz
    have heq :
        vecDot (X.R2 i j) X.c r
          (mapVec (X.resR i j) X.c (vecSmul (X.R j) X.c ((X.alg j).toFun a) (φ.g j))) =
        (X.R2 i j).mul ((X.resR i j).toFun ((X.alg j).toFun a))
          (vecDot (X.R2 i j) X.c r (mapVec (X.resR i j) X.c (φ.g j))) := by
      simp only [vecDot, mapVec, vecSmul]
      rw [finSum_mul_left]
      refine finSum_congr (X.R2 i j) (fun β => ?_)
      rw [(X.resR i j).map_mul, ← (X.R2 i j).mul_assoc,
          (X.R2 i j).mul_comm (r β), (X.R2 i j).mul_assoc]
    rw [heq]
    exact inIdeal_mul_left (X.R2 i j) X.c _ _ h
  have hflat3 : ∀ i j l,
      IsFlatFirstOrder (X.R3 i j l) X.c
        (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (X.f l)))
        (mapVec (X.res13 i j l) X.c
          (mapVec (X.resR i l) X.c
            (vecSmul (X.R l) X.c ((X.alg l).toFun a) (φ.g l)))) := by
    intro i j l r hsyz
    have h := φ.flat3 i j l r hsyz
    have heq :
        vecDot (X.R3 i j l) X.c r
          (mapVec (X.res13 i j l) X.c
            (mapVec (X.resR i l) X.c (vecSmul (X.R l) X.c ((X.alg l).toFun a) (φ.g l)))) =
        (X.R3 i j l).mul ((X.res13 i j l).toFun ((X.resR i l).toFun ((X.alg l).toFun a)))
          (vecDot (X.R3 i j l) X.c r
            (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (φ.g l)))) := by
      simp only [vecDot, mapVec, vecSmul]
      rw [finSum_mul_left]
      refine finSum_congr (X.R3 i j l) (fun β => ?_)
      rw [(X.resR i l).map_mul, (X.res13 i j l).map_mul, ← (X.R3 i j l).mul_assoc,
          (X.R3 i j l).mul_comm (r β), (X.R3 i j l).mul_assoc]
    rw [heq]
    exact inIdeal_mul_left (X.R3 i j l) X.c _ _ h
  have htrans : ∀ i j,
      mapVec (X.resL i j) X.c (vecSmul (X.R i) X.c ((X.alg i).toFun a) (φ.g i)) =
        vecAdd (X.R2 i j) X.c
          (matVec (X.R2 i j) X.c (X.A i j)
            (mapVec (X.resR i j) X.c
              (vecSmul (X.R j) X.c ((X.alg j).toFun a) (φ.g j))))
          (matVec (X.R2 i j) X.c
            (matSmul (X.R2 i j) X.c ((X.resL i j).toFun ((X.alg i).toFun a)) (φ.B i j))
            (mapVec (X.resR i j) X.c (X.f j))) := by
    intro i j
    funext α
    have ht := congrFun (φ.transition i j) α
    simp only [mapVec, vecSmul, vecAdd]
    rw [(X.resL i j).map_mul]
    change (X.R2 i j).mul ((X.resL i j).toFun ((X.alg i).toFun a))
             (mapVec (X.resL i j) X.c (φ.g i) α) = _
    rw [ht]
    simp only [vecAdd]
    rw [(X.R2 i j).left_distrib]
    congr 1
    · have hsm : mapVec (X.resR i j) X.c (vecSmul (X.R j) X.c ((X.alg j).toFun a) (φ.g j)) =
          vecSmul (X.R2 i j) X.c ((X.resL i j).toFun ((X.alg i).toFun a))
            (mapVec (X.resR i j) X.c (φ.g j)) := by
        funext β
        simp only [mapVec, vecSmul]
        rw [(X.resR i j).map_mul, X.alg_compat i j a]
      rw [hsm, matVec_smul_right]
      rfl
    · rw [matVec_smul_left]
      rfl
  refine ⟨hflat2, hflat3, htrans, ?_⟩
  funext i j α
  simp only [obstructionCocycle, smulDef, cech1Smul, vecNeg, vecSmul]
  have hsm : mapVec (X.resR i j) X.c (vecSmul (X.R j) X.c ((X.alg j).toFun a) (φ.g j)) =
      vecSmul (X.R2 i j) X.c ((X.resL i j).toFun ((X.alg i).toFun a))
        (mapVec (X.resR i j) X.c (φ.g j)) := by
    funext β
    simp only [mapVec, vecSmul]
    rw [(X.resR i j).map_mul, X.alg_compat i j a]
  rw [hsm, matVec_smul_right, matVec_smul_left]
  simp only [vecSmul]
  rw [(X.alg i).map_mul, (X.resL i j).map_mul, (X.R2 i j).mul_assoc, r_mul_neg, r_mul_neg]

private theorem part3_add (X : EmbeddedSubvarietyAtlas)
    (φ₁ φ₂ : FirstOrderEmbeddedDef X) :
    ∃ (hflat2 : _) (hflat3 : _) (htrans : _),
      cech1Sub X
        (cech1Sub X (obstructionCocycle X (addDef X φ₁ φ₂ hflat2 hflat3 htrans))
          (obstructionCocycle X φ₁))
        (obstructionCocycle X φ₂)
      = polarizationCocycle X φ₁ φ₂ := by
  have hflat2 : ∀ i j,
      IsFlatFirstOrder (X.R2 i j) X.c
        (mapVec (X.resR i j) X.c (X.f j))
        (mapVec (X.resR i j) X.c (vecAdd (X.R j) X.c (φ₁.g j) (φ₂.g j))) := by
    intro i j r hsyz
    have h1 := φ₁.flat2 i j r hsyz
    have h2 := φ₂.flat2 i j r hsyz
    have heq :
        vecDot (X.R2 i j) X.c r
          (mapVec (X.resR i j) X.c (vecAdd (X.R j) X.c (φ₁.g j) (φ₂.g j))) =
        (X.R2 i j).add
          (vecDot (X.R2 i j) X.c r (mapVec (X.resR i j) X.c (φ₁.g j)))
          (vecDot (X.R2 i j) X.c r (mapVec (X.resR i j) X.c (φ₂.g j))) := by
      simp only [vecDot, mapVec, vecAdd]
      rw [← finSum_add]
      refine finSum_congr (X.R2 i j) (fun β => ?_)
      rw [(X.resR i j).map_add, (X.R2 i j).left_distrib]
    rw [heq]
    exact inIdeal_add (X.R2 i j) X.c _ h1 h2
  have hflat3 : ∀ i j l,
      IsFlatFirstOrder (X.R3 i j l) X.c
        (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (X.f l)))
        (mapVec (X.res13 i j l) X.c
          (mapVec (X.resR i l) X.c (vecAdd (X.R l) X.c (φ₁.g l) (φ₂.g l)))) := by
    intro i j l r hsyz
    have h1 := φ₁.flat3 i j l r hsyz
    have h2 := φ₂.flat3 i j l r hsyz
    have heq :
        vecDot (X.R3 i j l) X.c r
          (mapVec (X.res13 i j l) X.c
            (mapVec (X.resR i l) X.c (vecAdd (X.R l) X.c (φ₁.g l) (φ₂.g l)))) =
        (X.R3 i j l).add
          (vecDot (X.R3 i j l) X.c r
            (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (φ₁.g l))))
          (vecDot (X.R3 i j l) X.c r
            (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (φ₂.g l)))) := by
      simp only [vecDot, mapVec, vecAdd]
      rw [← finSum_add]
      refine finSum_congr (X.R3 i j l) (fun β => ?_)
      rw [(X.resR i l).map_add, (X.res13 i j l).map_add, (X.R3 i j l).left_distrib]
    rw [heq]
    exact inIdeal_add (X.R3 i j l) X.c _ h1 h2
  have htrans : ∀ i j,
      mapVec (X.resL i j) X.c (vecAdd (X.R i) X.c (φ₁.g i) (φ₂.g i)) =
        vecAdd (X.R2 i j) X.c
          (matVec (X.R2 i j) X.c (X.A i j)
            (mapVec (X.resR i j) X.c (vecAdd (X.R j) X.c (φ₁.g j) (φ₂.g j))))
          (matVec (X.R2 i j) X.c (matAdd (X.R2 i j) X.c (φ₁.B i j) (φ₂.B i j))
            (mapVec (X.resR i j) X.c (X.f j))) := by
    intro i j
    rw [mapVec_vecAdd, φ₁.transition i j, φ₂.transition i j,
        mapVec_vecAdd, matVec_add_right, matVec_add_left]
    funext α
    exact r_add_four (X.R2 i j) _ _ _ _
  refine ⟨hflat2, hflat3, htrans, ?_⟩
  funext i j α
  let R2 := X.R2 i j
  simp only [cech1Sub, vecSub, obstructionCocycle, addDef, polarizationCocycle, vecNeg]
  rw [mapVec_vecAdd, matVec_add_left, matVec_add_right, matVec_add_right]
  simp only [vecAdd, CommRingData.sub]
  let a := matVec R2 X.c (φ₁.B i j) (mapVec (X.resR i j) X.c (φ₁.g j)) α
  let b := matVec R2 X.c (φ₁.B i j) (mapVec (X.resR i j) X.c (φ₂.g j)) α
  let c := matVec R2 X.c (φ₂.B i j) (mapVec (X.resR i j) X.c (φ₁.g j)) α
  let d := matVec R2 X.c (φ₂.B i j) (mapVec (X.resR i j) X.c (φ₂.g j)) α
  change R2.add (R2.add (R2.neg (R2.add (R2.add a b) (R2.add c d))) (R2.neg (R2.neg a)))
                (R2.neg (R2.neg d)) = R2.neg (R2.add b c)
  rw [r_neg_neg, r_neg_neg, r_neg_add_distrib, r_neg_add_distrib, r_neg_add_distrib,
      r_neg_add_distrib]
  calc
    R2.add (R2.add (R2.add (R2.add (R2.neg a) (R2.neg b)) (R2.add (R2.neg c) (R2.neg d))) a) d
      = R2.add (R2.add (R2.add (R2.neg a) a) (R2.add (R2.neg b) (R2.neg c)))
               (R2.add (R2.neg d) d) := by
          rw [R2.add_assoc (R2.neg a), R2.add_assoc (R2.neg a),
              R2.add_comm (R2.add (R2.neg b) (R2.add (R2.neg c) (R2.neg d))) a,
              ← R2.add_assoc (R2.neg a) a, R2.add_assoc (R2.add (R2.neg a) a),
              ← R2.add_assoc (R2.neg b) (R2.neg c) (R2.neg d),
              R2.add_assoc (R2.add (R2.neg b) (R2.neg c)) (R2.neg d) d,
              ← R2.add_assoc (R2.add (R2.neg a) a)]
    _ = R2.add (R2.neg b) (R2.neg c) := by
          rw [r_neg_add, r_neg_add, R2.zero_add, r_add_zero]

private theorem part3_all : Part3QuadraticPolarization := by
  refine ⟨part3_smul, part3_add, ?_, ?_⟩
  · intro X φ₁ φ₂
    funext i j α
    simp only [polarizationCocycle, vecNeg, vecAdd]
    rw [(X.R2 i j).add_comm]
  · intro X φ
    funext i j α
    simp only [polarizationCocycle, cech1Add, obstructionCocycle, vecNeg, vecAdd]
    exact r_neg_add_distrib (X.R2 i j) _ _

/-!
## Section 6: Proof of Part 4 (Codimension-1 Hypersurface Cup-Product Factorization)
-/

private theorem finSum_one_eq (R : CommRingData) {c : Nat} (hc : c = 1) (f : Fin c → R.carrier) :
    finSum R c f = f (hc ▸ (⟨0, Nat.zero_lt_one⟩ : Fin 1)) := by
  cases hc
  simp only [finSum, R.zero_add]
  rfl

private theorem fin_eq_of_eq_one {c : Nat} (hc : c = 1) (α : Fin c) :
    α = hc ▸ (⟨0, Nat.zero_lt_one⟩ : Fin 1) := by
  cases hc
  exact Fin.ext (Nat.lt_one_iff.mp α.isLt)

private theorem part4_all : Part4Codim1CupProduct := by
  intro X hc φ η hη
  let z : Fin X.c := hc ▸ (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  have hfin : ∀ α : Fin X.c, α = z := fin_eq_of_eq_one hc
  constructor
  · intro i j
    let R2 := X.R2 i j
    have hq : obstructionCocycle X φ i j z =
        R2.neg (R2.mul (φ.B i j z z) ((X.resR i j).toFun (φ.g j z))) := by
      simp only [obstructionCocycle, vecNeg, matVec, mapVec]
      rw [finSum_one_eq R2 hc]
    have htr : (X.resL i j).toFun (φ.g i z) =
        R2.add (R2.mul (X.A i j z z) ((X.resR i j).toFun (φ.g j z)))
               (R2.mul (φ.B i j z z) ((X.resR i j).toFun (X.f j z))) := by
      have ht := congrFun (φ.transition i j) z
      simp only [mapVec, vecAdd, matVec] at ht
      rw [finSum_one_eq R2 hc, finSum_one_eq R2 hc] at ht
      exact ht
    have hsub :
        R2.sub (obstructionCocycle X φ i j z)
               (R2.neg (R2.mul (η i j) ((X.resL i j).toFun (φ.g i z)))) =
        R2.mul (R2.mul (η i j) (φ.B i j z z)) ((X.resR i j).toFun (X.f j z)) := by
      rw [hq, htr]
      have hηij : φ.B i j z z = R2.mul (η i j) (X.A i j z z) := hη i j
      let e := η i j
      let a := X.A i j z z
      let g := (X.resR i j).toFun (φ.g j z)
      let b := φ.B i j z z
      let f := (X.resR i j).toFun (X.f j z)
      change R2.sub (R2.neg (R2.mul b g))
                    (R2.neg (R2.mul e (R2.add (R2.mul a g) (R2.mul b f)))) =
             R2.mul (R2.mul e b) f
      have hbg : R2.mul b g = R2.mul (R2.mul e a) g := by rw [← hηij]
      rw [hbg]
      simp only [CommRingData.sub]
      rw [r_neg_neg, R2.left_distrib, ← R2.mul_assoc e a g, ← R2.mul_assoc e b f,
          ← R2.add_assoc, r_neg_add, R2.zero_add]
    dsimp only
    rw [hsub]
    refine ⟨fun _ => R2.mul (η i j) (φ.B i j z z), ?_⟩
    simp only [vecDot, mapVec]
    rw [finSum_one_eq R2 hc]
  · rintro ⟨s, hs⟩
    rw [part2_iff X φ]
    refine ⟨fun i _ => (X.R i).neg ((X.R i).mul (s i) (φ.g i z)), ?_⟩
    intro i j α
    rw [hfin α]
    let R2 := X.R2 i j
    have hq : obstructionCocycle X φ i j z =
        R2.neg (R2.mul (φ.B i j z z) ((X.resR i j).toFun (φ.g j z))) := by
      simp only [obstructionCocycle, vecNeg, matVec, mapVec]
      rw [finSum_one_eq R2 hc]
    have htr : (X.resL i j).toFun (φ.g i z) =
        R2.add (R2.mul (X.A i j z z) ((X.resR i j).toFun (φ.g j z)))
               (R2.mul (φ.B i j z z) ((X.resR i j).toFun (X.f j z))) := by
      have ht := congrFun (φ.transition i j) z
      simp only [mapVec, vecAdd, matVec] at ht
      rw [finSum_one_eq R2 hc, finSum_one_eq R2 hc] at ht
      exact ht
    have hsub :
        R2.sub (obstructionCocycle X φ i j z)
          (R2.sub
            (mapVec (X.resL i j) X.c (fun _ => (X.R i).neg ((X.R i).mul (s i) (φ.g i z))) z)
            (matVec R2 X.c (X.A i j)
              (mapVec (X.resR i j) X.c (fun _ => (X.R j).neg ((X.R j).mul (s j) (φ.g j z)))) z)) =
        R2.mul (R2.mul ((X.resL i j).toFun (s i)) (φ.B i j z z)) ((X.resR i j).toFun (X.f j z)) := by
      simp only [mapVec, matVec]
      rw [finSum_one_eq R2 hc]
      rw [hom_map_neg, hom_map_neg, (X.resL i j).map_mul, (X.resR i j).map_mul, hq, htr]
      have hηij : φ.B i j z z = R2.mul (η i j) (X.A i j z z) := hη i j
      have hsij : η i j = R2.sub ((X.resL i j).toFun (s i)) ((X.resR i j).toFun (s j)) := hs i j
      let si := (X.resL i j).toFun (s i)
      let sj := (X.resR i j).toFun (s j)
      let a := X.A i j z z
      let g := (X.resR i j).toFun (φ.g j z)
      let b := φ.B i j z z
      let f := (X.resR i j).toFun (X.f j z)
      change R2.sub (R2.neg (R2.mul b g))
                    (R2.sub (R2.neg (R2.mul si (R2.add (R2.mul a g) (R2.mul b f))))
                            (R2.mul a (R2.neg (R2.mul sj g)))) =
             R2.mul (R2.mul si b) f
      have hbg : R2.mul b g = R2.mul (R2.mul (R2.sub si sj) a) g := by rw [← hsij, ← hηij]
      rw [hbg]
      simp only [CommRingData.sub]
      rw [r_right_distrib R2 si (R2.neg sj) a, r_neg_mul R2 sj a,
          r_right_distrib R2 (R2.mul si a) (R2.neg (R2.mul sj a)) g, r_neg_mul R2,
          r_neg_add_distrib, r_neg_neg,
          r_mul_neg R2 a (R2.mul sj g), r_neg_add_distrib, r_neg_neg, r_neg_neg,
          R2.left_distrib si (R2.mul a g) (R2.mul b f),
          ← R2.mul_assoc si a g, ← R2.mul_assoc si b f,
          ← R2.mul_assoc a sj g, R2.mul_comm a sj]
      let p := R2.mul (R2.mul si a) g
      let q := R2.mul (R2.mul sj a) g
      let t := R2.mul (R2.mul si b) f
      change R2.add (R2.add (R2.neg p) q) (R2.add (R2.add p t) (R2.neg q)) = t
      calc
        R2.add (R2.add (R2.neg p) q) (R2.add (R2.add p t) (R2.neg q))
          = R2.add (R2.add (R2.neg p) (R2.add p t)) (R2.add q (R2.neg q)) :=
              r_add_four R2 (R2.neg p) q (R2.add p t) (R2.neg q)
        _ = R2.add (R2.add (R2.add (R2.neg p) p) t) R2.zero := by
              rw [R2.add_neg, ← R2.add_assoc]
        _ = t := by rw [r_neg_add, R2.zero_add, r_add_zero]
    rw [hsub]
    refine ⟨fun _ => R2.mul ((X.resL i j).toFun (s i)) (φ.B i j z z), ?_⟩
    simp only [vecDot, mapVec]
    rw [finSum_one_eq R2 hc]

/-!
## Section 7: Proof of Part 5 (Explicit Obstructed Example `Y ≅ P^1 ⊂ X`)
-/

/-- Finite sum of `Int → Int` over `[a, a + n)`. -/
private def intSumFrom (a : Int) : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSumFrom a n f + f (a + n)

private theorem intSumFrom_congr (a : Int) :
    ∀ (n : Nat) {f g : Int → Int},
      (∀ k : Int, a ≤ k → k < a + n → f k = g k) → intSumFrom a n f = intSumFrom a n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [intSumFrom]
      rw [intSumFrom_congr a n (fun k h1 h2 => h k h1 (by omega)),
          h (a + n) (by omega) (by omega)]

private theorem intSumFrom_zero (a : Int) :
    ∀ (n : Nat) (f : Int → Int),
      (∀ k : Int, a ≤ k → k < a + n → f k = 0) → intSumFrom a n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
      simp only [intSumFrom]
      rw [intSumFrom_zero a n f (fun k h1 h2 => h k h1 (by omega)),
          h (a + n) (by omega) (by omega)]
      omega

private theorem intSumFrom_add (a : Int) :
    ∀ (n : Nat) (f g : Int → Int),
      intSumFrom a n (fun k => f k + g k) = intSumFrom a n f + intSumFrom a n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [intSumFrom]
      rw [intSumFrom_add a n f g]
      omega

private theorem intSumFrom_mul_left (a : Int) (c : Int) :
    ∀ (n : Nat) (f : Int → Int),
      c * intSumFrom a n f = intSumFrom a n (fun k => c * f k)
  | 0, _ => Int.mul_zero c
  | n + 1, f => by
      simp only [intSumFrom]
      rw [Int.mul_add, intSumFrom_mul_left a c n f]

private theorem intSumFrom_mul_right (a : Int) (c : Int) (n : Nat) (f : Int → Int) :
    intSumFrom a n f * c = intSumFrom a n (fun k => f k * c) := by
  rw [Int.mul_comm, intSumFrom_mul_left]
  exact intSumFrom_congr a n (fun k _ _ => Int.mul_comm c (f k))

private theorem intSumFrom_split (a : Int) (m : Nat) :
    ∀ (n : Nat) (f : Int → Int),
      intSumFrom a (m + n) f = intSumFrom a m f + intSumFrom (a + m) n f
  | 0, _ => by simp [intSumFrom]
  | n + 1, f => by
      rw [Nat.add_succ, intSumFrom, intSumFrom, intSumFrom_split a m n f]
      have hidx : a + ↑(m + n) = a + ↑m + ↑n := by omega
      rw [hidx]
      omega

private theorem intSumFrom_shift (a s : Int) :
    ∀ (n : Nat) (f : Int → Int),
      intSumFrom (a + s) n f = intSumFrom a n (fun k => f (k + s))
  | 0, _ => rfl
  | n + 1, f => by
      simp only [intSumFrom]
      rw [intSumFrom_shift a s n f]
      have hidx : a + s + ↑n = a + ↑n + s := by omega
      rw [hidx]

private theorem intSumFrom_rev (a : Int) :
    ∀ (n : Nat) (f : Int → Int),
      intSumFrom a n f = intSumFrom (-(a + n) + 1) n (fun k => f (-k))
  | 0, _ => rfl
  | n + 1, f => by
      have h1 : intSumFrom (-(a + ↑(n + 1)) + 1) (1 + n) (fun k => f (-k)) =
          intSumFrom (-(a + ↑(n + 1)) + 1) 1 (fun k => f (-k)) +
          intSumFrom (-(a + ↑(n + 1)) + 1 + 1) n (fun k => f (-k)) :=
        intSumFrom_split _ 1 n _
      rw [Nat.add_comm 1 n] at h1
      rw [h1]
      simp only [intSumFrom]
      have h2 : -(a + ↑(n + 1)) + 1 + 1 = -(a + ↑n) + 1 := by omega
      have h3 : -( -(a + ↑(n + 1)) + 1 + ↑(0 : Nat)) = a + ↑n := by omega
      rw [h2, h3, ← intSumFrom_rev a n f]
      omega

private theorem intSumFrom_comm (a b : Int) :
    ∀ (m n : Nat) (f : Int → Int → Int),
      intSumFrom a m (fun i => intSumFrom b n (fun j => f i j)) =
        intSumFrom b n (fun j => intSumFrom a m (fun i => f i j))
  | 0, n, f => (intSumFrom_zero b n _ (fun _ _ _ => rfl)).symm
  | m + 1, n, f => by
      simp only [intSumFrom]
      rw [intSumFrom_comm a b m n f]
      exact (intSumFrom_add b n (fun j => intSumFrom a m (fun i => f i j))
        (fun j => f (a + ↑m) j)).symm

private theorem intSumFrom_widen {a₁ a₂ : Int} {n₁ n₂ : Nat} (f : Int → Int)
    (hL : a₂ ≤ a₁) (hR : a₁ + n₁ ≤ a₂ + n₂)
    (hzero : ∀ k : Int, (k < a₁ ∨ a₁ + n₁ ≤ k) → f k = 0) :
    intSumFrom a₁ n₁ f = intSumFrom a₂ n₂ f := by
  let dL : Nat := (a₁ - a₂).toNat
  let dR : Nat := (a₂ + n₂ - (a₁ + n₁)).toNat
  have hdL : a₂ + dL = a₁ := by omega
  have hdR : dL + n₁ + dR = n₂ := by omega
  rw [← hdR, intSumFrom_split a₂ (dL + n₁) dR f, intSumFrom_split a₂ dL n₁ f, hdL]
  have hzL : intSumFrom a₂ dL f = 0 :=
    intSumFrom_zero a₂ dL f (fun k _ hk2 => hzero k (Or.inl (by omega)))
  have hzR : intSumFrom (a₂ + ↑(dL + n₁)) dR f = 0 :=
    intSumFrom_zero _ dR f (fun k hk1 _ => hzero k (Or.inr (by omega)))
  rw [hzL, hzR]
  omega

/-- Raw Laurent polynomial in `Z[x, x^{-1}]` with an explicit degree bound. -/
private structure RawLPoly where
  deg : Nat
  coeff : Int → Int
  outside : ∀ k : Int, k.natAbs > deg → coeff k = 0

private def RawLPoly.Equiv (p q : RawLPoly) : Prop :=
  ∀ k : Int, p.coeff k = q.coeff k

private def LPoly : Type := Quot RawLPoly.Equiv

private def LPoly.mk (p : RawLPoly) : LPoly := Quot.mk RawLPoly.Equiv p

private def LPoly.coeff (p : LPoly) (k : Int) : Int :=
  Quot.lift (fun r => r.coeff k) (fun _ _ h => h k) p

private theorem LPoly.ext {p q : LPoly} (h : ∀ k : Int, p.coeff k = q.coeff k) : p = q := by
  induction p using Quot.ind with
  | _ rp =>
    induction q using Quot.ind with
    | _ rq =>
      exact Quot.sound h

private def rawZero : RawLPoly := ⟨0, fun _ => 0, fun _ _ => rfl⟩

private def rawOne : RawLPoly :=
  ⟨0, fun k => if k = 0 then 1 else 0, fun k hk => by
    have hne : k ≠ 0 := by omega
    simp [hne]⟩

private def rawMonom (e : Int) : RawLPoly :=
  ⟨e.natAbs, fun k => if k = e then 1 else 0, fun k hk => by
    have hne : k ≠ e := by omega
    simp [hne]⟩

private def rawAdd (p q : RawLPoly) : RawLPoly :=
  ⟨max p.deg q.deg, fun k => p.coeff k + q.coeff k, fun k hk => by
    rw [p.outside k (by omega), q.outside k (by omega)]
    rfl⟩

private def rawNeg (p : RawLPoly) : RawLPoly :=
  ⟨p.deg, fun k => -p.coeff k, fun k hk => by
    rw [p.outside k hk]
    rfl⟩

private def rawMul (p q : RawLPoly) : RawLPoly :=
  ⟨p.deg + q.deg,
   fun k => intSumFrom (-(p.deg : Int)) (2 * p.deg + 1) (fun i => p.coeff i * q.coeff (k - i)),
   fun k hk => by
     apply intSumFrom_zero
     intro i hi1 hi2
     have hq : (k - i).natAbs > q.deg := by omega
     rw [q.outside (k - i) hq, Int.mul_zero]⟩

private theorem rawMul_coeff_widen (p q : RawLPoly) (D : Nat) (hD : p.deg ≤ D) (k : Int) :
    (rawMul p q).coeff k =
      intSumFrom (-(D : Int)) (2 * D + 1) (fun i => p.coeff i * q.coeff (k - i)) := by
  apply intSumFrom_widen _ (by omega) (by omega)
  intro i hi
  have hp : i.natAbs > p.deg := by omega
  rw [p.outside i hp, Int.zero_mul]

private def lpZero : LPoly := LPoly.mk rawZero
private def lpOne : LPoly := LPoly.mk rawOne
private def lpMonom (e : Int) : LPoly := LPoly.mk (rawMonom e)

private def lpAdd (p q : LPoly) : LPoly :=
  Quot.lift
    (fun rp => Quot.lift (fun rq => LPoly.mk (rawAdd rp rq))
      (fun _ _ h => Quot.sound (fun k => by simp [rawAdd, h k])) q)
    (fun _ _ h => by
      induction q using Quot.ind with
      | _ rq => exact Quot.sound (fun k => by simp [rawAdd, h k])) p

private def lpNeg : LPoly → LPoly :=
  Quot.lift (fun p => LPoly.mk (rawNeg p))
    (fun p₁ p₂ h => Quot.sound (fun k => by simp [rawNeg, h k]))

private def lpMul (p q : LPoly) : LPoly :=
  Quot.lift
    (fun rp => Quot.lift (fun rq => LPoly.mk (rawMul rp rq))
      (fun _ _ h => Quot.sound (fun k => by
        simp only [rawMul]
        exact intSumFrom_congr _ _ (fun i _ _ => by rw [h (k - i)]))) q)
    (fun p₁ p₂ h => by
      induction q using Quot.ind with
      | _ rq =>
        exact Quot.sound (fun k => by
          let D := max p₁.deg p₂.deg
          rw [rawMul_coeff_widen p₁ rq D (Nat.le_max_left _ _) k,
              rawMul_coeff_widen p₂ rq D (Nat.le_max_right _ _) k]
          exact intSumFrom_congr _ _ (fun i _ _ => by rw [h i]))) p

private theorem lpMul_comm_raw (p q : RawLPoly) (k : Int) :
    (rawMul p q).coeff k = (rawMul q p).coeff k := by
  let D := p.deg + q.deg + k.natAbs
  rw [rawMul_coeff_widen p q D (by omega) k,
      rawMul_coeff_widen q p D (by omega) k]
  rw [intSumFrom_rev (-(D : Int)) (2 * D + 1)]
  have h1 : -(-(D : Int) + ↑(2 * D + 1)) + 1 = -(D : Int) := by omega
  rw [h1]
  -- Now shift by -k so i ↦ k - i
  have h2 := intSumFrom_shift (-(D : Int)) (-k) (2 * D + 1) (fun j => p.coeff (-j) * q.coeff (k - (-j)))
  have h3 : intSumFrom (-(D : Int)) (2 * D + 1) (fun i => p.coeff (-i) * q.coeff (k - -i)) =
            intSumFrom (-(D : Int) + -k) (2 * D + 1) (fun j => p.coeff (-j) * q.coeff (k - -j)) := by
    let D2 := D + k.natAbs
    have ha : intSumFrom (-(D : Int)) (2 * D + 1) (fun i => p.coeff (-i) * q.coeff (k - -i)) =
              intSumFrom (-(D2 : Int)) (2 * D2 + 1) (fun i => p.coeff (-i) * q.coeff (k - -i)) := by
      apply intSumFrom_widen _ (by omega) (by omega)
      intro i hi
      rw [p.outside (-i) (by omega), Int.zero_mul]
    have hb : intSumFrom (-(D : Int) + -k) (2 * D + 1) (fun i => p.coeff (-i) * q.coeff (k - -i)) =
              intSumFrom (-(D2 : Int)) (2 * D2 + 1) (fun i => p.coeff (-i) * q.coeff (k - -i)) := by
      apply intSumFrom_widen _ (by omega) (by omega)
      intro i hi
      rw [q.outside (k - -i) (by omega), Int.mul_zero]
    exact ha.trans hb.symm
  rw [h3, h2]
  apply intSumFrom_congr
  intro i _ _
  have e1 : -(i + -k) = k - i := by omega
  have e2 : k - (k - i) = i := by omega
  rw [e1, e2, Int.mul_comm]

private theorem lpMul_assoc_raw (p q r : RawLPoly) (k : Int) :
    (rawMul (rawMul p q) r).coeff k = (rawMul p (rawMul q r)).coeff k := by
  let D := p.deg + q.deg + r.deg + k.natAbs
  rw [rawMul_coeff_widen (rawMul p q) r D (by simp only [rawMul]; omega) k,
      rawMul_coeff_widen p (rawMul q r) D (by omega) k]
  calc
    intSumFrom (-(D : Int)) (2 * D + 1) (fun j => (rawMul p q).coeff j * r.coeff (k - j))
      = intSumFrom (-(D : Int)) (2 * D + 1) (fun j =>
          intSumFrom (-(D : Int)) (2 * D + 1) (fun i => p.coeff i * q.coeff (j - i) * r.coeff (k - j))) := by
          apply intSumFrom_congr
          intro j _ _
          rw [rawMul_coeff_widen p q D (by omega) j, intSumFrom_mul_right]
    _ = intSumFrom (-(D : Int)) (2 * D + 1) (fun i =>
          intSumFrom (-(D : Int)) (2 * D + 1) (fun j => p.coeff i * q.coeff (j - i) * r.coeff (k - j))) :=
          intSumFrom_comm _ _ _ _ _
    _ = intSumFrom (-(D : Int)) (2 * D + 1) (fun i =>
          p.coeff i * (rawMul q r).coeff (k - i)) := by
          apply intSumFrom_congr
          intro i _ _
          rw [rawMul_coeff_widen q r D (by omega) (k - i), intSumFrom_mul_left]
          have hshift := intSumFrom_shift (-(D : Int)) i (2 * D + 1)
            (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j)))
          have hw :
              intSumFrom (-(D : Int)) (2 * D + 1)
                (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) =
              intSumFrom (-(D : Int) + i) (2 * D + 1)
                (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) := by
            let D2 := D + D
            have h1 :
                intSumFrom (-(D : Int)) (2 * D + 1)
                  (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) =
                intSumFrom (-(D2 : Int)) (2 * D2 + 1)
                  (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) := by
              apply intSumFrom_widen _ (by omega) (by omega)
              intro j hj
              rw [r.outside (k - j) (by omega), Int.mul_zero, Int.mul_zero]
            have h2 :
                intSumFrom (-(D : Int) + i) (2 * D + 1)
                  (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) =
                intSumFrom (-(D2 : Int)) (2 * D2 + 1)
                  (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) := by
              apply intSumFrom_widen _ (by omega) (by omega)
              intro j hj
              rw [q.outside (j - i) (by omega), Int.zero_mul, Int.mul_zero]
            exact h1.trans h2.symm
          calc
            intSumFrom (-(D : Int)) (2 * D + 1) (fun j => p.coeff i * q.coeff (j - i) * r.coeff (k - j))
              = intSumFrom (-(D : Int)) (2 * D + 1) (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) :=
                  intSumFrom_congr _ _ (fun j _ _ => Int.mul_assoc _ _ _)
            _ = intSumFrom (-(D : Int) + i) (2 * D + 1) (fun j => p.coeff i * (q.coeff (j - i) * r.coeff (k - j))) := hw
            _ = intSumFrom (-(D : Int)) (2 * D + 1) (fun m => p.coeff i * (q.coeff (m + i - i) * r.coeff (k - (m + i)))) := hshift
            _ = intSumFrom (-(D : Int)) (2 * D + 1) (fun m => p.coeff i * (q.coeff m * r.coeff (k - i - m))) :=
                  intSumFrom_congr _ _ (fun m _ _ => by
                    have e1 : m + i - i = m := by omega
                    have e2 : k - (m + i) = k - i - m := by omega
                    rw [e1, e2])

private theorem lpMul_monom_coeff (e : Int) (p : LPoly) (k : Int) :
    (lpMul (lpMonom e) p).coeff k = p.coeff (k - e) := by
  induction p using Quot.ind with
  | _ rp =>
  change (rawMul (rawMonom e) rp).coeff k = rp.coeff (k - e)
  simp only [rawMul, rawMonom]
  let D := e.natAbs
  have hsplit :
      intSumFrom (-(D : Int)) (2 * D + 1) (fun i => (if i = e then 1 else 0) * rp.coeff (k - i)) =
      rp.coeff (k - e) := by
    let d1 : Nat := (e - -(D : Int)).toNat
    let d2 : Nat := (-(D : Int) + (2 * D + 1) - (e + 1)).toNat
    have he1 : -(D : Int) + d1 = e := by omega
    have he2 : d1 + 1 + d2 = 2 * D + 1 := by omega
    rw [← he2, intSumFrom_split _ (d1 + 1) d2, intSumFrom_split _ d1 1, he1]
    have hz1 : intSumFrom (-(D : Int)) d1 (fun i => (if i = e then 1 else 0) * rp.coeff (k - i)) = 0 :=
      intSumFrom_zero _ _ _ (fun i _ hi2 => by
        have hne : i ≠ e := by omega
        simp [hne])
    have hz2 : intSumFrom (-(D : Int) + ↑(d1 + 1)) d2
        (fun i => (if i = e then 1 else 0) * rp.coeff (k - i)) = 0 :=
      intSumFrom_zero _ _ _ (fun i hi1 _ => by
        have hne : i ≠ e := by omega
        simp [hne])
    rw [hz1, hz2]
    simp only [intSumFrom]
    have he0 : e + ↑(0 : Nat) = e := by omega
    rw [he0]
    simp
  exact hsplit

private def lpolyRing : CommRingData where
  carrier := LPoly
  zero := lpZero
  one := lpOne
  add := lpAdd
  neg := lpNeg
  mul := lpMul
  add_assoc a b c := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    induction c using Quot.ind with | _ rc =>
    apply LPoly.ext; intro k; exact Int.add_assoc _ _ _
  add_comm a b := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    apply LPoly.ext; intro k; exact Int.add_comm _ _
  zero_add a := by
    induction a using Quot.ind with | _ ra =>
    apply LPoly.ext; intro k; exact Int.zero_add _
  add_neg a := by
    induction a using Quot.ind with | _ ra =>
    apply LPoly.ext; intro k; exact Int.add_right_neg _
  mul_assoc a b c := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    induction c using Quot.ind with | _ rc =>
    apply LPoly.ext; intro k; exact lpMul_assoc_raw ra rb rc k
  mul_comm a b := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    apply LPoly.ext; intro k; exact lpMul_comm_raw ra rb k
  one_mul a := by
    apply LPoly.ext; intro k
    have h : lpOne = lpMonom 0 := by apply LPoly.ext; intro j; rfl
    rw [h, lpMul_monom_coeff 0 a k]
    have e : k - 0 = k := by omega
    rw [e]
  left_distrib a b c := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    induction c using Quot.ind with | _ rc =>
    apply LPoly.ext; intro k
    change (rawMul ra (rawAdd rb rc)).coeff k = (rawMul ra rb).coeff k + (rawMul ra rc).coeff k
    simp only [rawMul, rawAdd]
    rw [← intSumFrom_add]
    exact intSumFrom_congr _ _ (fun i _ _ => Int.mul_add _ _ _)


private theorem lp_add_assoc (a b c : LPoly) : lpAdd (lpAdd a b) c = lpAdd a (lpAdd b c) :=
  lpolyRing.add_assoc a b c
private theorem lp_add_comm (a b : LPoly) : lpAdd a b = lpAdd b a :=
  lpolyRing.add_comm a b
private theorem lp_zero_add (a : LPoly) : lpAdd lpZero a = a :=
  lpolyRing.zero_add a
private theorem lp_add_zero (a : LPoly) : lpAdd a lpZero = a :=
  r_add_zero lpolyRing a
private theorem lp_add_neg (a : LPoly) : lpAdd a (lpNeg a) = lpZero :=
  lpolyRing.add_neg a
private theorem lp_neg_add (a : LPoly) : lpAdd (lpNeg a) a = lpZero :=
  r_neg_add lpolyRing a
private theorem lp_mul_assoc (a b c : LPoly) : lpMul (lpMul a b) c = lpMul a (lpMul b c) :=
  lpolyRing.mul_assoc a b c
private theorem lp_mul_comm (a b : LPoly) : lpMul a b = lpMul b a :=
  lpolyRing.mul_comm a b
private theorem lp_one_mul (a : LPoly) : lpMul lpOne a = a :=
  lpolyRing.one_mul a
private theorem lp_mul_one (a : LPoly) : lpMul a lpOne = a :=
  r_mul_one lpolyRing a
private theorem lp_mul_zero (a : LPoly) : lpMul a lpZero = lpZero :=
  r_mul_zero lpolyRing a
private theorem lp_zero_mul (a : LPoly) : lpMul lpZero a = lpZero :=
  r_zero_mul lpolyRing a
private theorem lp_left_distrib (a b c : LPoly) :
    lpMul a (lpAdd b c) = lpAdd (lpMul a b) (lpMul a c) :=
  lpolyRing.left_distrib a b c
private theorem lp_right_distrib (a b c : LPoly) :
    lpMul (lpAdd a b) c = lpAdd (lpMul a c) (lpMul b c) :=
  r_right_distrib lpolyRing a b c
private theorem lp_mul_neg (a b : LPoly) : lpMul a (lpNeg b) = lpNeg (lpMul a b) :=
  r_mul_neg lpolyRing a b
private theorem lp_neg_neg (a : LPoly) : lpNeg (lpNeg a) = a :=
  r_neg_neg lpolyRing a
private theorem lp_add_four (a b c d : LPoly) :
    lpAdd (lpAdd a b) (lpAdd c d) = lpAdd (lpAdd a c) (lpAdd b d) :=
  r_add_four lpolyRing a b c d

private theorem lpMonom_mul (e₁ e₂ : Int) :
    lpMul (lpMonom e₁) (lpMonom e₂) = lpMonom (e₁ + e₂) := by
  apply LPoly.ext; intro k
  rw [lpMul_monom_coeff]
  change (if k - e₁ = e₂ then (1 : Int) else 0) = (if k = e₁ + e₂ then 1 else 0)
  cases (inferInstance : Decidable (k = e₁ + e₂)) with
  | isTrue h =>
    subst h
    have e : e₁ + e₂ - e₁ = e₂ := by omega
    rw [e]; simp
  | isFalse h =>
    have e : k - e₁ ≠ e₂ := by omega
    simp [h, e]

/-- Polynomial subring `Z[x] ⊂ Z[x, x^{-1}]`. -/
private def PosPoly : Type := { p : LPoly // ∀ k : Int, k < 0 → p.coeff k = 0 }

/-- Polynomial subring `Z[x^{-1}] ⊂ Z[x, x^{-1}]`. -/
private def NegPoly : Type := { p : LPoly // ∀ k : Int, k > 0 → p.coeff k = 0 }

private def posPolyRing : CommRingData where
  carrier := PosPoly
  zero := ⟨lpZero, fun _ _ => rfl⟩
  one := ⟨lpOne, fun k hk => by
    change (if k = 0 then (1 : Int) else 0) = 0
    have hne : k ≠ 0 := by omega
    simp [hne]⟩
  add a b := ⟨lpAdd a.1 b.1, fun k hk => by
    rcases a with ⟨pa, ha⟩; rcases b with ⟨pb, hb⟩
    induction pa using Quot.ind with | _ ra =>
    induction pb using Quot.ind with | _ rb =>
    have ha' : ra.coeff k = 0 := ha k hk
    have hb' : rb.coeff k = 0 := hb k hk
    change ra.coeff k + rb.coeff k = 0
    rw [ha', hb']; rfl⟩
  neg a := ⟨lpNeg a.1, fun k hk => by
    rcases a with ⟨pa, ha⟩
    induction pa using Quot.ind with | _ ra =>
    have ha' : ra.coeff k = 0 := ha k hk
    change -(ra.coeff k) = 0
    rw [ha']; rfl⟩
  mul a b := ⟨lpMul a.1 b.1, fun k hk => by
    rcases a with ⟨pa, ha⟩; rcases b with ⟨pb, hb⟩
    induction pa using Quot.ind with | _ ra =>
    induction pb using Quot.ind with | _ rb =>
    change (rawMul ra rb).coeff k = 0
    simp only [rawMul]
    apply intSumFrom_zero
    intro i _ _
    cases (inferInstance : Decidable (i < 0)) with
    | isTrue hi =>
      have ha' : ra.coeff i = 0 := ha i hi
      rw [ha', Int.zero_mul]
    | isFalse hi =>
      have hki : k - i < 0 := by omega
      have hb' : rb.coeff (k - i) = 0 := hb (k - i) hki
      rw [hb', Int.mul_zero]⟩
  add_assoc a b c := Subtype.ext (lpolyRing.add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (lpolyRing.add_comm a.1 b.1)
  zero_add a := Subtype.ext (lpolyRing.zero_add a.1)
  add_neg a := Subtype.ext (lpolyRing.add_neg a.1)
  mul_assoc a b c := Subtype.ext (lpolyRing.mul_assoc a.1 b.1 c.1)
  mul_comm a b := Subtype.ext (lpolyRing.mul_comm a.1 b.1)
  one_mul a := Subtype.ext (lpolyRing.one_mul a.1)
  left_distrib a b c := Subtype.ext (lpolyRing.left_distrib a.1 b.1 c.1)

private def negPolyRing : CommRingData where
  carrier := NegPoly
  zero := ⟨lpZero, fun _ _ => rfl⟩
  one := ⟨lpOne, fun k hk => by
    change (if k = 0 then (1 : Int) else 0) = 0
    have hne : k ≠ 0 := by omega
    simp [hne]⟩
  add a b := ⟨lpAdd a.1 b.1, fun k hk => by
    rcases a with ⟨pa, ha⟩; rcases b with ⟨pb, hb⟩
    induction pa using Quot.ind with | _ ra =>
    induction pb using Quot.ind with | _ rb =>
    have ha' : ra.coeff k = 0 := ha k hk
    have hb' : rb.coeff k = 0 := hb k hk
    change ra.coeff k + rb.coeff k = 0
    rw [ha', hb']; rfl⟩
  neg a := ⟨lpNeg a.1, fun k hk => by
    rcases a with ⟨pa, ha⟩
    induction pa using Quot.ind with | _ ra =>
    have ha' : ra.coeff k = 0 := ha k hk
    change -(ra.coeff k) = 0
    rw [ha']; rfl⟩
  mul a b := ⟨lpMul a.1 b.1, fun k hk => by
    rcases a with ⟨pa, ha⟩; rcases b with ⟨pb, hb⟩
    induction pa using Quot.ind with | _ ra =>
    induction pb using Quot.ind with | _ rb =>
    change (rawMul ra rb).coeff k = 0
    simp only [rawMul]
    apply intSumFrom_zero
    intro i _ _
    cases (inferInstance : Decidable (i > 0)) with
    | isTrue hi =>
      have ha' : ra.coeff i = 0 := ha i hi
      rw [ha', Int.zero_mul]
    | isFalse hi =>
      have hki : k - i > 0 := by omega
      have hb' : rb.coeff (k - i) = 0 := hb (k - i) hki
      rw [hb', Int.mul_zero]⟩
  add_assoc a b c := Subtype.ext (lpolyRing.add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (lpolyRing.add_comm a.1 b.1)
  zero_add a := Subtype.ext (lpolyRing.zero_add a.1)
  add_neg a := Subtype.ext (lpolyRing.add_neg a.1)
  mul_assoc a b c := Subtype.ext (lpolyRing.mul_assoc a.1 b.1 c.1)
  mul_comm a b := Subtype.ext (lpolyRing.mul_comm a.1 b.1)
  one_mul a := Subtype.ext (lpolyRing.one_mul a.1)
  left_distrib a b c := Subtype.ext (lpolyRing.left_distrib a.1 b.1 c.1)

/-- The 2-jet ring `A[u, v]/(u, v)^3` over a commutative ring `A`. -/
private structure Jet2 (A : CommRingData) where
  c0 : A.carrier
  cu : A.carrier
  cv : A.carrier
  cuu : A.carrier
  cuv : A.carrier
  cvv : A.carrier

private theorem Jet2.ext {A : CommRingData} {x y : Jet2 A}
    (h0 : x.c0 = y.c0) (hu : x.cu = y.cu) (hv : x.cv = y.cv)
    (huu : x.cuu = y.cuu) (huv : x.cuv = y.cuv) (hvv : x.cvv = y.cvv) : x = y := by
  cases x; cases y; simp only at h0 hu hv huu huv hvv; subst h0 hu hv huu huv hvv; rfl

private def jet2Add (A : CommRingData) (x y : Jet2 A) : Jet2 A :=
  ⟨A.add x.c0 y.c0, A.add x.cu y.cu, A.add x.cv y.cv,
   A.add x.cuu y.cuu, A.add x.cuv y.cuv, A.add x.cvv y.cvv⟩

private def jet2Neg (A : CommRingData) (x : Jet2 A) : Jet2 A :=
  ⟨A.neg x.c0, A.neg x.cu, A.neg x.cv, A.neg x.cuu, A.neg x.cuv, A.neg x.cvv⟩

private def jet2Mul (A : CommRingData) (x y : Jet2 A) : Jet2 A :=
  ⟨A.mul x.c0 y.c0,
   A.add (A.mul x.c0 y.cu) (A.mul x.cu y.c0),
   A.add (A.mul x.c0 y.cv) (A.mul x.cv y.c0),
   A.add (A.add (A.mul x.c0 y.cuu) (A.mul x.cu y.cu)) (A.mul x.cuu y.c0),
   A.add (A.add (A.mul x.c0 y.cuv) (A.mul x.cu y.cv))
         (A.add (A.mul x.cv y.cu) (A.mul x.cuv y.c0)),
   A.add (A.add (A.mul x.c0 y.cvv) (A.mul x.cv y.cv)) (A.mul x.cvv y.c0)⟩

private def jet2Ring (A : CommRingData) : CommRingData where
  carrier := Jet2 A
  zero := ⟨A.zero, A.zero, A.zero, A.zero, A.zero, A.zero⟩
  one := ⟨A.one, A.zero, A.zero, A.zero, A.zero, A.zero⟩
  add := jet2Add A
  neg := jet2Neg A
  mul := jet2Mul A
  add_assoc x y z := Jet2.ext
    (A.add_assoc _ _ _) (A.add_assoc _ _ _) (A.add_assoc _ _ _)
    (A.add_assoc _ _ _) (A.add_assoc _ _ _) (A.add_assoc _ _ _)
  add_comm x y := Jet2.ext
    (A.add_comm _ _) (A.add_comm _ _) (A.add_comm _ _)
    (A.add_comm _ _) (A.add_comm _ _) (A.add_comm _ _)
  zero_add x := Jet2.ext
    (A.zero_add _) (A.zero_add _) (A.zero_add _)
    (A.zero_add _) (A.zero_add _) (A.zero_add _)
  add_neg x := Jet2.ext
    (A.add_neg _) (A.add_neg _) (A.add_neg _)
    (A.add_neg _) (A.add_neg _) (A.add_neg _)
  mul_assoc x y z := by
    apply Jet2.ext
    · exact A.mul_assoc _ _ _
    · simp only [jet2Mul]
      rw [A.left_distrib, r_right_distrib, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.add_assoc]
    · simp only [jet2Mul]
      rw [A.left_distrib, r_right_distrib, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.add_assoc]
    · simp only [jet2Mul]
      rw [A.left_distrib, A.left_distrib, A.left_distrib, r_right_distrib, r_right_distrib,
          r_right_distrib]
      simp only [A.mul_assoc]
      let a1 := A.mul x.c0 (A.mul y.c0 z.cuu)
      let a2 := A.mul x.c0 (A.mul y.cu z.cu)
      let a3 := A.mul x.cu (A.mul y.c0 z.cu)
      let a4 := A.mul x.c0 (A.mul y.cuu z.c0)
      let a5 := A.mul x.cu (A.mul y.cu z.c0)
      let a6 := A.mul x.cuu (A.mul y.c0 z.c0)
      change A.add (A.add a1 (A.add a2 a3)) (A.add (A.add a4 a5) a6) =
             A.add (A.add (A.add (A.add a1 a2) a4) (A.add a3 a5)) a6
      rw [← A.add_assoc a1 a2 a3, A.add_assoc (A.add a1 a2) a3 (A.add (A.add a4 a5) a6),
          ← A.add_assoc a3 (A.add a4 a5) a6, ← A.add_assoc a3 a4 a5,
          A.add_comm a3 a4, A.add_assoc a4 a3 a5, A.add_assoc a4 (A.add a3 a5) a6,
          ← A.add_assoc (A.add a1 a2) a4, ← A.add_assoc]
    · simp only [jet2Mul]
      rw [A.left_distrib, A.left_distrib, A.left_distrib, A.left_distrib, A.left_distrib,
          r_right_distrib, r_right_distrib, r_right_distrib, r_right_distrib, r_right_distrib]
      simp only [A.mul_assoc]
      let t1 := A.mul x.c0 (A.mul y.c0 z.cuv)
      let t2 := A.mul x.c0 (A.mul y.cu z.cv)
      let t3 := A.mul x.c0 (A.mul y.cv z.cu)
      let t4 := A.mul x.c0 (A.mul y.cuv z.c0)
      let t5 := A.mul x.cu (A.mul y.c0 z.cv)
      let t6 := A.mul x.cu (A.mul y.cv z.c0)
      let t7 := A.mul x.cv (A.mul y.c0 z.cu)
      let t8 := A.mul x.cv (A.mul y.cu z.c0)
      let t9 := A.mul x.cuv (A.mul y.c0 z.c0)
      change A.add (A.add t1 (A.add t2 t5))
                   (A.add (A.add t3 t7) (A.add (A.add t4 t6) (A.add t8 t9))) =
             A.add (A.add (A.add (A.add t1 t2) (A.add t3 t4)) (A.add t5 t6))
                   (A.add (A.add t7 t8) t9)
      have hR : A.add (A.add t3 t7) (A.add (A.add t4 t6) (A.add t8 t9)) =
                A.add (A.add t3 t4) (A.add t6 (A.add (A.add t7 t8) t9)) := by
        rw [← A.add_assoc (A.add t3 t7) (A.add t4 t6) (A.add t8 t9),
            r_add_four A t3 t7 t4 t6,
            A.add_assoc (A.add t3 t4) (A.add t7 t6) (A.add t8 t9),
            A.add_comm t7 t6, A.add_assoc t6 t7 (A.add t8 t9),
            ← A.add_assoc t7 t8 t9]
      rw [hR, ← A.add_assoc t1 t2 t5, r_add_four A (A.add t1 t2) t5 (A.add t3 t4),
          ← A.add_assoc t5 t6 (A.add (A.add t7 t8) t9), ← A.add_assoc]
    · simp only [jet2Mul]
      rw [A.left_distrib, A.left_distrib, A.left_distrib, r_right_distrib, r_right_distrib,
          r_right_distrib]
      simp only [A.mul_assoc]
      let a1 := A.mul x.c0 (A.mul y.c0 z.cvv)
      let a2 := A.mul x.c0 (A.mul y.cv z.cv)
      let a3 := A.mul x.cv (A.mul y.c0 z.cv)
      let a4 := A.mul x.c0 (A.mul y.cvv z.c0)
      let a5 := A.mul x.cv (A.mul y.cv z.c0)
      let a6 := A.mul x.cvv (A.mul y.c0 z.c0)
      change A.add (A.add a1 (A.add a2 a3)) (A.add (A.add a4 a5) a6) =
             A.add (A.add (A.add (A.add a1 a2) a4) (A.add a3 a5)) a6
      rw [← A.add_assoc a1 a2 a3, A.add_assoc (A.add a1 a2) a3 (A.add (A.add a4 a5) a6),
          ← A.add_assoc a3 (A.add a4 a5) a6, ← A.add_assoc a3 a4 a5,
          A.add_comm a3 a4, A.add_assoc a4 a3 a5, A.add_assoc a4 (A.add a3 a5) a6,
          ← A.add_assoc (A.add a1 a2) a4, ← A.add_assoc]
  mul_comm x y := by
    apply Jet2.ext
    · exact A.mul_comm _ _
    · simp only [jet2Mul]; rw [A.mul_comm x.c0 y.cu, A.mul_comm x.cu y.c0, A.add_comm]
    · simp only [jet2Mul]; rw [A.mul_comm x.c0 y.cv, A.mul_comm x.cv y.c0, A.add_comm]
    · simp only [jet2Mul]
      rw [A.mul_comm x.c0 y.cuu, A.mul_comm x.cu y.cu, A.mul_comm x.cuu y.c0]
      rw [A.add_assoc, A.add_comm (A.mul y.cu x.cu) (A.mul y.c0 x.cuu),
          ← A.add_assoc, A.add_comm (A.mul y.cuu x.c0), A.add_assoc,
          A.add_comm (A.mul y.cuu x.c0) (A.mul y.cu x.cu), ← A.add_assoc]
    · simp only [jet2Mul]
      rw [A.mul_comm x.c0 y.cuv, A.mul_comm x.cu y.cv, A.mul_comm x.cv y.cu, A.mul_comm x.cuv y.c0]
      rw [A.add_comm (A.add (A.mul y.cuv x.c0) _), A.add_comm (A.mul y.cuv x.c0),
          A.add_comm (A.mul y.cu x.cv)]
    · simp only [jet2Mul]
      rw [A.mul_comm x.c0 y.cvv, A.mul_comm x.cv y.cv, A.mul_comm x.cvv y.c0]
      rw [A.add_assoc, A.add_comm (A.mul y.cv x.cv) (A.mul y.c0 x.cvv),
          ← A.add_assoc, A.add_comm (A.mul y.cvv x.c0), A.add_assoc,
          A.add_comm (A.mul y.cvv x.c0) (A.mul y.cv x.cv), ← A.add_assoc]
  one_mul x := by
    apply Jet2.ext <;> simp only [jet2Mul, A.one_mul, r_zero_mul, A.zero_add, r_add_zero]
  left_distrib x y z := by
    apply Jet2.ext
    · exact A.left_distrib _ _ _
    · simp only [jet2Mul, jet2Add]; rw [A.left_distrib, A.left_distrib]; exact r_add_four A _ _ _ _
    · simp only [jet2Mul, jet2Add]; rw [A.left_distrib, A.left_distrib]; exact r_add_four A _ _ _ _
    · simp only [jet2Mul, jet2Add]
      rw [A.left_distrib, A.left_distrib, A.left_distrib]
      rw [r_add_four A (A.mul x.c0 y.cuu), r_add_four A (A.add _ _)]
    · simp only [jet2Mul, jet2Add]
      rw [A.left_distrib, A.left_distrib, A.left_distrib, A.left_distrib]
      rw [r_add_four A (A.mul x.c0 y.cuv), r_add_four A (A.mul x.cv y.cu), r_add_four A]
    · simp only [jet2Mul, jet2Add]
      rw [A.left_distrib, A.left_distrib, A.left_distrib]
      rw [r_add_four A (A.mul x.c0 y.cvv), r_add_four A (A.add _ _)]

/-- Base ring `Z` as a `CommRingData`. -/
private def intRing : CommRingData where
  carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Embed `Z` as constants into `LPoly`. -/
private def intToLPoly (n : Int) : LPoly :=
  LPoly.mk ⟨0, fun k => if k = 0 then n else 0, fun k hk => by
    have hne : k ≠ 0 := by omega
    simp [hne]⟩

private def intToPosPolyHom : RingHomData intRing (jet2Ring posPolyRing) where
  toFun (n : Int) := ⟨⟨intToLPoly n, fun k hk => by
      change (if k = 0 then n else 0) = 0
      have hne : k ≠ 0 := by omega
      simp [hne]⟩,
    posPolyRing.zero, posPolyRing.zero, posPolyRing.zero, posPolyRing.zero, posPolyRing.zero⟩
  map_zero := Jet2.ext (Subtype.ext (LPoly.ext fun k => by
    change (if k = 0 then (0 : Int) else 0) = 0; split <;> rfl)) rfl rfl rfl rfl rfl
  map_one := Jet2.ext (Subtype.ext (LPoly.ext fun k => rfl)) rfl rfl rfl rfl rfl
  map_add (a b : Int) := Jet2.ext (Subtype.ext (LPoly.ext fun k => by
    change (if k = 0 then a + b else 0) = (if k = 0 then a else 0) + (if k = 0 then b else 0)
    split <;> rfl))
    (posPolyRing.zero_add _).symm (posPolyRing.zero_add _).symm
    (posPolyRing.zero_add _).symm (posPolyRing.zero_add _).symm (posPolyRing.zero_add _).symm
  map_mul (a b : Int) := Jet2.ext (Subtype.ext (LPoly.ext fun k => by
    change (if k = 0 then a * b else 0) =
      intSumFrom (-(0 : Int)) 1 (fun i => (if i = 0 then a else 0) * (if k - i = 0 then b else 0))
    simp only [intSumFrom]
    cases (inferInstance : Decidable (k = 0)) with
    | isTrue hk => subst hk; simp
    | isFalse hk => simp [hk]))
    (by apply Subtype.ext; change lpZero = lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero lpZero)) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_mul, lp_zero_add, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero lpZero)) (lpAdd (lpMul lpZero lpZero) (lpMul lpZero (intToLPoly b))); rw [lp_mul_zero, lp_zero_mul, lp_zero_mul, lp_zero_add, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero lpZero)) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_mul, lp_zero_add, lp_zero_add])

private def intToNegPolyHom : RingHomData intRing (jet2Ring negPolyRing) where
  toFun (n : Int) := ⟨⟨intToLPoly n, fun k hk => by
      change (if k = 0 then n else 0) = 0
      have hne : k ≠ 0 := by omega
      simp [hne]⟩,
    negPolyRing.zero, negPolyRing.zero, negPolyRing.zero, negPolyRing.zero, negPolyRing.zero⟩
  map_zero := Jet2.ext (Subtype.ext (LPoly.ext fun k => by
    change (if k = 0 then (0 : Int) else 0) = 0; split <;> rfl)) rfl rfl rfl rfl rfl
  map_one := Jet2.ext (Subtype.ext (LPoly.ext fun k => rfl)) rfl rfl rfl rfl rfl
  map_add (a b : Int) := Jet2.ext (Subtype.ext (LPoly.ext fun k => by
    change (if k = 0 then a + b else 0) = (if k = 0 then a else 0) + (if k = 0 then b else 0)
    split <;> rfl))
    (negPolyRing.zero_add _).symm (negPolyRing.zero_add _).symm
    (negPolyRing.zero_add _).symm (negPolyRing.zero_add _).symm (negPolyRing.zero_add _).symm
  map_mul (a b : Int) := Jet2.ext (Subtype.ext (LPoly.ext fun k => by
    change (if k = 0 then a * b else 0) =
      intSumFrom (-(0 : Int)) 1 (fun i => (if i = 0 then a else 0) * (if k - i = 0 then b else 0))
    simp only [intSumFrom]
    cases (inferInstance : Decidable (k = 0)) with
    | isTrue hk => subst hk; simp
    | isFalse hk => simp [hk]))
    (by apply Subtype.ext; change lpZero = lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero lpZero)) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_mul, lp_zero_add, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero lpZero)) (lpAdd (lpMul lpZero lpZero) (lpMul lpZero (intToLPoly b))); rw [lp_mul_zero, lp_zero_mul, lp_zero_mul, lp_zero_add, lp_zero_add])
    (by apply Subtype.ext; change lpZero = lpAdd (lpAdd (lpMul (intToLPoly a) lpZero) (lpMul lpZero lpZero)) (lpMul lpZero (intToLPoly b)); rw [lp_mul_zero, lp_zero_mul, lp_zero_mul, lp_zero_add, lp_zero_add])

/-- Gluing homomorphism `U_0 → U_{01}`: `y_1 ↦ u`, `y_2 ↦ x^{-2} v + x^{-1} u^2`. -/
private def res0Hom : RingHomData (jet2Ring posPolyRing) (jet2Ring lpolyRing) where
  toFun (x : Jet2 posPolyRing) :=
    ⟨x.c0.1,
     x.cu.1,
     lpMul (lpMonom (-2)) x.cv.1,
     lpAdd x.cuu.1 (lpMul (lpMonom (-1)) x.cv.1),
     lpMul (lpMonom (-2)) x.cuv.1,
     lpMul (lpMonom (-4)) x.cvv.1⟩
  map_zero := Jet2.ext rfl rfl
    (by change lpMul (lpMonom (-2)) lpZero = lpZero; exact lp_mul_zero _)
    (by change lpAdd lpZero (lpMul (lpMonom (-1)) lpZero) = lpZero; rw [lp_mul_zero, lp_zero_add])
    (by change lpMul (lpMonom (-2)) lpZero = lpZero; exact lp_mul_zero _)
    (by change lpMul (lpMonom (-4)) lpZero = lpZero; exact lp_mul_zero _)
  map_one := Jet2.ext rfl rfl
    (by change lpMul (lpMonom (-2)) lpZero = lpZero; exact lp_mul_zero _)
    (by change lpAdd lpZero (lpMul (lpMonom (-1)) lpZero) = lpZero; rw [lp_mul_zero, lp_zero_add])
    (by change lpMul (lpMonom (-2)) lpZero = lpZero; exact lp_mul_zero _)
    (by change lpMul (lpMonom (-4)) lpZero = lpZero; exact lp_mul_zero _)
  map_add (a b : Jet2 posPolyRing) := Jet2.ext rfl rfl
    (by change lpMul (lpMonom (-2)) (lpAdd a.cv.1 b.cv.1) = _; exact lp_left_distrib _ _ _)
    (by
      change lpAdd (lpAdd a.cuu.1 b.cuu.1) (lpMul (lpMonom (-1)) (lpAdd a.cv.1 b.cv.1)) =
             lpAdd (lpAdd a.cuu.1 (lpMul (lpMonom (-1)) a.cv.1))
                   (lpAdd b.cuu.1 (lpMul (lpMonom (-1)) b.cv.1))
      rw [lp_left_distrib]
      exact lp_add_four _ _ _ _)
    (by change lpMul (lpMonom (-2)) (lpAdd a.cuv.1 b.cuv.1) = _; exact lp_left_distrib _ _ _)
    (by change lpMul (lpMonom (-4)) (lpAdd a.cvv.1 b.cvv.1) = _; exact lp_left_distrib _ _ _)
  map_mul (a b : Jet2 posPolyRing) := by
    apply Jet2.ext
    · rfl
    · rfl
    · change lpMul (lpMonom (-2)) (lpAdd (lpMul a.c0.1 b.cv.1) (lpMul a.cv.1 b.c0.1)) =
             lpAdd (lpMul a.c0.1 (lpMul (lpMonom (-2)) b.cv.1))
                   (lpMul (lpMul (lpMonom (-2)) a.cv.1) b.c0.1)
      rw [lp_left_distrib, ← lp_mul_assoc (lpMonom (-2)) a.c0.1 b.cv.1,
          lp_mul_comm (lpMonom (-2)) a.c0.1, lp_mul_assoc,
          ← lp_mul_assoc (lpMonom (-2)) a.cv.1 b.c0.1]
    · change lpAdd (lpAdd (lpAdd (lpMul a.c0.1 b.cuu.1) (lpMul a.cu.1 b.cu.1)) (lpMul a.cuu.1 b.c0.1))
                   (lpMul (lpMonom (-1)) (lpAdd (lpMul a.c0.1 b.cv.1) (lpMul a.cv.1 b.c0.1))) =
             lpAdd (lpAdd (lpMul a.c0.1 (lpAdd b.cuu.1 (lpMul (lpMonom (-1)) b.cv.1)))
                          (lpMul a.cu.1 b.cu.1))
                   (lpMul (lpAdd a.cuu.1 (lpMul (lpMonom (-1)) a.cv.1)) b.c0.1)
      rw [lp_left_distrib, lp_left_distrib, lp_right_distrib,
          ← lp_mul_assoc (lpMonom (-1)) a.c0.1 b.cv.1,
          lp_mul_comm (lpMonom (-1)) a.c0.1, lp_mul_assoc,
          ← lp_mul_assoc (lpMonom (-1)) a.cv.1 b.c0.1]
      let p1 := lpMul a.c0.1 b.cuu.1
      let p2 := lpMul a.cu.1 b.cu.1
      let p3 := lpMul a.cuu.1 b.c0.1
      let q1 := lpMul a.c0.1 (lpMul (lpMonom (-1)) b.cv.1)
      let q2 := lpMul (lpMul (lpMonom (-1)) a.cv.1) b.c0.1
      change lpAdd (lpAdd (lpAdd p1 p2) p3) (lpAdd q1 q2) =
             lpAdd (lpAdd (lpAdd p1 q1) p2) (lpAdd p3 q2)
      rw [lp_add_assoc (lpAdd p1 p2) p3 (lpAdd q1 q2),
          ← lp_add_assoc p3 q1 q2, lp_add_comm p3 q1,
          lp_add_assoc q1 p3 q2, ← lp_add_assoc (lpAdd p1 p2) q1 (lpAdd p3 q2)]
      congr 1
      rw [lp_add_assoc p1 p2 q1, lp_add_comm p2 q1, ← lp_add_assoc p1 q1 p2]
    · change lpMul (lpMonom (-2))
               (lpAdd (lpAdd (lpMul a.c0.1 b.cuv.1) (lpMul a.cu.1 b.cv.1))
                      (lpAdd (lpMul a.cv.1 b.cu.1) (lpMul a.cuv.1 b.c0.1))) =
             lpAdd (lpAdd (lpMul a.c0.1 (lpMul (lpMonom (-2)) b.cuv.1))
                          (lpMul a.cu.1 (lpMul (lpMonom (-2)) b.cv.1)))
                   (lpAdd (lpMul (lpMul (lpMonom (-2)) a.cv.1) b.cu.1)
                          (lpMul (lpMul (lpMonom (-2)) a.cuv.1) b.c0.1))
      rw [lp_left_distrib, lp_left_distrib, lp_left_distrib,
          ← lp_mul_assoc, lp_mul_comm (lpMonom (-2)) a.c0.1, lp_mul_assoc,
          ← lp_mul_assoc (lpMonom (-2)) a.cu.1 b.cv.1,
          lp_mul_comm (lpMonom (-2)) a.cu.1, lp_mul_assoc,
          ← lp_mul_assoc (lpMonom (-2)) a.cv.1 b.cu.1,
          ← lp_mul_assoc (lpMonom (-2)) a.cuv.1 b.c0.1]
    · change lpMul (lpMonom (-4))
               (lpAdd (lpAdd (lpMul a.c0.1 b.cvv.1) (lpMul a.cv.1 b.cv.1)) (lpMul a.cvv.1 b.c0.1)) =
             lpAdd (lpAdd (lpMul a.c0.1 (lpMul (lpMonom (-4)) b.cvv.1))
                          (lpMul (lpMul (lpMonom (-2)) a.cv.1) (lpMul (lpMonom (-2)) b.cv.1)))
                   (lpMul (lpMul (lpMonom (-4)) a.cvv.1) b.c0.1)
      have hm4 : lpMul (lpMul (lpMonom (-2)) a.cv.1) (lpMul (lpMonom (-2)) b.cv.1) =
          lpMul (lpMonom (-4)) (lpMul a.cv.1 b.cv.1) := by
        rw [lp_mul_assoc, ← lp_mul_assoc a.cv.1 (lpMonom (-2)) b.cv.1,
            lp_mul_comm a.cv.1 (lpMonom (-2)), lp_mul_assoc (lpMonom (-2)) a.cv.1,
            ← lp_mul_assoc (lpMonom (-2)) (lpMonom (-2)), lpMonom_mul (-2) (-2)]
        rfl
      rw [hm4, lp_left_distrib, lp_left_distrib,
          ← lp_mul_assoc (lpMonom (-4)) a.c0.1 b.cvv.1,
          lp_mul_comm (lpMonom (-4)) a.c0.1, lp_mul_assoc,
          ← lp_mul_assoc (lpMonom (-4)) a.cvv.1 b.c0.1]

/-- Gluing homomorphism `U_1 → U_{01}`: inclusion `Z[x^{-1}][u, v]/(u,v)^3 → Z[x, x^{-1}][u, v]/(u,v)^3`. -/
private def res1Hom : RingHomData (jet2Ring negPolyRing) (jet2Ring lpolyRing) where
  toFun x := ⟨x.c0.1, x.cu.1, x.cv.1, x.cuu.1, x.cuv.1, x.cvv.1⟩
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

private def idHom (R : CommRingData) : RingHomData R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

private def jetU (A : CommRingData) : Jet2 A :=
  ⟨A.zero, A.one, A.zero, A.zero, A.zero, A.zero⟩

private def jetV (A : CommRingData) : Jet2 A :=
  ⟨A.zero, A.zero, A.one, A.zero, A.zero, A.zero⟩

private def jetConst (A : CommRingData) (a : A.carrier) : Jet2 A :=
  ⟨a, A.zero, A.zero, A.zero, A.zero, A.zero⟩

private def jetMulU (A : CommRingData) (a : A.carrier) : Jet2 A :=
  ⟨A.zero, a, A.zero, A.zero, A.zero, A.zero⟩

private def exA (i j : Bool) : Mat (jet2Ring lpolyRing) 2 :=
  match i, j with
  | false, false => fun p q => if p = q then (jet2Ring lpolyRing).one else (jet2Ring lpolyRing).zero
  | true, true => fun p q => if p = q then (jet2Ring lpolyRing).one else (jet2Ring lpolyRing).zero
  | false, true => fun p q =>
      match p.1, q.1 with
      | 0, 0 => (jet2Ring lpolyRing).one
      | 1, 0 => jetMulU lpolyRing (lpMonom (-1))
      | 1, 1 => jetConst lpolyRing (lpMonom (-2))
      | _, _ => (jet2Ring lpolyRing).zero
  | true, false => fun p q =>
      match p.1, q.1 with
      | 0, 0 => (jet2Ring lpolyRing).one
      | 1, 0 => jetMulU lpolyRing (lpNeg (lpMonom 1))
      | 1, 1 => jetConst lpolyRing (lpMonom 2)
      | _, _ => (jet2Ring lpolyRing).zero

private def exB (i j : Bool) : Mat (jet2Ring lpolyRing) 2 :=
  match i, j with
  | false, true => fun p q =>
      match p.1, q.1 with
      | 1, 0 => jetConst lpolyRing (lpNeg (lpMonom (-1)))
      | _, _ => (jet2Ring lpolyRing).zero
  | true, false => fun p q =>
      match p.1, q.1 with
      | 1, 0 => jetConst lpolyRing (lpMonom 1)
      | _, _ => (jet2Ring lpolyRing).zero
  | _, _ => fun _ _ => (jet2Ring lpolyRing).zero

private def exAtlas : EmbeddedSubvarietyAtlas where
  base := intRing
  ι := Bool
  c := 2
  R b := match b with | false => jet2Ring posPolyRing | true => jet2Ring negPolyRing
  alg b := match b with | false => intToPosPolyHom | true => intToNegPolyHom
  f b := match b with
    | false => fun α => match α.1 with | 0 => jetU posPolyRing | _ => jetV posPolyRing
    | true => fun α => match α.1 with | 0 => jetU negPolyRing | _ => jetV negPolyRing
  R2 _ _ := jet2Ring lpolyRing
  resL i _ := match i with | false => res0Hom | true => res1Hom
  resR _ j := match j with | false => res0Hom | true => res1Hom
  alg_compat i j a := by
    cases i <;> cases j <;> apply Jet2.ext <;>
      simp [intToPosPolyHom, intToNegPolyHom, res0Hom, res1Hom, posPolyRing, negPolyRing,
            lpolyRing, lp_mul_zero, lp_zero_add]
  A := exA
  f_transition i j := by
    funext α
    rcases α with ⟨α, hα⟩
    cases i <;> cases j <;> (match α, hα with | 0, _ => ?_ | 1, _ => ?_)
    all_goals
      simp only [mapVec, matVec, finSum, exA, res0Hom, res1Hom, jetU, jetV, jetConst, jetMulU,
        jet2Ring, jet2Add, jet2Mul, posPolyRing, negPolyRing, lpolyRing]
      have hm0 : lpMonom 0 = lpOne := LPoly.ext (fun _ => rfl)
      apply Jet2.ext <;>
        simp [lp_zero_add, lp_add_zero, lp_one_mul, lp_mul_one,
              lp_mul_zero, lp_zero_mul, lpMonom_mul, lp_neg_add, hm0]
  R3 _ _ _ := jet2Ring lpolyRing
  res12 _ _ _ := idHom _
  res23 _ _ _ := idHom _
  res13 _ _ _ := idHom _
  res_compat_L _ _ _ _ := rfl
  res_compat_M _ _ _ _ := rfl
  res_compat_R _ _ _ _ := rfl
  A_cocycle i j l := by
    funext p q
    rcases p with ⟨p, hp⟩
    rcases q with ⟨q, hq⟩
    cases i <;> cases j <;> cases l <;>
      (match p, hp with | 0, _ => ?_ | 1, _ => ?_) <;>
      (match q, hq with | 0, _ => ?_ | 1, _ => ?_)
    all_goals
      simp only [mapMat, matMul, finSum, exA, idHom, jetConst, jetMulU,
        jet2Ring, jet2Add, jet2Mul, lpolyRing]
      have hm0 : lpMonom 0 = lpOne := LPoly.ext (fun _ => rfl)
      apply Jet2.ext <;>
        simp [lp_zero_add, lp_add_zero, lp_one_mul, lp_mul_one,
              lp_mul_zero, lp_zero_mul, lp_mul_neg, lpMonom_mul,
              lp_add_neg, lp_neg_add, hm0]

private theorem ex_flat_on_lpoly (j : Bool) :
    IsFlatFirstOrder (jet2Ring lpolyRing) 2
      (mapVec (exAtlas.resR false j) 2 (exAtlas.f j))
      (mapVec (exAtlas.resR false j) 2
        (match j with
         | false => fun α => match α.1 with | 0 => (jet2Ring posPolyRing).one | _ => (jet2Ring posPolyRing).zero
         | true => fun α => match α.1 with | 0 => (jet2Ring negPolyRing).one | _ => (jet2Ring negPolyRing).zero)) := by
  cases j
  · intro r hsyz
    let r0 : Jet2 lpolyRing := r ⟨0, by decide⟩
    have hr0_c0 : r0.c0 = lpZero := by
      have hcu := congrArg Jet2.cu hsyz
      simp only [vecDot, finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
        mapVec, exAtlas, res0Hom, jetU, jetV, jet2Ring, jet2Add, jet2Mul,
        posPolyRing, lpolyRing] at hcu
      simp only [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one] at hcu
      exact hcu
    have hdot :
        vecDot (jet2Ring lpolyRing) 2 r
          (mapVec (exAtlas.resR false false) 2
            (fun α => match α.1 with | 0 => (jet2Ring posPolyRing).one | _ => (jet2Ring posPolyRing).zero)) = r0 := by
      simp only [vecDot, finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
        mapVec, exAtlas, res0Hom, jet2Ring, jet2Add, jet2Mul, posPolyRing, lpolyRing]
      apply Jet2.ext <;>
        simp [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one, r0]
    rw [hdot]
    let a0 : Jet2 lpolyRing :=
      ⟨r0.cu, lpAdd r0.cuu (lpNeg (lpMul (lpMonom 1) r0.cv)), r0.cuv, lpZero, lpZero, lpZero⟩
    let a1 : Jet2 lpolyRing :=
      ⟨lpMul (lpMonom 2) r0.cv, lpZero, lpMul (lpMonom 2) r0.cvv, lpZero, lpZero, lpZero⟩
    refine ⟨fun α => match α.1 with | 0 => a0 | _ => a1, ?_⟩
    simp only [vecDot, finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
      mapVec, exAtlas, res0Hom, jetU, jetV, jet2Ring, jet2Add, jet2Mul,
      posPolyRing, lpolyRing, a0, a1]
    have h1 : lpMonom 0 = lpOne := LPoly.ext (fun _ => rfl)
    apply Jet2.ext
    · simp [lp_add_zero, lp_mul_zero, hr0_c0]
    · simp [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one]
    · simp only [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one]
      let cv : LPoly := r0.cv
      change lpMul (lpMul (lpMonom 2) cv) (lpMonom (-2)) = cv
      rw [lp_mul_comm (lpMul (lpMonom 2) cv) (lpMonom (-2)), ← lp_mul_assoc, lpMonom_mul]
      change lpMul (lpMonom 0) cv = cv
      rw [h1, lp_one_mul]
    · simp only [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one]
      let cv : LPoly := r0.cv
      let cuu : LPoly := r0.cuu
      change lpAdd (lpAdd cuu (lpNeg (lpMul (lpMonom 1) cv)))
                   (lpMul (lpMul (lpMonom 2) cv) (lpMonom (-1))) = cuu
      rw [lp_mul_comm (lpMul (lpMonom 2) cv) (lpMonom (-1)), ← lp_mul_assoc, lpMonom_mul]
      change lpAdd (lpAdd cuu (lpNeg (lpMul (lpMonom 1) cv))) (lpMul (lpMonom 1) cv) = cuu
      rw [lp_add_assoc, lp_neg_add, lp_add_zero]
    · simp [lp_zero_add, lp_add_zero, lp_mul_zero, lp_zero_mul, lp_mul_one]
    · simp only [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one]
      let cvv : LPoly := r0.cvv
      change lpMul (lpMul (lpMonom 2) cvv) (lpMonom (-2)) = cvv
      rw [lp_mul_comm (lpMul (lpMonom 2) cvv) (lpMonom (-2)), ← lp_mul_assoc, lpMonom_mul]
      change lpMul (lpMonom 0) cvv = cvv
      rw [h1, lp_one_mul]
  · intro r hsyz
    let r0 : Jet2 lpolyRing := r ⟨0, by decide⟩
    have hr0_c0 : r0.c0 = lpZero := by
      have hcu := congrArg Jet2.cu hsyz
      simp only [vecDot, finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
        mapVec, exAtlas, res1Hom, jetU, jetV, jet2Ring, jet2Add, jet2Mul,
        negPolyRing, lpolyRing] at hcu
      simp only [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one] at hcu
      exact hcu
    have hdot :
        vecDot (jet2Ring lpolyRing) 2 r
          (mapVec (exAtlas.resR false true) 2
            (fun α => match α.1 with | 0 => (jet2Ring negPolyRing).one | _ => (jet2Ring negPolyRing).zero)) = r0 := by
      simp only [vecDot, finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
        mapVec, exAtlas, res1Hom, jet2Ring, jet2Add, jet2Mul, negPolyRing, lpolyRing]
      apply Jet2.ext <;>
        simp [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one, r0]
    rw [hdot]
    let a0 : Jet2 lpolyRing := ⟨r0.cu, r0.cuu, r0.cuv, lpZero, lpZero, lpZero⟩
    let a1 : Jet2 lpolyRing := ⟨r0.cv, lpZero, r0.cvv, lpZero, lpZero, lpZero⟩
    refine ⟨fun α => match α.1 with | 0 => a0 | _ => a1, ?_⟩
    simp only [vecDot, finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
      mapVec, exAtlas, res1Hom, jetU, jetV, jet2Ring, jet2Add, jet2Mul,
      negPolyRing, lpolyRing, a0, a1]
    apply Jet2.ext <;>
      simp [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one, hr0_c0]

private def exDef : FirstOrderEmbeddedDef exAtlas where
  g b := match b with
    | false => fun α => match α.1 with | 0 => (jet2Ring posPolyRing).one | _ => (jet2Ring posPolyRing).zero
    | true => fun α => match α.1 with | 0 => (jet2Ring negPolyRing).one | _ => (jet2Ring negPolyRing).zero
  B := exB
  flat2 i j := by
    cases i
    · exact ex_flat_on_lpoly j
    · exact ex_flat_on_lpoly j
  flat3 i j l := by
    cases i <;> cases j
    all_goals exact ex_flat_on_lpoly l
  transition i j := by
    funext α
    rcases α with ⟨α, hα⟩
    cases i <;> cases j <;> (match α, hα with | 0, _ => ?_ | 1, _ => ?_)
    all_goals
      simp only [mapVec, vecAdd, matVec, finSum, exAtlas, exA, exB, res0Hom, res1Hom,
        jetU, jetV, jetConst, jetMulU, jet2Ring, jet2Add, jet2Mul, posPolyRing, negPolyRing, lpolyRing]
      apply Jet2.ext <;>
        simp [lp_zero_add, lp_add_zero, lp_mul_one,
              lp_mul_zero, lp_zero_mul, lp_add_neg, lp_neg_add]

private theorem part5_example : Part5ExplicitObstructedExample := by
  have hnotcob : ¬ IsCech1Coboundary exAtlas (obstructionCocycle exAtlas exDef) := by
    intro hcob
    rcases hcob with ⟨δ, hδ⟩
    rcases hδ false true ⟨1, by decide⟩ with ⟨r, hr⟩
    have hc0 := congrArg Jet2.c0 hr
    have hL : (vecDot (exAtlas.R2 false true) exAtlas.c r
        (mapVec (exAtlas.resR false true) exAtlas.c (exAtlas.f true))).c0 = lpZero := by
      simp only [vecDot, finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE,
        mapVec, exAtlas, res1Hom, jetU, jetV, jet2Ring, jet2Add, jet2Mul,
        negPolyRing, lpolyRing]
      simp [lp_zero_add, lp_mul_zero]
    rw [hL] at hc0
    have hq : (obstructionCocycle exAtlas exDef false true ⟨1, by decide⟩).c0 = lpMonom (-1) := by
      simp only [obstructionCocycle, vecNeg, matVec, mapVec, finSum, Fin.last, Fin.castSucc,
        Fin.castAdd, Fin.castLE, exDef, exB, exAtlas, res1Hom,
        jetConst, jet2Ring, jet2Add, jet2Neg, jet2Mul, negPolyRing, lpolyRing]
      simp [lp_zero_add, lp_add_zero, lp_mul_zero, lp_mul_one, lp_neg_neg]
    have hδ0 : (mapVec (exAtlas.resL false true) 2 (δ false) ⟨1, by decide⟩).c0 =
        (δ false ⟨1, by decide⟩).c0.1 := rfl
    have hAδ1 : (matVec (jet2Ring lpolyRing) 2 (exAtlas.A false true)
        (mapVec (exAtlas.resR false true) 2 (δ true)) ⟨1, by decide⟩).c0 =
        lpMul (lpMonom (-2)) (δ true ⟨1, by decide⟩).c0.1 := by
      simp only [matVec, finSum, mapVec, exAtlas, exA, res1Hom, jetConst, jetMulU,
        jet2Ring, jet2Add, jet2Mul, lpolyRing]
      simp [lp_zero_add, lp_zero_mul]
    change lpZero =
      lpolyRing.sub (obstructionCocycle exAtlas exDef false true ⟨1, by decide⟩).c0
        (lpolyRing.sub
          (mapVec (exAtlas.resL false true) 2 (δ false) ⟨1, by decide⟩).c0
          (matVec (jet2Ring lpolyRing) 2 (exAtlas.A false true)
            (mapVec (exAtlas.resR false true) 2 (δ true)) ⟨1, by decide⟩).c0) at hc0
    rw [hq, hδ0, hAδ1] at hc0
    have hcoeff := congrArg (fun p => p.coeff (-1)) hc0
    have hneg_coeff : ∀ p : LPoly, (lpNeg p).coeff (-1) = -(p.coeff (-1)) := by
      intro p; induction p using Quot.ind with | _ _ => rfl
    have hadd_coeff : ∀ p q : LPoly, (lpAdd p q).coeff (-1) = p.coeff (-1) + q.coeff (-1) := by
      intro p q; induction p using Quot.ind with | _ _ =>
      induction q using Quot.ind with | _ _ => rfl
    simp only [CommRingData.sub, lpolyRing] at hcoeff
    rw [hadd_coeff, hneg_coeff, hadd_coeff, hneg_coeff, lpMul_monom_coeff] at hcoeff
    have hm : (lpMonom (-1)).coeff (-1) = 1 := by rfl
    have hp0 : (δ false ⟨1, by decide⟩).c0.1.coeff (-1) = 0 :=
      (δ false ⟨1, by decide⟩).c0.2 (-1) (by omega)
    have hp1 : (δ true ⟨1, by decide⟩).c0.1.coeff (-1 - -2) = 0 :=
      (δ true ⟨1, by decide⟩).c0.2 1 (by omega)
    rw [hm, hp0, hp1] at hcoeff
    have h0 : lpZero.coeff (-1) = 0 := rfl
    rw [h0] at hcoeff
    omega
  exact ⟨exAtlas, exDef, rfl, hnotcob, fun hext => hnotcob ((part2_iff exAtlas exDef).mp hext)⟩

/-!
## Main Solution Theorem
-/

theorem OMA.solution : type_of% @OMA.S_mo_294406.main :=
  ⟨⟨part1_cocycle, part1_indep_of_B, part1_indep_of_rep⟩,
   part2_iff,
   part3_all,
   part4_all,
   part5_example⟩
