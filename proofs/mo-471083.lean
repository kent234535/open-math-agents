import OMAStatements.S_mo_471083

namespace OMA.S_mo_471083

/-! ### Section 1: Basic Algebraic Helpers -/

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_inv G.one
  rw [G.one_mul] at h
  exact h

private theorem grp_inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]
  calc
    G.inv (G.mul a b)
      = G.mul G.one (G.inv (G.mul a b)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)) (G.inv (G.mul a b)) := by rw [h]
    _ = G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) := G.mul_assoc _ _ _
    _ = G.mul (G.mul (G.inv b) (G.inv a)) G.one := by rw [G.mul_inv]
    _ = G.mul (G.inv b) (G.inv a) := G.mul_one _

private theorem grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  calc
    G.inv (G.inv a)
      = G.mul G.one (G.inv (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul a (G.inv a)) (G.inv (G.inv a)) := by rw [G.mul_inv]
    _ = G.mul a (G.mul (G.inv a) (G.inv (G.inv a))) := G.mul_assoc _ _ _
    _ = G.mul a G.one := by rw [G.mul_inv]
    _ = a := G.mul_one _

private theorem grp_map_inv {C : Site} (G : GroupSheaf C) {U V : C.Obj}
    (f : C.Hom U V) (g : (G.obj V).Carrier) :
    G.map f ((G.obj V).inv g) = (G.obj U).inv (G.map f g) := by
  have h : (G.obj U).mul (G.map f g) (G.map f ((G.obj V).inv g)) = (G.obj U).one := by
    rw [← G.map_mul, (G.obj V).mul_inv, G.map_one]
  calc
    G.map f ((G.obj V).inv g)
      = (G.obj U).mul (G.obj U).one (G.map f ((G.obj V).inv g)) := ((G.obj U).one_mul _).symm
    _ = (G.obj U).mul ((G.obj U).mul ((G.obj U).inv (G.map f g)) (G.map f g))
          (G.map f ((G.obj V).inv g)) := by rw [(G.obj U).inv_mul]
    _ = (G.obj U).mul ((G.obj U).inv (G.map f g))
          ((G.obj U).mul (G.map f g) (G.map f ((G.obj V).inv g))) := (G.obj U).mul_assoc _ _ _
    _ = (G.obj U).mul ((G.obj U).inv (G.map f g)) (G.obj U).one := by rw [h]
    _ = (G.obj U).inv (G.map f g) := (G.obj U).mul_one _

private theorem field_add_zero (k : KField) (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

private theorem field_neg_add (k : KField) (a : k.Carrier) : k.add (k.neg a) a = k.zero := by
  rw [k.add_comm, k.add_neg]

private theorem field_add_left_cancel (k : KField) {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  calc
    b = k.add k.zero b := (k.zero_add b).symm
    _ = k.add (k.add (k.neg a) a) b := by rw [field_neg_add]
    _ = k.add (k.neg a) (k.add a b) := k.add_assoc _ _ _
    _ = k.add (k.neg a) (k.add a c) := by rw [h]
    _ = k.add (k.add (k.neg a) a) c := (k.add_assoc _ _ _).symm
    _ = k.add k.zero c := by rw [field_neg_add]
    _ = c := k.zero_add c

private theorem field_neg_eq_of_add_zero (k : KField) {a b : k.Carrier}
    (h : k.add a b = k.zero) : b = k.neg a :=
  field_add_left_cancel k (by rw [h, k.add_neg])

private theorem field_neg_zero (k : KField) : k.neg k.zero = k.zero :=
  (field_neg_eq_of_add_zero k (k.zero_add k.zero)).symm

private theorem field_neg_neg (k : KField) (a : k.Carrier) : k.neg (k.neg a) = a :=
  (field_neg_eq_of_add_zero k (field_neg_add k a)).symm

private theorem field_mul_zero (k : KField) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  apply field_add_left_cancel k (a := k.mul a k.zero)
  rw [← k.left_distrib, k.zero_add, field_add_zero]

private theorem field_zero_mul (k : KField) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, field_mul_zero]

private theorem field_mul_one (k : KField) (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

private theorem field_right_distrib (k : KField) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

private theorem field_mul_neg (k : KField) (a b : k.Carrier) :
    k.mul a (k.neg b) = k.neg (k.mul a b) := by
  apply field_neg_eq_of_add_zero k
  rw [← k.left_distrib, k.add_neg, field_mul_zero]

private theorem field_neg_mul (k : KField) (a b : k.Carrier) :
    k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, field_mul_neg, k.mul_comm]

private theorem field_add_four (k : KField) (a b c d : k.Carrier) :
    k.add (k.add a b) (k.add c d) = k.add (k.add a c) (k.add b d) := by
  rw [k.add_assoc, ← k.add_assoc b c d, k.add_comm b c, k.add_assoc c b d, ← k.add_assoc]

private theorem alg_add_zero {k : KField} (R : KAlg k) (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem alg_neg_add {k : KField} (R : KAlg k) (x : R.Carrier) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem alg_add_left_cancel {k : KField} (R : KAlg k) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  calc
    b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [alg_neg_add]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add R.zero c := by rw [alg_neg_add]
    _ = c := R.zero_add c

private theorem alg_mul_zero {k : KField} (R : KAlg k) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply alg_add_left_cancel R (a := R.mul x R.zero)
  rw [← R.left_distrib, R.zero_add, alg_add_zero]

private theorem alg_zero_mul {k : KField} (R : KAlg k) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm, alg_mul_zero]

private theorem alg_right_distrib {k : KField} (R : KAlg k) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem alg_add_four {k : KField} (R : KAlg k) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem alg_smul_zero {k : KField} (R : KAlg k) (a : k.Carrier) : R.smul a R.zero = R.zero := by
  apply alg_add_left_cancel R (a := R.smul a R.zero)
  rw [← R.smul_add, R.zero_add, alg_add_zero]

private theorem alg_mul_smul_right {k : KField} (R : KAlg k) (a : k.Carrier) (x y : R.Carrier) :
    R.mul x (R.smul a y) = R.smul a (R.mul x y) := by
  rw [R.mul_comm, R.smul_mul_assoc, R.mul_comm]

private theorem alg_map_zero {k : KField} {C : Site} (O : AlgSheaf k C) {U V : C.Obj}
    (f : C.Hom U V) : O.map f (O.obj V).zero = (O.obj U).zero := by
  apply alg_add_left_cancel (O.obj U) (a := O.map f (O.obj V).zero)
  rw [← O.map_add, (O.obj V).zero_add, alg_add_zero]

private theorem vect_add_left_cancel {k : KField} (V : VectSpace k) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  calc
    b = V.add V.zero b := (V.zero_add b).symm
    _ = V.add (V.add (V.neg a) a) b := by rw [V.add_comm (V.neg a) a, V.add_neg]
    _ = V.add (V.neg a) (V.add a b) := V.add_assoc _ _ _
    _ = V.add (V.neg a) (V.add a c) := by rw [h]
    _ = V.add (V.add (V.neg a) a) c := (V.add_assoc _ _ _).symm
    _ = V.add V.zero c := by rw [V.add_comm (V.neg a) a, V.add_neg]
    _ = c := V.zero_add c

private theorem vect_hom_zero {k : KField} {S : Site} {F1 F2 : VectSheaf k S}
    (φ : VectSheafHom F1 F2) (U : S.Obj) :
    φ.app U (F1.obj U).zero = (F2.obj U).zero := by
  apply vect_add_left_cancel (F2.obj U) (a := φ.app U (F1.obj U).zero)
  rw [← φ.app_add, (F1.obj U).zero_add, (F2.obj U).add_comm _ (F2.obj U).zero, (F2.obj U).zero_add]

private theorem finSum_zero {k : KField} (R : KAlg k) :
    ∀ {n : Nat}, finSum R (fun _ : Fin n => R.zero) = R.zero
  | 0 => rfl
  | _ + 1 => by
    show R.add (finSum R (fun _ => R.zero)) R.zero = R.zero
    rw [finSum_zero R, R.zero_add]

private theorem finSum_congr {k : KField} (R : KAlg k) :
    ∀ {n : Nat} {f g : Fin n → R.Carrier}, (∀ i, f i = g i) → finSum R f = finSum R g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    show R.add (finSum R (fun i => f i.castSucc)) (f _) = R.add (finSum R (fun i => g i.castSucc)) (g _)
    rw [finSum_congr R (fun i => h i.castSucc), h]

private theorem finSum_add {k : KField} (R : KAlg k) :
    ∀ {n : Nat} (f g : Fin n → R.Carrier),
      finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | _ + 1, f, g => by
    show R.add (finSum R (fun i => R.add (f i.castSucc) (g i.castSucc))) (R.add (f _) (g _)) =
      R.add (R.add (finSum R (fun i => f i.castSucc)) (f _))
            (R.add (finSum R (fun i => g i.castSucc)) (g _))
    rw [finSum_add R, alg_add_four]

private theorem finSum_smul {k : KField} (R : KAlg k) (a : k.Carrier) :
    ∀ {n : Nat} (f : Fin n → R.Carrier),
      finSum R (fun i => R.smul a (f i)) = R.smul a (finSum R f)
  | 0, _ => (alg_smul_zero R a).symm
  | _ + 1, f => by
    show R.add (finSum R (fun i => R.smul a (f i.castSucc))) (R.smul a (f _)) =
      R.smul a (R.add (finSum R (fun i => f i.castSucc)) (f _))
    rw [finSum_smul R a, R.smul_add]

private theorem finSum_mul_left {k : KField} (R : KAlg k) (c : R.Carrier) :
    ∀ {n : Nat} (f : Fin n → R.Carrier),
      finSum R (fun i => R.mul c (f i)) = R.mul c (finSum R f)
  | 0, _ => (alg_mul_zero R c).symm
  | _ + 1, f => by
    show R.add (finSum R (fun i => R.mul c (f i.castSucc))) (R.mul c (f _)) =
      R.mul c (R.add (finSum R (fun i => f i.castSucc)) (f _))
    rw [finSum_mul_left R c, R.left_distrib]

private theorem finSum_mul_right {k : KField} (R : KAlg k) (c : R.Carrier) :
    ∀ {n : Nat} (f : Fin n → R.Carrier),
      finSum R (fun i => R.mul (f i) c) = R.mul (finSum R f) c
  | 0, _ => (alg_zero_mul R c).symm
  | _ + 1, f => by
    show R.add (finSum R (fun i => R.mul (f i.castSucc) c)) (R.mul (f _) c) =
      R.mul (R.add (finSum R (fun i => f i.castSucc)) (f _)) c
    rw [finSum_mul_right R c, alg_right_distrib]

private theorem finSum_swap {k : KField} (R : KAlg k) :
    ∀ {m n : Nat} (f : Fin m → Fin n → R.Carrier),
      finSum R (fun i => finSum R (fun j => f i j)) =
      finSum R (fun j => finSum R (fun i => f i j))
  | 0, n, _ => by
    show R.zero = finSum R (fun _ : Fin n => R.zero)
    exact (finSum_zero R).symm
  | _ + 1, _, f => by
    show R.add (finSum R (fun i => finSum R (fun j => f i.castSucc j))) (finSum R (fun j => f _ j)) =
      finSum R (fun j => R.add (finSum R (fun i => f i.castSucc j)) (f _ j))
    rw [finSum_swap R (fun i j => f i.castSucc j), ← finSum_add R]

private theorem finSum_map {k : KField} {C : Site} (O : AlgSheaf k C) {U V : C.Obj}
    (φ : C.Hom U V) :
    ∀ {n : Nat} (f : Fin n → (O.obj V).Carrier),
      O.map φ (finSum (O.obj V) f) = finSum (O.obj U) (fun i => O.map φ (f i))
  | 0, _ => alg_map_zero O φ
  | _ + 1, f => by
    show O.map φ ((O.obj V).add (finSum (O.obj V) (fun i => f i.castSucc)) (f _)) =
      (O.obj U).add (finSum (O.obj U) (fun i => O.map φ (f i.castSucc))) (O.map φ (f _))
    rw [O.map_add, finSum_map O φ]

private theorem finSum_single {k : KField} (R : KAlg k) :
    ∀ {n : Nat} (i : Fin n) (f : Fin n → R.Carrier),
      (∀ j, j ≠ i → f j = R.zero) → finSum R f = f i
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, f, h => by
    show R.add (finSum R (fun j : Fin n => f j.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) = f i
    by_cases hi : i.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      rw [h ⟨n, Nat.lt_succ_self n⟩ hne, alg_add_zero]
      have hsub := finSum_single R ⟨i.val, hi⟩ (fun j : Fin n => f j.castSucc) (by
        intro j hj
        apply h j.castSucc
        intro heq
        apply hj
        have hv := congrArg Fin.val heq; exact Fin.ext hv)
      have heq : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [hsub, heq]
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by show i.val = n; have := i.isLt; omega)
      have hinit : finSum R (fun j : Fin n => f j.castSucc) = R.zero := by
        rw [finSum_congr R (g := fun _ => R.zero), finSum_zero]
        intro j
        apply h j.castSucc
        intro heq
        have hv := congrArg Fin.val heq
        have hjlt : j.val < n := j.isLt
        simp at hv
        omega
      rw [hinit, R.zero_add, hi_eq]

private theorem matVec_kron {k : KField} (R : KAlg k) {n : Nat}
    (v : Fin n → R.Carrier) (i : Fin n) :
    matVec R (kron R) v i = v i := by
  unfold matVec
  rw [finSum_single R i]
  · unfold kron; rw [if_pos rfl, R.one_mul]
  · intro j hj
    unfold kron
    rw [if_neg (Ne.symm hj), alg_zero_mul]

private theorem matVec_matMul {k : KField} (R : KAlg k) {n : Nat}
    (A B : Fin n → Fin n → R.Carrier) (v : Fin n → R.Carrier) (i : Fin n) :
    matVec R (matMul R A B) v i = matVec R A (matVec R B v) i := by
  unfold matVec matMul
  calc
    finSum R (fun r => R.mul (finSum R (fun s => R.mul (A i s) (B s r))) (v r))
      = finSum R (fun r => finSum R (fun s => R.mul (R.mul (A i s) (B s r)) (v r))) := by
        apply finSum_congr; intro r; rw [← finSum_mul_right]
    _ = finSum R (fun s => finSum R (fun r => R.mul (R.mul (A i s) (B s r)) (v r))) :=
        finSum_swap R _
    _ = finSum R (fun s => R.mul (A i s) (finSum R (fun r => R.mul (B s r) (v r)))) := by
        apply finSum_congr; intro s
        rw [← finSum_mul_left]
        apply finSum_congr; intro r; exact R.mul_assoc _ _ _

private theorem matVec_add {k : KField} (R : KAlg k) {n : Nat}
    (A : Fin n → Fin n → R.Carrier) (v w : Fin n → R.Carrier) (i : Fin n) :
    matVec R A (fun r => R.add (v r) (w r)) i = R.add (matVec R A v i) (matVec R A w i) := by
  unfold matVec
  rw [← finSum_add]
  apply finSum_congr; intro r; exact R.left_distrib _ _ _

private theorem matVec_smul {k : KField} (R : KAlg k) {n : Nat}
    (A : Fin n → Fin n → R.Carrier) (a : k.Carrier) (v : Fin n → R.Carrier) (i : Fin n) :
    matVec R A (fun r => R.smul a (v r)) i = R.smul a (matVec R A v i) := by
  unfold matVec
  rw [← finSum_smul]
  apply finSum_congr; intro r; exact alg_mul_smul_right R a _ _

private theorem matVec_mul_left {k : KField} (R : KAlg k) {n : Nat}
    (A : Fin n → Fin n → R.Carrier) (c : R.Carrier) (v : Fin n → R.Carrier) (i : Fin n) :
    matVec R A (fun r => R.mul c (v r)) i = R.mul c (matVec R A v i) := by
  unfold matVec
  rw [← finSum_mul_left]
  apply finSum_congr; intro r
  rw [← R.mul_assoc, R.mul_comm (A i r) c, R.mul_assoc]

/-! ### Section 2: Part 1 — Isomorphism `VectSheaf k (stackSite C G) ≅ EquivSheaf k C G` -/

private def toEquivBase {k : KField} {C : Site} {G : GroupSheaf C}
    (F : VectSheaf k (stackSite C G)) : VectSheaf k C where
  obj := F.obj
  map := fun {U _} f x => F.map (f, (G.obj U).one) x
  map_id := fun U x => F.map_id U x
  map_comp := fun {U _ _} g f x => by
    have hcomp : (stackSite C G).comp (g, (G.obj _).one) (f, (G.obj U).one) =
        (C.comp g f, (G.obj U).one) := by
      change (C.comp g f, (G.obj U).mul (G.map f (G.obj _).one) (G.obj U).one) = _
      rw [G.map_one, (G.obj U).one_mul]
    exact (congrArg (fun q => F.map q x) hcomp.symm).trans (F.map_comp (g, (G.obj _).one) (f, (G.obj U).one) x)
  map_add := fun {U _} f x y => F.map_add (f, (G.obj U).one) x y
  map_smul := fun {U _} f a x => F.map_smul (f, (G.obj U).one) a x
  sheaf := by
    intro U c s hmatch
    apply F.sheaf U c s
    intro i j W g h hcomm
    rcases g with ⟨g1, γ1⟩
    rcases h with ⟨h1, γ2⟩
    let W' : C.Obj := W
    let g1' : C.Hom W' (C.coverObj c i) := g1
    let h1' : C.Hom W' (C.coverObj c j) := h1
    let γ1' : (G.obj W').Carrier := γ1
    let γ2' : (G.obj W').Carrier := γ2
    have h1eq : C.comp (C.coverMap c i) g1' = C.comp (C.coverMap c j) h1' :=
      congrArg Prod.fst hcomm
    have h2eq : γ1' = γ2' := by
      have hs : (G.obj W').mul (G.map g1' (G.obj (C.coverObj c i)).one) γ1' =
          (G.obj W').mul (G.map h1' (G.obj (C.coverObj c j)).one) γ2' :=
        congrArg Prod.snd hcomm
      rw [G.map_one, G.map_one, (G.obj W').one_mul, (G.obj W').one_mul] at hs
      exact hs
    have hfg : (g1', γ1') = (stackSite C G).comp (g1', (G.obj W').one) (C.id W', γ1') := by
      refine Prod.ext (C.comp_id g1').symm ?_
      change γ1' = (G.obj W').mul (G.map (C.id W') (G.obj W').one) γ1'
      rw [G.map_one, (G.obj W').one_mul]
    have hfh : (h1', γ2') = (stackSite C G).comp (h1', (G.obj W').one) (C.id W', γ2') := by
      refine Prod.ext (C.comp_id h1').symm ?_
      change γ2' = (G.obj W').mul (G.map (C.id W') (G.obj W').one) γ2'
      rw [G.map_one, (G.obj W').one_mul]
    have s1 := congrArg (fun q => F.map q (s i)) hfg
    have s2 := F.map_comp (g1, (G.obj W).one) (C.id W, γ1) (s i)
    have s3 := congrArg (fun γ => F.map (C.id W, γ) (F.map (g1, (G.obj W).one) (s i))) h2eq
    have s4 := congrArg (F.map (C.id W, γ2)) (hmatch i j W g1 h1 h1eq)
    have s5 := (F.map_comp (h1, (G.obj W).one) (C.id W, γ2) (s j)).symm
    have s6 := congrArg (fun q => F.map q (s j)) hfh.symm
    exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6

private def toEquivObj {k : KField} {C : Site} {G : GroupSheaf C}
    (F : VectSheaf k (stackSite C G)) : EquivSheaf k C G where
  base := toEquivBase F
  act := fun U g x => F.map (C.id U, (G.obj U).inv g) x
  act_one := fun U x => by
    rw [grp_inv_one]
    exact F.map_id U x
  act_mul := fun U g h x => by
    have hcomp : (C.id U, (G.obj U).inv ((G.obj U).mul g h)) =
        (stackSite C G).comp (C.id U, (G.obj U).inv h) (C.id U, (G.obj U).inv g) := by
      change (C.id U, (G.obj U).inv ((G.obj U).mul g h)) =
        (C.comp (C.id U) (C.id U), (G.obj U).mul (G.map (C.id U) ((G.obj U).inv h)) ((G.obj U).inv g))
      rw [C.id_comp, G.map_id, grp_inv_mul]
    exact (congrArg (fun q => F.map q x) hcomp).trans
      (F.map_comp (C.id U, (G.obj U).inv h) (C.id U, (G.obj U).inv g) x)
  act_add := fun U g x y => F.map_add (C.id U, (G.obj U).inv g) x y
  act_smul := fun U g a x => F.map_smul (C.id U, (G.obj U).inv g) a x
  act_nat := fun {U V} f g x => by
    have hpair :
        (stackSite C G).comp (C.id V, (G.obj V).inv g) (f, (G.obj U).one) =
        (stackSite C G).comp (f, (G.obj U).one) (C.id U, (G.obj U).inv (G.map f g)) := by
      refine Prod.ext ((C.id_comp f).trans (C.comp_id f).symm) ?_
      change (G.obj U).mul (G.map f ((G.obj V).inv g)) (G.obj U).one =
        (G.obj U).mul (G.map (C.id U) (G.obj U).one) ((G.obj U).inv (G.map f g))
      rw [(G.obj U).mul_one, G.map_one, (G.obj U).one_mul, grp_map_inv]
    exact ((F.map_comp (C.id V, (G.obj V).inv g) (f, (G.obj U).one) x).symm.trans
      (congrArg (fun q => F.map q x) hpair)).trans
      (F.map_comp (f, (G.obj U).one) (C.id U, (G.obj U).inv (G.map f g)) x)

private def toStackObj {k : KField} {C : Site} {G : GroupSheaf C}
    (E : EquivSheaf k C G) : VectSheaf k (stackSite C G) where
  obj := E.base.obj
  map := fun {U _} p x => E.act U ((G.obj U).inv p.2) (E.base.map p.1 x)
  map_id := fun U x =>
    ((congrArg (fun γ => E.act U γ (E.base.map (C.id U) x)) (grp_inv_one (G.obj U))).trans
      (congrArg (E.act U (G.obj U).one) (E.base.map_id U x))).trans (E.act_one U x)
  map_comp := fun {U V W} p2 p1 x => by
    rcases p2 with ⟨g, g2⟩
    rcases p1 with ⟨f, g1⟩
    let U' : C.Obj := U
    let V' : C.Obj := V
    let W' : C.Obj := W
    let g' : C.Hom V' W' := g
    let f' : C.Hom U' V' := f
    let g2' : (G.obj V').Carrier := g2
    let g1' : (G.obj U').Carrier := g1
    have s1 := congrArg (fun γ => E.act U' γ (E.base.map (C.comp g' f') x))
      (grp_inv_mul (G.obj U') (G.map f' g2') g1')
    have s2 := E.act_mul U' ((G.obj U').inv g1') ((G.obj U').inv (G.map f' g2')) (E.base.map (C.comp g' f') x)
    have s3 := congrArg (fun y => E.act U' ((G.obj U').inv g1') (E.act U' ((G.obj U').inv (G.map f' g2')) y))
      (E.base.map_comp g' f' x)
    have s4 := congrArg (fun γ => E.act U' ((G.obj U').inv g1') (E.act U' γ (E.base.map f' (E.base.map g' x))))
      (grp_map_inv G f' g2').symm
    have s5 := congrArg (E.act U' ((G.obj U').inv g1'))
      (E.act_nat f' ((G.obj V').inv g2') (E.base.map g' x)).symm
    exact (((s1.trans s2).trans s3).trans s4).trans s5
  map_add := fun {U _} p x y =>
    (congrArg (E.act U ((G.obj U).inv p.2)) (E.base.map_add p.1 x y)).trans
      (E.act_add U ((G.obj U).inv p.2) _ _)
  map_smul := fun {U _} p a x =>
    (congrArg (E.act U ((G.obj U).inv p.2)) (E.base.map_smul p.1 a x)).trans
      (E.act_smul U ((G.obj U).inv p.2) a _)
  sheaf := by
    intro U c s hmatch
    have hmatchC :
        ∀ (i j : C.CoverIdx c) (W : C.Obj)
          (g : C.Hom W (C.coverObj c i)) (h : C.Hom W (C.coverObj c j)),
          C.comp (C.coverMap c i) g = C.comp (C.coverMap c j) h →
          E.base.map g (s i) = E.base.map h (s j) := by
      intro i j W g h hcomm
      have hm := hmatch i j W (g, (G.obj W).one) (h, (G.obj W).one) (by
        change (C.comp (C.coverMap c i) g, (G.obj W).mul (G.map g (G.obj _).one) (G.obj W).one) =
          (C.comp (C.coverMap c j) h, (G.obj W).mul (G.map h (G.obj _).one) (G.obj W).one)
        rw [hcomm, G.map_one, G.map_one])
      change E.act W ((G.obj W).inv (G.obj W).one) (E.base.map g (s i)) =
        E.act W ((G.obj W).inv (G.obj W).one) (E.base.map h (s j)) at hm
      rw [grp_inv_one, E.act_one, E.act_one] at hm
      exact hm
    rcases E.base.sheaf U c s hmatchC with ⟨x, hx, huniq⟩
    refine ⟨x, ?_, ?_⟩
    · intro i
      change E.act _ ((G.obj _).inv (G.obj _).one) (E.base.map (C.coverMap c i) x) = s i
      rw [grp_inv_one, E.act_one]
      exact hx i
    · intro y hy
      apply huniq
      intro i
      have hyi := hy i
      change E.act _ ((G.obj _).inv (G.obj _).one) (E.base.map (C.coverMap c i) y) = s i at hyi
      rw [grp_inv_one, E.act_one] at hyi
      exact hyi

private def toEquivHom {k : KField} {C : Site} {G : GroupSheaf C}
    {F1 F2 : VectSheaf k (stackSite C G)} (φ : VectSheafHom F1 F2) :
    EquivSheafHom (toEquivObj F1) (toEquivObj F2) where
  toBase :=
    { app := φ.app
      app_add := φ.app_add
      app_smul := φ.app_smul
      nat := fun {U _} f x => φ.nat (f, (G.obj U).one) x }
  equiv := fun U g x => φ.nat (C.id U, (G.obj U).inv g) x

private def toStackHom {k : KField} {C : Site} {G : GroupSheaf C}
    {E1 E2 : EquivSheaf k C G} (ψ : EquivSheafHom E1 E2) :
    VectSheafHom (toStackObj E1) (toStackObj E2) where
  app := ψ.toBase.app
  app_add := ψ.toBase.app_add
  app_smul := ψ.toBase.app_smul
  nat := fun {U _} p x =>
    (ψ.equiv U ((G.obj U).inv p.2) (E1.base.map p.1 x)).trans
      (congrArg (E2.act U ((G.obj U).inv p.2)) (ψ.toBase.nat p.1 x))

private theorem toStack_toEquiv {k : KField} {C : Site} {G : GroupSheaf C}
    (F : VectSheaf k (stackSite C G)) : toStackObj (toEquivObj F) = F := by
  cases F with
  | mk obj map map_id map_comp map_add map_smul sheaf =>
    dsimp only [toStackObj, toEquivObj, toEquivBase]
    congr 1
    funext U V p x
    rcases p with ⟨f, g⟩
    let U' : C.Obj := U
    let V' : C.Obj := V
    let f' : C.Hom U' V' := f
    let g' : (G.obj U').Carrier := g
    have h1 := congrArg (fun γ => map (C.id U', γ) (map (f', (G.obj U').one) x)) (grp_inv_inv (G.obj U') g')
    have h2 := (map_comp (f', (G.obj U').one) (C.id U', g') x).symm
    have h3 : (stackSite C G).comp (f', (G.obj U').one) (C.id U', g') = (f', g') := by
      refine Prod.ext (C.comp_id f') ?_
      change (G.obj U').mul (G.map (C.id U') (G.obj U').one) g' = g'
      rw [G.map_one, (G.obj U').one_mul]
    exact (h1.trans h2).trans (congrArg (fun q => map q x) h3)

private theorem equivSheaf_ext {k : KField} {C : Site} {G : GroupSheaf C}
    {E1 E2 : EquivSheaf k C G}
    (hbase : E1.base = E2.base)
    (hact : ∀ (U : C.Obj) (g : (G.obj U).Carrier) (x : (E1.base.obj U).Carrier),
      HEq (E1.act U g x) (E2.act U g (cast (congrArg (fun b => (b.obj U).Carrier) hbase) x))) :
    E1 = E2 := by
  cases E1 with
  | mk b1 a1 _ _ _ _ _ =>
    cases E2 with
    | mk b2 a2 _ _ _ _ _ =>
      dsimp only at hbase hact
      subst hbase
      congr 1
      funext U g x
      exact eq_of_heq (hact U g x)

private theorem toEquiv_toStack {k : KField} {C : Site} {G : GroupSheaf C}
    (E : EquivSheaf k C G) : toEquivObj (toStackObj E) = E := by
  have hbase : (toEquivObj (toStackObj E)).base = E.base := by
    cases E with
    | mk base act act_one _ _ _ _ =>
      cases base with
      | mk obj map _ _ _ _ _ =>
        dsimp only [toEquivObj, toEquivBase, toStackObj]
        congr 1
        funext U V f x
        rw [grp_inv_one, act_one]
  apply equivSheaf_ext hbase
  intro U g x
  let x' : (E.base.obj U).Carrier := x
  have h1 := congrArg (fun γ => E.act U γ (E.base.map (C.id U) x')) (grp_inv_inv (G.obj U) g)
  have h2 := congrArg (E.act U g) (E.base.map_id U x')
  exact heq_of_eq (h1.trans h2)

private theorem part1_equiv (k : KField) (C : Site) (G : GroupSheaf C) :
    ∃ (toE : VectSheaf k (stackSite C G) → EquivSheaf k C G)
      (toS : EquivSheaf k C G → VectSheaf k (stackSite C G))
      (toEH : ∀ {F1 F2 : VectSheaf k (stackSite C G)},
        VectSheafHom F1 F2 → EquivSheafHom (toE F1) (toE F2))
      (toSH : ∀ {E1 E2 : EquivSheaf k C G},
        EquivSheafHom E1 E2 → VectSheafHom (toS E1) (toS E2)),
      (∀ F, toS (toE F) = F) ∧
      (∀ E, toE (toS E) = E) ∧
      (∀ F, toEH (vectSheafId F) = equivSheafId (toE F)) ∧
      (∀ E, toSH (equivSheafId E) = vectSheafId (toS E)) ∧
      (∀ {F1 F2 F3} (ψ : VectSheafHom F2 F3) (φ : VectSheafHom F1 F2),
        toEH (vectSheafComp ψ φ) = equivSheafComp (toEH ψ) (toEH φ)) ∧
      (∀ {E1 E2 E3} (ψ : EquivSheafHom E2 E3) (φ : EquivSheafHom E1 E2),
        toSH (equivSheafComp ψ φ) = vectSheafComp (toSH ψ) (toSH φ)) ∧
      (∀ {F1 F2} (φ1 φ2 : VectSheafHom F1 F2), toEH φ1 = toEH φ2 → φ1 = φ2) ∧
      (∀ {F1 F2} (ψ : EquivSheafHom (toE F1) (toE F2)),
        ∃ φ : VectSheafHom F1 F2, toEH φ = ψ) := by
  refine ⟨toEquivObj, toStackObj, toEquivHom, toStackHom,
    toStack_toEquiv, toEquiv_toStack, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F; rfl
  · intro E; rfl
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _; rfl
  · intro F1 F2 φ1 φ2 h
    cases φ1; cases φ2
    have happ : (toEquivHom _).toBase.app = (toEquivHom _).toBase.app :=
      congrArg (fun u => u.toBase.app) h
    cases happ
    rfl
  · intro F1 F2 ψ
    refine ⟨{
      app := ψ.toBase.app
      app_add := ψ.toBase.app_add
      app_smul := ψ.toBase.app_smul
      nat := fun {U V} p x => by
        rcases p with ⟨f, g⟩
        let U' : C.Obj := U
        let V' : C.Obj := V
        let f' : C.Hom U' V' := f
        let g' : (G.obj U').Carrier := g
        have hfg : (f', g') = (stackSite C G).comp (f', (G.obj U').one) (C.id U', (G.obj U').inv ((G.obj U').inv g')) := by
          refine Prod.ext (C.comp_id f').symm ?_
          change g' = (G.obj U').mul (G.map (C.id U') (G.obj U').one) ((G.obj U').inv ((G.obj U').inv g'))
          rw [G.map_one, (G.obj U').one_mul, grp_inv_inv]
        have h1 : ψ.toBase.app U' (F1.map (C.id U', (G.obj U').inv ((G.obj U').inv g')) (F1.map (f', (G.obj U').one) x)) =
            F2.map (C.id U', (G.obj U').inv ((G.obj U').inv g')) (ψ.toBase.app U' (F1.map (f', (G.obj U').one) x)) :=
          ψ.equiv U' ((G.obj U').inv g') (F1.map (f', (G.obj U').one) x)
        have h2 : ψ.toBase.app U' (F1.map (f', (G.obj U').one) x) =
            F2.map (f', (G.obj U').one) (ψ.toBase.app V' x) :=
          ψ.toBase.nat f' x
        have s1 := congrArg (fun q => ψ.toBase.app U' (F1.map q x)) hfg
        have s2 := congrArg (ψ.toBase.app U') (F1.map_comp (f', (G.obj U').one) (C.id U', (G.obj U').inv ((G.obj U').inv g')) x)
        have s3 := congrArg (F2.map (C.id U', (G.obj U').inv ((G.obj U').inv g'))) h2
        have s4 := (F2.map_comp (f', (G.obj U').one) (C.id U', (G.obj U').inv ((G.obj U').inv g')) (ψ.toBase.app V' x)).symm
        have s5 := congrArg (fun q => F2.map q (ψ.toBase.app V' x)) hfg.symm
        exact (((s1.trans s2).trans h1).trans s3).trans (s4.trans s5)
    }, by cases ψ; rfl⟩

/-! ### Section 3: Part 2 — Quasi-Coherent Sheaf Embedding `QCoh(BG) ↪ Sh_Vect(BG)` -/

private def qcohEquivSheaf (k : KField) (C : Site) (O : AlgSheaf k C) (G : GroupSheaf C)
    (n : Nat) (ρ : AlgRep k C O G n) : EquivSheaf k C G where
  base := freeVectSheaf k C O n
  act := fun U g v => matVec (O.obj U) (ρ.mat U g) v
  act_one := fun U v => funext fun i => by
    have hm : ρ.mat U (G.obj U).one = kron (O.obj U) := funext fun r => funext fun s => ρ.mat_one U r s
    rw [hm]; exact matVec_kron (O.obj U) v i
  act_mul := fun U g h v => funext fun i => by
    have hm : ρ.mat U ((G.obj U).mul g h) = matMul (O.obj U) (ρ.mat U g) (ρ.mat U h) :=
      funext fun r => funext fun s => ρ.mat_mul U g h r s
    rw [hm]; exact matVec_matMul (O.obj U) (ρ.mat U g) (ρ.mat U h) v i
  act_add := fun U g v w => funext fun i => matVec_add (O.obj U) (ρ.mat U g) v w i
  act_smul := fun U g a v => funext fun i => matVec_smul (O.obj U) (ρ.mat U g) a v i
  act_nat := fun {U V} f g v => funext fun i => by
    change O.map f (matVec (O.obj V) (ρ.mat V g) v i) =
      matVec (O.obj U) (ρ.mat U (G.map f g)) (fun r => O.map f (v r)) i
    unfold matVec
    rw [finSum_map]
    apply finSum_congr; intro r
    rw [O.map_mul, ρ.mat_nat]

private theorem part2_qcoh (k : KField) (C : Site) (O : AlgSheaf k C) (G : GroupSheaf C) :
    (∀ (n : Nat) (ρ : AlgRep k C O G n),
      ∃ E : EquivSheaf k C G,
        IsQCohSheaf k C O G n ρ E ∧
        ∀ (U : C.Obj) (g : (G.obj U).Carrier) (r : (O.obj U).Carrier)
          (v : Fin n → (O.obj U).Carrier) (i : Fin n),
          matVec (O.obj U) (ρ.mat U g) (fun j => (O.obj U).mul r (v j)) i =
          (O.obj U).mul r (matVec (O.obj U) (ρ.mat U g) v i)) ∧
    (∀ {m n : Nat} (ρ1 : AlgRep k C O G m) (ρ2 : AlgRep k C O G n)
       (E1 E2 : EquivSheaf k C G),
       IsQCohSheaf k C O G m ρ1 E1 →
       IsQCohSheaf k C O G n ρ2 E2 →
       AlgRepHom ρ1 ρ2 →
       Nonempty (EquivSheafHom E1 E2)) := by
  refine ⟨?_, ?_⟩
  · intro n ρ
    refine ⟨qcohEquivSheaf k C O G n ρ, ⟨rfl, rfl⟩, ?_⟩
    intro U g r v i
    exact matVec_mul_left (O.obj U) (ρ.mat U g) r v i
  · intro m n ρ1 ρ2 E1 E2 hE1 hE2 α
    cases E1 with
    | mk b1 act1 ao1 am1 aa1 as1 an1 =>
      cases E2 with
      | mk b2 act2 ao2 am2 aa2 as2 an2 =>
        rcases hE1 with ⟨hb1, ha1⟩
        rcases hE2 with ⟨hb2, ha2⟩
        dsimp only at hb1 hb2 ha1 ha2
        subst hb1; subst hb2
        dsimp only at ha1 ha2
        subst ha1; subst ha2
        refine ⟨{
          toBase :=
            { app := fun U v i => finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i j) (v j))
              app_add := fun U v w => funext fun i => by
                change finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i j) ((O.obj U).add (v j) (w j))) =
                  (O.obj U).add (finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i j) (v j)))
                                (finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i j) (w j)))
                rw [← finSum_add]
                apply finSum_congr; intro j; exact (O.obj U).left_distrib _ _ _
              app_smul := fun U a v => funext fun i => by
                change finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i j) ((O.obj U).smul a (v j))) =
                  (O.obj U).smul a (finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i j) (v j)))
                rw [← finSum_smul]
                apply finSum_congr; intro j; exact alg_mul_smul_right (O.obj U) a _ _
              nat := fun {U V} f v => funext fun i => by
                change finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i j) (O.map f (v j))) =
                  O.map f (finSum (O.obj V) (fun j => (O.obj V).mul (α.mat V i j) (v j)))
                symm
                rw [finSum_map]
                apply finSum_congr; intro j
                rw [O.map_mul, α.mat_nat] }
          equiv := fun U g v => funext fun i => by
            change finSum (O.obj U) (fun r => (O.obj U).mul (α.mat U i r) (matVec (O.obj U) (ρ1.mat U g) v r)) =
              matVec (O.obj U) (ρ2.mat U g) (fun r => finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U r j) (v j))) i
            unfold matVec
            calc
              finSum (O.obj U) (fun r => (O.obj U).mul (α.mat U i r) (finSum (O.obj U) (fun j => (O.obj U).mul (ρ1.mat U g r j) (v j))))
                = finSum (O.obj U) (fun r => finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U i r) ((O.obj U).mul (ρ1.mat U g r j) (v j)))) := by
                  apply finSum_congr; intro r; rw [← finSum_mul_left]
              _ = finSum (O.obj U) (fun j => finSum (O.obj U) (fun r => (O.obj U).mul ((O.obj U).mul (α.mat U i r) (ρ1.mat U g r j)) (v j))) := by
                  rw [finSum_swap]
                  apply finSum_congr; intro j; apply finSum_congr; intro r
                  exact ((O.obj U).mul_assoc _ _ _).symm
              _ = finSum (O.obj U) (fun j => (O.obj U).mul (finSum (O.obj U) (fun r => (O.obj U).mul (α.mat U i r) (ρ1.mat U g r j))) (v j)) := by
                  apply finSum_congr; intro j; rw [finSum_mul_right]
              _ = finSum (O.obj U) (fun j => (O.obj U).mul (finSum (O.obj U) (fun r => (O.obj U).mul (ρ2.mat U g i r) (α.mat U r j))) (v j)) := by
                  apply finSum_congr; intro j; rw [α.intertwine]
              _ = finSum (O.obj U) (fun j => finSum (O.obj U) (fun r => (O.obj U).mul ((O.obj U).mul (ρ2.mat U g i r) (α.mat U r j)) (v j))) := by
                  apply finSum_congr; intro j; rw [← finSum_mul_right]
              _ = finSum (O.obj U) (fun r => finSum (O.obj U) (fun j => (O.obj U).mul (ρ2.mat U g i r) ((O.obj U).mul (α.mat U r j) (v j)))) := by
                  rw [finSum_swap]
                  apply finSum_congr; intro r; apply finSum_congr; intro j
                  exact (O.obj U).mul_assoc _ _ _
              _ = finSum (O.obj U) (fun r => (O.obj U).mul (ρ2.mat U g i r) (finSum (O.obj U) (fun j => (O.obj U).mul (α.mat U r j) (v j)))) := by
                  apply finSum_congr; intro r; rw [finSum_mul_left]
        }⟩

/-! ### Section 4: Part 3 — Dual-Numbers Site Witness & Strict Separation -/

private inductive TwoObj : Type
  | pt : TwoObj
  | dual : TwoObj

private inductive TwoHom : TwoObj → TwoObj → Type
  | idPt : TwoHom .pt .pt
  | idDual : TwoHom .dual .dual
  | proj : TwoHom .dual .pt
  | sect : TwoHom .pt .dual
  | projSect : TwoHom .dual .dual

private def twoId : (X : TwoObj) → TwoHom X X
  | .pt => .idPt
  | .dual => .idDual

private def twoComp : {X Y Z : TwoObj} → TwoHom Y Z → TwoHom X Y → TwoHom X Z
  | _, _, _, .idPt, f => f
  | _, _, _, .idDual, f => f
  | _, _, _, .proj, .idDual => .proj
  | _, _, _, .proj, .sect => .idPt
  | _, _, _, .proj, .projSect => .proj
  | _, _, _, .sect, .idPt => .sect
  | _, _, _, .sect, .proj => .projSect
  | _, _, _, .projSect, .idDual => .projSect
  | _, _, _, .projSect, .sect => .sect
  | _, _, _, .projSect, .projSect => .projSect

private def twoSite : Site where
  Obj := TwoObj
  Hom := TwoHom
  id := twoId
  comp := twoComp
  id_comp := by intro X Y f; cases f <;> rfl
  comp_id := by intro X Y f; cases f <;> rfl
  comp_assoc := by
    intro W X Y Z h g f
    cases h <;> cases g <;> cases f <;> rfl
  Cover := fun _ => PUnit
  CoverIdx := fun _ => PUnit
  coverObj := fun {U} _ _ => U
  coverMap := fun {U} _ _ => twoId U

private def dualKAlg (k : KField) : KAlg k where
  Carrier := k.Carrier × k.Carrier
  zero := (k.zero, k.zero)
  one := (k.one, k.zero)
  add := fun x y => (k.add x.1 y.1, k.add x.2 y.2)
  neg := fun x => (k.neg x.1, k.neg x.2)
  mul := fun x y => (k.mul x.1 y.1, k.add (k.mul x.1 y.2) (k.mul x.2 y.1))
  smul := fun a x => (k.mul a x.1, k.mul a x.2)
  add_assoc := fun x y z => Prod.ext (k.add_assoc _ _ _) (k.add_assoc _ _ _)
  zero_add := fun x => Prod.ext (k.zero_add _) (k.zero_add _)
  add_neg := fun x => Prod.ext (k.add_neg _) (k.add_neg _)
  add_comm := fun x y => Prod.ext (k.add_comm _ _) (k.add_comm _ _)
  mul_assoc := fun x y z => Prod.ext (k.mul_assoc _ _ _) (by
    dsimp only
    rw [k.left_distrib, field_right_distrib, k.mul_assoc, k.mul_assoc, k.mul_assoc, k.add_assoc])
  one_mul := fun x => Prod.ext (k.one_mul _) (by
    dsimp only
    rw [k.one_mul, field_zero_mul, field_add_zero])
  mul_comm := fun x y => Prod.ext (k.mul_comm _ _) (by
    dsimp only
    rw [k.mul_comm x.1 y.2, k.mul_comm x.2 y.1, k.add_comm])
  left_distrib := fun x y z => Prod.ext (k.left_distrib _ _ _) (by
    dsimp only
    rw [k.left_distrib, k.left_distrib, field_add_four])
  one_smul := fun x => Prod.ext (k.one_mul _) (k.one_mul _)
  mul_smul := fun a b x => Prod.ext (k.mul_assoc _ _ _) (k.mul_assoc _ _ _)
  smul_add := fun a x y => Prod.ext (k.left_distrib _ _ _) (k.left_distrib _ _ _)
  add_smul := fun a b x => Prod.ext (field_right_distrib k _ _ _) (field_right_distrib k _ _ _)
  smul_mul_assoc := fun a x y => Prod.ext (k.mul_assoc _ _ _) (by
    dsimp only
    rw [k.left_distrib, k.mul_assoc, k.mul_assoc])

private def twoAlgObj (k : KField) : TwoObj → KAlg k
  | .pt => selfKAlg k
  | .dual => dualKAlg k

private def twoAlgMap (k : KField) :
    {U V : TwoObj} → TwoHom U V → (twoAlgObj k V).Carrier → (twoAlgObj k U).Carrier
  | _, _, .idPt, x => x
  | _, _, .idDual, x => x
  | _, _, .proj, a => (a, k.zero)
  | _, _, .sect, x => x.1
  | _, _, .projSect, x => (x.1, k.zero)

private def twoAlgSheaf (k : KField) : AlgSheaf k twoSite where
  obj := twoAlgObj k
  map := twoAlgMap k
  map_id := fun U x => by cases U <;> rfl
  map_comp := fun g f x => by cases g <;> cases f <;> rfl
  map_one := fun f => by cases f <;> rfl
  map_add := fun f x y => by
    cases f
    · rfl
    · rfl
    · exact Prod.ext rfl (k.zero_add k.zero).symm
    · rfl
    · exact Prod.ext rfl (k.zero_add k.zero).symm
  map_mul := fun f x y => by
    cases f
    · rfl
    · rfl
    · exact Prod.ext rfl (by
        let x' : k.Carrier := x
        let y' : k.Carrier := y
        change k.zero = k.add (k.mul x' k.zero) (k.mul k.zero y')
        rw [field_mul_zero, field_zero_mul, k.zero_add])
    · rfl
    · exact Prod.ext rfl (by
        change k.zero = k.add (k.mul x.1 k.zero) (k.mul k.zero y.1)
        rw [field_mul_zero, field_zero_mul, k.zero_add])
  map_smul := fun f a x => by
    cases f
    · rfl
    · rfl
    · exact Prod.ext rfl (field_mul_zero k a).symm
    · rfl
    · exact Prod.ext rfl (field_mul_zero k a).symm
  sheaf := fun U _ s _ => by
    refine ⟨s PUnit.unit, ?_, ?_⟩
    · intro i; cases i; cases U <;> rfl
    · intro y hy; have h := hy PUnit.unit; cases U <;> exact h

private def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl

private def z2Sheaf : GroupSheaf twoSite where
  obj := fun _ => z2Grp
  map := fun _ g => g
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl
  map_one := fun _ => rfl
  map_mul := fun _ _ _ => rfl
  sheaf := fun _ _ s _ => ⟨s PUnit.unit, fun i => by cases i; rfl, fun _ hy => hy PUnit.unit⟩

private def zeroVect (k : KField) : VectSpace k where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

private def e0Obj (k : KField) : TwoObj → VectSpace k
  | .pt => zeroVect k
  | .dual => algVect k (selfKAlg k)

private def e0Map (k : KField) :
    {U V : TwoObj} → TwoHom U V → (e0Obj k V).Carrier → (e0Obj k U).Carrier
  | _, _, .idPt, _ => PUnit.unit
  | _, _, .idDual, x => x
  | _, _, .proj, _ => k.zero
  | _, _, .sect, _ => PUnit.unit
  | _, _, .projSect, _ => k.zero

private def sheafE0 (k : KField) : EquivSheaf k twoSite z2Sheaf where
  base :=
    { obj := e0Obj k
      map := e0Map k
      map_id := fun U x => by cases U <;> rfl
      map_comp := fun g f x => by cases g <;> cases f <;> rfl
      map_add := fun f x y => by
        cases f
        · rfl
        · rfl
        · exact (k.zero_add k.zero).symm
        · rfl
        · exact (k.zero_add k.zero).symm
      map_smul := fun f a x => by
        cases f
        · rfl
        · rfl
        · exact (field_mul_zero k a).symm
        · rfl
        · exact (field_mul_zero k a).symm
      sheaf := fun U _ s _ => ⟨s PUnit.unit,
        fun i => by cases i; cases U <;> rfl,
        fun _ hy => by have h := hy PUnit.unit; cases U <;> exact h⟩ }
  act := fun _ _ x => x
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_add := fun _ _ _ _ => rfl
  act_smul := fun _ _ _ _ => rfl
  act_nat := fun _ _ _ => rfl

private def tauAct (k : KField) :
    (U : TwoObj) → Bool → (algVect k (twoAlgObj k U)).Carrier → (algVect k (twoAlgObj k U)).Carrier
  | .pt, _, x => x
  | .dual, false, x => x
  | .dual, true, x => (x.1, k.neg x.2)

private def sheafEτ (k : KField) : EquivSheaf k twoSite z2Sheaf where
  base :=
    { obj := fun U => algVect k (twoAlgObj k U)
      map := twoAlgMap k
      map_id := (twoAlgSheaf k).map_id
      map_comp := (twoAlgSheaf k).map_comp
      map_add := (twoAlgSheaf k).map_add
      map_smul := (twoAlgSheaf k).map_smul
      sheaf := (twoAlgSheaf k).sheaf }
  act := tauAct k
  act_one := fun U x => by cases U <;> rfl
  act_mul := fun U g h x => by
    cases U
    · rfl
    · cases g <;> cases h
      · rfl
      · rfl
      · rfl
      · exact Prod.ext rfl (field_neg_neg k x.2).symm
  act_add := fun U g x y => by
    cases U
    · rfl
    · cases g
      · rfl
      · refine Prod.ext rfl ?_
        let x2 : k.Carrier := x.2
        let y2 : k.Carrier := y.2
        change k.neg (k.add x2 y2) = k.add (k.neg x2) (k.neg y2)
        symm
        apply field_neg_eq_of_add_zero k
        rw [field_add_four, k.add_neg, k.add_neg, k.zero_add]
  act_smul := fun U g a x => by
    cases U
    · rfl
    · cases g
      · rfl
      · exact Prod.ext rfl (field_mul_neg k a x.2).symm
  act_nat := fun {U V} f g x => by
    cases f <;> cases g
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext rfl (field_neg_zero k).symm
    · rfl
    · rfl
    · rfl
    · exact Prod.ext rfl (field_neg_zero k).symm

private theorem e0_not_qcoh (k : KField) (n : Nat)
    (ρ : AlgRep k twoSite (twoAlgSheaf k) z2Sheaf n)
    (E : EquivSheaf k twoSite z2Sheaf)
    (hE : IsQCohSheaf k twoSite (twoAlgSheaf k) z2Sheaf n ρ E) :
    ¬ Nonempty (EquivSheafIso E (sheafE0 k)) := by
  rintro ⟨iso⟩
  cases E with
  | mk b act ao am aa as an =>
    rcases hE with ⟨hb, ha⟩
    dsimp only at hb ha
    subst hb; dsimp only at ha; subst ha
    cases n with
    | zero =>
      have h0 := iso.right_inv .dual k.zero
      have h1 := iso.right_inv .dual k.one
      have heq : iso.invHom.toBase.app .dual k.zero = iso.invHom.toBase.app .dual k.one :=
        funext fun i => Fin.elim0 i
      rw [heq] at h0
      exact k.one_ne_zero (h1.symm.trans h0)
    | succ m =>
      let v0 : Fin (m + 1) → k.Carrier := fun _ => k.zero
      let v1 : Fin (m + 1) → k.Carrier := fun _ => k.one
      have hpt : iso.toHom.toBase.app .pt v0 = iso.toHom.toBase.app .pt v1 := rfl
      have hinv : v0 = v1 := by
        rw [← iso.left_inv .pt v0, ← iso.left_inv .pt v1, hpt]
      exact k.one_ne_zero (congrFun hinv ⟨0, Nat.zero_lt_succ m⟩).symm

private theorem eTau_not_qcoh (k : KField) (h2 : k.add k.one k.one ≠ k.zero) (n : Nat)
    (ρ : AlgRep k twoSite (twoAlgSheaf k) z2Sheaf n)
    (E : EquivSheaf k twoSite z2Sheaf)
    (hE : IsQCohSheaf k twoSite (twoAlgSheaf k) z2Sheaf n ρ E) :
    ¬ Nonempty (EquivSheafIso E (sheafEτ k)) := by
  rintro ⟨iso⟩
  cases E with
  | mk b act ao am aa as an =>
    rcases hE with ⟨hb, ha⟩
    dsimp only at hb ha
    subst hb; dsimp only at ha; subst ha
    have hinj_pt : ∀ v w : Fin n → k.Carrier,
        iso.toHom.toBase.app .pt v = iso.toHom.toBase.app .pt w → v = w := by
      intro v w h
      rw [← iso.left_inv .pt v, ← iso.left_inv .pt w, h]
    match n with
    | 0 =>
      have h0 := iso.right_inv .pt k.zero
      have h1 := iso.right_inv .pt k.one
      have heq : iso.invHom.toBase.app .pt k.zero = iso.invHom.toBase.app .pt k.one :=
        funext fun i => Fin.elim0 i
      rw [heq] at h0
      exact k.one_ne_zero (h1.symm.trans h0)
    | m + 2 =>
      let e0 : Fin (m + 2) → k.Carrier := fun i => if i.val = 0 then k.one else k.zero
      let e1 : Fin (m + 2) → k.Carrier := fun i => if i.val = 1 then k.one else k.zero
      let c0 : k.Carrier := iso.toHom.toBase.app .pt e0
      let c1 : k.Carrier := iso.toHom.toBase.app .pt e1
      let v : Fin (m + 2) → k.Carrier := fun i =>
        k.add (k.mul c1 (e0 i)) (k.mul (k.neg c0) (e1 i))
      have hfv : iso.toHom.toBase.app .pt v = k.zero := by
        have hadd := iso.toHom.toBase.app_add .pt
          (fun i => k.mul c1 (e0 i)) (fun i => k.mul (k.neg c0) (e1 i))
        have hs1 := iso.toHom.toBase.app_smul .pt c1 e0
        have hs2 := iso.toHom.toBase.app_smul .pt (k.neg c0) e1
        change iso.toHom.toBase.app .pt (fun i => k.mul c1 (e0 i)) = k.mul c1 c0 at hs1
        change iso.toHom.toBase.app .pt (fun i => k.mul (k.neg c0) (e1 i)) = k.mul (k.neg c0) c1 at hs2
        change iso.toHom.toBase.app .pt v =
          k.add (iso.toHom.toBase.app .pt (fun i => k.mul c1 (e0 i)))
                (iso.toHom.toBase.app .pt (fun i => k.mul (k.neg c0) (e1 i))) at hadd
        rw [hadd, hs1, hs2]
        rw [field_neg_mul, k.mul_comm c0 c1, k.add_neg]
      have hf0 : iso.toHom.toBase.app .pt (fun _ => k.zero) = k.zero :=
        vect_hom_zero iso.toHom.toBase .pt
      have hv0 : v = fun _ => k.zero := hinj_pt v (fun _ => k.zero) (hfv.trans hf0.symm)
      have hc0_zero : c0 = k.zero := by
        have h1 := congrFun hv0 ⟨1, by omega⟩
        dsimp only [v, e0, e1] at h1
        rw [if_neg (by omega), if_pos rfl, field_mul_zero, k.zero_add, field_mul_one] at h1
        have hneg : k.neg (k.neg c0) = k.neg k.zero := congrArg k.neg h1
        rw [field_neg_neg, field_neg_zero] at hneg
        exact hneg
      have he0_zero : e0 = fun _ => k.zero := hinj_pt e0 (fun _ => k.zero) (hc0_zero.trans hf0.symm)
      have h10 := congrFun he0_zero ⟨0, by omega⟩
      dsimp only [e0] at h10
      rw [if_pos rfl] at h10
      exact k.one_ne_zero h10
    | 1 =>
      let v1 : Fin 1 → k.Carrier := fun _ => k.one
      have heq_pt := iso.toHom.equiv .pt true v1
      change iso.toHom.toBase.app .pt (matVec (selfKAlg k) (ρ.mat .pt true) v1) =
        iso.toHom.toBase.app .pt v1 at heq_pt
      have hact_pt : matVec (selfKAlg k) (ρ.mat .pt true) v1 = v1 :=
        hinj_pt _ _ heq_pt
      have hr_pt : ρ.mat .pt true ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = k.one := by
        have h0 := congrFun hact_pt ⟨0, Nat.zero_lt_one⟩
        change k.add k.zero (k.mul (ρ.mat .pt true ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) k.one) = k.one at h0
        rw [k.zero_add] at h0
        exact (field_mul_one k _).symm.trans h0
      have hr_dual : ρ.mat .dual true ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = (k.one, k.zero) := by
        have hnat := ρ.mat_nat TwoHom.proj true ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
        change (ρ.mat .pt true ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩, k.zero) =
          ρ.mat .dual true ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ at hnat
        rw [hr_pt] at hnat
        exact hnat.symm
      have hact_dual_triv :
          ∀ v : Fin 1 → (dualKAlg k).Carrier,
            matVec (dualKAlg k) (ρ.mat .dual true) v = v := by
        intro v
        funext i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi
        change (dualKAlg k).add (dualKAlg k).zero
          ((dualKAlg k).mul (ρ.mat .dual true ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (v ⟨0, Nat.zero_lt_one⟩)) = v ⟨0, Nat.zero_lt_one⟩
        rw [hr_dual, (dualKAlg k).zero_add]
        exact (dualKAlg k).one_mul _
      let y0 : k.Carrier × k.Carrier := (k.zero, k.one)
      let x0 := iso.invHom.toBase.app .dual y0
      have heq_dual := iso.toHom.equiv .dual true x0
      change iso.toHom.toBase.app .dual (matVec (dualKAlg k) (ρ.mat .dual true) x0) =
        tauAct k .dual true (iso.toHom.toBase.app .dual x0) at heq_dual
      rw [hact_dual_triv x0, iso.right_inv .dual y0] at heq_dual
      have hneg1 : k.one = k.neg k.one := congrArg Prod.snd heq_dual
      apply h2
      calc
        k.add k.one k.one = k.add k.one (k.neg k.one) := by rw [← hneg1]
        _ = k.zero := k.add_neg k.one

private theorem part3_separation (k : KField) (h2 : k.add k.one k.one ≠ k.zero) :
    ∃ (C : Site) (pt : C.Obj) (O : AlgSheaf k C) (G : GroupSheaf C)
      (E0 Eτ : EquivSheaf k C G),
      (∀ U : C.Obj, ∃ f : C.Hom U pt, ∀ g : C.Hom U pt, g = f) ∧
      O.obj pt = selfKAlg k ∧
      (∀ x : (E0.base.obj pt).Carrier, x = (E0.base.obj pt).zero) ∧
      (∃ (U : C.Obj) (x : (E0.base.obj U).Carrier), x ≠ (E0.base.obj U).zero) ∧
      (∀ (n : Nat) (ρ : AlgRep k C O G n) (E : EquivSheaf k C G),
        IsQCohSheaf k C O G n ρ E → ¬ Nonempty (EquivSheafIso E E0)) ∧
      (∀ U : C.Obj, Eτ.base.obj U = algVect k (O.obj U)) ∧
      (∀ (g : (G.obj pt).Carrier) (x : (Eτ.base.obj pt).Carrier), Eτ.act pt g x = x) ∧
      (∃ (U : C.Obj) (hU : Eτ.base.obj U = algVect k (O.obj U))
         (g : (G.obj U).Carrier) (r x : (O.obj U).Carrier),
         Eq.rec (motive := fun V _ => V.Carrier → V.Carrier) (Eτ.act U g) hU ((O.obj U).mul r x) ≠
         (O.obj U).mul r (Eq.rec (motive := fun V _ => V.Carrier → V.Carrier) (Eτ.act U g) hU x)) ∧
      (∀ (n : Nat) (ρ : AlgRep k C O G n) (E : EquivSheaf k C G),
        IsQCohSheaf k C O G n ρ E → ¬ Nonempty (EquivSheafIso E Eτ)) := by
  refine ⟨twoSite, .pt, twoAlgSheaf k, z2Sheaf, sheafE0 k, sheafEτ k,
    ?_, rfl, ?_, ?_, e0_not_qcoh k, ?_, ?_, ?_, eTau_not_qcoh k h2⟩
  · intro U
    cases U
    · exact ⟨.idPt, fun g => by cases g; rfl⟩
    · exact ⟨.proj, fun g => by cases g; rfl⟩
  · intro x; cases x; rfl
  · exact ⟨.dual, k.one, k.one_ne_zero⟩
  · intro _; rfl
  · intro _ _; rfl
  · refine ⟨.dual, rfl, true, (k.zero, k.one), (k.one, k.zero), ?_⟩
    intro heq
    have hmul : (dualKAlg k).mul (k.zero, k.one) (k.one, k.zero) = (k.zero, k.one) :=
      Prod.ext (field_zero_mul k k.one) (by
        change k.add (k.mul k.zero k.zero) (k.mul k.one k.one) = k.one
        rw [field_zero_mul, k.zero_add, k.one_mul])
    change tauAct k .dual true ((dualKAlg k).mul (k.zero, k.one) (k.one, k.zero)) =
      (dualKAlg k).mul (k.zero, k.one) (tauAct k .dual true (k.one, k.zero)) at heq
    have hact1 : tauAct k .dual true (k.one, k.zero) = (k.one, k.zero) :=
      Prod.ext rfl (field_neg_zero k)
    rw [hmul, hact1, hmul] at heq
    have hneg1 : k.neg k.one = k.one := congrArg Prod.snd heq
    apply h2
    calc
      k.add k.one k.one = k.add k.one (k.neg k.one) := by rw [hneg1]
      _ = k.zero := k.add_neg k.one

end OMA.S_mo_471083

theorem OMA.solution : type_of% @OMA.S_mo_471083.main :=
  ⟨OMA.S_mo_471083.part1_equiv,
   OMA.S_mo_471083.part2_qcoh,
   OMA.S_mo_471083.part3_separation⟩
