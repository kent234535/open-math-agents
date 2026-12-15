import OMAStatements.S_mo_288509

namespace OMA.P_mo_288509

open OMA.S_mo_288509

/-! ## Group Helpers -/

private theorem grp_mul_inv (G : Grp) (a : G.carrier) : G.mul a (G.inv a) = G.one := by
  let x := G.mul a (G.inv a)
  have hxx : G.mul x x = x := by
    show G.mul (G.mul a (G.inv a)) (G.mul a (G.inv a)) = G.mul a (G.inv a)
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a (G.inv a), G.inv_mul, G.one_mul]
  have h1 : G.one = G.mul (G.inv x) x := (G.inv_mul x).symm
  have h2 : G.mul (G.inv x) x = G.mul (G.inv x) (G.mul x x) := by rw [hxx]
  have h3 : G.mul (G.inv x) (G.mul x x) = x := by
    rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  exact (h1.trans (h2.trans h3)).symm

private theorem grp_mul_one (G : Grp) (a : G.carrier) : G.mul a G.one = a := by
  rw [← G.inv_mul a, ← G.mul_assoc, grp_mul_inv, G.one_mul]

private theorem grp_inv_unique (G : Grp) (a b : G.carrier) (h : G.mul b a = G.one) :
    b = G.inv a := by
  calc
    b = G.mul b G.one := (grp_mul_one G b).symm
    _ = G.mul b (G.mul a (G.inv a)) := by rw [grp_mul_inv]
    _ = G.mul (G.mul b a) (G.inv a) := by rw [G.mul_assoc]
    _ = G.mul G.one (G.inv a) := by rw [h]
    _ = G.inv a := G.one_mul (G.inv a)

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one :=
  (grp_inv_unique G G.one G.one (G.one_mul G.one)).symm

private theorem grp_inv_inv (G : Grp) (a : G.carrier) : G.inv (G.inv a) = a :=
  (grp_inv_unique G (G.inv a) a (grp_mul_inv G a)).symm

private theorem grp_inv_mul_dist (G : Grp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply (grp_inv_unique G (G.mul a b) (G.mul (G.inv b) (G.inv a)) _).symm
  rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h' := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h'
  exact h'

private theorem hom_map_one (G H : Grp) (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h : H.mul (f.toFun G.one) (f.toFun G.one) = f.toFun G.one := by
    rw [← f.map_mul, G.one_mul]
  have h1 : H.one = H.mul (H.inv (f.toFun G.one)) (f.toFun G.one) := (H.inv_mul _).symm
  have h2 : H.mul (H.inv (f.toFun G.one)) (f.toFun G.one) =
      H.mul (H.inv (f.toFun G.one)) (H.mul (f.toFun G.one) (f.toFun G.one)) := by rw [h]
  have h3 : H.mul (H.inv (f.toFun G.one)) (H.mul (f.toFun G.one) (f.toFun G.one)) =
      f.toFun G.one := by rw [← H.mul_assoc, H.inv_mul, H.one_mul]
  exact (h1.trans (h2.trans h3)).symm

private theorem hom_map_inv (G H : Grp) (f : GrpHom G H) (a : G.carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply grp_inv_unique H (f.toFun a) (f.toFun (G.inv a))
  rw [← f.map_mul, G.inv_mul, hom_map_one]

/-! ## Part 1: Invariance, Quotient Monotonicity, and Submultiplicativity -/

private theorem ball_mono {G : Grp} {S : List G.carrier} {m n : Nat} {g : G.carrier}
    (hmn : m ≤ n) (hb : Ball G S m g) : Ball G S n g := by
  induction hb generalizing n with
  | one _ => exact Ball.one n
  | step_pos hs _ ih =>
    cases n with
    | zero => omega
    | succ k => exact Ball.step_pos hs (ih (by omega))
  | step_neg hs _ ih =>
    cases n with
    | zero => omega
    | succ k => exact Ball.step_neg hs (ih (by omega))

private theorem ball_mul {G : Grp} {S : List G.carrier} {m n : Nat} {g1 g2 : G.carrier}
    (h1 : Ball G S m g1) (h2 : Ball G S n g2) : Ball G S (m + n) (G.mul g1 g2) := by
  induction h1 with
  | one k =>
    rw [G.one_mul]
    exact ball_mono (Nat.le_add_left n k) h2
  | step_pos hs _ ih =>
    rw [G.mul_assoc, Nat.succ_add]
    exact Ball.step_pos hs ih
  | step_neg hs _ ih =>
    rw [G.mul_assoc, Nat.succ_add]
    exact Ball.step_neg hs ih

private theorem ball_inv {G : Grp} {S : List G.carrier} {n : Nat} {g : G.carrier}
    (hb : Ball G S n g) : Ball G S n (G.inv g) := by
  induction hb with
  | one k =>
    rw [grp_inv_one]
    exact Ball.one k
  | @step_pos _ s _ hs _ ih =>
    rw [grp_inv_mul_dist]
    have h1 : Ball G S 1 (G.inv s) := by
      have h0 := Ball.step_neg hs (Ball.one 0)
      rw [grp_mul_one] at h0
      exact h0
    exact ball_mul ih h1
  | @step_neg _ s _ hs _ ih =>
    rw [grp_inv_mul_dist, grp_inv_inv]
    have h1 : Ball G S 1 s := by
      have h0 := Ball.step_pos hs (Ball.one 0)
      rw [grp_mul_one] at h0
      exact h0
    exact ball_mul ih h1

private theorem ball_hom (G Q : Grp) (f : GrpHom G Q) (S : List G.carrier)
    (n : Nat) (g : G.carrier) (hb : Ball G S n g) :
    Ball Q (S.map f.toFun) n (f.toFun g) := by
  induction hb with
  | one k =>
    rw [hom_map_one]
    exact Ball.one k
  | step_pos hs _ ih =>
    rw [f.map_mul]
    exact Ball.step_pos (List.mem_map_of_mem hs) ih
  | step_neg hs _ ih =>
    rw [f.map_mul, hom_map_inv]
    exact Ball.step_neg (List.mem_map_of_mem hs) ih

private theorem list_ball_bound (G : Grp) (S1 S2 : List G.carrier)
    (h : ∀ s ∈ S1, ∃ k, Ball G S2 k s) : ∃ C, ∀ s ∈ S1, Ball G S2 C s := by
  induction S1 with
  | nil => exact ⟨0, fun _ hm => nomatch hm⟩
  | cons a as ih =>
    rcases h a (List.mem_cons_self ..) with ⟨k, hk⟩
    rcases ih (fun s hs => h s (List.mem_cons_of_mem a hs)) with ⟨C, hC⟩
    refine ⟨max k C, fun s hs => ?_⟩
    cases hs with
    | head => exact ball_mono (Nat.le_max_left k C) hk
    | tail _ htail => exact ball_mono (Nat.le_max_right k C) (hC s htail)

private theorem ball_change_one (G : Grp) (S1 S2 : List G.carrier) (C : Nat)
    (hC : ∀ s ∈ S1, Ball G S2 C s) {n : Nat} {g : G.carrier}
    (hb : Ball G S1 n g) : Ball G S2 (C * n) g := by
  induction hb with
  | one k => exact Ball.one (C * k)
  | step_pos hs _ ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact ball_mul (hC _ hs) ih
  | step_neg hs _ ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact ball_mul (ball_inv (hC _ hs)) ih

private theorem part1_change_gen (G : Grp) (S1 S2 : List G.carrier)
    (h12 : ∀ s ∈ S1, ∃ k, Ball G S2 k s)
    (h21 : ∀ s ∈ S2, ∃ k, Ball G S1 k s) :
    ∃ C ≥ 1, ∀ n g,
      (Ball G S1 n g → Ball G S2 (C * n) g) ∧
      (Ball G S2 n g → Ball G S1 (C * n) g) := by
  rcases list_ball_bound G S1 S2 h12 with ⟨C1, hC1⟩
  rcases list_ball_bound G S2 S1 h21 with ⟨C2, hC2⟩
  let C := max 1 (max C1 C2)
  refine ⟨C, Nat.le_max_left 1 (max C1 C2), fun n g => ⟨?_, ?_⟩⟩
  · intro hb
    have hC1' : ∀ s ∈ S1, Ball G S2 C s := fun s hs =>
      ball_mono (Nat.le_trans (Nat.le_max_left C1 C2) (Nat.le_max_right 1 _)) (hC1 s hs)
    exact ball_change_one G S1 S2 C hC1' hb
  · intro hb
    have hC2' : ∀ s ∈ S2, Ball G S1 C s := fun s hs =>
      ball_mono (Nat.le_trans (Nat.le_max_right C1 C2) (Nat.le_max_right 1 _)) (hC2 s hs)
    exact ball_change_one G S2 S1 C hC2' hb

/-! ## Part 2: Grigorchuk's `exp(sqrt(n))` Subset-Product Growth Criterion -/

private def extendBoolFun {m : Nat} (b : Bool) (f : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else b

private theorem extendBoolFun_inj {m : Nat} {b1 b2 : Bool} {f1 f2 : Fin m → Bool}
    (h : extendBoolFun b1 f1 = extendBoolFun b2 f2) : b1 = b2 ∧ f1 = f2 := by
  have hb : b1 = b2 := by
    have hm := congrFun h ⟨m, Nat.lt_succ_self m⟩
    simp [extendBoolFun] at hm
    exact hm
  have hf : f1 = f2 := by
    funext i
    have hi := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp [extendBoolFun, i.isLt] at hi
    exact hi
  exact ⟨hb, hf⟩

private def allBoolFuns : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => False.elim (Nat.not_lt_zero _ i.isLt)]
  | m + 1 =>
    (allBoolFuns m).map (extendBoolFun false) ++ (allBoolFuns m).map (extendBoolFun true)

private theorem allBoolFuns_length (m : Nat) : (allBoolFuns m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [allBoolFuns, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem list_nodup_map_inj {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hfab⟩
    exact hnd.1 (hinj b a hfab ▸ hb)

private theorem allBoolFuns_nodup (m : Nat) : (allBoolFuns m).Nodup := by
  induction m with
  | zero => simp [allBoolFuns]
  | succ k ih =>
    simp only [allBoolFuns]
    rw [List.nodup_append]
    refine ⟨list_nodup_map_inj (fun _ _ h => (extendBoolFun_inj h).2) ih,
            list_nodup_map_inj (fun _ _ h => (extendBoolFun_inj h).2) ih, ?_⟩
    intro a ha b hb hab
    rw [List.mem_map] at ha hb
    rcases ha with ⟨f1, _, rfl⟩
    rcases hb with ⟨f2, _, rfl⟩
    have hfalse := (extendBoolFun_inj hab).1
    cases hfalse

private theorem subsetProd_ball (G : Grp) (S : List G.carrier) (C : Nat) (x : Nat → G.carrier)
    (hx : ∀ k, Ball G S (C * (k + 1)) (x k)) :
    ∀ (m : Nat) (f : Fin m → Bool), Ball G S (C * (m * m)) (subsetProd G x m f)
  | 0, _ => Ball.one 0
  | m + 1, f => by
    simp only [subsetProd]
    have hrest := subsetProd_ball G S C x hx m (fun i => f ⟨i.val, by omega⟩)
    by_cases hfm : f ⟨m, by omega⟩ = true
    · rw [if_pos hfm]
      have hmul := ball_mul (hx m) hrest
      have hle2 : C * (m + 1) + C * (m * m) ≤ C * ((m + 1) * (m + 1)) := by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        have hstep : m + 1 + m * m ≤ (m + 1) * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        exact hstep
      exact ball_mono hle2 hmul
    · rw [if_neg hfm]
      have hstep : m * m ≤ (m + 1) * (m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      exact ball_mono (Nat.mul_le_mul_left C hstep) hrest

private theorem part2_grigorchuk (G : Grp) (S : List G.carrier) (C : Nat) (x : Nat → G.carrier)
    (_hC : C ≥ 1)
    (hx : ∀ k, Ball G S (C * (k + 1)) (x k))
    (hinj : ∀ m (f1 f2 : Fin m → Bool), subsetProd G x m f1 = subsetProd G x m f2 → f1 = f2)
    (m : Nat) (_hm : m ≥ 1) :
    ∃ L : List G.carrier,
      L.Nodup ∧ L.length = 2 ^ m ∧ ∀ g ∈ L, Ball G S (C * (m * m)) g := by
  refine ⟨(allBoolFuns m).map (subsetProd G x m), ?_, ?_, ?_⟩
  · exact list_nodup_map_inj (hinj m) (allBoolFuns_nodup m)
  · rw [List.length_map, allBoolFuns_length]
  · intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨f, _, rfl⟩
    exact subsetProd_ball G S C x hx m f

/-! ## Part 3: Residually Finite Exponential-Growth Witness `SL_2(Z)` -/

private theorem sl2z_ext {M N : SL2ZMat}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp only at ha hb hc hd; subst ha hb hc hd; rfl

private theorem det_mul_id (a b c d a' b' c' d' : Int) :
    (a * a' + b * c') * (c * b' + d * d') - (a * b' + b * d') * (c * a' + d * c') =
    (a * d - b * c) * (a' * d' - b' * c') := by
  have h1 : (a * a' + b * c') * (c * b' + d * d') =
      a * a' * c * b' + a * a' * d * d' + b * c' * c * b' + b * c' * d * d' := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  have h2 : (a * b' + b * d') * (c * a' + d * c') =
      a * b' * c * a' + a * b' * d * c' + b * d' * c * a' + b * d' * d * c' := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  have h3 : (a * d - b * c) * (a' * d' - b' * c') =
      a * d * a' * d' - a * d * b' * c' - b * c * a' * d' + b * c * b' * c' := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]; omega
  have c1 : a * a' * c * b' = a * b' * c * a' := by
    calc a * a' * c * b' = a * (a' * c) * b' := by rw [Int.mul_assoc a a' c]
      _ = a * (c * a') * b' := by rw [Int.mul_comm a' c]
      _ = a * c * (a' * b') := by rw [← Int.mul_assoc a c a', Int.mul_assoc]
      _ = a * c * (b' * a') := by rw [Int.mul_comm a' b']
      _ = a * (c * b') * a' := by rw [Int.mul_assoc a c (b' * a'), ← Int.mul_assoc c b' a', ← Int.mul_assoc]
      _ = a * (b' * c) * a' := by rw [Int.mul_comm c b']
      _ = a * b' * c * a' := by rw [← Int.mul_assoc a b' c]
  have c2 : a * a' * d * d' = a * d * a' * d' := by
    calc a * a' * d * d' = a * (a' * d) * d' := by rw [Int.mul_assoc a a' d]
      _ = a * (d * a') * d' := by rw [Int.mul_comm a' d]
      _ = a * d * a' * d' := by rw [← Int.mul_assoc a d a']
  have c3 : b * c' * c * b' = b * c * b' * c' := by
    calc b * c' * c * b' = b * (c' * c) * b' := by rw [Int.mul_assoc b c' c]
      _ = b * (c * c') * b' := by rw [Int.mul_comm c' c]
      _ = b * c * (c' * b') := by rw [← Int.mul_assoc b c c', Int.mul_assoc]
      _ = b * c * (b' * c') := by rw [Int.mul_comm c' b']
      _ = b * c * b' * c' := by rw [← Int.mul_assoc]
  have c4 : b * c' * d * d' = b * d' * d * c' := by
    calc b * c' * d * d' = b * (c' * d) * d' := by rw [Int.mul_assoc b c' d]
      _ = b * (d * c') * d' := by rw [Int.mul_comm c' d]
      _ = b * d * (c' * d') := by rw [← Int.mul_assoc b d c', Int.mul_assoc]
      _ = b * d * (d' * c') := by rw [Int.mul_comm c' d']
      _ = b * (d * d') * c' := by rw [Int.mul_assoc b d (d' * c'), ← Int.mul_assoc d d' c', ← Int.mul_assoc]
      _ = b * (d' * d) * c' := by rw [Int.mul_comm d d']
      _ = b * d' * d * c' := by rw [← Int.mul_assoc b d' d]
  have c5 : a * b' * d * c' = a * d * b' * c' := by
    calc a * b' * d * c' = a * (b' * d) * c' := by rw [Int.mul_assoc a b' d]
      _ = a * (d * b') * c' := by rw [Int.mul_comm b' d]
      _ = a * d * b' * c' := by rw [← Int.mul_assoc a d b']
  have c6 : b * d' * c * a' = b * c * a' * d' := by
    calc b * d' * c * a' = b * (d' * c) * a' := by rw [Int.mul_assoc b d' c]
      _ = b * (c * d') * a' := by rw [Int.mul_comm d' c]
      _ = b * c * (d' * a') := by rw [← Int.mul_assoc b c d', Int.mul_assoc]
      _ = b * c * (a' * d') := by rw [Int.mul_comm d' a']
      _ = b * c * a' * d' := by rw [← Int.mul_assoc]
  rw [h1, h2, h3, c1, c2, c3, c4, c5, c6]
  omega

private abbrev sl2zGrp : Grp where
  carrier := SL2ZMat
  one := ⟨1, 0, 0, 1, rfl⟩
  mul M N :=
    ⟨M.a * N.a + M.b * N.c,
     M.a * N.b + M.b * N.d,
     M.c * N.a + M.d * N.c,
     M.c * N.b + M.d * N.d, by
      rw [det_mul_id, M.det_one, N.det_one]; rfl⟩
  inv M :=
    ⟨M.d, -M.b, -M.c, M.a, by
      have h := M.det_one
      rw [Int.mul_comm M.d M.a, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      exact h⟩
  mul_assoc M N P := by
    apply sl2z_ext <;> simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega
  one_mul M := by
    apply sl2z_ext <;> simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  inv_mul M := by
    apply sl2z_ext
    · dsimp only
      have h := M.det_one
      rw [Int.mul_comm M.d M.a, Int.neg_mul]
      omega
    · dsimp only; rw [Int.mul_comm M.d M.b, Int.neg_mul]; omega
    · dsimp only; rw [Int.neg_mul, Int.mul_comm M.c M.a]; omega
    · dsimp only
      have h := M.det_one
      rw [Int.neg_mul, Int.mul_comm M.c M.b]
      omega

/-- Finite quotient group `SL_2(Z / qZ)` for `q ≥ 2`. -/
private structure SL2Mod (q : Nat) where
  a : Int
  b : Int
  c : Int
  d : Int
  ha0 : 0 ≤ a
  haq : a < (q : Int)
  hb0 : 0 ≤ b
  hbq : b < (q : Int)
  hc0 : 0 ≤ c
  hcq : c < (q : Int)
  hd0 : 0 ≤ d
  hdq : d < (q : Int)
  det_mod : (a * d - b * c) % (q : Int) = 1 % (q : Int)

private theorem sl2mod_ext {q : Nat} {M N : SL2Mod q}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp only at ha hb hc hd; subst ha hb hc hd; rfl

private theorem emod_pos_ge2 {q : Nat} (hq : q ≥ 2) : (0 : Int) < (q : Int) := by omega

private theorem emod_mul_left (x y q : Int) : (x % q * y) % q = (x * y) % q := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem emod_mul_right (x y q : Int) : (x * (y % q)) % q = (x * y) % q := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem emod_one_eq_one {q : Nat} (hq : q ≥ 2) : (1 : Int) % (q : Int) = 1 :=
  Int.emod_eq_of_lt (by omega) (by omega)

private theorem emod_mul_entry (x y z w q : Int) :
    ((x % q) * (y % q) + (z % q) * (w % q)) % q = (x * y + z * w) % q := by
  rw [Int.add_emod, emod_mul_left, emod_mul_right, emod_mul_left, emod_mul_right, ← Int.add_emod]

private theorem emod_det_entry (x y z w q : Int) :
    ((x % q) * (y % q) - (z % q) * (w % q)) % q = (x * y - z * w) % q := by
  rw [Int.sub_emod, emod_mul_left, emod_mul_right, emod_mul_left, emod_mul_right, ← Int.sub_emod]

private abbrev sl2modGrp (q : Nat) (hq : q ≥ 2) : Grp where
  carrier := SL2Mod q
  one :=
    ⟨1, 0, 0, 1, by omega, by omega, by omega, by omega,
     by omega, by omega, by omega, by omega, by simp⟩
  mul M N :=
    ⟨(M.a * N.a + M.b * N.c) % (q : Int),
     (M.a * N.b + M.b * N.d) % (q : Int),
     (M.c * N.a + M.d * N.c) % (q : Int),
     (M.c * N.b + M.d * N.d) % (q : Int),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq), by
      rw [emod_det_entry, det_mul_id, Int.mul_emod, M.det_mod, N.det_mod,
          emod_one_eq_one hq, Int.one_mul]
      exact emod_one_eq_one hq⟩
  inv M :=
    ⟨M.d % (q : Int),
     (-M.b) % (q : Int),
     (-M.c) % (q : Int),
     M.a % (q : Int),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq), by
      rw [emod_det_entry, Int.mul_comm M.d M.a, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      exact M.det_mod⟩
  mul_assoc M N P := by
    apply sl2mod_ext
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.add_emod (M.a * _), emod_mul_right, emod_mul_right, ← Int.add_emod]
      congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.add_emod (M.a * _), emod_mul_right, emod_mul_right, ← Int.add_emod]
      congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.add_emod (M.c * _), emod_mul_right, emod_mul_right, ← Int.add_emod]
      congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.add_emod (M.c * _), emod_mul_right, emod_mul_right, ← Int.add_emod]
      congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  one_mul M := by
    apply sl2mod_ext
    · simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
      exact Int.emod_eq_of_lt M.ha0 M.haq
    · simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
      exact Int.emod_eq_of_lt M.hb0 M.hbq
    · simp only [Int.one_mul, Int.zero_mul, Int.zero_add]
      exact Int.emod_eq_of_lt M.hc0 M.hcq
    · simp only [Int.one_mul, Int.zero_mul, Int.zero_add]
      exact Int.emod_eq_of_lt M.hd0 M.hdq
  inv_mul M := by
    apply sl2mod_ext
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.mul_comm M.d M.a, Int.neg_mul, ← Int.sub_eq_add_neg, M.det_mod, emod_one_eq_one hq]
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.mul_comm M.d M.b, Int.neg_mul, Int.add_right_neg, Int.zero_emod]
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.neg_mul, Int.mul_comm M.c M.a, Int.add_left_neg, Int.zero_emod]
    · dsimp only
      rw [Int.add_emod, emod_mul_left, emod_mul_left, ← Int.add_emod,
          Int.neg_mul, Int.mul_comm M.c M.b, Int.add_comm, ← Int.sub_eq_add_neg,
          M.det_mod, emod_one_eq_one hq]

private def modQHom (q : Nat) (hq : q ≥ 2) : GrpHom sl2zGrp (sl2modGrp q hq) where
  toFun M :=
    ⟨M.a % (q : Int), M.b % (q : Int), M.c % (q : Int), M.d % (q : Int),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq),
     Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (emod_pos_ge2 hq), by
      rw [emod_det_entry, M.det_one]⟩
  map_mul M N := by
    apply sl2mod_ext <;> exact (emod_mul_entry _ _ _ _ _).symm

private def enumSL2Mod (q : Nat) : List (SL2Mod q) :=
  (List.range q).flatMap fun a =>
  (List.range q).flatMap fun b =>
  (List.range q).flatMap fun c =>
  (List.range q).flatMap fun d =>
    if ha : a < q then
    if hb : b < q then
    if hc : c < q then
    if hd : d < q then
    if hdet : ((a : Int) * (d : Int) - (b : Int) * (c : Int)) % (q : Int) = 1 % (q : Int) then
      [⟨(a : Int), (b : Int), (c : Int), (d : Int),
        Int.natCast_nonneg a, Int.ofNat_lt.mpr ha,
        Int.natCast_nonneg b, Int.ofNat_lt.mpr hb,
        Int.natCast_nonneg c, Int.ofNat_lt.mpr hc,
        Int.natCast_nonneg d, Int.ofNat_lt.mpr hd, hdet⟩]
    else []
    else []
    else []
    else []
    else []

private theorem mem_enumSL2Mod (q : Nat) (y : SL2Mod q) : y ∈ enumSL2Mod q := by
  have ha_eq : (y.a.toNat : Int) = y.a := Int.toNat_of_nonneg y.ha0
  have hb_eq : (y.b.toNat : Int) = y.b := Int.toNat_of_nonneg y.hb0
  have hc_eq : (y.c.toNat : Int) = y.c := Int.toNat_of_nonneg y.hc0
  have hd_eq : (y.d.toNat : Int) = y.d := Int.toNat_of_nonneg y.hd0
  have haq := y.haq
  have hbq := y.hbq
  have hcq := y.hcq
  have hdq := y.hdq
  have ha_lt : y.a.toNat < q := by omega
  have hb_lt : y.b.toNat < q := by omega
  have hc_lt : y.c.toNat < q := by omega
  have hd_lt : y.d.toNat < q := by omega
  have hdet : ((y.a.toNat : Int) * (y.d.toNat : Int) -
      (y.b.toNat : Int) * (y.c.toNat : Int)) % (q : Int) = 1 % (q : Int) := by
    rw [ha_eq, hb_eq, hc_eq, hd_eq]
    exact y.det_mod
  simp only [enumSL2Mod, List.mem_flatMap, List.mem_range]
  refine ⟨y.a.toNat, ha_lt, y.b.toNat, hb_lt, y.c.toNat, hc_lt, y.d.toNat, hd_lt, ?_⟩
  rw [dif_pos ha_lt, dif_pos hb_lt, dif_pos hc_lt, dif_pos hd_lt, dif_pos hdet]
  rw [List.mem_singleton]
  exact sl2mod_ext ha_eq.symm hb_eq.symm hc_eq.symm hd_eq.symm

private theorem int_eq_zero_of_emod_eq_zero {z : Int} {q : Nat}
    (hmod : z % (q : Int) = 0) (habs : z.natAbs < q) : z = 0 := by
  have hdvd : (q : Int) ∣ z := Int.dvd_of_emod_eq_zero hmod
  rcases hdvd with ⟨k, hk⟩
  have hkq : z.natAbs = q * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hk0 : k.natAbs = 0 := by
    cases hk' : k.natAbs with
    | zero => rfl
    | succ m =>
      rw [hk'] at hkq
      have : q * (m + 1) ≥ q := Nat.le_mul_of_pos_right q (Nat.succ_pos m)
      omega
  have hk0' : k = 0 := Int.natAbs_eq_zero.mp hk0
  rw [hk, hk0', Int.mul_zero]

private theorem sl2z_residually_finite (M : SL2ZMat) (hM : M ≠ sl2zGrp.one) :
    ∃ (F : Grp) (phi : GrpHom sl2zGrp F) (enum : List F.carrier),
      (∀ y : F.carrier, y ∈ enum) ∧ phi.toFun M ≠ F.one := by
  let q : Nat := (M.a - 1).natAbs + M.b.natAbs + M.c.natAbs + (M.d - 1).natAbs + 2
  have hq : q ≥ 2 := by omega
  refine ⟨sl2modGrp q hq, modQHom q hq, enumSL2Mod q, mem_enumSL2Mod q, ?_⟩
  intro heq
  have ha_mod : M.a % (q : Int) = 1 := congrArg SL2Mod.a heq
  have hb_mod : M.b % (q : Int) = 0 := congrArg SL2Mod.b heq
  have hc_mod : M.c % (q : Int) = 0 := congrArg SL2Mod.c heq
  have hd_mod : M.d % (q : Int) = 1 := congrArg SL2Mod.d heq
  have ha1_mod : (M.a - 1) % (q : Int) = 0 := by
    rw [Int.sub_emod, ha_mod, emod_one_eq_one hq, Int.sub_self, Int.zero_emod]
  have hd1_mod : (M.d - 1) % (q : Int) = 0 := by
    rw [Int.sub_emod, hd_mod, emod_one_eq_one hq, Int.sub_self, Int.zero_emod]
  have ha1 : M.a - 1 = 0 := int_eq_zero_of_emod_eq_zero ha1_mod (by omega)
  have hb0 : M.b = 0 := int_eq_zero_of_emod_eq_zero hb_mod (by omega)
  have hc0 : M.c = 0 := int_eq_zero_of_emod_eq_zero hc_mod (by omega)
  have hd1 : M.d - 1 = 0 := int_eq_zero_of_emod_eq_zero hd1_mod (by omega)
  exact hM (sl2z_ext (by show M.a = 1; omega) hb0 hc0 (by show M.d = 1; omega))

/-! ### Sanov Subgroup Ping-Pong Exponential Growth -/

private def matA : SL2ZMat := ⟨1, 2, 0, 1, rfl⟩
private def matB : SL2ZMat := ⟨1, 0, 2, 1, rfl⟩

private def wordMat : List Bool → SL2ZMat
  | [] => sl2zGrp.one
  | false :: rest => sl2zGrp.mul matA (wordMat rest)
  | true :: rest => sl2zGrp.mul matB (wordMat rest)

private theorem wordMat_ball (w : List Bool) : Ball sl2zGrp [matA, matB] w.length (wordMat w) := by
  induction w with
  | nil => exact Ball.one 0
  | cons b rest ih =>
    cases b with
    | false =>
      exact Ball.step_pos (List.mem_cons_self ..) ih
    | true =>
      exact Ball.step_pos (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ih

private theorem wordMat_pos (w : List Bool) :
    0 < (wordMat w).a + (wordMat w).b ∧ 0 < (wordMat w).c + (wordMat w).d := by
  induction w with
  | nil =>
    show 0 < (1 : Int) + 0 ∧ 0 < (0 : Int) + 1
    omega
  | cons b rest ih =>
    cases b with
    | false =>
      show 0 < (1 * (wordMat rest).a + 2 * (wordMat rest).c) +
               (1 * (wordMat rest).b + 2 * (wordMat rest).d) ∧
           0 < (0 * (wordMat rest).a + 1 * (wordMat rest).c) +
               (0 * (wordMat rest).b + 1 * (wordMat rest).d)
      omega
    | true =>
      show 0 < (1 * (wordMat rest).a + 0 * (wordMat rest).c) +
               (1 * (wordMat rest).b + 0 * (wordMat rest).d) ∧
           0 < (2 * (wordMat rest).a + 1 * (wordMat rest).c) +
               (2 * (wordMat rest).b + 1 * (wordMat rest).d)
      omega

private theorem wordMat_inj_same_len :
    ∀ {w1 w2 : List Bool}, w1.length = w2.length → wordMat w1 = wordMat w2 → w1 = w2
  | [], [], _, _ => rfl
  | b1 :: r1, b2 :: r2, hlen, heq => by
    cases b1 <;> cases b2
    · have hr := grp_mul_left_cancel sl2zGrp heq
      have hsub := wordMat_inj_same_len (by simp at hlen; exact hlen) hr
      rw [hsub]
    · exfalso
      have hp1 := wordMat_pos r1
      have hp2 := wordMat_pos r2
      have ha := congrArg SL2ZMat.a heq
      have hb := congrArg SL2ZMat.b heq
      have hc := congrArg SL2ZMat.c heq
      have hd := congrArg SL2ZMat.d heq
      simp only [wordMat, matA, matB] at ha hb hc hd
      omega
    · exfalso
      have hp1 := wordMat_pos r1
      have hp2 := wordMat_pos r2
      have ha := congrArg SL2ZMat.a heq
      have hb := congrArg SL2ZMat.b heq
      have hc := congrArg SL2ZMat.c heq
      have hd := congrArg SL2ZMat.d heq
      simp only [wordMat, matA, matB] at ha hb hc hd
      omega
    · have hr := grp_mul_left_cancel sl2zGrp heq
      have hsub := wordMat_inj_same_len (by simp at hlen; exact hlen) hr
      rw [hsub]

private def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolLists n).map (false :: ·) ++ (allBoolLists n).map (true :: ·)

private theorem allBoolLists_length (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem allBoolLists_elem_len (n : Nat) :
    ∀ w ∈ allBoolLists n, w.length = n := by
  induction n with
  | zero =>
    intro w hw
    simp only [allBoolLists, List.mem_singleton] at hw
    rw [hw]; rfl
  | succ k ih =>
    intro w hw
    simp only [allBoolLists, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [ih u hu]
    · simp [ih u hu]

private theorem allBoolLists_nodup (n : Nat) : (allBoolLists n).Nodup := by
  induction n with
  | zero => simp [allBoolLists]
  | succ k ih =>
    simp only [allBoolLists]
    rw [List.nodup_append]
    refine ⟨list_nodup_map_inj (fun _ _ h => List.cons.inj h |>.2) ih,
            list_nodup_map_inj (fun _ _ h => List.cons.inj h |>.2) ih, ?_⟩
    intro a ha b hb hab
    rw [List.mem_map] at ha hb
    rcases ha with ⟨u, _, rfl⟩
    rcases hb with ⟨v, _, rfl⟩
    cases hab

private theorem list_nodup_map_on {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hnd.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hfab⟩
    have hba := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfab
    exact hnd.1 (hba ▸ hb)

private theorem sl2z_exp_growth (n : Nat) :
    ∃ L : List SL2ZMat,
      L.Nodup ∧ L.length = 2 ^ n ∧ ∀ g ∈ L, Ball sl2zGrp [matA, matB] n g := by
  refine ⟨(allBoolLists n).map wordMat, ?_, ?_, ?_⟩
  · apply list_nodup_map_on _ (allBoolLists_nodup n)
    intro w1 hw1 w2 hw2 heq
    exact wordMat_inj_same_len
      ((allBoolLists_elem_len n w1 hw1).trans (allBoolLists_elem_len n w2 hw2).symm) heq
  · rw [List.length_map, allBoolLists_length]
  · intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨w, hw, rfl⟩
    rw [← allBoolLists_elem_len n w hw]
    exact wordMat_ball w

/-! ## Part 4: Exact Linear Growth of `Z` and Separation from `exp(sqrt(n))` -/

private abbrev intGrp : Grp where
  carrier := Int
  one := 0
  mul := (· + ·)
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  inv_mul := Int.add_left_neg

private theorem ball_int_to_bounds :
    ∀ {n : Nat} {z : Int}, Ball intGrp [(1 : Int), (-1 : Int)] n z →
      - (n : Int) ≤ z ∧ z ≤ (n : Int)
  | k, _, Ball.one _ => by
    show - (k : Int) ≤ (0 : Int) ∧ (0 : Int) ≤ (k : Int)
    omega
  | _, _, @Ball.step_pos _ _ m s g hs hrest => by
    have ih := ball_int_to_bounds hrest
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · show - ((m + 1 : Nat) : Int) ≤ (1 : Int) + g ∧ (1 : Int) + g ≤ ((m + 1 : Nat) : Int)
      omega
    · show - ((m + 1 : Nat) : Int) ≤ (-1 : Int) + g ∧ (-1 : Int) + g ≤ ((m + 1 : Nat) : Int)
      omega
  | _, _, @Ball.step_neg _ _ m s g hs hrest => by
    have ih := ball_int_to_bounds hrest
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · show - ((m + 1 : Nat) : Int) ≤ -(1 : Int) + g ∧ -(1 : Int) + g ≤ ((m + 1 : Nat) : Int)
      omega
    · show - ((m + 1 : Nat) : Int) ≤ -(-1 : Int) + g ∧ -(-1 : Int) + g ≤ ((m + 1 : Nat) : Int)
      omega

private theorem ball_int_iff (n : Nat) (z : Int) :
    Ball intGrp [(1 : Int), (-1 : Int)] n z ↔ - Int.ofNat n ≤ z ∧ z ≤ Int.ofNat n := by
  change Ball intGrp [(1 : Int), (-1 : Int)] n z ↔ - (n : Int) ≤ z ∧ z ≤ (n : Int)
  constructor
  · intro hb
    exact ball_int_to_bounds hb
  · induction n generalizing z with
    | zero =>
      intro hz
      have hz0 : z = 0 := by omega
      rw [hz0]
      exact Ball.one 0
    | succ k ih =>
      intro hz
      by_cases h1 : z = ((k + 1 : Nat) : Int)
      · rw [h1]
        have hstep : ((k + 1 : Nat) : Int) = intGrp.mul (1 : Int) (k : Int) := by
          show ((k + 1 : Nat) : Int) = (1 : Int) + (k : Int)
          omega
        rw [hstep]
        exact Ball.step_pos (List.mem_cons_self ..) (ih (k : Int) (by omega))
      · by_cases h2 : z = - ((k + 1 : Nat) : Int)
        · rw [h2]
          have hstep : - ((k + 1 : Nat) : Int) = intGrp.mul (-1 : Int) (- (k : Int)) := by
            show - ((k + 1 : Nat) : Int) = (-1 : Int) + (- (k : Int))
            omega
          rw [hstep]
          exact Ball.step_pos (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            (ih (- (k : Int)) (by omega))
        · exact ball_mono (Nat.le_succ k) (ih z (by omega))

private theorem int_ball_exact_list (n : Nat) :
    ∃ L : List Int,
      L.Nodup ∧ L.length = 2 * n + 1 ∧ ∀ x, x ∈ L ↔ Ball intGrp [(1 : Int), (-1 : Int)] n x := by
  let L : List Int := (List.range (2 * n + 1)).map (fun (i : Nat) => (i : Int) - (n : Int))
  refine ⟨L, ?_, ?_, ?_⟩
  · apply list_nodup_map_inj (fun i j hij => by omega) List.nodup_range
  · simp [L]
  · intro x
    rw [ball_int_iff]
    change x ∈ L ↔ - (n : Int) ≤ x ∧ x ≤ (n : Int)
    simp only [L, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hx
      refine ⟨(x + (n : Int)).toNat, ?_, ?_⟩ <;> omega

private theorem poly_lt_exp_ge7 : ∀ m ≥ 7, 2 * (m * m) + 1 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 7
    · have ihk := ih hk
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hquad : 4 * k < 2 * (k * k) + 1 := by
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        omega
      omega
    · have hk6 : k = 6 := by omega
      subst hk6
      decide

/-! ## Assembly of Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_288509.main := by
  refine ⟨part1_change_gen, ball_hom, ?_, part2_grigorchuk, ?_, ?_⟩
  · intro G S m n g1 g2 h1 h2
    exact ball_mul h1 h2
  · refine ⟨sl2zGrp, id, [matA, matB], fun _ _ h => h, fun M => ⟨M, rfl⟩, rfl,
            sl2z_residually_finite, sl2z_exp_growth⟩
  · refine ⟨intGrp, id, [(1 : Int), (-1 : Int)], fun _ _ h => h, fun z => ⟨z, rfl⟩, rfl,
            ball_int_iff, int_ball_exact_list, poly_lt_exp_ge7⟩

end OMA.P_mo_288509

theorem OMA.solution : type_of% @OMA.S_mo_288509.main :=
  OMA.P_mo_288509.main_proof
