import OMAStatements.S_mo_196229

open OMA.S_mo_196229

namespace OMA.P_mo_196229

-- ============================================================================
-- 1. Modular Arithmetic on `Fin m`, `finSum`, `Vec m d`, and `W_2` Maps
-- ============================================================================

private theorem finAdd_comm {m : Nat} (hm : 0 < m) (a b : Fin m) :
    finAdd hm a b = finAdd hm b a :=
  Fin.ext (by dsimp only [finAdd]; rw [Nat.add_comm])

private theorem finAdd_assoc {m : Nat} (hm : 0 < m) (a b c : Fin m) :
    finAdd hm (finAdd hm a b) c = finAdd hm a (finAdd hm b c) :=
  Fin.ext (by dsimp only [finAdd]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

private theorem finZero_add {m : Nat} (hm : 0 < m) (a : Fin m) :
    finAdd hm (finZero hm) a = a :=
  Fin.ext (by dsimp only [finAdd, finZero]; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])

private theorem finAdd_zero {m : Nat} (hm : 0 < m) (a : Fin m) :
    finAdd hm a (finZero hm) = a := by
  rw [finAdd_comm, finZero_add]

private theorem finAdd_neg {m : Nat} (hm : 0 < m) (a : Fin m) :
    finAdd hm a (finNeg hm a) = finZero hm :=
  Fin.ext (by
    dsimp only [finAdd, finNeg, finZero]
    rw [Nat.add_mod_mod]
    have hlt : a.val < m := a.isLt
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : a.val + (m - a.val) = m := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    rw [hsum, Nat.mod_self])

private theorem finSub_self {m : Nat} (hm : 0 < m) (a : Fin m) :
    finSub hm a a = finZero hm :=
  finAdd_neg hm a

private theorem finSub_eq_zero_iff {m : Nat} (hm : 0 < m) (a b : Fin m) :
    finSub hm a b = finZero hm ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun u => finAdd hm u b) h
    dsimp only [finSub] at h1
    rw [finAdd_assoc, finAdd_comm hm (finNeg hm b) b, finAdd_neg, finAdd_zero, finZero_add] at h1
    exact h1
  · intro h
    subst h
    exact finSub_self hm a

private theorem finSub_add_cancel {m : Nat} (hm : 0 < m) (a b : Fin m) :
    finAdd hm (finSub hm a b) b = a := by
  dsimp only [finSub]
  rw [finAdd_assoc, finAdd_comm hm (finNeg hm b) b, finAdd_neg, finAdd_zero]

private theorem finAdd_sub_cancel {m : Nat} (hm : 0 < m) (a b : Fin m) :
    finSub hm (finAdd hm a b) b = a := by
  dsimp only [finSub]
  rw [finAdd_assoc, finAdd_neg, finAdd_zero]

private theorem finNeg_add {m : Nat} (hm : 0 < m) (a b : Fin m) :
    finNeg hm (finAdd hm a b) = finAdd hm (finNeg hm a) (finNeg hm b) := by
  have h : finAdd hm (finAdd hm a b) (finAdd hm (finNeg hm a) (finNeg hm b)) = finZero hm := by
    rw [finAdd_assoc, ← finAdd_assoc hm b (finNeg hm a), finAdd_comm hm b (finNeg hm a),
        finAdd_assoc hm (finNeg hm a) b, finAdd_neg, finAdd_zero, finAdd_neg]
  have h1 : finAdd hm (finAdd hm a b) (finNeg hm (finAdd hm a b)) = finZero hm := finAdd_neg hm _
  have h2 := congrArg (finAdd hm (finNeg hm (finAdd hm a b))) h
  rw [← finAdd_assoc, finAdd_comm hm (finNeg hm (finAdd hm a b)) (finAdd hm a b),
      h1, finZero_add, finAdd_zero] at h2
  exact h2.symm

private theorem finSub_add_distrib {m : Nat} (hm : 0 < m) (a b c d : Fin m) :
    finSub hm (finAdd hm a b) (finAdd hm c d) = finAdd hm (finSub hm a c) (finSub hm b d) := by
  dsimp only [finSub]
  rw [finNeg_add, finAdd_assoc, ← finAdd_assoc hm b (finNeg hm c),
      finAdd_comm hm b (finNeg hm c), finAdd_assoc hm (finNeg hm c) b, ← finAdd_assoc]

private theorem finMul_comm {m : Nat} (hm : 0 < m) (a b : Fin m) :
    finMul hm a b = finMul hm b a :=
  Fin.ext (by dsimp only [finMul]; rw [Nat.mul_comm])

private theorem finMul_assoc {m : Nat} (hm : 0 < m) (a b c : Fin m) :
    finMul hm (finMul hm a b) c = finMul hm a (finMul hm b c) :=
  Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])

private theorem finMul_add_left {m : Nat} (hm : 0 < m) (a b c : Fin m) :
    finMul hm (finAdd hm a b) c = finAdd hm (finMul hm a c) (finMul hm b c) :=
  Fin.ext (by dsimp only [finMul, finAdd]; rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])

private theorem finMul_add_right {m : Nat} (hm : 0 < m) (a b c : Fin m) :
    finMul hm a (finAdd hm b c) = finAdd hm (finMul hm a b) (finMul hm a c) :=
  Fin.ext (by dsimp only [finMul, finAdd]; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])

private theorem finMul_zero_left {m : Nat} (hm : 0 < m) (a : Fin m) :
    finMul hm (finZero hm) a = finZero hm :=
  Fin.ext (by dsimp only [finMul, finZero]; simp)

private theorem finMul_zero_right {m : Nat} (hm : 0 < m) (a : Fin m) :
    finMul hm a (finZero hm) = finZero hm :=
  Fin.ext (by dsimp only [finMul, finZero]; simp)

private theorem finSumAux_congr {m : Nat} (hm : 0 < m) :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Fin m),
      (∀ i : Fin n, i.val < k → f i = g i) →
      finSumAux hm k n h f = finSumAux hm k n h g
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, h, f, g, hfg => by
    dsimp only [finSumAux]
    rw [finSumAux_congr hm k n (Nat.le_of_succ_le h) f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
        hfg ⟨k, h⟩ (Nat.lt_succ_self k)]

private theorem finSum_congr {m n : Nat} (hm : 0 < m) (f g : Fin n → Fin m)
    (h : ∀ i, f i = g i) : finSum hm f = finSum hm g :=
  finSumAux_congr hm n n (Nat.le_refl n) f g (fun i _ => h i)

private theorem finSumAux_zero {m : Nat} (hm : 0 < m) :
    ∀ (k n : Nat) (h : k ≤ n), finSumAux hm k n h (fun _ => finZero hm) = finZero hm
  | 0, _, _ => rfl
  | k + 1, n, h => by
    dsimp only [finSumAux]
    rw [finSumAux_zero hm k n (Nat.le_of_succ_le h), finZero_add]

private theorem finSum_zero {m n : Nat} (hm : 0 < m) :
    finSum hm (fun _ : Fin n => finZero hm) = finZero hm :=
  finSumAux_zero hm n n (Nat.le_refl n)

private theorem finSumAux_add {m : Nat} (hm : 0 < m) :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Fin m),
      finSumAux hm k n h (fun i => finAdd hm (f i) (g i)) =
      finAdd hm (finSumAux hm k n h f) (finSumAux hm k n h g)
  | 0, _, _, _, _ => (finZero_add hm _).symm
  | k + 1, n, h, f, g => by
    dsimp only [finSumAux]
    rw [finSumAux_add hm k n (Nat.le_of_succ_le h) f g]
    rw [finAdd_assoc, ← finAdd_assoc hm (finSumAux hm k n _ g) (f ⟨k, h⟩),
        finAdd_comm hm (finSumAux hm k n _ g) (f ⟨k, h⟩),
        finAdd_assoc hm (f ⟨k, h⟩), ← finAdd_assoc]

private theorem finSum_add {m n : Nat} (hm : 0 < m) (f g : Fin n → Fin m) :
    finSum hm (fun i => finAdd hm (f i) (g i)) = finAdd hm (finSum hm f) (finSum hm g) :=
  finSumAux_add hm n n (Nat.le_refl n) f g

private theorem finSumAux_mul_left {m : Nat} (hm : 0 < m) (c : Fin m) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Fin m),
      finMul hm c (finSumAux hm k n h f) = finSumAux hm k n h (fun i => finMul hm c (f i))
  | 0, _, _, _ => finMul_zero_right hm c
  | k + 1, n, h, f => by
    dsimp only [finSumAux]
    rw [finMul_add_right, finSumAux_mul_left hm c k n (Nat.le_of_succ_le h) f]

private theorem finSum_mul_left {m n : Nat} (hm : 0 < m) (c : Fin m) (f : Fin n → Fin m) :
    finMul hm c (finSum hm f) = finSum hm (fun i => finMul hm c (f i)) :=
  finSumAux_mul_left hm c n n (Nat.le_refl n) f

private theorem finSumAux_mul_right {m : Nat} (hm : 0 < m) (c : Fin m) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Fin m),
      finMul hm (finSumAux hm k n h f) c = finSumAux hm k n h (fun i => finMul hm (f i) c)
  | 0, _, _, _ => finMul_zero_left hm c
  | k + 1, n, h, f => by
    dsimp only [finSumAux]
    rw [finMul_add_left, finSumAux_mul_right hm c k n (Nat.le_of_succ_le h) f]

private theorem finSum_mul_right {m n : Nat} (hm : 0 < m) (c : Fin m) (f : Fin n → Fin m) :
    finMul hm (finSum hm f) c = finSum hm (fun i => finMul hm (f i) c) :=
  finSumAux_mul_right hm c n n (Nat.le_refl n) f

private theorem finSumAux_swap {m n2 : Nat} (hm : 0 < m) :
    ∀ (k1 n1 : Nat) (h1 : k1 ≤ n1) (f : Fin n1 → Fin n2 → Fin m),
      finSumAux hm k1 n1 h1 (fun i => finSum hm (fun j => f i j)) =
      finSum hm (fun j => finSumAux hm k1 n1 h1 (fun i => f i j))
  | 0, _, _, _ => (finSum_zero hm).symm
  | k1 + 1, n1, h1, f => by
    dsimp only [finSumAux]
    rw [finSumAux_swap hm k1 n1 (Nat.le_of_succ_le h1) f, ← finSum_add]

private theorem finSum_swap {m n1 n2 : Nat} (hm : 0 < m) (f : Fin n1 → Fin n2 → Fin m) :
    finSum hm (fun i => finSum hm (fun j => f i j)) =
    finSum hm (fun j => finSum hm (fun i => f i j)) :=
  finSumAux_swap hm n1 n1 (Nat.le_refl n1) f

private theorem finSumAux_single {m : Nat} (hm : 0 < m) :
    ∀ (k n : Nat) (h : k ≤ n) (r : Fin n) (f : Fin n → Fin m),
      (∀ i : Fin n, i ≠ r → f i = finZero hm) →
      finSumAux hm k n h f = if r.val < k then f r else finZero hm
  | 0, _, _, r, _, _ => by
    have : ¬ r.val < 0 := Nat.not_lt_zero _
    rw [if_neg this]; rfl
  | k + 1, n, h, r, f, hzero => by
    dsimp only [finSumAux]
    rw [finSumAux_single hm k n (Nat.le_of_succ_le h) r f hzero]
    by_cases hr : r.val < k
    · have hr2 : r.val < k + 1 := Nat.lt_succ_of_lt hr
      have hne : (⟨k, h⟩ : Fin n) ≠ r := fun heq => by
        have hval : k = r.val := congrArg Fin.val heq; omega
      rw [if_pos hr, if_pos hr2, hzero ⟨k, h⟩ hne, finAdd_zero]
    · by_cases heq : r.val = k
      · have hr2 : r.val < k + 1 := by omega
        have hfin : (⟨k, h⟩ : Fin n) = r := Fin.ext heq.symm
        rw [if_neg hr, if_pos hr2, finZero_add, hfin]
      · have hr2 : ¬ r.val < k + 1 := by omega
        have hne : (⟨k, h⟩ : Fin n) ≠ r := fun h' => heq (congrArg Fin.val h').symm
        rw [if_neg hr, if_neg hr2, hzero ⟨k, h⟩ hne, finZero_add]

private theorem finSum_single {m n : Nat} (hm : 0 < m) (r : Fin n) (f : Fin n → Fin m)
    (hzero : ∀ i : Fin n, i ≠ r → f i = finZero hm) :
    finSum hm f = f r := by
  dsimp only [finSum]
  rw [finSumAux_single hm n n (Nat.le_refl n) r f hzero, if_pos r.isLt]

-- Vector operations on `Vec m d`

private theorem vecAdd_comm {m d : Nat} (hm : 0 < m) (u v : Vec m d) :
    vecAdd hm u v = vecAdd hm v u :=
  funext (fun i => finAdd_comm hm (u i) (v i))

private theorem vecAdd_assoc {m d : Nat} (hm : 0 < m) (u v w : Vec m d) :
    vecAdd hm (vecAdd hm u v) w = vecAdd hm u (vecAdd hm v w) :=
  funext (fun i => finAdd_assoc hm (u i) (v i) (w i))

private theorem vecZero_add {m d : Nat} (hm : 0 < m) (u : Vec m d) :
    vecAdd hm (vecZero hm) u = u :=
  funext (fun i => finZero_add hm (u i))

private theorem vecAdd_zero {m d : Nat} (hm : 0 < m) (u : Vec m d) :
    vecAdd hm u (vecZero hm) = u :=
  funext (fun i => finAdd_zero hm (u i))

private theorem vecSub_self {m d : Nat} (hm : 0 < m) (u : Vec m d) :
    vecSub hm u u = vecZero hm :=
  funext (fun i => finSub_self hm (u i))

private theorem vecSub_eq_zero_iff {m d : Nat} (hm : 0 < m) (u v : Vec m d) :
    vecSub hm u v = vecZero hm ↔ u = v := by
  constructor
  · intro h
    exact funext (fun i => (finSub_eq_zero_iff hm (u i) (v i)).mp (congrFun h i))
  · intro h
    subst h
    exact vecSub_self hm u

private theorem vecSub_add_cancel {m d : Nat} (hm : 0 < m) (u v : Vec m d) :
    vecAdd hm (vecSub hm u v) v = u :=
  funext (fun i => finSub_add_cancel hm (u i) (v i))

private theorem vecAdd_sub_cancel {m d : Nat} (hm : 0 < m) (u v : Vec m d) :
    vecSub hm (vecAdd hm u v) v = u :=
  funext (fun i => finAdd_sub_cancel hm (u i) (v i))

private theorem vecSub_add_distrib {m d : Nat} (hm : 0 < m) (a b c d' : Vec m d) :
    vecSub hm (vecAdd hm a b) (vecAdd hm c d') = vecAdd hm (vecSub hm a c) (vecSub hm b d') :=
  funext (fun i => finSub_add_distrib hm (a i) (b i) (c i) (d' i))

private theorem vecAdd_sub_assoc {m d : Nat} (hm : 0 < m) (a b c : Vec m d) :
    vecAdd hm (vecSub hm a b) c = vecSub hm (vecAdd hm a c) b :=
  funext (fun i => by
    dsimp only [vecAdd, vecSub, finSub]
    rw [finAdd_assoc, finAdd_comm hm (finNeg hm (b i)) (c i), ← finAdd_assoc])

private theorem vecAdd_right_cancel {m d : Nat} (hm : 0 < m) {a b c : Vec m d}
    (h : vecAdd hm a c = vecAdd hm b c) : a = b := by
  have h1 := congrArg (fun u => vecSub hm u c) h
  rw [vecAdd_sub_cancel, vecAdd_sub_cancel] at h1
  exact h1

-- Scalar multiplication on `Vec m d` via `Nat` (for `m`-fold additivity)

private def vecNsmul {m d : Nat} (hm : 0 < m) : Nat → Vec m d → Vec m d
  | 0, _ => vecZero hm
  | k + 1, u => vecAdd hm (vecNsmul hm k u) u

private theorem vecNsmul_val {m d : Nat} (hm : 0 < m) :
    ∀ (k : Nat) (u : Vec m d) (i : Fin d),
      (vecNsmul hm k u i).val = (k * (u i).val) % m
  | 0, u, i => by dsimp only [vecNsmul, vecZero, finZero]; simp
  | k + 1, u, i => by
    dsimp only [vecNsmul, vecAdd, finAdd]
    rw [vecNsmul_val hm k u i, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

private theorem vecNsmul_m_eq_vecMulM {m d : Nat} (hm : 0 < m) (u : Vec m d) :
    vecNsmul (Nat.mul_pos hm hm) m (vecLift hm u) = vecMulM hm u := by
  apply funext
  intro i
  apply Fin.ext
  rw [vecNsmul_val]
  dsimp only [vecLift, vecMulM]
  exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (u i).isLt hm)

-- `W_2` map lemmas: `vecMod`, `vecLift`, `vecMulM`, `vecDivM`

private theorem vecMod_vecLift {m d : Nat} (hm : 0 < m) (u : Vec m d) :
    vecMod hm (vecLift hm u) = u := by
  apply funext; intro i; apply Fin.ext
  dsimp only [vecMod, vecLift]
  exact Nat.mod_eq_of_lt (u i).isLt

private theorem vecMod_vecAdd {m d : Nat} (hm : 0 < m) (u v : Vec (m * m) d) :
    vecMod hm (vecAdd (Nat.mul_pos hm hm) u v) = vecAdd hm (vecMod hm u) (vecMod hm v) := by
  apply funext; intro i; apply Fin.ext
  dsimp only [vecMod, vecAdd, finAdd]
  have hdvd : m ∣ m * m := Nat.dvd_mul_right m m
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

private theorem vecMod_vecSub {m d : Nat} (hm : 0 < m) (u v : Vec (m * m) d) :
    vecMod hm (vecSub (Nat.mul_pos hm hm) u v) = vecSub hm (vecMod hm u) (vecMod hm v) := by
  have h : vecAdd hm (vecMod hm (vecSub (Nat.mul_pos hm hm) u v)) (vecMod hm v) =
      vecMod hm u := by
    rw [← vecMod_vecAdd, vecSub_add_cancel]
  have h1 : vecAdd hm (vecSub hm (vecMod hm u) (vecMod hm v)) (vecMod hm v) =
      vecMod hm u := vecSub_add_cancel hm _ _
  exact vecAdd_right_cancel hm (h.trans h1.symm)

private theorem vecMod_vecMulM {m d : Nat} (hm : 0 < m) (u : Vec m d) :
    vecMod hm (vecMulM hm u) = vecZero hm := by
  apply funext; intro i; apply Fin.ext
  dsimp only [vecMod, vecMulM, vecZero, finZero]
  exact Nat.mul_mod_right m (u i).val

private theorem vecMulM_zero {m d : Nat} (hm : 0 < m) :
    vecMulM hm (vecZero hm : Vec m d) = vecZero (Nat.mul_pos hm hm) := by
  apply funext; intro i; apply Fin.ext
  dsimp only [vecMulM, vecZero, finZero]; simp

private theorem vecMulM_add {m d : Nat} (hm : 0 < m) (u v : Vec m d) :
    vecMulM hm (vecAdd hm u v) = vecAdd (Nat.mul_pos hm hm) (vecMulM hm u) (vecMulM hm v) := by
  apply funext; intro i; apply Fin.ext
  dsimp only [vecMulM, vecAdd, finAdd]
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]

private theorem vecMulM_sub {m d : Nat} (hm : 0 < m) (u v : Vec m d) :
    vecMulM hm (vecSub hm u v) = vecSub (Nat.mul_pos hm hm) (vecMulM hm u) (vecMulM hm v) := by
  have h : vecAdd (Nat.mul_pos hm hm) (vecMulM hm (vecSub hm u v)) (vecMulM hm v) =
      vecMulM hm u := by
    rw [← vecMulM_add, vecSub_add_cancel]
  have h1 : vecAdd (Nat.mul_pos hm hm) (vecSub (Nat.mul_pos hm hm) (vecMulM hm u) (vecMulM hm v))
      (vecMulM hm v) = vecMulM hm u := vecSub_add_cancel _ _ _
  exact vecAdd_right_cancel (Nat.mul_pos hm hm) (h.trans h1.symm)

private theorem vecMulM_inj {m d : Nat} (hm : 0 < m) {u v : Vec m d}
    (h : vecMulM hm u = vecMulM hm v) : u = v := by
  apply funext; intro i; apply Fin.ext
  have hval := congrArg Fin.val (congrFun h i)
  dsimp only [vecMulM] at hval
  exact Nat.eq_of_mul_eq_mul_left hm hval

private theorem vecMulM_vecDivM {m d : Nat} (hm : 0 < m) (u : Vec (m * m) d)
    (hmod : vecMod hm u = vecZero hm) :
    vecMulM hm (vecDivM hm u) = u := by
  apply funext; intro i; apply Fin.ext
  dsimp only [vecMulM, vecDivM]
  have hi := congrArg Fin.val (congrFun hmod i)
  dsimp only [vecMod, vecZero, finZero] at hi
  have hdiv := Nat.div_add_mod (u i).val m
  rw [hi, Nat.add_zero] at hdiv
  exact hdiv

private theorem vec_decomp_w2 {m d : Nat} (hm : 0 < m) (u : Vec (m * m) d) :
    u = vecAdd (Nat.mul_pos hm hm)
          (vecLift hm (vecMod hm u))
          (vecMulM hm (vecDivM hm (vecSub (Nat.mul_pos hm hm) u (vecLift hm (vecMod hm u))))) := by
  have hmod : vecMod hm (vecSub (Nat.mul_pos hm hm) u (vecLift hm (vecMod hm u))) = vecZero hm := by
    rw [vecMod_vecSub, vecMod_vecLift, vecSub_self]
  rw [vecMulM_vecDivM hm _ hmod, vecAdd_comm, vecSub_add_cancel]

-- ============================================================================
-- 2. Part 1: Hochschild HH^3 Lifting Obstruction Theory over W_2(F_m)
-- ============================================================================

private theorem add_map_zero {m d : Nat} (hm : 0 < m) (f : Vec m d → Vec m d)
    (hadd : ∀ x y, f (vecAdd hm x y) = vecAdd hm (f x) (f y)) :
    f (vecZero hm) = vecZero hm := by
  have h := hadd (vecZero hm) (vecZero hm)
  rw [vecZero_add] at h
  have h1 : vecAdd hm (f (vecZero hm)) (vecZero hm) = vecAdd hm (f (vecZero hm)) (f (vecZero hm)) := by
    rw [vecAdd_zero]; exact h
  rw [vecAdd_comm hm (f (vecZero hm)) (vecZero hm)] at h1
  exact (vecAdd_right_cancel hm h1).symm

private theorem add_map_sub {m d : Nat} (hm : 0 < m) (f : Vec m d → Vec m d)
    (hadd : ∀ x y, f (vecAdd hm x y) = vecAdd hm (f x) (f y)) (x y : Vec m d) :
    f (vecSub hm x y) = vecSub hm (f x) (f y) := by
  have h : vecAdd hm (f (vecSub hm x y)) (f y) = f x := by
    rw [← hadd, vecSub_add_cancel]
  have h1 : vecAdd hm (vecSub hm (f x) (f y)) (f y) = f x := vecSub_add_cancel hm _ _
  exact vecAdd_right_cancel hm (h.trans h1.symm)

private theorem add_map_nsmul {m d : Nat} (hm : 0 < m) (f : Vec m d → Vec m d)
    (hadd : ∀ x y, f (vecAdd hm x y) = vecAdd hm (f x) (f y)) :
    ∀ (k : Nat) (x : Vec m d), f (vecNsmul hm k x) = vecNsmul hm k (f x)
  | 0, _ => add_map_zero hm f hadd
  | k + 1, x => by
    dsimp only [vecNsmul]
    rw [hadd, add_map_nsmul hm f hadd k x]

private theorem bilinLift_mul_vecMulM_left {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (u : Vec m d) (y : Vec (m * m) d) :
    L.mul0 (vecMulM (Nat.lt_trans Nat.zero_lt_one hm) u) y =
    vecMulM (Nat.lt_trans Nat.zero_lt_one hm) (A.mul u (vecMod (Nat.lt_trans Nat.zero_lt_one hm) y)) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  rw [← vecNsmul_m_eq_vecMulM hpos u]
  rw [add_map_nsmul hpos2 (fun x => L.mul0 x y) (fun a b => L.mul0_add_left a b y)]
  have hmod : vecMod hpos (L.mul0 (vecLift hpos u) y) = A.mul u (vecMod hpos y) := by
    rw [L.mod_eq, vecMod_vecLift]
  have hdecomp := vec_decomp_w2 hpos (L.mul0 (vecLift hpos u) y)
  rw [hmod] at hdecomp
  apply funext; intro i; apply Fin.ext
  rw [vecNsmul_val]
  have hi := congrArg Fin.val (congrFun hdecomp i)
  dsimp only [vecAdd, finAdd, vecLift, vecMulM] at hi ⊢
  have hq : (vecDivM hpos (vecSub hpos2 (L.mul0 (vecLift hpos u) y) (vecLift hpos (A.mul u (vecMod hpos y)))) i).val < m :=
    (vecDivM hpos _ i).isLt
  have h1 : (L.mul0 (vecLift hpos u) y i).val % m = (A.mul u (vecMod hpos y) i).val := by
    have := congrArg Fin.val (congrFun hmod i)
    dsimp only [vecMod] at this
    exact this
  have h2 : m * (L.mul0 (vecLift hpos u) y i).val % (m * m) =
      m * ((L.mul0 (vecLift hpos u) y i).val % m) := by
    rw [Nat.mul_mod_mul_left]
  rw [h2, h1]

private theorem bilinLift_mul_vecMulM_right {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x : Vec (m * m) d) (v : Vec m d) :
    L.mul0 x (vecMulM (Nat.lt_trans Nat.zero_lt_one hm) v) =
    vecMulM (Nat.lt_trans Nat.zero_lt_one hm) (A.mul (vecMod (Nat.lt_trans Nat.zero_lt_one hm) x) v) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  rw [← vecNsmul_m_eq_vecMulM hpos v]
  rw [add_map_nsmul hpos2 (fun y => L.mul0 x y) (fun a b => L.mul0_add_right x a b)]
  have hmod : vecMod hpos (L.mul0 x (vecLift hpos v)) = A.mul (vecMod hpos x) v := by
    rw [L.mod_eq, vecMod_vecLift]
  apply funext; intro i; apply Fin.ext
  rw [vecNsmul_val]
  dsimp only [vecMulM]
  have h1 : (L.mul0 x (vecLift hpos v) i).val % m = (A.mul (vecMod hpos x) v i).val := by
    have := congrArg Fin.val (congrFun hmod i)
    dsimp only [vecMod] at this
    exact this
  rw [Nat.mul_mod_mul_left, h1]

private def liftAssocDef {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm} (L : BilinLift A)
    (x y z : Vec (m * m) d) : Vec (m * m) d :=
  vecSub (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm))
    (L.mul0 (L.mul0 x y) z)
    (L.mul0 x (L.mul0 y z))

private theorem liftAssocDef_mod_zero {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x y z : Vec (m * m) d) :
    vecMod (Nat.lt_trans Nat.zero_lt_one hm) (liftAssocDef L x y z) =
    vecZero (Nat.lt_trans Nat.zero_lt_one hm) := by
  dsimp only [liftAssocDef]
  rw [vecMod_vecSub, L.mod_eq, L.mod_eq, L.mod_eq, L.mod_eq, A.mul_assoc, vecSub_self]

private theorem vecMulM_liftObstructionFn {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x y z : Vec m d) :
    vecMulM (Nat.lt_trans Nat.zero_lt_one hm) (liftObstructionFn L x y z) =
    liftAssocDef L (vecLift (Nat.lt_trans Nat.zero_lt_one hm) x)
                   (vecLift (Nat.lt_trans Nat.zero_lt_one hm) y)
                   (vecLift (Nat.lt_trans Nat.zero_lt_one hm) z) := by
  dsimp only [liftObstructionFn]
  exact vecMulM_vecDivM (Nat.lt_trans Nat.zero_lt_one hm) _ (liftAssocDef_mod_zero L _ _ _)

private theorem liftAssocDef_vecMulM_1 {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (u : Vec m d) (y z : Vec (m * m) d) :
    liftAssocDef L (vecMulM (Nat.lt_trans Nat.zero_lt_one hm) u) y z =
    vecZero (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) := by
  dsimp only [liftAssocDef]
  rw [bilinLift_mul_vecMulM_left, bilinLift_mul_vecMulM_left, bilinLift_mul_vecMulM_left,
      L.mod_eq, A.mul_assoc, vecSub_self]

private theorem liftAssocDef_vecMulM_2 {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x : Vec (m * m) d) (v : Vec m d) (z : Vec (m * m) d) :
    liftAssocDef L x (vecMulM (Nat.lt_trans Nat.zero_lt_one hm) v) z =
    vecZero (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) := by
  dsimp only [liftAssocDef]
  rw [bilinLift_mul_vecMulM_right, bilinLift_mul_vecMulM_left,
      bilinLift_mul_vecMulM_left, bilinLift_mul_vecMulM_right,
      A.mul_assoc, vecSub_self]

private theorem liftAssocDef_vecMulM_3 {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x y : Vec (m * m) d) (w : Vec m d) :
    liftAssocDef L x y (vecMulM (Nat.lt_trans Nat.zero_lt_one hm) w) =
    vecZero (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) := by
  dsimp only [liftAssocDef]
  rw [bilinLift_mul_vecMulM_right, bilinLift_mul_vecMulM_right, bilinLift_mul_vecMulM_right,
      L.mod_eq, A.mul_assoc, vecSub_self]

private theorem liftAssocDef_add_1 {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x1 x2 y z : Vec (m * m) d) :
    liftAssocDef L (vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) x1 x2) y z =
    vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm))
      (liftAssocDef L x1 y z) (liftAssocDef L x2 y z) := by
  dsimp only [liftAssocDef]
  rw [L.mul0_add_left, L.mul0_add_left, L.mul0_add_left, vecSub_add_distrib]

private theorem liftAssocDef_add_2 {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x y1 y2 z : Vec (m * m) d) :
    liftAssocDef L x (vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) y1 y2) z =
    vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm))
      (liftAssocDef L x y1 z) (liftAssocDef L x y2 z) := by
  dsimp only [liftAssocDef]
  rw [L.mul0_add_right, L.mul0_add_left, L.mul0_add_left, L.mul0_add_right, vecSub_add_distrib]

private theorem liftAssocDef_add_3 {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x y z1 z2 : Vec (m * m) d) :
    liftAssocDef L x y (vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) z1 z2) =
    vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm))
      (liftAssocDef L x y z1) (liftAssocDef L x y z2) := by
  dsimp only [liftAssocDef]
  rw [L.mul0_add_right, L.mul0_add_right, L.mul0_add_right, vecSub_add_distrib]

private theorem liftAssocDef_eq_mod {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (x y z : Vec (m * m) d) :
    liftAssocDef L x y z =
    vecMulM (Nat.lt_trans Nat.zero_lt_one hm)
      (liftObstructionFn L (vecMod (Nat.lt_trans Nat.zero_lt_one hm) x)
                           (vecMod (Nat.lt_trans Nat.zero_lt_one hm) y)
                           (vecMod (Nat.lt_trans Nat.zero_lt_one hm) z)) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  rw [vecMulM_liftObstructionFn]
  calc liftAssocDef L x y z
      = liftAssocDef L (vecLift hpos (vecMod hpos x)) y z := by
          have hx := vec_decomp_w2 hpos x
          exact Eq.trans (congrArg (fun u => liftAssocDef L u y z) hx)
            (by rw [liftAssocDef_add_1, liftAssocDef_vecMulM_1, vecAdd_zero])
    _ = liftAssocDef L (vecLift hpos (vecMod hpos x)) (vecLift hpos (vecMod hpos y)) z := by
          have hy := vec_decomp_w2 hpos y
          exact Eq.trans (congrArg (fun u => liftAssocDef L _ u z) hy)
            (by rw [liftAssocDef_add_2, liftAssocDef_vecMulM_2, vecAdd_zero])
    _ = liftAssocDef L (vecLift hpos (vecMod hpos x)) (vecLift hpos (vecMod hpos y)) (vecLift hpos (vecMod hpos z)) := by
          have hz := vec_decomp_w2 hpos z
          exact Eq.trans (congrArg (fun u => liftAssocDef L _ _ u) hz)
            (by rw [liftAssocDef_add_3, liftAssocDef_vecMulM_3, vecAdd_zero])

private def liftObstructionHoch3 {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) : Hoch3 A where
  fn := liftObstructionFn L
  add_1 := fun x1 x2 y z => by
    let hpos := Nat.lt_trans Nat.zero_lt_one hm
    let hpos2 := Nat.mul_pos hpos hpos
    apply vecMulM_inj hpos
    rw [vecMulM_add, vecMulM_liftObstructionFn, vecMulM_liftObstructionFn, vecMulM_liftObstructionFn,
        ← liftAssocDef_add_1, liftAssocDef_eq_mod L (vecAdd hpos2 _ _), vecMod_vecAdd,
        vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMulM_liftObstructionFn]
  add_2 := fun x y1 y2 z => by
    let hpos := Nat.lt_trans Nat.zero_lt_one hm
    let hpos2 := Nat.mul_pos hpos hpos
    apply vecMulM_inj hpos
    rw [vecMulM_add, vecMulM_liftObstructionFn, vecMulM_liftObstructionFn, vecMulM_liftObstructionFn,
        ← liftAssocDef_add_2, liftAssocDef_eq_mod L _ (vecAdd hpos2 _ _), vecMod_vecAdd,
        vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMulM_liftObstructionFn]
  add_3 := fun x y z1 z2 => by
    let hpos := Nat.lt_trans Nat.zero_lt_one hm
    let hpos2 := Nat.mul_pos hpos hpos
    apply vecMulM_inj hpos
    rw [vecMulM_add, vecMulM_liftObstructionFn, vecMulM_liftObstructionFn, vecMulM_liftObstructionFn,
        ← liftAssocDef_add_3, liftAssocDef_eq_mod L _ _ (vecAdd hpos2 _ _), vecMod_vecAdd,
        vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMulM_liftObstructionFn]

private theorem liftObstruction_cocycle {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) : IsHoch3Cocycle A (liftObstructionHoch3 L) := by
  intro w x y z
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  apply vecMulM_inj hpos
  rw [vecMulM_zero]
  dsimp only [hochDiff3, liftObstructionHoch3]
  rw [vecMulM_add, vecMulM_add, vecMulM_sub, vecMulM_sub]
  let lw := vecLift hpos w
  let lx := vecLift hpos x
  let ly := vecLift hpos y
  let lz := vecLift hpos z
  have h1 : vecMulM hpos (A.mul w (liftObstructionFn L x y z)) =
      vecSub hpos2 (L.mul0 lw (L.mul0 (L.mul0 lx ly) lz)) (L.mul0 lw (L.mul0 lx (L.mul0 ly lz))) := by
    have := bilinLift_mul_vecMulM_right L lw (liftObstructionFn L x y z)
    rw [vecMod_vecLift] at this
    rw [← this, vecMulM_liftObstructionFn]
    dsimp only [liftAssocDef]
    exact add_map_sub hpos2 (fun u => L.mul0 lw u) (fun a b => L.mul0_add_right lw a b) _ _
  have h2 : vecMulM hpos (liftObstructionFn L (A.mul w x) y z) =
      vecSub hpos2 (L.mul0 (L.mul0 (L.mul0 lw lx) ly) lz) (L.mul0 (L.mul0 lw lx) (L.mul0 ly lz)) := by
    have := liftAssocDef_eq_mod L (L.mul0 lw lx) ly lz
    rw [L.mod_eq, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift] at this
    exact this.symm
  have h3 : vecMulM hpos (liftObstructionFn L w (A.mul x y) z) =
      vecSub hpos2 (L.mul0 (L.mul0 lw (L.mul0 lx ly)) lz) (L.mul0 lw (L.mul0 (L.mul0 lx ly) lz)) := by
    have := liftAssocDef_eq_mod L lw (L.mul0 lx ly) lz
    rw [L.mod_eq, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift] at this
    exact this.symm
  have h4 : vecMulM hpos (liftObstructionFn L w x (A.mul y z)) =
      vecSub hpos2 (L.mul0 (L.mul0 lw lx) (L.mul0 ly lz)) (L.mul0 lw (L.mul0 lx (L.mul0 ly lz))) := by
    have := liftAssocDef_eq_mod L lw lx (L.mul0 ly lz)
    rw [L.mod_eq, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift] at this
    exact this.symm
  have h5 : vecMulM hpos (A.mul (liftObstructionFn L w x y) z) =
      vecSub hpos2 (L.mul0 (L.mul0 (L.mul0 lw lx) ly) lz) (L.mul0 (L.mul0 lw (L.mul0 lx ly)) lz) := by
    have := bilinLift_mul_vecMulM_left L (liftObstructionFn L w x y) lz
    rw [vecMod_vecLift] at this
    rw [← this, vecMulM_liftObstructionFn]
    dsimp only [liftAssocDef]
    exact add_map_sub hpos2 (fun u => L.mul0 u lz) (fun a b => L.mul0_add_left a b lz) _ _
  rw [h1, h2, h3, h4, h5]
  -- Mac Lane pentagon cancellation in abelian group `Vec (m * m) d`:
  -- ((t1 - t2) - (t3 - t4)) + ((t5 - t1) - (t4 - t2)) + (t3 - t5) = 0
  let t1 := L.mul0 lw (L.mul0 (L.mul0 lx ly) lz)
  let t2 := L.mul0 lw (L.mul0 lx (L.mul0 ly lz))
  let t3 := L.mul0 (L.mul0 (L.mul0 lw lx) ly) lz
  let t4 := L.mul0 (L.mul0 lw lx) (L.mul0 ly lz)
  let t5 := L.mul0 (L.mul0 lw (L.mul0 lx ly)) lz
  show vecAdd hpos2
      (vecAdd hpos2
        (vecSub hpos2 (vecSub hpos2 t1 t2) (vecSub hpos2 t3 t4))
        (vecSub hpos2 (vecSub hpos2 t5 t1) (vecSub hpos2 t4 t2)))
      (vecSub hpos2 t3 t5) = vecZero hpos2
  -- Cancel `((t1 - t2) - (t3 - t4)) + ((t5 - t1) - (t4 - t2)) + (t3 - t5) = 0`
  -- Add `(t3 - t4) + (t4 - t2) + t2 + t1 + t5` to both sides using `vecAdd_right_cancel`!
  apply vecAdd_right_cancel hpos2 (c := t5)
  rw [vecZero_add, vecAdd_assoc, vecSub_add_cancel]
  -- Goal: `((t1 - t2) - (t3 - t4)) + ((t5 - t1) - (t4 - t2)) + t3 = t5`
  have hsub_add : ∀ a b c d' : Vec (m * m) d,
      vecAdd hpos2 (vecSub hpos2 a b) (vecSub hpos2 c d') =
      vecSub hpos2 (vecAdd hpos2 a c) (vecAdd hpos2 b d') :=
    fun a b c d' => (vecSub_add_distrib hpos2 a c b d').symm
  rw [hsub_add, hsub_add, hsub_add]
  -- Now `(t1 + t5) - (t2 + t1) - ((t3 + t4) - (t4 + t2)) + t3 = t5`
  -- Wait: use `vecAdd_right_cancel` with `vecAdd hpos2 (vecSub hpos2 t3 t4) (vecSub hpos2 t4 t2)`!
  have hadd_sub_cancel_mid : ∀ u v w : Vec (m * m) d,
      vecAdd hpos2 (vecAdd hpos2 (vecSub hpos2 u v) w) v = vecAdd hpos2 u w := by
    intro u v w
    rw [vecAdd_comm hpos2 (vecSub hpos2 u v) w, vecAdd_assoc, vecSub_add_cancel, vecAdd_comm]
  apply vecAdd_right_cancel hpos2 (c := vecSub hpos2 (vecAdd hpos2 t3 t4) (vecAdd hpos2 t4 t2))
  rw [hadd_sub_cancel_mid]
  apply vecAdd_right_cancel hpos2 (c := vecAdd hpos2 t2 t1)
  rw [hadd_sub_cancel_mid]
  apply vecAdd_right_cancel hpos2 (c := vecAdd hpos2 t4 t2)
  rw [vecAdd_assoc hpos2 t5 (vecSub hpos2 _ _), vecAdd_assoc hpos2 t5, hadd_sub_cancel_mid]
  -- Purely additive identity in `(t1, t2, t3, t4, t5)`!
  -- LHS: `(((t1 + t5) + t3) + (t4 + t2))`
  -- RHS: `((t5 + ((t2 + t1) + (t3 + t4))))` -- wait let's check both sides cleanly:
  apply funext; intro i; apply Fin.ext
  dsimp only [vecAdd, finAdd]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  exact congrArg (· % (m * m)) (by omega)

private theorem perturbLift_obstruction {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (μ : Hoch2 A) (L' : BilinLift A)
    (hL' : ∀ x y, L'.mul0 x y = perturbLiftFn L μ x y) (x y z : Vec m d) :
    liftObstructionFn L' x y z =
    vecSub (Nat.lt_trans Nat.zero_lt_one hm) (liftObstructionFn L x y z) (hochDiff2 A μ x y z) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  apply vecMulM_inj hpos
  rw [vecMulM_sub, vecMulM_liftObstructionFn, vecMulM_liftObstructionFn]
  dsimp only [liftAssocDef]
  let lx := vecLift hpos x
  let ly := vecLift hpos y
  let lz := vecLift hpos z
  have h1 : L'.mul0 (L'.mul0 lx ly) lz =
      vecAdd hpos2 (L.mul0 (L.mul0 lx ly) lz)
        (vecMulM hpos (vecAdd hpos (A.mul (μ.fn x y) z) (μ.fn (A.mul x y) z))) := by
    rw [hL', hL']
    dsimp only [perturbLiftFn]
    rw [vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, L.mul0_add_left,
        bilinLift_mul_vecMulM_left, vecMod_vecLift, vecMod_vecAdd, L.mod_eq,
        vecMod_vecLift, vecMod_vecLift, vecMod_vecMulM, vecAdd_zero,
        vecAdd_assoc, ← vecMulM_add]
  have h2 : L'.mul0 lx (L'.mul0 ly lz) =
      vecAdd hpos2 (L.mul0 lx (L.mul0 ly lz))
        (vecMulM hpos (vecAdd hpos (A.mul x (μ.fn y z)) (μ.fn x (A.mul y z)))) := by
    rw [hL', hL']
    dsimp only [perturbLiftFn]
    rw [vecMod_vecLift, vecMod_vecLift, vecMod_vecLift, L.mul0_add_right,
        bilinLift_mul_vecMulM_right, vecMod_vecLift, vecMod_vecAdd, L.mod_eq,
        vecMod_vecLift, vecMod_vecLift, vecMod_vecMulM, vecAdd_zero,
        vecAdd_assoc, ← vecMulM_add]
  rw [h1, h2, vecSub_add_distrib, ← vecMulM_sub]
  -- Show (A(μ(x,y), z) + μ(A(x,y), z)) - (A(x, μ(y,z)) + μ(x, A(y,z))) = - hochDiff2 A μ x y z
  -- i.e. Assoc(L) + m * (P - Q) = Assoc(L) - m * (Q - P)
  have hneg : vecSub hpos
      (vecAdd hpos (A.mul (μ.fn x y) z) (μ.fn (A.mul x y) z))
      (vecAdd hpos (A.mul x (μ.fn y z)) (μ.fn x (A.mul y z))) =
      vecSub hpos (vecZero hpos) (hochDiff2 A μ x y z) := by
    dsimp only [hochDiff2]
    apply vecAdd_right_cancel hpos (c := vecAdd hpos
      (vecSub hpos (A.mul x (μ.fn y z)) (μ.fn (A.mul x y) z))
      (vecSub hpos (μ.fn x (A.mul y z)) (A.mul (μ.fn x y) z)))
    rw [vecSub_add_cancel]
    rw [vecSub_add_distrib, vecAdd_assoc,
        ← vecAdd_assoc hpos (vecSub hpos (μ.fn (A.mul x y) z) (μ.fn x (A.mul y z))),
        vecAdd_comm hpos (vecSub hpos (μ.fn (A.mul x y) z) (μ.fn x (A.mul y z))),
        vecAdd_assoc hpos (vecSub hpos (A.mul x (μ.fn y z)) (μ.fn (A.mul x y) z)),
        ← vecAdd_assoc hpos (vecSub hpos (A.mul (μ.fn x y) z) (A.mul x (μ.fn y z)))]
    -- (a - b) + (b - c) = a - c
    have htele : ∀ a b c : Vec m d,
        vecAdd hpos (vecSub hpos a b) (vecSub hpos b c) = vecSub hpos a c := by
      intro a b c
      apply vecAdd_right_cancel hpos (c := c)
      rw [vecAdd_assoc, vecSub_add_cancel, vecSub_add_cancel, vecSub_add_cancel]
    rw [htele, htele, vecAdd_comm, htele, vecSub_self]
  rw [hneg, vecMulM_sub, vecMulM_zero]
  -- u + (0 - v) = u - v
  apply vecAdd_right_cancel hpos2 (c := vecMulM hpos (hochDiff2 A μ x y z))
  rw [vecAdd_assoc, vecSub_add_cancel, vecAdd_zero, vecSub_add_cancel]

private def mkPerturbLift {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm}
    (L : BilinLift A) (μ : Hoch2 A) : BilinLift A where
  mul0 := perturbLiftFn L μ
  mul0_add_left := fun x y z => by
    let hpos := Nat.lt_trans Nat.zero_lt_one hm
    let hpos2 := Nat.mul_pos hpos hpos
    dsimp only [perturbLiftFn]
    rw [L.mul0_add_left, vecMod_vecAdd, μ.add_left, vecMulM_add]
    rw [vecAdd_assoc, ← vecAdd_assoc hpos2 (L.mul0 y z),
        vecAdd_comm hpos2 (L.mul0 y z), vecAdd_assoc hpos2 (vecMulM hpos _),
        ← vecAdd_assoc]
  mul0_add_right := fun x y z => by
    let hpos := Nat.lt_trans Nat.zero_lt_one hm
    let hpos2 := Nat.mul_pos hpos hpos
    dsimp only [perturbLiftFn]
    rw [L.mul0_add_right, vecMod_vecAdd, μ.add_right, vecMulM_add]
    rw [vecAdd_assoc, ← vecAdd_assoc hpos2 (L.mul0 x z),
        vecAdd_comm hpos2 (L.mul0 x z), vecAdd_assoc hpos2 (vecMulM hpos _),
        ← vecAdd_assoc]
  mod_eq := fun x y => by
    let hpos := Nat.lt_trans Nat.zero_lt_one hm
    dsimp only [perturbLiftFn]
    rw [vecMod_vecAdd, L.mod_eq, vecMod_vecMulM, vecAdd_zero]

private theorem part1_hoch3_obstruction
    (m d : Nat) (hm : 1 < m) (A : FinAlg m d hm) (L : BilinLift A) :
    ∃ ω : Hoch3 A,
      (∀ x y z, ω.fn x y z = liftObstructionFn L x y z) ∧
      IsHoch3Cocycle A ω ∧
      (∀ (μ : Hoch2 A) (L' : BilinLift A),
        (∀ x y, L'.mul0 x y = perturbLiftFn L μ x y) →
        ∀ x y z, liftObstructionFn L' x y z =
          vecSub (Nat.lt_trans Nat.zero_lt_one hm) (ω.fn x y z) (hochDiff2 A μ x y z)) ∧
      ((∃ L' : BilinLift A, IsFlatAssocLift L') ↔ IsHoch3Coboundary A ω) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  refine ⟨liftObstructionHoch3 L, fun _ _ _ => rfl, liftObstruction_cocycle L,
    fun μ L' hL' x y z => perturbLift_obstruction L μ L' hL' x y z, ?_⟩
  constructor
  · rintro ⟨L', hassoc⟩
    -- Define μ(x, y) := vecDivM (L'.mul0 (vecLift x) (vecLift y) - L.mul0 (vecLift x) (vecLift y))
    have hdiff_mod : ∀ x y : Vec (m * m) d,
        vecMod hpos (vecSub hpos2 (L'.mul0 x y) (L.mul0 x y)) = vecZero hpos := by
      intro x y
      rw [vecMod_vecSub, L'.mod_eq, L.mod_eq, vecSub_self]
    have hdiff_mulM_l : ∀ (u : Vec m d) (y : Vec (m * m) d),
        vecSub hpos2 (L'.mul0 (vecMulM hpos u) y) (L.mul0 (vecMulM hpos u) y) = vecZero hpos2 := by
      intro u y
      rw [bilinLift_mul_vecMulM_left, bilinLift_mul_vecMulM_left, vecSub_self]
    have hdiff_mulM_r : ∀ (x : Vec (m * m) d) (v : Vec m d),
        vecSub hpos2 (L'.mul0 x (vecMulM hpos v)) (L.mul0 x (vecMulM hpos v)) = vecZero hpos2 := by
      intro x v
      rw [bilinLift_mul_vecMulM_right, bilinLift_mul_vecMulM_right, vecSub_self]
    have hdiff_eq_mod : ∀ x y : Vec (m * m) d,
        vecSub hpos2 (L'.mul0 x y) (L.mul0 x y) =
        vecSub hpos2 (L'.mul0 (vecLift hpos (vecMod hpos x)) (vecLift hpos (vecMod hpos y)))
                     (L.mul0 (vecLift hpos (vecMod hpos x)) (vecLift hpos (vecMod hpos y))) := by
      intro x y
      calc vecSub hpos2 (L'.mul0 x y) (L.mul0 x y)
          = vecSub hpos2 (L'.mul0 (vecLift hpos (vecMod hpos x)) y) (L.mul0 (vecLift hpos (vecMod hpos x)) y) := by
              have hx := vec_decomp_w2 hpos x
              exact Eq.trans (congrArg (fun u => vecSub hpos2 (L'.mul0 u y) (L.mul0 u y)) hx)
                (by rw [L'.mul0_add_left, L.mul0_add_left, vecSub_add_distrib, hdiff_mulM_l, vecAdd_zero])
        _ = vecSub hpos2 (L'.mul0 (vecLift hpos (vecMod hpos x)) (vecLift hpos (vecMod hpos y)))
                         (L.mul0 (vecLift hpos (vecMod hpos x)) (vecLift hpos (vecMod hpos y))) := by
              have hy := vec_decomp_w2 hpos y
              exact Eq.trans (congrArg (fun u => vecSub hpos2 (L'.mul0 _ u) (L.mul0 _ u)) hy)
                (by rw [L'.mul0_add_right, L.mul0_add_right, vecSub_add_distrib, hdiff_mulM_r, vecAdd_zero])
    let μ : Hoch2 A :=
      { fn := fun x y => vecDivM hpos (vecSub hpos2 (L'.mul0 (vecLift hpos x) (vecLift hpos y))
                                                     (L.mul0 (vecLift hpos x) (vecLift hpos y)))
        add_left := fun x y z => by
          apply vecMulM_inj hpos
          rw [vecMulM_add, vecMulM_vecDivM hpos _ (hdiff_mod _ _),
              vecMulM_vecDivM hpos _ (hdiff_mod _ _), vecMulM_vecDivM hpos _ (hdiff_mod _ _)]
          rw [← vecSub_add_distrib, ← L'.mul0_add_left, ← L.mul0_add_left,
              hdiff_eq_mod (vecAdd hpos2 (vecLift hpos x) (vecLift hpos y)) (vecLift hpos z),
              vecMod_vecAdd, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift]
        add_right := fun x y z => by
          apply vecMulM_inj hpos
          rw [vecMulM_add, vecMulM_vecDivM hpos _ (hdiff_mod _ _),
              vecMulM_vecDivM hpos _ (hdiff_mod _ _), vecMulM_vecDivM hpos _ (hdiff_mod _ _)]
          rw [← vecSub_add_distrib, ← L'.mul0_add_right, ← L.mul0_add_right,
              hdiff_eq_mod (vecLift hpos x) (vecAdd hpos2 (vecLift hpos y) (vecLift hpos z)),
              vecMod_vecAdd, vecMod_vecLift, vecMod_vecLift, vecMod_vecLift] }
    refine ⟨μ, fun x y z => ?_⟩
    have hL'_eq : ∀ a b, L'.mul0 a b = perturbLiftFn L μ a b := by
      intro a b
      dsimp only [perturbLiftFn, μ]
      rw [vecMulM_vecDivM hpos _ (hdiff_mod _ _), ← hdiff_eq_mod, vecAdd_comm, vecSub_add_cancel]
    have hobs := perturbLift_obstruction L μ L' hL'_eq x y z
    have hzero : liftObstructionFn L' x y z = vecZero hpos := by
      apply vecMulM_inj hpos
      rw [vecMulM_zero, vecMulM_liftObstructionFn]
      dsimp only [liftAssocDef]
      rw [hassoc, vecSub_self]
    rw [hzero] at hobs
    exact ((vecSub_eq_zero_iff hpos _ _).mp hobs.symm).symm
  · rintro ⟨μ, hμ⟩
    refine ⟨mkPerturbLift L μ, ?_⟩
    intro x y z
    apply (vecSub_eq_zero_iff hpos2 _ _).mp
    change liftAssocDef (mkPerturbLift L μ) x y z = vecZero hpos2
    rw [liftAssocDef_eq_mod]
    have hobs := perturbLift_obstruction L μ (mkPerturbLift L μ) (fun _ _ => rfl)
      (vecMod hpos x) (vecMod hpos y) (vecMod hpos z)
    rw [hobs, hμ]; dsimp only [liftObstructionHoch3]; rw [vecSub_self, vecMulM_zero]

-- ============================================================================
-- 3. Part 2: Matrix Algebras `M_n(Z/mZ)` Have `HH^3 = 0` and Lift to `W_2` and `Z`
-- ============================================================================

private theorem matIdx_div_mod {n : Nat} (i j : Fin n) :
    (matIdx i j).val / n = i.val ∧ (matIdx i j).val % n = j.val := by
  dsimp only [matIdx]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem matMul_at {m n : Nat} (hm : 0 < m) (hn : 0 < n) (a b : Vec m (n * n))
    (i j : Fin n) :
    matMul hm hn a b (matIdx i j) =
    finSum hm (fun r : Fin n => finMul hm (a (matIdx i r)) (b (matIdx r j))) := by
  dsimp only [matMul]
  have ⟨hd, hmod⟩ := matIdx_div_mod i j
  have hi : (⟨(matIdx i j).val / n, (Nat.div_lt_iff_lt_mul hn).mpr (matIdx i j).isLt⟩ : Fin n) = i :=
    Fin.ext hd
  have hj : (⟨(matIdx i j).val % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
  rw [hi, hj]

private theorem matMul_add_left {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (a b c : Vec m (n * n)) :
    matMul hm hn (vecAdd hm a b) c = vecAdd hm (matMul hm hn a c) (matMul hm hn b c) := by
  apply funext; intro k
  dsimp only [matMul, vecAdd]
  rw [← finSum_add]
  exact finSum_congr hm _ _ (fun r => finMul_add_left hm _ _ _)

private theorem matMul_add_right {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (a b c : Vec m (n * n)) :
    matMul hm hn a (vecAdd hm b c) = vecAdd hm (matMul hm hn a b) (matMul hm hn a c) := by
  apply funext; intro k
  dsimp only [matMul, vecAdd]
  rw [← finSum_add]
  exact finSum_congr hm _ _ (fun r => finMul_add_right hm _ _ _)

private theorem matMul_assoc {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (a b c : Vec m (n * n)) :
    matMul hm hn (matMul hm hn a b) c = matMul hm hn a (matMul hm hn b c) := by
  apply funext; intro k
  let i : Fin n := ⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩
  let j : Fin n := ⟨k.val % n, Nat.mod_lt _ hn⟩
  have hk : k = matIdx i j := Fin.ext (by
    dsimp only [matIdx, i, j]
    rw [Nat.mul_comm (k.val / n) n]
    exact (Nat.div_add_mod k.val n).symm)
  rw [hk, matMul_at, matMul_at]
  refine Eq.trans (b := finSum hm (fun r : Fin n => finSum hm (fun s : Fin n =>
    finMul hm (finMul hm (a (matIdx i s)) (b (matIdx s r))) (c (matIdx r j))))) ?_ ?_
  · apply finSum_congr hm; intro r
    rw [matMul_at, finSum_mul_right]
  · rw [finSum_swap]
    apply finSum_congr hm; intro s
    rw [matMul_at, finSum_mul_left]
    apply finSum_congr hm; intro r
    exact finMul_assoc hm _ _ _

private def matFinAlg (m n : Nat) (hm : 1 < m) (hn : 0 < n) : FinAlg m (n * n) hm where
  mul := matMul (Nat.lt_trans Nat.zero_lt_one hm) hn
  mul_add_left := matMul_add_left _ hn
  mul_add_right := matMul_add_right _ hn
  mul_assoc := matMul_assoc _ hn

-- Matrix unit `E_{p, q}` in `Vec m (n * n)`
private def matUnit {m n : Nat} (hm : 1 < m) (p q : Fin n) : Vec m (n * n) :=
  fun k => if k = matIdx p q then ⟨1, hm⟩ else finZero (Nat.lt_trans Nat.zero_lt_one hm)

private theorem matMul_unit_left {m n : Nat} (hm : 1 < m) (hn : 0 < n)
    (p q : Fin n) (a : Vec m (n * n)) (i j : Fin n) :
    matMul (Nat.lt_trans Nat.zero_lt_one hm) hn (matUnit hm p q) a (matIdx i j) =
    if i = p then a (matIdx q j) else finZero (Nat.lt_trans Nat.zero_lt_one hm) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  rw [matMul_at]
  by_cases hip : i = p
  · subst hip
    rw [if_pos rfl]
    rw [finSum_single hpos q]
    · dsimp only [matUnit]
      rw [if_pos rfl]
      exact Fin.ext (by dsimp only [finMul]; rw [Nat.one_mul, Nat.mod_eq_of_lt (a _).isLt])
    · intro r hr
      dsimp only [matUnit]
      have hne : matIdx i r ≠ matIdx i q := fun heq => by
        have h2 := (matIdx_div_mod i r).2
        rw [heq, (matIdx_div_mod i q).2] at h2
        exact hr (Fin.ext h2.symm)
      rw [if_neg hne, finMul_zero_left]
  · rw [if_neg hip]
    refine Eq.trans (b := finSum hpos (fun _ : Fin n => finZero hpos)) ?_ (finSum_zero hpos)
    apply finSum_congr hpos; intro r
    dsimp only [matUnit]
    have hne : matIdx i r ≠ matIdx p q := fun heq => by
      have h1 := (matIdx_div_mod i r).1
      rw [heq, (matIdx_div_mod p q).1] at h1
      exact hip (Fin.ext h1.symm)
    rw [if_neg hne, finMul_zero_left]

private theorem matMul_unit_right {m n : Nat} (hm : 1 < m) (hn : 0 < n)
    (a : Vec m (n * n)) (p q : Fin n) (i j : Fin n) :
    matMul (Nat.lt_trans Nat.zero_lt_one hm) hn a (matUnit hm p q) (matIdx i j) =
    if j = q then a (matIdx i p) else finZero (Nat.lt_trans Nat.zero_lt_one hm) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  rw [matMul_at]
  by_cases hjq : j = q
  · subst hjq
    rw [if_pos rfl]
    rw [finSum_single hpos p]
    · dsimp only [matUnit]
      rw [if_pos rfl]
      exact Fin.ext (by dsimp only [finMul]; rw [Nat.mul_one, Nat.mod_eq_of_lt (a _).isLt])
    · intro r hr
      dsimp only [matUnit]
      have hne : matIdx r j ≠ matIdx p j := fun heq => by
        have h1 := (matIdx_div_mod r j).1
        rw [heq, (matIdx_div_mod p j).1] at h1
        exact hr (Fin.ext h1.symm)
      rw [if_neg hne, finMul_zero_right]
  · rw [if_neg hjq]
    refine Eq.trans (b := finSum hpos (fun _ : Fin n => finZero hpos)) ?_ (finSum_zero hpos)
    apply finSum_congr hpos; intro r
    dsimp only [matUnit]
    have hne : matIdx r j ≠ matIdx p q := fun heq => by
      have h2 := (matIdx_div_mod r j).2
      rw [heq, (matIdx_div_mod p q).2] at h2
      exact hjq (Fin.ext h2.symm)
    rw [if_neg hne, finMul_zero_right]

-- Finite sum of vectors in `Vec m d`
private def vecSumAux {m d : Nat} (hm : 0 < m) : (k n : Nat) → k ≤ n → (Fin n → Vec m d) → Vec m d
  | 0, _, _, _ => vecZero hm
  | k + 1, n, h, f => vecAdd hm (vecSumAux hm k n (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

private def vecSum {m d n : Nat} (hm : 0 < m) (f : Fin n → Vec m d) : Vec m d :=
  vecSumAux hm n n (Nat.le_refl n) f

private theorem vecSumAux_apply {m d : Nat} (hm : 0 < m) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Vec m d) (idx : Fin d),
      vecSumAux hm k n h f idx = finSumAux hm k n h (fun i => f i idx)
  | 0, _, _, _, _ => rfl
  | k + 1, n, h, f, idx => by
    dsimp only [vecSumAux, vecAdd, finSumAux]
    rw [vecSumAux_apply hm k n (Nat.le_of_succ_le h) f idx]

private theorem vecSum_apply {m d n : Nat} (hm : 0 < m) (f : Fin n → Vec m d) (idx : Fin d) :
    vecSum hm f idx = finSum hm (fun i => f i idx) :=
  vecSumAux_apply hm n n (Nat.le_refl n) f idx

private theorem vecSumAux_map {m d : Nat} (hm : 0 < m) (T : Vec m d → Vec m d)
    (hT : ∀ x y, T (vecAdd hm x y) = vecAdd hm (T x) (T y)) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Vec m d),
      T (vecSumAux hm k n h f) = vecSumAux hm k n h (fun i => T (f i))
  | 0, _, _, _ => add_map_zero hm T hT
  | k + 1, n, h, f => by
    dsimp only [vecSumAux]
    rw [hT, vecSumAux_map hm T hT k n (Nat.le_of_succ_le h) f]

private theorem vecSum_map {m d n : Nat} (hm : 0 < m) (T : Vec m d → Vec m d)
    (hT : ∀ x y, T (vecAdd hm x y) = vecAdd hm (T x) (T y)) (f : Fin n → Vec m d) :
    T (vecSum hm f) = vecSum hm (fun i => T (f i)) :=
  vecSumAux_map hm T hT n n (Nat.le_refl n) f

private theorem vecSum_add {m d n : Nat} (hm : 0 < m) (f g : Fin n → Vec m d) :
    vecSum hm (fun i => vecAdd hm (f i) (g i)) = vecAdd hm (vecSum hm f) (vecSum hm g) := by
  apply funext; intro idx
  rw [vecSum_apply]; dsimp only [vecAdd]; rw [vecSum_apply, vecSum_apply, ← finSum_add]

private theorem vecSum_sub {m d n : Nat} (hm : 0 < m) (f g : Fin n → Vec m d) :
    vecSum hm (fun i => vecSub hm (f i) (g i)) = vecSub hm (vecSum hm f) (vecSum hm g) := by
  apply vecAdd_right_cancel hm (c := vecSum hm g)
  rw [vecSub_add_cancel, ← vecSum_add]
  apply funext; intro idx
  rw [vecSum_apply, vecSum_apply]
  exact finSum_congr hm _ _ (fun i => congrFun (vecSub_add_cancel hm (f i) (g i)) idx)

private theorem vecSum_zero {m d n : Nat} (hm : 0 < m) :
    vecSum hm (fun _ : Fin n => vecZero hm : Fin n → Vec m d) = vecZero hm := by
  apply funext; intro idx
  rw [vecSum_apply]; exact finSum_zero hm

private theorem mat_sum_units_mul {m n : Nat} (hm : 1 < m) (hn : 0 < n) (a : Vec m (n * n)) :
    vecSum (Nat.lt_trans Nat.zero_lt_one hm)
      (fun k : Fin n => matMul (Nat.lt_trans Nat.zero_lt_one hm) hn (matUnit hm k ⟨0, hn⟩)
        (matMul (Nat.lt_trans Nat.zero_lt_one hm) hn (matUnit hm ⟨0, hn⟩ k) a)) = a := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  apply funext; intro idx
  let i : Fin n := ⟨idx.val / n, (Nat.div_lt_iff_lt_mul hn).mpr idx.isLt⟩
  let j : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
  have hidx : idx = matIdx i j := Fin.ext (by
    dsimp only [matIdx, i, j]; rw [Nat.mul_comm (idx.val / n) n]; exact (Nat.div_add_mod idx.val n).symm)
  rw [hidx, vecSum_apply]
  rw [finSum_single hpos i]
  · rw [matMul_unit_left, if_pos rfl, matMul_unit_left, if_pos rfl]
  · intro k hk
    rw [matMul_unit_left, if_neg hk.symm]

private theorem mat_separability_eq {m n : Nat} (hm : 1 < m) (hn : 0 < n)
    (a : Vec m (n * n)) (f : Vec m (n * n) → Vec m (n * n))
    (hf : ∀ x y, f (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) x y) =
      vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (f x) (f y)) :
    vecSum (Nat.lt_trans Nat.zero_lt_one hm)
      (fun k : Fin n => matMul (Nat.lt_trans Nat.zero_lt_one hm) hn
        (matMul (Nat.lt_trans Nat.zero_lt_one hm) hn a (matUnit hm k ⟨0, hn⟩))
        (f (matUnit hm ⟨0, hn⟩ k))) =
    vecSum (Nat.lt_trans Nat.zero_lt_one hm)
      (fun k : Fin n => matMul (Nat.lt_trans Nat.zero_lt_one hm) hn
        (matUnit hm k ⟨0, hn⟩)
        (f (matMul (Nat.lt_trans Nat.zero_lt_one hm) hn (matUnit hm ⟨0, hn⟩ k) a))) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  -- Expand each `a * E_{k, 0} = sum_r a_{r, k} * E_{r, 0}` and `E_{0, r} * a = sum_k a_{r, k} * E_{0, k}`
  -- Wait: for fixed `s : Fin n`, `a * E_{k, 0}` has `(r, 0)` entry `a_{r, k}`,
  -- and `(E_{0, r} * a)` has `(0, k)` entry `a_{r, k}`!
  -- Actually even simpler: for each `r, k`, `E_{r, 0} * f(E_{0, k})` scaled by `a_{r, k}`!
  -- Let's prove `a * E_{k, 0} = sum_r (a_{r,k} • E_{r,0})` and `E_{0,r} * a = sum_k (a_{r,k} • E_{0,k})`.
  have hscale : ∀ (c : Fin m) (u : Vec m (n * n)),
      f (vecNsmul hpos c.val u) = vecNsmul hpos c.val (f u) :=
    fun c u => add_map_nsmul hpos f hf c.val u
  have hmul_scale_l : ∀ (c : Fin m) (u v : Vec m (n * n)),
      matMul hpos hn (vecNsmul hpos c.val u) v = vecNsmul hpos c.val (matMul hpos hn u v) :=
    fun c u v => add_map_nsmul hpos (fun x => matMul hpos hn x v) (fun x y => matMul_add_left hpos hn x y v) c.val u
  have hmul_scale_r : ∀ (c : Fin m) (u v : Vec m (n * n)),
      matMul hpos hn u (vecNsmul hpos c.val v) = vecNsmul hpos c.val (matMul hpos hn u v) :=
    fun c u v => add_map_nsmul hpos (fun y => matMul hpos hn u y) (fun x y => matMul_add_right hpos hn u x y) c.val v
  have ha_right : ∀ k : Fin n,
      matMul hpos hn a (matUnit hm k ⟨0, hn⟩) =
      vecSum hpos (fun r : Fin n => vecNsmul hpos (a (matIdx r k)).val (matUnit hm r ⟨0, hn⟩)) := by
    intro k
    apply funext; intro idx
    let i : Fin n := ⟨idx.val / n, (Nat.div_lt_iff_lt_mul hn).mpr idx.isLt⟩
    let j : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
    have hidx : idx = matIdx i j := Fin.ext (by
      dsimp only [matIdx, i, j]; rw [Nat.mul_comm (idx.val / n) n]; exact (Nat.div_add_mod idx.val n).symm)
    rw [hidx, matMul_unit_right, vecSum_apply]
    by_cases hj : j = ⟨0, hn⟩
    · rw [if_pos hj, hj, finSum_single hpos i]
      · apply Fin.ext
        rw [vecNsmul_val]
        dsimp only [matUnit]
        rw [if_pos rfl, Nat.mul_one, Nat.mod_eq_of_lt (a _).isLt]
      · intro r hr
        apply Fin.ext
        rw [vecNsmul_val]
        dsimp only [matUnit]
        have hne : matIdx i ⟨0, hn⟩ ≠ matIdx r ⟨0, hn⟩ := fun heq => by
          have h1 := (matIdx_div_mod i ⟨0, hn⟩).1
          rw [heq, (matIdx_div_mod r ⟨0, hn⟩).1] at h1
          exact hr (Fin.ext h1)
        rw [if_neg hne]; dsimp only [finZero]; simp
    · rw [if_neg hj]
      refine Eq.trans (finSum_zero (n := n) hpos).symm ?_
      apply finSum_congr hpos; intro r
      symm
      apply Fin.ext; rw [vecNsmul_val]; dsimp only [matUnit]
      have hne : matIdx i j ≠ matIdx r ⟨0, hn⟩ := fun heq => by
        have h2 := (matIdx_div_mod i j).2
        rw [heq, (matIdx_div_mod r ⟨0, hn⟩).2] at h2
        exact hj (Fin.ext h2.symm)
      rw [if_neg hne]; dsimp only [finZero]; simp
  have ha_left : ∀ r : Fin n,
      matMul hpos hn (matUnit hm ⟨0, hn⟩ r) a =
      vecSum hpos (fun k : Fin n => vecNsmul hpos (a (matIdx r k)).val (matUnit hm ⟨0, hn⟩ k)) := by
    intro r
    apply funext; intro idx
    let i : Fin n := ⟨idx.val / n, (Nat.div_lt_iff_lt_mul hn).mpr idx.isLt⟩
    let j : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
    have hidx : idx = matIdx i j := Fin.ext (by
      dsimp only [matIdx, i, j]; rw [Nat.mul_comm (idx.val / n) n]; exact (Nat.div_add_mod idx.val n).symm)
    rw [hidx, matMul_unit_left, vecSum_apply]
    by_cases hi : i = ⟨0, hn⟩
    · rw [if_pos hi, hi, finSum_single hpos j]
      · apply Fin.ext
        rw [vecNsmul_val]
        dsimp only [matUnit]
        rw [if_pos rfl, Nat.mul_one, Nat.mod_eq_of_lt (a _).isLt]
      · intro k hk
        apply Fin.ext
        rw [vecNsmul_val]
        dsimp only [matUnit]
        have hne : matIdx ⟨0, hn⟩ j ≠ matIdx ⟨0, hn⟩ k := fun heq => by
          have h2 := (matIdx_div_mod ⟨0, hn⟩ j).2
          rw [heq, (matIdx_div_mod ⟨0, hn⟩ k).2] at h2
          exact hk (Fin.ext h2)
        rw [if_neg hne]; dsimp only [finZero]; simp
    · rw [if_neg hi]
      refine Eq.trans (finSum_zero (n := n) hpos).symm ?_
      apply finSum_congr hpos; intro k
      symm
      apply Fin.ext; rw [vecNsmul_val]; dsimp only [matUnit]
      have hne : matIdx i j ≠ matIdx ⟨0, hn⟩ k := fun heq => by
        have h1 := (matIdx_div_mod i j).1
        rw [heq, (matIdx_div_mod ⟨0, hn⟩ k).1] at h1
        exact hi (Fin.ext h1.symm)
      rw [if_neg hne]; dsimp only [finZero]; simp
  -- Now expand LHS and RHS to the same double sum over (k, r)
  have hlhs : vecSum hpos
      (fun k : Fin n => matMul hpos hn (matMul hpos hn a (matUnit hm k ⟨0, hn⟩))
        (f (matUnit hm ⟨0, hn⟩ k))) =
      vecSum hpos (fun k : Fin n => vecSum hpos (fun r : Fin n =>
        vecNsmul hpos (a (matIdx r k)).val
          (matMul hpos hn (matUnit hm r ⟨0, hn⟩) (f (matUnit hm ⟨0, hn⟩ k))))) := by
    apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
    apply finSum_congr hpos; intro k
    rw [ha_right k, vecSum_map hpos (fun x => matMul hpos hn x (f (matUnit hm ⟨0, hn⟩ k)))
        (fun x y => matMul_add_left hpos hn x y _)]
    rw [vecSum_apply, vecSum_apply]
    apply finSum_congr hpos; intro r
    rw [hmul_scale_l]
  have hrhs : vecSum hpos
      (fun r : Fin n => matMul hpos hn (matUnit hm r ⟨0, hn⟩)
        (f (matMul hpos hn (matUnit hm ⟨0, hn⟩ r) a))) =
      vecSum hpos (fun r : Fin n => vecSum hpos (fun k : Fin n =>
        vecNsmul hpos (a (matIdx r k)).val
          (matMul hpos hn (matUnit hm r ⟨0, hn⟩) (f (matUnit hm ⟨0, hn⟩ k))))) := by
    apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
    apply finSum_congr hpos; intro r
    rw [ha_left r, vecSum_map hpos f hf,
        vecSum_map hpos (fun y => matMul hpos hn (matUnit hm r ⟨0, hn⟩) y)
          (fun x y => matMul_add_right hpos hn _ x y)]
    rw [vecSum_apply, vecSum_apply]
    apply finSum_congr hpos; intro k
    rw [hscale, hmul_scale_r]
  rw [hlhs, hrhs]
  apply funext; intro idx
  rw [vecSum_apply, vecSum_apply]
  refine Eq.trans (b := finSum hpos (fun k : Fin n => finSum hpos (fun r : Fin n =>
    vecNsmul hpos (a (matIdx r k)).val
      (matMul hpos hn (matUnit hm r ⟨0, hn⟩) (f (matUnit hm ⟨0, hn⟩ k))) idx))) ?_ ?_
  · exact finSum_congr hpos _ _ (fun k => vecSum_apply hpos _ idx)
  · rw [finSum_swap]
    exact finSum_congr hpos _ _ (fun r => (vecSum_apply hpos _ idx).symm)

private theorem matFinAlg_vanishesHH3 (m n : Nat) (hm : 1 < m) (hn : 0 < n) :
    VanishesHH3 (matFinAlg m n hm hn) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  intro ω hcoc
  let A := matFinAlg m n hm hn
  let μ : Hoch2 A :=
    { fn := fun x y => vecSum hpos (fun k : Fin n =>
        A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (matUnit hm ⟨0, hn⟩ k) x y))
      add_left := fun x y z => by
        rw [← vecSum_add]
        apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
        apply finSum_congr hpos; intro k
        rw [ω.add_2, A.mul_add_right]
      add_right := fun x y z => by
        rw [← vecSum_add]
        apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
        apply finSum_congr hpos; intro k
        rw [ω.add_3, A.mul_add_right] }
  refine ⟨μ, fun x y z => ?_⟩
  -- For each `k : Fin n`, `hochDiff3 A ω (E_{0, k}) x y z = 0`:
  -- `E_{0,k} * ω(x,y,z) - ω(E_{0,k}*x, y, z) + ω(E_{0,k}, x*y, z) - ω(E_{0,k}, x, y*z) + ω(E_{0,k}, x, y) * z = 0`
  -- Left-multiply by `E_{k, 0}` and sum over `k`:
  -- `sum_k E_{k,0} E_{0,k} ω(x,y,z) = ω(x,y,z)`
  -- `sum_k E_{k,0} ω(E_{0,k}*x, y, z) = sum_k (x * E_{k,0}) ω(E_{0,k}, y, z) = x * μ(y, z)` (by separability!)
  -- `sum_k E_{k,0} ω(E_{0,k}, x*y, z) = μ(x*y, z)`
  -- `sum_k E_{k,0} ω(E_{0,k}, x, y*z) = μ(x, y*z)`
  -- `sum_k E_{k,0} (ω(E_{0,k}, x, y) * z) = μ(x, y) * z`
  -- Hence `ω(x, y, z) - hochDiff2 A μ x y z = 0`, so `hochDiff2 A μ x y z = ω(x, y, z)`!
  have hsum0 : vecSum hpos (fun k : Fin n =>
      A.mul (matUnit hm k ⟨0, hn⟩) (hochDiff3 A ω (matUnit hm ⟨0, hn⟩ k) x y z)) = vecZero hpos := by
    refine Eq.trans (b := vecSum hpos (fun _ : Fin n => vecZero hpos)) ?_ (vecSum_zero hpos)
    apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
    apply finSum_congr hpos; intro k
    rw [hcoc, add_map_zero hpos (fun u => A.mul (matUnit hm k ⟨0, hn⟩) u)
          (fun a b => A.mul_add_right _ a b)]
  have hexpand : vecSum hpos (fun k : Fin n =>
      A.mul (matUnit hm k ⟨0, hn⟩) (hochDiff3 A ω (matUnit hm ⟨0, hn⟩ k) x y z)) =
      vecSub hpos (ω.fn x y z) (hochDiff2 A μ x y z) := by
    have hmul_sub : ∀ (u a b : Vec m (n * n)),
        A.mul u (vecSub hpos a b) = vecSub hpos (A.mul u a) (A.mul u b) :=
      fun u a b => add_map_sub hpos (fun v => A.mul u v) (fun v1 v2 => A.mul_add_right u v1 v2) a b
    have hterm : ∀ k : Fin n,
        A.mul (matUnit hm k ⟨0, hn⟩) (hochDiff3 A ω (matUnit hm ⟨0, hn⟩ k) x y z) =
        vecAdd hpos
          (vecAdd hpos
            (vecSub hpos
              (A.mul (matUnit hm k ⟨0, hn⟩) (A.mul (matUnit hm ⟨0, hn⟩ k) (ω.fn x y z)))
              (A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (A.mul (matUnit hm ⟨0, hn⟩ k) x) y z)))
            (vecSub hpos
              (A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (matUnit hm ⟨0, hn⟩ k) (A.mul x y) z))
              (A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (matUnit hm ⟨0, hn⟩ k) x (A.mul y z)))))
          (A.mul (matUnit hm k ⟨0, hn⟩) (A.mul (ω.fn (matUnit hm ⟨0, hn⟩ k) x y) z)) := by
      intro k
      dsimp only [hochDiff3]
      rw [A.mul_add_right, A.mul_add_right, hmul_sub, hmul_sub]
    have hrewrite : vecSum hpos (fun k : Fin n =>
        A.mul (matUnit hm k ⟨0, hn⟩) (hochDiff3 A ω (matUnit hm ⟨0, hn⟩ k) x y z)) =
        vecAdd hpos
          (vecAdd hpos
            (vecSub hpos
              (vecSum hpos (fun k : Fin n => A.mul (matUnit hm k ⟨0, hn⟩) (A.mul (matUnit hm ⟨0, hn⟩ k) (ω.fn x y z))))
              (vecSum hpos (fun k : Fin n => A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (A.mul (matUnit hm ⟨0, hn⟩ k) x) y z))))
            (vecSub hpos
              (vecSum hpos (fun k : Fin n => A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (matUnit hm ⟨0, hn⟩ k) (A.mul x y) z)))
              (vecSum hpos (fun k : Fin n => A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (matUnit hm ⟨0, hn⟩ k) x (A.mul y z))))))
          (vecSum hpos (fun k : Fin n => A.mul (matUnit hm k ⟨0, hn⟩) (A.mul (ω.fn (matUnit hm ⟨0, hn⟩ k) x y) z))) := by
      rw [← vecSum_sub, ← vecSum_sub, ← vecSum_add, ← vecSum_add]
      apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
      exact finSum_congr hpos _ _ (fun k => congrFun (hterm k) idx)
    rw [hrewrite]
    -- Term 1: `ω.fn x y z`
    have ht1 : vecSum hpos (fun k : Fin n =>
        A.mul (matUnit hm k ⟨0, hn⟩) (A.mul (matUnit hm ⟨0, hn⟩ k) (ω.fn x y z))) = ω.fn x y z :=
      mat_sum_units_mul hm hn (ω.fn x y z)
    -- Term 2: `A.mul x (μ.fn y z)` via `mat_separability_eq`
    have ht2 : vecSum hpos (fun k : Fin n =>
        A.mul (matUnit hm k ⟨0, hn⟩) (ω.fn (A.mul (matUnit hm ⟨0, hn⟩ k) x) y z)) =
        A.mul x (μ.fn y z) := by
      have hsep := mat_separability_eq hm hn x (fun u => ω.fn u y z) (fun a b => ω.add_1 a b y z)
      change vecSum hpos (fun k => matMul hpos hn (matUnit hm k ⟨0, hn⟩) (ω.fn (matMul hpos hn (matUnit hm ⟨0, hn⟩ k) x) y z)) = _
      rw [← hsep]
      dsimp only [μ]
      rw [vecSum_map hpos (fun u => A.mul x u) (fun a b => A.mul_add_right x a b)]
      apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
      exact finSum_congr hpos _ _ (fun k => congrFun (A.mul_assoc x (matUnit hm k ⟨0, hn⟩) _) idx)
    -- Term 5: `A.mul (μ.fn x y) z`
    have ht5 : vecSum hpos (fun k : Fin n =>
        A.mul (matUnit hm k ⟨0, hn⟩) (A.mul (ω.fn (matUnit hm ⟨0, hn⟩ k) x y) z)) =
        A.mul (μ.fn x y) z := by
      dsimp only [μ]
      rw [vecSum_map hpos (fun u => A.mul u z) (fun a b => A.mul_add_left a b z)]
      apply funext; intro idx; rw [vecSum_apply, vecSum_apply]
      exact finSum_congr hpos _ _ (fun k => congrFun (A.mul_assoc (matUnit hm k ⟨0, hn⟩) _ z).symm idx)
    rw [ht1, ht2, ht5]
    -- Show `((ω - a) + (b - c)) + d = ω - ((a - b) + (c - d))`
    dsimp only [hochDiff2]
    let a := A.mul x (μ.fn y z)
    let b := μ.fn (A.mul x y) z
    let c := μ.fn x (A.mul y z)
    let d' := A.mul (μ.fn x y) z
    show vecAdd hpos (vecAdd hpos (vecSub hpos (ω.fn x y z) a) (vecSub hpos b c)) d' =
      vecSub hpos (ω.fn x y z) (vecAdd hpos (vecSub hpos a b) (vecSub hpos c d'))
    apply vecAdd_right_cancel hpos (c := vecAdd hpos (vecSub hpos a b) (vecSub hpos c d'))
    rw [vecSub_add_cancel]
    -- LHS + ((a - b) + (c - d')) = ω
    have htele : ∀ u v w : Vec m (n * n),
        vecAdd hpos (vecSub hpos u v) (vecSub hpos v w) = vecSub hpos u w := by
      intro u v w
      apply vecAdd_right_cancel hpos (c := w)
      rw [vecAdd_assoc, vecSub_add_cancel, vecSub_add_cancel, vecSub_add_cancel]
    rw [vecAdd_assoc hpos (vecAdd hpos _ _), ← vecAdd_assoc hpos d',
        vecAdd_comm hpos d' (vecSub hpos a b), vecAdd_assoc hpos (vecSub hpos a b),
        vecAdd_comm hpos d' (vecSub hpos c d'), vecSub_add_cancel,
        vecAdd_assoc hpos (vecSub hpos (ω.fn x y z) a),
        ← vecAdd_assoc hpos (vecSub hpos b c),
        vecAdd_comm hpos (vecSub hpos b c) (vecSub hpos a b),
        vecAdd_assoc hpos (vecSub hpos a b), vecSub_add_cancel,
        vecAdd_sub_assoc, vecSub_add_cancel, vecAdd_sub_cancel]
  have heq : vecSub hpos (ω.fn x y z) (hochDiff2 A μ x y z) = vecZero hpos :=
    hexpand.symm.trans hsum0
  exact ((vecSub_eq_zero_iff hpos _ _).mp heq).symm

-- Integer matrix multiplication associativity & reduction mod m

private theorem intSumAux_congr :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Int),
      (∀ i : Fin n, i.val < k → f i = g i) →
      intSumAux k n h f = intSumAux k n h g
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, h, f, g, hfg => by
    dsimp only [intSumAux]
    rw [intSumAux_congr k n (Nat.le_of_succ_le h) f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
        hfg ⟨k, h⟩ (Nat.lt_succ_self k)]

private theorem intSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    intSum f = intSum g :=
  intSumAux_congr n n (Nat.le_refl n) f g (fun i _ => h i)

private theorem intSumAux_zero :
    ∀ (k n : Nat) (h : k ≤ n), intSumAux k n h (fun _ => 0) = 0
  | 0, _, _ => rfl
  | k + 1, n, h => by
    dsimp only [intSumAux]
    rw [intSumAux_zero k n (Nat.le_of_succ_le h)]; omega

private theorem intSum_zero {n : Nat} : intSum (fun _ : Fin n => (0 : Int)) = 0 :=
  intSumAux_zero n n (Nat.le_refl n)

private theorem intSumAux_add :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Int),
      intSumAux k n h (fun i => f i + g i) = intSumAux k n h f + intSumAux k n h g
  | 0, _, _, _, _ => rfl
  | k + 1, n, h, f, g => by
    dsimp only [intSumAux]
    rw [intSumAux_add k n (Nat.le_of_succ_le h) f g]; omega

private theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g :=
  intSumAux_add n n (Nat.le_refl n) f g

private theorem intSumAux_mul_left (c : Int) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
      c * intSumAux k n h f = intSumAux k n h (fun i => c * f i)
  | 0, _, _, _ => Int.mul_zero c
  | k + 1, n, h, f => by
    dsimp only [intSumAux]
    rw [Int.mul_add, intSumAux_mul_left c k n (Nat.le_of_succ_le h) f]

private theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    c * intSum f = intSum (fun i => c * f i) :=
  intSumAux_mul_left c n n (Nat.le_refl n) f

private theorem intSumAux_mul_right (c : Int) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
      intSumAux k n h f * c = intSumAux k n h (fun i => f i * c)
  | 0, _, _, _ => Int.zero_mul c
  | k + 1, n, h, f => by
    dsimp only [intSumAux]
    rw [Int.add_mul, intSumAux_mul_right c k n (Nat.le_of_succ_le h) f]

private theorem intSum_mul_right {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum f * c = intSum (fun i => f i * c) :=
  intSumAux_mul_right c n n (Nat.le_refl n) f

private theorem intSumAux_swap {n2 : Nat} :
    ∀ (k1 n1 : Nat) (h1 : k1 ≤ n1) (f : Fin n1 → Fin n2 → Int),
      intSumAux k1 n1 h1 (fun i => intSum (fun j => f i j)) =
      intSum (fun j => intSumAux k1 n1 h1 (fun i => f i j))
  | 0, _, _, _ => intSum_zero.symm
  | k1 + 1, n1, h1, f => by
    dsimp only [intSumAux]
    rw [intSumAux_swap k1 n1 (Nat.le_of_succ_le h1) f, ← intSum_add]

private theorem intSum_swap {n1 n2 : Nat} (f : Fin n1 → Fin n2 → Int) :
    intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j)) :=
  intSumAux_swap n1 n1 (Nat.le_refl n1) f

private theorem intMatMul_at {n : Nat} (hn : 0 < n) (a b : Fin (n * n) → Int) (i j : Fin n) :
    intMatMul hn a b (matIdx i j) = intSum (fun r : Fin n => a (matIdx i r) * b (matIdx r j)) := by
  dsimp only [intMatMul]
  have ⟨hd, hmod⟩ := matIdx_div_mod i j
  have hi : (⟨(matIdx i j).val / n, (Nat.div_lt_iff_lt_mul hn).mpr (matIdx i j).isLt⟩ : Fin n) = i :=
    Fin.ext hd
  have hj : (⟨(matIdx i j).val % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
  rw [hi, hj]

private theorem intMatMul_assoc {n : Nat} (hn : 0 < n) (a b c : Fin (n * n) → Int) :
    intMatMul hn (intMatMul hn a b) c = intMatMul hn a (intMatMul hn b c) := by
  apply funext; intro k
  let i : Fin n := ⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩
  let j : Fin n := ⟨k.val % n, Nat.mod_lt _ hn⟩
  have hk : k = matIdx i j := Fin.ext (by
    dsimp only [matIdx, i, j]; rw [Nat.mul_comm (k.val / n) n]; exact (Nat.div_add_mod k.val n).symm)
  rw [hk, intMatMul_at, intMatMul_at]
  refine Eq.trans (b := intSum (fun r : Fin n => intSum (fun s : Fin n =>
    a (matIdx i s) * b (matIdx s r) * c (matIdx r j)))) ?_ ?_
  · apply intSum_congr; intro r
    rw [intMatMul_at, intSum_mul_right]
  · rw [intSum_swap]
    apply intSum_congr; intro s
    rw [intMatMul_at, intSum_mul_left]
    apply intSum_congr; intro r
    exact Int.mul_assoc _ _ _

private theorem intMod_toNat_add {m : Nat} (hm : 0 < m) (x y : Int) :
    ((x + y) % (m : Int)).toNat = ((x % (m : Int)).toNat + (y % (m : Int)).toNat) % m := by
  have hx0 : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  have hy0 : 0 ≤ y % (m : Int) := Int.emod_nonneg y (by omega)
  have hxy0 : 0 ≤ (x + y) % (m : Int) := Int.emod_nonneg (x + y) (by omega)
  have h1 : (x + y) % (m : Int) = (x % (m : Int) + y % (m : Int)) % (m : Int) := Int.add_emod x y m
  have h2 : ((x % (m : Int)).toNat : Int) = x % (m : Int) := Int.toNat_of_nonneg hx0
  have h3 : ((y % (m : Int)).toNat : Int) = y % (m : Int) := Int.toNat_of_nonneg hy0
  have h4 : ((((x % (m : Int)).toNat + (y % (m : Int)).toNat) % m : Nat) : Int) =
      (((x % (m : Int)).toNat : Int) + ((y % (m : Int)).toNat : Int)) % (m : Int) := by
    rw [Int.natCast_emod, Int.natCast_add]
  apply Int.ofNat.inj
  change (((x + y) % (m : Int)).toNat : Int) = ((((x % (m : Int)).toNat + (y % (m : Int)).toNat) % m : Nat) : Int)
  rw [Int.toNat_of_nonneg hxy0, h4, h2, h3, h1]

private theorem intMod_toNat_mul {m : Nat} (hm : 0 < m) (x y : Int) :
    ((x * y) % (m : Int)).toNat = ((x % (m : Int)).toNat * (y % (m : Int)).toNat) % m := by
  have hx0 : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  have hy0 : 0 ≤ y % (m : Int) := Int.emod_nonneg y (by omega)
  have hxy0 : 0 ≤ (x * y) % (m : Int) := Int.emod_nonneg (x * y) (by omega)
  have h1 : (x * y) % (m : Int) = (x % (m : Int) * (y % (m : Int))) % (m : Int) := Int.mul_emod x y m
  have h2 : ((x % (m : Int)).toNat : Int) = x % (m : Int) := Int.toNat_of_nonneg hx0
  have h3 : ((y % (m : Int)).toNat : Int) = y % (m : Int) := Int.toNat_of_nonneg hy0
  have h4 : ((((x % (m : Int)).toNat * (y % (m : Int)).toNat) % m : Nat) : Int) =
      (((x % (m : Int)).toNat : Int) * ((y % (m : Int)).toNat : Int)) % (m : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  apply Int.ofNat.inj
  change (((x * y) % (m : Int)).toNat : Int) = ((((x % (m : Int)).toNat * (y % (m : Int)).toNat) % m : Nat) : Int)
  rw [Int.toNat_of_nonneg hxy0, h4, h2, h3, h1]

private theorem intSumAux_mod {m : Nat} (hm : 0 < m) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
      (intSumAux k n h f % (m : Int)).toNat =
      (finSumAux hm k n h (fun i => ⟨(f i % (m : Int)).toNat, by
        have _h1 := Int.emod_nonneg (f i) (by omega : (m : Int) ≠ 0)
        have h2 := Int.emod_lt_of_pos (f i) (by omega : (0 : Int) < m)
        omega⟩)).val
  | 0, _, _, _ => by dsimp only [intSumAux, finSumAux, finZero]; simp
  | k + 1, n, h, f => by
    dsimp only [intSumAux, finSumAux, finAdd]
    rw [intMod_toNat_add hm, intSumAux_mod hm k n (Nat.le_of_succ_le h) f]

private theorem part2_matrix_algebras (m n : Nat) (hm : 1 < m) (hn : 0 < n) :
    ∃ A : FinAlg m (n * n) hm,
      (∀ a b, A.mul a b = matMul (Nat.lt_trans Nat.zero_lt_one hm) hn a b) ∧
      VanishesHH3 A ∧
      (∃ L : BilinLift A, IsFlatAssocLift L) ∧
      (∀ a b c : Fin (n * n) → Int,
        intMatMul hn (intMatMul hn a b) c = intMatMul hn a (intMatMul hn b c) ∧
        intVecMod (Nat.lt_trans Nat.zero_lt_one hm) (intMatMul hn a b) =
          A.mul (intVecMod (Nat.lt_trans Nat.zero_lt_one hm) a)
            (intVecMod (Nat.lt_trans Nat.zero_lt_one hm) b)) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  let A := matFinAlg m n hm hn
  -- Construct flat W_2 lift via `matMul` mod `m * m`
  have hmod_finSumAux : ∀ (k : Nat) (hk : k ≤ n) (f : Fin n → Fin (m * m)),
      (finSumAux hpos2 k n hk f).val % m =
      (finSumAux hpos k n hk (fun r => ⟨(f r).val % m, Nat.mod_lt _ hpos⟩)).val := by
    intro k hk f
    induction k with
    | zero => dsimp only [finSumAux, finZero]; simp
    | succ k ih =>
      dsimp only [finSumAux, finAdd]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m m), Nat.add_mod, ih (Nat.le_of_succ_le hk)]
  let L : BilinLift A :=
    { mul0 := matMul hpos2 hn
      mul0_add_left := matMul_add_left hpos2 hn
      mul0_add_right := matMul_add_right hpos2 hn
      mod_eq := fun x y => by
        apply funext; intro idx; apply Fin.ext
        dsimp only [vecMod, matMul, finSum, A, matFinAlg]
        rw [hmod_finSumAux]
        apply congrArg Fin.val
        apply finSum_congr hpos; intro r
        apply Fin.ext
        dsimp only [finMul]
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m m), Nat.mul_mod] }
  refine ⟨A, fun _ _ => rfl, matFinAlg_vanishesHH3 m n hm hn,
    ⟨L, matMul_assoc hpos2 hn⟩, fun a b c => ⟨intMatMul_assoc hn a b c, ?_⟩⟩
  apply funext; intro idx; apply Fin.ext
  dsimp only [intVecMod, intMatMul, A, matFinAlg, matMul, intSum, finSum]
  rw [intSumAux_mod hpos]
  apply congrArg Fin.val
  apply finSum_congr hpos; intro r
  apply Fin.ext
  dsimp only [finMul]
  exact intMod_toNat_mul hpos _ _

-- ============================================================================
-- 4. Part 3: Truncated de Rham DG-Algebra `A_p` Non-Liftability (All `p >= 2`)
-- ============================================================================

private theorem finSumAux_eq_of_zero_above {m : Nat} (hm : 0 < m) :
    ∀ (k1 k2 n : Nat) (h1 : k1 ≤ k2) (h2 : k2 ≤ n) (f : Fin n → Fin m),
      (∀ i : Fin n, k1 ≤ i.val → i.val < k2 → f i = finZero hm) →
      finSumAux hm k2 n h2 f = finSumAux hm k1 n (Nat.le_trans h1 h2) f
  | k1, k2, n, h1, h2, f, hzero => by
    induction k2 with
    | zero =>
      have hk1 : k1 = 0 := Nat.eq_zero_of_le_zero h1
      subst hk1; rfl
    | succ k2 ih =>
      by_cases heq : k1 = k2 + 1
      · subst heq; rfl
      · have hlt : k1 ≤ k2 := by omega
        dsimp only [finSumAux]
        rw [hzero ⟨k2, h2⟩ hlt (Nat.lt_succ_self k2), finAdd_zero]
        exact ih hlt (Nat.le_of_succ_le h2) (fun i hi1 hi2 => hzero i hi1 (Nat.lt_succ_of_lt hi2))

private theorem finSumAux_shift_rev {m n : Nat} (hm : 0 < m) :
    ∀ (k : Nat) (hk : k < n) (f g : Fin n → Fin m),
      (∀ r : Nat, (hr : r ≤ k) →
        f ⟨r, Nat.lt_of_le_of_lt hr hk⟩ = g ⟨k - r, Nat.lt_of_le_of_lt (Nat.sub_le k r) hk⟩) →
      finSumAux hm (k + 1) n hk f = finSumAux hm (k + 1) n hk g := by
  intro k hk
  induction k with
  | zero =>
    intro f g hfg
    dsimp only [finSumAux]
    rw [hfg 0 (Nat.le_refl 0)]
  | succ k ih =>
    intro f g hfg
    -- `sum_{r=0}^{k+1} f(r) = f(0) + sum_{s=0}^k f(s+1)`
    -- `sum_{r=0}^{k+1} g(r) = sum_{s=0}^k g(s) + g(k+1)`
    -- By `hfg 0`, `f(0) = g(k+1)`, and for `s ≤ k`, `f(s+1) = g(k - s)`.
    have hsplit : ∀ (t : Nat) (ht : t + 1 ≤ n) (h : Fin n → Fin m),
        finSumAux hm (t + 1) n ht h =
        finAdd hm (h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ t) ht⟩)
          (finSumAux hm t n (Nat.le_of_succ_le ht) (fun i =>
            if hi : i.val + 1 < n then h ⟨i.val + 1, hi⟩ else finZero hm)) := by
      intro t
      induction t with
      | zero =>
        intro ht h
        dsimp only [finSumAux]
        rw [finZero_add, finAdd_zero]
      | succ t iht =>
        intro ht h
        change finAdd hm (finSumAux hm (t + 1) n (Nat.le_of_succ_le ht) h) (h ⟨t + 1, ht⟩) =
          finAdd hm (h ⟨0, _⟩)
            (finAdd hm (finSumAux hm t n _ _) (if hi : t + 1 < n then h ⟨t + 1, hi⟩ else finZero hm))
        rw [iht (Nat.le_of_succ_le ht) h, finAdd_assoc, dif_pos (by omega : t + 1 < n)]
    rw [hsplit (k + 1) hk f]
    dsimp only [finSumAux]
    rw [finAdd_comm hm (f ⟨0, _⟩), hfg 0 (Nat.zero_le _)]
    apply congrArg (fun u => finAdd hm u (g ⟨k + 1, hk⟩))
    exact ih (Nat.lt_of_succ_lt hk)
      (fun i => if hi : i.val + 1 < n then f ⟨i.val + 1, hi⟩ else finZero hm) g
      (fun r hr => by
        have hr1 : r + 1 < n := Nat.lt_of_le_of_lt (Nat.succ_le_succ hr) hk
        rw [dif_pos hr1]
        have hsub : k + 1 - (r + 1) = k - r := by omega
        have heq := hfg (r + 1) (Nat.succ_le_succ hr)
        simpa only [hsub] using heq)

private theorem truncPolyMul_comm (p : Nat) (hp : 1 < p) (a b : Vec p p) :
    truncPolyMul p hp a b = truncPolyMul p hp b a := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  apply funext; intro k
  dsimp only [truncPolyMul, finSum]
  rw [finSumAux_eq_of_zero_above hpos (k.val + 1) p p k.isLt (Nat.le_refl p) _
        (fun i hi _ => by rw [if_neg (by omega)])]
  rw [finSumAux_eq_of_zero_above hpos (k.val + 1) p p k.isLt (Nat.le_refl p) _
        (fun i hi _ => by rw [if_neg (by omega)])]
  exact finSumAux_shift_rev hpos k.val k.isLt _ _ (fun r hr => by
    rw [if_pos hr, if_pos (Nat.sub_le k.val r)]
    have hsub : k.val - (k.val - r) = r := Nat.sub_sub_self hr
    have hfin1 : (⟨k.val - (k.val - r), Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin p) =
        ⟨r, Nat.lt_of_le_of_lt hr k.isLt⟩ := Fin.ext hsub
    rw [hfin1, finMul_comm])

private theorem finSumAux_shift_add {m n : Nat} (hm : 0 < m) (r : Nat) :
    ∀ (d : Nat) (hrd : r + d < n) (f : Fin n → Fin m),
      finSumAux hm (r + d + 1) n hrd (fun t => if r ≤ t.val then f t else finZero hm) =
      finSumAux hm (d + 1) n (Nat.lt_of_le_of_lt (Nat.le_add_left d r) hrd)
        (fun s => if h : r + s.val < n then f ⟨r + s.val, h⟩ else finZero hm)
  | 0, hrd, f => by
    have hrn : r ≤ n := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_refl r) hrd)
    have hzero : finSumAux hm r n hrn
        (fun t => if r ≤ t.val then f t else finZero hm) = finZero hm := by
      refine Eq.trans (b := finSumAux hm r n hrn (fun _ => finZero hm)) ?_ (finSumAux_zero hm r n hrn)
      exact finSumAux_congr hm r n hrn _ _ (fun i hi => by rw [if_neg (by omega)])
    dsimp only [finSumAux]
    rw [hzero, finZero_add, finZero_add, if_pos (Nat.le_refl r), dif_pos hrd]
    have h1 : r + 0 = r := Nat.add_zero r
    have hfin : (⟨r + 0, hrd⟩ : Fin n) = ⟨r, hrd⟩ := Fin.ext h1
    rw [hfin]
  | d + 1, hrd, f => by
    have hprev : r + d < n := Nat.lt_of_succ_lt hrd
    change finAdd hm (finSumAux hm (r + d + 1) n hprev (fun t => if r ≤ t.val then f t else finZero hm))
      (if r ≤ r + (d + 1) then f ⟨r + (d + 1), hrd⟩ else finZero hm) =
      finAdd hm (finSumAux hm (d + 1) n (Nat.lt_of_le_of_lt (Nat.le_add_left d r) hprev)
        (fun s => if h : r + s.val < n then f ⟨r + s.val, h⟩ else finZero hm))
      (if h : r + (d + 1) < n then f ⟨r + (d + 1), h⟩ else finZero hm)
    rw [finSumAux_shift_add hm r d hprev f, if_pos (Nat.le_add_right r (d + 1)), dif_pos hrd]

private theorem truncPolyMul_assoc (p : Nat) (hp : 1 < p) (a b c : Vec p p) :
    truncPolyMul p hp (truncPolyMul p hp a b) c =
    truncPolyMul p hp a (truncPolyMul p hp b c) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  apply funext; intro k
  dsimp only [truncPolyMul]
  -- Expand LHS: `sum_t (if t <= k then (sum_r (if r <= t then a_r b_{t-r} else 0)) * c_{k-t} else 0)`
  -- = `sum_r sum_t (if r <= t && t <= k then a_r * b_{t-r} * c_{k-t} else 0)`
  have hlhs : finSum hpos (fun t : Fin p =>
      if t.val ≤ k.val then
        finMul hpos
          (finSum hpos (fun r : Fin p =>
            if r.val ≤ t.val then
              finMul hpos (a r) (b ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩)
            else finZero hpos))
          (c ⟨k.val - t.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
      else finZero hpos) =
      finSum hpos (fun r : Fin p =>
        finSum hpos (fun t : Fin p =>
          if h : r.val ≤ t.val ∧ t.val ≤ k.val then
            finMul hpos (finMul hpos (a r)
              (b ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩))
              (c ⟨k.val - t.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
          else finZero hpos)) := by
    rw [finSum_swap]
    apply finSum_congr hpos; intro t
    by_cases htk : t.val ≤ k.val
    · rw [if_pos htk, finSum_mul_right]
      apply finSum_congr hpos; intro r
      by_cases hrt : r.val ≤ t.val
      · rw [if_pos hrt, dif_pos ⟨hrt, htk⟩]
      · rw [if_neg hrt, finMul_zero_left, dif_neg (fun h => hrt h.1)]
    · rw [if_neg htk]
      refine Eq.trans (finSum_zero (n := p) hpos).symm ?_
      apply finSum_congr hpos; intro r
      rw [dif_neg (fun h => htk h.2)]
  -- Expand RHS: `sum_r sum_s (if r <= k && s <= k - r then a_r * (b_s * c_{k - r - s}) else 0)`
  have hrhs : finSum hpos (fun r : Fin p =>
      if r.val ≤ k.val then
        finMul hpos (a r)
          (finSum hpos (fun s : Fin p =>
            if s.val ≤ k.val - r.val then
              finMul hpos (b s) (c ⟨k.val - r.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩)
            else finZero hpos))
      else finZero hpos) =
      finSum hpos (fun r : Fin p =>
        finSum hpos (fun s : Fin p =>
          if h : r.val ≤ k.val ∧ s.val ≤ k.val - r.val then
            finMul hpos (finMul hpos (a r) (b s))
              (c ⟨k.val - r.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩)
          else finZero hpos)) := by
    apply finSum_congr hpos; intro r
    by_cases hrk : r.val ≤ k.val
    · rw [if_pos hrk, finSum_mul_left]
      apply finSum_congr hpos; intro s
      by_cases hskr : s.val ≤ k.val - r.val
      · rw [if_pos hskr, dif_pos ⟨hrk, hskr⟩, finMul_assoc]
      · rw [if_neg hskr, finMul_zero_right, dif_neg (fun h => hskr h.2)]
    · rw [if_neg hrk]
      refine Eq.trans (finSum_zero (n := p) hpos).symm ?_
      apply finSum_congr hpos; intro s
      rw [dif_neg (fun h => hrk h.1)]
  rw [hlhs, hrhs]
  apply finSum_congr hpos; intro r
  by_cases hrk : r.val ≤ k.val
  · dsimp only [finSum]
    rw [finSumAux_eq_of_zero_above hpos (k.val + 1) p p k.isLt (Nat.le_refl p) _
          (fun t ht _ => by rw [dif_neg (by omega)])]
    rw [finSumAux_eq_of_zero_above hpos (k.val - r.val + 1) p p (by omega) (Nat.le_refl p) _
          (fun s hs _ => by rw [dif_neg (by omega)])]
    have hkd : r.val + (k.val - r.val) = k.val := Nat.add_sub_of_le hrk
    have hshift := finSumAux_shift_add hpos r.val (k.val - r.val) (by omega : r.val + (k.val - r.val) < p)
      (fun t => if t.val ≤ k.val then
        finMul hpos (finMul hpos (a r)
          (b ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩))
          (c ⟨k.val - t.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
        else finZero hpos)
    have hL : finSumAux hpos (k.val + 1) p k.isLt (fun t : Fin p =>
        if h : r.val ≤ t.val ∧ t.val ≤ k.val then
          finMul hpos (finMul hpos (a r)
            (b ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩))
            (c ⟨k.val - t.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
        else finZero hpos) =
      finSumAux hpos (r.val + (k.val - r.val) + 1) p (by omega)
        (fun t : Fin p => if r.val ≤ t.val then
          if t.val ≤ k.val then
            finMul hpos (finMul hpos (a r)
              (b ⟨t.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩))
              (c ⟨k.val - t.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
          else finZero hpos
        else finZero hpos) := by
      have hgen : ∀ (n1 n2 : Nat) (h1 : n1 ≤ p) (h2 : n2 ≤ p) (f1 f2 : Fin p → Fin p),
          n1 = n2 → (∀ t : Fin p, t.val < n1 → f1 t = f2 t) →
          finSumAux hpos n1 p h1 f1 = finSumAux hpos n2 p h2 f2 := by
        intro n1 n2 h1 h2 f1 f2 heq hfg; subst heq; exact finSumAux_congr hpos n1 p h1 f1 f2 hfg
      apply hgen _ _ _ _ _ _ (by omega)
      intro t _
      by_cases h1 : r.val ≤ t.val
      · by_cases h2 : t.val ≤ k.val
        · rw [dif_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
        · rw [dif_neg (fun h => h2 h.2), if_pos h1, if_neg h2]
      · rw [dif_neg (fun h => h1 h.1), if_neg h1]
    rw [hL, hshift]
    apply finSumAux_congr hpos; intro s hs
    have hskr : s.val ≤ k.val - r.val := by omega
    have hrsp : r.val + s.val < p := by omega
    rw [dif_pos hrsp, if_pos (by omega : r.val + s.val ≤ k.val), dif_pos ⟨hrk, hskr⟩]
    have hb : (⟨r.val + s.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrsp⟩ : Fin p) = s :=
      Fin.ext (by dsimp only; omega)
    have hc : (⟨k.val - (r.val + s.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin p) =
        ⟨k.val - r.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hb, hc]
  · refine Eq.trans (b := finZero hpos) ?_ ?_
    · refine Eq.trans (b := finSum hpos (fun _ : Fin p => finZero hpos)) ?_ (finSum_zero hpos)
      apply finSum_congr hpos; intro t; rw [dif_neg (by omega)]
    · refine Eq.trans (finSum_zero (n := p) hpos).symm ?_
      apply finSum_congr hpos; intro s; rw [dif_neg (fun h => hrk h.1)]

private def stdBasisVec (p : Nat) (hp : 1 < p) (j : Fin p) : Vec p p :=
  fun i => if i = j then ⟨1, hp⟩ else finZero (Nat.lt_trans Nat.zero_lt_one hp)

private theorem truncPolyMul_one_left (p : Nat) (hp : 1 < p) (b : Vec p p) :
    truncPolyMul p hp (stdBasisVec p hp ⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩) b = b := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  apply funext; intro k
  dsimp only [truncPolyMul]
  rw [finSum_single hpos ⟨0, hpos⟩]
  · rw [if_pos (Nat.zero_le _)]
    dsimp only [stdBasisVec]
    rw [if_pos rfl]
    have hfin : (⟨k.val - 0, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin p) = k :=
      Fin.ext (Nat.sub_zero k.val)
    rw [hfin]
    exact Fin.ext (by dsimp only [finMul]; rw [Nat.one_mul, Nat.mod_eq_of_lt (b k).isLt])
  · intro r hr
    by_cases hrk : r.val ≤ k.val
    · rw [if_pos hrk]; dsimp only [stdBasisVec]; rw [if_neg hr, finMul_zero_left]
    · rw [if_neg hrk]

private theorem truncPolyMul_add_left (p : Nat) (hp : 1 < p) (a b c : Vec p p) :
    truncPolyMul p hp (vecAdd (Nat.lt_trans Nat.zero_lt_one hp) a b) c =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hp) (truncPolyMul p hp a c) (truncPolyMul p hp b c) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  apply funext; intro k
  dsimp only [truncPolyMul, vecAdd]
  rw [← finSum_add]
  apply finSum_congr hpos; intro r
  by_cases hrk : r.val ≤ k.val
  · simp only [hrk, ↓reduceIte, finMul_add_left]
  · simp only [hrk, ↓reduceIte, finZero_add]

private theorem truncPolyMul_add_right (p : Nat) (hp : 1 < p) (a b c : Vec p p) :
    truncPolyMul p hp a (vecAdd (Nat.lt_trans Nat.zero_lt_one hp) b c) =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hp) (truncPolyMul p hp a b) (truncPolyMul p hp a c) := by
  rw [truncPolyMul_comm, truncPolyMul_add_left, truncPolyMul_comm p hp b a, truncPolyMul_comm p hp c a]

private theorem truncPolyDeriv_add (p : Nat) (hp : 1 < p) (a b : Vec p p) :
    truncPolyDeriv p hp (vecAdd (Nat.lt_trans Nat.zero_lt_one hp) a b) =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hp) (truncPolyDeriv p hp a) (truncPolyDeriv p hp b) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  apply funext; intro k
  dsimp only [truncPolyDeriv, vecAdd]
  by_cases hk : k.val + 1 < p
  · simp only [hk, ↓reduceDIte, finMul_add_right]
  · simp only [hk, ↓reduceDIte, finZero_add]

private theorem truncPolyDeriv_leibniz (p : Nat) (hp : 1 < p) (a b : Vec p p) :
    truncPolyDeriv p hp (truncPolyMul p hp a b) =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hp)
      (truncPolyMul p hp (truncPolyDeriv p hp a) b)
      (truncPolyMul p hp a (truncPolyDeriv p hp b)) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  apply funext; intro k
  dsimp only [truncPolyDeriv, vecAdd]
  by_cases hk : k.val + 1 < p
  · rw [dif_pos hk]
    dsimp only [truncPolyMul]
    rw [finSum_mul_left]
    -- Reduce all three sums to `finSumAux (k.val + 2)` or `finSumAux (k.val + 1)`
    -- Actually, we can prove:
    -- `sum_{r=0}^{k+1} (k+1) * a_r * b_{k+1-r}`
    -- `= sum_{r=0}^{k+1} r * a_r * b_{k+1-r} + sum_{r=0}^{k+1} (k+1-r) * a_r * b_{k+1-r}`
    -- The first sum has `r=0` term `0`, so shifting `r = s+1` (`s = 0..k`) gives `truncPolyMul (d a) b` at `k`.
    -- The second sum has `r=k+1` term `0`, so `r = 0..k` gives `truncPolyMul a (d b)` at `k`.
    have hsplit_term : ∀ r : Fin p,
        finMul hpos ⟨k.val + 1, hk⟩
          (if r.val ≤ k.val + 1 then
            finMul hpos (a r) (b ⟨k.val + 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩)
          else finZero hpos) =
        finAdd hpos
          (if r.val ≤ k.val + 1 then
            finMul hpos (finMul hpos r (a r))
              (b ⟨k.val + 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩)
          else finZero hpos)
          (if r.val ≤ k.val + 1 then
            finMul hpos (a r)
              (finMul hpos ⟨k.val + 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩
                (b ⟨k.val + 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩))
          else finZero hpos) := by
      intro r
      by_cases hr : r.val ≤ k.val + 1
      · simp only [hr, ↓reduceIte]
        apply Fin.ext
        dsimp only [finMul, finAdd]
        rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.add_mod,
            Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        let bval := (b ⟨k.val + 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩).val
        have h1 : (k.val + 1) * ((a r).val * bval) =
            r.val * (a r).val * bval +
            (a r).val * ((k.val + 1 - r.val) * bval) := by
          have hkr : k.val + 1 = r.val + (k.val + 1 - r.val) := (Nat.add_sub_of_le hr).symm
          calc (k.val + 1) * ((a r).val * bval)
              = (r.val + (k.val + 1 - r.val)) * ((a r).val * bval) := congrArg (· * ((a r).val * bval)) hkr
            _ = r.val * ((a r).val * bval) + (k.val + 1 - r.val) * ((a r).val * bval) := Nat.add_mul _ _ _
            _ = r.val * (a r).val * bval + (a r).val * ((k.val + 1 - r.val) * bval) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (k.val + 1 - r.val)]
        exact congrArg (· % p) h1
      · simp only [hr, ↓reduceIte, finMul_zero_right, finZero_add]
    rw [finSum_congr hpos _ _ hsplit_term, finSum_add]
    congr 1
    · -- First sum: shift `r = s + 1`
      dsimp only [finSum]
      rw [finSumAux_eq_of_zero_above hpos (k.val + 2) p p (Nat.succ_le_of_lt hk) (Nat.le_refl p) _
            (fun r hr _ => by rw [if_neg (by omega)])]
      rw [finSumAux_eq_of_zero_above hpos (k.val + 1) p p k.isLt (Nat.le_refl p) _
            (fun s hs _ => by rw [if_neg (by omega)])]
      have hshift1 : ∀ (t : Nat) (ht : t + 1 < p) (f : Fin p → Fin p),
          f ⟨0, hpos⟩ = finZero hpos →
          finSumAux hpos (t + 2) p (Nat.succ_le_of_lt ht) f =
          finSumAux hpos (t + 1) p (Nat.lt_of_succ_lt ht)
            (fun s => if hs : s.val + 1 < p then f ⟨s.val + 1, hs⟩ else finZero hpos) := by
        intro t ht f hf0
        induction t with
        | zero =>
          dsimp only [finSumAux]
          rw [hf0, finZero_add, finZero_add, dif_pos ht, finZero_add]
        | succ t iht =>
          change finAdd hpos (finSumAux hpos (t + 2) p (Nat.succ_le_of_lt (Nat.lt_of_succ_lt ht)) f) (f ⟨t + 2, ht⟩) =
            finAdd hpos (finSumAux hpos (t + 1) p (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt ht)) _)
              (if hs : t + 1 + 1 < p then f ⟨t + 1 + 1, hs⟩ else finZero hpos)
          rw [iht (Nat.lt_of_succ_lt ht), dif_pos ht]
      rw [hshift1 k.val hk _ (by
        rw [if_pos (Nat.zero_le _)]
        exact Fin.ext (by dsimp only [finMul, finZero]; simp))]
      apply finSumAux_congr hpos; intro s hs
      have hsk : s.val ≤ k.val := by omega
      have hsp : s.val + 1 < p := by omega
      rw [dif_pos hsp, if_pos (Nat.succ_le_succ hsk), if_pos hsk, dif_pos hsp]
      have hsub : (⟨k.val + 1 - (s.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ : Fin p) =
          ⟨k.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ := Fin.ext (by dsimp only; omega)
      rw [hsub]
    · -- Second sum: `r = k + 1` term is `0`
      dsimp only [finSum]
      rw [finSumAux_eq_of_zero_above hpos (k.val + 2) p p (Nat.succ_le_of_lt hk) (Nat.le_refl p) _
            (fun r hr _ => by rw [if_neg (by omega)])]
      rw [finSumAux_eq_of_zero_above hpos (k.val + 1) p p k.isLt (Nat.le_refl p) _
            (fun r hr _ => by rw [if_neg (by omega)])]
      change finAdd hpos (finSumAux hpos (k.val + 1) p k.isLt _) (if k.val + 1 ≤ k.val + 1 then finMul hpos (a ⟨k.val + 1, hk⟩) (finMul hpos ⟨k.val + 1 - (k.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ (b ⟨k.val + 1 - (k.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩)) else finZero hpos) = _
      have hlast : (if k.val + 1 ≤ k.val + 1 then
          finMul hpos (a ⟨k.val + 1, hk⟩)
            (finMul hpos ⟨k.val + 1 - (k.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩
              (b ⟨k.val + 1 - (k.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩))
        else finZero hpos) = finZero hpos := by
        rw [if_pos (Nat.le_refl _)]
        exact Fin.ext (by dsimp only [finMul, finZero]; simp)
      rw [hlast, finAdd_zero]
      apply finSumAux_congr hpos; intro r hr
      have hrk : r.val ≤ k.val := by omega
      have hsub_lt : k.val - r.val + 1 < p := by omega
      rw [if_pos (Nat.le_succ_of_le hrk), if_pos hrk, dif_pos hsub_lt]
      have hidx : (⟨k.val + 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ : Fin p) =
          ⟨k.val - r.val + 1, hsub_lt⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
  · -- Case `k.val + 1 = p`: LHS is `0`; RHS is `sum_{r=1}^{p-1} (r + (p - r)) a_r b_{p - r} = 0 mod p`!
    have hkp : k.val + 1 = p := by omega
    rw [dif_neg hk]
    dsimp only [truncPolyMul]
    -- Rewrite first sum by shifting `s + 1 = r` (with `r = 0` term 0):
    have hsum1 : finSum hpos (fun s : Fin p =>
        if s.val ≤ k.val then
          finMul hpos (if hs : s.val + 1 < p then finMul hpos ⟨s.val + 1, hs⟩ (a ⟨s.val + 1, hs⟩) else finZero hpos)
            (b ⟨k.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
        else finZero hpos) =
        finSum hpos (fun r : Fin p =>
          if hr : 0 < r.val then
            finMul hpos (finMul hpos r (a r)) (b ⟨p - r.val, by omega⟩)
          else finZero hpos) := by
      dsimp only [finSum]
      have hshift_p : ∀ (t : Nat) (ht : t + 1 ≤ p) (f : Fin p → Fin p),
          f ⟨0, hpos⟩ = finZero hpos →
          finSumAux hpos (t + 1) p ht f =
          finSumAux hpos t p (Nat.le_of_succ_le ht)
            (fun s => if hs : s.val + 1 < p then f ⟨s.val + 1, hs⟩ else finZero hpos) := by
        intro t ht f hf0
        induction t with
        | zero => dsimp only [finSumAux]; rw [hf0, finZero_add]
        | succ t iht =>
          change finAdd hpos (finSumAux hpos (t + 1) p (Nat.le_of_succ_le ht) f) (f ⟨t + 1, ht⟩) =
            finAdd hpos (finSumAux hpos t p _ _) (if hs : t + 1 < p then f ⟨t + 1, hs⟩ else finZero hpos)
          rw [iht (Nat.le_of_succ_le ht), dif_pos (by omega : t + 1 < p)]
      have hkp_eq : k.val + 1 = p := hkp
      have htop : finSumAux hpos p p (Nat.le_refl p) (fun r : Fin p =>
          if hr : 0 < r.val then
            finMul hpos (finMul hpos r (a r)) (b ⟨p - r.val, by omega⟩)
          else finZero hpos) =
        finSumAux hpos k.val p (Nat.le_of_lt k.isLt) (fun s : Fin p =>
          if hs : s.val + 1 < p then
            finMul hpos (finMul hpos ⟨s.val + 1, hs⟩ (a ⟨s.val + 1, hs⟩)) (b ⟨p - (s.val + 1), by omega⟩)
          else finZero hpos) := by
        have h1 := hshift_p k.val (by omega) (fun r : Fin p =>
          if hr : 0 < r.val then
            finMul hpos (finMul hpos r (a r)) (b ⟨p - r.val, by omega⟩)
          else finZero hpos) (by rw [dif_neg (Nat.lt_irrefl 0)])
        have h2 : finSumAux hpos p p (Nat.le_refl p) (fun r : Fin p =>
            if hr : 0 < r.val then
              finMul hpos (finMul hpos r (a r)) (b ⟨p - r.val, by omega⟩)
            else finZero hpos) =
          finSumAux hpos (k.val + 1) p (by omega) (fun r : Fin p =>
            if hr : 0 < r.val then
              finMul hpos (finMul hpos r (a r)) (b ⟨p - r.val, by omega⟩)
            else finZero hpos) := by
          have hgen : ∀ (n1 n2 : Nat) (h1 : n1 ≤ p) (h2 : n2 ≤ p) (g : Fin p → Fin p),
              n1 = n2 → finSumAux hpos n1 p h1 g = finSumAux hpos n2 p h2 g := by
            intro n1 n2 h1 h2 g heq; subst heq; rfl
          exact hgen p (k.val + 1) _ _ _ hkp_eq.symm
        rw [h2, h1]
        apply finSumAux_congr hpos; intro s hs
        have hsp : s.val + 1 < p := by omega
        rw [dif_pos hsp, dif_pos hsp, dif_pos (Nat.zero_lt_succ s.val)]
      rw [htop]
      -- LHS has `s = k` term equal to `0` since `¬(k.val + 1 < p)`
      rw [finSumAux_eq_of_zero_above hpos k.val p p (Nat.le_of_lt k.isLt) (Nat.le_refl p) _
            (fun s hs _ => by
              have hsk : s.val = k.val := by omega
              rw [if_pos (by omega), dif_neg (by omega), finMul_zero_left])]
      apply finSumAux_congr hpos; intro s hs
      have hsp : s.val + 1 < p := by omega
      rw [if_pos (by omega), dif_pos hsp, dif_pos hsp]
      have hsub : (⟨k.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin p) =
          ⟨p - (s.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hsub]
    have hsum2 : finSum hpos (fun r : Fin p =>
        if r.val ≤ k.val then
          finMul hpos (a r)
            (if hr : k.val - r.val + 1 < p then
              finMul hpos ⟨k.val - r.val + 1, hr⟩ (b ⟨k.val - r.val + 1, hr⟩)
            else finZero hpos)
        else finZero hpos) =
        finSum hpos (fun r : Fin p =>
          if hr : 0 < r.val then
            finMul hpos (a r) (finMul hpos ⟨p - r.val, by omega⟩ (b ⟨p - r.val, by omega⟩))
          else finZero hpos) := by
      apply finSum_congr hpos; intro r
      have hrk : r.val ≤ k.val := by omega
      rw [if_pos hrk]
      by_cases hr0 : 0 < r.val
      · have hlt : k.val - r.val + 1 < p := by omega
        rw [dif_pos hlt, dif_pos hr0]
        have hsub : (⟨k.val - r.val + 1, hlt⟩ : Fin p) = ⟨p - r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub]
      · rw [dif_neg (by omega), dif_neg hr0, finMul_zero_right]
    rw [hsum1, hsum2, ← finSum_add]
    symm
    refine Eq.trans (b := finSum hpos (fun _ : Fin p => finZero hpos)) ?_ (finSum_zero hpos)
    apply finSum_congr hpos; intro r
    by_cases hr0 : 0 < r.val
    · rw [dif_pos hr0, dif_pos hr0]
      apply Fin.ext
      dsimp only [finAdd, finMul, finZero]
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hfact : r.val * (a r).val * (b ⟨p - r.val, by omega⟩).val +
          (a r).val * ((p - r.val) * (b ⟨p - r.val, by omega⟩).val) =
          p * ((a r).val * (b ⟨p - r.val, by omega⟩).val) := by
        have hrp : r.val + (p - r.val) = p := Nat.add_sub_of_le (Nat.le_of_lt r.isLt)
        calc r.val * (a r).val * (b ⟨p - r.val, by omega⟩).val +
            (a r).val * ((p - r.val) * (b ⟨p - r.val, by omega⟩).val)
            = r.val * ((a r).val * (b ⟨p - r.val, by omega⟩).val) +
              (p - r.val) * ((a r).val * (b ⟨p - r.val, by omega⟩).val) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (p - r.val)]
          _ = (r.val + (p - r.val)) * ((a r).val * (b ⟨p - r.val, by omega⟩).val) := (Nat.add_mul _ _ _).symm
          _ = p * ((a r).val * (b ⟨p - r.val, by omega⟩).val) := by rw [hrp]
      rw [hfact, Nat.mul_mod_right]
    · rw [dif_neg hr0, dif_neg hr0, finZero_add]

-- Construct `truncDeRhamDGAlg p hp : CommDGAlg`
private def vecAbGrp (p : Nat) (hp : 1 < p) : AbGrp (Vec p p) where
  zero := vecZero (Nat.lt_trans Nat.zero_lt_one hp)
  add := vecAdd (Nat.lt_trans Nat.zero_lt_one hp)
  neg := fun u i => finNeg (Nat.lt_trans Nat.zero_lt_one hp) (u i)
  add_assoc := vecAdd_assoc _
  zero_add := vecZero_add _
  add_comm := vecAdd_comm _
  add_neg_cancel := fun u => funext (fun i => finAdd_neg _ (u i))

private def unitAbGrp : AbGrp Unit where
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_neg_cancel := fun _ => rfl

private def truncDeRhamAb (p : Nat) (hp : 1 < p) : ∀ n, AbGrp (truncDeRhamDeg p n)
  | 0 => vecAbGrp p hp
  | 1 => vecAbGrp p hp
  | _ + 2 => unitAbGrp

private def truncDeRhamDGAlg (p : Nat) (hp : 1 < p) : CommDGAlg where
  deg := truncDeRhamDeg p
  ab := truncDeRhamAb p hp
  one := stdBasisVec p hp ⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩
  mul := fun {i j} =>
    match i, j with
    | 0, 0 => truncPolyMul p hp
    | 0, 1 => truncPolyMul p hp
    | 1, 0 => truncPolyMul p hp
    | _, _ => fun _ _ => (truncDeRhamAb p hp _).zero
  mul_add_left := fun {i j} a b c => by
    have hunit : ∀ {n : Nat}, 2 ≤ n → ∀ x y : truncDeRhamDeg p n, x = y := fun {n} hn x y => by
      cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => rfl
    cases i with
    | zero =>
      cases j with
      | zero => exact truncPolyMul_add_left p hp a b c
      | succ j1 =>
        cases j1 with
        | zero => exact truncPolyMul_add_left p hp a b c
        | succ _ => exact hunit (by omega) _ _
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => exact truncPolyMul_add_left p hp a b c
        | succ _ => exact hunit (by omega) _ _
      | succ _ => exact hunit (by omega) _ _
  mul_add_right := fun {i j} a b c => by
    have hunit : ∀ {n : Nat}, 2 ≤ n → ∀ x y : truncDeRhamDeg p n, x = y := fun {n} hn x y => by
      cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => rfl
    cases i with
    | zero =>
      cases j with
      | zero => exact truncPolyMul_add_right p hp a b c
      | succ j1 =>
        cases j1 with
        | zero => exact truncPolyMul_add_right p hp a b c
        | succ _ => exact hunit (by omega) _ _
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => exact truncPolyMul_add_right p hp a b c
        | succ _ => exact hunit (by omega) _ _
      | succ _ => exact hunit (by omega) _ _
  one_mul := fun {j} b => by
    cases j with
    | zero => exact truncPolyMul_one_left p hp b
    | succ j1 =>
      cases j1 with
      | zero => exact truncPolyMul_one_left p hp b
      | succ _ => rfl
  mul_assoc := fun {i j k} a b c => by
    have hunit : ∀ {n : Nat}, 2 ≤ n → ∀ x y : truncDeRhamDeg p n, x = y := fun {n} hn x y => by
      cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => rfl
    cases i with
    | zero =>
      cases j with
      | zero =>
        cases k with
        | zero => exact truncPolyMul_assoc p hp a b c
        | succ k1 =>
          cases k1 with
          | zero => exact truncPolyMul_assoc p hp a b c
          | succ _ => exact hunit (by omega) _ _
      | succ j1 =>
        cases j1 with
        | zero =>
          cases k with
          | zero => exact truncPolyMul_assoc p hp a b c
          | succ _ => exact hunit (by omega) _ _
        | succ _ => exact hunit (by omega) _ _
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero =>
          cases k with
          | zero => exact truncPolyMul_assoc p hp a b c
          | succ _ => exact hunit (by omega) _ _
        | succ _ => exact hunit (by omega) _ _
      | succ _ => exact hunit (by omega) _ _
  mul_comm := fun {i j} a b => by
    have hunit : ∀ {n : Nat}, 2 ≤ n → ∀ x y : truncDeRhamDeg p n, x = y := fun {n} hn x y => by
      cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => rfl
    cases i with
    | zero =>
      cases j with
      | zero => exact truncPolyMul_comm p hp a b
      | succ j1 =>
        cases j1 with
        | zero => exact truncPolyMul_comm p hp a b
        | succ _ => exact hunit (by omega) _ _
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => exact truncPolyMul_comm p hp a b
        | succ _ => exact hunit (by omega) _ _
      | succ _ => exact hunit (by omega) _ _
  d := fun n =>
    match n with
    | 0 => truncPolyDeriv p hp
    | _ + 1 => fun _ => ()
  d_add := fun n a b => by
    cases n with
    | zero => exact truncPolyDeriv_add p hp a b
    | succ _ => rfl
  d_sq := fun _ _ => rfl
  leibniz := fun {i j} a b => by
    have hunit : ∀ {n : Nat}, 2 ≤ n → ∀ x y : truncDeRhamDeg p n, x = y := fun {n} hn x y => by
      cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => rfl
    cases i with
    | zero =>
      cases j with
      | zero => exact truncPolyDeriv_leibniz p hp a b
      | succ _ => exact hunit (by omega) _ _
    | succ _ => exact hunit (by omega) _ _

-- Helper lemmas for `AbGrp`, `CommDGAlg`, `dgPow0`, and `abGrpNsmul`

private theorem abGrp_add_zero {A : Type} (G : AbGrp A) (a : A) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem abGrp_add_right_cancel {A : Type} (G : AbGrp A) {a b c : A}
    (h : G.add a c = G.add b c) : a = b := by
  have h1 := congrArg (fun u => G.add u (G.neg c)) h
  rw [G.add_assoc, G.add_assoc, G.add_neg_cancel, abGrp_add_zero, abGrp_add_zero] at h1
  exact h1

private theorem abGrp_hom_zero {A B : Type} (GA : AbGrp A) (GB : AbGrp B) (f : A → B)
    (hf : ∀ x y, f (GA.add x y) = GB.add (f x) (f y)) : f GA.zero = GB.zero := by
  have h := hf GA.zero GA.zero
  rw [GA.zero_add] at h
  have h1 : GB.add GB.zero (f GA.zero) = GB.add (f GA.zero) (f GA.zero) := by
    rw [GB.zero_add]; exact h
  exact (abGrp_add_right_cancel GB h1).symm

private theorem abGrp_hom_neg {A B : Type} (GA : AbGrp A) (GB : AbGrp B) (f : A → B)
    (hf : ∀ x y, f (GA.add x y) = GB.add (f x) (f y)) (x : A) : f (GA.neg x) = GB.neg (f x) := by
  apply abGrp_add_right_cancel GB (c := f x)
  rw [← hf, GA.add_comm, GA.add_neg_cancel, abGrp_hom_zero GA GB f hf,
      GB.add_comm, GB.add_neg_cancel]

private theorem abGrp_hom_nsmul {A B : Type} (GA : AbGrp A) (GB : AbGrp B) (f : A → B)
    (hf : ∀ x y, f (GA.add x y) = GB.add (f x) (f y)) :
    ∀ (k : Nat) (x : A), f (abGrpNsmul GA k x) = abGrpNsmul GB k (f x)
  | 0, _ => abGrp_hom_zero GA GB f hf
  | k + 1, x => by
    dsimp only [abGrpNsmul]
    rw [hf, abGrp_hom_nsmul GA GB f hf k x]

private theorem abGrpNsmul_add {A : Type} (G : AbGrp A) :
    ∀ (k : Nat) (x y : A), abGrpNsmul G k (G.add x y) = G.add (abGrpNsmul G k x) (abGrpNsmul G k y)
  | 0, _, _ => (G.zero_add G.zero).symm
  | k + 1, x, y => by
    dsimp only [abGrpNsmul]
    rw [abGrpNsmul_add G k x y, G.add_assoc, ← G.add_assoc (abGrpNsmul G k y) x,
        G.add_comm (abGrpNsmul G k y) x, G.add_assoc x, ← G.add_assoc]

private theorem abGrpNsmul_neg {A : Type} (G : AbGrp A) (k : Nat) (x : A) :
    abGrpNsmul G k (G.neg x) = G.neg (abGrpNsmul G k x) :=
  abGrp_hom_neg G G (abGrpNsmul G k) (abGrpNsmul_add G k) x

private def dgPow0 (B : CommDGAlg) (x : B.deg 0) : Nat → B.deg 0
  | 0 => B.one
  | k + 1 => B.mul (i := 0) (j := 0) (dgPow0 B x k) x

private theorem dgHom_pow0 {A B : CommDGAlg} (f : CommDGAlgHom A B) (x : A.deg 0) :
    ∀ k : Nat, f.map 0 (dgPow0 A x k) = dgPow0 B (f.map 0 x) k
  | 0 => f.map_one
  | k + 1 => by
    dsimp only [dgPow0]
    rw [f.map_mul (i := 0) (j := 0), dgHom_pow0 f x k]

private theorem commDGAlg_d_pow0 (B : CommDGAlg) (x : B.deg 0) :
    ∀ k : Nat,
      B.d 0 (dgPow0 B x (k + 1)) =
      abGrpNsmul (B.ab 1) (k + 1) (B.mul (i := 0) (j := 1) (dgPow0 B x k) (B.d 0 x))
  | 0 => by
    dsimp only [dgPow0, abGrpNsmul]
    rw [(B.ab 1).zero_add, B.one_mul, B.one_mul]
  | k + 1 => by
    change B.d 0 (B.mul (i := 0) (j := 0) (dgPow0 B x (k + 1)) x) =
      abGrpNsmul (B.ab 1) (k + 2) (B.mul (i := 0) (j := 1) (dgPow0 B x (k + 1)) (B.d 0 x))
    have hleib := B.leibniz (i := 0) (j := 0) (dgPow0 B x (k + 1)) x
    -- `d(x^(k+1) * x) = d(x^(k+1)) * x + x^(k+1) * dx`
    have hsign : abGrpSign (B.ab 1) 0 (B.mul (i := 0) (j := 1) (dgPow0 B x (k + 1)) (B.d 0 x)) =
        B.mul (i := 0) (j := 1) (dgPow0 B x (k + 1)) (B.d 0 x) := rfl
    rw [hsign] at hleib

    rw [hleib, commDGAlg_d_pow0 B x k]
    rw [abGrp_hom_nsmul (B.ab 1) (B.ab 1) (fun y => B.mul (i := 1) (j := 0) y x)
          (fun y1 y2 => B.mul_add_left y1 y2 x)]
    -- Show `B.mul (B.mul (dgPow0 B x k) (B.d 0 x)) x = B.mul (B.mul (dgPow0 B x k) x) (B.d 0 x)`
    have hswap : B.mul (i := 1) (j := 0) (B.mul (i := 0) (j := 1) (dgPow0 B x k) (B.d 0 x)) x =
        B.mul (i := 0) (j := 1) (B.mul (i := 0) (j := 0) (dgPow0 B x k) x) (B.d 0 x) := by
      have ha1 := B.mul_assoc (i := 0) (j := 1) (k := 0) (dgPow0 B x k) (B.d 0 x) x
      have hc := B.mul_comm (i := 1) (j := 0) (B.d 0 x) x
      have ha2 := B.mul_assoc (i := 0) (j := 0) (k := 1) (dgPow0 B x k) x (B.d 0 x)
      -- Both `Nat.add_assoc 0 1 0` and `Nat.add_assoc 0 0 1` and `Nat.add_comm 0 1` are `rfl`!
      have hhc : B.mul (i := 1) (j := 0) (B.d 0 x) x = B.mul (i := 0) (j := 1) x (B.d 0 x) := by
        dsimp only [abGrpSign] at hc; rw [if_pos rfl] at hc; exact hc
      calc B.mul (i := 1) (j := 0) (B.mul (i := 0) (j := 1) (dgPow0 B x k) (B.d 0 x)) x
          = B.mul (i := 0) (j := 1) (dgPow0 B x k) (B.mul (i := 1) (j := 0) (B.d 0 x) x) := ha1
        _ = B.mul (i := 0) (j := 1) (dgPow0 B x k) (B.mul (i := 0) (j := 1) x (B.d 0 x)) := by rw [hhc]
        _ = B.mul (i := 0) (j := 1) (B.mul (i := 0) (j := 0) (dgPow0 B x k) x) (B.d 0 x) := ha2.symm
    rw [hswap]
    rfl

private theorem truncDeRham_pow_x (p : Nat) (hp : 1 < p) :
    ∀ k : Nat, (hk : k < p) →
      dgPow0 (truncDeRhamDGAlg p hp) (stdBasisVec p hp ⟨1, hp⟩) k =
      stdBasisVec p hp ⟨k, hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [dgPow0]
    rw [truncDeRham_pow_x p hp k (Nat.lt_of_succ_lt hk)]
    change truncPolyMul p hp (stdBasisVec p hp ⟨k, Nat.lt_of_succ_lt hk⟩) (stdBasisVec p hp ⟨1, hp⟩) =
      stdBasisVec p hp ⟨k + 1, hk⟩
    let hpos := Nat.lt_trans Nat.zero_lt_one hp
    apply funext; intro i
    dsimp only [truncPolyMul]
    rw [finSum_single hpos ⟨k, Nat.lt_of_succ_lt hk⟩]
    · by_cases hki : k ≤ i.val
      · rw [if_pos hki]
        dsimp only [stdBasisVec]
        rw [if_pos rfl]
        by_cases heq : i = ⟨k + 1, hk⟩
        · subst heq
          have hsub : (⟨k + 1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ : Fin p) = ⟨1, hp⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsub, if_pos rfl, if_pos rfl]
          exact Fin.ext (by dsimp only [finMul]; rw [Nat.one_mul, Nat.mod_eq_of_lt hp])
        · have hne : (⟨i.val - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin p) ≠ ⟨1, hp⟩ :=
            fun h' => heq (Fin.ext (by have hv : i.val - k = 1 := congrArg Fin.val h'; dsimp only; omega))
          rw [if_neg hne, if_neg heq, finMul_zero_right]
      · rw [if_neg hki]
        dsimp only [stdBasisVec]
        have hne : i ≠ ⟨k + 1, hk⟩ := fun heq => hki (by rw [heq]; exact Nat.le_succ k)
        rw [if_neg hne]
    · intro r hr
      by_cases hri : r.val ≤ i.val
      · rw [if_pos hri]; dsimp only [stdBasisVec]; rw [if_neg hr, finMul_zero_left]
      · rw [if_neg hri]

private theorem truncDeRham_pow_x_p (p : Nat) (hp : 1 < p) :
    dgPow0 (truncDeRhamDGAlg p hp) (stdBasisVec p hp ⟨1, hp⟩) p =
    vecZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hp)).symm
  rw [congrArg (dgPow0 (truncDeRhamDGAlg p hp) (stdBasisVec p hp ⟨1, hp⟩)) hp1]
  dsimp only [dgPow0]
  rw [truncDeRham_pow_x p hp (p - 1) (by omega)]
  change truncPolyMul p hp (stdBasisVec p hp ⟨p - 1, by omega⟩) (stdBasisVec p hp ⟨1, hp⟩) = vecZero hpos
  apply funext; intro i
  dsimp only [truncPolyMul]
  rw [finSum_single hpos ⟨p - 1, by omega⟩]
  · by_cases hi : p - 1 ≤ i.val
    · rw [if_pos hi]
      have hieq : i.val = p - 1 := by omega
      dsimp only [stdBasisVec]
      have hne : (⟨i.val - (p - 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin p) ≠ ⟨1, hp⟩ :=
        fun h' => by have hv : i.val - (p - 1) = 1 := congrArg Fin.val h'; omega
      rw [if_neg hne, finMul_zero_right]; rfl
    · rw [if_neg hi]; rfl
  · intro r hr
    by_cases hri : r.val ≤ i.val
    · rw [if_pos hri]; dsimp only [stdBasisVec]; rw [if_neg hr, finMul_zero_left]
    · rw [if_neg hri]

private theorem truncDeRham_dx_eq_one (p : Nat) (hp : 1 < p) :
    truncPolyDeriv p hp (stdBasisVec p hp ⟨1, hp⟩) =
    stdBasisVec p hp ⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩ := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  apply funext; intro k
  dsimp only [truncPolyDeriv, stdBasisVec]
  by_cases hk : k.val + 1 < p
  · rw [dif_pos hk]
    by_cases hk0 : k = ⟨0, hpos⟩
    · subst hk0
      have h1 : (⟨0 + 1, hk⟩ : Fin p) = ⟨1, hp⟩ := Fin.ext rfl
      rw [h1, if_pos rfl, if_pos rfl]
      exact Fin.ext (by dsimp only [finMul]; rw [Nat.one_mul, Nat.mod_eq_of_lt hp])
    · have hne : (⟨k.val + 1, hk⟩ : Fin p) ≠ ⟨1, hp⟩ :=
        fun h' => hk0 (Fin.ext (by have hv : k.val + 1 = 1 := congrArg Fin.val h'; dsimp only; omega))
      rw [if_neg hne, if_neg hk0, finMul_zero_right]
  · rw [dif_neg hk]
    have hne : k ≠ ⟨0, hpos⟩ := fun h' => hk (by rw [h']; exact hp)
    rw [if_neg hne]

private theorem truncDeRham_nsmul_p (p : Nat) (hp : 1 < p) (u : Vec p p) :
    abGrpNsmul (vecAbGrp p hp) p u = vecZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  have hval : ∀ (k : Nat) (i : Fin p), (abGrpNsmul (vecAbGrp p hp) k u i).val = (k * (u i).val) % p := by
    intro k
    induction k with
    | zero => intro i; dsimp only [abGrpNsmul, vecAbGrp, vecZero, finZero]; simp
    | succ k ih =>
      intro i
      change (finAdd hpos (abGrpNsmul (vecAbGrp p hp) k u i) (u i)).val = (k + 1) * (u i).val % p
      dsimp only [finAdd]
      rw [ih i, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
  apply funext; intro i; apply Fin.ext
  rw [hval p i, Nat.mul_mod_right]; rfl

private theorem truncDeRham_z_not_coboundary (p : Nat) (hp : 1 < p) :
    ¬ IsDGCoboundary (truncDeRhamDGAlg p hp) 0 (stdBasisVec p hp ⟨p - 1, by omega⟩) := by
  rintro ⟨a, ha⟩
  have hval := congrArg Fin.val (congrFun ha ⟨p - 1, by omega⟩)
  change (truncPolyDeriv p hp a ⟨p - 1, by omega⟩).val =
    (stdBasisVec p hp ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩).val at hval
  dsimp only [truncPolyDeriv, stdBasisVec, finZero] at hval
  rw [dif_neg (by omega), if_pos rfl] at hval
  dsimp only at hval
  omega

private theorem part3_truncDeRham_no_lift (p : Nat) (hp : 1 < p) :
    ∃ (A : CommDGAlg) (hdeg : A.deg = truncDeRhamDeg p),
      (∀ a b : Vec p p,
        Eq.mp (congrFun hdeg 0) (A.mul (i := 0) (j := 0) (Eq.mpr (congrFun hdeg 0) a) (Eq.mpr (congrFun hdeg 0) b)) =
          truncPolyMul p hp a b) ∧
      (∀ a : Vec p p,
        Eq.mp (congrFun hdeg 1) (A.d 0 (Eq.mpr (congrFun hdeg 0) a)) = truncPolyDeriv p hp a) ∧
      (∃ z : A.deg 1, IsDGCocycle A 1 z ∧ ¬ IsDGCoboundary A 0 z) ∧
      (∀ Atilde : CommDGAlg, (IsFlatW2DGLift p A Atilde → False)) ∧
      (∀ Atilde : CommDGAlg, (IsFlatChar0DGLift p A Atilde → False)) := by
  let A := truncDeRhamDGAlg p hp
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  let z : A.deg 1 := stdBasisVec p hp ⟨p - 1, by omega⟩
  have hz_not_cob : ¬ IsDGCoboundary A 0 z := truncDeRham_z_not_coboundary p hp
  -- Common core: given a surjective `proj : Atilde -> A` with `ker(proj) = p * Atilde`,
  -- we get `u : Atilde.deg 0` and `w : Atilde.deg 1` with `proj(w) = z` and `p * (d u - w) = 0`.
  have hcore : ∀ (Atilde : CommDGAlg) (proj : CommDGAlgHom Atilde A),
      (∀ n (a : A.deg n), ∃ x : Atilde.deg n, proj.map n x = a) →
      (∀ n (x : Atilde.deg n), proj.map n x = (A.ab n).zero → ∃ y : Atilde.deg n, x = abGrpNsmul (Atilde.ab n) p y) →
      ∃ (u : Atilde.deg 0) (w : Atilde.deg 1),
        proj.map 1 w = z ∧
        abGrpNsmul (Atilde.ab 1) p ((Atilde.ab 1).add (Atilde.d 0 u) ((Atilde.ab 1).neg w)) = (Atilde.ab 1).zero := by
    intro Atilde proj hsurj hker
    obtain ⟨xtilde, hxtilde⟩ := hsurj 0 (stdBasisVec p hp ⟨1, hp⟩)
    have hpow_proj : proj.map 0 (dgPow0 Atilde xtilde p) = (A.ab 0).zero := by
      rw [dgHom_pow0, hxtilde]
      exact truncDeRham_pow_x_p p hp
    obtain ⟨u, hu⟩ := hker 0 (dgPow0 Atilde xtilde p) hpow_proj
    let w : Atilde.deg 1 := Atilde.mul (i := 0) (j := 1) (dgPow0 Atilde xtilde (p - 1)) (Atilde.d 0 xtilde)
    refine ⟨u, w, ?_, ?_⟩
    · dsimp only [w]
      rw [proj.map_mul (i := 0) (j := 1), dgHom_pow0, proj.map_d, hxtilde,
          truncDeRham_pow_x p hp (p - 1) (by omega)]
      change truncPolyMul p hp (stdBasisVec p hp ⟨p - 1, by omega⟩) (truncPolyDeriv p hp (stdBasisVec p hp ⟨1, hp⟩)) = z
      rw [truncDeRham_dx_eq_one, truncPolyMul_comm, truncPolyMul_one_left]
    · have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hp)).symm
      have hd1 : Atilde.d 0 (dgPow0 Atilde xtilde p) = abGrpNsmul (Atilde.ab 1) p w := by
        rw [congrArg (fun n => Atilde.d 0 (dgPow0 Atilde xtilde n)) hp1,
            congrArg (fun n => abGrpNsmul (Atilde.ab 1) n w) hp1]
        exact commDGAlg_d_pow0 Atilde xtilde (p - 1)
      have hd2 : Atilde.d 0 (dgPow0 Atilde xtilde p) = abGrpNsmul (Atilde.ab 1) p (Atilde.d 0 u) := by
        rw [hu]
        exact abGrp_hom_nsmul (Atilde.ab 0) (Atilde.ab 1) (Atilde.d 0) (Atilde.d_add 0) p u
      rw [abGrpNsmul_add, abGrpNsmul_neg, ← hd2, hd1, (Atilde.ab 1).add_neg_cancel]
  refine ⟨A, rfl, fun _ _ => rfl, fun _ => rfl, ⟨z, rfl, hz_not_cob⟩, ?_, ?_⟩
  · intro Atilde lift
    obtain ⟨u, w, hw, hpmul⟩ := hcore Atilde lift.proj lift.proj_surj lift.proj_ker
    obtain ⟨y, hy⟩ := lift.flat_p 1 _ hpmul
    have hproj_diff : lift.proj.map 1 ((Atilde.ab 1).add (Atilde.d 0 u) ((Atilde.ab 1).neg w)) = (A.ab 1).zero := by
      rw [hy, abGrp_hom_nsmul (Atilde.ab 1) (A.ab 1) (lift.proj.map 1) (lift.proj.map_add 1)]
      exact truncDeRham_nsmul_p p hp (lift.proj.map 1 y)
    rw [lift.proj.map_add, lift.proj.map_d,
        abGrp_hom_neg (Atilde.ab 1) (A.ab 1) (lift.proj.map 1) (lift.proj.map_add 1), hw] at hproj_diff
    have hdu : A.d 0 (lift.proj.map 0 u) = z := by
      have h1 := congrArg (fun v => (A.ab 1).add v z) hproj_diff
      rw [(A.ab 1).add_assoc, (A.ab 1).add_comm ((A.ab 1).neg z) z, (A.ab 1).add_neg_cancel,
          abGrp_add_zero, (A.ab 1).zero_add] at h1
      exact h1
    exact hz_not_cob ⟨lift.proj.map 0 u, hdu⟩
  · intro Atilde lift
    obtain ⟨u, w, hw, hpmul⟩ := hcore Atilde lift.proj lift.proj_surj lift.proj_ker
    have hdiff0 := lift.p_torsion_free 1 _ hpmul
    have hdu_eq_w : Atilde.d 0 u = w := by
      have h1 := congrArg (fun v => (Atilde.ab 1).add v w) hdiff0
      rw [(Atilde.ab 1).add_assoc, (Atilde.ab 1).add_comm ((Atilde.ab 1).neg w) w,
          (Atilde.ab 1).add_neg_cancel, abGrp_add_zero, (Atilde.ab 1).zero_add] at h1
      exact h1
    have hdu : A.d 0 (lift.proj.map 0 u) = z := by
      rw [← lift.proj.map_d, hdu_eq_w, hw]
    exact hz_not_cob ⟨lift.proj.map 0 u, hdu⟩

-- ============================================================================
-- 5. Part 4: Characteristic-2 Odd-Degree Square Obstruction
-- ============================================================================

private theorem part4_char2_odd_sq
    (Btilde : CommDGAlg) (π : CommDGAlgHom Btilde oddSqDGAlg)
    (htf : ∀ c : Btilde.deg 2, IsDGCocycle Btilde 2 c →
      IsDGCoboundary Btilde 1 (abGrpNsmul (Btilde.ab 2) 2 c) →
      IsDGCoboundary Btilde 1 c) :
    ¬ (∃ x : Btilde.deg 1, IsDGCocycle Btilde 1 x ∧ π.map 1 x = ⟨1, by omega⟩) := by
  rintro ⟨x, hx_coc, hx_map⟩
  let c : Btilde.deg 2 := Btilde.mul (i := 1) (j := 1) x x
  -- 1. `c` is a degree-2 cocycle: `d(x * x) = d(x) * x - x * d(x) = 0`
  have hc_coc : IsDGCocycle Btilde 2 c := by
    dsimp only [IsDGCocycle, c]
    have hleib := Btilde.leibniz (i := 1) (j := 1) x x
    have hx0 : Btilde.d 1 x = (Btilde.ab 2).zero := hx_coc
    rw [hx0] at hleib
    have hmul0_l : Btilde.mul (i := 2) (j := 1) (Btilde.ab 2).zero x = (Btilde.ab 3).zero :=
      abGrp_hom_zero (Btilde.ab 2) (Btilde.ab 3) (fun u => Btilde.mul (i := 2) (j := 1) u x)
        (fun a b => Btilde.mul_add_left a b x)
    have hmul0_r : Btilde.mul (i := 1) (j := 2) x (Btilde.ab 2).zero = (Btilde.ab 3).zero :=
      abGrp_hom_zero (Btilde.ab 2) (Btilde.ab 3) (fun u => Btilde.mul (i := 1) (j := 2) x u)
        (fun a b => Btilde.mul_add_right x a b)
    have hneg0 : (Btilde.ab 3).neg (Btilde.ab 3).zero = (Btilde.ab 3).zero :=
      abGrp_add_right_cancel (Btilde.ab 3) (c := (Btilde.ab 3).zero)
        (by rw [(Btilde.ab 3).add_comm, (Btilde.ab 3).add_neg_cancel, (Btilde.ab 3).zero_add])
    have hsign0 : abGrpSign (Btilde.ab 3) 1 (Btilde.mul (i := 1) (j := 2) x (Btilde.ab 2).zero) =
        (Btilde.ab 3).zero := by
      rw [hmul0_r]
      dsimp only [abGrpSign]
      exact hneg0
    rw [hmul0_l, hsign0, (Btilde.ab 3).zero_add] at hleib
    exact hleib
  -- 2. By graded commutativity `c = -c`, so `2 * c = c + c = 0 = d(0)`, hence `2 * c` is a coboundary
  have h2c_zero : abGrpNsmul (Btilde.ab 2) 2 c = (Btilde.ab 2).zero := by
    have hcomm := Btilde.mul_comm (i := 1) (j := 1) x x
    have hc_neg : c = (Btilde.ab 2).neg c := by
      dsimp only [abGrpSign] at hcomm
      rw [if_neg (by decide)] at hcomm
      exact hcomm
    dsimp only [abGrpNsmul]
    rw [(Btilde.ab 2).zero_add]
    exact Eq.trans (congrArg (fun u => (Btilde.ab 2).add c u) hc_neg) ((Btilde.ab 2).add_neg_cancel c)
  have h2c_cob : IsDGCoboundary Btilde 1 (abGrpNsmul (Btilde.ab 2) 2 c) := by
    rw [h2c_zero]
    exact ⟨(Btilde.ab 1).zero, abGrp_hom_zero (Btilde.ab 1) (Btilde.ab 2) (Btilde.d 1) (Btilde.d_add 1)⟩
  -- 3. By 2-torsion-freeness of `H^2(Btilde)`, `c = d(y)` for some `y : Btilde.deg 1`
  obtain ⟨y, hy⟩ := htf c hc_coc h2c_cob
  -- 4. Map to `oddSqDGAlg`: `1 = pi(x) * pi(x) = pi(c) = pi(d y) = d(pi y) = 0` in `Fin 2`!
  have h1 : π.map 2 c = ⟨1, by omega⟩ := by
    dsimp only [c]
    rw [π.map_mul (i := 1) (j := 1), hx_map]
    rfl
  have h0 : π.map 2 c = ⟨0, by omega⟩ := by
    rw [← hy, π.map_d]
    rfl
  have hcontra := h1.symm.trans h0
  have hval : (1 : Nat) = 0 := congrArg Fin.val hcontra
  omega

end OMA.P_mo_196229

theorem OMA.solution : type_of% @OMA.S_mo_196229.main :=
  ⟨OMA.P_mo_196229.part1_hoch3_obstruction,
   OMA.P_mo_196229.part2_matrix_algebras,
   OMA.P_mo_196229.part3_truncDeRham_no_lift,
   OMA.P_mo_196229.part4_char2_odd_sq⟩
