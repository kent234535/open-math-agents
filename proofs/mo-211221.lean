import OMAStatements.S_mo_211221

open OMA.S_mo_211221

-- ============================================================================
-- Section 1: Constructive Field, Finite Sum, Vector, and Symplectic Algebra
-- ============================================================================

private theorem f_add_zero (F : FieldData) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add (F : FieldData) (a : F.Carrier) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem f_add_left_cancel (F : FieldData) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (fun x => F.add (F.neg a) x) h
  rw [← F.add_assoc, ← F.add_assoc, f_neg_add, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_neg_unique (F : FieldData) {a b : F.Carrier}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply f_add_left_cancel F (a := a)
  rw [h, F.add_neg]

private theorem f_neg_zero (F : FieldData) : F.neg F.zero = F.zero :=
  (f_neg_unique F (F.zero_add F.zero)).symm

private theorem f_neg_add_distrib (F : FieldData) (a b : F.Carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_neg_unique F
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
          rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
              F.add_assoc (F.neg a) b (F.neg b), ← F.add_assoc]
    _ = F.zero := by rw [F.add_neg, F.add_neg, F.zero_add]

private theorem f_mul_one (F : FieldData) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_add_mul (F : FieldData) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_zero (F : FieldData) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h := F.mul_add a F.zero F.zero
  rw [F.zero_add] at h
  have h2 : F.add (F.mul a F.zero) F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [f_add_zero]; exact h
  exact (f_add_left_cancel F h2).symm

private theorem f_zero_mul (F : FieldData) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg (F : FieldData) (a b : F.Carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_unique F
  rw [← F.mul_add, F.add_neg, f_mul_zero]

private theorem f_neg_mul (F : FieldData) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_inv_mul (F : FieldData) (a : F.Carrier) (ha : a ≠ F.zero) :
    F.mul (F.inv a ha) a = F.one := by
  rw [F.mul_comm, F.mul_inv]

private theorem f_sub_eq_zero (F : FieldData) {a b : F.Carrier}
    (h : F.add a (F.neg b) = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  rw [F.add_assoc, f_neg_add, f_add_zero, F.zero_add] at h1
  exact h1

private theorem finSum_congr (F : FieldData) : ∀ {n : Nat} {f g : Fin n → F.Carrier},
    (∀ i, f i = g i) → finSum F f = finSum F g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
      dsimp [finSum]
      rw [finSum_congr F (fun i => h i.castSucc), h _]

private theorem finSum_zero (F : FieldData) : ∀ {n : Nat} {f : Fin n → F.Carrier},
    (∀ i, f i = F.zero) → finSum F f = F.zero
  | 0, _, _ => rfl
  | _ + 1, _, h => by
      dsimp [finSum]
      rw [finSum_zero F (fun i => h i.castSucc), h _, F.zero_add]

private theorem finSum_add (F : FieldData) : ∀ {n : Nat} (f g : Fin n → F.Carrier),
    finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | _ + 1, f, g => by
      dsimp [finSum]
      rw [finSum_add F (fun i => f i.castSucc) (fun i => g i.castSucc)]
      rw [F.add_assoc, ← F.add_assoc (finSum F (fun i => g i.castSucc)),
          F.add_comm (finSum F (fun i => g i.castSucc)), F.add_assoc, ← F.add_assoc]

private theorem finSum_mul_left (F : FieldData) : ∀ {n : Nat} (c : F.Carrier) (f : Fin n → F.Carrier),
    finSum F (fun i => F.mul c (f i)) = F.mul c (finSum F f)
  | 0, c, _ => (f_mul_zero F c).symm
  | _ + 1, c, f => by
      dsimp [finSum]
      rw [finSum_mul_left F c (fun i => f i.castSucc), F.mul_add]

private theorem finSum_mul_right (F : FieldData) {n : Nat} (f : Fin n → F.Carrier) (c : F.Carrier) :
    finSum F (fun i => F.mul (f i) c) = F.mul (finSum F f) c := by
  rw [finSum_congr F (fun i => F.mul_comm (f i) c), finSum_mul_left, F.mul_comm]

private theorem finSum_neg (F : FieldData) : ∀ {n : Nat} (f : Fin n → F.Carrier),
    finSum F (fun i => F.neg (f i)) = F.neg (finSum F f)
  | 0, _ => (f_neg_zero F).symm
  | _ + 1, f => by
      dsimp [finSum]
      rw [finSum_neg F (fun i => f i.castSucc), f_neg_add_distrib]

private theorem finSum_comm (F : FieldData) : ∀ {m n : Nat} (f : Fin m → Fin n → F.Carrier),
    finSum F (fun i => finSum F (fun j => f i j)) = finSum F (fun j => finSum F (fun i => f i j))
  | 0, _, _ => by
      dsimp [finSum]
      symm
      exact finSum_zero F (fun _ => rfl)
  | _ + 1, _, f => by
      dsimp [finSum]
      rw [finSum_comm F (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_single (F : FieldData) : ∀ {n : Nat} (i : Fin n) (c : F.Carrier),
    finSum F (fun j : Fin n => if j = i then c else F.zero) = c
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, c => by
      dsimp [finSum]
      have hilt := i.isLt
      by_cases hi : i.val < n
      · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i := by
          intro h; have hv : n = i.val := congrArg Fin.val h; omega
        rw [if_neg hne, f_add_zero]
        have hcongr : ∀ j : Fin n,
            (if j.castSucc = i then c else F.zero) = (if j = ⟨i.val, hi⟩ then c else F.zero) := by
          intro j
          by_cases hj : j = ⟨i.val, hi⟩
          · have hj' : j.castSucc = i := Fin.ext (by simpa using congrArg Fin.val hj)
            rw [if_pos hj, if_pos hj']
          · have hj' : j.castSucc ≠ i := fun h => hj (Fin.ext (by simpa using congrArg Fin.val h))
            rw [if_neg hj, if_neg hj']
        rw [finSum_congr F hcongr]
        exact finSum_single F ⟨i.val, hi⟩ c
      · have hilt := i.isLt
        have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
        subst hieq
        rw [if_pos rfl]
        have hz : finSum F (fun j : Fin n => if j.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else F.zero) = F.zero := by
          apply finSum_zero F
          intro j
          have hne : j.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h; have hv : j.val = n := congrArg Fin.val h; exact Nat.ne_of_lt j.isLt hv
          rw [if_neg hne]
        rw [hz, F.zero_add]

private theorem finSum_single_symm (F : FieldData) {n : Nat} (i : Fin n) (c : F.Carrier) :
    finSum F (fun j : Fin n => if i = j then c else F.zero) = c := by
  have hc : ∀ j : Fin n, (if i = j then c else F.zero) = if j = i then c else F.zero := by
    intro j
    by_cases h : j = i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [finSum_congr F hc]
  exact finSum_single F i c

private def stdBasis (F : FieldData) {n : Nat} (i : Fin n) : Vec F n :=
  fun j => if j = i then F.one else F.zero

private theorem vecAdd_comm (F : FieldData) {n : Nat} (u v : Vec F n) :
    vecAdd F u v = vecAdd F v u := by
  funext i; exact F.add_comm _ _

private theorem vecAdd_assoc (F : FieldData) {n : Nat} (u v w : Vec F n) :
    vecAdd F (vecAdd F u v) w = vecAdd F u (vecAdd F v w) := by
  funext i; exact F.add_assoc _ _ _

private theorem vecZero_add (F : FieldData) {n : Nat} (u : Vec F n) :
    vecAdd F (vecZero F n) u = u := by
  funext i; exact F.zero_add _

private theorem vecAdd_zero (F : FieldData) {n : Nat} (u : Vec F n) :
    vecAdd F u (vecZero F n) = u := by
  funext i; exact f_add_zero F _

private theorem vecNeg_add (F : FieldData) {n : Nat} (u : Vec F n) :
    vecAdd F (vecSmul F (F.neg F.one) u) u = vecZero F n := by
  funext i
  show F.add (F.mul (F.neg F.one) (u i)) (u i) = F.zero
  rw [f_neg_mul, F.one_mul, f_neg_add]

private theorem vecAdd_neg (F : FieldData) {n : Nat} (u : Vec F n) :
    vecAdd F u (vecSmul F (F.neg F.one) u) = vecZero F n := by
  rw [vecAdd_comm, vecNeg_add]

private theorem vecSmul_zero (F : FieldData) {n : Nat} (c : F.Carrier) :
    vecSmul F c (vecZero F n) = vecZero F n := by
  funext i; exact f_mul_zero F c

private theorem vecZero_smul (F : FieldData) {n : Nat} (u : Vec F n) :
    vecSmul F F.zero u = vecZero F n := by
  funext i; exact f_zero_mul F (u i)

private theorem vec_sub_eq_zero (F : FieldData) {n : Nat} {u v : Vec F n}
    (h : vecAdd F u (vecSmul F (F.neg F.one) v) = vecZero F n) : u = v := by
  funext i
  have hi := congrFun h i
  show u i = v i
  dsimp [vecAdd, vecSmul, vecZero] at hi
  rw [f_neg_mul, F.one_mul] at hi
  exact f_sub_eq_zero F hi

private theorem vecDot_comm (F : FieldData) {n : Nat} (u v : Vec F n) :
    vecDot F u v = vecDot F v u :=
  finSum_congr F (fun i => F.mul_comm (u i) (v i))

private theorem vecDot_add_left (F : FieldData) {n : Nat} (u v w : Vec F n) :
    vecDot F (vecAdd F u v) w = F.add (vecDot F u w) (vecDot F v w) := by
  unfold vecDot
  rw [← finSum_add]
  exact finSum_congr F (fun i => f_add_mul F (u i) (v i) (w i))

private theorem vecDot_add_right (F : FieldData) {n : Nat} (u v w : Vec F n) :
    vecDot F u (vecAdd F v w) = F.add (vecDot F u v) (vecDot F u w) := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm F v u, vecDot_comm F w u]

private theorem vecDot_smul_left (F : FieldData) {n : Nat} (c : F.Carrier) (u v : Vec F n) :
    vecDot F (vecSmul F c u) v = F.mul c (vecDot F u v) := by
  unfold vecDot
  rw [← finSum_mul_left]
  exact finSum_congr F (fun i => F.mul_assoc c (u i) (v i))

private theorem vecDot_smul_right (F : FieldData) {n : Nat} (c : F.Carrier) (u v : Vec F n) :
    vecDot F u (vecSmul F c v) = F.mul c (vecDot F u v) := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

private theorem vecDot_stdBasis_right (F : FieldData) {n : Nat} (u : Vec F n) (i : Fin n) :
    vecDot F u (stdBasis F i) = u i := by
  unfold vecDot stdBasis
  have hc : ∀ j : Fin n, F.mul (u j) (if j = i then F.one else F.zero) = if j = i then u i else F.zero := by
    intro j
    by_cases h : j = i
    · subst h; rw [if_pos rfl, if_pos rfl, f_mul_one]
    · rw [if_neg h, if_neg h, f_mul_zero]
  rw [finSum_congr F hc]
  exact finSum_single F i (u i)

private theorem vec_eq_linComb_stdBasis (F : FieldData) {n : Nat} (v : Vec F n) :
    linComb F (stdBasis F) v = v := by
  funext j
  unfold linComb stdBasis
  have hc : ∀ i : Fin n, F.mul (v i) (if j = i then F.one else F.zero) = if j = i then v j else F.zero := by
    intro i
    by_cases h : j = i
    · subst h; rw [if_pos rfl, if_pos rfl, f_mul_one]
    · rw [if_neg h, if_neg h, f_mul_zero]
  rw [finSum_congr F hc]
  exact finSum_single_symm F j (v j)

private theorem linComb_zero (F : FieldData) {n k : Nat} (B : Fin k → Vec F n) :
    linComb F B (vecZero F k) = vecZero F n := by
  funext j
  exact finSum_zero F (fun i => f_zero_mul F (B i j))

private theorem linComb_add (F : FieldData) {n k : Nat} (B : Fin k → Vec F n) (c1 c2 : Vec F k) :
    linComb F B (vecAdd F c1 c2) = vecAdd F (linComb F B c1) (linComb F B c2) := by
  funext j
  unfold linComb vecAdd
  rw [← finSum_add]
  exact finSum_congr F (fun i => f_add_mul F (c1 i) (c2 i) (B i j))

private theorem linComb_smul (F : FieldData) {n k : Nat} (B : Fin k → Vec F n) (a : F.Carrier) (c : Vec F k) :
    linComb F B (vecSmul F a c) = vecSmul F a (linComb F B c) := by
  funext j
  unfold linComb vecSmul
  rw [← finSum_mul_left]
  exact finSum_congr F (fun i => F.mul_assoc a (c i) (B i j))

private theorem linComb_single (F : FieldData) {n k : Nat} (B : Fin k → Vec F n) (i : Fin k) :
    linComb F B (stdBasis F i) = B i := by
  funext j
  unfold linComb stdBasis
  have hc : ∀ r : Fin k, F.mul (if r = i then F.one else F.zero) (B r j) = if r = i then B i j else F.zero := by
    intro r
    by_cases h : r = i
    · subst h; rw [if_pos rfl, if_pos rfl, F.one_mul]
    · rw [if_neg h, if_neg h, f_zero_mul]
  rw [finSum_congr F hc]
  exact finSum_single F i (B i j)

private theorem linComb_mem (F : FieldData) {n : Nat} (W : Subspace F n) :
    ∀ {k : Nat} (B : Fin k → Vec F n) (_ : ∀ i, W.mem (B i)) (c : Vec F k),
      W.mem (linComb F B c)
  | 0, B, _, c => by
      have hz : linComb F B c = vecZero F n := by funext j; rfl
      rw [hz]; exact W.zero_mem
  | k + 1, B, hB, c => by
      have hsplit : linComb F B c =
          vecAdd F (linComb F (fun i : Fin k => B i.castSucc) (fun i => c i.castSucc))
            (vecSmul F (c ⟨k, Nat.lt_succ_self k⟩) (B ⟨k, Nat.lt_succ_self k⟩)) := by
        funext j; rfl
      rw [hsplit]
      exact W.add_mem _ _
        (linComb_mem F W (fun i => B i.castSucc) (fun i => hB i.castSucc) (fun i => c i.castSucc))
        (W.smul_mem _ _ (hB ⟨k, Nat.lt_succ_self k⟩))

private theorem linMap_zero (F : FieldData) {m n : Nat} (L : LinMap F m n) :
    L.fn (vecZero F m) = vecZero F n :=
  (kerSubspace F L).zero_mem

private theorem linMap_linComb (F : FieldData) {m n : Nat} (L : LinMap F m n) :
    ∀ {k : Nat} (B : Fin k → Vec F m) (c : Vec F k),
      L.fn (linComb F B c) = linComb F (fun i => L.fn (B i)) c
  | 0, B, c => by
      have hz1 : linComb F B c = vecZero F m := by funext j; rfl
      have hz2 : linComb F (fun i => L.fn (B i)) c = vecZero F n := by funext j; rfl
      rw [hz1, hz2, linMap_zero]
  | k + 1, B, c => by
      have hs1 : linComb F B c =
          vecAdd F (linComb F (fun i : Fin k => B i.castSucc) (fun i => c i.castSucc))
            (vecSmul F (c ⟨k, Nat.lt_succ_self k⟩) (B ⟨k, Nat.lt_succ_self k⟩)) := by
        funext j; rfl
      have hs2 : linComb F (fun i => L.fn (B i)) c =
          vecAdd F (linComb F (fun i : Fin k => L.fn (B i.castSucc)) (fun i => c i.castSucc))
            (vecSmul F (c ⟨k, Nat.lt_succ_self k⟩) (L.fn (B ⟨k, Nat.lt_succ_self k⟩))) := by
        funext j; rfl
      rw [hs1, L.map_add, L.map_smul, linMap_linComb F L (fun i => B i.castSucc), hs2]

private theorem omega_zero_left (F : FieldData) {n : Nat} (S : SymplecticSpace F n) (v : Vec F n) :
    S.omega (vecZero F n) v = F.zero := by
  have h := S.smul_left F.zero (vecZero F n) v
  rw [vecSmul_zero, f_zero_mul] at h
  exact h

private theorem omega_zero_right (F : FieldData) {n : Nat} (S : SymplecticSpace F n) (u : Vec F n) :
    S.omega u (vecZero F n) = F.zero := by
  rw [S.skew, omega_zero_left, f_neg_zero]

private theorem omega_linComb_left (F : FieldData) {n : Nat} (S : SymplecticSpace F n) :
    ∀ {k : Nat} (B : Fin k → Vec F n) (c : Vec F k) (v : Vec F n),
      S.omega (linComb F B c) v = finSum F (fun i => F.mul (c i) (S.omega (B i) v))
  | 0, B, c, v => by
      have hz : linComb F B c = vecZero F n := by funext j; rfl
      rw [hz, omega_zero_left]; rfl
  | k + 1, B, c, v => by
      have hs : linComb F B c =
          vecAdd F (linComb F (fun i : Fin k => B i.castSucc) (fun i => c i.castSucc))
            (vecSmul F (c ⟨k, Nat.lt_succ_self k⟩) (B ⟨k, Nat.lt_succ_self k⟩)) := by
        funext j; rfl
      rw [hs, S.add_left, S.smul_left, omega_linComb_left F S (fun i => B i.castSucc)]
      rfl

private theorem omega_linComb_right (F : FieldData) {n : Nat} (S : SymplecticSpace F n)
    {k : Nat} (u : Vec F n) (B : Fin k → Vec F n) (c : Vec F k) :
    S.omega u (linComb F B c) = finSum F (fun i => F.mul (c i) (S.omega u (B i))) := by
  rw [S.skew, omega_linComb_left, ← finSum_neg]
  exact finSum_congr F (fun i => by rw [← f_mul_neg, ← S.skew])

-- ============================================================================
-- Section 2: Constructive Linear Algebra (Steinitz, RREF, Symplectic Nullspace)
-- ============================================================================

private def IsLinIndep (F : FieldData) {n k : Nat} (B : Fin k → Vec F n) : Prop :=
  ∀ c : Vec F k, linComb F B c = vecZero F n → c = vecZero F k

private def InSpan (F : FieldData) {n k : Nat} (B : Fin k → Vec F n) (v : Vec F n) : Prop :=
  ∃ c : Vec F k, linComb F B c = v

private theorem find_nonzero_fin (F : FieldData) : ∀ {k : Nat} (f : Fin k → F.Carrier),
    (∀ i, f i = F.zero) ∨ ∃ i, f i ≠ F.zero
  | 0, _ => Or.inl (fun i => Fin.elim0 i)
  | k + 1, f => by
      let _ := F.decEq
      by_cases hlast : f ⟨k, Nat.lt_succ_self k⟩ = F.zero
      · rcases find_nonzero_fin F (fun i : Fin k => f i.castSucc) with hall | ⟨i, hi⟩
        · left
          intro j
          have hjlt := j.isLt
          by_cases hj : j.val < k
          · exact hall ⟨j.val, hj⟩
          · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq]; exact hlast
        · exact Or.inr ⟨i.castSucc, hi⟩
      · exact Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩

private def finSkip {k : Nat} (i0 : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.val < i0.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

private theorem finSkip_ne {k : Nat} (i0 : Fin (k + 1)) (j : Fin k) : finSkip i0 j ≠ i0 := by
  unfold finSkip
  by_cases h : j.val < i0.val
  · rw [if_pos h]; intro heq; have hv : j.val = i0.val := congrArg Fin.val heq; omega
  · rw [if_neg h]; intro heq; have hv : j.val + 1 = i0.val := congrArg Fin.val heq; omega

private theorem finSkip_inj {k : Nat} (i0 : Fin (k + 1)) {j1 j2 : Fin k}
    (h : finSkip i0 j1 = finSkip i0 j2) : j1 = j2 := by
  unfold finSkip at h
  by_cases h1 : j1.val < i0.val <;> by_cases h2 : j2.val < i0.val
  · rw [if_pos h1, if_pos h2] at h
    have hv := congrArg Fin.val h; exact Fin.ext hv
  · rw [if_pos h1, if_neg h2] at h
    have hv : j1.val = j2.val + 1 := congrArg Fin.val h; omega
  · rw [if_neg h1, if_pos h2] at h
    have hv : j1.val + 1 = j2.val := congrArg Fin.val h; omega
  · rw [if_neg h1, if_neg h2] at h
    have hv : j1.val + 1 = j2.val + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)

private theorem finSum_insert (F : FieldData) {k : Nat} (i0 : Fin (k + 1)) (f : Fin (k + 1) → F.Carrier) :
    finSum F f = F.add (f i0) (finSum F (fun j : Fin k => f (finSkip i0 j))) := by
  induction k with
  | zero =>
      have hilt := i0.isLt
      have hi0 : i0 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi0
      dsimp [finSum]
      rw [F.zero_add, f_add_zero]
  | succ k ih =>
      have hilt := i0.isLt
      by_cases hlt : i0.val < k + 1
      · let i0' : Fin (k + 1) := ⟨i0.val, hlt⟩
        have hstep := ih i0' (fun j => f j.castSucc)
        change F.add (finSum F (fun j : Fin (k + 1) => f j.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
          F.add (f i0) (F.add (finSum F (fun j : Fin k => f (finSkip i0 j.castSucc))) (f (finSkip i0 ⟨k, Nat.lt_succ_self k⟩)))
        rw [hstep, F.add_assoc]
        have hi0eq : i0'.castSucc = i0 := Fin.ext rfl
        rw [hi0eq]
        apply congrArg (F.add (f i0))
        have hlast : finSkip i0 ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
          unfold finSkip
          have hge : ¬ (k < i0.val) := by omega
          rw [if_neg hge]
        rw [hlast]
        apply congrArg (fun x => F.add x (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
        apply finSum_congr F
        intro j
        have hskip : (finSkip i0' j).castSucc = finSkip i0 j.castSucc := by
          unfold finSkip
          by_cases hj : j.val < i0.val
          · rw [if_pos hj]; rw [if_pos (show j.castSucc.val < i0.val from hj)]; rfl
          · rw [if_neg hj]; rw [if_neg (show ¬ (j.castSucc.val < i0.val) from hj)]; rfl
        rw [hskip]
      · have hi0 : i0 = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp; omega)
        subst hi0
        change F.add (finSum F (fun j : Fin (k + 1) => f j.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
          F.add (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) (finSum F (fun j : Fin (k + 1) => f (finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j)))
        rw [F.add_comm]
        apply congrArg (F.add (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
        apply finSum_congr F
        intro j
        have hskip : j.castSucc = finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j := by
          unfold finSkip
          rw [if_pos j.isLt]; rfl
        rw [hskip]

private theorem linIndep_le_span (F : FieldData) {n : Nat} :
    ∀ (m k : Nat) (C : Fin m → Vec F n) (B : Fin k → Vec F n),
      IsLinIndep F B →
      (∃ M : Fin k → Vec F m, ∀ i, linComb F C (M i) = B i) →
      k ≤ m
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, k + 1, C, B, hB, ⟨M, hM⟩ => by
      have h0 : B ⟨0, Nat.zero_lt_succ k⟩ = vecZero F n := by
        rw [← hM ⟨0, Nat.zero_lt_succ k⟩]; funext j; rfl
      have hlin : linComb F B (stdBasis F ⟨0, Nat.zero_lt_succ k⟩) = vecZero F n := by
        rw [linComb_single, h0]
      have hcz := hB _ hlin
      have h10 : F.one = F.zero := by
        have := congrFun hcz ⟨0, Nat.zero_lt_succ k⟩
        simpa [stdBasis, vecZero] using this
      exact absurd h10 F.one_ne_zero
  | m + 1, 0, _, _, _, _ => Nat.zero_le _
  | m + 1, k + 1, C, B, hB, ⟨M, hM⟩ => by
      let lastM : Fin (k + 1) → F.Carrier := fun i => M i ⟨m, Nat.lt_succ_self m⟩
      rcases find_nonzero_fin F lastM with hall | ⟨i0, hi0⟩
      · have hM' : ∀ i, linComb F (fun r : Fin m => C r.castSucc) (fun r => M i r.castSucc) = B i := by
          intro i
          rw [← hM i]
          funext j
          dsimp [linComb, finSum]
          have hlast : M i ⟨m, Nat.lt_succ_self m⟩ = F.zero := hall i
          rw [hlast, f_zero_mul, f_add_zero]
        have hle := linIndep_le_span F m (k + 1) (fun r => C r.castSucc) B hB ⟨fun i r => M i r.castSucc, hM'⟩
        exact Nat.le_succ_of_le hle
      · let a : F.Carrier := M i0 ⟨m, Nat.lt_succ_self m⟩
        let ainv : F.Carrier := F.inv a hi0
        let coeff (j : Fin k) : F.Carrier := F.neg (F.mul (M (finSkip i0 j) ⟨m, Nat.lt_succ_self m⟩) ainv)
        let B' : Fin k → Vec F n := fun j => vecAdd F (B (finSkip i0 j)) (vecSmul F (coeff j) (B i0))
        let M' : Fin k → Vec F m := fun j r =>
          F.add (M (finSkip i0 j) r.castSucc) (F.mul (coeff j) (M i0 r.castSucc))
        have hB'_indep : IsLinIndep F B' := by
          intro c hc
          let cFull : Vec F (k + 1) := fun idx =>
            if heq : idx = i0 then finSum F (fun j => F.mul (c j) (coeff j))
            else
              if hlt : idx.val < i0.val then c ⟨idx.val, by have := i0.isLt; omega⟩
              else c ⟨idx.val - 1, by
                have := idx.isLt
                have hne : idx.val ≠ i0.val := fun h => heq (Fin.ext h)
                omega⟩
          have hcFull_skip : ∀ j : Fin k, cFull (finSkip i0 j) = c j := by
            intro j
            dsimp only [cFull]
            rw [dif_neg (finSkip_ne i0 j)]
            have hskip_val : (finSkip i0 j).val = if j.val < i0.val then j.val else j.val + 1 := by
              unfold finSkip; by_cases hj : j.val < i0.val
              · rw [if_pos hj, if_pos hj]
              · rw [if_neg hj, if_neg hj]
            by_cases hj : j.val < i0.val
            · have hlt : (finSkip i0 j).val < i0.val := by rw [hskip_val, if_pos hj]; exact hj
              rw [dif_pos hlt]; congr 1; exact Fin.ext (by dsimp; rw [hskip_val, if_pos hj])
            · have hge : ¬ ((finSkip i0 j).val < i0.val) := by rw [hskip_val, if_neg hj]; omega
              rw [dif_neg hge]; congr 1; exact Fin.ext (by dsimp; rw [hskip_val, if_neg hj]; omega)
          have hlinFull : linComb F B cFull = vecZero F n := by
            funext p
            have hp := congrFun hc p
            dsimp [linComb] at hp ⊢
            rw [finSum_insert F i0]
            have hi0val : cFull i0 = finSum F (fun j => F.mul (c j) (coeff j)) := dif_pos rfl
            rw [hi0val, ← finSum_mul_right, F.add_comm]
            rw [finSum_congr F (fun j => by rw [hcFull_skip j])]
            rw [← finSum_add]
            have hcongr : ∀ j : Fin k,
                F.add (F.mul (c j) (B (finSkip i0 j) p)) (F.mul (F.mul (c j) (coeff j)) (B i0 p)) =
                F.mul (c j) (B' j p) := by
              intro j
              dsimp [B', vecAdd, vecSmul]
              rw [F.mul_add, F.mul_assoc]
            rw [finSum_congr F hcongr]
            exact hp
          have hcz := hB cFull hlinFull
          funext j
          have := congrFun hcz (finSkip i0 j)
          rw [hcFull_skip j] at this
          exact this
        have hM'_eq : ∀ j, linComb F (fun r : Fin m => C r.castSucc) (M' j) = B' j := by
          intro j
          funext p
          have h1 := congrFun (hM (finSkip i0 j)) p
          have h2 := congrFun (hM i0) p
          dsimp [B', vecAdd, vecSmul]
          rw [← h1, ← h2]
          dsimp [linComb, finSum, M']
          rw [F.mul_add, ← finSum_mul_left]
          rw [F.add_assoc, ← F.add_assoc (F.mul (M (finSkip i0 j) ⟨m, Nat.lt_succ_self m⟩) (C ⟨m, Nat.lt_succ_self m⟩ p))]
          rw [F.add_comm (F.mul (M (finSkip i0 j) ⟨m, Nat.lt_succ_self m⟩) (C ⟨m, Nat.lt_succ_self m⟩ p))]
          rw [F.add_assoc, ← F.add_assoc]
          have hkill : F.add (F.mul (M (finSkip i0 j) ⟨m, Nat.lt_succ_self m⟩) (C ⟨m, Nat.lt_succ_self m⟩ p))
              (F.mul (coeff j) (F.mul a (C ⟨m, Nat.lt_succ_self m⟩ p))) = F.zero := by
            dsimp only [coeff, ainv]
            rw [f_neg_mul, ← F.mul_assoc (F.mul (M (finSkip i0 j) ⟨m, Nat.lt_succ_self m⟩) (F.inv a hi0)) a,
                F.mul_assoc (M (finSkip i0 j) ⟨m, Nat.lt_succ_self m⟩) (F.inv a hi0) a,
                f_inv_mul, f_mul_one, F.add_neg]
          rw [hkill, f_add_zero, ← finSum_add]
          apply finSum_congr F
          intro r
          rw [f_add_mul, F.mul_assoc]
        have hle := linIndep_le_span F m k (fun r => C r.castSucc) B' hB'_indep ⟨M', hM'_eq⟩
        exact Nat.succ_le_succ hle

private theorem fin_choice {k : Nat} {α : Type} {P : Fin k → α → Prop}
    (h : ∀ i : Fin k, ∃ a : α, P i a) : ∃ f : Fin k → α, ∀ i, P i (f i) := by
  induction k with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
      rcases ih (fun i : Fin k => h i.castSucc) with ⟨f, hf⟩
      rcases h ⟨k, Nat.lt_succ_self k⟩ with ⟨a, ha⟩
      refine ⟨fun i => if hi : i.val < k then f ⟨i.val, hi⟩ else a, ?_⟩
      rintro ⟨iv, hilt⟩
      dsimp only
      by_cases hi : iv < k
      · rw [dif_pos hi]; exact hf ⟨iv, hi⟩
      · rw [dif_neg hi]
        have heq : (⟨iv, hilt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact ha

private theorem hasDim_unique (F : FieldData) {n k1 k2 : Nat} {W : Subspace F n}
    (h1 : HasDim F W k1) (h2 : HasDim F W k2) : k1 = k2 := by
  rcases h1 with ⟨B1, hB1m, hB1i, hB1s⟩
  rcases h2 with ⟨B2, hB2m, hB2i, hB2s⟩
  have h12 : k1 ≤ k2 := linIndep_le_span F k2 k1 B2 B1 hB1i (fin_choice (fun i => hB2s (B1 i) (hB1m i)))
  have h21 : k2 ≤ k1 := linIndep_le_span F k1 k2 B1 B2 hB2i (fin_choice (fun i => hB1s (B2 i) (hB2m i)))
  exact Nat.le_antisymm h12 h21

private structure RREF (F : FieldData) (n k : Nat) where
  R : Fin k → Vec F n
  piv : Fin k → Fin n
  entry : ∀ i j : Fin k, R i (piv j) = if i = j then F.one else F.zero

private theorem rref_piv_inj (F : FieldData) {n k : Nat} (E : RREF F n k) {i j : Fin k}
    (h : E.piv i = E.piv j) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have h1 := E.entry i i
    rw [if_pos rfl, h, E.entry i j, if_neg hij] at h1
    exact absurd h1.symm F.one_ne_zero

private theorem rref_linIndep (F : FieldData) {n k : Nat} (E : RREF F n k) : IsLinIndep F E.R := by
  intro c hc
  funext j
  have hj := congrFun hc (E.piv j)
  dsimp [linComb, vecZero] at hj
  have hcongr : ∀ i : Fin k, F.mul (c i) (E.R i (E.piv j)) = if i = j then c j else F.zero := by
    intro i
    rw [E.entry i j]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, f_mul_one]
    · rw [if_neg hij, if_neg hij, f_mul_zero]
  rw [finSum_congr F hcongr, finSum_single] at hj
  exact hj

private theorem rref_inSpan_iff (F : FieldData) {n k : Nat} (E : RREF F n k) (v : Vec F n) :
    InSpan F E.R v ↔ v = linComb F E.R (fun i => v (E.piv i)) := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc : ∀ j : Fin k, linComb F E.R c (E.piv j) = c j := by
      intro j
      dsimp [linComb]
      have hcongr : ∀ i : Fin k, F.mul (c i) (E.R i (E.piv j)) = if i = j then c j else F.zero := by
        intro i
        rw [E.entry i j]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl, f_mul_one]
        · rw [if_neg hij, if_neg hij, f_mul_zero]
      rw [finSum_congr F hcongr, finSum_single]
    congr 1; funext j; exact (hc j).symm
  · intro h; exact ⟨fun i => v (E.piv i), h.symm⟩

private theorem rref_add_vec (F : FieldData) {n k : Nat} (E : RREF F n k) (v : Vec F n)
    (hv : ¬ InSpan F E.R v) :
    ∃ E' : RREF F n (k + 1),
      (∀ w, InSpan F E'.R w ↔ ∃ a : F.Carrier, ∃ u, InSpan F E.R u ∧ w = vecAdd F u (vecSmul F a v)) := by
  let w0 : Vec F n := vecAdd F v (vecSmul F (F.neg F.one) (linComb F E.R (fun i => v (E.piv i))))
  have hw0_nz : ∃ p : Fin n, w0 p ≠ F.zero := by
    rcases find_nonzero_fin F w0 with hall | hex
    · exfalso
      apply hv
      refine ⟨fun i => v (E.piv i), (vec_sub_eq_zero F (funext hall)).symm⟩
    · exact hex
  rcases hw0_nz with ⟨p, hp⟩
  let uNew : Vec F n := vecSmul F (F.inv (w0 p) hp) w0
  have huNew_p : uNew p = F.one := by
    dsimp [uNew, vecSmul]; exact f_inv_mul F (w0 p) hp
  have huNew_piv : ∀ j : Fin k, uNew (E.piv j) = F.zero := by
    intro j
    have hw0_piv : w0 (E.piv j) = F.zero := by
      dsimp only [w0, vecAdd, vecSmul, linComb]
      have hlc : finSum F (fun i => F.mul (v (E.piv i)) (E.R i (E.piv j))) = v (E.piv j) := by
        have hcongr : ∀ i : Fin k, F.mul (v (E.piv i)) (E.R i (E.piv j)) = if i = j then v (E.piv j) else F.zero := by
          intro i; rw [E.entry i j]
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, if_pos rfl, f_mul_one]
          · rw [if_neg hij, if_neg hij, f_mul_zero]
        rw [finSum_congr F hcongr, finSum_single]
      rw [hlc, f_neg_mul, F.one_mul, F.add_neg]
    dsimp only [uNew, vecSmul]
    rw [hw0_piv, f_mul_zero]
  let R' : Fin (k + 1) → Vec F n := fun i =>
    if hi : i.val < k then
      vecAdd F (E.R ⟨i.val, hi⟩) (vecSmul F (F.neg (E.R ⟨i.val, hi⟩ p)) uNew)
    else uNew
  let piv' : Fin (k + 1) → Fin n := fun i =>
    if hi : i.val < k then E.piv ⟨i.val, hi⟩ else p
  have hentry : ∀ i j : Fin (k + 1), R' i (piv' j) = if i = j then F.one else F.zero := by
    intro i j
    have hilt := i.isLt; have hjlt := j.isLt
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · dsimp only [R', piv']; rw [dif_pos hi, dif_pos hj]
      dsimp [vecAdd, vecSmul]
      rw [huNew_piv ⟨j.val, hj⟩, f_mul_zero, f_add_zero, E.entry]
      by_cases hij : i = j
      · have hij' : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := Fin.ext (show i.val = j.val from congrArg Fin.val hij)
        rw [if_pos hij, if_pos hij']
      · have hij' : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := by
          intro h; have hv := congrArg Fin.val h; exact hij (Fin.ext hv)
        rw [if_neg hij, if_neg hij']
    · dsimp only [R', piv']; rw [dif_pos hi, dif_neg hj]
      have hij : i ≠ j := by intro h; have hv : i.val = j.val := congrArg Fin.val h; omega
      rw [if_neg hij]
      dsimp [vecAdd, vecSmul]
      rw [huNew_p, f_mul_one, F.add_neg]
    · dsimp only [R', piv']; rw [dif_neg hi, dif_pos hj]
      have hij : i ≠ j := by intro h; have hv : i.val = j.val := congrArg Fin.val h; omega
      rw [if_neg hij]
      exact huNew_piv ⟨j.val, hj⟩
    · dsimp only [R', piv']; rw [dif_neg hi, dif_neg hj]
      have hij : i = j := Fin.ext (by omega)
      rw [if_pos hij]
      exact huNew_p
  refine ⟨⟨R', piv', hentry⟩, ?_⟩
  intro w
  constructor
  · rintro ⟨c, rfl⟩
    let a : F.Carrier :=
      F.mul (F.add (c ⟨k, Nat.lt_succ_self k⟩)
        (finSum F (fun i : Fin k => F.mul (c i.castSucc) (F.neg (E.R i p))))) (F.inv (w0 p) hp)
    let u : Vec F n :=
      vecAdd F (linComb F E.R (fun i => c i.castSucc))
        (vecSmul F (F.neg a) (linComb F E.R (fun i => v (E.piv i))))
    refine ⟨a, u, ?_, ?_⟩
    · refine ⟨vecAdd F (fun i => c i.castSucc) (vecSmul F (F.neg a) (fun i => v (E.piv i))), ?_⟩
      rw [linComb_add, linComb_smul]
    · funext q
      dsimp [linComb, finSum, R', u, vecAdd, vecSmul]
      rw [dif_neg (Nat.lt_irrefl k)]
      have hcongr : ∀ i : Fin k,
          F.mul (c i.castSucc) ((if i.val < k then
            vecAdd F (E.R i) (vecSmul F (F.neg (E.R i p)) uNew) else uNew) q) =
          F.add (F.mul (c i.castSucc) (E.R i q))
            (F.mul (F.mul (c i.castSucc) (F.neg (E.R i p))) (uNew q)) := by
        intro i
        rw [if_pos i.isLt]
        dsimp [vecAdd, vecSmul]
        rw [F.mul_add, F.mul_assoc]
      rw [finSum_congr F hcongr, finSum_add, F.add_assoc, finSum_mul_right]
      have hcomb : F.add (F.mul (finSum F (fun i : Fin k => F.mul (c i.castSucc) (F.neg (E.R i p)))) (uNew q))
          (F.mul (c ⟨k, Nat.lt_succ_self k⟩) (uNew q)) = F.mul a (w0 q) := by
        rw [F.add_comm, ← f_add_mul]
        dsimp [a, uNew, vecSmul]
        rw [F.mul_assoc]
      rw [hcomb]
      dsimp [w0, vecAdd, vecSmul]
      rw [F.mul_add, F.add_comm (F.mul a (v q)), ← F.add_assoc]
      congr 1; congr 1
      rw [f_neg_mul, F.one_mul, f_mul_neg, f_neg_mul]; rfl
  · rintro ⟨a, u, ⟨cu, rfl⟩, rfl⟩
    let d : F.Carrier := F.mul a (w0 p)
    let c' : Vec F (k + 1) := fun i =>
      if hi : i.val < k then F.add (cu ⟨i.val, hi⟩) (F.mul a (v (E.piv ⟨i.val, hi⟩)))
      else F.add d (finSum F (fun r : Fin k => F.mul (F.add (cu r) (F.mul a (v (E.piv r)))) (E.R r p)))
    refine ⟨c', ?_⟩
    funext q
    dsimp [linComb, finSum, R', vecAdd, vecSmul]
    rw [dif_neg (Nat.lt_irrefl k)]
    have hcongr : ∀ i : Fin k,
        F.mul (c' i.castSucc) ((if i.val < k then
          vecAdd F (E.R i) (vecSmul F (F.neg (E.R i p)) uNew) else uNew) q) =
        F.add (F.mul (F.add (cu i) (F.mul a (v (E.piv i)))) (E.R i q))
          (F.mul (F.mul (F.add (cu i) (F.mul a (v (E.piv i)))) (F.neg (E.R i p))) (uNew q)) := by
      intro i
      rw [if_pos i.isLt]
      have hci : c' i.castSucc = F.add (cu i) (F.mul a (v (E.piv i))) := dif_pos i.isLt
      rw [hci]
      dsimp [vecAdd, vecSmul]
      rw [F.mul_add, F.mul_assoc]
    rw [finSum_congr F hcongr, finSum_add, F.add_assoc]
    have hclast : c' ⟨k, Nat.lt_succ_self k⟩ =
        F.add d (finSum F (fun r : Fin k => F.mul (F.add (cu r) (F.mul a (v (E.piv r)))) (E.R r p))) :=
      dif_neg (Nat.lt_irrefl k)
    rw [hclast, f_add_mul, F.add_comm (F.mul d (uNew q)),
        ← F.add_assoc (finSum F (fun i : Fin k => F.mul (F.mul (F.add (cu i) (F.mul a (v (E.piv i)))) (F.neg (E.R i p))) (uNew q)))]
    have hcancel : F.add (finSum F (fun r : Fin k => F.mul (F.mul (F.add (cu r) (F.mul a (v (E.piv r)))) (F.neg (E.R r p))) (uNew q)))
        (F.mul (finSum F (fun r : Fin k => F.mul (F.add (cu r) (F.mul a (v (E.piv r)))) (E.R r p))) (uNew q)) = F.zero := by
      rw [← finSum_mul_right, ← finSum_add]
      apply finSum_zero F
      intro r
      rw [f_mul_neg, f_neg_mul, f_neg_add]
    rw [hcancel, F.zero_add]
    have hdu : F.mul d (uNew q) = F.mul a (w0 q) := by
      dsimp [d, uNew, vecSmul]
      rw [← F.mul_assoc, F.mul_assoc a (w0 p) (F.inv (w0 p) hp), F.mul_inv, f_mul_one]
    rw [hdu]
    have hsplit : finSum F (fun i : Fin k => F.mul (F.add (cu i) (F.mul a (v (E.piv i)))) (E.R i q)) =
        F.add (finSum F (fun i : Fin k => F.mul (cu i) (E.R i q)))
          (F.mul a (finSum F (fun i : Fin k => F.mul (v (E.piv i)) (E.R i q)))) := by
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_congr F; intro i
      rw [f_add_mul, F.mul_assoc]
    rw [hsplit, F.add_assoc]
    congr 1
    dsimp [w0, vecAdd, vecSmul, linComb]
    rw [F.mul_add, f_neg_mul, F.one_mul, f_mul_neg, F.add_comm (F.mul a (v q)),
        ← F.add_assoc, F.add_neg, F.zero_add]

private theorem rref_of_family (F : FieldData) {n : Nat} :
    ∀ (m : Nat) (A : Fin m → Vec F n),
      ∃ (k : Nat) (E : RREF F n k), ∀ w, InSpan F E.R w ↔ InSpan F A w
  | 0, A => by
      refine ⟨0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
      intro w
      constructor <;> (rintro ⟨c, rfl⟩; exact ⟨fun i => Fin.elim0 i, by funext j; rfl⟩)
  | m + 1, A => by
      let _ := F.decEq
      rcases rref_of_family F m (fun i : Fin m => A i.castSucc) with ⟨k, E, hE⟩
      let v := A ⟨m, Nat.lt_succ_self m⟩
      by_cases hv : v = linComb F E.R (fun i => v (E.piv i))
      · refine ⟨k, E, ?_⟩
        intro w
        constructor
        · intro hw
          rcases (hE w).mp hw with ⟨c, rfl⟩
          refine ⟨fun i => if hi : i.val < m then c ⟨i.val, hi⟩ else F.zero, ?_⟩
          funext j
          dsimp [linComb, finSum]
          rw [dif_neg (Nat.lt_irrefl m), f_zero_mul, f_add_zero]
          exact finSum_congr F (fun i => by rw [if_pos i.isLt])
        · rintro ⟨c, rfl⟩
          have hs : linComb F A c =
              vecAdd F (linComb F (fun i : Fin m => A i.castSucc) (fun i => c i.castSucc))
                (vecSmul F (c ⟨m, Nat.lt_succ_self m⟩) v) := by
            funext j; rfl
          rw [hs]
          rcases (hE _).mpr ⟨fun i => c i.castSucc, rfl⟩ with ⟨c1, hc1⟩
          refine ⟨vecAdd F c1 (vecSmul F (c ⟨m, Nat.lt_succ_self m⟩) (fun i => v (E.piv i))), ?_⟩
          rw [linComb_add, linComb_smul, hc1, ← hv]
      · have hv_not : ¬ InSpan F E.R v := fun h => hv ((rref_inSpan_iff F E v).mp h)
        rcases rref_add_vec F E v hv_not with ⟨E', hE'⟩
        refine ⟨k + 1, E', ?_⟩
        intro w
        rw [hE' w]
        constructor
        · rintro ⟨a, u, hu, rfl⟩
          rcases (hE u).mp hu with ⟨c, rfl⟩
          refine ⟨fun i => if hi : i.val < m then c ⟨i.val, hi⟩ else a, ?_⟩
          funext j
          dsimp [linComb, finSum, vecAdd, vecSmul]
          rw [dif_neg (Nat.lt_irrefl m)]
          congr 1
          exact finSum_congr F (fun i => by rw [if_pos i.isLt])
        · rintro ⟨c, rfl⟩
          refine ⟨c ⟨m, Nat.lt_succ_self m⟩, linComb F (fun i : Fin m => A i.castSucc) (fun i => c i.castSucc),
            (hE _).mpr ⟨fun i => c i.castSucc, rfl⟩, ?_⟩
          funext j; rfl

private theorem rref_of_linIndep (F : FieldData) {n k : Nat} (B : Fin k → Vec F n)
    (hB : IsLinIndep F B) :
    ∃ E : RREF F n k, ∀ w, InSpan F E.R w ↔ InSpan F B w := by
  rcases rref_of_family F k B with ⟨k', E, hE⟩
  have hle1 : k' ≤ k := linIndep_le_span F k k' B E.R (rref_linIndep F E)
    (fin_choice (fun i => (hE (E.R i)).mp ⟨stdBasis F i, linComb_single F E.R i⟩))
  have hle2 : k ≤ k' := linIndep_le_span F k' k E.R B hB
    (fin_choice (fun i => (hE (B i)).mpr ⟨stdBasis F i, linComb_single F B i⟩))
  have heq : k' = k := Nat.le_antisymm hle1 hle2
  subst heq
  exact ⟨E, hE⟩

private theorem hasDim_le_ambient (F : FieldData) {n k : Nat} {W : Subspace F n}
    (hW : HasDim F W k) : k ≤ n := by
  rcases hW with ⟨B, _, hBi, _⟩
  exact linIndep_le_span F n k (stdBasis F) B hBi ⟨fun i => B i, fun i => vec_eq_linComb_stdBasis F (B i)⟩

private theorem fin_complement_enum :
    ∀ (n k : Nat) (piv : Fin k → Fin n),
      (∀ i j, piv i = piv j → i = j) →
      k ≤ n ∧
      ∃ free : Fin (n - k) → Fin n,
        (∀ r s, free r = free s → r = s) ∧
        (∀ i r, piv i ≠ free r) ∧
        (∀ p : Fin n, (∃ i, piv i = p) ∨ (∃ r, free r = p)) := by
  intro n
  induction n with
  | zero =>
      intro k piv _
      cases k with
      | zero =>
          exact ⟨Nat.le_refl 0, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
            fun i => Fin.elim0 i, fun p => Fin.elim0 p⟩
      | succ k => exact Fin.elim0 (piv ⟨0, Nat.zero_lt_succ k⟩)
  | succ n ih =>
      intro k piv hpiv
      let hit : (∃ i : Fin k, piv i = ⟨n, Nat.lt_succ_self n⟩) ∨ (∀ i : Fin k, piv i ≠ ⟨n, Nat.lt_succ_self n⟩) := by
        induction k with
        | zero => exact Or.inr (fun i => Fin.elim0 i)
        | succ k' ihk =>
            by_cases hlast : piv ⟨k', Nat.lt_succ_self k'⟩ = ⟨n, Nat.lt_succ_self n⟩
            · exact Or.inl ⟨⟨k', Nat.lt_succ_self k'⟩, hlast⟩
            · rcases ihk (fun i => piv i.castSucc) (fun i j h => by
                have hij : i.castSucc = j.castSucc := hpiv i.castSucc j.castSucc h
                have hv := congrArg Fin.val hij; exact Fin.ext hv) with ⟨i, hi⟩ | hno
              · exact Or.inl ⟨i.castSucc, hi⟩
              · right; intro j
                have hjlt := j.isLt
                by_cases hj : j.val < k'
                · exact hno ⟨j.val, hj⟩
                · have hjeq : j = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext (by dsimp; omega)
                  rw [hjeq]; exact hlast
      rcases hit with ⟨i0, hi0⟩ | hno
      · cases k with
        | zero => exact Fin.elim0 i0
        | succ k' =>
            let piv' : Fin k' → Fin n := fun j =>
              ⟨(piv (finSkip i0 j)).val, by
                have hne : piv (finSkip i0 j) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
                  intro h; exact finSkip_ne i0 j (hpiv _ _ (h.trans hi0.symm))
                have hlt := (piv (finSkip i0 j)).isLt
                have hval : (piv (finSkip i0 j)).val ≠ n := fun h => hne (Fin.ext h)
                omega⟩
            have hpiv' : ∀ j1 j2, piv' j1 = piv' j2 → j1 = j2 := fun j1 j2 h => by
              have hv := congrArg Fin.val h
              exact finSkip_inj i0 (hpiv _ _ (Fin.ext hv))
            rcases ih k' piv' hpiv' with ⟨hle, free', hfi, hdisj, hcov⟩
            refine ⟨Nat.succ_le_succ hle, fun r => (free' ⟨r.val, by have := r.isLt; omega⟩).castSucc, ?_, ?_, ?_⟩
            · intro r s h
              have hval := congrArg Fin.val h
              have hrs : (⟨r.val, by have := r.isLt; omega⟩ : Fin (n - k')) = ⟨s.val, by have := s.isLt; omega⟩ :=
                hfi _ _ (Fin.ext hval)
              have hv2 := congrArg Fin.val hrs
              exact Fin.ext hv2
            · intro i r h
              by_cases hii0 : i = i0
              · subst hii0; rw [hi0] at h
                have hv : n = (free' ⟨r.val, by have := r.isLt; omega⟩).val := congrArg Fin.val h
                exact Nat.ne_of_gt (free' ⟨r.val, by have := r.isLt; omega⟩).isLt hv
              · have hilt := i.isLt; have hi0lt := i0.isLt
                have hne_val : i.val ≠ i0.val := fun he => hii0 (Fin.ext he)
                have hex_j : ∃ j : Fin k', finSkip i0 j = i := by
                  by_cases hlt : i.val < i0.val
                  · refine ⟨⟨i.val, by omega⟩, ?_⟩
                    unfold finSkip; rw [if_pos hlt]
                  · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
                    unfold finSkip; rw [if_neg (by show ¬ (i.val - 1 < i0.val); omega)]
                    exact Fin.ext (by dsimp; omega)
                rcases hex_j with ⟨j, hj⟩
                have hp : piv' j = free' ⟨r.val, by have := r.isLt; omega⟩ := Fin.ext (by
                  dsimp [piv']; rw [hj]; exact congrArg Fin.val h)
                exact hdisj j ⟨r.val, by have := r.isLt; omega⟩ hp
            · intro p
              have hplt := p.isLt
              by_cases hp : p.val < n
              · rcases hcov ⟨p.val, hp⟩ with ⟨j, hj⟩ | ⟨r, hr⟩
                · have hv := congrArg Fin.val hj
                  exact Or.inl ⟨finSkip i0 j, Fin.ext hv⟩
                · have hv := congrArg Fin.val hr
                  exact Or.inr ⟨⟨r.val, by have := r.isLt; omega⟩, Fin.ext hv⟩
              · exact Or.inl ⟨i0, hi0.trans (Fin.ext (by dsimp; omega))⟩
      · let piv' : Fin k → Fin n := fun i =>
          ⟨(piv i).val, by
            have hlt := (piv i).isLt
            have hne : (piv i).val ≠ n := fun h => hno i (Fin.ext h)
            omega⟩
        have hpiv' : ∀ i j, piv' i = piv' j → i = j := fun i j h => by
          have hv := congrArg Fin.val h
          exact hpiv i j (Fin.ext hv)
        rcases ih k piv' hpiv' with ⟨hle, free', hfi, hdisj, hcov⟩
        let free : Fin (n + 1 - k) → Fin (n + 1) := fun r =>
          if hr : r.val < n - k then (free' ⟨r.val, hr⟩).castSucc else ⟨n, Nat.lt_succ_self n⟩
        refine ⟨Nat.le_succ_of_le hle, free, ?_, ?_, ?_⟩
        · intro r s h
          have hrlt := r.isLt; have hslt := s.isLt
          dsimp only [free] at h
          by_cases hr : r.val < n - k <;> by_cases hs : s.val < n - k
          · rw [dif_pos hr, dif_pos hs] at h
            have hval := congrArg Fin.val h
            have hrs : (⟨r.val, hr⟩ : Fin (n - k)) = ⟨s.val, hs⟩ := hfi _ _ (Fin.ext hval)
            have hv2 := congrArg Fin.val hrs
            exact Fin.ext hv2
          · rw [dif_pos hr, dif_neg hs] at h
            have hv : (free' ⟨r.val, hr⟩).val = n := congrArg Fin.val h
            exact absurd hv (Nat.ne_of_lt (free' ⟨r.val, hr⟩).isLt)
          · rw [dif_neg hr, dif_pos hs] at h
            have hv : n = (free' ⟨s.val, hs⟩).val := congrArg Fin.val h
            exact absurd hv (Nat.ne_of_gt (free' ⟨s.val, hs⟩).isLt)
          · exact Fin.ext (by omega)
        · intro i r h
          dsimp only [free] at h
          by_cases hr : r.val < n - k
          · rw [dif_pos hr] at h
            exact hdisj i ⟨r.val, hr⟩ (Fin.ext (show (piv i).val = (free' ⟨r.val, hr⟩).val from congrArg Fin.val h))
          · rw [dif_neg hr] at h
            exact hno i h
        · intro p
          have hplt := p.isLt
          by_cases hp : p.val < n
          · rcases hcov ⟨p.val, hp⟩ with ⟨i, hi⟩ | ⟨r, hr⟩
            · have hv := congrArg Fin.val hi
              exact Or.inl ⟨i, Fin.ext hv⟩
            · refine Or.inr ⟨⟨r.val, by have := r.isLt; omega⟩, ?_⟩
              dsimp only [free]; rw [dif_pos r.isLt]
              have hv := congrArg Fin.val hr
              exact Fin.ext hv
          · refine Or.inr ⟨⟨n - k, by omega⟩, ?_⟩
            dsimp only [free]; rw [dif_neg (Nat.lt_irrefl _)]; exact Fin.ext (by dsimp; omega)

private theorem finSum_partition (F : FieldData) {n k : Nat}
    (piv : Fin k → Fin n) (free : Fin (n - k) → Fin n)
    (hpiv : ∀ i j, piv i = piv j → i = j)
    (hfree : ∀ r s, free r = free s → r = s)
    (hdisj : ∀ i r, piv i ≠ free r)
    (hcov : ∀ p : Fin n, (∃ i, piv i = p) ∨ (∃ r, free r = p))
    (f : Fin n → F.Carrier) :
    finSum F f = F.add (finSum F (fun i => f (piv i))) (finSum F (fun r => f (free r))) := by
  have h1 : finSum F (fun i => f (piv i)) =
      finSum F (fun p => finSum F (fun i => if piv i = p then f p else F.zero)) := by
    rw [finSum_comm]
    apply finSum_congr F; intro i
    have hc : ∀ p, (if piv i = p then f p else F.zero) = if piv i = p then f (piv i) else F.zero := by
      intro p; by_cases h : piv i = p
      · subst h; rw [if_pos rfl]
      · rw [if_neg h, if_neg h]
    rw [finSum_congr F hc, finSum_single_symm]
  have h2 : finSum F (fun r => f (free r)) =
      finSum F (fun p => finSum F (fun r => if free r = p then f p else F.zero)) := by
    rw [finSum_comm]
    apply finSum_congr F; intro r
    have hc : ∀ p, (if free r = p then f p else F.zero) = if free r = p then f (free r) else F.zero := by
      intro p; by_cases h : free r = p
      · subst h; rw [if_pos rfl]
      · rw [if_neg h, if_neg h]
    rw [finSum_congr F hc, finSum_single_symm]
  rw [h1, h2, ← finSum_add]
  apply finSum_congr F; intro p
  rcases hcov p with ⟨i0, hi0⟩ | ⟨r0, hr0⟩
  · have hA : finSum F (fun i => if piv i = p then f p else F.zero) = f p := by
      have hc : ∀ i, (if piv i = p then f p else F.zero) = if i = i0 then f p else F.zero := by
        intro i
        by_cases h : i = i0
        · subst h; rw [if_pos hi0, if_pos rfl]
        · rw [if_neg (fun heq => h (hpiv i i0 (heq.trans hi0.symm))), if_neg h]
      rw [finSum_congr F hc, finSum_single]
    have hB : finSum F (fun r => if free r = p then f p else F.zero) = F.zero := by
      apply finSum_zero F; intro r
      rw [if_neg (fun heq => hdisj i0 r (hi0.trans heq.symm))]
    rw [hA, hB, f_add_zero]
  · have hA : finSum F (fun i => if piv i = p then f p else F.zero) = F.zero := by
      apply finSum_zero F; intro i
      rw [if_neg (fun heq => hdisj i r0 (heq.trans hr0.symm))]
    have hB : finSum F (fun r => if free r = p then f p else F.zero) = f p := by
      have hc : ∀ r, (if free r = p then f p else F.zero) = if r = r0 then f p else F.zero := by
        intro r
        by_cases h : r = r0
        · subst h; rw [if_pos hr0, if_pos rfl]
        · rw [if_neg (fun heq => h (hfree r r0 (heq.trans hr0.symm))), if_neg h]
      rw [finSum_congr F hc, finSum_single]
    rw [hA, hB, F.zero_add]

private theorem rref_nullspace_dim (F : FieldData) {n k : Nat} (E : RREF F n k) :
    HasDim F
      { mem := fun v => ∀ i : Fin k, vecDot F (E.R i) v = F.zero
        zero_mem := fun i => by unfold vecDot; exact finSum_zero F (fun j => f_mul_zero F _)
        add_mem := fun u v hu hv i => by rw [vecDot_add_right, hu i, hv i, F.zero_add]
        smul_mem := fun c u hu i => by rw [vecDot_smul_right, hu i, f_mul_zero] }
      (n - k) := by
  have hpiv_inj : ∀ i j, E.piv i = E.piv j → i = j := fun i j h => rref_piv_inj F E h
  rcases fin_complement_enum n k E.piv hpiv_inj with ⟨_, free, hfree_inj, hdisj, hcov⟩
  let K : Fin (n - k) → Vec F n := fun r p =>
    F.add (if p = free r then F.one else F.zero)
      (finSum F (fun i : Fin k => if p = E.piv i then F.neg (E.R i (free r)) else F.zero))
  have hK_free : ∀ r s : Fin (n - k), K r (free s) = if s = r then F.one else F.zero := by
    intro r s
    dsimp only [K]
    have hz : finSum F (fun i : Fin k => if free s = E.piv i then F.neg (E.R i (free r)) else F.zero) = F.zero := by
      apply finSum_zero F; intro i
      rw [if_neg (fun h => hdisj i s h.symm)]
    rw [hz, f_add_zero]
    by_cases hsr : s = r
    · subst hsr; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun h => hsr (hfree_inj s r h)), if_neg hsr]
  have hK_piv : ∀ (r : Fin (n - k)) (i : Fin k), K r (E.piv i) = F.neg (E.R i (free r)) := by
    intro r i
    dsimp only [K]
    rw [if_neg (hdisj i r), F.zero_add]
    have hc : ∀ j : Fin k,
        (if E.piv i = E.piv j then F.neg (E.R j (free r)) else F.zero) =
        if j = i then F.neg (E.R i (free r)) else F.zero := by
      intro j
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun h => hji (hpiv_inj i j h).symm), if_neg hji]
    rw [finSum_congr F hc, finSum_single]
  refine ⟨K, ?_, ?_, ?_⟩
  · intro r i
    unfold vecDot
    rw [finSum_partition F E.piv free hpiv_inj hfree_inj hdisj hcov]
    have h1 : finSum F (fun j : Fin k => F.mul (E.R i (E.piv j)) (K r (E.piv j))) =
        F.neg (E.R i (free r)) := by
      have hc : ∀ j : Fin k, F.mul (E.R i (E.piv j)) (K r (E.piv j)) =
          if j = i then F.neg (E.R i (free r)) else F.zero := by
        intro j
        rw [E.entry i j, hK_piv r j]
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, if_pos rfl, F.one_mul]
        · rw [if_neg (Ne.symm hji), if_neg hji, f_zero_mul]
      rw [finSum_congr F hc, finSum_single]
    have h2 : finSum F (fun s : Fin (n - k) => F.mul (E.R i (free s)) (K r (free s))) =
        E.R i (free r) := by
      have hc : ∀ s : Fin (n - k), F.mul (E.R i (free s)) (K r (free s)) =
          if s = r then E.R i (free r) else F.zero := by
        intro s
        rw [hK_free r s]
        by_cases hsr : s = r
        · subst hsr; rw [if_pos rfl, if_pos rfl, f_mul_one]
        · rw [if_neg hsr, if_neg hsr, f_mul_zero]
      rw [finSum_congr F hc, finSum_single]
    rw [h1, h2, f_neg_add]
  · intro c hc
    funext s
    have hs := congrFun hc (free s)
    dsimp [linComb, vecZero] at hs
    have hcongr : ∀ r : Fin (n - k), F.mul (c r) (K r (free s)) = if r = s then c s else F.zero := by
      intro r
      rw [hK_free r s]
      by_cases hrs : r = s
      · subst hrs; rw [if_pos rfl, if_pos rfl, f_mul_one]
      · rw [if_neg (Ne.symm hrs), if_neg hrs, f_mul_zero]
    rw [finSum_congr F hcongr, finSum_single] at hs
    exact hs
  · intro v hv
    refine ⟨fun r => v (free r), ?_⟩
    funext p
    rcases hcov p with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · have hvi := hv i
      unfold vecDot at hvi
      rw [finSum_partition F E.piv free hpiv_inj hfree_inj hdisj hcov] at hvi
      have h1 : finSum F (fun j : Fin k => F.mul (E.R i (E.piv j)) (v (E.piv j))) = v (E.piv i) := by
        have hc : ∀ j : Fin k, F.mul (E.R i (E.piv j)) (v (E.piv j)) = if j = i then v (E.piv i) else F.zero := by
          intro j; rw [E.entry i j]
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl, if_pos rfl, F.one_mul]
          · rw [if_neg (Ne.symm hji), if_neg hji, f_zero_mul]
        rw [finSum_congr F hc, finSum_single]
      rw [h1] at hvi
      have hneg := f_neg_unique F (by rw [F.add_comm]; exact hvi)
      dsimp [linComb]
      have hc : ∀ r : Fin (n - k), F.mul (v (free r)) (K r (E.piv i)) =
          F.neg (F.mul (E.R i (free r)) (v (free r))) := by
        intro r; rw [hK_piv r i, f_mul_neg, F.mul_comm]
      rw [finSum_congr F hc, finSum_neg]
      exact hneg.symm
    · dsimp [linComb]
      have hc : ∀ r : Fin (n - k), F.mul (v (free r)) (K r (free s)) = if r = s then v (free s) else F.zero := by
        intro r; rw [hK_free r s]
        by_cases hrs : r = s
        · subst hrs; rw [if_pos rfl, if_pos rfl, f_mul_one]
        · rw [if_neg (Ne.symm hrs), if_neg hrs, f_mul_zero]
      rw [finSum_congr F hc, finSum_single]

private theorem subspace_eq_of_le_hasDim (F : FieldData) {n k : Nat} {W1 W2 : Subspace F n}
    (hle : SubspaceLe W1 W2) (h1 : HasDim F W1 k) (h2 : HasDim F W2 k) :
    ∀ v, W2.mem v → W1.mem v := by
  let _ := F.decEq
  rcases h1 with ⟨B1, hB1m, hB1i, _⟩
  rcases h2 with ⟨B2, _, _, hB2s⟩
  rcases rref_of_linIndep F B1 hB1i with ⟨E, hE⟩
  intro v hv2
  by_cases hv : v = linComb F E.R (fun i => v (E.piv i))
  · rcases (hE v).mp ⟨fun i => v (E.piv i), hv.symm⟩ with ⟨c, rfl⟩
    exact linComb_mem F W1 B1 hB1m c
  · exfalso
    have hv_not : ¬ InSpan F E.R v := fun h => hv ((rref_inSpan_iff F E v).mp h)
    rcases rref_add_vec F E v hv_not with ⟨E', hE'⟩
    have hE'm : ∀ i : Fin (k + 1), W2.mem (E'.R i) := by
      intro i
      rcases (hE' (E'.R i)).mp ⟨stdBasis F i, linComb_single F E'.R i⟩ with ⟨a, u, hu, heq⟩
      rw [heq]
      rcases (hE u).mp hu with ⟨c, rfl⟩
      exact W2.add_mem _ _ (hle _ (linComb_mem F W1 B1 hB1m c)) (W2.smul_mem a v hv2)
    have hle' : k + 1 ≤ k := linIndep_le_span F k (k + 1) B2 E'.R (rref_linIndep F E')
      (fin_choice (fun i => hB2s (E'.R i) (hE'm i)))
    omega

private theorem sympOrth_dim_aux (F : FieldData) {n k : Nat}
    (S : SymplecticSpace F n) (W : Subspace F n) (hW : HasDim F W k) :
    HasDim F (sympOrth F S W) (n - k) := by
  rcases hW with ⟨B, hBm, hBi, hBs⟩
  let A : Fin k → Vec F n := fun i j => S.omega (B i) (stdBasis F j)
  have hA_dot : ∀ (i : Fin k) (v : Vec F n), vecDot F (A i) v = S.omega (B i) v := by
    intro i v
    have h1 := congrArg (S.omega (B i)) (vec_eq_linComb_stdBasis F v).symm
    rw [h1, omega_linComb_right]
    unfold vecDot A
    exact finSum_congr F (fun j => F.mul_comm _ _)
  have hA_indep : IsLinIndep F A := by
    intro c hc
    have hom : ∀ v : Vec F n, S.omega (linComb F B c) v = F.zero := by
      intro v
      rw [omega_linComb_left]
      have hcongr : ∀ i : Fin k, F.mul (c i) (S.omega (B i) v) = F.mul (c i) (vecDot F (A i) v) :=
        fun i => by rw [hA_dot i v]
      rw [finSum_congr F hcongr]
      unfold vecDot
      have h1 : finSum F (fun i => F.mul (c i) (finSum F (fun j => F.mul (A i j) (v j)))) =
          finSum F (fun j => F.mul (linComb F A c j) (v j)) := by
        have h2 : finSum F (fun i => F.mul (c i) (finSum F (fun j => F.mul (A i j) (v j)))) =
            finSum F (fun i => finSum F (fun j => F.mul (F.mul (c i) (A i j)) (v j))) := by
          apply finSum_congr F; intro i
          rw [← finSum_mul_left]
          exact finSum_congr F (fun j => (F.mul_assoc _ _ _).symm)
        rw [h2, finSum_comm]
        apply finSum_congr F; intro j
        rw [finSum_mul_right]; rfl
      rw [h1, hc]
      exact finSum_zero F (fun j => f_zero_mul F (v j))
    exact hBi c (S.nondeg _ hom)
  rcases rref_of_linIndep F A hA_indep with ⟨E, hE⟩
  have hmem_iff : ∀ v : Vec F n, (sympOrth F S W).mem v ↔ (∀ i : Fin k, vecDot F (E.R i) v = F.zero) := by
    intro v
    constructor
    · intro hv i
      rcases (hE (E.R i)).mp ⟨stdBasis F i, linComb_single F E.R i⟩ with ⟨c, hc⟩
      rw [← hc]
      unfold vecDot linComb
      have h1 : finSum F (fun j => F.mul (finSum F (fun r => F.mul (c r) (A r j))) (v j)) =
          finSum F (fun r => F.mul (c r) (vecDot F (A r) v)) := by
        have h2 : finSum F (fun j => F.mul (finSum F (fun r => F.mul (c r) (A r j))) (v j)) =
            finSum F (fun j => finSum F (fun r => F.mul (c r) (F.mul (A r j) (v j)))) := by
          apply finSum_congr F; intro j
          rw [← finSum_mul_right]
          exact finSum_congr F (fun r => F.mul_assoc _ _ _)
        rw [h2, finSum_comm]
        apply finSum_congr F; intro r
        rw [finSum_mul_left]; rfl
      rw [h1]
      exact finSum_zero F (fun r => by rw [hA_dot r v, hv (B r) (hBm r), f_mul_zero])
    · intro hv w hw
      rcases hBs w hw with ⟨c, rfl⟩
      rw [omega_linComb_left]
      apply finSum_zero F; intro i
      rw [← hA_dot i v]
      rcases (hE (A i)).mpr ⟨stdBasis F i, linComb_single F A i⟩ with ⟨d, hd⟩
      rw [← hd]
      have hdot0 : vecDot F (linComb F E.R d) v = F.zero := by
        unfold vecDot linComb
        have h1 : finSum F (fun j => F.mul (finSum F (fun r => F.mul (d r) (E.R r j))) (v j)) =
            finSum F (fun r => F.mul (d r) (vecDot F (E.R r) v)) := by
          have h2 : finSum F (fun j => F.mul (finSum F (fun r => F.mul (d r) (E.R r j))) (v j)) =
              finSum F (fun j => finSum F (fun r => F.mul (d r) (F.mul (E.R r j) (v j)))) := by
            apply finSum_congr F; intro j
            rw [← finSum_mul_right]
            exact finSum_congr F (fun r => F.mul_assoc _ _ _)
          rw [h2, finSum_comm]
          apply finSum_congr F; intro r
          rw [finSum_mul_left]; rfl
        rw [h1]
        exact finSum_zero F (fun r => by rw [hv r, f_mul_zero])
      rw [hdot0, f_mul_zero]
  rcases rref_nullspace_dim F E with ⟨K, hKm, hKi, hKs⟩
  exact ⟨K, fun r => (hmem_iff (K r)).mpr (hKm r), hKi, fun v hv => hKs v ((hmem_iff v).mp hv)⟩

private theorem symplectic_rank_nullity (F : FieldData) (n k : Nat)
    (S : SymplecticSpace F n) (W : Subspace F n) (hW : HasDim F W k) :
    HasDim F (sympOrth F S W) (n - k) ∧
    (∀ v, (sympOrth F S (sympOrth F S W)).mem v ↔ W.mem v) ∧
    (IsLagrangian S W ↔ IsIsotropic S W ∧ 2 * k = n) := by
  have hdim_orth : HasDim F (sympOrth F S W) (n - k) := sympOrth_dim_aux F S W hW
  have hle_n : k ≤ n := hasDim_le_ambient F hW
  have hW_le_dd : SubspaceLe W (sympOrth F S (sympOrth F S W)) := by
    intro w hw v hv
    rw [S.skew, hv w hw, f_neg_zero]
  have hdim_dd0 : HasDim F (sympOrth F S (sympOrth F S W)) (n - (n - k)) :=
    sympOrth_dim_aux F S (sympOrth F S W) hdim_orth
  have hsub_eq : n - (n - k) = k := by omega
  rw [hsub_eq] at hdim_dd0
  have hdd_iff : ∀ v, (sympOrth F S (sympOrth F S W)).mem v ↔ W.mem v := by
    intro v
    exact ⟨subspace_eq_of_le_hasDim F hW_le_dd hW hdim_dd0 v, hW_le_dd v⟩
  have hlag_iff : IsLagrangian S W ↔ IsIsotropic S W ∧ 2 * k = n := by
    constructor
    · rintro ⟨hiso, hcoiso⟩
      refine ⟨hiso, ?_⟩
      have hW_eq : ∀ v, W.mem v ↔ (sympOrth F S W).mem v := fun v => ⟨hiso v, hcoiso v⟩
      have hdim_same : HasDim F W (n - k) := by
        rcases hdim_orth with ⟨K, hKm, hKi, hKs⟩
        exact ⟨K, fun i => (hW_eq (K i)).mpr (hKm i), hKi, fun w hw => hKs w ((hW_eq w).mp hw)⟩
      have hkeq : k = n - k := hasDim_unique F hW hdim_same
      omega
    · rintro ⟨hiso, h2k⟩
      refine ⟨hiso, ?_⟩
      have hnk : n - k = k := by omega
      rw [hnk] at hdim_orth
      exact subspace_eq_of_le_hasDim F hiso hW hdim_orth
  exact ⟨hdim_orth, hdd_iff, hlag_iff⟩

-- ============================================================================
-- Section 3: Infinitesimal Hamiltonian Duality (Pillar 2)
-- ============================================================================

private theorem imSubspace_hasDim (F : FieldData) {d n : Nat} (L : LinMap F d n) :
    ∃ k, HasDim F (imSubspace F L) k := by
  let A : Fin d → Vec F n := fun i => L.fn (stdBasis F i)
  rcases rref_of_family F d A with ⟨k, E, hE⟩
  refine ⟨k, E.R, ?_, rref_linIndep F E, ?_⟩
  · intro i
    rcases (hE (E.R i)).mp ⟨stdBasis F i, linComb_single F E.R i⟩ with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc, ← linMap_linComb, vec_eq_linComb_stdBasis]
  · intro w hw
    rcases hw with ⟨v, rfl⟩
    apply (hE (L.fn v)).mpr
    refine ⟨v, ?_⟩
    rw [← linMap_linComb, vec_eq_linComb_stdBasis]

private theorem lie_bracket_linComb_left (F : FieldData) {d : Nat} (g : LieAlg F d) :
    ∀ {k : Nat} (B : Fin k → Vec F d) (c : Vec F k) (eta : Vec F d),
      g.bracket (linComb F B c) eta = linComb F (fun i => g.bracket (B i) eta) c
  | 0, B, c, eta => by
      have hz1 : linComb F B c = vecZero F d := by funext j; rfl
      have hz2 : linComb F (fun i => g.bracket (B i) eta) c = vecZero F d := by funext j; rfl
      rw [hz1, hz2]
      have h := g.smul_left F.zero (vecZero F d) eta
      rw [vecSmul_zero, vecZero_smul] at h
      exact h
  | k + 1, B, c, eta => by
      have hs1 : linComb F B c =
          vecAdd F (linComb F (fun i : Fin k => B i.castSucc) (fun i => c i.castSucc))
            (vecSmul F (c ⟨k, Nat.lt_succ_self k⟩) (B ⟨k, Nat.lt_succ_self k⟩)) := by
        funext j; rfl
      have hs2 : linComb F (fun i => g.bracket (B i) eta) c =
          vecAdd F (linComb F (fun i : Fin k => g.bracket (B i.castSucc) eta) (fun i => c i.castSucc))
            (vecSmul F (c ⟨k, Nat.lt_succ_self k⟩) (g.bracket (B ⟨k, Nat.lt_succ_self k⟩) eta)) := by
        funext j; rfl
      rw [hs1, g.add_left, g.smul_left, lie_bracket_linComb_left F g (fun i => B i.castSucc), hs2]

private theorem hamiltonian_duality (F : FieldData) (d n : Nat) (g : LieAlg F d)
    (S : SymplecticSpace F n) (mu : Vec F d) (H : InfHamiltonianAction F g S mu) :
    (∀ v, (kerSubspace F H.dPhi).mem v ↔ (sympOrth F S (imSubspace F H.act)).mem v) ∧
    (IsIsotropic S (kerSubspace F H.dPhi) ↔ IsCoisotropic S (imSubspace F H.act)) ∧
    (∀ xi eta, S.omega (H.act.fn xi) (H.act.fn eta) = vecDot F mu (g.bracket xi eta)) := by
  have hker : ∀ v, (kerSubspace F H.dPhi).mem v ↔ (sympOrth F S (imSubspace F H.act)).mem v := by
    intro v
    constructor
    · intro hv w hw
      rcases hw with ⟨xi, rfl⟩
      rw [← H.moment_eq xi v, hv]
      unfold vecDot vecZero
      exact finSum_zero F (fun i => f_zero_mul F (xi i))
    · intro hv
      funext i
      show H.dPhi.fn v i = F.zero
      rw [← vecDot_stdBasis_right F (H.dPhi.fn v) i, H.moment_eq]
      exact hv (H.act.fn (stdBasis F i)) ⟨stdBasis F i, rfl⟩
  have hcoiso : IsIsotropic S (kerSubspace F H.dPhi) ↔ IsCoisotropic S (imSubspace F H.act) := by
    rcases imSubspace_hasDim F H.act with ⟨k, hk⟩
    have hdd := (symplectic_rank_nullity F n k S (imSubspace F H.act) hk).2.1
    constructor
    · intro hiso v hv
      apply (hdd v).mp
      intro w hw
      rw [S.skew, hiso w ((hker w).mpr hw) v ((hker v).mpr hv), f_neg_zero]
    · intro hco u hu v hv
      have hu' : (sympOrth F S (imSubspace F H.act)).mem u := (hker u).mp hu
      have hv' : (sympOrth F S (imSubspace F H.act)).mem v := (hker v).mp hv
      rw [S.skew, hv' u (hco u hu'), f_neg_zero]
  have hkks : ∀ xi eta, S.omega (H.act.fn xi) (H.act.fn eta) = vecDot F mu (g.bracket xi eta) := by
    intro xi eta
    rw [← H.moment_eq xi (H.act.fn eta), H.equivariant eta]
    unfold vecDot coadjVec
    have h1 : finSum F (fun i => F.mul (finSum F (fun j => F.mul (mu j) (g.bracket (stdBasis F i) eta j))) (xi i)) =
        finSum F (fun j => F.mul (mu j) (linComb F (fun i => g.bracket (stdBasis F i) eta) xi j)) := by
      have h2 : finSum F (fun i => F.mul (finSum F (fun j => F.mul (mu j) (g.bracket (stdBasis F i) eta j))) (xi i)) =
          finSum F (fun i => finSum F (fun j => F.mul (mu j) (F.mul (xi i) (g.bracket (stdBasis F i) eta j)))) := by
        apply finSum_congr F; intro i
        rw [← finSum_mul_right]
        exact finSum_congr F (fun j => by
          rw [F.mul_assoc, F.mul_comm (g.bracket (stdBasis F i) eta j) (xi i)])
      rw [h2, finSum_comm]
      apply finSum_congr F; intro j
      rw [finSum_mul_left]; rfl
    have hcongr : ∀ i, F.mul (vecDot F mu (g.bracket (fun j => if j = i then F.one else F.zero) eta)) (xi i) =
        F.mul (finSum F (fun j => F.mul (mu j) (g.bracket (stdBasis F i) eta j))) (xi i) := fun _ => rfl
    rw [finSum_congr F hcongr, h1, ← lie_bracket_linComb_left, vec_eq_linComb_stdBasis]
  exact ⟨hker, hcoiso, hkks⟩

-- ============================================================================
-- Section 4: Lagrangian Pullback Lemma & Inductive Thimm Chain (Pillars 3 & 4)
-- ============================================================================

private theorem finSum_append (F : FieldData) {a b : Nat} (f : Fin (a + b) → F.Carrier) :
    finSum F f = F.add (finSum F (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
      (finSum F (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
      dsimp [finSum]
      rw [f_add_zero]
  | succ b ih =>
      dsimp [finSum]
      rw [← F.add_assoc]
      congr 1
      exact ih (fun i => f i.castSucc)

private theorem linComb_append (F : FieldData) {n a b : Nat}
    (B1 : Fin a → Vec F n) (B2 : Fin b → Vec F n) (c : Vec F (a + b)) :
    linComb F (fun idx : Fin (a + b) =>
      if h : idx.val < a then B1 ⟨idx.val, h⟩ else B2 ⟨idx.val - a, by have := idx.isLt; omega⟩) c =
    vecAdd F (linComb F B1 (fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
      (linComb F B2 (fun j => c ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  funext p
  dsimp [linComb, vecAdd]
  rw [finSum_append]
  congr 1
  · exact finSum_congr F (fun i => by rw [dif_pos i.isLt])
  · exact finSum_congr F (fun j => by
      have hge : ¬ (a + j.val < a) := by omega
      rw [dif_neg hge]
      have hsub : (⟨a + j.val - a, by have := j.isLt; omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
      rw [hsub])

private theorem lagrangian_pullback (F : FieldData) (n r k m : Nat)
    (S : SymplecticSpace F n) (SU : SymplecticSpace F r)
    (W : Subspace F n) (red : PresympReduction F S W SU) (L0 : Subspace F r)
    (hW : HasDim F W k) (hL0_lag : IsLagrangian SU L0) (hL0_dim : HasDim F L0 m) :
    r + 2 * (n - k) = n ∧
    IsLagrangian S (pullbackSubspace F W red.pi L0) ∧
    HasDim F (pullbackSubspace F W red.pi L0) ((n - k) + m) ∧
    2 * ((n - k) + m) = n := by
  have hsrn := symplectic_rank_nullity F n k S W hW
  have hdim_orth : HasDim F (sympOrth F S W) (n - k) := hsrn.1
  rcases hdim_orth with ⟨Bo, hBom, hBoi, hBos⟩
  have hle_n : k ≤ n := hasDim_le_ambient F hW
  rcases fin_choice (fun j : Fin r => red.surj (stdBasis F j)) with ⟨Bstd, hBstd⟩
  let Bw : Fin ((n - k) + r) → Vec F n := fun idx =>
    if h : idx.val < n - k then Bo ⟨idx.val, h⟩ else Bstd ⟨idx.val - (n - k), by have := idx.isLt; omega⟩
  have hW_dim2 : HasDim F W ((n - k) + r) := by
    refine ⟨Bw, ?_, ?_, ?_⟩
    · intro idx
      dsimp only [Bw]
      by_cases h : idx.val < n - k
      · rw [dif_pos h]; exact red.coiso _ (hBom _)
      · rw [dif_neg h]; exact (hBstd _).1
    · intro c hc
      let c1 : Vec F (n - k) := fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let c2 : Vec F r := fun j => c ⟨(n - k) + j.val, Nat.add_lt_add_left j.isLt _⟩
      have hsplit : linComb F Bw c = vecAdd F (linComb F Bo c1) (linComb F Bstd c2) :=
        linComb_append F Bo Bstd c
      rw [hsplit] at hc
      have hpi := congrArg red.pi.fn hc
      rw [red.pi.map_add, linMap_zero, linMap_linComb, linMap_linComb] at hpi
      have hBo_ker : linComb F (fun i => red.pi.fn (Bo i)) c1 = vecZero F r := by
        funext p; apply finSum_zero F; intro i
        have h0 : red.pi.fn (Bo i) = vecZero F r :=
          (red.ker_eq_orth (Bo i) (red.coiso _ (hBom i))).mpr (hBom i)
        dsimp only; rw [h0]; exact f_mul_zero F _
      have hBstd_pi : linComb F (fun j => red.pi.fn (Bstd j)) c2 = c2 := by
        have hc' : (fun j => red.pi.fn (Bstd j)) = stdBasis F := funext (fun j => (hBstd j).2)
        rw [hc', vec_eq_linComb_stdBasis]
      rw [hBo_ker, vecZero_add, hBstd_pi] at hpi
      have hc2_zero : c2 = vecZero F r := hpi
      rw [hc2_zero, linComb_zero, vecAdd_zero] at hc
      have hc1_zero : c1 = vecZero F (n - k) := hBoi c1 hc
      funext idx
      have hidxlt := idx.isLt
      by_cases h : idx.val < n - k
      · exact congrFun hc1_zero ⟨idx.val, h⟩
      · have hidx : idx = ⟨(n - k) + (idx.val - (n - k)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact congrFun hc2_zero ⟨idx.val - (n - k), by omega⟩
    · intro w hw
      let c2 : Vec F r := red.pi.fn w
      let w0 : Vec F n := vecAdd F w (vecSmul F (F.neg F.one) (linComb F Bstd c2))
      have hw0_W : W.mem w0 :=
        W.add_mem w _ hw (W.smul_mem _ _ (linComb_mem F W Bstd (fun j => (hBstd j).1) c2))
      have hw0_ker : red.pi.fn w0 = vecZero F r := by
        dsimp only [w0]
        rw [red.pi.map_add, red.pi.map_smul, linMap_linComb]
        have hc' : (fun j => red.pi.fn (Bstd j)) = stdBasis F := funext (fun j => (hBstd j).2)
        rw [hc', vec_eq_linComb_stdBasis]
        exact vecAdd_neg F (red.pi.fn w)
      rcases hBos w0 ((red.ker_eq_orth w0 hw0_W).mp hw0_ker) with ⟨c1, hc1⟩
      let c : Vec F ((n - k) + r) := fun idx =>
        if h : idx.val < n - k then c1 ⟨idx.val, h⟩ else c2 ⟨idx.val - (n - k), by have := idx.isLt; omega⟩
      refine ⟨c, ?_⟩
      rw [linComb_append]
      have hc1' : (fun i : Fin (n - k) => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = c1 := by
        funext i; dsimp only [c]; rw [dif_pos i.isLt]
      have hc2' : (fun j : Fin r => c ⟨(n - k) + j.val, Nat.add_lt_add_left j.isLt _⟩) = c2 := by
        funext j; dsimp only [c]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hc1', hc2', hc1]
      dsimp only [w0]
      rw [vecAdd_assoc, vecNeg_add, vecAdd_zero]
  have hk_eq : k = (n - k) + r := hasDim_unique F hW hW_dim2
  have hr_eq : r + 2 * (n - k) = n := by omega
  rcases hL0_dim with ⟨B0, hB0m, hB0i, hB0s⟩
  rcases fin_choice (fun j : Fin m => red.surj (B0 j)) with ⟨Blift, hBlift⟩
  let L := pullbackSubspace F W red.pi L0
  let BL : Fin ((n - k) + m) → Vec F n := fun idx =>
    if h : idx.val < n - k then Bo ⟨idx.val, h⟩ else Blift ⟨idx.val - (n - k), by have := idx.isLt; omega⟩
  have hL_dim : HasDim F L ((n - k) + m) := by
    refine ⟨BL, ?_, ?_, ?_⟩
    · intro idx
      dsimp only [BL]
      by_cases h : idx.val < n - k
      · rw [dif_pos h]
        refine ⟨red.coiso _ (hBom _), ?_⟩
        rw [(red.ker_eq_orth _ (red.coiso _ (hBom _))).mpr (hBom _)]
        exact L0.zero_mem
      · rw [dif_neg h]
        refine ⟨(hBlift _).1, ?_⟩
        rw [(hBlift _).2]; exact hB0m _
    · intro c hc
      let c1 : Vec F (n - k) := fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let c2 : Vec F m := fun j => c ⟨(n - k) + j.val, Nat.add_lt_add_left j.isLt _⟩
      have hsplit : linComb F BL c = vecAdd F (linComb F Bo c1) (linComb F Blift c2) :=
        linComb_append F Bo Blift c
      rw [hsplit] at hc
      have hpi := congrArg red.pi.fn hc
      rw [red.pi.map_add, linMap_zero, linMap_linComb, linMap_linComb] at hpi
      have hBo_ker : linComb F (fun i => red.pi.fn (Bo i)) c1 = vecZero F r := by
        funext p; apply finSum_zero F; intro i
        have h0 : red.pi.fn (Bo i) = vecZero F r :=
          (red.ker_eq_orth (Bo i) (red.coiso _ (hBom i))).mpr (hBom i)
        dsimp only; rw [h0]; exact f_mul_zero F _
      have hBlift_pi : (fun j => red.pi.fn (Blift j)) = B0 := funext (fun j => (hBlift j).2)
      rw [hBo_ker, vecZero_add, hBlift_pi] at hpi
      have hc2_zero : c2 = vecZero F m := hB0i c2 hpi
      rw [hc2_zero, linComb_zero, vecAdd_zero] at hc
      have hc1_zero : c1 = vecZero F (n - k) := hBoi c1 hc
      funext idx
      have hidxlt := idx.isLt
      by_cases h : idx.val < n - k
      · exact congrFun hc1_zero ⟨idx.val, h⟩
      · have hidx : idx = ⟨(n - k) + (idx.val - (n - k)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact congrFun hc2_zero ⟨idx.val - (n - k), by omega⟩
    · intro w hw
      rcases hB0s (red.pi.fn w) hw.2 with ⟨c2, hc2⟩
      let w0 : Vec F n := vecAdd F w (vecSmul F (F.neg F.one) (linComb F Blift c2))
      have hw0_W : W.mem w0 :=
        W.add_mem w _ hw.1 (W.smul_mem _ _ (linComb_mem F W Blift (fun j => (hBlift j).1) c2))
      have hw0_ker : red.pi.fn w0 = vecZero F r := by
        dsimp only [w0]
        rw [red.pi.map_add, red.pi.map_smul, linMap_linComb]
        have hBlift_pi : (fun j => red.pi.fn (Blift j)) = B0 := funext (fun j => (hBlift j).2)
        rw [hBlift_pi, hc2]
        exact vecAdd_neg F (red.pi.fn w)
      rcases hBos w0 ((red.ker_eq_orth w0 hw0_W).mp hw0_ker) with ⟨c1, hc1⟩
      let c : Vec F ((n - k) + m) := fun idx =>
        if h : idx.val < n - k then c1 ⟨idx.val, h⟩ else c2 ⟨idx.val - (n - k), by have := idx.isLt; omega⟩
      refine ⟨c, ?_⟩
      rw [linComb_append]
      have hc1' : (fun i : Fin (n - k) => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = c1 := by
        funext i; dsimp only [c]; rw [dif_pos i.isLt]
      have hc2' : (fun j : Fin m => c ⟨(n - k) + j.val, Nat.add_lt_add_left j.isLt _⟩) = c2 := by
        funext j; dsimp only [c]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hc1', hc2', hc1]
      dsimp only [w0]
      rw [vecAdd_assoc, vecNeg_add, vecAdd_zero]
  have h2m : 2 * m = r :=
    ((symplectic_rank_nullity F r m SU L0 ⟨B0, hB0m, hB0i, hB0s⟩).2.2.mp hL0_lag).2
  have h2dim : 2 * ((n - k) + m) = n := by omega
  have hL_iso : IsIsotropic S L := by
    intro u hu v hv
    rw [← red.preserves_omega v u hv.1 hu.1]
    exact hL0_lag.1 (red.pi.fn u) hu.2 (red.pi.fn v) hv.2
  have hL_lag : IsLagrangian S L :=
    (symplectic_rank_nullity F n ((n - k) + m) S L hL_dim).2.2.mpr ⟨hL_iso, h2dim⟩
  exact ⟨hr_eq, hL_lag, hL_dim, h2dim⟩

private theorem thimm_chain_integrability (F : FieldData) :
    ∀ (n : Nat) (S : SymplecticSpace F n) (ch : MFReductionChain F n S),
      IsLagrangian S (chainPullbackLagrangian F ch) ∧
      HasDim F (chainPullbackLagrangian F ch) (chainIntegralCount ch) ∧
      2 * chainIntegralCount ch = n
  | 0, S0, .base _ => by
      refine ⟨⟨?_, ?_⟩, ?_, rfl⟩
      · intro u _ v _
        have hu : u = vecZero F 0 := funext (fun i => Fin.elim0 i)
        rw [hu, omega_zero_right]
      · intro _ _; trivial
      · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ => funext (fun i => Fin.elim0 i), ?_⟩
        intro _ _; exact ⟨fun i => Fin.elim0 i, funext (fun i => Fin.elim0 i)⟩
  | n, S, .step W k hk red tail => by
      rcases thimm_chain_integrability F _ _ tail with ⟨hLag_tail, hDim_tail, _⟩
      rcases lagrangian_pullback F n _ k (chainIntegralCount tail) S _ W red
        (chainPullbackLagrangian F tail) hk hLag_tail hDim_tail with ⟨_, hLag, hDim, h2⟩
      exact ⟨hLag, hDim, h2⟩

-- ============================================================================
-- Section 5: Thimm Collective Poisson-Commutativity (Pillar 5)
-- ============================================================================

private theorem thimm_poisson_comm (F : FieldData) (L : Nat) (T : ThimmPoissonTower F L) :
    IsPoissonComm (T.P ⟨0, Nat.zero_lt_succ L⟩) (ThimmCollectiveFamily T) := by
  intro f g hf hg
  rcases hf with ⟨i, x, hx, rfl⟩
  rcases hg with ⟨j, y, hy, rfl⟩
  by_cases hij : i.val ≤ j.val
  · rw [T.proj_comp ⟨0, Nat.zero_lt_succ L⟩ i j (Nat.zero_le _) hij y]
    rw [← (T.proj ⟨0, Nat.zero_lt_succ L⟩ i (Nat.zero_le _)).map_br]
    rw [T.inv_casimir i x hx, (T.proj ⟨0, Nat.zero_lt_succ L⟩ i (Nat.zero_le _)).map_zero]
  · have hji : j.val ≤ i.val := Nat.le_of_lt (Nat.lt_of_not_ge hij)
    rw [(T.P ⟨0, Nat.zero_lt_succ L⟩).br_skew]
    rw [T.proj_comp ⟨0, Nat.zero_lt_succ L⟩ j i (Nat.zero_le _) hji x]
    rw [← (T.proj ⟨0, Nat.zero_lt_succ L⟩ j (Nat.zero_le _)).map_br]
    rw [T.inv_casimir j y hy, (T.proj ⟨0, Nat.zero_lt_succ L⟩ j (Nat.zero_le _)).map_zero]
    have hneg0 : (T.P ⟨0, Nat.zero_lt_succ L⟩).neg (T.P ⟨0, Nat.zero_lt_succ L⟩).zero =
        (T.P ⟨0, Nat.zero_lt_succ L⟩).zero := by
      have h := (T.P ⟨0, Nat.zero_lt_succ L⟩).add_neg (T.P ⟨0, Nat.zero_lt_succ L⟩).zero
      rw [(T.P ⟨0, Nat.zero_lt_succ L⟩).zero_add] at h
      exact h
    exact hneg0

-- ============================================================================
-- Section 6: Concrete Realizations over F5 (Pillars 6a & 6b)
-- ============================================================================

private def f5Add (a b : Fin 5) : Fin 5 := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
private def f5Neg (a : Fin 5) : Fin 5 := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
private def f5Mul (a b : Fin 5) : Fin 5 := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
private def f5Inv (a : Fin 5) : Fin 5 :=
  match a.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

private def fieldF5 : FieldData where
  Carrier := Fin 5
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f5Add
  neg := f5Neg
  mul := f5Mul
  inv a _ := f5Inv a
  decEq := inferInstance
  one_ne_zero := by decide
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_add := by decide
  mul_inv := by decide

private theorem f5Mul_zero (a : Fin 5) : f5Mul a ⟨0, by decide⟩ = ⟨0, by decide⟩ := by revert a; decide
private theorem f5Mul_one (a : Fin 5) : f5Mul a ⟨1, by decide⟩ = a := by revert a; decide
private theorem f5Zero_mul (a : Fin 5) : f5Mul ⟨0, by decide⟩ a = ⟨0, by decide⟩ := by revert a; decide
private theorem f5Add_zero (a : Fin 5) : f5Add a ⟨0, by decide⟩ = a := by revert a; decide
private theorem f5Zero_add (a : Fin 5) : f5Add ⟨0, by decide⟩ a = a := by revert a; decide
private theorem f5Neg_zero : f5Neg ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
private theorem f5Neg_add_distrib (a b : Fin 5) : f5Add (f5Neg a) (f5Neg b) = f5Neg (f5Add a b) := by revert a b; decide
private theorem f5Mul_add (c a b : Fin 5) : f5Mul c (f5Add a b) = f5Add (f5Mul c a) (f5Mul c b) := by revert c a b; decide
private theorem f5Add_mul (a b c : Fin 5) : f5Mul (f5Add a b) c = f5Add (f5Mul a c) (f5Mul b c) := by revert a b c; decide
private theorem f5Neg_mul (a b : Fin 5) : f5Mul (f5Neg a) b = f5Neg (f5Mul a b) := by revert a b; decide
private theorem f5Mul_comm (a b : Fin 5) : f5Mul a b = f5Mul b a := by revert a b; decide

private def sympF5_0 : SymplecticSpace fieldF5 0 where
  omega _ _ := fieldF5.zero
  add_left _ _ _ := rfl
  smul_left c _ _ := (f5Mul_zero c).symm
  skew _ _ := rfl
  nondeg _ _ := funext (fun i => Fin.elim0 i)

private def sympF5_2 : SymplecticSpace fieldF5 2 where
  omega u v := f5Add (f5Mul (u ⟨0, by decide⟩) (v ⟨1, by decide⟩))
    (f5Neg (f5Mul (u ⟨1, by decide⟩) (v ⟨0, by decide⟩)))
  add_left u v w := by
    have haux : ∀ a b c d x y : Fin 5,
        f5Add (f5Mul (f5Add a b) y) (f5Neg (f5Mul (f5Add c d) x)) =
        f5Add (f5Add (f5Mul a y) (f5Neg (f5Mul c x))) (f5Add (f5Mul b y) (f5Neg (f5Mul d x))) := by decide
    exact haux _ _ _ _ _ _
  smul_left c u w := by
    have haux : ∀ c a b x y : Fin 5,
        f5Add (f5Mul (f5Mul c a) y) (f5Neg (f5Mul (f5Mul c b) x)) =
        f5Mul c (f5Add (f5Mul a y) (f5Neg (f5Mul b x))) := by decide
    exact haux _ _ _ _ _
  skew u v := by
    have haux : ∀ a b x y : Fin 5,
        f5Add (f5Mul a y) (f5Neg (f5Mul b x)) = f5Neg (f5Add (f5Mul x b) (f5Neg (f5Mul y a))) := by decide
    exact haux _ _ _ _
  nondeg u hu := by
    have h0 := hu (stdBasis fieldF5 ⟨1, by decide⟩)
    have h1 := hu (stdBasis fieldF5 ⟨0, by decide⟩)
    have hu0 : u ⟨0, by decide⟩ = fieldF5.zero := by
      have haux : ∀ a b : Fin 5, f5Add (f5Mul a ⟨1, by decide⟩) (f5Neg (f5Mul b ⟨0, by decide⟩)) = ⟨0, by decide⟩ → a = ⟨0, by decide⟩ := by decide
      exact haux (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) h0
    have hu1 : u ⟨1, by decide⟩ = fieldF5.zero := by
      have haux : ∀ a b : Fin 5, f5Add (f5Mul a ⟨0, by decide⟩) (f5Neg (f5Mul b ⟨1, by decide⟩)) = ⟨0, by decide⟩ → b = ⟨0, by decide⟩ := by decide
      exact haux (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) h1
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hu0
    | 1, _ => exact hu1

private def sympF5_4 : SymplecticSpace fieldF5 4 where
  omega u v :=
    f5Add
      (f5Add (f5Mul (u ⟨0, by decide⟩) (v ⟨2, by decide⟩))
        (f5Neg (f5Mul (u ⟨2, by decide⟩) (v ⟨0, by decide⟩))))
      (f5Add (f5Mul (u ⟨1, by decide⟩) (v ⟨3, by decide⟩))
        (f5Neg (f5Mul (u ⟨3, by decide⟩) (v ⟨1, by decide⟩))))
  add_left u v w := by
    have h12 : ∀ a0 b0 a1 b1 a2 b2 a3 b3 x0 x1 x2 x3 : Fin 5,
        f5Add
          (f5Add (f5Mul (f5Add a0 b0) x2) (f5Neg (f5Mul (f5Add a2 b2) x0)))
          (f5Add (f5Mul (f5Add a1 b1) x3) (f5Neg (f5Mul (f5Add a3 b3) x1))) =
        f5Add
          (f5Add (f5Add (f5Mul a0 x2) (f5Neg (f5Mul a2 x0))) (f5Add (f5Mul a1 x3) (f5Neg (f5Mul a3 x1))))
          (f5Add (f5Add (f5Mul b0 x2) (f5Neg (f5Mul b2 x0))) (f5Add (f5Mul b1 x3) (f5Neg (f5Mul b3 x1)))) := by
      intro a0 b0 a1 b1 a2 b2 a3 b3 x0 x1 x2 x3
      have haux : ∀ p1 q1 p2 q2 r1 r2 : Fin 5,
          f5Add (f5Mul (f5Add p1 q1) r2) (f5Neg (f5Mul (f5Add p2 q2) r1)) =
          f5Add (f5Add (f5Mul p1 r2) (f5Neg (f5Mul p2 r1))) (f5Add (f5Mul q1 r2) (f5Neg (f5Mul q2 r1))) := by decide
      have h4 : ∀ p1 p2 q1 q2 : Fin 5,
          f5Add (f5Add p1 p2) (f5Add q1 q2) = f5Add (f5Add p1 q1) (f5Add p2 q2) := by decide
      rw [haux a0 b0 a2 b2 x0 x2, haux a1 b1 a3 b3 x1 x3]
      exact h4 _ _ _ _
    exact h12 _ _ _ _ _ _ _ _ _ _ _ _
  smul_left c u w := by
    have h9 : ∀ c a0 a1 a2 a3 x0 x1 x2 x3 : Fin 5,
        f5Add
          (f5Add (f5Mul (f5Mul c a0) x2) (f5Neg (f5Mul (f5Mul c a2) x0)))
          (f5Add (f5Mul (f5Mul c a1) x3) (f5Neg (f5Mul (f5Mul c a3) x1))) =
        f5Mul c
          (f5Add (f5Add (f5Mul a0 x2) (f5Neg (f5Mul a2 x0))) (f5Add (f5Mul a1 x3) (f5Neg (f5Mul a3 x1)))) := by
      intro c a0 a1 a2 a3 x0 x1 x2 x3
      have haux : ∀ c p1 p2 r1 r2 : Fin 5,
          f5Add (f5Mul (f5Mul c p1) r2) (f5Neg (f5Mul (f5Mul c p2) r1)) =
          f5Mul c (f5Add (f5Mul p1 r2) (f5Neg (f5Mul p2 r1))) := by decide
      rw [haux c a0 a2 x0 x2, haux c a1 a3 x1 x3, ← f5Mul_add]
    exact h9 _ _ _ _ _ _ _ _ _
  skew u v := by
    have h8 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Fin 5,
        f5Add (f5Add (f5Mul a0 b2) (f5Neg (f5Mul a2 b0))) (f5Add (f5Mul a1 b3) (f5Neg (f5Mul a3 b1))) =
        f5Neg (f5Add (f5Add (f5Mul b0 a2) (f5Neg (f5Mul b2 a0))) (f5Add (f5Mul b1 a3) (f5Neg (f5Mul b3 a1)))) := by
      intro a0 a1 a2 a3 b0 b1 b2 b3
      have haux : ∀ p1 p2 q1 q2 : Fin 5,
          f5Add (f5Mul p1 q2) (f5Neg (f5Mul p2 q1)) = f5Neg (f5Add (f5Mul q1 p2) (f5Neg (f5Mul q2 p1))) := by decide
      rw [haux a0 a2 b0 b2, haux a1 a3 b1 b3, f5Neg_add_distrib]
    exact h8 _ _ _ _ _ _ _ _
  nondeg u hu := by
    have h0 := hu (stdBasis fieldF5 ⟨2, by decide⟩)
    have h1 := hu (stdBasis fieldF5 ⟨3, by decide⟩)
    have h2 := hu (stdBasis fieldF5 ⟨0, by decide⟩)
    have h3 := hu (stdBasis fieldF5 ⟨1, by decide⟩)
    have haux0 : ∀ a0 a1 a2 a3 : Fin 5,
        f5Add (f5Add (f5Mul a0 ⟨1, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))
          (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩))) = ⟨0, by decide⟩ →
        a0 = ⟨0, by decide⟩ := by decide
    have haux1 : ∀ a0 a1 a2 a3 : Fin 5,
        f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))
          (f5Add (f5Mul a1 ⟨1, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩))) = ⟨0, by decide⟩ →
        a1 = ⟨0, by decide⟩ := by decide
    have haux2 : ∀ a0 a1 a2 a3 : Fin 5,
        f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨1, by decide⟩)))
          (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩))) = ⟨0, by decide⟩ →
        a2 = ⟨0, by decide⟩ := by decide
    have haux3 : ∀ a0 a1 a2 a3 : Fin 5,
        f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))
          (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨1, by decide⟩))) = ⟨0, by decide⟩ →
        a3 = ⟨0, by decide⟩ := by decide
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact haux0 _ _ _ _ h0
    | 1, _ => exact haux1 _ _ _ _ h1
    | 2, _ => exact haux2 _ _ _ _ h2
    | 3, _ => exact haux3 _ _ _ _ h3

private theorem realization_6a :
    ∃ (F : FieldData) (S4 : SymplecticSpace F 4) (ch : MFReductionChain F 4 S4),
      chainIntegralCount ch = 2 ∧
      IsLagrangian S4 (chainPullbackLagrangian F ch) ∧
      HasDim F (chainPullbackLagrangian F ch) 2 := by
  let W4 : Subspace fieldF5 4 :=
    { mem := fun u => u ⟨2, by decide⟩ = fieldF5.zero
      zero_mem := rfl
      add_mem := fun u v hu hv => by show f5Add (u ⟨2, by decide⟩) (v ⟨2, by decide⟩) = fieldF5.zero; rw [hu, hv]; rfl
      smul_mem := fun c u hu => by show f5Mul c (u ⟨2, by decide⟩) = fieldF5.zero; rw [hu]; exact f5Mul_zero c }
  have hW4_dim : HasDim fieldF5 W4 3 := by
    let B : Fin 3 → Vec fieldF5 4 := fun i =>
      match i.val with
      | 0 => stdBasis fieldF5 ⟨0, by decide⟩
      | 1 => stdBasis fieldF5 ⟨1, by decide⟩
      | _ => stdBasis fieldF5 ⟨3, by decide⟩
    refine ⟨B, ?_, ?_, ?_⟩
    · rintro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    · intro c hc
      have h0 := congrFun hc ⟨0, by decide⟩
      have h1 := congrFun hc ⟨1, by decide⟩
      have h3 := congrFun hc ⟨3, by decide⟩
      have ha0 : ∀ x y z : Fin 5,
          f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul x ⟨1, by decide⟩)) (f5Mul y ⟨0, by decide⟩)) (f5Mul z ⟨0, by decide⟩) = ⟨0, by decide⟩ →
          x = ⟨0, by decide⟩ := by decide
      have ha1 : ∀ x y z : Fin 5,
          f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul x ⟨0, by decide⟩)) (f5Mul y ⟨1, by decide⟩)) (f5Mul z ⟨0, by decide⟩) = ⟨0, by decide⟩ →
          y = ⟨0, by decide⟩ := by decide
      have ha2 : ∀ x y z : Fin 5,
          f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul x ⟨0, by decide⟩)) (f5Mul y ⟨0, by decide⟩)) (f5Mul z ⟨1, by decide⟩) = ⟨0, by decide⟩ →
          z = ⟨0, by decide⟩ := by decide
      funext ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact ha0 _ _ _ h0
      | 1, _ => exact ha1 _ _ _ h1
      | 2, _ => exact ha2 _ _ _ h3
    · intro w hw
      let c : Vec fieldF5 3 := fun i =>
        match i.val with
        | 0 => w ⟨0, by decide⟩
        | 1 => w ⟨1, by decide⟩
        | _ => w ⟨3, by decide⟩
      refine ⟨c, ?_⟩
      have s0 : ∀ a0 a1 a3 : Fin 5,
          f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul a0 ⟨1, by decide⟩)) (f5Mul a1 ⟨0, by decide⟩)) (f5Mul a3 ⟨0, by decide⟩) = a0 := by decide
      have s1 : ∀ a0 a1 a3 : Fin 5,
          f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul a0 ⟨0, by decide⟩)) (f5Mul a1 ⟨1, by decide⟩)) (f5Mul a3 ⟨0, by decide⟩) = a1 := by decide
      have s2 : ∀ a0 a1 a3 : Fin 5,
          f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul a0 ⟨0, by decide⟩)) (f5Mul a1 ⟨0, by decide⟩)) (f5Mul a3 ⟨0, by decide⟩) = ⟨0, by decide⟩ := by decide
      have s3 : ∀ a0 a1 a3 : Fin 5,
          f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul a0 ⟨0, by decide⟩)) (f5Mul a1 ⟨0, by decide⟩)) (f5Mul a3 ⟨1, by decide⟩) = a3 := by decide
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => exact s0 _ _ _
      | 1, _ => exact s1 _ _ _
      | 2, _ => exact (s2 _ _ _).trans hw.symm
      | 3, _ => exact s3 _ _ _
  let pi1 : LinMap fieldF5 4 2 :=
    { fn := fun u j => if j.val = 0 then u ⟨1, by decide⟩ else u ⟨3, by decide⟩
      map_add := fun _ _ => funext (fun ⟨j, hj⟩ => match j, hj with | 0, _ => rfl | 1, _ => rfl)
      map_smul := fun _ _ => funext (fun ⟨j, hj⟩ => match j, hj with | 0, _ => rfl | 1, _ => rfl) }
  have hred1 : PresympReduction fieldF5 sympF5_4 W4 sympF5_2 :=
    { pi := pi1
      coiso := fun v hv => by
        have h0 := hv (stdBasis fieldF5 ⟨0, by decide⟩) rfl
        have haux : ∀ a0 a1 a2 a3 : Fin 5,
            f5Add (f5Add (f5Mul ⟨1, by decide⟩ a2) (f5Neg (f5Mul ⟨0, by decide⟩ a0)))
              (f5Add (f5Mul ⟨0, by decide⟩ a3) (f5Neg (f5Mul ⟨0, by decide⟩ a1))) = ⟨0, by decide⟩ →
            a2 = ⟨0, by decide⟩ := by decide
        exact haux _ _ _ _ h0
      surj := fun u =>
        ⟨fun i => match i.val with
          | 1 => u ⟨0, by decide⟩
          | 3 => u ⟨1, by decide⟩
          | _ => fieldF5.zero,
         rfl, funext (fun ⟨j, hj⟩ => match j, hj with | 0, _ => rfl | 1, _ => rfl)⟩
      ker_eq_orth := fun w hw => by
        constructor
        · intro hpi u hu
          have hw1 : w ⟨1, by decide⟩ = fieldF5.zero := congrFun hpi ⟨0, by decide⟩
          have hw3 : w ⟨3, by decide⟩ = fieldF5.zero := congrFun hpi ⟨1, by decide⟩
          have haux : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Fin 5,
              b2 = ⟨0, by decide⟩ → a2 = ⟨0, by decide⟩ → b1 = ⟨0, by decide⟩ → b3 = ⟨0, by decide⟩ →
              f5Add (f5Add (f5Mul a0 b2) (f5Neg (f5Mul a2 b0)))
                (f5Add (f5Mul a1 b3) (f5Neg (f5Mul a3 b1))) = ⟨0, by decide⟩ := by
            intro a0 a1 a2 a3 b0 b1 b2 b3 hb2 ha2 hb1 hb3
            subst hb2; subst ha2; subst hb1; subst hb3
            revert a0 a1 a3 b0; decide
          exact haux _ _ _ _ _ _ _ _ hw hu hw1 hw3
        · intro horth
          have h1 := horth (stdBasis fieldF5 ⟨3, by decide⟩) rfl
          have h3 := horth (stdBasis fieldF5 ⟨1, by decide⟩) rfl
          have ha1 : ∀ a0 a1 a2 a3 : Fin 5,
              f5Add (f5Add (f5Mul ⟨0, by decide⟩ a2) (f5Neg (f5Mul ⟨0, by decide⟩ a0)))
                (f5Add (f5Mul ⟨0, by decide⟩ a3) (f5Neg (f5Mul ⟨1, by decide⟩ a1))) = ⟨0, by decide⟩ →
              a1 = ⟨0, by decide⟩ := by decide
          have ha3 : ∀ a0 a1 a2 a3 : Fin 5,
              f5Add (f5Add (f5Mul ⟨0, by decide⟩ a2) (f5Neg (f5Mul ⟨0, by decide⟩ a0)))
                (f5Add (f5Mul ⟨1, by decide⟩ a3) (f5Neg (f5Mul ⟨0, by decide⟩ a1))) = ⟨0, by decide⟩ →
              a3 = ⟨0, by decide⟩ := by decide
          funext ⟨j, hj⟩
          match j, hj with
          | 0, _ => exact ha1 _ _ _ _ h1
          | 1, _ => exact ha3 _ _ _ _ h3
      preserves_omega := fun w1 w2 hw1 hw2 => by
        have haux : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Fin 5,
            a2 = ⟨0, by decide⟩ → b2 = ⟨0, by decide⟩ →
            f5Add (f5Mul a1 b3) (f5Neg (f5Mul a3 b1)) =
            f5Add (f5Add (f5Mul a0 b2) (f5Neg (f5Mul a2 b0)))
              (f5Add (f5Mul a1 b3) (f5Neg (f5Mul a3 b1))) := by
          intro a0 a1 a2 a3 b0 b1 b2 b3 ha2 hb2
          subst ha2; subst hb2
          revert a0 a1 a3 b0 b1 b3; decide
        exact haux _ _ _ _ _ _ _ _ hw1 hw2 }
  let W2 : Subspace fieldF5 2 :=
    { mem := fun u => u ⟨1, by decide⟩ = fieldF5.zero
      zero_mem := rfl
      add_mem := fun u v hu hv => by show f5Add (u ⟨1, by decide⟩) (v ⟨1, by decide⟩) = fieldF5.zero; rw [hu, hv]; rfl
      smul_mem := fun c u hu => by show f5Mul c (u ⟨1, by decide⟩) = fieldF5.zero; rw [hu]; exact f5Mul_zero c }
  have hW2_dim : HasDim fieldF5 W2 1 := by
    let B : Fin 1 → Vec fieldF5 2 := fun _ => stdBasis fieldF5 ⟨0, by decide⟩
    refine ⟨B, fun _ => rfl, ?_, ?_⟩
    · intro c hc
      have h0 := congrFun hc ⟨0, by decide⟩
      have ha0 : ∀ x : Fin 5, f5Add ⟨0, by decide⟩ (f5Mul x ⟨1, by decide⟩) = ⟨0, by decide⟩ → x = ⟨0, by decide⟩ := by decide
      funext ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact ha0 _ h0
    · intro w hw
      refine ⟨fun _ => w ⟨0, by decide⟩, ?_⟩
      have s0 : ∀ x : Fin 5, f5Add ⟨0, by decide⟩ (f5Mul x ⟨1, by decide⟩) = x := by decide
      have s1 : ∀ x : Fin 5, f5Add ⟨0, by decide⟩ (f5Mul x ⟨0, by decide⟩) = ⟨0, by decide⟩ := by decide
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => exact s0 _
      | 1, _ => exact (s1 _).trans hw.symm
  let pi2 : LinMap fieldF5 2 0 :=
    { fn := fun _ i => Fin.elim0 i
      map_add := fun _ _ => funext (fun i => Fin.elim0 i)
      map_smul := fun _ _ => funext (fun i => Fin.elim0 i) }
  have hred2 : PresympReduction fieldF5 sympF5_2 W2 sympF5_0 :=
    { pi := pi2
      coiso := fun v hv => by
        have h0 := hv (stdBasis fieldF5 ⟨0, by decide⟩) rfl
        have ha : ∀ a0 a1 : Fin 5, f5Add (f5Mul ⟨1, by decide⟩ a1) (f5Neg (f5Mul ⟨0, by decide⟩ a0)) = ⟨0, by decide⟩ →
            a1 = ⟨0, by decide⟩ := by decide
        exact ha _ _ h0
      surj := fun _ => ⟨vecZero fieldF5 2, rfl, funext (fun i => Fin.elim0 i)⟩
      ker_eq_orth := fun w hw => by
        constructor
        · intro _ u hu
          have ha : ∀ a0 a1 b0 b1 : Fin 5, b1 = ⟨0, by decide⟩ → a1 = ⟨0, by decide⟩ →
              f5Add (f5Mul a0 b1) (f5Neg (f5Mul a1 b0)) = ⟨0, by decide⟩ := by decide
          exact ha _ _ _ _ hw hu
        · intro _; exact funext (fun i => Fin.elim0 i)
      preserves_omega := fun w1 w2 hw1 hw2 => by
        have ha : ∀ a0 a1 b0 b1 : Fin 5, a1 = ⟨0, by decide⟩ → b1 = ⟨0, by decide⟩ →
            ⟨0, by decide⟩ = f5Add (f5Mul a0 b1) (f5Neg (f5Mul a1 b0)) := by decide
        exact ha _ _ _ _ hw1 hw2 }
  let ch : MFReductionChain fieldF5 4 sympF5_4 :=
    .step W4 3 hW4_dim hred1 (.step W2 1 hW2_dim hred2 (.base sympF5_0))
  have hth := thimm_chain_integrability fieldF5 4 sympF5_4 ch
  exact ⟨fieldF5, sympF5_4, ch, rfl, hth.1, hth.2.1⟩

private def so3Bracket (x y : Vec fieldF5 3) : Vec fieldF5 3 := fun i =>
  match i.val with
  | 0 => f5Add (f5Mul (x ⟨1, by decide⟩) (y ⟨2, by decide⟩)) (f5Neg (f5Mul (x ⟨2, by decide⟩) (y ⟨1, by decide⟩)))
  | 1 => f5Add (f5Mul (x ⟨2, by decide⟩) (y ⟨0, by decide⟩)) (f5Neg (f5Mul (x ⟨0, by decide⟩) (y ⟨2, by decide⟩)))
  | _ => f5Add (f5Mul (x ⟨0, by decide⟩) (y ⟨1, by decide⟩)) (f5Neg (f5Mul (x ⟨1, by decide⟩) (y ⟨0, by decide⟩)))

private def lieSO3 : LieAlg fieldF5 3 where
  bracket := so3Bracket
  add_left x y z := by
    have haux : ∀ a1 b1 a2 b2 c1 c2 : Fin 5,
        f5Add (f5Mul (f5Add a1 b1) c2) (f5Neg (f5Mul (f5Add a2 b2) c1)) =
        f5Add (f5Add (f5Mul a1 c2) (f5Neg (f5Mul a2 c1))) (f5Add (f5Mul b1 c2) (f5Neg (f5Mul b2 c1))) := by decide
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact haux _ _ _ _ _ _
    | 1, _ => exact haux _ _ _ _ _ _
    | 2, _ => exact haux _ _ _ _ _ _
  smul_left c x z := by
    have haux : ∀ c a1 a2 b1 b2 : Fin 5,
        f5Add (f5Mul (f5Mul c a1) b2) (f5Neg (f5Mul (f5Mul c a2) b1)) =
        f5Mul c (f5Add (f5Mul a1 b2) (f5Neg (f5Mul a2 b1))) := by decide
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact haux _ _ _ _ _
    | 1, _ => exact haux _ _ _ _ _
    | 2, _ => exact haux _ _ _ _ _
  skew x y := by
    have haux : ∀ a1 a2 b1 b2 : Fin 5,
        f5Add (f5Mul a1 b2) (f5Neg (f5Mul a2 b1)) =
        f5Mul (f5Neg ⟨1, by decide⟩) (f5Add (f5Mul b1 a2) (f5Neg (f5Mul b2 a1))) := by decide
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact haux _ _ _ _
    | 1, _ => exact haux _ _ _ _
    | 2, _ => exact haux _ _ _ _
  jacobi x y z := by
    have hcomp : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : Fin 5,
        f5Add
          (f5Add
            (f5Add (f5Mul a1 (f5Add (f5Mul b0 c1) (f5Neg (f5Mul b1 c0))))
              (f5Neg (f5Mul a2 (f5Add (f5Mul b2 c0) (f5Neg (f5Mul b0 c2))))))
            (f5Add (f5Mul b1 (f5Add (f5Mul c0 a1) (f5Neg (f5Mul c1 a0))))
              (f5Neg (f5Mul b2 (f5Add (f5Mul c2 a0) (f5Neg (f5Mul c0 a2)))))))
          (f5Add (f5Mul c1 (f5Add (f5Mul a0 b1) (f5Neg (f5Mul a1 b0))))
            (f5Neg (f5Mul c2 (f5Add (f5Mul a2 b0) (f5Neg (f5Mul a0 b2)))))) = ⟨0, by decide⟩ := by
      intro a0 a1 a2 b0 b1 b2 c0 c1 c2
      have h1 : ∀ u v w : Fin 5, f5Mul u (f5Add v (f5Neg w)) = f5Add (f5Mul u v) (f5Neg (f5Mul u w)) := by decide
      have h2 : ∀ u v : Fin 5, f5Neg (f5Add u (f5Neg v)) = f5Add (f5Neg u) v := by decide
      rw [h1, h1, h2, h1, h1, h2, h1, h1, h2]
      have hp : ∀ u1 u2 u3 u4 u5 u6 : Fin 5,
          f5Add (f5Add (f5Add (f5Add u1 (f5Neg u2)) (f5Add (f5Neg u3) u4))
            (f5Add (f5Add u2 (f5Neg u5)) (f5Add (f5Neg u6) u3)))
            (f5Add (f5Add u5 (f5Neg u1)) (f5Add (f5Neg u4) u6)) = ⟨0, by decide⟩ := by decide
      have mrot1 : ∀ p q r : Fin 5, f5Mul p (f5Mul q r) = f5Mul r (f5Mul p q) := by decide
      have mrot2 : ∀ p q r : Fin 5, f5Mul p (f5Mul q r) = f5Mul q (f5Mul r p) := by decide
      rw [mrot1 b1 c0 a1, mrot1 c1 a0 b1, mrot2 c1 a1 b0, mrot1 b2 c0 a2, mrot2 c2 a2 b0, mrot1 c2 a0 b2]
      exact hp _ _ _ _ _ _
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      exact hcomp (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
        (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) (y ⟨2, by decide⟩)
        (z ⟨0, by decide⟩) (z ⟨1, by decide⟩) (z ⟨2, by decide⟩)
    | 1, _ =>
      exact hcomp (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) (x ⟨0, by decide⟩)
        (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) (y ⟨0, by decide⟩)
        (z ⟨1, by decide⟩) (z ⟨2, by decide⟩) (z ⟨0, by decide⟩)
    | 2, _ =>
      exact hcomp (x ⟨2, by decide⟩) (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
        (y ⟨2, by decide⟩) (y ⟨0, by decide⟩) (y ⟨1, by decide⟩)
        (z ⟨2, by decide⟩) (z ⟨0, by decide⟩) (z ⟨1, by decide⟩)

private def sympF5_6 : SymplecticSpace fieldF5 6 where
  omega u v :=
    f5Add
      (f5Add
        (f5Add (f5Mul (u ⟨0, by decide⟩) (v ⟨3, by decide⟩)) (f5Neg (f5Mul (u ⟨3, by decide⟩) (v ⟨0, by decide⟩))))
        (f5Add (f5Mul (u ⟨1, by decide⟩) (v ⟨4, by decide⟩)) (f5Neg (f5Mul (u ⟨4, by decide⟩) (v ⟨1, by decide⟩)))))
      (f5Add
        (f5Add (f5Mul (u ⟨2, by decide⟩) (v ⟨5, by decide⟩)) (f5Neg (f5Mul (u ⟨5, by decide⟩) (v ⟨2, by decide⟩))))
        (f5Add (f5Mul (u ⟨1, by decide⟩) (v ⟨2, by decide⟩)) (f5Neg (f5Mul (u ⟨2, by decide⟩) (v ⟨1, by decide⟩)))))
  add_left u v w := by
    have h18 : ∀ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 x0 x1 x2 x3 x4 x5 : Fin 5,
        f5Add
          (f5Add
            (f5Add (f5Mul (f5Add a0 b0) x3) (f5Neg (f5Mul (f5Add a3 b3) x0)))
            (f5Add (f5Mul (f5Add a1 b1) x4) (f5Neg (f5Mul (f5Add a4 b4) x1))))
          (f5Add
            (f5Add (f5Mul (f5Add a2 b2) x5) (f5Neg (f5Mul (f5Add a5 b5) x2)))
            (f5Add (f5Mul (f5Add a1 b1) x2) (f5Neg (f5Mul (f5Add a2 b2) x1)))) =
        f5Add
          (f5Add
            (f5Add (f5Add (f5Mul a0 x3) (f5Neg (f5Mul a3 x0))) (f5Add (f5Mul a1 x4) (f5Neg (f5Mul a4 x1))))
            (f5Add (f5Add (f5Mul a2 x5) (f5Neg (f5Mul a5 x2))) (f5Add (f5Mul a1 x2) (f5Neg (f5Mul a2 x1)))))
          (f5Add
            (f5Add (f5Add (f5Mul b0 x3) (f5Neg (f5Mul b3 x0))) (f5Add (f5Mul b1 x4) (f5Neg (f5Mul b4 x1))))
            (f5Add (f5Add (f5Mul b2 x5) (f5Neg (f5Mul b5 x2))) (f5Add (f5Mul b1 x2) (f5Neg (f5Mul b2 x1))))) := by
      intro a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 x0 x1 x2 x3 x4 x5
      have haux : ∀ p1 q1 p2 q2 r1 r2 : Fin 5,
          f5Add (f5Mul (f5Add p1 q1) r2) (f5Neg (f5Mul (f5Add p2 q2) r1)) =
          f5Add (f5Add (f5Mul p1 r2) (f5Neg (f5Mul p2 r1))) (f5Add (f5Mul q1 r2) (f5Neg (f5Mul q2 r1))) := by decide
      have h2 : ∀ p q r s : Fin 5, f5Add (f5Add p q) (f5Add r s) = f5Add (f5Add p r) (f5Add q s) := by decide
      rw [haux a0 b0 a3 b3 x0 x3, haux a1 b1 a4 b4 x1 x4, haux a2 b2 a5 b5 x2 x5, haux a1 b1 a2 b2 x1 x2]
      rw [h2 (f5Add (f5Mul a0 x3) (f5Neg (f5Mul a3 x0))) _ (f5Add (f5Mul a1 x4) (f5Neg (f5Mul a4 x1))) _,
          h2 (f5Add (f5Mul a2 x5) (f5Neg (f5Mul a5 x2))) _ (f5Add (f5Mul a1 x2) (f5Neg (f5Mul a2 x1))) _,
          h2]
    exact h18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  smul_left c u w := by
    have h13 : ∀ c a0 a1 a2 a3 a4 a5 x0 x1 x2 x3 x4 x5 : Fin 5,
        f5Add
          (f5Add
            (f5Add (f5Mul (f5Mul c a0) x3) (f5Neg (f5Mul (f5Mul c a3) x0)))
            (f5Add (f5Mul (f5Mul c a1) x4) (f5Neg (f5Mul (f5Mul c a4) x1))))
          (f5Add
            (f5Add (f5Mul (f5Mul c a2) x5) (f5Neg (f5Mul (f5Mul c a5) x2)))
            (f5Add (f5Mul (f5Mul c a1) x2) (f5Neg (f5Mul (f5Mul c a2) x1)))) =
        f5Mul c
          (f5Add
            (f5Add (f5Add (f5Mul a0 x3) (f5Neg (f5Mul a3 x0))) (f5Add (f5Mul a1 x4) (f5Neg (f5Mul a4 x1))))
            (f5Add (f5Add (f5Mul a2 x5) (f5Neg (f5Mul a5 x2))) (f5Add (f5Mul a1 x2) (f5Neg (f5Mul a2 x1))))) := by
      intro c a0 a1 a2 a3 a4 a5 x0 x1 x2 x3 x4 x5
      have haux : ∀ c p1 p2 r1 r2 : Fin 5,
          f5Add (f5Mul (f5Mul c p1) r2) (f5Neg (f5Mul (f5Mul c p2) r1)) =
          f5Mul c (f5Add (f5Mul p1 r2) (f5Neg (f5Mul p2 r1))) := by decide
      rw [haux c a0 a3 x0 x3, haux c a1 a4 x1 x4, haux c a2 a5 x2 x5, haux c a1 a2 x1 x2,
          ← f5Mul_add, ← f5Mul_add, ← f5Mul_add]
    exact h13 _ _ _ _ _ _ _ _ _ _ _ _ _
  skew u v := by
    have h12 : ∀ a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Fin 5,
        f5Add
          (f5Add (f5Add (f5Mul a0 b3) (f5Neg (f5Mul a3 b0))) (f5Add (f5Mul a1 b4) (f5Neg (f5Mul a4 b1))))
          (f5Add (f5Add (f5Mul a2 b5) (f5Neg (f5Mul a5 b2))) (f5Add (f5Mul a1 b2) (f5Neg (f5Mul a2 b1)))) =
        f5Neg (f5Add
          (f5Add (f5Add (f5Mul b0 a3) (f5Neg (f5Mul b3 a0))) (f5Add (f5Mul b1 a4) (f5Neg (f5Mul b4 a1))))
          (f5Add (f5Add (f5Mul b2 a5) (f5Neg (f5Mul b5 a2))) (f5Add (f5Mul b1 a2) (f5Neg (f5Mul b2 a1))))) := by
      intro a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      have haux : ∀ p1 p2 q1 q2 : Fin 5,
          f5Add (f5Mul p1 q2) (f5Neg (f5Mul p2 q1)) = f5Neg (f5Add (f5Mul q1 p2) (f5Neg (f5Mul q2 p1))) := by decide
      rw [haux a0 a3 b0 b3, haux a1 a4 b1 b4, haux a2 a5 b2 b5, haux a1 a2 b1 b2,
          f5Neg_add_distrib, f5Neg_add_distrib, f5Neg_add_distrib]
    exact h12 _ _ _ _ _ _ _ _ _ _ _ _
  nondeg u hu := by
    have h3 := hu (stdBasis fieldF5 ⟨3, by decide⟩)
    have h4 := hu (stdBasis fieldF5 ⟨4, by decide⟩)
    have h5 := hu (stdBasis fieldF5 ⟨5, by decide⟩)
    have h0 := hu (stdBasis fieldF5 ⟨0, by decide⟩)
    have h1 := hu (stdBasis fieldF5 ⟨1, by decide⟩)
    have h2 := hu (stdBasis fieldF5 ⟨2, by decide⟩)
    have k0 : ∀ a0 a1 a2 a3 a4 a5 : Fin 5,
        f5Add (f5Add (f5Add (f5Mul a0 ⟨1, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a4 ⟨0, by decide⟩))))
            (f5Add (f5Add (f5Mul a2 ⟨0, by decide⟩) (f5Neg (f5Mul a5 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))) = ⟨0, by decide⟩ →
        a0 = ⟨0, by decide⟩ := by
      intro a0 a1 a2 a3 a4 a5 h
      simp only [f5Mul_one, f5Mul_zero] at h
      revert a0 h; decide
    have k1 : ∀ a0 a1 a2 a3 a4 a5 : Fin 5,
        f5Add (f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨1, by decide⟩) (f5Neg (f5Mul a4 ⟨0, by decide⟩))))
            (f5Add (f5Add (f5Mul a2 ⟨0, by decide⟩) (f5Neg (f5Mul a5 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))) = ⟨0, by decide⟩ →
        a1 = ⟨0, by decide⟩ := by
      intro a0 a1 a2 a3 a4 a5 h
      simp only [f5Mul_one, f5Mul_zero] at h
      revert a1 h; decide
    have k2 : ∀ a0 a1 a2 a3 a4 a5 : Fin 5,
        f5Add (f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a4 ⟨0, by decide⟩))))
            (f5Add (f5Add (f5Mul a2 ⟨1, by decide⟩) (f5Neg (f5Mul a5 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))) = ⟨0, by decide⟩ →
        a2 = ⟨0, by decide⟩ := by
      intro a0 a1 a2 a3 a4 a5 h
      simp only [f5Mul_one, f5Mul_zero] at h
      revert a2 h; decide
    have k3 : ∀ a0 a1 a2 a3 a4 a5 : Fin 5,
        f5Add (f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨1, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a4 ⟨0, by decide⟩))))
            (f5Add (f5Add (f5Mul a2 ⟨0, by decide⟩) (f5Neg (f5Mul a5 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))) = ⟨0, by decide⟩ →
        a3 = ⟨0, by decide⟩ := by
      intro a0 a1 a2 a3 a4 a5 h
      simp only [f5Mul_one, f5Mul_zero] at h
      revert a3 h; decide
    have k4 : ∀ a0 a1 a2 a3 a4 a5 : Fin 5, a2 = ⟨0, by decide⟩ →
        f5Add (f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a4 ⟨1, by decide⟩))))
            (f5Add (f5Add (f5Mul a2 ⟨0, by decide⟩) (f5Neg (f5Mul a5 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a2 ⟨1, by decide⟩)))) = ⟨0, by decide⟩ →
        a4 = ⟨0, by decide⟩ := by
      intro a0 a1 a2 a3 a4 a5 ha2 h
      subst ha2
      simp only [f5Mul_one, f5Mul_zero] at h
      revert a4 h; decide
    have k5 : ∀ a0 a1 a2 a3 a4 a5 : Fin 5, a1 = ⟨0, by decide⟩ →
        f5Add (f5Add (f5Add (f5Mul a0 ⟨0, by decide⟩) (f5Neg (f5Mul a3 ⟨0, by decide⟩)))
            (f5Add (f5Mul a1 ⟨0, by decide⟩) (f5Neg (f5Mul a4 ⟨0, by decide⟩))))
            (f5Add (f5Add (f5Mul a2 ⟨0, by decide⟩) (f5Neg (f5Mul a5 ⟨1, by decide⟩)))
            (f5Add (f5Mul a1 ⟨1, by decide⟩) (f5Neg (f5Mul a2 ⟨0, by decide⟩)))) = ⟨0, by decide⟩ →
        a5 = ⟨0, by decide⟩ := by
      intro a0 a1 a2 a3 a4 a5 ha1 h
      subst ha1
      simp only [f5Mul_one, f5Mul_zero] at h
      revert a5 h; decide
    have c0 : u ⟨0, by decide⟩ = ⟨0, by decide⟩ := k0 _ _ _ _ _ _ h3
    have c1 : u ⟨1, by decide⟩ = ⟨0, by decide⟩ := k1 _ _ _ _ _ _ h4
    have c2 : u ⟨2, by decide⟩ = ⟨0, by decide⟩ := k2 _ _ _ _ _ _ h5
    have c3 : u ⟨3, by decide⟩ = ⟨0, by decide⟩ := k3 _ _ _ _ _ _ h0
    have c4 : u ⟨4, by decide⟩ = ⟨0, by decide⟩ := k4 _ _ _ _ _ _ c2 h1
    have c5 : u ⟨5, by decide⟩ = ⟨0, by decide⟩ := k5 _ _ _ _ _ _ c1 h2
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact c0
    | 1, _ => exact c1
    | 2, _ => exact c2
    | 3, _ => exact c3
    | 4, _ => exact c4
    | 5, _ => exact c5

private theorem realization_6b :
    ∃ (F : FieldData) (g : LieAlg F 3) (S6 : SymplecticSpace F 6) (mu : Vec F 3)
      (H : InfHamiltonianAction F g S6 mu),
      ¬ IsCoisotropic S6 (imSubspace F H.act) ∧
      ¬ IsIsotropic S6 (kerSubspace F H.dPhi) := by
  let mu : Vec fieldF5 3 := stdBasis fieldF5 ⟨0, by decide⟩
  let act : LinMap fieldF5 3 6 :=
    { fn := fun xi i => if hi : i.val < 3 then xi ⟨i.val, hi⟩ else fieldF5.zero
      map_add := fun _ _ => funext (fun ⟨i, hi⟩ => match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)
      map_smul := fun c _ => funext (fun ⟨i, hi⟩ => match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | 3, _ => (f5Mul_zero c).symm | 4, _ => (f5Mul_zero c).symm | 5, _ => (f5Mul_zero c).symm) }
  let dPhi : LinMap fieldF5 6 3 :=
    { fn := fun v i =>
        match i.val with
        | 0 => v ⟨3, by decide⟩
        | 1 => f5Add (v ⟨4, by decide⟩) (v ⟨2, by decide⟩)
        | _ => f5Add (v ⟨5, by decide⟩) (f5Neg (v ⟨1, by decide⟩))
      map_add := fun u v => by
        have h1 : ∀ a b c d : Fin 5, f5Add (f5Add a b) (f5Add c d) = f5Add (f5Add a c) (f5Add b d) := by decide
        have h2 : ∀ a b c d : Fin 5, f5Add (f5Add a b) (f5Neg (f5Add c d)) = f5Add (f5Add a (f5Neg c)) (f5Add b (f5Neg d)) := by decide
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => exact h1 _ _ _ _
        | 2, _ => exact h2 _ _ _ _
      map_smul := fun c u => by
        have h1 : ∀ c a b : Fin 5, f5Add (f5Mul c a) (f5Mul c b) = f5Mul c (f5Add a b) := by decide
        have h2 : ∀ c a b : Fin 5, f5Add (f5Mul c a) (f5Neg (f5Mul c b)) = f5Mul c (f5Add a (f5Neg b)) := by decide
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => exact h1 _ _ _
        | 2, _ => exact h2 _ _ _ }
  let H : InfHamiltonianAction fieldF5 lieSO3 sympF5_6 mu :=
    { act := act
      dPhi := dPhi
      moment_eq := fun xi v => by
        have hcalc : ∀ x0 x1 x2 v0 v1 v2 v3 v4 v5 : Fin 5,
            f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul v3 x0)) (f5Mul (f5Add v4 v2) x1))
              (f5Mul (f5Add v5 (f5Neg v1)) x2) =
            f5Add
              (f5Add
                (f5Add (f5Mul x0 v3) (f5Neg (f5Mul ⟨0, by decide⟩ v0)))
                (f5Add (f5Mul x1 v4) (f5Neg (f5Mul ⟨0, by decide⟩ v1))))
              (f5Add
                (f5Add (f5Mul x2 v5) (f5Neg (f5Mul ⟨0, by decide⟩ v2)))
                (f5Add (f5Mul x1 v2) (f5Neg (f5Mul x2 v1)))) := by
          intro x0 x1 x2 v0 v1 v2 v3 v4 v5
          rw [f5Zero_mul, f5Zero_mul, f5Zero_mul, f5Neg_zero, f5Add_zero, f5Add_zero, f5Add_zero,
              f5Zero_add, f5Add_mul, f5Add_mul, f5Neg_mul,
              f5Mul_comm v3 x0, f5Mul_comm v4 x1, f5Mul_comm v2 x1,
              f5Mul_comm v5 x2, f5Mul_comm v1 x2]
          generalize f5Mul x0 v3 = a; generalize f5Mul x1 v4 = b; generalize f5Mul x1 v2 = c
          generalize f5Mul x2 v5 = d; generalize f5Mul x2 v1 = e
          revert a b c d e; decide
        exact hcalc _ _ _ _ _ _ _ _ _
      equivariant := fun xi => by
        have h0 : ∀ a b c : Fin 5,
            ⟨0, by decide⟩ =
            f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul ⟨1, by decide⟩ (f5Add (f5Mul ⟨0, by decide⟩ c) (f5Neg (f5Mul ⟨0, by decide⟩ b)))))
              (f5Mul ⟨0, by decide⟩ (f5Add (f5Mul ⟨0, by decide⟩ a) (f5Neg (f5Mul ⟨1, by decide⟩ c)))))
              (f5Mul ⟨0, by decide⟩ (f5Add (f5Mul ⟨1, by decide⟩ b) (f5Neg (f5Mul ⟨0, by decide⟩ a)))) := by decide
        have h1 : ∀ a b c : Fin 5,
            f5Add ⟨0, by decide⟩ c =
            f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul ⟨1, by decide⟩ (f5Add (f5Mul ⟨1, by decide⟩ c) (f5Neg (f5Mul ⟨0, by decide⟩ b)))))
              (f5Mul ⟨0, by decide⟩ (f5Add (f5Mul ⟨0, by decide⟩ a) (f5Neg (f5Mul ⟨0, by decide⟩ c)))))
              (f5Mul ⟨0, by decide⟩ (f5Add (f5Mul ⟨0, by decide⟩ b) (f5Neg (f5Mul ⟨1, by decide⟩ a)))) := by decide
        have h2 : ∀ a b c : Fin 5,
            f5Add ⟨0, by decide⟩ (f5Neg b) =
            f5Add (f5Add (f5Add ⟨0, by decide⟩ (f5Mul ⟨1, by decide⟩ (f5Add (f5Mul ⟨0, by decide⟩ c) (f5Neg (f5Mul ⟨1, by decide⟩ b)))))
              (f5Mul ⟨0, by decide⟩ (f5Add (f5Mul ⟨1, by decide⟩ a) (f5Neg (f5Mul ⟨0, by decide⟩ c)))))
              (f5Mul ⟨0, by decide⟩ (f5Add (f5Mul ⟨0, by decide⟩ b) (f5Neg (f5Mul ⟨0, by decide⟩ a)))) := by decide
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ =>
          dsimp [dPhi, act, mu, lieSO3, so3Bracket, finSum, stdBasis, fieldF5]
          exact h0 (xi ⟨0, by decide⟩) (xi ⟨1, by decide⟩) (xi ⟨2, by decide⟩)
        | 1, _ =>
          dsimp [dPhi, act, mu, lieSO3, so3Bracket, finSum, stdBasis, fieldF5]
          exact h1 (xi ⟨0, by decide⟩) (xi ⟨1, by decide⟩) (xi ⟨2, by decide⟩)
        | 2, _ =>
          dsimp [dPhi, act, mu, lieSO3, so3Bracket, finSum, stdBasis, fieldF5]
          exact h2 (xi ⟨0, by decide⟩) (xi ⟨1, by decide⟩) (xi ⟨2, by decide⟩) }
  have hnot_coiso : ¬ IsCoisotropic sympF5_6 (imSubspace fieldF5 H.act) := by
    intro hco
    let v : Vec fieldF5 6 := fun i =>
      match i.val with
      | 1 => ⟨1, by decide⟩
      | 5 => ⟨1, by decide⟩
      | _ => ⟨0, by decide⟩
    have hv_ker : (kerSubspace fieldF5 H.dPhi).mem v := by
      funext ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => dsimp [H, dPhi, v, vecZero, fieldF5]; decide
    have hv_orth : (sympOrth fieldF5 sympF5_6 (imSubspace fieldF5 H.act)).mem v :=
      ((hamiltonian_duality fieldF5 3 6 lieSO3 sympF5_6 mu H).1 v).mp hv_ker
    rcases hco v hv_orth with ⟨xi, hxi⟩
    have h5 := congrFun hxi ⟨5, Nat.lt_succ_self 5⟩
    have h01 : fieldF5.zero = fieldF5.one := h5
    exact fieldF5.one_ne_zero h01.symm
  have hnot_iso : ¬ IsIsotropic sympF5_6 (kerSubspace fieldF5 H.dPhi) := fun hiso =>
    hnot_coiso (((hamiltonian_duality fieldF5 3 6 lieSO3 sympF5_6 mu H).2.1).mp hiso)
  exact ⟨fieldF5, lieSO3, sympF5_6, mu, H, hnot_coiso, hnot_iso⟩

-- ============================================================================
-- Section 7: Top-Level Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_211221.main :=
  ⟨symplectic_rank_nullity,
   hamiltonian_duality,
   lagrangian_pullback,
   thimm_chain_integrability,
   thimm_poisson_comm,
   realization_6a,
   realization_6b⟩
