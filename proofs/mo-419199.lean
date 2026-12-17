import OMAStatements.S_mo_419199

open OMA.S_mo_419199

/-! ### Part 1: Basic ring, list sum, power, and weight lemmas -/

private theorem ring_add_zero (R : CommRingR) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CommRingR) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_add_left_cancel (R : CommRingR) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_mul_one (R : CommRingR) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_mul_zero (R : CommRingR) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero]
  exact ring_add_left_cancel R h

private theorem ring_zero_mul (R : CommRingR) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_right_distrib (R : CommRingR) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_neg_mul (R : CommRingR) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul (R.neg a) b) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [← ring_right_distrib, ring_add_right_neg, ring_zero_mul, ring_add_right_neg]
  exact ring_add_left_cancel R h

private theorem ringPow_add (R : CommRingR) (a : R.Carrier) (m k : Nat) :
    ringPow R a (m + k) = R.mul (ringPow R a m) (ringPow R a k) := by
  induction m with
  | zero => rw [Nat.zero_add, ringPow, R.one_mul]
  | succ m ih => rw [Nat.succ_add, ringPow, ringPow, ih, R.mul_assoc]

private theorem ringPow_mul (R : CommRingR) (a b : R.Carrier) (m : Nat) :
    ringPow R (R.mul a b) m = R.mul (ringPow R a m) (ringPow R b m) := by
  induction m with
  | zero => simp only [ringPow, R.one_mul]
  | succ m ih =>
    simp only [ringPow, ih]
    rw [← R.mul_assoc, R.mul_assoc a b, R.mul_comm b (ringPow R a m), ← R.mul_assoc a, R.mul_assoc]

private theorem ringPow_sq (R : CommRingR) (a : R.Carrier) (m : Nat) :
    ringPow R (R.mul a a) m = ringPow R a (2 * m) := by
  rw [ringPow_mul, ← ringPow_add, Nat.two_mul]

private theorem ringPow_inv_cancel (R : CommRingR) (u uinv : R.Carrier)
    (h : R.mul u uinv = R.one) (m : Nat) :
    R.mul (ringPow R u m) (ringPow R uinv m) = R.one := by
  induction m with
  | zero => simp only [ringPow, R.one_mul]
  | succ m ih =>
    simp only [ringPow]
    rw [← R.mul_assoc, R.mul_assoc u (ringPow R u m) uinv, R.mul_comm (ringPow R u m) uinv,
        ← R.mul_assoc u uinv, h, R.one_mul, ih]

private theorem ringPow_sub_cancel (R : CommRingR) (u uinv : R.Carrier)
    (h : R.mul u uinv = R.one) (a b : Nat) :
    R.mul (ringPow R u a) (ringPow R uinv b) = ringZPow R u uinv (Int.ofNat a - Int.ofNat b) := by
  by_cases hab : b ≤ a
  · have hsub : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub, ringZPow]
    have ha : a = (a - b) + b := by omega
    have h1 : ringPow R u a = ringPow R u ((a - b) + b) := congrArg (ringPow R u) ha
    rw [h1, ringPow_add, R.mul_assoc, ringPow_inv_cancel R u uinv h b, ring_mul_one]
  · have hsub : Int.ofNat a - Int.ofNat b = Int.negSucc (b - a - 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub, ringZPow]
    have hb : b = a + (b - a - 1 + 1) := by omega
    have h1 : ringPow R uinv b = ringPow R uinv (a + (b - a - 1 + 1)) := congrArg (ringPow R uinv) hb
    rw [h1, ringPow_add, ← R.mul_assoc, ringPow_inv_cancel R u uinv h a, R.one_mul]

private theorem ringZPow_add (R : CommRingR) (u uinv : R.Carrier)
    (h : R.mul u uinv = R.one) (x y : Int) :
    ringZPow R u uinv (x + y) = R.mul (ringZPow R u uinv x) (ringZPow R u uinv y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change ringZPow R u uinv (Int.ofNat (a + b)) = _
      simp only [ringZPow, ringPow_add]
    | negSucc b =>
      have heq : Int.ofNat a + Int.negSucc b = Int.ofNat a - Int.ofNat (b + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [heq, ← ringPow_sub_cancel R u uinv h a (b + 1)]
      rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have heq : Int.negSucc a + Int.ofNat b = Int.ofNat b - Int.ofNat (a + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [heq, ← ringPow_sub_cancel R u uinv h b (a + 1), R.mul_comm]
      rfl
    | negSucc b =>
      have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [heq]
      simp only [ringZPow]
      have hnat : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [hnat, ringPow_add]

private theorem ringSum_map_zero {α : Type} (R : CommRingR) (l : List α)
    (f : α → R.Carrier) (hf : ∀ x ∈ l, f x = R.zero) :
    ringSum R (l.map f) = R.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ringSum]
    rw [hf x List.mem_cons_self, R.zero_add]
    exact ih fun y hy => hf y (List.mem_cons_of_mem x hy)

private theorem ringSum_map_congr {α : Type} (R : CommRingR) (l : List α)
    (f g : α → R.Carrier) (h : ∀ x ∈ l, f x = g x) :
    ringSum R (l.map f) = ringSum R (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ringSum]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem ringSum_map_add {α : Type} (R : CommRingR) (l : List α)
    (f g : α → R.Carrier) :
    ringSum R (l.map fun x => R.add (f x) (g x)) =
      R.add (ringSum R (l.map f)) (ringSum R (l.map g)) := by
  induction l with
  | nil => simp only [List.map_nil, ringSum, R.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, ringSum, ih]
    rw [R.add_assoc (f x), R.add_assoc (f x), ← R.add_assoc (g x), R.add_comm (g x) (ringSum R (xs.map f)),
        R.add_assoc (ringSum R (xs.map f))]

private theorem ringSum_mul_left {α : Type} (R : CommRingR) (c : R.Carrier) (l : List α)
    (f : α → R.Carrier) :
    R.mul c (ringSum R (l.map f)) = ringSum R (l.map fun x => R.mul c (f x)) := by
  induction l with
  | nil => simp only [List.map_nil, ringSum, ring_mul_zero]
  | cons x xs ih => simp only [List.map_cons, ringSum, R.left_distrib, ih]

private theorem ringSum_mul_right {α : Type} (R : CommRingR) (c : R.Carrier) (l : List α)
    (f : α → R.Carrier) :
    R.mul (ringSum R (l.map f)) c = ringSum R (l.map fun x => R.mul (f x) c) := by
  rw [R.mul_comm, ringSum_mul_left]
  exact ringSum_map_congr R l _ _ fun x _ => R.mul_comm c (f x)

private theorem ringSum_swap {α β : Type} (R : CommRingR) (la : List α) (lb : List β)
    (f : α → β → R.Carrier) :
    ringSum R (la.map fun a => ringSum R (lb.map fun b => f a b)) =
      ringSum R (lb.map fun b => ringSum R (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, ringSum]
    exact (ringSum_map_zero R lb _ fun _ _ => rfl).symm
  | cons a as ih =>
    simp only [List.map_cons, ringSum, ih]
    exact (ringSum_map_add R lb (fun b => f a b) (fun b => ringSum R (as.map fun a' => f a' b))).symm

private theorem ringSum_nodup_subset {α : Type} (R : CommRingR)
    (l1 l2 : List α) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (f : α → R.Carrier)
    (h1 : ∀ x, f x ≠ R.zero → x ∈ l1)
    (h2 : ∀ x, f x ≠ R.zero → x ∈ l2) :
    ringSum R (l1.map f) = ringSum R (l2.map f) := by
  induction l1 generalizing l2 f with
  | nil =>
    simp only [List.map_nil, ringSum]
    symm
    apply ringSum_map_zero
    intro x _
    apply Classical.byContradiction; intro hne
    exact List.not_mem_nil (h1 x hne)
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd1 with ⟨ha_not, hnd_as⟩
    simp only [List.map_cons, ringSum]
    by_cases hfa : f a = R.zero
    · rw [hfa, R.zero_add]
      apply ih l2 hnd_as hnd2 f
      · intro x hfx
        have hmem := h1 x hfx
        cases List.mem_cons.mp hmem with
        | inl hxa => subst hxa; exact absurd hfa hfx
        | inr hxas => exact hxas
      · exact h2
    · have ha_mem2 : a ∈ l2 := h2 a hfa
      have hsplit : ∀ (m : List α), m.Nodup → a ∈ m →
          ∃ m' : List α, m'.Nodup ∧ (∀ y, y ∈ m' ↔ y ∈ m ∧ y ≠ a) ∧
            ringSum R (m.map f) = R.add (f a) (ringSum R (m'.map f)) := by
        intro m
        induction m with
        | nil => intro _ hm; exact absurd hm List.not_mem_nil
        | cons b bs ihm =>
          intro hndm hm
          rcases List.nodup_cons.mp hndm with ⟨hb_not, hnd_bs⟩
          cases List.mem_cons.mp hm with
          | inl hab =>
            subst hab
            refine ⟨bs, hnd_bs, ?_, rfl⟩
            intro y
            constructor
            · intro hy
              exact ⟨List.mem_cons_of_mem a hy, fun hya => hb_not (hya ▸ hy)⟩
            · rintro ⟨hy_mem, hne⟩
              cases List.mem_cons.mp hy_mem with
              | inl hya => exact absurd hya hne
              | inr hybs => exact hybs
          | inr ha_bs =>
            rcases ihm hnd_bs ha_bs with ⟨m', hnd_m', hm'_iff, hsum_m'⟩
            have hba : b ≠ a := fun h => hb_not (h ▸ ha_bs)
            refine ⟨b :: m', List.nodup_cons.mpr ⟨fun hbm' => hb_not (hm'_iff b |>.mp hbm' |>.1), hnd_m'⟩,
              ?_, ?_⟩
            · intro y
              constructor
              · intro hy
                cases List.mem_cons.mp hy with
                | inl hyb => subst hyb; exact ⟨List.mem_cons_self, hba⟩
                | inr hym' =>
                  rcases (hm'_iff y).mp hym' with ⟨hybs, hya⟩
                  exact ⟨List.mem_cons_of_mem b hybs, hya⟩
              · rintro ⟨hy_mem, hya⟩
                cases List.mem_cons.mp hy_mem with
                | inl hyb => subst hyb; exact List.mem_cons_self
                | inr hybs => exact List.mem_cons_of_mem b ((hm'_iff y).mpr ⟨hybs, hya⟩)
            · simp only [List.map_cons, ringSum, hsum_m']
              rw [← R.add_assoc, R.add_comm (f b) (f a), R.add_assoc]
      rcases hsplit l2 hnd2 ha_mem2 with ⟨l2', hnd2', hl2'_iff, hsum2⟩
      rw [hsum2]
      apply congrArg (R.add (f a))
      classical
      have h_eq : ringSum R (as.map f) =
          ringSum R (as.map fun x => if x = a then R.zero else f x) := by
        apply ringSum_map_congr
        intro x hx
        have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
        rw [if_neg hxa]
      have h_eq2 : ringSum R (l2'.map f) =
          ringSum R (l2'.map fun x => if x = a then R.zero else f x) := by
        apply ringSum_map_congr
        intro x hx
        have hxa : x ≠ a := (hl2'_iff x).mp hx |>.2
        rw [if_neg hxa]
      rw [h_eq, h_eq2]
      apply ih l2' hnd_as hnd2' _
      · intro x hfx
        by_cases hxa : x = a
        · rw [if_pos hxa] at hfx; exact absurd rfl hfx
        · rw [if_neg hxa] at hfx
          cases List.mem_cons.mp (h1 x hfx) with
          | inl h => exact absurd h hxa
          | inr hxas => exact hxas
      · intro x hfx
        by_cases hxa : x = a
        · rw [if_pos hxa] at hfx; exact absurd rfl hfx
        · rw [if_neg hxa] at hfx
          exact (hl2'_iff x).mpr ⟨h2 x hfx, hxa⟩

private theorem weightEqBool_iff {n : Nat} (a b : Weight n) :
    weightEqBool a b = true ↔ a = b := by
  constructor
  · intro h
    funext i
    exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  · intro h
    subst h
    exact List.all_eq_true.mpr fun i _ => decide_eq_true rfl

private theorem intListSum_append (l1 l2 : List Int) :
    intListSum (l1 ++ l2) = intListSum l1 + intListSum l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, intListSum, Int.zero_add]
  | cons x xs ih => simp only [List.cons_append, intListSum, ih, Int.add_assoc]

private theorem intListSum_map_add {α : Type} (l : List α) (f g : α → Int) :
    intListSum (l.map fun x => f x + g x) = intListSum (l.map f) + intListSum (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, intListSum, Int.zero_add]
  | cons x xs ih => simp only [List.map_cons, intListSum, ih]; omega

private theorem intListSum_map_neg {α : Type} (l : List α) (f : α → Int) :
    intListSum (l.map fun x => - f x) = - intListSum (l.map f) := by
  induction l with
  | nil => simp only [List.map_nil, intListSum]; omega
  | cons x xs ih => simp only [List.map_cons, intListSum, ih]; omega

private theorem intListSum_map_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    intListSum (l.map f) = intListSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, intListSum]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem twoRhoPair_add {n : Nat} (a b : Weight n) :
    twoRhoPair (weightAdd a b) = twoRhoPair a + twoRhoPair b := by
  dsimp only [twoRhoPair, weightAdd]
  rw [← intListSum_map_add]
  apply intListSum_map_congr
  intro i _
  exact Int.mul_add _ (a i) (b i)

private theorem deltaBHalf_add (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) {n : Nat} (a b : Weight n) :
    deltaBHalf R qhalf qhalf_inv (weightAdd a b) =
      R.mul (deltaBHalf R qhalf qhalf_inv a) (deltaBHalf R qhalf qhalf_inv b) := by
  dsimp only [deltaBHalf]
  rw [twoRhoPair_add, Int.neg_add, ringZPow_add R qhalf qhalf_inv hq]

private theorem evalWeight_add {R : CommRingR} {n : Nat} (chi : UnramChar R n)
    (a b : Weight n) :
    evalWeight chi (weightAdd a b) = R.mul (evalWeight chi a) (evalWeight chi b) := by
  dsimp only [evalWeight, weightAdd]
  have hfold : ∀ l : List (Fin n),
      (l.map fun i => ringZPow R (chi.val i) (chi.inv i) (a i + b i)).foldr R.mul R.one =
        R.mul ((l.map fun i => ringZPow R (chi.val i) (chi.inv i) (a i)).foldr R.mul R.one)
          ((l.map fun i => ringZPow R (chi.val i) (chi.inv i) (b i)).foldr R.mul R.one) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.foldr_nil, R.one_mul]
    | cons i is ih =>
      simp only [List.map_cons, List.foldr_cons, ih, ringZPow_add R (chi.val i) (chi.inv i) (chi.mul_inv i)]
      rw [← R.mul_assoc, R.mul_assoc (ringZPow R (chi.val i) (chi.inv i) (a i)),
          R.mul_comm (ringZPow R (chi.val i) (chi.inv i) (b i)), ← R.mul_assoc, R.mul_assoc]
  exact hfold (List.finRange n)

private theorem lpEval_congr {R : CommRingR} {n : Nat} {p q : LaurentPoly R n}
    (hpq : lpEq p q) (chi : UnramChar R n) :
    lpEval p chi = lpEval q chi := by
  dsimp only [lpEval]
  have h1 : ringSum R (p.supp.map fun mu => R.mul (p.coeff mu) (evalWeight chi mu)) =
      ringSum R (q.supp.map fun mu => R.mul (p.coeff mu) (evalWeight chi mu)) := by
    apply ringSum_nodup_subset R p.supp q.supp p.supp_nodup q.supp_nodup
    · intro mu hne
      apply p.supp_spec
      intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
    · intro mu hne
      apply q.supp_spec
      intro h0; rw [← hpq mu] at h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
  rw [h1]
  exact ringSum_map_congr R q.supp _ _ fun mu _ => congrArg (fun c => R.mul c (evalWeight chi mu)) (hpq mu)

private theorem lpMul_const_left {R : CommRingR} {n : Nat} (c : R.Carrier) (p : LaurentPoly R n)
    (mu : Weight n) :
    (lpMul (lpConst R n c) p).coeff mu = R.mul c (p.coeff mu) := by
  dsimp only [lpMul, lpConst]
  simp only [List.map_cons, List.map_nil, ringSum]
  have hz : weightEqBool (weightZero n) (weightZero n) = true := (weightEqBool_iff _ _).mpr rfl
  rw [hz, if_pos rfl, ring_add_zero]
  have hsub : weightSub mu (weightZero n) = mu := by
    funext i; dsimp only [weightSub, weightZero]; omega
  rw [hsub]

private theorem lpMul_comm {R : CommRingR} {n : Nat} (p q : LaurentPoly R n) :
    lpEq (lpMul p q) (lpMul q p) := by
  intro mu
  dsimp only [lpMul]
  have hbij : ∀ (l : List (Weight n)), l.Nodup →
      (l.map fun b => weightSub mu b).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons b bs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hb, hnd'⟩
      refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b', hb', heq⟩
      have hbb' : b' = b := by
        funext i
        have := congrFun heq i
        dsimp only [weightSub] at this
        omega
      exact hb (hbb' ▸ hb')
  have h1 : ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub mu a))) =
      ringSum R ((q.supp.map fun b => weightSub mu b).map fun a =>
        R.mul (p.coeff a) (q.coeff (weightSub mu a))) := by
    apply ringSum_nodup_subset R p.supp (q.supp.map fun b => weightSub mu b)
      p.supp_nodup (hbij q.supp q.supp_nodup)
    · intro a hne
      apply p.supp_spec
      intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
    · intro a hne
      have hqb : q.coeff (weightSub mu a) ≠ R.zero := by
        intro h0; rw [h0, ring_mul_zero] at hne; exact hne rfl
      refine List.mem_map.mpr ⟨weightSub mu a, q.supp_spec _ hqb, ?_⟩
      funext i; dsimp only [weightSub]; omega
  rw [h1, List.map_map]
  apply ringSum_map_congr
  intro b _
  dsimp only [Function.comp_def]
  have hsub : weightSub mu (weightSub mu b) = b := by
    funext i; dsimp only [weightSub]; omega
  rw [hsub, R.mul_comm]

private theorem lpMul_congr {R : CommRingR} {n : Nat} {p1 p2 q1 q2 : LaurentPoly R n}
    (hp : lpEq p1 p2) (hq : lpEq q1 q2) :
    lpEq (lpMul p1 q1) (lpMul p2 q2) := by
  intro mu
  dsimp only [lpMul]
  have h1 : ringSum R (p1.supp.map fun a => R.mul (p1.coeff a) (q1.coeff (weightSub mu a))) =
      ringSum R (p2.supp.map fun a => R.mul (p1.coeff a) (q1.coeff (weightSub mu a))) := by
    apply ringSum_nodup_subset R p1.supp p2.supp p1.supp_nodup p2.supp_nodup
    · intro a hne
      apply p1.supp_spec; intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
    · intro a hne
      apply p2.supp_spec; intro h0; rw [← hp a] at h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
  rw [h1]
  exact ringSum_map_congr R p2.supp _ _ fun a _ => by rw [hp a, hq (weightSub mu a)]

private theorem lpMul_assoc {R : CommRingR} {n : Nat} (p q r : LaurentPoly R n) :
    lpEq (lpMul (lpMul p q) r) (lpMul p (lpMul q r)) := by
  intro mu
  change ringSum R ((lpMul p q).supp.map fun ab =>
      R.mul (ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub ab a))))
        (r.coeff (weightSub mu ab))) =
    ringSum R (p.supp.map fun a =>
      R.mul (p.coeff a)
        (ringSum R (q.supp.map fun b => R.mul (q.coeff b) (r.coeff (weightSub (weightSub mu a) b)))))
  have hstep1 :
      ringSum R ((lpMul p q).supp.map fun ab =>
        R.mul (ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub ab a))))
          (r.coeff (weightSub mu ab))) =
      ringSum R (p.supp.map fun a =>
        ringSum R ((lpMul p q).supp.map fun ab =>
          R.mul (R.mul (p.coeff a) (q.coeff (weightSub ab a))) (r.coeff (weightSub mu ab)))) := by
    rw [← ringSum_swap]
    exact ringSum_map_congr R (lpMul p q).supp _ _ fun ab _ => ringSum_mul_right R _ p.supp _
  rw [hstep1]
  apply ringSum_map_congr
  intro a ha
  rw [ringSum_mul_left]
  have hshift : ∀ (l : List (Weight n)), l.Nodup → (l.map fun b => weightAdd a b).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons b bs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hb, hnd'⟩
      refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b', hb', heq⟩
      have hbb' : b' = b := by
        funext i; have := congrFun heq i; dsimp only [weightAdd] at this; omega
      exact hb (hbb' ▸ hb')
  have hinner :
      ringSum R ((lpMul p q).supp.map fun ab =>
        R.mul (R.mul (p.coeff a) (q.coeff (weightSub ab a))) (r.coeff (weightSub mu ab))) =
      ringSum R ((q.supp.map fun b => weightAdd a b).map fun ab =>
        R.mul (R.mul (p.coeff a) (q.coeff (weightSub ab a))) (r.coeff (weightSub mu ab))) := by
    apply ringSum_nodup_subset R (lpMul p q).supp (q.supp.map fun b => weightAdd a b)
      (lpMul p q).supp_nodup (hshift q.supp q.supp_nodup)
    · intro ab hne
      have hpa : p.coeff a ≠ R.zero := by
        intro h0; rw [h0, ring_zero_mul, ring_zero_mul] at hne; exact hne rfl
      have hqb : q.coeff (weightSub ab a) ≠ R.zero := by
        intro h0; rw [h0, ring_mul_zero, ring_zero_mul] at hne; exact hne rfl
      -- Need `ab ∈ (lpMul p q).supp` directly from its definition
      have hmem_dedup : ∀ (l : List (Weight n)) (w : Weight n), w ∈ l → w ∈ dedupWeights l := by
        intro l
        induction l with
        | nil => intro _ hm; exact absurd hm List.not_mem_nil
        | cons x xs ih =>
          intro w hm
          dsimp only [dedupWeights]
          split
          · rename_i htrue
            cases List.mem_cons.mp hm with
            | inl hwx =>
              subst hwx
              rcases List.any_eq_true.mp htrue with ⟨u, hu_mem, hu_eq⟩
              rw [(weightEqBool_iff w u).mp hu_eq]; exact hu_mem
            | inr hwxs => exact ih w hwxs
          · cases List.mem_cons.mp hm with
            | inl hwx => rw [hwx]; exact List.mem_cons_self
            | inr hwxs => exact List.mem_cons_of_mem x (ih w hwxs)
      dsimp only [lpMul]
      apply hmem_dedup
      refine List.mem_flatMap.mpr ⟨a, p.supp_spec a hpa,
        List.mem_map.mpr ⟨weightSub ab a, q.supp_spec _ hqb, ?_⟩⟩
      funext i; dsimp only [weightAdd, weightSub]; omega
    · intro ab hne
      have hqb : q.coeff (weightSub ab a) ≠ R.zero := by
        intro h0; rw [h0, ring_mul_zero, ring_zero_mul] at hne; exact hne rfl
      refine List.mem_map.mpr ⟨weightSub ab a, q.supp_spec _ hqb, ?_⟩
      funext i; dsimp only [weightAdd, weightSub]; omega
  rw [hinner, List.map_map]
  apply ringSum_map_congr
  intro b _
  dsimp only [Function.comp_def]
  have h1 : weightSub (weightAdd a b) a = b := by
    funext i; dsimp only [weightAdd, weightSub]; omega
  have h2 : weightSub mu (weightAdd a b) = weightSub (weightSub mu a) b := by
    funext i; dsimp only [weightAdd, weightSub]; omega
  rw [h1, h2, R.mul_assoc]

/-! ### Part 2: Proof of Theorem Part (1) — Eigenvalue formula & Satake homomorphism -/

private theorem heckeEigenval_eq_lpEval_satake (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    {n : Nat} (f : LaurentPoly R n) (chi : UnramChar R n) :
    heckeEigenval R qhalf qhalf_inv f chi =
      lpEval (satakeTransform R qhalf qhalf_inv f) chi := by
  dsimp only [heckeEigenval, lpEval, satakeTransform, sphericalVecVal]
  apply ringSum_map_congr
  intro mu _
  rw [← R.mul_assoc, R.mul_comm (f.coeff mu) (deltaBHalf R qhalf qhalf_inv mu)]

private theorem satakeTransform_mul (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) {n : Nat} (f1 f2 : LaurentPoly R n) :
    lpEq (satakeTransform R qhalf qhalf_inv (lpMul f1 f2))
      (lpMul (satakeTransform R qhalf qhalf_inv f1) (satakeTransform R qhalf qhalf_inv f2)) := by
  intro mu
  dsimp only [satakeTransform, lpMul]
  rw [ringSum_mul_left]
  apply ringSum_map_congr
  intro a _
  have hmu : mu = weightAdd a (weightSub mu a) := by
    funext i; dsimp only [weightAdd, weightSub]; omega
  have hd : deltaBHalf R qhalf qhalf_inv mu =
      R.mul (deltaBHalf R qhalf qhalf_inv a) (deltaBHalf R qhalf qhalf_inv (weightSub mu a)) := by
    have h1 := congrArg (deltaBHalf R qhalf qhalf_inv) hmu
    exact h1.trans (deltaBHalf_add R qhalf qhalf_inv hq a (weightSub mu a))
  rw [hd, ← R.mul_assoc, R.mul_assoc (deltaBHalf R qhalf qhalf_inv a),
      R.mul_comm (deltaBHalf R qhalf qhalf_inv (weightSub mu a)) (f1.coeff a),
      ← R.mul_assoc (deltaBHalf R qhalf qhalf_inv a), R.mul_assoc]

private theorem lpEval_mul {R : CommRingR} {n : Nat} (p q : LaurentPoly R n)
    (chi : UnramChar R n) :
    lpEval (lpMul p q) chi = R.mul (lpEval p chi) (lpEval q chi) := by
  dsimp only [lpEval]
  have hstep1 :
      ringSum R ((lpMul p q).supp.map fun mu =>
        R.mul ((lpMul p q).coeff mu) (evalWeight chi mu)) =
      ringSum R (p.supp.map fun a =>
        ringSum R ((lpMul p q).supp.map fun mu =>
          R.mul (R.mul (p.coeff a) (q.coeff (weightSub mu a))) (evalWeight chi mu))) := by
    rw [← ringSum_swap]
    exact ringSum_map_congr R (lpMul p q).supp _ _ fun mu _ => ringSum_mul_right R _ p.supp _
  rw [hstep1, ringSum_mul_right]
  apply ringSum_map_congr
  intro a ha
  rw [ringSum_mul_left]
  have hshift : ∀ (l : List (Weight n)), l.Nodup → (l.map fun b => weightAdd a b).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons b bs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hb, hnd'⟩
      refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b', hb', heq⟩
      have hbb' : b' = b := by
        funext i; have := congrFun heq i; dsimp only [weightAdd] at this; omega
      exact hb (hbb' ▸ hb')
  have hinner :
      ringSum R ((lpMul p q).supp.map fun mu =>
        R.mul (R.mul (p.coeff a) (q.coeff (weightSub mu a))) (evalWeight chi mu)) =
      ringSum R ((q.supp.map fun b => weightAdd a b).map fun mu =>
        R.mul (R.mul (p.coeff a) (q.coeff (weightSub mu a))) (evalWeight chi mu)) := by
    apply ringSum_nodup_subset R (lpMul p q).supp (q.supp.map fun b => weightAdd a b)
      (lpMul p q).supp_nodup (hshift q.supp q.supp_nodup)
    · intro mu hne
      have hpa : p.coeff a ≠ R.zero := by
        intro h0; rw [h0, ring_zero_mul, ring_zero_mul] at hne; exact hne rfl
      have hqb : q.coeff (weightSub mu a) ≠ R.zero := by
        intro h0; rw [h0, ring_mul_zero, ring_zero_mul] at hne; exact hne rfl
      have hmem_dedup : ∀ (l : List (Weight n)) (w : Weight n), w ∈ l → w ∈ dedupWeights l := by
        intro l
        induction l with
        | nil => intro _ hm; exact absurd hm List.not_mem_nil
        | cons x xs ih =>
          intro w hm
          dsimp only [dedupWeights]
          split
          · rename_i htrue
            cases List.mem_cons.mp hm with
            | inl hwx =>
              subst hwx
              rcases List.any_eq_true.mp htrue with ⟨u, hu_mem, hu_eq⟩
              rw [(weightEqBool_iff w u).mp hu_eq]; exact hu_mem
            | inr hwxs => exact ih w hwxs
          · cases List.mem_cons.mp hm with
            | inl hwx => rw [hwx]; exact List.mem_cons_self
            | inr hwxs => exact List.mem_cons_of_mem x (ih w hwxs)
      dsimp only [lpMul]
      apply hmem_dedup
      refine List.mem_flatMap.mpr ⟨a, p.supp_spec a hpa,
        List.mem_map.mpr ⟨weightSub mu a, q.supp_spec _ hqb, ?_⟩⟩
      funext i; dsimp only [weightAdd, weightSub]; omega
    · intro mu hne
      have hqb : q.coeff (weightSub mu a) ≠ R.zero := by
        intro h0; rw [h0, ring_mul_zero, ring_zero_mul] at hne; exact hne rfl
      refine List.mem_map.mpr ⟨weightSub mu a, q.supp_spec _ hqb, ?_⟩
      funext i; dsimp only [weightAdd, weightSub]; omega
  rw [hinner, List.map_map]
  apply ringSum_map_congr
  intro b _
  dsimp only [Function.comp_def]
  have h1 : weightSub (weightAdd a b) a = b := by
    funext i; dsimp only [weightAdd, weightSub]; omega
  rw [h1, evalWeight_add, ← R.mul_assoc, R.mul_assoc (p.coeff a),
      R.mul_comm (q.coeff b) (evalWeight chi a), ← R.mul_assoc (p.coeff a), R.mul_assoc]

/-! ### Part 3: Proof of Theorem Part (2) — Explicit Satake formula `S(T_k) = q^{k(n-k)/2} e_k` -/

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

private theorem natFoldAdd_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).foldr Nat.add 0 =
      (l.map f).foldr Nat.add 0 + (l.map g).foldr Nat.add 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, nat_add_eq, ih]; omega

private theorem natFoldAdd_map_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    (l.map f).foldr Nat.add 0 = (l.map g).foldr Nat.add 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem natFoldAdd_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map fun a => (lb.map fun b => f a b).foldr Nat.add 0).foldr Nat.add 0 =
      (lb.map fun b => (la.map fun a => f a b).foldr Nat.add 0).foldr Nat.add 0 := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    have hz : ∀ l : List β, (l.map fun _ => 0).foldr Nat.add 0 = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]
    exact (hz lb).symm
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    exact (natFoldAdd_map_add lb (fun b => f a b) (fun b => (as.map fun a' => f a' b).foldr Nat.add 0)).symm

private theorem filter_length_eq_fold {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).foldr Nat.add 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x with
    | true => simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons, List.map_cons, List.foldr_cons, nat_add_eq, ih]; omega
    | false => simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.foldr_cons, nat_add_eq, ih]; omega

private theorem finRange_gt_count (n : Nat) (r : Fin n) :
    ((List.finRange n).filter fun c => decide (r.val < c.val)).length = n - 1 - r.val := by
  have hgen : ∀ (m k : Nat), k < m →
      ((List.finRange m).filter fun c => decide (k < c.val)).length = m - 1 - k := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      have hmap : ((List.finRange m).map Fin.castSucc).filter (fun c => decide (k < c.val)) =
          ((List.finRange m).filter fun c => decide (k < c.val)).map Fin.castSucc := by
        rw [List.filter_map]; rfl
      rw [hmap, List.length_map]
      by_cases hkm : k < m
      · rw [ih k hkm]
        have hlt : decide (k < (Fin.last m).val) = true := decide_eq_true hkm
        simp only [hlt, ↓reduceIte, List.length_cons, List.length_nil]
        omega
      · have hkeq : k = m := by omega
        subst hkeq
        have hflt : decide (k < (Fin.last k).val) = false := decide_eq_false (by simp [Fin.last])
        simp only [hflt, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        have h0 : ((List.finRange k).filter fun c => decide (k < c.val)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro c _
          simp only [decide_eq_true_eq]; have := c.isLt; omega
        rw [h0, List.length_nil]; omega
  exact hgen n r.val r.isLt

private theorem hermite_rho_identity {n k : Nat} (mu : Weight n)
    (h01 : isZeroOneWeight mu = true) (hk : weightOnesCount mu = k) :
    2 * Int.ofNat (hermiteFreeParams mu) - twoRhoPair mu =
      Int.ofNat (k * (n - k)) := by
  have hmu01 : ∀ i : Fin n, mu i = 0 ∨ mu i = 1 :=
    fun i => of_decide_eq_true (List.all_eq_true.mp h01 i (List.mem_finRange i))
  -- Define L0(r) = #{c > r | mu c = 0}, L1(r) = #{c > r | mu c = 1}
  let L0 : Fin n → Nat := fun r =>
    ((List.finRange n).filter fun c => decide (r.val < c.val) && decide (mu c = 0)).length
  let L1 : Fin n → Nat := fun r =>
    ((List.finRange n).filter fun c => decide (r.val < c.val) && decide (mu c = 1)).length
  have hL01 : ∀ r : Fin n, L0 r + L1 r = n - 1 - r.val := by
    intro r
    dsimp only [L0, L1]
    rw [filter_length_eq_fold, filter_length_eq_fold, ← natFoldAdd_map_add, ← finRange_gt_count n r,
        filter_length_eq_fold]
    apply natFoldAdd_map_congr
    intro c _
    cases hmu01 c with
    | inl hc0 =>
      simp only [hc0, decide_true, Bool.and_true]
      cases decide (r.val < c.val) <;> rfl
    | inr hc1 =>
      simp only [hc1, decide_true, Bool.and_true]
      cases decide (r.val < c.val) <;> rfl
  let S0 := ((List.finRange n).map fun r => if decide (mu r = 1) then L0 r else 0).foldr Nat.add 0
  let S1 := ((List.finRange n).map fun r => if decide (mu r = 1) then L1 r else 0).foldr Nat.add 0
  have hS0_eq : S0 = hermiteFreeParams mu := rfl
  have hS01 : S0 + S1 = ((List.finRange n).map fun r =>
      if decide (mu r = 1) then n - 1 - r.val else 0).foldr Nat.add 0 := by
    dsimp only [S0, S1]
    rw [← natFoldAdd_map_add]
    apply natFoldAdd_map_congr
    intro r _
    cases decide (mu r = 1) with
    | true => exact hL01 r
    | false => rfl
  -- Prove 2 * S1 + k = k * k
  have h2S1 : 2 * S1 + k = k * k := by
    let F : Fin n → Fin n → Nat := fun r c =>
      if decide (mu r = 1) && decide (mu c = 1) && decide (r.val < c.val) then 1 else 0
    have hS1_eq : S1 = ((List.finRange n).map fun r =>
        ((List.finRange n).map fun c => F r c).foldr Nat.add 0).foldr Nat.add 0 := by
      dsimp only [S1, L1, F]
      apply natFoldAdd_map_congr
      intro r _
      cases hmr : decide (mu r = 1) with
      | true =>
        rw [filter_length_eq_fold]
        apply natFoldAdd_map_congr
        intro c _
        simp only [Bool.true_and, Bool.and_comm]
      | false =>
        simp only [Bool.false_and]
        have hz : ∀ l : List (Fin n), (l.map fun _ => 0).foldr Nat.add 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]
        exact (hz (List.finRange n)).symm
    have hS1_sym : S1 = ((List.finRange n).map fun r =>
        ((List.finRange n).map fun c => F c r).foldr Nat.add 0).foldr Nat.add 0 := by
      rw [hS1_eq, natFoldAdd_swap]
    have hdiag : k = ((List.finRange n).map fun r =>
        ((List.finRange n).map fun c =>
          if decide (mu r = 1) && decide (mu c = 1) && decide (r.val = c.val) then 1 else 0).foldr Nat.add 0).foldr Nat.add 0 := by
      rw [← hk, weightOnesCount, filter_length_eq_fold]
      apply natFoldAdd_map_congr
      intro r _
      cases hmr : decide (mu r = 1) with
      | true =>
        have hsingle : ∀ (l : List (Fin n)), l.Nodup → r ∈ l →
            (l.map fun c => if decide (mu c = 1) && decide (r.val = c.val) then 1 else 0).foldr Nat.add 0 = 1 := by
          intro l hnd hmem
          induction l with
          | nil => exact absurd hmem List.not_mem_nil
          | cons x xs ih =>
            rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
            simp only [List.map_cons, List.foldr_cons]
            cases List.mem_cons.mp hmem with
            | inl hrx =>
              subst hrx
              simp only [hmr, decide_true, Bool.and_true]
              have hrest : (xs.map fun c => if decide (mu c = 1) && decide (r.val = c.val) then 1 else 0).foldr Nat.add 0 = 0 := by
                have hz : ∀ m : List (Fin n), r ∉ m →
                    (m.map fun c => if decide (mu c = 1) && decide (r.val = c.val) then 1 else 0).foldr Nat.add 0 = 0 := by
                  intro m hm
                  induction m with
                  | nil => rfl
                  | cons y ys ihy =>
                    simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                    have hry : r.val ≠ y.val := fun heq => hm (Fin.ext heq ▸ List.mem_cons_self)
                    simp only [decide_eq_false hry, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihy fun hrm => hm (List.mem_cons_of_mem y hrm)
                exact hz xs hx_not
              rw [hrest]; rfl
            | inr hrxs =>
              have hrx : r.val ≠ x.val := fun heq => hx_not (Fin.ext heq ▸ hrxs)
              simp only [decide_eq_false hrx, Bool.and_false, Bool.false_eq_true, ↓reduceIte, nat_add_eq, Nat.zero_add]
              exact ih hnd_xs hrxs
        simp only [Bool.true_and]
        exact (hsingle (List.finRange n) (List.nodup_finRange n) (List.mem_finRange r)).symm
      | false =>
        simp only [Bool.false_and]
        have hz : ∀ l : List (Fin n), (l.map fun _ => 0).foldr Nat.add 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]
        exact (hz (List.finRange n)).symm
    have hkk : k * k = ((List.finRange n).map fun r =>
        ((List.finRange n).map fun c =>
          if decide (mu r = 1) && decide (mu c = 1) then 1 else 0).foldr Nat.add 0).foldr Nat.add 0 := by
      have hrow : ∀ r : Fin n,
          ((List.finRange n).map fun c =>
            if decide (mu r = 1) && decide (mu c = 1) then 1 else 0).foldr Nat.add 0 =
          if decide (mu r = 1) then k else 0 := by
        intro r
        cases hmr : decide (mu r = 1) with
        | true =>
          simp only [Bool.true_and]
          rw [← filter_length_eq_fold]
          exact hk
        | false =>
          simp only [Bool.false_and]
          have hz : ∀ l : List (Fin n), (l.map fun _ => 0).foldr Nat.add 0 = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]
          exact hz (List.finRange n)
      rw [natFoldAdd_map_congr (List.finRange n) _ (fun r => if decide (mu r = 1) then k else 0) (fun r _ => hrow r)]
      have hmul_sum : ∀ l : List (Fin n),
          (l.map fun r => if decide (mu r = 1) then k else 0).foldr Nat.add 0 =
          ((l.map fun r => if decide (mu r = 1) then 1 else 0).foldr Nat.add 0) * k := by
        intro l
        induction l with
        | nil => simp only [List.map_nil, List.foldr_nil, Nat.zero_mul]
        | cons x xs ih =>
          simp only [List.map_cons, List.foldr_cons, ih]
          cases decide (mu x = 1) <;> simp [Nat.add_mul]
      rw [hmul_sum, ← filter_length_eq_fold]; exact congrArg (· * k) hk.symm
    have h2s : 2 * S1 + k =
        ((List.finRange n).map fun r => ((List.finRange n).map fun c => F r c).foldr Nat.add 0).foldr Nat.add 0 +
        ((List.finRange n).map fun r => ((List.finRange n).map fun c => F c r).foldr Nat.add 0).foldr Nat.add 0 +
        k := by
      rw [Nat.two_mul, ← hS1_eq, ← hS1_sym]
    rw [h2s, hkk, hdiag, ← natFoldAdd_map_add, ← natFoldAdd_map_add]
    apply natFoldAdd_map_congr
    intro r _
    rw [← natFoldAdd_map_add, ← natFoldAdd_map_add]
    apply natFoldAdd_map_congr
    intro c _
    dsimp only [F]
    cases hmr : decide (mu r = 1) with
    | false => simp
    | true =>
      cases hmc : decide (mu c = 1) with
      | false => simp
      | true =>
        simp only [Bool.true_and]
        by_cases hlt : r.val < c.val
        · have hgt : ¬(c.val < r.val) := by omega
          have heq : ¬(r.val = c.val) := by omega
          simp [hlt, hgt, heq]
        · by_cases hgt : c.val < r.val
          · have heq : ¬(r.val = c.val) := by omega
            simp [hlt, hgt, heq]
          · have heq : r.val = c.val := by omega
            simp [heq]
  -- Convert S0 + S1 and twoRhoPair to Int and combine
  have hk_le_n : k ≤ n := by
    rw [← hk, weightOnesCount]
    have hlen := List.length_filter_le (fun i : Fin n => decide (mu i = 1)) (List.finRange n)
    rw [List.length_finRange] at hlen
    exact hlen
  have hcast_fold : ∀ (l : List (Fin n)) (f : Fin n → Nat),
      Int.ofNat ((l.map f).foldr Nat.add 0) = intListSum (l.map fun r => Int.ofNat (f r)) := by
    intro l f
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons, nat_add_eq, intListSum]
      rw [← ih, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
      exact Int.natCast_add _ _
  have hdiff_sum :
      2 * Int.ofNat (S0 + S1) - twoRhoPair mu = Int.ofNat (k * (n - 1)) := by
    rw [hS01, hcast_fold]
    dsimp only [twoRhoPair]
    have h2 : ∀ (l : List (Fin n)) (f : Fin n → Int),
        2 * intListSum (l.map f) = intListSum (l.map fun r => 2 * f r) := by
      intro l f
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, intListSum, Int.mul_add, ih]
    rw [h2, Int.sub_eq_add_neg, ← intListSum_map_neg, ← intListSum_map_add]
    have hcongr : intListSum ((List.finRange n).map fun r =>
        2 * Int.ofNat (if decide (mu r = 1) then n - 1 - r.val else 0) +
          -(((Int.ofNat n - 1) - 2 * Int.ofNat r.val) * mu r)) =
        intListSum ((List.finRange n).map fun r =>
          Int.ofNat (if decide (mu r = 1) then n - 1 else 0)) := by
      apply intListSum_map_congr
      intro r _
      cases hmu01 r with
      | inl hr0 =>
        rw [hr0, Int.mul_zero]
        simp only [show decide ((0 : Int) = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
        omega
      | inr hr1 =>
        simp only [hr1, decide_true, ↓reduceIte, Int.ofNat_eq_natCast]
        have hlt := r.isLt
        omega
    rw [hcongr, ← hcast_fold]
    have hmul_sum : ∀ l : List (Fin n),
        (l.map fun r => if decide (mu r = 1) then n - 1 else 0).foldr Nat.add 0 =
        ((l.map fun r => if decide (mu r = 1) then 1 else 0).foldr Nat.add 0) * (n - 1) := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, List.foldr_nil, Nat.zero_mul]
      | cons x xs ih =>
        simp only [List.map_cons, List.foldr_cons, ih]
        cases decide (mu x = 1) <;> simp [Nat.add_mul]
    rw [hmul_sum, ← filter_length_eq_fold]
    exact congrArg (fun t => Int.ofNat (t * (n - 1))) hk
  rw [← hS0_eq]
  have hnat_id : k * (n - 1) = k * (n - k) + 2 * S1 := by
    have h1 : k * (n - 1) + k = k * n := by
      cases n with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; simp
      | succ m =>
        rw [Nat.succ_sub_one, Nat.mul_succ]
    have h2 : k * (n - k) + k * k = k * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hk_le_n]
    omega
  simp only [Int.ofNat_eq_natCast] at hdiff_sum ⊢
  omega

private theorem satake_fundamentalHeckeTk (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) (n k : Nat) :
    lpEq (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n k))
      (lpMul (lpConst R n (ringPow R qhalf (k * (n - k)))) (elemSym R n k)) := by
  intro mu
  rw [lpMul_const_left]
  dsimp only [satakeTransform, fundamentalHeckeTk, elemSym]
  cases hc : (isZeroOneWeight mu && decide (weightOnesCount mu = k)) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ring_mul_zero]
  | true =>
    simp only [↓reduceIte, ring_mul_one]
    rcases (Bool.and_eq_true _ _).mp hc with ⟨h01, hk_dec⟩
    have hk : weightOnesCount mu = k := of_decide_eq_true hk_dec
    dsimp only [deltaBHalf]
    rw [ringPow_sq]
    change R.mul (ringZPow R qhalf qhalf_inv (- twoRhoPair mu))
        (ringZPow R qhalf qhalf_inv (Int.ofNat (2 * hermiteFreeParams mu))) = _
    rw [← ringZPow_add R qhalf qhalf_inv hq]
    have hexp : - twoRhoPair mu + Int.ofNat (2 * hermiteFreeParams mu) =
        Int.ofNat (k * (n - k)) := by
      have hid := hermite_rho_identity mu h01 hk
      simp only [Int.ofNat_eq_natCast] at hid ⊢
      omega
    rw [hexp, ringZPow]

private theorem weylAct_isZeroOne {n : Nat} (w : WeylPerm n) (mu : Weight n) :
    isZeroOneWeight (weylAct w mu) = isZeroOneWeight mu := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    refine List.all_eq_true.mpr fun i _ => ?_
    have hi := List.all_eq_true.mp h (w.toFun i) (List.mem_finRange _)
    dsimp only [weylAct] at hi
    have hmu : mu (w.invFun (w.toFun i)) = mu i := congrArg mu (w.left_inv i)
    rw [← hmu]; exact hi
  · intro h
    refine List.all_eq_true.mpr fun i _ =>
      List.all_eq_true.mp h (w.invFun i) (List.mem_finRange _)

private theorem finRange_perm_filter_length {n : Nat} (w : WeylPerm n) (p : Fin n → Bool) :
    ((List.finRange n).filter fun i => p (w.invFun i)).length =
      ((List.finRange n).filter p).length := by
  have hbij : ∀ (l1 l2 : List (Fin n)), l1.Nodup → l2.Nodup →
      (∀ x, x ∈ l1 ↔ w.toFun x ∈ l2) →
      (l2.filter fun i => p (w.invFun i)).length = (l1.filter p).length := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ hiff
      cases l2 with
      | nil => rfl
      | cons y ys =>
        have := (hiff (w.invFun y)).mpr (by rw [w.right_inv]; exact List.mem_cons_self)
        exact absurd this List.not_mem_nil
    | cons a as ih =>
      intro l2 hnd1 hnd2 hiff
      rcases List.nodup_cons.mp hnd1 with ⟨ha_not, hnd_as⟩
      have hwa_mem : w.toFun a ∈ l2 := (hiff a).mp List.mem_cons_self
      have hsplit : ∀ (m : List (Fin n)), m.Nodup → w.toFun a ∈ m →
          ∃ m' : List (Fin n), m'.Nodup ∧ (∀ y, y ∈ m' ↔ y ∈ m ∧ y ≠ w.toFun a) ∧
            (m.filter fun i => p (w.invFun i)).length =
              (if p a then 1 else 0) + (m'.filter fun i => p (w.invFun i)).length := by
        intro m
        induction m with
        | nil => intro _ hm; exact absurd hm List.not_mem_nil
        | cons b bs ihm =>
          intro hndm hm
          rcases List.nodup_cons.mp hndm with ⟨hb_not, hnd_bs⟩
          cases List.mem_cons.mp hm with
          | inl hba =>
            subst hba
            refine ⟨bs, hnd_bs, ?_, ?_⟩
            · intro y
              constructor
              · intro hy; exact ⟨List.mem_cons_of_mem _ hy, fun h => hb_not (h ▸ hy)⟩
              · rintro ⟨hy, hne⟩
                cases List.mem_cons.mp hy with
                | inl h => exact absurd h hne
                | inr h => exact h
            · rw [List.filter_cons, w.left_inv]
              cases p a <;> simp [Nat.add_comm]
          | inr hwa_bs =>
            rcases ihm hnd_bs hwa_bs with ⟨m', hnd_m', hm'_iff, hlen⟩
            have hba : b ≠ w.toFun a := fun h => hb_not (h ▸ hwa_bs)
            refine ⟨b :: m', List.nodup_cons.mpr ⟨fun h => hb_not ((hm'_iff b).mp h |>.1), hnd_m'⟩,
              ?_, ?_⟩
            · intro y
              constructor
              · intro hy
                cases List.mem_cons.mp hy with
                | inl h => subst h; exact ⟨List.mem_cons_self, hba⟩
                | inr h =>
                  rcases (hm'_iff y).mp h with ⟨hybs, hne⟩
                  exact ⟨List.mem_cons_of_mem b hybs, hne⟩
              · rintro ⟨hy, hne⟩
                cases List.mem_cons.mp hy with
                | inl h => subst h; exact List.mem_cons_self
                | inr h => exact List.mem_cons_of_mem b ((hm'_iff y).mpr ⟨h, hne⟩)
            · rw [List.filter_cons, List.filter_cons]
              cases p (w.invFun b)
              · simp only [Bool.false_eq_true, ↓reduceIte, hlen]
              · simp only [↓reduceIte, List.length_cons, hlen]; omega
      rcases hsplit l2 hnd2 hwa_mem with ⟨l2', hnd2', hl2'_iff, hlen⟩
      rw [hlen, List.filter_cons]
      have hih := ih l2' hnd_as hnd2' fun x => by
        rw [hl2'_iff]
        constructor
        · intro hx
          refine ⟨(hiff x).mp (List.mem_cons_of_mem a hx), fun h => ?_⟩
          have hxa : x = a := by
            have := congrArg w.invFun h
            rw [w.left_inv, w.left_inv] at this; exact this
          exact ha_not (hxa ▸ hx)
        · rintro ⟨hx2, hne⟩
          cases List.mem_cons.mp ((hiff x).mpr hx2) with
          | inl h => exact absurd (congrArg w.toFun h) hne
          | inr h => exact h
      rw [hih]
      cases p a <;> simp [Nat.add_comm]
  exact hbij (List.finRange n) (List.finRange n) (List.nodup_finRange n) (List.nodup_finRange n)
    fun x => ⟨fun _ => List.mem_finRange _, fun _ => List.mem_finRange _⟩

private theorem elemSym_isWeylInv (R : CommRingR) (n k : Nat) :
    IsWeylInv (elemSym R n k) := by
  intro w mu
  dsimp only [elemSym]
  rw [weylAct_isZeroOne]
  have hcnt : weightOnesCount (weylAct w mu) = weightOnesCount mu :=
    finRange_perm_filter_length w (fun i => decide (mu i = 1))
  rw [hcnt]

private theorem isWeylInv_of_lpEq {R : CommRingR} {n : Nat} {p q : LaurentPoly R n}
    (hpq : lpEq p q) (hq : IsWeylInv q) : IsWeylInv p := by
  intro w mu
  rw [hpq (weylAct w mu), hpq mu]
  exact hq w mu

private theorem isWeylInv_const_mul {R : CommRingR} {n : Nat} (c : R.Carrier)
    (p : LaurentPoly R n) (hp : IsWeylInv p) :
    IsWeylInv (lpMul (lpConst R n c) p) := by
  intro w mu
  rw [lpMul_const_left, lpMul_const_left, hp w mu]

private theorem twoRhoPair_const (n : Nat) (c : Int) :
    twoRhoPair (fun _ : Fin n => c) = 0 := by
  dsimp only [twoRhoPair]
  have hsum : intListSum ((List.finRange n).map fun i => ((Int.ofNat n - 1) - 2 * Int.ofNat i.val) * c) =
      intListSum ((List.finRange n).map fun i => (Int.ofNat n - 1) - 2 * Int.ofNat i.val) * c := by
    have hmul : ∀ (l : List (Fin n)) (f : Fin n → Int),
        intListSum (l.map fun i => f i * c) = intListSum (l.map f) * c := by
      intro l f
      induction l with
      | nil => simp [intListSum]
      | cons x xs ih => simp only [List.map_cons, intListSum, ih, Int.add_mul]
    exact hmul (List.finRange n) _
  rw [hsum]
  have hzero : intListSum ((List.finRange n).map fun i => (Int.ofNat n - 1) - 2 * Int.ofNat i.val) = 0 := by
    have hgen : ∀ m : Nat,
        intListSum ((List.finRange m).map fun i => (Int.ofNat m - 1) - 2 * Int.ofNat i.val) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.finRange_succ_last, List.map_append, intListSum_append, List.map_cons, List.map_nil,
            intListSum, List.map_map]
        have hstep : intListSum ((List.finRange m).map fun i =>
            ((Int.ofNat (m + 1) - 1) - 2 * Int.ofNat (Fin.castSucc i).val)) =
            intListSum ((List.finRange m).map fun i => (Int.ofNat m - 1) - 2 * Int.ofNat i.val) +
            Int.ofNat m := by
          have hones : intListSum ((List.finRange m).map fun _ : Fin m => (1 : Int)) = Int.ofNat m := by
            have hl : ∀ l : List (Fin m), intListSum (l.map fun _ => (1 : Int)) = Int.ofNat l.length := by
              intro l; induction l with | nil => rfl | cons _ _ ihl => simp only [List.map_cons, intListSum, ihl, List.length_cons, Int.ofNat_eq_natCast]; omega
            rw [hl, List.length_finRange]
          rw [← hones, ← intListSum_map_add]
          apply intListSum_map_congr
          intro i _
          simp only [Fin.val_castSucc]
          have hsucc : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
          rw [hsucc]
          omega
        dsimp only [Function.comp_def]
        rw [hstep, ih]
        simp only [Fin.val_last, intListSum, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]; omega
    exact hgen n
  rw [hzero, Int.zero_mul]

private theorem satake_detInv_eq (R : CommRingR) (qhalf qhalf_inv : R.Carrier) (n : Nat) :
    lpEq (satakeTransform R qhalf qhalf_inv (detInv R n)) (detInv R n) := by
  intro mu
  dsimp only [satakeTransform, detInv]
  cases h : weightEqBool mu (fun _ => -1) with
  | false => simp [ring_mul_zero]
  | true =>
    have heq := (weightEqBool_iff mu (fun _ => -1)).mp h
    subst heq
    dsimp only [deltaBHalf]
    rw [twoRhoPair_const n (-1)]
    simp [ringZPow, ringPow, R.one_mul]

private theorem detInv_isWeylInv (R : CommRingR) (n : Nat) : IsWeylInv (detInv R n) := by
  intro w mu
  dsimp only [detInv]
  have heq : weightEqBool (weylAct w mu) (fun _ => -1) = weightEqBool mu (fun _ => -1) := by
    apply Bool.eq_iff_iff.mpr
    rw [weightEqBool_iff, weightEqBool_iff]
    constructor
    · intro h; funext i
      have := congrFun h (w.toFun i)
      dsimp only [weylAct] at this
      rw [w.left_inv] at this; exact this
    · intro h; subst h; rfl
  rw [heq]

private theorem satake_Tn_mul_detInv (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) (n : Nat) :
    lpEq (lpMul (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n n))
          (satakeTransform R qhalf qhalf_inv (detInv R n)))
      (lpConst R n R.one) := by
  have hTn : lpEq (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n n))
      (elemSym R n n) := by
    intro mu
    rw [satake_fundamentalHeckeTk R qhalf qhalf_inv hq n n mu, lpMul_const_left]
    rw [Nat.sub_self, Nat.mul_zero, ringPow, R.one_mul]
  have h1 := lpMul_congr hTn (satake_detInv_eq R qhalf qhalf_inv n)
  intro mu
  rw [h1 mu, lpMul_comm (elemSym R n n) (detInv R n) mu]
  dsimp only [lpMul, detInv]
  simp only [List.map_cons, List.map_nil, ringSum]
  have hself : weightEqBool (fun _ : Fin n => (-1 : Int)) (fun _ => -1) = true :=
    (weightEqBool_iff _ _).mpr rfl
  rw [hself, if_pos rfl, R.one_mul, ring_add_zero]
  dsimp only [elemSym, lpConst]
  have hcond : (isZeroOneWeight (weightSub mu (fun _ => -1)) &&
      decide (weightOnesCount (weightSub mu (fun _ => -1)) = n)) =
      weightEqBool mu (weightZero n) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, weightEqBool_iff]
    constructor
    · rintro ⟨_, hcnt_dec⟩
      have hcnt : weightOnesCount (weightSub mu (fun _ => -1)) = n := of_decide_eq_true hcnt_dec
      have hall1 : ∀ i : Fin n, weightSub mu (fun _ => -1) i = 1 := by
        have hflt : ((List.finRange n).filter fun i => decide (weightSub mu (fun _ => -1) i = 1)).length =
            (List.finRange n).length := by
          rw [List.length_finRange]; exact hcnt
        have hall : ∀ (l : List (Fin n)) (p : Fin n → Bool),
            (l.filter p).length = l.length → ∀ x ∈ l, p x = true := by
          intro l p
          induction l with
          | nil => intro _ _ hx; exact absurd hx List.not_mem_nil
          | cons x xs ih =>
            intro hlen y hy
            cases hpx : p x with
            | true =>
              simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons] at hlen
              cases List.mem_cons.mp hy with
              | inl hyx => subst hyx; exact hpx
              | inr hyxs => exact ih (Nat.succ.inj hlen) y hyxs
            | false =>
              simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
              have hle := List.length_filter_le p xs
              omega
        intro i
        exact of_decide_eq_true (hall (List.finRange n) _ hflt i (List.mem_finRange i))
      funext i
      have hi := hall1 i
      dsimp only [weightSub, weightZero] at hi ⊢
      omega
    · intro hmu0
      subst hmu0
      have hsub1 : weightSub (weightZero n) (fun _ => -1) = fun _ => 1 := by
        funext i; dsimp only [weightSub, weightZero]; omega
      rw [hsub1]
      refine ⟨List.all_eq_true.mpr fun _ _ => decide_eq_true (Or.inr rfl), decide_eq_true ?_⟩
      dsimp only [weightOnesCount]
      have hflt : ((List.finRange n).filter fun _ : Fin n => decide ((1 : Int) = 1)) = List.finRange n := by
        apply List.filter_eq_self.mpr; intro _ _; rfl
      rw [hflt, List.length_finRange]
  rw [hcond]

/-! ### Part 4: Proof of Theorem Part (3) — Fundamental Theorem of Symmetric Laurent Polynomials -/

private def lpPow {R : CommRingR} {n : Nat} (p : LaurentPoly R n) : Nat → LaurentPoly R n
  | 0 => lpConst R n R.one
  | m + 1 => lpMul p (lpPow p m)

private theorem inSubalg_pow {R : CommRingR} {n : Nat} {gens : List (LaurentPoly R n)}
    {p : LaurentPoly R n} (hp : InSubalg R n gens p) (m : Nat) :
    InSubalg R n gens (lpPow p m) := by
  induction m with
  | zero => exact InSubalg.const R.one _ (fun _ => rfl)
  | succ m ih => exact InSubalg.mul hp ih (fun _ => rfl)

private theorem elemSym_in_satakeGens (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) (elemSym R n k) := by
  let j : Fin n := ⟨k - 1, by omega⟩
  have hgen_mem : satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n k) ∈
      fundamentalSatakeGens R qhalf qhalf_inv n := by
    dsimp only [fundamentalSatakeGens]
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
    have hj : j.val + 1 = k := by dsimp only [j]; omega
    rw [hj]
  have hgen : InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n)
      (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n k)) :=
    InSubalg.gen _ hgen_mem _ (fun _ => rfl)
  have hconst : InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n)
      (lpConst R n (ringPow R qhalf_inv (k * (n - k)))) :=
    InSubalg.const _ _ (fun _ => rfl)
  refine InSubalg.mul hconst hgen ?_
  intro mu
  rw [lpMul_const_left, satake_fundamentalHeckeTk R qhalf qhalf_inv hq n k mu, lpMul_const_left,
      ← R.mul_assoc, R.mul_comm (ringPow R qhalf_inv _), ringPow_inv_cancel R qhalf qhalf_inv hq,
      R.one_mul]

private theorem detInv_in_satakeGens (R : CommRingR) (qhalf qhalf_inv : R.Carrier) (n : Nat) :
    InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) (detInv R n) := by
  refine InSubalg.gen (satakeTransform R qhalf qhalf_inv (detInv R n)) List.mem_cons_self _ ?_
  intro mu
  exact (satake_detInv_eq R qhalf qhalf_inv n mu).symm

private theorem isWeylInv_add {R : CommRingR} {n : Nat} {p q : LaurentPoly R n}
    (hp : IsWeylInv p) (hq : IsWeylInv q) : IsWeylInv (lpAdd p q) := by
  intro w mu
  dsimp only [lpAdd]
  rw [hp w mu, hq w mu]

private theorem isWeylInv_mul {R : CommRingR} {n : Nat} {p q : LaurentPoly R n}
    (hp : IsWeylInv p) (hq : IsWeylInv q) : IsWeylInv (lpMul p q) := by
  intro w mu
  dsimp only [lpMul]
  let wInv : WeylPerm n :=
    { toFun := w.invFun, invFun := w.toFun, left_inv := w.right_inv, right_inv := w.left_inv }
  have hbij : ∀ (l : List (Weight n)), l.Nodup → (l.map fun a => weylAct w a).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
      refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
      have haa' : a' = a := by
        funext i
        have := congrFun heq (w.toFun i)
        dsimp only [weylAct] at this
        rw [w.left_inv] at this; exact this
      exact ha (haa' ▸ ha')
  have h1 : ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub (weylAct w mu) a))) =
      ringSum R ((p.supp.map fun a => weylAct w a).map fun a =>
        R.mul (p.coeff a) (q.coeff (weightSub (weylAct w mu) a))) := by
    apply ringSum_nodup_subset R p.supp (p.supp.map fun a => weylAct w a)
      p.supp_nodup (hbij p.supp p.supp_nodup)
    · intro a hne
      apply p.supp_spec; intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
    · intro a hne
      have hpa : p.coeff (weylAct wInv a) ≠ R.zero := by
        intro h0
        have := hp wInv a
        rw [this] at h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
      refine List.mem_map.mpr ⟨weylAct wInv a, p.supp_spec _ hpa, ?_⟩
      funext i; dsimp only [weylAct, wInv]; rw [w.right_inv]
  rw [h1, List.map_map]
  apply ringSum_map_congr
  intro a _
  dsimp only [Function.comp_def]
  have hsub : weightSub (weylAct w mu) (weylAct w a) = weylAct w (weightSub mu a) := by
    funext i; rfl
  rw [hsub, hp w a, hq w (weightSub mu a)]

private theorem lpMul_elemSym_n {R : CommRingR} {n : Nat} (p : LaurentPoly R n) (mu : Weight n) :
    (lpMul p (elemSym R n n)).coeff mu = p.coeff (weightSub mu (fun _ => 1)) := by
  rw [lpMul_comm p (elemSym R n n) mu]
  dsimp only [lpMul]
  have h1 : ringSum R ((elemSym R n n).supp.map fun a =>
      R.mul ((elemSym R n n).coeff a) (p.coeff (weightSub mu a))) =
      ringSum R ([(fun _ : Fin n => (1 : Int))].map fun a =>
      R.mul ((elemSym R n n).coeff a) (p.coeff (weightSub mu a))) := by
    apply ringSum_nodup_subset R (elemSym R n n).supp [fun _ => 1]
      (elemSym R n n).supp_nodup (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    · intro a hne
      apply (elemSym R n n).supp_spec
      intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
    · intro a hne
      have hc : (elemSym R n n).coeff a ≠ R.zero := by
        intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
      dsimp only [elemSym] at hc
      have hcond : (isZeroOneWeight a && decide (weightOnesCount a = n)) = true := by
        cases hq : (isZeroOneWeight a && decide (weightOnesCount a = n))
        · rw [hq] at hc; exact absurd rfl hc
        · rfl
      have hcnt : weightOnesCount a = n := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond |>.2)
      have hall : ∀ (l : List (Fin n)) (pr : Fin n → Bool),
          (l.filter pr).length = l.length → ∀ x ∈ l, pr x = true := by
        intro l pr
        induction l with
        | nil => intro _ _ hx; exact absurd hx List.not_mem_nil
        | cons x xs ih =>
          intro hlen y hy
          cases hpx : pr x with
          | true =>
            simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons] at hlen
            cases List.mem_cons.mp hy with
            | inl hyx => subst hyx; exact hpx
            | inr hyxs => exact ih (Nat.succ.inj hlen) y hyxs
          | false =>
            simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
            have hle := List.length_filter_le pr xs
            omega
      have ha1 : a = fun _ => 1 := by
        funext i
        have hlen : ((List.finRange n).filter fun j => decide (a j = 1)).length = (List.finRange n).length := by
          rw [List.length_finRange]; exact hcnt
        exact of_decide_eq_true (hall (List.finRange n) _ hlen i (List.mem_finRange i))
      rw [ha1]; exact List.mem_cons_self
  rw [h1]; simp only [List.map_cons, List.map_nil, ringSum, ring_add_zero]
  have h1c : (elemSym R n n).coeff (fun _ => 1) = R.one := by
    dsimp only [elemSym]
    have h01 : isZeroOneWeight (fun _ : Fin n => (1 : Int)) = true :=
      List.all_eq_true.mpr fun _ _ => decide_eq_true (Or.inr rfl)
    have hcnt : weightOnesCount (fun _ : Fin n => (1 : Int)) = n := by
      dsimp only [weightOnesCount]
      have hflt : ((List.finRange n).filter fun _ : Fin n => decide ((1 : Int) = 1)) = List.finRange n :=
        List.filter_eq_self.mpr fun _ _ => rfl
      rw [hflt, List.length_finRange]
    rw [h01, decide_eq_true hcnt]; rfl
  rw [h1c, R.one_mul]

private theorem lpMul_elemSym_n_pow {R : CommRingR} {n : Nat} (p : LaurentPoly R n)
    (M : Nat) (mu : Weight n) :
    (lpMul p (lpPow (elemSym R n n) M)).coeff mu = p.coeff (fun i => mu i - Int.ofNat M) := by
  induction M generalizing p mu with
  | zero =>
    rw [lpPow, lpMul_comm, lpMul_const_left, R.one_mul]
    have h : (fun i : Fin n => mu i - Int.ofNat 0) = mu := by funext i; simp only [Int.ofNat_eq_natCast]; omega
    rw [h]
  | succ M ih =>
    rw [lpPow, ← lpMul_assoc p (elemSym R n n) (lpPow (elemSym R n n) M) mu]
    rw [ih (lpMul p (elemSym R n n)) mu, lpMul_elemSym_n]
    have h : weightSub (fun i => mu i - Int.ofNat M) (fun _ => 1) =
        fun i => mu i - Int.ofNat (M + 1) := by
      funext i; dsimp only [weightSub]; simp only [Int.ofNat_eq_natCast]; omega
    rw [h]

private theorem lpMul_detInv {R : CommRingR} {n : Nat} (p : LaurentPoly R n) (mu : Weight n) :
    (lpMul p (detInv R n)).coeff mu = p.coeff (fun i => mu i + 1) := by
  rw [lpMul_comm p (detInv R n) mu]
  dsimp only [lpMul, detInv]
  simp only [List.map_cons, List.map_nil, ringSum]
  have hself : weightEqBool (fun _ : Fin n => (-1 : Int)) (fun _ => -1) = true :=
    (weightEqBool_iff _ _).mpr rfl
  rw [hself, if_pos rfl, R.one_mul, ring_add_zero]
  have h : weightSub mu (fun _ => -1) = fun i => mu i + 1 := by
    funext i; dsimp only [weightSub]; omega
  rw [h]

private theorem lpMul_detInv_pow {R : CommRingR} {n : Nat} (p : LaurentPoly R n)
    (M : Nat) (mu : Weight n) :
    (lpMul p (lpPow (detInv R n) M)).coeff mu = p.coeff (fun i => mu i + Int.ofNat M) := by
  induction M generalizing p mu with
  | zero =>
    rw [lpPow, lpMul_comm, lpMul_const_left, R.one_mul]
    have h : (fun i : Fin n => mu i + Int.ofNat 0) = mu := by funext i; simp only [Int.ofNat_eq_natCast]; omega
    rw [h]
  | succ M ih =>
    rw [lpPow, ← lpMul_assoc p (detInv R n) (lpPow (detInv R n) M) mu]
    rw [ih (lpMul p (detInv R n)) mu, lpMul_detInv]
    have h : (fun i => (mu i + Int.ofNat M) + 1) = fun i => mu i + Int.ofNat (M + 1) := by
      funext i; simp only [Int.ofNat_eq_natCast]; omega
    rw [h]

/-- Base-`(D + 1)` lexicographic encoding of weights in `[0, D]^n`. -/
private def weightCode {n : Nat} (D : Nat) (mu : Weight n) : Nat :=
  ((List.finRange n).map fun i => (mu i).toNat * (D + 1) ^ (n - 1 - i.val)).foldr Nat.add 0

private theorem weightCode_lt_of_first_diff {n : Nat} (D : Nat) (mu nu : Weight n)
    (hmu : ∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ Int.ofNat D)
    (hnu : ∀ i : Fin n, 0 ≤ nu i ∧ nu i ≤ Int.ofNat D)
    (k : Fin n)
    (hpre : ∀ i : Fin n, i.val < k.val → mu i = nu i)
    (hlt : mu k < nu k) :
    weightCode D mu < weightCode D nu := by
  have hgen : ∀ (m : Nat) (a b : Fin m → Nat),
      (∀ i, a i ≤ D) → (∀ i, b i ≤ D) →
      ∀ (j : Fin m), (∀ i : Fin m, i.val < j.val → a i = b i) → a j < b j →
      ((List.finRange m).map fun i => a i * (D + 1) ^ (m - 1 - i.val)).foldr Nat.add 0 <
        ((List.finRange m).map fun i => b i * (D + 1) ^ (m - 1 - i.val)).foldr Nat.add 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ j; exact Fin.elim0 j
    | succ m ih =>
      intro a b ha hb j hpre' hlt'
      have hbound : ∀ (c : Fin m → Nat), (∀ i, c i ≤ D) →
          ((List.finRange m).map fun i => c i * (D + 1) ^ (m - 1 - i.val)).foldr Nat.add 0 < (D + 1) ^ m := by
        intro c hc
        clear ih a b ha hb j hpre' hlt'
        induction m with
        | zero => simp [List.finRange]
        | succ m' ihm' =>
          rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]
          have h0 : c ⟨0, Nat.zero_lt_succ m'⟩ ≤ D := hc ⟨0, Nat.zero_lt_succ m'⟩
          have htail : ((List.finRange m').map fun i =>
              c i.succ * (D + 1) ^ (m' - 1 - i.val)).foldr Nat.add 0 < (D + 1) ^ m' :=
            ihm' (fun i => c i.succ) (fun i => hc i.succ)
          have hcongr : ((List.finRange m').map fun i =>
              c i.succ * (D + 1) ^ (m' + 1 - 1 - i.succ.val)).foldr Nat.add 0 =
              ((List.finRange m').map fun i =>
              c i.succ * (D + 1) ^ (m' - 1 - i.val)).foldr Nat.add 0 := by
            apply natFoldAdd_map_congr; intro i _
            have : m' + 1 - 1 - i.succ.val = m' - 1 - i.val := by simp [Fin.val_succ]; omega
            rw [this]
          dsimp only [Function.comp_def]
          rw [hcongr]
          have hexp : m' + 1 - 1 - (0 : Fin (m' + 1)).val = m' := by simp
          rw [hexp, Nat.pow_succ']
          have hmul : c 0 * (D + 1) ^ m' ≤ D * (D + 1) ^ m' :=
            Nat.mul_le_mul_right _ (hc 0)
          have hadd : D * (D + 1) ^ m' + (D + 1) ^ m' = (D + 1) * (D + 1) ^ m' := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [nat_add_eq]; omega
      simp only [List.finRange_succ, List.map_cons, List.foldr_cons, nat_add_eq, List.map_map]
      dsimp only [Function.comp_def]
      have hcongr_a : ((List.finRange m).map fun i =>
          a i.succ * (D + 1) ^ (m + 1 - 1 - i.succ.val)).foldr Nat.add 0 =
          ((List.finRange m).map fun i => a i.succ * (D + 1) ^ (m - 1 - i.val)).foldr Nat.add 0 := by
        apply natFoldAdd_map_congr; intro i _
        have : m + 1 - 1 - i.succ.val = m - 1 - i.val := by simp [Fin.val_succ]; omega
        rw [this]
      have hcongr_b : ((List.finRange m).map fun i =>
          b i.succ * (D + 1) ^ (m + 1 - 1 - i.succ.val)).foldr Nat.add 0 =
          ((List.finRange m).map fun i => b i.succ * (D + 1) ^ (m - 1 - i.val)).foldr Nat.add 0 := by
        apply natFoldAdd_map_congr; intro i _
        have : m + 1 - 1 - i.succ.val = m - 1 - i.val := by simp [Fin.val_succ]; omega
        rw [this]
      rw [hcongr_a, hcongr_b]
      have hexp0 : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
      rw [hexp0]
      cases hj0 : j.val with
      | zero =>
        have hj : j = 0 := Fin.ext hj0
        subst hj
        have htail_a := hbound (fun i => a i.succ) (fun i => ha i.succ)
        have hstep : (a 0 + 1) * (D + 1) ^ m ≤ b 0 * (D + 1) ^ m :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt')
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      | succ j' =>
        have heq0 : a 0 = b 0 := hpre' 0 (by simp [hj0])
        rw [heq0]
        have hj'lt : j' < m := by have := j.isLt; omega
        have hrec := ih (fun i => a i.succ) (fun i => b i.succ)
          (fun i => ha i.succ) (fun i => hb i.succ) ⟨j', hj'lt⟩
          (fun i hi => hpre' i.succ (by simp [Fin.val_succ, hj0]; exact hi))
          (by
            have : (⟨j', hj'lt⟩ : Fin m).succ = j := Fin.ext (by simp [hj0])
            rw [this]; exact hlt')
        omega
  exact hgen n (fun i => (mu i).toNat) (fun i => (nu i).toNat)
    (fun i => by have := hmu i; simp only [Int.ofNat_eq_natCast] at this; omega)
    (fun i => by have := hnu i; simp only [Int.ofNat_eq_natCast] at this; omega)
    k
    (fun i hi => by rw [hpre i hi])
    (by have := hmu k; have := hnu k; omega)

private theorem weightCode_le_of_lex {n : Nat} (D : Nat) (mu nu : Weight n)
    (hmu : ∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ Int.ofNat D)
    (hnu : ∀ i : Fin n, 0 ≤ nu i ∧ nu i ≤ Int.ofNat D)
    (hne : mu ≠ nu) :
    weightCode D mu < weightCode D nu ∨ weightCode D nu < weightCode D mu := by
  have hex : ∃ k : Fin n, mu k ≠ nu k ∧ ∀ i : Fin n, i.val < k.val → mu i = nu i := by
    have hfind : ∀ m : Nat, m ≤ n →
        (∃ i : Fin n, i.val < m ∧ mu i ≠ nu i) →
        ∃ k : Fin n, mu k ≠ nu k ∧ ∀ i : Fin n, i.val < k.val → mu i = nu i := by
      intro m
      induction m with
      | zero => rintro _ ⟨i, hi, _⟩; omega
      | succ m ih =>
        intro hm ⟨i, hi, hne_i⟩
        by_cases hprev : ∃ j : Fin n, j.val < m ∧ mu j ≠ nu j
        · exact ih (by omega) hprev
        · refine ⟨⟨m, by omega⟩, ?_, ?_⟩
          · have him : i = ⟨m, by omega⟩ := Fin.ext (by
              show i.val = m
              apply Classical.byContradiction; intro hne_val
              exact hprev ⟨i, by omega, hne_i⟩)
            rw [← him]; exact hne_i
          · intro j hj
            apply Classical.byContradiction; intro hnej
            exact hprev ⟨j, hj, hnej⟩
    have hex0 : ∃ i : Fin n, i.val < n ∧ mu i ≠ nu i := by
      apply Classical.byContradiction; intro hall
      apply hne
      funext i
      apply Classical.byContradiction; intro hnei
      exact hall ⟨i, i.isLt, hnei⟩
    exact hfind n (Nat.le_refl n) hex0
  rcases hex with ⟨k, hnek, hpre⟩
  by_cases hlt : mu k < nu k
  · exact Or.inl (weightCode_lt_of_first_diff D mu nu hmu hnu k hpre hlt)
  · exact Or.inr (weightCode_lt_of_first_diff D nu mu hnu hmu k (fun i hi => (hpre i hi).symm) (by omega))

private def swapPerm {n : Nat} (i j : Fin n) : WeylPerm n where
  toFun := fun x => if x = i then j else if x = j then i else x
  invFun := fun x => if x = i then j else if x = j then i else x
  left_inv := fun x => by
    by_cases hxi : x = i
    · subst hxi
      by_cases hij : j = x
      · subst hij; simp
      · simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]
  right_inv := fun x => by
    by_cases hxi : x = i
    · subst hxi
      by_cases hij : j = x
      · subst hij; simp
      · simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]

private def fundWeight (n k : Nat) : Weight n :=
  fun i => if i.val < k then 1 else 0

private theorem elemSym_leading {R : CommRingR} {n k : Nat} (hkn : k ≤ n) :
    (elemSym R n k).coeff (fundWeight n k) = R.one ∧
    ∀ mu : Weight n, (elemSym R n k).coeff mu ≠ R.zero →
      (∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ 1) ∧
      (mu = fundWeight n k ∨
        ∃ j : Fin n, (∀ i : Fin n, i.val < j.val → mu i = fundWeight n k i) ∧ mu j < fundWeight n k j) := by
  constructor
  · dsimp only [elemSym, fundWeight]
    have h01 : isZeroOneWeight (fun i : Fin n => if i.val < k then (1 : Int) else 0) = true :=
      List.all_eq_true.mpr fun i _ => by
        by_cases hi : i.val < k <;> simp [hi]
    have hcnt : weightOnesCount (fun i : Fin n => if i.val < k then (1 : Int) else 0) = k := by
      dsimp only [weightOnesCount]
      have hgen : ∀ (m r : Nat), r ≤ m →
          ((List.finRange m).filter fun i => decide ((if i.val < r then (1 : Int) else 0) = 1)).length = r := by
        intro m
        induction m with
        | zero => intro r hr; have hrz : r = 0 := (by omega); rw [hrz, List.finRange_zero]; rfl
        | succ m ih =>
          intro r hr
          rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          have hmap : ((List.finRange m).map Fin.castSucc).filter
              (fun i => decide ((if i.val < r then (1 : Int) else 0) = 1)) =
              ((List.finRange m).filter fun i => decide ((if i.val < r then (1 : Int) else 0) = 1)).map Fin.castSucc := by
            rw [List.filter_map]; rfl
          rw [hmap, List.length_map]
          by_cases hrm : r ≤ m
          · rw [ih r hrm]
            have hnot : ¬((Fin.last m).val < r) := by simp [Fin.last]; omega
            rw [if_neg hnot]; rfl
          · have hreq : r = m + 1 := by omega
            subst hreq
            have hall : ((List.finRange m).filter fun i =>
                decide ((if i.val < m + 1 then (1 : Int) else 0) = 1)) = List.finRange m :=
              List.filter_eq_self.mpr fun i _ => by
                have := i.isLt; have hlt : i.val < m + 1 := (by omega); rw [if_pos hlt]; rfl
            rw [hall, List.length_finRange]
            have hlt : (Fin.last m).val < m + 1 := by simp [Fin.last]
            rw [if_pos hlt]; rfl
      exact hgen n k hkn
    change (if (isZeroOneWeight (fun i : Fin n => if i.val < k then (1 : Int) else 0) &&
        decide (weightOnesCount (fun i : Fin n => if i.val < k then (1 : Int) else 0) = k)) = true then R.one else R.zero) = R.one
    rw [h01, decide_eq_true hcnt]; rfl
  · intro mu hne
    dsimp only [elemSym] at hne
    have hcond : (isZeroOneWeight mu && decide (weightOnesCount mu = k)) = true := by
      cases hq : (isZeroOneWeight mu && decide (weightOnesCount mu = k))
      · rw [hq] at hne; exact absurd rfl hne
      · rfl
    rcases (Bool.and_eq_true _ _).mp hcond with ⟨h01, hk_dec⟩
    have hmu01 : ∀ i : Fin n, mu i = 0 ∨ mu i = 1 :=
      fun i => of_decide_eq_true (List.all_eq_true.mp h01 i (List.mem_finRange i))
    have hk : weightOnesCount mu = k := of_decide_eq_true hk_dec
    refine ⟨fun i => by cases hmu01 i with | inl h => omega | inr h => omega, ?_⟩
    by_cases heq : mu = fundWeight n k
    · exact Or.inl heq
    · right
      -- Find first index where mu and fundWeight n k differ
      have hfind : ∀ m : Nat, m ≤ n →
          (∃ i : Fin n, i.val < m ∧ mu i ≠ fundWeight n k i) →
          ∃ j : Fin n, mu j ≠ fundWeight n k j ∧ ∀ i : Fin n, i.val < j.val → mu i = fundWeight n k i := by
        intro m
        induction m with
        | zero => rintro _ ⟨i, hi, _⟩; omega
        | succ m ih =>
          intro hm ⟨i, hi, hne_i⟩
          by_cases hprev : ∃ j : Fin n, j.val < m ∧ mu j ≠ fundWeight n k j
          · exact ih (by omega) hprev
          · refine ⟨⟨m, by omega⟩, ?_, ?_⟩
            · have him : i = ⟨m, by omega⟩ := Fin.ext (by
                show i.val = m
                apply Classical.byContradiction; intro hnv; exact hprev ⟨i, by omega, hne_i⟩)
              rw [← him]; exact hne_i
            · intro j hj; apply Classical.byContradiction; intro hnj; exact hprev ⟨j, hj, hnj⟩
      have hex0 : ∃ i : Fin n, i.val < n ∧ mu i ≠ fundWeight n k i := by
        apply Classical.byContradiction; intro hall; apply heq; funext i; apply Classical.byContradiction; intro hni; exact hall ⟨i, i.isLt, hni⟩
      rcases hfind n (Nat.le_refl n) hex0 with ⟨j, hnej, hpre⟩
      refine ⟨j, hpre, ?_⟩
      by_cases hjk : j.val < k
      · dsimp only [fundWeight] at hnej ⊢
        rw [if_pos hjk] at hnej ⊢
        cases hmu01 j with
        | inl h0 => omega
        | inr h1 => exact absurd h1 hnej
      · -- If j.val ≥ k, then mu i = 1 for all i < k, AND mu j = 1, so weightOnesCount mu ≥ k + 1, contradiction!
        dsimp only [fundWeight] at hnej
        rw [if_neg hjk] at hnej
        have hmuj1 : mu j = 1 := by
          cases hmu01 j with
          | inl h0 => exact absurd h0 hnej
          | inr h1 => exact h1
        have hgt : k + 1 ≤ weightOnesCount mu := by
          dsimp only [weightOnesCount]
          rw [filter_length_eq_fold]
          have hle_sum : ∀ (l : List (Fin n)) (f g : Fin n → Nat),
              (∀ x ∈ l, f x ≤ g x) →
              (l.map f).foldr Nat.add 0 ≤ (l.map g).foldr Nat.add 0 := by
            intro l f g hfg
            induction l with
            | nil => exact Nat.le_refl 0
            | cons x xs ih =>
              simp only [List.map_cons, List.foldr_cons]
              exact Nat.add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))
          let g : Fin n → Nat := fun i => if decide (i.val < k ∨ i = j) then 1 else 0
          have h1 : ((List.finRange n).map g).foldr Nat.add 0 ≤
              ((List.finRange n).map fun i => if decide (mu i = 1) then 1 else 0).foldr Nat.add 0 := by
            apply hle_sum
            intro i _
            dsimp only [g]
            by_cases hi : i.val < k ∨ i = j
            · rw [decide_eq_true hi, if_pos rfl]
              have hmui1 : mu i = 1 := by
                cases hi with
                | inl hik =>
                  have := hpre i (by omega)
                  dsimp only [fundWeight] at this
                  rw [if_pos hik] at this; exact this
                | inr hij => subst hij; exact hmuj1
              rw [decide_eq_true hmui1]; exact Nat.le_refl 1
            · rw [decide_eq_false hi]; exact Nat.zero_le _
          have h2 : ((List.finRange n).map g).foldr Nat.add 0 = k + 1 := by
            have hsplit : ∀ i : Fin n,
                g i = (if decide (i.val < k) then 1 else 0) + (if decide (i = j) then 1 else 0) := by
              intro i
              dsimp only [g]
              by_cases hik : i.val < k
              · have hneij : i ≠ j := fun h => hjk (h ▸ hik)
                simp [hik, hneij]
              · by_cases hij : i = j
                · rw [decide_eq_true (Or.inr hij), decide_eq_false hik, decide_eq_true hij]; rfl
                · rw [decide_eq_false (by intro h; cases h with | inl h1 => exact hik h1 | inr h2 => exact hij h2),
                      decide_eq_false hik, decide_eq_false hij]; rfl
            rw [natFoldAdd_map_congr (List.finRange n) g _ (fun i _ => hsplit i), natFoldAdd_map_add]
            have ha : ((List.finRange n).map fun i => if decide (i.val < k) then 1 else 0).foldr Nat.add 0 = k := by
              rw [← filter_length_eq_fold]
              have hgen : ∀ (m r : Nat), r ≤ m →
                  ((List.finRange m).filter fun i => decide (i.val < r)).length = r := by
                intro m
                induction m with
                | zero => intro r hr; have hrz : r = 0 := (by omega); rw [hrz, List.finRange_zero]; rfl
                | succ m ih =>
                  intro r hr
                  rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
                  have hmap : ((List.finRange m).map Fin.castSucc).filter (fun i => decide (i.val < r)) =
                      ((List.finRange m).filter fun i => decide (i.val < r)).map Fin.castSucc := by
                    rw [List.filter_map]; rfl
                  rw [hmap, List.length_map]
                  by_cases hrm : r ≤ m
                  · rw [ih r hrm]
                    have hnot : ¬((Fin.last m).val < r) := by simp [Fin.last]; omega
                    rw [decide_eq_false hnot]; rfl
                  · have hreq : r = m + 1 := by omega
                    subst hreq
                    have hall : ((List.finRange m).filter fun i => decide (i.val < m + 1)) = List.finRange m :=
                      List.filter_eq_self.mpr fun i _ => decide_eq_true (by have := i.isLt; omega)
                    rw [hall, List.length_finRange]
                    have hlt : (Fin.last m).val < m + 1 := by simp [Fin.last]
                    rw [decide_eq_true hlt]; rfl
              exact hgen n k hkn
            have hb : ((List.finRange n).map fun i => if decide (i = j) then 1 else 0).foldr Nat.add 0 = 1 := by
              have hsingle : ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
                  (l.map fun i => if decide (i = j) then 1 else 0).foldr Nat.add 0 = 1 := by
                intro l hnd hmem
                induction l with
                | nil => exact absurd hmem List.not_mem_nil
                | cons x xs ih =>
                  rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
                  simp only [List.map_cons, List.foldr_cons]
                  cases List.mem_cons.mp hmem with
                  | inl hjx =>
                    subst hjx
                    simp only [decide_true]
                    have hrest : ∀ m : List (Fin n), j ∉ m →
                        (m.map fun i => if decide (i = j) then 1 else 0).foldr Nat.add 0 = 0 := by
                      intro m hm
                      induction m with
                      | nil => rfl
                      | cons y ys ihy =>
                        simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                        have hne : y ≠ j := fun h => hm (h ▸ List.mem_cons_self)
                        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                        exact ihy fun h => hm (List.mem_cons_of_mem y h)
                    rw [hrest xs hx_not]; rfl
                  | inr hjxs =>
                    have hne : x ≠ j := fun h => hx_not (h ▸ hjxs)
                    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, nat_add_eq, Nat.zero_add]
                    exact ih hnd_xs hjxs
              exact hsingle (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)
            rw [ha, hb]
          omega
        omega

private theorem lpMul_leading {R : CommRingR} {n : Nat} (D : Nat)
    (p q : LaurentPoly R n) (lp lq : Weight n)
    (hpl : ∀ i : Fin n, 0 ≤ lp i) (hql : ∀ i : Fin n, 0 ≤ lq i)
    (hsumD : ∀ i : Fin n, lp i + lq i ≤ Int.ofNat D)
    (hp_supp : ∀ mu, p.coeff mu ≠ R.zero →
      (∀ i, 0 ≤ mu i ∧ mu i ≤ lp i + (Int.ofNat D - (lp i + lq i))) ∧
      (mu = lp ∨ ∃ j : Fin n, (∀ i, i.val < j.val → mu i = lp i) ∧ mu j < lp j))
    (hq_supp : ∀ mu, q.coeff mu ≠ R.zero →
      (∀ i, 0 ≤ mu i ∧ mu i ≤ lq i + (Int.ofNat D - (lp i + lq i))) ∧
      (mu = lq ∨ ∃ j : Fin n, (∀ i, i.val < j.val → mu i = lq i) ∧ mu j < lq j))
    (hp_lead : p.coeff lp = R.one) (hq_lead : q.coeff lq = R.one) :
    (lpMul p q).coeff (weightAdd lp lq) = R.one ∧
    ∀ mu : Weight n, (lpMul p q).coeff mu ≠ R.zero →
      (∀ i : Fin n, 0 ≤ mu i) ∧
      (mu = weightAdd lp lq ∨
        ∃ j : Fin n, (∀ i, i.val < j.val → mu i = weightAdd lp lq i) ∧ mu j < weightAdd lp lq j) := by
  have hlex_add : ∀ (a b : Weight n),
      (a = lp ∨ ∃ j : Fin n, (∀ i, i.val < j.val → a i = lp i) ∧ a j < lp j) →
      (b = lq ∨ ∃ j : Fin n, (∀ i, i.val < j.val → b i = lq i) ∧ b j < lq j) →
      (weightAdd a b = weightAdd lp lq ∧ a = lp ∧ b = lq) ∨
      ∃ j : Fin n, (∀ i, i.val < j.val → weightAdd a b i = weightAdd lp lq i) ∧
        weightAdd a b j < weightAdd lp lq j := by
    intro a b ha hb
    cases ha with
    | inl hal =>
      subst hal
      cases hb with
      | inl hbl => subst hbl; exact Or.inl ⟨rfl, rfl, rfl⟩
      | inr hbr =>
        rcases hbr with ⟨j, hpre, hlt⟩
        right; refine ⟨j, fun i hi => by dsimp only [weightAdd]; rw [hpre i hi], ?_⟩
        dsimp only [weightAdd]; omega
    | inr har =>
      rcases har with ⟨ja, hprea, hlta⟩
      cases hb with
      | inl hbl =>
        subst hbl
        right; refine ⟨ja, fun i hi => by dsimp only [weightAdd]; rw [hprea i hi], ?_⟩
        dsimp only [weightAdd]; omega
      | inr hbr =>
        rcases hbr with ⟨jb, hpreb, hltb⟩
        right
        by_cases hj : ja.val < jb.val
        · refine ⟨ja, fun i hi => by dsimp only [weightAdd]; rw [hprea i hi, hpreb i (by omega)], ?_⟩
          have := hpreb ja hj
          dsimp only [weightAdd]; omega
        · by_cases hj2 : jb.val < ja.val
          · refine ⟨jb, fun i hi => by dsimp only [weightAdd]; rw [hprea i (by omega), hpreb i hi], ?_⟩
            have := hprea jb hj2
            dsimp only [weightAdd]; omega
          · have hjeq : ja = jb := Fin.ext (by omega)
            subst hjeq
            refine ⟨ja, fun i hi => by dsimp only [weightAdd]; rw [hprea i hi, hpreb i hi], ?_⟩
            dsimp only [weightAdd]; omega
  constructor
  · dsimp only [lpMul]
    have h1 : ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub (weightAdd lp lq) a))) =
        ringSum R ([lp].map fun a => R.mul (p.coeff a) (q.coeff (weightSub (weightAdd lp lq) a))) := by
      apply ringSum_nodup_subset R p.supp [lp] p.supp_nodup
        (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      · intro a hne
        apply p.supp_spec; intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
      · intro a hne
        have hpa : p.coeff a ≠ R.zero := fun h0 => hne (by rw [h0, ring_zero_mul])
        have hqb : q.coeff (weightSub (weightAdd lp lq) a) ≠ R.zero :=
          fun h0 => hne (by rw [h0, ring_mul_zero])
        have hsum_eq : weightAdd a (weightSub (weightAdd lp lq) a) = weightAdd lp lq := by
          funext i; dsimp only [weightAdd, weightSub]; omega
        cases hlex_add a (weightSub (weightAdd lp lq) a) (hp_supp a hpa).2 (hq_supp _ hqb).2 with
        | inl h => rw [h.2.1]; exact List.mem_cons_self
        | inr h =>
          rcases h with ⟨j, _, hlt⟩
          rw [hsum_eq] at hlt; omega
    rw [h1]; simp only [List.map_cons, List.map_nil, ringSum, ring_add_zero]
    have hsub : weightSub (weightAdd lp lq) lp = lq := by
      funext i; dsimp only [weightAdd, weightSub]; omega
    rw [hsub, hp_lead, hq_lead, R.one_mul]
  · intro mu hne
    dsimp only [lpMul] at hne
    have hex : ∀ l : List (Weight n),
        ringSum R (l.map fun a => R.mul (p.coeff a) (q.coeff (weightSub mu a))) ≠ R.zero →
        ∃ a, p.coeff a ≠ R.zero ∧ q.coeff (weightSub mu a) ≠ R.zero := by
      intro l
      induction l with
      | nil => intro h0; exact absurd rfl h0
      | cons a as ih =>
        intro h
        by_cases ha : p.coeff a = R.zero
        · dsimp only [List.map, ringSum] at h; rw [ha, ring_zero_mul, R.zero_add] at h; exact ih h
        · by_cases hb : q.coeff (weightSub mu a) = R.zero
          · dsimp only [List.map, ringSum] at h; rw [hb, ring_mul_zero, R.zero_add] at h; exact ih h
          · exact ⟨a, ha, hb⟩
    rcases hex p.supp hne with ⟨a, hpa, hqb⟩
    have hmu_eq : mu = weightAdd a (weightSub mu a) := by
      funext i; dsimp only [weightAdd, weightSub]; omega
    rw [hmu_eq]
    refine ⟨fun i => by
      have ha0 := (hp_supp a hpa).1 i |>.1
      have hb0 := (hq_supp (weightSub mu a) hqb).1 i |>.1
      dsimp only [weightAdd]; omega, ?_⟩
    cases hlex_add a (weightSub mu a) (hp_supp a hpa).2 (hq_supp _ hqb).2 with
    | inl h => exact Or.inl h.1
    | inr h => exact Or.inr h

private theorem elemProd_exists (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) {n : Nat} (D : Nat) (lam : Weight n)
    (hdom : IsDom lam) (hnn : ∀ i : Fin n, 0 ≤ lam i) (hleD : ∀ i : Fin n, lam i ≤ Int.ofNat D) :
    ∃ Q : LaurentPoly R n,
      InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) Q ∧
      IsWeylInv Q ∧
      Q.coeff lam = R.one ∧
      ∀ mu : Weight n, Q.coeff mu ≠ R.zero →
        (∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ Int.ofNat D) ∧
        (mu = lam ∨
          ∃ j : Fin n, (∀ i, i.val < j.val → mu i = lam i) ∧ mu j < lam j) := by
  -- Build Q as product over k = 1..n of (elemSym R n k)^{d_k}
  -- First prove helper: given `Q0` with leading weight `nu`, multiplying by `elemSym R n k`
  -- shifts leading weight to `nu + fundWeight n k` and increases each coordinate bound by 1.
  have hstep : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) (B0 : Nat)
      (Q0 : LaurentPoly R n) (nu : Weight n),
      InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) Q0 →
      IsWeylInv Q0 →
      Q0.coeff nu = R.one →
      (∀ i, 0 ≤ nu i ∧ nu i ≤ Int.ofNat B0) →
      (∀ mu, Q0.coeff mu ≠ R.zero →
        (∀ i, 0 ≤ mu i ∧ mu i ≤ Int.ofNat B0) ∧
        (mu = nu ∨ ∃ j : Fin n, (∀ i, i.val < j.val → mu i = nu i) ∧ mu j < nu j)) →
      ∃ Q1 : LaurentPoly R n,
        InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) Q1 ∧
        IsWeylInv Q1 ∧
        Q1.coeff (weightAdd nu (fundWeight n k)) = R.one ∧
        (∀ mu, Q1.coeff mu ≠ R.zero →
          (∀ i, 0 ≤ mu i ∧ mu i ≤ Int.ofNat (B0 + 1)) ∧
          (mu = weightAdd nu (fundWeight n k) ∨
            ∃ j : Fin n, (∀ i, i.val < j.val → mu i = weightAdd nu (fundWeight n k) i) ∧
              mu j < weightAdd nu (fundWeight n k) j)) := by
    intro k hk1 hkn B0 Q0 nu hsub0 hinv0 hlead0 hnuB hsupp0
    refine ⟨lpMul Q0 (elemSym R n k),
      InSubalg.mul hsub0 (elemSym_in_satakeGens R qhalf qhalf_inv hq n k hk1 hkn) (fun _ => rfl),
      isWeylInv_mul hinv0 (elemSym_isWeylInv R n k), ?_, ?_⟩
    · have hml := lpMul_leading (B0 + 1) Q0 (elemSym R n k) nu (fundWeight n k)
        (fun i => (hnuB i).1)
        (fun i => by dsimp only [fundWeight]; by_cases h : i.val < k <;> simp [h])
        (fun i => by
          have := (hnuB i).2; dsimp only [fundWeight]; simp only [Int.ofNat_eq_natCast] at this ⊢; by_cases h : i.val < k <;> simp [h] <;> omega)
        (fun mu hne => by
          refine ⟨fun i => ?_, (hsupp0 mu hne).2⟩
          have h1 := (hsupp0 mu hne).1 i
          dsimp only [fundWeight]; simp only [Int.ofNat_eq_natCast] at h1 ⊢; by_cases h : i.val < k <;> simp [h] <;> omega)
        (fun mu hne => by
          have he := (elemSym_leading (R := R) hkn).2 mu hne
          refine ⟨fun i => ?_, he.2⟩
          have h1 := he.1 i; have := (hnuB i).2
          dsimp only [fundWeight]; simp only [Int.ofNat_eq_natCast] at this ⊢; by_cases h : i.val < k <;> simp [h] <;> omega)
        hlead0 (elemSym_leading (R := R) hkn).1
      exact hml.1
    · intro mu hne
      have hml := lpMul_leading (B0 + 1) Q0 (elemSym R n k) nu (fundWeight n k)
        (fun i => (hnuB i).1)
        (fun i => by dsimp only [fundWeight]; by_cases h : i.val < k <;> simp [h])
        (fun i => by
          have := (hnuB i).2; dsimp only [fundWeight]; simp only [Int.ofNat_eq_natCast] at this ⊢; by_cases h : i.val < k <;> simp [h] <;> omega)
        (fun mu' hne' => by
          refine ⟨fun i => ?_, (hsupp0 mu' hne').2⟩
          have h1 := (hsupp0 mu' hne').1 i
          dsimp only [fundWeight]; simp only [Int.ofNat_eq_natCast] at h1 ⊢; by_cases h : i.val < k <;> simp [h] <;> omega)
        (fun mu' hne' => by
          have he := (elemSym_leading (R := R) hkn).2 mu' hne'
          refine ⟨fun i => ?_, he.2⟩
          have h1 := he.1 i; have := (hnuB i).2
          dsimp only [fundWeight]; simp only [Int.ofNat_eq_natCast] at this ⊢; by_cases h : i.val < k <;> simp [h] <;> omega)
        hlead0 (elemSym_leading (R := R) hkn).1
      have h2 := hml.2 mu hne
      refine ⟨fun i => ⟨h2.1 i, ?_⟩, h2.2⟩
      -- Show mu i ≤ B0 + 1 directly from lpMul support
      dsimp only [lpMul] at hne
      have hex : ∀ l : List (Weight n),
          ringSum R (l.map fun a => R.mul (Q0.coeff a) ((elemSym R n k).coeff (weightSub mu a))) ≠ R.zero →
          ∃ a, Q0.coeff a ≠ R.zero ∧ (elemSym R n k).coeff (weightSub mu a) ≠ R.zero := by
        intro l
        induction l with
        | nil => intro h0; exact absurd rfl h0
        | cons a as ih =>
          intro h
          by_cases ha : Q0.coeff a = R.zero
          · dsimp only [List.map, ringSum] at h; rw [ha, ring_zero_mul, R.zero_add] at h; exact ih h
          · by_cases hb : (elemSym R n k).coeff (weightSub mu a) = R.zero
            · dsimp only [List.map, ringSum] at h; rw [hb, ring_mul_zero, R.zero_add] at h; exact ih h
            · exact ⟨a, ha, hb⟩
      rcases hex Q0.supp hne with ⟨a, hQa, heb⟩
      have ha_le := (hsupp0 a hQa).1 i |>.2
      have hb_le := ((elemSym_leading (R := R) hkn).2 _ heb).1 i |>.2
      dsimp only [weightSub] at hb_le
      simp only [Int.ofNat_eq_natCast] at ha_le ⊢; omega
  -- Now induct on `m : Nat` (number of steps = lam 0) by peeling off `fundWeight n k`
  -- where `k` is the number of positive coordinates of `lam`!
  have hpeel : ∀ (B : Nat) (w : Weight n),
      IsDom w → (∀ i, 0 ≤ w i ∧ w i ≤ Int.ofNat B) →
      ∃ Q : LaurentPoly R n,
        InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) Q ∧
        IsWeylInv Q ∧
        Q.coeff w = R.one ∧
        ∀ mu : Weight n, Q.coeff mu ≠ R.zero →
          (∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ Int.ofNat B) ∧
          (mu = w ∨ ∃ j : Fin n, (∀ i, i.val < j.val → mu i = w i) ∧ mu j < w j) := by
    intro B
    induction B with
    | zero =>
      intro w _ hw
      have hw0 : w = weightZero n := by
        funext i; have := hw i; dsimp only [weightZero]; simp only [Int.ofNat_eq_natCast] at this; omega
      subst hw0
      refine ⟨lpConst R n R.one, InSubalg.const R.one _ (fun _ => rfl), ?_, ?_, ?_⟩
      · intro perm mu
        dsimp only [lpConst]
        have h : weightEqBool (weylAct perm mu) (weightZero n) = weightEqBool mu (weightZero n) := by
          apply Bool.eq_iff_iff.mpr; rw [weightEqBool_iff, weightEqBool_iff]
          constructor
          · intro h0; funext i
            have := congrFun h0 (perm.toFun i)
            dsimp only [weylAct, weightZero] at this ⊢; rw [perm.left_inv] at this; exact this
          · intro h0; subst h0; rfl
        rw [h]
      · dsimp only [lpConst]
        rw [(weightEqBool_iff _ _).mpr rfl]; rfl
      · intro mu hne
        dsimp only [lpConst] at hne
        have h0 : weightEqBool mu (weightZero n) = true := by
          cases hq' : weightEqBool mu (weightZero n)
          · rw [hq'] at hne; exact absurd rfl hne
          · rfl
        have hmu0 := (weightEqBool_iff mu (weightZero n)).mp h0
        subst hmu0
        exact ⟨fun _ => ⟨Int.le_refl 0, Int.le_refl 0⟩, Or.inl rfl⟩
    | succ B ih =>
      intro w hdomw hw
      let k := ((List.finRange n).filter fun i => decide (0 < w i)).length
      by_cases hk0 : k = 0
      · -- All coordinates of w are 0!
        have hw0 : ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ Int.ofNat B := by
          intro i
          refine ⟨(hw i).1, ?_⟩
          have hpos : ¬(0 < w i) := by
            intro hp
            have hmem : i ∈ (List.finRange n).filter fun j => decide (0 < w j) :=
              List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hp⟩
            have hlen : 0 < k := List.length_pos_of_mem hmem
            omega
          simp only [Int.ofNat_eq_natCast]; omega
        rcases ih w hdomw hw0 with ⟨Q, hsub, hinv, hlead, hsupp⟩
        refine ⟨Q, hsub, hinv, hlead, fun mu hne => ?_⟩
        rcases hsupp mu hne with ⟨hmuB, hlex⟩
        exact ⟨fun i => ⟨(hmuB i).1, by have := (hmuB i).2; simp only [Int.ofNat_eq_natCast] at this ⊢; omega⟩, hlex⟩
      · have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := by
          have := List.length_filter_le (fun i : Fin n => decide (0 < w i)) (List.finRange n)
          rw [List.length_finRange] at this; exact this
        -- Since w is dominant, `0 < w i ↔ i.val < k`!
        have hpos_iff : ∀ i : Fin n, 0 < w i ↔ i.val < k := by
          have hmono : ∀ i j : Fin n, i.val ≤ j.val → 0 < w j → 0 < w i := by
            intro i j hij hj; have := hdomw i j hij; omega
          have hprefix : ((List.finRange n).filter fun i => decide (0 < w i)) =
              ((List.finRange n).filter fun i => decide (i.val < k)) := by
            have hcnt_lt : ∀ i : Fin n, 0 < w i → i.val < k := by
              intro i hwi
              have hsub : ∀ x ∈ (List.finRange n).filter (fun j => decide (j.val ≤ i.val)),
                  x ∈ (List.finRange n).filter (fun j => decide (0 < w j)) := by
                intro x hx
                rcases List.mem_filter.mp hx with ⟨hxmem, hxle⟩
                exact List.mem_filter.mpr ⟨hxmem, decide_eq_true (hmono x i (of_decide_eq_true hxle) hwi)⟩
              have hle_len : ((List.finRange n).filter (fun j => decide (j.val ≤ i.val))).length ≤ k := by
                have hnd : ((List.finRange n).filter (fun j => decide (j.val ≤ i.val))).Nodup :=
                  (List.nodup_finRange n).filter _
                have hsub_len : ∀ (l1 l2 : List (Fin n)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
                  intro l1
                  induction l1 with
                  | nil => intro _ _ _; exact Nat.zero_le _
                  | cons x xs ihs =>
                    intro l2 hnd1 hs
                    rcases List.nodup_cons.mp hnd1 with ⟨hxnot, hndxs⟩
                    have hxm : x ∈ l2 := hs x List.mem_cons_self
                    have hrem : ∀ (m : List (Fin n)), x ∈ m →
                        ∃ m' : List (Fin n), m'.length + 1 = m.length ∧ ∀ y, y ∈ m → y ≠ x → y ∈ m' := by
                      intro m
                      induction m with
                      | nil => intro h; exact absurd h List.not_mem_nil
                      | cons a as ihm =>
                        intro h
                        cases List.mem_cons.mp h with
                        | inl hxa =>
                          subst hxa; exact ⟨as, rfl, fun y hy hne => (List.mem_cons.mp hy).resolve_left hne⟩
                        | inr hxas =>
                          rcases ihm hxas with ⟨m', hlen', hm'⟩
                          refine ⟨a :: m', by simp [hlen'], fun y hy hne => ?_⟩
                          cases List.mem_cons.mp hy with
                          | inl hya => subst hya; exact List.mem_cons_self
                          | inr hyas => exact List.mem_cons_of_mem a (hm' y hyas hne)
                    rcases hrem l2 hxm with ⟨l2', hlen', hl2'⟩
                    have hxs_le := ihs l2' hndxs fun y hy =>
                      hl2' y (hs y (List.mem_cons_of_mem x hy)) (fun hyx => hxnot (hyx ▸ hy))
                    simp only [List.length_cons]; omega
                exact hsub_len _ _ hnd hsub
              have hlen_le : ((List.finRange n).filter (fun j => decide (j.val ≤ i.val))).length = i.val + 1 := by
                have hgen : ∀ (m r : Nat), r < m →
                    ((List.finRange m).filter fun j => decide (j.val ≤ r)).length = r + 1 := by
                  intro m
                  induction m with
                  | zero => intro r hr; omega
                  | succ m ihm =>
                    intro r hr
                    rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
                    have hmap : ((List.finRange m).map Fin.castSucc).filter (fun j => decide (j.val ≤ r)) =
                        ((List.finRange m).filter fun j => decide (j.val ≤ r)).map Fin.castSucc := by
                      rw [List.filter_map]; rfl
                    rw [hmap, List.length_map]
                    by_cases hrm : r < m
                    · rw [ihm r hrm]
                      have hnot : ¬((Fin.last m).val ≤ r) := by simp [Fin.last]; omega
                      rw [decide_eq_false hnot]; rfl
                    · have hreq : r = m := by omega
                      rw [hreq]
                      have hall : ((List.finRange m).filter fun j => decide (j.val ≤ m)) = List.finRange m :=
                        List.filter_eq_self.mpr fun j _ => decide_eq_true (by have := j.isLt; omega)
                      rw [hall, List.length_finRange]
                      have hle : (Fin.last m).val ≤ m := by simp [Fin.last]
                      rw [decide_eq_true hle]; rfl
                exact hgen n i.val i.isLt
              omega
            -- Now both filters have the same length k and the first is a subset of the second
            have hlt_len : ((List.finRange n).filter fun i => decide (i.val < k)).length = k := by
              have hgen : ∀ (m r : Nat), r ≤ m →
                  ((List.finRange m).filter fun i => decide (i.val < r)).length = r := by
                intro m
                induction m with
                | zero => intro r hr; have hrz : r = 0 := (by omega); rw [hrz, List.finRange_zero]; rfl
                | succ m ihm =>
                  intro r hr
                  rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
                  have hmap : ((List.finRange m).map Fin.castSucc).filter (fun i => decide (i.val < r)) =
                      ((List.finRange m).filter fun i => decide (i.val < r)).map Fin.castSucc := by
                    rw [List.filter_map]; rfl
                  rw [hmap, List.length_map]
                  by_cases hrm : r ≤ m
                  · rw [ihm r hrm]
                    have hnot : ¬((Fin.last m).val < r) := by simp [Fin.last]; omega
                    rw [decide_eq_false hnot]; rfl
                  · have hreq : r = m + 1 := by omega
                    subst hreq
                    have hall : ((List.finRange m).filter fun i => decide (i.val < m + 1)) = List.finRange m :=
                      List.filter_eq_self.mpr fun i _ => decide_eq_true (by have := i.isLt; omega)
                    rw [hall, List.length_finRange]
                    have hlt : (Fin.last m).val < m + 1 := by simp [Fin.last]
                    rw [decide_eq_true hlt]; rfl
              exact hgen n k hkn
            have hsub_eq : ∀ (l : List (Fin n)) (p1 p2 : Fin n → Bool),
                (∀ x ∈ l, p1 x = true → p2 x = true) →
                (l.filter p1).length = (l.filter p2).length →
                l.filter p1 = l.filter p2 := by
              intro l p1 p2 himp
              induction l with
              | nil => intro _; rfl
              | cons x xs ihs =>
                intro hlen
                have hle_xs : (xs.filter p1).length ≤ (xs.filter p2).length := by
                  have hrec : ∀ (m : List (Fin n)), (∀ y ∈ m, p1 y = true → p2 y = true) →
                      (m.filter p1).length ≤ (m.filter p2).length := by
                    intro m hm
                    induction m with
                    | nil => exact Nat.le_refl 0
                    | cons y ys ihy =>
                      cases hp1y : p1 y with
                      | true =>
                        have hp2y := hm y List.mem_cons_self hp1y
                        simp only [List.filter_cons, hp1y, hp2y, ↓reduceIte, List.length_cons]
                        exact Nat.succ_le_succ (ihy fun z hz => hm z (List.mem_cons_of_mem y hz))
                      | false =>
                        simp only [List.filter_cons, hp1y, Bool.false_eq_true, ↓reduceIte]
                        cases hp2y : p2 y with
                        | true =>
                          simp only [↓reduceIte, List.length_cons]
                          exact Nat.le_succ_of_le (ihy fun z hz => hm z (List.mem_cons_of_mem y hz))
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact ihy fun z hz => hm z (List.mem_cons_of_mem y hz)
                  exact hrec xs fun y hy => himp y (List.mem_cons_of_mem x hy)
                cases hp1x : p1 x with
                | true =>
                  have hp2x := himp x List.mem_cons_self hp1x
                  simp only [List.filter_cons, hp1x, hp2x, ↓reduceIte, List.length_cons] at hlen
                  simp only [List.filter_cons, hp1x, hp2x, ↓reduceIte]
                  exact congrArg (x :: ·) (ihs (fun y hy => himp y (List.mem_cons_of_mem x hy)) (Nat.succ.inj hlen))
                | false =>
                  cases hp2x : p2 x with
                  | true =>
                    simp only [List.filter_cons, hp1x, hp2x, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
                    omega
                  | false =>
                    simp only [List.filter_cons, hp1x, hp2x, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
                    exact ihs (fun y hy => himp y (List.mem_cons_of_mem x hy)) hlen
            exact hsub_eq (List.finRange n) _ _
              (fun i _ hi => decide_eq_true (hcnt_lt i (of_decide_eq_true hi)))
              (by rw [hlt_len])
          intro i
          have hmem_iff : i ∈ (List.finRange n).filter (fun j => decide (0 < w j)) ↔
              i ∈ (List.finRange n).filter (fun j => decide (j.val < k)) := by
            rw [hprefix]
          rw [List.mem_filter, List.mem_filter] at hmem_iff
          constructor
          · intro hwi
            exact of_decide_eq_true ((hmem_iff.mp ⟨List.mem_finRange i, decide_eq_true hwi⟩).2)
          · intro hik
            exact of_decide_eq_true ((hmem_iff.mpr ⟨List.mem_finRange i, decide_eq_true hik⟩).2)
        let w' : Weight n := weightSub w (fundWeight n k)
        have hdomw' : IsDom w' := by
          intro i j hij
          dsimp only [w', weightSub, fundWeight]
          have hdom_ij := hdomw i j hij
          by_cases hik : i.val < k
          · by_cases hjk : j.val < k
            · rw [if_pos hik, if_pos hjk]; omega
            · rw [if_pos hik, if_neg hjk]
              have hwi : 0 < w i := (hpos_iff i).mpr hik
              have hwj : ¬(0 < w j) := fun h => hjk ((hpos_iff j).mp h)
              have hwj0 := (hw j).1
              omega
          · have hjk : ¬(j.val < k) := by omega
            rw [if_neg hik, if_neg hjk]; omega
        have hw'B : ∀ i : Fin n, 0 ≤ w' i ∧ w' i ≤ Int.ofNat B := by
          intro i
          dsimp only [w', weightSub, fundWeight]
          by_cases hik : i.val < k
          · rw [if_pos hik]
            have hwi := (hpos_iff i).mpr hik
            have hwiB := (hw i).2
            simp only [Int.ofNat_eq_natCast] at hwiB ⊢; omega
          · rw [if_neg hik]
            have hwi0 : ¬(0 < w i) := fun h => hik ((hpos_iff i).mp h)
            have hwi_nn := (hw i).1
            simp only [Int.ofNat_eq_natCast]; omega
        rcases ih w' hdomw' hw'B with ⟨Q0, hsub0, hinv0, hlead0, hsupp0⟩
        rcases hstep k hk1 hkn B Q0 w' hsub0 hinv0 hlead0 hw'B hsupp0 with
          ⟨Q1, hsub1, hinv1, hlead1, hsupp1⟩
        have hadd_eq : weightAdd w' (fundWeight n k) = w := by
          funext i; dsimp only [w', weightAdd, weightSub]; omega
        rw [hadd_eq] at hlead1 hsupp1
        exact ⟨Q1, hsub1, hinv1, hlead1, hsupp1⟩
  exact hpeel D lam hdom fun i => ⟨hnn i, hleD i⟩

private theorem symmetric_nonneg_in_subalg (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) {n : Nat} (D : Nat) :
    ∀ (B : Nat) (p : LaurentPoly R n),
      IsWeylInv p →
      (∀ mu : Weight n, p.coeff mu ≠ R.zero → ∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ Int.ofNat D) →
      (∀ mu : Weight n, p.coeff mu ≠ R.zero → weightCode D mu < B) →
      InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) p := by
  have hmain : ∀ (M B : Nat), B ≤ M → ∀ (p : LaurentPoly R n),
      IsWeylInv p →
      (∀ mu : Weight n, p.coeff mu ≠ R.zero → ∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ Int.ofNat D) →
      (∀ mu : Weight n, p.coeff mu ≠ R.zero → weightCode D mu < B) →
      InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) p := by
    intro M
    induction M with
    | zero =>
      intro B hBM p _ _ hltB
      have hzero : lpEq p (lpConst R n R.zero) := by
        intro mu
        dsimp only [lpConst]
        have hcz : p.coeff mu = R.zero := by
          apply Classical.byContradiction
          intro hne
          have := hltB mu hne
          omega
        rw [hcz]; cases weightEqBool mu (weightZero n) <;> rfl
      exact InSubalg.const R.zero p hzero
    | succ M ihM =>
      intro B hBM p hinv hbox hltB
      have ih : ∀ B' < B, ∀ (q : LaurentPoly R n),
          IsWeylInv q →
          (∀ mu : Weight n, q.coeff mu ≠ R.zero → ∀ i : Fin n, 0 ≤ mu i ∧ mu i ≤ Int.ofNat D) →
          (∀ mu : Weight n, q.coeff mu ≠ R.zero → weightCode D mu < B') →
          InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) q :=
        fun B' hB' => ihM B' (by omega)
      -- Find maximum-code nonzero weight in p.supp
      have hmax : ∀ (l : List (Weight n)),
          (∀ mu ∈ l, p.coeff mu = R.zero) ∨
          ∃ lam ∈ l, p.coeff lam ≠ R.zero ∧
            ∀ mu ∈ l, p.coeff mu ≠ R.zero → weightCode D mu ≤ weightCode D lam := by
        intro l
        induction l with
        | nil => exact Or.inl fun _ h => absurd h List.not_mem_nil
        | cons a as ihl =>
          cases ihl with
          | inl hall0 =>
            by_cases ha : p.coeff a = R.zero
            · left; intro mu hmu
              cases List.mem_cons.mp hmu with
              | inl h => subst h; exact ha
              | inr h => exact hall0 mu h
            · right
              refine ⟨a, List.mem_cons_self, ha, fun mu hmu hne => ?_⟩
              cases List.mem_cons.mp hmu with
              | inl h => subst h; exact Nat.le_refl _
              | inr h => exact absurd (hall0 mu h) hne
          | inr hex =>
            rcases hex with ⟨lam, hlam_mem, hlam_ne, hlam_max⟩
            by_cases ha : p.coeff a = R.zero
            · right
              refine ⟨lam, List.mem_cons_of_mem a hlam_mem, hlam_ne, fun mu hmu hne => ?_⟩
              cases List.mem_cons.mp hmu with
              | inl h => subst h; exact absurd ha hne
              | inr h => exact hlam_max mu h hne
            · right
              by_cases hle : weightCode D a ≤ weightCode D lam
              · refine ⟨lam, List.mem_cons_of_mem a hlam_mem, hlam_ne, fun mu hmu hne => ?_⟩
                cases List.mem_cons.mp hmu with
                | inl h => subst h; exact hle
                | inr h => exact hlam_max mu h hne
              · refine ⟨a, List.mem_cons_self, ha, fun mu hmu hne => ?_⟩
                cases List.mem_cons.mp hmu with
                | inl h => subst h; exact Nat.le_refl _
                | inr h => exact Nat.le_trans (hlam_max mu h hne) (by omega)
      cases hmax p.supp with
      | inl hall0 =>
        refine InSubalg.const R.zero p ?_
        intro mu
        dsimp only [lpConst]
        have h0 : p.coeff mu = R.zero := by
          apply Classical.byContradiction; intro hne
          exact hne (hall0 mu (p.supp_spec mu hne))
        rw [h0]
        cases weightEqBool mu (weightZero n) <;> rfl
      | inr hex =>
        rcases hex with ⟨lam, _, hlam_ne, hlam_max_supp⟩
        have hlam_max : ∀ mu : Weight n, p.coeff mu ≠ R.zero → weightCode D mu ≤ weightCode D lam :=
          fun mu hne => hlam_max_supp mu (p.supp_spec mu hne) hne
        have hlam_box := hbox lam hlam_ne
        -- Show lam is dominant using swapPerm!
        have hdom_lam : IsDom lam := by
          intro i j hij
          apply Classical.byContradiction; intro hlt_ij
          have hlt : lam i < lam j := by omega
          have hlt_idx : i.val < j.val := by
            have : i ≠ j := fun h => by subst h; omega
            omega
          let lam' := weylAct (swapPerm i j) lam
          have hlam'_ne : p.coeff lam' ≠ R.zero := by
            rw [hinv (swapPerm i j) lam]; exact hlam_ne
          have hcode_lt : weightCode D lam < weightCode D lam' := by
            apply weightCode_lt_of_first_diff D lam lam' hlam_box (hbox lam' hlam'_ne) i
            · intro r hr
              dsimp only [lam', weylAct, swapPerm]
              have hri : r ≠ i := fun h => by subst h; omega
              have hrj : r ≠ j := fun h => by subst h; omega
              rw [if_neg hri, if_neg hrj]
            · dsimp only [lam', weylAct, swapPerm]
              rw [if_pos rfl]; exact hlt
          have hle := hlam_max lam' hlam'_ne
          omega
        rcases elemProd_exists R qhalf qhalf_inv hq D lam hdom_lam
          (fun i => (hlam_box i).1) (fun i => (hlam_box i).2) with
          ⟨Q, hQ_sub, hQ_inv, hQ_lead, hQ_supp⟩
        let c := p.coeff lam
        let p1 := lpAdd p (lpMul (lpConst R n (R.neg c)) Q)
        have hp1_inv : IsWeylInv p1 := isWeylInv_add hinv (isWeylInv_const_mul (R.neg c) Q hQ_inv)
        have hp1_box : ∀ mu, p1.coeff mu ≠ R.zero → ∀ i, 0 ≤ mu i ∧ mu i ≤ Int.ofNat D := by
          intro mu hne
          dsimp only [p1, lpAdd] at hne
          rw [lpMul_const_left] at hne
          by_cases hpm : p.coeff mu = R.zero
          · have hQm : Q.coeff mu ≠ R.zero := by
              intro h0; rw [hpm, h0, ring_mul_zero, R.zero_add] at hne; exact hne rfl
            exact (hQ_supp mu hQm).1
          · exact hbox mu hpm
        have hp1_lt : ∀ mu, p1.coeff mu ≠ R.zero → weightCode D mu < weightCode D lam := by
          intro mu hne
          have hmu_ne_lam : mu ≠ lam := by
            intro heq; subst heq
            dsimp only [p1, lpAdd] at hne
            rw [lpMul_const_left, hQ_lead, ring_mul_one, ring_add_right_neg] at hne
            exact hne rfl
          have hle_lam : weightCode D mu ≤ weightCode D lam := by
            dsimp only [p1, lpAdd] at hne
            rw [lpMul_const_left] at hne
            by_cases hpm : p.coeff mu = R.zero
            · have hQm : Q.coeff mu ≠ R.zero := by
                intro h0; rw [hpm, h0, ring_mul_zero, R.zero_add] at hne; exact hne rfl
              cases (hQ_supp mu hQm).2 with
              | inl h => exact absurd h hmu_ne_lam
              | inr h =>
                rcases h with ⟨j, hpre, hlt⟩
                exact Nat.le_of_lt (weightCode_lt_of_first_diff D mu lam (hQ_supp mu hQm).1 hlam_box j hpre hlt)
            · exact hlam_max mu hpm
          cases weightCode_le_of_lex D mu lam (hp1_box mu hne) hlam_box hmu_ne_lam with
          | inl hlt => exact hlt
          | inr hgt => omega
        have hp1_sub : InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) p1 :=
          ih (weightCode D lam) (hltB lam hlam_ne) p1 hp1_inv hp1_box hp1_lt
        have hcQ_sub : InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n)
            (lpMul (lpConst R n c) Q) :=
          InSubalg.mul (InSubalg.const c _ (fun _ => rfl)) hQ_sub (fun _ => rfl)
        refine InSubalg.add hp1_sub hcQ_sub ?_
        intro mu
        dsimp only [p1, lpAdd]
        rw [lpMul_const_left, lpMul_const_left, R.add_assoc, ring_neg_mul, R.add_left_neg, ring_add_zero]
  exact fun B => hmain B B (Nat.le_refl B)

private theorem satake_surjective (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) {n : Nat} (p : LaurentPoly R n)
    (hinv : IsWeylInv p) :
    InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) p := by
  -- Find M : Nat such that ∀ mu ∈ p.supp, ∀ i, 0 ≤ mu i + M
  have hM_ex : ∃ M : Nat, ∀ mu ∈ p.supp, ∀ i : Fin n, 0 ≤ mu i + Int.ofNat M := by
    have hlist : ∀ l : List (Weight n), ∃ M : Nat, ∀ mu ∈ l, ∀ i : Fin n, 0 ≤ mu i + Int.ofNat M := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
      | cons a as ih =>
        rcases ih with ⟨M1, hM1⟩
        have hfin : ∀ fl : List (Fin n), ∃ M0 : Nat, ∀ i ∈ fl, 0 ≤ a i + Int.ofNat M0 := by
          intro fl
          induction fl with
          | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
          | cons i is ihf =>
            rcases ihf with ⟨M0, hM0⟩
            refine ⟨M0 + (- a i).toNat, fun j hj => ?_⟩
            cases List.mem_cons.mp hj with
            | inl hji => subst hji; simp only [Int.ofNat_eq_natCast]; omega
            | inr hjis => have := hM0 j hjis; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        rcases hfin (List.finRange n) with ⟨M0, hM0⟩
        refine ⟨M0 + M1, fun mu hmu i => ?_⟩
        cases List.mem_cons.mp hmu with
        | inl hmua => subst hmua; have := hM0 i (List.mem_finRange i); simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        | inr hmuas => have := hM1 mu hmuas i; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
    exact hlist p.supp
  rcases hM_ex with ⟨M, hM⟩
  let p0 := lpMul p (lpPow (elemSym R n n) M)
  have hp0_inv : IsWeylInv p0 := by
    have hpow_inv : ∀ m : Nat, IsWeylInv (lpPow (elemSym R n n) m) := by
      intro m
      induction m with
      | zero =>
        intro w mu; dsimp only [lpPow, lpConst]
        have h : weightEqBool (weylAct w mu) (weightZero n) = weightEqBool mu (weightZero n) := by
          apply Bool.eq_iff_iff.mpr; rw [weightEqBool_iff, weightEqBool_iff]
          constructor
          · intro h0; funext i
            have := congrFun h0 (w.toFun i); dsimp only [weylAct, weightZero] at this ⊢
            rw [w.left_inv] at this; exact this
          · intro h0; subst h0; rfl
        rw [h]
      | succ m ihm => exact isWeylInv_mul (elemSym_isWeylInv R n n) ihm
    exact isWeylInv_mul hinv (hpow_inv M)
  have hp0_nn : ∀ mu : Weight n, p0.coeff mu ≠ R.zero → ∀ i : Fin n, 0 ≤ mu i := by
    intro mu hne i
    rw [lpMul_elemSym_n_pow] at hne
    have hmem := p.supp_spec _ hne
    have := hM _ hmem i
    omega
  -- Find D : Nat upper bound for p0.supp
  have hD_ex : ∃ D : Nat, ∀ mu ∈ p0.supp, ∀ i : Fin n, mu i ≤ Int.ofNat D := by
    have hlist : ∀ l : List (Weight n), ∃ D : Nat, ∀ mu ∈ l, ∀ i : Fin n, mu i ≤ Int.ofNat D := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
      | cons a as ih =>
        rcases ih with ⟨D1, hD1⟩
        have hfin : ∀ fl : List (Fin n), ∃ D0 : Nat, ∀ i ∈ fl, a i ≤ Int.ofNat D0 := by
          intro fl
          induction fl with
          | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
          | cons i is ihf =>
            rcases ihf with ⟨D0, hD0⟩
            refine ⟨D0 + (a i).toNat, fun j hj => ?_⟩
            cases List.mem_cons.mp hj with
            | inl hji => subst hji; simp only [Int.ofNat_eq_natCast]; omega
            | inr hjis => have := hD0 j hjis; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        rcases hfin (List.finRange n) with ⟨D0, hD0⟩
        refine ⟨D0 + D1, fun mu hmu i => ?_⟩
        cases List.mem_cons.mp hmu with
        | inl hmua => subst hmua; have := hD0 i (List.mem_finRange i); simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        | inr hmuas => have := hD1 mu hmuas i; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
    exact hlist p0.supp
  rcases hD_ex with ⟨D, hD⟩
  -- Find B : Nat upper bound on weightCode D over p0.supp
  have hB_ex : ∃ B : Nat, ∀ mu ∈ p0.supp, weightCode D mu < B := by
    have hlist : ∀ l : List (Weight n), ∃ B : Nat, ∀ mu ∈ l, weightCode D mu < B := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
      | cons a as ih =>
        rcases ih with ⟨B1, hB1⟩
        refine ⟨max (weightCode D a + 1) B1, fun mu hmu => ?_⟩
        cases List.mem_cons.mp hmu with
        | inl h => subst h; omega
        | inr h => have := hB1 mu h; omega
    exact hlist p0.supp
  rcases hB_ex with ⟨B, hB⟩
  have hp0_sub : InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) p0 :=
    symmetric_nonneg_in_subalg R qhalf qhalf_inv hq D B p0 hp0_inv
      (fun mu hne i => ⟨hp0_nn mu hne i, hD mu (p0.supp_spec mu hne) i⟩)
      (fun mu hne => hB mu (p0.supp_spec mu hne))
  have hdet_pow : InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) (lpPow (detInv R n) M) :=
    inSubalg_pow (detInv_in_satakeGens R qhalf qhalf_inv n) M
  refine InSubalg.mul hp0_sub hdet_pow ?_
  intro mu
  rw [lpMul_detInv_pow, lpMul_elemSym_n_pow]
  have hcancel : (fun i : Fin n => (mu i + Int.ofNat M) - Int.ofNat M) = mu := by
    funext i; omega
  rw [hcancel]

/-! ### Part 5: Proof of Theorem Part (4) — Dominance upper-triangular injectivity & `GL_2` relation -/

private def domWeightSum {n : Nat} (mu : Weight n) : Int :=
  intListSum ((List.finRange n).map fun r => prefixSum mu (r.val + 1))

private theorem prefixSum_step {n : Nat} (mu : Weight n) (k : Fin n) :
    prefixSum mu (k.val + 1) - prefixSum mu k.val = mu k := by
  dsimp only [prefixSum]
  rw [Int.sub_eq_add_neg, ← intListSum_map_neg, ← intListSum_map_add]
  have hsingle : ∀ (l : List (Fin n)), l.Nodup → k ∈ l →
      intListSum (l.map fun i => (if i.val < k.val + 1 then mu i else 0) +
        -(if i.val < k.val then mu i else 0)) = mu k := by
    intro l hnd hmem
    induction l with
    | nil => exact absurd hmem List.not_mem_nil
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
      simp only [List.map_cons, intListSum]
      cases List.mem_cons.mp hmem with
      | inl hkx =>
        subst hkx
        have hlt1 : k.val < k.val + 1 := Nat.lt_succ_self k.val
        have hlt2 : ¬(k.val < k.val) := Nat.lt_irrefl k.val
        rw [if_pos hlt1, if_neg hlt2]
        have hrest : ∀ m : List (Fin n), k ∉ m →
            intListSum (m.map fun i => (if i.val < k.val + 1 then mu i else 0) +
              -(if i.val < k.val then mu i else 0)) = 0 := by
          intro m hm
          induction m with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.map_cons, intListSum]
            have hne : y.val ≠ k.val := fun heq => hm (Fin.ext heq ▸ List.mem_cons_self)
            have h0 : (if y.val < k.val + 1 then mu y else 0) +
                -(if y.val < k.val then mu y else 0) = 0 := by
              by_cases h1 : y.val < k.val
              · have h2 : y.val < k.val + 1 := by omega
                rw [if_pos h2, if_pos h1]; omega
              · have h2 : ¬(y.val < k.val + 1) := by omega
                rw [if_neg h2, if_neg h1]; omega
            rw [h0, Int.zero_add]
            exact ihy fun h => hm (List.mem_cons_of_mem y h)
        rw [hrest xs hx_not]; omega
      | inr hkxs =>
        have hne : x.val ≠ k.val := fun heq => hx_not (Fin.ext heq ▸ hkxs)
        have h0 : (if x.val < k.val + 1 then mu x else 0) +
            -(if x.val < k.val then mu x else 0) = 0 := by
          by_cases h1 : x.val < k.val
          · have h2 : x.val < k.val + 1 := by omega
            rw [if_pos h2, if_pos h1]; omega
          · have h2 : ¬(x.val < k.val + 1) := by omega
            rw [if_neg h2, if_neg h1]; omega
        rw [h0, Int.zero_add]
        exact ih hnd_xs hkxs
  exact hsingle (List.finRange n) (List.nodup_finRange n) (List.mem_finRange k)

private theorem domWeightSum_lt_of_domLe_ne {n : Nat} {mu lam : Weight n}
    (hle : DomLe mu lam) (hne : mu ≠ lam) :
    domWeightSum mu < domWeightSum lam := by
  have hex : ∃ r : Fin n, prefixSum mu (r.val + 1) < prefixSum lam (r.val + 1) := by
    apply Classical.byContradiction; intro hall
    apply hne
    funext k
    have hpre_eq : ∀ r : Nat, r ≤ n → prefixSum mu r = prefixSum lam r := by
      intro r hr
      cases r with
      | zero =>
        dsimp only [prefixSum]
        have h0 : ∀ w : Weight n,
            intListSum ((List.finRange n).map fun i => if i.val < 0 then w i else 0) = 0 := by
          intro w
          have hz : ∀ l : List (Fin n), intListSum (l.map fun i => if i.val < 0 then w i else 0) = 0 := by
            intro l; induction l with | nil => rfl | cons x xs ih => rw [List.map_cons, intListSum, if_neg (Nat.not_lt_zero _), Int.zero_add, ih]
          exact hz (List.finRange n)
        rw [h0 mu, h0 lam]
      | succ r' =>
        have h1 := hle.1 (r' + 1) hr
        have h2 : ¬(prefixSum mu (r' + 1) < prefixSum lam (r' + 1)) :=
          fun hlt => hall ⟨⟨r', by omega⟩, hlt⟩
        omega
    have h1 := prefixSum_step mu k
    have h2 := prefixSum_step lam k
    rw [hpre_eq (k.val + 1) k.isLt, hpre_eq k.val (Nat.le_of_lt k.isLt)] at h1
    omega
  rcases hex with ⟨r0, hr0⟩
  dsimp only [domWeightSum]
  have hsum_lt : ∀ (l : List (Fin n)) (f g : Fin n → Int),
      (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) →
      intListSum (l.map f) < intListSum (l.map g) := by
    intro l f g hle'
    induction l with
    | nil => rintro ⟨_, hx, _⟩; exact absurd hx List.not_mem_nil
    | cons x xs ih =>
      rintro ⟨y, hy, hlt⟩
      simp only [List.map_cons, intListSum]
      have hxs_le : intListSum (xs.map f) ≤ intListSum (xs.map g) := by
        have hrec : ∀ m : List (Fin n), (∀ z ∈ m, f z ≤ g z) →
            intListSum (m.map f) ≤ intListSum (m.map g) := by
          intro m hm
          induction m with
          | nil => exact Int.le_refl 0
          | cons a as ihm =>
            simp only [List.map_cons, intListSum]
            have h1 := hm a List.mem_cons_self
            have h2 := ihm fun z hz => hm z (List.mem_cons_of_mem a hz)
            omega
        exact hrec xs fun z hz => hle' z (List.mem_cons_of_mem x hz)
      cases List.mem_cons.mp hy with
      | inl hyx => subst hyx; omega
      | inr hyxs =>
        have hxle := hle' x List.mem_cons_self
        have hlt_xs := ih (fun z hz => hle' z (List.mem_cons_of_mem x hz)) ⟨y, hyxs, hlt⟩
        omega
  exact hsum_lt (List.finRange n) _ _
    (fun r _ => hle.1 (r.val + 1) r.isLt)
    ⟨r0, List.mem_finRange r0, hr0⟩

private theorem linearCombSatake_coeff (R : CommRingR) (qhalf qhalf_inv : R.Carrier) {n : Nat}
    (B : Weight n → LaurentPoly R n) (terms : List (Weight n × R.Carrier)) (mu : Weight n) :
    (linearCombSatake R qhalf qhalf_inv B terms).coeff mu =
      ringSum R (terms.map fun tc => R.mul tc.2 ((satakeTransform R qhalf qhalf_inv (B tc.1)).coeff mu)) := by
  induction terms with
  | nil =>
    dsimp only [linearCombSatake, List.foldr_nil, List.map_nil, ringSum, lpConst]
    cases weightEqBool mu (weightZero n) <;> rfl
  | cons tc ts ih =>
    change (lpAdd (lpMul (lpConst R n tc.2) (satakeTransform R qhalf qhalf_inv (B tc.1)))
      (linearCombSatake R qhalf qhalf_inv B ts)).coeff mu = _
    dsimp only [lpAdd, List.map_cons, ringSum]
    rw [lpMul_const_left, ih]; rfl

private theorem satake_injective_of_domTriangular (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) {n : Nat}
    (B : Weight n → LaurentPoly R n)
    (hB : IsDominanceTriangular R qhalf qhalf_inv B)
    (terms : List (Weight n × R.Carrier))
    (hnd : (terms.map Prod.fst).Nodup)
    (hdom : ∀ tc ∈ terms, IsDom tc.1)
    (hzero : lpEq (linearCombSatake R qhalf qhalf_inv B terms) (lpConst R n R.zero)) :
    ∀ tc ∈ terms, tc.2 = R.zero := by
  -- Find maximum domWeightSum among terms with tc.2 ≠ R.zero
  have hmax : ∀ (l : List (Weight n × R.Carrier)),
      (∀ tc ∈ l, tc.2 = R.zero) ∨
      ∃ tc0 ∈ l, tc0.2 ≠ R.zero ∧
        ∀ tc ∈ l, tc.2 ≠ R.zero → domWeightSum tc.1 ≤ domWeightSum tc0.1 := by
    intro l
    induction l with
    | nil => exact Or.inl fun _ h => absurd h List.not_mem_nil
    | cons a as ih =>
      cases ih with
      | inl hall =>
        by_cases ha : a.2 = R.zero
        · left; intro tc htc
          cases List.mem_cons.mp htc with
          | inl h => subst h; exact ha
          | inr h => exact hall tc h
        · right
          refine ⟨a, List.mem_cons_self, ha, fun tc htc hne => ?_⟩
          cases List.mem_cons.mp htc with
          | inl h => subst h; exact Int.le_refl _
          | inr h => exact absurd (hall tc h) hne
      | inr hex =>
        rcases hex with ⟨tc0, h0_mem, h0_ne, h0_max⟩
        by_cases ha : a.2 = R.zero
        · right
          refine ⟨tc0, List.mem_cons_of_mem a h0_mem, h0_ne, fun tc htc hne => ?_⟩
          cases List.mem_cons.mp htc with
          | inl h => subst h; exact absurd ha hne
          | inr h => exact h0_max tc h hne
        · right
          by_cases hle : domWeightSum a.1 ≤ domWeightSum tc0.1
          · refine ⟨tc0, List.mem_cons_of_mem a h0_mem, h0_ne, fun tc htc hne => ?_⟩
            cases List.mem_cons.mp htc with
            | inl h => subst h; exact hle
            | inr h => exact h0_max tc h hne
          · refine ⟨a, List.mem_cons_self, ha, fun tc htc hne => ?_⟩
            cases List.mem_cons.mp htc with
            | inl h => subst h; exact Int.le_refl _
            | inr h => have := h0_max tc h hne; omega
  cases hmax terms with
  | inl hall => exact hall
  | inr hex =>
    rcases hex with ⟨tc0, h0_mem, h0_ne, h0_max⟩
    have hcoeff0 : (linearCombSatake R qhalf qhalf_inv B terms).coeff tc0.1 = R.zero := by
      have := hzero tc0.1
      dsimp only [lpConst] at this
      rw [this]
      cases weightEqBool tc0.1 (weightZero n) <;> rfl
    rw [linearCombSatake_coeff] at hcoeff0
    -- Every other term contributes 0 at tc0.1
    have hsingle : ∀ (l : List (Weight n × R.Carrier)),
        (l.map Prod.fst).Nodup → tc0 ∈ l →
        (∀ tc ∈ l, tc ≠ tc0 → R.mul tc.2 ((satakeTransform R qhalf qhalf_inv (B tc.1)).coeff tc0.1) = R.zero) →
        ringSum R (l.map fun tc => R.mul tc.2 ((satakeTransform R qhalf qhalf_inv (B tc.1)).coeff tc0.1)) =
          R.mul tc0.2 ((satakeTransform R qhalf qhalf_inv (B tc0.1)).coeff tc0.1) := by
      intro l
      induction l with
      | nil => intro _ hm; exact absurd hm List.not_mem_nil
      | cons a as ih =>
        intro hnd_l hm hother
        rcases List.nodup_cons.mp hnd_l with ⟨ha_not, hnd_as⟩
        simp only [List.map_cons, ringSum]
        cases List.mem_cons.mp hm with
        | inl ha0 =>
          subst ha0
          have hrest : ringSum R (as.map fun tc =>
              R.mul tc.2 ((satakeTransform R qhalf qhalf_inv (B tc.1)).coeff tc0.1)) = R.zero := by
            apply ringSum_map_zero
            intro tc htc
            have hne : tc ≠ tc0 := fun h => ha_not (List.mem_map.mpr ⟨tc, htc, congrArg Prod.fst h⟩)
            exact hother tc (List.mem_cons_of_mem tc0 htc) hne
          rw [hrest, ring_add_zero]
        | inr h0as =>
          have hne : a ≠ tc0 := fun h => ha_not (List.mem_map.mpr ⟨tc0, h0as, congrArg Prod.fst h.symm⟩)
          rw [hother a List.mem_cons_self hne, R.zero_add]
          exact ih hnd_as h0as fun tc htc hne' => hother tc (List.mem_cons_of_mem a htc) hne'
    have hother : ∀ tc ∈ terms, tc ≠ tc0 →
        R.mul tc.2 ((satakeTransform R qhalf qhalf_inv (B tc.1)).coeff tc0.1) = R.zero := by
      intro tc htc hne
      by_cases hc0 : tc.2 = R.zero
      · rw [hc0, ring_zero_mul]
      · have hfst_ne : tc0.1 ≠ tc.1 := by
          intro hfst
          -- Since (terms.map Prod.fst).Nodup, equal first projections imply tc = tc0!
          have huniq : ∀ (l : List (Weight n × R.Carrier)),
              (l.map Prod.fst).Nodup → ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
            intro l
            induction l with
            | nil => intro _ _ h; exact absurd h List.not_mem_nil
            | cons a as ihu =>
              intro hnd_l x hx y hy hxy
              rcases List.nodup_cons.mp hnd_l with ⟨ha_not, hnd_as⟩
              cases List.mem_cons.mp hx with
              | inl hxa =>
                subst hxa
                cases List.mem_cons.mp hy with
                | inl hya => exact hya.symm
                | inr hyas => exact absurd (List.mem_map.mpr ⟨y, hyas, hxy.symm⟩) ha_not
              | inr hxas =>
                cases List.mem_cons.mp hy with
                | inl hya => subst hya; exact absurd (List.mem_map.mpr ⟨x, hxas, hxy⟩) ha_not
                | inr hyas => exact ihu hnd_as x hxas y hyas hxy
          exact hne (huniq terms hnd tc htc tc0 h0_mem hfst.symm)
        have hsat0 : (satakeTransform R qhalf qhalf_inv (B tc.1)).coeff tc0.1 = R.zero := by
          apply Classical.byContradiction; intro hsne
          have hdom_le := (hB tc.1 (hdom tc htc)).1 tc0.1 hsne
          have hlt := domWeightSum_lt_of_domLe_ne hdom_le hfst_ne
          have hle := h0_max tc htc hc0
          omega
        rw [hsat0, ring_mul_zero]
    rw [hsingle terms hnd h0_mem hother, (hB tc0.1 (hdom tc0 h0_mem)).2] at hcoeff0
    have hmul := congrArg (fun x => R.mul x (ringZPow R qhalf qhalf_inv (- twoRhoPair tc0.1))) hcoeff0
    have hz0 : ringZPow R qhalf qhalf_inv 0 = R.one := rfl
    rw [ring_zero_mul, R.mul_assoc, ← ringZPow_add R qhalf qhalf_inv hq, Int.add_right_neg,
        hz0, ring_mul_one] at hmul
    exact absurd hmul h0_ne

private theorem gl2_hecke_T20_relation (R : CommRingR) (qhalf qhalf_inv : R.Carrier)
    (hq : R.mul qhalf qhalf_inv = R.one) :
    lpEq (satakeTransform R qhalf qhalf_inv (gl2HeckeT20 R qhalf))
      (lpAdd
        (lpMul (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 1))
               (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 1)))
        (lpMul (lpConst R 2 (R.neg (R.add (R.mul qhalf qhalf) R.one)))
               (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 2)))) := by
  have hT1 := satake_fundamentalHeckeTk R qhalf qhalf_inv hq 2 1
  have hT2 := satake_fundamentalHeckeTk R qhalf qhalf_inv hq 2 2
  have hT1_sq := lpMul_congr hT1 hT1
  let w20 : Weight 2 := fun i => if i.val = 0 then 2 else 0
  let w11 : Weight 2 := fun _ => 1
  let w02 : Weight 2 := fun i => if i.val = 0 then 0 else 2
  let w10 : Weight 2 := fun i => if i.val = 0 then 1 else 0
  let w01 : Weight 2 := fun i => if i.val = 0 then 0 else 1
  have he1_val : ∀ a : Weight 2, (elemSym R 2 1).coeff a =
      if weightEqBool a w10 || weightEqBool a w01 then R.one else R.zero := by
    intro a
    dsimp only [elemSym]
    have hiff : (isZeroOneWeight a && decide (weightOnesCount a = 1)) =
        (weightEqBool a w10 || weightEqBool a w01) := by
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, Bool.or_eq_true, weightEqBool_iff, weightEqBool_iff]
      have h01_iff : isZeroOneWeight a = true ↔ (a ⟨0, by omega⟩ = 0 ∨ a ⟨0, by omega⟩ = 1) ∧
          (a ⟨1, by omega⟩ = 0 ∨ a ⟨1, by omega⟩ = 1) := by
        dsimp only [isZeroOneWeight]
        constructor
        · intro h
          exact ⟨of_decide_eq_true (List.all_eq_true.mp h ⟨0, by omega⟩ (List.mem_finRange _)),
                 of_decide_eq_true (List.all_eq_true.mp h ⟨1, by omega⟩ (List.mem_finRange _))⟩
        · rintro ⟨h0, h1⟩
          refine List.all_eq_true.mpr fun i _ => ?_
          have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            have := i.isLt; by_cases h : i.val = 0
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (show i.val = 1 by omega))
          cases hi with
          | inl h => subst h; exact decide_eq_true h0
          | inr h => subst h; exact decide_eq_true h1
      have hcnt_eq : weightOnesCount a =
          (if a ⟨0, by omega⟩ = 1 then 1 else 0) + (if a ⟨1, by omega⟩ = 1 then 1 else 0) := by
        dsimp only [weightOnesCount]
        have hfr : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
        rw [hfr, List.filter_cons, List.filter_cons, List.filter_nil]
        by_cases h0 : a ⟨0, by omega⟩ = 1 <;> by_cases h1 : a ⟨1, by omega⟩ = 1
        · rw [decide_eq_true h0, decide_eq_true h1, if_pos h0, if_pos h1]; rfl
        · rw [decide_eq_true h0, decide_eq_false h1, if_pos h0, if_neg h1]; rfl
        · rw [decide_eq_false h0, decide_eq_true h1, if_neg h0, if_pos h1]; rfl
        · rw [decide_eq_false h0, decide_eq_false h1, if_neg h0, if_neg h1]; rfl
      rw [h01_iff, hcnt_eq]
      constructor
      · rintro ⟨⟨h0, h1⟩, hc_dec⟩
        have hc := of_decide_eq_true hc_dec
        cases h0 with
        | inl ha0 =>
          cases h1 with
          | inl ha1 => rw [ha0, ha1] at hc; omega
          | inr ha1 =>
            right; funext i; dsimp only [w01]
            have := i.isLt; by_cases hi : i.val = 0
            · rw [if_pos hi]; have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi; rw [hi0, ha0]
            · rw [if_neg hi]; have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by show i.val = 1; omega); rw [hi1, ha1]
        | inr ha0 =>
          cases h1 with
          | inl ha1 =>
            left; funext i; dsimp only [w10]
            have := i.isLt; by_cases hi : i.val = 0
            · rw [if_pos hi]; have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi; rw [hi0, ha0]
            · rw [if_neg hi]; have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by show i.val = 1; omega); rw [hi1, ha1]
          | inr ha1 => rw [ha0, ha1] at hc; omega
      · intro hor
        cases hor with
        | inl h => subst h; exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, decide_eq_true rfl⟩
        | inr h => subst h; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, decide_eq_true rfl⟩
    rw [hiff]
  have he2_val : ∀ a : Weight 2, (elemSym R 2 2).coeff a =
      if weightEqBool a w11 then R.one else R.zero := by
    intro a
    dsimp only [elemSym]
    have hiff : (isZeroOneWeight a && decide (weightOnesCount a = 2)) = weightEqBool a w11 := by
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, weightEqBool_iff]
      have hcnt_eq : weightOnesCount a =
          (if a ⟨0, by omega⟩ = 1 then 1 else 0) + (if a ⟨1, by omega⟩ = 1 then 1 else 0) := by
        dsimp only [weightOnesCount]
        have hfr : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
        rw [hfr, List.filter_cons, List.filter_cons, List.filter_nil]
        by_cases h0 : a ⟨0, by omega⟩ = 1 <;> by_cases h1 : a ⟨1, by omega⟩ = 1
        · rw [decide_eq_true h0, decide_eq_true h1, if_pos h0, if_pos h1]; rfl
        · rw [decide_eq_true h0, decide_eq_false h1, if_pos h0, if_neg h1]; rfl
        · rw [decide_eq_false h0, decide_eq_true h1, if_neg h0, if_pos h1]; rfl
        · rw [decide_eq_false h0, decide_eq_false h1, if_neg h0, if_neg h1]; rfl
      rw [hcnt_eq]
      constructor
      · rintro ⟨_, hc_dec⟩
        have hc := of_decide_eq_true hc_dec
        have h0 : a ⟨0, by omega⟩ = 1 := by
          apply Classical.byContradiction; intro h
          by_cases h1 : a ⟨1, by omega⟩ = 1
          · rw [if_neg h, if_pos h1] at hc; omega
          · rw [if_neg h, if_neg h1] at hc; omega
        have h1 : a ⟨1, by omega⟩ = 1 := by
          apply Classical.byContradiction; intro h
          rw [if_pos h0, if_neg h] at hc; omega
        funext i; dsimp only [w11]
        have := i.isLt; by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi; rw [hi0, h0]
        · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by show i.val = 1; omega); rw [hi1, h1]
      · intro h; subst h
        refine ⟨List.all_eq_true.mpr fun _ _ => decide_eq_true (Or.inr rfl), decide_eq_true rfl⟩
    rw [hiff]
  have hrho2 : ∀ a : Weight 2, twoRhoPair a = a ⟨0, by omega⟩ - a ⟨1, by omega⟩ := by
    intro a
    dsimp only [twoRhoPair]
    have hfr : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
    rw [hfr, List.map_cons, List.map_cons, List.map_nil, intListSum, intListSum, intListSum]
    simp only [Int.ofNat_eq_natCast]; omega
  intro mu
  dsimp only [lpAdd]
  rw [hT1_sq mu, lpMul_const_left, hT2 mu, lpMul_const_left]
  -- Simplify S(T_1)^2 coefficient
  have hsq_coeff :
      (lpMul (lpMul (lpConst R 2 (ringPow R qhalf (1 * (2 - 1)))) (elemSym R 2 1))
             (lpMul (lpConst R 2 (ringPow R qhalf (1 * (2 - 1)))) (elemSym R 2 1))).coeff mu =
      R.mul (R.mul qhalf qhalf) ((lpMul (elemSym R 2 1) (elemSym R 2 1)).coeff mu) := by
    have hpow1 : ringPow R qhalf (1 * (2 - 1)) = qhalf := by
      simp [ringPow, ring_mul_one]
    rw [hpow1]
    have h1 := lpMul_assoc (lpConst R 2 qhalf) (elemSym R 2 1) (lpMul (lpConst R 2 qhalf) (elemSym R 2 1)) mu
    rw [h1, lpMul_const_left]
    have h2 := lpMul_comm (elemSym R 2 1) (lpMul (lpConst R 2 qhalf) (elemSym R 2 1)) mu
    rw [h2, lpMul_assoc (lpConst R 2 qhalf) (elemSym R 2 1) (elemSym R 2 1) mu, lpMul_const_left,
        ← R.mul_assoc]
  rw [hsq_coeff]
  have he1_sq : (lpMul (elemSym R 2 1) (elemSym R 2 1)).coeff mu =
      R.add ((elemSym R 2 1).coeff (weightSub mu w10)) ((elemSym R 2 1).coeff (weightSub mu w01)) := by
    dsimp only [lpMul]
    have hnd12 : ([w10, w01] : List (Weight 2)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
      intro h
      have heq := List.mem_singleton.mp h
      have := congrFun heq ⟨0, by omega⟩
      dsimp only [w10, w01] at this; omega
    have hsub : ringSum R ((elemSym R 2 1).supp.map fun a =>
        R.mul ((elemSym R 2 1).coeff a) ((elemSym R 2 1).coeff (weightSub mu a))) =
        ringSum R ([w10, w01].map fun a =>
        R.mul ((elemSym R 2 1).coeff a) ((elemSym R 2 1).coeff (weightSub mu a))) := by
      apply ringSum_nodup_subset R (elemSym R 2 1).supp [w10, w01] (elemSym R 2 1).supp_nodup hnd12
      · intro a hne
        apply (elemSym R 2 1).supp_spec; intro h0; rw [h0, ring_zero_mul] at hne; exact hne rfl
      · intro a hne
        have ha : (elemSym R 2 1).coeff a ≠ R.zero := fun h0 => hne (by rw [h0, ring_zero_mul])
        rw [he1_val a] at ha
        have hor : (weightEqBool a w10 || weightEqBool a w01) = true := by
          cases hq' : (weightEqBool a w10 || weightEqBool a w01)
          · rw [hq'] at ha; exact absurd rfl ha
          · rfl
        cases (Bool.or_eq_true _ _).mp hor with
        | inl h => rw [(weightEqBool_iff a w10).mp h]; exact List.mem_cons_self
        | inr h => rw [(weightEqBool_iff a w01).mp h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [hsub, List.map_cons, List.map_cons, List.map_nil, ringSum, ringSum, ringSum, ring_add_zero]
    have hc10 : (elemSym R 2 1).coeff w10 = R.one := by
      rw [he1_val w10, (weightEqBool_iff w10 w10).mpr rfl]; rfl
    have hc01 : (elemSym R 2 1).coeff w01 = R.one := by
      rw [he1_val w01, (weightEqBool_iff w01 w01).mpr rfl, Bool.or_true]; rfl
    rw [hc10, hc01, R.one_mul, R.one_mul]
  rw [he1_sq, he1_val, he1_val, he2_val]
  have hpow0 : ringPow R qhalf (2 * (2 - 2)) = R.one := rfl
  rw [hpow0, R.one_mul]
  -- Now compare LHS and RHS by case analysis on mu
  dsimp only [satakeTransform, gl2HeckeT20, deltaBHalf]
  have h10_10 : weightEqBool (weightSub mu w10) w10 = weightEqBool mu w20 := by
    apply Bool.eq_iff_iff.mpr; rw [weightEqBool_iff, weightEqBool_iff]
    constructor
    · intro h; funext i; have := congrFun h i; dsimp only [weightSub, w10, w20] at this ⊢; by_cases hi : i.val = 0 <;> simp [hi] at this ⊢ <;> omega
    · intro h; subst h; funext i; dsimp only [weightSub, w10, w20]; by_cases hi : i.val = 0 <;> simp [hi]
  have h10_01 : weightEqBool (weightSub mu w10) w01 = weightEqBool mu w11 := by
    apply Bool.eq_iff_iff.mpr; rw [weightEqBool_iff, weightEqBool_iff]
    constructor
    · intro h; funext i; have := congrFun h i; dsimp only [weightSub, w10, w01, w11] at this ⊢; by_cases hi : i.val = 0 <;> simp [hi] at this ⊢ <;> omega
    · intro h; subst h; funext i; dsimp only [weightSub, w10, w01, w11]; by_cases hi : i.val = 0 <;> simp [hi]
  have h01_10 : weightEqBool (weightSub mu w01) w10 = weightEqBool mu w11 := by
    apply Bool.eq_iff_iff.mpr; rw [weightEqBool_iff, weightEqBool_iff]
    constructor
    · intro h; funext i; have := congrFun h i; dsimp only [weightSub, w10, w01, w11] at this ⊢; by_cases hi : i.val = 0 <;> simp [hi] at this ⊢ <;> omega
    · intro h; subst h; funext i; dsimp only [weightSub, w10, w01, w11]; by_cases hi : i.val = 0 <;> simp [hi]
  have h01_01 : weightEqBool (weightSub mu w01) w01 = weightEqBool mu w02 := by
    apply Bool.eq_iff_iff.mpr; rw [weightEqBool_iff, weightEqBool_iff]
    constructor
    · intro h; funext i; have := congrFun h i; dsimp only [weightSub, w01, w02] at this ⊢; by_cases hi : i.val = 0 <;> simp [hi] at this ⊢ <;> omega
    · intro h; subst h; funext i; dsimp only [weightSub, w01, w02]; by_cases hi : i.val = 0 <;> simp [hi]
  rw [h10_10, h10_01, h01_10, h01_01]
  have h20_11 : w20 ≠ w11 := fun h => by have := congrFun h ⟨0, by omega⟩; dsimp only [w20, w11] at this; omega
  have h20_02 : w20 ≠ w02 := fun h => by have := congrFun h ⟨0, by omega⟩; dsimp only [w20, w02] at this; omega
  have h11_02 : w11 ≠ w02 := fun h => by have := congrFun h ⟨0, by omega⟩; dsimp only [w11, w02] at this; omega
  cases h20 : weightEqBool mu w20 with
  | true =>
    have heq := (weightEqBool_iff mu w20).mp h20; subst heq
    have h11f : weightEqBool w20 w11 = false := Bool.eq_false_iff.mpr fun h => h20_11 ((weightEqBool_iff _ _).mp h)
    have h02f : weightEqBool w20 w02 = false := Bool.eq_false_iff.mpr fun h => h20_02 ((weightEqBool_iff _ _).mp h)
    change R.mul (ringZPow R qhalf qhalf_inv (- twoRhoPair w20)) _ = _
    simp only [h11f, h02f, Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, ring_add_zero, ring_mul_zero, ring_mul_one]
    rw [hrho2 w20]
    have hval : - (w20 ⟨0, by omega⟩ - w20 ⟨1, by omega⟩) = Int.negSucc 1 := rfl
    rw [hval, ringZPow, ringPow, ringPow, ringPow, ring_mul_one]
    rw [← R.mul_assoc, R.mul_assoc qhalf_inv qhalf_inv (R.mul qhalf qhalf),
        ← R.mul_assoc qhalf_inv qhalf qhalf, R.mul_comm qhalf_inv qhalf, hq, R.one_mul,
        R.mul_comm qhalf_inv qhalf, hq, R.one_mul]
  | false =>
    cases h11 : weightEqBool mu w11 with
    | true =>
      have heq := (weightEqBool_iff mu w11).mp h11; subst heq
      have h02f : weightEqBool w11 w02 = false := Bool.eq_false_iff.mpr fun h => h11_02 ((weightEqBool_iff _ _).mp h)
      change R.mul (ringZPow R qhalf qhalf_inv (- twoRhoPair w11)) _ = _
      simp only [h02f, Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true, ring_mul_one]
      rw [hrho2 w11]
      have hval : - (w11 ⟨0, by omega⟩ - w11 ⟨1, by omega⟩) = Int.ofNat 0 := rfl
      rw [hval, ringZPow, ringPow, R.one_mul, R.left_distrib, ring_mul_one]
      have hneg_add : R.neg (R.add (R.mul qhalf qhalf) R.one) =
          R.add (R.neg (R.mul qhalf qhalf)) (R.neg R.one) := by
        have h : R.add (R.add (R.mul qhalf qhalf) R.one) (R.neg (R.add (R.mul qhalf qhalf) R.one)) =
            R.add (R.add (R.mul qhalf qhalf) R.one) (R.add (R.neg (R.mul qhalf qhalf)) (R.neg R.one)) := by
          rw [ring_add_right_neg, R.add_assoc (R.mul qhalf qhalf), ← R.add_assoc R.one,
              R.add_comm R.one (R.neg (R.mul qhalf qhalf)), R.add_assoc (R.neg (R.mul qhalf qhalf)),
              ring_add_right_neg, ring_add_zero, ring_add_right_neg]
        exact ring_add_left_cancel R h
      rw [hneg_add, R.add_assoc (R.mul qhalf qhalf), ← R.add_assoc (R.mul qhalf qhalf) (R.neg (R.mul qhalf qhalf)),
          ring_add_right_neg, R.zero_add]
    | false =>
      cases h02 : weightEqBool mu w02 with
      | true =>
        have heq := (weightEqBool_iff mu w02).mp h02; subst heq
        change R.mul (ringZPow R qhalf qhalf_inv (- twoRhoPair w02)) _ = _
        simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true, R.zero_add, ring_mul_one, ring_mul_zero, ring_add_zero]
        rw [hrho2 w02]
        have hval : - (w02 ⟨0, by omega⟩ - w02 ⟨1, by omega⟩) = Int.ofNat 2 := rfl
        rw [hval, ringZPow, ringPow, ringPow, ringPow, ring_mul_one]
      | false =>
        change R.mul (ringZPow R qhalf qhalf_inv (- twoRhoPair mu)) _ = _
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, R.zero_add, ring_mul_zero]

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_419199.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R qhalf qhalf_inv hq n f1 f2 chi
    refine ⟨heckeEigenval_eq_lpEval_satake R qhalf qhalf_inv f1 chi,
            satakeTransform_mul R qhalf qhalf_inv hq f1 f2, ?_⟩
    rw [heckeEigenval_eq_lpEval_satake, lpEval_congr (satakeTransform_mul R qhalf qhalf_inv hq f1 f2) chi,
        lpEval_mul, ← heckeEigenval_eq_lpEval_satake, ← heckeEigenval_eq_lpEval_satake]
  · intro R qhalf qhalf_inv hq n k _
    refine ⟨satake_fundamentalHeckeTk R qhalf qhalf_inv hq n k,
            isWeylInv_of_lpEq (satake_fundamentalHeckeTk R qhalf qhalf_inv hq n k)
              (isWeylInv_const_mul _ _ (elemSym_isWeylInv R n k)),
            isWeylInv_of_lpEq (satake_detInv_eq R qhalf qhalf_inv n) (detInv_isWeylInv R n),
            satake_Tn_mul_detInv R qhalf qhalf_inv hq n⟩
  · intro R qhalf qhalf_inv hq n p hinv
    exact satake_surjective R qhalf qhalf_inv hq p hinv
  · intro R qhalf qhalf_inv hq n B hB terms hnd hdom hzero
    exact satake_injective_of_domTriangular R qhalf qhalf_inv hq B hB terms hnd hdom hzero
  · intro R qhalf qhalf_inv hq
    exact gl2_hecke_T20_relation R qhalf qhalf_inv hq
