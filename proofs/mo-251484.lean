import OMAStatements.S_mo_251484

open OMA.S_mo_251484

/-! ## Private Group and Normal Subgroup Helpers -/

private theorem mul_left_cancel (G : FinGroup) {a b c : Fin G.n}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) (G.mul a c) :=
    congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem mul_right_inv (G : FinGroup) (a : Fin G.n) :
    G.mul a (G.inv a) = G.one := by
  apply mul_left_cancel G (a := G.inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one]

private theorem inv_inv (G : FinGroup) (a : Fin G.n) :
    G.inv (G.inv a) = a := by
  apply mul_left_cancel G (a := G.inv a)
  rw [mul_right_inv, G.mul_left_inv]

private theorem findFinAux_spec {k : Nat} (p : Fin k → Bool) (fb : Fin k) :
    ∀ (i : Nat) (hi : i ≤ k),
      (∃ a : Fin k, a.val < i ∧ p a = true) →
      p (findFinAux p fb i hi) = true
  | 0, _, ⟨_, hlt, _⟩ => absurd hlt (Nat.not_lt_zero _)
  | i + 1, hi, ⟨a, hlt, hpa⟩ => by
      dsimp [findFinAux]
      cases hlast : p ⟨i, hi⟩
      · simp
        apply findFinAux_spec p fb i (Nat.le_of_lt hi)
        refine ⟨a, ?_, hpa⟩
        have hne : a.val ≠ i := by
          intro heq
          have ha : a = ⟨i, hi⟩ := Fin.ext heq
          rw [ha] at hpa
          rw [hpa] at hlast
          exact Bool.noConfusion hlast
        omega
      · simp [hlast]

private theorem preimageN_incl (G : FinGroup) (N : NormalSubgroup G)
    {g : Fin G.n} (hg : N.mem g = true) :
    N.incl (preimageN G N g) = g := by
  have hex : ∃ a : Fin N.m, a.val < N.m ∧ decide (N.incl a = g) = true := by
    rcases (N.mem_iff g).mp hg with ⟨a, ha⟩
    exact ⟨a, a.isLt, decide_eq_true ha⟩
  have hspec := findFinAux_spec (fun a : Fin N.m => decide (N.incl a = g))
    ⟨0, N.pos⟩ N.m (Nat.le_refl N.m) hex
  exact of_decide_eq_true hspec

private theorem preimageN_of_incl (G : FinGroup) (N : NormalSubgroup G) (a : Fin N.m) :
    preimageN G N (N.incl a) = a := by
  apply N.incl_inj
  have hmem : N.mem (N.incl a) = true := (N.mem_iff (N.incl a)).mpr ⟨a, rfl⟩
  exact preimageN_incl G N hmem

private theorem conjN_mem (G : FinGroup) (N : NormalSubgroup G)
    (g : Fin G.n) (a : Fin N.m) :
    N.mem (G.mul (G.mul (G.inv g) (N.incl a)) g) = true := by
  have ha : N.mem (N.incl a) = true := (N.mem_iff (N.incl a)).mpr ⟨a, rfl⟩
  have h := N.normal (G.inv g) (N.incl a) ha
  rw [inv_inv] at h
  exact h

private theorem conjN_incl (G : FinGroup) (N : NormalSubgroup G)
    (g : Fin G.n) (a : Fin N.m) :
    N.incl (conjN G N g a) = G.mul (G.mul (G.inv g) (N.incl a)) g :=
  preimageN_incl G N (conjN_mem G N g a)

private theorem conjN_inv_left (G : FinGroup) (N : NormalSubgroup G)
    (g : Fin G.n) (a : Fin N.m) :
    conjN G N (G.inv g) (conjN G N g a) = a := by
  apply N.incl_inj
  rw [conjN_incl, conjN_incl, inv_inv]
  rw [← G.mul_assoc g (G.mul (G.inv g) (N.incl a)) g, ← G.mul_assoc g (G.inv g) (N.incl a),
      mul_right_inv, G.one_mul, G.mul_assoc (N.incl a), mul_right_inv, G.mul_one]

private theorem conjN_inv_right (G : FinGroup) (N : NormalSubgroup G)
    (g : Fin G.n) (a : Fin N.m) :
    conjN G N g (conjN G N (G.inv g) a) = a := by
  have h := conjN_inv_left G N (G.inv g) a
  rw [inv_inv] at h
  exact h

/-! ## Private `CharRing` Helpers -/

private theorem add_zero (R : CharRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem add_left_cancel (R : CharRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem add_right_cancel (R : CharRing) {a b c : R.Carrier}
    (h : R.add a c = R.add b c) : a = b := by
  apply add_left_cancel R (a := c)
  rw [R.add_comm c a, R.add_comm c b]
  exact h

private theorem mul_one (R : CharRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem right_distrib (R : CharRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem mul_zero (R : CharRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, add_zero]
  exact add_left_cancel R h

private theorem zero_mul (R : CharRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem conj_zero (R : CharRing) : R.conj R.zero = R.zero := by
  have h : R.add (R.conj R.zero) (R.conj R.zero) = R.add (R.conj R.zero) R.zero := by
    rw [← R.conj_add, R.zero_add, add_zero]
  exact add_left_cancel R h

private theorem natCast_eq_rec (R : CharRing) :
    ∀ k : Nat, natCast R k = Nat.rec R.zero (fun _ acc => R.add acc R.one) k
  | 0 => rfl
  | k + 1 => by
      dsimp [natCast]
      rw [natCast_eq_rec R k]

private theorem natCast_pos_cancel (R : CharRing) {k : Nat} {a b : R.Carrier}
    (hk : 0 < k) (h : R.mul (natCast R k) a = R.mul (natCast R k) b) : a = b := by
  rw [natCast_eq_rec] at h
  exact R.nat_pos_cancel k a b hk h

private theorem natCast_pos_cancel_right (R : CharRing) {k : Nat} {a b : R.Carrier}
    (hk : 0 < k) (h : R.mul a (natCast R k) = R.mul b (natCast R k)) : a = b := by
  apply natCast_pos_cancel R hk
  rw [R.mul_comm (natCast R k) a, R.mul_comm (natCast R k) b]
  exact h

private theorem natCast_add (R : CharRing) (m : Nat) :
    ∀ n : Nat, natCast R (m + n) = R.add (natCast R m) (natCast R n)
  | 0 => by dsimp [natCast]; rw [add_zero]
  | n + 1 => by
      change natCast R ((m + n) + 1) = R.add (natCast R m) (R.add (natCast R n) R.one)
      dsimp [natCast]
      rw [natCast_add R m n, R.add_assoc]

private theorem natCast_mul (R : CharRing) (m : Nat) :
    ∀ n : Nat, natCast R (m * n) = R.mul (natCast R m) (natCast R n)
  | 0 => by dsimp [natCast]; rw [mul_zero]
  | n + 1 => by
      rw [Nat.mul_succ, natCast_add, natCast_mul R m n]
      dsimp [natCast]
      rw [R.left_distrib, mul_one]

private theorem natCast_conj (R : CharRing) :
    ∀ k : Nat, R.conj (natCast R k) = natCast R k
  | 0 => conj_zero R
  | k + 1 => by
      dsimp [natCast]
      rw [R.conj_add, natCast_conj R k, R.conj_one]

private theorem natCast_ne_zero (R : CharRing) {k : Nat} (hk : 0 < k) :
    natCast R k ≠ R.zero := by
  intro h0
  have hmul : R.mul (natCast R k) R.one = R.mul (natCast R k) R.zero := by
    rw [h0, zero_mul, zero_mul]
  exact R.one_ne_zero (natCast_pos_cancel R hk hmul)

private theorem natCast_inj (R : CharRing) :
    ∀ {m n : Nat}, natCast R m = natCast R n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => absurd h.symm (natCast_ne_zero R (Nat.succ_pos n))
  | m + 1, 0, h => absurd h (natCast_ne_zero R (Nat.succ_pos m))
  | m + 1, n + 1, h => by
      dsimp [natCast] at h
      have h1 := add_right_cancel R h
      exact congrArg Nat.succ (natCast_inj R h1)

/-! ## Private Finite Sum Helpers -/

private def finSumNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => finSumNat (fun i : Fin k => f i.castSucc) + f (Fin.last k)

private theorem finSum_congr (R : CharRing) :
    ∀ {k : Nat} {f g : Fin k → R.Carrier},
      (∀ i, f i = g i) → finSum R f = finSum R g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      dsimp [finSum]
      rw [finSum_congr R (fun i : Fin k => h i.castSucc), h (Fin.last k)]

private theorem finSum_zero (R : CharRing) :
    ∀ {k : Nat}, finSum R (fun _ : Fin k => R.zero) = R.zero
  | 0 => rfl
  | k + 1 => by
      dsimp [finSum]
      rw [finSum_zero R, R.zero_add]

private theorem finSum_add (R : CharRing) :
    ∀ {k : Nat} (f g : Fin k → R.Carrier),
      finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g)
  | 0, _, _ => by dsimp [finSum]; rw [R.zero_add]
  | k + 1, f, g => by
      dsimp [finSum]
      rw [finSum_add R (fun i : Fin k => f i.castSucc) (fun i : Fin k => g i.castSucc)]
      rw [R.add_assoc, R.add_assoc]
      apply congrArg (R.add (finSum R (fun i : Fin k => f i.castSucc)))
      rw [← R.add_assoc (finSum R (fun i : Fin k => g i.castSucc)),
          R.add_comm (finSum R (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
          R.add_assoc]

private theorem finSum_mul_left (R : CharRing) (c : R.Carrier) :
    ∀ {k : Nat} (f : Fin k → R.Carrier),
      R.mul c (finSum R f) = finSum R (fun i => R.mul c (f i))
  | 0, _ => mul_zero R c
  | k + 1, f => by
      dsimp [finSum]
      rw [R.left_distrib, finSum_mul_left R c (fun i : Fin k => f i.castSucc)]

private theorem finSum_mul_right (R : CharRing) (c : R.Carrier) :
    ∀ {k : Nat} (f : Fin k → R.Carrier),
      R.mul (finSum R f) c = finSum R (fun i => R.mul (f i) c)
  | 0, _ => zero_mul R c
  | k + 1, f => by
      dsimp [finSum]
      rw [right_distrib, finSum_mul_right R c (fun i : Fin k => f i.castSucc)]

private theorem finSum_conj (R : CharRing) :
    ∀ {k : Nat} (f : Fin k → R.Carrier),
      R.conj (finSum R f) = finSum R (fun i => R.conj (f i))
  | 0, _ => conj_zero R
  | k + 1, f => by
      dsimp [finSum]
      rw [R.conj_add, finSum_conj R (fun i : Fin k => f i.castSucc)]

private theorem finSum_const (R : CharRing) (c : R.Carrier) :
    ∀ {k : Nat}, finSum R (fun _ : Fin k => c) = R.mul (natCast R k) c
  | 0 => by dsimp [finSum, natCast]; rw [zero_mul]
  | k + 1 => by
      dsimp [finSum, natCast]
      rw [finSum_const R c (k := k), right_distrib, R.one_mul]

private theorem finSum_swap (R : CharRing) :
    ∀ {k l : Nat} (f : Fin k → Fin l → R.Carrier),
      finSum R (fun i => finSum R (fun j => f i j)) =
      finSum R (fun j => finSum R (fun i => f i j))
  | 0, _, _ => by
      dsimp [finSum]
      exact (finSum_zero R).symm
  | k + 1, _, f => by
      dsimp [finSum]
      rw [finSum_swap R (fun i : Fin k => fun j => f i.castSucc j)]
      rw [← finSum_add R]

private theorem finSum_ite_eq (R : CharRing) :
    ∀ {k : Nat} (j : Fin k) (v : Fin k → R.Carrier),
      finSum R (fun i : Fin k => if i = j then v i else R.zero) = v j
  | 0, j, _ => Fin.elim0 j
  | k + 1, j, v => by
      dsimp [finSum]
      by_cases hj : j.val < k
      · have hlast : Fin.last k ≠ j := by
          intro h
          have hv : k = j.val := congrArg Fin.val h
          omega
        rw [if_neg hlast, add_zero]
        have heq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
        have hsum :
            finSum R (fun i : Fin k => if i.castSucc = j then v i.castSucc else R.zero) =
            finSum R (fun i : Fin k => if i = ⟨j.val, hj⟩ then v i.castSucc else R.zero) := by
          apply finSum_congr
          intro i
          have hiff : (i.castSucc = j) ↔ (i = ⟨j.val, hj⟩) := by
            constructor
            · intro h; apply Fin.ext; exact (congrArg Fin.val h : i.val = j.val)
            · intro h; apply Fin.ext; exact (congrArg Fin.val h : i.val = j.val)
          by_cases hi : i = ⟨j.val, hj⟩
          · rw [if_pos (hiff.mpr hi), if_pos hi]
          · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
        rw [hsum, finSum_ite_eq R ⟨j.val, hj⟩ (fun i : Fin k => v i.castSucc)]
        rw [← heq]
      · have hlast : Fin.last k = j := by
          apply Fin.ext
          dsimp [Fin.last]
          have := j.isLt
          omega
        rw [if_pos hlast]
        have hzero :
            finSum R (fun i : Fin k => if i.castSucc = j then v i.castSucc else R.zero) =
            finSum R (fun _ : Fin k => R.zero) := by
          apply finSum_congr
          intro i
          have hne : i.castSucc ≠ j := by
            intro h
            have hv : i.val = j.val := congrArg Fin.val h
            have := i.isLt
            omega
          rw [if_neg hne]
        rw [hzero, finSum_zero, R.zero_add, hlast]

private theorem finSum_bij (R : CharRing) {k : Nat} (e eInv : Fin k → Fin k)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ i, e (eInv i) = i) (f : Fin k → R.Carrier) :
    finSum R (fun i => f (e i)) = finSum R f := by
  have h1 : finSum R (fun i => f (e i)) =
      finSum R (fun i => finSum R (fun j => if j = e i then f j else R.zero)) := by
    apply finSum_congr
    intro i
    exact (finSum_ite_eq R (e i) f).symm
  rw [h1, finSum_swap]
  apply finSum_congr
  intro j
  have h2 : finSum R (fun i => if j = e i then f j else R.zero) =
      finSum R (fun i => if i = eInv j then f j else R.zero) := by
    apply finSum_congr
    intro i
    have hiff : (j = e i) ↔ (i = eInv j) := by
      constructor
      · intro h; rw [h, hl i]
      · intro h; rw [h, hr j]
    by_cases hi : i = eInv j
    · rw [if_pos (hiff.mpr hi), if_pos hi]
    · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
  rw [h2, finSum_ite_eq R (eInv j) (fun _ => f j)]

private theorem finSum_extZeroN (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (F : Fin G.n → R.Carrier) :
    finSum R (fun g : Fin G.n => if N.mem g then F g else R.zero) =
    finSum R (fun a : Fin N.m => F (N.incl a)) := by
  symm
  have h1 : finSum R (fun a : Fin N.m => F (N.incl a)) =
      finSum R (fun a : Fin N.m => finSum R (fun g : Fin G.n => if g = N.incl a then F g else R.zero)) := by
    apply finSum_congr
    intro a
    exact (finSum_ite_eq R (N.incl a) F).symm
  rw [h1, finSum_swap]
  apply finSum_congr
  intro g
  cases hmem : N.mem g
  · simp
    have hz : finSum R (fun a : Fin N.m => if g = N.incl a then F g else R.zero) =
        finSum R (fun _ : Fin N.m => R.zero) := by
      apply finSum_congr
      intro a
      have hne : g ≠ N.incl a := by
        intro heq
        have ht : N.mem g = true := (N.mem_iff g).mpr ⟨a, heq.symm⟩
        rw [ht] at hmem
        exact Bool.noConfusion hmem
      rw [if_neg hne]
    rw [hz, finSum_zero]
  · simp
    let a0 := preimageN G N g
    have ha0 : N.incl a0 = g := preimageN_incl G N hmem
    have hsum : finSum R (fun a : Fin N.m => if g = N.incl a then F g else R.zero) =
        finSum R (fun a : Fin N.m => if a = a0 then F g else R.zero) := by
      apply finSum_congr
      intro a
      have hiff : (g = N.incl a) ↔ (a = a0) := by
        constructor
        · intro heq; apply N.incl_inj; rw [ha0, heq]
        · intro heq; rw [heq, ha0]
      by_cases ha : a = a0
      · rw [if_pos (hiff.mpr ha), if_pos ha]
      · rw [if_neg (fun h => ha (hiff.mp h)), if_neg ha]
    rw [hsum, finSum_ite_eq R a0 (fun _ => F g)]

private theorem finSum_natCast (R : CharRing) :
    ∀ {k : Nat} (f : Fin k → Nat),
      finSum R (fun i => natCast R (f i)) = natCast R (finSumNat f)
  | 0, _ => rfl
  | k + 1, f => by
      dsimp [finSum, finSumNat]
      rw [finSum_natCast R (fun i : Fin k => f i.castSucc), natCast_add]

private theorem finSumNat_pos_exists :
    ∀ {k : Nat} {f : Fin k → Nat}, 0 < finSumNat f → ∃ i : Fin k, 0 < f i
  | 0, _, h => absurd h (Nat.not_lt_zero 0)
  | k + 1, f, h => by
      dsimp [finSumNat] at h
      by_cases hlast : 0 < f (Fin.last k)
      · exact ⟨Fin.last k, hlast⟩
      · have hprev : 0 < finSumNat (fun i : Fin k => f i.castSucc) := by omega
        rcases finSumNat_pos_exists hprev with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩

private theorem finSumNat_ge_term :
    ∀ {k : Nat} (f : Fin k → Nat) (i : Fin k), f i ≤ finSumNat f
  | 0, _, i => Fin.elim0 i
  | k + 1, f, i => by
      dsimp [finSumNat]
      by_cases hi : i.val < k
      · have h1 := finSumNat_ge_term (fun j : Fin k => f j.castSucc) ⟨i.val, hi⟩
        have heq : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [heq] at h1
        omega
      · have hlast : i = Fin.last k := by
          apply Fin.ext; dsimp [Fin.last]; have := i.isLt; omega
        rw [hlast]
        omega

/-! ## Part 1: Deligne-Lusztig Equivariance Implies `G`-Invariance -/

private theorem scaledInnerN_conj (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (g : Fin G.n) (f h : Fin N.m → R.Carrier) :
    scaledInnerN G N R (conjFuncN G N R g f) (conjFuncN G N R g h) =
    scaledInnerN G N R f h := by
  dsimp [scaledInnerN, conjFuncN]
  exact finSum_bij R (conjN G N g) (conjN G N (G.inv g))
    (conjN_inv_left G N g) (conjN_inv_right G N g)
    (fun a => R.mul (f a) (R.conj (h a)))

private theorem part1_dl_equivariance (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TN : NormalIrrTable G N R) (Idx : Type)
    (act : Fin G.n → Idx → Idx) (fam : Idx → Fin N.m → R.Carrier)
    (heq : ∀ g t a, conjFuncN G N R g (fam t) a = fam (act g t) a) :
    IsGInvariant G N R TN (UnipotentFromFamily G N R TN fam) := by
  intro g j ⟨t, hne⟩
  refine ⟨act g t, ?_⟩
  have hinner :
      scaledInnerN G N R (TN.theta (TN.conjIdx g j)) (fam (act g t)) =
      scaledInnerN G N R (TN.theta j) (fam t) := by
    have h1 :
        scaledInnerN G N R (TN.theta (TN.conjIdx g j)) (fam (act g t)) =
        scaledInnerN G N R (conjFuncN G N R g (TN.theta j)) (conjFuncN G N R g (fam t)) := by
      dsimp [scaledInnerN]
      apply finSum_congr
      intro a
      rw [TN.conj_eq g j a, heq g t a]
    rw [h1, scaledInnerN_conj]
  rw [hinner]
  exact hne

/-! ## Part 2: Frobenius Reciprocity, Conjugation Invariance, and Clifford's Orbit Theorem -/

private theorem scaledInnerN_res_theta (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (i : Fin TG.r) (j : Fin TN.r) :
    scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta j) =
    R.mul (natCast R (C.resMult i j)) (natCast R N.m) := by
  dsimp [scaledInnerN]
  have h1 :
      finSum R (fun a : Fin N.m => R.mul (resFunc G N R (TG.chi i) a) (R.conj (TN.theta j a))) =
      finSum R (fun a : Fin N.m =>
        finSum R (fun k : Fin TN.r =>
          R.mul (R.mul (natCast R (C.resMult i k)) (TN.theta k a)) (R.conj (TN.theta j a)))) := by
    apply finSum_congr
    intro a
    rw [C.res_decomp i a, finSum_mul_right]
  rw [h1, finSum_swap]
  have h2 :
      finSum R (fun k : Fin TN.r =>
        finSum R (fun a : Fin N.m =>
          R.mul (R.mul (natCast R (C.resMult i k)) (TN.theta k a)) (R.conj (TN.theta j a)))) =
      finSum R (fun k : Fin TN.r =>
        if k = j then R.mul (natCast R (C.resMult i k)) (natCast R N.m) else R.zero) := by
    apply finSum_congr
    intro k
    have hassoc :
        finSum R (fun a : Fin N.m =>
          R.mul (R.mul (natCast R (C.resMult i k)) (TN.theta k a)) (R.conj (TN.theta j a))) =
        R.mul (natCast R (C.resMult i k)) (scaledInnerN G N R (TN.theta k) (TN.theta j)) := by
      dsimp [scaledInnerN]
      rw [finSum_mul_left]
      apply finSum_congr
      intro a
      exact R.mul_assoc _ _ _
    rw [hassoc, TN.ortho k j]
    by_cases hkj : k = j
    · rw [if_pos hkj, if_pos hkj]
    · rw [if_neg hkj, if_neg hkj, mul_zero]
  rw [h2, finSum_ite_eq R j (fun k => R.mul (natCast R (C.resMult i k)) (natCast R N.m))]

private theorem scaledInnerN_theta_res (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (j : Fin TN.r) (i : Fin TG.r) :
    scaledInnerN G N R (TN.theta j) (resFunc G N R (TG.chi i)) =
    R.mul (natCast R (C.resMult i j)) (natCast R N.m) := by
  have hconj :
      R.conj (scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta j)) =
      scaledInnerN G N R (TN.theta j) (resFunc G N R (TG.chi i)) := by
    dsimp [scaledInnerN]
    rw [finSum_conj]
    apply finSum_congr
    intro a
    rw [R.conj_mul, R.conj_conj, R.mul_comm]
  rw [← hconj, scaledInnerN_res_theta, R.conj_mul, natCast_conj, natCast_conj]

private theorem scaledInner_scaledInd_chi_direct (G : FinGroup) (N : NormalSubgroup G)
    (R : CharRing) (TG : IrrTable G R) (θ : Fin N.m → R.Carrier) (i : Fin TG.r) :
    scaledInner G R (scaledInd G N R θ) (TG.chi i) =
    R.mul (natCast R G.n) (scaledInnerN G N R θ (resFunc G N R (TG.chi i))) := by
  dsimp [scaledInner, scaledInd]
  have h1 :
      finSum R (fun g : Fin G.n =>
        R.mul (finSum R (fun x : Fin G.n => extZeroN G N R θ (G.mul (G.mul (G.inv x) g) x)))
          (R.conj (TG.chi i g))) =
      finSum R (fun g : Fin G.n =>
        finSum R (fun x : Fin G.n =>
          R.mul (extZeroN G N R θ (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i g)))) := by
    apply finSum_congr
    intro g
    exact finSum_mul_right R _ _
  rw [h1, finSum_swap]
  have h2 :
      finSum R (fun x : Fin G.n =>
        finSum R (fun g : Fin G.n =>
          R.mul (extZeroN G N R θ (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i g)))) =
      finSum R (fun _ : Fin G.n =>
        finSum R (fun y : Fin G.n => R.mul (extZeroN G N R θ y) (R.conj (TG.chi i y)))) := by
    apply finSum_congr
    intro x
    let e : Fin G.n → Fin G.n := fun y => G.mul (G.mul x y) (G.inv x)
    let eInv : Fin G.n → Fin G.n := fun g => G.mul (G.mul (G.inv x) g) x
    have hl : ∀ y, eInv (e y) = y := by
      intro y
      dsimp [e, eInv]
      rw [← G.mul_assoc (G.inv x) (G.mul x y) (G.inv x), ← G.mul_assoc (G.inv x) x y,
          G.mul_left_inv, G.one_mul, G.mul_assoc y, G.mul_left_inv, G.mul_one]
    have hr : ∀ g, e (eInv g) = g := by
      intro g
      dsimp [e, eInv]
      rw [← G.mul_assoc x (G.mul (G.inv x) g) x, ← G.mul_assoc x (G.inv x) g,
          mul_right_inv, G.one_mul, G.mul_assoc g, mul_right_inv, G.mul_one]
    have hbij := finSum_bij R e eInv hl hr
      (fun g => R.mul (extZeroN G N R θ (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i g)))
    rw [← hbij]
    apply finSum_congr
    intro y
    have hconj1 : G.mul (G.mul (G.inv x) (e y)) x = y := hl y
    have hclass : TG.chi i (e y) = TG.chi i y := TG.isClass i x y
    rw [hconj1, hclass]
  rw [h2, finSum_const]
  apply congrArg (R.mul (natCast R G.n))
  have h3 :
      finSum R (fun y : Fin G.n => R.mul (extZeroN G N R θ y) (R.conj (TG.chi i y))) =
      finSum R (fun y : Fin G.n =>
        if N.mem y then R.mul (θ (preimageN G N y)) (R.conj (TG.chi i y)) else R.zero) := by
    apply finSum_congr
    intro y
    dsimp [extZeroN]
    cases N.mem y
    · simp [zero_mul]
    · simp
  rw [h3, finSum_extZeroN]
  dsimp [scaledInnerN, resFunc]
  apply finSum_congr
  intro a
  rw [preimageN_of_incl]

private theorem scaledInner_scaledInd_chi_decomp (G : FinGroup) (N : NormalSubgroup G)
    (R : CharRing) (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (j : Fin TN.r) (i : Fin TG.r) :
    scaledInner G R (scaledInd G N R (TN.theta j)) (TG.chi i) =
    R.mul (natCast R N.m) (R.mul (natCast R (C.indMult j i)) (natCast R G.n)) := by
  dsimp [scaledInner]
  have h1 :
      finSum R (fun g : Fin G.n => R.mul (scaledInd G N R (TN.theta j) g) (R.conj (TG.chi i g))) =
      R.mul (natCast R N.m)
        (finSum R (fun g : Fin G.n =>
          finSum R (fun k : Fin TG.r =>
            R.mul (R.mul (natCast R (C.indMult j k)) (TG.chi k g)) (R.conj (TG.chi i g))))) := by
    rw [finSum_mul_left]
    apply finSum_congr
    intro g
    rw [C.ind_decomp j g, R.mul_assoc, finSum_mul_right]
  rw [h1, finSum_swap]
  apply congrArg (R.mul (natCast R N.m))
  have h2 :
      finSum R (fun k : Fin TG.r =>
        finSum R (fun g : Fin G.n =>
          R.mul (R.mul (natCast R (C.indMult j k)) (TG.chi k g)) (R.conj (TG.chi i g)))) =
      finSum R (fun k : Fin TG.r =>
        if k = i then R.mul (natCast R (C.indMult j k)) (natCast R G.n) else R.zero) := by
    apply finSum_congr
    intro k
    have hassoc :
        finSum R (fun g : Fin G.n =>
          R.mul (R.mul (natCast R (C.indMult j k)) (TG.chi k g)) (R.conj (TG.chi i g))) =
        R.mul (natCast R (C.indMult j k)) (scaledInner G R (TG.chi k) (TG.chi i)) := by
      dsimp [scaledInner]
      rw [finSum_mul_left]
      apply finSum_congr
      intro g
      exact R.mul_assoc _ _ _
    rw [hassoc, TG.ortho k i]
    by_cases hki : k = i
    · rw [if_pos hki, if_pos hki]
    · rw [if_neg hki, if_neg hki, mul_zero]
  rw [h2, finSum_ite_eq R i (fun k => R.mul (natCast R (C.indMult j k)) (natCast R G.n))]

private theorem part2a_frobenius (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (j : Fin TN.r) (i : Fin TG.r) :
    C.indMult j i = C.resMult i j := by
  have h1 := scaledInner_scaledInd_chi_decomp G N R TG TN C j i
  have h2 := scaledInner_scaledInd_chi_direct G N R TG (TN.theta j) i
  rw [scaledInnerN_theta_res G N R TG TN C j i] at h2
  have heq :
      R.mul (natCast R N.m) (R.mul (natCast R (C.indMult j i)) (natCast R G.n)) =
      R.mul (natCast R N.m) (R.mul (natCast R (C.resMult i j)) (natCast R G.n)) := by
    rw [← h1, h2]
    rw [R.mul_comm (natCast R G.n), R.mul_assoc, R.mul_comm (natCast R N.m),
        ← R.mul_assoc, R.mul_comm]
  have h3 := natCast_pos_cancel R N.pos heq
  have h4 := natCast_pos_cancel_right R G.pos h3
  exact natCast_inj R h4

private theorem part2b_resMult_conj (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (i : Fin TG.r) (g : Fin G.n) (j : Fin TN.r) :
    C.resMult i (TN.conjIdx g j) = C.resMult i j := by
  have hres_conj : ∀ a : Fin N.m,
      conjFuncN G N R g (resFunc G N R (TG.chi i)) a = resFunc G N R (TG.chi i) a := by
    intro a
    dsimp [conjFuncN, resFunc]
    rw [conjN_incl]
    have hcl := TG.isClass i (G.inv g) (N.incl a)
    rw [inv_inv] at hcl
    exact hcl
  have h1 :
      scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta (TN.conjIdx g j)) =
      scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta j) := by
    have h2 :
        scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta (TN.conjIdx g j)) =
        scaledInnerN G N R (conjFuncN G N R g (resFunc G N R (TG.chi i)))
          (conjFuncN G N R g (TN.theta j)) := by
      dsimp [scaledInnerN]
      apply finSum_congr
      intro a
      rw [hres_conj a, TN.conj_eq g j a]
    rw [h2, scaledInnerN_conj]
  rw [scaledInnerN_res_theta, scaledInnerN_res_theta] at h1
  exact natCast_inj R (natCast_pos_cancel_right R N.pos h1)

private theorem part2c_clifford_orbit (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (i : Fin TG.r) (j₁ j₂ : Fin TN.r)
    (h1 : 0 < C.resMult i j₁) (h2 : 0 < C.resMult i j₂) :
    ∃ g : Fin G.n, TN.conjIdx g j₁ = j₂ := by
  have hdirect :
      scaledInnerN G N R (resFunc G N R (scaledInd G N R (TN.theta j₁))) (TN.theta j₂) =
      R.mul (natCast R N.m)
        (natCast R (finSumNat (fun x : Fin G.n => if TN.conjIdx x j₁ = j₂ then 1 else 0))) := by
    have hres_ind : ∀ a : Fin N.m,
        resFunc G N R (scaledInd G N R (TN.theta j₁)) a =
        finSum R (fun x : Fin G.n => TN.theta (TN.conjIdx x j₁) a) := by
      intro a
      dsimp [resFunc, scaledInd]
      apply finSum_congr
      intro x
      dsimp [extZeroN]
      rw [conjN_mem G N x a]
      simp
      exact TN.conj_eq x j₁ a
    dsimp [scaledInnerN]
    have hs1 :
        finSum R (fun a : Fin N.m =>
          R.mul (resFunc G N R (scaledInd G N R (TN.theta j₁)) a) (R.conj (TN.theta j₂ a))) =
        finSum R (fun a : Fin N.m =>
          finSum R (fun x : Fin G.n =>
            R.mul (TN.theta (TN.conjIdx x j₁) a) (R.conj (TN.theta j₂ a)))) := by
      apply finSum_congr
      intro a
      rw [hres_ind a, finSum_mul_right]
    rw [hs1, finSum_swap]
    have hs2 :
        finSum R (fun x : Fin G.n =>
          finSum R (fun a : Fin N.m =>
            R.mul (TN.theta (TN.conjIdx x j₁) a) (R.conj (TN.theta j₂ a)))) =
        finSum R (fun x : Fin G.n =>
          R.mul (natCast R N.m) (natCast R (if TN.conjIdx x j₁ = j₂ then 1 else 0))) := by
      apply finSum_congr
      intro x
      change scaledInnerN G N R (TN.theta (TN.conjIdx x j₁)) (TN.theta j₂) = _
      rw [TN.ortho]
      by_cases hx : TN.conjIdx x j₁ = j₂
      · rw [if_pos hx, if_pos hx]
        dsimp [natCast]
        rw [R.zero_add, mul_one]
      · rw [if_neg hx, if_neg hx]
        dsimp [natCast]
        rw [mul_zero]
    rw [hs2, ← finSum_mul_left, finSum_natCast]
  have hdecomp :
      scaledInnerN G N R (resFunc G N R (scaledInd G N R (TN.theta j₁))) (TN.theta j₂) =
      R.mul (natCast R N.m)
        (natCast R (N.m * finSumNat (fun k : Fin TG.r => C.indMult j₁ k * C.resMult k j₂))) := by
    dsimp [scaledInnerN]
    have hs1 :
        finSum R (fun a : Fin N.m =>
          R.mul (resFunc G N R (scaledInd G N R (TN.theta j₁)) a) (R.conj (TN.theta j₂ a))) =
        R.mul (natCast R N.m)
          (finSum R (fun a : Fin N.m =>
            finSum R (fun k : Fin TG.r =>
              R.mul (R.mul (natCast R (C.indMult j₁ k)) (resFunc G N R (TG.chi k) a))
                (R.conj (TN.theta j₂ a))))) := by
      rw [finSum_mul_left]
      apply finSum_congr
      intro a
      dsimp [resFunc]
      rw [C.ind_decomp j₁ (N.incl a), R.mul_assoc, finSum_mul_right]
    rw [hs1, finSum_swap]
    apply congrArg (R.mul (natCast R N.m))
    have hs2 :
        finSum R (fun k : Fin TG.r =>
          finSum R (fun a : Fin N.m =>
            R.mul (R.mul (natCast R (C.indMult j₁ k)) (resFunc G N R (TG.chi k) a))
              (R.conj (TN.theta j₂ a)))) =
        R.mul (natCast R N.m)
          (finSum R (fun k : Fin TG.r => natCast R (C.indMult j₁ k * C.resMult k j₂))) := by
      rw [finSum_mul_left]
      apply finSum_congr
      intro k
      have hassoc :
          finSum R (fun a : Fin N.m =>
            R.mul (R.mul (natCast R (C.indMult j₁ k)) (resFunc G N R (TG.chi k) a))
              (R.conj (TN.theta j₂ a))) =
          R.mul (natCast R (C.indMult j₁ k))
            (scaledInnerN G N R (resFunc G N R (TG.chi k)) (TN.theta j₂)) := by
        dsimp [scaledInnerN]
        rw [finSum_mul_left]
        apply finSum_congr
        intro a
        exact R.mul_assoc _ _ _
      rw [hassoc, scaledInnerN_res_theta, natCast_mul]
      rw [R.mul_comm (natCast R N.m), R.mul_assoc]
    rw [hs2, finSum_natCast, ← natCast_mul]
  rw [hdirect] at hdecomp
  have hcount :
      finSumNat (fun x : Fin G.n => if TN.conjIdx x j₁ = j₂ then 1 else 0) =
      N.m * finSumNat (fun k : Fin TG.r => C.indMult j₁ k * C.resMult k j₂) :=
    natCast_inj R (natCast_pos_cancel R N.pos hdecomp)
  have hterm_pos : 0 < C.indMult j₁ i * C.resMult i j₂ := by
    rw [part2a_frobenius G N R TG TN C j₁ i]
    exact Nat.mul_pos h1 h2
  have hsum_pos : 0 < finSumNat (fun k : Fin TG.r => C.indMult j₁ k * C.resMult k j₂) :=
    Nat.lt_of_lt_of_le hterm_pos (finSumNat_ge_term (fun k => C.indMult j₁ k * C.resMult k j₂) i)
  have hcount_pos : 0 < finSumNat (fun x : Fin G.n => if TN.conjIdx x j₁ = j₂ then 1 else 0) := by
    rw [hcount]
    exact Nat.mul_pos N.pos hsum_pos
  rcases finSumNat_pos_exists hcount_pos with ⟨g, hg⟩
  by_cases heq : TN.conjIdx g j₁ = j₂
  · exact ⟨g, heq⟩
  · rw [if_neg heq] at hg
    exact absurd hg (Nat.not_lt_zero 0)

/-! ## Part 3: Equivalence of Definition #1 and Sum-of-Unipotents Definition #2 -/

private theorem part3_def1_iff_def2Sum (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (U : Fin TN.r → Prop)
    (hU : IsGInvariant G N R TN U) (i : Fin TG.r) :
    IsUnipotentDef1 C U i ↔ IsUnipotentDef2Sum C U i := by
  constructor
  · rintro ⟨j₁, hUj₁, hpos₁⟩
    refine ⟨⟨j₁, hpos₁⟩, ?_⟩
    intro j₂ hpos₂
    rcases part2c_clifford_orbit G N R TG TN C i j₁ j₂ hpos₁ hpos₂ with ⟨g, hg⟩
    rw [← hg]
    exact hU g j₁ hUj₁
  · rintro ⟨⟨j, hpos⟩, hall⟩
    exact ⟨j, hall j hpos, hpos⟩

/-! ## Part 4: Exact Criterion for Strict (Irreducible) Definition #2 -/

private theorem part4_strict_criterion (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (C : ResIndCompat G N R TG TN) (U : Fin TN.r → Prop) (i : Fin TG.r) :
    IsUnipotentDef2Strict TG TN U i ↔
      ∃ j : Fin TN.r, U j ∧ C.resMult i j = 1 ∧ ∀ g : Fin G.n, TN.conjIdx g j = j := by
  constructor
  · rintro ⟨j, hUj, hres⟩
    have hmult : ∀ k : Fin TN.r, C.resMult i k = if j = k then 1 else 0 := by
      intro k
      have h1 := scaledInnerN_res_theta G N R TG TN C i k
      have h2 :
          scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta k) =
          scaledInnerN G N R (TN.theta j) (TN.theta k) := by
        dsimp [scaledInnerN]
        apply finSum_congr
        intro a
        rw [hres a]
      rw [h2, TN.ortho j k] at h1
      by_cases hjk : j = k
      · rw [if_pos hjk] at h1
        rw [if_pos hjk]
        have h3 : R.mul (natCast R (C.resMult i k)) (natCast R N.m) =
            R.mul (natCast R 1) (natCast R N.m) := by
          rw [← h1]
          dsimp [natCast]
          rw [R.zero_add, R.one_mul]
        exact natCast_inj R (natCast_pos_cancel_right R N.pos h3)
      · rw [if_neg hjk] at h1
        rw [if_neg hjk]
        have h3 : R.mul (natCast R (C.resMult i k)) (natCast R N.m) =
            R.mul (natCast R 0) (natCast R N.m) := by
          rw [← h1]
          dsimp [natCast]
          rw [zero_mul]
        exact natCast_inj R (natCast_pos_cancel_right R N.pos h3)
    have h1 : C.resMult i j = 1 := by
      rw [hmult j, if_pos rfl]
    refine ⟨j, hUj, h1, ?_⟩
    intro g
    by_cases hgj : TN.conjIdx g j = j
    · exact hgj
    · have hc := part2b_resMult_conj G N R TG TN C i g j
      rw [h1, hmult (TN.conjIdx g j), if_neg (fun h => hgj h.symm)] at hc
      exact Nat.noConfusion hc
  · rintro ⟨j, hUj, h1, hinv⟩
    refine ⟨j, hUj, ?_⟩
    intro a
    rw [C.res_decomp i a]
    have hsum :
        finSum R (fun k : Fin TN.r => R.mul (natCast R (C.resMult i k)) (TN.theta k a)) =
        finSum R (fun k : Fin TN.r => if k = j then TN.theta k a else R.zero) := by
      apply finSum_congr
      intro k
      by_cases hkj : k = j
      · rw [if_pos hkj, hkj, h1]
        dsimp [natCast]
        rw [R.zero_add, R.one_mul]
      · rw [if_neg hkj]
        have hzero : C.resMult i k = 0 := by
          cases hmk : C.resMult i k
          · rfl
          · have hposk : 0 < C.resMult i k := by rw [hmk]; exact Nat.succ_pos _
            have hposj : 0 < C.resMult i j := by rw [h1]; decide
            rcases part2c_clifford_orbit G N R TG TN C i j k hposj hposk with ⟨g, hg⟩
            rw [hinv g] at hg
            exact absurd hg.symm hkj
        rw [hzero]
        dsimp [natCast]
        rw [zero_mul]
    rw [hsum, finSum_ite_eq R j (fun k => TN.theta k a)]

/-! ## Parts 5-7: Concrete `D_8` Separations and Positive Realization -/

private theorem part5_d8_v4_separation :
    let U_V4 : Fin 4 → Prop := fun j => 2 ≤ j.val
    let V : Fin 5 := ⟨4, by decide⟩
    IsGInvariant D8 N_V4 intCharRing T_V4 U_V4 ∧
    IsUnipotentDef1 compat_V4 U_V4 V ∧
    IsUnipotentDef2Sum compat_V4 U_V4 V ∧
    ¬ IsUnipotentDef2Strict T_D8 T_V4 U_V4 V := by
  dsimp only
  have hInv : IsGInvariant D8 N_V4 intCharRing T_V4 (fun j : Fin 4 => 2 ≤ j.val) := by
    show ∀ (g : Fin 8) (j : Fin 4), 2 ≤ j.val → 2 ≤ (v4ConjIdx g j).val
    decide
  have hDef1 : IsUnipotentDef1 compat_V4 (fun j : Fin 4 => 2 ≤ j.val) ⟨4, by decide⟩ :=
    ⟨⟨2, by decide⟩, by decide, by decide⟩
  have hDef2Sum : IsUnipotentDef2Sum compat_V4 (fun j : Fin 4 => 2 ≤ j.val) ⟨4, by decide⟩ :=
    (part3_def1_iff_def2Sum D8 N_V4 intCharRing T_D8 T_V4 compat_V4
      (fun j : Fin 4 => 2 ≤ j.val) hInv ⟨4, by decide⟩).mp hDef1
  have hNotStrict : ¬ IsUnipotentDef2Strict T_D8 T_V4 (fun j : Fin 4 => 2 ≤ j.val) ⟨4, by decide⟩ := by
    rintro ⟨j, _, hres⟩
    have h0 := hres ⟨0, by decide⟩
    have hval : ∀ j : Fin 4, v4Theta j ⟨0, by decide⟩ = 1 := by decide
    change (2 : Int) = v4Theta j ⟨0, by decide⟩ at h0
    rw [hval j] at h0
    exact absurd h0 (by decide)
  exact ⟨hInv, hDef1, hDef2Sum, hNotStrict⟩

private theorem part6_d8_z2_separation :
    let U_Z2 : Fin 2 → Prop := fun j => j.val = 1
    let V : Fin 5 := ⟨4, by decide⟩
    (∀ g j, U_Z2 j → T_Z2.conjIdx g j = j) ∧
    IsUnipotentDef1 compat_Z2 U_Z2 V ∧
    ¬ IsUnipotentDef2Strict T_D8 T_Z2 U_Z2 V := by
  dsimp only
  refine ⟨fun _ _ _ => rfl, ⟨⟨1, by decide⟩, by decide, by decide⟩, ?_⟩
  rintro ⟨j, _, hres⟩
  have h0 := hres ⟨0, by decide⟩
  have hval : ∀ j : Fin 2, z2Theta j ⟨0, by decide⟩ = 1 := by decide
  change (2 : Int) = z2Theta j ⟨0, by decide⟩ at h0
  rw [hval j] at h0
  exact absurd h0 (by decide)

private theorem part7_d8_v4_positive :
    let U_V4_inv : Fin 4 → Prop := fun j => j.val < 2
    ∀ i : Fin 5,
      IsUnipotentDef1 compat_V4 U_V4_inv i ↔ IsUnipotentDef2Strict T_D8 T_V4 U_V4_inv i := by
  dsimp only
  intro i
  rw [part4_strict_criterion D8 N_V4 intCharRing T_D8 T_V4 compat_V4 (fun j : Fin 4 => j.val < 2) i]
  constructor
  · rintro ⟨j, hj, hpos⟩
    have h1 : ∀ (i : Fin 5) (j : Fin 4), j.val < 2 → 0 < v4ResMult i j → v4ResMult i j = 1 := by
      decide
    have h2 : ∀ (j : Fin 4) (g : Fin 8), j.val < 2 → v4ConjIdx g j = j := by
      decide
    exact ⟨j, hj, h1 i j hj hpos, fun g => h2 j g hj⟩
  · rintro ⟨j, hj, h1, _⟩
    exact ⟨j, hj, by rw [h1]; decide⟩

/-! ## Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_251484.main :=
  ⟨part1_dl_equivariance,
   fun G N R TG TN C =>
     ⟨part2a_frobenius G N R TG TN C,
      part2b_resMult_conj G N R TG TN C,
      part2c_clifford_orbit G N R TG TN C⟩,
   part3_def1_iff_def2Sum,
   part4_strict_criterion,
   part5_d8_v4_separation,
   part6_d8_z2_separation,
   part7_d8_v4_positive⟩
