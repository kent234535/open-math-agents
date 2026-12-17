import OMAStatements.S_mo_479841

open OMA.S_mo_479841

-- ============================================================
-- Part 1: Frobenius Ring Algebra & Deligne-Lusztig Drinfeld Curve
-- ============================================================

private lemma fr_add_zero {K : Type} (R : FrobRing K) (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma fr_add_neg_cancel {K : Type} (R : FrobRing K) (a : K) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

private lemma fr_mul_one {K : Type} (R : FrobRing K) (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma fr_right_distrib {K : Type} (R : FrobRing K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma fr_add_left_comm {K : Type} (R : FrobRing K) (a b c : K) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

private lemma fr_mul_left_comm {K : Type} (R : FrobRing K) (a b c : K) :
    R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

private lemma fr_add_left_cancel {K : Type} (R : FrobRing K) (a b c : K)
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, ← R.add_assoc, R.neg_add_cancel, R.zero_add] at h1
  exact h1

private lemma fr_neg_unique {K : Type} (R : FrobRing K) (a b : K)
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply fr_add_left_cancel R a
  rw [h, fr_add_neg_cancel]

private lemma fr_neg_zero {K : Type} (R : FrobRing K) : R.neg R.zero = R.zero :=
  (fr_neg_unique R R.zero R.zero (R.zero_add R.zero)).symm

private lemma fr_neg_neg {K : Type} (R : FrobRing K) (a : K) : R.neg (R.neg a) = a :=
  (fr_neg_unique R (R.neg a) a (R.neg_add_cancel a)).symm

private lemma fr_neg_add {K : Type} (R : FrobRing K) (a b : K) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply fr_neg_unique R (R.add a b)
  rw [R.add_assoc, fr_add_left_comm R b (R.neg a) (R.neg b), ← R.add_assoc,
      fr_add_neg_cancel, R.zero_add, fr_add_neg_cancel]

private lemma fr_mul_zero {K : Type} (R : FrobRing K) (a : K) : R.mul a R.zero = R.zero := by
  apply fr_add_left_cancel R (R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, fr_add_zero]

private lemma fr_mul_neg {K : Type} (R : FrobRing K) (a b : K) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply fr_neg_unique R (R.mul a b)
  rw [← R.left_distrib, fr_add_neg_cancel, fr_mul_zero]

private lemma fr_neg_mul {K : Type} (R : FrobRing K) (a b : K) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, fr_mul_neg, R.mul_comm]

private lemma fr_F_neg {K : Type} (R : FrobRing K) (a : K) : R.F (R.neg a) = R.neg (R.F a) := by
  apply fr_neg_unique R (R.F a)
  rw [← R.F_add, fr_add_neg_cancel, R.F_zero]

private lemma fr_add_four_swap {K : Type} (R : FrobRing K) (a b c d : K) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, fr_add_left_comm R b c d, ← R.add_assoc]

private lemma fr_det_mul_identity {K : Type} (R : FrobRing K) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K) :
    frobSub R
      (R.mul (R.add (R.mul a₁ a₂) (R.mul b₁ c₂)) (R.add (R.mul c₁ b₂) (R.mul d₁ d₂)))
      (R.mul (R.add (R.mul a₁ b₂) (R.mul b₁ d₂)) (R.add (R.mul c₁ a₂) (R.mul d₁ c₂))) =
    R.mul (frobSub R (R.mul a₁ d₁) (R.mul b₁ c₁)) (frobSub R (R.mul a₂ d₂) (R.mul b₂ c₂)) := by
  unfold frobSub
  have h1 : R.mul (R.add (R.mul a₁ a₂) (R.mul b₁ c₂)) (R.add (R.mul c₁ b₂) (R.mul d₁ d₂)) =
      R.add
        (R.add (R.mul (R.mul a₁ c₁) (R.mul a₂ b₂)) (R.mul (R.mul b₁ d₁) (R.mul c₂ d₂)))
        (R.add (R.mul (R.mul a₁ d₁) (R.mul a₂ d₂)) (R.mul (R.mul b₁ c₁) (R.mul b₂ c₂))) := by
    rw [fr_right_distrib, R.left_distrib, R.left_distrib]
    have t1 : R.mul (R.mul a₁ a₂) (R.mul c₁ b₂) = R.mul (R.mul a₁ c₁) (R.mul a₂ b₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R a₂ c₁ b₂, ← R.mul_assoc]
    have t2 : R.mul (R.mul a₁ a₂) (R.mul d₁ d₂) = R.mul (R.mul a₁ d₁) (R.mul a₂ d₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R a₂ d₁ d₂, ← R.mul_assoc]
    have t3 : R.mul (R.mul b₁ c₂) (R.mul c₁ b₂) = R.mul (R.mul b₁ c₁) (R.mul b₂ c₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R c₂ c₁ b₂, ← R.mul_assoc, R.mul_comm c₂ b₂]
    have t4 : R.mul (R.mul b₁ c₂) (R.mul d₁ d₂) = R.mul (R.mul b₁ d₁) (R.mul c₂ d₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R c₂ d₁ d₂, ← R.mul_assoc]
    rw [t1, t2, t3, t4, R.add_comm (R.mul (R.mul b₁ c₁) (R.mul b₂ c₂)), fr_add_four_swap]
  have h2 : R.mul (R.add (R.mul a₁ b₂) (R.mul b₁ d₂)) (R.add (R.mul c₁ a₂) (R.mul d₁ c₂)) =
      R.add
        (R.add (R.mul (R.mul a₁ c₁) (R.mul a₂ b₂)) (R.mul (R.mul b₁ d₁) (R.mul c₂ d₂)))
        (R.add (R.mul (R.mul a₁ d₁) (R.mul b₂ c₂)) (R.mul (R.mul b₁ c₁) (R.mul a₂ d₂))) := by
    rw [fr_right_distrib, R.left_distrib, R.left_distrib]
    have t1 : R.mul (R.mul a₁ b₂) (R.mul c₁ a₂) = R.mul (R.mul a₁ c₁) (R.mul a₂ b₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R b₂ c₁ a₂, ← R.mul_assoc, R.mul_comm b₂ a₂]
    have t2 : R.mul (R.mul a₁ b₂) (R.mul d₁ c₂) = R.mul (R.mul a₁ d₁) (R.mul b₂ c₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R b₂ d₁ c₂, ← R.mul_assoc]
    have t3 : R.mul (R.mul b₁ d₂) (R.mul c₁ a₂) = R.mul (R.mul b₁ c₁) (R.mul a₂ d₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R d₂ c₁ a₂, ← R.mul_assoc, R.mul_comm d₂ a₂]
    have t4 : R.mul (R.mul b₁ d₂) (R.mul d₁ c₂) = R.mul (R.mul b₁ d₁) (R.mul c₂ d₂) := by
      rw [R.mul_assoc, fr_mul_left_comm R d₂ d₁ c₂, ← R.mul_assoc, R.mul_comm d₂ c₂]
    rw [t1, t2, t3, t4, R.add_comm (R.mul (R.mul b₁ c₁) (R.mul a₂ d₂)), fr_add_four_swap]
  have h3 : R.mul (R.add (R.mul a₁ d₁) (R.neg (R.mul b₁ c₁)))
      (R.add (R.mul a₂ d₂) (R.neg (R.mul b₂ c₂))) =
      R.add
        (R.add (R.mul (R.mul a₁ d₁) (R.mul a₂ d₂)) (R.mul (R.mul b₁ c₁) (R.mul b₂ c₂)))
        (R.neg (R.add (R.mul (R.mul a₁ d₁) (R.mul b₂ c₂)) (R.mul (R.mul b₁ c₁) (R.mul a₂ d₂)))) := by
    rw [fr_right_distrib, R.left_distrib, R.left_distrib,
        fr_mul_neg, fr_neg_mul, fr_neg_mul, fr_mul_neg, fr_neg_neg,
        fr_neg_add, R.add_comm (R.neg (R.mul (R.mul b₁ c₁) (R.mul a₂ d₂))),
        fr_add_four_swap]
  rw [h1, h2, h3, fr_neg_add, fr_add_four_swap, fr_add_neg_cancel, R.zero_add]

private lemma sl2_one_fixed {K : Type} (R : FrobRing K) : IsSL2Fixed R (sl2MatOne R) := by
  refine ⟨R.F_one, R.F_zero, R.F_zero, R.F_one, ?_⟩
  unfold frobSub sl2MatOne
  rw [R.one_mul, fr_mul_zero, fr_neg_zero, fr_add_zero]

private lemma sl2_mul_fixed {K : Type} (R : FrobRing K) (g h : SL2Mat K)
    (hg : IsSL2Fixed R g) (hh : IsSL2Fixed R h) : IsSL2Fixed R (sl2MatMul R g h) := by
  rcases hg with ⟨hga, hgb, hgc, hgd, hgdet⟩
  rcases hh with ⟨hha, hhb, hhc, hhd, hhdet⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [sl2MatMul]; rw [R.F_add, R.F_mul, R.F_mul, hga, hha, hgb, hhc]
  · simp only [sl2MatMul]; rw [R.F_add, R.F_mul, R.F_mul, hga, hhb, hgb, hhd]
  · simp only [sl2MatMul]; rw [R.F_add, R.F_mul, R.F_mul, hgc, hha, hgd, hhc]
  · simp only [sl2MatMul]; rw [R.F_add, R.F_mul, R.F_mul, hgc, hhb, hgd, hhd]
  · simp only [sl2MatMul]
    rw [fr_det_mul_identity, hgdet, hhdet, R.one_mul]

private lemma sl2_inv_fixed {K : Type} (R : FrobRing K) (g : SL2Mat K)
    (hg : IsSL2Fixed R g) : IsSL2Fixed R (sl2MatInv R g) := by
  rcases hg with ⟨hga, hgb, hgc, hgd, hgdet⟩
  refine ⟨hgd, ?_, ?_, hga, ?_⟩
  · simp only [sl2MatInv]; rw [fr_F_neg, hgb]
  · simp only [sl2MatInv]; rw [fr_F_neg, hgc]
  · simp only [sl2MatInv, frobSub]
    rw [R.mul_comm g.d g.a, fr_neg_mul, fr_mul_neg, fr_neg_neg]
    exact hgdet

private lemma dlDet_sl2Act {K : Type} (R : FrobRing K) (g : SL2Mat K) (p : K × K)
    (hg : IsSL2Fixed R g) : dlDet R (sl2Act R g p) = dlDet R p := by
  rcases hg with ⟨hga, hgb, hgc, hgd, hgdet⟩
  unfold dlDet sl2Act
  simp only
  rw [R.F_add, R.F_mul, R.F_mul, hga, hgb, R.F_add, R.F_mul, R.F_mul, hgc, hgd]
  have hdet := fr_det_mul_identity R g.a g.b g.c g.d (R.F p.1) p.1 (R.F p.2) p.2
  rw [hgdet, R.one_mul] at hdet
  exact hdet

private lemma coxeter_one {K : Type} (R : FrobRing K) : IsCoxeterTorus R R.one := by
  unfold IsCoxeterTorus
  rw [R.F_one, R.one_mul]

private lemma coxeter_mul {K : Type} (R : FrobRing K) (t₁ t₂ : K)
    (h₁ : IsCoxeterTorus R t₁) (h₂ : IsCoxeterTorus R t₂) :
    IsCoxeterTorus R (R.mul t₁ t₂) := by
  unfold IsCoxeterTorus at *
  rw [R.F_mul, R.mul_assoc, fr_mul_left_comm R t₂ (R.F t₁) (R.F t₂),
      ← R.mul_assoc, h₁, R.one_mul, h₂]

private lemma dlDet_torusAct {K : Type} (R : FrobRing K) (t : K) (p : K × K) :
    dlDet R (torusAct R t p) = R.mul (R.mul t (R.F t)) (dlDet R p) := by
  unfold dlDet torusAct frobSub
  simp only
  rw [R.F_mul, R.F_mul, R.left_distrib, fr_mul_neg]
  have h1 : R.mul (R.mul (R.F t) (R.F p.1)) (R.mul t p.2) =
      R.mul (R.mul t (R.F t)) (R.mul (R.F p.1) p.2) := by
    rw [R.mul_assoc, fr_mul_left_comm R (R.F p.1) t p.2, ← R.mul_assoc, R.mul_comm (R.F t) t]
  have h2 : R.mul (R.mul t p.1) (R.mul (R.F t) (R.F p.2)) =
      R.mul (R.mul t (R.F t)) (R.mul p.1 (R.F p.2)) := by
    rw [R.mul_assoc, fr_mul_left_comm R p.1 (R.F t) (R.F p.2), ← R.mul_assoc]
  rw [h1, h2]

private lemma onDrinfeld_torusAct {K : Type} (R : FrobRing K) (t : K) (p : K × K)
    (ht : IsCoxeterTorus R t) (hp : OnDrinfeldCurve R p) :
    OnDrinfeldCurve R (torusAct R t p) := by
  unfold OnDrinfeldCurve at *
  rw [dlDet_torusAct, ht, hp, R.one_mul]

private lemma sl2Act_torusAct_comm {K : Type} (R : FrobRing K) (g : SL2Mat K) (t : K) (p : K × K) :
    sl2Act R g (torusAct R t p) = torusAct R t (sl2Act R g p) := by
  unfold sl2Act torusAct
  simp only [Prod.mk.injEq]
  constructor
  · rw [R.left_distrib, fr_mul_left_comm R g.a t p.1, fr_mul_left_comm R g.b t p.2]
  · rw [R.left_distrib, fr_mul_left_comm R g.c t p.1, fr_mul_left_comm R g.d t p.2]

private lemma drinfeld_torsor_iff {K : Type} (R : FrobRing K) (p q : K × K)
    (hp : OnDrinfeldCurve R p) (hq : OnDrinfeldCurve R q) :
    R.mul p.1 q.2 = R.mul p.2 q.1 ↔
      ∃ t, IsCoxeterTorus R t ∧ torusAct R t p = q ∧
        ∀ t', torusAct R t' p = q → t' = t := by
  constructor
  · intro hcoll
    let t := frobSub R (R.mul (R.F p.1) q.2) (R.mul q.1 (R.F p.2))
    have hdl : R.add (R.mul (R.F p.1) p.2) (R.neg (R.mul p.1 (R.F p.2))) = R.one := hp
    have hact1 : R.mul t p.1 = q.1 := by
      dsimp only [t, frobSub]
      rw [fr_right_distrib, fr_neg_mul]
      have s1 : R.mul (R.mul (R.F p.1) q.2) p.1 = R.mul q.1 (R.mul (R.F p.1) p.2) := by
        rw [R.mul_assoc, R.mul_comm q.2 p.1, hcoll, R.mul_comm p.2 q.1,
            fr_mul_left_comm R (R.F p.1) q.1 p.2]
      have s2 : R.mul (R.mul q.1 (R.F p.2)) p.1 = R.mul q.1 (R.mul p.1 (R.F p.2)) := by
        rw [R.mul_assoc, R.mul_comm (R.F p.2) p.1]
      rw [s1, s2, ← fr_mul_neg, ← R.left_distrib, hdl, fr_mul_one]
    have hact2 : R.mul t p.2 = q.2 := by
      dsimp only [t, frobSub]
      rw [fr_right_distrib, fr_neg_mul]
      have s1 : R.mul (R.mul (R.F p.1) q.2) p.2 = R.mul q.2 (R.mul (R.F p.1) p.2) := by
        rw [R.mul_assoc, fr_mul_left_comm R (R.F p.1) q.2 p.2]
      have s2 : R.mul (R.mul q.1 (R.F p.2)) p.2 = R.mul q.2 (R.mul p.1 (R.F p.2)) := by
        rw [R.mul_assoc, R.mul_comm (R.F p.2) p.2, ← R.mul_assoc, R.mul_comm q.1 p.2,
            ← hcoll, R.mul_assoc, fr_mul_left_comm R p.1 q.2 (R.F p.2)]
      rw [s1, s2, ← fr_mul_neg, ← R.left_distrib, hdl, fr_mul_one]
    have hact : torusAct R t p = q := by
      unfold torusAct
      exact Prod.ext hact1 hact2
    have ht : IsCoxeterTorus R t := by
      unfold IsCoxeterTorus
      have hdet := dlDet_torusAct R t p
      rw [hact, hq, hp, fr_mul_one] at hdet
      exact hdet.symm
    refine ⟨t, ht, hact, ?_⟩
    intro t' hact'
    have h1' : R.mul t' p.1 = q.1 := congrArg Prod.fst hact'
    have h2' : R.mul t' p.2 = q.2 := congrArg Prod.snd hact'
    dsimp only [t, frobSub]
    rw [← h1', ← h2']
    have s1 : R.mul (R.F p.1) (R.mul t' p.2) = R.mul t' (R.mul (R.F p.1) p.2) := by
      rw [fr_mul_left_comm R (R.F p.1) t' p.2]
    have s2 : R.mul (R.mul t' p.1) (R.F p.2) = R.mul t' (R.mul p.1 (R.F p.2)) := by
      rw [R.mul_assoc]
    rw [s1, s2, ← fr_mul_neg, ← R.left_distrib, hdl, fr_mul_one]
  · intro ⟨t, _, hact, _⟩
    unfold torusAct at hact
    have h1 : R.mul t p.1 = q.1 := congrArg Prod.fst hact
    have h2 : R.mul t p.2 = q.2 := congrArg Prod.snd hact
    rw [← h1, ← h2, fr_mul_left_comm R p.1 t p.2, R.mul_comm p.1 p.2,
        fr_mul_left_comm R p.2 t p.1]

-- ============================================================
-- Part 2: Finite Sums, Bijection Invariance & H_c^0(X(1)) = 1 + St
-- ============================================================

private lemma sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private lemma sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    omega

private lemma sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFin_const {n : Nat} (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private lemma sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private lemma sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private lemma sumFin_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact sumFin_zero.symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    exact (sumFin_add (fun j => sumFin (fun i : Fin k => f i.castSucc j))
      (fun j => f ⟨k, Nat.lt_succ_self k⟩ j)).symm

private lemma sumFin_single {n : Nat} (f : Fin n → Int) (k : Fin n)
    (h : ∀ j, j ≠ k → f j = 0) : sumFin f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hk : k.val < m
    · have hk' : k ≠ ⟨m, Nat.lt_succ_self m⟩ := by
        intro heq
        have hv : k.val = m := congrArg Fin.val heq
        omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := h ⟨m, Nat.lt_succ_self m⟩ (Ne.symm hk')
      have hprev : sumFin (fun i : Fin m => f i.castSucc) = f (⟨k.val, hk⟩ : Fin m).castSucc := by
        apply ih (fun i : Fin m => f i.castSucc) ⟨k.val, hk⟩
        intro j hj
        apply h j.castSucc
        intro heq
        apply hj
        have hv : j.castSucc.val = k.val := congrArg Fin.val heq
        exact Fin.ext hv
      rw [hprev, hlast]
      have hkeq : (⟨k.val, hk⟩ : Fin m).castSucc = k := Fin.ext rfl
      rw [hkeq]
      omega
    · have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext
        change k.val = m
        have hlt := k.isLt
        omega
      have hprev : sumFin (fun i : Fin m => f i.castSucc) = 0 := by
        rw [← sumFin_zero (n := m)]
        apply sumFin_congr
        intro i
        apply h i.castSucc
        intro heq
        have hv : i.val = k.val := congrArg Fin.val heq
        have hkval : k.val = m := congrArg Fin.val hkm
        have hi := i.isLt
        omega
      rw [hprev, hkm]
      omega

private lemma sumFin_update {n : Nat} (f : Fin n → Int) (k : Fin n) (v : Int) :
    sumFin (fun i => if i = k then v else f i) = sumFin f - f k + v := by
  have hdiff : ∀ i : Fin n,
      (if i = k then v else f i) = f i + (if i = k then v - f k else 0) := by
    intro i
    by_cases hi : i = k
    · subst hi; simp only [↓reduceIte]; omega
    · simp [hi]
  rw [sumFin_congr hdiff, sumFin_add]
  have hsing : sumFin (fun i : Fin n => if i = k then v - f k else 0) = v - f k := by
    have h1 := sumFin_single (fun i : Fin n => if i = k then v - f k else 0) k (by
      intro j hj; simp [hj])
    simp only [↓reduceIte] at h1
    exact h1
  rw [hsing]
  omega

private def swapFin {n : Nat} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

private lemma swapFin_self {n : Nat} (a i : Fin n) : swapFin a a i = i := by
  unfold swapFin
  by_cases h : i = a
  · simp [h]
  · simp [h]

private lemma swapFin_invol {n : Nat} (a b i : Fin n) : swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases h1 : i = a
  · subst h1
    by_cases h2 : b = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma swapFin_bij {n : Nat} (a b : Fin n) : IsBijection (swapFin a b) := by
  constructor
  · intro i j h
    have h' := congrArg (swapFin a b) h
    rw [swapFin_invol, swapFin_invol] at h'
    exact h'
  · intro j
    exact ⟨swapFin a b j, swapFin_invol a b j⟩

private lemma sumFin_swapFin {n : Nat} (a b : Fin n) (f : Fin n → Int) :
    sumFin (fun i => f (swapFin a b i)) = sumFin f := by
  by_cases hab : a = b
  · subst hab
    apply sumFin_congr
    intro i
    rw [swapFin_self]
  · have h1 : (fun i => f (swapFin a b i)) =
        (fun i => if i = a then f b else (if i = b then f a else f i)) := by
      funext i
      unfold swapFin
      by_cases hia : i = a
      · simp [hia]
      · by_cases hib : i = b
        · subst hib; simp [Ne.symm hab]
        · simp [hia, hib]
    rw [h1, sumFin_update]
    have hfb : (if a = b then f a else f a) = f a := by simp
    have hfa : (if a = b then f a else f a) = f a := hfb
    clear hfb hfa
    simp only [hab, ↓reduceIte]
    rw [sumFin_update]
    omega

private lemma bij_comp {n : Nat} {σ τ : Fin n → Fin n}
    (hσ : IsBijection σ) (hτ : IsBijection τ) : IsBijection (fun i => σ (τ i)) := by
  constructor
  · intro i j h
    exact hτ.1 i j (hσ.1 (τ i) (τ j) h)
  · intro j
    rcases hσ.2 j with ⟨k, hk⟩
    rcases hτ.2 k with ⟨i, hi⟩
    exact ⟨i, by dsimp only; rw [hi, hk]⟩

private lemma sumFin_comp_bij {n : Nat} (σ : Fin n → Fin n) (hσ : IsBijection σ)
    (f : Fin n → Int) : sumFin (fun i => f (σ i)) = sumFin f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    rcases hσ.2 last with ⟨k, hk⟩
    let τ : Fin (m + 1) → Fin (m + 1) := fun i => σ (swapFin k last i)
    have hτbij : IsBijection τ := bij_comp hσ (swapFin_bij k last)
    have hτlast : τ last = last := by
      dsimp only [τ, swapFin]
      by_cases hkl : last = k
      · subst hkl; simp [hk]
      · simp [hkl, hk]
    have hstep1 : sumFin (fun i => f (σ i)) = sumFin (fun i => f (τ i)) := by
      exact (sumFin_swapFin k last (fun i => f (σ i))).symm
    have hlt : ∀ i : Fin m, (τ i.castSucc).val < m := by
      intro i
      have hne : τ i.castSucc ≠ last := by
        intro heq
        have h1 : i.castSucc = last := hτbij.1 i.castSucc last (heq.trans hτlast.symm)
        have hv : i.val = m := congrArg Fin.val h1
        have hi := i.isLt
        omega
      have hle := (τ i.castSucc).isLt
      have hneval : (τ i.castSucc).val ≠ m := by
        intro hv
        apply hne
        exact Fin.ext hv
      omega
    let τ' : Fin m → Fin m := fun i => ⟨(τ i.castSucc).val, hlt i⟩
    have hτ'bij : IsBijection τ' := by
      constructor
      · intro i j h
        have hv : (τ' i).val = (τ' j).val := congrArg Fin.val h
        have heq : τ i.castSucc = τ j.castSucc := Fin.ext hv
        have heq2 : i.castSucc = j.castSucc := hτbij.1 i.castSucc j.castSucc heq
        have hv2 : i.castSucc.val = j.castSucc.val := congrArg Fin.val heq2
        exact Fin.ext hv2
      · intro j
        rcases hτbij.2 j.castSucc with ⟨x, hx⟩
        have hxne : x ≠ last := by
          intro hxl
          subst hxl
          rw [hτlast] at hx
          have hv : m = j.val := congrArg Fin.val hx
          have hj := j.isLt
          omega
        have hxlt : x.val < m := by
          have h1 := x.isLt
          have h2 : x.val ≠ m := by
            intro hv
            apply hxne
            exact Fin.ext hv
          omega
        refine ⟨⟨x.val, hxlt⟩, ?_⟩
        apply Fin.ext
        have hxe : (⟨x.val, hxlt⟩ : Fin m).castSucc = x := Fin.ext rfl
        dsimp only [τ']
        rw [hxe, hx]
        rfl
    rw [hstep1]
    simp only [sumFin]
    have hcast : ∀ i : Fin m, f (τ i.castSucc) = f (τ' i).castSucc := by
      intro i
      have heq : (τ' i).castSucc = τ i.castSucc := Fin.ext rfl
      rw [heq]
    rw [sumFin_congr hcast, ih τ' hτ'bij (fun i : Fin m => f i.castSucc)]
    have hflast : f (τ ⟨m, Nat.lt_succ_self m⟩) = f ⟨m, Nat.lt_succ_self m⟩ := by
      rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = last from rfl, hτlast]
    rw [hflast]

private lemma part2_steinberg_decomp (q : Nat) (σ : Fin (q + 1) → Fin (q + 1))
    (hσ : IsBijection σ) :
    (∀ f : Fin (q + 1) → Int, IsConst f → IsConst (fun i => f (σ i))) ∧
    (∀ f : Fin (q + 1) → Int, IsSteinberg f → IsSteinberg (fun i => f (σ i))) ∧
    (∀ f : Fin (q + 1) → Int, IsConst f → IsSteinberg f → ∀ i, f i = 0) ∧
    (∀ f : Fin (q + 1) → Int,
      ∃ f₁ fSt : Fin (q + 1) → Int,
        IsConst f₁ ∧ IsSteinberg fSt ∧
        (∀ i, ((q + 1 : Nat) : Int) * f i = f₁ i + fSt i) ∧
        (∀ g₁ gSt : Fin (q + 1) → Int,
          IsConst g₁ → IsSteinberg gSt →
          (∀ i, ((q + 1 : Nat) : Int) * f i = g₁ i + gSt i) →
          (∀ i, g₁ i = f₁ i) ∧ (∀ i, gSt i = fSt i)) ∧
        (∀ h₁ hSt : Fin (q + 1) → Int,
          IsConst h₁ → IsSteinberg hSt →
          (∀ i, ((q + 1 : Nat) : Int) * f (σ i) = h₁ i + hSt i) →
          (∀ i, h₁ i = f₁ (σ i)) ∧ (∀ i, hSt i = fSt (σ i)))) := by
  have hconst_inv : ∀ f : Fin (q + 1) → Int, IsConst f → IsConst (fun i => f (σ i)) :=
    fun f hf i j => hf (σ i) (σ j)
  have hst_inv : ∀ f : Fin (q + 1) → Int, IsSteinberg f → IsSteinberg (fun i => f (σ i)) := by
    intro f hf
    unfold IsSteinberg at *
    rw [sumFin_comp_bij σ hσ f, hf]
  have hdisj : ∀ f : Fin (q + 1) → Int, IsConst f → IsSteinberg f → ∀ i, f i = 0 := by
    intro f hfc hfs i
    have hsum : sumFin f = ((q + 1 : Nat) : Int) * f i := by
      rw [← sumFin_const (n := q + 1) (f i)]
      exact sumFin_congr (fun j => hfc j i)
    rw [hfs] at hsum
    have hpos : ((q + 1 : Nat) : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hsum.symm with h0 | hfi
    · exact absurd h0 hpos
    · exact hfi
  refine ⟨hconst_inv, hst_inv, hdisj, ?_⟩
  intro f
  let f₁ : Fin (q + 1) → Int := fun _ => sumFin f
  let fSt : Fin (q + 1) → Int := fun i => ((q + 1 : Nat) : Int) * f i - sumFin f
  have hf₁ : IsConst f₁ := fun _ _ => rfl
  have hfSt : IsSteinberg fSt := by
    unfold IsSteinberg
    dsimp only [fSt]
    rw [sumFin_sub, sumFin_mul_left, sumFin_const]
    omega
  have hdecomp : ∀ i, ((q + 1 : Nat) : Int) * f i = f₁ i + fSt i := by
    intro i
    dsimp only [f₁, fSt]
    omega
  have huniq : ∀ (g : Fin (q + 1) → Int) (a₁ aSt b₁ bSt : Fin (q + 1) → Int),
      IsConst a₁ → IsSteinberg aSt → (∀ i, g i = a₁ i + aSt i) →
      IsConst b₁ → IsSteinberg bSt → (∀ i, g i = b₁ i + bSt i) →
      (∀ i, b₁ i = a₁ i) ∧ (∀ i, bSt i = aSt i) := by
    intro g a₁ aSt b₁ bSt ha₁ haSt ha hb₁ hbSt hb
    let d : Fin (q + 1) → Int := fun i => b₁ i - a₁ i
    have hdc : IsConst d := by
      intro i j
      dsimp only [d]
      rw [hb₁ i j, ha₁ i j]
    have hds : IsSteinberg d := by
      unfold IsSteinberg
      have hdeq : ∀ i, d i = aSt i - bSt i := by
        intro i
        dsimp only [d]
        have hi1 := ha i
        have hi2 := hb i
        omega
      rw [sumFin_congr hdeq, sumFin_sub, haSt, hbSt]
      omega
    have hd0 : ∀ i, d i = 0 := hdisj d hdc hds
    constructor
    · intro i
      have h0 := hd0 i
      dsimp only [d] at h0
      omega
    · intro i
      have h0 := hd0 i
      dsimp only [d] at h0
      have hi1 := ha i
      have hi2 := hb i
      omega
  refine ⟨f₁, fSt, hf₁, hfSt, hdecomp, ?_, ?_⟩
  · intro g₁ gSt hg₁ hgSt hg
    exact huniq (fun i => ((q + 1 : Nat) : Int) * f i) f₁ fSt g₁ gSt hf₁ hfSt hdecomp hg₁ hgSt hg
  · intro h₁ hSt hh₁ hhSt hh
    exact huniq (fun i => ((q + 1 : Nat) : Int) * f (σ i))
      (fun i => f₁ (σ i)) (fun i => fSt (σ i)) h₁ hSt
      (hconst_inv f₁ hf₁) (hst_inv fSt hfSt) (fun i => hdecomp (σ i))
      hh₁ hhSt hh

-- ============================================================
-- Part 3: General Finite-Group Graded Cohomology & Disjointness
-- ============================================================

private lemma innerZ_sum_left {N m : Nat} (G : FinGroup N)
    (F : Fin m → Fin N → Int) (ψ : Fin N → Int) :
    innerZ G (fun g => sumFin (fun i => F i g)) ψ =
      sumFin (fun i => innerZ G (F i) ψ) := by
  unfold innerZ
  have h1 : ∀ g : Fin N, sumFin (fun i => F i g) * ψ (G.inv g) =
      sumFin (fun i => F i g * ψ (G.inv g)) := fun g =>
    (sumFin_mul_right (fun i => F i g) (ψ (G.inv g))).symm
  rw [sumFin_congr h1, sumFin_swap]

private lemma innerZ_mul_left {N : Nat} (G : FinGroup N) (c : Int) (χ ψ : Fin N → Int) :
    innerZ G (fun g => c * χ g) ψ = c * innerZ G χ ψ := by
  unfold innerZ
  have h1 : ∀ g : Fin N, c * χ g * ψ (G.inv g) = c * (χ g * ψ (G.inv g)) := fun g =>
    Int.mul_assoc c (χ g) (ψ (G.inv g))
  rw [sumFin_congr h1, sumFin_mul_left]

private lemma innerZ_sum_right {N m : Nat} (G : FinGroup N)
    (χ : Fin N → Int) (F : Fin m → Fin N → Int) :
    innerZ G χ (fun g => sumFin (fun i => F i g)) =
      sumFin (fun i => innerZ G χ (F i)) := by
  unfold innerZ
  have h1 : ∀ g : Fin N, χ g * sumFin (fun i => F i (G.inv g)) =
      sumFin (fun i => χ g * F i (G.inv g)) := fun g =>
    (sumFin_mul_left (χ g) (fun i => F i (G.inv g))).symm
  rw [sumFin_congr h1, sumFin_swap]

private lemma innerZ_mul_right {N : Nat} (G : FinGroup N) (χ : Fin N → Int) (c : Int)
    (ψ : Fin N → Int) :
    innerZ G χ (fun g => c * ψ g) = c * innerZ G χ ψ := by
  unfold innerZ
  have h1 : ∀ g : Fin N, χ g * (c * ψ (G.inv g)) = c * (χ g * ψ (G.inv g)) := fun g => by
    rw [← Int.mul_assoc, Int.mul_comm (χ g) c, Int.mul_assoc]
  rw [sumFin_congr h1, sumFin_mul_left]

private lemma altSign_sq (i : Nat) : altSign i * altSign i = 1 := by
  unfold altSign
  by_cases h : i % 2 = 0 <;> simp [h]

private lemma altSign_ne_zero (i : Nat) : altSign i ≠ 0 := by
  unfold altSign
  by_cases h : i % 2 = 0 <;> simp [h]

private lemma innerZ_degChar_irred {N D r : Nat} (G : FinGroup N)
    (irred : Fin r → Fin N → Int) (horth : IsOrthonormal G irred)
    (mult : Fin (D + 1) → Fin r → Nat) (i : Fin (D + 1)) (ρ : Fin r) :
    innerZ G (degChar irred mult i) (irred ρ) = (N : Int) * (mult i ρ : Int) := by
  unfold degChar
  rw [innerZ_sum_left]
  have hterm : ∀ a : Fin r, innerZ G (fun g => (mult i a : Int) * irred a g) (irred ρ) =
      if a = ρ then (N : Int) * (mult i ρ : Int) else 0 := by
    intro a
    rw [innerZ_mul_left, horth a ρ]
    by_cases h : a = ρ
    · subst h; simp [Int.mul_comm]
    · simp [h]
  rw [sumFin_congr hterm]
  have hsing := sumFin_single (fun a : Fin r => if a = ρ then (N : Int) * (mult i ρ : Int) else 0) ρ
    (fun j hj => by simp [hj])
  simp only [↓reduceIte] at hsing
  exact hsing

private lemma innerZ_lefschetz_irred {N D r : Nat} (G : FinGroup N)
    (irred : Fin r → Fin N → Int) (horth : IsOrthonormal G irred)
    (mult : Fin (D + 1) → Fin r → Nat) (ρ : Fin r) :
    innerZ G (lefschetzChar irred mult) (irred ρ) =
      (N : Int) * sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int)) := by
  unfold lefschetzChar
  rw [innerZ_sum_left]
  have hterm : ∀ i : Fin (D + 1),
      innerZ G (fun g => altSign i.val * degChar irred mult i g) (irred ρ) =
        (N : Int) * (altSign i.val * (mult i ρ : Int)) := by
    intro i
    rw [innerZ_mul_left, innerZ_degChar_irred G irred horth mult i ρ,
        ← Int.mul_assoc, Int.mul_comm (altSign i.val) (N : Int), Int.mul_assoc]
  rw [sumFin_congr hterm, sumFin_mul_left]

private lemma sumFin_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf ⟨m, Nat.lt_succ_self m⟩
    omega

private lemma sumFin_sq_zero_iff {n : Nat} (a : Fin n → Nat) :
    sumFin (fun i => (a i : Int) * (a i : Int)) = 0 ↔ ∀ i, a i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    simp only [sumFin]
    have h1 : 0 ≤ sumFin (fun i : Fin m => (a i.castSucc : Int) * (a i.castSucc : Int)) :=
      sumFin_nonneg _ (fun i => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    have h2 : 0 ≤ (a ⟨m, Nat.lt_succ_self m⟩ : Int) * (a ⟨m, Nat.lt_succ_self m⟩ : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    constructor
    · intro hsum i
      have hp : sumFin (fun j : Fin m => (a j.castSucc : Int) * (a j.castSucc : Int)) = 0 := by omega
      have hl : (a ⟨m, Nat.lt_succ_self m⟩ : Int) * (a ⟨m, Nat.lt_succ_self m⟩ : Int) = 0 := by omega
      have hprev := (ih (fun j => a j.castSucc)).mp hp
      have hlast : a ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        rcases Int.mul_eq_zero.mp hl with h0 | h0 <;> exact Int.ofNat_eq_zero.mp h0
      by_cases hi : i.val < m
      · have heq : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
        rw [← heq]; exact hprev ⟨i.val, hi⟩
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; dsimp only; have := i.isLt; omega
        rw [heq]; exact hlast
    · intro hall
      have hp : sumFin (fun j : Fin m => (a j.castSucc : Int) * (a j.castSucc : Int)) = 0 :=
        (ih (fun j => a j.castSucc)).mpr (fun j => hall j.castSucc)
      rw [hp, hall ⟨m, Nat.lt_succ_self m⟩]
      rfl

private lemma nat_sq_eq_one_iff (k : Nat) : (k : Int) * (k : Int) = 1 ↔ k = 1 := by
  constructor
  · intro h
    have hn : k * k = 1 := by
      have hcast : ((k * k : Nat) : Int) = (1 : Int) := by
        rw [Int.natCast_mul]; exact h
      exact Int.ofNat.inj hcast
    cases k with
    | zero => simp at hn
    | succ k' =>
      cases k' with
      | zero => rfl
      | succ k'' =>
        rw [Nat.mul_succ, Nat.succ_mul] at hn
        omega
  · intro h; subst h; rfl

private lemma sumFin_sq_eq_one_iff {n : Nat} (a : Fin n → Nat) :
    sumFin (fun i => (a i : Int) * (a i : Int)) = 1 ↔
      ∃ ρ, a ρ = 1 ∧ ∀ ρ', ρ' ≠ ρ → a ρ' = 0 := by
  induction n with
  | zero =>
    constructor
    · intro h; simp [sumFin] at h
    · intro ⟨ρ, _⟩; exact Fin.elim0 ρ
  | succ m ih =>
    simp only [sumFin]
    have h1 : 0 ≤ sumFin (fun i : Fin m => (a i.castSucc : Int) * (a i.castSucc : Int)) :=
      sumFin_nonneg _ (fun i => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    have h2 : 0 ≤ (a ⟨m, Nat.lt_succ_self m⟩ : Int) * (a ⟨m, Nat.lt_succ_self m⟩ : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    constructor
    · intro hsum
      have hcases :
          (sumFin (fun i : Fin m => (a i.castSucc : Int) * (a i.castSucc : Int)) = 1 ∧
            (a ⟨m, Nat.lt_succ_self m⟩ : Int) * (a ⟨m, Nat.lt_succ_self m⟩ : Int) = 0) ∨
          (sumFin (fun i : Fin m => (a i.castSucc : Int) * (a i.castSucc : Int)) = 0 ∧
            (a ⟨m, Nat.lt_succ_self m⟩ : Int) * (a ⟨m, Nat.lt_succ_self m⟩ : Int) = 1) := by
        omega
      rcases hcases with ⟨hp, hl⟩ | ⟨hp, hl⟩
      · rcases (ih (fun j => a j.castSucc)).mp hp with ⟨ρ, hρ1, hρ0⟩
        have hlast : a ⟨m, Nat.lt_succ_self m⟩ = 0 := by
          rcases Int.mul_eq_zero.mp hl with h0 | h0 <;> exact Int.ofNat_eq_zero.mp h0
        refine ⟨ρ.castSucc, hρ1, ?_⟩
        intro ρ' hne
        by_cases hlt : ρ'.val < m
        · have heq : (⟨ρ'.val, hlt⟩ : Fin m).castSucc = ρ' := Fin.ext rfl
          rw [← heq]
          apply hρ0
          intro hsame
          apply hne
          rw [← heq, hsame]
        · have heq : ρ' = ⟨m, Nat.lt_succ_self m⟩ := by
            apply Fin.ext; dsimp only; have := ρ'.isLt; omega
          rw [heq]; exact hlast
      · have hprev := (sumFin_sq_zero_iff (fun j : Fin m => a j.castSucc)).mp hp
        have hlast : a ⟨m, Nat.lt_succ_self m⟩ = 1 := (nat_sq_eq_one_iff _).mp hl
        refine ⟨⟨m, Nat.lt_succ_self m⟩, hlast, ?_⟩
        intro ρ' hne
        have hlt : ρ'.val < m := by
          have h1' := ρ'.isLt
          have h2' : ρ'.val ≠ m := by
            intro hv; apply hne; exact Fin.ext hv
          omega
        have heq : (⟨ρ'.val, hlt⟩ : Fin m).castSucc = ρ' := Fin.ext rfl
        rw [← heq]; exact hprev ⟨ρ'.val, hlt⟩
    · intro ⟨ρ, hρ1, hρ0⟩
      have hsing := sumFin_single (fun i : Fin (m + 1) => (a i : Int) * (a i : Int)) ρ (by
        intro j hj; rw [hρ0 j hj]; rfl)
      simp only [sumFin] at hsing
      rw [hsing, hρ1]
      rfl

private lemma part3_general_cohomology (N D r : Nat) (G : FinGroup N)
    (irred : Fin r → Fin N → Int) (hN : 0 < N) (horth : IsOrthonormal G irred) :
    (∀ (mult : Fin (D + 1) → Fin r → Nat) (ρ : Fin r),
      innerZ G (lefschetzChar irred mult) (irred ρ) =
        (N : Int) * sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int))) ∧
    (∀ (mult : Fin (D + 1) → Fin r → Nat),
      (∀ ρ i j, 0 < mult i ρ → 0 < mult j ρ → i = j) →
      (∀ ρ i, 0 < mult i ρ →
        innerZ G (lefschetzChar irred mult) (irred ρ) =
          altSign i.val * (N : Int) * (mult i ρ : Int) ∧
        innerZ G (lefschetzChar irred mult) (irred ρ) ≠ 0) ∧
      (∀ ρ, (∀ i, mult i ρ = 0) →
        innerZ G (lefschetzChar irred mult) (irred ρ) = 0)) ∧
    (∀ (mult : Fin (D + 1) → Fin r → Nat) (d : Fin (D + 1)),
      (∀ i, i ≠ d → ∀ ρ, mult i ρ = 0) →
      (∀ ρ, altSign d.val * innerZ G (lefschetzChar irred mult) (irred ρ) =
          (N : Int) * (mult d ρ : Int)) ∧
      innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
        (N : Int) * sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) ∧
      (innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) = (N : Int) ↔
        ∃ ρ, mult d ρ = 1 ∧ ∀ ρ', ρ' ≠ ρ → mult d ρ' = 0)) ∧
    (1 ≤ D → 1 ≤ r →
      ∃ m₁ m₂ : Fin (D + 1) → Fin r → Nat,
        m₁ ≠ m₂ ∧ ∀ g, lefschetzChar irred m₁ g = lefschetzChar irred m₂ g) := by
  refine ⟨fun mult ρ => innerZ_lefschetz_irred G irred horth mult ρ, ?_, ?_, ?_⟩
  · -- Degree-disjointness uniqueness
    intro mult hdisj
    constructor
    · intro ρ i hi
      have hsing := sumFin_single (fun j : Fin (D + 1) => altSign j.val * (mult j ρ : Int)) i (by
        intro j hj
        have hzero : mult j ρ = 0 := by
          cases hmj : mult j ρ with
          | zero => rfl
          | succ k =>
            exfalso
            exact hj (hdisj ρ j i (by omega) hi)
        rw [hzero]; simp)
      have heq : innerZ G (lefschetzChar irred mult) (irred ρ) =
          altSign i.val * (N : Int) * (mult i ρ : Int) := by
        rw [innerZ_lefschetz_irred G irred horth mult ρ, hsing,
            ← Int.mul_assoc, Int.mul_comm (N : Int) (altSign i.val)]
      refine ⟨heq, ?_⟩
      rw [heq]
      have h1 : altSign i.val * (N : Int) ≠ 0 :=
        Int.mul_ne_zero (altSign_ne_zero i.val) (by omega)
      exact Int.mul_ne_zero h1 (by omega)
    · intro ρ hzero
      rw [innerZ_lefschetz_irred G irred horth mult ρ]
      have hsum : sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int)) = 0 := by
        rw [← sumFin_zero (n := D + 1)]
        apply sumFin_congr
        intro i
        rw [hzero i]
        simp
      rw [hsum, Int.mul_zero]
  · -- Single-degree concentration & irreducibility criterion
    intro mult d hconc
    have hlef_eq : ∀ g, lefschetzChar irred mult g = altSign d.val * degChar irred mult d g := by
      intro g
      unfold lefschetzChar
      apply sumFin_single (fun i : Fin (D + 1) => altSign i.val * degChar irred mult i g) d
      intro i hi
      have hdeg0 : degChar irred mult i g = 0 := by
        unfold degChar
        rw [← sumFin_zero (n := r)]
        apply sumFin_congr
        intro ρ
        rw [hconc i hi ρ]
        simp
      rw [hdeg0, Int.mul_zero]
    have hmul_ext : ∀ ρ, altSign d.val * innerZ G (lefschetzChar irred mult) (irred ρ) =
        (N : Int) * (mult d ρ : Int) := by
      intro ρ
      rw [innerZ_lefschetz_irred G irred horth mult ρ]
      have hsing := sumFin_single (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int)) d (by
        intro i hi; rw [hconc i hi ρ]; simp)
      rw [hsing, ← Int.mul_assoc, Int.mul_comm (altSign d.val) (N : Int),
          Int.mul_assoc (N : Int) (altSign d.val), ← Int.mul_assoc (altSign d.val),
          altSign_sq, Int.one_mul]
    have hself : innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
        (N : Int) * sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) := by
      have hcongr : innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
          innerZ G (lefschetzChar irred mult)
            (fun g => altSign d.val * degChar irred mult d g) := by
        unfold innerZ
        apply sumFin_congr
        intro g
        rw [hlef_eq (G.inv g)]
      rw [hcongr, innerZ_mul_right]
      unfold degChar
      rw [innerZ_sum_right]
      have hterm : ∀ ρ : Fin r,
          innerZ G (lefschetzChar irred mult) (fun g => (mult d ρ : Int) * irred ρ g) =
            (mult d ρ : Int) * innerZ G (lefschetzChar irred mult) (irred ρ) := fun ρ =>
        innerZ_mul_right G (lefschetzChar irred mult) (mult d ρ : Int) (irred ρ)
      rw [sumFin_congr hterm, ← sumFin_mul_left]
      have hterm2 : ∀ ρ : Fin r,
          altSign d.val * ((mult d ρ : Int) * innerZ G (lefschetzChar irred mult) (irred ρ)) =
            (N : Int) * ((mult d ρ : Int) * (mult d ρ : Int)) := by
        intro ρ
        rw [← Int.mul_assoc, Int.mul_comm (altSign d.val) (mult d ρ : Int),
            Int.mul_assoc, hmul_ext ρ,
            ← Int.mul_assoc, Int.mul_comm (mult d ρ : Int) (N : Int), Int.mul_assoc]
      rw [sumFin_congr hterm2, sumFin_mul_left]
    refine ⟨hmul_ext, hself, ?_⟩
    rw [hself]
    constructor
    · intro hEq
      have hS1 : sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) = 1 := by
        have hdiff : (N : Int) * (sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) - 1) = 0 := by
          rw [Int.mul_sub, Int.mul_one, hEq]
          omega
        rcases Int.mul_eq_zero.mp hdiff with hN0 | hS0
        · omega
        · omega
      exact (sumFin_sq_eq_one_iff (mult d)).mp hS1
    · intro hEx
      rw [(sumFin_sq_eq_one_iff (mult d)).mpr hEx, Int.mul_one]
  · -- Cancellation obstruction
    intro hD hr
    let m₁ : Fin (D + 1) → Fin r → Nat := fun _ _ => 0
    let m₂ : Fin (D + 1) → Fin r → Nat :=
      fun i ρ => if (i.val = 0 ∨ i.val = 1) ∧ ρ.val = 0 then 1 else 0
    refine ⟨m₁, m₂, ?_, ?_⟩
    · intro heq
      have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
      dsimp only [m₁, m₂] at h00
      simp at h00
    · intro g
      have h1 : lefschetzChar irred m₁ g = 0 := by
        unfold lefschetzChar degChar
        rw [← sumFin_zero (n := D + 1)]
        apply sumFin_congr
        intro i
        have hd : sumFin (fun ρ : Fin r => (m₁ i ρ : Int) * irred ρ g) = 0 := by
          rw [← sumFin_zero (n := r)]
          apply sumFin_congr
          intro ρ
          simp [m₁]
        rw [hd, Int.mul_zero]
      have h2 : lefschetzChar irred m₂ g = 0 := by
        unfold lefschetzChar
        let idx0 : Fin (D + 1) := ⟨0, by omega⟩
        let idx1 : Fin (D + 1) := ⟨1, by omega⟩
        let rho0 : Fin r := ⟨0, by omega⟩
        have hdeg : ∀ i : Fin (D + 1), degChar irred m₂ i g =
            if i.val = 0 ∨ i.val = 1 then irred rho0 g else 0 := by
          intro i
          unfold degChar
          by_cases hi : i.val = 0 ∨ i.val = 1
          · rw [if_pos hi]
            have hsing := sumFin_single (fun ρ : Fin r => (m₂ i ρ : Int) * irred ρ g)
              rho0 (by
                intro ρ hne
                have hneval : ρ.val ≠ 0 := by
                  intro hv; apply hne; exact Fin.ext hv
                dsimp only [m₂]
                rw [if_neg (fun h => hneval h.2)]
                simp)
            rw [hsing]
            dsimp only [m₂, rho0]
            rw [if_pos ⟨hi, rfl⟩]
            simp
          · rw [if_neg hi, ← sumFin_zero (n := r)]
            apply sumFin_congr
            intro ρ
            dsimp only [m₂]
            rw [if_neg (fun h => hi h.1)]
            simp
        have hterm : ∀ i : Fin (D + 1),
            altSign i.val * degChar irred m₂ i g =
              (if i.val = 0 then irred rho0 g else 0) +
              (if i.val = 1 then -(irred rho0 g) else 0) := by
          intro i
          rw [hdeg i]
          by_cases hv0 : i.val = 0
          · have hv1 : i.val ≠ 1 := by omega
            rw [if_pos (Or.inl hv0), if_pos hv0, if_neg hv1, hv0]
            simp [altSign]
          · by_cases hv1 : i.val = 1
            · rw [if_pos (Or.inr hv1), if_neg hv0, if_pos hv1, hv1]
              simp [altSign]
            · have hnot : ¬(i.val = 0 ∨ i.val = 1) := by omega
              rw [if_neg hnot, if_neg hv0, if_neg hv1]
              simp
        rw [sumFin_congr hterm, sumFin_add]
        have hs0 := sumFin_single (fun i : Fin (D + 1) => if i.val = 0 then irred rho0 g else 0)
          idx0 (by
            intro j hj
            have hne : j.val ≠ 0 := by intro hv; apply hj; exact Fin.ext hv
            rw [if_neg hne])
        have hs1 := sumFin_single (fun i : Fin (D + 1) => if i.val = 1 then -(irred rho0 g) else 0)
          idx1 (by
            intro j hj
            have hne : j.val ≠ 1 := by intro hv; apply hj; exact Fin.ext hv
            rw [if_neg hne])
        dsimp only [idx0, idx1] at hs0 hs1
        rw [if_pos rfl] at hs0 hs1
        rw [hs0, hs1]
        omega
      rw [h1, h2]

-- ============================================================
-- Part 4: Concrete Instantiation on SL_2(F_2) and X_tilde(s)(F_4)
-- ============================================================

private def drinfeldF4Pts : Fin 6 → F4 × F4
  | ⟨0, _⟩ => (.z1, .w)
  | ⟨1, _⟩ => (.z1, .w2)
  | ⟨2, _⟩ => (.w, .z1)
  | ⟨3, _⟩ => (.w, .w2)
  | ⟨4, _⟩ => (.w2, .z1)
  | ⟨5, _⟩ => (.w2, .w)

private lemma sl2F2_all_fixed : ∀ i : Fin 6, IsSL2Fixed f4FrobRing (sl2F2Mat i) := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma sl2F2Mat_inj : ∀ i j : Fin 6, sl2F2Mat i = sl2F2Mat j → i = j := by
  intro ⟨vi, hvi⟩ ⟨vj, hvj⟩ h
  match vi, hvi, vj, hvj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ => cases h

private lemma sl2F2_surj_unique :
    ∀ g : SL2Mat F4, IsSL2Fixed f4FrobRing g →
      ∃ i : Fin 6, sl2F2Mat i = g ∧ ∀ j : Fin 6, sl2F2Mat j = g → j = i := by
  intro g hg
  have hex : ∃ i : Fin 6, sl2F2Mat i = g := by
    rcases g with ⟨a, b, c, d⟩
    rcases hg with ⟨ha, hb, hc, hd, hdet⟩
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first
      | exact ⟨⟨0, by decide⟩, rfl⟩
      | exact ⟨⟨1, by decide⟩, rfl⟩
      | exact ⟨⟨2, by decide⟩, rfl⟩
      | exact ⟨⟨3, by decide⟩, rfl⟩
      | exact ⟨⟨4, by decide⟩, rfl⟩
      | exact ⟨⟨5, by decide⟩, rfl⟩
      | (exfalso; simp [f4FrobRing, f4Frob, frobSub, f4Add, f4Mul] at ha hb hc hd hdet)
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact sl2F2Mat_inj j i (hj.trans hi.symm)

private lemma sl2F2_mul_compat :
    ∀ i j : Fin 6, sl2F2Mat (sl2F2Group.mul i j) =
      sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j) := by
  intro ⟨vi, hvi⟩ ⟨vj, hvj⟩
  match vi, hvi, vj, hvj with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ => rfl

private lemma drinfeldF4_card :
    ∃ pts : Fin 6 → F4 × F4,
      (∀ i j, pts i = pts j → i = j) ∧
      (∀ i, OnDrinfeldCurve f4FrobRing (pts i)) ∧
      (∀ p, OnDrinfeldCurve f4FrobRing p → ∃ i, pts i = p) := by
  refine ⟨drinfeldF4Pts, ?_, ?_, ?_⟩
  · decide
  · intro ⟨v, hv⟩
    match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  · intro p hp
    rcases p with ⟨x, y⟩
    cases x <;> cases y
    all_goals first
      | exact ⟨⟨0, by decide⟩, rfl⟩
      | exact ⟨⟨1, by decide⟩, rfl⟩
      | exact ⟨⟨2, by decide⟩, rfl⟩
      | exact ⟨⟨3, by decide⟩, rfl⟩
      | exact ⟨⟨4, by decide⟩, rfl⟩
      | exact ⟨⟨5, by decide⟩, rfl⟩
      | (exfalso; simp [OnDrinfeldCurve, dlDet, frobSub, f4FrobRing, f4Frob, f4Add, f4Mul] at hp)

private lemma coxeterF4_iff :
    ∀ t : F4, IsCoxeterTorus f4FrobRing t ↔ (t = .z1 ∨ t = .w ∨ t = .w2) := by
  intro t
  cases t <;> simp [IsCoxeterTorus, f4FrobRing, f4Mul, f4Frob]

private lemma sl2F2_orthonormal : IsOrthonormal sl2F2Group sl2F2Irred := by
  unfold IsOrthonormal
  decide

private lemma sl2F2_burnside :
    sumFin (fun ρ : Fin 3 => sl2F2Irred ρ sl2F2Group.one * sl2F2Irred ρ sl2F2Group.one) = 6 := by
  decide

private lemma sl2F2_deg0_eq_perm :
    ∀ g : Fin 6, degChar sl2F2Irred multX1 ⟨0, by decide⟩ g = sl2F2PermChar g := by
  decide

-- ============================================================
-- Main Solution
-- ============================================================

theorem OMA.solution : type_of% @OMA.S_mo_479841.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R
    exact ⟨sl2_one_fixed R, sl2_mul_fixed R, sl2_inv_fixed R, dlDet_sl2Act R,
      ⟨coxeter_one R, coxeter_mul R⟩, onDrinfeld_torusAct R,
      sl2Act_torusAct_comm R, drinfeld_torsor_iff R⟩
  · exact part2_steinberg_decomp
  · exact part3_general_cohomology
  · refine ⟨sl2F2_all_fixed, sl2F2_surj_unique, sl2F2_mul_compat, drinfeldF4_card,
      coxeterF4_iff, sl2F2_orthonormal, sl2F2_burnside, sl2F2_deg0_eq_perm,
      by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    decide
