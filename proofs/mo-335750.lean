import OMAStatements.S_mo_335750
import Mathlib.Init

open OMA.S_mo_335750

namespace OMA

/-! ### Section 1: Elementary `Grp`, `KField`, `GRep`, `finSum`, and `finProd` lemmas -/

private lemma grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_inv G.one
  rw [G.one_mul] at h
  exact h

private lemma grp_inv_inv (G : Grp) (a : G.car) : G.inv (G.inv a) = a := by
  have h := congrArg (G.mul (G.inv (G.inv a))) (G.inv_mul a)
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h
  exact h.symm

private lemma grp_inv_mul_rev (G : Grp) (a b : G.car) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a), G.inv_mul, G.one_mul, G.inv_mul]
  have h2 := congrArg (fun x => G.mul x (G.inv (G.mul a b))) h1
  rw [G.mul_assoc, G.mul_inv, G.mul_one, G.one_mul] at h2
  exact h2.symm

private lemma grpHom_map_one {G H : Grp} (f : GrpHom G H) : f.fn G.one = H.one := by
  have h := f.map_mul G.one G.one
  rw [G.one_mul] at h
  have h' := congrArg (H.mul (H.inv (f.fn G.one))) h
  rw [H.inv_mul, ← H.mul_assoc, H.inv_mul, H.one_mul] at h'
  exact h'.symm

private lemma grpHom_map_inv {G H : Grp} (f : GrpHom G H) (a : G.car) :
    f.fn (G.inv a) = H.inv (f.fn a) := by
  have h := f.map_mul a (G.inv a)
  rw [G.mul_inv, grpHom_map_one] at h
  have h' := congrArg (H.mul (H.inv (f.fn a))) h
  rw [H.mul_one, ← H.mul_assoc, H.inv_mul, H.one_mul] at h'
  exact h'.symm

private lemma grpIso_inv_mul {G H : Grp} (e : GrpIso G H) (a b : H.car) :
    e.invFun (H.mul a b) = G.mul (e.invFun a) (e.invFun b) := by
  have h : e.toFun (e.invFun (H.mul a b)) = e.toFun (G.mul (e.invFun a) (e.invFun b)) := by
    rw [e.right_inv, e.map_mul, e.right_inv, e.right_inv]
  have h' := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at h'
  exact h'

private lemma grpIso_invFun_one {G H : Grp} (e : GrpIso G H) : e.invFun H.one = G.one :=
  grpHom_map_one ⟨e.invFun, grpIso_inv_mul e⟩

private lemma kf_add_zero {K : Type} (F : KField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma kf_neg_add {K : Type} (F : KField K) (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private lemma kf_mul_one {K : Type} (F : KField K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma kf_right_distrib {K : Type} (F : KField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma kf_mul_zero {K : Type} (F : KField K) (a : K) : F.mul a F.zero = F.zero := by
  have h := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  have h' := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  rw [F.add_neg, F.add_assoc, F.add_neg, kf_add_zero] at h'
  exact h'.symm

private lemma kf_zero_mul {K : Type} (F : KField K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, kf_mul_zero]

private lemma kf_neg_eq {K : Type} (F : KField K) (a b : K) (h : F.add a b = F.zero) :
    b = F.neg a := by
  have h' := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, kf_neg_add, F.zero_add, kf_add_zero] at h'
  exact h'

private lemma kf_mul_neg {K : Type} (F : KField K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply kf_neg_eq F (F.mul a b)
  rw [← F.left_distrib, F.add_neg, kf_mul_zero]

private lemma kf_neg_mul {K : Type} (F : KField K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, kf_mul_neg, F.mul_comm]

private lemma kf_neg_zero {K : Type} (F : KField K) : F.neg F.zero = F.zero :=
  (kf_neg_eq F F.zero F.zero (F.zero_add F.zero)).symm

private lemma kf_neg_neg {K : Type} (F : KField K) (a : K) : F.neg (F.neg a) = a :=
  (kf_neg_eq F (F.neg a) a (kf_neg_add F a)).symm

private lemma kf_neg_add_distrib {K : Type} (F : KField K) (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply kf_neg_eq F (F.add a b)
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a),
    F.add_neg, kf_add_zero, F.add_neg]

private lemma gr_add_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (x : M) :
    R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma gr_neg_add {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (x : M) :
    R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma gr_neg_eq {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (a b : M) (h : R.add a b = R.zero) : b = R.neg a := by
  have h' := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, gr_neg_add, R.zero_add, gr_add_zero] at h'
  exact h'

private lemma gr_neg_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) :
    R.neg R.zero = R.zero :=
  (gr_neg_eq R R.zero R.zero (R.zero_add R.zero)).symm

private lemma gr_neg_neg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (x : M) :
    R.neg (R.neg x) = x :=
  (gr_neg_eq R (R.neg x) x (gr_neg_add R x)).symm

private lemma gr_neg_add_distrib {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (a b : M) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply gr_neg_eq R (R.add a b)
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
    R.add_neg, gr_add_zero, R.add_neg]

private lemma gr_zero_smul {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (x : M) :
    R.smul F.zero x = R.zero := by
  have h := R.add_smul F.zero F.zero x
  rw [F.zero_add] at h
  have h' := congrArg (fun y => R.add y (R.neg (R.smul F.zero x))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, gr_add_zero] at h'
  exact h'.symm

private lemma gr_smul_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (c : K) :
    R.smul c R.zero = R.zero := by
  have h := R.smul_add c R.zero R.zero
  rw [R.zero_add] at h
  have h' := congrArg (fun y => R.add y (R.neg (R.smul c R.zero))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, gr_add_zero] at h'
  exact h'.symm

private lemma gr_neg_smul {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (c : K) (x : M) : R.smul (F.neg c) x = R.neg (R.smul c x) := by
  apply gr_neg_eq R (R.smul c x)
  rw [← R.add_smul, F.add_neg, gr_zero_smul]

private lemma gr_smul_neg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (c : K) (x : M) : R.smul c (R.neg x) = R.neg (R.smul c x) := by
  apply gr_neg_eq R (R.smul c x)
  rw [← R.smul_add, R.add_neg, gr_smul_zero]

private lemma gr_act_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (g : G.car) : R.act g R.zero = R.zero := by
  have h := R.act_add g R.zero R.zero
  rw [R.zero_add] at h
  have h' := congrArg (fun y => R.add y (R.neg (R.act g R.zero))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, gr_add_zero] at h'
  exact h'.symm

private lemma gr_act_neg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (g : G.car) (x : M) : R.act g (R.neg x) = R.neg (R.act g x) := by
  apply gr_neg_eq R (R.act g x)
  rw [← R.act_add, R.add_neg, gr_act_zero]

private lemma gr_sub_eq_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (a b : M) (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h' := congrArg (fun y => R.add y b) h
  rw [R.zero_add, R.add_assoc, gr_neg_add, gr_add_zero] at h'
  exact h'

private lemma gr_add_cancel_right {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (a b c : M) (h : R.add a c = R.add b c) : a = b := by
  have h' := congrArg (fun y => R.add y (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, gr_add_zero, gr_add_zero] at h'
  exact h'

/-! ### `finSum` and `finProd` lemmas -/

private lemma finSum_congr {α : Type} (zero : α) (add : α → α → α) {n : Nat}
    (f g : Fin n → α) (h : ∀ i, f i = g i) :
    finSum zero add f = finSum zero add g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => h _), h]

private lemma finProd_congr {α : Type} (one : α) (mul : α → α → α) {n : Nat}
    (f g : Fin n → α) (h : ∀ i, f i = g i) :
    finProd one mul f = finProd one mul g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finProd]
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => h _), h]

private lemma finSum_zero_ab {α : Type} (zero : α) (add : α → α → α)
    (h0 : add zero zero = zero) {n : Nat} (f : Fin n → α) (hf : ∀ i, f i = zero) :
    finSum zero add f = zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finSum]
      rw [ih _ (fun i => hf _), hf, h0]

private lemma finSum_add_ab {α : Type} (zero : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (h0 : ∀ a, add zero a = a) {n : Nat} (f g : Fin n → α) :
    finSum zero add (fun i => add (f i) (g i)) =
      add (finSum zero add f) (finSum zero add g) := by
  induction n with
  | zero => exact (h0 zero).symm
  | succ k ih =>
      simp only [finSum]
      rw [ih]
      let A := finSum zero add (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      let B := finSum zero add (fun i : Fin k => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      let C := f ⟨k, Nat.lt_succ_self k⟩
      let D := g ⟨k, Nat.lt_succ_self k⟩
      change add (add A B) (add C D) = add (add A C) (add B D)
      rw [hassoc, ← hassoc B C D, hcomm B C, hassoc C B D, ← hassoc A C]

private lemma finSum_hom {α β : Type} (z1 : α) (a1 : α → α → α) (z2 : β) (a2 : β → β → β)
    (φ : α → β) (hz : φ z1 = z2) (ha : ∀ x y, φ (a1 x y) = a2 (φ x) (φ y))
    {n : Nat} (f : Fin n → α) :
    φ (finSum z1 a1 f) = finSum z2 a2 (fun i => φ (f i)) := by
  induction n with
  | zero => exact hz
  | succ k ih =>
      simp only [finSum]
      rw [ha, ih]

private lemma finSum_swap_ab {α : Type} (zero : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (h0 : ∀ a, add zero a = a) {m n : Nat} (f : Fin m → Fin n → α) :
    finSum zero add (fun i => finSum zero add (fun j => f i j)) =
      finSum zero add (fun j => finSum zero add (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [finSum]
      exact (finSum_zero_ab zero add (h0 zero) _ (fun _ => rfl)).symm
  | succ k ih =>
      simp only [finSum]
      rw [ih]
      exact (finSum_add_ab zero add hassoc hcomm h0 _ _).symm

private lemma finSum_append_ab {α : Type} (zero : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h0r : ∀ a, add a zero = a) {m n : Nat} (f : Fin (m + n) → α) :
    finSum zero add f =
      add (finSum zero add (fun i : Fin m => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩))
          (finSum zero add (fun j : Fin n => f ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)) := by
  induction n with
  | zero =>
      simp only [finSum]
      rw [h0r]
      exact finSum_congr zero add _ _ (fun _ => rfl)
  | succ k ih =>
      simp only [finSum]
      rw [← hassoc]
      have h1 := ih (fun i : Fin (m + k) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      change add (finSum zero add (fun i : Fin (m + k) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (f ⟨m + k, Nat.lt_succ_self (m + k)⟩) = _
      rw [h1]

private lemma finSum_single_ab {α : Type} (zero : α) (add : α → α → α)
    (h0l : ∀ a, add zero a = a) (h0r : ∀ a, add a zero = a)
    {n : Nat} (idx : Fin n) (f : Fin n → α) (hf : ∀ j : Fin n, j ≠ idx → f j = zero) :
    finSum zero add f = f idx := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
      simp only [finSum]
      by_cases h : idx.1 = k
      · have hidx : idx = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
        subst hidx
        have hz : finSum zero add (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = zero := by
          apply finSum_zero_ab zero add (h0l zero)
          intro i
          apply hf
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        rw [hz, h0l]
      · have hlt : idx.1 < k := by omega
        have hlast : f ⟨k, Nat.lt_succ_self k⟩ = zero := by
          apply hf
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        rw [hlast, h0r]
        exact ih ⟨idx.1, hlt⟩ (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun j hj => by
          apply hf
          intro heq
          apply hj
          exact Fin.ext (by
            have := congrArg Fin.val heq
            exact this))

private lemma finSum_eq_sum_pair {α : Type} (zero : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h0r : ∀ a, add a zero = a) {m n : Nat} (f : Fin m → α) (g : Fin n → α) :
    add (finSum zero add f) (finSum zero add g) =
      finSum zero add (fun idx : Fin (m + n) =>
        if h : idx.1 < m then f ⟨idx.1, h⟩ else g ⟨idx.1 - m, by omega⟩) := by
  rw [finSum_append_ab zero add hassoc h0r]
  congr 1
  · apply finSum_congr; intro i; simp [i.2]
  · apply finSum_congr; intro j
    have hnot : ¬ (m + j.1 < m) := by omega
    simp [hnot]

private def finDiv {m n : Nat} (k : Fin (m * n)) : Fin m :=
  ⟨k.1 / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm m n))⟩

private def finMod {m n : Nat} (k : Fin (m * n)) : Fin n :=
  ⟨k.1 % n, Nat.mod_lt k.1 (Nat.pos_of_ne_zero (fun hn =>
    Nat.not_lt_zero k.1 (Nat.lt_of_lt_of_eq k.2 (by rw [hn, Nat.mul_zero]))))⟩

private lemma finSum_cast {α : Type} (zero : α) (add : α → α → α) {m n : Nat} (h : m = n)
    (f : Fin n → α) :
    finSum zero add f = finSum zero add (fun i : Fin m => f ⟨i.1, h ▸ i.2⟩) := by
  subst h
  rfl

private lemma finSum_prod_reindex {α : Type} (zero : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h0r : ∀ a, add a zero = a)
    {m n : Nat} (f : Fin m → Fin n → α) :
    finSum zero add (fun i : Fin m => finSum zero add (fun j : Fin n => f i j)) =
      finSum zero add (fun k : Fin (m * n) => f (finDiv k) (finMod k)) := by
  induction m with
  | zero =>
      have h0 : 0 = 0 * n := (Nat.zero_mul n).symm
      rw [finSum_cast zero add h0]
      rfl
  | succ m' ih =>
      simp only [finSum]
      rw [ih]
      have hmn : m' * n + n = (m' + 1) * n := (Nat.succ_mul m' n).symm
      rw [finSum_cast zero add hmn, finSum_append_ab zero add hassoc h0r]
      congr 1
      apply finSum_congr
      intro j
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
      have hdiv : (m' * n + j.1) / n = m' := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
      have hmod : (m' * n + j.1) % n = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      congr 1
      · exact Fin.ext hdiv.symm
      · exact Fin.ext hmod.symm

private lemma signNeg_succ {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (j : Nat) (a : M) : signNeg R.neg (j + 1) a = R.neg (signNeg R.neg j a) := by
  unfold signNeg
  by_cases h : j % 2 = 0
  · have h1 : (j + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (j + 1) % 2 = 0 := by omega
    simp [h, h1, gr_neg_neg]

private lemma isFinDim_imp_locallyFinite {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (h : IsFinDim R) : IsLocallyFinite R := by
  rcases h with ⟨d, e, coord, hspan, _⟩
  intro m
  exact ⟨d, e, ⟨coord m, hspan m⟩, fun g j => ⟨coord (R.act g (e j)), hspan (R.act g (e j))⟩⟩

/-! ### Section 2: Representative functions, `I_G(L)`, `Q(L)`, and Dimension Shifting -/

private lemma isRepFun_const {K : Type} (F : KField K) (G : Grp) (c : K) :
    IsRepFun F G (fun _ => c) := by
  refine ⟨1, fun _ _ => c, fun _ _ => F.one, fun g x => ?_⟩
  simp [finSum, F.zero_add, F.one_mul]

private lemma isRepFun_add {K : Type} (F : KField K) (G : Grp) {h₁ h₂ : G.car → K}
    (H1 : IsRepFun F G h₁) (H2 : IsRepFun F G h₂) :
    IsRepFun F G (fun x => F.add (h₁ x) (h₂ x)) := by
  rcases H1 with ⟨d₁, u₁, c₁, hu₁⟩
  rcases H2 with ⟨d₂, u₂, c₂, hu₂⟩
  refine ⟨d₁ + d₂,
    fun j => if h : j.1 < d₁ then u₁ ⟨j.1, h⟩ else u₂ ⟨j.1 - d₁, by omega⟩,
    fun g j => if h : j.1 < d₁ then c₁ g ⟨j.1, h⟩ else c₂ g ⟨j.1 - d₁, by omega⟩,
    fun g x => ?_⟩
  dsimp only
  rw [hu₁ g x, hu₂ g x, finSum_eq_sum_pair F.zero F.add F.add_assoc (kf_add_zero F)]
  apply finSum_congr
  intro j
  split <;> rfl

private lemma isRepFun_smul {K : Type} (F : KField K) (G : Grp) (a : K) {h : G.car → K}
    (H : IsRepFun F G h) : IsRepFun F G (fun x => F.mul a (h x)) := by
  rcases H with ⟨d, u, c, hu⟩
  refine ⟨d, u, fun g j => F.mul a (c g j), fun g x => ?_⟩
  dsimp only
  rw [hu g x]
  rw [finSum_hom F.zero F.add F.zero F.add (F.mul a) (kf_mul_zero F a) (F.left_distrib a)]
  apply finSum_congr
  intro j
  exact (F.mul_assoc a (c g j) (u j x)).symm

private lemma isRepFun_mul {K : Type} (F : KField K) (G : Grp) {h₁ h₂ : G.car → K}
    (H1 : IsRepFun F G h₁) (H2 : IsRepFun F G h₂) :
    IsRepFun F G (fun x => F.mul (h₁ x) (h₂ x)) := by
  rcases H1 with ⟨d₁, u₁, c₁, hu₁⟩
  rcases H2 with ⟨d₂, u₂, c₂, hu₂⟩
  refine ⟨d₁ * d₂,
    fun k x => F.mul (u₁ (finDiv k) x) (u₂ (finMod k) x),
    fun g k => F.mul (c₁ g (finDiv k)) (c₂ g (finMod k)),
    fun g x => ?_⟩
  dsimp only
  rw [hu₁ g x, hu₂ g x]
  rw [← finSum_prod_reindex F.zero F.add F.add_assoc (kf_add_zero F)
    (fun i j => F.mul (F.mul (c₁ g i) (c₂ g j)) (F.mul (u₁ i x) (u₂ j x)))]
  rw [finSum_hom F.zero F.add F.zero F.add
    (fun a => F.mul a (finSum F.zero F.add (fun j => F.mul (c₂ g j) (u₂ j x))))
    (kf_zero_mul F _) (fun a b => kf_right_distrib F a b _)]
  apply finSum_congr
  intro i
  rw [finSum_hom F.zero F.add F.zero F.add (F.mul (F.mul (c₁ g i) (u₁ i x)))
    (kf_mul_zero F _) (F.left_distrib _)]
  apply finSum_congr
  intro j
  rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc (u₁ i x), F.mul_comm (u₁ i x) (c₂ g j), F.mul_assoc]

private lemma isRepFun_rightTranslate {K : Type} (F : KField K) (G : Grp) {h : G.car → K}
    (H : IsRepFun F G h) (g₀ : G.car) : IsRepFun F G (fun x => h (G.mul x g₀)) := by
  rcases H with ⟨d, u, c, hu⟩
  refine ⟨d, u, fun g j => c (G.mul g g₀) j, fun g x => ?_⟩
  dsimp only
  rw [G.mul_assoc, hu (G.mul g g₀) x]

private lemma isRepFun_leftTranslate {K : Type} (F : KField K) (G : Grp) {h : G.car → K}
    (H : IsRepFun F G h) (g₀ : G.car) : IsRepFun F G (fun x => h (G.mul g₀ x)) := by
  rcases H with ⟨d, u, c, hu⟩
  refine ⟨d, fun j x => u j (G.mul g₀ x), c, fun g x => ?_⟩
  dsimp only
  rw [← G.mul_assoc, hu g (G.mul g₀ x)]

/-- Schur-complement rank reduction: any rank-`n` bilinear function `f : X → Y → K`
    decomposes as a finite sum `∑ a, A a x * B a y` where each `A a` is in the span
    of columns `x ↦ f x y'` and each `B a` is in the span of rows `y ↦ f x' y`. -/
private lemma bilinear_rank_decomp {K X Y : Type} (F : KField K)
    (P : (X → K) → Prop) (Q : (Y → K) → Prop)
    (hP_add : ∀ a b, P a → P b → P (fun x => F.add (a x) (b x)))
    (hP_smul : ∀ c a, P a → P (fun x => F.mul c (a x)))
    (hQ_add : ∀ a b, Q a → Q b → Q (fun y => F.add (a y) (b y)))
    (hQ_smul : ∀ c a, Q a → Q (fun y => F.mul c (a y))) :
    ∀ (n : Nat) (f : X → Y → K) (u : Fin n → X → K) (c : Y → Fin n → K),
      (∀ x y, f x y = finSum F.zero F.add (fun j => F.mul (c y j) (u j x))) →
      (∀ y, P (fun x => f x y)) → (∀ x, Q (fun y => f x y)) →
      ∃ (r : Nat) (A : Fin r → X → K) (B : Fin r → Y → K),
        (∀ j, P (A j)) ∧ (∀ j, Q (B j)) ∧
        ∀ x y, f x y = finSum F.zero F.add (fun j => F.mul (A j x) (B j y)) := by
  intro n
  induction n with
  | zero =>
      intro f _ _ hf _ _
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, hf⟩
  | succ k ih =>
      intro f u c hf hP hQ
      classical
      by_cases hall : ∀ x y, f x y = F.zero
      · refine ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
        intro x y; exact hall x y
      · have hex : ∃ x₀ y₀, f x₀ y₀ ≠ F.zero :=
          Classical.byContradiction (fun hno => hall (fun x y =>
            Classical.byContradiction (fun hne => hno ⟨x, y, hne⟩)))
        rcases hex with ⟨x₀, y₀, hne⟩
        have hexIdx : ∃ idx : Fin (k + 1), u idx x₀ ≠ F.zero :=
          Classical.byContradiction (fun hno => hne (by
            rw [hf x₀ y₀]
            apply finSum_zero_ab F.zero F.add (F.zero_add F.zero)
            intro j
            have hj : u j x₀ = F.zero :=
              Classical.byContradiction (fun hju => hno ⟨j, hju⟩)
            rw [hj, kf_mul_zero]))
        rcases hexIdx with ⟨idx, huidx⟩
        let p := F.inv (f x₀ y₀)
        have hp : F.mul (f x₀ y₀) p = F.one := F.mul_inv _ hne
        let q := F.inv (u idx x₀)
        have hq : F.mul (u idx x₀) q = F.one := F.mul_inv _ huidx
        let f' : X → Y → K := fun x y =>
          F.add (f x y) (F.neg (F.mul p (F.mul (f x y₀) (f x₀ y))))
        -- Map `Fin k → Fin (k + 1)` skipping `idx`
        let skip : Fin k → Fin (k + 1) := fun j =>
          if hj : j.1 < idx.1 then ⟨j.1, Nat.lt_succ_of_lt j.2⟩
          else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        let v : Fin k → X → K := fun j x =>
          F.add (u (skip j) x) (F.neg (F.mul q (F.mul (u (skip j) x₀) (u idx x))))
        let d : Y → Fin k → K := fun y j =>
          F.add (c y (skip j)) (F.neg (F.mul p (F.mul (f x₀ y) (c y₀ (skip j)))))
        -- Helper: split `Fin (k + 1)` sum into `idx` term + `skip` sum
        have hSplit : ∀ (g : Fin (k + 1) → K),
            finSum F.zero F.add g =
              F.add (g idx) (finSum F.zero F.add (fun j : Fin k => g (skip j))) := by
          intro g
          have h1 : ∀ (m : Nat) (idx' : Fin (m + 1)) (g' : Fin (m + 1) → K),
              finSum F.zero F.add g' =
                F.add (g' idx') (finSum F.zero F.add (fun j : Fin m =>
                  g' (if j.1 < idx'.1 then ⟨j.1, Nat.lt_succ_of_lt j.2⟩
                      else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))) := by
            intro m
            induction m with
            | zero =>
                intro idx' g'
                have h0 : idx' = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
                subst h0
                simp [finSum, F.zero_add, kf_add_zero]
            | succ m' ihm =>
                intro idx' g'
                by_cases hlast : idx'.1 = m' + 1
                · have hidx' : idx' = ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ := Fin.ext hlast
                  subst hidx'
                  change F.add (finSum F.zero F.add (fun i : Fin (m' + 1) => g' ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                    (g' ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) = _
                  rw [F.add_comm]
                  congr 1
                  apply finSum_congr
                  intro j
                  simp [j.2]
                · have hlt : idx'.1 < m' + 1 := by omega
                  change F.add (finSum F.zero F.add (fun i : Fin (m' + 1) => g' ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                    (g' ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) =
                    F.add (g' idx') (F.add (finSum F.zero F.add (fun j : Fin m' =>
                      g' (if j.1 < idx'.1 then ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.2)⟩
                          else ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.2)⟩)))
                      (g' (if m' < idx'.1 then ⟨m', Nat.lt_succ_of_lt (Nat.lt_succ_self m')⟩
                          else ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩)))
                  rw [ihm ⟨idx'.1, hlt⟩ (fun i => g' ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
                  rw [F.add_assoc]
                  congr 1
                  congr 1
                  · apply finSum_congr
                    intro j
                    by_cases hj : j.1 < idx'.1
                    · simp [hj]
                    · simp [hj]
                  · have hnot : ¬ (m' < idx'.1) := by omega
                    simp [hnot]
          exact h1 k idx g
        -- Check `f' x y = ∑ j, d y j * v j x`
        have hf' : ∀ x y, f' x y = finSum F.zero F.add (fun j => F.mul (d y j) (v j x)) := by
          intro x y
          have hStep : ∀ (y' : Y),
              F.add (f x y') (F.neg (F.mul q (F.mul (u idx x) (f x₀ y')))) =
                finSum F.zero F.add (fun j : Fin k => F.mul (c y' (skip j)) (v j x)) := by
            intro y'
            rw [hf x y', hf x₀ y', hSplit, hSplit]
            let S₁ := finSum F.zero F.add (fun j : Fin k => F.mul (c y' (skip j)) (u (skip j) x))
            let S₂ := finSum F.zero F.add (fun j : Fin k => F.mul (c y' (skip j)) (u (skip j) x₀))
            have hmlc : ∀ a b c : K, F.mul a (F.mul b c) = F.mul b (F.mul a c) := fun a b c => by
              rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]
            have hqmul : F.mul q (F.mul (u idx x) (F.mul (c y' idx) (u idx x₀))) =
                F.mul (c y' idx) (u idx x) := by
              calc F.mul q (F.mul (u idx x) (F.mul (c y' idx) (u idx x₀)))
                  = F.mul q (F.mul (u idx x₀) (F.mul (c y' idx) (u idx x))) := by
                      rw [hmlc (u idx x) (c y' idx), F.mul_comm (u idx x) (u idx x₀), hmlc (c y' idx) (u idx x₀)]
                _ = F.mul (F.mul (u idx x₀) q) (F.mul (c y' idx) (u idx x)) := by
                      rw [← F.mul_assoc, F.mul_comm q (u idx x₀)]
                _ = F.mul (c y' idx) (u idx x) := by rw [hq, F.one_mul]
            rw [F.left_distrib, F.left_distrib, hqmul, kf_neg_add_distrib]
            rw [F.add_assoc, ← F.add_assoc S₁, F.add_comm S₁, F.add_assoc (F.neg (F.mul (c y' idx) (u idx x))),
              ← F.add_assoc (F.mul (c y' idx) (u idx x)), F.add_neg, F.zero_add]
            rw [finSum_hom F.zero F.add F.zero F.add
              (fun z => F.neg (F.mul q (F.mul (u idx x) z)))
              (by rw [kf_mul_zero, kf_mul_zero, kf_neg_zero])
              (fun a b => by rw [F.left_distrib, F.left_distrib, kf_neg_add_distrib])]
            rw [← finSum_add_ab F.zero F.add F.add_assoc F.add_comm F.zero_add]
            apply finSum_congr
            intro j
            dsimp [v]
            rw [F.left_distrib, kf_mul_neg]
            congr 1; congr 1
            rw [hmlc (u idx x) (c y' (skip j)), hmlc q (c y' (skip j)), F.mul_comm (u idx x) (u (skip j) x₀)]
          have hA := hStep y
          have hB := congrArg (F.mul (F.mul p (f x₀ y))) (hStep y₀)
          have hLHS : f' x y = F.add
              (F.add (f x y) (F.neg (F.mul q (F.mul (u idx x) (f x₀ y)))))
              (F.neg (F.mul (F.mul p (f x₀ y))
                (F.add (f x y₀) (F.neg (F.mul q (F.mul (u idx x) (f x₀ y₀))))))) := by
            rw [F.left_distrib, kf_mul_neg, kf_neg_add_distrib, kf_neg_neg]
            have hmlc : ∀ a b c : K, F.mul a (F.mul b c) = F.mul b (F.mul a c) := fun a b c => by
              rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]
            have hcancel : F.mul (F.mul p (f x₀ y)) (F.mul q (F.mul (u idx x) (f x₀ y₀))) =
                F.mul q (F.mul (u idx x) (f x₀ y)) := by
              calc F.mul (F.mul p (f x₀ y)) (F.mul q (F.mul (u idx x) (f x₀ y₀)))
                  = F.mul p (F.mul q (F.mul (u idx x) (F.mul (f x₀ y₀) (f x₀ y)))) := by
                      rw [F.mul_assoc p, hmlc (f x₀ y) q, hmlc (f x₀ y) (u idx x), F.mul_comm (f x₀ y) (f x₀ y₀)]
                _ = F.mul (F.mul (f x₀ y₀) p) (F.mul q (F.mul (u idx x) (f x₀ y))) := by
                      rw [hmlc (u idx x) (f x₀ y₀), hmlc q (f x₀ y₀), ← F.mul_assoc p, F.mul_comm p (f x₀ y₀)]
                _ = F.mul q (F.mul (u idx x) (f x₀ y)) := by rw [hp, F.one_mul]
            rw [hcancel]
            have hT2 : F.mul (F.mul p (f x₀ y)) (f x y₀) = F.mul p (F.mul (f x y₀) (f x₀ y)) := by
              rw [F.mul_assoc, F.mul_comm (f x₀ y) (f x y₀)]
            rw [hT2]
            dsimp [f']
            rw [F.add_assoc, ← F.add_assoc (F.neg (F.mul q (F.mul (u idx x) (f x₀ y)))),
              F.add_comm (F.neg (F.mul q (F.mul (u idx x) (f x₀ y)))),
              F.add_assoc (F.neg (F.mul p (F.mul (f x y₀) (f x₀ y)))),
              kf_neg_add, kf_add_zero]
          rw [hLHS, hA, hB]
          rw [finSum_hom F.zero F.add F.zero F.add
            (fun z => F.neg (F.mul (F.mul p (f x₀ y)) z))
            (by rw [kf_mul_zero, kf_neg_zero])
            (fun a b => by rw [F.left_distrib, kf_neg_add_distrib])]
          rw [← finSum_add_ab F.zero F.add F.add_assoc F.add_comm F.zero_add]
          apply finSum_congr
          intro j
          dsimp [d]
          rw [kf_right_distrib, kf_neg_mul]
          congr 1; congr 1
          rw [F.mul_assoc, F.mul_assoc, F.mul_assoc]
        have hP' : ∀ y, P (fun x => f' x y) := by
          intro y
          apply hP_add
          · exact hP y
          · have h1 : (fun x => F.neg (F.mul p (F.mul (f x y₀) (f x₀ y)))) =
                (fun x => F.mul (F.neg (F.mul p (f x₀ y))) (f x y₀)) := by
              funext x
              rw [kf_neg_mul, F.mul_assoc, F.mul_comm (f x₀ y) (f x y₀)]
            rw [h1]
            exact hP_smul _ _ (hP y₀)
        have hQ' : ∀ x, Q (fun y => f' x y) := by
          intro x
          apply hQ_add
          · exact hQ x
          · have h1 : (fun y => F.neg (F.mul p (F.mul (f x y₀) (f x₀ y)))) =
                (fun y => F.mul (F.neg (F.mul p (f x y₀))) (f x₀ y)) := by
              funext y
              rw [kf_neg_mul, F.mul_assoc]
            rw [h1]
            exact hQ_smul _ _ (hQ x₀)
        rcases ih f' v d hf' hP' hQ' with ⟨r, A, B, hPA, hQB, hdecomp⟩
        refine ⟨r + 1,
          fun j => if hj : j.1 < r then A ⟨j.1, hj⟩ else fun x => F.mul p (f x y₀),
          fun j => if hj : j.1 < r then B ⟨j.1, hj⟩ else fun y => f x₀ y,
          fun j => by
            dsimp only
            split
            · exact hPA _
            · exact hP_smul p _ (hP y₀),
          fun j => by
            dsimp only
            split
            · exact hQB _
            · exact hQ x₀,
          fun x y => ?_⟩
        simp only [finSum]
        have hlt : ¬ (r < r) := Nat.lt_irrefl r
        simp only [hlt, dite_false]
        have hsum : finSum F.zero F.add (fun i : Fin r =>
            F.mul ((if hi : i.1 < r then A ⟨i.1, hi⟩ else fun x => F.mul p (f x y₀)) x)
                  ((if hi : i.1 < r then B ⟨i.1, hi⟩ else fun y => f x₀ y) y)) = f' x y := by
          rw [hdecomp x y]
          apply finSum_congr
          intro i
          simp [i.2]
        rw [hsum]
        dsimp [f']
        rw [F.add_assoc, ← F.mul_assoc, kf_neg_add, kf_add_zero]

private lemma isRepFun_comul {K : Type} (F : KField K) (G : Grp) {h : G.car → K}
    (H : IsRepFun F G h) :
    ∃ (d : Nat) (a b : Fin d → G.car → K),
      (∀ j, IsRepFun F G (a j)) ∧ (∀ j, IsRepFun F G (b j)) ∧
      ∀ x y : G.car, h (G.mul x y) = finSum F.zero F.add (fun j => F.mul (a j x) (b j y)) := by
  rcases H with ⟨d, u, c, hu⟩
  exact bilinear_rank_decomp F (IsRepFun F G) (IsRepFun F G)
    (fun _ _ ha hb => isRepFun_add F G ha hb)
    (fun a _ hb => isRepFun_smul F G a hb)
    (fun _ _ ha hb => isRepFun_add F G ha hb)
    (fun a _ hb => isRepFun_smul F G a hb)
    d (fun x y => h (G.mul x y)) u c (fun x y => hu y x)
    (fun y => isRepFun_rightTranslate F G ⟨d, u, c, hu⟩ y)
    (fun x => isRepFun_leftTranslate F G ⟨d, u, c, hu⟩ x)


/-! ### Section 2: Homogeneous Cochains, `d² = 0`, `I_G(L)`, `Q_G(L)`, and Dimension Shifting -/

private def omitFin {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.1 < j.1 then ⟨k.1, Nat.lt_succ_of_lt k.2⟩ else ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩

private lemma omitFin_comm {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.1 ≤ j.1)
    (k : Fin n) :
    omitFin i (omitFin j k) =
      omitFin ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (omitFin ⟨i.1, by omega⟩ k) := by
  apply Fin.ext
  by_cases h1 : k.1 < j.1
  · by_cases h2 : k.1 < i.1
    · have h3 : k.1 < j.1 + 1 := by omega
      simp [omitFin, h1, h2, h3]
    · have h3 : k.1 + 1 < j.1 + 1 := by omega
      simp [omitFin, h1, h2, h3]
  · have h2 : ¬ (k.1 < i.1) := by omega
    have h3 : ¬ (k.1 + 1 < i.1) := by omega
    have h4 : ¬ (k.1 + 1 < j.1 + 1) := by omega
    simp [omitFin, h1, h2, h3, h4]

private def homCoboundary {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (n : Nat) (Φ : (Fin (n + 1) → G.car) → M) : (Fin (n + 2) → G.car) → M :=
  fun x => finSum R.zero R.add (fun j : Fin (n + 2) =>
    signNeg R.neg j.1 (Φ (fun k => x (omitFin j k))))

private lemma signNeg_add_gr {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (a b : Nat) (x : M) :
    signNeg R.neg a (signNeg R.neg b x) = signNeg R.neg (a + b) x := by
  unfold signNeg
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, gr_neg_neg]

private lemma signNeg_succ_gr {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (a : Nat) (x : M) :
    signNeg R.neg (a + 1) x = R.neg (signNeg R.neg a x) := by
  unfold signNeg
  by_cases ha : a % 2 = 0
  · have h1 : (a + 1) % 2 ≠ 0 := by omega
    simp [ha, h1]
  · have h1 : (a + 1) % 2 = 0 := by omega
    simp [ha, h1, gr_neg_neg]

private lemma signNeg_zero_gr {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (a : Nat) : signNeg R.neg a R.zero = R.zero := by
  unfold signNeg
  split
  · rfl
  · exact gr_neg_zero R

private lemma signNeg_add_distrib_gr {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (a : Nat) (x y : M) :
    signNeg R.neg a (R.add x y) = R.add (signNeg R.neg a x) (signNeg R.neg a y) := by
  unfold signNeg
  split
  · rfl
  · exact gr_neg_add_distrib R x y

private lemma signNeg_neg_gr {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (a : Nat) (x : M) :
    signNeg R.neg a (R.neg x) = R.neg (signNeg R.neg a x) := by
  unfold signNeg
  split
  · rfl
  · rfl

private lemma finSum_gr_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {n : Nat} (f : Fin n → M) (hf : ∀ i, f i = R.zero) :
    finSum R.zero R.add f = R.zero :=
  finSum_zero_ab R.zero R.add (R.zero_add R.zero) f hf

private lemma finSum_gr_add {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {n : Nat} (f g : Fin n → M) :
    finSum R.zero R.add (fun i => R.add (f i) (g i)) =
      R.add (finSum R.zero R.add f) (finSum R.zero R.add g) :=
  finSum_add_ab R.zero R.add R.add_assoc R.add_comm R.zero_add f g

private lemma finSum_gr_neg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {n : Nat} (f : Fin n → M) :
    R.neg (finSum R.zero R.add f) = finSum R.zero R.add (fun i => R.neg (f i)) :=
  finSum_hom R.zero R.add R.zero R.add R.neg (gr_neg_zero R) (gr_neg_add_distrib R) f

private lemma finSum_gr_swap {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {m n : Nat} (f : Fin m → Fin n → M) :
    finSum R.zero R.add (fun i => finSum R.zero R.add (fun j => f i j)) =
      finSum R.zero R.add (fun j => finSum R.zero R.add (fun i => f i j)) :=
  finSum_swap_ab R.zero R.add R.add_assoc R.add_comm R.zero_add f

private lemma finSum_succ_first {α : Type} (zero : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h0l : ∀ a, add zero a = a) (h0r : ∀ a, add a zero = a)
    {n : Nat} (f : Fin (n + 1) → α) :
    finSum zero add f =
      add (f ⟨0, Nat.zero_lt_succ n⟩)
          (finSum zero add (fun i : Fin n => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
  induction n with
  | zero =>
      simp only [finSum, h0l, h0r]
  | succ k ih =>
      change add (finSum zero add (fun i : Fin (k + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), hassoc]
      rfl

private lemma homCoboundary_sq {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (n : Nat) (Φ : (Fin (n + 1) → G.car) → M) (x : Fin (n + 3) → G.car) :
    homCoboundary R (n + 1) (homCoboundary R n Φ) x = R.zero := by
  unfold homCoboundary
  have hterm : ∀ i : Fin (n + 3),
      signNeg R.neg i.1 (finSum R.zero R.add (fun j : Fin (n + 2) =>
        signNeg R.neg j.1 (Φ (fun k => x (omitFin i (omitFin j k)))))) =
      finSum R.zero R.add (fun j : Fin (n + 2) =>
        signNeg R.neg (i.1 + j.1) (Φ (fun k => x (omitFin i (omitFin j k))))) := by
    intro i
    rw [finSum_hom R.zero R.add R.zero R.add (signNeg R.neg i.1)
      (signNeg_zero_gr R i.1) (signNeg_add_distrib_gr R i.1)]
    apply finSum_congr
    intro j
    exact signNeg_add_gr R i.1 j.1 _
  rw [finSum_congr R.zero R.add _ _ hterm]
  let T : Fin (n + 3) → Fin (n + 2) → M :=
    fun i j => signNeg R.neg (i.1 + j.1) (Φ (fun k => x (omitFin i (omitFin j k))))
  have hsplit : ∀ i : Fin (n + 3),
      finSum R.zero R.add (fun j : Fin (n + 2) => T i j) =
      R.add (finSum R.zero R.add (fun j : Fin (n + 2) => if i.1 ≤ j.1 then T i j else R.zero))
            (finSum R.zero R.add (fun j : Fin (n + 2) => if j.1 < i.1 then T i j else R.zero)) := by
    intro i
    rw [← finSum_gr_add R]
    apply finSum_congr
    intro j
    by_cases h : i.1 ≤ j.1
    · have h' : ¬ (j.1 < i.1) := by omega
      simp [h, h', gr_add_zero]
    · have h' : j.1 < i.1 := by omega
      simp [h, h', R.zero_add]
  rw [finSum_congr R.zero R.add _ _ hsplit, finSum_gr_add R]
  -- First sum: i ranges over Fin (n+3), but i = n+2 contributes 0
  have hS1 : finSum R.zero R.add (fun i : Fin (n + 3) =>
      finSum R.zero R.add (fun j : Fin (n + 2) => if i.1 ≤ j.1 then T i j else R.zero)) =
      finSum R.zero R.add (fun i : Fin (n + 2) =>
        finSum R.zero R.add (fun j : Fin (n + 2) =>
          if i.1 ≤ j.1 then T ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j else R.zero)) := by
    change R.add (finSum R.zero R.add (fun i : Fin (n + 2) => _)) _ = _
    have hlast : finSum R.zero R.add (fun j : Fin (n + 2) =>
        if n + 2 ≤ j.1 then T ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ j else R.zero) = R.zero := by
      apply finSum_gr_zero R
      intro j
      have hnot : ¬ (n + 2 ≤ j.1) := by omega
      simp [hnot]
    dsimp only
    rw [hlast, gr_add_zero]
  -- Second sum: i = 0 contributes 0; shift i = j' + 1 and swap sums
  have hS2 : finSum R.zero R.add (fun i : Fin (n + 3) =>
      finSum R.zero R.add (fun j : Fin (n + 2) => if j.1 < i.1 then T i j else R.zero)) =
      finSum R.zero R.add (fun i : Fin (n + 2) =>
        finSum R.zero R.add (fun j : Fin (n + 2) =>
          if i.1 ≤ j.1 then R.neg (T ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j) else R.zero)) := by
    rw [finSum_succ_first R.zero R.add R.add_assoc R.zero_add (gr_add_zero R)]
    have hfirst : finSum R.zero R.add (fun j : Fin (n + 2) =>
        if j.1 < 0 then T ⟨0, Nat.zero_lt_succ (n + 2)⟩ j else R.zero) = R.zero := by
      apply finSum_gr_zero R
      intro j
      simp
    rw [hfirst, R.zero_add, finSum_gr_swap R]
    apply finSum_congr
    intro i
    apply finSum_congr
    intro j
    by_cases hij : i.1 ≤ j.1
    · have hlt : i.1 < j.1 + 1 := by omega
      simp only [hlt, hij, ite_true]
      dsimp [T]
      have hcomm : (fun k => x (omitFin ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (omitFin i k))) =
          (fun k => x (omitFin ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (omitFin j k))) := by
        funext k
        exact congrArg x (omitFin_comm ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j hij k).symm
      rw [hcomm]
      have hdeg : j.1 + 1 + i.1 = i.1 + j.1 + 1 := by omega
      rw [hdeg, signNeg_succ_gr R]
    · have hnot : ¬ (i.1 < j.1 + 1) := by omega
      simp [hnot, hij]
  rw [hS1, hS2, ← finSum_gr_add R]
  apply finSum_gr_zero R
  intro i
  rw [← finSum_gr_add R]
  apply finSum_gr_zero R
  intro j
  by_cases hij : i.1 ≤ j.1
  · simp [hij, R.add_neg]
  · simp [hij, R.zero_add]

private def prefixProd {G : Grp} {n : Nat} (g : Fin n → G.car) : (k : Nat) → k ≤ n → G.car
  | 0, _ => G.one
  | k + 1, hk => G.mul (prefixProd g k (Nat.le_of_succ_le hk)) (g ⟨k, hk⟩)

private def prefixVec {G : Grp} {n : Nat} (g : Fin n → G.car) : Fin (n + 1) → G.car :=
  fun k => prefixProd g k.1 (Nat.le_of_lt_succ k.2)

private def fromHom {G : Grp} {M : Type} {n : Nat} (Φ : (Fin (n + 1) → G.car) → M) :
    Cochain G M n :=
  fun g => Φ (prefixVec g)

private def toHom {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) {n : Nat}
    (f : Cochain G M n) : (Fin (n + 1) → G.car) → M :=
  fun x => R.act (x ⟨0, Nat.zero_lt_succ n⟩)
    (f (fun k : Fin n => G.mul (G.inv (x ⟨k.1, Nat.lt_succ_of_lt k.2⟩))
                               (x ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)))

private def IsEquiv {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) {n : Nat}
    (Φ : (Fin (n + 1) → G.car) → M) : Prop :=
  ∀ (g : G.car) (x : Fin (n + 1) → G.car), Φ (fun k => G.mul g (x k)) = R.act g (Φ x)

private lemma toHom_isEquiv {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {n : Nat} (f : Cochain G M n) : IsEquiv R (toHom R f) := by
  intro g x
  unfold toHom
  rw [R.act_mul]
  congr 1
  congr 1
  apply congrArg f
  funext k
  rw [grp_inv_mul_rev, G.mul_assoc, ← G.mul_assoc (G.inv g), G.inv_mul, G.one_mul]

private lemma prefixProd_dropFirst {G : Grp} {n : Nat} (g : Fin (n + 1) → G.car)
    (k : Nat) (hk : k ≤ n) :
    prefixProd g (k + 1) (Nat.succ_le_succ hk) =
      G.mul (g ⟨0, Nat.zero_lt_succ n⟩) (prefixProd (dropFirst g) k hk) := by
  induction k with
  | zero =>
      simp only [prefixProd, G.one_mul, G.mul_one]
  | succ m ih =>
      change G.mul (prefixProd g (m + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk)))
        (g ⟨m + 1, Nat.succ_lt_succ hk⟩) =
        G.mul (g ⟨0, Nat.zero_lt_succ n⟩)
          (G.mul (prefixProd (dropFirst g) m (Nat.le_of_succ_le hk)) (dropFirst g ⟨m, hk⟩))
      rw [ih (Nat.le_of_succ_le hk), G.mul_assoc]
      rfl

private lemma prefixProd_dropLast {G : Grp} {n : Nat} (g : Fin (n + 1) → G.car)
    (k : Nat) (hk : k ≤ n) :
    prefixProd g k (Nat.le_succ_of_le hk) = prefixProd (dropLast g) k hk := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [prefixProd]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl

private lemma prefixProd_mulFace {G : Grp} {n : Nat} (j : Fin n) (g : Fin (n + 1) → G.car)
    (k : Nat) (hk : k ≤ n) :
    prefixProd (mulFace j g) k hk =
      prefixProd g (if k < j.1 + 1 then k else k + 1) (by split <;> omega) := by
  induction k with
  | zero =>
      have h0 : 0 < j.1 + 1 := Nat.zero_lt_succ j.1
      simp only [h0, ite_true, prefixProd]
  | succ m ih =>
      by_cases hm : m < j.1
      · have h1 : m + 1 < j.1 + 1 := by omega
        have h2 : m < j.1 + 1 := by omega
        simp only [h1, ite_true, prefixProd]
        have ih' := ih (Nat.le_of_succ_le hk)
        simp only [h2, ite_true] at ih'
        rw [ih']
        congr 1
        unfold mulFace
        simp [hm]
      · by_cases hmeq : m = j.1
        · have h1 : ¬ (m + 1 < j.1 + 1) := by omega
          have h2 : m < j.1 + 1 := by omega
          simp only [h1, ite_false, prefixProd]
          have ih' := ih (Nat.le_of_succ_le hk)
          simp only [h2, ite_true] at ih'
          rw [ih']
          have hmf : mulFace j g ⟨m, hk⟩ =
              G.mul (g ⟨m, Nat.lt_succ_of_lt hk⟩) (g ⟨m + 1, Nat.succ_lt_succ hk⟩) := by
            unfold mulFace
            subst hmeq
            simp only [Nat.lt_irrefl, ite_false, ite_true]
          rw [hmf, ← G.mul_assoc]
        · have h1 : ¬ (m + 1 < j.1 + 1) := by omega
          have h2 : ¬ (m < j.1 + 1) := by omega
          simp only [h1, ite_false, prefixProd]
          have ih' := ih (Nat.le_of_succ_le hk)
          simp only [h2, ite_false] at ih'
          rw [ih']
          congr 1
          unfold mulFace
          have hnot1 : ¬ (m < j.1) := by omega
          have hnot2 : ¬ (m = j.1) := hmeq
          simp [hnot1, hnot2]

private lemma fromHom_homCoboundary {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {n : Nat} (Φ : (Fin (n + 1) → G.car) → M) (hEq : IsEquiv R Φ)
    (g : Fin (n + 1) → G.car) :
    fromHom (homCoboundary R n Φ) g = coboundary R n (fromHom Φ) g := by
  unfold fromHom homCoboundary coboundary
  change R.add (finSum R.zero R.add (fun j : Fin (n + 1) =>
      signNeg R.neg j.1 (Φ (fun k => prefixVec g (omitFin ⟨j.1, Nat.lt_succ_of_lt j.2⟩ k)))))
    (signNeg R.neg (n + 1) (Φ (fun k => prefixVec g (omitFin ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k)))) = _
  rw [finSum_succ_first R.zero R.add R.add_assoc R.zero_add (gr_add_zero R)]
  congr 1
  · congr 1
    · -- j = 0 term
      have h0 : signNeg R.neg 0 (Φ (fun k => prefixVec g (omitFin ⟨0, Nat.zero_lt_succ (n + 1)⟩ k))) =
          R.act (g ⟨0, Nat.zero_lt_succ n⟩) (Φ (prefixVec (dropFirst g))) := by
        change Φ (fun k => prefixVec g (omitFin ⟨0, Nat.zero_lt_succ (n + 1)⟩ k)) = _
        have hv : (fun k : Fin (n + 1) => prefixVec g (omitFin ⟨0, Nat.zero_lt_succ (n + 1)⟩ k)) =
            (fun k : Fin (n + 1) => G.mul (g ⟨0, Nat.zero_lt_succ n⟩) (prefixVec (dropFirst g) k)) := by
          funext k
          unfold prefixVec omitFin
          simp only [Nat.not_lt_zero, ite_false]
          exact prefixProd_dropFirst g k.1 (Nat.le_of_lt_succ k.2)
        rw [hv, hEq]
      exact h0
    · -- middle terms j : Fin n (index j.1 + 1)
      apply finSum_congr
      intro j
      congr 1
      congr 1
      funext k
      unfold prefixVec omitFin
      have h := prefixProd_mulFace j g k.1 (Nat.le_of_lt_succ k.2)
      rw [h]
      by_cases hk : k.1 < j.1 + 1
      · simp [hk]
      · simp [hk]
  · -- last term j = n + 1
    congr 1
    congr 1
    funext k
    unfold prefixVec omitFin
    have hk : k.1 < n + 1 := k.2
    simp only [hk, ite_true]
    exact prefixProd_dropLast g k.1 (Nat.le_of_lt_succ k.2)

private lemma fromHom_toHom {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {n : Nat} (f : Cochain G M n) : fromHom (toHom R f) = f := by
  funext g
  unfold fromHom toHom prefixVec
  change R.act G.one (f (fun k : Fin n =>
    G.mul (G.inv (prefixProd g k.1 (Nat.le_of_lt_succ (Nat.lt_succ_of_lt k.2))))
          (prefixProd g (k.1 + 1) (Nat.le_of_lt_succ (Nat.succ_lt_succ k.2))))) = f g
  rw [R.act_one]
  congr 1
  funext k
  simp only [prefixProd, ← G.mul_assoc, G.inv_mul, G.one_mul]

private lemma toHom_fromHom {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {n : Nat} (Φ : (Fin (n + 1) → G.car) → M) (hEq : IsEquiv R Φ) :
    toHom R (fromHom Φ) = Φ := by
  funext x
  unfold toHom fromHom
  rw [← hEq]
  congr 1
  funext k
  unfold prefixVec
  have h : ∀ (m : Nat) (hm : m ≤ n),
      G.mul (x ⟨0, Nat.zero_lt_succ n⟩)
        (prefixProd (fun j : Fin n => G.mul (G.inv (x ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
          (x ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) m hm) = x ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m
    induction m with
    | zero => intro _; simp [prefixProd, G.mul_one]
    | succ r ih =>
        intro hr
        simp only [prefixProd, ← G.mul_assoc]
        rw [ih (Nat.le_of_succ_le hr), G.mul_assoc, ← G.mul_assoc (x ⟨r, _⟩),
          G.mul_inv, G.one_mul]
  exact h k.1 (Nat.le_of_lt_succ k.2)

private lemma homCoboundary_isEquiv {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {n : Nat} (Φ : (Fin (n + 1) → G.car) → M) (hEq : IsEquiv R Φ) :
    IsEquiv R (homCoboundary R n Φ) := by
  intro g x
  unfold homCoboundary
  rw [finSum_hom R.zero R.add R.zero R.add (R.act g) (gr_act_zero R g) (R.act_add g)]
  apply finSum_congr
  intro j
  have hsn : ∀ (a : Nat) (y : M), R.act g (signNeg R.neg a y) = signNeg R.neg a (R.act g y) := by
    intro a y; unfold signNeg; split
    · rfl
    · exact gr_act_neg R g y
  rw [hsn, ← hEq]

private lemma coboundary_coboundary {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (i : Nat) (f : Cochain G M i) (g : Fin (i + 2) → G.car) :
    coboundary R (i + 1) (coboundary R i f) g = R.zero := by
  have h1 : coboundary R i f = fromHom (homCoboundary R i (toHom R f)) := by
    funext x
    rw [fromHom_homCoboundary R (toHom R f) (toHom_isEquiv R f) x, fromHom_toHom]
  rw [h1]
  rw [← fromHom_homCoboundary R (homCoboundary R i (toHom R f))
    (homCoboundary_isEquiv R (toHom R f) (toHom_isEquiv R f)) g]
  exact homCoboundary_sq R i (toHom R f) (prefixVec g)

/-! ### Coboundary linearity and cohomology quotient characterization -/

private def cochainAdd {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} (f₁ f₂ : Cochain G M i) : Cochain G M i :=
  fun g => R.add (f₁ g) (f₂ g)

private def cochainNeg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} (f : Cochain G M i) : Cochain G M i :=
  fun g => R.neg (f g)

private lemma coboundary_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (g : Fin (i + 1) → G.car) :
    coboundary R i (fun _ => R.zero) g = R.zero := by
  unfold coboundary
  rw [gr_act_zero, signNeg_zero_gr, gr_add_zero, R.zero_add]
  apply finSum_gr_zero R
  intro j
  exact signNeg_zero_gr R _

private lemma coboundary_add {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f₁ f₂ : Cochain G M i) (g : Fin (i + 1) → G.car) :
    coboundary R i (cochainAdd R f₁ f₂) g =
      R.add (coboundary R i f₁ g) (coboundary R i f₂ g) := by
  unfold coboundary cochainAdd
  rw [R.act_add, signNeg_add_distrib_gr]
  have hmid : finSum R.zero R.add (fun j : Fin i =>
      signNeg R.neg (j.1 + 1) (R.add (f₁ (mulFace j g)) (f₂ (mulFace j g)))) =
      R.add (finSum R.zero R.add (fun j : Fin i => signNeg R.neg (j.1 + 1) (f₁ (mulFace j g))))
            (finSum R.zero R.add (fun j : Fin i => signNeg R.neg (j.1 + 1) (f₂ (mulFace j g)))) := by
    rw [← finSum_gr_add R]
    apply finSum_congr
    intro j
    exact signNeg_add_distrib_gr R _ _ _
  rw [hmid]
  have h4 : ∀ a b c d : M, R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
    intro a b c d
    rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc a c]
  rw [h4 (R.act _ _) _ (finSum _ _ _) _, h4]

private lemma coboundary_neg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f : Cochain G M i) (g : Fin (i + 1) → G.car) :
    coboundary R i (cochainNeg R f) g = R.neg (coboundary R i f g) := by
  unfold coboundary cochainNeg
  rw [gr_act_neg, signNeg_neg_gr, gr_neg_add_distrib, gr_neg_add_distrib, finSum_gr_neg R]
  congr 1; congr 1
  apply finSum_congr
  intro j
  exact signNeg_neg_gr R _ _

private lemma coboundary_sub {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f₁ f₂ : Cochain G M i) (g : Fin (i + 1) → G.car) :
    coboundary R i (cochainSub R f₁ f₂) g =
      R.add (coboundary R i f₁ g) (R.neg (coboundary R i f₂ g)) := by
  have h : cochainSub R f₁ f₂ = cochainAdd R f₁ (cochainNeg R f₂) := rfl
  rw [h, coboundary_add, coboundary_neg]

private lemma quot_mk_eq_iff {α : Type} {r : α → α → Prop}
    (hrefl : ∀ a, r a a) (hsym : ∀ a b, r a b → r b a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (a b : α) : Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    let P : Quot r → Prop := Quot.lift (fun x => r a x)
      (fun x y hxy => propext ⟨fun hax => htrans a x y hax hxy,
        fun hay => htrans a y x hay (hsym x y hxy)⟩)
    have hPa : P (Quot.mk r a) := hrefl a
    rw [h] at hPa
    exact hPa
  · exact Quot.sound

private lemma isCoboundary_refl {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f : Cochain G M i) : IsCoboundary R i (cochainSub R f f) := by
  cases i with
  | zero => intro g; exact R.add_neg (f g)
  | succ k =>
      refine ⟨fun _ => R.zero, fun g => ?_⟩
      rw [coboundary_zero]
      exact (R.add_neg (f g)).symm

private lemma isCoboundary_symm {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f₁ f₂ : Cochain G M i) (h : IsCoboundary R i (cochainSub R f₁ f₂)) :
    IsCoboundary R i (cochainSub R f₂ f₁) := by
  cases i with
  | zero =>
      intro g
      have h1 := gr_sub_eq_zero R (f₁ g) (f₂ g) (h g)
      unfold cochainSub
      rw [h1]
      exact R.add_neg (f₂ g)
  | succ k =>
      rcases h with ⟨u, hu⟩
      refine ⟨cochainNeg R u, fun g => ?_⟩
      rw [coboundary_neg, hu g]
      unfold cochainSub
      rw [gr_neg_add_distrib, gr_neg_neg, R.add_comm]

private lemma isCoboundary_trans {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f₁ f₂ f₃ : Cochain G M i)
    (h12 : IsCoboundary R i (cochainSub R f₁ f₂))
    (h23 : IsCoboundary R i (cochainSub R f₂ f₃)) :
    IsCoboundary R i (cochainSub R f₁ f₃) := by
  cases i with
  | zero =>
      intro g
      have e1 := gr_sub_eq_zero R (f₁ g) (f₂ g) (h12 g)
      have e2 := gr_sub_eq_zero R (f₂ g) (f₃ g) (h23 g)
      unfold cochainSub
      rw [e1, e2]; exact R.add_neg (f₃ g)
  | succ k =>
      rcases h12 with ⟨u, hu⟩
      rcases h23 with ⟨v, hv⟩
      refine ⟨cochainAdd R u v, fun g => ?_⟩
      rw [coboundary_add, hu g, hv g]
      unfold cochainSub
      rw [R.add_assoc, ← R.add_assoc (R.neg (f₂ g)), gr_neg_add, R.zero_add]

/-! ### Linear independence extraction and `IsAlgCochain` closure -/

private lemma finSum_prune_span {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (d : Nat) :
    ∀ (e : Fin d → M),
      ∃ (r : Nat) (b : Fin r → M),
        (∀ c : Fin r → K, finSum R.zero R.add (fun j => R.smul (c j) (b j)) = R.zero →
          ∀ j, c j = F.zero) ∧
        (∀ i : Fin d, ∃ c : Fin r → K, e i = finSum R.zero R.add (fun j => R.smul (c j) (b j))) ∧
        (∀ j : Fin r, ∃ i : Fin d, b j = e i) := by
  induction d with
  | zero =>
      intro e
      exact ⟨0, Fin.elim0, fun _ _ j => Fin.elim0 j, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | succ k ih =>
      intro e
      rcases ih (fun i : Fin k => e ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with ⟨r, b, hind, hspan, hsub⟩
      let v := e ⟨k, Nat.lt_succ_self k⟩
      by_cases hv : ∃ c : Fin r → K, v = finSum R.zero R.add (fun j => R.smul (c j) (b j))
      · refine ⟨r, b, hind, fun i => ?_, fun j => ?_⟩
        · by_cases hi : i.1 < k
          · exact hspan ⟨i.1, hi⟩
          · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
            subst heq
            exact hv
        · rcases hsub j with ⟨i, hi⟩
          exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
      · refine ⟨r + 1,
          fun j => if hj : j.1 < r then b ⟨j.1, hj⟩ else v,
          fun c hc => ?_,
          fun i => ?_,
          fun j => ?_⟩
        · have hlast0 : c ⟨r, Nat.lt_succ_self r⟩ = F.zero := by
            apply Classical.byContradiction
            intro hne
            apply hv
            let invc := F.inv (c ⟨r, Nat.lt_succ_self r⟩)
            have hinv : F.mul invc (c ⟨r, Nat.lt_succ_self r⟩) = F.one := by
              rw [F.mul_comm]; exact F.mul_inv _ hne
            refine ⟨fun j => F.neg (F.mul invc (c ⟨j.1, Nat.lt_succ_of_lt j.2⟩)), ?_⟩
            change R.add (finSum R.zero R.add (fun j : Fin r =>
              R.smul (c ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
                (if hj : j.1 < r then b ⟨j.1, hj⟩ else v)))
              (R.smul (c ⟨r, Nat.lt_succ_self r⟩)
                (if hr : r < r then b ⟨r, hr⟩ else v)) = R.zero at hc
            have hnr : ¬ (r < r) := Nat.lt_irrefl r
            simp only [hnr, dite_false] at hc
            have hsmul := congrArg (R.smul invc) hc
            rw [gr_smul_zero, R.smul_add, ← R.mul_smul, hinv, R.one_smul] at hsmul
            have hneg := gr_neg_eq R _ v hsmul
            rw [hneg, finSum_hom R.zero R.add R.zero R.add (R.smul invc) (gr_smul_zero R invc)
              (R.smul_add invc), finSum_gr_neg R]
            apply finSum_congr
            intro j
            simp only [j.2, dite_true, ← R.mul_smul, gr_neg_smul]
          have hrest : finSum R.zero R.add (fun j : Fin r =>
              R.smul (c ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (b j)) = R.zero := by
            change R.add (finSum R.zero R.add (fun j : Fin r =>
              R.smul (c ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
                (if hj : j.1 < r then b ⟨j.1, hj⟩ else v)))
              (R.smul (c ⟨r, Nat.lt_succ_self r⟩)
                (if hr : r < r then b ⟨r, hr⟩ else v)) = R.zero at hc
            rw [hlast0, gr_zero_smul, gr_add_zero] at hc
            have hcongr : finSum R.zero R.add (fun j : Fin r => R.smul (c ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (b j)) =
                finSum R.zero R.add (fun j : Fin r => R.smul (c ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
                  (if hj : j.1 < r then b ⟨j.1, hj⟩ else v)) :=
              finSum_congr R.zero R.add _ _ (fun j => by simp [j.2])
            exact hcongr.trans hc
          intro j
          by_cases hj : j.1 < r
          · exact hind (fun l => c ⟨l.1, Nat.lt_succ_of_lt l.2⟩) hrest ⟨j.1, hj⟩
          · have heq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (show j.1 = r by omega)
            subst heq
            exact hlast0
        · by_cases hi : i.1 < k
          · rcases hspan ⟨i.1, hi⟩ with ⟨c, hc⟩
            refine ⟨fun j => if hj : j.1 < r then c ⟨j.1, hj⟩ else F.zero, ?_⟩
            change e i = R.add (finSum R.zero R.add (fun j : Fin r => _)) _
            have hnr : ¬ (r < r) := Nat.lt_irrefl r
            simp only [hnr, dite_false, gr_zero_smul, gr_add_zero]
            rw [hc]
            apply finSum_congr
            intro j
            simp [j.2]
          · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
            subst heq
            refine ⟨fun j => if j.1 < r then F.zero else F.one, ?_⟩
            change v = R.add (finSum R.zero R.add (fun j : Fin r => _)) _
            have hnr : ¬ (r < r) := Nat.lt_irrefl r
            simp only [hnr, ite_false, dite_false, R.one_smul]
            have hz : finSum R.zero R.add (fun j : Fin r =>
                R.smul (if j.1 < r then F.zero else F.one)
                  (if hj : j.1 < r then b ⟨j.1, hj⟩ else v)) = R.zero := by
              apply finSum_gr_zero R
              intro j
              simp [j.2, gr_zero_smul]
            rw [hz, R.zero_add]
        · dsimp only
          split
          · next hj =>
              rcases hsub ⟨j.1, hj⟩ with ⟨i, hi⟩
              exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
          · exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩

private lemma locallyFinite_basis {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (hLF : IsLocallyFinite R) (m : M) :
    ∃ (r : Nat) (b : Fin r → M) (mat : G.car → Fin r → Fin r → K) (c0 : Fin r → K),
      (m = finSum R.zero R.add (fun j => R.smul (c0 j) (b j))) ∧
      (∀ g j, R.act g (b j) = finSum R.zero R.add (fun l => R.smul (mat g j l) (b l))) ∧
      (∀ j l, IsRepFun F G (fun g => mat g j l)) := by
  rcases hLF m with ⟨d, e, ⟨cm, hcm⟩, hinv⟩
  rcases finSum_prune_span R d e with ⟨r, b, hind, hspan, hsub⟩
  have hlin : ∀ (c : Fin d → K),
      ∃ c' : Fin r → K, finSum R.zero R.add (fun i => R.smul (c i) (e i)) =
        finSum R.zero R.add (fun j => R.smul (c' j) (b j)) := by
    intro c
    let ci : Fin d → Fin r → K := fun i => Classical.choose (hspan i)
    have hci : ∀ i : Fin d, e i = finSum R.zero R.add (fun j => R.smul (ci i j) (b j)) :=
      fun i => Classical.choose_spec (hspan i)
    refine ⟨fun j => finSum F.zero F.add (fun i => F.mul (c i) (ci i j)), ?_⟩
    have h1 : finSum R.zero R.add (fun i => R.smul (c i) (e i)) =
        finSum R.zero R.add (fun i => finSum R.zero R.add (fun j => R.smul (F.mul (c i) (ci i j)) (b j))) := by
      apply finSum_congr
      intro i
      rw [hci i, finSum_hom R.zero R.add R.zero R.add (R.smul (c i)) (gr_smul_zero R (c i)) (R.smul_add (c i))]
      apply finSum_congr
      intro j
      rw [R.mul_smul]
    rw [h1, finSum_gr_swap R]
    apply finSum_congr
    intro j
    symm
    exact finSum_hom F.zero F.add R.zero R.add (fun s => R.smul s (b j))
      (gr_zero_smul R (b j)) (fun s t => R.add_smul s t (b j)) _
  rcases hlin cm with ⟨c0, hc0⟩
  have hact : ∀ (g : G.car) (j : Fin r),
      ∃ c' : Fin r → K, R.act g (b j) = finSum R.zero R.add (fun l => R.smul (c' l) (b l)) := by
    intro g j
    rcases hsub j with ⟨i, hi⟩
    rw [hi]
    rcases hinv g i with ⟨c, hc⟩
    rw [hc]
    exact hlin c
  let mat : G.car → Fin r → Fin r → K := fun g j => Classical.choose (hact g j)
  have hmat : ∀ g j, R.act g (b j) = finSum R.zero R.add (fun l => R.smul (mat g j l) (b l)) :=
    fun g j => Classical.choose_spec (hact g j)
  refine ⟨r, b, mat, c0, hcm.trans hc0, hmat, fun j l => ?_⟩
  -- Matrix multiplication law: mat (x * g) j l = ∑_k mat g j k * mat x k l
  have hmul : ∀ g x : G.car,
      mat (G.mul x g) j l = finSum F.zero F.add (fun k => F.mul (mat g j k) (mat x k l)) := by
    intro g x
    have h1 : R.act (G.mul x g) (b j) =
        finSum R.zero R.add (fun l' => R.smul (finSum F.zero F.add (fun k => F.mul (mat g j k) (mat x k l'))) (b l')) := by
      rw [R.act_mul, hmat g j, finSum_hom R.zero R.add R.zero R.add (R.act x) (gr_act_zero R x) (R.act_add x)]
      have h2 : finSum R.zero R.add (fun k => R.act x (R.smul (mat g j k) (b k))) =
          finSum R.zero R.add (fun k => finSum R.zero R.add (fun l' => R.smul (F.mul (mat g j k) (mat x k l')) (b l'))) := by
        apply finSum_congr
        intro k
        rw [R.act_smul, hmat x k, finSum_hom R.zero R.add R.zero R.add (R.smul (mat g j k))
          (gr_smul_zero R _) (R.smul_add _)]
        apply finSum_congr
        intro l'
        rw [R.mul_smul]
      rw [h2, finSum_gr_swap R]
      apply finSum_congr
      intro l'
      symm
      exact finSum_hom F.zero F.add R.zero R.add (fun s => R.smul s (b l'))
        (gr_zero_smul R (b l')) (fun s t => R.add_smul s t (b l')) _
    rw [hmat (G.mul x g) j] at h1
    have hdiff : finSum R.zero R.add (fun l' =>
        R.smul (F.add (mat (G.mul x g) j l')
          (F.neg (finSum F.zero F.add (fun k => F.mul (mat g j k) (mat x k l'))))) (b l')) = R.zero := by
      have hsub2 : finSum R.zero R.add (fun l' =>
          R.add (R.smul (mat (G.mul x g) j l') (b l'))
                (R.neg (R.smul (finSum F.zero F.add (fun k => F.mul (mat g j k) (mat x k l'))) (b l')))) = R.zero := by
        rw [finSum_gr_add R, ← finSum_gr_neg R, h1, R.add_neg]
      exact (finSum_congr R.zero R.add _ _ (fun l' => by rw [R.add_smul, gr_neg_smul])).trans hsub2
    have hl0 := hind _ hdiff l
    have hres := congrArg (fun z => F.add z (finSum F.zero F.add (fun k => F.mul (mat g j k) (mat x k l)))) hl0
    rw [F.zero_add, F.add_assoc, kf_neg_add, kf_add_zero] at hres
    exact hres
  exact ⟨r, fun k x => mat x k l, fun g k => mat g j k, hmul⟩

private lemma isAlgCochain_zero {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) : IsAlgCochain R i (fun _ => R.zero) :=
  ⟨0, Fin.elim0, Fin.elim0, fun a => Fin.elim0 a, fun _ => rfl⟩

private lemma isAlgCochain_deg0 {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (f : Cochain G M 0) : IsAlgCochain R 0 f := by
  refine ⟨1, fun _ => f Fin.elim0, fun _ r => Fin.elim0 r, fun _ r => Fin.elim0 r, fun g => ?_⟩
  have hg : g = Fin.elim0 := funext (fun r => Fin.elim0 r)
  subst hg
  simp only [finSum, finProd, R.one_smul, R.zero_add]

private lemma isAlgCochain_add {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} {f₁ f₂ : Cochain G M i}
    (h₁ : IsAlgCochain R i f₁) (h₂ : IsAlgCochain R i f₂) :
    IsAlgCochain R i (cochainAdd R f₁ f₂) := by
  rcases h₁ with ⟨m₁, v₁, h1, hrep1, hf1⟩
  rcases h₂ with ⟨m₂, v₂, h2, hrep2, hf2⟩
  refine ⟨m₁ + m₂,
    fun a => if ha : a.1 < m₁ then v₁ ⟨a.1, ha⟩ else v₂ ⟨a.1 - m₁, by omega⟩,
    fun a r => if ha : a.1 < m₁ then h1 ⟨a.1, ha⟩ r else h2 ⟨a.1 - m₁, by omega⟩ r,
    fun a r => by dsimp only; split; exact hrep1 _ _; exact hrep2 _ _,
    fun g => ?_⟩
  unfold cochainAdd
  rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hf1 g, hf2 g]
  congr 1
  · apply finSum_congr
    intro a
    simp [a.2]
  · apply finSum_congr
    intro b
    have hnot : ¬ (m₁ + b.1 < m₁) := by omega
    have hsub : m₁ + b.1 - m₁ = b.1 := Nat.add_sub_cancel_left m₁ b.1
    simp only [hnot, dite_false]
    congr 1
    · apply finProd_congr; intro r; congr 2; exact Fin.ext hsub.symm
    · congr 1; exact Fin.ext hsub.symm

private lemma isAlgCochain_neg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} {f : Cochain G M i} (h : IsAlgCochain R i f) :
    IsAlgCochain R i (cochainNeg R f) := by
  rcases h with ⟨m, v, h1, hrep, hf⟩
  refine ⟨m, fun a => R.neg (v a), h1, hrep, fun g => ?_⟩
  unfold cochainNeg
  rw [hf g, finSum_gr_neg R]
  apply finSum_congr
  intro a
  exact (gr_smul_neg R _ _).symm

private lemma isAlgCochain_sub {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} {f₁ f₂ : Cochain G M i}
    (h₁ : IsAlgCochain R i f₁) (h₂ : IsAlgCochain R i f₂) :
    IsAlgCochain R i (cochainSub R f₁ f₂) :=
  isAlgCochain_add R h₁ (isAlgCochain_neg R h₂)

private lemma isAlgCochain_finSum {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i n : Nat} (fs : Fin n → Cochain G M i) (hfs : ∀ k, IsAlgCochain R i (fs k)) :
    IsAlgCochain R i (fun g => finSum R.zero R.add (fun k => fs k g)) := by
  induction n with
  | zero => exact isAlgCochain_zero R i
  | succ k ih =>
      have h1 := ih (fun j => fs ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun j => hfs _)
      exact isAlgCochain_add R h1 (hfs ⟨k, Nat.lt_succ_self k⟩)

private lemma isAlgCochain_signNeg {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} (a : Nat) {f : Cochain G M i} (h : IsAlgCochain R i f) :
    IsAlgCochain R i (fun g => signNeg R.neg a (f g)) := by
  unfold signNeg
  split
  · exact h
  · exact isAlgCochain_neg R h

private lemma isAlgCochain_single {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} (v : M) (h : Fin i → G.car → K) (hrep : ∀ r, IsRepFun F G (h r)) :
    IsAlgCochain R i (fun g => R.smul (finProd F.one F.mul (fun r => h r (g r))) v) := by
  refine ⟨1, fun _ => v, fun _ => h, fun _ => hrep, fun g => ?_⟩
  simp only [finSum, R.zero_add]

private lemma isAlgCochain_map {K : Type} {F : KField K} {G : Grp} {M N : Type}
    (RM : GRep F G M) (RN : GRep F G N) (φ : M → N)
    (hzero : φ RM.zero = RN.zero)
    (hadd : ∀ x y, φ (RM.add x y) = RN.add (φ x) (φ y))
    (hsmul : ∀ c x, φ (RM.smul c x) = RN.smul c (φ x))
    {i : Nat} {f : Cochain G M i} (hf : IsAlgCochain RM i f) :
    IsAlgCochain RN i (fun g => φ (f g)) := by
  rcases hf with ⟨m, v, h, hrep, hfg⟩
  refine ⟨m, fun a => φ (v a), h, hrep, fun g => ?_⟩
  dsimp only
  rw [hfg g, finSum_hom RM.zero RM.add RN.zero RN.add φ hzero hadd]
  apply finSum_congr
  intro a
  exact hsmul _ _

private lemma finProd_cons_first {α : Type} (one : α) (mul : α → α → α)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h1l : ∀ a, mul one a = a) (h1r : ∀ a, mul a one = a)
    {n : Nat} (f : Fin (n + 1) → α) :
    finProd one mul f =
      mul (f ⟨0, Nat.zero_lt_succ n⟩)
          (finProd one mul (fun i : Fin n => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
  induction n with
  | zero => simp only [finProd, h1l, h1r]
  | succ k ih =>
      change mul (finProd one mul (fun i : Fin (k + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), hassoc]
      rfl

private lemma finProd_split_at {K : Type} (F : KField K) {n : Nat} (j : Fin n)
    (f : Fin n → K) :
    finProd F.one F.mul f =
      F.mul (f j) (finProd F.one F.mul (fun k : Fin (n - 1) =>
        f (if k.1 < j.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩))) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
      have h1 : ∀ (m : Nat) (j : Fin (m + 1)) (f : Fin (m + 1) → K),
          finProd F.one F.mul f =
            F.mul (f j) (finProd F.one F.mul (fun k : Fin m =>
              f (if k.1 < j.1 then ⟨k.1, Nat.lt_succ_of_lt k.2⟩
                 else ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))) := by
        intro m
        induction m with
        | zero =>
            intro j f
            have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
            subst hj
            simp [finProd, F.one_mul, kf_mul_one]
        | succ m' ih =>
            intro j f
            by_cases hlast : j.1 = m' + 1
            · have hj : j = ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ := Fin.ext hlast
              subst hj
              change F.mul (finProd F.one F.mul (fun i : Fin (m' + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                (f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) = _
              rw [F.mul_comm]
              congr 1
              apply finProd_congr
              intro k
              simp [k.2]
            · have hlt : j.1 < m' + 1 := by omega
              change F.mul (finProd F.one F.mul (fun i : Fin (m' + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                (f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) =
                F.mul (f j) (F.mul (finProd F.one F.mul (fun k : Fin m' =>
                  f (if k.1 < j.1 then ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt k.2)⟩
                     else ⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩)))
                  (f (if m' < j.1 then ⟨m', Nat.lt_succ_of_lt (Nat.lt_succ_self m')⟩
                      else ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩)))
              rw [ih ⟨j.1, hlt⟩ (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), F.mul_assoc]
              congr 1; congr 1
              · apply finProd_congr; intro k; by_cases hk : k.1 < j.1 <;> simp [hk]
              · have hnot : ¬ (m' < j.1) := by omega
                simp [hnot]
      exact h1 m j f

private lemma isAlgCochain_coboundary {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (hLF : IsLocallyFinite R) (i : Nat)
    {f : Cochain G M i} (hf : IsAlgCochain R i f) :
    IsAlgCochain R (i + 1) (coboundary R i f) := by
  rcases hf with ⟨m, v, h, hrep, hfg⟩
  have hcb : coboundary R i f =
      fun g => finSum R.zero R.add (fun a : Fin m =>
        coboundary R i (fun x => R.smul (finProd F.one F.mul (fun r => h a r (x r))) (v a)) g) := by
    funext g
    have hfn : f = fun x => finSum R.zero R.add (fun a : Fin m =>
        R.smul (finProd F.one F.mul (fun r => h a r (x r))) (v a)) := funext hfg
    rw [hfn]
    -- linearity of coboundary over finSum
    have hlin : ∀ (n : Nat) (fs : Fin n → Cochain G M i),
        coboundary R i (fun x => finSum R.zero R.add (fun a => fs a x)) g =
          finSum R.zero R.add (fun a => coboundary R i (fs a) g) := by
      intro n
      induction n with
      | zero => intro _; exact coboundary_zero R i g
      | succ k ih =>
          intro fs
          have hadd := coboundary_add R i
            (fun x => finSum R.zero R.add (fun a : Fin k => fs ⟨a.1, Nat.lt_succ_of_lt a.2⟩ x))
            (fs ⟨k, Nat.lt_succ_self k⟩) g
          exact hadd.trans (by rw [ih]; rfl)
    exact hlin m _
  rw [hcb]
  apply isAlgCochain_finSum R
  intro a
  -- Now prove coboundary of a single term `g ↦ (∏_r h a r (g r)) • v a` is algebraic
  unfold coboundary
  apply isAlgCochain_add R
  · apply isAlgCochain_add R
    · -- First term: `g 0 · ((∏_r h a r (g (r+1))) • v a)`
      rcases locallyFinite_basis R hLF (v a) with ⟨r, b, mat, c0, hv, hact, hmat_rep⟩
      have hterm : (fun g : Fin (i + 1) → G.car =>
          R.act (g ⟨0, Nat.zero_lt_succ i⟩)
            (R.smul (finProd F.one F.mul (fun s : Fin i => h a s (dropFirst g s))) (v a))) =
          (fun g => finSum R.zero R.add (fun j : Fin r =>
            finSum R.zero R.add (fun l : Fin r =>
              R.smul (finProd F.one F.mul (fun t : Fin (i + 1) =>
                if ht : t.1 = 0 then F.mul (c0 j) (mat (g t) j l)
                else h a ⟨t.1 - 1, by omega⟩ (g t))) (b l)))) := by
        funext g
        rw [R.act_smul, hv, finSum_hom R.zero R.add R.zero R.add (R.act (g ⟨0, Nat.zero_lt_succ i⟩))
          (gr_act_zero R _) (R.act_add _),
          finSum_hom R.zero R.add R.zero R.add (R.smul _) (gr_smul_zero R _) (R.smul_add _)]
        apply finSum_congr
        intro j
        rw [R.act_smul, hact (g ⟨0, Nat.zero_lt_succ i⟩) j,
          finSum_hom R.zero R.add R.zero R.add (R.smul (c0 j)) (gr_smul_zero R _) (R.smul_add _),
          finSum_hom R.zero R.add R.zero R.add (R.smul _) (gr_smul_zero R _) (R.smul_add _)]
        apply finSum_congr
        intro l
        rw [← R.mul_smul, ← R.mul_smul]
        congr 1
        rw [finProd_cons_first F.one F.mul F.mul_assoc F.one_mul (kf_mul_one F)]
        dsimp only
        rw [F.mul_assoc, F.mul_comm]
        congr 1
      rw [hterm]
      apply isAlgCochain_finSum R
      intro j
      apply isAlgCochain_finSum R
      intro l
      apply isAlgCochain_single R (b l) (fun t x =>
        if ht : t.1 = 0 then F.mul (c0 j) (mat x j l) else h a ⟨t.1 - 1, by omega⟩ x)
      intro t
      split
      · exact isRepFun_smul F G (c0 j) (hmat_rep j l)
      · exact hrep a _
    · -- Middle terms: `∑_{j : Fin i} (-1)^{j+1} (∏_s h a s (mulFace j g s)) • v a`
      apply isAlgCochain_finSum R
      intro j
      apply isAlgCochain_signNeg R (j.1 + 1)
      rcases isRepFun_comul F G (hrep a j) with ⟨d, A, B, hA, hB, hcomul⟩
      have hterm : (fun g : Fin (i + 1) → G.car =>
          R.smul (finProd F.one F.mul (fun s : Fin i => h a s (mulFace j g s))) (v a)) =
          (fun g => finSum R.zero R.add (fun t : Fin d =>
            R.smul (finProd F.one F.mul (fun u : Fin (i + 1) =>
              if hu1 : u.1 < j.1 then h a ⟨u.1, by omega⟩ (g u)
              else if hu2 : u.1 = j.1 then A t (g u)
              else if hu3 : u.1 = j.1 + 1 then B t (g u)
              else h a ⟨u.1 - 1, by omega⟩ (g u))) (v a))) := by
        funext g
        rw [finProd_split_at F j]
        have hmj : mulFace j g j = G.mul (g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
          unfold mulFace; simp
        rw [hmj, hcomul]
        rw [finSum_hom F.zero F.add F.zero F.add (fun z => F.mul z _)
          (kf_zero_mul F _) (fun x y => kf_right_distrib F x y _)]
        rw [finSum_hom F.zero F.add R.zero R.add (fun z => R.smul z (v a))
          (gr_zero_smul R (v a)) (fun x y => R.add_smul x y (v a))]
        apply finSum_congr
        intro t
        congr 1
        -- Compare the two finProds of length `i + 1`
        let f_u : Fin (i + 1) → K := fun u =>
          if hu1 : u.1 < j.1 then h a ⟨u.1, by omega⟩ (g u)
          else if hu2 : u.1 = j.1 then A t (g u)
          else if hu3 : u.1 = j.1 + 1 then B t (g u)
          else h a ⟨u.1 - 1, by omega⟩ (g u)
        symm
        rw [finProd_split_at F ⟨j.1, Nat.lt_succ_of_lt j.2⟩ f_u]
        have hf1 : f_u ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = A t (g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
          dsimp [f_u]; simp
        rw [hf1]
        let f_u2 : Fin i → K := fun k =>
          f_u (if k.1 < j.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩)
        change F.mul (A t (g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) (finProd F.one F.mul f_u2) = _
        rw [finProd_split_at F j f_u2]
        have hf2 : f_u2 j = B t (g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
          dsimp [f_u2, f_u]
          have h1 : ¬ (j.1 < j.1) := Nat.lt_irrefl _
          have h2 : ¬ (j.1 + 1 < j.1) := by omega
          simp [h1, h2]
        rw [hf2, ← F.mul_assoc]
        congr 1
        apply finProd_congr
        intro k
        dsimp [f_u2, f_u, mulFace]
        by_cases hk : k.1 < j.1
        · simp [hk]
        · have h1 : ¬ (k.1 + 1 < j.1) := by omega
          have h2 : ¬ (k.1 + 1 = j.1) := by omega
          have h3 : ¬ (k.1 + 1 + 1 < j.1) := by omega
          have h4 : ¬ (k.1 + 1 + 1 = j.1) := by omega
          have h5 : ¬ (k.1 + 1 + 1 = j.1 + 1) := by omega
          simp only [hk, ite_false, h1, h2, h3, h4, h5, dite_false, Nat.add_sub_cancel]
      rw [hterm]
      apply isAlgCochain_finSum R
      intro t
      apply isAlgCochain_single R (v a) (fun u x =>
        if hu1 : u.1 < j.1 then h a ⟨u.1, by omega⟩ x
        else if hu2 : u.1 = j.1 then A t x
        else if hu3 : u.1 = j.1 + 1 then B t x
        else h a ⟨u.1 - 1, by omega⟩ x)
      intro u
      split
      · exact hrep a _
      · split
        · exact hA t
        · split
          · exact hB t
          · exact hrep a _
  · -- Last term: `(-1)^{i+1} (∏_s h a s (dropLast g s)) • v a`
    apply isAlgCochain_signNeg R (i + 1)
    have hterm : (fun g : Fin (i + 1) → G.car =>
        R.smul (finProd F.one F.mul (fun s : Fin i => h a s (dropLast g s))) (v a)) =
        (fun g => R.smul (finProd F.one F.mul (fun u : Fin (i + 1) =>
          if hu : u.1 < i then h a ⟨u.1, hu⟩ (g u) else F.one)) (v a)) := by
      funext g
      congr 1
      change _ = F.mul (finProd F.one F.mul (fun s : Fin i =>
        if hs : s.1 < i then h a ⟨s.1, hs⟩ (g ⟨s.1, Nat.lt_succ_of_lt s.2⟩) else F.one))
        (if hi : i < i then h a ⟨i, hi⟩ (g ⟨i, Nat.lt_succ_self i⟩) else F.one)
      have hni : ¬ (i < i) := Nat.lt_irrefl i
      simp only [hni, dite_false, kf_mul_one]
      apply finProd_congr
      intro s
      simp [s.2, dropLast]
    rw [hterm]
    apply isAlgCochain_single R (v a) (fun u x =>
      if hu : u.1 < i then h a ⟨u.1, hu⟩ x else F.one)
    intro u
    split
    · exact hrep a _
    · exact isRepFun_const F G F.one

private lemma isAlgCoboundary_refl {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f : Cochain G M i) : IsAlgCoboundary R i (cochainSub R f f) := by
  cases i with
  | zero => intro g; exact R.add_neg (f g)
  | succ k =>
      refine ⟨fun _ => R.zero, isAlgCochain_zero R k, fun g => ?_⟩
      rw [coboundary_zero]
      exact (R.add_neg (f g)).symm

private lemma isAlgCoboundary_symm {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f₁ f₂ : Cochain G M i) (h : IsAlgCoboundary R i (cochainSub R f₁ f₂)) :
    IsAlgCoboundary R i (cochainSub R f₂ f₁) := by
  cases i with
  | zero =>
      intro g
      have h1 := gr_sub_eq_zero R (f₁ g) (f₂ g) (h g)
      unfold cochainSub
      rw [h1]; exact R.add_neg (f₂ g)
  | succ k =>
      rcases h with ⟨u, hu_alg, hu⟩
      refine ⟨cochainNeg R u, isAlgCochain_neg R hu_alg, fun g => ?_⟩
      rw [coboundary_neg, hu g]
      unfold cochainSub
      rw [gr_neg_add_distrib, gr_neg_neg, R.add_comm]

private lemma isAlgCoboundary_trans {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f₁ f₂ f₃ : Cochain G M i)
    (h12 : IsAlgCoboundary R i (cochainSub R f₁ f₂))
    (h23 : IsAlgCoboundary R i (cochainSub R f₂ f₃)) :
    IsAlgCoboundary R i (cochainSub R f₁ f₃) := by
  cases i with
  | zero =>
      intro g
      have e1 := gr_sub_eq_zero R (f₁ g) (f₂ g) (h12 g)
      have e2 := gr_sub_eq_zero R (f₂ g) (f₃ g) (h23 g)
      unfold cochainSub
      rw [e1, e2]; exact R.add_neg (f₃ g)
  | succ k =>
      rcases h12 with ⟨u, hu_alg, hu⟩
      rcases h23 with ⟨v, hv_alg, hv⟩
      refine ⟨cochainAdd R u v, isAlgCochain_add R hu_alg hv_alg, fun g => ?_⟩
      rw [coboundary_add, hu g, hv g]
      unfold cochainSub
      rw [R.add_assoc, ← R.add_assoc (R.neg (f₂ g)), gr_neg_add, R.zero_add]

private lemma compMap_bijective_deg0 {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) : IsBijective (compMap R 0) := by
  constructor
  · intro a b hab
    induction a using Quot.ind with
    | _ a =>
      induction b using Quot.ind with
      | _ b =>
          have h1 := (quot_mk_eq_iff
            (fun x : Cocycle R 0 => isCoboundary_refl R 0 x.1)
            (fun x y h => isCoboundary_symm R 0 x.1 y.1 h)
            (fun x y z h1 h2 => isCoboundary_trans R 0 x.1 y.1 z.1 h1 h2)
            ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩).mp hab
          exact Quot.sound h1
  · intro y
    induction y using Quot.ind with
    | _ f =>
        refine ⟨Quot.mk _ ⟨f.1, isAlgCochain_deg0 R f.1, f.2⟩, rfl⟩


/-! ### Section 2B: `I_G(L)`, `Q_G(L)`, Algebraic Contracting Homotopy, and Dimension Shifting -/

private lemma isRepFun_invSpan {K : Type} (F : KField K) (G : Grp) {h : G.car → K}
    (H : IsRepFun F G h) :
    ∃ (r : Nat) (A : Fin r → G.car → K),
      (∀ k, IsRepFun F G (A k)) ∧
      (∃ c : Fin r → K, ∀ x, h x = finSum F.zero F.add (fun k => F.mul (c k) (A k x))) ∧
      (∀ (g : G.car) (k : Fin r),
        ∃ c : Fin r → K, ∀ x, A k (G.mul x g) = finSum F.zero F.add (fun l => F.mul (c l) (A l x))) := by
  let P : (G.car → K) → Prop := fun u =>
    ∃ (n : Nat) (y : Fin n → G.car) (α : Fin n → K),
      ∀ x, u x = finSum F.zero F.add (fun i => F.mul (α i) (h (G.mul x (y i))))
  have hP_add : ∀ a b, P a → P b → P (fun x => F.add (a x) (b x)) := by
    intro a b ⟨n₁, y₁, α₁, ha⟩ ⟨n₂, y₂, α₂, hb⟩
    refine ⟨n₁ + n₂,
      fun i => if hi : i.1 < n₁ then y₁ ⟨i.1, hi⟩ else y₂ ⟨i.1 - n₁, by omega⟩,
      fun i => if hi : i.1 < n₁ then α₁ ⟨i.1, hi⟩ else α₂ ⟨i.1 - n₁, by omega⟩,
      fun x => ?_⟩
    dsimp only
    rw [finSum_append_ab F.zero F.add F.add_assoc (kf_add_zero F), ha x, hb x]
    congr 1
    · apply finSum_congr; intro i; simp [i.2]
    · apply finSum_congr; intro j
      have hnot : ¬ (n₁ + j.1 < n₁) := by omega
      have hsub : n₁ + j.1 - n₁ = j.1 := Nat.add_sub_cancel_left n₁ j.1
      simp only [hnot, dite_false]
      congr 1
      · congr 1; exact Fin.ext hsub.symm
      · congr 2; congr 1; exact Fin.ext hsub.symm
  have hP_smul : ∀ c a, P a → P (fun x => F.mul c (a x)) := by
    intro c a ⟨n, y, α, ha⟩
    refine ⟨n, y, fun i => F.mul c (α i), fun x => ?_⟩
    dsimp only
    rw [ha x, finSum_hom F.zero F.add F.zero F.add (F.mul c) (kf_mul_zero F c) (F.left_distrib c)]
    apply finSum_congr; intro i; rw [F.mul_assoc]
  have hP_rep : ∀ u, P u → IsRepFun F G u := by
    have haux : ∀ (n : Nat) (y : Fin n → G.car) (α : Fin n → K),
        IsRepFun F G (fun x => finSum F.zero F.add (fun i : Fin n => F.mul (α i) (h (G.mul x (y i))))) := by
      intro n
      induction n with
      | zero => intro _ _; exact isRepFun_const F G F.zero
      | succ k ih =>
          intro y α
          have h1 := ih (fun i => y ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => α ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          have h2 := isRepFun_smul F G (α ⟨k, Nat.lt_succ_self k⟩) (isRepFun_rightTranslate F G H (y ⟨k, Nat.lt_succ_self k⟩))
          exact isRepFun_add F G h1 h2
    intro u ⟨n, y, α, hu⟩
    have hfn : u = fun x => finSum F.zero F.add (fun i : Fin n => F.mul (α i) (h (G.mul x (y i)))) :=
      funext hu
    rw [hfn]
    exact haux n y α
  rcases H with ⟨d, u, c, hu⟩
  rcases bilinear_rank_decomp F P (fun _ => True) hP_add hP_smul
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
    d (fun x y => h (G.mul x y)) u c (fun x y => hu y x)
    (fun y => ⟨1, fun _ => y, fun _ => F.one, fun x => by simp [finSum, F.zero_add, F.one_mul]⟩)
    (fun _ => trivial) with ⟨r, A, B, hPA, _, hdecomp⟩
  refine ⟨r, A, fun k => hP_rep (A k) (hPA k),
    ⟨fun k => B k G.one, fun x => ?_⟩,
    fun g k => ?_⟩
  · have h1 := hdecomp x G.one
    rw [G.mul_one] at h1
    rw [h1]
    apply finSum_congr; intro k; rw [F.mul_comm]
  · rcases hPA k with ⟨n, y, α, hAk⟩
    refine ⟨fun l => finSum F.zero F.add (fun i => F.mul (α i) (B l (G.mul g (y i)))), fun x => ?_⟩
    rw [hAk (G.mul x g)]
    have h1 : finSum F.zero F.add (fun i : Fin n => F.mul (α i) (h (G.mul (G.mul x g) (y i)))) =
        finSum F.zero F.add (fun i : Fin n => finSum F.zero F.add (fun l : Fin r =>
          F.mul (F.mul (α i) (B l (G.mul g (y i)))) (A l x))) := by
      apply finSum_congr; intro i
      rw [G.mul_assoc, hdecomp x (G.mul g (y i)),
        finSum_hom F.zero F.add F.zero F.add (F.mul (α i)) (kf_mul_zero F _) (F.left_distrib _)]
      apply finSum_congr; intro l
      rw [F.mul_comm (A l x), ← F.mul_assoc]
    rw [h1, finSum_swap_ab F.zero F.add F.add_assoc F.add_comm F.zero_add]
    apply finSum_congr; intro l
    symm
    exact finSum_hom F.zero F.add F.zero F.add (fun z => F.mul z (A l x))
      (kf_zero_mul F _) (fun a b => kf_right_distrib F a b _) _

private def IG {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L) : Type :=
  { φ : G.car → L // ∃ (m : Nat) (v : Fin m → L) (h : Fin m → G.car → K),
      (∀ j, IsRepFun F G (h j)) ∧
      ∀ x, φ x = finSum R.zero R.add (fun j => R.smul (h j x) (v j)) }

private lemma igExt {K : Type} {F : KField K} {G : Grp} {L : Type} {R : GRep F G L}
    {φ ψ : IG R} (h : ∀ x, φ.1 x = ψ.1 x) : φ = ψ :=
  Subtype.ext (funext h)

private def IGRep {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L) :
    GRep F G (IG R) where
  zero := ⟨fun _ => R.zero, 0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun _ => rfl⟩
  add := fun φ ψ => ⟨fun x => R.add (φ.1 x) (ψ.1 x), by
    rcases φ.2 with ⟨m₁, v₁, h₁, hr₁, hφ⟩
    rcases ψ.2 with ⟨m₂, v₂, h₂, hr₂, hψ⟩
    refine ⟨m₁ + m₂,
      fun j => if hj : j.1 < m₁ then v₁ ⟨j.1, hj⟩ else v₂ ⟨j.1 - m₁, by omega⟩,
      fun j => if hj : j.1 < m₁ then h₁ ⟨j.1, hj⟩ else h₂ ⟨j.1 - m₁, by omega⟩,
      fun j => by dsimp only; split; exact hr₁ _; exact hr₂ _,
      fun x => ?_⟩
    dsimp only
    rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hφ x, hψ x]
    congr 1
    · apply finSum_congr; intro j; simp [j.2]
    · apply finSum_congr; intro j
      have hnot : ¬ (m₁ + j.1 < m₁) := by omega
      have hsub : m₁ + j.1 - m₁ = j.1 := Nat.add_sub_cancel_left m₁ j.1
      simp only [hnot, dite_false]
      congr 1
      · congr 2; exact Fin.ext hsub.symm
      · congr 1; exact Fin.ext hsub.symm⟩
  neg := fun φ => ⟨fun x => R.neg (φ.1 x), by
    rcases φ.2 with ⟨m, v, h, hr, hφ⟩
    refine ⟨m, fun j => R.neg (v j), h, hr, fun x => ?_⟩
    dsimp only
    rw [hφ x, finSum_gr_neg R]
    apply finSum_congr; intro j; exact (gr_smul_neg R _ _).symm⟩
  smul := fun c φ => ⟨fun x => R.smul c (φ.1 x), by
    rcases φ.2 with ⟨m, v, h, hr, hφ⟩
    refine ⟨m, fun j => R.smul c (v j), h, hr, fun x => ?_⟩
    dsimp only
    rw [hφ x, finSum_hom R.zero R.add R.zero R.add (R.smul c) (gr_smul_zero R c) (R.smul_add c)]
    apply finSum_congr; intro j
    rw [← R.mul_smul, ← R.mul_smul, F.mul_comm]⟩
  act := fun g φ => ⟨fun x => φ.1 (G.mul x g), by
    rcases φ.2 with ⟨m, v, h, hr, hφ⟩
    refine ⟨m, v, fun j x => h j (G.mul x g), fun j => isRepFun_rightTranslate F G (hr j) g,
      fun x => hφ (G.mul x g)⟩⟩
  add_assoc := fun _ _ _ => igExt (fun _ => R.add_assoc _ _ _)
  zero_add := fun _ => igExt (fun _ => R.zero_add _)
  add_comm := fun _ _ => igExt (fun _ => R.add_comm _ _)
  add_neg := fun _ => igExt (fun _ => R.add_neg _)
  smul_add := fun _ _ _ => igExt (fun _ => R.smul_add _ _ _)
  add_smul := fun _ _ _ => igExt (fun _ => R.add_smul _ _ _)
  mul_smul := fun _ _ _ => igExt (fun _ => R.mul_smul _ _ _)
  one_smul := fun _ => igExt (fun _ => R.one_smul _)
  act_one := fun _ => igExt (fun x => by dsimp only; rw [G.mul_one])
  act_mul := fun _ _ _ => igExt (fun x => by dsimp only; rw [G.mul_assoc])
  act_add := fun _ _ _ => igExt (fun _ => rfl)
  act_smul := fun _ _ _ => igExt (fun _ => rfl)

private lemma locallyFinite_add_elem {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {m₁ m₂ : M}
    (h₁ : ∃ (d : Nat) (e : Fin d → M),
      (∃ c : Fin d → K, m₁ = finSum R.zero R.add (fun j => R.smul (c j) (e j))) ∧
      (∀ g j, ∃ c : Fin d → K, R.act g (e j) = finSum R.zero R.add (fun l => R.smul (c l) (e l))))
    (h₂ : ∃ (d : Nat) (e : Fin d → M),
      (∃ c : Fin d → K, m₂ = finSum R.zero R.add (fun j => R.smul (c j) (e j))) ∧
      (∀ g j, ∃ c : Fin d → K, R.act g (e j) = finSum R.zero R.add (fun l => R.smul (c l) (e l)))) :
    ∃ (d : Nat) (e : Fin d → M),
      (∃ c : Fin d → K, R.add m₁ m₂ = finSum R.zero R.add (fun j => R.smul (c j) (e j))) ∧
      (∀ g j, ∃ c : Fin d → K, R.act g (e j) = finSum R.zero R.add (fun l => R.smul (c l) (e l))) := by
  rcases h₁ with ⟨d₁, e₁, ⟨c₁, hm₁⟩, hi₁⟩
  rcases h₂ with ⟨d₂, e₂, ⟨c₂, hm₂⟩, hi₂⟩
  let e : Fin (d₁ + d₂) → M := fun j => if hj : j.1 < d₁ then e₁ ⟨j.1, hj⟩ else e₂ ⟨j.1 - d₁, by omega⟩
  refine ⟨d₁ + d₂, e,
    ⟨fun j => if hj : j.1 < d₁ then c₁ ⟨j.1, hj⟩ else c₂ ⟨j.1 - d₁, by omega⟩, ?_⟩,
    fun g j => ?_⟩
  · rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hm₁, hm₂]
    congr 1
    · apply finSum_congr; intro i; simp [e, i.2]
    · apply finSum_congr; intro i
      have hnot : ¬ (d₁ + i.1 < d₁) := by omega
      have hsub : d₁ + i.1 - d₁ = i.1 := Nat.add_sub_cancel_left d₁ i.1
      simp only [e, hnot, dite_false]
      congr 1
      · congr 1; exact Fin.ext hsub.symm
      · congr 1; exact Fin.ext hsub.symm
  · dsimp only [e]
    split
    · next hj =>
        rcases hi₁ g ⟨j.1, hj⟩ with ⟨c, hc⟩
        refine ⟨fun l => if hl : l.1 < d₁ then c ⟨l.1, hl⟩ else F.zero, ?_⟩
        rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hc]
        have hz : finSum R.zero R.add (fun i : Fin d₂ =>
            R.smul (if hl : d₁ + i.1 < d₁ then c ⟨d₁ + i.1, hl⟩ else F.zero) (e ⟨d₁ + i.1, Nat.add_lt_add_left i.2 d₁⟩)) = R.zero := by
          apply finSum_gr_zero R; intro i
          have hnot : ¬ (d₁ + i.1 < d₁) := by omega
          simp [hnot, gr_zero_smul]
        rw [hz, gr_add_zero]
        apply finSum_congr; intro i; simp [i.2]
    · next hj =>
        rcases hi₂ g ⟨j.1 - d₁, by omega⟩ with ⟨c, hc⟩
        refine ⟨fun l => if hl : l.1 < d₁ then F.zero else c ⟨l.1 - d₁, by omega⟩, ?_⟩
        rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hc]
        have hz : finSum R.zero R.add (fun i : Fin d₁ =>
            R.smul (if hl : i.1 < d₁ then F.zero else c ⟨i.1 - d₁, by omega⟩) (e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right d₁ d₂)⟩)) = R.zero := by
          apply finSum_gr_zero R; intro i; simp [i.2, gr_zero_smul]
        rw [hz, R.zero_add]
        apply finSum_congr; intro i
        have hnot : ¬ (d₁ + i.1 < d₁) := by omega
        have hsub : d₁ + i.1 - d₁ = i.1 := Nat.add_sub_cancel_left d₁ i.1
        simp only [hnot, dite_false]
        congr 1
        · congr 1; exact Fin.ext hsub.symm
        · congr 1; exact Fin.ext hsub.symm

private lemma IGRep_locallyFinite {K : Type} {F : KField K} {G : Grp} {L : Type}
    (R : GRep F G L) : IsLocallyFinite (IGRep R) := by
  intro φ
  rcases φ.2 with ⟨m, v, h, hr, hφ⟩
  have hsingle : ∀ (v₀ : L) (h₀ : G.car → K) (hr₀ : IsRepFun F G h₀),
      let ψ : IG R := ⟨fun x => R.smul (h₀ x) v₀, 1, fun _ => v₀, fun _ => h₀, fun _ => hr₀,
        fun x => by simp [finSum, R.zero_add]⟩
      ∃ (d : Nat) (e : Fin d → IG R),
        (∃ c : Fin d → K, ψ = finSum (IGRep R).zero (IGRep R).add (fun j => (IGRep R).smul (c j) (e j))) ∧
        (∀ g j, ∃ c : Fin d → K, (IGRep R).act g (e j) =
          finSum (IGRep R).zero (IGRep R).add (fun l => (IGRep R).smul (c l) (e l))) := by
    intro v₀ h₀ hr₀
    rcases isRepFun_invSpan F G hr₀ with ⟨r, A, hA, ⟨c0, hc0⟩, hinv⟩
    let e : Fin r → IG R := fun k =>
      ⟨fun x => R.smul (A k x) v₀, 1, fun _ => v₀, fun _ => A k, fun _ => hA k,
        fun x => by simp [finSum, R.zero_add]⟩
    have heval : ∀ (c : Fin r → K) (x : G.car),
        (finSum (IGRep R).zero (IGRep R).add (fun k => (IGRep R).smul (c k) (e k))).1 x =
        R.smul (finSum F.zero F.add (fun k => F.mul (c k) (A k x))) v₀ := by
      intro c x
      rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 x) rfl (fun _ _ => rfl)]
      rw [finSum_hom F.zero F.add R.zero R.add (fun s => R.smul s v₀) (gr_zero_smul R v₀) (fun s t => R.add_smul s t v₀)]
      apply finSum_congr; intro k
      exact (R.mul_smul (c k) (A k x) v₀).symm
    refine ⟨r, e, ⟨c0, igExt (fun x => by change R.smul (h₀ x) v₀ = _; rw [heval, hc0 x])⟩, fun g k => ?_⟩
    rcases hinv g k with ⟨c, hc⟩
    exact ⟨c, igExt (fun x => by rw [heval, ← hc x]; rfl)⟩
  have hind : ∀ (n : Nat) (vs : Fin n → L) (hs : Fin n → G.car → K) (hrs : ∀ j, IsRepFun F G (hs j)),
      let ψ : IG R := ⟨fun x => finSum R.zero R.add (fun j => R.smul (hs j x) (vs j)), n, vs, hs, hrs, fun _ => rfl⟩
      ∃ (d : Nat) (e : Fin d → IG R),
        (∃ c : Fin d → K, ψ = finSum (IGRep R).zero (IGRep R).add (fun j => (IGRep R).smul (c j) (e j))) ∧
        (∀ g j, ∃ c : Fin d → K, (IGRep R).act g (e j) =
          finSum (IGRep R).zero (IGRep R).add (fun l => (IGRep R).smul (c l) (e l))) := by
    intro n
    induction n with
    | zero =>
        intro vs hs hrs
        exact ⟨0, Fin.elim0, ⟨Fin.elim0, igExt (fun _ => rfl)⟩, fun _ j => Fin.elim0 j⟩
    | succ k ih =>
        intro vs hs hrs
        have h1 := ih (fun j => vs ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          (fun j => hs ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun j => hrs _)
        have h2 := hsingle (vs ⟨k, Nat.lt_succ_self k⟩) (hs ⟨k, Nat.lt_succ_self k⟩) (hrs ⟨k, Nat.lt_succ_self k⟩)
        exact locallyFinite_add_elem (IGRep R) h1 h2
  have heq : φ = ⟨fun x => finSum R.zero R.add (fun j => R.smul (h j x) (v j)), m, v, h, hr, fun _ => rfl⟩ :=
    igExt hφ
  rw [heq]
  exact hind m v h hr

private def ιIG {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (l : L) : IG R :=
  ⟨fun x => R.act x l, by
    rcases locallyFinite_basis R hLF l with ⟨r, b, mat, c0, hl, hact, hmat⟩
    refine ⟨r, b, fun j x => finSum F.zero F.add (fun k => F.mul (c0 k) (mat x k j)),
      fun j => ?_, fun x => ?_⟩
    · have hsum_rep : ∀ (n : Nat) (fs : Fin n → G.car → K), (∀ i, IsRepFun F G (fs i)) →
          IsRepFun F G (fun x => finSum F.zero F.add (fun i => fs i x)) := by
        intro n
        induction n with
        | zero => intro _ _; exact isRepFun_const F G F.zero
        | succ k ih =>
            intro fs hfs
            exact isRepFun_add F G (ih (fun i => fs ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hfs _))
              (hfs ⟨k, Nat.lt_succ_self k⟩)
      exact hsum_rep r (fun k x => F.mul (c0 k) (mat x k j)) (fun k => isRepFun_smul F G (c0 k) (hmat k j))
    · dsimp only
      rw [hl, finSum_hom R.zero R.add R.zero R.add (R.act x) (gr_act_zero R x) (R.act_add x)]
      have h1 : finSum R.zero R.add (fun k => R.act x (R.smul (c0 k) (b k))) =
          finSum R.zero R.add (fun k => finSum R.zero R.add (fun j => R.smul (F.mul (c0 k) (mat x k j)) (b j))) := by
        apply finSum_congr; intro k
        rw [R.act_smul, hact x k, finSum_hom R.zero R.add R.zero R.add (R.smul (c0 k)) (gr_smul_zero R _) (R.smul_add _)]
        apply finSum_congr; intro j; rw [R.mul_smul]
      rw [h1, finSum_gr_swap R]
      apply finSum_congr; intro j
      symm
      exact finSum_hom F.zero F.add R.zero R.add (fun s => R.smul s (b j))
        (gr_zero_smul R (b j)) (fun s t => R.add_smul s t (b j)) _⟩

private lemma ιIG_zero {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) : ιIG R hLF R.zero = (IGRep R).zero :=
  igExt (fun x => gr_act_zero R x)

private lemma ιIG_add {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (a b : L) :
    ιIG R hLF (R.add a b) = (IGRep R).add (ιIG R hLF a) (ιIG R hLF b) :=
  igExt (fun x => R.act_add x a b)

private lemma ιIG_neg {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (a : L) :
    ιIG R hLF (R.neg a) = (IGRep R).neg (ιIG R hLF a) :=
  igExt (fun x => gr_act_neg R x a)

private lemma ιIG_smul {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (c : K) (a : L) :
    ιIG R hLF (R.smul c a) = (IGRep R).smul c (ιIG R hLF a) :=
  igExt (fun x => R.act_smul x c a)

private lemma ιIG_act {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (g : G.car) (a : L) :
    ιIG R hLF (R.act g a) = (IGRep R).act g (ιIG R hLF a) :=
  igExt (fun x => (R.act_mul x g a).symm)

private lemma ιIG_inj {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) {a b : L} (h : ιIG R hLF a = ιIG R hLF b) : a = b := by
  have h1 := congrArg (fun φ : IG R => φ.1 G.one) h
  dsimp [ιIG] at h1
  rw [R.act_one, R.act_one] at h1
  exact h1

private def QG {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L) : Type :=
  { φ : IG R // φ.1 G.one = R.zero }

private lemma qgExt {K : Type} {F : KField K} {G : Grp} {L : Type} {R : GRep F G L}
    {φ ψ : QG R} (h : ∀ x, φ.1.1 x = ψ.1.1 x) : φ = ψ :=
  Subtype.ext (igExt h)

private def QGRep {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) : GRep F G (QG R) where
  zero := ⟨(IGRep R).zero, rfl⟩
  add := fun φ ψ => ⟨(IGRep R).add φ.1 ψ.1, by
    change R.add (φ.1.1 G.one) (ψ.1.1 G.one) = R.zero
    rw [φ.2, ψ.2, R.zero_add]⟩
  neg := fun φ => ⟨(IGRep R).neg φ.1, by
    change R.neg (φ.1.1 G.one) = R.zero
    rw [φ.2, gr_neg_zero]⟩
  smul := fun c φ => ⟨(IGRep R).smul c φ.1, by
    change R.smul c (φ.1.1 G.one) = R.zero
    rw [φ.2, gr_smul_zero]⟩
  act := fun g φ => ⟨(IGRep R).add ((IGRep R).act g φ.1) ((IGRep R).neg (ιIG R hLF (φ.1.1 g))), by
    change R.add (φ.1.1 (G.mul G.one g)) (R.neg (R.act G.one (φ.1.1 g))) = R.zero
    rw [G.one_mul, R.act_one, R.add_neg]⟩
  add_assoc := fun _ _ _ => qgExt (fun _ => R.add_assoc _ _ _)
  zero_add := fun _ => qgExt (fun _ => R.zero_add _)
  add_comm := fun _ _ => qgExt (fun _ => R.add_comm _ _)
  add_neg := fun _ => qgExt (fun _ => R.add_neg _)
  smul_add := fun _ _ _ => qgExt (fun _ => R.smul_add _ _ _)
  add_smul := fun _ _ _ => qgExt (fun _ => R.add_smul _ _ _)
  mul_smul := fun _ _ _ => qgExt (fun _ => R.mul_smul _ _ _)
  one_smul := fun _ => qgExt (fun _ => R.one_smul _)
  act_one := fun φ => qgExt (fun x => by
    change R.add (φ.1.1 (G.mul x G.one)) (R.neg (R.act x (φ.1.1 G.one))) = φ.1.1 x
    rw [G.mul_one, φ.2, gr_act_zero, gr_neg_zero, gr_add_zero])
  act_mul := fun g h φ => qgExt (fun x => by
    change R.add (φ.1.1 (G.mul x (G.mul g h))) (R.neg (R.act x (φ.1.1 (G.mul g h)))) =
      R.add (R.add (φ.1.1 (G.mul (G.mul x g) h)) (R.neg (R.act (G.mul x g) (φ.1.1 h))))
            (R.neg (R.act x (R.add (φ.1.1 (G.mul g h)) (R.neg (R.act g (φ.1.1 h))))))
    rw [G.mul_assoc, R.act_add, gr_act_neg, R.act_mul, gr_neg_add_distrib, gr_neg_neg,
      R.add_assoc, ← R.add_assoc (R.neg (R.act x (R.act g (φ.1.1 h)))),
      R.add_comm (R.neg (R.act x (R.act g (φ.1.1 h)))),
      R.add_assoc (R.neg (R.act x (φ.1.1 (G.mul g h)))), gr_neg_add, gr_add_zero])
  act_add := fun g φ ψ => qgExt (fun x => by
    change R.add (R.add (φ.1.1 (G.mul x g)) (ψ.1.1 (G.mul x g)))
        (R.neg (R.act x (R.add (φ.1.1 g) (ψ.1.1 g)))) =
      R.add (R.add (φ.1.1 (G.mul x g)) (R.neg (R.act x (φ.1.1 g))))
            (R.add (ψ.1.1 (G.mul x g)) (R.neg (R.act x (ψ.1.1 g))))
    rw [R.act_add, gr_neg_add_distrib]
    rw [R.add_assoc, ← R.add_assoc (ψ.1.1 (G.mul x g)), R.add_comm (ψ.1.1 (G.mul x g)),
      R.add_assoc (R.neg (R.act x (φ.1.1 g))), ← R.add_assoc (φ.1.1 (G.mul x g))])
  act_smul := fun g c φ => qgExt (fun x => by
    change R.add (R.smul c (φ.1.1 (G.mul x g))) (R.neg (R.act x (R.smul c (φ.1.1 g)))) =
      R.smul c (R.add (φ.1.1 (G.mul x g)) (R.neg (R.act x (φ.1.1 g))))
    rw [R.act_smul, R.smul_add, gr_smul_neg])

private def πQG {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (φ : IG R) : QG R :=
  ⟨(IGRep R).add φ ((IGRep R).neg (ιIG R hLF (φ.1 G.one))), by
    change R.add (φ.1 G.one) (R.neg (R.act G.one (φ.1 G.one))) = R.zero
    rw [R.act_one, R.add_neg]⟩

private lemma πQG_zero {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) : πQG R hLF (IGRep R).zero = (QGRep R hLF).zero :=
  qgExt (fun x => by
    change R.add R.zero (R.neg (R.act x R.zero)) = R.zero
    rw [gr_act_zero, gr_neg_zero, R.zero_add])

private lemma πQG_add {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (φ ψ : IG R) :
    πQG R hLF ((IGRep R).add φ ψ) = (QGRep R hLF).add (πQG R hLF φ) (πQG R hLF ψ) :=
  qgExt (fun x => by
    change R.add (R.add (φ.1 x) (ψ.1 x)) (R.neg (R.act x (R.add (φ.1 G.one) (ψ.1 G.one)))) =
      R.add (R.add (φ.1 x) (R.neg (R.act x (φ.1 G.one)))) (R.add (ψ.1 x) (R.neg (R.act x (ψ.1 G.one))))
    rw [R.act_add, gr_neg_add_distrib]
    rw [R.add_assoc, ← R.add_assoc (ψ.1 x), R.add_comm (ψ.1 x),
      R.add_assoc (R.neg (R.act x (φ.1 G.one))), ← R.add_assoc (φ.1 x)])

private lemma πQG_neg {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (φ : IG R) :
    πQG R hLF ((IGRep R).neg φ) = (QGRep R hLF).neg (πQG R hLF φ) :=
  qgExt (fun x => by
    change R.add (R.neg (φ.1 x)) (R.neg (R.act x (R.neg (φ.1 G.one)))) =
      R.neg (R.add (φ.1 x) (R.neg (R.act x (φ.1 G.one))))
    rw [gr_act_neg, gr_neg_add_distrib])

private lemma πQG_smul {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (c : K) (φ : IG R) :
    πQG R hLF ((IGRep R).smul c φ) = (QGRep R hLF).smul c (πQG R hLF φ) :=
  qgExt (fun x => by
    change R.add (R.smul c (φ.1 x)) (R.neg (R.act x (R.smul c (φ.1 G.one)))) =
      R.smul c (R.add (φ.1 x) (R.neg (R.act x (φ.1 G.one))))
    rw [R.act_smul, R.smul_add, gr_smul_neg])

private lemma πQG_act {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (g : G.car) (φ : IG R) :
    πQG R hLF ((IGRep R).act g φ) = (QGRep R hLF).act g (πQG R hLF φ) :=
  qgExt (fun x => by
    change R.add (φ.1 (G.mul x g)) (R.neg (R.act x (φ.1 (G.mul G.one g)))) =
      R.add (R.add (φ.1 (G.mul x g)) (R.neg (R.act (G.mul x g) (φ.1 G.one))))
            (R.neg (R.act x (R.add (φ.1 g) (R.neg (R.act g (φ.1 G.one))))))
    rw [G.one_mul, R.act_add, gr_act_neg, R.act_mul, gr_neg_add_distrib, gr_neg_neg,
      R.add_assoc, ← R.add_assoc (R.neg (R.act x (R.act g (φ.1 G.one)))),
      R.add_comm (R.neg (R.act x (R.act g (φ.1 G.one)))),
      R.add_assoc (R.neg (R.act x (φ.1 g))), gr_neg_add, gr_add_zero])

private lemma πQG_ιIG {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (l : L) :
    πQG R hLF (ιIG R hLF l) = (QGRep R hLF).zero :=
  qgExt (fun x => by
    change R.add (R.act x l) (R.neg (R.act x (R.act G.one l))) = R.zero
    rw [R.act_one, R.add_neg])

private lemma πQG_val {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) (q : QG R) :
    πQG R hLF q.1 = q :=
  qgExt (fun x => by
    change R.add (q.1.1 x) (R.neg (R.act x (q.1.1 G.one))) = q.1.1 x
    rw [q.2, gr_act_zero, gr_neg_zero, gr_add_zero])

private lemma ker_πQG {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (hLF : IsLocallyFinite R) {φ : IG R} (h : πQG R hLF φ = (QGRep R hLF).zero) :
    φ = ιIG R hLF (φ.1 G.one) :=
  igExt (fun x => by
    have hx := congrArg (fun q : QG R => q.1.1 x) h
    exact gr_sub_eq_zero R (φ.1 x) (R.act x (φ.1 G.one)) hx)

private lemma QGRep_locallyFinite {K : Type} {F : KField K} {G : Grp} {L : Type}
    (R : GRep F G L) (hLF : IsLocallyFinite R) : IsLocallyFinite (QGRep R hLF) := by
  intro q
  rcases IGRep_locallyFinite R q.1 with ⟨d, e, ⟨c0, hq⟩, hinv⟩
  refine ⟨d, fun j => πQG R hLF (e j), ⟨c0, ?_⟩, fun g j => ?_⟩
  · rw [← πQG_val R hLF q, hq,
      finSum_hom (IGRep R).zero (IGRep R).add (QGRep R hLF).zero (QGRep R hLF).add
        (πQG R hLF) (πQG_zero R hLF) (πQG_add R hLF)]
    apply finSum_congr; intro j; exact πQG_smul R hLF _ _
  · rcases hinv g j with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← πQG_act R hLF, hc,
      finSum_hom (IGRep R).zero (IGRep R).add (QGRep R hLF).zero (QGRep R hLF).add
        (πQG R hLF) (πQG_zero R hLF) (πQG_add R hLF)]
    apply finSum_congr; intro l; exact πQG_smul R hLF _ _

private lemma coboundary_map_equiv {K : Type} {F : KField K} {G : Grp} {M N : Type}
    (RM : GRep F G M) (RN : GRep F G N) (φ : M → N)
    (hzero : φ RM.zero = RN.zero)
    (hadd : ∀ x y, φ (RM.add x y) = RN.add (φ x) (φ y))
    (hneg : ∀ x, φ (RM.neg x) = RN.neg (φ x))
    (hact : ∀ g x, φ (RM.act g x) = RN.act g (φ x))
    (i : Nat) (f : Cochain G M i) (g : Fin (i + 1) → G.car) :
    coboundary RN i (fun x => φ (f x)) g = φ (coboundary RM i f g) := by
  unfold coboundary
  have hsn : ∀ a x, signNeg RN.neg a (φ x) = φ (signNeg RM.neg a x) := by
    intro a x; unfold signNeg; split
    · rfl
    · exact (hneg x).symm
  rw [hadd, hadd, hact, hsn, finSum_hom RM.zero RM.add RN.zero RN.add φ hzero hadd]
  congr 1; congr 1
  apply finSum_congr; intro j; exact hsn _ _

/-! ### Algebraic contracting homotopy for `I_G(L)` -/

private def cons0 {α : Type} {n : Nat} (a : α) (g : Fin n → α) : Fin (n + 1) → α :=
  fun k => if hk : k.1 = 0 then a else g ⟨k.1 - 1, by omega⟩

private lemma algHomotopy_IG {K : Type} {F : KField K} {G : Grp} {L : Type} (R : GRep F G L)
    (i : Nat) (f : Cochain G (IG R) (i + 1))
    (hAlg : IsAlgCochain (IGRep R) (i + 1) f)
    (hCoc : IsCocycle (IGRep R) (i + 1) f) :
    IsAlgCoboundary (IGRep R) (i + 1) f := by
  rcases hAlg with ⟨m, v, h, hrep, hfg⟩
  let sf : Cochain G (IG R) i := fun g =>
    ⟨fun x => (f (cons0 x g)).1 G.one,
      m, fun a => (v a).1 G.one,
      fun a x => F.mul (finProd F.one F.mul (fun r : Fin i => h a ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ (g r)))
                       (h a ⟨0, Nat.zero_lt_succ i⟩ x),
      fun a => isRepFun_smul F G _ (hrep a ⟨0, Nat.zero_lt_succ i⟩),
      fun x => by
        dsimp only
        rw [hfg (cons0 x g)]
        rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 G.one) rfl (fun _ _ => rfl)]
        apply finSum_congr; intro a
        change R.smul (finProd F.one F.mul (fun r => h a r (cons0 x g r))) ((v a).1 G.one) = _
        congr 1
        rw [finProd_cons_first F.one F.mul F.mul_assoc F.one_mul (kf_mul_one F), F.mul_comm]
        rfl⟩
  have hsf_alg : IsAlgCochain (IGRep R) i sf := by
    refine ⟨m,
      fun a => ⟨fun x => R.smul (h a ⟨0, Nat.zero_lt_succ i⟩ x) ((v a).1 G.one),
        1, fun _ => (v a).1 G.one, fun _ => h a ⟨0, Nat.zero_lt_succ i⟩,
        fun _ => hrep a ⟨0, Nat.zero_lt_succ i⟩,
        fun x => by simp [finSum, R.zero_add]⟩,
      fun a r => h a ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩,
      fun a r => hrep a _,
      fun g => igExt (fun x => ?_)⟩
    change (f (cons0 x g)).1 G.one = _
    rw [hfg (cons0 x g)]
    rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 G.one) rfl (fun _ _ => rfl)]
    rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 x) rfl (fun _ _ => rfl)]
    apply finSum_congr; intro a
    change R.smul (finProd F.one F.mul (fun r => h a r (cons0 x g r))) ((v a).1 G.one) =
      R.smul (finProd F.one F.mul (fun r : Fin i => h a ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ (g r)))
        (R.smul (h a ⟨0, Nat.zero_lt_succ i⟩ x) ((v a).1 G.one))
    rw [← R.mul_smul, finProd_cons_first F.one F.mul F.mul_assoc F.one_mul (kf_mul_one F), F.mul_comm]
    rfl
  refine ⟨sf, hsf_alg, fun g => igExt (fun x => ?_)⟩
  have h0 := congrArg (fun u : IG R => u.1 G.one) (hCoc (cons0 x g))
  -- Expand `(coboundary (IGRep R) (i + 1) f (cons0 x g)).1 G.one = R.zero`
  unfold coboundary at h0
  have hsn1 : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 G.one = signNeg R.neg a (u.1 G.one) := by
    intro a u; unfold signNeg; split <;> rfl
  change R.add
    (R.add
      ((f (dropFirst (cons0 x g))).1 (G.mul G.one (cons0 x g ⟨0, Nat.zero_lt_succ (i + 1)⟩)))
      ((finSum (IGRep R).zero (IGRep R).add (fun j : Fin (i + 1) =>
        signNeg (IGRep R).neg (j.1 + 1) (f (mulFace j (cons0 x g))))).1 G.one))
    ((signNeg (IGRep R).neg (i + 2) (f (dropLast (cons0 x g)))).1 G.one) = R.zero at h0
  rw [hsn1, finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 G.one) rfl (fun _ _ => rfl)] at h0
  rw [finSum_congr R.zero R.add _ (fun j : Fin (i + 1) => signNeg R.neg (j.1 + 1) ((f (mulFace j (cons0 x g))).1 G.one))
    (fun j => hsn1 _ _)] at h0
  -- Note: `finSum` over `IG R` evaluated at `G.one` equals `finSum` over `L`
  have hdropFirst : dropFirst (cons0 x g) = g := by
    funext k; simp [dropFirst, cons0]
  have hcons0_0 : cons0 x g ⟨0, Nat.zero_lt_succ (i + 1)⟩ = x := by simp [cons0]
  rw [hdropFirst, hcons0_0, G.one_mul] at h0
  rw [finSum_succ_first R.zero R.add R.add_assoc R.zero_add (gr_add_zero R)] at h0
  have hmul0 : mulFace ⟨0, Nat.zero_lt_succ i⟩ (cons0 x g) = cons0 (G.mul x (g ⟨0, Nat.zero_lt_succ i⟩)) (dropFirst g) := by
    funext k
    unfold mulFace cons0 dropFirst
    by_cases hk : k.1 = 0
    · simp [hk]
    · have h1 : ¬ (k.1 < 0) := Nat.not_lt_zero k.1
      have h2 : ¬ (k.1 + 1 = 0) := by omega
      simp only [hk, h1, h2, dite_false, ite_false, Nat.add_sub_cancel]
      exact congrArg g (Fin.ext (show k.1 = k.1 - 1 + 1 by omega))
  have hmulS : ∀ j : Fin i,
      mulFace ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (cons0 x g) = cons0 x (mulFace j g) := by
    intro j; funext k
    unfold mulFace cons0
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hk1 : k.1 < j.1 + 1
      · have h2 : k.1 - 1 < j.1 := by omega
        simp [hk0, hk1, h2]
      · by_cases hk2 : k.1 = j.1 + 1
        · simp [hk2]
        · have h2 : ¬ (k.1 - 1 < j.1) := by omega
          have h3 : ¬ (k.1 - 1 = j.1) := by omega
          have h4 : ¬ (k.1 + 1 = 0) := by omega
          have hsub : k.1 - 1 + 1 = k.1 := by omega
          simp only [hk0, hk1, hk2, h2, h3, h4, dite_false, ite_false, Nat.add_sub_cancel]
          congr 1; exact Fin.ext hsub.symm
  have hdropLast : dropLast (cons0 x g) = cons0 x (dropLast g) := by
    funext k; unfold dropLast cons0
    by_cases hk : k.1 = 0 <;> simp [hk]
  -- Now compare `h0` with `(coboundary (IGRep R) i sf g).1 x`
  have hcb_val : (coboundary (IGRep R) i sf g).1 x =
      R.add
        (R.add
          ((f (cons0 (G.mul x (g ⟨0, Nat.zero_lt_succ i⟩)) (dropFirst g))).1 G.one)
          (finSum R.zero R.add (fun j : Fin i =>
            signNeg R.neg (j.1 + 1) ((f (cons0 x (mulFace j g))).1 G.one))))
        (signNeg R.neg (i + 1) ((f (cons0 x (dropLast g))).1 G.one)) := by
    unfold coboundary
    change R.add (R.add ((sf (dropFirst g)).1 (G.mul x (g ⟨0, Nat.zero_lt_succ i⟩)))
      ((finSum (IGRep R).zero (IGRep R).add (fun j : Fin i =>
        signNeg (IGRep R).neg (j.1 + 1) (sf (mulFace j g)))).1 x))
      ((signNeg (IGRep R).neg (i + 1) (sf (dropLast g))).1 x) = _
    have hsn : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 x = signNeg R.neg a (u.1 x) := by
      intro a u; unfold signNeg; split <;> rfl
    rw [hsn, finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 x) rfl (fun _ _ => rfl)]
    congr 1; congr 1
    apply finSum_congr; intro j; exact hsn _ _
  -- Show `R.add ((f g).1 x) (R.neg ((coboundary (IGRep R) i sf g).1 x)) = R.zero`
  have hneg_cb : R.add ((f g).1 x) (R.neg ((coboundary (IGRep R) i sf g).1 x)) = R.zero := by
    rw [hcb_val, gr_neg_add_distrib, gr_neg_add_distrib, finSum_gr_neg R]
    have hterm1 : R.neg ((f (cons0 (G.mul x (g ⟨0, Nat.zero_lt_succ i⟩)) (dropFirst g))).1 G.one) =
        signNeg R.neg 1 ((f (mulFace ⟨0, Nat.zero_lt_succ i⟩ (cons0 x g))).1 G.one) := by
      rw [hmul0]; rfl
    have hterm2 : finSum R.zero R.add (fun j : Fin i =>
        R.neg (signNeg R.neg (j.1 + 1) ((f (cons0 x (mulFace j g))).1 G.one))) =
        finSum R.zero R.add (fun j : Fin i =>
          signNeg R.neg (j.1 + 1 + 1) ((f (mulFace ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (cons0 x g))).1 G.one)) := by
      apply finSum_congr; intro j
      rw [hmulS j, ← signNeg_succ_gr R]
    have hterm3 : R.neg (signNeg R.neg (i + 1) ((f (cons0 x (dropLast g))).1 G.one)) =
        signNeg R.neg (i + 2) ((f (dropLast (cons0 x g))).1 G.one) := by
      rw [hdropLast]; exact (signNeg_succ_gr R (i + 1) _).symm
    rw [hterm1, hterm2, hterm3, ← R.add_assoc]
    exact h0
  exact (gr_sub_eq_zero R ((f g).1 x) ((coboundary (IGRep R) i sf g).1 x) hneg_cb).symm

/-! ### Dimension Shifting Characterization of `IsStronglyAlgGood` -/

private lemma compMap_bijective_iff {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (i : Nat) :
    IsBijective (compMap R i) ↔
      (∀ f, IsAlgCochain R i f → IsCocycle R i f → IsCoboundary R i f → IsAlgCoboundary R i f) ∧
      (∀ f, IsCocycle R i f → ∃ g, IsAlgCochain R i g ∧ IsCocycle R i g ∧
        IsCoboundary R i (cochainSub R f g)) := by
  have hQeq := quot_mk_eq_iff
    (fun x : Cocycle R i => isCoboundary_refl R i x.1)
    (fun x y h => isCoboundary_symm R i x.1 y.1 h)
    (fun x y z h1 h2 => isCoboundary_trans R i x.1 y.1 z.1 h1 h2)
  have hAQeq := quot_mk_eq_iff
    (fun x : AlgCocycle R i => isAlgCoboundary_refl R i x.1)
    (fun x y h => isAlgCoboundary_symm R i x.1 y.1 h)
    (fun x y z h1 h2 => isAlgCoboundary_trans R i x.1 y.1 z.1 h1 h2)
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun f hAlg hCoc hCob => ?_, fun f hCoc => ?_⟩
    · let a1 : AlgCocycle R i := ⟨f, hAlg, hCoc⟩
      let a0 : AlgCocycle R i := ⟨fun _ => R.zero, isAlgCochain_zero R i, fun g => coboundary_zero R i g⟩
      have h0 : compMap R i (Quot.mk _ a1) = compMap R i (Quot.mk _ a0) := by
        apply (hQeq ⟨a1.1, a1.2.2⟩ ⟨a0.1, a0.2.2⟩).mpr
        have hsub : cochainSub R f (fun _ => R.zero) = f := by
          funext g; unfold cochainSub; rw [gr_neg_zero, gr_add_zero]
        exact hsub ▸ hCob
      have h1 := (hAQeq a1 a0).mp (hinj _ _ h0)
      have hsub : cochainSub R f (fun _ => R.zero) = f := by
        funext g; unfold cochainSub; rw [gr_neg_zero, gr_add_zero]
      exact hsub ▸ h1
    · let c1 : Cocycle R i := ⟨f, hCoc⟩
      rcases hsurj (Quot.mk _ c1) with ⟨x, hx⟩
      induction x using Quot.ind with
      | _ a =>
          have h1 := (hQeq ⟨a.1, a.2.2⟩ c1).mp hx
          exact ⟨a.1, a.2.1, a.2.2, isCoboundary_symm R i a.1 f h1⟩
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro x y hxy
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b =>
            have h1 := (hQeq ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩).mp hxy
            apply (hAQeq a b).mpr
            apply hinj (cochainSub R a.1 b.1) (isAlgCochain_sub R a.2.1 b.2.1)
            · intro g; rw [coboundary_sub, a.2.2 g, b.2.2 g, gr_neg_zero, R.zero_add]
            · exact h1
    · intro y
      induction y using Quot.ind with
      | _ f =>
          rcases hsurj f.1 f.2 with ⟨g, hgAlg, hgCoc, hCob⟩
          let ag : AlgCocycle R i := ⟨g, hgAlg, hgCoc⟩
          refine ⟨Quot.mk _ ag, ?_⟩
          exact (hQeq ⟨g, hgCoc⟩ f).mpr (isCoboundary_symm R i f.1 g hCob)

private lemma stronglyAlgGood_iff_vanish_IG {K : Type} (F : KField K) (G : Grp) :
    IsStronglyAlgGood F G ↔
      ∀ (L : Type) (R : GRep F G L), IsLocallyFinite R →
        ∀ (i : Nat) (f : Cochain G (IG R) (i + 1)),
          IsCocycle (IGRep R) (i + 1) f → IsCoboundary (IGRep R) (i + 1) f := by
  constructor
  · intro hGood L R hLF i f hCoc
    have hBij := (compMap_bijective_iff (IGRep R) (i + 1)).mp
      (hGood (IG R) (IGRep R) (IGRep_locallyFinite R) (i + 1))
    rcases hBij.2 f hCoc with ⟨g, hgAlg, hgCoc, hsub⟩
    rcases algHomotopy_IG R i g hgAlg hgCoc with ⟨u, _, hu⟩
    rcases hsub with ⟨v, hv⟩
    refine ⟨cochainAdd (IGRep R) v u, fun x => ?_⟩
    rw [coboundary_add, hv x, hu x]
    unfold cochainSub
    rw [(IGRep R).add_assoc, gr_neg_add, gr_add_zero]
  · intro hVanish
    have hind : ∀ (i : Nat) (L : Type) (R : GRep F G L), IsLocallyFinite R →
        IsBijective (compMap R i) := by
      intro i
      induction i with
      | zero => intro L R _; exact compMap_bijective_deg0 R
      | succ k ih =>
          intro L R hLF
          rw [compMap_bijective_iff]
          constructor
          · -- Injectivity at `k + 1`
            intro f hAlg hCoc hCob
            cases k with
            | zero =>
                rcases hCob with ⟨h, hh⟩
                exact ⟨h, isAlgCochain_deg0 R h, hh⟩
            | succ m =>
                rcases hCob with ⟨h, hh⟩
                -- Push `f` to `IG R`
                let ιf : Cochain G (IG R) (m + 2) := fun g => ιIG R hLF (f g)
                have hιf_alg : IsAlgCochain (IGRep R) (m + 2) ιf :=
                  isAlgCochain_map R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                    (ιIG_add R hLF) (ιIG_smul R hLF) hAlg
                have hιf_coc : IsCocycle (IGRep R) (m + 2) ιf := by
                  intro g
                  rw [coboundary_map_equiv R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                    (ιIG_add R hLF) (ιIG_neg R hLF) (ιIG_act R hLF), hCoc g, ιIG_zero]
                rcases algHomotopy_IG R (m + 1) ιf hιf_alg hιf_coc with ⟨α, hα_alg, hα⟩
                -- `α - ι ∘ h` is an `(m+1)`-cocycle in `IG R`, hence a coboundary `d β`
                let diff : Cochain G (IG R) (m + 1) := cochainSub (IGRep R) α (fun g => ιIG R hLF (h g))
                have hdiff_coc : IsCocycle (IGRep R) (m + 1) diff := by
                  intro g
                  have hsub := coboundary_sub (IGRep R) (m + 1) α (fun x => ιIG R hLF (h x)) g
                  rw [hsub, hα g,
                    coboundary_map_equiv R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                      (ιIG_add R hLF) (ιIG_neg R hLF) (ιIG_act R hLF),
                    hh g]
                  exact (IGRep R).add_neg (ιf g)
                rcases hVanish L R hLF m diff hdiff_coc with ⟨β, hβ⟩
                -- Project `α` to `QG R`: `q := π ∘ α` is an algebraic `(m+1)`-cocycle and coboundary `d (π ∘ β)`
                let q : Cochain G (QG R) (m + 1) := fun g => πQG R hLF (α g)
                have hq_alg : IsAlgCochain (QGRep R hLF) (m + 1) q :=
                  isAlgCochain_map (IGRep R) (QGRep R hLF) (πQG R hLF) (πQG_zero R hLF)
                    (πQG_add R hLF) (πQG_smul R hLF) hα_alg
                have hq_coc : IsCocycle (QGRep R hLF) (m + 1) q := by
                  intro g
                  rw [coboundary_map_equiv (IGRep R) (QGRep R hLF) (πQG R hLF) (πQG_zero R hLF)
                    (πQG_add R hLF) (πQG_neg R hLF) (πQG_act R hLF), hα g, πQG_ιIG]
                have hq_cob : IsCoboundary (QGRep R hLF) (m + 1) q := by
                  refine ⟨fun g => πQG R hLF (β g), fun g => ?_⟩
                  rw [coboundary_map_equiv (IGRep R) (QGRep R hLF) (πQG R hLF) (πQG_zero R hLF)
                    (πQG_add R hLF) (πQG_neg R hLF) (πQG_act R hLF), hβ g]
                  change πQG R hLF ((IGRep R).add (α g) ((IGRep R).neg (ιIG R hLF (h g)))) = _
                  rw [πQG_add, πQG_neg, πQG_ιIG, gr_neg_zero, gr_add_zero]
                -- By IH on `QG R`, `q = d γ` for an algebraic `γ`
                have hIH := (compMap_bijective_iff (QGRep R hLF) (m + 1)).mp
                  (ih (QG R) (QGRep R hLF) (QGRep_locallyFinite R hLF))
                rcases hIH.1 q hq_alg hq_coc hq_cob with ⟨γ, hγ_alg, hγ⟩
                -- Lift `γ` via `σ = Subtype.val`
                let σγ : Cochain G (IG R) m := fun g => (γ g).1
                have hσγ_alg : IsAlgCochain (IGRep R) m σγ :=
                  isAlgCochain_map (QGRep R hLF) (IGRep R) Subtype.val rfl (fun _ _ => rfl) (fun _ _ => rfl) hγ_alg
                let dσγ : Cochain G (IG R) (m + 1) := coboundary (IGRep R) m σγ
                have hdσγ_alg : IsAlgCochain (IGRep R) (m + 1) dσγ :=
                  isAlgCochain_coboundary (IGRep R) (IGRep_locallyFinite R) m hσγ_alg
                let u : Cochain G (IG R) (m + 1) := cochainSub (IGRep R) α dσγ
                have hu_alg : IsAlgCochain (IGRep R) (m + 1) u :=
                  isAlgCochain_sub (IGRep R) hα_alg hdσγ_alg
                have hu_ker : ∀ g, πQG R hLF (u g) = (QGRep R hLF).zero := by
                  intro g
                  change πQG R hLF ((IGRep R).add (α g) ((IGRep R).neg (coboundary (IGRep R) m σγ g))) = _
                  rw [πQG_add, πQG_neg,
                    ← coboundary_map_equiv (IGRep R) (QGRep R hLF) (πQG R hLF) (πQG_zero R hLF)
                      (πQG_add R hLF) (πQG_neg R hLF) (πQG_act R hLF)]
                  have hπσ : (fun x => πQG R hLF (σγ x)) = γ := funext (fun x => πQG_val R hLF (γ x))
                  rw [hπσ, hγ g]
                  exact (QGRep R hLF).add_neg (q g)
                let h' : Cochain G L (m + 1) := fun g => (u g).1 G.one
                have hh'_alg : IsAlgCochain R (m + 1) h' :=
                  isAlgCochain_map (IGRep R) R (fun φ : IG R => φ.1 G.one) rfl (fun _ _ => rfl) (fun _ _ => rfl) hu_alg
                have hιh' : ∀ g, ιIG R hLF (h' g) = u g := fun g => (ker_πQG R hLF (hu_ker g)).symm
                refine ⟨h', hh'_alg, fun g => ιIG_inj R hLF ?_⟩
                rw [← coboundary_map_equiv R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                  (ιIG_add R hLF) (ιIG_neg R hLF) (ιIG_act R hLF)]
                have heq : (fun x => ιIG R hLF (h' x)) = u := funext hιh'
                rw [heq]
                rw [coboundary_sub, hα g, coboundary_coboundary, gr_neg_zero, gr_add_zero]
          · -- Surjectivity at `k + 1`
            intro f hCoc
            let ιf : Cochain G (IG R) (k + 1) := fun g => ιIG R hLF (f g)
            have hιf_coc : IsCocycle (IGRep R) (k + 1) ιf := by
              intro g
              rw [coboundary_map_equiv R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                (ιIG_add R hLF) (ιIG_neg R hLF) (ιIG_act R hLF), hCoc g, ιIG_zero]
            rcases hVanish L R hLF k ιf hιf_coc with ⟨α, hα⟩
            let q : Cochain G (QG R) k := fun g => πQG R hLF (α g)
            have hq_coc : IsCocycle (QGRep R hLF) k q := by
              intro g
              rw [coboundary_map_equiv (IGRep R) (QGRep R hLF) (πQG R hLF) (πQG_zero R hLF)
                (πQG_add R hLF) (πQG_neg R hLF) (πQG_act R hLF), hα g, πQG_ιIG]
            have hIH := (compMap_bijective_iff (QGRep R hLF) k).mp
              (ih (QG R) (QGRep R hLF) (QGRep_locallyFinite R hLF))
            rcases hIH.2 q hq_coc with ⟨q', hq'_alg, hq'_coc, hq_sub⟩
            let σq' : Cochain G (IG R) k := fun g => (q' g).1
            have hσq'_alg : IsAlgCochain (IGRep R) k σq' :=
              isAlgCochain_map (QGRep R hLF) (IGRep R) Subtype.val rfl (fun _ _ => rfl) (fun _ _ => rfl) hq'_alg
            let dσq' : Cochain G (IG R) (k + 1) := coboundary (IGRep R) k σq'
            have hdσq'_alg : IsAlgCochain (IGRep R) (k + 1) dσq' :=
              isAlgCochain_coboundary (IGRep R) (IGRep_locallyFinite R) k hσq'_alg
            have hdσq'_ker : ∀ g, πQG R hLF (dσq' g) = (QGRep R hLF).zero := by
              intro g
              rw [← coboundary_map_equiv (IGRep R) (QGRep R hLF) (πQG R hLF) (πQG_zero R hLF)
                (πQG_add R hLF) (πQG_neg R hLF) (πQG_act R hLF)]
              have hπσ : (fun x => πQG R hLF (σq' x)) = q' := funext (fun x => πQG_val R hLF (q' x))
              rw [hπσ, hq'_coc g]
            let f' : Cochain G L (k + 1) := fun g => (dσq' g).1 G.one
            have hf'_alg : IsAlgCochain R (k + 1) f' :=
              isAlgCochain_map (IGRep R) R (fun φ : IG R => φ.1 G.one) rfl (fun _ _ => rfl) (fun _ _ => rfl) hdσq'_alg
            have hιf' : ∀ g, ιIG R hLF (f' g) = dσq' g := fun g => (ker_πQG R hLF (hdσq'_ker g)).symm
            have hf'_coc : IsCocycle R (k + 1) f' := by
              intro g
              apply ιIG_inj R hLF
              rw [ιIG_zero, ← coboundary_map_equiv R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                (ιIG_add R hLF) (ιIG_neg R hLF) (ιIG_act R hLF)]
              have heq : (fun x => ιIG R hLF (f' x)) = dσq' := funext hιf'
              rw [heq]
              exact coboundary_coboundary (IGRep R) k σq' g
            refine ⟨f', hf'_alg, hf'_coc, ?_⟩
            -- Show `f - f'` is a coboundary
            cases k with
            | zero =>
                let w : Cochain G (IG R) 0 := cochainSub (IGRep R) α σq'
                have hw_ker : ∀ g, πQG R hLF (w g) = (QGRep R hLF).zero := by
                  intro g
                  change πQG R hLF ((IGRep R).add (α g) ((IGRep R).neg (σq' g))) = _
                  rw [πQG_add, πQG_neg, πQG_val]
                  exact hq_sub g
                refine ⟨fun g => (w g).1 G.one, fun g => ιIG_inj R hLF ?_⟩
                have hmap := coboundary_map_equiv R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                  (ιIG_add R hLF) (ιIG_neg R hLF) (ιIG_act R hLF) 0 (fun x => (w x).1 G.one) g
                rw [← hmap]
                have heq : (fun x => ιIG R hLF ((w x).1 G.one)) = w :=
                  funext (fun x => (ker_πQG R hLF (hw_ker x)).symm)
                rw [heq]
                have hsub := coboundary_sub (IGRep R) 0 α σq' g
                rw [hsub, hα g]
                change (IGRep R).add (ιIG R hLF (f g)) ((IGRep R).neg (dσq' g)) = _
                rw [← hιf' g, ← ιIG_neg, ← ιIG_add]; rfl
            | succ m =>
                rcases hq_sub with ⟨γ, hγ⟩
                let σγ : Cochain G (IG R) m := fun g => (γ g).1
                let w : Cochain G (IG R) (m + 1) :=
                  cochainSub (IGRep R) (cochainSub (IGRep R) α (coboundary (IGRep R) m σγ)) σq'
                have hw_ker : ∀ g, πQG R hLF (w g) = (QGRep R hLF).zero := by
                  intro g
                  change πQG R hLF ((IGRep R).add ((IGRep R).add (α g) ((IGRep R).neg (coboundary (IGRep R) m σγ g)))
                    ((IGRep R).neg (σq' g))) = _
                  rw [πQG_add, πQG_add, πQG_neg, πQG_neg, πQG_val,
                    ← coboundary_map_equiv (IGRep R) (QGRep R hLF) (πQG R hLF) (πQG_zero R hLF)
                      (πQG_add R hLF) (πQG_neg R hLF) (πQG_act R hLF)]
                  have hπσ : (fun x => πQG R hLF (σγ x)) = γ := funext (fun x => πQG_val R hLF (γ x))
                  rw [hπσ, hγ g]
                  change (QGRep R hLF).add ((QGRep R hLF).add (q g)
                    ((QGRep R hLF).neg ((QGRep R hLF).add (q g) ((QGRep R hLF).neg (q' g)))))
                    ((QGRep R hLF).neg (q' g)) = (QGRep R hLF).zero
                  rw [gr_neg_add_distrib, gr_neg_neg, ← (QGRep R hLF).add_assoc (q g),
                    (QGRep R hLF).add_neg, (QGRep R hLF).zero_add, (QGRep R hLF).add_neg]
                refine ⟨fun g => (w g).1 G.one, fun g => ιIG_inj R hLF ?_⟩
                have hmap := coboundary_map_equiv R (IGRep R) (ιIG R hLF) (ιIG_zero R hLF)
                  (ιIG_add R hLF) (ιIG_neg R hLF) (ιIG_act R hLF) (m + 1) (fun x => (w x).1 G.one) g
                rw [← hmap]
                have heq : (fun x => ιIG R hLF ((w x).1 G.one)) = w :=
                  funext (fun x => (ker_πQG R hLF (hw_ker x)).symm)
                rw [heq]
                have hsub1 := coboundary_sub (IGRep R) (m + 1) (cochainSub (IGRep R) α (coboundary (IGRep R) m σγ)) σq' g
                have hsub2 := coboundary_sub (IGRep R) (m + 1) α (coboundary (IGRep R) m σγ) g
                rw [hsub1, hsub2, hα g, coboundary_coboundary, gr_neg_zero, gr_add_zero]
                change (IGRep R).add (ιIG R hLF (f g)) ((IGRep R).neg (dσq' g)) = _
                rw [← hιf' g, ← ιIG_neg, ← ιIG_add]; rfl
    exact fun L R hLF i => hind i L R hLF


/-! ### Section 3: Trivial Group, `GrpIso` Invariance, and Finite-Index Preservation -/

private lemma trivialGrp_stronglyAlgGood {K : Type} (F : KField K) (G : Grp)
    (hTriv : ∀ g : G.car, g = G.one) : IsStronglyAlgGood F G := by
  rw [stronglyAlgGood_iff_vanish_IG]
  intro L R _ i f hCoc
  let h : Cochain G (IG R) i := fun g => f (cons0 G.one g)
  refine ⟨h, fun g => ?_⟩
  have h0 := hCoc (cons0 G.one g)
  unfold coboundary at h0
  have hcons0 : cons0 G.one g ⟨0, Nat.zero_lt_succ (i + 1)⟩ = G.one := by simp [cons0]
  have hdropF : dropFirst (cons0 G.one g) = g := by funext k; simp [dropFirst, cons0]
  have hmul0 : mulFace ⟨0, Nat.zero_lt_succ i⟩ (cons0 G.one g) = cons0 G.one (dropFirst g) := by
    funext k; rw [hTriv (mulFace _ _ _), hTriv (cons0 _ _ _)]
  have hmulS : ∀ j : Fin i, mulFace ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (cons0 G.one g) = cons0 G.one (mulFace j g) := by
    intro j; funext k; rw [hTriv (mulFace _ _ _), hTriv (cons0 _ _ _)]
  have hdropL : dropLast (cons0 G.one g) = cons0 G.one (dropLast g) := by
    funext k; rw [hTriv (dropLast _ _), hTriv (cons0 _ _ _)]
  rw [hcons0, (IGRep R).act_one, hdropF,
    finSum_succ_first (IGRep R).zero (IGRep R).add (IGRep R).add_assoc (IGRep R).zero_add (gr_add_zero (IGRep R))] at h0
  have hneg : (IGRep R).add (f g) ((IGRep R).neg (coboundary (IGRep R) i h g)) = (IGRep R).zero := by
    unfold coboundary
    rw [hTriv (g ⟨0, Nat.zero_lt_succ i⟩), (IGRep R).act_one,
      gr_neg_add_distrib, gr_neg_add_distrib, finSum_gr_neg (IGRep R)]
    have ht1 : (IGRep R).neg (h (dropFirst g)) =
        signNeg (IGRep R).neg 1 (f (mulFace ⟨0, Nat.zero_lt_succ i⟩ (cons0 G.one g))) := by
      rw [hmul0]; rfl
    have ht2 : finSum (IGRep R).zero (IGRep R).add (fun j : Fin i =>
        (IGRep R).neg (signNeg (IGRep R).neg (j.1 + 1) (h (mulFace j g)))) =
        finSum (IGRep R).zero (IGRep R).add (fun j : Fin i =>
          signNeg (IGRep R).neg (j.1 + 1 + 1) (f (mulFace ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (cons0 G.one g)))) := by
      apply finSum_congr; intro j; rw [hmulS j, ← signNeg_succ_gr (IGRep R)]
    have ht3 : (IGRep R).neg (signNeg (IGRep R).neg (i + 1) (h (dropLast g))) =
        signNeg (IGRep R).neg (i + 2) (f (dropLast (cons0 G.one g))) := by
      rw [hdropL]; exact (signNeg_succ_gr (IGRep R) (i + 1) _).symm
    rw [ht1, ht2, ht3, ← (IGRep R).add_assoc]
    exact h0
  exact (gr_sub_eq_zero (IGRep R) (f g) (coboundary (IGRep R) i h g) hneg).symm

private lemma isRepFun_comap_iso {K : Type} (F : KField K) {G H : Grp} (e : GrpIso G H)
    {h : G.car → K} (hr : IsRepFun F G h) : IsRepFun F H (fun y => h (e.invFun y)) := by
  rcases hr with ⟨d, u, c, hu⟩
  refine ⟨d, fun j y => u j (e.invFun y), fun y j => c (e.invFun y) j, fun g x => ?_⟩
  dsimp only; rw [grpIso_inv_mul e, hu]

private lemma stronglyAlgGood_of_iso {K : Type} (F : KField K) {G H : Grp} (e : GrpIso G H)
    (hGood : IsStronglyAlgGood F H) : IsStronglyAlgGood F G := by
  rw [stronglyAlgGood_iff_vanish_IG] at hGood ⊢
  intro L R hLF i f hCoc
  let RH : GRep F H L := {
    zero := R.zero, add := R.add, neg := R.neg, smul := R.smul,
    act := fun y l => R.act (e.invFun y) l,
    add_assoc := R.add_assoc, zero_add := R.zero_add, add_comm := R.add_comm, add_neg := R.add_neg,
    smul_add := R.smul_add, add_smul := R.add_smul, mul_smul := R.mul_smul, one_smul := R.one_smul,
    act_one := fun l => by rw [grpIso_invFun_one e, R.act_one],
    act_mul := fun a b l => by rw [grpIso_inv_mul e, R.act_mul],
    act_add := fun a x y => R.act_add _ x y,
    act_smul := fun a c x => R.act_smul _ c x
  }
  have hLF_H : IsLocallyFinite RH := by
    intro l
    rcases hLF l with ⟨d, b, h1, h2⟩
    exact ⟨d, b, h1, fun y j => h2 (e.invFun y) j⟩
  let toH : IG R → IG RH := fun φ => ⟨fun y => φ.1 (e.invFun y), by
    rcases φ.2 with ⟨m, v, h, hr, hφ⟩
    exact ⟨m, v, fun j y => h j (e.invFun y), fun j => isRepFun_comap_iso F e (hr j),
      fun y => hφ (e.invFun y)⟩⟩
  let toG : IG RH → IG R := fun ψ => ⟨fun x => ψ.1 (e.toFun x), by
    rcases ψ.2 with ⟨m, v, h, hr, hψ⟩
    let eInv : GrpIso H G := ⟨e.invFun, e.toFun, grpIso_inv_mul e, e.right_inv, e.left_inv⟩
    exact ⟨m, v, fun j x => h j (e.toFun x), fun j => isRepFun_comap_iso F eInv (hr j),
      fun x => hψ (e.toFun x)⟩⟩
  have htoG_toH : ∀ φ, toG (toH φ) = φ := fun φ => igExt (fun x => by
    change φ.1 (e.invFun (e.toFun x)) = φ.1 x; rw [e.left_inv])
  let fH : Cochain H (IG RH) (i + 1) := fun y => toH (f (fun k => e.invFun (y k)))
  have hfH_coc : IsCocycle (IGRep RH) (i + 1) fH := by
    intro y
    have h1 := congrArg toH (hCoc (fun k => e.invFun (y k)))
    have hcb : coboundary (IGRep RH) (i + 1) fH y = toH (coboundary (IGRep R) (i + 1) f (fun k => e.invFun (y k))) := by
      apply igExt; intro x
      unfold coboundary fH
      have hsn1 : ∀ (a : Nat) (u : IG RH), (signNeg (IGRep RH).neg a u).1 x = signNeg R.neg a (u.1 x) := by
        intro a u; unfold signNeg; split <;> rfl
      have hsn2 : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 (e.invFun x) = signNeg R.neg a (u.1 (e.invFun x)) := by
        intro a u; unfold signNeg; split <;> rfl
      change R.add (R.add ((f (fun k => e.invFun (dropFirst y k))).1 (e.invFun (H.mul x (y ⟨0, Nat.zero_lt_succ (i + 1)⟩))))
        ((finSum (IGRep RH).zero (IGRep RH).add (fun j : Fin (i + 1) =>
          signNeg (IGRep RH).neg (j.1 + 1) (toH (f (fun k => e.invFun (mulFace j y k)))))).1 x))
        ((signNeg (IGRep RH).neg (i + 2) (toH (f (fun k => e.invFun (dropLast y k))))).1 x) =
        R.add (R.add ((f (dropFirst (fun k => e.invFun (y k)))).1 (G.mul (e.invFun x) (e.invFun (y ⟨0, Nat.zero_lt_succ (i + 1)⟩))))
        ((finSum (IGRep R).zero (IGRep R).add (fun j : Fin (i + 1) =>
          signNeg (IGRep R).neg (j.1 + 1) (f (mulFace j (fun k => e.invFun (y k)))))).1 (e.invFun x)))
        ((signNeg (IGRep R).neg (i + 2) (f (dropLast (fun k => e.invFun (y k))))).1 (e.invFun x))
      rw [hsn1, hsn2, finSum_hom (IGRep RH).zero (IGRep RH).add R.zero R.add (fun u : IG RH => u.1 x) rfl (fun _ _ => rfl),
        finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 (e.invFun x)) rfl (fun _ _ => rfl),
        grpIso_inv_mul e]
      congr 1; congr 1
      apply finSum_congr; intro j
      rw [hsn1, hsn2]
      congr 1
      have hmf : (fun k => e.invFun (mulFace j y k)) = mulFace j (fun k => e.invFun (y k)) := by
        funext k; unfold mulFace
        by_cases hk1 : k.1 < j.1
        · simp [hk1]
        · by_cases hk2 : k.1 = j.1
          · simp [hk2, grpIso_inv_mul e]
          · simp [hk1, hk2]
      rw [hmf]
    rw [hcb, h1]; exact igExt (fun _ => rfl)
  rcases hGood L RH hLF_H i fH hfH_coc with ⟨uH, huH⟩
  refine ⟨fun x => toG (uH (fun k => e.toFun (x k))), fun x => ?_⟩
  have h1 := congrArg toG (huH (fun k => e.toFun (x k)))
  have hcb : coboundary (IGRep R) i (fun g => toG (uH (fun k => e.toFun (g k)))) x =
      toG (coboundary (IGRep RH) i uH (fun k => e.toFun (x k))) := by
    apply igExt; intro z
    unfold coboundary
    have hsn1 : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 z = signNeg R.neg a (u.1 z) := by
      intro a u; unfold signNeg; split <;> rfl
    have hsn2 : ∀ (a : Nat) (u : IG RH), (signNeg (IGRep RH).neg a u).1 (e.toFun z) = signNeg R.neg a (u.1 (e.toFun z)) := by
      intro a u; unfold signNeg; split <;> rfl
    change R.add (R.add ((uH (fun k => e.toFun (dropFirst x k))).1 (e.toFun (G.mul z (x ⟨0, Nat.zero_lt_succ i⟩))))
      ((finSum (IGRep R).zero (IGRep R).add (fun j : Fin i =>
        signNeg (IGRep R).neg (j.1 + 1) (toG (uH (fun k => e.toFun (mulFace j x k)))))).1 z))
      ((signNeg (IGRep R).neg (i + 1) (toG (uH (fun k => e.toFun (dropLast x k))))).1 z) =
      R.add (R.add ((uH (dropFirst (fun k => e.toFun (x k)))).1 (H.mul (e.toFun z) (e.toFun (x ⟨0, Nat.zero_lt_succ i⟩))))
      ((finSum (IGRep RH).zero (IGRep RH).add (fun j : Fin i =>
        signNeg (IGRep RH).neg (j.1 + 1) (uH (mulFace j (fun k => e.toFun (x k)))))).1 (e.toFun z)))
      ((signNeg (IGRep RH).neg (i + 1) (uH (dropLast (fun k => e.toFun (x k))))).1 (e.toFun z))
    rw [hsn1, hsn2, finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 z) rfl (fun _ _ => rfl),
      finSum_hom (IGRep RH).zero (IGRep RH).add R.zero R.add (fun u : IG RH => u.1 (e.toFun z)) rfl (fun _ _ => rfl),
      e.map_mul]
    congr 1; congr 1
    apply finSum_congr; intro j
    rw [hsn1, hsn2]
    congr 1
    have hmf : (fun k => e.toFun (mulFace j x k)) = mulFace j (fun k => e.toFun (x k)) := by
      funext k; unfold mulFace
      by_cases hk1 : k.1 < j.1
      · simp [hk1]
      · by_cases hk2 : k.1 = j.1
        · simp [hk2, e.map_mul]
        · simp [hk1, hk2]
    rw [hmf]
  rw [hcb, h1]
  have hf_eq : fH (fun k => e.toFun (x k)) = toH (f x) := by
    dsimp [fH]
    congr 2; funext k; exact e.left_inv (x k)
  rw [hf_eq, htoG_toH]

/-! ### Finite-Index Preservation via Shapiro Prism Homotopy -/

private lemma isRepFun_restrict_subgrp {K : Type} (F : KField K) {G : Grp} (H : Subgrp G)
    {h : G.car → K} (hr : IsRepFun F G h) :
    IsRepFun F (SubgrpGrp H) (fun x => h x.1) := by
  rcases hr with ⟨d, u, c, hu⟩
  exact ⟨d, fun j x => u j x.1, fun g j => c g.1 j, fun g x => hu g.1 x.1⟩

private def prismVec {α : Type} {n : Nat} (j : Fin (n + 1)) (z w : Fin (n + 1) → α) :
    Fin (n + 2) → α :=
  fun k => if hk : k.1 ≤ j.1 then z ⟨k.1, by omega⟩ else w ⟨k.1 - 1, by omega⟩

private lemma prism_face_lt {α : Type} {n : Nat} (j : Fin (n + 2)) (i : Fin (n + 1)) (hij : i.1 < j.1)
    (z w : Fin (n + 2) → α) :
    (fun k : Fin (n + 2) => prismVec j z w (omitFin ⟨i.1, by omega⟩ k)) =
      prismVec ⟨j.1 - 1, by omega⟩ (fun r => z (omitFin ⟨i.1, by omega⟩ r))
        (fun r => w (omitFin ⟨i.1, by omega⟩ r)) := by
  funext k
  unfold prismVec omitFin
  by_cases hk1 : k.1 < i.1
  · have h2 : k.1 ≤ j.1 := by omega
    have h3 : k.1 ≤ j.1 - 1 := by omega
    simp [hk1, h2, h3]
  · by_cases hk2 : k.1 ≤ j.1 - 1
    · have h3 : k.1 + 1 ≤ j.1 := by omega
      simp [hk1, hk2, h3]
    · have h3 : ¬ (k.1 + 1 ≤ j.1) := by omega
      have h4 : ¬ (k.1 - 1 < i.1) := by omega
      have hsub : k.1 - 1 + 1 = k.1 := by omega
      simp only [hk1, hk2, h3, h4, dite_false, ite_false, Nat.add_sub_cancel]
      exact congrArg w (Fin.ext hsub.symm)

private lemma prism_face_gt {α : Type} {n : Nat} (j : Fin (n + 2)) (i : Fin (n + 2)) (hij : j.1 < i.1)
    (z w : Fin (n + 2) → α) :
    (fun k : Fin (n + 2) => prismVec j z w (omitFin ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ k)) =
      prismVec ⟨j.1, by omega⟩ (fun r => z (omitFin i r)) (fun r => w (omitFin i r)) := by
  funext k
  unfold prismVec omitFin
  by_cases hk1 : k.1 ≤ j.1
  · have h2 : k.1 < i.1 + 1 := by omega
    have h3 : k.1 < i.1 := by omega
    simp [hk1, h2, h3]
  · by_cases hk2 : k.1 < i.1 + 1
    · have h3 : k.1 - 1 < i.1 := by omega
      simp [hk1, hk2, h3]
    · have h3 : ¬ (k.1 + 1 ≤ j.1) := by omega
      have h4 : ¬ (k.1 - 1 < i.1) := by omega
      have hsub : k.1 - 1 + 1 = k.1 := by omega
      simp only [hk1, hk2, h3, h4, dite_false, ite_false, Nat.add_sub_cancel]
      exact congrArg w (Fin.ext hsub.symm)

private lemma prism_face_diag {α : Type} {n : Nat} (j : Fin (n + 1)) (z w : Fin (n + 2) → α) :
    (fun k : Fin (n + 2) => prismVec ⟨j.1, Nat.lt_succ_of_lt j.2⟩ z w (omitFin ⟨j.1 + 1, by omega⟩ k)) =
    (fun k : Fin (n + 2) => prismVec ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ z w (omitFin ⟨j.1 + 1, by omega⟩ k)) := by
  funext k
  unfold prismVec omitFin
  by_cases hk : k.1 < j.1 + 1
  · have h1 : k.1 ≤ j.1 := by omega
    have h2 : k.1 ≤ j.1 + 1 := by omega
    simp [hk, h1, h2]
  · have h1 : ¬ (k.1 + 1 ≤ j.1) := by omega
    have h2 : ¬ (k.1 + 1 ≤ j.1 + 1) := by omega
    simp [hk, h1, h2]

private lemma prism_face_zero {α : Type} {n : Nat} (z w : Fin (n + 2) → α) :
    (fun k : Fin (n + 2) => prismVec ⟨0, Nat.zero_lt_succ (n + 1)⟩ z w (omitFin ⟨0, Nat.zero_lt_succ (n + 2)⟩ k)) = w := by
  funext k
  unfold prismVec omitFin
  have h1 : ¬ (k.1 < 0) := Nat.not_lt_zero k.1
  have h2 : ¬ (k.1 + 1 ≤ 0) := by omega
  simp [h1, h2]

private lemma prism_face_last {α : Type} {n : Nat} (z w : Fin (n + 2) → α) :
    (fun k : Fin (n + 2) => prismVec ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ z w
      (omitFin ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ k)) = z := by
  funext k
  unfold prismVec omitFin
  have h1 : k.1 < n + 2 := k.2
  have h2 : k.1 ≤ n + 1 := by omega
  simp [h1, h2]

private lemma prism_homotopy_identity {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (n : Nat) (Φ : (Fin (n + 2) → G.car) → M)
    (hCoc : ∀ x, homCoboundary R (n + 1) Φ x = R.zero)
    (z w : Fin (n + 2) → G.car) :
    R.add (Φ w) (R.neg (Φ z)) =
      finSum R.zero R.add (fun i : Fin (n + 2) =>
        signNeg R.neg i.1 (finSum R.zero R.add (fun j : Fin (n + 1) =>
          signNeg R.neg j.1 (Φ (prismVec j (fun r => z (omitFin i r)) (fun r => w (omitFin i r))))))) := by
  -- Sum over `j : Fin (n + 2)` of `(-1)^j * (homCoboundary Φ (prismVec j z w)) = 0`
  have h0 : finSum R.zero R.add (fun j : Fin (n + 2) =>
      signNeg R.neg j.1 (homCoboundary R (n + 1) Φ (prismVec j z w))) = R.zero :=
    finSum_gr_zero R _ (fun j => by rw [hCoc, signNeg_zero_gr])
  unfold homCoboundary at h0
  have h0' : finSum R.zero R.add (fun j : Fin (n + 2) =>
      finSum R.zero R.add (fun i : Fin (n + 3) =>
        signNeg R.neg (j.1 + i.1) (Φ (fun k => prismVec j z w (omitFin i k))))) = R.zero := by
    have hcongr : finSum R.zero R.add (fun j : Fin (n + 2) =>
        finSum R.zero R.add (fun i : Fin (n + 3) =>
          signNeg R.neg (j.1 + i.1) (Φ (fun k => prismVec j z w (omitFin i k))))) =
        finSum R.zero R.add (fun j : Fin (n + 2) =>
          signNeg R.neg j.1 (finSum R.zero R.add (fun i : Fin (n + 3) =>
            signNeg R.neg i.1 (Φ (fun k => prismVec j z w (omitFin i k)))))) := by
      apply finSum_congr; intro j
      rw [finSum_hom R.zero R.add R.zero R.add (signNeg R.neg j.1)
        (signNeg_zero_gr R j.1) (signNeg_add_distrib_gr R j.1)]
      apply finSum_congr; intro i
      exact (signNeg_add_gr R j.1 i.1 _).symm
    exact hcongr.trans h0
  let T : Fin (n + 2) → Fin (n + 3) → M :=
    fun j i => signNeg R.neg (j.1 + i.1) (Φ (fun k => prismVec j z w (omitFin i k)))
  -- Split each inner sum `i : Fin (n + 3)` into:
  -- (A) `i = j` or `i = j + 1` (telescopes to `Φ w - Φ z`!)
  -- (B) `i < j` or `j + 1 < i` (equals the prism coboundary!)
  have hsplit : ∀ j : Fin (n + 2),
      finSum R.zero R.add (fun i : Fin (n + 3) => T j i) =
      R.add
        (R.add (T j ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (T j ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
        (R.add
          (finSum R.zero R.add (fun i : Fin (n + 3) => if i.1 < j.1 then T j i else R.zero))
          (finSum R.zero R.add (fun i : Fin (n + 3) => if j.1 + 1 < i.1 then T j i else R.zero))) := by
    intro j
    have hpart : ∀ i : Fin (n + 3),
        T j i = R.add
          (R.add (if i.1 = j.1 then T j i else R.zero) (if i.1 = j.1 + 1 then T j i else R.zero))
          (R.add (if i.1 < j.1 then T j i else R.zero) (if j.1 + 1 < i.1 then T j i else R.zero)) := by
      intro i
      by_cases h1 : i.1 < j.1
      · have h2 : ¬ (i.1 = j.1) := by omega
        have h3 : ¬ (i.1 = j.1 + 1) := by omega
        have h4 : ¬ (j.1 + 1 < i.1) := by omega
        simp only [h1, h2, h3, h4, ite_true, ite_false, R.zero_add, gr_add_zero]
      · by_cases h2 : i.1 = j.1
        · have h3 : ¬ (i.1 = j.1 + 1) := by omega
          have h4 : ¬ (j.1 + 1 < i.1) := by omega
          rw [if_pos h2, if_neg h3, if_neg h1, if_neg h4, gr_add_zero, gr_add_zero, gr_add_zero]
        · by_cases h3 : i.1 = j.1 + 1
          · have h4 : ¬ (j.1 + 1 < i.1) := by omega
            rw [if_neg h2, if_pos h3, if_neg h1, if_neg h4, R.zero_add, R.zero_add, gr_add_zero]
          · have h4 : j.1 + 1 < i.1 := by omega
            simp only [h1, h2, h3, h4, ite_true, ite_false, R.zero_add]
    rw [finSum_congr R.zero R.add _ _ hpart, finSum_gr_add R, finSum_gr_add R, finSum_gr_add R]
    congr 1
    congr 1
    · rw [finSum_single_ab R.zero R.add R.zero_add (gr_add_zero R) ⟨j.1, Nat.lt_succ_of_lt j.2⟩]
      · simp
      · intro i hi
        have hne : i.1 ≠ j.1 := fun h => hi (Fin.ext h)
        simp [hne]
    · rw [finSum_single_ab R.zero R.add R.zero_add (gr_add_zero R) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩]
      · simp
      · intro i hi
        have hne : i.1 ≠ j.1 + 1 := fun h => hi (Fin.ext h)
        simp [hne]
  rw [finSum_congr R.zero R.add _ _ hsplit, finSum_gr_add R] at h0'
  -- Compute the telescoping diagonal sum: `∑_{j : Fin (n+2)} (T j j + T j (j+1)) = Φ w - Φ z`
  have htele : finSum R.zero R.add (fun j : Fin (n + 2) =>
      R.add (T j ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (T j ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) =
      R.add (Φ w) (R.neg (Φ z)) := by
    let D : Fin (n + 3) → M := fun k =>
      if hk : k.1 = 0 then Φ w
      else if hk2 : k.1 = n + 2 then Φ z
      else Φ (fun r => prismVec ⟨k.1 - 1, by omega⟩ z w (omitFin k r))
    have hD_step : ∀ j : Fin (n + 2),
        R.add (T j ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (T j ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) =
        R.add (D ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (R.neg (D ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
      intro j
      have heven : ∀ (a : Nat) (x : M), signNeg R.neg (a + a) x = x := by
        intro a x; unfold signNeg; have : (a + a) % 2 = 0 := by omega
        simp [this]
      have hodd : ∀ (a : Nat) (x : M), signNeg R.neg (a + (a + 1)) x = R.neg x := by
        intro a x; unfold signNeg; have : (a + (a + 1)) % 2 ≠ 0 := by omega
        simp [this]
      dsimp [T]
      rw [heven, hodd]
      congr 1
      · dsimp [D]
        by_cases hj0 : j.1 = 0
        · have hj : j = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hj0
          subst hj
          exact congrArg Φ (prism_face_zero z w)
        · have hjn : ¬ (j.1 = n + 2) := by omega
          rw [if_neg hj0, if_neg hjn]
          have hjm1 : j.1 - 1 < n + 1 := by omega
          have hdiag := prism_face_diag ⟨j.1 - 1, hjm1⟩ z w
          have hjeq : (⟨j.1 - 1 + 1, Nat.succ_lt_succ hjm1⟩ : Fin (n + 2)) = j := Fin.ext (show j.1 - 1 + 1 = j.1 by omega)
          have hjeq2 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n + 3)) = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext (show j.1 - 1 + 1 = j.1 by omega)
          rw [hjeq, hjeq2] at hdiag
          exact congrArg Φ hdiag.symm
      · congr 1
        dsimp [D]
        by_cases hjn : j.1 + 1 = n + 2
        · have hj : j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext (show j.1 = n + 1 by omega)
          subst hj
          rw [if_pos rfl]
          exact congrArg Φ (prism_face_last z w)
        · rw [if_neg hjn]
    rw [finSum_congr R.zero R.add _ _ hD_step]
    -- General telescoping sum: `∑_{j : Fin m} (D j - D (j+1)) = D 0 - D m`
    have htel : ∀ (m : Nat) (A : Fin (m + 1) → M),
        finSum R.zero R.add (fun j : Fin m =>
          R.add (A ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (R.neg (A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))) =
        R.add (A ⟨0, Nat.zero_lt_succ m⟩) (R.neg (A ⟨m, Nat.lt_succ_self m⟩)) := by
      intro m
      induction m with
      | zero => intro A; simp [finSum, R.add_neg]
      | succ k ih =>
          intro A
          change R.add (finSum R.zero R.add (fun j : Fin k =>
            R.add (A ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.2)⟩)
                  (R.neg (A ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.2)⟩))))
            (R.add (A ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
                   (R.neg (A ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))) = _
          rw [ih (fun j => A ⟨j.1, Nat.lt_succ_of_lt j.2⟩)]
          rw [R.add_assoc, ← R.add_assoc (R.neg (A ⟨k, _⟩)), gr_neg_add, R.zero_add]
    rw [htel (n + 2) D]
    dsimp [D]
    simp
  -- Compute the off-diagonal sum and match it with the RHS
  have hoff : finSum R.zero R.add (fun j : Fin (n + 2) =>
      R.add
        (finSum R.zero R.add (fun i : Fin (n + 3) => if i.1 < j.1 then T j i else R.zero))
        (finSum R.zero R.add (fun i : Fin (n + 3) => if j.1 + 1 < i.1 then T j i else R.zero))) =
      R.neg (finSum R.zero R.add (fun i : Fin (n + 2) =>
        signNeg R.neg i.1 (finSum R.zero R.add (fun j : Fin (n + 1) =>
          signNeg R.neg j.1 (Φ (prismVec j (fun r => z (omitFin i r)) (fun r => w (omitFin i r)))))))) := by
    rw [finSum_gr_add R]
    -- Part 1: `i < j`, so `j ≥ 1` (`j = j' + 1`) and `i < n + 1`
    have hP1 : finSum R.zero R.add (fun j : Fin (n + 2) =>
        finSum R.zero R.add (fun i : Fin (n + 3) => if i.1 < j.1 then T j i else R.zero)) =
        finSum R.zero R.add (fun i : Fin (n + 2) =>
          finSum R.zero R.add (fun j : Fin (n + 1) =>
            if i.1 ≤ j.1 then
              signNeg R.neg (i.1 + j.1 + 1) (Φ (prismVec j (fun r => z (omitFin i r)) (fun r => w (omitFin i r))))
            else R.zero)) := by
      rw [finSum_succ_first R.zero R.add R.add_assoc R.zero_add (gr_add_zero R)]
      have hz0 : finSum R.zero R.add (fun i : Fin (n + 3) => if i.1 < 0 then T ⟨0, Nat.zero_lt_succ (n + 1)⟩ i else R.zero) = R.zero :=
        finSum_gr_zero R _ (fun i => by simp)
      rw [hz0, R.zero_add, finSum_gr_swap R]
      change R.add (finSum R.zero R.add (fun i : Fin (n + 2) => _)) _ = _
      have hzlast : finSum R.zero R.add (fun j : Fin (n + 1) =>
          if n + 2 < j.1 + 1 then T ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ else R.zero) = R.zero :=
        finSum_gr_zero R _ (fun j => if_neg (by omega))
      dsimp only
      rw [hzlast, gr_add_zero]
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      by_cases hij : i.1 ≤ j.1
      · have hlt : i.1 < j.1 + 1 := by omega
        simp only [hij, hlt, ite_true]
        dsimp [T]
        have hdeg : j.1 + 1 + i.1 = i.1 + j.1 + 1 := by omega
        rw [hdeg]
        congr 1
        have hpf := prism_face_lt ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨i.1, by omega⟩ hlt z w
        have hsub : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (show j.1 + 1 - 1 = j.1 by omega)
        rw [hsub] at hpf
        exact congrArg Φ hpf
      · have hlt : ¬ (i.1 < j.1 + 1) := by omega
        simp [hij, hlt]
    -- Part 2: `j + 1 < i`, so `j < n + 1` and `i = i' + 1`
    have hP2 : finSum R.zero R.add (fun j : Fin (n + 2) =>
        finSum R.zero R.add (fun i : Fin (n + 3) => if j.1 + 1 < i.1 then T j i else R.zero)) =
        finSum R.zero R.add (fun i : Fin (n + 2) =>
          finSum R.zero R.add (fun j : Fin (n + 1) =>
            if j.1 < i.1 then
              signNeg R.neg (i.1 + j.1 + 1) (Φ (prismVec j (fun r => z (omitFin i r)) (fun r => w (omitFin i r))))
            else R.zero)) := by
      change R.add (finSum R.zero R.add (fun j : Fin (n + 1) => _)) _ = _
      have hzlast : finSum R.zero R.add (fun i : Fin (n + 3) =>
          if n + 1 + 1 < i.1 then T ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i else R.zero) = R.zero :=
        finSum_gr_zero R _ (fun i => if_neg (by omega))
      dsimp only
      rw [hzlast, gr_add_zero, finSum_gr_swap R]
      rw [finSum_succ_first R.zero R.add R.add_assoc R.zero_add (gr_add_zero R)]
      have hz0 : finSum R.zero R.add (fun j : Fin (n + 1) =>
          if j.1 + 1 < 0 then T ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ⟨0, Nat.zero_lt_succ (n + 2)⟩ else R.zero) = R.zero :=
        finSum_gr_zero R _ (fun j => by simp)
      rw [hz0, R.zero_add]
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      by_cases hij : j.1 < i.1
      · have hlt : j.1 + 1 < i.1 + 1 := by omega
        simp only [hij, hlt, ite_true]
        dsimp [T]
        have hdeg : j.1 + (i.1 + 1) = i.1 + j.1 + 1 := by omega
        rw [hdeg]
        congr 1
        have hpf := prism_face_gt ⟨j.1, Nat.lt_succ_of_lt j.2⟩ i hij z w
        exact congrArg Φ hpf
      · have hlt : ¬ (j.1 + 1 < i.1 + 1) := by omega
        simp [hij, hlt]
    rw [hP1, hP2, ← finSum_gr_add R, finSum_gr_neg R]
    apply finSum_congr; intro i
    rw [← finSum_gr_add R, finSum_hom R.zero R.add R.zero R.add (signNeg R.neg i.1)
      (signNeg_zero_gr R i.1) (signNeg_add_distrib_gr R i.1), finSum_gr_neg R]
    apply finSum_congr; intro j
    rw [signNeg_add_gr R, ← signNeg_succ_gr R]
    by_cases hij : i.1 ≤ j.1
    · have hnot : ¬ (j.1 < i.1) := by omega
      simp [hij, hnot, gr_add_zero]
    · have hlt : j.1 < i.1 := by omega
      simp [hij, hlt, R.zero_add]
  rw [htele, hoff] at h0'
  exact gr_sub_eq_zero R _ _ h0'

private noncomputable def firstIdx : (n : Nat) → (P : Fin n → Prop) → (∃ k : Fin n, P k) → Fin n
  | 0, _, h => False.elim (let ⟨k, _⟩ := h; Fin.elim0 k)
  | n + 1, P, h =>
      @dite _ (P ⟨0, Nat.zero_lt_succ n⟩) (Classical.propDecidable _) (fun _ => ⟨0, Nat.zero_lt_succ n⟩) (fun h0 =>
        let idx := firstIdx n (fun k => P ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) (by
          rcases h with ⟨k, hk⟩
          by_cases hk0 : k.1 = 0
          · exact False.elim (h0 (by have : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hk0; rwa [← this]))
          · refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
            have heq : (⟨k.1 - 1 + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (n + 1)) = k := Fin.ext (show k.1 - 1 + 1 = k.1 by omega)
            rwa [heq])
        ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩)


private lemma firstIdx_spec : ∀ (n : Nat) (P : Fin n → Prop) (h : ∃ k : Fin n, P k), P (firstIdx n P h)
  | 0, _, h => False.elim (let ⟨k, _⟩ := h; Fin.elim0 k)
  | n + 1, P, h => by
      dsimp only [firstIdx]
      split
      · assumption
      · exact firstIdx_spec n (fun k => P ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) _

private lemma firstIdx_congr : ∀ (n : Nat) (P Q : Fin n → Prop) (hP : ∃ k, P k) (hQ : ∃ k, Q k),
    (∀ k, P k ↔ Q k) → firstIdx n P hP = firstIdx n Q hQ
  | 0, _, _, hP, _, _ => False.elim (let ⟨k, _⟩ := hP; Fin.elim0 k)
  | n + 1, P, Q, hP, hQ, hiff => by
      dsimp only [firstIdx]
      split
      · rename_i h0
        rw [dif_pos ((hiff _).mp h0)]
      · rename_i h0
        rw [dif_neg (fun h => h0 ((hiff _).mpr h))]
        exact Fin.ext (congrArg (fun a : Fin n => a.1 + 1)
          (firstIdx_congr n _ _ _ _ (fun k => hiff _)))

private lemma stronglyAlgGood_of_finiteIndex {K : Type} (F : KField K) {G : Grp} (H : Subgrp G)
    (hFin : FiniteIndex H) (hGoodH : IsStronglyAlgGood F (SubgrpGrp H)) :
    IsStronglyAlgGood F G := by
  rw [stronglyAlgGood_iff_vanish_IG] at hGoodH ⊢
  rcases hFin with ⟨m, rep, hrep⟩
  let cosetIdx : G.car → Fin m := fun x =>
    firstIdx m (fun k => H.mem (G.mul x (G.inv (rep k)))) (hrep x)
  have hcosetMem : ∀ x : G.car, H.mem (G.mul x (G.inv (rep (cosetIdx x)))) :=
    fun x => firstIdx_spec m (fun k => H.mem (G.mul x (G.inv (rep k)))) (hrep x)
  have hcosetIdx_left : ∀ (h : (SubgrpGrp H).car) (x : G.car),
      cosetIdx (G.mul h.1 x) = cosetIdx x := by
    intro h x
    apply firstIdx_congr
    intro k
    constructor
    · intro hm
      have h1 := H.mul_mem (H.inv_mem h.2) hm
      rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul] at h1
      exact h1
    · intro hm
      rw [G.mul_assoc]
      exact H.mul_mem h.2 hm
  let cosetH : G.car → (SubgrpGrp H).car := fun x =>
    ⟨G.mul x (G.inv (rep (cosetIdx x))), hcosetMem x⟩
  have hcosetH_left : ∀ (h : (SubgrpGrp H).car) (x : G.car),
      cosetH (G.mul h.1 x) = (SubgrpGrp H).mul h (cosetH x) := by
    intro h x
    apply Subtype.ext
    change G.mul (G.mul h.1 x) (G.inv (rep (cosetIdx (G.mul h.1 x)))) =
      G.mul h.1 (G.mul x (G.inv (rep (cosetIdx x))))
    rw [hcosetIdx_left h x, G.mul_assoc]
  intro L R hLF i f hCoc
  let RH : GRep F (SubgrpGrp H) L := {
    zero := R.zero, add := R.add, neg := R.neg, smul := R.smul,
    act := fun h l => R.act h.1 l,
    add_assoc := R.add_assoc, zero_add := R.zero_add, add_comm := R.add_comm, add_neg := R.add_neg,
    smul_add := R.smul_add, add_smul := R.add_smul, mul_smul := R.mul_smul, one_smul := R.one_smul,
    act_one := R.act_one, act_mul := fun a b l => R.act_mul a.1 b.1 l,
    act_add := fun a x y => R.act_add a.1 x y, act_smul := fun a c x => R.act_smul a.1 c x
  }
  have hLF_H : IsLocallyFinite RH := by
    intro l; rcases hLF l with ⟨d, b, h1, h2⟩; exact ⟨d, b, h1, fun h j => h2 h.1 j⟩
  -- Step 1: Convert `f` to `G`-equivariant homogeneous cocycle `F_hom`
  let Fhom : (Fin (i + 2) → G.car) → IG R := toHom (IGRep R) f
  have hFhom_eq : IsEquiv (IGRep R) Fhom := toHom_isEquiv (IGRep R) f
  have hFhom_coc : ∀ x, homCoboundary (IGRep R) (i + 1) Fhom x = (IGRep R).zero := by
    intro x
    have h1 := toHom_fromHom (IGRep R) (homCoboundary (IGRep R) (i + 1) Fhom)
      (homCoboundary_isEquiv (IGRep R) Fhom hFhom_eq)
    rw [← h1]
    have h2 : fromHom (homCoboundary (IGRep R) (i + 1) Fhom) = fun _ => (IGRep R).zero := by
      funext g
      rw [fromHom_homCoboundary (IGRep R) Fhom hFhom_eq g, fromHom_toHom, hCoc g]
    rw [h2]
    unfold toHom
    exact gr_act_zero (IGRep R) _
  -- Step 2: Restrict `Fhom` to `H` as an `H`-equivariant homogeneous cocycle in `IG RH`
  let resIG : IG R → IG RH := fun φ => ⟨fun h => φ.1 h.1, by
    rcases φ.2 with ⟨d, v, u, hr, hφ⟩
    exact ⟨d, v, fun j h => u j h.1, fun j => isRepFun_restrict_subgrp F H (hr j), fun h => hφ h.1⟩⟩
  let FH : (Fin (i + 2) → (SubgrpGrp H).car) → IG RH := fun h => resIG (Fhom (fun k => (h k).1))
  have hFH_eq : IsEquiv (IGRep RH) FH := by
    intro h0 h
    apply igExt; intro x
    change (Fhom (fun k => G.mul h0.1 (h k).1)).1 x.1 = (Fhom (fun k => (h k).1)).1 (G.mul x.1 h0.1)
    rw [hFhom_eq h0.1 (fun k => (h k).1)]
    rfl
  have hFH_coc : ∀ h, homCoboundary (IGRep RH) (i + 1) FH h = (IGRep RH).zero := by
    intro h
    apply igExt; intro x
    have h1 := congrArg (fun u : IG R => u.1 x.1) (hFhom_coc (fun k => (h k).1))
    unfold homCoboundary at h1 ⊢
    have hsn1 : ∀ (a : Nat) (u : IG RH), (signNeg (IGRep RH).neg a u).1 x = signNeg R.neg a (u.1 x) := by
      intro a u; unfold signNeg; split <;> rfl
    have hsn2 : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 x.1 = signNeg R.neg a (u.1 x.1) := by
      intro a u; unfold signNeg; split <;> rfl
    rw [finSum_hom (IGRep RH).zero (IGRep RH).add R.zero R.add (fun u : IG RH => u.1 x) rfl (fun _ _ => rfl)]
    rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 x.1) rfl (fun _ _ => rfl)] at h1
    have hcongr : finSum R.zero R.add (fun j : Fin (i + 3) => (signNeg (IGRep RH).neg j.1 (FH (fun k => h (omitFin j k)))).1 x) =
        finSum R.zero R.add (fun j : Fin (i + 3) => (signNeg (IGRep R).neg j.1 (Fhom (fun k => (h (omitFin j k)).1))).1 x.1) := by
      apply finSum_congr; intro j; rw [hsn1, hsn2]
    exact hcongr.trans h1
  -- Step 3: By `hGoodH`, `fromHom FH` is a coboundary `d uH`, so `FH = homCoboundary UH`
  have hfromFH_coc : IsCocycle (IGRep RH) (i + 1) (fromHom FH) := by
    intro h
    rw [← fromHom_homCoboundary (IGRep RH) FH hFH_eq h]
    exact hFH_coc (prefixVec h)
  rcases hGoodH L RH hLF_H i (fromHom FH) hfromFH_coc with ⟨uH, huH⟩
  let UH : (Fin (i + 1) → (SubgrpGrp H).car) → IG RH := toHom (IGRep RH) uH
  have hUH_eq : IsEquiv (IGRep RH) UH := toHom_isEquiv (IGRep RH) uH
  have hUH_cob : ∀ h, homCoboundary (IGRep RH) i UH h = FH h := by
    intro h
    have h1 := toHom_fromHom (IGRep RH) (homCoboundary (IGRep RH) i UH) (homCoboundary_isEquiv (IGRep RH) UH hUH_eq)
    have h2 := toHom_fromHom (IGRep RH) FH hFH_eq
    rw [← h1, ← h2]
    congr 1
    funext g
    rw [fromHom_homCoboundary (IGRep RH) UH hUH_eq g, fromHom_toHom, huH g]
  -- Step 4: Construct `UG : (Fin (i + 1) → G.car) → IG R` via `UH ∘ cosetH` + prism homotopy `P`
  -- First, helper showing any function `ψ : G.car → L` that equals a rep fun on each coset `H * rep k` is in `IG R`!
  have hlift_IG : ∀ (ψ : G.car → L),
      (∀ k : Fin m, ∃ (d : Nat) (v : Fin d → L) (a : Fin d → (SubgrpGrp H).car → K),
        (∀ j, IsRepFun F (SubgrpGrp H) (a j)) ∧
        ∀ h : (SubgrpGrp H).car, ψ (G.mul h.1 (rep k)) = finSum R.zero R.add (fun j => R.smul (a j h) (v j))) →
      ∃ (d : Nat) (v : Fin d → L) (u : Fin d → G.car → K),
        (∀ j, IsRepFun F G (u j)) ∧
        ∀ x : G.car, ψ x = finSum R.zero R.add (fun j => R.smul (u j x) (v j)) := by
    intro ψ hcos
    -- First show: if `a : (SubgrpGrp H).car → K` is `IsRepFun F (SubgrpGrp H)` and `k0 : Fin m`,
    -- then `f_ext x := if cosetIdx x = k0 then a (cosetH x) else 0` is `IsRepFun F G`!
    have hExtRep : ∀ (k0 : Fin m) (a : (SubgrpGrp H).car → K),
        IsRepFun F (SubgrpGrp H) a →
        IsRepFun F G (fun x => if cosetIdx x = k0 then a (cosetH x) else F.zero) := by
      intro k0 a ⟨d, u, c, ha⟩
      -- For `x, y : G.car`: write `x = (cosetH x) * rep (cosetIdx x)`,
      -- and `rep k * y = (cosetH (rep k * y)) * rep (cosetIdx (rep k * y))`.
      -- Then `x * y = (cosetH x * cosetH (rep (cosetIdx x) * y)) * rep (cosetIdx (rep (cosetIdx x) * y))`!
      -- Index the sum by `Fin (m * d)` using `k : Fin m` and `j : Fin d`.
      have hdiv_lt : ∀ (n p : Nat) (x : Nat), x < n * p → x / p < n := fun n p x hlt =>
        Nat.div_lt_of_lt_mul (Nat.mul_comm n p ▸ hlt)
      have hmod_lt : ∀ (n p : Nat) (x : Nat), x < n * p → x % p < p := fun n p x hlt => by
        cases p with
        | zero => rw [Nat.mul_zero] at hlt; exact False.elim (Nat.not_lt_zero x hlt)
        | succ p' => exact Nat.mod_lt x (Nat.zero_lt_succ p')
      refine ⟨m * d,
        fun idx x =>
          let k : Fin m := ⟨idx.1 / d, hdiv_lt m d idx.1 idx.2⟩
          let j : Fin d := ⟨idx.1 % d, hmod_lt m d idx.1 idx.2⟩
          if cosetIdx x = k then u j (cosetH x) else F.zero,
        fun y idx =>
          let k : Fin m := ⟨idx.1 / d, hdiv_lt m d idx.1 idx.2⟩
          let j : Fin d := ⟨idx.1 % d, hmod_lt m d idx.1 idx.2⟩
          if cosetIdx (G.mul (rep k) y) = k0 then c (cosetH (G.mul (rep k) y)) j else F.zero,
        fun y x => ?_⟩
      have hdecomp : G.mul (cosetH x).1 (rep (cosetIdx x)) = x := by
        dsimp [cosetH]; rw [G.mul_assoc, G.inv_mul, G.mul_one]
      have hxy : G.mul x y = G.mul (cosetH x).1 (G.mul (rep (cosetIdx x)) y) := by
        rw [← G.mul_assoc, hdecomp]
      have hidx_xy : cosetIdx (G.mul x y) = cosetIdx (G.mul (rep (cosetIdx x)) y) := by
        rw [hxy, hcosetIdx_left (cosetH x) (G.mul (rep (cosetIdx x)) y)]
      have hH_xy : cosetH (G.mul x y) = (SubgrpGrp H).mul (cosetH x) (cosetH (G.mul (rep (cosetIdx x)) y)) := by
        rw [hxy, hcosetH_left (cosetH x) (G.mul (rep (cosetIdx x)) y)]
      have hprodSum : ∀ (n : Nat) (g : Fin n → Fin d → K),
          finSum F.zero F.add (fun idx : Fin (n * d) =>
            g ⟨idx.1 / d, hdiv_lt n d idx.1 idx.2⟩ ⟨idx.1 % d, hmod_lt n d idx.1 idx.2⟩) =
          finSum F.zero F.add (fun k : Fin n => finSum F.zero F.add (fun j : Fin d => g k j)) := by
        intro n
        induction n with
        | zero =>
            intro g
            have h0 : 0 * d = 0 := Nat.zero_mul d
            have hrew0 : ∀ (n₁ : Nat) (heq : n₁ = 0) (f1 : Fin n₁ → K), finSum F.zero F.add f1 = F.zero := by
              intro n₁ heq; subst heq; intro _; rfl
            exact hrew0 (0 * d) h0 _
        | succ n' ihn =>
            intro g
            have hmul : (n' + 1) * d = n' * d + d := Nat.succ_mul n' d
            have hrew : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (f1 : Fin n₁ → K) (f2 : Fin n₂ → K),
                (∀ (a : Fin n₁) (b : Fin n₂), a.1 = b.1 → f1 a = f2 b) →
                finSum F.zero F.add f1 = finSum F.zero F.add f2 := by
              intro n₁ n₂ heq; subst heq; intro f1 f2 hf
              exact finSum_congr F.zero F.add f1 f2 (fun a => hf a a rfl)
            have hsplit_md := finSum_append_ab F.zero F.add F.add_assoc (kf_add_zero F)
              (fun idx : Fin (n' * d + d) =>
                g ⟨idx.1 / d, hdiv_lt (n' + 1) d idx.1 (Nat.lt_of_lt_of_eq idx.2 hmul.symm)⟩
                  ⟨idx.1 % d, hmod_lt (n' + 1) d idx.1 (Nat.lt_of_lt_of_eq idx.2 hmul.symm)⟩)
            rw [hrew ((n' + 1) * d) (n' * d + d) hmul _ _ (fun a b hab => by
              have h1 : (⟨a.1 / d, hdiv_lt (n' + 1) d a.1 a.2⟩ : Fin (n' + 1)) = ⟨b.1 / d, hdiv_lt (n' + 1) d b.1 (Nat.lt_of_lt_of_eq b.2 hmul.symm)⟩ := Fin.ext (congrArg (· / d) hab)
              have h2 : (⟨a.1 % d, hmod_lt (n' + 1) d a.1 a.2⟩ : Fin d) = ⟨b.1 % d, hmod_lt (n' + 1) d b.1 (Nat.lt_of_lt_of_eq b.2 hmul.symm)⟩ := Fin.ext (congrArg (· % d) hab)
              rw [h1, h2])]
            rw [hsplit_md]
            change F.add _ _ = F.add (finSum F.zero F.add (fun k : Fin n' => finSum F.zero F.add (fun j : Fin d => g ⟨k.1, Nat.lt_succ_of_lt k.2⟩ j)))
              (finSum F.zero F.add (fun j : Fin d => g ⟨n', Nat.lt_succ_self n'⟩ j))
            congr 1
            · exact ihn (fun k j => g ⟨k.1, Nat.lt_succ_of_lt k.2⟩ j)
            · apply finSum_congr; intro j
              have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
              have hdiv : (n' * d + j.1) / d = n' := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt j.2, Nat.zero_add]
              have hmod : (n' * d + j.1) % d = j.1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
              congr 1
              · exact Fin.ext hdiv
              · exact Fin.ext hmod
      dsimp only
      rw [hprodSum m (fun k j =>
        F.mul (if cosetIdx (G.mul (rep k) y) = k0 then c (cosetH (G.mul (rep k) y)) j else F.zero)
              (if cosetIdx x = k then u j (cosetH x) else F.zero))]
      rw [finSum_single_ab F.zero F.add F.zero_add (kf_add_zero F) (cosetIdx x)]
      · rw [hidx_xy, hH_xy]
        by_cases hk : cosetIdx (G.mul (rep (cosetIdx x)) y) = k0
        · simp only [hk, ite_true]
          exact ha (cosetH (G.mul (rep (cosetIdx x)) y)) (cosetH x)
        · simp only [hk, ite_false]
          symm
          exact finSum_zero_ab F.zero F.add (F.zero_add F.zero) _ (fun j => kf_zero_mul F _)
      · intro k hk
        apply finSum_zero_ab F.zero F.add (F.zero_add F.zero)
        intro j
        have hne : cosetIdx x ≠ k := fun h => hk h.symm
        simp [hne, kf_mul_zero]
    -- Now sum `hcos k` over all `k : Fin m`
    have hsum : ∀ (r : Nat) (hr : r ≤ m),
        ∃ (d : Nat) (v : Fin d → L) (u : Fin d → G.car → K),
          (∀ j, IsRepFun F G (u j)) ∧
          ∀ x : G.car, (if (cosetIdx x).1 < r then ψ x else R.zero) =
            finSum R.zero R.add (fun j => R.smul (u j x) (v j)) := by
      intro r
      induction r with
      | zero =>
          intro _
          refine ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun x => ?_⟩
          simp [finSum]
      | succ r' ihr =>
          intro hr
          rcases ihr (Nat.le_of_succ_le hr) with ⟨d₁, v₁, u₁, hrep₁, h₁⟩
          let k0 : Fin m := ⟨r', hr⟩
          rcases hcos k0 with ⟨d₂, v₂, a₂, hrep₂, h₂⟩
          refine ⟨d₁ + d₂,
            fun j => if hj : j.1 < d₁ then v₁ ⟨j.1, hj⟩ else v₂ ⟨j.1 - d₁, by omega⟩,
            fun j x => if hj : j.1 < d₁ then u₁ ⟨j.1, hj⟩ x
              else if cosetIdx x = k0 then a₂ ⟨j.1 - d₁, by omega⟩ (cosetH x) else F.zero,
            fun j => by
              dsimp only
              split
              · exact hrep₁ _
              · exact hExtRep k0 _ (hrep₂ _),
            fun x => ?_⟩
          rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R)]
          have hA : finSum R.zero R.add (fun i : Fin d₁ =>
              R.smul (if hj : i.1 < d₁ then u₁ ⟨i.1, hj⟩ x
                else if cosetIdx x = k0 then a₂ ⟨i.1 - d₁, by omega⟩ (cosetH x) else F.zero)
                (if hj : i.1 < d₁ then v₁ ⟨i.1, hj⟩ else v₂ ⟨i.1 - d₁, by omega⟩)) =
              if (cosetIdx x).1 < r' then ψ x else R.zero := by
            rw [h₁ x]
            apply finSum_congr; intro i; simp [i.2]
          have hB : finSum R.zero R.add (fun i : Fin d₂ =>
              R.smul (if hj : d₁ + i.1 < d₁ then u₁ ⟨d₁ + i.1, hj⟩ x
                else if cosetIdx x = k0 then a₂ ⟨d₁ + i.1 - d₁, by omega⟩ (cosetH x) else F.zero)
                (if hj : d₁ + i.1 < d₁ then v₁ ⟨d₁ + i.1, hj⟩ else v₂ ⟨d₁ + i.1 - d₁, by omega⟩)) =
              if cosetIdx x = k0 then ψ x else R.zero := by
            by_cases hkx : cosetIdx x = k0
            · simp only [hkx, ite_true]
              have hdecomp : G.mul (cosetH x).1 (rep k0) = x := by
                rw [← hkx]; dsimp [cosetH]; rw [G.mul_assoc, G.inv_mul, G.mul_one]
              rw [← hdecomp, h₂ (cosetH x)]
              apply finSum_congr; intro i
              have hnot : ¬ (d₁ + i.1 < d₁) := by omega
              have hsub : d₁ + i.1 - d₁ = i.1 := Nat.add_sub_cancel_left d₁ i.1
              simp only [hnot, dite_false]
              have h1 : (⟨d₁ + i.1 - d₁, by omega⟩ : Fin d₂) = i := Fin.ext hsub
              rw [h1, hdecomp]
            · simp only [hkx, ite_false]
              apply finSum_gr_zero R; intro i
              have hnot : ¬ (d₁ + i.1 < d₁) := by omega
              simp only [hnot, dite_false, gr_zero_smul]
          rw [hA, hB]
          by_cases hlt : (cosetIdx x).1 < r'
          · have hlt2 : (cosetIdx x).1 < r' + 1 := by omega
            have hne : cosetIdx x ≠ k0 := fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega
            simp [hlt, hlt2, hne, gr_add_zero]
          · by_cases heq : (cosetIdx x).1 = r'
            · have hlt2 : (cosetIdx x).1 < r' + 1 := by omega
              have hkx : cosetIdx x = k0 := Fin.ext heq
              rw [if_neg hlt, if_pos hlt2, if_pos hkx, R.zero_add]
            · have hlt2 : ¬ ((cosetIdx x).1 < r' + 1) := by omega
              have hne : cosetIdx x ≠ k0 := fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega
              simp [hlt, hlt2, hne, R.zero_add]
    rcases hsum m (Nat.le_refl m) with ⟨d, v, u, hrep, hu⟩
    exact ⟨d, v, u, hrep, fun x => by have := hu x; simp [(cosetIdx x).2] at this; exact this⟩
  -- Now construct `U_hom : (Fin (i + 1) → G.car) → IG R` and `P_hom : (Fin (i + 1) → G.car) → IG R`
  let Uhom : (Fin (i + 1) → G.car) → IG R := fun x =>
    ⟨fun y => (UH (fun k => cosetH (G.mul y (x k)))).1 (SubgrpGrp H).one,
      hlift_IG _ (fun k0 => by
        rcases (UH (fun r => cosetH (G.mul (rep k0) (x r)))).2 with ⟨d, v, a, hr, ha⟩
        refine ⟨d, v, a, hr, fun h => ?_⟩
        have h1 : (fun r => cosetH (G.mul (G.mul h.1 (rep k0)) (x r))) =
            (fun r => (SubgrpGrp H).mul h (cosetH (G.mul (rep k0) (x r)))) := by
          funext r; rw [G.mul_assoc, hcosetH_left]
        rw [h1, hUH_eq h]
        change (UH (fun r => cosetH (G.mul (rep k0) (x r)))).1 ((SubgrpGrp H).mul (SubgrpGrp H).one h) = _
        rw [(SubgrpGrp H).one_mul]
        exact ha h)⟩
  have hUhom_eq : IsEquiv (IGRep R) Uhom := by
    intro g x; apply igExt; intro y
    change (UH (fun k => cosetH (G.mul y (G.mul g (x k))))).1 (SubgrpGrp H).one =
      (UH (fun k => cosetH (G.mul (G.mul y g) (x k)))).1 (SubgrpGrp H).one
    have hfn : (fun k => cosetH (G.mul y (G.mul g (x k)))) = (fun k => cosetH (G.mul (G.mul y g) (x k))) :=
      funext (fun k => by rw [G.mul_assoc])
    rw [hfn]
  let Phom : (Fin (i + 1) → G.car) → IG R := fun x =>
    ⟨fun y => finSum R.zero R.add (fun j : Fin (i + 1) =>
        signNeg R.neg j.1 ((Fhom (prismVec j (fun r => G.mul y (x r)) (fun r => (cosetH (G.mul y (x r))).1))).1 G.one)),
      hlift_IG _ (fun k0 => by
        -- For `y = h * rep k0`, each prism vector shifts on the left by `h`!
        let ψ0 : IG R := finSum (IGRep R).zero (IGRep R).add (fun j : Fin (i + 1) =>
          signNeg (IGRep R).neg j.1 (Fhom (prismVec j (fun r => G.mul (rep k0) (x r)) (fun r => (cosetH (G.mul (rep k0) (x r))).1))))
        rcases (resIG ψ0).2 with ⟨d, v, a, hr, ha⟩
        refine ⟨d, v, a, hr, fun h => ?_⟩
        rw [← ha h]
        change _ = ψ0.1 h.1
        dsimp [ψ0]
        rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 h.1) rfl (fun _ _ => rfl)]
        apply finSum_congr; intro j
        have hsn : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 h.1 = signNeg R.neg a (u.1 h.1) := by
          intro a u; unfold signNeg; split <;> rfl
        rw [hsn]
        congr 1
        have hp : prismVec j (fun r => G.mul (G.mul h.1 (rep k0)) (x r))
            (fun r => (cosetH (G.mul (G.mul h.1 (rep k0)) (x r))).1) =
            fun r => G.mul h.1 (prismVec j (fun s => G.mul (rep k0) (x s))
              (fun s => (cosetH (G.mul (rep k0) (x s))).1) r) := by
          funext r; unfold prismVec
          split
          · dsimp only; rw [G.mul_assoc]
          · dsimp only; rw [G.mul_assoc, hcosetH_left]; rfl
        rw [hp, hFhom_eq h.1]
        change (Fhom _).1 (G.mul G.one h.1) = _
        rw [G.one_mul])⟩
  have hPhom_eq : IsEquiv (IGRep R) Phom := by
    intro g x; apply igExt; intro y
    change finSum R.zero R.add (fun j : Fin (i + 1) =>
      signNeg R.neg j.1 ((Fhom (prismVec j (fun r => G.mul y (G.mul g (x r)))
        (fun r => (cosetH (G.mul y (G.mul g (x r)))).1))).1 G.one)) =
      finSum R.zero R.add (fun j : Fin (i + 1) =>
        signNeg R.neg j.1 ((Fhom (prismVec j (fun r => G.mul (G.mul y g) (x r))
          (fun r => (cosetH (G.mul (G.mul y g) (x r))).1))).1 G.one))
    apply finSum_congr; intro j; congr 1
    have hmul : (fun r => G.mul y (G.mul g (x r))) = (fun r => G.mul (G.mul y g) (x r)) :=
      funext (fun r => (G.mul_assoc y g (x r)).symm)
    have hcos : (fun r => (cosetH (G.mul y (G.mul g (x r)))).1) = (fun r => (cosetH (G.mul (G.mul y g) (x r))).1) :=
      funext (fun r => by rw [G.mul_assoc])
    rw [hmul, hcos]
  -- Now `homCoboundary (Uhom - Phom) = Fhom`!
  let Whom : (Fin (i + 1) → G.car) → IG R := fun x => (IGRep R).add (Uhom x) ((IGRep R).neg (Phom x))
  have hWhom_eq : IsEquiv (IGRep R) Whom := by
    intro g x; dsimp [Whom]; rw [(IGRep R).act_add, gr_act_neg, hUhom_eq, hPhom_eq]
  have hWhom_cob : ∀ x, homCoboundary (IGRep R) i Whom x = Fhom x := by
    intro x; apply igExt; intro y
    have hsn1 : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 y = signNeg R.neg a (u.1 y) := by
      intro a u; unfold signNeg; split <;> rfl
    have hU : (homCoboundary (IGRep R) i Uhom x).1 y =
        (Fhom (fun r => (cosetH (G.mul y (x r))).1)).1 G.one := by
      unfold homCoboundary
      rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 y) rfl (fun _ _ => rfl)]
      have h1 := congrArg (fun u : IG RH => u.1 (SubgrpGrp H).one) (hUH_cob (fun r => cosetH (G.mul y (x r))))
      unfold homCoboundary at h1
      rw [finSum_hom (IGRep RH).zero (IGRep RH).add R.zero R.add (fun u : IG RH => u.1 (SubgrpGrp H).one) rfl (fun _ _ => rfl)] at h1
      have hcongr : finSum R.zero R.add (fun j : Fin (i + 2) => (signNeg (IGRep R).neg j.1 (Uhom (fun k => x (omitFin j k)))).1 y) =
          finSum R.zero R.add (fun j : Fin (i + 2) => (signNeg (IGRep RH).neg j.1 (UH (fun k => cosetH (G.mul y (x (omitFin j k)))))).1 (SubgrpGrp H).one) := by
        apply finSum_congr; intro j
        have hsnH : ∀ (a : Nat) (u : IG RH), (signNeg (IGRep RH).neg a u).1 (SubgrpGrp H).one = signNeg R.neg a (u.1 (SubgrpGrp H).one) := by
          intro a u; unfold signNeg; split <;> rfl
        rw [hsn1, hsnH]
      exact hcongr.trans h1
    have hP : (homCoboundary (IGRep R) i Phom x).1 y =
        R.add ((Fhom (fun r => (cosetH (G.mul y (x r))).1)).1 G.one) (R.neg ((Fhom x).1 y)) := by
      let Φ : (Fin (i + 2) → G.car) → L := fun z => (Fhom z).1 G.one
      have hΦ_coc : ∀ z, homCoboundary R (i + 1) Φ z = R.zero := by
        intro z
        have h1 := congrArg (fun u : IG R => u.1 G.one) (hFhom_coc z)
        unfold homCoboundary at h1 ⊢
        rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 G.one) rfl (fun _ _ => rfl)] at h1
        have hcongr : finSum R.zero R.add (fun j : Fin (i + 3) => signNeg R.neg j.1 (Φ (fun k => z (omitFin j k)))) =
            finSum R.zero R.add (fun j : Fin (i + 3) => (signNeg (IGRep R).neg j.1 (Fhom (fun k => z (omitFin j k)))).1 G.one) := by
          apply finSum_congr; intro j
          have hsn0 : ∀ (a : Nat) (u : IG R), (signNeg (IGRep R).neg a u).1 G.one = signNeg R.neg a (u.1 G.one) := by
            intro a u; unfold signNeg; split <;> rfl
          rw [hsn0]
        exact hcongr.trans h1
      have hpid := prism_homotopy_identity R i Φ hΦ_coc
        (fun r => G.mul y (x r)) (fun r => (cosetH (G.mul y (x r))).1)
      have hFy : Φ (fun r => G.mul y (x r)) = (Fhom x).1 y := by
        dsimp [Φ]; rw [hFhom_eq y x]; change (Fhom x).1 (G.mul G.one y) = _; rw [G.one_mul]
      rw [hFy] at hpid
      rw [hpid]
      unfold homCoboundary
      rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 y) rfl (fun _ _ => rfl)]
      apply finSum_congr; intro k
      rw [hsn1]
    have hadd : (homCoboundary (IGRep R) i Whom x).1 y =
        R.add ((homCoboundary (IGRep R) i Uhom x).1 y) (R.neg ((homCoboundary (IGRep R) i Phom x).1 y)) := by
      unfold homCoboundary Whom
      rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 y) rfl (fun _ _ => rfl),
        finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 y) rfl (fun _ _ => rfl),
        finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun u : IG R => u.1 y) rfl (fun _ _ => rfl),
        finSum_gr_neg R, ← finSum_gr_add R]
      apply finSum_congr; intro j
      rw [hsn1, hsn1, hsn1]
      change signNeg R.neg j.1 (R.add ((Uhom _).1 y) (R.neg ((Phom _).1 y))) = _
      rw [signNeg_add_distrib_gr R, signNeg_neg_gr R]
    rw [hadd, hU, hP, gr_neg_add_distrib, gr_neg_neg, ← R.add_assoc, R.add_neg, R.zero_add]
  refine ⟨fromHom Whom, fun g => ?_⟩
  rw [← fromHom_homCoboundary (IGRep R) Whom hWhom_eq g]
  change homCoboundary (IGRep R) i Whom (prefixVec g) = f g
  rw [hWhom_cob]
  exact congrFun (fromHom_toHom (IGRep R) f) g


/-! ### Section 4: Universal Properties, Finite Index of `P_n` in `B_n`, and Artin's Combing -/

private lemma grp_inv_mul_eq {G : Grp} (a b : G.car) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 := congrArg (G.mul (G.inv (G.mul a b))) (show G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one by
    rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv])
  rw [G.mul_one, ← G.mul_assoc, G.inv_mul, G.one_mul] at h1
  exact h1.symm

private lemma grp_inv_mul_cancel_left {G : Grp} (a b : G.car) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private lemma grp_mul_inv_cancel_left {G : Grp} (a b : G.car) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private def mkFree {r : Nat} (w : List (SignedGen (Fin r))) : (FreeGrp r).car :=
  Quot.mk (FreeRel (Fin r)) w

private def freeGen (r : Nat) (i : Fin r) : (FreeGrp r).car :=
  mkFree [(i, true)]

private def mkBraid {n : Nat} (w : List (SignedGen (Fin (n - 1)))) : (BraidGrp n).car :=
  Quot.mk (BraidRel n) w

private def braidGen (n : Nat) (i : Fin (n - 1)) : (BraidGrp n).car :=
  mkBraid [(i, true)]

private def evalWord {α : Type} {G : Grp} (f : α → G.car) : List (SignedGen α) → G.car
  | [] => G.one
  | (a, true) :: t => G.mul (f a) (evalWord f t)
  | (a, false) :: t => G.mul (G.inv (f a)) (evalWord f t)

private lemma evalWord_append {α : Type} {G : Grp} (f : α → G.car) (u v : List (SignedGen α)) :
    evalWord f (u ++ v) = G.mul (evalWord f u) (evalWord f v) := by
  induction u with
  | nil => exact (G.one_mul _).symm
  | cons s t ih =>
      cases s with
      | mk a b =>
          cases b <;> dsimp [evalWord] <;> rw [ih, G.mul_assoc]

private def freeLift {r : Nat} {G : Grp} (f : Fin r → G.car) : GrpHom (FreeGrp r) G where
  fn := Quot.lift (evalWord f) (fun _ _ h => by
    cases h with
    | cancel l₁ l₂ a b =>
        rw [evalWord_append, evalWord_append, evalWord_append]
        congr 1
        cases b <;> simp only [Bool.not_false, Bool.not_true, evalWord]
        · rw [G.mul_one, G.inv_mul, G.mul_one]
        · rw [G.mul_one, G.mul_inv, G.mul_one])
  map_mul := fun x y => by
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v => exact evalWord_append f u v

private lemma freeLift_gen {r : Nat} {G : Grp} (f : Fin r → G.car) (i : Fin r) :
    (freeLift f).fn (freeGen r i) = f i := by
  change G.mul (f i) G.one = f i
  exact G.mul_one (f i)

private lemma freeHom_ext {r : Nat} {G : Grp} (φ ψ : GrpHom (FreeGrp r) G)
    (hgen : ∀ i : Fin r, φ.fn (freeGen r i) = ψ.fn (freeGen r i)) :
    ∀ x : (FreeGrp r).car, φ.fn x = ψ.fn x := by
  intro x
  induction x using Quot.ind with
  | _ w =>
      change φ.fn (mkFree w) = ψ.fn (mkFree w)
      induction w with
      | nil => exact (grpHom_map_one φ).trans (grpHom_map_one ψ).symm
      | cons s t ih =>
          have hcons : mkFree (s :: t) = (FreeGrp r).mul (mkFree [s]) (mkFree t) := rfl
          rw [hcons, φ.map_mul, ψ.map_mul, ih]
          congr 1
          cases s with
          | mk a b =>
              cases b
              · have hinv : mkFree [(a, false)] = (FreeGrp r).inv (freeGen r a) := rfl
                rw [hinv, grpHom_map_inv φ, grpHom_map_inv ψ, hgen a]
              · exact hgen a

private def braidLift {n : Nat} {G : Grp} (f : Fin (n - 1) → G.car)
    (hFar : ∀ i j : Fin (n - 1), i.1 + 2 ≤ j.1 → G.mul (f i) (f j) = G.mul (f j) (f i))
    (hBraid : ∀ i j : Fin (n - 1), i.1 + 1 = j.1 →
      G.mul (G.mul (f i) (f j)) (f i) = G.mul (G.mul (f j) (f i)) (f j)) :
    GrpHom (BraidGrp n) G where
  fn := Quot.lift (evalWord f) (fun _ _ h => by
    cases h with
    | cancel l₁ l₂ a b =>
        rw [evalWord_append, evalWord_append, evalWord_append]
        congr 1
        cases b <;> simp only [Bool.not_false, Bool.not_true, evalWord]
        · rw [G.mul_one, G.inv_mul, G.mul_one]
        · rw [G.mul_one, G.mul_inv, G.mul_one]
    | farComm l₁ l₂ i j b hij =>
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        congr 1; congr 1
        cases b <;> dsimp [evalWord]
        · rw [G.mul_one, G.mul_one, ← grp_inv_mul_eq, ← grp_inv_mul_eq, hFar i j hij]
        · rw [G.mul_one, G.mul_one, hFar i j hij]
    | braid l₁ l₂ i j b hij =>
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        congr 1; congr 1
        cases b <;> dsimp [evalWord]
        · rw [G.mul_one, G.mul_one, ← G.mul_assoc, ← G.mul_assoc]
          have hinv := congrArg G.inv (hBraid i j hij)
          rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq,
              ← G.mul_assoc, ← G.mul_assoc] at hinv
          exact hinv
        · rw [G.mul_one, G.mul_one, ← G.mul_assoc, ← G.mul_assoc]
          exact hBraid i j hij)
  map_mul := fun x y => by
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v => exact evalWord_append f u v

private lemma braidLift_gen {n : Nat} {G : Grp} (f : Fin (n - 1) → G.car)
    (hFar : ∀ i j : Fin (n - 1), i.1 + 2 ≤ j.1 → G.mul (f i) (f j) = G.mul (f j) (f i))
    (hBraid : ∀ i j : Fin (n - 1), i.1 + 1 = j.1 →
      G.mul (G.mul (f i) (f j)) (f i) = G.mul (G.mul (f j) (f i)) (f j))
    (i : Fin (n - 1)) :
    (braidLift f hFar hBraid).fn (braidGen n i) = f i := by
  change G.mul (f i) G.one = f i
  exact G.mul_one (f i)

private lemma braidGen_farComm (n : Nat) (i j : Fin (n - 1)) (h : i.1 + 2 ≤ j.1) :
    (BraidGrp n).mul (braidGen n i) (braidGen n j) =
    (BraidGrp n).mul (braidGen n j) (braidGen n i) := by
  change Quot.mk (BraidRel n) ([] ++ [(i, true), (j, true)] ++ []) =
    Quot.mk (BraidRel n) ([] ++ [(j, true), (i, true)] ++ [])
  exact Quot.sound (BraidRel.farComm [] [] i j true h)

private lemma braidGen_braid (n : Nat) (i j : Fin (n - 1)) (h : i.1 + 1 = j.1) :
    (BraidGrp n).mul ((BraidGrp n).mul (braidGen n i) (braidGen n j)) (braidGen n i) =
    (BraidGrp n).mul ((BraidGrp n).mul (braidGen n j) (braidGen n i)) (braidGen n j) := by
  change Quot.mk (BraidRel n) ([] ++ [(i, true), (j, true), (i, true)] ++ []) =
    Quot.mk (BraidRel n) ([] ++ [(j, true), (i, true), (j, true)] ++ [])
  exact Quot.sound (BraidRel.braid [] [] i j true h)

/-! #### `PureBraidGrp 1` is trivial -/

private lemma pureBraid1_trivial (x : (PureBraidGrp 1).car) : x = (PureBraidGrp 1).one := by
  apply Subtype.ext
  cases x with
  | mk b _ =>
      induction b using Quot.ind with
      | _ w =>
          cases w with
          | nil => rfl
          | cons s _ => exact Fin.elim0 s.1

/-! #### `FiniteIndex (PureBraidSubgrp n)` -/

private lemma perm_ext {n : Nat} (p q : Perm n) (h : ∀ x : Fin n, p.toFun x = q.toFun x) : p = q := by
  cases p with
  | mk f₁ g₁ hl₁ _ =>
      cases q with
      | mk f₂ g₂ _ hr₂ =>
          have hf : f₁ = f₂ := funext h
          subst hf
          have hg : g₁ = g₂ := funext (fun x => by
            have h1 := congrArg g₁ (hr₂ x)
            rw [hl₁] at h1
            exact h1.symm)
          subst hg
          rfl

private def braidEmbed (k : Nat) : GrpHom (BraidGrp k) (BraidGrp (k + 1)) :=
  braidLift (fun i : Fin (k - 1) => braidGen (k + 1) ⟨i.1, by omega⟩)
    (fun i j hij => braidGen_farComm (k + 1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij)
    (fun i j hij => braidGen_braid (k + 1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij)

private lemma braidToPerm_gen (n : Nat) (i : Fin (n - 1)) :
    (braidToPerm n).fn (braidGen n i) = adjSwap i := by
  apply perm_ext; intro x; rfl

private lemma braidToPerm_embed (k : Nat) (b : (BraidGrp k).car) :
    ∀ x : Fin (k + 1),
      ((braidToPerm (k + 1)).fn ((braidEmbed k).fn b)).toFun x =
        if hx : x.1 < k then
          let y := ((braidToPerm k).fn b).toFun ⟨x.1, hx⟩
          ⟨y.1, Nat.lt_succ_of_lt y.2⟩
        else x := by
  induction b using Quot.ind with
  | _ w =>
      change ∀ x : Fin (k + 1), ((braidToPerm (k + 1)).fn ((braidEmbed k).fn (mkBraid w))).toFun x =
        if hx : x.1 < k then let y := ((braidToPerm k).fn (mkBraid w)).toFun ⟨x.1, hx⟩; ⟨y.1, Nat.lt_succ_of_lt y.2⟩ else x
      induction w with
      | nil =>
          intro x
          change x = _
          by_cases hx : x.1 < k
          · rw [dif_pos hx]; rfl
          · rw [dif_neg hx]
      | cons s t ih =>
          intro x
          have hcons : mkBraid (s :: t) = (BraidGrp k).mul (mkBraid [s]) (mkBraid t) := rfl
          rw [hcons, (braidEmbed k).map_mul, (braidToPerm (k + 1)).map_mul, (braidToPerm k).map_mul]
          change ((braidToPerm (k + 1)).fn ((braidEmbed k).fn (mkBraid [s]))).toFun
            (((braidToPerm (k + 1)).fn ((braidEmbed k).fn (mkBraid t))).toFun x) = _
          rw [ih x]
          have hstep : ∀ (a : Fin (k - 1)) (sb : Bool) (z : Fin (k + 1)),
              ((braidToPerm (k + 1)).fn ((braidEmbed k).fn (mkBraid [(a, sb)]))).toFun z =
              adjSwapFn ⟨a.1, by omega⟩ z := by
            intro a sb z
            cases sb
            · have hinv : mkBraid [(a, false)] = (BraidGrp k).inv (braidGen k a) := rfl
              rw [hinv, grpHom_map_inv (braidEmbed k), grpHom_map_inv (braidToPerm (k + 1))]
              change ((braidToPerm (k + 1)).fn ((braidEmbed k).fn (braidGen k a))).invFun z = _
              rw [braidEmbed, braidLift_gen, braidToPerm_gen]; rfl
            · change ((braidToPerm (k + 1)).fn ((braidEmbed k).fn (braidGen k a))).toFun z = _
              rw [braidEmbed, braidLift_gen, braidToPerm_gen]; rfl
          have hstepk : ∀ (a : Fin (k - 1)) (sb : Bool) (z : Fin k),
              ((braidToPerm k).fn (mkBraid [(a, sb)])).toFun z = adjSwapFn a z := by
            intro a sb z
            cases sb
            · have hinv : mkBraid [(a, false)] = (BraidGrp k).inv (braidGen k a) := rfl
              rw [hinv, grpHom_map_inv (braidToPerm k)]
              change ((braidToPerm k).fn (braidGen k a)).invFun z = _
              rw [braidToPerm_gen]; rfl
            · change ((braidToPerm k).fn (braidGen k a)).toFun z = _
              rw [braidToPerm_gen]; rfl
          cases s with
          | mk a sb =>
              rw [hstep a sb]
              by_cases hx : x.1 < k
              · rw [dif_pos hx, dif_pos hx]
                dsimp only
                apply Fin.ext
                change (adjSwapFn ⟨a.1, by omega⟩ ⟨_, _⟩).1 =
                  (((braidToPerm k).fn (mkBraid [(a, sb)])).toFun _).1
                rw [hstepk a sb]
                let y : Fin k := ((braidToPerm k).fn (mkBraid t)).toFun ⟨x.1, hx⟩
                change (adjSwapFn ⟨a.1, by omega⟩ ⟨y.1, Nat.lt_succ_of_lt y.2⟩).1 = (adjSwapFn a y).1
                unfold adjSwapFn
                by_cases h1 : y.1 = a.1
                · simp [h1]
                · by_cases h2 : y.1 = a.1 + 1
                  · simp [h2]
                  · simp [h1, h2]
              · rw [dif_neg hx, dif_neg hx]
                apply Fin.ext
                unfold adjSwapFn
                have h1 : ¬ (x.1 = a.1) := by omega
                have h2 : ¬ (x.1 = a.1 + 1) := by omega
                rw [if_neg h1, if_neg h2]

/-- Move strand `k` left to position `j`: `r_j = σ_{k-1} ⋯ σ_j` for `j ≤ k`, `r_j = 1` for `j ≥ k`. -/
private def slideBraid (k j : Nat) : (BraidGrp (k + 1)).car :=
  if hlt : j < k then
    (BraidGrp (k + 1)).mul (slideBraid k (j + 1)) (braidGen (k + 1) ⟨j, hlt⟩)
  else (BraidGrp (k + 1)).one
termination_by k - j

private lemma slideBraid_eq_one (k : Nat) : slideBraid k k = (BraidGrp (k + 1)).one := by
  unfold slideBraid; rw [dif_neg (Nat.lt_irrefl k)]

private lemma slideBraid_step (k j : Nat) (hlt : j < k) :
    slideBraid k j =
    (BraidGrp (k + 1)).mul (slideBraid k (j + 1)) (braidGen (k + 1) ⟨j, hlt⟩) := by
  conv => lhs; unfold slideBraid
  rw [dif_pos hlt]

private lemma slideBraid_perm_hit (k : Nat) : ∀ (j : Nat) (hj : j ≤ k),
    ((braidToPerm (k + 1)).fn (slideBraid k j)).toFun ⟨j, Nat.lt_succ_of_le hj⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
  intro j hj
  have hrec : ∀ (d : Nat) (j : Nat) (hj : j ≤ k), k - j = d →
      ((braidToPerm (k + 1)).fn (slideBraid k j)).toFun ⟨j, Nat.lt_succ_of_le hj⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
    intro d
    induction d with
    | zero =>
        intro j hj hd
        have heq : j = k := by omega
        subst heq
        rw [slideBraid_eq_one]
        rfl
    | succ d' ih =>
        intro j hj hd
        have hlt : j < k := by omega
        rw [slideBraid_step k j hlt, (braidToPerm (k + 1)).map_mul]
        change ((braidToPerm (k + 1)).fn (slideBraid k (j + 1))).toFun
          (((braidToPerm (k + 1)).fn (braidGen (k + 1) ⟨j, hlt⟩)).toFun ⟨j, Nat.lt_succ_of_le hj⟩) = _
        rw [braidToPerm_gen]
        have hsw : (adjSwap (n := k + 1) ⟨j, hlt⟩).toFun ⟨j, Nat.lt_succ_of_le hj⟩ = ⟨j + 1, Nat.succ_lt_succ hlt⟩ := by
          apply Fin.ext; unfold adjSwap adjSwapFn; simp
        rw [hsw]
        exact ih (j + 1) hlt (by omega)
  exact hrec (k - j) j hj rfl

private lemma braidToPerm_finite_reps : ∀ n : Nat,
    ∃ (m : Nat) (reps : Fin m → (BraidGrp n).car),
      ∀ p : Perm n, ∃ i : Fin m, (braidToPerm n).fn (reps i) = p := by
  intro n
  induction n with
  | zero =>
      refine ⟨1, fun _ => (BraidGrp 0).one, fun p => ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩⟩
      apply perm_ext; intro x; exact Fin.elim0 x
  | succ k ih =>
      rcases ih with ⟨m, reps, hreps⟩
      have hmod_lt : ∀ (x : Nat), x < (k + 1) * m → x % m < m := fun x hlt => by
        cases m with
        | zero => rw [Nat.mul_zero] at hlt; exact False.elim (Nat.not_lt_zero x hlt)
        | succ m' => exact Nat.mod_lt x (Nat.zero_lt_succ m')
      refine ⟨(k + 1) * m,
        fun idx =>
          let r : Fin m := ⟨idx.1 % m, hmod_lt idx.1 idx.2⟩
          (BraidGrp (k + 1)).mul ((BraidGrp (k + 1)).inv (slideBraid k (idx.1 / m)))
            ((braidEmbed k).fn (reps r)),
        fun p => ?_⟩
      let j : Fin (k + 1) := p.toFun ⟨k, Nat.lt_succ_self k⟩
      let s := slideBraid k j.1
      let q : Perm (k + 1) := permMul ((braidToPerm (k + 1)).fn s) p
      have hqk : q.toFun ⟨k, Nat.lt_succ_self k⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
        change ((braidToPerm (k + 1)).fn s).toFun (p.toFun ⟨k, Nat.lt_succ_self k⟩) = ⟨k, Nat.lt_succ_self k⟩
        exact slideBraid_perm_hit k j.1 (Nat.le_of_lt_succ j.2)
      have hqk_inv : q.invFun ⟨k, Nat.lt_succ_self k⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
        have h1 := congrArg q.invFun hqk
        rw [q.left_inv] at h1
        exact h1.symm
      have hq_lt : ∀ x : Fin k, (q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1 < k := by
        intro x
        have hlt := (q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).2
        have hne : (q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1 ≠ k := by
          intro heq
          have hfin : q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩ = q.toFun ⟨k, Nat.lt_succ_self k⟩ := by
            rw [hqk]; exact Fin.ext heq
          have hx := congrArg q.invFun hfin
          rw [q.left_inv, q.left_inv] at hx
          have := congrArg Fin.val hx
          dsimp only at this
          omega
        omega
      have hqi_lt : ∀ x : Fin k, (q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1 < k := by
        intro x
        have hlt := (q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).2
        have hne : (q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1 ≠ k := by
          intro heq
          have hfin : q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩ = q.invFun ⟨k, Nat.lt_succ_self k⟩ := by
            rw [hqk_inv]; exact Fin.ext heq
          have hx := congrArg q.toFun hfin
          rw [q.right_inv, q.right_inv] at hx
          have := congrArg Fin.val hx
          dsimp only at this
          omega
        omega
      let q' : Perm k := {
        toFun := fun x => ⟨(q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1, hq_lt x⟩
        invFun := fun x => ⟨(q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1, hqi_lt x⟩
        left_inv := fun x => Fin.ext (by
          change (q.invFun ⟨(q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1, Nat.lt_succ_of_lt (hq_lt x)⟩).1 = x.1
          have heq : (⟨(q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1, Nat.lt_succ_of_lt (hq_lt x)⟩ : Fin (k + 1)) =
              q.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩ := Fin.ext rfl
          rw [heq, q.left_inv])
        right_inv := fun x => Fin.ext (by
          change (q.toFun ⟨(q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1, Nat.lt_succ_of_lt (hqi_lt x)⟩).1 = x.1
          have heq : (⟨(q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩).1, Nat.lt_succ_of_lt (hqi_lt x)⟩ : Fin (k + 1)) =
              q.invFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩ := Fin.ext rfl
          rw [heq, q.right_inv])
      }
      rcases hreps q' with ⟨r, hr⟩
      have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le r.1) r.2
      have hidx_lt : j.1 * m + r.1 < (k + 1) * m := by
        have h1 : j.1 * m + r.1 < j.1 * m + m := Nat.add_lt_add_left r.2 (j.1 * m)
        have h2 : j.1 * m + m = (j.1 + 1) * m := (Nat.succ_mul j.1 m).symm
        have h3 : (j.1 + 1) * m ≤ (k + 1) * m := Nat.mul_le_mul_right m j.2
        omega
      refine ⟨⟨j.1 * m + r.1, hidx_lt⟩, ?_⟩
      have hdiv : (j.1 * m + r.1) / m = j.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt r.2, Nat.zero_add]
      have hmod : (j.1 * m + r.1) % m = r.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      have hr_eq : (⟨(j.1 * m + r.1) % m, hmod_lt _ hidx_lt⟩ : Fin m) = r := Fin.ext hmod
      change (braidToPerm (k + 1)).fn ((BraidGrp (k + 1)).mul ((BraidGrp (k + 1)).inv (slideBraid k ((j.1 * m + r.1) / m)))
        ((braidEmbed k).fn (reps ⟨(j.1 * m + r.1) % m, hmod_lt _ hidx_lt⟩))) = (p : (SymGrp (k + 1)).car)
      rw [hdiv, hr_eq, (braidToPerm (k + 1)).map_mul, grpHom_map_inv (braidToPerm (k + 1))]
      have hq_eq : (braidToPerm (k + 1)).fn ((braidEmbed k).fn (reps r)) = (q : (SymGrp (k + 1)).car) := by
        apply perm_ext; intro x
        rw [braidToPerm_embed k (reps r) x]
        by_cases hx : x.1 < k
        · rw [dif_pos hx]
          apply Fin.ext
          change (((braidToPerm k).fn (reps r)).toFun ⟨x.1, hx⟩).1 = (q.toFun x).1
          rw [hr]
        · rw [dif_neg hx]
          have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show x.1 = k by have := x.2; omega)
          rw [hxk, hqk]
      rw [hq_eq]
      change (SymGrp (k + 1)).mul ((SymGrp (k + 1)).inv ((braidToPerm (k + 1)).fn s))
        ((SymGrp (k + 1)).mul ((braidToPerm (k + 1)).fn s) p) = p
      exact grp_inv_mul_cancel_left ((braidToPerm (k + 1)).fn s) p

private lemma finiteIndex_pureBraidSubgrp (n : Nat) : FiniteIndex (PureBraidSubgrp n) := by
  rcases braidToPerm_finite_reps n with ⟨m, reps, hreps⟩
  refine ⟨m, reps, fun g => ?_⟩
  rcases hreps ((braidToPerm n).fn g) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  change (braidToPerm n).fn ((BraidGrp n).mul g ((BraidGrp n).inv (reps i))) = (SymGrp n).one
  rw [(braidToPerm n).map_mul, grpHom_map_inv (braidToPerm n), hi, (SymGrp n).mul_inv]

/-! #### Artin's Combing: `PureBraidGrp (n + 1) ≅ SemiDirect (FreeGrp n) (PureBraidGrp n) α` -/

private def artinGenHom (n : Nat) (k : Fin (n - 1)) : GrpHom (FreeGrp n) (FreeGrp n) :=
  freeLift (fun j : Fin n =>
    if j.1 = k.1 then freeGen n ⟨k.1 + 1, by omega⟩
    else if j.1 = k.1 + 1 then
      (FreeGrp n).mul ((FreeGrp n).inv (freeGen n ⟨k.1 + 1, by omega⟩))
        ((FreeGrp n).mul (freeGen n ⟨k.1, by omega⟩) (freeGen n ⟨k.1 + 1, by omega⟩))
    else freeGen n j)

private def artinGenInvHom (n : Nat) (k : Fin (n - 1)) : GrpHom (FreeGrp n) (FreeGrp n) :=
  freeLift (fun j : Fin n =>
    if j.1 = k.1 then
      (FreeGrp n).mul (freeGen n ⟨k.1, by omega⟩)
        ((FreeGrp n).mul (freeGen n ⟨k.1 + 1, by omega⟩) ((FreeGrp n).inv (freeGen n ⟨k.1, by omega⟩)))
    else if j.1 = k.1 + 1 then freeGen n ⟨k.1, by omega⟩
    else freeGen n j)

private lemma artinGenHom_gen (n : Nat) (k : Fin (n - 1)) (j : Fin n) :
    (artinGenHom n k).fn (freeGen n j) =
      if j.1 = k.1 then freeGen n ⟨k.1 + 1, by omega⟩
      else if j.1 = k.1 + 1 then
        (FreeGrp n).mul ((FreeGrp n).inv (freeGen n ⟨k.1 + 1, by omega⟩))
          ((FreeGrp n).mul (freeGen n ⟨k.1, by omega⟩) (freeGen n ⟨k.1 + 1, by omega⟩))
      else freeGen n j :=
  freeLift_gen _ j

private lemma artinGenInvHom_gen (n : Nat) (k : Fin (n - 1)) (j : Fin n) :
    (artinGenInvHom n k).fn (freeGen n j) =
      if j.1 = k.1 then
        (FreeGrp n).mul (freeGen n ⟨k.1, by omega⟩)
          ((FreeGrp n).mul (freeGen n ⟨k.1 + 1, by omega⟩) ((FreeGrp n).inv (freeGen n ⟨k.1, by omega⟩)))
      else if j.1 = k.1 + 1 then freeGen n ⟨k.1, by omega⟩
      else freeGen n j :=
  freeLift_gen _ j

private def GrpAut (N : Grp) : Grp where
  car := GrpIso N N
  one := ⟨id, id, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul := fun f g =>
    ⟨fun x => f.toFun (g.toFun x), fun x => g.invFun (f.invFun x),
     fun a b => by rw [g.map_mul, f.map_mul],
     fun a => by rw [f.left_inv, g.left_inv],
     fun b => by rw [g.right_inv, f.right_inv]⟩
  inv := fun f =>
    ⟨f.invFun, f.toFun,
     fun a b => by
       have h := congrArg f.invFun (f.map_mul (f.invFun a) (f.invFun b))
       rw [f.right_inv, f.right_inv, f.left_inv] at h
       exact h.symm,
     f.right_inv, f.left_inv⟩
  mul_assoc := fun f g h => by cases f; cases g; cases h; rfl
  one_mul := fun f => by cases f; rfl
  mul_one := fun f => by cases f; rfl
  inv_mul := fun f => by
    cases f with
    | mk toF invF hmul hl hr =>
        have h1 : (fun x => invF (toF x)) = id := funext hl
        simp only [h1]
  mul_inv := fun f => by
    cases f with
    | mk toF invF hmul hl hr =>
        have h1 : (fun x => toF (invF x)) = id := funext hr
        simp only [h1]

private lemma grpAut_ext {N : Grp} (f g : (GrpAut N).car) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f₁ g₁ _ hl₁ _ =>
      cases g with
      | mk f₂ g₂ _ _ hr₂ =>
          have hf : f₁ = f₂ := funext h
          subst hf
          have hg : g₁ = g₂ := funext (fun x => by
            have h1 := congrArg g₁ (hr₂ x)
            rw [hl₁] at h1
            exact h1.symm)
          subst hg
          rfl

private def artinGenAut (n : Nat) (k : Fin (n - 1)) : (GrpAut (FreeGrp n)).car where
  toFun := (artinGenHom n k).fn
  invFun := (artinGenInvHom n k).fn
  map_mul := (artinGenHom n k).map_mul
  left_inv := by
    let comp : GrpHom (FreeGrp n) (FreeGrp n) :=
      ⟨fun x => (artinGenInvHom n k).fn ((artinGenHom n k).fn x),
       fun a b => by rw [(artinGenHom n k).map_mul, (artinGenInvHom n k).map_mul]⟩
    let idH : GrpHom (FreeGrp n) (FreeGrp n) := ⟨id, fun _ _ => rfl⟩
    exact freeHom_ext comp idH (fun j => by
      change (artinGenInvHom n k).fn ((artinGenHom n k).fn (freeGen n j)) = freeGen n j
      rw [artinGenHom_gen]
      by_cases h1 : j.1 = k.1
      · rw [if_pos h1, artinGenInvHom_gen]; dsimp only
        rw [if_neg (by omega), if_pos rfl]
        exact congrArg (freeGen n) (Fin.ext h1.symm)
      · rw [if_neg h1]
        by_cases h2 : j.1 = k.1 + 1
        · rw [if_pos h2, (artinGenInvHom n k).map_mul, grpHom_map_inv (artinGenInvHom n k),
              (artinGenInvHom n k).map_mul, artinGenInvHom_gen, artinGenInvHom_gen]
          dsimp only
          rw [if_neg (by omega), if_pos rfl, if_pos rfl]
          simp only [(FreeGrp n).mul_assoc, grp_inv_mul_cancel_left, (FreeGrp n).inv_mul, (FreeGrp n).mul_one]
          exact congrArg (freeGen n) (Fin.ext h2.symm)
        · rw [if_neg h2, artinGenInvHom_gen, if_neg h1, if_neg h2])
  right_inv := by
    let comp : GrpHom (FreeGrp n) (FreeGrp n) :=
      ⟨fun x => (artinGenHom n k).fn ((artinGenInvHom n k).fn x),
       fun a b => by rw [(artinGenInvHom n k).map_mul, (artinGenHom n k).map_mul]⟩
    let idH : GrpHom (FreeGrp n) (FreeGrp n) := ⟨id, fun _ _ => rfl⟩
    exact freeHom_ext comp idH (fun j => by
      change (artinGenHom n k).fn ((artinGenInvHom n k).fn (freeGen n j)) = freeGen n j
      rw [artinGenInvHom_gen]
      by_cases h1 : j.1 = k.1
      · rw [if_pos h1, (artinGenHom n k).map_mul, (artinGenHom n k).map_mul,
            grpHom_map_inv (artinGenHom n k), artinGenHom_gen, artinGenHom_gen]
        dsimp only
        rw [if_pos rfl, if_neg (by omega), if_pos rfl]
        simp only [(FreeGrp n).mul_assoc, grp_mul_inv_cancel_left, (FreeGrp n).mul_inv, (FreeGrp n).mul_one]
        exact congrArg (freeGen n) (Fin.ext h1.symm)
      · rw [if_neg h1]
        by_cases h2 : j.1 = k.1 + 1
        · rw [if_pos h2, artinGenHom_gen, if_pos rfl]
          exact congrArg (freeGen n) (Fin.ext h2.symm)
        · rw [if_neg h2, artinGenHom_gen, if_neg h1, if_neg h2])

private def artinBraidRep (n : Nat) : GrpHom (BraidGrp n) (GrpAut (FreeGrp n)) :=
  braidLift (artinGenAut n)
    (fun k₁ k₂ hfar => by
      apply grpAut_ext
      let φ₁ : GrpHom (FreeGrp n) (FreeGrp n) :=
        ⟨fun x => (artinGenHom n k₁).fn ((artinGenHom n k₂).fn x),
         fun a b => by rw [(artinGenHom n k₂).map_mul, (artinGenHom n k₁).map_mul]⟩
      let φ₂ : GrpHom (FreeGrp n) (FreeGrp n) :=
        ⟨fun x => (artinGenHom n k₂).fn ((artinGenHom n k₁).fn x),
         fun a b => by rw [(artinGenHom n k₁).map_mul, (artinGenHom n k₂).map_mul]⟩
      exact freeHom_ext φ₁ φ₂ (fun j => by
        change (artinGenHom n k₁).fn ((artinGenHom n k₂).fn (freeGen n j)) =
          (artinGenHom n k₂).fn ((artinGenHom n k₁).fn (freeGen n j))
        by_cases h1 : j.1 = k₁.1
        · rw [artinGenHom_gen n k₂ j, if_neg (by omega), if_neg (by omega),
              artinGenHom_gen n k₁ j, if_pos h1, artinGenHom_gen n k₂ _]; dsimp only
          rw [if_neg (by omega), if_neg (by omega)]
        · by_cases h1' : j.1 = k₁.1 + 1
          · rw [artinGenHom_gen n k₂ j, if_neg (by omega), if_neg (by omega),
                artinGenHom_gen n k₁ j, if_neg h1, if_pos h1',
                (artinGenHom n k₂).map_mul, grpHom_map_inv (artinGenHom n k₂), (artinGenHom n k₂).map_mul,
                artinGenHom_gen n k₂ _, artinGenHom_gen n k₂ _]; dsimp only
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          · by_cases h2 : j.1 = k₂.1
            · rw [artinGenHom_gen n k₂ j, if_pos h2, artinGenHom_gen n k₁ _]; dsimp only
              rw [if_neg (by omega), if_neg (by omega),
                  artinGenHom_gen n k₁ j, if_neg h1, if_neg h1',
                  artinGenHom_gen n k₂ j, if_pos h2]
            · by_cases h2' : j.1 = k₂.1 + 1
              · rw [artinGenHom_gen n k₂ j, if_neg h2, if_pos h2',
                    artinGenHom_gen n k₁ j, if_neg h1, if_neg h1',
                    artinGenHom_gen n k₂ j, if_neg h2, if_pos h2',
                    (artinGenHom n k₁).map_mul, grpHom_map_inv (artinGenHom n k₁), (artinGenHom n k₁).map_mul,
                    artinGenHom_gen n k₁ _, artinGenHom_gen n k₁ _]; dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              · rw [artinGenHom_gen n k₂ j, if_neg h2, if_neg h2',
                    artinGenHom_gen n k₁ j, if_neg h1, if_neg h1',
                    artinGenHom_gen n k₂ j, if_neg h2, if_neg h2']))
    (fun k₁ k₂ hbr => by
      apply grpAut_ext
      let φ₁ : GrpHom (FreeGrp n) (FreeGrp n) :=
        ⟨fun x => (artinGenHom n k₁).fn ((artinGenHom n k₂).fn ((artinGenHom n k₁).fn x)),
         fun a b => by rw [(artinGenHom n k₁).map_mul, (artinGenHom n k₂).map_mul, (artinGenHom n k₁).map_mul]⟩
      let φ₂ : GrpHom (FreeGrp n) (FreeGrp n) :=
        ⟨fun x => (artinGenHom n k₂).fn ((artinGenHom n k₁).fn ((artinGenHom n k₂).fn x)),
         fun a b => by rw [(artinGenHom n k₂).map_mul, (artinGenHom n k₁).map_mul, (artinGenHom n k₂).map_mul]⟩
      exact freeHom_ext φ₁ φ₂ (fun j => by
        change (artinGenHom n k₁).fn ((artinGenHom n k₂).fn ((artinGenHom n k₁).fn (freeGen n j))) =
          (artinGenHom n k₂).fn ((artinGenHom n k₁).fn ((artinGenHom n k₂).fn (freeGen n j)))
        have hk1_lt := k₁.2; have hk2_lt := k₂.2
        have h0lt : k₁.1 < n := by omega
        have h1lt : k₁.1 + 1 < n := by omega
        have h2lt : k₁.1 + 2 < n := by omega
        let x0 := freeGen n ⟨k₁.1, h0lt⟩
        let x1 := freeGen n ⟨k₁.1 + 1, h1lt⟩
        let x2 := freeGen n ⟨k₁.1 + 2, h2lt⟩
        have hk1_0 : (artinGenHom n k₁).fn x0 = x1 := by
          rw [artinGenHom_gen]; dsimp only; rw [if_pos rfl]
        have hk1_1 : (artinGenHom n k₁).fn x1 = (FreeGrp n).mul ((FreeGrp n).inv x1) ((FreeGrp n).mul x0 x1) := by
          rw [artinGenHom_gen]; dsimp only; rw [if_neg (by omega), if_pos rfl]
        have hk1_2 : (artinGenHom n k₁).fn x2 = x2 := by
          rw [artinGenHom_gen]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
        have hk2_0 : (artinGenHom n k₂).fn x0 = x0 := by
          rw [artinGenHom_gen]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
        have hk2_1 : (artinGenHom n k₂).fn x1 = x2 := by
          rw [artinGenHom_gen]; dsimp only; rw [if_pos hbr]
          exact congrArg (freeGen n) (Fin.ext (by dsimp only; omega))
        have hk2_2 : (artinGenHom n k₂).fn x2 = (FreeGrp n).mul ((FreeGrp n).inv x2) ((FreeGrp n).mul x1 x2) := by
          rw [artinGenHom_gen]; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
          have e1 : (⟨k₂.1, by omega⟩ : Fin n) = ⟨k₁.1 + 1, h1lt⟩ := Fin.ext (by dsimp only; omega)
          have e2 : (⟨k₂.1 + 1, by omega⟩ : Fin n) = ⟨k₁.1 + 2, h2lt⟩ := Fin.ext (by dsimp only; omega)
          rw [e1, e2]
        by_cases hj0 : j.1 = k₁.1
        · have hj : freeGen n j = x0 := congrArg (freeGen n) (Fin.ext hj0)
          rw [hj, hk1_0, hk2_1, hk1_2, hk2_0, hk1_0, hk2_1]
        · by_cases hj1 : j.1 = k₁.1 + 1
          · have hj : freeGen n j = x1 := congrArg (freeGen n) (Fin.ext hj1)
            rw [hj, hk1_1, (artinGenHom n k₂).map_mul, grpHom_map_inv (artinGenHom n k₂), (artinGenHom n k₂).map_mul,
                hk2_1, hk2_0, (artinGenHom n k₁).map_mul, grpHom_map_inv (artinGenHom n k₁), (artinGenHom n k₁).map_mul,
                hk1_2, hk1_0, hk2_2]
          · by_cases hj2 : j.1 = k₁.1 + 2
            · have hj : freeGen n j = x2 := congrArg (freeGen n) (Fin.ext hj2)
              rw [hj, hk1_2, hk2_2, (artinGenHom n k₁).map_mul, grpHom_map_inv (artinGenHom n k₁), (artinGenHom n k₁).map_mul,
                  hk1_2, hk1_1]
              rw [(artinGenHom n k₂).map_mul, grpHom_map_inv (artinGenHom n k₂), (artinGenHom n k₂).map_mul,
                  (artinGenHom n k₂).map_mul, grpHom_map_inv (artinGenHom n k₂), (artinGenHom n k₂).map_mul,
                  hk2_2, hk2_1, hk2_0]
              rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv]
              simp only [(FreeGrp n).mul_assoc, grp_mul_inv_cancel_left]
            · rw [artinGenHom_gen n k₁ j, if_neg hj0, if_neg hj1,
                  artinGenHom_gen n k₂ j, if_neg (by omega), if_neg (by omega),
                  artinGenHom_gen n k₁ j, if_neg hj0, if_neg hj1,
                  artinGenHom_gen n k₂ j, if_neg (by omega), if_neg (by omega)]))

private def artinBraidAction (n : Nat) : GrpAction (BraidGrp n) (FreeGrp n) where
  act := fun b u => ((artinBraidRep n).fn b).toFun u
  act_one := fun u => by rw [grpHom_map_one (artinBraidRep n)]; rfl
  act_mul := fun b₁ b₂ u => by rw [(artinBraidRep n).map_mul]; rfl
  act_map_mul := fun b u₁ u₂ => ((artinBraidRep n).fn b).map_mul u₁ u₂

private def artinPureAction (n : Nat) : GrpAction (PureBraidGrp n) (FreeGrp n) where
  act := fun p u => (artinBraidAction n).act p.1 u
  act_one := (artinBraidAction n).act_one
  act_mul := fun p₁ p₂ u => (artinBraidAction n).act_mul p₁.1 p₂.1 u
  act_map_mul := fun p u₁ u₂ => (artinBraidAction n).act_map_mul p.1 u₁ u₂

/-- The Artin pure-braid generator `A_j = r_{j+1} σ_j² r_{j+1}⁻¹` in `B_{n+1}`. -/
private def artinPureGen (n : Nat) (j : Fin n) : (BraidGrp (n + 1)).car :=
  let r := slideBraid n (j.1 + 1)
  let s := braidGen (n + 1) j
  (BraidGrp (n + 1)).mul ((BraidGrp (n + 1)).mul r ((BraidGrp (n + 1)).mul s s)) ((BraidGrp (n + 1)).inv r)

private lemma slideBraid_farComm_left (n : Nat) : ∀ (j : Nat) (k : Fin n),
    k.1 + 2 ≤ j →
    (BraidGrp (n + 1)).mul (slideBraid n j) (braidGen (n + 1) k) =
    (BraidGrp (n + 1)).mul (braidGen (n + 1) k) (slideBraid n j) := by
  intro j k hfar
  have hrec : ∀ (d : Nat) (j : Nat), n - j = d → k.1 + 2 ≤ j →
      (BraidGrp (n + 1)).mul (slideBraid n j) (braidGen (n + 1) k) =
      (BraidGrp (n + 1)).mul (braidGen (n + 1) k) (slideBraid n j) := by
    intro d
    induction d with
    | zero =>
        intro j hd _
        have hge : ¬ (j < n) := by omega
        have hs1 : slideBraid n j = (BraidGrp (n + 1)).one := by unfold slideBraid; rw [dif_neg hge]
        rw [hs1, (BraidGrp (n + 1)).one_mul, (BraidGrp (n + 1)).mul_one]
    | succ d' ih =>
        intro j hd hfk
        have hlt : j < n := by omega
        rw [slideBraid_step n j hlt, (BraidGrp (n + 1)).mul_assoc]
        rw [← braidGen_farComm (n + 1) k ⟨j, hlt⟩ hfk]
        rw [← (BraidGrp (n + 1)).mul_assoc, ih (j + 1) (by omega) (by omega), (BraidGrp (n + 1)).mul_assoc]
  exact hrec (n - j) j rfl hfar

private lemma slideBraid_mul_gt (n : Nat) : ∀ (j : Nat) (k : Fin n),
    j < k.1 →
    (BraidGrp (n + 1)).mul (slideBraid n j) (braidGen (n + 1) k) =
    (BraidGrp (n + 1)).mul (braidGen (n + 1) ⟨k.1 - 1, by omega⟩) (slideBraid n j) := by
  intro j k hgt
  have hrec : ∀ (d : Nat) (j : Nat), k.1 - j = d → j < k.1 →
      (BraidGrp (n + 1)).mul (slideBraid n j) (braidGen (n + 1) k) =
      (BraidGrp (n + 1)).mul (braidGen (n + 1) ⟨k.1 - 1, by omega⟩) (slideBraid n j) := by
    intro d
    induction d with
    | zero => intro j hd hlt; omega
    | succ d' ih =>
        intro j hd hlt
        have hkn : k.1 < n := k.2
        have hjn : j < n := by omega
        by_cases h1 : d' = 0
        · have hj1 : j + 1 = k.1 := by omega
          have hj1lt : j + 1 < n := by omega
          rw [slideBraid_step n j hjn, slideBraid_step n (j + 1) hj1lt]
          have heq_k : (⟨j + 1, hj1lt⟩ : Fin n) = k := Fin.ext hj1
          have heq_j : (⟨k.1 - 1, by omega⟩ : Fin n) = ⟨j, hjn⟩ := Fin.ext (by dsimp only; omega)
          rw [heq_k, heq_j, (BraidGrp (n + 1)).mul_assoc, (BraidGrp (n + 1)).mul_assoc,
              ← (BraidGrp (n + 1)).mul_assoc (braidGen (n + 1) k)]
          rw [← braidGen_braid (n + 1) ⟨j, hjn⟩ k hj1]
          rw [← (BraidGrp (n + 1)).mul_assoc, ← (BraidGrp (n + 1)).mul_assoc]
          have hfc := slideBraid_farComm_left n (j + 2) ⟨j, hjn⟩ (by dsimp only; omega)
          rw [hfc, (BraidGrp (n + 1)).mul_assoc, (BraidGrp (n + 1)).mul_assoc, (BraidGrp (n + 1)).mul_assoc]
        · have hfar : j + 2 ≤ k.1 := by omega
          rw [slideBraid_step n j hjn, (BraidGrp (n + 1)).mul_assoc]
          rw [braidGen_farComm (n + 1) ⟨j, hjn⟩ k hfar]
          rw [← (BraidGrp (n + 1)).mul_assoc, ih (j + 1) (by omega) (by omega),
              (BraidGrp (n + 1)).mul_assoc]
  exact hrec (k.1 - j) j rfl hgt

private lemma artinPureGen_conj (n : Nat) (k : Fin (n - 1)) (j : Fin n) :
    (BraidGrp (n + 1)).mul ((BraidGrp (n + 1)).mul (braidGen (n + 1) ⟨k.1, by omega⟩) (artinPureGen n j))
      ((BraidGrp (n + 1)).inv (braidGen (n + 1) ⟨k.1, by omega⟩)) =
    (freeLift (artinPureGen n)).fn ((artinBraidAction n).act (braidGen n k) (freeGen n j)) := by
  have hk_lt := k.2; have hj_lt := j.2
  have hact : (artinBraidAction n).act (braidGen n k) (freeGen n j) = (artinGenHom n k).fn (freeGen n j) := by
    change ((artinBraidRep n).fn (braidGen n k)).toFun (freeGen n j) = _
    rw [artinBraidRep, braidLift_gen]; rfl
  rw [hact, artinGenHom_gen]
  let G := BraidGrp (n + 1)
  have hk_n : k.1 < n := by omega
  have hk1_n : k.1 + 1 < n := by omega
  let sk : G.car := braidGen (n + 1) ⟨k.1, hk_n⟩
  let sk1 : G.car := braidGen (n + 1) ⟨k.1 + 1, hk1_n⟩
  by_cases h1 : j.1 = k.1
  · rw [if_pos h1, freeLift_gen]
    have hj : j = ⟨k.1, hk_n⟩ := Fin.ext h1
    rw [hj]
    unfold artinPureGen
    let r2 := slideBraid n (k.1 + 2)
    have hr1 : slideBraid n (k.1 + 1) = G.mul r2 sk1 := slideBraid_step n (k.1 + 1) hk1_n
    have hfc : G.mul r2 sk = G.mul sk r2 := slideBraid_farComm_left n (k.1 + 2) ⟨k.1, hk_n⟩ (by omega)
    have hbr : G.mul (G.mul sk sk1) sk = G.mul (G.mul sk1 sk) sk1 :=
      braidGen_braid (n + 1) ⟨k.1, hk_n⟩ ⟨k.1 + 1, hk1_n⟩ rfl
    have hcore : G.mul (G.mul (G.mul (G.mul sk sk1) (G.mul sk sk)) (G.inv sk1)) (G.inv sk) = G.mul sk1 sk1 := by
      have hmid : G.mul (G.mul sk sk1) (G.mul sk sk) = G.mul (G.mul sk1 sk) (G.mul sk1 sk) := by
        rw [← G.mul_assoc, hbr, G.mul_assoc, G.mul_assoc]
      have hmid2 : G.mul (G.mul sk1 sk) (G.mul sk1 sk) = G.mul (G.mul sk1 sk1) (G.mul sk sk1) := by
        rw [G.mul_assoc sk1 sk (G.mul sk1 sk), ← G.mul_assoc sk sk1 sk, hbr,
            ← G.mul_assoc sk1 (G.mul sk1 sk) sk1, ← G.mul_assoc sk1 sk1 sk, G.mul_assoc]
      rw [hmid, hmid2, G.mul_assoc (G.mul sk1 sk1), G.mul_assoc sk sk1 (G.inv sk1), G.mul_inv, G.mul_one,
          G.mul_assoc (G.mul sk1 sk1), G.mul_inv, G.mul_one]
    change G.mul (G.mul sk (G.mul (G.mul (slideBraid n (k.1 + 1)) (G.mul sk sk)) (G.inv (slideBraid n (k.1 + 1))))) (G.inv sk) =
      G.mul (G.mul r2 (G.mul sk1 sk1)) (G.inv r2)
    rw [hr1, grp_inv_mul_eq]
    have hleft : G.mul sk (G.mul (G.mul r2 sk1) (G.mul sk sk)) = G.mul r2 (G.mul (G.mul sk sk1) (G.mul sk sk)) := by
      calc G.mul sk (G.mul (G.mul r2 sk1) (G.mul sk sk))
          = G.mul (G.mul (G.mul sk r2) sk1) (G.mul sk sk) := by simp only [G.mul_assoc]
        _ = G.mul (G.mul (G.mul r2 sk) sk1) (G.mul sk sk) := by rw [← hfc]
        _ = G.mul r2 (G.mul (G.mul sk sk1) (G.mul sk sk)) := by simp only [G.mul_assoc]
    have hright : G.mul (G.mul (G.inv sk1) (G.inv r2)) (G.inv sk) = G.mul (G.mul (G.inv sk1) (G.inv sk)) (G.inv r2) := by
      have hfc_inv : G.mul (G.inv r2) (G.inv sk) = G.mul (G.inv sk) (G.inv r2) := by
        rw [← grp_inv_mul_eq, ← grp_inv_mul_eq, hfc]
      rw [G.mul_assoc, hfc_inv, ← G.mul_assoc]
    calc G.mul (G.mul sk (G.mul (G.mul (G.mul r2 sk1) (G.mul sk sk)) (G.mul (G.inv sk1) (G.inv r2)))) (G.inv sk)
        = G.mul (G.mul (G.mul sk (G.mul (G.mul r2 sk1) (G.mul sk sk))) (G.mul (G.inv sk1) (G.inv r2))) (G.inv sk) := by
            rw [← G.mul_assoc sk]
      _ = G.mul (G.mul r2 (G.mul (G.mul sk sk1) (G.mul sk sk))) (G.mul (G.mul (G.inv sk1) (G.inv r2)) (G.inv sk)) := by
            rw [hleft, G.mul_assoc]
      _ = G.mul (G.mul r2 (G.mul (G.mul sk sk1) (G.mul sk sk))) (G.mul (G.mul (G.inv sk1) (G.inv sk)) (G.inv r2)) := by
            rw [hright]
      _ = G.mul (G.mul r2 (G.mul (G.mul (G.mul (G.mul sk sk1) (G.mul sk sk)) (G.inv sk1)) (G.inv sk))) (G.inv r2) := by
            simp only [G.mul_assoc]
      _ = G.mul (G.mul r2 (G.mul sk1 sk1)) (G.inv r2) := by rw [hcore]
  · rw [if_neg h1]
    by_cases h2 : j.1 = k.1 + 1
    · rw [if_pos h2, (freeLift (artinPureGen n)).map_mul, grpHom_map_inv (freeLift (artinPureGen n)),
          (freeLift (artinPureGen n)).map_mul, freeLift_gen, freeLift_gen]
      have hj : j = ⟨k.1 + 1, hk1_n⟩ := Fin.ext h2
      rw [hj]
      unfold artinPureGen
      let r2 := slideBraid n (k.1 + 2)
      have hr1 : slideBraid n (k.1 + 1) = G.mul r2 sk1 := slideBraid_step n (k.1 + 1) hk1_n
      have hfc : G.mul r2 sk = G.mul sk r2 := slideBraid_farComm_left n (k.1 + 2) ⟨k.1, hk_n⟩ (by dsimp only; omega)
      have hbr : G.mul (G.mul sk sk1) sk = G.mul (G.mul sk1 sk) sk1 :=
        braidGen_braid (n + 1) ⟨k.1, hk_n⟩ ⟨k.1 + 1, hk1_n⟩ rfl
      have hbr_conj : G.mul (G.mul sk sk1) (G.inv sk) = G.mul (G.mul (G.inv sk1) sk) sk1 := by
        have h1' := congrArg (fun u => G.mul (G.inv sk1) (G.mul u (G.inv sk))) hbr
        simp only [G.mul_assoc, G.mul_inv, G.mul_one, grp_inv_mul_cancel_left] at h1'
        rw [G.mul_assoc, G.mul_assoc]
        exact h1'.symm
      have hcore2 : G.mul (G.mul sk (G.mul sk1 sk1)) (G.inv sk) =
          G.mul (G.mul (G.inv sk1) (G.mul sk sk)) sk1 := by
        have e1 : G.mul (G.mul sk (G.mul sk1 sk1)) (G.inv sk) =
            G.mul (G.mul (G.mul sk sk1) (G.inv sk)) (G.mul (G.mul sk sk1) (G.inv sk)) := by
          simp only [G.mul_assoc, grp_inv_mul_cancel_left]
        rw [e1, hbr_conj]
        simp only [G.mul_assoc, grp_mul_inv_cancel_left]
      change G.mul (G.mul sk (G.mul (G.mul r2 (G.mul sk1 sk1)) (G.inv r2))) (G.inv sk) =
        G.mul (G.inv (G.mul (G.mul r2 (G.mul sk1 sk1)) (G.inv r2)))
          (G.mul (G.mul (G.mul (slideBraid n (k.1 + 1)) (G.mul sk sk)) (G.inv (slideBraid n (k.1 + 1))))
                 (G.mul (G.mul r2 (G.mul sk1 sk1)) (G.inv r2)))
      rw [hr1]
      have hlhs : G.mul (G.mul sk (G.mul (G.mul r2 (G.mul sk1 sk1)) (G.inv r2))) (G.inv sk) =
          G.mul (G.mul r2 (G.mul (G.mul (G.inv sk1) (G.mul sk sk)) sk1)) (G.inv r2) := by
        have hfc_inv : G.mul (G.inv r2) (G.inv sk) = G.mul (G.inv sk) (G.inv r2) := by
          rw [← grp_inv_mul_eq, ← grp_inv_mul_eq, hfc]
        calc G.mul (G.mul sk (G.mul (G.mul r2 (G.mul sk1 sk1)) (G.inv r2))) (G.inv sk)
            = G.mul (G.mul (G.mul sk r2) (G.mul sk1 sk1)) (G.mul (G.inv r2) (G.inv sk)) := by simp only [G.mul_assoc]
          _ = G.mul (G.mul (G.mul r2 sk) (G.mul sk1 sk1)) (G.mul (G.inv sk) (G.inv r2)) := by rw [← hfc, hfc_inv]
          _ = G.mul (G.mul r2 (G.mul (G.mul sk (G.mul sk1 sk1)) (G.inv sk))) (G.inv r2) := by simp only [G.mul_assoc]
          _ = G.mul (G.mul r2 (G.mul (G.mul (G.inv sk1) (G.mul sk sk)) sk1)) (G.inv r2) := by rw [hcore2]
      rw [hlhs]
      rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv]
      simp only [G.mul_assoc, grp_inv_mul_cancel_left]
    · rw [if_neg h2, freeLift_gen]
      unfold artinPureGen
      let rj := slideBraid n (j.1 + 1)
      let sj : G.car := braidGen (n + 1) j
      by_cases hlt : k.1 + 1 < j.1
      · have hfc1 : G.mul rj sk = G.mul sk rj := slideBraid_farComm_left n (j.1 + 1) ⟨k.1, hk_n⟩ (by dsimp only; omega)
        have hfc2 : G.mul sk sj = G.mul sj sk := braidGen_farComm (n + 1) ⟨k.1, hk_n⟩ j (by dsimp only; omega)
        have hfc1_inv : G.mul (G.inv rj) (G.inv sk) = G.mul (G.inv sk) (G.inv rj) := by
          rw [← grp_inv_mul_eq, ← grp_inv_mul_eq, hfc1]
        calc G.mul (G.mul sk (G.mul (G.mul rj (G.mul sj sj)) (G.inv rj))) (G.inv sk)
            = G.mul (G.mul (G.mul sk rj) (G.mul sj sj)) (G.mul (G.inv rj) (G.inv sk)) := by simp only [G.mul_assoc]
          _ = G.mul (G.mul (G.mul rj sk) (G.mul sj sj)) (G.mul (G.inv sk) (G.inv rj)) := by rw [← hfc1, hfc1_inv]
          _ = G.mul (G.mul rj (G.mul (G.mul sk (G.mul sj sj)) (G.inv sk))) (G.inv rj) := by simp only [G.mul_assoc]
          _ = G.mul (G.mul rj (G.mul sj sj)) (G.inv rj) := by
                have hsq : G.mul (G.mul sk (G.mul sj sj)) (G.inv sk) = G.mul sj sj := by
                  calc G.mul (G.mul sk (G.mul sj sj)) (G.inv sk)
                      = G.mul (G.mul (G.mul sk sj) sj) (G.inv sk) := by rw [← G.mul_assoc]
                    _ = G.mul (G.mul (G.mul sj sk) sj) (G.inv sk) := by rw [hfc2]
                    _ = G.mul sj (G.mul (G.mul sk sj) (G.inv sk)) := by simp only [G.mul_assoc]
                    _ = G.mul sj (G.mul (G.mul sj sk) (G.inv sk)) := by rw [hfc2]
                    _ = G.mul sj sj := by rw [G.mul_assoc, G.mul_inv, G.mul_one]
                rw [hsq]
      · have hjk : j.1 < k.1 := by omega
        have hslide : G.mul rj sk1 = G.mul sk rj := by
          have h := slideBraid_mul_gt n (j.1 + 1) ⟨k.1 + 1, hk1_n⟩ (by dsimp only; omega)
          have heq : (⟨k.1 + 1 - 1, by omega⟩ : Fin n) = ⟨k.1, hk_n⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at h
          exact h
        have hslide_inv : G.mul (G.inv rj) (G.inv sk) = G.mul (G.inv sk1) (G.inv rj) := by
          rw [← grp_inv_mul_eq, ← grp_inv_mul_eq, hslide]
        have hfc2 : G.mul sk1 sj = G.mul sj sk1 := (braidGen_farComm (n + 1) j ⟨k.1 + 1, hk1_n⟩ (by dsimp only; omega)).symm
        calc G.mul (G.mul sk (G.mul (G.mul rj (G.mul sj sj)) (G.inv rj))) (G.inv sk)
            = G.mul (G.mul (G.mul sk rj) (G.mul sj sj)) (G.mul (G.inv rj) (G.inv sk)) := by simp only [G.mul_assoc]
          _ = G.mul (G.mul (G.mul rj sk1) (G.mul sj sj)) (G.mul (G.inv sk1) (G.inv rj)) := by rw [← hslide, hslide_inv]
          _ = G.mul (G.mul rj (G.mul (G.mul sk1 (G.mul sj sj)) (G.inv sk1))) (G.inv rj) := by simp only [G.mul_assoc]
          _ = G.mul (G.mul rj (G.mul sj sj)) (G.inv rj) := by
                have hsq : G.mul (G.mul sk1 (G.mul sj sj)) (G.inv sk1) = G.mul sj sj := by
                  calc G.mul (G.mul sk1 (G.mul sj sj)) (G.inv sk1)
                      = G.mul (G.mul (G.mul sk1 sj) sj) (G.inv sk1) := by rw [← G.mul_assoc]
                    _ = G.mul (G.mul (G.mul sj sk1) sj) (G.inv sk1) := by rw [hfc2]
                    _ = G.mul sj (G.mul (G.mul sk1 sj) (G.inv sk1)) := by simp only [G.mul_assoc]
                    _ = G.mul sj (G.mul (G.mul sj sk1) (G.inv sk1)) := by rw [hfc2]
                    _ = G.mul sj sj := by rw [G.mul_assoc, G.mul_inv, G.mul_one]
                rw [hsq]

private lemma artinPure_conj_all (n : Nat) (b : (BraidGrp n).car) (u : (FreeGrp n).car) :
    (BraidGrp (n + 1)).mul ((BraidGrp (n + 1)).mul ((braidEmbed n).fn b) ((freeLift (artinPureGen n)).fn u))
      ((BraidGrp (n + 1)).inv ((braidEmbed n).fn b)) =
    (freeLift (artinPureGen n)).fn ((artinBraidAction n).act b u) := by
  let G := BraidGrp (n + 1)
  have hgen : ∀ (k : Fin (n - 1)) (u : (FreeGrp n).car),
      G.mul (G.mul (braidGen (n + 1) ⟨k.1, by omega⟩) ((freeLift (artinPureGen n)).fn u))
        (G.inv (braidGen (n + 1) ⟨k.1, by omega⟩)) =
      (freeLift (artinPureGen n)).fn ((artinBraidAction n).act (braidGen n k) u) := by
    intro k
    let φ₁ : GrpHom (FreeGrp n) G :=
      ⟨fun u => G.mul (G.mul (braidGen (n + 1) ⟨k.1, by omega⟩) ((freeLift (artinPureGen n)).fn u))
          (G.inv (braidGen (n + 1) ⟨k.1, by omega⟩)),
       fun u₁ u₂ => by
         have hm : (freeLift (artinPureGen n)).fn ((FreeGrp n).mul u₁ u₂) =
             G.mul ((freeLift (artinPureGen n)).fn u₁) ((freeLift (artinPureGen n)).fn u₂) :=
           (freeLift (artinPureGen n)).map_mul u₁ u₂
         rw [hm]
         simp only [G.mul_assoc, grp_inv_mul_cancel_left]⟩
    let φ₂ : GrpHom (FreeGrp n) G :=
      ⟨fun u => (freeLift (artinPureGen n)).fn ((artinBraidAction n).act (braidGen n k) u),
       fun u₁ u₂ => by rw [(artinBraidAction n).act_map_mul, (freeLift (artinPureGen n)).map_mul]⟩
    exact freeHom_ext φ₁ φ₂ (fun j => by
      change G.mul (G.mul (braidGen (n + 1) ⟨k.1, by omega⟩) ((freeLift (artinPureGen n)).fn (freeGen n j)))
          (G.inv (braidGen (n + 1) ⟨k.1, by omega⟩)) = _
      rw [freeLift_gen]
      exact artinPureGen_conj n k j)
  have hgenInv : ∀ (k : Fin (n - 1)) (u : (FreeGrp n).car),
      G.mul (G.mul (G.inv (braidGen (n + 1) ⟨k.1, by omega⟩)) ((freeLift (artinPureGen n)).fn u))
        (braidGen (n + 1) ⟨k.1, by omega⟩) =
      (freeLift (artinPureGen n)).fn ((artinBraidAction n).act ((BraidGrp n).inv (braidGen n k)) u) := by
    intro k u
    let v := (artinBraidAction n).act ((BraidGrp n).inv (braidGen n k)) u
    have hv : (artinBraidAction n).act (braidGen n k) v = u := by
      dsimp [v]; rw [← (artinBraidAction n).act_mul, (BraidGrp n).mul_inv, (artinBraidAction n).act_one]
    have h1 := hgen k v
    rw [hv] at h1
    have h2 := congrArg (fun x => G.mul (G.inv (braidGen (n + 1) ⟨k.1, by omega⟩)) (G.mul x (braidGen (n + 1) ⟨k.1, by omega⟩))) h1.symm
    simp only [G.mul_assoc, grp_inv_mul_cancel_left, G.inv_mul, G.mul_one] at h2
    rw [G.mul_assoc]
    exact h2
  revert u
  induction b using Quot.ind with
  | _ w =>
      change ∀ u : (FreeGrp n).car,
        G.mul (G.mul ((braidEmbed n).fn (mkBraid w)) ((freeLift (artinPureGen n)).fn u))
          (G.inv ((braidEmbed n).fn (mkBraid w))) =
        (freeLift (artinPureGen n)).fn ((artinBraidAction n).act (mkBraid w) u)
      induction w with
      | nil =>
          intro u
          change G.mul (G.mul ((braidEmbed n).fn (BraidGrp n).one) ((freeLift (artinPureGen n)).fn u))
            (G.inv ((braidEmbed n).fn (BraidGrp n).one)) = (freeLift (artinPureGen n)).fn ((artinBraidAction n).act (BraidGrp n).one u)
          rw [grpHom_map_one (braidEmbed n), (artinBraidAction n).act_one, grp_inv_one, G.one_mul, G.mul_one]
      | cons s t ih =>
          intro u
          have hcons : mkBraid (s :: t) = (BraidGrp n).mul (mkBraid [s]) (mkBraid t) := rfl
          rw [hcons, (braidEmbed n).map_mul, (artinBraidAction n).act_mul, grp_inv_mul_eq]
          have hre : G.mul (G.mul (G.mul ((braidEmbed n).fn (mkBraid [s])) ((braidEmbed n).fn (mkBraid t)))
                ((freeLift (artinPureGen n)).fn u))
                (G.mul (G.inv ((braidEmbed n).fn (mkBraid t))) (G.inv ((braidEmbed n).fn (mkBraid [s])))) =
              G.mul (G.mul ((braidEmbed n).fn (mkBraid [s]))
                (G.mul (G.mul ((braidEmbed n).fn (mkBraid t)) ((freeLift (artinPureGen n)).fn u))
                  (G.inv ((braidEmbed n).fn (mkBraid t)))))
                (G.inv ((braidEmbed n).fn (mkBraid [s]))) := by
            simp only [G.mul_assoc]
          rw [hre, ih u]
          cases s with
          | mk k sb =>
              cases sb
              · have hinv : mkBraid [(k, false)] = (BraidGrp n).inv (braidGen n k) := rfl
                rw [hinv, grpHom_map_inv (braidEmbed n), grp_inv_inv, braidEmbed, braidLift_gen]
                exact hgenInv k _
              · change G.mul (G.mul ((braidEmbed n).fn (braidGen n k)) _) (G.inv ((braidEmbed n).fn (braidGen n k))) = _
                rw [braidEmbed, braidLift_gen]
                exact hgen k _

private def combingHom (n : Nat) :
    GrpHom (SemiDirect (FreeGrp n) (BraidGrp n) (artinBraidAction n)) (BraidGrp (n + 1)) where
  fn := fun p => (BraidGrp (n + 1)).mul ((freeLift (artinPureGen n)).fn p.1) ((braidEmbed n).fn p.2)
  map_mul := fun x y => by
    change (BraidGrp (n + 1)).mul ((freeLift (artinPureGen n)).fn ((FreeGrp n).mul x.1 ((artinBraidAction n).act x.2 y.1)))
        ((braidEmbed n).fn ((BraidGrp n).mul x.2 y.2)) = _
    rw [(freeLift (artinPureGen n)).map_mul, (braidEmbed n).map_mul, ← artinPure_conj_all n x.2 y.1]
    simp only [(BraidGrp (n + 1)).mul_assoc, grp_inv_mul_cancel_left]

/-- Right action of `B_{n+1}` on `(F_n ⋊ B_n) × Fin (n + 1)` implementing Artin combing. -/
private abbrev CombingSD (n : Nat) : Grp := SemiDirect (FreeGrp n) (BraidGrp n) (artinBraidAction n)

private abbrev CombingState (n : Nat) := (CombingSD n).car × Fin (n + 1)

private def sdInF (n : Nat) (u : (FreeGrp n).car) : (CombingSD n).car := (u, (BraidGrp n).one)

private def sdInB (n : Nat) (b : (BraidGrp n).car) : (CombingSD n).car := ((FreeGrp n).one, b)

private def combingStep (n : Nat) (k : Fin n) : CombingState n → CombingState n
  | (h, j) =>
      if h1 : k.1 + 1 < j.1 then
        ((CombingSD n).mul h (sdInB n (braidGen n ⟨k.1, by omega⟩)), j)
      else if h2 : k.1 + 1 = j.1 then
        (h, ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
      else if h3 : k.1 = j.1 then
        ((CombingSD n).mul h (sdInF n (freeGen n k)), ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
      else
        ((CombingSD n).mul h (sdInB n (braidGen n ⟨k.1 - 1, by omega⟩)), j)

private def combingStepInv (n : Nat) (k : Fin n) : CombingState n → CombingState n
  | (h, j) =>
      if h1 : k.1 + 1 < j.1 then
        ((CombingSD n).mul h (sdInB n ((BraidGrp n).inv (braidGen n ⟨k.1, by omega⟩))), j)
      else if h2 : k.1 + 1 = j.1 then
        ((CombingSD n).mul h (sdInF n ((FreeGrp n).inv (freeGen n k))), ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
      else if h3 : k.1 = j.1 then
        (h, ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
      else
        ((CombingSD n).mul h (sdInB n ((BraidGrp n).inv (braidGen n ⟨k.1 - 1, by omega⟩))), j)

private lemma combingStep_lt (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h1 : k.1 + 1 < j.1) :
    combingStep n k (h, j) =
    ((CombingSD n).mul h (sdInB n (braidGen n ⟨k.1, by omega⟩)), j) := by
  dsimp only [combingStep]; rw [dif_pos h1]

private lemma combingStep_eq_succ (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h2 : k.1 + 1 = j.1) :
    combingStep n k (h, j) = (h, ⟨k.1, Nat.lt_succ_of_lt k.2⟩) := by
  dsimp only [combingStep]; rw [dif_neg (by omega), dif_pos h2]

private lemma combingStep_eq (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h3 : k.1 = j.1) :
    combingStep n k (h, j) =
    ((CombingSD n).mul h (sdInF n (freeGen n k)), ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := by
  dsimp only [combingStep]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos h3]

private lemma combingStep_gt (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h4 : j.1 < k.1) :
    combingStep n k (h, j) =
    ((CombingSD n).mul h (sdInB n (braidGen n ⟨k.1 - 1, by omega⟩)), j) := by
  dsimp only [combingStep]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

private lemma combingStepInv_lt (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h1 : k.1 + 1 < j.1) :
    combingStepInv n k (h, j) =
    ((CombingSD n).mul h (sdInB n ((BraidGrp n).inv (braidGen n ⟨k.1, by omega⟩))), j) := by
  dsimp only [combingStepInv]; rw [dif_pos h1]

private lemma combingStepInv_eq_succ (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h2 : k.1 + 1 = j.1) :
    combingStepInv n k (h, j) =
    ((CombingSD n).mul h (sdInF n ((FreeGrp n).inv (freeGen n k))), ⟨k.1, Nat.lt_succ_of_lt k.2⟩) := by
  dsimp only [combingStepInv]; rw [dif_neg (by omega), dif_pos h2]

private lemma combingStepInv_eq (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h3 : k.1 = j.1) :
    combingStepInv n k (h, j) = (h, ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := by
  dsimp only [combingStepInv]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos h3]

private lemma combingStepInv_gt (n : Nat) (k : Fin n) (h : (CombingSD n).car)
    (j : Fin (n + 1)) (h4 : j.1 < k.1) :
    combingStepInv n k (h, j) =
    ((CombingSD n).mul h (sdInB n ((BraidGrp n).inv (braidGen n ⟨k.1 - 1, by omega⟩))), j) := by
  dsimp only [combingStepInv]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

private def combingEvalWord (n : Nat) : List (SignedGen (Fin n)) → CombingState n → CombingState n
  | [], st => st
  | (k, true) :: t, st => combingEvalWord n t (combingStep n k st)
  | (k, false) :: t, st => combingEvalWord n t (combingStepInv n k st)

private lemma combingEvalWord_append (n : Nat) (u v : List (SignedGen (Fin n))) (st : CombingState n) :
    combingEvalWord n (u ++ v) st = combingEvalWord n v (combingEvalWord n u st) := by
  induction u generalizing st with
  | nil => rfl
  | cons s t ih =>
      cases s with
      | mk k b => cases b <;> exact ih _

private lemma sd_mul_oneB (n : Nat) (b₁ b₂ : (BraidGrp n).car) :
    (CombingSD n).mul (sdInB n b₁) (sdInB n b₂) = sdInB n ((BraidGrp n).mul b₁ b₂) := by
  apply Prod.ext
  · change (FreeGrp n).mul (FreeGrp n).one ((artinBraidAction n).act b₁ (FreeGrp n).one) = (FreeGrp n).one
    rw [(FreeGrp n).one_mul]
    exact grpHom_map_one ⟨(artinBraidAction n).act b₁, (artinBraidAction n).act_map_mul b₁⟩
  · rfl

private lemma sd_mul_F1 (n : Nat) (u₁ u₂ : (FreeGrp n).car) :
    (CombingSD n).mul (sdInF n u₁) (sdInF n u₂) = sdInF n ((FreeGrp n).mul u₁ u₂) := by
  apply Prod.ext
  · change (FreeGrp n).mul u₁ ((artinBraidAction n).act (BraidGrp n).one u₂) = (FreeGrp n).mul u₁ u₂
    rw [(artinBraidAction n).act_one]
  · change (BraidGrp n).mul (BraidGrp n).one (BraidGrp n).one = (BraidGrp n).one
    exact (BraidGrp n).one_mul _

private lemma sdInB_one (n : Nat) : sdInB n (BraidGrp n).one = (CombingSD n).one := rfl

private lemma sdInF_one (n : Nat) : sdInF n (FreeGrp n).one = (CombingSD n).one := rfl

private lemma combingStep_inv_left (n : Nat) (k : Fin n) (st : CombingState n) :
    combingStepInv n k (combingStep n k st) = st := by
  rcases st with ⟨h, j⟩
  by_cases h1 : k.1 + 1 < j.1
  · rw [combingStep_lt n k h j h1, combingStepInv_lt n k _ j h1, (CombingSD n).mul_assoc, sd_mul_oneB,
        (BraidGrp n).mul_inv, sdInB_one, (CombingSD n).mul_one]
  · by_cases h2 : k.1 + 1 = j.1
    · rw [combingStep_eq_succ n k h j h2, combingStepInv_eq n k h _ rfl]
      exact Prod.ext rfl (Fin.ext h2)
    · by_cases h3 : k.1 = j.1
      · rw [combingStep_eq n k h j h3, combingStepInv_eq_succ n k _ _ rfl, (CombingSD n).mul_assoc, sd_mul_F1,
            (FreeGrp n).mul_inv, sdInF_one, (CombingSD n).mul_one]
        exact Prod.ext rfl (Fin.ext h3)
      · have h4 : j.1 < k.1 := by omega
        rw [combingStep_gt n k h j h4, combingStepInv_gt n k _ j h4, (CombingSD n).mul_assoc, sd_mul_oneB,
            (BraidGrp n).mul_inv, sdInB_one, (CombingSD n).mul_one]

private lemma combingStep_inv_right (n : Nat) (k : Fin n) (st : CombingState n) :
    combingStep n k (combingStepInv n k st) = st := by
  rcases st with ⟨h, j⟩
  by_cases h1 : k.1 + 1 < j.1
  · rw [combingStepInv_lt n k h j h1, combingStep_lt n k _ j h1, (CombingSD n).mul_assoc, sd_mul_oneB,
        (BraidGrp n).inv_mul, sdInB_one, (CombingSD n).mul_one]
  · by_cases h2 : k.1 + 1 = j.1
    · rw [combingStepInv_eq_succ n k h j h2, combingStep_eq n k _ _ rfl, (CombingSD n).mul_assoc, sd_mul_F1,
          (FreeGrp n).inv_mul, sdInF_one, (CombingSD n).mul_one]
      exact Prod.ext rfl (Fin.ext h2)
    · by_cases h3 : k.1 = j.1
      · rw [combingStepInv_eq n k h j h3, combingStep_eq_succ n k h _ rfl]
        exact Prod.ext rfl (Fin.ext h3)
      · have h4 : j.1 < k.1 := by omega
        rw [combingStepInv_gt n k h j h4, combingStep_gt n k _ j h4, (CombingSD n).mul_assoc, sd_mul_oneB,
            (BraidGrp n).inv_mul, sdInB_one, (CombingSD n).mul_one]

private lemma sd_mul_gen_comm (n : Nat) (k : Fin (n - 1)) (j : Fin n)
    (hne1 : j.1 ≠ k.1) (hne2 : j.1 ≠ k.1 + 1) :
    (CombingSD n).mul (sdInB n (braidGen n k)) (sdInF n (freeGen n j)) =
    (CombingSD n).mul (sdInF n (freeGen n j)) (sdInB n (braidGen n k)) := by
  apply Prod.ext
  · change (FreeGrp n).mul (FreeGrp n).one ((artinBraidAction n).act (braidGen n k) (freeGen n j)) =
      (FreeGrp n).mul (freeGen n j) ((artinBraidAction n).act (BraidGrp n).one (FreeGrp n).one)
    rw [(FreeGrp n).one_mul, (artinBraidAction n).act_one, (FreeGrp n).mul_one]
    change ((artinBraidRep n).fn (braidGen n k)).toFun (freeGen n j) = freeGen n j
    rw [artinBraidRep, braidLift_gen]
    change (artinGenHom n k).fn (freeGen n j) = freeGen n j
    rw [artinGenHom_gen, if_neg hne1, if_neg hne2]
  · change (BraidGrp n).mul (braidGen n k) (BraidGrp n).one = (BraidGrp n).mul (BraidGrp n).one (braidGen n k)
    rw [(BraidGrp n).mul_one, (BraidGrp n).one_mul]

private lemma combingStep_farComm (n : Nat) (k₁ k₂ : Fin n) (hfar : k₁.1 + 2 ≤ k₂.1) (st : CombingState n) :
    combingStep n k₂ (combingStep n k₁ st) = combingStep n k₁ (combingStep n k₂ st) := by
  rcases st with ⟨h, j⟩
  have hk1 := k₁.2; have hk2 := k₂.2; have hj := j.2
  by_cases hj1 : j.1 < k₁.1
  · rw [combingStep_gt n k₁ h j hj1, combingStep_gt n k₂ _ j (by omega),
        combingStep_gt n k₂ h j (by omega), combingStep_gt n k₁ _ j hj1,
        (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, sd_mul_oneB, sd_mul_oneB,
        braidGen_farComm n ⟨k₁.1 - 1, by omega⟩ ⟨k₂.1 - 1, by omega⟩ (by dsimp only; omega)]
  · by_cases hj2 : j.1 = k₁.1
    · rw [combingStep_eq n k₁ h j hj2.symm, combingStep_gt n k₂ _ _ (by dsimp only; omega),
          combingStep_gt n k₂ h j (by omega), combingStep_eq n k₁ _ j hj2.symm,
          (CombingSD n).mul_assoc, (CombingSD n).mul_assoc,
          (sd_mul_gen_comm n ⟨k₂.1 - 1, by omega⟩ k₁ (by dsimp only; omega) (by dsimp only; omega)).symm]
    · by_cases hj3 : j.1 = k₁.1 + 1
      · rw [combingStep_eq_succ n k₁ h j hj3.symm, combingStep_gt n k₂ h _ (by dsimp only; omega),
            combingStep_gt n k₂ h j (by omega), combingStep_eq_succ n k₁ _ j hj3.symm]
      · by_cases hj4 : j.1 < k₂.1
        · rw [combingStep_lt n k₁ h j (by omega), combingStep_gt n k₂ _ j hj4,
              combingStep_gt n k₂ h j hj4, combingStep_lt n k₁ _ j (by omega),
              (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, sd_mul_oneB, sd_mul_oneB,
              braidGen_farComm n ⟨k₁.1, by omega⟩ ⟨k₂.1 - 1, by omega⟩ (by dsimp only; omega)]
        · by_cases hj5 : j.1 = k₂.1
          · rw [combingStep_lt n k₁ h j (by omega), combingStep_eq n k₂ _ j hj5.symm,
                combingStep_eq n k₂ h j hj5.symm, combingStep_lt n k₁ _ _ (by dsimp only; omega),
                (CombingSD n).mul_assoc, (CombingSD n).mul_assoc,
                sd_mul_gen_comm n ⟨k₁.1, by omega⟩ k₂ (by dsimp only; omega) (by dsimp only; omega)]
          · by_cases hj6 : j.1 = k₂.1 + 1
            · rw [combingStep_lt n k₁ h j (by omega), combingStep_eq_succ n k₂ _ j hj6.symm,
                  combingStep_eq_succ n k₂ h j hj6.symm, combingStep_lt n k₁ h _ (by dsimp only; omega)]
            · rw [combingStep_lt n k₁ h j (by omega), combingStep_lt n k₂ _ j (by omega),
                  combingStep_lt n k₂ h j (by omega), combingStep_lt n k₁ _ j (by omega),
                  (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, sd_mul_oneB, sd_mul_oneB,
                  braidGen_farComm n ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ hfar]

private lemma combingStep_braid (n : Nat) (k₁ k₂ : Fin n) (hbr : k₁.1 + 1 = k₂.1) (st : CombingState n) :
    combingStep n k₁ (combingStep n k₂ (combingStep n k₁ st)) =
    combingStep n k₂ (combingStep n k₁ (combingStep n k₂ st)) := by
  rcases st with ⟨h, j⟩
  have hk1 := k₁.2; have hk2 := k₂.2; have hj := j.2
  by_cases hj1 : j.1 < k₁.1
  · rw [combingStep_gt n k₁ h j hj1, combingStep_gt n k₂ _ j (by omega), combingStep_gt n k₁ _ j hj1,
        combingStep_gt n k₂ h j (by omega), combingStep_gt n k₁ _ j hj1, combingStep_gt n k₂ _ j (by omega),
        (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, (CombingSD n).mul_assoc,
        sd_mul_oneB, sd_mul_oneB, sd_mul_oneB, sd_mul_oneB,
        ← (BraidGrp n).mul_assoc, ← (BraidGrp n).mul_assoc,
        braidGen_braid n ⟨k₁.1 - 1, by omega⟩ ⟨k₂.1 - 1, by omega⟩ (by dsimp only; omega)]
  · by_cases hj2 : j.1 = k₁.1
    · rw [combingStep_eq n k₁ h j hj2.symm, combingStep_eq n k₂ _ _ hbr.symm,
          combingStep_lt n k₁ _ _ (by dsimp only; omega),
          combingStep_gt n k₂ h j (by omega), combingStep_eq n k₁ _ j hj2.symm,
          combingStep_eq n k₂ _ _ hbr.symm,
          (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, (CombingSD n).mul_assoc]
      apply Prod.ext
      · dsimp only
        apply congrArg ((CombingSD n).mul h)
        have heq1 : (⟨k₂.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨k₁.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq1, sd_mul_F1]
        apply Prod.ext
        · change (FreeGrp n).mul (freeGen n k₁) ((artinBraidAction n).act (BraidGrp n).one
              ((FreeGrp n).mul (freeGen n k₂) ((artinBraidAction n).act (BraidGrp n).one (FreeGrp n).one))) =
            (FreeGrp n).mul (FreeGrp n).one ((artinBraidAction n).act (braidGen n ⟨k₁.1, by omega⟩)
              ((FreeGrp n).mul (freeGen n k₁) (freeGen n k₂)))
          rw [(artinBraidAction n).act_one, (artinBraidAction n).act_one, (FreeGrp n).mul_one, (FreeGrp n).one_mul,
              (artinBraidAction n).act_map_mul]
          change (FreeGrp n).mul (freeGen n k₁) (freeGen n k₂) =
            (FreeGrp n).mul ((artinGenHom n ⟨k₁.1, by omega⟩).fn (freeGen n k₁))
              ((artinGenHom n ⟨k₁.1, by omega⟩).fn (freeGen n k₂))
          rw [artinGenHom_gen, artinGenHom_gen]; dsimp only
          rw [if_pos rfl, if_neg (by omega), if_pos hbr.symm, grp_mul_inv_cancel_left]
          have ek2 : (⟨k₁.1 + 1, by omega⟩ : Fin n) = k₂ := Fin.ext hbr
          rw [ek2]
        · change (BraidGrp n).mul (BraidGrp n).one ((BraidGrp n).mul (BraidGrp n).one (braidGen n ⟨k₁.1, by omega⟩)) =
            (BraidGrp n).mul (braidGen n ⟨k₁.1, by omega⟩) (BraidGrp n).one
          rw [(BraidGrp n).one_mul, (BraidGrp n).one_mul, (BraidGrp n).mul_one]
      · rfl
    · by_cases hj3 : j.1 = k₁.1 + 1
      · rw [combingStep_eq_succ n k₁ h j hj3.symm, combingStep_gt n k₂ h _ (by dsimp only; omega),
            combingStep_eq n k₁ _ _ rfl,
            combingStep_eq n k₂ h j (by omega), combingStep_lt n k₁ _ _ (by dsimp only; omega),
            combingStep_eq_succ n k₂ _ _ rfl,
            (CombingSD n).mul_assoc, (CombingSD n).mul_assoc]
        apply Prod.ext
        · dsimp only
          apply congrArg ((CombingSD n).mul h)
          have heq1 : (⟨k₂.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨k₁.1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1]
          apply Prod.ext
          · change (FreeGrp n).mul (FreeGrp n).one ((artinBraidAction n).act (braidGen n ⟨k₁.1, by omega⟩) (freeGen n k₁)) =
              (FreeGrp n).mul (freeGen n k₂) ((artinBraidAction n).act (BraidGrp n).one (FreeGrp n).one)
            rw [(FreeGrp n).one_mul, (artinBraidAction n).act_one, (FreeGrp n).mul_one]
            change (artinGenHom n ⟨k₁.1, by omega⟩).fn (freeGen n k₁) = freeGen n k₂
            rw [artinGenHom_gen]; dsimp only; rw [if_pos rfl]
            exact congrArg (freeGen n) (Fin.ext hbr)
          · change (BraidGrp n).mul (braidGen n ⟨k₁.1, by omega⟩) (BraidGrp n).one =
              (BraidGrp n).mul (BraidGrp n).one (braidGen n ⟨k₁.1, by omega⟩)
            rw [(BraidGrp n).mul_one, (BraidGrp n).one_mul]
        · exact Fin.ext hbr
      · by_cases hj4 : j.1 = k₁.1 + 2
        · rw [combingStep_lt n k₁ h j (by omega), combingStep_eq_succ n k₂ _ j (by omega),
              combingStep_eq_succ n k₁ _ _ hbr,
              combingStep_eq_succ n k₂ h j (by omega), combingStep_eq_succ n k₁ h _ hbr,
              combingStep_gt n k₂ h _ (by dsimp only; omega)]
          have heq1 : (⟨k₂.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨k₁.1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1]
        · rw [combingStep_lt n k₁ h j (by omega), combingStep_lt n k₂ _ j (by omega), combingStep_lt n k₁ _ j (by omega),
              combingStep_lt n k₂ h j (by omega), combingStep_lt n k₁ _ j (by omega), combingStep_lt n k₂ _ j (by omega),
              (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, (CombingSD n).mul_assoc, (CombingSD n).mul_assoc,
              sd_mul_oneB, sd_mul_oneB, sd_mul_oneB, sd_mul_oneB,
              ← (BraidGrp n).mul_assoc, ← (BraidGrp n).mul_assoc,
              braidGen_braid n ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ hbr]

private def combingRightAct (n : Nat) (w : (BraidGrp (n + 1)).car) : CombingState n → CombingState n :=
  Quot.lift (r := BraidRel (n + 1)) (combingEvalWord n) (fun u v h => by
    funext st
    cases h with
    | cancel l₁ l₂ a b =>
        rw [combingEvalWord_append, combingEvalWord_append, combingEvalWord_append]
        congr 1
        cases b
        · simp only [Bool.not_false, combingEvalWord]; exact combingStep_inv_right n a _
        · simp only [Bool.not_true, combingEvalWord]; exact combingStep_inv_left n a _
    | farComm l₁ l₂ k₁ k₂ b hfar =>
        rw [combingEvalWord_append, combingEvalWord_append, combingEvalWord_append, combingEvalWord_append]
        congr 1
        cases b
        · dsimp [combingEvalWord]
          let s0 := combingEvalWord n l₁ st
          have hfwd := combingStep_farComm n k₁ k₂ hfar (combingStepInv n k₁ (combingStepInv n k₂ s0))
          rw [combingStep_inv_right, combingStep_inv_right] at hfwd
          have h1 := congrArg (fun x => combingStepInv n k₂ (combingStepInv n k₁ x)) hfwd.symm
          rw [combingStep_inv_left, combingStep_inv_left] at h1
          exact h1.symm
        · dsimp [combingEvalWord]; exact combingStep_farComm n k₁ k₂ hfar _
    | braid l₁ l₂ k₁ k₂ b hbr =>
        rw [combingEvalWord_append, combingEvalWord_append, combingEvalWord_append, combingEvalWord_append]
        congr 1
        cases b
        · dsimp [combingEvalWord]
          let s0 := combingEvalWord n l₁ st
          have hfwd := combingStep_braid n k₁ k₂ hbr (combingStepInv n k₁ (combingStepInv n k₂ (combingStepInv n k₁ s0)))
          rw [combingStep_inv_right, combingStep_inv_right, combingStep_inv_right] at hfwd
          have h1 := congrArg (fun x => combingStepInv n k₂ (combingStepInv n k₁ (combingStepInv n k₂ x))) hfwd.symm
          rw [combingStep_inv_left, combingStep_inv_left, combingStep_inv_left] at h1
          exact h1
        · dsimp [combingEvalWord]; exact combingStep_braid n k₁ k₂ hbr _) w

private lemma combingRightAct_mul (n : Nat) (w₁ w₂ : (BraidGrp (n + 1)).car) (st : CombingState n) :
    combingRightAct n ((BraidGrp (n + 1)).mul w₁ w₂) st =
    combingRightAct n w₂ (combingRightAct n w₁ st) := by
  induction w₁ using Quot.ind with
  | _ u =>
    induction w₂ using Quot.ind with
    | _ v => exact combingEvalWord_append n u v st

private lemma combingRightAct_leftMul (n : Nat) (w : (BraidGrp (n + 1)).car)
    (h₁ h₂ : (CombingSD n).car) (j : Fin (n + 1)) :
    combingRightAct n w ((CombingSD n).mul h₁ h₂, j) =
    ((CombingSD n).mul h₁ (combingRightAct n w (h₂, j)).1, (combingRightAct n w (h₂, j)).2) := by
  have hstep : ∀ (k : Fin n) (h₂ : (CombingSD n).car) (j : Fin (n + 1)),
      combingStep n k ((CombingSD n).mul h₁ h₂, j) = ((CombingSD n).mul h₁ (combingStep n k (h₂, j)).1, (combingStep n k (h₂, j)).2) := by
    intro k h₂ j
    by_cases c1 : k.1 + 1 < j.1
    · rw [combingStep_lt n k _ j c1, combingStep_lt n k _ j c1]; exact Prod.ext ((CombingSD n).mul_assoc _ _ _) rfl
    · by_cases c2 : k.1 + 1 = j.1
      · rw [combingStep_eq_succ n k _ j c2, combingStep_eq_succ n k _ j c2]
      · by_cases c3 : k.1 = j.1
        · rw [combingStep_eq n k _ j c3, combingStep_eq n k _ j c3]; exact Prod.ext ((CombingSD n).mul_assoc _ _ _) rfl
        · have c4 : j.1 < k.1 := by omega
          rw [combingStep_gt n k _ j c4, combingStep_gt n k _ j c4]; exact Prod.ext ((CombingSD n).mul_assoc _ _ _) rfl
  have hstepInv : ∀ (k : Fin n) (h₂ : (CombingSD n).car) (j : Fin (n + 1)),
      combingStepInv n k ((CombingSD n).mul h₁ h₂, j) = ((CombingSD n).mul h₁ (combingStepInv n k (h₂, j)).1, (combingStepInv n k (h₂, j)).2) := by
    intro k h₂ j
    by_cases c1 : k.1 + 1 < j.1
    · rw [combingStepInv_lt n k _ j c1, combingStepInv_lt n k _ j c1]; exact Prod.ext ((CombingSD n).mul_assoc _ _ _) rfl
    · by_cases c2 : k.1 + 1 = j.1
      · rw [combingStepInv_eq_succ n k _ j c2, combingStepInv_eq_succ n k _ j c2]; exact Prod.ext ((CombingSD n).mul_assoc _ _ _) rfl
      · by_cases c3 : k.1 = j.1
        · rw [combingStepInv_eq n k _ j c3, combingStepInv_eq n k _ j c3]
        · have c4 : j.1 < k.1 := by omega
          rw [combingStepInv_gt n k _ j c4, combingStepInv_gt n k _ j c4]; exact Prod.ext ((CombingSD n).mul_assoc _ _ _) rfl
  revert h₂ j
  induction w using Quot.ind with
  | _ u =>
      induction u with
      | nil => intro _ _; rfl
      | cons s t ih =>
          intro h₂ j
          cases s with
          | mk k b =>
              cases b
              · change combingEvalWord n t (combingStepInv n k ((CombingSD n).mul h₁ h₂, j)) = _
                rw [hstepInv]; exact ih _ _
              · change combingEvalWord n t (combingStep n k ((CombingSD n).mul h₁ h₂, j)) = _
                rw [hstep]; exact ih _ _

private lemma combingRightAct_sound (n : Nat) (w : (BraidGrp (n + 1)).car) (st : CombingState n) :
    let st' := combingRightAct n w st
    (BraidGrp (n + 1)).mul ((combingHom n).fn st'.1) (slideBraid n st'.2.1) =
    (BraidGrp (n + 1)).mul ((BraidGrp (n + 1)).mul ((combingHom n).fn st.1) (slideBraid n st.2.1)) w := by
  let G := BraidGrp (n + 1)
  have hgen : ∀ (k : Fin n) (st : CombingState n),
      let st' := combingStep n k st
      G.mul ((combingHom n).fn st'.1) (slideBraid n st'.2.1) =
      G.mul (G.mul ((combingHom n).fn st.1) (slideBraid n st.2.1)) (braidGen (n + 1) k) := by
    intro k ⟨h, j⟩
    dsimp only
    by_cases h1 : k.1 + 1 < j.1
    · rw [combingStep_lt n k h j h1]; dsimp only
      rw [(combingHom n).map_mul, G.mul_assoc]
      have hch : (combingHom n).fn (sdInB n (braidGen n ⟨k.1, by omega⟩)) = braidGen (n + 1) k := by
        change G.mul ((freeLift (artinPureGen n)).fn (FreeGrp n).one) ((braidEmbed n).fn (braidGen n ⟨k.1, by omega⟩)) = _
        rw [grpHom_map_one (freeLift (artinPureGen n)), G.one_mul, braidEmbed, braidLift_gen]
        exact congrArg (braidGen (n + 1)) (Fin.ext rfl)
      rw [hch, G.mul_assoc]
      exact congrArg (G.mul ((combingHom n).fn h)) (slideBraid_farComm_left n j.1 k h1).symm
    · by_cases h2 : k.1 + 1 = j.1
      · rw [combingStep_eq_succ n k h j h2]; dsimp only
        rw [G.mul_assoc]
        apply congrArg (G.mul ((combingHom n).fn h))
        rw [← h2]
        exact slideBraid_step n k.1 k.2
      · by_cases h3 : k.1 = j.1
        · rw [combingStep_eq n k h j h3]; dsimp only
          rw [(combingHom n).map_mul, G.mul_assoc]
          have hch : (combingHom n).fn (sdInF n (freeGen n k)) = artinPureGen n k := by
            change G.mul ((freeLift (artinPureGen n)).fn (freeGen n k)) ((braidEmbed n).fn (BraidGrp n).one) = _
            rw [freeLift_gen, grpHom_map_one (braidEmbed n), G.mul_one]
          rw [hch, G.mul_assoc]
          apply congrArg (G.mul ((combingHom n).fn h))
          unfold artinPureGen
          rw [G.mul_assoc, G.inv_mul, G.mul_one, ← h3, slideBraid_step n k.1 k.2, G.mul_assoc]
          exact congrArg (fun x => G.mul (slideBraid n (k.1 + 1)) (G.mul x (braidGen (n + 1) k)))
            (congrArg (braidGen (n + 1)) (Fin.ext rfl))
        · have h4 : j.1 < k.1 := by omega
          rw [combingStep_gt n k h j h4]; dsimp only
          rw [(combingHom n).map_mul, G.mul_assoc]
          have hch : (combingHom n).fn (sdInB n (braidGen n ⟨k.1 - 1, by omega⟩)) =
              braidGen (n + 1) ⟨k.1 - 1, by omega⟩ := by
            change G.mul ((freeLift (artinPureGen n)).fn (FreeGrp n).one)
              ((braidEmbed n).fn (braidGen n ⟨k.1 - 1, by omega⟩)) = _
            rw [grpHom_map_one (freeLift (artinPureGen n)), G.one_mul, braidEmbed, braidLift_gen]
          rw [hch, G.mul_assoc]
          exact congrArg (G.mul ((combingHom n).fn h)) (slideBraid_mul_gt n j.1 k h4).symm
  have hgenInv : ∀ (k : Fin n) (st : CombingState n),
      let st' := combingStepInv n k st
      G.mul ((combingHom n).fn st'.1) (slideBraid n st'.2.1) =
      G.mul (G.mul ((combingHom n).fn st.1) (slideBraid n st.2.1)) (G.inv (braidGen (n + 1) k)) := by
    intro k st
    have h1 := hgen k (combingStepInv n k st)
    dsimp only at h1
    rw [combingStep_inv_right] at h1
    have h2 := congrArg (fun x => G.mul x (G.inv (braidGen (n + 1) k))) h1
    rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, ← G.mul_assoc] at h2
    exact h2.symm
  revert st
  induction w using Quot.ind with
  | _ u =>
      change ∀ st : CombingState n,
        G.mul ((combingHom n).fn (combingRightAct n (mkBraid u) st).1) (slideBraid n (combingRightAct n (mkBraid u) st).2.1) =
        G.mul (G.mul ((combingHom n).fn st.1) (slideBraid n st.2.1)) (mkBraid u)
      induction u with
      | nil => intro st; exact (G.mul_one _).symm
      | cons s t ih =>
          intro st
          have hcons : mkBraid (s :: t) = G.mul (mkBraid [s]) (mkBraid t) := rfl
          rw [hcons, ← G.mul_assoc]
          cases s with
          | mk k b =>
              cases b
              · have h1 := ih (combingStepInv n k st)
                have h2 := hgenInv k st
                dsimp only at h2
                change G.mul ((combingHom n).fn (combingRightAct n (mkBraid t) (combingStepInv n k st)).1)
                  (slideBraid n (combingRightAct n (mkBraid t) (combingStepInv n k st)).2.1) =
                  G.mul (G.mul (G.mul ((combingHom n).fn st.1) (slideBraid n st.2.1)) (G.inv (braidGen (n + 1) k))) (mkBraid t)
                rw [← h2]
                exact h1
              · have h1 := ih (combingStep n k st)
                have h2 := hgen k st
                dsimp only at h2
                change G.mul ((combingHom n).fn (combingRightAct n (mkBraid t) (combingStep n k st)).1)
                  (slideBraid n (combingRightAct n (mkBraid t) (combingStep n k st)).2.1) =
                  G.mul (G.mul (G.mul ((combingHom n).fn st.1) (slideBraid n st.2.1)) (braidGen (n + 1) k)) (mkBraid t)
                rw [← h2]
                exact h1

private lemma combingRightAct_slide (n : Nat) : ∀ (j : Nat) (hj : j ≤ n),
    combingRightAct n (slideBraid n j) ((CombingSD n).one, ⟨n, Nat.lt_succ_self n⟩) =
    ((CombingSD n).one, ⟨j, Nat.lt_succ_of_le hj⟩) := by
  intro j hj
  have hrec : ∀ (d : Nat) (j : Nat) (hj : j ≤ n), n - j = d →
      combingRightAct n (slideBraid n j) ((CombingSD n).one, ⟨n, Nat.lt_succ_self n⟩) =
      ((CombingSD n).one, ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro d
    induction d with
    | zero =>
        intro j hj hd
        have heq : j = n := by omega
        subst heq
        rw [slideBraid_eq_one]; rfl
    | succ d' ih =>
        intro j hj hd
        have hlt : j < n := by omega
        rw [slideBraid_step n j hlt, combingRightAct_mul, ih (j + 1) hlt (by omega)]
        exact combingStep_eq_succ n ⟨j, hlt⟩ _ _ rfl
  exact hrec (n - j) j hj rfl

private lemma combingRightAct_combingHom (n : Nat) (h : (CombingSD n).car) :
    combingRightAct n ((combingHom n).fn h) ((CombingSD n).one, ⟨n, Nat.lt_succ_self n⟩) =
    (h, ⟨n, Nat.lt_succ_self n⟩) := by
  let e : CombingState n := ((CombingSD n).one, ⟨n, Nat.lt_succ_self n⟩)
  have hcomp : ∀ (w₁ w₂ : (BraidGrp (n + 1)).car) (x y : (CombingSD n).car),
      combingRightAct n w₁ e = (x, ⟨n, Nat.lt_succ_self n⟩) →
      combingRightAct n w₂ e = (y, ⟨n, Nat.lt_succ_self n⟩) →
      combingRightAct n ((BraidGrp (n + 1)).mul w₁ w₂) e = ((CombingSD n).mul x y, ⟨n, Nat.lt_succ_self n⟩) := by
    intro w₁ w₂ x y h1 h2
    rw [combingRightAct_mul, h1]
    have h3 := combingRightAct_leftMul n w₂ x (CombingSD n).one ⟨n, Nat.lt_succ_self n⟩
    rw [(CombingSD n).mul_one] at h3
    rw [h3, h2]
  have hinv : ∀ (w : (BraidGrp (n + 1)).car) (x : (CombingSD n).car),
      combingRightAct n w e = (x, ⟨n, Nat.lt_succ_self n⟩) →
      combingRightAct n ((BraidGrp (n + 1)).inv w) e = ((CombingSD n).inv x, ⟨n, Nat.lt_succ_self n⟩) := by
    intro w x h1
    have h2 : combingRightAct n w ((CombingSD n).inv x, ⟨n, Nat.lt_succ_self n⟩) = e := by
      have h3 := combingRightAct_leftMul n w ((CombingSD n).inv x) (CombingSD n).one ⟨n, Nat.lt_succ_self n⟩
      rw [(CombingSD n).mul_one] at h3
      rw [h3, h1, (CombingSD n).inv_mul]
    have h4 := congrArg (combingRightAct n ((BraidGrp (n + 1)).inv w)) h2
    rw [← combingRightAct_mul, (BraidGrp (n + 1)).mul_inv] at h4
    exact h4.symm
  have hA : ∀ j : Fin n,
      combingRightAct n (artinPureGen n j) e = (sdInF n (freeGen n j), ⟨n, Nat.lt_succ_self n⟩) := by
    intro j
    unfold artinPureGen
    let r := slideBraid n (j.1 + 1)
    let s := braidGen (n + 1) j
    rw [combingRightAct_mul, combingRightAct_mul, combingRightAct_slide n (j.1 + 1) j.2]
    have hsq : combingRightAct n ((BraidGrp (n + 1)).mul s s) ((CombingSD n).one, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) =
        (sdInF n (freeGen n j), ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
      rw [combingRightAct_mul]
      change combingStep n j (combingStep n j ((CombingSD n).one, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) = _
      rw [combingStep_eq_succ n j (CombingSD n).one _ rfl, combingStep_eq n j (CombingSD n).one _ rfl,
          (CombingSD n).one_mul]
    rw [hsq]
    have hback : combingRightAct n ((BraidGrp (n + 1)).inv r) ((CombingSD n).one, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) = e := by
      have h1 := congrArg (combingRightAct n ((BraidGrp (n + 1)).inv r)) (combingRightAct_slide n (j.1 + 1) j.2)
      rw [← combingRightAct_mul, (BraidGrp (n + 1)).mul_inv] at h1
      exact h1.symm
    have hleft := combingRightAct_leftMul n ((BraidGrp (n + 1)).inv r) (sdInF n (freeGen n j)) (CombingSD n).one ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    rw [(CombingSD n).mul_one] at hleft
    rw [hleft, hback, (CombingSD n).mul_one]
  have hF : ∀ u : (FreeGrp n).car,
      combingRightAct n ((freeLift (artinPureGen n)).fn u) e = (sdInF n u, ⟨n, Nat.lt_succ_self n⟩) := by
    intro u
    induction u using Quot.ind with
    | _ w =>
        change combingRightAct n ((freeLift (artinPureGen n)).fn (mkFree w)) e = (sdInF n (mkFree w), ⟨n, Nat.lt_succ_self n⟩)
        induction w with
        | nil => rfl
        | cons s t ih =>
            have hcons : mkFree (s :: t) = (FreeGrp n).mul (mkFree [s]) (mkFree t) := rfl
            rw [hcons, (freeLift (artinPureGen n)).map_mul]
            have hs : combingRightAct n ((freeLift (artinPureGen n)).fn (mkFree [s])) e =
                (sdInF n (mkFree [s]), ⟨n, Nat.lt_succ_self n⟩) := by
              cases s with
              | mk j sb =>
                  cases sb
                  · have hinv0 : mkFree [(j, false)] = (FreeGrp n).inv (freeGen n j) := rfl
                    rw [hinv0, grpHom_map_inv (freeLift (artinPureGen n)), freeLift_gen]
                    have hi := hinv (artinPureGen n j) (sdInF n (freeGen n j)) (hA j)
                    have hsdinv : (CombingSD n).inv (sdInF n (freeGen n j)) = sdInF n ((FreeGrp n).inv (freeGen n j)) := by
                      apply Prod.ext
                      · change (artinBraidAction n).act ((BraidGrp n).inv (BraidGrp n).one) ((FreeGrp n).inv (freeGen n j)) =
                          (FreeGrp n).inv (freeGen n j)
                        rw [grp_inv_one (G := BraidGrp n), (artinBraidAction n).act_one]
                      · exact grp_inv_one (G := BraidGrp n)
                    rw [hsdinv] at hi; exact hi
                  · change combingRightAct n ((freeLift (artinPureGen n)).fn (freeGen n j)) e = _
                    rw [freeLift_gen]; exact hA j
            rw [hcomp _ _ _ _ hs ih, sd_mul_F1]
  have hB : ∀ b : (BraidGrp n).car,
      combingRightAct n ((braidEmbed n).fn b) e = (sdInB n b, ⟨n, Nat.lt_succ_self n⟩) := by
    intro b
    induction b using Quot.ind with
    | _ w =>
        change combingRightAct n ((braidEmbed n).fn (mkBraid w)) e = (sdInB n (mkBraid w), ⟨n, Nat.lt_succ_self n⟩)
        induction w with
        | nil => rfl
        | cons s t ih =>
            have hcons : mkBraid (s :: t) = (BraidGrp n).mul (mkBraid [s]) (mkBraid t) := rfl
            rw [hcons, (braidEmbed n).map_mul]
            have hgenB : ∀ k : Fin (n - 1),
                combingRightAct n ((braidEmbed n).fn (braidGen n k)) e =
                (sdInB n (braidGen n k), ⟨n, Nat.lt_succ_self n⟩) := by
              intro k
              have hk := k.2
              rw [braidEmbed, braidLift_gen]
              change combingStep n ⟨k.1, by omega⟩ e = _
              rw [combingStep_lt n ⟨k.1, by omega⟩ (CombingSD n).one ⟨n, Nat.lt_succ_self n⟩ (by dsimp only; omega),
                  (CombingSD n).one_mul]
            have hs : combingRightAct n ((braidEmbed n).fn (mkBraid [s])) e =
                (sdInB n (mkBraid [s]), ⟨n, Nat.lt_succ_self n⟩) := by
              cases s with
              | mk k sb =>
                  cases sb
                  · have hinv0 : mkBraid [(k, false)] = (BraidGrp n).inv (braidGen n k) := rfl
                    rw [hinv0, grpHom_map_inv (braidEmbed n)]
                    have hi := hinv ((braidEmbed n).fn (braidGen n k)) (sdInB n (braidGen n k)) (hgenB k)
                    have hsdinv : (CombingSD n).inv (sdInB n (braidGen n k)) = sdInB n ((BraidGrp n).inv (braidGen n k)) := by
                      apply Prod.ext
                      · change (artinBraidAction n).act ((BraidGrp n).inv (braidGen n k)) ((FreeGrp n).inv (FreeGrp n).one) = (FreeGrp n).one
                        rw [grp_inv_one (G := FreeGrp n)]
                        exact grpHom_map_one
                          ⟨(artinBraidAction n).act ((BraidGrp n).inv (braidGen n k)),
                           (artinBraidAction n).act_map_mul ((BraidGrp n).inv (braidGen n k))⟩
                      · rfl
                    rw [hsdinv] at hi; exact hi
                  · exact hgenB k
            rw [hcomp _ _ _ _ hs ih, sd_mul_oneB]
  rcases h with ⟨u, b⟩
  change combingRightAct n ((BraidGrp (n + 1)).mul ((freeLift (artinPureGen n)).fn u) ((braidEmbed n).fn b)) e = _
  rw [hcomp _ _ _ _ (hF u) (hB b)]
  apply Prod.ext
  · apply Prod.ext
    · change (FreeGrp n).mul u ((artinBraidAction n).act (BraidGrp n).one (FreeGrp n).one) = u
      rw [(artinBraidAction n).act_one, (FreeGrp n).mul_one]
    · change (BraidGrp n).mul (BraidGrp n).one b = b
      exact (BraidGrp n).one_mul b
  · rfl

private lemma artinPureGen_isPure (n : Nat) (j : Fin n) :
    (PureBraidSubgrp (n + 1)).mem (artinPureGen n j) := by
  change (braidToPerm (n + 1)).fn (artinPureGen n j) = (SymGrp (n + 1)).one
  unfold artinPureGen
  rw [(braidToPerm (n + 1)).map_mul, (braidToPerm (n + 1)).map_mul, (braidToPerm (n + 1)).map_mul,
      grpHom_map_inv (braidToPerm (n + 1)), braidToPerm_gen]
  have hsq : (SymGrp (n + 1)).mul (adjSwap j) (adjSwap j) = (SymGrp (n + 1)).one := by
    apply perm_ext; intro x
    change (adjSwap (n := n + 1) j).toFun ((adjSwap (n := n + 1) j).toFun x) = x
    exact (adjSwap (n := n + 1) j).left_inv x
  rw [hsq, (SymGrp (n + 1)).mul_one, (SymGrp (n + 1)).mul_inv]

private lemma freeLift_artinPureGen_isPure (n : Nat) (u : (FreeGrp n).car) :
    (PureBraidSubgrp (n + 1)).mem ((freeLift (artinPureGen n)).fn u) := by
  induction u using Quot.ind with
  | _ w =>
      change (PureBraidSubgrp (n + 1)).mem ((freeLift (artinPureGen n)).fn (mkFree w))
      induction w with
      | nil => exact (PureBraidSubgrp (n + 1)).one_mem
      | cons s t ih =>
          have hcons : mkFree (s :: t) = (FreeGrp n).mul (mkFree [s]) (mkFree t) := rfl
          rw [hcons, (freeLift (artinPureGen n)).map_mul]
          apply (PureBraidSubgrp (n + 1)).mul_mem _ ih
          cases s with
          | mk j sb =>
              cases sb
              · have hinv0 : mkFree [(j, false)] = (FreeGrp n).inv (freeGen n j) := rfl
                rw [hinv0, grpHom_map_inv (freeLift (artinPureGen n)), freeLift_gen]
                exact (PureBraidSubgrp (n + 1)).inv_mem (artinPureGen_isPure n j)
              · change (PureBraidSubgrp (n + 1)).mem ((freeLift (artinPureGen n)).fn (freeGen n j))
                rw [freeLift_gen]; exact artinPureGen_isPure n j

private lemma braidEmbed_isPure_iff (n : Nat) (b : (BraidGrp n).car) :
    (PureBraidSubgrp (n + 1)).mem ((braidEmbed n).fn b) ↔ (PureBraidSubgrp n).mem b := by
  constructor
  · intro h
    apply perm_ext; intro x
    have h1 : ((braidToPerm (n + 1)).fn ((braidEmbed n).fn b)).toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩ =
        ⟨x.1, Nat.lt_succ_of_lt x.2⟩ := congrArg (fun p : Perm (n + 1) => p.toFun ⟨x.1, Nat.lt_succ_of_lt x.2⟩) h
    rw [braidToPerm_embed n b ⟨x.1, Nat.lt_succ_of_lt x.2⟩, dif_pos x.2] at h1
    have hv : (((braidToPerm n).fn b).toFun x).1 = x.1 := congrArg (Fin.val (n := n + 1)) h1
    exact Fin.ext hv
  · intro h
    apply perm_ext; intro x
    rw [braidToPerm_embed n b x]
    by_cases hx : x.1 < n
    · rw [dif_pos hx]; dsimp only
      have h1 : ((braidToPerm n).fn b).toFun ⟨x.1, hx⟩ = ⟨x.1, hx⟩ :=
        congrArg (fun p : Perm n => p.toFun ⟨x.1, hx⟩) h
      have hv : (((braidToPerm n).fn b).toFun ⟨x.1, hx⟩).1 = x.1 := congrArg Fin.val h1
      exact Fin.ext hv
    · rw [dif_neg hx]; rfl

private lemma artin_combing (n : Nat) :
    Nonempty (GrpIso (PureBraidGrp (n + 1)) (SemiDirect (FreeGrp n) (PureBraidGrp n) (artinPureAction n))) := by
  let SD := SemiDirect (FreeGrp n) (BraidGrp n) (artinBraidAction n)
  let SDP := SemiDirect (FreeGrp n) (PureBraidGrp n) (artinPureAction n)
  let e : CombingState n := (SD.one, ⟨n, Nat.lt_succ_self n⟩)
  have hpure_decomp : ∀ p : (PureBraidGrp (n + 1)).car,
      (combingRightAct n p.1 e).2 = ⟨n, Nat.lt_succ_self n⟩ ∧
      (PureBraidSubgrp n).mem (combingRightAct n p.1 e).1.2 := by
    intro p
    let st := combingRightAct n p.1 e
    have hsound := combingRightAct_sound n p.1 e
    change (BraidGrp (n + 1)).mul ((combingHom n).fn st.1) (slideBraid n st.2.1) =
      (BraidGrp (n + 1)).mul ((BraidGrp (n + 1)).mul ((combingHom n).fn SD.one) (slideBraid n n)) p.1 at hsound
    rw [grpHom_map_one (combingHom n), slideBraid_eq_one, (BraidGrp (n + 1)).one_mul, (BraidGrp (n + 1)).one_mul] at hsound
    have hj_eq : st.2 = ⟨n, Nat.lt_succ_self n⟩ := by
      have hperm := congrArg (fun x => ((braidToPerm (n + 1)).fn x).toFun st.2) hsound
      rw [p.2] at hperm
      change ((braidToPerm (n + 1)).fn ((BraidGrp (n + 1)).mul ((combingHom n).fn st.1)
          (slideBraid n st.2.1))).toFun st.2 = st.2 at hperm
      rw [(braidToPerm (n + 1)).map_mul] at hperm
      change ((braidToPerm (n + 1)).fn ((combingHom n).fn st.1)).toFun
        (((braidToPerm (n + 1)).fn (slideBraid n st.2.1)).toFun st.2) = st.2 at hperm
      rw [slideBraid_perm_hit n st.2.1 (Nat.le_of_lt_succ st.2.2)] at hperm
      have hfix : ((braidToPerm (n + 1)).fn ((combingHom n).fn st.1)).toFun ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
        change ((braidToPerm (n + 1)).fn ((BraidGrp (n + 1)).mul ((freeLift (artinPureGen n)).fn st.1.1)
          ((braidEmbed n).fn st.1.2))).toFun ⟨n, Nat.lt_succ_self n⟩ = _
        rw [(braidToPerm (n + 1)).map_mul, freeLift_artinPureGen_isPure n st.1.1, (SymGrp (n + 1)).one_mul,
            braidToPerm_embed n st.1.2 ⟨n, Nat.lt_succ_self n⟩, dif_neg (Nat.lt_irrefl n)]
      rw [hfix] at hperm
      exact hperm.symm
    refine ⟨hj_eq, ?_⟩
    have hv : st.2.1 = n := congrArg Fin.val hj_eq
    rw [hv, slideBraid_eq_one, (BraidGrp (n + 1)).mul_one] at hsound
    have hemb_pure : (PureBraidSubgrp (n + 1)).mem ((braidEmbed n).fn st.1.2) := by
      have h1 := (PureBraidSubgrp (n + 1)).mul_mem
        ((PureBraidSubgrp (n + 1)).inv_mem (freeLift_artinPureGen_isPure n st.1.1))
        (hsound.symm ▸ p.2)
      change (PureBraidSubgrp (n + 1)).mem ((BraidGrp (n + 1)).mul ((BraidGrp (n + 1)).inv ((freeLift (artinPureGen n)).fn st.1.1))
        ((BraidGrp (n + 1)).mul ((freeLift (artinPureGen n)).fn st.1.1) ((braidEmbed n).fn st.1.2))) at h1
      rw [grp_inv_mul_cancel_left] at h1
      exact h1
    exact (braidEmbed_isPure_iff n st.1.2).mp hemb_pure
  let invF : SDP.car → (PureBraidGrp (n + 1)).car := fun q =>
    ⟨(combingHom n).fn (q.1, q.2.1),
      (PureBraidSubgrp (n + 1)).mul_mem (freeLift_artinPureGen_isPure n q.1)
        ((braidEmbed_isPure_iff n q.2.1).mpr q.2.2)⟩
  let toF : (PureBraidGrp (n + 1)).car → SDP.car := fun p =>
    ((combingRightAct n p.1 e).1.1, ⟨(combingRightAct n p.1 e).1.2, (hpure_decomp p).2⟩)
  have hright : ∀ q : SDP.car, toF (invF q) = q := by
    intro ⟨u, ⟨b, hb⟩⟩
    dsimp [toF, invF]
    have h1 := combingRightAct_combingHom n (u, b)
    apply Prod.ext
    · exact congrArg (fun st : CombingState n => st.1.1) h1
    · apply Subtype.ext; exact congrArg (fun st : CombingState n => st.1.2) h1
  have hleft : ∀ p : (PureBraidGrp (n + 1)).car, invF (toF p) = p := by
    intro p
    apply Subtype.ext
    dsimp [toF, invF]
    have hsound := combingRightAct_sound n p.1 e
    change (BraidGrp (n + 1)).mul ((combingHom n).fn (combingRightAct n p.1 e).1)
        (slideBraid n (combingRightAct n p.1 e).2.1) =
      (BraidGrp (n + 1)).mul ((BraidGrp (n + 1)).mul ((combingHom n).fn SD.one) (slideBraid n n)) p.1 at hsound
    rw [grpHom_map_one (combingHom n), slideBraid_eq_one, (BraidGrp (n + 1)).one_mul, (BraidGrp (n + 1)).one_mul] at hsound
    have hv : (combingRightAct n p.1 e).2.1 = n := congrArg Fin.val (hpure_decomp p).1
    rw [hv, slideBraid_eq_one, (BraidGrp (n + 1)).mul_one] at hsound
    exact hsound
  have hinv_mul : ∀ q₁ q₂ : SDP.car, invF (SDP.mul q₁ q₂) = (PureBraidGrp (n + 1)).mul (invF q₁) (invF q₂) := by
    intro q₁ q₂
    apply Subtype.ext
    exact (combingHom n).map_mul (q₁.1, q₁.2.1) (q₂.1, q₂.2.1)
  refine ⟨⟨toF, invF, fun p₁ p₂ => ?_, hleft, hright⟩⟩
  have h1 := congrArg toF (hinv_mul (toF p₁) (toF p₂))
  rw [hleft p₁, hleft p₂, hright] at h1
  exact h1.symm


/-! ### Section 5: Split Free-Extension Preservation (`F_r ⋊ Q`) and Main Theorem -/

/-! #### 5.1: `H^2(F_r, M) = 0` and 1-cocycles on `FreeGrp r` -/

private lemma coboundary_deg0_eq {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (h : Cochain G M 0) (g : G.car) :
    coboundary R 0 h (fun _ => g) = R.add (R.act g (h Fin.elim0)) (R.neg (h Fin.elim0)) := by
  unfold coboundary
  have h1 : dropFirst (fun _ : Fin 1 => g) = Fin.elim0 := funext (fun i => Fin.elim0 i)
  have h2 : dropLast (fun _ : Fin 1 => g) = Fin.elim0 := funext (fun i => Fin.elim0 i)
  rw [h1, h2]
  change R.add (R.add (R.act g (h Fin.elim0)) R.zero) (R.neg (h Fin.elim0)) = _
  rw [gr_add_zero]

private lemma coboundary_deg1_eq {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (h : Cochain G M 1) (x y : G.car) :
    coboundary R 1 h (fun i => if i.1 = 0 then x else y) =
    R.add (R.add (R.act x (h (fun _ => y))) (R.neg (h (fun _ => G.mul x y)))) (h (fun _ => x)) := by
  unfold coboundary
  have h1 : dropFirst (fun i : Fin 2 => if i.1 = 0 then x else y) = fun _ => y :=
    funext (fun _ => rfl)
  have h2 : dropLast (fun i : Fin 2 => if i.1 = 0 then x else y) = fun _ => x :=
    funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl)
  have h3 : mulFace ⟨0, Nat.zero_lt_one⟩ (fun i : Fin 2 => if i.1 = 0 then x else y) = fun _ => G.mul x y :=
    funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl)
  rw [h1, h2]
  change R.add (R.add (R.act x (h (fun _ => y)))
    (R.add R.zero (R.neg (h (mulFace ⟨0, Nat.zero_lt_one⟩ (fun i : Fin 2 => if i.1 = 0 then x else y))))))
    (h (fun _ => x)) = _
  rw [h3, R.zero_add]

private lemma coboundary_deg2_eq {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (f : Cochain G M 2) (x y z : G.car) :
    let pair : G.car → G.car → Fin 2 → G.car := fun a b i => if i.1 = 0 then a else b
    coboundary R 2 f (fun i => if i.1 = 0 then x else if i.1 = 1 then y else z) =
    R.add (R.add (R.act x (f (pair y z)))
      (R.add (R.neg (f (pair (G.mul x y) z))) (f (pair x (G.mul y z)))))
      (R.neg (f (pair x y))) := by
  intro pair
  unfold coboundary
  let g : Fin 3 → G.car := fun i => if i.1 = 0 then x else if i.1 = 1 then y else z
  have h1 : dropFirst g = pair y z := funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
  have h2 : dropLast g = pair x y := funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
  have h3 : mulFace ⟨0, by omega⟩ g = pair (G.mul x y) z :=
    funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
  have h4 : mulFace ⟨1, by omega⟩ g = pair x (G.mul y z) :=
    funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
  change R.add (R.add (R.act x (f (dropFirst g)))
    (R.add (R.add R.zero (R.neg (f (mulFace ⟨0, by omega⟩ g)))) (f (mulFace ⟨1, by omega⟩ g))))
    (R.neg (f (dropLast g))) = _
  rw [h1, h2, h3, h4, R.zero_add]

private lemma gr_sub_eq_zero_iff {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (a b : M) : R.add a (R.neg b) = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => R.add z b) h
    rw [R.add_assoc, gr_neg_add, gr_add_zero, R.zero_add] at h1
    exact h1
  · intro h; rw [h, R.add_neg]

/-- Every 2-cocycle of `FreeGrp r` in any module `M` is a coboundary (via the Baer extension). -/
private lemma freeGrp_H2_zero {K : Type} {F : KField K} (r : Nat) {M : Type}
    (R : GRep F (FreeGrp r) M) (f : Cochain (FreeGrp r) M 2)
    (hCoc : IsCocycle R 2 f) : IsCoboundary R 2 f := by
  let FG := FreeGrp r
  let pair : FG.car → FG.car → Fin 2 → FG.car := fun a b i => if i.1 = 0 then a else b
  let fv : FG.car → FG.car → M := fun a b => f (pair a b)
  have hcoc : ∀ x y z : FG.car,
      R.add (fv x y) (fv (FG.mul x y) z) = R.add (R.act x (fv y z)) (fv x (FG.mul y z)) := by
    intro x y z
    have h0 := hCoc (fun i => if i.1 = 0 then x else if i.1 = 1 then y else z)
    rw [coboundary_deg2_eq R f x y z] at h0
    have h1 : R.add (R.add (R.act x (fv y z)) (fv x (FG.mul y z)))
        (R.neg (R.add (fv x y) (fv (FG.mul x y) z))) = R.zero := by
      rw [gr_neg_add_distrib]
      have hre : R.add (R.add (R.act x (fv y z)) (fv x (FG.mul y z)))
          (R.add (R.neg (fv x y)) (R.neg (fv (FG.mul x y) z))) =
          R.add (R.add (R.act x (fv y z)) (R.add (R.neg (fv (FG.mul x y) z)) (fv x (FG.mul y z))))
            (R.neg (fv x y)) := by
        calc R.add (R.add (R.act x (fv y z)) (fv x (FG.mul y z)))
              (R.add (R.neg (fv x y)) (R.neg (fv (FG.mul x y) z)))
            = R.add (R.act x (fv y z)) (R.add (fv x (FG.mul y z))
                (R.add (R.neg (fv (FG.mul x y) z)) (R.neg (fv x y)))) := by
                  rw [R.add_assoc, R.add_comm (R.neg (fv x y))]
          _ = R.add (R.act x (fv y z)) (R.add (R.add (fv x (FG.mul y z)) (R.neg (fv (FG.mul x y) z)))
                (R.neg (fv x y))) := by
                  rw [← R.add_assoc (fv x (FG.mul y z))]
          _ = R.add (R.act x (fv y z)) (R.add (R.add (R.neg (fv (FG.mul x y) z)) (fv x (FG.mul y z)))
                (R.neg (fv x y))) := by
                  rw [R.add_comm (fv x (FG.mul y z))]
          _ = R.add (R.add (R.act x (fv y z)) (R.add (R.neg (fv (FG.mul x y) z)) (fv x (FG.mul y z))))
                (R.neg (fv x y)) := by rw [← R.add_assoc]
      rw [hre]; exact h0
    exact ((gr_sub_eq_zero_iff R _ _).mp h1).symm
  have h1y : ∀ y : FG.car, fv FG.one y = fv FG.one FG.one := by
    intro y
    have h := hcoc FG.one FG.one y
    rw [FG.one_mul, FG.one_mul, R.act_one] at h
    exact (gr_add_cancel_right R _ _ _ h).symm
  have hx1 : ∀ x : FG.car, fv x FG.one = R.act x (fv FG.one FG.one) := by
    intro x
    have h := hcoc x FG.one FG.one
    rw [FG.mul_one, FG.one_mul] at h
    exact gr_add_cancel_right R _ _ _ h
  let E : Grp := {
    car := FG.car × M
    one := (FG.one, fv FG.one FG.one)
    mul := fun p q => (FG.mul p.1 q.1, R.add (R.add p.2 (R.act p.1 q.2)) (R.neg (fv p.1 q.1)))
    inv := fun p => (FG.inv p.1, R.act (FG.inv p.1) (R.add (R.add (fv p.1 (FG.inv p.1)) (fv FG.one FG.one)) (R.neg p.2)))
    mul_assoc := fun ⟨x, m⟩ ⟨y, n⟩ ⟨z, p⟩ => by
      apply Prod.ext
      · exact FG.mul_assoc x y z
      · dsimp only
        rw [R.act_add, R.act_add, gr_act_neg, ← R.act_mul]
        have hstep : R.add (R.add (R.add m (R.act x n)) (R.neg (fv x y))) (R.add (R.act (FG.mul x y) p) (R.neg (fv (FG.mul x y) z))) =
            R.add (R.add (R.add m (R.act x n)) (R.act (FG.mul x y) p)) (R.neg (R.add (fv x y) (fv (FG.mul x y) z))) := by
          rw [gr_neg_add_distrib]
          calc R.add (R.add (R.add m (R.act x n)) (R.neg (fv x y))) (R.add (R.act (FG.mul x y) p) (R.neg (fv (FG.mul x y) z)))
              = R.add (R.add m (R.act x n)) (R.add (R.neg (fv x y)) (R.add (R.act (FG.mul x y) p) (R.neg (fv (FG.mul x y) z)))) := by
                  rw [R.add_assoc]
            _ = R.add (R.add m (R.act x n)) (R.add (R.add (R.neg (fv x y)) (R.act (FG.mul x y) p)) (R.neg (fv (FG.mul x y) z))) := by
                  rw [← R.add_assoc (R.neg (fv x y))]
            _ = R.add (R.add m (R.act x n)) (R.add (R.add (R.act (FG.mul x y) p) (R.neg (fv x y))) (R.neg (fv (FG.mul x y) z))) := by
                  rw [R.add_comm (R.neg (fv x y))]
            _ = R.add (R.add (R.add m (R.act x n)) (R.act (FG.mul x y) p)) (R.add (R.neg (fv x y)) (R.neg (fv (FG.mul x y) z))) := by
                  rw [R.add_assoc (R.act (FG.mul x y) p), ← R.add_assoc (R.add m (R.act x n))]
        have hstep2 : R.add (R.add m (R.add (R.add (R.act x n) (R.act (FG.mul x y) p)) (R.neg (R.act x (fv y z)))))
            (R.neg (fv x (FG.mul y z))) =
            R.add (R.add (R.add m (R.act x n)) (R.act (FG.mul x y) p)) (R.neg (R.add (R.act x (fv y z)) (fv x (FG.mul y z)))) := by
          rw [gr_neg_add_distrib]
          calc R.add (R.add m (R.add (R.add (R.act x n) (R.act (FG.mul x y) p)) (R.neg (R.act x (fv y z))))) (R.neg (fv x (FG.mul y z)))
              = R.add (R.add m (R.add (R.act x n) (R.act (FG.mul x y) p)))
                  (R.add (R.neg (R.act x (fv y z))) (R.neg (fv x (FG.mul y z)))) := by
                    rw [← R.add_assoc m, R.add_assoc]
            _ = R.add (R.add (R.add m (R.act x n)) (R.act (FG.mul x y) p))
                  (R.add (R.neg (R.act x (fv y z))) (R.neg (fv x (FG.mul y z)))) := by
                    rw [← R.add_assoc m (R.act x n)]
        have hL : R.add (R.add (R.add (R.add m (R.act x n)) (R.neg (fv x y))) (R.act (FG.mul x y) p)) (R.neg (fv (FG.mul x y) z)) =
            R.add (R.add (R.add m (R.act x n)) (R.neg (fv x y))) (R.add (R.act (FG.mul x y) p) (R.neg (fv (FG.mul x y) z))) :=
          R.add_assoc _ _ _
        rw [hL, hstep, hstep2, hcoc x y z]
    one_mul := fun ⟨y, n⟩ => by
      apply Prod.ext
      · exact FG.one_mul y
      · dsimp only
        rw [R.act_one, h1y y, R.add_comm (fv FG.one FG.one) n, R.add_assoc, R.add_neg, gr_add_zero]
    mul_one := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.mul_one x
      · dsimp only
        rw [hx1 x, R.add_assoc, R.add_neg, gr_add_zero]
    mul_inv := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.mul_inv x
      · dsimp only
        rw [← R.act_mul, FG.mul_inv, R.act_one]
        calc R.add (R.add m (R.add (R.add (fv x (FG.inv x)) (fv FG.one FG.one)) (R.neg m))) (R.neg (fv x (FG.inv x)))
            = R.add (R.add (R.add (fv x (FG.inv x)) (fv FG.one FG.one)) (R.add (R.neg m) m)) (R.neg (fv x (FG.inv x))) := by
                rw [R.add_comm m (R.add (R.add (fv x (FG.inv x)) (fv FG.one FG.one)) (R.neg m)),
                    R.add_assoc (R.add (fv x (FG.inv x)) (fv FG.one FG.one)) (R.neg m) m]
          _ = R.add (R.add (fv x (FG.inv x)) (fv FG.one FG.one)) (R.neg (fv x (FG.inv x))) := by
                rw [gr_neg_add, gr_add_zero]
          _ = fv FG.one FG.one := by
                rw [R.add_comm (fv x (FG.inv x)), R.add_assoc, R.add_neg, gr_add_zero]
    inv_mul := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.inv_mul x
      · dsimp only
        have hrel := hcoc (FG.inv x) x (FG.inv x)
        rw [FG.inv_mul, FG.mul_inv, h1y (FG.inv x), hx1 (FG.inv x)] at hrel
        rw [R.act_add, R.act_add, gr_act_neg, ← hrel]
        calc R.add (R.add (R.add (R.add (fv (FG.inv x) x) (fv FG.one FG.one)) (R.neg (R.act (FG.inv x) m))) (R.act (FG.inv x) m))
              (R.neg (fv (FG.inv x) x))
            = R.add (R.add (R.add (fv (FG.inv x) x) (fv FG.one FG.one)) (R.add (R.neg (R.act (FG.inv x) m)) (R.act (FG.inv x) m)))
                (R.neg (fv (FG.inv x) x)) := by
                  rw [R.add_assoc (R.add (fv (FG.inv x) x) (fv FG.one FG.one)) (R.neg (R.act (FG.inv x) m)) (R.act (FG.inv x) m)]
          _ = R.add (R.add (fv (FG.inv x) x) (fv FG.one FG.one)) (R.neg (fv (FG.inv x) x)) := by
                rw [gr_neg_add, gr_add_zero]
          _ = fv FG.one FG.one := by
                rw [R.add_comm (fv (FG.inv x) x), R.add_assoc, R.add_neg, gr_add_zero]
  }
  let s : GrpHom FG E := freeLift (fun j : Fin r => (freeGen r j, R.zero))
  let proj : GrpHom E FG := ⟨Prod.fst, fun _ _ => rfl⟩
  let compH : GrpHom FG FG := ⟨fun x => proj.fn (s.fn x), fun a b => by rw [s.map_mul, proj.map_mul]⟩
  let idH : GrpHom FG FG := ⟨id, fun _ _ => rfl⟩
  have hproj : ∀ x : FG.car, (s.fn x).1 = x :=
    freeHom_ext compH idH (fun j => by change (s.fn (freeGen r j)).1 = freeGen r j; rw [freeLift_gen])
  let hcoch : Cochain (FreeGrp r) M 1 := fun g => (s.fn (g ⟨0, Nat.zero_lt_one⟩)).2
  refine ⟨hcoch, fun g => ?_⟩
  let x := g ⟨0, Nat.zero_lt_succ 1⟩
  let y := g ⟨1, Nat.lt_succ_self 1⟩
  have hg : g = pair x y := funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
  rw [hg]
  change coboundary R 1 hcoch (fun i => if i.1 = 0 then x else y) = fv x y
  rw [coboundary_deg1_eq]
  have hsmul := congrArg Prod.snd (s.map_mul x y)
  change (s.fn (FG.mul x y)).2 = R.add (R.add (s.fn x).2 (R.act (s.fn x).1 (s.fn y).2)) (R.neg (fv (s.fn x).1 (s.fn y).1)) at hsmul
  rw [hproj x, hproj y] at hsmul
  change R.add (R.add (R.act x (s.fn y).2) (R.neg (s.fn (FG.mul x y)).2)) (s.fn x).2 = fv x y
  rw [hsmul, gr_neg_add_distrib, gr_neg_neg, gr_neg_add_distrib]
  calc R.add (R.add (R.act x (s.fn y).2) (R.add (R.add (R.neg (s.fn x).2) (R.neg (R.act x (s.fn y).2))) (fv x y))) (s.fn x).2
      = R.add (R.add (R.add (R.act x (s.fn y).2) (R.neg (R.act x (s.fn y).2))) (R.add (R.neg (s.fn x).2) (s.fn x).2)) (fv x y) := by
          rw [R.add_comm (R.neg (s.fn x).2) (R.neg (R.act x (s.fn y).2)), ← R.add_assoc (R.act x (s.fn y).2),
              ← R.add_assoc (R.act x (s.fn y).2), R.add_assoc _ (fv x y) (s.fn x).2,
              R.add_comm (fv x y) (s.fn x).2, ← R.add_assoc, R.add_assoc (R.add (R.act x (s.fn y).2) _)]
    _ = fv x y := by rw [R.add_neg, gr_neg_add, gr_add_zero, R.zero_add]

/-- Unique 1-cocycle (derivation) on `FreeGrp r` taking prescribed values `w : Fin r → M` on generators. -/
private def freeDer {K : Type} {F : KField K} {r : Nat} {M : Type}
    (R : GRep F (FreeGrp r) M) (w : Fin r → M) : (FreeGrp r).car → M :=
  let FG := FreeGrp r
  let E : Grp := {
    car := FG.car × M
    one := (FG.one, R.zero)
    mul := fun p q => (FG.mul p.1 q.1, R.add p.2 (R.act p.1 q.2))
    inv := fun p => (FG.inv p.1, R.act (FG.inv p.1) (R.neg p.2))
    mul_assoc := fun ⟨x, m⟩ ⟨y, n⟩ ⟨z, p⟩ => by
      apply Prod.ext
      · exact FG.mul_assoc x y z
      · dsimp only; rw [R.act_add, ← R.act_mul, R.add_assoc]
    one_mul := fun ⟨y, n⟩ => by
      apply Prod.ext
      · exact FG.one_mul y
      · dsimp only; rw [R.act_one, R.zero_add]
    mul_one := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.mul_one x
      · dsimp only; rw [gr_act_zero, gr_add_zero]
    inv_mul := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.inv_mul x
      · dsimp only; rw [gr_act_neg, gr_neg_add]
    mul_inv := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.mul_inv x
      · dsimp only; rw [← R.act_mul, FG.mul_inv, R.act_one, R.add_neg]
  }
  fun u => ((freeLift (G := E) (fun j : Fin r => (freeGen r j, w j))).fn u).2

private lemma freeDer_spec {K : Type} {F : KField K} {r : Nat} {M : Type}
    (R : GRep F (FreeGrp r) M) (w : Fin r → M) :
    (∀ j : Fin r, freeDer R w (freeGen r j) = w j) ∧
    (∀ u v : (FreeGrp r).car, freeDer R w ((FreeGrp r).mul u v) = R.add (freeDer R w u) (R.act u (freeDer R w v))) := by
  let FG := FreeGrp r
  let E : Grp := {
    car := FG.car × M
    one := (FG.one, R.zero)
    mul := fun p q => (FG.mul p.1 q.1, R.add p.2 (R.act p.1 q.2))
    inv := fun p => (FG.inv p.1, R.act (FG.inv p.1) (R.neg p.2))
    mul_assoc := fun ⟨x, m⟩ ⟨y, n⟩ ⟨z, p⟩ => by
      apply Prod.ext
      · exact FG.mul_assoc x y z
      · dsimp only; rw [R.act_add, ← R.act_mul, R.add_assoc]
    one_mul := fun ⟨y, n⟩ => by
      apply Prod.ext
      · exact FG.one_mul y
      · dsimp only; rw [R.act_one, R.zero_add]
    mul_one := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.mul_one x
      · dsimp only; rw [gr_act_zero, gr_add_zero]
    inv_mul := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.inv_mul x
      · dsimp only; rw [gr_act_neg, gr_neg_add]
    mul_inv := fun ⟨x, m⟩ => by
      apply Prod.ext
      · exact FG.mul_inv x
      · dsimp only; rw [← R.act_mul, FG.mul_inv, R.act_one, R.add_neg]
  }
  let s : GrpHom FG E := freeLift (G := E) (fun j : Fin r => (freeGen r j, w j))
  let compH : GrpHom FG FG := ⟨fun x => (s.fn x).1, fun a b => congrArg Prod.fst (s.map_mul a b)⟩
  let idH : GrpHom FG FG := ⟨id, fun _ _ => rfl⟩
  have hproj : ∀ x : FG.car, (s.fn x).1 = x :=
    freeHom_ext compH idH (fun j => by change (s.fn (freeGen r j)).1 = freeGen r j; rw [freeLift_gen])
  constructor
  · intro j; change (s.fn (freeGen r j)).2 = w j; rw [freeLift_gen]
  · intro u v
    have h := congrArg Prod.snd (s.map_mul u v)
    change freeDer R w (FG.mul u v) = R.add (freeDer R w u) (R.act (s.fn u).1 (freeDer R w v)) at h
    rw [hproj u] at h
    exact h

private lemma freeCocycle1_ext {K : Type} {F : KField K} {r : Nat} {M : Type}
    (R : GRep F (FreeGrp r) M) (d₁ d₂ : (FreeGrp r).car → M)
    (h1 : ∀ u v, d₁ ((FreeGrp r).mul u v) = R.add (d₁ u) (R.act u (d₁ v)))
    (h2 : ∀ u v, d₂ ((FreeGrp r).mul u v) = R.add (d₂ u) (R.act u (d₂ v)))
    (hgen : ∀ j : Fin r, d₁ (freeGen r j) = d₂ (freeGen r j)) :
    ∀ u : (FreeGrp r).car, d₁ u = d₂ u := by
  have hone : ∀ (d : (FreeGrp r).car → M),
      (∀ u v, d ((FreeGrp r).mul u v) = R.add (d u) (R.act u (d v))) → d (FreeGrp r).one = R.zero := by
    intro d hd
    have h := hd (FreeGrp r).one (FreeGrp r).one
    rw [(FreeGrp r).one_mul, R.act_one] at h
    have h0 : R.add (d (FreeGrp r).one) R.zero = R.add (d (FreeGrp r).one) (d (FreeGrp r).one) := by
      rw [gr_add_zero]; exact h
    have h1' := congrArg (R.add (R.neg (d (FreeGrp r).one))) h0
    rw [← R.add_assoc, ← R.add_assoc, gr_neg_add, R.zero_add, R.zero_add] at h1'
    exact h1'.symm
  have hinv : ∀ (d : (FreeGrp r).car → M),
      (∀ u v, d ((FreeGrp r).mul u v) = R.add (d u) (R.act u (d v))) →
      ∀ u, d ((FreeGrp r).inv u) = R.act ((FreeGrp r).inv u) (R.neg (d u)) := by
    intro d hd u
    have h := hd ((FreeGrp r).inv u) u
    rw [(FreeGrp r).inv_mul, hone d hd] at h
    have h0 := congrArg (fun z => R.add z (R.neg (R.act ((FreeGrp r).inv u) (d u)))) h.symm
    rw [R.add_assoc, R.add_neg, gr_add_zero, R.zero_add, ← gr_act_neg] at h0
    exact h0
  intro u
  induction u using Quot.ind with
  | _ w =>
      change d₁ (mkFree w) = d₂ (mkFree w)
      induction w with
      | nil => exact Eq.trans (hone d₁ h1) (hone d₂ h2).symm
      | cons s t ih =>
          have hcons : mkFree (s :: t) = (FreeGrp r).mul (mkFree [s]) (mkFree t) := rfl
          rw [hcons, h1, h2, ih]
          cases s with
          | mk j b =>
              cases b
              · have hinv0 : mkFree [(j, false)] = (FreeGrp r).inv (freeGen r j) := rfl
                rw [hinv0, hinv d₁ h1, hinv d₂ h2, hgen j]
              · change R.add (d₁ (freeGen r j)) _ = R.add (d₂ (freeGen r j)) _
                rw [hgen j]


/-! #### 5.2: Dimension shifting for `G = F_r ⋊ Q` -/

private lemma grpAction_act_one_arg {Q N : Grp} (α : GrpAction Q N) (q : Q.car) :
    α.act q N.one = N.one :=
  grpHom_map_one ⟨α.act q, α.act_map_mul q⟩

private def sdPair {N Q : Grp} (α : GrpAction Q N) (u : N.car) (q : Q.car) : (SemiDirect N Q α).car := (u, q)

private def sdInclN {N Q : Grp} (α : GrpAction Q N) : GrpHom N (SemiDirect N Q α) where
  fn := fun u => sdPair α u Q.one
  map_mul := fun u₁ u₂ => by
    apply Prod.ext
    · change N.mul u₁ u₂ = N.mul u₁ (α.act Q.one u₂); rw [α.act_one]
    · exact (Q.one_mul Q.one).symm

private def sdInclQ {N Q : Grp} (α : GrpAction Q N) : GrpHom Q (SemiDirect N Q α) where
  fn := fun q => sdPair α N.one q
  map_mul := fun q₁ q₂ => by
    apply Prod.ext
    · change N.one = N.mul N.one (α.act q₁ N.one)
      rw [grpAction_act_one_arg, N.one_mul]
    · rfl

private def restrictHom {K : Type} {F : KField K} {H G : Grp} {M : Type}
    (φ : GrpHom H G) (R : GRep F G M) : GRep F H M where
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.smul
  act := fun h m => R.act (φ.fn h) m
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_neg := R.add_neg
  smul_add := R.smul_add
  add_smul := R.add_smul
  mul_smul := R.mul_smul
  one_smul := R.one_smul
  act_one := fun m => by rw [grpHom_map_one φ, R.act_one]
  act_mul := fun h₁ h₂ m => by rw [φ.map_mul, R.act_mul]
  act_add := fun h x y => R.act_add (φ.fn h) x y
  act_smul := fun h c x => R.act_smul (φ.fn h) c x

private abbrev restrictFree {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M) : GRep F (FreeGrp r) M :=
  restrictHom (sdInclN α) R

private abbrev restrictQ {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M) : GRep F Q M :=
  restrictHom (sdInclQ α) R

private def FreeInv {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M) : Type :=
  { m : M // ∀ u : (FreeGrp r).car, R.act ((sdInclN α).fn u) m = m }

private def FreeInvRep {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M) : GRep F Q (FreeInv R) where
  zero := ⟨R.zero, fun _ => gr_act_zero R _⟩
  add := fun a b => ⟨R.add a.1 b.1, fun u => by rw [R.act_add, a.2 u, b.2 u]⟩
  neg := fun a => ⟨R.neg a.1, fun u => by rw [gr_act_neg, a.2 u]⟩
  smul := fun c a => ⟨R.smul c a.1, fun u => by rw [R.act_smul, a.2 u]⟩
  act := fun q a => ⟨R.act ((sdInclQ α).fn q) a.1, fun u => by
    have hmul : (SemiDirect (FreeGrp r) Q α).mul ((sdInclN α).fn u) ((sdInclQ α).fn q) =
        (SemiDirect (FreeGrp r) Q α).mul ((sdInclQ α).fn q) ((sdInclN α).fn (α.act (Q.inv q) u)) := by
      apply Prod.ext
      · change (FreeGrp r).mul u (α.act Q.one (FreeGrp r).one) =
          (FreeGrp r).mul (FreeGrp r).one (α.act q (α.act (Q.inv q) u))
        rw [α.act_one, (FreeGrp r).mul_one, (FreeGrp r).one_mul, ← α.act_mul, Q.mul_inv, α.act_one]
      · change Q.mul Q.one q = Q.mul q Q.one; rw [Q.one_mul, Q.mul_one]
    rw [← R.act_mul, hmul, R.act_mul, a.2]⟩
  add_assoc := fun _ _ _ => Subtype.ext (R.add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (R.zero_add _)
  add_comm := fun _ _ => Subtype.ext (R.add_comm _ _)
  add_neg := fun _ => Subtype.ext (R.add_neg _)
  smul_add := fun _ _ _ => Subtype.ext (R.smul_add _ _ _)
  add_smul := fun _ _ _ => Subtype.ext (R.add_smul _ _ _)
  mul_smul := fun _ _ _ => Subtype.ext (R.mul_smul _ _ _)
  one_smul := fun _ => Subtype.ext (R.one_smul _)
  act_one := fun _ => Subtype.ext (R.act_one _)
  act_mul := fun q₁ q₂ a => Subtype.ext (by
    change R.act ((sdInclQ α).fn (Q.mul q₁ q₂)) a.1 = R.act ((sdInclQ α).fn q₁) (R.act ((sdInclQ α).fn q₂) a.1)
    rw [(sdInclQ α).map_mul, R.act_mul])
  act_add := fun _ _ _ => Subtype.ext (R.act_add _ _ _)
  act_smul := fun _ _ _ => Subtype.ext (R.act_smul _ _ _)

/-- Base case `k = 1`: if `H^1(F_r, M) = 0` and `H^1(Q, M^{F_r}) = 0`, then `H^1(F_r ⋊ Q, M) = 0`. -/
private lemma semidirect_H1_vanish {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M)
    (hF1 : ∀ c : Cochain (FreeGrp r) M 1, IsCocycle (restrictFree R) 1 c → IsCoboundary (restrictFree R) 1 c)
    (hQ1 : ∀ c : Cochain Q (FreeInv R) 1, IsCocycle (FreeInvRep R) 1 c → IsCoboundary (FreeInvRep R) 1 c)
    (f : Cochain (SemiDirect (FreeGrp r) Q α) M 1) (hCoc : IsCocycle R 1 f) :
    IsCoboundary R 1 f := by
  let G := SemiDirect (FreeGrp r) Q α
  let fF : Cochain (FreeGrp r) M 1 := fun g => f (fun i => (sdInclN α).fn (g i))
  have hCocF : IsCocycle (restrictFree R) 1 fF := by
    intro g
    let u := g ⟨0, Nat.zero_lt_succ 1⟩
    let v := g ⟨1, Nat.lt_succ_self 1⟩
    have hg : g = fun i => if i.1 = 0 then u else v :=
      funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
    rw [hg, coboundary_deg1_eq]
    have h0 := hCoc (fun i => if i.1 = 0 then (sdInclN α).fn u else (sdInclN α).fn v)
    rw [coboundary_deg1_eq] at h0
    rw [← (sdInclN α).map_mul u v] at h0
    exact h0
  rcases hF1 fF hCocF with ⟨h0, hh0⟩
  let m0 : M := h0 Fin.elim0
  let f' : G.car → M := fun x => R.add (f (fun _ => x)) (R.neg (R.add (R.act x m0) (R.neg m0)))
  have hf'_coc : ∀ x y : G.car, f' (G.mul x y) = R.add (f' x) (R.act x (f' y)) := by
    intro x y
    have h0' := hCoc (fun i => if i.1 = 0 then x else y)
    rw [coboundary_deg1_eq] at h0'
    have hfm : f (fun _ => G.mul x y) = R.add (f (fun _ => x)) (R.act x (f (fun _ => y))) := by
      have h1 : R.add (R.add (f (fun _ => x)) (R.act x (f (fun _ => y)))) (R.neg (f (fun _ => G.mul x y))) = R.zero := by
        calc R.add (R.add (f (fun _ => x)) (R.act x (f (fun _ => y)))) (R.neg (f (fun _ => G.mul x y)))
            = R.add (R.add (R.act x (f (fun _ => y))) (R.neg (f (fun _ => G.mul x y)))) (f (fun _ => x)) := by
                rw [R.add_comm (f (fun _ => x)), R.add_assoc, R.add_comm (f (fun _ => x)), ← R.add_assoc]
          _ = R.zero := h0'
      exact ((gr_sub_eq_zero_iff R _ _).mp h1).symm
    dsimp only [f']
    rw [hfm, R.act_add, gr_act_neg, R.act_add, gr_act_neg, ← R.act_mul]
    rw [gr_neg_add_distrib, gr_neg_neg, gr_neg_add_distrib, gr_neg_neg, gr_neg_add_distrib, gr_neg_neg]
    have hcancel : R.add (R.neg (R.act x m0)) (R.act x m0) = R.zero := gr_neg_add R _
    calc R.add (R.add (f (fun _ => x)) (R.act x (f (fun _ => y)))) (R.add (R.neg (R.act (G.mul x y) m0)) m0)
        = R.add (R.add (f (fun _ => x)) (R.act x (f (fun _ => y))))
            (R.add (R.add (R.neg (R.act (G.mul x y) m0)) m0) (R.add (R.neg (R.act x m0)) (R.act x m0))) := by
              rw [hcancel, gr_add_zero]
      _ = R.add (R.add (f (fun _ => x)) (R.add (R.neg (R.act x m0)) m0))
            (R.add (R.act x (f (fun _ => y))) (R.add (R.neg (R.act (G.mul x y) m0)) (R.act x m0))) := by
              have hre1 : R.add (R.add (R.neg (R.act (G.mul x y) m0)) m0) (R.add (R.neg (R.act x m0)) (R.act x m0)) =
                  R.add (R.add (R.neg (R.act x m0)) m0) (R.add (R.neg (R.act (G.mul x y) m0)) (R.act x m0)) := by
                calc R.add (R.add (R.neg (R.act (G.mul x y) m0)) m0) (R.add (R.neg (R.act x m0)) (R.act x m0))
                    = R.add (R.neg (R.act (G.mul x y) m0)) (R.add (R.add m0 (R.neg (R.act x m0))) (R.act x m0)) := by
                        rw [R.add_assoc, ← R.add_assoc m0]
                  _ = R.add (R.neg (R.act (G.mul x y) m0)) (R.add (R.add (R.neg (R.act x m0)) m0) (R.act x m0)) := by
                        rw [R.add_comm m0 (R.neg (R.act x m0))]
                  _ = R.add (R.add (R.neg (R.act x m0)) m0) (R.add (R.neg (R.act (G.mul x y) m0)) (R.act x m0)) := by
                        rw [← R.add_assoc (R.neg (R.act (G.mul x y) m0)), R.add_comm (R.neg (R.act (G.mul x y) m0)), R.add_assoc]
              rw [hre1, R.add_assoc, ← R.add_assoc (R.act x (f (fun _ => y))),
                  R.add_comm (R.act x (f (fun _ => y))) (R.add (R.neg (R.act x m0)) m0),
                  R.add_assoc, ← R.add_assoc (f (fun _ => x))]
  have hf'_free : ∀ u : (FreeGrp r).car, f' ((sdInclN α).fn u) = R.zero := by
    intro u
    have hu := hh0 (fun _ => u)
    rw [coboundary_deg0_eq] at hu
    change R.add (R.act ((sdInclN α).fn u) m0) (R.neg m0) = f (fun _ => (sdInclN α).fn u) at hu
    dsimp only [f']
    rw [← hu, R.add_neg]
  have hf'_inv : ∀ (q : Q.car) (u : (FreeGrp r).car),
      R.act ((sdInclN α).fn u) (f' ((sdInclQ α).fn q)) = f' ((sdInclQ α).fn q) := by
    intro q u
    have h1 := hf'_coc ((sdInclN α).fn u) ((sdInclQ α).fn q)
    rw [hf'_free u, R.zero_add] at h1
    have h2 := hf'_coc ((sdInclQ α).fn q) ((sdInclN α).fn (α.act (Q.inv q) u))
    rw [hf'_free, gr_act_zero, gr_add_zero] at h2
    have hmul : G.mul ((sdInclN α).fn u) ((sdInclQ α).fn q) =
        G.mul ((sdInclQ α).fn q) ((sdInclN α).fn (α.act (Q.inv q) u)) := by
      apply Prod.ext
      · change (FreeGrp r).mul u (α.act Q.one (FreeGrp r).one) =
          (FreeGrp r).mul (FreeGrp r).one (α.act q (α.act (Q.inv q) u))
        rw [α.act_one, (FreeGrp r).mul_one, (FreeGrp r).one_mul, ← α.act_mul, Q.mul_inv, α.act_one]
      · change Q.mul Q.one q = Q.mul q Q.one; rw [Q.one_mul, Q.mul_one]
    rw [hmul, h2] at h1
    exact h1.symm
  let fQ : Cochain Q (FreeInv R) 1 := fun g => ⟨f' ((sdInclQ α).fn (g ⟨0, Nat.zero_lt_one⟩)), hf'_inv _⟩
  have hCocQ : IsCocycle (FreeInvRep R) 1 fQ := by
    intro g
    let q₁ := g ⟨0, Nat.zero_lt_succ 1⟩
    let q₂ := g ⟨1, Nat.lt_succ_self 1⟩
    have hg : g = fun i => if i.1 = 0 then q₁ else q₂ :=
      funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
    rw [hg, coboundary_deg1_eq]
    apply Subtype.ext
    change R.add (R.add (R.act ((sdInclQ α).fn q₁) (f' ((sdInclQ α).fn q₂)))
      (R.neg (f' ((sdInclQ α).fn (Q.mul q₁ q₂))))) (f' ((sdInclQ α).fn q₁)) = R.zero
    rw [(sdInclQ α).map_mul, hf'_coc, gr_neg_add_distrib, R.add_comm (R.neg (f' ((sdInclQ α).fn q₁))),
        ← R.add_assoc (R.act ((sdInclQ α).fn q₁) (f' ((sdInclQ α).fn q₂))), R.add_neg, R.zero_add, gr_neg_add]
  rcases hQ1 fQ hCocQ with ⟨h1, hh1⟩
  let m1 : FreeInv R := h1 Fin.elim0
  let hsol : Cochain G M 0 := fun _ => R.add m0 m1.1
  refine ⟨hsol, fun g => ?_⟩
  let x := g ⟨0, Nat.zero_lt_one⟩
  have hg : g = fun _ => x := funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl)
  rw [hg, coboundary_deg0_eq]
  rcases x with ⟨u, q⟩
  have hq := congrArg Subtype.val (hh1 (fun _ => q))
  rw [coboundary_deg0_eq] at hq
  change R.add (R.act ((sdInclQ α).fn q) m1.1) (R.neg m1.1) = f' ((sdInclQ α).fn q) at hq
  have huq : sdPair α u q = G.mul ((sdInclN α).fn u) ((sdInclQ α).fn q) := by
    apply Prod.ext
    · change u = (FreeGrp r).mul u (α.act Q.one (FreeGrp r).one); rw [α.act_one, (FreeGrp r).mul_one]
    · change q = Q.mul Q.one q; rw [Q.one_mul]
  have hf'_uq : f' (sdPair α u q) = R.add (R.act (sdPair α u q) m1.1) (R.neg m1.1) := by
    have hinv_qm1 : R.act ((sdInclN α).fn u) (R.act ((sdInclQ α).fn q) m1.1) = R.act ((sdInclQ α).fn q) m1.1 :=
      ((FreeInvRep R).act q m1).2 u
    rw [huq, hf'_coc, hf'_free u, R.zero_add, hf'_inv q u, ← hq, R.act_mul, hinv_qm1]
  dsimp only [f'] at hf'_uq
  change R.add (R.act (sdPair α u q) (R.add m0 m1.1)) (R.neg (R.add m0 m1.1)) = f (fun _ => sdPair α u q)
  rw [R.act_add, gr_neg_add_distrib]
  have h1' := congrArg (fun z => R.add z (R.add (R.act (sdPair α u q) m0) (R.neg m0))) hf'_uq
  rw [R.add_assoc (f (fun _ => sdPair α u q)), gr_neg_add, gr_add_zero] at h1'
  rw [h1']
  calc R.add (R.add (R.act (sdPair α u q) m0) (R.act (sdPair α u q) m1.1)) (R.add (R.neg m0) (R.neg m1.1))
      = R.add (R.add (R.act (sdPair α u q) m1.1) (R.neg m1.1)) (R.add (R.act (sdPair α u q) m0) (R.neg m0)) := by
          rw [R.add_comm (R.act (sdPair α u q) m0), R.add_comm (R.neg m0), R.add_assoc,
              ← R.add_assoc (R.act (sdPair α u q) m0), R.add_comm (R.act (sdPair α u q) m0) (R.neg m1.1),
              R.add_assoc, ← R.add_assoc (R.act (sdPair α u q) m1.1)]

private lemma finSum_eval {X M : Type} (zero : M) (add : M → M → M)
    {k : Nat} (f : Fin k → X → M) (x : X) :
    finSum (fun _ => zero) (fun a b y => add (a y) (b y)) f x = finSum zero add (fun j => f j x) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
      change add (finSum (fun _ => zero) (fun a b y => add (a y) (b y)) (fun j : Fin k' => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) x)
        (f ⟨k', Nat.lt_succ_self k'⟩ x) =
        add (finSum zero add (fun j : Fin k' => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩ x)) (f ⟨k', Nat.lt_succ_self k'⟩ x)
      rw [ih]

private lemma signNeg_eval {X M : Type} (neg : M → M) (n : Nat) (f : X → M) (x : X) :
    signNeg (fun a y => neg (a y)) n f x = signNeg neg n (f x) := by
  unfold signNeg; split <;> rfl

/-- Generic vanishing of `H^{k+1}(H, X → M)` for any free right `H`-set `X` with trivialization `(base, coord)`. -/
private lemma coind_vanish_fn {K : Type} {F : KField K} {H : Grp} {X M : Type}
    (R : GRep F H M) (actR : X → H.car → X)
    (hact_one : ∀ x, actR x H.one = x)
    (hact_mul : ∀ x h₁ h₂, actR (actR x h₁) h₂ = actR x (H.mul h₁ h₂))
    (base : X → X) (coord : X → H.car)
    (hbc : ∀ x, actR (base x) (coord x) = x)
    (hbase : ∀ x h, base (actR x h) = base x)
    (hcoord : ∀ x h, coord (actR x h) = H.mul (coord x) h) :
    let RW : GRep F H (X → M) := {
      zero := fun _ => R.zero
      add := fun a b x => R.add (a x) (b x)
      neg := fun a x => R.neg (a x)
      smul := fun c a x => R.smul c (a x)
      act := fun h a x => a (actR x h)
      add_assoc := fun _ _ _ => funext (fun _ => R.add_assoc _ _ _)
      zero_add := fun _ => funext (fun _ => R.zero_add _)
      add_comm := fun _ _ => funext (fun _ => R.add_comm _ _)
      add_neg := fun _ => funext (fun _ => R.add_neg _)
      smul_add := fun _ _ _ => funext (fun _ => R.smul_add _ _ _)
      add_smul := fun _ _ _ => funext (fun _ => R.add_smul _ _ _)
      mul_smul := fun _ _ _ => funext (fun _ => R.mul_smul _ _ _)
      one_smul := fun _ => funext (fun _ => R.one_smul _)
      act_one := fun _ => funext (fun x => congrArg _ (hact_one x))
      act_mul := fun _ _ _ => funext (fun x => congrArg _ (hact_mul x _ _).symm)
      act_add := fun _ _ _ => rfl
      act_smul := fun _ _ _ => rfl
    }
    ∀ (k : Nat) (f : Cochain H (X → M) (k + 1)),
      IsCocycle RW (k + 1) f → IsCoboundary RW (k + 1) f := by
  intro RW k f hCoc
  let prepend : H.car → (Fin k → H.car) → Fin (k + 1) → H.car :=
    fun c g j => if hj : j.1 = 0 then c else g ⟨j.1 - 1, by omega⟩
  let h : Cochain H (X → M) k := fun g x => f (prepend (coord x) g) (base x)
  refine ⟨h, fun g => funext (fun x => ?_)⟩
  let gp : Fin (k + 2) → H.car := fun j => if hj : j.1 = 0 then coord x else g ⟨j.1 - 1, by omega⟩
  have h0 : coboundary RW (k + 1) f gp (base x) = R.zero := congrFun (hCoc gp) (base x)
  have hdropF : dropFirst gp = g := funext (fun j => by
    change (if h' : j.1 + 1 = 0 then coord x else g ⟨j.1 + 1 - 1, _⟩) = g j
    simp)
  have hmul0 : mulFace ⟨0, Nat.zero_lt_succ k⟩ gp = prepend (H.mul (coord x) (g ⟨0, Nat.zero_lt_succ k⟩)) (dropFirst g) :=
    funext (fun ⟨j, hj⟩ => by
      by_cases h0j : j = 0
      · subst h0j; simp [mulFace, gp, prepend]
      · simp only [mulFace, gp, prepend, dropFirst, h0j, dite_false, if_false]
        have hpos : ¬ (j < 0) := Nat.not_lt_zero j
        have hj1 : ¬ (j + 1 = 0) := by omega
        simp only [hpos, hj1, if_false, dite_false]
        congr 1; exact Fin.ext (by dsimp only; omega))
  have hmulS : ∀ l : Fin k, mulFace ⟨l.1 + 1, Nat.succ_lt_succ l.2⟩ gp = prepend (coord x) (mulFace l g) := by
    intro l
    funext ⟨j, hj⟩
    by_cases h0j : j = 0
    · subst h0j; simp [mulFace, gp, prepend]
    · simp only [mulFace, gp, prepend, h0j, dite_false]
      by_cases hlt : j < l.1 + 1
      · have hlt' : j - 1 < l.1 := by omega
        simp [hlt, hlt']
      · by_cases heq : j = l.1 + 1
        · have heq' : j - 1 = l.1 := by omega
          have hlt' : ¬ (j - 1 < l.1) := by omega
          rw [if_neg hlt, if_pos heq, if_neg hlt', if_pos heq']
          have h1 : ¬ (l.1 + 1 = 0) := by omega
          have h2 : ¬ (l.1 + 1 + 1 = 0) := by omega
          simp only [h1, h2, dite_false]
          rfl
        · have hlt' : ¬ (j - 1 < l.1) := by omega
          have heq' : ¬ (j - 1 = l.1) := by omega
          have hj1 : ¬ (j + 1 = 0) := by omega
          have hsub : j + 1 - 1 = j - 1 + 1 := by omega
          simp only [hlt, heq, hlt', heq', if_false, hj1, dite_false]
          congr 1; exact Fin.ext hsub
  have hdropL : dropLast gp = prepend (coord x) (dropLast g) := funext (fun ⟨j, hj⟩ => by
    by_cases h0j : j = 0
    · subst h0j; simp [dropLast, gp, prepend]
    · simp [dropLast, gp, prepend, h0j])
  have heval : coboundary RW (k + 1) f gp (base x) =
      R.add (f g x) (R.neg (coboundary RW k h g x)) := by
    unfold coboundary
    change R.add (R.add (f (dropFirst gp) (actR (base x) (gp ⟨0, Nat.zero_lt_succ (k + 1)⟩)))
      (finSum (fun _ => R.zero) (fun a b y => R.add (a y) (b y))
        (fun j : Fin (k + 1) => signNeg (fun a y => R.neg (a y)) (j.1 + 1) (f (mulFace j gp))) (base x)))
      (signNeg (fun a y => R.neg (a y)) (k + 2) (f (dropLast gp)) (base x)) =
      R.add (f g x) (R.neg (R.add (R.add (h (dropFirst g) (actR x (g ⟨0, Nat.zero_lt_succ k⟩)))
        (finSum (fun _ => R.zero) (fun a b y => R.add (a y) (b y))
          (fun j : Fin k => signNeg (fun a y => R.neg (a y)) (j.1 + 1) (h (mulFace j g))) x))
        (signNeg (fun a y => R.neg (a y)) (k + 1) (h (dropLast g)) x)))
    rw [hdropF, finSum_eval, finSum_eval, signNeg_eval, signNeg_eval]
    have hgp0 : gp ⟨0, Nat.zero_lt_succ (k + 1)⟩ = coord x := rfl
    rw [hgp0, hbc x]
    rw [finSum_succ_first R.zero R.add R.add_assoc R.zero_add (gr_add_zero R)]
    rw [signNeg_eval, hmul0]
    have hterm0 : signNeg R.neg 1 (f (prepend (H.mul (coord x) (g ⟨0, Nat.zero_lt_succ k⟩)) (dropFirst g)) (base x)) =
        R.neg (h (dropFirst g) (actR x (g ⟨0, Nat.zero_lt_succ k⟩))) := by
      dsimp only [h]; rw [hbase, hcoord]; rfl
    have hsum_neg : finSum R.zero R.add (fun j : Fin k =>
          signNeg (fun a y => R.neg (a y)) (j.1 + 1 + 1) (f (mulFace ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ gp)) (base x)) =
        R.neg (finSum R.zero R.add (fun j : Fin k => signNeg (fun a y => R.neg (a y)) (j.1 + 1) (h (mulFace j g)) x)) := by
      rw [finSum_gr_neg R]
      apply finSum_congr; intro j
      rw [signNeg_eval, signNeg_eval, hmulS j]
      exact signNeg_succ R (j.1 + 1) _
    have hlast_neg : signNeg R.neg (k + 2) (f (dropLast gp) (base x)) =
        R.neg (signNeg R.neg (k + 1) (h (dropLast g) x)) := by
      rw [hdropL]; exact signNeg_succ R (k + 1) _
    rw [hterm0, hsum_neg, hlast_neg, gr_neg_add_distrib, gr_neg_add_distrib, R.add_assoc, R.add_assoc]
  rw [heval] at h0
  exact ((gr_sub_eq_zero_iff R _ _).mp h0).symm

private def CoindGRep {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) : GRep F G (G.car → M) where
  zero := fun _ => R.zero
  add := fun a b x => R.add (a x) (b x)
  neg := fun a x => R.neg (a x)
  smul := fun c a x => R.smul c (a x)
  act := fun g a x => a (G.mul x g)
  add_assoc := fun _ _ _ => funext (fun _ => R.add_assoc _ _ _)
  zero_add := fun _ => funext (fun _ => R.zero_add _)
  add_comm := fun _ _ => funext (fun _ => R.add_comm _ _)
  add_neg := fun _ => funext (fun _ => R.add_neg _)
  smul_add := fun _ _ _ => funext (fun _ => R.smul_add _ _ _)
  add_smul := fun _ _ _ => funext (fun _ => R.add_smul _ _ _)
  mul_smul := fun _ _ _ => funext (fun _ => R.mul_smul _ _ _)
  one_smul := fun _ => funext (fun _ => R.one_smul _)
  act_one := fun _ => funext (fun x => congrArg _ (G.mul_one x))
  act_mul := fun _ _ _ => funext (fun x => congrArg _ (G.mul_assoc x _ _).symm)
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

private def coindIncl {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (m : M) : G.car → M :=
  fun x => R.act x m

private lemma coindGRep_vanish {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (k : Nat) (f : Cochain G (G.car → M) (k + 1))
    (hCoc : IsCocycle (CoindGRep R) (k + 1) f) : IsCoboundary (CoindGRep R) (k + 1) f :=
  coind_vanish_fn R G.mul G.mul_one G.mul_assoc (fun _ => G.one) id G.one_mul (fun _ _ => rfl) (fun _ _ => rfl) k f hCoc

private lemma coindGRep_free_vanish {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M) (k : Nat)
    (f : Cochain (FreeGrp r) ((SemiDirect (FreeGrp r) Q α).car → M) (k + 1))
    (hCoc : IsCocycle (restrictFree (CoindGRep R)) (k + 1) f) :
    IsCoboundary (restrictFree (CoindGRep R)) (k + 1) f := by
  let G := SemiDirect (FreeGrp r) Q α
  exact coind_vanish_fn (restrictFree R)
    (fun (x : G.car) (u : (FreeGrp r).car) => G.mul x ((sdInclN α).fn u))
    (fun x => G.mul_one x)
    (fun x u₁ u₂ => by rw [G.mul_assoc, ← (sdInclN α).map_mul])
    (fun x => sdPair α (FreeGrp r).one x.2)
    (fun x => α.act (Q.inv x.2) x.1)
    (fun ⟨v, q⟩ => by
      apply Prod.ext
      · change (FreeGrp r).mul (FreeGrp r).one (α.act q (α.act (Q.inv q) v)) = v
        rw [(FreeGrp r).one_mul, ← α.act_mul, Q.mul_inv, α.act_one]
      · change Q.mul q Q.one = q; exact Q.mul_one q)
    (fun ⟨v, q⟩ u => by
      apply Prod.ext
      · rfl
      · change Q.mul q Q.one = q; exact Q.mul_one q)
    (fun ⟨v, q⟩ u => by
      change α.act (Q.inv (Q.mul q Q.one)) ((FreeGrp r).mul v (α.act q u)) =
        (FreeGrp r).mul (α.act (Q.inv q) v) u
      rw [Q.mul_one, α.act_map_mul, ← α.act_mul, Q.inv_mul, α.act_one])
    k f hCoc

private lemma coboundary_map {K : Type} {F : KField K} {G : Grp} {M N : Type}
    (RM : GRep F G M) (RN : GRep F G N) (φ : M → N)
    (hzero : φ RM.zero = RN.zero)
    (hadd : ∀ a b, φ (RM.add a b) = RN.add (φ a) (φ b))
    (hneg : ∀ a, φ (RM.neg a) = RN.neg (φ a))
    (hact : ∀ g a, φ (RM.act g a) = RN.act g (φ a))
    (i : Nat) (f : Cochain G M i) (g : Fin (i + 1) → G.car) :
    φ (coboundary RM i f g) = coboundary RN i (fun x => φ (f x)) g := by
  unfold coboundary
  rw [hadd, hadd, hact]
  have hsn : ∀ (n : Nat) (a : M), φ (signNeg RM.neg n a) = signNeg RN.neg n (φ a) := by
    intro n a; unfold signNeg; split
    · rfl
    · exact hneg a
  rw [hsn]
  congr 1; congr 1
  rw [finSum_hom RM.zero RM.add RN.zero RN.add φ hzero hadd]
  apply finSum_congr; intro j; exact hsn _ _

private lemma coindGRep_Q_vanish {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M) (k : Nat)
    (f : Cochain Q (FreeInv (CoindGRep R)) (k + 1))
    (hCoc : IsCocycle (FreeInvRep (CoindGRep R)) (k + 1) f) :
    IsCoboundary (FreeInvRep (CoindGRep R)) (k + 1) f := by
  let G := SemiDirect (FreeGrp r) Q α
  let toQ : FreeInv (CoindGRep R) → (Q.car → M) := fun φ q => φ.1 ((sdInclQ α).fn q)
  let ofQ : (Q.car → M) → FreeInv (CoindGRep R) := fun ψ =>
    ⟨fun x => ψ x.2, fun u => funext (fun ⟨v, q⟩ => by
      change ψ (Q.mul q Q.one) = ψ q; rw [Q.mul_one])⟩
  have hof_to : ∀ φ : FreeInv (CoindGRep R), ofQ (toQ φ) = φ := fun φ => by
    apply Subtype.ext; funext ⟨v, q⟩
    change φ.1 ((sdInclQ α).fn q) = φ.1 (sdPair α v q)
    have h1 := congrFun (φ.2 (α.act (Q.inv q) v)) ((sdInclQ α).fn q)
    have hmul : G.mul ((sdInclQ α).fn q) ((sdInclN α).fn (α.act (Q.inv q) v)) = sdPair α v q := by
      apply Prod.ext
      · change (FreeGrp r).mul (FreeGrp r).one (α.act q (α.act (Q.inv q) v)) = v
        rw [(FreeGrp r).one_mul, ← α.act_mul, Q.mul_inv, α.act_one]
      · exact Q.mul_one q
    change φ.1 (G.mul ((sdInclQ α).fn q) ((sdInclN α).fn (α.act (Q.inv q) v))) = φ.1 ((sdInclQ α).fn q) at h1
    rw [hmul] at h1
    exact h1.symm
  have hto_cob : ∀ (m : Nat) (c : Cochain Q (FreeInv (CoindGRep R)) m) (x : Fin (m + 1) → Q.car),
      toQ (coboundary (FreeInvRep (CoindGRep R)) m c x) =
      coboundary (CoindGRep (restrictQ R)) m (fun y => toQ (c y)) x := fun m c x =>
    coboundary_map (FreeInvRep (CoindGRep R)) (CoindGRep (restrictQ R)) toQ
      rfl (fun _ _ => rfl) (fun _ => rfl)
      (fun q φ => funext (fun q' => by
        change φ.1 (G.mul ((sdInclQ α).fn q') ((sdInclQ α).fn q)) = φ.1 ((sdInclQ α).fn (Q.mul q' q))
        rw [← (sdInclQ α).map_mul])) m c x
  let fQ : Cochain Q (Q.car → M) (k + 1) := fun g => toQ (f g)
  have hCocQ : IsCocycle (CoindGRep (restrictQ R)) (k + 1) fQ := fun g => by
    rw [← hto_cob (k + 1) f g, hCoc g]; rfl
  rcases coindGRep_vanish (restrictQ R) k fQ hCocQ with ⟨hQ, hhQ⟩
  refine ⟨fun g => ofQ (hQ g), fun g => ?_⟩
  rw [← hof_to (coboundary (FreeInvRep (CoindGRep R)) k (fun y => ofQ (hQ y)) g), ← hof_to (f g)]
  apply congrArg ofQ
  rw [hto_cob k (fun y => ofQ (hQ y)) g]
  have hto_of : (fun y => toQ (ofQ (hQ y))) = hQ := rfl
  rw [hto_of, hhQ g]

/-- Quotient `CoindG(M) / M` for dimension shifting. -/
private def CoindQuotRel {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (φ₁ φ₂ : G.car → M) : Prop :=
  ∃ m : M, ∀ x, R.add (φ₁ x) (R.neg (φ₂ x)) = R.act x m

private def CoindQuot {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) : Type :=
  Quot (CoindQuotRel R)

private lemma coindQuot_mk_eq_iff {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (φ₁ φ₂ : G.car → M) :
    Quot.mk (CoindQuotRel R) φ₁ = Quot.mk (CoindQuotRel R) φ₂ ↔ CoindQuotRel R φ₁ φ₂ := by
  apply quot_mk_eq_iff
  · intro a; refine ⟨R.zero, fun x => by rw [R.add_neg, gr_act_zero]⟩
  · intro a b ⟨m, hm⟩
    refine ⟨R.neg m, fun x => ?_⟩
    rw [gr_act_neg, ← hm x, gr_neg_add_distrib, gr_neg_neg, R.add_comm]
  · intro a b c ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
    refine ⟨R.add m₁ m₂, fun x => ?_⟩
    rw [R.act_add, ← h₁ x, ← h₂ x]
    calc R.add (a x) (R.neg (c x))
        = R.add (R.add (a x) (R.add (R.neg (b x)) (b x))) (R.neg (c x)) := by
            rw [gr_neg_add, gr_add_zero]
      _ = R.add (R.add (a x) (R.neg (b x))) (R.add (b x) (R.neg (c x))) := by
            rw [← R.add_assoc (a x), R.add_assoc]

private def CoindQuotRep {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) : GRep F G (CoindQuot R) where
  zero := Quot.mk _ (CoindGRep R).zero
  add := fun qa qb =>
    Quot.lift (fun a =>
      Quot.lift (fun b => Quot.mk (CoindQuotRel R) ((CoindGRep R).add a b))
        (fun b₁ b₂ ⟨m, hm⟩ => Quot.sound ⟨m, fun x => by
          change R.add (R.add (a x) (b₁ x)) (R.neg (R.add (a x) (b₂ x))) = R.act x m
          rw [gr_neg_add_distrib, ← hm x]
          calc R.add (R.add (a x) (b₁ x)) (R.add (R.neg (a x)) (R.neg (b₂ x)))
              = R.add (R.add (a x) (R.neg (a x))) (R.add (b₁ x) (R.neg (b₂ x))) := by
                  rw [R.add_assoc, ← R.add_assoc (b₁ x), R.add_comm (b₁ x) (R.neg (a x)), R.add_assoc, ← R.add_assoc (a x)]
            _ = R.add (b₁ x) (R.neg (b₂ x)) := by rw [R.add_neg, R.zero_add]⟩)
        qb)
      (fun a₁ a₂ ⟨m, hm⟩ => by
        induction qb using Quot.ind with
        | _ b =>
            exact Quot.sound ⟨m, fun x => by
              change R.add (R.add (a₁ x) (b x)) (R.neg (R.add (a₂ x) (b x))) = R.act x m
              rw [gr_neg_add_distrib, ← hm x]
              calc R.add (R.add (a₁ x) (b x)) (R.add (R.neg (a₂ x)) (R.neg (b x)))
                  = R.add (R.add (a₁ x) (R.neg (a₂ x))) (R.add (b x) (R.neg (b x))) := by
                      rw [R.add_assoc, ← R.add_assoc (b x), R.add_comm (b x) (R.neg (a₂ x)), R.add_assoc, ← R.add_assoc (a₁ x)]
                _ = R.add (a₁ x) (R.neg (a₂ x)) := by rw [R.add_neg, gr_add_zero]⟩)
      qa
  neg := Quot.lift (fun a => Quot.mk _ ((CoindGRep R).neg a))
    (fun a₁ a₂ ⟨m, hm⟩ => Quot.sound ⟨R.neg m, fun x => by
      change R.add (R.neg (a₁ x)) (R.neg (R.neg (a₂ x))) = R.act x (R.neg m)
      rw [gr_act_neg, ← hm x, gr_neg_add_distrib]⟩)
  smul := fun c => Quot.lift (fun a => Quot.mk _ ((CoindGRep R).smul c a))
    (fun a₁ a₂ ⟨m, hm⟩ => Quot.sound ⟨R.smul c m, fun x => by
      change R.add (R.smul c (a₁ x)) (R.neg (R.smul c (a₂ x))) = R.act x (R.smul c m)
      rw [R.act_smul, ← hm x, R.smul_add, gr_smul_neg]⟩)
  act := fun g => Quot.lift (fun a => Quot.mk _ ((CoindGRep R).act g a))
    (fun a₁ a₂ ⟨m, hm⟩ => Quot.sound ⟨R.act g m, fun x => by
      change R.add (a₁ (G.mul x g)) (R.neg (a₂ (G.mul x g))) = R.act x (R.act g m)
      rw [← R.act_mul, hm (G.mul x g)]⟩)
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) ((CoindGRep R).add_assoc a b c)
  zero_add := fun a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).zero_add a)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((CoindGRep R).add_comm a b)
  add_neg := fun a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).add_neg a)
  smul_add := fun c a b => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((CoindGRep R).smul_add c a b)
  add_smul := fun c d a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).add_smul c d a)
  mul_smul := fun c d a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).mul_smul c d a)
  one_smul := fun a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).one_smul a)
  act_one := fun a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).act_one a)
  act_mul := fun g h a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).act_mul g h a)
  act_add := fun g a b => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((CoindGRep R).act_add g a b)
  act_smul := fun g c a => by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((CoindGRep R).act_smul g c a)

private lemma coindQuot_mk_coboundary {K : Type} {F : KField K} {H G : Grp} {M : Type}
    (φ : GrpHom H G) (R : GRep F G M) (i : Nat) (f : Cochain H (G.car → M) i) (g : Fin (i + 1) → H.car) :
    Quot.mk (CoindQuotRel R) (coboundary (restrictHom φ (CoindGRep R)) i f g) =
    coboundary (restrictHom φ (CoindQuotRep R)) i (fun x => Quot.mk (CoindQuotRel R) (f x)) g :=
  coboundary_map (restrictHom φ (CoindGRep R)) (restrictHom φ (CoindQuotRep R))
    (Quot.mk (CoindQuotRel R)) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) i f g

private lemma coindIncl_coboundary {K : Type} {F : KField K} {H G : Grp} {M : Type}
    (φ : GrpHom H G) (R : GRep F G M) (i : Nat) (f : Cochain H M i) (g : Fin (i + 1) → H.car) :
    coindIncl R (coboundary (restrictHom φ R) i f g) =
    coboundary (restrictHom φ (CoindGRep R)) i (fun x => coindIncl R (f x)) g :=
  coboundary_map (restrictHom φ R) (restrictHom φ (CoindGRep R)) (coindIncl R)
    (funext (fun x => gr_act_zero R x))
    (fun a b => funext (fun x => R.act_add x a b))
    (fun a => funext (fun x => gr_act_neg R x a))
    (fun h a => funext (fun x => (R.act_mul x (φ.fn h) a).symm)) i f g

private lemma coindQuot_H1_free_zero {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M)
    (f : Cochain (FreeGrp r) (CoindQuot R) 1)
    (hCoc : IsCocycle (restrictFree (CoindQuotRep R)) 1 f) :
    IsCoboundary (restrictFree (CoindQuotRep R)) 1 f := by
  let G := SemiDirect (FreeGrp r) Q α
  have hlift : ∀ x : Fin 1 → (FreeGrp r).car, ∃ a : G.car → M, Quot.mk (CoindQuotRel R) a = f x :=
    fun x => Quot.exists_rep (f x)
  let u : Cochain (FreeGrp r) (G.car → M) 1 := fun x => Classical.choose (hlift x)
  have hu : ∀ x, Quot.mk (CoindQuotRel R) (u x) = f x := fun x => Classical.choose_spec (hlift x)
  have hdu_mem : ∀ x : Fin 2 → (FreeGrp r).car,
      ∃ m : M, ∀ z : G.car, coboundary (restrictFree (CoindGRep R)) 1 u x z = R.act z m := by
    intro x
    have hq : Quot.mk (CoindQuotRel R) (coboundary (restrictFree (CoindGRep R)) 1 u x) =
        Quot.mk (CoindQuotRel R) (CoindGRep R).zero := by
      rw [coindQuot_mk_coboundary (sdInclN α) R 1 u x]
      have hfu : (fun y => Quot.mk (CoindQuotRel R) (u y)) = f := funext hu
      rw [hfu]; exact hCoc x
    rcases (coindQuot_mk_eq_iff R _ _).mp hq with ⟨m, hm⟩
    refine ⟨m, fun z => ?_⟩
    have hz := hm z
    change R.add (coboundary (restrictFree (CoindGRep R)) 1 u x z) (R.neg R.zero) = R.act z m at hz
    rw [gr_neg_zero, gr_add_zero] at hz
    exact hz
  let w : Cochain (FreeGrp r) M 2 := fun x => coboundary (restrictFree (CoindGRep R)) 1 u x G.one
  have hw_eq : ∀ x, coindIncl R (w x) = coboundary (restrictFree (CoindGRep R)) 1 u x := by
    intro x
    rcases hdu_mem x with ⟨m, hm⟩
    have hm1 : w x = m := by dsimp only [w]; rw [hm G.one, R.act_one]
    funext z; dsimp only [coindIncl]; rw [hm1, hm z]
  have hw_coc : IsCocycle (restrictFree R) 2 w := by
    intro x
    have h1 := congrFun (coindIncl_coboundary (sdInclN α) R 2 w x) G.one
    have h2 : (fun y => coindIncl R (w y)) = coboundary (restrictFree (CoindGRep R)) 1 u := funext hw_eq
    rw [h2, coboundary_coboundary (restrictFree (CoindGRep R)) 1 u x] at h1
    change R.act G.one (coboundary (restrictFree R) 2 w x) = R.zero at h1
    rw [R.act_one] at h1
    exact h1
  rcases freeGrp_H2_zero r (restrictFree R) w hw_coc with ⟨v, hv⟩
  let u' : Cochain (FreeGrp r) (G.car → M) 1 :=
    cochainSub (restrictFree (CoindGRep R)) u (fun y => coindIncl R (v y))
  have hu'_coc : IsCocycle (restrictFree (CoindGRep R)) 1 u' := by
    intro x
    dsimp only [u']
    rw [coboundary_sub (restrictFree (CoindGRep R)) 1 u (fun y => coindIncl R (v y)) x,
        ← coindIncl_coboundary (sdInclN α) R 1 v x]
    have hvx : coindIncl R (coboundary (restrictFree R) 1 v x) = coboundary (restrictFree (CoindGRep R)) 1 u x := by
      rw [hv x, hw_eq x]
    rw [hvx]; exact (CoindGRep R).add_neg _
  rcases coindGRep_free_vanish R 0 u' hu'_coc with ⟨c, hc⟩
  refine ⟨fun y => Quot.mk (CoindQuotRel R) (c y), fun x => ?_⟩
  rw [← coindQuot_mk_coboundary (sdInclN α) R 0 c x, hc x, ← hu x]
  apply Quot.sound
  refine ⟨R.neg (v x), fun z => ?_⟩
  change R.add (R.add (u x z) (R.neg (R.act z (v x)))) (R.neg (u x z)) = R.act z (R.neg (v x))
  rw [R.add_comm (u x z), R.add_assoc, R.add_neg, gr_add_zero, gr_act_neg]

private lemma coindQuot_freeInv_surj {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M)
    (hF1 : ∀ c : Cochain (FreeGrp r) M 1, IsCocycle (restrictFree R) 1 c → IsCoboundary (restrictFree R) 1 c)
    (y : FreeInv (CoindQuotRep R)) :
    ∃ a : FreeInv (CoindGRep R), Quot.mk (CoindQuotRel R) a.1 = y.1 := by
  let G := SemiDirect (FreeGrp r) Q α
  rcases Quot.exists_rep y.1 with ⟨φ, hφ⟩
  have hinv_mem : ∀ u : (FreeGrp r).car,
      ∃ m : M, ∀ z : G.car, R.add (φ (G.mul z ((sdInclN α).fn u))) (R.neg (φ z)) = R.act z m := by
    intro u
    have hq : Quot.mk (CoindQuotRel R) ((CoindGRep R).act ((sdInclN α).fn u) φ) = Quot.mk (CoindQuotRel R) φ := by
      change (CoindQuotRep R).act ((sdInclN α).fn u) (Quot.mk (CoindQuotRel R) φ) = Quot.mk (CoindQuotRel R) φ
      rw [hφ]; exact y.2 u
    exact (coindQuot_mk_eq_iff R _ _).mp hq
  let c : Cochain (FreeGrp r) M 1 := fun g =>
    R.add (φ ((sdInclN α).fn (g ⟨0, Nat.zero_lt_one⟩))) (R.neg (φ G.one))
  have hc_eq : ∀ u : (FreeGrp r).car, ∀ z : G.car,
      R.add (φ (G.mul z ((sdInclN α).fn u))) (R.neg (φ z)) = R.act z (c (fun _ => u)) := by
    intro u z
    rcases hinv_mem u with ⟨m, hm⟩
    have hm1 : c (fun _ => u) = m := by
      dsimp only [c]
      have h1 := hm G.one
      rw [G.one_mul, R.act_one] at h1
      exact h1
    rw [hm1, hm z]
  have hc_coc : IsCocycle (restrictFree R) 1 c := by
    intro g
    let u := g ⟨0, Nat.zero_lt_succ 1⟩
    let v := g ⟨1, Nat.lt_succ_self 1⟩
    have hg : g = fun i => if i.1 = 0 then u else v :=
      funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
    rw [hg, coboundary_deg1_eq]
    have h1 := hc_eq v ((sdInclN α).fn u)
    have h2 := hc_eq u G.one
    have h3 := hc_eq ((FreeGrp r).mul u v) G.one
    rw [G.one_mul, R.act_one] at h2 h3
    rw [← (sdInclN α).map_mul u v] at h1
    change R.add (R.add (R.act ((sdInclN α).fn u) (c (fun _ => v)))
      (R.neg (c (fun _ => (FreeGrp r).mul u v)))) (c (fun _ => u)) = R.zero
    rw [← h1, ← h2, ← h3, gr_neg_add_distrib, gr_neg_neg]
    calc R.add (R.add (R.add (φ ((sdInclN α).fn ((FreeGrp r).mul u v))) (R.neg (φ ((sdInclN α).fn u))))
          (R.add (R.neg (φ ((sdInclN α).fn ((FreeGrp r).mul u v)))) (φ G.one)))
          (R.add (φ ((sdInclN α).fn u)) (R.neg (φ G.one)))
        = R.add (R.add (R.add (φ ((sdInclN α).fn ((FreeGrp r).mul u v))) (R.neg (φ ((sdInclN α).fn ((FreeGrp r).mul u v)))))
            (R.add (R.neg (φ ((sdInclN α).fn u))) (φ G.one)))
            (R.add (φ ((sdInclN α).fn u)) (R.neg (φ G.one))) := by
              congr 1
              rw [R.add_assoc, ← R.add_assoc (R.neg (φ ((sdInclN α).fn u))),
                  R.add_comm (R.neg (φ ((sdInclN α).fn u))) (R.neg (φ ((sdInclN α).fn ((FreeGrp r).mul u v)))),
                  R.add_assoc, ← R.add_assoc (φ ((sdInclN α).fn ((FreeGrp r).mul u v)))]
      _ = R.zero := by
            rw [R.add_neg, R.zero_add, R.add_assoc, ← R.add_assoc (φ G.one),
                R.add_comm (φ G.one) (φ ((sdInclN α).fn u)), R.add_assoc, R.add_neg, gr_add_zero, gr_neg_add]
  rcases hF1 c hc_coc with ⟨h0, hh0⟩
  let m0 := h0 Fin.elim0
  refine ⟨⟨fun z => R.add (φ z) (R.neg (R.act z m0)), fun u => funext (fun z => ?_)⟩, ?_⟩
  · have hu := hh0 (fun _ => u)
    rw [coboundary_deg0_eq] at hu
    change R.add (R.act ((sdInclN α).fn u) m0) (R.neg m0) = c (fun _ => u) at hu
    have hz := hc_eq u z
    rw [← hu, R.act_add, gr_act_neg, ← R.act_mul] at hz
    have hdiff : R.add (R.add (φ (G.mul z ((sdInclN α).fn u))) (R.neg (R.act (G.mul z ((sdInclN α).fn u)) m0)))
        (R.neg (R.add (φ z) (R.neg (R.act z m0)))) = R.zero := by
      rw [gr_neg_add_distrib, gr_neg_neg]
      calc R.add (R.add (φ (G.mul z ((sdInclN α).fn u))) (R.neg (R.act (G.mul z ((sdInclN α).fn u)) m0)))
            (R.add (R.neg (φ z)) (R.act z m0))
          = R.add (R.add (φ (G.mul z ((sdInclN α).fn u))) (R.neg (φ z)))
              (R.neg (R.add (R.act (G.mul z ((sdInclN α).fn u)) m0) (R.neg (R.act z m0)))) := by
                rw [gr_neg_add_distrib, gr_neg_neg, R.add_assoc,
                    ← R.add_assoc (R.neg (R.act (G.mul z ((sdInclN α).fn u)) m0)),
                    R.add_comm (R.neg (R.act (G.mul z ((sdInclN α).fn u)) m0)) (R.neg (φ z)),
                    R.add_assoc, ← R.add_assoc (φ (G.mul z ((sdInclN α).fn u)))]
        _ = R.zero := by rw [hz, R.add_neg]
    exact (gr_sub_eq_zero_iff R _ _).mp hdiff
  · rw [← hφ]; apply Quot.sound
    refine ⟨R.neg m0, fun z => ?_⟩
    change R.add (R.add (φ z) (R.neg (R.act z m0))) (R.neg (φ z)) = R.act z (R.neg m0)
    rw [R.add_comm (φ z), R.add_assoc, R.add_neg, gr_add_zero, gr_act_neg]

private lemma coindQuot_Q_shift {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {M : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) M)
    (hF1 : ∀ c : Cochain (FreeGrp r) M 1, IsCocycle (restrictFree R) 1 c → IsCoboundary (restrictFree R) 1 c)
    (k : Nat)
    (hQk : ∀ c : Cochain Q (FreeInv R) (k + 2), IsCocycle (FreeInvRep R) (k + 2) c → IsCoboundary (FreeInvRep R) (k + 2) c)
    (f : Cochain Q (FreeInv (CoindQuotRep R)) (k + 1))
    (hCoc : IsCocycle (FreeInvRep (CoindQuotRep R)) (k + 1) f) :
    IsCoboundary (FreeInvRep (CoindQuotRep R)) (k + 1) f := by
  let G := SemiDirect (FreeGrp r) Q α
  let πInv : FreeInv (CoindGRep R) → FreeInv (CoindQuotRep R) := fun a =>
    ⟨Quot.mk (CoindQuotRel R) a.1, fun u => congrArg (Quot.mk (CoindQuotRel R)) (a.2 u)⟩
  let ιInv : FreeInv R → FreeInv (CoindGRep R) := fun m =>
    ⟨coindIncl R m.1, fun u => funext (fun z => by
      change R.act (G.mul z ((sdInclN α).fn u)) m.1 = R.act z m.1
      rw [R.act_mul, m.2 u])⟩
  have hlift : ∀ x : Fin (k + 1) → Q.car, ∃ a : FreeInv (CoindGRep R), πInv a = f x := fun x => by
    rcases coindQuot_freeInv_surj R hF1 (f x) with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  let u : Cochain Q (FreeInv (CoindGRep R)) (k + 1) := fun x => Classical.choose (hlift x)
  have hu : ∀ x, πInv (u x) = f x := fun x => Classical.choose_spec (hlift x)
  have hpi_cob : ∀ (i : Nat) (c : Cochain Q (FreeInv (CoindGRep R)) i) (x : Fin (i + 1) → Q.car),
      πInv (coboundary (FreeInvRep (CoindGRep R)) i c x) =
      coboundary (FreeInvRep (CoindQuotRep R)) i (fun y => πInv (c y)) x := fun i c x =>
    coboundary_map (FreeInvRep (CoindGRep R)) (FreeInvRep (CoindQuotRep R)) πInv
      (Subtype.ext rfl) (fun _ _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
      (fun _ _ => Subtype.ext rfl) i c x
  have hiota_cob : ∀ (i : Nat) (c : Cochain Q (FreeInv R) i) (x : Fin (i + 1) → Q.car),
      ιInv (coboundary (FreeInvRep R) i c x) =
      coboundary (FreeInvRep (CoindGRep R)) i (fun y => ιInv (c y)) x := fun i c x =>
    coboundary_map (FreeInvRep R) (FreeInvRep (CoindGRep R)) ιInv
      (Subtype.ext (funext (fun z => gr_act_zero R z)))
      (fun a b => Subtype.ext (funext (fun z => R.act_add z a.1 b.1)))
      (fun a => Subtype.ext (funext (fun z => gr_act_neg R z a.1)))
      (fun q a => Subtype.ext (funext (fun z => (R.act_mul z ((sdInclQ α).fn q) a.1).symm))) i c x
  have hdu_mem : ∀ x : Fin (k + 2) → Q.car,
      ∃ m : FreeInv R, ιInv m = coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x := by
    intro x
    have hq : Quot.mk (CoindQuotRel R) (coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x).1 =
        Quot.mk (CoindQuotRel R) (CoindGRep R).zero := by
      have h1 := congrArg Subtype.val (hpi_cob (k + 1) u x)
      have hfu : (fun y => πInv (u y)) = f := funext hu
      rw [hfu, hCoc x] at h1
      exact h1
    rcases (coindQuot_mk_eq_iff R _ _).mp hq with ⟨m, hm⟩
    have hm_eq : ∀ z, (coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x).1 z = R.act z m := fun z => by
      have hz := hm z
      change R.add ((coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x).1 z) (R.neg R.zero) = R.act z m at hz
      rw [gr_neg_zero, gr_add_zero] at hz
      exact hz
    have hm_inv : ∀ v : (FreeGrp r).car, R.act ((sdInclN α).fn v) m = m := fun v => by
      have h1 := congrFun ((coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x).2 v) G.one
      change (coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x).1 (G.mul G.one ((sdInclN α).fn v)) =
        (coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x).1 G.one at h1
      rw [G.one_mul, hm_eq, hm_eq, R.act_one] at h1
      exact h1
    exact ⟨⟨m, hm_inv⟩, Subtype.ext (funext (fun z => (hm_eq z).symm))⟩
  let w : Cochain Q (FreeInv R) (k + 2) := fun x => Classical.choose (hdu_mem x)
  have hw_eq : ∀ x, ιInv (w x) = coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x :=
    fun x => Classical.choose_spec (hdu_mem x)
  have hw_coc : IsCocycle (FreeInvRep R) (k + 2) w := by
    intro x
    apply Subtype.ext
    have h1 := congrFun (congrArg Subtype.val (hiota_cob (k + 2) w x)) G.one
    have h2 : (fun y => ιInv (w y)) = coboundary (FreeInvRep (CoindGRep R)) (k + 1) u := funext hw_eq
    rw [h2, coboundary_coboundary (FreeInvRep (CoindGRep R)) (k + 1) u x] at h1
    change R.act G.one (coboundary (FreeInvRep R) (k + 2) w x).1 = R.zero at h1
    rw [R.act_one] at h1
    exact h1
  rcases hQk w hw_coc with ⟨v, hv⟩
  let u' : Cochain Q (FreeInv (CoindGRep R)) (k + 1) :=
    cochainSub (FreeInvRep (CoindGRep R)) u (fun y => ιInv (v y))
  have hu'_coc : IsCocycle (FreeInvRep (CoindGRep R)) (k + 1) u' := by
    intro x
    dsimp only [u']
    rw [coboundary_sub (FreeInvRep (CoindGRep R)) (k + 1) u (fun y => ιInv (v y)) x,
        ← hiota_cob (k + 1) v x, hv x, hw_eq x]
    exact (FreeInvRep (CoindGRep R)).add_neg _
  rcases coindGRep_Q_vanish R k u' hu'_coc with ⟨c, hc⟩
  refine ⟨fun y => πInv (c y), fun x => ?_⟩
  rw [← hpi_cob k c x, hc x, ← hu x]
  apply Subtype.ext
  apply Quot.sound
  refine ⟨R.neg (v x).1, fun z => ?_⟩
  change R.add (R.add ((u x).1 z) (R.neg (R.act z (v x).1))) (R.neg ((u x).1 z)) = R.act z (R.neg (v x).1)
  rw [R.add_comm ((u x).1 z), R.add_assoc, R.add_neg, gr_add_zero, gr_act_neg]

private lemma coindQuot_G_shift {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (k : Nat)
    (hQ : ∀ c : Cochain G (CoindQuot R) (k + 1), IsCocycle (CoindQuotRep R) (k + 1) c → IsCoboundary (CoindQuotRep R) (k + 1) c)
    (f : Cochain G M (k + 2)) (hCoc : IsCocycle R (k + 2) f) :
    IsCoboundary R (k + 2) f := by
  have hiota_cob : ∀ (i : Nat) (c : Cochain G M i) (x : Fin (i + 1) → G.car),
      coindIncl R (coboundary R i c x) = coboundary (CoindGRep R) i (fun y => coindIncl R (c y)) x :=
    fun i c x => coboundary_map R (CoindGRep R) (coindIncl R)
      (funext (fun z => gr_act_zero R z))
      (fun a b => funext (fun z => R.act_add z a b))
      (fun a => funext (fun z => gr_act_neg R z a))
      (fun g a => funext (fun z => (R.act_mul z g a).symm)) i c x
  have hmk_cob : ∀ (i : Nat) (c : Cochain G (G.car → M) i) (x : Fin (i + 1) → G.car),
      Quot.mk (CoindQuotRel R) (coboundary (CoindGRep R) i c x) =
      coboundary (CoindQuotRep R) i (fun y => Quot.mk (CoindQuotRel R) (c y)) x :=
    fun i c x => coboundary_map (CoindGRep R) (CoindQuotRep R) (Quot.mk (CoindQuotRel R))
      rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) i c x
  have hf_coc : IsCocycle (CoindGRep R) (k + 2) (fun y => coindIncl R (f y)) := by
    intro x
    rw [← hiota_cob (k + 2) f x, hCoc x]
    exact funext (fun z => gr_act_zero R z)
  rcases coindGRep_vanish R (k + 1) (fun y => coindIncl R (f y)) hf_coc with ⟨u, hu⟩
  have hpu_coc : IsCocycle (CoindQuotRep R) (k + 1) (fun y => Quot.mk (CoindQuotRel R) (u y)) := by
    intro x
    rw [← hmk_cob (k + 1) u x, hu x]
    apply Quot.sound
    refine ⟨f x, fun z => ?_⟩
    change R.add (R.act z (f x)) (R.neg R.zero) = R.act z (f x)
    rw [gr_neg_zero, gr_add_zero]
  rcases hQ (fun y => Quot.mk (CoindQuotRel R) (u y)) hpu_coc with ⟨vQ, hvQ⟩
  have hlift : ∀ x : Fin k → G.car, ∃ a : G.car → M, Quot.mk (CoindQuotRel R) a = vQ x :=
    fun x => Quot.exists_rep (vQ x)
  let v : Cochain G (G.car → M) k := fun x => Classical.choose (hlift x)
  have hv : ∀ x, Quot.mk (CoindQuotRel R) (v x) = vQ x := fun x => Classical.choose_spec (hlift x)
  let u' : Cochain G (G.car → M) (k + 1) := cochainSub (CoindGRep R) u (coboundary (CoindGRep R) k v)
  have hu'_mem : ∀ x : Fin (k + 1) → G.car, ∃ m : M, ∀ z, u' x z = R.act z m := fun x => by
    have hq : Quot.mk (CoindQuotRel R) (u x) = Quot.mk (CoindQuotRel R) (coboundary (CoindGRep R) k v x) := by
      rw [hmk_cob k v x]
      have hfv : (fun y => Quot.mk (CoindQuotRel R) (v y)) = vQ := funext hv
      rw [hfv, hvQ x]
    exact (coindQuot_mk_eq_iff R _ _).mp hq
  let w : Cochain G M (k + 1) := fun x => u' x G.one
  have hw_eq : ∀ x, coindIncl R (w x) = u' x := fun x => by
    rcases hu'_mem x with ⟨m, hm⟩
    have hm1 : w x = m := by dsimp only [w]; rw [hm G.one, R.act_one]
    funext z; dsimp only [coindIncl]; rw [hm1, hm z]
  refine ⟨w, fun x => ?_⟩
  have h1 := congrFun (hiota_cob (k + 1) w x) G.one
  have h2 : (fun y => coindIncl R (w y)) = u' := funext hw_eq
  rw [h2] at h1
  have h3 : coboundary (CoindGRep R) (k + 1) u' x = coindIncl R (f x) := by
    dsimp only [u']
    rw [coboundary_sub (CoindGRep R) (k + 1) u (coboundary (CoindGRep R) k v) x, hu x,
        coboundary_coboundary (CoindGRep R) k v x]
    funext z; change R.add (R.act z (f x)) (R.neg R.zero) = R.act z (f x)
    rw [gr_neg_zero, gr_add_zero]
  rw [h3] at h1
  change R.act G.one (coboundary R (k + 1) w x) = R.act G.one (f x) at h1
  rw [R.act_one, R.act_one] at h1
  exact h1

/-- Dimension-shifting theorem: for `G = F_r ⋊ Q` and ANY `G`-module `M`, if `H^1(F_r, M) = 0`
    and `H^j(Q, M^{F_r}) = 0` for all `j ≥ 1`, then `H^k(G, M) = 0` for all `k ≥ 1`. -/
private lemma semidirect_H_vanish_of_H1_free_zero {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} :
    ∀ (k : Nat) (M : Type) (R : GRep F (SemiDirect (FreeGrp r) Q α) M),
      (∀ c : Cochain (FreeGrp r) M 1, IsCocycle (restrictFree R) 1 c → IsCoboundary (restrictFree R) 1 c) →
      (∀ (j : Nat) (c : Cochain Q (FreeInv R) (j + 1)),
        IsCocycle (FreeInvRep R) (j + 1) c → IsCoboundary (FreeInvRep R) (j + 1) c) →
      ∀ (f : Cochain (SemiDirect (FreeGrp r) Q α) M (k + 1)),
        IsCocycle R (k + 1) f → IsCoboundary R (k + 1) f := by
  intro k
  induction k with
  | zero =>
      intro M R hF1 hQ f hCoc
      exact semidirect_H1_vanish R hF1 (hQ 0) f hCoc
  | succ k' ih =>
      intro M R hF1 hQ f hCoc
      apply coindQuot_G_shift R k' _ f hCoc
      exact ih (CoindQuot R) (CoindQuotRep R)
        (coindQuot_H1_free_zero R)
        (fun j => coindQuot_Q_shift R hF1 j (hQ (j + 1)))

/-! ### Section 5.3: `H^1(F_r, I_G(L)) = 0` and Strong Algebraic Goodness of `F_r ⋊ Q` -/

private lemma isRepFun_comap_hom {K : Type} (F : KField K) {H G : Grp} (φ : GrpHom H G)
    {h : G.car → K} (hh : IsRepFun F G h) : IsRepFun F H (fun x => h (φ.fn x)) := by
  rcases hh with ⟨d, u, c, huc⟩
  refine ⟨d, fun j x => u j (φ.fn x), fun g j => c (φ.fn g) j, fun g x => ?_⟩
  dsimp only
  rw [φ.map_mul]
  exact huc (φ.fn g) (φ.fn x)

private def sdProjQ {N Q : Grp} (α : GrpAction Q N) : GrpHom (SemiDirect N Q α) Q where
  fn := Prod.snd
  map_mul := fun _ _ => rfl

private lemma sd_decomp_qn {r : Nat} {Q : Grp} (α : GrpAction Q (FreeGrp r))
    (x : (SemiDirect (FreeGrp r) Q α).car) :
    x = (SemiDirect (FreeGrp r) Q α).mul ((sdInclQ α).fn x.2)
          ((sdInclN α).fn (α.act (Q.inv x.2) x.1)) := by
  apply Prod.ext
  · change x.1 = (FreeGrp r).mul (FreeGrp r).one (α.act x.2 (α.act (Q.inv x.2) x.1))
    rw [(FreeGrp r).one_mul, ← α.act_mul, Q.mul_inv, α.act_one]
  · change x.2 = Q.mul x.2 Q.one
    rw [Q.mul_one]

private lemma sd_comm_nq {r : Nat} {Q : Grp} (α : GrpAction Q (FreeGrp r))
    (u : (FreeGrp r).car) (q : Q.car) :
    (SemiDirect (FreeGrp r) Q α).mul ((sdInclN α).fn u) ((sdInclQ α).fn q) =
    (SemiDirect (FreeGrp r) Q α).mul ((sdInclQ α).fn q) ((sdInclN α).fn (α.act (Q.inv q) u)) := by
  apply Prod.ext
  · change (FreeGrp r).mul u (α.act Q.one (FreeGrp r).one) =
      (FreeGrp r).mul (FreeGrp r).one (α.act q (α.act (Q.inv q) u))
    rw [α.act_one, (FreeGrp r).mul_one, (FreeGrp r).one_mul, ← α.act_mul, Q.mul_inv, α.act_one]
  · change Q.mul Q.one q = Q.mul q Q.one
    rw [Q.one_mul, Q.mul_one]

private def freeInvIGToIGQ {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {L : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) L) :
    FreeInv (IGRep R) → IG (restrictQ R) :=
  fun φ => ⟨fun q => φ.1.1 ((sdInclQ α).fn q), by
    rcases φ.1.2 with ⟨m, v, h, hr, hφ⟩
    exact ⟨m, v, fun j q => h j ((sdInclQ α).fn q),
      fun j => isRepFun_comap_hom F (sdInclQ α) (hr j),
      fun q => hφ ((sdInclQ α).fn q)⟩⟩

private def igQToFreeInvIG {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {L : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) L) :
    IG (restrictQ R) → FreeInv (IGRep R) :=
  fun ψ => ⟨⟨fun x => ψ.1 x.2, by
    rcases ψ.2 with ⟨m, v, h, hr, hψ⟩
    exact ⟨m, v, fun j x => h j ((sdProjQ α).fn x),
      fun j => isRepFun_comap_hom F (sdProjQ α) (hr j),
      fun x => hψ x.2⟩⟩, fun u => igExt (fun x => by
        change ψ.1 (Q.mul x.2 Q.one) = ψ.1 x.2
        rw [Q.mul_one])⟩

private lemma igQToFreeInvIG_left_inv {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {L : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) L) (φ : FreeInv (IGRep R)) :
    igQToFreeInvIG R (freeInvIGToIGQ R φ) = φ := by
  apply Subtype.ext
  apply igExt
  intro x
  change φ.1.1 ((sdInclQ α).fn x.2) = φ.1.1 x
  have hx := sd_decomp_qn α x
  have hinv := φ.2 (α.act (Q.inv x.2) x.1)
  have h1 : φ.1.1 x = ((IGRep R).act ((sdInclN α).fn (α.act (Q.inv x.2) x.1)) φ.1).1 ((sdInclQ α).fn x.2) := by
    change φ.1.1 x = φ.1.1 ((SemiDirect (FreeGrp r) Q α).mul ((sdInclQ α).fn x.2) ((sdInclN α).fn (α.act (Q.inv x.2) x.1)))
    rw [← hx]
  rw [hinv] at h1
  exact h1.symm

private lemma restrictQ_locallyFinite {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {L : Type}
    (R : GRep F (SemiDirect (FreeGrp r) Q α) L) (hLF : IsLocallyFinite R) :
    IsLocallyFinite (restrictQ R) := by
  intro v
  rcases hLF v with ⟨d, e, hspan, hinv⟩
  exact ⟨d, e, hspan, fun q j => hinv ((sdInclQ α).fn q) j⟩

private lemma freeInv_IG_Q_vanish {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {L : Type}
    (hGoodQ : IsStronglyAlgGood F Q)
    (R : GRep F (SemiDirect (FreeGrp r) Q α) L) (hLF : IsLocallyFinite R)
    (j : Nat) (c : Cochain Q (FreeInv (IGRep R)) (j + 1))
    (hCoc : IsCocycle (FreeInvRep (IGRep R)) (j + 1) c) :
    IsCoboundary (FreeInvRep (IGRep R)) (j + 1) c := by
  have hto_cob : ∀ (i : Nat) (f : Cochain Q (FreeInv (IGRep R)) i) (g : Fin (i + 1) → Q.car),
      freeInvIGToIGQ R (coboundary (FreeInvRep (IGRep R)) i f g) =
      coboundary (IGRep (restrictQ R)) i (fun y => freeInvIGToIGQ R (f y)) g :=
    fun i f g => coboundary_map (FreeInvRep (IGRep R)) (IGRep (restrictQ R)) (freeInvIGToIGQ R)
      (igExt (fun _ => rfl))
      (fun _ _ => igExt (fun _ => rfl))
      (fun _ => igExt (fun _ => rfl))
      (fun q φ => igExt (fun x => by
        change φ.1.1 ((SemiDirect (FreeGrp r) Q α).mul ((sdInclQ α).fn x) ((sdInclQ α).fn q)) =
          φ.1.1 ((sdInclQ α).fn (Q.mul x q))
        rw [(sdInclQ α).map_mul])) i f g
  have hfrom_cob : ∀ (i : Nat) (f : Cochain Q (IG (restrictQ R)) i) (g : Fin (i + 1) → Q.car),
      igQToFreeInvIG R (coboundary (IGRep (restrictQ R)) i f g) =
      coboundary (FreeInvRep (IGRep R)) i (fun y => igQToFreeInvIG R (f y)) g :=
    fun i f g => coboundary_map (IGRep (restrictQ R)) (FreeInvRep (IGRep R)) (igQToFreeInvIG R)
      (Subtype.ext (igExt (fun _ => rfl)))
      (fun _ _ => Subtype.ext (igExt (fun _ => rfl)))
      (fun _ => Subtype.ext (igExt (fun _ => rfl)))
      (fun q ψ => Subtype.ext (igExt (fun x => rfl))) i f g
  have hc'_coc : IsCocycle (IGRep (restrictQ R)) (j + 1) (fun y => freeInvIGToIGQ R (c y)) := by
    intro g
    rw [← hto_cob (j + 1) c g, hCoc g]
    exact igExt (fun _ => rfl)
  rcases (stronglyAlgGood_iff_vanish_IG F Q).mp hGoodQ L (restrictQ R) (restrictQ_locallyFinite R hLF) j
      (fun y => freeInvIGToIGQ R (c y)) hc'_coc with ⟨u, hu⟩
  refine ⟨fun y => igQToFreeInvIG R (u y), fun g => ?_⟩
  rw [← hfrom_cob j u g, hu g, igQToFreeInvIG_left_inv R (c g)]

private def stdBasis {K : Type} (F : KField K) (d : Nat) (i : Fin d) : Fin d → K :=
  fun j => if j = i then F.one else F.zero

private lemma finSum_extend_basis {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {p : Nat} (u : Fin p → M)
    (hu_ind : ∀ c : Fin p → K, finSum R.zero R.add (fun j => R.smul (c j) (u j)) = R.zero → ∀ j, c j = F.zero) :
    ∀ (m : Nat) (s : Fin m → M),
      ∃ (q : Nat) (w : Fin q → M),
        (∀ (cu : Fin p → K) (cw : Fin q → K),
          R.add (finSum R.zero R.add (fun j => R.smul (cu j) (u j)))
                (finSum R.zero R.add (fun k => R.smul (cw k) (w k))) = R.zero →
          (∀ j, cu j = F.zero) ∧ (∀ k, cw k = F.zero)) ∧
        (∀ i : Fin m, ∃ (cu : Fin p → K) (cw : Fin q → K),
          s i = R.add (finSum R.zero R.add (fun j => R.smul (cu j) (u j)))
                      (finSum R.zero R.add (fun k => R.smul (cw k) (w k)))) := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨0, Fin.elim0, fun cu cw h => ?_, fun i => Fin.elim0 i⟩
      have hz : finSum R.zero R.add (fun k : Fin 0 => R.smul (cw k) (Fin.elim0 k)) = R.zero := rfl
      rw [hz, gr_add_zero] at h
      exact ⟨hu_ind cu h, fun k => Fin.elim0 k⟩
  | succ k ih =>
      intro s
      rcases ih (fun i => s ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with ⟨q, w, hind, hspan⟩
      let v : M := s ⟨k, Nat.lt_succ_self k⟩
      by_cases hv : ∃ (cu : Fin p → K) (cw : Fin q → K),
          v = R.add (finSum R.zero R.add (fun j => R.smul (cu j) (u j)))
                    (finSum R.zero R.add (fun l => R.smul (cw l) (w l)))
      · refine ⟨q, w, hind, fun i => ?_⟩
        by_cases hi : i.1 < k
        · exact hspan ⟨i.1, hi⟩
        · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
          subst heq; exact hv
      · refine ⟨q + 1, fun l => if hl : l.1 < q then w ⟨l.1, hl⟩ else v, ?_, fun i => ?_⟩
        · intro cu cw h
          have hlast0 : cw ⟨q, Nat.lt_succ_self q⟩ = F.zero := by
            by_cases hc0 : cw ⟨q, Nat.lt_succ_self q⟩ = F.zero
            · exact hc0
            · exfalso; apply hv
              let invc : K := F.inv (cw ⟨q, Nat.lt_succ_self q⟩)
              have hinv : F.mul invc (cw ⟨q, Nat.lt_succ_self q⟩) = F.one := by
                rw [F.mul_comm]; exact F.mul_inv _ hc0
              change R.add (finSum R.zero R.add (fun j => R.smul (cu j) (u j)))
                (R.add (finSum R.zero R.add (fun l : Fin q =>
                  R.smul (cw ⟨l.1, Nat.lt_succ_of_lt l.2⟩)
                    (if hl : l.1 < q then w ⟨l.1, hl⟩ else v)))
                  (R.smul (cw ⟨q, Nat.lt_succ_self q⟩)
                    (if hq : q < q then w ⟨q, hq⟩ else v))) = R.zero at h
              have hnq : ¬ (q < q) := Nat.lt_irrefl q
              simp only [hnq, dite_false] at h
              rw [← R.add_assoc] at h
              have hsmul := congrArg (R.smul invc) h
              rw [gr_smul_zero, R.smul_add, R.smul_add, ← R.mul_smul, hinv, R.one_smul] at hsmul
              have hneg := gr_neg_eq R _ v hsmul
              refine ⟨fun j => F.neg (F.mul invc (cu j)),
                fun l => F.neg (F.mul invc (cw ⟨l.1, Nat.lt_succ_of_lt l.2⟩)), ?_⟩
              rw [hneg, gr_neg_add_distrib]
              congr 1
              · rw [finSum_hom R.zero R.add R.zero R.add (R.smul invc) (gr_smul_zero R invc) (R.smul_add invc),
                    finSum_gr_neg R]
                apply finSum_congr; intro j; rw [← R.mul_smul, gr_neg_smul]
              · rw [finSum_hom R.zero R.add R.zero R.add (R.smul invc) (gr_smul_zero R invc) (R.smul_add invc),
                    finSum_gr_neg R]
                apply finSum_congr; intro l; simp only [l.2, dite_true, ← R.mul_smul, gr_neg_smul]
          have hrest : R.add (finSum R.zero R.add (fun j => R.smul (cu j) (u j)))
              (finSum R.zero R.add (fun l : Fin q => R.smul (cw ⟨l.1, Nat.lt_succ_of_lt l.2⟩) (w l))) = R.zero := by
            change R.add (finSum R.zero R.add (fun j => R.smul (cu j) (u j)))
              (R.add (finSum R.zero R.add (fun l : Fin q =>
                R.smul (cw ⟨l.1, Nat.lt_succ_of_lt l.2⟩)
                  (if hl : l.1 < q then w ⟨l.1, hl⟩ else v)))
                (R.smul (cw ⟨q, Nat.lt_succ_self q⟩)
                  (if hq : q < q then w ⟨q, hq⟩ else v))) = R.zero at h
            rw [hlast0, gr_zero_smul, gr_add_zero] at h
            have hcongr : finSum R.zero R.add (fun l : Fin q => R.smul (cw ⟨l.1, Nat.lt_succ_of_lt l.2⟩) (w l)) =
                finSum R.zero R.add (fun l : Fin q => R.smul (cw ⟨l.1, Nat.lt_succ_of_lt l.2⟩)
                  (if hl : l.1 < q then w ⟨l.1, hl⟩ else v)) :=
              finSum_congr R.zero R.add _ _ (fun l => by simp [l.2])
            rw [hcongr]; exact h
          rcases hind cu (fun l => cw ⟨l.1, Nat.lt_succ_of_lt l.2⟩) hrest with ⟨hcu, hcw⟩
          refine ⟨hcu, fun l => ?_⟩
          by_cases hl : l.1 < q
          · exact hcw ⟨l.1, hl⟩
          · have heq : l = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext (show l.1 = q by omega)
            subst heq; exact hlast0
        · by_cases hi : i.1 < k
          · rcases hspan ⟨i.1, hi⟩ with ⟨cu, cw, hsi⟩
            refine ⟨cu, fun l => if hl : l.1 < q then cw ⟨l.1, hl⟩ else F.zero, ?_⟩
            rw [hsi]; congr 1
            change finSum R.zero R.add _ = R.add (finSum R.zero R.add (fun l : Fin q => _)) _
            have hnq : ¬ (q < q) := Nat.lt_irrefl q
            simp only [hnq, dite_false, gr_zero_smul, gr_add_zero]
            apply finSum_congr; intro l; simp [l.2]
          · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
            subst heq
            refine ⟨fun _ => F.zero, fun l => if l.1 < q then F.zero else F.one, ?_⟩
            have hz1 : finSum R.zero R.add (fun j : Fin p => R.smul F.zero (u j)) = R.zero :=
              finSum_gr_zero R _ (fun j => gr_zero_smul R (u j))
            rw [hz1, R.zero_add]
            change v = R.add (finSum R.zero R.add (fun l : Fin q => _)) _
            have hnq : ¬ (q < q) := Nat.lt_irrefl q
            simp only [hnq, ite_false, dite_false, R.one_smul]
            have hz2 : finSum R.zero R.add (fun l : Fin q =>
                R.smul (if l.1 < q then F.zero else F.one)
                  (if hl : l.1 < q then w ⟨l.1, hl⟩ else v)) = R.zero :=
              finSum_gr_zero R _ (fun l => by simp [l.2, gr_zero_smul])
            rw [hz2, R.zero_add]

private lemma subspace_isFinDim {K : Type} (F : KField K) :
    ∀ (d : Nat) (P : (Fin d → K) → Prop),
      P (fun _ => F.zero) →
      (∀ x y, P x → P y → P (fun i => F.add (x i) (y i))) →
      (∀ c x, P x → P (fun i => F.mul c (x i))) →
      ∃ (m : Nat) (e : Fin m → { x : Fin d → K // P x }),
        ∀ x : { x : Fin d → K // P x },
          ∃ c : Fin m → K,
            ∀ i : Fin d, x.1 i = finSum F.zero F.add (fun j => F.mul (c j) ((e j).1 i)) := by
  intro d
  induction d with
  | zero =>
      intro P _ _ _
      exact ⟨0, Fin.elim0, fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
      intro P h0 hadd hsmul
      let P0 : (Fin k → K) → Prop := fun y => P (fun i => if hi : i.1 < k then y ⟨i.1, hi⟩ else F.zero)
      have hP0_0 : P0 (fun _ => F.zero) := by
        have heq : (fun i : Fin (k + 1) => if hi : i.1 < k then F.zero else F.zero) = fun _ => F.zero :=
          funext (fun i => by split <;> rfl)
        dsimp only [P0]; rw [heq]; exact h0
      have hP0_add : ∀ x y, P0 x → P0 y → P0 (fun i => F.add (x i) (y i)) := by
        intro x y hx hy
        have h := hadd _ _ hx hy
        have heq : (fun i : Fin (k + 1) => F.add (if hi : i.1 < k then x ⟨i.1, hi⟩ else F.zero)
            (if hi : i.1 < k then y ⟨i.1, hi⟩ else F.zero)) =
            (fun i : Fin (k + 1) => if hi : i.1 < k then F.add (x ⟨i.1, hi⟩) (y ⟨i.1, hi⟩) else F.zero) :=
          funext (fun i => by split; rfl; exact F.zero_add F.zero)
        rw [heq] at h; exact h
      have hP0_smul : ∀ c x, P0 x → P0 (fun i => F.mul c (x i)) := by
        intro c x hx
        have h := hsmul c _ hx
        have heq : (fun i : Fin (k + 1) => F.mul c (if hi : i.1 < k then x ⟨i.1, hi⟩ else F.zero)) =
            (fun i : Fin (k + 1) => if hi : i.1 < k then F.mul c (x ⟨i.1, hi⟩) else F.zero) :=
          funext (fun i => by split; rfl; exact kf_mul_zero F c)
        rw [heq] at h; exact h
      rcases ih P0 hP0_0 hP0_add hP0_smul with ⟨m, e0, hspan0⟩
      let lift0 : { y : Fin k → K // P0 y } → { x : Fin (k + 1) → K // P x } :=
        fun y => ⟨fun i => if hi : i.1 < k then y.1 ⟨i.1, hi⟩ else F.zero, y.2⟩
      by_cases hex : ∃ v : { x : Fin (k + 1) → K // P x }, v.1 ⟨k, Nat.lt_succ_self k⟩ ≠ F.zero
      · rcases hex with ⟨v, hv⟩
        let invv : K := F.inv (v.1 ⟨k, Nat.lt_succ_self k⟩)
        have hinvv : F.mul invv (v.1 ⟨k, Nat.lt_succ_self k⟩) = F.one := by
          rw [F.mul_comm]; exact F.mul_inv _ hv
        refine ⟨m + 1, fun j => if hj : j.1 < m then lift0 (e0 ⟨j.1, hj⟩) else v, fun x => ?_⟩
        let sc : K := F.mul (x.1 ⟨k, Nat.lt_succ_self k⟩) invv
        let x' : Fin (k + 1) → K := fun i => F.add (x.1 i) (F.mul (F.neg sc) (v.1 i))
        have hx'P : P x' := hadd _ _ x.2 (hsmul (F.neg sc) _ v.2)
        have hx'_last : x' ⟨k, Nat.lt_succ_self k⟩ = F.zero := by
          dsimp only [x', sc]
          rw [kf_neg_mul, F.mul_assoc, hinvv, kf_mul_one, F.add_neg]
        let y : Fin k → K := fun i => x' ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        have hyP0 : P0 y := by
          have heq : (fun i : Fin (k + 1) => if hi : i.1 < k then y ⟨i.1, hi⟩ else F.zero) = x' := by
            funext i
            by_cases hi : i.1 < k
            · simp [hi, y]
            · have hk : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
              subst hk; simp [Nat.lt_irrefl, hx'_last]
          dsimp only [P0]; rw [heq]; exact hx'P
        rcases hspan0 ⟨y, hyP0⟩ with ⟨c, hc⟩
        refine ⟨fun j => if hj : j.1 < m then c ⟨j.1, hj⟩ else sc, fun i => ?_⟩
        change x.1 i = F.add (finSum F.zero F.add (fun j : Fin m =>
          F.mul (if hj : j.1 < m then c ⟨j.1, hj⟩ else sc)
                ((if hj : j.1 < m then lift0 (e0 ⟨j.1, hj⟩) else v).1 i)))
          (F.mul (if hm : m < m then c ⟨m, hm⟩ else sc)
                ((if hm : m < m then lift0 (e0 ⟨m, hm⟩) else v).1 i))
        have hnm : ¬ (m < m) := Nat.lt_irrefl m
        simp only [hnm, dite_false]
        have hsum_eq : finSum F.zero F.add (fun j : Fin m =>
            F.mul (if hj : j.1 < m then c ⟨j.1, hj⟩ else sc)
                  ((if hj : j.1 < m then lift0 (e0 ⟨j.1, hj⟩) else v).1 i)) = x' i := by
          by_cases hi : i.1 < k
          · have h1 : y ⟨i.1, hi⟩ = finSum F.zero F.add (fun j => F.mul (c j) ((e0 j).1 ⟨i.1, hi⟩)) := hc ⟨i.1, hi⟩
            symm; rw [show x' i = y ⟨i.1, hi⟩ from rfl, h1]
            apply finSum_congr; intro j; simp [j.2, lift0, hi]
          · have hk : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
            subst hk; rw [hx'_last]
            apply finSum_zero_ab F.zero F.add (F.zero_add F.zero)
            intro j; simp [j.2, lift0, Nat.lt_irrefl, kf_mul_zero]
        rw [hsum_eq]
        dsimp only [x']
        rw [F.add_assoc, kf_neg_mul, kf_neg_add, kf_add_zero]
      · refine ⟨m, fun j => lift0 (e0 j), fun x => ?_⟩
        have hx_last : x.1 ⟨k, Nat.lt_succ_self k⟩ = F.zero := by
          by_cases hz : x.1 ⟨k, Nat.lt_succ_self k⟩ = F.zero
          · exact hz
          · exact False.elim (hex ⟨x, hz⟩)
        let y : Fin k → K := fun i => x.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        have hyP0 : P0 y := by
          have heq : (fun i : Fin (k + 1) => if hi : i.1 < k then y ⟨i.1, hi⟩ else F.zero) = x.1 := by
            funext i
            by_cases hi : i.1 < k
            · simp [hi, y]
            · have hk : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
              subst hk; simp [Nat.lt_irrefl, hx_last]
          dsimp only [P0]; rw [heq]; exact x.2
        rcases hspan0 ⟨y, hyP0⟩ with ⟨c, hc⟩
        refine ⟨c, fun i => ?_⟩
        by_cases hi : i.1 < k
        · have h1 : y ⟨i.1, hi⟩ = finSum F.zero F.add (fun j => F.mul (c j) ((e0 j).1 ⟨i.1, hi⟩)) := hc ⟨i.1, hi⟩
          rw [show x.1 i = y ⟨i.1, hi⟩ from rfl, h1]
          apply finSum_congr; intro j; simp [lift0, hi]
        · have hk : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
          subst hk; rw [hx_last]
          symm
          apply finSum_zero_ab F.zero F.add (F.zero_add F.zero)
          intro j; simp [lift0, Nat.lt_irrefl, kf_mul_zero]

private lemma locallyFinite_fin_span {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (hLF : IsLocallyFinite R) (r : Nat) (v : Fin r → M) :
    ∃ (d : Nat) (b : Fin d → M) (mat : G.car → Fin d → Fin d → K) (cv : Fin r → Fin d → K),
      (∀ c : Fin d → K, finSum R.zero R.add (fun j => R.smul (c j) (b j)) = R.zero → ∀ j, c j = F.zero) ∧
      (∀ i : Fin r, v i = finSum R.zero R.add (fun j => R.smul (cv i j) (b j))) ∧
      (∀ g j, R.act g (b j) = finSum R.zero R.add (fun l => R.smul (mat g j l) (b l))) := by
  have hraw : ∀ (k : Nat) (u : Fin k → M),
      ∃ (d : Nat) (e : Fin d → M),
        (∀ i : Fin k, ∃ c : Fin d → K, u i = finSum R.zero R.add (fun j => R.smul (c j) (e j))) ∧
        (∀ g j, ∃ c : Fin d → K, R.act g (e j) = finSum R.zero R.add (fun l => R.smul (c l) (e l))) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun _ j => Fin.elim0 j⟩
    | succ k' ih =>
        intro u
        rcases ih (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with ⟨d₁, e₁, hs₁, hi₁⟩
        rcases hLF (u ⟨k', Nat.lt_succ_self k'⟩) with ⟨d₂, e₂, ⟨c₂, hs₂⟩, hi₂⟩
        let e : Fin (d₁ + d₂) → M := fun j => if hj : j.1 < d₁ then e₁ ⟨j.1, hj⟩ else e₂ ⟨j.1 - d₁, by omega⟩
        refine ⟨d₁ + d₂, e, fun i => ?_, fun g j => ?_⟩
        · by_cases hi : i.1 < k'
          · rcases hs₁ ⟨i.1, hi⟩ with ⟨c, hc⟩
            refine ⟨fun l => if hl : l.1 < d₁ then c ⟨l.1, hl⟩ else F.zero, ?_⟩
            rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hc]
            have hz : finSum R.zero R.add (fun l : Fin d₂ =>
                R.smul (if hl : d₁ + l.1 < d₁ then c ⟨d₁ + l.1, hl⟩ else F.zero)
                  (e ⟨d₁ + l.1, Nat.add_lt_add_left l.2 d₁⟩)) = R.zero :=
              finSum_gr_zero R _ (fun l => by
                have hnot : ¬ (d₁ + l.1 < d₁) := by omega
                simp [hnot, gr_zero_smul])
            rw [hz, gr_add_zero]
            apply finSum_congr; intro l; dsimp only [e]; simp [l.2]
          · have heq : i = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext (show i.1 = k' by omega)
            subst heq
            refine ⟨fun l => if hl : l.1 < d₁ then F.zero else c₂ ⟨l.1 - d₁, by omega⟩, ?_⟩
            rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hs₂]
            have hz : finSum R.zero R.add (fun l : Fin d₁ =>
                R.smul (if hl : l.1 < d₁ then F.zero else c₂ ⟨l.1 - d₁, by omega⟩)
                  (e ⟨l.1, Nat.lt_of_lt_of_le l.2 (Nat.le_add_right d₁ d₂)⟩)) = R.zero :=
              finSum_gr_zero R _ (fun l => by simp [l.2, gr_zero_smul])
            rw [hz, R.zero_add]
            apply finSum_congr; intro l
            have hnot : ¬ (d₁ + l.1 < d₁) := by omega
            have hsub : d₁ + l.1 - d₁ = l.1 := Nat.add_sub_cancel_left d₁ l.1
            dsimp only [e]
            simp only [hnot, dite_false]
            congr 1
            · congr 1; exact Fin.ext hsub.symm
            · congr 1; exact Fin.ext hsub.symm
        · dsimp only [e]
          split
          · next hj =>
              rcases hi₁ g ⟨j.1, hj⟩ with ⟨c, hc⟩
              refine ⟨fun l => if hl : l.1 < d₁ then c ⟨l.1, hl⟩ else F.zero, ?_⟩
              rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hc]
              have hz : finSum R.zero R.add (fun l : Fin d₂ =>
                  R.smul (if hl : d₁ + l.1 < d₁ then c ⟨d₁ + l.1, hl⟩ else F.zero)
                    (e ⟨d₁ + l.1, Nat.add_lt_add_left l.2 d₁⟩)) = R.zero :=
                finSum_gr_zero R _ (fun l => by
                have hnot : ¬ (d₁ + l.1 < d₁) := by omega
                simp [hnot, gr_zero_smul])
              rw [hz, gr_add_zero]
              apply finSum_congr; intro l; simp [l.2]
          · next hj =>
              rcases hi₂ g ⟨j.1 - d₁, by omega⟩ with ⟨c, hc⟩
              refine ⟨fun l => if hl : l.1 < d₁ then F.zero else c ⟨l.1 - d₁, by omega⟩, ?_⟩
              rw [finSum_append_ab R.zero R.add R.add_assoc (gr_add_zero R), hc]
              have hz : finSum R.zero R.add (fun l : Fin d₁ =>
                  R.smul (if hl : l.1 < d₁ then F.zero else c ⟨l.1 - d₁, by omega⟩)
                    (e ⟨l.1, Nat.lt_of_lt_of_le l.2 (Nat.le_add_right d₁ d₂)⟩)) = R.zero :=
                finSum_gr_zero R _ (fun l => by simp [l.2, gr_zero_smul])
              rw [hz, R.zero_add]
              apply finSum_congr; intro l
              have hnot : ¬ (d₁ + l.1 < d₁) := by omega
              have hsub : d₁ + l.1 - d₁ = l.1 := Nat.add_sub_cancel_left d₁ l.1
              simp only [hnot, dite_false]
              congr 1
              · congr 1; exact Fin.ext hsub.symm
              · congr 1; exact Fin.ext hsub.symm
  rcases hraw r v with ⟨d0, e, hsp, hinv⟩
  rcases finSum_prune_span R d0 e with ⟨d, b, hind, hspan, hsub⟩
  have hlin : ∀ (c : Fin d0 → K),
      ∃ c' : Fin d → K, finSum R.zero R.add (fun i => R.smul (c i) (e i)) =
        finSum R.zero R.add (fun j => R.smul (c' j) (b j)) := by
    intro c
    let ci : Fin d0 → Fin d → K := fun i => Classical.choose (hspan i)
    have hci : ∀ i : Fin d0, e i = finSum R.zero R.add (fun j => R.smul (ci i j) (b j)) :=
      fun i => Classical.choose_spec (hspan i)
    refine ⟨fun j => finSum F.zero F.add (fun i => F.mul (c i) (ci i j)), ?_⟩
    have h1 : finSum R.zero R.add (fun i => R.smul (c i) (e i)) =
        finSum R.zero R.add (fun i => finSum R.zero R.add (fun j => R.smul (F.mul (c i) (ci i j)) (b j))) := by
      apply finSum_congr; intro i
      rw [hci i, finSum_hom R.zero R.add R.zero R.add (R.smul (c i)) (gr_smul_zero R (c i)) (R.smul_add (c i))]
      apply finSum_congr; intro j; rw [R.mul_smul]
    rw [h1, finSum_gr_swap R]
    apply finSum_congr; intro j; symm
    exact finSum_hom F.zero F.add R.zero R.add (fun s => R.smul s (b j))
      (gr_zero_smul R (b j)) (fun s t => R.add_smul s t (b j)) _
  have hcv_ex : ∀ i : Fin r, ∃ c' : Fin d → K, v i = finSum R.zero R.add (fun j => R.smul (c' j) (b j)) := by
    intro i; rcases hsp i with ⟨c, hc⟩; rw [hc]; exact hlin c
  have hact_ex : ∀ (g : G.car) (j : Fin d),
      ∃ c' : Fin d → K, R.act g (b j) = finSum R.zero R.add (fun l => R.smul (c' l) (b l)) := by
    intro g j; rcases hsub j with ⟨i, hi⟩; rw [hi]; rcases hinv g i with ⟨c, hc⟩; rw [hc]; exact hlin c
  exact ⟨d, b, fun g j => Classical.choose (hact_ex g j), fun i => Classical.choose (hcv_ex i),
    hind, fun i => Classical.choose_spec (hcv_ex i), fun g j => Classical.choose_spec (hact_ex g j)⟩

private def subspaceEmbed {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {d : Nat} (b : Fin d → M) (x : Fin d → K) : M :=
  finSum R.zero R.add (fun j => R.smul (x j) (b j))

private lemma subspaceEmbed_inj {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {d : Nat} (b : Fin d → M)
    (hind : ∀ c : Fin d → K, finSum R.zero R.add (fun j => R.smul (c j) (b j)) = R.zero → ∀ j, c j = F.zero)
    {x y : Fin d → K} (h : subspaceEmbed R b x = subspaceEmbed R b y) : x = y := by
  have hdiff : finSum R.zero R.add (fun j => R.smul (F.add (x j) (F.neg (y j))) (b j)) = R.zero := by
    have h1 : finSum R.zero R.add (fun j => R.smul (F.add (x j) (F.neg (y j))) (b j)) =
        R.add (subspaceEmbed R b x) (R.neg (subspaceEmbed R b y)) := by
      dsimp only [subspaceEmbed]
      rw [finSum_gr_neg R, ← finSum_gr_add R]
      apply finSum_congr; intro j; rw [R.add_smul, gr_neg_smul]
    rw [h1, h, R.add_neg]
  funext j
  have hj := hind (fun i => F.add (x i) (F.neg (y i))) hdiff j
  have h2 := congrArg (fun z => F.add z (y j)) hj
  rw [F.add_assoc, kf_neg_add, kf_add_zero, F.zero_add] at h2
  exact h2

private def SubspaceGRep {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {d : Nat} (b : Fin d → M) (mat : G.car → Fin d → Fin d → K)
    (hind : ∀ c : Fin d → K, finSum R.zero R.add (fun j => R.smul (c j) (b j)) = R.zero → ∀ j, c j = F.zero)
    (hmat : ∀ g j, R.act g (b j) = finSum R.zero R.add (fun l => R.smul (mat g j l) (b l))) :
    GRep F G (Fin d → K) :=
  let actFn : G.car → (Fin d → K) → (Fin d → K) :=
    fun g x l => finSum F.zero F.add (fun j => F.mul (x j) (mat g j l))
  have heq_act : ∀ g x, subspaceEmbed R b (actFn g x) = R.act g (subspaceEmbed R b x) := by
    intro g x
    dsimp only [subspaceEmbed, actFn]
    rw [finSum_hom R.zero R.add R.zero R.add (R.act g) (gr_act_zero R g) (R.act_add g)]
    have h1 : finSum R.zero R.add (fun j => R.act g (R.smul (x j) (b j))) =
        finSum R.zero R.add (fun j => finSum R.zero R.add (fun l => R.smul (F.mul (x j) (mat g j l)) (b l))) := by
      apply finSum_congr; intro j
      rw [R.act_smul, hmat g j, finSum_hom R.zero R.add R.zero R.add (R.smul (x j)) (gr_smul_zero R (x j)) (R.smul_add (x j))]
      apply finSum_congr; intro l; rw [R.mul_smul]
    rw [h1, finSum_gr_swap R]
    apply finSum_congr; intro l
    exact finSum_hom F.zero F.add R.zero R.add (fun s => R.smul s (b l))
      (gr_zero_smul R (b l)) (fun s t => R.add_smul s t (b l)) _
  have heq_add : ∀ x y, subspaceEmbed R b (fun i => F.add (x i) (y i)) =
      R.add (subspaceEmbed R b x) (subspaceEmbed R b y) := by
    intro x y; dsimp only [subspaceEmbed]; rw [← finSum_gr_add R]
    apply finSum_congr; intro j; exact R.add_smul _ _ _
  have heq_smul : ∀ c x, subspaceEmbed R b (fun i => F.mul c (x i)) = R.smul c (subspaceEmbed R b x) := by
    intro c x; dsimp only [subspaceEmbed]
    rw [finSum_hom R.zero R.add R.zero R.add (R.smul c) (gr_smul_zero R c) (R.smul_add c)]
    apply finSum_congr; intro j; exact R.mul_smul _ _ _
  { zero := fun _ => F.zero
    add := fun x y i => F.add (x i) (y i)
    neg := fun x i => F.neg (x i)
    smul := fun c x i => F.mul c (x i)
    act := actFn
    add_assoc := fun _ _ _ => funext (fun _ => F.add_assoc _ _ _)
    zero_add := fun _ => funext (fun _ => F.zero_add _)
    add_comm := fun _ _ => funext (fun _ => F.add_comm _ _)
    add_neg := fun _ => funext (fun _ => F.add_neg _)
    smul_add := fun _ _ _ => funext (fun _ => F.left_distrib _ _ _)
    add_smul := fun _ _ _ => funext (fun _ => kf_right_distrib F _ _ _)
    mul_smul := fun _ _ _ => funext (fun _ => F.mul_assoc _ _ _)
    one_smul := fun _ => funext (fun _ => F.one_mul _)
    act_one := fun x => subspaceEmbed_inj R b hind (by rw [heq_act, R.act_one])
    act_mul := fun g₁ g₂ x => subspaceEmbed_inj R b hind (by rw [heq_act, heq_act, heq_act, R.act_mul])
    act_add := fun g x y => subspaceEmbed_inj R b hind (by rw [heq_act, heq_add, heq_add, heq_act, heq_act, R.act_add])
    act_smul := fun g c x => subspaceEmbed_inj R b hind (by rw [heq_act, heq_smul, heq_smul, heq_act, R.act_smul]) }

private lemma subspaceEmbed_equiv {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {d : Nat} (b : Fin d → M) (mat : G.car → Fin d → Fin d → K)
    (hind : ∀ c : Fin d → K, finSum R.zero R.add (fun j => R.smul (c j) (b j)) = R.zero → ∀ j, c j = F.zero)
    (hmat : ∀ g j, R.act g (b j) = finSum R.zero R.add (fun l => R.smul (mat g j l) (b l)))
    (g : G.car) (x : Fin d → K) :
    subspaceEmbed R b ((SubspaceGRep R b mat hind hmat).act g x) = R.act g (subspaceEmbed R b x) := by
  dsimp only [subspaceEmbed, SubspaceGRep]
  rw [finSum_hom R.zero R.add R.zero R.add (R.act g) (gr_act_zero R g) (R.act_add g)]
  have h1 : finSum R.zero R.add (fun j => R.act g (R.smul (x j) (b j))) =
      finSum R.zero R.add (fun j => finSum R.zero R.add (fun l => R.smul (F.mul (x j) (mat g j l)) (b l))) := by
    apply finSum_congr; intro j
    rw [R.act_smul, hmat g j, finSum_hom R.zero R.add R.zero R.add (R.smul (x j)) (gr_smul_zero R (x j)) (R.smul_add (x j))]
    apply finSum_congr; intro l; rw [R.mul_smul]
  rw [h1, finSum_gr_swap R]
  apply finSum_congr; intro l
  exact finSum_hom F.zero F.add R.zero R.add (fun s => R.smul s (b l))
    (gr_zero_smul R (b l)) (fun s t => R.add_smul s t (b l)) _

private def linEval {K : Type} {F : KField K} {G : Grp} {N : Type}
    (R : GRep F G N) {v_dim : Nat} (T : Fin v_dim → N) (v : Fin v_dim → K) : N :=
  finSum R.zero R.add (fun k => R.smul (v k) (T k))

private lemma linEval_stdBasis {K : Type} {F : KField K} {G : Grp} {N : Type}
    (R : GRep F G N) {v_dim : Nat} (T : Fin v_dim → N) (i : Fin v_dim) :
    linEval R T (stdBasis F v_dim i) = T i := by
  dsimp only [linEval, stdBasis]
  rw [finSum_single_ab R.zero R.add R.zero_add (gr_add_zero R) i _
    (fun j hj => by simp [hj, gr_zero_smul])]
  simp [R.one_smul]

private lemma linEval_add_vec {K : Type} {F : KField K} {G : Grp} {N : Type}
    (R : GRep F G N) {v_dim : Nat} (T : Fin v_dim → N) (v₁ v₂ : Fin v_dim → K) :
    linEval R T (fun k => F.add (v₁ k) (v₂ k)) = R.add (linEval R T v₁) (linEval R T v₂) := by
  dsimp only [linEval]; rw [← finSum_gr_add R]
  apply finSum_congr; intro k; exact R.add_smul _ _ _

private lemma linEval_smul_vec {K : Type} {F : KField K} {G : Grp} {N : Type}
    (R : GRep F G N) {v_dim : Nat} (T : Fin v_dim → N) (c : K) (v : Fin v_dim → K) :
    linEval R T (fun k => F.mul c (v k)) = R.smul c (linEval R T v) := by
  dsimp only [linEval]
  rw [finSum_hom R.zero R.add R.zero R.add (R.smul c) (gr_smul_zero R c) (R.smul_add c)]
  apply finSum_congr; intro k; exact R.mul_smul _ _ _

private lemma vec_expand_stdBasis {K : Type} {F : KField K} {G : Grp}
    {d : Nat} (R : GRep F G (Fin d → K))
    (h0 : R.zero = fun _ => F.zero)
    (hadd : ∀ x y, R.add x y = fun i => F.add (x i) (y i))
    (hsmul : ∀ c x, R.smul c x = fun i => F.mul c (x i))
    (v : Fin d → K) :
    v = finSum R.zero R.add (fun j => R.smul (v j) (stdBasis F d j)) := by
  funext i
  rw [finSum_hom R.zero R.add F.zero F.add (fun f => f i) (congrFun h0 i) (fun a b => congrFun (hadd a b) i)]
  rw [finSum_single_ab F.zero F.add F.zero_add (kf_add_zero F) i _ (fun j hj => by
    rw [hsmul]; dsimp only [stdBasis]
    have hne : i ≠ j := fun h => hj h.symm
    simp [hne, kf_mul_zero])]
  rw [hsmul]; dsimp only [stdBasis]; simp [kf_mul_one]

private def HomRep {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat} {N : Type}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (RB : GRep F Q N) : GRep F Q (Fin v_dim → N) :=
  let actH : Q.car → (Fin v_dim → N) → (Fin v_dim → N) :=
    fun q T k => RB.act q (linEval RB T (RV.act (Q.inv q) (stdBasis F v_dim k)))
  have heval_act : ∀ q T v,
      linEval RB (actH q T) v = RB.act q (linEval RB T (RV.act (Q.inv q) v)) := by
    intro q T v
    have hv := vec_expand_stdBasis RV hV0 hVadd hVsmul v
    have hact_v : RV.act (Q.inv q) v =
        finSum RV.zero RV.add (fun j => RV.act (Q.inv q) (RV.smul (v j) (stdBasis F v_dim j))) := by
      rw [← finSum_hom RV.zero RV.add RV.zero RV.add (RV.act (Q.inv q)) (gr_act_zero RV _) (RV.act_add _), ← hv]
    rw [hact_v]
    have h1 : linEval RB T (finSum RV.zero RV.add (fun j => RV.act (Q.inv q) (RV.smul (v j) (stdBasis F v_dim j)))) =
        finSum RB.zero RB.add (fun j => RB.smul (v j) (linEval RB T (RV.act (Q.inv q) (stdBasis F v_dim j)))) := by
      rw [finSum_hom RV.zero RV.add RB.zero RB.add (linEval RB T)
        (by rw [hV0]; exact finSum_gr_zero RB _ (fun k => gr_zero_smul RB _))
        (fun a b => by rw [hVadd]; exact linEval_add_vec RB T a b)]
      apply finSum_congr; intro j
      rw [RV.act_smul, hVsmul, linEval_smul_vec]
    rw [h1, finSum_hom RB.zero RB.add RB.zero RB.add (RB.act q) (gr_act_zero RB q) (RB.act_add q)]
    apply finSum_congr; intro j
    exact (RB.act_smul q _ _).symm
  { zero := fun _ => RB.zero
    add := fun T₁ T₂ k => RB.add (T₁ k) (T₂ k)
    neg := fun T k => RB.neg (T k)
    smul := fun c T k => RB.smul c (T k)
    act := actH
    add_assoc := fun _ _ _ => funext (fun _ => RB.add_assoc _ _ _)
    zero_add := fun _ => funext (fun _ => RB.zero_add _)
    add_comm := fun _ _ => funext (fun _ => RB.add_comm _ _)
    add_neg := fun _ => funext (fun _ => RB.add_neg _)
    smul_add := fun _ _ _ => funext (fun _ => RB.smul_add _ _ _)
    add_smul := fun _ _ _ => funext (fun _ => RB.add_smul _ _ _)
    mul_smul := fun _ _ _ => funext (fun _ => RB.mul_smul _ _ _)
    one_smul := fun _ => funext (fun _ => RB.one_smul _)
    act_one := fun T => funext (fun k => by
      dsimp only [actH]; rw [grp_inv_one Q, RV.act_one, linEval_stdBasis, RB.act_one])
    act_mul := fun q₁ q₂ T => funext (fun k => by
      dsimp only [actH]
      rw [grp_inv_mul_rev Q, RV.act_mul, RB.act_mul]
      have h2 := heval_act q₂ T (RV.act (Q.inv q₁) (stdBasis F v_dim k))
      rw [← h2])
    act_add := fun q T₁ T₂ => funext (fun k => by
      dsimp only [actH, linEval]
      rw [← RB.act_add]
      congr 1; rw [← finSum_gr_add RB]
      apply finSum_congr; intro j; exact RB.smul_add _ _ _)
    act_smul := fun q c T => funext (fun k => by
      dsimp only [actH, linEval]
      rw [← RB.act_smul]
      congr 1
      rw [finSum_hom RB.zero RB.add RB.zero RB.add (RB.smul c) (gr_smul_zero RB c) (RB.smul_add c)]
      apply finSum_congr; intro j; rw [← RB.mul_smul, ← RB.mul_smul, F.mul_comm]) }

private lemma homRep_eval_act {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat} {N : Type}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (RB : GRep F Q N) (q : Q.car) (T : Fin v_dim → N) (v : Fin v_dim → K) :
    linEval RB ((HomRep RV hV0 hVadd hVsmul RB).act q T) v =
      RB.act q (linEval RB T (RV.act (Q.inv q) v)) := by
  have hv := vec_expand_stdBasis RV hV0 hVadd hVsmul v
  have hact_v : RV.act (Q.inv q) v =
      finSum RV.zero RV.add (fun j => RV.act (Q.inv q) (RV.smul (v j) (stdBasis F v_dim j))) := by
    rw [← finSum_hom RV.zero RV.add RV.zero RV.add (RV.act (Q.inv q)) (gr_act_zero RV _) (RV.act_add _), ← hv]
  rw [hact_v]
  have h1 : linEval RB T (finSum RV.zero RV.add (fun j => RV.act (Q.inv q) (RV.smul (v j) (stdBasis F v_dim j)))) =
      finSum RB.zero RB.add (fun j => RB.smul (v j) (linEval RB T (RV.act (Q.inv q) (stdBasis F v_dim j)))) := by
    rw [finSum_hom RV.zero RV.add RB.zero RB.add (linEval RB T)
      (by rw [hV0]; exact finSum_gr_zero RB _ (fun k => gr_zero_smul RB _))
      (fun a b => by rw [hVadd]; exact linEval_add_vec RB T a b)]
    apply finSum_congr; intro j
    rw [RV.act_smul, hVsmul, linEval_smul_vec]
  rw [h1, finSum_hom RB.zero RB.add RB.zero RB.add (RB.act q) (gr_act_zero RB q) (RB.act_add q)]
  apply finSum_congr; intro j
  exact (RB.act_smul q _ _).symm

private lemma isRepFun_vec_act {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (k j : Fin v_dim) :
    IsRepFun F Q (fun q => RV.act q (stdBasis F v_dim k) j) := by
  refine ⟨v_dim, fun l x => RV.act x (stdBasis F v_dim l) j,
    fun g l => RV.act g (stdBasis F v_dim k) l, fun g x => ?_⟩
  dsimp only
  rw [RV.act_mul]
  have hv := vec_expand_stdBasis RV hV0 hVadd hVsmul (RV.act g (stdBasis F v_dim k))
  have h1 : RV.act x (RV.act g (stdBasis F v_dim k)) =
      finSum RV.zero RV.add (fun l => RV.smul (RV.act g (stdBasis F v_dim k) l) (RV.act x (stdBasis F v_dim l))) := by
    calc RV.act x (RV.act g (stdBasis F v_dim k))
        = RV.act x (finSum RV.zero RV.add (fun l => RV.smul (RV.act g (stdBasis F v_dim k) l) (stdBasis F v_dim l))) :=
            congrArg (RV.act x) hv
      _ = finSum RV.zero RV.add (fun l => RV.act x (RV.smul (RV.act g (stdBasis F v_dim k) l) (stdBasis F v_dim l))) :=
            finSum_hom RV.zero RV.add RV.zero RV.add (RV.act x) (gr_act_zero RV x) (RV.act_add x) _
      _ = finSum RV.zero RV.add (fun l => RV.smul (RV.act g (stdBasis F v_dim k) l) (RV.act x (stdBasis F v_dim l))) :=
            finSum_congr RV.zero RV.add _ _ (fun l => RV.act_smul x _ _)
  rw [h1, finSum_hom RV.zero RV.add F.zero F.add (fun f => f j) (congrFun hV0 j) (fun a b => congrFun (hVadd a b) j)]
  apply finSum_congr; intro l; rw [hVsmul]

private lemma isRepFun_vec_act_inv {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (k j : Fin v_dim) :
    IsRepFun F Q (fun q => RV.act (Q.inv q) (stdBasis F v_dim k) j) := by
  refine ⟨v_dim, fun l x => RV.act (Q.inv x) (stdBasis F v_dim k) l,
    fun g l => RV.act (Q.inv g) (stdBasis F v_dim l) j, fun g x => ?_⟩
  dsimp only
  rw [grp_inv_mul_rev Q, RV.act_mul]
  have hv := vec_expand_stdBasis RV hV0 hVadd hVsmul (RV.act (Q.inv x) (stdBasis F v_dim k))
  have h1 : RV.act (Q.inv g) (RV.act (Q.inv x) (stdBasis F v_dim k)) =
      finSum RV.zero RV.add (fun l => RV.smul (RV.act (Q.inv x) (stdBasis F v_dim k) l) (RV.act (Q.inv g) (stdBasis F v_dim l))) := by
    calc RV.act (Q.inv g) (RV.act (Q.inv x) (stdBasis F v_dim k))
        = RV.act (Q.inv g) (finSum RV.zero RV.add (fun l => RV.smul (RV.act (Q.inv x) (stdBasis F v_dim k) l) (stdBasis F v_dim l))) :=
            congrArg (RV.act (Q.inv g)) hv
      _ = finSum RV.zero RV.add (fun l => RV.act (Q.inv g) (RV.smul (RV.act (Q.inv x) (stdBasis F v_dim k) l) (stdBasis F v_dim l))) :=
            finSum_hom RV.zero RV.add RV.zero RV.add (RV.act (Q.inv g)) (gr_act_zero RV _) (RV.act_add _) _
      _ = finSum RV.zero RV.add (fun l => RV.smul (RV.act (Q.inv x) (stdBasis F v_dim k) l) (RV.act (Q.inv g) (stdBasis F v_dim l))) :=
            finSum_congr RV.zero RV.add _ _ (fun l => RV.act_smul (Q.inv g) _ _)
  rw [h1, finSum_hom RV.zero RV.add F.zero F.add (fun f => f j) (congrFun hV0 j) (fun a b => congrFun (hVadd a b) j)]
  apply finSum_congr; intro l; rw [hVsmul, F.mul_comm]

private def thetaIG {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat} {L : Type}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (RL : GRep F Q L)
    (Ψ : Fin v_dim → IG RL) : IG (HomRep RV hV0 hVadd hVsmul RL) :=
  let HR := HomRep RV hV0 hVadd hVsmul RL
  let fn : Q.car → Fin v_dim → L := fun q k =>
    linEval RL (fun j => (Ψ j).1 q) (RV.act (Q.inv q) (stdBasis F v_dim k))
  ⟨fn, by
    have hmem : ∀ (j : Fin v_dim) (k : Fin v_dim),
        ∃ (m : Nat) (v : Fin m → Fin v_dim → L) (h : Fin m → Q.car → K),
          (∀ a, IsRepFun F Q (h a)) ∧
          ∀ q, (fun k' => if k' = k then RL.smul (RV.act (Q.inv q) (stdBasis F v_dim k) j) ((Ψ j).1 q) else RL.zero) =
            finSum HR.zero HR.add (fun a => HR.smul (h a q) (v a)) := by
      intro j k
      rcases (Ψ j).2 with ⟨m, v, h, hr, hΨ⟩
      refine ⟨m, fun a k' => if k' = k then v a else RL.zero,
        fun a q => F.mul (RV.act (Q.inv q) (stdBasis F v_dim k) j) (h a q),
        fun a => isRepFun_mul F Q (isRepFun_vec_act_inv RV hV0 hVadd hVsmul k j) (hr a),
        fun q => funext (fun k' => ?_)⟩
      rw [finSum_hom HR.zero HR.add RL.zero RL.add (fun f => f k') rfl (fun _ _ => rfl)]
      by_cases hk : k' = k
      · subst hk; simp only [ite_true, hΨ q]
        rw [finSum_hom RL.zero RL.add RL.zero RL.add (RL.smul _) (gr_smul_zero RL _) (RL.smul_add _)]
        apply finSum_congr; intro a
        change RL.smul (RV.act (Q.inv q) (stdBasis F v_dim k') j) (RL.smul (h a q) (v a)) =
          RL.smul (F.mul (RV.act (Q.inv q) (stdBasis F v_dim k') j) (h a q)) (if k' = k' then v a else RL.zero)
        simp only [ite_true]; exact (RL.mul_smul _ _ _).symm
      · simp only [hk, ite_false]
        symm; exact finSum_gr_zero RL _ (fun a => by
          change RL.smul _ (if k' = k then v a else RL.zero) = RL.zero
          simp [hk, gr_smul_zero])
    have hsum_ig : ∀ (n : Nat) (f : Fin n → Q.car → Fin v_dim → L),
        (∀ i, ∃ (m : Nat) (v : Fin m → Fin v_dim → L) (h : Fin m → Q.car → K),
          (∀ a, IsRepFun F Q (h a)) ∧ ∀ q, f i q = finSum HR.zero HR.add (fun a => HR.smul (h a q) (v a))) →
        ∃ (m : Nat) (v : Fin m → Fin v_dim → L) (h : Fin m → Q.car → K),
          (∀ a, IsRepFun F Q (h a)) ∧
          ∀ q, finSum HR.zero HR.add (fun i => f i q) = finSum HR.zero HR.add (fun a => HR.smul (h a q) (v a)) := by
      intro n
      induction n with
      | zero => intro _ _; exact ⟨0, Fin.elim0, Fin.elim0, fun a => Fin.elim0 a, fun _ => rfl⟩
      | succ k ih =>
          intro f hf
          rcases ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hf _) with ⟨m₁, v₁, h₁, hr₁, hs₁⟩
          rcases hf ⟨k, Nat.lt_succ_self k⟩ with ⟨m₂, v₂, h₂, hr₂, hs₂⟩
          let a1 : IG HR := ⟨fun q => finSum HR.zero HR.add (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ q), m₁, v₁, h₁, hr₁, hs₁⟩
          let a2 : IG HR := ⟨f ⟨k, Nat.lt_succ_self k⟩, m₂, v₂, h₂, hr₂, hs₂⟩
          exact ((IGRep HR).add a1 a2).2
    have hfn_eq : ∀ q, fn q = finSum HR.zero HR.add (fun k => finSum HR.zero HR.add (fun j =>
        (fun k' => if k' = k then RL.smul (RV.act (Q.inv q) (stdBasis F v_dim k) j) ((Ψ j).1 q) else RL.zero))) := by
      intro q; funext k'
      rw [finSum_hom HR.zero HR.add RL.zero RL.add (fun f => f k') rfl (fun _ _ => rfl)]
      rw [finSum_single_ab RL.zero RL.add RL.zero_add (gr_add_zero RL) k' _ (fun k hk => by
        rw [finSum_hom HR.zero HR.add RL.zero RL.add (fun f => f k') rfl (fun _ _ => rfl)]
        exact finSum_gr_zero RL _ (fun j => by have hne : k' ≠ k := fun h => hk h.symm; simp [hne]))]
      rw [finSum_hom HR.zero HR.add RL.zero RL.add (fun f => f k') rfl (fun _ _ => rfl)]
      apply finSum_congr; intro j; simp
    rcases hsum_ig v_dim (fun k q => finSum HR.zero HR.add (fun j =>
        (fun k' => if k' = k then RL.smul (RV.act (Q.inv q) (stdBasis F v_dim k) j) ((Ψ j).1 q) else RL.zero)))
      (fun k => hsum_ig v_dim _ (fun j => hmem j k)) with ⟨m, v, h, hr, hs⟩
    exact ⟨m, v, h, hr, fun q => (hfn_eq q).trans (hs q)⟩⟩

private def thetaIGInv {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat} {L : Type}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (RL : GRep F Q L)
    (Φ : IG (HomRep RV hV0 hVadd hVsmul RL)) (k : Fin v_dim) : IG RL :=
  ⟨fun q => linEval RL (Φ.1 q) (RV.act q (stdBasis F v_dim k)), by
    rcases Φ.2 with ⟨m, v, h, hr, hΦ⟩
    refine ⟨v_dim * m,
      fun idx => v (finMod idx) (finDiv idx),
      fun idx q => F.mul (RV.act q (stdBasis F v_dim k) (finDiv idx)) (h (finMod idx) q),
      fun idx => isRepFun_mul F Q (isRepFun_vec_act RV hV0 hVadd hVsmul k (finDiv idx)) (hr (finMod idx)),
      fun q => ?_⟩
    dsimp only [linEval]
    symm
    rw [← finSum_prod_reindex RL.zero RL.add RL.add_assoc (gr_add_zero RL)
      (fun j a => RL.smul (F.mul (RV.act q (stdBasis F v_dim k) j) (h a q)) (v a j))]
    apply finSum_congr; intro j
    rw [hΦ q, finSum_hom (HomRep RV hV0 hVadd hVsmul RL).zero (HomRep RV hV0 hVadd hVsmul RL).add
      RL.zero RL.add (fun f => f j) rfl (fun _ _ => rfl),
      finSum_hom RL.zero RL.add RL.zero RL.add (RL.smul _) (gr_smul_zero RL _) (RL.smul_add _)]
    apply finSum_congr; intro a
    exact RL.mul_smul _ _ _⟩

private lemma thetaIGInv_left_inv {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat} {L : Type}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (RL : GRep F Q L) (Ψ : Fin v_dim → IG RL) (k : Fin v_dim) :
    thetaIGInv RV hV0 hVadd hVsmul RL (thetaIG RV hV0 hVadd hVsmul RL Ψ) k = Ψ k := by
  apply igExt; intro q
  change linEval RL (fun j => linEval RL (fun l => (Ψ l).1 q) (RV.act (Q.inv q) (stdBasis F v_dim j)))
    (RV.act q (stdBasis F v_dim k)) = (Ψ k).1 q
  have h1 : linEval RL (fun j => linEval RL (fun l => (Ψ l).1 q) (RV.act (Q.inv q) (stdBasis F v_dim j)))
      (RV.act q (stdBasis F v_dim k)) =
      linEval RL (fun l => (Ψ l).1 q) (RV.act (Q.inv q) (RV.act q (stdBasis F v_dim k))) := by
    have hv := vec_expand_stdBasis RV hV0 hVadd hVsmul (RV.act q (stdBasis F v_dim k))
    have hact_v : RV.act (Q.inv q) (RV.act q (stdBasis F v_dim k)) =
        finSum RV.zero RV.add (fun j => RV.smul (RV.act q (stdBasis F v_dim k) j) (RV.act (Q.inv q) (stdBasis F v_dim j))) := by
      calc RV.act (Q.inv q) (RV.act q (stdBasis F v_dim k))
          = RV.act (Q.inv q) (finSum RV.zero RV.add (fun j => RV.smul (RV.act q (stdBasis F v_dim k) j) (stdBasis F v_dim j))) :=
              congrArg (RV.act (Q.inv q)) hv
        _ = finSum RV.zero RV.add (fun j => RV.act (Q.inv q) (RV.smul (RV.act q (stdBasis F v_dim k) j) (stdBasis F v_dim j))) :=
              finSum_hom RV.zero RV.add RV.zero RV.add (RV.act (Q.inv q)) (gr_act_zero RV _) (RV.act_add _) _
        _ = finSum RV.zero RV.add (fun j => RV.smul (RV.act q (stdBasis F v_dim k) j) (RV.act (Q.inv q) (stdBasis F v_dim j))) :=
              finSum_congr RV.zero RV.add _ _ (fun j => RV.act_smul (Q.inv q) _ _)
    rw [hact_v, finSum_hom RV.zero RV.add RL.zero RL.add (linEval RL (fun l => (Ψ l).1 q))
      (by rw [hV0]; exact finSum_gr_zero RL _ (fun l => gr_zero_smul RL _))
      (fun a b => by rw [hVadd]; exact linEval_add_vec RL _ a b)]
    apply finSum_congr; intro j; rw [hVsmul, linEval_smul_vec]
  rw [h1, ← RV.act_mul, Q.inv_mul, RV.act_one, linEval_stdBasis]

private lemma thetaIGInv_equiv {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat} {L : Type}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (RL : GRep F Q L) (q₀ : Q.car) (Φ : IG (HomRep RV hV0 hVadd hVsmul RL)) :
    thetaIGInv RV hV0 hVadd hVsmul RL ((IGRep (HomRep RV hV0 hVadd hVsmul RL)).act q₀ Φ) =
    (HomRep RV hV0 hVadd hVsmul (IGRep RL)).act q₀ (thetaIGInv RV hV0 hVadd hVsmul RL Φ) := by
  funext k; apply igExt; intro q
  change linEval RL (Φ.1 (Q.mul q q₀)) (RV.act q (stdBasis F v_dim k)) =
    (linEval (IGRep RL) (thetaIGInv RV hV0 hVadd hVsmul RL Φ)
      (RV.act (Q.inv q₀) (stdBasis F v_dim k))).1 (Q.mul q q₀)
  have hev : ∀ (T : Fin v_dim → IG RL) (v : Fin v_dim → K),
      (linEval (IGRep RL) T v).1 (Q.mul q q₀) = linEval RL (fun j => (T j).1 (Q.mul q q₀)) v := fun T v =>
    finSum_hom (IGRep RL).zero (IGRep RL).add RL.zero RL.add (fun φ => φ.1 (Q.mul q q₀)) rfl (fun _ _ => rfl) _
  rw [hev]
  have hv := vec_expand_stdBasis RV hV0 hVadd hVsmul (RV.act (Q.inv q₀) (stdBasis F v_dim k))
  have hq : RV.act q (stdBasis F v_dim k) =
      finSum RV.zero RV.add (fun j => RV.smul (RV.act (Q.inv q₀) (stdBasis F v_dim k) j) (RV.act (Q.mul q q₀) (stdBasis F v_dim j))) := by
    calc RV.act q (stdBasis F v_dim k)
        = RV.act (Q.mul q q₀) (RV.act (Q.inv q₀) (stdBasis F v_dim k)) := by
            rw [← RV.act_mul, Q.mul_assoc, Q.mul_inv, Q.mul_one]
      _ = RV.act (Q.mul q q₀) (finSum RV.zero RV.add (fun j => RV.smul (RV.act (Q.inv q₀) (stdBasis F v_dim k) j) (stdBasis F v_dim j))) :=
            congrArg (RV.act (Q.mul q q₀)) hv
      _ = finSum RV.zero RV.add (fun j => RV.act (Q.mul q q₀) (RV.smul (RV.act (Q.inv q₀) (stdBasis F v_dim k) j) (stdBasis F v_dim j))) :=
            finSum_hom RV.zero RV.add RV.zero RV.add (RV.act (Q.mul q q₀)) (gr_act_zero RV _) (RV.act_add _) _
      _ = finSum RV.zero RV.add (fun j => RV.smul (RV.act (Q.inv q₀) (stdBasis F v_dim k) j) (RV.act (Q.mul q q₀) (stdBasis F v_dim j))) :=
            finSum_congr RV.zero RV.add _ _ (fun j => RV.act_smul (Q.mul q q₀) _ _)
  rw [hq, finSum_hom RV.zero RV.add RL.zero RL.add (linEval RL (Φ.1 (Q.mul q q₀)))
    (by rw [hV0]; exact finSum_gr_zero RL _ (fun l => gr_zero_smul RL _))
    (fun a b => by rw [hVadd]; exact linEval_add_vec RL _ a b)]
  apply finSum_congr; intro j; rw [hVsmul, linEval_smul_vec]; rfl

private lemma thetaIG_equiv {K : Type} {F : KField K} {Q : Grp} {v_dim : Nat} {L : Type}
    (RV : GRep F Q (Fin v_dim → K))
    (hV0 : RV.zero = fun _ => F.zero)
    (hVadd : ∀ x y, RV.add x y = fun i => F.add (x i) (y i))
    (hVsmul : ∀ c x, RV.smul c x = fun i => F.mul c (x i))
    (RL : GRep F Q L) (q₀ : Q.car) (Ψ : Fin v_dim → IG RL) :
    thetaIG RV hV0 hVadd hVsmul RL ((HomRep RV hV0 hVadd hVsmul (IGRep RL)).act q₀ Ψ) =
    (IGRep (HomRep RV hV0 hVadd hVsmul RL)).act q₀ (thetaIG RV hV0 hVadd hVsmul RL Ψ) := by
  apply igExt; intro q; funext k
  change linEval RL (fun j => ((HomRep RV hV0 hVadd hVsmul (IGRep RL)).act q₀ Ψ j).1 q)
    (RV.act (Q.inv q) (stdBasis F v_dim k)) =
    linEval RL (fun j => (Ψ j).1 (Q.mul q q₀)) (RV.act (Q.inv (Q.mul q q₀)) (stdBasis F v_dim k))
  have h1 : ∀ j, ((HomRep RV hV0 hVadd hVsmul (IGRep RL)).act q₀ Ψ j).1 q =
      linEval RL (fun l => (Ψ l).1 (Q.mul q q₀)) (RV.act (Q.inv q₀) (stdBasis F v_dim j)) := by
    intro j
    change (linEval (IGRep RL) Ψ (RV.act (Q.inv q₀) (stdBasis F v_dim j))).1 (Q.mul q q₀) = _
    exact finSum_hom (IGRep RL).zero (IGRep RL).add RL.zero RL.add (fun φ => φ.1 (Q.mul q q₀)) rfl (fun _ _ => rfl) _
  have h2 : linEval RL (fun j => ((HomRep RV hV0 hVadd hVsmul (IGRep RL)).act q₀ Ψ j).1 q)
      (RV.act (Q.inv q) (stdBasis F v_dim k)) =
      linEval RL (fun l => (Ψ l).1 (Q.mul q q₀)) (RV.act (Q.inv q₀) (RV.act (Q.inv q) (stdBasis F v_dim k))) := by
    have hv := vec_expand_stdBasis RV hV0 hVadd hVsmul (RV.act (Q.inv q) (stdBasis F v_dim k))
    have hact_v : RV.act (Q.inv q₀) (RV.act (Q.inv q) (stdBasis F v_dim k)) =
        finSum RV.zero RV.add (fun j => RV.smul (RV.act (Q.inv q) (stdBasis F v_dim k) j) (RV.act (Q.inv q₀) (stdBasis F v_dim j))) := by
      calc RV.act (Q.inv q₀) (RV.act (Q.inv q) (stdBasis F v_dim k))
          = RV.act (Q.inv q₀) (finSum RV.zero RV.add (fun j => RV.smul (RV.act (Q.inv q) (stdBasis F v_dim k) j) (stdBasis F v_dim j))) :=
              congrArg (RV.act (Q.inv q₀)) hv
        _ = finSum RV.zero RV.add (fun j => RV.act (Q.inv q₀) (RV.smul (RV.act (Q.inv q) (stdBasis F v_dim k) j) (stdBasis F v_dim j))) :=
              finSum_hom RV.zero RV.add RV.zero RV.add (RV.act (Q.inv q₀)) (gr_act_zero RV _) (RV.act_add _) _
        _ = finSum RV.zero RV.add (fun j => RV.smul (RV.act (Q.inv q) (stdBasis F v_dim k) j) (RV.act (Q.inv q₀) (stdBasis F v_dim j))) :=
              finSum_congr RV.zero RV.add _ _ (fun j => RV.act_smul (Q.inv q₀) _ _)
    rw [hact_v, finSum_hom RV.zero RV.add RL.zero RL.add (linEval RL (fun l => (Ψ l).1 (Q.mul q q₀)))
      (by rw [hV0]; exact finSum_gr_zero RL _ (fun l => gr_zero_smul RL _))
      (fun a b => by rw [hVadd]; exact linEval_add_vec RL _ a b)]
    apply finSum_congr; intro j; rw [hVsmul, linEval_smul_vec]; exact congrArg (RL.smul _) (h1 j)
  rw [h2, ← RV.act_mul, ← grp_inv_mul_rev Q]

private lemma semidirect_H1_free_IG_zero {K : Type} {F : KField K} {r : Nat} {Q : Grp}
    {α : GrpAction Q (FreeGrp r)} {L : Type}
    (hGoodQ : IsStronglyAlgGood F Q)
    (R : GRep F (SemiDirect (FreeGrp r) Q α) L)
    (c : Cochain (FreeGrp r) (IG R) 1) (hCoc : IsCocycle (restrictFree (IGRep R)) 1 c) :
    IsCoboundary (restrictFree (IGRep R)) 1 c := by
  let G := SemiDirect (FreeGrp r) Q α
  let c_gen : Fin r → IG R := fun j => c (fun _ => freeGen r j)
  -- Step A: finite-dimensional G-invariant subspace M_0 ⊆ I_G(L) containing all c(x_j)
  rcases locallyFinite_fin_span (IGRep R) (IGRep_locallyFinite R) r c_gen with
    ⟨d, b, mat, c0, hind, hc0, hmat⟩
  let R0 : GRep F G (Fin d → K) := SubspaceGRep (IGRep R) b mat hind hmat
  let ι0 : (Fin d → K) → IG R := subspaceEmbed (IGRep R) b
  have hι0_zero : ι0 R0.zero = (IGRep R).zero := finSum_gr_zero (IGRep R) _ (fun j => gr_zero_smul (IGRep R) (b j))
  have hι0_add : ∀ x y, ι0 (R0.add x y) = (IGRep R).add (ι0 x) (ι0 y) := fun x y => by
    dsimp only [ι0, subspaceEmbed]; rw [← finSum_gr_add (IGRep R)]
    apply finSum_congr; intro j; exact (IGRep R).add_smul _ _ _
  have hι0_neg : ∀ x, ι0 (R0.neg x) = (IGRep R).neg (ι0 x) := fun x => by
    dsimp only [ι0, subspaceEmbed]; rw [finSum_gr_neg (IGRep R)]
    apply finSum_congr; intro j; exact gr_neg_smul (IGRep R) (x j) (b j)
  have hι0_smul : ∀ s x, ι0 (R0.smul s x) = (IGRep R).smul s (ι0 x) := fun s x => by
    dsimp only [ι0, subspaceEmbed]
    rw [finSum_hom (IGRep R).zero (IGRep R).add (IGRep R).zero (IGRep R).add ((IGRep R).smul s)
      (gr_smul_zero (IGRep R) s) ((IGRep R).smul_add s)]
    apply finSum_congr; intro j; exact (IGRep R).mul_smul _ _ _
  have hι0_act : ∀ g x, ι0 (R0.act g x) = (IGRep R).act g (ι0 x) :=
    subspaceEmbed_equiv (IGRep R) b mat hind hmat
  -- Step B: Split W = (Fin r → Fin d → K) = Im(d0) ⊕ V
  let W := Fin r → Fin d → K
  let RW : GRep F Q W := {
    zero := fun _ => R0.zero
    add := fun w₁ w₂ j => R0.add (w₁ j) (w₂ j)
    neg := fun w j => R0.neg (w j)
    smul := fun s w j => R0.smul s (w j)
    act := fun _ w => w
    add_assoc := fun _ _ _ => funext (fun _ => R0.add_assoc _ _ _)
    zero_add := fun _ => funext (fun _ => R0.zero_add _)
    add_comm := fun _ _ => funext (fun _ => R0.add_comm _ _)
    add_neg := fun _ => funext (fun _ => R0.add_neg _)
    smul_add := fun _ _ _ => funext (fun _ => R0.smul_add _ _ _)
    add_smul := fun _ _ _ => funext (fun _ => R0.add_smul _ _ _)
    mul_smul := fun _ _ _ => funext (fun _ => R0.mul_smul _ _ _)
    one_smul := fun _ => funext (fun _ => R0.one_smul _)
    act_one := fun _ => rfl
    act_mul := fun _ _ _ => rfl
    act_add := fun _ _ _ => rfl
    act_smul := fun _ _ _ => rfl
  }
  let d0 : (Fin d → K) → W := fun x j => R0.add (R0.act ((sdInclN α).fn (freeGen r j)) x) (R0.neg x)
  have hd0_zero : d0 R0.zero = RW.zero := funext (fun _ => by
    dsimp only [d0]; rw [gr_act_zero, gr_neg_zero, R0.zero_add])
  have hd0_add : ∀ x y, d0 (R0.add x y) = RW.add (d0 x) (d0 y) := fun x y => funext (fun j => by
    dsimp only [d0, RW]
    rw [R0.act_add, gr_neg_add_distrib]
    calc R0.add (R0.add (R0.act ((sdInclN α).fn (freeGen r j)) x) (R0.act ((sdInclN α).fn (freeGen r j)) y))
          (R0.add (R0.neg x) (R0.neg y))
        = R0.add (R0.act ((sdInclN α).fn (freeGen r j)) x)
          (R0.add (R0.add (R0.act ((sdInclN α).fn (freeGen r j)) y) (R0.neg x)) (R0.neg y)) := by
            rw [R0.add_assoc, ← R0.add_assoc (R0.act _ y)]
      _ = R0.add (R0.act ((sdInclN α).fn (freeGen r j)) x)
          (R0.add (R0.add (R0.neg x) (R0.act ((sdInclN α).fn (freeGen r j)) y)) (R0.neg y)) := by
            rw [R0.add_comm (R0.act _ y) (R0.neg x)]
      _ = R0.add (R0.add (R0.act ((sdInclN α).fn (freeGen r j)) x) (R0.neg x))
          (R0.add (R0.act ((sdInclN α).fn (freeGen r j)) y) (R0.neg y)) := by
            rw [R0.add_assoc (R0.neg x), ← R0.add_assoc])
  have hd0_smul : ∀ s x, d0 (R0.smul s x) = RW.smul s (d0 x) := fun s x => funext (fun j => by
    dsimp only [d0, RW]; rw [R0.act_smul, ← gr_smul_neg, ← R0.smul_add])
  rcases finSum_prune_span RW d (fun i => d0 (stdBasis F d i)) with ⟨p, u, hu_ind, hu_span, hu_sub⟩
  let pre : Fin p → (Fin d → K) := fun a => stdBasis F d (Classical.choose (hu_sub a))
  have hpre : ∀ a, d0 (pre a) = u a := fun a => (Classical.choose_spec (hu_sub a)).symm
  let stdW : Fin (r * d) → W := fun idx j =>
    if j = finDiv idx then stdBasis F d (finMod idx) else R0.zero
  rcases finSum_extend_basis RW u hu_ind (r * d) stdW with ⟨v_dim, w_ext, hvw_ind, hvw_span⟩
  have hW_expand : ∀ w : W, w = finSum RW.zero RW.add (fun idx : Fin (r * d) =>
      RW.smul (w (finDiv idx) (finMod idx)) (stdW idx)) := by
    intro w
    rw [← finSum_prod_reindex RW.zero RW.add RW.add_assoc (gr_add_zero RW)
      (fun (j : Fin r) (l : Fin d) => RW.smul (w j l) (fun j' => if j' = j then stdBasis F d l else R0.zero))]
    funext j
    rw [finSum_hom RW.zero RW.add R0.zero R0.add (fun f => f j) rfl (fun _ _ => rfl)]
    rw [finSum_single_ab R0.zero R0.add R0.zero_add (gr_add_zero R0) j _ (fun j' hj' => by
      rw [finSum_hom RW.zero RW.add R0.zero R0.add (fun f => f j) rfl (fun _ _ => rfl)]
      exact finSum_gr_zero R0 _ (fun l => by
        have hne : j ≠ j' := fun h => hj' h.symm
        change R0.smul (w j' l) (if j = j' then stdBasis F d l else R0.zero) = R0.zero
        simp [hne, gr_smul_zero]))]
    rw [finSum_hom RW.zero RW.add R0.zero R0.add (fun f => f j) rfl (fun _ _ => rfl)]
    have hve := vec_expand_stdBasis R0 rfl (fun _ _ => rfl) (fun _ _ => rfl) (w j)
    refine hve.trans (finSum_congr R0.zero R0.add _ _ (fun l => by change R0.smul (w j l) (stdBasis F d l) = R0.smul (w j l) (if j = j then stdBasis F d l else R0.zero); simp))
  have hW_decomp : ∀ w : W, ∃ pair : (Fin p → K) × (Fin v_dim → K),
      w = RW.add (finSum RW.zero RW.add (fun a => RW.smul (pair.1 a) (u a)))
                 (finSum RW.zero RW.add (fun k => RW.smul (pair.2 k) (w_ext k))) := by
    intro w
    let cu_s : Fin (r * d) → Fin p → K := fun idx => Classical.choose (hvw_span idx)
    let cw_s : Fin (r * d) → Fin v_dim → K := fun idx => Classical.choose (Classical.choose_spec (hvw_span idx))
    have hs_eq : ∀ idx, stdW idx =
        RW.add (finSum RW.zero RW.add (fun a => RW.smul (cu_s idx a) (u a)))
               (finSum RW.zero RW.add (fun k => RW.smul (cw_s idx k) (w_ext k))) :=
      fun idx => Classical.choose_spec (Classical.choose_spec (hvw_span idx))
    refine ⟨(fun a => finSum F.zero F.add (fun idx => F.mul (w (finDiv idx) (finMod idx)) (cu_s idx a)),
             fun k => finSum F.zero F.add (fun idx => F.mul (w (finDiv idx) (finMod idx)) (cw_s idx k))), ?_⟩
    have h1 : finSum RW.zero RW.add (fun idx : Fin (r * d) => RW.smul (w (finDiv idx) (finMod idx)) (stdW idx)) =
        RW.add (finSum RW.zero RW.add (fun idx => finSum RW.zero RW.add (fun a => RW.smul (F.mul (w (finDiv idx) (finMod idx)) (cu_s idx a)) (u a))))
               (finSum RW.zero RW.add (fun idx => finSum RW.zero RW.add (fun k => RW.smul (F.mul (w (finDiv idx) (finMod idx)) (cw_s idx k)) (w_ext k)))) := by
      rw [← finSum_gr_add RW]
      apply finSum_congr; intro idx
      rw [hs_eq idx, RW.smul_add]
      congr 1
      · rw [finSum_hom RW.zero RW.add RW.zero RW.add (RW.smul _) (gr_smul_zero RW _) (RW.smul_add _)]
        apply finSum_congr; intro a; exact (RW.mul_smul _ _ _).symm
      · rw [finSum_hom RW.zero RW.add RW.zero RW.add (RW.smul _) (gr_smul_zero RW _) (RW.smul_add _)]
        apply finSum_congr; intro k; exact (RW.mul_smul _ _ _).symm
    refine (hW_expand w).trans (h1.trans ?_)
    congr 1
    · rw [finSum_gr_swap RW]; apply finSum_congr; intro a; symm
      exact finSum_hom F.zero F.add RW.zero RW.add (fun s => RW.smul s (u a)) (gr_zero_smul RW (u a)) (fun s t => RW.add_smul s t (u a)) _
    · rw [finSum_gr_swap RW]; apply finSum_congr; intro k; symm
      exact finSum_hom F.zero F.add RW.zero RW.add (fun s => RW.smul s (w_ext k)) (gr_zero_smul RW (w_ext k)) (fun s t => RW.add_smul s t (w_ext k)) _
  have hW_uniq : ∀ (cu₁ cu₂ : Fin p → K) (cw₁ cw₂ : Fin v_dim → K),
      RW.add (finSum RW.zero RW.add (fun a => RW.smul (cu₁ a) (u a)))
             (finSum RW.zero RW.add (fun k => RW.smul (cw₁ k) (w_ext k))) =
      RW.add (finSum RW.zero RW.add (fun a => RW.smul (cu₂ a) (u a)))
             (finSum RW.zero RW.add (fun k => RW.smul (cw₂ k) (w_ext k))) →
      cu₁ = cu₂ ∧ cw₁ = cw₂ := by
    intro cu₁ cu₂ cw₁ cw₂ heq
    have hdiff : RW.add (finSum RW.zero RW.add (fun a => RW.smul (F.add (cu₁ a) (F.neg (cu₂ a))) (u a)))
        (finSum RW.zero RW.add (fun k => RW.smul (F.add (cw₁ k) (F.neg (cw₂ k))) (w_ext k))) = RW.zero := by
      have h1 : finSum RW.zero RW.add (fun a => RW.smul (F.add (cu₁ a) (F.neg (cu₂ a))) (u a)) =
          RW.add (finSum RW.zero RW.add (fun a => RW.smul (cu₁ a) (u a)))
                 (RW.neg (finSum RW.zero RW.add (fun a => RW.smul (cu₂ a) (u a)))) := by
        rw [finSum_gr_neg RW, ← finSum_gr_add RW]; apply finSum_congr; intro a; rw [RW.add_smul, gr_neg_smul]
      have h2 : finSum RW.zero RW.add (fun k => RW.smul (F.add (cw₁ k) (F.neg (cw₂ k))) (w_ext k)) =
          RW.add (finSum RW.zero RW.add (fun k => RW.smul (cw₁ k) (w_ext k)))
                 (RW.neg (finSum RW.zero RW.add (fun k => RW.smul (cw₂ k) (w_ext k)))) := by
        rw [finSum_gr_neg RW, ← finSum_gr_add RW]; apply finSum_congr; intro k; rw [RW.add_smul, gr_neg_smul]
      rw [h1, h2]
      have hsub := (gr_sub_eq_zero_iff RW _ _).mpr heq
      rw [gr_neg_add_distrib] at hsub
      calc RW.add (RW.add (finSum RW.zero RW.add fun a => RW.smul (cu₁ a) (u a))
              (RW.neg (finSum RW.zero RW.add fun a => RW.smul (cu₂ a) (u a))))
            (RW.add (finSum RW.zero RW.add fun k => RW.smul (cw₁ k) (w_ext k))
              (RW.neg (finSum RW.zero RW.add fun k => RW.smul (cw₂ k) (w_ext k))))
          = RW.add (RW.add (finSum RW.zero RW.add fun a => RW.smul (cu₁ a) (u a))
              (finSum RW.zero RW.add fun k => RW.smul (cw₁ k) (w_ext k)))
            (RW.add (RW.neg (finSum RW.zero RW.add fun a => RW.smul (cu₂ a) (u a)))
              (RW.neg (finSum RW.zero RW.add fun k => RW.smul (cw₂ k) (w_ext k)))) := by
              rw [RW.add_assoc, ← RW.add_assoc (RW.neg _), RW.add_comm (RW.neg _) (finSum RW.zero RW.add fun k => RW.smul (cw₁ k) (w_ext k)),
                  RW.add_assoc (finSum RW.zero RW.add fun k => RW.smul (cw₁ k) (w_ext k)), ← RW.add_assoc]
        _ = RW.zero := hsub
    rcases hvw_ind _ _ hdiff with ⟨hcu, hcw⟩
    constructor
    · funext a; have h := congrArg (fun z => F.add z (cu₂ a)) (hcu a)
      rw [F.add_assoc, kf_neg_add, kf_add_zero, F.zero_add] at h; exact h
    · funext k; have h := congrArg (fun z => F.add z (cw₂ k)) (hcw k)
      rw [F.add_assoc, kf_neg_add, kf_add_zero, F.zero_add] at h; exact h
  let coordU : W → Fin p → K := fun w => (Classical.choose (hW_decomp w)).1
  let π : W → Fin v_dim → K := fun w => (Classical.choose (hW_decomp w)).2
  let σ : (Fin v_dim → K) → W := fun v => finSum RW.zero RW.add (fun k => RW.smul (v k) (w_ext k))
  let ρ : W → Fin d → K := fun w => finSum R0.zero R0.add (fun a => R0.smul (coordU w a) (pre a))
  have hW_eq : ∀ w : W, w = RW.add (d0 (ρ w)) (σ (π w)) := fun w => by
    have hsp := Classical.choose_spec (hW_decomp w)
    have hdρ : d0 (ρ w) = finSum RW.zero RW.add (fun a => RW.smul (coordU w a) (u a)) := by
      dsimp only [ρ]
      rw [finSum_hom R0.zero R0.add RW.zero RW.add d0 hd0_zero hd0_add]
      apply finSum_congr; intro a; rw [hd0_smul, hpre a]
    rw [hdρ]; exact hsp
  have hcoord_add : ∀ w₁ w₂, coordU (RW.add w₁ w₂) = (fun a => F.add (coordU w₁ a) (coordU w₂ a)) ∧
      π (RW.add w₁ w₂) = (fun k => F.add (π w₁ k) (π w₂ k)) := fun w₁ w₂ => by
    apply hW_uniq
    have h1 := Classical.choose_spec (hW_decomp w₁)
    have h2 := Classical.choose_spec (hW_decomp w₂)
    have h12 := Classical.choose_spec (hW_decomp (RW.add w₁ w₂))
    have ha : finSum RW.zero RW.add (fun a => RW.smul (F.add (coordU w₁ a) (coordU w₂ a)) (u a)) =
        RW.add (finSum RW.zero RW.add (fun a => RW.smul (coordU w₁ a) (u a)))
               (finSum RW.zero RW.add (fun a => RW.smul (coordU w₂ a) (u a))) := by
      rw [← finSum_gr_add RW]; apply finSum_congr; intro a; exact RW.add_smul _ _ _
    have hb : finSum RW.zero RW.add (fun k => RW.smul (F.add (π w₁ k) (π w₂ k)) (w_ext k)) =
        RW.add (finSum RW.zero RW.add (fun k => RW.smul (π w₁ k) (w_ext k)))
               (finSum RW.zero RW.add (fun k => RW.smul (π w₂ k) (w_ext k))) := by
      rw [← finSum_gr_add RW]; apply finSum_congr; intro k; exact RW.add_smul _ _ _
    refine h12.symm.trans ?_
    rw [ha, hb]
    calc RW.add w₁ w₂
        = RW.add (RW.add (finSum RW.zero RW.add fun a => RW.smul (coordU w₁ a) (u a))
                         (finSum RW.zero RW.add fun k => RW.smul (π w₁ k) (w_ext k)))
                 (RW.add (finSum RW.zero RW.add fun a => RW.smul (coordU w₂ a) (u a))
                         (finSum RW.zero RW.add fun k => RW.smul (π w₂ k) (w_ext k))) :=
            congr (congrArg RW.add h1) h2
      _ = RW.add (RW.add (finSum RW.zero RW.add fun a => RW.smul (coordU w₁ a) (u a))
                         (finSum RW.zero RW.add fun a => RW.smul (coordU w₂ a) (u a)))
                 (RW.add (finSum RW.zero RW.add fun k => RW.smul (π w₁ k) (w_ext k))
                         (finSum RW.zero RW.add fun k => RW.smul (π w₂ k) (w_ext k))) := by
            rw [RW.add_assoc, ← RW.add_assoc (finSum RW.zero RW.add fun k => RW.smul (π w₁ k) (w_ext k)),
                RW.add_comm (finSum RW.zero RW.add fun k => RW.smul (π w₁ k) (w_ext k)) (finSum RW.zero RW.add fun a => RW.smul (coordU w₂ a) (u a)),
                RW.add_assoc (finSum RW.zero RW.add fun a => RW.smul (coordU w₂ a) (u a)), ← RW.add_assoc]
  have hcoord_smul : ∀ s w, coordU (RW.smul s w) = (fun a => F.mul s (coordU w a)) ∧
      π (RW.smul s w) = (fun k => F.mul s (π w k)) := fun s w => by
    apply hW_uniq
    have h1 := Classical.choose_spec (hW_decomp w)
    have h2 := Classical.choose_spec (hW_decomp (RW.smul s w))
    refine h2.symm.trans ((congrArg (RW.smul s) h1).trans ?_)
    rw [RW.smul_add]
    congr 1
    · rw [finSum_hom RW.zero RW.add RW.zero RW.add (RW.smul s) (gr_smul_zero RW s) (RW.smul_add s)]
      apply finSum_congr; intro a; exact (RW.mul_smul _ _ _).symm
    · rw [finSum_hom RW.zero RW.add RW.zero RW.add (RW.smul s) (gr_smul_zero RW s) (RW.smul_add s)]
      apply finSum_congr; intro k; exact (RW.mul_smul _ _ _).symm
  have hπ_d0 : ∀ x, π (d0 x) = fun _ => F.zero := fun x => by
    have hx := vec_expand_stdBasis R0 rfl (fun _ _ => rfl) (fun _ _ => rfl) x
    let ci : Fin d → Fin p → K := fun i => Classical.choose (hu_span i)
    have hci : ∀ i, d0 (stdBasis F d i) = finSum RW.zero RW.add (fun a => RW.smul (ci i a) (u a)) :=
      fun i => Classical.choose_spec (hu_span i)
    have hd0x : d0 x = RW.add (finSum RW.zero RW.add (fun a => RW.smul (finSum F.zero F.add (fun i => F.mul (x i) (ci i a))) (u a)))
        (finSum RW.zero RW.add (fun k => RW.smul F.zero (w_ext k))) := by
      have hz : finSum RW.zero RW.add (fun k => RW.smul F.zero (w_ext k)) = RW.zero :=
        finSum_gr_zero RW _ (fun k => gr_zero_smul RW _)
      rw [hz, gr_add_zero]
      calc d0 x = d0 (finSum R0.zero R0.add (fun i => R0.smul (x i) (stdBasis F d i))) := congrArg d0 hx
        _ = finSum RW.zero RW.add (fun i => RW.smul (x i) (d0 (stdBasis F d i))) := by
              rw [finSum_hom R0.zero R0.add RW.zero RW.add d0 hd0_zero hd0_add]
              apply finSum_congr; intro i; exact hd0_smul _ _
        _ = finSum RW.zero RW.add (fun i => finSum RW.zero RW.add (fun a => RW.smul (F.mul (x i) (ci i a)) (u a))) := by
              apply finSum_congr; intro i
              rw [hci i, finSum_hom RW.zero RW.add RW.zero RW.add (RW.smul (x i)) (gr_smul_zero RW _) (RW.smul_add _)]
              apply finSum_congr; intro a; exact (RW.mul_smul _ _ _).symm
        _ = finSum RW.zero RW.add (fun a => RW.smul (finSum F.zero F.add (fun i => F.mul (x i) (ci i a))) (u a)) := by
              rw [finSum_gr_swap RW]; apply finSum_congr; intro a; symm
              exact finSum_hom F.zero F.add RW.zero RW.add (fun s => RW.smul s (u a)) (gr_zero_smul RW _) (fun s t => RW.add_smul s t _) _
    exact (hW_uniq _ _ _ _ ((Classical.choose_spec (hW_decomp (d0 x))).symm.trans hd0x)).2
  have hπ_σ : ∀ v, π (σ v) = v := fun v => by
    have hσ : σ v = RW.add (finSum RW.zero RW.add (fun a => RW.smul F.zero (u a)))
        (finSum RW.zero RW.add (fun k => RW.smul (v k) (w_ext k))) := by
      have hz : finSum RW.zero RW.add (fun a => RW.smul F.zero (u a)) = RW.zero :=
        finSum_gr_zero RW _ (fun a => gr_zero_smul RW _)
      rw [hz, RW.zero_add]
    exact (hW_uniq _ _ _ _ ((Classical.choose_spec (hW_decomp (σ v))).symm.trans hσ)).2
  have hρ_add : ∀ w₁ w₂, ρ (RW.add w₁ w₂) = R0.add (ρ w₁) (ρ w₂) := fun w₁ w₂ => by
    dsimp only [ρ]; rw [(hcoord_add w₁ w₂).1, ← finSum_gr_add R0]
    apply finSum_congr; intro a; exact R0.add_smul _ _ _
  have hρ_smul : ∀ s w, ρ (RW.smul s w) = R0.smul s (ρ w) := fun s w => by
    dsimp only [ρ]; rw [(hcoord_smul s w).1]
    rw [finSum_hom R0.zero R0.add R0.zero R0.add (R0.smul s) (gr_smul_zero R0 s) (R0.smul_add s)]
    apply finSum_congr; intro a; exact R0.mul_smul _ _ _
  have hσ_add : ∀ v₁ v₂, σ (fun k => F.add (v₁ k) (v₂ k)) = RW.add (σ v₁) (σ v₂) := fun v₁ v₂ => by
    dsimp only [σ]; rw [← finSum_gr_add RW]; apply finSum_congr; intro k; exact RW.add_smul _ _ _
  have hσ_smul : ∀ s v, σ (fun k => F.mul s (v k)) = RW.smul s (σ v) := fun s v => by
    dsimp only [σ]
    rw [finSum_hom RW.zero RW.add RW.zero RW.add (RW.smul s) (gr_smul_zero RW s) (RW.smul_add s)]
    apply finSum_congr; intro k; exact RW.mul_smul _ _ _
  -- Step C: Q-action on W, V, and β
  have hfreeDer_d0 : ∀ x u, freeDer (restrictFree R0) (d0 x) u = R0.add (R0.act ((sdInclN α).fn u) x) (R0.neg x) := by
    intro x
    apply freeCocycle1_ext (restrictFree R0) (freeDer (restrictFree R0) (d0 x))
      (fun u => R0.add (R0.act ((sdInclN α).fn u) x) (R0.neg x))
      (freeDer_spec (restrictFree R0) (d0 x)).2
    · intro u₁ u₂
      change R0.add (R0.act ((sdInclN α).fn ((FreeGrp r).mul u₁ u₂)) x) (R0.neg x) =
        R0.add (R0.add (R0.act ((sdInclN α).fn u₁) x) (R0.neg x))
          (R0.act ((sdInclN α).fn u₁) (R0.add (R0.act ((sdInclN α).fn u₂) x) (R0.neg x)))
      rw [(sdInclN α).map_mul, R0.act_mul, R0.act_add, gr_act_neg]
      let A := R0.act ((sdInclN α).fn u₁) x
      let B := R0.act ((sdInclN α).fn u₁) (R0.act ((sdInclN α).fn u₂) x)
      change R0.add B (R0.neg x) = R0.add (R0.add A (R0.neg x)) (R0.add B (R0.neg A))
      rw [R0.add_assoc, R0.add_comm (R0.neg x) (R0.add B (R0.neg A)), ← R0.add_assoc A,
          R0.add_comm B (R0.neg A), ← R0.add_assoc A, R0.add_neg, R0.zero_add]
    · intro j; exact (freeDer_spec (restrictFree R0) (d0 x)).1 j
  have hfreeDer_add : ∀ w₁ w₂ u, freeDer (restrictFree R0) (RW.add w₁ w₂) u =
      R0.add (freeDer (restrictFree R0) w₁ u) (freeDer (restrictFree R0) w₂ u) := by
    intro w₁ w₂
    apply freeCocycle1_ext (restrictFree R0) _ _ (freeDer_spec (restrictFree R0) (RW.add w₁ w₂)).2
    · intro u₁ u₂
      rw [(freeDer_spec (restrictFree R0) w₁).2 u₁ u₂, (freeDer_spec (restrictFree R0) w₂).2 u₁ u₂]
      let a1 := freeDer (restrictFree R0) w₁ u₁
      let b1 := R0.act ((sdInclN α).fn u₁) (freeDer (restrictFree R0) w₁ u₂)
      let a2 := freeDer (restrictFree R0) w₂ u₁
      let b2 := R0.act ((sdInclN α).fn u₁) (freeDer (restrictFree R0) w₂ u₂)
      change R0.add (R0.add a1 b1) (R0.add a2 b2) =
        R0.add (R0.add a1 a2) (R0.act ((sdInclN α).fn u₁) (R0.add (freeDer (restrictFree R0) w₁ u₂) (freeDer (restrictFree R0) w₂ u₂)))
      rw [R0.act_add]
      change R0.add (R0.add a1 b1) (R0.add a2 b2) = R0.add (R0.add a1 a2) (R0.add b1 b2)
      rw [R0.add_assoc, ← R0.add_assoc b1, R0.add_comm b1 a2, R0.add_assoc a2, ← R0.add_assoc]
    · intro j; rw [(freeDer_spec (restrictFree R0) _).1, (freeDer_spec (restrictFree R0) _).1, (freeDer_spec (restrictFree R0) _).1]
  have hfreeDer_smul : ∀ s w u, freeDer (restrictFree R0) (RW.smul s w) u =
      R0.smul s (freeDer (restrictFree R0) w u) := by
    intro s w
    apply freeCocycle1_ext (restrictFree R0) _ _ (freeDer_spec (restrictFree R0) (RW.smul s w)).2
    · intro u₁ u₂
      rw [(freeDer_spec (restrictFree R0) w).2 u₁ u₂]
      dsimp only [restrictFree, restrictHom]
      rw [R0.smul_add, R0.act_smul]
    · intro j; rw [(freeDer_spec (restrictFree R0) _).1, (freeDer_spec (restrictFree R0) _).1]
  let qActW : Q.car → W → W := fun q w j =>
    R0.act ((sdInclQ α).fn q) (freeDer (restrictFree R0) w (α.act (Q.inv q) (freeGen r j)))
  have hfreeDer_qActW : ∀ q w u, freeDer (restrictFree R0) (qActW q w) u =
      R0.act ((sdInclQ α).fn q) (freeDer (restrictFree R0) w (α.act (Q.inv q) u)) := by
    intro q w
    apply freeCocycle1_ext (restrictFree R0) _ _ (freeDer_spec (restrictFree R0) (qActW q w)).2
    · intro u₁ u₂
      rw [α.act_map_mul, (freeDer_spec (restrictFree R0) w).2]; dsimp only [restrictFree, restrictHom]; rw [R0.act_add]
      congr 1
      change R0.act ((sdInclQ α).fn q) (R0.act ((sdInclN α).fn (α.act (Q.inv q) u₁)) (freeDer (restrictFree R0) w (α.act (Q.inv q) u₂))) =
        R0.act ((sdInclN α).fn u₁) (R0.act ((sdInclQ α).fn q) (freeDer (restrictFree R0) w (α.act (Q.inv q) u₂)))
      rw [← R0.act_mul, ← R0.act_mul, sd_comm_nq α u₁ q]
    · intro j; exact (freeDer_spec (restrictFree R0) (qActW q w)).1 j
  have hqActW_one : ∀ w, qActW Q.one w = w := fun w => funext (fun j => by
    dsimp only [qActW]; rw [grp_inv_one Q, α.act_one, (freeDer_spec (restrictFree R0) w).1 j]; change R0.act G.one (w j) = w j; exact R0.act_one _)
  have hqActW_mul : ∀ q₁ q₂ w, qActW (Q.mul q₁ q₂) w = qActW q₁ (qActW q₂ w) := fun q₁ q₂ w => funext (fun j => by
    dsimp only [qActW]
    rw [grp_inv_mul_rev Q, α.act_mul, (sdInclQ α).map_mul, R0.act_mul, ← hfreeDer_qActW q₂ w])
  have hqActW_add : ∀ q w₁ w₂, qActW q (RW.add w₁ w₂) = RW.add (qActW q w₁) (qActW q w₂) := fun q w₁ w₂ =>
    funext (fun j => by dsimp only [qActW, RW]; rw [hfreeDer_add, R0.act_add])
  have hqActW_smul : ∀ q s w, qActW q (RW.smul s w) = RW.smul s (qActW q w) := fun q s w =>
    funext (fun j => by dsimp only [qActW, RW]; rw [hfreeDer_smul, R0.act_smul])
  have hqActW_d0 : ∀ q x, qActW q (d0 x) = d0 (R0.act ((sdInclQ α).fn q) x) := fun q x => funext (fun j => by
    dsimp only [qActW, d0]
    rw [hfreeDer_d0, R0.act_add, gr_act_neg, ← R0.act_mul, ← sd_comm_nq α (freeGen r j) q, R0.act_mul])
  let actV : Q.car → (Fin v_dim → K) → (Fin v_dim → K) := fun q v => π (qActW q (σ v))
  have hπ_qActW : ∀ q w, π (qActW q w) = actV q (π w) := fun q w => by
    have h1 : π (qActW q w) = π (qActW q (RW.add (d0 (ρ w)) (σ (π w)))) := congrArg (fun z => π (qActW q z)) (hW_eq w)
    rw [h1, hqActW_add, hqActW_d0, (hcoord_add _ _).2, hπ_d0]
    funext k; exact F.zero_add _
  let RV : GRep F Q (Fin v_dim → K) := {
    zero := fun _ => F.zero
    add := fun v₁ v₂ k => F.add (v₁ k) (v₂ k)
    neg := fun v k => F.neg (v k)
    smul := fun s v k => F.mul s (v k)
    act := actV
    add_assoc := fun _ _ _ => funext (fun _ => F.add_assoc _ _ _)
    zero_add := fun _ => funext (fun _ => F.zero_add _)
    add_comm := fun _ _ => funext (fun _ => F.add_comm _ _)
    add_neg := fun _ => funext (fun _ => F.add_neg _)
    smul_add := fun _ _ _ => funext (fun _ => F.left_distrib _ _ _)
    add_smul := fun _ _ _ => funext (fun _ => kf_right_distrib F _ _ _)
    mul_smul := fun _ _ _ => funext (fun _ => F.mul_assoc _ _ _)
    one_smul := fun _ => funext (fun _ => F.one_mul _)
    act_one := fun v => by dsimp only [actV]; rw [hqActW_one, hπ_σ]
    act_mul := fun q₁ q₂ v => by dsimp only [actV]; rw [hqActW_mul, hπ_qActW]
    act_add := fun q v₁ v₂ => by dsimp only [actV]; rw [hσ_add, hqActW_add, (hcoord_add _ _).2]
    act_smul := fun q s v => by dsimp only [actV]; rw [hσ_smul, hqActW_smul, (hcoord_smul _ _).2]
  }
  let β : Q.car → (Fin v_dim → K) → (Fin d → K) := fun q v => ρ (qActW q (σ v))
  have hβ_spec : ∀ q v, qActW q (σ v) = RW.add (d0 (β q v)) (σ (RV.act q v)) := fun q v => hW_eq (qActW q (σ v))
  have hβ_add : ∀ q v₁ v₂, β q (RV.add v₁ v₂) = R0.add (β q v₁) (β q v₂) := fun q v₁ v₂ => by
    dsimp only [β]; rw [hσ_add, hqActW_add, hρ_add]
  have hβ_smul : ∀ q s v, β q (RV.smul s v) = R0.smul s (β q v) := fun q s v => by
    dsimp only [β]; rw [hσ_smul, hqActW_smul, hρ_smul]
  -- Step D: 2-cocycle η in Hom_K(V, M_0^{F_r}) and splitting in a larger finite-dim M_1 ⊆ I_G(L)
  let HR0 := HomRep RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R0)
  let βTilde : Cochain Q (Fin v_dim → Fin d → K) 1 :=
    fun x k => β (x ⟨0, Nat.zero_lt_one⟩) (RV.act (Q.inv (x ⟨0, Nat.zero_lt_one⟩)) (stdBasis F v_dim k))
  have hβTilde_eval : ∀ q v, linEval (restrictQ R0) (βTilde (fun _ => q)) v = β q (RV.act (Q.inv q) v) := by
    intro q v
    have hv := vec_expand_stdBasis RV rfl (fun _ _ => rfl) (fun _ _ => rfl) v
    have hact_v : RV.act (Q.inv q) v =
        finSum RV.zero RV.add (fun k => RV.smul (v k) (RV.act (Q.inv q) (stdBasis F v_dim k))) := by
      calc RV.act (Q.inv q) v
          = RV.act (Q.inv q) (finSum RV.zero RV.add (fun k => RV.smul (v k) (stdBasis F v_dim k))) := congrArg (RV.act (Q.inv q)) hv
        _ = finSum RV.zero RV.add (fun k => RV.act (Q.inv q) (RV.smul (v k) (stdBasis F v_dim k))) :=
              finSum_hom RV.zero RV.add RV.zero RV.add (RV.act (Q.inv q)) (gr_act_zero RV _) (RV.act_add _) _
        _ = finSum RV.zero RV.add (fun k => RV.smul (v k) (RV.act (Q.inv q) (stdBasis F v_dim k))) :=
              finSum_congr RV.zero RV.add _ _ (fun k => RV.act_smul (Q.inv q) _ _)
    rw [hact_v, finSum_hom RV.zero RV.add R0.zero R0.add (β q)
      (by have h0 := hβ_smul q F.zero RV.zero; rw [gr_zero_smul RV, gr_zero_smul R0] at h0; exact h0)
      (hβ_add q)]
    apply finSum_congr; intro k; rw [hβ_smul]; rfl
  let ηRaw : Cochain Q (Fin v_dim → Fin d → K) 2 := coboundary HR0 1 βTilde
  have hη_eval : ∀ q₁ q₂ v,
      linEval (restrictQ R0) (ηRaw (fun i => if i.1 = 0 then q₁ else q₂)) v =
      R0.add (R0.add (R0.act ((sdInclQ α).fn q₁) (β q₂ (RV.act (Q.inv (Q.mul q₁ q₂)) v)))
                     (R0.neg (β (Q.mul q₁ q₂) (RV.act (Q.inv (Q.mul q₁ q₂)) v))))
             (β q₁ (RV.act q₂ (RV.act (Q.inv (Q.mul q₁ q₂)) v))) := by
    intro q₁ q₂ v
    dsimp only [ηRaw]
    rw [coboundary_deg1_eq HR0 βTilde q₁ q₂]
    have hlin_add : ∀ T₁ T₂ : Fin v_dim → Fin d → K,
        linEval (restrictQ R0) (HR0.add T₁ T₂) v = R0.add (linEval (restrictQ R0) T₁ v) (linEval (restrictQ R0) T₂ v) := by
      intro T₁ T₂; dsimp only [linEval, restrictQ, restrictHom]; rw [← finSum_gr_add R0]
      apply finSum_congr; intro k; exact R0.smul_add _ _ _
    have hlin_neg : ∀ T : Fin v_dim → Fin d → K,
        linEval (restrictQ R0) (HR0.neg T) v = R0.neg (linEval (restrictQ R0) T v) := by
      intro T; dsimp only [linEval, restrictQ, restrictHom]; rw [finSum_gr_neg R0]
      apply finSum_congr; intro k; exact gr_smul_neg R0 _ _
    rw [hlin_add, hlin_add, hlin_neg,
        homRep_eval_act RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R0),
        hβTilde_eval, hβTilde_eval, hβTilde_eval, ← RV.act_mul, ← grp_inv_mul_rev Q]
    congr 1
    have hq : RV.act (Q.inv q₁) v = RV.act q₂ (RV.act (Q.inv (Q.mul q₁ q₂)) v) := by
      rw [grp_inv_mul_rev Q, RV.act_mul, ← RV.act_mul, Q.mul_inv, RV.act_one]
    rw [hq]
  have hη_freeInv : ∀ (x : Fin 2 → Q.car) (k : Fin v_dim) (u : (FreeGrp r).car),
      R0.act ((sdInclN α).fn u) (ηRaw x k) = ηRaw x k := by
    intro x k u
    let q₁ := x ⟨0, Nat.zero_lt_succ 1⟩
    let q₂ := x ⟨1, Nat.lt_succ_self 1⟩
    have hx : x = fun i => if i.1 = 0 then q₁ else q₂ :=
      funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
    have hd0_η : d0 (ηRaw x k) = RW.zero := by
      rw [hx, ← linEval_stdBasis (restrictQ R0) (ηRaw _) k, hη_eval]
      let v0 := RV.act (Q.inv (Q.mul q₁ q₂)) (stdBasis F v_dim k)
      rw [hd0_add, hd0_add, show d0 (R0.neg (β (Q.mul q₁ q₂) v0)) = RW.neg (d0 (β (Q.mul q₁ q₂) v0)) from by
        have h := hd0_smul (F.neg F.one) (β (Q.mul q₁ q₂) v0)
        rw [gr_neg_smul, R0.one_smul, gr_neg_smul, RW.one_smul] at h; exact h]
      rw [← hqActW_d0]
      have h1 : d0 (β q₂ v0) = RW.add (qActW q₂ (σ v0)) (RW.neg (σ (RV.act q₂ v0))) := by
        have hs := hβ_spec q₂ v0
        have h := congrArg (fun z => RW.add z (RW.neg (σ (RV.act q₂ v0)))) hs
        rw [RW.add_assoc, RW.add_neg, gr_add_zero] at h; exact h.symm
      have h2 : d0 (β (Q.mul q₁ q₂) v0) = RW.add (qActW (Q.mul q₁ q₂) (σ v0)) (RW.neg (σ (RV.act (Q.mul q₁ q₂) v0))) := by
        have hs := hβ_spec (Q.mul q₁ q₂) v0
        have h := congrArg (fun z => RW.add z (RW.neg (σ (RV.act (Q.mul q₁ q₂) v0)))) hs
        rw [RW.add_assoc, RW.add_neg, gr_add_zero] at h; exact h.symm
      have h3 : d0 (β q₁ (RV.act q₂ v0)) = RW.add (qActW q₁ (σ (RV.act q₂ v0))) (RW.neg (σ (RV.act q₁ (RV.act q₂ v0)))) := by
        have hs := hβ_spec q₁ (RV.act q₂ v0)
        have h := congrArg (fun z => RW.add z (RW.neg (σ (RV.act q₁ (RV.act q₂ v0))))) hs
        rw [RW.add_assoc, RW.add_neg, gr_add_zero] at h; exact h.symm
      rw [h1, h2, h3, hqActW_add, show qActW q₁ (RW.neg (σ (RV.act q₂ v0))) = RW.neg (qActW q₁ (σ (RV.act q₂ v0))) from by
        have h := hqActW_smul q₁ (F.neg F.one) (σ (RV.act q₂ v0))
        rw [gr_neg_smul, RW.one_smul, gr_neg_smul, RW.one_smul] at h; exact h]
      rw [← hqActW_mul, gr_neg_add_distrib, gr_neg_neg, RV.act_mul]
      let A := qActW (Q.mul q₁ q₂) (σ v0)
      let B := qActW q₁ (σ (RV.act q₂ v0))
      let C := σ (RV.act q₁ (RV.act q₂ v0))
      calc RW.add (RW.add (RW.add A (RW.neg B)) (RW.add (RW.neg A) C)) (RW.add B (RW.neg C))
          = RW.add (RW.add (RW.add A (RW.neg A)) (RW.add (RW.neg B) C)) (RW.add B (RW.neg C)) := by
              congr 1
              rw [RW.add_assoc, ← RW.add_assoc (RW.neg B), RW.add_comm (RW.neg B) (RW.neg A),
                  RW.add_assoc (RW.neg A), ← RW.add_assoc]
        _ = RW.add (RW.add (RW.neg B) C) (RW.add B (RW.neg C)) := by rw [RW.add_neg, RW.zero_add]
        _ = RW.add (RW.add (RW.neg B) B) (RW.add C (RW.neg C)) := by
              rw [RW.add_assoc, ← RW.add_assoc C, RW.add_comm C B, RW.add_assoc B, ← RW.add_assoc]
        _ = RW.zero := by rw [gr_neg_add, RW.add_neg, RW.zero_add]
    have hzero_der : freeDer (restrictFree R0) (d0 (ηRaw x k)) u = R0.zero := by
      rw [hd0_η]
      exact freeCocycle1_ext (restrictFree R0) (freeDer (restrictFree R0) RW.zero) (fun _ => R0.zero)
        (freeDer_spec (restrictFree R0) RW.zero).2
        (fun _ _ => by dsimp only [restrictFree, restrictHom]; rw [gr_act_zero R0, R0.zero_add])
        (fun j => (freeDer_spec (restrictFree R0) RW.zero).1 j) u
    rw [hfreeDer_d0] at hzero_der
    exact (gr_sub_eq_zero_iff R0 _ _).mp hzero_der
  let HR0Inv := HomRep RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (FreeInvRep R0)
  let η : Cochain Q (Fin v_dim → FreeInv R0) 2 := fun x k => ⟨ηRaw x k, hη_freeInv x k⟩
  have hη_coc : IsCocycle HR0Inv 2 η := by
    intro x; funext k; apply Subtype.ext
    have hcob := coboundary_map HR0Inv HR0 (fun T j => (T j).1) rfl (fun _ _ => rfl) (fun _ => rfl)
      (fun q T => funext (fun j => by
        change (R0.act ((sdInclQ α).fn q) (linEval (FreeInvRep R0) T (RV.act (Q.inv q) (stdBasis F v_dim j))).1) =
          R0.act ((sdInclQ α).fn q) (linEval (restrictQ R0) (fun l => (T l).1) (RV.act (Q.inv q) (stdBasis F v_dim j)))
        congr 1
        exact finSum_hom (FreeInvRep R0).zero (FreeInvRep R0).add R0.zero R0.add Subtype.val rfl (fun _ _ => rfl) _))
      2 η x
    have h0 := congrFun hcob k
    change (coboundary HR0Inv 2 η x k).1 = coboundary HR0 2 ηRaw x k at h0
    rw [h0]; exact congrFun (coboundary_coboundary HR0 1 βTilde x) k
  have hHR0Inv_LF : IsLocallyFinite HR0Inv := by
    rcases subspace_isFinDim F d (fun x => ∀ u, R0.act ((sdInclN α).fn u) x = x)
      (fun u => gr_act_zero R0 _)
      (fun x y hx hy u => by change R0.act ((sdInclN α).fn u) (R0.add x y) = R0.add x y; rw [R0.act_add, hx u, hy u])
      (fun s x hx u => by change R0.act ((sdInclN α).fn u) (R0.smul s x) = R0.smul s x; rw [R0.act_smul, hx u]) with ⟨m, eInv, hInvSpan⟩
    let basisInv : Fin (v_dim * m) → (Fin v_dim → FreeInv R0) :=
      fun idx k => if k = finDiv idx then eInv (finMod idx) else (FreeInvRep R0).zero
    have hspanAll : ∀ T : Fin v_dim → FreeInv R0,
        ∃ c : Fin (v_dim * m) → K, T = finSum HR0Inv.zero HR0Inv.add (fun idx => HR0Inv.smul (c idx) (basisInv idx)) := by
      intro T
      let cT : Fin v_dim → Fin m → K := fun k => Classical.choose (hInvSpan (T k))
      have hcT : ∀ k i, (T k).1 i = finSum F.zero F.add (fun j => F.mul (cT k j) ((eInv j).1 i)) :=
        fun k => Classical.choose_spec (hInvSpan (T k))
      refine ⟨fun idx => cT (finDiv idx) (finMod idx), funext (fun k => Subtype.ext (funext (fun i => ?_)))⟩
      rw [hcT k i]
      symm
      rw [← finSum_prod_reindex HR0Inv.zero HR0Inv.add HR0Inv.add_assoc (gr_add_zero HR0Inv)
        (fun (k' : Fin v_dim) (j : Fin m) => HR0Inv.smul (cT k' j) (fun l => if l = k' then eInv j else (FreeInvRep R0).zero))]
      rw [finSum_hom HR0Inv.zero HR0Inv.add F.zero F.add (fun f => (f k).1 i) rfl (fun _ _ => rfl)]
      rw [finSum_single_ab F.zero F.add F.zero_add (kf_add_zero F) k _ (fun k' hk' => by
        rw [finSum_hom HR0Inv.zero HR0Inv.add F.zero F.add (fun f => (f k).1 i) rfl (fun _ _ => rfl)]
        exact finSum_zero_ab F.zero F.add (F.zero_add F.zero) _ (fun j => by
          have hne : k ≠ k' := fun h => hk' h.symm
          have hif : (if k = k' then (eInv j : FreeInv R0) else (FreeInvRep R0).zero) = (FreeInvRep R0).zero := if_neg hne
          exact (congrArg (fun x : FreeInv R0 => F.mul (cT k' j) (x.1 i)) hif).trans (kf_mul_zero F _)))]
      rw [finSum_hom HR0Inv.zero HR0Inv.add F.zero F.add (fun f => (f k).1 i) rfl (fun _ _ => rfl)]
      apply finSum_congr; intro j
      have hif : (if k = k then (eInv j : FreeInv R0) else (FreeInvRep R0).zero) = eInv j := if_pos rfl
      exact congrArg (fun x : FreeInv R0 => F.mul (cT k j) (x.1 i)) hif
    exact fun T => ⟨v_dim * m, basisInv, hspanAll T, fun q j => hspanAll (HR0Inv.act q (basisInv j))⟩
  have hSurj := ((compMap_bijective_iff HR0Inv 2).mp (hGoodQ _ HR0Inv hHR0Inv_LF 2)).2
  rcases hSurj η hη_coc with ⟨g, hgAlg, hgCoc, ⟨γ0, hγ0⟩⟩
  -- Push g into I_Q(Hom(V, L)) and apply algHomotopy_IG
  let HRQ := HomRep RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R)
  let pushToIG : (Fin v_dim → FreeInv R0) → IG HRQ := fun T =>
    thetaIG RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R)
      (fun k => freeInvIGToIGQ R ⟨ι0 (T k).1, fun u => by rw [← hι0_act, (T k).2 u]⟩)
  have hpush_zero : pushToIG HR0Inv.zero = (IGRep HRQ).zero := by
    apply igExt; intro q; funext k
    change linEval (restrictQ R) (fun j => (ι0 R0.zero).1 ((sdInclQ α).fn q)) (RV.act (Q.inv q) (stdBasis F v_dim k)) = R.zero
    rw [hι0_zero]
    exact finSum_gr_zero (restrictQ R) _ (fun j => gr_smul_zero (restrictQ R) _)
  have hpush_add : ∀ T₁ T₂, pushToIG (HR0Inv.add T₁ T₂) = (IGRep HRQ).add (pushToIG T₁) (pushToIG T₂) := by
    intro T₁ T₂; apply igExt; intro q; funext k
    change linEval (restrictQ R) (fun j => (ι0 (R0.add (T₁ j).1 (T₂ j).1)).1 ((sdInclQ α).fn q)) _ =
      R.add (linEval (restrictQ R) (fun j => (ι0 (T₁ j).1).1 ((sdInclQ α).fn q)) _)
            (linEval (restrictQ R) (fun j => (ι0 (T₂ j).1).1 ((sdInclQ α).fn q)) _)
    dsimp only [linEval, restrictQ, restrictHom]; rw [← finSum_gr_add R]
    apply finSum_congr; intro j; rw [hι0_add]; exact R.smul_add _ _ _
  have hpush_neg : ∀ T, pushToIG (HR0Inv.neg T) = (IGRep HRQ).neg (pushToIG T) := by
    intro T; apply igExt; intro q; funext k
    change linEval (restrictQ R) (fun j => (ι0 (R0.neg (T j).1)).1 ((sdInclQ α).fn q)) _ =
      R.neg (linEval (restrictQ R) (fun j => (ι0 (T j).1).1 ((sdInclQ α).fn q)) _)
    dsimp only [linEval, restrictQ, restrictHom]; rw [finSum_gr_neg R]
    apply finSum_congr; intro j; rw [hι0_neg]; exact gr_smul_neg R _ _
  have hpush_smul : ∀ s T, pushToIG (HR0Inv.smul s T) = (IGRep HRQ).smul s (pushToIG T) := by
    intro s T; apply igExt; intro q; funext k
    change linEval (restrictQ R) (fun j => (ι0 (R0.smul s (T j).1)).1 ((sdInclQ α).fn q)) _ =
      R.smul s (linEval (restrictQ R) (fun j => (ι0 (T j).1).1 ((sdInclQ α).fn q)) _)
    dsimp only [linEval, restrictQ, restrictHom]
    rw [finSum_hom R.zero R.add R.zero R.add (R.smul s) (gr_smul_zero R s) (R.smul_add s)]
    apply finSum_congr; intro j; rw [hι0_smul]; change R.smul _ (R.smul s _) = R.smul s (R.smul _ _)
    rw [← R.mul_smul, ← R.mul_smul, F.mul_comm]
  have hpush_act : ∀ q₀ T, pushToIG (HR0Inv.act q₀ T) = (IGRep HRQ).act q₀ (pushToIG T) := by
    intro q₀ T
    dsimp only [pushToIG]
    rw [← thetaIG_equiv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R)]
    congr 1; funext k; apply igExt; intro q
    change (ι0 (R0.act ((sdInclQ α).fn q₀) (linEval (FreeInvRep R0) T (RV.act (Q.inv q₀) (stdBasis F v_dim k))).1)).1 ((sdInclQ α).fn q) =
      (linEval (IGRep (restrictQ R)) (fun j => freeInvIGToIGQ R ⟨ι0 (T j).1, _⟩) (RV.act (Q.inv q₀) (stdBasis F v_dim k))).1 (Q.mul q q₀)
    rw [hι0_act]
    change (ι0 (linEval (FreeInvRep R0) T (RV.act (Q.inv q₀) (stdBasis F v_dim k))).1).1 (G.mul ((sdInclQ α).fn q) ((sdInclQ α).fn q₀)) = _
    rw [← (sdInclQ α).map_mul]
    have hl1 : (linEval (FreeInvRep R0) T (RV.act (Q.inv q₀) (stdBasis F v_dim k))).1 =
        linEval (restrictQ R0) (fun j => (T j).1) (RV.act (Q.inv q₀) (stdBasis F v_dim k)) :=
      finSum_hom (FreeInvRep R0).zero (FreeInvRep R0).add R0.zero R0.add Subtype.val rfl (fun _ _ => rfl) _
    rw [hl1]
    dsimp only [linEval]
    rw [finSum_hom (restrictQ R0).zero (restrictQ R0).add (IGRep R).zero (IGRep R).add ι0 hι0_zero hι0_add,
        finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun φ => φ.1 ((sdInclQ α).fn (Q.mul q q₀))) rfl (fun _ _ => rfl),
        finSum_hom (IGRep (restrictQ R)).zero (IGRep (restrictQ R)).add R.zero R.add (fun φ => φ.1 (Q.mul q q₀)) rfl (fun _ _ => rfl)]
    apply finSum_congr; intro j; exact congrArg (fun φ : IG R => φ.1 ((sdInclQ α).fn (Q.mul q q₀))) (hι0_smul _ _)
  let g' : Cochain Q (IG HRQ) 2 := fun x => pushToIG (g x)
  have hg'_alg : IsAlgCochain (IGRep HRQ) 2 g' :=
    isAlgCochain_map HR0Inv (IGRep HRQ) pushToIG hpush_zero hpush_add hpush_smul hgAlg
  have hg'_coc : IsCocycle (IGRep HRQ) 2 g' := fun x => by
    rw [← coboundary_map HR0Inv (IGRep HRQ) pushToIG hpush_zero hpush_add hpush_neg hpush_act 2 g x, hgCoc x, hpush_zero]
  rcases algHomotopy_IG HRQ 1 g' hg'_alg hg'_coc with ⟨γ1', hγ1'Alg, hγ1'⟩
  rcases hγ1'Alg with ⟨s, Φ, h_rep, _, hγ1'_eq⟩
  let u_ak : Fin s → Fin v_dim → FreeInv (IGRep R) := fun a k =>
    igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) (Φ a) k)
  -- Embed both b (from M_0) and all u_ak into a single finite-dim G-invariant M_1 ⊆ I_G(L)
  let allVecs : Fin (d + s * v_dim) → IG R := fun idx =>
    if h : idx.1 < d then b ⟨idx.1, h⟩
    else (u_ak (@finDiv s v_dim ⟨idx.1 - d, by omega⟩) (@finMod s v_dim ⟨idx.1 - d, by omega⟩)).1
  rcases locallyFinite_fin_span (IGRep R) (IGRep_locallyFinite R) (d + s * v_dim) allVecs with
    ⟨d1, b1, mat1, cv1, hind1, hcv1, hmat1⟩
  let R1 : GRep F G (Fin d1 → K) := SubspaceGRep (IGRep R) b1 mat1 hind1 hmat1
  let ι1 : (Fin d1 → K) → IG R := subspaceEmbed (IGRep R) b1
  have hι1_inj : ∀ {x y}, ι1 x = ι1 y → x = y := fun h => subspaceEmbed_inj (IGRep R) b1 hind1 h
  have hι1_zero : ι1 R1.zero = (IGRep R).zero := finSum_gr_zero (IGRep R) _ (fun j => gr_zero_smul (IGRep R) (b1 j))
  have hι1_add : ∀ x y, ι1 (R1.add x y) = (IGRep R).add (ι1 x) (ι1 y) := fun x y => by
    dsimp only [ι1, subspaceEmbed]; rw [← finSum_gr_add (IGRep R)]
    apply finSum_congr; intro j; exact (IGRep R).add_smul _ _ _
  have hι1_neg : ∀ x, ι1 (R1.neg x) = (IGRep R).neg (ι1 x) := fun x => by
    dsimp only [ι1, subspaceEmbed]; rw [finSum_gr_neg (IGRep R)]
    apply finSum_congr; intro j; exact gr_neg_smul (IGRep R) (x j) (b1 j)
  have hι1_smul : ∀ sc x, ι1 (R1.smul sc x) = (IGRep R).smul sc (ι1 x) := fun sc x => by
    dsimp only [ι1, subspaceEmbed]
    rw [finSum_hom (IGRep R).zero (IGRep R).add (IGRep R).zero (IGRep R).add ((IGRep R).smul sc)
      (gr_smul_zero (IGRep R) sc) ((IGRep R).smul_add sc)]
    apply finSum_congr; intro j; exact (IGRep R).mul_smul _ _ _
  have hι1_act : ∀ g x, ι1 (R1.act g x) = (IGRep R).act g (ι1 x) :=
    subspaceEmbed_equiv (IGRep R) b1 mat1 hind1 hmat1
  let j0 : (Fin d → K) → (Fin d1 → K) := fun x =>
    finSum R1.zero R1.add (fun i : Fin d => R1.smul (x i) (cv1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right d (s * v_dim))⟩))
  have hι1_j0 : ∀ x, ι1 (j0 x) = ι0 x := fun x => by
    dsimp only [j0, ι0, subspaceEmbed]
    rw [finSum_hom R1.zero R1.add (IGRep R).zero (IGRep R).add ι1 hι1_zero hι1_add]
    apply finSum_congr; intro i
    rw [hι1_smul]
    congr 1
    have h1 := hcv1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right d (s * v_dim))⟩
    simp only [allVecs, i.2, dite_true] at h1
    exact h1.symm
  have hj0_zero : j0 R0.zero = R1.zero := hι1_inj (by rw [hι1_j0, hι0_zero, hι1_zero])
  have hj0_add : ∀ x y, j0 (R0.add x y) = R1.add (j0 x) (j0 y) := fun x y =>
    hι1_inj (by rw [hι1_j0, hι0_add, hι1_add, hι1_j0, hι1_j0])
  have hj0_neg : ∀ x, j0 (R0.neg x) = R1.neg (j0 x) := fun x =>
    hι1_inj (by rw [hι1_j0, hι0_neg, hι1_neg, hι1_j0])
  have hj0_smul : ∀ sc x, j0 (R0.smul sc x) = R1.smul sc (j0 x) := fun sc x =>
    hι1_inj (by rw [hι1_j0, hι0_smul, hι1_smul, hι1_j0])
  have hj0_act : ∀ g x, j0 (R0.act g x) = R1.act g (j0 x) := fun g x =>
    hι1_inj (by rw [hι1_j0, hι0_act, hι1_act, hι1_j0])
  let u1 : Fin s → Fin v_dim → (Fin d1 → K) := fun a k =>
    cv1 ⟨d + (a.1 * v_dim + k.1), by
      have hlt : a.1 * v_dim + k.1 < s * v_dim := by
        have h1 : (a.1 + 1) * v_dim ≤ s * v_dim := Nat.mul_le_mul_right v_dim a.2
        have h2 : a.1 * v_dim + k.1 < a.1 * v_dim + v_dim := Nat.add_lt_add_left k.2 _
        rw [Nat.succ_mul] at h1; omega
      omega⟩
  have hι1_u1 : ∀ a k, ι1 (u1 a k) = (u_ak a k).1 := fun a k => by
    have hlt : a.1 * v_dim + k.1 < s * v_dim := by
      have h1 : (a.1 + 1) * v_dim ≤ s * v_dim := Nat.mul_le_mul_right v_dim a.2
      have h2 : a.1 * v_dim + k.1 < a.1 * v_dim + v_dim := Nat.add_lt_add_left k.2 _
      rw [Nat.succ_mul] at h1; omega
    have h1 := (hcv1 ⟨d + (a.1 * v_dim + k.1), by omega⟩).symm
    have hnot : ¬ (d + (a.1 * v_dim + k.1) < d) := by omega
    have hsub : d + (a.1 * v_dim + k.1) - d = a.1 * v_dim + k.1 := Nat.add_sub_cancel_left d _
    have hv_pos : 0 < v_dim := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
    have hdiv : (a.1 * v_dim + k.1) / v_dim = a.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hv_pos, Nat.div_eq_of_lt k.2, Nat.zero_add]
    have hmod : (a.1 * v_dim + k.1) % v_dim = k.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    dsimp only [u1, ι1, subspaceEmbed]
    rw [h1]; dsimp only [allVecs]; simp only [hnot, dite_false]
    congr 1
    congr 1
    · exact Fin.ext (by dsimp only [finDiv]; rw [hsub, hdiv])
    · exact Fin.ext (by dsimp only [finMod]; rw [hsub, hmod])
  let γ1_1 : Q.car → Fin v_dim → (Fin d1 → K) := fun q k =>
    finSum R1.zero R1.add (fun a => R1.smul (h_rep a ⟨0, Nat.zero_lt_one⟩ q) (u1 a k))
  let γ1 : Q.car → Fin v_dim → (Fin d1 → K) := fun q k =>
    R1.add (j0 (γ0 (fun _ => q) k).1) (γ1_1 q k)
  have hγ1_freeInv : ∀ q k u, R1.act ((sdInclN α).fn u) (γ1 q k) = γ1 q k := fun q k u => by
    apply hι1_inj
    rw [hι1_act, hι1_add, (IGRep R).act_add, hι1_j0, ← hι0_act, (γ0 (fun _ => q) k).2 u, ← hι1_j0]
    congr 1
    dsimp only [γ1_1]
    rw [finSum_hom R1.zero R1.add (IGRep R).zero (IGRep R).add ι1 hι1_zero hι1_add,
        finSum_hom (IGRep R).zero (IGRep R).add (IGRep R).zero (IGRep R).add ((IGRep R).act _) (gr_act_zero (IGRep R) _) ((IGRep R).act_add _)]
    apply finSum_congr; intro a
    rw [hι1_smul, (IGRep R).act_smul, hι1_u1, (u_ak a k).2 u]
  have hι1_γ1_1 : ∀ q k, ι1 (γ1_1 q k) =
      (igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) (γ1' (fun _ => q)) k)).1 := by
    intro q k
    dsimp only [γ1_1]
    rw [finSum_hom R1.zero R1.add (IGRep R).zero (IGRep R).add ι1 hι1_zero hι1_add]
    have hq_eq : γ1' (fun _ => q) =
        finSum (IGRep HRQ).zero (IGRep HRQ).add (fun a => (IGRep HRQ).smul (h_rep a ⟨0, Nat.zero_lt_one⟩ q) (Φ a)) := by
      have h := hγ1'_eq (fun _ => q)
      rw [h]; apply finSum_congr; intro a
      have hp : finProd F.one F.mul (fun r : Fin 1 => h_rep a r q) = h_rep a ⟨0, Nat.zero_lt_one⟩ q := by
        simp [finProd, F.one_mul]
      rw [hp]
    rw [hq_eq]
    apply igExt; intro x
    rw [finSum_hom (IGRep R).zero (IGRep R).add R.zero R.add (fun φ => φ.1 x) rfl (fun _ _ => rfl)]
    change finSum R.zero R.add (fun a => (ι1 (R1.smul (h_rep a ⟨0, Nat.zero_lt_one⟩ q) (u1 a k))).1 x) =
      linEval (restrictQ R) ((finSum (IGRep HRQ).zero (IGRep HRQ).add
        (fun a => (IGRep HRQ).smul (h_rep a ⟨0, Nat.zero_lt_one⟩ q) (Φ a))).1 x.2) (RV.act x.2 (stdBasis F v_dim k))
    have hpull : ∀ (f : Fin s → IG HRQ),
        linEval (restrictQ R) ((finSum (IGRep HRQ).zero (IGRep HRQ).add f).1 x.2) (RV.act x.2 (stdBasis F v_dim k)) =
        finSum R.zero R.add (fun a => linEval (restrictQ R) ((f a).1 x.2) (RV.act x.2 (stdBasis F v_dim k))) := by
      intro f
      dsimp only [linEval]
      have h1 : ∀ j, (finSum (IGRep HRQ).zero (IGRep HRQ).add f).1 x.2 j =
          finSum R.zero R.add (fun a => (f a).1 x.2 j) := fun j =>
        finSum_hom (IGRep HRQ).zero (IGRep HRQ).add R.zero R.add (fun φ => φ.1 x.2 j) rfl (fun _ _ => rfl) f
      calc finSum R.zero R.add (fun j => R.smul (RV.act x.2 (stdBasis F v_dim k) j) ((finSum (IGRep HRQ).zero (IGRep HRQ).add f).1 x.2 j))
          = finSum R.zero R.add (fun j => finSum R.zero R.add (fun a => R.smul (RV.act x.2 (stdBasis F v_dim k) j) ((f a).1 x.2 j))) := by
              apply finSum_congr; intro j; rw [h1 j]
              exact finSum_hom R.zero R.add R.zero R.add (R.smul _) (gr_smul_zero R _) (R.smul_add _) _
        _ = finSum R.zero R.add (fun a => finSum R.zero R.add (fun j => R.smul (RV.act x.2 (stdBasis F v_dim k) j) ((f a).1 x.2 j))) :=
              finSum_gr_swap R _
    rw [hpull]
    apply finSum_congr; intro a
    rw [hι1_smul, hι1_u1]
    change R.smul (h_rep a ⟨0, Nat.zero_lt_one⟩ q) (linEval (restrictQ R) ((Φ a).1 x.2) (RV.act x.2 (stdBasis F v_dim k))) =
      linEval (restrictQ R) (fun j => R.smul (h_rep a ⟨0, Nat.zero_lt_one⟩ q) ((Φ a).1 x.2 j)) (RV.act x.2 (stdBasis F v_dim k))
    dsimp only [linEval, restrictQ, restrictHom]
    rw [finSum_hom R.zero R.add R.zero R.add (R.smul _) (gr_smul_zero R _) (R.smul_add _)]
    apply finSum_congr; intro j; rw [← R.mul_smul, ← R.mul_smul, F.mul_comm]
  let HR1 := HomRep RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R1)
  have hγ1_cob : ∀ (x : Fin 2 → Q.car) (k : Fin v_dim),
      coboundary HR1 1 (fun y => γ1 (y ⟨0, Nat.zero_lt_one⟩)) x k = j0 (ηRaw x k) := by
    intro x k
    apply hι1_inj
    rw [hι1_j0]
    let HRIG := HomRep RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (FreeInvRep (IGRep R))
    have hcob_ι1 : ∀ (f : Cochain Q (Fin v_dim → Fin d1 → K) 1)
        (hf_inv : ∀ y j u, R1.act ((sdInclN α).fn u) (f y j) = f y j),
        ι1 (coboundary HR1 1 f x k) =
        (coboundary HRIG 1 (fun y j => ⟨ι1 (f y j), fun u => by rw [← hι1_act, hf_inv y j u]⟩) x k).1 := by
      intro f hf_inv
      let q₁ := x ⟨0, Nat.zero_lt_succ 1⟩
      let q₂ := x ⟨1, Nat.lt_succ_self 1⟩
      have hx : x = fun i => if i.1 = 0 then q₁ else q₂ :=
        funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => rfl)
      let fIG : Cochain Q (Fin v_dim → FreeInv (IGRep R)) 1 := fun y j => ⟨ι1 (f y j), fun u => by rw [← hι1_act, hf_inv y j u]⟩
      change ι1 (coboundary HR1 1 f x k) = (coboundary HRIG 1 fIG x k).1
      rw [hx, coboundary_deg1_eq HR1 f q₁ q₂, coboundary_deg1_eq HRIG fIG q₁ q₂]
      change ι1 (R1.add (R1.add (HR1.act q₁ (f (fun _ => q₂)) k) (R1.neg (f (fun _ => Q.mul q₁ q₂) k))) (f (fun _ => q₁) k)) =
        (IGRep R).add ((IGRep R).add ((HRIG.act q₁ (fun j => ⟨ι1 (f (fun _ => q₂) j), _⟩) k).1)
          ((IGRep R).neg (ι1 (f (fun _ => Q.mul q₁ q₂) k)))) (ι1 (f (fun _ => q₁) k))
      rw [hι1_add, hι1_add, hι1_neg]
      congr 2
      change ι1 (R1.act ((sdInclQ α).fn q₁) (linEval (restrictQ R1) (f (fun _ => q₂)) (RV.act (Q.inv q₁) (stdBasis F v_dim k)))) =
        (IGRep R).act ((sdInclQ α).fn q₁) (linEval (FreeInvRep (IGRep R)) (fun j => ⟨ι1 (f (fun _ => q₂) j), _⟩)
          (RV.act (Q.inv q₁) (stdBasis F v_dim k))).1
      rw [hι1_act]; congr 1
      dsimp only [linEval]
      rw [finSum_hom (restrictQ R1).zero (restrictQ R1).add (IGRep R).zero (IGRep R).add ι1 hι1_zero hι1_add,
          finSum_hom (FreeInvRep (IGRep R)).zero (FreeInvRep (IGRep R)).add (IGRep R).zero (IGRep R).add Subtype.val rfl (fun _ _ => rfl)]
      apply finSum_congr; intro j; exact hι1_smul _ _
    have hsplit : coboundary HR1 1 (fun y => γ1 (y ⟨0, Nat.zero_lt_one⟩)) x k =
        R1.add (coboundary HR1 1 (fun y j => j0 (γ0 y j).1) x k)
               (coboundary HR1 1 (fun y => γ1_1 (y ⟨0, Nat.zero_lt_one⟩)) x k) := by
      have h1 : (fun y => γ1 (y ⟨0, Nat.zero_lt_one⟩)) =
          cochainAdd HR1 (fun y j => j0 (γ0 y j).1) (fun y => γ1_1 (y ⟨0, Nat.zero_lt_one⟩)) := by
        funext y j; dsimp only [γ1, cochainAdd]
        have hy : y = fun _ => y ⟨0, Nat.zero_lt_one⟩ := funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl)
        exact congrArg (fun z => R1.add (j0 (γ0 z j).1) (γ1_1 (y ⟨0, Nat.zero_lt_one⟩) j)) hy.symm
      rw [h1]; exact congrFun (coboundary_add HR1 1 _ _ x) k
    rw [hsplit, hι1_add]
    have hpart1 : ι1 (coboundary HR1 1 (fun y j => j0 (γ0 y j).1) x k) =
        (IGRep R).add (ι0 (ηRaw x k)) ((IGRep R).neg (ι0 (g x k).1)) := by
      have hmap : coboundary HR1 1 (fun y j => j0 (γ0 y j).1) x k =
          j0 (coboundary HR0Inv 1 γ0 x k).1 := by
        have h := coboundary_map HR0Inv HR1 (fun T j => j0 (T j).1)
          (funext (fun _ => hj0_zero)) (fun _ _ => funext (fun _ => hj0_add _ _))
          (fun _ => funext (fun _ => hj0_neg _))
          (fun q T => funext (fun j => by
            change j0 (R0.act ((sdInclQ α).fn q) (linEval (FreeInvRep R0) T (RV.act (Q.inv q) (stdBasis F v_dim j))).1) =
              R1.act ((sdInclQ α).fn q) (linEval (restrictQ R1) (fun l => j0 (T l).1) (RV.act (Q.inv q) (stdBasis F v_dim j)))
            rw [hj0_act]; congr 1
            have hl : (linEval (FreeInvRep R0) T (RV.act (Q.inv q) (stdBasis F v_dim j))).1 =
                linEval (restrictQ R0) (fun l => (T l).1) (RV.act (Q.inv q) (stdBasis F v_dim j)) :=
              finSum_hom (FreeInvRep R0).zero (FreeInvRep R0).add R0.zero R0.add Subtype.val rfl (fun _ _ => rfl) _
            rw [hl]; dsimp only [linEval, restrictQ, restrictHom]
            rw [finSum_hom R0.zero R0.add R1.zero R1.add j0 hj0_zero hj0_add]
            apply finSum_congr; intro l; exact hj0_smul _ _)) 1 γ0 x
        exact (congrFun h k).symm
      rw [hmap, hγ0 x, hι1_j0]
      change ι0 (R0.add (ηRaw x k) (R0.neg (g x k).1)) = _
      rw [hι0_add, hι0_neg]
    have hpart2 : ι1 (coboundary HR1 1 (fun y => γ1_1 (y ⟨0, Nat.zero_lt_one⟩)) x k) = ι0 (g x k).1 := by
      have hinv1 : ∀ (y : Fin 1 → Q.car) j u, R1.act ((sdInclN α).fn u) (γ1_1 (y ⟨0, Nat.zero_lt_one⟩) j) = γ1_1 (y ⟨0, Nat.zero_lt_one⟩) j := by
        intro y j u; apply hι1_inj
        rw [hι1_act, hι1_γ1_1]
        exact (igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) (γ1' (fun _ => y ⟨0, Nat.zero_lt_one⟩)) j)).2 u
      rw [hcob_ι1 (fun y => γ1_1 (y ⟨0, Nat.zero_lt_one⟩)) hinv1]
      have hpull_map := coboundary_map (IGRep HRQ) HRIG
        (fun Φ j => igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) Φ j))
        (funext (fun _ => Subtype.ext (igExt (fun _ => finSum_gr_zero R _ (fun _ => gr_smul_zero R _)))))
        (fun Φ₁ Φ₂ => funext (fun j => Subtype.ext (igExt (fun z => by
          change linEval (restrictQ R) (fun l => R.add (Φ₁.1 z.2 l) (Φ₂.1 z.2 l)) _ =
            R.add (linEval (restrictQ R) (Φ₁.1 z.2) _) (linEval (restrictQ R) (Φ₂.1 z.2) _)
          dsimp only [linEval, restrictQ, restrictHom]; rw [← finSum_gr_add R]; apply finSum_congr; intro l; exact R.smul_add _ _ _))))
        (fun Φ => funext (fun j => Subtype.ext (igExt (fun z => by
          change linEval (restrictQ R) (fun l => R.neg (Φ.1 z.2 l)) _ =
            R.neg (linEval (restrictQ R) (Φ.1 z.2) _)
          dsimp only [linEval, restrictQ, restrictHom]; rw [finSum_gr_neg R]; apply finSum_congr; intro l; exact gr_smul_neg R _ _))))
        (fun q Φ => funext (fun j => Subtype.ext (igExt (fun z => by
          have heq := congrFun (thetaIGInv_equiv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) q Φ) j
          have hz := congrArg (fun φ : IG (restrictQ R) => φ.1 z.2) heq
          change (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) ((IGRep HRQ).act q Φ) j).1 z.2 =
            (linEval (FreeInvRep (IGRep R)) (fun l => igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) Φ l))
              (RV.act (Q.inv q) (stdBasis F v_dim j))).1.1 (G.mul z ((sdInclQ α).fn q))
          rw [hz]
          change (linEval (IGRep (restrictQ R)) (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) Φ)
            (RV.act (Q.inv q) (stdBasis F v_dim j))).1 (Q.mul z.2 q) = _
          dsimp only [linEval]
          rw [finSum_hom (IGRep (restrictQ R)).zero (IGRep (restrictQ R)).add R.zero R.add (fun φ => φ.1 (Q.mul z.2 q)) rfl (fun _ _ => rfl),
              finSum_hom (FreeInvRep (IGRep R)).zero (FreeInvRep (IGRep R)).add R.zero R.add (fun φ => φ.1.1 (G.mul z ((sdInclQ α).fn q))) rfl (fun _ _ => rfl)]
          apply finSum_congr; intro l; rfl))))
        1 γ1' x
      have hfn_eq : (fun y j => (⟨ι1 (γ1_1 (y ⟨0, Nat.zero_lt_one⟩) j), fun u => by rw [← hι1_act, hinv1 y j u]⟩ : FreeInv (IGRep R))) =
          (fun y j => igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) (γ1' y) j)) := by
        funext y j; apply Subtype.ext
        have hy : y = fun _ => y ⟨0, Nat.zero_lt_one⟩ := funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl)
        change ι1 (γ1_1 (y ⟨0, Nat.zero_lt_one⟩) j) = (igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) (γ1' y) j)).1
        rw [hι1_γ1_1]
        exact congrArg (fun z => (igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) (γ1' z) j)).1) hy.symm
      rw [hfn_eq]
      have h1 := congrArg (fun T : Fin v_dim → FreeInv (IGRep R) => (T k).1) hpull_map.symm
      rw [h1, hγ1' x]
      change (igQToFreeInvIG R (thetaIGInv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R) (pushToIG (g x)) k)).1 = ι0 (g x k).1
      rw [thetaIGInv_left_inv RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R)]
      exact congrArg Subtype.val (igQToFreeInvIG_left_inv R ⟨ι0 (g x k).1, fun u => by rw [← hι0_act, (g x k).2 u]⟩)
    rw [hpart1, hpart2, (IGRep R).add_assoc, gr_neg_add, gr_add_zero]
  -- Step E: Build finite-dim G-extension E = M_1 × V and G-equivariant Ψ : E → I_G(L)
  let B : Q.car → (Fin v_dim → K) → (Fin d1 → K) := fun q v =>
    R1.add (j0 (β q v)) (R1.neg (linEval (restrictQ R1) (γ1 q) (RV.act q v)))
  have hB_add : ∀ q v₁ v₂, B q (RV.add v₁ v₂) = R1.add (B q v₁) (B q v₂) := fun q v₁ v₂ => by
    dsimp only [B]
    rw [hβ_add, hj0_add, RV.act_add, linEval_add_vec]
    dsimp only [restrictQ, restrictHom]
    rw [gr_neg_add_distrib, R1.add_assoc, ← R1.add_assoc (j0 (β q v₂)), R1.add_comm (j0 (β q v₂)) (R1.neg _),
        R1.add_assoc (R1.neg _), ← R1.add_assoc]
  have hB_smul : ∀ q sc v, B q (RV.smul sc v) = R1.smul sc (B q v) := fun q sc v => by
    dsimp only [B]
    rw [hβ_smul, hj0_smul, RV.act_smul, linEval_smul_vec]
    dsimp only [restrictQ, restrictHom]
    rw [← gr_smul_neg R1, R1.smul_add]
  have hB_mul : ∀ q₁ q₂ v, B (Q.mul q₁ q₂) v =
      R1.add (R1.act ((sdInclQ α).fn q₁) (B q₂ v)) (B q₁ (RV.act q₂ v)) := by
    intro q₁ q₂ v
    let v' := RV.act (Q.mul q₁ q₂) v
    have hv' : RV.act (Q.inv (Q.mul q₁ q₂)) v' = v := by
      dsimp only [v']; rw [← RV.act_mul, Q.inv_mul, RV.act_one]
    let γ1C : Cochain Q (Fin v_dim → Fin d1 → K) 1 := fun y => γ1 (y ⟨0, Nat.zero_lt_one⟩)
    have hcob_v : linEval (restrictQ R1) (coboundary HR1 1 γ1C
        (fun i => if i.1 = 0 then q₁ else q₂)) v' =
        linEval (restrictQ R1) (fun k => j0 (ηRaw (fun i => if i.1 = 0 then q₁ else q₂) k)) v' := by
      congr 1; funext k; exact hγ1_cob _ k
    have hlin_add : ∀ T₁ T₂ : Fin v_dim → Fin d1 → K,
        linEval (restrictQ R1) (HR1.add T₁ T₂) v' = R1.add (linEval (restrictQ R1) T₁ v') (linEval (restrictQ R1) T₂ v') := by
      intro T₁ T₂; dsimp only [linEval, restrictQ, restrictHom]; rw [← finSum_gr_add R1]
      apply finSum_congr; intro k; exact R1.smul_add _ _ _
    have hlin_neg : ∀ T : Fin v_dim → Fin d1 → K,
        linEval (restrictQ R1) (HR1.neg T) v' = R1.neg (linEval (restrictQ R1) T v') := by
      intro T; dsimp only [linEval, restrictQ, restrictHom]; rw [finSum_gr_neg R1]
      apply finSum_congr; intro k; exact gr_smul_neg R1 _ _
    rw [coboundary_deg1_eq HR1 γ1C q₁ q₂, hlin_add, hlin_add, hlin_neg,
        homRep_eval_act RV rfl (fun _ _ => rfl) (fun _ _ => rfl) (restrictQ R1)] at hcob_v
    have hq1_v' : RV.act (Q.inv q₁) v' = RV.act q₂ v := by
      dsimp only [v']; rw [← RV.act_mul, ← Q.mul_assoc, Q.inv_mul, Q.one_mul]
    rw [hq1_v'] at hcob_v
    have hrhs : linEval (restrictQ R1) (fun k => j0 (ηRaw (fun i => if i.1 = 0 then q₁ else q₂) k)) v' =
        j0 (linEval (restrictQ R0) (ηRaw (fun i => if i.1 = 0 then q₁ else q₂)) v') := by
      dsimp only [linEval, restrictQ, restrictHom]
      rw [finSum_hom R0.zero R0.add R1.zero R1.add j0 hj0_zero hj0_add]
      apply finSum_congr; intro k; exact (hj0_smul _ _).symm
    rw [hrhs, hη_eval, hv', hj0_add, hj0_add, hj0_neg, hj0_act] at hcob_v
    have hdiff := (gr_sub_eq_zero_iff R1 _ _).mpr hcob_v.symm
    dsimp only [B, v']
    rw [R1.act_add, gr_act_neg]
    have hre : R1.add (R1.add (R1.act ((sdInclQ α).fn q₁) (j0 (β q₂ v))) (R1.neg (R1.act ((sdInclQ α).fn q₁) (linEval (restrictQ R1) (γ1 q₂) (RV.act q₂ v)))))
        (R1.add (j0 (β q₁ (RV.act q₂ v))) (R1.neg (linEval (restrictQ R1) (γ1 q₁) (RV.act q₁ (RV.act q₂ v))))) =
        R1.add (j0 (β (Q.mul q₁ q₂) v)) (R1.neg (linEval (restrictQ R1) (γ1 (Q.mul q₁ q₂)) (RV.act (Q.mul q₁ q₂) v))) := by
      apply (gr_sub_eq_zero_iff R1 _ _).mp
      dsimp only [v', γ1C, restrictQ, restrictHom] at hdiff
      rw [RV.act_mul]; rw [RV.act_mul] at hdiff
      let a1 := R1.act ((sdInclQ α).fn q₁) (j0 (β q₂ v))
      let a2 := j0 (β (Q.mul q₁ q₂) v)
      let a3 := j0 (β q₁ (RV.act q₂ v))
      let b1 := R1.act ((sdInclQ α).fn q₁) (linEval (restrictQ R1) (γ1 q₂) (RV.act q₂ v))
      let b2 := linEval (restrictQ R1) (γ1 (Q.mul q₁ q₂)) (RV.act q₁ (RV.act q₂ v))
      let b3 := linEval (restrictQ R1) (γ1 q₁) (RV.act q₁ (RV.act q₂ v))
      change R1.add (R1.add (R1.add a1 (R1.neg b1)) (R1.add a3 (R1.neg b3))) (R1.neg (R1.add a2 (R1.neg b2))) = R1.zero
      change R1.add (R1.add (R1.add a1 (R1.neg a2)) a3) (R1.neg (R1.add (R1.add b1 (R1.neg b2)) b3)) = R1.zero at hdiff
      rw [gr_neg_add_distrib, gr_neg_neg]
      rw [gr_neg_add_distrib, gr_neg_add_distrib, gr_neg_neg] at hdiff
      have hsame : R1.add (R1.add (R1.add a1 (R1.neg b1)) (R1.add a3 (R1.neg b3))) (R1.add (R1.neg a2) b2) =
          R1.add (R1.add (R1.add a1 (R1.neg a2)) a3) (R1.add (R1.add (R1.neg b1) b2) (R1.neg b3)) := by
        calc R1.add (R1.add (R1.add a1 (R1.neg b1)) (R1.add a3 (R1.neg b3))) (R1.add (R1.neg a2) b2)
            = R1.add (R1.add (R1.add a1 a3) (R1.add (R1.neg b1) (R1.neg b3))) (R1.add (R1.neg a2) b2) := by
                congr 1; rw [R1.add_assoc, ← R1.add_assoc (R1.neg b1), R1.add_comm (R1.neg b1) a3, R1.add_assoc a3, ← R1.add_assoc]
          _ = R1.add (R1.add (R1.add a1 a3) (R1.neg a2)) (R1.add (R1.add (R1.neg b1) (R1.neg b3)) b2) := by
                rw [R1.add_assoc, ← R1.add_assoc (R1.add (R1.neg b1) (R1.neg b3)),
                    R1.add_comm (R1.add (R1.neg b1) (R1.neg b3)) (R1.neg a2),
                    R1.add_assoc (R1.neg a2), ← R1.add_assoc]
          _ = R1.add (R1.add (R1.add a1 (R1.neg a2)) a3) (R1.add (R1.add (R1.neg b1) b2) (R1.neg b3)) := by
                congr 1
                · rw [R1.add_assoc, R1.add_comm a3 (R1.neg a2), ← R1.add_assoc]
                · rw [R1.add_assoc, R1.add_comm (R1.neg b3) b2, ← R1.add_assoc]
      rw [hsame]; exact hdiff
    exact hre.symm
  have hB_one : ∀ v, B Q.one v = R1.zero := fun v => by
    have h := hB_mul Q.one Q.one v
    rw [Q.one_mul, RV.act_one] at h
    change B Q.one v = R1.add (R1.act G.one (B Q.one v)) (B Q.one v) at h
    rw [R1.act_one] at h
    have h0 := congrArg (fun z => R1.add z (R1.neg (B Q.one v))) h
    rw [R1.add_neg, R1.add_assoc, R1.add_neg, gr_add_zero] at h0
    exact h0.symm
  let D : (FreeGrp r).car → (Fin v_dim → K) → (Fin d1 → K) := fun u v =>
    j0 (freeDer (restrictFree R0) (σ v) u)
  have hD_add : ∀ u v₁ v₂, D u (RV.add v₁ v₂) = R1.add (D u v₁) (D u v₂) := fun u v₁ v₂ => by
    dsimp only [D]; rw [hσ_add, hfreeDer_add, hj0_add]
  have hD_smul : ∀ u sc v, D u (RV.smul sc v) = R1.smul sc (D u v) := fun u sc v => by
    dsimp only [D]; rw [hσ_smul, hfreeDer_smul, hj0_smul]
  have hD_mul : ∀ u₁ u₂ v, D ((FreeGrp r).mul u₁ u₂) v =
      R1.add (D u₁ v) (R1.act ((sdInclN α).fn u₁) (D u₂ v)) := fun u₁ u₂ v => by
    dsimp only [D]; rw [(freeDer_spec (restrictFree R0) (σ v)).2 u₁ u₂]; dsimp only [restrictFree, restrictHom]; rw [hj0_add, hj0_act]
  have hD_one : ∀ v, D (FreeGrp r).one v = R1.zero := fun v => by
    have h := hD_mul (FreeGrp r).one (FreeGrp r).one v
    rw [(FreeGrp r).one_mul] at h
    change D (FreeGrp r).one v = R1.add (D (FreeGrp r).one v) (R1.act G.one (D (FreeGrp r).one v)) at h
    rw [R1.act_one] at h
    have h0 := congrArg (fun z => R1.add z (R1.neg (D (FreeGrp r).one v))) h
    rw [R1.add_neg, R1.add_assoc, R1.add_neg, gr_add_zero] at h0
    exact h0.symm
  have hBD_conj : ∀ (u : (FreeGrp r).car) (q : Q.car) (v : Fin v_dim → K),
      R1.add (R1.act ((sdInclN α).fn u) (B q v)) (D u (RV.act q v)) =
      R1.add (B q v) (R1.act ((sdInclQ α).fn q) (D (α.act (Q.inv q) u) v)) := by
    intro u q v
    have hγ_inv : R1.act ((sdInclN α).fn u) (linEval (restrictQ R1) (γ1 q) (RV.act q v)) =
        linEval (restrictQ R1) (γ1 q) (RV.act q v) := by
      dsimp only [linEval, restrictQ, restrictHom]
      rw [finSum_hom R1.zero R1.add R1.zero R1.add (R1.act ((sdInclN α).fn u)) (gr_act_zero R1 _) (R1.act_add _)]
      apply finSum_congr; intro k; rw [R1.act_smul, hγ1_freeInv]
    have hsub_B : R1.add (R1.act ((sdInclN α).fn u) (B q v)) (R1.neg (B q v)) =
        R1.add (R1.act ((sdInclQ α).fn q) (D (α.act (Q.inv q) u) v)) (R1.neg (D u (RV.act q v))) := by
      have h1 : R1.add (R1.act ((sdInclN α).fn u) (B q v)) (R1.neg (B q v)) =
          j0 (freeDer (restrictFree R0) (d0 (β q v)) u) := by
        dsimp only [B]
        rw [R1.act_add, gr_act_neg, hγ_inv, gr_neg_add_distrib, gr_neg_neg, hfreeDer_d0, hj0_add, hj0_neg, hj0_act]
        let x1 := R1.act ((sdInclN α).fn u) (j0 (β q v))
        let x2 := j0 (β q v)
        let y := linEval (restrictQ R1) (γ1 q) (RV.act q v)
        calc R1.add (R1.add x1 (R1.neg y)) (R1.add (R1.neg x2) y)
            = R1.add (R1.add x1 (R1.neg x2)) (R1.add (R1.neg y) y) := by
                rw [R1.add_assoc, ← R1.add_assoc (R1.neg y), R1.add_comm (R1.neg y) (R1.neg x2),
                    R1.add_assoc (R1.neg x2), ← R1.add_assoc]
          _ = R1.add x1 (R1.neg x2) := by rw [gr_neg_add, gr_add_zero]
      rw [h1]
      have h2 : freeDer (restrictFree R0) (qActW q (σ v)) u =
          R0.add (freeDer (restrictFree R0) (d0 (β q v)) u) (freeDer (restrictFree R0) (σ (RV.act q v)) u) := by
        rw [hβ_spec q v, hfreeDer_add]
      rw [hfreeDer_qActW] at h2
      have h3 := congrArg (fun z => R0.add z (R0.neg (freeDer (restrictFree R0) (σ (RV.act q v)) u))) h2
      rw [R0.add_assoc, R0.add_neg, gr_add_zero] at h3
      rw [← h3, hj0_add, hj0_neg, hj0_act]
    have h4 := congrArg (fun z => R1.add (R1.add z (B q v)) (D u (RV.act q v))) hsub_B
    rw [R1.add_assoc (R1.act ((sdInclN α).fn u) (B q v)), gr_neg_add, gr_add_zero] at h4
    rw [h4, R1.add_assoc (R1.act ((sdInclQ α).fn q) _),
        R1.add_comm (R1.neg (D u (RV.act q v))) (B q v), ← R1.add_assoc,
        R1.add_assoc (R1.add (R1.act ((sdInclQ α).fn q) _) (B q v)), gr_neg_add, gr_add_zero, R1.add_comm]
  let RE : GRep F G ((Fin d1 → K) × (Fin v_dim → K)) := {
    zero := (R1.zero, RV.zero)
    add := fun a b => (R1.add a.1 b.1, RV.add a.2 b.2)
    neg := fun a => (R1.neg a.1, RV.neg a.2)
    smul := fun sc a => (R1.smul sc a.1, RV.smul sc a.2)
    act := fun g a =>
      (R1.add (R1.add (R1.act g a.1) (R1.act ((sdInclN α).fn g.1) (B g.2 a.2)))
              (D g.1 (RV.act g.2 a.2)),
       RV.act g.2 a.2)
    add_assoc := fun _ _ _ => Prod.ext (R1.add_assoc _ _ _) (RV.add_assoc _ _ _)
    zero_add := fun _ => Prod.ext (R1.zero_add _) (RV.zero_add _)
    add_comm := fun _ _ => Prod.ext (R1.add_comm _ _) (RV.add_comm _ _)
    add_neg := fun _ => Prod.ext (R1.add_neg _) (RV.add_neg _)
    smul_add := fun _ _ _ => Prod.ext (R1.smul_add _ _ _) (RV.smul_add _ _ _)
    add_smul := fun _ _ _ => Prod.ext (R1.add_smul _ _ _) (RV.add_smul _ _ _)
    mul_smul := fun _ _ _ => Prod.ext (R1.mul_smul _ _ _) (RV.mul_smul _ _ _)
    one_smul := fun _ => Prod.ext (R1.one_smul _) (RV.one_smul _)
    act_one := fun ⟨m, v⟩ => Prod.ext (by
      change R1.add (R1.add (R1.act G.one m) (R1.act ((sdInclN α).fn (FreeGrp r).one) (B Q.one v)))
        (D (FreeGrp r).one (RV.act Q.one v)) = m
      rw [R1.act_one, hB_one, gr_act_zero, gr_add_zero, hD_one, gr_add_zero]) (RV.act_one v)
    act_mul := fun ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ ⟨m, v⟩ => Prod.ext (by
      change R1.add (R1.add (R1.act (G.mul (u₁, q₁) (u₂, q₂)) m)
          (R1.act ((sdInclN α).fn ((FreeGrp r).mul u₁ (α.act q₁ u₂))) (B (Q.mul q₁ q₂) v)))
          (D ((FreeGrp r).mul u₁ (α.act q₁ u₂)) (RV.act (Q.mul q₁ q₂) v)) =
        R1.add (R1.add (R1.act (u₁, q₁) (R1.add (R1.add (R1.act (u₂, q₂) m) (R1.act ((sdInclN α).fn u₂) (B q₂ v))) (D u₂ (RV.act q₂ v))))
          (R1.act ((sdInclN α).fn u₁) (B q₁ (RV.act q₂ v))))
          (D u₁ (RV.act q₁ (RV.act q₂ v)))
      have hactm : R1.act (G.mul (u₁, q₁) (u₂, q₂)) m = R1.act (u₁, q₁) (R1.act (u₂, q₂) m) := R1.act_mul (u₁, q₁) (u₂, q₂) m
      rw [hactm, hB_mul, R1.act_add ((sdInclN α).fn _), R1.act_add ((u₁, q₁) : G.car), R1.act_add ((u₁, q₁) : G.car), hD_mul, RV.act_mul]
      have hpair1 : (u₁, q₁) = G.mul ((sdInclN α).fn u₁) ((sdInclQ α).fn q₁) := by
        apply Prod.ext
        · change u₁ = (FreeGrp r).mul u₁ (α.act Q.one (FreeGrp r).one)
          rw [α.act_one, (FreeGrp r).mul_one]
        · change q₁ = Q.mul Q.one q₁; rw [Q.one_mul]
      have hconj1 : G.mul (u₁, q₁) ((sdInclN α).fn u₂) =
          G.mul ((sdInclN α).fn ((FreeGrp r).mul u₁ (α.act q₁ u₂))) ((sdInclQ α).fn q₁) := by
        apply Prod.ext
        · change (FreeGrp r).mul u₁ (α.act q₁ u₂) = (FreeGrp r).mul ((FreeGrp r).mul u₁ (α.act q₁ u₂)) (α.act Q.one (FreeGrp r).one)
          rw [α.act_one, (FreeGrp r).mul_one]
        · change Q.mul q₁ Q.one = Q.mul Q.one q₁; rw [Q.mul_one, Q.one_mul]
      have ht1 : R1.act ((sdInclN α).fn ((FreeGrp r).mul u₁ (α.act q₁ u₂))) (R1.act ((sdInclQ α).fn q₁) (B q₂ v)) =
          R1.act ((u₁, q₁) : G.car) (R1.act ((sdInclN α).fn u₂) (B q₂ v)) := by
        rw [← R1.act_mul, ← R1.act_mul ((u₁, q₁) : G.car), hconj1]
      have ht2 : R1.add (R1.act ((sdInclN α).fn ((FreeGrp r).mul u₁ (α.act q₁ u₂))) (B q₁ (RV.act q₂ v)))
          (R1.act ((sdInclN α).fn u₁) (D (α.act q₁ u₂) (RV.act q₁ (RV.act q₂ v)))) =
          R1.add (R1.act (u₁, q₁) (D u₂ (RV.act q₂ v))) (R1.act ((sdInclN α).fn u₁) (B q₁ (RV.act q₂ v))) := by
        rw [(sdInclN α).map_mul, R1.act_mul, ← R1.act_add, hBD_conj (α.act q₁ u₂) q₁ (RV.act q₂ v),
            ← α.act_mul, Q.inv_mul, α.act_one, R1.act_add, ← R1.act_mul, ← hpair1, R1.add_comm]
      rw [ht1]
      let M0 := R1.act (u₁, q₁) (R1.act (u₂, q₂) m)
      let T1 := R1.act (u₁, q₁) (R1.act ((sdInclN α).fn u₂) (B q₂ v))
      let T2a := R1.act ((sdInclN α).fn ((FreeGrp r).mul u₁ (α.act q₁ u₂))) (B q₁ (RV.act q₂ v))
      let T2b := R1.act ((sdInclN α).fn u₁) (D (α.act q₁ u₂) (RV.act q₁ (RV.act q₂ v)))
      let T3 := D u₁ (RV.act q₁ (RV.act q₂ v))
      calc R1.add (R1.add M0 (R1.add T1 T2a)) (R1.add T3 T2b)
          = R1.add (R1.add (R1.add M0 T1) (R1.add T2a T2b)) T3 := by
              rw [← R1.add_assoc M0 T1 T2a, R1.add_assoc (R1.add M0 T1) T2a,
                  R1.add_comm T3 T2b, ← R1.add_assoc T2a T2b T3, ← R1.add_assoc (R1.add M0 T1)]
        _ = R1.add (R1.add (R1.add M0 T1) (R1.add (R1.act (u₁, q₁) (D u₂ (RV.act q₂ v)))
              (R1.act ((sdInclN α).fn u₁) (B q₁ (RV.act q₂ v))))) T3 := by rw [ht2]
        _ = R1.add (R1.add (R1.add (R1.add M0 T1) (R1.act (u₁, q₁) (D u₂ (RV.act q₂ v))))
              (R1.act ((sdInclN α).fn u₁) (B q₁ (RV.act q₂ v)))) T3 := by
              rw [← R1.add_assoc (R1.add M0 T1)]) (RV.act_mul q₁ q₂ v)
    act_add := fun g ⟨m₁, v₁⟩ ⟨m₂, v₂⟩ => Prod.ext (by
      change R1.add (R1.add (R1.act g (R1.add m₁ m₂)) (R1.act ((sdInclN α).fn g.1) (B g.2 (RV.add v₁ v₂))))
          (D g.1 (RV.act g.2 (RV.add v₁ v₂))) =
        R1.add (R1.add (R1.add (R1.act g m₁) (R1.act ((sdInclN α).fn g.1) (B g.2 v₁))) (D g.1 (RV.act g.2 v₁)))
               (R1.add (R1.add (R1.act g m₂) (R1.act ((sdInclN α).fn g.1) (B g.2 v₂))) (D g.1 (RV.act g.2 v₂)))
      rw [R1.act_add, hB_add, R1.act_add, RV.act_add, hD_add]
      let a1 := R1.act g m₁; let a2 := R1.act g m₂
      let b1 := R1.act ((sdInclN α).fn g.1) (B g.2 v₁); let b2 := R1.act ((sdInclN α).fn g.1) (B g.2 v₂)
      let c1 := D g.1 (RV.act g.2 v₁); let c2 := D g.1 (RV.act g.2 v₂)
      calc R1.add (R1.add (R1.add a1 a2) (R1.add b1 b2)) (R1.add c1 c2)
          = R1.add (R1.add (R1.add a1 b1) (R1.add a2 b2)) (R1.add c1 c2) := by
              congr 1; rw [R1.add_assoc, ← R1.add_assoc a2, R1.add_comm a2 b1, R1.add_assoc b1, ← R1.add_assoc]
        _ = R1.add (R1.add (R1.add a1 b1) c1) (R1.add (R1.add a2 b2) c2) := by
              rw [R1.add_assoc, ← R1.add_assoc (R1.add a2 b2), R1.add_comm (R1.add a2 b2) c1, R1.add_assoc c1, ← R1.add_assoc])
      (RV.act_add g.2 v₁ v₂)
    act_smul := fun g sc ⟨m, v⟩ => Prod.ext (by
      change R1.add (R1.add (R1.act g (R1.smul sc m)) (R1.act ((sdInclN α).fn g.1) (B g.2 (RV.smul sc v))))
          (D g.1 (RV.act g.2 (RV.smul sc v))) =
        R1.smul sc (R1.add (R1.add (R1.act g m) (R1.act ((sdInclN α).fn g.1) (B g.2 v))) (D g.1 (RV.act g.2 v)))
      rw [R1.act_smul, hB_smul, R1.act_smul, RV.act_smul, hD_smul, R1.smul_add, R1.smul_add])
      (RV.act_smul g.2 sc v)
  }
  let eBasis : Fin (d1 + v_dim) → (Fin d1 → K) × (Fin v_dim → K) :=
    fun idx => if h : idx.1 < d1 then (stdBasis F d1 ⟨idx.1, h⟩, RV.zero)
               else (R1.zero, stdBasis F v_dim ⟨idx.1 - d1, by omega⟩)
  have hRE_span : ∀ e : (Fin d1 → K) × (Fin v_dim → K),
      ∃ c : Fin (d1 + v_dim) → K, e = finSum RE.zero RE.add (fun idx => RE.smul (c idx) (eBasis idx)) := by
    intro ⟨m, v⟩
    refine ⟨fun idx => if h : idx.1 < d1 then m ⟨idx.1, h⟩ else v ⟨idx.1 - d1, by omega⟩, ?_⟩
    dsimp only [eBasis]
    rw [finSum_append_ab RE.zero RE.add RE.add_assoc (gr_add_zero RE)]
    apply Prod.ext
    · change m = R1.add (finSum RE.zero RE.add _).1 (finSum RE.zero RE.add _).1
      rw [finSum_hom RE.zero RE.add R1.zero R1.add Prod.fst rfl (fun _ _ => rfl),
          finSum_hom RE.zero RE.add R1.zero R1.add Prod.fst rfl (fun _ _ => rfl)]
      have hz : finSum R1.zero R1.add (fun j : Fin v_dim =>
          (RE.smul (if h : d1 + j.1 < d1 then m ⟨d1 + j.1, h⟩ else v ⟨d1 + j.1 - d1, by omega⟩)
            (if h : d1 + j.1 < d1 then (stdBasis F d1 ⟨d1 + j.1, h⟩, RV.zero)
             else (R1.zero, stdBasis F v_dim ⟨d1 + j.1 - d1, by omega⟩))).1) = R1.zero :=
        finSum_gr_zero R1 _ (fun j => by
          have hnot : ¬ (d1 + j.1 < d1) := by omega
          simp only [hnot, dite_false]; exact gr_smul_zero R1 _)
      rw [hz, gr_add_zero]
      have hm := vec_expand_stdBasis R1 rfl (fun _ _ => rfl) (fun _ _ => rfl) m
      refine hm.trans (finSum_congr R1.zero R1.add _ _ (fun i => by simp only [i.2, dite_true]; rfl))
    · change v = RV.add (finSum RE.zero RE.add _).2 (finSum RE.zero RE.add _).2
      rw [finSum_hom RE.zero RE.add RV.zero RV.add Prod.snd rfl (fun _ _ => rfl),
          finSum_hom RE.zero RE.add RV.zero RV.add Prod.snd rfl (fun _ _ => rfl)]
      have hz : finSum RV.zero RV.add (fun i : Fin d1 =>
          (RE.smul (if h : i.1 < d1 then m ⟨i.1, h⟩ else v ⟨i.1 - d1, by omega⟩)
            (if h : i.1 < d1 then (stdBasis F d1 ⟨i.1, h⟩, RV.zero)
             else (R1.zero, stdBasis F v_dim ⟨i.1 - d1, by omega⟩))).2) = RV.zero :=
        finSum_gr_zero RV _ (fun i => by simp only [i.2, dite_true]; exact gr_smul_zero RV _)
      rw [hz, RV.zero_add]
      have hv := vec_expand_stdBasis RV rfl (fun _ _ => rfl) (fun _ _ => rfl) v
      refine hv.trans (finSum_congr RV.zero RV.add _ _ (fun j => by
        have hnot : ¬ (d1 + j.1 < d1) := by omega
        have hsub : d1 + j.1 - d1 = j.1 := Nat.add_sub_cancel_left d1 j.1
        simp only [hnot, dite_false]
        change RV.smul (v j) (stdBasis F v_dim j) =
          RV.smul (v ⟨d1 + j.1 - d1, by omega⟩) (stdBasis F v_dim ⟨d1 + j.1 - d1, by omega⟩)
        congr 1
        · congr 1; exact Fin.ext hsub.symm
        · congr 1; exact Fin.ext hsub.symm))
  have hRE_LF : IsLocallyFinite RE := fun e => ⟨d1 + v_dim, eBasis, hRE_span e, fun g j => hRE_span (RE.act g (eBasis j))⟩
  let ψE : ((Fin d1 → K) × (Fin v_dim → K)) → L := fun e => (ι1 e.1).1 G.one
  have hψE_zero : ψE RE.zero = R.zero := by dsimp only [ψE, RE]; rw [hι1_zero]; rfl
  have hψE_add : ∀ a b, ψE (RE.add a b) = R.add (ψE a) (ψE b) := fun a b => by
    dsimp only [ψE, RE]; rw [hι1_add]; rfl
  have hψE_smul : ∀ sc a, ψE (RE.smul sc a) = R.smul sc (ψE a) := fun sc a => by
    dsimp only [ψE, RE]; rw [hι1_smul]; rfl
  let Ψ : ((Fin d1 → K) × (Fin v_dim → K)) → IG R := fun e =>
    ⟨fun g => ψE (RE.act g e), by
      rcases locallyFinite_basis RE hRE_LF e with
        ⟨rE, bE, matE, cE, he, hmatE, hrepE⟩
      refine ⟨rE, fun l => ψE (bE l),
        fun l g => finSum F.zero F.add (fun j => F.mul (cE j) (matE g j l)),
        fun l => by
          have hs : ∀ (k : Nat) (f : Fin k → G.car → K), (∀ j, IsRepFun F G (f j)) →
              IsRepFun F G (fun g => finSum F.zero F.add (fun j => f j g)) := by
            intro k; induction k with
            | zero => intro _ _; exact isRepFun_const F G F.zero
            | succ k' ih => intro f hf; exact isRepFun_add F G (ih _ (fun j => hf _)) (hf _)
          exact hs rE (fun j g => F.mul (cE j) (matE g j l)) (fun j => isRepFun_smul F G (cE j) (hrepE j l)),
        fun g => ?_⟩
      dsimp only
      have hact_e : RE.act g e = finSum RE.zero RE.add (fun l =>
          RE.smul (finSum F.zero F.add (fun j => F.mul (cE j) (matE g j l))) (bE l)) := by
        calc RE.act g e
            = RE.act g (finSum RE.zero RE.add (fun j => RE.smul (cE j) (bE j))) := congrArg (RE.act g) he
          _ = finSum RE.zero RE.add (fun j => RE.smul (cE j) (RE.act g (bE j))) := by
                rw [finSum_hom RE.zero RE.add RE.zero RE.add (RE.act g) (gr_act_zero RE g) (RE.act_add g)]
                apply finSum_congr; intro j; exact RE.act_smul g _ _
          _ = finSum RE.zero RE.add (fun j => finSum RE.zero RE.add (fun l => RE.smul (F.mul (cE j) (matE g j l)) (bE l))) := by
                apply finSum_congr; intro j
                rw [hmatE g j, finSum_hom RE.zero RE.add RE.zero RE.add (RE.smul (cE j)) (gr_smul_zero RE _) (RE.smul_add _)]
                apply finSum_congr; intro l; exact (RE.mul_smul _ _ _).symm
          _ = finSum RE.zero RE.add (fun l => RE.smul (finSum F.zero F.add (fun j => F.mul (cE j) (matE g j l))) (bE l)) := by
                rw [finSum_gr_swap RE]; apply finSum_congr; intro l; symm
                exact finSum_hom F.zero F.add RE.zero RE.add (fun s => RE.smul s (bE l)) (gr_zero_smul RE _) (fun s t => RE.add_smul s t _) _
      rw [hact_e, finSum_hom RE.zero RE.add R.zero R.add ψE hψE_zero hψE_add]
      apply finSum_congr; intro l; exact hψE_smul _ _⟩
  have hΨ_add : ∀ a b, Ψ (RE.add a b) = (IGRep R).add (Ψ a) (Ψ b) := fun a b =>
    igExt (fun g => by change ψE (RE.act g (RE.add a b)) = R.add (ψE (RE.act g a)) (ψE (RE.act g b))
                       rw [RE.act_add, hψE_add])
  have hΨ_neg : ∀ a, Ψ (RE.neg a) = (IGRep R).neg (Ψ a) := fun a =>
    igExt (fun g => by
      change ψE (RE.act g (RE.neg a)) = R.neg (ψE (RE.act g a))
      have h := hψE_smul (F.neg F.one) (RE.act g a)
      rw [gr_neg_smul, RE.one_smul, gr_neg_smul, R.one_smul, ← gr_act_neg] at h
      exact h)
  have hΨ_act : ∀ g a, Ψ (RE.act g a) = (IGRep R).act g (Ψ a) := fun g a =>
    igExt (fun x => by change ψE (RE.act x (RE.act g a)) = ψE (RE.act (G.mul x g) a); rw [RE.act_mul])
  have hΨ_m0 : ∀ m : Fin d1 → K, Ψ (m, RV.zero) = ι1 m := fun m => igExt (fun g => by
    change ψE (RE.act g (m, RV.zero)) = (ι1 m).1 g
    have hact0 : RE.act g (m, RV.zero) = (R1.act g m, RV.zero) := Prod.ext (by
      change R1.add (R1.add (R1.act g m) (R1.act ((sdInclN α).fn g.1) (B g.2 RV.zero))) (D g.1 (RV.act g.2 RV.zero)) = R1.act g m
      have hB0 : B g.2 RV.zero = R1.zero := by
        have h := hB_smul g.2 F.zero RV.zero; rw [gr_zero_smul RV, gr_zero_smul R1] at h; exact h
      have hD0 : D g.1 RV.zero = R1.zero := by
        have h := hD_smul g.1 F.zero RV.zero; rw [gr_zero_smul RV, gr_zero_smul R1] at h; exact h
      rw [hB0, gr_act_zero, gr_add_zero, gr_act_zero RV, hD0, gr_add_zero]) (gr_act_zero RV g.2)
    rw [hact0]; dsimp only [ψE]; rw [hι1_act]; change (ι1 m).1 (G.mul G.one g) = (ι1 m).1 g; rw [G.one_mul])
  -- Finally, m_sol := Ψ (j0 (ρ c0), π c0) satisfies d m_sol = c!
  let m_sol : IG R := Ψ (j0 (ρ c0), π c0)
  let m0C : Cochain (FreeGrp r) (IG R) 0 := fun _ => m_sol
  refine ⟨m0C, fun x => ?_⟩
  let u := x ⟨0, Nat.zero_lt_one⟩
  have hx : x = fun _ => u := funext (fun ⟨i, hi⟩ => by match i with | 0 => rfl)
  rw [hx, coboundary_deg0_eq (restrictFree (IGRep R)) m0C u]
  apply freeCocycle1_ext (restrictFree (IGRep R))
    (fun w => (IGRep R).add ((IGRep R).act ((sdInclN α).fn w) m_sol) ((IGRep R).neg m_sol))
    (fun w => c (fun _ => w))
  · intro u₁ u₂
    change (IGRep R).add ((IGRep R).act ((sdInclN α).fn ((FreeGrp r).mul u₁ u₂)) m_sol) ((IGRep R).neg m_sol) =
      (IGRep R).add ((IGRep R).add ((IGRep R).act ((sdInclN α).fn u₁) m_sol) ((IGRep R).neg m_sol))
        ((IGRep R).act ((sdInclN α).fn u₁) ((IGRep R).add ((IGRep R).act ((sdInclN α).fn u₂) m_sol) ((IGRep R).neg m_sol)))
    rw [(sdInclN α).map_mul, (IGRep R).act_mul, (IGRep R).act_add, gr_act_neg]
    let A := (IGRep R).act ((sdInclN α).fn u₁) m_sol
    let B := (IGRep R).act ((sdInclN α).fn u₁) ((IGRep R).act ((sdInclN α).fn u₂) m_sol)
    change (IGRep R).add B ((IGRep R).neg m_sol) = (IGRep R).add ((IGRep R).add A ((IGRep R).neg m_sol)) ((IGRep R).add B ((IGRep R).neg A))
    rw [(IGRep R).add_assoc, (IGRep R).add_comm ((IGRep R).neg m_sol) ((IGRep R).add B ((IGRep R).neg A)), ← (IGRep R).add_assoc A,
        (IGRep R).add_comm B ((IGRep R).neg A), ← (IGRep R).add_assoc A, (IGRep R).add_neg, (IGRep R).zero_add]
  · intro u₁ u₂
    have h0 := hCoc (fun i => if i.1 = 0 then u₁ else u₂)
    rw [coboundary_deg1_eq] at h0
    have h1 : (IGRep R).add ((IGRep R).add (c (fun _ => u₁)) ((restrictFree (IGRep R)).act u₁ (c (fun _ => u₂))))
        ((IGRep R).neg (c (fun _ => (FreeGrp r).mul u₁ u₂))) = (IGRep R).zero := by
      calc (IGRep R).add ((IGRep R).add (c (fun _ => u₁)) ((restrictFree (IGRep R)).act u₁ (c (fun _ => u₂))))
            ((IGRep R).neg (c (fun _ => (FreeGrp r).mul u₁ u₂)))
          = (IGRep R).add ((IGRep R).add ((restrictFree (IGRep R)).act u₁ (c (fun _ => u₂)))
              ((IGRep R).neg (c (fun _ => (FreeGrp r).mul u₁ u₂)))) (c (fun _ => u₁)) := by
                rw [(IGRep R).add_comm (c (fun _ => u₁)), (IGRep R).add_assoc, (IGRep R).add_comm (c (fun _ => u₁)), ← (IGRep R).add_assoc]
        _ = (IGRep R).zero := h0
    exact ((gr_sub_eq_zero_iff (IGRep R) _ _).mp h1).symm
  · intro j
    dsimp only [m_sol]
    rw [← hΨ_act, ← hΨ_neg, ← hΨ_add]
    have heq : RE.add (RE.act ((sdInclN α).fn (freeGen r j)) (j0 (ρ c0), π c0)) (RE.neg (j0 (ρ c0), π c0)) =
        (j0 (c0 j), RV.zero) := Prod.ext (by
      change R1.add (R1.add (R1.add (R1.act ((sdInclN α).fn (freeGen r j)) (j0 (ρ c0)))
          (R1.act ((sdInclN α).fn (freeGen r j)) (B Q.one (π c0))))
          (D (freeGen r j) (RV.act Q.one (π c0)))) (R1.neg (j0 (ρ c0))) = j0 (c0 j)
      rw [hB_one, gr_act_zero, gr_add_zero, RV.act_one]
      dsimp only [D]
      rw [(freeDer_spec (restrictFree R0) (σ (π c0))).1 j,
          ← hj0_act, ← hj0_neg, R1.add_assoc, R1.add_comm (j0 (σ (π c0) j)), ← R1.add_assoc,
          ← hj0_add, ← hj0_add]
      congr 1
      have hcw := congrFun (hW_eq c0) j
      exact hcw.symm) (by
      change RV.add (RV.act Q.one (π c0)) (RV.neg (π c0)) = RV.zero
      rw [RV.act_one, RV.add_neg])
    rw [heq, hΨ_m0, hι1_j0]
    exact (hc0 j).symm

/-- Theorem (Toën / Serre): Split extensions by finitely generated free groups
    `F_r ⋊ Q` preserve strong algebraic goodness over any field `K`. -/
private lemma stronglyAlgGood_semidirect_free {K : Type} (F : KField K) (r : Nat) (Q : Grp)
    (α : GrpAction Q (FreeGrp r)) (hGoodQ : IsStronglyAlgGood F Q) :
    IsStronglyAlgGood F (SemiDirect (FreeGrp r) Q α) := by
  rw [stronglyAlgGood_iff_vanish_IG]
  intro L R hLF k f hCoc
  exact semidirect_H_vanish_of_H1_free_zero k (IG R) (IGRep R)
    (semidirect_H1_free_IG_zero hGoodQ R)
    (freeInv_IG_Q_vanish hGoodQ R hLF)
    f hCoc

private lemma pureBraid_stronglyAlgGood {K : Type} (F : KField K) :
    ∀ n : Nat, 1 ≤ n → IsStronglyAlgGood F (PureBraidGrp n) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
      intro _
      cases k with
      | zero =>
          exact trivialGrp_stronglyAlgGood F (PureBraidGrp 1) pureBraid1_trivial
      | succ m =>
          have hPrev : IsStronglyAlgGood F (PureBraidGrp (m + 1)) := ih (Nat.succ_le_succ (Nat.zero_le m))
          rcases artin_combing (m + 1) with ⟨e⟩
          exact stronglyAlgGood_of_iso F e (stronglyAlgGood_semidirect_free F (m + 1) (PureBraidGrp (m + 1)) (artinPureAction (m + 1)) hPrev)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_335750.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K F n hn
    have hS := OMA.pureBraid_stronglyAlgGood F n hn
    exact ⟨fun M R hFD i => hS M R (OMA.isFinDim_imp_locallyFinite R hFD) i, hS⟩
  · intro K F n hn
    have hP := OMA.pureBraid_stronglyAlgGood F n hn
    have hB : IsStronglyAlgGood F (BraidGrp n) :=
      OMA.stronglyAlgGood_of_finiteIndex F (PureBraidSubgrp n) (OMA.finiteIndex_pureBraidSubgrp n) hP
    exact ⟨fun M R hFD i => hB M R (OMA.isFinDim_imp_locallyFinite R hFD) i, hB⟩
  · intro K F G H hFI hH
    exact OMA.stronglyAlgGood_of_finiteIndex F H hFI hH
  · intro K F r Q α hQ
    exact OMA.stronglyAlgGood_semidirect_free F r Q α hQ
  · intro n _
    exact ⟨OMA.artinPureAction n, OMA.artin_combing n⟩
