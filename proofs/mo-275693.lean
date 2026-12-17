import OMAStatements.S_mo_275693

namespace OMA.P_mo_275693

open OMA.S_mo_275693

private lemma dp_trivial_of_point {X : PointedSet} {p q : Nat}
    (hp : 1 ≤ p) (htriv : ∀ x : X.carrier, x = X.pt)
    (z : DpSimplex X p q) : z = dpPt X p q := by
  induction z using Quot.ind with
  | _ pair =>
      rcases pair with ⟨w, s⟩
      cases s with
      | none =>
          exact Quot.sound (DpRel.base w (fun _ => Perm.id p))
      | some t =>
          have h0 : 0 < p := hp
          exact False.elim (t.property ⟨0, h0⟩ (htriv (t.val ⟨0, h0⟩)))

private def projRaw {X : PointedSet} {p q : Nat} (a : GammaFilt X p q) : DpSimplex X p q :=
  if h : a.1.val = p then
    Eq.rec (motive := fun k _ => DpSimplex X k q) a.2 h
  else
    dpPt X p q

private lemma projRaw_resp {X : PointedSet} {p q : Nat}
    {a b : GammaFilt X p q} (hab : FiltQuotRel X p q a b) :
    projRaw a = projRaw b := by
  match hab with
  | FiltQuotRel.collapse_lower _ _ ha hb =>
      unfold projRaw
      rw [dif_neg (Nat.ne_of_lt ha), dif_neg (Nat.ne_of_lt hb)]
  | FiltQuotRel.collapse_to_top_pt _ ha =>
      unfold projRaw
      rw [dif_neg (Nat.ne_of_lt ha), dif_pos rfl]

private def filtToDp (X : PointedSet) (p q : Nat) : FiltQuot X p q → DpSimplex X p q :=
  Quot.lift projRaw (fun _ _ h => projRaw_resp h)

private def dpToFilt (X : PointedSet) (p q : Nat) (y : DpSimplex X p q) : FiltQuot X p q :=
  Quot.mk (FiltQuotRel X p q) ⟨⟨p, Nat.lt_succ_self p⟩, y⟩

private lemma filt_dp_bijection (X : PointedSet) (p q : Nat) :
    ∃ (f : FiltQuot X p q → DpSimplex X p q) (g : DpSimplex X p q → FiltQuot X p q),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  refine ⟨filtToDp X p q, dpToFilt X p q, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ a =>
        rcases a with ⟨⟨k, hk⟩, z⟩
        change dpToFilt X p q (projRaw ⟨⟨k, hk⟩, z⟩) = Quot.mk (FiltQuotRel X p q) ⟨⟨k, hk⟩, z⟩
        match Nat.decEq k p with
        | isTrue h =>
            subst h
            unfold projRaw dpToFilt
            rw [dif_pos rfl]
        | isFalse h =>
            have hlt : k < p := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) h
            unfold projRaw dpToFilt
            rw [dif_neg h]
            exact (Quot.sound (FiltQuotRel.collapse_to_top_pt ⟨⟨k, hk⟩, z⟩ hlt)).symm
  · intro y
    change projRaw ⟨⟨p, Nat.lt_succ_self p⟩, y⟩ = y
    unfold projRaw
    rw [dif_pos rfl]

private lemma finSum_ge_mul (n : Nat) :
    ∀ {p : Nat} (f : Fin p → Nat), (∀ i, n ≤ f i) → n * p ≤ finSum f
  | 0, _, _ => by
      simp [finSum]
  | p + 1, f, hf => by
      have h0 : n ≤ f ⟨0, Nat.zero_lt_succ p⟩ := hf ⟨0, Nat.zero_lt_succ p⟩
      have hrest : n * p ≤ finSum (fun i => f i.succ) :=
        finSum_ge_mul n (fun i => f i.succ) (fun i => hf i.succ)
      have hmul : n * (p + 1) = n * p + n := Nat.mul_succ n p
      change n * (p + 1) ≤ f ⟨0, Nat.zero_lt_succ p⟩ + finSum (fun i => f i.succ)
      omega

private lemma cellular_connectivity (C : PointedCW) (n p : Nat) (hC : IsReducedAbove C n) :
    IsReducedAbove (cwSmashPow C p) (n * p) ∧
    IsReducedAbove (cwExtendedPower C p) (n * p) := by
  constructor
  · intro e
    exact finSum_ge_mul n (fun i => C.dim (e i)) (fun i => hC (e i))
  · intro c
    have hsum : n * p ≤ finSum (fun i => C.dim (c.2 i)) :=
      finSum_ge_mul n (fun i => C.dim (c.2 i)) (fun i => hC (c.2 i))
    change n * p ≤ c.1 + finSum (fun i => C.dim (c.2 i))
    omega

private lemma smash_homology_vanish (n : Nat) (H : BarrattEcclesHomology n) :
    ∀ p, 1 ≤ p → ∀ i, i < n * p → H.H_smash p i := by
  intro p
  induction p with
  | zero =>
      intro hp
      exact False.elim (Nat.not_succ_le_zero 0 hp)
  | succ k ih =>
      intro _ i hi
      cases k with
      | zero =>
          have hi' : i < n := by
            have h1 : n * 1 = n := Nat.mul_one n
            omega
          exact H.base_vanish i hi'
      | succ m =>
          have hmul : n * (m + 1 + 1) = n * (m + 1) + n := Nat.mul_succ n (m + 1)
          refine H.kunneth_step (m + 1) i (Nat.succ_le_succ (Nat.zero_le m)) ?_ ?_
          · intro a b hab
            cases Nat.lt_or_ge a (n * (m + 1)) with
            | inl ha =>
                exact Or.inl (ih (Nat.succ_le_succ (Nat.zero_le m)) a ha)
            | inr ha =>
                exact Or.inr (H.base_vanish b (by omega))
          · intro a b hab
            cases Nat.lt_or_ge a (n * (m + 1)) with
            | inl ha =>
                exact Or.inl (ih (Nat.succ_le_succ (Nat.zero_le m)) a ha)
            | inr ha =>
                exact Or.inr (H.base_vanish b (by omega))

private lemma dp_homology_vanish (n : Nat) (H : BarrattEcclesHomology n)
    (p i : Nat) (hp : 1 ≤ p) (hi : i < n * p) :
    H.H_smash p i ∧ H.H_Dp p i := by
  have hsm : H.H_smash p i := smash_homology_vanish n H p hp i hi
  refine ⟨hsm, H.serre_converge p i ?_⟩
  intro s t hst
  exact H.e2_from_coeff p s t (smash_homology_vanish n H p hp t (by omega))

private lemma mul_two_le_mul_ge_two (n k : Nat) (hk : 2 ≤ k) : 2 * n ≤ n * k := by
  have h1 : n * 2 ≤ n * k := Nat.mul_le_mul_left n hk
  have h2 : 2 * n = n * 2 := Nat.mul_comm 2 n
  omega

private lemma prop62_filtration (n : Nat) (H : BarrattEcclesHomology n)
    (F : BarrattEcclesFiltration n H.H_Dp) :
    (∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i) ∧
    (∀ i, i < 2 * n → F.H_inf i) := by
  have hrel : ∀ p, 1 ≤ p → ∀ i, i < 2 * n → F.H_rel p i := by
    intro p
    induction p with
    | zero =>
        intro hp
        exact False.elim (Nat.not_succ_le_zero 0 hp)
    | succ k ih =>
        intro _ i hi
        cases k with
        | zero =>
            exact F.rel_base i
        | succ m =>
            have hprev : F.H_rel (m + 1) i := ih (Nat.succ_le_succ (Nat.zero_le m)) i hi
            have hbound : 2 * n ≤ n * (m + 2) := mul_two_le_mul_ge_two n (m + 2) (by omega)
            have hdp : H.H_Dp (m + 2) i :=
              (dp_homology_vanish n H (m + 2) i (by omega) (by omega)).2
            exact F.les_step (m + 1) i (Nat.succ_le_succ (Nat.zero_le m)) hprev hdp
  exact ⟨fun p i hp hi => hrel p hp i hi, fun i hi => F.colimit_step i (fun p hp => hrel p hp i hi)⟩

private lemma finSum_const (n : Nat) :
    ∀ p, finSum (fun (_ : Fin p) => n) = n * p
  | 0 => by
      simp [finSum]
  | p + 1 => by
      have ih := finSum_const n p
      have hmul : n * (p + 1) = n * p + n := Nat.mul_succ n p
      change n + finSum (fun (_ : Fin p) => n) = n * (p + 1)
      omega

private lemma sphere_sharpness (n p : Nat) :
    IsReducedAbove (sphereCW n) n ∧
    ∃ c : (cwSmashPow (sphereCW n) p).Cell,
      (cwSmashPow (sphereCW n) p).dim c = n * p := by
  refine ⟨fun _ => Nat.le_refl n, fun _ => (), ?_⟩
  exact finSum_const n p

end OMA.P_mo_275693

theorem OMA.solution : type_of% @OMA.S_mo_275693.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X p q hp htriv z
    exact OMA.P_mo_275693.dp_trivial_of_point hp htriv z
  · intro X p q _
    exact OMA.P_mo_275693.filt_dp_bijection X p q
  · intro C n p hC
    exact OMA.P_mo_275693.cellular_connectivity C n p hC
  · intro n H p i hp hi
    exact OMA.P_mo_275693.dp_homology_vanish n H p i hp hi
  · intro n H F _
    exact OMA.P_mo_275693.prop62_filtration n H F
  · intro n p
    exact OMA.P_mo_275693.sphere_sharpness n p
