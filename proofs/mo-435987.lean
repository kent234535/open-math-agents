import OMAStatements.S_mo_435987

open OMA.S_mo_435987

/-! ### Section 1: Basic CommRing, Field, RingHom, and sumFin lemmas -/

private theorem add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem neg_add (R : CommRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem right_distrib (R : CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem add_left_cancel (R : CommRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, add_zero]
  exact add_left_cancel R h

private theorem zero_mul (R : CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem mul_neg (R : CommRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [← R.left_distrib, R.add_neg, mul_zero, R.add_neg]
  exact add_left_cancel R h

private theorem neg_mul (R : CommRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_zero (R : CommRing) : R.neg R.zero = R.zero := by
  have h : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_neg, R.zero_add]
  exact add_left_cancel R h

private theorem neg_neg (R : CommRing) (a : R.Carrier) : R.neg (R.neg a) = a := by
  have h : R.add (R.neg a) (R.neg (R.neg a)) = R.add (R.neg a) a := by
    rw [R.add_neg, neg_add]
  exact add_left_cancel R h

private theorem neg_add_distrib (R : CommRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h : R.add (R.add a b) (R.neg (R.add a b)) =
      R.add (R.add a b) (R.add (R.neg a) (R.neg b)) := by
    rw [R.add_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b),
        R.add_comm b (R.neg a), R.add_assoc (R.neg a) b (R.neg b),
        R.add_neg, add_zero, R.add_neg]
  exact add_left_cancel R h

private theorem add_four (R : CommRing) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem eq_neg_of_add_eq_zero (R : CommRing) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  have h1 : R.add a b = R.add a (R.neg a) := by rw [h, R.add_neg]
  exact add_left_cancel R h1

private theorem field_inv_mul (F : Field) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]
  exact F.mul_inv a ha

private theorem field_mul_ne_zero (F : Field) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  have h1 : F.mul (F.inv a) (F.mul a b) = F.zero := by rw [hab, mul_zero F.toCommRing]
  rw [← F.mul_assoc, field_inv_mul F ha, F.one_mul] at h1
  exact hb h1

private theorem field_mul_eq_zero (F : Field) {a b : F.Carrier}
    (hab : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  match F.decEq a F.zero with
  | isTrue ha => exact Or.inl ha
  | isFalse ha =>
      right
      have h1 : F.mul (F.inv a) (F.mul a b) = F.zero := by rw [hab, mul_zero F.toCommRing]
      rw [← F.mul_assoc, field_inv_mul F ha, F.one_mul] at h1
      exact h1

private theorem field_neg_ne_zero (F : Field) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.neg a ≠ F.zero := by
  intro h
  apply ha
  have h1 := congrArg F.neg h
  rw [neg_neg F.toCommRing, neg_zero F.toCommRing] at h1
  exact h1

private theorem hom_map_neg {A B : CommRing} (s : RingHom A B) (a : A.Carrier) :
    s.toFun (A.neg a) = B.neg (s.toFun a) := by
  apply eq_neg_of_add_eq_zero B
  rw [← s.map_add, A.add_neg, s.map_zero]

private theorem sumFin_congr (R : CommRing) :
    ∀ {n : Nat} {f g : Fin n → R.Carrier}, (∀ k, f k = g k) → sumFin R n f = sumFin R n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFin]
      rw [h ⟨0, Nat.zero_lt_succ n⟩, sumFin_congr R (fun i => h i.succ)]

private theorem sumFin_zero (R : CommRing) :
    ∀ (n : Nat), sumFin R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
      simp only [sumFin]
      rw [sumFin_zero R n, R.zero_add]

private theorem sumFin_add (R : CommRing) :
    ∀ (n : Nat) (f g : Fin n → R.Carrier),
      sumFin R n (fun k => R.add (f k) (g k)) = R.add (sumFin R n f) (sumFin R n g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | n + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add R n (fun i => f i.succ) (fun i => g i.succ)]
      exact add_four R (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)
        (sumFin R n (fun i => f i.succ)) (sumFin R n (fun i => g i.succ))

private theorem sumFin_mul_left (R : CommRing) :
    ∀ (n : Nat) (a : R.Carrier) (f : Fin n → R.Carrier),
      R.mul a (sumFin R n f) = sumFin R n (fun k => R.mul a (f k))
  | 0, a, _ => mul_zero R a
  | n + 1, a, f => by
      simp only [sumFin]
      rw [R.left_distrib, sumFin_mul_left R n a (fun i => f i.succ)]

private theorem sumFin_mul_right (R : CommRing) :
    ∀ (n : Nat) (f : Fin n → R.Carrier) (a : R.Carrier),
      R.mul (sumFin R n f) a = sumFin R n (fun k => R.mul (f k) a)
  | 0, _, a => zero_mul R a
  | n + 1, f, a => by
      simp only [sumFin]
      rw [right_distrib, sumFin_mul_right R n (fun i => f i.succ) a]

private theorem sumFin_neg (R : CommRing) :
    ∀ (n : Nat) (f : Fin n → R.Carrier),
      sumFin R n (fun k => R.neg (f k)) = R.neg (sumFin R n f)
  | 0, _ => (neg_zero R).symm
  | n + 1, f => by
      simp only [sumFin]
      rw [sumFin_neg R n (fun i => f i.succ), neg_add_distrib]

private theorem sumFin_swap (R : CommRing) :
    ∀ (n m : Nat) (f : Fin n → Fin m → R.Carrier),
      sumFin R n (fun i => sumFin R m (fun j => f i j)) =
      sumFin R m (fun j => sumFin R n (fun i => f i j))
  | 0, m, _ => (sumFin_zero R m).symm
  | n + 1, m, f => by
      simp only [sumFin]
      rw [sumFin_swap R n m (fun i j => f i.succ j), ← sumFin_add R m]

private theorem sumFin_single (R : CommRing) :
    ∀ (n : Nat) (i0 : Fin n) (f : Fin n → R.Carrier),
      (∀ k : Fin n, k ≠ i0 → f k = R.zero) → sumFin R n f = f i0
  | 0, i0, _, _ => Fin.elim0 i0
  | n + 1, i0, f, h => by
      revert h
      refine Fin.cases ?_ ?_ i0
      · intro h
        simp only [sumFin]
        have htail : sumFin R n (fun k => f k.succ) = R.zero := by
          refine Eq.trans (b := sumFin R n (fun _ => R.zero)) ?_ (sumFin_zero R n)
          refine sumFin_congr R (fun k => h k.succ (Fin.succ_ne_zero k))
        rw [htail, add_zero]; rfl
      · intro i' h
        simp only [sumFin]
        have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = R.zero :=
          h ⟨0, Nat.zero_lt_succ n⟩ (fun heq => Fin.succ_ne_zero i' heq.symm)
        rw [h0, R.zero_add]
        exact sumFin_single R n i' (fun k => f k.succ) (fun k hk => h k.succ (fun heq => hk (Fin.succ_inj.mp heq)))

private theorem sumFin_cast (R : CommRing) {a b : Nat} (hab : a = b)
    (f : Fin a → R.Carrier) (g : Fin b → R.Carrier)
    (hfg : ∀ i : Fin a, f i = g ⟨i.val, hab ▸ i.isLt⟩) :
    sumFin R a f = sumFin R b g := by
  subst hab
  exact sumFin_congr R hfg

private theorem sumFin_split (R : CommRing) :
    ∀ (r h : Nat) (f : Fin (r + h) → R.Carrier),
      sumFin R (r + h) f =
      R.add (sumFin R r (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r h)⟩))
            (sumFin R h (fun j => f ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩))
  | 0, h, f => by
      simp only [sumFin, R.zero_add]
      refine sumFin_cast R (Nat.zero_add h) f _ (fun i => ?_)
      congr 1; exact Fin.ext (Nat.zero_add i.val).symm
  | r + 1, h, f => by
      have heq : (r + 1) + h = (r + h) + 1 := Nat.succ_add r h
      have hstep :
          sumFin R ((r + 1) + h) f =
          R.add (f ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) (Nat.le_add_right (r + 1) h)⟩)
                (sumFin R (r + h) (fun i => f ⟨i.val + 1, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ i.isLt) heq.symm⟩)) := by
        refine Eq.trans (sumFin_cast R heq f (fun i => f ⟨i.val, heq.symm ▸ i.isLt⟩) (fun i => rfl)) ?_
        rfl
      rw [hstep, sumFin_split R r h]
      simp only [sumFin]
      rw [R.add_assoc]
      congr 1
      congr 1
      refine sumFin_congr R (fun j => ?_)
      congr 1; exact Fin.ext (Nat.succ_add r j.val).symm

private theorem sumFin_map {A B : CommRing} (s : RingHom A B) :
    ∀ (n : Nat) (f : Fin n → A.Carrier),
      s.toFun (sumFin A n f) = sumFin B n (fun k => s.toFun (f k))
  | 0, _ => s.map_zero
  | n + 1, f => by
      simp only [sumFin]
      rw [s.map_add, sumFin_map s n (fun i => f i.succ)]

private theorem sumFin_antisym (R : CommRing) :
    ∀ (n : Nat) (g : Fin n → Fin n → R.Carrier),
      (∀ i, g i i = R.zero) → (∀ i j, g i j = R.neg (g j i)) →
      sumFin R n (fun i => sumFin R n (fun j => g i j)) = R.zero
  | 0, _, _, _ => rfl
  | n + 1, g, hdiag, hanti => by
      simp only [sumFin]
      rw [hdiag ⟨0, Nat.zero_lt_succ n⟩, R.zero_add]
      rw [sumFin_add R n (fun i => g i.succ ⟨0, Nat.zero_lt_succ n⟩)
            (fun i => sumFin R n (fun j => g i.succ j.succ))]
      have hrec : sumFin R n (fun i => sumFin R n (fun j => g i.succ j.succ)) = R.zero :=
        sumFin_antisym R n (fun i j => g i.succ j.succ) (fun i => hdiag i.succ) (fun i j => hanti i.succ j.succ)
      rw [hrec, add_zero]
      have hneg : sumFin R n (fun i => g i.succ ⟨0, Nat.zero_lt_succ n⟩) =
          R.neg (sumFin R n (fun j => g ⟨0, Nat.zero_lt_succ n⟩ j.succ)) := by
        rw [← sumFin_neg]
        exact sumFin_congr R (fun i => hanti i.succ ⟨0, Nat.zero_lt_succ n⟩)
      rw [hneg, R.add_neg]

private theorem map_det {A B : CommRing} (s : RingHom A B) :
    ∀ {r : Nat} (M : Mat A r r), s.toFun (det A M) = det B (mapMat s M)
  | 0, _ => s.map_one
  | r + 1, M => by
      simp only [det]
      rw [sumFin_map]
      refine sumFin_congr B (fun j => ?_)
      if hj : j.val % 2 = 0 then
        rw [if_pos hj, if_pos hj, s.map_mul, map_det s (fun i k => M i.succ (skipIdx j k))]
        rfl
      else
        rw [if_neg hj, if_neg hj, hom_map_neg, s.map_mul, map_det s (fun i k => M i.succ (skipIdx j k))]
        rfl

private theorem pred_lt_of_lt_succ {a n : Nat} (hpos : 0 < a) (hlt : a < n + 1) : a - 1 < n :=
  Nat.sub_lt_left_of_lt_add hpos (Nat.lt_of_lt_of_eq hlt (Nat.add_comm n 1))

private theorem sumFin_skip (R : CommRing) :
    ∀ (n : Nat) (g : Fin (n + 1) → R.Carrier) (a : Fin (n + 1)),
      sumFin R (n + 1) g = R.add (g a) (sumFin R n (fun i => g (skipIdx a i)))
  | 0, g, a => by
      have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt))
      subst ha; rfl
  | m + 1, g, a => by
      refine Fin.cases ?_ ?_ a
      · change R.add (g ⟨0, Nat.zero_lt_succ (m + 1)⟩) (sumFin R (m + 1) (fun k => g k.succ)) =
            R.add (g ⟨0, Nat.zero_lt_succ (m + 1)⟩) (sumFin R (m + 1) (fun i => g (skipIdx ⟨0, Nat.zero_lt_succ (m + 1)⟩ i)))
        congr 1
      · intro a'
        change R.add (g ⟨0, Nat.zero_lt_succ (m + 1)⟩) (sumFin R (m + 1) (fun k => g k.succ)) =
            R.add (g a'.succ) (R.add (g (skipIdx a'.succ ⟨0, Nat.zero_lt_succ m⟩))
              (sumFin R m (fun i => g (skipIdx a'.succ i.succ))))
        rw [sumFin_skip R m (fun k => g k.succ) a', ← R.add_assoc,
            R.add_comm (g ⟨0, Nat.zero_lt_succ (m + 1)⟩) (g a'.succ), R.add_assoc]
        congr 1
        have hlt : 0 < a'.succ.val := Nat.zero_lt_succ a'.val
        simp only [skipIdx, dif_pos hlt]
        congr 1
        refine sumFin_congr R (fun i => ?_)
        if hi : i.val < a'.val then
          have hi' : i.succ.val < a'.succ.val := Nat.succ_lt_succ hi
          simp only [dif_pos hi, dif_pos hi']; rfl
        else
          have hi' : ¬(i.succ.val < a'.succ.val) := fun h => hi (Nat.lt_of_succ_lt_succ h)
          simp only [dif_neg hi, dif_neg hi']; rfl

private theorem sumFin_swap_bij (R : CommRing) :
    ∀ {n : Nat} (σ : Fin n → Fin n) (σinv : Fin n → Fin n),
      (∀ i, σ (σinv i) = i) → (∀ i, σinv (σ i) = i) →
      ∀ (f : Fin n → R.Carrier), sumFin R n (fun i => f (σ i)) = sumFin R n f := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
      intro σ σinv h1 h2 f
      let k0 : Fin (n + 1) := σinv ⟨0, Nat.zero_lt_succ n⟩
      have hk0 : σ k0 = ⟨0, Nat.zero_lt_succ n⟩ := h1 ⟨0, Nat.zero_lt_succ n⟩
      rw [sumFin_skip R n (fun i => f (σ i)) k0, hk0]
      change R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f (σ (skipIdx k0 i)))) =
          R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ))
      congr 1
      have hne0 : ∀ i : Fin n, (σ (skipIdx k0 i)).val ≠ 0 := by
        intro i heq
        have hσeq : σ (skipIdx k0 i) = σ k0 := by rw [hk0]; exact Fin.ext heq
        have heq2 : skipIdx k0 i = k0 := by
          have := congrArg σinv hσeq
          rw [h2, h2] at this; exact this
        simp only [skipIdx] at heq2
        split at heq2
        · rename_i hlt; exact Nat.ne_of_lt hlt (congrArg Fin.val heq2)
        · rename_i hge; exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hge)) (congrArg Fin.val heq2)
      let τ : Fin n → Fin n := fun i =>
        ⟨(σ (skipIdx k0 i)).val - 1, pred_lt_of_lt_succ (Nat.pos_of_ne_zero (hne0 i)) (σ (skipIdx k0 i)).isLt⟩
      have hτ_succ : ∀ i : Fin n, (τ i).succ = σ (skipIdx k0 i) := fun i =>
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (hne0 i)))
      have hinv_ne : ∀ j : Fin n, σinv j.succ ≠ k0 := by
        intro j heq
        have := congrArg σ heq
        rw [h1, hk0] at this; exact Fin.succ_ne_zero j this
      let τinv : Fin n → Fin n := fun j =>
        let p := σinv j.succ
        if hp : p.val < k0.val then ⟨p.val, Nat.lt_of_lt_of_le hp (Nat.le_of_lt_succ k0.isLt)⟩
        else ⟨p.val - 1, pred_lt_of_lt_succ
          (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hp) (fun h => hinv_ne j (Fin.ext h.symm)))) p.isLt⟩
      have hskip_τinv : ∀ j : Fin n, skipIdx k0 (τinv j) = σinv j.succ := by
        intro j; simp only [τinv]
        split
        · rename_i hp; simp only [skipIdx, dif_pos hp]
        · rename_i hp
          have hgt : k0.val < (σinv j.succ).val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hp) (fun h => hinv_ne j (Fin.ext h.symm))
          have hnotlt : ¬((σinv j.succ).val - 1 < k0.val) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt)
          simp only [skipIdx, dif_neg hnotlt]
          exact Fin.ext (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt))
      have hτ1 : ∀ j : Fin n, τ (τinv j) = j := fun j =>
        Fin.succ_inj.mp (by rw [hτ_succ, hskip_τinv, h1])
      have hτ2 : ∀ i : Fin n, τinv (τ i) = i := by
        intro i
        have hsk : skipIdx k0 (τinv (τ i)) = skipIdx k0 i := by rw [hskip_τinv, hτ_succ, h2]
        have hv : (skipIdx k0 (τinv (τ i))).val = (skipIdx k0 i).val := congrArg Fin.val hsk
        simp only [skipIdx] at hv
        split at hv <;> split at hv
        · exact Fin.ext hv
        · rename_i hlt hge
          have hle : k0.val ≤ i.val := Nat.le_of_not_lt hge
          dsimp only at hv
          have hlt2 : i.val + 1 < k0.val := by rw [← hv]; exact hlt
          exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hle (Nat.le_succ i.val)) hlt2)
        · rename_i hge hlt
          have hle : k0.val ≤ (τinv (τ i)).val := Nat.le_of_not_lt hge
          dsimp only at hv
          have hlt2 : (τinv (τ i)).val + 1 < k0.val := by rw [hv]; exact hlt
          exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hle (Nat.le_succ (τinv (τ i)).val)) hlt2)
        · exact Fin.ext (Nat.succ.inj hv)
      refine Eq.trans (b := sumFin R n (fun i => f (τ i).succ)) ?_ ?_
      · exact sumFin_congr R (fun i => by rw [hτ_succ])
      · exact ih τ τinv hτ1 hτ2 (fun j => f j.succ)

/-! ### Section 2: Determinant properties (pure cofactor expansion, zero Classical.choice) -/

private theorem det_row_zero (R : CommRing) :
    ∀ {r : Nat} (M : Mat R r r) (i0 : Fin r),
      (∀ j : Fin r, M i0 j = R.zero) → det R M = R.zero
  | 0, _, i0, _ => Fin.elim0 i0
  | r + 1, M, i0, hzero => by
      revert hzero
      refine Fin.cases ?_ ?_ i0
      · intro hzero; simp only [det]
        refine Eq.trans (b := sumFin R (r + 1) (fun _ => R.zero)) ?_ (sumFin_zero R (r + 1))
        refine sumFin_congr R (fun j => ?_)
        have h0 : M ⟨0, Nat.zero_lt_succ r⟩ j = R.zero := hzero j
        rw [h0, zero_mul]
        if hj : j.val % 2 = 0 then rw [if_pos hj] else rw [if_neg hj, neg_zero]
      · intro i' hzero
        simp only [det]
        refine Eq.trans (b := sumFin R (r + 1) (fun _ => R.zero)) ?_ (sumFin_zero R (r + 1))
        refine sumFin_congr R (fun j => ?_)
        have hminor : det R (fun i k => M i.succ (skipIdx j k)) = R.zero :=
          det_row_zero R (fun i k => M i.succ (skipIdx j k)) i' (fun k => hzero (skipIdx j k))
        rw [hminor, mul_zero]
        if hj : j.val % 2 = 0 then rw [if_pos hj] else rw [if_neg hj, neg_zero]

private theorem skipIdx_ne {r : Nat} (j0 : Fin (r + 1)) (k : Fin r) : skipIdx j0 k ≠ j0 := by
  intro h
  simp only [skipIdx] at h
  split at h
  · rename_i hlt
    exact Nat.ne_of_lt hlt (congrArg Fin.val h)
  · rename_i hge
    exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hge)) (congrArg Fin.val h)

private theorem exists_skipIdx {r : Nat} (j0 j : Fin (r + 1)) (hne : j ≠ j0) :
    ∃ k : Fin r, skipIdx j0 k = j := by
  if hlt : j.val < j0.val then
    refine ⟨⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j0.isLt)⟩, ?_⟩
    simp only [skipIdx, dif_pos hlt]
  else
    have hgt : j0.val < j.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
    have hpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
    refine ⟨⟨j.val - 1, pred_lt_of_lt_succ hpos j.isLt⟩, ?_⟩
    have hnotlt : ¬(j.val - 1 < j0.val) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt)
    simp only [skipIdx, dif_neg hnotlt]
    exact Fin.ext (Nat.sub_add_cancel hpos)

private theorem det_col_zero (R : CommRing) :
    ∀ {r : Nat} (M : Mat R r r) (j0 : Fin r),
      (∀ i : Fin r, M i j0 = R.zero) → det R M = R.zero
  | 0, _, j0, _ => Fin.elim0 j0
  | r + 1, M, j0, hzero => by
      simp only [det]
      refine Eq.trans (b := sumFin R (r + 1) (fun _ => R.zero)) ?_ (sumFin_zero R (r + 1))
      refine sumFin_congr R (fun j => ?_)
      if heq : j = j0 then
        rw [heq, hzero ⟨0, Nat.zero_lt_succ r⟩, zero_mul]
        if hj : j0.val % 2 = 0 then rw [if_pos hj] else rw [if_neg hj, neg_zero]
      else
        rcases exists_skipIdx j j0 (fun h => heq h.symm) with ⟨k, hk⟩
        have hminor : det R (fun i k' => M i.succ (skipIdx j k')) = R.zero :=
          det_col_zero R (fun i k' => M i.succ (skipIdx j k')) k (fun i => by rw [hk]; exact hzero i.succ)
        rw [hminor, mul_zero]
        if hj : j.val % 2 = 0 then rw [if_pos hj] else rw [if_neg hj, neg_zero]

private theorem det_col_singleton (R : CommRing) {r : Nat} (M : Mat R (r + 1) (r + 1))
    (j0 : Fin (r + 1)) (hzero : ∀ i : Fin r, M i.succ j0 = R.zero) :
    det R M =
      let term := R.mul (M ⟨0, Nat.zero_lt_succ r⟩ j0) (det R (fun i k => M i.succ (skipIdx j0 k)))
      if j0.val % 2 = 0 then term else R.neg term := by
  simp only [det]
  refine sumFin_single R (r + 1) j0 _ (fun j hne => ?_)
  rcases exists_skipIdx j j0 (fun h => hne h.symm) with ⟨k, hk⟩
  have hminor : det R (fun i k' => M i.succ (skipIdx j k')) = R.zero :=
    det_col_zero R (fun i k' => M i.succ (skipIdx j k')) k (fun i => by rw [hk]; exact hzero i)
  rw [hminor, mul_zero]
  if hj : j.val % 2 = 0 then rw [if_pos hj] else rw [if_neg hj, neg_zero]

private def setRow {R : CommRing} {r : Nat} (M : Mat R r r) (i0 : Fin r)
    (row : Fin r → R.Carrier) : Mat R r r :=
  fun i j => if i = i0 then row j else M i j

private theorem det_row_add (R : CommRing) :
    ∀ {r : Nat} (M : Mat R r r) (i0 : Fin r) (u v : Fin r → R.Carrier),
      det R (setRow M i0 (fun j => R.add (u j) (v j))) =
      R.add (det R (setRow M i0 u)) (det R (setRow M i0 v))
  | 0, _, i0, _, _ => Fin.elim0 i0
  | r + 1, M, i0, u, v => by
      refine Fin.cases ?_ ?_ i0
      · simp only [det]
        rw [← sumFin_add]
        refine sumFin_congr R (fun j => ?_)
        have h0 : (0 : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ := rfl
        have hrow : setRow M 0 (fun j' => R.add (u j') (v j')) ⟨0, Nat.zero_lt_succ r⟩ j =
            R.add (u j) (v j) := by simp only [setRow, if_pos h0.symm]
        have hrowu : setRow M 0 u ⟨0, Nat.zero_lt_succ r⟩ j = u j := by
          simp only [setRow, if_pos h0.symm]
        have hrowv : setRow M 0 v ⟨0, Nat.zero_lt_succ r⟩ j = v j := by
          simp only [setRow, if_pos h0.symm]
        have hminor1 : (fun (i k : Fin r) => setRow M 0 (fun j' => R.add (u j') (v j')) i.succ (skipIdx j k)) =
            (fun (i k : Fin r) => M i.succ (skipIdx j k)) := by
          funext i k; simp only [setRow, if_neg (Fin.succ_ne_zero i)]
        have hminoru : (fun (i k : Fin r) => setRow M 0 u i.succ (skipIdx j k)) =
            (fun (i k : Fin r) => M i.succ (skipIdx j k)) := by
          funext i k; simp only [setRow, if_neg (Fin.succ_ne_zero i)]
        have hminorv : (fun (i k : Fin r) => setRow M 0 v i.succ (skipIdx j k)) =
            (fun (i k : Fin r) => M i.succ (skipIdx j k)) := by
          funext i k; simp only [setRow, if_neg (Fin.succ_ne_zero i)]
        rw [hrow, hrowu, hrowv, hminor1, hminoru, hminorv, right_distrib]
        if hj : j.val % 2 = 0 then rw [if_pos hj, if_pos hj, if_pos hj]
        else rw [if_neg hj, if_neg hj, if_neg hj, neg_add_distrib]
      · intro i'
        simp only [det]
        rw [← sumFin_add]
        refine sumFin_congr R (fun j => ?_)
        have hne0 : ¬((⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = i'.succ) :=
          fun h => Fin.succ_ne_zero i' h.symm
        have hrow1 : setRow M i'.succ (fun j' => R.add (u j') (v j')) ⟨0, Nat.zero_lt_succ r⟩ j =
            M ⟨0, Nat.zero_lt_succ r⟩ j := by simp only [setRow, if_neg hne0]
        have hrowu : setRow M i'.succ u ⟨0, Nat.zero_lt_succ r⟩ j =
            M ⟨0, Nat.zero_lt_succ r⟩ j := by simp only [setRow, if_neg hne0]
        have hrowv : setRow M i'.succ v ⟨0, Nat.zero_lt_succ r⟩ j =
            M ⟨0, Nat.zero_lt_succ r⟩ j := by simp only [setRow, if_neg hne0]
        have hm : ∀ w : Fin (r + 1) → R.Carrier,
            (fun i k => setRow M i'.succ w i.succ (skipIdx j k)) =
            setRow (fun i k => M i.succ (skipIdx j k)) i' (fun k => w (skipIdx j k)) := by
          intro w; funext i k; simp only [setRow]
          if hi : i = i' then
            rw [if_pos (congrArg Fin.succ hi), if_pos hi]
          else
            rw [if_neg (fun h => hi (Fin.succ_inj.mp h)), if_neg hi]
        rw [hrow1, hrowu, hrowv, hm _, hm u, hm v]; have hd := det_row_add R (fun i k => M i.succ (skipIdx j k)) i' (fun k => u (skipIdx j k)) (fun k => v (skipIdx j k)); rw [hd, R.left_distrib]
        if hj : j.val % 2 = 0 then rw [if_pos hj, if_pos hj, if_pos hj]
        else rw [if_neg hj, if_neg hj, if_neg hj, neg_add_distrib]

private theorem det_row_scale (R : CommRing) :
    ∀ {r : Nat} (M : Mat R r r) (i0 : Fin r) (c : R.Carrier) (u : Fin r → R.Carrier),
      det R (setRow M i0 (fun j => R.mul c (u j))) = R.mul c (det R (setRow M i0 u))
  | 0, _, i0, _, _ => Fin.elim0 i0
  | r + 1, M, i0, c, u => by
      refine Fin.cases ?_ ?_ i0
      · simp only [det]
        rw [sumFin_mul_left]
        refine sumFin_congr R (fun j => ?_)
        have h0 : (0 : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ := rfl
        have hrow1 : setRow M 0 (fun j' => R.mul c (u j')) ⟨0, Nat.zero_lt_succ r⟩ j =
            R.mul c (u j) := by simp only [setRow, if_pos h0.symm]
        have hrowu : setRow M 0 u ⟨0, Nat.zero_lt_succ r⟩ j = u j := by
          simp only [setRow, if_pos h0.symm]
        have hminor1 : (fun (i k : Fin r) => setRow M 0 (fun j' => R.mul c (u j')) i.succ (skipIdx j k)) =
            (fun (i k : Fin r) => M i.succ (skipIdx j k)) := by
          funext i k; simp only [setRow, if_neg (Fin.succ_ne_zero i)]
        have hminoru : (fun (i k : Fin r) => setRow M 0 u i.succ (skipIdx j k)) =
            (fun (i k : Fin r) => M i.succ (skipIdx j k)) := by
          funext i k; simp only [setRow, if_neg (Fin.succ_ne_zero i)]
        rw [hrow1, hrowu, hminor1, hminoru, R.mul_assoc]
        if hj : j.val % 2 = 0 then rw [if_pos hj, if_pos hj]
        else rw [if_neg hj, if_neg hj, mul_neg]
      · intro i'
        simp only [det]
        rw [sumFin_mul_left]
        refine sumFin_congr R (fun j => ?_)
        have hne0 : ¬((⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = i'.succ) :=
          fun h => Fin.succ_ne_zero i' h.symm
        have hrow1 : setRow M i'.succ (fun j' => R.mul c (u j')) ⟨0, Nat.zero_lt_succ r⟩ j =
            M ⟨0, Nat.zero_lt_succ r⟩ j := by simp only [setRow, if_neg hne0]
        have hrowu : setRow M i'.succ u ⟨0, Nat.zero_lt_succ r⟩ j =
            M ⟨0, Nat.zero_lt_succ r⟩ j := by simp only [setRow, if_neg hne0]
        have hm : ∀ w : Fin (r + 1) → R.Carrier,
            (fun i k => setRow M i'.succ w i.succ (skipIdx j k)) =
            setRow (fun i k => M i.succ (skipIdx j k)) i' (fun k => w (skipIdx j k)) := by
          intro w; funext i k; simp only [setRow]
          if hi : i = i' then
            rw [if_pos (congrArg Fin.succ hi), if_pos hi]
          else
            rw [if_neg (fun h => hi (Fin.succ_inj.mp h)), if_neg hi]
        rw [hrow1, hrowu, hm _, hm u]; have hd := det_row_scale R (fun i k => M i.succ (skipIdx j k)) i' c (fun k => u (skipIdx j k)); rw [hd, ← R.mul_assoc,
            R.mul_comm (M ⟨0, Nat.zero_lt_succ r⟩ j) c, R.mul_assoc]
        if hj : j.val % 2 = 0 then rw [if_pos hj, if_pos hj]
        else rw [if_neg hj, if_neg hj, mul_neg]

private theorem det_row_elim_zero (R : CommRing) {p q r : Nat}
    (M M' : Mat R p q) (i0 : Fin p) (c : Fin p → R.Carrier)
    (hrel : ∀ i j, M' i j = R.add (M i j) (R.mul (c i) (M i0 j)))
    (hzero : ∀ (I : Fin r → Fin p) (J : Fin r → Fin q), det R (subMat M I J) = R.zero) :
    ∀ (I : Fin r → Fin p) (J : Fin r → Fin q), det R (subMat M' I J) = R.zero := by
  have hstep : ∀ (k : Nat), k ≤ r →
      ∀ (I : Fin r → Fin p) (J : Fin r → Fin q),
        det R (fun (i : Fin r) (j : Fin r) => if i.val < k then M' (I i) (J j) else M (I i) (J j)) = R.zero := by
    intro k
    induction k with
    | zero =>
        intro _ I J
        have heq : (fun (i : Fin r) (j : Fin r) =>
            if i.val < 0 then M' (I i) (J j) else M (I i) (J j)) = subMat M I J := by
          funext i j; simp only [if_neg (Nat.not_lt_zero i.val), subMat]
        rw [heq]
        exact hzero I J
    | succ k ih =>
        intro hkr I J
        let idx : Fin r := ⟨k, hkr⟩
        let Base : Mat R r r := fun i j => if i.val < k then M' (I i) (J j) else M (I i) (J j)
        have hmat : (fun (i : Fin r) (j : Fin r) =>
            if i.val < k + 1 then M' (I i) (J j) else M (I i) (J j)) =
            setRow Base idx (fun j => R.add (M (I idx) (J j)) (R.mul (c (I idx)) (M i0 (J j)))) := by
          funext i j
          simp only [setRow, Base]
          if hi : i = idx then
            subst hi
            rw [if_pos (Nat.lt_succ_self k), if_pos rfl, hrel]
          else
            rw [if_neg hi]
            have hne : i.val ≠ k := fun h => hi (Fin.ext h)
            if hlt : i.val < k then
              rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
            else
              have hgt : k < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
              rw [if_neg (Nat.not_lt_of_ge hgt), if_neg hlt]
        rw [hmat, det_row_add, det_row_scale]
        have h1 : setRow Base idx (fun j => M (I idx) (J j)) = Base := by
          funext i j
          simp only [setRow, Base]
          if hi : i = idx then
            subst hi; rw [if_pos rfl, if_neg (Nat.lt_irrefl k)]
          else
            rw [if_neg hi]
        let I' : Fin r → Fin p := fun i => if i = idx then i0 else I i
        have h2 : setRow Base idx (fun j => M i0 (J j)) =
            fun (i : Fin r) (j : Fin r) => if i.val < k then M' (I' i) (J j) else M (I' i) (J j) := by
          funext i j
          simp only [setRow, Base, I']
          if hi : i = idx then
            subst hi; rw [if_pos rfl, if_neg (Nat.lt_irrefl k), if_pos rfl]
          else
            rw [if_neg hi, if_neg hi]
        rw [h1, h2, ih (Nat.le_of_lt hkr) I J, ih (Nat.le_of_lt hkr) I' J, mul_zero, add_zero]
  intro I J
  have := hstep r (Nat.le_refl r) I J
  have heq : (fun (i : Fin r) (j : Fin r) =>
      if i.val < r then M' (I i) (J j) else M (I i) (J j)) = subMat M' I J := by
    funext i j; simp only [if_pos i.isLt, subMat]
  rw [heq] at this
  exact this

/-! ### Section 3: Adjacent row duplication/swap for det (for moving row 0 in minor induction) -/

private theorem skipIdx_comm {r : Nat} (a b : Fin (r + 2)) (hab : a.val < b.val) :
    let b' : Fin (r + 1) := ⟨b.val - 1, pred_lt_of_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) hab) b.isLt⟩
    let a' : Fin (r + 1) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    ∀ k : Fin r, skipIdx a (skipIdx b' k) = skipIdx b (skipIdx a' k) := by
  intro b' a' k
  apply Fin.ext
  have hbpos : 0 < b.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
  have hba : a.val ≤ b.val - 1 := Nat.le_sub_one_of_lt hab
  if h1 : k.val < a.val then
    have h2 : k.val < b'.val := Nat.lt_of_lt_of_le h1 hba
    have h3 : k.val < b.val := Nat.lt_trans h1 hab
    have h1' : k.val < a'.val := h1
    simp only [skipIdx, dif_pos h2, dif_pos h1, dif_pos h1', dif_pos h3]
  else
    have h1' : ¬(k.val < a'.val) := h1
    if h2 : k.val < b'.val then
      have h3 : k.val + 1 < b.val := by
        have := Nat.succ_lt_succ h2
        change k.val + 1 < (b.val - 1) + 1 at this
        rwa [Nat.sub_add_cancel hbpos] at this
      simp only [skipIdx, dif_pos h2, dif_neg h1, dif_neg h1', dif_pos h3]
    else
      have h3 : ¬(k.val + 1 < a.val) := fun h => h1 (Nat.lt_of_succ_lt h)
      have h4 : ¬(k.val + 1 < b.val) := by
        intro h
        have hle : b.val - 1 ≤ k.val := Nat.le_of_not_lt h2
        have hle2 : b.val ≤ k.val + 1 := by
          have := Nat.add_le_add_right hle 1
          rwa [Nat.sub_add_cancel hbpos] at this
        exact Nat.not_lt_of_ge hle2 h
      simp only [skipIdx, dif_neg h2, dif_neg h3, dif_neg h1', dif_neg h4]

private theorem det_dup_top (R : CommRing) {r : Nat} (M : Mat R (r + 2) (r + 2))
    (hdup : ∀ j : Fin (r + 2), M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j = M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ j) :
    det R M = R.zero := by
  -- Expand det twice (row 0 and row 1), then rewrite as sumFin_antisym over Fin (r+2) x Fin (r+2)
  let g : Fin (r + 2) → Fin (r + 2) → R.Carrier := fun j l =>
    if hjl : j = l then R.zero
    else
      let term :=
        if hlt : j.val < l.val then
          let l' : Fin (r + 1) := ⟨l.val - 1, pred_lt_of_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) l.isLt⟩
          let v := R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j)
                    (R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ l)
                      (det R (fun i k => M i.succ.succ (skipIdx j (skipIdx l' k)))))
          if (j.val + l'.val) % 2 = 0 then v else R.neg v
        else
          let l' : Fin (r + 1) := ⟨l.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hjl (Fin.ext h.symm))) (Nat.le_of_lt_succ j.isLt)⟩
          let v := R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j)
                    (R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ l)
                      (det R (fun i k => M i.succ.succ (skipIdx j (skipIdx l' k)))))
          if (j.val + l'.val) % 2 = 0 then v else R.neg v
      term
  have hdet_eq : det R M = sumFin R (r + 2) (fun j => sumFin R (r + 2) (fun l => g j l)) := by
    simp only [det]
    refine sumFin_congr R (fun j => ?_)
    rw [sumFin_mul_left]
    -- Show inner sum over Fin (r+1) equals sum over Fin (r+2) of g j l
    have hinner :
        (if j.val % 2 = 0 then
          sumFin R (r + 1) (fun k =>
            R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j)
              (if k.val % 2 = 0 then
                R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                  (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m))))
               else
                R.neg (R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                  (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m)))))))
         else
          R.neg (sumFin R (r + 1) (fun k =>
            R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j)
              (if k.val % 2 = 0 then
                R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                  (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m))))
               else
                R.neg (R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                  (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m))))))))) =
        sumFin R (r + 2) (fun l => g j l) := by
      -- First rewrite sumFin (r+2) (g j) by removing l = j (where g j j = 0)
      have hrm : ∀ (n : Nat) (h : Fin (n + 1) → R.Carrier) (a : Fin (n + 1)),
          h a = R.zero → sumFin R (n + 1) h = sumFin R n (fun k => h (skipIdx a k)) := by
        intro n h a ha
        rw [sumFin_skip R n h a, ha, R.zero_add]
      rw [hrm (r + 1) (fun l => g j l) j (by simp only [g, dif_pos rfl])]
      -- Push outer sign inside sumFin
      have hpush :
          (if j.val % 2 = 0 then
            sumFin R (r + 1) (fun k =>
              R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j)
                (if k.val % 2 = 0 then
                  R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                    (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m))))
                 else
                  R.neg (R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                    (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m)))))))
           else
            R.neg (sumFin R (r + 1) (fun k =>
              R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j)
                (if k.val % 2 = 0 then
                  R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                    (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m))))
                 else
                  R.neg (R.mul (M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩ (skipIdx j k))
                    (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m))))))))) =
          sumFin R (r + 1) (fun k =>
            let v := R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j)
              (R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ (skipIdx j k))
                (det R (fun i m => M i.succ.succ (skipIdx j (skipIdx k m)))))
            if (j.val + k.val) % 2 = 0 then v else R.neg v) := by
        if hj : j.val % 2 = 0 then
          rw [if_pos hj]
          refine sumFin_congr R (fun k => ?_)
          rw [← hdup (skipIdx j k)]
          have hmod : (j.val + k.val) % 2 = k.val % 2 := by
            rw [Nat.add_mod, hj, Nat.zero_add, Nat.mod_mod]
          rw [hmod]
          if hk : k.val % 2 = 0 then rw [if_pos hk, if_pos hk]
          else rw [if_neg hk, if_neg hk, mul_neg]
        else
          rw [if_neg hj, ← sumFin_neg]
          refine sumFin_congr R (fun k => ?_)
          rw [← hdup (skipIdx j k)]
          have hj1 : j.val % 2 = 1 := by
            have hlt2 := Nat.mod_lt j.val (Nat.zero_lt_succ 1)
            match hmv : j.val % 2 with
            | 0 => exact False.elim (hj hmv)
            | 1 => rfl
            | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) (hmv ▸ hlt2))
          if hk : k.val % 2 = 0 then
            have hsum : (j.val + k.val) % 2 = 1 := by rw [Nat.add_mod, hj1, hk]
            rw [if_pos hk, if_neg (by rw [hsum]; decide)]
          else
            have hk1 : k.val % 2 = 1 := by
              have hlt2 := Nat.mod_lt k.val (Nat.zero_lt_succ 1)
              match hmv : k.val % 2 with
              | 0 => exact False.elim (hk hmv)
              | 1 => rfl
              | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) (hmv ▸ hlt2))
            have hsum : (j.val + k.val) % 2 = 0 := by rw [Nat.add_mod, hj1, hk1]
            rw [if_neg hk, if_pos hsum, mul_neg, neg_neg]
      rw [hpush]
      refine sumFin_congr R (fun k => ?_)
      have hne : j ≠ skipIdx j k := fun h => skipIdx_ne j k h.symm
      simp only [g, dif_neg hne]
      if hk : k.val < j.val then
        have hskv : (skipIdx j k).val = k.val := by simp only [skipIdx, dif_pos hk]
        have hnotlt : ¬(j.val < (skipIdx j k).val) := by rw [hskv]; exact Nat.not_lt_of_ge (Nat.le_of_lt hk)
        rw [dif_neg hnotlt]
        simp only [hskv]
      else
        have hskv : (skipIdx j k).val = k.val + 1 := by simp only [skipIdx, dif_neg hk]
        have hlt : j.val < (skipIdx j k).val := by rw [hskv]; exact Nat.lt_succ_of_le (Nat.le_of_not_lt hk)
        rw [dif_pos hlt]
        have hsub : (skipIdx j k).val - 1 = k.val := by rw [hskv]; exact Nat.add_sub_cancel k.val 1
        simp only [hsub]
    exact hinner
  rw [hdet_eq]
  refine sumFin_antisym R (r + 2) g (fun j => by simp only [g, dif_pos rfl]) (fun j l => ?_)
  if hjl : j = l then
    subst hjl; simp only [g, dif_pos rfl, neg_zero]
  else
    have hlj : l ≠ j := fun h => hjl h.symm
    simp only [g, dif_neg hjl, dif_neg hlj]
    if hlt : j.val < l.val then
      have hnotlt : ¬(l.val < j.val) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
      rw [dif_pos hlt, dif_neg hnotlt]
      have hmat : (fun (i : Fin r) (k : Fin r) => M i.succ.succ (skipIdx j (skipIdx ⟨l.val - 1, pred_lt_of_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) l.isLt⟩ k))) =
          (fun (i : Fin r) (k : Fin r) => M i.succ.succ (skipIdx l (skipIdx ⟨j.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnotlt) (fun h => hlj (Fin.ext h.symm))) (Nat.le_of_lt_succ l.isLt)⟩ k))) := by
        funext i k; rw [skipIdx_comm j l hlt k]
      rw [hmat]
      have hmul : R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j) (R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ l) (det R (fun i k => M i.succ.succ (skipIdx l (skipIdx ⟨j.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnotlt) (fun h => hlj (Fin.ext h.symm))) (Nat.le_of_lt_succ l.isLt)⟩ k))))) =
          R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ l) (R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j) (det R (fun i k => M i.succ.succ (skipIdx l (skipIdx ⟨j.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnotlt) (fun h => hlj (Fin.ext h.symm))) (Nat.le_of_lt_succ l.isLt)⟩ k))))) := by
        rw [← R.mul_assoc, R.mul_comm (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j), R.mul_assoc]
      rw [hmul]
      have hlpos : 0 < l.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hpar : (j.val + (l.val - 1)) + 1 = l.val + j.val := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hlpos, Nat.add_comm]
      if hp : (j.val + (l.val - 1)) % 2 = 0 then
        have hp2 : (l.val + j.val) % 2 = 1 := by rw [← hpar, Nat.add_mod, hp]
        rw [if_pos hp, if_neg (by rw [hp2]; decide), neg_neg]
      else
        have hp1 : (j.val + (l.val - 1)) % 2 = 1 := by
          have hlt2 := Nat.mod_lt (j.val + (l.val - 1)) (Nat.zero_lt_succ 1)
          match hmv : (j.val + (l.val - 1)) % 2 with
          | 0 => exact False.elim (hp hmv)
          | 1 => rfl
          | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) (hmv ▸ hlt2))
        have hp2 : (l.val + j.val) % 2 = 0 := by rw [← hpar, Nat.add_mod, hp1]
        rw [if_neg hp, if_pos hp2]
    else
      have hgt : l.val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hjl (Fin.ext h.symm))
      rw [dif_neg hlt, dif_pos hgt]
      have hmat : (fun (i : Fin r) (k : Fin r) => M i.succ.succ (skipIdx l (skipIdx ⟨j.val - 1, pred_lt_of_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) j.isLt⟩ k))) =
          (fun (i : Fin r) (k : Fin r) => M i.succ.succ (skipIdx j (skipIdx ⟨l.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hjl (Fin.ext h.symm))) (Nat.le_of_lt_succ j.isLt)⟩ k))) := by
        funext i k; rw [skipIdx_comm l j hgt k]
      rw [hmat]
      have hmul : R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j) (R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ l) (det R (fun i k => M i.succ.succ (skipIdx j (skipIdx ⟨l.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hjl (Fin.ext h.symm))) (Nat.le_of_lt_succ j.isLt)⟩ k))))) =
          R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ l) (R.mul (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j) (det R (fun i k => M i.succ.succ (skipIdx j (skipIdx ⟨l.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hjl (Fin.ext h.symm))) (Nat.le_of_lt_succ j.isLt)⟩ k))))) := by
        rw [← R.mul_assoc, R.mul_comm (M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j), R.mul_assoc]
      rw [hmul]
      have hjpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      have hpar : (l.val + (j.val - 1)) + 1 = j.val + l.val := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hjpos, Nat.add_comm]
      if hp : (l.val + (j.val - 1)) % 2 = 0 then
        have hp2 : (j.val + l.val) % 2 = 1 := by rw [← hpar, Nat.add_mod, hp]
        rw [if_pos hp, if_neg (by rw [hp2]; decide)]
      else
        have hp1 : (l.val + (j.val - 1)) % 2 = 1 := by
          have hlt2 := Nat.mod_lt (l.val + (j.val - 1)) (Nat.zero_lt_succ 1)
          match hmv : (l.val + (j.val - 1)) % 2 with
          | 0 => exact False.elim (hp hmv)
          | 1 => rfl
          | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) (hmv ▸ hlt2))
        have hp2 : (j.val + l.val) % 2 = 0 := by rw [← hpar, Nat.add_mod, hp1]
        rw [if_neg hp, if_pos hp2, neg_neg]

private theorem det_dup_adj (R : CommRing) :
    ∀ {r : Nat} (M : Mat R (r + 2) (r + 2)) (i0 : Fin (r + 1)),
      (∀ j : Fin (r + 2), M i0.castSucc j = M i0.succ j) → det R M = R.zero
  | 0, M, i0, hdup => by
      have hi0 : i0 = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i0.isLt))
      subst hi0
      exact det_dup_top R M hdup
  | r + 1, M, i0, hdup => by
      revert hdup
      refine Fin.cases ?_ ?_ i0
      · intro hdup; exact det_dup_top R M hdup
      · intro i' hdup
        change sumFin R (r + 3) (fun j =>
          let term := R.mul (M ⟨0, Nat.zero_lt_succ (r + 2)⟩ j) (det R (fun i k => M i.succ (skipIdx j k)))
          if j.val % 2 = 0 then term else R.neg term) = R.zero
        refine Eq.trans (b := sumFin R (r + 3) (fun _ => R.zero)) ?_ (sumFin_zero R (r + 3))
        refine sumFin_congr R (fun j => ?_)
        have hm : det R (fun i k => M i.succ (skipIdx j k)) = R.zero :=
          det_dup_adj R (fun i k => M i.succ (skipIdx j k)) i' (fun k => hdup (skipIdx j k))
        dsimp only
        rw [hm, mul_zero]
        if hj : j.val % 2 = 0 then rw [if_pos hj] else rw [if_neg hj, neg_zero]

private theorem det_swap_adj (R : CommRing) {r : Nat} (M : Mat R (r + 2) (r + 2))
    (i0 : Fin (r + 1)) :
    let M' : Mat R (r + 2) (r + 2) := fun i j =>
      if i = i0.castSucc then M i0.succ j
      else if i = i0.succ then M i0.castSucc j
      else M i j
    det R M' = R.neg (det R M) := by
  intro M'
  let u := fun j => M i0.castSucc j
  let v := fun j => M i0.succ j
  let sumRow := fun j => R.add (u j) (v j)
  let M_both := setRow (setRow M i0.castSucc sumRow) i0.succ sumRow
  have hne : i0.castSucc ≠ i0.succ := fun h => Nat.ne_of_lt (Nat.lt_succ_self i0.val) (congrArg Fin.val h)
  have hboth_zero : det R M_both = R.zero := by
    refine det_dup_adj R M_both i0 (fun j => ?_)
    simp only [M_both, setRow, if_neg hne, if_true]
  -- Expand M_both bilinearly at i0.succ then i0.castSucc
  have hexp : det R M_both = R.add (det R M) (det R M') := by
    simp only [M_both]
    rw [det_row_add R (setRow M i0.castSucc sumRow) i0.succ u v]
    have hset_comm : ∀ (w1 w2 : Fin (r + 2) → R.Carrier),
        setRow (setRow M i0.castSucc w1) i0.succ w2 = setRow (setRow M i0.succ w2) i0.castSucc w1 := by
      intro w1 w2; funext i j; simp only [setRow]
      if h1 : i = i0.succ then
        rw [if_pos h1, if_neg (h1 ▸ hne.symm), if_pos h1]
      else
        rw [if_neg h1]
        if h2 : i = i0.castSucc then rw [if_pos h2, if_pos h2]
        else rw [if_neg h2, if_neg h2, if_neg h1]
    rw [hset_comm sumRow u, det_row_add R (setRow M i0.succ u) i0.castSucc u v,
        hset_comm sumRow v, det_row_add R (setRow M i0.succ v) i0.castSucc u v]
    have hdupu : det R (setRow (setRow M i0.succ u) i0.castSucc u) = R.zero :=
      det_dup_adj R _ i0 (fun j => by simp only [setRow, if_neg hne.symm, if_true])
    have hdupv : det R (setRow (setRow M i0.succ v) i0.castSucc v) = R.zero :=
      det_dup_adj R _ i0 (fun j => by simp only [setRow, if_neg hne.symm, if_true])
    have hM : setRow (setRow M i0.succ v) i0.castSucc u = M := by
      funext i j; simp only [setRow, u, v]
      if h1 : i = i0.castSucc then subst h1; rw [if_pos rfl]
      else
        rw [if_neg h1]
        if h2 : i = i0.succ then subst h2; rw [if_pos rfl]
        else rw [if_neg h2]
    have hM' : setRow (setRow M i0.succ u) i0.castSucc v = M' := by
      funext i j; simp only [setRow, M', u, v]
    rw [hdupu, hdupv, R.zero_add, add_zero, hM, hM', R.add_comm]
  exact eq_neg_of_add_eq_zero R (hexp.symm.trans hboth_zero)

private theorem det_move_row_to_zero (R : CommRing) {r : Nat} (M : Mat R (r + 1) (r + 1))
    (i0 : Fin (r + 1)) :
    let M' : Mat R (r + 1) (r + 1) := fun i j =>
      match i with
      | ⟨0, _⟩ => M i0 j
      | ⟨k + 1, hk⟩ => M (skipIdx i0 ⟨k, Nat.lt_of_succ_lt_succ hk⟩) j
    det R M' = if i0.val % 2 = 0 then det R M else R.neg (det R M) := by
  intro M'
  rcases i0 with ⟨m, hm⟩
  induction m generalizing M with
  | zero =>
      have heq : M' = M := by
        funext i j
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => rfl
        | succ k => simp only [M', skipIdx, dif_neg (Nat.not_lt_zero k)]
      rw [heq]; rfl
  | succ m ih =>
      cases r with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hm))
      | succ r' =>
          let i_adj : Fin (r' + 1) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
          let Mswap : Mat R (r' + 2) (r' + 2) := fun i j =>
            if i = i_adj.castSucc then M i_adj.succ j
            else if i = i_adj.succ then M i_adj.castSucc j
            else M i j
          have hswap : det R Mswap = R.neg (det R M) := det_swap_adj R M i_adj
          have hstep := ih Mswap (Nat.lt_of_succ_lt hm)
          have hMeq : (fun (i : Fin (r' + 2)) (j : Fin (r' + 2)) =>
              match i with
              | ⟨0, _⟩ => Mswap ⟨m, Nat.lt_of_succ_lt hm⟩ j
              | ⟨k + 1, hk⟩ => Mswap (skipIdx ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨k, Nat.lt_of_succ_lt_succ hk⟩) j) = M' := by
            funext i j
            rcases i with ⟨i, hi⟩
            cases i with
            | zero =>
                have heq0 : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (r' + 2)) = i_adj.castSucc := rfl
                simp only [M', Mswap, if_pos heq0]; rfl
            | succ k =>
                simp only [M', Mswap]
                if hlt : k < m then
                  have hlt2 : k < m + 1 := Nat.lt_succ_of_lt hlt
                  simp only [skipIdx, dif_pos hlt, dif_pos hlt2]
                  have hne1 : (⟨k, Nat.lt_trans hlt (Nat.lt_of_succ_lt hm)⟩ : Fin (r' + 2)) ≠ i_adj.castSucc :=
                    fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
                  have hne2 : (⟨k, Nat.lt_trans hlt (Nat.lt_of_succ_lt hm)⟩ : Fin (r' + 2)) ≠ i_adj.succ :=
                    fun h => Nat.ne_of_lt hlt2 (congrArg Fin.val h)
                  rw [if_neg hne1, if_neg hne2]
                else
                  if heq : k = m then
                    subst heq
                    have hlt2 : k < k + 1 := Nat.lt_succ_self k
                    simp only [skipIdx, dif_neg (Nat.lt_irrefl k), dif_pos hlt2]
                    have hne1 : (⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩ : Fin (r' + 2)) ≠ i_adj.castSucc :=
                      fun h => Nat.ne_of_gt (Nat.lt_succ_self k) (congrArg Fin.val h)
                    have heq2 : (⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩ : Fin (r' + 2)) = i_adj.succ := rfl
                    rw [if_neg hne1, if_pos heq2]; rfl
                  else
                    have hgt : m < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => heq h.symm)
                    have hge2 : ¬(k < m + 1) := Nat.not_lt_of_ge hgt
                    simp only [skipIdx, dif_neg hlt, dif_neg hge2]
                    have hne1 : (⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩ : Fin (r' + 2)) ≠ i_adj.castSucc :=
                      fun h => Nat.ne_of_gt (Nat.lt_succ_of_lt hgt) (congrArg Fin.val h)
                    have hne2 : (⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩ : Fin (r' + 2)) ≠ i_adj.succ :=
                      fun h => Nat.ne_of_gt (Nat.succ_lt_succ hgt) (congrArg Fin.val h)
                    rw [if_neg hne1, if_neg hne2]
          change det R M' = _
          have h1 : det R M' = if m % 2 = 0 then det R Mswap else R.neg (det R Mswap) :=
            Eq.trans (congrArg (det R) hMeq.symm) hstep
          rw [h1, hswap]
          if hp : m % 2 = 0 then
            have hp2 : (m + 1) % 2 = 1 := by rw [Nat.add_mod, hp]
            rw [if_pos hp, if_neg (by rw [hp2]; decide)]
          else
            have hp1 : m % 2 = 1 := by
              have hlt2 := Nat.mod_lt m (Nat.zero_lt_succ 1)
              match hmv : m % 2 with
              | 0 => exact False.elim (hp hmv)
              | 1 => rfl
              | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) (hmv ▸ hlt2))
            have hp2 : (m + 1) % 2 = 0 := by rw [Nat.add_mod, hp1]
            rw [if_neg hp, if_pos hp2, neg_neg]

/-! ### Section 4: Vector spaces, linear combinations, and matVec lemmas -/

private theorem linComb_zero (R : CommRing) {n d : Nat} (B : Fin d → Fin n → R.Carrier) :
    linComb R B (vecZero R d) = vecZero R n := by
  funext i
  simp only [linComb, vecZero]
  refine Eq.trans (b := sumFin R d (fun _ => R.zero)) ?_ (sumFin_zero R d)
  exact sumFin_congr R (fun k => zero_mul R (B k i))

private theorem linComb_single (R : CommRing) {n d : Nat} (B : Fin d → Fin n → R.Carrier)
    (k0 : Fin d) :
    linComb R B (fun k => if k = k0 then R.one else R.zero) = B k0 := by
  funext i
  simp only [linComb]
  rw [sumFin_single R d k0 _ (fun k hk => by rw [if_neg hk, zero_mul])]
  rw [if_pos rfl, R.one_mul]

private theorem linComb_concat (R : CommRing) {n r h : Nat}
    (B : Fin r → Fin n → R.Carrier) (Z : Fin h → Fin n → R.Carrier)
    (c : Fin (r + h) → R.Carrier) :
    linComb R (concatVecs B Z) c =
    fun i =>
      R.add (linComb R B (fun k => c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r h)⟩) i)
            (linComb R Z (fun k => c ⟨r + k.val, Nat.add_lt_add_left k.isLt r⟩) i) := by
  funext i
  simp only [linComb]
  rw [sumFin_split R r h]
  congr 1
  · refine sumFin_congr R (fun k => ?_)
    simp only [concatVecs, dif_pos k.isLt]
  · refine sumFin_congr R (fun k => ?_)
    have hge : ¬(r + k.val < r) := Nat.not_lt_of_ge (Nat.le_add_right r k.val)
    simp only [concatVecs, dif_neg hge]
    have hsub : (⟨r + k.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Nat.add_lt_add_left k.isLt r)⟩ : Fin h) = k :=
      Fin.ext (Nat.add_sub_cancel_left r k.val)
    rw [hsub]

private theorem matVec_mul (R : CommRing) {p q r : Nat} (M : Mat R p q) (N : Mat R q r)
    (x : Fin r → R.Carrier) :
    matVec M (matVec N x) = matVec (matMul M N) x := by
  funext i
  simp only [matVec, matMul]
  refine Eq.trans (b := sumFin R q (fun j => sumFin R r (fun k => R.mul (M i j) (R.mul (N j k) (x k))))) ?_ ?_
  · exact sumFin_congr R (fun j => sumFin_mul_left R r (M i j) (fun k => R.mul (N j k) (x k)))
  · rw [sumFin_swap]
    refine sumFin_congr R (fun k => ?_)
    rw [sumFin_mul_right]
    exact sumFin_congr R (fun j => (R.mul_assoc (M i j) (N j k) (x k)).symm)

/-! ### Section 5: Steinitz Exchange Lemma and Basis Dimension Uniqueness -/

private theorem find_nonzero_fin (F : Field) :
    ∀ {d : Nat} (c : Fin d → F.Carrier),
      (∃ k : Fin d, c k ≠ F.zero) ∨ (∀ k : Fin d, c k = F.zero)
  | 0, _ => Or.inr (fun k => Fin.elim0 k)
  | d + 1, c =>
      match F.decEq (c ⟨0, Nat.zero_lt_succ d⟩) F.zero with
      | isFalse hne => Or.inl ⟨⟨0, Nat.zero_lt_succ d⟩, hne⟩
      | isTrue h0 =>
          match find_nonzero_fin F (fun k => c k.succ) with
          | Or.inl ⟨k, hk⟩ => Or.inl ⟨k.succ, hk⟩
          | Or.inr hall => Or.inr (fun k => Fin.cases h0 hall k)

private theorem steinitz_le (F : Field) {n : Nat} :
    ∀ (d1 d2 : Nat) (U : Fin d1 → Fin n → F.Carrier) (W : Fin d2 → Fin n → F.Carrier),
      LinIndep F U →
      (∀ k : Fin d1, ∃ c : Fin d2 → F.Carrier, U k = linComb F.toCommRing W c) →
      d1 ≤ d2 := by
  have hsk := sumFin_skip F.toCommRing
  -- Induct on d1 with explicit coefficient matrix C : Fin d1 → Fin d2 → F.Carrier (no Choice needed!)
  have hmain : ∀ (d1 d2 : Nat) (U : Fin d1 → Fin n → F.Carrier) (W : Fin d2 → Fin n → F.Carrier)
      (C : Fin d1 → Fin d2 → F.Carrier),
      LinIndep F U →
      (∀ k : Fin d1, U k = linComb F.toCommRing W (C k)) →
      d1 ≤ d2 := by
    intro d1
    induction d1 with
    | zero => intro d2 _ _ _ _ _; exact Nat.zero_le d2
    | succ d1 ih =>
        intro d2 U W C hU hC
        have hex : ∃ j0 : Fin d2, C ⟨0, Nat.zero_lt_succ d1⟩ j0 ≠ F.zero := by
          match find_nonzero_fin F (C ⟨0, Nat.zero_lt_succ d1⟩) with
          | Or.inl h => exact h
          | Or.inr hall =>
              have hU0 : U ⟨0, Nat.zero_lt_succ d1⟩ = vecZero F.toCommRing n := by
                rw [hC ⟨0, Nat.zero_lt_succ d1⟩]
                have hcz : C ⟨0, Nat.zero_lt_succ d1⟩ = vecZero F.toCommRing d2 := funext hall
                rw [hcz, linComb_zero]
              have hlin := hU (fun k => if k = ⟨0, Nat.zero_lt_succ d1⟩ then F.one else F.zero)
                (by rw [linComb_single, hU0]) ⟨0, Nat.zero_lt_succ d1⟩
              rw [if_pos rfl] at hlin
              exact False.elim (F.zero_ne_one hlin.symm)
        rcases hex with ⟨j0, hj0⟩
        cases d2 with
        | zero => exact Fin.elim0 j0
        | succ d2' =>
            let c0 := C ⟨0, Nat.zero_lt_succ d1⟩
            let W' : Fin d2' → Fin n → F.Carrier := fun m => W (skipIdx j0 m)
            let α : Fin d1 → F.Carrier := fun k => F.mul (C k.succ j0) (F.inv (c0 j0))
            let U' : Fin d1 → Fin n → F.Carrier := fun k i =>
              F.add (U k.succ i) (F.neg (F.mul (α k) (U ⟨0, Nat.zero_lt_succ d1⟩ i)))
            let C' : Fin d1 → Fin d2' → F.Carrier := fun k m =>
              F.add (C k.succ (skipIdx j0 m)) (F.neg (F.mul (α k) (c0 (skipIdx j0 m))))
            have hU' : LinIndep F U' := by
              intro d hd k
              let d_full : Fin (d1 + 1) → F.Carrier := fun idx =>
                match idx with
                | ⟨0, _⟩ => F.neg (sumFin F.toCommRing d1 (fun j => F.mul (d j) (α j)))
                | ⟨j + 1, hj⟩ => d ⟨j, Nat.lt_of_succ_lt_succ hj⟩
              have hfull : linComb F.toCommRing U d_full = vecZero F.toCommRing n := by
                funext i
                have hdi : linComb F.toCommRing U' d i = F.zero := congrFun hd i
                simp only [linComb, U'] at hdi
                have hexp : sumFin F.toCommRing d1 (fun j => F.mul (d j) (F.add (U j.succ i) (F.neg (F.mul (α j) (U ⟨0, Nat.zero_lt_succ d1⟩ i))))) =
                    F.add (F.mul (F.neg (sumFin F.toCommRing d1 (fun j => F.mul (d j) (α j)))) (U ⟨0, Nat.zero_lt_succ d1⟩ i))
                          (sumFin F.toCommRing d1 (fun j => F.mul (d j) (U j.succ i))) := by
                  rw [F.add_comm, neg_mul, sumFin_mul_right, ← sumFin_neg, ← sumFin_add]
                  refine sumFin_congr F.toCommRing (fun j => ?_)
                  rw [F.left_distrib, mul_neg, ← F.mul_assoc]
                rw [hexp] at hdi
                exact hdi
              have hk0 := hU d_full hfull k.succ
              exact hk0
            have hC' : ∀ k : Fin d1, U' k = linComb F.toCommRing W' (C' k) := by
              intro k; funext i
              simp only [U', C', linComb]
              have hUk : U k.succ i = F.add (F.mul (C k.succ j0) (W j0 i))
                  (sumFin F.toCommRing d2' (fun m => F.mul (C k.succ (skipIdx j0 m)) (W' m i))) := by
                rw [congrFun (hC k.succ) i]; exact hsk d2' (fun m => F.mul (C k.succ m) (W m i)) j0
              have hU0 : U ⟨0, Nat.zero_lt_succ d1⟩ i = F.add (F.mul (c0 j0) (W j0 i))
                  (sumFin F.toCommRing d2' (fun m => F.mul (c0 (skipIdx j0 m)) (W' m i))) := by
                rw [congrFun (hC ⟨0, Nat.zero_lt_succ d1⟩) i]; exact hsk d2' (fun m => F.mul (c0 m) (W m i)) j0
              rw [hUk, hU0, F.left_distrib, ← F.mul_assoc]
              have hcancel : F.mul (α k) (c0 j0) = C k.succ j0 := by
                simp only [α]; rw [F.mul_assoc, field_inv_mul F hj0, mul_one]
              rw [hcancel, neg_add_distrib, add_four, F.add_neg, F.zero_add,
                  sumFin_mul_left, ← sumFin_neg, ← sumFin_add]
              refine sumFin_congr F.toCommRing (fun m => ?_)
              rw [right_distrib, neg_mul, ← F.mul_assoc]
            exact Nat.succ_le_succ (ih d2' U' W' C' hU' hC')
  -- Construct C from ∀ k, ∃ c, ... by induction on d1 (finite Choice in Prop -> Prop is constructive!)
  intro d1
  induction d1 with
  | zero => intro d2 _ _ _ _; exact Nat.zero_le d2
  | succ d1 ih =>
      intro d2 U W hU hspan
      -- Actually, even simpler: extract C by induction on k : Nat <= d1!
      have hexC : ∀ (m : Nat) (U : Fin m → Fin n → F.Carrier),
          (∀ k : Fin m, ∃ c : Fin d2 → F.Carrier, U k = linComb F.toCommRing W c) →
          ∃ C : Fin m → Fin d2 → F.Carrier, ∀ k : Fin m, U k = linComb F.toCommRing W (C k) := by
        intro m
        induction m with
        | zero => intro _ _; exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
        | succ m' ihm =>
            intro U' hsp'
            rcases hsp' ⟨0, Nat.zero_lt_succ m'⟩ with ⟨c0, hc0⟩
            rcases ihm (fun k => U' k.succ) (fun k => hsp' k.succ) with ⟨Ctail, hCtail⟩
            refine ⟨fun k => Fin.cases c0 Ctail k, fun k => Fin.cases hc0 hCtail k⟩
      rcases hexC (d1 + 1) U hspan with ⟨C, hC⟩
      exact hmain (d1 + 1) d2 U W C hU hC

private theorem basis_card_eq (F : Field) {n d1 d2 : Nat}
    {V : (Fin n → F.Carrier) → Prop}
    {B1 : Fin d1 → Fin n → F.Carrier} {B2 : Fin d2 → Fin n → F.Carrier}
    (h1 : IsBasis F V B1) (h2 : IsBasis F V B2) : d1 = d2 :=
  Nat.le_antisymm
    (steinitz_le F d1 d2 B1 B2 h1.2.1 (fun k => h2.2.2 (B1 k) (h1.1 k)))
    (steinitz_le F d2 d1 B2 B1 h2.2.1 (fun k => h1.2.2 (B2 k) (h2.1 k)))

/-! ### Section 6: Row-0 duplication/addition invariance and Gaussian Elimination -/

private theorem det_dup_row0 (R : CommRing) {r : Nat} (M : Mat R (r + 2) (r + 2))
    (i0 : Fin (r + 1)) (hdup : ∀ j : Fin (r + 2), M ⟨0, Nat.zero_lt_succ (r + 1)⟩ j = M i0.succ j) :
    det R M = R.zero := by
  have hmove := det_move_row_to_zero R M i0.succ
  let M' : Mat R (r + 2) (r + 2) := fun i j =>
    match i with
    | ⟨0, _⟩ => M i0.succ j
    | ⟨k + 1, hk⟩ => M (skipIdx i0.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩) j
  have htop : det R M' = R.zero := by
    refine det_dup_top R M' (fun j => ?_)
    have hlt : 0 < i0.succ.val := Nat.zero_lt_succ i0.val
    simp only [M', skipIdx, dif_pos hlt]
    exact (hdup j).symm
  change det R M' = _ at hmove
  rw [htop] at hmove
  if hp : i0.succ.val % 2 = 0 then
    rw [if_pos hp] at hmove; exact hmove.symm
  else
    rw [if_neg hp] at hmove
    have h1 := congrArg R.neg hmove
    rw [neg_zero, neg_neg] at h1
    exact h1.symm

private theorem det_add_row0_mul (R : CommRing) {r : Nat} (M M' : Mat R (r + 1) (r + 1))
    (c : Fin r → R.Carrier)
    (h0 : ∀ j, M' ⟨0, Nat.zero_lt_succ r⟩ j = M ⟨0, Nat.zero_lt_succ r⟩ j)
    (hsucc : ∀ (i : Fin r) (j : Fin (r + 1)),
      M' i.succ j = R.add (M i.succ j) (R.mul (c i) (M ⟨0, Nat.zero_lt_succ r⟩ j))) :
    det R M' = det R M := by
  have hstep : ∀ (k : Nat), k ≤ r →
      det R (fun (i : Fin (r + 1)) (j : Fin (r + 1)) =>
        match i with
        | ⟨0, _⟩ => M ⟨0, Nat.zero_lt_succ r⟩ j
        | ⟨m + 1, hm⟩ => if m < k then M' ⟨m + 1, hm⟩ j else M ⟨m + 1, hm⟩ j) = det R M := by
    intro k
    induction k with
    | zero =>
        intro _
        congr 1; funext i j
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => rfl
        | succ m => simp only [if_neg (Nat.not_lt_zero m)]
    | succ k ih =>
        intro hkr
        cases r with
        | zero => exact False.elim (Nat.not_lt_zero k hkr)
        | succ r' =>
            let idx : Fin (r' + 2) := ⟨k + 1, Nat.succ_lt_succ hkr⟩
            let Base : Mat R (r' + 2) (r' + 2) := fun i j =>
              match i with
              | ⟨0, _⟩ => M ⟨0, Nat.zero_lt_succ (r' + 1)⟩ j
              | ⟨m + 1, hm⟩ => if m < k then M' ⟨m + 1, hm⟩ j else M ⟨m + 1, hm⟩ j
            have hmat : (fun (i : Fin (r' + 2)) (j : Fin (r' + 2)) =>
                match i with
                | ⟨0, _⟩ => M ⟨0, Nat.zero_lt_succ (r' + 1)⟩ j
                | ⟨m + 1, hm⟩ => if m < k + 1 then M' ⟨m + 1, hm⟩ j else M ⟨m + 1, hm⟩ j) =
                setRow Base idx (fun j => R.add (M idx j) (R.mul (c ⟨k, hkr⟩) (M ⟨0, Nat.zero_lt_succ (r' + 1)⟩ j))) := by
              funext i j
              rcases i with ⟨i, hi⟩
              cases i with
              | zero =>
                  have hne : (⟨0, hi⟩ : Fin (r' + 2)) ≠ idx := fun h => Nat.noConfusion (congrArg Fin.val h)
                  simp only [setRow, if_neg hne, Base]
              | succ m =>
                  simp only [setRow, Base]
                  if hm : m = k then
                    subst hm
                    rw [if_pos (Nat.lt_succ_self m), if_pos rfl]
                    exact hsucc ⟨m, hkr⟩ j
                  else
                    have hne : (⟨m + 1, hi⟩ : Fin (r' + 2)) ≠ idx := fun h => hm (Nat.succ.inj (congrArg Fin.val h))
                    rw [if_neg hne]
                    if hlt : m < k then
                      rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
                    else
                      have hgt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hm h.symm)
                      rw [if_neg (Nat.not_lt_of_ge hgt), if_neg hlt]
            change det R (fun (i : Fin (r' + 2)) (j : Fin (r' + 2)) => match i with | ⟨0, _⟩ => M ⟨0, Nat.zero_lt_succ (r' + 1)⟩ j | ⟨m + 1, hm⟩ => if m < k + 1 then M' ⟨m + 1, hm⟩ j else M ⟨m + 1, hm⟩ j) = det R M; rw [hmat, det_row_add, det_row_scale]
            have h1 : setRow Base idx (fun j => M idx j) = Base := by
              funext i j
              rcases i with ⟨i, hi⟩
              cases i with
              | zero =>
                  have hne : (⟨0, hi⟩ : Fin (r' + 2)) ≠ idx := fun h => Nat.noConfusion (congrArg Fin.val h)
                  simp only [setRow, if_neg hne, Base]
              | succ m =>
                  simp only [setRow, Base]
                  if hm : m = k then
                    subst hm; rw [if_pos rfl, if_neg (Nat.lt_irrefl m)]
                  else
                    have hne : (⟨m + 1, hi⟩ : Fin (r' + 2)) ≠ idx := fun h => hm (Nat.succ.inj (congrArg Fin.val h))
                    rw [if_neg hne]
            have h2 : det R (setRow Base idx (fun j => M ⟨0, Nat.zero_lt_succ (r' + 1)⟩ j)) = R.zero := by
              refine det_dup_row0 R _ ⟨k, hkr⟩ (fun j => ?_)
              have hne : (⟨0, Nat.zero_lt_succ (r' + 1)⟩ : Fin (r' + 2)) ≠ idx := fun h => Nat.noConfusion (congrArg Fin.val h)
              have hsucc_eq : (⟨k, hkr⟩ : Fin (r' + 1)).succ = idx := rfl
              simp only [setRow, if_neg hne, if_pos hsucc_eq, Base]
            rw [h1, h2, mul_zero, add_zero]
            exact ih (Nat.le_of_lt hkr)
  have heq : (fun (i : Fin (r + 1)) (j : Fin (r + 1)) =>
      match i with
      | ⟨0, _⟩ => M ⟨0, Nat.zero_lt_succ r⟩ j
      | ⟨m + 1, hm⟩ => if m < r then M' ⟨m + 1, hm⟩ j else M ⟨m + 1, hm⟩ j) = M' := by
    funext i j
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => exact (h0 j).symm
    | succ m => simp only [if_pos (Nat.lt_of_succ_lt_succ hi)]
  rw [← heq]
  exact hstep r (Nat.le_refl r)

private theorem find_nonzero_mat (F : Field) :
    ∀ {p q : Nat} (M : Mat F.toCommRing p q),
      (∃ (i : Fin p) (j : Fin q), M i j ≠ F.zero) ∨ (∀ i j, M i j = F.zero)
  | 0, _, _ => Or.inr (fun i => Fin.elim0 i)
  | p + 1, _, M =>
      match find_nonzero_fin F (M ⟨0, Nat.zero_lt_succ p⟩) with
      | Or.inl ⟨j, hj⟩ => Or.inl ⟨⟨0, Nat.zero_lt_succ p⟩, j, hj⟩
      | Or.inr h0 =>
          match find_nonzero_mat F (fun (i : Fin p) j => M i.succ j) with
          | Or.inl ⟨i, j, hij⟩ => Or.inl ⟨i.succ, j, hij⟩
          | Or.inr hrest => Or.inr (fun i => Fin.cases h0 hrest i)

private def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapFin_invol {n : Nat} (a b x : Fin n) : swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  if h1 : x = a then
    subst h1; rw [if_pos rfl]
    if h2 : b = x then subst h2; rw [if_pos rfl]
    else rw [if_neg h2, if_pos rfl]
  else
    rw [if_neg h1]
    if h2 : x = b then
      subst h2; rw [if_pos rfl, if_pos rfl]
    else
      rw [if_neg h2, if_neg h1, if_neg h2]

private def stdBasis (R : CommRing) (q : Nat) : Fin q → Fin q → R.Carrier :=
  fun k j => if k = j then R.one else R.zero

private theorem stdBasis_isBasis (F : Field) (q : Nat) :
    IsBasis F (fun _ : Fin q → F.Carrier => True) (stdBasis F.toCommRing q) := by
  refine ⟨fun _ => trivial, ?_, ?_⟩
  · intro c hc k
    have hki : linComb F.toCommRing (stdBasis F.toCommRing q) c k = F.zero := congrFun hc k
    simp only [linComb, stdBasis] at hki
    rw [sumFin_single F.toCommRing q k _ (fun j hj => by rw [if_neg hj, mul_zero])] at hki
    rw [if_pos rfl, mul_one] at hki
    exact hki
  · intro v _
    refine ⟨v, ?_⟩
    funext i
    simp only [linComb, stdBasis]
    rw [sumFin_single F.toCommRing q i _ (fun j hj => by rw [if_neg hj, mul_zero])]
    rw [if_pos rfl, mul_one]

private theorem find_fin_zero :
    ∀ {r p : Nat} (I : Fin r → Fin (p + 1)),
      (∃ a : Fin r, I a = ⟨0, Nat.zero_lt_succ p⟩) ∨ (∀ a : Fin r, I a ≠ ⟨0, Nat.zero_lt_succ p⟩)
  | 0, _, _ => Or.inr (fun a => Fin.elim0 a)
  | r + 1, p, I =>
      if h0 : I ⟨0, Nat.zero_lt_succ r⟩ = ⟨0, Nat.zero_lt_succ p⟩ then
        Or.inl ⟨⟨0, Nat.zero_lt_succ r⟩, h0⟩
      else
        match find_fin_zero (fun a : Fin r => I a.succ) with
        | Or.inl ⟨a, ha⟩ => Or.inl ⟨a.succ, ha⟩
        | Or.inr hall => Or.inr (fun a => Fin.cases h0 hall a)

private theorem pred_of_ne_zero {p : Nat} (i : Fin (p + 1)) (hne : i ≠ ⟨0, Nat.zero_lt_succ p⟩) :
    ∃ i' : Fin p, i = i'.succ := by
  revert hne
  refine Fin.cases ?_ ?_ i
  · intro hne; exact False.elim (hne rfl)
  · intro i' _; exact ⟨i', rfl⟩

/-- Gaussian elimination rank-nullity & minor theorem (constructive, zero Classical.choice). -/
private theorem mat_rank_decomp (F : Field) :
    ∀ (p q : Nat) (M : Mat F.toCommRing p q),
      ∃ r : Nat,
        r ≤ p ∧ r ≤ q ∧
        (∃ B_im : Fin r → Fin p → F.Carrier, IsBasis F (ImSub F M) B_im) ∧
        (∃ B_ker : Fin (q - r) → Fin q → F.Carrier, IsBasis F (KerSub F M) B_ker) ∧
        (∃ (I : Fin r → Fin p) (J : Fin r → Fin q), det F.toCommRing (subMat M I J) ≠ F.zero) ∧
        (∀ (r' : Nat), r < r' → ∀ (I : Fin r' → Fin p) (J : Fin r' → Fin q),
          det F.toCommRing (subMat M I J) = F.zero) := by
  intro p
  induction p with
  | zero =>
      intro q M
      refine ⟨0, Nat.le_refl 0, Nat.zero_le q, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun _ _ k => Fin.elim0 k, ?_⟩
        intro v _; refine ⟨fun k => Fin.elim0 k, funext (fun i => Fin.elim0 i)⟩
      · refine ⟨stdBasis F.toCommRing q, fun k => funext (fun i => Fin.elim0 i),
          (stdBasis_isBasis F q).2.1, fun v _ => (stdBasis_isBasis F q).2.2 v trivial⟩
      · exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun h => F.zero_ne_one h.symm⟩
      · intro r' hr' I _
        exact Fin.elim0 (I ⟨0, hr'⟩)
  | succ p ih =>
      intro q M
      match find_nonzero_mat F M with
      | Or.inr hall =>
          -- M is the zero matrix, rank = 0
          refine ⟨0, Nat.zero_le _, Nat.zero_le q, ?_, ?_, ?_, ?_⟩
          · refine ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun _ _ k => Fin.elim0 k, ?_⟩
            intro v ⟨x, hx⟩
            refine ⟨fun k => Fin.elim0 k, ?_⟩
            rw [← hx]; funext i; simp only [matVec, linComb, sumFin]
            refine Eq.trans (b := sumFin F.toCommRing q (fun _ => F.zero)) ?_ (sumFin_zero F.toCommRing q)
            exact sumFin_congr F.toCommRing (fun j => by rw [hall i j, zero_mul])
          · refine ⟨stdBasis F.toCommRing q, ?_, (stdBasis_isBasis F q).2.1, fun v _ => (stdBasis_isBasis F q).2.2 v trivial⟩
            intro k; funext i; simp only [matVec, vecZero]
            refine Eq.trans (b := sumFin F.toCommRing q (fun _ => F.zero)) ?_ (sumFin_zero F.toCommRing q)
            exact sumFin_congr F.toCommRing (fun j => by rw [hall i j, zero_mul])
          · exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun h => F.zero_ne_one h.symm⟩
          · intro r' hr' I J
            cases r' with
            | zero => exact False.elim (Nat.not_lt_zero 0 hr')
            | succ r'' =>
                exact det_row_zero F.toCommRing (subMat M I J) ⟨0, Nat.zero_lt_succ r''⟩
                  (fun j => hall (I ⟨0, Nat.zero_lt_succ r''⟩) (J j))
      | Or.inl ⟨i0, j0, hij0⟩ =>
          cases q with
          | zero => exact Fin.elim0 j0
          | succ q' =>
              let σr : Fin (p + 1) → Fin (p + 1) := swapFin i0 ⟨0, Nat.zero_lt_succ p⟩
              let σc : Fin (q' + 1) → Fin (q' + 1) := swapFin j0 ⟨0, Nat.zero_lt_succ q'⟩
              let M1 : Mat F.toCommRing (p + 1) (q' + 1) := fun i j => M (σr i) (σc j)
              have hM1_00 : M1 ⟨0, Nat.zero_lt_succ p⟩ ⟨0, Nat.zero_lt_succ q'⟩ ≠ F.zero := by
                have hr0 : σr ⟨0, Nat.zero_lt_succ p⟩ = i0 := by
                  simp only [σr, swapFin]
                  if h : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = i0 then simp only [h, if_true]
                  else simp only [h, if_false, if_true]
                have hc0 : σc ⟨0, Nat.zero_lt_succ q'⟩ = j0 := by
                  simp only [σc, swapFin]
                  if h : (⟨0, Nat.zero_lt_succ q'⟩ : Fin (q' + 1)) = j0 then simp only [h, if_true]
                  else simp only [h, if_false, if_true]
                simp only [M1, hr0, hc0]; exact hij0
              let a : F.Carrier := M1 ⟨0, Nat.zero_lt_succ p⟩ ⟨0, Nat.zero_lt_succ q'⟩
              let coeff : Fin (p + 1) → F.Carrier := fun i =>
                match i with
                | ⟨0, _⟩ => F.zero
                | ⟨k + 1, hk⟩ => F.neg (F.mul (M1 ⟨k + 1, hk⟩ ⟨0, Nat.zero_lt_succ q'⟩) (F.inv a))
              let M2 : Mat F.toCommRing (p + 1) (q' + 1) := fun i j =>
                F.add (M1 i j) (F.mul (coeff i) (M1 ⟨0, Nat.zero_lt_succ p⟩ j))
              have hM2_0 : ∀ j, M2 ⟨0, Nat.zero_lt_succ p⟩ j = M1 ⟨0, Nat.zero_lt_succ p⟩ j := by
                intro j; simp only [M2, coeff, zero_mul, add_zero]
              have hM2_col0 : ∀ i : Fin p, M2 i.succ ⟨0, Nat.zero_lt_succ q'⟩ = F.zero := by
                intro i; simp only [M2, coeff, Fin.succ]
                rw [neg_mul, F.mul_assoc, field_inv_mul F hM1_00, mul_one, F.add_neg]
              let N : Mat F.toCommRing p q' := fun i j => M2 i.succ j.succ
              rcases ih q' N with ⟨rN, hrNp, hrNq, ⟨BN_im, hBN_im⟩, ⟨BN_ker, hBN_ker⟩, ⟨IN, JN, hdetN⟩, hzeroN⟩
              -- First prove the 4 properties for M2 (rank = rN + 1)
              have hM2_im : ∃ B2_im : Fin (rN + 1) → Fin (p + 1) → F.Carrier, IsBasis F (ImSub F M2) B2_im := by
                -- Extract preimages xN_k in F^{q'} with matVec N (xN_k) = BN_im k
                have hexX : ∀ (m : Nat) (U : Fin m → Fin p → F.Carrier),
                    (∀ k : Fin m, ImSub F N (U k)) →
                    ∃ X : Fin m → Fin q' → F.Carrier, ∀ k : Fin m, matVec N (X k) = U k := by
                  intro m; induction m with
                  | zero => intro _ _; exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
                  | succ m' ihm =>
                      intro U hU
                      rcases hU ⟨0, Nat.zero_lt_succ m'⟩ with ⟨x0, hx0⟩
                      rcases ihm (fun k => U k.succ) (fun k => hU k.succ) with ⟨Xt, hXt⟩
                      exact ⟨fun k => Fin.cases x0 Xt k, fun k => Fin.cases hx0 hXt k⟩
                rcases hexX rN BN_im hBN_im.1 with ⟨XN, hXN⟩
                let e0 : Fin (q' + 1) → F.Carrier := fun j => if j = ⟨0, Nat.zero_lt_succ q'⟩ then F.one else F.zero
                let liftX : Fin rN → Fin (q' + 1) → F.Carrier := fun k j =>
                  match j with | ⟨0, _⟩ => F.zero | ⟨m + 1, hm⟩ => XN k ⟨m, Nat.lt_of_succ_lt_succ hm⟩
                let B2_im : Fin (rN + 1) → Fin (p + 1) → F.Carrier := fun k =>
                  Fin.cases (matVec M2 e0) (fun k' => matVec M2 (liftX k')) k
                have hcol0 : matVec M2 e0 = fun i => if i = ⟨0, Nat.zero_lt_succ p⟩ then a else F.zero := by
                  funext i; simp only [matVec, e0]
                  rw [sumFin_single F.toCommRing (q' + 1) ⟨0, Nat.zero_lt_succ q'⟩ _ (fun j hj => by rw [if_neg hj, mul_zero])]
                  rw [if_pos rfl, mul_one]
                  refine Fin.cases ?_ ?_ i
                  · change M2 ⟨0, Nat.zero_lt_succ p⟩ ⟨0, Nat.zero_lt_succ q'⟩ =
                      if (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = ⟨0, Nat.zero_lt_succ p⟩ then a else F.zero
                    rw [if_pos rfl]; exact hM2_0 ⟨0, Nat.zero_lt_succ q'⟩
                  · intro i'
                    have hne : i'.succ ≠ ⟨0, Nat.zero_lt_succ p⟩ := Fin.succ_ne_zero i'
                    rw [if_neg hne]; exact hM2_col0 i'
                have hlift_succ : ∀ (k : Fin rN) (i : Fin p), matVec M2 (liftX k) i.succ = BN_im k i := by
                  intro k i
                  rw [← hXN k]; simp only [matVec, sumFin, liftX, mul_zero, F.zero_add]; rfl
                refine ⟨B2_im, ?_, ?_, ?_⟩
                · intro k; refine Fin.cases ?_ ?_ k
                  · exact ⟨e0, rfl⟩
                  · intro k'; exact ⟨liftX k', rfl⟩
                · intro c hc
                  have htail : linComb F.toCommRing BN_im (fun k => c k.succ) = vecZero F.toCommRing p := by
                    funext i
                    have hi := congrFun hc i.succ
                    simp only [linComb, sumFin, B2_im, vecZero] at hi ⊢
                    have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ p⟩ := Fin.succ_ne_zero i
                    have h0_eq : (⟨0, Nat.zero_lt_succ rN⟩ : Fin (rN + 1)) = 0 := rfl
                    rw [h0_eq] at hi
                    simp only [Fin.cases_zero, Fin.cases_succ, hcol0, if_neg hne, mul_zero, F.zero_add] at hi
                    refine Eq.trans (b := sumFin F.toCommRing rN (fun k => F.mul (c k.succ) (matVec M2 (liftX k) i.succ))) ?_ hi
                    exact sumFin_congr F.toCommRing (fun k => by rw [hlift_succ k i])
                  have hctail : ∀ k : Fin rN, c k.succ = F.zero := hBN_im.2.1 _ htail
                  have hc0 : c ⟨0, Nat.zero_lt_succ rN⟩ = F.zero := by
                    have h0 := congrFun hc ⟨0, Nat.zero_lt_succ p⟩
                    simp only [linComb, sumFin, B2_im, vecZero] at h0
                    have h0_eq : (⟨0, Nat.zero_lt_succ rN⟩ : Fin (rN + 1)) = 0 := rfl
                    rw [h0_eq] at h0
                    simp only [Fin.cases_zero, Fin.cases_succ] at h0
                    have hz : sumFin F.toCommRing rN (fun k => F.mul (c k.succ) (matVec M2 (liftX k) ⟨0, Nat.zero_lt_succ p⟩)) = F.zero := by
                      refine Eq.trans (b := sumFin F.toCommRing rN (fun _ => F.zero)) ?_ (sumFin_zero F.toCommRing rN)
                      exact sumFin_congr F.toCommRing (fun k => by rw [hctail k, zero_mul])
                    rw [hz, add_zero, hcol0] at h0
                    simp only [if_true] at h0
                    match field_mul_eq_zero F h0 with
                    | Or.inl h => exact h
                    | Or.inr ha => exact False.elim (hM1_00 ha)
                  intro k; exact Fin.cases hc0 hctail k
                · intro v ⟨x, hx⟩
                  have hv_tail : ImSub F N (fun i => v i.succ) := by
                    refine ⟨fun j => x j.succ, ?_⟩
                    funext i; rw [← hx]; simp only [matVec, sumFin]
                    rw [hM2_col0 i, zero_mul, F.zero_add]
                  rcases hBN_im.2.2 _ hv_tail with ⟨ct, hct⟩
                  let diff0 := F.add (v ⟨0, Nat.zero_lt_succ p⟩)
                    (F.neg (sumFin F.toCommRing rN (fun k => F.mul (ct k) (matVec M2 (liftX k) ⟨0, Nat.zero_lt_succ p⟩))))
                  let c0 := F.mul diff0 (F.inv a)
                  refine ⟨fun k => Fin.cases c0 ct k, ?_⟩
                  funext i; refine Fin.cases ?_ ?_ i
                  · change v ⟨0, Nat.zero_lt_succ p⟩ = linComb F.toCommRing B2_im (fun k => Fin.cases c0 ct k) ⟨0, Nat.zero_lt_succ p⟩
                    simp only [linComb, sumFin, B2_im]
                    have h0_eq : (⟨0, Nat.zero_lt_succ rN⟩ : Fin (rN + 1)) = 0 := rfl
                    rw [h0_eq]
                    simp only [Fin.cases_zero, Fin.cases_succ, hcol0, if_true]
                    have hc0a : F.mul c0 a = diff0 := by
                      simp only [c0]; rw [F.mul_assoc, field_inv_mul F hM1_00, mul_one]
                    rw [hc0a]; simp only [diff0]
                    rw [F.add_assoc, neg_add, add_zero]
                  · intro i'
                    simp only [linComb, sumFin, B2_im]
                    have h0_eq : (⟨0, Nat.zero_lt_succ rN⟩ : Fin (rN + 1)) = 0 := rfl
                    have hne : i'.succ ≠ ⟨0, Nat.zero_lt_succ p⟩ := Fin.succ_ne_zero i'
                    rw [h0_eq]
                    simp only [Fin.cases_zero, Fin.cases_succ, hcol0, if_neg hne, mul_zero, F.zero_add]
                    rw [congrFun hct i']
                    simp only [linComb]
                    exact sumFin_congr F.toCommRing (fun k => by rw [hlift_succ k i'])
              have hM2_ker : ∃ B2_ker : Fin (q' - rN) → Fin (q' + 1) → F.Carrier, IsBasis F (KerSub F M2) B2_ker := by
                let liftK : Fin (q' - rN) → Fin (q' + 1) → F.Carrier := fun k j =>
                  match j with
                  | ⟨0, _⟩ => F.neg (F.mul (F.inv a) (sumFin F.toCommRing q' (fun m => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ) (BN_ker k m))))
                  | ⟨m + 1, hm⟩ => BN_ker k ⟨m, Nat.lt_of_succ_lt_succ hm⟩
                refine ⟨liftK, ?_, ?_, ?_⟩
                · intro k; funext i; refine Fin.cases ?_ ?_ i
                  · change matVec M2 (liftK k) ⟨0, Nat.zero_lt_succ p⟩ = F.zero
                    simp only [matVec, sumFin, liftK]
                    rw [hM2_0 ⟨0, Nat.zero_lt_succ q'⟩, mul_neg, ← F.mul_assoc, F.mul_inv a hM1_00,
                        F.one_mul]
                    exact neg_add F.toCommRing _
                  · intro i'
                    simp only [matVec, sumFin, liftK, vecZero]
                    rw [hM2_col0 i', zero_mul, F.zero_add]
                    exact congrFun (hBN_ker.1 k) i'
                · intro c hc
                  have htail : linComb F.toCommRing BN_ker c = vecZero F.toCommRing q' := by
                    funext m; exact congrFun hc m.succ
                  exact hBN_ker.2.1 c htail
                · intro x hx
                  have hx_tail : KerSub F N (fun m => x m.succ) := by
                    funext i
                    have hi := congrFun hx i.succ
                    simp only [matVec, sumFin, vecZero] at hi ⊢
                    rw [hM2_col0 i, zero_mul, F.zero_add] at hi
                    exact hi
                  rcases hBN_ker.2.2 _ hx_tail with ⟨c, hc⟩
                  refine ⟨c, ?_⟩
                  funext j; refine Fin.cases ?_ ?_ j
                  · -- Show x 0 = linComb liftK c 0 using row 0 of M2 * x = 0 and M2 * (linComb liftK c) = 0
                    have h0x := congrFun hx ⟨0, Nat.zero_lt_succ p⟩
                    simp only [matVec, sumFin, vecZero] at h0x
                    rw [hM2_0 ⟨0, Nat.zero_lt_succ q'⟩] at h0x
                    have htail_eq : sumFin F.toCommRing q' (fun m => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ) (x m.succ)) =
                        sumFin F.toCommRing q' (fun m => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ) (linComb F.toCommRing BN_ker c m)) :=
                      sumFin_congr F.toCommRing (fun m => by rw [congrFun hc m])
                    rw [htail_eq] at h0x
                    have hx0_neg : F.mul a (x ⟨0, Nat.zero_lt_succ q'⟩) =
                        F.neg (sumFin F.toCommRing q' (fun m => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ) (linComb F.toCommRing BN_ker c m))) := by
                      rw [F.add_comm] at h0x; exact eq_neg_of_add_eq_zero F.toCommRing h0x
                    have hx0 : x ⟨0, Nat.zero_lt_succ q'⟩ =
                        F.neg (F.mul (F.inv a) (sumFin F.toCommRing q' (fun m => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ) (linComb F.toCommRing BN_ker c m)))) := by
                      have h1 := congrArg (F.mul (F.inv a)) hx0_neg
                      rw [← F.mul_assoc, field_inv_mul F hM1_00, F.one_mul, mul_neg] at h1
                      exact h1
                    change x ⟨0, Nat.zero_lt_succ q'⟩ = linComb F.toCommRing liftK c ⟨0, Nat.zero_lt_succ q'⟩
                    rw [hx0]
                    simp only [linComb, liftK]
                    -- Swap sum over q' and sum over (q' - rN)
                    have hsw : sumFin F.toCommRing q' (fun m => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ)
                        (sumFin F.toCommRing (q' - rN) (fun k => F.mul (c k) (BN_ker k m)))) =
                        sumFin F.toCommRing (q' - rN) (fun k => F.mul (c k)
                        (sumFin F.toCommRing q' (fun m => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ) (BN_ker k m)))) := by
                      refine Eq.trans (b := sumFin F.toCommRing q' (fun m => sumFin F.toCommRing (q' - rN) (fun k => F.mul (M2 ⟨0, Nat.zero_lt_succ p⟩ m.succ) (F.mul (c k) (BN_ker k m))))) ?_ ?_
                      · exact sumFin_congr F.toCommRing (fun m => sumFin_mul_left F.toCommRing _ _ _)
                      · rw [sumFin_swap]
                        refine sumFin_congr F.toCommRing (fun k => ?_)
                        rw [sumFin_mul_left]
                        exact sumFin_congr F.toCommRing (fun m => by rw [← F.mul_assoc, F.mul_comm (M2 _ _) (c k), F.mul_assoc])
                    rw [hsw, sumFin_mul_left, ← sumFin_neg]
                    refine sumFin_congr F.toCommRing (fun k => ?_)
                    rw [← F.mul_assoc, F.mul_comm (F.inv a) (c k), F.mul_assoc, ← mul_neg]
                  · intro m; exact congrFun hc m
              have hM2_det : ∃ (I2 : Fin (rN + 1) → Fin (p + 1)) (J2 : Fin (rN + 1) → Fin (q' + 1)),
                  I2 ⟨0, Nat.zero_lt_succ rN⟩ = ⟨0, Nat.zero_lt_succ p⟩ ∧
                  det F.toCommRing (subMat M2 I2 J2) ≠ F.zero := by
                let I2 : Fin (rN + 1) → Fin (p + 1) := fun i => Fin.cases ⟨0, Nat.zero_lt_succ p⟩ (fun i' => (IN i').succ) i
                let J2 : Fin (rN + 1) → Fin (q' + 1) := fun j => Fin.cases ⟨0, Nat.zero_lt_succ q'⟩ (fun j' => (JN j').succ) j
                refine ⟨I2, J2, rfl, ?_⟩
                have hsing := det_col_singleton F.toCommRing (subMat M2 I2 J2) ⟨0, Nat.zero_lt_succ rN⟩
                  (fun i => hM2_col0 (IN i))
                simp only [Nat.zero_mod] at hsing
                have hsub : (fun (i : Fin rN) (k : Fin rN) => subMat M2 I2 J2 i.succ (skipIdx ⟨0, Nat.zero_lt_succ rN⟩ k)) = subMat N IN JN := by
                  funext i k; simp only [subMat, I2, J2, skipIdx, dif_neg (Nat.not_lt_zero k.val), N]; rfl
                rw [hsing, hsub]
                have h00 : subMat M2 I2 J2 ⟨0, Nat.zero_lt_succ rN⟩ ⟨0, Nat.zero_lt_succ rN⟩ = a := hM2_0 ⟨0, Nat.zero_lt_succ q'⟩
                rw [h00]
                exact field_mul_ne_zero F hM1_00 hdetN
              have hM2_zero : ∀ (r' : Nat), rN + 1 < r' →
                  ∀ (I : Fin r' → Fin (p + 1)) (J : Fin r' → Fin (q' + 1)),
                    det F.toCommRing (subMat M2 I J) = F.zero := by
                intro r' hr' I J
                match find_fin_zero I with
                | Or.inr hno0 =>
                    match find_fin_zero J with
                    | Or.inl ⟨b, hb⟩ =>
                        refine det_col_zero F.toCommRing (subMat M2 I J) b (fun i => ?_)
                        rcases pred_of_ne_zero (I i) (hno0 i) with ⟨i', hi'⟩
                        simp only [subMat, hb, hi']; exact hM2_col0 i'
                    | Or.inr hno0J =>
                        have hexI : ∃ I' : Fin r' → Fin p, ∀ i, I i = (I' i).succ := by
                          refine ⟨fun i => ⟨(I i).val - 1, pred_lt_of_lt_succ (Nat.pos_of_ne_zero (fun h => hno0 i (Fin.ext h))) ((I i).isLt)⟩, fun i => ?_⟩
                          apply Fin.ext; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hno0 i (Fin.ext h)))).symm
                        have hexJ : ∃ J' : Fin r' → Fin q', ∀ j, J j = (J' j).succ := by
                          refine ⟨fun j => ⟨(J j).val - 1, pred_lt_of_lt_succ (Nat.pos_of_ne_zero (fun h => hno0J j (Fin.ext h))) ((J j).isLt)⟩, fun j => ?_⟩
                          apply Fin.ext; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hno0J j (Fin.ext h)))).symm
                        rcases hexI with ⟨I', hI'⟩; rcases hexJ with ⟨J', hJ'⟩
                        have heq : subMat M2 I J = subMat N I' J' := by
                          funext i j; simp only [subMat, N, hI' i, hJ' j]
                        rw [heq]; exact hzeroN r' (Nat.lt_of_succ_lt hr') I' J'
                | Or.inl ⟨i_zero, hi_zero⟩ =>
                    cases r' with
                    | zero => exact False.elim (Nat.not_lt_zero _ hr')
                    | succ r'' =>
                        have hr'' : rN < r'' := Nat.lt_of_succ_lt_succ hr'
                        -- Move row i_zero to row 0
                        have hmv := det_move_row_to_zero F.toCommRing (subMat M2 I J) i_zero
                        let Irest : Fin r'' → Fin (p + 1) := fun k => I (skipIdx i_zero k)
                        let S : Mat F.toCommRing (r'' + 1) (r'' + 1) := fun i j =>
                          match i with
                          | ⟨0, _⟩ => subMat M2 I J i_zero j
                          | ⟨k + 1, hk⟩ => subMat M2 I J (skipIdx i_zero ⟨k, Nat.lt_of_succ_lt_succ hk⟩) j
                        have hSzero : det F.toCommRing S = F.zero := by
                          match find_fin_zero Irest with
                          | Or.inl ⟨k0, hk0⟩ =>
                              cases r'' with
                              | zero => exact Fin.elim0 k0
                              | succ r''' =>
                                  refine det_dup_row0 F.toCommRing S k0 (fun j => ?_)
                                  simp only [S, subMat, hi_zero]
                                  exact congrArg (fun x => M2 x (J j)) hk0.symm
                          | Or.inr hno0_rest =>
                              have hexI : ∃ I' : Fin r'' → Fin p, ∀ k, Irest k = (I' k).succ := by
                                refine ⟨fun k => ⟨(Irest k).val - 1, pred_lt_of_lt_succ (Nat.pos_of_ne_zero (fun h => hno0_rest k (Fin.ext h))) ((Irest k).isLt)⟩, fun k => ?_⟩
                                apply Fin.ext; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hno0_rest k (Fin.ext h)))).symm
                              rcases hexI with ⟨I', hI'⟩
                              match find_fin_zero J with
                              | Or.inl ⟨b, hb⟩ =>
                                  have hsing := det_col_singleton F.toCommRing S b (fun k => by
                                    simp only [S, subMat, hb]
                                    have hk := hI' k
                                    simp only [Irest] at hk
                                    dsimp only [Fin.succ]
                                    rw [hk]; exact hM2_col0 (I' k))
                                  rw [hsing]
                                  let Jrest : Fin r'' → Fin (q' + 1) := fun k => J (skipIdx b k)
                                  have hminor0 : det F.toCommRing (fun i k => S i.succ (skipIdx b k)) = F.zero := by
                                    match find_fin_zero Jrest with
                                    | Or.inl ⟨c0, hc0⟩ =>
                                        refine det_col_zero F.toCommRing _ c0 (fun i => ?_)
                                        simp only [S, subMat]
                                        have hi := hI' i; simp only [Irest] at hi
                                        have hc : J (skipIdx b c0) = ⟨0, Nat.zero_lt_succ q'⟩ := hc0
                                        dsimp only [Fin.succ]
                                        rw [hi, hc]; exact hM2_col0 (I' i)
                                    | Or.inr hno0_Jrest =>
                                        have hexJ : ∃ J' : Fin r'' → Fin q', ∀ k, Jrest k = (J' k).succ := by
                                          refine ⟨fun k => ⟨(Jrest k).val - 1, pred_lt_of_lt_succ (Nat.pos_of_ne_zero (fun h => hno0_Jrest k (Fin.ext h))) ((Jrest k).isLt)⟩, fun k => ?_⟩
                                          apply Fin.ext; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hno0_Jrest k (Fin.ext h)))).symm
                                        rcases hexJ with ⟨J', hJ'⟩
                                        have heq : (fun i k => S i.succ (skipIdx b k)) = subMat N I' J' := by
                                          funext i k; simp only [S, subMat, N]
                                          have hi := hI' i; simp only [Irest] at hi
                                          have hk := hJ' k; simp only [Jrest] at hk
                                          dsimp only [Fin.succ]
                                          rw [hi, hk]; rfl
                                        rw [heq]; exact hzeroN r'' hr'' I' J'
                                  rw [hminor0, mul_zero]
                                  if hp : b.val % 2 = 0 then rw [if_pos hp] else rw [if_neg hp, neg_zero]
                              | Or.inr hno0J =>
                                  simp only [det]
                                  refine Eq.trans (b := sumFin F.toCommRing (r'' + 1) (fun _ => F.zero)) ?_ (sumFin_zero F.toCommRing (r'' + 1))
                                  refine sumFin_congr F.toCommRing (fun j => ?_)
                                  have hexJ : ∃ J' : Fin r'' → Fin q', ∀ k, J (skipIdx j k) = (J' k).succ := by
                                    refine ⟨fun k => ⟨(J (skipIdx j k)).val - 1, pred_lt_of_lt_succ (Nat.pos_of_ne_zero (fun h => hno0J (skipIdx j k) (Fin.ext h))) ((J (skipIdx j k)).isLt)⟩, fun k => ?_⟩
                                    apply Fin.ext; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hno0J (skipIdx j k) (Fin.ext h)))).symm
                                  rcases hexJ with ⟨J', hJ'⟩
                                  have heq : (fun i k => S i.succ (skipIdx j k)) = subMat N I' J' := by
                                    funext i k; simp only [S, subMat, N]
                                    have hi := hI' i; simp only [Irest] at hi
                                    dsimp only [Fin.succ]
                                    rw [hi, hJ' k]; rfl
                                  rw [heq, hzeroN r'' hr'' I' J', mul_zero]
                                  if hp : j.val % 2 = 0 then rw [if_pos hp] else rw [if_neg hp, neg_zero]
                        change det F.toCommRing S = _ at hmv
                        rw [hSzero] at hmv
                        if hp : i_zero.val % 2 = 0 then
                          rw [if_pos hp] at hmv; exact hmv.symm
                        else
                          rw [if_neg hp] at hmv
                          have h1 := congrArg F.neg hmv
                          rw [neg_zero, neg_neg] at h1
                          exact h1.symm
              -- Now transport the 4 properties from M2 -> M1 -> M!
              have hM1_rel : ∀ i j, M1 i j = F.add (M2 i j) (F.mul (F.neg (coeff i)) (M2 ⟨0, Nat.zero_lt_succ p⟩ j)) := by
                intro i j
                rw [hM2_0 j]; simp only [M2]
                rw [neg_mul, F.add_assoc, F.add_neg, add_zero]
              -- Linear isomorphism E : F^{p+1} -> F^{p+1} with matVec M1 x = E (matVec M2 x)
              let Einv : (Fin (p + 1) → F.Carrier) → (Fin (p + 1) → F.Carrier) := fun v i =>
                F.add (v i) (F.mul (F.neg (coeff i)) (v ⟨0, Nat.zero_lt_succ p⟩))
              let Efwd : (Fin (p + 1) → F.Carrier) → (Fin (p + 1) → F.Carrier) := fun v i =>
                F.add (v i) (F.mul (coeff i) (v ⟨0, Nat.zero_lt_succ p⟩))
              have hEfwd_Einv : ∀ v, Efwd (Einv v) = v := by
                intro v; funext i
                have h0 : Einv v ⟨0, Nat.zero_lt_succ p⟩ = v ⟨0, Nat.zero_lt_succ p⟩ := by
                  simp only [Einv, coeff, neg_zero, zero_mul, add_zero]
                simp only [Efwd, h0]
                simp only [Einv]
                rw [F.add_assoc, neg_mul, neg_add, add_zero]
              have hEinv_matVec : ∀ x, matVec M1 x = Einv (matVec M2 x) := by
                intro x; funext i; simp only [matVec, Einv]
                rw [sumFin_mul_left, ← sumFin_add]
                exact sumFin_congr F.toCommRing (fun j => by rw [hM1_rel i j, right_distrib, F.mul_assoc])
              have hEfwd_matVec : ∀ x, matVec M2 x = Efwd (matVec M1 x) := by
                intro x; rw [hEinv_matVec x, hEfwd_Einv]
              have hEinv_linComb : ∀ {d : Nat} (B : Fin d → Fin (p + 1) → F.Carrier) (c : Fin d → F.Carrier),
                  linComb F.toCommRing (fun k => Einv (B k)) c = Einv (linComb F.toCommRing B c) := by
                intro d B c; funext i; simp only [linComb, Einv]
                rw [sumFin_mul_left, ← sumFin_add]
                refine sumFin_congr F.toCommRing (fun k => ?_)
                rw [F.left_distrib, ← F.mul_assoc, F.mul_comm (c k) (F.neg (coeff i)), F.mul_assoc]
              -- Transport bases and minors to M (via σr, σc)
              refine ⟨rN + 1, Nat.succ_le_succ hrNp, Nat.succ_le_succ hrNq, ?_, ?_, ?_, ?_⟩
              · -- ImSub M basis
                rcases hM2_im with ⟨B2, hB2⟩
                let BM : Fin (rN + 1) → Fin (p + 1) → F.Carrier := fun k i => Einv (B2 k) (σr i)
                have hperm_matVec : ∀ x, matVec M x = fun i => matVec M1 (fun j => x (σc j)) (σr i) := by
                  intro x; funext i; simp only [matVec, M1]
                  have hsr : σr (σr i) = i := swapFin_invol i0 ⟨0, Nat.zero_lt_succ p⟩ i
                  rw [hsr]
                  exact (sumFin_swap_bij F.toCommRing σc σc (swapFin_invol _ _) (swapFin_invol _ _)
                    (fun j => F.mul (M i j) (x j))).symm
                refine ⟨BM, ?_, ?_, ?_⟩
                · intro k; rcases hB2.1 k with ⟨x, hx⟩
                  refine ⟨fun j => x (σc j), ?_⟩
                  rw [hperm_matVec]; funext i
                  have hx' : (fun j => x (σc (σc j))) = x := funext (fun j => by simp only [σc, swapFin_invol])
                  rw [hx', hEinv_matVec, hx]
                · intro c hc
                  have h2 : linComb F.toCommRing B2 c = vecZero F.toCommRing (p + 1) := by
                    have h1 : Einv (linComb F.toCommRing B2 c) = vecZero F.toCommRing (p + 1) := by
                      rw [← hEinv_linComb]; funext i
                      have hi := congrFun hc (σr i)
                      simp only [linComb, BM, vecZero] at hi ⊢
                      have hsr : σr (σr i) = i := swapFin_invol i0 ⟨0, Nat.zero_lt_succ p⟩ i
                      rw [hsr] at hi; exact hi
                    have := congrArg Efwd h1
                    rw [hEfwd_Einv] at this
                    rw [this]; funext i; simp only [Efwd, vecZero, mul_zero, add_zero]
                  exact hB2.2.1 c h2
                · intro v ⟨x, hx⟩
                  have hv2 : ImSub F M2 (Efwd (fun i => v (σr i))) := by
                    refine ⟨fun j => x (σc j), ?_⟩
                    rw [hEfwd_matVec]; congr 1; funext i
                    rw [← hx, hperm_matVec]; dsimp only
                    have hsr : σr (σr i) = i := swapFin_invol i0 ⟨0, Nat.zero_lt_succ p⟩ i
                    rw [hsr]
                  rcases hB2.2.2 _ hv2 with ⟨c, hc⟩
                  refine ⟨c, ?_⟩
                  funext i
                  have h1 := congrFun (congrArg Einv hc) (σr i)
                  have hEE : Einv (Efwd (fun i' => v (σr i'))) = fun i' => v (σr i') := by
                    funext i'
                    have h0 : Efwd (fun i'' => v (σr i'')) ⟨0, Nat.zero_lt_succ p⟩ = v (σr ⟨0, Nat.zero_lt_succ p⟩) := by
                      simp only [Efwd, coeff, zero_mul, add_zero]
                    simp only [Einv, h0]
                    simp only [Efwd]
                    rw [F.add_assoc, neg_mul, F.add_neg, add_zero]
                  rw [hEE, ← hEinv_linComb] at h1
                  have hsr : σr (σr i) = i := swapFin_invol i0 ⟨0, Nat.zero_lt_succ p⟩ i
                  dsimp only at h1; rw [hsr] at h1
                  exact h1
              · -- KerSub M basis
                rcases hM2_ker with ⟨B2k, hB2k⟩
                have hsub : (q' + 1) - (rN + 1) = q' - rN := Nat.succ_sub_succ q' rN
                rw [hsub]
                let BK : Fin (q' - rN) → Fin (q' + 1) → F.Carrier := fun k j => B2k k (σc j)
                have hker_iff : ∀ x : Fin (q' + 1) → F.Carrier,
                    KerSub F M x ↔ KerSub F M2 (fun j => x (σc j)) := by
                  intro x; constructor
                  · intro hx
                    rw [KerSub, hEfwd_matVec]
                    have h1 : matVec M1 (fun j => x (σc j)) = vecZero F.toCommRing (p + 1) := by
                      funext i
                      have hi := congrFun hx (σr i)
                      simp only [matVec, M1, vecZero] at hi ⊢
                      rw [← hi]
                      exact sumFin_swap_bij F.toCommRing σc σc (swapFin_invol _ _) (swapFin_invol _ _)
                        (fun j => F.mul (M (σr i) j) (x j))
                    rw [h1]; funext i; simp only [Efwd, vecZero, mul_zero, add_zero]
                  · intro hx
                    funext i; simp only [matVec, vecZero]
                    have h1 : matVec M1 (fun j => x (σc j)) (σr i) = F.zero := by
                      rw [hEinv_matVec, hx]; simp only [Einv, vecZero, mul_zero, add_zero]
                    rw [← h1]; simp only [matVec, M1]
                    have hsr : σr (σr i) = i := swapFin_invol i0 ⟨0, Nat.zero_lt_succ p⟩ i
                    rw [hsr]
                    exact (sumFin_swap_bij F.toCommRing σc σc (swapFin_invol _ _) (swapFin_invol _ _)
                      (fun j => F.mul (M i j) (x j))).symm
                refine ⟨BK, ?_, ?_, ?_⟩
                · intro k; rw [hker_iff]
                  have heq : (fun j => BK k (σc j)) = B2k k := funext (fun j => by simp only [BK, σc, swapFin_invol])
                  rw [heq]; exact hB2k.1 k
                · intro c hc
                  have h2 : linComb F.toCommRing B2k c = vecZero F.toCommRing (q' + 1) := by
                    funext j; have hj := congrFun hc (σc j)
                    simp only [linComb, BK, vecZero] at hj ⊢
                    have hsc : σc (σc j) = j := swapFin_invol j0 ⟨0, Nat.zero_lt_succ q'⟩ j
                    rw [hsc] at hj; exact hj
                  exact hB2k.2.1 c h2
                · intro x hx
                  rcases hB2k.2.2 _ ((hker_iff x).mp hx) with ⟨c, hc⟩
                  refine ⟨c, ?_⟩
                  funext j; have hj := congrFun hc (σc j)
                  simp only [linComb, BK] at hj ⊢
                  have hsc : σc (σc j) = j := swapFin_invol j0 ⟨0, Nat.zero_lt_succ q'⟩ j
                  rw [hsc] at hj; exact hj
              · -- Nonzero (rN + 1) x (rN + 1) minor of M
                rcases hM2_det with ⟨I2, J2, hI20, hdet2⟩
                refine ⟨fun i => σr (I2 i), fun j => σc (J2 j), ?_⟩
                have hsub1 : subMat M (fun i => σr (I2 i)) (fun j => σc (J2 j)) = subMat M1 I2 J2 := rfl
                rw [hsub1]
                have hdet_eq : det F.toCommRing (subMat M2 I2 J2) = det F.toCommRing (subMat M1 I2 J2) := by
                  refine det_add_row0_mul F.toCommRing (subMat M1 I2 J2) (subMat M2 I2 J2)
                    (fun i => coeff (I2 i.succ)) ?_ ?_
                  · intro j; simp only [subMat, hI20]; exact hM2_0 (J2 j)
                  · intro i j; simp only [subMat, M2, hI20]
                rw [← hdet_eq]; exact hdet2
              · -- All r' > rN + 1 minors of M vanish
                intro r' hr' I J
                have hsub1 : subMat M I J = subMat M1 (fun i => σr (I i)) (fun j => σc (J j)) := by
                  funext i j; simp only [subMat, M1, σr, σc, swapFin_invol]
                rw [hsub1]
                exact det_row_elim_zero F.toCommRing M2 M1 ⟨0, Nat.zero_lt_succ p⟩
                  (fun i => F.neg (coeff i)) hM1_rel (hM2_zero r' hr') _ _

/-! ### Section 7: Basis extension (using mat_rank_decomp) and Part 1 -/

private theorem vec_in_span_or_indep (F : Field) {n r : Nat}
    (B : Fin r → Fin n → F.Carrier) (hB : LinIndep F B) (v : Fin n → F.Carrier) :
    (∃ c : Fin r → F.Carrier, v = linComb F.toCommRing B c) ∨
    LinIndep F (concatVecs B (fun _ : Fin 1 => v)) := by
  let M : Mat F.toCommRing n (r + 1) := fun i j => concatVecs B (fun _ : Fin 1 => v) j i
  rcases mat_rank_decomp F n (r + 1) M with ⟨rk, _, hrkq, _, ⟨BK, hBK⟩, _, _⟩
  if hlt : rk < r + 1 then
    -- Kernel has dimension (r + 1) - rk >= 1, so BK 0 is a nonzero kernel vector
    have hpos : 0 < (r + 1) - rk := Nat.sub_pos_of_lt hlt
    let c0 : Fin (r + 1) → F.Carrier := BK ⟨0, hpos⟩
    have hc0_ker : linComb F.toCommRing (concatVecs B (fun _ : Fin 1 => v)) c0 = vecZero F.toCommRing n := by
      funext i
      have hi := congrFun (hBK.1 ⟨0, hpos⟩) i
      simp only [matVec, M, linComb, vecZero] at hi ⊢
      rw [← hi]
      exact sumFin_congr F.toCommRing (fun j => F.mul_comm _ _)
    have hc0_last_ne : c0 ⟨r, Nat.lt_succ_self r⟩ ≠ F.zero := by
      intro hlast
      have hBcomb : linComb F.toCommRing B (fun k => c0 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) = vecZero F.toCommRing n := by
        funext i
        have hi := congrFun hc0_ker i
        rw [linComb_concat] at hi
        dsimp only at hi
        have h1 : linComb F.toCommRing (fun _ : Fin 1 => v) (fun k => c0 ⟨r + k.val, Nat.add_lt_add_left k.isLt r⟩) i = F.zero := by
          simp only [linComb, sumFin]
          have hidx : (⟨r + 0, Nat.add_lt_add_left (Nat.zero_lt_succ 0) r⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.add_zero r)
          rw [hidx, hlast, zero_mul, add_zero]
        rw [h1, add_zero] at hi
        exact hi
      have hcz : ∀ k : Fin r, c0 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = F.zero := hB _ hBcomb
      have hc0_zero : c0 = vecZero F.toCommRing (r + 1) := by
        funext j
        if hj : j.val < r then exact hcz ⟨j.val, hj⟩
        else
          have heq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
          rw [heq]; exact hlast
      have hlin := hBK.2.1 (fun k => if k = ⟨0, hpos⟩ then F.one else F.zero) (by
        rw [linComb_single]; exact hc0_zero) ⟨0, hpos⟩
      rw [if_pos rfl] at hlin
      exact F.zero_ne_one hlin.symm
    left
    let a := c0 ⟨r, Nat.lt_succ_self r⟩
    refine ⟨fun k => F.neg (F.mul (F.inv a) (c0 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)), ?_⟩
    funext i
    have hi := congrFun hc0_ker i
    rw [linComb_concat] at hi
    dsimp only at hi
    have h1 : linComb F.toCommRing (fun _ : Fin 1 => v) (fun k => c0 ⟨r + k.val, Nat.add_lt_add_left k.isLt r⟩) i = F.mul a (v i) := by
      simp only [linComb, sumFin]
      have hidx : (⟨r + 0, Nat.add_lt_add_left (Nat.zero_lt_succ 0) r⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.add_zero r)
      rw [hidx, add_zero]
    rw [h1] at hi
    have hneg := eq_neg_of_add_eq_zero F.toCommRing hi
    have hmul := congrArg (F.mul (F.inv a)) hneg
    rw [← F.mul_assoc, field_inv_mul F hc0_last_ne, F.one_mul, mul_neg] at hmul
    rw [hmul]
    simp only [linComb]
    rw [sumFin_mul_left, ← sumFin_neg]
    refine sumFin_congr F.toCommRing (fun k => ?_)
    rw [neg_mul, F.mul_assoc]
  else
    have hrk_eq : rk = r + 1 := Nat.le_antisymm hrkq (Nat.le_of_not_lt hlt)
    right
    intro c hc k
    have hker : KerSub F M c := by
      funext i; simp only [matVec, M]
      have hi := congrFun hc i
      simp only [linComb] at hi
      rw [← hi]; exact sumFin_congr F.toCommRing (fun j => F.mul_comm _ _)
    rcases hBK.2.2 c hker with ⟨d, hd⟩
    have hzero : (r + 1) - rk = 0 := by rw [hrk_eq, Nat.sub_self]
    rw [hd]; simp only [linComb]
    have hsum0 : ∀ (m : Nat) (f : Fin m → F.Carrier), m = 0 → sumFin F.toCommRing m f = F.zero := by
      intro m f hm; subst hm; rfl
    exact hsum0 ((r + 1) - rk) _ hzero

private theorem extend_basis (F : Field) {n : Nat}
    (W : (Fin n → F.Carrier) → Prop) :
    ∀ {m : Nat} (G : Fin m → Fin n → F.Carrier),
      (∀ k, W (G k)) →
      (∀ w, W w → ∃ c : Fin m → F.Carrier, w = linComb F.toCommRing G c) →
      ∀ {r : Nat} (B : Fin r → Fin n → F.Carrier),
        (∀ k, W (B k)) → LinIndep F B →
        ∃ (h : Nat) (Z : Fin h → Fin n → F.Carrier), IsBasis F W (concatVecs B Z) := by
  intro m
  induction m with
  | zero =>
      intro G _ hspan r B hBW hBind
      refine ⟨0, fun k => Fin.elim0 k, ?_, ?_, ?_⟩
      · intro k
        have hlt : k.val < r := k.isLt
        simp only [concatVecs, dif_pos hlt]; exact hBW ⟨k.val, hlt⟩
      · intro c hc k
        have heq : linComb F.toCommRing B c = vecZero F.toCommRing n := by
          funext i; rw [← congrFun hc i]; simp only [linComb]
          exact sumFin_congr F.toCommRing (fun j => by simp only [concatVecs, dif_pos j.isLt])
        exact hBind c heq k
      · intro w hw
        rcases hspan w hw with ⟨c, hc⟩
        refine ⟨vecZero F.toCommRing (r + 0), ?_⟩
        rw [hc, linComb_zero]; funext i; simp only [linComb, vecZero]
        rfl
  | succ m ih =>
      -- Generalize: we inductively absorb G_0, ..., G_{m-1} into B!
      -- Simpler: induct on number of remaining generators `m`, assuming `W = span(B ∪ G)`!
      intro G hGW hspan r B hBW hBind
      -- Actually let's state the induction on `m` with `W ⊆ span(B ∪ G)`!
      have hgen : ∀ (k : Nat) (G : Fin k → Fin n → F.Carrier) {r : Nat} (B : Fin r → Fin n → F.Carrier),
          (∀ j, W (G j)) → (∀ j, W (B j)) → LinIndep F B →
          (∀ w, W w → ∃ c : Fin (r + k) → F.Carrier, w = linComb F.toCommRing (concatVecs B G) c) →
          ∃ (h : Nat) (Z : Fin h → Fin n → F.Carrier), IsBasis F W (concatVecs B Z) := by
        intro k
        induction k with
        | zero =>
            intro G r B _ hBW hBind hsp
            refine ⟨0, fun j => Fin.elim0 j, ?_, ?_, ?_⟩
            · intro j
              have hlt : j.val < r := j.isLt
              simp only [concatVecs, dif_pos hlt]; exact hBW ⟨j.val, hlt⟩
            · intro c hc j
              have heq : linComb F.toCommRing B c = vecZero F.toCommRing n := by
                funext i; rw [← congrFun hc i]; simp only [linComb]
                exact sumFin_congr F.toCommRing (fun l => by simp only [concatVecs, dif_pos l.isLt])
              exact hBind c heq j
            · intro w hw
              rcases hsp w hw with ⟨c, hc⟩
              refine ⟨c, ?_⟩
              rw [hc]; funext i; simp only [linComb]
              exact sumFin_congr F.toCommRing (fun l => by
                have hlt : l.val < r := l.isLt
                simp only [concatVecs, dif_pos hlt])
        | succ k ihk =>
            intro G r B hGW hBW hBind hsp
            let v0 := G ⟨0, Nat.zero_lt_succ k⟩
            let Gtail : Fin k → Fin n → F.Carrier := fun j => G j.succ
            match vec_in_span_or_indep F B hBind v0 with
            | Or.inl ⟨cv, hcv⟩ =>
                -- v0 is already in span(B), drop v0 and apply ihk to Gtail and B
                refine ihk Gtail B (fun j => hGW j.succ) hBW hBind ?_
                intro w hw
                rcases hsp w hw with ⟨c, hc⟩
                let cB : Fin r → F.Carrier := fun j => c ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right r (k + 1))⟩
                let c0 : F.Carrier := c ⟨r + 0, Nat.add_lt_add_left (Nat.zero_lt_succ k) r⟩
                let cGt : Fin k → F.Carrier := fun j => c ⟨r + (j.val + 1), Nat.add_lt_add_left j.succ.isLt r⟩
                refine ⟨fun j => if hj : j.val < r then F.add (cB ⟨j.val, hj⟩) (F.mul c0 (cv ⟨j.val, hj⟩))
                                  else cGt ⟨j.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩, ?_⟩
                rw [hc]; funext i
                rw [linComb_concat, linComb_concat]
                simp only [linComb, sumFin]
                have hgt : sumFin F.toCommRing k (fun j => F.mul (c ⟨r + j.succ.val, Nat.add_lt_add_left j.succ.isLt r⟩) (G j.succ i)) =
                    sumFin F.toCommRing k (fun j => F.mul (if hj : r + j.val < r then F.add (cB ⟨r + j.val, hj⟩) (F.mul c0 (cv ⟨r + j.val, hj⟩)) else cGt ⟨r + j.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) (Nat.add_lt_add_left j.isLt r)⟩) (Gtail j i)) := by
                  refine sumFin_congr F.toCommRing (fun j => ?_)
                  have hge : ¬(r + j.val < r) := Nat.not_lt_of_ge (Nat.le_add_right r j.val)
                  rw [dif_neg hge]
                  have hsub : (⟨r + j.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Nat.add_lt_add_left j.isLt r)⟩ : Fin k) = j :=
                    Fin.ext (Nat.add_sub_cancel_left r j.val)
                  rw [hsub]; rfl
                rw [hgt, ← F.add_assoc]
                congr 1
                have hcv_i : G ⟨0, Nat.zero_lt_succ k⟩ i = sumFin F.toCommRing r (fun j => F.mul (cv j) (B j i)) := congrFun hcv i
                rw [hcv_i, sumFin_mul_left, ← sumFin_add]
                refine sumFin_congr F.toCommRing (fun j => ?_)
                rw [dif_pos j.isLt, right_distrib, F.mul_assoc]
            | Or.inr hind1 =>
                -- v0 is independent of B; append v0 to B and apply ihk to Gtail
                let B1 : Fin (r + 1) → Fin n → F.Carrier := concatVecs B (fun _ : Fin 1 => v0)
                have hB1W : ∀ j, W (B1 j) := by
                  intro j; simp only [B1, concatVecs]
                  if hj : j.val < r then rw [dif_pos hj]; exact hBW _
                  else rw [dif_neg hj]; exact hGW ⟨0, Nat.zero_lt_succ k⟩
                have hsp1 : ∀ w, W w → ∃ c : Fin ((r + 1) + k) → F.Carrier, w = linComb F.toCommRing (concatVecs B1 Gtail) c := by
                  intro w hw
                  rcases hsp w hw with ⟨c, hc⟩
                  have heq : (r + 1) + k = r + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
                  refine ⟨fun j => c ⟨j.val, Nat.lt_of_lt_of_eq j.isLt heq⟩, ?_⟩
                  rw [hc]; funext i
                  rw [linComb_concat, linComb_concat, linComb_concat]
                  simp only [linComb, sumFin]
                  rw [add_zero, F.add_assoc]
                  congr 1; congr 1
                  refine sumFin_congr F.toCommRing (fun j => ?_)
                  have hidx : (⟨(r + 1) + j.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt (r + 1)) heq⟩ : Fin (r + (k + 1))) =
                      ⟨r + (j.val + 1), Nat.add_lt_add_left j.succ.isLt r⟩ := by
                    apply Fin.ext; dsimp only; rw [Nat.add_assoc, Nat.add_comm 1 j.val]
                  rw [hidx]; rfl
                rcases ihk Gtail B1 (fun j => hGW j.succ) hB1W hind1 hsp1 with ⟨h', Z', hZ'⟩
                let Z : Fin (1 + h') → Fin n → F.Carrier := concatVecs (fun _ : Fin 1 => v0) Z'
                refine ⟨1 + h', Z, ?_⟩
                have hassoc : r + (1 + h') = (r + 1) + h' := (Nat.add_assoc r 1 h').symm
                have hcast : ∀ (j : Fin (r + (1 + h'))),
                    concatVecs B Z j = concatVecs B1 Z' ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hassoc⟩ := by
                  intro j; simp only [concatVecs, B1, Z]
                  if hj : j.val < r then
                    rw [dif_pos hj, dif_pos (Nat.lt_succ_of_lt hj), dif_pos hj]
                  else
                    rw [dif_neg hj]
                    if hj1 : j.val < r + 1 then
                      have hsub0 : j.val - r < 1 := by
                        have hle : r ≤ j.val := Nat.le_of_not_lt hj
                        have heq : j.val = r := Nat.le_antisymm (Nat.le_of_lt_succ hj1) hle
                        rw [heq, Nat.sub_self]; exact Nat.zero_lt_succ 0
                      rw [dif_pos hsub0, dif_pos hj1, dif_neg hj]
                    else
                      have hsubge : ¬(j.val - r < 1) := by
                        have hle : r + 1 ≤ j.val := Nat.le_of_not_lt hj1
                        intro hlt
                        have h0 : j.val - r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
                        have hle2 := Nat.le_of_sub_eq_zero h0
                        exact Nat.not_lt_of_ge hle2 (Nat.lt_of_succ_le hle)
                      rw [dif_neg hsubge, dif_neg hj1]
                      congr 1
                refine ⟨fun j => by rw [hcast j]; exact hZ'.1 _, ?_, ?_⟩
                · intro c hc j
                  let c' : Fin ((r + 1) + h') → F.Carrier := fun l => c ⟨l.val, Nat.lt_of_lt_of_eq l.isLt hassoc.symm⟩
                  have hc' : linComb F.toCommRing (concatVecs B1 Z') c' = vecZero F.toCommRing n := by
                    funext i; rw [← congrFun hc i]; simp only [linComb]
                    have hsum_eq : ∀ (a b : Nat) (hab : a = b) (f : Fin a → F.Carrier) (g : Fin b → F.Carrier),
                        (∀ idx : Fin a, f idx = g ⟨idx.val, hab ▸ idx.isLt⟩) →
                        sumFin F.toCommRing a f = sumFin F.toCommRing b g := by
                      intro a b hab f g hfg; subst hab; exact sumFin_congr F.toCommRing hfg
                    exact (hsum_eq _ _ hassoc _ _ (fun l => by rw [hcast l])).symm
                  exact hZ'.2.1 c' hc' ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hassoc⟩
                · intro w hw
                  rcases hZ'.2.2 w hw with ⟨c', hc'⟩
                  refine ⟨fun j => c' ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hassoc⟩, ?_⟩
                  rw [hc']; funext i; simp only [linComb]
                  have hsum_eq : ∀ (a b : Nat) (hab : a = b) (f : Fin a → F.Carrier) (g : Fin b → F.Carrier),
                      (∀ idx : Fin a, f idx = g ⟨idx.val, hab ▸ idx.isLt⟩) →
                      sumFin F.toCommRing a f = sumFin F.toCommRing b g := by
                    intro a b hab f g hfg; subst hab; exact sumFin_congr F.toCommRing hfg
                  exact (hsum_eq _ _ hassoc _ _ (fun l => by rw [hcast l])).symm
      refine hgen (m + 1) G B hGW hBW hBind (fun w hw => ?_)
      rcases hspan w hw with ⟨c, hc⟩
      refine ⟨fun j => if hj : j.val < r then F.zero else c ⟨j.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩, ?_⟩
      rw [hc]; funext i; rw [linComb_concat]; dsimp only
      have h0 : linComb F.toCommRing B (fun k => if hk : k.val < r then F.zero else c ⟨k.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r (m + 1)))⟩) i = F.zero := by
        simp only [linComb]
        refine Eq.trans (b := sumFin F.toCommRing r (fun _ => F.zero)) ?_ (sumFin_zero F.toCommRing r)
        exact sumFin_congr F.toCommRing (fun k => by rw [dif_pos k.isLt, zero_mul])
      rw [h0, F.zero_add]
      simp only [linComb]
      refine sumFin_congr F.toCommRing (fun k => ?_)
      have hge : ¬(r + k.val < r) := Nat.not_lt_of_ge (Nat.le_add_right r k.val)
      rw [dif_neg hge]
      have hsub : (⟨r + k.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Nat.add_lt_add_left k.isLt r)⟩ : Fin (m + 1)) = k :=
        Fin.ext (Nat.add_sub_cancel_left r k.val)
      rw [hsub]

private theorem cohom_dim_from_ranks (F : Field) {n0 n1 n2 : Nat}
    (d0 : Mat F.toCommRing n1 n0) (d1 : Mat F.toCommRing n2 n1)
    (hcomp : matMul d1 d0 = fun _ _ => F.zero) :
    ∃ (r0 r1 h : Nat),
      r0 + r1 + h = n1 ∧
      HasCohomDim F d0 d1 h ∧
      (∀ h' : Nat, HasCohomDim F d0 d1 h' → h' = h) ∧
      (∃ (I0 : Fin r0 → Fin n1) (J0 : Fin r0 → Fin n0), det F.toCommRing (subMat d0 I0 J0) ≠ F.zero) ∧
      (∀ r' : Nat, r0 < r' → ∀ (I0 : Fin r' → Fin n1) (J0 : Fin r' → Fin n0), det F.toCommRing (subMat d0 I0 J0) = F.zero) ∧
      (∃ (I1 : Fin r1 → Fin n2) (J1 : Fin r1 → Fin n1), det F.toCommRing (subMat d1 I1 J1) ≠ F.zero) ∧
      (∀ r' : Nat, r1 < r' → ∀ (I1 : Fin r' → Fin n2) (J1 : Fin r' → Fin n1), det F.toCommRing (subMat d1 I1 J1) = F.zero) := by
  rcases mat_rank_decomp F n1 n0 d0 with ⟨r0, _, _, ⟨B0, hB0⟩, _, hdet0, hzero0⟩
  rcases mat_rank_decomp F n2 n1 d1 with ⟨r1, _, hr1n1, _, ⟨BK1, hBK1⟩, hdet1, hzero1⟩
  have hB0_ker : ∀ k : Fin r0, KerSub F d1 (B0 k) := by
    intro k
    rcases hB0.1 k with ⟨x, hx⟩
    rw [KerSub, ← hx, matVec_mul, hcomp]
    funext i; simp only [matVec, vecZero]
    refine Eq.trans (b := sumFin F.toCommRing n0 (fun _ => F.zero)) ?_ (sumFin_zero F.toCommRing n0)
    exact sumFin_congr F.toCommRing (fun j => zero_mul F.toCommRing (x j))
  rcases extend_basis F (KerSub F d1) BK1 hBK1.1 hBK1.2.2 B0 hB0_ker hB0.2.1 with ⟨h, Z, hZ⟩
  have hsum_ker : r0 + h = n1 - r1 := basis_card_eq F hZ hBK1
  have hsum : r0 + r1 + h = n1 := by
    have := Nat.add_sub_of_le hr1n1
    rw [← hsum_ker] at this
    rw [Nat.add_comm r0 r1, Nat.add_assoc, this]
  have hcohom : HasCohomDim F d0 d1 h := ⟨r0, B0, Z, hB0, hZ⟩
  have huniq : ∀ h' : Nat, HasCohomDim F d0 d1 h' → h' = h := by
    intro h' ⟨r0', B0', Z', hB0', hZ'⟩
    have hr0eq : r0' = r0 := basis_card_eq F hB0' hB0
    have hkeq : r0' + h' = r0 + h := basis_card_eq F hZ' hZ
    rw [hr0eq] at hkeq
    exact Nat.add_left_cancel hkeq
  exact ⟨r0, r1, h, hsum, hcohom, huniq, hdet0, hzero0, hdet1, hzero1⟩

private theorem part1_semicontinuity (A : CommRing) (n0 n1 n2 : Nat)
    (d0 : Mat A n1 n0) (d1 : Mat A n2 n1)
    (hcomp : matMul d1 d0 = fun _ _ => A.zero)
    (F : Field) (s : RingHom A F.toCommRing) :
    ∃ h : Nat,
      h ≤ n1 ∧
      HasCohomDim F (mapMat s d0) (mapMat s d1) h ∧
      (∀ h' : Nat, HasCohomDim F (mapMat s d0) (mapMat s d1) h' → h' = h) ∧
      (∀ m : Nat,
        h ≤ m ↔
          ∃ (r0 r1 : Nat)
            (I0 : Fin r0 → Fin n1) (J0 : Fin r0 → Fin n0)
            (I1 : Fin r1 → Fin n2) (J1 : Fin r1 → Fin n1),
            n1 ≤ r0 + r1 + m ∧
            s.toFun (A.mul (det A (subMat d0 I0 J0)) (det A (subMat d1 I1 J1))) ≠ F.zero) := by
  have hcompF : matMul (mapMat s d1) (mapMat s d0) = fun _ _ => F.zero := by
    funext i k
    have hA : matMul d1 d0 i k = A.zero := congrFun (congrFun hcomp i) k
    have hs := congrArg s.toFun hA
    rw [s.map_zero] at hs
    simp only [matMul] at hs ⊢
    rw [sumFin_map] at hs
    rw [← hs]
    exact sumFin_congr F.toCommRing (fun j => (s.map_mul _ _).symm)
  rcases cohom_dim_from_ranks F (mapMat s d0) (mapMat s d1) hcompF with
    ⟨r0, r1, h, hsum, hcohom, huniq, ⟨I0, J0, hdet0⟩, hzero0, ⟨I1, J1, hdet1⟩, hzero1⟩
  have hle : h ≤ n1 := by rw [← hsum]; exact Nat.le_add_left h (r0 + r1)
  refine ⟨h, hle, hcohom, huniq, fun m => ⟨?_, ?_⟩⟩
  · intro hhm
    refine ⟨r0, r1, I0, J0, I1, J1, ?_, ?_⟩
    · rw [← hsum]; exact Nat.add_le_add_left hhm (r0 + r1)
    · rw [s.map_mul, map_det, map_det]
      exact field_mul_ne_zero F hdet0 hdet1
  · rintro ⟨r0', r1', I0', J0', I1', J1', hbound, hne⟩
    rw [s.map_mul, map_det, map_det] at hne
    have hr0' : r0' ≤ r0 := by
      if hgt : r0 < r0' then
        have hz : det F.toCommRing (mapMat s (subMat d0 I0' J0')) = F.zero := hzero0 r0' hgt I0' J0'
        exact False.elim (hne (by rw [hz, zero_mul]))
      else exact Nat.le_of_not_lt hgt
    have hr1' : r1' ≤ r1 := by
      if hgt : r1 < r1' then
        have hz : det F.toCommRing (mapMat s (subMat d1 I1' J1')) = F.zero := hzero1 r1' hgt I1' J1'
        exact False.elim (hne (by rw [hz, mul_zero]))
      else exact Nat.le_of_not_lt hgt
    have h1 : r0 + r1 + h ≤ r0 + r1 + m := by
      rw [hsum]
      exact Nat.le_trans hbound (Nat.add_le_add_right (Nat.add_le_add hr0' hr1') m)
    exact Nat.le_of_add_le_add_left h1

/-! ### Section 8: Part 2 - Euler characteristic constancy for bounded free complexes -/

private theorem altSumInt_telescoping :
    ∀ (L : Nat) (n h : Fin (L + 1) → Nat) (r : Fin L → Nat),
      (∀ i : Fin (L + 1),
        let rPrev := match i with | ⟨0, _⟩ => 0 | ⟨k + 1, hk⟩ => r ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        let rNext := if hi : i.val < L then r ⟨i.val, hi⟩ else 0
        h i + rPrev + rNext = n i) →
      altSumInt (L + 1) h = altSumInt (L + 1) n := by
  -- Prove generalized version with arbitrary final boundary rEnd : Nat:
  -- altSumInt (L + 1) h + (-1)^L * rEnd = altSumInt (L + 1) n
  have hgen : ∀ (L : Nat) (n h : Fin (L + 1) → Nat) (r : Fin L → Nat) (rEnd : Nat),
      (∀ i : Fin (L + 1),
        let rPrev := match i with | ⟨0, _⟩ => 0 | ⟨k + 1, hk⟩ => r ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        let rNext := if hi : i.val < L then r ⟨i.val, hi⟩ else rEnd
        h i + rPrev + rNext = n i) →
      (if L % 2 = 0 then altSumInt (L + 1) h + Int.ofNat rEnd
       else altSumInt (L + 1) h - Int.ofNat rEnd) = altSumInt (L + 1) n := by
    intro L
    induction L with
    | zero =>
        intro n h r rEnd heq
        have h0 := heq ⟨0, Nat.zero_lt_succ 0⟩
        simp only [Nat.lt_irrefl, dite_false, Nat.add_zero] at h0
        simp only [altSumInt, Nat.zero_mod, Int.zero_add]
        rw [← h0]; rfl
    | succ L ih =>
        intro n h r rEnd heq
        let n' : Fin (L + 1) → Nat := fun i => n i.castSucc
        let h' : Fin (L + 1) → Nat := fun i => h i.castSucc
        let r' : Fin L → Nat := fun i => r i.castSucc
        let rL : Nat := r ⟨L, Nat.lt_succ_self L⟩
        have heq' : ∀ i : Fin (L + 1),
            let rPrev := match i with | ⟨0, _⟩ => 0 | ⟨k + 1, hk⟩ => r' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
            let rNext := if hi : i.val < L then r' ⟨i.val, hi⟩ else rL
            h' i + rPrev + rNext = n' i := by
          intro i
          have hi := heq i.castSucc
          have hltL1 : i.val < L + 1 := i.isLt
          simp only [Fin.val_castSucc, dif_pos hltL1] at hi
          if hltL : i.val < L then
            simp only [dif_pos hltL, n', h', r']
            rcases i with ⟨i, hi_lt⟩
            cases i with
            | zero => exact hi
            | succ k => exact hi
          else
            have heqi : i.val = L := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hltL)
            simp only [dif_neg hltL, n', h', r', rL]
            have hidx : (⟨i.val, hltL1⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext heqi
            rw [hidx] at hi
            rcases i with ⟨i, hi_lt⟩
            cases i with
            | zero => exact hi
            | succ k => exact hi
        have hih := ih n' h' r' rL heq'
        have hlast := heq ⟨L + 1, Nat.lt_succ_self (L + 1)⟩
        simp only [Nat.lt_irrefl, dite_false] at hlast
        have hlast_int : Int.ofNat (n ⟨L + 1, Nat.lt_succ_self (L + 1)⟩) =
            Int.ofNat (h ⟨L + 1, Nat.lt_succ_self (L + 1)⟩) + Int.ofNat rL + Int.ofNat rEnd := by
          rw [← hlast]; rfl
        have hLh : altSumInt (L + 2) h =
            if (L + 1) % 2 = 0 then altSumInt (L + 1) h' + Int.ofNat (h ⟨L + 1, Nat.lt_succ_self (L + 1)⟩)
            else altSumInt (L + 1) h' - Int.ofNat (h ⟨L + 1, Nat.lt_succ_self (L + 1)⟩) := rfl
        have hLn : altSumInt (L + 2) n =
            if (L + 1) % 2 = 0 then altSumInt (L + 1) n' + Int.ofNat (n ⟨L + 1, Nat.lt_succ_self (L + 1)⟩)
            else altSumInt (L + 1) n' - Int.ofNat (n ⟨L + 1, Nat.lt_succ_self (L + 1)⟩) := rfl
        rw [hLh, hLn]
        if hp : L % 2 = 0 then
          have hp1 : (L + 1) % 2 = 1 := by rw [Nat.add_mod, hp]
          rw [if_pos hp] at hih
          have hne0 : ¬((L + 1) % 2 = 0) := by rw [hp1]; decide
          rw [if_neg hne0, if_neg hne0, if_neg hne0, ← hih, hlast_int]
          omega
        else
          have hp0 : L % 2 = 1 := by
            have hlt2 := Nat.mod_lt L (Nat.zero_lt_succ 1)
            match hmv : L % 2 with
            | 0 => exact False.elim (hp hmv)
            | 1 => rfl
            | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) (hmv ▸ hlt2))
          have hp1 : (L + 1) % 2 = 0 := by rw [Nat.add_mod, hp0]
          rw [if_neg hp] at hih
          rw [if_pos hp1, if_pos hp1, if_pos hp1, ← hih, hlast_int]
          omega
  intro L n h r heq
  have h := hgen L n h r 0 heq
  if hp : L % 2 = 0 then
    rw [if_pos hp] at h
    exact Eq.trans (Int.add_zero _).symm h
  else
    rw [if_neg hp] at h
    exact Eq.trans (Int.sub_zero _).symm h

private theorem part2_euler_char (A : CommRing) (L : Nat) (K : BoundedFreeComplex A L)
    (F : Field) (s : RingHom A F.toCommRing) :
    ∃ h : Fin (L + 1) → Nat,
      (∀ i : Fin (L + 1),
        HasCohomDim F
          (mapMat s (incomingDiff K i).2)
          (mapMat s (outgoingDiff K i).2)
          (h i)) ∧
      altSumInt (L + 1) h = altSumInt (L + 1) K.rank := by
  -- Extract rank and basis decomposition for each differential d_j (j : Fin L) via finite induction on L
  have hrank_all : ∀ (m : Nat) (f : Fin m → Σ (p q : Nat), Mat F.toCommRing p q),
      ∃ r : Fin m → Nat, ∀ j : Fin m,
        let ⟨p, q, M⟩ := f j
        r j ≤ q ∧
        (∃ B_im : Fin (r j) → Fin p → F.Carrier, IsBasis F (ImSub F M) B_im) ∧
        (∃ B_ker : Fin (q - r j) → Fin q → F.Carrier, IsBasis F (KerSub F M) B_ker) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ m' ihm =>
        intro f
        rcases hf0 : f ⟨0, Nat.zero_lt_succ m'⟩ with ⟨p0, q0, M0⟩
        rcases mat_rank_decomp F p0 q0 M0 with ⟨r0, _, hr0q, him0, hker0, _, _⟩
        rcases ihm (fun j => f j.succ) with ⟨rt, hrt⟩
        refine ⟨fun j => Fin.cases r0 rt j, fun j => ?_⟩
        refine Fin.cases ?_ hrt j
        change match f ⟨0, Nat.zero_lt_succ m'⟩ with
          | ⟨p, q, M⟩ => r0 ≤ q ∧ (∃ B_im : Fin r0 → Fin p → F.Carrier, IsBasis F (ImSub F M) B_im) ∧
            (∃ B_ker : Fin (q - r0) → Fin q → F.Carrier, IsBasis F (KerSub F M) B_ker)
        rw [hf0]
        exact ⟨hr0q, him0, hker0⟩
  let diffs : Fin L → Σ (p q : Nat), Mat F.toCommRing p q :=
    fun j => ⟨K.rank j.succ, K.rank j.castSucc, mapMat s (K.diff j)⟩
  rcases hrank_all L diffs with ⟨r, hr⟩
  -- Define h i = K.rank i - rPrev - rNext (actually prove HasCohomDim and h i + rPrev + rNext = K.rank i)
  have hdeg : ∀ i : Fin (L + 1),
      ∃ hi : Nat,
        HasCohomDim F (mapMat s (incomingDiff K i).2) (mapMat s (outgoingDiff K i).2) hi ∧
        hi + (match i with | ⟨0, _⟩ => 0 | ⟨k + 1, hk⟩ => r ⟨k, Nat.lt_of_succ_lt_succ hk⟩) +
          (if hlt : i.val < L then r ⟨i.val, hlt⟩ else 0) = K.rank i := by
    intro i
    let rPrev : Nat := match i with | ⟨0, _⟩ => 0 | ⟨k + 1, hk⟩ => r ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hdeg_body :
        ∀ (p_out : Nat) (d_out : Mat A p_out (K.rank i)) (rNext : Nat),
          rNext ≤ K.rank i →
          (∃ B_ker : Fin (K.rank i - rNext) → Fin (K.rank i) → F.Carrier, IsBasis F (KerSub F (mapMat s d_out)) B_ker) →
          matMul (mapMat s d_out) (mapMat s (incomingDiff K i).2) = (fun _ _ => F.zero) →
          ∃ hi : Nat,
            HasCohomDim F (mapMat s (incomingDiff K i).2) (mapMat s d_out) hi ∧
            hi + rPrev + rNext = K.rank i := by
      intro p_out d_out rNext hrNext_le hBker_ex hcompF
      rcases cohom_dim_from_ranks F (mapMat s (incomingDiff K i).2) (mapMat s d_out) hcompF with
        ⟨_, _, hi, _, hcohom, _, _, _, _, _⟩
      rcases hcohom with ⟨r0_w, B0_w, Z_w, hB0_w, hZ_w⟩
      have hrPrev_eq : r0_w = rPrev := by
        rcases i with ⟨i, hi_lt⟩
        cases i with
        | zero =>
            have htriv : IsBasis F (ImSub F (mapMat s (incomingDiff K ⟨0, hi_lt⟩).2)) (fun k : Fin 0 => Fin.elim0 k) := by
              refine ⟨fun k => Fin.elim0 k, fun _ _ k => Fin.elim0 k, ?_⟩
              intro v ⟨x, hx⟩; refine ⟨fun k => Fin.elim0 k, ?_⟩
              rw [← hx]; funext a; rfl
            exact basis_card_eq F hB0_w htriv
        | succ k =>
            rcases (hr ⟨k, Nat.lt_of_succ_lt_succ hi_lt⟩).2.1 with ⟨B_im, hB_im⟩
            exact basis_card_eq F hB0_w hB_im
      rcases hBker_ex with ⟨B_ker, hB_ker⟩
      have hker_eq : r0_w + hi = K.rank i - rNext := basis_card_eq F hZ_w hB_ker
      refine ⟨hi, ⟨r0_w, B0_w, Z_w, hB0_w, hZ_w⟩, ?_⟩
      have h1 := Nat.add_sub_of_le hrNext_le
      rw [← hker_eq, hrPrev_eq] at h1
      rw [Nat.add_comm hi rPrev, Nat.add_comm (rPrev + hi) rNext]
      exact h1
    if hlt : i.val < L then
      have hout : outgoingDiff K i = ⟨K.rank ⟨i.val + 1, Nat.succ_lt_succ hlt⟩, K.diff ⟨i.val, hlt⟩⟩ := dif_pos hlt
      rw [hout, dif_pos hlt]
      refine hdeg_body (K.rank ⟨i.val + 1, Nat.succ_lt_succ hlt⟩) (K.diff ⟨i.val, hlt⟩) (r ⟨i.val, hlt⟩)
        (hr ⟨i.val, hlt⟩).1 (hr ⟨i.val, hlt⟩).2.2 ?_
      rcases i with ⟨i, hi_lt⟩
      cases i with
      | zero => funext a b; exact Fin.elim0 b
      | succ k =>
          have hA := K.comp_zero ⟨k, Nat.lt_of_succ_lt hlt⟩ hlt
          funext a b
          have hAb := congrArg s.toFun (congrFun (congrFun hA a) b)
          rw [s.map_zero] at hAb
          simp only [matMul] at hAb ⊢
          rw [sumFin_map] at hAb
          rw [← hAb]
          exact sumFin_congr F.toCommRing (fun j => (s.map_mul _ _).symm)
    else
      have hout : outgoingDiff K i = ⟨0, fun j _ => Fin.elim0 j⟩ := dif_neg hlt
      rw [hout, dif_neg hlt]
      refine hdeg_body 0 (fun j _ => Fin.elim0 j) 0 (Nat.zero_le _) ?_ (funext fun a => Fin.elim0 a)
      refine ⟨stdBasis F.toCommRing (K.rank i), ?_⟩
      refine ⟨fun k => funext fun a => Fin.elim0 a, (stdBasis_isBasis F (K.rank i)).2.1,
              fun v _ => (stdBasis_isBasis F (K.rank i)).2.2 v trivial⟩
  -- Extract h : Fin (L + 1) → Nat constructively by induction on (L + 1)
  have hex_h : ∀ (m : Nat) (P : Fin m → Nat → Prop), (∀ i, ∃ v, P i v) → ∃ f : Fin m → Nat, ∀ i, P i (f i) := by
    intro m; induction m with
    | zero => intro _ _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m' ihm =>
        intro P hP
        rcases hP ⟨0, Nat.zero_lt_succ m'⟩ with ⟨v0, hv0⟩
        rcases ihm (fun i => P i.succ) (fun i => hP i.succ) with ⟨ft, hft⟩
        exact ⟨fun i => Fin.cases v0 ft i, fun i => Fin.cases hv0 hft i⟩
  rcases hex_h (L + 1) _ hdeg with ⟨h, hh⟩
  refine ⟨h, fun i => (hh i).1, altSumInt_telescoping L K.rank h r (fun i => (hh i).2)⟩

/-! ### Section 9: Part 3 - Explicit flat-family Ext jump over A^1_k -/

private def FunRing (k : Field) : CommRing where
  Carrier := k.Carrier → k.Carrier
  zero := fun _ => k.zero
  one := fun _ => k.one
  add f g := fun x => k.add (f x) (g x)
  neg f := fun x => k.neg (f x)
  mul f g := fun x => k.mul (f x) (g x)
  add_assoc f g h := funext (fun x => k.add_assoc (f x) (g x) (h x))
  zero_add f := funext (fun x => k.zero_add (f x))
  add_neg f := funext (fun x => k.add_neg (f x))
  add_comm f g := funext (fun x => k.add_comm (f x) (g x))
  mul_assoc f g h := funext (fun x => k.mul_assoc (f x) (g x) (h x))
  one_mul f := funext (fun x => k.one_mul (f x))
  mul_comm f g := funext (fun x => k.mul_comm (f x) (g x))
  left_distrib f g h := funext (fun x => k.left_distrib (f x) (g x) (h x))

private def evalHom (k : Field) (a : k.Carrier) : RingHom (FunRing k) k.toCommRing where
  toFun f := f a
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

private def extJumpComplex (k : Field) : BoundedFreeComplex (FunRing k) 1 where
  rank _ := 1
  diff _ _ _ := fun t => k.neg t
  comp_zero i hi := False.elim (Nat.not_lt_zero i.val (Nat.lt_of_succ_lt_succ hi))

private theorem cohom_1x1_zero (k : Field) (d0 : Mat k.toCommRing 1 0) (d1 : Mat k.toCommRing 1 1)
    (h0 : d1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ = k.zero) :
    HasCohomDim k d0 d1 1 := by
  refine ⟨0, fun i => Fin.elim0 i, fun _ _ => k.one, ?_, ?_⟩
  · refine ⟨fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, ?_⟩
    intro v ⟨x, hx⟩; refine ⟨fun i => Fin.elim0 i, ?_⟩
    rw [← hx]; funext i; rfl
  · refine ⟨fun _ => ?_, ?_, ?_⟩
    · funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi; simp only [matVec, sumFin, concatVecs, vecZero]
      rw [h0, zero_mul, add_zero]
    · intro c hc j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj
      have h := congrFun hc ⟨0, Nat.zero_lt_succ 0⟩
      simp only [linComb, sumFin, concatVecs, dif_neg (Nat.not_lt_zero 0), vecZero] at h
      rw [mul_one, add_zero] at h; exact h
    · intro v _
      refine ⟨fun _ => v ⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi; simp only [linComb, sumFin, concatVecs, dif_neg (Nat.not_lt_zero 0)]
      rw [mul_one, add_zero]

private theorem cohom_1x1_zero_deg1 (k : Field) (d0 : Mat k.toCommRing 1 1) (d1 : Mat k.toCommRing 0 1)
    (h0 : d0 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ = k.zero) :
    HasCohomDim k d0 d1 1 := by
  refine ⟨0, fun i => Fin.elim0 i, fun _ _ => k.one, ?_, ?_⟩
  · refine ⟨fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, ?_⟩
    intro v ⟨x, hx⟩; refine ⟨fun i => Fin.elim0 i, ?_⟩
    rw [← hx]; funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst hi; simp only [matVec, sumFin, linComb]
    rw [h0, zero_mul, add_zero]
  · refine ⟨fun _ => funext (fun i => Fin.elim0 i), ?_, ?_⟩
    · intro c hc j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj
      have h := congrFun hc ⟨0, Nat.zero_lt_succ 0⟩
      simp only [linComb, sumFin, concatVecs, dif_neg (Nat.not_lt_zero 0), vecZero] at h
      rw [mul_one, add_zero] at h; exact h
    · intro v _
      refine ⟨fun _ => v ⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi; simp only [linComb, sumFin, concatVecs, dif_neg (Nat.not_lt_zero 0)]
      rw [mul_one, add_zero]

private theorem cohom_1x1_nonzero_deg0 (k : Field) (d0 : Mat k.toCommRing 1 0) (d1 : Mat k.toCommRing 1 1)
    (hne : d1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ ≠ k.zero) :
    HasCohomDim k d0 d1 0 := by
  refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
  · refine ⟨fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, ?_⟩
    intro v ⟨x, hx⟩; refine ⟨fun i => Fin.elim0 i, ?_⟩
    rw [← hx]; funext i; rfl
  · refine ⟨fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, ?_⟩
    intro v hv; refine ⟨fun i => Fin.elim0 i, ?_⟩
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst hi
    have h := congrFun hv ⟨0, Nat.zero_lt_succ 0⟩
    simp only [matVec, sumFin, vecZero] at h
    rw [add_zero] at h
    match field_mul_eq_zero k h with
    | Or.inl h1 => exact False.elim (hne h1)
    | Or.inr h2 => exact h2

private theorem cohom_1x1_nonzero_deg1 (k : Field) (d0 : Mat k.toCommRing 1 1) (d1 : Mat k.toCommRing 0 1)
    (hne : d0 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ ≠ k.zero) :
    HasCohomDim k d0 d1 0 := by
  refine ⟨1, fun _ _ => k.one, fun i => Fin.elim0 i, ?_, ?_⟩
  · refine ⟨fun _ => ?_, ?_, ?_⟩
    · refine ⟨fun _ => k.inv (d0 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩), ?_⟩
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi; simp only [matVec, sumFin]
      rw [k.mul_inv _ hne, add_zero]
    · intro c hc j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj
      have h := congrFun hc ⟨0, Nat.zero_lt_succ 0⟩
      simp only [linComb, sumFin, vecZero] at h
      rw [mul_one, add_zero] at h; exact h
    · intro v _
      refine ⟨fun _ => v ⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi; simp only [linComb, sumFin]; rw [mul_one, add_zero]
  · refine ⟨fun _ => funext (fun i => Fin.elim0 i), ?_, ?_⟩
    · intro c hc j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj
      have h := congrFun hc ⟨0, Nat.zero_lt_succ 0⟩
      simp only [linComb, sumFin, concatVecs, dif_pos (Nat.zero_lt_succ 0), vecZero] at h
      rw [mul_one, add_zero] at h; exact h
    · intro v _
      refine ⟨fun _ => v ⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi; simp only [linComb, sumFin, concatVecs, dif_pos (Nat.zero_lt_succ 0)]
      rw [mul_one, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_435987.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact part1_semicontinuity
  · exact part2_euler_char
  · intro k
    refine ⟨FunRing k, extJumpComplex k, evalHom k, rfl, rfl, ?_, ?_, ?_⟩
    · exact cohom_1x1_zero k _ _ (neg_zero k.toCommRing)
    · exact cohom_1x1_zero_deg1 k _ _ (neg_zero k.toCommRing)
    · intro a ha
      exact ⟨cohom_1x1_nonzero_deg0 k _ _ (field_neg_ne_zero k ha),
             cohom_1x1_nonzero_deg1 k _ _ (field_neg_ne_zero k ha)⟩
