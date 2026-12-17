import OMAStatements.S_mo_41414

open OMA.S_mo_41414

private lemma binomNat_one (n : Nat) : binomNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binomNat n 0 + binomNat n 1 = n + 1
    have h0 : binomNat n 0 = 1 := by cases n <;> rfl
    rw [h0, ih]
    omega

private lemma fwdDiff_sub (k : Nat) (f g : Nat → Int) (t : Nat) :
    fwdDiff k (fun s => f s - g s) t = fwdDiff k f t - fwdDiff k g t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    unfold fwdDiff
    rw [ih (t + 1), ih t]
    omega

private lemma fwdDiff_shift_sub (k d : Nat) (f : Nat → Int) (t : Nat) (ht : d ≤ t) :
    fwdDiff k (fun s => f (s - d)) t = fwdDiff k f (t - d) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    unfold fwdDiff
    have ht1 : d ≤ t + 1 := Nat.le_succ_of_le ht
    rw [ih (t + 1) ht1, ih t ht]
    have hsub : t + 1 - d = (t - d) + 1 := by omega
    rw [hsub]

private lemma fwdDiff_shift1 (k : Nat) (f : Nat → Int) (t : Nat) :
    fwdDiff k (fun s => f (s + 1)) t = fwdDiff k f (t + 1) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    unfold fwdDiff
    rw [ih (t + 1), ih t]

private lemma fwdDiff_hilbPn (k m t : Nat) :
    fwdDiff k (hilbPn (m + k)) t = hilbPn m (t + k) := by
  induction k generalizing m t with
  | zero =>
    unfold fwdDiff
    simp only [Nat.add_zero]
  | succ k ih =>
    unfold fwdDiff
    have hstep : ∀ s : Nat, hilbPn (m + (k + 1)) (s + 1) - hilbPn (m + (k + 1)) s =
        hilbPn (m + k) (s + 1) := by
      intro s
      unfold hilbPn
      have h1 : s + 1 + (m + (k + 1)) = (s + (m + k + 1)) + 1 := by omega
      have h2 : m + (k + 1) = (m + k) + 1 := by omega
      have h4 : s + 1 + (m + k) = s + (m + k + 1) := by omega
      rw [h1, h2, h4]
      change ((binomNat (s + (m + k + 1)) (m + k) +
        binomNat (s + (m + k + 1)) ((m + k) + 1) : Nat) : Int) -
        (binomNat (s + (m + k + 1)) ((m + k) + 1) : Int) =
        (binomNat (s + (m + k + 1)) (m + k) : Int)
      rw [Int.natCast_add]
      omega
    have hcongr : fwdDiff k (hilbPn (m + (k + 1))) (t + 1) - fwdDiff k (hilbPn (m + (k + 1))) t =
        fwdDiff k (fun s => hilbPn (m + (k + 1)) (s + 1) - hilbPn (m + (k + 1)) s) t := by
      rw [fwdDiff_sub, fwdDiff_shift1]
    rw [hcongr]
    have hfun : (fun s => hilbPn (m + (k + 1)) (s + 1) - hilbPn (m + (k + 1)) s) =
        (fun s => hilbPn (m + k) (s + 1)) := funext hstep
    rw [hfun, fwdDiff_shift1, ih m (t + 1)]
    have hidx : t + 1 + k = t + (k + 1) := by omega
    rw [hidx]

private lemma fwdDiff_hilbHyp (k d t : Nat) (ht : d ≤ t) :
    fwdDiff k (hilbHyp (k + 1) d) t = (d : Int) := by
  unfold hilbHyp
  rw [fwdDiff_sub, fwdDiff_shift_sub k d (hilbPn (k + 1)) t ht]
  have h1 : k + 1 = 1 + k := by omega
  rw [h1, fwdDiff_hilbPn k 1 t, fwdDiff_hilbPn k 1 (t - d)]
  unfold hilbPn
  rw [binomNat_one, binomNat_one]
  omega

private def findHit {M : Nat} (p : Fin M → Bool) : (k : Nat) → k ≤ M → Option (Fin M)
  | 0, _ => none
  | k + 1, hk =>
    if p ⟨k, hk⟩ then some ⟨k, hk⟩
    else findHit p k (Nat.le_of_lt hk)

private lemma findHit_some {M : Nat} (p : Fin M → Bool) :
    ∀ (k : Nat) (hk : k ≤ M) (x : Fin M), findHit p k hk = some x → p x = true
  | 0, _, _, h => by cases h
  | k + 1, hk, x, h => by
    unfold findHit at h
    split at h
    · rename_i hp
      injection h with hx
      subst hx
      exact hp
    · exact findHit_some p k (Nat.le_of_lt hk) x h

private lemma findHit_none {M : Nat} (p : Fin M → Bool) :
    ∀ (k : Nat) (hk : k ≤ M), findHit p k hk = none →
      ∀ (x : Fin M), x.val < k → p x = false
  | 0, _, _, x, hx => by omega
  | k + 1, hk, h, x, hx => by
    unfold findHit at h
    split at h
    · cases h
    · rename_i hp
      cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with
      | inl heq =>
        have hxEq : x = ⟨k, hk⟩ := Fin.ext heq
        subst hxEq
        cases hpx : p ⟨k, hk⟩
        · rfl
        · exfalso; exact hp hpx
      | inr hlt =>
        exact findHit_none p k (Nat.le_of_lt hk) h x hlt

private def skipFin {M : Nat} (k0 : Fin (M + 1)) (i : Fin M) : Fin (M + 1) :=
  if i.val < k0.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private lemma skipFin_ne {M : Nat} (k0 : Fin (M + 1)) (i : Fin M) : skipFin k0 i ≠ k0 := by
  unfold skipFin
  split
  · rename_i hlt
    intro hEq
    have := congrArg Fin.val hEq
    dsimp only at this
    omega
  · rename_i hge
    intro hEq
    have := congrArg Fin.val hEq
    dsimp only at this
    omega

private lemma skipFin_inj {M : Nat} (k0 : Fin (M + 1)) {i j : Fin M}
    (h : skipFin k0 i = skipFin k0 j) : i = j := by
  have hv := congrArg Fin.val h
  unfold skipFin at hv
  split at hv <;> split at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)

private lemma fin_pigeonhole :
    ∀ (N : Nat) (f : Fin (N + 1) → Fin N), ∃ i j : Fin (N + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | N + 1, f => by
    let p1 : Fin (N + 2) → Bool := fun k => decide (f k = Fin.last N)
    cases h1 : findHit p1 (N + 2) (Nat.le_refl (N + 2)) with
    | none =>
      have hno : ∀ k : Fin (N + 2), f k ≠ Fin.last N := by
        intro k heq
        have hfalse := findHit_none p1 (N + 2) (Nat.le_refl (N + 2)) h1 k k.isLt
        have htrue : p1 k = true := decide_eq_true heq
        rw [htrue] at hfalse
        cases hfalse
      let g : Fin (N + 1) → Fin N := fun k =>
        ⟨(f k.castSucc).val, by
          have := (f k.castSucc).isLt
          have hne : (f k.castSucc).val ≠ N := fun hv => hno k.castSucc (Fin.ext hv)
          omega⟩
      rcases fin_pigeonhole N g with ⟨i, j, hij, hfg⟩
      refine ⟨i.castSucc, j.castSucc, fun h => hij (Fin.ext (by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this)),
        Fin.ext (congrArg (fun x : Fin N => x.val) hfg)⟩
    | some k0 =>
      have hk0 : f k0 = Fin.last N := of_decide_eq_true (findHit_some p1 (N + 2) (Nat.le_refl (N + 2)) k0 h1)
      let p2 : Fin (N + 1) → Bool := fun i => decide (f (skipFin k0 i) = Fin.last N)
      cases h2 : findHit p2 (N + 1) (Nat.le_refl (N + 1)) with
      | some i1 =>
        have hi1 : f (skipFin k0 i1) = Fin.last N :=
          of_decide_eq_true (findHit_some p2 (N + 1) (Nat.le_refl (N + 1)) i1 h2)
        exact ⟨skipFin k0 i1, k0, skipFin_ne k0 i1, hi1.trans hk0.symm⟩
      | none =>
        have hno2 : ∀ i : Fin (N + 1), f (skipFin k0 i) ≠ Fin.last N := by
          intro i heq
          have hfalse := findHit_none p2 (N + 1) (Nat.le_refl (N + 1)) h2 i i.isLt
          have htrue : p2 i = true := decide_eq_true heq
          rw [htrue] at hfalse
          cases hfalse
        let g : Fin (N + 1) → Fin N := fun i =>
          ⟨(f (skipFin k0 i)).val, by
            have := (f (skipFin k0 i)).isLt
            have hne : (f (skipFin k0 i)).val ≠ N := fun hv => hno2 i (Fin.ext hv)
            omega⟩
        rcases fin_pigeonhole N g with ⟨i, j, hij, hfg⟩
        exact ⟨skipFin k0 i, skipFin k0 j, fun h => hij (skipFin_inj k0 h),
          Fin.ext (congrArg (fun x : Fin N => x.val) hfg)⟩

private lemma no_inj_nat_to_fin (N : Nat) (f : Nat → Fin N) :
    ¬ (∀ i j : Nat, f i = f j → i = j) := by
  intro hinj
  rcases fin_pigeonhole N (fun k : Fin (N + 1) => f k.val) with ⟨i, j, hij, hEq⟩
  exact hij (Fin.ext (hinj i.val j.val hEq))

private lemma part1 (k : Nat) :
    (∀ d t : Nat, d ≤ t → fwdDiff k (hilbHyp (k + 1) d) t = (d : Int)) ∧
    (∀ d1 d2 : Nat, hilbHyp (k + 1) d1 = hilbHyp (k + 1) d2 ↔ d1 = d2) ∧
    (∀ N : Nat, ¬ ∃ f : Nat → Nat,
      (∀ i : Nat, f i ≤ N) ∧
      (∀ i j : Nat, hilbHyp (k + 1) (f i) = hilbHyp (k + 1) (f j) → i = j)) := by
  have hiff : ∀ d1 d2 : Nat, hilbHyp (k + 1) d1 = hilbHyp (k + 1) d2 ↔ d1 = d2 := by
    intro d1 d2
    constructor
    · intro hEq
      have h1 := fwdDiff_hilbHyp k d1 (d1 + d2) (Nat.le_add_right d1 d2)
      have h2 := fwdDiff_hilbHyp k d2 (d1 + d2) (Nat.le_add_left d2 d1)
      rw [hEq] at h1
      omega
    · intro hEq
      rw [hEq]
  refine ⟨fwdDiff_hilbHyp k, hiff, ?_⟩
  rintro N ⟨f, hle, hinj⟩
  apply no_inj_nat_to_fin (N + 1) (fun i => ⟨f i, Nat.lt_succ_of_le (hle i)⟩)
  intro i j hEq
  have hf : f i = f j := congrArg Fin.val hEq
  exact hinj i j ((hiff (f i) (f j)).mpr hf)

private lemma int_mul_le_mul_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := Int.le_trans ha hab
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb
  exact Int.le_trans h1 h2

private lemma surface_genus_bound {NS : Type} {inter : NS → NS → Int}
    {H K : NS} {IsCurve : NS → Prop} {m N : Nat}
    (hH2 : 0 < inter H H)
    (hHodge : ∀ D : NS, inter H H * inter D D ≤ inter H D * inter H D)
    (hNef : ∀ Y : NS, IsCurve Y → inter K Y ≤ (m : Int) * inter H Y)
    {Y : NS} {pa : Int}
    (hY : IsCurve Y) (hd1 : 1 ≤ inter H Y) (hdN : inter H Y ≤ (N : Int))
    (hadj : 2 * pa - 2 = inter Y Y + inter K Y) :
    2 * inter H H * pa ≤
      2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H := by
  have hH2_nn : 0 ≤ inter H H := Int.le_of_lt hH2
  have h1 : inter H H * (2 * pa - 2) = inter H H * (inter Y Y + inter K Y) :=
    congrArg (inter H H * ·) hadj
  have h2 : inter H H * inter Y Y ≤ inter H Y * inter H Y := hHodge Y
  have h3 : inter H Y * inter H Y ≤ (N : Int) * (N : Int) :=
    int_mul_le_mul_nonneg (by omega) (by omega) hdN hdN
  have h4 : inter H H * inter K Y ≤ inter H H * ((m : Int) * inter H Y) :=
    Int.mul_le_mul_of_nonneg_left (hNef Y hY) hH2_nn
  have hm_nn : 0 ≤ (m : Int) := Int.natCast_nonneg m
  have h5 : (m : Int) * inter H Y ≤ (m : Int) * (N : Int) :=
    Int.mul_le_mul_of_nonneg_left hdN hm_nn
  have h6 : inter H H * ((m : Int) * inter H Y) ≤ inter H H * ((m : Int) * (N : Int)) :=
    Int.mul_le_mul_of_nonneg_left h5 hH2_nn
  have hmul1 : inter H H * (2 * pa - 2) = 2 * inter H H * pa - 2 * inter H H := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (inter H H) 2]
  have hmul2 : inter H H * (inter Y Y + inter K Y) = inter H H * inter Y Y + inter H H * inter K Y :=
    Int.mul_add _ _ _
  have hmul3 : inter H H * ((m : Int) * (N : Int)) = (m : Int) * (N : Int) * inter H H :=
    Int.mul_comm _ _
  omega

private lemma part2 (NS : Type) (inter : NS → NS → Int) (H K : NS)
    (IsCurve : NS → Prop) (m N : Nat)
    (hH2 : 0 < inter H H)
    (hHodge : ∀ D : NS, inter H H * inter D D ≤ inter H D * inter H D)
    (hNef : ∀ Y : NS, IsCurve Y → inter K Y ≤ (m : Int) * inter H Y) :
    (∀ (Y : NS) (pa : Int),
      IsCurve Y → 1 ≤ inter H Y → inter H Y ≤ (N : Int) → 0 ≤ pa →
      2 * pa - 2 = inter Y Y + inter K Y →
      2 * inter H H * pa ≤
        2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H) ∧
    (¬ ∃ (Y : Nat → NS) (pa : Nat → Int),
      (∀ i : Nat, IsCurve (Y i)) ∧
      (∀ i : Nat, 1 ≤ inter H (Y i) ∧ inter H (Y i) ≤ (N : Int)) ∧
      (∀ i : Nat, 0 ≤ pa i) ∧
      (∀ i : Nat, 2 * pa i - 2 = inter (Y i) (Y i) + inter K (Y i)) ∧
      (∀ i j : Nat,
        surfHilb (inter H (Y i)) (pa i) = surfHilb (inter H (Y j)) (pa j) → i = j)) := by
  refine ⟨fun Y pa hY hd1 hdN _ hadj => surface_genus_bound hH2 hHodge hNef hY hd1 hdN hadj, ?_⟩
  rintro ⟨Y, pa, hC, hdeg, hpa0, hadj, hinj⟩
  let B : Int := 2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H
  let G : Nat := B.toNat
  have hpaBd : ∀ i : Nat, (pa i).toNat ≤ G := by
    intro i
    have hgb := surface_genus_bound hH2 hHodge hNef (hC i) (hdeg i).1 (hdeg i).2 (hadj i)
    have hle1 : pa i ≤ 2 * inter H H * pa i := by
      have h2H : (1 : Int) ≤ 2 * inter H H := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right h2H (hpa0 i)
      rw [Int.one_mul] at hmul
      exact hmul
    have hleB : pa i ≤ B := Int.le_trans hle1 hgb
    have hp0 := hpa0 i
    omega
  let enc : Nat → Fin ((N + 1) * (G + 1)) := fun i =>
    ⟨(inter H (Y i)).toNat * (G + 1) + (pa i).toNat, by
      have hdi : (inter H (Y i)).toNat ≤ N := by
        have := (hdeg i).1; have := (hdeg i).2; omega
      have hpi : (pa i).toNat ≤ G := hpaBd i
      have h1 : (inter H (Y i)).toNat * (G + 1) ≤ N * (G + 1) :=
        Nat.mul_le_mul_right (G + 1) hdi
      have h2 : (N + 1) * (G + 1) = N * (G + 1) + (G + 1) := Nat.succ_mul N (G + 1)
      omega⟩
  apply no_inj_nat_to_fin ((N + 1) * (G + 1)) enc
  intro i j hEq
  have hv : (inter H (Y i)).toNat * (G + 1) + (pa i).toNat =
      (inter H (Y j)).toNat * (G + 1) + (pa j).toNat := congrArg Fin.val hEq
  have hpi : (pa i).toNat < G + 1 := Nat.lt_succ_of_le (hpaBd i)
  have hpj : (pa j).toNat < G + 1 := Nat.lt_succ_of_le (hpaBd j)
  have hdiv : (inter H (Y i)).toNat = (inter H (Y j)).toNat := by
    have h1 := congrArg (· / (G + 1)) hv
    rw [Nat.mul_comm (inter H (Y i)).toNat (G + 1), Nat.mul_comm (inter H (Y j)).toNat (G + 1),
      Nat.mul_add_div (Nat.zero_lt_succ G), Nat.mul_add_div (Nat.zero_lt_succ G),
      Nat.div_eq_of_lt hpi, Nat.div_eq_of_lt hpj, Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hmod : (pa i).toNat = (pa j).toNat := by
    have h1 := congrArg (· % (G + 1)) hv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hpi, Nat.mod_eq_of_lt hpj] at h1
    exact h1
  have hdegEq : inter H (Y i) = inter H (Y j) := by
    have := (hdeg i).1; have := (hdeg j).1; omega
  have hpaEq : pa i = pa j := by
    have := hpa0 i; have := hpa0 j; omega
  have hhilb : surfHilb (inter H (Y i)) (pa i) = surfHilb (inter H (Y j)) (pa j) := by
    rw [hdegEq, hpaEq]
  exact hinj i j hhilb

private lemma sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
    exact h

private lemma part3 :
    (∀ p q : Int, 0 < p → 0 < q →
      0 < quadInter (p, q) (p, q) ∧
      (∀ D : Int × Int,
        quadInter (p, q) (p, q) * quadInter D D ≤
          quadInter (p, q) D * quadInter (p, q) D) ∧
      (∀ D : Int × Int, 0 ≤ D.1 → 0 ≤ D.2 →
        quadInter quadCanonical D ≤ 0 * quadInter (p, q) D)) ∧
    (∃ (D : Nat → Int × Int) (pa : Nat → Int),
      (∀ k : Nat, quadInter (1, 1) (D k) = 1) ∧
      (∀ k : Nat, 2 * pa k - 2 = quadInter (D k) (D k) + quadInter quadCanonical (D k)) ∧
      (∀ i j : Nat,
        surfHilb (quadInter (1, 1) (D i)) (pa i) =
          surfHilb (quadInter (1, 1) (D j)) (pa j) → i = j)) := by
  constructor
  · intro p q hp hq
    refine ⟨?_, ?_, ?_⟩
    · unfold quadInter
      dsimp only
      have h1 : 0 < p * q := Int.mul_pos hp hq
      have h2 : 0 < q * p := Int.mul_pos hq hp
      omega
    · intro D
      unfold quadInter
      dsimp only
      have hsq : 0 ≤ (p * D.2 - q * D.1) * (p * D.2 - q * D.1) := sq_nonneg_int _
      have hid : (p * D.2 + q * D.1) * (p * D.2 + q * D.1) -
          (p * q + q * p) * (D.1 * D.2 + D.2 * D.1) =
          (p * D.2 - q * D.1) * (p * D.2 - q * D.1) := by
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have c1 : p * (q * (D.1 * D.2)) = p * (D.2 * (q * D.1)) := by
          rw [Int.mul_comm D.1 D.2, ← Int.mul_assoc q D.2 D.1, Int.mul_comm q D.2, Int.mul_assoc]
        have c2 : p * (q * (D.2 * D.1)) = p * (D.2 * (q * D.1)) := by
          rw [← Int.mul_assoc q D.2 D.1, Int.mul_comm q D.2, Int.mul_assoc]
        have c3 : q * (p * (D.1 * D.2)) = q * (D.1 * (p * D.2)) := by
          rw [← Int.mul_assoc p D.1 D.2, Int.mul_comm p D.1, Int.mul_assoc]
        have c4 : q * (p * (D.2 * D.1)) = q * (D.1 * (p * D.2)) := by
          rw [Int.mul_comm D.2 D.1, ← Int.mul_assoc p D.1 D.2, Int.mul_comm p D.1, Int.mul_assoc]
        omega
      omega
    · intro D h1 h2
      unfold quadInter quadCanonical
      omega
  · refine ⟨fun k => ((k : Int) + 1, -(k : Int)), fun k => -((k : Int) * ((k : Int) + 1)), ?_, ?_, ?_⟩
    · intro k
      unfold quadInter
      dsimp only
      omega
    · intro k
      unfold quadInter quadCanonical
      dsimp only
      simp only [Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    · intro i j hEq
      have h0 := congrFun hEq 0
      unfold surfHilb at h0
      simp only [Int.mul_zero, Int.zero_add] at h0
      have hprod : (i : Int) * ((i : Int) + 1) = (j : Int) * ((j : Int) + 1) := by omega
      have hnat : i * (i + 1) = j * (j + 1) := by
        have hcast : ((i * (i + 1) : Nat) : Int) = ((j * (j + 1) : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_add]
          exact hprod
        exact Int.ofNat.inj hcast
      cases Nat.lt_trichotomy i j with
      | inl hlt =>
        have hle1 : i + 1 ≤ j := hlt
        have h1 : i * (i + 1) < j * (j + 1) := by
          have ha : i * (i + 1) ≤ j * (i + 1) := Nat.mul_le_mul_right (i + 1) (Nat.le_of_lt hlt)
          have hb : j * (i + 1) < j * (j + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          exact Nat.lt_of_le_of_lt ha hb
        omega
      | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt =>
          have h1 : j * (j + 1) < i * (i + 1) := by
            have ha : j * (j + 1) ≤ i * (j + 1) := Nat.mul_le_mul_right (j + 1) (Nat.le_of_lt hgt)
            have hb : i * (j + 1) < i * (i + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            exact Nat.lt_of_le_of_lt ha hb
          omega

theorem OMA.solution : type_of% @OMA.S_mo_41414.main :=
  ⟨part1, part2, part3⟩
