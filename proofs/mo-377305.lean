import OMAStatements.S_mo_377305

namespace OMA.S_mo_377305

private theorem smul_zero_m {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (a : R) : act.smul a 0 = 0 := by
  have h := act.smul_add a 0 0
  rw [add_zero] at h
  have h2 : act.smul a 0 + act.smul a 0 = act.smul a 0 + 0 := by
    rw [← h, add_zero]
  exact add_left_cancel h2

private theorem zero_smul_m {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (x : M) : act.smul 0 x = 0 := by
  have h := act.add_smul 0 0 x
  rw [add_zero] at h
  have h2 : act.smul 0 x + act.smul 0 x = act.smul 0 x + 0 := by
    rw [← h, add_zero]
  exact add_left_cancel h2

private theorem neg_smul_m {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (a : R) (x : M) : act.smul (-a) x = -act.smul a x := by
  have h := act.add_smul (-a) a x
  rw [neg_add_cancel, zero_smul_m] at h
  rw [← add_zero (act.smul (-a) x), ← add_neg_cancel (act.smul a x), ← add_assoc,
      ← h, zero_add]

private theorem sub_smul_m {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (a b : R) (x : M) :
    act.smul (a - b) x = act.smul a x - act.smul b x := by
  rw [sub_eq_add_neg, act.add_smul, neg_smul_m, ← sub_eq_add_neg]

private theorem smul_neg_m {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (a : R) (x : M) : act.smul a (-x) = -act.smul a x := by
  have h := act.smul_add a (-x) x
  rw [neg_add_cancel, smul_zero_m] at h
  rw [← add_zero (act.smul a (-x)), ← add_neg_cancel (act.smul a x), ← add_assoc,
      ← h, zero_add]

private theorem smul_sub_m {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (a : R) (x y : M) :
    act.smul a (x - y) = act.smul a x - act.smul a y := by
  rw [sub_eq_add_neg, act.smul_add, smul_neg_m, ← sub_eq_add_neg]

private theorem sumFinM_congr {M : Type} [AddCommGroup M] {r : Nat} {f g : Fin r → M}
    (h : ∀ i, f i = g i) : sumFinM r f = sumFinM r g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFinM]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFinM_add {M : Type} [AddCommGroup M] (r : Nat) (f g : Fin r → M) :
    sumFinM r (fun i => f i + g i) = sumFinM r f + sumFinM r g := by
  induction r with
  | zero =>
    dsimp [sumFinM]
    rw [add_zero]
  | succ k ih =>
    dsimp [sumFinM]
    rw [ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (sumFinM k fun i => g i.castSucc), add_assoc]

private theorem sumFinM_neg {M : Type} [AddCommGroup M] (r : Nat) (f : Fin r → M) :
    sumFinM r (fun i => -f i) = -sumFinM r f := by
  induction r with
  | zero =>
    dsimp [sumFinM]
    have h0 : -(0 : M) = 0 := by rw [← add_zero (-(0 : M)), neg_add_cancel]
    exact h0.symm
  | succ k ih =>
    dsimp [sumFinM]
    rw [ih]
    have hadd : (-sumFinM k (fun i => f i.castSucc) + -f ⟨k, Nat.lt_succ_self k⟩) +
        (sumFinM k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) = 0 := by
      rw [add_assoc, ← add_assoc (-f ⟨k, Nat.lt_succ_self k⟩),
          add_comm (-f ⟨k, Nat.lt_succ_self k⟩), add_assoc, neg_add_cancel, add_zero,
          neg_add_cancel]
    rw [← add_zero (-sumFinM k (fun i => f i.castSucc) + -f ⟨k, Nat.lt_succ_self k⟩),
        ← add_neg_cancel (sumFinM k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩),
        ← add_assoc, hadd, zero_add]

private theorem sumFinM_sub {M : Type} [AddCommGroup M] (r : Nat) (f g : Fin r → M) :
    sumFinM r (fun i => f i - g i) = sumFinM r f - sumFinM r g := by
  have h : sumFinM r (fun i => f i - g i) = sumFinM r (fun i => f i + -g i) := by
    apply sumFinM_congr
    intro i
    exact sub_eq_add_neg (f i) (g i)
  rw [h, sumFinM_add, sumFinM_neg, ← sub_eq_add_neg]

private theorem sumFinM_smul {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (a : R) (r : Nat) (f : Fin r → M) :
    act.smul a (sumFinM r f) = sumFinM r (fun i => act.smul a (f i)) := by
  induction r with
  | zero =>
    dsimp [sumFinM]
    exact smul_zero_m act a
  | succ k ih =>
    dsimp [sumFinM]
    rw [act.smul_add, ih]

private theorem fin_exists_to_fun {α : Type} :
    ∀ (r : Nat) (P : Fin r → α → Prop), (∀ i, ∃ x, P i x) → ∃ f : Fin r → α, ∀ i, P i (f i)
  | 0, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | k + 1, P, h => by
    obtain ⟨f', hf'⟩ := fin_exists_to_fun k (fun i x => P i.castSucc x) (fun i => h i.castSucc)
    obtain ⟨xk, hxk⟩ := h ⟨k, Nat.lt_succ_self k⟩
    refine ⟨fun i => if hi : i.val < k then f' ⟨i.val, hi⟩ else xk, fun i => ?_⟩
    if hi : i.val < k then
      dsimp
      rw [dif_pos hi]
      have hieq : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
      exact Eq.mp (congrArg (fun x => P x (f' ⟨i.val, hi⟩)) hieq) (hf' ⟨i.val, hi⟩)
    else
      dsimp
      rw [dif_neg hi]
      have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hieq]
      exact hxk

private theorem natCast_add_r {R : Type} [CommRing R] (a b : Nat) :
    ((a + b : Nat) : R) = (a : R) + (b : R) := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.cast_zero, add_zero]
  | succ m ih => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ih, add_assoc]

private theorem natCast_mul_r {R : Type} [CommRing R] (a b : Nat) :
    ((a * b : Nat) : R) = (a : R) * (b : R) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.cast_zero, zero_mul]
  | succ m ih => rw [Nat.succ_mul, natCast_add_r, ih, Nat.cast_succ, add_mul, one_mul]

private theorem int_cast_mul_nat {R : Type} [CommRing R] (l : Nat) (k : Int) :
    (((l : Int) * k : Int) : R) = (l : R) * (k : R) := by
  cases k with
  | ofNat m =>
    have heq : (l : Int) * Int.ofNat m = Int.ofNat (l * m) := rfl
    rw [heq]
    have h1 : (Int.ofNat (l * m) : R) = ((l * m : Nat) : R) := AddGroupWithOne.intCast_ofNat (l * m)
    have h2 : (Int.ofNat m : R) = (m : R) := AddGroupWithOne.intCast_ofNat m
    rw [h1, h2, natCast_mul_r]
  | negSucc m =>
    cases l with
    | zero =>
      have heq : ((0 : Nat) : Int) * Int.negSucc m = Int.ofNat 0 := Int.zero_mul _
      rw [heq]
      have h1 : (Int.ofNat 0 : R) = ((0 : Nat) : R) := AddGroupWithOne.intCast_ofNat 0
      rw [h1, Nat.cast_zero, zero_mul]
    | succ l' =>
      have heq : ((l' + 1 : Nat) : Int) * Int.negSucc m = Int.negSucc ((l' + 1) * (m + 1) - 1) := by
        change ((l' + 1 : Nat) : Int) * -((m + 1 : Nat) : Int) = -((((l' + 1) * (m + 1) - 1 + 1 : Nat) : Int))
        have hpos : 1 ≤ (l' + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos l') (Nat.succ_pos m)
        rw [Nat.sub_add_cancel hpos, Int.mul_neg]
        rfl
      rw [heq]
      have h1 : (Int.negSucc ((l' + 1) * (m + 1) - 1) : R) = -((((l' + 1) * (m + 1) - 1 + 1 : Nat) : R)) :=
        AddGroupWithOne.intCast_negSucc ((l' + 1) * (m + 1) - 1)
      have h2 : (Int.negSucc m : R) = -((m + 1 : Nat) : R) := AddGroupWithOne.intCast_negSucc m
      have hpos : 1 ≤ (l' + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos l') (Nat.succ_pos m)
      rw [h1, h2, Nat.sub_add_cancel hpos, natCast_mul_r, mul_neg]

private theorem tateExtension_l_saturated {r l : Nat} {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (ψ : (Fin r → Int) → M)
    (hR : IsLAdicRing R l) (hZLin : IsZLinear act ψ) (hSat : IsLSaturated r l act ψ)
    (c : Fin r → R) (y : M) (h : tateExtension r act ψ c = act.smul (l : R) y) :
    ∀ i : Fin r, ∃ q : R, c i = (l : R) * q := by
  have hdec : ∀ i : Fin r, ∃ p : Int × R, c i = (p.1 : R) + (l : R) * p.2 := by
    intro i
    obtain ⟨a, q, hcq⟩ := hR.residue_decomp (c i)
    exact ⟨(a, q), hcq⟩
  obtain ⟨pq, hpq⟩ := fin_exists_to_fun r _ hdec
  let a : Fin r → Int := fun i => (pq i).1
  let q : Fin r → R := fun i => (pq i).2
  have hsplit : tateExtension r act ψ c =
      ψ a + act.smul (l : R) (tateExtension r act ψ q) := by
    dsimp [tateExtension]
    rw [hZLin a, sumFinM_smul, ← sumFinM_add]
    apply sumFinM_congr
    intro i
    rw [hpq i, act.add_smul, act.mul_smul]
  have hψa : ψ a = act.smul (l : R) (y - tateExtension r act ψ q) := by
    rw [smul_sub_m]
    have h1 : ψ a + act.smul (l : R) (tateExtension r act ψ q) = act.smul (l : R) y := by
      rw [← hsplit, h]
    rw [← add_zero (ψ a), ← add_neg_cancel (act.smul (l : R) (tateExtension r act ψ q)),
        ← add_assoc, h1, ← sub_eq_add_neg]
  have hdvd := hSat a ⟨y - tateExtension r act ψ q, hψa⟩
  intro i
  obtain ⟨k, hk⟩ := hdvd i
  refine ⟨(k : R) + q i, ?_⟩
  rw [hpq i]
  dsimp [a, q] at hk ⊢
  rw [hk, int_cast_mul_nat, mul_add]

private theorem lpow_torsion_free {R M : Type} [CommRing R] [AddCommGroup M]
    (l : Nat) (act : RModAction R M) (hMod : IsLTorsionFreeMod l act) :
    ∀ (n : Nat) (x : M), act.smul ((l : R) ^ n) x = 0 → x = 0
  | 0, x, h => by
    rw [pow_zero, act.one_smul] at h
    exact h
  | n + 1, x, h => by
    rw [pow_succ, mul_comm, act.mul_smul] at h
    exact lpow_torsion_free l act hMod n x (hMod _ h)

private theorem tateExtension_zero_implies_zero {r l : Nat} {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (ψ : (Fin r → Int) → M)
    (hR : IsLAdicRing R l) (hMod : IsLTorsionFreeMod l act)
    (hZLin : IsZLinear act ψ) (hSat : IsLSaturated r l act ψ)
    (c : Fin r → R) (hc : tateExtension r act ψ c = 0) : ∀ i : Fin r, c i = 0 := by
  have hpow : ∀ n : Nat, ∃ d : Fin r → R, ∀ i : Fin r, c i = ((l : R) ^ n) * d i := by
    intro n
    induction n with
    | zero =>
      refine ⟨c, fun i => ?_⟩
      rw [pow_zero, one_mul]
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih
      have htd0 : tateExtension r act ψ d = 0 := by
        apply lpow_torsion_free l act hMod k
        have heq : act.smul ((l : R) ^ k) (tateExtension r act ψ d) = tateExtension r act ψ c := by
          dsimp [tateExtension]
          rw [sumFinM_smul]
          apply sumFinM_congr
          intro i
          rw [← act.mul_smul, ← hd i]
        rw [heq, hc]
      have hdsat : ∀ i : Fin r, ∃ q : R, d i = (l : R) * q :=
        tateExtension_l_saturated act ψ hR hZLin hSat d 0 (by rw [htd0, smul_zero_m])
      obtain ⟨d', hd'⟩ := fin_exists_to_fun r _ hdsat
      refine ⟨d', fun i => ?_⟩
      rw [hd i, hd' i, ← mul_assoc, pow_succ]
  intro i
  apply hR.l_hausdorff
  intro n
  obtain ⟨d, hd⟩ := hpow n
  exact ⟨d i, hd i⟩

private theorem universal_tate_injectivity (r l : Nat) (R M : Type) [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (ψ : (Fin r → Int) → M)
    (hR : IsLAdicRing R l) (hMod : IsLTorsionFreeMod l act)
    (hZLin : IsZLinear act ψ) (hSat : IsLSaturated r l act ψ) :
    (∀ c₁ c₂ : Fin r → R, tateExtension r act ψ c₁ = tateExtension r act ψ c₂ → c₁ = c₂) ∧
      (∀ (c : Fin r → R) (y : M), tateExtension r act ψ c = act.smul (l : R) y →
        ∀ i : Fin r, ∃ q : R, c i = (l : R) * q) := by
  refine ⟨?_, tateExtension_l_saturated act ψ hR hZLin hSat⟩
  intro c₁ c₂ heq
  have hsub0 : tateExtension r act ψ (fun i => c₁ i - c₂ i) = 0 := by
    dsimp [tateExtension]
    have h1 : sumFinM r (fun i => act.smul (c₁ i - c₂ i) (ψ (stdBasis r i))) =
        sumFinM r (fun i => act.smul (c₁ i) (ψ (stdBasis r i)) - act.smul (c₂ i) (ψ (stdBasis r i))) := by
      apply sumFinM_congr
      intro i
      exact sub_smul_m act (c₁ i) (c₂ i) (ψ (stdBasis r i))
    rw [h1, sumFinM_sub]
    dsimp [tateExtension] at heq
    rw [heq, sub_self]
  have h0 := tateExtension_zero_implies_zero act ψ hR hMod hZLin hSat _ hsub0
  funext i
  have hi := h0 i
  rw [← zero_add (c₂ i), ← hi, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private theorem sumFinR_congr {R : Type} [CommRing R] {g : Nat} {f₁ f₂ : Fin g → R}
    (h : ∀ i, f₁ i = f₂ i) : sumFinR g f₁ = sumFinR g f₂ := by
  induction g with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFinR]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFinR_zero {R : Type} [CommRing R] (g : Nat) :
    sumFinR g (fun _ => (0 : R)) = 0 := by
  induction g with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFinR]
    rw [ih, add_zero]

private theorem sumFinR_ite_eq {R : Type} [CommRing R] {g : Nat} (i : Fin g) (f : Fin g → R) :
    sumFinR g (fun j => if j = i then f j else 0) = f i := by
  induction g with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    dsimp [sumFinR]
    if hik : i.val = k then
      have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi
      have hzero : sumFinR k (fun j : Fin k =>
          if j.castSucc = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) then f j.castSucc else 0) = 0 := by
        trans (sumFinR k (fun _ => (0 : R)))
        · apply sumFinR_congr
          intro j
          have hne : j.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [Fin.castSucc] at hv
            have := j.isLt
            omega
          rw [if_neg hne]
        · exact sumFinR_zero k
      rw [hzero, if_pos rfl, zero_add]
    else
      have hlt : i.val < k := by have := i.isLt; omega
      let i' : Fin k := ⟨i.val, hlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i := by
        intro h
        exact hik (congrArg Fin.val h).symm
      rw [if_neg hlast, add_zero]
      have hcongr :
          sumFinR k (fun j : Fin k => if j.castSucc = i then f j.castSucc else 0) =
          sumFinR k (fun j : Fin k => if j = i' then f j.castSucc else 0) := by
        apply sumFinR_congr
        intro j
        if hji : j = i' then
          rw [if_pos hji, if_pos (by rw [hji, ← hi])]
        else
          rw [if_neg hji, if_neg (fun h => hji (Fin.ext (by have := congrArg Fin.val h; exact this)))]
      rw [hcongr, ih i' (fun j => f j.castSucc), ← hi]

private theorem sumFinR_two_terms {R : Type} [CommRing R] {g : Nat} (a b : Fin g) (hab : a ≠ b)
    (va vb : R) :
    sumFinR g (fun j => if j = a then va else if j = b then vb else 0) = va + vb := by
  have hsplit : sumFinR g (fun j => if j = a then va else if j = b then vb else 0) =
      sumFinR g (fun j => (if j = a then va else 0) + (if j = b then vb else 0)) := by
    apply sumFinR_congr
    intro j
    if hja : j = a then
      have hjb : j ≠ b := fun h => hab (hja.symm.trans h)
      rw [if_pos hja, if_pos hja, if_neg hjb, add_zero]
    else
      rw [if_neg hja, if_neg hja, zero_add]
  have hadd : ∀ (k : Nat) (f₁ f₂ : Fin k → R),
      sumFinR k (fun j => f₁ j + f₂ j) = sumFinR k f₁ + sumFinR k f₂ := by
    intro k f₁ f₂
    induction k with
    | zero =>
      dsimp [sumFinR]
      rw [add_zero]
    | succ m ih =>
      dsimp [sumFinR]
      rw [ih, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc, add_comm (sumFinR m fun i => f₂ i.castSucc), add_assoc]
  rw [hsplit, hadd, sumFinR_ite_eq a (fun _ => va), sumFinR_ite_eq b (fun _ => vb)]

private theorem elliptic_power_tate_injective (g : Nat) (R : Type) [CommRing R]
    (hg : 2 ≤ g) (h10 : (1 : R) ≠ 0) :
    (∀ c₁ c₂ : Fin g → R, projTateMap g R c₁ = projTateMap g R c₂ → c₁ = c₂) ∧
      (∀ f : Fin g → Int, ∃ v : Fin g → R × R,
        (∃ i : Fin g, v i ≠ (0, 0)) ∧
        projTateMap g R (fun i => (f i : R)) v = (0, 0)) := by
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ heq
    funext i
    let e : Fin g → R × R := fun j => if j = i then (1, 0) else (0, 0)
    have h1 := congrArg Prod.fst (congrFun heq e)
    dsimp [projTateMap, e] at h1
    have hsimp : ∀ c : Fin g → R,
        sumFinR g (fun j => c j * (if j = i then ((1 : R), (0 : R)) else (0, 0)).1) = c i := by
      intro c
      have hc : sumFinR g (fun j => c j * (if j = i then ((1 : R), (0 : R)) else (0, 0)).1) =
          sumFinR g (fun j => if j = i then c j else 0) := by
        apply sumFinR_congr
        intro j
        if hji : j = i then
          rw [if_pos hji, if_pos hji, mul_one]
        else
          rw [if_neg hji, if_neg hji, mul_zero]
      rw [hc, sumFinR_ite_eq i c]
    rw [hsimp c₁, hsimp c₂] at h1
    exact h1
  · intro f
    let i0 : Fin g := ⟨0, by omega⟩
    let i1 : Fin g := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i0, i1] at hv
      omega
    by_cases hf0 : (f i0 : R) = 0
    · let v : Fin g → R × R := fun j => if j = i0 then (1, 0) else (0, 0)
      refine ⟨v, ⟨i0, ?_⟩, ?_⟩
      · intro h
        dsimp [v] at h
        exact h10 (congrArg Prod.fst h)
      · dsimp [projTateMap, v]
        apply Prod.ext
        · have h1 : sumFinR g (fun j => (f j : R) * (if j = i0 then ((1 : R), (0 : R)) else (0, 0)).1) =
              sumFinR g (fun j => if j = i0 then (f j : R) else 0) := by
            apply sumFinR_congr
            intro j
            if hji : j = i0 then
              rw [if_pos hji, if_pos hji, mul_one]
            else
              rw [if_neg hji, if_neg hji, mul_zero]
          rw [h1, sumFinR_ite_eq i0 (fun j => (f j : R)), hf0]
        · trans (sumFinR g (fun _ => (0 : R)))
          · apply sumFinR_congr
            intro j
            if hji : j = i0 then
              rw [if_pos hji, mul_zero]
            else
              rw [if_neg hji, mul_zero]
          · exact sumFinR_zero g
    · let v : Fin g → R × R := fun j =>
        if j = i0 then (-(f i1 : R), 0)
        else if j = i1 then ((f i0 : R), 0)
        else (0, 0)
      refine ⟨v, ⟨i1, ?_⟩, ?_⟩
      · intro h
        dsimp [v] at h
        exact hf0 (congrArg Prod.fst h)
      · dsimp [projTateMap, v]
        apply Prod.ext
        · have h1 : sumFinR g (fun j => (f j : R) *
              (if j = i0 then (-(f i1 : R), (0 : R)) else if j = i1 then ((f i0 : R), 0) else (0, 0)).1) =
              sumFinR g (fun j => if j = i0 then (f i0 : R) * -(f i1 : R)
                else if j = i1 then (f i1 : R) * (f i0 : R) else 0) := by
            apply sumFinR_congr
            intro j
            if hj0 : j = i0 then
              rw [if_pos hj0, if_pos hj0, hj0]
            else if hj1 : j = i1 then
              rw [if_neg hj0, if_pos hj1, if_neg hj0, if_pos hj1, hj1]
            else
              rw [if_neg hj0, if_neg hj1, if_neg hj0, if_neg hj1, mul_zero]
          rw [h1, sumFinR_two_terms i0 i1 hne, mul_neg, mul_comm (f i1 : R) (f i0 : R), neg_add_cancel]
        · trans (sumFinR g (fun _ => (0 : R)))
          · apply sumFinR_congr
            intro j
            if hj0 : j = i0 then
              rw [if_pos hj0, mul_zero]
            else if hj1 : j = i1 then
              rw [if_neg hj0, if_pos hj1, mul_zero]
            else
              rw [if_neg hj0, if_neg hj1, mul_zero]
          · exact sumFinR_zero g

private theorem padicInt_ext {l : Nat} {x y : PadicInt l} (h : ∀ n, x.digit n = y.digit n) :
    x = y := by
  cases x
  cases y
  congr
  funext n
  exact h n

private theorem padicInt_digit_zero {l : Nat} (x : PadicInt l) : x.digit 0 = 0 := by
  have hb := x.bound 0
  rw [Nat.pow_zero] at hb
  omega

private theorem padicInt_compat_l_dvd {l : Nat} (x : PadicInt l) :
    ∀ n : Nat, (l : Int) ∣ (x.digit (n + 1) - x.digit 1)
  | 0 => ⟨0, by dsimp; omega⟩
  | k + 1 => by
    obtain ⟨q1, hq1⟩ := padicInt_compat_l_dvd x k
    obtain ⟨q2, hq2⟩ := x.compat (k + 1)
    have hpow : ((l ^ (k + 1) : Nat) : Int) = (l : Int) * ((l ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hpow] at hq2
    refine ⟨((l ^ k : Nat) : Int) * q2 + q1, ?_⟩
    rw [Int.mul_add, ← Int.mul_assoc]
    omega

private theorem padicInt_scaleLPow_zero {l : Nat} (hl : 1 ≤ l) :
    ∀ (n k : Nat) (q : PadicInt l), k ≤ n → (PadicInt.scaleLPow l hl n q).digit k = 0
  | 0, k, q, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    exact padicInt_digit_zero q
  | n + 1, 0, _, _ => rfl
  | n + 1, k + 1, q, hk => by
    dsimp [PadicInt.scaleLPow, PadicInt.scaleL]
    rw [padicInt_scaleLPow_zero hl n k q (by omega)]
    omega

private theorem padicInt_properties (l : Nat) (hl : 2 ≤ l) :
    (∀ x : PadicInt l, PadicInt.scaleL l (by omega) x = PadicInt.zero l (by omega) →
      x = PadicInt.zero l (by omega)) ∧
      (∀ x : PadicInt l, (∀ n : Nat, ∃ q : PadicInt l, x = PadicInt.scaleLPow l (by omega) n q) →
        x = PadicInt.zero l (by omega)) ∧
      (∀ x : PadicInt l, ∃ q : PadicInt l,
        x = PadicInt.add l (by omega) (PadicInt.ofInt l (by omega) (x.digit 1))
              (PadicInt.scaleL l (by omega) q)) ∧
      (∀ a : Int, (∃ q : PadicInt l,
        PadicInt.ofInt l (by omega) a = PadicInt.scaleL l (by omega) q) ↔ (l : Int) ∣ a) := by
  have hl1 : 1 ≤ l := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    apply padicInt_ext
    intro n
    have h1 := congrArg (fun z : PadicInt l => z.digit (n + 1)) hx
    dsimp [PadicInt.scaleL, PadicInt.zero] at h1
    rcases Int.mul_eq_zero.mp h1 with h0 | h0
    · omega
    · exact h0
  · intro x hx
    apply padicInt_ext
    intro n
    obtain ⟨q, hq⟩ := hx n
    rw [hq]
    exact padicInt_scaleLPow_zero hl1 n n q (Nat.le_refl n)
  · intro x
    let q : PadicInt l := {
      digit := fun n => ((x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int)) / (l : Int)
      bound := fun n => by
        have hp : 0 < l ^ (n + 1) := Nat.pow_pos (by omega)
        have hr0 : 0 ≤ (x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int) :=
          Int.emod_nonneg _ (by omega)
        have hrlt : (x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int) <
            ((l ^ (n + 1) : Nat) : Int) := Int.emod_lt_of_pos _ (by omega)
        have hpow : ((l ^ (n + 1) : Nat) : Int) = (l : Int) * ((l ^ n : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hdiv := Int.mul_ediv_add_emod
          ((x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int)) (l : Int)
        have hmod0 : 0 ≤ ((x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int)) % (l : Int) :=
          Int.emod_nonneg _ (by omega)
        constructor
        · exact Int.ediv_nonneg hr0 (by omega)
        · if hge : ((l ^ n : Nat) : Int) ≤
              ((x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int)) / (l : Int) then
            have hmul := Int.mul_le_mul_of_nonneg_left hge (by omega : (0 : Int) ≤ (l : Int))
            rw [← hpow] at hmul
            omega
          else
            omega
      compat := fun n => by
        have hdiv_r1 := Int.mul_ediv_add_emod (x.digit (n + 1) - x.digit 1) ((l ^ (n + 1) : Nat) : Int)
        have hdiv_r2 := Int.mul_ediv_add_emod (x.digit (n + 2) - x.digit 1) ((l ^ (n + 2) : Nat) : Int)
        have hpow1 : ((l ^ (n + 1) : Nat) : Int) = (l : Int) * ((l ^ n : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm]; omega
        have hpow2 : ((l ^ (n + 2) : Nat) : Int) = (l : Int) * ((l ^ (n + 1) : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm]; omega
        have hl_r1 : (l : Int) ∣ ((x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int)) := by
          obtain ⟨k1, hk1⟩ := padicInt_compat_l_dvd x n
          refine ⟨k1 - ((l ^ n : Nat) : Int) * ((x.digit (n + 1) - x.digit 1) / ((l ^ (n + 1) : Nat) : Int)), ?_⟩
          rw [Int.mul_sub, ← Int.mul_assoc, ← hpow1]
          omega
        have hl_r2 : (l : Int) ∣ ((x.digit (n + 2) - x.digit 1) % ((l ^ (n + 2) : Nat) : Int)) := by
          obtain ⟨k2, hk2⟩ := padicInt_compat_l_dvd x (n + 1)
          change x.digit (n + 2) - x.digit 1 = (l : Int) * k2 at hk2
          refine ⟨k2 - ((l ^ (n + 1) : Nat) : Int) * ((x.digit (n + 2) - x.digit 1) / ((l ^ (n + 2) : Nat) : Int)), ?_⟩
          rw [Int.mul_sub, ← Int.mul_assoc, ← hpow2]
          omega
        obtain ⟨c1, hc1⟩ := hl_r1
        obtain ⟨c2, hc2⟩ := hl_r2
        have hq1 : ((x.digit (n + 1) - x.digit 1) % ((l ^ (n + 1) : Nat) : Int)) / (l : Int) = c1 := by
          rw [hc1, Int.mul_ediv_cancel_left c1 (by omega)]
        have hq2 : ((x.digit (n + 2) - x.digit 1) % ((l ^ (n + 2) : Nat) : Int)) / (l : Int) = c2 := by
          rw [hc2, Int.mul_ediv_cancel_left c2 (by omega)]
        rw [hq1, hq2]
        obtain ⟨cx, hcx⟩ := x.compat (n + 1)
        change x.digit (n + 2) - x.digit (n + 1) = ((l ^ (n + 1) : Nat) : Int) * cx at hcx
        refine ⟨cx + (x.digit (n + 1) - x.digit 1) / ((l ^ (n + 1) : Nat) : Int) -
            (l : Int) * ((x.digit (n + 2) - x.digit 1) / ((l ^ (n + 2) : Nat) : Int)), ?_⟩
        have hmul_l : (l : Int) * (c2 - c1) =
            (l : Int) * (((l ^ n : Nat) : Int) *
              (cx + (x.digit (n + 1) - x.digit 1) / ((l ^ (n + 1) : Nat) : Int) -
                (l : Int) * ((x.digit (n + 2) - x.digit 1) / ((l ^ (n + 2) : Nat) : Int)))) := by
          have hpow2' : ((l ^ (n + 1) : Nat) : Int) * (l : Int) = ((l ^ (n + 2) : Nat) : Int) := by
            rw [Int.mul_comm, ← hpow2]
          rw [Int.mul_sub, ← hc1, ← hc2, ← Int.mul_assoc, ← hpow1, Int.mul_sub, Int.mul_add,
              ← Int.mul_assoc, hpow2']
          omega
        have hsub0 : (l : Int) * ((c2 - c1) - ((l ^ n : Nat) : Int) *
            (cx + (x.digit (n + 1) - x.digit 1) / ((l ^ (n + 1) : Nat) : Int) -
              (l : Int) * ((x.digit (n + 2) - x.digit 1) / ((l ^ (n + 2) : Nat) : Int)))) = 0 := by
          rw [Int.mul_sub, hmul_l, Int.sub_self]
        rcases Int.mul_eq_zero.mp hsub0 with h0 | h0
        · omega
        · omega
    }
    refine ⟨q, ?_⟩
    apply padicInt_ext
    intro n
    cases n with
    | zero =>
      rw [padicInt_digit_zero, padicInt_digit_zero]
    | succ k =>
      change x.digit (k + 1) =
        (x.digit 1 % ((l ^ (k + 1) : Nat) : Int) +
          (l : Int) * (((x.digit (k + 1) - x.digit 1) % ((l ^ (k + 1) : Nat) : Int)) / (l : Int))) %
        ((l ^ (k + 1) : Nat) : Int)
      have hpow : ((l ^ (k + 1) : Nat) : Int) = (l : Int) * ((l ^ k : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm]; omega
      have hl_r : (l : Int) ∣ ((x.digit (k + 1) - x.digit 1) % ((l ^ (k + 1) : Nat) : Int)) := by
        obtain ⟨k1, hk1⟩ := padicInt_compat_l_dvd x k
        have hdiv := Int.mul_ediv_add_emod (x.digit (k + 1) - x.digit 1) ((l ^ (k + 1) : Nat) : Int)
        refine ⟨k1 - ((l ^ k : Nat) : Int) * ((x.digit (k + 1) - x.digit 1) / ((l ^ (k + 1) : Nat) : Int)), ?_⟩
        rw [Int.mul_sub, ← Int.mul_assoc, ← hpow]
        omega
      obtain ⟨c, hc⟩ := hl_r
      rw [hc, Int.mul_ediv_cancel_left c (by omega), ← hc]
      have hdiv_x := Int.mul_ediv_add_emod (x.digit (k + 1) - x.digit 1) ((l ^ (k + 1) : Nat) : Int)
      have hdiv_a := Int.mul_ediv_add_emod (x.digit 1) ((l ^ (k + 1) : Nat) : Int)
      have hsum : x.digit 1 % ((l ^ (k + 1) : Nat) : Int) +
          (x.digit (k + 1) - x.digit 1) % ((l ^ (k + 1) : Nat) : Int) =
          x.digit (k + 1) + ((l ^ (k + 1) : Nat) : Int) *
            (-(x.digit 1 / ((l ^ (k + 1) : Nat) : Int)) -
              (x.digit (k + 1) - x.digit 1) / ((l ^ (k + 1) : Nat) : Int)) := by
        rw [Int.mul_sub, Int.mul_neg]
        omega
      rw [hsum, Int.add_mul_emod_self_left]
      obtain ⟨hx0, hxlt⟩ := x.bound (k + 1)
      exact (Int.emod_eq_of_lt hx0 hxlt).symm
  · intro a
    constructor
    · rintro ⟨q, hq⟩
      have h1 : a % ((l ^ 1 : Nat) : Int) = (l : Int) * q.digit 0 :=
        congrArg (fun z : PadicInt l => z.digit 1) hq
      rw [padicInt_digit_zero q, Int.mul_zero, Nat.pow_one] at h1
      have hdiv := Int.mul_ediv_add_emod a (l : Int)
      exact ⟨a / (l : Int), by omega⟩
    · rintro ⟨k, rfl⟩
      refine ⟨PadicInt.ofInt l hl1 k, ?_⟩
      apply padicInt_ext
      intro n
      cases n with
      | zero =>
        rw [padicInt_digit_zero, padicInt_digit_zero]
      | succ m =>
        change ((l : Int) * k) % ((l ^ (m + 1) : Nat) : Int) =
          (l : Int) * (k % ((l ^ m : Nat) : Int))
        have hpow : ((l ^ (m + 1) : Nat) : Int) = (l : Int) * ((l ^ m : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm]; omega
        rw [hpow]
        have hp : 0 < l ^ m := Nat.pow_pos (by omega)
        have hdiv := Int.mul_ediv_add_emod k ((l ^ m : Nat) : Int)
        have hrem0 : 0 ≤ k % ((l ^ m : Nat) : Int) := Int.emod_nonneg k (by omega)
        have hremlt : k % ((l ^ m : Nat) : Int) < ((l ^ m : Nat) : Int) :=
          Int.emod_lt_of_pos k (by omega)
        have heq : (l : Int) * k = (l : Int) * (k % ((l ^ m : Nat) : Int)) +
            ((l : Int) * ((l ^ m : Nat) : Int)) * (k / ((l ^ m : Nat) : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_add, Int.add_comm, hdiv]
        rw [heq, Int.add_mul_emod_self_left]
        apply Int.emod_eq_of_lt
        · exact Int.mul_nonneg (by omega) hrem0
        · have hle : k % ((l ^ m : Nat) : Int) + 1 ≤ ((l ^ m : Nat) : Int) := by omega
          have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (l : Int))
          rw [Int.mul_add, Int.mul_one] at hmul
          omega

end OMA.S_mo_377305

theorem OMA.solution : type_of% @OMA.S_mo_377305.main :=
  ⟨OMA.S_mo_377305.universal_tate_injectivity,
   OMA.S_mo_377305.elliptic_power_tate_injective,
   OMA.S_mo_377305.padicInt_properties⟩
