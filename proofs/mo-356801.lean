import OMAStatements.S_mo_356801

open OMA.S_mo_356801

namespace OMA.P_mo_356801

/-! ### Helper Lemmas on Derived Connectives and `snocEnv` -/

private theorem eval_foNot {L : RelLang} (M : FOStruct L) {n : Nat}
    (φ : FOFormula L n) (env : Fin n → M.Carrier) :
    eval M (foNot φ) env ↔ ¬ eval M φ env :=
  Iff.rfl

private theorem eval_foOr {L : RelLang} (M : FOStruct L) {n : Nat}
    (φ ψ : FOFormula L n) (env : Fin n → M.Carrier) :
    eval M (foOr φ ψ) env ↔ (eval M φ env ∨ eval M ψ env) := by
  constructor
  · intro h
    cases Classical.em (eval M φ env) with
    | inl hp => exact Or.inl hp
    | inr hnp => exact Or.inr (h hnp)
  · intro h hnp
    cases h with
    | inl hp => exact False.elim (hnp hp)
    | inr hq => exact hq

private theorem eval_foAnd {L : RelLang} (M : FOStruct L) {n : Nat}
    (φ ψ : FOFormula L n) (env : Fin n → M.Carrier) :
    eval M (foAnd φ ψ) env ↔ (eval M φ env ∧ eval M ψ env) := by
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction (fun hnp => h (fun hp => False.elim (hnp hp)))
    · exact Classical.byContradiction (fun hnq => h (fun _ => hnq))
  · intro ⟨hp, hq⟩ h
    exact h hp hq

private theorem eval_foEx {L : RelLang} (M : FOStruct L) {n : Nat}
    (φ : FOFormula L (n + 1)) (env : Fin n → M.Carrier) :
    eval M (foEx φ) env ↔ ∃ a : M.Carrier, eval M φ (snocEnv env a) := by
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun a ha => hne ⟨a, ha⟩))
  · intro ⟨a, ha⟩ hall
    exact hall a ha

private theorem snocEnv_castSucc {α : Type} {n : Nat} (env : Fin n → α) (a : α)
    (i : Fin n) :
    snocEnv env a i.castSucc = env i := by
  simp [snocEnv, i.isLt]

private theorem snocEnv_last {α : Type} {n : Nat} (env : Fin n → α) (a : α) :
    snocEnv env a (Fin.last n) = a := by
  simp [snocEnv]

/-! ### Semantic Accessors for `coloredDLOLang X` -/

private def ltOf {X : Type} (M : FOStruct (coloredDLOLang X)) (u v : M.Carrier) : Prop :=
  M.interp none (fun k => if k.val = 0 then u else v)

private def colOf {X : Type} (M : FOStruct (coloredDLOLang X)) (x : X) (u : M.Carrier) : Prop :=
  M.interp (some x) (fun _ => u)

private theorem eval_ltForm {X : Type} (M : FOStruct (coloredDLOLang X)) {n : Nat}
    (i j : Fin n) (env : Fin n → M.Carrier) :
    eval M (ltForm i j) env ↔ ltOf M (env i) (env j) := by
  have hfun : (fun k : Fin 2 => env (if k.val = 0 then i else j)) =
      (fun k : Fin 2 => if k.val = 0 then env i else env j) := by
    funext k
    cases k with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ v' => rfl
  exact Iff.of_eq (congrArg (M.interp none) hfun)

private theorem eval_colorForm {X : Type} (M : FOStruct (coloredDLOLang X)) {n : Nat}
    (x : X) (i : Fin n) (env : Fin n → M.Carrier) :
    eval M (colorForm x i) env ↔ colOf M x (env i) :=
  Iff.rfl

private theorem eval_coverDisjAux {X : Type} (M : FOStruct (coloredDLOLang X)) :
    ∀ (k : Nat) (f : Fin k → X) (env : Fin 1 → M.Carrier),
      eval M (coverDisjAux k f) env ↔ ∃ i : Fin k, colOf M (f i) (env ⟨0, Nat.zero_lt_one⟩)
  | 0, _, _ => by
      constructor
      · intro h; exact False.elim h
      · intro ⟨i, _⟩; exact Fin.elim0 i
  | k + 1, f, env => by
      simp only [coverDisjAux, eval_foOr, eval_colorForm, eval_coverDisjAux M k]
      constructor
      · intro h
        cases h with
        | inl h0 => exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
        | inr h1 => rcases h1 with ⟨i, hi⟩; exact ⟨i.succ, hi⟩
      · intro ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hi
        | succ j => exact Or.inr ⟨j, hi⟩

/-! ### Part 1A: Explicit Dyadic-Rational Model of `coloredDLOTheory m X` -/

private abbrev Dyadic : Type :=
  { p : Int × Nat // p.2 = 0 ∨ p.1 % 2 ≠ 0 }

private theorem int_two_pow_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (0 : Int) < (2 : Int) ^ k * 2
    omega

private theorem int_two_pow_add (a b : Nat) :
    (2 : Int) ^ (a + b) = (2 : Int) ^ a * (2 : Int) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      (2 : Int) ^ (a + (b + 1)) = (2 : Int) ^ (a + b) * 2 := rfl
      _ = ((2 : Int) ^ a * (2 : Int) ^ b) * 2 := by rw [ih]
      _ = (2 : Int) ^ a * ((2 : Int) ^ b * 2) := Int.mul_assoc _ _ _
      _ = (2 : Int) ^ a * (2 : Int) ^ (b + 1) := rfl

private theorem int_mul_two_pow_cancel {x y : Int} {k : Nat}
    (h : x * (2 : Int) ^ k = y * (2 : Int) ^ k) : x = y := by
  have hpos := int_two_pow_pos k
  have hne : (2 : Int) ^ k ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_right hne h

private theorem int_mul_lt_mul_pos {x y c : Int} (hxy : x < y) (hc : 0 < c) :
    x * c < y * c :=
  Int.mul_lt_mul_of_pos_right hxy hc

private theorem int_lt_of_mul_lt_mul_pos {x y c : Int} (h : x * c < y * c) (hc : 0 < c) :
    x < y := by
  cases Int.lt_trichotomy x y with
  | inl hlt => exact hlt
  | inr hge =>
    cases hge with
    | inl heq =>
      subst heq
      exact False.elim (Int.lt_irrefl _ h)
    | inr hgt =>
      have h1 := int_mul_lt_mul_pos hgt hc
      exact False.elim (Int.lt_asymm h h1)

private def dyadicLt (a b : Dyadic) : Prop :=
  a.1.1 * (2 : Int) ^ b.1.2 < b.1.1 * (2 : Int) ^ a.1.2

private theorem dyadicLt_irrefl (a : Dyadic) : ¬ dyadicLt a a :=
  Int.lt_irrefl _

private theorem dyadicLt_trans {a b c : Dyadic} (hab : dyadicLt a b) (hbc : dyadicLt b c) :
    dyadicLt a c := by
  unfold dyadicLt at hab hbc ⊢
  have h1 : a.1.1 * (2 : Int) ^ b.1.2 * (2 : Int) ^ c.1.2 <
      b.1.1 * (2 : Int) ^ a.1.2 * (2 : Int) ^ c.1.2 :=
    int_mul_lt_mul_pos hab (int_two_pow_pos c.1.2)
  have h2 : b.1.1 * (2 : Int) ^ c.1.2 * (2 : Int) ^ a.1.2 <
      c.1.1 * (2 : Int) ^ b.1.2 * (2 : Int) ^ a.1.2 :=
    int_mul_lt_mul_pos hbc (int_two_pow_pos a.1.2)
  have hmid : b.1.1 * (2 : Int) ^ a.1.2 * (2 : Int) ^ c.1.2 =
      b.1.1 * (2 : Int) ^ c.1.2 * (2 : Int) ^ a.1.2 := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a.1.2), ← Int.mul_assoc]
  have h3 : a.1.1 * (2 : Int) ^ c.1.2 * (2 : Int) ^ b.1.2 <
      c.1.1 * (2 : Int) ^ a.1.2 * (2 : Int) ^ b.1.2 := by
    have hL : a.1.1 * (2 : Int) ^ b.1.2 * (2 : Int) ^ c.1.2 =
        a.1.1 * (2 : Int) ^ c.1.2 * (2 : Int) ^ b.1.2 := by
      rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.1.2), ← Int.mul_assoc]
    have hR : c.1.1 * (2 : Int) ^ b.1.2 * (2 : Int) ^ a.1.2 =
        c.1.1 * (2 : Int) ^ a.1.2 * (2 : Int) ^ b.1.2 := by
      rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.1.2), ← Int.mul_assoc]
    rw [← hL, ← hR]
    exact Int.lt_trans h1 (hmid ▸ h2)
  exact int_lt_of_mul_lt_mul_pos h3 (int_two_pow_pos b.1.2)

private theorem dyadic_eq_of_cross {a b : Dyadic}
    (h : a.1.1 * (2 : Int) ^ b.1.2 = b.1.1 * (2 : Int) ^ a.1.2) : a = b := by
  have haux : ∀ (x y : Dyadic),
      x.1.1 * (2 : Int) ^ y.1.2 = y.1.1 * (2 : Int) ^ x.1.2 →
      x.1.2 < y.1.2 → False := by
    intro x y hxy hlt
    let d : Nat := y.1.2 - x.1.2 - 1
    have hk : y.1.2 = x.1.2 + (d + 1) := by omega
    have hpow : (2 : Int) ^ y.1.2 = ((2 : Int) ^ d * 2) * (2 : Int) ^ x.1.2 := by
      rw [hk, int_two_pow_add, Int.mul_comm]
      rfl
    have hmul : (x.1.1 * ((2 : Int) ^ d * 2)) * (2 : Int) ^ x.1.2 =
        y.1.1 * (2 : Int) ^ x.1.2 := by
      rw [Int.mul_assoc, ← hpow, hxy]
    have hyeq : y.1.1 = x.1.1 * ((2 : Int) ^ d * 2) :=
      (int_mul_two_pow_cancel hmul).symm
    have heven : y.1.1 % 2 = 0 := by
      rw [hyeq, ← Int.mul_assoc]
      omega
    cases y.2 with
    | inl hy0 => omega
    | inr hyodd => exact hyodd heven
  cases Nat.lt_trichotomy a.1.2 b.1.2 with
  | inl hlt => exact False.elim (haux a b h hlt)
  | inr hge =>
    cases hge with
    | inl heq =>
      have hp : a.1.1 = b.1.1 := int_mul_two_pow_cancel (heq ▸ h)
      apply Subtype.ext
      exact Prod.ext hp heq
    | inr hgt => exact False.elim (haux b a h.symm hgt)

private theorem dyadicLt_trich (a b : Dyadic) : dyadicLt a b ∨ a = b ∨ dyadicLt b a := by
  cases Int.lt_trichotomy (a.1.1 * (2 : Int) ^ b.1.2) (b.1.1 * (2 : Int) ^ a.1.2) with
  | inl h => exact Or.inl h
  | inr h =>
    cases h with
    | inl heq => exact Or.inr (Or.inl (dyadic_eq_of_cross heq))
    | inr hgt => exact Or.inr (Or.inr hgt)

private def dyadicStruct {m : Nat} {X : Type} (hm : 1 ≤ m) (e : Fin m ≃ X) :
    FOStruct (coloredDLOLang X) where
  Carrier := Dyadic
  nonempty := ⟨⟨(0, 0), Or.inl rfl⟩⟩
  interp r v :=
    match r with
    | none => dyadicLt (v ⟨0, Nat.zero_lt_two⟩) (v ⟨1, Nat.one_lt_two⟩)
    | some x => e ⟨(v ⟨0, Nat.zero_lt_one⟩).1.2 % m, Nat.mod_lt _ hm⟩ = x

private theorem int_two_pow_even {d : Nat} (hd : 1 ≤ d) : ((2 : Int) ^ d) % 2 = 0 := by
  have h : d = (d - 1) + 1 := by omega
  rw [h]
  change ((2 : Int) ^ (d - 1) * 2) % 2 = 0
  omega

private theorem int_two_pow_ge_four {d : Nat} (hd : 2 ≤ d) : (4 : Int) ≤ (2 : Int) ^ d := by
  have h : d = (d - 2) + 2 := by omega
  rw [h, int_two_pow_add]
  have hpos := int_two_pow_pos (d - 2)
  change (4 : Int) ≤ (2 : Int) ^ (d - 2) * 4
  omega

private theorem dyadicStruct_models {m : Nat} {X : Type} (hm : 1 ≤ m) (e : Fin m ≃ X) :
    Models (dyadicStruct hm e) (coloredDLOTheory m X) := by
  intro σ hσ
  rcases hσ with rfl | rfl | rfl | ⟨x, y, hxy, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e', rfl⟩
  · -- Irreflexivity
    intro u
    change ¬ dyadicLt u u
    exact dyadicLt_irrefl u
  · -- Transitivity
    intro u v w huv hvw
    exact dyadicLt_trans huv hvw
  · -- Trichotomy
    intro u v
    rw [eval_foOr, eval_foOr, eval_ltForm, eval_ltForm]
    exact dyadicLt_trich u v
  · -- Disjointness
    intro u
    rw [eval_foNot, eval_foAnd, eval_colorForm, eval_colorForm]
    intro ⟨hx, hy⟩
    exact hxy (hx.symm.trans hy)
  · -- No left endpoint in color x
    intro u
    rw [eval_foEx]
    let c : Nat := (e.symm x).val
    let K : Nat := (u.1.2 + 1) * m + c
    have hKgt : u.1.2 + 1 ≤ K := by
      have h1 : u.1.2 + 1 ≤ (u.1.2 + 1) * m := Nat.le_mul_of_pos_right _ hm
      omega
    have hd1 : 1 ≤ K - u.1.2 := by omega
    have heven : (u.1.1 * (2 : Int) ^ (K - u.1.2)) % 2 = 0 := by
      have h2 := int_two_pow_even hd1
      rw [Int.mul_emod, h2]
      simp
    have hodd : (u.1.1 * (2 : Int) ^ (K - u.1.2) - 1) % 2 ≠ 0 := by omega
    let v : (dyadicStruct hm e).Carrier := ⟨(u.1.1 * (2 : Int) ^ (K - u.1.2) - 1, K), Or.inr hodd⟩
    refine ⟨v, ?_⟩
    rw [eval_foAnd, eval_ltForm, eval_colorForm]
    simp only [snocEnv]
    constructor
    · change (u.1.1 * (2 : Int) ^ (K - u.1.2) - 1) * (2 : Int) ^ u.1.2 < u.1.1 * (2 : Int) ^ K
      have hKeq : K = (K - u.1.2) + u.1.2 := by omega
      have hpow : (2 : Int) ^ K = (2 : Int) ^ (K - u.1.2) * (2 : Int) ^ u.1.2 := by
        rw [← int_two_pow_add, ← hKeq]
      rw [hpow, Int.sub_mul, Int.one_mul, Int.mul_assoc]
      have hpos := int_two_pow_pos u.1.2
      omega
    · change e ⟨K % m, Nat.mod_lt _ hm⟩ = x
      have hmod : K % m = c := by
        have hc : c < m := (e.symm x).isLt
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
      have hfin : (⟨K % m, Nat.mod_lt _ hm⟩ : Fin m) = e.symm x := Fin.ext hmod
      rw [hfin, Equiv.apply_symm_apply]
  · -- No right endpoint in color x
    intro u
    rw [eval_foEx]
    let c : Nat := (e.symm x).val
    let K : Nat := (u.1.2 + 1) * m + c
    have hKgt : u.1.2 + 1 ≤ K := by
      have h1 : u.1.2 + 1 ≤ (u.1.2 + 1) * m := Nat.le_mul_of_pos_right _ hm
      omega
    have hd1 : 1 ≤ K - u.1.2 := by omega
    have heven : (u.1.1 * (2 : Int) ^ (K - u.1.2)) % 2 = 0 := by
      have h2 := int_two_pow_even hd1
      rw [Int.mul_emod, h2]
      simp
    have hodd : (u.1.1 * (2 : Int) ^ (K - u.1.2) + 1) % 2 ≠ 0 := by omega
    let v : (dyadicStruct hm e).Carrier := ⟨(u.1.1 * (2 : Int) ^ (K - u.1.2) + 1, K), Or.inr hodd⟩
    refine ⟨v, ?_⟩
    rw [eval_foAnd, eval_ltForm, eval_colorForm]
    simp only [snocEnv]
    constructor
    · change u.1.1 * (2 : Int) ^ K < (u.1.1 * (2 : Int) ^ (K - u.1.2) + 1) * (2 : Int) ^ u.1.2
      have hKeq : K = (K - u.1.2) + u.1.2 := by omega
      have hpow : (2 : Int) ^ K = (2 : Int) ^ (K - u.1.2) * (2 : Int) ^ u.1.2 := by
        rw [← int_two_pow_add, ← hKeq]
      rw [hpow, Int.add_mul, Int.one_mul, Int.mul_assoc]
      have hpos := int_two_pow_pos u.1.2
      omega
    · change e ⟨K % m, Nat.mod_lt _ hm⟩ = x
      have hmod : K % m = c := by
        have hc : c < m := (e.symm x).isLt
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
      have hfin : (⟨K % m, Nat.mod_lt _ hm⟩ : Fin m) = e.symm x := Fin.ext hmod
      rw [hfin, Equiv.apply_symm_apply]
  · -- Density in color x
    intro u w huw
    rw [eval_foEx]
    have hlt : u.1.1 * (2 : Int) ^ w.1.2 < w.1.1 * (2 : Int) ^ u.1.2 := huw
    let c : Nat := (e.symm x).val
    let K : Nat := (u.1.2 + w.1.2 + 2) * m + c
    have hKge : u.1.2 + w.1.2 + 2 ≤ K := by
      have h1 : u.1.2 + w.1.2 + 2 ≤ (u.1.2 + w.1.2 + 2) * m := Nat.le_mul_of_pos_right _ hm
      omega
    have hd1 : 1 ≤ K - u.1.2 := by omega
    have heven : (u.1.1 * (2 : Int) ^ (K - u.1.2)) % 2 = 0 := by
      have h2 := int_two_pow_even hd1
      rw [Int.mul_emod, h2]
      simp
    have hodd : (u.1.1 * (2 : Int) ^ (K - u.1.2) + 1) % 2 ≠ 0 := by omega
    let v : (dyadicStruct hm e).Carrier := ⟨(u.1.1 * (2 : Int) ^ (K - u.1.2) + 1, K), Or.inr hodd⟩
    refine ⟨v, ?_⟩
    rw [eval_foAnd, eval_foAnd, eval_ltForm, eval_ltForm, eval_colorForm]
    simp only [snocEnv]
    refine ⟨?_, ?_, ?_⟩
    · change u.1.1 * (2 : Int) ^ K < (u.1.1 * (2 : Int) ^ (K - u.1.2) + 1) * (2 : Int) ^ u.1.2
      have hKeq : K = (K - u.1.2) + u.1.2 := by omega
      have hpow : (2 : Int) ^ K = (2 : Int) ^ (K - u.1.2) * (2 : Int) ^ u.1.2 := by
        rw [← int_two_pow_add, ← hKeq]
      rw [hpow, Int.add_mul, Int.one_mul, Int.mul_assoc]
      have hpos := int_two_pow_pos u.1.2
      omega
    · change (u.1.1 * (2 : Int) ^ (K - u.1.2) + 1) * (2 : Int) ^ w.1.2 < w.1.1 * (2 : Int) ^ K
      let d : Nat := K - u.1.2 - w.1.2
      have hd2 : 2 ≤ d := by omega
      have hK1 : K - u.1.2 = w.1.2 + d := by omega
      have hK2 : K = (u.1.2 + w.1.2) + d := by omega
      have hdiff : (w.1.1 * (2 : Int) ^ u.1.2 - u.1.1 * (2 : Int) ^ w.1.2) ≥ 1 := by omega
      have h2d : (4 : Int) ≤ (2 : Int) ^ d := int_two_pow_ge_four hd2
      have hgap : (4 : Int) ≤
          (w.1.1 * (2 : Int) ^ u.1.2 - u.1.1 * (2 : Int) ^ w.1.2) * (2 : Int) ^ d := by
        have hmul := int_mul_lt_mul_pos (show (0 : Int) < w.1.1 * (2 : Int) ^ u.1.2 - u.1.1 * (2 : Int) ^ w.1.2 by omega) (int_two_pow_pos d)
        have hle : (1 : Int) * (2 : Int) ^ d ≤
            (w.1.1 * (2 : Int) ^ u.1.2 - u.1.1 * (2 : Int) ^ w.1.2) * (2 : Int) ^ d :=
          Int.mul_le_mul_of_nonneg_right hdiff (by omega)
        omega
      have hL2 : u.1.1 * (2 : Int) ^ (K - u.1.2) = u.1.1 * (2 : Int) ^ w.1.2 * (2 : Int) ^ d := by
        rw [hK1, int_two_pow_add, Int.mul_assoc]
      have hR : w.1.1 * (2 : Int) ^ K =
          (w.1.1 * (2 : Int) ^ u.1.2 * (2 : Int) ^ d) * (2 : Int) ^ w.1.2 := by
        rw [hK2, int_two_pow_add, int_two_pow_add]
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ w.1.2) ((2 : Int) ^ d)]
        rw [← Int.mul_assoc, ← Int.mul_assoc]
      rw [hL2, hR, Int.add_mul, Int.one_mul]
      have hsub : u.1.1 * (2 : Int) ^ w.1.2 * (2 : Int) ^ d + 1 <
          w.1.1 * (2 : Int) ^ u.1.2 * (2 : Int) ^ d := by
        rw [Int.sub_mul] at hgap
        omega
      have hfin := int_mul_lt_mul_pos hsub (int_two_pow_pos w.1.2)
      rw [Int.add_mul, Int.one_mul] at hfin
      exact hfin
    · change e ⟨K % m, Nat.mod_lt _ hm⟩ = x
      have hmod : K % m = c := by
        have hc : c < m := (e.symm x).isLt
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
      have hfin : (⟨K % m, Nat.mod_lt _ hm⟩ : Fin m) = e.symm x := Fin.ext hmod
      rw [hfin, Equiv.apply_symm_apply]
  · -- Covering for every e' : Fin m ≃ X
    intro u
    rw [eval_coverDisjAux]
    let x : X := e ⟨u.1.2 % m, Nat.mod_lt _ hm⟩
    refine ⟨e'.symm x, ?_⟩
    change e ⟨u.1.2 % m, Nat.mod_lt _ hm⟩ = e' (e'.symm x)
    rw [Equiv.apply_symm_apply]

/-! ### Part 1B: Completeness of `coloredDLOTheory m X` via Back-and-Forth -/

private theorem dlo_irrefl {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (u : M.Carrier) : ¬ ltOf M u u := by
  have h := hM _ (Or.inl rfl)
  have h1 := h u
  rw [eval_foNot, eval_ltForm] at h1
  simpa [snocEnv] using h1

private theorem dlo_trans {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) {u v w : M.Carrier}
    (huv : ltOf M u v) (hvw : ltOf M v w) : ltOf M u w := by
  have h := hM _ (Or.inr (Or.inl rfl))
  have h1 := h u v w
  simp only [eval, eval_ltForm, snocEnv] at h1
  exact h1 huv hvw

private theorem dlo_trich {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (u v : M.Carrier) :
    ltOf M u v ∨ u = v ∨ ltOf M v u := by
  have h := hM _ (Or.inr (Or.inr (Or.inl rfl)))
  have h1 := h u v
  simp only [eval, eval_foOr, eval_ltForm, snocEnv] at h1
  exact h1

private theorem dlo_disj {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) {x y : X} (hxy : x ≠ y) {u : M.Carrier}
    (hx : colOf M x u) (hy : colOf M y u) : False := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, hxy, rfl⟩))))
  have h1 := h u
  rw [eval_foNot, eval_foAnd, eval_colorForm, eval_colorForm] at h1
  exact h1 ⟨hx, hy⟩

private theorem dlo_no_left {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (x : X) (u : M.Carrier) :
    ∃ v : M.Carrier, ltOf M v u ∧ colOf M x v := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))))
  have h1 := h u
  rw [eval_foEx] at h1
  rcases h1 with ⟨v, hv⟩
  rw [eval_foAnd, eval_ltForm, eval_colorForm] at hv
  simp only [snocEnv] at hv
  exact ⟨v, hv⟩

private theorem dlo_no_right {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (x : X) (u : M.Carrier) :
    ∃ v : M.Carrier, ltOf M u v ∧ colOf M x v := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))))
  have h1 := h u
  rw [eval_foEx] at h1
  rcases h1 with ⟨v, hv⟩
  rw [eval_foAnd, eval_ltForm, eval_colorForm] at hv
  simp only [snocEnv] at hv
  exact ⟨v, hv⟩

private theorem dlo_dense {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (x : X) {u w : M.Carrier} (huw : ltOf M u w) :
    ∃ v : M.Carrier, ltOf M u v ∧ ltOf M v w ∧ colOf M x v := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))))))
  have h1 := h u w
  simp only [eval, eval_ltForm, snocEnv] at h1
  have h2 := h1 huw
  rw [eval_foEx] at h2
  rcases h2 with ⟨v, hv⟩
  rw [eval_foAnd, eval_foAnd, eval_ltForm, eval_ltForm, eval_colorForm] at hv
  simp only [snocEnv] at hv
  exact ⟨v, hv⟩

private theorem dlo_cover {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (e : Fin m ≃ X) (u : M.Carrier) :
    ∃ x : X, colOf M x u := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))))))
  have h1 := h u
  rw [eval_coverDisjAux] at h1
  rcases h1 with ⟨i, hi⟩
  exact ⟨e i, hi⟩

private theorem dlo_asymm {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) {u v : M.Carrier}
    (huv : ltOf M u v) (hvu : ltOf M v u) : False :=
  dlo_irrefl hM u (dlo_trans hM huv hvu)

private theorem fin_exists_max {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) :
    ∀ {k : Nat} (f : Fin k → M.Carrier) (P : Fin k → Prop),
      (∃ i : Fin k, P i) →
      ∃ i₀ : Fin k, P i₀ ∧ ∀ j : Fin k, P j → f j = f i₀ ∨ ltOf M (f j) (f i₀)
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | k + 1, f, P, ⟨i, hi⟩ => by
      cases Classical.em (∃ j : Fin k, P j.castSucc) with
      | inr hnone =>
        have hlast : P (Fin.last k) := by
          cases i using Fin.lastCases with
          | last => exact hi
          | cast j => exact False.elim (hnone ⟨j, hi⟩)
        refine ⟨Fin.last k, hlast, fun j hj => ?_⟩
        cases j using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast j' => exact False.elim (hnone ⟨j', hj⟩)
      | inl hsome =>
        rcases fin_exists_max hM (fun j : Fin k => f j.castSucc) (fun j : Fin k => P j.castSucc) hsome
          with ⟨i₀, hi₀, hmax⟩
        cases Classical.em (P (Fin.last k)) with
        | inr hnotlast =>
          refine ⟨i₀.castSucc, hi₀, fun j hj => ?_⟩
          cases j using Fin.lastCases with
          | last => exact False.elim (hnotlast hj)
          | cast j' => exact hmax j' hj
        | inl hlast =>
          cases dlo_trich hM (f i₀.castSucc) (f (Fin.last k)) with
          | inl hlt =>
            refine ⟨Fin.last k, hlast, fun j hj => ?_⟩
            cases j using Fin.lastCases with
            | last => exact Or.inl rfl
            | cast j' =>
              cases hmax j' hj with
              | inl heq => exact Or.inr (heq ▸ hlt)
              | inr hlt' => exact Or.inr (dlo_trans hM hlt' hlt)
          | inr hge =>
            refine ⟨i₀.castSucc, hi₀, fun j hj => ?_⟩
            cases j using Fin.lastCases with
            | last =>
              cases hge with
              | inl heq => exact Or.inl heq.symm
              | inr hgt => exact Or.inr hgt
            | cast j' => exact hmax j' hj

private theorem fin_exists_min {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) :
    ∀ {k : Nat} (f : Fin k → M.Carrier) (P : Fin k → Prop),
      (∃ i : Fin k, P i) →
      ∃ i₀ : Fin k, P i₀ ∧ ∀ j : Fin k, P j → f i₀ = f j ∨ ltOf M (f i₀) (f j)
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | k + 1, f, P, ⟨i, hi⟩ => by
      cases Classical.em (∃ j : Fin k, P j.castSucc) with
      | inr hnone =>
        have hlast : P (Fin.last k) := by
          cases i using Fin.lastCases with
          | last => exact hi
          | cast j => exact False.elim (hnone ⟨j, hi⟩)
        refine ⟨Fin.last k, hlast, fun j hj => ?_⟩
        cases j using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast j' => exact False.elim (hnone ⟨j', hj⟩)
      | inl hsome =>
        rcases fin_exists_min hM (fun j : Fin k => f j.castSucc) (fun j : Fin k => P j.castSucc) hsome
          with ⟨i₀, hi₀, hmin⟩
        cases Classical.em (P (Fin.last k)) with
        | inr hnotlast =>
          refine ⟨i₀.castSucc, hi₀, fun j hj => ?_⟩
          cases j using Fin.lastCases with
          | last => exact False.elim (hnotlast hj)
          | cast j' => exact hmin j' hj
        | inl hlast =>
          cases dlo_trich hM (f (Fin.last k)) (f i₀.castSucc) with
          | inl hlt =>
            refine ⟨Fin.last k, hlast, fun j hj => ?_⟩
            cases j using Fin.lastCases with
            | last => exact Or.inl rfl
            | cast j' =>
              cases hmin j' hj with
              | inl heq => exact Or.inr (heq ▸ hlt)
              | inr hlt' => exact Or.inr (dlo_trans hM hlt hlt')
          | inr hge =>
            refine ⟨i₀.castSucc, hi₀, fun j hj => ?_⟩
            cases j using Fin.lastCases with
            | last =>
              cases hge with
              | inl heq => exact Or.inl heq.symm
              | inr hgt => exact Or.inr hgt
            | cast j' => exact hmin j' hj

private def PartIso {X : Type} (M₁ M₂ : FOStruct (coloredDLOLang X)) {n : Nat}
    (env₁ : Fin n → M₁.Carrier) (env₂ : Fin n → M₂.Carrier) : Prop :=
  (∀ i j : Fin n, env₁ i = env₁ j ↔ env₂ i = env₂ j) ∧
  (∀ i j : Fin n, ltOf M₁ (env₁ i) (env₁ j) ↔ ltOf M₂ (env₂ i) (env₂ j)) ∧
  (∀ (x : X) (i : Fin n), colOf M₁ x (env₁ i) ↔ colOf M₂ x (env₂ i))

private theorem partIso_symm {X : Type} {M₁ M₂ : FOStruct (coloredDLOLang X)} {n : Nat}
    {env₁ : Fin n → M₁.Carrier} {env₂ : Fin n → M₂.Carrier}
    (h : PartIso M₁ M₂ env₁ env₂) : PartIso M₂ M₁ env₂ env₁ :=
  ⟨fun i j => (h.1 i j).symm, fun i j => (h.2.1 i j).symm, fun x i => (h.2.2 x i).symm⟩

private theorem partIso_extend_from_witness {m : Nat} {X : Type}
    {M₁ M₂ : FOStruct (coloredDLOLang X)}
    (hM₁ : Models M₁ (coloredDLOTheory m X))
    (hM₂ : Models M₂ (coloredDLOTheory m X))
    {n : Nat} {env₁ : Fin n → M₁.Carrier} {env₂ : Fin n → M₂.Carrier}
    (hpi : PartIso M₁ M₂ env₁ env₂)
    {a : M₁.Carrier} {b : M₂.Carrier} {x : X}
    (hax : colOf M₁ x a) (hbx : colOf M₂ x b)
    (heq : ∀ i : Fin n, env₁ i = a ↔ env₂ i = b)
    (hltL : ∀ i : Fin n, ltOf M₁ (env₁ i) a ↔ ltOf M₂ (env₂ i) b)
    (hltR : ∀ i : Fin n, ltOf M₁ a (env₁ i) ↔ ltOf M₂ b (env₂ i)) :
    PartIso M₁ M₂ (snocEnv env₁ a) (snocEnv env₂ b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp [snocEnv_last]
      | cast j' =>
        simp only [snocEnv_last, snocEnv_castSucc]
        constructor
        · intro h; exact ((heq j').mp h.symm).symm
        · intro h; exact ((heq j').mpr h.symm).symm
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [snocEnv_last, snocEnv_castSucc]
        exact heq i'
      | cast j' =>
        simp only [snocEnv_castSucc]
        exact hpi.1 i' j'
  · intro i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [snocEnv_last]
        exact ⟨fun h => False.elim (dlo_irrefl hM₁ a h), fun h => False.elim (dlo_irrefl hM₂ b h)⟩
      | cast j' =>
        simp only [snocEnv_last, snocEnv_castSucc]
        exact hltR j'
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [snocEnv_last, snocEnv_castSucc]
        exact hltL i'
      | cast j' =>
        simp only [snocEnv_castSucc]
        exact hpi.2.1 i' j'
  · intro y i
    cases i using Fin.lastCases with
    | last =>
      simp only [snocEnv_last]
      constructor
      · intro hay
        cases Classical.em (y = x) with
        | inl hyx => exact hyx ▸ hbx
        | inr hyx => exact False.elim (dlo_disj hM₁ hyx hay hax)
      · intro hby
        cases Classical.em (y = x) with
        | inl hyx => exact hyx ▸ hax
        | inr hyx => exact False.elim (dlo_disj hM₂ hyx hby hbx)
    | cast i' =>
      simp only [snocEnv_castSucc]
      exact hpi.2.2 y i'

private theorem partIso_forth {m : Nat} {X : Type}
    {M₁ M₂ : FOStruct (coloredDLOLang X)}
    (hM₁ : Models M₁ (coloredDLOTheory m X))
    (hM₂ : Models M₂ (coloredDLOTheory m X))
    (e : Fin m ≃ X)
    {n : Nat} {env₁ : Fin n → M₁.Carrier} {env₂ : Fin n → M₂.Carrier}
    (hpi : PartIso M₁ M₂ env₁ env₂) (a : M₁.Carrier) :
    ∃ b : M₂.Carrier, PartIso M₁ M₂ (snocEnv env₁ a) (snocEnv env₂ b) := by
  rcases dlo_cover hM₁ e a with ⟨x, hax⟩
  cases Classical.em (∃ i : Fin n, env₁ i = a) with
  | inl hex =>
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨env₂ i₀, partIso_extend_from_witness hM₁ hM₂ hpi hax ?_ ?_ ?_ ?_⟩
    · exact (hpi.2.2 x i₀).mp (hi₀.symm ▸ hax)
    · intro i; rw [← hi₀]; exact hpi.1 i i₀
    · intro i; rw [← hi₀]; exact hpi.2.1 i i₀
    · intro i; rw [← hi₀]; exact hpi.2.1 i₀ i
  | inr hne =>
    have hneq : ∀ i : Fin n, env₁ i ≠ a := fun i hi => hne ⟨i, hi⟩
    cases Classical.em (∃ i : Fin n, ltOf M₁ (env₁ i) a) with
    | inr hnoLo =>
      cases Classical.em (∃ i : Fin n, ltOf M₁ a (env₁ i)) with
      | inr hnoHi =>
        -- n = 0 (no elements below or above a, and none equal to a)
        rcases M₂.nonempty with ⟨u₂⟩
        rcases dlo_no_left hM₂ x u₂ with ⟨b, _, hbx⟩
        have hempty : ∀ i : Fin n, False := by
          intro i
          cases dlo_trich hM₁ (env₁ i) a with
          | inl h => exact hnoLo ⟨i, h⟩
          | inr h =>
            cases h with
            | inl h => exact hneq i h
            | inr h => exact hnoHi ⟨i, h⟩
        refine ⟨b, partIso_extend_from_witness hM₁ hM₂ hpi hax hbx ?_ ?_ ?_⟩
        · intro i; exact False.elim (hempty i)
        · intro i; exact False.elim (hempty i)
        · intro i; exact False.elim (hempty i)
      | inl hHi =>
        -- All env₁ i > a
        rcases fin_exists_min hM₁ env₁ (fun i => ltOf M₁ a (env₁ i)) hHi
          with ⟨iHi, hiHi, hmin⟩
        rcases dlo_no_left hM₂ x (env₂ iHi) with ⟨b, hblt, hbx⟩
        have hallHi : ∀ i : Fin n, ltOf M₁ a (env₁ i) := by
          intro i
          cases dlo_trich hM₁ (env₁ i) a with
          | inl h => exact False.elim (hnoLo ⟨i, h⟩)
          | inr h =>
            cases h with
            | inl h => exact False.elim (hneq i h)
            | inr h => exact h
        have hallB : ∀ i : Fin n, ltOf M₂ b (env₂ i) := by
          intro i
          cases hmin i (hallHi i) with
          | inl heq => exact ((hpi.1 iHi i).mp heq) ▸ hblt
          | inr hlt => exact dlo_trans hM₂ hblt ((hpi.2.1 iHi i).mp hlt)
        refine ⟨b, partIso_extend_from_witness hM₁ hM₂ hpi hax hbx ?_ ?_ ?_⟩
        · intro i
          exact ⟨fun h => False.elim (hneq i h),
            fun h => False.elim (dlo_irrefl hM₂ b (h ▸ hallB i))⟩
        · intro i
          exact ⟨fun h => False.elim (hnoLo ⟨i, h⟩),
            fun h => False.elim (dlo_asymm hM₂ h (hallB i))⟩
        · intro i
          exact ⟨fun _ => hallB i, fun _ => hallHi i⟩
    | inl hLo =>
      rcases fin_exists_max hM₁ env₁ (fun i => ltOf M₁ (env₁ i) a) hLo
        with ⟨iLo, hiLo, hmax⟩
      cases Classical.em (∃ i : Fin n, ltOf M₁ a (env₁ i)) with
      | inr hnoHi =>
        -- All env₁ i < a
        rcases dlo_no_right hM₂ x (env₂ iLo) with ⟨b, hltb, hbx⟩
        have hallLo : ∀ i : Fin n, ltOf M₁ (env₁ i) a := by
          intro i
          cases dlo_trich hM₁ (env₁ i) a with
          | inl h => exact h
          | inr h =>
            cases h with
            | inl h => exact False.elim (hneq i h)
            | inr h => exact False.elim (hnoHi ⟨i, h⟩)
        have hallB : ∀ i : Fin n, ltOf M₂ (env₂ i) b := by
          intro i
          cases hmax i (hallLo i) with
          | inl heq => exact ((hpi.1 i iLo).mp heq).symm ▸ hltb
          | inr hlt => exact dlo_trans hM₂ ((hpi.2.1 i iLo).mp hlt) hltb
        refine ⟨b, partIso_extend_from_witness hM₁ hM₂ hpi hax hbx ?_ ?_ ?_⟩
        · intro i
          exact ⟨fun h => False.elim (hneq i h),
            fun h => False.elim (dlo_irrefl hM₂ b (h ▸ hallB i))⟩
        · intro i
          exact ⟨fun _ => hallB i, fun _ => hallLo i⟩
        · intro i
          exact ⟨fun h => False.elim (hnoHi ⟨i, h⟩),
            fun h => False.elim (dlo_asymm hM₂ (hallB i) h)⟩
      | inl hHi =>
        -- Both sides nonempty: env₁ iLo < a < env₁ iHi
        rcases fin_exists_min hM₁ env₁ (fun i => ltOf M₁ a (env₁ i)) hHi
          with ⟨iHi, hiHi, hmin⟩
        have hLoHi1 : ltOf M₁ (env₁ iLo) (env₁ iHi) := dlo_trans hM₁ hiLo hiHi
        have hLoHi2 : ltOf M₂ (env₂ iLo) (env₂ iHi) := (hpi.2.1 iLo iHi).mp hLoHi1
        rcases dlo_dense hM₂ x hLoHi2 with ⟨b, hLob, hbHi, hbx⟩
        have hL_fwd : ∀ i : Fin n, ltOf M₁ (env₁ i) a → ltOf M₂ (env₂ i) b := by
          intro i hi
          cases hmax i hi with
          | inl heq => exact ((hpi.1 i iLo).mp heq).symm ▸ hLob
          | inr hlt => exact dlo_trans hM₂ ((hpi.2.1 i iLo).mp hlt) hLob
        have hR_fwd : ∀ i : Fin n, ltOf M₁ a (env₁ i) → ltOf M₂ b (env₂ i) := by
          intro i hi
          cases hmin i hi with
          | inl heq => exact ((hpi.1 iHi i).mp heq) ▸ hbHi
          | inr hlt => exact dlo_trans hM₂ hbHi ((hpi.2.1 iHi i).mp hlt)
        refine ⟨b, partIso_extend_from_witness hM₁ hM₂ hpi hax hbx ?_ ?_ ?_⟩
        · intro i
          constructor
          · intro h; exact False.elim (hneq i h)
          · intro hb
            cases dlo_trich hM₁ (env₁ i) a with
            | inl h => exact False.elim (dlo_irrefl hM₂ b (hb ▸ hL_fwd i h))
            | inr h =>
              cases h with
              | inl h => exact False.elim (hneq i h)
              | inr h => exact False.elim (dlo_irrefl hM₂ b (hb ▸ hR_fwd i h))
        · intro i
          constructor
          · exact hL_fwd i
          · intro hb
            cases dlo_trich hM₁ (env₁ i) a with
            | inl h => exact h
            | inr h =>
              cases h with
              | inl h => exact False.elim (hneq i h)
              | inr h => exact False.elim (dlo_asymm hM₂ hb (hR_fwd i h))
        · intro i
          constructor
          · exact hR_fwd i
          · intro hb
            cases dlo_trich hM₁ (env₁ i) a with
            | inl h => exact False.elim (dlo_asymm hM₂ (hL_fwd i h) hb)
            | inr h =>
              cases h with
              | inl h => exact False.elim (hneq i h)
              | inr h => exact h

private theorem eval_iff_of_partIso {m : Nat} {X : Type}
    {M₁ M₂ : FOStruct (coloredDLOLang X)}
    (hM₁ : Models M₁ (coloredDLOTheory m X))
    (hM₂ : Models M₂ (coloredDLOTheory m X))
    (e : Fin m ≃ X) :
    ∀ {n : Nat} (φ : FOFormula (coloredDLOLang X) n)
      {env₁ : Fin n → M₁.Carrier} {env₂ : Fin n → M₂.Carrier},
      PartIso M₁ M₂ env₁ env₂ →
      (eval M₁ φ env₁ ↔ eval M₂ φ env₂)
  | _, FOFormula.eq i j, _, _, hpi => hpi.1 i j
  | _, FOFormula.rel r args, env₁, env₂, hpi => by
      cases r with
      | none =>
        have h1 : (fun k : Fin 2 => env₁ (args k)) =
            (fun k : Fin 2 => if k.val = 0 then env₁ (args ⟨0, Nat.zero_lt_two⟩) else env₁ (args ⟨1, Nat.one_lt_two⟩)) := by
          funext k
          match k with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        have h2 : (fun k : Fin 2 => env₂ (args k)) =
            (fun k : Fin 2 => if k.val = 0 then env₂ (args ⟨0, Nat.zero_lt_two⟩) else env₂ (args ⟨1, Nat.one_lt_two⟩)) := by
          funext k
          match k with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        show M₁.interp none (fun k : Fin 2 => env₁ (args k)) ↔
            M₂.interp none (fun k : Fin 2 => env₂ (args k))
        rw [h1, h2]
        exact hpi.2.1 (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩)
      | some x =>
        have h1 : (fun k : Fin 1 => env₁ (args k)) = (fun _ : Fin 1 => env₁ (args ⟨0, Nat.zero_lt_one⟩)) := by
          funext k
          match k with
          | ⟨0, _⟩ => rfl
        have h2 : (fun k : Fin 1 => env₂ (args k)) = (fun _ : Fin 1 => env₂ (args ⟨0, Nat.zero_lt_one⟩)) := by
          funext k
          match k with
          | ⟨0, _⟩ => rfl
        show M₁.interp (some x) (fun k : Fin 1 => env₁ (args k)) ↔
            M₂.interp (some x) (fun k : Fin 1 => env₂ (args k))
        rw [h1, h2]
        exact hpi.2.2 x (args ⟨0, Nat.zero_lt_one⟩)
  | _, FOFormula.bot, _, _, _ => Iff.rfl
  | _, FOFormula.imp φ ψ, _, _, hpi => by
      have ih1 := eval_iff_of_partIso hM₁ hM₂ e φ hpi
      have ih2 := eval_iff_of_partIso hM₁ hM₂ e ψ hpi
      exact ⟨fun h h2 => ih2.mp (h (ih1.mpr h2)), fun h h1 => ih2.mpr (h (ih1.mp h1))⟩
  | _, FOFormula.all φ, env₁, env₂, hpi => by
      constructor
      · intro h1 b
        rcases partIso_forth hM₂ hM₁ e (partIso_symm hpi) b with ⟨a, hpi'⟩
        exact (eval_iff_of_partIso hM₁ hM₂ e φ (partIso_symm hpi')).mp (h1 a)
      · intro h2 a
        rcases partIso_forth hM₁ hM₂ e hpi a with ⟨b, hpi'⟩
        exact (eval_iff_of_partIso hM₁ hM₂ e φ hpi').mpr (h2 b)

private theorem coloredDLO_elem_equiv {m : Nat} {X : Type}
    {M₁ M₂ : FOStruct (coloredDLOLang X)}
    (hM₁ : Models M₁ (coloredDLOTheory m X))
    (hM₂ : Models M₂ (coloredDLOTheory m X))
    (e : Fin m ≃ X) (σ : FOSentence (coloredDLOLang X)) :
    ModelsSentence M₁ σ ↔ ModelsSentence M₂ σ := by
  have hpi : PartIso M₁ M₂ (Fin.elim0 : Fin 0 → M₁.Carrier) (Fin.elim0 : Fin 0 → M₂.Carrier) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  exact eval_iff_of_partIso hM₁ hM₂ e σ hpi

private theorem part1_coloredDLO_complete (m : Nat) (X : Type) (hm : 1 ≤ m)
    (he : Nonempty (Fin m ≃ X)) :
    IsConsistent (coloredDLOTheory m X) ∧ IsComplete (coloredDLOTheory m X) := by
  rcases he with ⟨e⟩
  have hM₀ : Models (dyadicStruct hm e) (coloredDLOTheory m X) := dyadicStruct_models hm e
  have hCons : IsConsistent (coloredDLOTheory m X) := ⟨dyadicStruct hm e, hM₀⟩
  refine ⟨hCons, hCons, fun σ => ?_⟩
  cases Classical.em (ModelsSentence (dyadicStruct hm e) σ) with
  | inl hsat =>
    exact Or.inl (fun M hM => (coloredDLO_elem_equiv hM₀ hM e σ).mp hsat)
  | inr hnsat =>
    exact Or.inr (fun M hM hsat => hnsat ((coloredDLO_elem_equiv hM₀ hM e σ).mpr hsat))

/-! ### Part 2: Full Symmetry & Periodic Order-Rigidity -/

private theorem renameFormula_ltForm {X : Type} (σ : Equiv.Perm X) {n : Nat} (i j : Fin n) :
    renameFormula (coloredDLOLangIso σ) (ltForm i j) = ltForm i j := rfl

private theorem renameFormula_colorForm {X : Type} (σ : Equiv.Perm X) {n : Nat}
    (x : X) (i : Fin n) :
    renameFormula (coloredDLOLangIso σ) (colorForm x i) = colorForm (σ x) i := rfl

private theorem renameFormula_foNot {L₁ L₂ : RelLang} (ρ : LangIso L₁ L₂) {n : Nat}
    (φ : FOFormula L₁ n) :
    renameFormula ρ (foNot φ) = foNot (renameFormula ρ φ) := rfl

private theorem renameFormula_foOr {L₁ L₂ : RelLang} (ρ : LangIso L₁ L₂) {n : Nat}
    (φ ψ : FOFormula L₁ n) :
    renameFormula ρ (foOr φ ψ) = foOr (renameFormula ρ φ) (renameFormula ρ ψ) := rfl

private theorem renameFormula_foAnd {L₁ L₂ : RelLang} (ρ : LangIso L₁ L₂) {n : Nat}
    (φ ψ : FOFormula L₁ n) :
    renameFormula ρ (foAnd φ ψ) = foAnd (renameFormula ρ φ) (renameFormula ρ ψ) := rfl

private theorem renameFormula_foEx {L₁ L₂ : RelLang} (ρ : LangIso L₁ L₂) {n : Nat}
    (φ : FOFormula L₁ (n + 1)) :
    renameFormula ρ (foEx φ) = foEx (renameFormula ρ φ) := rfl

private theorem renameFormula_coverDisjAux {X : Type} (σ : Equiv.Perm X) :
    ∀ (k : Nat) (f : Fin k → X),
      renameFormula (coloredDLOLangIso σ) (coverDisjAux k f) =
        coverDisjAux k (fun i => σ (f i))
  | 0, _ => rfl
  | k + 1, f => by
      simp only [coverDisjAux, renameFormula_foOr, renameFormula_colorForm]
      exact congrArg (foOr _) (renameFormula_coverDisjAux σ k (fun i => f i.succ))

private theorem renameFormula_coverSentence {X : Type} {m : Nat} (σ : Equiv.Perm X)
    (e : Fin m ≃ X) :
    renameFormula (coloredDLOLangIso σ) (coverSentence e) = coverSentence (e.trans σ) := by
  simp only [coverSentence, renameFormula]
  exact congrArg FOFormula.all (renameFormula_coverDisjAux σ m e)

private theorem renameTheory_coloredDLO_eq (m : Nat) (X : Type) (σ : Equiv.Perm X) :
    renameTheory (coloredDLOLangIso σ) (coloredDLOTheory m X) = coloredDLOTheory m X := by
  funext τ
  apply propext
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    rcases hψ with rfl | rfl | rfl | ⟨x, y, hxy, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, σ y, fun h => hxy (σ.injective h), rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans σ, renameFormula_coverSentence σ e⟩))))))
  · intro hτ
    rcases hτ with rfl | rfl | rfl | ⟨x, y, hxy, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, σ.symm y, fun h => hxy (σ.symm.injective h), rfl⟩))), ?_⟩
      simp only [renameFormula, renameFormula_foNot, renameFormula_foAnd, renameFormula_colorForm,
        Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, rfl⟩)))), ?_⟩
      simp only [renameFormula, renameFormula_foEx, renameFormula_foAnd, renameFormula_ltForm,
        renameFormula_colorForm, Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, rfl⟩))))), ?_⟩
      simp only [renameFormula, renameFormula_foEx, renameFormula_foAnd, renameFormula_ltForm,
        renameFormula_colorForm, Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, rfl⟩)))))), ?_⟩
      simp only [renameFormula, renameFormula_foEx, renameFormula_foAnd, renameFormula_ltForm,
        renameFormula_colorForm, Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans σ.symm, rfl⟩)))))), ?_⟩
      rw [renameFormula_coverSentence]
      have heq : (e.trans σ.symm).trans σ = e := by
        apply Equiv.ext
        intro i
        exact Equiv.apply_symm_apply σ (e i)
      rw [heq]

private theorem iterFn_succ_lt {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X))
    (π : Equiv.Perm M.Carrier)
    (hmono : ∀ u v : M.Carrier, ltOf M u v → ltOf M (π u) (π v)) :
    ∀ (j : Nat) (u : M.Carrier), ltOf M u (π u) → ltOf M u (iterFn π (j + 1) u)
  | 0, _, hu => hu
  | j + 1, u, hu =>
      dlo_trans hM hu (iterFn_succ_lt hM π hmono j (π u) (hmono u (π u) hu))

private theorem iterFn_succ_gt {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X))
    (π : Equiv.Perm M.Carrier)
    (hmono : ∀ u v : M.Carrier, ltOf M u v → ltOf M (π u) (π v)) :
    ∀ (j : Nat) (u : M.Carrier), ltOf M (π u) u → ltOf M (iterFn π (j + 1) u) u
  | 0, _, hu => hu
  | j + 1, u, hu =>
      dlo_trans hM (iterFn_succ_gt hM π hmono j (π u) (hmono (π u) u hu)) hu

private theorem fos_interp_heq {L : RelLang} {M₁ M₂ : FOStruct L} (h : M₁ = M₂) :
    HEq M₁.interp M₂.interp := by
  cases h
  exact HEq.rfl

private theorem transportStruct_interp_eq {L : RelLang} (ρ : LangIso L L)
    (M : FOStruct L) (π : Equiv.Perm M.Carrier)
    (h : transportStruct ρ M π = M) :
    (transportStruct ρ M π).interp = M.interp :=
  eq_of_heq (fos_interp_heq h)

private theorem periodic_order_rigidity {m : Nat} {X : Type} (σ : Equiv.Perm X)
    (hEq : HasFiniteOrderEquivModel (m := m) σ) : σ = Equiv.refl X := by
  rcases hEq with ⟨M, π, k, hM, hkpos, hper, htr⟩
  have hinterp : (transportStruct (coloredDLOLangIso σ) M π).interp = M.interp :=
    transportStruct_interp_eq (coloredDLOLangIso σ) M π htr
  have hmono : ∀ u v : M.Carrier, ltOf M u v → ltOf M (π u) (π v) := by
    intro u v huv
    have h1 := congrFun (congrFun hinterp none) (fun idx : Fin 2 => if idx.val = 0 then π u else π v)
    change M.interp none (fun idx : Fin 2 => π.symm (if idx.val = 0 then π u else π v)) =
        ltOf M (π u) (π v) at h1
    have hfun : (fun idx : Fin 2 => π.symm (if idx.val = 0 then π u else π v)) =
        (fun idx : Fin 2 => if idx.val = 0 then u else v) := by
      funext idx
      match idx with
      | ⟨0, _⟩ => exact π.symm_apply_apply u
      | ⟨1, _⟩ => exact π.symm_apply_apply v
    rw [hfun] at h1
    exact h1 ▸ huv
  have hpi_id : ∀ u : M.Carrier, π u = u := by
    intro u
    have hk : k = (k - 1) + 1 := by omega
    cases dlo_trich hM u (π u) with
    | inl hlt =>
      have h1 := iterFn_succ_lt hM π hmono (k - 1) u hlt
      rw [← hk, hper u] at h1
      exact False.elim (dlo_irrefl hM u h1)
    | inr hge =>
      cases hge with
      | inl heq => exact heq.symm
      | inr hgt =>
        have h1 := iterFn_succ_gt hM π hmono (k - 1) u hgt
        rw [← hk, hper u] at h1
        exact False.elim (dlo_irrefl hM u h1)
  apply Equiv.ext
  intro x
  rcases M.nonempty with ⟨u₀⟩
  rcases dlo_no_left hM x u₀ with ⟨u, _, hux⟩
  have hcol : colOf M (σ x) u := by
    have h1 := congrFun (congrFun hinterp (some (σ x))) (fun _ : Fin 1 => π u)
    change M.interp (some (σ.symm (σ x))) (fun _ : Fin 1 => π.symm (π u)) =
        colOf M (σ x) (π u) at h1
    have hfun : (fun _ : Fin 1 => π.symm (π u)) = (fun _ : Fin 1 => u) := by
      funext _; exact π.symm_apply_apply u
    rw [hfun, hpi_id u] at h1
    have h3 : colOf M x u = M.interp (some (σ.symm (σ x))) (fun _ : Fin 1 => u) := by
      change M.interp (some x) (fun _ : Fin 1 => u) =
          M.interp (some (σ.symm (σ x))) (fun _ : Fin 1 => u)
      rw [Equiv.symm_apply_apply]
    exact (h3.trans h1) ▸ hux
  exact Classical.byContradiction (fun hne => dlo_disj hM hne hcol hux)

/-! ### Part 3: Impossibility of Equivariant Global Model Selectors -/

private noncomputable def swapPerm {X : Type} (x₀ x₁ : X) : Equiv.Perm X := by
  letI : DecidableEq X := Classical.decEq X
  exact
    { toFun := fun x => if x = x₀ then x₁ else if x = x₁ then x₀ else x
      invFun := fun x => if x = x₀ then x₁ else if x = x₁ then x₀ else x
      left_inv := fun x => by
        by_cases h0 : x = x₀
        · rw [h0]; by_cases h1 : x₁ = x₀ <;> simp [h1]
        · by_cases h1 : x = x₁
          · rw [h1]; simp
          · simp [h0, h1]
      right_inv := fun x => by
        by_cases h0 : x = x₀
        · rw [h0]; by_cases h1 : x₁ = x₀ <;> simp [h1]
        · by_cases h1 : x = x₁
          · rw [h1]; simp
          · simp [h0, h1] }

private theorem part3_no_equivariant_selector (m : Nat) (X : Type) (hm : 2 ≤ m)
    (he : Nonempty (Fin m ≃ X)) (sel : EquivariantCompleteSelector X) : False := by
  rcases he with ⟨e⟩
  let x₀ : X := e ⟨0, by omega⟩
  let x₁ : X := e ⟨1, by omega⟩
  have hne : x₀ ≠ x₁ := by
    intro h
    have hinj := e.injective h
    have hval : (0 : Nat) = 1 := congrArg Fin.val hinj
    omega
  let σ : Equiv.Perm X := swapPerm x₀ x₁
  have hinv2 : ∀ x : X, iterFn σ 2 x = x := by
    intro x
    change σ (σ x) = x
    exact σ.left_inv x
  have hComp : IsComplete (coloredDLOTheory m X) :=
    (part1_coloredDLO_complete m X (by omega) ⟨e⟩).2
  have hInv : renameTheory (coloredDLOLangIso σ) (coloredDLOTheory m X) = coloredDLOTheory m X :=
    renameTheory_coloredDLO_eq m X σ
  rcases sel.equivariant (coloredDLOTheory m X) hComp σ 2 (by omega) hinv2 hInv with ⟨π, hper, htr⟩
  have hEq : HasFiniteOrderEquivModel (m := m) σ :=
    ⟨sel.choose (coloredDLOTheory m X) hComp, π, 2,
      sel.choose_models (coloredDLOTheory m X) hComp, by omega, hper, htr⟩
  have hσid : σ = Equiv.refl X := periodic_order_rigidity σ hEq
  have hx₀ : σ x₀ = x₁ := by
    change (letI := Classical.decEq X; if x₀ = x₀ then x₁ else if x₀ = x₁ then x₀ else x₀) = x₁
    simp
  have hx₀' : σ x₀ = x₀ := by
    rw [hσid]
    rfl
  exact hne (hx₀'.symm.trans hx₀)

/-! ### Part 4: Positive Counterpart — Deterministic Lindenbaum Completion -/

private theorem lindenbaumStage_mono {L : RelLang} (enum : Nat → FOSentence L)
    (T : FOTheory L) : ∀ (n : Nat) (σ : FOSentence L), T σ → lindenbaumStage enum T n σ
  | 0, _, h => h
  | n + 1, σ, h => Or.inl (lindenbaumStage_mono enum T n σ h)

private theorem lindenbaumStage_entails {L : RelLang} (enum : Nat → FOSentence L)
    (T : FOTheory L) (hComp : IsComplete T) :
    ∀ (n : Nat) (σ : FOSentence L), lindenbaumStage enum T n σ → Entails T σ
  | 0, σ, h => fun M hM => hM σ h
  | n + 1, σ, h => by
      cases h with
      | inl hn => exact lindenbaumStage_entails enum T hComp n σ hn
      | inr hadd =>
        rcases hadd with ⟨rfl, ⟨M, hM⟩⟩
        cases hComp.2 (enum n) with
        | inl hent => exact hent
        | inr hnent =>
          have hMT : Models M T := fun τ hτ => hM τ (Or.inl (lindenbaumStage_mono enum T n τ hτ))
          have hnot : ¬ ModelsSentence M (enum n) := hnent M hMT
          have hyes : ModelsSentence M (enum n) := hM (enum n) (Or.inr rfl)
          exact False.elim (hnot hyes)

private theorem part4_lindenbaum_complete (L : RelLang) (enum : Nat → FOSentence L)
    (T : FOTheory L) (hsurj : Function.Surjective enum) (hComp : IsComplete T) :
    (∀ σ, T σ → canonComplete enum T σ) ∧
    IsComplete (canonComplete enum T) ∧
    (∀ σ, canonComplete enum T σ ↔ Entails T σ) := by
  have hSub : ∀ σ, T σ → canonComplete enum T σ := fun σ hσ => ⟨0, hσ⟩
  have hIff : ∀ σ, canonComplete enum T σ ↔ Entails T σ := by
    intro σ
    constructor
    · intro ⟨n, hn⟩
      exact lindenbaumStage_entails enum T hComp n σ hn
    · intro hent
      rcases hsurj σ with ⟨n, hn⟩
      refine ⟨n + 1, Or.inr ⟨hn.symm, ?_⟩⟩
      rcases hComp.1 with ⟨M, hM⟩
      refine ⟨M, fun τ hτ => ?_⟩
      cases hτ with
      | inl hstage => exact lindenbaumStage_entails enum T hComp n τ hstage M hM
      | inr heq => exact heq ▸ hn ▸ hent M hM
  have hModIff : ∀ M : FOStruct L, Models M (canonComplete enum T) ↔ Models M T := by
    intro M
    constructor
    · intro hM σ hσ
      exact hM σ (hSub σ hσ)
    · intro hM σ hσ
      exact ((hIff σ).mp hσ) M hM
  refine ⟨hSub, ?_, hIff⟩
  constructor
  · rcases hComp.1 with ⟨M, hM⟩
    exact ⟨M, (hModIff M).mpr hM⟩
  · intro σ
    cases hComp.2 σ with
    | inl hent => exact Or.inl (fun M hM => hent M ((hModIff M).mp hM))
    | inr hnent => exact Or.inr (fun M hM => hnent M ((hModIff M).mp hM))

/-! ### Part 5: Incomplete Theories and Ultrafilters (`GBPI`) -/

private theorem part5_model_to_ultrafilter (B : BoolAlg) (M : FOStruct (boolLang B))
    (hM : Models M (ultrafilterTheory B)) (u : M.Carrier) :
    IsUltrafilter B (fun b => M.interp b (fun _ => u)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hM _ (Or.inl rfl) u
  · exact hM _ (Or.inr (Or.inl rfl)) u
  · intro a b ha hb
    exact hM _ (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩))) u ha hb
  · intro a b ha
    exact hM _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)))) u ha
  · intro a
    have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))) u
    rw [eval_foOr] at h
    exact h

private def unitBoolModel (B : BoolAlg) (U : B.Carrier → Prop) : FOStruct (boolLang B) where
  Carrier := Unit
  nonempty := ⟨()⟩
  interp b _ := U b

private theorem unitBoolModel_models (B : BoolAlg) (U : B.Carrier → Prop)
    (hU : IsUltrafilter B U) :
    Models (unitBoolModel B U) (ultrafilterTheory B) := by
  intro σ hσ
  rcases hσ with rfl | rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · intro _; exact hU.1
  · intro _; exact hU.2.1
  · intro _ ha hb; exact hU.2.2.1 a b ha hb
  · intro _ ha; exact hU.2.2.2.1 a b ha
  · intro _
    rw [eval_foOr]
    exact hU.2.2.2.2 a

private theorem part5_ultrafilter_to_model (B : BoolAlg) (U : B.Carrier → Prop)
    (hU : IsUltrafilter B U) :
    ∃ M : FOStruct (boolLang B), Models M (ultrafilterTheory B) ∧
      ∃ u : M.Carrier, ∀ b, M.interp b (fun _ => u) ↔ U b :=
  ⟨unitBoolModel B U, unitBoolModel_models B U hU, (), fun _ => Iff.rfl⟩

private theorem isUltrafilter_fst : IsUltrafilter boolAlg4 (fun p => p.1 = true) := by
  refine ⟨rfl, by decide, ?_, ?_, ?_⟩
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
    cases a1 <;> cases b1 <;> simp_all [boolAlg4]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha
    cases a1 <;> cases b1 <;> simp_all [boolAlg4]
  · intro ⟨a1, a2⟩
    cases a1 <;> simp [boolAlg4]

private theorem isUltrafilter_snd : IsUltrafilter boolAlg4 (fun p => p.2 = true) := by
  refine ⟨rfl, by decide, ?_, ?_, ?_⟩
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
    cases a2 <;> cases b2 <;> simp_all [boolAlg4]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha
    cases a2 <;> cases b2 <;> simp_all [boolAlg4]
  · intro ⟨a1, a2⟩
    cases a2 <;> simp [boolAlg4]

private theorem part5_boolAlg4_incomplete :
    IsConsistent (ultrafilterTheory boolAlg4) ∧ ¬ IsComplete (ultrafilterTheory boolAlg4) := by
  have hM₁ : Models (unitBoolModel boolAlg4 (fun p => p.1 = true)) (ultrafilterTheory boolAlg4) :=
    unitBoolModel_models boolAlg4 (fun p => p.1 = true) isUltrafilter_fst
  have hM₂ : Models (unitBoolModel boolAlg4 (fun p => p.2 = true)) (ultrafilterTheory boolAlg4) :=
    unitBoolModel_models boolAlg4 (fun p => p.2 = true) isUltrafilter_snd
  refine ⟨⟨unitBoolModel boolAlg4 (fun p => p.1 = true), hM₁⟩, fun hComp => ?_⟩
  let σ : FOSentence (boolLang boolAlg4) := FOFormula.all (boolPred (true, false))
  cases hComp.2 σ with
  | inl hent =>
    have hsat := hent (unitBoolModel boolAlg4 (fun p => p.2 = true)) hM₂
    have hfalse : (false : Bool) = true := hsat ()
    exact Bool.noConfusion hfalse
  | inr hnent =>
    have hnsat := hnent (unitBoolModel boolAlg4 (fun p => p.1 = true)) hM₁
    exact hnsat (fun _ => rfl)

end OMA.P_mo_356801

theorem OMA.solution : type_of% @OMA.S_mo_356801.main := by
  refine ⟨OMA.P_mo_356801.part1_coloredDLO_complete, ?_, OMA.P_mo_356801.part3_no_equivariant_selector,
    OMA.P_mo_356801.part4_lindenbaum_complete, ?_⟩
  · intro m X σ
    exact ⟨OMA.P_mo_356801.renameTheory_coloredDLO_eq m X σ,
      fun _ _ hEq => OMA.P_mo_356801.periodic_order_rigidity σ hEq⟩
  · exact ⟨OMA.P_mo_356801.part5_model_to_ultrafilter,
      OMA.P_mo_356801.part5_ultrafilter_to_model,
      OMA.P_mo_356801.part5_boolAlg4_incomplete⟩
