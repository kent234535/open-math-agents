import OMAStatements.S_mo_219313

open OMA.S_mo_219313

namespace OMA.P_mo_219313

-- ============================================================================
-- 1. Constructive Cardinality Equality for Finite Bijections
-- ============================================================================

private theorem fin_inj_le :
    ∀ (a b : Nat) (f : Fin a → Fin b), (∀ x y, f x = f y → x = y) → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | a + 1, b + 1, f, hinj => by
      let lastA : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      let lastB : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
      let f' : Fin a → Fin b := fun i =>
        let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if h : fi.val < b then ⟨fi.val, h⟩
        else ⟨(f lastA).val, by
          have hne : f lastA ≠ fi := fun heq => by
            have := hinj lastA ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ heq
            have hv := congrArg Fin.val this
            dsimp only [lastA] at hv; omega
          have hfi : fi.val = b := by have := fi.isLt; omega
          have hla : (f lastA).val ≠ b := fun hv => hne (Fin.ext (hv.trans hfi.symm))
          have := (f lastA).isLt; omega⟩
      have hinj' : ∀ x y : Fin a, f' x = f' y → x = y := by
        intro x y hxy
        dsimp only [f'] at hxy
        rcases Decidable.em ((f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < b) with hx | hx <;>
        rcases Decidable.em ((f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < b) with hy | hy
        · rw [dif_pos hx, dif_pos hy] at hxy
          have hval := congrArg Fin.val hxy; dsimp only at hval
          have heq := hinj _ _ (Fin.ext hval)
          have hv := congrArg Fin.val heq; dsimp only at hv
          exact Fin.ext hv
        · rw [dif_pos hx, dif_neg hy] at hxy
          have hval := congrArg Fin.val hxy; dsimp only at hval
          have heq := hinj _ lastA (Fin.ext hval)
          have hv := congrArg Fin.val heq; dsimp only [lastA] at hv
          exact False.elim (Nat.ne_of_lt x.isLt hv)
        · rw [dif_neg hx, dif_pos hy] at hxy
          have hval := congrArg Fin.val hxy; dsimp only at hval
          have heq := hinj lastA _ (Fin.ext hval)
          have hv := congrArg Fin.val heq; dsimp only [lastA] at hv
          exact False.elim (Nat.ne_of_lt y.isLt hv.symm)
        · have hfx : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = b := by
            have := (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt; omega
          have hfy : (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val = b := by
            have := (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).isLt; omega
          have heq := hinj _ _ (Fin.ext (hfx.trans hfy.symm))
          have hv := congrArg Fin.val heq; dsimp only at hv
          exact Fin.ext hv
      exact Nat.succ_le_succ (fin_inj_le a b f' hinj')

private theorem fin_bij_eq {a b : Nat} (f : Fin a → Fin b) (g : Fin b → Fin a)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) : a = b := by
  have hab : a ≤ b := fin_inj_le a b f (fun x y h => by rw [← hfg x, ← hfg y, h])
  have hba : b ≤ a := fin_inj_le b a g (fun x y h => by rw [← hgf x, ← hgf y, h])
  omega

-- ============================================================================
-- 2. Finite Abelian Group Exponent Theorem & Lens Space Hantzsche Obstruction
-- ============================================================================

private def abPow {m : Nat} (A : FinAbGroup m) (a : Fin m) : Nat → Fin m
  | 0 => A.one
  | k + 1 => A.mul a (abPow A a k)

private theorem abCancelRight {m : Nat} (A : FinAbGroup m) (x y z : Fin m)
    (h : A.mul x z = A.mul y z) : x = y := by
  have h1 := congrArg (fun t => A.mul t (A.inv z)) h
  rw [A.mul_assoc, A.mul_assoc, A.mul_comm z (A.inv z), A.mul_left_inv,
      A.mul_comm x A.one, A.one_mul, A.mul_comm y A.one, A.one_mul] at h1
  exact h1

private def prodFin {m : Nat} (A : FinAbGroup m) :
    ∀ (k n : Nat), k ≤ n → (Fin n → Fin m) → Fin m
  | 0, _, _, _ => A.one
  | k + 1, n, hk, f => A.mul (prodFin A k n (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)

private theorem prodFin_congr {m : Nat} (A : FinAbGroup m) :
    ∀ (k n : Nat) (hk : k ≤ n) (f g : Fin n → Fin m),
      (∀ i : Fin n, i.val < k → f i = g i) →
      prodFin A k n hk f = prodFin A k n hk g
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, hk, f, g, hfg => by
      dsimp only [prodFin]
      rw [prodFin_congr A k n (Nat.le_of_succ_le hk) f g
            (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
          hfg ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem prodFin_mul_const {m : Nat} (A : FinAbGroup m) (a : Fin m) :
    ∀ (k n : Nat) (hk : k ≤ n) (f : Fin n → Fin m),
      prodFin A k n hk (fun i => A.mul a (f i)) = A.mul (abPow A a k) (prodFin A k n hk f)
  | 0, _, _, _ => (A.one_mul A.one).symm
  | k + 1, n, hk, f => by
      dsimp only [prodFin, abPow]
      rw [prodFin_mul_const A a k n (Nat.le_of_succ_le hk) f]
      rw [A.mul_assoc, ← A.mul_assoc (prodFin A k n _ f) a (f ⟨k, hk⟩),
          A.mul_comm (prodFin A k n _ f) a, A.mul_assoc a (prodFin A k n _ f) (f ⟨k, hk⟩),
          ← A.mul_assoc, A.mul_comm (abPow A a k) a, A.mul_assoc]

private theorem prodFin_update {m : Nat} (A : FinAbGroup m) :
    ∀ (k n : Nat) (hk : k ≤ n) (f : Fin n → Fin m) (idx : Fin n) (v : Fin m),
      idx.val < k →
      A.mul (prodFin A k n hk (fun i => if i = idx then v else f i)) (f idx) =
      A.mul (prodFin A k n hk f) v
  | 0, _, _, _, idx, _, hlt => False.elim (Nat.not_lt_zero idx.val hlt)
  | k + 1, n, hk, f, idx, v, hlt => by
      dsimp only [prodFin]
      rcases Decidable.em (idx.val = k) with heq | hne
      · have hidx : idx = ⟨k, hk⟩ := Fin.ext heq
        have hprev :
            prodFin A k n (Nat.le_of_succ_le hk) (fun i => if i = idx then v else f i) =
            prodFin A k n (Nat.le_of_succ_le hk) f := by
          apply prodFin_congr
          intro i hi
          have hni : i ≠ idx := fun h => by subst h; omega
          rw [if_neg hni]
        rw [hprev, hidx, if_pos rfl, A.mul_assoc, A.mul_comm v (f ⟨k, hk⟩), ← A.mul_assoc]
      · have hlt' : idx.val < k := by omega
        have hnk : (⟨k, hk⟩ : Fin n) ≠ idx := fun h => hne (congrArg Fin.val h).symm
        rw [if_neg hnk]
        calc
          A.mul (A.mul (prodFin A k n (Nat.le_of_succ_le hk)
                          (fun i => if i = idx then v else f i)) (f ⟨k, hk⟩)) (f idx)
              = A.mul (A.mul (prodFin A k n (Nat.le_of_succ_le hk)
                          (fun i => if i = idx then v else f i)) (f idx)) (f ⟨k, hk⟩) := by
                  rw [A.mul_assoc, A.mul_comm (f ⟨k, hk⟩) (f idx), ← A.mul_assoc]
          _ = A.mul (A.mul (prodFin A k n (Nat.le_of_succ_le hk) f) v) (f ⟨k, hk⟩) := by
                  rw [prodFin_update A k n (Nat.le_of_succ_le hk) f idx v hlt']
          _ = A.mul (A.mul (prodFin A k n (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)) v := by
                  rw [A.mul_assoc, A.mul_comm v (f ⟨k, hk⟩), ← A.mul_assoc]

private theorem prodFin_bij {m : Nat} (A : FinAbGroup m) :
    ∀ (n : Nat) (toF invF : Fin n → Fin n),
      (∀ i, invF (toF i) = i) → (∀ i, toF (invF i) = i) →
      ∀ (f : Fin n → Fin m),
        prodFin A n n (Nat.le_refl n) (fun i => f (toF i)) =
        prodFin A n n (Nat.le_refl n) f
  | 0, _, _, _, _, _ => rfl
  | n + 1, toF, invF, hleft, hright, f => by
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let k : Fin (n + 1) := invF last
      let swapFun : Fin (n + 1) → Fin (n + 1) :=
        fun i => if i = k then last else if i = last then k else i
      have hswap_inv : ∀ i, swapFun (swapFun i) = i := by
        intro i; dsimp only [swapFun]
        rcases Decidable.em (i = k) with h1 | h1
        · subst h1
          rcases Decidable.em (k = last) with hkl | hkl
          · rw [if_pos rfl, if_pos hkl.symm, hkl]
          · rw [if_pos rfl, if_neg (Ne.symm hkl), if_pos rfl]
        · rcases Decidable.em (i = last) with h2 | h2
          · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      let τF : Fin (n + 1) → Fin (n + 1) := fun i => toF (swapFun i)
      let τI : Fin (n + 1) → Fin (n + 1) := fun i => swapFun (invF i)
      have hτ_last : τF last = last := by
        dsimp only [τF, swapFun]
        rcases Decidable.em (last = k) with hlk | hlk
        · rw [if_pos hlk]; exact (congrArg toF hlk).trans (hright last)
        · rw [if_neg hlk, if_pos rfl]; exact hright last
      have hτ_inv_last : τI last = last := by
        dsimp only [τI, swapFun]; rw [if_pos rfl]
      have hτ_lt : ∀ i : Fin n, (τF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hne : τF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := congrArg τI heq
          have hl : τI (τF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
              ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
            dsimp only [τI, τF]; rw [hleft, hswap_inv]
          rw [hl, hτ_inv_last] at h1
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
        have hlt := (τF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hnv : (τF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      have hτ_inv_lt : ∀ i : Fin n, (τI ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hne : τI ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := congrArg τF heq
          have hr : τF (τI ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
              ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
            dsimp only [τF, τI]; rw [hswap_inv, hright]
          rw [hr, hτ_last] at h1
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
        have hlt := (τI ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hnv : (τI ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      have hswap_step :
          prodFin A (n + 1) (n + 1) (Nat.le_refl _) (fun i => f (toF i)) =
          prodFin A (n + 1) (n + 1) (Nat.le_refl _) (fun i => f (τF i)) := by
        dsimp only [prodFin]
        rcases Decidable.em (k = last) with hkl | hkl
        · have hcongr : ∀ i : Fin (n + 1), swapFun i = i := by
            intro i; dsimp only [swapFun]
            rcases Decidable.em (i = k) with h1 | h1
            · rw [if_pos h1, h1, hkl]
            · rw [if_neg h1, if_neg (fun h => h1 (h.trans hkl.symm))]
          rw [prodFin_congr A n (n + 1) (Nat.le_succ n)
                (fun i => f (toF i)) (fun i => f (τF i))
                (fun i _ => by dsimp only [τF]; rw [hcongr])]
          dsimp only [τF]; rw [hcongr]
        · have hklt : k.val < n := by
            have hk_ne : k.val ≠ n := fun hv => hkl (Fin.ext hv)
            have := k.isLt; omega
          have hτ_k : f (τF last) = f (toF k) := by
            rw [hτ_last]; exact (congrArg f (hright last)).symm
          have hτ_body :
              prodFin A n (n + 1) (Nat.le_succ n) (fun i => f (τF i)) =
              prodFin A n (n + 1) (Nat.le_succ n)
                (fun i => if i = k then f (toF last) else f (toF i)) := by
            apply prodFin_congr
            intro i hi
            have hilast : i ≠ last := fun h => Nat.ne_of_lt hi (congrArg Fin.val h)
            dsimp only [τF, swapFun]
            rcases Decidable.em (i = k) with hik | hik
            · rw [if_pos hik, if_pos hik]
            · rw [if_neg hik, if_neg hilast, if_neg hik]
          rw [hτ_body, hτ_k]
          exact (prodFin_update A n (n + 1) (Nat.le_succ n)
            (fun i => f (toF i)) k (f (toF last)) hklt).symm
      rw [hswap_step]
      dsimp only [prodFin]
      rw [hτ_last]
      have hcast : ∀ (g : Fin (n + 1) → Fin m) (r : Nat) (hr : r ≤ n),
          prodFin A r (n + 1) (Nat.le_trans hr (Nat.le_succ n)) g =
          prodFin A r n hr (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro g r
        induction r with
        | zero => intro _; rfl
        | succ r ih => intro hr; dsimp only [prodFin]; rw [ih (Nat.le_of_succ_le hr)]
      rw [hcast (fun i => f (τF i)) n (Nat.le_refl n),
          hcast f n (Nat.le_refl n)]
      let τFr : Fin n → Fin n := fun i => ⟨(τF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_lt i⟩
      let τIr : Fin n → Fin n := fun i => ⟨(τI ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_inv_lt i⟩
      have hlr : ∀ i : Fin n, τIr (τFr i) = i := fun i => by
        apply Fin.ext; dsimp only [τIr, τFr]
        have h1 : τI (τF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by dsimp only [τI, τF]; rw [hleft, hswap_inv]
        exact congrArg Fin.val h1
      have hrr : ∀ i : Fin n, τFr (τIr i) = i := fun i => by
        apply Fin.ext; dsimp only [τFr, τIr]
        have h1 : τF (τI ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by dsimp only [τF, τI]; rw [hswap_inv, hright]
        exact congrArg Fin.val h1
      exact congrArg (fun x => A.mul x (f last))
        (prodFin_bij A n τFr τIr hlr hrr (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

private theorem finAb_pow_card {m : Nat} (A : FinAbGroup m) (a : Fin m) :
    abPow A a m = A.one := by
  let P := prodFin A m m (Nat.le_refl m) (fun i => i)
  have hbij := prodFin_bij A m (fun i => A.mul a i) (fun i => A.mul (A.inv a) i)
    (fun i => by rw [← A.mul_assoc, A.mul_left_inv, A.one_mul])
    (fun i => by rw [← A.mul_assoc, A.mul_comm a (A.inv a), A.mul_left_inv, A.one_mul])
    (fun i => i)
  rw [prodFin_mul_const A a m m (Nat.le_refl m) (fun i => i)] at hbij
  have h1 : A.mul (abPow A a m) P = A.mul A.one P := by
    rw [hbij, A.one_mul]
  exact abCancelRight A (abPow A a m) A.one P h1

private theorem lens_not_double (p : Nat) (hp : 2 ≤ p) (m : Nat) (A : FinAbGroup m) :
    ¬ IsDoubleIso (zmodGroup p (by omega)) A := by
  intro ⟨toF, invF, hleft, hright, hmul⟩
  let Zp := zmodGroup p (by omega)
  -- First prove p = m * m
  have hm_pos : 0 < m := by
    have y := toF ⟨0, by omega⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) y.1.isLt
  let enc : Fin m × Fin m → Fin (m * m) := fun xy =>
    ⟨xy.1.val * m + xy.2.val, by
      have h1 := xy.1.isLt
      have h2 := xy.2.isLt
      have hmul_le : xy.1.val * m + m ≤ m * m := by
        have hstep : (xy.1.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m h1
        rw [Nat.add_mul, Nat.one_mul] at hstep
        exact hstep
      omega⟩
  let dec : Fin (m * m) → Fin m × Fin m := fun k =>
    (⟨k.val / m, Nat.div_lt_of_lt_mul k.isLt⟩,
     ⟨k.val % m, Nat.mod_lt _ hm_pos⟩)
  have henc_dec : ∀ k : Fin (m * m), enc (dec k) = k := by
    intro k; apply Fin.ext; dsimp only [enc, dec]
    rw [Nat.mul_comm (k.val / m) m, Nat.div_add_mod]
  have hdec_enc : ∀ xy : Fin m × Fin m, dec (enc xy) = xy := by
    intro ⟨x, y⟩
    dsimp only [dec, enc]
    have hdiv : (x.val * m + y.val) / m = x.val := by
      rw [Nat.mul_comm x.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
    have hmod : (x.val * m + y.val) % m = y.val := by
      rw [Nat.mul_comm x.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  have hpm : p = m * m := fin_bij_eq (fun x => enc (toF x)) (fun k => invF (dec k))
    (fun x => by rw [hdec_enc, hleft])
    (fun k => by rw [hright, henc_dec])
  have hm_ge2 : 2 ≤ m := by
    rcases Decidable.em (m = 1) with rfl | hne
    · omega
    · omega
  have hm_lt_p : m < p := by
    have : 1 * m < m * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
    omega
  -- Homomorphism preserves identity and powers
  have hone : toF Zp.one = (A.one, A.one) := by
    have h1 := hmul Zp.one Zp.one
    rw [Zp.one_mul] at h1
    have hfst := congrArg Prod.fst h1
    have hsnd := congrArg Prod.snd h1
    dsimp only at hfst hsnd
    have h1' : A.mul A.one (toF Zp.one).1 = A.mul (toF Zp.one).1 (toF Zp.one).1 := by
      rw [A.one_mul]; exact hfst
    have h2' : A.mul A.one (toF Zp.one).2 = A.mul (toF Zp.one).2 (toF Zp.one).2 := by
      rw [A.one_mul]; exact hsnd
    exact Prod.ext (abCancelRight A _ _ _ h1').symm (abCancelRight A _ _ _ h2').symm
  have hpow_hom : ∀ (x : Fin p) (k : Nat),
      toF (abPow Zp x k) = (abPow A (toF x).1 k, abPow A (toF x).2 k) := by
    intro x k
    induction k with
    | zero => exact hone
    | succ k ih =>
        dsimp only [abPow]
        rw [hmul, ih]
  have hzpow : ∀ k : Nat, (abPow Zp ⟨1, by omega⟩ k).val = k % p := by
    intro k
    induction k with
    | zero => dsimp only [abPow, Zp, zmodGroup]; exact (Nat.zero_mod p).symm
    | succ k ih =>
        dsimp only [abPow, Zp, zmodGroup] at ih ⊢
        rw [ih, Nat.add_mod_mod, Nat.add_comm]
  have hpow_m := hpow_hom ⟨1, by omega⟩ m
  rw [finAb_pow_card A (toF ⟨1, by omega⟩).1, finAb_pow_card A (toF ⟨1, by omega⟩).2, ← hone] at hpow_m
  have heq_one : abPow Zp ⟨1, by omega⟩ m = Zp.one := by
    have := congrArg invF hpow_m
    rw [hleft, hleft] at this
    exact this
  have hval := congrArg Fin.val heq_one
  rw [hzpow m] at hval
  dsimp only [Zp, zmodGroup] at hval
  rw [Nat.mod_eq_of_lt hm_lt_p] at hval
  omega

-- ============================================================================
-- 3. Dicyclic Group Q_{4n} Axioms, Non-Isomorphism & Q_8 Realization
-- ============================================================================

private theorem dic_group_axioms (n : Nat) (hn : 0 < n) :
    (∀ x y z : Dic n, dicMul n hn (dicMul n hn x y) z = dicMul n hn x (dicMul n hn y z)) ∧
    (∀ x : Dic n, dicMul n hn (dicOne n hn) x = x) ∧
    (∀ x : Dic n, dicMul n hn (dicInv n hn x) x = dicOne n hn) := by
  have hmod_cong : ∀ (a b : Nat),
      (∃ k : Nat, a = b + k * (2 * n)) ∨ (∃ k : Nat, b = a + k * (2 * n)) →
      a % (2 * n) = b % (2 * n) := by
    intro a b h
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [Nat.add_mul_mod_self_right]
    · rw [Nat.add_mul_mod_self_right]
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨⟨r1, h1⟩, b1⟩ ⟨⟨r2, h2⟩, b2⟩ ⟨⟨r3, h3⟩, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;>
    dsimp only [dicMul] <;>
    (try simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, Nat.add_zero]) <;>
    refine congrArg (fun r => Dic.mk r _) (Fin.ext ?_)
    · dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · dsimp only
      rw [Nat.add_assoc ((r1 + r2) % (2 * n)), Nat.mod_add_mod, Nat.add_mod_mod]
      have : r1 + r2 + (2 * n - r3 + n) = r1 + (r2 + (2 * n - r3) + n) := by omega
      rw [this]
    · dsimp only
      rw [Nat.mod_add_mod]
      have hle : (r2 + r3) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
      rcases Decidable.em (r2 + r3 < 2 * n) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        apply hmod_cong; exact Or.inl ⟨1, by omega⟩
      · have hmod : (r2 + r3) % (2 * n) = r2 + r3 - 2 * n := by
          have hstep : ((r2 + r3 - 2 * n) + 1 * (2 * n)) % (2 * n) = r2 + r3 - 2 * n := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have heq : r2 + r3 = (r2 + r3 - 2 * n) + 1 * (2 * n) := by omega
          exact (congrArg (· % (2 * n)) heq).trans hstep
        rw [hmod]
        apply hmod_cong; exact Or.inl ⟨0, by omega⟩
    · dsimp only
      rw [Nat.add_assoc ((r1 + (2 * n - r2)) % (2 * n)), Nat.mod_add_mod]
      rcases Decidable.em (r2 + r3 < 2 * n) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        apply hmod_cong; exact Or.inl ⟨1, by omega⟩
      · have hmod : (r2 + r3) % (2 * n) = r2 + r3 - 2 * n := by
          have hstep : ((r2 + r3 - 2 * n) + 1 * (2 * n)) % (2 * n) = r2 + r3 - 2 * n := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have heq : r2 + r3 = (r2 + r3 - 2 * n) + 1 * (2 * n) := by omega
          exact (congrArg (· % (2 * n)) heq).trans hstep
        rw [hmod]
        apply hmod_cong; exact Or.inl ⟨0, by omega⟩
    · dsimp only
      rw [Nat.mod_add_mod]
      have hinner : (r2 + (2 * n - r3)) % (2 * n) =
          if r3 ≤ r2 then r2 - r3 else r2 + 2 * n - r3 := by
        rcases Decidable.em (r3 ≤ r2) with hle | hgt
        · rw [if_pos hle]
          have : r2 + (2 * n - r3) = (r2 - r3) + 1 * (2 * n) := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hgt]
          have : r2 + (2 * n - r3) = r2 + 2 * n - r3 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hinner]
      rcases Decidable.em (r3 ≤ r2) with hle | hgt
      · rw [if_pos hle]
        apply hmod_cong; exact Or.inl ⟨0, by omega⟩
      · rw [if_neg hgt]
        apply hmod_cong; exact Or.inl ⟨1, by omega⟩
    · dsimp only
      rw [Nat.mod_add_mod]
      have hinner : (r2 + (2 * n - r3) + n) % (2 * n) =
          if r2 + 3 * n - r3 < 2 * n then r2 + 3 * n - r3
          else if r2 + 3 * n - r3 < 4 * n then r2 + n - r3
          else r2 - r3 - n := by
        rcases Decidable.em (r2 + 3 * n - r3 < 2 * n) with hA | hA
        · rw [if_pos hA]
          have : r2 + (2 * n - r3) + n = r2 + 3 * n - r3 := by omega
          rw [this, Nat.mod_eq_of_lt hA]
        · rw [if_neg hA]
          rcases Decidable.em (r2 + 3 * n - r3 < 4 * n) with hB | hB
          · rw [if_pos hB]
            have : r2 + (2 * n - r3) + n = (r2 + n - r3) + 1 * (2 * n) := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hB]
            have : r2 + (2 * n - r3) + n = (r2 - r3 - n) + 2 * (2 * n) := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hinner]
      rcases Decidable.em (r2 + 3 * n - r3 < 2 * n) with hA | hA
      · rw [if_pos hA]
        apply hmod_cong; exact Or.inl ⟨2, by omega⟩
      · rw [if_neg hA]
        rcases Decidable.em (r2 + 3 * n - r3 < 4 * n) with hB | hB
        · rw [if_pos hB]
          apply hmod_cong; exact Or.inl ⟨1, by omega⟩
        · rw [if_neg hB]
          apply hmod_cong; exact Or.inl ⟨0, by omega⟩
  · intro ⟨⟨r, hr⟩, b⟩
    dsimp only [dicMul, dicOne]
    refine congrArg (fun r' => Dic.mk r' b) (Fin.ext ?_)
    dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt hr]
  · intro ⟨⟨r, hr⟩, b⟩
    cases b <;> dsimp only [dicMul, dicInv, dicOne] <;>
    refine congrArg (fun r' => Dic.mk r' false) (Fin.ext ?_)
    · dsimp only
      rw [Nat.mod_add_mod]
      have h : 2 * n - r + r = 2 * n := by omega
      rw [h, Nat.mod_self]
    · dsimp only
      simp only [↓reduceIte]
      rw [Nat.add_assoc ((r + n) % (2 * n)), Nat.mod_add_mod]
      have h : r + n + (2 * n - r + n) = 2 * (2 * n) := by omega
      rw [h, Nat.mul_mod_left]

private theorem dic_non_iso (n1 n2 : Nat) (_ : 0 < n1) (_ : 0 < n2) (hne : n1 ≠ n2) :
    ¬ ∃ (f : Dic n1 → Dic n2) (g : Dic n2 → Dic n1),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  intro ⟨f, g, hfg, hgf⟩
  let toF : ∀ (n : Nat), Dic n → Fin (4 * n) := fun n x =>
    ⟨if x.b then 2 * n + x.r.val else x.r.val, by
      have := x.r.isLt; cases x.b <;> simp <;> omega⟩
  let ofF : ∀ (n : Nat), Fin (4 * n) → Dic n := fun n k =>
    if h : k.val < 2 * n then ⟨⟨k.val, h⟩, false⟩
    else ⟨⟨k.val - 2 * n, by have := k.isLt; omega⟩, true⟩
  have h1_lr : ∀ (n : Nat) (x : Dic n), ofF n (toF n x) = x := by
    intro n ⟨⟨r, hr⟩, b⟩
    cases b <;> dsimp only [toF, ofF] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [dif_pos hr]
    · rw [dif_neg (by omega)]
      refine congrArg (fun r' => Dic.mk r' true) (Fin.ext (by dsimp only; omega))
  have h1_rl : ∀ (n : Nat) (k : Fin (4 * n)), toF n (ofF n k) = k := by
    intro n k
    dsimp only [ofF]
    rcases Decidable.em (k.val < 2 * n) with hlt | hge
    · rw [dif_pos hlt]; apply Fin.ext; dsimp only [toF]; rfl
    · rw [dif_neg hge]; apply Fin.ext; dsimp only [toF]; simp only [↓reduceIte]; omega
  have heq : 4 * n1 = 4 * n2 :=
    fin_bij_eq (fun k => toF n2 (f (ofF n1 k))) (fun k => toF n1 (g (ofF n2 k)))
      (fun k => by rw [h1_lr, hfg, h1_rl])
      (fun k => by rw [h1_lr, hgf, h1_rl])
  omega

private theorem q8_realization :
    ∃ (neg1 i j k : Dic 2),
      let h2 : 0 < 2 := by decide
      let e := dicOne 2 h2
      neg1 ≠ e ∧
      dicMul 2 h2 i i = neg1 ∧
      dicMul 2 h2 j j = neg1 ∧
      dicMul 2 h2 k k = neg1 ∧
      dicMul 2 h2 (dicMul 2 h2 i j) k = neg1 ∧
      (∀ x : Dic 2, x ≠ e → dicMul 2 h2 x x = e → x = neg1) := by
  let neg1 : Dic 2 := ⟨⟨2, by decide⟩, false⟩
  let i : Dic 2 := ⟨⟨1, by decide⟩, false⟩
  let j : Dic 2 := ⟨⟨0, by decide⟩, true⟩
  let k : Dic 2 := ⟨⟨1, by decide⟩, true⟩
  refine ⟨neg1, i, j, k, ?_,
    by refine congrArg (fun r => Dic.mk r false) (Fin.ext (by decide)),
    by refine congrArg (fun r => Dic.mk r false) (Fin.ext (by decide)),
    by refine congrArg (fun r => Dic.mk r false) (Fin.ext (by decide)),
    by refine congrArg (fun r => Dic.mk r false) (Fin.ext (by decide)), ?_⟩
  · intro h; have := congrArg (fun x : Dic 2 => x.r.val) h; dsimp only [neg1, dicOne] at this; omega
  · intro ⟨⟨r, hr⟩, b⟩ hne hsq
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    cases b <;> rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact False.elim ((by decide : (1 + 1) % 4 ≠ 0) (congrArg (fun x : Dic 2 => x.r.val) hsq))
    · rfl
    · exact False.elim ((by decide : (3 + 3) % 4 ≠ 0) (congrArg (fun x : Dic 2 => x.r.val) hsq))
    · exact False.elim ((by decide : (0 + (4 - 0) + 2) % 4 ≠ 0) (congrArg (fun x : Dic 2 => x.r.val) hsq))
    · exact False.elim ((by decide : (1 + (4 - 1) + 2) % 4 ≠ 0) (congrArg (fun x : Dic 2 => x.r.val) hsq))
    · exact False.elim ((by decide : (2 + (4 - 2) + 2) % 4 ≠ 0) (congrArg (fun x : Dic 2 => x.r.val) hsq))
    · exact False.elim ((by decide : (3 + (4 - 3) + 2) % 4 ≠ 0) (congrArg (fun x : Dic 2 => x.r.val) hsq))

-- ============================================================================
-- 4. Universal Abelianization Dichotomy for Q_{4n}
-- ============================================================================

private theorem dic_comm_killed (n : Nat) (hn : 0 < n) (m : Nat) (G : FinAbGroup m)
    (f : Dic n → Fin m) (hf : IsDicHom hn G f) (x : Dic n) (hx : inDicComm x) :
    f x = G.one := by
  have hone : f (dicOne n hn) = G.one := by
    have h1 := hf (dicOne n hn) (dicOne n hn)
    rw [(dic_group_axioms n hn).2.1] at h1
    have h2 : G.mul G.one (f (dicOne n hn)) = G.mul (f (dicOne n hn)) (f (dicOne n hn)) := by
      rw [G.one_mul]; exact h1
    exact (abCancelRight G _ _ _ h2).symm
  let a : Dic n := ⟨⟨1, by omega⟩, false⟩
  let b : Dic n := ⟨⟨0, by omega⟩, true⟩
  let a2 : Dic n := dicMul n hn a a
  have ha2_eq : a2 = ⟨⟨2 % (2 * n), Nat.mod_lt _ (by omega)⟩, false⟩ := rfl
  have hfa2 : f a2 = G.one := by
    have h1 : dicMul n hn a (dicMul n hn b a) = b := by
      dsimp only [dicMul, a, b]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      refine congrArg (fun r' => Dic.mk r' true) (Fin.ext ?_)
      dsimp only
      have h2lt : 2 * n - 1 < 2 * n := by omega
      rw [Nat.mod_eq_of_lt h2lt]
      have hsum : 1 + (2 * n - 1) = 2 * n := by omega
      rw [hsum, Nat.mod_self]
    have h2 : f (dicMul n hn a2 b) = f b := by
      calc
        f (dicMul n hn a2 b) = G.mul (f a2) (f b) := hf a2 b
        _ = G.mul (G.mul (f a) (f a)) (f b) := by rw [hf a a]
        _ = G.mul (f a) (G.mul (f b) (f a)) := by rw [G.mul_assoc, G.mul_comm (f a) (f b)]
        _ = f (dicMul n hn a (dicMul n hn b a)) := by rw [← hf b a, ← hf a (dicMul n hn b a)]
        _ = f b := by rw [h1]
    rw [hf a2 b] at h2
    have h3 : G.mul (f a2) (f b) = G.mul G.one (f b) := by rw [h2, G.one_mul]
    exact abCancelRight G (f a2) G.one (f b) h3
  have hstep : ∀ (k : Nat) (hk : 2 * k < 2 * n),
      f ⟨⟨2 * k, hk⟩, false⟩ = G.one := by
    intro k
    induction k with
    | zero => intro _; exact hone
    | succ k ih =>
        intro hk
        have hk' : 2 * k < 2 * n := by omega
        have hmul_eq : dicMul n hn ⟨⟨2 * k, hk'⟩, false⟩ a2 = ⟨⟨2 * (k + 1), hk⟩, false⟩ := by
          rw [ha2_eq]; dsimp only [dicMul]
          refine congrArg (fun r' => Dic.mk r' false) (Fin.ext ?_)
          dsimp only
          rw [Nat.add_mod_mod]
          have heq : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [heq, Nat.mod_eq_of_lt hk]
        rw [← hmul_eq, hf, ih hk', hfa2, G.one_mul]
  rcases x with ⟨⟨r, hr⟩, xb⟩
  rcases hx with ⟨hxb, heven⟩
  dsimp only at hxb heven
  subst hxb
  have hr_eq : r = 2 * (r / 2) := by omega
  have hlt : 2 * (r / 2) < 2 * n := by omega
  have hpt : (⟨⟨r, hr⟩, false⟩ : Dic n) = ⟨⟨2 * (r / 2), hlt⟩, false⟩ :=
    congrArg (fun r' => Dic.mk r' false) (Fin.ext hr_eq)
  rw [hpt]
  exact hstep (r / 2) hlt

private theorem dic_ab_even (n : Nat) (hn : 0 < n) (heven : n % 2 = 0) :
    let Z2 := zmodGroup 2 (by decide)
    ∃ φ : Dic n → Fin 2 × Fin 2,
      IsDicDoubleHom hn Z2 φ ∧
      (∀ y : Fin 2 × Fin 2, ∃ x : Dic n, φ x = y) ∧
      (∀ x : Dic n, φ x = (Z2.one, Z2.one) ↔ inDicComm x) := by
  let Z2 := zmodGroup 2 (by decide)
  let φ : Dic n → Fin 2 × Fin 2 := fun x =>
    (⟨x.r.val % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨if x.b then 1 else 0, by cases x.b <;> decide⟩)
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro ⟨⟨r1, h1⟩, b1⟩ ⟨⟨r2, h2⟩, b2⟩
    have hmod2 : ∀ a : Nat, (a % (2 * n)) % 2 = a % 2 := by
      intro a
      have h2dvd : 2 ∣ 2 * n := ⟨n, rfl⟩
      exact Nat.mod_mod_of_dvd a h2dvd
    cases b1 <;> cases b2 <;>
    dsimp only [φ, dicMul, Z2, zmodGroup] <;>
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
    (try simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, Nat.add_zero]) <;>
    try (rw [hmod2]; omega)
  · intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha_lt : a < 2 * n := by omega
    refine ⟨⟨⟨a, ha_lt⟩, decide (b = 1)⟩, ?_⟩
    dsimp only [φ]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only; exact Nat.mod_eq_of_lt ha
    · dsimp only
      rcases Decidable.em (b = 1) with rfl | hne
      · rfl
      · simp [hne]; omega
  · intro ⟨⟨r, hr⟩, b⟩
    dsimp only [φ, Z2, zmodGroup, inDicComm]
    constructor
    · intro h
      have h1 := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) h
      have h2 := congrArg (fun p : Fin 2 × Fin 2 => p.2.val) h
      dsimp only at h1 h2
      cases b
      · exact ⟨rfl, h1⟩
      · simp at h2
    · intro ⟨hb, hmod⟩
      subst hb
      exact Prod.ext (Fin.ext hmod) rfl

private theorem dic_ab_odd (n : Nat) (hn : 0 < n) (hodd : n % 2 = 1) :
    let Z4 := zmodGroup 4 (by decide)
    ∃ ψ : Dic n → Fin 4,
      IsDicHom hn Z4 ψ ∧
      (∀ y : Fin 4, ∃ x : Dic n, ψ x = y) ∧
      (∀ x : Dic n, ψ x = Z4.one ↔ inDicComm x) := by
  let Z4 := zmodGroup 4 (by decide)
  let ψ : Dic n → Fin 4 := fun x =>
    ⟨(2 * (x.r.val % 2) + if x.b then 1 else 0) % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro ⟨⟨r1, h1⟩, b1⟩ ⟨⟨r2, h2⟩, b2⟩
    have hmod2 : ∀ a : Nat, (a % (2 * n)) % 2 = a % 2 := by
      intro a
      exact Nat.mod_mod_of_dvd a ⟨n, rfl⟩
    cases b1 <;> cases b2 <;>
    dsimp only [ψ, dicMul, Z4, zmodGroup] <;>
    (try simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, Nat.add_zero]) <;>
    apply Fin.ext <;> dsimp only <;> rw [hmod2] <;> omega
  · intro ⟨y, hy⟩
    have hcases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨⟨⟨0, by omega⟩, false⟩, rfl⟩
    · exact ⟨⟨⟨0, by omega⟩, true⟩, rfl⟩
    · exact ⟨⟨⟨1, by omega⟩, false⟩, rfl⟩
    · exact ⟨⟨⟨1, by omega⟩, true⟩, rfl⟩
  · intro ⟨⟨r, hr⟩, b⟩
    dsimp only [ψ, Z4, zmodGroup, inDicComm]
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv
        exact ⟨rfl, by omega⟩
      · simp only [↓reduceIte] at hv; omega
    · intro ⟨hb, hmod⟩
      subst hb
      apply Fin.ext; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

end OMA.P_mo_219313

theorem OMA.solution : type_of% @OMA.S_mo_219313.main :=
  ⟨OMA.P_mo_219313.lens_not_double,
   OMA.P_mo_219313.dic_group_axioms,
   OMA.P_mo_219313.dic_non_iso,
   OMA.P_mo_219313.q8_realization,
   OMA.P_mo_219313.dic_comm_killed,
   OMA.P_mo_219313.dic_ab_even,
   OMA.P_mo_219313.dic_ab_odd⟩
