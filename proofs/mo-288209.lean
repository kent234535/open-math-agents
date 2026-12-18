import OMAStatements.S_mo_288209
import Mathlib.Init

open OMA.S_mo_288209

namespace OMA.P_mo_288209

open Classical

/-! ### 1. Cantor pairing and unpairing -/

private theorem tri_succ (s : Nat) :
    (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := by
  have h : (s + 1) * (s + 2) = s * (s + 1) + (s + 1) * 2 := by
    have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
    rw [h1, Nat.mul_comm (s + 1) s]
  rw [h, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

private theorem tri_mono_le (s k : Nat) :
    s * (s + 1) / 2 ≤ (s + k) * (s + k + 1) / 2 := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hstep := tri_succ (s + k)
    have hrew : s + (k + 1) = (s + k) + 1 := by omega
    rw [hrew, hstep]
    omega

private theorem unpairAux_shift (k : Nat) :
    ∀ s r : Nat,
      unpairAux s ((s + k) * (s + k + 1) / 2 - s * (s + 1) / 2 + r) = unpairAux (s + k) r := by
  induction k with
  | zero =>
    intro s r
    simp
  | succ k ih =>
    intro s r
    have hstep := tri_succ s
    have hmono := tri_mono_le (s + 1) k
    have h12 : s + 1 + 1 = s + 2 := by omega
    rw [h12] at hmono
    have hrew : s + (k + 1) = (s + 1) + k := by omega
    rw [hrew]
    have hlt : ¬ (((s + 1) + k) * ((s + 1) + k + 1) / 2 - s * (s + 1) / 2 + r ≤ s) := by
      omega
    rw [unpairAux]
    simp only [hlt, ↓reduceIte]
    have hsub :
        ((s + 1) + k) * ((s + 1) + k + 1) / 2 - s * (s + 1) / 2 + r - (s + 1) =
        ((s + 1) + k) * ((s + 1) + k + 1) / 2 - (s + 1) * (s + 2) / 2 + r := by
      omega
    rw [hsub]
    exact ih (s + 1) r

private theorem unpairAux_pair (a b : Nat) :
    unpairAux 0 (pair a b) = (a, b) := by
  unfold pair
  have h0 := unpairAux_shift (a + b) 0 b
  simp only [Nat.zero_add, Nat.zero_mul, Nat.zero_div, Nat.sub_zero] at h0
  rw [h0, unpairAux]
  have hle : b ≤ a + b := by omega
  simp only [hle, ↓reduceIte]
  have hsub : a + b - b = a := by omega
  rw [hsub]

private theorem unpair1_pair (a b : Nat) : unpair1 (pair a b) = a := by
  unfold unpair1
  rw [unpairAux_pair]

private theorem unpair2_pair (a b : Nat) : unpair2 (pair a b) = b := by
  unfold unpair2
  rw [unpairAux_pair]

private theorem pair_inj {a1 b1 a2 b2 : Nat} (h : pair a1 b1 = pair a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have h1 : unpair1 (pair a1 b1) = unpair1 (pair a2 b2) := congrArg unpair1 h
  have h2 : unpair2 (pair a1 b1) = unpair2 (pair a2 b2) := congrArg unpair2 h
  rw [unpair1_pair, unpair1_pair] at h1
  rw [unpair2_pair, unpair2_pair] at h2
  exact ⟨h1, h2⟩

private theorem pair_unpairAux :
    ∀ r s : Nat, pair (unpairAux s r).1 (unpairAux s r).2 = s * (s + 1) / 2 + r := by
  intro r
  refine Nat.strongRecOn (motive := fun r => ∀ s : Nat, pair (unpairAux s r).1 (unpairAux s r).2 = s * (s + 1) / 2 + r) r ?_
  intro r ih s
  rw [unpairAux]
  split
  · rename_i hle
    unfold pair
    have hadd : s - r + r = s := by omega
    rw [hadd]
  · rename_i hgt
    have hlt : r - (s + 1) < r := by omega
    have hrec := ih (r - (s + 1)) hlt (s + 1)
    have h12 : s + 1 + 1 = s + 2 := by omega
    rw [h12] at hrec
    have htri := tri_succ s
    omega

private theorem pair_unpair (z : Nat) : pair (unpair1 z) (unpair2 z) = z := by
  unfold unpair1 unpair2
  have h := pair_unpairAux z 0
  simp only [Nat.zero_mul, Nat.zero_div, Nat.zero_add] at h
  exact h

private theorem le_tri (n : Nat) : n ≤ n * (n + 1) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tri_succ]
    omega

private theorem le_pair_left (a b : Nat) : a ≤ pair a b := by
  unfold pair
  have h := le_tri (a + b)
  omega

private theorem le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair
  omega

/-! ### 2. Metatheory of `OracleExpr` and `EvalUse` -/

private theorem evalUse_agree {e : OracleExpr} {X Y : Nat → Nat} {x v u : Nat}
    (h : EvalUse e X x v u) (hxy : ∀ i, i < u → X i = Y i) :
    EvalUse e Y x v u := by
  induction h with
  | zero => exact EvalUse.zero
  | succ => exact EvalUse.succ
  | id => exact EvalUse.id
  | fst => exact EvalUse.fst
  | snd => exact EvalUse.snd
  | pair _ _ ih1 ih2 =>
    exact EvalUse.pair
      (ih1 (fun i hi => hxy i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (ih2 (fun i hi => hxy i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))
  | comp _ _ ih2 ih1 =>
    exact EvalUse.comp
      (ih2 (fun i hi => hxy i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))
      (ih1 (fun i hi => hxy i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
  | prec_zero h0 _ ih =>
    exact EvalUse.prec_zero h0 (ih hxy)
  | prec_succ hS _ _ ih1 ih2 =>
    exact EvalUse.prec_succ hS
      (ih1 (fun i hi => hxy i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (ih2 (fun i hi => hxy i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))
  | mu _ hle _ hu0 ihk ih0 =>
    exact EvalUse.mu
      (fun k hk => ihk k hk (fun i hi => hxy i (Nat.lt_of_lt_of_le hi (hle k hk))))
      hle
      (ih0 (fun i hi => hxy i (Nat.lt_of_lt_of_le hi hu0)))
      hu0
  | oracle =>
    have hx := hxy _ (Nat.lt_succ_self _)
    rw [hx]
    exact EvalUse.oracle

private theorem evalUse_det {e : OracleExpr} {X : Nat → Nat} {x v1 v2 u1 u2 : Nat}
    (h1 : EvalUse e X x v1 u1) (h2 : EvalUse e X x v2 u2) :
    v1 = v2 := by
  induction h1 generalizing v2 u2 with
  | zero => cases h2; rfl
  | succ => cases h2; rfl
  | id => cases h2; rfl
  | fst => cases h2; rfl
  | snd => cases h2; rfl
  | pair _ _ ih1 ih2 =>
    cases h2 with
    | pair h2a h2b => rw [ih1 h2a, ih2 h2b]
  | comp _ _ ih2 ih1 =>
    cases h2 with
    | comp h2b h2a =>
      have hv := ih2 h2b
      subst hv
      exact ih1 h2a
  | prec_zero h0 _ ih =>
    cases h2 with
    | prec_zero _ h2a => exact ih h2a
    | prec_succ hS _ _ => omega
  | prec_succ hS _ _ ih1 ih2 =>
    cases h2 with
    | prec_zero h0 _ => omega
    | prec_succ hS2 h2a h2b =>
      have hk : _ = _ := Nat.succ.inj (hS.symm.trans hS2)
      subst hk
      have hr := ih1 h2a
      subst hr
      exact ih2 h2b
  | @mu _ _ _ v1 _ _ _ _ _ _ _ _ ihk ih0 =>
    cases h2 with
    | mu h2k _ h20 _ =>
      by_cases hlt : v1 < v2
      · have hcontra := ih0 (h2k v1 hlt)
        omega
      · by_cases hgt : v2 < v1
        · have hcontra := ihk v2 hgt h20
          omega
        · omega
  | oracle => cases h2; rfl

private def substOracle : OracleExpr → OracleExpr → OracleExpr
  | OracleExpr.zero, _ => OracleExpr.zero
  | OracleExpr.succ, _ => OracleExpr.succ
  | OracleExpr.id, _ => OracleExpr.id
  | OracleExpr.fst, _ => OracleExpr.fst
  | OracleExpr.snd, _ => OracleExpr.snd
  | OracleExpr.pair e1 e2, g => OracleExpr.pair (substOracle e1 g) (substOracle e2 g)
  | OracleExpr.comp e1 e2, g => OracleExpr.comp (substOracle e1 g) (substOracle e2 g)
  | OracleExpr.prec e1 e2, g => OracleExpr.prec (substOracle e1 g) (substOracle e2 g)
  | OracleExpr.mu e, g => OracleExpr.mu (substOracle e g)
  | OracleExpr.oracle, g => g

private def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxBelow f n) (f n)

private theorem le_maxBelow (f : Nat → Nat) {n k : Nat} (hk : k < n) :
    f k ≤ maxBelow f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold maxBelow
    by_cases h : k = n
    · subst h
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private theorem evalUse_substOracle {e1 e2 : OracleExpr} {X Y : Nat → Nat} {x v u1 : Nat}
    (h : EvalUse e1 Y x v u1) (hcomp : Computes e2 X Y) :
    ∃ u : Nat, EvalUse (substOracle e1 e2) X x v u := by
  induction h with
  | zero => exact ⟨0, EvalUse.zero⟩
  | succ => exact ⟨0, EvalUse.succ⟩
  | id => exact ⟨0, EvalUse.id⟩
  | fst => exact ⟨0, EvalUse.fst⟩
  | snd => exact ⟨0, EvalUse.snd⟩
  | pair _ _ ih1 ih2 =>
    rcases ih1 hcomp with ⟨u1, hu1⟩
    rcases ih2 hcomp with ⟨u2, hu2⟩
    exact ⟨max u1 u2, EvalUse.pair hu1 hu2⟩
  | comp _ _ ih2 ih1 =>
    rcases ih2 hcomp with ⟨u2, hu2⟩
    rcases ih1 hcomp with ⟨u1, hu1⟩
    exact ⟨max u1 u2, EvalUse.comp hu2 hu1⟩
  | prec_zero h0 _ ih =>
    rcases ih hcomp with ⟨u, hu⟩
    exact ⟨u, EvalUse.prec_zero h0 hu⟩
  | prec_succ hS _ _ ih1 ih2 =>
    rcases ih1 hcomp with ⟨u1, hu1⟩
    rcases ih2 hcomp with ⟨u2, hu2⟩
    exact ⟨max u1 u2, EvalUse.prec_succ hS hu1 hu2⟩
  | @mu e _ x v _ _ r _ _ _ _ _ ihk ih0 =>
    rcases ih0 hcomp with ⟨u0', hu0'⟩
    let uf : Nat → Nat := fun k =>
      if hk : k < v then Classical.choose (ihk k hk hcomp) else 0
    let uMax : Nat := max (maxBelow uf v) u0'
    refine ⟨uMax, EvalUse.mu (r := r) (u' := uf) ?_ ?_ hu0' (Nat.le_max_right _ _)⟩
    · intro k hk
      have hspec := Classical.choose_spec (ihk k hk hcomp)
      have huf : uf k = Classical.choose (ihk k hk hcomp) := dif_pos hk
      rw [huf]
      exact hspec
    · intro k hk
      exact Nat.le_trans (le_maxBelow uf hk) (Nat.le_max_left _ _)
  | oracle =>
    exact hcomp _

private theorem computes_substOracle {e1 e2 : OracleExpr} {X Y Z : Nat → Nat}
    (h1 : Computes e1 Y Z) (h2 : Computes e2 X Y) :
    Computes (substOracle e1 e2) X Z := by
  intro n
  rcases h1 n with ⟨u1, hu1⟩
  exact evalUse_substOracle hu1 h2

private def constExpr : Nat → OracleExpr
  | 0 => OracleExpr.zero
  | n + 1 => OracleExpr.comp OracleExpr.succ (constExpr n)

private theorem evalUse_constExpr (k : Nat) (X : Nat → Nat) (x : Nat) :
    EvalUse (constExpr k) X x k 0 := by
  induction k with
  | zero => exact EvalUse.zero
  | succ k ih =>
    exact EvalUse.comp ih EvalUse.succ

private def addConstExpr : Nat → OracleExpr
  | 0 => OracleExpr.id
  | n + 1 => OracleExpr.comp OracleExpr.succ (addConstExpr n)

private theorem evalUse_addConstExpr (k : Nat) (X : Nat → Nat) (x : Nat) :
    EvalUse (addConstExpr k) X x (x + k) 0 := by
  induction k with
  | zero => exact EvalUse.id
  | succ k ih =>
    exact EvalUse.comp ih EvalUse.succ

private def fixParamExpr (e : OracleExpr) (p : Nat) : OracleExpr :=
  OracleExpr.comp e (OracleExpr.pair (constExpr p) OracleExpr.id)

private theorem computes_fixParamExpr {e : OracleExpr} {p : Nat} {X Y : Nat → Nat}
    (h : ComputesWithParam e p X Y) :
    Computes (fixParamExpr e p) X Y := by
  intro n
  rcases h n with ⟨u, hu⟩
  refine ⟨max u 0, EvalUse.comp (EvalUse.pair (evalUse_constExpr p X n) EvalUse.id) hu⟩

/-! ### 3. Preorder properties, hierarchy, and computable-copy collapse -/

private theorem medvedevStruct_refl (A : CountableStruct) : MedvedevStruct A A := by
  refine ⟨OracleExpr.oracle, fun X hX => ⟨X, hX, fun n => ⟨n + 1, EvalUse.oracle⟩⟩⟩

private theorem medvedevStruct_trans (A B C : CountableStruct)
    (hAB : MedvedevStruct A B) (hBC : MedvedevStruct B C) :
    MedvedevStruct A C := by
  rcases hAB with ⟨e1, he1⟩
  rcases hBC with ⟨e2, he2⟩
  refine ⟨substOracle e1 e2, fun X hX => ?_⟩
  rcases he2 X hX with ⟨Y, hY, hcomp2⟩
  rcases he1 Y hY with ⟨Z, hZ, hcomp1⟩
  exact ⟨Z, hZ, computes_substOracle hcomp1 hcomp2⟩

private theorem muchnikStruct_refl (A : CountableStruct) : MuchnikStruct A A := by
  intro X hX
  exact ⟨OracleExpr.oracle, X, hX, fun n => ⟨n + 1, EvalUse.oracle⟩⟩

private theorem muchnikStruct_trans (A B C : CountableStruct)
    (hAB : MuchnikStruct A B) (hBC : MuchnikStruct B C) :
    MuchnikStruct A C := by
  intro X hX
  rcases hBC X hX with ⟨e2, Y, hY, hcomp2⟩
  rcases hAB Y hY with ⟨e1, Z, hZ, hcomp1⟩
  exact ⟨substOracle e1 e2, Z, hZ, computes_substOracle hcomp1 hcomp2⟩

private theorem medvedevStruct_to_medModParams (A B : CountableStruct)
    (h : MedvedevStruct A B) : MedModParams A B := by
  rcases h with ⟨e, he⟩
  refine ⟨0, Fin.elim0, OracleExpr.comp e OracleExpr.snd, fun X f hf => ?_⟩
  rcases he X ⟨f, hf⟩ with ⟨Y, hY, hcomp⟩
  refine ⟨Y, hY, fun n => ?_⟩
  rcases hcomp n with ⟨u, hu⟩
  have hsnd : EvalUse OracleExpr.snd X (pair (encodeTuple (fun i => f.toFun (Fin.elim0 i))) n) n 0 := by
    have hrew := EvalUse.snd (X := X) (x := pair (encodeTuple (fun i => f.toFun (Fin.elim0 i))) n)
    rw [unpair2_pair] at hrew
    exact hrew
  exact ⟨max u 0, EvalUse.comp hsnd hu⟩

private theorem medModParams_to_muchnikStruct (A B : CountableStruct)
    (h : MedModParams A B) : MuchnikStruct A B := by
  rcases h with ⟨k, b, e, he⟩
  intro X hX
  rcases hX with ⟨f, hf⟩
  rcases he X f hf with ⟨Y, hY, hcomp⟩
  exact ⟨fixParamExpr e (encodeTuple (fun i => f.toFun (b i))), Y, hY,
    computes_fixParamExpr hcomp⟩

private theorem computable_copy_medvedev (A B : CountableStruct)
    (h : ∃ X, Copies A X ∧ IsComputable X) :
    MedvedevStruct A B := by
  rcases h with ⟨Y0, hY0, e0, he0⟩
  refine ⟨substOracle e0 OracleExpr.zero, fun X _ => ⟨Y0, hY0, ?_⟩⟩
  exact computes_substOracle he0 (fun _ => ⟨0, EvalUse.zero⟩)

/-! ### 4. Injective encoding of `OracleExpr` and finite-prefix utilities -/

private def encodeExpr : OracleExpr → Nat
  | OracleExpr.zero => pair 0 0
  | OracleExpr.succ => pair 1 0
  | OracleExpr.id => pair 2 0
  | OracleExpr.fst => pair 3 0
  | OracleExpr.snd => pair 4 0
  | OracleExpr.oracle => pair 5 0
  | OracleExpr.pair e1 e2 => pair 6 (pair (encodeExpr e1) (encodeExpr e2))
  | OracleExpr.comp e1 e2 => pair 7 (pair (encodeExpr e1) (encodeExpr e2))
  | OracleExpr.prec e1 e2 => pair 8 (pair (encodeExpr e1) (encodeExpr e2))
  | OracleExpr.mu e => pair 9 (encodeExpr e)

private theorem encodeExpr_inj {e1 e2 : OracleExpr} (h : encodeExpr e1 = encodeExpr e2) :
    e1 = e2 := by
  induction e1 generalizing e2 with
  | zero =>
    cases e2 <;> first | rfl | (simp only [encodeExpr] at h; have hp := pair_inj h; omega)
  | succ =>
    cases e2 <;> first | rfl | (simp only [encodeExpr] at h; have hp := pair_inj h; omega)
  | id =>
    cases e2 <;> first | rfl | (simp only [encodeExpr] at h; have hp := pair_inj h; omega)
  | fst =>
    cases e2 <;> first | rfl | (simp only [encodeExpr] at h; have hp := pair_inj h; omega)
  | snd =>
    cases e2 <;> first | rfl | (simp only [encodeExpr] at h; have hp := pair_inj h; omega)
  | oracle =>
    cases e2 <;> first | rfl | (simp only [encodeExpr] at h; have hp := pair_inj h; omega)
  | pair a1 b1 iha ihb =>
    cases e2 with
    | pair a2 b2 =>
      simp only [encodeExpr] at h
      have hp := pair_inj h
      have hp2 := pair_inj hp.2
      rw [iha hp2.1, ihb hp2.2]
    | _ => simp only [encodeExpr] at h; have hp := pair_inj h; omega
  | comp a1 b1 iha ihb =>
    cases e2 with
    | comp a2 b2 =>
      simp only [encodeExpr] at h
      have hp := pair_inj h
      have hp2 := pair_inj hp.2
      rw [iha hp2.1, ihb hp2.2]
    | _ => simp only [encodeExpr] at h; have hp := pair_inj h; omega
  | prec a1 b1 iha ihb =>
    cases e2 with
    | prec a2 b2 =>
      simp only [encodeExpr] at h
      have hp := pair_inj h
      have hp2 := pair_inj hp.2
      rw [iha hp2.1, ihb hp2.2]
    | _ => simp only [encodeExpr] at h; have hp := pair_inj h; omega
  | mu a1 iha =>
    cases e2 with
    | mu a2 =>
      simp only [encodeExpr] at h
      have hp := pair_inj h
      rw [iha hp.2]
    | _ => simp only [encodeExpr] at h; have hp := pair_inj h; omega

private def pad (w : List Nat) (i : Nat) : Nat :=
  w.getD i 0

private def isBoolList (w : List Nat) : Prop :=
  ∀ i, i < w.length → w.getD i 0 = 0 ∨ w.getD i 0 = 1

private def prefixOf (X : Nat → Nat) (u : Nat) : List Nat :=
  (List.range u).map X

private theorem prefixOf_length (X : Nat → Nat) (u : Nat) :
    (prefixOf X u).length = u := by
  simp [prefixOf]

private theorem pad_prefixOf (X : Nat → Nat) (u i : Nat) (hi : i < u) :
    pad (prefixOf X u) i = X i := by
  unfold pad prefixOf
  simp [List.getD, hi]

private theorem isBoolList_prefixOf {X : Nat → Nat} (hX : ∀ i, X i = 0 ∨ X i = 1) (u : Nat) :
    isBoolList (prefixOf X u) := by
  intro i hi
  rw [prefixOf_length] at hi
  have hget := pad_prefixOf X u i hi
  unfold pad at hget
  rw [hget]
  exact hX i

/-! ### 5. Non-computable set and structure separation (`MedModParams` vs `MedvedevStruct`) -/

private noncomputable def diagS (n : Nat) : Bool :=
  if ∃ (e : OracleExpr) (w : List Nat) (u : Nat),
      encodeExpr e = n ∧ isBoolList w ∧ u ≤ w.length ∧ EvalUse e (pad w) (pair n 0) 1 u
  then false else true

private theorem diagS_noncomputable :
    ¬ IsComputable (fun n => if diagS n then 1 else 0) := by
  rintro ⟨e, he⟩
  let e0 : OracleExpr := substOracle e OracleExpr.zero
  let e' : OracleExpr := OracleExpr.comp e0 OracleExpr.fst
  have he' : ∀ (X : Nat → Nat) (n : Nat),
      ∃ u : Nat, EvalUse e' X (pair n 0) (if diagS n then 1 else 0) u := by
    intro X n
    have h0 : Computes e0 X (fun m => if diagS m then 1 else 0) :=
      computes_substOracle he (fun _ => ⟨0, EvalUse.zero⟩)
    rcases h0 n with ⟨u, hu⟩
    have hfst : EvalUse OracleExpr.fst X (pair n 0) n 0 := by
      have h := EvalUse.fst (X := X) (x := pair n 0)
      rw [unpair1_pair] at h
      exact h
    exact ⟨max u 0, EvalUse.comp hfst hu⟩
  let n : Nat := encodeExpr e'
  by_cases hcond : ∃ (e1 : OracleExpr) (w : List Nat) (u : Nat),
      encodeExpr e1 = n ∧ isBoolList w ∧ u ≤ w.length ∧ EvalUse e1 (pad w) (pair n 0) 1 u
  · have hSn : diagS n = false := by unfold diagS; exact if_pos hcond
    rcases hcond with ⟨e1, w, u1, henc, _, _, hev1⟩
    have heq : e1 = e' := encodeExpr_inj henc
    subst e1
    rcases he' (pad w) n with ⟨u2, hev2⟩
    simp only [hSn, Bool.false_eq_true, ↓reduceIte] at hev2
    have hdet := evalUse_det hev1 hev2
    omega
  · have hSn : diagS n = true := by unfold diagS; exact if_neg hcond
    rcases he' (fun _ => 0) n with ⟨u, hev⟩
    simp only [hSn, ↓reduceIte] at hev
    let w : List Nat := prefixOf (fun _ => 0) u
    have hwlen : u ≤ w.length := by rw [prefixOf_length]; exact Nat.le_refl _
    have hwbool : isBoolList w := isBoolList_prefixOf (fun _ => Or.inl rfl) u
    have hevw : EvalUse e' (pad w) (pair n 0) 1 u :=
      evalUse_agree hev (fun i hi => (pad_prefixOf (fun _ => 0) u i hi).symm)
    exact hcond ⟨e', w, u, rfl, hwbool, hwlen, hevw⟩

private def idBij {α : Type} : Bij α α where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

private def compBij {α β γ : Type} (f : Bij α β) (g : Bij β γ) : Bij α γ where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]

private def swapNat (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private theorem swapNat_invol (a b x : Nat) : swapNat a b (swapNat a b x) = x := by
  unfold swapNat
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : b = x
    · subst hab; simp
    · simp [hab]
  · by_cases hxb : x = b
    · subst hxb
      simp [hxa]
    · simp [hxa, hxb]

private def swapBij (a b : Nat) : Bij Nat Nat where
  toFun := swapNat a b
  invFun := swapNat a b
  left_inv := swapNat_invol a b
  right_inv := swapNat_invol a b

private theorem exists_bij_agree {α : Type} (f0 : Bij α Nat) (target : Nat → α)
    (hinj : ∀ x y, target x = target y → x = y) :
    ∀ m : Nat, ∃ g : Bij α Nat, ∀ x, x < m → g.invFun x = target x := by
  intro m
  induction m with
  | zero =>
    exact ⟨f0, fun _ hx => by omega⟩
  | succ m ih =>
    rcases ih with ⟨g, hg⟩
    let j : Nat := g.toFun (target m)
    have hjm : ¬ (j < m) := by
      intro hlt
      have h1 : g.invFun j = target j := hg j hlt
      have h2 : g.invFun j = target m := g.left_inv (target m)
      have hm := hinj m j (h2.symm.trans h1)
      omega
    refine ⟨compBij g (swapBij m j), fun x hx => ?_⟩
    show g.invFun (swapNat m j x) = target x
    by_cases hxm : x = m
    · subst hxm
      simp only [swapNat, ↓reduceIte]
      exact g.left_inv (target x)
    · have hxj : x ≠ j := by omega
      simp only [swapNat, hxm, hxj, ↓reduceIte]
      exact hg x (by omega)

private def encodeListBool : List Bool → Nat
  | [] => 0
  | false :: t => 2 * encodeListBool t + 1
  | true :: t => 2 * encodeListBool t + 2

private def decodeListBool : Nat → List Bool
  | 0 => []
  | n + 1 =>
    if n % 2 = 0 then false :: decodeListBool (n / 2)
    else true :: decodeListBool (n / 2)
termination_by n => n
decreasing_by all_goals omega

private theorem decode_encodeListBool (l : List Bool) :
    decodeListBool (encodeListBool l) = l := by
  induction l with
  | nil => rw [encodeListBool, decodeListBool]
  | cons b t ih =>
    cases b
    · simp only [encodeListBool]
      rw [decodeListBool]
      have hmod : (2 * encodeListBool t) % 2 = 0 := by omega
      have hdiv : (2 * encodeListBool t) / 2 = encodeListBool t := by omega
      simp only [hmod, ↓reduceIte, hdiv, ih]
    · simp only [encodeListBool]
      have hrew : 2 * encodeListBool t + 2 = (2 * encodeListBool t + 1) + 1 := by omega
      rw [hrew, decodeListBool]
      have hmod : ¬ ((2 * encodeListBool t + 1) % 2 = 0) := by omega
      have hdiv : (2 * encodeListBool t + 1) / 2 = encodeListBool t := by omega
      simp only [hmod, ↓reduceIte, hdiv, ih]

private theorem encode_decodeListBool :
    ∀ n : Nat, encodeListBool (decodeListBool n) = n := by
  intro n
  refine Nat.strongRecOn (motive := fun n => encodeListBool (decodeListBool n) = n) n ?_
  intro n ih
  cases n with
  | zero => rw [decodeListBool, encodeListBool]
  | succ m =>
    rw [decodeListBool]
    split
    · rename_i hmod
      simp only [encodeListBool]
      have hrec := ih (m / 2) (by omega)
      rw [hrec]
      omega
    · rename_i hmod
      simp only [encodeListBool]
      have hrec := ih (m / 2) (by omega)
      rw [hrec]
      omega

private def bijListBool : Bij (List Bool) Nat where
  toFun := encodeListBool
  invFun := decodeListBool
  left_inv := decode_encodeListBool
  right_inv := encode_decodeListBool

private def bijProd {α β : Type} (f : Bij α Nat) (g : Bij β Nat) : Bij (α × β) Nat where
  toFun p := pair (f.toFun p.1) (g.toFun p.2)
  invFun z := (f.invFun (unpair1 z), g.invFun (unpair2 z))
  left_inv p := by
    cases p with
    | mk a b => simp [unpair1_pair, unpair2_pair, f.left_inv, g.left_inv]
  right_inv z := by
    simp [f.right_inv, g.right_inv, pair_unpair]

private def bijOption {α : Type} (f : Bij α Nat) : Bij (Option α) Nat where
  toFun
    | none => 0
    | some a => f.toFun a + 1
  invFun
    | 0 => none
    | n + 1 => some (f.invFun n)
  left_inv o := by
    cases o with
    | none => rfl
    | some a => simp [f.left_inv]
  right_inv n := by
    cases n with
    | zero => rfl
    | succ m => simp [f.right_inv]

private noncomputable def structA : CountableStruct where
  Dom := Nat
  pred n _ := diagS n
  enum := idBij

private noncomputable def structB : CountableStruct where
  Dom := Option (List Bool × Nat)
  pred n
    | none => diagS n
    | some (σ, _) => σ.getD n false
  enum := bijOption (bijProd bijListBool idBij)

private theorem structB_patch_copy {w : List Nat} (hw : isBoolList w) :
    ∃ X : Nat → Nat, Copies structB X ∧ ∀ i, i < w.length → X i = pad w i := by
  let u : Nat := w.length
  let target : Nat → structB.Dom := fun x =>
    some ((List.range u).map (fun n => w.getD (pair n x) 0 == 1), x)
  have hinj : ∀ x y, target x = target y → x = y := by
    intro x y h
    have h2 := Option.some.inj h
    exact (Prod.mk.inj h2).2
  rcases exists_bij_agree structB.enum target hinj u with ⟨g, hg⟩
  let X : Nat → Nat := fun z =>
    if structB.pred (unpair1 z) (g.invFun (unpair2 z)) then 1 else 0
  refine ⟨X, ⟨g, fun n x => ?_⟩, ?_⟩
  · show (if structB.pred (unpair1 (pair n x)) (g.invFun (unpair2 (pair n x))) then 1 else 0) =
      if structB.pred n (g.invFun x) then 1 else 0
    rw [unpair1_pair, unpair2_pair]
  · intro i hi
    have hpu := pair_unpair i
    have hn_le : unpair1 i ≤ i := by
      have h := le_pair_left (unpair1 i) (unpair2 i)
      rw [hpu] at h
      exact h
    have hx_le : unpair2 i ≤ i := by
      have h := le_pair_right (unpair1 i) (unpair2 i)
      rw [hpu] at h
      exact h
    have hn : unpair1 i < u := Nat.lt_of_le_of_lt hn_le hi
    have hx : unpair2 i < u := Nat.lt_of_le_of_lt hx_le hi
    show (if structB.pred (unpair1 i) (g.invFun (unpair2 i)) then 1 else 0) = pad w i
    rw [hg (unpair2 i) hx]
    have hpred :
        structB.pred (unpair1 i) (target (unpair2 i)) = (w.getD i 0 == 1) := by
      show ((List.range u).map (fun n => w.getD (pair n (unpair2 i)) 0 == 1)).getD (unpair1 i) false =
        (w.getD i 0 == 1)
      simp [List.getD, hn, hpu]
    rw [hpred]
    rcases hw i hi with h0 | h1
    · unfold pad; rw [h0]; rfl
    · unfold pad; rw [h1]; rfl

private theorem structA_medModParams_structB : MedModParams structA structB := by
  let e : OracleExpr :=
    OracleExpr.comp OracleExpr.oracle
      (OracleExpr.pair (OracleExpr.comp OracleExpr.fst OracleExpr.snd)
        (OracleExpr.comp OracleExpr.fst OracleExpr.fst))
  refine ⟨1, fun _ => none, e, fun X f hf => ?_⟩
  let Y : Nat → Nat := fun z => if diagS (unpair1 z) then 1 else 0
  refine ⟨Y, ⟨idBij, fun n x => ?_⟩, fun z => ?_⟩
  · show (if diagS (unpair1 (pair n x)) then 1 else 0) = if diagS n then 1 else 0
    rw [unpair1_pair]
  · let p : Nat := f.toFun none
    have hpar : encodeTuple (fun _ : Fin 1 => f.toFun none) = pair p 0 := rfl
    rw [hpar]
    have h1 : EvalUse (OracleExpr.comp OracleExpr.fst OracleExpr.snd) X (pair (pair p 0) z) (unpair1 z) 0 := by
      have hs := EvalUse.snd (X := X) (x := pair (pair p 0) z)
      rw [unpair2_pair] at hs
      exact EvalUse.comp hs EvalUse.fst
    have h2 : EvalUse (OracleExpr.comp OracleExpr.fst OracleExpr.fst) X (pair (pair p 0) z) p 0 := by
      have hf1 := EvalUse.fst (X := X) (x := pair (pair p 0) z)
      rw [unpair1_pair] at hf1
      have hf2 := EvalUse.fst (X := X) (x := pair p 0)
      rw [unpair1_pair] at hf2
      exact EvalUse.comp hf1 hf2
    have hor : EvalUse OracleExpr.oracle X (pair (unpair1 z) p) (Y z) (pair (unpair1 z) p + 1) := by
      have hcopy := hf (unpair1 z) p
      have hinv : f.invFun p = none := f.left_inv none
      rw [hinv] at hcopy
      have hval : X (pair (unpair1 z) p) = Y z := hcopy
      rw [← hval]
      exact EvalUse.oracle
    exact ⟨max (pair (unpair1 z) p + 1) (max 0 0), EvalUse.comp (EvalUse.pair h1 h2) hor⟩

private theorem structA_not_medvedev_structB : ¬ MedvedevStruct structA structB := by
  rintro ⟨e, he⟩
  let n : Nat := encodeExpr e
  by_cases hcond : ∃ (e1 : OracleExpr) (w : List Nat) (u : Nat),
      encodeExpr e1 = n ∧ isBoolList w ∧ u ≤ w.length ∧ EvalUse e1 (pad w) (pair n 0) 1 u
  · have hSn : diagS n = false := by unfold diagS; exact if_pos hcond
    rcases hcond with ⟨e1, w, u1, henc, hw, huw, hev1⟩
    have heq : e1 = e := encodeExpr_inj henc
    subst e1
    rcases structB_patch_copy hw with ⟨X, hXcopy, hXagree⟩
    rcases he X hXcopy with ⟨Y, ⟨_, hfY⟩, hcomp⟩
    rcases hcomp (pair n 0) with ⟨u2, hev2⟩
    have hYn : Y (pair n 0) = 0 := by
      have h := hfY n 0
      rw [h]
      show (if diagS n then 1 else 0) = 0
      rw [hSn]
      rfl
    rw [hYn] at hev2
    have hev1' : EvalUse e X (pair n 0) 1 u1 :=
      evalUse_agree hev1 (fun i hi => (hXagree i (Nat.lt_of_lt_of_le hi huw)).symm)
    have hdet := evalUse_det hev1' hev2
    omega
  · have hSn : diagS n = true := by unfold diagS; exact if_neg hcond
    let X0 : Nat → Nat := fun z =>
      if structB.pred (unpair1 z) (structB.enum.invFun (unpair2 z)) then 1 else 0
    have hX0copy : Copies structB X0 := by
      refine ⟨structB.enum, fun m x => ?_⟩
      show (if structB.pred (unpair1 (pair m x)) (structB.enum.invFun (unpair2 (pair m x))) then 1 else 0) =
        if structB.pred m (structB.enum.invFun x) then 1 else 0
      rw [unpair1_pair, unpair2_pair]
    have hX0bool : ∀ i, X0 i = 0 ∨ X0 i = 1 := by
      intro i
      show (if structB.pred (unpair1 i) (structB.enum.invFun (unpair2 i)) then 1 else 0) = 0 ∨
        (if structB.pred (unpair1 i) (structB.enum.invFun (unpair2 i)) then 1 else 0) = 1
      cases structB.pred (unpair1 i) (structB.enum.invFun (unpair2 i))
      · left; rfl
      · right; rfl
    rcases he X0 hX0copy with ⟨Y, ⟨_, hfY⟩, hcomp⟩
    rcases hcomp (pair n 0) with ⟨u, hev⟩
    have hYn : Y (pair n 0) = 1 := by
      have h := hfY n 0
      rw [h]
      show (if diagS n then 1 else 0) = 1
      rw [hSn]
      rfl
    rw [hYn] at hev
    let w : List Nat := prefixOf X0 u
    have hwlen : u ≤ w.length := by rw [prefixOf_length]; exact Nat.le_refl _
    have hwbool : isBoolList w := isBoolList_prefixOf hX0bool u
    have hevw : EvalUse e (pad w) (pair n 0) 1 u :=
      evalUse_agree hev (fun i hi => (pad_prefixOf X0 u i hi).symm)
    exact hcond ⟨e, w, u, rfl, hwbool, hwlen, hevw⟩

/-! ### 6. Mass problem separation (`MuchnikMass` vs `MedvedevMass`) -/

private noncomputable def diagMass (n : Nat) : Bool :=
  if ∃ (e : OracleExpr) (w : List Nat) (u : Nat),
      encodeExpr e = n ∧ u ≤ w.length ∧ EvalUse e (pad w) n 1 u
  then false else true

private noncomputable def baseY (n : Nat) : Nat :=
  if diagMass n then 1 else 0

private def shiftConcat (σ : List Nat) (X : Nat → Nat) (i : Nat) : Nat :=
  if i < σ.length then σ.getD i 0 else X (i - σ.length)

private def massP (Y : Nat → Nat) : Prop :=
  Y = baseY

private def massQ (X : Nat → Nat) : Prop :=
  ∃ σ : List Nat, X = shiftConcat σ baseY

private theorem mass_separation :
    (∃ X, massP X) ∧ (∃ Y, massQ Y) ∧ MuchnikMass massP massQ ∧ ¬ MedvedevMass massP massQ := by
  refine ⟨⟨baseY, rfl⟩, ⟨baseY, [], funext fun i => by simp [shiftConcat]⟩, ?_, ?_⟩
  · intro X hX
    rcases hX with ⟨σ, rfl⟩
    refine ⟨OracleExpr.comp OracleExpr.oracle (addConstExpr σ.length), baseY, rfl, fun n => ?_⟩
    have hadd := evalUse_addConstExpr σ.length (shiftConcat σ baseY) n
    have hor : EvalUse OracleExpr.oracle (shiftConcat σ baseY) (n + σ.length) (baseY n) (n + σ.length + 1) := by
      have hval : shiftConcat σ baseY (n + σ.length) = baseY n := by
        unfold shiftConcat
        have hlt : ¬ (n + σ.length < σ.length) := by omega
        have hsub : n + σ.length - σ.length = n := by omega
        simp only [hlt, ↓reduceIte, hsub]
      rw [← hval]
      exact EvalUse.oracle
    exact ⟨max (n + σ.length + 1) 0, EvalUse.comp hadd hor⟩
  · rintro ⟨e, he⟩
    let n : Nat := encodeExpr e
    by_cases hcond : ∃ (e1 : OracleExpr) (w : List Nat) (u : Nat),
        encodeExpr e1 = n ∧ u ≤ w.length ∧ EvalUse e1 (pad w) n 1 u
    · have hDn : diagMass n = false := by unfold diagMass; exact if_pos hcond
      rcases hcond with ⟨e1, w, u1, henc, huw, hev1⟩
      have heq : e1 = e := encodeExpr_inj henc
      subst e1
      rcases he (shiftConcat w baseY) ⟨w, rfl⟩ with ⟨Y, hY, hcomp⟩
      rw [massP] at hY
      subst hY
      rcases hcomp n with ⟨u2, hev2⟩
      have hbn : baseY n = 0 := by unfold baseY; rw [hDn]; rfl
      rw [hbn] at hev2
      have hev1' : EvalUse e (shiftConcat w baseY) n 1 u1 := by
        refine evalUse_agree hev1 (fun i hi => ?_)
        have hiw : i < w.length := Nat.lt_of_lt_of_le hi huw
        unfold pad shiftConcat
        simp only [hiw, ↓reduceIte]
      have hdet := evalUse_det hev1' hev2
      omega
    · have hDn : diagMass n = true := by unfold diagMass; exact if_neg hcond
      have hQbase : massQ baseY := ⟨[], funext fun i => by simp [shiftConcat]⟩
      rcases he baseY hQbase with ⟨Y, hY, hcomp⟩
      rw [massP] at hY
      subst hY
      rcases hcomp n with ⟨u, hev⟩
      have hbn : baseY n = 1 := by unfold baseY; rw [hDn]; rfl
      rw [hbn] at hev
      let w : List Nat := prefixOf baseY u
      have hwlen : u ≤ w.length := by rw [prefixOf_length]; exact Nat.le_refl _
      have hevw : EvalUse e (pad w) n 1 u :=
        evalUse_agree hev (fun i hi => (pad_prefixOf baseY u i hi).symm)
      exact hcond ⟨e, w, u, rfl, hwlen, hevw⟩

end OMA.P_mo_288209

theorem OMA.solution : type_of% @OMA.S_mo_288209.main := by
  exact ⟨⟨OMA.P_mo_288209.medvedevStruct_refl,
          OMA.P_mo_288209.medvedevStruct_trans,
          OMA.P_mo_288209.muchnikStruct_refl,
          OMA.P_mo_288209.muchnikStruct_trans,
          OMA.P_mo_288209.medvedevStruct_to_medModParams,
          OMA.P_mo_288209.medModParams_to_muchnikStruct⟩,
         OMA.P_mo_288209.computable_copy_medvedev,
         ⟨OMA.P_mo_288209.diagS, OMA.P_mo_288209.diagS_noncomputable⟩,
         ⟨OMA.P_mo_288209.structA, OMA.P_mo_288209.structB,
          OMA.P_mo_288209.structA_medModParams_structB,
          OMA.P_mo_288209.structA_not_medvedev_structB⟩,
         ⟨OMA.P_mo_288209.massP, OMA.P_mo_288209.massQ,
          OMA.P_mo_288209.mass_separation⟩⟩
