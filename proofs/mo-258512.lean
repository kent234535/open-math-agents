import OMAStatements.S_mo_258512
import Mathlib

/-!
# Proof of OMA.S_mo_258512.main

Characterizes admissibility (`nilpotentWords` and one-dimensional `sparseSocle`) of a
quantum complete intersection with additional higher permutation relations `R`:
1. `(←)` Assuming `covered pairs` and `∀ r ∈ R, fits s r`:
   - Any permutation of a word rescales `eval (sparseGen m s R pairs)` by the ratio of
     `QuantumNormalize.coeff s` values, making every relation `r ∈ R` a consequence of
     `SparseRel.swap`.
   - Every word of length `≥ 1 + ∑ i, m i` hits a power `x_i^(m i + 1) = 0`, establishing
     `nilpotentWords` and spanning `SparseQ` by bounded canonical monomials `mono d` (`d ≤ m`).
   - An explicit representation `mkRep` on `((Fin n → ℕ) → K)` establishes linear independence of
     `{mono d | d ≤ m}` and proves `sparseSocle = K • mono m`, hence `finrank K sparseSocle = 1`.
2. `(→)` Assuming `nilpotentWords` and `finrank K sparseSocle = 1`:
   - If some `{i, j} ∉ pairs`, a two-letter representation into `End_K (ℕ → K)` killing all
     other letters sends alternating `(x_i x_j)^L` to nonzero shifts, contradicting
     `nilpotentWords`.
   - Given `covered pairs`, if some `r₀ ∈ R` fails `fits s r₀`, a filtered representation killing
     all upward-closed bad monomials keeps `{mono d_S | S maximal good}` linearly independent in
     `sparseSocle`, while at least two distinct maximal good subsets exist because `length ≥ 3`,
     yielding `2 ≤ finrank K sparseSocle`, contradiction.
-/

namespace OMA.P_mo_258512

open Finset OMA.S_mo_258512 OMA.S_mo_258512.QuantumNormalize OMA.S_mo_258512.QuantumExterior

private lemma eval_nil {ι A : Type*} [Ring A] (g : ι → A) : eval g [] = 1 := rfl

private lemma eval_cons {ι A : Type*} [Ring A] (g : ι → A) (i : ι) (w : List ι) :
    eval g (i :: w) = g i * eval g w := by
  simp [eval]

private lemma eval_append {ι A : Type*} [Ring A] (g : ι → A) (w₁ w₂ : List ι) :
    eval g (w₁ ++ w₂) = eval g w₁ * eval g w₂ := by
  simp [eval]

private lemma eval_replicate {ι A : Type*} [Ring A] (g : ι → A) (k : ℕ) (i : ι) :
    eval g (List.replicate k i) = (g i) ^ k := by
  simp [eval]

private lemma eval_eq_zero_of_mem_eq_zero {ι A : Type*} [Ring A] (g : ι → A)
    {w : List ι} {a : ι} (ha : a ∈ w) (hz : g a = 0) : eval g w = 0 := by
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    rw [eval_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · rw [hz, zero_mul]
    · rw [ih hxs, mul_zero]

private lemma weight_perm {ι K : Type*} [Field K] (s : ι → ι → Kˣ) (i : ι) {w₁ w₂ : List ι}
    (hp : w₁.Perm w₂) : weight s i w₁ = weight s i w₂ :=
  (hp.map (s i)).prod_eq

private lemma eval_perm_gen {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (s : Fin n → Fin n → Kˣ) (g : Fin n → A)
    (hswap : ∀ i j : Fin n, i ≠ j → ((s j i : Kˣ) : K) • (g i * g j) =
      ((s i j : Kˣ) : K) • (g j * g i))
    {w₁ w₂ : List (Fin n)} (hp : w₁.Perm w₂) :
    ((coeff s w₂ : Kˣ) : K) • eval g w₁ = ((coeff s w₁ : Kˣ) : K) • eval g w₂ := by
  induction hp with
  | nil => rfl
  | @cons x l₁ l₂ hp ih =>
    have hw : weight s x l₁ = weight s x l₂ := weight_perm s x hp
    simp only [coeff, eval_cons, Units.val_mul, mul_smul, hw]
    rw [← mul_smul_comm (coeff s l₂ : K), ih, mul_smul_comm (coeff s l₁ : K)]
  | @swap x y l =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hrel := hswap y x (Ne.symm hxy)
      let c : Kˣ := weight s x l * weight s y l * coeff s l
      have hLHS : coeff s (x :: y :: l) = c * s x y := by simp [c, coeff, weight]; ac_rfl
      have hRHS : coeff s (y :: x :: l) = c * s y x := by simp [c, coeff, weight]; ac_rfl
      rw [hLHS, hRHS]
      rw [Units.val_mul, Units.val_mul, mul_smul, mul_smul]
      rw [eval_cons, eval_cons, ← mul_assoc (g y), ← smul_mul_assoc, hrel]
      rw [smul_mul_assoc, mul_assoc (g x), ← eval_cons, ← eval_cons]
      simp only [c, Units.val_mul, mul_smul]
  | @trans l₁ l₂ l₃ hp₁₂ hp₂₃ ih₁₂ ih₂₃ =>
    have h1 := congrArg (fun z => ((coeff s l₃ : Kˣ) : K) • z) ih₁₂
    have h2 := congrArg (fun z => ((coeff s l₁ : Kˣ) : K) • z) ih₂₃
    rw [smul_comm ((coeff s l₃ : Kˣ) : K) ((coeff s l₂ : Kˣ) : K)] at h1
    rw [smul_comm ((coeff s l₁ : Kˣ) : K) ((coeff s l₃ : Kˣ) : K)] at h2
    have h12 := h1.trans h2
    rw [smul_comm ((coeff s l₁ : Kˣ) : K) ((coeff s l₂ : Kˣ) : K)] at h12
    have hinv := congrArg (fun z => (((coeff s l₂)⁻¹ : Kˣ) : K) • z) h12
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hinv

private lemma sparseGen_swap {K : Type*} [Field K] {n : ℕ} (m : Exp n)
    (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (hcov : covered pairs) (i j : Fin n) (hij : i ≠ j) :
    ((s j i : Kˣ) : K) • (sparseGen m s R pairs i * sparseGen m s R pairs j) =
      ((s i j : Kˣ) : K) • (sparseGen m s R pairs j * sparseGen m s R pairs i) := by
  have hrel := RingQuot.mkAlgHom_rel K (SparseRel.swap (m := m) (s := s) (R := R)
    (pairs := pairs) i j hij (hcov i j hij))
  simpa [sparseGen, map_smul, map_mul] using hrel

private lemma sparseGen_pow {K : Type*} [Field K] {n : ℕ} (m : Exp n)
    (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (i : Fin n) : (sparseGen m s R pairs i) ^ (m i + 1) = 0 := by
  have hrel := RingQuot.mkAlgHom_rel K (SparseRel.power (m := m) (s := s) (R := R)
    (pairs := pairs) i)
  simpa [sparseGen, map_pow, map_zero] using hrel

private def wordAux {n : ℕ} (d : Fin n → ℕ) : List (Fin n) → List (Fin n)
  | [] => []
  | i :: l => List.replicate (d i) i ++ wordAux d l

private lemma count_wordAux {n : ℕ} (d : Fin n → ℕ) {l : List (Fin n)} (hn : l.Nodup)
    (j : Fin n) : (wordAux d l).count j = if j ∈ l then d j else 0 := by
  induction l with
  | nil => simp [wordAux]
  | cons i l ih =>
    rcases List.nodup_cons.mp hn with ⟨hi, hnl⟩
    simp only [wordAux, List.count_append, List.count_replicate, ih hnl, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp [hi]
    · simp [hji, beq_false_of_ne (Ne.symm hji)]

private def wordOf {n : ℕ} (d : Fin n → ℕ) : List (Fin n) :=
  wordAux d (List.finRange n)

private lemma count_wordOf {n : ℕ} (d : Fin n → ℕ) (j : Fin n) :
    (wordOf d).count j = d j := by
  rw [wordOf, count_wordAux d (List.nodup_finRange n) j, if_pos (List.mem_finRange j)]

private lemma length_wordOf {n : ℕ} (d : Fin n → ℕ) :
    (wordOf d).length = ∑ i : Fin n, d i := by
  have h1 : ∀ l : List (Fin n), (wordAux d l).length = (l.map d).sum := by
    intro l
    induction l with
    | nil => simp [wordAux]
    | cons i l ih => simp [wordAux, ih]
  rw [wordOf, h1 (List.finRange n), ← Fin.sum_univ_def]

private noncomputable def mono {K : Type*} [Field K] {n : ℕ} (m : Exp n)
    (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (d : Fin n → ℕ) : SparseQ m s R pairs :=
  eval (sparseGen m s R pairs) (wordOf d)

private lemma eval_eq_zero_of_exists_gt {K : Type*} [Field K] {n : ℕ} (m : Exp n)
    (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (hcov : covered pairs) (w : List (Fin n)) (i : Fin n) (hi : m i + 1 ≤ w.count i) :
    eval (sparseGen m s R pairs) w = 0 := by
  let rest : List (Fin n) := wordOf (fun j => w.count j - if j = i then m i + 1 else 0)
  let w' : List (Fin n) := List.replicate (m i + 1) i ++ rest
  have hp : w.Perm w' := by
    rw [List.perm_iff_count]
    intro j
    simp only [w', rest, List.count_append, List.count_replicate, count_wordOf]
    by_cases hj : j = i
    · subst hj
      simp
      omega
    · simp [hj]
      omega
  have hperm := eval_perm_gen s (sparseGen m s R pairs) (sparseGen_swap m s R pairs hcov) hp
  have hw' : eval (sparseGen m s R pairs) w' = 0 := by
    simp [w', eval_append, eval_replicate, sparseGen_pow]
  rw [hw', smul_zero] at hperm
  exact smul_eq_zero.mp hperm |>.resolve_left (Units.ne_zero _)

private lemma eval_eq_zero_of_long {K : Type*} [Field K] {n : ℕ} (m : Exp n)
    (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (hcov : covered pairs) (w : List (Fin n)) (hw : 1 + ∑ i : Fin n, m i ≤ w.length) :
    eval (sparseGen m s R pairs) w = 0 := by
  have hsum : w.length = ∑ i : Fin n, w.count i := by
    have hperm : w.Perm (wordOf (fun i => w.count i)) := by
      rw [List.perm_iff_count]
      intro j
      rw [count_wordOf]
    rw [hperm.length_eq, length_wordOf]
  by_contra hnz
  have hle : ∀ i : Fin n, w.count i ≤ m i := by
    intro i
    by_contra hgt
    push Not at hgt
    exact hnz (eval_eq_zero_of_exists_gt m s R pairs hcov w i hgt)
  have hle_sum : (∑ i : Fin n, w.count i) ≤ ∑ i : Fin n, m i :=
    Finset.sum_le_sum fun i _ => hle i
  omega

private noncomputable def bumpCoeff {K : Type*} [Field K] {n : ℕ}
    (s : Fin n → Fin n → Kˣ) (i : Fin n) (e : Fin n → ℕ) : K :=
  ∏ k ∈ Finset.univ.filter (· < i), (((s i k)⁻¹ * s k i : Kˣ) : K) ^ (e k)

private noncomputable def opFun {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (i : Fin n) : Module.End K ((Fin n → ℕ) → K) where
  toFun f e :=
    if e i < m i ∧ ¬ Bad (Function.update e i (e i + 1)) then
      bumpCoeff s i e * f (Function.update e i (e i + 1))
    else 0
  map_add' f g := by
    ext e
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma opFun_apply {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (i : Fin n) (f : (Fin n → ℕ) → K) (e : Fin n → ℕ) :
    (opFun m s Bad i f) e =
      if e i < m i ∧ ¬ Bad (Function.update e i (e i + 1)) then
        bumpCoeff s i e * f (Function.update e i (e i + 1))
      else 0 := rfl

private lemma bumpCoeff_update_gt {K : Type*} [Field K] {n : ℕ}
    (s : Fin n → Fin n → Kˣ) {i j : Fin n} (hij : i < j) (e : Fin n → ℕ) :
    bumpCoeff s i (Function.update e j (e j + 1)) = bumpCoeff s i e := by
  refine Finset.prod_congr rfl fun k hk => ?_
  have hki : k < i := (Finset.mem_filter.mp hk).2
  have hkj : k ≠ j := ne_of_lt (hki.trans hij)
  rw [Function.update_of_ne hkj]

private lemma bumpCoeff_update_lt {K : Type*} [Field K] {n : ℕ}
    (s : Fin n → Fin n → Kˣ) {i j : Fin n} (hij : i < j) (e : Fin n → ℕ) :
    bumpCoeff s j (Function.update e i (e i + 1)) =
      (((s j i)⁻¹ * s i j : Kˣ) : K) * bumpCoeff s j e := by
  have hi_mem : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  rw [bumpCoeff, bumpCoeff, ← Finset.mul_prod_erase _ _ hi_mem,
    ← Finset.mul_prod_erase _ _ hi_mem]
  have hprod :
      (∏ k ∈ (Finset.univ.filter (· < j)).erase i,
          (((s j k)⁻¹ * s k j : Kˣ) : K) ^ Function.update e i (e i + 1) k) =
        ∏ k ∈ (Finset.univ.filter (· < j)).erase i,
          (((s j k)⁻¹ * s k j : Kˣ) : K) ^ e k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod, Function.update_self, pow_succ', mul_assoc]

private lemma opFun_swap {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (hBad_mono : ∀ e₁ e₂ : Fin n → ℕ, (∀ t, e₁ t ≤ e₂ t) → Bad e₁ → Bad e₂)
    {i j : Fin n} (hij : i ≠ j) :
    ((s j i : Kˣ) : K) • (opFun m s Bad i * opFun m s Bad j) =
      ((s i j : Kˣ) : K) • (opFun m s Bad j * opFun m s Bad i) := by
  wlog hlt : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
    exact (this hij.symm hji).symm
  ext f e
  simp only [LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, opFun_apply, smul_eq_mul]
  have hcomm : Function.update (Function.update e i (e i + 1)) j (e j + 1) =
      Function.update (Function.update e j (e j + 1)) i (e i + 1) :=
    Function.update_comm hij (e i + 1) (e j + 1) e
  have hi_le : ∀ t, Function.update e i (e i + 1) t ≤
      Function.update (Function.update e i (e i + 1)) j (e j + 1) t := by
    intro t
    by_cases ht : t = j
    · subst ht; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne ht]
  have hj_le : ∀ t, Function.update e j (e j + 1) t ≤
      Function.update (Function.update e j (e j + 1)) i (e i + 1) t := by
    intro t
    by_cases ht : t = i
    · subst ht; simp [Function.update_of_ne hij]
    · simp [Function.update_of_ne ht]
  rw [Function.update_of_ne hij.symm, Function.update_of_ne hij]
  by_cases hi : e i < m i <;> by_cases hj : e j < m j <;>
    by_cases hbad : Bad (Function.update (Function.update e i (e i + 1)) j (e j + 1))
  · have hbad2 : Bad (Function.update (Function.update e j (e j + 1)) i (e i + 1)) := hcomm ▸ hbad
    simp [hi, hj, hbad, hbad2]
  · have hnb1 : ¬ Bad (Function.update e i (e i + 1)) := fun h => hbad (hBad_mono _ _ hi_le h)
    have hnb2 : ¬ Bad (Function.update e j (e j + 1)) :=
      fun h => hbad (hcomm ▸ hBad_mono _ _ hj_le h)
    have hbad2 : ¬ Bad (Function.update (Function.update e j (e j + 1)) i (e i + 1)) :=
      hcomm ▸ hbad
    simp only [hi, hj, hbad, hnb1, hnb2, hbad2, and_self, ↓reduceIte, not_false_eq_true]
    rw [hcomm, bumpCoeff_update_gt s hlt, bumpCoeff_update_lt s hlt]
    have hsji : ((s j i : Kˣ) : K) * (((s j i)⁻¹ * s i j : Kˣ) : K) = (s i j : K) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    calc
      (s j i : K) * (bumpCoeff s i e * (((((s j i)⁻¹ * s i j : Kˣ) : K) * bumpCoeff s j e) *
          f (Function.update (Function.update e j (e j + 1)) i (e i + 1))))
          = ((s j i : K) * (((s j i)⁻¹ * s i j : Kˣ) : K)) *
              (bumpCoeff s j e * (bumpCoeff s i e *
                f (Function.update (Function.update e j (e j + 1)) i (e i + 1)))) := by ring
      _ = (s i j : K) * (bumpCoeff s j e * (bumpCoeff s i e *
            f (Function.update (Function.update e j (e j + 1)) i (e i + 1)))) := by rw [hsji]
  all_goals simp [hi, hj, hbad]

private lemma opFun_pow_aux {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (i : Fin n) (t : ℕ) (ht : 1 ≤ t) (f : (Fin n → ℕ) → K) (e : Fin n → ℕ) :
    m i + 1 ≤ e i + t → ((opFun m s Bad i ^ t) f) e = 0 := by
  induction t generalizing e with
  | zero =>
    intro
    exfalso
    omega
  | succ t ih =>
    intro hle
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · rw [zero_add, pow_one, opFun_apply]
      rw [if_neg (fun h => by have := h.1; omega)]
    · rw [pow_succ', Module.End.mul_apply, opFun_apply]
      split_ifs with hc
      · rw [ih ht_pos (Function.update e i (e i + 1)) (by rw [Function.update_self]; omega),
          mul_zero]
      · rfl

private lemma opFun_pow_zero {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (i : Fin n) : (opFun m s Bad i) ^ (m i + 1) = 0 := by
  ext f e
  exact opFun_pow_aux m s Bad i (m i + 1) (Nat.succ_pos _) f e (by omega)

private lemma opFun_eval_nodup {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (w : List (Fin n)) (hw : w.Nodup) (hne : w ≠ []) (f : (Fin n → ℕ) → K) (e : Fin n → ℕ)
    (hbad : ∀ e' : Fin n → ℕ, (∀ t ∈ w, 1 ≤ e' t) → Bad e') :
    (eval (opFun m s Bad) w f) e = 0 := by
  have haux : ∀ w : List (Fin n), w.Nodup → w ≠ [] → ∀ e : Fin n → ℕ,
      (eval (opFun m s Bad) w f) e ≠ 0 →
      ¬ Bad (fun t => if t ∈ w then e t + 1 else e t) := by
    intro w
    induction w with
    | nil => intro _ h; exact (h rfl).elim
    | cons i w' ih =>
      intro hnd _ e hnz
      rcases List.nodup_cons.mp hnd with ⟨hi, hnd'⟩
      rw [eval_cons, Module.End.mul_apply] at hnz
      dsimp only [opFun, LinearMap.coe_mk, AddHom.coe_mk] at hnz
      split_ifs at hnz with hc
      · rcases eq_or_ne w' [] with rfl | hw'
        · have heq : (fun t => if t ∈ [i] then e t + 1 else e t) = Function.update e i (e i + 1) := by
            ext t
            by_cases hti : t = i <;> simp [hti]
          rw [heq]
          exact hc.2
        · have hnz' : (eval (opFun m s Bad) w' f) (Function.update e i (e i + 1)) ≠ 0 :=
            right_ne_zero_of_mul hnz
          have hih := ih hnd' hw' (Function.update e i (e i + 1)) hnz'
          have heq : (fun t => if t ∈ i :: w' then e t + 1 else e t) =
              (fun t => if t ∈ w' then Function.update e i (e i + 1) t + 1 else
                Function.update e i (e i + 1) t) := by
            ext t
            by_cases hti : t = i
            · subst hti; simp [hi]
            · simp [hti]
          rw [heq]
          exact hih
      · exact (hnz rfl).elim
  by_contra hnz
  exact (haux w hw hne e hnz) (hbad _ fun t ht => by simp [ht])

private noncomputable def mkRep {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (hBad_mono : ∀ e₁ e₂ : Fin n → ℕ, (∀ t, e₁ t ≤ e₂ t) → Bad e₁ → Bad e₂)
    (hBad_R : ∀ r ∈ R, fits s r ∨ ∀ e : Fin n → ℕ, (∀ t ∈ r.dst, 1 ≤ e t) → Bad e) :
    SparseQ m s R pairs →ₐ[K] Module.End K ((Fin n → ℕ) → K) :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (opFun m s Bad), by
      intro x y hrel
      induction hrel with
      | power i =>
        simp [map_pow, FreeAlgebra.lift_ι_apply, opFun_pow_zero]
      | swap i j hij _ =>
        simp only [map_smul, map_mul, FreeAlgebra.lift_ι_apply]
        exact opFun_swap m s Bad hBad_mono hij
      | extra r hr =>
        have hlift : ∀ w : List (Fin n),
            FreeAlgebra.lift K (opFun m s Bad) (eval (FreeAlgebra.ι K) w) =
              eval (opFun m s Bad) w := by
          intro w
          simp [eval, map_list_prod, List.map_map, Function.comp_def, FreeAlgebra.lift_ι_apply]
        simp only [map_smul, hlift]
        rcases hBad_R r hr with hfit | hbad
        · have hperm := eval_perm_gen s (opFun m s Bad)
            (fun i j hij => opFun_swap m s Bad hBad_mono hij) r.perm
          have hsc : ((coeff s r.src : Kˣ) : K) =
              (r.scalar : K) * ((coeff s r.dst : Kˣ) : K) := by
            rw [← Units.val_mul, hfit]
          rw [hsc, ← smul_eq_mul, smul_assoc] at hperm
          have hinv := congrArg (fun z => (((coeff s r.dst)⁻¹ : Kˣ) : K) • z) hperm.symm
          rw [smul_comm (r.scalar : K) ((coeff s r.dst : Kˣ) : K)] at hinv
          rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
            smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, eq_comm] at hinv
        · have hne_src : r.src ≠ [] := by
            intro h
            have hl := r.mixed
            rw [h] at hl
            simp at hl
          have hne_dst : r.dst ≠ [] := by
            intro h
            have hl := r.mixed
            rw [r.perm.length_eq, h] at hl
            simp at hl
          have hdst_nd : r.dst.Nodup := r.perm.nodup_iff.mp r.nodup
          have hsrc_zero : eval (opFun m s Bad) r.src = 0 := by
            ext f e
            exact opFun_eval_nodup m s Bad r.src r.nodup hne_src f e fun e' he' =>
              hbad e' fun t ht => he' t (r.perm.mem_iff.mpr ht)
          have hdst_zero : eval (opFun m s Bad) r.dst = 0 := by
            ext f e
            exact opFun_eval_nodup m s Bad r.dst hdst_nd hne_dst f e hbad
          rw [hsrc_zero, hdst_zero, smul_zero]⟩

private lemma opFun_pow_eval {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (hBad_mono : ∀ e₁ e₂ : Fin n → ℕ, (∀ t, e₁ t ≤ e₂ t) → Bad e₁ → Bad e₂)
    (i : Fin n) (k : ℕ) (g : (Fin n → ℕ) → K) (e₀ : Fin n → ℕ)
    (hle₀ : e₀ i + k ≤ m i) (hnb₀ : ¬ Bad (Function.update e₀ i (e₀ i + k))) :
    ∃ u : Kˣ,
      (((opFun m s Bad i) ^ k) g) e₀ = (u : K) * g (Function.update e₀ i (e₀ i + k)) := by
  induction k generalizing e₀ with
  | zero => exact ⟨1, by simp⟩
  | succ k ihk =>
    have hstep : ¬ Bad (Function.update e₀ i (e₀ i + 1)) := by
      apply fun hb => hnb₀ (hBad_mono _ _ ?_ hb)
      intro t
      by_cases ht : t = i
      · subst ht; simp
      · simp [Function.update_of_ne ht]
    have hnb1 : ¬ Bad (Function.update (Function.update e₀ i (e₀ i + 1)) i
        (Function.update e₀ i (e₀ i + 1) i + k)) := by
      rw [Function.update_self, Function.update_idem]
      convert hnb₀ using 2
      ext t
      by_cases ht : t = i <;> simp [ht]
      omega
    obtain ⟨u', hu'⟩ := ihk (Function.update e₀ i (e₀ i + 1))
      (by rw [Function.update_self]; omega) hnb1
    let c : Kˣ := ∏ a ∈ Finset.univ.filter (· < i), ((s i a)⁻¹ * s a i) ^ (e₀ a)
    refine ⟨c * u', ?_⟩
    rw [pow_succ', Module.End.mul_apply, opFun_apply]
    rw [if_pos ⟨by omega, hstep⟩, hu', Units.val_mul, mul_assoc,
      ← show bumpCoeff s i e₀ = (c : K) by simp [c, bumpCoeff]]
    refine congrArg (fun x => bumpCoeff s i e₀ * ((u' : K) * g x)) ?_
    rw [Function.update_self, Function.update_idem]
    ext t
    by_cases ht : t = i <;> simp [ht]
    omega

private lemma opFun_eval_wordAux {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (hBad_mono : ∀ e₁ e₂ : Fin n → ℕ, (∀ t, e₁ t ≤ e₂ t) → Bad e₁ → Bad e₂)
    (d : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup) (f : (Fin n → ℕ) → K) (e : Fin n → ℕ)
    (hle : ∀ i ∈ l, e i + d i ≤ m i)
    (hnb : ¬ Bad (fun t => e t + if t ∈ l then d t else 0)) :
    ∃ u : Kˣ,
      (eval (opFun m s Bad) (wordAux d l) f) e =
        (u : K) * f (fun t => e t + if t ∈ l then d t else 0) := by
  induction l generalizing e with
  | nil =>
    refine ⟨1, ?_⟩
    simp [wordAux, eval_nil]
  | cons i l ih =>
    rcases List.nodup_cons.mp hl with ⟨hi, hnl⟩
    have hle_i : e i + d i ≤ m i := hle i List.mem_cons_self
    let e' : Fin n → ℕ := Function.update e i (e i + d i)
    have htar : (fun t => e' t + if t ∈ l then d t else 0) =
        (fun t => e t + if t ∈ i :: l then d t else 0) := by
      ext t
      by_cases ht : t = i
      · subst ht; simp [e', hi]
      · simp [e', ht]
    have hnb' : ¬ Bad e' := by
      apply fun hb => hnb (hBad_mono _ _ ?_ hb)
      intro t
      by_cases ht : t = i
      · subst ht; simp [e']
      · simp [e', Function.update_of_ne ht]
    have hle_l : ∀ j ∈ l, e' j + d j ≤ m j := by
      intro j hj
      have hne : j ≠ i := fun heq => hi (heq ▸ hj)
      simpa [e', Function.update_of_ne hne] using hle j (List.mem_cons_of_mem i hj)
    obtain ⟨u₂, hu₂⟩ := ih hnl e' hle_l (by rw [htar]; exact hnb)
    obtain ⟨u₁, hu₁⟩ := opFun_pow_eval m s Bad hBad_mono i (d i)
      (eval (opFun m s Bad) (wordAux d l) f) e hle_i hnb'
    refine ⟨u₁ * u₂, ?_⟩
    rw [wordAux, eval_append, eval_replicate, Module.End.mul_apply, hu₁, hu₂, htar,
      Units.val_mul, mul_assoc]

private lemma mono_linearIndependent {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (Bad : (Fin n → ℕ) → Prop) [DecidablePred Bad]
    (hBad_mono : ∀ e₁ e₂ : Fin n → ℕ, (∀ t, e₁ t ≤ e₂ t) → Bad e₁ → Bad e₂)
    (hBad_R : ∀ r ∈ R, fits s r ∨ ∀ e : Fin n → ℕ, (∀ t ∈ r.dst, 1 ≤ e t) → Bad e) :
    LinearIndependent K
      (fun d : {d : Fin n → ℕ // (∀ i, d i ≤ m i) ∧ ¬ Bad d} => mono m s R pairs d.val) := by
  let rep := mkRep m s R pairs Bad hBad_mono hBad_R
  have hrep_mono : ∀ (d : Fin n → ℕ) (f : (Fin n → ℕ) → K),
      (rep (mono m s R pairs d) f) 0 = (eval (opFun m s Bad) (wordOf d) f) 0 := by
    intro d f
    have : rep (mono m s R pairs d) = eval (opFun m s Bad) (wordOf d) := by
      simp [rep, mkRep, mono, sparseGen, eval, map_list_prod, List.map_map, Function.comp_def,
        FreeAlgebra.lift_ι_apply]
    rw [this]
  rw [linearIndependent_iff']
  intro t c hc d₀ hd₀
  have h0 := congrArg (fun x => (rep x (fun e => if e = d₀.val then (1 : K) else 0)) 0) hc
  rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, map_sum] at h0
  simp only [LinearMap.sum_apply, Finset.sum_apply] at h0
  have hterm : ∀ d : {d : Fin n → ℕ // (∀ i, d i ≤ m i) ∧ ¬ Bad d},
      ∃ u : Kˣ, (rep (c d • mono m s R pairs d.val) (fun e => if e = d₀.val then (1 : K) else 0)) 0 =
        if d = d₀ then c d * (u : K) else 0 := by
    intro d
    rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hrep_mono, wordOf]
    obtain ⟨u, hu⟩ := opFun_eval_wordAux m s Bad hBad_mono d.val (List.finRange n)
      (List.nodup_finRange n) (fun e => if e = d₀.val then (1 : K) else 0) 0
      (fun i _ => by simpa using d.prop.1 i)
      (by simpa [List.mem_finRange] using d.prop.2)
    refine ⟨u, ?_⟩
    rw [hu]
    have htar : (fun t => (0 : Fin n → ℕ) t + if t ∈ List.finRange n then d.val t else 0) =
        d.val := by
      ext x; simp [List.mem_finRange]
    rw [htar]
    by_cases heq : d = d₀
    · subst heq; simp
    · have hne : d.val ≠ d₀.val := fun h => heq (Subtype.ext h)
      simp [heq, hne]
  choose u hu using hterm
  simp only [hu, Finset.sum_ite_eq', hd₀, ↓reduceIte] at h0
  exact mul_eq_zero.mp h0 |>.resolve_right (Units.ne_zero _)

private lemma span_mono {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (_hm : ∀ i, 1 ≤ m i) (hcov : covered pairs) :
    (⊤ : Submodule K (SparseQ m s R pairs)) ≤
      Submodule.span K (Set.range fun d : (i : Fin n) → Fin (m i + 1) =>
        mono m s R pairs (fun i => (d i).val)) := by
  let S := Submodule.span K (Set.range fun d : (i : Fin n) → Fin (m i + 1) =>
    mono m s R pairs (fun i => (d i).val))
  have hmono_mem : ∀ d : Fin n → ℕ, mono m s R pairs d ∈ S := by
    intro d
    by_cases hbd : ∀ i, d i ≤ m i
    · refine Submodule.subset_span ⟨fun i => ⟨d i, Nat.lt_succ_of_le (hbd i)⟩, rfl⟩
    · push Not at hbd
      obtain ⟨i, hi⟩ := hbd
      have hz : mono m s R pairs d = 0 := by
        refine eval_eq_zero_of_exists_gt m s R pairs hcov (wordOf d) i ?_
        rw [count_wordOf]
        exact hi
      rw [hz]
      exact S.zero_mem
  have hword_mem : ∀ w : List (Fin n), eval (sparseGen m s R pairs) w ∈ S := by
    intro w
    let d : Fin n → ℕ := fun i => w.count i
    have hp : w.Perm (wordOf d) := by
      rw [List.perm_iff_count]
      intro i
      rw [count_wordOf]
    have hperm := eval_perm_gen s (sparseGen m s R pairs) (sparseGen_swap m s R pairs hcov) hp
    have hmem : ((coeff s (wordOf d) : Kˣ) : K) • eval (sparseGen m s R pairs) w ∈ S := by
      rw [hperm]
      exact S.smul_mem _ (hmono_mem d)
    have hinv := S.smul_mem (((coeff s (wordOf d))⁻¹ : Kˣ) : K) hmem
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hinv
  intro q hq
  clear hq
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (SparseRel m s R pairs) q
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    have h1 : RingQuot.mkAlgHom K (SparseRel m s R pairs)
        (algebraMap K (Free K n) r) = r • eval (sparseGen m s R pairs) [] := by
      simp [Algebra.algebraMap_eq_smul_one, eval_nil]
    rw [h1]
    exact S.smul_mem r (hword_mem [])
  | grade1 i =>
    simpa [sparseGen, eval_cons, eval_nil, mul_one] using hword_mem [i]
  | add a b ha hb =>
    rw [map_add]
    exact S.add_mem ha hb
  | mul a b ha hb =>
    rw [map_mul]
    have hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
      intro u hu v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨d₁, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨d₂, rfl⟩
          dsimp only [mono]
          rw [← eval_append]
          exact hword_mem _
        · rw [mul_zero]; exact S.zero_mem
        · intro x y _ _ hx hy; rw [mul_add]; exact S.add_mem hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact S.smul_mem c hx
      · rw [zero_mul]; exact S.zero_mem
      · intro x y _ _ hx hy; rw [add_mul]; exact S.add_mem hx hy
      · intro c x _ hx; rw [smul_mul_assoc]; exact S.smul_mem c hx
    exact hmul _ ha _ hb

private def altWord {n : ℕ} (i j : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => [i, j] ++ altWord i j k

private lemma covered_of_nilpotent {K : Type*} [Field K] {n : ℕ}
    (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
    (hm : ∀ i, 1 ≤ m i) (hRlen : ∀ r ∈ R, 3 ≤ r.src.length)
    (hnil : nilpotentWords m s R pairs) : covered pairs := by
  by_contra hncov
  simp only [covered, not_forall] at hncov
  rcases hncov with ⟨i, j, hij, hnp⟩
  let twoOp : Fin n → Module.End K (ℕ → K) := fun t =>
    { toFun := fun f k =>
        if t = i then (if Even k then f (k + 1) else 0)
        else if t = j then (if ¬ Even k then f (k + 1) else 0)
        else 0
      map_add' := fun f g => by
        ext k
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c f => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have htwo_sq : ∀ t, (twoOp t) ^ 2 = 0 := by
    intro t
    ext f k
    rw [sq, Module.End.mul_apply]
    dsimp only [twoOp, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [LinearMap.zero_apply, Pi.zero_apply]
    by_cases hti : t = i <;> by_cases htj : t = j <;> by_cases hk : Even k <;>
      simp [hti, htj, hij.symm, hk, Nat.even_add_one]
  let rep2 : SparseQ m s R pairs →ₐ[K] Module.End K (ℕ → K) :=
    RingQuot.liftAlgHom K
      ⟨FreeAlgebra.lift K twoOp, by
        intro x y hrel
        induction hrel with
        | power a =>
          simp only [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
          have hdecomp : m a + 1 = 2 + (m a - 1) := by have := hm a; omega
          rw [hdecomp, pow_add, htwo_sq a, zero_mul]
        | swap a b hab hedge =>
          simp only [map_smul, map_mul, FreeAlgebra.lift_ι_apply]
          have hnot_both : ¬ ((a = i ∨ a = j) ∧ (b = i ∨ b = j)) := by
            rintro ⟨rfl | rfl, rfl | rfl⟩
            · exact hab rfl
            · exact hnp hedge
            · rw [Finset.pair_comm] at hedge; exact hnp hedge
            · exact hab rfl
          have hzero : twoOp a = 0 ∨ twoOp b = 0 := by
            by_cases ha : a = i ∨ a = j
            · right
              have hb : ¬ (b = i ∨ b = j) := fun hb => hnot_both ⟨ha, hb⟩
              push Not at hb
              ext f k
              simp [twoOp, hb.1, hb.2]
            · left
              push Not at ha
              ext f k
              simp [twoOp, ha.1, ha.2]
          rcases hzero with ha | hb
          · rw [ha, zero_mul, mul_zero, smul_zero, smul_zero]
          · rw [hb, mul_zero, zero_mul, smul_zero, smul_zero]
        | extra r hr =>
          have hlift : ∀ w : List (Fin n),
              FreeAlgebra.lift K twoOp (eval (FreeAlgebra.ι K) w) = eval twoOp w := by
            intro w
            simp [eval, map_list_prod, List.map_map, Function.comp_def, FreeAlgebra.lift_ι_apply]
          simp only [map_smul, hlift]
          have hex : ∃ a ∈ r.src, a ≠ i ∧ a ≠ j := by
            by_contra hall
            push Not at hall
            have hsub : r.src.toFinset ⊆ ({i, j} : Finset (Fin n)) := fun a ha => by
              by_cases hai : a = i
              · simp [hai]
              · simp [hall a (List.mem_toFinset.mp ha) hai]
            have hcard : r.src.toFinset.card ≤ ({i, j} : Finset (Fin n)).card :=
              Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup r.nodup] at hcard
            have h2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
            have := hRlen r hr
            omega
          obtain ⟨a, ha_src, hai, haj⟩ := hex
          have ha_zero : twoOp a = 0 := by
            ext f k
            simp [twoOp, hai, haj]
          have ha_dst : a ∈ r.dst := r.perm.mem_iff.mp ha_src
          rw [eval_eq_zero_of_mem_eq_zero twoOp ha_src ha_zero,
            eval_eq_zero_of_mem_eq_zero twoOp ha_dst ha_zero, smul_zero]⟩
  obtain ⟨L, hL⟩ := hnil
  have halt_len : ∀ k, (altWord i j k).length = 2 * k := by
    intro k
    induction k with
    | zero => simp [altWord]
    | succ k ih => simp [altWord, ih]; omega
  have hev : ∀ (k : ℕ) (f : ℕ → K) (p : ℕ), Even p →
      (eval twoOp (altWord i j k) f) p = f (p + 2 * k) := by
    intro k
    induction k with
    | zero => intro f p _; simp [altWord, eval_nil]
    | succ k ih =>
      intro f p hp
      rw [altWord, eval_append, Module.End.mul_apply, eval_cons, eval_cons, eval_nil, mul_one,
        Module.End.mul_apply]
      dsimp only [twoOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [if_pos rfl, if_pos hp, if_neg hij.symm, if_pos rfl,
        if_pos (mt (Nat.even_add_one).mp (not_not.mpr hp)), ih f (p + 2) (hp.add ⟨1, rfl⟩)]
      congr 1
      omega
  have hzero := congrArg (fun x => (rep2 x (fun _ => (1 : K))) 0)
    (hL (altWord i j L) (by rw [halt_len]; omega))
  have hrep_alt : rep2 (eval (sparseGen m s R pairs) (altWord i j L)) = eval twoOp (altWord i j L) := by
    simp [rep2, sparseGen, eval, map_list_prod, List.map_map, Function.comp_def,
      FreeAlgebra.lift_ι_apply]
  rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, hrep_alt,
    hev L (fun _ => (1 : K)) 0 ⟨0, rfl⟩] at hzero
  exact one_ne_zero hzero

end OMA.P_mo_258512

open Finset OMA.S_mo_258512 OMA.S_mo_258512.QuantumNormalize
open OMA.S_mo_258512.QuantumExterior OMA.P_mo_258512

theorem OMA.solution : type_of% @OMA.S_mo_258512.main := by
  intro K _ n m s R pairs hm hRlen
  constructor
  · rintro ⟨hnil, hsoc⟩
    have hcov : covered pairs := covered_of_nilpotent m s R pairs hm hRlen hnil
    refine ⟨hcov, ?_⟩
    by_contra hnot_fits
    push Not at hnot_fits
    obtain ⟨r₀, hr₀R, hr₀⟩ := hnot_fits
    classical
    let Bad : (Fin n → ℕ) → Prop := fun e =>
      ∃ r ∈ R, ¬ fits s r ∧ ∀ t ∈ r.dst, 1 ≤ e t
    have hBad_mono : ∀ e₁ e₂ : Fin n → ℕ, (∀ t, e₁ t ≤ e₂ t) → Bad e₁ → Bad e₂ := by
      rintro e₁ e₂ hle ⟨r, hr, hnf, ht⟩
      exact ⟨r, hr, hnf, fun t htd => (ht t htd).trans (hle t)⟩
    have hBad_R : ∀ r ∈ R, fits s r ∨ ∀ e : Fin n → ℕ, (∀ t ∈ r.dst, 1 ≤ e t) → Bad e := by
      intro r hr
      by_cases hf : fits s r
      · left; exact hf
      · right; intro e he; exact ⟨r, hr, hf, he⟩
    let GoodSub : Finset (Fin n) → Prop := fun S =>
      ∀ r ∈ R, ¬ fits s r → ¬ (∀ t ∈ r.dst, t ∈ S)
    have hGood_le_two : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSub S := by
      intro S hcard r hr _ hsub
      have hle : r.dst.toFinset.card ≤ S.card :=
        Finset.card_le_card fun t ht => hsub t (List.mem_toFinset.mp ht)
      have hnd : r.dst.Nodup := r.perm.nodup_iff.mp r.nodup
      rw [List.toFinset_card_of_nodup hnd] at hle
      have hrlen := hRlen r hr
      rw [r.perm.length_eq] at hrlen
      omega
    have hS_ne : (Finset.univ.filter GoodSub).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGood_le_two ∅ (by simp)⟩⟩
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image (Finset.univ.filter GoodSub) Finset.card hS_ne
    have hS_good : GoodSub S := (Finset.mem_filter.mp hS_mem).2
    have hS_ne_univ : S ≠ Finset.univ := by
      intro huniv
      apply hS_good r₀ hr₀R hr₀
      intro t _
      rw [huniv]
      exact Finset.mem_univ t
    obtain ⟨k, hk_notS⟩ : ∃ k : Fin n, k ∉ S := by
      by_contra hall
      push Not at hall
      exact hS_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hT_ne : (Finset.univ.filter fun T : Finset (Fin n) => GoodSub T ∧ k ∈ T).Nonempty :=
      ⟨{k}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hGood_le_two {k} (by simp), Finset.mem_singleton_self k⟩⟩
    obtain ⟨T, hT_mem, hT_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun T : Finset (Fin n) => GoodSub T ∧ k ∈ T)
        Finset.card hT_ne
    have hT_good : GoodSub T := (Finset.mem_filter.mp hT_mem).2.1
    have hk_inT : k ∈ T := (Finset.mem_filter.mp hT_mem).2.2
    have hST_ne : S ≠ T := fun h => hk_notS (h ▸ hk_inT)
    have hT_max' : ∀ U : Finset (Fin n), GoodSub U → T ⊆ U → U = T := by
      intro U hU hTU
      have hkU : k ∈ U := hTU hk_inT
      have hcard := hT_max U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, hkU⟩)
      exact (Finset.eq_of_subset_of_card_le hTU hcard).symm
    have hS_max' : ∀ U : Finset (Fin n), GoodSub U → S ⊆ U → U = S := by
      intro U hU hSU
      have hcard := hS_max U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
      exact (Finset.eq_of_subset_of_card_le hSU hcard).symm
    have hdst_zero : ∀ r ∈ R, ¬ fits s r → eval (sparseGen m s R pairs) r.dst = 0 := by
      intro r hr hnf
      have hextra := RingQuot.mkAlgHom_rel K
        (SparseRel.extra (m := m) (s := s) (R := R) (pairs := pairs) r hr)
      have hsrc : RingQuot.mkAlgHom K (SparseRel m s R pairs)
          (eval (FreeAlgebra.ι K) r.src) = eval (sparseGen m s R pairs) r.src := by
        simp [eval, map_list_prod, List.map_map]
        rfl
      have hdst : RingQuot.mkAlgHom K (SparseRel m s R pairs)
          (eval (FreeAlgebra.ι K) r.dst) = eval (sparseGen m s R pairs) r.dst := by
        simp [eval, map_list_prod, List.map_map]
        rfl
      rw [map_smul, hsrc, hdst] at hextra
      have hperm := eval_perm_gen s (sparseGen m s R pairs) (sparseGen_swap m s R pairs hcov) r.perm
      rw [hextra, smul_smul] at hperm
      have hdiff : ((coeff s r.src : Kˣ) : K) - (r.scalar : K) * ((coeff s r.dst : Kˣ) : K) ≠ 0 := by
        intro hzero
        apply hnf
        apply Units.ext
        rw [Units.val_mul]
        exact sub_eq_zero.mp hzero
      have hz : (((coeff s r.src : Kˣ) : K) - (r.scalar : K) * ((coeff s r.dst : Kˣ) : K)) •
          eval (sparseGen m s R pairs) r.dst = 0 := by
        calc
          (((coeff s r.src : Kˣ) : K) - (r.scalar : K) * ((coeff s r.dst : Kˣ) : K)) •
              eval (sparseGen m s R pairs) r.dst
              = algebraMap K _ (((coeff s r.src : Kˣ) : K) -
                  (r.scalar : K) * ((coeff s r.dst : Kˣ) : K)) *
                  eval (sparseGen m s R pairs) r.dst := Algebra.smul_def _ _
          _ = (algebraMap K _ ((coeff s r.src : Kˣ) : K) -
                  algebraMap K _ ((r.scalar : K) * ((coeff s r.dst : Kˣ) : K))) *
                  eval (sparseGen m s R pairs) r.dst := by rw [map_sub]
          _ = algebraMap K _ ((coeff s r.src : Kˣ) : K) * eval (sparseGen m s R pairs) r.dst -
                  algebraMap K _ ((r.scalar : K) * ((coeff s r.dst : Kˣ) : K)) *
                    eval (sparseGen m s R pairs) r.dst := sub_mul _ _ _
          _ = ((coeff s r.src : Kˣ) : K) • eval (sparseGen m s R pairs) r.dst -
                  ((r.scalar : K) * ((coeff s r.dst : Kˣ) : K)) •
                    eval (sparseGen m s R pairs) r.dst := by
              rw [← Algebra.smul_def, ← Algebra.smul_def]
          _ = 0 := by rw [← hperm, mul_comm (r.scalar : K), sub_self]
      exact smul_eq_zero.mp hz |>.resolve_left hdiff
    have hsocle_of_max : ∀ U : Finset (Fin n), GoodSub U →
        (∀ V : Finset (Fin n), GoodSub V → U ⊆ V → V = U) →
        let dU := fun i => if i ∈ U then m i else 0
        (∀ i, dU i ≤ m i) ∧ ¬ Bad dU ∧
          mono m s R pairs dU ∈ sparseSocle m s R pairs := by
      intro U hU_good hU_max dU
      refine ⟨fun i => by dsimp only [dU]; split_ifs <;> simp, ?_, ?_⟩
      · rintro ⟨r, hr, hnf, ht⟩
        apply hU_good r hr hnf
        intro t htd
        have h1 := ht t htd
        dsimp only [dU] at h1
        by_contra htU
        simp [htU] at h1
      · rw [sparseSocle, Submodule.mem_iInf]
        intro i
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]
        by_cases hiU : i ∈ U
        · refine eval_eq_zero_of_exists_gt m s R pairs hcov (i :: wordOf dU) i ?_
          rw [List.count_cons_self, count_wordOf]
          simp [dU, hiU]
        · have hnotG : ¬ GoodSub (insert i U) := by
            intro hg
            have heq := hU_max (insert i U) hg (Finset.subset_insert i U)
            exact hiU (heq ▸ Finset.mem_insert_self i U)
          simp only [GoodSub, not_forall] at hnotG
          rcases hnotG with ⟨r, hr, hnf, hsub⟩
          have hsub' : ∀ t ∈ r.dst, t ∈ insert i U := by
            simpa only [not_exists, not_and, not_not] using hsub
          let rest : List (Fin n) := wordOf (fun t => (i :: wordOf dU).count t - r.dst.count t)
          have hp : (i :: wordOf dU).Perm (r.dst ++ rest) := by
            rw [List.perm_iff_count]
            intro t
            simp only [rest, List.count_append, count_wordOf]
            have hcnt_le : r.dst.count t ≤ (i :: wordOf dU).count t := by
              by_cases htr : t ∈ r.dst
              · have hnd : r.dst.Nodup := r.perm.nodup_iff.mp r.nodup
                have hle1 : r.dst.count t ≤ 1 := List.nodup_iff_count_le_one.mp hnd t
                rcases Finset.mem_insert.mp (hsub' t htr) with rfl | htU
                · rw [List.count_cons_self]; omega
                · rw [List.count_cons, count_wordOf]
                  have := hm t
                  simp [dU, htU]
                  omega
              · simp [List.count_eq_zero.mpr htr]
            omega
          have hperm := eval_perm_gen s (sparseGen m s R pairs)
            (sparseGen_swap m s R pairs hcov) hp
          have hzero_rhs : eval (sparseGen m s R pairs) (r.dst ++ rest) = 0 := by
            rw [eval_append, hdst_zero r hr hnf, zero_mul]
          rw [hzero_rhs, smul_zero] at hperm
          have hev_zero := smul_eq_zero.mp hperm |>.resolve_left (Units.ne_zero _)
          simpa [mono, eval_cons] using hev_zero
    obtain ⟨hS_le, hS_nb, hS_soc⟩ := hsocle_of_max S hS_good hS_max'
    obtain ⟨hT_le, hT_nb, hT_soc⟩ := hsocle_of_max T hT_good hT_max'
    let dS : {d : Fin n → ℕ // (∀ i, d i ≤ m i) ∧ ¬ Bad d} :=
      ⟨fun i => if i ∈ S then m i else 0, hS_le, hS_nb⟩
    let dT : {d : Fin n → ℕ // (∀ i, d i ≤ m i) ∧ ¬ Bad d} :=
      ⟨fun i => if i ∈ T then m i else 0, hT_le, hT_nb⟩
    have hd_ne : dS ≠ dT := by
      intro h
      have hk := congrArg (fun x => x.val k) h
      have hmk := hm k
      simp only [dS, dT, hk_notS, ↓reduceIte, hk_inT] at hk
      omega
    have hli_all := mono_linearIndependent m s R pairs Bad hBad_mono hBad_R
    let pairFn : Fin 2 → {d : Fin n → ℕ // (∀ i, d i ≤ m i) ∧ ¬ Bad d} := ![dS, dT]
    have hpair_inj : Function.Injective pairFn := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hd_ne hab).elim
      · exact (hd_ne hab.symm).elim
      · rfl
    have hli_pair : LinearIndependent K
        (fun a : Fin 2 => (⟨mono m s R pairs (pairFn a).val,
          by fin_cases a <;> [exact hS_soc; exact hT_soc]⟩ : sparseSocle m s R pairs)) := by
      have hcomp := hli_all.comp pairFn hpair_inj
      exact LinearIndependent.of_comp (sparseSocle m s R pairs).subtype hcomp
    have hfinQ : Module.Finite K (SparseQ m s R pairs) := by
      rw [Module.finite_def]
      refine ⟨Finset.univ.image (fun d : (i : Fin n) → Fin (m i + 1) =>
        mono m s R pairs (fun i => (d i).val)), ?_⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact top_le_iff.mp (span_mono m s R pairs hm hcov)
    have hle_fin : 2 ≤ Module.finrank K (sparseSocle m s R pairs) := by
      simpa using hli_pair.fintype_card_le_finrank
    omega
  · rintro ⟨hcov, hfits⟩
    refine ⟨?_, ?_⟩
    · refine ⟨1 + ∑ i : Fin n, m i, fun w hw => eval_eq_zero_of_long m s R pairs hcov w hw⟩
    · let Bad : (Fin n → ℕ) → Prop := fun _ => False
      have hBad_mono : ∀ e₁ e₂ : Fin n → ℕ, (∀ t, e₁ t ≤ e₂ t) → Bad e₁ → Bad e₂ :=
        fun _ _ _ h => h
      have hBad_R : ∀ r ∈ R, fits s r ∨ ∀ e : Fin n → ℕ, (∀ t ∈ r.dst, 1 ≤ e t) → Bad e :=
        fun r hr => Or.inl (hfits r hr)
      let rep := mkRep m s R pairs Bad hBad_mono hBad_R
      have hm_soc : mono m s R pairs m ∈ sparseSocle m s R pairs := by
        rw [sparseSocle, Submodule.mem_iInf]
        intro i
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mono, ← eval_cons]
        refine eval_eq_zero_of_exists_gt m s R pairs hcov (i :: wordOf m) i ?_
        rw [List.count_cons_self, count_wordOf]
      have hm_nz : mono m s R pairs m ≠ 0 := by
        have hli := mono_linearIndependent m s R pairs Bad hBad_mono hBad_R
        exact hli.ne_zero ⟨m, fun _ => le_rfl, not_false⟩
      have hsoc_eq : sparseSocle m s R pairs = Submodule.span K {mono m s R pairs m} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm_soc))
        intro z hz
        have hmem_span := span_mono m s R pairs hm hcov (Submodule.mem_top : z ∈ ⊤)
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
        obtain ⟨c, rfl⟩ := hmem_span
        let dTop : (i : Fin n) → Fin (m i + 1) := fun i => ⟨m i, Nat.lt_succ_self _⟩
        have hc_zero : ∀ d : (i : Fin n) → Fin (m i + 1), d ≠ dTop → c d = 0 := by
          intro d hd_ne
          have hne_val : ∃ i : Fin n, (d i).val < m i := by
            by_contra hall
            push Not at hall
            apply hd_ne
            ext i
            dsimp only [dTop]
            have := (d i).isLt
            have := hall i
            omega
          obtain ⟨i, hi⟩ := hne_val
          have hmul_zero : sparseGen m s R pairs i *
              ∑ d' : (i : Fin n) → Fin (m i + 1), c d' • mono m s R pairs (fun j => (d' j).val) = 0 := by
            rw [sparseSocle, Submodule.mem_iInf] at hz
            exact hz i
          rw [Finset.mul_sum] at hmul_zero
          let target : Fin n → ℕ := Function.update (fun j => (d j).val) i ((d i).val + 1)
          let f : (Fin n → ℕ) → K := fun e => if e = target then 1 else 0
          have h0 := congrArg (fun x => (rep x f) 0) hmul_zero
          rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, map_sum] at h0
          simp only [LinearMap.sum_apply, Finset.sum_apply] at h0
          have hterm_zero : ∀ d' : (i : Fin n) → Fin (m i + 1), d' ≠ d →
              (rep (sparseGen m s R pairs i *
                (c d' • mono m s R pairs (fun j => (d' j).val))) f) 0 = 0 := by
            intro d' hne
            rw [mul_smul_comm, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hfull : (d' i).val = m i
            · have hz' : sparseGen m s R pairs i * mono m s R pairs (fun j => (d' j).val) = 0 := by
                rw [mono, ← eval_cons]
                refine eval_eq_zero_of_exists_gt m s R pairs hcov _ i ?_
                rw [List.count_cons_self, count_wordOf, hfull]
              rw [hz', map_zero, LinearMap.zero_apply, Pi.zero_apply, mul_zero]
            · have hlt' : (d' i).val < m i := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (d' i).isLt) hfull
              have hrep_split : rep (sparseGen m s R pairs i * mono m s R pairs (fun j => (d' j).val)) =
                  opFun m s Bad i * eval (opFun m s Bad) (wordOf (fun j => (d' j).val)) := by
                simp [rep, mkRep, mono, sparseGen, eval, map_mul, map_list_prod, List.map_map,
                  Function.comp_def, FreeAlgebra.lift_ι_apply]
              rw [hrep_split, Module.End.mul_apply, opFun_apply]
              have hmi_pos : (0 : ℕ) < m i := by have := hm i; omega
              rw [if_pos ⟨hmi_pos, not_false⟩]
              obtain ⟨u, hu⟩ := opFun_eval_wordAux m s Bad hBad_mono (fun j => (d' j).val)
                (List.finRange n) (List.nodup_finRange n) f (Function.update (0 : Fin n → ℕ) i 1)
                (fun j _ => by
                  by_cases hj : j = i
                  · subst hj; simp; omega
                  · simp [Function.update_of_ne hj]; exact Nat.le_of_lt_succ (d' j).isLt)
                not_false
              have h0i : (0 : Fin n → ℕ) i = 0 := rfl
              rw [h0i, zero_add, wordOf, hu]
              have htar' : (fun t => Function.update (0 : Fin n → ℕ) i 1 t +
                    if t ∈ List.finRange n then (d' t).val else 0) =
                  Function.update (fun j => (d' j).val) i ((d' i).val + 1) := by
                ext t
                by_cases ht : t = i
                · subst ht; simp [List.mem_finRange]; omega
                · simp [Function.update_of_ne ht, List.mem_finRange]
              rw [htar']
              have hneq_t : Function.update (fun j => (d' j).val) i ((d' i).val + 1) ≠ target := by
                intro heq
                apply hne
                ext j
                have hj := congrFun heq j
                by_cases hji : j = i
                · subst hji; simpa [target] using hj
                · simpa [target, Function.update_of_ne hji] using hj
              simp [f, hneq_t]
          have hterm_eq : ∃ u : Kˣ, (rep (sparseGen m s R pairs i *
              (c d • mono m s R pairs (fun j => (d j).val))) f) 0 = c d * (u : K) := by
            rw [mul_smul_comm, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
            have hrep_split : rep (sparseGen m s R pairs i * mono m s R pairs (fun j => (d j).val)) =
                opFun m s Bad i * eval (opFun m s Bad) (wordOf (fun j => (d j).val)) := by
              simp [rep, mkRep, mono, sparseGen, eval, map_mul, map_list_prod, List.map_map,
                Function.comp_def, FreeAlgebra.lift_ι_apply]
            rw [hrep_split, Module.End.mul_apply, opFun_apply]
            have hmi_pos : (0 : ℕ) < m i := by have := hm i; omega
            rw [if_pos ⟨hmi_pos, not_false⟩]
            obtain ⟨u, hu⟩ := opFun_eval_wordAux m s Bad hBad_mono (fun j => (d j).val)
              (List.finRange n) (List.nodup_finRange n) f (Function.update (0 : Fin n → ℕ) i 1)
              (fun j _ => by
                by_cases hj : j = i
                · subst hj; simp; omega
                · simp [Function.update_of_ne hj]; exact Nat.le_of_lt_succ (d j).isLt)
              not_false
            have h0i : (0 : Fin n → ℕ) i = 0 := rfl
            rw [h0i, zero_add, wordOf, hu]
            have htar' : (fun t => Function.update (0 : Fin n → ℕ) i 1 t +
                  if t ∈ List.finRange n then (d t).val else 0) = target := by
              ext t
              by_cases ht : t = i
              · subst ht; simp [target, List.mem_finRange]; omega
              · simp [target, Function.update_of_ne ht, List.mem_finRange]
            rw [htar']
            have hbc : bumpCoeff s i (0 : Fin n → ℕ) = 1 := by simp [bumpCoeff]
            refine ⟨u, ?_⟩
            simp [f, hbc]
          rw [Finset.sum_eq_single d] at h0
          · obtain ⟨u, hu⟩ := hterm_eq
            rw [hu] at h0
            exact mul_eq_zero.mp h0 |>.resolve_right (Units.ne_zero u)
          · intro d' _ hne
            exact hterm_zero d' hne
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
        have hsum_top : (∑ d : (i : Fin n) → Fin (m i + 1),
            c d • mono m s R pairs (fun i => (d i).val)) = c dTop • mono m s R pairs m := by
          rw [Finset.sum_eq_single dTop]
          · intro d _ hne
            rw [hc_zero d hne, zero_smul]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
        rw [hsum_top]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      rw [hsoc_eq, finrank_span_singleton hm_nz]
