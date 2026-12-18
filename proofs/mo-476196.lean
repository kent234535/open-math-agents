import OMAStatements.S_mo_476196

/-!
# Proof of MathOverflow 476196: Decidably Clarifying Ordinals

Complete first-principles, constructive proof of all parts,
using only `Mathlib.Init` and zero `Classical.choice`.
-/

namespace OMA.S_mo_476196

/-! ## Part 0: Constructive Search and Cantor Pairing -/

private def findStep (P : Nat → Bool) (a b : Nat) : Prop :=
  P b = false ∧ a = b + 1

private theorem acc_findStep_aux (P : Nat → Bool) :
    ∀ d k, P (k + d) = true → Acc (findStep P) k := by
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [Nat.add_zero] at hk
    refine Acc.intro k (fun _ h => ?_)
    unfold findStep at h
    rw [hk] at h
    cases h.1
  | succ d ih =>
    intro k hk
    refine Acc.intro k (fun a h => ?_)
    have ha : a = k + 1 := h.2
    subst ha
    have hk' : P ((k + 1) + d) = true := by
      have heq : (k + 1) + d = k + (d + 1) := by omega
      rw [heq]
      exact hk
    exact ih (k + 1) hk'

private def findNatAux (P : Nat → Bool) (k : Nat) (h : Acc (findStep P) k) :
    { n : Nat // P n = true } :=
  Acc.rec (motive := fun _ _ => { n : Nat // P n = true })
    (fun j _ ih =>
      match hp : P j with
      | true => ⟨j, hp⟩
      | false => ih (j + 1) ⟨hp, rfl⟩)
    h

private theorem findNatAux_min (P : Nat → Bool) (k : Nat) (h : Acc (findStep P) k) :
    ∀ j, k ≤ j → j < (findNatAux P k h).val → P j = false := by
  induction h with
  | intro k _ ih =>
    intro j hkj hjlt
    unfold findNatAux at hjlt
    dsimp only at hjlt
    split at hjlt
    · rename_i hp
      dsimp only at hjlt
      omega
    · rename_i hp
      cases Nat.lt_or_eq_of_le hkj with
      | inl hlt => exact ih (k + 1) ⟨hp, rfl⟩ j hlt hjlt
      | inr heq => subst heq; exact hp

private def findNat (P : Nat → Bool) (h : ∃ n, P n = true) : { n : Nat // P n = true } :=
  findNatAux P 0 (by
    rcases h with ⟨n, hn⟩
    exact acc_findStep_aux P n 0 (by simpa using hn))

private theorem findNat_min (P : Nat → Bool) (h : ∃ n, P n = true) :
    ∀ j, j < (findNat P h).val → P j = false :=
  fun j hj => findNatAux_min P 0 _ j (Nat.zero_le j) hj

private def tri (n : Nat) : Nat := n * (n + 1) / 2

private theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
    have : (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
    rw [this, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
  rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private theorem tri_mono : ∀ k m, tri k ≤ tri (k + m) := by
  intro k m
  induction m with
  | zero => exact Nat.le_refl (tri k)
  | succ m ih =>
    rw [← Nat.add_assoc, tri_succ]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private def pair (a b : Nat) : Nat := tri (a + b) + b

private def unpairAux (k n : Nat) : Nat × Nat :=
  if n ≤ k then (k - n, n)
  else unpairAux (k + 1) (n - (k + 1))
termination_by n

private def unpair (n : Nat) : Nat × Nat := unpairAux 0 n

private theorem unpairAux_spec : ∀ m k b, b ≤ k + m →
    unpairAux k (tri (k + m) - tri k + b) = (k + m - b, b) := by
  intro m
  induction m with
  | zero =>
    intro k b hb
    unfold unpairAux
    have hsub : tri (k + 0) - tri k + b = b := by rw [Nat.add_zero, Nat.sub_self, Nat.zero_add]
    rw [hsub]
    have hle : b ≤ k := by omega
    simp [hle]
  | succ m ih =>
    intro k b hb
    unfold unpairAux
    have htri : tri (k + (m + 1)) = tri (k + 1 + m) := by
      have : k + (m + 1) = k + 1 + m := by omega
      rw [this]
    have hle1 : tri (k + 1) ≤ tri (k + 1 + m) := tri_mono (k + 1) m
    have hstep : tri (k + 1) = tri k + (k + 1) := tri_succ k
    have hnle : ¬ (tri (k + (m + 1)) - tri k + b ≤ k) := by omega
    have hrem : tri (k + (m + 1)) - tri k + b - (k + 1) =
        tri ((k + 1) + m) - tri (k + 1) + b := by omega
    simp only [hnle, ↓reduceIte, hrem]
    have hb' : b ≤ (k + 1) + m := by omega
    have hres := ih (k + 1) b hb'
    have hfst : (k + 1) + m - b = k + (m + 1) - b := by omega
    rw [hfst] at hres
    exact hres

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair pair
  have h := unpairAux_spec (a + b) 0 b (by omega)
  have h0 : tri 0 = 0 := rfl
  have hsub : tri (0 + (a + b)) - tri 0 + b = tri (a + b) + b := by
    rw [Nat.zero_add, h0, Nat.sub_zero]
  have hfst : 0 + (a + b) - b = a := by omega
  rw [hsub, hfst] at h
  exact h

private theorem pair_unpairAux : ∀ n k, pair (unpairAux k n).1 (unpairAux k n).2 = tri k + n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k
    unfold unpairAux
    by_cases hle : n ≤ k
    · simp only [hle, ↓reduceIte]
      unfold pair
      have hsum : k - n + n = k := by omega
      rw [hsum]
    · simp only [hle, ↓reduceIte]
      have hlt : n - (k + 1) < n := by omega
      have hrec := ih (n - (k + 1)) hlt (k + 1)
      rw [hrec, tri_succ]
      omega

private theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  unfold unpair
  have h := pair_unpairAux n 0
  have h0 : tri 0 = 0 := rfl
  rw [h0, Nat.zero_add] at h
  exact h

private theorem unpair_fst_le (n : Nat) : (unpair n).1 ≤ n := by
  have hp := pair_unpair n
  unfold pair at hp
  have h1 : (unpair n).1 ≤ tri ((unpair n).1 + (unpair n).2) := by
    have hle : (unpair n).1 ≤ (unpair n).1 + (unpair n).2 := Nat.le_add_right _ _
    have htri : ∀ m, m ≤ tri m := by
      intro m
      induction m with
      | zero => exact Nat.le_refl 0
      | succ m ihm => rw [tri_succ]; omega
    exact Nat.le_trans hle (htri _)
  omega

private theorem unpair_snd_le (n : Nat) : (unpair n).2 ≤ n := by
  have hp := pair_unpair n
  unfold pair at hp
  omega

/-! ## Part 1: Rigidity of Well-Orders -/

private theorem wo_lt_asymm (M : WellOrderModel) {x y : Nat}
    (hxy : M.lt x y) (hyx : M.lt y x) : False := by
  have hxx := M.lt_trans x y x hxy hyx
  rw [M.lt_irrefl x] at hxx
  cases hxx

private theorem wo_lt_ne (M : WellOrderModel) {x y : Nat} (hxy : M.lt x y) : x ≠ y := by
  intro heq
  subst heq
  exact wo_lt_asymm M hxy hxy

private theorem wo_infl (M : WellOrderModel) (h : Nat → Nat)
    (hmono : ∀ x y, M.lt x y → M.lt (h x) (h y)) :
    ∀ x, x = h x ∨ M.lt x (h x) := by
  intro x
  refine M.wf.induction (C := fun u => u = h u ∨ M.lt u (h u)) x (fun u ih => ?_)
  rcases M.lt_trichotomy u (h u) with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exfalso
    have hrec := ih (h u) hgt
    have hhu : M.lt (h (h u)) (h u) := hmono (h u) u hgt
    rcases hrec with heq2 | hlt2
    · rw [← heq2] at hhu
      exact wo_lt_asymm M hhu hhu
    · exact wo_lt_asymm M hlt2 hhu

private theorem wo_iso_inj (M N : WellOrderModel) (f : Nat → Nat)
    (hf : IsOrderIso M N f) {x y : Nat} (heq : f x = f y) : x = y := by
  rcases M.lt_trichotomy x y with hlt | h | hgt
  · have h1 := (hf.1 x y).mp hlt
    rw [heq] at h1
    exact absurd h1 (fun hh => by unfold WellOrderModel.lt at hh; rw [N.lt_irrefl] at hh; cases hh)
  · exact h
  · have h1 := (hf.1 y x).mp hgt
    rw [heq] at h1
    exact absurd h1 (fun hh => by unfold WellOrderModel.lt at hh; rw [N.lt_irrefl] at hh; cases hh)

private theorem wo_iso_unique (M N : WellOrderModel) (f g : Nat → Nat)
    (hf : IsOrderIso M N f) (hg : IsOrderIso M N g) : ∀ x, f x = g x := by
  intro x
  refine M.wf.induction (C := fun u => f u = g u) x (fun u ih => ?_)
  rcases N.lt_trichotomy (f u) (g u) with hlt | heq | hgt
  · exfalso
    rcases hg.2 (f u) with ⟨y, hy⟩
    rw [← hy] at hlt
    have hyu : M.lt y u := (hg.1 y u).mpr hlt
    have heq_y : f y = g y := ih y hyu
    rw [hy] at heq_y
    have hyu_eq : y = u := wo_iso_inj M N f hf heq_y
    subst hyu_eq
    exact wo_lt_asymm M hyu hyu
  · exact heq
  · exfalso
    rcases hf.2 (g u) with ⟨y, hy⟩
    rw [← hy] at hgt
    have hyu : M.lt y u := (hf.1 y u).mpr hgt
    have heq_y : f y = g y := ih y hyu
    rw [hy] at heq_y
    have hyu_eq : y = u := wo_iso_inj M N g hg heq_y.symm
    subst hyu_eq
    exact wo_lt_asymm M hyu hyu

/-! ## Part 2: Successor Clarification of `ω` and the `ω + ω` Obstruction -/

private theorem succ_unique (M : SuccModel) {x y1 y2 : Nat}
    (h1 : M.isSucc x y1 = true) (h2 : M.isSucc x y2 = true) : y1 = y2 := by
  have p1 := (M.isSucc_iff x y1).mp h1
  have p2 := (M.isSucc_iff x y2).mp h2
  rcases M.lt_trichotomy y1 y2 with hlt | heq | hgt
  · exact absurd hlt (p2.2 y1 p1.1)
  · exact heq
  · exact absurd hgt (p1.2 y2 p2.1)

private theorem succ_path_unique (M : SuccModel) (s t : Nat → Nat)
    (hs0 : s 0 = M.zero) (hs : ∀ k, M.isSucc (s k) (s (k + 1)) = true)
    (ht0 : t 0 = M.zero) (ht : ∀ k, M.isSucc (t k) (t (k + 1)) = true) :
    ∀ n, s n = t n := by
  intro n
  induction n with
  | zero => exact hs0.trans ht0.symm
  | succ k ih =>
    have hsk := hs k
    rw [ih] at hsk
    exact succ_unique M hsk (ht k)

private theorem succ_path_strictMono (M : SuccModel) (s : Nat → Nat)
    (hs : ∀ k, M.isSucc (s k) (s (k + 1)) = true) :
    ∀ i j, i < j → M.toWellOrderModel.lt (s i) (s j) := by
  intro i j hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ k ih =>
    have hstep : M.toWellOrderModel.lt (s k) (s (k + 1)) := ((M.isSucc_iff _ _).mp (hs k)).1
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with
    | inl hlt => exact M.lt_trans (s i) (s k) (s (k + 1)) (ih hlt) hstep
    | inr heq => subst heq; exact hstep

private theorem succSeq_ex (M : SuccModel)
    (hω : ∀ x, ∃ n, ∃ s : Nat → Nat,
      s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x)
    (x : Nat) : ∃ y, M.isSucc x y = true := by
  rcases hω x with ⟨m, s, _, hs, hsm⟩
  refine ⟨s (m + 1), ?_⟩
  rw [← hsm]
  exact hs m

private def succSeq (M : SuccModel)
    (hω : ∀ x, ∃ n, ∃ s : Nat → Nat,
      s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x) :
    Nat → Nat
  | 0 => M.zero
  | n + 1 =>
    let x := succSeq M hω n
    (findNat (fun y => M.isSucc x y) (succSeq_ex M hω x)).val

private theorem succSeq_step (M : SuccModel)
    (hω : ∀ x, ∃ n, ∃ s : Nat → Nat,
      s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x) :
    ∀ k, M.isSucc (succSeq M hω k) (succSeq M hω (k + 1)) = true := by
  intro k
  exact (findNat (fun y => M.isSucc (succSeq M hω k) y) (succSeq_ex M hω (succSeq M hω k))).property

private theorem succSeq_surj (M : SuccModel)
    (hω : ∀ x, ∃ n, ∃ s : Nat → Nat,
      s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x) :
    ∀ x, ∃ n, succSeq M hω n = x := by
  intro x
  rcases hω x with ⟨n, s, hs0, hs, hsn⟩
  refine ⟨n, ?_⟩
  rw [← hsn]
  exact succ_path_unique M (succSeq M hω) s rfl (succSeq_step M hω) hs0 hs n

private theorem succSeq_lt_iff (M : SuccModel)
    (hω : ∀ x, ∃ n, ∃ s : Nat → Nat,
      s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x)
    (i j : Nat) :
    i < j ↔ M.toWellOrderModel.lt (succSeq M hω i) (succSeq M hω j) := by
  have hmono := succ_path_strictMono M (succSeq M hω) (succSeq_step M hω)
  constructor
  · exact hmono i j
  · intro hlt
    cases Nat.lt_trichotomy i j with
    | inl h => exact h
    | inr h =>
      cases h with
      | inl heq =>
        subst heq
        exact absurd hlt (fun hh => wo_lt_asymm M.toWellOrderModel hh hh)
      | inr hgt =>
        exact absurd (hmono j i hgt) (fun hh => wo_lt_asymm M.toWellOrderModel hlt hh)

private theorem succ_clarifies_omega (M N : SuccModel)
    (hM : ∀ x, ∃ n, ∃ s : Nat → Nat,
      s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x)
    (hN : ∀ y, ∃ n, ∃ t : Nat → Nat,
      t 0 = N.zero ∧ (∀ k, N.isSucc (t k) (t (k + 1)) = true) ∧ t n = y) :
    ∃ f : Nat → Nat, IsOrderIso M.toWellOrderModel N.toWellOrderModel f := by
  have hrankEx : ∀ x, ∃ n, decide (succSeq M hM n = x) = true := fun x => by
    rcases succSeq_surj M hM x with ⟨n, hn⟩
    exact ⟨n, decide_eq_true hn⟩
  let rankM : Nat → Nat := fun x =>
    (findNat (fun n => decide (succSeq M hM n = x)) (hrankEx x)).val
  have hrankM : ∀ x, succSeq M hM (rankM x) = x := fun x =>
    of_decide_eq_true (findNat (fun n => decide (succSeq M hM n = x)) (hrankEx x)).property
  let f : Nat → Nat := fun x => succSeq N hN (rankM x)
  refine ⟨f, ?_, ?_⟩
  · intro x y
    have hx := hrankM x
    have hy := hrankM y
    constructor
    · intro hxy
      rw [← hx, ← hy] at hxy
      have hlt : rankM x < rankM y := (succSeq_lt_iff M hM (rankM x) (rankM y)).mpr hxy
      exact (succSeq_lt_iff N hN (rankM x) (rankM y)).mp hlt
    · intro hxy
      have hlt : rankM x < rankM y := (succSeq_lt_iff N hN (rankM x) (rankM y)).mpr hxy
      have h := (succSeq_lt_iff M hM (rankM x) (rankM y)).mp hlt
      rw [hx, hy] at h
      exact h
  · intro y
    rcases succSeq_surj N hN y with ⟨n, hn⟩
    refine ⟨succSeq M hM n, ?_⟩
    have hr : rankM (succSeq M hM n) = n := by
      have heq : succSeq M hM (rankM (succSeq M hM n)) = succSeq M hM n := hrankM _
      cases Nat.lt_trichotomy (rankM (succSeq M hM n)) n with
      | inl hlt =>
        have h := (succSeq_lt_iff M hM _ _).mp hlt
        rw [heq] at h
        exact absurd h (fun hh => wo_lt_asymm M.toWellOrderModel hh hh)
      | inr h =>
        cases h with
        | inl eq => exact eq
        | inr hgt =>
          have h := (succSeq_lt_iff M hM _ _).mp hgt
          rw [heq] at h
          exact absurd h (fun hh => wo_lt_asymm M.toWellOrderModel hh hh)
    show succSeq N hN (rankM (succSeq M hM n)) = y
    rw [hr, hn]

private def omegaPlusOmegaLtBool (x y : Nat) : Bool :=
  if x % 2 = y % 2 then decide (x < y)
  else decide (x % 2 < y % 2)

private theorem omegaPlusOmega_wf : WellFounded (fun x y => omegaPlusOmegaLtBool x y = true) := by
  have heven : ∀ k, Acc (fun x y => omegaPlusOmegaLtBool x y = true) (2 * k) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      refine Acc.intro (2 * k) (fun z hz => ?_)
      unfold omegaPlusOmegaLtBool at hz
      have hm0 : (2 * k) % 2 = 0 := by omega
      by_cases hzm : z % 2 = 0
      · have heq : z % 2 = (2 * k) % 2 := by omega
        simp only [heq, ↓reduceIte, decide_eq_true_eq] at hz
        have hzk : z = 2 * (z / 2) := by omega
        have hlt : z / 2 < k := by omega
        rw [hzk]
        exact ih (z / 2) hlt
      · have hne : ¬ (z % 2 = (2 * k) % 2) := by omega
        simp only [hne, ↓reduceIte, decide_eq_true_eq] at hz
        omega
  have hodd : ∀ k, Acc (fun x y => omegaPlusOmegaLtBool x y = true) (2 * k + 1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      refine Acc.intro (2 * k + 1) (fun z hz => ?_)
      unfold omegaPlusOmegaLtBool at hz
      have hm1 : (2 * k + 1) % 2 = 1 := by omega
      by_cases hzm : z % 2 = 0
      · have hzk : z = 2 * (z / 2) := by omega
        rw [hzk]
        exact heven (z / 2)
      · have heq : z % 2 = (2 * k + 1) % 2 := by omega
        simp only [heq, ↓reduceIte, decide_eq_true_eq] at hz
        have hzk : z = 2 * (z / 2) + 1 := by omega
        have hlt : z / 2 < k := by omega
        rw [hzk]
        exact ih (z / 2) hlt
  refine WellFounded.intro (fun x => ?_)
  by_cases hxm : x % 2 = 0
  · have hxk : x = 2 * (x / 2) := by omega
    rw [hxk]; exact heven (x / 2)
  · have hxk : x = 2 * (x / 2) + 1 := by omega
    rw [hxk]; exact hodd (x / 2)

private def omegaPlusOmegaSuccModel : SuccModel where
  ltBool := omegaPlusOmegaLtBool
  lt_irrefl x := by
    unfold omegaPlusOmegaLtBool
    rw [if_pos rfl]
    exact decide_eq_false (Nat.lt_irrefl x)
  lt_trans x y z hxy hyz := by
    unfold omegaPlusOmegaLtBool at hxy hyz ⊢
    split at hxy <;> split at hyz <;> split <;> simp_all <;> omega
  lt_trichotomy x y := by
    unfold omegaPlusOmegaLtBool
    by_cases h : x % 2 = y % 2
    · rw [if_pos h, if_pos h.symm]
      simp only [decide_eq_true_eq]
      omega
    · have hsym : ¬ (y % 2 = x % 2) := fun hc => h hc.symm
      simp only [h, hsym, ↓reduceIte, decide_eq_true_eq]
      omega
  wf := omegaPlusOmega_wf
  zero := 0
  zero_le x := by
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      unfold WellOrderModel.lt omegaPlusOmegaLtBool
      by_cases hm : 0 % 2 = x % 2
      · simp only [hm, ↓reduceIte, decide_eq_true_eq]; omega
      · simp only [hm, ↓reduceIte, decide_eq_true_eq]; omega
  isSucc x y := decide (y = x + 2)
  isSucc_iff x y := by
    simp only [decide_eq_true_eq]
    constructor
    · intro h; subst h
      refine ⟨?_, ?_⟩
      · unfold WellOrderModel.lt omegaPlusOmegaLtBool
        have hm : x % 2 = (x + 2) % 2 := by omega
        simp only [hm, ↓reduceIte, decide_eq_true_eq]; omega
      · intro z hxz hzy
        change omegaPlusOmegaLtBool x z = true at hxz
        change omegaPlusOmegaLtBool z (x + 2) = true at hzy
        unfold omegaPlusOmegaLtBool at hxz hzy
        split at hxz <;> split at hzy <;> simp_all <;> omega
    · intro ⟨hxy, hno⟩
      unfold WellOrderModel.lt omegaPlusOmegaLtBool at hxy
      by_cases hm : x % 2 = y % 2
      · simp only [hm, ↓reduceIte, decide_eq_true_eq] at hxy
        by_cases heq : y = x + 2
        · exact heq
        · exfalso
          apply hno (x + 2)
          · unfold WellOrderModel.lt omegaPlusOmegaLtBool
            have hm2 : x % 2 = (x + 2) % 2 := by omega
            simp only [hm2, ↓reduceIte, decide_eq_true_eq]; omega
          · unfold WellOrderModel.lt omegaPlusOmegaLtBool
            have hm2 : (x + 2) % 2 = y % 2 := by omega
            simp only [hm2, ↓reduceIte, decide_eq_true_eq]; omega
      · exfalso
        simp only [hm, ↓reduceIte, decide_eq_true_eq] at hxy
        apply hno (x + 2)
        · unfold WellOrderModel.lt omegaPlusOmegaLtBool
          have hm2 : x % 2 = (x + 2) % 2 := by omega
          simp only [hm2, ↓reduceIte, decide_eq_true_eq]; omega
        · unfold WellOrderModel.lt omegaPlusOmegaLtBool
          have hm2 : ¬ ((x + 2) % 2 = y % 2) := by omega
          simp only [hm2, ↓reduceIte, decide_eq_true_eq]; omega

private theorem omegaPlusOmega_obstruction :
    ∃ (M : SuccModel) (w : Nat),
      w ≠ M.zero ∧
      (∀ x, M.isSucc x w = false) ∧
      (∀ (s : Nat → Nat), s 0 = M.zero → (∀ k, M.isSucc (s k) (s (k + 1)) = true) →
        ∀ n, M.toWellOrderModel.lt (s n) w) := by
  refine ⟨omegaPlusOmegaSuccModel, 1, by decide, ?_, ?_⟩
  · intro x
    show decide (1 = x + 2) = false
    exact decide_eq_false (by omega)
  · intro s hs0 hs n
    have hsn : ∀ k, s k = 2 * k := by
      intro k
      induction k with
      | zero => exact hs0
      | succ k ih =>
        have hstep : s (k + 1) = s k + 2 := of_decide_eq_true (hs k)
        omega
    rw [hsn n]
    unfold WellOrderModel.lt omegaPlusOmegaSuccModel omegaPlusOmegaLtBool
    have hne : ¬ ((2 * n) % 2 = 1 % 2) := by omega
    simp only [hne, ↓reduceIte, decide_eq_true_eq]
    omega

/-! ## Part 3: Cantor Normal Forms `CNF`, Constructive `WO(ε₀)`, and `β < ω^β` -/

private theorem preLt_irrefl : ∀ x : PreCNF, preLt x x = false
  | PreCNF.zero => rfl
  | PreCNF.add a b => by
    unfold preLt
    rw [preLt_irrefl a, preLt_irrefl b]
    simp

private theorem preLt_trans : ∀ x y z : PreCNF,
    preLt x y = true → preLt y z = true → preLt x z = true
  | PreCNF.zero, PreCNF.zero, _, hxy, _ => by cases hxy
  | PreCNF.zero, PreCNF.add _ _, PreCNF.zero, _, hyz => by cases hyz
  | PreCNF.zero, PreCNF.add _ _, PreCNF.add _ _, _, _ => rfl
  | PreCNF.add _ _, PreCNF.zero, _, hxy, _ => by cases hxy
  | PreCNF.add _ _, PreCNF.add _ _, PreCNF.zero, _, hyz => by cases hyz
  | PreCNF.add a1 b1, PreCNF.add a2 b2, PreCNF.add a3 b3, hxy, hyz => by
    unfold preLt at hxy hyz ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy hyz ⊢
    rcases hxy with h1 | ⟨rfl, h1⟩
    · rcases hyz with h2 | ⟨rfl, _⟩
      · exact Or.inl (preLt_trans a1 a2 a3 h1 h2)
      · exact Or.inl h1
    · rcases hyz with h2 | ⟨rfl, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, preLt_trans b1 b2 b3 h1 h2⟩

private theorem preLt_asymm {x y : PreCNF} (h1 : preLt x y = true) (h2 : preLt y x = true) : False := by
  have h := preLt_trans x y x h1 h2
  rw [preLt_irrefl x] at h
  cases h

private theorem preLt_trichotomy : ∀ x y : PreCNF,
    preLt x y = true ∨ x = y ∨ preLt y x = true
  | PreCNF.zero, PreCNF.zero => Or.inr (Or.inl rfl)
  | PreCNF.zero, PreCNF.add _ _ => Or.inl rfl
  | PreCNF.add _ _, PreCNF.zero => Or.inr (Or.inr rfl)
  | PreCNF.add a1 b1, PreCNF.add a2 b2 => by
    rcases preLt_trichotomy a1 a2 with ha | rfl | ha
    · left; unfold preLt; simp [ha]
    · rcases preLt_trichotomy b1 b2 with hb | rfl | hb
      · left; unfold preLt; simp [hb]
      · exact Or.inr (Or.inl rfl)
      · right; right; unfold preLt; simp [hb]
    · right; right; unfold preLt; simp [ha]

private theorem isCNF_add_left {a b : PreCNF} (h : isCNF (PreCNF.add a b) = true) :
    isCNF a = true := by
  cases b with
  | zero => exact h
  | add c d =>
    unfold isCNF at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1

private theorem isCNF_add_right {a b : PreCNF} (h : isCNF (PreCNF.add a b) = true) :
    isCNF b = true := by
  cases b with
  | zero => rfl
  | add c d =>
    unfold isCNF at h
    simp only [Bool.and_eq_true] at h
    exact h.1.2

private theorem isCNF_add_exp_ge {a c d : PreCNF} (h : isCNF (PreCNF.add a (PreCNF.add c d)) = true) :
    preLt a c = false := by
  unfold isCNF at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

private theorem preLt_right_of_add : ∀ c d : PreCNF,
    isCNF (PreCNF.add c d) = true → preLt d (PreCNF.add c d) = true := by
  intro c d
  induction d with
  | zero => intro _; rfl
  | add c' d' _ ihd' =>
    intro hcd
    have hle := isCNF_add_exp_ge hcd
    rcases preLt_trichotomy c' c with h' | rfl | h'
    · unfold preLt; simp [h']
    · unfold preLt
      simp [ihd' (isCNF_add_right hcd)]
    · rw [h'] at hle; cases hle

private def leadLe (a : PreCNF) : PreCNF → Prop
  | PreCNF.zero => True
  | PreCNF.add c _ => preLt a c = false

private def preAdd : PreCNF → PreCNF → PreCNF
  | PreCNF.zero, y => y
  | x, PreCNF.zero => x
  | PreCNF.add a1 b1, PreCNF.add a2 b2 =>
    if preLt a1 a2 then PreCNF.add a2 b2
    else PreCNF.add a1 (preAdd b1 (PreCNF.add a2 b2))

private theorem preAdd_zero_right : ∀ x : PreCNF, preAdd x PreCNF.zero = x
  | PreCNF.zero => rfl
  | PreCNF.add _ _ => rfl

private theorem preAdd_isCNF_lead : ∀ x y : PreCNF,
    isCNF x = true → isCNF y = true →
    isCNF (preAdd x y) = true ∧ (∀ a, leadLe a x → leadLe a y → leadLe a (preAdd x y)) := by
  intro x
  induction x with
  | zero =>
    intro y _ hy
    exact ⟨hy, fun _ _ hy' => hy'⟩
  | add a1 b1 _ ihb =>
    intro y hx hy
    cases y with
    | zero =>
      exact ⟨hx, fun _ hx' _ => hx'⟩
    | add a2 b2 =>
      unfold preAdd
      cases hlt : preLt a1 a2 with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hy, fun _ _ hy' => hy'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ha1 := isCNF_add_left hx
        have hb1 := isCNF_add_right hx
        have hrec := ihb (PreCNF.add a2 b2) hb1 hy
        refine ⟨?_, fun a hx' _ => hx'⟩
        have hb1_le : leadLe a1 b1 := by
          cases b1 with
          | zero => trivial
          | add x1 _ => exact isCNF_add_exp_ge hx
        have hlead : leadLe a1 (preAdd b1 (PreCNF.add a2 b2)) :=
          hrec.2 a1 hb1_le hlt
        cases hres : preAdd b1 (PreCNF.add a2 b2) with
        | zero => exact ha1
        | add c d =>
          rw [hres] at hlead
          unfold isCNF
          simp only [Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨⟨ha1, ?_⟩, hlead⟩
          rw [← hres]; exact hrec.1

private theorem preAdd_isCNF {x y : PreCNF} (hx : isCNF x = true) (hy : isCNF y = true) :
    isCNF (preAdd x y) = true :=
  (preAdd_isCNF_lead x y hx hy).1

private theorem preAdd_strictMono_right : ∀ x y1 y2 : PreCNF,
    preLt y1 y2 = true → preLt (preAdd x y1) (preAdd x y2) = true := by
  intro x
  induction x with
  | zero =>
    intro _ _ hlt
    exact hlt
  | add a1 b1 _ ihb =>
    intro y1 y2 hlt
    cases y1 with
    | zero =>
      cases y2 with
      | zero => cases hlt
      | add a2 b2 =>
        rw [preAdd_zero_right]
        unfold preAdd
        cases h12 : preLt a1 a2 with
        | true =>
          simp only [↓reduceIte]
          unfold preLt; simp [h12]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold preLt
          have h0 : preLt PreCNF.zero (PreCNF.add a2 b2) = true := rfl
          have hrec := ihb PreCNF.zero (PreCNF.add a2 b2) h0
          rw [preAdd_zero_right] at hrec
          simp [hrec]
    | add a2 b2 =>
      cases y2 with
      | zero => cases hlt
      | add a3 b3 =>
        unfold preAdd
        unfold preLt at hlt
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
        cases h12 : preLt a1 a2 with
        | true =>
          have h13 : preLt a1 a3 = true := by
            rcases hlt with h23 | ⟨rfl, _⟩
            · exact preLt_trans a1 a2 a3 h12 h23
            · exact h12
          simp only [h13, ↓reduceIte]
          unfold preLt
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact hlt
        | false =>
          cases h13 : preLt a1 a3 with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold preLt; simp [h13]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold preLt
            have hlt' : preLt (PreCNF.add a2 b2) (PreCNF.add a3 b3) = true := by
              unfold preLt
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact hlt
            have hrec := ihb (PreCNF.add a2 b2) (PreCNF.add a3 b3) hlt'
            simp [hrec]

private theorem preAdd_strictMono_right_iff (x y1 y2 : PreCNF) :
    preLt y1 y2 = true ↔ preLt (preAdd x y1) (preAdd x y2) = true := by
  constructor
  · exact preAdd_strictMono_right x y1 y2
  · intro hlt
    rcases preLt_trichotomy y1 y2 with h | rfl | h
    · exact h
    · rw [preLt_irrefl] at hlt; cases hlt
    · exact absurd (preAdd_strictMono_right x y2 y1 h) (fun h2 => preLt_asymm hlt h2)

private theorem preAdd_principal : ∀ b x y : PreCNF,
    preLt x (PreCNF.add b PreCNF.zero) = true →
    preLt y (PreCNF.add b PreCNF.zero) = true →
    preLt (preAdd x y) (PreCNF.add b PreCNF.zero) = true := by
  intro b x
  induction x with
  | zero =>
    intro _ _ hy
    exact hy
  | add a1 b1 _ _ =>
    intro y hx hy
    cases y with
    | zero =>
      rw [preAdd_zero_right]
      exact hx
    | add a2 b2 =>
      unfold preAdd
      cases h12 : preLt a1 a2 with
      | true =>
        simp only [↓reduceIte]
        exact hy
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold preLt at hx ⊢
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        rcases hx with hlt | ⟨_, hzero⟩
        · exact Or.inl hlt
        · cases b1 <;> cases hzero

private theorem preAdd_absorb : ∀ a b y : PreCNF,
    preLt a b = true →
    (PreCNF.add b PreCNF.zero = y ∨ preLt (PreCNF.add b PreCNF.zero) y = true) →
    preAdd (PreCNF.add a PreCNF.zero) y = y := by
  intro a b y hab hy
  cases y with
  | zero =>
    rcases hy with heq | hlt
    · cases heq
    · cases hlt
  | add c d =>
    unfold preAdd
    have hac : preLt a c = true := by
      rcases hy with heq | hlt
      · cases heq; exact hab
      · unfold preLt at hlt
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
        rcases hlt with hbc | ⟨rfl, _⟩
        · exact preLt_trans a b c hab hbc
        · exact hab
    simp [hac]

private theorem preSub_exists : ∀ x y z : PreCNF,
    isCNF x = true → isCNF y = true → isCNF z = true →
    preLt x z = true → preLt z (preAdd x y) = true →
    ∃ y', isCNF y' = true ∧ preLt y' y = true ∧ preAdd x y' = z := by
  intro x
  induction x with
  | zero =>
    intro y z _ _ hz _ hzy
    exact ⟨z, hz, hzy, rfl⟩
  | add a1 b1 _ ihb =>
    intro y z hx hy hz hxz hzy
    cases z with
    | zero => cases hxz
    | add c1 d1 =>
      cases y with
      | zero =>
        rw [preAdd_zero_right] at hzy
        exact absurd hxz (fun h => preLt_asymm h hzy)
      | add a2 b2 =>
        unfold preAdd at hzy
        cases h12 : preLt a1 a2 with
        | true =>
          rw [h12] at hzy
          simp only [↓reduceIte] at hzy
          unfold preLt at hxz
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxz
          rcases hxz with ha1c | ⟨rfl, hb1d⟩
          · refine ⟨PreCNF.add c1 d1, hz, hzy, ?_⟩
            unfold preAdd
            simp [ha1c]
          · have hb1_is := isCNF_add_right hx
            have hd1_is := isCNF_add_right hz
            have hadd_b1 : preAdd b1 (PreCNF.add a2 b2) = PreCNF.add a2 b2 := by
              cases b1 with
              | zero => rfl
              | add u v =>
                unfold preAdd
                have hu : preLt u a2 = true := by
                  have hle := isCNF_add_exp_ge hx
                  rcases preLt_trichotomy u a1 with h | rfl | h
                  · exact preLt_trans u a1 a2 h h12
                  · exact h12
                  · rw [h] at hle; cases hle
                simp [hu]
            have hd1_lt : preLt d1 (preAdd b1 (PreCNF.add a2 b2)) = true := by
              rw [hadd_b1]
              cases d1 with
              | zero => rfl
              | add u v =>
                unfold preLt
                have hu : preLt u a2 = true := by
                  have hle := isCNF_add_exp_ge hz
                  rcases preLt_trichotomy u a1 with h | rfl | h
                  · exact preLt_trans u a1 a2 h h12
                  · exact h12
                  · rw [h] at hle; cases hle
                simp [hu]
            rcases ihb (PreCNF.add a2 b2) d1 hb1_is hy hd1_is hb1d hd1_lt with ⟨y', hy'_is, hy'_lt, hy'_eq⟩
            refine ⟨y', hy'_is, hy'_lt, ?_⟩
            cases y' with
            | zero =>
              rw [preAdd_zero_right] at hy'_eq
              rw [preAdd_zero_right, hy'_eq]
            | add u v =>
              unfold preAdd
              have hnotlt : preLt a1 u = false := by
                cases hlt : preLt a1 u with
                | false => rfl
                | true =>
                  exfalso
                  have heq_d1 : preAdd b1 (PreCNF.add u v) = PreCNF.add u v := by
                    cases b1 with
                    | zero => rfl
                    | add w t =>
                      unfold preAdd
                      have hw : preLt w u = true := by
                        have hle := isCNF_add_exp_ge hx
                        rcases preLt_trichotomy w a1 with h | rfl | h
                        · exact preLt_trans w a1 u h hlt
                        · exact hlt
                        · rw [h] at hle; cases hle
                      simp [hw]
                  rw [heq_d1] at hy'_eq
                  rw [← hy'_eq] at hz
                  have hle := isCNF_add_exp_ge hz
                  rw [hlt] at hle
                  cases hle
              simp only [hnotlt, Bool.false_eq_true, ↓reduceIte]; rw [hy'_eq]
        | false =>
          rw [h12] at hzy
          simp only [Bool.false_eq_true, ↓reduceIte] at hzy
          unfold preLt at hxz hzy
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxz hzy
          rcases hxz with ha1c | ⟨rfl, hb1d⟩
          · rcases hzy with hca1 | ⟨rfl, _⟩
            · exact absurd ha1c (fun h => preLt_asymm h hca1)
            · exact absurd ha1c (fun h => preLt_asymm h h)
          · rcases hzy with ha1a1 | ⟨_, hd1lt⟩
            · rw [preLt_irrefl] at ha1a1; cases ha1a1
            · have hb1_is := isCNF_add_right hx
              have hd1_is := isCNF_add_right hz
              rcases ihb (PreCNF.add a2 b2) d1 hb1_is hy hd1_is hb1d hd1lt with ⟨y', hy'_is, hy'_lt, hy'_eq⟩
              refine ⟨y', hy'_is, hy'_lt, ?_⟩
              cases y' with
              | zero =>
                rw [preAdd_zero_right] at hy'_eq
                rw [preAdd_zero_right, hy'_eq]
              | add u v =>
                unfold preAdd
                have hnotlt : preLt a1 u = false := by
                  cases hlt : preLt a1 u with
                  | false => rfl
                  | true =>
                    exfalso
                    unfold preLt at hy'_lt
                    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy'_lt
                    rcases hy'_lt with hua2 | ⟨rfl, _⟩
                    · have h12' := preLt_trans a1 u a2 hlt hua2
                      rw [h12'] at h12; cases h12
                    · rw [hlt] at h12; cases h12
                simp only [hnotlt, Bool.false_eq_true, ↓reduceIte]; rw [hy'_eq]

private def cnfZero : CNF := ⟨PreCNF.zero, rfl⟩

private def cnfAdd (x y : CNF) : CNF :=
  ⟨preAdd x.val y.val, preAdd_isCNF x.property y.property⟩

private theorem preAdd_omegaPow_eq {u r : PreCNF} (hw : isCNF (PreCNF.add u r) = true) :
    preAdd (PreCNF.add u PreCNF.zero) r = PreCNF.add u r := by
  cases r with
  | zero => rfl
  | add u' r' =>
    unfold preAdd
    have hle := isCNF_add_exp_ge hw
    simp [hle]
    rfl

private theorem acc_cnfZero : Acc cnfLt cnfZero := by
  refine Acc.intro cnfZero (fun z hz => ?_)
  cases z with
  | mk v _ =>
    cases v <;> cases hz

private theorem acc_cnfAdd {x y : CNF} (hx : Acc cnfLt x) (hy : Acc cnfLt y) :
    Acc cnfLt (cnfAdd x y) := by
  induction hy with
  | intro y _ ih =>
    refine Acc.intro (cnfAdd x y) (fun z hz => ?_)
    rcases preLt_trichotomy z.val x.val with hzx | heq | hxz
    · exact hx.inv hzx
    · have hzx_eq : z = x := Subtype.ext heq
      rw [hzx_eq]
      exact hx
    · rcases preSub_exists x.val y.val z.val x.property y.property z.property hxz hz with
        ⟨y', hy'_is, hy'_lt, hy'_eq⟩
      have hacc := ih ⟨y', hy'_is⟩ hy'_lt
      have heq_z : cnfAdd x ⟨y', hy'_is⟩ = z := Subtype.ext hy'_eq
      rw [← heq_z]
      exact hacc

private theorem acc_cnfOmegaPow {a : CNF} (ha : Acc cnfLt a) :
    Acc cnfLt (cnfOmegaPow a) := by
  induction ha with
  | intro a _ ih =>
    refine Acc.intro (cnfOmegaPow a) (fun z hz => ?_)
    rcases z with ⟨v, hv⟩
    have haux : ∀ w : PreCNF, (hw : isCNF w = true) →
        preLt w (PreCNF.add a.val PreCNF.zero) = true → Acc cnfLt ⟨w, hw⟩ := by
      intro w
      induction w with
      | zero =>
        intro _ _
        exact acc_cnfZero
      | add u r _ ihr =>
        intro hw hlt
        unfold preLt at hlt
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
        rcases hlt with hua | ⟨_, hzero⟩
        · have hu_is := isCNF_add_left hw
          have hr_is := isCNF_add_right hw
          have hacc_u : Acc cnfLt (cnfOmegaPow ⟨u, hu_is⟩) := ih ⟨u, hu_is⟩ hua
          have hr_lt : preLt r (PreCNF.add a.val PreCNF.zero) = true := by
            cases r with
            | zero => rfl
            | add u' r' =>
              unfold preLt
              have hle := isCNF_add_exp_ge hw
              have hu'a : preLt u' a.val = true := by
                rcases preLt_trichotomy u' u with h | rfl | h
                · exact preLt_trans u' u a.val h hua
                · exact hua
                · rw [h] at hle; cases hle
              simp [hu'a]
          have hacc_r : Acc cnfLt ⟨r, hr_is⟩ := ihr hr_is hr_lt
          have hacc_sum := acc_cnfAdd hacc_u hacc_r
          have heq : cnfAdd (cnfOmegaPow ⟨u, hu_is⟩) ⟨r, hr_is⟩ = ⟨PreCNF.add u r, hw⟩ :=
            Subtype.ext (preAdd_omegaPow_eq hw)
          rw [← heq]
          exact hacc_sum
        · cases r <;> cases hzero
    exact haux v hv hz

private theorem wf_cnfLt : WellFounded cnfLt := by
  refine WellFounded.intro (fun x => ?_)
  rcases x with ⟨v, hv⟩
  have haux : ∀ w : PreCNF, (hw : isCNF w = true) → Acc cnfLt ⟨w, hw⟩ := by
    intro w
    induction w with
    | zero =>
      intro _
      exact acc_cnfZero
    | add u r ihu ihr =>
      intro hw
      have hu_is := isCNF_add_left hw
      have hr_is := isCNF_add_right hw
      have hacc_u := acc_cnfOmegaPow (ihu hu_is)
      have hacc_r := ihr hr_is
      have hacc_sum := acc_cnfAdd hacc_u hacc_r
      have heq : cnfAdd (cnfOmegaPow ⟨u, hu_is⟩) ⟨r, hr_is⟩ = ⟨PreCNF.add u r, hw⟩ :=
        Subtype.ext (preAdd_omegaPow_eq hw)
      rw [← heq]
      exact hacc_sum
  exact haux v hv

private theorem preLt_omegaPow : ∀ a : PreCNF, preLt a (PreCNF.add a PreCNF.zero) = true
  | PreCNF.zero => rfl
  | PreCNF.add u r => by
    have ih := preLt_omegaPow u
    have hle : preLt (PreCNF.add u PreCNF.zero) (PreCNF.add u r) = true ∨
               PreCNF.add u PreCNF.zero = PreCNF.add u r := by
      cases r with
      | zero => exact Or.inr rfl
      | add _ _ =>
        left
        unfold preLt
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨trivial, rfl⟩
    have hu : preLt u (PreCNF.add u r) = true := by
      rcases hle with h | h
      · exact preLt_trans u (PreCNF.add u PreCNF.zero) (PreCNF.add u r) ih h
      · rw [← h]; exact ih
    unfold preLt
    simp [hu]

private theorem preLt_left_of_add (u r : PreCNF) : preLt u (PreCNF.add u r) = true := by
  have h1 := preLt_omegaPow u
  cases r with
  | zero => exact h1
  | add _ _ =>
    refine preLt_trans u (PreCNF.add u PreCNF.zero) (PreCNF.add u _) h1 ?_
    unfold preLt
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨trivial, rfl⟩

private theorem cnfLt_omegaPow (a : CNF) : cnfLt a (cnfOmegaPow a) :=
  preLt_omegaPow a.val

/-! ## Part 4: Uniform Canonical Coding and Clarification up to `ε₀` -/

private theorem isAdd_le_left (M : ExpClarifiedModel) {x y z : Nat}
    (h : M.isAdd x y z = true) : x = z ∨ M.toWellOrderModel.lt x z := by
  rcases M.zero_le y with rfl | hpos
  · exact Or.inl (M.isAdd_unique x M.zero x z (M.isAdd_zero_right x) h)
  · exact Or.inr ((M.isAdd_strictMono_right x M.zero x y z (M.isAdd_zero_right x) h).mp hpos)

private theorem decomp_unique (M : ExpClarifiedModel) {x a1 p1 r1 a2 p2 r2 : Nat}
    (hp1 : M.isOmegaPow a1 p1 = true) (hadd1 : M.isAdd p1 r1 x = true)
    (hr1 : M.toWellOrderModel.lt r1 x)
    (hp2 : M.isOmegaPow a2 p2 = true) (hadd2 : M.isAdd p2 r2 x = true)
    (hr2 : M.toWellOrderModel.lt r2 x) :
    a1 = a2 ∧ p1 = p2 ∧ r1 = r2 := by
  have hnotlt : ∀ {u1 q1 s1 u2 q2 s2 : Nat},
      M.isOmegaPow u1 q1 = true → M.isAdd q1 s1 x = true → M.toWellOrderModel.lt s1 x →
      M.isOmegaPow u2 q2 = true → M.isAdd q2 s2 x = true →
      M.toWellOrderModel.lt u1 u2 → False := by
    intro u1 q1 s1 u2 q2 s2 hq1 ha1 hs1 hq2 ha2 hu12
    have hq12 : M.toWellOrderModel.lt q1 q2 := (M.isOmegaPow_strictMono u1 q1 u2 q2 hq1 hq2).mp hu12
    have hq2x : q2 = x ∨ M.toWellOrderModel.lt q2 x := isAdd_le_left M ha2
    rcases M.lt_trichotomy s1 q2 with hs1lt | hs1eq | hs1gt
    · have hxq2 : M.toWellOrderModel.lt x q2 := M.isAdd_principal u2 q2 q1 s1 x hq2 hq12 hs1lt ha1
      rcases hq2x with rfl | hq2lt
      · exact wo_lt_asymm M.toWellOrderModel hxq2 hxq2
      · exact wo_lt_asymm M.toWellOrderModel hxq2 hq2lt
    · have habs := M.isAdd_absorb u1 q1 u2 q2 s1 hq1 hq2 hu12 (Or.inl hs1eq.symm)
      have heq := M.isAdd_unique q1 s1 s1 x habs ha1
      rw [heq] at hs1
      exact wo_lt_asymm M.toWellOrderModel hs1 hs1
    · have habs := M.isAdd_absorb u1 q1 u2 q2 s1 hq1 hq2 hu12 (Or.inr hs1gt)
      have heq := M.isAdd_unique q1 s1 s1 x habs ha1
      rw [heq] at hs1
      exact wo_lt_asymm M.toWellOrderModel hs1 hs1
  have ha : a1 = a2 := by
    rcases M.lt_trichotomy a1 a2 with hlt | heq | hgt
    · exact absurd hlt (hnotlt hp1 hadd1 hr1 hp2 hadd2)
    · exact heq
    · exact absurd hgt (hnotlt hp2 hadd2 hr2 hp1 hadd1)
  subst ha
  have hp : p1 = p2 := M.isOmegaPow_unique a1 p1 p2 hp1 hp2
  subst hp
  have hr : r1 = r2 := by
    rcases M.lt_trichotomy r1 r2 with hlt | heq | hgt
    · have h := (M.isAdd_strictMono_right p1 r1 x r2 x hadd1 hadd2).mp hlt
      exact absurd h (fun hh => wo_lt_asymm M.toWellOrderModel hh hh)
    · exact heq
    · have h := (M.isAdd_strictMono_right p1 r2 x r1 x hadd2 hadd1).mp hgt
      exact absurd h (fun hh => wo_lt_asymm M.toWellOrderModel hh hh)
  exact ⟨rfl, rfl, hr⟩

private def isDecompCode (M : ExpClarifiedModel) (x c : Nat) : Bool :=
  let a := (unpair c).1
  let pr := unpair (unpair c).2
  M.ltBool a x && M.isOmegaPow a pr.1 && M.isAdd pr.1 pr.2 x && M.ltBool pr.2 x

private theorem isDecompCode_ex (M : ExpClarifiedModel) (x : Nat) (hx : x ≠ M.zero) :
    ∃ c, isDecompCode M x c = true := by
  rcases M.cnf_decomp x hx with ⟨a, p, r, ha, hp, hadd, hr⟩
  refine ⟨pair a (pair p r), ?_⟩
  unfold isDecompCode
  rw [unpair_pair, unpair_pair]
  have ha' : M.ltBool a x = true := ha
  have hr' : M.ltBool r x = true := hr
  simp [ha', hp, hadd, hr']

private def findDecomp (M : ExpClarifiedModel) (x : Nat) (hx : x ≠ M.zero) : Nat :=
  (findNat (isDecompCode M x) (isDecompCode_ex M x hx)).val

private theorem findDecomp_prop (M : ExpClarifiedModel) (x : Nat) (hx : x ≠ M.zero) :
    isDecompCode M x (findDecomp M x hx) = true :=
  (findNat (isDecompCode M x) (isDecompCode_ex M x hx)).property

private def decodePreAux (M : ExpClarifiedModel) (x : Nat) (h : Acc M.toWellOrderModel.lt x) :
    PreCNF :=
  Acc.rec (motive := fun u _ => PreCNF)
    (fun u _ ih =>
      if hu : u = M.zero then PreCNF.zero
      else
        let c := findDecomp M u hu
        let a := (unpair c).1
        let r := (unpair (unpair c).2).2
        have hprop : isDecompCode M u c = true := findDecomp_prop M u hu
        have ha : M.toWellOrderModel.lt a u := by
          unfold isDecompCode at hprop
          simp only [Bool.and_eq_true] at hprop
          exact hprop.1.1.1
        have hr : M.toWellOrderModel.lt r u := by
          unfold isDecompCode at hprop
          simp only [Bool.and_eq_true] at hprop
          exact hprop.2
        PreCNF.add (ih a ha) (ih r hr))
    h

private theorem decodePreAux_irrel (M : ExpClarifiedModel)
    (x : Nat) (h1 h2 : Acc M.toWellOrderModel.lt x) :
    decodePreAux M x h1 = decodePreAux M x h2 :=
  rfl

private def decodePre (M : ExpClarifiedModel) (x : Nat) : PreCNF :=
  decodePreAux M x (M.wf.apply x)

private theorem decodePreAux_zero (M : ExpClarifiedModel) (h : Acc M.toWellOrderModel.lt M.zero) :
    decodePreAux M M.zero h = PreCNF.zero := by
  cases h with
  | intro _ ih =>
    change (if hu : M.zero = M.zero then PreCNF.zero else _) = PreCNF.zero
    rw [dif_pos rfl]

private theorem decodePre_zero (M : ExpClarifiedModel) :
    decodePre M M.zero = PreCNF.zero :=
  decodePreAux_zero M (M.wf.apply M.zero)

private theorem decodePreAux_ne (M : ExpClarifiedModel) {x : Nat} (hx : x ≠ M.zero)
    (h : Acc M.toWellOrderModel.lt x)
    (ha : M.toWellOrderModel.lt (unpair (findDecomp M x hx)).1 x)
    (hr : M.toWellOrderModel.lt (unpair (unpair (findDecomp M x hx)).2).2 x) :
    decodePreAux M x h =
      PreCNF.add (decodePreAux M (unpair (findDecomp M x hx)).1 (h.inv ha))
                 (decodePreAux M (unpair (unpair (findDecomp M x hx)).2).2 (h.inv hr)) := by
  cases h with
  | intro _ _ =>
    show (if hu : x = M.zero then PreCNF.zero else _) = _
    rw [dif_neg hx]
    rfl

private theorem decodePre_of_decomp (M : ExpClarifiedModel) {x a p r : Nat}
    (hx : x ≠ M.zero)
    (hp : M.isOmegaPow a p = true) (hadd : M.isAdd p r x = true)
    (hr : M.toWellOrderModel.lt r x) :
    decodePre M x = PreCNF.add (decodePre M a) (decodePre M r) := by
  have hprop : isDecompCode M x (findDecomp M x hx) = true := findDecomp_prop M x hx
  unfold isDecompCode at hprop
  simp only [Bool.and_eq_true] at hprop
  have hstep := decodePreAux_ne M hx (M.wf.apply x) hprop.1.1.1 hprop.2
  have huniq := decomp_unique M hprop.1.1.2 hprop.1.2 hprop.2 hp hadd hr
  have ha_eq : (unpair (findDecomp M x hx)).1 = a := huniq.1
  have hr_eq : (unpair (unpair (findDecomp M x hx)).2).2 = r := huniq.2.2
  unfold decodePre
  rw [hstep]
  congr 1
  · subst ha_eq
    exact decodePreAux_irrel M _ _ _
  · subst hr_eq
    exact decodePreAux_irrel M _ _ _

private theorem decodePre_strictMono (M : ExpClarifiedModel) :
    ∀ x y, M.toWellOrderModel.lt x y ↔ preLt (decodePre M x) (decodePre M y) = true := by
  intro x
  refine M.wf.induction (C := fun u => ∀ y, M.toWellOrderModel.lt u y ↔
      preLt (decodePre M u) (decodePre M y) = true) x (fun u ihu => ?_)
  intro y
  by_cases hu : u = M.zero
  · subst hu
    rw [decodePre_zero]
    by_cases hy : y = M.zero
    · subst hy
      rw [decodePre_zero]
      constructor
      · intro h; exact absurd h (fun hh => wo_lt_asymm M.toWellOrderModel hh hh)
      · intro h; cases h
    · rcases M.cnf_decomp y hy with ⟨b, q, s, _, hq, hadd, hs⟩
      rw [decodePre_of_decomp M hy hq hadd hs]
      rcases M.zero_le y with rfl | hlt
      · exact absurd rfl hy
      · exact ⟨fun _ => rfl, fun _ => hlt⟩
  · by_cases hy : y = M.zero
    · subst hy
      rcases M.cnf_decomp u hu with ⟨a, p, r, _, hp, hadd, hr⟩
      rw [decodePre_zero, decodePre_of_decomp M hu hp hadd hr]
      constructor
      · intro h
        rcases M.zero_le u with rfl | hlt
        · exact absurd rfl hu
        · exact absurd h (fun hh => wo_lt_asymm M.toWellOrderModel hlt hh)
      · intro h; cases h
    · rcases M.cnf_decomp u hu with ⟨a, p, r, ha, hp, hadd1, hr⟩
      rcases M.cnf_decomp y hy with ⟨b, q, s, _, hq, hadd2, hs⟩
      rw [decodePre_of_decomp M hu hp hadd1 hr, decodePre_of_decomp M hy hq hadd2 hs]
      have h_ab : M.toWellOrderModel.lt a b ↔ preLt (decodePre M a) (decodePre M b) = true := ihu a ha b
      have h_rs : M.toWellOrderModel.lt r s ↔ preLt (decodePre M r) (decodePre M s) = true := ihu r hr s
      have hab_imp_uy : M.toWellOrderModel.lt a b → M.toWellOrderModel.lt u y := by
        intro hab
        have hpq : M.toWellOrderModel.lt p q := (M.isOmegaPow_strictMono a p b q hp hq).mp hab
        have hrq : M.toWellOrderModel.lt r q := by
          rcases M.lt_trichotomy r q with hlt | heq | hgt
          · exact hlt
          · exfalso
            have habs := M.isAdd_absorb a p b q r hp hq hab (Or.inl heq.symm)
            have heq' := M.isAdd_unique p r r u habs hadd1
            rw [heq'] at hr
            exact wo_lt_asymm M.toWellOrderModel hr hr
          · exfalso
            have habs := M.isAdd_absorb a p b q r hp hq hab (Or.inr hgt)
            have heq' := M.isAdd_unique p r r u habs hadd1
            rw [heq'] at hr
            exact wo_lt_asymm M.toWellOrderModel hr hr
        have huq : M.toWellOrderModel.lt u q := M.isAdd_principal b q p r u hq hpq hrq hadd1
        rcases isAdd_le_left M hadd2 with rfl | hqy
        · exact huq
        · exact M.lt_trans u q y huq hqy
      have hba_imp_yu : M.toWellOrderModel.lt b a → M.toWellOrderModel.lt y u := by
        intro hba
        have hqp : M.toWellOrderModel.lt q p := (M.isOmegaPow_strictMono b q a p hq hp).mp hba
        have hsp : M.toWellOrderModel.lt s p := by
          rcases M.lt_trichotomy s p with hlt | heq | hgt
          · exact hlt
          · exfalso
            have habs := M.isAdd_absorb b q a p s hq hp hba (Or.inl heq.symm)
            have heq' := M.isAdd_unique q s s y habs hadd2
            rw [heq'] at hs
            exact wo_lt_asymm M.toWellOrderModel hs hs
          · exfalso
            have habs := M.isAdd_absorb b q a p s hq hp hba (Or.inr hgt)
            have heq' := M.isAdd_unique q s s y habs hadd2
            rw [heq'] at hs
            exact wo_lt_asymm M.toWellOrderModel hs hs
        have hyp : M.toWellOrderModel.lt y p := M.isAdd_principal a p q s y hp hqp hsp hadd2
        rcases isAdd_le_left M hadd1 with rfl | hpu
        · exact hyp
        · exact M.lt_trans y p u hyp hpu
      rcases M.lt_trichotomy a b with hab | rfl | hba
      · have hdab := h_ab.mp hab
        have huy := hab_imp_uy hab
        constructor
        · intro _; unfold preLt; simp [hdab]
        · intro _; exact huy
      · have hpq : p = q := M.isOmegaPow_unique a p q hp hq
        subst hpq
        unfold preLt
        simp only [preLt_irrefl, Bool.false_or, decide_true, Bool.true_and]
        exact (M.isAdd_strictMono_right p r u s y hadd1 hadd2).symm.trans h_rs
      · have hyu := hba_imp_yu hba
        have hbu : M.toWellOrderModel.lt b u := M.lt_trans b a u hba ha
        have h_ba := ihu b hbu a
        have hnot_ab : preLt (decodePre M a) (decodePre M b) = false := by
          cases h : preLt (decodePre M a) (decodePre M b) with
          | false => rfl
          | true => exact absurd (h_ab.mpr h) (fun hab => wo_lt_asymm M.toWellOrderModel hab hba)
        have hne_ab : decodePre M a ≠ decodePre M b := by
          intro heq
          have := h_ba.mp hba
          rw [heq, preLt_irrefl] at this
          cases this
        constructor
        · intro huy; exact absurd huy (fun h => wo_lt_asymm M.toWellOrderModel h hyu)
        · intro hlt
          unfold preLt at hlt
          simp [hnot_ab, hne_ab] at hlt

private theorem decodePre_inj (M : ExpClarifiedModel) {x y : Nat}
    (h : decodePre M x = decodePre M y) : x = y := by
  rcases M.lt_trichotomy x y with hlt | heq | hgt
  · have h1 := (decodePre_strictMono M x y).mp hlt
    rw [h, preLt_irrefl] at h1; cases h1
  · exact heq
  · have h1 := (decodePre_strictMono M y x).mp hgt
    rw [h, preLt_irrefl] at h1; cases h1

private theorem decodePre_isCNF (M : ExpClarifiedModel) :
    ∀ x, isCNF (decodePre M x) = true := by
  intro x
  refine M.wf.induction (C := fun u => isCNF (decodePre M u) = true) x (fun u ih => ?_)
  by_cases hu : u = M.zero
  · subst hu; rw [decodePre_zero]; rfl
  · rcases M.cnf_decomp u hu with ⟨a, p, r, ha, hp, hadd, hr⟩
    rw [decodePre_of_decomp M hu hp hadd hr]
    have hca := ih a ha
    have hcr := ih r hr
    by_cases hr0 : r = M.zero
    · subst hr0; rw [decodePre_zero]; exact hca
    · rcases M.cnf_decomp r hr0 with ⟨a', p', r', _, hp', hadd', hr'⟩
      have hdecr := decodePre_of_decomp M hr0 hp' hadd' hr'
      rw [hdecr] at hcr ⊢
      unfold isCNF
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨hca, hcr⟩, ?_⟩
      cases hlt : preLt (decodePre M a) (decodePre M a') with
      | false => rfl
      | true =>
        exfalso
        have haa' : M.toWellOrderModel.lt a a' := (decodePre_strictMono M a a').mpr hlt
        have hp'r : p' = r ∨ M.toWellOrderModel.lt p' r := isAdd_le_left M hadd'
        have habs := M.isAdd_absorb a p a' p' r hp hp' haa' hp'r
        have heq := M.isAdd_unique p r r u habs hadd
        rw [heq] at hr
        exact wo_lt_asymm M.toWellOrderModel hr hr

private def decode (M : ExpClarifiedModel) (x : Nat) : CNF :=
  ⟨decodePre M x, decodePre_isCNF M x⟩

private theorem decode_strictMono (M : ExpClarifiedModel) (x y : Nat) :
    M.toWellOrderModel.lt x y ↔ cnfLt (decode M x) (decode M y) :=
  decodePre_strictMono M x y

private theorem decode_omegaPow (M : ExpClarifiedModel) {a p : Nat}
    (hp : M.isOmegaPow a p = true) :
    decode M p = cnfOmegaPow (decode M a) := by
  have hp_ne : p ≠ M.zero := (wo_lt_ne M.toWellOrderModel (M.zero_lt_omegaPow a p hp)).symm
  have hzero_lt : M.toWellOrderModel.lt M.zero p := M.zero_lt_omegaPow a p hp
  apply Subtype.ext
  show decodePre M p = PreCNF.add (decodePre M a) PreCNF.zero
  rw [decodePre_of_decomp M hp_ne hp (M.isAdd_zero_right p) hzero_lt, decodePre_zero]

private theorem decode_downward_closed (M : ExpClarifiedModel) :
    ∀ t : CNF, ∀ x : Nat, cnfLt t (decode M x) → ∃ y, decode M y = t := by
  intro t
  rcases t with ⟨v, hv⟩
  have haux : ∀ w : PreCNF, (hw : isCNF w = true) →
      ∀ x : Nat, preLt w (decodePre M x) = true → ∃ y, decodePre M y = w := by
    intro w
    induction w with
    | zero =>
      intro _ _ _
      exact ⟨M.zero, decodePre_zero M⟩
    | add t1 t2 iht1 iht2 =>
      intro hw x hlt
      by_cases hx : x = M.zero
      · subst hx; rw [decodePre_zero] at hlt; cases hlt
      · rcases M.cnf_decomp x hx with ⟨a, p, r, _, hp, hadd, hr⟩
        have hdx := decodePre_of_decomp M hx hp hadd hr
        rw [hdx] at hlt
        unfold preLt at hlt
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
        have ht1_is := isCNF_add_left hw
        have ht2_is := isCNF_add_right hw
        have ht2_lt_t : preLt t2 (PreCNF.add t1 t2) = true := preLt_right_of_add t1 t2 hw
        have ht2_lt_x : preLt t2 (decodePre M x) = true := by
          apply preLt_trans t2 (PreCNF.add t1 t2) (decodePre M x) ht2_lt_t
          rw [hdx]
          unfold preLt
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact hlt
        rcases iht2 ht2_is x ht2_lt_x with ⟨s, hs⟩
        have hstep_add : ∀ {b q : Nat},
            M.isOmegaPow b q = true →
            decodePre M b = t1 →
            ∀ {y : Nat}, M.isAdd q s y = true →
            decodePre M y = PreCNF.add t1 t2 := by
          intro b q hq hb y hyadd
          have hy_ne : y ≠ M.zero := by
            intro hy0; subst hy0
            have hq0 := M.zero_lt_omegaPow b q hq
            rcases isAdd_le_left M hyadd with rfl | hlt0
            · exact wo_lt_asymm M.toWellOrderModel hq0 hq0
            · exact wo_lt_asymm M.toWellOrderModel hq0 hlt0
          have hs_lt_y : M.toWellOrderModel.lt s y := by
            by_cases hs0 : s = M.zero
            · subst hs0
              have heq := M.isAdd_unique q M.zero q y (M.isAdd_zero_right q) hyadd
              rw [← heq]
              exact M.zero_lt_omegaPow b q hq
            · rcases M.cnf_decomp s hs0 with ⟨b', q', s', _, hq', hadd', hs'⟩
              have hds := decodePre_of_decomp M hs0 hq' hadd' hs'
              rw [hs] at hds
              have hle_b'b : b' = b ∨ M.toWellOrderModel.lt b' b := by
                cases t2 with
                | zero => cases hds
                | add u v =>
                  cases hds
                  have hle := isCNF_add_exp_ge hw
                  rcases M.lt_trichotomy b' b with h | h | h
                  · exact Or.inr h
                  · exact Or.inl h
                  · exfalso
                    have hlt' := (decodePre_strictMono M b b').mp h
                    rw [hb] at hlt'
                    rw [hlt'] at hle
                    cases hle
              rcases hle_b'b with rfl | hb'b
              · have hqq' : q' = q := M.isOmegaPow_unique b' q' q hq' hq
                subst hqq'
                exact (M.isAdd_strictMono_right q' s' s s y hadd' hyadd).mp hs'
              · have hq_dec : decodePre M q = PreCNF.add t1 PreCNF.zero := by
                  have h := congrArg Subtype.val (decode_omegaPow M hq)
                  simpa [decode, cnfOmegaPow, hb] using h
                have hs_lt_q : M.toWellOrderModel.lt s q := by
                  refine (decodePre_strictMono M s q).mpr ?_
                  rw [hs, hq_dec]
                  cases t2 with
                  | zero => rfl
                  | add u v =>
                    cases hds
                    unfold preLt
                    have hlt' := (decodePre_strictMono M b' b).mp hb'b
                    rw [hb] at hlt'
                    simp [hlt']
                rcases isAdd_le_left M hyadd with rfl | hqy
                · exact hs_lt_q
                · exact M.lt_trans s q y hs_lt_q hqy
          rw [decodePre_of_decomp M hy_ne hq hyadd hs_lt_y, hb, hs]
        rcases hlt with ht1a | ⟨ht1eq, ht2r⟩
        · rcases iht1 ht1_is a ht1a with ⟨b, hb⟩
          have hba : M.toWellOrderModel.lt b a := (decodePre_strictMono M b a).mpr (by rw [hb]; exact ht1a)
          rcases M.omegaPow_down a p b hp hba with ⟨q, hq⟩
          have hqp : M.toWellOrderModel.lt q p := (M.isOmegaPow_strictMono b q a p hq hp).mp hba
          have hp_dec : decodePre M p = PreCNF.add (decodePre M a) PreCNF.zero :=
            congrArg Subtype.val (decode_omegaPow M hp)
          have hs_lt_p : M.toWellOrderModel.lt s p := by
            refine (decodePre_strictMono M s p).mpr ?_
            rw [hs, hp_dec]
            cases t2 with
            | zero => rfl
            | add u v =>
              unfold preLt
              have hle := isCNF_add_exp_ge hw
              have hua : preLt u (decodePre M a) = true := by
                rcases preLt_trichotomy u t1 with hu | rfl | hu
                · exact preLt_trans u t1 (decodePre M a) hu ht1a
                · exact ht1a
                · rw [hu] at hle; cases hle
              simp [hua]
          rcases M.add_closed_below_pow a p q s hp hqp hs_lt_p with ⟨y, hyadd⟩
          exact ⟨y, hstep_add hq hb hyadd⟩
        · have hsr : M.toWellOrderModel.lt s r := (decodePre_strictMono M s r).mpr (by rw [hs]; exact ht2r)
          rcases M.add_down_right p r x s hadd hsr with ⟨y, hyadd⟩
          exact ⟨y, hstep_add hp ht1eq.symm hyadd⟩
  intro x hlt
  rcases haux v hv x hlt with ⟨y, hy⟩
  exact ⟨y, Subtype.ext hy⟩

private theorem decode_iso_invariant (M N : ExpClarifiedModel) (f : Nat → Nat)
    (hf : IsOrderIso M.toWellOrderModel N.toWellOrderModel f) :
    ∀ x, decode N (f x) = decode M x := by
  intro x
  refine M.wf.induction (C := fun u => decode N (f u) = decode M u) x (fun u ih => ?_)
  rcases preLt_trichotomy (decode N (f u)).val (decode M u).val with hlt | heq | hgt
  · exfalso
    rcases decode_downward_closed M (decode N (f u)) u hlt with ⟨y, hy⟩
    have hyu : M.toWellOrderModel.lt y u := (decode_strictMono M y u).mpr (by rw [hy]; exact hlt)
    have heq_y : decode N (f y) = decode M y := ih y hyu
    rw [hy] at heq_y
    have hfy_fu : f y = f u := decodePre_inj N (congrArg Subtype.val heq_y)
    have hyu_eq : y = u := wo_iso_inj M.toWellOrderModel N.toWellOrderModel f hf hfy_fu
    subst hyu_eq
    exact wo_lt_asymm M.toWellOrderModel hyu hyu
  · exact Subtype.ext heq
  · exfalso
    rcases decode_downward_closed N (decode M u) (f u) hgt with ⟨z, hz⟩
    rcases hf.2 z with ⟨y, rfl⟩
    have hfy_fu : N.toWellOrderModel.lt (f y) (f u) := (decode_strictMono N (f y) (f u)).mpr (by rw [hz]; exact hgt)
    have hyu : M.toWellOrderModel.lt y u := (hf.1 y u).mpr hfy_fu
    have heq_y : decode N (f y) = decode M y := ih y hyu
    rw [hz] at heq_y
    have hyu_eq : y = u := decodePre_inj M (congrArg Subtype.val heq_y.symm)
    subst hyu_eq
    exact wo_lt_asymm M.toWellOrderModel hyu hyu

/-! ## Part 5: Concrete Non-Degenerate Models (`ε₀` and `ω`) -/

private def encodePre : PreCNF → Nat
  | PreCNF.zero => 0
  | PreCNF.add a b => pair (encodePre a) (encodePre b) + 1

private def decodePreNat : Nat → PreCNF
  | 0 => PreCNF.zero
  | n + 1 =>
    let ab := unpair n
    have _ : ab.1 < n + 1 := Nat.lt_succ_of_le (unpair_fst_le n)
    have _ : ab.2 < n + 1 := Nat.lt_succ_of_le (unpair_snd_le n)
    PreCNF.add (decodePreNat ab.1) (decodePreNat ab.2)
termination_by n => n

private theorem decodePreNat_zero : decodePreNat 0 = PreCNF.zero := by
  rw [decodePreNat]

private theorem decodePreNat_encodePre : ∀ t : PreCNF, decodePreNat (encodePre t) = t
  | PreCNF.zero => decodePreNat_zero
  | PreCNF.add a b => by
    unfold encodePre
    rw [decodePreNat]
    simp only [unpair_pair]
    rw [decodePreNat_encodePre a, decodePreNat_encodePre b]

private theorem encodePre_decodePreNat : ∀ n : Nat, encodePre (decodePreNat n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [decodePreNat_zero]; rfl
    | succ k =>
      rw [decodePreNat]
      unfold encodePre
      have h1 : (unpair k).1 < k + 1 := Nat.lt_succ_of_le (unpair_fst_le k)
      have h2 : (unpair k).2 < k + 1 := Nat.lt_succ_of_le (unpair_snd_le k)
      rw [ih (unpair k).1 h1, ih (unpair k).2 h2, pair_unpair]

private def natToPreCNF : Nat → PreCNF
  | 0 => PreCNF.zero
  | n + 1 => PreCNF.add PreCNF.zero (natToPreCNF n)

private theorem natToPreCNF_isCNF : ∀ n, isCNF (natToPreCNF n) = true
  | 0 => rfl
  | n + 1 => by
    cases n with
    | zero => rfl
    | succ k =>
      have ih := natToPreCNF_isCNF (k + 1)
      unfold natToPreCNF at ih ⊢
      change isCNF PreCNF.zero && isCNF (PreCNF.add PreCNF.zero (natToPreCNF k)) &&
             !preLt PreCNF.zero PreCNF.zero = true
      rw [ih]
      rfl

private theorem encodePre_natToPreCNF_ge : ∀ n, n ≤ encodePre (natToPreCNF n)
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := encodePre_natToPreCNF_ge n
    unfold natToPreCNF encodePre
    have hle : encodePre (natToPreCNF n) ≤ pair (encodePre PreCNF.zero) (encodePre (natToPreCNF n)) := by
      unfold pair
      exact Nat.le_add_left _ _
    omega

private def isCNFCode (n : Nat) : Bool := isCNF (decodePreNat n)

private theorem isCNFCode_unbounded (m : Nat) : ∃ k, (decide (m ≤ k) && isCNFCode k) = true := by
  refine ⟨encodePre (natToPreCNF m), ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨encodePre_natToPreCNF_ge m, ?_⟩
  unfold isCNFCode
  rw [decodePreNat_encodePre]
  exact natToPreCNF_isCNF m

private def nextCNFCode (m : Nat) : Nat :=
  (findNat (fun k => decide (m ≤ k) && isCNFCode k) (isCNFCode_unbounded m)).val

private theorem nextCNFCode_spec (m : Nat) :
    m ≤ nextCNFCode m ∧ isCNFCode (nextCNFCode m) = true ∧
    ∀ j, m ≤ j → j < nextCNFCode m → isCNFCode j = false := by
  have hp := (findNat (fun k => decide (m ≤ k) && isCNFCode k) (isCNFCode_unbounded m)).property
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨hp.1, hp.2, fun j hmj hjlt => ?_⟩
  have hf := findNat_min (fun k => decide (m ≤ k) && isCNFCode k) (isCNFCode_unbounded m) j hjlt
  simp [hmj] at hf
  exact hf

private def nthCNFCode : Nat → Nat
  | 0 => nextCNFCode 0
  | n + 1 => nextCNFCode (nthCNFCode n + 1)

private theorem nthCNFCode_isCNF (n : Nat) : isCNFCode (nthCNFCode n) = true := by
  cases n with
  | zero => exact (nextCNFCode_spec 0).2.1
  | succ k => exact (nextCNFCode_spec (nthCNFCode k + 1)).2.1

private theorem nthCNFCode_strictMono : ∀ i j, i < j → nthCNFCode i < nthCNFCode j := by
  intro i j hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ k ih =>
    have hstep : nthCNFCode k < nthCNFCode (k + 1) := by
      have h := (nextCNFCode_spec (nthCNFCode k + 1)).1
      show nthCNFCode k < nextCNFCode (nthCNFCode k + 1)
      omega
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with
    | inl hlt => exact Nat.lt_trans (ih hlt) hstep
    | inr heq => subst heq; exact hstep

private theorem nthCNFCode_ge (n : Nat) : n ≤ nthCNFCode n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := nthCNFCode_strictMono k (k + 1) (Nat.lt_succ_self k)
    omega

private theorem nthCNFCode_surj : ∀ k, isCNFCode k = true → ∃ n, nthCNFCode n = k := by
  intro k hk
  have haux : ∀ m, k ≤ nthCNFCode m → ∃ n, n ≤ m ∧ nthCNFCode n = k := by
    intro m
    induction m with
    | zero =>
      intro hle
      refine ⟨0, Nat.le_refl 0, ?_⟩
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt =>
        have hf := (nextCNFCode_spec 0).2.2 k (Nat.zero_le k) hlt
        rw [hk] at hf; cases hf
      | inr heq => exact heq.symm
    | succ m ih =>
      intro hle
      cases Nat.lt_or_eq_of_le hle with
      | inr heq => exact ⟨m + 1, Nat.le_refl _, heq.symm⟩
      | inl hlt =>
        have hkm : k ≤ nthCNFCode m := by
          by_cases hgt : nthCNFCode m + 1 ≤ k
          · exfalso
            have hf := (nextCNFCode_spec (nthCNFCode m + 1)).2.2 k hgt hlt
            rw [hk] at hf; cases hf
          · omega
        rcases ih hkm with ⟨n, hnm, hn⟩
        exact ⟨n, Nat.le_succ_of_le hnm, hn⟩
  rcases haux k (nthCNFCode_ge k) with ⟨n, _, hn⟩
  exact ⟨n, hn⟩

private def natToCNF (n : Nat) : CNF :=
  ⟨decodePreNat (nthCNFCode n), nthCNFCode_isCNF n⟩

private theorem cnfToNat_ex (t : CNF) : ∃ n, decide (nthCNFCode n = encodePre t.val) = true := by
  have hcode : isCNFCode (encodePre t.val) = true := by
    unfold isCNFCode
    rw [decodePreNat_encodePre]
    exact t.property
  rcases nthCNFCode_surj (encodePre t.val) hcode with ⟨n, hn⟩
  exact ⟨n, decide_eq_true hn⟩

private def cnfToNat (t : CNF) : Nat :=
  (findNat (fun n => decide (nthCNFCode n = encodePre t.val)) (cnfToNat_ex t)).val

private theorem natToCNF_cnfToNat (t : CNF) : natToCNF (cnfToNat t) = t := by
  apply Subtype.ext
  unfold natToCNF cnfToNat
  have h : nthCNFCode (findNat (fun n => decide (nthCNFCode n = encodePre t.val)) (cnfToNat_ex t)).val =
      encodePre t.val :=
    of_decide_eq_true (findNat (fun n => decide (nthCNFCode n = encodePre t.val)) (cnfToNat_ex t)).property
  dsimp only
  rw [h, decodePreNat_encodePre]

private theorem cnfToNat_natToCNF (n : Nat) : cnfToNat (natToCNF n) = n := by
  have h1 := natToCNF_cnfToNat (natToCNF n)
  have h2 : nthCNFCode (cnfToNat (natToCNF n)) = nthCNFCode n := by
    have hval := congrArg (fun x : CNF => encodePre x.val) h1
    simpa [natToCNF, encodePre_decodePreNat] using hval
  cases Nat.lt_trichotomy (cnfToNat (natToCNF n)) n with
  | inl hlt =>
    have := nthCNFCode_strictMono _ _ hlt
    omega
  | inr h =>
    cases h with
    | inl heq => exact heq
    | inr hgt =>
      have := nthCNFCode_strictMono _ _ hgt
      omega

private def stdEps0Model : ExpClarifiedModel where
  ltBool x y := preLt (natToCNF x).val (natToCNF y).val
  lt_irrefl x := preLt_irrefl (natToCNF x).val
  lt_trans x y z hxy hyz := preLt_trans _ _ _ hxy hyz
  lt_trichotomy x y := by
    rcases preLt_trichotomy (natToCNF x).val (natToCNF y).val with h | heq | h
    · exact Or.inl h
    · right; left
      have hsub : natToCNF x = natToCNF y := Subtype.ext heq
      rw [← cnfToNat_natToCNF x, ← cnfToNat_natToCNF y, hsub]
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf natToCNF wf_cnfLt
  zero := cnfToNat cnfZero
  zero_le x := by
    cases hx : (natToCNF x).val with
    | zero =>
      left
      have heq : natToCNF x = cnfZero := Subtype.ext hx
      rw [← cnfToNat_natToCNF x, heq]
    | add _ _ =>
      right
      show preLt (natToCNF (cnfToNat cnfZero)).val (natToCNF x).val = true
      rw [natToCNF_cnfToNat, hx]
      rfl
  isAdd x y z := decide (preAdd (natToCNF x).val (natToCNF y).val = (natToCNF z).val)
  isOmegaPow a p := decide (PreCNF.add (natToCNF a).val PreCNF.zero = (natToCNF p).val)
  isAdd_unique x y z1 z2 h1 h2 := by
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    have e : natToCNF z1 = natToCNF z2 := Subtype.ext (e1.symm.trans e2)
    rw [← cnfToNat_natToCNF z1, ← cnfToNat_natToCNF z2, e]
  isOmegaPow_unique a p1 p2 h1 h2 := by
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    have e : natToCNF p1 = natToCNF p2 := Subtype.ext (e1.symm.trans e2)
    rw [← cnfToNat_natToCNF p1, ← cnfToNat_natToCNF p2, e]
  isAdd_zero_right x := by
    refine decide_eq_true ?_
    rw [natToCNF_cnfToNat]
    exact preAdd_zero_right _
  zero_lt_omegaPow a p hp := by
    have heq := of_decide_eq_true hp
    show preLt (natToCNF (cnfToNat cnfZero)).val (natToCNF p).val = true
    rw [natToCNF_cnfToNat, ← heq]
    rfl
  isOmegaPow_strictMono a1 p1 a2 p2 h1 h2 := by
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    show preLt (natToCNF a1).val (natToCNF a2).val = true ↔
         preLt (natToCNF p1).val (natToCNF p2).val = true
    rw [← e1, ← e2]
    change preLt (natToCNF a1).val (natToCNF a2).val = true ↔
           (preLt (natToCNF a1).val (natToCNF a2).val ||
            (decide ((natToCNF a1).val = (natToCNF a2).val) && preLt PreCNF.zero PreCNF.zero)) = true
    simp [preLt]
  isAdd_strictMono_right x y1 z1 y2 z2 h1 h2 := by
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    show preLt (natToCNF y1).val (natToCNF y2).val = true ↔
         preLt (natToCNF z1).val (natToCNF z2).val = true
    rw [← e1, ← e2]
    exact preAdd_strictMono_right_iff _ _ _
  isAdd_absorb a p b q y hp hq hab hqy := by
    have ep := of_decide_eq_true hp
    have eq_ := of_decide_eq_true hq
    refine decide_eq_true ?_
    rw [← ep]
    have hqy' : PreCNF.add (natToCNF b).val PreCNF.zero = (natToCNF y).val ∨
                preLt (PreCNF.add (natToCNF b).val PreCNF.zero) (natToCNF y).val = true := by
      rcases hqy with rfl | hlt
      · exact Or.inl eq_
      · right
        have h : preLt (natToCNF q).val (natToCNF y).val = true := hlt
        rw [← eq_] at h
        exact h
    exact preAdd_absorb (natToCNF a).val (natToCNF b).val (natToCNF y).val hab hqy'
  isAdd_principal b q x y z hq hxq hyq hadd := by
    have eq_ := of_decide_eq_true hq
    have eadd := of_decide_eq_true hadd
    show preLt (natToCNF z).val (natToCNF q).val = true
    rw [← eadd, ← eq_]
    have hxq' : preLt (natToCNF x).val (PreCNF.add (natToCNF b).val PreCNF.zero) = true := by
      have h : preLt (natToCNF x).val (natToCNF q).val = true := hxq
      rw [← eq_] at h; exact h
    have hyq' : preLt (natToCNF y).val (PreCNF.add (natToCNF b).val PreCNF.zero) = true := by
      have h : preLt (natToCNF y).val (natToCNF q).val = true := hyq
      rw [← eq_] at h; exact h
    exact preAdd_principal (natToCNF b).val (natToCNF x).val (natToCNF y).val hxq' hyq'
  cnf_decomp x hx := by
    cases hval : (natToCNF x).val with
    | zero =>
      exfalso
      apply hx
      have heq : natToCNF x = cnfZero := Subtype.ext hval
      rw [← cnfToNat_natToCNF x, heq]
    | add u r =>
      have hu_is : isCNF u = true := isCNF_add_left (hval ▸ (natToCNF x).property)
      have hr_is : isCNF r = true := isCNF_add_right (hval ▸ (natToCNF x).property)
      have hta : natToCNF (cnfToNat ⟨u, hu_is⟩) = ⟨u, hu_is⟩ := natToCNF_cnfToNat ⟨u, hu_is⟩
      have htp : natToCNF (cnfToNat (cnfOmegaPow ⟨u, hu_is⟩)) = cnfOmegaPow ⟨u, hu_is⟩ :=
        natToCNF_cnfToNat (cnfOmegaPow ⟨u, hu_is⟩)
      have htr : natToCNF (cnfToNat ⟨r, hr_is⟩) = ⟨r, hr_is⟩ := natToCNF_cnfToNat ⟨r, hr_is⟩
      refine ⟨cnfToNat ⟨u, hu_is⟩, cnfToNat (cnfOmegaPow ⟨u, hu_is⟩), cnfToNat ⟨r, hr_is⟩,
              ?_, ?_, ?_, ?_⟩
      · show preLt (natToCNF (cnfToNat ⟨u, hu_is⟩)).val (natToCNF x).val = true
        rw [hta, hval]
        exact preLt_left_of_add u r
      · refine decide_eq_true ?_
        rw [hta, htp]
        rfl
      · refine decide_eq_true ?_
        rw [htp, htr]
        exact preAdd_omegaPow_eq (hval ▸ (natToCNF x).property)
      · show preLt (natToCNF (cnfToNat ⟨r, hr_is⟩)).val (natToCNF x).val = true
        rw [htr, hval]
        exact preLt_right_of_add u r (hval ▸ (natToCNF x).property)
  omegaPow_down _ _ b _ _ :=
    ⟨cnfToNat (cnfOmegaPow (natToCNF b)), decide_eq_true (by rw [natToCNF_cnfToNat]; rfl)⟩
  add_down_right x _ _ y' _ _ :=
    ⟨cnfToNat (cnfAdd (natToCNF x) (natToCNF y')), decide_eq_true (by rw [natToCNF_cnfToNat]; rfl)⟩
  add_closed_below_pow _ _ x y _ _ _ :=
    ⟨cnfToNat (cnfAdd (natToCNF x) (natToCNF y)), decide_eq_true (by rw [natToCNF_cnfToNat]; rfl)⟩

private theorem decode_stdEps0Model (t : CNF) :
    decode stdEps0Model (cnfToNat t) = t := by
  refine wf_cnfLt.induction (C := fun s => decode stdEps0Model (cnfToNat s) = s) t (fun s ih => ?_)
  rcases s with ⟨v, hv⟩
  cases v with
  | zero =>
    apply Subtype.ext
    exact decodePre_zero stdEps0Model
  | add u r =>
    have hu_is : isCNF u = true := isCNF_add_left hv
    have hr_is : isCNF r = true := isCNF_add_right hv
    let tU : CNF := ⟨u, hu_is⟩
    let tR : CNF := ⟨r, hr_is⟩
    let tS : CNF := ⟨PreCNF.add u r, hv⟩
    have hx_ne : cnfToNat tS ≠ stdEps0Model.zero := by
      intro heq
      have h := congrArg (fun k => (natToCNF k).val) heq
      change (natToCNF (cnfToNat tS)).val = (natToCNF (cnfToNat cnfZero)).val at h
      rw [natToCNF_cnfToNat tS, natToCNF_cnfToNat cnfZero] at h
      cases h
    have hp : stdEps0Model.isOmegaPow (cnfToNat tU) (cnfToNat (cnfOmegaPow tU)) = true := by
      show decide (PreCNF.add (natToCNF (cnfToNat tU)).val PreCNF.zero =
                   (natToCNF (cnfToNat (cnfOmegaPow tU))).val) = true
      rw [natToCNF_cnfToNat tU, natToCNF_cnfToNat (cnfOmegaPow tU)]
      exact decide_eq_true rfl
    have hadd : stdEps0Model.isAdd (cnfToNat (cnfOmegaPow tU)) (cnfToNat tR) (cnfToNat tS) = true := by
      show decide (preAdd (natToCNF (cnfToNat (cnfOmegaPow tU))).val
                          (natToCNF (cnfToNat tR)).val =
                   (natToCNF (cnfToNat tS)).val) = true
      rw [natToCNF_cnfToNat (cnfOmegaPow tU), natToCNF_cnfToNat tR, natToCNF_cnfToNat tS]
      exact decide_eq_true (preAdd_omegaPow_eq hv)
    have hr_lt : cnfLt tR tS := preLt_right_of_add u r hv
    have hu_lt : cnfLt tU tS := preLt_left_of_add u r
    have hr_m : stdEps0Model.toWellOrderModel.lt (cnfToNat tR) (cnfToNat tS) := by
      show preLt (natToCNF (cnfToNat tR)).val (natToCNF (cnfToNat tS)).val = true
      rw [natToCNF_cnfToNat tR, natToCNF_cnfToNat tS]
      exact hr_lt
    apply Subtype.ext
    show decodePre stdEps0Model (cnfToNat tS) = PreCNF.add u r
    rw [decodePre_of_decomp stdEps0Model hx_ne hp hadd hr_m]
    have ihu : decodePre stdEps0Model (cnfToNat tU) = u := congrArg Subtype.val (ih tU hu_lt)
    have ihr : decodePre stdEps0Model (cnfToNat tR) = r := congrArg Subtype.val (ih tR hr_lt)
    rw [ihu, ihr]

private def swap01 (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 0 else n

private theorem swap01_invol (n : Nat) : swap01 (swap01 n) = n := by
  unfold swap01
  by_cases h0 : n = 0
  · subst h0; rfl
  · by_cases h1 : n = 1
    · subst h1; rfl
    · simp [h0, h1]

private theorem swap01_ne_self (n : Nat) (h : n = 0 ∨ n = 1) : swap01 n ≠ n := by
  unfold swap01
  rcases h with rfl | rfl <;> decide

private def twistedEps0Model : ExpClarifiedModel where
  ltBool x y := stdEps0Model.ltBool (swap01 x) (swap01 y)
  lt_irrefl x := stdEps0Model.lt_irrefl (swap01 x)
  lt_trans x y z hxy hyz := stdEps0Model.lt_trans _ _ _ hxy hyz
  lt_trichotomy x y := by
    rcases stdEps0Model.lt_trichotomy (swap01 x) (swap01 y) with h | heq | h
    · exact Or.inl h
    · right; left
      have := congrArg swap01 heq
      rw [swap01_invol, swap01_invol] at this
      exact this
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf swap01 stdEps0Model.wf
  zero := swap01 stdEps0Model.zero
  zero_le x := by
    rcases stdEps0Model.zero_le (swap01 x) with h | h
    · left
      have := congrArg swap01 h
      rw [swap01_invol] at this
      exact this
    · right
      show stdEps0Model.toWellOrderModel.lt (swap01 (swap01 stdEps0Model.zero)) (swap01 x)
      rw [swap01_invol]
      exact h
  isAdd x y z := stdEps0Model.isAdd (swap01 x) (swap01 y) (swap01 z)
  isOmegaPow a p := stdEps0Model.isOmegaPow (swap01 a) (swap01 p)
  isAdd_unique x y z1 z2 h1 h2 := by
    have e := stdEps0Model.isAdd_unique _ _ _ _ h1 h2
    have := congrArg swap01 e
    rw [swap01_invol, swap01_invol] at this
    exact this
  isOmegaPow_unique a p1 p2 h1 h2 := by
    have e := stdEps0Model.isOmegaPow_unique _ _ _ h1 h2
    have := congrArg swap01 e
    rw [swap01_invol, swap01_invol] at this
    exact this
  isAdd_zero_right x := by
    show stdEps0Model.isAdd (swap01 x) (swap01 (swap01 stdEps0Model.zero)) (swap01 x) = true
    rw [swap01_invol]
    exact stdEps0Model.isAdd_zero_right (swap01 x)
  zero_lt_omegaPow a p hp := by
    show stdEps0Model.toWellOrderModel.lt (swap01 (swap01 stdEps0Model.zero)) (swap01 p)
    rw [swap01_invol]
    exact stdEps0Model.zero_lt_omegaPow (swap01 a) (swap01 p) hp
  isOmegaPow_strictMono a1 p1 a2 p2 h1 h2 :=
    stdEps0Model.isOmegaPow_strictMono _ _ _ _ h1 h2
  isAdd_strictMono_right x y1 z1 y2 z2 h1 h2 :=
    stdEps0Model.isAdd_strictMono_right _ _ _ _ _ h1 h2
  isAdd_absorb a p b q y hp hq hab hqy := by
    apply stdEps0Model.isAdd_absorb _ _ _ _ _ hp hq hab
    rcases hqy with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr hlt
  isAdd_principal b q x y z hq hxq hyq hadd :=
    stdEps0Model.isAdd_principal _ _ _ _ _ hq hxq hyq hadd
  cnf_decomp x hx := by
    have hx' : swap01 x ≠ stdEps0Model.zero := by
      intro hc
      apply hx
      have := congrArg swap01 hc
      rw [swap01_invol] at this
      exact this
    rcases stdEps0Model.cnf_decomp (swap01 x) hx' with ⟨a, p, r, ha, hp, hadd, hr⟩
    refine ⟨swap01 a, swap01 p, swap01 r, ?_, ?_, ?_, ?_⟩
    · show stdEps0Model.toWellOrderModel.lt (swap01 (swap01 a)) (swap01 x)
      rw [swap01_invol]; exact ha
    · show stdEps0Model.isOmegaPow (swap01 (swap01 a)) (swap01 (swap01 p)) = true
      rw [swap01_invol, swap01_invol]; exact hp
    · show stdEps0Model.isAdd (swap01 (swap01 p)) (swap01 (swap01 r)) (swap01 x) = true
      rw [swap01_invol, swap01_invol]; exact hadd
    · show stdEps0Model.toWellOrderModel.lt (swap01 (swap01 r)) (swap01 x)
      rw [swap01_invol]; exact hr
  omegaPow_down a p b hp hba := by
    rcases stdEps0Model.omegaPow_down _ _ _ hp hba with ⟨q, hq⟩
    refine ⟨swap01 q, ?_⟩
    show stdEps0Model.isOmegaPow (swap01 b) (swap01 (swap01 q)) = true
    rw [swap01_invol]; exact hq
  add_down_right x y z y' hadd hy' := by
    rcases stdEps0Model.add_down_right _ _ _ _ hadd hy' with ⟨z', hz'⟩
    refine ⟨swap01 z', ?_⟩
    show stdEps0Model.isAdd (swap01 x) (swap01 y') (swap01 (swap01 z')) = true
    rw [swap01_invol]; exact hz'
  add_closed_below_pow a p x y hp hxp hyp := by
    rcases stdEps0Model.add_closed_below_pow _ _ _ _ hp hxp hyp with ⟨z, hz⟩
    refine ⟨swap01 z, ?_⟩
    show stdEps0Model.isAdd (swap01 x) (swap01 y) (swap01 (swap01 z)) = true
    rw [swap01_invol]; exact hz

private theorem stdEps0_zero_eq_zero : stdEps0Model.zero = 0 := by
  have h0 : nthCNFCode 0 = 0 := by
    have h := (nextCNFCode_spec 0).2.2
    cases hval : nthCNFCode 0 with
    | zero => rfl
    | succ k =>
      exfalso
      have hlt : 0 < nextCNFCode 0 := by
        unfold nthCNFCode at hval
        omega
      have hf := h 0 (Nat.le_refl 0) hlt
      have ht : isCNFCode 0 = true := by
        unfold isCNFCode
        rw [decodePreNat_zero]
        rfl
      rw [ht] at hf
      cases hf
  have hnat : natToCNF 0 = cnfZero := by
    apply Subtype.ext
    show decodePreNat (nthCNFCode 0) = PreCNF.zero
    rw [h0, decodePreNat_zero]
  show cnfToNat cnfZero = 0
  rw [← hnat, cnfToNat_natToCNF]

private def omegaModel : ExpClarifiedModel where
  ltBool x y := decide (x < y)
  lt_irrefl x := decide_eq_false (Nat.lt_irrefl x)
  lt_trans x y z hxy hyz := decide_eq_true (Nat.lt_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz))
  lt_trichotomy x y := by
    simp only [decide_eq_true_eq]
    omega
  wf := by
    have h : (fun x y : Nat => decide (x < y) = true) = (fun x y => x < y) := by
      funext x y; exact decide_eq_true_eq
    rw [h]
    exact Nat.lt_wfRel.wf
  zero := 0
  zero_le x := by
    unfold WellOrderModel.lt
    simp only [decide_eq_true_eq]
    omega
  isAdd x y z := decide (x + y = z)
  isOmegaPow a p := decide (a = 0 ∧ p = 1)
  isAdd_unique x y z1 z2 h1 h2 := (of_decide_eq_true h1).symm.trans (of_decide_eq_true h2)
  isOmegaPow_unique a p1 p2 h1 h2 := by
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    exact e1.2.trans e2.2.symm
  isAdd_zero_right x := decide_eq_true (Nat.add_zero x)
  zero_lt_omegaPow a p hp := by
    have e := of_decide_eq_true hp
    unfold WellOrderModel.lt
    change decide (0 < p) = true
    rw [e.2]
    rfl
  isOmegaPow_strictMono a1 p1 a2 p2 h1 h2 := by
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    unfold WellOrderModel.lt
    simp only [decide_eq_true_eq]
    omega
  isAdd_strictMono_right x y1 z1 y2 z2 h1 h2 := by
    have e1 := of_decide_eq_true h1
    have e2 := of_decide_eq_true h2
    unfold WellOrderModel.lt
    simp only [decide_eq_true_eq]
    omega
  isAdd_absorb a p b q y hp hq hab _ := by
    have ep := of_decide_eq_true hp
    have eq_ := of_decide_eq_true hq
    unfold WellOrderModel.lt at hab
    simp only [decide_eq_true_eq] at hab
    omega
  isAdd_principal b q x y z hq hxq hyq hadd := by
    have eq_ := of_decide_eq_true hq
    have eadd := of_decide_eq_true hadd
    unfold WellOrderModel.lt at hxq hyq ⊢
    simp only [decide_eq_true_eq] at hxq hyq ⊢
    omega
  cnf_decomp x hx := by
    cases x with
    | zero => exact absurd rfl hx
    | succ k =>
      refine ⟨0, 1, k, ?_, decide_eq_true ⟨rfl, rfl⟩, decide_eq_true (by omega), ?_⟩
      · unfold WellOrderModel.lt; exact decide_eq_true (by omega)
      · unfold WellOrderModel.lt; exact decide_eq_true (by omega)
  omegaPow_down a p b hp hba := by
    have ep := of_decide_eq_true hp
    unfold WellOrderModel.lt at hba
    simp only [decide_eq_true_eq] at hba
    omega
  add_down_right x _ _ y' _ _ := ⟨x + y', decide_eq_true rfl⟩
  add_closed_below_pow _ _ x y _ _ _ := ⟨x + y, decide_eq_true rfl⟩

private theorem decode_omegaModel : ∀ n, decodePre omegaModel n = natToPreCNF n
  | 0 => decodePre_zero omegaModel
  | n + 1 => by
    have hne : n + 1 ≠ omegaModel.zero := Nat.succ_ne_zero n
    have hp : omegaModel.isOmegaPow 0 1 = true := rfl
    have hadd : omegaModel.isAdd 1 n (n + 1) = true := decide_eq_true (by omega)
    have hr : omegaModel.toWellOrderModel.lt n (n + 1) := decide_eq_true (by omega)
    rw [decodePre_of_decomp omegaModel hne hp hadd hr]
    have h0 : decodePre omegaModel 0 = PreCNF.zero := decodePre_zero omegaModel
    rw [h0, decode_omegaModel n]
    rfl

private theorem omegaModel_non_surj :
    ∃ t : CNF, ∀ x, decode omegaModel x ≠ t := by
  let oneCNF : CNF := cnfOmegaPow cnfZero
  let omegaCNF : CNF := cnfOmegaPow oneCNF
  refine ⟨omegaCNF, fun x heq => ?_⟩
  have hval := congrArg Subtype.val heq
  show False
  have hd := decode_omegaModel x
  have h1 : natToPreCNF x = PreCNF.add (PreCNF.add PreCNF.zero PreCNF.zero) PreCNF.zero := by
    rw [← hd]; exact hval
  cases x with
  | zero => cases h1
  | succ k => cases h1

end OMA.S_mo_476196

theorem OMA.solution : type_of% @OMA.S_mo_476196.main :=
  ⟨OMA.S_mo_476196.wo_infl,
   OMA.S_mo_476196.wo_iso_unique,
   OMA.S_mo_476196.succ_clarifies_omega,
   OMA.S_mo_476196.omegaPlusOmega_obstruction,
   ⟨OMA.S_mo_476196.wf_cnfLt, OMA.S_mo_476196.cnfLt_omegaPow⟩,
   ⟨OMA.S_mo_476196.decode,
    OMA.S_mo_476196.decode_strictMono,
    fun M x t hlt => OMA.S_mo_476196.decode_downward_closed M t x hlt,
    OMA.S_mo_476196.decode_iso_invariant,
    ⟨OMA.S_mo_476196.stdEps0Model, OMA.S_mo_476196.twistedEps0Model,
     by
       show OMA.S_mo_476196.stdEps0Model.zero ≠
            OMA.S_mo_476196.swap01 OMA.S_mo_476196.stdEps0Model.zero
       rw [OMA.S_mo_476196.stdEps0_zero_eq_zero]
       exact (OMA.S_mo_476196.swap01_ne_self 0 (Or.inl rfl)).symm,
     fun t => ⟨OMA.S_mo_476196.cnfToNat t, OMA.S_mo_476196.decode_stdEps0Model t⟩,
     fun t => ⟨OMA.S_mo_476196.swap01 (OMA.S_mo_476196.cnfToNat t), by
       have hiso : OMA.S_mo_476196.IsOrderIso
           OMA.S_mo_476196.stdEps0Model.toWellOrderModel
           OMA.S_mo_476196.twistedEps0Model.toWellOrderModel
           OMA.S_mo_476196.swap01 :=
         ⟨fun x y => by
            show OMA.S_mo_476196.stdEps0Model.ltBool x y = true ↔
                 OMA.S_mo_476196.stdEps0Model.ltBool
                   (OMA.S_mo_476196.swap01 (OMA.S_mo_476196.swap01 x))
                   (OMA.S_mo_476196.swap01 (OMA.S_mo_476196.swap01 y)) = true
            rw [OMA.S_mo_476196.swap01_invol, OMA.S_mo_476196.swap01_invol],
          fun y => ⟨OMA.S_mo_476196.swap01 y, OMA.S_mo_476196.swap01_invol y⟩⟩
       rw [OMA.S_mo_476196.decode_iso_invariant _ _ _ hiso]
       exact OMA.S_mo_476196.decode_stdEps0Model t⟩,
     ⟨OMA.S_mo_476196.swap01,
      fun x y => by
        show OMA.S_mo_476196.stdEps0Model.ltBool x y = true ↔
             OMA.S_mo_476196.stdEps0Model.ltBool
               (OMA.S_mo_476196.swap01 (OMA.S_mo_476196.swap01 x))
               (OMA.S_mo_476196.swap01 (OMA.S_mo_476196.swap01 y)) = true
        rw [OMA.S_mo_476196.swap01_invol, OMA.S_mo_476196.swap01_invol],
      fun y => ⟨OMA.S_mo_476196.swap01 y, OMA.S_mo_476196.swap01_invol y⟩⟩⟩,
    ⟨OMA.S_mo_476196.omegaModel, OMA.S_mo_476196.omegaModel_non_surj⟩⟩⟩
