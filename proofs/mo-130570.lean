import OMAStatements.S_mo_130570

namespace OMA.P_mo_130570

open OMA.S_mo_130570

/-! ## Section 1: Basic `intSum`, `ZVec`, `InZSpan`, and `InZSpan1` Lemmas -/

private theorem intSum_congr {n : ℕ} {f g : Fin n → ℤ} (h : ∀ i, f i = g i) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intSum
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem intSum_zero {n : ℕ} (f : Fin n → ℤ) (h : ∀ i, f i = 0) :
    intSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => h _), h]
    omega

private theorem intSum_add {n : ℕ} (f g : Fin n → ℤ) :
    intSum n (fun i => f i + g i) = intSum n f + intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    dsimp only; omega

private theorem intSum_neg {n : ℕ} (f : Fin n → ℤ) :
    intSum n (fun i => -f i) = -intSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    dsimp only; omega

private theorem intSum_single {n : ℕ} (k : Fin n) (f : Fin n → ℤ)
    (h0 : ∀ i : Fin n, i ≠ k → f i = 0) :
    intSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold intSum
    by_cases hk : k.1 = n
    · have hkeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
      rw [intSum_zero _ (fun i => h0 _ (fun heq => by
        have := congrArg Fin.val heq; dsimp only at this; omega)), hkeq]
      omega
    · have hlt : k.1 < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k :=
        fun heq => hk (congrArg Fin.val heq).symm
      rw [h0 _ hne, ih ⟨k.1, hlt⟩ (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i hi => by
        apply h0
        intro heq
        apply hi
        exact Fin.ext (by have := congrArg Fin.val heq; exact this))]
      have hkeq : (⟨k.1, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = k := Fin.ext rfl
      rw [hkeq]
      omega

private theorem zDot_zero_left {r : ℕ} (v : ZVec r) : zDot (zZero r) v = 0 := by
  unfold zDot zZero
  apply intSum_zero
  intro i
  omega

private theorem zDot_add_left {r : ℕ} (u₁ u₂ v : ZVec r) :
    zDot (zAdd u₁ u₂) v = zDot u₁ v + zDot u₂ v := by
  unfold zDot zAdd
  rw [← intSum_add]
  apply intSum_congr
  intro i
  exact Int.add_mul (u₁ i) (u₂ i) (v i)

private theorem zDot_neg_left {r : ℕ} (u v : ZVec r) :
    zDot (zNeg u) v = -zDot u v := by
  unfold zDot zNeg
  rw [← intSum_neg]
  apply intSum_congr
  intro i
  exact Int.neg_mul (u i) (v i)

private theorem zDot_zBasis {r : ℕ} (u : ZVec r) (k : Fin r) : zDot u (zBasis k) = u k := by
  unfold zDot
  rw [intSum_single k]
  · unfold zBasis; rw [if_pos rfl]; omega
  · intro i hi; unfold zBasis; rw [if_neg hi]; omega

private def zSmul {r : ℕ} (c : ℤ) (v : ZVec r) : ZVec r := fun i => c * v i

private def zSub {r : ℕ} (u v : ZVec r) : ZVec r := fun i => u i - v i

private theorem zSub_eq_add_neg {r : ℕ} (u v : ZVec r) : zSub u v = zAdd u (zNeg v) := by
  funext i; unfold zSub zAdd zNeg; omega

private theorem inZSpan_sub {r : ℕ} {S : ZVec r → Prop} {u v : ZVec r}
    (hu : InZSpan S u) (hv : InZSpan S v) : InZSpan S (zSub u v) := by
  rw [zSub_eq_add_neg]
  exact InZSpan.add hu (InZSpan.neg hv)

private theorem inZSpan_smul {r : ℕ} {S : ZVec r → Prop} {v : ZVec r}
    (hv : InZSpan S v) (c : ℤ) : InZSpan S (zSmul c v) := by
  induction c using Int.induction_on with
  | zero =>
    have h : zSmul 0 v = zZero r := by funext i; unfold zSmul zZero; omega
    rw [h]; exact InZSpan.zero
  | succ m ih =>
    have h : zSmul ((m : ℤ) + 1) v = zAdd (zSmul (m : ℤ) v) v := by
      funext i; unfold zSmul zAdd; rw [Int.add_mul, Int.one_mul]
    rw [h]; exact InZSpan.add ih hv
  | pred m ih =>
    have h : zSmul (-(m : ℤ) - 1) v = zAdd (zSmul (-(m : ℤ)) v) (zNeg v) := by
      funext i; unfold zSmul zAdd zNeg; dsimp only; rw [Int.sub_mul, Int.one_mul]; omega
    rw [h]; exact InZSpan.add ih (InZSpan.neg hv)

private theorem generatesLattice_of_basis {r : ℕ} {S : ZVec r → Prop}
    (hbasis : ∀ k : Fin r, InZSpan S (zBasis k)) : GeneratesLattice S := by
  intro v
  have hpref : ∀ m : ℕ, m ≤ r →
      InZSpan S (fun i : Fin r => if i.1 < m then v i else 0) := by
    intro m hm
    induction m with
    | zero =>
      have h : (fun i : Fin r => if i.1 < 0 then v i else 0) = zZero r := by
        funext i; unfold zZero; simp
      rw [h]; exact InZSpan.zero
    | succ m ih =>
      have hprev := ih (by omega)
      have hstep := inZSpan_smul (hbasis ⟨m, by omega⟩) (v ⟨m, by omega⟩)
      have heq : (fun i : Fin r => if i.1 < m + 1 then v i else 0) =
          zAdd (fun i : Fin r => if i.1 < m then v i else 0)
            (zSmul (v ⟨m, by omega⟩) (zBasis ⟨m, by omega⟩)) := by
        funext i
        unfold zAdd zSmul zBasis
        dsimp only
        by_cases h1 : i.1 < m
        · have h2 : i.1 < m + 1 := by omega
          have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_pos h2, if_pos h1, if_neg hne]; omega
        · by_cases h2 : i.1 = m
          · have hlt : i.1 < m + 1 := by omega
            have heqi : i = ⟨m, by omega⟩ := Fin.ext h2
            rw [if_pos hlt, if_neg h1, if_pos heqi, heqi]; omega
          · have hnlt : ¬ (i.1 < m + 1) := by omega
            have hne : i ≠ ⟨m, by omega⟩ := fun h => h2 (congrArg Fin.val h)
            rw [if_neg hnlt, if_neg h1, if_neg hne]; omega
      rw [heq]
      exact InZSpan.add hprev hstep
  have hfull := hpref r (Nat.le_refl r)
  have heq : (fun i : Fin r => if i.1 < r then v i else 0) = v := by
    funext i; rw [if_pos i.2]
  rw [heq] at hfull
  exact hfull

private theorem inZSpan1_smul {S : ℤ → Prop} {x : ℤ} (hx : InZSpan1 S x) (c : ℤ) :
    InZSpan1 S (c * x) := by
  induction c using Int.induction_on with
  | zero => simp [InZSpan1.zero]
  | succ m ih =>
    rw [Int.add_mul, Int.one_mul]
    exact InZSpan1.add ih hx
  | pred m ih =>
    rw [Int.sub_mul, Int.one_mul, Int.sub_eq_add_neg]
    exact InZSpan1.add ih (InZSpan1.neg hx)

/-! ## Section 2: Part 1 — General Root-Datum Tensor Generation Criterion -/

private theorem dynkinConnected_symm {r s : ℕ} {R : RootDatum r s} {i j : Fin s}
    (h : DynkinConnected R i j) : DynkinConnected R j i := by
  have htrans : ∀ {a b c : Fin s},
      DynkinConnected R a b → DynkinConnected R b c → DynkinConnected R a c := by
    intro a b c hab hbc
    induction hab with
    | refl _ => exact hbc
    | step hstep _ ih => exact DynkinConnected.step hstep (ih hbc)
  induction h with
  | refl a => exact DynkinConnected.refl a
  | @step a b _ hstep _ ih =>
    have hstep' : zDot (R.simpleRoot b) (R.simpleCoroot a) ≠ 0 := by
      intro h0
      exact hstep ((R.cartan_zero_symm a b).mpr h0)
    exact htrans ih (DynkinConnected.step hstep' (DynkinConnected.refl a))

private theorem dynkinConnected_trans {r s : ℕ} {R : RootDatum r s} {a b c : Fin s}
    (hab : DynkinConnected R a b) (hbc : DynkinConnected R b c) : DynkinConnected R a c := by
  induction hab with
  | refl _ => exact hbc
  | step hstep _ ih => exact DynkinConnected.step hstep (ih hbc)

private theorem tensorWeightClosure_subset_span {r s : ℕ} (R : RootDatum r s)
    (S : ZVec r → Prop) {v : ZVec r} (hv : TensorWeightClosure R S v) :
    InZSpan (fun w => S w ∨ InRootLattice R w) v := by
  induction hv with
  | zero => exact InZSpan.zero
  | of h => exact InZSpan.of (Or.inl h)
  | add _ _ ih1 ih2 => exact InZSpan.add ih1 ih2
  | neg _ ih => exact InZSpan.neg ih
  | @root_of_nonorth _ i _ _ _ =>
    exact InZSpan.of (Or.inr (InZSpan.of ⟨i, rfl⟩))

private theorem part1 (r s : ℕ) (R : RootDatum r s) (S : ZVec r → Prop) :
    (∀ v : ZVec r, TensorWeightClosure R S v) ↔
      (∀ i : Fin s, ∃ j : Fin s, DynkinConnected R i j ∧
        ∃ μ : ZVec r, S μ ∧ zDot μ (R.simpleCoroot j) ≠ 0) ∧
      GeneratesLattice (fun v => S v ∨ InRootLattice R v) := by
  constructor
  · intro hfull
    constructor
    · intro i
      apply Classical.byContradiction
      intro hno
      have horth_S : ∀ j : Fin s, DynkinConnected R i j →
          ∀ μ : ZVec r, S μ → zDot μ (R.simpleCoroot j) = 0 := by
        intro j hij μ hμ
        apply Classical.byContradiction
        intro hne
        exact hno ⟨j, hij, μ, hμ, hne⟩
      have horth_cl : ∀ v : ZVec r, TensorWeightClosure R S v →
          ∀ j : Fin s, DynkinConnected R i j → zDot v (R.simpleCoroot j) = 0 := by
        intro v hv
        induction hv with
        | zero => intro j _; exact zDot_zero_left _
        | of hμ => intro j hij; exact horth_S j hij _ hμ
        | add _ _ ih1 ih2 =>
          intro j hij
          rw [zDot_add_left, ih1 j hij, ih2 j hij]
          omega
        | neg _ ih =>
          intro j hij
          rw [zDot_neg_left, ih j hij]
          omega
        | @root_of_nonorth u k _ hne ih =>
          intro j hij
          apply Classical.byContradiction
          intro hkj
          have hjk : zDot (R.simpleRoot j) (R.simpleCoroot k) ≠ 0 :=
            fun h0 => hkj ((R.cartan_zero_symm k j).mpr h0)
          have hik : DynkinConnected R i k :=
            dynkinConnected_trans hij (DynkinConnected.step hjk (DynkinConnected.refl k))
          exact hne (ih k hik)
      have h2 := horth_cl (R.simpleRoot i) (hfull (R.simpleRoot i)) i (DynkinConnected.refl i)
      rw [R.cartan_diag i] at h2
      omega
    · intro v
      exact tensorWeightClosure_subset_span R S (hfull v)
  · rintro ⟨hact, hgen⟩
    have hroots : ∀ i : Fin s, TensorWeightClosure R S (R.simpleRoot i) := by
      intro i
      rcases hact i with ⟨j, hij, μ, hμ, hne⟩
      have hj : TensorWeightClosure R S (R.simpleRoot j) :=
        TensorWeightClosure.root_of_nonorth (TensorWeightClosure.of hμ) hne
      have hprop : ∀ {a b : Fin s}, DynkinConnected R a b →
          TensorWeightClosure R S (R.simpleRoot a) →
          TensorWeightClosure R S (R.simpleRoot b) := by
        intro a b hab
        induction hab with
        | refl _ => exact id
        | step hstep _ ih =>
          intro ha
          exact ih (TensorWeightClosure.root_of_nonorth ha hstep)
      exact hprop (dynkinConnected_symm hij) hj
    have hrootLat : ∀ w : ZVec r, InRootLattice R w → TensorWeightClosure R S w := by
      intro w hw
      induction hw with
      | zero => exact TensorWeightClosure.zero
      | of h => rcases h with ⟨i, rfl⟩; exact hroots i
      | add _ _ ih1 ih2 => exact TensorWeightClosure.add ih1 ih2
      | neg _ ih => exact TensorWeightClosure.neg ih
    intro v
    have hv := hgen v
    induction hv with
    | zero => exact TensorWeightClosure.zero
    | of h =>
      rcases h with hS | hQ
      · exact TensorWeightClosure.of hS
      · exact hrootLat _ hQ
    | add _ _ ih1 ih2 => exact TensorWeightClosure.add ih1 ih2
    | neg _ ih => exact TensorWeightClosure.neg ih

/-! ## Section 3: Part 2a — Algebraic Torus `𝔾_m^r` -/

private theorem part2a (r : ℕ) (S : ZVec r → Prop) :
    (∀ μ : ZVec r, TorusRepGen S μ) ↔ GeneratesLattice S := by
  have heq : ∀ μ : ZVec r, TorusRepGen S μ ↔ InZSpan S μ := by
    intro μ
    constructor
    · intro h
      induction h with
      | trivial => exact InZSpan.zero
      | of hs => exact InZSpan.of hs
      | tensor _ _ ih1 ih2 => exact InZSpan.add ih1 ih2
      | dual _ ih => exact InZSpan.neg ih
    · intro h
      induction h with
      | zero => exact TorusRepGen.trivial
      | of hs => exact TorusRepGen.of hs
      | add _ _ ih1 ih2 => exact TorusRepGen.tensor ih1 ih2
      | neg _ ih => exact TorusRepGen.dual ih
  exact ⟨fun h μ => (heq μ).mp (h μ), fun h μ => (heq μ).mpr (h μ)⟩

/-! ## Section 4: Part 2b — Concrete `SL_2` Clebsch–Gordan Character Ring -/

private theorem sl2IrrepChar_zero (w : ℤ) :
    sl2IrrepChar 0 w = if w = 0 then 1 else 0 := by
  unfold sl2IrrepChar
  by_cases hw : w = 0
  · subst hw; simp
  · rw [if_neg hw, if_neg]
    omega

private theorem sl2IrrepChar_one (w : ℤ) :
    sl2IrrepChar 1 w = (if w = 1 then 1 else 0) + (if w = -1 then 1 else 0) := by
  unfold sl2IrrepChar
  by_cases h1 : w = 1
  · subst h1; simp
  · by_cases h2 : w = -1
    · subst h2; simp
    · rw [if_neg h1, if_neg h2, if_neg]
      · omega
      · omega

private theorem sl2IrrepChar_add_two (m : ℕ) (w : ℤ) :
    sl2IrrepChar (m + 2) w =
      sl2IrrepChar m w +
      (if w = (m : ℤ) + 2 then 1 else 0) +
      (if w = -((m : ℤ) + 2) then 1 else 0) := by
  unfold sl2IrrepChar
  by_cases hp : w = (m : ℤ) + 2
  · subst hp
    have h1 : (- ((m + 2 : ℕ) : ℤ) ≤ (m : ℤ) + 2 ∧ (m : ℤ) + 2 ≤ ((m + 2 : ℕ) : ℤ)) ∧
        ((m : ℤ) + 2 + ((m + 2 : ℕ) : ℤ)) % 2 = 0 := by omega
    have h2 : ¬ ((- (m : ℤ) ≤ (m : ℤ) + 2 ∧ (m : ℤ) + 2 ≤ (m : ℤ)) ∧
        ((m : ℤ) + 2 + (m : ℤ)) % 2 = 0) := by omega
    have h3 : ¬ ((m : ℤ) + 2 = -((m : ℤ) + 2)) := by omega
    rw [if_pos h1, if_neg h2, if_pos rfl, if_neg h3]
    omega
  · by_cases hm : w = -((m : ℤ) + 2)
    · subst hm
      have h1 : (- ((m + 2 : ℕ) : ℤ) ≤ -((m : ℤ) + 2) ∧ -((m : ℤ) + 2) ≤ ((m + 2 : ℕ) : ℤ)) ∧
          (-((m : ℤ) + 2) + ((m + 2 : ℕ) : ℤ)) % 2 = 0 := by omega
      have h2 : ¬ ((- (m : ℤ) ≤ -((m : ℤ) + 2) ∧ -((m : ℤ) + 2) ≤ (m : ℤ)) ∧
          (-((m : ℤ) + 2) + (m : ℤ)) % 2 = 0) := by omega
      rw [if_pos h1, if_neg h2, if_neg hp, if_pos rfl]
      omega
    · rw [if_neg hp, if_neg hm]
      have hiff : ((- ((m + 2 : ℕ) : ℤ) ≤ w ∧ w ≤ ((m + 2 : ℕ) : ℤ)) ∧
          (w + ((m + 2 : ℕ) : ℤ)) % 2 = 0) ↔
          ((- (m : ℤ) ≤ w ∧ w ≤ (m : ℤ)) ∧ (w + (m : ℤ)) % 2 = 0) := by
        constructor <;> omega
      by_cases hc : (- (m : ℤ) ≤ w ∧ w ≤ (m : ℤ)) ∧ (w + (m : ℤ)) % 2 = 0
      · rw [if_pos (hiff.mpr hc), if_pos hc]; omega
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; omega

private theorem sl2CharMul_delta (B : ℕ) (k : ℤ) (hk : -(B : ℤ) ≤ k ∧ k ≤ (B : ℤ))
    (ψ : SL2Char) (w : ℤ) :
    sl2CharMul (fun x => if x = k then 1 else 0) ψ B w = ψ (w - k) := by
  unfold sl2CharMul
  let j0 : Fin (2 * B + 1) := ⟨(k + B).toNat, by omega⟩
  have hj0 : (j0.1 : ℤ) - (B : ℤ) = k := by
    change ((k + B).toNat : ℤ) - (B : ℤ) = k
    omega
  rw [intSum_single j0]
  · dsimp only; rw [hj0, if_pos rfl]; omega
  · intro j hj
    have hne : (j.1 : ℤ) - (B : ℤ) ≠ k := by
      intro heq
      apply hj
      apply Fin.ext
      change j.1 = (k + B).toNat
      omega
    dsimp only; rw [if_neg hne]; omega

private theorem sl2CharMul_add_left (χ₁ χ₂ ψ : SL2Char) (B : ℕ) (w : ℤ) :
    sl2CharMul (fun x => χ₁ x + χ₂ x) ψ B w = sl2CharMul χ₁ ψ B w + sl2CharMul χ₂ ψ B w := by
  unfold sl2CharMul
  rw [← intSum_add]
  apply intSum_congr
  intro j
  exact Int.add_mul _ _ _

private theorem sl2IrrepChar_shift_exact (n a : ℕ) (ha : 1 ≤ a) (w : ℤ) :
    sl2IrrepChar n (w - (a : ℤ)) + sl2IrrepChar n (w + (a : ℤ)) =
      if a ≤ n then sl2IrrepChar (n + a) w + sl2IrrepChar (n - a) w
      else if a = n + 1 then sl2IrrepChar (n + a) w
      else sl2IrrepChar (n + a) w - sl2IrrepChar (a - n - 2) w := by
  unfold sl2IrrepChar
  by_cases hpar : (w + (n : ℤ) + (a : ℤ)) % 2 = 0
  · have hp_par : (w - (a : ℤ) + (n : ℤ)) % 2 = 0 := by omega
    have hm_par : (w + (a : ℤ) + (n : ℤ)) % 2 = 0 := by omega
    have hbig_par : (w + ((n + a : ℕ) : ℤ)) % 2 = 0 := by omega
    by_cases h1 : a ≤ n
    · have hsm_par : (w + ((n - a : ℕ) : ℤ)) % 2 = 0 := by omega
      rw [if_pos h1]
      by_cases hp : -(n : ℤ) ≤ w - (a : ℤ) ∧ w - (a : ℤ) ≤ (n : ℤ) <;>
      by_cases hm : -(n : ℤ) ≤ w + (a : ℤ) ∧ w + (a : ℤ) ≤ (n : ℤ) <;>
      by_cases hbig : -((n + a : ℕ) : ℤ) ≤ w ∧ w ≤ ((n + a : ℕ) : ℤ) <;>
      by_cases hsm : -((n - a : ℕ) : ℤ) ≤ w ∧ w ≤ ((n - a : ℕ) : ℤ)
      all_goals simp only [hp, hm, hbig, hsm, hp_par, hm_par, hbig_par, hsm_par, and_true]
      all_goals omega
    · rw [if_neg h1]
      by_cases h2 : a = n + 1
      · rw [if_pos h2]
        by_cases hwl : w < 0
        · have hnp : ¬ ((-(n : ℤ) ≤ w - (a : ℤ) ∧ w - (a : ℤ) ≤ (n : ℤ)) ∧ (w - (a : ℤ) + (n : ℤ)) % 2 = 0) := by omega
          rw [if_neg hnp]
          by_cases hlow : -((n + a : ℕ) : ℤ) ≤ w
          · rw [if_pos ⟨⟨by omega, by omega⟩, hm_par⟩, if_pos ⟨⟨hlow, by omega⟩, hbig_par⟩]; omega
          · rw [if_neg (by omega), if_neg (by omega)]; omega
        · have hnm : ¬ ((-(n : ℤ) ≤ w + (a : ℤ) ∧ w + (a : ℤ) ≤ (n : ℤ)) ∧ (w + (a : ℤ) + (n : ℤ)) % 2 = 0) := by omega
          rw [if_neg hnm]
          by_cases hhi : w ≤ ((n + a : ℕ) : ℤ)
          · rw [if_pos ⟨⟨by omega, by omega⟩, hp_par⟩, if_pos ⟨⟨by omega, hhi⟩, hbig_par⟩]; omega
          · rw [if_neg (by omega), if_neg (by omega)]; omega
      · have hsm_par : (w + ((a - n - 2 : ℕ) : ℤ)) % 2 = 0 := by omega
        rw [if_neg h2]
        by_cases hwl : w < -((a - n - 2 : ℕ) : ℤ)
        · have hnp : ¬ ((-(n : ℤ) ≤ w - (a : ℤ) ∧ w - (a : ℤ) ≤ (n : ℤ)) ∧ (w - (a : ℤ) + (n : ℤ)) % 2 = 0) := by omega
          have hnsm : ¬ ((-((a - n - 2 : ℕ) : ℤ) ≤ w ∧ w ≤ ((a - n - 2 : ℕ) : ℤ)) ∧ (w + ((a - n - 2 : ℕ) : ℤ)) % 2 = 0) := by omega
          rw [if_neg hnp, if_neg hnsm]
          by_cases hlow : -((n + a : ℕ) : ℤ) ≤ w
          · rw [if_pos ⟨⟨by omega, by omega⟩, hm_par⟩, if_pos ⟨⟨hlow, by omega⟩, hbig_par⟩]; omega
          · rw [if_neg (by omega), if_neg (by omega)]; omega
        · by_cases hwr : ((a - n - 2 : ℕ) : ℤ) < w
          · have hnm : ¬ ((-(n : ℤ) ≤ w + (a : ℤ) ∧ w + (a : ℤ) ≤ (n : ℤ)) ∧ (w + (a : ℤ) + (n : ℤ)) % 2 = 0) := by omega
            have hnsm : ¬ ((-((a - n - 2 : ℕ) : ℤ) ≤ w ∧ w ≤ ((a - n - 2 : ℕ) : ℤ)) ∧ (w + ((a - n - 2 : ℕ) : ℤ)) % 2 = 0) := by omega
            rw [if_neg hnm, if_neg hnsm]
            by_cases hhi : w ≤ ((n + a : ℕ) : ℤ)
            · rw [if_pos ⟨⟨by omega, by omega⟩, hp_par⟩, if_pos ⟨⟨by omega, hhi⟩, hbig_par⟩]; omega
            · rw [if_neg (by omega), if_neg (by omega)]; omega
          · rw [if_neg (by omega), if_neg (by omega),
              if_pos ⟨⟨by omega, by omega⟩, hbig_par⟩,
              if_pos ⟨⟨by omega, by omega⟩, hsm_par⟩]; omega
  · have hnp : ¬ ((-(n : ℤ) ≤ w - (a : ℤ) ∧ w - (a : ℤ) ≤ (n : ℤ)) ∧ (w - (a : ℤ) + (n : ℤ)) % 2 = 0) := by omega
    have hnm : ¬ ((-(n : ℤ) ≤ w + (a : ℤ) ∧ w + (a : ℤ) ≤ (n : ℤ)) ∧ (w + (a : ℤ) + (n : ℤ)) % 2 = 0) := by omega
    have hnbig : ¬ ((-((n + a : ℕ) : ℤ) ≤ w ∧ w ≤ ((n + a : ℕ) : ℤ)) ∧ (w + ((n + a : ℕ) : ℤ)) % 2 = 0) := by omega
    rw [if_neg hnp, if_neg hnm]
    by_cases h1 : a ≤ n
    · have hnsm : ¬ ((-((n - a : ℕ) : ℤ) ≤ w ∧ w ≤ ((n - a : ℕ) : ℤ)) ∧ (w + ((n - a : ℕ) : ℤ)) % 2 = 0) := by omega
      rw [if_pos h1, if_neg hnbig, if_neg hnsm]
    · rw [if_neg h1]
      by_cases h2 : a = n + 1
      · rw [if_pos h2, if_neg hnbig]; omega
      · have hnsm : ¬ ((-((a - n - 2 : ℕ) : ℤ) ≤ w ∧ w ≤ ((a - n - 2 : ℕ) : ℤ)) ∧ (w + ((a - n - 2 : ℕ) : ℤ)) % 2 = 0) := by omega
        rw [if_neg h2, if_neg hnbig, if_neg hnsm]; omega

private theorem sl2CGSum_succ_shift (m n : ℕ) (w : ℤ) :
    sl2CGSum (m + 2) n w =
      sl2CGSum m n w +
        (if m + 2 ≤ n then sl2IrrepChar (n + (m + 2)) w + sl2IrrepChar (n - (m + 2)) w
         else if m + 2 = n + 1 then sl2IrrepChar (n + (m + 2)) w
         else sl2IrrepChar (n + (m + 2)) w - sl2IrrepChar (m - n) w) := by
  have hint_succ_zero : ∀ (t : ℕ) (f : Fin (t + 1) → ℤ),
      intSum (t + 1) f = f ⟨0, Nat.zero_lt_succ t⟩ +
        intSum t (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
    intro t f
    induction t with
    | zero =>
      change 0 + f ⟨0, Nat.zero_lt_succ 0⟩ = f ⟨0, Nat.zero_lt_succ 0⟩ + 0
      omega
    | succ t ih =>
      conv_lhs => unfold intSum
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      conv_rhs => rw [show intSum (t + 1) (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) =
        intSum t (fun i => f ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.2)⟩) +
        f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ by rfl]
      dsimp only
      omega
  unfold sl2CGSum
  by_cases h1 : m + 2 ≤ n
  · rw [if_pos h1]
    have hmin1 : min (m + 2) n = m + 2 := Nat.min_eq_left h1
    have hmin2 : min m n = m := Nat.min_eq_left (by omega)
    rw [hmin1, hmin2]
    rw [hint_succ_zero (m + 2)]
    conv_lhs => rw [show intSum (m + 2) (fun i : Fin (m + 2) => sl2IrrepChar (m + 2 + n - 2 * (i.1 + 1)) w) =
      intSum (m + 1) (fun i : Fin (m + 1) => sl2IrrepChar (m + 2 + n - 2 * (i.1 + 1)) w) +
      sl2IrrepChar (m + 2 + n - 2 * (m + 1 + 1)) w from rfl]
    dsimp only
    have hfirst : m + 2 + n - 2 * 0 = n + (m + 2) := by omega
    have hlast : m + 2 + n - 2 * (m + 2) = n - (m + 2) := by omega
    rw [hfirst, hlast]
    have hmid : intSum (m + 1) (fun i => sl2IrrepChar (m + 2 + n - 2 * (i.1 + 1)) w) =
        intSum (m + 1) (fun i => sl2IrrepChar (m + n - 2 * i.1) w) := by
      apply intSum_congr; intro i
      have : m + 2 + n - 2 * (i.1 + 1) = m + n - 2 * i.1 := by omega
      rw [this]
    rw [hmid]
    omega
  · rw [if_neg h1]
    by_cases h2 : m + 2 = n + 1
    · rw [if_pos h2]
      have hmin1 : min (m + 2) n = n := Nat.min_eq_right (by omega)
      have hmin2 : min m n = m := Nat.min_eq_left (by omega)
      rw [hmin1, hmin2]
      have hnm : n = m + 1 := by omega
      subst hnm
      rw [hint_succ_zero (m + 1)]
      dsimp only
      have hfirst : m + 2 + (m + 1) - 2 * 0 = m + 1 + (m + 2) := by omega
      rw [hfirst]
      have hmid : intSum (m + 1) (fun i => sl2IrrepChar (m + 2 + (m + 1) - 2 * (i.1 + 1)) w) =
          intSum (m + 1) (fun i => sl2IrrepChar (m + (m + 1) - 2 * i.1) w) := by
        apply intSum_congr; intro i
        have : m + 2 + (m + 1) - 2 * (i.1 + 1) = m + (m + 1) - 2 * i.1 := by omega
        rw [this]
      rw [hmid]
      omega
    · rw [if_neg h2]
      have hmin1 : min (m + 2) n = n := Nat.min_eq_right (by omega)
      have hmin2 : min m n = n := Nat.min_eq_right (by omega)
      rw [hmin1, hmin2]
      rw [hint_succ_zero n]
      dsimp only
      have hfirst : m + 2 + n - 2 * 0 = n + (m + 2) := by omega
      rw [hfirst]
      conv_rhs => unfold intSum
      dsimp only
      have hlast : m + n - 2 * n = m - n := by omega
      rw [hlast]
      have hmid : intSum n (fun i => sl2IrrepChar (m + 2 + n - 2 * (i.1 + 1)) w) =
          intSum n (fun i => sl2IrrepChar (m + n - 2 * i.1) w) := by
        apply intSum_congr; intro i
        have : m + 2 + n - 2 * (i.1 + 1) = m + n - 2 * i.1 := by omega
        rw [this]
      rw [hmid]
      omega

private theorem part2b_cg (m n B : ℕ) (w : ℤ) (hB : m ≤ B) :
    sl2CharMul (sl2IrrepChar m) (sl2IrrepChar n) B w = sl2CGSum m n w := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      have h0 : sl2IrrepChar 0 = fun x => if x = 0 then 1 else 0 := funext sl2IrrepChar_zero
      rw [h0, sl2CharMul_delta B 0 (by omega) (sl2IrrepChar n) w]
      unfold sl2CGSum
      have hmin : min 0 n = 0 := Nat.min_eq_left (Nat.zero_le n)
      rw [hmin, Int.sub_zero]
      change sl2IrrepChar n w = 0 + sl2IrrepChar (0 + n - 2 * 0) w
      have : 0 + n - 2 * 0 = n := by omega
      rw [this]; omega
    | 1 =>
      have h1 : sl2IrrepChar 1 =
          fun x => (if x = 1 then 1 else 0) + (if x = -1 then 1 else 0) :=
        funext sl2IrrepChar_one
      rw [h1, sl2CharMul_add_left,
        sl2CharMul_delta B 1 (by omega), sl2CharMul_delta B (-1) (by omega)]
      have hshift := sl2IrrepChar_shift_exact n 1 (by omega) w
      have hsub : w - (-1 : ℤ) = w + (1 : ℕ) := by omega
      rw [hsub]
      change sl2IrrepChar n (w - (1 : ℕ)) + sl2IrrepChar n (w + (1 : ℕ)) = _
      rw [hshift]
      unfold sl2CGSum
      cases n with
      | zero =>
        have hmin : min 1 0 = 0 := rfl
        rw [hmin, if_neg (by omega), if_pos rfl]
        change sl2IrrepChar (0 + 1) w = 0 + sl2IrrepChar (1 + 0 - 2 * 0) w
        have : 1 + 0 - 2 * 0 = 0 + 1 := rfl
        rw [this]; omega
      | succ n =>
        have hle : 1 ≤ n + 1 := by omega
        rw [if_pos hle]
        have hmin : min 1 (n + 1) = 1 := Nat.min_eq_left hle
        rw [hmin]
        change sl2IrrepChar (n + 1 + 1) w + sl2IrrepChar (n + 1 - 1) w =
          (0 + sl2IrrepChar (1 + (n + 1) - 2 * 0) w) + sl2IrrepChar (1 + (n + 1) - 2 * 1) w
        have ha : 1 + (n + 1) - 2 * 0 = n + 1 + 1 := by omega
        have hb : 1 + (n + 1) - 2 * 1 = n + 1 - 1 := by omega
        rw [ha, hb]
        omega
    | m + 2 =>
      have hsplit : sl2IrrepChar (m + 2) =
          fun x => (sl2IrrepChar m x + (if x = (m : ℤ) + 2 then 1 else 0)) +
            (if x = -((m : ℤ) + 2) then 1 else 0) :=
        funext (sl2IrrepChar_add_two m)
      rw [hsplit, sl2CharMul_add_left, sl2CharMul_add_left,
        sl2CharMul_delta B ((m : ℤ) + 2) (by omega),
        sl2CharMul_delta B (-((m : ℤ) + 2)) (by omega)]
      rw [ih m (by omega) (by omega)]
      have hsub1 : w - ((m : ℤ) + 2) = w - ((m + 2 : ℕ) : ℤ) := by omega
      have hsub2 : w - -((m : ℤ) + 2) = w + ((m + 2 : ℕ) : ℤ) := by omega
      rw [hsub1, hsub2, add_assoc]
      have hshift := sl2IrrepChar_shift_exact n (m + 2) (by omega) w
      have hsub3 : m + 2 - n - 2 = m - n := by omega
      rw [hsub3] at hshift
      rw [hshift, sl2CGSum_succ_shift]

private theorem part2b_gen (S : ℕ → Prop) :
    (∀ m : ℕ, SL2TensorGen S m) ↔ ∃ n : ℕ, S n ∧ n % 2 = 1 := by
  constructor
  · intro hfull
    apply Classical.byContradiction
    intro hno
    have heven : ∀ n : ℕ, S n → n % 2 = 0 := by
      intro n hn
      have hne : n % 2 ≠ 1 := fun h => hno ⟨n, hn, h⟩
      omega
    have hall : ∀ m : ℕ, SL2TensorGen S m → m % 2 = 0 := by
      intro m hm
      induction hm with
      | trivial => rfl
      | of h => exact heven _ h
      | cg_summand _ _ hk ih1 ih2 => omega
    have h1 := hall 1 (hfull 1)
    omega
  · rintro ⟨n, hnS, hnodd⟩
    have hgen_n : SL2TensorGen S n := SL2TensorGen.of hnS
    have hgen_2 : SL2TensorGen S 2 := by
      have h := SL2TensorGen.cg_summand hgen_n hgen_n (k := n - 1) (by omega)
      have heq : n + n - 2 * (n - 1) = 2 := by omega
      rw [heq] at h
      exact h
    have hstep_down : ∀ a : ℕ, SL2TensorGen S (a + 2) → SL2TensorGen S a := by
      intro a ha
      have h := SL2TensorGen.cg_summand ha hgen_2 (k := 2) (by omega)
      have heq : a + 2 + 2 - 2 * 2 = a := by omega
      rw [heq] at h
      exact h
    have hgen_1 : SL2TensorGen S 1 := by
      have hdesc : ∀ t : ℕ, SL2TensorGen S (2 * t + 1) → SL2TensorGen S 1 := by
        intro t
        induction t with
        | zero => intro h; exact h
        | succ t ih =>
          intro h
          have heq : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
          rw [heq] at h
          exact ih (hstep_down _ h)
      have heq : n = 2 * (n / 2) + 1 := by omega
      rw [heq] at hgen_n
      exact hdesc (n / 2) hgen_n
    intro m
    induction m with
    | zero => exact SL2TensorGen.trivial
    | succ m ih =>
      have h := SL2TensorGen.cg_summand ih hgen_1 (k := 0) (by omega)
      have heq : m + 1 - 2 * 0 = m + 1 := by omega
      rw [heq] at h
      exact h

/-! ## Section 5: Part 3 — Classical `SL_n` (`A_{n-1}`, `n ≥ 2`) -/

private theorem slWeightSum_zero (n : ℕ) : slWeightSum n (zZero (n - 1)) = 0 := by
  unfold slWeightSum zZero
  apply intSum_zero; intro i; omega

private theorem slWeightSum_add (n : ℕ) (u v : ZVec (n - 1)) :
    slWeightSum n (zAdd u v) = slWeightSum n u + slWeightSum n v := by
  unfold slWeightSum zAdd
  rw [← intSum_add]
  apply intSum_congr; intro i
  exact Int.mul_add _ _ _

private theorem slWeightSum_neg (n : ℕ) (u : ZVec (n - 1)) :
    slWeightSum n (zNeg u) = -slWeightSum n u := by
  unfold slWeightSum zNeg
  rw [← intSum_neg]
  apply intSum_congr; intro i
  exact Int.mul_neg _ _

private theorem slWeightSum_zBasis (n : ℕ) (k : Fin (n - 1)) :
    slWeightSum n (zBasis k) = ((k.1 + 1 : ℕ) : ℤ) := by
  unfold slWeightSum
  rw [intSum_single k]
  · unfold zBasis; rw [if_pos rfl]; omega
  · intro i hi; unfold zBasis; rw [if_neg hi]; omega

private theorem zBasis_eq {r : ℕ} (k j : Fin r) (h : j.1 = k.1) : zBasis k j = 1 := by
  unfold zBasis; rw [if_pos (Fin.ext h)]

private theorem zBasis_ne {r : ℕ} (k j : Fin r) (h : j.1 ≠ k.1) : zBasis k j = 0 := by
  unfold zBasis; rw [if_neg (fun heq => h (congrArg Fin.val heq))]

private theorem slSimpleRoot_diag (n : ℕ) (i j : Fin (n - 1)) (h : j.1 = i.1) :
    slSimpleRoot n i j = 2 := by
  unfold slSimpleRoot; rw [if_pos h]

private theorem slSimpleRoot_adj (n : ℕ) (i j : Fin (n - 1)) (hne : j.1 ≠ i.1)
    (hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) : slSimpleRoot n i j = -1 := by
  unfold slSimpleRoot; rw [if_neg hne, if_pos hadj]

private theorem slSimpleRoot_zero (n : ℕ) (i j : Fin (n - 1)) (hne : j.1 ≠ i.1)
    (hnadj : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) : slSimpleRoot n i j = 0 := by
  unfold slSimpleRoot; rw [if_neg hne, if_neg hnadj]

private theorem slSimpleRoot_weightSum (n : ℕ) (i : Fin (n - 1)) :
    (n : ℤ) ∣ slWeightSum n (slSimpleRoot n i) := by
  have hdecomp : slSimpleRoot n i =
      zSub (zSub (zSmul 2 (zBasis i))
        (if h : 0 < i.1 then zBasis ⟨i.1 - 1, by omega⟩ else zZero (n - 1)))
        (if h : i.1 + 1 < n - 1 then zBasis ⟨i.1 + 1, h⟩ else zZero (n - 1)) := by
    funext j
    unfold zSub zSmul
    have hpred_val : (if h : 0 < i.1 then zBasis ⟨i.1 - 1, by omega⟩ else zZero (n - 1)) j =
        if j.1 + 1 = i.1 then 1 else 0 := by
      by_cases hp : 0 < i.1
      · rw [dif_pos hp]
        by_cases hjp : j.1 + 1 = i.1
        · rw [if_pos hjp, zBasis_eq _ _ (by (try dsimp only); omega)]
        · rw [if_neg hjp, zBasis_ne _ _ (by (try dsimp only); omega)]
      · rw [dif_neg hp, if_neg (by omega)]; rfl
    have hsucc_val : (if h : i.1 + 1 < n - 1 then zBasis ⟨i.1 + 1, h⟩ else zZero (n - 1)) j =
        if i.1 + 1 = j.1 then 1 else 0 := by
      by_cases hs : i.1 + 1 < n - 1
      · rw [dif_pos hs]
        by_cases hjs : i.1 + 1 = j.1
        · rw [if_pos hjs, zBasis_eq _ _ (by (try dsimp only); omega)]
        · rw [if_neg hjs, zBasis_ne _ _ (by (try dsimp only); omega)]
      · rw [dif_neg hs, if_neg (by omega)]; rfl
    rw [hpred_val, hsucc_val]
    by_cases hji : j.1 = i.1
    · rw [slSimpleRoot_diag n i j hji, zBasis_eq i j hji, if_neg (by omega), if_neg (by omega)]; omega
    · rw [zBasis_ne i j hji]
      by_cases hjp : j.1 + 1 = i.1
      · rw [slSimpleRoot_adj n i j hji (Or.inl hjp), if_pos hjp, if_neg (by omega)]; omega
      · by_cases hjs : i.1 + 1 = j.1
        · rw [slSimpleRoot_adj n i j hji (Or.inr hjs), if_neg hjp, if_pos hjs]; omega
        · rw [slSimpleRoot_zero n i j hji (by omega), if_neg hjp, if_neg hjs]; omega
  have hsmul2 : ∀ u : ZVec (n - 1), slWeightSum n (zSmul 2 u) = 2 * slWeightSum n u := by
    intro u
    have : zSmul 2 u = zAdd u u := by funext j; unfold zSmul zAdd; omega
    rw [this, slWeightSum_add]; omega
  have hsub : ∀ u v : ZVec (n - 1), slWeightSum n (zSub u v) = slWeightSum n u - slWeightSum n v := by
    intro u v
    rw [zSub_eq_add_neg, slWeightSum_add, slWeightSum_neg]; omega
  rw [hdecomp, hsub, hsub, hsmul2, slWeightSum_zBasis]
  by_cases h1 : 0 < i.1 <;> by_cases h2 : i.1 + 1 < n - 1
  · rw [dif_pos h1, dif_pos h2, slWeightSum_zBasis, slWeightSum_zBasis]
    refine ⟨0, ?_⟩; dsimp only; omega
  · rw [dif_pos h1, dif_neg h2, slWeightSum_zBasis, slWeightSum_zero]
    refine ⟨1, ?_⟩; dsimp only; have := i.2; omega
  · rw [dif_neg h1, dif_pos h2, slWeightSum_zero, slWeightSum_zBasis]
    refine ⟨0, ?_⟩; dsimp only; omega
  · rw [dif_neg h1, dif_neg h2, slWeightSum_zero]
    refine ⟨1, ?_⟩; have := i.2; omega

private theorem slRootLattice_iff (n : ℕ) (hn : 2 ≤ n) (v : ZVec (n - 1)) :
    InRootLattice (slRootDatum n) v ↔ (n : ℤ) ∣ slWeightSum n v := by
  have hQ_div : ∀ u : ZVec (n - 1), InRootLattice (slRootDatum n) u →
      (n : ℤ) ∣ slWeightSum n u := by
    intro u hu
    induction hu with
    | zero => rw [slWeightSum_zero]; exact ⟨0, by omega⟩
    | of h =>
      rcases h with ⟨i, rfl⟩
      exact slSimpleRoot_weightSum n i
    | add _ _ ih1 ih2 =>
      rw [slWeightSum_add]
      rcases ih1 with ⟨a, ha⟩; rcases ih2 with ⟨b, hb⟩
      exact ⟨a + b, by rw [ha, hb, Int.mul_add]⟩
    | neg _ ih =>
      rw [slWeightSum_neg]
      rcases ih with ⟨a, ha⟩
      exact ⟨-a, by rw [ha, Int.mul_neg]⟩
  constructor
  · exact hQ_div v
  · intro hdvd
    let e0 : ZVec (n - 1) := zBasis ⟨0, by omega⟩
    have hbasis_rel : ∀ (k : ℕ) (hk : k < n - 1),
        InRootLattice (slRootDatum n) (zSub (zBasis ⟨k, hk⟩) (zSmul ((k + 1 : ℕ) : ℤ) e0)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        match k with
        | 0 =>
          have h0 : zSub (zBasis ⟨0, hk⟩) (zSmul ((0 + 1 : ℕ) : ℤ) e0) = zZero (n - 1) := by
            funext j; unfold zSub zSmul zZero e0; omega
          rw [h0]; exact InZSpan.zero
        | 1 =>
          have h1 : zSub (zBasis ⟨1, hk⟩) (zSmul ((1 + 1 : ℕ) : ℤ) e0) =
              zNeg (slSimpleRoot n ⟨0, by omega⟩) := by
            funext j
            unfold zSub zSmul zNeg e0
            by_cases hj0 : j.1 = 0
            · rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ hj0, slSimpleRoot_diag _ _ _ hj0]; omega
            · by_cases hj1 : j.1 = 1
              · rw [zBasis_eq _ _ hj1, zBasis_ne _ _ hj0, slSimpleRoot_adj _ _ _ hj0 (Or.inr hj1.symm)]; omega
              · rw [zBasis_ne _ _ hj1, zBasis_ne _ _ hj0, slSimpleRoot_zero _ _ _ hj0 (by (try dsimp only); omega)]; omega
          rw [h1]
          exact InZSpan.neg (InZSpan.of ⟨⟨0, by omega⟩, rfl⟩)
        | k + 2 =>
          have hk1 := ih (k + 1) (by omega) (by omega)
          have hk0 := ih k (by omega) (by omega)
          have hα : InRootLattice (slRootDatum n) (slSimpleRoot n ⟨k + 1, by omega⟩) :=
            InZSpan.of ⟨⟨k + 1, by omega⟩, rfl⟩
          have heq : zSub (zBasis ⟨k + 2, hk⟩) (zSmul ((k + 2 + 1 : ℕ) : ℤ) e0) =
              zSub (zSub (zSmul 2 (zSub (zBasis ⟨k + 1, by omega⟩) (zSmul ((k + 1 + 1 : ℕ) : ℤ) e0)))
                (zSub (zBasis ⟨k, by omega⟩) (zSmul ((k + 1 : ℕ) : ℤ) e0)))
                (slSimpleRoot n ⟨k + 1, by omega⟩) := by
            funext j
            unfold zSub zSmul
            dsimp only
            have he0 : ((k + 2 + 1 : ℕ) : ℤ) * e0 j =
                2 * (((k + 1 + 1 : ℕ) : ℤ) * e0 j) - ((k + 1 : ℕ) : ℤ) * e0 j := by
              have h1 : ((k + 2 + 1 : ℕ) : ℤ) = 2 * ((k + 1 + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
              rw [h1, Int.sub_mul, Int.mul_assoc]
            by_cases hjk : j.1 = k
            · rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ hjk,
                slSimpleRoot_adj _ _ _ (by (try dsimp only); omega) (Or.inl (by (try dsimp only); omega))]; omega
            · by_cases hjk1 : j.1 = k + 1
              · rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ hjk1, zBasis_ne _ _ hjk,
                  slSimpleRoot_diag _ _ _ hjk1]; omega
              · by_cases hjk2 : j.1 = k + 2
                · rw [zBasis_eq _ _ hjk2, zBasis_ne _ _ hjk1, zBasis_ne _ _ hjk,
                    slSimpleRoot_adj _ _ _ hjk1 (Or.inr (by (try dsimp only); omega))]; omega
                · rw [zBasis_ne _ _ hjk2, zBasis_ne _ _ hjk1, zBasis_ne _ _ hjk,
                    slSimpleRoot_zero _ _ _ hjk1 (by (try dsimp only); omega)]; omega
          rw [heq]
          exact inZSpan_sub (inZSpan_sub (inZSpan_smul hk1 2) hk0) hα
    have hn_e0 : InRootLattice (slRootDatum n) (zSmul (n : ℤ) e0) := by
      by_cases hn2 : n = 2
      · have hα : InRootLattice (slRootDatum n) (slSimpleRoot n ⟨0, by omega⟩) :=
          InZSpan.of ⟨⟨0, by omega⟩, rfl⟩
        have heq : zSmul (n : ℤ) e0 = slSimpleRoot n ⟨0, by omega⟩ := by
          funext j
          have hj0 : j.1 = 0 := by omega
          unfold zSmul e0
          rw [zBasis_eq _ _ hj0, slSimpleRoot_diag _ _ _ hj0]; omega
        rw [heq]; exact hα
      · have hlast := hbasis_rel (n - 2) (by omega)
        have hprev := hbasis_rel (n - 3) (by omega)
        have hα : InRootLattice (slRootDatum n) (slSimpleRoot n ⟨n - 2, by omega⟩) :=
          InZSpan.of ⟨⟨n - 2, by omega⟩, rfl⟩
        have heq : zSmul (n : ℤ) e0 =
            zAdd (zSub (slSimpleRoot n ⟨n - 2, by omega⟩)
              (zSmul 2 (zSub (zBasis ⟨n - 2, by omega⟩) (zSmul ((n - 2 + 1 : ℕ) : ℤ) e0))))
              (zSub (zBasis ⟨n - 3, by omega⟩) (zSmul ((n - 3 + 1 : ℕ) : ℤ) e0)) := by
          funext j
          unfold zSmul zAdd zSub
          dsimp only
          have he0 : (n : ℤ) * e0 j =
              2 * (((n - 2 + 1 : ℕ) : ℤ) * e0 j) - ((n - 3 + 1 : ℕ) : ℤ) * e0 j := by
            have h1 : (n : ℤ) = 2 * ((n - 2 + 1 : ℕ) : ℤ) - ((n - 3 + 1 : ℕ) : ℤ) := by omega
            rw [h1, Int.sub_mul, Int.mul_assoc]
          by_cases h1 : j.1 = n - 2
          · rw [slSimpleRoot_diag _ _ _ h1, zBasis_eq _ _ h1, zBasis_ne _ _ (by (try dsimp only); omega)]; omega
          · by_cases h2 : j.1 = n - 3
            · rw [slSimpleRoot_adj _ _ _ h1 (Or.inl (by (try dsimp only); omega)), zBasis_ne _ _ h1, zBasis_eq _ _ h2]; omega
            · rw [slSimpleRoot_zero _ _ _ h1 (by (try dsimp only); omega), zBasis_ne _ _ h1, zBasis_ne _ _ h2]; omega
        rw [heq]
        exact InZSpan.add (inZSpan_sub hα (inZSpan_smul hlast 2)) hprev
    have hv_rel : InRootLattice (slRootDatum n) (zSub v (zSmul (slWeightSum n v) e0)) := by
      have hpref : ∀ (m : ℕ) (hm : m ≤ n - 1),
          InRootLattice (slRootDatum n)
            (zSub (fun j : Fin (n - 1) => if j.1 < m then v j else 0)
              (zSmul (intSum m (fun i => ((i.1 + 1 : ℕ) : ℤ) * v ⟨i.1, by have := i.2; omega⟩)) e0)) := by
        intro m hm
        induction m with
        | zero =>
          have h0 : zSub (fun j : Fin (n - 1) => if j.1 < 0 then v j else 0)
              (zSmul (intSum 0 (fun i => ((i.1 + 1 : ℕ) : ℤ) * v ⟨i.1, by omega⟩)) e0) =
              zZero (n - 1) := by
            funext j; unfold zSub zSmul zZero intSum; simp
          rw [h0]; exact InZSpan.zero
        | succ m ih =>
          have hprev := ih (by omega)
          have hstep := inZSpan_smul (hbasis_rel m (by omega)) (v ⟨m, by omega⟩)
          have heq : zSub (fun j : Fin (n - 1) => if j.1 < m + 1 then v j else 0)
              (zSmul (intSum (m + 1) (fun i => ((i.1 + 1 : ℕ) : ℤ) * v ⟨i.1, by omega⟩)) e0) =
              zAdd (zSub (fun j : Fin (n - 1) => if j.1 < m then v j else 0)
                  (zSmul (intSum m (fun i => ((i.1 + 1 : ℕ) : ℤ) * v ⟨i.1, by omega⟩)) e0))
                (zSmul (v ⟨m, by omega⟩)
                  (zSub (zBasis ⟨m, by omega⟩) (zSmul ((m + 1 : ℕ) : ℤ) e0))) := by
            funext j
            unfold zAdd zSub zSmul
            conv_lhs => unfold intSum
            dsimp only
            have hmul : (intSum m (fun i : Fin m => ((i.1 + 1 : ℕ) : ℤ) * v ⟨i.1, by omega⟩) +
                  ((m + 1 : ℕ) : ℤ) * v ⟨m, by omega⟩) * e0 j =
                intSum m (fun i : Fin m => ((i.1 + 1 : ℕ) : ℤ) * v ⟨i.1, by omega⟩) * e0 j +
                  v ⟨m, by omega⟩ * (((m + 1 : ℕ) : ℤ) * e0 j) := by
              rw [Int.add_mul, Int.mul_comm (((m + 1 : ℕ) : ℤ)) (v ⟨m, by omega⟩), Int.mul_assoc]
            by_cases h1 : j.1 < m
            · rw [if_pos (by omega), if_pos h1, zBasis_ne _ _ (by (try dsimp only); omega), Int.mul_sub]; omega
            · by_cases h2 : j.1 = m
              · have hjeq : j = ⟨m, by omega⟩ := Fin.ext h2
                rw [if_pos (by omega), if_neg h1, zBasis_eq _ _ h2, Int.mul_sub, hmul, hjeq]; omega
              · rw [if_neg (by omega), if_neg h1, zBasis_ne _ _ h2, Int.mul_sub]; omega
          rw [heq]
          exact InZSpan.add hprev hstep
      have hfull := hpref (n - 1) (Nat.le_refl _)
      have heq1 : (fun j : Fin (n - 1) => if j.1 < n - 1 then v j else 0) = v := by
        funext j; rw [if_pos j.2]
      have heq2 : intSum (n - 1) (fun i : Fin (n - 1) => ((i.1 + 1 : ℕ) : ℤ) * v ⟨i.1, by omega⟩) =
          slWeightSum n v := by
        unfold slWeightSum; apply intSum_congr; intro i; rfl
      rw [heq1, heq2] at hfull
      exact hfull
    rcases hdvd with ⟨q, hq⟩
    have hq_e0 : InRootLattice (slRootDatum n) (zSmul (slWeightSum n v) e0) := by
      have : zSmul (slWeightSum n v) e0 = zSmul q (zSmul (n : ℤ) e0) := by
        funext j; unfold zSmul; rw [hq, Int.mul_comm (n : ℤ) q, Int.mul_assoc]
      rw [this]
      exact inZSpan_smul hn_e0 q
    have hv_eq : v = zAdd (zSub v (zSmul (slWeightSum n v) e0)) (zSmul (slWeightSum n v) e0) := by
      funext j; unfold zAdd zSub; omega
    rw [hv_eq]
    exact InZSpan.add hv_rel hq_e0

private theorem sl_dynkin_connected (n : ℕ) (i j : Fin (n - 1)) :
    DynkinConnected (slRootDatum n) i j := by
  have hstep_up : ∀ (k : ℕ) (hk : k + 1 < n - 1),
      DynkinConnected (slRootDatum n) ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
    intro k hk
    apply DynkinConnected.step _ (DynkinConnected.refl _)
    change zDot (slSimpleRoot n ⟨k, by omega⟩) (zBasis ⟨k + 1, hk⟩) ≠ 0
    rw [zDot_zBasis]
    unfold slSimpleRoot
    dsimp only
    rw [if_neg (by omega), if_pos (Or.inr rfl)]
    omega
  have hfrom0 : ∀ (k : ℕ) (hk : k < n - 1),
      DynkinConnected (slRootDatum n) ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact DynkinConnected.refl _
    | succ k ih =>
      intro hk
      exact dynkinConnected_trans (ih (by omega)) (hstep_up k hk)
  exact dynkinConnected_trans (dynkinConnected_symm (hfrom0 i.1 i.2)) (hfrom0 j.1 j.2)

private theorem part3_family (n : ℕ) (hn : 2 ≤ n) (S : ZVec (n - 1) → Prop) :
    (∀ v : ZVec (n - 1), TensorWeightClosure (slRootDatum n) S v) ↔
      InZSpan1 (fun x : ℤ => (∃ μ, S μ ∧ x = slWeightSum n μ) ∨ x = (n : ℤ)) 1 := by
  let T1 : ℤ → Prop := fun x => (∃ μ, S μ ∧ x = slWeightSum n μ) ∨ x = (n : ℤ)
  rw [part1 (n - 1) (n - 1) (slRootDatum n) S]
  constructor
  · rintro ⟨_, hgen⟩
    have he0 : InZSpan (fun v => S v ∨ InRootLattice (slRootDatum n) v) (zBasis ⟨0, by omega⟩) :=
      hgen (zBasis ⟨0, by omega⟩)
    have hmap : ∀ u : ZVec (n - 1),
        InZSpan (fun v => S v ∨ InRootLattice (slRootDatum n) v) u →
        InZSpan1 T1 (slWeightSum n u) := by
      intro u hu
      induction hu with
      | zero => rw [slWeightSum_zero]; exact InZSpan1.zero
      | of h =>
        rcases h with hS | hQ
        · exact InZSpan1.of (Or.inl ⟨_, hS, rfl⟩)
        · rcases (slRootLattice_iff n hn _).mp hQ with ⟨q, hq⟩
          rw [hq, Int.mul_comm]
          exact inZSpan1_smul (InZSpan1.of (Or.inr rfl)) q
      | add _ _ ih1 ih2 => rw [slWeightSum_add]; exact InZSpan1.add ih1 ih2
      | neg _ ih => rw [slWeightSum_neg]; exact InZSpan1.neg ih
    have h1 := hmap _ he0
    rw [slWeightSum_zBasis] at h1
    exact h1
  · intro h1
    -- First show ∃ μ ∈ S with μ ≠ 0 (since n ≥ 2 does not divide 1)
    have hact : ∀ i : Fin (n - 1), ∃ j : Fin (n - 1), DynkinConnected (slRootDatum n) i j ∧
        ∃ μ : ZVec (n - 1), S μ ∧ zDot μ ((slRootDatum n).simpleCoroot j) ≠ 0 := by
      intro i
      have hne0 : ∃ μ : ZVec (n - 1), S μ ∧ slWeightSum n μ ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        have hall : ∀ x : ℤ, InZSpan1 T1 x → (n : ℤ) ∣ x := by
          intro x hx
          induction hx with
          | zero => exact ⟨0, by omega⟩
          | of h =>
            rcases h with ⟨μ, hμ, rfl⟩ | rfl
            · have hz : slWeightSum n μ = 0 := by
                apply Classical.byContradiction
                intro hne; exact hno ⟨μ, hμ, hne⟩
              rw [hz]; exact ⟨0, by omega⟩
            · exact ⟨1, by omega⟩
          | add _ _ ih1 ih2 =>
            rcases ih1 with ⟨a, ha⟩; rcases ih2 with ⟨b, hb⟩
            exact ⟨a + b, by rw [ha, hb, Int.mul_add]⟩
          | neg _ ih =>
            rcases ih with ⟨a, ha⟩
            exact ⟨-a, by rw [ha, Int.mul_neg]⟩
        rcases hall 1 h1 with ⟨q, hq⟩
        have : (n : ℤ) * q = 1 := hq.symm
        by_cases hq0 : q ≤ 0
        · have : (n : ℤ) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
          omega
        · have : (n : ℤ) * 1 ≤ (n : ℤ) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rcases hne0 with ⟨μ, hμ, hsum⟩
      have hexj : ∃ j : Fin (n - 1), μ j ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hsum
        unfold slWeightSum
        apply intSum_zero
        intro j
        have hj : μ j = 0 := Classical.byContradiction fun h => hno ⟨j, h⟩
        rw [hj]; omega
      rcases hexj with ⟨j, hj⟩
      refine ⟨j, sl_dynkin_connected n i j, μ, hμ, ?_⟩
      change zDot μ (zBasis j) ≠ 0
      rw [zDot_zBasis]
      exact hj
    -- Second show GeneratesLattice (fun v => S v ∨ InRootLattice (slRootDatum n) v)
    have hgen : GeneratesLattice (fun v => S v ∨ InRootLattice (slRootDatum n) v) := by
      let G := fun v : ZVec (n - 1) => InZSpan (fun w => S w ∨ InRootLattice (slRootDatum n) w) v
      have he0_lift : ∀ x : ℤ, InZSpan1 T1 x → G (zSmul x (zBasis ⟨0, by omega⟩)) := by
        intro x hx
        induction hx with
        | zero =>
          have : zSmul 0 (zBasis ⟨0, by omega⟩) = zZero (n - 1) := by
            funext j; unfold zSmul zZero; omega
          rw [this]; exact InZSpan.zero
        | of h =>
          rcases h with ⟨μ, hμ, rfl⟩ | rfl
          · have hdiff : InRootLattice (slRootDatum n)
                (zSub (zSmul (slWeightSum n μ) (zBasis ⟨0, by omega⟩)) μ) := by
              rw [slRootLattice_iff n hn]
              have hsub : slWeightSum n (zSub (zSmul (slWeightSum n μ) (zBasis ⟨0, by omega⟩)) μ) = 0 := by
                rw [zSub_eq_add_neg, slWeightSum_add, slWeightSum_neg]
                have hsmul : ∀ c : ℤ, slWeightSum n (zSmul c (zBasis ⟨0, by omega⟩)) = c := by
                  intro c
                  unfold slWeightSum zSmul
                  rw [intSum_single ⟨0, by omega⟩]
                  · unfold zBasis; rw [if_pos rfl]; dsimp only; omega
                  · intro i hi; unfold zBasis; rw [if_neg hi]; omega
                rw [hsmul]; omega
              rw [hsub]; exact ⟨0, by omega⟩
            have heq : zSmul (slWeightSum n μ) (zBasis ⟨0, by omega⟩) =
                zAdd μ (zSub (zSmul (slWeightSum n μ) (zBasis ⟨0, by omega⟩)) μ) := by
              funext j; unfold zAdd zSub; omega
            rw [heq]
            exact InZSpan.add (InZSpan.of (Or.inl hμ)) (InZSpan.of (Or.inr hdiff))
          · have hnQ : InRootLattice (slRootDatum n) (zSmul (n : ℤ) (zBasis ⟨0, by omega⟩)) := by
              rw [slRootLattice_iff n hn]
              have hsmul : slWeightSum n (zSmul (n : ℤ) (zBasis ⟨0, by omega⟩)) = (n : ℤ) := by
                unfold slWeightSum zSmul
                rw [intSum_single ⟨0, by omega⟩]
                · unfold zBasis; rw [if_pos rfl]; dsimp only; omega
                · intro i hi; unfold zBasis; rw [if_neg hi]; omega
              rw [hsmul]
            exact InZSpan.of (Or.inr hnQ)
        | @add a b _ _ ih1 ih2 =>
          have : zSmul (a + b) (zBasis (⟨0, by omega⟩ : Fin (n - 1))) =
              zAdd (zSmul a (zBasis (⟨0, by omega⟩ : Fin (n - 1))))
                (zSmul b (zBasis (⟨0, by omega⟩ : Fin (n - 1)))) := by
            funext j; unfold zSmul zAdd; exact Int.add_mul _ _ _
          rw [this]; exact InZSpan.add ih1 ih2
        | @neg a _ ih =>
          have : zSmul (-a) (zBasis (⟨0, by omega⟩ : Fin (n - 1))) =
              zNeg (zSmul a (zBasis (⟨0, by omega⟩ : Fin (n - 1)))) := by
            funext j; unfold zSmul zNeg; exact Int.neg_mul _ _
          rw [this]; exact InZSpan.neg ih
      have he0 : G (zBasis (⟨0, by omega⟩ : Fin (n - 1))) := by
        have h := he0_lift 1 h1
        have : zSmul 1 (zBasis (⟨0, by omega⟩ : Fin (n - 1))) =
            zBasis (⟨0, by omega⟩ : Fin (n - 1)) := by
          funext j; unfold zSmul; omega
        rw [this] at h
        exact h
      intro v
      have hdiff : InRootLattice (slRootDatum n)
          (zSub v (zSmul (slWeightSum n v) (zBasis ⟨0, by omega⟩))) := by
        rw [slRootLattice_iff n hn]
        rw [zSub_eq_add_neg, slWeightSum_add, slWeightSum_neg]
        have hsmul : slWeightSum n (zSmul (slWeightSum n v) (zBasis ⟨0, by omega⟩)) =
            slWeightSum n v := by
          unfold slWeightSum zSmul
          rw [intSum_single ⟨0, by omega⟩]
          · unfold zBasis; rw [if_pos rfl]; dsimp only; omega
          · intro i hi; unfold zBasis; rw [if_neg hi]; omega
        rw [hsmul]
        exact ⟨0, by omega⟩
      have heq : v = zAdd (zSub v (zSmul (slWeightSum n v) (zBasis ⟨0, by omega⟩)))
          (zSmul (slWeightSum n v) (zBasis ⟨0, by omega⟩)) := by
        funext j; unfold zAdd zSub; omega
      rw [heq]
      exact InZSpan.add (InZSpan.of (Or.inr hdiff)) (inZSpan_smul he0 (slWeightSum n v))
    exact ⟨hact, hgen⟩

private theorem part3_single (n : ℕ) (hn : 2 ≤ n) (w : ZVec (n - 1)) :
    (∀ v : ZVec (n - 1), TensorWeightClosure (slRootDatum n) (fun u => u = w) v) ↔
      Nat.Coprime (slWeightSum n w).natAbs n := by
  rw [part3_family n hn (fun u => u = w)]
  let a : ℤ := slWeightSum n w
  let T1 : ℤ → Prop := fun x => (∃ μ, μ = w ∧ x = slWeightSum n μ) ∨ x = (n : ℤ)
  constructor
  · intro h1
    have hdiv : ∀ x : ℤ, InZSpan1 T1 x → ((Nat.gcd a.natAbs n : ℕ) : ℤ) ∣ x := by
      intro x hx
      induction hx with
      | zero => exact ⟨0, by omega⟩
      | of h =>
        rcases h with ⟨μ, rfl, rfl⟩ | rfl
        · rcases Nat.gcd_dvd_left a.natAbs n with ⟨q, hq⟩
          have hq' : ((a.natAbs : ℕ) : ℤ) = ((Nat.gcd a.natAbs n : ℕ) : ℤ) * (q : ℤ) := by
            conv_lhs => rw [hq]
            exact Int.natCast_mul _ _
          by_cases ha : 0 ≤ a
          · exact ⟨(q : ℤ), by dsimp only [a] at hq' ha; omega⟩
          · exact ⟨-(q : ℤ), by rw [Int.mul_neg]; dsimp only [a] at hq' ha; omega⟩
        · have hg : Nat.gcd a.natAbs n ∣ n := Nat.gcd_dvd_right _ _
          exact Int.ofNat_dvd.mpr hg
      | add _ _ ih1 ih2 =>
        rcases ih1 with ⟨p, hp⟩; rcases ih2 with ⟨q, hq⟩
        exact ⟨p + q, by rw [hp, hq, Int.mul_add]⟩
      | neg _ ih =>
        rcases ih with ⟨p, hp⟩
        exact ⟨-p, by rw [hp, Int.mul_neg]⟩
    have hdvd1 : Nat.gcd a.natAbs n ∣ 1 := by
      have h := hdiv 1 h1
      exact Int.ofNat_dvd.mp h
    exact Nat.eq_one_of_dvd_one hdvd1
  · intro hcop
    have hbez : (Nat.gcd a.natAbs n : ℤ) = a * Int.gcdA a (n : ℤ) + (n : ℤ) * Int.gcdB a (n : ℤ) := by
      have hg := Int.gcd_eq_gcd_ab a (n : ℤ)
      have heq : Int.gcd a (n : ℤ) = Nat.gcd a.natAbs n := rfl
      rw [← heq]
      exact hg
    have hgcd1 : (Nat.gcd a.natAbs n : ℤ) = 1 := by
      have : Nat.gcd a.natAbs n = 1 := hcop
      rw [this]; rfl
    rw [hgcd1] at hbez
    rw [hbez]
    have ha : InZSpan1 T1 a := InZSpan1.of (Or.inl ⟨w, rfl, rfl⟩)
    have hnT : InZSpan1 T1 (n : ℤ) := InZSpan1.of (Or.inr rfl)
    rw [Int.mul_comm a, Int.mul_comm (n : ℤ)]
    exact InZSpan1.add (inZSpan1_smul ha _) (inZSpan1_smul hnT _)

private theorem part3_std (n : ℕ) (hn : 2 ≤ n) :
    ∀ v : ZVec (n - 1), TensorWeightClosure (slRootDatum n) (fun u => u = slStdWeight n hn) v := by
  rw [part3_single n hn (slStdWeight n hn)]
  unfold slStdWeight
  rw [slWeightSum_zBasis]
  exact Nat.coprime_one_left n

private theorem part3_adj (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ v : ZVec (n - 1), TensorWeightClosure (slRootDatum n) (fun u => u = slAdjWeight n hn) v := by
  rw [part3_single n hn (slAdjWeight n hn)]
  unfold slAdjWeight
  rw [slWeightSum_add, slWeightSum_zBasis, slWeightSum_zBasis]
  have hsum : ((0 + 1 : ℕ) : ℤ) + ((n - 2 + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [hsum]
  have habs : (n : ℤ).natAbs = n := Int.natAbs_natCast n
  rw [habs]
  intro hcop
  have hgcd : Nat.gcd n n = 1 := hcop
  rw [Nat.gcd_self] at hgcd
  omega

/-! ## Section 6: Part 4 — Classical `Spin_{2m}` (`D_m`, `m ≥ 3`) Parity Dichotomy -/

private theorem spin_dynkin_connected (m : ℕ) (hm : 3 ≤ m) (i j : Fin m) :
    DynkinConnected (spinRootDatum m) i j := by
  have hstep_adj : ∀ (a b : Fin m), a.1 ≠ b.1 → spinAdj m a.1 b.1 →
      DynkinConnected (spinRootDatum m) a b := by
    intro a b hne hadj
    apply DynkinConnected.step _ (DynkinConnected.refl _)
    change zDot (spinSimpleRoot m a) (zBasis b) ≠ 0
    rw [zDot_zBasis]
    unfold spinSimpleRoot
    rw [if_neg (fun h => hne h.symm), if_pos hadj]
    omega
  have hchain : ∀ (k : ℕ) (hk : k ≤ m - 3),
      DynkinConnected (spinRootDatum m) ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact DynkinConnected.refl _
    | succ k ih =>
      intro hk
      refine dynkinConnected_trans (ih (by omega)) (hstep_adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp only; omega) ?_)
      unfold spinAdj
      exact Or.inl ⟨rfl, hk⟩
  have hfrom0 : ∀ (x : Fin m), DynkinConnected (spinRootDatum m) ⟨0, by omega⟩ x := by
    intro x
    by_cases hx : x.1 ≤ m - 3
    · exact hchain x.1 hx
    · refine dynkinConnected_trans (hchain (m - 3) (Nat.le_refl _))
        (hstep_adj ⟨m - 3, by omega⟩ x (by dsimp only; omega) ?_)
      unfold spinAdj
      refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      omega
  exact dynkinConnected_trans (dynkinConnected_symm (hfrom0 i)) (hfrom0 j)

private theorem spinSimpleRoot_diag (m : ℕ) (i j : Fin m) (h : j.1 = i.1) :
    spinSimpleRoot m i j = 2 := by
  unfold spinSimpleRoot; rw [if_pos h]

private theorem spinSimpleRoot_adj (m : ℕ) (i j : Fin m) (hne : j.1 ≠ i.1)
    (hadj : spinAdj m i.1 j.1) : spinSimpleRoot m i j = -1 := by
  unfold spinSimpleRoot; rw [if_neg hne, if_pos hadj]

private theorem spinSimpleRoot_zero (m : ℕ) (i j : Fin m) (hne : j.1 ≠ i.1)
    (hnadj : ¬ spinAdj m i.1 j.1) : spinSimpleRoot m i j = 0 := by
  unfold spinSimpleRoot; rw [if_neg hne, if_neg hnadj]

private theorem spin_chain_rel (m : ℕ) (hm : 3 ≤ m) :
    ∀ (k : ℕ) (hk : k ≤ m - 3),
      InRootLattice (spinRootDatum m)
        (zSub (zBasis ⟨k, by omega⟩) (zSmul ((k + 1 : ℕ) : ℤ) (zBasis ⟨0, by omega⟩))) := by
  let e0 : ZVec m := zBasis ⟨0, by omega⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 =>
      have h0 : zSub (zBasis ⟨0, by omega⟩) (zSmul ((0 + 1 : ℕ) : ℤ) e0) = zZero m := by
        funext j; unfold zSub zSmul zZero e0; omega
      rw [h0]; exact InZSpan.zero
    | 1 =>
      have h1 : zSub (zBasis ⟨1, by omega⟩) (zSmul ((1 + 1 : ℕ) : ℤ) e0) =
          zNeg (spinSimpleRoot m ⟨0, by omega⟩) := by
        funext j
        unfold zSub zSmul zNeg e0
        by_cases hj0 : j.1 = 0
        · rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ hj0, spinSimpleRoot_diag _ _ _ hj0]; omega
        · by_cases hj1 : j.1 = 1
          · have hadj : spinAdj m 0 j.1 := by unfold spinAdj; omega
            rw [zBasis_eq _ _ hj1, zBasis_ne _ _ hj0, spinSimpleRoot_adj _ _ _ hj0 hadj]; omega
          · have hnadj : ¬ spinAdj m 0 j.1 := by unfold spinAdj; omega
            rw [zBasis_ne _ _ hj1, zBasis_ne _ _ hj0, spinSimpleRoot_zero _ _ _ hj0 hnadj]; omega
      rw [h1]
      exact InZSpan.neg (InZSpan.of ⟨⟨0, by omega⟩, rfl⟩)
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega) (by omega)
      have hk0 := ih k (by omega) (by omega)
      have hα : InRootLattice (spinRootDatum m) (spinSimpleRoot m ⟨k + 1, by omega⟩) :=
        InZSpan.of ⟨⟨k + 1, by omega⟩, rfl⟩
      have heq : zSub (zBasis ⟨k + 2, by omega⟩) (zSmul ((k + 2 + 1 : ℕ) : ℤ) e0) =
          zSub (zSub (zSmul 2 (zSub (zBasis ⟨k + 1, by omega⟩) (zSmul ((k + 1 + 1 : ℕ) : ℤ) e0)))
            (zSub (zBasis ⟨k, by omega⟩) (zSmul ((k + 1 : ℕ) : ℤ) e0)))
            (spinSimpleRoot m ⟨k + 1, by omega⟩) := by
        funext j
        unfold zSub zSmul
        dsimp only
        have he0 : ((k + 2 + 1 : ℕ) : ℤ) * e0 j =
            2 * (((k + 1 + 1 : ℕ) : ℤ) * e0 j) - ((k + 1 : ℕ) : ℤ) * e0 j := by
          have h1 : ((k + 2 + 1 : ℕ) : ℤ) = 2 * ((k + 1 + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
          rw [h1, Int.sub_mul, Int.mul_assoc]
        by_cases hjk : j.1 = k
        · have hadj : spinAdj m (k + 1) j.1 := by unfold spinAdj; omega
          rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ hjk,
            spinSimpleRoot_adj _ _ _ (by (try dsimp only); omega) hadj]; omega
        · by_cases hjk1 : j.1 = k + 1
          · rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ hjk1, zBasis_ne _ _ hjk,
              spinSimpleRoot_diag _ _ _ hjk1]; omega
          · by_cases hjk2 : j.1 = k + 2
            · have hadj : spinAdj m (k + 1) j.1 := by unfold spinAdj; omega
              rw [zBasis_eq _ _ hjk2, zBasis_ne _ _ hjk1, zBasis_ne _ _ hjk,
                spinSimpleRoot_adj _ _ _ hjk1 hadj]; omega
            · have hnadj : ¬ spinAdj m (k + 1) j.1 := by unfold spinAdj; omega
              rw [zBasis_ne _ _ hjk2, zBasis_ne _ _ hjk1, zBasis_ne _ _ hjk,
                spinSimpleRoot_zero _ _ _ hjk1 hnadj]; omega
      rw [heq]
      exact inZSpan_sub (inZSpan_sub (inZSpan_smul hk1 2) hk0) hα

private theorem spin_fork_rels (m : ℕ) (hm : 3 ≤ m) :
    InRootLattice (spinRootDatum m)
      (zSub (zSmul 2 (spinHalfPlus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) (zBasis ⟨0, by omega⟩))) ∧
    InRootLattice (spinRootDatum m)
      (zSub (zSmul 2 (spinHalfMinus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) (zBasis ⟨0, by omega⟩))) ∧
    InRootLattice (spinRootDatum m)
      (zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm))
        (zSmul ((m - 1 : ℕ) : ℤ) (zBasis ⟨0, by omega⟩))) := by
  let e0 : ZVec m := zBasis ⟨0, by omega⟩
  have hfork_rel := spin_chain_rel m hm (m - 3) (Nat.le_refl _)
  have hαp : InRootLattice (spinRootDatum m) (spinSimpleRoot m ⟨m - 2, by omega⟩) :=
    InZSpan.of ⟨⟨m - 2, by omega⟩, rfl⟩
  have hαm : InRootLattice (spinRootDatum m) (spinSimpleRoot m ⟨m - 1, by omega⟩) :=
    InZSpan.of ⟨⟨m - 1, by omega⟩, rfl⟩
  have hαf : InRootLattice (spinRootDatum m) (spinSimpleRoot m ⟨m - 3, by omega⟩) :=
    InZSpan.of ⟨⟨m - 3, by omega⟩, rfl⟩
  have hp : InRootLattice (spinRootDatum m)
      (zSub (zSmul 2 (spinHalfPlus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0)) := by
    have heq : zSub (zSmul 2 (spinHalfPlus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0) =
        zAdd (spinSimpleRoot m ⟨m - 2, by omega⟩)
          (zSub (zBasis ⟨m - 3, by omega⟩) (zSmul ((m - 3 + 1 : ℕ) : ℤ) e0)) := by
      funext j
      unfold zSub zSmul zAdd spinHalfPlus
      dsimp only
      have he0 : ((m - 2 : ℕ) : ℤ) * e0 j = ((m - 3 + 1 : ℕ) : ℤ) * e0 j := by
        congr 1; omega
      by_cases h1 : j.1 = m - 2
      · rw [zBasis_eq _ _ h1, spinSimpleRoot_diag _ _ _ h1, zBasis_ne _ _ (by (try dsimp only); omega)]; omega
      · by_cases h2 : j.1 = m - 3
        · have hadj : spinAdj m (m - 2) j.1 := by unfold spinAdj; omega
          rw [zBasis_ne _ _ h1, spinSimpleRoot_adj _ _ _ h1 hadj, zBasis_eq _ _ h2]; omega
        · have hnadj : ¬ spinAdj m (m - 2) j.1 := by unfold spinAdj; omega
          rw [zBasis_ne _ _ h1, spinSimpleRoot_zero _ _ _ h1 hnadj, zBasis_ne _ _ h2]; omega
    rw [heq]; exact InZSpan.add hαp hfork_rel
  have hm_rel : InRootLattice (spinRootDatum m)
      (zSub (zSmul 2 (spinHalfMinus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0)) := by
    have heq : zSub (zSmul 2 (spinHalfMinus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0) =
        zAdd (spinSimpleRoot m ⟨m - 1, by omega⟩)
          (zSub (zBasis ⟨m - 3, by omega⟩) (zSmul ((m - 3 + 1 : ℕ) : ℤ) e0)) := by
      funext j
      unfold zSub zSmul zAdd spinHalfMinus
      dsimp only
      have he0 : ((m - 2 : ℕ) : ℤ) * e0 j = ((m - 3 + 1 : ℕ) : ℤ) * e0 j := by
        congr 1; omega
      by_cases h1 : j.1 = m - 1
      · rw [zBasis_eq _ _ h1, spinSimpleRoot_diag _ _ _ h1, zBasis_ne _ _ (by (try dsimp only); omega)]; omega
      · by_cases h2 : j.1 = m - 3
        · have hadj : spinAdj m (m - 1) j.1 := by unfold spinAdj; omega
          rw [zBasis_ne _ _ h1, spinSimpleRoot_adj _ _ _ h1 hadj, zBasis_eq _ _ h2]; omega
        · have hnadj : ¬ spinAdj m (m - 1) j.1 := by unfold spinAdj; omega
          rw [zBasis_ne _ _ h1, spinSimpleRoot_zero _ _ _ h1 hnadj, zBasis_ne _ _ h2]; omega
    rw [heq]; exact InZSpan.add hαm hfork_rel
  have hsum : InRootLattice (spinRootDatum m)
      (zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm)) (zSmul ((m - 1 : ℕ) : ℤ) e0)) := by
    by_cases hm3 : m = 3
    · have heq : zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm)) (zSmul ((m - 1 : ℕ) : ℤ) e0) =
          zNeg (spinSimpleRoot m ⟨0, by omega⟩) := by
        funext j
        unfold zSub zAdd zSmul zNeg spinHalfPlus spinHalfMinus e0
        by_cases h0 : j.1 = 0
        · rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ h0,
            spinSimpleRoot_diag _ _ _ h0]; omega
        · by_cases h1 : j.1 = 1
          · have hadj : spinAdj m 0 j.1 := by unfold spinAdj; omega
            rw [zBasis_eq _ _ (by (try dsimp only); omega), zBasis_ne _ _ (by (try dsimp only); omega), zBasis_ne _ _ h0,
              spinSimpleRoot_adj _ _ _ h0 hadj]; omega
          · have h2 : j.1 = 2 := by omega
            have hadj : spinAdj m 0 j.1 := by unfold spinAdj; omega
            rw [zBasis_ne _ _ (by (try dsimp only); omega), zBasis_eq _ _ (by (try dsimp only); omega), zBasis_ne _ _ h0,
              spinSimpleRoot_adj _ _ _ h0 hadj]; omega
      rw [heq]; exact InZSpan.neg (InZSpan.of ⟨⟨0, by omega⟩, rfl⟩)
    · have hprev := spin_chain_rel m hm (m - 4) (by omega)
      have heq : zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm)) (zSmul ((m - 1 : ℕ) : ℤ) e0) =
          zSub (zSub (zSmul 2 (zSub (zBasis ⟨m - 3, by omega⟩) (zSmul ((m - 3 + 1 : ℕ) : ℤ) e0)))
            (zSub (zBasis ⟨m - 4, by omega⟩) (zSmul ((m - 4 + 1 : ℕ) : ℤ) e0)))
            (spinSimpleRoot m ⟨m - 3, by omega⟩) := by
        funext j
        unfold zSub zAdd zSmul spinHalfPlus spinHalfMinus
        dsimp only
        have he0 : ((m - 1 : ℕ) : ℤ) * e0 j =
            2 * (((m - 3 + 1 : ℕ) : ℤ) * e0 j) - ((m - 4 + 1 : ℕ) : ℤ) * e0 j := by
          have h1 : ((m - 1 : ℕ) : ℤ) = 2 * ((m - 3 + 1 : ℕ) : ℤ) - ((m - 4 + 1 : ℕ) : ℤ) := by omega
          rw [h1, Int.sub_mul, Int.mul_assoc]
        by_cases h3 : j.1 = m - 3
        · rw [zBasis_ne ⟨m - 2, by omega⟩ j (by (try dsimp only); omega),
            zBasis_ne ⟨m - 1, by omega⟩ j (by (try dsimp only); omega),
            zBasis_eq ⟨m - 3, by omega⟩ j h3,
            zBasis_ne ⟨m - 4, by omega⟩ j (by (try dsimp only); omega),
            spinSimpleRoot_diag _ _ _ h3]; omega
        · by_cases h4 : j.1 = m - 4
          · have hadj : spinAdj m (m - 3) j.1 := by unfold spinAdj; omega
            rw [zBasis_ne ⟨m - 2, by omega⟩ j (by (try dsimp only); omega),
              zBasis_ne ⟨m - 1, by omega⟩ j (by (try dsimp only); omega),
              zBasis_ne ⟨m - 3, by omega⟩ j h3,
              zBasis_eq ⟨m - 4, by omega⟩ j h4,
              spinSimpleRoot_adj _ _ _ h3 hadj]; omega
          · by_cases h2 : j.1 = m - 2
            · have hadj : spinAdj m (m - 3) j.1 := by unfold spinAdj; omega
              rw [zBasis_eq ⟨m - 2, by omega⟩ j h2,
                zBasis_ne ⟨m - 1, by omega⟩ j (by (try dsimp only); omega),
                zBasis_ne ⟨m - 3, by omega⟩ j h3,
                zBasis_ne ⟨m - 4, by omega⟩ j h4,
                spinSimpleRoot_adj _ _ _ h3 hadj]; omega
            · by_cases h1 : j.1 = m - 1
              · have hadj : spinAdj m (m - 3) j.1 := by unfold spinAdj; omega
                rw [zBasis_ne ⟨m - 2, by omega⟩ j h2,
                  zBasis_eq ⟨m - 1, by omega⟩ j h1,
                  zBasis_ne ⟨m - 3, by omega⟩ j h3,
                  zBasis_ne ⟨m - 4, by omega⟩ j h4,
                  spinSimpleRoot_adj _ _ _ h3 hadj]; omega
              · have hnadj : ¬ spinAdj m (m - 3) j.1 := by unfold spinAdj; omega
                rw [zBasis_ne ⟨m - 2, by omega⟩ j h2,
                  zBasis_ne ⟨m - 1, by omega⟩ j h1,
                  zBasis_ne ⟨m - 3, by omega⟩ j h3,
                  zBasis_ne ⟨m - 4, by omega⟩ j h4,
                  spinSimpleRoot_zero _ _ _ h3 hnadj]; omega
      rw [heq]
      exact inZSpan_sub (inZSpan_sub (inZSpan_smul hfork_rel 2) hprev) hαf
  exact ⟨hp, hm_rel, hsum⟩

private theorem part4_odd (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ∀ v : ZVec m, TensorWeightClosure (spinRootDatum m) (fun u => u = spinHalfPlus m hm) v := by
  rw [part1 m m (spinRootDatum m) (fun u => u = spinHalfPlus m hm)]
  constructor
  · intro i
    refine ⟨⟨m - 2, by omega⟩, spin_dynkin_connected m hm i ⟨m - 2, by omega⟩,
      spinHalfPlus m hm, rfl, ?_⟩
    change zDot (spinHalfPlus m hm) (zBasis ⟨m - 2, by omega⟩) ≠ 0
    rw [zDot_zBasis]
    unfold spinHalfPlus zBasis
    rw [if_pos rfl]
    omega
  · let G := fun v : ZVec m => InZSpan (fun w => w = spinHalfPlus m hm ∨ InRootLattice (spinRootDatum m) w) v
    let e0 : ZVec m := zBasis ⟨0, by omega⟩
    have hQ : ∀ w, InRootLattice (spinRootDatum m) w → G w := fun w hw => InZSpan.of (Or.inr hw)
    have hSp : G (spinHalfPlus m hm) := InZSpan.of (Or.inl rfl)
    rcases spin_fork_rels m hm with ⟨hp, hm_rel, hsum⟩
    -- 2 e0 ∈ Q: (2 S^+ - (m-2) e0) + (2 S^- - (m-2) e0) - 2(S^+ + S^- - (m-1) e0) = 2 e0
    have h2e0 : G (zSmul 2 e0) := by
      have heq : zSmul 2 e0 =
          zSub (zAdd (zSub (zSmul 2 (spinHalfPlus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0))
              (zSub (zSmul 2 (spinHalfMinus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0)))
            (zSmul 2 (zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm)) (zSmul ((m - 1 : ℕ) : ℤ) e0))) := by
        funext j; unfold zSub zAdd zSmul; dsimp only
        have he0 : 2 * e0 j = 2 * (((m - 1 : ℕ) : ℤ) * e0 j) - ((m - 2 : ℕ) : ℤ) * e0 j - ((m - 2 : ℕ) : ℤ) * e0 j := by
          have h1 : (2 : ℤ) = 2 * ((m - 1 : ℕ) : ℤ) - ((m - 2 : ℕ) : ℤ) - ((m - 2 : ℕ) : ℤ) := by omega
          conv_lhs => rw [h1]
          rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc]
        omega
      rw [heq]
      exact inZSpan_sub (InZSpan.add (hQ _ hp) (hQ _ hm_rel)) (inZSpan_smul (hQ _ hsum) 2)
    -- (m - 2) e0 ∈ G: 2 S^+ - (2 S^+ - (m - 2) e0) = (m - 2) e0
    have hm2e0 : G (zSmul ((m - 2 : ℕ) : ℤ) e0) := by
      have heq : zSmul ((m - 2 : ℕ) : ℤ) e0 =
          zSub (zSmul 2 (spinHalfPlus m hm))
            (zSub (zSmul 2 (spinHalfPlus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0)) := by
        funext j; unfold zSub zSmul; omega
      rw [heq]
      exact inZSpan_sub (inZSpan_smul hSp 2) (hQ _ hp)
    -- Since m - 2 = 2 * ((m - 2) / 2) + 1 is odd, e0 = (m - 2) e0 - ((m - 2) / 2) • (2 e0) ∈ G
    have he0 : G e0 := by
      let t : ℤ := ((m - 2) / 2 : ℕ)
      have heq : e0 = zSub (zSmul ((m - 2 : ℕ) : ℤ) e0) (zSmul t (zSmul 2 e0)) := by
        funext j; unfold zSub zSmul
        have ht : ((m - 2 : ℕ) : ℤ) - t * 2 = 1 := by omega
        have hlin : ((m - 2 : ℕ) : ℤ) * e0 j - t * (2 * e0 j) = (((m - 2 : ℕ) : ℤ) - t * 2) * e0 j := by
          rw [← Int.mul_assoc, Int.sub_mul]
        rw [hlin, ht, Int.one_mul]
      rw [heq]
      exact inZSpan_sub hm2e0 (inZSpan_smul h2e0 t)
    -- Now S^- ∈ G
    have hSm : G (spinHalfMinus m hm) := by
      have heq : spinHalfMinus m hm =
          zSub (zAdd (zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm)) (zSmul ((m - 1 : ℕ) : ℤ) e0))
            (zSmul ((m - 1 : ℕ) : ℤ) e0)) (spinHalfPlus m hm) := by
        funext j; unfold zSub zAdd; dsimp only; omega
      rw [heq]
      exact inZSpan_sub (InZSpan.add (hQ _ hsum) (inZSpan_smul he0 ((m - 1 : ℕ) : ℤ))) hSp
    apply generatesLattice_of_basis
    intro k
    by_cases hk : k.1 ≤ m - 3
    · have hrel := spin_chain_rel m hm k.1 hk
      have heq : zBasis k =
          zAdd (zSub (zBasis ⟨k.1, by omega⟩) (zSmul ((k.1 + 1 : ℕ) : ℤ) e0))
            (zSmul ((k.1 + 1 : ℕ) : ℤ) e0) := by
        have hkfin : (⟨k.1, by omega⟩ : Fin m) = k := rfl
        rw [hkfin]; funext j; unfold zAdd zSub; omega
      rw [heq]
      exact InZSpan.add (hQ _ hrel) (inZSpan_smul he0 ((k.1 + 1 : ℕ) : ℤ))
    · by_cases hk2 : k.1 = m - 2
      · have hkeq : k = ⟨m - 2, by omega⟩ := Fin.ext hk2
        rw [hkeq]; exact hSp
      · have hkeq : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := k.2; omega)
        rw [hkeq]; exact hSm

private theorem part4_even_pair (m : ℕ) (hm : 3 ≤ m) (heven : m % 2 = 0) :
    ∀ v : ZVec m, TensorWeightClosure (spinRootDatum m)
      (fun u => u = spinHalfPlus m hm ∨ u = spinHalfMinus m hm) v := by
  rw [part1 m m (spinRootDatum m) (fun u => u = spinHalfPlus m hm ∨ u = spinHalfMinus m hm)]
  constructor
  · intro i
    refine ⟨⟨m - 2, by omega⟩, spin_dynkin_connected m hm i ⟨m - 2, by omega⟩,
      spinHalfPlus m hm, Or.inl rfl, ?_⟩
    change zDot (spinHalfPlus m hm) (zBasis ⟨m - 2, by omega⟩) ≠ 0
    rw [zDot_zBasis]; unfold spinHalfPlus zBasis; rw [if_pos rfl]; omega
  · let G := fun v : ZVec m =>
      InZSpan (fun w => (w = spinHalfPlus m hm ∨ w = spinHalfMinus m hm) ∨
        InRootLattice (spinRootDatum m) w) v
    let e0 : ZVec m := zBasis ⟨0, by omega⟩
    have hQ : ∀ w, InRootLattice (spinRootDatum m) w → G w := fun w hw => InZSpan.of (Or.inr hw)
    have hSp : G (spinHalfPlus m hm) := InZSpan.of (Or.inl (Or.inl rfl))
    have hSm : G (spinHalfMinus m hm) := InZSpan.of (Or.inl (Or.inr rfl))
    rcases spin_fork_rels m hm with ⟨hp, hm_rel, hsum⟩
    -- 2 e0 ∈ G as before
    have h2e0 : G (zSmul 2 e0) := by
      have heq : zSmul 2 e0 =
          zSub (zAdd (zSub (zSmul 2 (spinHalfPlus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0))
              (zSub (zSmul 2 (spinHalfMinus m hm)) (zSmul ((m - 2 : ℕ) : ℤ) e0)))
            (zSmul 2 (zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm)) (zSmul ((m - 1 : ℕ) : ℤ) e0))) := by
        funext j; unfold zSub zAdd zSmul; dsimp only
        have he0 : 2 * e0 j = 2 * (((m - 1 : ℕ) : ℤ) * e0 j) - ((m - 2 : ℕ) : ℤ) * e0 j - ((m - 2 : ℕ) : ℤ) * e0 j := by
          have h1 : (2 : ℤ) = 2 * ((m - 1 : ℕ) : ℤ) - ((m - 2 : ℕ) : ℤ) - ((m - 2 : ℕ) : ℤ) := by omega
          conv_lhs => rw [h1]
          rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc]
        omega
      rw [heq]
      exact inZSpan_sub (InZSpan.add (hQ _ hp) (hQ _ hm_rel)) (inZSpan_smul (hQ _ hsum) 2)
    -- (m - 1) e0 ∈ G from S^+ + S^- and hsum; since m is even, m - 1 is odd!
    have hm1e0 : G (zSmul ((m - 1 : ℕ) : ℤ) e0) := by
      have heq : zSmul ((m - 1 : ℕ) : ℤ) e0 =
          zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm))
            (zSub (zAdd (spinHalfPlus m hm) (spinHalfMinus m hm)) (zSmul ((m - 1 : ℕ) : ℤ) e0)) := by
        funext j; unfold zSub zAdd; omega
      rw [heq]
      exact inZSpan_sub (InZSpan.add hSp hSm) (hQ _ hsum)
    have he0 : G e0 := by
      let t : ℤ := ((m - 1) / 2 : ℕ)
      have heq : e0 = zSub (zSmul ((m - 1 : ℕ) : ℤ) e0) (zSmul t (zSmul 2 e0)) := by
        funext j; unfold zSub zSmul
        have ht : ((m - 1 : ℕ) : ℤ) - t * 2 = 1 := by omega
        have hlin : ((m - 1 : ℕ) : ℤ) * e0 j - t * (2 * e0 j) = (((m - 1 : ℕ) : ℤ) - t * 2) * e0 j := by
          rw [← Int.mul_assoc, Int.sub_mul]
        rw [hlin, ht, Int.one_mul]
      rw [heq]
      exact inZSpan_sub hm1e0 (inZSpan_smul h2e0 t)
    apply generatesLattice_of_basis
    intro k
    by_cases hk : k.1 ≤ m - 3
    · have hrel := spin_chain_rel m hm k.1 hk
      have heq : zBasis k =
          zAdd (zSub (zBasis ⟨k.1, by omega⟩) (zSmul ((k.1 + 1 : ℕ) : ℤ) e0))
            (zSmul ((k.1 + 1 : ℕ) : ℤ) e0) := by
        have hkfin : (⟨k.1, by omega⟩ : Fin m) = k := rfl
        rw [hkfin]; funext j; unfold zAdd zSub; omega
      rw [heq]
      exact InZSpan.add (hQ _ hrel) (inZSpan_smul he0 ((k.1 + 1 : ℕ) : ℤ))
    · by_cases hk2 : k.1 = m - 2
      · have hkeq : k = ⟨m - 2, by omega⟩ := Fin.ext hk2
        rw [hkeq]; exact hSp
      · have hkeq : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := k.2; omega)
        rw [hkeq]; exact hSm

private theorem part4_even_no_single (m : ℕ) (hm : 3 ≤ m) (heven : m % 2 = 0) (w : ZVec m) :
    ¬ ∀ v : ZVec m, TensorWeightClosure (spinRootDatum m) (fun u => u = w) v := by
  rw [part1 m m (spinRootDatum m) (fun u => u = w)]
  rintro ⟨_, hgen⟩
  -- Define the two Z/2Z-homomorphisms ψ1, ψ2 : Z^m → Z vanishing mod 2 on Q(D_m)
  let c1 : Fin m → ℤ := fun j =>
    if j.1 ≤ m - 3 then ((j.1 + 1 : ℕ) : ℤ)
    else if j.1 = m - 2 then ((m / 2 : ℕ) : ℤ)
    else ((m / 2 - 1 : ℕ) : ℤ)
  let ψ1 : ZVec m → ℤ := fun v => intSum m (fun j => c1 j * v j)
  let ψ2 : ZVec m → ℤ := fun v => v ⟨m - 2, by omega⟩ + v ⟨m - 1, by omega⟩
  have hψ1_zero : ψ1 (zZero m) = 0 := intSum_zero _ fun j => by unfold zZero; omega
  have hψ1_add : ∀ u v, ψ1 (zAdd u v) = ψ1 u + ψ1 v := by
    intro u v; dsimp only [ψ1]; rw [← intSum_add]; apply intSum_congr; intro j; exact Int.mul_add _ _ _
  have hψ1_neg : ∀ u, ψ1 (zNeg u) = -ψ1 u := by
    intro u; dsimp only [ψ1]; rw [← intSum_neg]; apply intSum_congr; intro j; exact Int.mul_neg _ _
  have hψ1_basis : ∀ k : Fin m, ψ1 (zBasis k) = c1 k := by
    intro k; dsimp only [ψ1]; rw [intSum_single k]
    · unfold zBasis; rw [if_pos rfl]; omega
    · intro j hj; unfold zBasis; rw [if_neg hj]; omega
  -- Evaluate ψ1 and ψ2 mod 2 on every simple root α_i
  have hroot_mod2 : ∀ i : Fin m, ψ1 (spinSimpleRoot m i) % 2 = 0 ∧ ψ2 (spinSimpleRoot m i) % 2 = 0 := by
    intro i
    have hψ2 : ψ2 (spinSimpleRoot m i) % 2 = 0 := by
      dsimp only [ψ2]
      by_cases h1 : i.1 = m - 2
      · have hnadj : ¬ spinAdj m i.1 (m - 1) := by unfold spinAdj; omega
        rw [spinSimpleRoot_diag _ _ _ (by dsimp only; omega), spinSimpleRoot_zero _ _ _ (by dsimp only; omega) hnadj]; omega
      · by_cases h2 : i.1 = m - 1
        · have hnadj : ¬ spinAdj m i.1 (m - 2) := by unfold spinAdj; omega
          rw [spinSimpleRoot_zero _ _ _ (by dsimp only; omega) hnadj, spinSimpleRoot_diag _ _ _ (by dsimp only; omega)]; omega
        · by_cases h3 : i.1 = m - 3
          · have hadj1 : spinAdj m i.1 (m - 2) := by unfold spinAdj; omega
            have hadj2 : spinAdj m i.1 (m - 1) := by unfold spinAdj; omega
            rw [spinSimpleRoot_adj _ _ _ (by dsimp only; omega) hadj1, spinSimpleRoot_adj _ _ _ (by dsimp only; omega) hadj2]; omega
          · have hnadj1 : ¬ spinAdj m i.1 (m - 2) := by unfold spinAdj; omega
            have hnadj2 : ¬ spinAdj m i.1 (m - 1) := by unfold spinAdj; omega
            rw [spinSimpleRoot_zero _ _ _ (by dsimp only; omega) hnadj1, spinSimpleRoot_zero _ _ _ (by dsimp only; omega) hnadj2]; omega
    have hψ1 : ψ1 (spinSimpleRoot m i) % 2 = 0 := by
      by_cases hi2 : i.1 = m - 2
      · have heq : spinSimpleRoot m i =
            zSub (zSmul 2 (zBasis ⟨m - 2, by omega⟩)) (zBasis ⟨m - 3, by omega⟩) := by
          funext j; unfold zSub zSmul
          by_cases hj2 : j.1 = m - 2
          · rw [spinSimpleRoot_diag _ _ _ (by omega), zBasis_eq _ _ hj2, zBasis_ne _ _ (by dsimp only; omega)]; omega
          · by_cases hj3 : j.1 = m - 3
            · have hadj : spinAdj m i.1 j.1 := by unfold spinAdj; omega
              rw [spinSimpleRoot_adj _ _ _ (by omega) hadj, zBasis_ne _ _ hj2, zBasis_eq _ _ hj3]; omega
            · have hnadj : ¬ spinAdj m i.1 j.1 := by unfold spinAdj; omega
              rw [spinSimpleRoot_zero _ _ _ (by omega) hnadj, zBasis_ne _ _ hj2, zBasis_ne _ _ hj3]; omega
        rw [heq, zSub_eq_add_neg, hψ1_add, hψ1_neg,
          show zSmul 2 (zBasis ⟨m - 2, by omega⟩) = zAdd (zBasis ⟨m - 2, by omega⟩) (zBasis ⟨m - 2, by omega⟩) by
            funext j; unfold zSmul zAdd; omega,
          hψ1_add, hψ1_basis, hψ1_basis]
        dsimp only [c1]
        rw [if_neg (by omega), if_pos rfl, if_pos (Nat.le_refl _)]
        omega
      · by_cases hi1 : i.1 = m - 1
        · have heq : spinSimpleRoot m i =
              zSub (zSmul 2 (zBasis ⟨m - 1, by omega⟩)) (zBasis ⟨m - 3, by omega⟩) := by
            funext j; unfold zSub zSmul
            by_cases hj1 : j.1 = m - 1
            · rw [spinSimpleRoot_diag _ _ _ (by omega), zBasis_eq _ _ hj1, zBasis_ne _ _ (by dsimp only; omega)]; omega
            · by_cases hj3 : j.1 = m - 3
              · have hadj : spinAdj m i.1 j.1 := by unfold spinAdj; omega
                rw [spinSimpleRoot_adj _ _ _ (by omega) hadj, zBasis_ne _ _ hj1, zBasis_eq _ _ hj3]; omega
              · have hnadj : ¬ spinAdj m i.1 j.1 := by unfold spinAdj; omega
                rw [spinSimpleRoot_zero _ _ _ (by omega) hnadj, zBasis_ne _ _ hj1, zBasis_ne _ _ hj3]; omega
          rw [heq, zSub_eq_add_neg, hψ1_add, hψ1_neg,
            show zSmul 2 (zBasis ⟨m - 1, by omega⟩) = zAdd (zBasis ⟨m - 1, by omega⟩) (zBasis ⟨m - 1, by omega⟩) by
              funext j; unfold zSmul zAdd; omega,
            hψ1_add, hψ1_basis, hψ1_basis]
          dsimp only [c1]
          rw [if_neg (by omega), if_neg (by omega), if_pos (Nat.le_refl _)]
          omega
        · by_cases hi3 : i.1 = m - 3
          · have heq : spinSimpleRoot m i =
                zSub (zSub (zSub (zSmul 2 (zBasis ⟨m - 3, by omega⟩))
                  (if h : 0 < m - 3 then zBasis ⟨m - 4, by omega⟩ else zZero m))
                  (zBasis ⟨m - 2, by omega⟩)) (zBasis ⟨m - 1, by omega⟩) := by
              funext j; unfold zSub zSmul
              have h4val : (if h : 0 < m - 3 then zBasis ⟨m - 4, by omega⟩ else zZero m) j =
                  if 0 < m - 3 ∧ j.1 = m - 4 then 1 else 0 := by
                by_cases h0 : 0 < m - 3
                · rw [dif_pos h0]
                  by_cases hj4 : j.1 = m - 4
                  · rw [if_pos ⟨h0, hj4⟩, zBasis_eq _ _ hj4]
                  · rw [if_neg (fun h => hj4 h.2), zBasis_ne _ _ hj4]
                · rw [dif_neg h0, if_neg (fun h => h0 h.1)]; rfl
              rw [h4val]
              by_cases hj3 : j.1 = m - 3
              · rw [spinSimpleRoot_diag _ _ _ (by omega), zBasis_eq _ _ hj3,
                  if_neg (by omega), zBasis_ne _ _ (by dsimp only; omega), zBasis_ne _ _ (by dsimp only; omega)]; omega
              · by_cases hj2 : j.1 = m - 2
                · have hadj : spinAdj m i.1 j.1 := by unfold spinAdj; omega
                  rw [spinSimpleRoot_adj _ _ _ (by omega) hadj, zBasis_ne _ _ hj3,
                    if_neg (by omega), zBasis_eq _ _ hj2, zBasis_ne _ _ (by dsimp only; omega)]; omega
                · by_cases hj1 : j.1 = m - 1
                  · have hadj : spinAdj m i.1 j.1 := by unfold spinAdj; omega
                    rw [spinSimpleRoot_adj _ _ _ (by omega) hadj, zBasis_ne _ _ hj3,
                      if_neg (by omega), zBasis_ne _ _ hj2, zBasis_eq _ _ hj1]; omega
                  · by_cases hj4 : 0 < m - 3 ∧ j.1 = m - 4
                    · have hadj : spinAdj m i.1 j.1 := by unfold spinAdj; omega
                      rw [spinSimpleRoot_adj _ _ _ (by omega) hadj, zBasis_ne _ _ hj3,
                        if_pos hj4, zBasis_ne _ _ hj2, zBasis_ne _ _ hj1]; omega
                    · have hnadj : ¬ spinAdj m i.1 j.1 := by unfold spinAdj; omega
                      rw [spinSimpleRoot_zero _ _ _ (by omega) hnadj, zBasis_ne _ _ hj3,
                        if_neg hj4, zBasis_ne _ _ hj2, zBasis_ne _ _ hj1]; omega
            rw [heq, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg,
              hψ1_add, hψ1_add, hψ1_add, hψ1_neg, hψ1_neg, hψ1_neg,
              show zSmul 2 (zBasis ⟨m - 3, by omega⟩) = zAdd (zBasis ⟨m - 3, by omega⟩) (zBasis ⟨m - 3, by omega⟩) by
                funext j; unfold zSmul zAdd; omega,
              hψ1_add, hψ1_basis, hψ1_basis, hψ1_basis]
            by_cases hm4 : 0 < m - 3
            · rw [dif_pos hm4, hψ1_basis]
              dsimp only [c1]
              rw [if_pos (Nat.le_refl _), if_pos (by omega), if_neg (by omega), if_pos rfl,
                if_neg (by omega), if_neg (by omega)]
              omega
            · rw [dif_neg hm4, hψ1_zero]
              dsimp only [c1]
              rw [if_pos (Nat.le_refl _), if_neg (by omega), if_pos rfl,
                if_neg (by omega), if_neg (by omega)]
              omega
          · have heq : spinSimpleRoot m i =
                zSub (zSub (zSmul 2 (zBasis i))
                  (if h : 0 < i.1 then zBasis ⟨i.1 - 1, by omega⟩ else zZero m))
                  (zBasis ⟨i.1 + 1, by omega⟩) := by
              funext j; unfold zSub zSmul
              have hpval : (if h : 0 < i.1 then zBasis ⟨i.1 - 1, by omega⟩ else zZero m) j =
                  if 0 < i.1 ∧ j.1 = i.1 - 1 then 1 else 0 := by
                by_cases h0 : 0 < i.1
                · rw [dif_pos h0]
                  by_cases hjp : j.1 = i.1 - 1
                  · rw [if_pos ⟨h0, hjp⟩, zBasis_eq _ _ hjp]
                  · rw [if_neg (fun h => hjp h.2), zBasis_ne _ _ hjp]
                · rw [dif_neg h0, if_neg (fun h => h0 h.1)]; rfl
              rw [hpval]
              by_cases hji : j.1 = i.1
              · rw [spinSimpleRoot_diag _ _ _ hji, zBasis_eq _ _ hji,
                  if_neg (by omega), zBasis_ne _ _ (by dsimp only; omega)]; omega
              · by_cases hsucc : j.1 = i.1 + 1
                · have hadj : spinAdj m i.1 j.1 := by unfold spinAdj; omega
                  rw [spinSimpleRoot_adj _ _ _ hji hadj, zBasis_ne _ _ hji,
                    if_neg (by omega), zBasis_eq _ _ hsucc]; omega
                · by_cases hpred : 0 < i.1 ∧ j.1 = i.1 - 1
                  · have hadj : spinAdj m i.1 j.1 := by unfold spinAdj; omega
                    rw [spinSimpleRoot_adj _ _ _ hji hadj, zBasis_ne _ _ hji,
                      if_pos hpred, zBasis_ne _ _ hsucc]; omega
                  · have hnadj : ¬ spinAdj m i.1 j.1 := by unfold spinAdj; omega
                    rw [spinSimpleRoot_zero _ _ _ hji hnadj, zBasis_ne _ _ hji,
                      if_neg hpred, zBasis_ne _ _ hsucc]; omega
            rw [heq, zSub_eq_add_neg, zSub_eq_add_neg, hψ1_add, hψ1_add, hψ1_neg, hψ1_neg,
              show zSmul 2 (zBasis i) = zAdd (zBasis i) (zBasis i) by funext j; unfold zSmul zAdd; omega,
              hψ1_add, hψ1_basis, hψ1_basis]
            by_cases hi0 : 0 < i.1
            · rw [dif_pos hi0, hψ1_basis]
              dsimp only [c1]
              rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
              omega
            · rw [dif_neg hi0, hψ1_zero]
              dsimp only [c1]
              rw [if_pos (by omega), if_pos (by omega)]
              omega
    exact ⟨hψ1, hψ2⟩
  -- Hence every u in Q has ψ1 u % 2 = 0 and ψ2 u % 2 = 0
  have hQ_mod2 : ∀ u : ZVec m, InRootLattice (spinRootDatum m) u →
      ψ1 u % 2 = 0 ∧ ψ2 u % 2 = 0 := by
    intro u hu
    induction hu with
    | zero =>
      refine ⟨by rw [hψ1_zero]; rfl, ?_⟩
      dsimp only [ψ2]; unfold zZero; omega
    | of h => rcases h with ⟨i, rfl⟩; exact hroot_mod2 i
    | add _ _ ih1 ih2 =>
      refine ⟨?_, ?_⟩
      · rw [hψ1_add]; omega
      · dsimp only [ψ2] at ih1 ih2 ⊢; unfold zAdd; omega
    | neg _ ih =>
      refine ⟨?_, ?_⟩
      · rw [hψ1_neg]; omega
      · dsimp only [ψ2] at ih ⊢; unfold zNeg; omega
  -- Hence every u in InZSpan ({w} ∪ Q) satisfies (ψ1 u % 2 = 0 ∧ ψ2 u % 2 = 0) ∨ (ψ1 u % 2 = ψ1 w % 2 ∧ ψ2 u % 2 = ψ2 w % 2)
  have hspan_mod2 : ∀ u : ZVec m,
      InZSpan (fun v => v = w ∨ InRootLattice (spinRootDatum m) v) u →
      (ψ1 u % 2 = 0 ∧ ψ2 u % 2 = 0) ∨ (ψ1 u % 2 = ψ1 w % 2 ∧ ψ2 u % 2 = ψ2 w % 2) := by
    intro u hu
    induction hu with
    | zero =>
      left; refine ⟨by rw [hψ1_zero]; rfl, ?_⟩; dsimp only [ψ2]; unfold zZero; omega
    | of h =>
      rcases h with rfl | hQ
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (hQ_mod2 _ hQ)
    | add _ _ ih1 ih2 =>
      rw [hψ1_add]
      have hψ2_add : ∀ a b, ψ2 (zAdd a b) = ψ2 a + ψ2 b := fun a b => by dsimp only [ψ2]; unfold zAdd; omega
      rw [hψ2_add]
      rcases ih1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases ih2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · left; omega
      · right; omega
      · right; omega
      · left; omega
    | neg _ ih =>
      rw [hψ1_neg]
      have hψ2_neg : ∀ a, ψ2 (zNeg a) = -ψ2 a := fun a => by dsimp only [ψ2]; unfold zNeg; omega
      rw [hψ2_neg]
      rcases ih with ⟨a, b⟩ | ⟨a, b⟩
      · left; omega
      · right; omega
  -- Apply hspan_mod2 to S^+ and S^-: both have ψ2 % 2 = 1, yet ψ1(S^+) % 2 ≠ ψ1(S^-) % 2!
  have hSp := hspan_mod2 (spinHalfPlus m hm) (hgen (spinHalfPlus m hm))
  have hSm := hspan_mod2 (spinHalfMinus m hm) (hgen (spinHalfMinus m hm))
  have hSp_val : ψ1 (spinHalfPlus m hm) = ((m / 2 : ℕ) : ℤ) ∧ ψ2 (spinHalfPlus m hm) = 1 := by
    refine ⟨?_, ?_⟩
    · unfold spinHalfPlus; rw [hψ1_basis]; dsimp only [c1]; rw [if_neg (by omega), if_pos rfl]
    · dsimp only [ψ2]; unfold spinHalfPlus zBasis
      rw [if_pos rfl, if_neg (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]; omega
  have hSm_val : ψ1 (spinHalfMinus m hm) = ((m / 2 - 1 : ℕ) : ℤ) ∧ ψ2 (spinHalfMinus m hm) = 1 := by
    refine ⟨?_, ?_⟩
    · unfold spinHalfMinus; rw [hψ1_basis]; dsimp only [c1]
      rw [if_neg (by omega), if_neg (by omega)]
    · dsimp only [ψ2]; unfold spinHalfMinus zBasis
      rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp only at this; omega), if_pos rfl]; omega
  rw [hSp_val.1, hSp_val.2] at hSp
  rw [hSm_val.1, hSm_val.2] at hSm
  rcases hSp with ⟨_, h0⟩ | ⟨hp1, _⟩
  · omega
  · rcases hSm with ⟨_, h0⟩ | ⟨hm1, _⟩
    · omega
    · omega

/-! ## Section 7: Final Assembly (`OMA.solution`) -/

private theorem main_proof : type_of% @OMA.S_mo_130570.main := by
  refine ⟨part1, part2a, ⟨part2b_cg, part2b_gen⟩, ?_, ?_⟩
  · intro n hn
    exact ⟨slRootLattice_iff n hn, part3_family n hn, part3_single n hn,
      part3_std n hn, part3_adj n hn⟩
  · intro m hm
    exact ⟨part4_odd m hm, fun heven => ⟨part4_even_no_single m hm heven, part4_even_pair m hm heven⟩⟩

end OMA.P_mo_130570

theorem OMA.solution : type_of% @OMA.S_mo_130570.main :=
  OMA.P_mo_130570.main_proof
