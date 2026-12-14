import OMAStatements.S_mo_315164

namespace OMA.S_mo_315164.Proof

open OMA.S_mo_315164

/-! ### Section 1: Ring, module, sign, and finite-sum algebraic primitives -/

private lemma mod_add_zero {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma ring_add_zero (R : CommRingData) (x : R.Carrier) :
    R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma ring_mul_one (R : CommRingData) (x : R.Carrier) :
    R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private lemma ring_mul_zero (R : CommRingData) (x : R.Carrier) :
    R.mul x R.zero = R.zero := by
  have h := R.mul_add x R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul x R.zero))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, ring_add_zero] at h2
  exact h2.symm

private lemma mod_neg_add {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private lemma mod_add_left_cancel {R : CommRingData} (M : RMod R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  calc
    y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [mod_neg_add]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) (M.add x z) := by rw [h]
    _ = M.add (M.add (M.neg x) x) z := (M.add_assoc _ _ _).symm
    _ = M.add M.zero z := by rw [mod_neg_add]
    _ = z := M.zero_add z

private lemma mod_neg_eq_of_add_eq_zero {R : CommRingData} (M : RMod R) {x y : M.Carrier}
    (h : M.add x y = M.zero) : y = M.neg x :=
  mod_add_left_cancel M (h.trans (M.add_neg x).symm)

private lemma mod_neg_zero {R : CommRingData} (M : RMod R) :
    M.neg M.zero = M.zero :=
  (mod_neg_eq_of_add_eq_zero M (M.zero_add M.zero)).symm

private lemma mod_neg_neg {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (mod_neg_eq_of_add_eq_zero M (mod_neg_add M x)).symm

private lemma mod_add_four {R : CommRingData} (M : RMod R) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private lemma mod_neg_add_dist {R : CommRingData} (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_eq_of_add_eq_zero M
  rw [mod_add_four, M.add_neg, M.add_neg, M.zero_add]

private lemma mod_zero_smul {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

private lemma mod_smul_zero {R : CommRingData} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private lemma mod_smul_neg {R : CommRingData} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, M.add_neg, mod_smul_zero]

private lemma signSmul_false {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    signSmul M false x = x := rfl

private lemma signSmul_true {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    signSmul M true x = M.neg x := rfl

private lemma signSmul_zero {R : CommRingData} (M : RMod R) (b : Bool) :
    signSmul M b M.zero = M.zero := by
  cases b
  · rfl
  · exact mod_neg_zero M

private lemma signSmul_add {R : CommRingData} (M : RMod R) (b : Bool) (x y : M.Carrier) :
    signSmul M b (M.add x y) = M.add (signSmul M b x) (signSmul M b y) := by
  cases b
  · rfl
  · exact mod_neg_add_dist M x y

private lemma signSmul_neg {R : CommRingData} (M : RMod R) (b : Bool) (x : M.Carrier) :
    signSmul M b (M.neg x) = M.neg (signSmul M b x) := by
  cases b <;> rfl

private lemma signSmul_smul {R : CommRingData} (M : RMod R) (b : Bool) (r : R.Carrier) (x : M.Carrier) :
    signSmul M b (M.smul r x) = M.smul r (signSmul M b x) := by
  cases b
  · rfl
  · exact (mod_smul_neg M r x).symm

private lemma signSmul_xor {R : CommRingData} (M : RMod R) (b₁ b₂ : Bool) (x : M.Carrier) :
    signSmul M b₁ (signSmul M b₂ x) = signSmul M (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂
  · rfl
  · rfl
  · rfl
  · exact mod_neg_neg M x

private lemma signSmul_cancel {R : CommRingData} (M : RMod R) (b : Bool) (x : M.Carrier) :
    M.add (signSmul M b x) (signSmul M (xor true b) x) = M.zero := by
  cases b
  · exact M.add_neg x
  · exact mod_neg_add M x

private lemma bracket_zero_left {R : CommRingData} (L : PosGradedLieSuperAlg R) (y : L.mod.Carrier) :
    L.bracket L.mod.zero y = L.mod.zero := by
  apply mod_add_left_cancel L.mod (x := L.bracket L.mod.zero y)
  rw [← L.bracket_add_left, L.mod.zero_add, mod_add_zero]

private lemma bracket_zero_right {R : CommRingData} (L : PosGradedLieSuperAlg R) (x : L.mod.Carrier) :
    L.bracket x L.mod.zero = L.mod.zero := by
  apply mod_add_left_cancel L.mod (x := L.bracket x L.mod.zero)
  rw [← L.bracket_add_right, L.mod.zero_add, mod_add_zero]

private lemma bracket_neg_left {R : CommRingData} (L : PosGradedLieSuperAlg R) (x y : L.mod.Carrier) :
    L.bracket (L.mod.neg x) y = L.mod.neg (L.bracket x y) := by
  apply mod_neg_eq_of_add_eq_zero L.mod
  rw [← L.bracket_add_left, L.mod.add_neg, bracket_zero_left]

private lemma bracket_neg_right {R : CommRingData} (L : PosGradedLieSuperAlg R) (x y : L.mod.Carrier) :
    L.bracket x (L.mod.neg y) = L.mod.neg (L.bracket x y) := by
  apply mod_neg_eq_of_add_eq_zero L.mod
  rw [← L.bracket_add_right, L.mod.add_neg, bracket_zero_right]

private lemma bracket_signSmul_left {R : CommRingData} (L : PosGradedLieSuperAlg R)
    (b : Bool) (x y : L.mod.Carrier) :
    L.bracket (signSmul L.mod b x) y = signSmul L.mod b (L.bracket x y) := by
  cases b
  · rfl
  · exact bracket_neg_left L x y

private lemma bracket_signSmul_right {R : CommRingData} (L : PosGradedLieSuperAlg R)
    (b : Bool) (x y : L.mod.Carrier) :
    L.bracket x (signSmul L.mod b y) = signSmul L.mod b (L.bracket x y) := by
  cases b
  · rfl
  · exact bracket_neg_right L x y

/-! ### Finite sums in `RMod`, `Nat`, and `Bool` -/

private lemma modFinSum_zero {R : CommRingData} (M : RMod R) :
    ∀ (n : Nat), modFinSum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | n + 1 => by
      change M.add M.zero (modFinSum M (fun _ : Fin n => M.zero)) = M.zero
      rw [M.zero_add, modFinSum_zero M n]

private lemma modFinSum_congr {R : CommRingData} (M : RMod R) {n : Nat}
    {f g : Fin n → M.Carrier} (h : ∀ i, f i = g i) :
    modFinSum M f = modFinSum M g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change M.add (f ⟨0, Nat.zero_lt_succ n⟩) (modFinSum M (fun i => f i.succ)) =
        M.add (g ⟨0, Nat.zero_lt_succ n⟩) (modFinSum M (fun i => g i.succ))
      rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

private lemma modFinSum_add {R : CommRingData} (M : RMod R) {n : Nat}
    (f g : Fin n → M.Carrier) :
    modFinSum M (fun i => M.add (f i) (g i)) = M.add (modFinSum M f) (modFinSum M g) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ n ih =>
      change M.add (M.add (f ⟨0, _⟩) (g ⟨0, _⟩)) (modFinSum M (fun i => M.add (f i.succ) (g i.succ))) =
        M.add (M.add (f ⟨0, _⟩) (modFinSum M (fun i => f i.succ)))
          (M.add (g ⟨0, _⟩) (modFinSum M (fun i => g i.succ)))
      rw [ih, mod_add_four]

private lemma modFinSum_neg {R : CommRingData} (M : RMod R) {n : Nat}
    (f : Fin n → M.Carrier) :
    modFinSum M (fun i => M.neg (f i)) = M.neg (modFinSum M f) := by
  induction n with
  | zero => exact (mod_neg_zero M).symm
  | succ n ih =>
      change M.add (M.neg (f ⟨0, _⟩)) (modFinSum M (fun i => M.neg (f i.succ))) =
        M.neg (M.add (f ⟨0, _⟩) (modFinSum M (fun i => f i.succ)))
      rw [ih, mod_neg_add_dist]

private lemma modFinSum_smul {R : CommRingData} (M : RMod R) {n : Nat}
    (r : R.Carrier) (f : Fin n → M.Carrier) :
    modFinSum M (fun i => M.smul r (f i)) = M.smul r (modFinSum M f) := by
  induction n with
  | zero => exact (mod_smul_zero M r).symm
  | succ n ih =>
      change M.add (M.smul r (f ⟨0, _⟩)) (modFinSum M (fun i => M.smul r (f i.succ))) =
        M.smul r (M.add (f ⟨0, _⟩) (modFinSum M (fun i => f i.succ)))
      rw [ih, M.smul_add]

private lemma modFinSum_signSmul {R : CommRingData} (M : RMod R) {n : Nat}
    (b : Bool) (f : Fin n → M.Carrier) :
    modFinSum M (fun i => signSmul M b (f i)) = signSmul M b (modFinSum M f) := by
  cases b
  · rfl
  · exact modFinSum_neg M f

private lemma modFinSum_bracket_right {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (x : L.mod.Carrier) (f : Fin n → L.mod.Carrier) :
    L.bracket x (modFinSum L.mod f) = modFinSum L.mod (fun i => L.bracket x (f i)) := by
  induction n with
  | zero => exact bracket_zero_right L x
  | succ n ih =>
      change L.bracket x (L.mod.add (f ⟨0, _⟩) (modFinSum L.mod (fun i => f i.succ))) =
        L.mod.add (L.bracket x (f ⟨0, _⟩)) (modFinSum L.mod (fun i => L.bracket x (f i.succ)))
      rw [L.bracket_add_right, ih]

private lemma modFinSum_swap {R : CommRingData} (M : RMod R) {m n : Nat}
    (f : Fin m → Fin n → M.Carrier) :
    modFinSum M (fun i => modFinSum M (fun j => f i j)) =
      modFinSum M (fun j => modFinSum M (fun i => f i j)) := by
  induction m with
  | zero => exact (modFinSum_zero M n).symm
  | succ m ih =>
      change M.add (modFinSum M (fun j => f ⟨0, _⟩ j))
        (modFinSum M (fun i => modFinSum M (fun j => f i.succ j))) =
        modFinSum M (fun j => M.add (f ⟨0, _⟩ j) (modFinSum M (fun i => f i.succ j)))
      rw [ih, modFinSum_add]

private lemma modFinSum_single {R : CommRingData} (M : RMod R) {n : Nat}
    (i₀ : Fin n) (v : M.Carrier) :
    modFinSum M (fun i : Fin n => if i = i₀ then v else M.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
      cases i₀ using Fin.cases with
      | zero =>
        change M.add (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then v else M.zero)
          (modFinSum M (fun i : Fin n => if i.succ = ⟨0, Nat.zero_lt_succ n⟩ then v else M.zero)) = v
        have hrest : modFinSum M (fun i : Fin n => if i.succ = ⟨0, Nat.zero_lt_succ n⟩ then v else M.zero) = M.zero :=
          (modFinSum_congr M (fun i => by
            have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
            exact if_neg hne)).trans (modFinSum_zero M n)
        simp only [ite_true]
        rw [hrest, mod_add_zero]
      | succ j =>
        change M.add (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = j.succ then v else M.zero)
          (modFinSum M (fun i : Fin n => if i.succ = j.succ then v else M.zero)) = v
        have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j.succ :=
          fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h).symm
        simp only [h0, ite_false]
        rw [M.zero_add]
        exact (modFinSum_congr M (fun i => by
          have hiff : (i.succ = j.succ) ↔ (i = j) :=
            ⟨fun h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)), fun h => congrArg Fin.succ h⟩
          by_cases hij : i = j
          · rw [if_pos (hiff.mpr hij), if_pos hij]
          · rw [if_neg (fun h => hij (hiff.mp h)), if_neg hij])).trans (ih j)

private lemma modFinSum_deg {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (k : Int) (f : Fin n → L.mod.Carrier) (hf : ∀ i, L.IsDeg k (f i)) :
    L.IsDeg k (modFinSum L.mod f) := by
  induction n with
  | zero => exact L.deg_zero k
  | succ n ih => exact L.deg_add k _ _ (hf ⟨0, _⟩) (ih (fun i => f i.succ) (fun i => hf i.succ))

private lemma finSkip_val_lt {n : Nat} (i : Fin (n + 1)) (k : Fin n) (h : k.val < i.val) :
    (finSkip i k).val = k.val := by
  simp [finSkip, h]

private lemma finSkip_val_ge {n : Nat} (i : Fin (n + 1)) (k : Fin n) (h : ¬ (k.val < i.val)) :
    (finSkip i k).val = k.val + 1 := by
  simp [finSkip, h]

private lemma nat_succ_mod2 (m : Nat) :
    ((m + 1) % 2 == 1) = xor true (m % 2 == 1) := by
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (m + 1) % 2 = 1 := by omega
    rw [h0, h']; rfl
  · have h' : (m + 1) % 2 = 0 := by omega
    rw [h1, h']; rfl

private lemma modFinSum_split_at {R : CommRingData} (M : RMod R) {n : Nat}
    (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    modFinSum M f = M.add (f i) (modFinSum M (finRemove i f)) := by
  induction n with
  | zero =>
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; rfl
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        change M.add (f ⟨0, _⟩) (modFinSum M (fun k => f k.succ)) =
          M.add (f ⟨0, _⟩) (modFinSum M (finRemove ⟨0, _⟩ f))
        exact congrArg (M.add (f ⟨0, _⟩))
          (modFinSum_congr M (fun k => congrArg f (Fin.ext (finSkip_val_ge ⟨0, _⟩ k (Nat.not_lt_zero _)).symm)))
      | succ j =>
        change M.add (f ⟨0, _⟩) (modFinSum M (fun k => f k.succ)) =
          M.add (f j.succ) (modFinSum M (finRemove j.succ f))
        rw [ih j (fun k => f k.succ)]
        have hrem : modFinSum M (finRemove j.succ f) =
            M.add (f ⟨0, Nat.zero_lt_succ _⟩) (modFinSum M (finRemove j (fun k => f k.succ))) := by
          change M.add (f (finSkip j.succ ⟨0, _⟩)) (modFinSum M (fun k => f (finSkip j.succ k.succ))) =
            M.add (f ⟨0, _⟩) (modFinSum M (fun k => f (finSkip j k).succ))
          have h0 : finSkip j.succ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ (n + 1)⟩ :=
            Fin.ext (finSkip_val_lt j.succ ⟨0, Nat.zero_lt_succ n⟩ (Nat.zero_lt_succ j.val))
          rw [h0]
          congr 1
          apply modFinSum_congr M
          intro k
          congr 1; apply Fin.ext
          simp only [finSkip, Fin.succ]
          by_cases hkj : k.val < j.val
          · have h1 : k.val + 1 < j.val + 1 := Nat.succ_lt_succ hkj
            simp [hkj, h1]
          · have h1 : ¬ (k.val + 1 < j.val + 1) := fun h => hkj (Nat.lt_of_succ_lt_succ h)
            simp [hkj, h1]
        rw [hrem, ← M.add_assoc, M.add_comm (f ⟨0, Nat.zero_lt_succ _⟩) (f j.succ), M.add_assoc]

private lemma modFinSum_swapAdj {R : CommRingData} (M : RMod R) {n : Nat}
    (f : Fin n → M.Carrier) (a : Nat) (ha : a + 1 < n) :
    modFinSum M (finSwapAdj f a ha) = modFinSum M f := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
      cases a with
      | zero =>
        cases n with
        | zero => omega
        | succ m =>
          change M.add (finSwapAdj f 0 ha ⟨0, _⟩)
            (M.add (finSwapAdj f 0 ha ⟨1, _⟩) (modFinSum M (fun k => finSwapAdj f 0 ha k.succ.succ))) =
            M.add (f ⟨0, _⟩) (M.add (f ⟨1, _⟩) (modFinSum M (fun k => f k.succ.succ)))
          have h0 : finSwapAdj f 0 ha ⟨0, Nat.zero_lt_succ (m + 1)⟩ = f ⟨1, ha⟩ := by
            simp [finSwapAdj]
          have h1 : finSwapAdj f 0 ha ⟨1, ha⟩ = f ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
            simp [finSwapAdj]
          have hrest : modFinSum M (fun k : Fin m => finSwapAdj f 0 ha k.succ.succ) =
              modFinSum M (fun k : Fin m => f k.succ.succ) := by
            apply modFinSum_congr M; intro k
            simp only [finSwapAdj, Fin.succ]
            split
            · omega
            · split
              · omega
              · rfl
          rw [h0, h1, hrest, ← M.add_assoc, M.add_comm (f ⟨1, ha⟩) (f ⟨0, _⟩), M.add_assoc]
      | succ a' =>
        have ha' : a' + 1 < n := Nat.lt_of_succ_lt_succ ha
        change M.add (finSwapAdj f (a' + 1) ha ⟨0, _⟩)
          (modFinSum M (fun k => finSwapAdj f (a' + 1) ha k.succ)) =
          M.add (f ⟨0, _⟩) (modFinSum M (fun k => f k.succ))
        have h0 : finSwapAdj f (a' + 1) ha ⟨0, Nat.zero_lt_succ n⟩ = f ⟨0, Nat.zero_lt_succ n⟩ := by
          unfold finSwapAdj; rw [if_neg (Nat.zero_ne_add_one a'), if_neg (Nat.zero_ne_add_one (a' + 1))]
        have hrest : (fun k : Fin n => finSwapAdj f (a' + 1) ha k.succ) =
            finSwapAdj (fun k : Fin n => f k.succ) a' ha' := by
          funext k; unfold finSwapAdj; simp only [Fin.val_succ]
          by_cases h1 : k.val = a'
          · rw [if_pos (show k.val + 1 = a' + 1 by omega), if_pos h1]; rfl
          · rw [if_neg (show k.val + 1 ≠ a' + 1 by omega), if_neg h1]
            by_cases h2 : k.val = a' + 1
            · rw [if_pos (show k.val + 1 = a' + 1 + 1 by omega), if_pos h2]; rfl
            · rw [if_neg (show k.val + 1 ≠ a' + 1 + 1 by omega), if_neg h2]
        rw [h0, hrest, ih (fun k => f k.succ) a' ha']

private lemma natFinSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natFinSum f = natFinSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change f ⟨0, _⟩ + natFinSum (fun i => f i.succ) = g ⟨0, _⟩ + natFinSum (fun i => g i.succ)
      rw [h ⟨0, _⟩, ih (fun i => h i.succ)]

private lemma natFinSum_split_at {n : Nat} (i : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    natFinSum f = f i + natFinSum (finRemove i f) := by
  induction n with
  | zero =>
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; rfl
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        change f ⟨0, _⟩ + natFinSum (fun k => f k.succ) = f ⟨0, _⟩ + natFinSum (finRemove ⟨0, _⟩ f)
        exact congrArg (f ⟨0, _⟩ + ·)
          (natFinSum_congr (fun k => congrArg f (Fin.ext (finSkip_val_ge ⟨0, _⟩ k (Nat.not_lt_zero _)).symm)))
      | succ j =>
        change f ⟨0, _⟩ + natFinSum (fun k => f k.succ) = f j.succ + natFinSum (finRemove j.succ f)
        rw [ih j (fun k => f k.succ)]
        have hrem : natFinSum (finRemove j.succ f) = f ⟨0, Nat.zero_lt_succ _⟩ + natFinSum (finRemove j (fun k => f k.succ)) := by
          change f (finSkip j.succ ⟨0, _⟩) + natFinSum (fun k => f (finSkip j.succ k.succ)) =
            f ⟨0, _⟩ + natFinSum (fun k => f (finSkip j k).succ)
          have h0 : finSkip j.succ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ (n + 1)⟩ :=
            Fin.ext (finSkip_val_lt j.succ ⟨0, Nat.zero_lt_succ n⟩ (Nat.zero_lt_succ j.val))
          rw [h0]; congr 1; apply natFinSum_congr; intro k
          congr 1; apply Fin.ext; simp only [finSkip, Fin.succ]
          by_cases hkj : k.val < j.val
          · have h1 : k.val + 1 < j.val + 1 := Nat.succ_lt_succ hkj
            simp [hkj, h1]
          · have h1 : ¬ (k.val + 1 < j.val + 1) := fun h => hkj (Nat.lt_of_succ_lt_succ h)
            simp [hkj, h1]
        rw [hrem]; omega

private lemma natFinSum_finCons {n : Nat} (a : Nat) (f : Fin n → Nat) :
    natFinSum (finCons a f) = a + natFinSum f := rfl


private lemma totalDeg_finRemove {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (i : Fin (n + 1)) (xs : Fin (n + 1) → HomInput L) :
    totalDeg xs = (xs i).deg + totalDeg (finRemove i xs) :=
  natFinSum_split_at i (fun k => (xs k).deg)

private lemma totalDeg_bracket_pair {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (i : Fin (n + 2)) (j' : Fin (n + 1)) :
    totalDeg (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) =
      totalDeg xs := by
  change (xs i).deg + (finRemove i xs j').deg + totalDeg (finRemove j' (finRemove i xs)) = totalDeg xs
  rw [totalDeg_finRemove i xs, totalDeg_finRemove j' (finRemove i xs)]
  omega

private lemma totalDeg_swapAdj {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) :
    totalDeg (finSwapAdj xs a ha) = totalDeg xs := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
      cases a with
      | zero =>
        cases n with
        | zero => omega
        | succ m =>
          change (finSwapAdj xs 0 ha ⟨0, _⟩).deg +
            ((finSwapAdj xs 0 ha ⟨1, _⟩).deg + natFinSum (fun k => (finSwapAdj xs 0 ha k.succ.succ).deg)) =
            (xs ⟨0, _⟩).deg + ((xs ⟨1, _⟩).deg + natFinSum (fun k => (xs k.succ.succ).deg))
          have h0 : finSwapAdj xs 0 ha ⟨0, Nat.zero_lt_succ (m + 1)⟩ = xs ⟨1, ha⟩ := by simp [finSwapAdj]
          have h1 : finSwapAdj xs 0 ha ⟨1, ha⟩ = xs ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by simp [finSwapAdj]
          have hrest : natFinSum (fun k : Fin m => (finSwapAdj xs 0 ha k.succ.succ).deg) =
              natFinSum (fun k : Fin m => (xs k.succ.succ).deg) := by
            apply natFinSum_congr; intro k
            unfold finSwapAdj; simp only [Fin.val_succ]
            rw [if_neg (show k.val + 1 + 1 ≠ 0 by omega), if_neg (show k.val + 1 + 1 ≠ 1 by omega)]
          rw [h0, h1, hrest]; omega
      | succ a' =>
        have ha' : a' + 1 < n := Nat.lt_of_succ_lt_succ ha
        change (finSwapAdj xs (a' + 1) ha ⟨0, _⟩).deg +
          natFinSum (fun k => (finSwapAdj xs (a' + 1) ha k.succ).deg) =
          (xs ⟨0, _⟩).deg + natFinSum (fun k => (xs k.succ).deg)
        have h0 : finSwapAdj xs (a' + 1) ha ⟨0, Nat.zero_lt_succ n⟩ = xs ⟨0, Nat.zero_lt_succ n⟩ := by
          unfold finSwapAdj; rw [if_neg (Nat.zero_ne_add_one a'), if_neg (Nat.zero_ne_add_one (a' + 1))]
        have hrest : ∀ k : Fin n, finSwapAdj xs (a' + 1) ha k.succ =
            finSwapAdj (fun k : Fin n => xs k.succ) a' ha' k := by
          intro k; unfold finSwapAdj; simp only [Fin.val_succ]
          by_cases h1 : k.val = a'
          · rw [if_pos (show k.val + 1 = a' + 1 by omega), if_pos h1]; rfl
          · rw [if_neg (show k.val + 1 ≠ a' + 1 by omega), if_neg h1]
            by_cases h2 : k.val = a' + 1
            · rw [if_pos (show k.val + 1 = a' + 1 + 1 by omega), if_pos h2]; rfl
            · rw [if_neg (show k.val + 1 ≠ a' + 1 + 1 by omega), if_neg h2]
        rw [h0, natFinSum_congr (fun k => congrArg HomInput.deg (hrest k))]
        have hih := ih (fun k => xs k.succ) a' ha'
        change (xs ⟨0, _⟩).deg + totalDeg (finSwapAdj (fun k => xs k.succ) a' ha') =
          (xs ⟨0, _⟩).deg + totalDeg (fun k => xs k.succ)
        rw [hih]

private lemma totalDeg_update_eq {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Fin n) (x : HomInput L) (hd : (xs i).deg = x.deg) :
    totalDeg (finUpdate xs i x) = totalDeg xs := by
  apply natFinSum_congr; intro k
  simp only [finUpdate]
  split
  · next hk => subst hk; exact hd.symm
  · rfl

private lemma boolFinXor_false : ∀ (n : Nat), boolFinXor (fun _ : Fin n => false) = false
  | 0 => rfl
  | n + 1 => by change xor false (boolFinXor (fun _ : Fin n => false)) = false; rw [boolFinXor_false n]; rfl

private lemma boolFinXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    boolFinXor f = boolFinXor g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change xor (f ⟨0, _⟩) (boolFinXor (fun i => f i.succ)) =
        xor (g ⟨0, _⟩) (boolFinXor (fun i => g i.succ))
      rw [h ⟨0, _⟩, ih (fun i => h i.succ)]

private lemma boolFinXor_split_at {n : Nat} (i : Fin (n + 1)) (f : Fin (n + 1) → Bool) :
    boolFinXor f = xor (f i) (boolFinXor (finRemove i f)) := by
  induction n with
  | zero =>
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; rfl
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        change xor (f ⟨0, _⟩) (boolFinXor (fun k => f k.succ)) =
          xor (f ⟨0, _⟩) (boolFinXor (finRemove ⟨0, _⟩ f))
        exact congrArg (xor (f ⟨0, _⟩))
          (boolFinXor_congr (fun k => congrArg f (Fin.ext (finSkip_val_ge ⟨0, _⟩ k (Nat.not_lt_zero _)).symm)))
      | succ j =>
        change xor (f ⟨0, _⟩) (boolFinXor (fun k => f k.succ)) =
          xor (f j.succ) (boolFinXor (finRemove j.succ f))
        rw [ih j (fun k => f k.succ)]
        have hrem : boolFinXor (finRemove j.succ f) =
            xor (f ⟨0, Nat.zero_lt_succ _⟩) (boolFinXor (finRemove j (fun k => f k.succ))) := by
          change xor (f (finSkip j.succ ⟨0, _⟩)) (boolFinXor (fun k => f (finSkip j.succ k.succ))) =
            xor (f ⟨0, _⟩) (boolFinXor (fun k => f (finSkip j k).succ))
          have h0 : finSkip j.succ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ (n + 1)⟩ :=
            Fin.ext (finSkip_val_lt j.succ ⟨0, Nat.zero_lt_succ n⟩ (Nat.zero_lt_succ j.val))
          rw [h0]; congr 1; apply boolFinXor_congr; intro k
          congr 1; apply Fin.ext; simp only [finSkip, Fin.succ]
          by_cases hkj : k.val < j.val
          · have h1 : k.val + 1 < j.val + 1 := Nat.succ_lt_succ hkj
            simp [hkj, h1]
          · have h1 : ¬ (k.val + 1 < j.val + 1) := fun h => hkj (Nat.lt_of_succ_lt_succ h)
            simp [hkj, h1]
        rw [hrem]
        cases f ⟨0, Nat.zero_lt_succ _⟩ <;> cases f j.succ <;> cases boolFinXor (finRemove j (fun k => f k.succ)) <;> rfl

/-! ### Section 2: Combinatorics of `finSkip`, `finRemove`, `finCons`, and `pullSignBool` -/

private lemma finRemove_finCons_zero {α : Type} {n : Nat} (x : α) (xs : Fin n → α) :
    finRemove ⟨0, Nat.zero_lt_succ n⟩ (finCons x xs) = xs := by
  funext k
  change finCons x xs (finSkip ⟨0, Nat.zero_lt_succ n⟩ k) = xs k
  have h : finSkip ⟨0, Nat.zero_lt_succ n⟩ k = k.succ :=
    Fin.ext (finSkip_val_ge ⟨0, Nat.zero_lt_succ n⟩ k (Nat.not_lt_zero _))
  rw [h]; rfl

private lemma finRemove_finCons_succ {α : Type} {n : Nat} (x : α) (xs : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    finRemove i.succ (finCons x xs) = finCons x (finRemove i xs) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    change finCons x xs (finSkip i.succ ⟨0, _⟩) = x
    have h : finSkip i.succ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ (n + 1)⟩ :=
      Fin.ext (finSkip_val_lt i.succ ⟨0, Nat.zero_lt_succ n⟩ (Nat.zero_lt_succ i.val))
    rw [h]; rfl
  | succ k' =>
    change finCons x xs (finSkip i.succ k'.succ) = xs (finSkip i k')
    have h : finSkip i.succ k'.succ = (finSkip i k').succ := by
      apply Fin.ext; simp only [finSkip, Fin.succ]
      by_cases hk : k'.val < i.val
      · have hk' : k'.val + 1 < i.val + 1 := Nat.succ_lt_succ hk
        simp [hk, hk']
      · have hk' : ¬ (k'.val + 1 < i.val + 1) := fun h => hk (Nat.lt_of_succ_lt_succ h)
        simp [hk, hk']
    rw [h]; rfl

private lemma finRemove_finRemove_le {α : Type} {n : Nat}
    (xs : Fin (n + 2) → α) (i : Fin (n + 2)) (j' : Fin (n + 1)) (hij : i.val ≤ j'.val) :
    finRemove j' (finRemove i xs) =
      finRemove ⟨i.val, Nat.lt_of_le_of_lt hij j'.isLt⟩ (finRemove (finSkip i j') xs) := by
  funext k
  change xs (finSkip i (finSkip j' k)) =
    xs (finSkip (finSkip i j') (finSkip ⟨i.val, Nat.lt_of_le_of_lt hij j'.isLt⟩ k))
  congr 1; apply Fin.ext
  have hjv : (finSkip i j').val = j'.val + 1 := finSkip_val_ge i j' (by omega)
  by_cases h1 : k.val < i.val
  · have h2 : k.val < j'.val := Nat.lt_of_lt_of_le h1 hij
    rw [finSkip_val_lt i (finSkip j' k) (by rw [finSkip_val_lt j' k h2]; exact h1),
        finSkip_val_lt j' k h2,
        finSkip_val_lt (finSkip i j') _ (by rw [finSkip_val_lt ⟨i.val, _⟩ k h1, hjv]; omega),
        finSkip_val_lt ⟨i.val, _⟩ k h1]
  · by_cases h2 : k.val < j'.val
    · rw [finSkip_val_ge i (finSkip j' k) (by rw [finSkip_val_lt j' k h2]; exact h1),
          finSkip_val_lt j' k h2,
          finSkip_val_lt (finSkip i j') _ (by rw [finSkip_val_ge ⟨i.val, _⟩ k h1, hjv]; omega),
          finSkip_val_ge ⟨i.val, _⟩ k h1]
    · rw [finSkip_val_ge i (finSkip j' k) (by rw [finSkip_val_ge j' k h2]; omega),
          finSkip_val_ge j' k h2,
          finSkip_val_ge (finSkip i j') _ (by rw [finSkip_val_ge ⟨i.val, _⟩ k h1, hjv]; omega),
          finSkip_val_ge ⟨i.val, _⟩ k h1]

private lemma finRemove_at_le {α : Type} {n : Nat}
    (xs : Fin (n + 2) → α) (i : Fin (n + 2)) (j' : Fin (n + 1)) (hij : i.val ≤ j'.val) :
    finRemove (finSkip i j') xs ⟨i.val, Nat.lt_of_le_of_lt hij j'.isLt⟩ = xs i := by
  change xs (finSkip (finSkip i j') ⟨i.val, _⟩) = xs i
  congr 1; apply Fin.ext
  have hjv : (finSkip i j').val = j'.val + 1 := finSkip_val_ge i j' (by omega)
  exact finSkip_val_lt (finSkip i j') ⟨i.val, Nat.lt_of_le_of_lt hij j'.isLt⟩ (by change i.val < (finSkip i j').val; omega)

private lemma prefixPar_finRemove_le {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 1) → HomInput L) (i : Fin (n + 1)) (m : Nat) (him : i.val < m) :
    prefixPar (finRemove i xs) (m - 1) = xor (xs i).par (prefixPar xs m) := by
  have h1 := boolFinXor_split_at i (fun k : Fin (n + 1) => if k.val < m then (xs k).par else false)
  change prefixPar (finRemove i xs) (m - 1) = xor (xs i).par (boolFinXor (fun k => if k.val < m then (xs k).par else false))
  rw [h1]
  simp only [him, ite_true]
  have hrem : boolFinXor (finRemove i (fun k : Fin (n + 1) => if k.val < m then (xs k).par else false)) =
      prefixPar (finRemove i xs) (m - 1) := by
    apply boolFinXor_congr; intro k
    change (if (finSkip i k).val < m then (xs (finSkip i k)).par else false) =
      (if k.val < m - 1 then (xs (finSkip i k)).par else false)
    by_cases hki : k.val < i.val
    · have hsk : (finSkip i k).val = k.val := by simp [finSkip, hki]
      have hlt1 : k.val < m := Nat.lt_trans hki him
      have hlt2 : k.val < m - 1 := by omega
      simp [hsk, hlt1, hlt2]
    · have hsk : (finSkip i k).val = k.val + 1 := by simp [finSkip, hki]
      have hiff : (k.val + 1 < m) ↔ (k.val < m - 1) := by omega
      by_cases hkm : k.val < m - 1
      · simp [hsk, hiff.mpr hkm, hkm]
      · simp [hsk, mt hiff.mp hkm, hkm]
  rw [hrem]
  cases (xs i).par <;> cases prefixPar (finRemove i xs) (m - 1) <;> rfl

private lemma prefixPar_finRemove_gt {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 1) → HomInput L) (i : Fin (n + 1)) (m : Nat) (hmi : m ≤ i.val) :
    prefixPar (finRemove i xs) m = prefixPar xs m := by
  have h1 := boolFinXor_split_at i (fun k : Fin (n + 1) => if k.val < m then (xs k).par else false)
  change prefixPar (finRemove i xs) m = boolFinXor (fun k => if k.val < m then (xs k).par else false)
  rw [h1]
  have hni : ¬ (i.val < m) := by omega
  simp only [hni, ite_false]
  have hrem : boolFinXor (finRemove i (fun k : Fin (n + 1) => if k.val < m then (xs k).par else false)) =
      prefixPar (finRemove i xs) m := by
    apply boolFinXor_congr; intro k
    change (if (finSkip i k).val < m then (xs (finSkip i k)).par else false) =
      (if k.val < m then (xs (finSkip i k)).par else false)
    by_cases hki : k.val < i.val
    · have hsk : (finSkip i k).val = k.val := by simp [finSkip, hki]
      simp [hsk]
    · have hsk : (finSkip i k).val = k.val + 1 := by simp [finSkip, hki]
      have h1' : ¬ (k.val + 1 < m) := by omega
      have h2' : ¬ (k.val < m) := by omega
      simp [hsk, h1', h2']
  rw [hrem]
  cases prefixPar (finRemove i xs) m <;> rfl

private lemma pullPairSignBool_flip {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (i : Fin (n + 2)) (j' : Fin (n + 1)) (hij : i.val ≤ j'.val) :
    pullPairSignBool xs i j' =
      xor true (xor ((xs i).par && (xs (finSkip i j')).par)
        (xor (pullSignBool xs (finSkip i j'))
          (pullSignBool (finRemove (finSkip i j') xs) ⟨i.val, Nat.lt_of_le_of_lt hij j'.isLt⟩))) := by
  unfold pullPairSignBool pullSignBool
  have hjv : (finSkip i j').val = j'.val + 1 := finSkip_val_ge i j' (by omega)
  have h1 : prefixPar (finRemove i xs) j'.val = xor (xs i).par (prefixPar xs (j'.val + 1)) := by
    have h := prefixPar_finRemove_le xs i (j'.val + 1) (Nat.lt_succ_of_le hij)
    exact h
  have h2 : prefixPar (finRemove (finSkip i j') xs) i.val = prefixPar xs i.val :=
    prefixPar_finRemove_gt xs (finSkip i j') i.val (by omega)
  have h3 : (finRemove (finSkip i j') xs ⟨i.val, Nat.lt_of_le_of_lt hij j'.isLt⟩).par = (xs i).par :=
    congrArg HomInput.par (finRemove_at_le xs i j' hij)
  have h4 : (finRemove i xs j').par = (xs (finSkip i j')).par := rfl
  have hmod : ((j'.val + 1) % 2 == 1) = xor true (j'.val % 2 == 1) := nat_succ_mod2 j'.val
  rw [hjv, h1, h2, h3, h4, hmod]
  cases (i.val % 2 == 1) <;> cases (j'.val % 2 == 1) <;>
    cases (xs i).par <;> cases (xs (finSkip i j')).par <;>
    cases prefixPar xs i.val <;> cases prefixPar xs (j'.val + 1) <;> rfl

private lemma prefixPar_finCons_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (xs : Fin n → HomInput L) :
    prefixPar (finCons x xs) 0 = false := by
  unfold prefixPar
  exact (boolFinXor_congr (fun k => if_neg (Nat.not_lt_zero k.val))).trans (boolFinXor_false _)

private lemma prefixPar_finCons_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (xs : Fin n → HomInput L) (m : Nat) :
    prefixPar (finCons x xs) (m + 1) = xor x.par (prefixPar xs m) := by
  unfold prefixPar
  change xor (if 0 < m + 1 then x.par else false)
    (boolFinXor (fun k : Fin n => if k.val + 1 < m + 1 then (xs k).par else false)) =
    xor x.par (boolFinXor (fun k : Fin n => if k.val < m then (xs k).par else false))
  simp only [Nat.zero_lt_succ, ite_true]
  congr 1
  apply boolFinXor_congr; intro k
  have hiff : (k.val + 1 < m + 1) ↔ (k.val < m) := ⟨Nat.lt_of_succ_lt_succ, Nat.succ_lt_succ⟩
  by_cases h : k.val < m
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma pullSignBool_finCons_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (xs : Fin n → HomInput L) :
    pullSignBool (finCons x xs) ⟨0, Nat.zero_lt_succ n⟩ = false := by
  unfold pullSignBool
  rw [prefixPar_finCons_zero]
  change xor false (x.par && false) = false
  cases x.par <;> rfl

private lemma pullSignBool_finCons_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (xs : Fin n → HomInput L) (i : Fin n) :
    pullSignBool (finCons x xs) i.succ = xor true (xor (x.par && (xs i).par) (pullSignBool xs i)) := by
  unfold pullSignBool
  change xor ((i.val + 1) % 2 == 1) ((xs i).par && prefixPar (finCons x xs) (i.val + 1)) =
    xor true (xor (x.par && (xs i).par) (xor (i.val % 2 == 1) ((xs i).par && prefixPar xs i.val)))
  rw [prefixPar_finCons_succ]
  have hmod : ((i.val + 1) % 2 == 1) = xor true (i.val % 2 == 1) := nat_succ_mod2 i.val
  rw [hmod]
  cases (i.val % 2 == 1) <;> cases x.par <;> cases (xs i).par <;> cases prefixPar xs i.val <;> rfl

private lemma pullPairSignBool_finCons_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (xs : Fin n → HomInput L) (j' : Fin n) :
    pullPairSignBool (finCons x xs) ⟨0, Nat.zero_lt_succ n⟩ j' = pullSignBool xs j' := by
  unfold pullPairSignBool
  rw [pullSignBool_finCons_zero, finRemove_finCons_zero]
  cases pullSignBool xs j' <;> rfl

private lemma pullPairSignBool_finCons_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (xs : Fin (n + 1) → HomInput L) (i : Fin (n + 1)) (j' : Fin n) :
    pullPairSignBool (finCons x xs) i.succ j'.succ =
      xor (x.par && xor (xs i).par (xs (finSkip i j')).par) (pullPairSignBool xs i j') := by
  unfold pullPairSignBool
  rw [pullSignBool_finCons_succ, finRemove_finCons_succ, pullSignBool_finCons_succ]
  change xor (xor true (xor (x.par && (xs i).par) (pullSignBool xs i)))
    (xor true (xor (x.par && (xs (finSkip i j')).par) (pullSignBool (finRemove i xs) j'))) =
    xor (x.par && xor (xs i).par (xs (finSkip i j')).par)
      (xor (pullSignBool xs i) (pullSignBool (finRemove i xs) j'))
  cases x.par <;> cases (xs i).par <;> cases (xs (finSkip i j')).par <;>
    cases pullSignBool xs i <;> cases pullSignBool (finRemove i xs) j' <;> rfl

/-! ### Section 3a: Bijection/skew sum lemmas and `IsSuperAltMultilinear` closure -/

private lemma modFinSum_bij {R : CommRingData} (M : RMod R) {m n : Nat}
    (P : Fin m → Prop) [DecidablePred P] (Q : Fin n → Prop) [DecidablePred Q]
    (f : Fin m → M.Carrier) (g : Fin n → M.Carrier)
    (to : (i : Fin m) → P i → Fin n)
    (inv : (j : Fin n) → Q j → Fin m)
    (htoQ : ∀ i h, Q (to i h))
    (hinvP : ∀ j h, P (inv j h))
    (hleft : ∀ i h, inv (to i h) (htoQ i h) = i)
    (hright : ∀ j h, to (inv j h) (hinvP j h) = j)
    (hval : ∀ i h, f i = g (to i h)) :
    modFinSum M (fun i => if P i then f i else M.zero) =
      modFinSum M (fun j => if Q j then g j else M.zero) := by
  have h1 : modFinSum M (fun i => if P i then f i else M.zero) =
      modFinSum M (fun i => modFinSum M (fun j =>
        if h : P i then (if j = to i h then f i else M.zero) else M.zero)) := by
    apply modFinSum_congr M; intro i
    by_cases h : P i
    · rw [if_pos h]
      refine (modFinSum_single M (to i h) (f i)).symm.trans ?_
      apply modFinSum_congr M; intro j
      rw [dif_pos h]
    · rw [if_neg h]
      refine (modFinSum_zero M n).symm.trans ?_
      apply modFinSum_congr M; intro j
      rw [dif_neg h]
  rw [h1, modFinSum_swap]
  apply modFinSum_congr M; intro j
  by_cases hQ : Q j
  · rw [if_pos hQ]
    have h2 : modFinSum M (fun i => if h : P i then (if j = to i h then f i else M.zero) else M.zero) =
        modFinSum M (fun i => if i = inv j hQ then g j else M.zero) := by
      apply modFinSum_congr M; intro i
      by_cases hP : P i
      · rw [dif_pos hP]
        by_cases hij : j = to i hP
        · have hi : i = inv j hQ := by subst hij; exact (hleft i hP).symm
          rw [if_pos hij, if_pos hi, hval i hP, ← hij]
        · have hni : i ≠ inv j hQ := by
            intro hi
            apply hij
            subst hi
            exact (hright j hQ).symm
          rw [if_neg hij, if_neg hni]
      · rw [dif_neg hP]
        have hni : i ≠ inv j hQ := fun hi => hP (hi ▸ hinvP j hQ)
        rw [if_neg hni]
    rw [h2, modFinSum_single]
  · rw [if_neg hQ]
    refine (modFinSum_congr M (fun i => by
      by_cases hP : P i
      · rw [dif_pos hP]
        have hne : j ≠ to i hP := fun hj => hQ (hj ▸ htoQ i hP)
        rw [if_neg hne]
      · rw [dif_neg hP])).trans (modFinSum_zero M m)

private lemma modFinSum_skew_zero {R : CommRingData} (M : RMod R) :
    ∀ {m : Nat} (g : Fin m → Fin m → M.Carrier),
      (∀ i, g i i = M.zero) →
      (∀ i j, M.add (g i j) (g j i) = M.zero) →
      modFinSum M (fun i => modFinSum M (fun j => g i j)) = M.zero
  | 0, _, _, _ => rfl
  | m + 1, g, hdiag, hskew => by
      change M.add (M.add (g ⟨0, _⟩ ⟨0, _⟩) (modFinSum M (fun j => g ⟨0, _⟩ j.succ)))
        (modFinSum M (fun i => M.add (g i.succ ⟨0, _⟩) (modFinSum M (fun j => g i.succ j.succ)))) = M.zero
      rw [hdiag ⟨0, _⟩, M.zero_add, modFinSum_add]
      rw [← M.add_assoc, ← modFinSum_add]
      have hpair : modFinSum M (fun j : Fin m => M.add (g ⟨0, Nat.zero_lt_succ m⟩ j.succ) (g j.succ ⟨0, Nat.zero_lt_succ m⟩)) = M.zero :=
        (modFinSum_congr M (fun j => hskew ⟨0, Nat.zero_lt_succ m⟩ j.succ)).trans (modFinSum_zero M m)
      rw [hpair, M.zero_add]
      exact modFinSum_skew_zero M (fun i j => g i.succ j.succ)
        (fun i => hdiag i.succ) (fun i j => hskew i.succ j.succ)

private lemma modFinSum_pair_fold {R : CommRingData} (M : RMod R) {n : Nat}
    (F : Fin (n + 2) → Fin (n + 1) → M.Carrier) :
    modFinSum M (fun i : Fin (n + 2) => modFinSum M (fun j' : Fin (n + 1) => F i j')) =
      modFinSum M (fun i : Fin (n + 2) => modFinSum M (fun j' : Fin (n + 1) =>
        if hij : i.val ≤ j'.val then
          M.add (F i j') (F (finSkip i j') ⟨i.val, Nat.lt_of_le_of_lt hij j'.isLt⟩)
        else M.zero)) := by
  have hsplit : modFinSum M (fun i : Fin (n + 2) => modFinSum M (fun j' : Fin (n + 1) => F i j')) =
      M.add
        (modFinSum M (fun i : Fin (n + 2) => modFinSum M (fun j' : Fin (n + 1) =>
          if i.val ≤ j'.val then F i j' else M.zero)))
        (modFinSum M (fun i : Fin (n + 2) => modFinSum M (fun j' : Fin (n + 1) =>
          if j'.val < i.val then F i j' else M.zero))) := by
    rw [← modFinSum_add]
    apply modFinSum_congr M; intro i
    rw [← modFinSum_add]
    apply modFinSum_congr M; intro j'
    by_cases h : i.val ≤ j'.val
    · have h2 : ¬ (j'.val < i.val) := by omega
      rw [if_pos h, if_neg h2, mod_add_zero]
    · have h2 : j'.val < i.val := by omega
      rw [if_neg h, if_pos h2, M.zero_add]
  rw [hsplit]
  have hsecond : modFinSum M (fun i : Fin (n + 2) => modFinSum M (fun j' : Fin (n + 1) =>
        if j'.val < i.val then F i j' else M.zero)) =
      modFinSum M (fun a : Fin (n + 2) => modFinSum M (fun b' : Fin (n + 1) =>
        if hab : a.val ≤ b'.val then F (finSkip a b') ⟨a.val, Nat.lt_of_le_of_lt hab b'.isLt⟩ else M.zero)) := by
    rw [modFinSum_swap]
    have hstep1 : modFinSum M (fun j' : Fin (n + 1) => modFinSum M (fun i : Fin (n + 2) =>
          if j'.val < i.val then F i j' else M.zero)) =
        modFinSum M (fun a : Fin (n + 2) => if ha : a.val < n + 1 then
          modFinSum M (fun b' : Fin (n + 1) =>
            if hab : a.val ≤ b'.val then F (finSkip a b') ⟨a.val, Nat.lt_of_le_of_lt hab b'.isLt⟩ else M.zero)
          else M.zero) := by
      have htr : modFinSum M (fun j' : Fin (n + 1) => modFinSum M (fun i : Fin (n + 2) =>
            if j'.val < i.val then F i j' else M.zero)) =
          modFinSum M (fun j' : Fin (n + 1) => if True then modFinSum M (fun i : Fin (n + 2) =>
            if j'.val < i.val then F i j' else M.zero) else M.zero) :=
        modFinSum_congr M (fun _ => rfl)
      rw [htr]
      refine modFinSum_bij M (fun _ => True) (fun a : Fin (n + 2) => a.val < n + 1) _ _
        (fun j' _ => ⟨j'.val, Nat.lt_trans j'.isLt (Nat.lt_succ_self _)⟩)
        (fun a ha => ⟨a.val, ha⟩)
        (fun j' _ => j'.isLt) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl) ?_
      intro j' _
      refine modFinSum_bij M (fun i : Fin (n + 2) => j'.val < i.val)
        (fun b' : Fin (n + 1) => j'.val ≤ b'.val)
        (fun i => F i j')
        (fun b' => F (finSkip ⟨j'.val, Nat.lt_trans j'.isLt (Nat.lt_succ_self _)⟩ b') ⟨j'.val, j'.isLt⟩)
        (fun i hi => ⟨i.val - 1, by omega⟩)
        (fun b' _ => ⟨b'.val + 1, Nat.succ_lt_succ b'.isLt⟩)
        (fun i hi => by change j'.val ≤ i.val - 1; omega)
        (fun b' hb => by change j'.val < b'.val + 1; omega)
        (fun i hi => by apply Fin.ext; change i.val - 1 + 1 = i.val; omega)
        (fun b' _ => by apply Fin.ext; change b'.val + 1 - 1 = b'.val; omega) ?_
      intro i hi
      have hsk : finSkip ⟨j'.val, Nat.lt_trans j'.isLt (Nat.lt_succ_self _)⟩ ⟨i.val - 1, by omega⟩ = i := by
        apply Fin.ext
        rw [finSkip_val_ge _ _ (by change ¬ (i.val - 1 < j'.val); omega)]
        change i.val - 1 + 1 = i.val; omega
      rw [hsk]
    rw [hstep1]
    apply modFinSum_congr M; intro a
    by_cases ha : a.val < n + 1
    · rw [dif_pos ha]
    · rw [dif_neg ha]
      refine (modFinSum_zero M (n + 1)).symm.trans ?_
      apply modFinSum_congr M; intro b'
      have hnb : ¬ (a.val ≤ b'.val) := by omega
      rw [dif_neg hnb]
  rw [hsecond, ← modFinSum_add]
  apply modFinSum_congr M; intro i
  rw [← modFinSum_add]
  apply modFinSum_congr M; intro j'
  by_cases h : i.val ≤ j'.val
  · rw [if_pos h, dif_pos h, dif_pos h]
  · rw [if_neg h, dif_neg h, dif_neg h, M.zero_add]

private lemma finSkip_ne {n : Nat} (i : Fin (n + 1)) (k : Fin n) : finSkip i k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hlt : k.val < i.val
  · rw [finSkip_val_lt i k hlt] at hv; omega
  · rw [finSkip_val_ge i k hlt] at hv; omega

private def finUnskip {n : Nat} (i k : Fin (n + 1)) (h : k ≠ i) : Fin n :=
  if hlt : k.val < i.val then ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩
  else ⟨k.val - 1, by have := Fin.val_ne_of_ne h; omega⟩

private lemma finSkip_finUnskip {n : Nat} (i k : Fin (n + 1)) (h : k ≠ i) :
    finSkip i (finUnskip i k h) = k := by
  apply Fin.ext
  unfold finUnskip
  by_cases hlt : k.val < i.val
  · rw [dif_pos hlt, finSkip_val_lt i _ hlt]
  · rw [dif_neg hlt]
    have hne : k.val ≠ i.val := Fin.val_ne_of_ne h
    rw [finSkip_val_ge i _ (by change ¬ (k.val - 1 < i.val); omega)]
    change k.val - 1 + 1 = k.val; omega

private lemma finRemove_finUpdate_eq {α : Type} {n : Nat}
    (xs : Fin (n + 1) → α) (i : Fin (n + 1)) (x : α) :
    finRemove i (finUpdate xs i x) = finRemove i xs := by
  funext k
  change (if finSkip i k = i then x else xs (finSkip i k)) = xs (finSkip i k)
  rw [if_neg (finSkip_ne i k)]

private lemma finRemove_finUpdate_ne {α : Type} {n : Nat}
    (xs : Fin (n + 1) → α) (i k : Fin (n + 1)) (hne : k ≠ i) (x : α) :
    finRemove i (finUpdate xs k x) = finUpdate (finRemove i xs) (finUnskip i k hne) x := by
  funext m
  change (if finSkip i m = k then x else xs (finSkip i m)) =
    (if m = finUnskip i k hne then x else xs (finSkip i m))
  by_cases hm : m = finUnskip i k hne
  · subst hm; rw [finSkip_finUnskip, if_pos rfl, if_pos rfl]
  · have hne2 : finSkip i m ≠ k := by
      intro heq
      apply hm
      apply Fin.ext
      have hv := congrArg Fin.val heq
      unfold finUnskip
      by_cases hlt : m.val < i.val
      · rw [finSkip_val_lt i m hlt] at hv
        have hlt2 : k.val < i.val := hv ▸ hlt
        rw [dif_pos hlt2]; exact hv
      · rw [finSkip_val_ge i m hlt] at hv
        have hlt2 : ¬ (k.val < i.val) := by omega
        rw [dif_neg hlt2]; change m.val = k.val - 1; omega
    rw [if_neg hne2, if_neg hm]

private lemma pullSignBool_congr_par {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {xs ys : Fin n → HomInput L} (h : ∀ k, (xs k).par = (ys k).par) (i : Fin n) :
    pullSignBool xs i = pullSignBool ys i := by
  unfold pullSignBool prefixPar
  rw [h i]
  congr 2
  apply boolFinXor_congr; intro k
  by_cases hlt : k.val < i.val <;> simp [hlt, h k]

private lemma pullPairSignBool_congr_par {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {xs ys : Fin (n + 1) → HomInput L} (h : ∀ k, (xs k).par = (ys k).par)
    (i : Fin (n + 1)) (j' : Fin n) :
    pullPairSignBool xs i j' = pullPairSignBool ys i j' := by
  unfold pullPairSignBool
  have h2 : pullSignBool (finRemove i xs) j' = pullSignBool (finRemove i ys) j' :=
    pullSignBool_congr_par (fun k => h (finSkip i k)) j'
  rw [pullSignBool_congr_par h i, h2]

private lemma finCons_finUpdate_zero {α : Type} {n : Nat} (x y : α) (xs : Fin n → α) :
    finUpdate (finCons x xs) ⟨0, Nat.zero_lt_succ n⟩ y = finCons y xs := by
  funext k; cases k using Fin.cases with
  | zero => rfl
  | succ k' =>
    change (if k'.succ = ⟨0, Nat.zero_lt_succ n⟩ then y else xs k') = xs k'
    rw [if_neg (fun h => Nat.succ_ne_zero k'.val (congrArg Fin.val h))]

private lemma finCons_finUpdate_succ {α : Type} {n : Nat} (x y : α) (xs : Fin n → α) (i : Fin n) :
    finUpdate (finCons x xs) i.succ y = finCons x (finUpdate xs i y) := by
  funext k; cases k using Fin.cases with
  | zero =>
    change (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i.succ then y else x) = x
    rw [if_neg (fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h).symm)]
  | succ k' =>
    change (if k'.succ = i.succ then y else xs k') = (if k' = i then y else xs k')
    by_cases h : k' = i
    · rw [if_pos (congrArg Fin.succ h), if_pos h]
    · rw [if_neg (fun hs => h (Fin.ext (Nat.succ.inj (congrArg Fin.val hs)))), if_neg h]

private lemma dAdjRaw_multilinear {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier)
    (hf : IsSuperAltMultilinear L L.mod f) :
    (∀ (xs : Fin (n + 1) → HomInput L) (k : Fin (n + 1)) (x y : HomInput L) (hd : x.deg = y.deg) (hp : x.par = y.par),
      dAdjRaw L f (finUpdate xs k (homAdd L x y hd hp)) =
        L.mod.add (dAdjRaw L f (finUpdate xs k x)) (dAdjRaw L f (finUpdate xs k y))) ∧
    (∀ (xs : Fin (n + 1) → HomInput L) (k : Fin (n + 1)) (r : R.Carrier) (x : HomInput L),
      dAdjRaw L f (finUpdate xs k (homSmul L r x)) =
        L.mod.smul r (dAdjRaw L f (finUpdate xs k x))) := by
  refine ⟨?_, ?_⟩
  · intro xs k x y hd hp
    unfold dAdjRaw
    rw [← modFinSum_add]
    apply modFinSum_congr L.mod; intro i
    have hpx : ∀ m, (finUpdate xs k (homAdd L x y hd hp) m).par = (finUpdate xs k x m).par := by
      intro m; unfold finUpdate; by_cases hm : m = k <;> simp [hm, homAdd]
    have hpy : ∀ m, (finUpdate xs k (homAdd L x y hd hp) m).par = (finUpdate xs k y m).par := by
      intro m; unfold finUpdate; by_cases hm : m = k <;> simp [hm, homAdd, hp]
    rw [pullSignBool_congr_par hpx i]
    have hpy' : pullSignBool (finUpdate xs k x) i = pullSignBool (finUpdate xs k y) i :=
      (pullSignBool_congr_par hpx i).symm.trans (pullSignBool_congr_par hpy i)
    rw [← hpy']
    by_cases hik : i = k
    · subst hik
      rw [finRemove_finUpdate_eq, finRemove_finUpdate_eq, finRemove_finUpdate_eq]
      have hv1 : (finUpdate xs i (homAdd L x y hd hp) i).val = L.mod.add x.val y.val := by simp [finUpdate, homAdd]
      have hv2 : (finUpdate xs i x i).val = x.val := by simp [finUpdate]
      have hv3 : (finUpdate xs i y i).val = y.val := by simp [finUpdate]
      rw [hv1, hv2, hv3, L.bracket_add_left, signSmul_add]
    · have hne : k ≠ i := fun h => hik h.symm
      rw [finRemove_finUpdate_ne xs i k hne, finRemove_finUpdate_ne xs i k hne,
          finRemove_finUpdate_ne xs i k hne, hf.1]
      have hv1 : (finUpdate xs k (homAdd L x y hd hp) i).val = (xs i).val := by simp [finUpdate, hik]
      have hv2 : (finUpdate xs k x i).val = (xs i).val := by simp [finUpdate, hik]
      have hv3 : (finUpdate xs k y i).val = (xs i).val := by simp [finUpdate, hik]
      rw [hv1, hv2, hv3, L.bracket_add_right, signSmul_add]
  · intro xs k r x
    unfold dAdjRaw
    rw [← modFinSum_smul]
    apply modFinSum_congr L.mod; intro i
    have hpx : ∀ m, (finUpdate xs k (homSmul L r x) m).par = (finUpdate xs k x m).par := by
      intro m; unfold finUpdate; by_cases hm : m = k <;> simp [hm, homSmul]
    rw [pullSignBool_congr_par hpx i]
    by_cases hik : i = k
    · subst hik
      rw [finRemove_finUpdate_eq, finRemove_finUpdate_eq]
      have hv1 : (finUpdate xs i (homSmul L r x) i).val = L.mod.smul r x.val := by simp [finUpdate, homSmul]
      have hv2 : (finUpdate xs i x i).val = x.val := by simp [finUpdate]
      rw [hv1, hv2, L.bracket_smul_left, signSmul_smul]
    · have hne : k ≠ i := fun h => hik h.symm
      rw [finRemove_finUpdate_ne xs i k hne, finRemove_finUpdate_ne xs i k hne, hf.2.1]
      have hv1 : (finUpdate xs k (homSmul L r x) i).val = (xs i).val := by simp [finUpdate, hik]
      have hv2 : (finUpdate xs k x i).val = (xs i).val := by simp [finUpdate, hik]
      rw [hv1, hv2, L.bracket_smul_right, signSmul_smul]

private lemma dTrivRaw_multilinear {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f : (Fin n → HomInput L) → M.Carrier)
    (hf : IsSuperAltMultilinear L M f) :
    (∀ (xs : Fin (n + 1) → HomInput L) (k : Fin (n + 1)) (x y : HomInput L) (hd : x.deg = y.deg) (hp : x.par = y.par),
      dTrivRaw L M f (finUpdate xs k (homAdd L x y hd hp)) =
        M.add (dTrivRaw L M f (finUpdate xs k x)) (dTrivRaw L M f (finUpdate xs k y))) ∧
    (∀ (xs : Fin (n + 1) → HomInput L) (k : Fin (n + 1)) (r : R.Carrier) (x : HomInput L),
      dTrivRaw L M f (finUpdate xs k (homSmul L r x)) =
        M.smul r (dTrivRaw L M f (finUpdate xs k x))) := by
  cases n with
  | zero =>
    refine ⟨fun _ _ _ _ _ _ => (M.zero_add M.zero).symm, fun _ _ r _ => (mod_smul_zero M r).symm⟩
  | succ m =>
    refine ⟨?_, ?_⟩
    · intro xs k x y hd hp
      simp only [dTrivRaw]
      rw [← mod_neg_add_dist, ← modFinSum_add]
      congr 1; apply modFinSum_congr M; intro i
      rw [← modFinSum_add]
      apply modFinSum_congr M; intro j'
      by_cases hij : i.val ≤ j'.val
      · rw [if_pos hij, if_pos hij, if_pos hij]
        have hpx : ∀ u, (finUpdate xs k (homAdd L x y hd hp) u).par = (finUpdate xs k x u).par := by
          intro u; unfold finUpdate; by_cases hu : u = k <;> simp [hu, homAdd]
        have hpy : ∀ u, (finUpdate xs k (homAdd L x y hd hp) u).par = (finUpdate xs k y u).par := by
          intro u; unfold finUpdate; by_cases hu : u = k <;> simp [hu, homAdd, hp]
        rw [pullPairSignBool_congr_par hpx i j']
        have hpy' : pullPairSignBool (finUpdate xs k x) i j' = pullPairSignBool (finUpdate xs k y) i j' :=
          (pullPairSignBool_congr_par hpx i j').symm.trans (pullPairSignBool_congr_par hpy i j')
        rw [← hpy', ← signSmul_add]
        congr 1
        by_cases hki : k = i
        · subst hki
          rw [finRemove_finUpdate_eq, finRemove_finUpdate_eq, finRemove_finUpdate_eq]
          have h0 : finUpdate xs k (homAdd L x y hd hp) k = homAdd L x y hd hp := by simp [finUpdate]
          have h1 : finUpdate xs k x k = x := by simp [finUpdate]
          have h2 : finUpdate xs k y k = y := by simp [finUpdate]
          rw [h0, h1, h2]
          have hb : homBracket L (homAdd L x y hd hp) (finRemove k xs j') =
              homAdd L (homBracket L x (finRemove k xs j')) (homBracket L y (finRemove k xs j'))
                (by change x.deg + _ = y.deg + _; rw [hd]) (by change xor x.par _ = xor y.par _; rw [hp]) := by
            cases x; cases y; simp only [homAdd, homBracket] at hd hp ⊢
            subst hd; subst hp; congr 1; exact L.bracket_add_left _ _ _
          rw [hb, ← finCons_finUpdate_zero (homBracket L x (finRemove k xs j')),
              hf.1, finCons_finUpdate_zero, finCons_finUpdate_zero]
        · rw [finRemove_finUpdate_ne xs i k hki, finRemove_finUpdate_ne xs i k hki,
              finRemove_finUpdate_ne xs i k hki]
          have hni : i ≠ k := fun h => hki h.symm
          have hix : finUpdate xs k (homAdd L x y hd hp) i = xs i := by simp [finUpdate, hni]
          have hix1 : finUpdate xs k x i = xs i := by simp [finUpdate, hni]
          have hix2 : finUpdate xs k y i = xs i := by simp [finUpdate, hni]
          rw [hix, hix1, hix2]
          by_cases hkj : finUnskip i k hki = j'
          · rw [hkj, finRemove_finUpdate_eq, finRemove_finUpdate_eq, finRemove_finUpdate_eq]
            have h0 : finUpdate (finRemove i xs) j' (homAdd L x y hd hp) j' = homAdd L x y hd hp := by simp [finUpdate]
            have h1 : finUpdate (finRemove i xs) j' x j' = x := by simp [finUpdate]
            have h2 : finUpdate (finRemove i xs) j' y j' = y := by simp [finUpdate]
            rw [h0, h1, h2]
            have hb : homBracket L (xs i) (homAdd L x y hd hp) =
                homAdd L (homBracket L (xs i) x) (homBracket L (xs i) y)
                  (by change _ + x.deg = _ + y.deg; rw [hd]) (by change xor _ x.par = xor _ y.par; rw [hp]) := by
              cases x; cases y; simp only [homAdd, homBracket] at hd hp ⊢
              subst hd; subst hp; congr 1; exact L.bracket_add_right _ _ _
            rw [hb, ← finCons_finUpdate_zero (homBracket L (xs i) x),
                hf.1, finCons_finUpdate_zero, finCons_finUpdate_zero]
          · rw [finRemove_finUpdate_ne _ j' _ hkj, finRemove_finUpdate_ne _ j' _ hkj,
                finRemove_finUpdate_ne _ j' _ hkj]
            have hnj : j' ≠ finUnskip i k hki := fun h => hkj h.symm
            have hj0 : finUpdate (finRemove i xs) (finUnskip i k hki) (homAdd L x y hd hp) j' = finRemove i xs j' := by
              simp [finUpdate, hnj]
            have hj1 : finUpdate (finRemove i xs) (finUnskip i k hki) x j' = finRemove i xs j' := by
              simp [finUpdate, hnj]
            have hj2 : finUpdate (finRemove i xs) (finUnskip i k hki) y j' = finRemove i xs j' := by
              simp [finUpdate, hnj]
            rw [hj0, hj1, hj2, ← finCons_finUpdate_succ, hf.1, finCons_finUpdate_succ, finCons_finUpdate_succ]
      · rw [if_neg hij, if_neg hij, if_neg hij, M.zero_add]
    · intro xs k r x
      simp only [dTrivRaw]
      rw [mod_smul_neg, ← modFinSum_smul]
      congr 1; apply modFinSum_congr M; intro i
      rw [← modFinSum_smul]
      apply modFinSum_congr M; intro j'
      by_cases hij : i.val ≤ j'.val
      · rw [if_pos hij, if_pos hij]
        have hpx : ∀ u, (finUpdate xs k (homSmul L r x) u).par = (finUpdate xs k x u).par := by
          intro u; unfold finUpdate; by_cases hu : u = k <;> simp [hu, homSmul]
        rw [pullPairSignBool_congr_par hpx i j', ← signSmul_smul]
        congr 1
        by_cases hki : k = i
        · subst hki
          rw [finRemove_finUpdate_eq, finRemove_finUpdate_eq]
          have h0 : finUpdate xs k (homSmul L r x) k = homSmul L r x := by simp [finUpdate]
          have h1 : finUpdate xs k x k = x := by simp [finUpdate]
          rw [h0, h1]
          have hb : homBracket L (homSmul L r x) (finRemove k xs j') =
              homSmul L r (homBracket L x (finRemove k xs j')) := by
            cases x; simp only [homSmul, homBracket]; congr 1; exact L.bracket_smul_left _ _ _
          rw [hb, ← finCons_finUpdate_zero (homBracket L x (finRemove k xs j')),
              hf.2.1, finCons_finUpdate_zero]
        · rw [finRemove_finUpdate_ne xs i k hki, finRemove_finUpdate_ne xs i k hki]
          have hni : i ≠ k := fun h => hki h.symm
          have hix : finUpdate xs k (homSmul L r x) i = xs i := by simp [finUpdate, hni]
          have hix1 : finUpdate xs k x i = xs i := by simp [finUpdate, hni]
          rw [hix, hix1]
          by_cases hkj : finUnskip i k hki = j'
          · rw [hkj, finRemove_finUpdate_eq, finRemove_finUpdate_eq]
            have h0 : finUpdate (finRemove i xs) j' (homSmul L r x) j' = homSmul L r x := by simp [finUpdate]
            have h1 : finUpdate (finRemove i xs) j' x j' = x := by simp [finUpdate]
            rw [h0, h1]
            have hb : homBracket L (xs i) (homSmul L r x) = homSmul L r (homBracket L (xs i) x) := by
              cases x; simp only [homSmul, homBracket]; congr 1; exact L.bracket_smul_right _ _ _
            rw [hb, ← finCons_finUpdate_zero (homBracket L (xs i) x),
                hf.2.1, finCons_finUpdate_zero]
          · rw [finRemove_finUpdate_ne _ j' _ hkj, finRemove_finUpdate_ne _ j' _ hkj]
            have hnj : j' ≠ finUnskip i k hki := fun h => hkj h.symm
            have hj0 : finUpdate (finRemove i xs) (finUnskip i k hki) (homSmul L r x) j' = finRemove i xs j' := by
              simp [finUpdate, hnj]
            have hj1 : finUpdate (finRemove i xs) (finUnskip i k hki) x j' = finRemove i xs j' := by
              simp [finUpdate, hnj]
            rw [hj0, hj1, ← finCons_finUpdate_succ, hf.2.1, finCons_finUpdate_succ]
      · rw [if_neg hij, if_neg hij, mod_smul_zero]

/-! ### Section 3b: Super-alternating closure of `dAdjRaw`, `dTrivRaw`, and `dCERaw` -/

private lemma prefixPar_swapAdj_le {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) (m : Nat) (hma : m ≤ a) :
    prefixPar (finSwapAdj xs a ha) m = prefixPar xs m := by
  unfold prefixPar
  apply boolFinXor_congr; intro k
  by_cases hkm : k.val < m
  · have h1 : k.val ≠ a := by omega
    have h2 : k.val ≠ a + 1 := by omega
    simp only [hkm, ite_true, finSwapAdj, h1, h2, ite_false]
  · simp [hkm]

private lemma prefixPar_swapAdj_ge {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) (m : Nat) (ham : a + 2 ≤ m) :
    prefixPar (finSwapAdj xs a ha) m = prefixPar xs m := by
  cases n with
  | zero => omega
  | succ n' =>
    cases n' with
    | zero => omega
    | succ n'' =>
      unfold prefixPar
      have h1 := boolFinXor_split_at ⟨a, Nat.lt_of_succ_lt ha⟩
        (fun k : Fin (n'' + 2) => if k.val < m then (finSwapAdj xs a ha k).par else false)
      have h2 := boolFinXor_split_at ⟨a, Nat.lt_of_succ_lt ha⟩
        (fun k : Fin (n'' + 2) => if k.val < m then (xs k).par else false)
      rw [h1, h2]
      have ha_lt : a < m := by omega
      have ha1_lt : a + 1 < m := by omega
      have hs0 : (finSwapAdj xs a ha ⟨a, Nat.lt_of_succ_lt ha⟩).par = (xs ⟨a + 1, ha⟩).par := by
        simp [finSwapAdj]
      change xor (if a < m then (finSwapAdj xs a ha ⟨a, Nat.lt_of_succ_lt ha⟩).par else false) _ =
        xor (if a < m then (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par else false) _
      rw [if_pos ha_lt, if_pos ha_lt, hs0]
      have ha_lt' : a < n'' + 1 := Nat.lt_of_succ_lt_succ ha
      have h3 := boolFinXor_split_at ⟨a, ha_lt'⟩
        (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ (fun k : Fin (n'' + 2) => if k.val < m then (finSwapAdj xs a ha k).par else false))
      have h4 := boolFinXor_split_at ⟨a, ha_lt'⟩
        (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ (fun k : Fin (n'' + 2) => if k.val < m then (xs k).par else false))
      rw [h3, h4]
      have hsk : finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha_lt'⟩ = ⟨a + 1, ha⟩ :=
        Fin.ext (finSkip_val_ge _ _ (by omega))
      have hs1 : finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ (fun k : Fin (n'' + 2) => if k.val < m then (finSwapAdj xs a ha k).par else false) ⟨a, ha_lt'⟩ =
          (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par := by
        change (if (finSkip ⟨a, _⟩ ⟨a, _⟩).val < m then (finSwapAdj xs a ha (finSkip ⟨a, _⟩ ⟨a, _⟩)).par else false) = _
        rw [hsk]; change (if a + 1 < m then (finSwapAdj xs a ha ⟨a + 1, ha⟩).par else false) = _
        rw [if_pos ha1_lt]
        unfold finSwapAdj; rw [if_neg (show ¬ (a + 1 = a) by omega), if_pos rfl]
      have hs2 : finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ (fun k : Fin (n'' + 2) => if k.val < m then (xs k).par else false) ⟨a, ha_lt'⟩ =
          (xs ⟨a + 1, ha⟩).par := by
        change (if (finSkip ⟨a, _⟩ ⟨a, _⟩).val < m then (xs (finSkip ⟨a, _⟩ ⟨a, _⟩)).par else false) = _
        rw [hsk]; change (if a + 1 < m then (xs ⟨a + 1, ha⟩).par else false) = _
        rw [if_pos ha1_lt]
      rw [hs1, hs2]
      have hrem : boolFinXor (finRemove ⟨a, ha_lt'⟩ (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩
            (fun k : Fin (n'' + 2) => if k.val < m then (finSwapAdj xs a ha k).par else false))) =
          boolFinXor (finRemove ⟨a, ha_lt'⟩ (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩
            (fun k : Fin (n'' + 2) => if k.val < m then (xs k).par else false))) := by
        apply boolFinXor_congr; intro k
        change (if (finSkip ⟨a, _⟩ (finSkip ⟨a, _⟩ k)).val < m then (finSwapAdj xs a ha (finSkip ⟨a, _⟩ (finSkip ⟨a, _⟩ k))).par else false) =
          (if (finSkip ⟨a, _⟩ (finSkip ⟨a, _⟩ k)).val < m then (xs (finSkip ⟨a, _⟩ (finSkip ⟨a, _⟩ k))).par else false)
        have hne1 : (finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ (finSkip ⟨a, ha_lt'⟩ k)).val ≠ a := by
          by_cases hk : k.val < a
          · rw [finSkip_val_lt _ _ (by rw [finSkip_val_lt _ _ hk]; exact hk), finSkip_val_lt _ _ hk]; omega
          · have hge1 : (finSkip ⟨a, ha_lt'⟩ k).val = k.val + 1 := finSkip_val_ge _ _ hk
            have hge2 : ¬ ((finSkip ⟨a, ha_lt'⟩ k).val < a) := by omega
            rw [finSkip_val_ge _ _ hge2, hge1]; omega
        have hne2 : (finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ (finSkip ⟨a, ha_lt'⟩ k)).val ≠ a + 1 := by
          by_cases hk : k.val < a
          · rw [finSkip_val_lt _ _ (by rw [finSkip_val_lt _ _ hk]; exact hk), finSkip_val_lt _ _ hk]; omega
          · have hge1 : (finSkip ⟨a, ha_lt'⟩ k).val = k.val + 1 := finSkip_val_ge _ _ hk
            have hge2 : ¬ ((finSkip ⟨a, ha_lt'⟩ k).val < a) := by omega
            rw [finSkip_val_ge _ _ hge2, hge1]; omega
        unfold finSwapAdj; rw [if_neg hne1, if_neg hne2]
      rw [hrem]
      cases (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par <;> cases (xs ⟨a + 1, ha⟩).par <;>
        cases boolFinXor (finRemove ⟨a, ha_lt'⟩ (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩
          (fun k : Fin (n'' + 2) => if k.val < m then (xs k).par else false))) <;> rfl

private lemma prefixPar_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a < n) :
    prefixPar xs (a + 1) = xor (xs ⟨a, ha⟩).par (prefixPar xs a) := by
  cases n with
  | zero => omega
  | succ n' =>
    unfold prefixPar
    rw [boolFinXor_split_at ⟨a, ha⟩ (fun k : Fin (n' + 1) => if k.val < a + 1 then (xs k).par else false),
        boolFinXor_split_at ⟨a, ha⟩ (fun k : Fin (n' + 1) => if k.val < a then (xs k).par else false)]
    have hlt : a < a + 1 := Nat.lt_succ_self a
    have hnlt : ¬ (a < a) := Nat.lt_irrefl a
    change xor (if a < a + 1 then (xs ⟨a, ha⟩).par else false) _ =
      xor (xs ⟨a, ha⟩).par (xor (if a < a then (xs ⟨a, ha⟩).par else false) _)
    rw [if_pos hlt, if_neg hnlt]
    have hrem : boolFinXor (finRemove ⟨a, ha⟩ (fun k : Fin (n' + 1) => if k.val < a + 1 then (xs k).par else false)) =
        boolFinXor (finRemove ⟨a, ha⟩ (fun k : Fin (n' + 1) => if k.val < a then (xs k).par else false)) := by
      apply boolFinXor_congr; intro k
      change (if (finSkip ⟨a, ha⟩ k).val < a + 1 then (xs (finSkip ⟨a, ha⟩ k)).par else false) =
        (if (finSkip ⟨a, ha⟩ k).val < a then (xs (finSkip ⟨a, ha⟩ k)).par else false)
      by_cases hk : k.val < a
      · rw [finSkip_val_lt _ _ hk, if_pos (Nat.lt_trans hk (Nat.lt_succ_self a)), if_pos hk]
      · rw [finSkip_val_ge _ _ hk, if_neg (by omega), if_neg (by omega)]
    rw [hrem]
    cases (xs ⟨a, ha⟩).par <;> cases boolFinXor (finRemove ⟨a, ha⟩ (fun k : Fin (n' + 1) => if k.val < a then (xs k).par else false)) <;> rfl

private lemma pullSignBool_swapAdj_eq_a {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) :
    pullSignBool (finSwapAdj xs a ha) ⟨a, Nat.lt_of_succ_lt ha⟩ =
      xor (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
        (pullSignBool xs ⟨a + 1, ha⟩) := by
  unfold pullSignBool
  have hs0 : finSwapAdj xs a ha ⟨a, Nat.lt_of_succ_lt ha⟩ = xs ⟨a + 1, ha⟩ := by simp [finSwapAdj]
  rw [hs0, prefixPar_swapAdj_le xs a ha a (Nat.le_refl a), prefixPar_succ xs a (Nat.lt_of_succ_lt ha)]
  change xor (a % 2 == 1) ((xs ⟨a + 1, ha⟩).par && prefixPar xs a) =
    xor (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
      (xor ((a + 1) % 2 == 1) ((xs ⟨a + 1, ha⟩).par && xor (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par (prefixPar xs a)))
  rw [nat_succ_mod2 a]
  cases (a % 2 == 1) <;> cases (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par <;>
    cases (xs ⟨a + 1, ha⟩).par <;> cases prefixPar xs a <;> rfl

private lemma pullSignBool_swapAdj_eq_a1 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) :
    pullSignBool (finSwapAdj xs a ha) ⟨a + 1, ha⟩ =
      xor (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
        (pullSignBool xs ⟨a, Nat.lt_of_succ_lt ha⟩) := by
  unfold pullSignBool
  have hs1 : finSwapAdj xs a ha ⟨a + 1, ha⟩ = xs ⟨a, Nat.lt_of_succ_lt ha⟩ := by
    unfold finSwapAdj; rw [if_neg (show ¬ (a + 1 = a) by omega), if_pos rfl]
  have hs0 : finSwapAdj xs a ha ⟨a, Nat.lt_of_succ_lt ha⟩ = xs ⟨a + 1, ha⟩ := by simp [finSwapAdj]
  rw [hs1, prefixPar_succ (finSwapAdj xs a ha) a (Nat.lt_of_succ_lt ha),
      hs0, prefixPar_swapAdj_le xs a ha a (Nat.le_refl a)]
  change xor ((a + 1) % 2 == 1) ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && xor (xs ⟨a + 1, ha⟩).par (prefixPar xs a)) =
    xor (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
      (xor (a % 2 == 1) ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && prefixPar xs a))
  rw [nat_succ_mod2 a]
  cases (a % 2 == 1) <;> cases (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par <;>
    cases (xs ⟨a + 1, ha⟩).par <;> cases prefixPar xs a <;> rfl

private lemma pullSignBool_swapAdj_ne {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) (i : Fin n)
    (h1 : i.val ≠ a) (h2 : i.val ≠ a + 1) :
    pullSignBool (finSwapAdj xs a ha) i = pullSignBool xs i := by
  unfold pullSignBool
  have hsi : finSwapAdj xs a ha i = xs i := by unfold finSwapAdj; rw [if_neg h1, if_neg h2]
  rw [hsi]
  by_cases hlt : i.val < a
  · rw [prefixPar_swapAdj_le xs a ha i.val (Nat.le_of_lt hlt)]
  · rw [prefixPar_swapAdj_ge xs a ha i.val (by omega)]

private lemma finRemove_swapAdj_eq_a {α : Type} {n : Nat}
    (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1) :
    finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ (finSwapAdj xs a ha) = finRemove ⟨a + 1, ha⟩ xs := by
  funext k
  change finSwapAdj xs a ha (finSkip ⟨a, _⟩ k) = xs (finSkip ⟨a + 1, ha⟩ k)
  by_cases hk : k.val < a
  · have h1 : (finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ k).val = k.val := finSkip_val_lt _ _ hk
    have h2 : finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ k = finSkip ⟨a + 1, ha⟩ k :=
      Fin.ext (h1.trans (finSkip_val_lt ⟨a + 1, ha⟩ k (Nat.lt_trans hk (Nat.lt_succ_self a))).symm)
    unfold finSwapAdj; rw [if_neg (by omega), if_neg (by omega), h2]
  · have h1 : (finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ k).val = k.val + 1 := finSkip_val_ge _ _ hk
    by_cases hka : k.val = a
    · have h1' : (finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ k).val = a + 1 := by omega
      unfold finSwapAdj; rw [if_neg (by omega), if_pos h1']
      congr 1; apply Fin.ext
      rw [finSkip_val_lt ⟨a + 1, ha⟩ k (show k.val < a + 1 by omega)]; exact hka.symm
    · unfold finSwapAdj; rw [if_neg (by omega), if_neg (by omega)]
      congr 1; apply Fin.ext
      rw [h1, finSkip_val_ge ⟨a + 1, ha⟩ k (show ¬ (k.val < a + 1) by omega)]

private lemma finRemove_swapAdj_eq_a1 {α : Type} {n : Nat}
    (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1) :
    finRemove ⟨a + 1, ha⟩ (finSwapAdj xs a ha) = finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ xs := by
  funext k
  change finSwapAdj xs a ha (finSkip ⟨a + 1, ha⟩ k) = xs (finSkip ⟨a, _⟩ k)
  by_cases hk : k.val < a
  · have h1 : (finSkip ⟨a + 1, ha⟩ k).val = k.val := finSkip_val_lt _ _ (Nat.lt_trans hk (Nat.lt_succ_self a))
    have h2 : finSkip ⟨a + 1, ha⟩ k = finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ k :=
      Fin.ext (h1.trans (finSkip_val_lt ⟨a, Nat.lt_of_succ_lt ha⟩ k hk).symm)
    unfold finSwapAdj; rw [if_neg (by omega), if_neg (by omega), h2]
  · by_cases hka : k.val = a
    · have h1 : (finSkip ⟨a + 1, ha⟩ k).val = a := by
        rw [finSkip_val_lt ⟨a + 1, ha⟩ k (show k.val < a + 1 by omega)]; exact hka
      unfold finSwapAdj; rw [if_pos h1]
      congr 1; apply Fin.ext
      rw [finSkip_val_ge ⟨a, Nat.lt_of_succ_lt ha⟩ k hk]; change a + 1 = k.val + 1; omega
    · have h1 : (finSkip ⟨a + 1, ha⟩ k).val = k.val + 1 := finSkip_val_ge _ _ (show ¬ (k.val < a + 1) by omega)
      unfold finSwapAdj; rw [if_neg (by omega), if_neg (by omega)]
      congr 1; apply Fin.ext
      rw [h1, finSkip_val_ge ⟨a, Nat.lt_of_succ_lt ha⟩ k hk]

private lemma finRemove_swapAdj_lt {α : Type} {n : Nat}
    (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1) (i : Fin (n + 1)) (hia : i.val < a) :
    finRemove i (finSwapAdj xs a ha) = finSwapAdj (finRemove i xs) (a - 1) (by omega) := by
  funext k
  change finSwapAdj xs a ha (finSkip i k) = finSwapAdj (finRemove i xs) (a - 1) (by omega) k
  by_cases hk : k.val < i.val
  · have hs : (finSkip i k).val = k.val := finSkip_val_lt i k hk
    unfold finSwapAdj
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · have hs : (finSkip i k).val = k.val + 1 := finSkip_val_ge i k hk
    by_cases hka : k.val = a - 1
    · unfold finSwapAdj
      rw [if_pos (by omega), if_pos hka]
      change xs ⟨a + 1, ha⟩ = xs (finSkip i ⟨a - 1 + 1, by omega⟩)
      congr 1; apply Fin.ext
      rw [finSkip_val_ge i ⟨a - 1 + 1, by omega⟩ (by change ¬ (a - 1 + 1 < i.val); omega)]
      change a + 1 = a - 1 + 1 + 1; omega
    · by_cases hka1 : k.val = a
      · unfold finSwapAdj
        rw [if_neg (by omega), if_pos (by omega), if_neg hka, if_pos (by omega)]
        change xs ⟨a, Nat.lt_of_succ_lt ha⟩ = xs (finSkip i ⟨a - 1, by omega⟩)
        congr 1; apply Fin.ext
        rw [finSkip_val_ge i ⟨a - 1, by omega⟩ (by change ¬ (a - 1 < i.val); omega)]
        change a = a - 1 + 1; omega
      · unfold finSwapAdj
        rw [if_neg (by omega), if_neg (by omega), if_neg hka, if_neg (by omega)]; rfl

private lemma finRemove_swapAdj_gt {α : Type} {n : Nat}
    (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1) (i : Fin (n + 1)) (hai : a + 1 < i.val) :
    finRemove i (finSwapAdj xs a ha) = finSwapAdj (finRemove i xs) a (by omega) := by
  funext k
  change finSwapAdj xs a ha (finSkip i k) = finSwapAdj (finRemove i xs) a (by omega) k
  by_cases hka : k.val = a
  · have hs : (finSkip i k).val = a := by rw [finSkip_val_lt i k (by omega)]; exact hka
    unfold finSwapAdj
    rw [if_pos hs, if_pos hka]
    change xs ⟨a + 1, ha⟩ = xs (finSkip i ⟨a + 1, by omega⟩)
    congr 1; apply Fin.ext
    rw [finSkip_val_lt i ⟨a + 1, by omega⟩ hai]
  · by_cases hka1 : k.val = a + 1
    · have hs : (finSkip i k).val = a + 1 := by rw [finSkip_val_lt i k (by omega)]; exact hka1
      unfold finSwapAdj
      rw [if_neg (by omega), if_pos hs, if_neg hka, if_pos hka1]
      change xs ⟨a, Nat.lt_of_succ_lt ha⟩ = xs (finSkip i ⟨a, by omega⟩)
      congr 1; apply Fin.ext
      rw [finSkip_val_lt i ⟨a, by omega⟩ (show a < i.val by omega)]
    · by_cases hk : k.val < i.val
      · have hs : (finSkip i k).val = k.val := finSkip_val_lt i k hk
        unfold finSwapAdj
        rw [if_neg (by omega), if_neg (by omega), if_neg hka, if_neg hka1]; rfl
      · have hs : (finSkip i k).val = k.val + 1 := finSkip_val_ge i k hk
        unfold finSwapAdj
        rw [if_neg (by omega), if_neg (by omega), if_neg hka, if_neg hka1]; rfl

private lemma dAdjRaw_swapAdj {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier)
    (hf : IsSuperAltMultilinear L L.mod f)
    (xs : Fin (n + 1) → HomInput L) (a : Nat) (ha : a + 1 < n + 1) :
    dAdjRaw L f (finSwapAdj xs a ha) =
      signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
        (dAdjRaw L f xs) := by
  unfold dAdjRaw
  rw [← modFinSum_signSmul]
  rw [← modFinSum_swapAdj L.mod (fun k => signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par)) (signSmul L.mod (pullSignBool xs k) (L.bracket (xs k).val (f (finRemove k xs))))) a ha]
  apply modFinSum_congr L.mod; intro i
  by_cases hia : i.val = a
  · have hi : i = ⟨a, Nat.lt_of_succ_lt ha⟩ := Fin.ext hia
    subst hi
    have hsw : finSwapAdj (fun k => signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
        (signSmul L.mod (pullSignBool xs k) (L.bracket (xs k).val (f (finRemove k xs))))) a ha ⟨a, Nat.lt_of_succ_lt ha⟩ =
        signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
          (signSmul L.mod (pullSignBool xs ⟨a + 1, ha⟩) (L.bracket (xs ⟨a + 1, ha⟩).val (f (finRemove ⟨a + 1, ha⟩ xs)))) := by
      simp [finSwapAdj]
    rw [hsw, signSmul_xor, pullSignBool_swapAdj_eq_a, finRemove_swapAdj_eq_a]
    have hx : finSwapAdj xs a ha ⟨a, Nat.lt_of_succ_lt ha⟩ = xs ⟨a + 1, ha⟩ := by simp [finSwapAdj]
    rw [hx]
  · by_cases hia1 : i.val = a + 1
    · have hi : i = ⟨a + 1, ha⟩ := Fin.ext hia1
      subst hi
      have hsw : finSwapAdj (fun k => signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
          (signSmul L.mod (pullSignBool xs k) (L.bracket (xs k).val (f (finRemove k xs))))) a ha ⟨a + 1, ha⟩ =
          signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
            (signSmul L.mod (pullSignBool xs ⟨a, Nat.lt_of_succ_lt ha⟩) (L.bracket (xs ⟨a, Nat.lt_of_succ_lt ha⟩).val (f (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ xs)))) := by
        unfold finSwapAdj; rw [if_neg (show ¬ (a + 1 = a) by omega), if_pos rfl]
      rw [hsw, signSmul_xor, pullSignBool_swapAdj_eq_a1, finRemove_swapAdj_eq_a1]
      have hx : finSwapAdj xs a ha ⟨a + 1, ha⟩ = xs ⟨a, Nat.lt_of_succ_lt ha⟩ := by
        unfold finSwapAdj; rw [if_neg (show ¬ (a + 1 = a) by omega), if_pos rfl]
      rw [hx]
    · have hsw : finSwapAdj (fun k => signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
          (signSmul L.mod (pullSignBool xs k) (L.bracket (xs k).val (f (finRemove k xs))))) a ha i =
          signSmul L.mod (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
            (signSmul L.mod (pullSignBool xs i) (L.bracket (xs i).val (f (finRemove i xs)))) := by
        unfold finSwapAdj; rw [if_neg hia, if_neg hia1]
      have hx : finSwapAdj xs a ha i = xs i := by unfold finSwapAdj; rw [if_neg hia, if_neg hia1]
      rw [hsw, hx, pullSignBool_swapAdj_ne xs a ha i hia hia1]
      by_cases hlt : i.val < a
      · rw [finRemove_swapAdj_lt xs a ha i hlt, hf.2.2]
        have hp1 : (finRemove i xs ⟨a - 1, by omega⟩).par = (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par := by
          change (xs (finSkip i ⟨a - 1, by omega⟩)).par = _
          congr 2; apply Fin.ext
          rw [finSkip_val_ge i ⟨a - 1, by omega⟩ (by change ¬ (a - 1 < i.val); omega)]
          change a - 1 + 1 = a; omega
        have hp2 : (finRemove i xs ⟨a - 1 + 1, by omega⟩).par = (xs ⟨a + 1, ha⟩).par := by
          change (xs (finSkip i ⟨a - 1 + 1, by omega⟩)).par = _
          congr 2; apply Fin.ext
          rw [finSkip_val_ge i ⟨a - 1 + 1, by omega⟩ (by change ¬ (a - 1 + 1 < i.val); omega)]
          change a - 1 + 1 + 1 = a + 1; omega
        rw [hp1, hp2, bracket_signSmul_right, signSmul_xor, signSmul_xor, Bool.xor_comm]
      · have hgt : a + 1 < i.val := by omega
        rw [finRemove_swapAdj_gt xs a ha i hgt, hf.2.2]
        have hp1 : (finRemove i xs ⟨a, by omega⟩).par = (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par := by
          change (xs (finSkip i ⟨a, by omega⟩)).par = _
          congr 2; apply Fin.ext; exact finSkip_val_lt i ⟨a, by omega⟩ (show a < i.val by omega)
        have hp2 : (finRemove i xs ⟨a + 1, by omega⟩).par = (xs ⟨a + 1, ha⟩).par := by
          change (xs (finSkip i ⟨a + 1, by omega⟩)).par = _
          congr 2; apply Fin.ext; exact finSkip_val_lt i ⟨a + 1, by omega⟩ hgt
        rw [hp1, hp2, bracket_signSmul_right, signSmul_xor, signSmul_xor, Bool.xor_comm]

private lemma finCons_swapAdj_succ {α : Type} {n : Nat} (x : α) (xs : Fin n → α)
    (a : Nat) (ha : a + 1 < n) :
    finCons x (finSwapAdj xs a ha) = finSwapAdj (finCons x xs) (a + 1) (Nat.succ_lt_succ ha) := by
  funext k; cases k using Fin.cases with
  | zero =>
    change x = finSwapAdj (finCons x xs) (a + 1) (Nat.succ_lt_succ ha) ⟨0, _⟩
    unfold finSwapAdj; rw [if_neg (Nat.zero_ne_add_one a), if_neg (Nat.zero_ne_add_one (a + 1))]; rfl
  | succ k' =>
    change finSwapAdj xs a ha k' = finSwapAdj (finCons x xs) (a + 1) (Nat.succ_lt_succ ha) k'.succ
    unfold finSwapAdj; simp only [Fin.val_succ]
    by_cases h1 : k'.val = a
    · rw [if_pos h1, if_pos (show k'.val + 1 = a + 1 by omega)]; rfl
    · rw [if_neg h1, if_neg (show k'.val + 1 ≠ a + 1 by omega)]
      by_cases h2 : k'.val = a + 1
      · rw [if_pos h2, if_pos (show k'.val + 1 = a + 1 + 1 by omega)]; rfl
      · rw [if_neg h2, if_neg (show k'.val + 1 ≠ a + 1 + 1 by omega)]; rfl

private lemma homBracket_skew {R : CommRingData} (L : PosGradedLieSuperAlg R)
    (x y : HomInput L) :
    homBracket L y x =
      { deg := (homBracket L x y).deg
        deg_pos := (homBracket L x y).deg_pos
        par := (homBracket L x y).par
        val := signSmul L.mod (xor true (x.par && y.par)) (homBracket L x y).val
        is_hom := by
          cases h : xor true (x.par && y.par)
          · exact (homBracket L x y).is_hom
          · exact L.hom_neg _ _ _ (homBracket L x y).is_hom } := by
  have hd : y.deg + x.deg = x.deg + y.deg := Nat.add_comm y.deg x.deg
  have hp : xor y.par x.par = xor x.par y.par := Bool.xor_comm y.par x.par
  have hv : L.bracket y.val x.val = signSmul L.mod (xor true (x.par && y.par)) (L.bracket x.val y.val) := by
    rw [L.bracket_skew y.deg x.deg y.par x.par y.val x.val y.is_hom x.is_hom, Bool.and_comm]
  cases h : homBracket L y x
  simp only [homBracket] at h
  cases h
  congr 1

private lemma superAlt_signSmul_zero {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R)
    {n : Nat} (f : (Fin (n + 1) → HomInput L) → M.Carrier)
    (hf : IsSuperAltMultilinear L M f) (b : Bool) (x : HomInput L) (xs : Fin n → HomInput L)
    (h_hom : L.IsHom x.deg x.par (signSmul L.mod b x.val)) :
    f (finCons { deg := x.deg, deg_pos := x.deg_pos, par := x.par,
                 val := signSmul L.mod b x.val, is_hom := h_hom } xs) =
      signSmul M b (f (finCons x xs)) := by
  cases b
  · rfl
  · have h0 : f (finCons { deg := x.deg, deg_pos := x.deg_pos, par := x.par,
                           val := L.mod.zero, is_hom := L.hom_zero _ _ } xs) = M.zero := by
      have hz : ({ deg := x.deg, deg_pos := x.deg_pos, par := x.par,
                   val := L.mod.zero, is_hom := L.hom_zero _ _ } : HomInput L) = homSmul L R.zero x := by
        simp only [homSmul]; congr 1; exact (mod_zero_smul L.mod x.val).symm
      rw [hz, ← finCons_finUpdate_zero x (homSmul L R.zero x) xs, hf.2.1, finCons_finUpdate_zero, mod_zero_smul]
    apply mod_neg_eq_of_add_eq_zero M
    let negx : HomInput L := { deg := x.deg, deg_pos := x.deg_pos, par := x.par,
                               val := L.mod.neg x.val, is_hom := h_hom }
    have hadd : homAdd L x negx rfl rfl =
        { deg := x.deg, deg_pos := x.deg_pos, par := x.par,
          val := L.mod.zero, is_hom := L.hom_zero _ _ } := by
      simp only [homAdd, negx]; congr 1; exact L.mod.add_neg x.val
    have h1 := hf.1 (finCons x xs) ⟨0, Nat.zero_lt_succ n⟩ x negx rfl rfl
    rw [finCons_finUpdate_zero, finCons_finUpdate_zero, finCons_finUpdate_zero, hadd, h0] at h1
    exact h1.symm

private lemma dTrivRaw_swapAdj {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f : (Fin n → HomInput L) → M.Carrier)
    (hf : IsSuperAltMultilinear L M f)
    (xs : Fin (n + 1) → HomInput L) (a : Nat) (ha : a + 1 < n + 1) :
    dTrivRaw L M f (finSwapAdj xs a ha) =
      signSmul M (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par))
        (dTrivRaw L M f xs) := by
  cases n with
  | zero => exact (signSmul_zero M _).symm
  | succ m =>
    let sgn := xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par)
    let T : (Fin (m + 2) → HomInput L) → Fin (m + 2) → Fin (m + 1) → M.Carrier :=
      fun ys i j' =>
        if i.val ≤ j'.val then
          signSmul M (pullPairSignBool ys i j')
            (f (finCons (homBracket L (ys i) (finRemove i ys j')) (finRemove j' (finRemove i ys))))
        else M.zero
    have ha' : a < m + 1 := Nat.lt_of_succ_lt_succ ha
    -- Split any double sum of T ys into the single pair (a, a) plus the rest
    have hsplit_T : ∀ ys, modFinSum M (fun i => modFinSum M (fun j' => T ys i j')) =
        M.add (T ys ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩)
          (modFinSum M (fun i => modFinSum M (fun j' =>
            if i.val = a ∧ j'.val = a then M.zero else T ys i j'))) := by
      intro ys
      have h1 : modFinSum M (fun i => modFinSum M (fun j' => T ys i j')) =
          M.add
            (modFinSum M (fun i => modFinSum M (fun j' =>
              if i.val = a ∧ j'.val = a then T ys i j' else M.zero)))
            (modFinSum M (fun i => modFinSum M (fun j' =>
              if i.val = a ∧ j'.val = a then M.zero else T ys i j'))) := by
        rw [← modFinSum_add]
        apply modFinSum_congr M; intro i
        rw [← modFinSum_add]
        apply modFinSum_congr M; intro j'
        by_cases h : i.val = a ∧ j'.val = a
        · rw [if_pos h, if_pos h, mod_add_zero]
        · rw [if_neg h, if_neg h, M.zero_add]
      rw [h1]; congr 1
      have h2 : modFinSum M (fun i : Fin (m + 2) => modFinSum M (fun j' : Fin (m + 1) =>
            if i.val = a ∧ j'.val = a then T ys i j' else M.zero)) =
          modFinSum M (fun i : Fin (m + 2) =>
            if i = ⟨a, Nat.lt_of_succ_lt ha⟩ then T ys ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ else M.zero) := by
        apply modFinSum_congr M; intro i
        by_cases hi : i = ⟨a, Nat.lt_of_succ_lt ha⟩
        · subst hi; rw [if_pos rfl]
          refine (modFinSum_congr M (fun j' => by
            by_cases hj : j' = ⟨a, ha'⟩
            · subst hj; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
            · have hne : j'.val ≠ a := fun h => hj (Fin.ext h)
              rw [if_neg (fun hc => hne hc.2), if_neg hj])).trans (modFinSum_single M ⟨a, ha'⟩ _)
        · rw [if_neg hi]
          have hne : i.val ≠ a := fun h => hi (Fin.ext h)
          exact (modFinSum_congr M (fun j' => if_neg (fun hc => hne hc.1))).trans (modFinSum_zero M (m + 1))
      rw [h2, modFinSum_single]
    simp only [dTrivRaw]
    rw [signSmul_neg]
    congr 1
    change modFinSum M (fun i => modFinSum M (fun j' => T (finSwapAdj xs a ha) i j')) =
      signSmul M sgn (modFinSum M (fun i => modFinSum M (fun j' => T xs i j')))
    rw [hsplit_T (finSwapAdj xs a ha), hsplit_T xs, signSmul_add]
    congr 1
    · -- Single pair (a, a), representing {a, a+1}
      change (if a ≤ a then signSmul M (pullPairSignBool (finSwapAdj xs a ha) ⟨a, _⟩ ⟨a, ha'⟩)
        (f (finCons (homBracket L (finSwapAdj xs a ha ⟨a, _⟩) (finRemove ⟨a, _⟩ (finSwapAdj xs a ha) ⟨a, ha'⟩))
          (finRemove ⟨a, ha'⟩ (finRemove ⟨a, _⟩ (finSwapAdj xs a ha))))) else M.zero) =
        signSmul M sgn (if a ≤ a then signSmul M (pullPairSignBool xs ⟨a, _⟩ ⟨a, ha'⟩)
          (f (finCons (homBracket L (xs ⟨a, _⟩) (finRemove ⟨a, _⟩ xs ⟨a, ha'⟩))
            (finRemove ⟨a, ha'⟩ (finRemove ⟨a, _⟩ xs)))) else M.zero)
      rw [if_pos (Nat.le_refl a), if_pos (Nat.le_refl a)]
      have hx0 : finSwapAdj xs a ha ⟨a, Nat.lt_of_succ_lt ha⟩ = xs ⟨a + 1, ha⟩ := by simp [finSwapAdj]
      have hx1 : finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ (finSwapAdj xs a ha) ⟨a, ha'⟩ = xs ⟨a, Nat.lt_of_succ_lt ha⟩ := by
        rw [finRemove_swapAdj_eq_a]; change xs (finSkip ⟨a + 1, ha⟩ ⟨a, ha'⟩) = _
        congr 1; exact Fin.ext (finSkip_val_lt ⟨a + 1, ha⟩ ⟨a, ha'⟩ (Nat.lt_succ_self a))
      have hx1' : finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ xs ⟨a, ha'⟩ = xs ⟨a + 1, ha⟩ := by
        change xs (finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩) = _
        congr 1; exact Fin.ext (finSkip_val_ge ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ (Nat.lt_irrefl a))
      have hrem : finRemove ⟨a, ha'⟩ (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ (finSwapAdj xs a ha)) =
          finRemove ⟨a, ha'⟩ (finRemove ⟨a, Nat.lt_of_succ_lt ha⟩ xs) := by
        rw [finRemove_swapAdj_eq_a]
        have hsk : finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ = ⟨a + 1, ha⟩ :=
          Fin.ext (finSkip_val_ge _ _ (Nat.lt_irrefl a))
        rw [← hsk]
        exact (finRemove_finRemove_le xs ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ (Nat.le_refl a)).symm
      have hp : pullPairSignBool (finSwapAdj xs a ha) ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ =
          pullPairSignBool xs ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ := by
        unfold pullPairSignBool
        rw [pullSignBool_swapAdj_eq_a, finRemove_swapAdj_eq_a]
        have hfl := pullPairSignBool_flip xs ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ (Nat.le_refl a)
        have hsk : finSkip ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a, ha'⟩ = ⟨a + 1, ha⟩ :=
          Fin.ext (finSkip_val_ge _ _ (Nat.lt_irrefl a))
        rw [hsk] at hfl
        unfold pullPairSignBool at hfl
        rw [hfl]
        cases (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par <;> cases (xs ⟨a + 1, ha⟩).par <;>
          cases pullSignBool xs ⟨a + 1, ha⟩ <;> cases pullSignBool (finRemove ⟨a + 1, ha⟩ xs) ⟨a, ha'⟩ <;> rfl
      rw [hx0, hx1, hx1', hrem, hp, homBracket_skew]
      rw [superAlt_signSmul_zero L M f hf (xor true ((xs ⟨a, Nat.lt_of_succ_lt ha⟩).par && (xs ⟨a + 1, ha⟩).par)) (homBracket L (xs ⟨a, Nat.lt_of_succ_lt ha⟩) (xs ⟨a + 1, ha⟩))]
      rw [signSmul_xor, signSmul_xor, Bool.xor_comm]
    · -- Remaining pairs (i, j') ≠ (a, a)
      rw [← modFinSum_signSmul]
      rw [← modFinSum_swapAdj M (fun k => signSmul M sgn (modFinSum M (fun j' => if k.val = a ∧ j'.val = a then M.zero else T xs k j'))) a ha]
      apply modFinSum_congr M; intro i
      have hsw : ∀ (g : Fin (m + 2) → M.Carrier),
          finSwapAdj (fun k => signSmul M sgn (g k)) a ha i = signSmul M sgn (finSwapAdj g a ha i) := by
        intro g; unfold finSwapAdj; by_cases h1 : i.val = a
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]; by_cases h2 : i.val = a + 1 <;> simp [h2]
      rw [hsw]
      by_cases hia : i.val = a
      · have hi : i = ⟨a, Nat.lt_of_succ_lt ha⟩ := Fin.ext hia
        subst hi
        have hsw0 : finSwapAdj (fun k : Fin (m + 2) => modFinSum M (fun j' : Fin (m + 1) =>
              if k.val = a ∧ j'.val = a then M.zero else T xs k j')) a ha ⟨a, Nat.lt_of_succ_lt ha⟩ =
            modFinSum M (fun j' : Fin (m + 1) =>
              if a + 1 = a ∧ j'.val = a then M.zero else T xs ⟨a + 1, ha⟩ j') := by simp [finSwapAdj]
        rw [hsw0, ← modFinSum_signSmul]
        apply modFinSum_congr M; intro j'
        have hne : ¬ (a + 1 = a ∧ j'.val = a) := fun h => by omega
        rw [if_neg hne]
        by_cases hja : j'.val = a
        · rw [if_pos ⟨rfl, hja⟩]
          have hle : ¬ (a + 1 ≤ j'.val) := by omega
          simp only [T, if_neg hle, signSmul_zero]
        · rw [if_neg (fun h => hja h.2)]
          by_cases hle : a + 1 ≤ j'.val
          · have hle' : a ≤ j'.val := by omega
            simp only [T, if_pos hle', if_pos hle]
            have hx0 : finSwapAdj xs a ha ⟨a, Nat.lt_of_succ_lt ha⟩ = xs ⟨a + 1, ha⟩ := by simp [finSwapAdj]
            rw [hx0, finRemove_swapAdj_eq_a]
            unfold pullPairSignBool
            rw [pullSignBool_swapAdj_eq_a, finRemove_swapAdj_eq_a, signSmul_xor, Bool.xor_assoc]
          · have hle' : ¬ (a ≤ j'.val) := by omega
            simp only [T, if_neg hle', if_neg hle, signSmul_zero]
      · by_cases hia1 : i.val = a + 1
        · have hi : i = ⟨a + 1, ha⟩ := Fin.ext hia1
          subst hi
          have hsw1 : finSwapAdj (fun k : Fin (m + 2) => modFinSum M (fun j' : Fin (m + 1) =>
                if k.val = a ∧ j'.val = a then M.zero else T xs k j')) a ha ⟨a + 1, ha⟩ =
              modFinSum M (fun j' : Fin (m + 1) =>
                if a = a ∧ j'.val = a then M.zero else T xs ⟨a, Nat.lt_of_succ_lt ha⟩ j') := by
            unfold finSwapAdj; rw [if_neg (show ¬ (a + 1 = a) by omega), if_pos rfl]
          rw [hsw1, ← modFinSum_signSmul]
          apply modFinSum_congr M; intro j'
          have hne : ¬ (a + 1 = a ∧ j'.val = a) := fun h => by omega
          rw [if_neg hne]
          by_cases hja : j'.val = a
          · rw [if_pos ⟨rfl, hja⟩]
            have hle : ¬ (a + 1 ≤ j'.val) := by omega
            simp only [T, if_neg hle, signSmul_zero]
          · rw [if_neg (fun h => hja h.2)]
            by_cases hle : a + 1 ≤ j'.val
            · have hle' : a ≤ j'.val := by omega
              simp only [T, if_pos hle, if_pos hle']
              have hx1 : finSwapAdj xs a ha ⟨a + 1, ha⟩ = xs ⟨a, Nat.lt_of_succ_lt ha⟩ := by
                unfold finSwapAdj; rw [if_neg (show ¬ (a + 1 = a) by omega), if_pos rfl]
              rw [hx1, finRemove_swapAdj_eq_a1]
              unfold pullPairSignBool
              rw [pullSignBool_swapAdj_eq_a1, finRemove_swapAdj_eq_a1, signSmul_xor, Bool.xor_assoc]
            · have hle' : ¬ (a ≤ j'.val) := by omega
              simp only [T, if_neg hle, if_neg hle', signSmul_zero]
        · have hswi : finSwapAdj (fun k : Fin (m + 2) => modFinSum M (fun j' : Fin (m + 1) =>
                if k.val = a ∧ j'.val = a then M.zero else T xs k j')) a ha i =
              modFinSum M (fun j' : Fin (m + 1) =>
                if i.val = a ∧ j'.val = a then M.zero else T xs i j') := by
            unfold finSwapAdj; rw [if_neg hia, if_neg hia1]
          rw [hswi, ← modFinSum_signSmul]
          have hxi : finSwapAdj xs a ha i = xs i := by unfold finSwapAdj; rw [if_neg hia, if_neg hia1]
          have hpi : pullSignBool (finSwapAdj xs a ha) i = pullSignBool xs i :=
            pullSignBool_swapAdj_ne xs a ha i hia hia1
          by_cases hlt : i.val < a
          · -- i < a: swap j' at a - 1 ↔ a
            have ha_sub : (a - 1) + 1 < m + 1 := by omega
            rw [← modFinSum_swapAdj M (fun k' => signSmul M sgn (if i.val = a ∧ k'.val = a then M.zero else T xs i k')) (a - 1) ha_sub]
            apply modFinSum_congr M; intro j'
            rw [if_neg (fun h => hia h.1)]
            have hrem_i := finRemove_swapAdj_lt xs a ha i hlt
            have hp_a : (finRemove i xs ⟨a - 1, by omega⟩).par = (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par := by
              change (xs (finSkip i ⟨a - 1, by omega⟩)).par = _
              congr 2; apply Fin.ext
              rw [finSkip_val_ge i ⟨a - 1, by omega⟩ (by change ¬ (a - 1 < i.val); omega)]
              change a - 1 + 1 = a; omega
            have hp_a1 : (finRemove i xs ⟨a - 1 + 1, ha_sub⟩).par = (xs ⟨a + 1, ha⟩).par := by
              change (xs (finSkip i ⟨a - 1 + 1, ha_sub⟩)).par = _
              congr 2; apply Fin.ext
              rw [finSkip_val_ge i ⟨a - 1 + 1, ha_sub⟩ (by change ¬ (a - 1 + 1 < i.val); omega)]
              change a - 1 + 1 + 1 = a + 1; omega
            have hsgn_eq : xor true ((finRemove i xs ⟨a - 1, by omega⟩).par && (finRemove i xs ⟨a - 1 + 1, ha_sub⟩).par) = sgn := by
              rw [hp_a, hp_a1]
            by_cases hj1 : j'.val = a - 1
            · have hj : j' = ⟨a - 1, by omega⟩ := Fin.ext hj1
              rw [hj]
              have hswj : finSwapAdj (fun k' : Fin (m + 1) => signSmul M sgn (if i.val = a ∧ k'.val = a then M.zero else T xs i k')) (a - 1) ha_sub ⟨a - 1, by omega⟩ =
                  signSmul M sgn (T xs i ⟨a - 1 + 1, ha_sub⟩) := by
                simp only [finSwapAdj, ite_true, hia, false_and, ite_false]
              rw [hswj]
              have hle1 : i.val ≤ a - 1 := by omega
              have hle2 : i.val ≤ a - 1 + 1 := by omega
              simp only [T, if_pos hle1, if_pos hle2, hxi]
              unfold pullPairSignBool
              rw [hpi, hrem_i, pullSignBool_swapAdj_eq_a, finRemove_swapAdj_eq_a, hsgn_eq]
              have hxj : finSwapAdj (finRemove i xs) (a - 1) ha_sub ⟨a - 1, by omega⟩ =
                  finRemove i xs ⟨a - 1 + 1, ha_sub⟩ := by simp [finSwapAdj]
              rw [hxj, signSmul_xor]
              congr 1
              cases sgn <;> cases pullSignBool xs i <;> cases pullSignBool (finRemove i xs) ⟨a - 1 + 1, ha_sub⟩ <;> rfl
            · by_cases hj2 : j'.val = a - 1 + 1
              · have hj : j' = ⟨a - 1 + 1, ha_sub⟩ := Fin.ext hj2
                rw [hj]
                have hswj : finSwapAdj (fun k' : Fin (m + 1) => signSmul M sgn (if i.val = a ∧ k'.val = a then M.zero else T xs i k')) (a - 1) ha_sub ⟨a - 1 + 1, ha_sub⟩ =
                    signSmul M sgn (T xs i ⟨a - 1, by omega⟩) := by
                  simp only [finSwapAdj, show ¬ (a - 1 + 1 = a - 1) by omega, ite_false, ite_true, hia, false_and]
                rw [hswj]
                have hle1 : i.val ≤ a - 1 + 1 := by omega
                have hle2 : i.val ≤ a - 1 := by omega
                simp only [T, if_pos hle1, if_pos hle2, hxi]
                unfold pullPairSignBool
                rw [hpi, hrem_i, pullSignBool_swapAdj_eq_a1, finRemove_swapAdj_eq_a1, hsgn_eq]
                have hxj : finSwapAdj (finRemove i xs) (a - 1) ha_sub ⟨a - 1 + 1, ha_sub⟩ =
                    finRemove i xs ⟨a - 1, by omega⟩ := by
                  unfold finSwapAdj; rw [if_neg (show ¬ (a - 1 + 1 = a - 1) by omega), if_pos rfl]
                rw [hxj, signSmul_xor]
                congr 1
                cases sgn <;> cases pullSignBool xs i <;> cases pullSignBool (finRemove i xs) ⟨a - 1, by omega⟩ <;> rfl
              · have hswj : finSwapAdj (fun k' : Fin (m + 1) => signSmul M sgn (if i.val = a ∧ k'.val = a then M.zero else T xs i k')) (a - 1) ha_sub j' =
                    signSmul M sgn (T xs i j') := by
                  simp only [finSwapAdj, hj1, hj2, hia, false_and, ite_false]
                rw [hswj]
                by_cases hle : i.val ≤ j'.val
                · simp only [T, if_pos hle, hxi]
                  unfold pullPairSignBool
                  rw [hpi, hrem_i, pullSignBool_swapAdj_ne _ _ _ j' hj1 hj2]
                  have hxj : finSwapAdj (finRemove i xs) (a - 1) ha_sub j' = finRemove i xs j' := by
                    unfold finSwapAdj; rw [if_neg hj1, if_neg hj2]
                  rw [hxj]
                  by_cases hjlt : j'.val < a - 1
                  · rw [finRemove_swapAdj_lt _ _ _ j' hjlt, finCons_swapAdj_succ, hf.2.2]
                    have hp1 : (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) ⟨a - 1 - 1 + 1, by omega⟩).par = (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par := by
                      change (finRemove j' (finRemove i xs) ⟨a - 1 - 1, by omega⟩).par = _
                      change (finRemove i xs (finSkip j' ⟨a - 1 - 1, by omega⟩)).par = _
                      rw [← hp_a]; congr 2; apply Fin.ext
                      rw [finSkip_val_ge j' ⟨a - 1 - 1, by omega⟩ (by change ¬ (a - 1 - 1 < j'.val); omega)]
                      change a - 1 - 1 + 1 = a - 1; omega
                    have hp2 : (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) ⟨a - 1 - 1 + 1 + 1, by omega⟩).par = (xs ⟨a + 1, ha⟩).par := by
                      change (finRemove j' (finRemove i xs) ⟨a - 1 - 1 + 1, by omega⟩).par = _
                      change (finRemove i xs (finSkip j' ⟨a - 1 - 1 + 1, by omega⟩)).par = _
                      rw [← hp_a1]; congr 2; apply Fin.ext
                      rw [finSkip_val_ge j' ⟨a - 1 - 1 + 1, by omega⟩ (by change ¬ (a - 1 - 1 + 1 < j'.val); omega)]
                      change a - 1 - 1 + 1 + 1 = a - 1 + 1; omega
                    rw [hp1, hp2, signSmul_xor, signSmul_xor, Bool.xor_comm]
                  · have hjgt : (a - 1) + 1 < j'.val := by omega
                    rw [finRemove_swapAdj_gt _ _ _ j' hjgt, finCons_swapAdj_succ, hf.2.2]
                    have hp1 : (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) ⟨a - 1 + 1, by omega⟩).par = (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par := by
                      change (finRemove j' (finRemove i xs) ⟨a - 1, by omega⟩).par = _
                      change (finRemove i xs (finSkip j' ⟨a - 1, by omega⟩)).par = _
                      rw [← hp_a]; congr 2; apply Fin.ext; exact finSkip_val_lt j' ⟨a - 1, by omega⟩ (show a - 1 < j'.val by omega)
                    have hp2 : (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) ⟨a - 1 + 1 + 1, by omega⟩).par = (xs ⟨a + 1, ha⟩).par := by
                      change (finRemove j' (finRemove i xs) ⟨a - 1 + 1, by omega⟩).par = _
                      change (finRemove i xs (finSkip j' ⟨a - 1 + 1, by omega⟩)).par = _
                      rw [← hp_a1]; congr 2; apply Fin.ext; exact finSkip_val_lt j' ⟨a - 1 + 1, by omega⟩ hjgt
                    rw [hp1, hp2, signSmul_xor, signSmul_xor, Bool.xor_comm]
                · simp only [T, if_neg hle, signSmul_zero]
          · -- a + 1 < i: for all j' ≥ i, j' > a + 1 too!
            have hai : a + 1 < i.val := by omega
            apply modFinSum_congr M; intro j'
            rw [if_neg (fun h => hia h.1), if_neg (fun h => hia h.1)]
            by_cases hle : i.val ≤ j'.val
            · simp only [T, if_pos hle, hxi]
              have hrem_i := finRemove_swapAdj_gt xs a ha i hai
              have hjgt : a + 1 < j'.val := by omega
              unfold pullPairSignBool
              rw [hpi, hrem_i, pullSignBool_swapAdj_ne _ _ _ j' (by omega) (by omega)]
              have hxj : finSwapAdj (finRemove i xs) a (by omega) j' = finRemove i xs j' := by
                unfold finSwapAdj; rw [if_neg (by omega), if_neg (by omega)]
              rw [hxj, finRemove_swapAdj_gt _ _ _ j' hjgt, finCons_swapAdj_succ, hf.2.2]
              have hp1 : (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) ⟨a + 1, by omega⟩).par = (xs ⟨a, Nat.lt_of_succ_lt ha⟩).par := by
                change (xs (finSkip i (finSkip j' ⟨a, by omega⟩))).par = _
                congr 2; apply Fin.ext
                rw [finSkip_val_lt i _ (by rw [finSkip_val_lt j' ⟨a, by omega⟩ (show a < j'.val by omega)]; exact Nat.lt_trans (Nat.lt_succ_self a) hai),
                    finSkip_val_lt j' ⟨a, by omega⟩ (show a < j'.val by omega)]
              have hp2 : (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) ⟨a + 1 + 1, by omega⟩).par = (xs ⟨a + 1, ha⟩).par := by
                change (xs (finSkip i (finSkip j' ⟨a + 1, by omega⟩))).par = _
                congr 2; apply Fin.ext
                rw [finSkip_val_lt i _ (by rw [finSkip_val_lt j' _ hjgt]; exact hai),
                    finSkip_val_lt j' _ hjgt]
              rw [hp1, hp2, signSmul_xor, signSmul_xor, Bool.xor_comm]
            · simp only [T, if_neg hle, signSmul_zero]

/-! ### Section 3c: Cochain closure and `dTriv² = 0`, `dCE² = 0` -/


private def finUnSkip {n : Nat} (i q : Fin (n + 1)) (h : q ≠ i) : Fin n :=
  if hlt : q.val < i.val then ⟨q.val, by omega⟩
  else ⟨q.val - 1, by
    have hne : q.val ≠ i.val := fun he => h (Fin.ext he)
    omega⟩

private lemma finUnSkip_val_lt {n : Nat} (i q : Fin (n + 1)) (h : q ≠ i) (hlt : q.val < i.val) :
    (finUnSkip i q h).val = q.val := by
  unfold finUnSkip; rw [dif_pos hlt]

private lemma finUnSkip_val_gt {n : Nat} (i q : Fin (n + 1)) (h : q ≠ i) (hgt : i.val < q.val) :
    (finUnSkip i q h).val = q.val - 1 := by
  unfold finUnSkip; rw [dif_neg (by omega)]

private lemma finSkip_finUnSkip {n : Nat} (i q : Fin (n + 1)) (h : q ≠ i) :
    finSkip i (finUnSkip i q h) = q := by
  apply Fin.ext
  by_cases hlt : q.val < i.val
  · rw [finSkip_val_lt i _ (by rw [finUnSkip_val_lt i q h hlt]; exact hlt), finUnSkip_val_lt i q h hlt]
  · have hne : q.val ≠ i.val := fun he => h (Fin.ext he)
    have hgt : i.val < q.val := by omega
    rw [finSkip_val_ge i _ (by rw [finUnSkip_val_gt i q h hgt]; omega), finUnSkip_val_gt i q h hgt]; omega

private lemma finUnSkip_finSkip {n : Nat} (i : Fin (n + 1)) (k : Fin n) (h : finSkip i k ≠ i) :
    finUnSkip i (finSkip i k) h = k := by
  apply Fin.ext
  by_cases hk : k.val < i.val
  · rw [finUnSkip_val_lt i _ h (by rw [finSkip_val_lt i k hk]; exact hk), finSkip_val_lt i k hk]
  · rw [finUnSkip_val_gt i _ h (by rw [finSkip_val_ge i k hk]; omega), finSkip_val_ge i k hk]; omega

private lemma modFinSum_unskip {R : CommRingData} (M : RMod R) {n : Nat}
    (i : Fin (n + 1)) (F : Fin n → M.Carrier) :
    modFinSum M F =
      modFinSum M (fun q : Fin (n + 1) => if h : q = i then M.zero else F (finUnSkip i q h)) := by
  rw [modFinSum_split_at M i (fun q => if h : q = i then M.zero else F (finUnSkip i q h))]
  rw [dif_pos rfl, M.zero_add]
  apply modFinSum_congr M; intro k
  change F k = if h : finSkip i k = i then M.zero else F (finUnSkip i (finSkip i k) h)
  rw [dif_neg (finSkip_ne i k), finUnSkip_finSkip]


private lemma totalDeg_finCons {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (xs : Fin n → HomInput L) :
    totalDeg (finCons x xs) = x.deg + totalDeg xs := rfl


private lemma totalDeg_pair_bracket {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (i : Fin (n + 2)) (j' : Fin (n + 1)) :
    totalDeg (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) =
      totalDeg xs := by
  rw [totalDeg_finCons]
  change (xs i).deg + (finRemove i xs j').deg + totalDeg (finRemove j' (finRemove i xs)) = totalDeg xs
  have h1 := totalDeg_finRemove i xs
  have h2 := totalDeg_finRemove j' (finRemove i xs)
  omega

private lemma dTrivRaw_isScalarCochain {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat)
    (f : (Fin n → HomInput L) → R.Carrier) (hf : IsScalarCochain L p n f) :
    IsScalarCochain L p (n + 1) (dTrivRaw L (rModSelf R) f) := by
  have hm := dTrivRaw_multilinear L (rModSelf R) f hf.1
  refine ⟨⟨hm.1, hm.2, dTrivRaw_swapAdj L (rModSelf R) f hf.1⟩, ?_⟩
  intro xs hne
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    have h0 : modFinSum (rModSelf R) (fun i : Fin (m + 2) =>
        modFinSum (rModSelf R) (fun j' : Fin (m + 1) =>
          if i.val ≤ j'.val then
            signSmul (rModSelf R) (pullPairSignBool xs i j')
              (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else (rModSelf R).zero)) = (rModSelf R).zero := by
      refine (modFinSum_congr (rModSelf R) (fun i => ?_)).trans (modFinSum_zero (rModSelf R) (m + 2))
      refine (modFinSum_congr (rModSelf R) (fun j' => ?_)).trans (modFinSum_zero (rModSelf R) (m + 1))
      by_cases hle : i.val ≤ j'.val
      · rw [if_pos hle, hf.2 _ (by rw [totalDeg_bracket_pair]; exact hne)]
        exact signSmul_zero (rModSelf R) _
      · rw [if_neg hle]
    rw [h0]; exact mod_neg_zero (rModSelf R)

private lemma deg_signSmul {R : CommRingData} (L : PosGradedLieSuperAlg R) (k : Int) (b : Bool)
    (x : L.mod.Carrier) (hx : L.IsDeg k x) : L.IsDeg k (signSmul L.mod b x) := by
  cases b
  · exact hx
  · exact L.deg_neg k x hx

private lemma dTrivRaw_isAdjCochain {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f) :
    IsAdjCochain L m (n + 1) (dTrivRaw L L.mod f) := by
  have hm := dTrivRaw_multilinear L L.mod f hf.1
  refine ⟨⟨hm.1, hm.2, dTrivRaw_swapAdj L L.mod f hf.1⟩, ?_⟩
  intro xs
  cases n with
  | zero => exact L.deg_zero _
  | succ k =>
    simp only [dTrivRaw]
    apply L.deg_neg
    apply modFinSum_deg L; intro i
    apply modFinSum_deg L; intro j'
    by_cases hle : i.val ≤ j'.val
    · rw [if_pos hle]
      apply deg_signSmul L
      have hd := hf.2 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
      rw [totalDeg_pair_bracket] at hd
      exact hd
    · rw [if_neg hle]; exact L.deg_zero _

private lemma dAdjRaw_isAdjCochain {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f) :
    IsAdjCochain L m (n + 1) (dAdjRaw L f) := by
  have hm := dAdjRaw_multilinear L f hf.1
  refine ⟨⟨hm.1, hm.2, dAdjRaw_swapAdj L f hf.1⟩, ?_⟩
  intro xs
  unfold dAdjRaw
  apply modFinSum_deg L; intro i
  apply deg_signSmul L
  have h2 : L.IsDeg (Int.ofNat (totalDeg (finRemove i xs)) + m) (f (finRemove i xs)) :=
    hf.2 (finRemove i xs)
  have h3 := L.bracket_deg (xs i).deg (Int.ofNat (totalDeg (finRemove i xs)) + m) (xs i).par
    (xs i).val (f (finRemove i xs)) (xs i).is_hom h2
  have heq : Int.ofNat (xs i).deg + (Int.ofNat (totalDeg (finRemove i xs)) + m) =
      Int.ofNat (totalDeg xs) + m := by
    rw [totalDeg_finRemove i xs, ← Int.add_assoc]; rfl
  rw [heq] at h3
  exact h3

private lemma dCERaw_isAdjCochain {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f) :
    IsAdjCochain L m (n + 1) (dCERaw L f) := by
  have ht := dTrivRaw_isAdjCochain L m n f hf
  have ha := dAdjRaw_isAdjCochain L m n f hf
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro xs i x y hd hp
    unfold dCERaw
    rw [ht.1.1 xs i x y hd hp, ha.1.1 xs i x y hd hp]
    rw [L.mod.add_assoc, L.mod.add_assoc]
    congr 1
    rw [← L.mod.add_assoc, L.mod.add_comm (dTrivRaw L L.mod f (finUpdate xs i y)), L.mod.add_assoc]
  · intro xs i r x
    unfold dCERaw
    rw [ht.1.2.1 xs i r x, ha.1.2.1 xs i r x, L.mod.smul_add]
  · intro xs i hi
    unfold dCERaw
    rw [ht.1.2.2 xs i hi, ha.1.2.2 xs i hi, signSmul_add]
  · intro xs
    exact L.deg_add _ _ _ (ht.2 xs) (ha.2 xs)


/-! #### Generic 2-, 3-, and 4-element removal and sign commutation -/

private def finRemove2 {α : Type} {n : Nat} (xs : Fin (n + 2) → α)
    (p q : Fin (n + 2)) (hpq : p ≠ q) : Fin n → α :=
  finRemove (finUnSkip p q hpq.symm) (finRemove p xs)

private def pullPair2 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (p q : Fin (n + 2)) (hpq : p ≠ q) : Bool :=
  pullPairSignBool xs p (finUnSkip p q hpq.symm)

private lemma finRemove2_comm {α : Type} {n : Nat} (xs : Fin (n + 2) → α)
    (p q : Fin (n + 2)) (hpq : p ≠ q) :
    finRemove2 xs p q hpq = finRemove2 xs q p hpq.symm := by
  unfold finRemove2
  by_cases hlt : p.val < q.val
  · have hle : p.val ≤ (finUnSkip p q hpq.symm).val := by
      rw [finUnSkip_val_gt p q hpq.symm hlt]; omega
    have h1 := finRemove_finRemove_le xs p (finUnSkip p q hpq.symm) hle
    rw [finSkip_finUnSkip p q hpq.symm] at h1
    have h2 : (⟨p.val, Nat.lt_of_le_of_lt hle (finUnSkip p q hpq.symm).isLt⟩ : Fin (n + 1)) =
        finUnSkip q p hpq := by
      apply Fin.ext; exact (finUnSkip_val_lt q p hpq hlt).symm
    rw [h2] at h1
    exact h1
  · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hgt : q.val < p.val := by omega
    have hle : q.val ≤ (finUnSkip q p hpq).val := by
      rw [finUnSkip_val_gt q p hpq hgt]; omega
    have h1 := finRemove_finRemove_le xs q (finUnSkip q p hpq) hle
    rw [finSkip_finUnSkip q p hpq] at h1
    have h2 : (⟨q.val, Nat.lt_of_le_of_lt hle (finUnSkip q p hpq).isLt⟩ : Fin (n + 1)) =
        finUnSkip p q hpq.symm := by
      apply Fin.ext; exact (finUnSkip_val_lt p q hpq.symm hgt).symm
    rw [h2] at h1
    exact h1.symm

private lemma pullPair2_comm {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (p q : Fin (n + 2)) (hpq : p ≠ q) :
    pullPair2 xs q p hpq.symm =
      xor (xor true ((xs p).par && (xs q).par)) (pullPair2 xs p q hpq) := by
  unfold pullPair2
  by_cases hlt : p.val < q.val
  · have hle : p.val ≤ (finUnSkip p q hpq.symm).val := by
      rw [finUnSkip_val_gt p q hpq.symm hlt]; omega
    have hfl := pullPairSignBool_flip xs p (finUnSkip p q hpq.symm) hle
    rw [finSkip_finUnSkip p q hpq.symm] at hfl
    have h2 : (⟨p.val, Nat.lt_of_le_of_lt hle (finUnSkip p q hpq.symm).isLt⟩ : Fin (n + 1)) =
        finUnSkip q p hpq := by
      apply Fin.ext; exact (finUnSkip_val_lt q p hpq hlt).symm
    rw [h2] at hfl
    rw [hfl]; unfold pullPairSignBool
    cases (xs p).par <;> cases (xs q).par <;> cases pullSignBool xs q <;>
      cases pullSignBool (finRemove q xs) (finUnSkip q p hpq) <;> rfl
  · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hgt : q.val < p.val := by omega
    have hle : q.val ≤ (finUnSkip q p hpq).val := by
      rw [finUnSkip_val_gt q p hpq hgt]; omega
    have hfl := pullPairSignBool_flip xs q (finUnSkip q p hpq) hle
    rw [finSkip_finUnSkip q p hpq] at hfl
    have h2 : (⟨q.val, Nat.lt_of_le_of_lt hle (finUnSkip q p hpq).isLt⟩ : Fin (n + 1)) =
        finUnSkip p q hpq.symm := by
      apply Fin.ext; exact (finUnSkip_val_lt p q hpq.symm hgt).symm
    rw [h2] at hfl
    rw [hfl]; unfold pullPairSignBool
    cases (xs p).par <;> cases (xs q).par <;> cases pullSignBool xs p <;>
      cases pullSignBool (finRemove p xs) (finUnSkip p q hpq.symm) <;> rfl

private lemma finUnSkip_ne_of_ne {n : Nat} (p q r : Fin (n + 2))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    finUnSkip p q hpq.symm ≠ finUnSkip p r hpr.symm := by
  intro h
  have h1 := congrArg (finSkip p) h
  rw [finSkip_finUnSkip, finSkip_finUnSkip] at h1
  exact hqr h1

private def finUnSkip2 {n : Nat} (p q r : Fin (n + 2))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : Fin n :=
  finUnSkip (finUnSkip p q hpq.symm) (finUnSkip p r hpr.symm)
    (finUnSkip_ne_of_ne p q r hpq hpr hqr).symm

private lemma finRemove2_apply_finUnSkip2 {α : Type} {n : Nat} (xs : Fin (n + 2) → α)
    (p q r : Fin (n + 2)) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    finRemove2 xs p q hpq (finUnSkip2 p q r hpq hpr hqr) = xs r := by
  unfold finRemove2 finUnSkip2
  change finRemove p xs (finSkip (finUnSkip p q hpq.symm) (finUnSkip (finUnSkip p q hpq.symm) (finUnSkip p r hpr.symm) _)) = xs r
  rw [finSkip_finUnSkip]
  change xs (finSkip p (finUnSkip p r hpr.symm)) = xs r
  rw [finSkip_finUnSkip]

private lemma finUnSkip2_comm {n : Nat} (p q r : Fin (n + 2))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    finUnSkip2 p q r hpq hpr hqr = finUnSkip2 q p r hpq.symm hqr hpr := by
  apply Fin.ext
  have hval : ∀ (a b c : Fin (n + 2)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (finUnSkip2 a b c hab hac hbc).val =
        c.val - (if a.val < c.val then 1 else 0) - (if b.val < c.val then 1 else 0) := by
    intro a b c hab hac hbc
    unfold finUnSkip2
    have hna : c.val ≠ a.val := fun h => hac (Fin.ext h.symm)
    have hnb : c.val ≠ b.val := fun h => hbc (Fin.ext h.symm)
    have hnab : a.val ≠ b.val := fun h => hab (Fin.ext h)
    by_cases hca : c.val < a.val
    · rw [if_neg (by omega)]
      by_cases hcb : c.val < b.val
      · rw [if_neg (by omega)]
        have hba_lt : (finUnSkip a c hac.symm).val < (finUnSkip a b hab.symm).val := by
          rw [finUnSkip_val_lt a c hac.symm hca]
          by_cases hba : b.val < a.val
          · rw [finUnSkip_val_lt a b hab.symm hba]; exact hcb
          · rw [finUnSkip_val_gt a b hab.symm (by omega)]; omega
        rw [finUnSkip_val_lt _ _ _ hba_lt, finUnSkip_val_lt a c hac.symm hca]; omega
      · rw [if_pos (by omega)]
        have hba : b.val < a.val := by omega
        have hgt : (finUnSkip a b hab.symm).val < (finUnSkip a c hac.symm).val := by
          rw [finUnSkip_val_lt a b hab.symm hba, finUnSkip_val_lt a c hac.symm hca]; omega
        rw [finUnSkip_val_gt _ _ _ hgt, finUnSkip_val_lt a c hac.symm hca]; omega
    · rw [if_pos (by omega)]
      by_cases hcb : c.val < b.val
      · rw [if_neg (by omega)]
        have hab' : a.val < b.val := by omega
        have hlt : (finUnSkip a c hac.symm).val < (finUnSkip a b hab.symm).val := by
          rw [finUnSkip_val_gt a c hac.symm (by omega), finUnSkip_val_gt a b hab.symm hab']; omega
        rw [finUnSkip_val_lt _ _ _ hlt, finUnSkip_val_gt a c hac.symm (by omega)]; omega
      · rw [if_pos (by omega)]
        have hgt : (finUnSkip a b hab.symm).val < (finUnSkip a c hac.symm).val := by
          rw [finUnSkip_val_gt a c hac.symm (by omega)]
          by_cases hba : b.val < a.val
          · rw [finUnSkip_val_lt a b hab.symm hba]; omega
          · rw [finUnSkip_val_gt a b hab.symm (by omega)]; omega
        rw [finUnSkip_val_gt _ _ _ hgt, finUnSkip_val_gt a c hac.symm (by omega)]
  rw [hval p q r hpq hpr hqr, hval q p r hpq.symm hqr hpr]; omega

private def finRemove3 {α : Type} {n : Nat} (xs : Fin (n + 3) → α)
    (p q r : Fin (n + 3)) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : Fin n → α :=
  finRemove (finUnSkip2 p q r hpq hpr hqr) (finRemove2 xs p q hpq)

private def pullTriple {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 3) → HomInput L) (p q r : Fin (n + 3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : Bool :=
  xor (pullPair2 xs p q hpq) (pullSignBool (finRemove2 xs p q hpq) (finUnSkip2 p q r hpq hpr hqr))

private lemma finRemove3_swap12 {α : Type} {n : Nat} (xs : Fin (n + 3) → α)
    (p q r : Fin (n + 3)) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    finRemove3 xs p q r hpq hpr hqr = finRemove3 xs q p r hpq.symm hqr hpr := by
  unfold finRemove3
  rw [finRemove2_comm xs p q hpq, finUnSkip2_comm p q r hpq hpr hqr]

private lemma finRemove3_swap23 {α : Type} {n : Nat} (xs : Fin (n + 3) → α)
    (p q r : Fin (n + 3)) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    finRemove3 xs p q r hpq hpr hqr = finRemove3 xs p r q hpr hpq hqr.symm := by
  unfold finRemove3 finRemove2 finUnSkip2
  exact finRemove2_comm (finRemove p xs) (finUnSkip p q hpq.symm) (finUnSkip p r hpr.symm)
    (finUnSkip_ne_of_ne p q r hpq hpr hqr)

private lemma pullTriple_swap12 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 3) → HomInput L) (p q r : Fin (n + 3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    pullTriple xs q p r hpq.symm hqr hpr =
      xor (xor true ((xs p).par && (xs q).par)) (pullTriple xs p q r hpq hpr hqr) := by
  unfold pullTriple
  rw [pullPair2_comm xs p q hpq, finRemove2_comm xs q p hpq.symm, finUnSkip2_comm q p r hpq.symm hqr hpr,
      Bool.xor_assoc]

private lemma pullTriple_swap23 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 3) → HomInput L) (p q r : Fin (n + 3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    pullTriple xs p r q hpr hpq hqr.symm =
      xor (xor true ((xs q).par && (xs r).par)) (pullTriple xs p q r hpq hpr hqr) := by
  unfold pullTriple pullPair2 pullPairSignBool finRemove2 finUnSkip2
  have h1 := pullPair2_comm (finRemove p xs) (finUnSkip p q hpq.symm) (finUnSkip p r hpr.symm)
    (finUnSkip_ne_of_ne p q r hpq hpr hqr)
  have hq : finRemove p xs (finUnSkip p q hpq.symm) = xs q := by
    change xs (finSkip p (finUnSkip p q hpq.symm)) = xs q; rw [finSkip_finUnSkip]
  have hr : finRemove p xs (finUnSkip p r hpr.symm) = xs r := by
    change xs (finSkip p (finUnSkip p r hpr.symm)) = xs r; rw [finSkip_finUnSkip]
  rw [hq, hr] at h1
  unfold pullPair2 pullPairSignBool at h1
  rw [Bool.xor_assoc, h1]
  cases (xs q).par <;> cases (xs r).par <;> cases pullSignBool xs p <;>
    cases pullSignBool (finRemove p xs) (finUnSkip p q hpq.symm) <;>
    cases pullSignBool (finRemove (finUnSkip p q hpq.symm) (finRemove p xs))
      (finUnSkip (finUnSkip p q hpq.symm) (finUnSkip p r hpr.symm) (finUnSkip_ne_of_ne p q r hpq hpr hqr).symm) <;> rfl

private lemma finRemove3_cycle {α : Type} {n : Nat} (xs : Fin (n + 3) → α)
    (p q r : Fin (n + 3)) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    finRemove3 xs p q r hpq hpr hqr = finRemove3 xs r p q hpr.symm hqr.symm hpq := by
  rw [finRemove3_swap23 xs p q r hpq hpr hqr, finRemove3_swap12 xs p r q hpr hpq hqr.symm]

private lemma pullTriple_cycle {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 3) → HomInput L) (p q r : Fin (n + 3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    pullTriple xs r p q hpr.symm hqr.symm hpq =
      xor ((xs r).par && xor (xs p).par (xs q).par) (pullTriple xs p q r hpq hpr hqr) := by
  rw [pullTriple_swap12 xs p r q hpr hpq hqr.symm, pullTriple_swap23 xs p q r hpq hpr hqr]
  cases (xs p).par <;> cases (xs q).par <;> cases (xs r).par <;>
    cases pullTriple xs p q r hpq hpr hqr <;> rfl

/-! #### `dTrivRaw (dTrivRaw f) = 0` -/

private lemma superAlt_zero_at_zero {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R)
    {n : Nat} (f : (Fin (n + 1) → HomInput L) → M.Carrier)
    (hf : IsSuperAltMultilinear L M f) (d : Nat) (hd : 1 ≤ d) (p : Bool) (xs : Fin n → HomInput L) :
    f (finCons { deg := d, deg_pos := hd, par := p, val := L.mod.zero, is_hom := L.hom_zero d p } xs) = M.zero := by
  let z : HomInput L := { deg := d, deg_pos := hd, par := p, val := L.mod.zero, is_hom := L.hom_zero d p }
  have hz : z = homSmul L R.zero z := by
    simp only [homSmul, z]; congr 1; exact (mod_zero_smul L.mod L.mod.zero).symm
  have h1 := hf.2.1 (finCons z xs) ⟨0, Nat.zero_lt_succ n⟩ R.zero z
  rw [finCons_finUpdate_zero, finCons_finUpdate_zero, ← hz, mod_zero_smul] at h1
  exact h1

private lemma superAlt_jacobi_sum_zero {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R)
    {n : Nat} (f : (Fin (n + 1) → HomInput L) → M.Carrier)
    (hf : IsSuperAltMultilinear L M f)
    (x y z : HomInput L) (rest : Fin n → HomInput L) :
    M.add
      (M.add
        (f (finCons (homBracket L (homBracket L x y) z) rest))
        (signSmul M (xor true (y.par && z.par)) (f (finCons (homBracket L (homBracket L x z) y) rest))))
      (signSmul M (x.par && xor y.par z.par) (f (finCons (homBracket L (homBracket L y z) x) rest))) = M.zero := by
  -- Express all three slot-0 elements at the same (deg, par) = (x.deg + y.deg + z.deg, x.par ^^ y.par ^^ z.par)
  let D := x.deg + y.deg + z.deg
  have hD : 1 ≤ D := Nat.le_trans x.deg_pos (Nat.le_trans (Nat.le_add_right x.deg y.deg) (Nat.le_add_right _ z.deg))
  let P := xor (xor x.par y.par) z.par
  have h1_val : L.IsHom D P (L.bracket (L.bracket x.val y.val) z.val) :=
    L.bracket_hom _ _ _ _ _ _ (L.bracket_hom _ _ _ _ _ _ x.is_hom y.is_hom) z.is_hom
  have hd2 : x.deg + z.deg + y.deg = D := by omega
  have hp2 : xor (xor x.par z.par) y.par = P := by dsimp only [P]; cases x.par <;> cases y.par <;> cases z.par <;> rfl
  have h2_hom_raw : L.IsHom D P (L.bracket (L.bracket x.val z.val) y.val) :=
    hd2 ▸ hp2 ▸ L.bracket_hom _ _ _ _ _ _ (L.bracket_hom _ _ _ _ _ _ x.is_hom z.is_hom) y.is_hom
  have h2_val : L.IsHom D P (signSmul L.mod (xor true (y.par && z.par)) (L.bracket (L.bracket x.val z.val) y.val)) := by
    cases xor true (y.par && z.par)
    · exact h2_hom_raw
    · exact L.hom_neg _ _ _ h2_hom_raw
  have hd3 : y.deg + z.deg + x.deg = D := by omega
  have hp3 : xor (xor y.par z.par) x.par = P := by dsimp only [P]; cases x.par <;> cases y.par <;> cases z.par <;> rfl
  have h3_hom_raw : L.IsHom D P (L.bracket (L.bracket y.val z.val) x.val) :=
    hd3 ▸ hp3 ▸ L.bracket_hom _ _ _ _ _ _ (L.bracket_hom _ _ _ _ _ _ y.is_hom z.is_hom) x.is_hom
  have h3_val : L.IsHom D P (signSmul L.mod (x.par && xor y.par z.par) (L.bracket (L.bracket y.val z.val) x.val)) := by
    cases (x.par && xor y.par z.par)
    · exact h3_hom_raw
    · exact L.hom_neg _ _ _ h3_hom_raw
  let u₁ : HomInput L := { deg := D, deg_pos := hD, par := P, val := L.bracket (L.bracket x.val y.val) z.val, is_hom := h1_val }
  let u₂r : HomInput L := { deg := D, deg_pos := hD, par := P, val := L.bracket (L.bracket x.val z.val) y.val, is_hom := h2_hom_raw }
  let u₂ : HomInput L := { deg := D, deg_pos := hD, par := P, val := signSmul L.mod (xor true (y.par && z.par)) u₂r.val, is_hom := h2_val }
  let u₃r : HomInput L := { deg := D, deg_pos := hD, par := P, val := L.bracket (L.bracket y.val z.val) x.val, is_hom := h3_hom_raw }
  let u₃ : HomInput L := { deg := D, deg_pos := hD, par := P, val := signSmul L.mod (x.par && xor y.par z.par) u₃r.val, is_hom := h3_val }
  have heq1 : homBracket L (homBracket L x y) z = u₁ := rfl
  have heq2 : homBracket L (homBracket L x z) y = u₂r := by
    cases h : homBracket L (homBracket L x z) y; simp only [homBracket] at h; cases h; congr 1
  have heq3 : homBracket L (homBracket L y z) x = u₃r := by
    cases h : homBracket L (homBracket L y z) x; simp only [homBracket] at h; cases h; congr 1
  rw [heq1, heq2, heq3,
      ← superAlt_signSmul_zero L M f hf (xor true (y.par && z.par)) u₂r rest h2_val,
      ← superAlt_signSmul_zero L M f hf (x.par && xor y.par z.par) u₃r rest h3_val]
  have ha1 := hf.1 (finCons u₁ rest) ⟨0, Nat.zero_lt_succ n⟩ u₁ u₂ rfl rfl
  rw [finCons_finUpdate_zero, finCons_finUpdate_zero, finCons_finUpdate_zero] at ha1
  rw [← ha1]
  have ha2 := hf.1 (finCons (homAdd L u₁ u₂ rfl rfl) rest) ⟨0, Nat.zero_lt_succ n⟩ (homAdd L u₁ u₂ rfl rfl) u₃ rfl rfl
  rw [finCons_finUpdate_zero, finCons_finUpdate_zero, finCons_finUpdate_zero] at ha2
  rw [← ha2]
  -- Show the summed value is L.mod.zero using L.bracket_jacobi and L.bracket_skew
  have hzero : (homAdd L (homAdd L u₁ u₂ rfl rfl) u₃ rfl rfl).val = L.mod.zero := by
    change L.mod.add
      (L.mod.add (L.bracket (L.bracket x.val y.val) z.val)
        (signSmul L.mod (xor true (y.par && z.par)) (L.bracket (L.bracket x.val z.val) y.val)))
      (signSmul L.mod (x.par && xor y.par z.par) (L.bracket (L.bracket y.val z.val) x.val)) = L.mod.zero
    have hj := L.bracket_jacobi x.deg y.deg z.deg x.par y.par z.par x.val y.val z.val x.is_hom y.is_hom z.is_hom
    -- [y, [x, z]] = -(-1)^{|y|(|x|+|z|)} [[x, z], y]
    have hsk1 : L.bracket y.val (L.bracket x.val z.val) =
        signSmul L.mod (xor true (y.par && xor x.par z.par)) (L.bracket (L.bracket x.val z.val) y.val) :=
      L.bracket_skew y.deg (x.deg + z.deg) y.par (xor x.par z.par) y.val (L.bracket x.val z.val)
        y.is_hom (L.bracket_hom _ _ _ _ _ _ x.is_hom z.is_hom)
    -- [x, [y, z]] = -(-1)^{|x|(|y|+|z|)} [[y, z], x]
    have hsk2 : L.bracket x.val (L.bracket y.val z.val) =
        signSmul L.mod (xor true (x.par && xor y.par z.par)) (L.bracket (L.bracket y.val z.val) x.val) :=
      L.bracket_skew x.deg (y.deg + z.deg) x.par (xor y.par z.par) x.val (L.bracket y.val z.val)
        x.is_hom (L.bracket_hom _ _ _ _ _ _ y.is_hom z.is_hom)
    rw [hsk1, hsk2, signSmul_xor] at hj
    have hb1 : xor (x.par && y.par) (xor true (y.par && xor x.par z.par)) = xor true (y.par && z.par) := by
      cases x.par <;> cases y.par <;> cases z.par <;> rfl
    rw [hb1] at hj
    rw [← hj]
    have hb2 : xor true (x.par && xor y.par z.par) = !(x.par && xor y.par z.par) := by
      cases (x.par && xor y.par z.par) <;> rfl
    rw [hb2]
    cases (x.par && xor y.par z.par)
    · exact mod_neg_add L.mod _
    · exact L.mod.add_neg _
  have hhom_eq : homAdd L (homAdd L u₁ u₂ rfl rfl) u₃ rfl rfl =
      { deg := D, deg_pos := hD, par := P, val := L.mod.zero, is_hom := L.hom_zero D P } := by
    cases h : homAdd L (homAdd L u₁ u₂ rfl rfl) u₃ rfl rfl
    simp only [homAdd] at h; cases h; congr 1
  rw [hhom_eq]
  exact superAlt_zero_at_zero L M f hf D hD P rest

private lemma finUnSkip2_ne_of_ne {n : Nat} (p q r t : Fin (n + 2))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    finUnSkip2 p q r hpq hpr hqr ≠ finUnSkip2 p q t hpq hpt hqt := by
  intro h
  unfold finUnSkip2 at h
  have h1 := congrArg (finSkip (finUnSkip p q hpq.symm)) h
  rw [finSkip_finUnSkip, finSkip_finUnSkip] at h1
  have h2 := congrArg (finSkip p) h1
  rw [finSkip_finUnSkip, finSkip_finUnSkip] at h2
  exact hrt h2

private def finUnSkip3 {n : Nat} (p q r t : Fin (n + 3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) : Fin n :=
  finUnSkip (finUnSkip2 p q r hpq hpr hqr) (finUnSkip2 p q t hpq hpt hqt)
    (finUnSkip2_ne_of_ne p q r t hpq hpr hqr hpt hqt hrt).symm

private lemma finUnSkip3_swap12 {n : Nat} (p q r t : Fin (n + 3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    finUnSkip3 p q r t hpq hpr hqr hpt hqt hrt =
      finUnSkip3 q p r t hpq.symm hqr hpr hqt hpt hrt := by
  unfold finUnSkip3
  have h1 := finUnSkip2_comm p q r hpq hpr hqr
  have h2 := finUnSkip2_comm p q t hpq hpt hqt
  apply Fin.ext
  by_cases hlt : (finUnSkip2 p q t hpq hpt hqt).val < (finUnSkip2 p q r hpq hpr hqr).val
  · rw [finUnSkip_val_lt _ _ _ hlt, finUnSkip_val_lt _ _ _ (h1 ▸ h2 ▸ hlt), h2]
  · have hne : (finUnSkip2 p q t hpq hpt hqt).val ≠ (finUnSkip2 p q r hpq hpr hqr).val :=
      fun he => finUnSkip2_ne_of_ne p q r t hpq hpr hqr hpt hqt hrt (Fin.ext he.symm)
    have hgt : (finUnSkip2 p q r hpq hpr hqr).val < (finUnSkip2 p q t hpq hpt hqt).val := by omega
    rw [finUnSkip_val_gt _ _ _ hgt, finUnSkip_val_gt _ _ _ (h1 ▸ h2 ▸ hgt), h2]

private lemma finUnSkip3_swap23 {n : Nat} (p q r t : Fin (n + 3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    finUnSkip3 p q r t hpq hpr hqr hpt hqt hrt =
      finUnSkip3 p r q t hpr hpq hqr.symm hpt hrt hqt := by
  unfold finUnSkip3 finUnSkip2
  exact finUnSkip2_comm (finUnSkip p q hpq.symm) (finUnSkip p r hpr.symm) (finUnSkip p t hpt.symm)
    (finUnSkip_ne_of_ne p q r hpq hpr hqr) (finUnSkip_ne_of_ne p q t hpq hpt hqt)
    (finUnSkip_ne_of_ne p r t hpr hpt hrt)

private def finRemove4 {α : Type} {n : Nat} (xs : Fin (n + 4) → α)
    (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) : Fin n → α :=
  finRemove (finUnSkip3 p q r t hpq hpr hqr hpt hqt hrt) (finRemove3 xs p q r hpq hpr hqr)

private def pullQuad {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 4) → HomInput L) (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) : Bool :=
  xor (pullTriple xs p q r hpq hpr hqr)
    (pullSignBool (finRemove3 xs p q r hpq hpr hqr) (finUnSkip3 p q r t hpq hpr hqr hpt hqt hrt))

private lemma finRemove4_swap12 {α : Type} {n : Nat} (xs : Fin (n + 4) → α)
    (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    finRemove4 xs p q r t hpq hpr hqr hpt hqt hrt =
      finRemove4 xs q p r t hpq.symm hqr hpr hqt hpt hrt := by
  unfold finRemove4
  rw [finRemove3_swap12 xs p q r hpq hpr hqr, finUnSkip3_swap12 p q r t hpq hpr hqr hpt hqt hrt]

private lemma finRemove4_swap23 {α : Type} {n : Nat} (xs : Fin (n + 4) → α)
    (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    finRemove4 xs p q r t hpq hpr hqr hpt hqt hrt =
      finRemove4 xs p r q t hpr hpq hqr.symm hpt hrt hqt := by
  unfold finRemove4
  rw [finRemove3_swap23 xs p q r hpq hpr hqr, finUnSkip3_swap23 p q r t hpq hpr hqr hpt hqt hrt]

private lemma finRemove4_swap34 {α : Type} {n : Nat} (xs : Fin (n + 4) → α)
    (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    finRemove4 xs p q r t hpq hpr hqr hpt hqt hrt =
      finRemove4 xs p q t r hpq hpt hqt hpr hqr hrt.symm := by
  unfold finRemove4 finRemove3 finUnSkip3
  exact finRemove2_comm (finRemove2 xs p q hpq) (finUnSkip2 p q r hpq hpr hqr)
    (finUnSkip2 p q t hpq hpt hqt) (finUnSkip2_ne_of_ne p q r t hpq hpr hqr hpt hqt hrt)

private lemma pullQuad_swap12 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 4) → HomInput L) (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    pullQuad xs q p r t hpq.symm hqr hpr hqt hpt hrt =
      xor (xor true ((xs p).par && (xs q).par)) (pullQuad xs p q r t hpq hpr hqr hpt hqt hrt) := by
  unfold pullQuad
  rw [pullTriple_swap12 xs p q r hpq hpr hqr, finRemove3_swap12 xs q p r hpq.symm hqr hpr,
      finUnSkip3_swap12 q p r t hpq.symm hqr hpr hqt hpt hrt, Bool.xor_assoc]

private lemma pullQuad_swap23 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 4) → HomInput L) (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    pullQuad xs p r q t hpr hpq hqr.symm hpt hrt hqt =
      xor (xor true ((xs q).par && (xs r).par)) (pullQuad xs p q r t hpq hpr hqr hpt hqt hrt) := by
  unfold pullQuad
  rw [pullTriple_swap23 xs p q r hpq hpr hqr, finRemove3_swap23 xs p r q hpr hpq hqr.symm,
      finUnSkip3_swap23 p r q t hpr hpq hqr.symm hpt hrt hqt, Bool.xor_assoc]

private lemma pullQuad_swap34 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 4) → HomInput L) (p q r t : Fin (n + 4))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t) :
    pullQuad xs p q t r hpq hpt hqt hpr hqr hrt.symm =
      xor (xor true ((xs r).par && (xs t).par)) (pullQuad xs p q r t hpq hpr hqr hpt hqt hrt) := by
  unfold pullQuad pullTriple finRemove3 finUnSkip3
  have h1 := pullPair2_comm (finRemove2 xs p q hpq)
    (finUnSkip2 p q r hpq hpr hqr) (finUnSkip2 p q t hpq hpt hqt)
    (finUnSkip2_ne_of_ne p q r t hpq hpr hqr hpt hqt hrt)
  rw [finRemove2_apply_finUnSkip2, finRemove2_apply_finUnSkip2] at h1
  unfold pullPair2 pullPairSignBool at h1
  rw [Bool.xor_assoc, h1]
  cases (xs r).par <;> cases (xs t).par <;> cases pullPair2 xs p q hpq <;>
    cases pullSignBool (finRemove2 xs p q hpq) (finUnSkip2 p q r hpq hpr hqr) <;>
    cases pullSignBool (finRemove (finUnSkip2 p q r hpq hpr hqr) (finRemove2 xs p q hpq))
      (finUnSkip (finUnSkip2 p q r hpq hpr hqr) (finUnSkip2 p q t hpq hpt hqt)
        (finUnSkip2_ne_of_ne p q r t hpq hpr hqr hpt hqt hrt).symm) <;> rfl

private lemma finRemove4_swapPairs {α : Type} {n : Nat} (xs : Fin (n + 4) → α)
    (p₁ q₁ p₂ q₂ : Fin (n + 4))
    (h12 : p₁ ≠ q₁) (h13 : p₁ ≠ p₂) (h23 : q₁ ≠ p₂)
    (h14 : p₁ ≠ q₂) (h24 : q₁ ≠ q₂) (h34 : p₂ ≠ q₂) :
    finRemove4 xs p₁ q₁ p₂ q₂ h12 h13 h23 h14 h24 h34 =
      finRemove4 xs p₂ q₂ p₁ q₁ h34 h13.symm h14.symm h23.symm h24.symm h12 := by
  rw [finRemove4_swap23 xs p₁ q₁ p₂ q₂ h12 h13 h23 h14 h24 h34,
      finRemove4_swap12 xs p₁ p₂ q₁ q₂ h13 h12 h23.symm h14 h34 h24,
      finRemove4_swap34 xs p₂ p₁ q₁ q₂ h13.symm h23.symm h12 h34 h14 h24,
      finRemove4_swap23 xs p₂ p₁ q₂ q₁ h13.symm h34 h14 h23.symm h12 h24.symm]

private lemma pullQuad_swapPairs {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 4) → HomInput L) (p₁ q₁ p₂ q₂ : Fin (n + 4))
    (h12 : p₁ ≠ q₁) (h13 : p₁ ≠ p₂) (h23 : q₁ ≠ p₂)
    (h14 : p₁ ≠ q₂) (h24 : q₁ ≠ q₂) (h34 : p₂ ≠ q₂) :
    pullQuad xs p₂ q₂ p₁ q₁ h34 h13.symm h14.symm h23.symm h24.symm h12 =
      xor (xor (xs p₁).par (xs q₁).par && xor (xs p₂).par (xs q₂).par)
        (pullQuad xs p₁ q₁ p₂ q₂ h12 h13 h23 h14 h24 h34) := by
  rw [pullQuad_swap23 xs p₂ p₁ q₂ q₁ h13.symm h34 h14 h23.symm h12 h24.symm,
      pullQuad_swap34 xs p₂ p₁ q₁ q₂ h13.symm h23.symm h12 h34 h14 h24,
      pullQuad_swap12 xs p₁ p₂ q₁ q₂ h13 h12 h23.symm h14 h34 h24,
      pullQuad_swap23 xs p₁ q₁ p₂ q₂ h12 h13 h23 h14 h24 h34]
  cases (xs p₁).par <;> cases (xs q₁).par <;> cases (xs p₂).par <;> cases (xs q₂).par <;>
    cases pullQuad xs p₁ q₁ p₂ q₂ h12 h13 h23 h14 h24 h34 <;> rfl

private lemma modFinSum_comm {R : CommRingData} (M : RMod R) {m n : Nat}
    (f : Fin m → Fin n → M.Carrier) :
    modFinSum M (fun i => modFinSum M (fun j => f i j)) =
      modFinSum M (fun j => modFinSum M (fun i => f i j)) := by
  induction m with
  | zero => exact (modFinSum_zero M n).symm
  | succ m' ih =>
    change M.add (modFinSum M (fun j => f 0 j))
      (modFinSum M (fun i' => modFinSum M (fun j => f i'.succ j))) = _
    rw [ih (fun i' j => f i'.succ j), ← modFinSum_add]
    rfl

private lemma dTrivRaw_dTrivRaw_eq_zero {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R)
    {n : Nat} (f : (Fin n → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f) :
    dTrivRaw L M (dTrivRaw L M f) = fun _ => M.zero := by
  funext xs
  cases n with
  | zero =>
    simp only [dTrivRaw]
    have h0 : modFinSum M (fun i : Fin 2 => modFinSum M (fun j' : Fin 1 =>
        if i.val ≤ j'.val then signSmul M (pullPairSignBool xs i j') M.zero else M.zero)) = M.zero := by
      refine (modFinSum_congr M (fun i => ?_)).trans (modFinSum_zero M 2)
      refine (modFinSum_congr M (fun j' => ?_)).trans (modFinSum_zero M 1)
      by_cases h : i.val ≤ j'.val
      · rw [if_pos h, signSmul_zero]
      · rw [if_neg h]
    rw [h0, mod_neg_zero]
  | succ m =>
    simp only [dTrivRaw]
    -- Double negation cancels: M.neg (∑ signSmul (M.neg (∑ ...))) = ∑ ∑ ...
    have hneg : ∀ (g : Fin (m + 3) → M.Carrier),
        M.neg (modFinSum M (fun i => M.neg (g i))) = modFinSum M g := by
      intro g; rw [modFinSum_neg, mod_neg_neg]
    have hstep1 : M.neg (modFinSum M (fun i₁ : Fin (m + 3) =>
        modFinSum M (fun j₁ : Fin (m + 2) =>
          if i₁.val ≤ j₁.val then
            signSmul M (pullPairSignBool xs i₁ j₁)
              (M.neg (modFinSum M (fun i₂ : Fin (m + 2) =>
                modFinSum M (fun j₂ : Fin (m + 1) =>
                  if i₂.val ≤ j₂.val then
                    signSmul M (pullPairSignBool (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) i₂ j₂)
                      (f (finCons (homBracket L (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)) i₂)
                        (finRemove i₂ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) j₂))
                        (finRemove j₂ (finRemove i₂ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)))))))
                  else M.zero))))
          else M.zero))) =
      modFinSum M (fun i₁ : Fin (m + 3) =>
        modFinSum M (fun j₁ : Fin (m + 2) =>
          if i₁.val ≤ j₁.val then
            signSmul M (pullPairSignBool xs i₁ j₁)
              (modFinSum M (fun i₂ : Fin (m + 2) =>
                modFinSum M (fun j₂ : Fin (m + 1) =>
                  if i₂.val ≤ j₂.val then
                    signSmul M (pullPairSignBool (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) i₂ j₂)
                      (f (finCons (homBracket L (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)) i₂)
                        (finRemove i₂ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) j₂))
                        (finRemove j₂ (finRemove i₂ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)))))))
                  else M.zero)))
          else M.zero)) := by
      refine Eq.trans ?_ (hneg _)
      congr 1
      apply modFinSum_congr M; intro i₁
      refine Eq.trans ?_ (modFinSum_neg M _)
      apply modFinSum_congr M; intro j₁
      by_cases hle : i₁.val ≤ j₁.val
      · rw [if_pos hle, if_pos hle, signSmul_neg]
      · rw [if_neg hle, if_neg hle, mod_neg_zero]
    rw [hstep1]
    -- Split the inner i₂ : Fin (m + 2) sum into i₂ = 0 (Part A) and i₂ = k₂.succ (Part B)
    have hsplit : modFinSum M (fun i₁ : Fin (m + 3) =>
        modFinSum M (fun j₁ : Fin (m + 2) =>
          if i₁.val ≤ j₁.val then
            signSmul M (pullPairSignBool xs i₁ j₁)
              (modFinSum M (fun i₂ : Fin (m + 2) =>
                modFinSum M (fun j₂ : Fin (m + 1) =>
                  if i₂.val ≤ j₂.val then
                    signSmul M (pullPairSignBool (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) i₂ j₂)
                      (f (finCons (homBracket L (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)) i₂)
                        (finRemove i₂ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) j₂))
                        (finRemove j₂ (finRemove i₂ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)))))))
                  else M.zero)))
          else M.zero)) =
      M.add
        (modFinSum M (fun i₁ : Fin (m + 3) =>
          modFinSum M (fun j₁ : Fin (m + 2) =>
            if i₁.val ≤ j₁.val then
              modFinSum M (fun j₂ : Fin (m + 1) =>
                signSmul M (xor (pullPairSignBool xs i₁ j₁) (pullSignBool (finRemove j₁ (finRemove i₁ xs)) j₂))
                  (f (finCons (homBracket L (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs) j₂))
                    (finRemove j₂ (finRemove j₁ (finRemove i₁ xs))))))
            else M.zero)))
        (modFinSum M (fun i₁ : Fin (m + 3) =>
          modFinSum M (fun j₁ : Fin (m + 2) =>
            if i₁.val ≤ j₁.val then
              modFinSum M (fun k₂ : Fin (m + 1) =>
                modFinSum M (fun j₂ : Fin (m + 1) =>
                  if k₂.val + 1 ≤ j₂.val then
                    signSmul M (xor (pullPairSignBool xs i₁ j₁)
                        (pullPairSignBool (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) k₂.succ j₂))
                      (f (finCons (homBracket L (finRemove j₁ (finRemove i₁ xs) k₂)
                          (finRemove k₂.succ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) j₂))
                        (finRemove j₂ (finRemove k₂.succ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)))))))
                  else M.zero))
            else M.zero))) := by
      rw [← modFinSum_add]
      apply modFinSum_congr M; intro i₁
      rw [← modFinSum_add]
      apply modFinSum_congr M; intro j₁
      by_cases hle : i₁.val ≤ j₁.val
      · rw [if_pos hle, if_pos hle, if_pos hle]
        change signSmul M _ (M.add _ _) = _
        rw [signSmul_add]
        congr 1
        · rw [← modFinSum_signSmul]
          apply modFinSum_congr M; intro j₂
          rw [if_pos (Nat.zero_le j₂.val)]
          rw [pullPairSignBool_finCons_zero, signSmul_xor]
          rfl
        · rw [← modFinSum_signSmul]
          apply modFinSum_congr M; intro k₂
          rw [← modFinSum_signSmul]
          apply modFinSum_congr M; intro j₂
          change signSmul M _ (if k₂.val + 1 ≤ j₂.val then _ else M.zero) = _
          by_cases hk : k₂.val + 1 ≤ j₂.val
          · rw [if_pos hk, if_pos hk, signSmul_xor]; rfl
          · rw [if_neg hk, if_neg hk, signSmul_zero]
      · rw [if_neg hle, if_neg hle, if_neg hle, M.zero_add]
    rw [hsplit]
    -- Part A = 0 (super-Jacobi)
    have hPartA : modFinSum M (fun i₁ : Fin (m + 3) =>
        modFinSum M (fun j₁ : Fin (m + 2) =>
          if i₁.val ≤ j₁.val then
            modFinSum M (fun j₂ : Fin (m + 1) =>
              signSmul M (xor (pullPairSignBool xs i₁ j₁) (pullSignBool (finRemove j₁ (finRemove i₁ xs)) j₂))
                (f (finCons (homBracket L (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs) j₂))
                  (finRemove j₂ (finRemove j₁ (finRemove i₁ xs))))))
          else M.zero)) = M.zero := by
      -- Unskip j₂ (twice) and j₁ (once) to (p, q, r : Fin (m + 3))
      let F : Fin (m + 3) → Fin (m + 3) → Fin (m + 3) → M.Carrier :=
        fun p q r =>
          if h : p ≠ q ∧ p ≠ r ∧ q ≠ r then
            signSmul M (pullTriple xs p q r h.1 h.2.1 h.2.2)
              (f (finCons (homBracket L (homBracket L (xs p) (xs q)) (xs r))
                (finRemove3 xs p q r h.1 h.2.1 h.2.2)))
          else M.zero
      have hunskip : modFinSum M (fun i₁ : Fin (m + 3) =>
          modFinSum M (fun j₁ : Fin (m + 2) =>
            if i₁.val ≤ j₁.val then
              modFinSum M (fun j₂ : Fin (m + 1) =>
                signSmul M (xor (pullPairSignBool xs i₁ j₁) (pullSignBool (finRemove j₁ (finRemove i₁ xs)) j₂))
                  (f (finCons (homBracket L (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs) j₂))
                    (finRemove j₂ (finRemove j₁ (finRemove i₁ xs))))))
            else M.zero)) =
        modFinSum M (fun p : Fin (m + 3) =>
          modFinSum M (fun q : Fin (m + 3) =>
            modFinSum M (fun r : Fin (m + 3) =>
              if p.val < q.val then F p q r else M.zero))) := by
        apply modFinSum_congr M; intro p
        rw [modFinSum_unskip M p]
        apply modFinSum_congr M; intro q
        by_cases hpq : q = p
        · rw [dif_pos hpq]
          symm
          refine (modFinSum_congr M (fun r => by
            rw [if_neg (by subst hpq; exact Nat.lt_irrefl _)])).trans (modFinSum_zero M (m + 3))
        · rw [dif_neg hpq]
          by_cases hlt : p.val < q.val
          · have hle : p.val ≤ (finUnSkip p q hpq).val := by
              rw [finUnSkip_val_gt p q hpq hlt]; omega
            rw [if_pos hle]
            rw [modFinSum_unskip M (finUnSkip p q hpq), modFinSum_unskip M p]
            apply modFinSum_congr M; intro r
            rw [if_pos hlt]
            by_cases hpr : r = p
            · rw [dif_pos hpr]; simp only [F, dif_neg (fun (h : p ≠ q ∧ p ≠ r ∧ q ≠ r) => h.2.1 hpr.symm)]
            · rw [dif_neg hpr]
              by_cases hqr : finUnSkip p r hpr = finUnSkip p q hpq
              · rw [dif_pos hqr]
                have hreq : q = r := by
                  have := congrArg (finSkip p) hqr; rw [finSkip_finUnSkip, finSkip_finUnSkip] at this; exact this.symm
                simp only [F, dif_neg (fun (h : p ≠ q ∧ p ≠ r ∧ q ≠ r) => h.2.2 hreq)]
              · rw [dif_neg hqr]
                have hqne : q ≠ r := fun h => hqr (by subst h; rfl)
                have hall : p ≠ q ∧ p ≠ r ∧ q ≠ r := ⟨Ne.symm hpq, Ne.symm hpr, hqne⟩
                simp only [F, dif_pos hall]
                have hxq : finRemove p xs (finUnSkip p q hpq) = xs q := by
                  change xs (finSkip p (finUnSkip p q hpq)) = xs q; rw [finSkip_finUnSkip]
                have hxr : finRemove (finUnSkip p q hpq) (finRemove p xs) (finUnSkip (finUnSkip p q hpq) (finUnSkip p r hpr) hqr) = xs r := by
                  exact finRemove2_apply_finUnSkip2 xs p q r hall.1 hall.2.1 hall.2.2
                rw [hxq, hxr]; rfl
          · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h.symm)
            have hle : ¬ (p.val ≤ (finUnSkip p q hpq).val) := by
              rw [finUnSkip_val_lt p q hpq (by omega)]; omega
            rw [if_neg hle]
            symm
            refine (modFinSum_congr M (fun r => if_neg hlt)).trans (modFinSum_zero M (m + 3))
      rw [hunskip]
      -- Split `p < q` into three disjoint cases: (1) p < q < r, (2) p < r < q, (3) r < p < q
      have hsplit3 : modFinSum M (fun p : Fin (m + 3) =>
          modFinSum M (fun q : Fin (m + 3) =>
            modFinSum M (fun r : Fin (m + 3) => if p.val < q.val then F p q r else M.zero))) =
        M.add
          (M.add
            (modFinSum M (fun p : Fin (m + 3) => modFinSum M (fun q : Fin (m + 3) => modFinSum M (fun r : Fin (m + 3) =>
              if p.val < q.val ∧ q.val < r.val then F p q r else M.zero))))
            (modFinSum M (fun p : Fin (m + 3) => modFinSum M (fun q : Fin (m + 3) => modFinSum M (fun r : Fin (m + 3) =>
              if p.val < r.val ∧ r.val < q.val then F p q r else M.zero)))))
          (modFinSum M (fun p : Fin (m + 3) => modFinSum M (fun q : Fin (m + 3) => modFinSum M (fun r : Fin (m + 3) =>
            if r.val < p.val ∧ p.val < q.val then F p q r else M.zero)))) := by
        rw [← modFinSum_add, ← modFinSum_add]
        apply modFinSum_congr M; intro p
        rw [← modFinSum_add, ← modFinSum_add]
        apply modFinSum_congr M; intro q
        rw [← modFinSum_add, ← modFinSum_add]
        apply modFinSum_congr M; intro r
        by_cases hpq : p.val < q.val
        · rw [if_pos hpq]
          by_cases h1 : q.val < r.val
          · rw [if_pos ⟨hpq, h1⟩, if_neg (by omega), if_neg (by omega), mod_add_zero, mod_add_zero]
          · by_cases h2 : p.val < r.val ∧ r.val < q.val
            · rw [if_neg (by omega), if_pos h2, if_neg (by omega), M.zero_add, mod_add_zero]
            · by_cases h3 : r.val < p.val
              · rw [if_neg (by omega), if_neg h2, if_pos ⟨h3, hpq⟩, M.zero_add, M.zero_add]
              · have hF0 : F p q r = M.zero := by
                  simp only [F, dif_neg (fun (h : p ≠ q ∧ p ≠ r ∧ q ≠ r) => by
                    have h1' : p.val ≠ r.val := fun he => h.2.1 (Fin.ext he)
                    have h2' : q.val ≠ r.val := fun he => h.2.2 (Fin.ext he)
                    omega)]
                rw [hF0, if_neg (by omega), if_neg h2, if_neg (by omega), M.zero_add, M.zero_add]
        · rw [if_neg hpq, if_neg (by omega), if_neg (by omega), if_neg (by omega), M.zero_add, M.zero_add]
      rw [hsplit3]
      -- Reindex sum 2 (swap q ↔ r) and sum 3 (cycle (p,q,r) → (r,p,q))
      have hre2 : modFinSum M (fun p : Fin (m + 3) => modFinSum M (fun q : Fin (m + 3) => modFinSum M (fun r : Fin (m + 3) =>
            if p.val < r.val ∧ r.val < q.val then F p q r else M.zero))) =
          modFinSum M (fun a : Fin (m + 3) => modFinSum M (fun b : Fin (m + 3) => modFinSum M (fun c : Fin (m + 3) =>
            if a.val < b.val ∧ b.val < c.val then F a c b else M.zero))) := by
        apply modFinSum_congr M; intro a
        exact modFinSum_comm M (fun q r => if a.val < r.val ∧ r.val < q.val then F a q r else M.zero)
      have hre3 : modFinSum M (fun p : Fin (m + 3) => modFinSum M (fun q : Fin (m + 3) => modFinSum M (fun r : Fin (m + 3) =>
            if r.val < p.val ∧ p.val < q.val then F p q r else M.zero))) =
          modFinSum M (fun a : Fin (m + 3) => modFinSum M (fun b : Fin (m + 3) => modFinSum M (fun c : Fin (m + 3) =>
            if a.val < b.val ∧ b.val < c.val then F b c a else M.zero))) := by
        exact Eq.trans
          (modFinSum_congr M (fun p => modFinSum_comm M (fun q r => if r.val < p.val ∧ p.val < q.val then F p q r else M.zero)))
          (modFinSum_comm M (fun p r => modFinSum M (fun q => if r.val < p.val ∧ p.val < q.val then F p q r else M.zero)))
      rw [hre2, hre3, ← modFinSum_add, ← modFinSum_add]
      refine (modFinSum_congr M (fun a => ?_)).trans (modFinSum_zero M (m + 3))
      rw [← modFinSum_add, ← modFinSum_add]
      refine (modFinSum_congr M (fun b => ?_)).trans (modFinSum_zero M (m + 3))
      rw [← modFinSum_add, ← modFinSum_add]
      refine (modFinSum_congr M (fun c => ?_)).trans (modFinSum_zero M (m + 3))
      by_cases habc : a.val < b.val ∧ b.val < c.val
      · rw [if_pos habc, if_pos habc, if_pos habc]
        have hab : a ≠ b := fun h => by subst h; omega
        have hac : a ≠ c := fun h => by subst h; omega
        have hbc : b ≠ c := fun h => by subst h; omega
        have h1 : a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨hab, hac, hbc⟩
        have h2 : a ≠ c ∧ a ≠ b ∧ c ≠ b := ⟨hac, hab, hbc.symm⟩
        have h3 : b ≠ c ∧ b ≠ a ∧ c ≠ a := ⟨hbc, hab.symm, hac.symm⟩
        simp only [F, dif_pos h1, dif_pos h2, dif_pos h3]
        rw [← finRemove3_swap23 xs a b c hab hac hbc,
            ← finRemove3_cycle xs b c a hbc hab.symm hac.symm,
            pullTriple_swap23 xs a b c hab hac hbc]
        -- Wait: pullTriple_cycle gives pullTriple c a b, we want pullTriple b c a!
        -- Let's rewrite pullTriple b c a = pullTriple_cycle applied to (b, c, a)? No:
        -- pullTriple_cycle (b, c, a) gives pullTriple a b c = (a.par && (b.par ^^ c.par)) ^^ pullTriple b c a!
        have hp3 : pullTriple xs b c a hbc hab.symm hac.symm =
            xor ((xs a).par && xor (xs b).par (xs c).par) (pullTriple xs a b c hab hac hbc) := by
          have hc := pullTriple_cycle xs b c a hbc hab.symm hac.symm
          rw [hc]
          cases (xs a).par <;> cases (xs b).par <;> cases (xs c).par <;>
            cases pullTriple xs b c a hbc hab.symm hac.symm <;> rfl
        rw [hp3]
        -- Factor out signSmul M (pullTriple xs a b c ...)
        have hfac : ∀ (s b2 b3 : Bool) (u v w : M.Carrier),
            M.add (M.add (signSmul M s u) (signSmul M (xor b2 s) v)) (signSmul M (xor b3 s) w) =
            signSmul M s (M.add (M.add u (signSmul M b2 v)) (signSmul M b3 w)) := by
          intro s b2 b3 u v w
          rw [signSmul_add, signSmul_add, signSmul_xor, signSmul_xor, Bool.xor_comm s b2, Bool.xor_comm s b3]
        rw [hfac, superAlt_jacobi_sum_zero L M f hf, signSmul_zero]
      · rw [if_neg habc, if_neg habc, if_neg habc, M.zero_add, M.zero_add]
    -- Part B = 0 (disjoint pairs)
    have hPartB : modFinSum M (fun i₁ : Fin (m + 3) =>
        modFinSum M (fun j₁ : Fin (m + 2) =>
          if i₁.val ≤ j₁.val then
            modFinSum M (fun k₂ : Fin (m + 1) =>
              modFinSum M (fun j₂ : Fin (m + 1) =>
                if k₂.val + 1 ≤ j₂.val then
                  signSmul M (xor (pullPairSignBool xs i₁ j₁)
                      (pullPairSignBool (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) k₂.succ j₂))
                    (f (finCons (homBracket L (finRemove j₁ (finRemove i₁ xs) k₂)
                        (finRemove k₂.succ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) j₂))
                      (finRemove j₂ (finRemove k₂.succ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)))))))
                else M.zero))
          else M.zero)) = M.zero := by
      cases m with
      | zero =>
        -- m = 0: k₂ : Fin 1 has k₂.val = 0, j₂ : Fin 1 has j₂.val = 0, so ¬ (k₂.val + 1 ≤ j₂.val)
        refine (modFinSum_congr M (fun i₁ => ?_)).trans (modFinSum_zero M 3)
        refine (modFinSum_congr M (fun j₁ => ?_)).trans (modFinSum_zero M 2)
        by_cases hle : i₁.val ≤ j₁.val
        · rw [if_pos hle]
          refine (modFinSum_congr M (fun k₂ => ?_)).trans (modFinSum_zero M 1)
          refine (modFinSum_congr M (fun j₂ => ?_)).trans (modFinSum_zero M 1)
          rw [if_neg (by omega)]
        · rw [if_neg hle]
      | succ m' =>
        -- Now xs : Fin (m' + 4) → HomInput L, j₂ = l₂.succ for l₂ : Fin (m' + 1)
        let G : Fin (m' + 4) → Fin (m' + 4) → Fin (m' + 4) → Fin (m' + 4) → M.Carrier :=
          fun p₁ q₁ p₂ q₂ =>
            if h : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂ then
              signSmul M (xor (xor (xs p₂).par (xs q₂).par && xor (xs p₁).par (xs q₁).par)
                  (pullQuad xs p₁ q₁ p₂ q₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))
                (f (finCons (homBracket L (xs p₂) (xs q₂))
                  (finCons (homBracket L (xs p₁) (xs q₁))
                    (finRemove4 xs p₁ q₁ p₂ q₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))))
            else M.zero
        have hunskip4 : modFinSum M (fun i₁ : Fin (m' + 4) =>
            modFinSum M (fun j₁ : Fin (m' + 3) =>
              if i₁.val ≤ j₁.val then
                modFinSum M (fun k₂ : Fin (m' + 2) =>
                  modFinSum M (fun j₂ : Fin (m' + 2) =>
                    if k₂.val + 1 ≤ j₂.val then
                      signSmul M (xor (pullPairSignBool xs i₁ j₁)
                          (pullPairSignBool (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) k₂.succ j₂))
                        (f (finCons (homBracket L (finRemove j₁ (finRemove i₁ xs) k₂)
                            (finRemove k₂.succ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs))) j₂))
                          (finRemove j₂ (finRemove k₂.succ (finCons (homBracket L (xs i₁) (finRemove i₁ xs j₁)) (finRemove j₁ (finRemove i₁ xs)))))))
                    else M.zero))
              else M.zero)) =
          modFinSum M (fun p₁ : Fin (m' + 4) =>
            modFinSum M (fun q₁ : Fin (m' + 4) =>
              modFinSum M (fun p₂ : Fin (m' + 4) =>
                modFinSum M (fun q₂ : Fin (m' + 4) =>
                  if p₁.val < q₁.val ∧ p₂.val < q₂.val then G p₁ q₁ p₂ q₂ else M.zero)))) := by
          apply modFinSum_congr M; intro p₁
          rw [modFinSum_unskip M p₁]
          apply modFinSum_congr M; intro q₁
          by_cases hq1 : q₁ = p₁
          · rw [dif_pos hq1]
            symm
            refine (modFinSum_congr M (fun p₂ => ?_)).trans (modFinSum_zero M (m' + 4))
            refine (modFinSum_congr M (fun q₂ => by rw [if_neg (by subst hq1; omega)])).trans (modFinSum_zero M (m' + 4))
          · rw [dif_neg hq1]
            by_cases hlt1 : p₁.val < q₁.val
            · have hle1 : p₁.val ≤ (finUnSkip p₁ q₁ hq1).val := by
                rw [finUnSkip_val_gt p₁ q₁ hq1 hlt1]; omega
              rw [if_pos hle1]
              -- First peel off j₂ = 0 (always 0 since ¬ (k₂ + 1 ≤ 0)), leaving l₂ : Fin (m' + 1)
              have hpeel : ∀ k₂ : Fin (m' + 2),
                  modFinSum M (fun j₂ : Fin (m' + 2) =>
                    if k₂.val + 1 ≤ j₂.val then
                      signSmul M (xor (pullPairSignBool xs p₁ (finUnSkip p₁ q₁ hq1))
                          (pullPairSignBool (finCons (homBracket L (xs p₁) (finRemove p₁ xs (finUnSkip p₁ q₁ hq1))) (finRemove (finUnSkip p₁ q₁ hq1) (finRemove p₁ xs))) k₂.succ j₂))
                        (f (finCons (homBracket L (finRemove (finUnSkip p₁ q₁ hq1) (finRemove p₁ xs) k₂)
                            (finRemove k₂.succ (finCons (homBracket L (xs p₁) (finRemove p₁ xs (finUnSkip p₁ q₁ hq1))) (finRemove (finUnSkip p₁ q₁ hq1) (finRemove p₁ xs))) j₂))
                          (finRemove j₂ (finRemove k₂.succ (finCons (homBracket L (xs p₁) (finRemove p₁ xs (finUnSkip p₁ q₁ hq1))) (finRemove (finUnSkip p₁ q₁ hq1) (finRemove p₁ xs)))))))
                    else M.zero) =
                  modFinSum M (fun l₂ : Fin (m' + 1) =>
                    if k₂.val ≤ l₂.val then
                      signSmul M (xor (xor (finRemove2 xs p₁ q₁ (Ne.symm hq1) k₂).par (finRemove k₂ (finRemove2 xs p₁ q₁ (Ne.symm hq1)) l₂).par && xor (xs p₁).par (xs q₁).par)
                          (xor (pullPair2 xs p₁ q₁ (Ne.symm hq1)) (pullPairSignBool (finRemove2 xs p₁ q₁ (Ne.symm hq1)) k₂ l₂)))
                        (f (finCons (homBracket L (finRemove2 xs p₁ q₁ (Ne.symm hq1) k₂) (finRemove k₂ (finRemove2 xs p₁ q₁ (Ne.symm hq1)) l₂))
                          (finCons (homBracket L (xs p₁) (xs q₁)) (finRemove l₂ (finRemove k₂ (finRemove2 xs p₁ q₁ (Ne.symm hq1)))))))
                    else M.zero) := by
                intro k₂
                change M.add (if k₂.val + 1 ≤ 0 then _ else M.zero) _ = _
                rw [if_neg (by omega), M.zero_add]
                apply modFinSum_congr M; intro l₂
                have hxq1 : finRemove p₁ xs (finUnSkip p₁ q₁ hq1) = xs q₁ := by
                  change xs (finSkip p₁ (finUnSkip p₁ q₁ hq1)) = xs q₁; rw [finSkip_finUnSkip]
                change (if k₂.val + 1 ≤ l₂.val + 1 then _ else M.zero) = _
                by_cases hkl : k₂.val ≤ l₂.val
                · rw [if_pos (Nat.succ_le_succ hkl), if_pos hkl, hxq1]
                  rw [pullPairSignBool_finCons_succ, finRemove_finCons_succ, finRemove_finCons_succ]
                  rw [Bool.and_comm (homBracket L (xs p₁) (xs q₁)).par]
                  change signSmul M (xor (pullPair2 xs p₁ q₁ (Ne.symm hq1)) (xor (xor (finRemove2 xs p₁ q₁ (Ne.symm hq1) k₂).par (finRemove k₂ (finRemove2 xs p₁ q₁ (Ne.symm hq1)) l₂).par && xor (xs p₁).par (xs q₁).par) (pullPairSignBool (finRemove2 xs p₁ q₁ (Ne.symm hq1)) k₂ l₂))) _ = _
                  rw [← Bool.xor_assoc, Bool.xor_comm (pullPair2 xs p₁ q₁ (Ne.symm hq1)), Bool.xor_assoc]
                  rfl
                · rw [if_neg (by omega), if_neg hkl]
              refine (modFinSum_congr M hpeel).trans ?_
              -- Now unskip k₂ (twice) and l₂ (three times)
              rw [modFinSum_unskip M (finUnSkip p₁ q₁ hq1), modFinSum_unskip M p₁]
              apply modFinSum_congr M; intro p₂
              by_cases hp2 : p₂ = p₁
              · rw [dif_pos hp2]
                symm
                refine (modFinSum_congr M (fun q₂ => by
                  by_cases h : p₁.val < q₁.val ∧ p₂.val < q₂.val
                  · rw [if_pos h]; simp only [G, dif_neg (fun (hc : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂) => hc.2.1 hp2.symm)]
                  · rw [if_neg h])).trans (modFinSum_zero M (m' + 4))
              · rw [dif_neg hp2]
                by_cases hq1p2 : finUnSkip p₁ p₂ hp2 = finUnSkip p₁ q₁ hq1
                · rw [dif_pos hq1p2]
                  have heq : q₁ = p₂ := by
                    have := congrArg (finSkip p₁) hq1p2; rw [finSkip_finUnSkip, finSkip_finUnSkip] at this; exact this.symm
                  symm
                  refine (modFinSum_congr M (fun q₂ => by
                    by_cases h : p₁.val < q₁.val ∧ p₂.val < q₂.val
                    · rw [if_pos h]; simp only [G, dif_neg (fun (hc : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂) => hc.2.2.1 heq)]
                    · rw [if_neg h])).trans (modFinSum_zero M (m' + 4))
                · rw [dif_neg hq1p2]
                  have hq1p2' : q₁ ≠ p₂ := fun h => hq1p2 (by subst h; rfl)
                  rw [modFinSum_unskip M (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2'),
                      modFinSum_unskip M (finUnSkip p₁ q₁ hq1),
                      modFinSum_unskip M p₁]
                  apply modFinSum_congr M; intro q₂
                  by_cases hq2p1 : q₂ = p₁
                  · rw [dif_pos hq2p1]
                    by_cases h : p₁.val < q₁.val ∧ p₂.val < q₂.val
                    · rw [if_pos h]; simp only [G, dif_neg (fun (hc : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂) => hc.2.2.2.1 hq2p1.symm)]
                    · rw [if_neg h]
                  · rw [dif_neg hq2p1]
                    by_cases hq2q1 : finUnSkip p₁ q₂ hq2p1 = finUnSkip p₁ q₁ hq1
                    · rw [dif_pos hq2q1]
                      have heq : q₁ = q₂ := by
                        have := congrArg (finSkip p₁) hq2q1; rw [finSkip_finUnSkip, finSkip_finUnSkip] at this; exact this.symm
                      by_cases h : p₁.val < q₁.val ∧ p₂.val < q₂.val
                      · rw [if_pos h]; simp only [G, dif_neg (fun (hc : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂) => hc.2.2.2.2.1 heq)]
                      · rw [if_neg h]
                    · rw [dif_neg hq2q1]
                      have hq1q2' : q₁ ≠ q₂ := fun h => hq2q1 (by subst h; rfl)
                      change (if h : finUnSkip2 p₁ q₁ q₂ (Ne.symm hq1) (Ne.symm hq2p1) hq1q2' =
                          finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2' then M.zero else _) = _
                      by_cases hq2p2 : finUnSkip2 p₁ q₁ q₂ (Ne.symm hq1) (Ne.symm hq2p1) hq1q2' =
                          finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2'
                      · rw [dif_pos hq2p2]
                        have heq : p₂ = q₂ := by
                          have h1 := congrArg (finSkip (finUnSkip p₁ q₁ hq1)) hq2p2
                          unfold finUnSkip2 at h1; rw [finSkip_finUnSkip, finSkip_finUnSkip] at h1
                          have h2 := congrArg (finSkip p₁) h1
                          rw [finSkip_finUnSkip, finSkip_finUnSkip] at h2; exact h2.symm
                        rw [if_neg (by subst heq; omega)]
                      · rw [dif_neg hq2p2]
                        have hp2q2' : p₂ ≠ q₂ := fun h => hq2p2 (by subst h; rfl)
                        have hord : (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2').val ≤
                            (finUnSkip3 p₁ q₁ p₂ q₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2' (Ne.symm hq2p1) hq1q2' hp2q2').val ↔
                            p₂.val < q₂.val := by
                          have hmono : (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2').val <
                              (finUnSkip2 p₁ q₁ q₂ (Ne.symm hq1) (Ne.symm hq2p1) hq1q2').val ↔ p₂.val < q₂.val := by
                            -- Order-preservation of finUnSkip twice
                            have hmono1 : ∀ {k : Nat} (i a b : Fin (k + 1)) (ha : a ≠ i) (hb : b ≠ i),
                                (finUnSkip i a ha).val < (finUnSkip i b hb).val ↔ a.val < b.val := by
                              intro k i a b ha hb
                              have hna : a.val ≠ i.val := fun h => ha (Fin.ext h)
                              have hnb : b.val ≠ i.val := fun h => hb (Fin.ext h)
                              by_cases h1 : a.val < i.val <;> by_cases h2 : b.val < i.val
                              · rw [finUnSkip_val_lt i a ha h1, finUnSkip_val_lt i b hb h2]
                              · rw [finUnSkip_val_lt i a ha h1, finUnSkip_val_gt i b hb (by omega)]; omega
                              · rw [finUnSkip_val_gt i a ha (by omega), finUnSkip_val_lt i b hb h2]; omega
                              · rw [finUnSkip_val_gt i a ha (by omega), finUnSkip_val_gt i b hb (by omega)]; omega
                            unfold finUnSkip2
                            rw [hmono1, hmono1]
                          unfold finUnSkip3
                          by_cases hlt2 : (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2').val <
                              (finUnSkip2 p₁ q₁ q₂ (Ne.symm hq1) (Ne.symm hq2p1) hq1q2').val
                          · rw [finUnSkip_val_gt _ _ _ hlt2]
                            constructor <;> intro _
                            · exact hmono.mp hlt2
                            · omega
                          · have hne2 : (finUnSkip2 p₁ q₁ q₂ (Ne.symm hq1) (Ne.symm hq2p1) hq1q2').val <
                                (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2').val := by
                              have : (finUnSkip2 p₁ q₁ q₂ (Ne.symm hq1) (Ne.symm hq2p1) hq1q2').val ≠
                                  (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2').val :=
                                fun h => hq2p2 (Fin.ext h)
                              omega
                            rw [finUnSkip_val_lt _ _ _ hne2]
                            constructor <;> intro h
                            · omega
                            · exact absurd (hmono.mpr h) hlt2
                        change (if (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2').val ≤
                            (finUnSkip3 p₁ q₁ p₂ q₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2' (Ne.symm hq2p1) hq1q2' hp2q2').val then _ else M.zero) = _
                        by_cases hlt2 : p₂.val < q₂.val
                        · rw [if_pos (hord.mpr hlt2), if_pos ⟨hlt1, hlt2⟩]
                          have hall : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂ :=
                            ⟨Ne.symm hq1, Ne.symm hp2, hq1p2', Ne.symm hq2p1, hq1q2', hp2q2'⟩
                          simp only [G, dif_pos hall]
                          have hxp2 : finRemove2 xs p₁ q₁ (Ne.symm hq1) (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2') = xs p₂ :=
                            finRemove2_apply_finUnSkip2 xs p₁ q₁ p₂ _ _ _
                          have hxq2 : finRemove (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2') (finRemove2 xs p₁ q₁ (Ne.symm hq1))
                              (finUnSkip3 p₁ q₁ p₂ q₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2' (Ne.symm hq2p1) hq1q2' hp2q2') = xs q₂ := by
                            unfold finUnSkip3
                            change finRemove2 xs p₁ q₁ (Ne.symm hq1) (finSkip (finUnSkip2 p₁ q₁ p₂ _ _ _) (finUnSkip (finUnSkip2 p₁ q₁ p₂ _ _ _) (finUnSkip2 p₁ q₁ q₂ _ _ _) _)) = xs q₂
                            rw [finSkip_finUnSkip]
                            exact finRemove2_apply_finUnSkip2 xs p₁ q₁ q₂ _ _ _
                          unfold finUnSkip2 at hxp2
                          have hxq2' : finRemove (finUnSkip (finUnSkip p₁ q₁ hq1) (finUnSkip p₁ p₂ hp2) hq1p2) (finRemove2 xs p₁ q₁ (Ne.symm hq1))
                              (finUnSkip (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2')
                                (finUnSkip (finUnSkip p₁ q₁ hq1) (finUnSkip p₁ q₂ hq2p1) hq2q1) hq2p2) = xs q₂ := hxq2
                          rw [hxp2, hxq2']
                          have hq_sign : xor (pullPair2 xs p₁ q₁ (Ne.symm hq1))
                              (pullPairSignBool (finRemove2 xs p₁ q₁ (Ne.symm hq1))
                                (finUnSkip (finUnSkip p₁ q₁ hq1) (finUnSkip p₁ p₂ hp2) hq1p2)
                                (finUnSkip (finUnSkip2 p₁ q₁ p₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2')
                                  (finUnSkip (finUnSkip p₁ q₁ hq1) (finUnSkip p₁ q₂ hq2p1) hq2q1) hq2p2)) =
                              pullQuad xs p₁ q₁ p₂ q₂ (Ne.symm hq1) (Ne.symm hp2) hq1p2' (Ne.symm hq2p1) hq1q2' hp2q2' := by
                            unfold pullQuad pullTriple pullPairSignBool
                            exact (Bool.xor_assoc _ _ _).symm
                          rw [hq_sign]; rfl
                        · rw [if_neg (fun h => hlt2 (hord.mp h)), if_neg (fun h => hlt2 h.2)]
            · have hne1 : p₁.val ≠ q₁.val := fun h => hq1 (Fin.ext h.symm)
              have hle1 : ¬ (p₁.val ≤ (finUnSkip p₁ q₁ hq1).val) := by
                rw [finUnSkip_val_lt p₁ q₁ hq1 (by omega)]; omega
              rw [if_neg hle1]
              symm
              refine (modFinSum_congr M (fun p₂ => ?_)).trans (modFinSum_zero M (m' + 4))
              refine (modFinSum_congr M (fun q₂ => if_neg (fun h => hlt1 h.1))).trans (modFinSum_zero M (m' + 4))
        rw [hunskip4]
        -- Split into p₁ < p₂ and p₂ < p₁, swap (p₁, q₁) ↔ (p₂, q₂) on second half, cancel pointwise!
        have hsplit2 : modFinSum M (fun p₁ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) =>
            modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
              if p₁.val < q₁.val ∧ p₂.val < q₂.val then G p₁ q₁ p₂ q₂ else M.zero)))) =
          M.add
            (modFinSum M (fun p₁ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) =>
              modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
                if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₁.val < p₂.val then G p₁ q₁ p₂ q₂ else M.zero)))))
            (modFinSum M (fun p₁ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) =>
              modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
                if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero))))) := by
          rw [← modFinSum_add]; apply modFinSum_congr M; intro p₁
          rw [← modFinSum_add]; apply modFinSum_congr M; intro q₁
          rw [← modFinSum_add]; apply modFinSum_congr M; intro p₂
          rw [← modFinSum_add]; apply modFinSum_congr M; intro q₂
          by_cases h12 : p₁.val < q₁.val ∧ p₂.val < q₂.val
          · rw [if_pos h12]
            by_cases hlt : p₁.val < p₂.val
            · rw [if_pos ⟨h12.1, h12.2, hlt⟩, if_neg (by omega), mod_add_zero]
            · by_cases hgt : p₂.val < p₁.val
              · rw [if_neg (by omega), if_pos ⟨h12.1, h12.2, hgt⟩, M.zero_add]
              · have heq : p₁ = p₂ := Fin.ext (by omega)
                rw [if_neg (by omega), if_neg (by omega), M.zero_add]
                simp only [G, dif_neg (fun (h : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂) => h.2.1 heq)]
          · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1, h.2.1⟩), if_neg (fun h => h12 ⟨h.1, h.2.1⟩), M.zero_add]
        rw [hsplit2]
        have hswap : modFinSum M (fun p₁ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) =>
            modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
              if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))) =
          modFinSum M (fun p₁ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) =>
            modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
              if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₁.val < p₂.val then G p₂ q₂ p₁ q₁ else M.zero)))) := by
          -- Swap (p₁, q₁) ↔ (p₂, q₂) via modFinSum_comm
          have s1 : modFinSum M (fun p₁ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) =>
              modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
                if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))) =
            modFinSum M (fun p₁ : Fin (m' + 4) => modFinSum M (fun p₂ : Fin (m' + 4) =>
              modFinSum M (fun q₁ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
                if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))) :=
            modFinSum_congr M (fun p₁ => modFinSum_comm M (fun q₁ p₂ => modFinSum M (fun q₂ =>
              if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))
          have s2 := modFinSum_comm M (fun p₁ p₂ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
              if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))
          have s3 : modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun p₁ : Fin (m' + 4) =>
              modFinSum M (fun q₁ : Fin (m' + 4) => modFinSum M (fun q₂ : Fin (m' + 4) =>
                if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))) =
            modFinSum M (fun p₂ : Fin (m' + 4) => modFinSum M (fun p₁ : Fin (m' + 4) =>
              modFinSum M (fun q₂ : Fin (m' + 4) => modFinSum M (fun q₁ : Fin (m' + 4) =>
                if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))) :=
            modFinSum_congr M (fun p₂ => modFinSum_congr M (fun p₁ => modFinSum_comm M (fun q₁ q₂ =>
              if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero)))
          refine s1.trans (s2.trans (s3.trans ?_))
          apply modFinSum_congr M; intro p₂
          refine (modFinSum_comm M (fun p₁ q₂ => modFinSum M (fun q₁ =>
            if p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₂.val < p₁.val then G p₁ q₁ p₂ q₂ else M.zero))).trans ?_
          apply modFinSum_congr M; intro q₂; apply modFinSum_congr M; intro p₁; apply modFinSum_congr M; intro q₁
          by_cases h : p₂.val < q₂.val ∧ p₁.val < q₁.val ∧ p₂.val < p₁.val
          · rw [if_pos ⟨h.2.1, h.1, h.2.2⟩, if_pos h]
          · rw [if_neg (fun hc => h ⟨hc.2.1, hc.1, hc.2.2⟩), if_neg h]
        rw [hswap, ← modFinSum_add]
        refine (modFinSum_congr M (fun p₁ => ?_)).trans (modFinSum_zero M (m' + 4))
        rw [← modFinSum_add]
        refine (modFinSum_congr M (fun q₁ => ?_)).trans (modFinSum_zero M (m' + 4))
        rw [← modFinSum_add]
        refine (modFinSum_congr M (fun p₂ => ?_)).trans (modFinSum_zero M (m' + 4))
        rw [← modFinSum_add]
        refine (modFinSum_congr M (fun q₂ => ?_)).trans (modFinSum_zero M (m' + 4))
        by_cases hcond : p₁.val < q₁.val ∧ p₂.val < q₂.val ∧ p₁.val < p₂.val
        · rw [if_pos hcond, if_pos hcond]
          by_cases hdisj : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂
          · have hdisj' : p₂ ≠ q₂ ∧ p₂ ≠ p₁ ∧ q₂ ≠ p₁ ∧ p₂ ≠ q₁ ∧ q₂ ≠ q₁ ∧ p₁ ≠ q₁ :=
              ⟨hdisj.2.2.2.2.2, hdisj.2.1.symm, hdisj.2.2.2.1.symm, hdisj.2.2.1.symm, hdisj.2.2.2.2.1.symm, hdisj.1⟩
            simp only [G, dif_pos hdisj, dif_pos hdisj']
            rw [← finRemove4_swapPairs xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2,
                pullQuad_swapPairs xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2]
            -- Swap slots 0 and 1 in the second term using hf.2.2
            have hsw0 : finCons (homBracket L (xs p₁) (xs q₁)) (finCons (homBracket L (xs p₂) (xs q₂))
                (finRemove4 xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2)) =
              finSwapAdj (finCons (homBracket L (xs p₂) (xs q₂)) (finCons (homBracket L (xs p₁) (xs q₁))
                (finRemove4 xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2))) 0 (Nat.succ_lt_succ (Nat.zero_lt_succ m')) := by
              funext k; cases k using Fin.cases with
              | zero => simp only [finSwapAdj, Fin.val_zero, ite_true]; rfl
              | succ k' =>
                cases k' using Fin.cases with
                | zero => rfl
                | succ k'' =>
                  simp only [finSwapAdj, Fin.val_succ]
                  rw [if_neg (show ¬ (k''.val + 1 + 1 = 0) by omega),
                      if_neg (show ¬ (k''.val + 1 + 1 = 1) by omega)]
                  rfl
            rw [hsw0, hf.2.2, signSmul_xor]
            have hb_opp : xor (xor (xor (xs p₁).par (xs q₁).par && xor (xs p₂).par (xs q₂).par)
                  (xor (xor (xs p₁).par (xs q₁).par && xor (xs p₂).par (xs q₂).par)
                    (pullQuad xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2)))
                  (xor true (xor (xs p₂).par (xs q₂).par && xor (xs p₁).par (xs q₁).par)) =
                !(xor (xor (xs p₂).par (xs q₂).par && xor (xs p₁).par (xs q₁).par)
                  (pullQuad xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2)) := by
              cases (xs p₁).par <;> cases (xs q₁).par <;> cases (xs p₂).par <;> cases (xs q₂).par <;>
                cases pullQuad xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2 <;> rfl
            change M.add
              (signSmul M (xor (xor (xs p₂).par (xs q₂).par && xor (xs p₁).par (xs q₁).par)
                (pullQuad xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2)) _)
              (signSmul M (xor (xor (xor (xs p₁).par (xs q₁).par && xor (xs p₂).par (xs q₂).par)
                (xor (xor (xs p₁).par (xs q₁).par && xor (xs p₂).par (xs q₂).par)
                  (pullQuad xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2)))
                (xor true (xor (xs p₂).par (xs q₂).par && xor (xs p₁).par (xs q₁).par))) _) = M.zero
            rw [hb_opp]
            cases (xor (xor (xs p₂).par (xs q₂).par && xor (xs p₁).par (xs q₁).par)
                (pullQuad xs p₁ q₁ p₂ q₂ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2))
            · exact M.add_neg _
            · exact mod_neg_add M _
          · have hdisj' : ¬ (p₂ ≠ q₂ ∧ p₂ ≠ p₁ ∧ q₂ ≠ p₁ ∧ p₂ ≠ q₁ ∧ q₂ ≠ q₁ ∧ p₁ ≠ q₁) :=
              fun hc => hdisj ⟨hc.2.2.2.2.2, hc.2.1.symm, hc.2.2.2.1.symm, hc.2.2.1.symm, hc.2.2.2.2.1.symm, hc.1⟩
            simp only [G, dif_neg hdisj, dif_neg hdisj', M.zero_add]
        · rw [if_neg hcond, if_neg hcond, M.zero_add]
    rw [hPartA, hPartB, M.zero_add]

/-! #### `dCERaw (dCERaw f) = 0` -/

private lemma dTrivRaw_add_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f g : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun ys => M.add (f ys) (g ys)) xs =
      M.add (dTrivRaw L M f xs) (dTrivRaw L M g xs) := by
  cases n with
  | zero => exact (M.zero_add M.zero).symm
  | succ m =>
    simp only [dTrivRaw]
    rw [← mod_neg_add_dist M, ← modFinSum_add]
    congr 1
    apply modFinSum_congr M; intro i
    rw [← modFinSum_add]
    apply modFinSum_congr M; intro j'
    by_cases hle : i.val ≤ j'.val
    · rw [if_pos hle, if_pos hle, if_pos hle, signSmul_add]
    · rw [if_neg hle, if_neg hle, if_neg hle, M.zero_add]

private lemma dAdjRaw_add_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f g : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dAdjRaw L (fun ys => L.mod.add (f ys) (g ys)) xs =
      L.mod.add (dAdjRaw L f xs) (dAdjRaw L g xs) := by
  unfold dAdjRaw
  rw [← modFinSum_add]
  apply modFinSum_congr L.mod; intro i
  rw [L.bracket_add_right, signSmul_add]

private lemma dCERaw_dCERaw_eq_zero {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int)
    {n : Nat} (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f) :
    dCERaw L (dCERaw L f) = fun _ => L.mod.zero := by
  funext xs
  have hexp : dCERaw L (dCERaw L f) xs =
      L.mod.add
        (L.mod.add (dTrivRaw L L.mod (dTrivRaw L L.mod f) xs) (dTrivRaw L L.mod (dAdjRaw L f) xs))
        (L.mod.add (dAdjRaw L (dTrivRaw L L.mod f) xs) (dAdjRaw L (dAdjRaw L f) xs)) := by
    unfold dCERaw
    rw [dTrivRaw_add_fun, dAdjRaw_add_fun]
  rw [hexp, dTrivRaw_dTrivRaw_eq_zero L L.mod f hf.1, L.mod.zero_add]
  -- Split dTrivRaw (dAdjRaw f) xs at inner k = 0 (T0) and k = k'.succ (Tpos)
  let T0 : L.mod.Carrier :=
    L.mod.neg (modFinSum L.mod (fun i : Fin (n + 2) =>
      modFinSum L.mod (fun j' : Fin (n + 1) =>
        if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.bracket (L.bracket (xs i).val (finRemove i xs j').val) (f (finRemove j' (finRemove i xs))))
        else L.mod.zero)))
  let Tpos : L.mod.Carrier :=
    L.mod.neg (modFinSum L.mod (fun i : Fin (n + 2) =>
      modFinSum L.mod (fun j' : Fin (n + 1) =>
        if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (modFinSum L.mod (fun k : Fin n =>
              signSmul L.mod (pullSignBool (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) k.succ)
                (L.bracket (finRemove j' (finRemove i xs) k).val
                  (f (finRemove k.succ (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))))))
        else L.mod.zero)))
  have hsplit_ta : dTrivRaw L L.mod (dAdjRaw L f) xs = L.mod.add T0 Tpos := by
    simp only [dTrivRaw, T0, Tpos]
    rw [← mod_neg_add_dist L.mod, ← modFinSum_add]
    congr 1
    apply modFinSum_congr L.mod; intro i
    rw [← modFinSum_add]
    apply modFinSum_congr L.mod; intro j'
    by_cases hle : i.val ≤ j'.val
    · rw [if_pos hle, if_pos hle, if_pos hle]
      unfold dAdjRaw
      change signSmul L.mod _ (L.mod.add _ _) = _
      rw [signSmul_add]
      congr 1
      · change signSmul L.mod _ (signSmul L.mod (pullSignBool (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) ⟨0, Nat.zero_lt_succ n⟩)
            (L.bracket (homBracket L (xs i) (finRemove i xs j')).val (f (finRemove ⟨0, Nat.zero_lt_succ n⟩ (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))))) = _
        rw [pullSignBool_finCons_zero, finRemove_finCons_zero]; rfl
    · rw [if_neg hle, if_neg hle, if_neg hle, L.mod.zero_add]
  rw [hsplit_ta]
  -- Rearrange (T0 + Tpos) + (dAdj(dTriv) + dAdj(dAdj)) = (dAdj(dAdj) + T0) + (Tpos + dAdj(dTriv))
  have hrearr : L.mod.add (L.mod.add T0 Tpos) (L.mod.add (dAdjRaw L (dTrivRaw L L.mod f) xs) (dAdjRaw L (dAdjRaw L f) xs)) =
      L.mod.add (L.mod.add (dAdjRaw L (dAdjRaw L f) xs) T0) (L.mod.add Tpos (dAdjRaw L (dTrivRaw L L.mod f) xs)) := by
    rw [L.mod.add_comm T0 Tpos, L.mod.add_assoc, L.mod.add_comm T0, L.mod.add_assoc,
        L.mod.add_comm (dAdjRaw L (dAdjRaw L f) xs) T0, ← L.mod.add_assoc Tpos,
        L.mod.add_comm (L.mod.add Tpos _), L.mod.add_comm T0]
  rw [hrearr]
  -- Identity 1: dAdj(dAdj f) + T0 = 0 (via L.bracket_jacobi_deg)
  have hId1 : L.mod.add (dAdjRaw L (dAdjRaw L f) xs) T0 = L.mod.zero := by
    let A : Fin (n + 2) → Fin (n + 2) → L.mod.Carrier := fun p q =>
      if h : p ≠ q then
        signSmul L.mod (pullPair2 xs p q h)
          (L.bracket (xs p).val (L.bracket (xs q).val (f (finRemove2 xs p q h))))
      else L.mod.zero
    have hAA : dAdjRaw L (dAdjRaw L f) xs =
        modFinSum L.mod (fun p : Fin (n + 2) => modFinSum L.mod (fun q : Fin (n + 2) => A p q)) := by
      unfold dAdjRaw
      apply modFinSum_congr L.mod; intro p
      rw [modFinSum_bracket_right, ← modFinSum_signSmul, modFinSum_unskip L.mod p]
      apply modFinSum_congr L.mod; intro q
      by_cases hpq : q = p
      · rw [dif_pos hpq]; simp only [A, dif_neg (fun (h : p ≠ q) => h hpq.symm)]
      · rw [dif_neg hpq]; simp only [A, dif_pos (Ne.symm hpq)]
        rw [bracket_signSmul_right, signSmul_xor]
        have hxq : finRemove p xs (finUnSkip p q hpq) = xs q := by
          change xs (finSkip p (finUnSkip p q hpq)) = xs q; rw [finSkip_finUnSkip]
        rw [hxq]; rfl
    have hAA_split : modFinSum L.mod (fun p : Fin (n + 2) => modFinSum L.mod (fun q : Fin (n + 2) => A p q)) =
        modFinSum L.mod (fun p : Fin (n + 2) => modFinSum L.mod (fun q : Fin (n + 2) =>
          if p.val < q.val then L.mod.add (A p q) (A q p) else L.mod.zero)) := by
      have hs : modFinSum L.mod (fun p : Fin (n + 2) => modFinSum L.mod (fun q : Fin (n + 2) => A p q)) =
          L.mod.add
            (modFinSum L.mod (fun p : Fin (n + 2) => modFinSum L.mod (fun q : Fin (n + 2) => if p.val < q.val then A p q else L.mod.zero)))
            (modFinSum L.mod (fun p : Fin (n + 2) => modFinSum L.mod (fun q : Fin (n + 2) => if q.val < p.val then A p q else L.mod.zero))) := by
        rw [← modFinSum_add]; apply modFinSum_congr L.mod; intro p
        rw [← modFinSum_add]; apply modFinSum_congr L.mod; intro q
        by_cases hlt : p.val < q.val
        · rw [if_pos hlt, if_neg (by omega), mod_add_zero]
        · by_cases hgt : q.val < p.val
          · rw [if_neg hlt, if_pos hgt, L.mod.zero_add]
          · have heq : p = q := Fin.ext (by omega)
            rw [if_neg hlt, if_neg hgt, L.mod.zero_add]; simp only [A, dif_neg (fun (h : p ≠ q) => h heq)]
      rw [hs, modFinSum_comm L.mod (fun p q => if q.val < p.val then A p q else L.mod.zero), ← modFinSum_add]
      apply modFinSum_congr L.mod; intro p
      rw [← modFinSum_add]; apply modFinSum_congr L.mod; intro q
      by_cases hlt : p.val < q.val
      · rw [if_pos hlt, if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt, if_neg hlt, L.mod.zero_add]
    have hT0 : T0 = modFinSum L.mod (fun p : Fin (n + 2) => modFinSum L.mod (fun q : Fin (n + 2) =>
        if h : p.val < q.val then
          L.mod.neg (signSmul L.mod (pullPair2 xs p q (fun he => by subst he; omega))
            (L.bracket (L.bracket (xs p).val (xs q).val) (f (finRemove2 xs p q (fun he => by subst he; omega)))))
        else L.mod.zero)) := by
      simp only [T0]
      rw [← modFinSum_neg]
      apply modFinSum_congr L.mod; intro p
      rw [← modFinSum_neg, modFinSum_unskip L.mod p]
      apply modFinSum_congr L.mod; intro q
      by_cases hpq : q = p
      · rw [dif_pos hpq, dif_neg (by subst hpq; omega)]
      · rw [dif_neg hpq]
        by_cases hlt : p.val < q.val
        · have hle : p.val ≤ (finUnSkip p q hpq).val := by
            rw [finUnSkip_val_gt p q hpq hlt]; omega
          rw [if_pos hle, dif_pos hlt]
          have hxq : finRemove p xs (finUnSkip p q hpq) = xs q := by
            change xs (finSkip p (finUnSkip p q hpq)) = xs q; rw [finSkip_finUnSkip]
          rw [hxq]; rfl
        · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h.symm)
          have hle : ¬ (p.val ≤ (finUnSkip p q hpq).val) := by
            rw [finUnSkip_val_lt p q hpq (by omega)]; omega
          rw [if_neg hle, dif_neg hlt, mod_neg_zero]
    rw [hAA, hAA_split, hT0, ← modFinSum_add]
    refine (modFinSum_congr L.mod (fun p => ?_)).trans (modFinSum_zero L.mod (n + 2))
    rw [← modFinSum_add]
    refine (modFinSum_congr L.mod (fun q => ?_)).trans (modFinSum_zero L.mod (n + 2))
    by_cases hlt : p.val < q.val
    · have hpq : p ≠ q := fun h => by subst h; omega
      rw [if_pos hlt, dif_pos hlt]
      simp only [A, dif_pos hpq, dif_pos hpq.symm]
      rw [finRemove2_comm xs q p hpq.symm, pullPair2_comm xs p q hpq, ← signSmul_neg]
      have hfac : ∀ (s b : Bool) (u v w : L.mod.Carrier),
          L.mod.add (L.mod.add (signSmul L.mod s u) (signSmul L.mod (xor b s) v)) (signSmul L.mod s (L.mod.neg w)) =
          signSmul L.mod s (L.mod.add (L.mod.add u (signSmul L.mod b v)) (L.mod.neg w)) := by
        intro s b u v w
        rw [signSmul_add, signSmul_add, signSmul_xor, Bool.xor_comm s b]
      rw [hfac]
      -- Now show [x, [y, v]] + signSmul (true ^^ (|x| && |y|)) [y, [x, v]] + neg [[x, y], v] = 0
      have hj := L.bracket_jacobi_deg (xs p).deg (xs q).deg (Int.ofNat (totalDeg (finRemove2 xs p q hpq)) + m)
        (xs p).par (xs q).par (xs p).val (xs q).val (f (finRemove2 xs p q hpq))
        (xs p).is_hom (xs q).is_hom (hf.2 (finRemove2 xs p q hpq))
      rw [hj, L.mod.add_assoc (L.bracket (L.bracket (xs p).val (xs q).val) (f (finRemove2 xs p q hpq)))]
      have hcancel : L.mod.add
          (signSmul L.mod ((xs p).par && (xs q).par) (L.bracket (xs q).val (L.bracket (xs p).val (f (finRemove2 xs p q hpq)))))
          (signSmul L.mod (xor true ((xs p).par && (xs q).par)) (L.bracket (xs q).val (L.bracket (xs p).val (f (finRemove2 xs p q hpq))))) = L.mod.zero := by
        cases ((xs p).par && (xs q).par)
        · exact L.mod.add_neg _
        · exact mod_neg_add L.mod _
      rw [hcancel, mod_add_zero, L.mod.add_neg, signSmul_zero]
    · rw [if_neg hlt, dif_neg hlt, L.mod.zero_add]
  -- Identity 2: Tpos + dAdj(dTriv f) = 0
  have hId2 : L.mod.add Tpos (dAdjRaw L (dTrivRaw L L.mod f) xs) = L.mod.zero := by
    cases n with
    | zero =>
      have h1 : Tpos = L.mod.zero := by
        change L.mod.neg (modFinSum L.mod (fun i : Fin 2 => modFinSum L.mod (fun j' : Fin 1 =>
            if i.val ≤ j'.val then signSmul L.mod (pullPairSignBool xs i j') L.mod.zero else L.mod.zero))) = L.mod.zero
        have h0 : modFinSum L.mod (fun i : Fin 2 => modFinSum L.mod (fun j' : Fin 1 =>
            if i.val ≤ j'.val then signSmul L.mod (pullPairSignBool xs i j') L.mod.zero else L.mod.zero)) = L.mod.zero := by
          refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod 2)
          refine (modFinSum_congr L.mod (fun j' => ?_)).trans (modFinSum_zero L.mod 1)
          by_cases h : i.val ≤ j'.val
          · rw [if_pos h, signSmul_zero]
          · rw [if_neg h]
        rw [h0, mod_neg_zero]
      have h2 : dAdjRaw L (dTrivRaw L L.mod f) xs = L.mod.zero := by
        unfold dAdjRaw
        refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod 2)
        change signSmul L.mod _ (L.bracket (xs i).val L.mod.zero) = L.mod.zero
        rw [bracket_zero_right, signSmul_zero]
      rw [h1, h2, L.mod.zero_add]
    | succ n' =>
      -- Unskip BOTH Tpos and dAdj(dTriv f) to (p, q, r : Fin (n' + 3))
      let C : Fin (n' + 3) → Fin (n' + 3) → Fin (n' + 3) → L.mod.Carrier := fun p q r =>
        if h : p ≠ q ∧ p ≠ r ∧ q ≠ r then
          signSmul L.mod (pullTriple xs r p q h.2.1.symm h.2.2.symm h.1)
            (L.bracket (xs r).val (f (finCons (homBracket L (xs p) (xs q)) (finRemove3 xs p q r h.1 h.2.1 h.2.2))))
        else L.mod.zero
      have hTpos_eq : Tpos =
          modFinSum L.mod (fun p : Fin (n' + 3) => modFinSum L.mod (fun q : Fin (n' + 3) =>
            modFinSum L.mod (fun r : Fin (n' + 3) => if p.val < q.val then C p q r else L.mod.zero))) := by
        simp only [Tpos]
        rw [← modFinSum_neg]
        apply modFinSum_congr L.mod; intro p
        rw [← modFinSum_neg, modFinSum_unskip L.mod p]
        apply modFinSum_congr L.mod; intro q
        by_cases hpq : q = p
        · rw [dif_pos hpq]; symm
          refine (modFinSum_congr L.mod (fun r => by rw [if_neg (by subst hpq; omega)])).trans (modFinSum_zero L.mod (n' + 3))
        · rw [dif_neg hpq]
          by_cases hlt : p.val < q.val
          · have hle : p.val ≤ (finUnSkip p q hpq).val := by
              rw [finUnSkip_val_gt p q hpq hlt]; omega
            rw [if_pos hle, ← signSmul_neg, ← modFinSum_neg, ← modFinSum_signSmul,
                modFinSum_unskip L.mod (finUnSkip p q hpq), modFinSum_unskip L.mod p]
            apply modFinSum_congr L.mod; intro r
            rw [if_pos hlt]
            by_cases hpr : r = p
            · rw [dif_pos hpr]; simp only [C, dif_neg (fun (h : p ≠ q ∧ p ≠ r ∧ q ≠ r) => h.2.1 hpr.symm)]
            · rw [dif_neg hpr]
              by_cases hqr : finUnSkip p r hpr = finUnSkip p q hpq
              · rw [dif_pos hqr]
                have hreq : q = r := by
                  have := congrArg (finSkip p) hqr; rw [finSkip_finUnSkip, finSkip_finUnSkip] at this; exact this.symm
                simp only [C, dif_neg (fun (h : p ≠ q ∧ p ≠ r ∧ q ≠ r) => h.2.2 hreq)]
              · rw [dif_neg hqr]
                have hqne : q ≠ r := fun h => hqr (by subst h; rfl)
                have hall : p ≠ q ∧ p ≠ r ∧ q ≠ r := ⟨Ne.symm hpq, Ne.symm hpr, hqne⟩
                simp only [C, dif_pos hall]
                have hxq : finRemove p xs (finUnSkip p q hpq) = xs q := by
                  change xs (finSkip p (finUnSkip p q hpq)) = xs q; rw [finSkip_finUnSkip]
                have hxr : finRemove (finUnSkip p q hpq) (finRemove p xs) (finUnSkip (finUnSkip p q hpq) (finUnSkip p r hpr) hqr) = xs r :=
                  finRemove2_apply_finUnSkip2 xs p q r hall.1 hall.2.1 hall.2.2
                rw [finRemove_finCons_succ, hxq, pullSignBool_finCons_succ, hxr, signSmul_neg, signSmul_xor]
                have hneg_s : ∀ (b : Bool) (u : L.mod.Carrier), L.mod.neg (signSmul L.mod b u) = signSmul L.mod (xor true b) u := by
                  intro b u; cases b <;> simp [signSmul, mod_neg_neg]
                rw [hneg_s, pullTriple_cycle xs p q r hall.1 hall.2.1 hall.2.2]
                have hbs : xor true (xor (pullPairSignBool xs p (finUnSkip p q hpq))
                      (xor true (xor ((homBracket L (xs p) (xs q)).par && (xs r).par)
                        (pullSignBool (finRemove (finUnSkip p q hpq) (finRemove p xs)) (finUnSkip (finUnSkip p q hpq) (finUnSkip p r hpr) hqr))))) =
                    xor ((xs r).par && xor (xs p).par (xs q).par) (pullTriple xs p q r hall.1 hall.2.1 hall.2.2) := by
                  unfold pullTriple pullPair2 finRemove2 finUnSkip2
                  change xor true (xor (pullPairSignBool xs p (finUnSkip p q hpq)) (xor true (xor (xor (xs p).par (xs q).par && (xs r).par) _))) = _
                  cases (xs p).par <;> cases (xs q).par <;> cases (xs r).par <;>
                    cases pullPairSignBool xs p (finUnSkip p q hpq) <;>
                    cases pullSignBool (finRemove (finUnSkip p q hpq) (finRemove p xs))
                      (finUnSkip (finUnSkip p q hpq) (finUnSkip p r hpr) hqr) <;> rfl
                rw [hbs]; rfl
          · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h.symm)
            have hle : ¬ (p.val ≤ (finUnSkip p q hpq).val) := by
              rw [finUnSkip_val_lt p q hpq (by omega)]; omega
            change L.mod.neg (if p.val ≤ (finUnSkip p q hpq).val then _ else L.mod.zero) = _
            rw [if_neg hle, mod_neg_zero]; symm
            refine (modFinSum_congr L.mod (fun r => if_neg hlt)).trans (modFinSum_zero L.mod (n' + 3))
      have hAT_eq : dAdjRaw L (dTrivRaw L L.mod f) xs =
          modFinSum L.mod (fun p : Fin (n' + 3) => modFinSum L.mod (fun q : Fin (n' + 3) =>
            modFinSum L.mod (fun r : Fin (n' + 3) => if p.val < q.val then L.mod.neg (C p q r) else L.mod.zero))) := by
        have hstep : dAdjRaw L (dTrivRaw L L.mod f) xs =
            modFinSum L.mod (fun r : Fin (n' + 3) => modFinSum L.mod (fun p : Fin (n' + 3) =>
              modFinSum L.mod (fun q : Fin (n' + 3) => if p.val < q.val then L.mod.neg (C p q r) else L.mod.zero))) := by
          unfold dAdjRaw
          apply modFinSum_congr L.mod; intro r
          simp only [dTrivRaw]
          rw [bracket_neg_right, signSmul_neg, modFinSum_bracket_right, ← modFinSum_signSmul, ← modFinSum_neg,
              modFinSum_unskip L.mod r]
          apply modFinSum_congr L.mod; intro p
          by_cases hpr : p = r
          · rw [dif_pos hpr]; symm
            refine (modFinSum_congr L.mod (fun q => by
              by_cases h : p.val < q.val
              · rw [if_pos h]; simp only [C, dif_neg (fun (hc : p ≠ q ∧ p ≠ r ∧ q ≠ r) => hc.2.1 hpr), mod_neg_zero]
              · rw [if_neg h])).trans (modFinSum_zero L.mod (n' + 3))
          · rw [dif_neg hpr, modFinSum_bracket_right, ← modFinSum_signSmul, ← modFinSum_neg,
                modFinSum_unskip L.mod (finUnSkip r p hpr), modFinSum_unskip L.mod r]
            apply modFinSum_congr L.mod; intro q
            by_cases hqr : q = r
            · rw [dif_pos hqr]
              by_cases h : p.val < q.val
              · rw [if_pos h]; simp only [C, dif_neg (fun (hc : p ≠ q ∧ p ≠ r ∧ q ≠ r) => hc.2.2 hqr), mod_neg_zero]
              · rw [if_neg h]
            · rw [dif_neg hqr]
              by_cases hqp : finUnSkip r q hqr = finUnSkip r p hpr
              · rw [dif_pos hqp]
                have heq : p = q := by
                  have := congrArg (finSkip r) hqp; rw [finSkip_finUnSkip, finSkip_finUnSkip] at this; exact this.symm
                rw [if_neg (by subst heq; omega)]
              · rw [dif_neg hqp]
                have hpq : p ≠ q := fun h => hqp (by subst h; rfl)
                have hord : (finUnSkip r p hpr).val ≤ (finUnSkip (finUnSkip r p hpr) (finUnSkip r q hqr) hqp).val ↔
                    p.val < q.val := by
                  have hmono : (finUnSkip r p hpr).val < (finUnSkip r q hqr).val ↔ p.val < q.val := by
                    have hnp : p.val ≠ r.val := fun h => hpr (Fin.ext h)
                    have hnq : q.val ≠ r.val := fun h => hqr (Fin.ext h)
                    by_cases h1 : p.val < r.val <;> by_cases h2 : q.val < r.val
                    · rw [finUnSkip_val_lt r p hpr h1, finUnSkip_val_lt r q hqr h2]
                    · rw [finUnSkip_val_lt r p hpr h1, finUnSkip_val_gt r q hqr (by omega)]; omega
                    · rw [finUnSkip_val_gt r p hpr (by omega), finUnSkip_val_lt r q hqr h2]; omega
                    · rw [finUnSkip_val_gt r p hpr (by omega), finUnSkip_val_gt r q hqr (by omega)]; omega
                  by_cases hlt' : (finUnSkip r p hpr).val < (finUnSkip r q hqr).val
                  · rw [finUnSkip_val_gt _ _ _ hlt']
                    constructor <;> intro _
                    · exact hmono.mp hlt'
                    · omega
                  · have hgt' : (finUnSkip r q hqr).val < (finUnSkip r p hpr).val := by
                      have : (finUnSkip r q hqr).val ≠ (finUnSkip r p hpr).val := fun h => hqp (Fin.ext h)
                      omega
                    rw [finUnSkip_val_lt _ _ _ hgt']
                    constructor <;> intro h
                    · omega
                    · exact absurd (hmono.mpr h) hlt'
                by_cases hlt : p.val < q.val
                · rw [if_pos (hord.mpr hlt), if_pos hlt]
                  have hall : p ≠ q ∧ p ≠ r ∧ q ≠ r := ⟨hpq, hpr, hqr⟩
                  simp only [C, dif_pos hall]
                  rw [bracket_signSmul_right, signSmul_xor]
                  have hxp : finRemove r xs (finUnSkip r p hpr) = xs p := by
                    change xs (finSkip r (finUnSkip r p hpr)) = xs p; rw [finSkip_finUnSkip]
                  have hxq : finRemove (finUnSkip r p hpr) (finRemove r xs) (finUnSkip (finUnSkip r p hpr) (finUnSkip r q hqr) hqp) = xs q :=
                    finRemove2_apply_finUnSkip2 xs r p q (Ne.symm hpr) (Ne.symm hqr) hpq
                  rw [hxp, hxq, finRemove3_cycle xs p q r hall.1 hall.2.1 hall.2.2]
                  congr 1
                  unfold pullTriple pullPair2 pullPairSignBool finRemove2 finUnSkip2
                  rw [← Bool.xor_assoc]
                  unfold finRemove3 finRemove2 finUnSkip2; rfl
                · rw [if_neg (fun h => hlt (hord.mp h)), if_neg hlt, bracket_zero_right, signSmul_zero, mod_neg_zero]
        rw [hstep]
        refine (modFinSum_comm L.mod (fun r p => modFinSum L.mod (fun q => if p.val < q.val then L.mod.neg (C p q r) else L.mod.zero))).trans ?_
        apply modFinSum_congr L.mod; intro p
        exact modFinSum_comm L.mod (fun r q => if p.val < q.val then L.mod.neg (C p q r) else L.mod.zero)
      rw [hTpos_eq, hAT_eq, ← modFinSum_add]
      refine (modFinSum_congr L.mod (fun p => ?_)).trans (modFinSum_zero L.mod (n' + 3))
      rw [← modFinSum_add]
      refine (modFinSum_congr L.mod (fun q => ?_)).trans (modFinSum_zero L.mod (n' + 3))
      rw [← modFinSum_add]
      refine (modFinSum_congr L.mod (fun r => ?_)).trans (modFinSum_zero L.mod (n' + 3))
      by_cases hlt : p.val < q.val
      · rw [if_pos hlt, if_pos hlt, L.mod.add_neg]
      · rw [if_neg hlt, if_neg hlt, L.mod.zero_add]
  rw [hId1, hId2, L.mod.zero_add]

/-! ### Section 4: Filtration `InFilt` and constructive `E_1` isomorphism -/

private lemma inFilt_dTrivRaw {R : CommRingData} (L : PosGradedLieSuperAlg R) (p : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) :
    InFilt L p (dTrivRaw L L.mod f) := by
  intro xs hlt
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    have h0 : modFinSum L.mod (fun i : Fin (m + 2) =>
        modFinSum L.mod (fun j' : Fin (m + 1) =>
          if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else L.mod.zero)) = L.mod.zero := by
      refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (m + 2))
      refine (modFinSum_congr L.mod (fun j' => ?_)).trans (modFinSum_zero L.mod (m + 1))
      by_cases hle : i.val ≤ j'.val
      · rw [if_pos hle, hf _ (by rw [totalDeg_bracket_pair]; exact hlt), signSmul_zero]
      · rw [if_neg hle]
    rw [h0, mod_neg_zero]

private lemma inFilt_dAdjRaw {R : CommRingData} (L : PosGradedLieSuperAlg R) (p : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) :
    InFilt L (p + 1) (dAdjRaw L f) := by
  intro xs hlt
  unfold dAdjRaw
  refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (n + 1))
  have hd := totalDeg_finRemove i xs
  have hpos := (xs i).deg_pos
  have hrem_lt : totalDeg (finRemove i xs) < p := by omega
  rw [hf _ hrem_lt, bracket_zero_right, signSmul_zero]

private lemma inFilt_dCERaw {R : CommRingData} (L : PosGradedLieSuperAlg R) (p : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) :
    InFilt L p (dCERaw L f) := by
  intro xs hlt
  unfold dCERaw
  rw [inFilt_dTrivRaw L p f hf xs hlt,
      inFilt_dAdjRaw L p f hf xs (Nat.lt_trans hlt (Nat.lt_succ_self p)), L.mod.zero_add]

private lemma totalDeg_finUpdate_eq {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Fin n) (y : HomInput L) (hd : y.deg = (xs i).deg) :
    totalDeg (finUpdate xs i y) = totalDeg xs := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [totalDeg_finRemove i (finUpdate xs i y), totalDeg_finRemove i xs]
    have h1 : (finUpdate xs i y i).deg = (xs i).deg := by
      unfold finUpdate; rw [if_pos rfl]; exact hd
    have h2 : finRemove i (finUpdate xs i y) = finRemove i xs := by
      funext k; change finUpdate xs i y (finSkip i k) = xs (finSkip i k)
      unfold finUpdate; rw [if_neg (finSkip_ne i k)]
    rw [h1, h2]

private lemma dTrivRaw_homPart_eq {R : CommRingData} (L : PosGradedLieSuperAlg R) (k : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L)
    (hdeg : totalDeg xs = k) :
    dTrivRaw L L.mod (homPartRaw L k f) xs = dTrivRaw L L.mod f xs := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    congr 1
    apply modFinSum_congr L.mod; intro i
    apply modFinSum_congr L.mod; intro j'
    by_cases hle : i.val ≤ j'.val
    · rw [if_pos hle, if_pos hle]
      unfold homPartRaw
      rw [if_pos (by rw [totalDeg_bracket_pair]; exact hdeg)]
    · rw [if_neg hle, if_neg hle]

private lemma dTrivRaw_homPart_ne {R : CommRingData} (L : PosGradedLieSuperAlg R) (k : Nat) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L)
    (hne : totalDeg xs ≠ k) :
    dTrivRaw L L.mod (homPartRaw L k f) xs = L.mod.zero := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    have h0 : modFinSum L.mod (fun i : Fin (m + 2) =>
        modFinSum L.mod (fun j' : Fin (m + 1) =>
          if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (homPartRaw L k f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else L.mod.zero)) = L.mod.zero := by
      refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (m + 2))
      refine (modFinSum_congr L.mod (fun j' => ?_)).trans (modFinSum_zero L.mod (m + 1))
      by_cases hle : i.val ≤ j'.val
      · rw [if_pos hle]; unfold homPartRaw
        rw [if_neg (by rw [totalDeg_bracket_pair]; exact hne), signSmul_zero]
      · rw [if_neg hle]
    rw [h0, mod_neg_zero]

private lemma coord_modFinSum {R : CommRingData} (L : PosGradedLieSuperAlg R) {k : Int} {r : Nat}
    (fc : FreeComponent L k r) (j : Fin r) {n : Nat}
    (F : Fin n → L.mod.Carrier) (hF : ∀ i, L.IsDeg k (F i)) :
    fc.coord j (modFinSum L.mod F) = modFinSum (rModSelf R) (fun i => fc.coord j (F i)) := by
  induction n with
  | zero => exact fc.coord_zero j
  | succ m ih =>
    change fc.coord j (L.mod.add (F 0) (modFinSum L.mod (fun i => F i.succ))) =
      R.add (fc.coord j (F 0)) (modFinSum (rModSelf R) (fun i => fc.coord j (F i.succ)))
    rw [fc.coord_add j _ _ (hF 0) (modFinSum_deg L k _ (fun i => hF i.succ)),
        ih (fun i => F i.succ) (fun i => hF i.succ)]

private lemma coord_signSmul {R : CommRingData} (L : PosGradedLieSuperAlg R) {k : Int} {r : Nat}
    (fc : FreeComponent L k r) (j : Fin r) (b : Bool) (x : L.mod.Carrier) (hx : L.IsDeg k x) :
    fc.coord j (signSmul L.mod b x) = signSmul (rModSelf R) b (fc.coord j x) := by
  cases b
  · rfl
  · exact fc.coord_neg j x hx

private lemma coord_dTrivRaw {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p r : Nat)
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f)
    (xs : Fin (n + 1) → HomInput L) (hdeg : totalDeg xs = p) :
    dTrivRaw L (rModSelf R) (fun ys => if totalDeg ys = p then fc.coord j (f ys) else R.zero) xs =
      fc.coord j (dTrivRaw L L.mod f xs) := by
  cases n with
  | zero => exact (fc.coord_zero j).symm
  | succ q =>
    simp only [dTrivRaw]
    have hd_inner : ∀ i : Fin (q + 2), ∀ j' : Fin (q + 1),
        L.IsDeg (Int.ofNat p + m)
          (if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else L.mod.zero) := by
      intro i j'
      by_cases hle : i.val ≤ j'.val
      · rw [if_pos hle]
        apply deg_signSmul L
        have h := hf.2 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
        rw [totalDeg_bracket_pair, hdeg] at h; exact h
      · rw [if_neg hle]; exact L.deg_zero _
    rw [fc.coord_neg j _ (modFinSum_deg L _ _ (fun i => modFinSum_deg L _ _ (fun j' => hd_inner i j'))),
        coord_modFinSum L fc j _ (fun i => modFinSum_deg L _ _ (fun j' => hd_inner i j'))]
    congr 1
    apply modFinSum_congr (rModSelf R); intro i
    rw [coord_modFinSum L fc j _ (fun j' => hd_inner i j')]
    apply modFinSum_congr (rModSelf R); intro j'
    by_cases hle : i.val ≤ j'.val
    · rw [if_pos hle, if_pos hle]
      have htb : totalDeg (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) = p := by
        rw [totalDeg_bracket_pair]; exact hdeg
      have hfd : L.IsDeg (Int.ofNat p + m)
          (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) := by
        have h := hf.2 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
        rw [htb] at h; exact h
      have hif : (if totalDeg (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) = p then
          fc.coord j (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) else R.zero) =
        fc.coord j (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) := if_pos htb
      exact (congrArg (signSmul (rModSelf R) (pullPairSignBool xs i j')) hif).trans (coord_signSmul L fc j _ _ hfd).symm
    · rw [if_neg hle, if_neg hle, fc.coord_zero j]; rfl

private lemma coordCochain_isScalar {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p r : Nat)
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f) :
    IsScalarCochain L p n (fun xs => if totalDeg xs = p then fc.coord j (f xs) else R.zero) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro xs i x y hd hp
    dsimp only
    have hd2 : totalDeg (finUpdate xs i y) = totalDeg (finUpdate xs i x) := by
      have h1 : finUpdate (finUpdate xs i x) i y = finUpdate xs i y := by
        funext k; unfold finUpdate; by_cases h : k = i <;> simp [h]
      rw [← h1]
      exact totalDeg_finUpdate_eq (finUpdate xs i x) i y (by unfold finUpdate; rw [if_pos rfl]; exact hd.symm)
    have hd1 : totalDeg (finUpdate xs i (homAdd L x y hd hp)) = totalDeg (finUpdate xs i x) := by
      have h1 : finUpdate (finUpdate xs i x) i (homAdd L x y hd hp) = finUpdate xs i (homAdd L x y hd hp) := by
        funext k; unfold finUpdate; by_cases h : k = i <;> simp [h]
      rw [← h1]
      exact totalDeg_finUpdate_eq (finUpdate xs i x) i (homAdd L x y hd hp) (by unfold finUpdate; rw [if_pos rfl]; rfl)
    rw [hd1, hd2]
    by_cases hdeg : totalDeg (finUpdate xs i x) = p
    · rw [if_pos hdeg, if_pos hdeg, if_pos hdeg, hf.1.1 xs i x y hd hp]
      have hx := hf.2 (finUpdate xs i x); rw [hdeg] at hx
      have hy := hf.2 (finUpdate xs i y); rw [hd2, hdeg] at hy
      exact fc.coord_add j _ _ hx hy
    · rw [if_neg hdeg, if_neg hdeg, if_neg hdeg]; exact (R.zero_add R.zero).symm
  · intro xs i c x
    dsimp only
    have hds : totalDeg (finUpdate xs i (homSmul L c x)) = totalDeg (finUpdate xs i x) := by
      have h1 : finUpdate (finUpdate xs i x) i (homSmul L c x) = finUpdate xs i (homSmul L c x) := by
        funext k; unfold finUpdate; by_cases h : k = i <;> simp [h]
      rw [← h1]
      exact totalDeg_finUpdate_eq (finUpdate xs i x) i (homSmul L c x) (by unfold finUpdate; rw [if_pos rfl]; rfl)
    rw [hds]
    by_cases hdeg : totalDeg (finUpdate xs i x) = p
    · rw [if_pos hdeg, if_pos hdeg, hf.1.2.1 xs i c x]
      have hx := hf.2 (finUpdate xs i x); rw [hdeg] at hx
      exact fc.coord_smul j c _ hx
    · rw [if_neg hdeg, if_neg hdeg]; exact (ring_mul_zero R c).symm
  · intro xs i hi
    dsimp only
    rw [totalDeg_swapAdj xs i hi]
    by_cases hdeg : totalDeg xs = p
    · rw [if_pos hdeg, if_pos hdeg, hf.1.2.2 xs i hi]
      have hx := hf.2 xs; rw [hdeg] at hx
      exact coord_signSmul L fc j _ _ hx
    · rw [if_neg hdeg, if_neg hdeg]; exact (signSmul_zero (rModSelf R) _).symm
  · intro xs hne; exact if_neg hne

private lemma dTrivRaw_smul_const {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (c : (Fin n → HomInput L) → R.Carrier) (v : L.mod.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L L.mod (fun ys => L.mod.smul (c ys) v) xs =
      L.mod.smul (dTrivRaw L (rModSelf R) c xs) v := by
  cases n with
  | zero => exact (mod_zero_smul L.mod v).symm
  | succ q =>
    simp only [dTrivRaw]
    have hsmul_neg : ∀ (a : R.Carrier), L.mod.smul (R.neg a) v = L.mod.neg (L.mod.smul a v) := by
      intro a
      apply mod_neg_eq_of_add_eq_zero L.mod
      rw [← L.mod.add_smul, R.add_neg, mod_zero_smul]
    have hsmul_sum : ∀ {k : Nat} (g : Fin k → R.Carrier),
        L.mod.smul (modFinSum (rModSelf R) g) v = modFinSum L.mod (fun i => L.mod.smul (g i) v) := by
      intro k g
      induction k with
      | zero => exact mod_zero_smul L.mod v
      | succ k' ih =>
        exact (L.mod.add_smul (g ⟨0, Nat.zero_lt_succ k'⟩) (modFinSum (rModSelf R) (fun i => g i.succ)) v).trans
          (congrArg (L.mod.add (L.mod.smul (g ⟨0, Nat.zero_lt_succ k'⟩) v)) (ih (fun i => g i.succ)))
    refine Eq.trans ?_ (hsmul_neg _).symm
    apply congrArg L.mod.neg
    refine Eq.trans ?_ (hsmul_sum _).symm
    apply modFinSum_congr L.mod; intro i
    refine Eq.trans ?_ (hsmul_sum _).symm
    apply modFinSum_congr L.mod; intro j'
    by_cases hle : i.val ≤ j'.val
    · rw [if_pos hle, if_pos hle]
      cases pullPairSignBool xs i j'
      · rfl
      · exact (hsmul_neg _).symm
    · rw [if_neg hle, if_neg hle]; exact (mod_zero_smul L.mod v).symm

private def finSumOp {α : Type} (z : α) (op : α → α → α) : {k : Nat} → (Fin k → α) → α
  | 0, _ => z
  | _ + 1, F => op (F ⟨0, Nat.zero_lt_succ _⟩) (finSumOp z op (fun i => F i.succ))

private lemma finSumOp_const_zero {α : Type} (z : α) (op : α → α → α) (hz : op z z = z) (k : Nat) :
    finSumOp z op (fun _ : Fin k => z) = z := by
  induction k with
  | zero => rfl
  | succ k' ih => change op z (finSumOp z op (fun _ : Fin k' => z)) = z; rw [ih, hz]

private lemma finSumOp_single {α : Type} (z : α) (op : α → α → α)
    (hzl : ∀ x, op z x = x) (hzr : ∀ x, op x z = x) {k : Nat} (j : Fin k) (v : α) :
    finSumOp z op (fun i : Fin k => if i = j then v else z) = v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k' ih =>
    cases j using Fin.cases with
    | zero =>
      change op (if (0 : Fin (k' + 1)) = 0 then v else z)
        (finSumOp z op (fun i : Fin k' => if i.succ = 0 then v else z)) = v
      rw [if_pos rfl]
      have h : (fun i : Fin k' => if i.succ = (0 : Fin (k' + 1)) then v else z) = fun _ => z := by
        funext i; exact if_neg (Fin.succ_ne_zero i)
      rw [h, finSumOp_const_zero z op (hzl z), hzr]
    | succ j' =>
      change op (if (0 : Fin (k' + 1)) = j'.succ then v else z)
        (finSumOp z op (fun i : Fin k' => if i.succ = j'.succ then v else z)) = v
      rw [if_neg (Ne.symm (Fin.succ_ne_zero j'))]
      have h : (fun i : Fin k' => if i.succ = j'.succ then v else z) =
          fun i : Fin k' => if i = j' then v else z := by
        funext i; by_cases hi : i = j'
        · subst hi; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg (fun hs => hi (Fin.succ_inj.mp hs)), if_neg hi]
      rw [h, ih j', hzl]

private lemma finSumOp_map {α β : Type} (za : α) (opa : α → α → α) (zb : β) (opb : β → β → β)
    (φ : α → β) (h0 : φ za = zb) (hop : ∀ x y, φ (opa x y) = opb (φ x) (φ y))
    {k : Nat} (F : Fin k → α) :
    φ (finSumOp za opa F) = finSumOp zb opb (fun i => φ (F i)) := by
  induction k with
  | zero => exact h0
  | succ k' ih =>
    change φ (opa (F 0) (finSumOp za opa (fun i => F i.succ))) =
      opb (φ (F 0)) (finSumOp zb opb (fun i => φ (F i.succ)))
    rw [hop, ih (fun i => F i.succ)]

private def e1ToCocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int)
    (p n r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r)
    (f : E1Cocycle L m p n) (j : Fin r) : ScalarCocycle L p n :=
  ⟨fun xs => if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero,
   ⟨coordCochain_isScalar L m p r fc j f.1 f.2.1, by
      funext xs
      by_cases hdeg : totalDeg xs = p
      · change dTrivRaw L (rModSelf R) (fun ys => if totalDeg ys = p then fc.coord j (f.1 ys) else R.zero) xs = R.zero
        rw [coord_dTrivRaw L m p r fc j f.1 f.2.1 xs hdeg]
        have hce0 : dCERaw L f.1 xs = L.mod.zero := f.2.2.2 xs (by omega)
        have hadj0 : dAdjRaw L f.1 xs = L.mod.zero := inFilt_dAdjRaw L p f.1 f.2.2.1 xs (by omega)
        unfold dCERaw at hce0
        rw [hadj0, mod_add_zero] at hce0
        rw [hce0, fc.coord_zero j]
      · exact (dTrivRaw_isScalarCochain L p n _ (coordCochain_isScalar L m p r fc j f.1 f.2.1)).2 xs hdeg⟩⟩

private def e1ToFun {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int)
    (p n r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r) :
    E1Term L m p n → (Fin r → ScalarCoh L p n) :=
  Quot.lift (fun f j => Quot.mk (ScalarCohRel L p (n := n)) (e1ToCocycle L m p n r fc f j)) (by
    intro f g hrel
    funext j
    apply Quot.sound
    cases n with
    | zero =>
      funext xs
      change (if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero) =
        (if totalDeg xs = p then fc.coord j (g.1 xs) else R.zero)
      by_cases hdeg : totalDeg xs = p
      · rw [if_pos hdeg, if_pos hdeg, hrel xs hdeg]
      · rw [if_neg hdeg, if_neg hdeg]
    | succ k =>
      rcases hrel with ⟨h, hh_adj, hh_filt, hh_eq⟩
      refine ⟨fun ys => if totalDeg ys = p then fc.coord j (h ys) else R.zero,
              coordCochain_isScalar L m p r fc j h hh_adj, ?_⟩
      intro xs
      change (if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero) =
        R.add (if totalDeg xs = p then fc.coord j (g.1 xs) else R.zero)
          (dTrivRaw L (rModSelf R) (fun ys => if totalDeg ys = p then fc.coord j (h ys) else R.zero) xs)
      by_cases hdeg : totalDeg xs = p
      · rw [if_pos hdeg, if_pos hdeg, coord_dTrivRaw L m p r fc j h hh_adj xs hdeg, hh_eq xs hdeg]
        have hadj0 : dAdjRaw L h xs = L.mod.zero := inFilt_dAdjRaw L p h hh_filt xs (by omega)
        unfold dCERaw; rw [hadj0, mod_add_zero]
        have hg := g.2.1.2 xs; rw [hdeg] at hg
        have hdh := (dTrivRaw_isAdjCochain L m k h hh_adj).2 xs; rw [hdeg] at hdh
        exact fc.coord_add j _ _ hg hdh
      · have h0 := (dTrivRaw_isScalarCochain L p k
            (fun ys => if totalDeg ys = p then fc.coord j (h ys) else R.zero)
            (coordCochain_isScalar L m p r fc j h hh_adj)).2 xs hdeg
        rw [if_neg hdeg, if_neg hdeg]
        exact (R.zero_add R.zero).symm.trans (congrArg (R.add R.zero) h0.symm))

private def e1ZeroCocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat) :
    E1Cocycle L m p n :=
  ⟨fun _ => L.mod.zero,
   ⟨⟨⟨fun _ _ _ _ _ _ => (L.mod.zero_add L.mod.zero).symm,
      fun _ _ r' _ => (mod_smul_zero L.mod r').symm,
      fun _ _ _ => (signSmul_zero L.mod _).symm⟩,
     fun _ => L.deg_zero _⟩,
    fun _ _ => rfl,
    fun xs _ => by
      unfold dCERaw dAdjRaw
      have h1 : dTrivRaw L L.mod (fun _ : Fin n → HomInput L => L.mod.zero) xs = L.mod.zero := by
        cases n with
        | zero => rfl
        | succ q =>
          simp only [dTrivRaw]
          have hz : modFinSum L.mod (fun i : Fin (q + 2) => modFinSum L.mod (fun j' : Fin (q + 1) =>
              if i.val ≤ j'.val then signSmul L.mod (pullPairSignBool xs i j') L.mod.zero else L.mod.zero)) = L.mod.zero := by
            refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (q + 2))
            refine (modFinSum_congr L.mod (fun j' => ?_)).trans (modFinSum_zero L.mod (q + 1))
            by_cases h : i.val ≤ j'.val
            · rw [if_pos h, signSmul_zero]
            · rw [if_neg h]
          rw [hz, mod_neg_zero]
      have h2 : modFinSum L.mod (fun i : Fin (n + 1) =>
          signSmul L.mod (pullSignBool xs i) (L.bracket (xs i).val L.mod.zero)) = L.mod.zero := by
        refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (n + 1))
        rw [bracket_zero_right, signSmul_zero]
      rw [h1, h2, L.mod.zero_add]⟩⟩

private def e1AddCocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat)
    (f g : E1Cocycle L m p n) : E1Cocycle L m p n :=
  ⟨fun xs => L.mod.add (f.1 xs) (g.1 xs),
   ⟨⟨⟨fun xs i x y hd hp => by
        dsimp only
        rw [f.2.1.1.1 xs i x y hd hp, g.2.1.1.1 xs i x y hd hp, L.mod.add_assoc, L.mod.add_assoc]
        congr 1; rw [← L.mod.add_assoc, L.mod.add_comm (f.1 (finUpdate xs i y)), L.mod.add_assoc],
      fun xs i c x => by dsimp only; rw [f.2.1.1.2.1 xs i c x, g.2.1.1.2.1 xs i c x, L.mod.smul_add],
      fun xs i hi => by dsimp only; rw [f.2.1.1.2.2 xs i hi, g.2.1.1.2.2 xs i hi, signSmul_add]⟩,
     fun xs => L.deg_add _ _ _ (f.2.1.2 xs) (g.2.1.2 xs)⟩,
    fun xs hlt => by dsimp only; rw [f.2.2.1 xs hlt, g.2.2.1 xs hlt, L.mod.zero_add],
    fun xs hlt => by
      unfold dCERaw
      rw [dTrivRaw_add_fun, dAdjRaw_add_fun, L.mod.add_assoc, ← L.mod.add_assoc (dTrivRaw L L.mod g.1 xs),
          L.mod.add_comm (dTrivRaw L L.mod g.1 xs), L.mod.add_assoc, ← L.mod.add_assoc]
      change L.mod.add (dCERaw L f.1 xs) (dCERaw L g.1 xs) = L.mod.zero
      rw [f.2.2.2 xs hlt, g.2.2.2 xs hlt, L.mod.zero_add]⟩⟩

private def e1AddOp {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat) :
    E1Term L m p n → E1Term L m p n → E1Term L m p n :=
  Quot.lift (fun f => Quot.lift (fun g => Quot.mk (E1CohRel L m p (n := n)) (e1AddCocycle L m p n f g)) (by
    intro g₁ g₂ hrel; apply Quot.sound
    cases n with
    | zero => intro xs hdeg; change L.mod.add (f.1 xs) (g₁.1 xs) = L.mod.add (f.1 xs) (g₂.1 xs); rw [hrel xs hdeg]
    | succ k =>
      rcases hrel with ⟨h, hh_adj, hh_filt, hh_eq⟩
      refine ⟨h, hh_adj, hh_filt, fun xs hdeg => ?_⟩
      change L.mod.add (f.1 xs) (g₁.1 xs) = L.mod.add (L.mod.add (f.1 xs) (g₂.1 xs)) (dCERaw L h xs)
      rw [hh_eq xs hdeg, L.mod.add_assoc])) (by
    intro f₁ f₂ hrel; funext y
    induction y using Quot.ind with
    | _ g =>
      apply Quot.sound
      cases n with
      | zero => intro xs hdeg; change L.mod.add (f₁.1 xs) (g.1 xs) = L.mod.add (f₂.1 xs) (g.1 xs); rw [hrel xs hdeg]
      | succ k =>
        rcases hrel with ⟨h, hh_adj, hh_filt, hh_eq⟩
        refine ⟨h, hh_adj, hh_filt, fun xs hdeg => ?_⟩
        change L.mod.add (f₁.1 xs) (g.1 xs) = L.mod.add (L.mod.add (f₂.1 xs) (g.1 xs)) (dCERaw L h xs)
        rw [hh_eq xs hdeg, L.mod.add_assoc, L.mod.add_comm (dCERaw L h xs) (g.1 xs), ← L.mod.add_assoc])

private def e1EmbedCocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int)
    (p n r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r)
    (j : Fin r) (c : ScalarCocycle L p n) : E1Cocycle L m p n :=
  ⟨fun xs => L.mod.smul (c.1 xs) (fc.basis j),
   ⟨⟨⟨fun xs i x y hd hp => by
        dsimp only
        have h := c.2.1.1.1 xs i x y hd hp
        change c.1 (finUpdate xs i (homAdd L x y hd hp)) = R.add (c.1 (finUpdate xs i x)) (c.1 (finUpdate xs i y)) at h
        rw [h, L.mod.add_smul],
      fun xs i a x => by
        dsimp only
        have h := c.2.1.1.2.1 xs i a x
        change c.1 (finUpdate xs i (homSmul L a x)) = R.mul a (c.1 (finUpdate xs i x)) at h
        rw [h, L.mod.mul_smul],
      fun xs i hi => by
        dsimp only
        rw [c.2.1.1.2.2 xs i hi]
        cases (xor true ((xs ⟨i, Nat.lt_of_succ_lt hi⟩).par && (xs ⟨i + 1, hi⟩).par))
        · rfl
        · apply mod_neg_eq_of_add_eq_zero L.mod
          change L.mod.add (L.mod.smul (c.1 xs) (fc.basis j)) (L.mod.smul (R.neg (c.1 xs)) (fc.basis j)) = L.mod.zero
          rw [← L.mod.add_smul, R.add_neg, mod_zero_smul]⟩,
     fun xs => by
       dsimp only
       by_cases hdeg : totalDeg xs = p
       · rw [hdeg]; exact L.deg_smul _ _ _ (fc.basis_deg j)
       · rw [c.2.1.2 xs hdeg, mod_zero_smul]; exact L.deg_zero _⟩,
    fun xs hlt => by dsimp only; rw [c.2.1.2 xs (by omega), mod_zero_smul],
    fun xs hlt => by
      unfold dCERaw
      have hc0 : dTrivRaw L (rModSelf R) c.1 xs = R.zero := congrFun c.2.2 xs
      rw [dTrivRaw_smul_const L c.1 (fc.basis j) xs, hc0, mod_zero_smul, L.mod.zero_add]
      exact inFilt_dAdjRaw L p (fun ys => L.mod.smul (c.1 ys) (fc.basis j))
        (fun ys hy => by dsimp only; rw [c.2.1.2 ys (by omega), mod_zero_smul]) xs hlt⟩⟩

private def e1EmbedComp {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int)
    (p n r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r) :
    ScalarCoh L p n → E1Term L m p n :=
  Quot.lift (fun c => Quot.mk (E1CohRel L m p (n := n)) (e1EmbedCocycle L m p n r fc j c)) (by
    intro c₁ c₂ hrel; apply Quot.sound
    cases n with
    | zero => intro xs _; change L.mod.smul (c₁.1 xs) (fc.basis j) = L.mod.smul (c₂.1 xs) (fc.basis j); rw [hrel]
    | succ k =>
      rcases hrel with ⟨h, hh_sc, hh_eq⟩
      refine ⟨fun ys => L.mod.smul (h ys) (fc.basis j),
        ⟨⟨fun xs i x y hd hp => by
            dsimp only
            have h1 := hh_sc.1.1 xs i x y hd hp
            change h (finUpdate xs i (homAdd L x y hd hp)) = R.add (h (finUpdate xs i x)) (h (finUpdate xs i y)) at h1
            rw [h1, L.mod.add_smul],
          fun xs i a x => by
            dsimp only
            have h1 := hh_sc.1.2.1 xs i a x
            change h (finUpdate xs i (homSmul L a x)) = R.mul a (h (finUpdate xs i x)) at h1
            rw [h1, L.mod.mul_smul],
          fun xs i hi => by
            dsimp only
            rw [hh_sc.1.2.2 xs i hi]
            cases (xor true ((xs ⟨i, Nat.lt_of_succ_lt hi⟩).par && (xs ⟨i + 1, hi⟩).par))
            · rfl
            · apply mod_neg_eq_of_add_eq_zero L.mod
              change L.mod.add (L.mod.smul (h xs) (fc.basis j)) (L.mod.smul (R.neg (h xs)) (fc.basis j)) = L.mod.zero
              rw [← L.mod.add_smul, R.add_neg, mod_zero_smul]⟩,
         fun xs => by
           dsimp only
           by_cases hdeg : totalDeg xs = p
           · rw [hdeg]; exact L.deg_smul _ _ _ (fc.basis_deg j)
           · rw [hh_sc.2 xs hdeg, mod_zero_smul]; exact L.deg_zero _⟩,
        fun xs hlt => by dsimp only; rw [hh_sc.2 xs (by omega), mod_zero_smul],
        fun xs hdeg => by
          change L.mod.smul (c₁.1 xs) (fc.basis j) =
            L.mod.add (L.mod.smul (c₂.1 xs) (fc.basis j)) (dCERaw L (fun ys => L.mod.smul (h ys) (fc.basis j)) xs)
          unfold dCERaw
          have hadj0 : dAdjRaw L (fun ys => L.mod.smul (h ys) (fc.basis j)) xs = L.mod.zero :=
            inFilt_dAdjRaw L p (fun ys => L.mod.smul (h ys) (fc.basis j))
              (fun ys hy => by dsimp only; rw [hh_sc.2 ys (by omega), mod_zero_smul]) xs (by omega)
          rw [hadj0, mod_add_zero, dTrivRaw_smul_const L h (fc.basis j) xs]
          exact (congrArg (fun u => L.mod.smul u (fc.basis j)) (hh_eq xs)).trans (L.mod.add_smul _ _ _)⟩)

private def e1InvFun {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int)
    (p n r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r)
    (y : Fin r → ScalarCoh L p n) : E1Term L m p n :=
  finSumOp (Quot.mk (E1CohRel L m p (n := n)) (e1ZeroCocycle L m p n)) (e1AddOp L m p n)
    (fun j => e1EmbedComp L m p n r fc j (y j))

private def scZeroCocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat) :
    ScalarCocycle L p n :=
  ⟨fun _ => R.zero,
   ⟨⟨⟨fun _ _ _ _ _ _ => (R.zero_add R.zero).symm,
      fun _ _ a _ => (ring_mul_zero R a).symm,
      fun _ _ _ => (signSmul_zero (rModSelf R) _).symm⟩,
     fun _ _ => rfl⟩,
    by
      funext xs; cases n with
      | zero => rfl
      | succ q =>
        simp only [dTrivRaw]
        have hz : modFinSum (rModSelf R) (fun i : Fin (q + 2) => modFinSum (rModSelf R) (fun j' : Fin (q + 1) =>
            if i.val ≤ j'.val then signSmul (rModSelf R) (pullPairSignBool xs i j') R.zero else (rModSelf R).zero)) = (rModSelf R).zero := by
          refine (modFinSum_congr (rModSelf R) (fun i => ?_)).trans (modFinSum_zero (rModSelf R) (q + 2))
          refine (modFinSum_congr (rModSelf R) (fun j' => ?_)).trans (modFinSum_zero (rModSelf R) (q + 1))
          by_cases h : i.val ≤ j'.val
          · rw [if_pos h]; exact signSmul_zero (rModSelf R) _
          · rw [if_neg h]
        rw [hz]; exact mod_neg_zero (rModSelf R)⟩⟩

private def scAddCocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat)
    (a b : ScalarCocycle L p n) : ScalarCocycle L p n :=
  ⟨fun xs => R.add (a.1 xs) (b.1 xs),
   ⟨⟨⟨fun xs i x y hd hp => by
        dsimp only
        have ha := a.2.1.1.1 xs i x y hd hp
        have hb := b.2.1.1.1 xs i x y hd hp
        change a.1 (finUpdate xs i (homAdd L x y hd hp)) = R.add (a.1 (finUpdate xs i x)) (a.1 (finUpdate xs i y)) at ha
        change b.1 (finUpdate xs i (homAdd L x y hd hp)) = R.add (b.1 (finUpdate xs i x)) (b.1 (finUpdate xs i y)) at hb
        change R.add (a.1 (finUpdate xs i (homAdd L x y hd hp))) (b.1 (finUpdate xs i (homAdd L x y hd hp))) =
          R.add (R.add (a.1 (finUpdate xs i x)) (b.1 (finUpdate xs i x))) (R.add (a.1 (finUpdate xs i y)) (b.1 (finUpdate xs i y)))
        rw [ha, hb, R.add_assoc, R.add_assoc]
        congr 1; rw [← R.add_assoc, R.add_comm (a.1 (finUpdate xs i y)), R.add_assoc],
      fun xs i c x => by
        dsimp only
        have ha := a.2.1.1.2.1 xs i c x
        have hb := b.2.1.1.2.1 xs i c x
        change a.1 (finUpdate xs i (homSmul L c x)) = R.mul c (a.1 (finUpdate xs i x)) at ha
        change b.1 (finUpdate xs i (homSmul L c x)) = R.mul c (b.1 (finUpdate xs i x)) at hb
        change R.add (a.1 (finUpdate xs i (homSmul L c x))) (b.1 (finUpdate xs i (homSmul L c x))) =
          R.mul c (R.add (a.1 (finUpdate xs i x)) (b.1 (finUpdate xs i x)))
        rw [ha, hb, R.mul_add],
      fun xs i hi => by
        have ha := a.2.1.1.2.2 xs i hi
        have hb := b.2.1.1.2.2 xs i hi
        exact (congrArg (fun u => (rModSelf R).add u (b.1 (finSwapAdj xs i hi))) ha).trans
          ((congrArg (fun v => (rModSelf R).add _ v) hb).trans
            (signSmul_add (rModSelf R) _ (a.1 xs) (b.1 xs)).symm)⟩,
     fun xs hne => by dsimp only; rw [a.2.1.2 xs hne, b.2.1.2 xs hne, R.zero_add]⟩,
    by
      funext xs
      have ha0 : dTrivRaw L (rModSelf R) a.1 xs = R.zero := congrFun a.2.2 xs
      have hb0 : dTrivRaw L (rModSelf R) b.1 xs = R.zero := congrFun b.2.2 xs
      exact (dTrivRaw_add_fun L (rModSelf R) a.1 b.1 xs).trans
        ((congrArg (fun u => R.add u (dTrivRaw L (rModSelf R) b.1 xs)) ha0).trans
          ((congrArg (fun v => R.add R.zero v) hb0).trans (R.zero_add R.zero)))⟩⟩

private def scAddOp {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat) :
    ScalarCoh L p n → ScalarCoh L p n → ScalarCoh L p n :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk (ScalarCohRel L p (n := n)) (scAddCocycle L p n a b)) (by
    intro b₁ b₂ hrel; apply Quot.sound
    cases n with
    | zero => funext xs; change R.add (a.1 xs) (b₁.1 xs) = R.add (a.1 xs) (b₂.1 xs); rw [hrel]
    | succ k =>
      rcases hrel with ⟨h, hh_sc, hh_eq⟩
      refine ⟨h, hh_sc, fun xs => ?_⟩
      exact (congrArg (R.add (a.1 xs)) (hh_eq xs)).trans (R.add_assoc _ _ _).symm)) (by
    intro a₁ a₂ hrel; funext y
    induction y using Quot.ind with
    | _ b =>
      apply Quot.sound
      cases n with
      | zero => funext xs; change R.add (a₁.1 xs) (b.1 xs) = R.add (a₂.1 xs) (b.1 xs); rw [hrel]
      | succ k =>
        rcases hrel with ⟨h, hh_sc, hh_eq⟩
        refine ⟨h, hh_sc, fun xs => ?_⟩
        exact (congrArg (fun u => R.add u (b.1 xs)) (hh_eq xs)).trans
          ((R.add_assoc _ _ _).trans
            ((congrArg (R.add (a₂.1 xs)) (R.add_comm _ _)).trans (R.add_assoc _ _ _).symm)))

private lemma e1_finSum_mk {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat)
    {k : Nat} (F : Fin k → E1Cocycle L m p n) :
    ∃ (S : E1Cocycle L m p n),
      finSumOp (Quot.mk (E1CohRel L m p (n := n)) (e1ZeroCocycle L m p n)) (e1AddOp L m p n)
        (fun i => Quot.mk (E1CohRel L m p (n := n)) (F i)) = Quot.mk (E1CohRel L m p (n := n)) S ∧
      ∀ xs, S.1 xs = modFinSum L.mod (fun i => (F i).1 xs) := by
  induction k with
  | zero => exact ⟨e1ZeroCocycle L m p n, rfl, fun _ => rfl⟩
  | succ k' ih =>
    rcases ih (fun i => F i.succ) with ⟨S', hS'_eq, hS'_val⟩
    refine ⟨e1AddCocycle L m p n (F ⟨0, Nat.zero_lt_succ k'⟩) S', ?_, ?_⟩
    · exact congrArg (e1AddOp L m p n (Quot.mk (E1CohRel L m p (n := n)) (F ⟨0, Nat.zero_lt_succ k'⟩))) hS'_eq
    · intro xs; change L.mod.add ((F ⟨0, Nat.zero_lt_succ k'⟩).1 xs) (S'.1 xs) = _; rw [hS'_val xs]; rfl

private lemma e1_iso_constructive {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int)
    (p n r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r) :
    ∃ (toFun : E1Term L m p n → (Fin r → ScalarCoh L p n))
      (invFun : (Fin r → ScalarCoh L p n) → E1Term L m p n),
      (∀ x, invFun (toFun x) = x) ∧
      (∀ y, toFun (invFun y) = y) ∧
      (∀ (f : E1Cocycle L m p n) (j : Fin r),
        ∃ (c : ScalarCocycle L p n),
          toFun (Quot.mk _ f) j = Quot.mk _ c ∧
          ∀ xs, c.1 xs = if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero) := by
  have hsc_zero_add : ∀ x : ScalarCoh L p n,
      scAddOp L p n (Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n)) x = x := by
    intro x; induction x using Quot.ind with
    | _ c =>
      have h : scAddCocycle L p n (scZeroCocycle L p n) c = c := by
        apply Subtype.ext; funext xs; exact R.zero_add (c.1 xs)
      exact congrArg (Quot.mk (ScalarCohRel L p (n := n))) h
  have hsc_add_zero : ∀ x : ScalarCoh L p n,
      scAddOp L p n x (Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n)) = x := by
    intro x; induction x using Quot.ind with
    | _ c =>
      have h : scAddCocycle L p n c (scZeroCocycle L p n) = c := by
        apply Subtype.ext; funext xs; exact ring_add_zero R (c.1 xs)
      exact congrArg (Quot.mk (ScalarCohRel L p (n := n))) h
  have htoFun_add : ∀ (x y : E1Term L m p n) (j : Fin r),
      e1ToFun L m p n r fc (e1AddOp L m p n x y) j =
        scAddOp L p n (e1ToFun L m p n r fc x j) (e1ToFun L m p n r fc y j) := by
    intro x y j
    induction x using Quot.ind with
    | _ f =>
      induction y using Quot.ind with
      | _ g =>
        have h : e1ToCocycle L m p n r fc (e1AddCocycle L m p n f g) j =
            scAddCocycle L p n (e1ToCocycle L m p n r fc f j) (e1ToCocycle L m p n r fc g j) := by
          apply Subtype.ext; funext xs
          change (if totalDeg xs = p then fc.coord j (L.mod.add (f.1 xs) (g.1 xs)) else R.zero) =
            R.add (if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero)
              (if totalDeg xs = p then fc.coord j (g.1 xs) else R.zero)
          by_cases hdeg : totalDeg xs = p
          · rw [if_pos hdeg, if_pos hdeg, if_pos hdeg]
            have hf := f.2.1.2 xs; rw [hdeg] at hf
            have hg := g.2.1.2 xs; rw [hdeg] at hg
            exact fc.coord_add j _ _ hf hg
          · rw [if_neg hdeg, if_neg hdeg, if_neg hdeg, R.zero_add]
        exact congrArg (Quot.mk (ScalarCohRel L p (n := n))) h
  have htoFun_zero : ∀ j : Fin r,
      e1ToFun L m p n r fc (Quot.mk (E1CohRel L m p (n := n)) (e1ZeroCocycle L m p n)) j =
        Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n) := by
    intro j
    have h : e1ToCocycle L m p n r fc (e1ZeroCocycle L m p n) j = scZeroCocycle L p n := by
      apply Subtype.ext; funext xs
      change (if totalDeg xs = p then fc.coord j L.mod.zero else R.zero) = R.zero
      by_cases hdeg : totalDeg xs = p
      · rw [if_pos hdeg, fc.coord_zero j]
      · rw [if_neg hdeg]
    exact congrArg (Quot.mk (ScalarCohRel L p (n := n))) h
  have htoFun_embed : ∀ (i j : Fin r) (x : ScalarCoh L p n),
      e1ToFun L m p n r fc (e1EmbedComp L m p n r fc i x) j =
        if i = j then x else Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n) := by
    intro i j x
    induction x using Quot.ind with
    | _ c =>
      by_cases hij : i = j
      · have h : e1ToCocycle L m p n r fc (e1EmbedCocycle L m p n r fc i c) j = c := by
          apply Subtype.ext; funext xs
          change (if totalDeg xs = p then fc.coord j (L.mod.smul (c.1 xs) (fc.basis i)) else R.zero) = c.1 xs
          by_cases hdeg : totalDeg xs = p
          · rw [if_pos hdeg, fc.coord_smul j _ _ (fc.basis_deg i), fc.coord_basis i j, if_pos hij, ring_mul_one]
          · rw [if_neg hdeg, c.2.1.2 xs hdeg]
        exact (congrArg (Quot.mk (ScalarCohRel L p (n := n))) h).trans (if_pos hij).symm
      · have h : e1ToCocycle L m p n r fc (e1EmbedCocycle L m p n r fc i c) j = scZeroCocycle L p n := by
          apply Subtype.ext; funext xs
          change (if totalDeg xs = p then fc.coord j (L.mod.smul (c.1 xs) (fc.basis i)) else R.zero) = R.zero
          by_cases hdeg : totalDeg xs = p
          · rw [if_pos hdeg, fc.coord_smul j _ _ (fc.basis_deg i), fc.coord_basis i j, if_neg hij, ring_mul_zero]
          · rw [if_neg hdeg]
        exact (congrArg (Quot.mk (ScalarCohRel L p (n := n))) h).trans (if_neg hij).symm
  refine ⟨e1ToFun L m p n r fc, e1InvFun L m p n r fc, ?_, ?_, ?_⟩
  · intro x; induction x using Quot.ind with
    | _ f =>
      change finSumOp (Quot.mk (E1CohRel L m p (n := n)) (e1ZeroCocycle L m p n)) (e1AddOp L m p n)
        (fun j => Quot.mk (E1CohRel L m p (n := n)) (e1EmbedCocycle L m p n r fc j (e1ToCocycle L m p n r fc f j))) =
        Quot.mk (E1CohRel L m p (n := n)) f
      rcases e1_finSum_mk L m p n (fun j => e1EmbedCocycle L m p n r fc j (e1ToCocycle L m p n r fc f j)) with ⟨S, hS_eq, hS_val⟩
      rw [hS_eq]
      apply Quot.sound
      have heq_p : ∀ xs, totalDeg xs = p → S.1 xs = f.1 xs := by
        intro xs hdeg
        rw [hS_val xs]
        have hf := f.2.1.2 xs; rw [hdeg] at hf
        have hexp := fc.expand (f.1 xs) hf
        rw [hexp]
        apply modFinSum_congr L.mod; intro j
        change L.mod.smul (if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero) (fc.basis j) = _
        rw [if_pos hdeg]
      cases n with
      | zero => exact heq_p
      | succ k =>
        refine ⟨fun _ => L.mod.zero,
          ⟨⟨fun _ _ _ _ _ _ => (L.mod.zero_add L.mod.zero).symm,
            fun _ _ a _ => (mod_smul_zero L.mod a).symm,
            fun _ _ _ => (signSmul_zero L.mod _).symm⟩,
           fun _ => L.deg_zero _⟩,
          fun _ _ => rfl, ?_⟩
        intro xs hdeg
        have hz0 : dCERaw L (fun _ : Fin k → HomInput L => L.mod.zero) xs = L.mod.zero := by
          unfold dCERaw dAdjRaw
          have h1 : dTrivRaw L L.mod (fun _ : Fin k → HomInput L => L.mod.zero) xs = L.mod.zero := by
            cases k with
            | zero => rfl
            | succ q =>
              simp only [dTrivRaw]
              have hz : modFinSum L.mod (fun i : Fin (q + 2) => modFinSum L.mod (fun j' : Fin (q + 1) =>
                  if i.val ≤ j'.val then signSmul L.mod (pullPairSignBool xs i j') L.mod.zero else L.mod.zero)) = L.mod.zero := by
                refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (q + 2))
                refine (modFinSum_congr L.mod (fun j' => ?_)).trans (modFinSum_zero L.mod (q + 1))
                by_cases h : i.val ≤ j'.val
                · rw [if_pos h, signSmul_zero]
                · rw [if_neg h]
              rw [hz, mod_neg_zero]
          have h2 : modFinSum L.mod (fun i : Fin (k + 1) =>
              signSmul L.mod (pullSignBool xs i) (L.bracket (xs i).val L.mod.zero)) = L.mod.zero := by
            refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (k + 1))
            rw [bracket_zero_right, signSmul_zero]
          rw [h1, h2, L.mod.zero_add]
        rw [heq_p xs hdeg, hz0, mod_add_zero]
  · intro y; funext j
    have heq : (fun i : Fin r => e1ToFun L m p n r fc (e1EmbedComp L m p n r fc i (y i)) j) =
        fun i : Fin r => if i = j then y j else Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n) := by
      funext i; rw [htoFun_embed]
      by_cases hij : i = j
      · subst hij; rfl
      · exact (if_neg hij).trans (if_neg hij).symm
    exact (finSumOp_map (Quot.mk (E1CohRel L m p (n := n)) (e1ZeroCocycle L m p n)) (e1AddOp L m p n)
          (Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n)) (scAddOp L p n)
          (fun x => e1ToFun L m p n r fc x j) (htoFun_zero j) (fun a b => htoFun_add a b j)
          (fun i => e1EmbedComp L m p n r fc i (y i))).trans
      ((congrArg (finSumOp (Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n)) (scAddOp L p n)) heq).trans
        (finSumOp_single (Quot.mk (ScalarCohRel L p (n := n)) (scZeroCocycle L p n)) (scAddOp L p n)
          hsc_zero_add hsc_add_zero j (y j)))
  · intro f j
    exact ⟨e1ToCocycle L m p n r fc f j, rfl, fun _ => rfl⟩

/-! ### Section 5: Part 2 — Homogeneous degree decomposition and explicit `d_1` / `d_r` formulas -/

private lemma part2_hom_decomp {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hp : InFilt L p f)
    (k : Nat) (xs : Fin (n + 1) → HomInput L) (hdeg : totalDeg xs = p + k) :
    dCERaw L f xs =
      L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
        (modFinSum L.mod (fun j : Fin k =>
          dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs)) := by
  unfold dCERaw
  rw [dTrivRaw_homPart_eq L (p + k) f xs hdeg]
  congr 1
  unfold dAdjRaw dAdjDegRaw
  rw [modFinSum_comm L.mod (fun j i =>
    if (xs i).deg = j.val + 1 then
      signSmul L.mod (pullSignBool xs i) (L.bracket (xs i).val (homPartRaw L (p + k - (j.val + 1)) f (finRemove i xs)))
    else L.mod.zero)]
  apply modFinSum_congr L.mod; intro i
  have htd := totalDeg_finRemove i xs
  have hpos := (xs i).deg_pos
  by_cases hle : (xs i).deg ≤ k
  · let j₀ : Fin k := ⟨(xs i).deg - 1, by omega⟩
    have hj₀ : (xs i).deg = j₀.val + 1 := by change (xs i).deg = (xs i).deg - 1 + 1; omega
    have hsing : modFinSum L.mod (fun j : Fin k =>
        if (xs i).deg = j.val + 1 then
          signSmul L.mod (pullSignBool xs i) (L.bracket (xs i).val (homPartRaw L (p + k - (j.val + 1)) f (finRemove i xs)))
        else L.mod.zero) =
      modFinSum L.mod (fun j : Fin k =>
        if j = j₀ then signSmul L.mod (pullSignBool xs i) (L.bracket (xs i).val (f (finRemove i xs))) else L.mod.zero) := by
      apply modFinSum_congr L.mod; intro j
      by_cases hj : j = j₀
      · subst hj; rw [if_pos hj₀, if_pos rfl]
        unfold homPartRaw
        rw [if_pos (by omega)]
      · have hne : (xs i).deg ≠ j.val + 1 := fun h => hj (Fin.ext (by change j.val = (xs i).deg - 1; omega))
        rw [if_neg hne, if_neg hj]
    rw [hsing, modFinSum_single L.mod j₀]
  · have hrem_lt : totalDeg (finRemove i xs) < p := by omega
    rw [hp _ hrem_lt, bracket_zero_right, signSmul_zero]
    symm
    refine (modFinSum_congr L.mod (fun j => ?_)).trans (modFinSum_zero L.mod k)
    exact if_neg (by omega)

private lemma part2_inFilt_iff {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hp : InFilt L p f) (r : Nat) :
    InFilt L (p + r) (dCERaw L f) ↔
      ∀ (k : Nat), k < r → ∀ (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
        L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
          (modFinSum L.mod (fun j : Fin k =>
            dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs)) = L.mod.zero := by
  constructor
  · intro hfilt k hk xs hdeg
    rw [← part2_hom_decomp L p n f hp k xs hdeg]
    exact hfilt xs (by omega)
  · intro htri xs hlt
    by_cases hlp : totalDeg xs < p
    · exact inFilt_dCERaw L p f hp xs hlp
    · let k := totalDeg xs - p
      have hk : k < r := by omega
      have hdeg : totalDeg xs = p + k := by omega
      rw [part2_hom_decomp L p n f hp k xs hdeg]
      exact htri k hk xs hdeg

private lemma part2_dr_and_cocycle {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f) (hp : InFilt L p f)
    (r : Nat) (_hr : 1 ≤ r) (hfilt : InFilt L (p + r) (dCERaw L f)) :
    (∀ xs, totalDeg xs = p + r → homPartRaw L (p + r) f = (fun _ => L.mod.zero) →
      dCERaw L f xs =
        modFinSum L.mod (fun j : Fin r =>
          dAdjDegRaw L (j.val + 1) (homPartRaw L (p + r - (j.val + 1)) f) xs)) ∧
    dTrivRaw L L.mod (homPartRaw L (p + r) (dCERaw L f)) = fun _ => L.mod.zero := by
  constructor
  · intro xs hdeg hzero
    rw [part2_hom_decomp L p n f hp r xs hdeg, hzero]
    have htriv0 : dTrivRaw L L.mod (fun _ : Fin n → HomInput L => L.mod.zero) xs = L.mod.zero := by
      cases n with
      | zero => rfl
      | succ q =>
        simp only [dTrivRaw]
        have hz : modFinSum L.mod (fun i : Fin (q + 2) => modFinSum L.mod (fun j' : Fin (q + 1) =>
            if i.val ≤ j'.val then signSmul L.mod (pullPairSignBool xs i j') L.mod.zero else L.mod.zero)) = L.mod.zero := by
          refine (modFinSum_congr L.mod (fun i => ?_)).trans (modFinSum_zero L.mod (q + 2))
          refine (modFinSum_congr L.mod (fun j' => ?_)).trans (modFinSum_zero L.mod (q + 1))
          by_cases h : i.val ≤ j'.val
          · rw [if_pos h, signSmul_zero]
          · rw [if_neg h]
        rw [hz, mod_neg_zero]
    rw [htriv0, L.mod.zero_add]
  · funext xs
    by_cases hdeg : totalDeg xs = p + r
    · rw [dTrivRaw_homPart_eq L (p + r) (dCERaw L f) xs hdeg]
      have hdce2 : dCERaw L (dCERaw L f) xs = L.mod.zero :=
        congrFun (dCERaw_dCERaw_eq_zero L m f hf) xs
      have hadj0 : dAdjRaw L (dCERaw L f) xs = L.mod.zero :=
        inFilt_dAdjRaw L (p + r) (dCERaw L f) hfilt xs (by omega)
      change L.mod.add (dTrivRaw L L.mod (dCERaw L f) xs) (dAdjRaw L (dCERaw L f) xs) = L.mod.zero at hdce2
      rw [hadj0, mod_add_zero] at hdce2
      exact hdce2
    · exact dTrivRaw_homPart_ne L (p + r) (dCERaw L f) xs hdeg


/-! ### Section 6: Part 3 — Concrete 5D truncated Neveu-Schwarz superalgebra `L_1^{NS} / (L_1^{NS})_{≥ 6}` -/

private def intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  mul_add := Int.mul_add
  add_mul := Int.add_mul

private def ns5Mod : RMod intRing where
  Carrier := Fin 5 → Int
  zero := fun _ => 0
  add := fun u v i => u i + v i
  neg := fun u i => -(u i)
  smul := fun c u i => Int.mul c (u i)
  add_assoc := fun u v w => by funext i; exact Int.add_assoc (u i) (v i) (w i)
  zero_add := fun u => by funext i; exact Int.zero_add (u i)
  add_comm := fun u v => by funext i; exact Int.add_comm (u i) (v i)
  add_neg := fun u => by funext i; exact Int.add_right_neg (u i)
  smul_add := fun c u v => by funext i; exact Int.mul_add c (u i) (v i)
  add_smul := fun c d u => by funext i; exact Int.add_mul c d (u i)
  mul_smul := fun c d u => by funext i; exact Int.mul_assoc c d (u i)
  one_smul := fun u => by funext i; exact Int.one_mul (u i)

private def fin5_0 : Fin 5 := ⟨0, by omega⟩
private def fin5_1 : Fin 5 := ⟨1, by omega⟩
private def fin5_2 : Fin 5 := ⟨2, by omega⟩
private def fin5_3 : Fin 5 := ⟨3, by omega⟩
private def fin5_4 : Fin 5 := ⟨4, by omega⟩

private def ns5Bracket (u v : Fin 5 → Int) : Fin 5 → Int := fun i =>
  match i.val with
  | 0 => 0
  | 1 => 2 * (u fin5_0 * v fin5_0)
  | 2 => 0
  | 3 => 2 * (u fin5_0 * v fin5_2) + 2 * (u fin5_2 * v fin5_0)
  | 4 => (-2) * (u fin5_1 * v fin5_2) + 2 * (u fin5_2 * v fin5_1) + u fin5_3 * v fin5_0 - u fin5_0 * v fin5_3
  | _ => 0

private def ns5IsHom (d : Nat) (p : Bool) (u : Fin 5 → Int) : Prop :=
  ∀ i : Fin 5, u i ≠ 0 → i.val + 1 = d ∧ (i.val % 2 == 0) = p

private def ns5IsDeg (k : Int) (u : Fin 5 → Int) : Prop :=
  ∀ i : Fin 5, u i ≠ 0 → Int.ofNat (i.val + 1) = k

private lemma ns5_parity_zeros (d : Nat) (p : Bool) (u : Fin 5 → Int) (hu : ns5IsHom d p u) :
    (p = true → u fin5_1 = 0 ∧ u fin5_3 = 0) ∧
    (p = false → u fin5_0 = 0 ∧ u fin5_2 = 0 ∧ u fin5_4 = 0) := by
  constructor
  · intro hp; subst hp
    refine ⟨?_, ?_⟩
    · by_cases h : u fin5_1 = 0
      · exact h
      · exact absurd (hu fin5_1 h).2 (by decide)
    · by_cases h : u fin5_3 = 0
      · exact h
      · exact absurd (hu fin5_3 h).2 (by decide)
  · intro hp; subst hp
    refine ⟨?_, ?_, ?_⟩
    · by_cases h : u fin5_0 = 0
      · exact h
      · exact absurd (hu fin5_0 h).2 (by decide)
    · by_cases h : u fin5_2 = 0
      · exact h
      · exact absurd (hu fin5_2 h).2 (by decide)
    · by_cases h : u fin5_4 = 0
      · exact h
      · exact absurd (hu fin5_4 h).2 (by decide)

private lemma ns5_int_mul_zero_eq {a b : Int} (h : a * b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha; rw [ha, Int.zero_mul] at h; exact h rfl
  · intro hb; rw [hb, Int.mul_zero] at h; exact h rfl

private lemma ns5_bracket_skew (d₁ d₂ : Nat) (p₁ p₂ : Bool) (x y : Fin 5 → Int)
    (hx : ns5IsHom d₁ p₁ x) (hy : ns5IsHom d₂ p₂ y) :
    ns5Bracket x y = signSmul ns5Mod (xor true (p₁ && p₂)) (ns5Bracket y x) := by
  have hpx := ns5_parity_zeros d₁ p₁ x hx
  have hpy := ns5_parity_zeros d₂ p₂ y hy
  cases p₁ <;> cases p₂
  · rcases hpx.2 rfl with ⟨hx0, hx2, _⟩
    rcases hpy.2 rfl with ⟨hy0, hy2, _⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * y fin5_0) = -(2 * (y fin5_0 * x fin5_0))
      rw [hx0, hy0]; rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0) =
        -(2 * (y fin5_0 * x fin5_2) + 2 * (y fin5_2 * x fin5_0))
      rw [hx0, hx2, hy0, hy2]; rfl
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) +
          x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3 =
        -((-2) * (y fin5_1 * x fin5_2) + 2 * (y fin5_2 * x fin5_1) +
          y fin5_3 * x fin5_0 - y fin5_0 * x fin5_3)
      rw [hx0, hx2, hy0, hy2]
      simp only [Int.mul_zero, Int.zero_mul]; rfl
  · rcases hpx.2 rfl with ⟨hx0, hx2, _⟩
    rcases hpy.1 rfl with ⟨hy1, hy3⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * y fin5_0) = -(2 * (y fin5_0 * x fin5_0))
      rw [hx0]; simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0) =
        -(2 * (y fin5_0 * x fin5_2) + 2 * (y fin5_2 * x fin5_0))
      rw [hx0, hx2]; simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) +
          x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3 =
        -((-2) * (y fin5_1 * x fin5_2) + 2 * (y fin5_2 * x fin5_1) +
          y fin5_3 * x fin5_0 - y fin5_0 * x fin5_3)
      rw [hx0, hx2, hy1, hy3]
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero]
      have h1 : x fin5_1 * y fin5_2 = y fin5_2 * x fin5_1 := Int.mul_comm _ _
      have h2 : x fin5_3 * y fin5_0 = y fin5_0 * x fin5_3 := Int.mul_comm _ _
      omega
  · rcases hpx.1 rfl with ⟨hx1, hx3⟩
    rcases hpy.2 rfl with ⟨hy0, hy2, _⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * y fin5_0) = -(2 * (y fin5_0 * x fin5_0))
      rw [hy0]; simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0) =
        -(2 * (y fin5_0 * x fin5_2) + 2 * (y fin5_2 * x fin5_0))
      rw [hy0, hy2]; simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) +
          x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3 =
        -((-2) * (y fin5_1 * x fin5_2) + 2 * (y fin5_2 * x fin5_1) +
          y fin5_3 * x fin5_0 - y fin5_0 * x fin5_3)
      rw [hx1, hx3, hy0, hy2]
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero]
      have h1 : x fin5_2 * y fin5_1 = y fin5_1 * x fin5_2 := Int.mul_comm _ _
      have h2 : x fin5_0 * y fin5_3 = y fin5_3 * x fin5_0 := Int.mul_comm _ _
      omega
  · rcases hpx.1 rfl with ⟨hx1, hx3⟩
    rcases hpy.1 rfl with ⟨hy1, hy3⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * y fin5_0) = 2 * (y fin5_0 * x fin5_0)
      rw [Int.mul_comm (x fin5_0) (y fin5_0)]
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0) =
        2 * (y fin5_0 * x fin5_2) + 2 * (y fin5_2 * x fin5_0)
      have h1 : x fin5_0 * y fin5_2 = y fin5_2 * x fin5_0 := Int.mul_comm _ _
      have h2 : x fin5_2 * y fin5_0 = y fin5_0 * x fin5_2 := Int.mul_comm _ _
      omega
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) +
          x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3 =
        (-2) * (y fin5_1 * x fin5_2) + 2 * (y fin5_2 * x fin5_1) +
          y fin5_3 * x fin5_0 - y fin5_0 * x fin5_3
      rw [hx1, hx3, hy1, hy3]; simp only [Int.mul_zero, Int.zero_mul]

private lemma ns5_jacobi_odd_arith (x0 x2 y0 y2 z0 z2 : Int) :
    2 * (x2 * (2 * (y0 * z0))) - x0 * (2 * (y0 * z2) + 2 * (y2 * z0)) =
      ((-2) * (2 * (x0 * y0) * z2) + (2 * (x0 * y2) + 2 * (x2 * y0)) * z0) +
      -(2 * (y2 * (2 * (x0 * z0))) - y0 * (2 * (x0 * z2) + 2 * (x2 * z0))) := by
  have m1 : x2 * (2 * (y0 * z0)) = 2 * (y0 * (x2 * z0)) := by
    rw [← Int.mul_assoc, Int.mul_comm x2 2, Int.mul_assoc, ← Int.mul_assoc x2 y0 z0, Int.mul_comm x2 y0, Int.mul_assoc]
  have m2 : x0 * (2 * (y0 * z2)) = 2 * (y0 * (x0 * z2)) := by
    rw [← Int.mul_assoc, Int.mul_comm x0 2, Int.mul_assoc, ← Int.mul_assoc x0 y0 z2, Int.mul_comm x0 y0, Int.mul_assoc]
  have m3 : x0 * (2 * (y2 * z0)) = 2 * (y2 * (x0 * z0)) := by
    rw [← Int.mul_assoc, Int.mul_comm x0 2, Int.mul_assoc, ← Int.mul_assoc x0 y2 z0, Int.mul_comm x0 y2, Int.mul_assoc]
  have m4 : 2 * (x0 * y0) * z2 = 2 * (y0 * (x0 * z2)) := by
    rw [Int.mul_assoc 2, Int.mul_comm x0 y0, Int.mul_assoc y0 x0 z2]
  have m5 : 2 * (x0 * y2) * z0 = 2 * (y2 * (x0 * z0)) := by
    rw [Int.mul_assoc 2, Int.mul_comm x0 y2, Int.mul_assoc y2 x0 z0]
  have m6 : 2 * (x2 * y0) * z0 = 2 * (y0 * (x2 * z0)) := by
    rw [Int.mul_assoc 2, Int.mul_comm x2 y0, Int.mul_assoc y0 x2 z0]
  have m7 : y2 * (2 * (x0 * z0)) = 2 * (y2 * (x0 * z0)) := by
    rw [← Int.mul_assoc, Int.mul_comm y2 2, Int.mul_assoc]
  have m8 : y0 * (2 * (x0 * z2)) = 2 * (y0 * (x0 * z2)) := by
    rw [← Int.mul_assoc, Int.mul_comm y0 2, Int.mul_assoc]
  have m9 : y0 * (2 * (x2 * z0)) = 2 * (y0 * (x2 * z0)) := by
    rw [← Int.mul_assoc, Int.mul_comm y0 2, Int.mul_assoc]
  rw [Int.mul_add x0, Int.add_mul (2 * (x0 * y2)), Int.mul_add y0,
      m1, m2, m3, m4, m5, m6, m7, m8, m9]
  omega

private lemma ns5_bracket_jacobi_gen (d₁ d₂ : Nat) (p₁ p₂ : Bool) (x y z : Fin 5 → Int)
    (hx : ns5IsHom d₁ p₁ x) (hy : ns5IsHom d₂ p₂ y) :
    ns5Bracket x (ns5Bracket y z) =
      ns5Mod.add (ns5Bracket (ns5Bracket x y) z)
        (signSmul ns5Mod (p₁ && p₂) (ns5Bracket y (ns5Bracket x z))) := by
  have hpx := ns5_parity_zeros d₁ p₁ x hx
  have hpy := ns5_parity_zeros d₂ p₂ y hy
  cases p₁ <;> cases p₂
  · rcases hpx.2 rfl with ⟨hx0, hx2, _⟩
    rcases hpy.2 rfl with ⟨hy0, hy2, _⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * 0) = 2 * (0 * z fin5_0) + 2 * (y fin5_0 * 0)
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * 0) + 2 * (x fin5_2 * 0) =
        (2 * (0 * z fin5_2) + 2 * (0 * z fin5_0)) +
        (2 * (y fin5_0 * 0) + 2 * (y fin5_2 * 0))
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * 0) + 2 * (x fin5_2 * (2 * (y fin5_0 * z fin5_0))) +
          x fin5_3 * 0 - x fin5_0 * (2 * (y fin5_0 * z fin5_2) + 2 * (y fin5_2 * z fin5_0)) =
        ((-2) * (2 * (x fin5_0 * y fin5_0) * z fin5_2) + 2 * (0 * z fin5_1) +
          (2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0)) * z fin5_0 - 0 * z fin5_3) +
        ((-2) * (y fin5_1 * 0) + 2 * (y fin5_2 * (2 * (x fin5_0 * z fin5_0))) +
          y fin5_3 * 0 - y fin5_0 * (2 * (x fin5_0 * z fin5_2) + 2 * (x fin5_2 * z fin5_0)))
      rw [hx0, hx2, hy0, hy2]; simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]; rfl
  · rcases hpx.2 rfl with ⟨hx0, hx2, _⟩
    rcases hpy.1 rfl with ⟨hy1, hy3⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * 0) = 2 * (0 * z fin5_0) + 2 * (y fin5_0 * 0)
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * 0) + 2 * (x fin5_2 * 0) =
        (2 * (0 * z fin5_2) + 2 * (0 * z fin5_0)) +
        (2 * (y fin5_0 * 0) + 2 * (y fin5_2 * 0))
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * 0) + 2 * (x fin5_2 * (2 * (y fin5_0 * z fin5_0))) +
          x fin5_3 * 0 - x fin5_0 * (2 * (y fin5_0 * z fin5_2) + 2 * (y fin5_2 * z fin5_0)) =
        ((-2) * (2 * (x fin5_0 * y fin5_0) * z fin5_2) + 2 * (0 * z fin5_1) +
          (2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0)) * z fin5_0 - 0 * z fin5_3) +
        ((-2) * (y fin5_1 * 0) + 2 * (y fin5_2 * (2 * (x fin5_0 * z fin5_0))) +
          y fin5_3 * 0 - y fin5_0 * (2 * (x fin5_0 * z fin5_2) + 2 * (x fin5_2 * z fin5_0)))
      rw [hx0, hx2, hy1, hy3]; simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]; rfl
  · rcases hpx.1 rfl with ⟨hx1, hx3⟩
    rcases hpy.2 rfl with ⟨hy0, hy2, _⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * 0) = 2 * (0 * z fin5_0) + 2 * (y fin5_0 * 0)
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * 0) + 2 * (x fin5_2 * 0) =
        (2 * (0 * z fin5_2) + 2 * (0 * z fin5_0)) +
        (2 * (y fin5_0 * 0) + 2 * (y fin5_2 * 0))
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * 0) + 2 * (x fin5_2 * (2 * (y fin5_0 * z fin5_0))) +
          x fin5_3 * 0 - x fin5_0 * (2 * (y fin5_0 * z fin5_2) + 2 * (y fin5_2 * z fin5_0)) =
        ((-2) * (2 * (x fin5_0 * y fin5_0) * z fin5_2) + 2 * (0 * z fin5_1) +
          (2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0)) * z fin5_0 - 0 * z fin5_3) +
        ((-2) * (y fin5_1 * 0) + 2 * (y fin5_2 * (2 * (x fin5_0 * z fin5_0))) +
          y fin5_3 * 0 - y fin5_0 * (2 * (x fin5_0 * z fin5_2) + 2 * (x fin5_2 * z fin5_0)))
      rw [hx1, hx3, hy0, hy2]; simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]; rfl
  · rcases hpx.1 rfl with ⟨hx1, hx3⟩
    rcases hpy.1 rfl with ⟨hy1, hy3⟩
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * 0) = 2 * (0 * z fin5_0) + -(2 * (y fin5_0 * 0))
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * 0) + 2 * (x fin5_2 * 0) =
        (2 * (0 * z fin5_2) + 2 * (0 * z fin5_0)) +
        -(2 * (y fin5_0 * 0) + 2 * (y fin5_2 * 0))
      simp only [Int.mul_zero, Int.zero_mul]; rfl
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * 0) + 2 * (x fin5_2 * (2 * (y fin5_0 * z fin5_0))) +
          x fin5_3 * 0 - x fin5_0 * (2 * (y fin5_0 * z fin5_2) + 2 * (y fin5_2 * z fin5_0)) =
        ((-2) * (2 * (x fin5_0 * y fin5_0) * z fin5_2) + 2 * (0 * z fin5_1) +
          (2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0)) * z fin5_0 - 0 * z fin5_3) +
        -((-2) * (y fin5_1 * 0) + 2 * (y fin5_2 * (2 * (x fin5_0 * z fin5_0))) +
          y fin5_3 * 0 - y fin5_0 * (2 * (x fin5_0 * z fin5_2) + 2 * (x fin5_2 * z fin5_0)))
      simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero]
      exact ns5_jacobi_odd_arith (x fin5_0) (x fin5_2) (y fin5_0) (y fin5_2) (z fin5_0) (z fin5_2)

private def ns5Alg : PosGradedLieSuperAlg intRing where
  mod := ns5Mod
  bracket := ns5Bracket
  IsHom := ns5IsHom
  IsDeg := ns5IsDeg
  hom_zero := fun _ _ _ h => absurd rfl h
  hom_add := fun d p x y hx hy i hne => by
    by_cases hxi : x i = 0
    · apply hy i; intro hyi; apply hne; change x i + y i = 0; rw [hxi, hyi]; rfl
    · exact hx i hxi
  hom_neg := fun d p x hx i hne => hx i (fun h => hne (by change -(x i) = 0; rw [h]; rfl))
  hom_smul := fun d p c x hx i hne => hx i (fun h => hne (by change Int.mul c (x i) = 0; rw [h]; exact Int.mul_zero c))
  deg_zero := fun _ _ h => absurd rfl h
  deg_add := fun k x y hx hy i hne => by
    by_cases hxi : x i = 0
    · apply hy i; intro hyi; apply hne; change x i + y i = 0; rw [hxi, hyi]; rfl
    · exact hx i hxi
  deg_neg := fun k x hx i hne => hx i (fun h => hne (by change -(x i) = 0; rw [h]; rfl))
  deg_smul := fun k c x hx i hne => hx i (fun h => hne (by change Int.mul c (x i) = 0; rw [h]; exact Int.mul_zero c))
  hom_to_deg := fun d p x hx i hne => congrArg Int.ofNat (hx i hne).1
  bracket_add_left := fun x y z => by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * ((x fin5_0 + y fin5_0) * z fin5_0) = 2 * (x fin5_0 * z fin5_0) + 2 * (y fin5_0 * z fin5_0)
      rw [Int.add_mul, Int.mul_add]
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * ((x fin5_0 + y fin5_0) * z fin5_2) + 2 * ((x fin5_2 + y fin5_2) * z fin5_0) =
        (2 * (x fin5_0 * z fin5_2) + 2 * (x fin5_2 * z fin5_0)) + (2 * (y fin5_0 * z fin5_2) + 2 * (y fin5_2 * z fin5_0))
      simp only [Int.add_mul, Int.mul_add]; omega
    | ⟨4, _⟩ =>
      change (-2) * ((x fin5_1 + y fin5_1) * z fin5_2) + 2 * ((x fin5_2 + y fin5_2) * z fin5_1) +
          (x fin5_3 + y fin5_3) * z fin5_0 - (x fin5_0 + y fin5_0) * z fin5_3 =
        ((-2) * (x fin5_1 * z fin5_2) + 2 * (x fin5_2 * z fin5_1) + x fin5_3 * z fin5_0 - x fin5_0 * z fin5_3) +
        ((-2) * (y fin5_1 * z fin5_2) + 2 * (y fin5_2 * z fin5_1) + y fin5_3 * z fin5_0 - y fin5_0 * z fin5_3)
      simp only [Int.add_mul, Int.mul_add]; omega
  bracket_add_right := fun x y z => by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * (y fin5_0 + z fin5_0)) = 2 * (x fin5_0 * y fin5_0) + 2 * (x fin5_0 * z fin5_0)
      rw [Int.mul_add, Int.mul_add]
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * (y fin5_2 + z fin5_2)) + 2 * (x fin5_2 * (y fin5_0 + z fin5_0)) =
        (2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0)) + (2 * (x fin5_0 * z fin5_2) + 2 * (x fin5_2 * z fin5_0))
      simp only [Int.mul_add]; omega
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * (y fin5_2 + z fin5_2)) + 2 * (x fin5_2 * (y fin5_1 + z fin5_1)) +
          x fin5_3 * (y fin5_0 + z fin5_0) - x fin5_0 * (y fin5_3 + z fin5_3) =
        ((-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) + x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3) +
        ((-2) * (x fin5_1 * z fin5_2) + 2 * (x fin5_2 * z fin5_1) + x fin5_3 * z fin5_0 - x fin5_0 * z fin5_3)
      simp only [Int.mul_add]; omega
  bracket_smul_left := fun (c : Int) x y => by
    funext i; match i with
    | ⟨0, _⟩ => exact (Int.mul_zero c).symm
    | ⟨1, _⟩ =>
      change 2 * (c * x fin5_0 * y fin5_0) = c * (2 * (x fin5_0 * y fin5_0))
      rw [Int.mul_assoc c (x fin5_0) (y fin5_0), ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2]
    | ⟨2, _⟩ => exact (Int.mul_zero c).symm
    | ⟨3, _⟩ =>
      change 2 * (c * x fin5_0 * y fin5_2) + 2 * (c * x fin5_2 * y fin5_0) =
        c * (2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0))
      rw [Int.mul_add,
          Int.mul_assoc c (x fin5_0) (y fin5_2), ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2,
          Int.mul_assoc c (x fin5_2) (y fin5_0), ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2]
    | ⟨4, _⟩ =>
      change (-2) * (c * x fin5_1 * y fin5_2) + 2 * (c * x fin5_2 * y fin5_1) +
          c * x fin5_3 * y fin5_0 - c * x fin5_0 * y fin5_3 =
        c * ((-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) + x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3)
      rw [Int.mul_sub, Int.mul_add, Int.mul_add]
      have h1 : (-2) * (c * x fin5_1 * y fin5_2) = c * ((-2) * (x fin5_1 * y fin5_2)) := by
        rw [Int.mul_assoc c (x fin5_1) (y fin5_2), ← Int.mul_assoc (-2) c, Int.mul_comm (-2) c, Int.mul_assoc c (-2)]
      have h2 : 2 * (c * x fin5_2 * y fin5_1) = c * (2 * (x fin5_2 * y fin5_1)) := by
        rw [Int.mul_assoc c (x fin5_2) (y fin5_1), ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2]
      rw [h1, h2, Int.mul_assoc c (x fin5_3), Int.mul_assoc c (x fin5_0)]
  bracket_smul_right := fun (c : Int) x y => by
    funext i; match i with
    | ⟨0, _⟩ => exact (Int.mul_zero c).symm
    | ⟨1, _⟩ =>
      change 2 * (x fin5_0 * (c * y fin5_0)) = c * (2 * (x fin5_0 * y fin5_0))
      rw [← Int.mul_assoc (x fin5_0) c (y fin5_0), Int.mul_comm (x fin5_0) c, Int.mul_assoc c (x fin5_0) (y fin5_0),
          ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2]
    | ⟨2, _⟩ => exact (Int.mul_zero c).symm
    | ⟨3, _⟩ =>
      change 2 * (x fin5_0 * (c * y fin5_2)) + 2 * (x fin5_2 * (c * y fin5_0)) =
        c * (2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0))
      rw [Int.mul_add]
      have h1 : 2 * (x fin5_0 * (c * y fin5_2)) = c * (2 * (x fin5_0 * y fin5_2)) := by
        rw [← Int.mul_assoc (x fin5_0) c, Int.mul_comm (x fin5_0) c, Int.mul_assoc c (x fin5_0),
            ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2]
      have h2 : 2 * (x fin5_2 * (c * y fin5_0)) = c * (2 * (x fin5_2 * y fin5_0)) := by
        rw [← Int.mul_assoc (x fin5_2) c, Int.mul_comm (x fin5_2) c, Int.mul_assoc c (x fin5_2),
            ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2]
      rw [h1, h2]
    | ⟨4, _⟩ =>
      change (-2) * (x fin5_1 * (c * y fin5_2)) + 2 * (x fin5_2 * (c * y fin5_1)) +
          x fin5_3 * (c * y fin5_0) - x fin5_0 * (c * y fin5_3) =
        c * ((-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) + x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3)
      rw [Int.mul_sub, Int.mul_add, Int.mul_add]
      have h1 : (-2) * (x fin5_1 * (c * y fin5_2)) = c * ((-2) * (x fin5_1 * y fin5_2)) := by
        rw [← Int.mul_assoc (x fin5_1) c, Int.mul_comm (x fin5_1) c, Int.mul_assoc c (x fin5_1),
            ← Int.mul_assoc (-2) c, Int.mul_comm (-2) c, Int.mul_assoc c (-2)]
      have h2 : 2 * (x fin5_2 * (c * y fin5_1)) = c * (2 * (x fin5_2 * y fin5_1)) := by
        rw [← Int.mul_assoc (x fin5_2) c, Int.mul_comm (x fin5_2) c, Int.mul_assoc c (x fin5_2),
            ← Int.mul_assoc 2 c, Int.mul_comm 2 c, Int.mul_assoc c 2]
      have h3 : x fin5_3 * (c * y fin5_0) = c * (x fin5_3 * y fin5_0) := by
        rw [← Int.mul_assoc (x fin5_3) c, Int.mul_comm (x fin5_3) c, Int.mul_assoc]
      have h4 : x fin5_0 * (c * y fin5_3) = c * (x fin5_0 * y fin5_3) := by
        rw [← Int.mul_assoc (x fin5_0) c, Int.mul_comm (x fin5_0) c, Int.mul_assoc]
      rw [h1, h2, h3, h4]
  bracket_hom := fun d₁ d₂ p₁ p₂ x y hx hy i hne => by
    match i with
    | ⟨0, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩ =>
      have h0 := ns5_int_mul_zero_eq (fun (h : x fin5_0 * y fin5_0 = 0) => hne (by change 2 * (x fin5_0 * y fin5_0) = 0; rw [h]; rfl))
      rcases hx fin5_0 h0.1 with ⟨hd1, hp1⟩; rcases hy fin5_0 h0.2 with ⟨hd2, hp2⟩
      exact ⟨by change 2 = d₁ + d₂; change 1 = d₁ at hd1; change 1 = d₂ at hd2; omega,
             by rw [← hp1, ← hp2]; dsimp only [fin5_0, fin5_1, fin5_2, fin5_3, fin5_4]; rfl⟩
    | ⟨2, _⟩ => exact absurd rfl hne
    | ⟨3, _⟩ =>
      by_cases h02 : x fin5_0 * y fin5_2 = 0
      · have h20 := ns5_int_mul_zero_eq (fun (h : x fin5_2 * y fin5_0 = 0) => hne (by
          change 2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0) = 0; rw [h02, h]; rfl))
        rcases hx fin5_2 h20.1 with ⟨hd1, hp1⟩; rcases hy fin5_0 h20.2 with ⟨hd2, hp2⟩
        exact ⟨by change 4 = d₁ + d₂; change 3 = d₁ at hd1; change 1 = d₂ at hd2; omega,
               by rw [← hp1, ← hp2]; dsimp only [fin5_0, fin5_1, fin5_2, fin5_3, fin5_4]; rfl⟩
      · have h02' := ns5_int_mul_zero_eq h02
        rcases hx fin5_0 h02'.1 with ⟨hd1, hp1⟩; rcases hy fin5_2 h02'.2 with ⟨hd2, hp2⟩
        exact ⟨by change 4 = d₁ + d₂; change 1 = d₁ at hd1; change 3 = d₂ at hd2; omega,
               by rw [← hp1, ← hp2]; dsimp only [fin5_0, fin5_1, fin5_2, fin5_3, fin5_4]; rfl⟩
    | ⟨4, _⟩ =>
      by_cases h12 : x fin5_1 * y fin5_2 = 0
      · by_cases h21 : x fin5_2 * y fin5_1 = 0
        · by_cases h30 : x fin5_3 * y fin5_0 = 0
          · have h03 := ns5_int_mul_zero_eq (fun (h : x fin5_0 * y fin5_3 = 0) => hne (by
              change (-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) +
                x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3 = 0
              rw [h12, h21, h30, h]; rfl))
            rcases hx fin5_0 h03.1 with ⟨hd1, hp1⟩; rcases hy fin5_3 h03.2 with ⟨hd2, hp2⟩
            exact ⟨by change 5 = d₁ + d₂; change 1 = d₁ at hd1; change 4 = d₂ at hd2; omega,
                   by rw [← hp1, ← hp2]; dsimp only [fin5_0, fin5_1, fin5_2, fin5_3, fin5_4]; rfl⟩
          · have h30' := ns5_int_mul_zero_eq h30
            rcases hx fin5_3 h30'.1 with ⟨hd1, hp1⟩; rcases hy fin5_0 h30'.2 with ⟨hd2, hp2⟩
            exact ⟨by change 5 = d₁ + d₂; change 4 = d₁ at hd1; change 1 = d₂ at hd2; omega,
                   by rw [← hp1, ← hp2]; dsimp only [fin5_0, fin5_1, fin5_2, fin5_3, fin5_4]; rfl⟩
        · have h21' := ns5_int_mul_zero_eq h21
          rcases hx fin5_2 h21'.1 with ⟨hd1, hp1⟩; rcases hy fin5_1 h21'.2 with ⟨hd2, hp2⟩
          exact ⟨by change 5 = d₁ + d₂; change 3 = d₁ at hd1; change 2 = d₂ at hd2; omega,
                 by rw [← hp1, ← hp2]; dsimp only [fin5_0, fin5_1, fin5_2, fin5_3, fin5_4]; rfl⟩
      · have h12' := ns5_int_mul_zero_eq h12
        rcases hx fin5_1 h12'.1 with ⟨hd1, hp1⟩; rcases hy fin5_2 h12'.2 with ⟨hd2, hp2⟩
        exact ⟨by change 5 = d₁ + d₂; change 2 = d₁ at hd1; change 3 = d₂ at hd2; omega,
               by rw [← hp1, ← hp2]; dsimp only [fin5_0, fin5_1, fin5_2, fin5_3, fin5_4]; rfl⟩
  bracket_deg := fun d₁ k₂ p₁ x y hx hy i hne => by
    match i with
    | ⟨0, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩ =>
      have h0 := ns5_int_mul_zero_eq (fun (h : x fin5_0 * y fin5_0 = 0) => hne (by change 2 * (x fin5_0 * y fin5_0) = 0; rw [h]; rfl))
      have hd1 := (hx fin5_0 h0.1).1; have hd2 := hy fin5_0 h0.2
      change Int.ofNat (1 + 1) = Int.ofNat d₁ + k₂; change 1 = d₁ at hd1; change Int.ofNat 1 = k₂ at hd2; rw [← hd1, ← hd2]; rfl
    | ⟨2, _⟩ => exact absurd rfl hne
    | ⟨3, _⟩ =>
      by_cases h02 : x fin5_0 * y fin5_2 = 0
      · have h20 := ns5_int_mul_zero_eq (fun (h : x fin5_2 * y fin5_0 = 0) => hne (by
          change 2 * (x fin5_0 * y fin5_2) + 2 * (x fin5_2 * y fin5_0) = 0; rw [h02, h]; rfl))
        have hd1 := (hx fin5_2 h20.1).1; have hd2 := hy fin5_0 h20.2
        change Int.ofNat (3 + 1) = Int.ofNat d₁ + k₂; change 3 = d₁ at hd1; change Int.ofNat 1 = k₂ at hd2; rw [← hd1, ← hd2]; rfl
      · have h02' := ns5_int_mul_zero_eq h02
        have hd1 := (hx fin5_0 h02'.1).1; have hd2 := hy fin5_2 h02'.2
        change Int.ofNat (1 + 3) = Int.ofNat d₁ + k₂; change 1 = d₁ at hd1; change Int.ofNat 3 = k₂ at hd2; rw [← hd1, ← hd2]; rfl
    | ⟨4, _⟩ =>
      by_cases h12 : x fin5_1 * y fin5_2 = 0
      · by_cases h21 : x fin5_2 * y fin5_1 = 0
        · by_cases h30 : x fin5_3 * y fin5_0 = 0
          · have h03 := ns5_int_mul_zero_eq (fun (h : x fin5_0 * y fin5_3 = 0) => hne (by
              change (-2) * (x fin5_1 * y fin5_2) + 2 * (x fin5_2 * y fin5_1) +
                x fin5_3 * y fin5_0 - x fin5_0 * y fin5_3 = 0
              rw [h12, h21, h30, h]; rfl))
            have hd1 := (hx fin5_0 h03.1).1; have hd2 := hy fin5_3 h03.2
            change Int.ofNat (1 + 4) = Int.ofNat d₁ + k₂; change 1 = d₁ at hd1; change Int.ofNat 4 = k₂ at hd2; rw [← hd1, ← hd2]; rfl
          · have h30' := ns5_int_mul_zero_eq h30
            have hd1 := (hx fin5_3 h30'.1).1; have hd2 := hy fin5_0 h30'.2
            change Int.ofNat (4 + 1) = Int.ofNat d₁ + k₂; change 4 = d₁ at hd1; change Int.ofNat 1 = k₂ at hd2; rw [← hd1, ← hd2]; rfl
        · have h21' := ns5_int_mul_zero_eq h21
          have hd1 := (hx fin5_2 h21'.1).1; have hd2 := hy fin5_1 h21'.2
          change Int.ofNat (3 + 2) = Int.ofNat d₁ + k₂; change 3 = d₁ at hd1; change Int.ofNat 2 = k₂ at hd2; rw [← hd1, ← hd2]; rfl
      · have h12' := ns5_int_mul_zero_eq h12
        have hd1 := (hx fin5_1 h12'.1).1; have hd2 := hy fin5_2 h12'.2
        change Int.ofNat (2 + 3) = Int.ofNat d₁ + k₂; change 2 = d₁ at hd1; change Int.ofNat 3 = k₂ at hd2; rw [← hd1, ← hd2]; rfl
  bracket_skew := ns5_bracket_skew
  bracket_jacobi := fun d₁ d₂ _ p₁ p₂ _ x y z hx hy _ => ns5_bracket_jacobi_gen d₁ d₂ p₁ p₂ x y z hx hy
  bracket_jacobi_deg := fun d₁ d₂ _ p₁ p₂ x y z hx hy _ => ns5_bracket_jacobi_gen d₁ d₂ p₁ p₂ x y z hx hy

private def ns5Basis (idx : Fin 5) : HomInput ns5Alg where
  deg := idx.val + 1
  par := (idx.val % 2 == 0)
  val := fun i => if i = idx then 1 else 0
  deg_pos := Nat.succ_pos _
  is_hom := fun i hne => by
    by_cases hi : i = idx
    · subst hi; exact ⟨rfl, rfl⟩
    · exact absurd (if_neg hi) hne

private def ns5_e1 : HomInput ns5Alg := ns5Basis fin5_0
private def ns5_e2 : HomInput ns5Alg := ns5Basis fin5_1
private def ns5_e3 : HomInput ns5Alg := ns5Basis fin5_2
private def ns5_e4 : HomInput ns5Alg := ns5Basis fin5_3
private def ns5_e5 : HomInput ns5Alg := ns5Basis fin5_4

private lemma part3_witness :
    ∃ (R : CommRingData) (L : PosGradedLieSuperAlg R)
       (e₁ e₂ e₃ e₄ e₅ : HomInput L),
      e₁.deg = 1 ∧ e₁.par = true ∧
      e₂.deg = 2 ∧ e₂.par = false ∧
      e₃.deg = 3 ∧ e₃.par = true ∧
      e₄.deg = 4 ∧ e₄.par = false ∧
      e₅.deg = 5 ∧ e₅.par = true ∧
      e₅.val ≠ L.mod.zero ∧
      L.bracket e₁.val e₁.val = L.mod.add e₂.val e₂.val ∧
      L.bracket e₁.val e₃.val = L.mod.add e₄.val e₄.val ∧
      L.bracket e₂.val e₃.val = L.mod.neg (L.mod.add e₅.val e₅.val) ∧
      L.bracket e₄.val e₁.val = e₅.val ∧
      (∃ (ψ : (Fin 1 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 1 1 ψ ∧ InFilt L 3 ψ ∧ InFilt L 4 (dCERaw L ψ) ∧
        dAdjDegRaw L 1 ψ (finCons e₁ (fun _ => e₃)) = L.mod.neg e₅.val ∧
        L.mod.neg e₅.val ≠ L.mod.zero ∧
        (∀ h : (Fin 1 → HomInput L) → L.mod.Carrier,
          IsAdjCochain L 1 1 h → InFilt L 4 h →
          dCERaw L h (finCons e₁ (fun _ => e₃)) ≠ dCERaw L ψ (finCons e₁ (fun _ => e₃)))) ∧
      (∃ (η : (Fin 0 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 2 0 η ∧ InFilt L 0 η ∧ InFilt L 3 (dCERaw L η) ∧
        dAdjDegRaw L 3 η (fun _ => e₃) = L.mod.add e₅.val e₅.val ∧
        L.mod.add e₅.val e₅.val ≠ L.mod.zero) := by
  refine ⟨intRing, ns5Alg, ns5_e1, ns5_e2, ns5_e3, ns5_e4, ns5_e5,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h4 := congrFun h fin5_4; exact absurd h4 (by decide)
  · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  · let ψ : (Fin 1 → HomInput ns5Alg) → ns5Mod.Carrier := fun xs i =>
      if i.val = 3 then (xs 0).val fin5_2 else 0
    have hψ_adj : IsAdjCochain ns5Alg 1 1 ψ := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro xs i x y _ _
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        funext j; by_cases hj : j.val = 3
        · change (if j.val = 3 then (finUpdate xs 0 (homAdd ns5Alg x y _ _) 0).val fin5_2 else 0) =
            (if j.val = 3 then (finUpdate xs 0 x 0).val fin5_2 else 0) +
            (if j.val = 3 then (finUpdate xs 0 y 0).val fin5_2 else 0)
          rw [if_pos hj, if_pos hj, if_pos hj]; rfl
        · change (if j.val = 3 then _ else 0) = (if j.val = 3 then _ else 0) + (if j.val = 3 then _ else 0)
          rw [if_neg hj, if_neg hj, if_neg hj]; rfl
      · intro xs i (c : Int) x
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        funext j; by_cases hj : j.val = 3
        · change (if j.val = 3 then (finUpdate xs 0 (homSmul ns5Alg c x) 0).val fin5_2 else 0) =
            c * (if j.val = 3 then (finUpdate xs 0 x 0).val fin5_2 else 0)
          rw [if_pos hj, if_pos hj]; rfl
        · change (if j.val = 3 then _ else 0) = c * (if j.val = 3 then _ else 0)
          rw [if_neg hj, if_neg hj]; exact (Int.mul_zero c).symm
      · intro xs i hi; omega
      · intro xs j hne
        by_cases hj : j.val = 3
        · have hx2 : (xs 0).val fin5_2 ≠ 0 := by
            intro h0; apply hne
            change (if j.val = 3 then (xs 0).val fin5_2 else 0) = 0
            rw [if_pos hj, h0]
          have hd3 : (xs 0).deg = 3 := ((xs 0).is_hom fin5_2 hx2).1.symm
          have ht : totalDeg xs = 3 := by
            change (xs 0).deg + 0 = 3; omega
          rw [ht, hj]; rfl
        · exact absurd (if_neg hj) hne
    have hψ_f3 : InFilt ns5Alg 3 ψ := by
      intro xs hlt
      have hd : (xs 0).deg < 3 := by
        change (xs 0).deg + 0 < 3 at hlt; omega
      have hx2 : (xs 0).val fin5_2 = 0 := by
        by_cases h0 : (xs 0).val fin5_2 = 0
        · exact h0
        · exfalso; have h1 := ((xs 0).is_hom fin5_2 h0).1; change 3 = (xs 0).deg at h1; omega
      funext j; by_cases hj : j.val = 3
      · change (if j.val = 3 then (xs 0).val fin5_2 else 0) = 0; rw [if_pos hj, hx2]
      · change (if j.val = 3 then (xs 0).val fin5_2 else 0) = 0; rw [if_neg hj]
    have hψ_f4 : InFilt ns5Alg 4 (dCERaw ns5Alg ψ) := by
      intro xs hlt
      unfold dCERaw
      have hadj0 : dAdjRaw ns5Alg ψ xs = ns5Alg.mod.zero := inFilt_dAdjRaw ns5Alg 3 ψ hψ_f3 xs hlt
      rw [hadj0, mod_add_zero]
      have htriv0 : dTrivRaw ns5Alg ns5Mod ψ xs = ns5Mod.zero := by
        funext j
        have h0 : ψ (finCons (homBracket ns5Alg (xs 0) (finRemove 0 xs 0)) (finRemove 0 (finRemove 0 xs))) = ns5Mod.zero := by
          funext k; by_cases hk : k.val = 3
          · change (if k.val = 3 then ns5Bracket (xs 0).val (finRemove 0 xs 0).val fin5_2 else 0) = 0; rw [if_pos hk]; rfl
          · change (if k.val = 3 then ns5Bracket (xs 0).val (finRemove 0 xs 0).val fin5_2 else 0) = 0; rw [if_neg hk]
        change -( ( (signSmul ns5Mod (pullPairSignBool xs 0 0)
            (ψ (finCons (homBracket ns5Alg (xs 0) (finRemove 0 xs 0)) (finRemove 0 (finRemove 0 xs)))) j) + 0 ) + (0 + 0) ) = 0
        rw [h0, signSmul_zero]; rfl
      exact htriv0
    refine ⟨ψ, hψ_adj, hψ_f3, hψ_f4, ?_, ?_, ?_⟩
    · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    · intro h; have h4 := congrFun h fin5_4; exact absurd h4 (by decide)
    · intro h hh_adj hh_f4 heq
      have hpair : dCERaw ns5Alg ψ (finCons ns5_e1 (fun _ => ns5_e3)) fin5_4 = -1 := rfl
      have h_adj0 : dAdjRaw ns5Alg h (finCons ns5_e1 (fun _ => ns5_e3)) = ns5Alg.mod.zero := by
        unfold dAdjRaw
        have h0 : h (finRemove 0 (finCons ns5_e1 (fun _ => ns5_e3))) = ns5Alg.mod.zero :=
          hh_f4 _ (by decide)
        have h1 : h (finRemove 1 (finCons ns5_e1 (fun _ => ns5_e3))) = ns5Alg.mod.zero :=
          hh_f4 _ (by decide)
        change ns5Alg.mod.add (signSmul ns5Alg.mod _ (ns5Alg.bracket _ (h (finRemove 0 _))))
          (ns5Alg.mod.add (signSmul ns5Alg.mod _ (ns5Alg.bracket _ (h (finRemove 1 _)))) ns5Alg.mod.zero) = ns5Alg.mod.zero
        rw [h0, h1, bracket_zero_right ns5Alg, bracket_zero_right ns5Alg,
            signSmul_zero, signSmul_zero, ns5Alg.mod.zero_add, ns5Alg.mod.zero_add]
      have h_triv : dTrivRaw ns5Alg ns5Alg.mod h (finCons ns5_e1 (fun _ => ns5_e3)) =
          ns5Alg.mod.neg (ns5Alg.mod.smul (2 : Int) (h (fun _ => ns5_e4))) := by
        have hbr : finCons (homBracket ns5Alg ns5_e1 ns5_e3) (finRemove 0 (finRemove 0 (finCons ns5_e1 (fun _ => ns5_e3)))) =
            finUpdate (fun _ : Fin 1 => ns5_e4) 0 (homSmul ns5Alg (2 : Int) ns5_e4) := by
          funext k; have hk : k = 0 := Fin.ext (by omega); subst hk
          have hveq : (homBracket ns5Alg ns5_e1 ns5_e3).val = (homSmul ns5Alg (2 : Int) ns5_e4).val := by
            funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
          cases hb : homBracket ns5Alg ns5_e1 ns5_e3 with
          | mk d1 dp1 p1 v1 ih1 =>
            cases hs : homSmul ns5Alg (2 : Int) ns5_e4 with
            | mk d2 dp2 p2 v2 ih2 =>
              have hd : d1 = d2 := by
                have h1 : d1 = 4 := by have := congrArg HomInput.deg hb; exact this.symm
                have h2 : d2 = 4 := by have := congrArg HomInput.deg hs; exact this.symm
                exact h1.trans h2.symm
              have hp : p1 = p2 := by
                have h1 : p1 = false := by have := congrArg HomInput.par hb; exact this.symm
                have h2 : p2 = false := by have := congrArg HomInput.par hs; exact this.symm
                exact h1.trans h2.symm
              have hv : v1 = v2 := by
                have h1 : (homBracket ns5Alg ns5_e1 ns5_e3).val = v1 := by rw [hb]
                have h2 : (homSmul ns5Alg (2 : Int) ns5_e4).val = v2 := by rw [hs]
                exact h1.symm.trans (hveq.trans h2)
              subst hd; subst hp; subst hv; rfl
        have hsc := hh_adj.1.2.1 (fun _ : Fin 1 => ns5_e4) 0 (2 : Int) ns5_e4
        have hupd : finUpdate (fun _ : Fin 1 => ns5_e4) 0 ns5_e4 = (fun _ : Fin 1 => ns5_e4) := by
          funext k; have hk : k = 0 := Fin.ext (by omega); subst hk; rfl
        rw [hupd] at hsc
        change ns5Alg.mod.neg (ns5Alg.mod.add
            (ns5Alg.mod.add (signSmul ns5Alg.mod (pullPairSignBool (finCons ns5_e1 (fun _ => ns5_e3)) (0 : Fin 2) (0 : Fin 1))
              (h (finCons (homBracket ns5Alg ns5_e1 ns5_e3) (finRemove 0 (finRemove 0 (finCons ns5_e1 (fun _ => ns5_e3)))))))
              ns5Alg.mod.zero)
            (ns5Alg.mod.add (ns5Alg.mod.add ns5Alg.mod.zero ns5Alg.mod.zero) ns5Alg.mod.zero)) = _
        have hp0 : pullPairSignBool (finCons ns5_e1 (fun _ => ns5_e3)) (0 : Fin 2) (0 : Fin 1) = false := rfl
        rw [hp0, hbr, hsc]
        change ns5Alg.mod.neg (ns5Alg.mod.add (ns5Alg.mod.add (ns5Alg.mod.smul (2 : Int) (h (fun _ => ns5_e4))) ns5Alg.mod.zero)
            (ns5Alg.mod.add (ns5Alg.mod.add ns5Alg.mod.zero ns5Alg.mod.zero) ns5Alg.mod.zero)) = _
        rw [mod_add_zero, ns5Alg.mod.zero_add, ns5Alg.mod.zero_add, mod_add_zero]
      have h_lhs : dCERaw ns5Alg h (finCons ns5_e1 (fun _ => ns5_e3)) fin5_4 =
          -(2 * h (fun _ => ns5_e4) fin5_4) := by
        unfold dCERaw
        rw [h_adj0, mod_add_zero, h_triv]
        rfl
      have h4 := congrFun heq fin5_4
      rw [h_lhs, hpair] at h4
      omega
  · let η : (Fin 0 → HomInput ns5Alg) → ns5Mod.Carrier := fun _ => ns5_e2.val
    have hη_adj : IsAdjCochain ns5Alg 2 0 η := by
      refine ⟨⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun _ _ hi => by omega⟩, ?_⟩
      intro xs j hne
      have hj : j = fin5_1 := by
        by_cases h1 : j = fin5_1
        · exact h1
        · exact absurd (if_neg h1) hne
      subst hj; rfl
    have hη_f3 : InFilt ns5Alg 3 (dCERaw ns5Alg η) := by
      intro xs hlt
      have hd : (xs 0).deg < 3 := by
        change (xs 0).deg + 0 < 3 at hlt; omega
      have hx2 : (xs 0).val fin5_2 = 0 := by
        by_cases h0 : (xs 0).val fin5_2 = 0
        · exact h0
        · exfalso; have h1 := ((xs 0).is_hom fin5_2 h0).1; change 3 = (xs 0).deg at h1; omega
      unfold dCERaw dAdjRaw
      have hp0 : pullSignBool xs 0 = false := by
        unfold pullSignBool prefixPar boolFinXor; cases (xs 0).par <;> rfl
      change ns5Alg.mod.add ns5Alg.mod.zero (ns5Alg.mod.add (signSmul ns5Alg.mod (pullSignBool xs 0) (ns5Bracket (xs 0).val ns5_e2.val)) ns5Alg.mod.zero) = ns5Alg.mod.zero
      rw [hp0, ns5Alg.mod.zero_add, mod_add_zero]
      funext j; match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => change 2 * ((xs 0).val fin5_0 * 0) = 0; simp only [Int.mul_zero]
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => change 2 * ((xs 0).val fin5_0 * 0) + 2 * ((xs 0).val fin5_2 * 0) = 0; simp only [Int.mul_zero]; rfl
      | ⟨4, _⟩ =>
        change (-2) * ((xs 0).val fin5_1 * 0) + 2 * ((xs 0).val fin5_2 * 1) +
            (xs 0).val fin5_3 * 0 - (xs 0).val fin5_0 * 0 = 0
        rw [hx2]; simp only [Int.mul_zero]; rfl
    refine ⟨η, hη_adj, fun _ hlt => by omega, hη_f3, ?_, ?_⟩
    · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    · intro h; have h4 := congrFun h fin5_4; exact absurd h4 (by decide)

end OMA.S_mo_315164.Proof

open OMA.S_mo_315164
open OMA.S_mo_315164.Proof

theorem OMA.solution : type_of% @OMA.S_mo_315164.main := by
  refine ⟨?_, ?_, part3_witness⟩
  · intro R L m p n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f hf
      exact ⟨dTrivRaw_isScalarCochain L p n f hf,
             dTrivRaw_dTrivRaw_eq_zero L (rModSelf R) f hf.1⟩
    · intro f hf
      exact ⟨dTrivRaw_isAdjCochain L m n f hf,
             dAdjRaw_isAdjCochain L m n f hf,
             dCERaw_isAdjCochain L m n f hf,
             dTrivRaw_dTrivRaw_eq_zero L L.mod f hf.1,
             dCERaw_dCERaw_eq_zero L m f hf⟩
    · intro f hf
      exact ⟨inFilt_dTrivRaw L p f hf,
             inFilt_dAdjRaw L p f hf,
             inFilt_dCERaw L p f hf⟩
    · intro r fc
      exact e1_iso_constructive L m p n r fc
  · intro R L m p n f hf hp
    exact ⟨part2_hom_decomp L p n f hp,
           part2_inFilt_iff L p n f hp,
           part2_dr_and_cocycle L m p n f hf hp⟩
