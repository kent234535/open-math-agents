import OMAStatements.S_mo_464585

/-!
# Proof for `mo-464585`: Relative de Rham Complex, Koszul Duality, and Lie Algebra Cohomology

Constructive (`[propext, Quot.sound]`, zero `Classical.choice`) proof of `OMA.S_mo_464585.main`
using only `Mathlib.Init` (imported via `OMAStatements.S_mo_464585`).
-/

open OMA.S_mo_464585

/-! ## Section 0: Constructive Quotient, Ring, Algebra, Lie Algebra, and Tuple Helpers -/

private theorem quot_eq_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  have hP : Quot.lift (fun x => r a x)
      (fun x y hxy => propext ⟨fun hax => htrans a x y hax hxy, fun hay => htrans a y x hay (hsym x y hxy)⟩)
      (Quot.mk r a) := hrefl a
  rw [h] at hP
  exact hP

private theorem alg_add_zero {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem alg_add_right_neg {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem alg_neg_zero {R : CommRingData} (A : CommAlgData R) :
    A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [alg_add_zero] at h
  exact h

private theorem alg_neg_neg {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.add (A.neg (A.neg a)) A.zero := by
    rw [A.add_left_neg]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, alg_add_zero] at h1
  exact h1.symm

private theorem alg_neg_add {R : CommRingData} (A : CommAlgData R) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hsum : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
        A.add_assoc a (A.neg b) b, A.add_left_neg, alg_add_zero, A.add_left_neg]
  have h := congrArg (fun z => A.add z (A.neg (A.add a b))) hsum
  rw [A.add_assoc, alg_add_right_neg, alg_add_zero, A.zero_add] at h
  exact h.symm

private theorem alg_add_left_cancel {R : CommRingData} (A : CommAlgData R) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (fun z => A.add (A.neg a) z) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem alg_smul_zero {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) :
    A.smul r A.zero = A.zero := by
  have h : A.add (A.smul r A.zero) (A.smul r A.zero) = A.add (A.smul r A.zero) A.zero := by
    rw [← A.smul_add, A.zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

private theorem alg_smul_neg {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) (a : A.Carrier) :
    A.smul r (A.neg a) = A.neg (A.smul r a) := by
  have h : A.add (A.smul r a) (A.smul r (A.neg a)) = A.add (A.smul r a) (A.neg (A.smul r a)) := by
    rw [← A.smul_add, alg_add_right_neg, alg_smul_zero, alg_add_right_neg]
  exact alg_add_left_cancel A h

private theorem alg_zero_smul {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.smul R.zero a = A.zero := by
  have h : A.add (A.smul R.zero a) (A.smul R.zero a) = A.add (A.smul R.zero a) A.zero := by
    rw [← A.add_smul, R.zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

private theorem alg_neg_smul {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) (a : A.Carrier) :
    A.smul (R.neg r) a = A.neg (A.smul r a) := by
  have h : A.add (A.smul r a) (A.smul (R.neg r) a) = A.add (A.smul r a) (A.neg (A.smul r a)) := by
    rw [← A.add_smul, R.add_comm, R.add_left_neg, alg_zero_smul, alg_add_right_neg]
  exact alg_add_left_cancel A h

private theorem alg_right_distrib {R : CommRingData} (A : CommAlgData R) (a b c : A.Carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

private theorem alg_mul_zero {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.add (A.mul a A.zero) A.zero := by
    rw [← A.left_distrib, A.zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

private theorem alg_mul_neg {R : CommRingData} (A : CommAlgData R) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  have h : A.add (A.mul a b) (A.mul a (A.neg b)) = A.add (A.mul a b) (A.neg (A.mul a b)) := by
    rw [← A.left_distrib, alg_add_right_neg, alg_mul_zero, alg_add_right_neg]
  exact alg_add_left_cancel A h

private theorem alg_neg_mul {R : CommRingData} (A : CommAlgData R) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, alg_mul_neg, A.mul_comm]

private theorem alg_mul_smul_right {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) (a b : A.Carrier) :
    A.mul a (A.smul r b) = A.smul r (A.mul a b) := by
  rw [A.mul_comm, ← A.smul_mul_assoc, A.mul_comm]

private theorem alg_add_four {R : CommRingData} (A : CommAlgData R) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem lie_add_zero {R : CommRingData} (g : LieAlgData R) (x : g.Carrier) :
    g.add x g.zero = x := by
  rw [g.add_comm, g.zero_add]

private theorem lie_add_left_cancel {R : CommRingData} (g : LieAlgData R) {x y z : g.Carrier}
    (h : g.add x y = g.add x z) : y = z := by
  have h1 := congrArg (fun w => g.add (g.neg x) w) h
  rw [← g.add_assoc, ← g.add_assoc, g.add_left_neg, g.zero_add, g.zero_add] at h1
  exact h1

private theorem lie_bracket_zero_right {R : CommRingData} (g : LieAlgData R) (x : g.Carrier) :
    g.bracket x g.zero = g.zero := by
  have h : g.add (g.bracket x g.zero) (g.bracket x g.zero) = g.add (g.bracket x g.zero) g.zero := by
    rw [← g.bracket_add_right, g.zero_add, lie_add_zero]
  exact lie_add_left_cancel g h

private theorem lie_bracket_skew {R : CommRingData} (g : LieAlgData R) (x y : g.Carrier) :
    g.bracket x y = g.neg (g.bracket y x) := by
  have h := g.bracket_self (g.add x y)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right,
      g.bracket_self, g.bracket_self, g.zero_add, lie_add_zero] at h
  have h1 := congrArg (fun w => g.add w (g.neg (g.bracket y x))) h
  rw [g.add_assoc, g.add_comm (g.bracket y x), g.add_left_neg, lie_add_zero, g.zero_add] at h1
  exact h1

private theorem act_zero_alg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (x : g.Carrier) : act.act x A.zero = A.zero := by
  have h : A.add (act.act x A.zero) (act.act x A.zero) = A.add (act.act x A.zero) A.zero := by
    rw [← act.act_add_alg, A.zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

private theorem act_neg_alg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (x : g.Carrier) (a : A.Carrier) :
    act.act x (A.neg a) = A.neg (act.act x a) := by
  have h : A.add (act.act x a) (act.act x (A.neg a)) = A.add (act.act x a) (A.neg (act.act x a)) := by
    rw [← act.act_add_alg, alg_add_right_neg, act_zero_alg, alg_add_right_neg]
  exact alg_add_left_cancel A h

private theorem finSumAlg_congr {R : CommRingData} (A : CommAlgData R) :
    ∀ {p : Nat} (f1 f2 : Fin p → A.Carrier), (∀ i, f1 i = f2 i) → finSumAlg A f1 = finSumAlg A f2
  | 0, _, _, _ => rfl
  | p + 1, f1, f2, h => by
    dsimp only [finSumAlg]
    rw [h ⟨0, Nat.zero_lt_succ p⟩,
        finSumAlg_congr A _ _ (fun k => h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)]

private theorem finSumAlg_zero {R : CommRingData} (A : CommAlgData R) :
    ∀ {p : Nat}, finSumAlg A (fun _ : Fin p => A.zero) = A.zero
  | 0 => rfl
  | _ + 1 => by
    dsimp [finSumAlg]
    rw [finSumAlg_zero A, A.zero_add]

private theorem finSumAlg_add {R : CommRingData} (A : CommAlgData R) :
    ∀ {p : Nat} (f1 f2 : Fin p → A.Carrier),
      finSumAlg A (fun i => A.add (f1 i) (f2 i)) = A.add (finSumAlg A f1) (finSumAlg A f2)
  | 0, _, _ => (A.zero_add A.zero).symm
  | _ + 1, f1, f2 => by
    dsimp [finSumAlg]
    rw [finSumAlg_add A, alg_add_four]

private theorem finSumAlg_neg {R : CommRingData} (A : CommAlgData R) :
    ∀ {p : Nat} (f : Fin p → A.Carrier),
      finSumAlg A (fun i => A.neg (f i)) = A.neg (finSumAlg A f)
  | 0, _ => (alg_neg_zero A).symm
  | _ + 1, f => by
    dsimp [finSumAlg]
    rw [finSumAlg_neg A, alg_neg_add]

private theorem finSumAlg_smul {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) :
    ∀ {p : Nat} (f : Fin p → A.Carrier),
      finSumAlg A (fun i => A.smul r (f i)) = A.smul r (finSumAlg A f)
  | 0, _ => (alg_smul_zero A r).symm
  | _ + 1, f => by
    dsimp [finSumAlg]
    rw [finSumAlg_smul A r, A.smul_add]

private theorem finSumAlg_single {R : CommRingData} (A : CommAlgData R) :
    ∀ {p : Nat} (i : Fin p) (f : Fin p → A.Carrier),
      (∀ k : Fin p, k ≠ i → f k = A.zero) → finSumAlg A f = f i
  | 0, i, _, _ => Fin.elim0 i
  | p + 1, i, f, h => by
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        dsimp [finSumAlg]
        have htl : finSumAlg A (fun k : Fin p => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = A.zero := by
          rw [finSumAlg_congr A _ (fun _ => A.zero) (fun k => h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)), finSumAlg_zero]
        rw [htl, alg_add_zero]
      | succ m =>
        dsimp only [finSumAlg]
        have h0 : f ⟨0, Nat.zero_lt_succ p⟩ = A.zero := h ⟨0, Nat.zero_lt_succ p⟩ (by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)
        rw [h0, A.zero_add]
        exact finSumAlg_single A ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
          (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          (fun k hk => h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (by
            intro heq; apply hk
            cases k with | mk kv hkv =>
            have : kv = m := Nat.succ.inj (congrArg Fin.val heq)
            subst this; rfl))

private theorem finSumAlg_pair_cancel {R : CommRingData} (A : CommAlgData R) :
    ∀ {p : Nat} (i j : Fin p), i ≠ j → ∀ (f : Fin p → A.Carrier),
      A.add (f i) (f j) = A.zero →
      (∀ k : Fin p, k ≠ i → k ≠ j → f k = A.zero) →
      finSumAlg A f = A.zero := by
  intro p i j hij f hpair hrest
  let f1 : Fin p → A.Carrier := fun k => if k = i then f i else A.zero
  let f2 : Fin p → A.Carrier := fun k => if k = j then f j else A.zero
  have hfeq : ∀ k : Fin p, f k = A.add (f1 k) (f2 k) := by
    intro k
    by_cases hki : k = i
    · subst hki
      dsimp only [f1, f2]
      rw [if_pos rfl, if_neg hij, alg_add_zero]
    · by_cases hkj : k = j
      · subst hkj
        dsimp only [f1, f2]
        rw [if_neg hki, if_pos rfl, A.zero_add]
      · dsimp only [f1, f2]
        rw [if_neg hki, if_neg hkj, A.zero_add]
        exact hrest k hki hkj
  rw [finSumAlg_congr A f _ hfeq, finSumAlg_add A f1 f2]
  have hs1 : finSumAlg A f1 = f i := by
    have h1 := finSumAlg_single A i f1 (fun k hk => by dsimp only [f1]; rw [if_neg hk])
    dsimp only [f1] at h1; rw [if_pos rfl] at h1; exact h1
  have hs2 : finSumAlg A f2 = f j := by
    have h2 := finSumAlg_single A j f2 (fun k hk => by dsimp only [f2]; rw [if_neg hk])
    dsimp only [f2] at h2; rw [if_pos rfl] at h2; exact h2
  rw [hs1, hs2, hpair]

private theorem updateFin_self {α : Type} {p : Nat} (v : Fin p → α) (i : Fin p) :
    updateFin v i (v i) = v := by
  funext k; dsimp only [updateFin]
  by_cases hk : k = i
  · subst hk; rw [if_pos rfl]
  · rw [if_neg hk]

private theorem updateFin_same {α : Type} {p : Nat} (v : Fin p → α) (i : Fin p) (x y : α) :
    updateFin (updateFin v i x) i y = updateFin v i y := by
  funext k; dsimp only [updateFin]
  by_cases hk : k = i
  · subst hk; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg hk, if_neg hk, if_neg hk]

private theorem updateFin_comm {α : Type} {p : Nat} (v : Fin p → α) {i j : Fin p} (hij : i ≠ j) (x y : α) :
    updateFin (updateFin v i x) j y = updateFin (updateFin v j y) i x := by
  funext k; dsimp only [updateFin]
  by_cases hkj : k = j
  · subst hkj; rw [if_pos rfl, if_neg (fun h => hij h.symm), if_pos rfl]
  · by_cases hki : k = i
    · subst hki; rw [if_neg hkj, if_pos rfl, if_pos rfl]
    · rw [if_neg hkj, if_neg hki, if_neg hki, if_neg hkj]

private theorem consFin_tailFin {α : Type} {p : Nat} (v : Fin (p + 1) → α) :
    consFin (v ⟨0, Nat.zero_lt_succ p⟩) (tailFin v) = v := by
  funext k
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m => rfl

private theorem updateFin_cons_zero {α : Type} {p : Nat} (x y : α) (v : Fin p → α) :
    updateFin (consFin x v) ⟨0, Nat.zero_lt_succ p⟩ y = consFin y v := by
  funext k
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m =>
      dsimp only [updateFin, consFin]
      rw [if_neg (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)]

private theorem updateFin_cons_succ {α : Type} {p : Nat} (x : α) (v : Fin p → α) (i : Fin p) (y : α) :
    updateFin (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ y = consFin x (updateFin v i y) := by
  funext k
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero =>
      dsimp only [updateFin, consFin]
      rw [if_neg (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)]
    | succ m =>
      dsimp only [updateFin, consFin]
      by_cases hm : (⟨m, Nat.lt_of_succ_lt_succ hkv⟩ : Fin p) = i
      · subst hm; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨m + 1, hkv⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
          intro heq; apply hm
          cases i with | mk iv hiv =>
          have : m = iv := Nat.succ.inj (congrArg Fin.val heq)
          subst this; rfl
        rw [if_neg hne, if_neg hm]

private theorem altForm_ext {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    {ω1 ω2 : AltForm R g A p} (h : ∀ v, ω1.toFun v = ω2.toFun v) : ω1 = ω2 := by
  cases ω1; cases ω2; congr; funext v; exact h v

private theorem altForm_zero_at {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) :
    ω.toFun (updateFin v i g.zero) = A.zero := by
  have h := ω.map_add v i g.zero g.zero
  rw [g.zero_add] at h
  have h1 : A.add (ω.toFun (updateFin v i g.zero)) (ω.toFun (updateFin v i g.zero)) =
      A.add (ω.toFun (updateFin v i g.zero)) A.zero := by
    rw [← h, alg_add_zero]
  exact alg_add_left_cancel A h1

private theorem altForm_neg_at {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) (x : g.Carrier) :
    ω.toFun (updateFin v i (g.neg x)) = A.neg (ω.toFun (updateFin v i x)) := by
  have h := ω.map_add v i (g.neg x) x
  rw [g.add_left_neg, altForm_zero_at] at h
  have h1 : A.add (ω.toFun (updateFin v i x)) (ω.toFun (updateFin v i (g.neg x))) =
      A.add (ω.toFun (updateFin v i x)) (A.neg (ω.toFun (updateFin v i x))) := by
    rw [A.add_comm, ← h, alg_add_right_neg]
  exact alg_add_left_cancel A h1

private theorem altForm_swap_add_eq_zero {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) (v : Fin p → g.Carrier) {i j : Fin p} (hij : i ≠ j) (x y : g.Carrier) :
    A.add (ω.toFun (updateFin (updateFin v i x) j y))
          (ω.toFun (updateFin (updateFin v i y) j x)) = A.zero := by
  have h0 : ω.toFun (updateFin (updateFin v i (g.add x y)) j (g.add x y)) = A.zero := by
    apply ω.map_alt _ i j hij
    dsimp only [updateFin]
    rw [if_neg hij, if_pos rfl, if_pos rfl]
  rw [ω.map_add, updateFin_comm v hij (g.add x y) x, ω.map_add,
      updateFin_comm v hij (g.add x y) y, ω.map_add] at h0
  have hxx : ω.toFun (updateFin (updateFin v j x) i x) = A.zero := by
    apply ω.map_alt _ i j hij
    dsimp only [updateFin]
    rw [if_pos rfl, if_neg (fun h => hij h.symm), if_pos rfl]
  have hyy : ω.toFun (updateFin (updateFin v j y) i y) = A.zero := by
    apply ω.map_alt _ i j hij
    dsimp only [updateFin]
    rw [if_pos rfl, if_neg (fun h => hij h.symm), if_pos rfl]
  rw [hxx, A.zero_add, hyy, alg_add_zero,
      updateFin_comm v hij.symm x y, updateFin_comm v hij.symm y x] at h0
  rw [A.add_comm] at h0
  exact h0

private theorem altForm_swap_neg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) (v : Fin p → g.Carrier) {i j : Fin p} (hij : i ≠ j) (x y : g.Carrier) :
    ω.toFun (updateFin (updateFin v i x) j y) =
      A.neg (ω.toFun (updateFin (updateFin v i y) j x)) := by
  have h := altForm_swap_add_eq_zero ω v hij x y
  have h1 : A.add (ω.toFun (updateFin (updateFin v i y) j x)) (ω.toFun (updateFin (updateFin v i x) j y)) =
      A.add (ω.toFun (updateFin (updateFin v i y) j x)) (A.neg (ω.toFun (updateFin (updateFin v i y) j x))) := by
    rw [A.add_comm, h, alg_add_right_neg]
  exact alg_add_left_cancel A h1

/-! ## Section 1: Chevalley-Eilenberg Complex and Cartan Calculus (Part 1) -/

private def altZero {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (p : Nat) :
    AltForm R g A p where
  toFun := fun _ => A.zero
  map_add := fun _ _ _ _ => (A.zero_add A.zero).symm
  map_smul := fun _ _ r _ => (alg_smul_zero A r).symm
  map_alt := fun _ _ _ _ _ => rfl

private def altAdd {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω1 ω2 : AltForm R g A p) : AltForm R g A p where
  toFun := fun v => A.add (ω1.toFun v) (ω2.toFun v)
  map_add := fun v i x y => by rw [ω1.map_add, ω2.map_add, alg_add_four]
  map_smul := fun v i r x => by rw [ω1.map_smul, ω2.map_smul, A.smul_add]
  map_alt := fun v i j hij hv => by rw [ω1.map_alt v i j hij hv, ω2.map_alt v i j hij hv, A.zero_add]

private def altNeg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) : AltForm R g A p where
  toFun := fun v => A.neg (ω.toFun v)
  map_add := fun v i x y => by rw [ω.map_add, alg_neg_add]
  map_smul := fun v i r x => by rw [ω.map_smul, alg_smul_neg]
  map_alt := fun v i j hij hv => by rw [ω.map_alt v i j hij hv, alg_neg_zero]

private def ceLieDeriv {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) :
    AltForm R g A p where
  toFun := ceLieDerivFun act x ω
  map_add := fun v i y z => by
    dsimp only [ceLieDerivFun]
    rw [ω.map_add, act.act_add_alg]
    have hsum : finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i (g.add y z)) k (g.bracket x (updateFin v i (g.add y z) k)))) =
        A.add (finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i y) k (g.bracket x (updateFin v i y k)))))
              (finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i z) k (g.bracket x (updateFin v i z k))))) := by
      rw [← finSumAlg_add]
      apply finSumAlg_congr
      intro k
      by_cases hki : k = i
      · subst hki
        dsimp only [updateFin]
        rw [if_pos rfl, if_pos rfl, if_pos rfl]
        rw [updateFin_same, updateFin_same, updateFin_same, g.bracket_add_right, ω.map_add]
      · have h1 : updateFin v i (g.add y z) k = v k := by dsimp only [updateFin]; rw [if_neg hki]
        have h2 : updateFin v i y k = v k := by dsimp only [updateFin]; rw [if_neg hki]
        have h3 : updateFin v i z k = v k := by dsimp only [updateFin]; rw [if_neg hki]
        rw [h1, h2, h3, updateFin_comm v (fun h => hki h.symm),
            updateFin_comm v (fun h => hki h.symm),
            updateFin_comm v (fun h => hki h.symm), ω.map_add]
    rw [hsum, alg_neg_add, alg_add_four]
  map_smul := fun v i r y => by
    dsimp only [ceLieDerivFun]
    rw [ω.map_smul, act.act_smul_alg]
    have hsum : finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i (g.smul r y)) k (g.bracket x (updateFin v i (g.smul r y) k)))) =
        A.smul r (finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i y) k (g.bracket x (updateFin v i y k))))) := by
      rw [← finSumAlg_smul]
      apply finSumAlg_congr
      intro k
      by_cases hki : k = i
      · subst hki
        dsimp only [updateFin]
        rw [if_pos rfl, if_pos rfl]
        rw [updateFin_same, updateFin_same, g.bracket_smul_right, ω.map_smul]
      · have h1 : updateFin v i (g.smul r y) k = v k := by dsimp only [updateFin]; rw [if_neg hki]
        have h2 : updateFin v i y k = v k := by dsimp only [updateFin]; rw [if_neg hki]
        rw [h1, h2, updateFin_comm v (fun h => hki h.symm),
            updateFin_comm v (fun h => hki h.symm), ω.map_smul]
    rw [hsum, ← alg_smul_neg, ← A.smul_add]
  map_alt := fun v i j hij hv => by
    dsimp only [ceLieDerivFun]
    rw [ω.map_alt v i j hij hv, act_zero_alg, A.zero_add]
    have hsum : finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket x (v k)))) = A.zero := by
      apply finSumAlg_pair_cancel A i j hij
      · have h1 : updateFin v i (g.bracket x (v i)) = updateFin (updateFin v i (g.bracket x (v i))) j (v i) := by
          rw [hv, updateFin_comm v hij, updateFin_self]
        have h2 : updateFin v j (g.bracket x (v j)) = updateFin (updateFin v i (v i)) j (g.bracket x (v i)) := by
          rw [updateFin_self, hv]
        rw [h1, h2, A.add_comm]
        exact altForm_swap_add_eq_zero ω v hij (v i) (g.bracket x (v i))
      · intro k hki hkj
        apply ω.map_alt _ i j hij
        dsimp only [updateFin]
        rw [if_neg (fun h => hki h.symm), if_neg (fun h => hkj h.symm), hv]
    rw [hsum, alg_neg_zero]

private theorem ceIota_self {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (x : g.Carrier) (ω : AltForm R g A (p + 2)) :
    ceIota x (ceIota x ω) = altZero p := by
  apply altForm_ext
  intro v
  exact ω.map_alt (consFin x (consFin x v)) ⟨0, Nat.zero_lt_succ _⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega) rfl

private theorem ceIota_skew {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (x y : g.Carrier) (ω : AltForm R g A (p + 2)) :
    ceIota x (ceIota y ω) = altNeg (ceIota y (ceIota x ω)) := by
  apply altForm_ext
  intro v
  let w := consFin x (consFin y v)
  have h1 : consFin y (consFin x v) = updateFin (updateFin w ⟨0, Nat.zero_lt_succ _⟩ y) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ x := by
    funext k; cases k with | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ r =>
        dsimp only [updateFin, consFin, w]
        rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
            if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
  have h2 : consFin x (consFin y v) = updateFin (updateFin w ⟨0, Nat.zero_lt_succ _⟩ x) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ y := by
    funext k; cases k with | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ r =>
        dsimp only [updateFin, consFin, w]
        rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
            if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
  dsimp only [ceIota, altNeg]
  rw [h1, h2]
  exact altForm_swap_neg ω w (by intro h; have := congrArg Fin.val h; dsimp only at this; omega) y x

private theorem ceIota_add_vec {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (x y : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota (g.add x y) ω = altAdd (ceIota x ω) (ceIota y ω) := by
  apply altForm_ext; intro v
  dsimp only [ceIota, altAdd]
  rw [← updateFin_cons_zero x (g.add x y) v, ω.map_add, updateFin_cons_zero, updateFin_cons_zero]

private theorem ceIota_smul_vec {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (r : R.Carrier) (x : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ∀ v, (ceIota (g.smul r x) ω).toFun v = A.smul r ((ceIota x ω).toFun v) := by
  intro v
  dsimp only [ceIota]
  rw [← updateFin_cons_zero x (g.smul r x) v, ω.map_smul, updateFin_cons_zero]

private theorem ceIota_add_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (x : g.Carrier) (ω1 ω2 : AltForm R g A (p + 1)) :
    ceIota x (altAdd ω1 ω2) = altAdd (ceIota x ω1) (ceIota x ω2) := rfl

private theorem ceIota_neg_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (x : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota x (altNeg ω) = altNeg (ceIota x ω) := rfl

private theorem ceLieDeriv_add_vec {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x y : g.Carrier) (ω : AltForm R g A p) :
    ceLieDeriv act (g.add x y) ω = altAdd (ceLieDeriv act x ω) (ceLieDeriv act y ω) := by
  apply altForm_ext; intro v
  dsimp only [ceLieDeriv, ceLieDerivFun, altAdd]
  rw [act.act_add_vec]
  have hsum : finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket (g.add x y) (v k)))) =
      A.add (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket x (v k)))))
            (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket y (v k))))) := by
    rw [← finSumAlg_add]
    apply finSumAlg_congr; intro k
    rw [g.bracket_add_left, ω.map_add]
  rw [hsum, alg_neg_add, alg_add_four]

private theorem ceLieDeriv_smul_vec {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (r : R.Carrier) (x : g.Carrier) (ω : AltForm R g A p) :
    ∀ v, (ceLieDeriv act (g.smul r x) ω).toFun v = A.smul r ((ceLieDeriv act x ω).toFun v) := by
  intro v
  dsimp only [ceLieDeriv, ceLieDerivFun]
  rw [act.act_smul_vec]
  have hsum : finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket (g.smul r x) (v k)))) =
      A.smul r (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket x (v k))))) := by
    rw [← finSumAlg_smul]
    apply finSumAlg_congr; intro k
    rw [g.bracket_smul_left, ω.map_smul]
  rw [hsum, ← alg_smul_neg, ← A.smul_add]

private theorem ceLieDeriv_add_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x : g.Carrier) (ω1 ω2 : AltForm R g A p) :
    ceLieDeriv act x (altAdd ω1 ω2) = altAdd (ceLieDeriv act x ω1) (ceLieDeriv act x ω2) := by
  apply altForm_ext; intro v
  dsimp only [ceLieDeriv, ceLieDerivFun, altAdd]
  rw [act.act_add_alg, finSumAlg_add, alg_neg_add, alg_add_four]

private theorem ceLieDeriv_neg_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) :
    ceLieDeriv act x (altNeg ω) = altNeg (ceLieDeriv act x ω) := by
  apply altForm_ext; intro v
  dsimp only [ceLieDeriv, ceLieDerivFun, altNeg]
  rw [act_neg_alg, finSumAlg_neg, alg_neg_add]

private theorem ceLieDeriv_iota {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x y : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota y (ceLieDeriv act x ω) = altAdd (ceLieDeriv act x (ceIota y ω)) (altNeg (ceIota (g.bracket x y) ω)) := by
  apply altForm_ext; intro v
  dsimp only [ceIota, ceLieDeriv, ceLieDerivFun, altAdd, altNeg, finSumAlg]
  have hc0 : consFin y v ⟨0, Nat.zero_lt_succ p⟩ = y := rfl
  rw [hc0]
  have h0 : updateFin (consFin y v) ⟨0, Nat.zero_lt_succ p⟩ (g.bracket x y) = consFin (g.bracket x y) v :=
    updateFin_cons_zero y (g.bracket x y) v
  have htl : finSumAlg A (fun k : Fin p => ω.toFun (updateFin (consFin y v) ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        (g.bracket x (consFin y v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)))) =
      finSumAlg A (fun k : Fin p => ω.toFun (consFin y (updateFin v k (g.bracket x (v k))))) := by
    apply finSumAlg_congr; intro k
    rw [updateFin_cons_succ]; rfl
  rw [h0, htl, alg_neg_add, A.add_comm (A.neg (ω.toFun (consFin (g.bracket x y) v))), ← A.add_assoc]

private theorem ceLieDeriv_bracket {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (x y : g.Carrier) (ω : AltForm R g A p),
      altAdd (ceLieDeriv act x (ceLieDeriv act y ω)) (altNeg (ceLieDeriv act y (ceLieDeriv act x ω))) =
        ceLieDeriv act (g.bracket x y) ω
  | 0, x, y, ω => by
    apply altForm_ext; intro v
    dsimp only [altAdd, altNeg, ceLieDeriv, ceLieDerivFun, finSumAlg]
    rw [alg_neg_zero, alg_add_zero, alg_add_zero, alg_add_zero, alg_add_zero, act.act_bracket, alg_add_zero]
  | p + 1, x, y, ω => by
    apply altForm_ext; intro v
    rw [← consFin_tailFin v]
    let z := v ⟨0, Nat.zero_lt_succ p⟩
    let tl := tailFin v
    change (ceIota z (altAdd (ceLieDeriv act x (ceLieDeriv act y ω))
        (altNeg (ceLieDeriv act y (ceLieDeriv act x ω))))).toFun tl =
      (ceIota z (ceLieDeriv act (g.bracket x y) ω)).toFun tl
    have hL : ceIota z (altAdd (ceLieDeriv act x (ceLieDeriv act y ω))
        (altNeg (ceLieDeriv act y (ceLieDeriv act x ω)))) =
        ceIota z (ceLieDeriv act (g.bracket x y) ω) := by
      rw [ceIota_add_form, ceIota_neg_form, ceLieDeriv_iota, ceLieDeriv_iota,
          ceLieDeriv_iota, ceLieDeriv_iota, ceLieDeriv_iota,
          ceLieDeriv_add_form, ceLieDeriv_neg_form, ceLieDeriv_add_form, ceLieDeriv_neg_form,
          ceLieDeriv_iota, ceLieDeriv_iota]
      have hih := ceLieDeriv_bracket act x y (ceIota z ω)
      have hjac : g.bracket (g.bracket x y) z =
          g.add (g.bracket x (g.bracket y z)) (g.neg (g.bracket y (g.bracket x z))) := by
        have hj := g.jacobi x y z
        have hs1 : g.bracket z (g.bracket x y) = g.neg (g.bracket (g.bracket x y) z) := lie_bracket_skew g z _
        have hs2 : g.bracket y (g.bracket z x) = g.neg (g.bracket y (g.bracket x z)) := by
          rw [lie_bracket_skew g z x]
          have h1 : g.add (g.bracket y (g.bracket x z)) (g.bracket y (g.neg (g.bracket x z))) =
              g.add (g.bracket y (g.bracket x z)) (g.neg (g.bracket y (g.bracket x z))) := by
            rw [← g.bracket_add_right, g.add_comm (g.bracket x z), g.add_left_neg,
                lie_bracket_zero_right, g.add_comm (g.bracket y (g.bracket x z)), g.add_left_neg]
          exact lie_add_left_cancel g h1
        rw [hs1, hs2] at hj
        have h2 := congrArg (fun w => g.add w (g.bracket (g.bracket x y) z)) hj
        rw [g.add_assoc, g.add_left_neg, lie_add_zero, g.zero_add] at h2
        exact h2.symm
      rw [hjac, ceIota_add_vec]
      apply altForm_ext; intro u
      have hih_u := congrArg (fun f => f.toFun u) hih
      dsimp only [altAdd, altNeg] at hih_u ⊢
      have hneg_br : (ceIota (g.neg (g.bracket y (g.bracket x z))) ω).toFun u =
          A.neg ((ceIota (g.bracket y (g.bracket x z)) ω).toFun u) := by
        dsimp only [ceIota]
        rw [← updateFin_cons_zero (g.bracket y (g.bracket x z)) (g.neg (g.bracket y (g.bracket x z))) u,
            altForm_neg_at, updateFin_cons_zero]
      rw [hneg_br, alg_neg_add, alg_neg_add, alg_neg_add, alg_neg_add, alg_neg_add,
          alg_neg_add, alg_neg_neg, alg_neg_neg, alg_neg_neg, alg_neg_neg]
      rw [← hih_u]
      -- Abelian group identity:
      -- ((A1 + -B1) + -(C1 + -D1)) + -((A2 + -C2) + -(B2 + -D2)) = (A1 + -A2) + -(D1 + -D2)
      -- where B1 = ceLieDeriv x (ceIota [y,z] ω), B2 = ceLieDeriv x (ceIota [y,z] ω)
      -- and C1 = ceLieDeriv y (ceIota [x,z] ω), C2 = ceLieDeriv y (ceIota [x,z] ω)!
      have hterm : ∀ (p1 p2 q1 q2 r1 r2 : A.Carrier),
          A.add (A.add (A.add p1 (A.neg q1)) (A.add (A.neg r1) r2))
                (A.add (A.add (A.neg p2) r1) (A.add q1 (A.neg q2))) =
          A.add (A.add p1 (A.neg p2)) (A.add (A.neg q2) r2) := by
        intro p1 p2 q1 q2 r1 r2
        have hcancel : A.add (A.add (A.neg q1) r1) (A.add (A.neg r1) q1) = A.zero := by
          rw [alg_add_four A (A.neg q1) r1 (A.neg r1) q1,
              A.add_comm r1 q1, A.add_comm (A.neg q1) (A.neg r1),
              alg_add_four A (A.neg r1) (A.neg q1) q1 r1,
              A.add_comm (A.neg r1) q1]
          -- Clean direct cancel:
          have h1 : A.add (A.add q1 (A.neg r1)) (A.add (A.neg q1) r1) = A.zero := by
            rw [alg_add_four A q1 (A.neg r1) (A.neg q1) r1,
                alg_add_right_neg, A.add_left_neg, A.zero_add]
          exact h1
        rw [alg_add_four A (A.add p1 (A.neg q1)) (A.add (A.neg r1) r2) (A.add (A.neg p2) r1) (A.add q1 (A.neg q2)),
            alg_add_four A p1 (A.neg q1) (A.neg p2) r1,
            alg_add_four A (A.neg r1) r2 q1 (A.neg q2),
            A.add_assoc (A.add p1 (A.neg p2)),
            ← A.add_assoc (A.add (A.neg q1) r1),
            hcancel, A.zero_add, A.add_comm r2 (A.neg q2)]
      exact hterm _ _ _ _ _ _
    exact congrArg (fun f => f.toFun tl) hL

private theorem ceDiffFun_add_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (ω1 ω2 : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
      ceDiffFun act (altAdd ω1 ω2) v = A.add (ceDiffFun act ω1 v) (ceDiffFun act ω2 v)
  | 0, ω1, ω2, v => act.act_add_alg (v ⟨0, Nat.zero_lt_succ 0⟩) _ _
  | p + 1, ω1, ω2, v => by
    dsimp only [ceDiffFun]
    have hL := congrArg (fun f => f.toFun (tailFin v)) (ceLieDeriv_add_form act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1 ω2)
    change ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (altAdd ω1 ω2) (tailFin v) =
      A.add (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1 (tailFin v))
            (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2 (tailFin v)) at hL
    rw [hL, ceIota_add_form, ceDiffFun_add_form act (ceIota _ ω1) (ceIota _ ω2), alg_neg_add, alg_add_four]

private theorem ceDiffFun_neg_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
      ceDiffFun act (altNeg ω) v = A.neg (ceDiffFun act ω v)
  | 0, ω, v => act_neg_alg act (v ⟨0, Nat.zero_lt_succ 0⟩) _
  | p + 1, ω, v => by
    dsimp only [ceDiffFun]
    have hL := congrArg (fun f => f.toFun (tailFin v)) (ceLieDeriv_neg_form act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω)
    change ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (altNeg ω) (tailFin v) =
      A.neg (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω (tailFin v)) at hL
    rw [hL, ceIota_neg_form, ceDiffFun_neg_form act (ceIota _ ω), alg_neg_add]

private theorem ceDiffFun_smul_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (r : R.Carrier) (ω1 ω2 : AltForm R g A p),
      (∀ u, ω1.toFun u = A.smul r (ω2.toFun u)) →
      ∀ v : Fin (p + 1) → g.Carrier, ceDiffFun act ω1 v = A.smul r (ceDiffFun act ω2 v)
  | 0, r, ω1, ω2, h, v => by
    dsimp only [ceDiffFun]
    rw [h, act.act_smul_alg]
  | p + 1, r, ω1, ω2, h, v => by
    dsimp only [ceDiffFun]
    have hL : ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1 (tailFin v) =
        A.smul r (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2 (tailFin v)) := by
      dsimp only [ceLieDerivFun]
      rw [h, act.act_smul_alg]
      have hs : finSumAlg A (fun k => ω1.toFun (updateFin (tailFin v) k (g.bracket (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v k)))) =
          A.smul r (finSumAlg A (fun k => ω2.toFun (updateFin (tailFin v) k (g.bracket (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v k))))) := by
        rw [← finSumAlg_smul]
        exact finSumAlg_congr A _ _ (fun k => h _)
      rw [hs, ← alg_smul_neg, ← A.smul_add]
    have hD := ceDiffFun_smul_form act r (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1)
      (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2) (fun u => h (consFin _ u)) (tailFin v)
    rw [hL, hD, ← alg_smul_neg, ← A.smul_add]

private theorem ceDiffFun_map_add {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier) (i : Fin (p + 1)) (x y : g.Carrier),
      ceDiffFun act ω (updateFin v i (g.add x y)) =
        A.add (ceDiffFun act ω (updateFin v i x)) (ceDiffFun act ω (updateFin v i y))
  | 0, ω, v, i, x, y => by
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    dsimp only [ceDiffFun]
    have h0_xy : updateFin v ⟨0, Nat.zero_lt_succ 0⟩ (g.add x y) ⟨0, Nat.zero_lt_succ 0⟩ = g.add x y := by
      dsimp only [updateFin]; rw [if_pos rfl]
    have h0_x : updateFin v ⟨0, Nat.zero_lt_succ 0⟩ x ⟨0, Nat.zero_lt_succ 0⟩ = x := by
      dsimp only [updateFin]; rw [if_pos rfl]
    have h0_y : updateFin v ⟨0, Nat.zero_lt_succ 0⟩ y ⟨0, Nat.zero_lt_succ 0⟩ = y := by
      dsimp only [updateFin]; rw [if_pos rfl]
    have htl1 : tailFin (updateFin v ⟨0, Nat.zero_lt_succ 0⟩ (g.add x y)) = tailFin (updateFin v ⟨0, Nat.zero_lt_succ 0⟩ x) :=
      funext (fun k => Fin.elim0 k)
    have htl2 : tailFin (updateFin v ⟨0, Nat.zero_lt_succ 0⟩ (g.add x y)) = tailFin (updateFin v ⟨0, Nat.zero_lt_succ 0⟩ y) :=
      funext (fun k => Fin.elim0 k)
    rw [h0_xy, h0_x, h0_y, ← htl1, ← htl2]
    exact act.act_add_vec x y _
  | p + 1, ω, v, i, x, y => by
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        dsimp only [ceDiffFun]
        have h0_xy : updateFin v ⟨0, hiv⟩ (g.add x y) ⟨0, Nat.zero_lt_succ (p + 1)⟩ = g.add x y := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have h0_x : updateFin v ⟨0, hiv⟩ x ⟨0, Nat.zero_lt_succ (p + 1)⟩ = x := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have h0_y : updateFin v ⟨0, hiv⟩ y ⟨0, Nat.zero_lt_succ (p + 1)⟩ = y := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have htl_xy : tailFin (updateFin v ⟨0, hiv⟩ (g.add x y)) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_x : tailFin (updateFin v ⟨0, hiv⟩ x) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_y : tailFin (updateFin v ⟨0, hiv⟩ y) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        rw [h0_xy, h0_x, h0_y, htl_xy, htl_x, htl_y]
        have hL := congrArg (fun f => f.toFun (tailFin v)) (ceLieDeriv_add_vec act x y ω)
        dsimp only [ceLieDeriv, altAdd] at hL
        rw [hL, ceIota_add_vec, ceDiffFun_add_form, alg_neg_add, alg_add_four]
      | succ m =>
        let i' : Fin (p + 1) := ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
        dsimp only [ceDiffFun]
        have h0_xy : updateFin v ⟨m + 1, hiv⟩ (g.add x y) ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have h0_x : updateFin v ⟨m + 1, hiv⟩ x ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have h0_y : updateFin v ⟨m + 1, hiv⟩ y ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_xy : tailFin (updateFin v ⟨m + 1, hiv⟩ (g.add x y)) = updateFin (tailFin v) i' (g.add x y) := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) i' (g.add x y)]; rfl
        have htl_x : tailFin (updateFin v ⟨m + 1, hiv⟩ x) = updateFin (tailFin v) i' x := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) i' x]; rfl
        have htl_y : tailFin (updateFin v ⟨m + 1, hiv⟩ y) = updateFin (tailFin v) i' y := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) i' y]; rfl
        rw [h0_xy, h0_x, h0_y, htl_xy, htl_x, htl_y]
        have hL := (ceLieDeriv act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω).map_add (tailFin v) i' x y
        dsimp only [ceLieDeriv] at hL
        rw [hL, ceDiffFun_map_add act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω) (tailFin v) i' x y, alg_neg_add, alg_add_four]

private theorem ceDiffFun_map_smul {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier) (i : Fin (p + 1)) (r : R.Carrier) (x : g.Carrier),
      ceDiffFun act ω (updateFin v i (g.smul r x)) =
        A.smul r (ceDiffFun act ω (updateFin v i x))
  | 0, ω, v, i, r, x => by
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    dsimp only [ceDiffFun]
    have h0_rx : updateFin v ⟨0, Nat.zero_lt_succ 0⟩ (g.smul r x) ⟨0, Nat.zero_lt_succ 0⟩ = g.smul r x := by
      dsimp only [updateFin]; rw [if_pos rfl]
    have h0_x : updateFin v ⟨0, Nat.zero_lt_succ 0⟩ x ⟨0, Nat.zero_lt_succ 0⟩ = x := by
      dsimp only [updateFin]; rw [if_pos rfl]
    have htl : tailFin (updateFin v ⟨0, Nat.zero_lt_succ 0⟩ (g.smul r x)) = tailFin (updateFin v ⟨0, Nat.zero_lt_succ 0⟩ x) :=
      funext (fun k => Fin.elim0 k)
    rw [h0_rx, h0_x, ← htl]
    exact act.act_smul_vec r x _
  | p + 1, ω, v, i, r, x => by
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        dsimp only [ceDiffFun]
        have h0_rx : updateFin v ⟨0, hiv⟩ (g.smul r x) ⟨0, Nat.zero_lt_succ (p + 1)⟩ = g.smul r x := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have h0_x : updateFin v ⟨0, hiv⟩ x ⟨0, Nat.zero_lt_succ (p + 1)⟩ = x := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have htl_rx : tailFin (updateFin v ⟨0, hiv⟩ (g.smul r x)) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_x : tailFin (updateFin v ⟨0, hiv⟩ x) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        rw [h0_rx, h0_x, htl_rx, htl_x]
        have hL := ceLieDeriv_smul_vec act r x ω (tailFin v)
        have hD := ceDiffFun_smul_form act r (ceIota (g.smul r x) ω) (ceIota x ω) (ceIota_smul_vec r x ω) (tailFin v)
        dsimp only [ceLieDeriv] at hL
        rw [hL, hD, ← alg_smul_neg, ← A.smul_add]
      | succ m =>
        let i' : Fin (p + 1) := ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
        dsimp only [ceDiffFun]
        have h0_rx : updateFin v ⟨m + 1, hiv⟩ (g.smul r x) ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have h0_x : updateFin v ⟨m + 1, hiv⟩ x ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_rx : tailFin (updateFin v ⟨m + 1, hiv⟩ (g.smul r x)) = updateFin (tailFin v) i' (g.smul r x) := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) i' (g.smul r x)]; rfl
        have htl_x : tailFin (updateFin v ⟨m + 1, hiv⟩ x) = updateFin (tailFin v) i' x := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) i' x]; rfl
        rw [h0_rx, h0_x, htl_rx, htl_x]
        have hL := (ceLieDeriv act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω).map_smul (tailFin v) i' r x
        dsimp only [ceLieDeriv] at hL
        rw [hL, ceDiffFun_map_smul act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω) (tailFin v) i' r x, ← alg_smul_neg, ← A.smul_add]

private theorem ceDiffFun_map_alt {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier) (i j : Fin (p + 1)),
      i ≠ j → v i = v j → ceDiffFun act ω v = A.zero
  | 0, _, _, i, j, hij, _ => by
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    exact False.elim (hij (Fin.ext (by omega)))
  | p + 1, ω, v, i, j, hij, hv => by
    have hzero_01 : ∀ (x : g.Carrier) (u : Fin p → g.Carrier),
        ceDiffFun act ω (consFin x (consFin x u)) = A.zero := by
      intro x u
      cases p with
      | zero =>
        have htl1 : tailFin (consFin x (consFin x u)) = consFin x u := rfl
        have h0 : updateFin (consFin x u) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket x x) = consFin g.zero u := by
          rw [g.bracket_self]; exact updateFin_cons_zero x g.zero u
        have hzu : ω.toFun (consFin g.zero u) = A.zero := by
          rw [← updateFin_cons_zero x g.zero u]; exact altForm_zero_at ω (consFin x u) ⟨0, Nat.zero_lt_succ 0⟩
        dsimp only [ceDiffFun, ceLieDerivFun, ceIota, finSumAlg]
        rw [htl1]
        change A.add (A.add (act.act x (ω.toFun (consFin x u)))
          (A.neg (A.add (ω.toFun (updateFin (consFin x u) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket x x))) A.zero)))
          (A.neg (act.act x (ω.toFun (consFin x (tailFin (consFin x u)))))) = A.zero
        rw [h0, hzu, alg_add_zero, alg_neg_zero, alg_add_zero]
        exact alg_add_right_neg A _
      | succ q =>
        have hli := congrArg (fun f => f.toFun u) (ceLieDeriv_iota act x x ω)
        change ceLieDerivFun act x ω (consFin x u) =
          A.add (ceLieDerivFun act x (ceIota x ω) u) (A.neg (ω.toFun (consFin (g.bracket x x) u))) at hli
        have hbr0 : ω.toFun (consFin (g.bracket x x) u) = A.zero := by
          rw [g.bracket_self, ← updateFin_cons_zero x g.zero u]
          exact altForm_zero_at ω (consFin x u) ⟨0, Nat.zero_lt_succ _⟩
        rw [hbr0, alg_neg_zero, alg_add_zero] at hli
        have hii : ceIota x (ceIota x ω) = altZero q := ceIota_self x ω
        have hd0 : ceDiffFun act (ceIota x (ceIota x ω)) u = A.zero := by
          rw [hii]
          have hzero_all : ∀ {r : Nat} (w : Fin (r + 1) → g.Carrier),
              ceDiffFun act (altZero (R := R) (g := g) (A := A) r) w = A.zero := by
            intro r
            induction r with
            | zero => intro w; exact act_zero_alg act _
            | succ r ihr =>
              intro w
              dsimp only [ceDiffFun, ceLieDerivFun]
              have hiota0 : ceIota (w ⟨0, Nat.zero_lt_succ (r + 1)⟩) (altZero (R := R) (g := g) (A := A) (r + 1)) = altZero r := rfl
              rw [hiota0, ihr, alg_neg_zero]
              change A.add (A.add (act.act (w ⟨0, Nat.zero_lt_succ (r + 1)⟩) A.zero) (A.neg (finSumAlg A (fun _ => A.zero)))) A.zero = A.zero
              rw [act_zero_alg, finSumAlg_zero, alg_neg_zero, A.zero_add, A.zero_add]
          exact hzero_all u
        change A.add (ceLieDerivFun act x ω (consFin x u))
          (A.neg (A.add (ceLieDerivFun act x (ceIota x ω) u) (A.neg (ceDiffFun act (ceIota x (ceIota x ω)) u)))) = A.zero
        rw [hd0, alg_neg_zero, alg_add_zero, hli, alg_add_right_neg]
    have hzero_0m : ∀ (x : g.Carrier) (w : Fin (p + 1) → g.Carrier) (m : Fin (p + 1)),
        w m = x → ceDiffFun act ω (consFin x w) = A.zero := by
      intro x w m hm
      cases m with
      | mk mv hmv =>
        cases mv with
        | zero =>
          have hw : w = consFin x (tailFin w) := by
            rw [← hm]; exact (consFin_tailFin w).symm
          rw [hw]
          exact hzero_01 x (tailFin w)
        | succ r =>
          let i0 : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
          let ir : Fin (p + 1) := ⟨r + 1, hmv⟩
          have hne : i0 ≠ ir := by intro h; have := congrArg Fin.val h; dsimp only [i0, ir] at this; omega
          let w' := updateFin (updateFin w i0 x) ir (w i0)
          have hw_eq : w = updateFin (updateFin w i0 (w i0)) ir x := by
            rw [updateFin_self, ← hm, updateFin_self]
          have hL_swap : ceLieDerivFun act x ω w = A.neg (ceLieDerivFun act x ω w') := by
            have hs := altForm_swap_neg (ceLieDeriv act x ω) w hne (w i0) x
            dsimp only [ceLieDeriv] at hs
            rw [← hw_eq] at hs
            exact hs
          have hD_swap : ceDiffFun act (ceIota x ω) w = A.neg (ceDiffFun act (ceIota x ω) w') := by
            let αD : AltForm R g A (p + 1) := {
              toFun := ceDiffFun act (ceIota x ω)
              map_add := ceDiffFun_map_add act (ceIota x ω)
              map_smul := ceDiffFun_map_smul act (ceIota x ω)
              map_alt := ceDiffFun_map_alt act (ceIota x ω)
            }
            have hs := altForm_swap_neg αD w hne (w i0) x
            dsimp only [αD] at hs
            rw [← hw_eq] at hs
            exact hs
          change A.add (ceLieDerivFun act x ω w) (A.neg (ceDiffFun act (ceIota x ω) w)) = A.zero
          rw [hL_swap, hD_swap, ← alg_neg_add]
          have hw'_0 : w' = consFin x (tailFin w') := by
            have h0 : w' ⟨0, Nat.zero_lt_succ p⟩ = x := by
              dsimp only [w', updateFin]
              rw [if_neg hne, if_pos rfl]
            rw [← h0]; exact (consFin_tailFin w').symm
          have hz' : A.add (ceLieDerivFun act x ω w') (A.neg (ceDiffFun act (ceIota x ω) w')) = A.zero := by
            rw [hw'_0]; exact hzero_01 x (tailFin w')
          rw [hz', alg_neg_zero]
    cases i with
    | mk iv hiv =>
      cases j with
      | mk jv hjv =>
        cases iv with
        | zero =>
          cases jv with
          | zero => exact False.elim (hij rfl)
          | succ m =>
            rw [← consFin_tailFin v]
            exact hzero_0m (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hjv⟩ hv.symm
        | succ m1 =>
          cases jv with
          | zero =>
            rw [← consFin_tailFin v]
            exact hzero_0m (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) ⟨m1, Nat.lt_of_succ_lt_succ hiv⟩ hv
          | succ m2 =>
            dsimp only [ceDiffFun]
            have hne : (⟨m1, Nat.lt_of_succ_lt_succ hiv⟩ : Fin (p + 1)) ≠ ⟨m2, Nat.lt_of_succ_lt_succ hjv⟩ := by
              intro h; apply hij
              have : m1 = m2 := congrArg Fin.val h
              subst this; rfl
            have hL := (ceLieDeriv act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω).map_alt (tailFin v)
              ⟨m1, Nat.lt_of_succ_lt_succ hiv⟩ ⟨m2, Nat.lt_of_succ_lt_succ hjv⟩ hne hv
            dsimp only [ceLieDeriv] at hL
            rw [hL, ceDiffFun_map_alt act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω) (tailFin v)
                ⟨m1, Nat.lt_of_succ_lt_succ hiv⟩ ⟨m2, Nat.lt_of_succ_lt_succ hjv⟩ hne hv,
                alg_neg_zero, A.zero_add]

private def ceDiff {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (ω : AltForm R g A p) : AltForm R g A (p + 1) where
  toFun := ceDiffFun act ω
  map_add := ceDiffFun_map_add act ω
  map_smul := ceDiffFun_map_smul act ω
  map_alt := ceDiffFun_map_alt act ω

private theorem ceDiff_toFun {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
      (ceDiff act ω).toFun v = ceDiffFun act ω v
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

private theorem ceIota_ceDiff_succ {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota x (ceDiff act ω) = altAdd (ceLieDeriv act x ω) (altNeg (ceDiff act (ceIota x ω))) := by
  apply altForm_ext; intro v
  dsimp only [ceIota, altAdd, altNeg, ceLieDeriv]
  rw [ceDiff_toFun, ceDiff_toFun]
  rfl

private theorem ceIota_ceDiff_zero {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (x : g.Carrier) (ω : AltForm R g A 0) :
    ceIota x (ceDiff act ω) = ceLieDeriv act x ω := by
  apply altForm_ext; intro v
  dsimp only [ceIota, ceDiff, ceDiffFun, ceLieDeriv, ceLieDerivFun, finSumAlg]
  rw [alg_neg_zero, alg_add_zero]
  rfl

private theorem ceDiff_add {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (ω1 ω2 : AltForm R g A p) :
    ceDiff act (altAdd ω1 ω2) = altAdd (ceDiff act ω1) (ceDiff act ω2) := by
  apply altForm_ext; intro v
  dsimp only [altAdd]; rw [ceDiff_toFun, ceDiff_toFun, ceDiff_toFun]
  exact ceDiffFun_add_form act ω1 ω2 v

private theorem ceDiff_neg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (ω : AltForm R g A p) :
    ceDiff act (altNeg ω) = altNeg (ceDiff act ω) := by
  apply altForm_ext; intro v
  dsimp only [altNeg]; rw [ceDiff_toFun, ceDiff_toFun]
  exact ceDiffFun_neg_form act ω v

private theorem ceLieDeriv_dCE {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (x : g.Carrier) (ω : AltForm R g A p),
      ceLieDeriv act x (ceDiff act ω) = ceDiff act (ceLieDeriv act x ω)
  | 0, x, ω => by
    apply altForm_ext; intro v
    rw [← consFin_tailFin v]
    let y := v ⟨0, Nat.zero_lt_succ 0⟩
    let tl := tailFin v
    have hL : ceIota y (ceLieDeriv act x (ceDiff act ω)) = ceIota y (ceDiff act (ceLieDeriv act x ω)) := by
      rw [ceLieDeriv_iota, ceIota_ceDiff_zero, ceIota_ceDiff_zero, ceIota_ceDiff_zero]
      rw [← ceLieDeriv_bracket act x y ω]
      apply altForm_ext; intro u
      dsimp only [altAdd, altNeg]
      rw [alg_neg_add, alg_neg_neg, A.add_comm (A.neg _), A.add_comm ((ceLieDeriv act x (ceLieDeriv act y ω)).toFun u),
          A.add_assoc, A.add_left_neg, alg_add_zero]
    exact congrArg (fun f => f.toFun tl) hL
  | p + 1, x, ω => by
    apply altForm_ext; intro v
    rw [← consFin_tailFin v]
    let y := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
    let tl := tailFin v
    have hL : ceIota y (ceLieDeriv act x (ceDiff act ω)) = ceIota y (ceDiff act (ceLieDeriv act x ω)) := by
      rw [ceLieDeriv_iota, ceIota_ceDiff_succ, ceIota_ceDiff_succ, ceIota_ceDiff_succ,
          ceLieDeriv_add_form, ceLieDeriv_neg_form, ceLieDeriv_dCE act x (ceIota y ω),
          ceLieDeriv_iota, ceDiff_add, ceDiff_neg]
      have hbr := ceLieDeriv_bracket act x y ω
      apply altForm_ext; intro u
      have hbr_u := congrArg (fun f => f.toFun u) hbr
      dsimp only [altAdd, altNeg] at hbr_u ⊢
      rw [← hbr_u, alg_neg_add, alg_neg_add, alg_neg_add, alg_neg_neg, alg_neg_neg]
      let a1 := (ceLieDeriv act x (ceLieDeriv act y ω)).toFun u
      let a2 := (ceLieDeriv act y (ceLieDeriv act x ω)).toFun u
      let b1 := (ceDiff act (ceLieDeriv act x (ceIota y ω))).toFun u
      let b2 := (ceDiff act (ceIota (g.bracket x y) ω)).toFun u
      change A.add (A.add a1 (A.neg b1)) (A.add (A.add (A.neg a1) a2) b2) =
             A.add a2 (A.add (A.neg b1) b2)
      rw [alg_add_four A a1 (A.neg b1) (A.add (A.neg a1) a2) b2,
          ← A.add_assoc a1 (A.neg a1) a2, alg_add_right_neg, A.zero_add]
    exact congrArg (fun f => f.toFun tl) hL

private theorem ceDiff_dCE {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (ω : AltForm R g A p), ceDiff act (ceDiff act ω) = altZero (p + 2)
  | 0, ω => by
    apply altForm_ext; intro v
    rw [← consFin_tailFin v]
    let x := v ⟨0, Nat.zero_lt_succ 1⟩
    let tl := tailFin v
    have hL : ceIota x (ceDiff act (ceDiff act ω)) = altZero 1 := by
      rw [ceIota_ceDiff_succ, ceIota_ceDiff_zero, ceLieDeriv_dCE]
      apply altForm_ext; intro u
      exact alg_add_right_neg A _
    exact congrArg (fun f => f.toFun tl) hL
  | p + 1, ω => by
    apply altForm_ext; intro v
    rw [← consFin_tailFin v]
    let x := v ⟨0, Nat.zero_lt_succ (p + 2)⟩
    let tl := tailFin v
    have hL : ceIota x (ceDiff act (ceDiff act ω)) = altZero (p + 2) := by
      rw [ceIota_ceDiff_succ, ceIota_ceDiff_succ, ceDiff_add, ceDiff_neg,
          ceLieDeriv_dCE, ceDiff_dCE act (ceIota x ω)]
      apply altForm_ext; intro u
      dsimp only [altAdd, altNeg, altZero]
      rw [alg_neg_add, alg_neg_zero, alg_neg_zero, alg_add_zero, alg_add_right_neg]
    exact congrArg (fun f => f.toFun tl) hL

private theorem part1_ce_complex (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R)
    (act : LieActionOnAlg R g A) :
    ∃ (dCE : ∀ {p : Nat}, AltForm R g A p → AltForm R g A (p + 1)),
      (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
        (dCE ω).toFun v = ceDiffFun act ω v) ∧
      (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 2) → g.Carrier),
        (dCE (dCE ω)).toFun v = A.zero) ∧
      (∀ (f : AltForm R g A 0) (x : g.Carrier),
        (dCE f).toFun (fun _ => x) = act.act x (f.toFun (fun k => Fin.elim0 k))) ∧
      (∀ (α : AltForm R g A 1) (x y : g.Carrier),
        (dCE α).toFun (consFin x (fun _ => y)) =
          A.add (A.add (act.act x (α.toFun (fun _ => y)))
                       (A.neg (act.act y (α.toFun (fun _ => x)))))
                (A.neg (α.toFun (fun _ => g.bracket x y)))) ∧
      (∀ (β : AltForm R g A 2) (x y z : g.Carrier),
        let f2 := fun a b => β.toFun (consFin a (fun _ => b))
        (dCE β).toFun (consFin x (consFin y (fun _ => z))) =
          A.add
            (A.add (act.act x (f2 y z))
              (A.add (A.neg (act.act y (f2 x z))) (act.act z (f2 x y))))
            (A.add (A.neg (f2 (g.bracket x y) z))
              (A.add (f2 (g.bracket x z) y) (A.neg (f2 (g.bracket y z) x))))) := by
  refine ⟨fun ω => ceDiff act ω, fun ω v => ceDiff_toFun act ω v, ?_, ?_, ?_, ?_⟩
  · intro p ω v
    exact congrArg (fun f => f.toFun v) (ceDiff_dCE act ω)
  · intro f x
    dsimp only [ceDiff, ceDiffFun]
    have h0 : tailFin (fun _ : Fin 1 => x) = fun k => Fin.elim0 k := funext (fun k => Fin.elim0 k)
    rw [h0]
  · intro α x y
    change A.add (A.add (act.act x (α.toFun (fun _ => y)))
        (A.neg (A.add (α.toFun (updateFin (fun _ : Fin 1 => y) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket x y))) A.zero)))
      (A.neg (act.act y (α.toFun (consFin x (tailFin (fun _ : Fin 1 => y)))))) = _
    have h1 : updateFin (fun _ : Fin 1 => y) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket x y) = fun _ => g.bracket x y := by
      funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega
    have h2 : consFin x (tailFin (fun _ : Fin 1 => y)) = fun _ => x := by
      funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega
    rw [h1, h2, alg_add_zero, A.add_assoc, A.add_comm (A.neg (α.toFun (fun _ => g.bracket x y))), ← A.add_assoc]
  · intro β x y z
    change A.add
        (A.add (act.act x (β.toFun (consFin y (fun _ => z))))
          (A.neg (A.add (β.toFun (updateFin (consFin y (fun _ => z)) ⟨0, Nat.zero_lt_succ 1⟩ (g.bracket x y)))
            (A.add (β.toFun (updateFin (consFin y (fun _ => z)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (g.bracket x z))) A.zero))))
        (A.neg (A.add
          (A.add (act.act y (β.toFun (consFin x (fun _ => z))))
            (A.neg (A.add (β.toFun (consFin x (updateFin (fun _ : Fin 1 => z) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket y z)))) A.zero)))
          (A.neg (act.act z (β.toFun (consFin x (consFin y (tailFin (fun _ : Fin 1 => z))))))))) = _
    have h_u0 : updateFin (consFin y (fun _ : Fin 1 => z)) ⟨0, Nat.zero_lt_succ 1⟩ (g.bracket x y) =
        consFin (g.bracket x y) (fun _ => z) := updateFin_cons_zero y (g.bracket x y) (fun _ => z)
    have h_u1 : updateFin (consFin y (fun _ : Fin 1 => z)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (g.bracket x z) =
        consFin y (fun _ => g.bracket x z) := by
      funext k; cases k with | mk kv hkv =>
      cases kv with
      | zero => rfl
      | succ m => cases m with | zero => rfl | succ _ => omega
    have h_u2 : updateFin (fun _ : Fin 1 => z) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket y z) =
        fun _ => g.bracket y z := by
      funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega
    have h_c2 : consFin x (consFin y (tailFin (fun _ : Fin 1 => z))) =
        consFin x (fun _ => y) := by
      funext k; cases k with | mk kv hkv =>
      cases kv with
      | zero => rfl
      | succ m => cases m with | zero => rfl | succ _ => omega
    have h_skew : β.toFun (consFin y (fun _ => g.bracket x z)) =
        A.neg (β.toFun (consFin (g.bracket x z) (fun _ => y))) := by
      have hs := congrArg (fun f => f.toFun (fun k => Fin.elim0 k)) (ceIota_skew (g.bracket x z) y β)
      dsimp only [ceIota, altNeg] at hs
      have h1 : consFin y (consFin (g.bracket x z) (fun k : Fin 0 => Fin.elim0 k)) = consFin y (fun _ => g.bracket x z) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      have h2 : consFin (g.bracket x z) (consFin y (fun k : Fin 0 => Fin.elim0 k)) = consFin (g.bracket x z) (fun _ => y) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      rw [h1, h2] at hs
      exact hs
    have h_skew2 : β.toFun (consFin x (fun _ => g.bracket y z)) =
        A.neg (β.toFun (consFin (g.bracket y z) (fun _ => x))) := by
      have hs := congrArg (fun f => f.toFun (fun k => Fin.elim0 k)) (ceIota_skew (g.bracket y z) x β)
      dsimp only [ceIota, altNeg] at hs
      have h1 : consFin x (consFin (g.bracket y z) (fun k : Fin 0 => Fin.elim0 k)) = consFin x (fun _ => g.bracket y z) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      have h2 : consFin (g.bracket y z) (consFin x (fun k : Fin 0 => Fin.elim0 k)) = consFin (g.bracket y z) (fun _ => x) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      rw [h1, h2] at hs
      exact hs
    rw [h_u0, h_u1, h_u2, h_c2, h_skew, h_skew2, alg_add_zero, alg_add_zero]
    rw [alg_neg_add, alg_neg_add, alg_neg_add, alg_neg_neg, alg_neg_neg, alg_neg_neg]
    -- Pure abelian group rearrangement of 6 terms!
    let t1 := act.act x (β.toFun (consFin y (fun _ => z)))
    let t2 := A.neg (act.act y (β.toFun (consFin x (fun _ => z))))
    let t3 := act.act z (β.toFun (consFin x (fun _ => y)))
    let s1 := A.neg (β.toFun (consFin (g.bracket x y) (fun _ => z)))
    let s2 := β.toFun (consFin (g.bracket x z) (fun _ => y))
    let s3 := A.neg (β.toFun (consFin (g.bracket y z) (fun _ => x)))
    change A.add (A.add t1 (A.add s1 s2)) (A.add (A.add t2 s3) t3) =
           A.add (A.add t1 (A.add t2 t3)) (A.add s1 (A.add s2 s3))
    have hrearr : ∀ (a1 a2 a3 b1 b2 b3 : A.Carrier),
        A.add (A.add a1 (A.add b1 b2)) (A.add (A.add a2 b3) a3) =
        A.add (A.add a1 (A.add a2 a3)) (A.add b1 (A.add b2 b3)) := by
      intro a1 a2 a3 b1 b2 b3
      rw [A.add_assoc a2 b3 a3, A.add_comm b3 a3, ← A.add_assoc a2 a3 b3,
          alg_add_four A a1 (A.add b1 b2) (A.add a2 a3) b3, A.add_assoc b1 b2 b3]
    exact hrearr t1 t2 t3 s1 s2 s3

/-! ## Section 2: Koszul Duality with Differential Operators `D = A # U(g)` (Part 2) -/

private theorem diffOpExprAct_respects {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {e1 e2 : DiffOpExpr R g A} (h : DiffOpRel act e1 e2) :
    ∀ a : A.Carrier, diffOpExprAct act e1 a = diffOpExprAct act e2 a := by
  induction h with
  | refl _ => intro _; rfl
  | symm _ ih => intro a; exact (ih a).symm
  | trans _ _ ih1 ih2 => intro a; exact (ih1 a).trans (ih2 a)
  | add_congr _ _ ih1 ih2 => intro a; dsimp only [diffOpExprAct]; rw [ih1 a, ih2 a]
  | neg_congr _ ih => intro a; dsimp only [diffOpExprAct]; rw [ih a]
  | smul_congr r _ ih => intro a; dsimp only [diffOpExprAct]; rw [ih a]
  | mul_congr _ _ ih1 ih2 => intro a; dsimp only [diffOpExprAct]; rw [ih2 a, ih1]
  | add_assoc _ _ _ => intro a; exact A.add_assoc _ _ _
  | add_comm _ _ => intro a; exact A.add_comm _ _
  | zero_add _ => intro a; dsimp only [diffOpExprAct]; rw [A.mul_comm, alg_mul_zero, A.zero_add]
  | add_left_neg _ => intro a; dsimp only [diffOpExprAct]; rw [A.add_left_neg, A.mul_comm, alg_mul_zero]
  | mul_assoc _ _ _ => intro _; rfl
  | one_mul _ => intro a; exact A.one_mul _
  | mul_one _ => intro a; dsimp only [diffOpExprAct]; rw [A.one_mul]
  | left_distrib e x y =>
    intro a
    dsimp only [diffOpExprAct]
    have hadd : ∀ (e0 : DiffOpExpr R g A) (u v : A.Carrier),
        diffOpExprAct act e0 (A.add u v) = A.add (diffOpExprAct act e0 u) (diffOpExprAct act e0 v) := by
      intro e0
      induction e0 with
      | ofAlg c => intro u v; exact A.left_distrib c u v
      | ofLie z => intro u v; exact act.act_add_alg z u v
      | add e1 e2 ih1 ih2 => intro u v; dsimp only [diffOpExprAct]; rw [ih1, ih2, alg_add_four]
      | neg e1 ih1 => intro u v; dsimp only [diffOpExprAct]; rw [ih1, alg_neg_add]
      | smul r e1 ih1 => intro u v; dsimp only [diffOpExprAct]; rw [ih1, A.smul_add]
      | mul e1 e2 ih1 ih2 => intro u v; dsimp only [diffOpExprAct]; rw [ih2, ih1]
    exact hadd e _ _
  | right_distrib _ _ _ => intro _; rfl
  | smul_add r _ _ => intro a; exact A.smul_add r _ _
  | add_smul r s _ => intro a; exact A.add_smul r s _
  | mul_smul r s _ => intro a; exact A.mul_smul r s _
  | one_smul _ => intro a; exact A.one_smul _
  | smul_mul_left _ _ _ => intro _; rfl
  | smul_mul_right r e y =>
    intro a
    dsimp only [diffOpExprAct]
    have hsmul : ∀ (e0 : DiffOpExpr R g A) (u : A.Carrier),
        diffOpExprAct act e0 (A.smul r u) = A.smul r (diffOpExprAct act e0 u) := by
      intro e0
      induction e0 with
      | ofAlg c => intro u; exact alg_mul_smul_right A r c u
      | ofLie z => intro u; exact act.act_smul_alg z r u
      | add e1 e2 ih1 ih2 => intro u; dsimp only [diffOpExprAct]; rw [ih1, ih2, A.smul_add]
      | neg e1 ih1 => intro u; dsimp only [diffOpExprAct]; rw [ih1, alg_smul_neg]
      | smul s e1 ih1 => intro u; dsimp only [diffOpExprAct]; rw [ih1, ← A.mul_smul, R.mul_comm, A.mul_smul]
      | mul e1 e2 ih1 ih2 => intro u; dsimp only [diffOpExprAct]; rw [ih2, ih1]
    exact hsmul e _
  | alg_add c1 c2 => intro a; exact alg_right_distrib A c1 c2 a
  | alg_neg c => intro a; exact alg_neg_mul A c a
  | alg_smul r c => intro a; exact (A.smul_mul_assoc r c a).symm
  | alg_mul c1 c2 => intro a; exact A.mul_assoc c1 c2 a
  | lie_add x y => intro a; exact act.act_add_vec x y a
  | lie_smul r x => intro a; exact act.act_smul_vec r x a
  | leibniz_comm x c =>
    intro a
    dsimp only [diffOpExprAct]
    rw [act.leibniz x c a, A.add_assoc, alg_add_right_neg, alg_add_zero]
  | lie_comm x y =>
    intro a
    exact (act.act_bracket x y a).symm

private theorem part2_koszul_diffop (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R)
    (act : LieActionOnAlg R g A) :
    ∃ (dAct : DiffOpAlg act → A.Carrier → A.Carrier),
      (∀ (e : DiffOpExpr R g A) (a : A.Carrier),
        dAct (mkDiffOp act e) a = diffOpExprAct act e a) ∧
      (∀ (p : Nat),
        ∃ (ev : SpencerCochain act dAct p → AltForm R g A p)
          (ext : AltForm R g A p → SpencerCochain act dAct p),
          (∀ (ψ : SpencerCochain act dAct p) (v : Fin p → g.Carrier),
            (ev ψ).toFun v = ψ.toFun (mkDiffOp act (.ofAlg A.one)) v) ∧
          (∀ (ω : AltForm R g A p), ev (ext ω) = ω) ∧
          (∀ (ψ : SpencerCochain act dAct p), ext (ev ψ) = ψ)) := by
  let dAct : DiffOpAlg act → A.Carrier → A.Carrier :=
    Quot.lift (diffOpExprAct act) (fun _ _ h => funext (diffOpExprAct_respects act h))
  have hdAct_mul : ∀ (d1 d2 : DiffOpAlg act) (a : A.Carrier),
      dAct (diffOpMul act d1 d2) a = dAct d1 (dAct d2 a) := by
    intro d1 d2 a
    induction d1 using Quot.ind with
    | _ e1 =>
      induction d2 using Quot.ind with
      | _ e2 => rfl
  have hdAct_add : ∀ (d : DiffOpAlg act) (a b : A.Carrier),
      dAct d (A.add a b) = A.add (dAct d a) (dAct d b) := by
    intro d
    induction d using Quot.ind with
    | _ e =>
      induction e with
      | ofAlg c => intro a b; exact A.left_distrib c a b
      | ofLie z => intro a b; exact act.act_add_alg z a b
      | add e1 e2 ih1 ih2 =>
        intro a b
        change A.add (diffOpExprAct act e1 (A.add a b)) (diffOpExprAct act e2 (A.add a b)) =
          A.add (A.add (diffOpExprAct act e1 a) (diffOpExprAct act e2 a))
                (A.add (diffOpExprAct act e1 b) (diffOpExprAct act e2 b))
        have h1 : diffOpExprAct act e1 (A.add a b) = A.add (diffOpExprAct act e1 a) (diffOpExprAct act e1 b) := ih1 a b
        have h2 : diffOpExprAct act e2 (A.add a b) = A.add (diffOpExprAct act e2 a) (diffOpExprAct act e2 b) := ih2 a b
        rw [h1, h2, alg_add_four]
      | neg e1 ih1 => intro a b; exact (congrArg A.neg (ih1 a b)).trans (alg_neg_add A _ _)
      | smul r e1 ih1 => intro a b; exact (congrArg (A.smul r) (ih1 a b)).trans (A.smul_add r _ _)
      | mul e1 e2 ih1 ih2 =>
        intro a b
        change diffOpExprAct act e1 (diffOpExprAct act e2 (A.add a b)) = A.add (diffOpExprAct act e1 (diffOpExprAct act e2 a)) (diffOpExprAct act e1 (diffOpExprAct act e2 b))
        have h2 : diffOpExprAct act e2 (A.add a b) = A.add (diffOpExprAct act e2 a) (diffOpExprAct act e2 b) := ih2 a b
        rw [h2]; exact ih1 _ _
  have hdAct_smul : ∀ (d : DiffOpAlg act) (r : R.Carrier) (a : A.Carrier),
      dAct d (A.smul r a) = A.smul r (dAct d a) := by
    intro d r
    induction d using Quot.ind with
    | _ e =>
      induction e with
      | ofAlg c => intro a; exact alg_mul_smul_right A r c a
      | ofLie z => intro a; exact act.act_smul_alg z r a
      | add e1 e2 ih1 ih2 =>
        intro a
        change A.add (diffOpExprAct act e1 (A.smul r a)) (diffOpExprAct act e2 (A.smul r a)) =
          A.smul r (A.add (diffOpExprAct act e1 a) (diffOpExprAct act e2 a))
        have h1 : diffOpExprAct act e1 (A.smul r a) = A.smul r (diffOpExprAct act e1 a) := ih1 a
        have h2 : diffOpExprAct act e2 (A.smul r a) = A.smul r (diffOpExprAct act e2 a) := ih2 a
        rw [h1, h2, ← A.smul_add]
      | neg e1 ih1 => intro a; exact (congrArg A.neg (ih1 a)).trans (alg_smul_neg A r _).symm
      | smul s e1 ih1 =>
        intro a
        change A.smul s (diffOpExprAct act e1 (A.smul r a)) = A.smul r (A.smul s (diffOpExprAct act e1 a))
        have h1 : diffOpExprAct act e1 (A.smul r a) = A.smul r (diffOpExprAct act e1 a) := ih1 a
        rw [h1, ← A.mul_smul, R.mul_comm s r, A.mul_smul]
      | mul e1 e2 ih1 ih2 =>
        intro a
        change diffOpExprAct act e1 (diffOpExprAct act e2 (A.smul r a)) = A.smul r (diffOpExprAct act e1 (diffOpExprAct act e2 a))
        have h2 : diffOpExprAct act e2 (A.smul r a) = A.smul r (diffOpExprAct act e2 a) := ih2 a
        rw [h2]; exact ih1 _
  have hdAct_zero : ∀ (d : DiffOpAlg act), dAct d A.zero = A.zero := by
    intro d
    have h : A.add (dAct d A.zero) (dAct d A.zero) = A.add (dAct d A.zero) A.zero := by
      rw [← hdAct_add, A.zero_add, alg_add_zero]
    exact alg_add_left_cancel A h
  have hmul_one : ∀ d : DiffOpAlg act, diffOpMul act d (mkDiffOp act (.ofAlg A.one)) = d := by
    intro d
    induction d using Quot.ind with
    | _ e => exact Quot.sound (DiffOpRel.mul_one e)
  refine ⟨dAct, fun _ _ => rfl, fun p => ?_⟩
  let ev : SpencerCochain act dAct p → AltForm R g A p := fun ψ => {
    toFun := fun v => ψ.toFun (mkDiffOp act (.ofAlg A.one)) v
    map_add := fun v i x y => ψ.map_add _ v i x y
    map_smul := fun v i r x => ψ.map_smul _ v i r x
    map_alt := fun v i j hij hv => ψ.map_alt _ v i j hij hv
  }
  let ext : AltForm R g A p → SpencerCochain act dAct p := fun ω => {
    toFun := fun d v => dAct d (ω.toFun v)
    left_D_linear := fun d1 d2 v => hdAct_mul d1 d2 (ω.toFun v)
    map_add := fun d v i x y => by rw [ω.map_add, hdAct_add]
    map_smul := fun d v i r x => by rw [ω.map_smul, hdAct_smul]
    map_alt := fun d v i j hij hv => by rw [ω.map_alt v i j hij hv, hdAct_zero]
  }
  refine ⟨ev, ext, fun _ _ => rfl, ?_, ?_⟩
  · intro ω
    apply altForm_ext; intro v
    exact A.one_mul (ω.toFun v)
  · intro ψ
    have hfun : (ext (ev ψ)).toFun = ψ.toFun := by
      funext d v
      dsimp only [ext, ev]
      have h := ψ.left_D_linear d (mkDiffOp act (.ofAlg A.one)) v
      rw [hmul_one d] at h
      exact h.symm
    cases ψ with | mk f hlin hadd hsmul halt =>
    dsimp only [ext, ev] at hfun ⊢
    congr

/-! ## Section 3: Relative de Rham Complex Comparison & Cohomology Isomorphism (Part 3) -/

private theorem dRToCEFun_add_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω1 ω2 : Ω.Form p) (v : Fin p → g.Carrier),
      dRToCEFun Ω (Ω.add ω1 ω2) v = A.add (dRToCEFun Ω ω1 v) (dRToCEFun Ω ω2 v)
  | 0, ω1, ω2, _ => Ω.eval0_add ω1 ω2
  | _ + 1, ω1, ω2, v => by
    dsimp only [dRToCEFun]
    rw [Ω.iota_add_form, dRToCEFun_add_form Ω]

private theorem dRToCEFun_neg_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier),
      dRToCEFun Ω (Ω.neg ω) v = A.neg (dRToCEFun Ω ω v)
  | 0, ω, _ => Ω.eval0_neg ω
  | _ + 1, ω, v => by
    dsimp only [dRToCEFun]
    rw [Ω.iota_neg_form, dRToCEFun_neg_form Ω]

private theorem dRToCEFun_zero_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (v : Fin p → g.Carrier), dRToCEFun Ω (Ω.zero p) v = A.zero
  | 0, _ => Ω.eval0_zero
  | _ + 1, v => by
    dsimp only [dRToCEFun]
    rw [Ω.iota_zero_form, dRToCEFun_zero_form Ω]

private theorem dRToCEFun_map_add {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier) (i : Fin p) (x y : g.Carrier),
      dRToCEFun Ω ω (updateFin v i (g.add x y)) =
        A.add (dRToCEFun Ω ω (updateFin v i x)) (dRToCEFun Ω ω (updateFin v i y))
  | 0, _, _, i, _, _ => Fin.elim0 i
  | p + 1, ω, v, i, x, y => by
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        dsimp only [dRToCEFun]
        have h0_xy : updateFin v ⟨0, hiv⟩ (g.add x y) ⟨0, Nat.zero_lt_succ p⟩ = g.add x y := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have h0_x : updateFin v ⟨0, hiv⟩ x ⟨0, Nat.zero_lt_succ p⟩ = x := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have h0_y : updateFin v ⟨0, hiv⟩ y ⟨0, Nat.zero_lt_succ p⟩ = y := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have htl_xy : tailFin (updateFin v ⟨0, hiv⟩ (g.add x y)) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_x : tailFin (updateFin v ⟨0, hiv⟩ x) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_y : tailFin (updateFin v ⟨0, hiv⟩ y) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        rw [h0_xy, h0_x, h0_y, htl_xy, htl_x, htl_y, Ω.iota_add_vec, dRToCEFun_add_form]
      | succ m =>
        let i' : Fin p := ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
        dsimp only [dRToCEFun]
        have h0_xy : updateFin v ⟨m + 1, hiv⟩ (g.add x y) ⟨0, Nat.zero_lt_succ p⟩ = v ⟨0, Nat.zero_lt_succ p⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have h0_x : updateFin v ⟨m + 1, hiv⟩ x ⟨0, Nat.zero_lt_succ p⟩ = v ⟨0, Nat.zero_lt_succ p⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have h0_y : updateFin v ⟨m + 1, hiv⟩ y ⟨0, Nat.zero_lt_succ p⟩ = v ⟨0, Nat.zero_lt_succ p⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_xy : tailFin (updateFin v ⟨m + 1, hiv⟩ (g.add x y)) = updateFin (tailFin v) i' (g.add x y) := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ p⟩) (tailFin v) i' (g.add x y)]; rfl
        have htl_x : tailFin (updateFin v ⟨m + 1, hiv⟩ x) = updateFin (tailFin v) i' x := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ p⟩) (tailFin v) i' x]; rfl
        have htl_y : tailFin (updateFin v ⟨m + 1, hiv⟩ y) = updateFin (tailFin v) i' y := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ p⟩) (tailFin v) i' y]; rfl
        rw [h0_xy, h0_x, h0_y, htl_xy, htl_x, htl_y]
        exact dRToCEFun_map_add Ω (Ω.iota (v ⟨0, Nat.zero_lt_succ p⟩) ω) (tailFin v) i' x y

private theorem dRToCEFun_map_smul {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier) (i : Fin p) (r : R.Carrier) (x : g.Carrier),
      dRToCEFun Ω ω (updateFin v i (g.smul r x)) =
        A.smul r (dRToCEFun Ω ω (updateFin v i x))
  | 0, _, _, i, _, _ => Fin.elim0 i
  | 1, ω, v, i, r, x => by
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := by
      exact Fin.ext (by omega)
    subst hi
    dsimp only [dRToCEFun]
    have h0_rx : updateFin v ⟨0, Nat.zero_lt_succ 0⟩ (g.smul r x) ⟨0, Nat.zero_lt_succ 0⟩ = g.smul r x := by
      dsimp only [updateFin]; rw [if_pos rfl]
    have h0_x : updateFin v ⟨0, Nat.zero_lt_succ 0⟩ x ⟨0, Nat.zero_lt_succ 0⟩ = x := by
      dsimp only [updateFin]; rw [if_pos rfl]
    rw [h0_rx, h0_x, Ω.iota_smul_vec, Ω.eval0_smul]
  | p + 2, ω, v, i, r, x => by
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        dsimp only [dRToCEFun]
        have h0_rx : updateFin v ⟨0, hiv⟩ (g.smul r x) ⟨0, Nat.zero_lt_succ (p + 1)⟩ = g.smul r x := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have h0_x : updateFin v ⟨0, hiv⟩ x ⟨0, Nat.zero_lt_succ (p + 1)⟩ = x := by
          dsimp only [updateFin]; rw [if_pos rfl]
        have htl_rx : tailFin (updateFin v ⟨0, hiv⟩ (g.smul r x)) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_x : tailFin (updateFin v ⟨0, hiv⟩ x) = tailFin v := by
          funext k; dsimp only [tailFin, updateFin]
          rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        rw [h0_rx, h0_x, htl_rx, htl_x]
        let y := tailFin v ⟨0, Nat.zero_lt_succ p⟩
        let u := tailFin (tailFin v)
        rw [Ω.iota_skew y (g.smul r x) ω, Ω.iota_skew y x ω, dRToCEFun_neg_form, dRToCEFun_neg_form]
        have hih := dRToCEFun_map_smul Ω (Ω.iota y ω) (consFin x u) ⟨0, Nat.zero_lt_succ p⟩ r x
        rw [updateFin_cons_zero, updateFin_cons_zero] at hih
        change dRToCEFun Ω (Ω.iota (g.smul r x) (Ω.iota y ω)) u = A.smul r (dRToCEFun Ω (Ω.iota x (Ω.iota y ω)) u) at hih
        rw [hih, alg_smul_neg]
      | succ m =>
        let i' : Fin (p + 1) := ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
        dsimp only [dRToCEFun]
        have h0_rx : updateFin v ⟨m + 1, hiv⟩ (g.smul r x) ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have h0_x : updateFin v ⟨m + 1, hiv⟩ x ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := by
          dsimp only [updateFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        have htl_rx : tailFin (updateFin v ⟨m + 1, hiv⟩ (g.smul r x)) = updateFin (tailFin v) i' (g.smul r x) := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) i' (g.smul r x)]; rfl
        have htl_x : tailFin (updateFin v ⟨m + 1, hiv⟩ x) = updateFin (tailFin v) i' x := by
          rw [← consFin_tailFin v, updateFin_cons_succ (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) i' x]; rfl
        rw [h0_rx, h0_x, htl_rx, htl_x]
        exact dRToCEFun_map_smul Ω (Ω.iota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω) (tailFin v) i' r x

private theorem dRToCEFun_map_alt {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier) (i j : Fin p),
      i ≠ j → v i = v j → dRToCEFun Ω ω v = A.zero
  | 0, _, _, i, _, _, _ => Fin.elim0 i
  | 1, _, _, i, j, hij, _ => by
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    exact False.elim (hij (Fin.ext (by omega)))
  | p + 2, ω, v, i, j, hij, hv => by
    have hzero_0m : ∀ (x : g.Carrier) (w : Fin (p + 1) → g.Carrier) (m : Fin (p + 1)),
        w m = x → dRToCEFun Ω (Ω.iota x ω) w = A.zero := by
      intro x w m hm
      cases m with
      | mk mv hmv =>
        cases mv with
        | zero =>
          dsimp only [dRToCEFun]
          rw [hm, Ω.iota_self, dRToCEFun_zero_form]
        | succ r =>
          dsimp only [dRToCEFun]
          rw [Ω.iota_skew (w ⟨0, Nat.zero_lt_succ p⟩) x ω, dRToCEFun_neg_form]
          have hih : dRToCEFun Ω (Ω.iota (w ⟨0, Nat.zero_lt_succ p⟩) ω) (consFin x (tailFin w)) = A.zero := by
            apply dRToCEFun_map_alt Ω (Ω.iota (w ⟨0, Nat.zero_lt_succ p⟩) ω) (consFin x (tailFin w))
              ⟨0, Nat.zero_lt_succ p⟩ ⟨r + 1, hmv⟩
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
            exact hm.symm
          change dRToCEFun Ω (Ω.iota x (Ω.iota (w ⟨0, Nat.zero_lt_succ p⟩) ω)) (tailFin w) = A.zero at hih
          rw [hih, alg_neg_zero]
    cases i with
    | mk iv hiv =>
      cases j with
      | mk jv hjv =>
        cases iv with
        | zero =>
          cases jv with
          | zero => exact False.elim (hij rfl)
          | succ m =>
            dsimp only [dRToCEFun]
            exact hzero_0m (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hjv⟩ hv.symm
        | succ m1 =>
          cases jv with
          | zero =>
            dsimp only [dRToCEFun]
            exact hzero_0m (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) (tailFin v) ⟨m1, Nat.lt_of_succ_lt_succ hiv⟩ hv
          | succ m2 =>
            dsimp only [dRToCEFun]
            have hne : (⟨m1, Nat.lt_of_succ_lt_succ hiv⟩ : Fin (p + 1)) ≠ ⟨m2, Nat.lt_of_succ_lt_succ hjv⟩ := by
              intro h; apply hij
              have : m1 = m2 := congrArg Fin.val h
              subst this; rfl
            exact dRToCEFun_map_alt Ω (Ω.iota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω) (tailFin v)
              ⟨m1, Nat.lt_of_succ_lt_succ hiv⟩ ⟨m2, Nat.lt_of_succ_lt_succ hjv⟩ hne hv

private def dRToCE {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) (p : Nat) (ω : Ω.Form p) :
    AltForm R g A p where
  toFun := dRToCEFun Ω ω
  map_add := dRToCEFun_map_add Ω ω
  map_smul := dRToCEFun_map_smul Ω ω
  map_alt := dRToCEFun_map_alt Ω ω

private theorem dRToCE_lieDeriv {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (x : g.Carrier) (ω : Ω.Form p) (v : Fin p → g.Carrier),
      dRToCEFun Ω (Ω.lieDeriv x ω) v = ceLieDerivFun act x (dRToCE Ω p ω) v
  | 0, x, ω, _ => by
    dsimp only [dRToCEFun, ceLieDerivFun, dRToCE, finSumAlg]
    rw [alg_neg_zero, alg_add_zero, Ω.lieDeriv_0]
  | p + 1, x, ω, v => by
    let y := v ⟨0, Nat.zero_lt_succ p⟩
    let tl := tailFin v
    dsimp only [dRToCEFun]
    rw [Ω.lieDeriv_iota, dRToCEFun_add_form, dRToCEFun_neg_form, dRToCE_lieDeriv Ω x (Ω.iota y ω) tl]
    have hli := congrArg (fun f => f.toFun tl) (ceLieDeriv_iota act x y (dRToCE Ω (p + 1) ω))
    have hiota_eq : ceIota y (dRToCE Ω (p + 1) ω) = dRToCE Ω p (Ω.iota y ω) := rfl
    rw [hiota_eq] at hli
    change ceLieDerivFun act x (dRToCE Ω (p + 1) ω) (consFin y tl) =
      A.add (ceLieDerivFun act x (dRToCE Ω p (Ω.iota y ω)) tl)
            (A.neg (dRToCEFun Ω (Ω.iota (g.bracket x y) ω) tl)) at hli
    rw [consFin_tailFin v] at hli
    exact hli.symm

private theorem dRToCE_dR {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin (p + 1) → g.Carrier),
      dRToCEFun Ω (Ω.dR ω) v = ceDiffFun act (dRToCE Ω p ω) v
  | 0, ω, v => by
    dsimp only [dRToCEFun, ceDiffFun, dRToCE]
    rw [Ω.cartan_0, Ω.lieDeriv_0]
  | p + 1, ω, v => by
    let x := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
    let tl := tailFin v
    change dRToCEFun Ω (Ω.iota x (Ω.dR ω)) tl =
      A.add (ceLieDerivFun act x (dRToCE Ω (p + 1) ω) tl) (A.neg (ceDiffFun act (ceIota x (dRToCE Ω (p + 1) ω)) tl))
    rw [Ω.cartan_succ, dRToCEFun_add_form, dRToCEFun_neg_form,
        dRToCE_lieDeriv Ω x ω tl, dRToCE_dR Ω (Ω.iota x ω) tl]
    rfl

private theorem part3_rel_de_rham (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R)
    (act : LieActionOnAlg R g A) (Ω : RelDeRhamComplex act) :
    ∃ (Φ : ∀ p : Nat, Ω.Form p → AltForm R g A p),
      (∀ (p : Nat) (ω : Ω.Form p) (v : Fin p → g.Carrier),
        (Φ p ω).toFun v = dRToCEFun Ω ω v) ∧
      (∀ (p : Nat) (ω : Ω.Form p) (v : Fin (p + 1) → g.Carrier),
        (Φ (p + 1) (Ω.dR ω)).toFun v = ceDiffFun act (Φ p ω) v) ∧
      ((∀ p : Nat,
          (∀ ω1 ω2 : Ω.Form p, Φ p ω1 = Φ p ω2 → ω1 = ω2) ∧
          (∀ α : AltForm R g A p, ∃ ω : Ω.Form p, Φ p ω = α)) →
        ∀ p : Nat,
          ∃ (Hiso : DRCohom Ω p → CECohom act p),
            (∀ (z : { ω : Ω.Form p // IsDRCocycle Ω ω }) (hz : IsCECocycle act (Φ p z.val)),
              Hiso (mkDRCohom Ω z) = mkCECohom act ⟨Φ p z.val, hz⟩) ∧
            (∀ a b : DRCohom Ω p, Hiso a = Hiso b → a = b) ∧
            (∀ b : CECohom act p, ∃ a : DRCohom Ω p, Hiso a = b)) := by
  refine ⟨dRToCE Ω, fun _ _ _ => rfl, fun _ ω v => dRToCE_dR Ω ω v, ?_⟩
  intro hbij p
  have hcoc_map : ∀ z : { ω : Ω.Form p // IsDRCocycle Ω ω }, IsCECocycle act (dRToCE Ω p z.val) := by
    rintro ⟨ω, hω⟩ v
    rw [← dRToCE_dR Ω ω v, hω, dRToCEFun_zero_form]
  let Hiso : DRCohom Ω p → CECohom act p :=
    Quot.lift (fun z => mkCECohom act ⟨dRToCE Ω p z.val, hcoc_map z⟩)
      (fun z1 z2 hrel => by
        cases p with
        | zero =>
          dsimp only [DRCohomRel] at hrel
          apply Quot.sound
          dsimp only [CECohomRel]
          rw [hrel]
        | succ q =>
          rcases hrel with ⟨η, hη⟩
          apply Quot.sound
          refine ⟨dRToCE Ω q η, fun v => ?_⟩
          rw [← dRToCE_dR Ω η v, ← hη, dRToCEFun_add_form, dRToCEFun_neg_form]; rfl)
  have hce_equiv : ∀ z1 z2 : { ω : AltForm R g A p // IsCECocycle act ω },
      mkCECohom act z1 = mkCECohom act z2 → CECohomRel act z1 z2 := by
    intro z1 z2 hEq
    refine quot_eq_of_equiv (r := CECohomRel act) ?_ ?_ ?_ hEq
    · intro a
      cases p with
      | zero => rfl
      | succ q =>
        refine ⟨altZero q, fun v => ?_⟩
        rw [alg_add_right_neg]
        have hzero_d : ∀ {r : Nat} (w : Fin (r + 1) → g.Carrier),
            ceDiffFun act (altZero (R := R) (g := g) (A := A) r) w = A.zero := by
          intro r
          induction r with
          | zero => intro _; exact act_zero_alg act _
          | succ r ihr =>
            intro w
            dsimp only [ceDiffFun, ceLieDerivFun]
            have hiota0 : ceIota (w ⟨0, Nat.zero_lt_succ (r + 1)⟩) (altZero (R := R) (g := g) (A := A) (r + 1)) = altZero r := rfl
            rw [hiota0, ihr, alg_neg_zero]
            change A.add (A.add (act.act (w ⟨0, Nat.zero_lt_succ (r + 1)⟩) A.zero) (A.neg (finSumAlg A (fun _ => A.zero)))) A.zero = A.zero
            rw [act_zero_alg, finSumAlg_zero, alg_neg_zero, A.zero_add, A.zero_add]
        exact (hzero_d v).symm
    · intro a b hab
      cases p with
      | zero => exact hab.symm
      | succ q =>
        rcases hab with ⟨η, hη⟩
        refine ⟨altNeg η, fun v => ?_⟩
        rw [ceDiffFun_neg_form, ← hη v, alg_neg_add, alg_neg_neg, A.add_comm]
    · intro a b c hab hbc
      cases p with
      | zero => exact hab.trans hbc
      | succ q =>
        rcases hab with ⟨η1, h1⟩
        rcases hbc with ⟨η2, h2⟩
        refine ⟨altAdd η1 η2, fun v => ?_⟩
        rw [ceDiffFun_add_form, ← h1 v, ← h2 v, A.add_assoc, ← A.add_assoc (A.neg (b.val.toFun v)),
            A.add_left_neg, A.zero_add]
  have hH_inj : ∀ a b : DRCohom Ω p, Hiso a = Hiso b → a = b := by
    intro a b hEq
    induction a using Quot.ind with
    | _ z1 =>
      induction b using Quot.ind with
      | _ z2 =>
        have hrel := hce_equiv _ _ hEq
        cases p with
        | zero =>
          dsimp only [CECohomRel] at hrel
          have hform : dRToCE Ω 0 z1.val = dRToCE Ω 0 z2.val := altForm_ext (fun v => congrFun hrel v)
          have hval : z1.val = z2.val := (hbij 0).1 z1.val z2.val hform
          apply Quot.sound
          exact hval
        | succ q =>
          rcases hrel with ⟨η, hη⟩
          rcases (hbij q).2 η with ⟨ωη, hωη⟩
          apply Quot.sound
          refine ⟨ωη, ?_⟩
          apply (hbij (q + 1)).1
          apply altForm_ext; intro v
          dsimp only [dRToCE]
          rw [dRToCEFun_add_form, dRToCEFun_neg_form, dRToCE_dR Ω ωη v, hωη]
          exact hη v
  have hH_surj : ∀ b : CECohom act p, ∃ a : DRCohom Ω p, Hiso a = b := by
    intro b
    induction b using Quot.ind with
    | _ z =>
      rcases (hbij p).2 z.val with ⟨ω, hω⟩
      have hω_coc : IsDRCocycle Ω ω := by
        apply (hbij (p + 1)).1
        apply altForm_ext; intro v
        dsimp only [dRToCE]
        rw [dRToCE_dR Ω ω v, hω, dRToCEFun_zero_form]
        exact z.property v
      refine ⟨mkDRCohom Ω ⟨ω, hω_coc⟩, ?_⟩
      change mkCECohom act ⟨dRToCE Ω p ω, _⟩ = mkCECohom act z
      have hz_eq : (⟨dRToCE Ω p ω, hcoc_map ⟨ω, hω_coc⟩⟩ : { α : AltForm R g A p // IsCECocycle act α }) = z := by
        cases z with | mk zv zp =>
        congr
      rw [hz_eq]
  refine ⟨Hiso, ?_, hH_inj, hH_surj⟩
  · intro z hz
    rfl

/-! ## Section 4: Concrete Non-Abelian Witness (`Aff_1` on `Z[x, x^{-1}, y]`) (Part 4) -/

private def natSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

private theorem natSum_congr : ∀ (n : Nat) (f g : Nat → Int),
    (∀ k, k < n → f k = g k) → natSum n f = natSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp only [natSum]
    rw [natSum_congr n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem natSum_zero : ∀ (n : Nat), natSum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by dsimp only [natSum]; rw [natSum_zero n]; omega

private theorem natSum_add : ∀ (n : Nat) (f g : Nat → Int),
    natSum n (fun k => f k + g k) = natSum n f + natSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by dsimp only [natSum]; rw [natSum_add n f g]; omega

private theorem natSum_mul_left : ∀ (n : Nat) (c : Int) (f : Nat → Int),
    natSum n (fun k => c * f k) = c * natSum n f
  | 0, c, _ => by dsimp only [natSum]; rw [Int.mul_zero]
  | n + 1, c, f => by dsimp only [natSum]; rw [natSum_mul_left n c f, Int.mul_add]

private theorem natSum_mul_right : ∀ (n : Nat) (f : Nat → Int) (c : Int),
    natSum n (fun k => f k * c) = natSum n f * c
  | 0, _, c => by dsimp only [natSum]; rw [Int.zero_mul]
  | n + 1, f, c => by dsimp only [natSum]; rw [natSum_mul_right n f c, Int.add_mul]

private theorem natSum_succ_shift : ∀ (n : Nat) (f : Nat → Int),
    natSum (n + 1) f = f 0 + natSum n (fun k => f (k + 1))
  | 0, f => by dsimp only [natSum]; omega
  | n + 1, f => by
    change natSum (n + 1) f + f (n + 1) = f 0 + (natSum n (fun k => f (k + 1)) + f (n + 1))
    rw [natSum_succ_shift n f]
    omega

private theorem natSum_rev : ∀ (j : Nat) (f : Nat → Int),
    natSum (j + 1) (fun t => f (j - t)) = natSum (j + 1) f
  | 0, _ => rfl
  | j + 1, f => by
    change natSum (j + 1) (fun t => f (j + 1 - t)) + f (j + 1 - (j + 1)) = natSum (j + 2) f
    have hsub : (j + 1) - (j + 1) = 0 := Nat.sub_self (j + 1)
    rw [hsub]
    have hcongr : natSum (j + 1) (fun t => f (j + 1 - t)) = natSum (j + 1) (fun t => f ((j - t) + 1)) := by
      apply natSum_congr
      intro t ht
      have h1 : j + 1 - t = (j - t) + 1 := by omega
      rw [h1]
    rw [hcongr, natSum_rev j (fun u => f (u + 1)), natSum_succ_shift (j + 1) f]
    omega

private theorem natSum_triangle : ∀ (j : Nat) (F : Nat → Nat → Nat → Int),
    natSum (j + 1) (fun j1 => natSum (j - j1 + 1) (fun j2 => F j1 j2 (j - j1 - j2))) =
    natSum (j + 1) (fun a => natSum (a + 1) (fun j1 => F j1 (a - j1) (j - a)))
  | 0, _ => rfl
  | j + 1, F => by
    have hL : natSum (j + 2) (fun j1 => natSum (j + 1 - j1 + 1) (fun j2 => F j1 j2 (j + 1 - j1 - j2))) =
        natSum (j + 1) (fun j1 => natSum (j - j1 + 1) (fun j2 => F j1 j2 ((j - j1 - j2) + 1))) +
        natSum (j + 1) (fun j1 => F j1 (j + 1 - j1) 0) + F (j + 1) 0 0 := by
      change natSum (j + 1) (fun j1 => natSum (j + 1 - j1 + 1) (fun j2 => F j1 j2 (j + 1 - j1 - j2))) +
        natSum (j + 1 - (j + 1) + 1) (fun j2 => F (j + 1) j2 (j + 1 - (j + 1) - j2)) = _
      have hlast : natSum (j + 1 - (j + 1) + 1) (fun j2 => F (j + 1) j2 (j + 1 - (j + 1) - j2)) = F (j + 1) 0 0 := by
        have h1 : j + 1 - (j + 1) = 0 := Nat.sub_self (j + 1)
        rw [h1]
        change (0 + F (j + 1) 0 (0 - 0)) = F (j + 1) 0 0
        exact Int.zero_add _
      rw [hlast]
      have hsplit : natSum (j + 1) (fun j1 => natSum (j + 1 - j1 + 1) (fun j2 => F j1 j2 (j + 1 - j1 - j2))) =
          natSum (j + 1) (fun j1 => natSum (j - j1 + 1) (fun j2 => F j1 j2 ((j - j1 - j2) + 1)) + F j1 (j + 1 - j1) 0) := by
        apply natSum_congr
        intro j1 hj1
        have hlen : j + 1 - j1 = (j - j1) + 1 := by omega
        rw [hlen]
        change natSum (j - j1 + 1) (fun j2 => F j1 j2 (j - j1 + 1 - j2)) + F j1 (j - j1 + 1) (j - j1 + 1 - (j - j1 + 1)) = _
        have h0 : j - j1 + 1 - (j - j1 + 1) = 0 := Nat.sub_self _
        rw [h0]
        congr 1
        apply natSum_congr
        intro j2 hj2
        have h2 : j - j1 + 1 - j2 = (j - j1 - j2) + 1 := by omega
        rw [h2]
      rw [hsplit, natSum_add]
    rw [hL]
    have hih := natSum_triangle j (fun a b c => F a b (c + 1))
    rw [hih]
    have h1 : natSum (j + 1) (fun a => natSum (a + 1) (fun j1 => F j1 (a - j1) (j - a + 1))) =
        natSum (j + 1) (fun a => natSum (a + 1) (fun j1 => F j1 (a - j1) (j + 1 - a))) := by
      apply natSum_congr
      intro a ha
      apply natSum_congr
      intro j1 _
      have hsub : j - a + 1 = j + 1 - a := by omega
      rw [hsub]
    rw [h1]
    change _ = natSum (j + 1) (fun a => natSum (a + 1) (fun j1 => F j1 (a - j1) (j + 1 - a))) +
      (natSum (j + 1) (fun j1 => F j1 (j + 1 - j1) (j + 1 - (j + 1))) + F (j + 1) (j + 1 - (j + 1)) (j + 1 - (j + 1)))
    have h2 : j + 1 - (j + 1) = 0 := Nat.sub_self (j + 1)
    rw [h2]
    omega

private def symIntSum : Nat → (Int → Int) → Int
  | 0, f => f 0
  | B + 1, f => symIntSum B f + f ((B + 1 : Nat) : Int) + f (-((B + 1 : Nat) : Int))

private theorem symIntSum_congr : ∀ (B : Nat) (f g : Int → Int),
    (∀ k : Int, f k = g k) → symIntSum B f = symIntSum B g
  | 0, f, g, h => h 0
  | B + 1, f, g, h => by
    dsimp only [symIntSum]
    rw [symIntSum_congr B f g h, h _, h _]

private theorem symIntSum_zero : ∀ (B : Nat), symIntSum B (fun _ => 0) = 0
  | 0 => rfl
  | B + 1 => by dsimp only [symIntSum]; rw [symIntSum_zero B]; omega

private theorem symIntSum_add : ∀ (B : Nat) (f g : Int → Int),
    symIntSum B (fun k => f k + g k) = symIntSum B f + symIntSum B g
  | 0, _, _ => rfl
  | B + 1, f, g => by dsimp only [symIntSum]; rw [symIntSum_add B f g]; omega

private theorem symIntSum_mul_left : ∀ (B : Nat) (c : Int) (f : Int → Int),
    symIntSum B (fun k => c * f k) = c * symIntSum B f
  | 0, _, _ => rfl
  | B + 1, c, f => by
    dsimp only [symIntSum]
    rw [symIntSum_mul_left B c f, Int.mul_add, Int.mul_add]

private theorem symIntSum_mul_right : ∀ (B : Nat) (f : Int → Int) (c : Int),
    symIntSum B (fun k => f k * c) = symIntSum B f * c
  | 0, _, _ => rfl
  | B + 1, f, c => by
    dsimp only [symIntSum]
    rw [symIntSum_mul_right B f c, Int.add_mul, Int.add_mul]

private theorem symIntSum_swap : ∀ (B1 B2 : Nat) (f : Int → Int → Int),
    symIntSum B1 (fun k1 => symIntSum B2 (fun k2 => f k1 k2)) =
    symIntSum B2 (fun k2 => symIntSum B1 (fun k1 => f k1 k2))
  | 0, _, _ => rfl
  | B1 + 1, B2, f => by
    dsimp only [symIntSum]
    rw [symIntSum_swap B1 B2 f, ← symIntSum_add, ← symIntSum_add]

private theorem symIntSum_natSum_swap : ∀ (B n : Nat) (f : Int → Nat → Int),
    symIntSum B (fun k => natSum n (fun t => f k t)) =
    natSum n (fun t => symIntSum B (fun k => f k t))
  | _, 0, _ => by dsimp only [natSum]; exact symIntSum_zero _
  | B, n + 1, f => by
    dsimp only [natSum]
    rw [symIntSum_add, symIntSum_natSum_swap B n f]

private theorem symIntSum_neg : ∀ (B : Nat) (f : Int → Int),
    symIntSum B (fun k => f (-k)) = symIntSum B f
  | 0, f => by dsimp only [symIntSum]; rfl
  | B + 1, f => by
    dsimp only [symIntSum]
    rw [symIntSum_neg B f, Int.neg_neg]
    omega

private theorem symIntSum_extend : ∀ (B d : Nat) (f : Int → Int),
    (∀ k : Int, (B : Int) ≤ k.natAbs → f k = 0) →
    symIntSum (B + d) f = symIntSum B f
  | _, 0, _, _ => rfl
  | B, d + 1, f, h => by
    have hstep : B + (d + 1) = (B + d) + 1 := Nat.add_assoc B d 1
    rw [hstep]; dsimp only [symIntSum]
    rw [symIntSum_extend B d f h, h _ (by omega), h _ (by omega)]
    omega

private theorem symIntSum_eq_of_support {B1 B2 : Nat} {f : Int → Int}
    (h1 : ∀ k : Int, (B1 : Int) ≤ k.natAbs → f k = 0)
    (h2 : ∀ k : Int, (B2 : Int) ≤ k.natAbs → f k = 0) :
    symIntSum B1 f = symIntSum B2 f := by
  have h1' : symIntSum (B1 + B2) f = symIntSum B1 f := symIntSum_extend B1 B2 f h1
  have h2' : symIntSum (B2 + B1) f = symIntSum B2 f := symIntSum_extend B2 B1 f h2
  rw [Nat.add_comm] at h2'
  exact h1'.symm.trans h2'

private theorem symIntSum_shift_pos1 : ∀ (B : Nat) (f : Int → Int),
    symIntSum B (fun k => f (k + 1)) - symIntSum B f =
      f (((B + 1 : Nat) : Int)) - f (-((B : Nat) : Int))
  | 0, _ => rfl
  | B + 1, f => by
    dsimp only [symIntSum]
    have hih := symIntSum_shift_pos1 B f
    have h1 : (((B + 1 : Nat) : Int) + 1) = (((B + 1) + 1 : Nat) : Int) := by omega
    have h2 : (-((B + 1 : Nat) : Int) + 1) = -((B : Nat) : Int) := by omega
    rw [h1, h2]
    omega

private theorem symIntSum_shift_step_pos {B : Nat} {f : Int → Int}
    (hf : ∀ k : Int, (B : Int) ≤ k.natAbs → f k = 0) :
    symIntSum (B + 1) (fun k => f (k + 1)) = symIntSum B f := by
  have h1 := symIntSum_shift_pos1 (B + 1) f
  have hz1 : f (((B + 1 + 1 : Nat) : Int)) = 0 := hf _ (by omega)
  have hz2 : f (-((B + 1 : Nat) : Int)) = 0 := hf _ (by omega)
  have hext : symIntSum (B + 1) f = symIntSum B f := symIntSum_extend B 1 f hf
  rw [hz1, hz2, hext] at h1
  exact Int.sub_eq_zero.mp (h1.trans (Int.sub_self 0))

private theorem symIntSum_shift_step_neg {B : Nat} {f : Int → Int}
    (hf : ∀ k : Int, (B : Int) ≤ k.natAbs → f k = 0) :
    symIntSum (B + 1) (fun k => f (k - 1)) = symIntSum B f := by
  have hneg : symIntSum (B + 1) (fun k => f (k - 1)) =
      symIntSum (B + 1) (fun k => f (-(k + 1))) := by
    rw [← symIntSum_neg (B + 1) (fun k => f (k - 1))]
    apply symIntSum_congr; intro k; congr 1; omega
  rw [hneg]
  have hfn : ∀ k : Int, (B : Int) ≤ k.natAbs → f (-k) = 0 := fun k hk => hf (-k) (by omega)
  rw [symIntSum_shift_step_pos hfn, symIntSum_neg]

private theorem symIntSum_shift_nat_pos : ∀ (n B : Nat) (f : Int → Int),
    (∀ k : Int, (B : Int) ≤ k.natAbs → f k = 0) →
    symIntSum (B + n) (fun k => f (k + (n : Int))) = symIntSum B f
  | 0, B, f, _ => by
    apply symIntSum_congr; intro k; congr 1; omega
  | n + 1, B, f, hf => by
    have h1 : B + (n + 1) = (B + n) + 1 := Nat.add_assoc B n 1
    rw [h1]
    have hcongr : symIntSum ((B + n) + 1) (fun k => f (k + ((n + 1 : Nat) : Int))) =
        symIntSum ((B + n) + 1) (fun k => f ((k + 1) + (n : Int))) := by
      apply symIntSum_congr; intro k; congr 1; omega
    rw [hcongr]
    have hsupp : ∀ k : Int, ((B + n : Nat) : Int) ≤ k.natAbs → f (k + (n : Int)) = 0 :=
      fun k hk => hf (k + (n : Int)) (by omega)
    rw [symIntSum_shift_step_pos (f := fun k => f (k + (n : Int))) hsupp]
    exact symIntSum_shift_nat_pos n B f hf

private theorem symIntSum_shift_int {B : Nat} (s : Int) {f : Int → Int}
    (hf : ∀ k : Int, (B : Int) ≤ k.natAbs → f k = 0) :
    symIntSum (B + s.natAbs) (fun k => f (k + s)) = symIntSum B f := by
  cases s with
  | ofNat n =>
    exact symIntSum_shift_nat_pos n B f hf
  | negSucc n =>
    have hneg : symIntSum (B + (Int.negSucc n).natAbs) (fun k => f (k + Int.negSucc n)) =
        symIntSum (B + (n + 1)) (fun k => f (-(k + ((n + 1 : Nat) : Int)))) := by
      rw [← symIntSum_neg]
      apply symIntSum_congr; intro k; congr 1; omega
    rw [hneg]
    have hfn : ∀ k : Int, (B : Int) ≤ k.natAbs → f (-k) = 0 := fun k hk => hf (-k) (by omega)
    rw [symIntSum_shift_nat_pos (n + 1) B (fun k => f (-k)) hfn, symIntSum_neg]

private theorem symIntSum_sub_int {B : Nat} (s : Int) {f : Int → Int}
    (hf : ∀ k : Int, (B : Int) ≤ k.natAbs → f k = 0) :
    symIntSum (B + s.natAbs) (fun k => f (s - k)) = symIntSum B f := by
  rw [← symIntSum_neg]
  have hcongr : symIntSum (B + s.natAbs) (fun k => f (s - -k)) =
      symIntSum (B + s.natAbs) (fun k => f (k + s)) := by
    apply symIntSum_congr; intro k; congr 1; omega
  rw [hcongr]
  exact symIntSum_shift_int s hf

private theorem symIntSum_delta : ∀ (B : Nat) (v : Int),
    symIntSum B (fun k => if k == 0 then v else 0) = v
  | 0, _ => rfl
  | B + 1, v => by
    dsimp only [symIntSum]
    rw [symIntSum_delta B v]
    have h1 : (((B + 1 : Nat) : Int) == 0) = false := by
      cases hb : (((B + 1 : Nat) : Int) == 0)
      · rfl
      · have := beq_iff_eq.mp hb; omega
    have h2 : (-((B + 1 : Nat) : Int) == 0) = false := by
      cases hb : (-((B + 1 : Nat) : Int) == 0)
      · rfl
      · have := beq_iff_eq.mp hb; omega
    rw [h1, h2]
    change v + 0 + 0 = v; omega

private def aff1Zero : Aff1Poly where
  coeff := fun _ _ => 0
  xBound := 0
  yBound := 0
  zero_outside := fun _ _ _ => rfl

private def aff1One : Aff1Poly where
  coeff := fun i j => if i == 0 && j == 0 then 1 else 0
  xBound := 1
  yBound := 1
  zero_outside := fun i j h => by
    cases h with
    | inl hx =>
      have hi : (i == 0) = false := by
        cases hi0 : (i == 0)
        · rfl
        · have : i = 0 := beq_iff_eq.mp hi0; omega
      rw [hi]; rfl
    | inr hy =>
      have hj : (j == 0) = false := by
        cases hj0 : (j == 0)
        · rfl
        · have : j = 0 := beq_iff_eq.mp hj0; omega
      rw [hj, Bool.and_false]; rfl

private def aff1Add (p q : Aff1Poly) : Aff1Poly where
  coeff := fun i j => p.coeff i j + q.coeff i j
  xBound := max p.xBound q.xBound
  yBound := max p.yBound q.yBound
  zero_outside := fun i j h => by
    have hp : p.coeff i j = 0 := p.zero_outside i j (by omega)
    have hq : q.coeff i j = 0 := q.zero_outside i j (by omega)
    rw [hp, hq]; omega

private def aff1Neg (p : Aff1Poly) : Aff1Poly where
  coeff := fun i j => -p.coeff i j
  xBound := p.xBound
  yBound := p.yBound
  zero_outside := fun i j h => by rw [p.zero_outside i j h]; rfl

private def aff1Smul (r : Int) (p : Aff1Poly) : Aff1Poly where
  coeff := fun i j => r * p.coeff i j
  xBound := p.xBound
  yBound := p.yBound
  zero_outside := fun i j h => by rw [p.zero_outside i j h, Int.mul_zero]

private def aff1Mul (p q : Aff1Poly) : Aff1Poly where
  coeff := fun i j =>
    symIntSum p.xBound (fun k1 => natSum (j + 1) (fun j1 => p.coeff k1 j1 * q.coeff (i - k1) (j - j1)))
  xBound := p.xBound + q.xBound
  yBound := p.yBound + q.yBound
  zero_outside := fun i j h => by
    have hzero : ∀ k1 : Int, natSum (j + 1) (fun j1 => p.coeff k1 j1 * q.coeff (i - k1) (j - j1)) = 0 := by
      intro k1
      rw [← natSum_zero (j + 1)]
      apply natSum_congr
      intro j1 hj1
      cases h with
      | inl hx =>
        by_cases hk : (p.xBound : Int) ≤ k1.natAbs
        · rw [p.zero_outside k1 j1 (Or.inl hk), Int.zero_mul]
        · rw [q.zero_outside (i - k1) (j - j1) (Or.inl (by omega)), Int.mul_zero]
      | inr hy =>
        by_cases hj : p.yBound ≤ j1
        · rw [p.zero_outside k1 j1 (Or.inr hj), Int.zero_mul]
        · rw [q.zero_outside (i - k1) (j - j1) (Or.inr (by omega)), Int.mul_zero]
    rw [symIntSum_congr p.xBound _ (fun _ => 0) hzero, symIntSum_zero]

private theorem aff1Mul_coeff_congr {p1 p2 q1 q2 : Aff1Poly}
    (hp : Aff1PolyEq p1 p2) (hq : Aff1PolyEq q1 q2) :
    Aff1PolyEq (aff1Mul p1 q1) (aff1Mul p2 q2) := by
  intro i j
  dsimp only [aff1Mul]
  have h1 : ∀ k1 : Int,
      natSum (j + 1) (fun j1 => p1.coeff k1 j1 * q1.coeff (i - k1) (j - j1)) =
      natSum (j + 1) (fun j1 => p2.coeff k1 j1 * q2.coeff (i - k1) (j - j1)) := by
    intro k1; apply natSum_congr; intro j1 _; rw [hp k1 j1, hq (i - k1) (j - j1)]
  rw [symIntSum_congr p1.xBound _ _ h1]
  apply symIntSum_eq_of_support
  · intro k1 hk1
    rw [← natSum_zero (j + 1)]; apply natSum_congr; intro j1 _
    rw [← hp k1 j1, p1.zero_outside k1 j1 (Or.inl hk1), Int.zero_mul]
  · intro k1 hk1
    rw [← natSum_zero (j + 1)]; apply natSum_congr; intro j1 _
    rw [p2.zero_outside k1 j1 (Or.inl hk1), Int.zero_mul]

private theorem aff1Mul_comm_poly (p q : Aff1Poly) : Aff1PolyEq (aff1Mul p q) (aff1Mul q p) := by
  intro i j
  dsimp only [aff1Mul]
  let F : Int → Int := fun k1 => natSum (j + 1) (fun j1 => p.coeff k1 j1 * q.coeff (i - k1) (j - j1))
  have hFp : ∀ k : Int, (p.xBound : Int) ≤ k.natAbs → F k = 0 := by
    intro k hk; dsimp only [F]; rw [← natSum_zero (j + 1)]; apply natSum_congr; intro j1 _
    rw [p.zero_outside k j1 (Or.inl hk), Int.zero_mul]
  have hsub := symIntSum_sub_int i hFp
  rw [← hsub]
  have hcongr : symIntSum (p.xBound + i.natAbs) (fun k => F (i - k)) =
      symIntSum (p.xBound + i.natAbs) (fun k => natSum (j + 1) (fun j1 => q.coeff k j1 * p.coeff (i - k) (j - j1))) := by
    apply symIntSum_congr; intro k
    dsimp only [F]
    rw [← natSum_rev j (fun j1 => q.coeff k j1 * p.coeff (i - k) (j - j1))]
    apply natSum_congr; intro j1 hj1
    have hi : i - (i - k) = k := by omega
    have hj : j - (j - j1) = j1 := by omega
    rw [hi, hj, Int.mul_comm]
  rw [hcongr]
  apply symIntSum_eq_of_support
  · intro k hk
    rw [← natSum_zero (j + 1)]; apply natSum_congr; intro j1 _
    rw [p.zero_outside (i - k) (j - j1) (Or.inl (by omega)), Int.mul_zero]
  · intro k hk
    rw [← natSum_zero (j + 1)]; apply natSum_congr; intro j1 _
    rw [q.zero_outside k j1 (Or.inl hk), Int.zero_mul]

private theorem aff1Mul_one_poly (p : Aff1Poly) : Aff1PolyEq (aff1Mul aff1One p) p := by
  intro i j
  dsimp only [aff1Mul, aff1One]
  have h1 : ∀ k1 : Int,
      natSum (j + 1) (fun j1 => (if k1 == 0 && j1 == 0 then 1 else 0) * p.coeff (i - k1) (j - j1)) =
      if k1 == 0 then p.coeff i j else 0 := by
    intro k1
    rw [natSum_succ_shift j]
    have hrest : natSum j (fun t => (if k1 == 0 && (t + 1) == 0 then 1 else 0) * p.coeff (i - k1) (j - (t + 1))) = 0 := by
      refine (natSum_congr j _ (fun _ => 0) (fun t _ => ?_)).trans (natSum_zero j)
      have hne : ((t + 1) == 0) = false := rfl
      rw [hne, Bool.and_false]; exact Int.zero_mul _
    rw [hrest, Int.add_zero]
    cases hk : (k1 == 0)
    · exact Int.zero_mul _
    · have hk0 : k1 = 0 := beq_iff_eq.mp hk
      subst hk0
      have hi0 : i - 0 = i := Int.sub_zero i
      have hj0 : j - 0 = j := Nat.sub_zero j
      rw [hi0, hj0]; exact Int.one_mul _
  rw [symIntSum_congr 1 _ _ h1, symIntSum_delta 1]

private theorem aff1Mul_left_distrib_poly (p q r : Aff1Poly) :
    Aff1PolyEq (aff1Mul p (aff1Add q r)) (aff1Add (aff1Mul p q) (aff1Mul p r)) := by
  intro i j
  dsimp only [aff1Mul, aff1Add]
  rw [← symIntSum_add]
  apply symIntSum_congr; intro k1
  rw [← natSum_add]
  apply natSum_congr; intro j1 _
  exact Int.mul_add _ _ _

private theorem aff1Mul_assoc_poly (p q r : Aff1Poly) :
    Aff1PolyEq (aff1Mul (aff1Mul p q) r) (aff1Mul p (aff1Mul q r)) := by
  intro i j
  dsimp only [aff1Mul]
  -- Expand LHS: sum over a (x-deg of p*q) and ja (y-deg of p*q), then inner sum over k1, j1
  have hLHS : symIntSum (p.xBound + q.xBound)
      (fun a => natSum (j + 1) (fun ja =>
        symIntSum p.xBound (fun k1 => natSum (ja + 1) (fun j1 => p.coeff k1 j1 * q.coeff (a - k1) (ja - j1))) *
        r.coeff (i - a) (j - ja))) =
      symIntSum p.xBound (fun k1 =>
        symIntSum (p.xBound + q.xBound) (fun a =>
          natSum (j + 1) (fun ja => natSum (ja + 1) (fun j1 =>
            (p.coeff k1 j1 * q.coeff (a - k1) (ja - j1)) * r.coeff (i - a) (j - ja))))) := by
    rw [symIntSum_swap]
    apply symIntSum_congr; intro a
    rw [symIntSum_natSum_swap]
    apply natSum_congr; intro ja _
    rw [← symIntSum_mul_right]
    apply symIntSum_congr; intro k1
    rw [← natSum_mul_right]
  rw [hLHS]
  -- Expand RHS: sum over k1, j1, then inner sum over k2, j2
  have hRHS : symIntSum p.xBound (fun k1 => natSum (j + 1) (fun j1 =>
        p.coeff k1 j1 * symIntSum q.xBound (fun k2 => natSum (j - j1 + 1) (fun j2 =>
          q.coeff k2 j2 * r.coeff (i - k1 - k2) (j - j1 - j2))))) =
      symIntSum p.xBound (fun k1 =>
        symIntSum q.xBound (fun k2 =>
          natSum (j + 1) (fun j1 => natSum (j - j1 + 1) (fun j2 =>
            p.coeff k1 j1 * (q.coeff k2 j2 * r.coeff (i - k1 - k2) (j - j1 - j2)))))) := by
    apply symIntSum_congr; intro k1
    rw [symIntSum_natSum_swap]
    apply natSum_congr; intro j1 _
    rw [← symIntSum_mul_left]
    apply symIntSum_congr; intro k2
    rw [← natSum_mul_left]
  rw [hRHS]
  apply symIntSum_congr; intro k1
  by_cases hk1 : (p.xBound : Int) ≤ k1.natAbs
  · have hL0 : symIntSum (p.xBound + q.xBound) (fun a => natSum (j + 1) (fun ja => natSum (ja + 1) (fun j1 =>
        (p.coeff k1 j1 * q.coeff (a - k1) (ja - j1)) * r.coeff (i - a) (j - ja)))) = 0 := by
      rw [← symIntSum_zero (p.xBound + q.xBound)]; apply symIntSum_congr; intro a
      rw [← natSum_zero (j + 1)]; apply natSum_congr; intro ja _
      rw [← natSum_zero (ja + 1)]; apply natSum_congr; intro j1 _
      rw [p.zero_outside k1 j1 (Or.inl hk1), Int.zero_mul, Int.zero_mul]
    have hR0 : symIntSum q.xBound (fun k2 => natSum (j + 1) (fun j1 => natSum (j - j1 + 1) (fun j2 =>
        p.coeff k1 j1 * (q.coeff k2 j2 * r.coeff (i - k1 - k2) (j - j1 - j2))))) = 0 := by
      rw [← symIntSum_zero q.xBound]; apply symIntSum_congr; intro k2
      rw [← natSum_zero (j + 1)]; apply natSum_congr; intro j1 _
      rw [← natSum_zero (j - j1 + 1)]; apply natSum_congr; intro j2 _
      rw [p.zero_outside k1 j1 (Or.inl hk1), Int.zero_mul]
    rw [hL0, hR0]
  · -- Now `k1.natAbs < p.xBound`, shift `a = k2 + k1`
    let G : Int → Int := fun k2 =>
      natSum (j + 1) (fun ja => natSum (ja + 1) (fun j1 =>
        (p.coeff k1 j1 * q.coeff k2 (ja - j1)) * r.coeff (i - (k2 + k1)) (j - ja)))
    have hGq : ∀ k2 : Int, (q.xBound : Int) ≤ k2.natAbs → G k2 = 0 := by
      intro k2 hk2; dsimp only [G]
      rw [← natSum_zero (j + 1)]; apply natSum_congr; intro ja _
      rw [← natSum_zero (ja + 1)]; apply natSum_congr; intro j1 _
      rw [q.zero_outside k2 (ja - j1) (Or.inl hk2), Int.mul_zero, Int.zero_mul]
    have hshift := symIntSum_shift_int (-k1) hGq
    have h1 : symIntSum (p.xBound + q.xBound) (fun a =>
        natSum (j + 1) (fun ja => natSum (ja + 1) (fun j1 =>
          (p.coeff k1 j1 * q.coeff (a - k1) (ja - j1)) * r.coeff (i - a) (j - ja)))) =
        symIntSum (q.xBound + (-k1).natAbs) (fun a => G (a + -k1)) := by
      have hcongr : ∀ a : Int,
          natSum (j + 1) (fun ja => natSum (ja + 1) (fun j1 =>
            (p.coeff k1 j1 * q.coeff (a - k1) (ja - j1)) * r.coeff (i - a) (j - ja))) =
          G (a + -k1) := by
        intro a; dsimp only [G]
        apply natSum_congr; intro ja _; apply natSum_congr; intro j1 _
        have ha1 : a - k1 = a + -k1 := by omega
        have ha2 : i - a = i - (a + -k1 + k1) := by omega
        rw [ha1, ha2]
      rw [symIntSum_congr (p.xBound + q.xBound) _ _ hcongr]
      apply symIntSum_eq_of_support
      · intro a ha; exact hGq (a + -k1) (by omega)
      · intro a ha; exact hGq (a + -k1) (by omega)
    rw [h1, hshift]
    apply symIntSum_congr; intro k2
    dsimp only [G]
    rw [natSum_triangle j (fun j1 j2 j3 => p.coeff k1 j1 * (q.coeff k2 j2 * r.coeff (i - k1 - k2) j3))]
    apply natSum_congr; intro ja _; apply natSum_congr; intro j1 _
    have hi2 : i - (k2 + k1) = i - k1 - k2 := by omega
    rw [hi2, Int.mul_assoc]

private theorem aff1PolyEq_refl (p : Aff1Poly) : Aff1PolyEq p p := fun _ _ => rfl
private theorem aff1PolyEq_symm {p q : Aff1Poly} (h : Aff1PolyEq p q) : Aff1PolyEq q p :=
  fun i j => (h i j).symm
private theorem aff1PolyEq_trans {p q r : Aff1Poly} (h1 : Aff1PolyEq p q) (h2 : Aff1PolyEq q r) :
    Aff1PolyEq p r := fun i j => (h1 i j).trans (h2 i j)

private theorem aff1Ring_eq_iff {p q : Aff1Poly} :
    Quot.mk Aff1PolyEq p = Quot.mk Aff1PolyEq q → Aff1PolyEq p q :=
  quot_eq_of_equiv aff1PolyEq_refl (fun _ _ => aff1PolyEq_symm) (fun _ _ _ => aff1PolyEq_trans)

private def aff1RingAdd : Aff1Ring → Aff1Ring → Aff1Ring :=
  Quot.lift (fun p => Quot.lift (fun q => Quot.mk Aff1PolyEq (aff1Add p q))
      (fun _ _ h => Quot.sound (fun i j => by dsimp only [aff1Add]; rw [h i j])))
    (fun p1 p2 h => by
      funext y; induction y using Quot.ind with
      | _ q => exact Quot.sound (fun i j => by dsimp only [aff1Add]; rw [h i j]))

private def aff1RingNeg : Aff1Ring → Aff1Ring :=
  Quot.lift (fun p => Quot.mk Aff1PolyEq (aff1Neg p))
    (fun _ _ h => Quot.sound (fun i j => by dsimp only [aff1Neg]; rw [h i j]))

private def aff1RingSmul (r : Int) : Aff1Ring → Aff1Ring :=
  Quot.lift (fun p => Quot.mk Aff1PolyEq (aff1Smul r p))
    (fun _ _ h => Quot.sound (fun i j => by dsimp only [aff1Smul]; rw [h i j]))

private def aff1RingMul : Aff1Ring → Aff1Ring → Aff1Ring :=
  Quot.lift (fun p => Quot.lift (fun q => Quot.mk Aff1PolyEq (aff1Mul p q))
      (fun _ _ h => Quot.sound (aff1Mul_coeff_congr (aff1PolyEq_refl p) h)))
    (fun p1 p2 h => by
      funext y; induction y using Quot.ind with
      | _ q => exact Quot.sound (aff1Mul_coeff_congr h (aff1PolyEq_refl q)))

private def aff1AlgData : CommAlgData intCommRing where
  Carrier := Aff1Ring
  zero := Quot.mk Aff1PolyEq aff1Zero
  one := Quot.mk Aff1PolyEq aff1One
  add := aff1RingAdd
  neg := aff1RingNeg
  mul := aff1RingMul
  smul := aff1RingSmul
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact Quot.sound (fun i j => Int.add_assoc _ _ _)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    exact Quot.sound (fun i j => Int.add_comm _ _)
  zero_add := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.zero_add _)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.add_left_neg _)
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact Quot.sound (aff1Mul_assoc_poly p q r)
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    exact Quot.sound (aff1Mul_comm_poly p q)
  one_mul := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (aff1Mul_one_poly p)
  left_distrib := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact Quot.sound (aff1Mul_left_distrib_poly p q r)
  smul_add := fun r a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    exact Quot.sound (fun i j => Int.mul_add r _ _)
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.add_mul r s _)
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.mul_assoc r s _)
  one_smul := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.one_mul _)
  smul_mul_assoc := fun r a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    apply Quot.sound; intro i j
    dsimp only [aff1Mul, aff1Smul]
    let r' : Int := r
    change r' * symIntSum p.xBound (fun k1 => natSum (j + 1) (fun j1 => p.coeff k1 j1 * q.coeff (i - k1) (j - j1))) =
      symIntSum p.xBound (fun k1 => natSum (j + 1) (fun j1 => (r' * p.coeff k1 j1) * q.coeff (i - k1) (j - j1)))
    rw [← symIntSum_mul_left]
    apply symIntSum_congr; intro k1
    rw [← natSum_mul_left]
    apply natSum_congr; intro j1 _
    exact (Int.mul_assoc r' _ _).symm

private def aff1OpH : aff1AlgData.Carrier → aff1AlgData.Carrier :=
  Quot.lift (fun p => Quot.mk Aff1PolyEq (aff1DerivH p))
    (fun _ _ h => Quot.sound (fun i j => by dsimp only [aff1DerivH]; rw [h i j]))

private def aff1OpE : aff1AlgData.Carrier → aff1AlgData.Carrier :=
  Quot.lift (fun p => Quot.mk Aff1PolyEq (aff1DerivE p))
    (fun _ _ h => Quot.sound (fun i j => by dsimp only [aff1DerivE]; rw [h (i - 1) (j + 1)]))

private theorem aff1DerivH_leibniz (p q : Aff1Poly) :
    Aff1PolyEq (aff1DerivH (aff1Mul p q))
      (aff1Add (aff1Mul (aff1DerivH p) q) (aff1Mul p (aff1DerivH q))) := by
  intro i j
  dsimp only [aff1DerivH, aff1Mul, aff1Add]
  rw [← symIntSum_mul_left, ← symIntSum_add]
  apply symIntSum_congr; intro k1
  rw [← natSum_mul_left, ← natSum_add]
  apply natSum_congr; intro j1 _
  have hi : i * (p.coeff k1 j1 * q.coeff (i - k1) (j - j1)) =
      (k1 + (i - k1)) * (p.coeff k1 j1 * q.coeff (i - k1) (j - j1)) := by
    congr 1; omega
  rw [hi, Int.add_mul, Int.mul_assoc, Int.mul_left_comm (i - k1)]

private theorem aff1DerivE_leibniz (p q : Aff1Poly) :
    Aff1PolyEq (aff1DerivE (aff1Mul p q))
      (aff1Add (aff1Mul (aff1DerivE p) q) (aff1Mul p (aff1DerivE q))) := by
  intro i j
  dsimp only [aff1DerivE, aff1Mul, aff1Add]
  rw [← symIntSum_mul_left]
  have hsplit : symIntSum p.xBound (fun k1 => ((j + 1 : Nat) : Int) *
      natSum (j + 2) (fun j1 => p.coeff k1 j1 * q.coeff (i - 1 - k1) (j + 1 - j1))) =
      symIntSum p.xBound (fun k1 => natSum (j + 1) (fun t =>
        ((t + 1 : Nat) : Int) * p.coeff k1 (t + 1) * q.coeff (i - 1 - k1) (j - t))) +
      symIntSum p.xBound (fun k1 => natSum (j + 1) (fun j1 =>
        p.coeff k1 j1 * (((j - j1 + 1 : Nat) : Int) * q.coeff (i - k1 - 1) (j - j1 + 1)))) := by
    rw [← symIntSum_add]
    apply symIntSum_congr; intro k1
    rw [← natSum_mul_left]
    have hsplit_inner : natSum (j + 2) (fun j1 => ((j + 1 : Nat) : Int) * (p.coeff k1 j1 * q.coeff (i - 1 - k1) (j + 1 - j1))) =
        natSum (j + 2) (fun j1 => ((j1 : Int) * p.coeff k1 j1) * q.coeff (i - 1 - k1) (j + 1 - j1)) +
        natSum (j + 2) (fun j1 => p.coeff k1 j1 * (((j + 1 - j1 : Nat) : Int) * q.coeff (i - 1 - k1) (j + 1 - j1))) := by
      rw [← natSum_add]
      apply natSum_congr; intro j1 hj1
      have hj : ((j + 1 : Nat) : Int) = (j1 : Int) + ((j + 1 - j1 : Nat) : Int) := by omega
      rw [hj, Int.add_mul, Int.mul_assoc, Int.mul_left_comm ((j + 1 - j1 : Nat) : Int)]
    rw [hsplit_inner]
    congr 1
    · rw [natSum_succ_shift (j + 1)]
      have h0 : ((0 : Nat) : Int) * p.coeff k1 0 * q.coeff (i - 1 - k1) (j + 1 - 0) = 0 := by
        change 0 * p.coeff k1 0 * _ = 0; rw [Int.zero_mul, Int.zero_mul]
      rw [h0, Int.zero_add]
      apply natSum_congr; intro t _
      have hs : j + 1 - (t + 1) = j - t := by omega
      rw [hs]
    · change natSum (j + 1) (fun j1 => p.coeff k1 j1 * (((j + 1 - j1 : Nat) : Int) * q.coeff (i - 1 - k1) (j + 1 - j1))) +
        p.coeff k1 (j + 1) * (((j + 1 - (j + 1) : Nat) : Int) * q.coeff (i - 1 - k1) (j + 1 - (j + 1))) = _
      have hlast : j + 1 - (j + 1) = 0 := Nat.sub_self (j + 1)
      rw [hlast]
      have h0 : p.coeff k1 (j + 1) * (((0 : Nat) : Int) * q.coeff (i - 1 - k1) 0) = 0 := by
        change p.coeff k1 (j + 1) * (0 * _) = 0; rw [Int.zero_mul, Int.mul_zero]
      rw [h0, Int.add_zero]
      apply natSum_congr; intro j1 hj1
      have hi1 : i - 1 - k1 = i - k1 - 1 := by omega
      have hj1' : j + 1 - j1 = j - j1 + 1 := by omega
      rw [hi1, hj1']
  rw [hsplit]
  congr 1
  -- Shift `k1' = k1 + 1` in the first sum!
  let F : Int → Int := fun k1 =>
    natSum (j + 1) (fun t => ((t + 1 : Nat) : Int) * p.coeff k1 (t + 1) * q.coeff (i - 1 - k1) (j - t))
  have hFp : ∀ k : Int, (p.xBound : Int) ≤ k.natAbs → F k = 0 := by
    intro k hk; dsimp only [F]; rw [← natSum_zero (j + 1)]; apply natSum_congr; intro t _
    rw [p.zero_outside k (t + 1) (Or.inl hk), Int.mul_zero, Int.zero_mul]
  rw [← symIntSum_shift_step_neg hFp]
  apply symIntSum_congr; intro k1
  dsimp only [F]
  apply natSum_congr; intro t _
  have hi1 : i - 1 - (k1 - 1) = i - k1 := by omega
  rw [hi1]

private theorem aff1OpH_add (a b : aff1AlgData.Carrier) :
    aff1OpH (aff1AlgData.add a b) = aff1AlgData.add (aff1OpH a) (aff1OpH b) := by
  induction a using Quot.ind with | _ p =>
  induction b using Quot.ind with | _ q =>
  exact Quot.sound (fun i j => Int.mul_add i _ _)

private theorem aff1OpE_add (a b : aff1AlgData.Carrier) :
    aff1OpE (aff1AlgData.add a b) = aff1AlgData.add (aff1OpE a) (aff1OpE b) := by
  induction a using Quot.ind with | _ p =>
  induction b using Quot.ind with | _ q =>
  exact Quot.sound (fun i j => Int.mul_add ((j + 1 : Nat) : Int) _ _)

private theorem aff1OpH_smul (r : Int) (a : aff1AlgData.Carrier) :
    aff1OpH (aff1AlgData.smul r a) = aff1AlgData.smul r (aff1OpH a) := by
  induction a using Quot.ind with | _ p =>
  exact Quot.sound (fun i j => Int.mul_left_comm i r _)

private theorem aff1OpE_smul (r : Int) (a : aff1AlgData.Carrier) :
    aff1OpE (aff1AlgData.smul r a) = aff1AlgData.smul r (aff1OpE a) := by
  induction a using Quot.ind with | _ p =>
  exact Quot.sound (fun i j => Int.mul_left_comm ((j + 1 : Nat) : Int) r _)

private theorem aff1OpH_neg (a : aff1AlgData.Carrier) :
    aff1OpH (aff1AlgData.neg a) = aff1AlgData.neg (aff1OpH a) := by
  induction a using Quot.ind with | _ p =>
  exact Quot.sound (fun i j => Int.mul_neg i _)

private theorem aff1OpE_neg (a : aff1AlgData.Carrier) :
    aff1OpE (aff1AlgData.neg a) = aff1AlgData.neg (aff1OpE a) := by
  induction a using Quot.ind with | _ p =>
  exact Quot.sound (fun i j => Int.mul_neg ((j + 1 : Nat) : Int) _)

private theorem aff1OpH_zero : aff1OpH aff1AlgData.zero = aff1AlgData.zero :=
  Quot.sound (fun i _ => Int.mul_zero i)

private theorem aff1OpE_zero : aff1OpE aff1AlgData.zero = aff1AlgData.zero :=
  Quot.sound (fun _ j => Int.mul_zero ((j + 1 : Nat) : Int))

private theorem aff1OpHE_comm (a : aff1AlgData.Carrier) :
    aff1AlgData.add (aff1OpH (aff1OpE a)) (aff1AlgData.neg (aff1OpE (aff1OpH a))) = aff1OpE a := by
  induction a using Quot.ind with | _ p =>
  apply Quot.sound; intro i j
  dsimp only [aff1Add, aff1Neg, aff1DerivH, aff1DerivE]
  have h1 : i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) +
      -(((j + 1 : Nat) : Int) * ((i - 1) * p.coeff (i - 1) (j + 1))) =
      ((i - (i - 1)) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) := by
    rw [Int.mul_left_comm ((j + 1 : Nat) : Int) (i - 1), Int.sub_mul]
    omega
  rw [h1]
  have h2 : i - (i - 1) = 1 := by omega
  rw [h2, Int.one_mul]

private theorem aff1_add_zero (a : aff1AlgData.Carrier) : aff1AlgData.add a aff1AlgData.zero = a :=
  alg_add_zero aff1AlgData a

private theorem aff1_zero_add (a : aff1AlgData.Carrier) : aff1AlgData.add aff1AlgData.zero a = a :=
  aff1AlgData.zero_add a

private theorem aff1_add_comm (a b : aff1AlgData.Carrier) : aff1AlgData.add a b = aff1AlgData.add b a :=
  aff1AlgData.add_comm a b

private theorem aff1_add_assoc (a b c : aff1AlgData.Carrier) :
    aff1AlgData.add (aff1AlgData.add a b) c = aff1AlgData.add a (aff1AlgData.add b c) :=
  aff1AlgData.add_assoc a b c

private theorem aff1_add_right_neg (a : aff1AlgData.Carrier) :
    aff1AlgData.add a (aff1AlgData.neg a) = aff1AlgData.zero :=
  alg_add_right_neg aff1AlgData a

private theorem aff1_add_four (a b c d : aff1AlgData.Carrier) :
    aff1AlgData.add (aff1AlgData.add a b) (aff1AlgData.add c d) =
    aff1AlgData.add (aff1AlgData.add a c) (aff1AlgData.add b d) :=
  alg_add_four aff1AlgData a b c d

private theorem aff1_neg_add (a b : aff1AlgData.Carrier) :
    aff1AlgData.neg (aff1AlgData.add a b) = aff1AlgData.add (aff1AlgData.neg a) (aff1AlgData.neg b) :=
  alg_neg_add aff1AlgData a b

private theorem aff1_neg_zero : aff1AlgData.neg aff1AlgData.zero = aff1AlgData.zero :=
  alg_neg_zero aff1AlgData

private theorem aff1_neg_neg (a : aff1AlgData.Carrier) : aff1AlgData.neg (aff1AlgData.neg a) = a :=
  alg_neg_neg aff1AlgData a

private theorem aff1_smul_add (r : Int) (a b : aff1AlgData.Carrier) :
    aff1AlgData.smul r (aff1AlgData.add a b) = aff1AlgData.add (aff1AlgData.smul r a) (aff1AlgData.smul r b) :=
  aff1AlgData.smul_add r a b

private theorem aff1_smul_zero (r : Int) : aff1AlgData.smul r aff1AlgData.zero = aff1AlgData.zero :=
  alg_smul_zero aff1AlgData r

private theorem aff1_smul_neg (r : Int) (a : aff1AlgData.Carrier) :
    aff1AlgData.smul r (aff1AlgData.neg a) = aff1AlgData.neg (aff1AlgData.smul r a) :=
  alg_smul_neg aff1AlgData r a

private theorem aff1_one_smul (a : aff1AlgData.Carrier) : aff1AlgData.smul (1 : Int) a = a :=
  aff1AlgData.one_smul a

private theorem aff1_zero_smul (a : aff1AlgData.Carrier) : aff1AlgData.smul (0 : Int) a = aff1AlgData.zero :=
  alg_zero_smul aff1AlgData a

private theorem aff1_neg_smul (r : Int) (a : aff1AlgData.Carrier) :
    aff1AlgData.smul (-r) a = aff1AlgData.neg (aff1AlgData.smul r a) :=
  alg_neg_smul aff1AlgData r a

private theorem aff1_add_smul (r s : Int) (a : aff1AlgData.Carrier) :
    aff1AlgData.smul (r + s) a = aff1AlgData.add (aff1AlgData.smul r a) (aff1AlgData.smul s a) :=
  aff1AlgData.add_smul r s a

private theorem aff1_mul_smul (r s : Int) (a : aff1AlgData.Carrier) :
    aff1AlgData.smul (r * s) a = aff1AlgData.smul r (aff1AlgData.smul s a) :=
  aff1AlgData.mul_smul r s a

private theorem aff1_smul_mul_assoc (r : Int) (a b : aff1AlgData.Carrier) :
    aff1AlgData.smul r (aff1AlgData.mul a b) = aff1AlgData.mul (aff1AlgData.smul r a) b :=
  aff1AlgData.smul_mul_assoc r a b

private theorem aff1_mul_smul_right (r : Int) (a b : aff1AlgData.Carrier) :
    aff1AlgData.mul a (aff1AlgData.smul r b) = aff1AlgData.smul r (aff1AlgData.mul a b) :=
  alg_mul_smul_right aff1AlgData r a b

private def aff1ActData : LieActionOnAlg intCommRing aff1LieAlg aff1AlgData where
  act := fun u a => aff1AlgData.add (aff1AlgData.smul u.1 (aff1OpH a)) (aff1AlgData.smul u.2 (aff1OpE a))
  act_add_vec := fun u v a => by
    cases u with | mk u1 u2 =>
    cases v with | mk v1 v2 =>
    dsimp only [aff1LieAlg]
    rw [aff1_add_smul u1 v1, aff1_add_smul u2 v2, aff1_add_four]
  act_smul_vec := fun (r : Int) u a => by
    cases u with | mk u1 u2 =>
    dsimp only [aff1LieAlg]
    rw [aff1_mul_smul r u1, aff1_mul_smul r u2, aff1_smul_add r]
  act_add_alg := fun u a b => by
    rw [aff1OpH_add, aff1OpE_add, aff1_smul_add, aff1_smul_add, aff1_add_four]
  act_smul_alg := fun u (r : Int) a => by
    rw [aff1OpH_smul, aff1OpE_smul, ← aff1_mul_smul, ← aff1_mul_smul,
        Int.mul_comm u.1 r, Int.mul_comm u.2 r, aff1_mul_smul, aff1_mul_smul, aff1_smul_add]
  leibniz := fun u a b => by
    have hH : aff1OpH (aff1AlgData.mul a b) =
        aff1AlgData.add (aff1AlgData.mul (aff1OpH a) b) (aff1AlgData.mul a (aff1OpH b)) := by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      exact Quot.sound (aff1DerivH_leibniz p q)
    have hE : aff1OpE (aff1AlgData.mul a b) =
        aff1AlgData.add (aff1AlgData.mul (aff1OpE a) b) (aff1AlgData.mul a (aff1OpE b)) := by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      exact Quot.sound (aff1DerivE_leibniz p q)
    rw [hH, hE, aff1_smul_add, aff1_smul_add, aff1_add_four,
        aff1_smul_mul_assoc, aff1_smul_mul_assoc,
        ← aff1_mul_smul_right, ← aff1_mul_smul_right,
        ← alg_right_distrib aff1AlgData, ← aff1AlgData.left_distrib]
  act_bracket := fun u v a => by
    induction a using Quot.ind with | _ p =>
    apply Quot.sound; intro i j
    dsimp only [aff1LieAlg, aff1AlgData, aff1RingAdd, aff1RingNeg, aff1RingSmul,
      aff1OpH, aff1OpE, aff1Add, aff1Neg, aff1Smul, aff1DerivH, aff1DerivE]
    have hHE : i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) -
        ((j + 1 : Nat) : Int) * ((i - 1) * p.coeff (i - 1) (j + 1)) =
        ((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1) := by
      rw [Int.mul_left_comm ((j + 1 : Nat) : Int) (i - 1),
          ← Int.sub_mul i (i - 1) (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)),
          show i - (i - 1) = 1 from by omega, Int.one_mul]
    rw [Int.zero_mul, Int.zero_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.sub_mul]
    have hHH : u.1 * (i * (v.1 * (i * p.coeff i j))) = v.1 * (i * (u.1 * (i * p.coeff i j))) := by
      rw [Int.mul_left_comm u.1 i, Int.mul_left_comm u.1 v.1, Int.mul_left_comm i v.1]
    have hEE : u.2 * (((j + 1 : Nat) : Int) * (v.2 * (((j + 1 + 1 : Nat) : Int) * p.coeff (i - 1 - 1) (j + 1 + 1)))) =
        v.2 * (((j + 1 : Nat) : Int) * (u.2 * (((j + 1 + 1 : Nat) : Int) * p.coeff (i - 1 - 1) (j + 1 + 1)))) := by
      rw [Int.mul_left_comm u.2 ((j + 1 : Nat) : Int), Int.mul_left_comm u.2 v.2, Int.mul_left_comm ((j + 1 : Nat) : Int) v.2]
    have hc1 : u.1 * (i * (v.2 * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)))) =
        (u.1 * v.2) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) := by
      rw [Int.mul_left_comm i v.2, ← Int.mul_assoc]
    have hc2 : v.2 * (((j + 1 : Nat) : Int) * (u.1 * ((i - 1) * p.coeff (i - 1) (j + 1)))) =
        (u.1 * v.2) * (((j + 1 : Nat) : Int) * ((i - 1) * p.coeff (i - 1) (j + 1))) := by
      rw [Int.mul_left_comm ((j + 1 : Nat) : Int) u.1, ← Int.mul_assoc, Int.mul_comm v.2 u.1]
    have hc3 : u.2 * (((j + 1 : Nat) : Int) * (v.1 * ((i - 1) * p.coeff (i - 1) (j + 1)))) =
        (u.2 * v.1) * (((j + 1 : Nat) : Int) * ((i - 1) * p.coeff (i - 1) (j + 1))) := by
      rw [Int.mul_left_comm ((j + 1 : Nat) : Int) v.1, ← Int.mul_assoc]
    have hc4 : v.1 * (i * (u.2 * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)))) =
        (u.2 * v.1) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) := by
      rw [Int.mul_left_comm i u.2, ← Int.mul_assoc, Int.mul_comm v.1 u.2]
    have hd1 : (u.1 * v.2) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) -
        (u.1 * v.2) * (((j + 1 : Nat) : Int) * ((i - 1) * p.coeff (i - 1) (j + 1))) =
        (u.1 * v.2) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) := by
      rw [← Int.mul_sub, hHE]
    have hd2 : (u.2 * v.1) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) -
        (u.2 * v.1) * (((j + 1 : Nat) : Int) * ((i - 1) * p.coeff (i - 1) (j + 1))) =
        (u.2 * v.1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) := by
      rw [← Int.mul_sub, hHE]
    rw [hHH, hEE, hc1, hc2, hc3, hc4]
    omega

private abbrev aff1Form : Nat → Type
  | 0 => aff1AlgData.Carrier
  | 1 => aff1AlgData.Carrier × aff1AlgData.Carrier
  | 2 => aff1AlgData.Carrier
  | _ + 3 => PUnit

private def aff1FormZero : ∀ p : Nat, aff1Form p
  | 0 => aff1AlgData.zero
  | 1 => (aff1AlgData.zero, aff1AlgData.zero)
  | 2 => aff1AlgData.zero
  | _ + 3 => PUnit.unit

private def aff1FormAdd : ∀ {p : Nat}, aff1Form p → aff1Form p → aff1Form p
  | 0, a, b => aff1AlgData.add a b
  | 1, a, b => (aff1AlgData.add a.1 b.1, aff1AlgData.add a.2 b.2)
  | 2, a, b => aff1AlgData.add a b
  | _ + 3, _, _ => PUnit.unit

private def aff1FormNeg : ∀ {p : Nat}, aff1Form p → aff1Form p
  | 0, a => aff1AlgData.neg a
  | 1, a => (aff1AlgData.neg a.1, aff1AlgData.neg a.2)
  | 2, a => aff1AlgData.neg a
  | _ + 3, _ => PUnit.unit

private def aff1FormSmul : ∀ {p : Nat}, Int → aff1Form p → aff1Form p
  | 0, r, a => aff1AlgData.smul r a
  | 1, r, a => (aff1AlgData.smul r a.1, aff1AlgData.smul r a.2)
  | 2, r, a => aff1AlgData.smul r a
  | _ + 3, _, _ => PUnit.unit

private def aff1FormDR : ∀ {p : Nat}, aff1Form p → aff1Form (p + 1)
  | 0, f => (aff1OpH f, aff1OpE f)
  | 1, ω => aff1AlgData.add (aff1AlgData.add (aff1OpH ω.2) (aff1AlgData.neg (aff1OpE ω.1))) (aff1AlgData.neg ω.2)
  | 2, _ => PUnit.unit
  | _ + 3, _ => PUnit.unit

private def aff1FormIota : ∀ {p : Nat}, Int × Int → aff1Form (p + 1) → aff1Form p
  | 0, u, ω => aff1AlgData.add (aff1AlgData.smul u.1 ω.1) (aff1AlgData.smul u.2 ω.2)
  | 1, u, g => (aff1AlgData.smul (-u.2) g, aff1AlgData.smul u.1 g)
  | 2, _, _ => aff1AlgData.zero
  | _ + 3, _, _ => PUnit.unit

private def aff1FormLieDeriv : ∀ {p : Nat}, Int × Int → aff1Form p → aff1Form p
  | 0, u, f => aff1AlgData.add (aff1AlgData.smul u.1 (aff1OpH f)) (aff1AlgData.smul u.2 (aff1OpE f))
  | 1, u, ω =>
      (aff1AlgData.add (aff1AlgData.add (aff1AlgData.smul u.1 (aff1OpH ω.1)) (aff1AlgData.smul u.2 (aff1OpE ω.1)))
         (aff1AlgData.smul u.2 ω.2),
       aff1AlgData.add (aff1AlgData.add (aff1AlgData.smul u.1 (aff1OpH ω.2)) (aff1AlgData.smul u.2 (aff1OpE ω.2)))
         (aff1AlgData.neg (aff1AlgData.smul u.1 ω.2)))
  | 2, u, g =>
      aff1AlgData.add (aff1AlgData.add (aff1AlgData.smul u.1 (aff1OpH g)) (aff1AlgData.smul u.2 (aff1OpE g)))
        (aff1AlgData.neg (aff1AlgData.smul u.1 g))
  | _ + 3, _, _ => PUnit.unit

private def aff1DRComplex : RelDeRhamComplex aff1ActData where
  Form := aff1Form
  zero := aff1FormZero
  add := aff1FormAdd
  neg := aff1FormNeg
  smulR := aff1FormSmul
  eval0 := fun f => f
  of0 := fun f => f
  eval0_of0 := fun _ => rfl
  of0_eval0 := fun _ => rfl
  eval0_zero := rfl
  eval0_add := fun _ _ => rfl
  eval0_neg := fun _ => rfl
  eval0_smul := fun _ _ => rfl
  dR := aff1FormDR
  dR_zero := fun {p} => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormDR, aff1FormZero]
      rw [aff1OpH_zero, aff1OpE_zero]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormDR, aff1FormZero]
        rw [aff1OpH_zero, aff1OpE_zero, aff1_neg_zero, aff1_zero_add, aff1_zero_add]
      | succ p2 =>
        cases p2 <;> rfl
  dR_add := fun {p} ω1 ω2 => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormDR, aff1FormAdd]
      rw [aff1OpH_add, aff1OpE_add]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormDR, aff1FormAdd]
        rw [aff1OpH_add, aff1OpE_add, aff1_neg_add, aff1_neg_add]
        rw [aff1_add_four (aff1OpH ω1.2) (aff1OpH ω2.2), aff1_add_four]
      | succ p2 =>
        cases p2 <;> rfl
  dR_neg := fun {p} ω => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormDR, aff1FormNeg]
      rw [aff1OpH_neg, aff1OpE_neg]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormDR, aff1FormNeg]
        rw [aff1OpH_neg, aff1OpE_neg, aff1_neg_add, aff1_neg_add]
      | succ p2 =>
        cases p2 <;> rfl
  dR_dR := fun {p} ω => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormDR, aff1FormZero]
      rw [aff1OpHE_comm, aff1_add_right_neg]
    | succ p1 =>
      cases p1 <;> rfl
  iota := aff1FormIota
  iota_add_vec := fun {p} x y ω => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormIota, aff1FormAdd, aff1LieAlg]
      rw [aff1_add_smul, aff1_add_smul, aff1_add_four]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormAdd, aff1LieAlg]
        have hneg : -(x.2 + y.2) = -x.2 + -y.2 := by omega
        rw [hneg, aff1_add_smul, aff1_add_smul]
      | succ p2 =>
        cases p2 with
        | zero =>
          dsimp only [aff1Form, aff1FormIota, aff1FormAdd]
          exact (aff1_zero_add _).symm
        | succ _ => rfl
  iota_smul_vec := fun {p} (r : Int) x ω => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormIota, aff1FormSmul, aff1LieAlg]
      rw [aff1_mul_smul, aff1_mul_smul, aff1_smul_add]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormSmul, aff1LieAlg]
        have hneg : -(r * x.2) = r * (-x.2) := (Int.mul_neg r x.2).symm
        rw [hneg, aff1_mul_smul, aff1_mul_smul]
      | succ p2 =>
        cases p2 with
        | zero =>
          dsimp only [aff1Form, aff1FormIota, aff1FormSmul]
          exact (aff1_smul_zero r).symm
        | succ _ => rfl
  iota_add_form := fun {p} x ω1 ω2 => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormIota, aff1FormAdd]
      rw [aff1_smul_add, aff1_smul_add, aff1_add_four]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormAdd]
        rw [aff1_smul_add, aff1_smul_add]
      | succ p2 =>
        cases p2 with
        | zero =>
          dsimp only [aff1Form, aff1FormIota, aff1FormAdd]
          exact (aff1_zero_add _).symm
        | succ _ => rfl
  iota_neg_form := fun {p} x ω => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormIota, aff1FormNeg]
      rw [aff1_smul_neg, aff1_smul_neg, aff1_neg_add]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormNeg]
        rw [aff1_smul_neg, aff1_smul_neg]
      | succ p2 =>
        cases p2 with
        | zero =>
          dsimp only [aff1Form, aff1FormIota, aff1FormNeg]
          exact (aff1_neg_zero).symm
        | succ _ => rfl
  iota_zero_form := fun {p} x => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormIota, aff1FormZero]
      rw [aff1_smul_zero, aff1_smul_zero, aff1_zero_add]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormZero]
        rw [aff1_smul_zero, aff1_smul_zero]
      | succ p2 =>
        cases p2 <;> rfl
  iota_self := fun {p} x ω => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormIota, aff1FormZero]
      rw [← aff1_mul_smul, ← aff1_mul_smul, ← aff1_add_smul]
      have h0 : x.1 * (-x.2) + x.2 * x.1 = 0 := by rw [Int.mul_neg, Int.mul_comm x.2 x.1]; omega
      rw [h0, aff1_zero_smul]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormZero]
        rw [aff1_smul_zero, aff1_smul_zero]
      | succ p2 =>
        cases p2 <;> rfl
  iota_skew := fun {p} x y ω => by
    cases p with
    | zero =>
      dsimp only [aff1Form, aff1FormIota, aff1FormNeg]
      rw [← aff1_mul_smul, ← aff1_mul_smul, ← aff1_add_smul]
      rw [← aff1_mul_smul, ← aff1_mul_smul, ← aff1_add_smul]
      rw [← aff1_neg_smul]
      have hsc : x.1 * (-y.2) + x.2 * y.1 = -(y.1 * (-x.2) + y.2 * x.1) := by
        rw [Int.mul_neg, Int.mul_neg, Int.mul_comm y.1 x.2, Int.mul_comm y.2 x.1]; omega
      exact congrArg (fun k => aff1AlgData.smul k ω) hsc
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormNeg]
        rw [aff1_smul_zero, aff1_smul_zero, aff1_smul_zero, aff1_smul_zero, aff1_neg_zero]
      | succ p2 =>
        cases p2 with
        | zero =>
          dsimp only [aff1Form, aff1FormIota, aff1FormNeg]
          exact (aff1_neg_zero).symm
        | succ _ => rfl
  lieDeriv := aff1FormLieDeriv
  lieDeriv_0 := fun _ _ => rfl
  cartan_0 := fun _ _ => rfl
  cartan_succ := fun {p} x ω => by
    cases p with
    | zero =>
      cases ω with | mk fH fE =>
      dsimp only [aff1Form, aff1FormIota, aff1FormDR, aff1FormLieDeriv, aff1FormAdd, aff1FormNeg]
      rw [aff1OpH_add, aff1OpE_add, aff1OpH_smul, aff1OpE_smul, aff1OpH_smul, aff1OpE_smul]
      congr 1
      · rw [aff1_smul_add, aff1_smul_add, aff1_smul_neg, aff1_smul_neg,
            aff1_neg_smul, aff1_neg_smul, aff1_neg_smul, aff1_neg_neg, aff1_neg_neg, aff1_neg_add]
        let a := aff1AlgData.smul x.1 (aff1OpH fH)
        let b := aff1AlgData.smul x.2 (aff1OpE fH)
        let c := aff1AlgData.smul x.2 fE
        let d := aff1AlgData.smul x.2 (aff1OpH fE)
        change aff1AlgData.add (aff1AlgData.add (aff1AlgData.neg d) b) c =
          aff1AlgData.add (aff1AlgData.add (aff1AlgData.add a b) c) (aff1AlgData.add (aff1AlgData.neg a) (aff1AlgData.neg d))
        rw [aff1_add_four (aff1AlgData.add a b) c (aff1AlgData.neg a) (aff1AlgData.neg d),
            aff1_add_comm a b, aff1_add_assoc b a (aff1AlgData.neg a), aff1_add_right_neg, aff1_add_zero,
            aff1_add_comm c (aff1AlgData.neg d), ← aff1_add_assoc b (aff1AlgData.neg d) c, aff1_add_comm b (aff1AlgData.neg d)]
      · rw [aff1_smul_add, aff1_smul_add, aff1_smul_neg, aff1_smul_neg, aff1_neg_add]
        let a := aff1AlgData.smul x.1 (aff1OpH fE)
        let b := aff1AlgData.smul x.2 (aff1OpE fE)
        let c := aff1AlgData.smul x.1 fE
        let d := aff1AlgData.smul x.1 (aff1OpE fH)
        change aff1AlgData.add (aff1AlgData.add a (aff1AlgData.neg d)) (aff1AlgData.neg c) =
          aff1AlgData.add (aff1AlgData.add (aff1AlgData.add a b) (aff1AlgData.neg c)) (aff1AlgData.add (aff1AlgData.neg d) (aff1AlgData.neg b))
        rw [aff1_add_comm (aff1AlgData.neg d) (aff1AlgData.neg b),
            aff1_add_four (aff1AlgData.add a b) (aff1AlgData.neg c) (aff1AlgData.neg b) (aff1AlgData.neg d),
            aff1_add_assoc a b (aff1AlgData.neg b), aff1_add_right_neg, aff1_add_zero,
            aff1_add_comm (aff1AlgData.neg c) (aff1AlgData.neg d), ← aff1_add_assoc]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormDR, aff1FormLieDeriv, aff1FormAdd, aff1FormNeg]
        rw [aff1OpH_smul, aff1OpE_smul, aff1_neg_smul, aff1_neg_neg, aff1_neg_add, aff1_neg_add, aff1_neg_neg]
        let a := aff1AlgData.smul x.1 (aff1OpH ω)
        let b := aff1AlgData.smul x.2 (aff1OpE ω)
        let c := aff1AlgData.smul x.1 ω
        change aff1AlgData.zero =
          aff1AlgData.add (aff1AlgData.add (aff1AlgData.add a b) (aff1AlgData.neg c))
            (aff1AlgData.add (aff1AlgData.add (aff1AlgData.neg a) (aff1AlgData.neg b)) c)
        rw [aff1_add_four (aff1AlgData.add a b) (aff1AlgData.neg c) (aff1AlgData.add (aff1AlgData.neg a) (aff1AlgData.neg b)) c,
            aff1_add_four a b (aff1AlgData.neg a) (aff1AlgData.neg b),
            aff1_add_right_neg, aff1_add_right_neg, aff1_zero_add, aff1_add_comm (aff1AlgData.neg c) c,
            aff1_add_right_neg, aff1_zero_add]
      | succ p2 =>
        cases p2 <;> rfl
  lieDeriv_iota := fun {p} x y ω => by
    cases p with
    | zero =>
      cases ω with | mk fH fE =>
      dsimp only [aff1Form, aff1FormIota, aff1FormLieDeriv, aff1FormAdd, aff1FormNeg, aff1LieAlg]
      rw [aff1OpH_add, aff1OpE_add, aff1OpH_smul, aff1OpE_smul, aff1OpH_smul, aff1OpE_smul]
      rw [aff1_smul_add, aff1_smul_add, aff1_smul_add, aff1_smul_add,
          aff1_smul_add, aff1_smul_add, aff1_smul_neg]
      rw [← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul,
          ← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul,
          ← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul,
          ← aff1_mul_smul]
      rw [aff1_zero_smul, aff1_zero_add, ← aff1_neg_smul]
      have hcomm1 : y.1 * x.1 = x.1 * y.1 := Int.mul_comm _ _
      have hcomm2 : y.1 * x.2 = x.2 * y.1 := Int.mul_comm _ _
      have hcomm3 : y.2 * x.1 = x.1 * y.2 := Int.mul_comm _ _
      have hcomm4 : y.2 * x.2 = x.2 * y.2 := Int.mul_comm _ _
      rw [hcomm1, hcomm2, hcomm3, hcomm4]
      have hcoeff : aff1AlgData.add (aff1AlgData.smul (x.2 * y.1) fE)
          (aff1AlgData.smul (-(x.1 * y.2)) fE) =
          aff1AlgData.neg (aff1AlgData.smul (x.1 * y.2 - x.2 * y.1) fE) := by
        rw [← aff1_add_smul, ← aff1_neg_smul]
        have hsc : x.2 * y.1 + -(x.1 * y.2) = -(x.1 * y.2 - x.2 * y.1) := by omega
        exact congrArg (fun (k : Int) => aff1AlgData.smul k fE) hsc
      rw [aff1_add_four (aff1AlgData.add (aff1AlgData.smul (x.1 * y.1) (aff1OpH fH)) (aff1AlgData.smul (x.2 * y.1) (aff1OpE fH)))
            (aff1AlgData.smul (x.2 * y.1) fE)
            (aff1AlgData.add (aff1AlgData.smul (x.1 * y.2) (aff1OpH fE)) (aff1AlgData.smul (x.2 * y.2) (aff1OpE fE)))
            (aff1AlgData.smul (-(x.1 * y.2)) fE),
          hcoeff,
          aff1_add_four (aff1AlgData.smul (x.1 * y.1) (aff1OpH fH)) (aff1AlgData.smul (x.2 * y.1) (aff1OpE fH))]
    | succ p1 =>
      cases p1 with
      | zero =>
        dsimp only [aff1Form, aff1FormIota, aff1FormLieDeriv, aff1FormAdd, aff1FormNeg, aff1LieAlg]
        rw [aff1OpH_smul, aff1OpE_smul, aff1OpH_smul, aff1OpE_smul]
        congr 1
        · rw [aff1_smul_add, aff1_smul_add, aff1_smul_neg,
              ← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul,
              ← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul,
              ← aff1_neg_smul, ← aff1_neg_smul]
          have h1 : x.1 * (-y.2) = (-y.2) * x.1 := Int.mul_comm _ _
          have h2 : x.2 * (-y.2) = (-y.2) * x.2 := Int.mul_comm _ _
          have h3 : aff1AlgData.add (aff1AlgData.smul (x.2 * y.1) ω)
              (aff1AlgData.smul (-(-(x.1 * y.2 - x.2 * y.1))) ω) =
              aff1AlgData.smul (-((-y.2) * x.1)) ω := by
            rw [← aff1_add_smul]
            have hsc : x.2 * y.1 + -(-(x.1 * y.2 - x.2 * y.1)) = -((-y.2) * x.1) := by
              rw [Int.neg_mul, Int.mul_comm y.2 x.1]; omega
            exact congrArg (fun (k : Int) => aff1AlgData.smul k ω) hsc
          rw [aff1_add_assoc (aff1AlgData.add (aff1AlgData.smul (x.1 * -y.2) (aff1OpH ω)) (aff1AlgData.smul (x.2 * -y.2) (aff1OpE ω))),
              h1, h2, h3]
        · rw [aff1_smul_add, aff1_smul_add, aff1_smul_neg,
              ← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul,
              ← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul,
              aff1_zero_smul, aff1_neg_zero, aff1_add_zero]
          have h1 : x.1 * y.1 = y.1 * x.1 := Int.mul_comm _ _
          have h2 : x.2 * y.1 = y.1 * x.2 := Int.mul_comm _ _
          rw [h1, h2]
      | succ p2 =>
        cases p2 with
        | zero =>
          dsimp only [aff1Form, aff1FormIota, aff1FormLieDeriv, aff1FormAdd, aff1FormNeg]
          rw [aff1OpH_zero, aff1OpE_zero, aff1_smul_zero, aff1_smul_zero,
              aff1_neg_zero, aff1_zero_add, aff1_zero_add, aff1_zero_add]
        | succ _ => rfl

private theorem aff1_vec_decomp (u : aff1LieAlg.Carrier) :
    u = aff1LieAlg.add (aff1LieAlg.smul u.1 ((1, 0) : aff1LieAlg.Carrier)) (aff1LieAlg.smul u.2 ((0, 1) : aff1LieAlg.Carrier)) := by
  cases u with | mk a b =>
  dsimp only [aff1LieAlg]
  congr 1 <;> omega

private theorem aff1_alt_ge3 {q : Nat} (α : AltForm intCommRing aff1LieAlg aff1AlgData (q + 3)) :
    ∀ (v : Fin (q + 3) → aff1LieAlg.Carrier), α.toFun v = aff1AlgData.zero := by
  have hbasis : ∀ (x0 x1 x2 : aff1LieAlg.Carrier) (u : Fin q → aff1LieAlg.Carrier),
      (x0 = (1, 0) ∨ x0 = (0, 1)) →
      (x1 = (1, 0) ∨ x1 = (0, 1)) →
      (x2 = (1, 0) ∨ x2 = (0, 1)) →
      α.toFun (consFin x0 (consFin x1 (consFin x2 u))) = aff1AlgData.zero := by
    intro x0 x1 x2 u h0 h1 h2
    let w := consFin x0 (consFin x1 (consFin x2 u))
    have hne01 : (⟨0, Nat.zero_lt_succ (q + 2)⟩ : Fin (q + 3)) ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (q + 1))⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne02 : (⟨0, Nat.zero_lt_succ (q + 2)⟩ : Fin (q + 3)) ≠ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ q))⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne12 : (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (q + 1))⟩ : Fin (q + 3)) ≠ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ q))⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact α.map_alt w _ _ hne01 rfl
    · exact α.map_alt w _ _ hne01 rfl
    · exact α.map_alt w _ _ hne02 rfl
    · exact α.map_alt w _ _ hne12 rfl
    · exact α.map_alt w _ _ hne12 rfl
    · exact α.map_alt w _ _ hne02 rfl
    · exact α.map_alt w _ _ hne01 rfl
    · exact α.map_alt w _ _ hne01 rfl
  have hexp2 : ∀ (x0 x1 : aff1LieAlg.Carrier) (x2 : aff1LieAlg.Carrier) (u : Fin q → aff1LieAlg.Carrier),
      (x0 = (1, 0) ∨ x0 = (0, 1)) → (x1 = (1, 0) ∨ x1 = (0, 1)) →
      α.toFun (consFin x0 (consFin x1 (consFin x2 u))) = aff1AlgData.zero := by
    intro x0 x1 x2 u h0 h1
    let w := consFin x0 (consFin x1 (consFin x2 u))
    let i2 : Fin (q + 3) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ q))⟩
    have hw_upd : ∀ y : aff1LieAlg.Carrier, updateFin w i2 y = consFin x0 (consFin x1 (consFin y u)) := by
      intro y; funext k; cases k with | mk kv hkv =>
      cases kv with
      | zero => rfl
      | succ m1 =>
        cases m1 with
        | zero => rfl
        | succ m2 =>
          cases m2 with
          | zero => rfl
          | succ m3 => dsimp only [w, updateFin, i2, consFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    have hw_self : consFin x0 (consFin x1 (consFin x2 u)) = updateFin w i2 x2 := (hw_upd x2).symm
    rw [hw_self, aff1_vec_decomp x2, α.map_add, α.map_smul w i2 x2.1 (1, 0), α.map_smul w i2 x2.2 (0, 1),
        hw_upd (1, 0), hw_upd (0, 1), hbasis x0 x1 (1, 0) u h0 h1 (Or.inl rfl),
        hbasis x0 x1 (0, 1) u h0 h1 (Or.inr rfl), aff1_smul_zero, aff1_smul_zero, aff1_zero_add]
  have hexp1 : ∀ (x0 x1 x2 : aff1LieAlg.Carrier) (u : Fin q → aff1LieAlg.Carrier),
      (x0 = (1, 0) ∨ x0 = (0, 1)) →
      α.toFun (consFin x0 (consFin x1 (consFin x2 u))) = aff1AlgData.zero := by
    intro x0 x1 x2 u h0
    let w := consFin x0 (consFin x1 (consFin x2 u))
    let i1 : Fin (q + 3) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (q + 1))⟩
    have hw_upd : ∀ y : aff1LieAlg.Carrier, updateFin w i1 y = consFin x0 (consFin y (consFin x2 u)) := by
      intro y; funext k; cases k with | mk kv hkv =>
      cases kv with
      | zero => rfl
      | succ m1 =>
        cases m1 with
        | zero => rfl
        | succ m2 => dsimp only [w, updateFin, i1, consFin]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    have hw_self : consFin x0 (consFin x1 (consFin x2 u)) = updateFin w i1 x1 := (hw_upd x1).symm
    rw [hw_self, aff1_vec_decomp x1, α.map_add, α.map_smul w i1 x1.1 (1, 0), α.map_smul w i1 x1.2 (0, 1),
        hw_upd (1, 0), hw_upd (0, 1), hexp2 x0 (1, 0) x2 u h0 (Or.inl rfl),
        hexp2 x0 (0, 1) x2 u h0 (Or.inr rfl), aff1_smul_zero, aff1_smul_zero, aff1_zero_add]
  intro v
  let x0 := v ⟨0, Nat.zero_lt_succ (q + 2)⟩
  let x1 := tailFin v ⟨0, Nat.zero_lt_succ (q + 1)⟩
  let x2 := tailFin (tailFin v) ⟨0, Nat.zero_lt_succ q⟩
  let u := tailFin (tailFin (tailFin v))
  have hv : v = consFin x0 (consFin x1 (consFin x2 u)) := by
    rw [← consFin_tailFin v, ← consFin_tailFin (tailFin v), ← consFin_tailFin (tailFin (tailFin v))]
  rw [hv]
  let w := consFin x0 (consFin x1 (consFin x2 u))
  let i0 : Fin (q + 3) := ⟨0, Nat.zero_lt_succ (q + 2)⟩
  have hw_upd : ∀ y : aff1LieAlg.Carrier, updateFin w i0 y = consFin y (consFin x1 (consFin x2 u)) :=
    fun y => updateFin_cons_zero x0 y (consFin x1 (consFin x2 u))
  have hw_self : consFin x0 (consFin x1 (consFin x2 u)) = updateFin w i0 x0 := (hw_upd x0).symm
  rw [hw_self, aff1_vec_decomp x0, α.map_add, α.map_smul w i0 x0.1 (1, 0), α.map_smul w i0 x0.2 (0, 1),
      hw_upd (1, 0), hw_upd (0, 1), hexp1 (1, 0) x1 x2 u (Or.inl rfl),
      hexp1 (0, 1) x1 x2 u (Or.inr rfl), aff1_smul_zero, aff1_smul_zero, aff1_zero_add]

private theorem part4_aff1_witness :
    aff1LieAlg.bracket (1, 0) (0, 1) = (0, 1) ∧
    ∃ (aff1Alg : CommAlgData intCommRing)
      (aff1Act : LieActionOnAlg intCommRing aff1LieAlg aff1Alg)
      (aff1DR : RelDeRhamComplex aff1Act),
      ∃ (hCarr : aff1Alg.Carrier = Aff1Ring),
        (∀ (p : Aff1Poly),
          cast hCarr (aff1Act.act (1, 0) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
            Quot.mk Aff1PolyEq (aff1DerivH p)) ∧
        (∀ (p : Aff1Poly),
          cast hCarr (aff1Act.act (0, 1) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
            Quot.mk Aff1PolyEq (aff1DerivE p)) ∧
        (∀ (p : Aff1Poly),
          IsLieInvariant aff1Act (cast hCarr.symm (Quot.mk Aff1PolyEq p)) ↔
          ∀ (i : Int) (j : Nat), (i ≠ 0 ∨ j ≠ 0) → p.coeff i j = 0) ∧
        (∀ p : Nat,
          (∀ ω1 ω2 : aff1DR.Form p,
            (∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω1 v = dRToCEFun aff1DR ω2 v) →
            ω1 = ω2) ∧
          (∀ α : AltForm intCommRing aff1LieAlg aff1Alg p,
            ∃ ω : aff1DR.Form p,
              ∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω v = α.toFun v)) ∧
        (∃ (ω : aff1DR.Form 1),
          IsDRCocycle aff1DR ω ∧
          ∀ (f : aff1DR.Form 0), aff1DR.dR f ≠ ω) := by
  refine ⟨rfl, aff1AlgData, aff1ActData, aff1DRComplex, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    dsimp only [cast, aff1ActData]
    rw [aff1_one_smul, aff1_zero_smul, aff1_add_zero]
    rfl
  · intro p
    dsimp only [cast, aff1ActData]
    rw [aff1_zero_smul, aff1_one_smul, aff1_zero_add]
    rfl
  · intro p
    constructor
    · intro hinv i j hij
      have hH : aff1ActData.act (1, 0) (Quot.mk Aff1PolyEq p) = aff1AlgData.zero := hinv (1, 0)
      have hE : aff1ActData.act (0, 1) (Quot.mk Aff1PolyEq p) = aff1AlgData.zero := hinv (0, 1)
      have hHp : Aff1PolyEq (aff1DerivH p) aff1Zero := by
        apply aff1Ring_eq_iff
        dsimp only [aff1ActData] at hH
        rw [aff1_one_smul, aff1_zero_smul, aff1_add_zero] at hH
        exact hH
      have hEp : Aff1PolyEq (aff1DerivE p) aff1Zero := by
        apply aff1Ring_eq_iff
        dsimp only [aff1ActData] at hE
        rw [aff1_zero_smul, aff1_one_smul, aff1_zero_add] at hE
        exact hE
      cases hij with
      | inl hi =>
        have h1 : i * p.coeff i j = 0 := hHp i j
        have h2 := Int.mul_eq_zero.mp h1
        cases h2 with
        | inl h0 => exact False.elim (hi h0)
        | inr h0 => exact h0
      | inr hj =>
        cases j with
        | zero => exact False.elim (hj rfl)
        | succ j' =>
          have h1 : ((j' + 1 : Nat) : Int) * p.coeff ((i + 1) - 1) (j' + 1) = 0 := hEp (i + 1) j'
          have hi1 : (i + 1) - 1 = i := by omega
          rw [hi1] at h1
          have h2 := Int.mul_eq_zero.mp h1
          cases h2 with
          | inl h0 => omega
          | inr h0 => exact h0
    · intro hzero u
      dsimp only [aff1ActData]
      dsimp only [cast]
      have hH0 : aff1OpH (Quot.mk Aff1PolyEq p) = aff1AlgData.zero := by
        apply Quot.sound; intro i j; dsimp only [aff1DerivH, aff1Zero]
        by_cases hi : i = 0
        · rw [hi, Int.zero_mul]
        · rw [hzero i j (Or.inl hi), Int.mul_zero]
      have hE0 : aff1OpE (Quot.mk Aff1PolyEq p) = aff1AlgData.zero := by
        apply Quot.sound; intro i j; dsimp only [aff1DerivE, aff1Zero]
        rw [hzero (i - 1) (j + 1) (Or.inr (Nat.succ_ne_zero j)), Int.mul_zero]
      rw [hH0, hE0, aff1_smul_zero, aff1_smul_zero, aff1_zero_add]
  · intro p
    cases p with
    | zero =>
      constructor
      · intro ω1 ω2 h
        exact h (fun k => Fin.elim0 k)
      · intro α
        refine ⟨α.toFun (fun k => Fin.elim0 k), fun v => ?_⟩
        dsimp only [dRToCEFun, aff1DRComplex]
        congr 1; funext k; exact Fin.elim0 k
    | succ p1 =>
      cases p1 with
      | zero =>
        constructor
        · intro ω1 ω2 h
          cases ω1 with | mk fH1 fE1 =>
          cases ω2 with | mk fH2 fE2 =>
          have hH := h (fun _ => (1, 0))
          have hE := h (fun _ => (0, 1))
          dsimp only [dRToCEFun, aff1DRComplex, aff1FormIota] at hH hE
          rw [aff1_one_smul, aff1_zero_smul, aff1_add_zero, aff1_one_smul, aff1_zero_smul, aff1_add_zero] at hH
          rw [aff1_zero_smul, aff1_one_smul, aff1_zero_add, aff1_zero_smul, aff1_one_smul, aff1_zero_add] at hE
          rw [hH, hE]
        · intro α
          refine ⟨(α.toFun (fun _ => (1, 0)), α.toFun (fun _ => (0, 1))), fun v => ?_⟩
          dsimp only [dRToCEFun, aff1DRComplex, aff1FormIota]
          let u := v ⟨0, Nat.zero_lt_succ 0⟩
          have hv : v = updateFin v ⟨0, Nat.zero_lt_succ 0⟩ u := by
            funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega
          have hupd : ∀ w : Int × Int, updateFin v ⟨0, Nat.zero_lt_succ 0⟩ w = fun _ => w := by
            intro w; funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega
          have hα : α.toFun v = aff1AlgData.add (aff1AlgData.smul u.1 (α.toFun (fun _ => (1, 0))))
              (aff1AlgData.smul u.2 (α.toFun (fun _ => (0, 1)))) := by
            conv => lhs; rw [hv, aff1_vec_decomp u]
            rw [α.map_add, α.map_smul v ⟨0, Nat.zero_lt_succ 0⟩ u.1 (1, 0), α.map_smul v ⟨0, Nat.zero_lt_succ 0⟩ u.2 (0, 1), hupd (1, 0), hupd (0, 1)]
          exact hα.symm
      | succ p2 =>
        cases p2 with
        | zero =>
          constructor
          · intro ω1 ω2 h
            have hHE := h (consFin (1, 0) (fun _ => (0, 1)))
            dsimp only [dRToCEFun, aff1DRComplex, aff1FormIota, consFin, tailFin] at hHE
            have hz0 : (-0 : Int) = 0 := rfl
            rw [hz0, aff1_zero_smul, aff1_zero_smul, aff1_zero_add, aff1_zero_add,
                aff1_one_smul, aff1_one_smul] at hHE
            exact (aff1_one_smul ω1).symm.trans (hHE.trans (aff1_one_smul ω2))
          · intro α
            let g0 := α.toFun (consFin (1, 0) (fun _ => (0, 1)))
            refine ⟨g0, fun v => ?_⟩
            let u := v ⟨0, Nat.zero_lt_succ 1⟩
            let w := v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
            have hv : v = consFin u (fun _ => w) := by
              funext k; cases k with | mk kv hkv =>
              cases kv with
              | zero => rfl
              | succ m => cases m with | zero => rfl | succ _ => omega
            rw [hv]
            dsimp only [dRToCEFun, aff1DRComplex, aff1FormIota, consFin, tailFin]
            have hsw : α.toFun (consFin ((0, 1) : aff1LieAlg.Carrier) (fun _ => ((1, 0) : aff1LieAlg.Carrier))) = aff1AlgData.neg g0 := by
              have hs := congrArg (fun f => f.toFun (fun k => Fin.elim0 k)) (ceIota_skew ((1, 0) : aff1LieAlg.Carrier) ((0, 1) : aff1LieAlg.Carrier) α)
              have h1 : consFin ((0, 1) : aff1LieAlg.Carrier) (consFin ((1, 0) : aff1LieAlg.Carrier) (fun k : Fin 0 => Fin.elim0 k)) =
                  consFin ((0, 1) : aff1LieAlg.Carrier) (fun _ => ((1, 0) : aff1LieAlg.Carrier)) := by
                funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
              have h2 : consFin ((1, 0) : aff1LieAlg.Carrier) (consFin ((0, 1) : aff1LieAlg.Carrier) (fun k : Fin 0 => Fin.elim0 k)) =
                  consFin ((1, 0) : aff1LieAlg.Carrier) (fun _ => ((0, 1) : aff1LieAlg.Carrier)) := by
                funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
              exact (congrArg α.toFun h1.symm).trans (hs.trans (congrArg (fun t => aff1AlgData.neg (α.toFun t)) h2))
            have hne01 : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hHH : α.toFun (consFin (1, 0) (fun _ => (1, 0))) = aff1AlgData.zero :=
              α.map_alt _ _ _ hne01 rfl
            have hEE : α.toFun (consFin (0, 1) (fun _ => (0, 1))) = aff1AlgData.zero :=
              α.map_alt _ _ _ hne01 rfl
            have hexp : ∀ a b : aff1LieAlg.Carrier,
                α.toFun (consFin a (fun _ => b)) =
                  aff1AlgData.add (aff1AlgData.smul b.1 (aff1AlgData.smul (-a.2) g0))
                    (aff1AlgData.smul b.2 (aff1AlgData.smul a.1 g0)) := by
              intro a b
              have hupd0 : ∀ z : aff1LieAlg.Carrier, updateFin (consFin a (fun _ => b)) ⟨0, Nat.zero_lt_succ 1⟩ z = consFin z (fun _ => b) :=
                fun z => updateFin_cons_zero a z (fun _ => b)
              have hupd1 : ∀ x z : aff1LieAlg.Carrier, updateFin (consFin x (fun _ => b)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ z = consFin x (fun _ => z) := by
                intro x z; funext k; cases k with | mk kv hkv =>
                cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
              have hstep0 : α.toFun (consFin a (fun _ => b)) =
                  aff1AlgData.add (aff1AlgData.smul a.1 (α.toFun (consFin ((1, 0) : aff1LieAlg.Carrier) (fun _ => b))))
                    (aff1AlgData.smul a.2 (α.toFun (consFin ((0, 1) : aff1LieAlg.Carrier) (fun _ => b)))) := by
                rw [← hupd0 a]
                have hdecomp := aff1_vec_decomp a
                conv => lhs; arg 2; arg 3; rw [hdecomp]
                rw [α.map_add, α.map_smul _ ⟨0, Nat.zero_lt_succ 1⟩ a.1 (1, 0), α.map_smul _ ⟨0, Nat.zero_lt_succ 1⟩ a.2 (0, 1), hupd0 (1, 0), hupd0 (0, 1)]
              rw [hstep0]
              have hstep1 : ∀ x : aff1LieAlg.Carrier,
                  α.toFun (consFin x (fun _ => b)) =
                    aff1AlgData.add (aff1AlgData.smul b.1 (α.toFun (consFin x (fun _ => ((1, 0) : aff1LieAlg.Carrier)))))
                      (aff1AlgData.smul b.2 (α.toFun (consFin x (fun _ => ((0, 1) : aff1LieAlg.Carrier))))) := by
                intro x
                rw [← hupd1 x b]
                have hdecomp := aff1_vec_decomp b
                conv => lhs; arg 2; arg 3; rw [hdecomp]
                rw [α.map_add, α.map_smul _ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ b.1 (1, 0), α.map_smul _ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ b.2 (0, 1), hupd1 x (1, 0), hupd1 x (0, 1)]
              rw [hstep1 (1, 0), hstep1 (0, 1),
                  hHH, hEE, hsw, aff1_smul_zero, aff1_smul_zero, aff1_zero_add, aff1_add_zero]
              rw [← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul, ← aff1_mul_smul]
              rw [aff1_smul_neg, aff1_add_comm]
              congr 1
              · rw [← aff1_neg_smul]; congr 1; rw [Int.mul_neg, Int.mul_comm b.1 a.2]
              · congr 1; exact Int.mul_comm a.1 b.2
            exact (hexp u w).symm
        | succ q =>
          constructor
          · intro ω1 ω2 _
            cases ω1; cases ω2; rfl
          · intro α
            refine ⟨PUnit.unit, fun v => ?_⟩
            rw [aff1_alt_ge3 α v]
            exact dRToCEFun_zero_form aff1DRComplex v
  · -- Nontrivial H^1 witness: ω = (1, 0) (`dx / x`)
    refine ⟨(aff1AlgData.one, aff1AlgData.zero), ?_, ?_⟩
    · dsimp only [IsDRCocycle, aff1DRComplex, aff1FormDR, aff1FormZero]
      have hE1 : aff1OpE aff1AlgData.one = aff1AlgData.zero := by
        apply Quot.sound; intro i j
        dsimp only [aff1DerivE, aff1One, aff1Zero]
        have hj : ((j + 1) == 0) = false := rfl
        rw [hj, Bool.and_false]; exact Int.mul_zero _
      rw [aff1OpH_zero, hE1, aff1_neg_zero, aff1_zero_add, aff1_zero_add]
    · intro f hf
      induction f using Quot.ind with
      | _ p =>
        have h1 : aff1OpH (Quot.mk Aff1PolyEq p) = aff1AlgData.one := congrArg Prod.fst hf
        have hEq : Aff1PolyEq (aff1DerivH p) aff1One := aff1Ring_eq_iff h1
        have h00 := hEq 0 0
        dsimp only [aff1DerivH, aff1One] at h00
        rw [Int.zero_mul] at h00
        exact absurd h00 (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_464585.main :=
  ⟨part1_ce_complex,
   part2_koszul_diffop,
   part3_rel_de_rham,
   part4_aff1_witness⟩
