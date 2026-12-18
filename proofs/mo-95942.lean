import OMAStatements.S_mo_95942

open OMA.S_mo_95942

namespace OMA.P_mo_95942

/-! ## Section 1: Basic `Rat`, `powRat`, `listProdRat`, and `listSumNat` Lemmas -/

private theorem rat_sub_eq_add_neg (a b : Rat) : a - b = a + -b :=
  Rat.sub_eq_add_neg a b

private theorem rat_add_left_comm (a b c : Rat) : a + (b + c) = b + (a + c) := by
  rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc]

private theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem rat_neg_mul (a b : Rat) : (-a) * b = -(a * b) :=
  Rat.neg_mul a b

private theorem rat_mul_neg (a b : Rat) : a * (-b) = -(a * b) := by
  rw [Rat.mul_comm, Rat.neg_mul, Rat.mul_comm]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [rat_sub_eq_add_neg, Rat.add_mul, rat_neg_mul, ← rat_sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [rat_sub_eq_add_neg, Rat.mul_add, rat_mul_neg, ← rat_sub_eq_add_neg]

private theorem rat_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rat_mul_div_cancel (a b : Rat) (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

private theorem rat_mul_div_cancel_left (a b : Rat) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, rat_mul_div_cancel a b hb]

private theorem rat_mul_div_cancel_right (a b : Rat) (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]

private theorem rat_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem rat_two_eq_one_add_one : (2 : Rat) = 1 + 1 := by
  have h : ((2 : Nat) : Rat) = ((1 + 1 : Nat) : Rat) := rfl
  rw [Rat.natCast_add] at h
  exact h

private theorem rat_sub_zero_self : (0 : Rat) - 0 = 0 := by
  rw [rat_sub_eq_add_neg, Rat.zero_add]; rfl

private theorem rat_natCast_add (m n : Nat) : ((m + n : Nat) : Rat) = (m : Rat) + (n : Rat) := by
  simp [Rat.natCast_add]

private theorem rat_natCast_mul (m n : Nat) : ((m * n : Nat) : Rat) = (m : Rat) * (n : Rat) := by
  simp [Rat.natCast_mul]

private theorem rat_natCast_pos (n : Nat) : (0 : Rat) < ((n + 1 : Nat) : Rat) :=
  Rat.natCast_lt_natCast.mpr (Nat.succ_pos n)

private theorem rat_ne_zero_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := by
  intro heq
  rw [heq] at h
  exact Rat.lt_irrefl h

private theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a ≤ a + b := by
    have := (Rat.add_le_add_left (c := a)).mpr hb
    rwa [Rat.add_zero] at this
  by_cases h : 0 < a + b
  · exact h
  · have hle : a + b ≤ 0 := Rat.not_lt.mp h
    exact False.elim (Rat.not_le.mpr ha (Rat.le_trans h1 hle))

private theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  by_cases h : 0 < a⁻¹
  · exact h
  · have hle : a⁻¹ ≤ 0 := Rat.not_lt.mp h
    have hmul : a * a⁻¹ ≤ a * 0 := by
      have hsub : 0 ≤ -a⁻¹ := by
        have := (Rat.add_le_add_right (c := -a⁻¹)).mpr hle
        rw [Rat.add_neg_cancel, Rat.zero_add] at this
        exact this
      have hp := Rat.mul_nonneg (Rat.le_of_lt ha) hsub
      rw [rat_mul_neg] at hp
      have h2 := (Rat.add_le_add_left (c := a * a⁻¹)).mpr hp
      rw [Rat.add_zero, Rat.add_neg_cancel] at h2
      rw [Rat.mul_zero]
      exact h2
    rw [Rat.mul_inv_cancel a (rat_ne_zero_of_pos ha), Rat.mul_zero] at hmul
    have h1 : (0 : Rat) < 1 := by decide
    exact False.elim (Rat.not_le.mpr h1 hmul)

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (rat_inv_pos hb)

private theorem rat_eq_div_of_mul_eq {a b c : Rat} (hc : c ≠ 0) (h : c * a = b) : a = b / c := by
  rw [← h, Rat.mul_comm c a, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one]

private theorem powRat_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powRat x n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.mul_nonneg hx ih

private theorem powRat_mul (x y : Rat) (n : Nat) : powRat (x * y) n = powRat x n * powRat y n := by
  induction n with
  | zero => simp [powRat]
  | succ n ih =>
    simp only [powRat, ih]
    rw [Rat.mul_assoc, rat_mul_left_comm y (powRat x n), ← Rat.mul_assoc]

private theorem powRat_neg (x : Rat) (n : Nat) : powRat (-x) n = powRat (-1) n * powRat x n := by
  have h : -x = (-1 : Rat) * x := by rw [rat_neg_mul, Rat.one_mul]
  rw [h, powRat_mul]

private theorem powRat_neg_one_even (n : Nat) (h : n % 2 = 0) : powRat (-1) n = 1 := by
  have : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rcases this with ⟨m, rfl⟩
  clear h
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, powRat, powRat, ih, Rat.mul_one, rat_neg_mul, Rat.one_mul, Rat.neg_neg]

private theorem powRat_neg_one_odd (n : Nat) (h : n % 2 = 1) : powRat (-1) n = -1 := by
  have : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rcases this with ⟨m, rfl⟩
  rw [powRat, powRat_neg_one_even (2 * m) (by omega), Rat.mul_one]

private theorem listProdRat_append (a b : List Rat) :
    listProdRat (a ++ b) = listProdRat a * listProdRat b := by
  induction a with
  | nil => simp [listProdRat, Rat.one_mul]
  | cons x xs ih => simp [listProdRat, ih, Rat.mul_assoc]

private theorem listProdRat_pos (L : List Rat) (h : ∀ x ∈ L, 0 < x) : 0 < listProdRat L := by
  induction L with
  | nil => decide
  | cons x xs ih =>
    exact Rat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem listProdRat_map_congr {α : Type} (L : List α) (f g : α → Rat)
    (h : ∀ x ∈ L, f x = g x) :
    listProdRat (L.map f) = listProdRat (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listProdRat]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem listProdRat_map_ones {α : Type} (L : List α) :
    listProdRat (L.map (fun _ => (1 : Rat))) = 1 := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp [listProdRat, ih]

private theorem listProdRat_mul_eq_of_fin {d : Nat} (j : Fin d) (c₁ c₂ : Rat)
    (f g : Fin d → Rat) (hother : ∀ i : Fin d, i ≠ j → f i = g i)
    (hj : c₁ * f j = c₂ * g j) :
    c₁ * listProdRat ((List.finRange d).map f) =
      c₂ * listProdRat ((List.finRange d).map g) := by
  have hmem : j ∈ List.finRange d := List.mem_finRange j
  have hnd : (List.finRange d).Nodup := List.nodup_finRange d
  rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
  have hnotmem : j ∉ L₁ ++ L₂ := by
    rw [hL, List.nodup_append] at hnd
    rcases hnd with ⟨_, hnd2, hdisj⟩
    rw [List.nodup_cons] at hnd2
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hdisj j h1 j (by simp) rfl
    · exact hnd2.1 h2
  have hL1 : listProdRat (L₁.map f) = listProdRat (L₁.map g) := by
    apply listProdRat_map_congr
    intro i hi
    exact hother i (fun heq => hnotmem (heq ▸ List.mem_append_left L₂ hi))
  have hL2 : listProdRat (L₂.map f) = listProdRat (L₂.map g) := by
    apply listProdRat_map_congr
    intro i hi
    exact hother i (fun heq => hnotmem (heq ▸ List.mem_append_right L₁ hi))
  rw [hL, List.map_append, List.map_cons, listProdRat_append, listProdRat,
    List.map_append, List.map_cons, listProdRat_append, listProdRat, hL1, hL2]
  rw [rat_mul_left_comm c₁ (listProdRat (L₁.map g)), ← Rat.mul_assoc c₁ (f j),
    rat_mul_left_comm c₂ (listProdRat (L₁.map g)), ← Rat.mul_assoc c₂ (g j), hj]

private theorem listSumNat_append (a b : List Nat) :
    listSumNat (a ++ b) = listSumNat a + listSumNat b := by
  induction a with
  | nil => simp [listSumNat]
  | cons x xs ih => simp [listSumNat, ih, Nat.add_assoc]

private theorem listSumNat_eq_zero_iff (L : List Nat) :
    listSumNat L = 0 ↔ ∀ x ∈ L, x = 0 := by
  induction L with
  | nil => simp [listSumNat]
  | cons x xs ih =>
    simp only [listSumNat, List.mem_cons, forall_eq_or_imp, ← ih]
    omega

private theorem totalDeg_eq_zero_iff {d : Nat} (α : Fin d → Nat) :
    totalDeg α = 0 ↔ ∀ j : Fin d, α j = 0 := by
  unfold totalDeg
  rw [listSumNat_eq_zero_iff]
  constructor
  · intro h j
    exact h (α j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    exact h j

private theorem totalDeg_incAt {d : Nat} (α : Fin d → Nat) (j : Fin d) :
    totalDeg (incAt α j) = totalDeg α + 1 := by
  unfold totalDeg
  have hmem : j ∈ List.finRange d := List.mem_finRange j
  have hnd : (List.finRange d).Nodup := List.nodup_finRange d
  rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
  have hnotmem : j ∉ L₁ ++ L₂ := by
    rw [hL, List.nodup_append] at hnd
    rcases hnd with ⟨_, hnd2, hdisj⟩
    rw [List.nodup_cons] at hnd2
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hdisj j h1 j (by simp) rfl
    · exact hnd2.1 h2
  have hL1 : L₁.map (incAt α j) = L₁.map α := by
    apply List.map_congr_left
    intro i hi
    have hne : i ≠ j := fun heq => hnotmem (heq ▸ List.mem_append_left L₂ hi)
    simp [incAt, hne]
  have hL2 : L₂.map (incAt α j) = L₂.map α := by
    apply List.map_congr_left
    intro i hi
    have hne : i ≠ j := fun heq => hnotmem (heq ▸ List.mem_append_right L₁ hi)
    simp [incAt, hne]
  rw [hL, List.map_append, List.map_cons, listSumNat_append, listSumNat,
    List.map_append, List.map_cons, listSumNat_append, listSumNat, hL1, hL2]
  simp only [incAt, ↓reduceIte]
  omega

private theorem exists_pos_of_totalDeg_pos {d : Nat} (α : Fin d → Nat) (h : 0 < totalDeg α) :
    ∃ j : Fin d, 0 < α j := by
  have hex : ∃ j ∈ List.finRange d, 0 < α j := by
    have hpos : 0 < listSumNat ((List.finRange d).map α) := h
    generalize List.finRange d = L at hpos
    induction L with
    | nil => simp [listSumNat] at hpos
    | cons x xs ih =>
      simp only [List.map_cons, listSumNat] at hpos
      by_cases hx : 0 < α x
      · exact ⟨x, by simp, hx⟩
      · rcases ih (by omega) with ⟨y, hy, hypos⟩
        exact ⟨y, by simp [hy], hypos⟩
  rcases hex with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-! ## Section 2: Univariate Polynomial Algebra, FTC, and Integration by Parts -/

private def polyCoeff (p : List Rat) (n : Nat) : Rat :=
  p.getD n 0

private theorem polyCoeff_nil (n : Nat) : polyCoeff [] n = 0 := rfl

private theorem polyCoeff_cons_zero (a : Rat) (ps : List Rat) : polyCoeff (a :: ps) 0 = a := rfl

private theorem polyCoeff_cons_succ (a : Rat) (ps : List Rat) (n : Nat) :
    polyCoeff (a :: ps) (n + 1) = polyCoeff ps n := rfl

private theorem polyCoeff_add (p q : List Rat) (n : Nat) :
    polyCoeff (polyAdd1 p q) n = polyCoeff p n + polyCoeff q n := by
  induction p generalizing q n with
  | nil => simp [polyAdd1, polyCoeff, Rat.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd1, polyCoeff, Rat.add_zero]
    | cons b qs =>
      cases n with
      | zero => rfl
      | succ n => exact ih qs n

private theorem polyCoeff_scale (c : Rat) (p : List Rat) (n : Nat) :
    polyCoeff (polyScale1 c p) n = c * polyCoeff p n := by
  induction p generalizing n with
  | nil => simp [polyScale1, polyCoeff, Rat.mul_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

private theorem polyCoeff_derivPoly1Aux (k : Nat) (p : List Rat) (n : Nat) :
    polyCoeff (derivPoly1Aux k p) n = (((k + n : Nat) : Rat)) * polyCoeff p n := by
  induction p generalizing k n with
  | nil => simp [derivPoly1Aux, polyCoeff, Rat.mul_zero]
  | cons a ps ih =>
    cases n with
    | zero => simp [derivPoly1Aux, polyCoeff]
    | succ n =>
      simp only [derivPoly1Aux, polyCoeff_cons_succ]
      rw [ih (k + 1) n]
      have h : k + 1 + n = k + (n + 1) := by omega
      rw [h]

private theorem polyCoeff_derivPoly1 (p : List Rat) (n : Nat) :
    polyCoeff (derivPoly1 p) n = ((n + 1 : Nat) : Rat) * polyCoeff p (n + 1) := by
  cases p with
  | nil => simp [derivPoly1, polyCoeff, Rat.mul_zero]
  | cons a ps =>
    simp only [derivPoly1, polyCoeff_cons_succ]
    rw [polyCoeff_derivPoly1Aux 1 ps n]
    have h : 1 + n = n + 1 := by omega
    rw [h]

private theorem evalPoly1_add (p q : List Rat) (x : Rat) :
    evalPoly1 (polyAdd1 p q) x = evalPoly1 p x + evalPoly1 q x := by
  induction p generalizing q with
  | nil => simp [polyAdd1, evalPoly1, Rat.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd1, evalPoly1, Rat.add_zero]
    | cons b qs =>
      simp only [polyAdd1, evalPoly1, ih qs, Rat.mul_add]
      rw [Rat.add_assoc, rat_add_left_comm b (x * evalPoly1 ps x), ← Rat.add_assoc]

private theorem evalPoly1_scale (c : Rat) (p : List Rat) (x : Rat) :
    evalPoly1 (polyScale1 c p) x = c * evalPoly1 p x := by
  induction p with
  | nil => simp [polyScale1, evalPoly1, Rat.mul_zero]
  | cons a ps ih =>
    simp only [polyScale1, List.map_cons, evalPoly1, Rat.mul_add]
    rw [show evalPoly1 (ps.map (fun a => c * a)) x = evalPoly1 (polyScale1 c ps) x from rfl,
      ih, rat_mul_left_comm x c]

private theorem evalPoly1_mul (p q : List Rat) (x : Rat) :
    evalPoly1 (polyMul1 p q) x = evalPoly1 p x * evalPoly1 q x := by
  induction p with
  | nil => simp [polyMul1, evalPoly1, Rat.zero_mul]
  | cons a ps ih =>
    simp only [polyMul1, evalPoly1_add, evalPoly1_scale, evalPoly1, ih, Rat.zero_add,
      Rat.add_mul, Rat.mul_assoc]

private theorem evalPoly1_pow (p : List Rat) (n : Nat) (x : Rat) :
    evalPoly1 (polyPow1 p n) x = powRat (evalPoly1 p x) n := by
  induction n with
  | zero => simp [polyPow1, evalPoly1, powRat, Rat.mul_zero, Rat.add_zero]
  | succ n ih =>
    simp only [polyPow1, evalPoly1_mul, powRat, ih]

private theorem intMinusOneOneAux_add (k : Nat) (p q : List Rat) :
    intMinusOneOneAux k (polyAdd1 p q) = intMinusOneOneAux k p + intMinusOneOneAux k q := by
  induction p generalizing q k with
  | nil => simp [polyAdd1, intMinusOneOneAux, Rat.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd1, intMinusOneOneAux, Rat.add_zero]
    | cons b qs =>
      simp only [polyAdd1, intMinusOneOneAux, ih (k + 1) qs]
      by_cases h : k % 2 = 0
      · simp only [h, ↓reduceIte]
        rw [Rat.mul_add, rat_add_div, Rat.add_assoc,
          rat_add_left_comm (2 * b / ((k + 1 : Nat) : Rat)), ← Rat.add_assoc]
      · simp only [h, ↓reduceIte, Rat.zero_add]

private theorem intMinusOneOne_add (p q : List Rat) :
    intMinusOneOne (polyAdd1 p q) = intMinusOneOne p + intMinusOneOne q :=
  intMinusOneOneAux_add 0 p q

private theorem intMinusOneOneAux_scale (k : Nat) (c : Rat) (p : List Rat) :
    intMinusOneOneAux k (polyScale1 c p) = c * intMinusOneOneAux k p := by
  induction p generalizing k with
  | nil => simp [polyScale1, intMinusOneOneAux, Rat.mul_zero]
  | cons a ps ih =>
    simp only [polyScale1, List.map_cons, intMinusOneOneAux, Rat.mul_add]
    rw [show intMinusOneOneAux (k + 1) (ps.map (fun a => c * a)) =
        intMinusOneOneAux (k + 1) (polyScale1 c ps) from rfl, ih (k + 1)]
    by_cases h : k % 2 = 0
    · simp only [h, ↓reduceIte]
      rw [rat_mul_div_assoc, rat_mul_left_comm (2 : Rat) c a]
    · simp only [h, ↓reduceIte, Rat.mul_zero]

private theorem intMinusOneOne_scale (c : Rat) (p : List Rat) :
    intMinusOneOne (polyScale1 c p) = c * intMinusOneOne p :=
  intMinusOneOneAux_scale 0 c p

private theorem intMinusOneOneAux_eq_zero_of_all_zero (k : Nat) (p : List Rat)
    (h : ∀ n, polyCoeff p n = 0) : intMinusOneOneAux k p = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a ps ih =>
    have ha : a = 0 := h 0
    have hps : ∀ n, polyCoeff ps n = 0 := fun n => h (n + 1)
    simp only [intMinusOneOneAux, ha, Rat.mul_zero, rat_zero_div, ite_self, Rat.zero_add]
    exact ih (k + 1) hps

private theorem intMinusOneOneAux_congr (k : Nat) (p q : List Rat)
    (h : ∀ n, polyCoeff p n = polyCoeff q n) :
    intMinusOneOneAux k p = intMinusOneOneAux k q := by
  induction p generalizing q k with
  | nil =>
    symm
    exact intMinusOneOneAux_eq_zero_of_all_zero k q (fun n => (h n).symm)
  | cons a ps ih =>
    cases q with
    | nil =>
      exact intMinusOneOneAux_eq_zero_of_all_zero k (a :: ps) h
    | cons b qs =>
      have hab : a = b := h 0
      have htail : ∀ n, polyCoeff ps n = polyCoeff qs n := fun n => h (n + 1)
      simp only [intMinusOneOneAux, hab, ih (k + 1) qs htail]

private theorem intMinusOneOne_congr (p q : List Rat)
    (h : ∀ n, polyCoeff p n = polyCoeff q n) :
    intMinusOneOne p = intMinusOneOne q :=
  intMinusOneOneAux_congr 0 p q h

private theorem intMinusOneOneAux_derivPoly1Aux (k : Nat) (ps : List Rat) :
    intMinusOneOneAux k (derivPoly1Aux (k + 1) ps) =
      evalPoly1 ps 1 - powRat (-1) (k + 1) * evalPoly1 ps (-1) := by
  induction ps generalizing k with
  | nil =>
    simp [derivPoly1Aux, intMinusOneOneAux, evalPoly1, Rat.mul_zero, rat_sub_zero_self]
  | cons a ps ih =>
    simp only [derivPoly1Aux, intMinusOneOneAux, ih (k + 1), evalPoly1, Rat.one_mul]
    have hpos : ((k + 1 : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos k)
    by_cases heven : k % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hterm : (2 : Rat) * (((k + 1 : Nat) : Rat) * a) / ((k + 1 : Nat) : Rat) = 2 * a := by
        rw [rat_mul_left_comm (2 : Rat) ((k + 1 : Nat) : Rat) a,
          Rat.mul_comm ((k + 1 : Nat) : Rat) (2 * a),
          rat_mul_div_cancel_right (2 * a) _ hpos]
      have hp1 : powRat (-1) (k + 1) = -1 := powRat_neg_one_odd (k + 1) (by omega)
      have hp2 : powRat (-1) (k + 2) = 1 := powRat_neg_one_even (k + 2) (by omega)
      rw [hterm, hp1, hp2, Rat.one_mul, rat_neg_mul, Rat.one_mul, rat_neg_mul, Rat.one_mul,
        rat_sub_eq_add_neg, rat_sub_eq_add_neg, Rat.neg_neg]
      have h2a : (2 : Rat) * a = a + a := by
        rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul]
      rw [h2a, Rat.add_assoc, rat_add_left_comm a (evalPoly1 ps 1), ← Rat.add_assoc]
    · simp only [heven, ↓reduceIte, Rat.zero_add]
      have hp1 : powRat (-1) (k + 1) = 1 := powRat_neg_one_even (k + 1) (by omega)
      have hp2 : powRat (-1) (k + 2) = -1 := powRat_neg_one_odd (k + 2) (by omega)
      rw [hp1, hp2, Rat.one_mul, rat_neg_mul, Rat.one_mul, rat_sub_eq_add_neg,
        rat_sub_eq_add_neg, Rat.neg_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc,
        rat_add_left_comm (evalPoly1 ps 1) (-a), ← Rat.add_assoc a (-a),
        Rat.add_neg_cancel, Rat.zero_add]

private theorem ftc_poly1 (p : List Rat) :
    intMinusOneOne (derivPoly1 p) = evalPoly1 p 1 - evalPoly1 p (-1) := by
  cases p with
  | nil => simp [derivPoly1, intMinusOneOne, intMinusOneOneAux, evalPoly1, rat_sub_zero_self]
  | cons a ps =>
    unfold intMinusOneOne derivPoly1
    rw [intMinusOneOneAux_derivPoly1Aux 0 ps]
    simp only [evalPoly1, powRat, Rat.one_mul, Rat.mul_one]
    rw [rat_neg_mul, Rat.one_mul, rat_sub_eq_add_neg, rat_sub_eq_add_neg,
      Rat.neg_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc,
      rat_add_left_comm (evalPoly1 ps 1) (-a), ← Rat.add_assoc a (-a),
      Rat.add_neg_cancel, Rat.zero_add]

private theorem polyMul1_nil_right (p : List Rat) (n : Nat) :
    polyCoeff (polyMul1 p []) n = 0 := by
  induction p generalizing n with
  | nil => rfl
  | cons a ps ih =>
    simp only [polyMul1, polyScale1, List.map_nil, polyAdd1]
    cases n with
    | zero => rfl
    | succ n => exact ih n

private theorem polyMul1_add_left (p q r : List Rat) (n : Nat) :
    polyCoeff (polyMul1 (polyAdd1 p q) r) n =
      polyCoeff (polyMul1 p r) n + polyCoeff (polyMul1 q r) n := by
  induction p generalizing q n with
  | nil => simp [polyAdd1, polyMul1, polyCoeff, Rat.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd1, polyMul1, polyCoeff, Rat.add_zero]
    | cons b qs =>
      simp only [polyAdd1, polyMul1, polyCoeff_add, polyCoeff_scale]
      cases n with
      | zero =>
        simp only [polyCoeff_cons_zero, Rat.add_zero, Rat.add_mul]
      | succ n =>
        simp only [polyCoeff_cons_succ, ih qs n, Rat.add_mul]
        rw [Rat.add_assoc, rat_add_left_comm (b * polyCoeff r (n + 1)), ← Rat.add_assoc]

private theorem polyMul1_add_right (p q r : List Rat) (n : Nat) :
    polyCoeff (polyMul1 p (polyAdd1 q r)) n =
      polyCoeff (polyMul1 p q) n + polyCoeff (polyMul1 p r) n := by
  induction p generalizing n with
  | nil => simp [polyMul1, polyCoeff, Rat.add_zero]
  | cons a ps ih =>
    simp only [polyMul1, polyCoeff_add, polyCoeff_scale, Rat.mul_add]
    cases n with
    | zero => simp [polyCoeff_cons_zero, Rat.add_zero]
    | succ n =>
      simp only [polyCoeff_cons_succ, ih n]
      rw [Rat.add_assoc, rat_add_left_comm (a * polyCoeff r (n + 1)), ← Rat.add_assoc]

private theorem polyMul1_scale_left (c : Rat) (p q : List Rat) (n : Nat) :
    polyCoeff (polyMul1 (polyScale1 c p) q) n = c * polyCoeff (polyMul1 p q) n := by
  induction p generalizing n with
  | nil => simp [polyScale1, polyMul1, polyCoeff, Rat.mul_zero]
  | cons a ps ih =>
    simp only [polyScale1, List.map_cons, polyMul1, polyCoeff_add, Rat.mul_add]
    rw [show polyMul1 (ps.map (fun a => c * a)) q = polyMul1 (polyScale1 c ps) q from rfl,
      show List.map (fun a_1 => c * a * a_1) q = polyScale1 (c * a) q from rfl,
      show List.map (fun a_1 => a * a_1) q = polyScale1 a q from rfl,
      polyCoeff_scale, polyCoeff_scale, Rat.mul_assoc]
    cases n with
    | zero => simp [polyCoeff_cons_zero, Rat.mul_zero]
    | succ n => simp only [polyCoeff_cons_succ, ih n]

private theorem polyMul1_scale_right (c : Rat) (p q : List Rat) (n : Nat) :
    polyCoeff (polyMul1 p (polyScale1 c q)) n = c * polyCoeff (polyMul1 p q) n := by
  induction p generalizing n with
  | nil => simp [polyMul1, polyCoeff, Rat.mul_zero]
  | cons a ps ih =>
    simp only [polyMul1, polyCoeff_add, polyCoeff_scale, Rat.mul_add]
    rw [rat_mul_left_comm a c]
    cases n with
    | zero => simp [polyCoeff_cons_zero, Rat.mul_zero]
    | succ n => simp only [polyCoeff_cons_succ, ih n]

private theorem polyMul1_cons_zero_right (p q : List Rat) (n : Nat) :
    polyCoeff (polyMul1 p (0 :: q)) n = polyCoeff (0 :: polyMul1 p q) n := by
  induction p generalizing n with
  | nil =>
    cases n <;> rfl
  | cons a ps ih =>
    simp only [polyMul1, polyCoeff_add, polyCoeff_scale]
    cases n with
    | zero => simp [polyCoeff_cons_zero, Rat.mul_zero, Rat.add_zero]
    | succ n =>
      simp only [polyCoeff_cons_succ, ih n, polyCoeff_add, polyCoeff_scale]

private theorem polyMul1_comm (p q : List Rat) (n : Nat) :
    polyCoeff (polyMul1 p q) n = polyCoeff (polyMul1 q p) n := by
  induction p generalizing q n with
  | nil =>
    simp only [polyMul1, polyCoeff_nil]
    exact (polyMul1_nil_right q n).symm
  | cons a ps ih =>
    have hstep : ∀ q n, polyCoeff (polyMul1 q (a :: ps)) n =
        a * polyCoeff q n + polyCoeff (0 :: polyMul1 q ps) n := by
      intro q
      induction q with
      | nil => intro n; cases n <;> simp [polyMul1, polyCoeff, Rat.mul_zero, Rat.add_zero]
      | cons b qs ihq =>
        intro n
        simp only [polyMul1, polyCoeff_add, polyCoeff_scale]
        cases n with
        | zero => simp [polyCoeff_cons_zero, Rat.mul_comm, Rat.add_zero]
        | succ n =>
          simp only [polyCoeff_cons_succ, ihq n, polyCoeff_add, polyCoeff_scale]
          rw [rat_add_left_comm (b * polyCoeff ps n)]
    rw [hstep q n]
    simp only [polyMul1, polyCoeff_add, polyCoeff_scale]
    cases n with
    | zero => simp [polyCoeff_cons_zero]
    | succ n => simp only [polyCoeff_cons_succ, ih q n]

private theorem polyMul1_cons_zero_left (p q : List Rat) (n : Nat) :
    polyCoeff (polyMul1 (0 :: p) q) n = polyCoeff (0 :: polyMul1 p q) n := by
  simp only [polyMul1, polyCoeff_add, polyCoeff_scale, Rat.zero_mul, Rat.zero_add]

private theorem polyMul1_assoc (p q r : List Rat) (n : Nat) :
    polyCoeff (polyMul1 (polyMul1 p q) r) n = polyCoeff (polyMul1 p (polyMul1 q r)) n := by
  induction p generalizing n with
  | nil => simp [polyMul1, polyCoeff]
  | cons a ps ih =>
    simp only [polyMul1, polyMul1_add_left, polyMul1_scale_left, polyCoeff_add, polyCoeff_scale]
    cases n with
    | zero =>
      simp only [polyCoeff_cons_zero, Rat.zero_mul, Rat.add_zero]
    | succ n =>
      simp only [Rat.zero_mul, Rat.zero_add, polyCoeff_cons_succ, ih n]

private theorem polyMul1_one_left (p : List Rat) (n : Nat) :
    polyCoeff (polyMul1 [1] p) n = polyCoeff p n := by
  simp only [polyMul1, polyCoeff_add, polyCoeff_scale, Rat.one_mul]
  cases n <;> simp [polyCoeff, Rat.add_zero]

private theorem polyMul1_congr (p₁ p₂ q₁ q₂ : List Rat)
    (hp : ∀ n, polyCoeff p₁ n = polyCoeff p₂ n)
    (hq : ∀ n, polyCoeff q₁ n = polyCoeff q₂ n) :
    ∀ n, polyCoeff (polyMul1 p₁ q₁) n = polyCoeff (polyMul1 p₂ q₂) n := by
  have h1 : ∀ (a b c : List Rat), (∀ n, polyCoeff a n = polyCoeff b n) →
      ∀ n, polyCoeff (polyMul1 a c) n = polyCoeff (polyMul1 b c) n := by
    intro a b c hab
    induction a generalizing b with
    | nil =>
      intro n
      have hb : ∀ k, polyCoeff b k = 0 := fun k => (hab k).symm
      clear hab
      revert hb
      induction b generalizing n with
      | nil => intro _; rfl
      | cons x xs ihb =>
        intro hb
        have hx : x = 0 := hb 0
        have hxs : ∀ k, polyCoeff xs k = 0 := fun k => hb (k + 1)
        simp only [polyMul1, hx, polyCoeff_add, polyCoeff_scale, Rat.zero_mul, Rat.zero_add]
        cases n with
        | zero => rfl
        | succ n => exact ihb n hxs
    | cons x xs iha =>
      cases b with
      | nil =>
        intro n
        have hx : x = 0 := hab 0
        have hxs : ∀ k, polyCoeff xs k = 0 := fun k => hab (k + 1)
        simp only [polyMul1, hx, polyCoeff_add, polyCoeff_scale, Rat.zero_mul, Rat.zero_add]
        cases n with
        | zero => rfl
        | succ n => exact iha [] hxs n
      | cons y ys =>
        intro n
        have hxy : x = y := hab 0
        have htail : ∀ k, polyCoeff xs k = polyCoeff ys k := fun k => hab (k + 1)
        simp only [polyMul1, hxy, polyCoeff_add, polyCoeff_scale]
        cases n with
        | zero => rfl
        | succ n => simp only [polyCoeff_cons_succ, iha ys htail n]
  intro n
  rw [h1 p₁ p₂ q₁ hp n, polyMul1_comm p₂ q₁ n, h1 q₁ q₂ p₂ hq n, polyMul1_comm q₂ p₂ n]

private theorem derivPoly1_cons_zero (p : List Rat) (n : Nat) :
    polyCoeff (derivPoly1 (0 :: p)) n = polyCoeff (polyAdd1 p (0 :: derivPoly1 p)) n := by
  rw [polyCoeff_derivPoly1, polyCoeff_cons_succ, polyCoeff_add]
  cases n with
  | zero => simp [polyCoeff_cons_zero, Rat.one_mul, Rat.add_zero]
  | succ n =>
    rw [polyCoeff_cons_succ, polyCoeff_derivPoly1]
    have hnat : ((n + 1 + 1 : Nat) : Rat) = 1 + ((n + 1 : Nat) : Rat) := by
      have : n + 1 + 1 = 1 + (n + 1) := by omega
      rw [this, rat_natCast_add]; rfl
    rw [hnat, Rat.add_mul, Rat.one_mul]

private theorem derivPoly1_add (p q : List Rat) (n : Nat) :
    polyCoeff (derivPoly1 (polyAdd1 p q)) n =
      polyCoeff (derivPoly1 p) n + polyCoeff (derivPoly1 q) n := by
  rw [polyCoeff_derivPoly1, polyCoeff_add, Rat.mul_add, ← polyCoeff_derivPoly1,
    ← polyCoeff_derivPoly1]

private theorem derivPoly1_scale (c : Rat) (p : List Rat) (n : Nat) :
    polyCoeff (derivPoly1 (polyScale1 c p)) n = c * polyCoeff (derivPoly1 p) n := by
  rw [polyCoeff_derivPoly1, polyCoeff_scale, rat_mul_left_comm, ← polyCoeff_derivPoly1]

private theorem derivPoly1_mul (u v : List Rat) (n : Nat) :
    polyCoeff (derivPoly1 (polyMul1 u v)) n =
      polyCoeff (polyAdd1 (polyMul1 (derivPoly1 u) v) (polyMul1 u (derivPoly1 v))) n := by
  induction u generalizing n with
  | nil => simp [polyMul1, derivPoly1, polyAdd1, polyCoeff]
  | cons a us ih =>
    simp only [polyMul1]
    rw [derivPoly1_add, derivPoly1_scale, derivPoly1_cons_zero, polyCoeff_add]
    have hdu : ∀ k, polyCoeff (derivPoly1 (a :: us)) k =
        polyCoeff (polyAdd1 us (0 :: derivPoly1 us)) k := fun k => by
      rw [polyCoeff_derivPoly1, polyCoeff_cons_succ]
      have h0 := derivPoly1_cons_zero us k
      rw [polyCoeff_derivPoly1, polyCoeff_cons_succ] at h0
      exact h0
    rw [polyCoeff_add, polyMul1_congr (derivPoly1 (a :: us)) (polyAdd1 us (0 :: derivPoly1 us)) v v
      hdu (fun _ => rfl), polyMul1_add_left]
    simp only [polyMul1, polyCoeff_add, polyCoeff_scale]
    cases n with
    | zero =>
      simp only [polyCoeff_cons_zero, Rat.zero_mul, Rat.add_zero]
      rw [Rat.add_comm]
    | succ n =>
      rw [polyCoeff_cons_succ, ih n, polyCoeff_add, Rat.zero_mul, Rat.zero_add,
        polyCoeff_cons_succ, polyCoeff_cons_succ]
      rw [rat_add_left_comm (a * polyCoeff (derivPoly1 v) (n + 1))
          (polyCoeff (polyMul1 us v) (n + 1)),
        rat_add_left_comm (a * polyCoeff (derivPoly1 v) (n + 1))
          (polyCoeff (polyMul1 (derivPoly1 us) v) n),
        ← Rat.add_assoc (polyCoeff (polyMul1 us v) (n + 1))]

private theorem intMinusOneOne_ibp (u v : List Rat) :
    intMinusOneOne (polyMul1 u (derivPoly1 v)) =
      evalPoly1 u 1 * evalPoly1 v 1 - evalPoly1 u (-1) * evalPoly1 v (-1) -
        intMinusOneOne (polyMul1 (derivPoly1 u) v) := by
  have hftc := ftc_poly1 (polyMul1 u v)
  rw [evalPoly1_mul, evalPoly1_mul] at hftc
  have hprod : intMinusOneOne (derivPoly1 (polyMul1 u v)) =
      intMinusOneOne (polyMul1 (derivPoly1 u) v) + intMinusOneOne (polyMul1 u (derivPoly1 v)) := by
    rw [intMinusOneOne_congr _ _ (derivPoly1_mul u v), intMinusOneOne_add]
  rw [hprod] at hftc
  have hsub := congrArg (fun z => z - intMinusOneOne (polyMul1 (derivPoly1 u) v)) hftc
  rw [← hsub, Rat.add_comm, rat_sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

/-! ## Section 3: 1D Dunkl Integral Formula (Dunkl 1991) -/

private def evenKernel (k : Nat) : List Rat :=
  polyPow1 [1, 0, -1] (k - 1)

private theorem polyPow1_mul_comm (p q : List Rat) (m : Nat) :
    ∀ n, polyCoeff (polyMul1 (polyPow1 p m) (polyPow1 q m)) n =
      polyCoeff (polyPow1 (polyMul1 p q) m) n := by
  induction m with
  | zero =>
    intro n
    simp [polyPow1, polyMul1_one_left]
  | succ m ih =>
    intro n
    simp only [polyPow1]
    have hmid : ∀ r, polyCoeff (polyMul1 (polyPow1 p m) (polyMul1 q (polyPow1 q m))) r =
        polyCoeff (polyMul1 q (polyPow1 (polyMul1 p q) m)) r := fun r => by
      rw [polyMul1_comm (polyPow1 p m), polyMul1_assoc]
      exact polyMul1_congr q q _ _ (fun _ => rfl)
        (fun s => (polyMul1_comm (polyPow1 q m) (polyPow1 p m) s).trans (ih s)) r
    rw [polyMul1_assoc, polyMul1_congr p p _ _ (fun _ => rfl) hmid, ← polyMul1_assoc]

private theorem dunklWeightPoly_coeff (k : Nat) (hk : 1 ≤ k) :
    ∀ n, polyCoeff (dunklWeightPoly k) n =
      polyCoeff (polyMul1 (evenKernel k) [1, 1]) n := by
  intro n
  unfold dunklWeightPoly evenKernel
  have hk_eq : k = (k - 1) + 1 := by omega
  have hpow : polyPow1 [1, 1] k = polyMul1 [1, 1] (polyPow1 [1, 1] (k - 1)) := by
    rw [hk_eq]; rfl
  rw [hpow]
  rw [← polyMul1_assoc]
  rw [polyMul1_congr _ _ _ _ (polyMul1_comm (polyPow1 [1, -1] (k - 1)) [1, 1]) (fun _ => rfl)]
  rw [polyMul1_assoc [1, 1], polyMul1_comm [1, 1]]
  rw [polyMul1_congr _ _ _ _ (polyPow1_mul_comm [1, -1] [1, 1] (k - 1)) (fun _ => rfl)]
  have h1m : polyMul1 [1, -1] [1, 1] = [1, 0, -1] := by
    simp [polyMul1, polyScale1, polyAdd1, Rat.one_mul, Rat.add_zero, rat_neg_mul,
      Rat.add_neg_cancel]
  rw [h1m]

private theorem polyCoeff_monomial1 (m n : Nat) :
    polyCoeff (monomial1 m) n = if n = m then 1 else 0 := by
  unfold monomial1
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ _ => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    cases n with
    | zero => simp [polyCoeff_cons_zero]
    | succ n =>
      rw [polyCoeff_cons_succ, ih n]
      by_cases h : n = m
      · subst h; simp
      · simp [h]

private theorem polyMul1_monomial1 (m : Nat) (p : List Rat) (n : Nat) :
    polyCoeff (polyMul1 (monomial1 m) p) n = if m ≤ n then polyCoeff p (n - m) else 0 := by
  induction m generalizing n with
  | zero =>
    simp [monomial1, polyMul1_one_left]
  | succ m ih =>
    have hcons : monomial1 (m + 1) = 0 :: monomial1 m := rfl
    rw [hcons, polyMul1_cons_zero_left]
    cases n with
    | zero => simp [polyCoeff_cons_zero]
    | succ n =>
      rw [polyCoeff_cons_succ, ih n]
      by_cases h : m ≤ n
      · have h1 : m + 1 ≤ n + 1 := by omega
        have h2 : n + 1 - (m + 1) = n - m := by omega
        simp [h, h1, h2]
      · have h1 : ¬ (m + 1 ≤ n + 1) := by omega
        simp [h, h1]

private theorem polyCoeff_polySubstScale1Aux (x : Rat) (k : Nat) (p : List Rat) (n : Nat) :
    polyCoeff (polySubstScale1Aux x k p) n = polyCoeff p n * powRat x (k + n) := by
  induction p generalizing k n with
  | nil => simp [polySubstScale1Aux, polyCoeff, Rat.zero_mul]
  | cons a ps ih =>
    cases n with
    | zero => simp [polySubstScale1Aux, polyCoeff]
    | succ n =>
      simp only [polySubstScale1Aux, polyCoeff_cons_succ]
      rw [ih (k + 1) n]
      have h : k + 1 + n = k + (n + 1) := by omega
      rw [h]

private theorem polySubstScale1_monomial1 (x : Rat) (m : Nat) (n : Nat) :
    polyCoeff (polySubstScale1 x (monomial1 m)) n =
      polyCoeff (polyScale1 (powRat x m) (monomial1 m)) n := by
  unfold polySubstScale1
  rw [polyCoeff_polySubstScale1Aux, polyCoeff_scale, polyCoeff_monomial1, Nat.zero_add]
  by_cases h : n = m
  · subst h; simp [Rat.one_mul, Rat.mul_one]
  · simp [h, Rat.zero_mul, Rat.mul_zero]

private theorem intMinusOneOneAux_odd_zero (k : Nat) (p : List Rat)
    (hodd : ∀ n, (k + n) % 2 = 0 → polyCoeff p n = 0) :
    intMinusOneOneAux k p = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a ps ih =>
    simp only [intMinusOneOneAux]
    have hps : ∀ n, (k + 1 + n) % 2 = 0 → polyCoeff ps n = 0 := fun n hn =>
      hodd (n + 1) (by omega)
    rw [ih (k + 1) hps, Rat.add_zero]
    by_cases hk : k % 2 = 0
    · have ha : a = 0 := hodd 0 (by omega)
      simp [hk, ha, Rat.mul_zero, rat_zero_div]
    · simp [hk]

private theorem even_mul_even_aux (L : Nat) :
    ∀ (p q : List Rat), p.length ≤ L →
      (∀ n, n % 2 = 1 → polyCoeff p n = 0) →
      (∀ n, n % 2 = 1 → polyCoeff q n = 0) →
      ∀ n, n % 2 = 1 → polyCoeff (polyMul1 p q) n = 0 := by
  induction L with
  | zero =>
    intro p _ hlen _ _ n _
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro p q hlen hp hq n hn
    match p with
    | [] => rfl
    | [a] =>
      simp only [polyMul1, polyCoeff_add, polyCoeff_scale, hq n hn, Rat.mul_zero, Rat.zero_add]
      cases n <;> rfl
    | a :: b :: ps =>
      have hb : b = 0 := hp 1 (by omega)
      have hps : ∀ k, k % 2 = 1 → polyCoeff ps k = 0 := fun k hk => hp (k + 2) (by omega)
      have hlen' : ps.length ≤ L := by simp at hlen; omega
      simp only [polyMul1, polyCoeff_add, polyCoeff_scale, hq n hn, Rat.mul_zero, Rat.zero_add]
      cases n with
      | zero => omega
      | succ n =>
        rw [polyCoeff_cons_succ]
        simp only [hb, polyCoeff_add, polyCoeff_scale, Rat.zero_mul, Rat.zero_add]
        cases n with
        | zero => rfl
        | succ n =>
          rw [polyCoeff_cons_succ]
          exact ih ps q hlen' hps hq n (by omega)

private theorem even_evenKernel (k : Nat) :
    ∀ n, n % 2 = 1 → polyCoeff (evenKernel k) n = 0 := by
  unfold evenKernel
  generalize k - 1 = m
  induction m with
  | zero =>
    intro n hn
    cases n with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    exact even_mul_even_aux 3 [1, 0, -1] (polyPow1 [1, 0, -1] m) (by decide)
      (fun n hn => by
        cases n with
        | zero => omega
        | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
            cases n with
            | zero => omega
            | succ _ => rfl) ih

private theorem derivPoly1_pow_one_sub_sq (k : Nat) :
    ∀ n, polyCoeff (derivPoly1 (polyPow1 [1, 0, -1] k)) n =
      polyCoeff (polyScale1 (-((2 * k : Nat) : Rat))
        (polyMul1 [0, 1] (polyPow1 [1, 0, -1] (k - 1)))) n := by
  induction k with
  | zero =>
    intro n
    simp only [polyPow1, derivPoly1, derivPoly1Aux, polyCoeff_nil, polyCoeff_scale]
    have h0 : (-((2 * 0 : Nat) : Rat)) = 0 := by
      rw [Nat.mul_zero]; rfl
    rw [h0, Rat.zero_mul]
  | succ k ih =>
    intro n
    simp only [polyPow1, derivPoly1_mul, polyCoeff_add]
    have hd : ∀ m, polyCoeff (derivPoly1 [1, 0, -1]) m =
        polyCoeff (polyScale1 (-2 : Rat) [0, 1]) m := by
      intro m
      cases m with
      | zero => simp [derivPoly1, derivPoly1Aux, polyScale1, polyCoeff, Rat.mul_zero]
      | succ m =>
        cases m with
        | zero =>
          simp [derivPoly1, derivPoly1Aux, polyScale1, polyCoeff, rat_mul_neg, Rat.mul_one]
        | succ _ => rfl
    rw [polyMul1_congr _ _ _ _ hd (fun _ => rfl), polyMul1_scale_left]
    rw [polyMul1_congr _ _ _ _ (fun _ => rfl) ih, polyMul1_scale_right]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.sub_self, polyPow1]
      have h0 : (-((0 : Nat) : Rat)) = 0 := rfl
      rw [h0, Rat.zero_mul, Rat.add_zero, polyCoeff_scale, polyMul1_comm [0, 1] [1],
        polyMul1_one_left]
      have h2 : (-((2 * 1 : Nat) : Rat)) = -2 := rfl
      rw [h2]
    | succ k =>
      have hksub : k + 1 - 1 = k := by omega
      rw [hksub]
      have hassoc : polyCoeff (polyMul1 [1, 0, -1] (polyMul1 [0, 1] (polyPow1 [1, 0, -1] k))) n =
          polyCoeff (polyMul1 [0, 1] (polyPow1 [1, 0, -1] (k + 1))) n := by
        rw [← polyMul1_assoc,
          polyMul1_congr _ _ _ _ (polyMul1_comm [1, 0, -1] [0, 1]) (fun _ => rfl),
          polyMul1_assoc]
        rfl
      rw [hassoc, ← Rat.add_mul, polyCoeff_scale]
      have hsum : (-2 : Rat) + -((2 * (k + 1) : Nat) : Rat) = -((2 * (k + 2) : Nat) : Rat) := by
        have h1 : 2 * (k + 2) = 2 + 2 * (k + 1) := by omega
        rw [h1, rat_natCast_add, Rat.neg_add]
        rfl
      rw [hsum]
      have hk2 : k + 2 - 1 = k + 1 := by omega
      rw [hk2]

private theorem derivPoly1_monomial1 (m : Nat) :
    ∀ n, polyCoeff (derivPoly1 (monomial1 (m + 1))) n =
      polyCoeff (polyScale1 ((m + 1 : Nat) : Rat) (monomial1 m)) n := by
  intro n
  rw [polyCoeff_derivPoly1, polyCoeff_scale, polyCoeff_monomial1, polyCoeff_monomial1]
  by_cases h : n = m
  · subst h; simp
  · simp [h, Rat.mul_zero]

private def evenMoment (m k : Nat) : Rat :=
  intMinusOneOne (polyMul1 (monomial1 (2 * m)) (evenKernel k))

private theorem evenMoment_step (m k : Nat) (hk : 1 ≤ k) :
    (((2 * m + 1 : Nat) : Rat) + 2 * (k : Rat)) * evenMoment (m + 1) k =
      ((2 * m + 1 : Nat) : Rat) * evenMoment m k := by
  have hibp := intMinusOneOne_ibp (monomial1 (2 * m + 1)) (polyPow1 [1, 0, -1] k)
  have hv1 : evalPoly1 (polyPow1 [1, 0, -1] k) 1 = 0 := by
    rw [evalPoly1_pow]
    have h0 : evalPoly1 [1, 0, -1] 1 = 0 := by
      simp [evalPoly1, Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.one_mul,
        Rat.add_neg_cancel]
    rw [h0]
    cases k with
    | zero => omega
    | succ k => simp [powRat, Rat.zero_mul]
  have hvm1 : evalPoly1 (polyPow1 [1, 0, -1] k) (-1) = 0 := by
    rw [evalPoly1_pow]
    have h0 : evalPoly1 [1, 0, -1] (-1) = 0 := by
      simp [evalPoly1, Rat.mul_zero, Rat.add_zero, Rat.zero_add, rat_mul_neg,
        Rat.neg_neg, Rat.add_neg_cancel]
    rw [h0]
    cases k with
    | zero => omega
    | succ k => simp [powRat, Rat.zero_mul]
  rw [hv1, hvm1, Rat.mul_zero, Rat.mul_zero] at hibp
  rw [rat_sub_zero_self] at hibp
  have hlhs : intMinusOneOne (polyMul1 (monomial1 (2 * m + 1)) (derivPoly1 (polyPow1 [1, 0, -1] k))) =
      (-((2 * k : Nat) : Rat)) * evenMoment (m + 1) k := by
    rw [intMinusOneOne_congr _ _ (polyMul1_congr _ _ _ _ (fun _ => rfl) (derivPoly1_pow_one_sub_sq k))]
    rw [intMinusOneOne_congr _ _ (fun n => (polyMul1_scale_right _ _ _ n).trans (polyCoeff_scale _ _ n).symm)]
    rw [intMinusOneOne_scale]
    congr 1
    unfold evenMoment evenKernel
    apply intMinusOneOne_congr
    intro n
    rw [← polyMul1_assoc]
    apply polyMul1_congr _ _ _ _ _ (fun _ => rfl)
    intro r
    rw [polyMul1_monomial1, polyCoeff_monomial1]
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2]
    by_cases hr : 2 * m + 1 ≤ r
    · simp only [hr, ↓reduceIte]
      cases hdiff : r - (2 * m + 1) with
      | zero =>
        have : r ≠ 2 * m + 1 + 1 := by omega
        simp [this]; rfl
      | succ d =>
        cases d with
        | zero =>
          have : r = 2 * m + 1 + 1 := by omega
          simp [this]; rfl
        | succ _ =>
          have : r ≠ 2 * m + 1 + 1 := by omega
          simp [this]; rfl
    · have : r ≠ 2 * m + 1 + 1 := by omega
      simp [hr, this]
  have hrhs : intMinusOneOne (polyMul1 (derivPoly1 (monomial1 (2 * m + 1))) (polyPow1 [1, 0, -1] k)) =
      ((2 * m + 1 : Nat) : Rat) * (evenMoment m k - evenMoment (m + 1) k) := by
    rw [intMinusOneOne_congr _ _ (polyMul1_congr _ _ _ _ (derivPoly1_monomial1 (2 * m)) (fun _ => rfl))]
    rw [intMinusOneOne_congr _ _ (fun n => (polyMul1_scale_left _ _ _ n).trans (polyCoeff_scale _ _ n).symm)]
    rw [intMinusOneOne_scale]
    congr 1
    have hk_eq : k = (k - 1) + 1 := by omega
    have hsplit : ∀ n, polyCoeff (polyMul1 (monomial1 (2 * m)) (polyPow1 [1, 0, -1] k)) n =
        polyCoeff (polyAdd1 (polyMul1 (monomial1 (2 * m)) (evenKernel k))
          (polyScale1 (-1 : Rat) (polyMul1 (monomial1 (2 * (m + 1))) (evenKernel k)))) n := by
      intro n
      unfold evenKernel
      have hpow : polyPow1 [1, 0, -1] k = polyMul1 [1, 0, -1] (polyPow1 [1, 0, -1] (k - 1)) := by
        rw [hk_eq]; rfl
      rw [hpow]
      rw [← polyMul1_assoc]
      have h101 : ∀ r, polyCoeff (polyMul1 (monomial1 (2 * m)) [1, 0, -1]) r =
          polyCoeff (polyAdd1 (monomial1 (2 * m)) (polyScale1 (-1 : Rat) (monomial1 (2 * (m + 1))))) r := by
        intro r
        rw [polyMul1_monomial1, polyCoeff_add, polyCoeff_scale, polyCoeff_monomial1, polyCoeff_monomial1]
        by_cases h1 : r = 2 * m
        · subst h1
          have h2 : 2 * m ≠ 2 * (m + 1) := by omega
          simp [h2, Rat.mul_zero, Rat.add_zero]; rfl
        · by_cases h2 : r = 2 * (m + 1)
          · subst h2
            have hle : 2 * m ≤ 2 * (m + 1) := by omega
            have hdiff : 2 * (m + 1) - 2 * m = 2 := by omega
            simp [h1, hle, hdiff, Rat.mul_one, Rat.zero_add]; rfl
          · by_cases hle : 2 * m ≤ r
            · simp only [hle, ↓reduceIte, h1, h2, Rat.mul_zero, Rat.add_zero]
              cases hd : r - 2 * m with
              | zero => omega
              | succ d =>
                cases d with
                | zero => rfl
                | succ d' =>
                  cases d' with
                  | zero => omega
                  | succ _ => rfl
            · simp [hle, h1, h2, Rat.mul_zero, Rat.add_zero]
      rw [polyMul1_congr _ _ _ _ h101 (fun _ => rfl), polyMul1_add_left, polyMul1_scale_left,
        polyCoeff_add, polyCoeff_scale]
    rw [intMinusOneOne_congr _ _ hsplit, intMinusOneOne_add, intMinusOneOne_scale,
      rat_neg_mul, Rat.one_mul, ← rat_sub_eq_add_neg]
    rfl
  rw [hlhs, hrhs] at hibp
  have h0sub : (0 : Rat) - ((2 * m + 1 : Nat) : Rat) * (evenMoment m k - evenMoment (m + 1) k) =
      -((2 * m + 1 : Nat) : Rat) * (evenMoment m k - evenMoment (m + 1) k) := by
    rw [rat_sub_eq_add_neg, Rat.zero_add, rat_neg_mul]
  rw [h0sub] at hibp
  have hneg := congrArg (fun z => -z) hibp
  rw [rat_neg_mul, Rat.neg_neg, rat_neg_mul, Rat.neg_neg, rat_mul_sub] at hneg
  have hadd := congrArg (fun z => z + ((2 * m + 1 : Nat) : Rat) * evenMoment (m + 1) k) hneg
  rw [rat_sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
    Rat.add_comm, ← Rat.add_mul, rat_natCast_mul] at hadd
  exact hadd

private theorem evenMoment_zero_pos (k : Nat) (hk : 1 ≤ k) :
    0 < evenMoment 0 k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h : evenMoment 0 1 = 2 := by
        have hk1 : evenKernel 1 = [1] := rfl
        have hm0 : monomial1 0 = [1] := rfl
        unfold evenMoment
        rw [hk1, hm0, intMinusOneOne_congr _ [1] (polyMul1_one_left [1])]
        change (2 : Rat) * 1 / 1 + 0 = 2
        rw [Rat.mul_one, Rat.add_zero, ← Rat.mul_one ((2 : Rat) / 1),
          rat_mul_div_cancel 2 1 (by decide)]
      rw [h]; decide
    | succ k =>
      have hprev : 0 < evenMoment 0 (k + 1) := ih (by omega)
      have hstep := evenMoment_step 0 (k + 1) (by omega)
      have hrel : evenMoment 0 (k + 2) = evenMoment 0 (k + 1) - evenMoment 1 (k + 1) := by
        unfold evenMoment evenKernel
        have h1 : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
        rw [h1]
        have hsplit : ∀ n, polyCoeff (polyMul1 (monomial1 0) (polyPow1 [1, 0, -1] ((k + 1 - 1) + 1))) n =
            polyCoeff (polyAdd1 (polyMul1 (monomial1 0) (polyPow1 [1, 0, -1] (k + 1 - 1)))
              (polyScale1 (-1 : Rat) (polyMul1 (monomial1 2) (polyPow1 [1, 0, -1] (k + 1 - 1))))) n := by
          intro n
          have hm0 : monomial1 0 = [1] := rfl
          simp only [polyPow1]
          rw [hm0, polyMul1_one_left, polyCoeff_add, polyCoeff_scale, polyMul1_one_left]
          have h101 : ∀ r, polyCoeff (polyMul1 [1, 0, -1] (polyPow1 [1, 0, -1] (k + 1 - 1))) r =
              polyCoeff (polyAdd1 (polyPow1 [1, 0, -1] (k + 1 - 1))
                (polyScale1 (-1 : Rat) (polyMul1 (monomial1 2) (polyPow1 [1, 0, -1] (k + 1 - 1))))) r := by
            intro r
            have h0 : ∀ t, polyCoeff [1, 0, -1] t =
                polyCoeff (polyAdd1 (monomial1 0) (polyScale1 (-1 : Rat) (monomial1 2))) t := by
              intro t
              cases t with
              | zero => simp [polyCoeff, polyAdd1, polyScale1, monomial1, Rat.mul_zero, Rat.add_zero]
              | succ t =>
                cases t with
                | zero => simp [polyCoeff, polyAdd1, polyScale1, monomial1, Rat.mul_zero]
                | succ t =>
                  cases t with
                  | zero => simp [polyCoeff, polyAdd1, polyScale1, monomial1, Rat.mul_one]
                  | succ _ => rfl
            rw [polyMul1_congr _ _ _ _ h0 (fun _ => rfl), polyMul1_add_left, hm0,
              polyMul1_one_left, polyMul1_scale_left, polyCoeff_add, polyCoeff_scale]
          rw [h101 n, polyCoeff_add, polyCoeff_scale]
        rw [intMinusOneOne_congr _ _ hsplit, intMinusOneOne_add, intMinusOneOne_scale,
          rat_neg_mul, Rat.one_mul, ← rat_sub_eq_add_neg]
      have hden_pos : (0 : Rat) < ((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat) :=
        rat_add_pos_of_pos_of_nonneg (rat_natCast_pos 0)
          (Rat.mul_nonneg (by decide) (Rat.le_of_lt (rat_natCast_pos k)))
      have hden_ne : ((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat) ≠ 0 :=
        rat_ne_zero_of_pos hden_pos
      have hm1 : evenMoment 1 (k + 1) =
          evenMoment 0 (k + 1) / (((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat)) := by
        have h1 : ((2 * 0 + 1 : Nat) : Rat) = 1 := by decide
        rw [h1, Rat.one_mul] at hstep
        exact rat_eq_div_of_mul_eq hden_ne hstep
      rw [hrel, hm1]
      have h2k_pos : (0 : Rat) < 2 * ((k + 1 : Nat) : Rat) :=
        Rat.mul_pos (by decide) (rat_natCast_pos k)
      have heq : evenMoment 0 (k + 1) - evenMoment 0 (k + 1) / (((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat)) =
          (2 * ((k + 1 : Nat) : Rat) / (((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat))) * evenMoment 0 (k + 1) := by
        have hfac : (1 : Rat) - 1 / (((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat)) =
            2 * ((k + 1 : Nat) : Rat) / (((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat)) := by
          have hmul : (((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat)) *
              ((1 : Rat) - 1 / (((1 : Nat) : Rat) + 2 * ((k + 1 : Nat) : Rat))) =
              2 * ((k + 1 : Nat) : Rat) := by
            rw [rat_mul_sub, Rat.mul_one, rat_mul_div_cancel_left 1 _ hden_ne]
            have h1 : ((1 : Nat) : Rat) = 1 := by decide
            rw [h1, rat_sub_eq_add_neg, Rat.add_comm (1 : Rat), Rat.add_assoc,
              Rat.add_neg_cancel, Rat.add_zero]
          exact rat_eq_div_of_mul_eq hden_ne hmul
        rw [← hfac, rat_sub_mul, Rat.one_mul, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      rw [heq]
      exact Rat.mul_pos (rat_div_pos h2k_pos hden_pos) hprev

private theorem evenMoment_closed (m k : Nat) (hk : 1 ≤ k) :
    evenMoment m k =
      listProdRat ((List.range m).map (fun j =>
        ((2 * j + 1 : Nat) : Rat) / (((2 * j + 1 : Nat) : Rat) + 2 * (k : Rat)))) *
      evenMoment 0 k := by
  induction m with
  | zero => simp [listProdRat, Rat.one_mul]
  | succ m ih =>
    have hstep := evenMoment_step m k hk
    have hk_pos : (0 : Rat) < (k : Rat) := by
      have h1 : k = (k - 1) + 1 := by omega
      rw [h1]
      exact rat_natCast_pos (k - 1)
    have hden_pos : (0 : Rat) < ((2 * m + 1 : Nat) : Rat) + 2 * (k : Rat) :=
      rat_add_pos_of_pos_of_nonneg (rat_natCast_pos (2 * m))
        (Rat.mul_nonneg (by decide) (Rat.le_of_lt hk_pos))
    have hden_ne : ((2 * m + 1 : Nat) : Rat) + 2 * (k : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
    have hdiv : evenMoment (m + 1) k =
        (((2 * m + 1 : Nat) : Rat) / (((2 * m + 1 : Nat) : Rat) + 2 * (k : Rat))) * evenMoment m k := by
      have h1 := rat_eq_div_of_mul_eq hden_ne hstep
      rw [h1, Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (evenMoment m k), ← Rat.mul_assoc]
    rw [hdiv, ih, List.range_succ, List.map_append, listProdRat_append]
    simp only [List.map_cons, List.map_nil, listProdRat, Rat.mul_one]
    rw [← Rat.mul_assoc, Rat.mul_comm (((2 * m + 1 : Nat) : Rat) / _)]

private theorem intMinusOneOne_monomial_weight (n k : Nat) (hk : 1 ≤ k) :
    intMinusOneOne (polyMul1 (monomial1 n) (dunklWeightPoly k)) =
      dunklCoeff1D (k : Rat) n * evenMoment 0 k := by
  have hsplit : ∀ r, polyCoeff (polyMul1 (monomial1 n) (dunklWeightPoly k)) r =
      polyCoeff (polyAdd1 (polyMul1 (monomial1 n) (evenKernel k))
        (polyMul1 (monomial1 (n + 1)) (evenKernel k))) r := by
    intro r
    rw [polyMul1_congr _ _ _ _ (fun _ => rfl) (dunklWeightPoly_coeff k hk)]
    have h11 : ∀ t, polyCoeff [1, 1] t = polyCoeff (polyAdd1 (monomial1 0) (monomial1 1)) t := by
      intro t
      cases t with
      | zero => simp [polyCoeff, polyAdd1, monomial1, Rat.add_zero]
      | succ t =>
        cases t with
        | zero => simp [polyCoeff, polyAdd1, monomial1]
        | succ _ => rfl
    have hshift : ∀ t, polyCoeff (polyMul1 (monomial1 1) (monomial1 n)) t =
        polyCoeff (monomial1 (n + 1)) t := by
      intro t
      rw [polyMul1_monomial1, polyCoeff_monomial1, polyCoeff_monomial1]
      by_cases h1 : 1 ≤ t
      · simp only [h1, ↓reduceIte]
        by_cases h2 : t - 1 = n
        · have : t = n + 1 := by omega
          simp [this]
        · have : t ≠ n + 1 := by omega
          simp [h2, this]
      · have : t ≠ n + 1 := by omega
        simp [h1, this]
    have hmul11 : ∀ t, polyCoeff (polyMul1 (monomial1 n) [1, 1]) t =
        polyCoeff (polyAdd1 (monomial1 n) (monomial1 (n + 1))) t := by
      intro t
      have hm0 : monomial1 0 = [1] := rfl
      rw [polyMul1_congr _ _ _ _ (fun _ => rfl) h11, polyMul1_add_right,
        polyMul1_comm (monomial1 n) (monomial1 0), hm0, polyMul1_one_left,
        polyMul1_comm (monomial1 n) (monomial1 1), hshift t, ← polyCoeff_add]
    rw [polyMul1_congr _ _ _ _ (fun _ => rfl) (polyMul1_comm (evenKernel k) [1, 1]),
      ← polyMul1_assoc,
      polyMul1_congr _ _ _ _ hmul11 (fun _ => rfl),
      polyMul1_add_left, polyCoeff_add]
  rw [intMinusOneOne_congr _ _ hsplit, intMinusOneOne_add]
  have hodd_int : ∀ m : Nat,
      intMinusOneOne (polyMul1 (monomial1 (2 * m + 1)) (evenKernel k)) = 0 := by
    intro m
    apply intMinusOneOneAux_odd_zero 0
    intro r hr
    rw [polyMul1_monomial1]
    by_cases hle : 2 * m + 1 ≤ r
    · simp only [hle, ↓reduceIte]
      exact even_evenKernel k (r - (2 * m + 1)) (by omega)
    · simp [hle]
  by_cases hpar : n % 2 = 0
  · have hm : n = 2 * (n / 2) := by omega
    rw [hm, hodd_int (n / 2), Rat.add_zero]
    have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
    unfold dunklCoeff1D
    rw [hdiv]
    exact evenMoment_closed (n / 2) k hk
  · have hm : n = 2 * (n / 2) + 1 := by omega
    rw [hm, hodd_int (n / 2), Rat.zero_add]
    have h2 : 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) := by omega
    rw [h2]
    have hdiv : (2 * (n / 2) + 1 + 1) / 2 = n / 2 + 1 := by omega
    unfold dunklCoeff1D
    rw [hdiv]
    exact evenMoment_closed (n / 2 + 1) k hk

private theorem intMinusOneOne_dunklWeightPoly (k : Nat) (hk : 1 ≤ k) :
    intMinusOneOne (dunklWeightPoly k) = evenMoment 0 k := by
  have h := intMinusOneOne_monomial_weight 0 k hk
  have h0 : dunklCoeff1D (k : Rat) 0 = 1 := rfl
  rw [h0, Rat.one_mul] at h
  rw [← h]
  apply intMinusOneOne_congr
  intro n
  exact (polyMul1_one_left (dunklWeightPoly k) n).symm

private theorem dunklWeightPoly_nonneg (k : Nat) (t : Rat) (hlo : -1 ≤ t) (hhi : t ≤ 1) :
    0 ≤ evalPoly1 (dunklWeightPoly k) t := by
  unfold dunklWeightPoly
  rw [evalPoly1_mul, evalPoly1_pow, evalPoly1_pow]
  have h1 : evalPoly1 [1, -1] t = 1 - t := by
    simp [evalPoly1, Rat.mul_zero, Rat.add_zero, rat_mul_neg, Rat.mul_one, rat_sub_eq_add_neg]
  have h2 : evalPoly1 [1, 1] t = 1 + t := by
    simp [evalPoly1, Rat.mul_zero, Rat.add_zero, Rat.mul_one]
  rw [h1, h2]
  have h1pos : 0 ≤ 1 - t := by
    have := (Rat.add_le_add_right (c := -t)).mpr hhi
    rw [Rat.add_neg_cancel, ← rat_sub_eq_add_neg] at this
    exact this
  have h2pos : 0 ≤ 1 + t := by
    have := (Rat.add_le_add_left (c := 1)).mpr hlo
    rw [Rat.add_neg_cancel] at this
    exact this
  exact Rat.mul_nonneg (powRat_nonneg h1pos (k - 1)) (powRat_nonneg h2pos k)

private theorem dunklIntertwining1D_monomial (k : Nat) (hk : 1 ≤ k) (n : Nat) (x : Rat) :
    dunklIntertwining1D k (monomial1 n) x = dunklCoeff1D (k : Rat) n * powRat x n := by
  unfold dunklIntertwining1D
  rw [intMinusOneOne_congr _ _ (polyMul1_congr _ _ _ _ (polySubstScale1_monomial1 x n) (fun _ => rfl)),
    intMinusOneOne_congr _ _ (fun r => (polyMul1_scale_left _ _ _ r).trans (polyCoeff_scale _ _ r).symm),
    intMinusOneOne_scale, intMinusOneOne_monomial_weight n k hk,
    intMinusOneOne_dunklWeightPoly k hk]
  have hne : evenMoment 0 k ≠ 0 := rat_ne_zero_of_pos (evenMoment_zero_pos k hk)
  rw [← Rat.mul_assoc, Rat.mul_comm (powRat x n), rat_mul_div_cancel_right _ _ hne]

private theorem dunklIntertwining1D_one (k : Nat) (hk : 1 ≤ k) (x : Rat) :
    dunklIntertwining1D k [1] x = 1 := by
  have h := dunklIntertwining1D_monomial k hk 0 x
  simpa [monomial1, dunklCoeff1D, listProdRat, powRat] using h

private theorem evalDunklV1_eq_dunklIntertwining1D (k : Nat) (hk : 1 ≤ k) (p : List Rat) (x : Rat) :
    evalDunklV1 (k : Rat) p x = dunklIntertwining1D k p x := by
  have hgen : ∀ (m : Nat) (q : List Rat),
      evalPoly1 ((List.range' m q.length).zipWith (fun n a => dunklCoeff1D (k : Rat) n * a) q) x *
          powRat x m =
        intMinusOneOne (polyMul1 (polyMul1 (monomial1 m) (polySubstScale1Aux x m q))
          (dunklWeightPoly k)) / intMinusOneOne (dunklWeightPoly k) := by
    intro m q
    induction q generalizing m with
    | nil =>
      simp only [List.length_nil, List.range'_zero, List.zipWith_nil_right, evalPoly1,
        Rat.zero_mul, polySubstScale1Aux]
      have h0 : intMinusOneOne (polyMul1 (polyMul1 (monomial1 m) []) (dunklWeightPoly k)) = 0 := by
        apply intMinusOneOneAux_eq_zero_of_all_zero
        intro r
        rw [polyMul1_congr _ [] _ _ (polyMul1_nil_right (monomial1 m)) (fun _ => rfl)]
        rfl
      rw [h0, rat_zero_div]
    | cons a qs ih =>
      simp only [List.length_cons, List.range'_succ, List.zipWith_cons_cons, evalPoly1,
        Rat.add_mul, polySubstScale1Aux]
      have hstep_lhs : x * evalPoly1
            ((List.range' (m + 1) qs.length).zipWith (fun n a => dunklCoeff1D (k : Rat) n * a) qs) x *
            powRat x m =
          evalPoly1
            ((List.range' (m + 1) qs.length).zipWith (fun n a => dunklCoeff1D (k : Rat) n * a) qs) x *
            powRat x (m + 1) := by
        simp only [powRat]
        rw [Rat.mul_comm x, Rat.mul_assoc]
      rw [hstep_lhs, ih (m + 1)]
      have hcons_split : ∀ r, polyCoeff (polyMul1 (monomial1 m)
            ((a * powRat x m) :: polySubstScale1Aux x (m + 1) qs)) r =
          polyCoeff (polyAdd1 (polyScale1 (a * powRat x m) (monomial1 m))
            (polyMul1 (monomial1 (m + 1)) (polySubstScale1Aux x (m + 1) qs))) r := by
        intro r
        have hhead : ∀ t, polyCoeff ((a * powRat x m) :: polySubstScale1Aux x (m + 1) qs) t =
            polyCoeff (polyAdd1 [a * powRat x m] (0 :: polySubstScale1Aux x (m + 1) qs)) t := by
          intro t
          cases t with
          | zero => simp [polyCoeff_add, polyCoeff_cons_zero, Rat.add_zero]
          | succ t => simp [polyCoeff_add, polyCoeff_cons_succ, polyCoeff_nil, Rat.zero_add]
        rw [polyMul1_congr _ _ _ _ (fun _ => rfl) hhead, polyMul1_add_right, polyCoeff_add]
        have h1 : polyCoeff (polyMul1 (monomial1 m) [a * powRat x m]) r =
            polyCoeff (polyScale1 (a * powRat x m) (monomial1 m)) r := by
          rw [polyMul1_comm]
          have hs : [a * powRat x m] = polyScale1 (a * powRat x m) [1] := by
            simp [polyScale1, Rat.mul_one]
          rw [hs, polyMul1_scale_left, polyMul1_one_left, polyCoeff_scale]
        have h2 : polyCoeff (polyMul1 (monomial1 m) (0 :: polySubstScale1Aux x (m + 1) qs)) r =
            polyCoeff (polyMul1 (monomial1 (m + 1)) (polySubstScale1Aux x (m + 1) qs)) r := by
          rw [polyMul1_cons_zero_right]
          have hm : monomial1 (m + 1) = 0 :: monomial1 m := rfl
          rw [hm]
          simp only [polyMul1, polyCoeff_add, polyCoeff_scale, Rat.zero_mul, Rat.zero_add]
        rw [h1, h2]
      rw [intMinusOneOne_congr _ _ (polyMul1_congr _ _ _ _ hcons_split (fun _ => rfl)),
        intMinusOneOne_congr _ _ (fun r => (polyMul1_add_left _ _ _ r).trans (polyCoeff_add _ _ r).symm),
        intMinusOneOne_add, rat_add_div]
      congr 1
      rw [intMinusOneOne_congr _ _ (fun r => (polyMul1_scale_left _ _ _ r).trans (polyCoeff_scale _ _ r).symm),
        intMinusOneOne_scale,
        intMinusOneOne_monomial_weight m k hk, intMinusOneOne_dunklWeightPoly k hk]
      have hne : evenMoment 0 k ≠ 0 := rat_ne_zero_of_pos (evenMoment_zero_pos k hk)
      rw [← Rat.mul_assoc, rat_mul_div_cancel_right _ _ hne, Rat.mul_assoc,
        Rat.mul_comm (dunklCoeff1D (k : Rat) m)]
  have h0 := hgen 0 p
  simp only [powRat, Rat.mul_one, ← List.range_eq_range'] at h0
  unfold evalDunklV1 dunklIntertwining1D polySubstScale1
  rw [h0]
  congr 1
  apply intMinusOneOne_congr
  intro n
  exact polyMul1_congr _ _ _ _ (polyMul1_one_left _) (fun _ => rfl) n

/-! ## Section 4: `ℤ₂^d` Dunkl Operators, Intertwining Operator `V_k`, Uniqueness, and Kernel -/

private theorem dunklOpMV_pointwise {d : Nat} (k : Fin d → Rat) (j : Fin d)
    (β : Fin d → Nat) (x : Fin d → Rat) (hx : x j ≠ 0) :
    dunklFactor (k j) (β j) * (if 0 < β j then evalMonomial x (decAt β j) else 0) =
      ((β j : Nat) : Rat) * (if 0 < β j then evalMonomial x (decAt β j) else 0) +
        k j * (evalMonomial x β - evalMonomial (flipAt x j) β) / x j := by
  have hflip : evalMonomial (flipAt x j) β = powRat (-1) (β j) * evalMonomial x β := by
    unfold evalMonomial
    have h := listProdRat_mul_eq_of_fin j 1 (powRat (-1) (β j))
      (fun i => powRat (flipAt x j i) (β i)) (fun i => powRat (x i) (β i))
      (fun i hne => by simp [flipAt, hne])
      (by simp only [flipAt, ↓reduceIte, Rat.one_mul]; exact powRat_neg (x j) (β j))
    simpa [Rat.one_mul] using h
  rw [hflip]
  unfold dunklFactor
  rw [Rat.add_mul]
  congr 1
  by_cases hodd : β j % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hpos : 0 < β j := by omega
    simp only [hpos, ↓reduceIte]
    rw [powRat_neg_one_odd (β j) hodd, rat_neg_mul, Rat.one_mul, rat_sub_eq_add_neg, Rat.neg_neg]
    have h2 : evalMonomial x β + evalMonomial x β = 2 * evalMonomial x β := by
      rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul]
    rw [h2]
    have hdec : evalMonomial x β = x j * evalMonomial x (decAt β j) := by
      unfold evalMonomial
      have h := listProdRat_mul_eq_of_fin j 1 (x j)
        (fun i => powRat (x i) (β i)) (fun i => powRat (x i) (decAt β j i))
        (fun i hne => by simp [decAt, hne])
        (by
          simp only [decAt, ↓reduceIte, Rat.one_mul]
          have h1 : β j = (β j - 1) + 1 := by omega
          rw [show powRat (x j) (β j) = x j * powRat (x j) (β j - 1) by rw [h1]; rfl])
      simpa [Rat.one_mul] using h
    rw [hdec, rat_mul_left_comm (2 : Rat) (x j), ← Rat.mul_assoc,
      Rat.mul_comm (k j) (x j), Rat.mul_assoc (x j), Rat.mul_comm (x j),
      rat_mul_div_cancel_right _ _ hx, ← Rat.mul_assoc, Rat.mul_comm (k j) 2]
  · simp only [hodd, ↓reduceIte, Rat.zero_mul]
    rw [powRat_neg_one_even (β j) (by omega), Rat.one_mul, rat_sub_eq_add_neg,
      Rat.add_neg_cancel, Rat.mul_zero, rat_zero_div]

private theorem dunklOpMV_comm {d : Nat} (k : Fin d → Rat) (i j : Fin d)
    (P : (Fin d → Nat) → Rat) :
    dunklOpMV k i (dunklOpMV k j P) = dunklOpMV k j (dunklOpMV k i P) := by
  funext α
  unfold dunklOpMV
  by_cases hij : i = j
  · subst hij; rfl
  · have hinc : incAt (incAt α i) j = incAt (incAt α j) i := by
      funext r
      by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [incAt, hri, hrj, hij, Ne.symm hij]
    have hi : incAt α j i = α i := by simp [incAt, hij]
    have hj : incAt α i j = α j := by simp [incAt, Ne.symm hij]
    rw [hi, hj, hinc, rat_mul_left_comm]

private theorem dunklCoeff1D_pos {κ : Rat} (hκ : 0 ≤ κ) (n : Nat) :
    0 < dunklCoeff1D κ n := by
  unfold dunklCoeff1D
  apply listProdRat_pos
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  have hnum : (0 : Rat) < ((2 * j + 1 : Nat) : Rat) := rat_natCast_pos (2 * j)
  have hden : (0 : Rat) < ((2 * j + 1 : Nat) : Rat) + 2 * κ :=
    rat_add_pos_of_pos_of_nonneg hnum (Rat.mul_nonneg (by decide) hκ)
  exact rat_div_pos hnum hden

private theorem dunklCoeffMV_pos {d : Nat} {k : Fin d → Rat} (hk : ∀ j, 0 ≤ k j)
    (α : Fin d → Nat) : 0 < dunklCoeffMV k α := by
  unfold dunklCoeffMV
  apply listProdRat_pos
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  exact dunklCoeff1D_pos (hk j) (α j)

private theorem dunklCoeff1D_step {κ : Rat} (hκ : 0 ≤ κ) (n : Nat) :
    dunklFactor κ (n + 1) * dunklCoeff1D κ (n + 1) =
      ((n + 1 : Nat) : Rat) * dunklCoeff1D κ n := by
  unfold dunklFactor dunklCoeff1D
  by_cases hpar : n % 2 = 0
  · have hm : n = 2 * (n / 2) := by omega
    rw [hm]
    have hodd : (2 * (n / 2) + 1) % 2 = 1 := by omega
    have hdiv1 : (2 * (n / 2) + 1 + 1) / 2 = n / 2 + 1 := by omega
    have hdiv2 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
    simp only [hodd, ↓reduceIte, hdiv1, hdiv2, List.range_succ, List.map_append, listProdRat_append,
      List.map_cons, List.map_nil, listProdRat, Rat.mul_one]
    have hden_pos : (0 : Rat) < ((2 * (n / 2) + 1 : Nat) : Rat) + 2 * κ :=
      rat_add_pos_of_pos_of_nonneg (rat_natCast_pos (2 * (n / 2))) (Rat.mul_nonneg (by decide) hκ)
    have hden_ne : ((2 * (n / 2) + 1 : Nat) : Rat) + 2 * κ ≠ 0 := rat_ne_zero_of_pos hden_pos
    rw [rat_mul_left_comm, rat_mul_div_cancel_left _ _ hden_ne, Rat.mul_comm]
  · have hm : n = 2 * (n / 2) + 1 := by omega
    rw [hm]
    have heven : (2 * (n / 2) + 1 + 1) % 2 = 0 := by omega
    have hdiv1 : (2 * (n / 2) + 1 + 1 + 1) / 2 = n / 2 + 1 := by omega
    have hdiv2 : (2 * (n / 2) + 1 + 1) / 2 = n / 2 + 1 := by omega
    simp [heven, hdiv1, hdiv2, Rat.add_zero]

private theorem dunklVMV_one {d : Nat} (k : Fin d → Rat) :
    dunklVMV k mvOne = mvOne := by
  funext α
  unfold dunklVMV mvOne
  by_cases h0 : totalDeg α = 0
  · simp only [h0, ↓reduceIte, Rat.mul_one]
    have hall := (totalDeg_eq_zero_iff α).mp h0
    unfold dunklCoeffMV
    have hmap : (List.finRange d).map (fun j => dunklCoeff1D (k j) (α j)) =
        (List.finRange d).map (fun _ => (1 : Rat)) := by
      apply List.map_congr_left
      intro j _
      rw [hall j]; rfl
    rw [hmap, listProdRat_map_ones]
  · simp [h0, Rat.mul_zero]

private theorem dunklVMV_isHomog {d m : Nat} (k : Fin d → Rat) (P : (Fin d → Nat) → Rat)
    (hP : IsHomog d m P) : IsHomog d m (dunklVMV k P) := by
  intro α hα
  unfold dunklVMV
  rw [hP α hα, Rat.mul_zero]

private theorem dunklVMV_intertwine {d : Nat} (k : Fin d → Rat) (hk : ∀ j, 0 ≤ k j)
    (j : Fin d) (P : (Fin d → Nat) → Rat) :
    dunklOpMV k j (dunklVMV k P) = dunklVMV k (pderivMV j P) := by
  funext α
  unfold dunklOpMV dunklVMV pderivMV
  rw [← Rat.mul_assoc, ← Rat.mul_assoc]
  congr 1
  unfold dunklCoeffMV
  have h := listProdRat_mul_eq_of_fin j
    (dunklFactor (k j) (α j + 1)) ((α j + 1 : Nat) : Rat)
    (fun i => dunklCoeff1D (k i) (incAt α j i))
    (fun i => dunklCoeff1D (k i) (α i))
    (fun i hne => by simp [incAt, hne])
    (by simp only [incAt, ↓reduceIte]; exact dunklCoeff1D_step (hk j) (α j))
  rw [h, Rat.mul_comm]

private theorem dunklVMV_bijective {d : Nat} (k : Fin d → Rat) (hk : ∀ j, 0 ≤ k j) :
    (∀ P Q, dunklVMV k P = dunklVMV k Q → P = Q) ∧ (∀ Q, ∃ P, dunklVMV k P = Q) := by
  constructor
  · intro P Q hPQ
    funext α
    have hα : dunklCoeffMV k α * P α = dunklCoeffMV k α * Q α := congrFun hPQ α
    have hne : dunklCoeffMV k α ≠ 0 := rat_ne_zero_of_pos (dunklCoeffMV_pos hk α)
    have hinv := congrArg (fun z => (dunklCoeffMV k α)⁻¹ * z) hα
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul,
      ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul] at hinv
  · intro Q
    refine ⟨fun α => (dunklCoeffMV k α)⁻¹ * Q α, ?_⟩
    funext α
    unfold dunklVMV
    have hne : dunklCoeffMV k α ≠ 0 := rat_ne_zero_of_pos (dunklCoeffMV_pos hk α)
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.one_mul]

private theorem dunklFactor_pos {κ : Rat} (hκ : 0 ≤ κ) (n : Nat) :
    0 < dunklFactor κ (n + 1) := by
  unfold dunklFactor
  by_cases hodd : (n + 1) % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact rat_add_pos_of_pos_of_nonneg (rat_natCast_pos n) (Rat.mul_nonneg (by decide) hκ)
  · simp only [hodd, ↓reduceIte, Rat.add_zero]
    exact rat_natCast_pos n

private theorem dunklVMV_unique {d : Nat} (k : Fin d → Rat) (hk : ∀ j, 0 ≤ k j)
    (U : ((Fin d → Nat) → Rat) → ((Fin d → Nat) → Rat))
    (hsmul : ∀ c P α, U (fun β => c * P β) α = c * U P α)
    (hone : U mvOne = mvOne)
    (hhomog : ∀ m P, IsHomog d m P → IsHomog d m (U P))
    (hint : ∀ j P, dunklOpMV k j (U P) = U (pderivMV j P)) :
    ∀ m P, IsHomog d m P → U P = dunklVMV k P := by
  intro m
  induction m with
  | zero =>
    intro P hP
    have hPeq : P = fun β => P (fun _ => 0) * mvOne β := by
      funext β
      unfold mvOne
      by_cases h0 : totalDeg β = 0
      · simp only [h0, ↓reduceIte, Rat.mul_one]
        have hall := (totalDeg_eq_zero_iff β).mp h0
        have hβ : β = fun _ => 0 := funext hall
        rw [hβ]
      · simp only [h0, ↓reduceIte, Rat.mul_zero]
        exact hP β h0
    rw [hPeq]
    funext α
    rw [hsmul, hone]
    unfold dunklVMV
    have hv1 := congrFun (dunklVMV_one k) α
    unfold dunklVMV at hv1
    rw [rat_mul_left_comm, hv1]
  | succ m ih =>
    intro P hP
    funext α
    by_cases hdeg : totalDeg α = m + 1
    · rcases exists_pos_of_totalDeg_pos α (by omega) with ⟨j, hj⟩
      have hinc_dec : incAt (decAt α j) j = α := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [incAt, decAt]; omega
        · simp [incAt, decAt, hi]
      have hpd_homog : IsHomog d m (pderivMV j P) := by
        intro β hβ
        unfold pderivMV
        have hne : totalDeg (incAt β j) ≠ m + 1 := by
          rw [totalDeg_incAt]; omega
        rw [hP (incAt β j) hne, Rat.mul_zero]
      have hU_pd : U (pderivMV j P) = dunklVMV k (pderivMV j P) := ih (pderivMV j P) hpd_homog
      have hOp_eq : dunklOpMV k j (U P) = dunklOpMV k j (dunklVMV k P) := by
        rw [hint j P, hU_pd, ← dunklVMV_intertwine k hk j P]
      have hpt := congrFun hOp_eq (decAt α j)
      unfold dunklOpMV at hpt
      rw [hinc_dec] at hpt
      have hdec_j : decAt α j j + 1 = α j := by simp [decAt]; omega
      rw [hdec_j] at hpt
      have hfac_ne : dunklFactor (k j) (α j) ≠ 0 := by
        have h1 : α j = (α j - 1) + 1 := by omega
        rw [h1]
        exact rat_ne_zero_of_pos (dunklFactor_pos (hk j) (α j - 1))
      have hinv := congrArg (fun z => (dunklFactor (k j) (α j))⁻¹ * z) hpt
      rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hfac_ne, Rat.one_mul,
        ← Rat.mul_assoc, Rat.inv_mul_cancel _ hfac_ne, Rat.one_mul] at hinv
    · rw [hhomog (m + 1) P hP α hdeg, dunklVMV_isHomog k P hP α hdeg]

private theorem expCoeff_pderiv {d : Nat} (z : Fin d → Rat) (j : Fin d) (α : Fin d → Nat) :
    pderivMV j (expCoeff z) α = z j * expCoeff z α := by
  unfold pderivMV expCoeff
  apply listProdRat_mul_eq_of_fin j
  · intro i hne
    simp [incAt, hne]
  · simp only [incAt, ↓reduceIte, powRat, natFact, rat_natCast_mul]
    have hfact_pos : ∀ n, (0 : Rat) < ((natFact n : Nat) : Rat) := by
      intro n
      induction n with
      | zero => exact rat_natCast_pos 0
      | succ n ih =>
        simp only [natFact, rat_natCast_mul]
        exact Rat.mul_pos (rat_natCast_pos n) ih
    have hfac_ne : ((natFact (α j) : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos (hfact_pos (α j))
    have hstep_ne : ((α j + 1 : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_natCast_pos (α j))
    have hmul_ne : ((α j + 1 : Nat) : Rat) * ((natFact (α j) : Nat) : Rat) ≠ 0 :=
      rat_ne_zero_of_pos (Rat.mul_pos (rat_natCast_pos (α j)) (hfact_pos (α j)))
    have hclear : (((α j + 1 : Nat) : Rat) * ((natFact (α j) : Nat) : Rat)) *
        (((α j + 1 : Nat) : Rat) *
          (z j * powRat (z j) (α j) / (((α j + 1 : Nat) : Rat) * ((natFact (α j) : Nat) : Rat)))) =
        (((α j + 1 : Nat) : Rat) * ((natFact (α j) : Nat) : Rat)) *
        (z j * (powRat (z j) (α j) / ((natFact (α j) : Nat) : Rat))) := by
      rw [rat_mul_left_comm (((α j + 1 : Nat) : Rat) * ((natFact (α j) : Nat) : Rat)),
        rat_mul_div_cancel_left _ _ hmul_ne,
        Rat.mul_assoc ((α j + 1 : Nat) : Rat),
        rat_mul_left_comm ((natFact (α j) : Nat) : Rat) (z j),
        rat_mul_div_cancel_left _ _ hfac_ne]
    have hinv := congrArg (fun w => (((α j + 1 : Nat) : Rat) * ((natFact (α j) : Nat) : Rat))⁻¹ * w) hclear
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hmul_ne, Rat.one_mul,
      ← Rat.mul_assoc, Rat.inv_mul_cancel _ hmul_ne, Rat.one_mul] at hinv

private theorem dunklKernel_eigen {d : Nat} (k : Fin d → Rat) (hk : ∀ j, 0 ≤ k j)
    (z : Fin d → Rat) (j : Fin d) (α : Fin d → Nat) :
    dunklOpMV k j (dunklKernel k z) α = z j * dunklKernel k z α := by
  unfold dunklKernel
  rw [dunklVMV_intertwine k hk j (expCoeff z)]
  unfold dunklVMV
  rw [expCoeff_pderiv z j α, rat_mul_left_comm]

end OMA.P_mo_95942

theorem OMA.solution : type_of% @OMA.S_mo_95942.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_95942.ftc_poly1
  · intro k hk
    refine ⟨OMA.P_mo_95942.dunklWeightPoly_nonneg k, ?_,
      OMA.P_mo_95942.dunklIntertwining1D_one k hk,
      OMA.P_mo_95942.dunklIntertwining1D_monomial k hk⟩
    rw [OMA.P_mo_95942.intMinusOneOne_dunklWeightPoly k hk]
    exact OMA.P_mo_95942.evenMoment_zero_pos k hk
  · intro d k j β x hx
    exact OMA.P_mo_95942.dunklOpMV_pointwise k j β x hx
  · intro d k i j P
    exact OMA.P_mo_95942.dunklOpMV_comm k i j P
  · intro d k hk
    refine ⟨OMA.P_mo_95942.dunklVMV_one k,
      fun m P hP => OMA.P_mo_95942.dunklVMV_isHomog k P hP,
      OMA.P_mo_95942.dunklVMV_intertwine k hk,
      OMA.P_mo_95942.dunklVMV_bijective k hk,
      fun U _ hsmul hone hhomog hint =>
        OMA.P_mo_95942.dunklVMV_unique k hk U hsmul hone hhomog hint⟩
  · intro k hk p x
    exact OMA.P_mo_95942.evalDunklV1_eq_dunklIntertwining1D k hk p x
  · intro d k hk z j α
    exact OMA.P_mo_95942.dunklKernel_eigen k hk z j α
