import OMAStatements.S_mo_380487

/-!
# Proof of `mo-380487`

First-principles proof (pure `Mathlib.Init`):
1. Finite-sum algebra and `ZPoly` arithmetic over `ℤ[t]`.
2. Infinite rank of `K₀^⊕(SplitVect(ℙ¹)) ≅ ℤ^{(ℤ)}` and non-embeddability into `ℤ²`.
3. Vanishing of `Hom(𝒪(a), 𝒪(b))` for `a > b`, global pure-degree two-term resolutions
   `0 → 𝒪(m - 1)^{⊕ D} → 𝒪(m)^{⊕ (D + r)} → ⨁_i 𝒪(a_i) → 0` via direct sums of line-bundle
   resolutions, and non-splitting of the Euler short exact sequence.
4. Exact characterization `InEulerIdeal f ↔ rkHom f = 0 ∧ degHom f = 0`, dual-numbers ring
   homomorphism `K₀(ℙ¹) ≅ ℤ[ε]/(ε²)`, and `K₀`-compatibility of the pure-degree resolution.
-/

namespace OMA.S_mo_380487

/-! ## Section 1: Finite Sums and Polynomial Arithmetic -/

private theorem finSum_zero : ∀ {m : Nat}, finSum (fun _ : Fin m => (0 : Int)) = 0
  | 0 => rfl
  | m + 1 => by
      simp [finSum, finSum_zero (m := m)]

private theorem finSum_congr :
    ∀ {m : Nat} {f g : Fin m → Int}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_add :
    ∀ {m : Nat} (f g : Fin m → Int),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by
      simp only [finSum]
      rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

private theorem finSum_neg :
    ∀ {m : Nat} (f : Fin m → Int),
      finSum (fun i => -f i) = -finSum f
  | 0, _ => rfl
  | m + 1, f => by
      simp only [finSum]
      rw [finSum_neg (fun i => f i.castSucc)]
      omega

private theorem finSum_mul_left :
    ∀ {m : Nat} (a : Int) (f : Fin m → Int),
      finSum (fun i => a * f i) = a * finSum f
  | 0, a, _ => by simp [finSum]
  | m + 1, a, f => by
      simp only [finSum]
      rw [finSum_mul_left a (fun i => f i.castSucc), Int.mul_add]

private theorem finSum_mul_right :
    ∀ {m : Nat} (f : Fin m → Int) (a : Int),
      finSum (fun i => f i * a) = finSum f * a
  | 0, _, a => by simp [finSum]
  | m + 1, f, a => by
      simp only [finSum]
      rw [finSum_mul_right (fun i => f i.castSucc) a, Int.add_mul]

private theorem finSum_swap :
    ∀ {m n : Nat} (f : Fin m → Fin n → Int),
      finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
      simp only [finSum]
      exact finSum_zero.symm
  | m + 1, _, f => by
      simp only [finSum]
      rw [finSum_swap (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_split :
    ∀ {a b : Nat} (f : Fin (a + b) → Int),
      finSum f =
        finSum (fun i : Fin a => f (Fin.castAdd b i)) +
        finSum (fun j : Fin b => f (Fin.natAdd a j))
  | _, 0, f => by
      simp only [finSum, Int.add_zero]
      apply finSum_congr
      intro i
      congr 1
  | a, b + 1, f => by
      have hlhs : finSum f = finSum (fun i : Fin (a + b) => f i.castSucc) + f (Fin.last (a + b)) :=
        rfl
      have hrhs :
          finSum (fun j : Fin (b + 1) => f (Fin.natAdd a j)) =
          finSum (fun j : Fin b => f (Fin.natAdd a j.castSucc)) + f (Fin.natAdd a (Fin.last b)) :=
        rfl
      have hrec := finSum_split (a := a) (b := b) (fun i : Fin (a + b) => f i.castSucc)
      have h1 :
          finSum (fun i : Fin a => f (Fin.castAdd b i).castSucc) =
          finSum (fun i : Fin a => f (Fin.castAdd (b + 1) i)) := by
        apply finSum_congr
        intro i
        congr 1
      have h2 :
          finSum (fun j : Fin b => f (Fin.natAdd a j).castSucc) =
          finSum (fun j : Fin b => f (Fin.natAdd a j.castSucc)) := by
        apply finSum_congr
        intro j
        congr 1
      have h3 : f (Fin.last (a + b)) = f (Fin.natAdd a (Fin.last b)) := by
        congr 1
      rw [hlhs, hrhs, hrec, h1, h2, h3]
      omega

private theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin b → Int) :
    finSum (fun i : Fin a => f (Fin.cast h i)) = finSum f := by
  subst h
  rfl

private theorem finSum_single :
    ∀ {m : Nat} (f : Fin m → Int) (j0 : Fin m),
      (∀ i : Fin m, i ≠ j0 → f i = 0) → finSum f = f j0
  | 0, _, j0, _ => j0.elim0
  | m + 1, f, j0, h => by
      simp only [finSum]
      have hj0lt := j0.isLt
      by_cases hlast : j0.val = m
      · have hj0 : j0 = Fin.last m := Fin.ext hlast
        subst hj0
        have hz : finSum (fun i : Fin m => f i.castSucc) = 0 := by
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero
          · intro i
            apply h i.castSucc
            intro heq
            have hv := congrArg Fin.val heq
            have hilt := i.isLt
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
        rw [hz, Int.zero_add]
      · have hlt : j0.val < m := by omega
        let j0' : Fin m := ⟨j0.val, hlt⟩
        have hj0cast : j0'.castSucc = j0 := Fin.ext rfl
        have hflast : f (Fin.last m) = 0 := by
          apply h (Fin.last m)
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_last] at hv
          omega
        have hrec := finSum_single (fun i : Fin m => f i.castSucc) j0' (by
          intro i hi
          apply h i.castSucc
          intro heq
          apply hi
          apply Fin.ext
          have hv := congrArg Fin.val heq
          simpa [j0'] using hv)
        rw [hrec, hflast, Int.add_zero, hj0cast]

private theorem finSum_eq_zero_of_all {m : Nat} {f : Fin m → Int} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr h]
  exact finSum_zero

private theorem finSum_two (f : Fin 2 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  simp [finSum, Fin.last, Fin.castSucc]

private theorem polyEq_refl (p : ZPoly) : polyEq p p :=
  fun _ => rfl

private theorem polyEq_symm {p q : ZPoly} (h : polyEq p q) : polyEq q p :=
  fun n => (h n).symm

private theorem polyEq_trans {p q r : ZPoly} (h1 : polyEq p q) (h2 : polyEq q r) :
    polyEq p r :=
  fun n => (h1 n).trans (h2 n)

private theorem polyCoeffInt_natCast (p : ZPoly) (k : Nat) :
    polyCoeffInt p (k : Int) = p.coeff k := rfl

private theorem polyCoeffInt_of_neg (p : ZPoly) {n : Int} (hn : n < 0) :
    polyCoeffInt p n = 0 := by
  cases n with
  | ofNat k =>
      change (k : Int) < 0 at hn
      omega
  | negSucc _ => rfl

private theorem polyFinSum_coeff :
    ∀ {m : Nat} (f : Fin m → ZPoly) (n : Nat),
      (polyFinSum f).coeff n = finSum (fun i : Fin m => (f i).coeff n)
  | 0, _, _ => rfl
  | m + 1, f, n => by
      simp only [polyFinSum, polyAdd, finSum]
      rw [polyFinSum_coeff (fun i => f i.castSucc) n]

private theorem polyMul_zero_left (p : ZPoly) : polyEq (polyMul polyZero p) polyZero := by
  intro n
  simp only [polyMul, polyZero]
  apply finSum_eq_zero_of_all
  intro k
  exact Int.zero_mul _

private theorem polyMul_one_left (p : ZPoly) : polyEq (polyMul polyOne p) p := by
  intro n
  simp only [polyMul, polyOne]
  rw [finSum_single _ ⟨0, Nat.zero_lt_succ n⟩]
  · simp
  · intro i hi
    have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
    simp [hne]

private def polyMonom (d : Nat) : ZPoly where
  coeff := fun n => if n = d then 1 else 0
  bound := d + 1
  zero_above := fun n hn => by
    have hne : n ≠ d := by omega
    simp [hne]

private def polyNegMonom (d : Nat) : ZPoly where
  coeff := fun n => if n = d then -1 else 0
  bound := d + 1
  zero_above := fun n hn => by
    have hne : n ≠ d := by omega
    simp [hne]

private def polyNeg (p : ZPoly) : ZPoly where
  coeff := fun n => -p.coeff n
  bound := p.bound
  zero_above := fun n hn => by
    rw [p.zero_above n hn]
    rfl

private theorem polyMul_monom_coeff (d : Nat) (p : ZPoly) (n : Nat) :
    (polyMul (polyMonom d) p).coeff n = if d ≤ n then p.coeff (n - d) else 0 := by
  simp only [polyMul, polyMonom]
  by_cases h : d ≤ n
  · rw [if_pos h]
    have hlt : d < n + 1 := by omega
    rw [finSum_single _ ⟨d, hlt⟩]
    · simp
    · intro i hi
      have hne : i.val ≠ d := fun hv => hi (Fin.ext hv)
      simp [hne]
  · rw [if_neg h]
    apply finSum_eq_zero_of_all
    intro k
    have hklt := k.isLt
    have hne : k.val ≠ d := by omega
    simp [hne]

private theorem polyMul_negMonom_coeff (d : Nat) (p : ZPoly) (n : Nat) :
    (polyMul (polyNegMonom d) p).coeff n = if d ≤ n then -p.coeff (n - d) else 0 := by
  simp only [polyMul, polyNegMonom]
  by_cases h : d ≤ n
  · rw [if_pos h]
    have hlt : d < n + 1 := by omega
    rw [finSum_single _ ⟨d, hlt⟩]
    · simp
    · intro i hi
      have hne : i.val ≠ d := fun hv => hi (Fin.ext hv)
      simp [hne]
  · rw [if_neg h]
    apply finSum_eq_zero_of_all
    intro k
    have hklt := k.isLt
    have hne : k.val ≠ d := by omega
    simp [hne]

/-! ## Section 2: Infinite Rank of `K₀^⊕` and Non-Embeddability into `ℤ²` -/

private theorem freeLinComb_coeff :
    ∀ {m : Nat} (c : Fin m → Int) (v : Fin m → FreeZ) (n : Int),
      (freeLinComb c v).coeff n = finSum (fun i : Fin m => c i * (v i).coeff n)
  | 0, _, _, _ => rfl
  | m + 1, c, v, n => by
      simp only [freeLinComb, freeAdd, freeSmul, finSum]
      rw [freeLinComb_coeff (fun i => c i.castSucc) (fun i => v i.castSucc) n]

private theorem split_K0_basis_linIndep (N : Nat) (c : Fin N → Int)
    (h : freeEq (freeLinComb c (fun i : Fin N => basisO (i.val : Int))) freeZero) :
    ∀ i : Fin N, c i = 0 := by
  intro j
  have hj := h (j.val : Int)
  rw [freeLinComb_coeff] at hj
  simp only [freeZero] at hj
  rw [finSum_single _ j] at hj
  · simp only [basisO, ite_true, Int.mul_one] at hj
    exact hj
  · intro i hi
    have hne : (j.val : Int) ≠ (i.val : Int) := by
      intro heq
      apply hi
      apply Fin.ext
      omega
    simp [basisO, hne]

private theorem int_mul3_rot (x y z : Int) : x * y * z = z * x * y := by
  rw [Int.mul_comm (x * y) z, Int.mul_assoc]

private theorem int_mul3_swap12 (x y z : Int) : x * y * z = y * x * z := by
  rw [Int.mul_comm x y]

private theorem split_K0_no_inj_to_Z2 (φ : FreeZ → Int × Int)
    (hadd : ∀ x y, φ (freeAdd x y) = ((φ x).1 + (φ y).1, (φ x).2 + (φ y).2))
    (hsmul : ∀ c x, φ (freeSmul c x) = (c * (φ x).1, c * (φ x).2)) :
    ∃ x y : FreeZ, φ x = φ y ∧ ¬ freeEq x y := by
  have hzero : φ freeZero = (0, 0) := by
    have h0 := hsmul 0 freeZero
    have heq : freeSmul 0 freeZero = freeZero := rfl
    rw [heq] at h0
    simpa using h0
  let a := φ (basisO 0)
  let b := φ (basisO 1)
  let c := φ (basisO 2)
  let d0 : Int := b.1 * c.2 - b.2 * c.1
  let d1 : Int := c.1 * a.2 - c.2 * a.1
  let d2 : Int := a.1 * b.2 - a.2 * b.1
  have hlin1 : d0 * a.1 + d1 * b.1 + d2 * c.1 = 0 := by
    dsimp only [d0, d1, d2]
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have h1 : b.1 * c.2 * a.1 = c.2 * a.1 * b.1 :=
      (int_mul3_rot b.1 c.2 a.1).trans (int_mul3_rot a.1 b.1 c.2)
    have h2 : a.1 * b.2 * c.1 = b.2 * c.1 * a.1 :=
      (int_mul3_rot a.1 b.2 c.1).trans (int_mul3_rot c.1 a.1 b.2)
    have h3 : c.1 * a.2 * b.1 = a.2 * b.1 * c.1 :=
      (int_mul3_rot c.1 a.2 b.1).trans (int_mul3_rot b.1 c.1 a.2)
    omega
  have hlin2 : d0 * a.2 + d1 * b.2 + d2 * c.2 = 0 := by
    dsimp only [d0, d1, d2]
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have h1 : b.1 * c.2 * a.2 = a.2 * b.1 * c.2 := int_mul3_rot b.1 c.2 a.2
    have h2 : b.2 * c.1 * a.2 = c.1 * a.2 * b.2 :=
      (int_mul3_rot b.2 c.1 a.2).trans (int_mul3_rot a.2 b.2 c.1)
    have h3 : a.1 * b.2 * c.2 = c.2 * a.1 * b.2 := int_mul3_rot a.1 b.2 c.2
    have h4 : a.2 * b.1 * c.2 = a.2 * c.2 * b.1 := by
      rw [Int.mul_assoc, Int.mul_comm b.1 c.2, ← Int.mul_assoc]
    have h5 : c.2 * a.1 * b.2 = a.1 * c.2 * b.2 := int_mul3_swap12 c.2 a.1 b.2
    have h6 : b.1 * c.2 * a.2 = a.2 * b.1 * c.2 := h1
    clear h4 h5 h6
    omega
  by_cases hd : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0
  · let x := freeAdd (freeAdd (freeSmul d0 (basisO 0)) (freeSmul d1 (basisO 1))) (freeSmul d2 (basisO 2))
    refine ⟨x, freeZero, ?_, ?_⟩
    · simp only [x, hadd, hsmul, hzero]
      exact Prod.ext hlin1 hlin2
    · intro heq
      rcases hd with h0 | h1 | h2
      · have hx := heq 0
        simp [x, freeAdd, freeSmul, basisO, freeZero] at hx
        exact h0 hx
      · have hx := heq 1
        simp [x, freeAdd, freeSmul, basisO, freeZero] at hx
        exact h1 hx
      · have hx := heq 2
        simp [x, freeAdd, freeSmul, basisO, freeZero] at hx
        exact h2 hx
  · have hd2 : a.1 * b.2 = a.2 * b.1 := by
      have : d2 = 0 := by omega
      dsimp only [d2] at this
      omega
    by_cases ha1 : a.1 ≠ 0
    · let x := freeAdd (freeSmul b.1 (basisO 0)) (freeSmul (-a.1) (basisO 1))
      refine ⟨x, freeZero, ?_, ?_⟩
      · simp only [x, hadd, hsmul, hzero]
        apply Prod.ext
        · change b.1 * a.1 + (-a.1) * b.1 = 0
          rw [Int.neg_mul, Int.mul_comm b.1 a.1]
          omega
        · change b.1 * a.2 + (-a.1) * b.2 = 0
          rw [Int.neg_mul, Int.mul_comm b.1 a.2, ← hd2]
          omega
      · intro heq
        have hx := heq 1
        simp [x, freeAdd, freeSmul, basisO, freeZero] at hx
        exact ha1 hx
    · by_cases ha2 : a.2 ≠ 0
      · have ha1z : a.1 = 0 := by omega
        have hb1z : b.1 = 0 := by
          rw [ha1z, Int.zero_mul] at hd2
          cases Int.mul_eq_zero.mp hd2.symm with
          | inl h => exact absurd h ha2
          | inr h => exact h
        let x := freeAdd (freeSmul b.2 (basisO 0)) (freeSmul (-a.2) (basisO 1))
        refine ⟨x, freeZero, ?_, ?_⟩
        · simp only [x, hadd, hsmul, hzero]
          apply Prod.ext
          · change b.2 * a.1 + (-a.2) * b.1 = 0
            rw [ha1z, hb1z]
            simp
          · change b.2 * a.2 + (-a.2) * b.2 = 0
            rw [Int.neg_mul, Int.mul_comm b.2 a.2]
            omega
        · intro heq
          have hx := heq 1
          simp [x, freeAdd, freeSmul, basisO, freeZero] at hx
          exact ha2 hx
      · refine ⟨basisO 0, freeZero, ?_, ?_⟩
        · rw [hzero]
          have ha1z : a.1 = 0 := by omega
          have ha2z : a.2 = 0 := by omega
          exact Prod.ext ha1z ha2z
        · intro heq
          have hx := heq 0
          simp [basisO, freeZero] at hx

/-! ## Section 3: Global Vanishing, Line-Bundle Resolutions, and Direct Sums -/

private theorem poly_transition_vanish {d1 d2 : Int} (hgt : d2 < d1) {p0 p1 : ZPoly}
    (htr : PolyTransition d1 d2 p0 p1) :
    polyEq p0 polyZero ∧ polyEq p1 polyZero := by
  constructor
  · intro n
    have h0 := htr (n : Int)
    rw [polyCoeffInt_natCast, polyCoeffInt_of_neg p1 (by omega)] at h0
    exact h0
  · intro k
    have h0 := htr (d2 - d1 - (k : Int))
    rw [polyCoeffInt_of_neg p0 (by omega)] at h0
    have harg : d2 - d1 - (d2 - d1 - (k : Int)) = (k : Int) := by omega
    rw [harg, polyCoeffInt_natCast] at h0
    exact h0.symm

private theorem hom_vanish_of_gt (a b : Int) (hgt : b < a)
    (φ : BundleHom (constBundle 1 a) (constBundle 1 b)) :
    polyEq (φ.mat0 ⟨0, by decide⟩ ⟨0, by decide⟩) polyZero ∧
    polyEq (φ.mat1 ⟨0, by decide⟩ ⟨0, by decide⟩) polyZero :=
  poly_transition_vanish hgt (φ.compat ⟨0, by decide⟩ ⟨0, by decide⟩)

private def lineResF (d : Nat) (m : Int) :
    BundleHom (constBundle d (m - 1)) (constBundle (d + 1) m) where
  mat0 := fun i j =>
    if i.val = j.val then polyNegMonom 1
    else if i.val = j.val + 1 then polyOne
    else polyZero
  mat1 := fun i j =>
    if i.val = j.val then polyNegMonom 0
    else if i.val = j.val + 1 then polyMonom 1
    else polyZero
  compat := fun i j n => by
    dsimp only [constBundle]
    have hdiff : m - (m - 1) - n = 1 - n := by omega
    rw [hdiff]
    by_cases h1 : i.val = j.val
    · rw [if_pos h1, if_pos h1]
      cases n with
      | ofNat k =>
          change polyCoeffInt (polyNegMonom 1) (k : Int) = polyCoeffInt (polyNegMonom 0) (1 - (k : Int))
          rw [polyCoeffInt_natCast]
          cases k with
          | zero => rfl
          | succ k' =>
              cases k' with
              | zero => rfl
              | succ k'' =>
                  rw [polyCoeffInt_of_neg _ (by omega)]
                  rfl
      | negSucc k =>
          have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
          rw [polyCoeffInt_of_neg _ hneg]
          have hpos : (1 : Int) - Int.negSucc k = ((k + 2 : Nat) : Int) := by omega
          rw [hpos, polyCoeffInt_natCast]
          rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i.val = j.val + 1
      · rw [if_pos h2, if_pos h2]
        cases n with
        | ofNat k =>
            change polyCoeffInt polyOne (k : Int) = polyCoeffInt (polyMonom 1) (1 - (k : Int))
            rw [polyCoeffInt_natCast]
            cases k with
            | zero => rfl
            | succ k' =>
                cases k' with
                | zero => rfl
                | succ k'' =>
                    rw [polyCoeffInt_of_neg _ (by omega)]
                    rfl
        | negSucc k =>
            have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
            rw [polyCoeffInt_of_neg _ hneg]
            have hpos : (1 : Int) - Int.negSucc k = ((k + 2 : Nat) : Int) := by omega
            rw [hpos, polyCoeffInt_natCast]
            rfl
      · rw [if_neg h2, if_neg h2]
        have hz : ∀ x : Int, polyCoeffInt polyZero x = 0 := fun x => by cases x <;> rfl
        rw [hz, hz]

private def lineResG (d : Nat) (m : Int) :
    BundleHom (constBundle (d + 1) m) (constBundle 1 (m + (d : Int))) where
  mat0 := fun _ j => polyMonom j.val
  mat1 := fun _ j => polyMonom (d - j.val)
  compat := fun _ j n => by
    dsimp only [constBundle]
    have hjlt := j.isLt
    have hdiff : m + (d : Int) - m - n = (d : Int) - n := by omega
    rw [hdiff]
    cases n with
    | ofNat k =>
        change polyCoeffInt (polyMonom j.val) (k : Int) = polyCoeffInt (polyMonom (d - j.val)) ((d : Int) - (k : Int))
        rw [polyCoeffInt_natCast]
        by_cases hkd : k ≤ d
        · have hsub : (d : Int) - (k : Int) = ((d - k : Nat) : Int) := by omega
          rw [hsub, polyCoeffInt_natCast]
          simp only [polyMonom]
          by_cases hkj : k = j.val
          · have hkj' : d - k = d - j.val := by omega
            rw [if_pos hkj, if_pos hkj']
          · have hkj' : d - k ≠ d - j.val := by omega
            rw [if_neg hkj, if_neg hkj']
        · rw [polyCoeffInt_of_neg _ (by omega)]
          simp only [polyMonom]
          have hne : k ≠ j.val := by omega
          rw [if_neg hne]
    | negSucc k =>
        have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
        rw [polyCoeffInt_of_neg _ hneg]
        have hpos : (d : Int) - Int.negSucc k = ((d + k + 1 : Nat) : Int) := by omega
        rw [hpos, polyCoeffInt_natCast]
        simp only [polyMonom]
        have hne : d + k + 1 ≠ d - j.val := by omega
        rw [if_neg hne]

private theorem lineResF_applyU0_coeff (d : Nat) (m : Int) (w : Fin d → ZPoly)
    (i : Fin (d + 1)) (n : Nat) :
    (applyU0 (lineResF d m) w i).coeff n =
      (if hi : 0 < i.val then (w ⟨i.val - 1, by omega⟩).coeff n else 0) -
      (if hi2 : i.val < d then (if 1 ≤ n then (w ⟨i.val, hi2⟩).coeff (n - 1) else 0) else 0) := by
  have hilt := i.isLt
  simp only [applyU0, lineResF]
  rw [polyFinSum_coeff]
  have hterm :
      (fun j : Fin d =>
        (polyMul (if i.val = j.val then polyNegMonom 1
                  else if i.val = j.val + 1 then polyOne else polyZero) (w j)).coeff n) =
      (fun j : Fin d =>
        (if i.val = j.val + 1 then (w j).coeff n else 0) +
        (if i.val = j.val then -(if 1 ≤ n then (w j).coeff (n - 1) else 0) else 0)) := by
    funext j
    by_cases h1 : i.val = j.val
    · have h2 : i.val ≠ j.val + 1 := by omega
      rw [if_pos h1, if_neg h2, if_pos h1, Int.zero_add]
      rw [polyMul_negMonom_coeff]
      by_cases hn : 1 ≤ n
      · rw [if_pos hn, if_pos hn]
      · rw [if_neg hn, if_neg hn]
        rfl
    · by_cases h2 : i.val = j.val + 1
      · rw [if_neg h1, if_pos h2, if_pos h2, if_neg h1, Int.add_zero]
        exact polyMul_one_left (w j) n
      · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, Int.add_zero]
        exact polyMul_zero_left (w j) n
  rw [hterm, finSum_add]
  have hA :
      finSum (fun j : Fin d => if i.val = j.val + 1 then (w j).coeff n else 0) =
      if hi : 0 < i.val then (w ⟨i.val - 1, by omega⟩).coeff n else 0 := by
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]
      rw [finSum_single _ ⟨i.val - 1, by omega⟩]
      · have heq : i.val = i.val - 1 + 1 := by omega
        rw [if_pos heq]
      · intro j hj
        have hne : i.val ≠ j.val + 1 := by
          intro h
          apply hj
          apply Fin.ext
          dsimp only
          omega
        rw [if_neg hne]
    · rw [dif_neg hi]
      apply finSum_eq_zero_of_all
      intro j
      have hne : i.val ≠ j.val + 1 := by omega
      rw [if_neg hne]
  have hB :
      finSum (fun j : Fin d =>
        if i.val = j.val then -(if 1 ≤ n then (w j).coeff (n - 1) else 0) else 0) =
      -(if hi2 : i.val < d then (if 1 ≤ n then (w ⟨i.val, hi2⟩).coeff (n - 1) else 0) else 0) := by
    by_cases hi2 : i.val < d
    · rw [dif_pos hi2]
      rw [finSum_single _ ⟨i.val, hi2⟩]
      · rw [if_pos rfl]
      · intro j hj
        have hne : i.val ≠ j.val := by
          intro h
          apply hj
          apply Fin.ext
          dsimp only
          omega
        rw [if_neg hne]
    · rw [dif_neg hi2]
      apply finSum_eq_zero_of_all
      intro j
      have hjlt := j.isLt
      have hne : i.val ≠ j.val := by omega
      rw [if_neg hne]
  rw [hA, hB]
  omega

private theorem lineResF_applyU1_coeff (d : Nat) (m : Int) (w : Fin d → ZPoly)
    (i : Fin (d + 1)) (n : Nat) :
    (applyU1 (lineResF d m) w i).coeff n =
      (if hi : 0 < i.val then (if 1 ≤ n then (w ⟨i.val - 1, by omega⟩).coeff (n - 1) else 0) else 0) -
      (if hi2 : i.val < d then (w ⟨i.val, hi2⟩).coeff n else 0) := by
  have hilt := i.isLt
  simp only [applyU1, lineResF]
  rw [polyFinSum_coeff]
  have hterm :
      (fun j : Fin d =>
        (polyMul (if i.val = j.val then polyNegMonom 0
                  else if i.val = j.val + 1 then polyMonom 1 else polyZero) (w j)).coeff n) =
      (fun j : Fin d =>
        (if i.val = j.val + 1 then (if 1 ≤ n then (w j).coeff (n - 1) else 0) else 0) +
        (if i.val = j.val then -(w j).coeff n else 0)) := by
    funext j
    by_cases h1 : i.val = j.val
    · have h2 : i.val ≠ j.val + 1 := by omega
      rw [if_pos h1, if_neg h2, if_pos h1, Int.zero_add]
      rw [polyMul_negMonom_coeff]
      simp
    · by_cases h2 : i.val = j.val + 1
      · rw [if_neg h1, if_pos h2, if_pos h2, if_neg h1, Int.add_zero]
        exact polyMul_monom_coeff 1 (w j) n
      · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, Int.add_zero]
        exact polyMul_zero_left (w j) n
  rw [hterm, finSum_add]
  have hA :
      finSum (fun j : Fin d =>
        if i.val = j.val + 1 then (if 1 ≤ n then (w j).coeff (n - 1) else 0) else 0) =
      if hi : 0 < i.val then (if 1 ≤ n then (w ⟨i.val - 1, by omega⟩).coeff (n - 1) else 0) else 0 := by
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]
      rw [finSum_single _ ⟨i.val - 1, by omega⟩]
      · have heq : i.val = i.val - 1 + 1 := by omega
        rw [if_pos heq]
      · intro j hj
        have hne : i.val ≠ j.val + 1 := by
          intro h
          apply hj
          apply Fin.ext
          dsimp only
          omega
        rw [if_neg hne]
    · rw [dif_neg hi]
      apply finSum_eq_zero_of_all
      intro j
      have hne : i.val ≠ j.val + 1 := by omega
      rw [if_neg hne]
  have hB :
      finSum (fun j : Fin d => if i.val = j.val then -(w j).coeff n else 0) =
      -(if hi2 : i.val < d then (w ⟨i.val, hi2⟩).coeff n else 0) := by
    by_cases hi2 : i.val < d
    · rw [dif_pos hi2]
      rw [finSum_single _ ⟨i.val, hi2⟩]
      · rw [if_pos rfl]
      · intro j hj
        have hne : i.val ≠ j.val := by
          intro h
          apply hj
          apply Fin.ext
          dsimp only
          omega
        rw [if_neg hne]
    · rw [dif_neg hi2]
      apply finSum_eq_zero_of_all
      intro j
      have hjlt := j.isLt
      have hne : i.val ≠ j.val := by omega
      rw [if_neg hne]
  rw [hA, hB]
  omega

private theorem lineResG_applyU0_coeff (d : Nat) (m : Int) (v : Fin (d + 1) → ZPoly)
    (i : Fin 1) (n : Nat) :
    (applyU0 (lineResG d m) v i).coeff n =
      finSum (fun j : Fin (d + 1) => if j.val ≤ n then (v j).coeff (n - j.val) else 0) := by
  simp only [applyU0, lineResG]
  rw [polyFinSum_coeff]
  apply finSum_congr
  intro j
  exact polyMul_monom_coeff j.val (v j) n

private theorem lineResG_applyU1_coeff (d : Nat) (m : Int) (v : Fin (d + 1) → ZPoly)
    (i : Fin 1) (n : Nat) :
    (applyU1 (lineResG d m) v i).coeff n =
      finSum (fun j : Fin (d + 1) => if d - j.val ≤ n then (v j).coeff (n - (d - j.val)) else 0) := by
  simp only [applyU1, lineResG]
  rw [polyFinSum_coeff]
  apply finSum_congr
  intro j
  exact polyMul_monom_coeff (d - j.val) (v j) n

private theorem finSum_telescope :
    ∀ (k : Nat) (F : Nat → Int),
      finSum (fun i : Fin k => F (i.val + 1) - F i.val) = F k - F 0
  | 0, F => by simp [finSum]
  | k + 1, F => by
      simp only [finSum, Fin.val_castSucc, Fin.val_last]
      rw [finSum_telescope k F]
      omega

private theorem lineRes_ses (d : Nat) (m : Int) :
    IsGlobalSES (lineResF d m) (lineResG d m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- comp_zero_0
    intro w i n
    rw [lineResG_applyU0_coeff]
    simp only [secZero, polyZero]
    let F : Nat → Int := fun k =>
      if hk : 0 < k ∧ k ≤ d then
        if k ≤ n then (w ⟨k - 1, by omega⟩).coeff (n - k) else 0
      else 0
    have hEq :
        finSum (fun j : Fin (d + 1) =>
          if j.val ≤ n then (applyU0 (lineResF d m) w j).coeff (n - j.val) else 0) =
        finSum (fun j : Fin (d + 1) => F j.val - F (j.val + 1)) := by
      apply finSum_congr
      intro j
      have hjlt := j.isLt
      rw [lineResF_applyU0_coeff]
      dsimp only [F]
      by_cases hjn : j.val ≤ n
      · rw [if_pos hjn]
        have hleft :
            (if hi : 0 < j.val then (w ⟨j.val - 1, by omega⟩).coeff (n - j.val) else 0) =
            (if hk : 0 < j.val ∧ j.val ≤ d then
              if j.val ≤ n then (w ⟨j.val - 1, by omega⟩).coeff (n - j.val) else 0
             else 0) := by
          by_cases hj0 : 0 < j.val
          · have hk : 0 < j.val ∧ j.val ≤ d := by omega
            rw [dif_pos hj0, dif_pos hk, if_pos hjn]
          · have hk : ¬ (0 < j.val ∧ j.val ≤ d) := by omega
            rw [dif_neg hj0, dif_neg hk]
        have hright :
            (if hi2 : j.val < d then
              (if 1 ≤ n - j.val then (w ⟨j.val, hi2⟩).coeff (n - j.val - 1) else 0)
             else 0) =
            (if hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d then
              if j.val + 1 ≤ n then (w ⟨j.val + 1 - 1, by omega⟩).coeff (n - (j.val + 1)) else 0
             else 0) := by
          by_cases hjd : j.val < d
          · have hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d := by omega
            rw [dif_pos hjd, dif_pos hk]
            by_cases h1 : 1 ≤ n - j.val
            · have h2 : j.val + 1 ≤ n := by omega
              have hsub : n - j.val - 1 = n - (j.val + 1) := by omega
              rw [if_pos h1, if_pos h2, hsub]
              congr 2
            · have h2 : ¬ (j.val + 1 ≤ n) := by omega
              rw [if_neg h1, if_neg h2]
          · have hk : ¬ (0 < j.val + 1 ∧ j.val + 1 ≤ d) := by omega
            rw [dif_neg hjd, dif_neg hk]
        rw [hleft, hright]
      · rw [if_neg hjn]
        have hjn1 : ¬ (j.val + 1 ≤ n) := by omega
        have hL : (if hk : 0 < j.val ∧ j.val ≤ d then
            if j.val ≤ n then (w ⟨j.val - 1, by omega⟩).coeff (n - j.val) else 0 else 0) = 0 := by
          by_cases hk : 0 < j.val ∧ j.val ≤ d
          · rw [dif_pos hk, if_neg hjn]
          · rw [dif_neg hk]
        have hR : (if hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d then
            if j.val + 1 ≤ n then (w ⟨j.val + 1 - 1, by omega⟩).coeff (n - (j.val + 1)) else 0 else 0) = 0 := by
          by_cases hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d
          · rw [dif_pos hk, if_neg hjn1]
          · rw [dif_neg hk]
        rw [hL, hR]
        rfl
    rw [hEq]
    have hneg := finSum_telescope (d + 1) F
    have hswap :
        finSum (fun j : Fin (d + 1) => F j.val - F (j.val + 1)) =
        -finSum (fun j : Fin (d + 1) => F (j.val + 1) - F j.val) := by
      rw [← finSum_neg]
      apply finSum_congr
      intro j
      omega
    rw [hswap, hneg]
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      have h0 : ¬ (0 < 0 ∧ 0 ≤ d) := by omega
      rw [dif_neg h0]
    have hFd : F (d + 1) = 0 := by
      dsimp only [F]
      have hd : ¬ (0 < d + 1 ∧ d + 1 ≤ d) := by omega
      rw [dif_neg hd]
    rw [hF0, hFd]
    rfl
  · -- comp_zero_1
    intro w i n
    rw [lineResG_applyU1_coeff]
    simp only [secZero, polyZero]
    let F : Nat → Int := fun k =>
      if hk : 0 < k ∧ k ≤ d then
        if d + 1 - k ≤ n then (w ⟨k - 1, by omega⟩).coeff (n - (d + 1 - k)) else 0
      else 0
    have hEq :
        finSum (fun j : Fin (d + 1) =>
          if d - j.val ≤ n then (applyU1 (lineResF d m) w j).coeff (n - (d - j.val)) else 0) =
        finSum (fun j : Fin (d + 1) => F j.val - F (j.val + 1)) := by
      apply finSum_congr
      intro j
      have hjlt := j.isLt
      rw [lineResF_applyU1_coeff]
      dsimp only [F]
      by_cases hjn : d - j.val ≤ n
      · rw [if_pos hjn]
        have hleft :
            (if hi : 0 < j.val then
              (if 1 ≤ n - (d - j.val) then (w ⟨j.val - 1, by omega⟩).coeff (n - (d - j.val) - 1) else 0)
             else 0) =
            (if hk : 0 < j.val ∧ j.val ≤ d then
              if d + 1 - j.val ≤ n then (w ⟨j.val - 1, by omega⟩).coeff (n - (d + 1 - j.val)) else 0
             else 0) := by
          by_cases hj0 : 0 < j.val
          · have hk : 0 < j.val ∧ j.val ≤ d := by omega
            rw [dif_pos hj0, dif_pos hk]
            by_cases h1 : 1 ≤ n - (d - j.val)
            · have h2 : d + 1 - j.val ≤ n := by omega
              have hsub : n - (d - j.val) - 1 = n - (d + 1 - j.val) := by omega
              rw [if_pos h1, if_pos h2, hsub]
            · have h2 : ¬ (d + 1 - j.val ≤ n) := by omega
              rw [if_neg h1, if_neg h2]
          · have hk : ¬ (0 < j.val ∧ j.val ≤ d) := by omega
            rw [dif_neg hj0, dif_neg hk]
        have hright :
            (if hi2 : j.val < d then (w ⟨j.val, hi2⟩).coeff (n - (d - j.val)) else 0) =
            (if hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d then
              if d + 1 - (j.val + 1) ≤ n then
                (w ⟨j.val + 1 - 1, by omega⟩).coeff (n - (d + 1 - (j.val + 1)))
              else 0
             else 0) := by
          by_cases hjd : j.val < d
          · have hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d := by omega
            have hsub : d + 1 - (j.val + 1) = d - j.val := by omega
            rw [dif_pos hjd, dif_pos hk, hsub, if_pos hjn]
            congr 2
          · have hk : ¬ (0 < j.val + 1 ∧ j.val + 1 ≤ d) := by omega
            rw [dif_neg hjd, dif_neg hk]
        rw [hleft, hright]
      · rw [if_neg hjn]
        have hjn1 : ¬ (d + 1 - j.val ≤ n) := by omega
        have hjn2 : ¬ (d + 1 - (j.val + 1) ≤ n) := by omega
        have hL : (if hk : 0 < j.val ∧ j.val ≤ d then
            if d + 1 - j.val ≤ n then (w ⟨j.val - 1, by omega⟩).coeff (n - (d + 1 - j.val)) else 0 else 0) = 0 := by
          by_cases hk : 0 < j.val ∧ j.val ≤ d
          · rw [dif_pos hk, if_neg hjn1]
          · rw [dif_neg hk]
        have hR : (if hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d then
            if d + 1 - (j.val + 1) ≤ n then
              (w ⟨j.val + 1 - 1, by omega⟩).coeff (n - (d + 1 - (j.val + 1)))
            else 0 else 0) = 0 := by
          by_cases hk : 0 < j.val + 1 ∧ j.val + 1 ≤ d
          · rw [dif_pos hk, if_neg hjn2]
          · rw [dif_neg hk]
        rw [hL, hR]
        rfl
    rw [hEq]
    have hneg := finSum_telescope (d + 1) F
    have hswap :
        finSum (fun j : Fin (d + 1) => F j.val - F (j.val + 1)) =
        -finSum (fun j : Fin (d + 1) => F (j.val + 1) - F j.val) := by
      rw [← finSum_neg]
      apply finSum_congr
      intro j
      omega
    rw [hswap, hneg]
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      have h0 : ¬ (0 < 0 ∧ 0 ≤ d) := by omega
      rw [dif_neg h0]
    have hFd : F (d + 1) = 0 := by
      dsimp only [F]
      have hd : ¬ (0 < d + 1 ∧ d + 1 ≤ d) := by omega
      rw [dif_neg hd]
    rw [hF0, hFd]
    rfl
  · -- inj_0: backward induction on j from d - 1 down to 0
    intro w hzero
    have hback : ∀ (k : Nat), ∀ (j : Fin d), d - 1 - j.val = k → polyEq (w j) polyZero := by
      intro k
      induction k with
      | zero =>
          intro j hj n
          have hjlt := j.isLt
          have hi := hzero ⟨d, by omega⟩ n
          rw [lineResF_applyU0_coeff] at hi
          simp only [secZero, polyZero] at hi ⊢
          have hpos : 0 < d := by omega
          have hnot : ¬ (d < d) := by omega
          rw [dif_pos hpos, dif_neg hnot, Int.sub_zero] at hi
          have hjeq : (⟨d - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
          rw [hjeq] at hi
          exact hi
      | succ k ih =>
          intro j hj n
          have hjlt := j.isLt
          have hlt : j.val + 1 < d := by omega
          have hjnext : polyEq (w ⟨j.val + 1, hlt⟩) polyZero := ih ⟨j.val + 1, hlt⟩ (by dsimp only; omega)
          have hi := hzero ⟨j.val + 1, by omega⟩ n
          rw [lineResF_applyU0_coeff] at hi
          simp only [secZero, polyZero] at hi ⊢
          have hpos : 0 < j.val + 1 := by omega
          rw [dif_pos hpos, dif_pos hlt] at hi
          have hjeq : (⟨j.val + 1 - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
          rw [hjeq] at hi
          by_cases hn : 1 ≤ n
          · have hnz := hjnext (n - 1)
            simp only [polyZero] at hnz
            rw [if_pos hn, hnz, Int.sub_zero] at hi
            exact hi
          · rw [if_neg hn, Int.sub_zero] at hi
            exact hi
    intro j
    exact hback (d - 1 - j.val) j rfl
  · -- inj_1: forward induction on j from 0 up to d - 1
    intro w hzero
    have hfwd : ∀ (k : Nat) (hk : k < d), polyEq (w ⟨k, hk⟩) polyZero := by
      intro k
      induction k with
      | zero =>
          intro hk n
          have hi := hzero ⟨0, by omega⟩ n
          rw [lineResF_applyU1_coeff] at hi
          simp only [secZero, polyZero] at hi ⊢
          rw [dif_neg (Nat.lt_irrefl 0), dif_pos hk, Int.zero_sub] at hi
          omega
      | succ k ih =>
          intro hk n
          have hprev := ih (by omega)
          have hi := hzero ⟨k + 1, by omega⟩ n
          rw [lineResF_applyU1_coeff] at hi
          simp only [secZero, polyZero] at hi ⊢
          have hpos : 0 < k + 1 := by omega
          rw [dif_pos hpos, dif_pos hk] at hi
          by_cases hn : 1 ≤ n
          · have hnz := hprev (n - 1)
            simp only [polyZero] at hnz
            have hksub : (⟨k + 1 - 1, by omega⟩ : Fin d) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [if_pos hn, hksub, hnz, Int.zero_sub] at hi
            omega
          · rw [if_neg hn, Int.zero_sub] at hi
            omega
    intro j
    exact hfwd j.val j.isLt
  · -- surj_0
    intro u
    refine ⟨fun j => if j.val = 0 then u ⟨0, by decide⟩ else polyZero, ?_⟩
    intro i n
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    rw [lineResG_applyU0_coeff]
    rw [finSum_single _ ⟨0, Nat.zero_lt_succ d⟩]
    · simp
    · intro j hj
      have hne : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
      by_cases hjn : j.val ≤ n
      · rw [if_pos hjn, if_neg hne]
        rfl
      · rw [if_neg hjn]
  · -- surj_1
    intro u
    refine ⟨fun j => if j.val = d then u ⟨0, by decide⟩ else polyZero, ?_⟩
    intro i n
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    rw [lineResG_applyU1_coeff]
    rw [finSum_single _ ⟨d, by omega⟩]
    · simp
    · intro j hj
      have hne : j.val ≠ d := fun hv => hj (Fin.ext hv)
      by_cases hjn : d - j.val ≤ n
      · rw [if_pos hjn, if_neg hne]
        rfl
      · rw [if_neg hjn]
  · -- exact_0
    intro v hgv
    let w : Fin d → ZPoly := fun j =>
      polyFinSum (fun t : Fin (d - j.val) =>
        polyMul (polyMonom t.val) (v ⟨j.val + 1 + t.val, by have := j.isLt; have := t.isLt; omega⟩))
    refine ⟨w, ?_⟩
    intro ⟨iv, hiv⟩ n
    rw [lineResF_applyU0_coeff]
    have hw_coeff : ∀ (j : Fin d) (k : Nat),
        (w j).coeff k =
          finSum (fun t : Fin (d - j.val) =>
            if t.val ≤ k then (v ⟨j.val + 1 + t.val, by have := j.isLt; have := t.isLt; omega⟩).coeff (k - t.val) else 0) := by
      intro j k
      simp only [w]
      rw [polyFinSum_coeff]
      apply finSum_congr
      intro t
      exact polyMul_monom_coeff t.val _ k
    have hshift : ∀ (j : Fin d),
        (w j).coeff n =
          (v ⟨j.val + 1, by have := j.isLt; omega⟩).coeff n +
          (if hjd : j.val + 1 < d then
            (if 1 ≤ n then (w ⟨j.val + 1, hjd⟩).coeff (n - 1) else 0)
           else 0) := by
      intro j
      have hjlt := j.isLt
      rw [hw_coeff j n]
      have hsplit_eq : 1 + (d - (j.val + 1)) = d - j.val := by omega
      rw [← finSum_cast hsplit_eq]
      rw [finSum_split (a := 1) (b := d - (j.val + 1))]
      have hfirst :
          finSum (fun t : Fin 1 =>
            if (Fin.cast hsplit_eq (Fin.castAdd (d - (j.val + 1)) t)).val ≤ n then
              (v ⟨j.val + 1 + (Fin.cast hsplit_eq (Fin.castAdd (d - (j.val + 1)) t)).val,
                  by have := t.isLt; omega⟩).coeff
                (n - (Fin.cast hsplit_eq (Fin.castAdd (d - (j.val + 1)) t)).val)
            else 0) = (v ⟨j.val + 1, by omega⟩).coeff n := by
        simp [finSum, Fin.last]
      rw [hfirst]
      congr 1
      by_cases hjd : j.val + 1 < d
      · rw [dif_pos hjd]
        by_cases hn : 1 ≤ n
        · rw [if_pos hn]
          rw [hw_coeff ⟨j.val + 1, hjd⟩ (n - 1)]
          apply finSum_congr
          intro t
          simp only [Fin.val_cast, Fin.val_natAdd]
          by_cases ht : 1 + t.val ≤ n
          · have ht' : t.val ≤ n - 1 := by omega
            have hidx : j.val + 1 + (1 + t.val) = j.val + 1 + 1 + t.val := by omega
            have hsub : n - (1 + t.val) = n - 1 - t.val := by omega
            rw [if_pos ht, if_pos ht', hsub]
            congr 2
            exact Fin.ext hidx
          · have ht' : ¬ (t.val ≤ n - 1) := by omega
            rw [if_neg ht, if_neg ht']
        · rw [if_neg hn]
          apply finSum_eq_zero_of_all
          intro t
          have hnot : ¬ ((Fin.cast hsplit_eq (Fin.natAdd 1 t)).val ≤ n) := by
            simp only [Fin.val_cast, Fin.val_natAdd]
            omega
          rw [if_neg hnot]
      · rw [dif_neg hjd]
        apply finSum_eq_zero_of_all
        intro t
        have htlt := t.isLt
        omega
    by_cases hi0 : 0 < iv
    · rw [dif_pos hi0]
      have hsh := hshift ⟨iv - 1, by omega⟩
      have heq1 : (⟨iv - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨iv, hiv⟩ := Fin.ext (by dsimp only; omega)
      dsimp only at hsh
      rw [heq1] at hsh
      by_cases hid : iv < d
      · have hid' : iv - 1 + 1 < d := by omega
        rw [dif_pos hid'] at hsh
        have heq2 : (⟨iv - 1 + 1, hid'⟩ : Fin d) = ⟨iv, hid⟩ := Fin.ext (by dsimp only; omega)
        rw [heq2] at hsh
        rw [dif_pos hid, hsh]
        dsimp only
        omega
      · have hid' : ¬ (iv - 1 + 1 < d) := by omega
        rw [dif_neg hid', Int.add_zero] at hsh
        rw [dif_neg hid, Int.sub_zero]
        exact hsh
    · have hiz : iv = 0 := by omega
      subst hiz
      rw [dif_neg (Nat.lt_irrefl 0), Int.zero_sub]
      have hg0 := hgv ⟨0, by decide⟩ n
      rw [lineResG_applyU0_coeff] at hg0
      simp only [secZero, polyZero] at hg0
      have hsplit1 : 1 + d = d + 1 := by omega
      rw [← finSum_cast hsplit1] at hg0
      rw [finSum_split (a := 1) (b := d)] at hg0
      have hhead :
          finSum (fun t : Fin 1 =>
            if (Fin.cast hsplit1 (Fin.castAdd d t)).val ≤ n then
              (v (Fin.cast hsplit1 (Fin.castAdd d t))).coeff
                (n - (Fin.cast hsplit1 (Fin.castAdd d t)).val)
            else 0) = (v ⟨0, Nat.zero_lt_succ d⟩).coeff n := by
        simp [finSum, Fin.last]
        rfl
      rw [hhead] at hg0
      by_cases hd0 : 0 < d
      · rw [dif_pos hd0]
        have htail :
            finSum (fun t : Fin d =>
              if (Fin.cast hsplit1 (Fin.natAdd 1 t)).val ≤ n then
                (v (Fin.cast hsplit1 (Fin.natAdd 1 t))).coeff
                  (n - (Fin.cast hsplit1 (Fin.natAdd 1 t)).val)
              else 0) =
            (if 1 ≤ n then (w ⟨0, hd0⟩).coeff (n - 1) else 0) := by
          by_cases hn : 1 ≤ n
          · rw [if_pos hn, hw_coeff ⟨0, hd0⟩ (n - 1)]
            have hdsub : d - 0 = d := Nat.sub_zero d
            rw [← finSum_cast hdsub.symm]
            apply finSum_congr
            intro t
            simp only [Fin.val_cast, Fin.val_natAdd]
            by_cases ht : 1 + t.val ≤ n
            · have ht' : t.val ≤ n - 1 := by omega
              have hidx : 0 + 1 + t.val = 1 + t.val := by omega
              have hsub : n - (1 + t.val) = n - 1 - t.val := by omega
              rw [if_pos ht, if_pos ht', hsub]
              congr 2
            · have ht' : ¬ (t.val ≤ n - 1) := by omega
              rw [if_neg ht, if_neg ht']
          · rw [if_neg hn]
            apply finSum_eq_zero_of_all
            intro t
            have hnot : ¬ ((Fin.cast hsplit1 (Fin.natAdd 1 t)).val ≤ n) := by
              simp only [Fin.val_cast, Fin.val_natAdd]
              omega
            rw [if_neg hnot]
        rw [htail] at hg0
        have hv0 : (v ⟨0, Nat.zero_lt_succ d⟩) = v ⟨0, hiv⟩ := rfl
        rw [hv0] at hg0
        dsimp only
        omega
      · rw [dif_neg hd0]
        have htail :
            finSum (fun t : Fin d =>
              if (Fin.cast hsplit1 (Fin.natAdd 1 t)).val ≤ n then
                (v (Fin.cast hsplit1 (Fin.natAdd 1 t))).coeff
                  (n - (Fin.cast hsplit1 (Fin.natAdd 1 t)).val)
              else 0) = 0 := by
          apply finSum_eq_zero_of_all
          intro t
          have htlt := t.isLt
          omega
        rw [htail, Int.add_zero] at hg0
        omega
  · -- exact_1
    intro v hgv
    let w : Fin d → ZPoly := fun j =>
      polyNeg (polyFinSum (fun t : Fin (j.val + 1) =>
        polyMul (polyMonom (j.val - t.val)) (v ⟨t.val, by have := j.isLt; have := t.isLt; omega⟩)))
    refine ⟨w, ?_⟩
    intro ⟨iv, hiv⟩ n
    rw [lineResF_applyU1_coeff]
    have hw_coeff : ∀ (j : Fin d) (k : Nat),
        (w j).coeff k =
          -finSum (fun t : Fin (j.val + 1) =>
            if j.val - t.val ≤ k then (v ⟨t.val, by have := j.isLt; have := t.isLt; omega⟩).coeff (k - (j.val - t.val)) else 0) := by
      intro j k
      simp only [w, polyNeg]
      rw [polyFinSum_coeff]
      congr 1
      apply finSum_congr
      intro t
      exact polyMul_monom_coeff (j.val - t.val) _ k
    have hshift : ∀ (j : Fin d),
        (w j).coeff n =
          -(v ⟨j.val, by have := j.isLt; omega⟩).coeff n +
          (if hj0 : 0 < j.val then
            (if 1 ≤ n then (w ⟨j.val - 1, by have := j.isLt; omega⟩).coeff (n - 1) else 0)
           else 0) := by
      intro j
      have hjlt := j.isLt
      rw [hw_coeff j n]
      simp only [finSum, Fin.val_last, Fin.val_castSucc, Nat.sub_self, Nat.zero_le, ite_true,
        Nat.sub_zero]
      have hhead :
          -finSum (fun t : Fin j.val =>
            if j.val - t.val ≤ n then (v ⟨t.val, by have := t.isLt; omega⟩).coeff (n - (j.val - t.val)) else 0) =
          (if hj0 : 0 < j.val then
            (if 1 ≤ n then (w ⟨j.val - 1, by omega⟩).coeff (n - 1) else 0)
           else 0) := by
        by_cases hj0 : 0 < j.val
        · rw [dif_pos hj0]
          by_cases hn : 1 ≤ n
          · rw [if_pos hn, hw_coeff ⟨j.val - 1, by omega⟩ (n - 1)]
            congr 1
            have hjeq : j.val - 1 + 1 = j.val := by omega
            rw [← finSum_cast hjeq]
            apply finSum_congr
            intro t
            have htlt := t.isLt
            simp only [Fin.val_cast]
            by_cases ht : j.val - t.val ≤ n
            · have ht' : j.val - 1 - t.val ≤ n - 1 := by omega
              have hsub : n - (j.val - t.val) = n - 1 - (j.val - 1 - t.val) := by omega
              rw [if_pos ht, if_pos ht', hsub]
            · have ht' : ¬ (j.val - 1 - t.val ≤ n - 1) := by omega
              rw [if_neg ht, if_neg ht']
          · rw [if_neg hn]
            have hz : finSum (fun t : Fin j.val =>
                if j.val - t.val ≤ n then (v ⟨t.val, by have := t.isLt; omega⟩).coeff (n - (j.val - t.val)) else 0) = 0 := by
              apply finSum_eq_zero_of_all
              intro t
              have htlt := t.isLt
              have hnot : ¬ (j.val - t.val ≤ n) := by omega
              rw [if_neg hnot]
            rw [hz]
            rfl
        · rw [dif_neg hj0]
          have hz : finSum (fun t : Fin j.val =>
              if j.val - t.val ≤ n then (v ⟨t.val, by have := t.isLt; omega⟩).coeff (n - (j.val - t.val)) else 0) = 0 := by
            apply finSum_eq_zero_of_all
            intro t
            have htlt := t.isLt
            omega
          rw [hz]
          rfl
      omega
    by_cases hid : iv < d
    · rw [dif_pos hid]
      have hsh := hshift ⟨iv, hid⟩
      dsimp only at hsh
      by_cases hi0 : 0 < iv
      · rw [dif_pos hi0] at hsh ⊢
        rw [hsh]
        dsimp only
        omega
      · rw [dif_neg hi0] at hsh ⊢
        rw [hsh]
        omega
    · have hid_eq : iv = d := by omega
      subst hid_eq
      rw [dif_neg (Nat.lt_irrefl iv), Int.sub_zero]
      have hg0 := hgv ⟨0, by decide⟩ n
      rw [lineResG_applyU1_coeff] at hg0
      simp only [secZero, polyZero, finSum, Fin.val_last, Fin.val_castSucc, Nat.sub_self,
        Nat.zero_le, ite_true, Nat.sub_zero] at hg0
      by_cases hd0 : 0 < iv
      · rw [dif_pos hd0]
        have hsum :
            finSum (fun t : Fin iv =>
              if iv - t.val ≤ n then (v t.castSucc).coeff (n - (iv - t.val)) else 0) =
            -(if 1 ≤ n then (w ⟨iv - 1, by omega⟩).coeff (n - 1) else 0) := by
          by_cases hn : 1 ≤ n
          · rw [if_pos hn, hw_coeff ⟨iv - 1, by omega⟩ (n - 1), Int.neg_neg]
            have hdeq : iv - 1 + 1 = iv := by omega
            rw [← finSum_cast hdeq]
            apply finSum_congr
            intro t
            have htlt := t.isLt
            simp only [Fin.val_cast]
            by_cases ht : iv - t.val ≤ n
            · have ht' : iv - 1 - t.val ≤ n - 1 := by omega
              have hsub : n - (iv - t.val) = n - 1 - (iv - 1 - t.val) := by omega
              rw [if_pos ht, if_pos ht', hsub]
              rfl
            · have ht' : ¬ (iv - 1 - t.val ≤ n - 1) := by omega
              rw [if_neg ht, if_neg ht']
          · rw [if_neg hn]
            apply finSum_eq_zero_of_all
            intro t
            have htlt := t.isLt
            have hnot : ¬ (iv - t.val ≤ n) := by omega
            rw [if_neg hnot]
        rw [hsum] at hg0
        have hlast : (Fin.last iv : Fin (iv + 1)) = ⟨iv, hiv⟩ := Fin.ext rfl
        rw [hlast] at hg0
        dsimp only
        omega
      · rw [dif_neg hd0]
        have hz : finSum (fun t : Fin iv =>
            if iv - t.val ≤ n then (v t.castSucc).coeff (n - (iv - t.val)) else 0) = 0 := by
          apply finSum_eq_zero_of_all
          intro t
          have htlt := t.isLt
          omega
        rw [hz, Int.zero_add] at hg0
        exact hg0.symm

private theorem euler_non_splitting (m : Int) :
    ∃ (f : BundleHom (constBundle 1 (m - 1)) (constBundle 2 m))
      (g : BundleHom (constBundle 2 m) (constBundle 1 (m + 1))),
      IsGlobalSES f g ∧
      ∀ σ : BundleHom (constBundle 1 (m + 1)) (constBundle 2 m), ¬ isCompIdentity g σ := by
  refine ⟨lineResF 1 m, lineResG 1 m, lineRes_ses 1 m, ?_⟩
  intro σ hcomp
  have h00 := (hcomp ⟨0, by decide⟩ ⟨0, by decide⟩).1 0
  simp only [ite_true, polyOne] at h00
  rw [polyFinSum_coeff, finSum_two] at h00
  have hσ0 := (poly_transition_vanish (by omega : m < m + 1) (σ.compat ⟨0, by decide⟩ ⟨0, by decide⟩)).1
  have hσ1 := (poly_transition_vanish (by omega : m < m + 1) (σ.compat ⟨1, by decide⟩ ⟨0, by decide⟩)).1
  have hmul0 : (polyMul ((lineResG 1 m).mat0 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (σ.mat0 ⟨0, by decide⟩ ⟨0, by decide⟩)).coeff 0 = 0 := by
    simp only [polyMul]
    apply finSum_eq_zero_of_all
    intro k
    have hk := hσ0 (0 - k.val)
    simp only [polyZero] at hk
    rw [hk, Int.mul_zero]
  have hmul1 : (polyMul ((lineResG 1 m).mat0 ⟨0, by decide⟩ ⟨1, by decide⟩)
      (σ.mat0 ⟨1, by decide⟩ ⟨0, by decide⟩)).coeff 0 = 0 := by
    simp only [polyMul]
    apply finSum_eq_zero_of_all
    intro k
    have hk := hσ1 (0 - k.val)
    simp only [polyZero] at hk
    rw [hk, Int.mul_zero]
  rw [hmul0, hmul1] at h00
  omega

-- Direct-sum machinery for global short exact sequences

private def bundleAppend {p1 p2 : Nat} (a1 : Fin p1 → Int) (a2 : Fin p2 → Int) :
    Fin (p1 + p2) → Int :=
  fun idx => if h : idx.val < p1 then a1 ⟨idx.val, h⟩ else a2 ⟨idx.val - p1, by have := idx.isLt; omega⟩

private def homDirectSum {p1 p2 q1 q2 : Nat}
    {a1 : Fin p1 → Int} {a2 : Fin p2 → Int}
    {b1 : Fin q1 → Int} {b2 : Fin q2 → Int}
    (φ1 : BundleHom a1 b1) (φ2 : BundleHom a2 b2) :
    BundleHom (bundleAppend a1 a2) (bundleAppend b1 b2) where
  mat0 := fun i j =>
    if hi : i.val < q1 then
      if hj : j.val < p1 then φ1.mat0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else polyZero
    else
      if hj : j.val < p1 then polyZero
      else φ2.mat0 ⟨i.val - q1, by have := i.isLt; omega⟩ ⟨j.val - p1, by have := j.isLt; omega⟩
  mat1 := fun i j =>
    if hi : i.val < q1 then
      if hj : j.val < p1 then φ1.mat1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else polyZero
    else
      if hj : j.val < p1 then polyZero
      else φ2.mat1 ⟨i.val - q1, by have := i.isLt; omega⟩ ⟨j.val - p1, by have := j.isLt; omega⟩
  compat := fun i j n => by
    dsimp only [bundleAppend]
    by_cases hi : i.val < q1
    · by_cases hj : j.val < p1
      · rw [dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj]
        exact φ1.compat ⟨i.val, hi⟩ ⟨j.val, hj⟩ n
      · rw [dif_pos hi, dif_neg hj, dif_pos hi, dif_neg hj, dif_pos hi, dif_neg hj]
        cases n <;> cases (b1 ⟨i.val, hi⟩ - a2 ⟨j.val - p1, by have := j.isLt; omega⟩ - _) <;> rfl
    · by_cases hj : j.val < p1
      · rw [dif_neg hi, dif_pos hj, dif_neg hi, dif_pos hj, dif_neg hi, dif_pos hj]
        cases n <;> cases (b2 ⟨i.val - q1, by have := i.isLt; omega⟩ - a1 ⟨j.val, hj⟩ - _) <;> rfl
      · rw [dif_neg hi, dif_neg hj, dif_neg hi, dif_neg hj, dif_neg hi, dif_neg hj]
        exact φ2.compat ⟨i.val - q1, by have := i.isLt; omega⟩ ⟨j.val - p1, by have := j.isLt; omega⟩ n

private theorem applyU0_directSum_left {p1 p2 q1 q2 : Nat}
    {a1 : Fin p1 → Int} {a2 : Fin p2 → Int}
    {b1 : Fin q1 → Int} {b2 : Fin q2 → Int}
    (φ1 : BundleHom a1 b1) (φ2 : BundleHom a2 b2)
    (v : Fin (p1 + p2) → ZPoly) (i : Fin q1) :
    polyEq (applyU0 (homDirectSum φ1 φ2) v (Fin.castAdd q2 i))
           (applyU0 φ1 (fun j => v (Fin.castAdd p2 j)) i) := by
  intro n
  simp only [applyU0, homDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff, finSum_split (a := p1) (b := p2)]
  have h1 :
      finSum (fun j : Fin p1 =>
        (polyMul (if hi : (Fin.castAdd q2 i).val < q1 then
                    if hj : (Fin.castAdd p2 j).val < p1 then
                      φ1.mat0 ⟨(Fin.castAdd q2 i).val, hi⟩ ⟨(Fin.castAdd p2 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.castAdd p2 j).val < p1 then polyZero
                    else φ2.mat0 ⟨(Fin.castAdd q2 i).val - q1, by have := (Fin.castAdd q2 i).isLt; omega⟩
                                 ⟨(Fin.castAdd p2 j).val - p1, by have := (Fin.castAdd p2 j).isLt; omega⟩)
          (v (Fin.castAdd p2 j))).coeff n) =
      finSum (fun j : Fin p1 => (polyMul (φ1.mat0 i j) (v (Fin.castAdd p2 j))).coeff n) := by
    apply finSum_congr
    intro j
    simp [Fin.val_castAdd, i.isLt, j.isLt]
  have h2 :
      finSum (fun j : Fin p2 =>
        (polyMul (if hi : (Fin.castAdd q2 i).val < q1 then
                    if hj : (Fin.natAdd p1 j).val < p1 then
                      φ1.mat0 ⟨(Fin.castAdd q2 i).val, hi⟩ ⟨(Fin.natAdd p1 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.natAdd p1 j).val < p1 then polyZero
                    else φ2.mat0 ⟨(Fin.castAdd q2 i).val - q1, by have := (Fin.castAdd q2 i).isLt; omega⟩
                                 ⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩)
          (v (Fin.natAdd p1 j))).coeff n) = 0 := by
    apply finSum_eq_zero_of_all
    intro j
    have hnot : ¬ ((Fin.natAdd p1 j).val < p1) := by simp
    simp only [Fin.val_castAdd, i.isLt, hnot, dite_true, dite_false]
    exact polyMul_zero_left _ n
  rw [h1, h2, Int.add_zero]

private theorem applyU0_directSum_right {p1 p2 q1 q2 : Nat}
    {a1 : Fin p1 → Int} {a2 : Fin p2 → Int}
    {b1 : Fin q1 → Int} {b2 : Fin q2 → Int}
    (φ1 : BundleHom a1 b1) (φ2 : BundleHom a2 b2)
    (v : Fin (p1 + p2) → ZPoly) (i : Fin q2) :
    polyEq (applyU0 (homDirectSum φ1 φ2) v (Fin.natAdd q1 i))
           (applyU0 φ2 (fun j => v (Fin.natAdd p1 j)) i) := by
  intro n
  simp only [applyU0, homDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff, finSum_split (a := p1) (b := p2)]
  have hni : ¬ ((Fin.natAdd q1 i).val < q1) := by simp
  have h1 :
      finSum (fun j : Fin p1 =>
        (polyMul (if hi : (Fin.natAdd q1 i).val < q1 then
                    if hj : (Fin.castAdd p2 j).val < p1 then
                      φ1.mat0 ⟨(Fin.natAdd q1 i).val, hi⟩ ⟨(Fin.castAdd p2 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.castAdd p2 j).val < p1 then polyZero
                    else φ2.mat0 ⟨(Fin.natAdd q1 i).val - q1, by have := (Fin.natAdd q1 i).isLt; omega⟩
                                 ⟨(Fin.castAdd p2 j).val - p1, by have := (Fin.castAdd p2 j).isLt; omega⟩)
          (v (Fin.castAdd p2 j))).coeff n) = 0 := by
    apply finSum_eq_zero_of_all
    intro j
    simp only [hni, Fin.val_castAdd, j.isLt, dite_false, dite_true]
    exact polyMul_zero_left _ n
  have h2 :
      finSum (fun j : Fin p2 =>
        (polyMul (if hi : (Fin.natAdd q1 i).val < q1 then
                    if hj : (Fin.natAdd p1 j).val < p1 then
                      φ1.mat0 ⟨(Fin.natAdd q1 i).val, hi⟩ ⟨(Fin.natAdd p1 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.natAdd p1 j).val < p1 then polyZero
                    else φ2.mat0 ⟨(Fin.natAdd q1 i).val - q1, by have := (Fin.natAdd q1 i).isLt; omega⟩
                                 ⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩)
          (v (Fin.natAdd p1 j))).coeff n) =
      finSum (fun j : Fin p2 => (polyMul (φ2.mat0 i j) (v (Fin.natAdd p1 j))).coeff n) := by
    apply finSum_congr
    intro j
    have hnj : ¬ ((Fin.natAdd p1 j).val < p1) := by simp
    simp only [hni, hnj, dite_false]
    have hi' : (⟨(Fin.natAdd q1 i).val - q1, by have := (Fin.natAdd q1 i).isLt; omega⟩ : Fin q2) = i :=
      Fin.ext (by simp)
    have hj' : (⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩ : Fin p2) = j :=
      Fin.ext (by simp)
    rw [hi', hj']
  rw [h1, h2, Int.zero_add]

private theorem applyU1_directSum_left {p1 p2 q1 q2 : Nat}
    {a1 : Fin p1 → Int} {a2 : Fin p2 → Int}
    {b1 : Fin q1 → Int} {b2 : Fin q2 → Int}
    (φ1 : BundleHom a1 b1) (φ2 : BundleHom a2 b2)
    (v : Fin (p1 + p2) → ZPoly) (i : Fin q1) :
    polyEq (applyU1 (homDirectSum φ1 φ2) v (Fin.castAdd q2 i))
           (applyU1 φ1 (fun j => v (Fin.castAdd p2 j)) i) := by
  intro n
  simp only [applyU1, homDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff, finSum_split (a := p1) (b := p2)]
  have h1 :
      finSum (fun j : Fin p1 =>
        (polyMul (if hi : (Fin.castAdd q2 i).val < q1 then
                    if hj : (Fin.castAdd p2 j).val < p1 then
                      φ1.mat1 ⟨(Fin.castAdd q2 i).val, hi⟩ ⟨(Fin.castAdd p2 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.castAdd p2 j).val < p1 then polyZero
                    else φ2.mat1 ⟨(Fin.castAdd q2 i).val - q1, by have := (Fin.castAdd q2 i).isLt; omega⟩
                                 ⟨(Fin.castAdd p2 j).val - p1, by have := (Fin.castAdd p2 j).isLt; omega⟩)
          (v (Fin.castAdd p2 j))).coeff n) =
      finSum (fun j : Fin p1 => (polyMul (φ1.mat1 i j) (v (Fin.castAdd p2 j))).coeff n) := by
    apply finSum_congr
    intro j
    simp [Fin.val_castAdd, i.isLt, j.isLt]
  have h2 :
      finSum (fun j : Fin p2 =>
        (polyMul (if hi : (Fin.castAdd q2 i).val < q1 then
                    if hj : (Fin.natAdd p1 j).val < p1 then
                      φ1.mat1 ⟨(Fin.castAdd q2 i).val, hi⟩ ⟨(Fin.natAdd p1 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.natAdd p1 j).val < p1 then polyZero
                    else φ2.mat1 ⟨(Fin.castAdd q2 i).val - q1, by have := (Fin.castAdd q2 i).isLt; omega⟩
                                 ⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩)
          (v (Fin.natAdd p1 j))).coeff n) = 0 := by
    apply finSum_eq_zero_of_all
    intro j
    have hnot : ¬ ((Fin.natAdd p1 j).val < p1) := by simp
    simp only [Fin.val_castAdd, i.isLt, hnot, dite_true, dite_false]
    exact polyMul_zero_left _ n
  rw [h1, h2, Int.add_zero]

private theorem applyU1_directSum_right {p1 p2 q1 q2 : Nat}
    {a1 : Fin p1 → Int} {a2 : Fin p2 → Int}
    {b1 : Fin q1 → Int} {b2 : Fin q2 → Int}
    (φ1 : BundleHom a1 b1) (φ2 : BundleHom a2 b2)
    (v : Fin (p1 + p2) → ZPoly) (i : Fin q2) :
    polyEq (applyU1 (homDirectSum φ1 φ2) v (Fin.natAdd q1 i))
           (applyU1 φ2 (fun j => v (Fin.natAdd p1 j)) i) := by
  intro n
  simp only [applyU1, homDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff, finSum_split (a := p1) (b := p2)]
  have hni : ¬ ((Fin.natAdd q1 i).val < q1) := by simp
  have h1 :
      finSum (fun j : Fin p1 =>
        (polyMul (if hi : (Fin.natAdd q1 i).val < q1 then
                    if hj : (Fin.castAdd p2 j).val < p1 then
                      φ1.mat1 ⟨(Fin.natAdd q1 i).val, hi⟩ ⟨(Fin.castAdd p2 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.castAdd p2 j).val < p1 then polyZero
                    else φ2.mat1 ⟨(Fin.natAdd q1 i).val - q1, by have := (Fin.natAdd q1 i).isLt; omega⟩
                                 ⟨(Fin.castAdd p2 j).val - p1, by have := (Fin.castAdd p2 j).isLt; omega⟩)
          (v (Fin.castAdd p2 j))).coeff n) = 0 := by
    apply finSum_eq_zero_of_all
    intro j
    simp only [hni, Fin.val_castAdd, j.isLt, dite_false, dite_true]
    exact polyMul_zero_left _ n
  have h2 :
      finSum (fun j : Fin p2 =>
        (polyMul (if hi : (Fin.natAdd q1 i).val < q1 then
                    if hj : (Fin.natAdd p1 j).val < p1 then
                      φ1.mat1 ⟨(Fin.natAdd q1 i).val, hi⟩ ⟨(Fin.natAdd p1 j).val, hj⟩
                    else polyZero
                  else
                    if hj : (Fin.natAdd p1 j).val < p1 then polyZero
                    else φ2.mat1 ⟨(Fin.natAdd q1 i).val - q1, by have := (Fin.natAdd q1 i).isLt; omega⟩
                                 ⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩)
          (v (Fin.natAdd p1 j))).coeff n) =
      finSum (fun j : Fin p2 => (polyMul (φ2.mat1 i j) (v (Fin.natAdd p1 j))).coeff n) := by
    apply finSum_congr
    intro j
    have hnj : ¬ ((Fin.natAdd p1 j).val < p1) := by simp
    simp only [hni, hnj, dite_false]
    have hi' : (⟨(Fin.natAdd q1 i).val - q1, by have := (Fin.natAdd q1 i).isLt; omega⟩ : Fin q2) = i :=
      Fin.ext (by simp)
    have hj' : (⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩ : Fin p2) = j :=
      Fin.ext (by simp)
    rw [hi', hj']
  rw [h1, h2, Int.zero_add]

private theorem applyU0_congr {p q : Nat} {a : Fin p → Int} {b : Fin q → Int}
    (φ : BundleHom a b) {u v : Fin p → ZPoly} (h : secEq u v) :
    secEq (applyU0 φ u) (applyU0 φ v) := by
  intro i n
  simp only [applyU0]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  apply finSum_congr
  intro j
  simp only [polyMul]
  apply finSum_congr
  intro k
  rw [h j (n - k.val)]

private theorem applyU1_congr {p q : Nat} {a : Fin p → Int} {b : Fin q → Int}
    (φ : BundleHom a b) {u v : Fin p → ZPoly} (h : secEq u v) :
    secEq (applyU1 φ u) (applyU1 φ v) := by
  intro i n
  simp only [applyU1]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  apply finSum_congr
  intro j
  simp only [polyMul]
  apply finSum_congr
  intro k
  rw [h j (n - k.val)]

private def secAppend {p1 p2 : Nat} (u1 : Fin p1 → ZPoly) (u2 : Fin p2 → ZPoly) :
    Fin (p1 + p2) → ZPoly :=
  fun i => if h : i.val < p1 then u1 ⟨i.val, h⟩ else u2 ⟨i.val - p1, by have := i.isLt; omega⟩

private theorem ses_directSum {p1 p2 q1 q2 r1 r2 : Nat}
    {a1 : Fin p1 → Int} {a2 : Fin p2 → Int}
    {b1 : Fin q1 → Int} {b2 : Fin q2 → Int}
    {c1 : Fin r1 → Int} {c2 : Fin r2 → Int}
    {f1 : BundleHom a1 b1} {g1 : BundleHom b1 c1}
    {f2 : BundleHom a2 b2} {g2 : BundleHom b2 c2}
    (h1 : IsGlobalSES f1 g1) (h2 : IsGlobalSES f2 g2) :
    IsGlobalSES (homDirectSum f1 f2) (homDirectSum g1 g2) := by
  rcases h1 with ⟨hc01, hc11, hi01, hi11, hs01, hs11, he01, he11⟩
  rcases h2 with ⟨hc02, hc12, hi02, hi12, hs02, hs12, he02, he12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w i
    by_cases hi : i.val < r1
    · have hieq : Fin.castAdd r2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      refine polyEq_trans (applyU0_directSum_left g1 g2 _ _) ?_
      refine polyEq_trans (applyU0_congr g1 (fun j => applyU0_directSum_left f1 f2 w j) _) ?_
      exact hc01 (fun j => w (Fin.castAdd p2 j)) ⟨i.val, hi⟩
    · have hieq : Fin.natAdd r1 ⟨i.val - r1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      refine polyEq_trans (applyU0_directSum_right g1 g2 _ _) ?_
      refine polyEq_trans (applyU0_congr g2 (fun j => applyU0_directSum_right f1 f2 w j) _) ?_
      exact hc02 (fun j => w (Fin.natAdd p1 j)) ⟨i.val - r1, by have := i.isLt; omega⟩
  · intro w i
    by_cases hi : i.val < r1
    · have hieq : Fin.castAdd r2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      refine polyEq_trans (applyU1_directSum_left g1 g2 _ _) ?_
      refine polyEq_trans (applyU1_congr g1 (fun j => applyU1_directSum_left f1 f2 w j) _) ?_
      exact hc11 (fun j => w (Fin.castAdd p2 j)) ⟨i.val, hi⟩
    · have hieq : Fin.natAdd r1 ⟨i.val - r1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      refine polyEq_trans (applyU1_directSum_right g1 g2 _ _) ?_
      refine polyEq_trans (applyU1_congr g2 (fun j => applyU1_directSum_right f1 f2 w j) _) ?_
      exact hc12 (fun j => w (Fin.natAdd p1 j)) ⟨i.val - r1, by have := i.isLt; omega⟩
  · intro w hw i
    have hL : secEq (fun j => w (Fin.castAdd p2 j)) secZero :=
      hi01 _ (fun j => polyEq_trans (polyEq_symm (applyU0_directSum_left f1 f2 w j)) (hw (Fin.castAdd q2 j)))
    have hR : secEq (fun j => w (Fin.natAdd p1 j)) secZero :=
      hi02 _ (fun j => polyEq_trans (polyEq_symm (applyU0_directSum_right f1 f2 w j)) (hw (Fin.natAdd q1 j)))
    by_cases hi : i.val < p1
    · have hieq : Fin.castAdd p2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      exact hL ⟨i.val, hi⟩
    · have hieq : Fin.natAdd p1 ⟨i.val - p1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      exact hR ⟨i.val - p1, by have := i.isLt; omega⟩
  · intro w hw i
    have hL : secEq (fun j => w (Fin.castAdd p2 j)) secZero :=
      hi11 _ (fun j => polyEq_trans (polyEq_symm (applyU1_directSum_left f1 f2 w j)) (hw (Fin.castAdd q2 j)))
    have hR : secEq (fun j => w (Fin.natAdd p1 j)) secZero :=
      hi12 _ (fun j => polyEq_trans (polyEq_symm (applyU1_directSum_right f1 f2 w j)) (hw (Fin.natAdd q1 j)))
    by_cases hi : i.val < p1
    · have hieq : Fin.castAdd p2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      exact hL ⟨i.val, hi⟩
    · have hieq : Fin.natAdd p1 ⟨i.val - p1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      exact hR ⟨i.val - p1, by have := i.isLt; omega⟩
  · intro u
    rcases hs01 (fun i => u (Fin.castAdd r2 i)) with ⟨v1, hv1⟩
    rcases hs02 (fun i => u (Fin.natAdd r1 i)) with ⟨v2, hv2⟩
    refine ⟨secAppend v1 v2, ?_⟩
    intro i
    by_cases hi : i.val < r1
    · have hieq : Fin.castAdd r2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      refine polyEq_trans (applyU0_directSum_left g1 g2 _ _) ?_
      refine polyEq_trans (applyU0_congr g1 (fun j => by
        simp only [secAppend, Fin.val_castAdd, j.isLt, dite_true]
        exact polyEq_refl _) _) ?_
      exact hv1 ⟨i.val, hi⟩
    · have hieq : Fin.natAdd r1 ⟨i.val - r1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      refine polyEq_trans (applyU0_directSum_right g1 g2 _ _) ?_
      refine polyEq_trans (applyU0_congr g2 (fun j => by
        have hnj : ¬ ((Fin.natAdd q1 j).val < q1) := by simp
        simp only [secAppend, hnj, dite_false]
        have hj' : (⟨(Fin.natAdd q1 j).val - q1, by have := (Fin.natAdd q1 j).isLt; omega⟩ : Fin q2) = j :=
          Fin.ext (by simp)
        rw [hj']
        exact polyEq_refl _) _) ?_
      exact hv2 ⟨i.val - r1, by have := i.isLt; omega⟩
  · intro u
    rcases hs11 (fun i => u (Fin.castAdd r2 i)) with ⟨v1, hv1⟩
    rcases hs12 (fun i => u (Fin.natAdd r1 i)) with ⟨v2, hv2⟩
    refine ⟨secAppend v1 v2, ?_⟩
    intro i
    by_cases hi : i.val < r1
    · have hieq : Fin.castAdd r2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      refine polyEq_trans (applyU1_directSum_left g1 g2 _ _) ?_
      refine polyEq_trans (applyU1_congr g1 (fun j => by
        simp only [secAppend, Fin.val_castAdd, j.isLt, dite_true]
        exact polyEq_refl _) _) ?_
      exact hv1 ⟨i.val, hi⟩
    · have hieq : Fin.natAdd r1 ⟨i.val - r1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      refine polyEq_trans (applyU1_directSum_right g1 g2 _ _) ?_
      refine polyEq_trans (applyU1_congr g2 (fun j => by
        have hnj : ¬ ((Fin.natAdd q1 j).val < q1) := by simp
        simp only [secAppend, hnj, dite_false]
        have hj' : (⟨(Fin.natAdd q1 j).val - q1, by have := (Fin.natAdd q1 j).isLt; omega⟩ : Fin q2) = j :=
          Fin.ext (by simp)
        rw [hj']
        exact polyEq_refl _) _) ?_
      exact hv2 ⟨i.val - r1, by have := i.isLt; omega⟩
  · intro v hv
    have hv1 : secEq (applyU0 g1 (fun j => v (Fin.castAdd q2 j))) secZero :=
      fun i => polyEq_trans (polyEq_symm (applyU0_directSum_left g1 g2 v i)) (hv (Fin.castAdd r2 i))
    have hv2 : secEq (applyU0 g2 (fun j => v (Fin.natAdd q1 j))) secZero :=
      fun i => polyEq_trans (polyEq_symm (applyU0_directSum_right g1 g2 v i)) (hv (Fin.natAdd r1 i))
    rcases he01 _ hv1 with ⟨w1, hw1⟩
    rcases he02 _ hv2 with ⟨w2, hw2⟩
    refine ⟨secAppend w1 w2, ?_⟩
    intro i
    by_cases hi : i.val < q1
    · have hieq : Fin.castAdd q2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      refine polyEq_trans (applyU0_directSum_left f1 f2 _ _) ?_
      refine polyEq_trans (applyU0_congr f1 (fun j => by
        simp only [secAppend, Fin.val_castAdd, j.isLt, dite_true]
        exact polyEq_refl _) _) ?_
      exact hw1 ⟨i.val, hi⟩
    · have hieq : Fin.natAdd q1 ⟨i.val - q1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      refine polyEq_trans (applyU0_directSum_right f1 f2 _ _) ?_
      refine polyEq_trans (applyU0_congr f2 (fun j => by
        have hnj : ¬ ((Fin.natAdd p1 j).val < p1) := by simp
        simp only [secAppend, hnj, dite_false]
        have hj' : (⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩ : Fin p2) = j :=
          Fin.ext (by simp)
        rw [hj']
        exact polyEq_refl _) _) ?_
      exact hw2 ⟨i.val - q1, by have := i.isLt; omega⟩
  · intro v hv
    have hv1 : secEq (applyU1 g1 (fun j => v (Fin.castAdd q2 j))) secZero :=
      fun i => polyEq_trans (polyEq_symm (applyU1_directSum_left g1 g2 v i)) (hv (Fin.castAdd r2 i))
    have hv2 : secEq (applyU1 g2 (fun j => v (Fin.natAdd q1 j))) secZero :=
      fun i => polyEq_trans (polyEq_symm (applyU1_directSum_right g1 g2 v i)) (hv (Fin.natAdd r1 i))
    rcases he11 _ hv1 with ⟨w1, hw1⟩
    rcases he12 _ hv2 with ⟨w2, hw2⟩
    refine ⟨secAppend w1 w2, ?_⟩
    intro i
    by_cases hi : i.val < q1
    · have hieq : Fin.castAdd q2 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hieq]
      refine polyEq_trans (applyU1_directSum_left f1 f2 _ _) ?_
      refine polyEq_trans (applyU1_congr f1 (fun j => by
        simp only [secAppend, Fin.val_castAdd, j.isLt, dite_true]
        exact polyEq_refl _) _) ?_
      exact hw1 ⟨i.val, hi⟩
    · have hieq : Fin.natAdd q1 ⟨i.val - q1, by have := i.isLt; omega⟩ = i := Fin.ext (by simp; omega)
      rw [← hieq]
      refine polyEq_trans (applyU1_directSum_right f1 f2 _ _) ?_
      refine polyEq_trans (applyU1_congr f2 (fun j => by
        have hnj : ¬ ((Fin.natAdd p1 j).val < p1) := by simp
        simp only [secAppend, hnj, dite_false]
        have hj' : (⟨(Fin.natAdd p1 j).val - p1, by have := (Fin.natAdd p1 j).isLt; omega⟩ : Fin p2) = j :=
          Fin.ext (by simp)
        rw [hj']
        exact polyEq_refl _) _) ?_
      exact hw2 ⟨i.val - q1, by have := i.isLt; omega⟩

private theorem pure_degree_resolution_exists :
    ∀ (r : Nat) (a : Fin r → Int) (m : Int),
      (∀ i : Fin r, m ≤ a i) →
      let D : Nat := finSumNat (fun i : Fin r => (a i - m).toNat)
      ∃ (f : BundleHom (constBundle D (m - 1)) (constBundle (D + r) m))
        (g : BundleHom (constBundle (D + r) m) a),
        IsGlobalSES f g
  | 0, a, m, _ => by
      dsimp only [finSumNat]
      let f : BundleHom (constBundle 0 (m - 1)) (constBundle 0 m) :=
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun i _ => i.elim0⟩
      let g : BundleHom (constBundle 0 m) a :=
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun i _ => i.elim0⟩
      refine ⟨f, g, ?_⟩
      refine ⟨fun _ i => i.elim0, fun _ i => i.elim0,
              fun _ _ i => i.elim0, fun _ _ i => i.elim0,
              fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
              fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
              fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
              fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | r + 1, a, m, ha => by
      let a' : Fin r → Int := fun i => a i.castSucc
      have ha' : ∀ i : Fin r, m ≤ a' i := fun i => ha i.castSucc
      rcases pure_degree_resolution_exists r a' m ha' with ⟨f1, g1, hses1⟩
      let D' : Nat := finSumNat (fun i : Fin r => (a' i - m).toNat)
      let dLast : Nat := (a (Fin.last r) - m).toNat
      have hlast_eq : m + (dLast : Int) = a (Fin.last r) := by
        have hle := ha (Fin.last r)
        dsimp only [dLast]
        omega
      let f2 := lineResF dLast m
      let g2 := lineResG dLast m
      have hses2 := lineRes_ses dLast m
      have hsesSum := ses_directSum hses1 hses2
      have hmid_dim : (D' + r) + (dLast + 1) = (D' + dLast) + (r + 1) := by omega
      have hdom_val : ∀ j : Fin (D' + dLast),
          bundleAppend (constBundle D' (m - 1)) (constBundle dLast (m - 1)) j =
          constBundle (D' + dLast) (m - 1) j := by
        intro j
        dsimp only [bundleAppend, constBundle]
        split <;> rfl
      have hmid_val : ∀ i : Fin ((D' + r) + (dLast + 1)),
          bundleAppend (constBundle (D' + r) m) (constBundle (dLast + 1) m) i =
          constBundle ((D' + dLast) + (r + 1)) m (Fin.cast hmid_dim i) := by
        intro i
        dsimp only [bundleAppend, constBundle]
        split <;> rfl
      have hcod_val : ∀ i : Fin (r + 1),
          bundleAppend a' (constBundle 1 (m + (dLast : Int))) i = a i := by
        intro i
        dsimp only [bundleAppend, a', constBundle]
        by_cases hi : i.val < r
        · rw [dif_pos hi]
          congr 1
        · rw [dif_neg hi]
          have hilt := i.isLt
          have hlast : i = Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hlast]
          exact hlast_eq
      let fSum := homDirectSum f1 f2
      let gSum := homDirectSum g1 g2
      let f : BundleHom (constBundle (D' + dLast) (m - 1)) (constBundle ((D' + dLast) + (r + 1)) m) :=
        { mat0 := fun i j => fSum.mat0 (Fin.cast hmid_dim.symm i) j
          mat1 := fun i j => fSum.mat1 (Fin.cast hmid_dim.symm i) j
          compat := fun i j => by
            have hc := fSum.compat (Fin.cast hmid_dim.symm i) j
            rw [hdom_val j, hmid_val (Fin.cast hmid_dim.symm i)] at hc
            simpa using hc }
      let g : BundleHom (constBundle ((D' + dLast) + (r + 1)) m) a :=
        { mat0 := fun i j => gSum.mat0 i (Fin.cast hmid_dim.symm j)
          mat1 := fun i j => gSum.mat1 i (Fin.cast hmid_dim.symm j)
          compat := fun i j => by
            have hc := gSum.compat i (Fin.cast hmid_dim.symm j)
            rw [hcod_val i, hmid_val (Fin.cast hmid_dim.symm j)] at hc
            simpa using hc }
      have hD_eq : finSumNat (fun i : Fin (r + 1) => (a i - m).toNat) = D' + dLast := rfl
      rw [hD_eq]
      refine ⟨f, g, ?_⟩
      have happF0 : ∀ w i, polyEq (applyU0 f w i) (applyU0 fSum w (Fin.cast hmid_dim.symm i)) :=
        fun _ _ => polyEq_refl _
      have happF1 : ∀ w i, polyEq (applyU1 f w i) (applyU1 fSum w (Fin.cast hmid_dim.symm i)) :=
        fun _ _ => polyEq_refl _
      have happG0 : ∀ v i, polyEq (applyU0 g v i) (applyU0 gSum (fun j => v (Fin.cast hmid_dim j)) i) := by
        intro v i n
        simp only [applyU0, g]
        rw [polyFinSum_coeff, polyFinSum_coeff]
        rw [← finSum_cast hmid_dim]
        apply finSum_congr
        intro j
        have hj : Fin.cast hmid_dim.symm (Fin.cast hmid_dim j) = j := Fin.ext rfl
        rw [hj]
      have happG1 : ∀ v i, polyEq (applyU1 g v i) (applyU1 gSum (fun j => v (Fin.cast hmid_dim j)) i) := by
        intro v i n
        simp only [applyU1, g]
        rw [polyFinSum_coeff, polyFinSum_coeff]
        rw [← finSum_cast hmid_dim]
        apply finSum_congr
        intro j
        have hj : Fin.cast hmid_dim.symm (Fin.cast hmid_dim j) = j := Fin.ext rfl
        rw [hj]
      rcases hsesSum with ⟨hc0, hc1, hi0, hi1, hs0, hs1, he0, he1⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w i
        refine polyEq_trans (happG0 _ i) ?_
        refine polyEq_trans (applyU0_congr gSum (fun j => by
          have hj : Fin.cast hmid_dim.symm (Fin.cast hmid_dim j) = j := Fin.ext rfl
          simpa [hj] using happF0 w (Fin.cast hmid_dim j)) i) ?_
        exact hc0 w i
      · intro w i
        refine polyEq_trans (happG1 _ i) ?_
        refine polyEq_trans (applyU1_congr gSum (fun j => by
          have hj : Fin.cast hmid_dim.symm (Fin.cast hmid_dim j) = j := Fin.ext rfl
          simpa [hj] using happF1 w (Fin.cast hmid_dim j)) i) ?_
        exact hc1 w i
      · intro w hw
        apply hi0 w
        intro j
        exact polyEq_trans (polyEq_symm (happF0 w (Fin.cast hmid_dim j))) (hw (Fin.cast hmid_dim j))
      · intro w hw
        apply hi1 w
        intro j
        exact polyEq_trans (polyEq_symm (happF1 w (Fin.cast hmid_dim j))) (hw (Fin.cast hmid_dim j))
      · intro u
        rcases hs0 u with ⟨v, hv⟩
        refine ⟨fun j => v (Fin.cast hmid_dim.symm j), ?_⟩
        intro i
        refine polyEq_trans (happG0 _ i) ?_
        exact hv i
      · intro u
        rcases hs1 u with ⟨v, hv⟩
        refine ⟨fun j => v (Fin.cast hmid_dim.symm j), ?_⟩
        intro i
        refine polyEq_trans (happG1 _ i) ?_
        exact hv i
      · intro v hv
        have hv' : secEq (applyU0 gSum (fun j => v (Fin.cast hmid_dim j))) secZero :=
          fun i => polyEq_trans (polyEq_symm (happG0 v i)) (hv i)
        rcases he0 _ hv' with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        intro i
        refine polyEq_trans (happF0 w i) ?_
        have hi := hw (Fin.cast hmid_dim.symm i)
        simpa using hi
      · intro v hv
        have hv' : secEq (applyU1 gSum (fun j => v (Fin.cast hmid_dim j))) secZero :=
          fun i => polyEq_trans (polyEq_symm (happG1 v i)) (hv i)
        rcases he1 _ hv' with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        intro i
        refine polyEq_trans (happF1 w i) ?_
        have hi := hw (Fin.cast hmid_dim.symm i)
        simpa using hi

/-! ## Section 4: `K₀(ℙ¹) ≅ ℤ[ε]/(ε²)` and Euler Ideal Characterization -/

private def symSum (B : Nat) (h : Int → Int) : Int :=
  finSum (fun k : Fin (2 * B + 1) => h ((k.val : Int) - (B : Int)))

private theorem symSum_congr (B : Nat) {h1 h2 : Int → Int} (heq : ∀ n, h1 n = h2 n) :
    symSum B h1 = symSum B h2 :=
  finSum_congr (fun _ => heq _)

private theorem symSum_add (B : Nat) (h1 h2 : Int → Int) :
    symSum B (fun n => h1 n + h2 n) = symSum B h1 + symSum B h2 :=
  finSum_add _ _

private theorem symSum_neg (B : Nat) (h : Int → Int) :
    symSum B (fun n => -h n) = -symSum B h :=
  finSum_neg _

private theorem symSum_mul_left (B : Nat) (c : Int) (h : Int → Int) :
    symSum B (fun n => c * h n) = c * symSum B h :=
  finSum_mul_left c _

private theorem symSum_step (B : Nat) (h : Int → Int)
    (hpos : h ((B + 1 : Nat) : Int) = 0) (hneg : h (-((B + 1 : Nat) : Int)) = 0) :
    symSum (B + 1) h = symSum B h := by
  unfold symSum
  have heq : (1 + (2 * B + 1)) + 1 = 2 * (B + 1) + 1 := by omega
  rw [← finSum_cast heq]
  rw [finSum_split (a := 1 + (2 * B + 1)) (b := 1)]
  have hlast :
      finSum (fun i : Fin 1 =>
        h (((Fin.cast heq (Fin.natAdd (1 + (2 * B + 1)) i)).val : Int) - ((B + 1 : Nat) : Int))) = 0 := by
    simp only [finSum, Fin.last, Fin.val_cast, Fin.val_natAdd, Int.zero_add]
    have ha : ((1 + (2 * B + 1) + 0 : Nat) : Int) - ((B + 1 : Nat) : Int) = ((B + 1 : Nat) : Int) := by omega
    rw [ha]
    exact hpos
  rw [hlast, Int.add_zero]
  rw [finSum_split (a := 1) (b := 2 * B + 1)]
  have hfirst :
      finSum (fun i : Fin 1 =>
        h (((Fin.cast heq (Fin.castAdd 1 (Fin.castAdd (2 * B + 1) i))).val : Int) - ((B + 1 : Nat) : Int))) = 0 := by
    simp only [finSum, Fin.last, Fin.val_cast, Fin.val_castAdd, Int.zero_add]
    have ha : ((0 : Nat) : Int) - ((B + 1 : Nat) : Int) = -((B + 1 : Nat) : Int) := by omega
    rw [ha]
    exact hneg
  rw [hfirst, Int.zero_add]
  apply finSum_congr
  intro k
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  omega

private theorem symSum_widen (B1 B2 : Nat) (hle : B1 ≤ B2) (h : Int → Int)
    (hz : ∀ n : Int, (B1 : Int) ≤ n ∨ n ≤ -(B1 : Int) → h n = 0) :
    symSum B2 h = symSum B1 h := by
  have hdiff : ∀ d : Nat, symSum (B1 + d) h = symSum B1 h := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        have hstep := symSum_step (B1 + d) h
          (hz _ (Or.inl (by omega)))
          (hz _ (Or.inr (by omega)))
        have heq : B1 + (d + 1) = (B1 + d) + 1 := by omega
        rw [heq, hstep, ih]
  have heq : B2 = B1 + (B2 - B1) := by omega
  rw [heq]
  exact hdiff (B2 - B1)

private theorem symSum_shift (B1 B2 : Nat) (a : Int) (ha : -(B1 : Int) < a ∧ a < (B1 : Int))
    (h : Int → Int) (hz : ∀ n : Int, (B2 : Int) ≤ n ∨ n ≤ -(B2 : Int) → h n = 0) :
    symSum (B1 + B2) (fun n => h (n - a)) = symSum B2 h := by
  have hshift_one : ∀ (M : Nat) (g : Int → Int),
      g (M : Int) = 0 → g (-(M : Int) - 1) = 0 →
      symSum M (fun n => g (n - 1)) = symSum M g := by
    intro M g hM hnegM
    unfold symSum
    have heq1 : 1 + 2 * M = 2 * M + 1 := by omega
    rw [← finSum_cast heq1]
    rw [finSum_split (a := 1) (b := 2 * M)]
    have hL : finSum (fun i : Fin 1 =>
        g (((Fin.cast heq1 (Fin.castAdd (2 * M) i)).val : Int) - (M : Int) - 1)) = 0 := by
      simp only [finSum, Fin.last, Fin.val_cast, Fin.val_castAdd, Int.zero_add]
      have ha' : ((0 : Nat) : Int) - (M : Int) - 1 = -(M : Int) - 1 := by omega
      rw [ha']
      exact hnegM
    rw [hL, Int.zero_add]
    have hR : finSum (fun k : Fin (2 * M + 1) => g ((k.val : Int) - (M : Int))) =
        finSum (fun k : Fin (2 * M) => g ((k.val : Int) - (M : Int))) + g (M : Int) := by
      simp only [finSum, Fin.val_last, Fin.val_castSucc]
      congr 1
      congr 1
      omega
    rw [hR, hM, Int.add_zero]
    apply finSum_congr
    intro k
    simp only [Fin.val_cast, Fin.val_natAdd]
    congr 1
    omega
  have hshift_nat : ∀ (k : Nat) (g : Int → Int),
      k ≤ B1 →
      (∀ n : Int, (B2 : Int) ≤ n ∨ n ≤ -(B2 : Int) → g n = 0) →
      symSum (B1 + B2) (fun n => g (n - (k : Int))) = symSum (B1 + B2) g := by
    intro k
    induction k with
    | zero =>
        intro g _ _
        apply symSum_congr
        intro n
        simp
    | succ k ih =>
        intro g hk hzg
        have hstep := hshift_one (B1 + B2) (fun n => g (n - (k : Int)))
          (hzg _ (Or.inl (by omega)))
          (hzg _ (Or.inr (by omega)))
        have hrew : (fun n : Int => g (n - ((k + 1 : Nat) : Int))) =
            (fun n : Int => g ((n - 1) - (k : Int))) := by
          funext n
          congr 1
          omega
        rw [hrew, hstep, ih g (by omega) hzg]
  have hshift_neg : ∀ (k : Nat) (g : Int → Int),
      k ≤ B1 →
      (∀ n : Int, (B2 : Int) ≤ n ∨ n ≤ -(B2 : Int) → g n = 0) →
      symSum (B1 + B2) (fun n => g (n + (k : Int))) = symSum (B1 + B2) g := by
    intro k g hk hzg
    induction k with
    | zero =>
        apply symSum_congr
        intro n
        simp
    | succ k ih =>
        have hstep := hshift_one (B1 + B2) (fun n => g (n + ((k + 1 : Nat) : Int)))
          (hzg _ (Or.inl (by omega)))
          (hzg _ (Or.inr (by omega)))
        have hrew : (fun n : Int => g ((n - 1) + ((k + 1 : Nat) : Int))) =
            (fun n : Int => g (n + (k : Int))) := by
          funext n
          congr 1
          omega
        rw [hrew] at hstep
        rw [← hstep, ih (by omega)]
  have hwiden := symSum_widen B2 (B1 + B2) (by omega) h hz
  cases a with
  | ofNat k =>
      have hk : k ≤ B1 := by
        have : (k : Int) < (B1 : Int) := ha.2
        omega
      change symSum (B1 + B2) (fun n => h (n - (k : Int))) = symSum B2 h
      rw [hshift_nat k h hk hz, hwiden]
  | negSucc k =>
      have hk : k + 1 ≤ B1 := by
        have : -(B1 : Int) < -((k + 1 : Nat) : Int) := ha.1
        omega
      have hrew : (fun n : Int => h (n - Int.negSucc k)) =
          (fun n : Int => h (n + ((k + 1 : Nat) : Int))) := by
        funext n
        congr 1
      rw [hrew, hshift_neg (k + 1) h hk hz, hwiden]

private theorem rkHom_eq_symSum (f : FreeZ) : rkHom f = symSum f.bound f.coeff := rfl

private theorem degHom_eq_symSum (f : FreeZ) : degHom f = symSum f.bound (fun n => n * f.coeff n) := rfl

private theorem rkHom_widen (f : FreeZ) (B : Nat) (hB : f.bound ≤ B) :
    rkHom f = symSum B f.coeff :=
  (symSum_widen f.bound B hB f.coeff f.zero_out).symm

private theorem degHom_widen (f : FreeZ) (B : Nat) (hB : f.bound ≤ B) :
    degHom f = symSum B (fun n => n * f.coeff n) :=
  (symSum_widen f.bound B hB (fun n => n * f.coeff n) (fun n hn => by
    rw [f.zero_out n hn, Int.mul_zero])).symm

private theorem rkHom_congr {f g : FreeZ} (h : freeEq f g) : rkHom f = rkHom g := by
  let B := max f.bound g.bound
  rw [rkHom_widen f B (Nat.le_max_left _ _), rkHom_widen g B (Nat.le_max_right _ _)]
  exact symSum_congr B h

private theorem degHom_congr {f g : FreeZ} (h : freeEq f g) : degHom f = degHom g := by
  let B := max f.bound g.bound
  rw [degHom_widen f B (Nat.le_max_left _ _), degHom_widen g B (Nat.le_max_right _ _)]
  exact symSum_congr B (fun n => by rw [h n])

private theorem rkHom_add (f g : FreeZ) : rkHom (freeAdd f g) = rkHom f + rkHom g := by
  let B := max f.bound g.bound
  rw [rkHom_eq_symSum (freeAdd f g), rkHom_widen f B (Nat.le_max_left _ _),
      rkHom_widen g B (Nat.le_max_right _ _)]
  exact symSum_add B f.coeff g.coeff

private theorem degHom_add (f g : FreeZ) : degHom (freeAdd f g) = degHom f + degHom g := by
  let B := max f.bound g.bound
  rw [degHom_eq_symSum (freeAdd f g), degHom_widen f B (Nat.le_max_left _ _),
      degHom_widen g B (Nat.le_max_right _ _), ← symSum_add]
  apply symSum_congr
  intro n
  exact Int.mul_add n (f.coeff n) (g.coeff n)

private theorem rkHom_neg (f : FreeZ) : rkHom (freeNeg f) = -rkHom f :=
  symSum_neg f.bound f.coeff

private theorem degHom_neg (f : FreeZ) : degHom (freeNeg f) = -degHom f := by
  rw [degHom_eq_symSum (freeNeg f), degHom_eq_symSum f, ← symSum_neg]
  apply symSum_congr
  intro n
  simp only [freeNeg, Int.mul_neg]

private theorem rkHom_sub (f g : FreeZ) : rkHom (freeSub f g) = rkHom f - rkHom g := by
  unfold freeSub
  rw [rkHom_add, rkHom_neg]
  omega

private theorem degHom_sub (f g : FreeZ) : degHom (freeSub f g) = degHom f - degHom g := by
  unfold freeSub
  rw [degHom_add, degHom_neg]
  omega

private theorem rkHom_smul (c : Int) (f : FreeZ) : rkHom (freeSmul c f) = c * rkHom f :=
  symSum_mul_left f.bound c f.coeff

private theorem degHom_smul (c : Int) (f : FreeZ) : degHom (freeSmul c f) = c * degHom f := by
  rw [degHom_eq_symSum (freeSmul c f), degHom_eq_symSum f, ← symSum_mul_left]
  apply symSum_congr
  intro n
  simp only [freeSmul, Int.mul_left_comm]

private theorem rkHom_linComb :
    ∀ {m : Nat} (c : Fin m → Int) (v : Fin m → FreeZ),
      rkHom (freeLinComb c v) = finSum (fun i : Fin m => c i * rkHom (v i))
  | 0, _, _ => rfl
  | m + 1, c, v => by
      simp only [freeLinComb, finSum]
      rw [rkHom_add, rkHom_smul, rkHom_linComb (fun i => c i.castSucc) (fun i => v i.castSucc)]

private theorem degHom_linComb :
    ∀ {m : Nat} (c : Fin m → Int) (v : Fin m → FreeZ),
      degHom (freeLinComb c v) = finSum (fun i : Fin m => c i * degHom (v i))
  | 0, _, _ => rfl
  | m + 1, c, v => by
      simp only [freeLinComb, finSum]
      rw [degHom_add, degHom_smul, degHom_linComb (fun i => c i.castSucc) (fun i => v i.castSucc)]

private theorem rkHom_basisO (m : Int) : rkHom (basisO m) = 1 := by
  rw [rkHom_eq_symSum]
  unfold symSum basisO
  dsimp only
  let k0 : Fin (2 * (m.natAbs + 1) + 1) := ⟨(m + ((m.natAbs + 1 : Nat) : Int)).toNat, by omega⟩
  rw [finSum_single _ k0]
  · have heq : (k0.val : Int) - ((m.natAbs + 1 : Nat) : Int) = m := by
      dsimp only [k0]
      omega
    rw [if_pos heq]
  · intro i hi
    have hne : (i.val : Int) - ((m.natAbs + 1 : Nat) : Int) ≠ m := by
      intro heq
      apply hi
      apply Fin.ext
      dsimp only [k0]
      omega
    rw [if_neg hne]

private theorem degHom_basisO (m : Int) : degHom (basisO m) = m := by
  rw [degHom_eq_symSum]
  unfold symSum basisO
  dsimp only
  let k0 : Fin (2 * (m.natAbs + 1) + 1) := ⟨(m + ((m.natAbs + 1 : Nat) : Int)).toNat, by omega⟩
  rw [finSum_single _ k0]
  · have heq : (k0.val : Int) - ((m.natAbs + 1 : Nat) : Int) = m := by
      dsimp only [k0]
      omega
    rw [if_pos heq, heq, Int.mul_one]
  · intro i hi
    have hne : (i.val : Int) - ((m.natAbs + 1 : Nat) : Int) ≠ m := by
      intro heq
      apply hi
      apply Fin.ext
      dsimp only [k0]
      omega
    rw [if_neg hne, Int.mul_zero]

private theorem rkHom_eulerRel (m : Int) : rkHom (eulerRel m) = 0 := by
  unfold eulerRel
  rw [rkHom_add, rkHom_sub, rkHom_smul, rkHom_basisO, rkHom_basisO, rkHom_basisO]
  omega

private theorem degHom_eulerRel (m : Int) : degHom (eulerRel m) = 0 := by
  unfold eulerRel
  rw [degHom_add, degHom_sub, degHom_smul, degHom_basisO, degHom_basisO, degHom_basisO]
  omega

private theorem quillenRep_rk_deg (r d : Int) :
    rkHom (quillenRep r d) = r ∧ degHom (quillenRep r d) = d := by
  unfold quillenRep
  rw [rkHom_add, rkHom_smul, rkHom_smul, rkHom_basisO, rkHom_basisO,
      degHom_add, degHom_smul, degHom_smul, degHom_basisO, degHom_basisO]
  omega

private theorem inEuler_zero : InEulerIdeal freeZero :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun _ => rfl⟩

private theorem inEuler_congr {f g : FreeZ} (heq : freeEq f g) (hf : InEulerIdeal f) :
    InEulerIdeal g := by
  rcases hf with ⟨k, c, m, h⟩
  exact ⟨k, c, m, fun n => (heq n).symm.trans (h n)⟩

private theorem inEuler_add_single {f : FreeZ} (hf : InEulerIdeal f) (a m0 : Int) :
    InEulerIdeal (freeAdd f (freeSmul a (eulerRel m0))) := by
  rcases hf with ⟨k, c, m, h⟩
  refine ⟨k + 1,
    fun i => if hi : i.val < k then c ⟨i.val, hi⟩ else a,
    fun i => if hi : i.val < k then m ⟨i.val, hi⟩ else m0, ?_⟩
  intro n
  simp only [freeAdd, freeSmul, freeLinComb]
  rw [h n, freeLinComb_coeff, freeLinComb_coeff]
  have h1 :
      finSum (fun i : Fin k => c i * (eulerRel (m i)).coeff n) =
      finSum (fun i : Fin k =>
        (if hi : i.castSucc.val < k then c ⟨i.castSucc.val, hi⟩ else a) *
        (eulerRel (if hi : i.castSucc.val < k then m ⟨i.castSucc.val, hi⟩ else m0)).coeff n) := by
    apply finSum_congr
    intro i
    simp [Fin.val_castSucc, i.isLt]
  have hnot : ¬ ((Fin.last k).val < k) := by simp
  simp only [hnot, dite_false]
  rw [h1]

private theorem eulerRel_coeff (m n : Int) :
    (eulerRel m).coeff n =
      (if n = m - 1 then 1 else 0) - 2 * (if n = m then 1 else 0) + (if n = m + 1 then 1 else 0) := by
  simp only [eulerRel, freeAdd, freeSub, freeNeg, freeSmul, basisO]
  omega

private theorem inEuler_of_support_bound :
    ∀ (B : Nat) (f : FreeZ),
      rkHom f = 0 → degHom f = 0 →
      (∀ n : Int, (B : Int) < n ∨ n < -(B : Int) → f.coeff n = 0) →
      InEulerIdeal f
  | 0, f, hrk, _, hsup => by
      have h0 : f.coeff 0 = 0 := by
        have hB : rkHom f = symSum 1 f.coeff := by
          have h1 : rkHom f = symSum (max f.bound 1) f.coeff := rkHom_widen f _ (Nat.le_max_left _ _)
          have h2 : symSum (max f.bound 1) f.coeff = symSum 1 f.coeff :=
            symSum_widen 1 (max f.bound 1) (Nat.le_max_right _ _) f.coeff (fun n hn => hsup n (by omega))
          rw [h1, h2]
        rw [hB] at hrk
        have heval : symSum 1 f.coeff = f.coeff (-1) + f.coeff 0 + f.coeff 1 := by
          simp only [symSum, finSum, Fin.last, Fin.castSucc]
          change 0 + f.coeff (-1) + f.coeff 0 + f.coeff 1 = _
          omega
        rw [heval, hsup (-1) (Or.inr (by omega)), hsup 1 (Or.inl (by omega))] at hrk
        omega
      refine inEuler_congr ?_ inEuler_zero
      intro n
      by_cases hn : n = 0
      · subst hn
        exact h0.symm
      · exact (hsup n (by omega)).symm
  | 1, f, hrk, hdeg, hsup => by
      let c := f.coeff (-1)
      let g := freeSub f (freeSmul c (eulerRel 0))
      have hgk : rkHom g = 0 := by
        dsimp only [g]
        rw [rkHom_sub, rkHom_smul, hrk, rkHom_eulerRel]
        omega
      have hgd : degHom g = 0 := by
        dsimp only [g]
        rw [degHom_sub, degHom_smul, hdeg, degHom_eulerRel]
        omega
      have hgsup : ∀ n : Int, 2 ≤ n ∨ n ≤ -2 → g.coeff n = 0 := by
        intro n hn
        dsimp only [g, freeSub, freeAdd, freeNeg, freeSmul]
        rw [hsup n (by omega), eulerRel_coeff]
        have h1 : n ≠ 0 - 1 := by omega
        have h2 : n ≠ 0 := by omega
        have h3 : n ≠ 0 + 1 := by omega
        rw [if_neg h1, if_neg h2, if_neg h3]
        simp
      have hgm1 : g.coeff (-1) = 0 := by
        dsimp only [g, freeSub, freeAdd, freeNeg, freeSmul, c]
        rw [eulerRel_coeff]
        have h1 : (-1 : Int) = 0 - 1 := rfl
        have h2 : (-1 : Int) ≠ 0 := by omega
        have h3 : (-1 : Int) ≠ 0 + 1 := by omega
        rw [if_pos h1, if_neg h2, if_neg h3]
        omega
      have hg_rk_eval : rkHom g = g.coeff 0 + g.coeff 1 := by
        have h1 : rkHom g = symSum (max g.bound 2) g.coeff := rkHom_widen g _ (Nat.le_max_left _ _)
        have h2 : symSum (max g.bound 2) g.coeff = symSum 2 g.coeff :=
          symSum_widen 2 (max g.bound 2) (Nat.le_max_right _ _) g.coeff hgsup
        rw [h1, h2]
        simp only [symSum, finSum, Fin.last, Fin.castSucc]
        have hm2 : g.coeff (-2) = 0 := hgsup (-2) (Or.inr (by omega))
        have hp2 : g.coeff 2 = 0 := hgsup 2 (Or.inl (by omega))
        change 0 + g.coeff (-2) + g.coeff (-1) + g.coeff 0 + g.coeff 1 + g.coeff 2 = _
        rw [hm2, hgm1, hp2]
        omega
      have hg_deg_eval : degHom g = g.coeff 1 := by
        have h1 : degHom g = symSum (max g.bound 2) (fun n => n * g.coeff n) :=
          degHom_widen g _ (Nat.le_max_left _ _)
        have h2 : symSum (max g.bound 2) (fun n => n * g.coeff n) = symSum 2 (fun n => n * g.coeff n) :=
          symSum_widen 2 (max g.bound 2) (Nat.le_max_right _ _) (fun n => n * g.coeff n) (fun n hn => by
            rw [hgsup n hn, Int.mul_zero])
        rw [h1, h2]
        simp only [symSum, finSum, Fin.last, Fin.castSucc]
        have hm2 : g.coeff (-2) = 0 := hgsup (-2) (Or.inr (by omega))
        have hp2 : g.coeff 2 = 0 := hgsup 2 (Or.inl (by omega))
        change 0 + (-2) * g.coeff (-2) + (-1) * g.coeff (-1) + 0 * g.coeff 0 + 1 * g.coeff 1 + 2 * g.coeff 2 = _
        rw [hm2, hgm1, hp2]
        omega
      have hg1 : g.coeff 1 = 0 := by omega
      have hg0 : g.coeff 0 = 0 := by omega
      have hgf : freeEq (freeAdd freeZero (freeSmul c (eulerRel 0))) f := by
        intro n
        by_cases h1 : n = -1
        · subst h1
          have h := hgm1
          dsimp only [g, freeSub, freeAdd, freeNeg, freeSmul, c] at h
          simp only [freeAdd, freeZero, freeSmul, c]
          omega
        · by_cases h2 : n = 0
          · subst h2
            have h := hg0
            dsimp only [g, freeSub, freeAdd, freeNeg, freeSmul] at h
            simp only [freeAdd, freeZero, freeSmul]
            omega
          · by_cases h3 : n = 1
            · subst h3
              have h := hg1
              dsimp only [g, freeSub, freeAdd, freeNeg, freeSmul] at h
              simp only [freeAdd, freeZero, freeSmul]
              omega
            · have h := hgsup n (by omega)
              dsimp only [g, freeSub, freeAdd, freeNeg, freeSmul] at h
              simp only [freeAdd, freeZero, freeSmul]
              omega
      exact inEuler_congr hgf (inEuler_add_single inEuler_zero c 0)
  | B + 2, f, hrk, hdeg, hsup => by
      let cPos := f.coeff ((B + 2 : Nat) : Int)
      let cNeg := f.coeff (-((B + 2 : Nat) : Int))
      let g1 := freeSub f (freeSmul cPos (eulerRel ((B + 1 : Nat) : Int)))
      let g := freeSub g1 (freeSmul cNeg (eulerRel (-((B + 1 : Nat) : Int))))
      have hgk : rkHom g = 0 := by
        dsimp only [g, g1]
        rw [rkHom_sub, rkHom_sub, rkHom_smul, rkHom_smul, hrk, rkHom_eulerRel, rkHom_eulerRel]
        omega
      have hgd : degHom g = 0 := by
        dsimp only [g, g1]
        rw [degHom_sub, degHom_sub, degHom_smul, degHom_smul, hdeg, degHom_eulerRel, degHom_eulerRel]
        omega
      have hgsup : ∀ n : Int, ((B + 1 : Nat) : Int) < n ∨ n < -((B + 1 : Nat) : Int) → g.coeff n = 0 := by
        intro n hn
        dsimp only [g, g1, freeSub, freeAdd, freeNeg, freeSmul, cPos, cNeg]
        rw [eulerRel_coeff, eulerRel_coeff]
        by_cases hp : n = ((B + 2 : Nat) : Int)
        · subst hp
          have h1 : ((B + 2 : Nat) : Int) ≠ ((B + 1 : Nat) : Int) - 1 := by omega
          have h2 : ((B + 2 : Nat) : Int) ≠ ((B + 1 : Nat) : Int) := by omega
          have h3 : ((B + 2 : Nat) : Int) = ((B + 1 : Nat) : Int) + 1 := by omega
          have h4 : ((B + 2 : Nat) : Int) ≠ -((B + 1 : Nat) : Int) - 1 := by omega
          have h5 : ((B + 2 : Nat) : Int) ≠ -((B + 1 : Nat) : Int) := by omega
          have h6 : ((B + 2 : Nat) : Int) ≠ -((B + 1 : Nat) : Int) + 1 := by omega
          rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4, if_neg h5, if_neg h6]
          omega
        · by_cases hng : n = -((B + 2 : Nat) : Int)
          · subst hng
            have h1 : -((B + 2 : Nat) : Int) ≠ ((B + 1 : Nat) : Int) - 1 := by omega
            have h2 : -((B + 2 : Nat) : Int) ≠ ((B + 1 : Nat) : Int) := by omega
            have h3 : -((B + 2 : Nat) : Int) ≠ ((B + 1 : Nat) : Int) + 1 := by omega
            have h4 : -((B + 2 : Nat) : Int) = -((B + 1 : Nat) : Int) - 1 := by omega
            have h5 : -((B + 2 : Nat) : Int) ≠ -((B + 1 : Nat) : Int) := by omega
            have h6 : -((B + 2 : Nat) : Int) ≠ -((B + 1 : Nat) : Int) + 1 := by omega
            rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg h5, if_neg h6]
            omega
          · have hfn : f.coeff n = 0 := hsup n (by omega)
            have h1 : n ≠ ((B + 1 : Nat) : Int) - 1 := by omega
            have h2 : n ≠ ((B + 1 : Nat) : Int) := by omega
            have h3 : n ≠ ((B + 1 : Nat) : Int) + 1 := by omega
            have h4 : n ≠ -((B + 1 : Nat) : Int) - 1 := by omega
            have h5 : n ≠ -((B + 1 : Nat) : Int) := by omega
            have h6 : n ≠ -((B + 1 : Nat) : Int) + 1 := by omega
            rw [hfn, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
            omega
      have hg_in := inEuler_of_support_bound (B + 1) g hgk hgd hgsup
      have h1 := inEuler_add_single hg_in cNeg (-((B + 1 : Nat) : Int))
      have h2 := inEuler_add_single h1 cPos ((B + 1 : Nat) : Int)
      refine inEuler_congr ?_ h2
      intro n
      dsimp only [g, g1, freeSub, freeAdd, freeNeg, freeSmul]
      omega

private theorem inEuler_iff_rk_deg (f : FreeZ) :
    InEulerIdeal f ↔ (rkHom f = 0 ∧ degHom f = 0) := by
  constructor
  · rintro ⟨k, c, m, heq⟩
    constructor
    · rw [rkHom_congr heq, rkHom_linComb]
      apply finSum_eq_zero_of_all
      intro j
      rw [rkHom_eulerRel, Int.mul_zero]
    · rw [degHom_congr heq, degHom_linComb]
      apply finSum_eq_zero_of_all
      intro j
      rw [degHom_eulerRel, Int.mul_zero]
  · rintro ⟨hrk, hdeg⟩
    exact inEuler_of_support_bound f.bound f hrk hdeg (fun n hn => f.zero_out n (by omega))

private theorem quillen_rep_equiv (f : FreeZ) :
    InEulerIdeal (freeSub f (quillenRep (rkHom f) (degHom f))) := by
  rw [inEuler_iff_rk_deg]
  have hq := quillenRep_rk_deg (rkHom f) (degHom f)
  rw [rkHom_sub, degHom_sub, hq.1, hq.2]
  omega

private theorem rkHom_degHom_mul (f g : FreeZ) :
    rkHom (freeMul f g) = rkHom f * rkHom g ∧
    degHom (freeMul f g) = rkHom f * degHom g + degHom f * rkHom g := by
  constructor
  · rw [rkHom_eq_symSum (freeMul f g), rkHom_eq_symSum f, rkHom_eq_symSum g]
    unfold symSum freeMul
    dsimp only
    rw [finSum_swap]
    have hinner :
        finSum (fun k : Fin (2 * f.bound + 1) =>
          finSum (fun n : Fin (2 * (f.bound + g.bound) + 1) =>
            f.coeff ((k.val : Int) - (f.bound : Int)) *
            g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) -
                     ((k.val : Int) - (f.bound : Int))))) =
        finSum (fun k : Fin (2 * f.bound + 1) =>
          f.coeff ((k.val : Int) - (f.bound : Int)) *
          finSum (fun m : Fin (2 * g.bound + 1) => g.coeff ((m.val : Int) - (g.bound : Int)))) := by
      apply finSum_congr
      intro k
      rw [finSum_mul_left]
      by_cases hfk : f.coeff ((k.val : Int) - (f.bound : Int)) = 0
      · simp [hfk]
      · congr 1
        have hlt : -(f.bound : Int) < (k.val : Int) - (f.bound : Int) ∧
            (k.val : Int) - (f.bound : Int) < (f.bound : Int) := by
          by_cases h : -(f.bound : Int) < (k.val : Int) - (f.bound : Int) ∧
              (k.val : Int) - (f.bound : Int) < (f.bound : Int)
          · exact h
          · exact absurd (f.zero_out _ (by omega)) hfk
        exact symSum_shift f.bound g.bound ((k.val : Int) - (f.bound : Int)) hlt g.coeff g.zero_out
    rw [hinner, finSum_mul_right]
  · rw [degHom_eq_symSum (freeMul f g), rkHom_eq_symSum f, degHom_eq_symSum g,
        degHom_eq_symSum f, rkHom_eq_symSum g]
    unfold symSum freeMul
    dsimp only
    have hpull :
        finSum (fun n : Fin (2 * (f.bound + g.bound) + 1) =>
          ((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) *
          finSum (fun k : Fin (2 * f.bound + 1) =>
            f.coeff ((k.val : Int) - (f.bound : Int)) *
            g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) -
                     ((k.val : Int) - (f.bound : Int))))) =
        finSum (fun n : Fin (2 * (f.bound + g.bound) + 1) =>
          finSum (fun k : Fin (2 * f.bound + 1) =>
            ((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) *
            (f.coeff ((k.val : Int) - (f.bound : Int)) *
             g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) -
                      ((k.val : Int) - (f.bound : Int)))))) := by
      apply finSum_congr
      intro n
      rw [← finSum_mul_left]
    rw [hpull, finSum_swap]
    have hinner :
        finSum (fun k : Fin (2 * f.bound + 1) =>
          finSum (fun n : Fin (2 * (f.bound + g.bound) + 1) =>
            ((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) *
            (f.coeff ((k.val : Int) - (f.bound : Int)) *
             g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) -
                      ((k.val : Int) - (f.bound : Int)))))) =
        finSum (fun k : Fin (2 * f.bound + 1) =>
          f.coeff ((k.val : Int) - (f.bound : Int)) *
            finSum (fun m : Fin (2 * g.bound + 1) =>
              ((m.val : Int) - (g.bound : Int)) * g.coeff ((m.val : Int) - (g.bound : Int))) +
          (((k.val : Int) - (f.bound : Int)) * f.coeff ((k.val : Int) - (f.bound : Int))) *
            finSum (fun m : Fin (2 * g.bound + 1) => g.coeff ((m.val : Int) - (g.bound : Int)))) := by
      apply finSum_congr
      intro k
      let idx : Int := (k.val : Int) - (f.bound : Int)
      by_cases hfk : f.coeff idx = 0
      · have hz :
            finSum (fun n : Fin (2 * (f.bound + g.bound) + 1) =>
              ((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) *
              (f.coeff idx * g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx))) = 0 := by
          apply finSum_eq_zero_of_all
          intro n
          simp [hfk]
        simpa [idx, hfk] using hz
      · have hlt : -(f.bound : Int) < idx ∧ idx < (f.bound : Int) := by
          by_cases h : -(f.bound : Int) < idx ∧ idx < (f.bound : Int)
          · exact h
          · exact absurd (f.zero_out idx (by omega)) hfk
        have hdecomp :
            finSum (fun n : Fin (2 * (f.bound + g.bound) + 1) =>
              ((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) *
              (f.coeff idx * g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx))) =
            finSum (fun n : Fin (2 * (f.bound + g.bound) + 1) =>
              f.coeff idx * ((((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx) *
                g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx)) +
              (idx * f.coeff idx) *
                g.coeff (((n.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx)) := by
          apply finSum_congr
          intro n
          let u : Int := (n.val : Int) - ((f.bound + g.bound : Nat) : Int)
          have hstep : u * (f.coeff idx * g.coeff (u - idx)) =
              (u - idx) * (f.coeff idx * g.coeff (u - idx)) + idx * (f.coeff idx * g.coeff (u - idx)) := by
            rw [← Int.add_mul, Int.sub_add_cancel]
          have h1 : (u - idx) * (f.coeff idx * g.coeff (u - idx)) =
              f.coeff idx * ((u - idx) * g.coeff (u - idx)) := by
            rw [Int.mul_left_comm]
          have h2 : idx * (f.coeff idx * g.coeff (u - idx)) =
              (idx * f.coeff idx) * g.coeff (u - idx) := by
            rw [Int.mul_assoc]
          exact hstep.trans (by rw [h1, h2])
        rw [hdecomp, finSum_add, finSum_mul_left, finSum_mul_left]
        have hs1 := symSum_shift f.bound g.bound idx hlt (fun u => u * g.coeff u)
          (fun u hu => by rw [g.zero_out u hu, Int.mul_zero])
        have hs2 := symSum_shift f.bound g.bound idx hlt g.coeff g.zero_out
        dsimp only [symSum] at hs1 hs2
        rw [hs1, hs2]
    rw [hinner, finSum_add, finSum_mul_right, finSum_mul_right]

private theorem epsilon_sq_in_euler :
    InEulerIdeal (freeMul (freeSub (basisO 1) (basisO 0)) (freeSub (basisO 1) (basisO 0))) := by
  rw [inEuler_iff_rk_deg]
  have hmul := rkHom_degHom_mul (freeSub (basisO 1) (basisO 0)) (freeSub (basisO 1) (basisO 0))
  have hrk : rkHom (freeSub (basisO 1) (basisO 0)) = 0 := by
    rw [rkHom_sub, rkHom_basisO, rkHom_basisO]
    omega
  rw [hmul.1, hmul.2, hrk]
  simp

private theorem resolution_k0_compat (r : Nat) (a : Fin r → Int) (m : Int)
    (ha : ∀ i : Fin r, m ≤ a i) :
    let D : Nat := finSumNat (fun i : Fin r => (a i - m).toNat)
    InEulerIdeal (freeSub (splitClass a)
      (freeSub (freeSmul ((D + r : Nat) : Int) (basisO m))
               (freeSmul (D : Int) (basisO (m - 1))))) := by
  intro D
  rw [inEuler_iff_rk_deg]
  have hsplit_rk : rkHom (splitClass a) = (r : Int) := by
    unfold splitClass
    rw [rkHom_linComb]
    have hconst : ∀ k : Nat, finSum (fun _ : Fin k => (1 : Int) * 1) = (k : Int) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [finSum]
          rw [ih]
          omega
    rw [finSum_congr (fun i => by rw [rkHom_basisO])]
    exact hconst r
  have hsplit_deg : degHom (splitClass a) = finSum a := by
    unfold splitClass
    rw [degHom_linComb]
    apply finSum_congr
    intro i
    rw [degHom_basisO, Int.one_mul]
  have hD_sum : ∀ (k : Nat) (b : Fin k → Int),
      (∀ i, m ≤ b i) →
      ((finSumNat (fun i : Fin k => (b i - m).toNat) : Nat) : Int) + (k : Int) * m = finSum b := by
    intro k
    induction k with
    | zero =>
        intro _ _
        simp [finSumNat, finSum]
    | succ k ih =>
        intro b hb
        simp only [finSumNat, finSum]
        have hrec := ih (fun i => b i.castSucc) (fun i => hb i.castSucc)
        have hlast : (((b (Fin.last k) - m).toNat : Nat) : Int) = b (Fin.last k) - m := by
          have := hb (Fin.last k)
          omega
        rw [Int.natCast_add, hlast]
        have hk1 : ((k + 1 : Nat) : Int) * m = (k : Int) * m + m := by
          rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
        rw [hk1]
        omega
  have hDa := hD_sum r a ha
  rw [rkHom_sub, rkHom_sub, rkHom_smul, rkHom_smul, rkHom_basisO, rkHom_basisO, hsplit_rk,
      degHom_sub, degHom_sub, degHom_smul, degHom_smul, degHom_basisO, degHom_basisO, hsplit_deg]
  have h1 : ((D + r : Nat) : Int) * m - (D : Int) * (m - 1) = (D : Int) + (r : Int) * m := by
    rw [Int.natCast_add, Int.add_mul, Int.mul_sub, Int.mul_one]
    omega
  constructor
  · omega
  · omega

end OMA.S_mo_380487

theorem OMA.solution : type_of% @OMA.S_mo_380487.main :=
  ⟨⟨OMA.S_mo_380487.split_K0_basis_linIndep, OMA.S_mo_380487.split_K0_no_inj_to_Z2⟩,
   ⟨OMA.S_mo_380487.hom_vanish_of_gt, OMA.S_mo_380487.euler_non_splitting⟩,
   ⟨OMA.S_mo_380487.inEuler_iff_rk_deg, OMA.S_mo_380487.quillenRep_rk_deg,
    OMA.S_mo_380487.quillen_rep_equiv, OMA.S_mo_380487.rkHom_degHom_mul,
    OMA.S_mo_380487.epsilon_sq_in_euler⟩,
   fun r a m ha => by
     rcases OMA.S_mo_380487.pure_degree_resolution_exists r a m ha with ⟨f, g, hses⟩
     exact ⟨f, g, hses, OMA.S_mo_380487.resolution_k0_compat r a m ha⟩⟩
