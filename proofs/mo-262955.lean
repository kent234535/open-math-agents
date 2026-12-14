import OMAStatements.S_mo_262955

namespace OMA.P_mo_262955

open OMA.S_mo_262955

section IntModLemmas

variable (M : IntMod)

theorem add_zero (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem neg_add_cancel (x : M.carrier) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg_cancel]

theorem add_left_cancel {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, neg_add_cancel M, M.zero_add, M.zero_add] at h1
  exact h1

theorem eq_neg_of_add_eq_zero {a b : M.carrier} (h : M.add a b = M.zero) : a = M.neg b := by
  have h1 : M.add (M.add a b) (M.neg b) = M.add M.zero (M.neg b) := congrArg (fun x => M.add x (M.neg b)) h
  rw [M.add_assoc, M.add_neg_cancel, add_zero M, M.zero_add] at h1
  exact h1

theorem neg_zero : M.neg M.zero = M.zero := by
  symm
  exact eq_neg_of_add_eq_zero M (M.zero_add M.zero)

theorem neg_neg (x : M.carrier) : M.neg (M.neg x) = x := by
  symm
  exact eq_neg_of_add_eq_zero M (M.add_neg_cancel x)

theorem neg_add (x y : M.carrier) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply eq_neg_of_add_eq_zero M
  calc
    M.add (M.add (M.neg x) (M.neg y)) (M.add x y)
      = M.add (M.neg x) (M.add (M.neg y) (M.add y x)) := by
          rw [M.add_assoc, M.add_comm x y]
    _ = M.add (M.neg x) (M.add (M.add (M.neg y) y) x) := by
          rw [← M.add_assoc (M.neg y) y x]
    _ = M.add (M.neg x) x := by
          rw [neg_add_cancel M, M.zero_add]
    _ = M.zero := neg_add_cancel M x

theorem zero_smul (x : M.carrier) : M.smul 0 x = M.zero := by
  have h : M.add (M.smul 0 x) (M.smul 0 x) = M.add (M.smul 0 x) M.zero := by
    rw [← M.add_smul, add_zero M]
    simp
  exact add_left_cancel M h

theorem smul_zero (a : Int) : M.smul a M.zero = M.zero := by
  have h : M.add (M.smul a M.zero) (M.smul a M.zero) = M.add (M.smul a M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, add_zero M]
  exact add_left_cancel M h

theorem neg_smul (a : Int) (x : M.carrier) : M.smul (-a) x = M.neg (M.smul a x) := by
  apply eq_neg_of_add_eq_zero M
  rw [← M.add_smul]
  have h0 : (-a) + a = 0 := by omega
  rw [h0, zero_smul M]

theorem smul_neg (a : Int) (x : M.carrier) : M.smul a (M.neg x) = M.neg (M.smul a x) := by
  apply eq_neg_of_add_eq_zero M
  rw [← M.smul_add, neg_add_cancel M, smul_zero M]

theorem two_smul (x : M.carrier) : M.smul 2 x = M.add x x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, M.add_smul, M.one_smul]

end IntModLemmas

section HTypeLemmas

variable (L : HTypeLieAlg)

theorem ipV_add_right (x y₁ y₂ : L.V.carrier) :
    L.ipV x (L.V.add y₁ y₂) = L.ipV x y₁ + L.ipV x y₂ := by
  rw [L.ipV_symm, L.ipV_add_left, L.ipV_symm y₁ x, L.ipV_symm y₂ x]

theorem ipV_smul_right (a : Int) (x y : L.V.carrier) :
    L.ipV x (L.V.smul a y) = a * L.ipV x y := by
  rw [L.ipV_symm, L.ipV_smul_left, L.ipV_symm]

theorem ipZ_add_right (z w₁ w₂ : L.Z.carrier) :
    L.ipZ z (L.Z.add w₁ w₂) = L.ipZ z w₁ + L.ipZ z w₂ := by
  rw [L.ipZ_symm, L.ipZ_add_left, L.ipZ_symm w₁ z, L.ipZ_symm w₂ z]

theorem ipZ_smul_right (a : Int) (z w : L.Z.carrier) :
    L.ipZ z (L.Z.smul a w) = a * L.ipZ z w := by
  rw [L.ipZ_symm, L.ipZ_smul_left, L.ipZ_symm]

theorem ipZ_zero_left (z : L.Z.carrier) : L.ipZ L.Z.zero z = 0 := by
  have h := L.ipZ_smul_left 0 L.Z.zero z
  rw [smul_zero L.Z] at h
  omega

theorem ipZ_neg_right (z w : L.Z.carrier) : L.ipZ z (L.Z.neg w) = -(L.ipZ z w) := by
  have h : L.Z.neg w = L.Z.smul (-1) w := by
    rw [neg_smul L.Z, L.Z.one_smul]
  rw [h, ipZ_smul_right L]
  omega

theorem bracket_zero_left (y : L.V.carrier) : L.bracket L.V.zero y = L.Z.zero := by
  have h : L.Z.add (L.bracket L.V.zero y) (L.bracket L.V.zero y) =
      L.Z.add (L.bracket L.V.zero y) L.Z.zero := by
    rw [← L.bracket_add_left, L.V.zero_add, add_zero L.Z]
  exact add_left_cancel L.Z h

theorem bracket_zero_right (x : L.V.carrier) : L.bracket x L.V.zero = L.Z.zero := by
  have h : L.Z.add (L.bracket x L.V.zero) (L.bracket x L.V.zero) =
      L.Z.add (L.bracket x L.V.zero) L.Z.zero := by
    rw [← L.bracket_add_right, L.V.zero_add, add_zero L.Z]
  exact add_left_cancel L.Z h

theorem bracket_skew (x y : L.V.carrier) : L.bracket x y = L.Z.neg (L.bracket y x) := by
  apply eq_neg_of_add_eq_zero L.Z
  have h := L.bracket_self (L.V.add x y)
  rw [L.bracket_add_left, L.bracket_add_right, L.bracket_add_right,
    L.bracket_self, L.bracket_self, L.Z.zero_add, add_zero L.Z] at h
  exact h

theorem bracket_neg_left (x y : L.V.carrier) :
    L.bracket (L.V.neg x) y = L.Z.neg (L.bracket x y) := by
  apply eq_neg_of_add_eq_zero L.Z
  rw [← L.bracket_add_left, neg_add_cancel L.V, bracket_zero_left L]

theorem bracket_neg_right (x y : L.V.carrier) :
    L.bracket x (L.V.neg y) = L.Z.neg (L.bracket x y) := by
  apply eq_neg_of_add_eq_zero L.Z
  rw [← L.bracket_add_right, neg_add_cancel L.V, bracket_zero_right L]

theorem bracket_smul_right (a : Int) (x y : L.V.carrier) :
    L.bracket x (L.V.smul a y) = L.Z.smul a (L.bracket x y) := by
  rw [bracket_skew L x (L.V.smul a y), L.bracket_smul_left,
    bracket_skew L y x, smul_neg L.Z, neg_neg L.Z]

-- Part 1 theorems
theorem J_skew (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) y = -(L.ipV x (L.J z y)) := by
  rw [L.J_adj, bracket_skew L x y, ipZ_neg_right L, ← L.J_adj, L.ipV_symm]

theorem ipV_J_self (z : L.Z.carrier) (x : L.V.carrier) :
    L.ipV (L.J z x) x = 0 := by
  have h := J_skew L z x x
  rw [L.ipV_symm x (L.J z x)] at h
  omega

theorem J_anticomm (z w : L.Z.carrier) (x : L.V.carrier) :
    L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) =
      L.V.smul (-(2 * L.ipZ z w)) x := by
  have h1 : L.J (L.Z.add z w) (L.J (L.Z.add z w) x) =
      L.V.add (L.V.add (L.V.smul (-(L.ipZ z z)) x) (L.V.smul (-(L.ipZ w w)) x))
        (L.V.add (L.J z (L.J w x)) (L.J w (L.J z x))) := by
    rw [L.J_add_left, L.J_add_left, L.J_add_right, L.J_add_right, L.J_sq, L.J_sq]
    have hcomm := L.V.add_comm (L.J w (L.J z x)) (L.V.smul (-(L.ipZ w w)) x)
    calc
      L.V.add (L.V.add (L.V.smul (-(L.ipZ z z)) x) (L.J z (L.J w x)))
          (L.V.add (L.J w (L.J z x)) (L.V.smul (-(L.ipZ w w)) x))
        = L.V.add (L.V.add (L.V.smul (-(L.ipZ z z)) x) (L.J z (L.J w x)))
            (L.V.add (L.V.smul (-(L.ipZ w w)) x) (L.J w (L.J z x))) := by rw [hcomm]
      _ = L.V.add (L.V.smul (-(L.ipZ z z)) x)
            (L.V.add (L.J z (L.J w x))
              (L.V.add (L.V.smul (-(L.ipZ w w)) x) (L.J w (L.J z x)))) := by
            rw [L.V.add_assoc]
      _ = L.V.add (L.V.smul (-(L.ipZ z z)) x)
            (L.V.add (L.V.smul (-(L.ipZ w w)) x)
              (L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)))) := by
            rw [← L.V.add_assoc (L.J z (L.J w x)),
              L.V.add_comm (L.J z (L.J w x)) (L.V.smul (-(L.ipZ w w)) x),
              L.V.add_assoc]
      _ = L.V.add (L.V.add (L.V.smul (-(L.ipZ z z)) x) (L.V.smul (-(L.ipZ w w)) x))
            (L.V.add (L.J z (L.J w x)) (L.J w (L.J z x))) := by
            rw [← L.V.add_assoc]
  have h2 : L.J (L.Z.add z w) (L.J (L.Z.add z w) x) =
      L.V.add (L.V.add (L.V.smul (-(L.ipZ z z)) x) (L.V.smul (-(L.ipZ w w)) x))
        (L.V.smul (-(2 * L.ipZ z w)) x) := by
    rw [L.J_sq, L.ipZ_add_left, ipZ_add_right L, ipZ_add_right L, L.ipZ_symm w z]
    have hInt : -((L.ipZ z z + L.ipZ z w) + (L.ipZ z w + L.ipZ w w)) =
        (-(L.ipZ z z) + -(L.ipZ w w)) + -(2 * L.ipZ z w) := by omega
    rw [hInt, L.V.add_smul, L.V.add_smul]
  exact add_left_cancel L.V (h1.symm.trans h2)

theorem ipV_J_J (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y := by
  rw [J_skew L, L.J_sq, ipV_smul_right L]
  have h : -(-(L.ipZ z z) * L.ipV x y) = L.ipZ z z * L.ipV x y := by
    rw [Int.neg_mul, Int.neg_neg]
  exact h

theorem ipZ_bracket_J (z : L.Z.carrier) (x : L.V.carrier) :
    L.ipZ (L.bracket x (L.J z x)) z = L.ipZ z z * L.ipV x x := by
  rw [L.ipZ_symm, ← L.J_adj, ipV_J_J L]

-- Part 2 theorems
theorem hMul_assoc (p q r : HTypeElem L) :
    hMul L (hMul L p q) r = hMul L p (hMul L q r) := by
  cases p with | mk v₁ z₁ =>
  cases q with | mk v₂ z₂ =>
  cases r with | mk v₃ z₃ =>
  simp only [hMul, Prod.mk.injEq]
  refine ⟨L.V.add_assoc v₁ v₂ v₃, ?_⟩
  rw [L.bracket_add_left, L.bracket_add_right]
  calc
    L.Z.add (L.Z.add (L.Z.add (L.Z.add z₁ z₂) (L.bracket v₁ v₂)) z₃)
        (L.Z.add (L.bracket v₁ v₃) (L.bracket v₂ v₃))
      = L.Z.add (L.Z.add (L.Z.add z₁ z₂) z₃)
          (L.Z.add (L.bracket v₁ v₂) (L.Z.add (L.bracket v₁ v₃) (L.bracket v₂ v₃))) := by
        rw [L.Z.add_assoc (L.Z.add z₁ z₂) (L.bracket v₁ v₂) z₃,
          L.Z.add_comm (L.bracket v₁ v₂) z₃,
          ← L.Z.add_assoc (L.Z.add z₁ z₂) z₃ (L.bracket v₁ v₂),
          L.Z.add_assoc (L.Z.add (L.Z.add z₁ z₂) z₃)]
    _ = L.Z.add (L.Z.add z₁ (L.Z.add z₂ z₃))
          (L.Z.add (L.bracket v₂ v₃) (L.Z.add (L.bracket v₁ v₂) (L.bracket v₁ v₃))) := by
        rw [L.Z.add_assoc z₁ z₂ z₃,
          L.Z.add_comm (L.bracket v₁ v₃) (L.bracket v₂ v₃),
          ← L.Z.add_assoc (L.bracket v₁ v₂) (L.bracket v₂ v₃) (L.bracket v₁ v₃),
          L.Z.add_comm (L.bracket v₁ v₂) (L.bracket v₂ v₃),
          L.Z.add_assoc (L.bracket v₂ v₃)]
    _ = L.Z.add (L.Z.add z₁ (L.Z.add (L.Z.add z₂ z₃) (L.bracket v₂ v₃)))
          (L.Z.add (L.bracket v₁ v₂) (L.bracket v₁ v₃)) := by
        rw [← L.Z.add_assoc (L.Z.add z₁ (L.Z.add z₂ z₃)) (L.bracket v₂ v₃),
          L.Z.add_assoc z₁ (L.Z.add z₂ z₃) (L.bracket v₂ v₃)]

theorem hMul_id_inv (p : HTypeElem L) :
    hMul L (hOne L) p = p ∧ hMul L p (hOne L) = p ∧
    hMul L p (hInv L p) = hOne L ∧ hMul L (hInv L p) p = hOne L := by
  cases p with | mk v z =>
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hMul, hOne, L.V.zero_add, L.Z.zero_add, bracket_zero_left L, add_zero L.Z]
  · simp [hMul, hOne, add_zero L.V, add_zero L.Z, bracket_zero_right L]
  · simp [hMul, hOne, hInv, L.V.add_neg_cancel, L.Z.add_neg_cancel,
      bracket_neg_right L, L.bracket_self, neg_zero L.Z, add_zero L.Z]
  · simp [hMul, hOne, hInv, neg_add_cancel L.V, neg_add_cancel L.Z,
      bracket_neg_left L, L.bracket_self, neg_zero L.Z, add_zero L.Z]

theorem hComm_formula (p q : HTypeElem L) :
    hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1)) := by
  cases p with | mk v₁ z₁ =>
  cases q with | mk v₂ z₂ =>
  simp only [hComm, hMul, hInv, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · calc
      L.V.add (L.V.add (L.V.add v₁ v₂) (L.V.neg v₁)) (L.V.neg v₂)
        = L.V.add (L.V.add v₂ (L.V.add v₁ (L.V.neg v₁))) (L.V.neg v₂) := by
          rw [L.V.add_comm v₁ v₂, L.V.add_assoc v₂ v₁ (L.V.neg v₁)]
      _ = L.V.zero := by
          rw [L.V.add_neg_cancel, add_zero L.V, L.V.add_neg_cancel]
  · have hv : L.V.add (L.V.add v₁ v₂) (L.V.neg v₁) = v₂ := by
      rw [L.V.add_comm v₁ v₂, L.V.add_assoc, L.V.add_neg_cancel, add_zero L.V]
    rw [hv, bracket_neg_right L v₂ v₂, L.bracket_self, neg_zero L.Z, add_zero L.Z]
    have hb : L.bracket (L.V.add v₁ v₂) (L.V.neg v₁) = L.bracket v₁ v₂ := by
      rw [L.bracket_add_left, bracket_neg_right L, L.bracket_self, neg_zero L.Z,
        L.Z.zero_add, bracket_neg_right L, bracket_skew L v₂ v₁, neg_neg L.Z]
    rw [hb, two_smul L.Z]
    calc
      L.Z.add (L.Z.add (L.Z.add (L.Z.add (L.Z.add z₁ z₂) (L.bracket v₁ v₂)) (L.Z.neg z₁))
          (L.bracket v₁ v₂)) (L.Z.neg z₂)
        = L.Z.add (L.Z.add (L.Z.add (L.Z.add z₂ (L.Z.add z₁ (L.Z.neg z₁))) (L.bracket v₁ v₂))
            (L.bracket v₁ v₂)) (L.Z.neg z₂) := by
          have hz : L.Z.add (L.Z.add (L.Z.add z₁ z₂) (L.bracket v₁ v₂)) (L.Z.neg z₁) =
              L.Z.add (L.Z.add z₂ (L.Z.add z₁ (L.Z.neg z₁))) (L.bracket v₁ v₂) := by
            rw [L.Z.add_assoc (L.Z.add z₁ z₂), L.Z.add_comm (L.bracket v₁ v₂) (L.Z.neg z₁),
              ← L.Z.add_assoc (L.Z.add z₁ z₂), L.Z.add_comm z₁ z₂, L.Z.add_assoc z₂ z₁]
          rw [hz]
      _ = L.Z.add (L.Z.add (L.Z.add z₂ (L.bracket v₁ v₂)) (L.bracket v₁ v₂)) (L.Z.neg z₂) := by
          rw [L.Z.add_neg_cancel, add_zero L.Z]
      _ = L.Z.add (L.Z.add z₂ (L.Z.neg z₂)) (L.Z.add (L.bracket v₁ v₂) (L.bracket v₁ v₂)) := by
          rw [L.Z.add_assoc z₂, L.Z.add_assoc z₂,
            L.Z.add_comm (L.Z.add (L.bracket v₁ v₂) (L.bracket v₁ v₂)) (L.Z.neg z₂),
            ← L.Z.add_assoc z₂ (L.Z.neg z₂)]
      _ = L.Z.add (L.bracket v₁ v₂) (L.bracket v₁ v₂) := by
          rw [L.Z.add_neg_cancel, L.Z.zero_add]

theorem hComm_two_step (p q r : HTypeElem L) :
    hComm L (hComm L p q) r = hOne L := by
  rw [hComm_formula L p q, hComm_formula L]
  exact Prod.ext rfl (by simp only [hOne]; rw [bracket_zero_left L, smul_zero L.Z])

theorem center_iff (hpd : IsPosDef L) (hz0 : ∃ z₀ : L.Z.carrier, z₀ ≠ L.Z.zero)
    (p : HTypeElem L) :
    (∀ q : HTypeElem L, hMul L p q = hMul L q p) ↔ p.1 = L.V.zero := by
  cases p with | mk v z =>
  constructor
  · intro hcomm
    have hbr : ∀ w : L.V.carrier, L.bracket v w = L.Z.zero := by
      intro w
      have hq := hcomm (w, L.Z.zero)
      simp only [hMul, Prod.mk.injEq] at hq
      have h2 := hq.2
      rw [add_zero L.Z, L.Z.zero_add] at h2
      have h3 := add_left_cancel L.Z h2
      rw [bracket_skew L w v] at h3
      have hsum : L.Z.add (L.bracket v w) (L.bracket v w) = L.Z.zero := by
        have h4 := congrArg (fun u => L.Z.add u (L.bracket v w)) h3
        rw [neg_add_cancel L.Z] at h4
        exact h4
      have htwo : L.Z.smul 2 (L.bracket v w) = L.Z.zero := by
        rw [two_smul L.Z]; exact hsum
      have hip : L.ipZ (L.Z.smul 2 (L.bracket v w)) (L.Z.smul 2 (L.bracket v w)) = 0 := by
        rw [htwo, ipZ_zero_left L]
      rw [L.ipZ_smul_left, ipZ_smul_right L] at hip
      have hip0 : L.ipZ (L.bracket v w) (L.bracket v w) = 0 := by omega
      exact hpd.2 _ hip0
    rcases hz0 with ⟨z₀, hz₀_ne⟩
    have hJ := ipZ_bracket_J L z₀ v
    rw [hbr (L.J z₀ v), ipZ_zero_left L] at hJ
    have hz0_sq : L.ipZ z₀ z₀ ≠ 0 := fun h0 => hz₀_ne (hpd.2 z₀ h0)
    have hv_sq : L.ipV v v = 0 := by
      rcases Int.mul_eq_zero.mp hJ.symm with h1 | h2
      · exact False.elim (hz0_sq h1)
      · exact h2
    exact hpd.1 v hv_sq
  · intro hv q
    change v = L.V.zero at hv
    subst hv
    cases q with | mk w u =>
    simp only [hMul, Prod.mk.injEq]
    refine ⟨by rw [L.V.zero_add, add_zero L.V], ?_⟩
    rw [bracket_zero_left L, bracket_zero_right L, add_zero L.Z, add_zero L.Z, L.Z.add_comm]

-- Part 3 theorems
theorem hDilate_mul (t : Int) (p q : HTypeElem L) :
    hDilate L t (hMul L p q) = hMul L (hDilate L t p) (hDilate L t q) := by
  cases p with | mk v₁ z₁ =>
  cases q with | mk v₂ z₂ =>
  simp only [hDilate, hMul, Prod.mk.injEq]
  refine ⟨L.V.smul_add t v₁ v₂, ?_⟩
  rw [L.Z.smul_add, L.Z.smul_add, L.bracket_smul_left, bracket_smul_right L, ← L.Z.mul_smul]

theorem koranyi4_dilate (t : Int) (p : HTypeElem L) :
    koranyi4 L (hDilate L t p) = (t * t) * (t * t) * koranyi4 L p := by
  cases p with | mk v z =>
  simp only [koranyi4, hDilate]
  rw [L.ipV_smul_left, ipV_smul_right L, L.ipZ_smul_left, ipZ_smul_right L]
  generalize L.ipV v v = a
  generalize L.ipZ z z = b
  have h1 : t * (t * a) = (t * t) * a := (Int.mul_assoc t t a).symm
  have h2 : (t * t) * ((t * t) * b) = ((t * t) * (t * t)) * b :=
    (Int.mul_assoc (t * t) (t * t) b).symm
  rw [h1, h2]
  have h3 : ((t * t) * a) * ((t * t) * a) = ((t * t) * (t * t)) * (a * a) := by
    rw [Int.mul_assoc (t * t) a, ← Int.mul_assoc a (t * t) a,
      Int.mul_comm a (t * t), Int.mul_assoc (t * t) a a, ← Int.mul_assoc (t * t) (t * t)]
  have h4 : 16 * (((t * t) * (t * t)) * b) = ((t * t) * (t * t)) * (16 * b) := by
    rw [← Int.mul_assoc 16, Int.mul_comm 16 ((t * t) * (t * t)), Int.mul_assoc]
  rw [h3, h4, ← Int.mul_add]

theorem kaplanGrad_norm (p : HTypeElem L) :
    L.ipV (kaplanGrad L p) (kaplanGrad L p) = L.ipV p.1 p.1 * koranyi4 L p := by
  cases p with | mk v z =>
  simp only [kaplanGrad, koranyi4]
  rw [L.ipV_add_left, ipV_add_right L, ipV_add_right L]
  rw [L.ipV_smul_left, ipV_smul_right L, L.ipV_smul_left, ipV_smul_right L,
    L.ipV_smul_left, ipV_smul_right L, L.ipV_smul_left, ipV_smul_right L]
  have hcross1 : L.ipV (L.J z v) v = 0 := ipV_J_self L z v
  have hcross2 : L.ipV v (L.J z v) = 0 := by rw [L.ipV_symm, hcross1]
  rw [hcross1, hcross2, ipV_J_J L]
  generalize L.ipV v v = a
  generalize L.ipZ z z = b
  have hzero : a * (4 * 0) = 0 := by simp
  have hzero2 : 4 * (a * 0) = 0 := by simp
  rw [hzero, hzero2, Int.add_zero, Int.zero_add]
  have h2 : 4 * (4 * (b * a)) = a * (16 * b) := by
    rw [← Int.mul_assoc 4 4, Int.mul_comm (4 * 4) (b * a),
      Int.mul_comm b a, Int.mul_assoc a b, Int.mul_comm b (4 * 4)]
    rfl
  rw [h2, ← Int.mul_add]

end HTypeLemmas

section ConcreteModels

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact h1

-- 1. Classical Heisenberg H-type Lie algebra on (ℤ², ℤ)
abbrev int1Mod : IntMod where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

abbrev int2Mod : IntMod where
  carrier := Int × Int
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  smul a x := (a * x.1, a * x.2)
  add_comm x y := by cases x; cases y; simp [Int.add_comm]
  add_assoc x y z := by cases x; cases y; cases z; simp [Int.add_assoc]
  zero_add x := by cases x; simp
  add_neg_cancel x := by cases x; simp [Int.add_right_neg]
  smul_add a x y := by cases x; cases y; simp [Int.mul_add]
  add_smul a b x := by cases x; simp [Int.add_mul]
  mul_smul a b x := by cases x; simp [Int.mul_assoc]
  one_smul x := by cases x; simp

def heisenbergHType : HTypeLieAlg where
  V := int2Mod
  Z := int1Mod
  ipV x y := x.1 * y.1 + x.2 * y.2
  ipZ z w := z * w
  ipV_symm x y := by simp [Int.mul_comm]
  ipV_add_left x₁ x₂ y := by
    dsimp
    rw [Int.add_mul, Int.add_mul]
    omega
  ipV_smul_left a x y := by
    dsimp
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  ipZ_symm := Int.mul_comm
  ipZ_add_left z₁ z₂ w := Int.add_mul z₁ z₂ w
  ipZ_smul_left a z w := Int.mul_assoc a z w
  bracket x y := x.1 * y.2 - x.2 * y.1
  bracket_self x := by
    simp only [int1Mod]
    rw [Int.mul_comm x.2 x.1]
    omega
  bracket_add_left x₁ x₂ y := by
    simp only [int1Mod]
    rw [Int.add_mul, Int.add_mul]
    omega
  bracket_add_right x y₁ y₂ := by
    simp only [int1Mod]
    rw [Int.mul_add, Int.mul_add]
    omega
  bracket_smul_left a x y := by
    simp only [int1Mod]
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  J z x := (-(z * x.2), z * x.1)
  J_add_left z w x := by
    simp only [int2Mod, Prod.mk.injEq]
    constructor
    · rw [Int.add_mul]; omega
    · rw [Int.add_mul]
  J_add_right z x y := by
    simp only [int2Mod, Prod.mk.injEq]
    constructor
    · rw [Int.mul_add]; omega
    · rw [Int.mul_add]
  J_smul_right z a x := by
    simp only [int2Mod, Prod.mk.injEq]
    constructor
    · rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm z a, Int.mul_assoc]
    · rw [← Int.mul_assoc, Int.mul_comm z a, Int.mul_assoc]
  J_adj z x y := by
    rw [Int.neg_mul, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    have h1 : z * (x.2 * y.1) = z * x.2 * y.1 := (Int.mul_assoc z x.2 y.1).symm
    have h2 : z * (x.1 * y.2) = z * x.1 * y.2 := (Int.mul_assoc z x.1 y.2).symm
    omega
  J_sq z x := by
    simp only [int2Mod, Prod.mk.injEq]
    constructor
    · rw [Int.neg_mul, Int.mul_assoc]
    · rw [Int.mul_neg, Int.neg_mul, Int.mul_assoc]

theorem heisenberg_posDef : IsPosDef heisenbergHType := by
  constructor
  · intro x hx
    cases x with | mk x₁ x₂ =>
    simp only [heisenbergHType, int2Mod, Prod.mk.injEq] at hx ⊢
    have h1 := int_sq_nonneg x₁
    have h2 := int_sq_nonneg x₂
    exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩
  · intro z hz
    exact int_sq_eq_zero hz

-- 2. Quaternionic H-type Lie algebra on (ℤ⁴, ℤ³)
abbrev Vec3 := Int × Int × Int
abbrev Vec4 := Int × Int × Int × Int

abbrev int3Mod : IntMod where
  carrier := Vec3
  zero := (0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2)
  smul a x := (a * x.1, a * x.2.1, a * x.2.2)
  add_comm x y := by rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩; simp [Int.add_comm]
  add_assoc x y z := by
    rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩; rcases z with ⟨g, h, i⟩
    simp [Int.add_assoc]
  zero_add x := by rcases x with ⟨a, b, c⟩; simp
  add_neg_cancel x := by rcases x with ⟨a, b, c⟩; simp [Int.add_right_neg]
  smul_add a x y := by rcases x with ⟨b, c, d⟩; rcases y with ⟨e, f, g⟩; simp [Int.mul_add]
  add_smul a b x := by rcases x with ⟨c, d, e⟩; simp [Int.add_mul]
  mul_smul a b x := by rcases x with ⟨c, d, e⟩; simp [Int.mul_assoc]
  one_smul x := by rcases x with ⟨c, d, e⟩; simp

abbrev int4Mod : IntMod where
  carrier := Vec4
  zero := (0, 0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
  smul a x := (a * x.1, a * x.2.1, a * x.2.2.1, a * x.2.2.2)
  add_comm x y := by
    rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩; simp [Int.add_comm]
  add_assoc x y z := by
    rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩; rcases z with ⟨i, j, k, l⟩
    simp [Int.add_assoc]
  zero_add x := by rcases x with ⟨a, b, c, d⟩; simp
  add_neg_cancel x := by rcases x with ⟨a, b, c, d⟩; simp [Int.add_right_neg]
  smul_add a x y := by
    rcases x with ⟨b, c, d, e⟩; rcases y with ⟨f, g, h, i⟩; simp [Int.mul_add]
  add_smul a b x := by rcases x with ⟨c, d, e, f⟩; simp [Int.add_mul]
  mul_smul a b x := by rcases x with ⟨c, d, e, f⟩; simp [Int.mul_assoc]
  one_smul x := by rcases x with ⟨c, d, e, f⟩; simp

def quaternionHType : HTypeLieAlg where
  V := int4Mod
  Z := int3Mod
  ipV x y := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2
  ipZ z w := z.1 * w.1 + z.2.1 * w.2.1 + z.2.2 * w.2.2
  ipV_symm x y := by
    rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    simp only []
    rw [Int.mul_comm x0 y0, Int.mul_comm x1 y1, Int.mul_comm x2 y2, Int.mul_comm x3 y3]
  ipV_add_left x₁ x₂ y := by
    rcases x₁ with ⟨a0, a1, a2, a3⟩; rcases x₂ with ⟨b0, b1, b2, b3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    dsimp
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    omega
  ipV_smul_left a x y := by
    rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    dsimp
    rw [Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  ipZ_symm z w := by
    rcases z with ⟨z1, z2, z3⟩; rcases w with ⟨w1, w2, w3⟩
    simp only []
    rw [Int.mul_comm z1 w1, Int.mul_comm z2 w2, Int.mul_comm z3 w3]
  ipZ_add_left z₁ z₂ w := by
    rcases z₁ with ⟨a1, a2, a3⟩; rcases z₂ with ⟨b1, b2, b3⟩; rcases w with ⟨w1, w2, w3⟩
    dsimp
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    omega
  ipZ_smul_left a z w := by
    rcases z with ⟨z1, z2, z3⟩; rcases w with ⟨w1, w2, w3⟩
    dsimp
    rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  bracket x y :=
    ((x.1 * y.2.1 - x.2.1 * y.1) + (x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1),
     (x.1 * y.2.2.1 - x.2.2.1 * y.1) + (x.2.2.2 * y.2.1 - x.2.1 * y.2.2.2),
     (x.1 * y.2.2.2 - x.2.2.2 * y.1) + (x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1))
  bracket_self x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp only [int3Mod, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.mul_comm x1 x0, Int.mul_comm x3 x2]; omega
    · rw [Int.mul_comm x2 x0, Int.mul_comm x3 x1]; omega
    · rw [Int.mul_comm x3 x0, Int.mul_comm x2 x1]; omega
  bracket_add_left x₁ x₂ y := by
    rcases x₁ with ⟨a0, a1, a2, a3⟩; rcases x₂ with ⟨b0, b1, b2, b3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    simp only [int3Mod, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]; omega
    · rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]; omega
    · rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]; omega
  bracket_add_right x y₁ y₂ := by
    rcases x with ⟨x0, x1, x2, x3⟩; rcases y₁ with ⟨a0, a1, a2, a3⟩; rcases y₂ with ⟨b0, b1, b2, b3⟩
    simp only [int3Mod, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]; omega
  bracket_smul_left a x y := by
    rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    simp only [int3Mod, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.mul_add, Int.mul_sub, Int.mul_sub,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    · rw [Int.mul_add, Int.mul_sub, Int.mul_sub,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    · rw [Int.mul_add, Int.mul_sub, Int.mul_sub,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  J z x :=
    (-(z.1 * x.2.1) - z.2.1 * x.2.2.1 - z.2.2 * x.2.2.2,
     z.1 * x.1 + z.2.1 * x.2.2.2 - z.2.2 * x.2.2.1,
     -(z.1 * x.2.2.2) + z.2.1 * x.1 + z.2.2 * x.2.1,
     z.1 * x.2.2.1 - z.2.1 * x.2.1 + z.2.2 * x.1)
  J_add_left z w x := by
    rcases z with ⟨z1, z2, z3⟩; rcases w with ⟨w1, w2, w3⟩; rcases x with ⟨x0, x1, x2, x3⟩
    simp only [int4Mod, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
    · rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
    · rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
    · rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
  J_add_right z x y := by
    rcases z with ⟨z1, z2, z3⟩; rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    simp only [int4Mod, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
  J_smul_right z a x := by
    rcases z with ⟨z1, z2, z3⟩; rcases x with ⟨x0, x1, x2, x3⟩
    simp only [int4Mod, Prod.mk.injEq]
    have hsw : ∀ u v : Int, u * (a * v) = a * (u * v) := fun u v => by
      rw [← Int.mul_assoc, Int.mul_comm u a, Int.mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsw, hsw, hsw, Int.mul_sub, Int.mul_sub, Int.mul_neg]
    · rw [hsw, hsw, hsw, Int.mul_sub, Int.mul_add]
    · rw [hsw, hsw, hsw, Int.mul_add, Int.mul_add, Int.mul_neg]
    · rw [hsw, hsw, hsw, Int.mul_add, Int.mul_sub]
  J_adj z x y := by
    rcases z with ⟨z1, z2, z3⟩; rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    simp only []
    have h1 : (-(z1 * x1) - z2 * x2 - z3 * x3) * y0 =
        -(z1 * (x1 * y0)) - z2 * (x2 * y0) - z3 * (x3 * y0) := by
      rw [Int.sub_mul, Int.sub_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have h2 : (z1 * x0 + z2 * x3 - z3 * x2) * y1 =
        z1 * (x0 * y1) + z2 * (x3 * y1) - z3 * (x2 * y1) := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have h3 : (-(z1 * x3) + z2 * x0 + z3 * x1) * y2 =
        -(z1 * (x3 * y2)) + z2 * (x0 * y2) + z3 * (x1 * y2) := by
      rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have h4 : (z1 * x2 - z2 * x1 + z3 * x0) * y3 =
        z1 * (x2 * y3) - z2 * (x1 * y3) + z3 * (x0 * y3) := by
      rw [Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [h1, h2, h3, h4]
    rw [Int.mul_add z1, Int.mul_sub z1, Int.mul_sub z1,
      Int.mul_add z2, Int.mul_sub z2, Int.mul_sub z2,
      Int.mul_add z3, Int.mul_sub z3, Int.mul_sub z3]
    omega
  J_sq z x := by
    rcases z with ⟨z1, z2, z3⟩; rcases x with ⟨x0, x1, x2, x3⟩
    simp only [int4Mod, Prod.mk.injEq]
    have hcomm : ∀ u v w : Int, u * (v * w) = v * (u * w) := fun u v w => by
      rw [← Int.mul_assoc, Int.mul_comm u v, Int.mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg,
        Int.mul_add, Int.mul_sub,
        Int.neg_mul, Int.add_mul, Int.add_mul,
        Int.mul_assoc z1 z1 x0, Int.mul_assoc z2 z2 x0, Int.mul_assoc z3 z3 x0,
        hcomm z1 z2 x3, hcomm z1 z3 x2, hcomm z2 z3 x1]
      omega
    · rw [Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_add, Int.mul_sub,
        Int.mul_add, Int.mul_add, Int.mul_neg,
        Int.neg_mul, Int.add_mul, Int.add_mul,
        Int.mul_assoc z1 z1 x1, Int.mul_assoc z2 z2 x1, Int.mul_assoc z3 z3 x1,
        hcomm z1 z2 x2, hcomm z1 z3 x3, hcomm z2 z3 x0]
      omega
    · rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_neg,
        Int.mul_sub, Int.mul_add,
        Int.neg_mul, Int.add_mul, Int.add_mul,
        Int.mul_assoc z1 z1 x2, Int.mul_assoc z2 z2 x2, Int.mul_assoc z3 z3 x2,
        hcomm z1 z2 x1, hcomm z1 z3 x0, hcomm z2 z3 x3]
      omega
    · rw [Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_sub, Int.mul_add,
        Int.mul_sub, Int.mul_sub, Int.mul_neg,
        Int.neg_mul, Int.add_mul, Int.add_mul,
        Int.mul_assoc z1 z1 x3, Int.mul_assoc z2 z2 x3, Int.mul_assoc z3 z3 x3,
        hcomm z1 z2 x0, hcomm z1 z3 x1, hcomm z2 z3 x2]
      omega

theorem quaternion_posDef : IsPosDef quaternionHType := by
  constructor
  · intro x hx
    rcases x with ⟨x0, x1, x2, x3⟩
    simp only [quaternionHType, int4Mod, Prod.mk.injEq] at hx ⊢
    have h0 := int_sq_nonneg x0
    have h1 := int_sq_nonneg x1
    have h2 := int_sq_nonneg x2
    have h3 := int_sq_nonneg x3
    exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega),
      int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩
  · intro z hz
    rcases z with ⟨z1, z2, z3⟩
    simp only [quaternionHType, int3Mod, Prod.mk.injEq] at hz ⊢
    have h1 := int_sq_nonneg z1
    have h2 := int_sq_nonneg z2
    have h3 := int_sq_nonneg z3
    exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩

end ConcreteModels

end OMA.P_mo_262955

open OMA.S_mo_262955 OMA.P_mo_262955 in
theorem OMA.solution : type_of% @OMA.S_mo_262955.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Clifford anticommutation, quadratic-form composition, and bracket non-degeneracy
    intro L
    exact ⟨J_skew L, J_anticomm L, ipV_J_J L, ipZ_bracket_J L⟩
  · -- 2. H-type group laws, commutator formula, 2-step nilpotency, and center characterization
    intro L
    exact ⟨hMul_assoc L, hMul_id_inv L, hComm_formula L, hComm_two_step L, center_iff L⟩
  · -- 3. Homogeneous dilations, Korányi norm homogeneity, and Kaplan gradient identity
    intro L t p q
    exact ⟨hDilate_mul L t p q, koranyi4_dilate L t p, kaplanGrad_norm L p⟩
  · -- 4. Classical Heisenberg group (1D center) and quaternionic H-type group (3D center)
    refine ⟨heisenbergHType, quaternionHType, heisenberg_posDef, ?_, quaternion_posDef, ?_⟩
    · refine ⟨(1 : Int), (by intro h; cases h), ?_⟩
      intro z
      exact ⟨z, (Int.mul_one z).symm⟩
    · refine ⟨(1, 0, 0), (0, 1, 0), (0, 0, 1), rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro c₁ c₂ c₃ hlin
      simp only [quaternionHType, int3Mod, Prod.mk.injEq] at hlin
      omega
