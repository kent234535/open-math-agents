import OMAStatements.S_mo_345656

open OMA.S_mo_345656

private lemma sum_fin2 {M : Type} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma mul2_apply {R : Type} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, sum_fin2]

private lemma det2_one {R : Type} [Ring R] : det2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp [det2]

private lemma det2_mul {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    det2 (A * B) = det2 A * det2 B := by
  simp only [det2, Matrix.mul_apply, sum_fin2]
  have h :
      (A 0 0 * B 0 0 + A 0 1 * B 1 0) * (A 1 0 * B 0 1 + A 1 1 * B 1 1) -
        (A 0 0 * B 0 1 + A 0 1 * B 1 1) * (A 1 0 * B 0 0 + A 1 1 * B 1 0) =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    have h1 : A 0 0 * B 0 0 * (A 1 0 * B 0 1) = A 0 0 * B 0 1 * (A 1 0 * B 0 0) := by ac_rfl
    have h2 : A 0 1 * B 1 0 * (A 1 1 * B 1 1) = A 0 1 * B 1 1 * (A 1 1 * B 1 0) := by ac_rfl
    have h3 : A 0 0 * B 0 0 * (A 1 1 * B 1 1) = A 0 0 * A 1 1 * (B 0 0 * B 1 1) := by ac_rfl
    have h4 : A 0 1 * B 1 0 * (A 1 0 * B 0 1) = A 0 1 * A 1 0 * (B 0 1 * B 1 0) := by ac_rfl
    have h5 : A 0 0 * B 0 1 * (A 1 1 * B 1 0) = A 0 0 * A 1 1 * (B 0 1 * B 1 0) := by ac_rfl
    have h6 : A 0 1 * B 1 1 * (A 1 0 * B 0 0) = A 0 1 * A 1 0 * (B 0 0 * B 1 1) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6]
    have hcan : ∀ p1 p2 p3 p4 p5 p6 : R,
        (p1 + p4 + (p3 + p2)) - (p1 + p6 + (p5 + p2)) = p3 - p6 - (p5 - p4) := by
      intro p1 p2 p3 p4 p5 p6
      have hl : p1 + p4 + (p3 + p2) = (p1 + p2) + (p3 + p4) := by ac_rfl
      have hr : p1 + p6 + (p5 + p2) = (p1 + p2) + (p5 + p6) := by ac_rfl
      rw [hl, hr, add_sub_add_left_eq_sub]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    exact hcan _ _ _ _ _ _
  exact h

private lemma matrix_fin2_ext {R : Type} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private def adj2 {R : Type} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j =>
    match i, j with
    | 0, 0 => A 1 1
    | 0, 1 => -A 0 1
    | 1, 0 => -A 1 0
    | 1, 1 => A 0 0

private lemma mul_adj2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (hdet : det2 A = 1) :
    A * adj2 A = 1 := by
  apply matrix_fin2_ext
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_eq]
    simpa [det2, mul_neg, sub_eq_add_neg] using hdet
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [mul_neg, mul_comm (A 0 1) (A 0 0), neg_add_cancel]
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [mul_neg, mul_comm (A 1 1) (A 1 0), add_neg_cancel]
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_eq]
    rw [mul_neg, mul_comm (A 1 1) (A 0 0), mul_comm (A 1 0) (A 0 1), add_comm]
    simpa [det2, sub_eq_add_neg] using hdet

private lemma adj2_mul {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (hdet : det2 A = 1) :
    adj2 A * A = 1 := by
  apply matrix_fin2_ext
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_eq]
    rw [neg_mul, mul_comm (A 1 1) (A 0 0)]
    simpa [det2, sub_eq_add_neg] using hdet
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [neg_mul, mul_comm (A 1 1) (A 0 1), add_neg_cancel]
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [neg_mul, mul_comm (A 1 0) (A 0 0), neg_add_cancel]
  · simp only [Matrix.mul_apply, sum_fin2, adj2, Matrix.one_apply_eq]
    rw [neg_mul, mul_comm (A 1 0) (A 0 1), add_comm]
    simpa [det2, sub_eq_add_neg] using hdet

private lemma det2_adj2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    det2 (adj2 A) = det2 A := by
  simp only [det2, adj2, neg_mul, mul_neg, neg_neg, mul_comm (A 1 1) (A 0 0)]

private lemma rat_mul_den_eq_int (q : ℚ) (M : ℕ) (hdvd : q.den ∣ M) :
    ((q.num * ((M / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (M : ℚ) * q := by
  rcases hdvd with ⟨k, rfl⟩
  have hpos : 0 < q.den := q.den_pos
  have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
  rw [Nat.mul_div_cancel_left k hpos, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hq : (q.den : ℚ) * q = (q.num : ℚ) :=
    calc (q.den : ℚ) * q
        = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hne
  rw [mul_assoc, mul_comm (k : ℚ) q, ← mul_assoc, hq]

private lemma rat_num_cast_eq {q : ℚ} (h : ∃ z : ℤ, (z : ℚ) = q) : (q.num : ℚ) = q := by
  rcases h with ⟨z, rfl⟩
  simp

private lemma base_encode_lt {L a b c d : ℕ} (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L) :
    ((a * L + b) * L + c) * L + d < L * L * L * L := by
  have h1 : a * L + b < L * L := by
    have hle : a + 1 ≤ L := ha
    calc a * L + b < a * L + L := Nat.add_lt_add_left hb _
      _ = (a + 1) * L := by rw [Nat.succ_mul]
      _ ≤ L * L := Nat.mul_le_mul_right L hle
  have h2 : (a * L + b) * L + c < L * L * L := by
    have hle : a * L + b + 1 ≤ L * L := h1
    calc (a * L + b) * L + c < (a * L + b) * L + L := Nat.add_lt_add_left hc _
      _ = (a * L + b + 1) * L := by rw [Nat.succ_mul]
      _ ≤ L * L * L := Nat.mul_le_mul_right L hle
  have hle : (a * L + b) * L + c + 1 ≤ L * L * L := h2
  calc ((a * L + b) * L + c) * L + d < ((a * L + b) * L + c) * L + L := Nat.add_lt_add_left hd _
    _ = ((a * L + b) * L + c + 1) * L := by rw [Nat.succ_mul]
    _ ≤ L * L * L * L := Nat.mul_le_mul_right L hle

private lemma nat_mul_add_div_right {x y L : ℕ} (hL : 0 < L) (hy : y < L) :
    (x * L + y) / L = x := by
  rw [Nat.mul_comm x L, Nat.mul_add_div hL, Nat.div_eq_of_lt hy, Nat.add_zero]

private lemma base_encode_inj {L a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (ha₁ : a₁ < L) (hb₁ : b₁ < L) (hc₁ : c₁ < L) (hd₁ : d₁ < L)
    (hb₂ : b₂ < L) (hc₂ : c₂ < L) (hd₂ : d₂ < L)
    (heq : ((a₁ * L + b₁) * L + c₁) * L + d₁ = ((a₂ * L + b₂) * L + c₂) * L + d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁
  have hd : d₁ = d₂ := by
    have hmod := congrArg (· % L) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at hmod
    exact hmod
  have hq1 : (a₁ * L + b₁) * L + c₁ = (a₂ * L + b₂) * L + c₂ := by
    have hdiv := congrArg (· / L) heq
    rw [nat_mul_add_div_right hL hd₁, nat_mul_add_div_right hL hd₂] at hdiv
    exact hdiv
  have hc : c₁ = c₂ := by
    have hmod := congrArg (· % L) hq1
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hmod
    exact hmod
  have hq2 : a₁ * L + b₁ = a₂ * L + b₂ := by
    have hdiv := congrArg (· / L) hq1
    rw [nat_mul_add_div_right hL hc₁, nat_mul_add_div_right hL hc₂] at hdiv
    exact hdiv
  have hb : b₁ = b₂ := by
    have hmod := congrArg (· % L) hq2
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
    exact hmod
  have ha : a₁ = a₂ := by
    have hdiv := congrArg (· / L) hq2
    rw [nat_mul_add_div_right hL hb₁, nat_mul_add_div_right hL hb₂] at hdiv
    exact hdiv
  exact ⟨ha, hb, hc, hd⟩

private lemma int_emod_toNat_lt (z : ℤ) {L : ℕ} (hL : 0 < L) :
    (z % (L : ℤ)).toNat < L := by
  have h0 : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL))
  have hlt : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hL)
  omega

private lemma commensurable_gl2_rat (g gInv : Matrix (Fin 2) (Fin 2) ℚ)
    (_hg1 : g * gInv = 1) (hg2 : gInv * g = 1) :
    IsCommensurableSL2Z g gInv := by
  let M : ℕ :=
    (g 0 0).den * (g 0 1).den * (g 1 0).den * (g 1 1).den *
    ((gInv 0 0).den * (gInv 0 1).den * (gInv 1 0).den * (gInv 1 1).den)
  have hMpos : 0 < M := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) <;> exact Rat.den_pos _
  let L : ℕ := M * M
  have hLpos : 0 < L := Nat.mul_pos hMpos hMpos
  have hg_dvd : ∀ i j : Fin 2, (g i j).den ∣ M := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, M]
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hginv_dvd : ∀ i j : Fin 2, (gInv i j).den ∣ M := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, M]
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  let Gint : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (g i j).num * ((M / (g i j).den : ℕ) : ℤ)
  let GinvInt : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (gInv i j).num * ((M / (gInv i j).den : ℕ) : ℤ)
  have hGint : ∀ i j : Fin 2, (Gint i j : ℚ) = (M : ℚ) * g i j :=
    fun i j => rat_mul_den_eq_int (g i j) M (hg_dvd i j)
  have hGinvInt : ∀ i j : Fin 2, (GinvInt i j : ℚ) = (M : ℚ) * gInv i j :=
    fun i j => rat_mul_den_eq_int (gInv i j) M (hginv_dvd i j)
  let res : {h : Matrix (Fin 2) (Fin 2) ℚ // IsSL2Z h} → Fin 2 → Fin 2 → ℕ :=
    fun h i j => ((h.1 i j).num % (L : ℤ)).toNat
  let φ : {h : Matrix (Fin 2) (Fin 2) ℚ // IsSL2Z h} → Fin (L * L * L * L) :=
    fun h => ⟨((res h 0 0 * L + res h 0 1) * L + res h 1 0) * L + res h 1 1,
      base_encode_lt (int_emod_toNat_lt _ hLpos) (int_emod_toNat_lt _ hLpos)
        (int_emod_toNat_lt _ hLpos) (int_emod_toNat_lt _ hLpos)⟩
  refine ⟨L * L * L * L, φ, fun a b hφ => ?_⟩
  have hres_eq : ∀ i j : Fin 2, (a.1 i j).num % (L : ℤ) = (b.1 i j).num % (L : ℤ) := by
    have hval := congrArg Fin.val hφ
    have h4 := base_encode_inj
      (int_emod_toNat_lt _ hLpos) (int_emod_toNat_lt _ hLpos)
      (int_emod_toNat_lt _ hLpos) (int_emod_toNat_lt _ hLpos)
      (int_emod_toNat_lt _ hLpos) (int_emod_toNat_lt _ hLpos)
      (int_emod_toNat_lt _ hLpos) hval
    dsimp only [res] at h4
    intro i j
    have ha0 : 0 ≤ (a.1 i j).num % (L : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hLpos))
    have hb0 : 0 ≤ (b.1 i j).num % (L : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hLpos))
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at ha0 hb0 ⊢
    · have h0 := h4.1; omega
    · have h0 := h4.2.1; omega
    · have h0 := h4.2.2.1; omega
    · have h0 := h4.2.2.2; omega
  let Aint : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (a.1 i j).num
  let Bint : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (b.1 i j).num
  have hAcast : ∀ i j : Fin 2, (Aint i j : ℚ) = a.1 i j := fun i j =>
    rat_num_cast_eq (let ⟨Z, hZ⟩ := a.2.1; ⟨Z i j, hZ i j⟩)
  have hBcast : ∀ i j : Fin 2, (Bint i j : ℚ) = b.1 i j := fun i j =>
    rat_num_cast_eq (let ⟨Z, hZ⟩ := b.2.1; ⟨Z i j, hZ i j⟩)
  let c : Matrix (Fin 2) (Fin 2) ℚ := adj2 a.1 * b.1
  have hac : a.1 * c = b.1 := by
    dsimp only [c]
    rw [← Matrix.mul_assoc, mul_adj2 a.1 a.2.2, Matrix.one_mul]
  have hcdet : det2 c = 1 := by
    dsimp only [c]
    rw [det2_mul, det2_adj2, a.2.2, b.2.2, mul_one]
  have hcZ : ∃ Z : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j : Fin 2, (Z i j : ℚ) = c i j := by
    refine ⟨adj2 Aint * Bint, fun i j => ?_⟩
    simp only [c, Matrix.mul_apply, sum_fin2, Int.cast_add, Int.cast_mul]
    have hadj : ∀ p q : Fin 2, ((adj2 Aint p q : ℤ) : ℚ) = adj2 a.1 p q := by
      intro p q
      fin_cases p <;> fin_cases q <;> simp [adj2, hAcast]
    rw [hadj i 0, hadj i 1, hBcast 0 j, hBcast 1 j]
  let Qint : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (Bint i j - Aint i j) / (L : ℤ)
  have hQ : ∀ i j : Fin 2, Bint i j - Aint i j = (L : ℤ) * Qint i j := by
    intro i j
    have hdvd : (L : ℤ) ∣ Bint i j - Aint i j := by
      have hmod := hres_eq i j
      exact Int.dvd_iff_emod_eq_zero.mpr (by dsimp only [Aint, Bint]; rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    exact (Int.mul_ediv_cancel' hdvd).symm
  let Dint : Matrix (Fin 2) (Fin 2) ℤ := adj2 Aint * Qint
  have hc_sub : ∀ i j : Fin 2, c i j = (1 : Matrix (Fin 2) (Fin 2) ℚ) i j +
      ((M : ℚ) * (M : ℚ)) * (Dint i j : ℚ) := by
    intro i j
    have hstep : c = 1 + adj2 a.1 * (b.1 - a.1) := by
      dsimp only [c]
      rw [Matrix.mul_sub, adj2_mul a.1 a.2.2, add_sub_cancel]
    have hij := congrFun (congrFun hstep i) j
    rw [hij]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, sum_fin2]
    congr 1
    have hadj : ∀ p q : Fin 2, ((adj2 Aint p q : ℤ) : ℚ) = adj2 a.1 p q := by
      intro p q
      fin_cases p <;> fin_cases q <;> simp [adj2, hAcast]
    have hdiff : ∀ p q : Fin 2, b.1 p q - a.1 p q = ((M : ℚ) * (M : ℚ)) * (Qint p q : ℚ) := by
      intro p q
      rw [← hBcast p q, ← hAcast p q, ← Int.cast_sub, hQ p q]
      simp [L]
    simp only [Dint, Matrix.mul_apply, sum_fin2, Int.cast_add, Int.cast_mul]
    rw [hadj i 0, hadj i 1, hdiff 0 j, hdiff 1 j]
    rw [mul_add, mul_left_comm (adj2 a.1 i 0), mul_left_comm (adj2 a.1 i 1)]
  have hconjZ : ∃ Z : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j : Fin 2, (Z i j : ℚ) = (gInv * c * g) i j := by
    refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℤ) + GinvInt * Dint * Gint, fun i j => ?_⟩
    have hM_mul : (gInv * c * g) i j = (gInv * (1 : Matrix (Fin 2) (Fin 2) ℚ) * g) i j +
        ∑ k : Fin 2, ∑ l : Fin 2, (GinvInt i k : ℚ) * (Dint k l : ℚ) * (Gint l j : ℚ) := by
      simp only [Matrix.mul_apply]
      rw [show (∑ x : Fin 2, (∑ y : Fin 2, gInv i y * c y x) * g x j) =
          ∑ x : Fin 2, ∑ y : Fin 2, gInv i y * c y x * g x j by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _]
      rw [show (∑ x : Fin 2, (∑ y : Fin 2, gInv i y * (1 : Matrix (Fin 2) (Fin 2) ℚ) y x) * g x j) =
          ∑ x : Fin 2, ∑ y : Fin 2, gInv i y * (1 : Matrix (Fin 2) (Fin 2) ℚ) y x * g x j by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k l => (GinvInt i k : ℚ) * (Dint k l : ℚ) * (Gint l j : ℚ))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hc_sub y x, hGinvInt i y, hGint x j, mul_add, add_mul]
      congr 1
      ac_rfl
    rw [hM_mul, Matrix.mul_one, hg2]
    simp only [Matrix.add_apply, Matrix.mul_apply, Int.cast_add, Int.cast_sum, Int.cast_mul]
    have h1cast : (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℚ) =
        (1 : Matrix (Fin 2) (Fin 2) ℚ) i j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [h1cast]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  have hconjdet : det2 (gInv * c * g) = 1 := by
    rw [det2_mul, det2_mul, hcdet, mul_one, ← det2_mul, hg2, det2_one]
  exact ⟨c, ⟨hcZ, hcdet⟩, hac, ⟨hconjZ, hconjdet⟩⟩

private lemma pigeonhole_fin :
    ∀ {N : ℕ} (f : Fin (N + 1) → Fin N), ∃ i j : Fin (N + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
  | N + 1, f => by
      by_cases hhit : ∃ i : Fin (N + 1), f ⟨i.1, by omega⟩ = f ⟨N + 1, by omega⟩
      · rcases hhit with ⟨i, hi⟩
        exact ⟨⟨i.1, by omega⟩, ⟨N + 1, by omega⟩, fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega, hi⟩
      · let lastVal := f ⟨N + 1, by omega⟩
        let g : Fin (N + 1) → Fin N := fun i =>
          let y := f ⟨i.1, by omega⟩
          if hlt : y.1 < lastVal.1 then ⟨y.1, by omega⟩
          else ⟨y.1 - 1, by
            have hne : y ≠ lastVal := fun heq => hhit ⟨i, heq⟩
            have hne' : y.1 ≠ lastVal.1 := fun heq => hne (Fin.ext heq)
            omega⟩
        rcases pigeonhole_fin g with ⟨i, j, hij, hgij⟩
        refine ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)), ?_⟩
        have hne_i : (f ⟨i.1, by omega⟩).1 ≠ lastVal.1 := fun h => hhit ⟨i, Fin.ext h⟩
        have hne_j : (f ⟨j.1, by omega⟩).1 ≠ lastVal.1 := fun h => hhit ⟨j, Fin.ext h⟩
        have hgv := congrArg Fin.val hgij
        dsimp only [g] at hgv
        apply Fin.ext
        by_cases hi : (f ⟨i.1, by omega⟩).1 < lastVal.1 <;>
        by_cases hj : (f ⟨j.1, by omega⟩).1 < lastVal.1
        · simp only [hi, hj, ↓reduceDIte] at hgv; exact hgv
        · simp only [hi, hj, ↓reduceDIte] at hgv; omega
        · simp only [hi, hj, ↓reduceDIte] at hgv; omega
        · simp only [hi, hj, ↓reduceDIte] at hgv; omega

private lemma not_commensurable_irrational {K : Type} [Field K] (α : K)
    (hα : ∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, (m : K) * α ≠ (k : K)) :
    let g : Matrix (Fin 2) (Fin 2) K :=
      fun i j => if i = 0 ∧ j = 1 then α else if i = j then 1 else 0
    let gInv : Matrix (Fin 2) (Fin 2) K :=
      fun i j => if i = 0 ∧ j = 1 then -α else if i = j then 1 else 0
    det2 g = 1 ∧ g * gInv = 1 ∧ gInv * g = 1 ∧ ¬ IsCommensurableSL2Z g gInv := by
  intro g gInv
  have hdet : det2 g = 1 := by simp [det2, g]
  have hgg1 : g * gInv = 1 := by
    apply matrix_fin2_ext <;> (rw [mul2_apply]; simp [g, gInv])
  have hgg2 : gInv * g = 1 := by
    apply matrix_fin2_ext <;> (rw [mul2_apply]; simp [g, gInv])
  refine ⟨hdet, hgg1, hgg2, ?_⟩
  rintro ⟨N, φ, hφ⟩
  let u : ℕ → {h : Matrix (Fin 2) (Fin 2) K // IsSL2Z h} := fun m =>
    ⟨fun i j => if i = 1 ∧ j = 0 then (m : K) else if i = j then 1 else 0,
     ⟨⟨fun i j => if i = 1 ∧ j = 0 then (m : ℤ) else if i = j then 1 else 0,
       fun i j => by fin_cases i <;> fin_cases j <;> simp⟩,
      by simp [det2]⟩⟩
  rcases pigeonhole_fin (fun m : Fin (N + 1) => φ (u m.1)) with ⟨m₁, m₂, hne, heq⟩
  rcases hφ (u m₁.1) (u m₂.1) heq with ⟨c, _, hmul, ⟨⟨Z, hZ⟩, _⟩⟩
  let uInv : Matrix (Fin 2) (Fin 2) K :=
    fun i j => if i = 1 ∧ j = 0 then -(m₁.1 : K) else if i = j then 1 else 0
  have huInv : uInv * (u m₁.1).1 = 1 := by
    apply matrix_fin2_ext <;> (rw [mul2_apply]; simp [uInv, u])
  have hc_eq : c = uInv * (u m₂.1).1 := by
    rw [← hmul, ← Matrix.mul_assoc, huInv, Matrix.one_mul]
  have hc00 : c 0 0 = 1 := by
    rw [hc_eq, mul2_apply]; simp [uInv, u]
  have hc10 : c 1 0 = (m₂.1 : K) - (m₁.1 : K) := by
    rw [hc_eq, mul2_apply]; simp [uInv, u, sub_eq_add_neg, add_comm]
  have h00 : (gInv * c * g) 0 0 = 1 - ((m₂.1 : K) - (m₁.1 : K)) * α := by
    rw [mul2_apply, mul2_apply, mul2_apply]
    simp [g, gInv, hc00, hc10, sub_eq_add_neg, mul_comm]
  have hZ00 : (Z 0 0 : K) = 1 - ((m₂.1 : K) - (m₁.1 : K)) * α := by
    rw [hZ 0 0, h00]
  have hmne : ((m₂.1 : ℤ) - (m₁.1 : ℤ)) ≠ 0 := by
    intro h0
    apply hne
    apply Fin.ext
    omega
  have hcontra : (((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : K) * α = ((1 - Z 0 0 : ℤ) : K) := by
    push_cast
    rw [hZ00]
    simp [sub_eq_add_neg]
  exact hα ((m₂.1 : ℤ) - (m₁.1 : ℤ)) hmne (1 - Z 0 0) hcontra

private lemma hecke_affine_algebra {K A : Type} [Field K] [Ring A] [Algebra K A]
    (q : K) (hq : q + 1 ≠ 0) (T₀ T₁ Ω : A)
    (hquad : (T₁ - q • (1 : A)) * (T₁ + 1) = 0)
    (hΩ : Ω * Ω = 1)
    (hT₀ : T₀ = Ω * T₁ * Ω) :
    (T₀ - q • (1 : A)) * (T₀ + 1) = 0 ∧
    sphericalIdem q T₁ * sphericalIdem q T₁ = sphericalIdem q T₁ ∧
    T₁ * sphericalIdem q T₁ = q • sphericalIdem q T₁ ∧
    sphericalIdem q T₁ * T₁ = q • sphericalIdem q T₁ ∧
    heckeOpP q T₁ Ω * heckeOpP q T₁ Ω =
      (heckeOpPrimP2 q T₀ T₁ + sphericalIdem q T₁) + q • sphericalIdem q T₁ ∧
    heckeOpPow q T₁ Ω 2 = heckeOpPrimP2 q T₀ T₁ + sphericalIdem q T₁ ∧
    (∀ k : ℕ,
      sphericalIdem q T₁ * heckeOpPow q T₁ Ω k = heckeOpPow q T₁ Ω k ∧
      heckeOpPow q T₁ Ω k * sphericalIdem q T₁ = heckeOpPow q T₁ Ω k ∧
      heckeOpP q T₁ Ω * heckeOpPow q T₁ Ω k =
        heckeOpPow q T₁ Ω k * heckeOpP q T₁ Ω) ∧
    (∀ (ε : A →+* K),
      (∀ (c : K) (a : A), ε (c • a) = c * ε a) →
      ε T₁ = q → ε Ω = 1 →
      ε T₀ = q ∧ ε (sphericalIdem q T₁) = 1 ∧
      ∀ k : ℕ, ε (heckeOpPow q T₁ Ω k) = ∑ j ∈ Finset.range (k + 1), q ^ j) := by
  have hT1_sq : T₁ * T₁ + T₁ = q • (1 + T₁) := by
    have h1 : T₁ * T₁ + T₁ - (q • T₁ + q • (1 : A)) = 0 := by
      have h2 := hquad
      rw [sub_mul, mul_add, mul_add, mul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc, one_mul, sub_add_eq_sub_sub] at h2
      rw [sub_add_eq_sub_sub]
      exact h2
    have h2 : T₁ * T₁ + T₁ = q • T₁ + q • (1 : A) := sub_eq_zero.mp h1
    rw [h2, smul_add, add_comm]
  have hT1_left : T₁ * (1 + T₁) = q • (1 + T₁) := by
    rw [mul_add, mul_one, add_comm, hT1_sq]
  have hT1_right : (1 + T₁) * T₁ = q • (1 + T₁) := by
    rw [add_mul, one_mul, add_comm, hT1_sq]
  have hsum_sq : (1 + T₁) * (1 + T₁) = (q + 1) • (1 + T₁) := by
    rw [mul_add, mul_one, hT1_right, add_smul, one_smul, add_comm]
  have he_sq : sphericalIdem q T₁ * sphericalIdem q T₁ = sphericalIdem q T₁ := by
    dsimp only [sphericalIdem]
    rw [smul_mul_assoc, mul_smul_comm, hsum_sq, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have he_left : T₁ * sphericalIdem q T₁ = q • sphericalIdem q T₁ := by
    dsimp only [sphericalIdem]
    rw [mul_smul_comm, hT1_left, smul_comm]
  have he_right : sphericalIdem q T₁ * T₁ = q • sphericalIdem q T₁ := by
    dsimp only [sphericalIdem]
    rw [smul_mul_assoc, hT1_right, smul_comm]
  have hquad0 : (T₀ - q • (1 : A)) * (T₀ + 1) = 0 := by
    have hsub : T₀ - q • (1 : A) = Ω * (T₁ - q • (1 : A)) * Ω := by
      rw [hT₀, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hΩ]
    have hadd : T₀ + 1 = Ω * (T₁ + 1) * Ω := by
      rw [hT₀, mul_add, add_mul, mul_one, hΩ]
    rw [hsub, hadd, mul_assoc (Ω * (T₁ - q • (1 : A))) Ω (Ω * (T₁ + 1) * Ω),
      ← mul_assoc Ω (Ω * (T₁ + 1)) Ω, ← mul_assoc Ω Ω (T₁ + 1), hΩ, one_mul,
      ← mul_assoc (Ω * (T₁ - q • (1 : A))) (T₁ + 1) Ω,
      mul_assoc Ω (T₁ - q • (1 : A)) (T₁ + 1), hquad, mul_zero, zero_mul]
  have hTp_sq : heckeOpP q T₁ Ω * heckeOpP q T₁ Ω =
      (heckeOpPrimP2 q T₀ T₁ + sphericalIdem q T₁) + q • sphericalIdem q T₁ := by
    let e := sphericalIdem q T₁
    have hstep1 : (q + 1) • e = 1 + T₁ := by
      dsimp only [e, sphericalIdem]
      rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
    dsimp only [heckeOpP, heckeOpPrimP2]
    change ((q + 1) • (e * Ω * e)) * ((q + 1) • (e * Ω * e)) =
      ((q + 1) • (e * T₀ * e) + e) + q • e
    rw [smul_mul_assoc, mul_smul_comm]
    have hmid : (e * Ω * e) * (e * Ω * e) = e * Ω * e * Ω * e := by
      have h1 : e * (e * Ω * e) = e * Ω * e := by
        rw [← mul_assoc, ← mul_assoc, he_sq]
      rw [mul_assoc (e * Ω) e (e * Ω * e), h1, ← mul_assoc, ← mul_assoc]
    rw [hmid]
    have hpull : (q + 1) • (e * Ω * e * Ω * e) = e * Ω * ((q + 1) • e) * Ω * e := by
      simp only [smul_mul_assoc, mul_smul_comm]
    rw [hpull, hstep1]
    have hexpand : e * Ω * (1 + T₁) * Ω * e = e + e * T₀ * e := by
      rw [mul_add, add_mul, add_mul, mul_one, mul_assoc e Ω Ω, hΩ, mul_one, he_sq,
        mul_assoc e Ω T₁, mul_assoc e (Ω * T₁) Ω, ← hT₀]
    rw [hexpand, smul_add, add_smul, one_smul]
    ac_rfl
  have hT2 : heckeOpPow q T₁ Ω 2 = heckeOpPrimP2 q T₀ T₁ + sphericalIdem q T₁ := by
    dsimp only [heckeOpPow]
    rw [hTp_sq, add_sub_cancel_right]
  have hstab : ∀ k : ℕ,
      sphericalIdem q T₁ * heckeOpPow q T₁ Ω k = heckeOpPow q T₁ Ω k ∧
      heckeOpPow q T₁ Ω k * sphericalIdem q T₁ = heckeOpPow q T₁ Ω k ∧
      heckeOpP q T₁ Ω * heckeOpPow q T₁ Ω k =
        heckeOpPow q T₁ Ω k * heckeOpP q T₁ Ω := by
    have hTp_left : sphericalIdem q T₁ * heckeOpP q T₁ Ω = heckeOpP q T₁ Ω := by
      dsimp only [heckeOpP]
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, he_sq]
    have hTp_right : heckeOpP q T₁ Ω * sphericalIdem q T₁ = heckeOpP q T₁ Ω := by
      dsimp only [heckeOpP]
      rw [smul_mul_assoc, mul_assoc, he_sq]
    have haux : ∀ n : ℕ,
        (sphericalIdem q T₁ * heckeOpPow q T₁ Ω n = heckeOpPow q T₁ Ω n ∧
         heckeOpPow q T₁ Ω n * sphericalIdem q T₁ = heckeOpPow q T₁ Ω n ∧
         heckeOpP q T₁ Ω * heckeOpPow q T₁ Ω n = heckeOpPow q T₁ Ω n * heckeOpP q T₁ Ω) ∧
        (sphericalIdem q T₁ * heckeOpPow q T₁ Ω (n + 1) = heckeOpPow q T₁ Ω (n + 1) ∧
         heckeOpPow q T₁ Ω (n + 1) * sphericalIdem q T₁ = heckeOpPow q T₁ Ω (n + 1) ∧
         heckeOpP q T₁ Ω * heckeOpPow q T₁ Ω (n + 1) =
           heckeOpPow q T₁ Ω (n + 1) * heckeOpP q T₁ Ω) := by
      intro n
      induction n with
      | zero =>
          refine ⟨⟨he_sq, he_sq, ?_⟩, ⟨hTp_left, hTp_right, rfl⟩⟩
          dsimp only [heckeOpPow]
          rw [hTp_right, hTp_left]
      | succ k ih =>
          rcases ih with ⟨⟨hl0, hr0, hc0⟩, ⟨hl1, hr1, hc1⟩⟩
          refine ⟨⟨hl1, hr1, hc1⟩, ⟨?_, ?_, ?_⟩⟩
          · dsimp only [heckeOpPow]
            rw [mul_sub, ← mul_assoc, hTp_left, mul_smul_comm, hl0]
          · dsimp only [heckeOpPow]
            rw [sub_mul, mul_assoc, hr1, smul_mul_assoc, hr0]
          · dsimp only [heckeOpPow]
            rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hc0,
              mul_assoc (heckeOpP q T₁ Ω), hc1, ← mul_assoc]
    exact fun k => (haux k).1
  refine ⟨hquad0, he_sq, he_left, he_right, hTp_sq, hT2, hstab, ?_⟩
  intro ε hε_smul hε1 hεΩ
  have hε0 : ε T₀ = q := by
    rw [hT₀, map_mul, map_mul, hεΩ, hε1, one_mul, mul_one]
  have hεe : ε (sphericalIdem q T₁) = 1 := by
    dsimp only [sphericalIdem]
    rw [hε_smul, map_add, map_one, hε1, add_comm 1 q, inv_mul_cancel₀ hq]
  have hεTp : ε (heckeOpP q T₁ Ω) = q + 1 := by
    dsimp only [heckeOpP]
    rw [hε_smul, map_mul, map_mul, hεe, hεΩ, mul_one, mul_one, mul_one]
  refine ⟨hε0, hεe, ?_⟩
  have hdeg_aux : ∀ n : ℕ,
      ε (heckeOpPow q T₁ Ω n) = ∑ j ∈ Finset.range (n + 1), q ^ j ∧
      ε (heckeOpPow q T₁ Ω (n + 1)) = ∑ j ∈ Finset.range (n + 2), q ^ j := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · simp [heckeOpPow, hεe]
        · simp [heckeOpPow, hεTp, Finset.sum_range_succ, add_comm]
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        dsimp only [heckeOpPow]
        rw [map_sub, map_mul, hε_smul, hεTp, ih.1, ih.2]
        rw [add_mul, one_mul]
        rw [Finset.sum_range_succ (fun j => q ^ j) (k + 2)]
        rw [Finset.sum_range_succ (fun j => q ^ j) (k + 1)]
        rw [mul_add, add_sub_right_comm, add_sub_cancel_left, ← pow_succ', add_comm]
  exact fun k => (hdeg_aux k).1

theorem OMA.solution : type_of% @OMA.S_mo_345656.main :=
  ⟨commensurable_gl2_rat, fun α hα => not_commensurable_irrational α hα,
   fun q hq T₀ T₁ Ω hquad hΩ hT₀ => hecke_affine_algebra q hq T₀ T₁ Ω hquad hΩ hT₀⟩
