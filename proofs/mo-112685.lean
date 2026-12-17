import OMAStatements.S_mo_112685

open OMA.S_mo_112685

private lemma int_sq_nonneg (a : ℤ) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have h1 : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at h1

private lemma four_mul_quadNorm {D : ℤ} (α : QuadInt D) :
    4 * quadNorm α = α.x * α.x - D * α.y * α.y :=
  Int.mul_ediv_cancel' α.norm_int

private lemma dvd_two_mul_add_iff (p : ℕ) (n : ℤ) :
    ((p : ℤ) ∣ (2 * (p : ℤ) + n)) ↔ ((p : ℤ) ∣ n) := by
  have h2p : (p : ℤ) ∣ 2 * (p : ℤ) := ⟨2, by rw [Int.mul_comm]⟩
  exact ⟨fun h => (Int.dvd_add_right h2p).mp h, fun h => Int.dvd_add h2p h⟩

private lemma frobPoly_factor_id (p : ℕ) (D : ℤ) (α : QuadInt D) (T : ℤ) :
    4 * frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T =
      (2 * T ^ 2 - α.x * T + 2 * (p : ℤ)) ^ 2 - D * (α.y * T) ^ 2 := by
  have hn := four_mul_quadNorm α
  unfold frobPoly quadTr
  have hpow4 : T ^ 4 = T * T * T * T := by
    simp only [pow_succ, pow_zero, one_mul]
  have hpow3 : T ^ 3 = T * T * T := by
    simp only [pow_succ, pow_zero, one_mul]
  have hpow2 : ∀ z : ℤ, z ^ 2 = z * z := fun z => by
    simp only [pow_succ, pow_zero, one_mul]
  rw [hpow4, hpow3, hpow2 T, hpow2 (p : ℤ), hpow2 (2 * (T * T) - α.x * T + 2 * (p : ℤ)),
    hpow2 (α.y * T)]
  have hstep : 4 * (T * T * T * T - α.x * (T * T * T) +
      (2 * (p : ℤ) + quadNorm α) * (T * T) - (p : ℤ) * α.x * T + (p : ℤ) * (p : ℤ)) =
      4 * (T * T * T * T) - 4 * α.x * (T * T * T) +
      8 * (p : ℤ) * (T * T) + (4 * quadNorm α) * (T * T) -
      4 * (p : ℤ) * α.x * T + 4 * (p : ℤ) * (p : ℤ) := by
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.mul_assoc]
    omega
  rw [hstep, hn]
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc]
  have hc1 : α.x * (T * (2 * (T * T))) = 2 * (α.x * (T * (T * T))) := by
    rw [Int.mul_left_comm T 2, Int.mul_left_comm α.x 2]
  have hc2 : T * (T * (2 * (p : ℤ))) = 2 * ((p : ℤ) * (T * T)) := by
    rw [Int.mul_left_comm T 2, Int.mul_left_comm T 2, ← Int.mul_assoc T T, Int.mul_comm (T * T)]
  have hc3 : α.x * (T * (2 * (p : ℤ))) = 2 * ((p : ℤ) * (α.x * T)) := by
    rw [Int.mul_left_comm T 2, Int.mul_left_comm α.x 2, Int.mul_comm T (p : ℤ),
      Int.mul_left_comm α.x (p : ℤ)]
  have hc4 : (p : ℤ) * (2 * (T * T)) = 2 * ((p : ℤ) * (T * T)) := by
    rw [Int.mul_left_comm (p : ℤ) 2]
  have hc6 : (p : ℤ) * (2 * (p : ℤ)) = 2 * ((p : ℤ) * (p : ℤ)) := by
    rw [Int.mul_left_comm (p : ℤ) 2]
  have hc7 : T * (T * (α.x * T)) = α.x * (T * (T * T)) := by
    rw [Int.mul_left_comm T α.x, Int.mul_left_comm T α.x]
  have hc8 : α.x * (T * (α.x * T)) = α.x * (α.x * (T * T)) := by
    rw [Int.mul_left_comm T α.x]
  have hc9 : D * (α.y * (T * (α.y * T))) = D * (α.y * (α.y * (T * T))) := by
    rw [Int.mul_left_comm T α.y]
  have hc10 : 2 * (T * (T * (2 * (T * T)))) = 4 * (T * (T * (T * T))) := by
    rw [Int.mul_left_comm T 2, Int.mul_left_comm T 2, ← Int.mul_assoc 2 2]
    rfl
  have hc11 : 2 * (T * (T * (α.x * T))) = 2 * (α.x * (T * (T * T))) := by
    rw [hc7]
  have hc12 : 2 * (T * (T * (2 * (p : ℤ)))) = 4 * ((p : ℤ) * (T * T)) := by
    rw [hc2, ← Int.mul_assoc 2 2]
    rfl
  have hc13 : 2 * ((p : ℤ) * (2 * (T * T))) = 4 * ((p : ℤ) * (T * T)) := by
    rw [hc4, ← Int.mul_assoc 2 2]
    rfl
  have hc14 : 2 * ((p : ℤ) * (2 * (p : ℤ))) = 4 * ((p : ℤ) * (p : ℤ)) := by
    rw [hc6, ← Int.mul_assoc 2 2]
    rfl
  rw [hc1, hc3, hc8, hc9, hc10, hc11, hc12, hc13, hc14]
  omega

private lemma frobPoly_mod_p (p : ℕ) (D : ℤ) (α : QuadInt D) (T : ℤ) :
    (p : ℤ) ∣ (frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T -
      T ^ 2 * (T ^ 2 - quadTr α * T + quadNorm α)) := by
  refine ⟨2 * T ^ 2 - quadTr α * T + (p : ℤ), ?_⟩
  unfold frobPoly
  have hpow4 : T ^ 4 = T * T * T * T := by
    simp only [pow_succ, pow_zero, one_mul]
  have hpow3 : T ^ 3 = T * T * T := by
    simp only [pow_succ, pow_zero, one_mul]
  have hpow2 : ∀ z : ℤ, z ^ 2 = z * z := fun z => by
    simp only [pow_succ, pow_zero, one_mul]
  rw [hpow4, hpow3, hpow2 T, hpow2 (p : ℤ)]
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.mul_assoc]
  have h1 : (p : ℤ) * (2 * (T * T)) = 2 * ((p : ℤ) * (T * T)) := by
    rw [Int.mul_left_comm]
  have h2 : T * (T * (quadTr α * T)) = quadTr α * (T * (T * T)) := by
    rw [Int.mul_left_comm T (quadTr α), Int.mul_left_comm T (quadTr α)]
  have h3 : T * (T * quadNorm α) = quadNorm α * (T * T) := by
    rw [← Int.mul_assoc T T, Int.mul_comm (T * T) (quadNorm α)]
  rw [h1, h2, h3]
  omega

private lemma part1 (p : ℕ) (D : ℤ) (α : QuadInt D) (T : ℤ) :
    4 * frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T =
      (2 * T ^ 2 - α.x * T + 2 * (p : ℤ)) ^ 2 - D * (α.y * T) ^ 2 ∧
    ((p : ℤ) ∣ (frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T -
      T ^ 2 * (T ^ 2 - quadTr α * T + quadNorm α))) ∧
    (IsOrdinary p α ↔ ¬ ((p : ℤ) ∣ quadNorm α)) ∧
    (IsAlmostOrdinary p α ↔ ((p : ℤ) ∣ quadNorm α) ∧ ¬ ((p : ℤ) ∣ quadTr α)) ∧
    (IsPRankZero p α ↔ ((p : ℤ) ∣ quadNorm α) ∧ ((p : ℤ) ∣ quadTr α)) := by
  have hdvd := dvd_two_mul_add_iff p (quadNorm α)
  refine ⟨frobPoly_factor_id p D α T, frobPoly_mod_p p D α T, ?_, ?_, ?_⟩
  · unfold IsOrdinary
    rw [hdvd]
  · unfold IsAlmostOrdinary
    rw [hdvd]
  · unfold IsPRankZero
    rw [hdvd]

private lemma nat_bezout : ∀ (b a : ℕ), ∃ u v : ℤ, u * (a : ℤ) + v * (b : ℤ) = (Nat.gcd a b : ℤ)
  | 0, a => ⟨1, 0, by simp only [Nat.gcd_zero_right, Int.one_mul, Int.zero_mul, Int.add_zero]⟩
  | b + 1, a => by
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    rcases nat_bezout (a % (b + 1)) (b + 1) with ⟨u, v, huv⟩
    refine ⟨v, u - v * ((a / (b + 1) : ℕ) : ℤ), ?_⟩
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← huv]
    have hdiv : (a : ℤ) = ((b + 1 : ℕ) : ℤ) * ((a / (b + 1) : ℕ) : ℤ) + ((a % (b + 1) : ℕ) : ℤ) := by
      have hnat := (Nat.div_add_mod a (b + 1)).symm
      exact_mod_cast hnat
    rw [hdiv]
    simp only [Int.mul_add, Int.sub_mul, Int.mul_assoc]
    have hcomm : v * (((b + 1 : ℕ) : ℤ) * ((a / (b + 1) : ℕ) : ℤ)) =
        v * (((a / (b + 1) : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ)) := by
      rw [Int.mul_comm ((b + 1 : ℕ) : ℤ)]
    rw [hcomm]
    omega
termination_by b _ => b

private lemma prime_bezout {p : ℕ} (hp : Nat.Prime p) {y : ℤ} (hndvd : ¬ ((p : ℤ) ∣ y)) :
    ∃ u v : ℤ, u * y + v * (p : ℤ) = 1 := by
  have hdvd_p : Nat.gcd y.natAbs p ∣ p := Nat.gcd_dvd_right y.natAbs p
  rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hEq
  · rcases nat_bezout p y.natAbs with ⟨u, v, huv⟩
    rw [h1] at huv
    by_cases hy : 0 ≤ y
    · refine ⟨u, v, ?_⟩
      rwa [Int.natAbs_of_nonneg hy] at huv
    · refine ⟨-u, v, ?_⟩
      have hyneg : y ≤ 0 := by omega
      have habs : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos hyneg
      rw [habs, Int.mul_neg] at huv
      rwa [Int.neg_mul]
  · exfalso
    apply hndvd
    have hnat : p ∣ y.natAbs := by
      rw [← hEq]
      exact Nat.gcd_dvd_left y.natAbs p
    exact Int.natCast_dvd.mpr hnat

private lemma prime_int_dvd_mul {p : ℕ} (hp : Nat.Prime p) {a b : ℤ}
    (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
  (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

private lemma quad_residue_from_bezout {p : ℕ} {D x y u v : ℤ}
    (hquad : (p : ℤ) ∣ (x * x - D * y * y)) (huv : u * y + v * (p : ℤ) = 1) :
    (p : ℤ) ∣ ((u * x) * (u * x) - D) := by
  have hkey : (u * x) * (u * x) - D =
      u * u * (x * x - D * y * y) + D * (u * y - 1) * (u * y + 1) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_one]
    have ha : u * (x * (u * x)) = u * (u * (x * x)) := by
      rw [Int.mul_left_comm x u]
    have hb : u * (u * (D * (y * y))) = D * (u * (y * (u * y))) := by
      rw [Int.mul_left_comm y u, Int.mul_left_comm u D, Int.mul_left_comm u D]
    rw [ha, hb]
    omega
  rw [hkey]
  have hd1 : (p : ℤ) ∣ u * u * (x * x - D * y * y) :=
    dvd_mul_of_dvd_right hquad (u * u)
  have hsub : u * y - 1 = -(v * (p : ℤ)) := by omega
  have hd2 : (p : ℤ) ∣ u * y - 1 := by
    rw [hsub]
    exact Int.dvd_neg.mpr (dvd_mul_left (p : ℤ) v)
  have hd3 : (p : ℤ) ∣ D * (u * y - 1) * (u * y + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 D) (u * y + 1)
  exact Int.dvd_add hd1 hd3

private lemma part2 (p : ℕ) (D : ℤ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (∃ α : QuadInt D, IsAlmostOrdinary p α) ↔ IsSplitPrime p D := by
  constructor
  · rintro ⟨α, h1, hnx⟩
    have hnorm : (p : ℤ) ∣ quadNorm α := (dvd_two_mul_add_iff p (quadNorm α)).mp h1
    have hquad : (p : ℤ) ∣ (α.x * α.x - D * α.y * α.y) := by
      rw [← four_mul_quadNorm α]
      exact dvd_mul_of_dvd_right hnorm 4
    have hny : ¬ ((p : ℤ) ∣ α.y) := by
      intro hy
      have hdy2 : (p : ℤ) ∣ D * α.y * α.y :=
        dvd_mul_of_dvd_right hy (D * α.y)
      have hx2 : (p : ℤ) ∣ α.x * α.x := by
        have hadd := Int.dvd_add hquad hdy2
        rwa [Int.sub_add_cancel] at hadd
      exact (prime_int_dvd_mul hp hx2).elim hnx hnx
    rcases prime_bezout hp hny with ⟨u, v, huv⟩
    refine ⟨u * α.x, quad_residue_from_bezout hquad huv, ?_⟩
    intro hr
    rcases prime_int_dvd_mul hp hr with hu | hx
    · have h1dvd : (p : ℤ) ∣ (1 : ℤ) := by
        rw [← huv]
        exact Int.dvd_add (dvd_mul_of_dvd_left hu α.y) (dvd_mul_left (p : ℤ) v)
      have h1nat : p ∣ 1 := Int.natCast_dvd_natCast.mp h1dvd
      exact hp.not_dvd_one h1nat
    · exact hnx hx
  · rintro ⟨r, hrd, hnr⟩
    have h4eq : 2 * r * (2 * r) - D * 2 * 2 = 4 * (r * r - D) := by
      simp only [Int.mul_sub, Int.mul_assoc]
      have ha : 2 * (r * (2 * r)) = 4 * (r * r) := by
        rw [Int.mul_left_comm r 2, ← Int.mul_assoc 2 2]
        rfl
      have hb : D * (2 * 2) = 4 * D := by
        rw [Int.mul_comm]
        rfl
      rw [ha, hb]
    have h4 : 4 ∣ ((2 * r) * (2 * r) - D * 2 * 2) := ⟨r * r - D, h4eq⟩
    refine ⟨⟨2 * r, 2, h4⟩, ?_, ?_⟩
    · rw [dvd_two_mul_add_iff]
      have hnorm_eq : quadNorm (⟨2 * r, 2, h4⟩ : QuadInt D) = r * r - D := by
        have h4n := four_mul_quadNorm (⟨2 * r, 2, h4⟩ : QuadInt D)
        dsimp only at h4n
        rw [h4eq] at h4n
        omega
      rw [hnorm_eq]
      exact hrd
    · intro h2r
      change (p : ℤ) ∣ 2 * r at h2r
      rcases prime_int_dvd_mul hp h2r with h2 | hr
      · have h2nat : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
        rcases Nat.prime_two.eq_one_or_self_of_dvd p h2nat with hp1 | hpeq2
        · exact hp.ne_one hp1
        · exact hp2 hpeq2
      · exact hnr hr

private lemma square_add_mul_zero {D a b : ℤ} (hD : 0 < D) (h : a * a + D * (b * b) = 0) :
    a = 0 ∧ b = 0 := by
  have ha2 : 0 ≤ a * a := int_sq_nonneg a
  have hb2 : 0 ≤ b * b := int_sq_nonneg b
  have hDb2 : 0 ≤ D * (b * b) := Int.mul_nonneg (Int.le_of_lt hD) hb2
  have ha0 : a * a = 0 := by omega
  have hDb0 : D * (b * b) = 0 := by omega
  have ha : a = 0 := (Int.mul_eq_zero.mp ha0).elim id id
  have hb20 : b * b = 0 := (Int.mul_eq_zero.mp hDb0).resolve_left (Int.ne_of_gt hD)
  have hb : b = 0 := (Int.mul_eq_zero.mp hb20).elim id id
  exact ⟨ha, hb⟩

private lemma part3 (p : ℕ) (D : ℤ) (α : QuadInt D)
    (hp : Nat.Prime p) (hp16 : 16 < p) (hD : 0 < D)
    (hinert : IsInertPrime p D) (hweil : SatisfiesWeilBound p α) :
    (¬ IsOrdinary p α ↔ α.x = 0 ∧ α.y = 0) ∧
    (¬ IsOrdinary p α → ∀ T : ℤ,
      frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T = (T ^ 2 + (p : ℤ)) ^ 2) := by
  have hiff : ¬ IsOrdinary p α ↔ α.x = 0 ∧ α.y = 0 := by
    unfold IsOrdinary
    rw [Decidable.not_not, dvd_two_mul_add_iff]
    constructor
    · intro hnorm
      have hquad : (p : ℤ) ∣ (α.x * α.x - D * α.y * α.y) := by
        rw [← four_mul_quadNorm α]
        exact dvd_mul_of_dvd_right hnorm 4
      have hy : (p : ℤ) ∣ α.y := Decidable.byContradiction fun hny => by
        rcases prime_bezout hp hny with ⟨u, v, huv⟩
        exact hinert (u * α.x) (quad_residue_from_bezout hquad huv)
      have hdy2 : (p : ℤ) ∣ D * α.y * α.y := dvd_mul_of_dvd_right hy (D * α.y)
      have hx2 : (p : ℤ) ∣ α.x * α.x := by
        have hadd := Int.dvd_add hquad hdy2
        rwa [Int.sub_add_cancel] at hadd
      have hx : (p : ℤ) ∣ α.x := (prime_int_dvd_mul hp hx2).elim id id
      rcases hx with ⟨a, ha⟩
      rcases hy with ⟨b, hb⟩
      have hbound : (p : ℤ) * ((p : ℤ) * (a * a + D * (b * b))) ≤ (p : ℤ) * 16 := by
        have hrewrite : α.x * α.x + D * α.y * α.y =
            (p : ℤ) * ((p : ℤ) * (a * a + D * (b * b))) := by
          rw [ha, hb]
          simp only [Int.mul_add, Int.mul_assoc]
          have h1 : (p : ℤ) * (a * ((p : ℤ) * a)) = (p : ℤ) * ((p : ℤ) * (a * a)) := by
            rw [Int.mul_left_comm a (p : ℤ)]
          have h2 : D * ((p : ℤ) * (b * ((p : ℤ) * b))) =
              (p : ℤ) * ((p : ℤ) * (D * (b * b))) := by
            rw [Int.mul_left_comm b (p : ℤ), Int.mul_left_comm D (p : ℤ),
              Int.mul_left_comm D (p : ℤ)]
          rw [h1, h2]
        rw [← hrewrite, Int.mul_comm (p : ℤ) 16]
        exact hweil
      have hppos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hle16 : (p : ℤ) * (a * a + D * (b * b)) ≤ 16 :=
        Int.le_of_mul_le_mul_left hbound hppos
      have hnn : 0 ≤ a * a + D * (b * b) :=
        Int.add_nonneg (int_sq_nonneg a) (Int.mul_nonneg (Int.le_of_lt hD) (int_sq_nonneg b))
      have hzero : a * a + D * (b * b) = 0 := Decidable.byContradiction fun hne => by
        have hge1 : 1 ≤ a * a + D * (b * b) := by omega
        have hgep : (p : ℤ) * 1 ≤ (p : ℤ) * (a * a + D * (b * b)) :=
          Int.mul_le_mul_of_nonneg_left hge1 (Int.le_of_lt hppos)
        omega
      rcases square_add_mul_zero hD hzero with ⟨ha0, hb0⟩
      rw [ha, hb, ha0, hb0, Int.mul_zero]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hx0, hy0⟩
      have hnorm0 : quadNorm α = 0 := by
        unfold quadNorm
        rw [hx0, hy0]
        simp only [Int.mul_zero, Int.sub_self]; rfl
      rw [hnorm0]
      exact dvd_zero (p : ℤ)
  refine ⟨hiff, ?_⟩
  intro hno T
  rcases hiff.mp hno with ⟨hx0, hy0⟩
  have htr0 : quadTr α = 0 := hx0
  have hnorm0 : quadNorm α = 0 := by
    unfold quadNorm
    rw [hx0, hy0]
    simp only [Int.mul_zero, Int.sub_self]; rfl
  rw [htr0, hnorm0]
  unfold frobPoly
  have hpow4 : T ^ 4 = T * T * T * T := by
    simp only [pow_succ, pow_zero, one_mul]
  have hpow2 : ∀ z : ℤ, z ^ 2 = z * z := fun z => by
    simp only [pow_succ, pow_zero, one_mul]
  rw [hpow4, hpow2 T, hpow2 (p : ℤ), hpow2 (T * T + (p : ℤ))]
  simp only [Int.mul_add, Int.add_mul, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.sub_zero,
    Int.mul_assoc]
  have hcomm : T * (T * (p : ℤ)) = (p : ℤ) * (T * T) := by
    rw [← Int.mul_assoc T T, Int.mul_comm (T * T) (p : ℤ)]
  rw [hcomm]
  omega

private lemma part4 (p : ℕ) (D : ℤ) (α : QuadInt D)
    (hp : Nat.Prime p) (hp16 : 16 < p) (hD : 0 < D)
    (hweil : SatisfiesWeilBound p α) (hzero : IsPRankZero p α) :
    quadTr α = 0 ∧
    ∀ T : ℤ, frobPoly p (quadTr α) (2 * (p : ℤ) + quadNorm α) T =
      T ^ 4 + (2 * (p : ℤ) + quadNorm α) * T ^ 2 + (p : ℤ) ^ 2 := by
  have hx : (p : ℤ) ∣ α.x := hzero.2
  rcases hx with ⟨a, ha⟩
  have hDy2 : 0 ≤ D * α.y * α.y := by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (Int.le_of_lt hD) (int_sq_nonneg α.y)
  have hx2le : α.x * α.x ≤ 16 * (p : ℤ) := by
    unfold SatisfiesWeilBound at hweil
    omega
  have hbound : (p : ℤ) * ((p : ℤ) * (a * a)) ≤ (p : ℤ) * 16 := by
    have hrewrite : α.x * α.x = (p : ℤ) * ((p : ℤ) * (a * a)) := by
      rw [ha]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm a (p : ℤ)]
    rw [← hrewrite, Int.mul_comm (p : ℤ) 16]
    exact hx2le
  have hppos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hle16 : (p : ℤ) * (a * a) ≤ 16 := Int.le_of_mul_le_mul_left hbound hppos
  have ha2nn : 0 ≤ a * a := int_sq_nonneg a
  have ha20 : a * a = 0 := Decidable.byContradiction fun hne => by
    have hge1 : 1 ≤ a * a := by omega
    have hgep : (p : ℤ) * 1 ≤ (p : ℤ) * (a * a) :=
      Int.mul_le_mul_of_nonneg_left hge1 (Int.le_of_lt hppos)
    omega
  have ha0 : a = 0 := (Int.mul_eq_zero.mp ha20).elim id id
  have htr0 : quadTr α = 0 := by
    unfold quadTr
    rw [ha, ha0, Int.mul_zero]
  refine ⟨htr0, ?_⟩
  intro T
  rw [htr0]
  unfold frobPoly
  simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_112685.main :=
  ⟨part1, part2, part3, part4⟩
