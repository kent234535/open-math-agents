import OMAStatements.S_mo_481769

namespace OMA.P_mo_481769

open OMA.S_mo_481769

/-! ### Section 1: Group Power Laws & Order Arithmetic -/

private theorem gpow_add (G : GroupData) (a : G.carrier) (m n : Nat) :
    gpow G a (m + n) = G.mul (gpow G a m) (gpow G a n) := by
  induction n with
  | zero =>
    change gpow G a m = G.mul (gpow G a m) G.one
    rw [G.mul_one]
  | succ k ih =>
    change G.mul (gpow G a (m + k)) a = G.mul (gpow G a m) (G.mul (gpow G a k) a)
    rw [ih, G.mul_assoc]

private theorem gpow_mul (G : GroupData) (a : G.carrier) (m n : Nat) :
    gpow G (gpow G a m) n = gpow G a (m * n) := by
  induction n with
  | zero =>
    change G.one = gpow G a 0
    rfl
  | succ k ih =>
    change G.mul (gpow G (gpow G a m) k) (gpow G a m) = gpow G a (m * (k + 1))
    rw [ih, Nat.mul_succ, gpow_add]

private theorem gpow_mul_order (G : GroupData) (a : G.carrier) (N q : Nat)
    (hN : gpow G a N = G.one) :
    gpow G a (N * q) = G.one := by
  rw [← gpow_mul, hN]
  induction q with
  | zero => rfl
  | succ k ih =>
    change G.mul (gpow G G.one k) G.one = G.one
    rw [ih, G.one_mul]

private theorem gpow_mod_order (G : GroupData) (a : G.carrier) (N k : Nat)
    (hN : gpow G a N = G.one) :
    gpow G a (k % N) = gpow G a k := by
  have hdiv : N * (k / N) + k % N = k := Nat.div_add_mod k N
  have hrhs : gpow G a k = G.mul (gpow G a (N * (k / N))) (gpow G a (k % N)) := by
    rw [← gpow_add, hdiv]
  rw [hrhs, gpow_mul_order G a N (k / N) hN, G.one_mul]

/-! ### Section 2: Chinese Remainder Theorem -/

private theorem int_dvd_mul_of_coprime (m1 m2 z : Int) (u v : Int)
    (hcop : m1 * u + m2 * v = 1)
    (h1 : ∃ k1 : Int, z = m1 * k1)
    (h2 : ∃ k2 : Int, z = m2 * k2) :
    ∃ q : Int, z = (m1 * m2) * q := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k2 * u + k1 * v, ?_⟩
  have hL : z * (m1 * u) = (m1 * m2) * (k2 * u) := by
    rw [hk2]
    rw [Int.mul_assoc m2 k2 (m1 * u)]
    rw [← Int.mul_assoc k2 m1 u]
    rw [Int.mul_comm k2 m1]
    rw [Int.mul_assoc m1 k2 u]
    rw [← Int.mul_assoc m2 m1 (k2 * u)]
    rw [Int.mul_comm m2 m1]
  have hR : z * (m2 * v) = (m1 * m2) * (k1 * v) := by
    rw [hk1]
    rw [Int.mul_assoc m1 k1 (m2 * v)]
    rw [← Int.mul_assoc k1 m2 v]
    rw [Int.mul_comm k1 m2]
    rw [Int.mul_assoc m2 k1 v]
    rw [← Int.mul_assoc m1 m2 (k1 * v)]
  calc z = z * 1 := (Int.mul_one z).symm
    _ = z * (m1 * u + m2 * v) := by rw [hcop]
    _ = z * (m1 * u) + z * (m2 * v) := Int.mul_add z (m1 * u) (m2 * v)
    _ = (m1 * m2) * (k2 * u) + (m1 * m2) * (k1 * v) := by rw [hL, hR]
    _ = (m1 * m2) * (k2 * u + k1 * v) := (Int.mul_add (m1 * m2) (k2 * u) (k1 * v)).symm

private theorem nat_mod_eq_of_int_sub_mul (x r m : Nat) (k : Int)
    (hm : m > 0) (h : (x : Int) - (r : Int) = (m : Int) * k) :
    x % m = r % m := by
  have hm0 : (m : Int) ≠ 0 := by omega
  have hmod : ((x : Int) - (r : Int)) % (m : Int) = 0 := by
    rw [h, Int.mul_emod_right]
  have heq : (x : Int) % (m : Int) = (r : Int) % (m : Int) :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hmod
  omega

private theorem nat_sub_eq_mul_of_mod_eq (x y m : Nat) (h : x % m = y % m) :
    ∃ k : Int, (x : Int) - (y : Int) = (m : Int) * k := by
  have hx : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have hy : m * (y / m) + y % m = y := Nat.div_add_mod y m
  refine ⟨((x / m : Nat) : Int) - ((y / m : Nat) : Int), ?_⟩
  have hxI : (m : Int) * ((x / m : Nat) : Int) + ((x % m : Nat) : Int) = (x : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hx
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hyI : (m : Int) * ((y / m : Nat) : Int) + ((y % m : Nat) : Int) = (y : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hy
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hxy : ((x % m : Nat) : Int) = ((y % m : Nat) : Int) := by rw [h]
  rw [Int.mul_sub]
  omega

private theorem crt_proof (m1 m2 r1 r2 : Nat)
    (hm1 : m1 > 0) (hm2 : m2 > 0) (hcop : Coprime m1 m2) :
    (∃ x : Nat, x < m1 * m2 ∧ x % m1 = r1 % m1 ∧ x % m2 = r2 % m2) ∧
    (∀ x y : Nat, x < m1 * m2 → y < m1 * m2 →
      x % m1 = y % m1 → x % m2 = y % m2 → x = y) := by
  rcases hcop with ⟨u, v, huv⟩
  refine ⟨?_, ?_⟩
  · let M : Int := ((m1 * m2 : Nat) : Int)
    have hMpos : (0 : Int) < M := by
      have : 0 < m1 * m2 := Nat.mul_pos hm1 hm2
      omega
    have hMdef : M = (m1 : Int) * (m2 : Int) := Int.natCast_mul m1 m2
    let z : Int := (r1 : Int) * ((m2 : Int) * v) + (r2 : Int) * ((m1 : Int) * u)
    let xInt : Int := z % M
    have hx0 : 0 ≤ xInt := Int.emod_nonneg z (by omega)
    have hxM : xInt < M := Int.emod_lt_of_pos z hMpos
    let x : Nat := xInt.toNat
    have hxcast : (x : Int) = xInt := Int.toNat_of_nonneg hx0
    have hxlt : x < m1 * m2 := by omega
    let q : Int := z / M
    have hq : xInt = z - M * q := by
      have hd : M * (z / M) + z % M = z := Int.mul_ediv_add_emod z M
      dsimp only [xInt, q]
      omega
    have hm1_eq : x % m1 = r1 % m1 := by
      apply nat_mod_eq_of_int_sub_mul x r1 m1 ((r2 : Int) * u - (r1 : Int) * u - (m2 : Int) * q) hm1
      have hsub : (x : Int) - (r1 : Int) = z - (r1 : Int) - M * q := by rw [hxcast, hq]; omega
      have h1 : (r1 : Int) * ((m2 : Int) * v) - (r1 : Int) = -((m1 : Int) * ((r1 : Int) * u)) := by
        have hmv : (m2 : Int) * v = 1 - (m1 : Int) * u := by omega
        rw [hmv, Int.mul_sub, Int.mul_one]
        have ha : (r1 : Int) * ((m1 : Int) * u) = (m1 : Int) * ((r1 : Int) * u) := by
          rw [← Int.mul_assoc, Int.mul_comm (r1 : Int) (m1 : Int), Int.mul_assoc]
        omega
      have h2 : (r2 : Int) * ((m1 : Int) * u) = (m1 : Int) * ((r2 : Int) * u) := by
        rw [← Int.mul_assoc, Int.mul_comm (r2 : Int) (m1 : Int), Int.mul_assoc]
      have h3 : M * q = (m1 : Int) * ((m2 : Int) * q) := by
        rw [hMdef, Int.mul_assoc]
      rw [hsub]
      dsimp only [z]
      have hre : (r1 : Int) * ((m2 : Int) * v) + (r2 : Int) * ((m1 : Int) * u) - (r1 : Int) - M * q =
          ((r1 : Int) * ((m2 : Int) * v) - (r1 : Int)) + (r2 : Int) * ((m1 : Int) * u) - M * q := by omega
      rw [hre, h1, h2, h3, Int.mul_sub, Int.mul_sub]
      omega
    have hm2_eq : x % m2 = r2 % m2 := by
      apply nat_mod_eq_of_int_sub_mul x r2 m2 ((r1 : Int) * v - (r2 : Int) * v - (m1 : Int) * q) hm2
      have hsub : (x : Int) - (r2 : Int) = z - (r2 : Int) - M * q := by rw [hxcast, hq]; omega
      have h1 : (r2 : Int) * ((m1 : Int) * u) - (r2 : Int) = -((m2 : Int) * ((r2 : Int) * v)) := by
        have hmu : (m1 : Int) * u = 1 - (m2 : Int) * v := by omega
        rw [hmu, Int.mul_sub, Int.mul_one]
        have ha : (r2 : Int) * ((m2 : Int) * v) = (m2 : Int) * ((r2 : Int) * v) := by
          rw [← Int.mul_assoc, Int.mul_comm (r2 : Int) (m2 : Int), Int.mul_assoc]
        omega
      have h2 : (r1 : Int) * ((m2 : Int) * v) = (m2 : Int) * ((r1 : Int) * v) := by
        rw [← Int.mul_assoc, Int.mul_comm (r1 : Int) (m2 : Int), Int.mul_assoc]
      have h3 : M * q = (m2 : Int) * ((m1 : Int) * q) := by
        rw [hMdef, Int.mul_comm (m1 : Int) (m2 : Int), Int.mul_assoc]
      rw [hsub]
      dsimp only [z]
      have hre : (r1 : Int) * ((m2 : Int) * v) + (r2 : Int) * ((m1 : Int) * u) - (r2 : Int) - M * q =
          (r1 : Int) * ((m2 : Int) * v) + ((r2 : Int) * ((m1 : Int) * u) - (r2 : Int)) - M * q := by omega
      rw [hre, h1, h2, h3, Int.mul_sub, Int.mul_sub]
      omega
    exact ⟨x, hxlt, hm1_eq, hm2_eq⟩
  · intro x y hx hy h1 h2
    have hd1 := nat_sub_eq_mul_of_mod_eq x y m1 h1
    have hd2 := nat_sub_eq_mul_of_mod_eq x y m2 h2
    rcases int_dvd_mul_of_coprime (m1 : Int) (m2 : Int) ((x : Int) - (y : Int)) u v huv hd1 hd2 with ⟨q, hq⟩
    have hM : ((m1 * m2 : Nat) : Int) = (m1 : Int) * (m2 : Int) := Int.natCast_mul m1 m2
    rw [← hM] at hq
    have hq0 : q = 0 := by
      have hlt : -((m1 * m2 : Nat) : Int) < (x : Int) - (y : Int) ∧ (x : Int) - (y : Int) < ((m1 * m2 : Nat) : Int) := by
        omega
      rw [hq] at hlt
      by_cases hpos : q ≥ 1
      · have : ((m1 * m2 : Nat) : Int) * 1 ≤ ((m1 * m2 : Nat) : Int) * q :=
          Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      · by_cases hneg : q ≤ -1
        · have : ((m1 * m2 : Nat) : Int) * q ≤ ((m1 * m2 : Nat) : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left hneg (by omega)
          omega
        · omega
    rw [hq0, Int.mul_zero] at hq
    omega

/-! ### Section 3: Pohlig-Hellman Reduction -/

private theorem pohlig_hellman_proof
    (G : GroupData) (g h : G.carrier) (m1 m2 x0 : Nat)
    (hm1 : m1 > 0) (hm2 : m2 > 0) (hcop : Coprime m1 m2)
    (hord : HasExactOrder G g (m1 * m2))
    (hx0 : x0 < m1 * m2) (hh : h = gpow G g x0) :
    (gpow G (gpow G g m2) (x0 % m1) = gpow G h m2 ∧
     gpow G (gpow G g m1) (x0 % m2) = gpow G h m1) ∧
    (∀ y : Nat, y < m1 * m2 →
      gpow G (gpow G g m2) (y % m1) = gpow G h m2 →
      gpow G (gpow G g m1) (y % m2) = gpow G h m1 →
      y = x0) := by
  have hN : gpow G g (m1 * m2) = G.one := hord.2.1
  have h1_calc : ∀ z : Nat, gpow G (gpow G g m2) (z % m1) = gpow G (gpow G g z) m2 := by
    intro z
    rw [gpow_mul, gpow_mul]
    rw [← gpow_mod_order G g (m1 * m2) (m2 * (z % m1)) hN]
    rw [← gpow_mod_order G g (m1 * m2) (z * m2) hN]
    have hdiv : m1 * (z / m1) + z % m1 = z := Nat.div_add_mod z m1
    have hmul : m2 * (z % m1) + (m1 * m2) * (z / m1) = z * m2 := by
      calc m2 * (z % m1) + (m1 * m2) * (z / m1)
          = m2 * (z % m1) + m2 * (m1 * (z / m1)) := by
            rw [Nat.mul_comm m1 m2, Nat.mul_assoc]
        _ = m2 * (z % m1 + m1 * (z / m1)) := (Nat.mul_add m2 _ _).symm
        _ = m2 * z := by rw [Nat.add_comm (z % m1), hdiv]
        _ = z * m2 := Nat.mul_comm m2 z
    rw [← hmul, Nat.add_mul_mod_self_left]
  have h2_calc : ∀ z : Nat, gpow G (gpow G g m1) (z % m2) = gpow G (gpow G g z) m1 := by
    intro z
    rw [gpow_mul, gpow_mul]
    rw [← gpow_mod_order G g (m1 * m2) (m1 * (z % m2)) hN]
    rw [← gpow_mod_order G g (m1 * m2) (z * m1) hN]
    have hdiv : m2 * (z / m2) + z % m2 = z := Nat.div_add_mod z m2
    have hmul : m1 * (z % m2) + (m1 * m2) * (z / m2) = z * m1 := by
      calc m1 * (z % m2) + (m1 * m2) * (z / m2)
          = m1 * (z % m2) + m1 * (m2 * (z / m2)) := by rw [Nat.mul_assoc]
        _ = m1 * (z % m2 + m2 * (z / m2)) := (Nat.mul_add m1 _ _).symm
        _ = m1 * z := by rw [Nat.add_comm (z % m2), hdiv]
        _ = z * m1 := Nat.mul_comm m1 z
    rw [← hmul, Nat.add_mul_mod_self_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hh, h1_calc x0]
  · rw [hh, h2_calc x0]
  · intro y hy hy1 hy2
    have hxm1 : gpow G g (m2 * (y % m1)) = gpow G g (m2 * (x0 % m1)) := by
      rw [← gpow_mul, ← gpow_mul, hy1, hh, h1_calc x0]
    have hxm2 : gpow G g (m1 * (y % m2)) = gpow G g (m1 * (x0 % m2)) := by
      rw [← gpow_mul, ← gpow_mul, hy2, hh, h2_calc x0]
    have hy_lt1 : m2 * (y % m1) < m1 * m2 := by
      rw [Nat.mul_comm m1 m2]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt y hm1) hm2
    have hx_lt1 : m2 * (x0 % m1) < m1 * m2 := by
      rw [Nat.mul_comm m1 m2]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x0 hm1) hm2
    have heq1 : m2 * (y % m1) = m2 * (x0 % m1) := hord.2.2 _ _ hy_lt1 hx_lt1 hxm1
    have hm1_eq : y % m1 = x0 % m1 := Nat.eq_of_mul_eq_mul_left hm2 heq1
    have hy_lt2 : m1 * (y % m2) < m1 * m2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.mod_lt y hm2) hm1
    have hx_lt2 : m1 * (x0 % m2) < m1 * m2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x0 hm2) hm1
    have heq2 : m1 * (y % m2) = m1 * (x0 % m2) := hord.2.2 _ _ hy_lt2 hx_lt2 hxm2
    have hm2_eq : y % m2 = x0 % m2 := Nat.eq_of_mul_eq_mul_left hm1 heq2
    exact (crt_proof m1 m2 x0 x0 hm1 hm2 hcop).2 y x0 hy hx0 hm1_eq hm2_eq

/-! ### Section 4: Cheon Subgroup Projection & Norm-1 Torus -/

private theorem cheon_projection_proof
    (H : GroupData) (ζ : H.carrier) (d m : Nat)
    (hd : d > 0) (hm : m > 0) (hord : HasExactOrder H ζ (d * m)) :
    (∀ k : Nat,
      gpow H (gpow H ζ k) d = gpow H (gpow H ζ d) k ∧
      gpow H (gpow H (gpow H ζ k) d) m = H.one) ∧
    (∀ k1 k2 : Nat,
      gpow H (gpow H ζ d) k1 = gpow H (gpow H ζ d) k2 → k1 % m = k2 % m) ∧
    (∀ k : Nat, ∃ j : Nat, j < d ∧ k % (d * m) = k % m + j * m) := by
  have hN : gpow H ζ (d * m) = H.one := hord.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_⟩
    · rw [gpow_mul, gpow_mul, Nat.mul_comm]
    · rw [gpow_mul, gpow_mul]
      rw [Nat.mul_comm k (d * m), gpow_mul_order H ζ (d * m) k hN]
  · intro k1 k2 heq
    have hred : ∀ k : Nat, gpow H (gpow H ζ d) k = gpow H ζ (d * (k % m)) := by
      intro k
      rw [gpow_mul]
      rw [← gpow_mod_order H ζ (d * m) (d * k) hN]
      rw [← gpow_mod_order H ζ (d * m) (d * (k % m)) hN]
      have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
      have hmul : d * (k % m) + (d * m) * (k / m) = d * k := by
        calc d * (k % m) + (d * m) * (k / m)
            = d * (k % m) + d * (m * (k / m)) := by rw [Nat.mul_assoc]
          _ = d * (k % m + m * (k / m)) := (Nat.mul_add d _ _).symm
          _ = d * k := by rw [Nat.add_comm (k % m), hdiv]
      rw [← hmul, Nat.add_mul_mod_self_left]
    rw [hred k1, hred k2] at heq
    have hlt1 : d * (k1 % m) < d * m := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt k1 hm) hd
    have hlt2 : d * (k2 % m) < d * m := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt k2 hm) hd
    have heqd : d * (k1 % m) = d * (k2 % m) := hord.2.2 _ _ hlt1 hlt2 heq
    exact Nat.eq_of_mul_eq_mul_left hd heqd
  · intro k
    refine ⟨(k % (d * m)) / m, ?_, ?_⟩
    · have hlt : k % (d * m) < m * d := by
        rw [Nat.mul_comm]
        exact Nat.mod_lt k (Nat.mul_pos hm hd)
      exact Nat.div_lt_of_lt_mul hlt
    · have hmod : (k % (d * m)) % m = k % m := Nat.mod_mod_of_dvd k (Nat.dvd_mul_left m d)
      have hdiv : m * ((k % (d * m)) / m) + (k % (d * m)) % m = k % (d * m) :=
        Nat.div_add_mod (k % (d * m)) m
      rw [hmod, Nat.add_comm, Nat.mul_comm m] at hdiv
      exact hdiv.symm

private theorem torus_proj_proof
    (F : GroupData) (α : F.carrier) (p d m : Nat)
    (_hp : p > 1) (hpm : p + 1 = d * m)
    (hord : gpow F α ((p - 1) * (p + 1)) = F.one) :
    gpow F (gpow F α (p - 1)) (p + 1) = F.one ∧
    gpow F (gpow F (gpow F α (p - 1)) d) m = F.one := by
  refine ⟨?_, ?_⟩
  · rw [gpow_mul]
    exact hord
  · rw [gpow_mul, gpow_mul, ← hpm]
    exact hord

/-! ### Section 5: Final Assembly -/

theorem main_proof : type_of% @OMA.S_mo_481769.main :=
  ⟨crt_proof, pohlig_hellman_proof, cheon_projection_proof, torus_proj_proof⟩

end OMA.P_mo_481769

theorem OMA.solution : type_of% @OMA.S_mo_481769.main :=
  OMA.P_mo_481769.main_proof
