import OMAStatements.S_mo_46901

namespace OMA.S_mo_46901

/-! ## Section 1: Elementary Divisibility, Parity & Coprimality Helpers -/

private lemma gcd_pos_of_pos_left {a b : Nat} (ha : 0 < a) : 0 < Nat.gcd a b :=
  Nat.gcd_pos_of_pos_left b ha

private lemma dvd_sub_of_dvd_add_left {k x y : Nat} (hxy : k ∣ x + y) (hx : k ∣ x) :
    k ∣ y :=
  (Nat.dvd_add_right hx).mp hxy

private lemma gcd_eq_of_dvd_add {n x y : Nat} (h : n ∣ x + y) :
    Nat.gcd n x = Nat.gcd n y := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left n x)
    exact dvd_sub_of_dvd_add_left (Nat.dvd_trans (Nat.gcd_dvd_left n x) h) (Nat.gcd_dvd_right n x)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left n y)
    have h' : n ∣ y + x := by rw [Nat.add_comm]; exact h
    exact dvd_sub_of_dvd_add_left (Nat.dvd_trans (Nat.gcd_dvd_left n y) h') (Nat.gcd_dvd_right n y)

private lemma gcd_div_mul_cancel {k a b : Nat} (ha : k ∣ a) (hb : k ∣ b) :
    Nat.gcd (a / k) (b / k) = Nat.gcd a b / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases ha with ⟨a', rfl⟩
    rcases hb with ⟨b', rfl⟩
    rw [Nat.mul_div_cancel_left a' hk, Nat.mul_div_cancel_left b' hk,
      Nat.gcd_mul_left, Nat.mul_div_cancel_left _ hk]

private lemma gcd_mod_two_of_even {n x : Nat} (hn : n % 2 = 0) :
    Nat.gcd n x % 2 = x % 2 := by
  have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  by_cases hx : x % 2 = 0
  · have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
    have h2g : 2 ∣ Nat.gcd n x := Nat.dvd_gcd h2n h2x
    rw [Nat.mod_eq_zero_of_dvd h2g, hx]
  · have hgx : ¬ 2 ∣ Nat.gcd n x := by
      intro h2g
      have h2x : 2 ∣ x := Nat.dvd_trans h2g (Nat.gcd_dvd_right n x)
      exact hx (Nat.mod_eq_zero_of_dvd h2x)
    omega

private lemma gcd_mod_two_of_odd {n x : Nat} (hn : n % 2 = 1) :
    Nat.gcd n x % 2 = 1 := by
  have hng : ¬ 2 ∣ Nat.gcd n x := by
    intro h2g
    have h2n : 2 ∣ n := Nat.dvd_trans h2g (Nat.gcd_dvd_left n x)
    have := Nat.mod_eq_zero_of_dvd h2n
    omega
  omega

private lemma sum_le_prod_add_one {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x + y ≤ x * y + 1 := by
  have h : (x - 1) * (y - 1) ≥ 0 := Nat.zero_le _
  rcases Nat.exists_eq_add_of_le hx with ⟨x', rfl⟩
  rcases Nat.exists_eq_add_of_le hy with ⟨y', rfl⟩
  have : 1 + x' + (1 + y') ≤ (1 + x') * (1 + y') + 1 := by
    have hm : (1 + x') * (1 + y') = 1 + x' + y' + x' * y' := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega
  exact this

private lemma three_sum_le_prod_add_two {u v w : Nat} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    u + v + w ≤ u * v * w + 2 := by
  have h1 : u + v ≤ u * v + 1 := sum_le_prod_add_one hu hv
  have huv : 1 ≤ u * v := Nat.mul_pos hu hv
  have h2 : u * v + w ≤ u * v * w + 1 := sum_le_prod_add_one huv hw
  omega

private lemma three_point_rh {N1 A1 B1 D1 : Nat} (hN1 : 0 < N1)
    (hsum : N1 ∣ A1 + B1 + D1) (hcop : Nat.gcd (Nat.gcd N1 A1) B1 = 1) :
    Nat.gcd N1 A1 + Nat.gcd N1 B1 + Nat.gcd N1 D1 ≤ N1 + 2 ∧
      2 ∣ (N1 + 2 - (Nat.gcd N1 A1 + Nat.gcd N1 B1 + Nat.gcd N1 D1)) := by
  set u := Nat.gcd N1 A1
  set v := Nat.gcd N1 B1
  set w := Nat.gcd N1 D1
  have hu : 0 < u := gcd_pos_of_pos_left hN1
  have hv : 0 < v := gcd_pos_of_pos_left hN1
  have hw : 0 < w := gcd_pos_of_pos_left hN1
  have huv_cop : Nat.Coprime u v := by
    change Nat.gcd u v = 1
    apply Nat.eq_one_of_dvd_one
    rw [← hcop]
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left u v
    · exact Nat.dvd_trans (Nat.gcd_dvd_right u v) (Nat.gcd_dvd_right N1 B1)
  have huw_cop : Nat.Coprime u w := by
    change Nat.gcd u w = 1
    apply Nat.eq_one_of_dvd_one
    rw [← hcop]
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left u w
    · have hdN : Nat.gcd u w ∣ N1 :=
        Nat.dvd_trans (Nat.gcd_dvd_left u w) (Nat.gcd_dvd_left N1 A1)
      have hdA : Nat.gcd u w ∣ A1 :=
        Nat.dvd_trans (Nat.gcd_dvd_left u w) (Nat.gcd_dvd_right N1 A1)
      have hdD : Nat.gcd u w ∣ D1 :=
        Nat.dvd_trans (Nat.gcd_dvd_right u w) (Nat.gcd_dvd_right N1 D1)
      have hsum' : Nat.gcd u w ∣ (A1 + D1) + B1 := by
        have : (A1 + D1) + B1 = A1 + B1 + D1 := by omega
        rw [this]
        exact Nat.dvd_trans hdN hsum
      exact dvd_sub_of_dvd_add_left hsum' (Nat.dvd_add hdA hdD)
  have hvw_cop : Nat.Coprime v w := by
    change Nat.gcd v w = 1
    apply Nat.eq_one_of_dvd_one
    rw [← hcop]
    apply Nat.dvd_gcd
    · apply Nat.dvd_gcd
      · exact Nat.dvd_trans (Nat.gcd_dvd_left v w) (Nat.gcd_dvd_left N1 B1)
      · have hdN : Nat.gcd v w ∣ N1 :=
          Nat.dvd_trans (Nat.gcd_dvd_left v w) (Nat.gcd_dvd_left N1 B1)
        have hdB : Nat.gcd v w ∣ B1 :=
          Nat.dvd_trans (Nat.gcd_dvd_left v w) (Nat.gcd_dvd_right N1 B1)
        have hdD : Nat.gcd v w ∣ D1 :=
          Nat.dvd_trans (Nat.gcd_dvd_right v w) (Nat.gcd_dvd_right N1 D1)
        have hsum' : Nat.gcd v w ∣ (B1 + D1) + A1 := by
          have : (B1 + D1) + A1 = A1 + B1 + D1 := by omega
          rw [this]
          exact Nat.dvd_trans hdN hsum
        exact dvd_sub_of_dvd_add_left hsum' (Nat.dvd_add hdB hdD)
    · exact Nat.dvd_trans (Nat.gcd_dvd_left v w) (Nat.gcd_dvd_right N1 B1)
  have huv_dvd : u * v ∣ N1 :=
    huv_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left N1 A1) (Nat.gcd_dvd_left N1 B1)
  have huvw_cop : Nat.Coprime (u * v) w := huw_cop.mul_left hvw_cop
  have huvw_dvd : u * v * w ∣ N1 :=
    huvw_cop.mul_dvd_of_dvd_of_dvd huv_dvd (Nat.gcd_dvd_left N1 D1)
  have huvw_le : u * v * w ≤ N1 := Nat.le_of_dvd hN1 huvw_dvd
  have hle : u + v + w ≤ N1 + 2 := by
    have := three_sum_le_prod_add_two hu hv hw
    omega
  refine ⟨hle, ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  by_cases hNpar : N1 % 2 = 0
  · have hu2 : u % 2 = A1 % 2 := gcd_mod_two_of_even hNpar
    have hv2 : v % 2 = B1 % 2 := gcd_mod_two_of_even hNpar
    have hw2 : w % 2 = D1 % 2 := gcd_mod_two_of_even hNpar
    have h2sum : (A1 + B1 + D1) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hNpar) hsum)
    omega
  · have hN1odd : N1 % 2 = 1 := by omega
    have hu2 : u % 2 = 1 := gcd_mod_two_of_odd hN1odd
    have hv2 : v % 2 = 1 := gcd_mod_two_of_odd hN1odd
    have hw2 : w % 2 = 1 := gcd_mod_two_of_odd hN1odd
    omega

/-! ## Section 2: Component Counts, Divisibilities & Dual-Graph Connectedness -/

private lemma N_pos (C : CyclicCover4) : 0 < C.N := by
  have := C.hN
  omega

private lemma outerCompCount_pos (C : CyclicCover4) : 0 < outerCompCount C :=
  gcd_pos_of_pos_left (gcd_pos_of_pos_left (N_pos C))

private lemma bubbleCompCount_pos (C : CyclicCover4) : 0 < bubbleCompCount C :=
  gcd_pos_of_pos_left (gcd_pos_of_pos_left (N_pos C))

private lemma nodeCount_pos (C : CyclicCover4) : 0 < nodeCount C :=
  gcd_pos_of_pos_left (N_pos C)

private lemma outerCompCount_dvd_nodeCount (C : CyclicCover4) :
    outerCompCount C ∣ nodeCount C :=
  Nat.gcd_dvd_left (Nat.gcd C.N (C.a + C.c)) C.b

private lemma outerCompCount_dvd_N (C : CyclicCover4) :
    outerCompCount C ∣ C.N :=
  Nat.dvd_trans (outerCompCount_dvd_nodeCount C) (Nat.gcd_dvd_left C.N (C.a + C.c))

private lemma outerCompCount_dvd_ac (C : CyclicCover4) :
    outerCompCount C ∣ C.a + C.c :=
  Nat.dvd_trans (outerCompCount_dvd_nodeCount C) (Nat.gcd_dvd_right C.N (C.a + C.c))

private lemma outerCompCount_dvd_b (C : CyclicCover4) :
    outerCompCount C ∣ C.b :=
  Nat.gcd_dvd_right (Nat.gcd C.N (C.a + C.c)) C.b

private lemma outerCompCount_dvd_d (C : CyclicCover4) :
    outerCompCount C ∣ C.d := by
  have hsum : outerCompCount C ∣ ((C.a + C.c) + C.b) + C.d := by
    have : ((C.a + C.c) + C.b) + C.d = C.a + C.b + C.c + C.d := by omega
    rw [this]
    exact Nat.dvd_trans (outerCompCount_dvd_N C) C.hsum
  exact dvd_sub_of_dvd_add_left hsum
    (Nat.dvd_add (outerCompCount_dvd_ac C) (outerCompCount_dvd_b C))

private lemma outerCompCount_dvd_gcd_b (C : CyclicCover4) :
    outerCompCount C ∣ Nat.gcd C.N C.b :=
  Nat.dvd_gcd (outerCompCount_dvd_N C) (outerCompCount_dvd_b C)

private lemma outerCompCount_dvd_gcd_d (C : CyclicCover4) :
    outerCompCount C ∣ Nat.gcd C.N C.d :=
  Nat.dvd_gcd (outerCompCount_dvd_N C) (outerCompCount_dvd_d C)

private lemma bubbleCompCount_dvd_N (C : CyclicCover4) :
    bubbleCompCount C ∣ C.N :=
  Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd C.N C.a) C.c) (Nat.gcd_dvd_left C.N C.a)

private lemma bubbleCompCount_dvd_a (C : CyclicCover4) :
    bubbleCompCount C ∣ C.a :=
  Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd C.N C.a) C.c) (Nat.gcd_dvd_right C.N C.a)

private lemma bubbleCompCount_dvd_c (C : CyclicCover4) :
    bubbleCompCount C ∣ C.c :=
  Nat.gcd_dvd_right (Nat.gcd C.N C.a) C.c

private lemma bubbleCompCount_dvd_bd (C : CyclicCover4) :
    bubbleCompCount C ∣ C.b + C.d := by
  have hsum : bubbleCompCount C ∣ (C.a + C.c) + (C.b + C.d) := by
    have : (C.a + C.c) + (C.b + C.d) = C.a + C.b + C.c + C.d := by omega
    rw [this]
    exact Nat.dvd_trans (bubbleCompCount_dvd_N C) C.hsum
  exact dvd_sub_of_dvd_add_left hsum
    (Nat.dvd_add (bubbleCompCount_dvd_a C) (bubbleCompCount_dvd_c C))

private lemma bubbleCompCount_dvd_nodeCount (C : CyclicCover4) :
    bubbleCompCount C ∣ nodeCount C :=
  Nat.dvd_gcd (bubbleCompCount_dvd_N C)
    (Nat.dvd_add (bubbleCompCount_dvd_a C) (bubbleCompCount_dvd_c C))

private lemma bubbleCompCount_dvd_gcd_a (C : CyclicCover4) :
    bubbleCompCount C ∣ Nat.gcd C.N C.a :=
  Nat.dvd_gcd (bubbleCompCount_dvd_N C) (bubbleCompCount_dvd_a C)

private lemma bubbleCompCount_dvd_gcd_c (C : CyclicCover4) :
    bubbleCompCount C ∣ Nat.gcd C.N C.c :=
  Nat.dvd_gcd (bubbleCompCount_dvd_N C) (bubbleCompCount_dvd_c C)

private lemma gcd_outer_bubble_eq_one (C : CyclicCover4) :
    Nat.gcd (outerCompCount C) (bubbleCompCount C) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← C.hconn]
  apply Nat.dvd_gcd
  · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (Nat.gcd C.N C.a) C.c)
  · apply Nat.dvd_gcd
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (outerCompCount_dvd_b C)
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (bubbleCompCount_dvd_c C)

private lemma mul_outer_bubble_dvd_nodeCount (C : CyclicCover4) :
    outerCompCount C * bubbleCompCount C ∣ nodeCount C := by
  have hcop : Nat.Coprime (outerCompCount C) (bubbleCompCount C) :=
    gcd_outer_bubble_eq_one C
  exact hcop.mul_dvd_of_dvd_of_dvd (outerCompCount_dvd_nodeCount C)
    (bubbleCompCount_dvd_nodeCount C)

private lemma bezout_nat : ∀ a b : Nat,
    ∃ u v : Int, (Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · refine ⟨0, 1, ?_⟩
      simp
    · have hlt : b % a < a := Nat.mod_lt b ha
      rcases ih (b % a) hlt a with ⟨u', v', huv⟩
      refine ⟨v' - ((b / a : Nat) : Int) * u', u', ?_⟩
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      rw [hgcd, huv]
      have hdiv : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
        have hnat := Nat.div_add_mod b a
        have hcast : ((a * (b / a) + b % a : Nat) : Int) = (b : Int) := congrArg _ hnat
        rw [Int.natCast_add, Int.natCast_mul] at hcast
        omega
      have hrem : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by omega
      rw [hrem, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega

private lemma crt_bipartite {k1 k2 m i j : Nat} (hk1 : 0 < k1) (hk2 : 0 < k2) (hm : 0 < m)
    (hcop : Nat.gcd k1 k2 = 1) (hdvd : k1 * k2 ∣ m) (hi : i < k1) (hj : j < k2) :
    ∃ e : Nat, e < m ∧ e % k1 = i ∧ e % k2 = j := by
  rcases bezout_nat k1 k2 with ⟨u, v, huv⟩
  rw [hcop] at huv
  set M : Int := (k1 : Int) * (k2 : Int)
  have hMpos : 0 < M := Int.mul_pos (Int.natCast_pos.mpr hk1) (Int.natCast_pos.mpr hk2)
  set x : Int := (i : Int) + (k1 : Int) * (u * ((j : Int) - (i : Int)))
  set r : Int := x % M
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x (Int.ne_of_gt hMpos)
  have hr_lt : r < M := Int.emod_lt_of_pos x hMpos
  set e : Nat := r.toNat
  have he_cast : (e : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hMle : k1 * k2 ≤ m := Nat.le_of_dvd hm hdvd
  have he_lt_M : e < k1 * k2 := by
    have : (e : Int) < ((k1 * k2 : Nat) : Int) := by
      rw [he_cast, Int.natCast_mul]
      exact hr_lt
    exact Int.ofNat_lt.mp this
  have he_lt_m : e < m := Nat.lt_of_lt_of_le he_lt_M hMle
  have hM_dvd_xr : M ∣ (x - r) := by
    refine ⟨x / M, ?_⟩
    have hdiv := Int.mul_ediv_add_emod x M
    omega
  have hk1_dvd_xr : (k1 : Int) ∣ (x - r) :=
    Int.dvd_trans ⟨(k2 : Int), rfl⟩ hM_dvd_xr
  have hk2_dvd_xr : (k2 : Int) ∣ (x - r) :=
    Int.dvd_trans ⟨(k1 : Int), Int.mul_comm (k1 : Int) (k2 : Int)⟩ hM_dvd_xr
  have he_mod1 : e % k1 = i := by
    have hx_mod : (k1 : Int) ∣ (x - (i : Int)) := by
      refine ⟨u * ((j : Int) - (i : Int)), ?_⟩
      dsimp only [x]
      omega
    have hr_sub : (k1 : Int) ∣ ((e : Int) - (i : Int)) := by
      rw [he_cast]
      have : r - (i : Int) = (x - (i : Int)) - (x - r) := by omega
      rw [this]
      exact Int.dvd_sub hx_mod hk1_dvd_xr
    rcases hr_sub with ⟨q, hq⟩
    have hmod_int : (e : Int) % (k1 : Int) = (i : Int) % (k1 : Int) := by
      have : (e : Int) = (i : Int) + (k1 : Int) * q := by omega
      rw [this, Int.add_mul_emod_self_left]
    have h1 : ((e % k1 : Nat) : Int) = ((i % k1 : Nat) : Int) := by
      simpa only [Int.natCast_emod] using hmod_int
    have h2 : e % k1 = i % k1 := Int.ofNat.inj h1
    rw [h2, Nat.mod_eq_of_lt hi]
  have he_mod2 : e % k2 = j := by
    have hx_mod : (k2 : Int) ∣ (x - (j : Int)) := by
      refine ⟨-(v * ((j : Int) - (i : Int))), ?_⟩
      dsimp only [x]
      have hmul : (k1 : Int) * (u * ((j : Int) - (i : Int))) =
          ((k1 : Int) * u) * ((j : Int) - (i : Int)) := by
        rw [Int.mul_assoc]
      have hmul2 : (k2 : Int) * -(v * ((j : Int) - (i : Int))) =
          -((k2 : Int) * v) * ((j : Int) - (i : Int)) := by
        rw [Int.mul_neg, Int.neg_mul, Int.mul_assoc]
      rw [hmul, hmul2]
      have h1 : (k1 : Int) * u = 1 - (k2 : Int) * v := by omega
      rw [h1, Int.sub_mul, Int.one_mul, Int.neg_mul]
      omega
    have hr_sub : (k2 : Int) ∣ ((e : Int) - (j : Int)) := by
      rw [he_cast]
      have : r - (j : Int) = (x - (j : Int)) - (x - r) := by omega
      rw [this]
      exact Int.dvd_sub hx_mod hk2_dvd_xr
    rcases hr_sub with ⟨q, hq⟩
    have hmod_int : (e : Int) % (k2 : Int) = (j : Int) % (k2 : Int) := by
      have : (e : Int) = (j : Int) + (k2 : Int) * q := by omega
      rw [this, Int.add_mul_emod_self_left]
    have h1 : ((e % k2 : Nat) : Int) = ((j % k2 : Nat) : Int) := by
      simpa only [Int.natCast_emod] using hmod_int
    have h2 : e % k2 = j % k2 := Int.ofNat.inj h1
    rw [h2, Nat.mod_eq_of_lt hj]
  exact ⟨e, he_lt_m, he_mod1, he_mod2⟩

private lemma dualGraphBipartiteConnected_proof (C : CyclicCover4) :
    dualGraphBipartiteConnected C := by
  refine ⟨outerCompCount_pos C, bubbleCompCount_pos C, nodeCount_pos C, ?_⟩
  intro i j hi hj
  exact crt_bipartite (outerCompCount_pos C) (bubbleCompCount_pos C) (nodeCount_pos C)
    (gcd_outer_bubble_eq_one C) (mul_outer_bubble_dvd_nodeCount C) hi hj

/-! ## Section 3: Component Riemann-Hurwitz & Arithmetic Genus Conservation -/

private lemma outerDeg_pos (C : CyclicCover4) : 0 < outerDeg C := by
  unfold outerDeg
  exact Nat.div_pos (Nat.le_of_dvd (N_pos C) (outerCompCount_dvd_N C)) (outerCompCount_pos C)

private lemma bubbleDeg_pos (C : CyclicCover4) : 0 < bubbleDeg C := by
  unfold bubbleDeg
  exact Nat.div_pos (Nat.le_of_dvd (N_pos C) (bubbleCompCount_dvd_N C)) (bubbleCompCount_pos C)

private lemma outer_rh (C : CyclicCover4) :
    outerMarkedSpecial C ≤ outerDeg C + 2 ∧
      2 ∣ (outerDeg C + 2 - outerMarkedSpecial C) := by
  set k1 := outerCompCount C
  have hk1 : 0 < k1 := outerCompCount_pos C
  have hdN : k1 ∣ C.N := outerCompCount_dvd_N C
  have hdac : k1 ∣ C.a + C.c := outerCompCount_dvd_ac C
  have hdb : k1 ∣ C.b := outerCompCount_dvd_b C
  have hdd : k1 ∣ C.d := outerCompCount_dvd_d C
  have hsum1 : outerDeg C ∣ (C.a + C.c) / k1 + C.b / k1 + C.d / k1 := by
    rcases C.hsum with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : k1 * ((C.a + C.c) / k1 + C.b / k1 + C.d / k1) = k1 * (outerDeg C * q) := by
      unfold outerDeg
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' hdac, Nat.mul_div_cancel' hdb,
        Nat.mul_div_cancel' hdd, ← Nat.mul_assoc, Nat.mul_div_cancel' hdN]
      omega
    exact Nat.eq_of_mul_eq_mul_left hk1 hmul
  have hcop1 : Nat.gcd (Nat.gcd (outerDeg C) ((C.a + C.c) / k1)) (C.b / k1) = 1 := by
    unfold outerDeg
    have hdac_g : k1 ∣ Nat.gcd C.N (C.a + C.c) := outerCompCount_dvd_nodeCount C
    rw [gcd_div_mul_cancel hdN hdac, gcd_div_mul_cancel hdac_g hdb]
    exact Nat.div_self hk1
  have hrh := three_point_rh (outerDeg_pos C) hsum1 hcop1
  have hspec : outerMarkedSpecial C =
      Nat.gcd (outerDeg C) ((C.a + C.c) / k1) +
        Nat.gcd (outerDeg C) (C.b / k1) +
        Nat.gcd (outerDeg C) (C.d / k1) := by
    unfold outerMarkedSpecial outerDeg nodeCount
    rw [gcd_div_mul_cancel hdN hdac, gcd_div_mul_cancel hdN hdb, gcd_div_mul_cancel hdN hdd]
  rw [hspec]
  exact hrh

private lemma bubble_rh (C : CyclicCover4) :
    bubbleMarkedSpecial C ≤ bubbleDeg C + 2 ∧
      2 ∣ (bubbleDeg C + 2 - bubbleMarkedSpecial C) := by
  set k2 := bubbleCompCount C
  have hk2 : 0 < k2 := bubbleCompCount_pos C
  have hdN : k2 ∣ C.N := bubbleCompCount_dvd_N C
  have hda : k2 ∣ C.a := bubbleCompCount_dvd_a C
  have hdc : k2 ∣ C.c := bubbleCompCount_dvd_c C
  have hdbd : k2 ∣ C.b + C.d := bubbleCompCount_dvd_bd C
  have hsum2 : bubbleDeg C ∣ C.a / k2 + C.c / k2 + (C.b + C.d) / k2 := by
    rcases C.hsum with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : k2 * (C.a / k2 + C.c / k2 + (C.b + C.d) / k2) = k2 * (bubbleDeg C * q) := by
      unfold bubbleDeg
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdc,
        Nat.mul_div_cancel' hdbd, ← Nat.mul_assoc, Nat.mul_div_cancel' hdN]
      omega
    exact Nat.eq_of_mul_eq_mul_left hk2 hmul
  have hcop2 : Nat.gcd (Nat.gcd (bubbleDeg C) (C.a / k2)) (C.c / k2) = 1 := by
    unfold bubbleDeg
    have hda_g : k2 ∣ Nat.gcd C.N C.a := Nat.gcd_dvd_left (Nat.gcd C.N C.a) C.c
    rw [gcd_div_mul_cancel hdN hda, gcd_div_mul_cancel hda_g hdc]
    exact Nat.div_self hk2
  have hrh := three_point_rh (bubbleDeg_pos C) hsum2 hcop2
  have hgcd_bd : Nat.gcd C.N (C.b + C.d) = nodeCount C := by
    unfold nodeCount
    have h : C.N ∣ (C.b + C.d) + (C.a + C.c) := by
      have : (C.b + C.d) + (C.a + C.c) = C.a + C.b + C.c + C.d := by omega
      rw [this]
      exact C.hsum
    exact gcd_eq_of_dvd_add h
  have hspec : bubbleMarkedSpecial C =
      Nat.gcd (bubbleDeg C) (C.a / k2) +
        Nat.gcd (bubbleDeg C) (C.c / k2) +
        Nat.gcd (bubbleDeg C) ((C.b + C.d) / k2) := by
    unfold bubbleMarkedSpecial bubbleDeg
    rw [gcd_div_mul_cancel hdN hda, gcd_div_mul_cancel hdN hdc, gcd_div_mul_cancel hdN hdbd,
      hgcd_bd]
    change nodeCount C / k2 + Nat.gcd C.N C.a / k2 + Nat.gcd C.N C.c / k2 =
      Nat.gcd C.N C.a / k2 + Nat.gcd C.N C.c / k2 + nodeCount C / k2
    omega
  rw [hspec]
  exact hrh

private lemma outer_marked_euler (C : CyclicCover4) :
    dmEulerChar (outerCompGenus C) (outerMarkedSpecial C) = (outerDeg C : Int) := by
  have ⟨hle, hdvd⟩ := outer_rh C
  unfold dmEulerChar outerCompGenus
  have h2 : 2 * ((outerDeg C + 2 - outerMarkedSpecial C) / 2) =
      outerDeg C + 2 - outerMarkedSpecial C := Nat.mul_div_cancel' hdvd
  omega

private lemma bubble_marked_euler (C : CyclicCover4) :
    dmEulerChar (bubbleCompGenus C) (bubbleMarkedSpecial C) = (bubbleDeg C : Int) := by
  have ⟨hle, hdvd⟩ := bubble_rh C
  unfold dmEulerChar bubbleCompGenus
  have h2 : 2 * ((bubbleDeg C + 2 - bubbleMarkedSpecial C) / 2) =
      bubbleDeg C + 2 - bubbleMarkedSpecial C := Nat.mul_div_cancel' hdvd
  omega

private lemma two_mul_arithmeticGenus_sub_two (C : CyclicCover4) :
    2 * arithmeticGenus C - 2 = 2 * (C.N : Int) - (smoothMarkedCount C : Int) := by
  have hout := outer_marked_euler C
  have hbub := bubble_marked_euler C
  unfold dmEulerChar at hout hbub
  have hk1_N : outerCompCount C * outerDeg C = C.N :=
    Nat.mul_div_cancel' (outerCompCount_dvd_N C)
  have hk1_spec : outerCompCount C * outerMarkedSpecial C =
      nodeCount C + Nat.gcd C.N C.b + Nat.gcd C.N C.d := by
    unfold outerMarkedSpecial
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' (outerCompCount_dvd_nodeCount C),
      Nat.mul_div_cancel' (outerCompCount_dvd_gcd_b C),
      Nat.mul_div_cancel' (outerCompCount_dvd_gcd_d C)]
  have hk2_N : bubbleCompCount C * bubbleDeg C = C.N :=
    Nat.mul_div_cancel' (bubbleCompCount_dvd_N C)
  have hk2_spec : bubbleCompCount C * bubbleMarkedSpecial C =
      nodeCount C + Nat.gcd C.N C.a + Nat.gcd C.N C.c := by
    unfold bubbleMarkedSpecial
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' (bubbleCompCount_dvd_nodeCount C),
      Nat.mul_div_cancel' (bubbleCompCount_dvd_gcd_a C),
      Nat.mul_div_cancel' (bubbleCompCount_dvd_gcd_c C)]
  have h1 : (outerCompCount C : Int) * (2 * (outerCompGenus C : Int) - 2 + (outerMarkedSpecial C : Int)) =
      (outerCompCount C : Int) * (outerDeg C : Int) := congrArg _ hout
  have h2 : (bubbleCompCount C : Int) * (2 * (bubbleCompGenus C : Int) - 2 + (bubbleMarkedSpecial C : Int)) =
      (bubbleCompCount C : Int) * (bubbleDeg C : Int) := congrArg _ hbub
  have h1' : 2 * ((outerCompCount C : Int) * (outerCompGenus C : Int)) -
      2 * (outerCompCount C : Int) + ((outerCompCount C * outerMarkedSpecial C : Nat) : Int) =
      ((outerCompCount C * outerDeg C : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]
    rw [Int.mul_add, Int.mul_sub] at h1
    have ha : (outerCompCount C : Int) * (2 * (outerCompGenus C : Int)) =
        2 * ((outerCompCount C : Int) * (outerCompGenus C : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (outerCompCount C : Int) 2, Int.mul_assoc]
    have hb : (outerCompCount C : Int) * 2 = 2 * (outerCompCount C : Int) := Int.mul_comm _ _
    omega
  have h2' : 2 * ((bubbleCompCount C : Int) * (bubbleCompGenus C : Int)) -
      2 * (bubbleCompCount C : Int) + ((bubbleCompCount C * bubbleMarkedSpecial C : Nat) : Int) =
      ((bubbleCompCount C * bubbleDeg C : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]
    rw [Int.mul_add, Int.mul_sub] at h2
    have ha : (bubbleCompCount C : Int) * (2 * (bubbleCompGenus C : Int)) =
        2 * ((bubbleCompCount C : Int) * (bubbleCompGenus C : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (bubbleCompCount C : Int) 2, Int.mul_assoc]
    have hb : (bubbleCompCount C : Int) * 2 = 2 * (bubbleCompCount C : Int) := Int.mul_comm _ _
    omega
  rw [hk1_spec, hk1_N] at h1'
  rw [hk2_spec, hk2_N] at h2'
  unfold arithmeticGenus smoothMarkedCount
  push_cast at h1' h2' ⊢
  omega

private lemma arithmeticGenus_nonneg (C : CyclicCover4) : 0 ≤ arithmeticGenus C := by
  have hk1 : 1 ≤ outerCompCount C := outerCompCount_pos C
  have hk2 : 1 ≤ bubbleCompCount C := bubbleCompCount_pos C
  have hm : outerCompCount C * bubbleCompCount C ≤ nodeCount C :=
    Nat.le_of_dvd (nodeCount_pos C) (mul_outer_bubble_dvd_nodeCount C)
  have hsum : outerCompCount C + bubbleCompCount C ≤ nodeCount C + 1 := by
    have := sum_le_prod_add_one hk1 hk2
    omega
  unfold arithmeticGenus
  have h1 : (0 : Int) ≤ (outerCompCount C : Int) * (outerCompGenus C : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h2 : (0 : Int) ≤ (bubbleCompCount C : Int) * (bubbleCompGenus C : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

private lemma smooth_rh_and_conservation (C : CyclicCover4) :
    smoothMarkedCount C ≤ 2 * C.N + 2 ∧
      2 ∣ (2 * C.N + 2 - smoothMarkedCount C) ∧
      arithmeticGenus C = (smoothGenus C : Int) ∧
      dmEulerChar (smoothGenus C) (smoothMarkedCount C) = 2 * (C.N : Int) := by
  have hpa := two_mul_arithmeticGenus_sub_two C
  have hnn := arithmeticGenus_nonneg C
  have hle : smoothMarkedCount C ≤ 2 * C.N + 2 := by omega
  have hpa_nat : (2 * arithmeticGenus C).toNat = 2 * C.N + 2 - smoothMarkedCount C := by omega
  have hdvd : 2 ∣ (2 * C.N + 2 - smoothMarkedCount C) := by
    refine ⟨(arithmeticGenus C).toNat, ?_⟩
    omega
  have hcons : arithmeticGenus C = (smoothGenus C : Int) := by
    unfold smoothGenus
    omega
  have heuler : dmEulerChar (smoothGenus C) (smoothMarkedCount C) = 2 * (C.N : Int) := by
    unfold dmEulerChar
    omega
  exact ⟨hle, hdvd, hcons, heuler⟩

/-! ## Section 4: Unmarked Stability Criteria & Contrasting Examples -/

private lemma unmarked_criteria (C : CyclicCover4) :
    (0 < dmEulerChar (outerCompGenus C) (outerUnmarkedSpecial C) ↔
      Nat.gcd C.N C.b + Nat.gcd C.N C.d < C.N) ∧
    (0 < dmEulerChar (bubbleCompGenus C) (bubbleUnmarkedSpecial C) ↔
      Nat.gcd C.N C.a + Nat.gcd C.N C.c < C.N) := by
  constructor
  · have hout := outer_marked_euler C
    have hk1 : 0 < outerCompCount C := outerCompCount_pos C
    have hk1_N : outerCompCount C * outerDeg C = C.N :=
      Nat.mul_div_cancel' (outerCompCount_dvd_N C)
    have hk1_b : outerCompCount C * (Nat.gcd C.N C.b / outerCompCount C) = Nat.gcd C.N C.b :=
      Nat.mul_div_cancel' (outerCompCount_dvd_gcd_b C)
    have hk1_d : outerCompCount C * (Nat.gcd C.N C.d / outerCompCount C) = Nat.gcd C.N C.d :=
      Nat.mul_div_cancel' (outerCompCount_dvd_gcd_d C)
    have hval : dmEulerChar (outerCompGenus C) (outerUnmarkedSpecial C) =
        (outerDeg C : Int) - (Nat.gcd C.N C.b / outerCompCount C : Nat) -
          (Nat.gcd C.N C.d / outerCompCount C : Nat) := by
      unfold dmEulerChar outerMarkedSpecial at hout
      unfold dmEulerChar outerUnmarkedSpecial
      push_cast at hout ⊢
      omega
    rw [hval]
    constructor
    · intro hpos
      have hlt : Nat.gcd C.N C.b / outerCompCount C + Nat.gcd C.N C.d / outerCompCount C <
          outerDeg C := by omega
      have hmul := Nat.mul_lt_mul_of_pos_left hlt hk1
      rw [Nat.mul_add, hk1_b, hk1_d, hk1_N] at hmul
      exact hmul
    · intro hlt
      have hmul : outerCompCount C *
          (Nat.gcd C.N C.b / outerCompCount C + Nat.gcd C.N C.d / outerCompCount C) <
          outerCompCount C * outerDeg C := by
        rw [Nat.mul_add, hk1_b, hk1_d, hk1_N]
        exact hlt
      have hdiv := Nat.lt_of_mul_lt_mul_left hmul
      omega
  · have hbub := bubble_marked_euler C
    have hk2 : 0 < bubbleCompCount C := bubbleCompCount_pos C
    have hk2_N : bubbleCompCount C * bubbleDeg C = C.N :=
      Nat.mul_div_cancel' (bubbleCompCount_dvd_N C)
    have hk2_a : bubbleCompCount C * (Nat.gcd C.N C.a / bubbleCompCount C) = Nat.gcd C.N C.a :=
      Nat.mul_div_cancel' (bubbleCompCount_dvd_gcd_a C)
    have hk2_c : bubbleCompCount C * (Nat.gcd C.N C.c / bubbleCompCount C) = Nat.gcd C.N C.c :=
      Nat.mul_div_cancel' (bubbleCompCount_dvd_gcd_c C)
    have hval : dmEulerChar (bubbleCompGenus C) (bubbleUnmarkedSpecial C) =
        (bubbleDeg C : Int) - (Nat.gcd C.N C.a / bubbleCompCount C : Nat) -
          (Nat.gcd C.N C.c / bubbleCompCount C : Nat) := by
      unfold dmEulerChar bubbleMarkedSpecial at hbub
      unfold dmEulerChar bubbleUnmarkedSpecial
      push_cast at hbub ⊢
      omega
    rw [hval]
    constructor
    · intro hpos
      have hlt : Nat.gcd C.N C.a / bubbleCompCount C + Nat.gcd C.N C.c / bubbleCompCount C <
          bubbleDeg C := by omega
      have hmul := Nat.mul_lt_mul_of_pos_left hlt hk2
      rw [Nat.mul_add, hk2_a, hk2_c, hk2_N] at hmul
      exact hmul
    · intro hlt
      have hmul : bubbleCompCount C *
          (Nat.gcd C.N C.a / bubbleCompCount C + Nat.gcd C.N C.c / bubbleCompCount C) <
          bubbleCompCount C * bubbleDeg C := by
        rw [Nat.mul_add, hk2_a, hk2_c, hk2_N]
        exact hlt
      have hdiv := Nat.lt_of_mul_lt_mul_left hmul
      omega

private def witness5 : CyclicCover4 where
  N := 5
  a := 1
  b := 1
  c := 1
  d := 2
  hN := by decide
  ha := by decide
  hb := by decide
  hc := by decide
  hd := by decide
  hsum := ⟨1, by decide⟩
  hconn := by decide

private def witness4 : CyclicCover4 where
  N := 4
  a := 2
  b := 1
  c := 2
  d := 3
  hN := by decide
  ha := by decide
  hb := by decide
  hc := by decide
  hd := by decide
  hsum := ⟨2, by decide⟩
  hconn := by decide

end OMA.S_mo_46901

theorem OMA.solution : type_of% @OMA.S_mo_46901.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Smooth fiber Riemann-Hurwitz & marked stability
    intro C
    have ⟨hle, hdvd, _, heuler⟩ := OMA.S_mo_46901.smooth_rh_and_conservation C
    have hNpos : 0 < C.N := OMA.S_mo_46901.N_pos C
    refine ⟨hle, hdvd, heuler, ?_⟩
    omega
  · -- Part 2: Admissible cover degeneration & arithmetic genus conservation
    intro C
    have ⟨hle1, hdvd1⟩ := OMA.S_mo_46901.outer_rh C
    have ⟨hle2, hdvd2⟩ := OMA.S_mo_46901.bubble_rh C
    have ⟨_, _, hcons, _⟩ := OMA.S_mo_46901.smooth_rh_and_conservation C
    exact ⟨OMA.S_mo_46901.outerCompCount_dvd_nodeCount C,
      OMA.S_mo_46901.bubbleCompCount_dvd_nodeCount C,
      OMA.S_mo_46901.mul_outer_bubble_dvd_nodeCount C,
      OMA.S_mo_46901.gcd_outer_bubble_eq_one C,
      OMA.S_mo_46901.dualGraphBipartiteConnected_proof C,
      hle1, hdvd1, hle2, hdvd2, hcons⟩
  · -- Part 3: Automatic Deligne-Mumford stability with marked points
    intro C
    have hout := OMA.S_mo_46901.outer_marked_euler C
    have hbub := OMA.S_mo_46901.bubble_marked_euler C
    have hd1 : 0 < OMA.S_mo_46901.outerDeg C := OMA.S_mo_46901.outerDeg_pos C
    have hd2 : 0 < OMA.S_mo_46901.bubbleDeg C := OMA.S_mo_46901.bubbleDeg_pos C
    refine ⟨hout, ?_, hbub, ?_⟩
    · omega
    · omega
  · -- Part 4: Unmarked stability criteria & explicit contrasting witnesses
    refine ⟨OMA.S_mo_46901.unmarked_criteria, ?_, ?_⟩
    · refine ⟨OMA.S_mo_46901.witness5, ?_⟩
      decide
    · refine ⟨OMA.S_mo_46901.witness4, ?_⟩
      decide
