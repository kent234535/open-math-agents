import OMAStatements.S_mo_503448

namespace OMA.S_mo_503448.Proof

open OMA.S_mo_503448

/-!
## Section 1: Basic `ℤ[1/p]` Equivalence and Ultrametric Valuation Lemmas
-/

private lemma pow_pos_int {p : Nat} (hp : 2 ≤ p) (n : Nat) : (0 : Int) < ((p ^ n : Nat) : Int) := by
  have h : 0 < p ^ n := Nat.pow_pos (by omega)
  omega

private lemma pow_dvd_pow_int (p : Nat) {m n : Nat} (h : m ≤ n) :
    ((p ^ m : Nat) : Int) ∣ ((p ^ n : Nat) : Int) := by
  exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p h)

private lemma zpEq_refl (p : Nat) (x : ZP) : zpEq p x x := rfl

private lemma zpEq_trans {p : Nat} (hp : 2 ≤ p) {x y z : ZP}
    (h1 : zpEq p x y) (h2 : zpEq p y z) : zpEq p x z := by
  simp only [zpEq] at h1 h2 ⊢
  have hpos : ((p ^ y.2 : Nat) : Int) ≠ 0 := by have := pow_pos_int hp y.2; omega
  have hmul : ((p ^ y.2 : Nat) : Int) * (x.1 * ((p ^ z.2 : Nat) : Int)) =
      ((p ^ y.2 : Nat) : Int) * (z.1 * ((p ^ x.2 : Nat) : Int)) := by
    calc ((p ^ y.2 : Nat) : Int) * (x.1 * ((p ^ z.2 : Nat) : Int))
        = (x.1 * ((p ^ y.2 : Nat) : Int)) * ((p ^ z.2 : Nat) : Int) := by grind
      _ = (y.1 * ((p ^ x.2 : Nat) : Int)) * ((p ^ z.2 : Nat) : Int) := by rw [h1]
      _ = (y.1 * ((p ^ z.2 : Nat) : Int)) * ((p ^ x.2 : Nat) : Int) := by grind
      _ = (z.1 * ((p ^ y.2 : Nat) : Int)) * ((p ^ x.2 : Nat) : Int) := by rw [h2]
      _ = ((p ^ y.2 : Nat) : Int) * (z.1 * ((p ^ x.2 : Nat) : Int)) := by grind
  exact Int.eq_of_mul_eq_mul_left hpos hmul

private lemma zpEq_zero_iff (p : Nat) (x : ZP) :
    zpEq p x zpZero ↔ x.1 = 0 := by
  simp only [zpEq, zpZero, Nat.pow_zero]
  omega

private lemma zpEq_add_congr {p : Nat} {x1 x2 y1 y2 : ZP}
    (hx : zpEq p x1 x2) (hy : zpEq p y1 y2) :
    zpEq p (zpAdd p x1 y1) (zpAdd p x2 y2) := by
  simp only [zpEq, zpAdd] at hx hy ⊢
  have hpow1 : ((p ^ (x2.2 + y2.2) : Nat) : Int) =
      ((p ^ x2.2 : Nat) : Int) * ((p ^ y2.2 : Nat) : Int) := by
    rw [Nat.pow_add]; push_cast; rfl
  have hpow2 : ((p ^ (x1.2 + y1.2) : Nat) : Int) =
      ((p ^ x1.2 : Nat) : Int) * ((p ^ y1.2 : Nat) : Int) := by
    rw [Nat.pow_add]; push_cast; rfl
  rw [hpow1, hpow2]
  grind

private lemma zpEq_sub_zero_iff (p : Nat) (x y : ZP) :
    zpEq p (zpSub p x y) zpZero ↔ zpEq p x y := by
  rw [zpEq_zero_iff]
  simp only [zpSub, zpAdd, zpNeg, zpEq]
  grind

private lemma zpEq_add_zero_left (p : Nat) (x : ZP) :
    zpEq p (zpAdd p zpZero x) x := by
  simp only [zpEq, zpAdd, zpZero, Nat.pow_zero]
  grind

private lemma zpEq_add_assoc (p : Nat) (x y z : ZP) :
    zpEq p (zpAdd p (zpAdd p x y) z) (zpAdd p x (zpAdd p y z)) := by
  simp only [zpEq, zpAdd]
  have h1 : ((p ^ (x.2 + (y.2 + z.2)) : Nat) : Int) =
      ((p ^ x.2 : Nat) : Int) * (((p ^ y.2 : Nat) : Int) * ((p ^ z.2 : Nat) : Int)) := by
    rw [Nat.pow_add, Nat.pow_add]; push_cast; rfl
  have h2 : ((p ^ (x.2 + y.2 + z.2) : Nat) : Int) =
      ((p ^ x.2 : Nat) : Int) * ((p ^ y.2 : Nat) : Int) * ((p ^ z.2 : Nat) : Int) := by
    rw [Nat.pow_add, Nat.pow_add]; push_cast; rfl
  have h3 : ((p ^ (x.2 + y.2) : Nat) : Int) =
      ((p ^ x.2 : Nat) : Int) * ((p ^ y.2 : Nat) : Int) := by
    rw [Nat.pow_add]; push_cast; rfl
  have h4 : ((p ^ (y.2 + z.2) : Nat) : Int) =
      ((p ^ y.2 : Nat) : Int) * ((p ^ z.2 : Nat) : Int) := by
    rw [Nat.pow_add]; push_cast; rfl
  rw [h1, h2, h3, h4]
  grind

private lemma zpEq_sub_add_cancel (p : Nat) (x y : ZP) :
    zpEq p (zpSub p (zpAdd p x y) y) x := by
  simp only [zpEq, zpSub, zpAdd, zpNeg]
  have h1 : ((p ^ (x.2 + y.2) : Nat) : Int) =
      ((p ^ x.2 : Nat) : Int) * ((p ^ y.2 : Nat) : Int) := by
    rw [Nat.pow_add]; push_cast; rfl
  have h2 : ((p ^ (x.2 + y.2 + y.2) : Nat) : Int) =
      ((p ^ x.2 : Nat) : Int) * ((p ^ y.2 : Nat) : Int) * ((p ^ y.2 : Nat) : Int) := by
    rw [Nat.pow_add, Nat.pow_add]; push_cast; rfl
  rw [h1, h2]
  grind

private lemma zpSum_succ_shift {p : Nat} (hp : 2 ≤ p) (g : Nat → ZP) :
    ∀ k : Nat, zpEq p (zpSum p g (k + 1)) (zpAdd p (g 0) (zpSum p (fun j => g (j + 1)) k))
  | 0 => by
    simp only [zpSum]
    exact zpEq_trans hp (zpEq_add_zero_left p (g 0)) (by
      simp only [zpEq, zpAdd, zpZero, Nat.pow_zero]
      grind)
  | k + 1 => by
    simp only [zpSum]
    have ih := zpSum_succ_shift hp g k
    have h1 := zpEq_add_congr ih (zpEq_refl p (g (k + 1)))
    exact zpEq_trans hp h1 (zpEq_add_assoc p (g 0) (zpSum p (fun j => g (j + 1)) k) (g (k + 1)))

private lemma padicValGe_zero (p : Nat) (v : Int) : PadicValGe p zpZero v :=
  Or.inl rfl

private lemma padicValGe_mono {p : Nat} {x : ZP} {v1 v2 : Int}
    (hle : v1 ≤ v2) (h : PadicValGe p x v2) : PadicValGe p x v1 := by
  rcases h with h0 | ⟨m, hm, hdvd⟩
  · exact Or.inl h0
  · exact Or.inr ⟨m, by omega, hdvd⟩

private lemma padicValGe_neg {p : Nat} {x : ZP} {v : Int}
    (h : PadicValGe p x v) : PadicValGe p (zpNeg x) v := by
  rcases h with h0 | ⟨m, hm, hdvd⟩
  · left; simp [zpNeg, h0]
  · right
    refine ⟨m, hm, ?_⟩
    rcases hdvd with ⟨q, hq⟩
    exact ⟨-q, by simp [zpNeg]; grind⟩

private lemma padicValGe_add {p : Nat} {x y : ZP} {v : Int}
    (hx : PadicValGe p x v) (hy : PadicValGe p y v) : PadicValGe p (zpAdd p x y) v := by
  rcases hx with hx0 | ⟨mx, hmx, hdx⟩
  · rcases hy with hy0 | ⟨my, hmy, hdy⟩
    · left; simp [zpAdd, hx0, hy0]
    · right
      refine ⟨my + x.2, by dsimp only [zpAdd]; omega, ?_⟩
      simp only [zpAdd, hx0, Int.zero_mul, Int.zero_add]
      rcases hdy with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_add]
      push_cast
      grind
  · rcases hy with hy0 | ⟨my, hmy, hdy⟩
    · right
      refine ⟨mx + y.2, by dsimp only [zpAdd]; omega, ?_⟩
      simp only [zpAdd, hy0, Int.zero_mul, Int.add_zero]
      rcases hdx with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_add]
      push_cast
      grind
    · right
      let m := min (mx + y.2) (my + x.2)
      refine ⟨m, by dsimp only [zpAdd]; omega, ?_⟩
      have h1 : ((p ^ m : Nat) : Int) ∣ x.1 * ((p ^ y.2 : Nat) : Int) := by
        have hm1 : m ≤ mx + y.2 := Nat.min_le_left _ _
        have hpow : ((p ^ m : Nat) : Int) ∣ ((p ^ (mx + y.2) : Nat) : Int) :=
          pow_dvd_pow_int p hm1
        rcases hpow with ⟨r, hr⟩
        rcases hdx with ⟨q, hq⟩
        refine ⟨r * q, ?_⟩
        rw [Nat.pow_add] at hr
        push_cast at hr
        grind
      have h2 : ((p ^ m : Nat) : Int) ∣ y.1 * ((p ^ x.2 : Nat) : Int) := by
        have hm2 : m ≤ my + x.2 := Nat.min_le_right _ _
        have hpow : ((p ^ m : Nat) : Int) ∣ ((p ^ (my + x.2) : Nat) : Int) :=
          pow_dvd_pow_int p hm2
        rcases hpow with ⟨r, hr⟩
        rcases hdy with ⟨q, hq⟩
        refine ⟨r * q, ?_⟩
        rw [Nat.pow_add] at hr
        push_cast at hr
        grind
      rcases h1 with ⟨q1, hq1⟩
      rcases h2 with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      simp only [zpAdd]
      grind

private lemma padicValGe_mul {p : Nat} {x y : ZP} {vx vy : Int}
    (hx : PadicValGe p x vx) (hy : PadicValGe p y vy) :
    PadicValGe p (zpMul x y) (vx + vy) := by
  rcases hx with hx0 | ⟨mx, hmx, hdx⟩
  · left; simp [zpMul, hx0]
  · rcases hy with hy0 | ⟨my, hmy, hdy⟩
    · left; simp [zpMul, hy0]
    · right
      refine ⟨mx + my, by dsimp only [zpMul]; omega, ?_⟩
      rcases hdx with ⟨qx, hqx⟩
      rcases hdy with ⟨qy, hqy⟩
      refine ⟨qx * qy, ?_⟩
      simp only [zpMul]
      rw [Nat.pow_add]
      push_cast
      grind

private lemma padicValGe_zpSum {p : Nat} (g : Nat → ZP) (v : Int) :
    ∀ n : Nat, (∀ i : Nat, i < n → PadicValGe p (g i) v) →
      PadicValGe p (zpSum p g n) v
  | 0, _ => padicValGe_zero p v
  | n + 1, hg =>
    padicValGe_add
      (padicValGe_zpSum g v n (fun i hi => hg i (by omega)))
      (hg n (by omega))

private lemma padicValGe_self (p : Nat) (x : ZP) : PadicValGe p x (-(x.2 : Int)) := by
  right
  refine ⟨0, by omega, ?_⟩
  simp

private lemma openDisk_ceil (k : Nat) (hk : 1 ≤ k) (a : Int) :
    ∃ q : Int, a ≤ (k : Int) * q ∧ ∀ v : Int, a ≤ (k : Int) * v → q ≤ v := by
  let q : Int := (a + (k : Int) - 1) / (k : Int)
  have hk_pos : (0 : Int) < (k : Int) := by omega
  have hdiv : (k : Int) * q + (a + (k : Int) - 1) % (k : Int) = a + (k : Int) - 1 :=
    Int.mul_ediv_add_emod (a + (k : Int) - 1) (k : Int)
  have hrem0 : 0 ≤ (a + (k : Int) - 1) % (k : Int) := Int.emod_nonneg _ (by omega)
  have hrem1 : (a + (k : Int) - 1) % (k : Int) < (k : Int) := Int.emod_lt_of_pos _ hk_pos
  refine ⟨q, by omega, ?_⟩
  intro v hv
  by_cases hqv : q ≤ v
  · exact hqv
  · have h1 : 1 ≤ q - v := by omega
    have h2 : (k : Int) * 1 ≤ (k : Int) * (q - v) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : (k : Int) * (q - v) = (k : Int) * q - (k : Int) * v := by grind
    omega

private lemma exists_lower_bound_nat (f : Nat → Int) :
    ∀ N : Nat, ∃ M : Int, ∀ i : Nat, i < N → M ≤ f i
  | 0 => ⟨0, fun _ hi => by omega⟩
  | N + 1 => by
    obtain ⟨M, hM⟩ := exists_lower_bound_nat f N
    refine ⟨min M (f N), fun i hi => ?_⟩
    by_cases h : i < N
    · have := hM i h; omega
    · have : i = N := by omega
      rw [this]; omega

/-!
## Section 2: Subring Closure of `A⟨f⟩` and `𝒪({|f| < 1})`
-/

private lemma tate_bounded_below {p : Nat} {F : FSeries} (hF : IsTate p F) :
    ∃ M : Int, ∀ n : Nat, PadicValGe p (F n) M := by
  obtain ⟨N, hN⟩ := hF 0
  obtain ⟨M0, hM0⟩ := exists_lower_bound_nat (fun i => -((F i).2 : Int)) N
  refine ⟨min 0 M0, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact padicValGe_mono (by omega) (hN n hn)
  · exact padicValGe_mono (by have := hM0 n (by omega); omega) (padicValGe_self p (F n))

private lemma part1_tate_closure (p : Nat) (F G : FSeries) (hF : IsTate p F) (hG : IsTate p G) :
    IsTate p (fsAdd p F G) ∧ IsTate p (fsNeg F) ∧ IsTate p (fsMul p F G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B
    obtain ⟨NF, hNF⟩ := hF B
    obtain ⟨NG, hNG⟩ := hG B
    refine ⟨max NF NG, fun n hn => ?_⟩
    exact padicValGe_add (hNF n (by omega)) (hNG n (by omega))
  · intro B
    obtain ⟨NF, hNF⟩ := hF B
    exact ⟨NF, fun n hn => padicValGe_neg (hNF n hn)⟩
  · intro B
    obtain ⟨MF, hMF⟩ := tate_bounded_below hF
    obtain ⟨MG, hMG⟩ := tate_bounded_below hG
    obtain ⟨NF, hNF⟩ := hF (B - MG)
    obtain ⟨NG, hNG⟩ := hG (B - MF)
    refine ⟨NF + NG, fun n hn => ?_⟩
    refine padicValGe_zpSum _ B (n + 1) fun i hi => ?_
    by_cases h1 : NF ≤ i
    · exact padicValGe_mono (by omega) (padicValGe_mul (hNF i h1) (hMG (n - i)))
    · have h2 : NG ≤ n - i := by omega
      exact padicValGe_mono (by omega) (padicValGe_mul (hMF i) (hNG (n - i) h2))

private lemma openDisk_bounded_below {p : Nat} {F : FSeries} (hF : IsOpenDisk p F)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ M : Int, ∀ n : Nat, ∃ v : Int, PadicValGe p (F n) v ∧ M ≤ (k : Int) * v + (n : Int) := by
  obtain ⟨N, hN⟩ := hF k hk 0
  obtain ⟨M0, hM0⟩ := exists_lower_bound_nat (fun i => -((k : Int) * ((F i).2 : Int))) N
  refine ⟨min 0 M0, fun n => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨v, hv, hB⟩ := hN n hn
    exact ⟨v, hv, by omega⟩
  · refine ⟨-((F n).2 : Int), padicValGe_self p (F n), ?_⟩
    have := hM0 n (by omega)
    have : (k : Int) * -((F n).2 : Int) = -((k : Int) * ((F n).2 : Int)) := by grind
    omega

private lemma part1_openDisk_closure (p : Nat) (F G : FSeries)
    (hF : IsOpenDisk p F) (hG : IsOpenDisk p G) :
    IsOpenDisk p (fsAdd p F G) ∧ IsOpenDisk p (fsNeg F) ∧ IsOpenDisk p (fsMul p F G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk B
    obtain ⟨NF, hNF⟩ := hF k hk B
    obtain ⟨NG, hNG⟩ := hG k hk B
    refine ⟨max NF NG, fun n hn => ?_⟩
    obtain ⟨vF, hvF, hBF⟩ := hNF n (by omega)
    obtain ⟨vG, hvG, hBG⟩ := hNG n (by omega)
    obtain ⟨q, hq1, hq2⟩ := openDisk_ceil k hk (B - (n : Int))
    refine ⟨q, padicValGe_add (padicValGe_mono (hq2 vF (by omega)) hvF)
      (padicValGe_mono (hq2 vG (by omega)) hvG), by omega⟩
  · intro k hk B
    obtain ⟨NF, hNF⟩ := hF k hk B
    refine ⟨NF, fun n hn => ?_⟩
    obtain ⟨v, hv, hB⟩ := hNF n hn
    exact ⟨v, padicValGe_neg hv, hB⟩
  · intro k hk B
    obtain ⟨MF, hMF⟩ := openDisk_bounded_below hF k hk
    obtain ⟨MG, hMG⟩ := openDisk_bounded_below hG k hk
    obtain ⟨NF, hNF⟩ := hF k hk (B - MG)
    obtain ⟨NG, hNG⟩ := hG k hk (B - MF)
    refine ⟨NF + NG, fun n hn => ?_⟩
    obtain ⟨q, hq1, hq2⟩ := openDisk_ceil k hk (B - (n : Int))
    refine ⟨q, padicValGe_zpSum _ q (n + 1) (fun i hi => ?_), by omega⟩
    by_cases h1 : NF ≤ i
    · obtain ⟨vF, hvF, hBF⟩ := hNF i h1
      obtain ⟨vG, hvG, hBG⟩ := hMG (n - i)
      have hsum : B - (n : Int) ≤ (k : Int) * (vF + vG) := by
        have hni : ((n - i : Nat) : Int) + (i : Int) = (n : Int) := by omega
        grind
      exact padicValGe_mono (hq2 (vF + vG) hsum) (padicValGe_mul hvF hvG)
    · have h2 : NG ≤ n - i := by omega
      obtain ⟨vF, hvF, hBF⟩ := hMF i
      obtain ⟨vG, hvG, hBG⟩ := hNG (n - i) h2
      have hsum : B - (n : Int) ≤ (k : Int) * (vF + vG) := by
        have hni : ((n - i : Nat) : Int) + (i : Int) = (n : Int) := by omega
        grind
      exact padicValGe_mono (hq2 (vF + vG) hsum) (padicValGe_mul hvF hvG)

/-!
## Section 3: Strict Containment Chain `A ⊊ A⟨f⟩ ⊊ 𝒪({|f| < 1}) ⊊ A^∧_f`
-/

private lemma part2_poly_to_tate (p : Nat) (F : FSeries) (hF : IsPoly p F) :
    IsTate p F := by
  obtain ⟨N, hN⟩ := hF
  intro B
  refine ⟨N, fun n hn => ?_⟩
  left
  exact (zpEq_zero_iff p (F n)).mp (hN n hn)

private lemma part2_tate_to_openDisk (p : Nat) (F : FSeries) (hF : IsTate p F) :
    IsOpenDisk p F := by
  intro k hk B
  obtain ⟨q, hq1, _⟩ := openDisk_ceil k hk B
  obtain ⟨N, hN⟩ := hF q
  refine ⟨N, fun n hn => ⟨q, hN n hn, by omega⟩⟩

private lemma not_pow_dvd_one {p m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ¬ (((p ^ m : Nat) : Int) ∣ (1 : Int)) := by
  intro hdvd
  have hnat : p ^ m ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
  have hle : p ^ m ≤ 1 := Nat.le_of_dvd (by omega) hnat
  have hge : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

private lemma part2_tate_not_poly {p : Nat} (hp : 2 ≤ p) :
    ∃ F : FSeries, IsTate p F ∧ ¬ IsPoly p F := by
  let F : FSeries := fun n => (((p ^ n : Nat) : Int), 0)
  refine ⟨F, ?_, ?_⟩
  · intro B
    refine ⟨B.toNat, fun n hn => ?_⟩
    right
    refine ⟨n, by simp only [F]; omega, ⟨1, by simp [F]⟩⟩
  · rintro ⟨N, hN⟩
    have h0 := (zpEq_zero_iff p (F N)).mp (hN N (Nat.le_refl N))
    have hpos := pow_pos_int hp N
    simp only [F] at h0
    omega

private lemma part2_openDisk_not_tate {p : Nat} (hp : 2 ≤ p) :
    ∃ F : FSeries, IsOpenDisk p F ∧ ¬ IsTate p F := by
  let F : FSeries := fun _ => (1, 0)
  refine ⟨F, ?_, ?_⟩
  · intro _ _ B
    refine ⟨B.toNat, fun n hn => ?_⟩
    refine ⟨0, Or.inr ⟨0, by simp [F], by simp [F]⟩, by omega⟩
  · intro hT
    obtain ⟨N, hN⟩ := hT 1
    rcases hN N (Nat.le_refl N) with h0 | ⟨m, hm, hdvd⟩
    · simp [F] at h0
    · simp only [F] at hm hdvd
      exact not_pow_dvd_one hp (by omega) hdvd

private lemma part2_formal_not_openDisk {p : Nat} (hp : 2 ≤ p) :
    ∃ F : FSeries, ¬ IsOpenDisk p F := by
  let F : FSeries := fun n => (1, n)
  refine ⟨F, fun hO => ?_⟩
  obtain ⟨N, hN⟩ := hO 1 (by omega) 1
  obtain ⟨v, hv, hB⟩ := hN N (Nat.le_refl N)
  rcases hv with h0 | ⟨m, hm, hdvd⟩
  · simp [F] at h0
  · simp only [F] at hm hdvd
    exact not_pow_dvd_one hp (by omega) hdvd

/-!
## Section 4: Derived `f`-Completeness of `A^∧_f` and Bounded Orthogonality of `𝒪({|f| < 1})`
-/

private lemma part3_shiftOp_ker_trivial {p : Nat} (hp : 2 ≤ p) (y : Nat → FSeries)
    (hker : ∀ n : Nat, fsEq p (shiftOp p y n) (fun _ => zpZero)) :
    ∀ n : Nat, fsEq p (y n) (fun _ => zpZero) := by
  have haux : ∀ m : Nat, ∀ n : Nat, zpEq p (y n m) zpZero := by
    intro m
    induction m with
    | zero =>
      intro n
      have h0 := hker n 0
      simp only [shiftOp, fsShift] at h0
      exact (zpEq_sub_zero_iff p _ _).mp h0
    | succ m ih =>
      intro n
      have h0 := hker n (m + 1)
      simp only [shiftOp, fsShift] at h0
      have heq := (zpEq_sub_zero_iff p _ _).mp h0
      exact zpEq_trans hp heq (ih (n + 1))
  intro n m
  exact haux m n

private def shiftOpInv (p : Nat) (z : Nat → FSeries) : Nat → FSeries :=
  fun n m => zpSum p (fun j => z (n + j) (m - j)) (m + 1)

private lemma shiftOp_inv_right {p : Nat} (hp : 2 ≤ p) (z : Nat → FSeries) :
    ∀ n : Nat, fsEq p (shiftOp p (shiftOpInv p z) n) (z n) := by
  intro n m
  cases m with
  | zero =>
    simp only [shiftOp, shiftOpInv, fsShift, zpSum, Nat.add_zero, Nat.sub_zero]
    have h1 : zpEq p (zpSub p (zpAdd p zpZero (z n 0)) zpZero) (zpAdd p zpZero (z n 0)) := by
      simp only [zpEq, zpSub, zpAdd, zpNeg, zpZero, Nat.pow_zero]
      grind
    exact zpEq_trans hp h1 (zpEq_add_zero_left p (z n 0))
  | succ m =>
    simp only [shiftOp, shiftOpInv, fsShift]
    have hshift := zpSum_succ_shift hp (fun j => z (n + j) (m + 1 - j)) (m + 1)
    have hfun : (fun j => z (n + (j + 1)) (m + 1 - (j + 1))) =
        (fun j => z (n + 1 + j) (m - j)) := by
      funext j
      have h1 : n + (j + 1) = n + 1 + j := by omega
      have h2 : m + 1 - (j + 1) = m - j := by omega
      rw [h1, h2]
    rw [hfun] at hshift
    simp only [Nat.add_zero, Nat.sub_zero] at hshift
    have hsub := zpEq_add_congr hshift (zpEq_refl p (zpNeg (zpSum p (fun j => z (n + 1 + j) (m - j)) (m + 1))))
    exact zpEq_trans hp hsub
      (zpEq_sub_add_cancel p (z n (m + 1)) (zpSum p (fun j => z (n + 1 + j) (m - j)) (m + 1)))

private lemma part4_bounded_openDisk_surj {p : Nat} (hp : 2 ≤ p) (z : Nat → FSeries)
    (hz : IsBoundedOpenDiskSeq p z) :
    ∃ y : Nat → FSeries, IsBoundedOpenDiskSeq p y ∧
      ∀ n : Nat, fsEq p (shiftOp p y n) (z n) := by
  refine ⟨shiftOpInv p z, ?_, shiftOp_inv_right hp z⟩
  intro k hk
  obtain ⟨⟨M, hM⟩, hB_all⟩ := hz k hk
  constructor
  · refine ⟨M, fun n m => ?_⟩
    obtain ⟨q, hq1, hq2⟩ := openDisk_ceil k hk (M - (m : Int))
    refine ⟨q, padicValGe_zpSum _ q (m + 1) (fun j hj => ?_), by omega⟩
    obtain ⟨v, hv, hMv⟩ := hM (n + j) (m - j)
    have hle : M - (m : Int) ≤ (k : Int) * v := by omega
    exact padicValGe_mono (hq2 v hle) hv
  · intro B
    obtain ⟨N1, hN1⟩ := hB_all B
    let N2 : Nat := (B - M).toNat
    refine ⟨N1 + N2, fun n m hm => ?_⟩
    obtain ⟨q, hq1, hq2⟩ := openDisk_ceil k hk (B - (m : Int))
    refine ⟨q, padicValGe_zpSum _ q (m + 1) (fun j hj => ?_), by omega⟩
    by_cases hmj : N1 ≤ m - j
    · obtain ⟨v, hv, hBv⟩ := hN1 (n + j) (m - j) hmj
      have hle : B - (m : Int) ≤ (k : Int) * v := by omega
      exact padicValGe_mono (hq2 v hle) hv
    · obtain ⟨v, hv, hMv⟩ := hM (n + j) (m - j)
      have hj_ge : B - M ≤ (j : Int) := by omega
      have hle : B - (m : Int) ≤ (k : Int) * v := by omega
      exact padicValGe_mono (hq2 v hle) hv

private lemma part4_laurent_bounded_kernel (p : Nat) :
    ∃ y : Nat → LSeries,
      (∀ n : Nat, ∀ i : Int, PadicValGe p (y n i) 0) ∧
      (∀ n : Nat, ∀ i : Int, zpEq p (laurentShiftOp p y n i) zpZero) ∧
      ¬ zpEq p (y 0 0) zpZero := by
  let y : Nat → LSeries := fun n i => if i = -(n : Int) then (1, 0) else zpZero
  refine ⟨y, ?_, ?_, ?_⟩
  · intro n i
    dsimp only [y]
    split
    · exact Or.inr ⟨0, by omega, by simp⟩
    · exact padicValGe_zero p 0
  · intro n i
    dsimp only [laurentShiftOp]
    rw [zpEq_sub_zero_iff]
    dsimp only [lsShift, y]
    by_cases h : i = -(n : Int)
    · have h2 : i - 1 = -((n + 1 : Nat) : Int) := by omega
      rw [if_pos h, if_pos h2]; rfl
    · have h2 : i - 1 ≠ -((n + 1 : Nat) : Int) := by omega
      rw [if_neg h, if_neg h2]; rfl
  · intro h0
    have := (zpEq_zero_iff p (y 0 0)).mp h0
    simp [y] at this

/-!
## Section 5: Final Assembly
-/

private theorem main_proved : type_of% @OMA.S_mo_503448.main :=
  fun p hp =>
    ⟨part1_tate_closure p,
     part1_openDisk_closure p,
     part2_poly_to_tate p,
     part2_tate_to_openDisk p,
     part2_tate_not_poly hp,
     part2_openDisk_not_tate hp,
     part2_formal_not_openDisk hp,
     part3_shiftOp_ker_trivial hp,
     fun z => ⟨shiftOpInv p z, shiftOp_inv_right hp z⟩,
     part4_bounded_openDisk_surj hp,
     part4_laurent_bounded_kernel p⟩

end OMA.S_mo_503448.Proof

theorem OMA.solution : type_of% @OMA.S_mo_503448.main :=
  OMA.S_mo_503448.Proof.main_proved
