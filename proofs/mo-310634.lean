import OMAStatements.S_mo_310634

namespace OMA.P_mo_310634

open OMA.S_mo_310634

/-! ## 1. Abelian Group and Homomorphism Basics -/

private theorem ab_add_left_cancel (M : AbGroup) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem ab_add_right_neg (M : AbGroup) (a : M.Carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem ab_neg_zero (M : AbGroup) : M.neg M.zero = M.zero := by
  apply ab_add_left_cancel M (a := M.zero)
  rw [ab_add_right_neg, M.zero_add]

private theorem ab_neg_add (M : AbGroup) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply ab_add_left_cancel M (a := M.add a b)
  rw [ab_add_right_neg]
  symm
  calc M.add (M.add a b) (M.add (M.neg a) (M.neg b))
      = M.add (M.add a (M.neg a)) (M.add b (M.neg b)) := by
          rw [M.add_assoc, ← M.add_assoc b (M.neg a), M.add_comm b (M.neg a),
            M.add_assoc (M.neg a), ← M.add_assoc]
    _ = M.zero := by rw [ab_add_right_neg, ab_add_right_neg, M.zero_add]

private theorem abHom_map_zero {M N : AbGroup} (f : AbHom M N) :
    f.toFun M.zero = N.zero := by
  apply ab_add_left_cancel N (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

private theorem abHom_map_neg {M N : AbGroup} (f : AbHom M N) (a : M.Carrier) :
    f.toFun (M.neg a) = N.neg (f.toFun a) := by
  apply ab_add_left_cancel N (a := f.toFun a)
  rw [← f.map_add, ab_add_right_neg, abHom_map_zero, ab_add_right_neg]

private theorem nsmul_add (M : AbGroup) (n : Nat) (a b : M.Carrier) :
    nsmul M n (M.add a b) = M.add (nsmul M n a) (nsmul M n b) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ n ih =>
    change M.add (nsmul M n (M.add a b)) (M.add a b) =
      M.add (M.add (nsmul M n a) a) (M.add (nsmul M n b) b)
    rw [ih, M.add_assoc, M.add_assoc, ← M.add_assoc (nsmul M n b) a b,
      M.add_comm (nsmul M n b) a, M.add_assoc a]

private theorem nsmul_neg (M : AbGroup) (n : Nat) (a : M.Carrier) :
    nsmul M n (M.neg a) = M.neg (nsmul M n a) := by
  induction n with
  | zero => exact (ab_neg_zero M).symm
  | succ n ih =>
    change M.add (nsmul M n (M.neg a)) (M.neg a) = M.neg (M.add (nsmul M n a) a)
    rw [ih, ab_neg_add]

private theorem abHom_map_nsmul {M N : AbGroup} (f : AbHom M N) (n : Nat) (a : M.Carrier) :
    f.toFun (nsmul M n a) = nsmul N n (f.toFun a) := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ n ih =>
    change f.toFun (M.add (nsmul M n a) a) = N.add (nsmul N n (f.toFun a)) (f.toFun a)
    rw [f.map_add, ih]

/-! ## 2. Part (1): Snake Lemma on `0 → Pic^0 → Pic → NS → 0` -/

private theorem snake_lemma_torsion (P0 P NS : AbGroup) (ses : ShortExactSeq P0 P NS)
    (n : Nat) (hdiv : IsNDivisible P0 n) :
    (∀ x : P.Carrier, IsNTorsion P n x → ses.surj.toFun x = NS.zero →
      ∃ a : P0.Carrier, IsNTorsion P0 n a ∧ ses.inj.toFun a = x) ∧
    (∀ y : NS.Carrier, IsNTorsion NS n y →
      ∃ x : P.Carrier, IsNTorsion P n x ∧ ses.surj.toFun x = y) ∧
    (HasNoNTorsion P n → HasNoNTorsion NS n) := by
  have hker : ∀ x : P.Carrier, IsNTorsion P n x → ses.surj.toFun x = NS.zero →
      ∃ a : P0.Carrier, IsNTorsion P0 n a ∧ ses.inj.toFun a = x := by
    intro x hxt hxs
    obtain ⟨a, ha⟩ := (ses.exact_im_eq_ker x).1 hxs
    refine ⟨a, ?_, ha⟩
    apply ses.inj_injective
    rw [abHom_map_nsmul, ha, hxt, abHom_map_zero]
  have hsurj : ∀ y : NS.Carrier, IsNTorsion NS n y →
      ∃ x : P.Carrier, IsNTorsion P n x ∧ ses.surj.toFun x = y := by
    intro y hy
    obtain ⟨x0, hx0⟩ := ses.surj_surjective y
    have hnx0_ker : ses.surj.toFun (nsmul P n x0) = NS.zero := by
      rw [abHom_map_nsmul, hx0]
      exact hy
    obtain ⟨z, hz⟩ := (ses.exact_im_eq_ker (nsmul P n x0)).1 hnx0_ker
    obtain ⟨w, hw⟩ := hdiv z
    let x := P.add x0 (P.neg (ses.inj.toFun w))
    refine ⟨x, ?_, ?_⟩
    · change nsmul P n (P.add x0 (P.neg (ses.inj.toFun w))) = P.zero
      rw [nsmul_add, nsmul_neg, ← abHom_map_nsmul, hw, hz, ab_add_right_neg]
    · change ses.surj.toFun (P.add x0 (P.neg (ses.inj.toFun w))) = y
      have hsw : ses.surj.toFun (ses.inj.toFun w) = NS.zero :=
        (ses.exact_im_eq_ker (ses.inj.toFun w)).2 ⟨w, rfl⟩
      rw [ses.surj.map_add, abHom_map_neg, hx0, hsw, ab_neg_zero, NS.add_zero]
  refine ⟨hker, hsurj, ?_⟩
  intro hP y hy
  obtain ⟨x, hxt, hxs⟩ := hsurj y hy
  have hx0 : x = P.zero := hP x hxt
  rw [← hxs, hx0, abHom_map_zero]

/-! ## 3. Part (2): Organic Kummer–Homology Criterion -/

private theorem nsmul_zmod_val (n : Nat) (hn : 1 ≤ n) (k : Nat) (x : Fin n) :
    (nsmul (zmodAbGroup n hn) k x).val = (k * x.val) % n := by
  induction k with
  | zero =>
    change 0 = (0 * x.val) % n
    rw [Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    change ((nsmul (zmodAbGroup n hn) k x).val + x.val) % n = ((k + 1) * x.val) % n
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private theorem nsmul_zmod_self (n : Nat) (hn : 1 ≤ n) (x : Fin n) :
    nsmul (zmodAbGroup n hn) n x = (zmodAbGroup n hn).zero := by
  apply Fin.ext
  rw [nsmul_zmod_val, Nat.mul_mod_right]
  rfl

private theorem hom_from_divisible_to_zmod_zero (G : AbGroup) (n : Nat) (hn : 1 ≤ n)
    (hdiv : IsNDivisible G n) (f : AbHom G (zmodAbGroup n hn)) (g : G.Carrier) :
    f.toFun g = (zmodAbGroup n hn).zero := by
  obtain ⟨h, hh⟩ := hdiv g
  rw [← hh, abHom_map_nsmul]
  exact nsmul_zmod_self n hn (f.toFun h)

private theorem kummer_homology_criterion (G P0 P NS : AbGroup) (ses : ShortExactSeq P0 P NS)
    (n : Nat) (hn : 1 ≤ n) (hdivG : IsNDivisible G n) (hdivP0 : IsNDivisible P0 n)
    (hkummer : ∀ x : P.Carrier, IsNTorsion P n x →
      ∃ f : AbHom G (zmodAbGroup n hn),
        (∀ g : G.Carrier, f.toFun g = (zmodAbGroup n hn).zero) → x = P.zero) :
    HasNoNTorsion NS n := by
  have hP : HasNoNTorsion P n := by
    intro x hx
    obtain ⟨f, hf⟩ := hkummer x hx
    exact hf (hom_from_divisible_to_zmod_zero G n hn hdivG f)
  exact (snake_lemma_torsion P0 P NS ses n hdivP0).2.2 hP

/-! ## 4. Part (3): Universal Coefficient Theorem (`Ext¹_ℤ(H_1, ℤ) ≅ (H_1)_tors`) -/

private theorem uct_ext1_iso (b s : Nat) (d : Fin s → Nat) (hd : ∀ i, 1 ≤ d i) :
    (∀ r : (i : Fin s) → Fin (d i), ∃ ψ : Fin s → Int, ext1ModMap s d hd ψ = r) ∧
    (∀ ψ₁ ψ₂ : Fin s → Int,
      Ext1Rel b s d ψ₁ ψ₂ ↔ ext1ModMap s d hd ψ₁ = ext1ModMap s d hd ψ₂) ∧
    (∀ ψ₁ ψ₂ : Fin s → Int, ∀ i : Fin s,
      (ext1ModMap s d hd (fun j => ψ₁ j + ψ₂ j) i).val =
        ((ext1ModMap s d hd ψ₁ i).val + (ext1ModMap s d hd ψ₂ i).val) % d i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    refine ⟨fun i => ((r i).val : Int), ?_⟩
    funext i
    apply Fin.ext
    dsimp only [ext1ModMap]
    have hlt : ((r i).val : Int) < (d i : Int) := by have := (r i).isLt; omega
    have hmod : ((r i).val : Int) % (d i : Int) = ((r i).val : Int) :=
      Int.emod_eq_of_lt (by omega) hlt
    rw [hmod]
    omega
  · intro ψ₁ ψ₂
    constructor
    · rintro ⟨φ, hφ⟩
      funext i
      apply Fin.ext
      dsimp only [ext1ModMap]
      have hi := hφ i
      dsimp only [dualDiagMap] at hi
      have heq : ψ₁ i = ψ₂ i + (d i : Int) * φ ⟨b + i.val, by omega⟩ := by omega
      rw [heq, Int.add_mul_emod_self_left]
    · intro hmod
      let φ : Fin (b + s) → Int := fun j =>
        if h : j.val < b then 0
        else
          let idx : Fin s := ⟨j.val - b, by omega⟩
          ψ₁ idx / (d idx : Int) - ψ₂ idx / (d idx : Int)
      refine ⟨φ, fun i => ?_⟩
      dsimp only [dualDiagMap, φ]
      have hnot : ¬ b + i.val < b := by omega
      rw [dif_neg hnot]
      have hidx : (⟨b + i.val - b, by omega⟩ : Fin s) = i :=
        Fin.ext (show b + i.val - b = i.val by omega)
      rw [hidx]
      have hi_eq : (ext1ModMap s d hd ψ₁ i).val = (ext1ModMap s d hd ψ₂ i).val :=
        congrArg Fin.val (congrFun hmod i)
      dsimp only [ext1ModMap] at hi_eq
      have hm : 0 < (d i : Int) := by have := hd i; omega
      have h1_nn : 0 ≤ ψ₁ i % (d i : Int) := Int.emod_nonneg _ (Int.ne_of_gt hm)
      have h2_nn : 0 ≤ ψ₂ i % (d i : Int) := Int.emod_nonneg _ (Int.ne_of_gt hm)
      have hrem : ψ₁ i % (d i : Int) = ψ₂ i % (d i : Int) := by omega
      have hd1 := Int.mul_ediv_add_emod (ψ₁ i) (d i : Int)
      have hd2 := Int.mul_ediv_add_emod (ψ₂ i) (d i : Int)
      have hsub : ψ₁ i - ψ₂ i =
          (d i : Int) * (ψ₁ i / (d i : Int)) - (d i : Int) * (ψ₂ i / (d i : Int)) := by omega
      rw [hsub, ← Int.mul_sub]
  · intro ψ₁ ψ₂ i
    dsimp only [ext1ModMap]
    have hm : 0 < (d i : Int) := by have := hd i; omega
    have h1_nn : 0 ≤ ψ₁ i % (d i : Int) := Int.emod_nonneg _ (Int.ne_of_gt hm)
    have h2_nn : 0 ≤ ψ₂ i % (d i : Int) := Int.emod_nonneg _ (Int.ne_of_gt hm)
    have h1_lt : ψ₁ i % (d i : Int) < (d i : Int) := Int.emod_lt_of_pos _ hm
    have h2_lt : ψ₂ i % (d i : Int) < (d i : Int) := Int.emod_lt_of_pos _ hm
    have hadd := Int.add_emod (ψ₁ i) (ψ₂ i) (d i : Int)
    have hsum_nn : 0 ≤ (ψ₁ i + ψ₂ i) % (d i : Int) := Int.emod_nonneg _ (Int.ne_of_gt hm)
    have hnat : ((ψ₁ i % (d i : Int) + ψ₂ i % (d i : Int)) % (d i : Int)).toNat =
        ((ψ₁ i % (d i : Int)).toNat + (ψ₂ i % (d i : Int)).toNat) % d i := by
      have hcast : ψ₁ i % (d i : Int) + ψ₂ i % (d i : Int) =
          (((ψ₁ i % (d i : Int)).toNat + (ψ₂ i % (d i : Int)).toNat : Nat) : Int) := by omega
      rw [hcast]
      have hmod_nat : ((((ψ₁ i % (d i : Int)).toNat + (ψ₂ i % (d i : Int)).toNat : Nat) : Int) %
          (d i : Int)) = ((((ψ₁ i % (d i : Int)).toNat + (ψ₂ i % (d i : Int)).toNat) % d i : Nat) : Int) :=
        (Int.natCast_emod _ _).symm
      rw [hmod_nat]
      omega
    rw [hadd, hnat]

private theorem uct_torsion_free_vanishing (b : Nat) (d : Fin 0 → Nat)
    (ψ₁ ψ₂ : Fin 0 → Int) : Ext1Rel b 0 d ψ₁ ψ₂ :=
  ⟨fun _ => 0, fun i => Fin.elim0 i⟩

private theorem subgroup_torsion_free (NS H2 : AbGroup) (ι : AbHom NS H2)
    (hinj : ∀ x y, ι.toFun x = ι.toFun y → x = y) (htf : IsTorsionFree H2) :
    IsTorsionFree NS := by
  intro n hn x hx
  apply hinj
  rw [abHom_map_zero]
  apply htf n hn (ι.toFun x)
  change nsmul H2 n (ι.toFun x) = H2.zero
  rw [← abHom_map_nsmul, hx, abHom_map_zero]

/-! ## 5. Number-Theoretic Foundations: Bézout, Euclid, Binomial Theorem, Fermat -/

private theorem gcd_step (a b : Nat) :
    Nat.gcd a b = Nat.gcd b (a % b) := by
  rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

private theorem bezout_aux : ∀ b a : Nat,
    ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      rw [Nat.gcd_zero_right]
      omega
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      have hrem : a % b < b := Nat.mod_lt a hbpos
      obtain ⟨u', v', huv⟩ := ih (a % b) hrem b
      refine ⟨v', u' - v' * ((a / b : Nat) : Int), ?_⟩
      rw [gcd_step a b, ← huv]
      have hdiv : (a : Int) = ((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        rw [Nat.mul_comm] at h
        omega
      have h1 : v' * (a : Int) + (u' - v' * ((a / b : Nat) : Int)) * (b : Int) =
          v' * (((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int)) +
            (u' * (b : Int) - v' * ((a / b : Nat) : Int) * (b : Int)) := by
        rw [← hdiv, Int.sub_mul]
      rw [h1, Int.mul_add, ← Int.mul_assoc]
      omega

private theorem mod_inv_of_gcd_one (p n : Nat) (hp : 2 ≤ p) (hgcd : Nat.gcd n p = 1) :
    ∃ u : Nat, u < p ∧ (u * n) % p = 1 := by
  obtain ⟨u0, v0, huv⟩ := bezout_aux p n
  rw [hgcd] at huv
  have hppos : (0 : Int) < (p : Int) := by omega
  let r : Int := u0 % (p : Int)
  have hr_nn : 0 ≤ r := Int.emod_nonneg u0 (Int.ne_of_gt hppos)
  have hr_lt : r < (p : Int) := Int.emod_lt_of_pos u0 hppos
  refine ⟨r.toNat, by omega, ?_⟩
  have hrcast : (r.toNat : Int) = r := by omega
  have hmod1 : (r * (n : Int)) % (p : Int) = (u0 * (n : Int)) % (p : Int) := by
    change ((u0 % (p : Int)) * (n : Int)) % (p : Int) = (u0 * (n : Int)) % (p : Int)
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hmod2 : (u0 * (n : Int)) % (p : Int) = 1 := by
    have heq : u0 * (n : Int) = 1 + (p : Int) * (-v0) := by
      have hm : (p : Int) * (-v0) = -(v0 * (p : Int)) := by rw [Int.mul_neg, Int.mul_comm]
      omega
    rw [heq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hmod3 : (((r.toNat * n) % p : Nat) : Int) = (r * (n : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul, hrcast]
  rw [hmod1, hmod2] at hmod3
  omega

private theorem modPow_eq_pow_mod (p a k : Nat) :
    modPow p a k = (a ^ k) % p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (modPow p a k * a) % p = (a ^ (k + 1)) % p
    rw [ih, Nat.pow_succ, Nat.mod_mul_mod]

/-! ## 6. Part (4): Prime-to-`p` Kummer Separability (Étale Cover) -/

private theorem kummer_prime_to_p_separable (p n : Nat) (hp : IsPrimeNat p) (hn : 1 ≤ n)
    (hgcd : Nat.gcd n p = 1) :
    ∃ u : Nat, u < p ∧ (u * n) % p = 1 ∧
      ∀ t : Nat,
        ((u : Int) * ((t : Int) * kummerDerivEval p n t - (n : Int) * kummerPolyEval p n t)) %
          (p : Int) = 1 := by
  obtain ⟨u, hult, hun⟩ := mod_inv_of_gcd_one p n hp.1 hgcd
  refine ⟨u, hult, hun, fun t => ?_⟩
  cases n with
  | zero => exact False.elim (by omega)
  | succ k =>
    have hppos : (0 : Int) < (p : Int) := by have := hp.1; omega
    dsimp only [kummerDerivEval, kummerPolyEval]
    have hpow : ((modPow p t (k + 1) : Nat) : Int) % (p : Int) =
        (((modPow p t k : Nat) : Int) * (t : Int)) % (p : Int) := by
      change ((((modPow p t k * t) % p : Nat) : Int)) % (p : Int) = _
      rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
    have hinner :
        ((t : Int) * ((((k + 1 : Nat) : Int) * (modPow p t k : Int)) % (p : Int)) -
          ((k + 1 : Nat) : Int) * (((modPow p t (k + 1) : Int) - 1) % (p : Int))) % (p : Int) =
        ((k + 1 : Nat) : Int) % (p : Int) := by
      rw [Int.sub_emod, Int.mul_emod (t : Int), Int.emod_emod, ← Int.mul_emod (t : Int),
        Int.mul_emod ((k + 1 : Nat) : Int), Int.emod_emod, ← Int.mul_emod ((k + 1 : Nat) : Int),
        ← Int.sub_emod]
      have hterm :
          (t : Int) * (((k + 1 : Nat) : Int) * (modPow p t k : Int)) -
            ((k + 1 : Nat) : Int) * ((modPow p t (k + 1) : Int) - 1) =
          ((k + 1 : Nat) : Int) * (((modPow p t k : Int) * (t : Int)) - (modPow p t (k + 1) : Int)) +
            ((k + 1 : Nat) : Int) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one, ← Int.mul_assoc (t : Int),
          Int.mul_comm (t : Int) ((k + 1 : Nat) : Int), Int.mul_assoc ((k + 1 : Nat) : Int),
          Int.mul_comm (t : Int) (modPow p t k : Int)]
        omega
      rw [hterm, Int.add_emod, Int.mul_emod ((k + 1 : Nat) : Int),
        Int.sub_emod ((modPow p t k : Int) * (t : Int)), ← hpow,
        Int.sub_self, Int.zero_emod, Int.mul_zero, Int.zero_emod, Int.zero_add, Int.emod_emod]
    rw [Int.mul_emod (u : Int), hinner, ← Int.mul_emod (u : Int)]
    have hcast : ((u : Int) * ((k + 1 : Nat) : Int)) % (p : Int) = (((u * (k + 1)) % p : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_emod]
    rw [hcast, hun]
    rfl

/-! ## 7. Part (5): Characteristic-`p` Failure at `n = p` & Fermat's Little Theorem -/

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binom n n + binom n (n + 1) = 1
    have hgt : ∀ m j, m < j → binom m j = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ hj)
        | succ j => rfl
      | succ m ihm =>
        intro j hj
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ hj)
        | succ j =>
          change binom m j + binom m (j + 1) = 0
          rw [ihm j (by omega), ihm (j + 1) (by omega)]
    rw [ih, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem binom_absorb : ∀ n k : Nat,
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => decide
    | succ k =>
      change (k + 2) * (binom 0 (k + 1) + binom 0 (k + 2)) = 1 * binom 0 (k + 1)
      rfl
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      change 1 * (binom (n + 1) 0 + binom (n + 1) 1) = (n + 2) * binom (n + 1) 0
      have h1 : 1 * binom (n + 1) 1 = (n + 1) * binom n 0 := ih 0
      rw [binom_zero] at h1 ⊢
      omega
    | succ k =>
      change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
        (n + 2) * (binom n k + binom n (k + 1))
      have h1 := ih k
      have h2 := ih (k + 1)
      have hstep : (k + 2) * binom (n + 1) (k + 1) =
          (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        rw [Nat.succ_mul]
      rw [Nat.mul_add, hstep, h1, h2]
      have h3 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      rw [h3]
      have h4 : (n + 2) * (binom n k + binom n (k + 1)) =
          (n + 1) * binom n k + (n + 1) * binom n (k + 1) + (binom n k + binom n (k + 1)) := by
        rw [Nat.succ_mul (n + 1), Nat.mul_add]
      rw [h4]
      omega

private theorem euclid_prime_dvd {p a b : Nat} (hp : IsPrimeNat p)
    (hdvd : p ∣ a * b) (hna : ¬ p ∣ a) : p ∣ b := by
  have hgcd : Nat.gcd a p = 1 := by
    have hdivp : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
    rcases hp.2 (Nat.gcd a p) hdivp with h1 | h2
    · exact h1
    · exfalso
      apply hna
      rw [← h2]
      exact Nat.gcd_dvd_left a p
  obtain ⟨u, v, huv⟩ := bezout_aux p a
  rw [hgcd] at huv
  obtain ⟨q, hq⟩ := hdvd
  have hmul : (b : Int) = (p : Int) * (u * (q : Int) + v * (b : Int)) := by
    have h1 : (u * (a : Int) + v * (p : Int)) * (b : Int) = 1 * (b : Int) :=
      congrArg (fun z : Int => z * (b : Int)) huv
    rw [Int.one_mul, Int.add_mul, Int.mul_assoc, ← Int.natCast_mul, hq, Int.natCast_mul] at h1
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (p : Int) u, Int.mul_assoc u,
      ← Int.mul_assoc (p : Int) v, Int.mul_comm (p : Int) v]
    exact h1.symm
  have hmod : (b : Int) % (p : Int) = 0 := by
    rw [hmul, Int.mul_emod_right]
  have hnat : b % p = 0 := by
    have hcast : ((b % p : Nat) : Int) = (b : Int) % (p : Int) := Int.natCast_emod b p
    rw [hmod] at hcast
    omega
  exact Nat.dvd_of_mod_eq_zero hnat

private theorem prime_dvd_binom {p k : Nat} (hp : IsPrimeNat p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => exact False.elim (by have := hp.1; omega)
  | succ p' =>
    cases k with
    | zero => exact False.elim (by omega)
    | succ k' =>
      have habs := binom_absorb p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) :=
        ⟨binom p' k', habs⟩
      have hnk : ¬ (p' + 1) ∣ (k' + 1) := by
        intro h
        have hle := Nat.le_of_dvd (Nat.succ_pos k') h
        omega
      exact euclid_prime_dvd hp hdvd hnk

private def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

private theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun k => f k + g k) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natSum n (fun k => f k + g k) + (f n + g n) =
      (natSum n f + f n) + (natSum n g + g n)
    rw [ih]
    omega

private theorem natSum_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    natSum n (fun k => f k * c) = natSum n f * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ n ih =>
    change natSum n (fun k => f k * c) + f n * c = (natSum n f + f n) * c
    rw [ih, Nat.add_mul]

private theorem natSum_shift (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = f 0 + natSum n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
    change 0 + f 0 = f 0 + 0
    omega
  | succ n ih =>
    change natSum (n + 1) f + f (n + 1) = f 0 + (natSum n (fun k => f (k + 1)) + f (n + 1))
    rw [ih]
    omega

private theorem natSum_dvd (p : Nat) : ∀ n (f : Nat → Nat),
    (∀ k, k < n → p ∣ f k) → p ∣ natSum n f
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, f, h => by
    change p ∣ natSum n f + f n
    have h1 := natSum_dvd p n f (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have h2 := h n (Nat.lt_succ_self n)
    exact Nat.dvd_add h1 h2

private theorem binomial_theorem (a : Nat) : ∀ n : Nat,
    (a + 1) ^ n = natSum (n + 1) (fun k => binom n k * a ^ k)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, binomial_theorem a n, Nat.mul_add, Nat.mul_one]
    have h1 : natSum (n + 1) (fun k => binom n k * a ^ k) * a =
        natSum (n + 1) (fun k => binom n k * a ^ (k + 1)) := by
      rw [← natSum_mul_right]
      have hcongr : ∀ m (f g : Nat → Nat), (∀ k, k < m → f k = g k) → natSum m f = natSum m g := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
          intro f g hfg
          change natSum m f + f m = natSum m g + g m
          rw [ihm f g (fun k hk => hfg k (Nat.lt_trans hk (Nat.lt_succ_self m))),
            hfg m (Nat.lt_succ_self m)]
      exact hcongr (n + 1) _ _ (fun k _ => by rw [Nat.mul_assoc, ← Nat.pow_succ])
    rw [h1]
    change natSum (n + 1) (fun k => binom n k * a ^ (k + 1)) +
        natSum (n + 1) (fun k => binom n k * a ^ k) =
      natSum (n + 1) (fun k => binom (n + 1) k * a ^ k) +
        binom (n + 1) (n + 1) * a ^ (n + 1)
    rw [natSum_shift n (fun k => binom (n + 1) k * a ^ k),
      natSum_shift n (fun k => binom n k * a ^ k)]
    change (natSum n (fun k => binom n k * a ^ (k + 1)) + binom n n * a ^ (n + 1)) +
        (binom n 0 * a ^ 0 + natSum n (fun k => binom n (k + 1) * a ^ (k + 1))) =
      (binom (n + 1) 0 * a ^ 0 +
        natSum n (fun k => (binom n k + binom n (k + 1)) * a ^ (k + 1))) +
        binom (n + 1) (n + 1) * a ^ (n + 1)
    have hsplit : natSum n (fun k => (binom n k + binom n (k + 1)) * a ^ (k + 1)) =
        natSum n (fun k => binom n k * a ^ (k + 1)) +
        natSum n (fun k => binom n (k + 1) * a ^ (k + 1)) := by
      have hadd := natSum_add n (fun k => binom n k * a ^ (k + 1))
        (fun k => binom n (k + 1) * a ^ (k + 1))
      rw [← hadd]
      have hcongr : ∀ m (f g : Nat → Nat), (∀ k, k < m → f k = g k) → natSum m f = natSum m g := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
          intro f g hfg
          change natSum m f + f m = natSum m g + g m
          rw [ihm f g (fun k hk => hfg k (Nat.lt_trans hk (Nat.lt_succ_self m))),
            hfg m (Nat.lt_succ_self m)]
      exact hcongr n _ _ (fun k _ => Nat.add_mul _ _ _)
    rw [hsplit, binom_self n, binom_self (n + 1), binom_zero n, binom_zero (n + 1), Nat.pow_zero]
    omega

private theorem fermat_little_mod (p : Nat) (hp : IsPrimeNat p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    cases p with
    | zero => exact False.elim (by have := hp.1; omega)
    | succ p' =>
      rw [Nat.zero_pow (Nat.succ_pos p')]
  | succ a ih =>
    rw [binomial_theorem a p]
    cases p with
    | zero => exact False.elim (by have := hp.1; omega)
    | succ p' =>
      change (natSum (p' + 1) (fun k => binom (p' + 1) k * a ^ k) +
          binom (p' + 1) (p' + 1) * a ^ (p' + 1)) % (p' + 1) = (a + 1) % (p' + 1)
      rw [natSum_shift p' (fun k => binom (p' + 1) k * a ^ k), binom_self (p' + 1), Nat.one_mul]
      have hmid : (p' + 1) ∣ natSum p' (fun k => binom (p' + 1) (k + 1) * a ^ (k + 1)) := by
        apply natSum_dvd
        intro k hk
        exact Nat.dvd_mul_right_of_dvd (prime_dvd_binom hp (Nat.succ_pos k) (by omega)) _
      obtain ⟨q, hq⟩ := hmid
      rw [hq]
      change ((1 * 1 + (p' + 1) * q) + a ^ (p' + 1)) % (p' + 1) = (a + 1) % (p' + 1)
      have hrearr : (1 * 1 + (p' + 1) * q) + a ^ (p' + 1) = (a ^ (p' + 1) + 1) + (p' + 1) * q := by
        omega
      rw [hrearr, Nat.add_mul_mod_self_left, Nat.add_mod, ih, ← Nat.add_mod]

private theorem char_p_failure_at_p (p : Nat) (hp : IsPrimeNat p) :
    (∀ t : Nat, kummerDerivEval p p t = 0) ∧
    (∀ a : Nat, modPow p a p = 1 ↔ a % p = 1) := by
  constructor
  · intro t
    cases p with
    | zero => exact False.elim (by have := hp.1; omega)
    | succ k =>
      dsimp only [kummerDerivEval]
      exact Int.mul_emod_right ((k + 1 : Nat) : Int) (modPow (k + 1) t k : Int)
  · intro a
    rw [modPow_eq_pow_mod, fermat_little_mod p hp a]

/-! ## 8. Part (6): Characteristic-2 Supersingular Enriques Fiber Witness -/

private theorem char2_enriques_fiber_witness :
    (dualF2Eps ≠ dualF2Zero ∧ dualF2Mul dualF2Eps dualF2Eps = dualF2Zero) ∧
    (dualF2T ≠ dualF2One ∧ dualF2Mul dualF2T dualF2T = dualF2One) ∧
    (∃ φ₀ : DualF2 → Bool, IsDualF2Hom φ₀ ∧ ∀ φ : DualF2 → Bool, IsDualF2Hom φ → φ = φ₀) ∧
    (∃ _ : ShortExactSeq trivialAbGroup (zmodAbGroup 2 (by decide)) (zmodAbGroup 2 (by decide)),
      (∀ f : AbHom trivialAbGroup (zmodAbGroup 2 (by decide)),
        ∀ g : trivialAbGroup.Carrier, f.toFun g = (zmodAbGroup 2 (by decide)).zero) ∧
      ¬ HasNoNTorsion (zmodAbGroup 2 (by decide)) 2) := by
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ?_, ?_⟩
  · refine ⟨fun x => x.1, ?_, ?_⟩
    · refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro φ ⟨h0, h1, hadd, hmul⟩
      have heps : φ dualF2Eps = false := by
        have hsq := hmul dualF2Eps dualF2Eps
        have hnil : dualF2Mul dualF2Eps dualF2Eps = dualF2Zero := rfl
        rw [hnil, h0] at hsq
        cases hv : φ dualF2Eps
        · rfl
        · rw [hv] at hsq; exact Bool.noConfusion hsq
      have ht : φ dualF2T = true := by
        have hsum : dualF2Add dualF2One dualF2Eps = dualF2T := rfl
        rw [← hsum, hadd, h1, heps]
        rfl
      funext ⟨a, b⟩
      cases a <;> cases b
      · exact h0
      · exact heps
      · exact h1
      · exact ht
  · let z2 := zmodAbGroup 2 (by decide)
    let ses : ShortExactSeq trivialAbGroup z2 z2 := {
      inj := { toFun := fun _ => z2.zero, map_add := fun _ _ => rfl }
      surj := { toFun := fun x => x, map_add := fun _ _ => rfl }
      inj_injective := fun a₁ a₂ _ => by cases a₁; cases a₂; rfl
      surj_surjective := fun c => ⟨c, rfl⟩
      exact_im_eq_ker := fun b =>
        ⟨fun hb => ⟨PUnit.unit, hb.symm⟩, fun ⟨_, ha⟩ => ha.symm⟩
    }
    refine ⟨ses, ?_, ?_⟩
    · intro f g
      cases g
      exact abHom_map_zero f
    · intro hno
      have h1 : IsNTorsion z2 2 ⟨1, by decide⟩ := by apply Fin.ext; decide
      have heq := hno ⟨1, by decide⟩ h1
      have hval : (1 : Nat) = 0 := congrArg Fin.val heq
      omega

end OMA.P_mo_310634

theorem OMA.solution : type_of% @OMA.S_mo_310634.main :=
  ⟨OMA.P_mo_310634.snake_lemma_torsion,
   OMA.P_mo_310634.kummer_homology_criterion,
   OMA.P_mo_310634.uct_ext1_iso,
   OMA.P_mo_310634.uct_torsion_free_vanishing,
   OMA.P_mo_310634.subgroup_torsion_free,
   OMA.P_mo_310634.kummer_prime_to_p_separable,
   OMA.P_mo_310634.char_p_failure_at_p,
   OMA.P_mo_310634.char2_enriques_fiber_witness⟩
