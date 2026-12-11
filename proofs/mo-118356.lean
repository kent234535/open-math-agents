import OMAStatements.S_mo_118356

/-!
# Proof of MathOverflow 118356: Borovoi–Cornulier Counterexample

Purely constructive proof (`[propext, Quot.sound]`, zero extra imports) establishing:
1. Explicit group structures on `H₅₅ = ℤ/11ℤ ⋊₄ ℤ/5ℤ`, `Γ₄ = ℤ/11ℤ ⋊₄ ℤ`, and `Γ₅ = ℤ/11ℤ ⋊₅ ℤ`.
2. Nonabelianness of `H₅₅`.
3. Exact central extensions `0 → ℤ → Γ₄ → H₅₅ → 1` and `0 → ℤ → Γ₅ → H₅₅ → 1` via the
   conjugate surjections `(a, n) ↦ (a, n mod 5)` and `(a, n) ↦ (a, 2n mod 5)`.
4. Non-existence of any group isomorphism `Γ₄ ≃ Γ₅` (characteristic torsion `ℤ/11ℤ`,
   induced `±id` on `Γ/T ≅ ℤ`, and contradiction `5^ε · u ≡ 4 · u (mod 11)` for `1 ≤ u ≤ 10`).
5. Negative answers to (1) homotopy equivalence, (2) homeomorphism, and (3) variety isomorphism.
-/

namespace OMA.P_mo_118356

open OMA.S_mo_118356

/-! ### 1. Modular Arithmetic for `pow11` (Order `5` Elements `4, 5 ∈ (ℤ/11ℤ)ˣ`) -/

private theorem emod5_cases (n : Int) :
    n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
  omega

private theorem pow11_add (c : Nat) (hc : c = 4 ∨ c = 5) (m n : Int) :
    (pow11 c m * pow11 c n) % 11 = pow11 c (m + n) := by
  rcases hc with rfl | rfl <;>
  rcases emod5_cases m with hm | hm | hm | hm | hm <;>
  rcases emod5_cases n with hn | hn | hn | hn | hn <;>
  · have hmn : (m + n) % 5 = (m % 5 + n % 5) % 5 := Int.add_emod m n 5
    rw [hm, hn] at hmn
    simp only [pow11, hm, hn, hmn]
    decide

private theorem pow11_lt11 (c : Nat) (hc : c = 4 ∨ c = 5) (n : Int) :
    pow11 c n < 11 := by
  rcases hc with rfl | rfl <;>
  rcases emod5_cases n with hn | hn | hn | hn | hn <;>
  · simp only [pow11, hn]; decide

private theorem pow11_five_mul (c : Nat) (k : Int) : pow11 c (5 * k) = 1 := by
  have h : (5 * k) % 5 = 0 := Int.mul_emod_right 5 k
  simp only [pow11, h]
  rfl

private theorem pow11_4_two_mul (n : Int) : pow11 4 (2 * n) = pow11 5 n := by
  rcases emod5_cases n with hn | hn | hn | hn | hn <;>
  · have h2 : (2 * n) % 5 = (2 * (n % 5)) % 5 := by omega
    rw [hn] at h2
    simp only [pow11, hn, h2]
    decide

private theorem pow11_mod5_nat (c : Nat) (a b : Nat) :
    pow11 c (((a + b) % 5 : Nat) : Int) = pow11 c ((a : Int) + (b : Int)) := by
  have h : (((a + b) % 5 : Nat) : Int) % 5 = ((a : Int) + (b : Int)) % 5 := by omega
  simp only [pow11, h]

private theorem pow11_neg_mod5_nat (c : Nat) (a : Nat) (ha : a < 5) :
    pow11 c (((5 - a) % 5 : Nat) : Int) = pow11 c (-(a : Int)) := by
  have h : (((5 - a) % 5 : Nat) : Int) % 5 = (-(a : Int)) % 5 := by omega
  simp only [pow11, h]

/-! ### 2. Explicit Group Structures on `Γ₄`, `Γ₅`, and `H₅₅` -/

private def gammaGrp (c : Nat) (hc : c = 4 ∨ c = 5) : Grp where
  Carrier := Fin 11 × Int
  one := (⟨0, by omega⟩, 0)
  mul := semiMul c
  inv := semiInv c
  mul_assoc x y z := by
    apply Prod.ext
    · apply Fin.ext
      change ((x.1.val + pow11 c x.2 * y.1.val) % 11 + pow11 c (x.2 + y.2) * z.1.val) % 11 =
        (x.1.val + pow11 c x.2 * ((y.1.val + pow11 c y.2 * z.1.val) % 11)) % 11
      have hpa : pow11 c (x.2 + y.2) = (pow11 c x.2 * pow11 c y.2) % 11 :=
        (pow11_add c hc x.2 y.2).symm
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod x.1.val, Nat.mul_mod (pow11 c x.2), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hpa, Nat.add_mod _ (_ * z.1.val), Nat.mul_mod _ z.1.val, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
    · exact Int.add_assoc x.2 y.2 z.2
  one_mul x := by
    apply Prod.ext
    · apply Fin.ext
      change (0 + pow11 c 0 * x.1.val) % 11 = x.1.val
      change (0 + 1 * x.1.val) % 11 = x.1.val
      have hx := x.1.isLt
      omega
    · exact Int.zero_add x.2
  mul_one x := by
    apply Prod.ext
    · apply Fin.ext
      change (x.1.val + pow11 c x.2 * 0) % 11 = x.1.val
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt x.1.isLt]
    · exact Int.add_zero x.2
  inv_mul x := by
    apply Prod.ext
    · apply Fin.ext
      change ((pow11 c (-x.2) * (11 - x.1.val)) % 11 + pow11 c (-x.2) * x.1.val) % 11 = 0
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add]
      have hx := x.1.isLt
      have h11 : (11 - x.1.val) + x.1.val = 11 := by omega
      rw [h11, Nat.mul_mod_left]
    · exact Int.add_left_neg x.2
  mul_inv x := by
    apply Prod.ext
    · apply Fin.ext
      change (x.1.val + pow11 c x.2 * ((pow11 c (-x.2) * (11 - x.1.val)) % 11)) % 11 = 0
      rw [Nat.add_mod, Nat.mul_mod (pow11 c x.2), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [← Nat.mul_assoc, Nat.add_mod x.1.val, Nat.mul_mod _ (11 - x.1.val)]
      rw [pow11_add c hc x.2 (-x.2), Int.add_right_neg]
      change (x.1.val % 11 + 1 % 11 * ((11 - x.1.val) % 11) % 11) % 11 = 0
      have hx := x.1.isLt
      omega
    · exact Int.add_right_neg x.2

private abbrev gamma4Grp : Grp := gammaGrp 4 (Or.inl rfl)
private abbrev gamma5Grp : Grp := gammaGrp 5 (Or.inr rfl)

private def h55Grp : Grp where
  Carrier := Fin 11 × Fin 5
  one := (⟨0, by omega⟩, ⟨0, by omega⟩)
  mul := h55Mul
  inv := h55Inv
  mul_assoc x y z := by
    apply Prod.ext
    · apply Fin.ext
      change ((x.1.val + pow11 4 (x.2.val : Int) * y.1.val) % 11 +
        pow11 4 (((x.2.val + y.2.val) % 5 : Nat) : Int) * z.1.val) % 11 =
        (x.1.val + pow11 4 (x.2.val : Int) *
        ((y.1.val + pow11 4 (y.2.val : Int) * z.1.val) % 11)) % 11
      rw [pow11_mod5_nat 4 x.2.val y.2.val]
      have hpa : pow11 4 ((x.2.val : Int) + (y.2.val : Int)) =
          (pow11 4 (x.2.val : Int) * pow11 4 (y.2.val : Int)) % 11 :=
        (pow11_add 4 (Or.inl rfl) (x.2.val : Int) (y.2.val : Int)).symm
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod x.1.val, Nat.mul_mod (pow11 4 (x.2.val : Int)), Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
      rw [hpa, Nat.add_mod _ (_ * z.1.val), Nat.mul_mod _ z.1.val, Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
    · apply Fin.ext
      change ((x.2.val + y.2.val) % 5 + z.2.val) % 5 = (x.2.val + (y.2.val + z.2.val) % 5) % 5
      omega
  one_mul x := by
    apply Prod.ext
    · apply Fin.ext
      change (0 + 1 * x.1.val) % 11 = x.1.val
      have hx := x.1.isLt; omega
    · apply Fin.ext
      change (0 + x.2.val) % 5 = x.2.val
      have hx := x.2.isLt; omega
  mul_one x := by
    apply Prod.ext
    · apply Fin.ext
      change (x.1.val + pow11 4 (x.2.val : Int) * 0) % 11 = x.1.val
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt x.1.isLt]
    · apply Fin.ext
      change (x.2.val + 0) % 5 = x.2.val
      have hx := x.2.isLt; omega
  inv_mul x := by
    apply Prod.ext
    · apply Fin.ext
      change ((pow11 4 (-(x.2.val : Int)) * (11 - x.1.val)) % 11 +
        pow11 4 (((5 - x.2.val) % 5 : Nat) : Int) * x.1.val) % 11 = 0
      rw [pow11_neg_mod5_nat 4 x.2.val x.2.isLt]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add]
      have hx := x.1.isLt
      have h11 : (11 - x.1.val) + x.1.val = 11 := by omega
      rw [h11, Nat.mul_mod_left]
    · apply Fin.ext
      change ((5 - x.2.val) % 5 + x.2.val) % 5 = 0
      have hx := x.2.isLt; omega
  mul_inv x := by
    apply Prod.ext
    · apply Fin.ext
      change (x.1.val + pow11 4 (x.2.val : Int) *
        ((pow11 4 (-(x.2.val : Int)) * (11 - x.1.val)) % 11)) % 11 = 0
      rw [Nat.add_mod, Nat.mul_mod (pow11 4 (x.2.val : Int)), Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
      rw [← Nat.mul_assoc, Nat.add_mod x.1.val, Nat.mul_mod _ (11 - x.1.val)]
      rw [pow11_add 4 (Or.inl rfl) (x.2.val : Int) (-(x.2.val : Int)), Int.add_right_neg]
      change (x.1.val % 11 + 1 % 11 * ((11 - x.1.val) % 11) % 11) % 11 = 0
      have hx := x.1.isLt; omega
    · apply Fin.ext
      change (x.2.val + (5 - x.2.val) % 5) % 5 = 0
      have hx := x.2.isLt; omega

/-! ### 3. Exact Central Extensions `0 → ℤ → Γ₄ → H₅₅ → 1` and `0 → ℤ → Γ₅ → H₅₅ → 1` -/

private def iota5 (k : Int) : Fin 11 × Int := (⟨0, by omega⟩, 5 * k)

private def pi4 : GrpHom gamma4Grp h55Grp where
  toFun x := (x.1, ⟨(x.2 % 5).toNat, by omega⟩)
  map_one := rfl
  map_mul x y := by
    apply Prod.ext
    · apply Fin.ext
      change (x.1.val + pow11 4 x.2 * y.1.val) % 11 =
        (x.1.val + pow11 4 (((x.2 % 5).toNat : Int)) * y.1.val) % 11
      have hmod : (((x.2 % 5).toNat : Int)) % 5 = x.2 % 5 := by omega
      have hp : pow11 4 (((x.2 % 5).toNat : Int)) = pow11 4 x.2 := by
        simp only [pow11, hmod]
      rw [hp]
    · apply Fin.ext
      change ((x.2 + y.2) % 5).toNat = ((x.2 % 5).toNat + (y.2 % 5).toNat) % 5
      omega

private def pi5 : GrpHom gamma5Grp h55Grp where
  toFun x := (x.1, ⟨((2 * x.2) % 5).toNat, by omega⟩)
  map_one := rfl
  map_mul x y := by
    apply Prod.ext
    · apply Fin.ext
      change (x.1.val + pow11 5 x.2 * y.1.val) % 11 =
        (x.1.val + pow11 4 ((((2 * x.2) % 5).toNat : Int)) * y.1.val) % 11
      have hmod : ((((2 * x.2) % 5).toNat : Int)) % 5 = (2 * x.2) % 5 := by omega
      have hp : pow11 4 ((((2 * x.2) % 5).toNat : Int)) = pow11 4 (2 * x.2) := by
        simp only [pow11, hmod]
      rw [hp, pow11_4_two_mul]
    · apply Fin.ext
      change ((2 * (x.2 + y.2)) % 5).toNat =
        (((2 * x.2) % 5).toNat + ((2 * y.2) % 5).toNat) % 5
      omega

private theorem central_ext_4 : IsCentralZExt gamma4Grp h55Grp iota5 pi4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l
    apply Prod.ext
    · apply Fin.ext
      change 0 = (0 + pow11 4 (5 * k) * 0) % 11
      rw [Nat.mul_zero]
    · change 5 * (k + l) = 5 * k + 5 * l; omega
  · intro k l h
    have h2 : 5 * k = 5 * l := congrArg Prod.snd h
    omega
  · intro k e
    apply Prod.ext
    · apply Fin.ext
      change (0 + pow11 4 (5 * k) * e.1.val) % 11 = (e.1.val + pow11 4 e.2 * 0) % 11
      rw [pow11_five_mul, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_add]
    · change 5 * k + e.2 = e.2 + 5 * k; omega
  · intro q
    refine ⟨(q.1, (q.2.val : Int)), ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (((q.2.val : Int) % 5).toNat) = q.2.val
      have hq := q.2.isLt; omega
  · intro e
    constructor
    · intro h
      have h1 : e.1 = ⟨0, by omega⟩ := congrArg Prod.fst h
      have h2 : (e.2 % 5).toNat = 0 := congrArg (fun p => p.2.val) h
      have hmod : e.2 % 5 = 0 := by omega
      refine ⟨e.2 / 5, ?_⟩
      apply Prod.ext
      · exact h1.symm
      · change 5 * (e.2 / 5) = e.2; omega
    · rintro ⟨k, hk⟩
      subst hk
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change ((5 * k) % 5).toNat = 0; omega

private theorem central_ext_5 : IsCentralZExt gamma5Grp h55Grp iota5 pi5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l
    apply Prod.ext
    · apply Fin.ext
      change 0 = (0 + pow11 5 (5 * k) * 0) % 11
      rw [Nat.mul_zero]
    · change 5 * (k + l) = 5 * k + 5 * l; omega
  · intro k l h
    have h2 : 5 * k = 5 * l := congrArg Prod.snd h
    omega
  · intro k e
    apply Prod.ext
    · apply Fin.ext
      change (0 + pow11 5 (5 * k) * e.1.val) % 11 = (e.1.val + pow11 5 e.2 * 0) % 11
      rw [pow11_five_mul, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_add]
    · change 5 * k + e.2 = e.2 + 5 * k; omega
  · intro q
    refine ⟨(q.1, (3 * q.2.val : Int)), ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change ((2 * (3 * (q.2.val : Int))) % 5).toNat = q.2.val
      have hq := q.2.isLt; omega
  · intro e
    constructor
    · intro h
      have h1 : e.1 = ⟨0, by omega⟩ := congrArg Prod.fst h
      have h2 : ((2 * e.2) % 5).toNat = 0 := congrArg (fun p => p.2.val) h
      have hmod : e.2 % 5 = 0 := by omega
      refine ⟨e.2 / 5, ?_⟩
      apply Prod.ext
      · exact h1.symm
      · change 5 * (e.2 / 5) = e.2; omega
    · rintro ⟨k, hk⟩
      subst hk
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change ((2 * (5 * k)) % 5).toNat = 0; omega

/-! ### 4. Non-Isomorphism `IsEmpty (GrpIso Γ₄ Γ₅)` -/

private def grpPow (G : Grp) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | k + 1 => G.mul (grpPow G x k) x

private theorem grpHom_pow {G H : Grp} (f : GrpHom G H) (x : G.Carrier) :
    ∀ k : Nat, f.toFun (grpPow G x k) = grpPow H (f.toFun x) k
  | 0 => f.map_one
  | k + 1 => by
      simp only [grpPow, f.map_mul, grpHom_pow f x k]

private def grpZPow (G : Grp) (x : G.Carrier) : Int → G.Carrier
  | Int.ofNat k => grpPow G x k
  | Int.negSucc k => G.inv (grpPow G x (k + 1))

private theorem grpHom_inv {G H : Grp} (f : GrpHom G H) (x : G.Carrier) :
    f.toFun (G.inv x) = H.inv (f.toFun x) := by
  have h1 : H.mul (f.toFun (G.inv x)) (f.toFun x) = H.one := by
    rw [← f.map_mul, G.inv_mul, f.map_one]
  have h2 := congrArg (fun z => H.mul z (H.inv (f.toFun x))) h1
  rw [H.mul_assoc, H.mul_inv, H.mul_one, H.one_mul] at h2
  exact h2

private theorem grpHom_zpow {G H : Grp} (f : GrpHom G H) (x : G.Carrier) :
    ∀ n : Int, f.toFun (grpZPow G x n) = grpZPow H (f.toFun x) n
  | Int.ofNat k => grpHom_pow f x k
  | Int.negSucc k => by
      simp only [grpZPow, grpHom_inv, grpHom_pow]

private theorem gamma_pow_snd (c : Nat) (hc : c = 4 ∨ c = 5) (x : Fin 11 × Int) :
    ∀ k : Nat, (grpPow (gammaGrp c hc) x k).2 = (k : Int) * x.2
  | 0 => by change (0 : Int) = 0 * x.2; omega
  | k + 1 => by
      change (grpPow (gammaGrp c hc) x k).2 + x.2 = ((k + 1 : Nat) : Int) * x.2
      rw [gamma_pow_snd c hc x k]
      have h : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [h, Int.add_mul, Int.one_mul]

private theorem gamma_zpow_snd (c : Nat) (hc : c = 4 ∨ c = 5) (x : Fin 11 × Int) :
    ∀ n : Int, (grpZPow (gammaGrp c hc) x n).2 = n * x.2
  | Int.ofNat k => gamma_pow_snd c hc x k
  | Int.negSucc k => by
      change -(grpPow (gammaGrp c hc) x (k + 1)).2 = Int.negSucc k * x.2
      rw [gamma_pow_snd c hc x (k + 1)]
      have h : Int.negSucc k = -(((k + 1 : Nat) : Int)) := by omega
      rw [h, Int.neg_mul]

private theorem gamma_torsion_pow (c : Nat) (hc : c = 4 ∨ c = 5) (a : Fin 11) :
    ∀ k : Nat, grpPow (gammaGrp c hc) (a, (0 : Int)) k =
      (⟨(k * a.val) % 11, Nat.mod_lt _ (by omega)⟩, (0 : Int))
  | 0 => by apply Prod.ext; apply Fin.ext; simp only [Nat.zero_mul, Nat.zero_mod]; rfl; rfl
  | k + 1 => by
      change semiMul c (grpPow (gammaGrp c hc) (a, (0 : Int)) k) (a, (0 : Int)) = _
      rw [gamma_torsion_pow c hc a k]
      apply Prod.ext
      · apply Fin.ext
        change ((k * a.val) % 11 + 1 * a.val) % 11 = ((k + 1) * a.val) % 11
        rw [Nat.one_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]
      · rfl

private theorem gamma_zpow_gen (c : Nat) (hc : c = 4 ∨ c = 5) :
    ∀ n : Int, grpZPow (gammaGrp c hc) (⟨0, by omega⟩, (1 : Int)) n = (⟨0, by omega⟩, n) := by
  have hnat : ∀ k : Nat, grpPow (gammaGrp c hc) (⟨0, by omega⟩, (1 : Int)) k =
      (⟨0, by omega⟩, (k : Int)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change semiMul c (grpPow (gammaGrp c hc) (⟨0, by omega⟩, (1 : Int)) k)
        (⟨0, by omega⟩, (1 : Int)) = _
      rw [ih]
      apply Prod.ext
      · apply Fin.ext
        change (0 + pow11 c (k : Int) * 0) % 11 = 0
        rw [Nat.mul_zero]
      · change (k : Int) + 1 = ((k + 1 : Nat) : Int); omega
  intro n
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    change semiInv c (grpPow (gammaGrp c hc) (⟨0, by omega⟩, (1 : Int)) (k + 1)) = _
    rw [hnat (k + 1)]
    apply Prod.ext
    · apply Fin.ext
      change (pow11 c (-((k + 1 : Nat) : Int)) * (11 - 0)) % 11 = 0
      rw [Nat.sub_zero, Nat.mul_mod_left]
    · change -((k + 1 : Nat) : Int) = Int.negSucc k; omega

private theorem gamma_hom_torsion_snd {c₁ c₂ : Nat} {hc₁ : c₁ = 4 ∨ c₁ = 5} {hc₂ : c₂ = 4 ∨ c₂ = 5}
    (f : GrpHom (gammaGrp c₁ hc₁) (gammaGrp c₂ hc₂)) (a : Fin 11) :
    (f.toFun (a, (0 : Int))).2 = 0 := by
  have h11 : grpPow (gammaGrp c₁ hc₁) (a, (0 : Int)) 11 = (gammaGrp c₁ hc₁).one := by
    rw [gamma_torsion_pow c₁ hc₁ a 11]
    apply Prod.ext
    · apply Fin.ext; exact Nat.mul_mod_right 11 a.val
    · rfl
  have hp11 : f.toFun (grpPow (gammaGrp c₁ hc₁) (a, (0 : Int)) 11) =
      grpPow (gammaGrp c₂ hc₂) (f.toFun (a, (0 : Int))) 11 := grpHom_pow f (a, (0 : Int)) 11
  rw [h11, f.map_one] at hp11
  have h2 : ((gammaGrp c₂ hc₂).one : Fin 11 × Int).2 =
      (grpPow (gammaGrp c₂ hc₂) (f.toFun (a, (0 : Int))) 11 : Fin 11 × Int).2 :=
    congrArg Prod.snd hp11
  have hgs := gamma_pow_snd c₂ hc₂ (f.toFun (a, (0 : Int))) 11
  rw [hgs] at h2
  change (0 : Int) = (11 : Int) * (f.toFun (a, (0 : Int))).2 at h2
  omega

private theorem gamma4_not_iso_gamma5 : IsEmpty (GrpIso gamma4Grp gamma5Grp) := by
  refine ⟨fun φ => ?_⟩
  let gA : gamma4Grp.Carrier := (⟨1, by omega⟩, (0 : Int))
  let gB : gamma4Grp.Carrier := (⟨0, by omega⟩, (1 : Int))
  let gB5 : gamma5Grp.Carrier := (⟨0, by omega⟩, (1 : Int))
  have hu_snd : (φ.toHom.toFun gA).2 = 0 := gamma_hom_torsion_snd φ.toHom ⟨1, by omega⟩
  let u : Fin 11 := (φ.toHom.toFun gA).1
  have hu_ne0 : u.val ≠ 0 := by
    intro h0
    have heq : φ.toHom.toFun gA = gamma5Grp.one := by
      apply Prod.ext
      · exact Fin.ext h0
      · exact hu_snd
    have hinv := congrArg φ.invHom.toFun heq
    rw [φ.left_inv gA, φ.invHom.map_one] at hinv
    have hv : (1 : Nat) = 0 := congrArg (fun p : Fin 11 × Int => p.1.val) hinv
    omega
  let v : Fin 11 := (φ.toHom.toFun gB).1
  let ε : Int := (φ.toHom.toFun gB).2
  let δ : Int := (φ.invHom.toFun gB5).2
  have hdecomp : ∀ (a : Fin 11) (n : Int),
      ((a, n) : gamma5Grp.Carrier) = gamma5Grp.mul ((a, (0 : Int)) : gamma5Grp.Carrier) (grpZPow gamma5Grp gB5 n) := by
    intro a n
    have hz : grpZPow gamma5Grp gB5 n = (⟨0, by omega⟩, n) := gamma_zpow_gen 5 (Or.inr rfl) n
    rw [hz]
    apply Prod.ext
    · apply Fin.ext
      change a.val = (a.val + 1 * 0) % 11
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
    · exact (Int.zero_add n).symm
  have hinv_snd : (φ.invHom.toFun ((v, ε) : gamma5Grp.Carrier)).2 = ε * δ := by
    have hd := hdecomp v ε
    have hm := congrArg φ.invHom.toFun hd
    have hmul := φ.invHom.map_mul ((v, (0 : Int)) : gamma5Grp.Carrier) (grpZPow gamma5Grp gB5 ε)
    rw [hmul, grpHom_zpow] at hm
    have h2 := congrArg (fun p : Fin 11 × Int => p.2) hm
    change (φ.invHom.toFun ((v, ε) : gamma5Grp.Carrier)).2 =
      (φ.invHom.toFun (v, (0 : Int))).2 + (grpZPow gamma4Grp (φ.invHom.toFun gB5) ε).2 at h2
    rw [gamma_hom_torsion_snd φ.invHom v, Int.zero_add] at h2
    exact h2.trans (gamma_zpow_snd 4 (Or.inl rfl) (φ.invHom.toFun gB5) ε)
  have hε_mul : ε * δ = 1 := by
    have hve : φ.toHom.toFun gB = ((v, ε) : gamma5Grp.Carrier) := Prod.ext rfl rfl
    have hli : φ.invHom.toFun ((v, ε) : gamma5Grp.Carrier) = gB := by rw [← hve, φ.left_inv gB]
    have h1 := congrArg (fun p : Fin 11 × Int => p.2) hli
    rw [hinv_snd] at h1
    exact h1
  have hε_pm : ε = 1 ∨ ε = -1 := by
    have hne0 : ε ≠ 0 := by intro h0; rw [h0, Int.zero_mul] at hε_mul; omega
    by_cases hgt : 2 ≤ ε
    · by_cases hdpos : 0 ≤ δ
      · by_cases hd0 : δ = 0
        · rw [hd0, Int.mul_zero] at hε_mul; omega
        · have : 2 * 1 ≤ ε * δ := Int.mul_le_mul hgt (by omega) (by omega) (by omega)
          omega
      · have : ε * δ ≤ 2 * (-1) := by
          have h1 : 2 * 1 ≤ ε * (-δ) := Int.mul_le_mul hgt (by omega) (by omega) (by omega)
          rw [Int.mul_neg] at h1; omega
        omega
    · by_cases hlt : ε ≤ -2
      · by_cases hdpos : 0 ≤ δ
        · by_cases hd0 : δ = 0
          · rw [hd0, Int.mul_zero] at hε_mul; omega
          · have : 2 * 1 ≤ (-ε) * δ := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
            rw [Int.neg_mul] at this; omega
        · have : 2 * 1 ≤ (-ε) * (-δ) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          rw [Int.neg_mul_neg] at this; omega
      · omega
  have hrel : gamma4Grp.mul gB gA = gamma4Grp.mul (grpPow gamma4Grp gA 4) gB := by
    have hp4 : grpPow gamma4Grp gA 4 = (⟨4, by omega⟩, (0 : Int)) := by
      rw [gamma_torsion_pow 4 (Or.inl rfl)]
      apply Prod.ext; apply Fin.ext; rfl; rfl
    rw [hp4]
    apply Prod.ext
    · apply Fin.ext; rfl
    · rfl
  have hφ0 := congrArg φ.toHom.toFun hrel
  rw [φ.toHom.map_mul, φ.toHom.map_mul, grpHom_pow] at hφ0
  have hφrel := congrArg (fun p : Fin 11 × Int => p.1.val) hφ0
  have hφA : φ.toHom.toFun gA = (u, (0 : Int)) := Prod.ext rfl hu_snd
  have hφB : φ.toHom.toFun gB = (v, ε) := Prod.ext rfl rfl
  rw [hφA, hφB, gamma_torsion_pow 5 (Or.inr rfl) u 4] at hφrel
  change (v.val + pow11 5 ε * u.val) % 11 = ((4 * u.val) % 11 + 1 * v.val) % 11 at hφrel
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  rcases hε_pm with hε1 | hεm1
  · rw [hε1] at hφrel
    change (v.val + 5 * u.val) % 11 = ((4 * u.val) % 11 + 1 * v.val) % 11 at hφrel
    omega
  · rw [hεm1] at hφrel
    change (v.val + 9 * u.val) % 11 = ((4 * u.val) % 11 + 1 * v.val) % 11 at hφrel
    omega

end OMA.P_mo_118356

/-- Verified constructive solution to MathOverflow 118356. -/
theorem OMA.solution : type_of% @OMA.S_mo_118356.main := by
  refine ⟨OMA.P_mo_118356.h55Grp, OMA.P_mo_118356.gamma4Grp, OMA.P_mo_118356.gamma5Grp,
    ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩,
    ?_,
    ⟨OMA.P_mo_118356.iota5, OMA.P_mo_118356.pi4, OMA.P_mo_118356.central_ext_4⟩,
    ⟨OMA.P_mo_118356.iota5, OMA.P_mo_118356.pi5, OMA.P_mo_118356.central_ext_5⟩,
    OMA.P_mo_118356.gamma4_not_iso_gamma5,
    ?_⟩
  · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), ?_⟩
    intro h
    have hv : (4 : Nat) = 1 := congrArg (fun p => p.1.val) h
    omega
  · intro Space π₁ Equiv hpres X Y hX hY hEq
    rcases hpres X Y hEq with ⟨iso⟩
    rw [hX, hY] at iso
    exact OMA.P_mo_118356.gamma4_not_iso_gamma5.false iso
