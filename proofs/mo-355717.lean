import OMAStatements.S_mo_355717

open OMA.S_mo_355717

private theorem unoriented_inv_two_torsion (G A : Type) [AddCommGroup G] [AddCommGroup A]
    (ω : G → A) (h2 : ∀ x : G, x + x = 0) (hadd : ∀ x y : G, ω (x + y) = ω x + ω y)
    (x : G) : ω x + ω x = 0 := by
  have h0 : ω 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have hsub := congrArg (fun a => a - ω 0) h
    simp only [sub_self, add_sub_cancel_right] at hsub
    exact hsub.symm
  rw [← hadd x x, h2 x, h0]

private theorem unoriented_int_inv_zero (G : Type) [AddCommGroup G]
    (ω : G → Int) (h2 : ∀ x : G, x + x = 0) (hadd : ∀ x y : G, ω (x + y) = ω x + ω y)
    (x : G) : ω x = 0 := by
  have h := unoriented_inv_two_torsion G Int ω h2 hadd x
  omega

private theorem xorBits_self (x : List Bool) : xorBits x x = zeroBits x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    unfold xorBits zeroBits at ih ⊢
    simp only [List.zipWith_cons_cons, List.length_cons, List.replicate_succ, Bool.xor_self]
    exact congrArg (false :: ·) ih

private theorem quad_mod2_diag (n : Nat) (B : List Bool → List Bool → Bool)
    (q : List Bool → Nat) (hq : IsQuadEnhancement n B q)
    (x : List Bool) (hx : x.length = n) :
    q x % 2 = if B x x then 1 else 0 := by
  rcases hq with ⟨h0, hlaw⟩
  have h := hlaw x x hx hx
  rw [xorBits_self, hx, h0] at h
  cases hB : B x x <;> simp only [hB, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

private theorem gi_zero_add (z : GaussInt) : GaussInt.add GaussInt.zero z = z := by
  cases z
  unfold GaussInt.add GaussInt.zero
  simp

private theorem gi_add_assoc (a b c : GaussInt) :
    GaussInt.add (GaussInt.add a b) c = GaussInt.add a (GaussInt.add b c) := by
  unfold GaussInt.add
  dsimp only
  congr 1 <;> ring

private theorem gi_mul_add (a b c : GaussInt) :
    GaussInt.mul a (GaussInt.add b c) =
      GaussInt.add (GaussInt.mul a b) (GaussInt.mul a c) := by
  unfold GaussInt.mul GaussInt.add
  dsimp only
  congr 1 <;> ring

private theorem gi_add_mul (a b c : GaussInt) :
    GaussInt.mul (GaussInt.add a b) c =
      GaussInt.add (GaussInt.mul a c) (GaussInt.mul b c) := by
  unfold GaussInt.mul GaussInt.add
  dsimp only
  congr 1 <;> ring

private theorem gi_mul_zero (a : GaussInt) : GaussInt.mul a GaussInt.zero = GaussInt.zero := by
  unfold GaussInt.mul GaussInt.zero
  dsimp only
  congr 1 <;> ring

private theorem gi_powI_mod4 (k : Nat) : GaussInt.powI (k % 4) = GaussInt.powI k := by
  unfold GaussInt.powI
  rw [Nat.mod_mod]

private theorem gi_powI_add (a b : Nat) :
    GaussInt.powI (a + b) = GaussInt.mul (GaussInt.powI a) (GaussInt.powI b) := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
  · have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Nat.add_mod a b 4
    unfold GaussInt.powI GaussInt.mul
    rw [hab, ha, hb]
    rfl

private theorem foldl_gi_shift (l : List (List Bool)) (f : List Bool → GaussInt) (z : GaussInt) :
    l.foldl (fun acc v => GaussInt.add acc (f v)) z =
      GaussInt.add z (l.foldl (fun acc v => GaussInt.add acc (f v)) GaussInt.zero) := by
  induction l generalizing z with
  | nil =>
    cases z
    unfold GaussInt.add GaussInt.zero
    simp
  | cons v vs ih =>
    simp only [List.foldl_cons]
    rw [ih (GaussInt.add z (f v)), ih (GaussInt.add GaussInt.zero (f v)), gi_zero_add, gi_add_assoc]

private theorem foldl_gi_append (l1 l2 : List (List Bool)) (f : List Bool → GaussInt) :
    (l1 ++ l2).foldl (fun acc v => GaussInt.add acc (f v)) GaussInt.zero =
      GaussInt.add
        (l1.foldl (fun acc v => GaussInt.add acc (f v)) GaussInt.zero)
        (l2.foldl (fun acc v => GaussInt.add acc (f v)) GaussInt.zero) := by
  rw [List.foldl_append, foldl_gi_shift]

private theorem foldl_gi_map (l : List (List Bool)) (g : List Bool → List Bool)
    (f : List Bool → GaussInt) :
    (l.map g).foldl (fun acc v => GaussInt.add acc (f v)) GaussInt.zero =
      l.foldl (fun acc v => GaussInt.add acc (f (g v))) GaussInt.zero := by
  rw [List.foldl_map]

private theorem foldl_gi_mul_left (l : List (List Bool)) (c : GaussInt)
    (f : List Bool → GaussInt) :
    l.foldl (fun acc v => GaussInt.add acc (GaussInt.mul c (f v))) GaussInt.zero =
      GaussInt.mul c (l.foldl (fun acc v => GaussInt.add acc (f v)) GaussInt.zero) := by
  induction l with
  | nil =>
    simp only [List.foldl_nil]
    exact (gi_mul_zero c).symm
  | cons v vs ih =>
    simp only [List.foldl_cons, gi_zero_add]
    rw [foldl_gi_shift vs (fun u => GaussInt.mul c (f u)),
        foldl_gi_shift vs f, ih, ← gi_mul_add]

private theorem gaussSum_succ (n : Nat) (q : List Bool → Nat) :
    gaussSum (n + 1) q =
      GaussInt.add (gaussSum n (fun v => q (false :: v)))
        (gaussSum n (fun v => q (true :: v))) := by
  change ((allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)).foldl
      (fun acc v => GaussInt.add acc (GaussInt.powI (q v))) GaussInt.zero =
    GaussInt.add (gaussSum n (fun v => q (false :: v)))
      (gaussSum n (fun v => q (true :: v)))
  rw [foldl_gi_append, foldl_gi_map, foldl_gi_map]
  rfl

private theorem gaussSum_sumQuad (n1 n2 : Nat) (q1 q2 : List Bool → Nat) :
    gaussSum (n1 + n2) (sumQuad n1 q1 q2) =
      GaussInt.mul (gaussSum n1 q1) (gaussSum n2 q2) := by
  induction n1 generalizing q1 with
  | zero =>
    rw [Nat.zero_add]
    have h0 : gaussSum 0 q1 = GaussInt.powI (q1 []) := by
      unfold gaussSum allBits
      simp only [List.foldl_cons, List.foldl_nil, gi_zero_add]
    rw [h0]
    unfold gaussSum
    have hfun : (fun acc v => GaussInt.add acc (GaussInt.powI (sumQuad 0 q1 q2 v))) =
        (fun acc v => GaussInt.add acc (GaussInt.mul (GaussInt.powI (q1 [])) (GaussInt.powI (q2 v)))) := by
      funext acc v
      unfold sumQuad
      simp only [List.take_zero, List.drop_zero]
      rw [gi_powI_mod4, gi_powI_add]
    rw [hfun, foldl_gi_mul_left]
  | succ n1 ih =>
    rw [Nat.succ_add, gaussSum_succ, gaussSum_succ, gi_add_mul]
    have hfalse : (fun v => sumQuad (n1 + 1) q1 q2 (false :: v)) =
        sumQuad n1 (fun u => q1 (false :: u)) q2 := by
      funext v
      rfl
    have htrue : (fun v => sumQuad (n1 + 1) q1 q2 (true :: v)) =
        sumQuad n1 (fun u => q1 (true :: u)) q2 := by
      funext v
      rfl
    rw [hfalse, htrue, ih (fun u => q1 (false :: u)), ih (fun u => q1 (true :: u))]

private theorem rp2_part :
    IsQuadEnhancement 1 cupRP2 qRP2Pos ∧
    IsQuadEnhancement 1 cupRP2 qRP2Neg ∧
    gaussSum 1 qRP2Pos = ⟨1, 1⟩ ∧
    gaussSum 1 qRP2Neg = ⟨1, -1⟩ := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, rfl⟩
  · intro x y hx hy
    match x, y with
    | [a], [b] => cases a <;> cases b <;> rfl
  · intro x y hx hy
    match x, y with
    | [a], [b] => cases a <;> cases b <;> rfl

private theorem rp2_sum_part :
    (∀ k : Nat, gaussSum k (qRP2Sum k) = GaussInt.pow ⟨1, 1⟩ k) ∧
    gaussSum 2 (qRP2Sum 2) = ⟨0, 2⟩ ∧
    gaussSum 4 (qRP2Sum 4) = ⟨-4, 0⟩ ∧
    gaussSum 8 (qRP2Sum 8) = ⟨16, 0⟩ ∧
    GaussInt.isPosReal (gaussSum 8 (qRP2Sum 8)) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 7 → ¬ GaussInt.isPosReal (gaussSum k (qRP2Sum k))) := by
  have hpow : ∀ k : Nat, gaussSum k (qRP2Sum k) = GaussInt.pow ⟨1, 1⟩ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change gaussSum (k + 1) (sumQuad 1 qRP2Pos (qRP2Sum k)) =
        GaussInt.mul ⟨1, 1⟩ (GaussInt.pow ⟨1, 1⟩ k)
      have hk : k + 1 = 1 + k := by omega
      rw [hk, gaussSum_sumQuad 1 k qRP2Pos (qRP2Sum k), rp2_part.2.2.1, ih]
  refine ⟨hpow, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpow 2]; rfl
  · rw [hpow 4]; rfl
  · rw [hpow 8]; rfl
  · rw [hpow 8]
    exact ⟨by decide, rfl⟩
  · intro k hk1 hk7
    rw [hpow k]
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro ⟨hre, him⟩
      simp [GaussInt.pow, GaussInt.mul, GaussInt.one] at hre him

private theorem klein_and_torus_part :
    gaussSum 2 (sumQuad 1 qRP2Pos qRP2Neg) = ⟨2, 0⟩ ∧
    IsQuadEnhancement 2 cupT2 qT2Even ∧
    IsQuadEnhancement 2 cupT2 qT2Odd ∧
    gaussSum 2 qT2Even = ⟨2, 0⟩ ∧
    gaussSum 2 qT2Odd = ⟨-2, 0⟩ := by
  refine ⟨rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, rfl⟩
  · intro x y hx hy
    match x, y with
    | [a1, a2], [b1, b2] => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  · intro x y hx hy
    match x, y with
    | [a1, a2], [b1, b2] => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_355717.main :=
  ⟨unoriented_inv_two_torsion, unoriented_int_inv_zero, quad_mod2_diag,
    gaussSum_sumQuad, rp2_part, rp2_sum_part, klein_and_torus_part⟩
