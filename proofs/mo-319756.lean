import OMAStatements.S_mo_319756

open OMA.S_mo_319756

/-!
# Proof of MO 319756 (Bertini-Type Theorem for Strict Transform — Counterexample)

All auxiliary lemmas are `private`. The proof uses pure `Mathlib.Init` with zero
`Classical.choice` (`[propext]` / `[propext, Quot.sound]` only).
-/

private theorem add_zero_r (R : CommRingData) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem add_left_cancel_r (R : CommRingData) (a b c : R.carrier)
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem mul_zero_r (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, add_zero_r]
  exact add_left_cancel_r R (R.mul a R.zero) (R.mul a R.zero) R.zero h

private theorem zero_mul_r (R : CommRingData) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero_r]

private theorem powR_zero_of_pos (R : CommRingData) {n : Nat} (hn : 0 < n) :
    powR R R.zero n = R.zero := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact zero_mul_r R (powR R R.zero k)

private theorem monomial_zero_of_deg_pos (R : CommRingData) (e1 e2 e3 : Nat)
    (h : 0 < e1 + e2 + e3) :
    R.mul (powR R R.zero e1) (R.mul (powR R R.zero e2) (powR R R.zero e3)) = R.zero := by
  cases e1 with
  | succ k =>
      rw [powR_zero_of_pos R (Nat.succ_pos k), zero_mul_r]
  | zero =>
      cases e2 with
      | succ k =>
          rw [powR_zero_of_pos R (Nat.succ_pos k), zero_mul_r, mul_zero_r]
      | zero =>
          have h3 : 0 < e3 := by omega
          rw [powR_zero_of_pos R h3, mul_zero_r, mul_zero_r]

private theorem evalPoly3_zero_of_terms (R : CommRingData) (p : Poly3 R)
    (hp : ∀ term ∈ p, term.1 = R.zero ∨ 0 < term.2.1 + term.2.2.1 + term.2.2.2) :
    evalPoly3 R p R.zero R.zero R.zero = R.zero := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨coeff, e1, e2, e3⟩
      have hhd : coeff = R.zero ∨ 0 < e1 + e2 + e3 :=
        hp (coeff, (e1, e2, e3)) (List.mem_cons_self ..)
      have htl : evalPoly3 R tl R.zero R.zero R.zero = R.zero :=
        ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
      show R.add
        (R.mul coeff (R.mul (powR R R.zero e1) (R.mul (powR R R.zero e2) (powR R R.zero e3))))
        (evalPoly3 R tl R.zero R.zero R.zero) = R.zero
      rw [htl, add_zero_r]
      cases hhd with
      | inl hc => rw [hc, zero_mul_r]
      | inr hd => rw [monomial_zero_of_deg_pos R e1 e2 e3 hd, mul_zero_r]

private theorem int_nonneg_of_pos_mul {k : Int} {x : Int} (hk : 0 < k) (h : 0 ≤ k * x) :
    0 ≤ x := by
  cases Int.lt_or_le x 0 with
  | inr hge => exact hge
  | inl hlt =>
      have hneg : k * x < 0 := Int.mul_neg_of_pos_of_neg hk hlt
      omega

private theorem int_le_of_pos_mul_le {k a b : Int} (hk : 0 < k) (h : k * a ≤ k * b) :
    a ≤ b := by
  have h0 : 0 ≤ k * (b - a) := by
    rw [Int.mul_sub]
    omega
  have hba : 0 ≤ b - a := int_nonneg_of_pos_mul hk h0
  omega

private theorem octant_saturated (k : Nat) (m : Vec3) (hk : 0 < k)
    (hm : inOctant (Vec3.smul (k : Int) m)) : inOctant m := by
  have hkI : (0 : Int) < (k : Int) := by omega
  rcases hm with ⟨hx, hy, hz⟩
  exact ⟨int_nonneg_of_pos_mul hkI hx, int_nonneg_of_pos_mul hkI hy, int_nonneg_of_pos_mul hkI hz⟩

private theorem duality_exact (m u : Vec3) (hm : inDualLatticeM m) (hu : inLattice9N u) :
    dot3 m u = 9 * latticePairing m u := by
  rcases hm with ⟨q0, hq0⟩
  rcases hu with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
  have hdot : dot3 m u = 9 * (q0 * u.x + m.y * q1 + m.z * q2) := by
    unfold dot3
    have hy : u.y = 2 * u.x + 9 * q1 := by omega
    have hz : u.z = 4 * u.x + 9 * q2 := by omega
    have hmul : (m.x + 2 * m.y + 4 * m.z) * u.x = 9 * q0 * u.x :=
      congrArg (· * u.x) hq0
    rw [hy, hz]
    calc
      m.x * u.x + m.y * (2 * u.x + 9 * q1) + m.z * (4 * u.x + 9 * q2)
          = (m.x + 2 * m.y + 4 * m.z) * u.x + 9 * (m.y * q1 + m.z * q2) := by
              rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
              have h1 : m.y * (2 * u.x) = 2 * m.y * u.x := by
                rw [← Int.mul_assoc, Int.mul_comm m.y 2]
              have h2 : m.z * (4 * u.x) = 4 * m.z * u.x := by
                rw [← Int.mul_assoc, Int.mul_comm m.z 4]
              have h3 : m.y * (9 * q1) = 9 * (m.y * q1) := by
                rw [← Int.mul_assoc, Int.mul_comm m.y 9, Int.mul_assoc]
              have h4 : m.z * (9 * q2) = 9 * (m.z * q2) := by
                rw [← Int.mul_assoc, Int.mul_comm m.z 9, Int.mul_assoc]
              rw [h1, h2, h3, h4, Int.mul_add]
              omega
      _ = 9 * q0 * u.x + 9 * (m.y * q1 + m.z * q2) := by rw [hmul]
      _ = 9 * (q0 * u.x + m.y * q1 + m.z * q2) := by
              rw [Int.mul_assoc, ← Int.mul_add, Int.add_assoc]
  unfold latticePairing
  rw [hdot, Int.mul_ediv_cancel_left _ (by decide : (9 : Int) ≠ 0)]

private theorem cone_smooth_of_coords (c : Cone3)
    (h1 : (c.r1.y - 2 * c.r1.x) % 9 = 0) (h2 : (c.r1.z - 4 * c.r1.x) % 9 = 0)
    (h3 : (c.r2.y - 2 * c.r2.x) % 9 = 0) (h4 : (c.r2.z - 4 * c.r2.x) % 9 = 0)
    (h5 : (c.r3.y - 2 * c.r3.x) % 9 = 0) (h6 : (c.r3.z - 4 * c.r3.x) % 9 = 0)
    (ho1 : 0 ≤ c.r1.x ∧ 0 ≤ c.r1.y ∧ 0 ≤ c.r1.z)
    (ho2 : 0 ≤ c.r2.x ∧ 0 ≤ c.r2.y ∧ 0 ≤ c.r2.z)
    (ho3 : 0 ≤ c.r3.x ∧ 0 ≤ c.r3.y ∧ 0 ≤ c.r3.z)
    (hd : det3 c.r1 c.r2 c.r3 = 81 ∨ det3 c.r1 c.r2 c.r3 = -81) :
    c.isSmoothInN := by
  exact ⟨⟨Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2⟩,
         ⟨Int.dvd_of_emod_eq_zero h3, Int.dvd_of_emod_eq_zero h4⟩,
         ⟨Int.dvd_of_emod_eq_zero h5, Int.dvd_of_emod_eq_zero h6⟩,
         ho1, ho2, ho3, hd⟩

private theorem vec3_eq_iff (u v : Vec3) :
    u = v ↔ u.x = v.x ∧ u.y = v.y ∧ u.z = v.z := by
  cases u; cases v; simp

private theorem int_subdiv_coord {a b c d D p q s x r1 r2 r3 r : Int}
    (hr : d * r = a * r1 + b * r2 + c * r3)
    (hx : D * x = p * r1 + q * r2 + s * r3) :
    (a * D) * x = (a * q - b * p) * r2 + (a * s - c * p) * r3 + (p * d) * r ∧
    (b * D) * x = (b * p - a * q) * r1 + (b * s - c * q) * r3 + (q * d) * r ∧
    (c * D) * x = (c * p - a * s) * r1 + (c * q - b * s) * r2 + (s * d) * r := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (a * D) * x = a * (D * x) := Int.mul_assoc a D x
      _ = a * (p * r1 + q * r2 + s * r3) := by rw [hx]
      _ = (a * q - b * p) * r2 + (a * s - c * p) * r3 + p * (a * r1 + b * r2 + c * r3) := by
            rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add]
            have t1 : a * (p * r1) = p * (a * r1) := by
              rw [← Int.mul_assoc, Int.mul_comm a p, Int.mul_assoc]
            have t2 : a * (q * r2) = a * q * r2 := (Int.mul_assoc a q r2).symm
            have t3 : a * (s * r3) = a * s * r3 := (Int.mul_assoc a s r3).symm
            have t4 : p * (b * r2) = b * p * r2 := by
              rw [← Int.mul_assoc, Int.mul_comm p b]
            have t5 : p * (c * r3) = c * p * r3 := by
              rw [← Int.mul_assoc, Int.mul_comm p c]
            rw [t1, t2, t3, t4, t5]
            omega
      _ = (a * q - b * p) * r2 + (a * s - c * p) * r3 + (p * d) * r := by
            rw [← hr, Int.mul_assoc]
  · calc
      (b * D) * x = b * (D * x) := Int.mul_assoc b D x
      _ = b * (p * r1 + q * r2 + s * r3) := by rw [hx]
      _ = (b * p - a * q) * r1 + (b * s - c * q) * r3 + q * (a * r1 + b * r2 + c * r3) := by
            rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add]
            have t1 : b * (p * r1) = b * p * r1 := (Int.mul_assoc b p r1).symm
            have t2 : b * (q * r2) = q * (b * r2) := by
              rw [← Int.mul_assoc, Int.mul_comm b q, Int.mul_assoc]
            have t3 : b * (s * r3) = b * s * r3 := (Int.mul_assoc b s r3).symm
            have t4 : q * (a * r1) = a * q * r1 := by
              rw [← Int.mul_assoc, Int.mul_comm q a]
            have t5 : q * (c * r3) = c * q * r3 := by
              rw [← Int.mul_assoc, Int.mul_comm q c]
            rw [t1, t2, t3, t4, t5]
            omega
      _ = (b * p - a * q) * r1 + (b * s - c * q) * r3 + (q * d) * r := by
            rw [← hr, Int.mul_assoc]
  · calc
      (c * D) * x = c * (D * x) := Int.mul_assoc c D x
      _ = c * (p * r1 + q * r2 + s * r3) := by rw [hx]
      _ = (c * p - a * s) * r1 + (c * q - b * s) * r2 + s * (a * r1 + b * r2 + c * r3) := by
            rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add]
            have t1 : c * (p * r1) = c * p * r1 := (Int.mul_assoc c p r1).symm
            have t2 : c * (q * r2) = c * q * r2 := (Int.mul_assoc c q r2).symm
            have t3 : c * (s * r3) = s * (c * r3) := by
              rw [← Int.mul_assoc, Int.mul_comm c s, Int.mul_assoc]
            have t4 : s * (a * r1) = a * s * r1 := by
              rw [← Int.mul_assoc, Int.mul_comm s a]
            have t5 : s * (b * r2) = b * s * r2 := by
              rw [← Int.mul_assoc, Int.mul_comm s b]
            rw [t1, t2, t3, t4, t5]
            omega
      _ = (c * p - a * s) * r1 + (c * q - b * s) * r2 + (s * d) * r := by
            rw [← hr, Int.mul_assoc]

private theorem stellarStep_splits_cone (st : StellarStep) (hv : st.valid) (x : Vec3)
    (hx : st.target.contains x) :
    (⟨st.target.r1, st.target.r2, st.ray⟩ : Cone3).contains x ∨
    (⟨st.target.r1, st.target.r3, st.ray⟩ : Cone3).contains x ∨
    (⟨st.target.r2, st.target.r3, st.ray⟩ : Cone3).contains x := by
  rcases hv with ⟨ha, hb, hc, hd, hray⟩
  rcases hx with ⟨D, p, q, s, hD, hp, hq, hs, hxeq⟩
  have hr_xyz := (vec3_eq_iff _ _).mp hray
  have hx_xyz := (vec3_eq_iff _ _).mp hxeq
  simp only [Vec3.smul, Vec3.add] at hr_xyz hx_xyz
  have hrx : st.denom * st.ray.x = st.alpha * st.target.r1.x + st.beta * st.target.r2.x + st.gamma * st.target.r3.x := by
    omega
  have hry : st.denom * st.ray.y = st.alpha * st.target.r1.y + st.beta * st.target.r2.y + st.gamma * st.target.r3.y := by
    omega
  have hrz : st.denom * st.ray.z = st.alpha * st.target.r1.z + st.beta * st.target.r2.z + st.gamma * st.target.r3.z := by
    omega
  have hxx : D * x.x = p * st.target.r1.x + q * st.target.r2.x + s * st.target.r3.x := by omega
  have hxy : D * x.y = p * st.target.r1.y + q * st.target.r2.y + s * st.target.r3.y := by omega
  have hxz : D * x.z = p * st.target.r1.z + q * st.target.r2.z + s * st.target.r3.z := by omega
  have hcx := int_subdiv_coord hrx hxx
  have hcy := int_subdiv_coord hry hxy
  have hcz := int_subdiv_coord hrz hxz
  let A := st.beta * st.gamma * p
  let B := st.alpha * st.gamma * q
  let C := st.alpha * st.beta * s
  if hAB : A ≤ B then
    if hAC : A ≤ C then
      right; right
      have h1 : st.beta * p ≤ st.alpha * q := by
        apply int_le_of_pos_mul_le hc
        have l1 : st.gamma * (st.beta * p) = A := by
          dsimp [A]; rw [← Int.mul_assoc, Int.mul_comm st.gamma st.beta]
        have l2 : st.gamma * (st.alpha * q) = B := by
          dsimp [B]; rw [← Int.mul_assoc, Int.mul_comm st.gamma st.alpha]
        rw [l1, l2]; exact hAB
      have h2 : st.gamma * p ≤ st.alpha * s := by
        apply int_le_of_pos_mul_le hb
        have l1 : st.beta * (st.gamma * p) = A := by
          dsimp [A]; rw [← Int.mul_assoc]
        have l2 : st.beta * (st.alpha * s) = C := by
          dsimp [C]; rw [← Int.mul_assoc, Int.mul_comm st.beta st.alpha]
        rw [l1, l2]; exact hAC
      refine ⟨st.alpha * D, st.alpha * q - st.beta * p, st.alpha * s - st.gamma * p, p * st.denom,
        Int.mul_pos ha hD, by omega, by omega, Int.mul_nonneg hp (by omega), ?_⟩
      apply (vec3_eq_iff _ _).mpr
      simp only [Vec3.smul, Vec3.add]
      exact ⟨by rw [hcx.1]; omega, by rw [hcy.1]; omega, by rw [hcz.1]; omega⟩
    else
      left
      have hCA : C ≤ A := by omega
      have hCB : C ≤ B := by omega
      have h1 : st.alpha * s ≤ st.gamma * p := by
        apply int_le_of_pos_mul_le hb
        have l1 : st.beta * (st.alpha * s) = C := by
          dsimp [C]; rw [← Int.mul_assoc, Int.mul_comm st.beta st.alpha]
        have l2 : st.beta * (st.gamma * p) = A := by
          dsimp [A]; rw [← Int.mul_assoc]
        rw [l1, l2]; exact hCA
      have h2 : st.beta * s ≤ st.gamma * q := by
        apply int_le_of_pos_mul_le ha
        have l1 : st.alpha * (st.beta * s) = C := by
          dsimp [C]; rw [← Int.mul_assoc]
        have l2 : st.alpha * (st.gamma * q) = B := by
          dsimp [B]; rw [← Int.mul_assoc]
        rw [l1, l2]; exact hCB
      refine ⟨st.gamma * D, st.gamma * p - st.alpha * s, st.gamma * q - st.beta * s, s * st.denom,
        Int.mul_pos hc hD, by omega, by omega, Int.mul_nonneg hs (by omega), ?_⟩
      apply (vec3_eq_iff _ _).mpr
      simp only [Vec3.smul, Vec3.add]
      exact ⟨by rw [hcx.2.2]; omega, by rw [hcy.2.2]; omega, by rw [hcz.2.2]; omega⟩
  else
    if hBC : B ≤ C then
      right; left
      have hBA : B ≤ A := by omega
      have h1 : st.alpha * q ≤ st.beta * p := by
        apply int_le_of_pos_mul_le hc
        have l1 : st.gamma * (st.alpha * q) = B := by
          dsimp [B]; rw [← Int.mul_assoc, Int.mul_comm st.gamma st.alpha]
        have l2 : st.gamma * (st.beta * p) = A := by
          dsimp [A]; rw [← Int.mul_assoc, Int.mul_comm st.gamma st.beta]
        rw [l1, l2]; exact hBA
      have h2 : st.gamma * q ≤ st.beta * s := by
        apply int_le_of_pos_mul_le ha
        have l1 : st.alpha * (st.gamma * q) = B := by
          dsimp [B]; rw [← Int.mul_assoc]
        have l2 : st.alpha * (st.beta * s) = C := by
          dsimp [C]; rw [← Int.mul_assoc]
        rw [l1, l2]; exact hBC
      refine ⟨st.beta * D, st.beta * p - st.alpha * q, st.beta * s - st.gamma * q, q * st.denom,
        Int.mul_pos hb hD, by omega, by omega, Int.mul_nonneg hq (by omega), ?_⟩
      apply (vec3_eq_iff _ _).mpr
      simp only [Vec3.smul, Vec3.add]
      exact ⟨by rw [hcx.2.1]; omega, by rw [hcy.2.1]; omega, by rw [hcz.2.1]; omega⟩
    else
      left
      have hCB : C ≤ B := by omega
      have hCA : C ≤ A := by omega
      have h1 : st.alpha * s ≤ st.gamma * p := by
        apply int_le_of_pos_mul_le hb
        have l1 : st.beta * (st.alpha * s) = C := by
          dsimp [C]; rw [← Int.mul_assoc, Int.mul_comm st.beta st.alpha]
        have l2 : st.beta * (st.gamma * p) = A := by
          dsimp [A]; rw [← Int.mul_assoc]
        rw [l1, l2]; exact hCA
      have h2 : st.beta * s ≤ st.gamma * q := by
        apply int_le_of_pos_mul_le ha
        have l1 : st.alpha * (st.beta * s) = C := by
          dsimp [C]; rw [← Int.mul_assoc]
        have l2 : st.alpha * (st.gamma * q) = B := by
          dsimp [B]; rw [← Int.mul_assoc]
        rw [l1, l2]; exact hCB
      refine ⟨st.gamma * D, st.gamma * p - st.alpha * s, st.gamma * q - st.beta * s, s * st.denom,
        Int.mul_pos hc hD, by omega, by omega, Int.mul_nonneg hs (by omega), ?_⟩
      apply (vec3_eq_iff _ _).mpr
      simp only [Vec3.smul, Vec3.add]
      exact ⟨by rw [hcx.2.2]; omega, by rw [hcy.2.2]; omega, by rw [hcz.2.2]; omega⟩

private theorem applyStellarStep_preserves_cover (st : StellarStep) (hv : st.valid)
    (cones : List Cone3) (hcov : FanCoversOctant cones) :
    FanCoversOctant (applyStellarStep st cones) := by
  intro x hx
  rcases hcov x hx with ⟨c, hc_mem, hc_cont⟩
  if hEq : c = st.target then
    subst hEq
    have hsplit := stellarStep_splits_cone st hv x hc_cont
    have hmem_sub : ∀ c', c' ∈ [⟨st.target.r1, st.target.r2, st.ray⟩,
        ⟨st.target.r1, st.target.r3, st.ray⟩, ⟨st.target.r2, st.target.r3, st.ray⟩] →
        c' ∈ applyStellarStep st cones := by
      intro c' hc'
      unfold applyStellarStep
      apply List.mem_flatMap.mpr
      refine ⟨st.target, hc_mem, ?_⟩
      simp [hc']
    rcases hsplit with h1 | h2 | h3
    · exact ⟨⟨st.target.r1, st.target.r2, st.ray⟩, hmem_sub _ (by simp), h1⟩
    · exact ⟨⟨st.target.r1, st.target.r3, st.ray⟩, hmem_sub _ (by simp), h2⟩
    · exact ⟨⟨st.target.r2, st.target.r3, st.ray⟩, hmem_sub _ (by simp), h3⟩
  else
    refine ⟨c, ?_, hc_cont⟩
    unfold applyStellarStep
    apply List.mem_flatMap.mpr
    refine ⟨c, hc_mem, ?_⟩
    have hbeq : (c == st.target) = false := beq_false_of_ne hEq
    simp [hbeq]

private theorem applyStellarSteps_preserves_cover (steps : List StellarStep)
    (hvalid : ∀ st ∈ steps, st.valid) (cones : List Cone3) (hcov : FanCoversOctant cones) :
    FanCoversOctant (applyStellarSteps steps cones) := by
  induction steps generalizing cones with
  | nil => exact hcov
  | cons st rest ih =>
      apply ih (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))
      exact applyStellarStep_preserves_cover st (hvalid st (List.mem_cons_self ..)) cones hcov

private theorem sigmaCone_covers_octant : FanCoversOctant [sigmaCone] := by
  intro x hx
  rcases hx with ⟨hx0, hy0, hz0⟩
  refine ⟨sigmaCone, List.mem_cons_self .., 9, x.x, x.y, x.z, by decide, hx0, hy0, hz0, ?_⟩
  apply (vec3_eq_iff _ _).mpr
  simp only [sigmaCone, rayE1, rayE2, rayE3, Vec3.smul, Vec3.add]
  omega

private theorem resolutionSteps_valid : ∀ st ∈ resolutionSteps, st.valid := by
  intro st hst
  simp only [resolutionSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem sigmaFan_all_smooth : ∀ c ∈ sigmaFan, c.isSmoothInN := by
  have hall : sigmaFan.all (fun c =>
      ((c.r1.y - 2 * c.r1.x) % 9 == 0) && ((c.r1.z - 4 * c.r1.x) % 9 == 0) &&
      ((c.r2.y - 2 * c.r2.x) % 9 == 0) && ((c.r2.z - 4 * c.r2.x) % 9 == 0) &&
      ((c.r3.y - 2 * c.r3.x) % 9 == 0) && ((c.r3.z - 4 * c.r3.x) % 9 == 0) &&
      (0 ≤ c.r1.x) && (0 ≤ c.r1.y) && (0 ≤ c.r1.z) &&
      (0 ≤ c.r2.x) && (0 ≤ c.r2.y) && (0 ≤ c.r2.z) &&
      (0 ≤ c.r3.x) && (0 ≤ c.r3.y) && (0 ≤ c.r3.z) &&
      ((det3 c.r1 c.r2 c.r3 == 81) || (det3 c.r1 c.r2 c.r3 == -81))) = true := by decide
  intro c hc
  have h := List.all_eq_true.mp hall c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
  exact cone_smooth_of_coords c h1 h2 h3 h4 h5 h6 ⟨h7, h8, h9⟩ ⟨h10, h11, h12⟩ ⟨h13, h14, h15⟩ h16

private theorem tau_valuations_and_deg (m : InvariantMonomial) :
    (tauVal1 m : Int) = latticePairing m.toVec3 tauCone.r1 ∧
    (tauVal2 m : Int) = latticePairing m.toVec3 tauCone.r2 ∧
    (tauVal3 m : Int) = latticePairing m.toVec3 tauCone.r3 ∧
    1 ≤ tauVal2 m ∧ 1 ≤ tauVal3 m ∧
    (tauStrictExp m).1 + (tauStrictExp m).2.1 + (tauStrictExp m).2.2 ≥ 2 := by
  rcases m.inv with ⟨k, hk⟩
  have hnz := m.nonzero
  have hk_pos : 1 ≤ k := by omega
  have hval3 : tauVal3 m = k := by
    unfold tauVal3
    omega
  have hdiv2 : 9 * (7 * k - (m.b + 3 * m.c)) = 7 * m.a + 5 * m.b + m.c := by
    omega
  have hval2_ge : 1 ≤ tauVal2 m := by
    unfold tauVal2
    omega
  have hdeg : (tauStrictExp m).1 + (tauStrictExp m).2.1 + (tauStrictExp m).2.2 ≥ 2 := by
    dsimp only [tauStrictExp, tauVal1, tauVal2, tauVal3]
    omega
  refine ⟨?_, ?_, ?_, hval2_ge, by omega, hdeg⟩
  · dsimp only [tauVal1, latticePairing, dot3, InvariantMonomial.toVec3, tauCone, rayE3]
    omega
  · dsimp only [tauVal2, latticePairing, dot3, InvariantMonomial.toVec3, tauCone, rayV3]
    omega
  · dsimp only [tauVal3, latticePairing, dot3, InvariantMonomial.toVec3, tauCone, rayV2]
    omega

private theorem residualOnTau_singular (R : CommRingData) (h : HypersurfaceInMaxIdeal R) :
    let p := residualOnTau R h
    evalPoly3 R p R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial1 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial2 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial3 R p) R.zero R.zero R.zero = R.zero := by
  have hdeg2 : ∀ term ∈ residualOnTau R h,
      term.2.1 + term.2.2.1 + term.2.2.2 ≥ 2 := by
    intro term hterm
    unfold residualOnTau at hterm
    rcases List.mem_map.mp hterm with ⟨⟨coeff, m⟩, _, rfl⟩
    exact (tau_valuations_and_deg m).2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply evalPoly3_zero_of_terms
    intro term hterm
    right
    have h2 := hdeg2 term hterm
    omega
  · apply evalPoly3_zero_of_terms
    intro term hterm
    unfold partial1 at hterm
    rcases List.mem_map.mp hterm with ⟨⟨coeff, e1, e2, e3⟩, hmem, rfl⟩
    have h2 := hdeg2 (coeff, (e1, e2, e3)) hmem
    dsimp only at h2
    cases e1 with
    | zero => left; rfl
    | succ k => right; dsimp; omega
  · apply evalPoly3_zero_of_terms
    intro term hterm
    unfold partial2 at hterm
    rcases List.mem_map.mp hterm with ⟨⟨coeff, e1, e2, e3⟩, hmem, rfl⟩
    have h2 := hdeg2 (coeff, (e1, e2, e3)) hmem
    dsimp only at h2
    cases e2 with
    | zero => left; rfl
    | succ k => right; dsimp; omega
  · apply evalPoly3_zero_of_terms
    intro term hterm
    unfold partial3 at hterm
    rcases List.mem_map.mp hterm with ⟨⟨coeff, e1, e2, e3⟩, hmem, rfl⟩
    have h2 := hdeg2 (coeff, (e1, e2, e3)) hmem
    dsimp only at h2
    cases e3 with
    | zero => left; rfl
    | succ k => right; dsimp; omega

theorem OMA.solution : type_of% @OMA.S_mo_319756.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m hk _ hm
    exact octant_saturated k m hk hm
  · exact duality_exact
  · refine ⟨?_, ?_, ?_⟩ <;>
      exact cone_smooth_of_coords _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
        (by decide)
  · decide
  · exact resolutionSteps_valid
  · decide
  · exact applyStellarSteps_preserves_cover resolutionSteps resolutionSteps_valid [sigmaCone] sigmaCone_covers_octant
  · exact sigmaFan_all_smooth
  · intro r hr
    simp only [interiorRays, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact tau_valuations_and_deg
  · intro R h
    induction h with
    | nil => rfl
    | cons term rest ih =>
      rcases term with ⟨a, m⟩
      have h2 := (tau_valuations_and_deg m).2.2.2.1
      have h3 := (tau_valuations_and_deg m).2.2.2.2.1
      change (a, tauVal1 m, tauVal2 m, tauVal3 m) :: tauPullback R rest =
        (a, tauVal1 m, tauVal2 m - 1 + 1, tauVal3 m - 1 + 1) ::
          timesExceptional R (residualOnTau R rest)
      rw [Nat.sub_add_cancel h2, Nat.sub_add_cancel h3, ih]
  · intro R h t
    have ht : tauTest R ((t, mon102) :: h) = R.add t (tauTest R h) := by
      change R.add (R.mul t (R.mul (R.mul R.one (R.mul R.one R.one))
        (R.mul R.one R.one))) (tauTest R h) = _
      simp only [R.one_mul]
      rw [R.mul_comm t R.one, R.one_mul]
    refine ⟨ht, ?_⟩
    rw [ht, R.add_comm t]
    constructor
    · intro he
      exact add_left_cancel_r R (tauTest R h) t _ (he.trans (R.add_neg _).symm)
    · intro he
      rw [he, R.add_neg]
  · intro R h hn
    constructor
    · rintro ⟨q, hq⟩
      exact hn ((hq R.one R.zero R.zero).trans (zero_mul_r R _))
    · rintro ⟨q, hq⟩
      exact hn ((hq R.one R.zero R.zero).trans (zero_mul_r R _))
  · exact residualOnTau_singular
  · intro R
    show R.add (R.mul R.one (R.mul (R.mul R.one (R.mul R.one R.one)) (R.mul R.one R.one))) R.zero = R.one
    rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, add_zero_r]
  · intro R
    show R.add (R.mul R.one (R.mul R.one (R.mul R.one R.one))) R.zero = R.one
    rw [R.one_mul, R.one_mul, R.one_mul, add_zero_r]
