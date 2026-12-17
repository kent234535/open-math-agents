import OMAStatements.S_mo_242430

namespace OMA.S_mo_242430

/-! ### Part 1: Powers, polynomial arithmetic, and exact Taylor expansion -/

private theorem intPow_pos (p : Int) (hp : 2 ≤ p) : ∀ n : Nat, 0 < intPow p n
  | 0 => by simp [intPow]
  | n + 1 => by
    simp only [intPow]
    exact Int.mul_pos (by omega) (intPow_pos p hp n)

private theorem intPow_add (p : Int) : ∀ a b : Nat, intPow p (a + b) = intPow p a * intPow p b
  | 0, b => by simp [intPow]
  | a + 1, b => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, intPow, intPow, intPow_add p a b, Int.mul_assoc]

private theorem intPow_dvd_of_le (p : Int) (a b : Nat) (h : a ≤ b) :
    intPow p a ∣ intPow p b := by
  refine ⟨intPow p (b - a), ?_⟩
  rw [← intPow_add]
  have hab : a + (b - a) = b := by omega
  rw [hab]

private theorem eval1_polyAdd : ∀ (p q : List Int) (x : Int),
    eval1 (polyAdd p q) x = eval1 p x + eval1 q x
  | [], q, x => by simp [polyAdd, eval1]
  | a :: p, [], x => by simp [polyAdd, eval1]
  | a :: p, b :: q, x => by
    simp only [polyAdd, eval1]
    rw [eval1_polyAdd p q x, Int.mul_add]
    omega

private theorem eval1_taylor1 : ∀ (P : List Int) (x h : Int),
    ∃ q : Int, eval1 P (x + h) = eval1 P x + h * q
  | [], _, _ => ⟨0, by simp [eval1]⟩
  | c :: cs, x, h => by
    obtain ⟨q, hq⟩ := eval1_taylor1 cs x h
    refine ⟨eval1 cs x + (x + h) * q, ?_⟩
    simp only [eval1, hq]
    rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_left_comm (x + h) h q]
    omega

private theorem eval1_taylor2 : ∀ (P : List Int) (x h : Int),
    ∃ q : Int, eval1 P (x + h) = eval1 P x + h * eval1 (deriv1 P) x + h * h * q
  | [], _, _ => ⟨0, by simp [eval1, deriv1]⟩
  | c :: cs, x, h => by
    obtain ⟨q, hq⟩ := eval1_taylor2 cs x h
    refine ⟨eval1 (deriv1 cs) x + (x + h) * q, ?_⟩
    simp only [eval1, deriv1, eval1_polyAdd, Int.zero_add, hq]
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : x * (h * eval1 (deriv1 cs) x) = h * (x * eval1 (deriv1 cs) x) :=
      Int.mul_left_comm x h _
    have h2 : h * (h * eval1 (deriv1 cs) x) = h * h * eval1 (deriv1 cs) x :=
      (Int.mul_assoc h h _).symm
    have h3 : (x + h) * (h * h * q) = h * h * ((x + h) * q) := by
      rw [← Int.mul_assoc, Int.mul_comm (x + h) (h * h), Int.mul_assoc]
    rw [h1, h2, h3]
    omega

/-! ### Part 2: Parameter congruence and Hensel-Newton lifting -/

private theorem eval2_eq_eval1_specA : ∀ (P : List (List Int)) (a x : Int),
    eval2 P a x = eval1 (specA P a) x
  | [], _, _ => rfl
  | p :: ps, a, x => by
    simp only [eval2, specA, List.map, eval1]
    rw [eval2_eq_eval1_specA ps a x]
    rfl

private theorem eval1_congr_dvd (P : List Int) (m a a' : Int) (hd : m ∣ (a' - a)) :
    m ∣ (eval1 P a' - eval1 P a) := by
  obtain ⟨t, ht⟩ := hd
  have ha' : a' = a + m * t := by omega
  obtain ⟨q, hq⟩ := eval1_taylor1 P a (m * t)
  rw [ha', hq]
  refine ⟨t * q, ?_⟩
  rw [Int.mul_assoc]
  omega

private theorem polyAdd_congr_dvd (m : Int) :
    ∀ (p₁ p₂ q₁ q₂ : List Int) (x : Int),
      m ∣ (eval1 p₁ x - eval1 p₂ x) →
      m ∣ (eval1 q₁ x - eval1 q₂ x) →
      m ∣ (eval1 (polyAdd p₁ q₁) x - eval1 (polyAdd p₂ q₂) x) := by
  intro p₁ p₂ q₁ q₂ x hp hq
  rw [eval1_polyAdd, eval1_polyAdd]
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  refine ⟨s + t, ?_⟩
  rw [Int.mul_add]
  omega

private theorem eval1_list_congr_dvd (m : Int) :
    ∀ (P : List (List Int)) (a a' x : Int),
      m ∣ (a' - a) →
      m ∣ (eval1 (specA P a') x - eval1 (specA P a) x)
  | [], _, _, _, _ => ⟨0, by simp [specA, eval1]⟩
  | p :: ps, a, a', x, hd => by
    simp only [specA, List.map, eval1]
    obtain ⟨s, hs⟩ := eval1_congr_dvd p m a a' hd
    obtain ⟨t, ht⟩ := eval1_list_congr_dvd m ps a a' x hd
    refine ⟨s + x * t, ?_⟩
    rw [Int.mul_add, Int.mul_left_comm m x t]
    have hdiff : x * eval1 (specA ps a') x - x * eval1 (specA ps a) x = x * (m * t) := by
      rw [← Int.mul_sub, ht]
    simp only [specA] at hdiff
    omega

private theorem eval1_deriv_list_congr_dvd (m : Int) :
    ∀ (P : List (List Int)) (a a' x : Int),
      m ∣ (a' - a) →
      m ∣ (eval1 (deriv1 (specA P a')) x - eval1 (deriv1 (specA P a)) x)
  | [], _, _, _, _ => ⟨0, by simp [specA, deriv1, eval1]⟩
  | _ :: ps, a, a', x, hd => by
    simp only [specA, List.map, deriv1]
    apply polyAdd_congr_dvd m (specA ps a') (specA ps a)
      (0 :: deriv1 (specA ps a')) (0 :: deriv1 (specA ps a)) x
    · exact eval1_list_congr_dvd m ps a a' x hd
    · simp only [eval1, Int.zero_add]
      obtain ⟨t, ht⟩ := eval1_deriv_list_congr_dvd m ps a a' x hd
      refine ⟨x * t, ?_⟩
      rw [Int.mul_left_comm m x t]
      have hdiff : x * eval1 (deriv1 (specA ps a')) x - x * eval1 (deriv1 (specA ps a)) x = x * (m * t) := by
        rw [← Int.mul_sub, ht]
      omega

private theorem deriv_at_pert (P : List (List Int)) (p a₀ a' x₀ x u : Int) (e : Nat)
    (hderiv : eval1 (deriv1 (specA P a₀)) x₀ = intPow p e * u)
    (ha' : intPow p (2 * e + 1) ∣ (a' - a₀))
    (hx : intPow p (e + 1) ∣ (x - x₀)) :
    ∃ m : Int, eval1 (deriv1 (specA P a')) x = intPow p e * (u + p * m) := by
  have ha'1 : intPow p (e + 1) ∣ (a' - a₀) :=
    Int.dvd_trans (intPow_dvd_of_le p (e + 1) (2 * e + 1) (by omega)) ha'
  have h1 : intPow p (e + 1) ∣ (eval1 (deriv1 (specA P a')) x₀ - eval1 (deriv1 (specA P a₀)) x₀) :=
    eval1_deriv_list_congr_dvd (intPow p (e + 1)) P a₀ a' x₀ ha'1
  have h2 : intPow p (e + 1) ∣ (eval1 (deriv1 (specA P a')) x - eval1 (deriv1 (specA P a')) x₀) :=
    eval1_congr_dvd (deriv1 (specA P a')) (intPow p (e + 1)) x₀ x hx
  obtain ⟨s₁, hs₁⟩ := h1
  obtain ⟨s₂, hs₂⟩ := h2
  refine ⟨s₁ + s₂, ?_⟩
  have hpow : intPow p (e + 1) = intPow p e * p := by
    rw [intPow_add, intPow, intPow, Int.mul_one]
  rw [hpow, Int.mul_assoc] at hs₁ hs₂
  rw [hderiv] at hs₁
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  omega

private theorem hensel_step (P : List (List Int)) (p a₀ x₀ u w a' : Int) (e : Nat)
    (hderiv : eval1 (deriv1 (specA P a₀)) x₀ = intPow p e * u)
    (huw : p ∣ (u * w - 1))
    (ha' : intPow p (2 * e + 1) ∣ (a' - a₀))
    (k : Nat) (x : Int)
    (hx : intPow p (e + 1) ∣ (x - x₀))
    (hval : intPow p (2 * e + 1 + k) ∣ eval2 P a' x) :
    ∃ x' : Int,
      intPow p (e + 1 + k) ∣ (x' - x) ∧
      intPow p (2 * e + 1 + (k + 1)) ∣ eval2 P a' x' := by
  rw [eval2_eq_eval1_specA] at hval
  obtain ⟨r, hr⟩ := hval
  obtain ⟨m, hm⟩ := deriv_at_pert P p a₀ a' x₀ x u e hderiv ha' hx
  obtain ⟨t, ht⟩ := huw
  let h : Int := -(intPow p (e + 1 + k) * (w * r))
  refine ⟨x + h, ?_, ?_⟩
  · refine ⟨-(w * r), ?_⟩
    dsimp only [h]
    rw [Int.mul_neg]
    omega
  · rw [eval2_eq_eval1_specA]
    obtain ⟨q, hq⟩ := eval1_taylor2 (specA P a') x h
    rw [hq, hr, hm]
    have hpow1 : intPow p (2 * e + 1 + (k + 1)) = intPow p (2 * e + 1 + k) * p := by
      have hidx : 2 * e + 1 + (k + 1) = (2 * e + 1 + k) + 1 := by omega
      rw [hidx, intPow_add, intPow, intPow, Int.mul_one]
    have hpow2 : intPow p (e + 1 + k) * intPow p e = intPow p (2 * e + 1 + k) := by
      rw [← intPow_add]
      have hidx : e + 1 + k + e = 2 * e + 1 + k := by omega
      rw [hidx]
    have hpow3 : intPow p (e + 1 + k) * intPow p (e + 1 + k) =
        intPow p (2 * e + 1 + (k + 1)) * intPow p k := by
      rw [← intPow_add, ← intPow_add]
      have hidx : e + 1 + k + (e + 1 + k) = 2 * e + 1 + (k + 1) + k := by omega
      rw [hidx]
    have hlin : intPow p (2 * e + 1 + k) * r + h * (intPow p e * (u + p * m)) =
        intPow p (2 * e + 1 + (k + 1)) * (-(r * t) - r * (w * m)) := by
      dsimp only [h]
      have hprod : -(intPow p (e + 1 + k) * (w * r)) * (intPow p e * (u + p * m)) =
          -(intPow p (2 * e + 1 + k) * (r * (u * w + p * (w * m)))) := by
        rw [Int.neg_mul]
        congr 1
        rw [Int.mul_add, Int.mul_add]
        have ha : intPow p (e + 1 + k) * (w * r) * (intPow p e * u) =
            intPow p (2 * e + 1 + k) * (r * (u * w)) := by
          rw [← hpow2]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have hb : intPow p (e + 1 + k) * (w * r) * (intPow p e * (p * m)) =
            intPow p (2 * e + 1 + k) * (r * (p * (w * m))) := by
          rw [← hpow2]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [ha, hb, ← Int.mul_add, ← Int.mul_add]
      rw [hprod, hpow1]
      have huw' : u * w = 1 + p * t := by omega
      rw [huw']
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_sub,
          Int.mul_neg, Int.mul_assoc, Int.mul_assoc,
          Int.mul_left_comm r p t, Int.mul_left_comm r p (w * m),
          ← Int.mul_assoc (intPow p (2 * e + 1 + k)) p,
          ← Int.mul_assoc (intPow p (2 * e + 1 + k)) p]
      omega
    have hquad : h * h * q = intPow p (2 * e + 1 + (k + 1)) * (intPow p k * (w * r * (w * r) * q)) := by
      dsimp only [h]
      rw [Int.neg_mul_neg]
      have hh : intPow p (e + 1 + k) * (w * r) * (intPow p (e + 1 + k) * (w * r)) =
          (intPow p (e + 1 + k) * intPow p (e + 1 + k)) * (w * r * (w * r)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hh, hpow3, Int.mul_assoc, Int.mul_assoc]
    rw [hlin, hquad]
    refine ⟨-(r * t) - r * (w * m) + intPow p k * (w * r * (w * r) * q), ?_⟩
    rw [Int.mul_add]

private theorem hensel_all_prec (P : List (List Int)) (p a₀ x₀ u w a' : Int) (e : Nat)
    (hroot : eval2 P a₀ x₀ = 0)
    (hderiv : eval1 (deriv1 (specA P a₀)) x₀ = intPow p e * u)
    (huw : p ∣ (u * w - 1))
    (ha' : intPow p (2 * e + 1) ∣ (a' - a₀)) :
    ∀ k : Nat, ∃ x : Int,
      intPow p (e + 1) ∣ (x - x₀) ∧
      intPow p (2 * e + 1 + k) ∣ eval2 P a' x
  | 0 => by
    refine ⟨x₀, ⟨0, by omega⟩, ?_⟩
    rw [Nat.add_zero]
    have hcongr := eval1_list_congr_dvd (intPow p (2 * e + 1)) P a₀ a' x₀ ha'
    rw [← eval2_eq_eval1_specA, ← eval2_eq_eval1_specA, hroot, Int.sub_zero] at hcongr
    exact hcongr
  | k + 1 => by
    obtain ⟨x, hx, hval⟩ := hensel_all_prec P p a₀ x₀ u w a' e hroot hderiv huw ha' k
    obtain ⟨x', hdiff, hval'⟩ := hensel_step P p a₀ x₀ u w a' e hderiv huw ha' k x hx hval
    have hx' : intPow p (e + 1) ∣ (x' - x₀) := by
      have hd1 : intPow p (e + 1) ∣ (x' - x) :=
        Int.dvd_trans (intPow_dvd_of_le p (e + 1) (e + 1 + k) (by omega)) hdiff
      obtain ⟨s₁, hs₁⟩ := hd1
      obtain ⟨s₂, hs₂⟩ := hx
      refine ⟨s₁ + s₂, ?_⟩
      rw [Int.mul_add]
      omega
    exact ⟨x', hx', hval'⟩

private theorem hensel_unique (P : List (List Int)) (p a₀ x₀ u w a' : Int) (e : Nat)
    (hp : 2 ≤ p)
    (hderiv : eval1 (deriv1 (specA P a₀)) x₀ = intPow p e * u)
    (huw : p ∣ (u * w - 1))
    (ha' : intPow p (2 * e + 1) ∣ (a' - a₀)) :
    ∀ k : Nat, ∀ x y : Int,
      intPow p (e + 1) ∣ (x - x₀) →
      intPow p (e + 1) ∣ (y - x₀) →
      intPow p (2 * e + 1 + k) ∣ eval2 P a' x →
      intPow p (2 * e + 1 + k) ∣ eval2 P a' y →
      intPow p (e + 1 + k) ∣ (x - y)
  | 0, x, y, hx, hy, _, _ => by
    rw [Nat.add_zero]
    obtain ⟨s₁, hs₁⟩ := hx
    obtain ⟨s₂, hs₂⟩ := hy
    refine ⟨s₁ - s₂, ?_⟩
    rw [Int.mul_sub]
    omega
  | k + 1, x, y, hx, hy, hfx, hfy => by
    have hfx_prev : intPow p (2 * e + 1 + k) ∣ eval2 P a' x :=
      Int.dvd_trans (intPow_dvd_of_le p (2 * e + 1 + k) (2 * e + 1 + (k + 1)) (by omega)) hfx
    have hfy_prev : intPow p (2 * e + 1 + k) ∣ eval2 P a' y :=
      Int.dvd_trans (intPow_dvd_of_le p (2 * e + 1 + k) (2 * e + 1 + (k + 1)) (by omega)) hfy
    have hprev : intPow p (e + 1 + k) ∣ (x - y) :=
      hensel_unique P p a₀ x₀ u w a' e hp hderiv huw ha' k x y hx hy hfx_prev hfy_prev
    obtain ⟨t, ht⟩ := hprev
    have hyx : y = x + (-(intPow p (e + 1 + k) * t)) := by omega
    rw [eval2_eq_eval1_specA] at hfx hfy
    obtain ⟨rx, hrx⟩ := hfx
    obtain ⟨ry, hry⟩ := hfy
    obtain ⟨m, hm⟩ := deriv_at_pert P p a₀ a' x₀ x u e hderiv ha' hx
    obtain ⟨q, hq⟩ := eval1_taylor2 (specA P a') x (-(intPow p (e + 1 + k) * t))
    rw [← hyx, hry, hrx, hm] at hq
    have hpow1 : intPow p (2 * e + 1 + (k + 1)) = intPow p (2 * e + 1 + k) * p := by
      have hidx : 2 * e + 1 + (k + 1) = (2 * e + 1 + k) + 1 := by omega
      rw [hidx, intPow_add, intPow, intPow, Int.mul_one]
    have hpow2 : intPow p (e + 1 + k) * intPow p e = intPow p (2 * e + 1 + k) := by
      rw [← intPow_add]
      have hidx : e + 1 + k + e = 2 * e + 1 + k := by omega
      rw [hidx]
    have hpow3 : intPow p (e + 1 + k) * intPow p (e + 1 + k) =
        intPow p (2 * e + 1 + (k + 1)) * intPow p k := by
      rw [← intPow_add, ← intPow_add]
      have hidx : e + 1 + k + (e + 1 + k) = 2 * e + 1 + (k + 1) + k := by omega
      rw [hidx]
    have hlin : -(intPow p (e + 1 + k) * t) * (intPow p e * (u + p * m)) =
        intPow p (2 * e + 1 + k) * (-(t * u) - p * (t * m)) := by
      rw [Int.neg_mul, Int.mul_add, Int.mul_add]
      have ha : intPow p (e + 1 + k) * t * (intPow p e * u) =
          intPow p (2 * e + 1 + k) * (t * u) := by
        rw [← hpow2]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hb : intPow p (e + 1 + k) * t * (intPow p e * (p * m)) =
          intPow p (2 * e + 1 + k) * (p * (t * m)) := by
        rw [← hpow2]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [ha, hb, Int.mul_sub, Int.mul_neg]
      omega
    have hquad : -(intPow p (e + 1 + k) * t) * -(intPow p (e + 1 + k) * t) * q =
        intPow p (2 * e + 1 + (k + 1)) * (intPow p k * (t * t * q)) := by
      rw [Int.neg_mul_neg]
      have hh : intPow p (e + 1 + k) * t * (intPow p (e + 1 + k) * t) =
          (intPow p (e + 1 + k) * intPow p (e + 1 + k)) * (t * t) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hh, hpow3, Int.mul_assoc, Int.mul_assoc]
    rw [hlin, hquad, hpow1] at hq
    have hcancel : intPow p (2 * e + 1 + k) * (p * ry - p * rx - p * (intPow p k * (t * t * q)) + t * u + p * (t * m)) = 0 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_sub, Int.mul_neg] at hq
      omega
    have hpos : 0 < intPow p (2 * e + 1 + k) := intPow_pos p hp (2 * e + 1 + k)
    have hzero : p * ry - p * rx - p * (intPow p k * (t * t * q)) + t * u + p * (t * m) = 0 := by
      rcases Int.mul_eq_zero.mp hcancel with h0 | h0
      · omega
      · exact h0
    have hptu : p ∣ (t * u) := by
      refine ⟨rx - ry + intPow p k * (t * t * q) - t * m, ?_⟩
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
      omega
    obtain ⟨s, hs⟩ := hptu
    obtain ⟨c, hc⟩ := huw
    have hpt : p ∣ t := by
      refine ⟨s * w - t * c, ?_⟩
      have h1 : t * (u * w) = p * (s * w) := by
        rw [← Int.mul_assoc, hs, Int.mul_assoc]
      have h2 : u * w = 1 + p * c := by omega
      rw [h2, Int.mul_add, Int.mul_one] at h1
      rw [Int.mul_sub, Int.mul_left_comm p t c]
      omega
    obtain ⟨t', ht'⟩ := hpt
    refine ⟨t', ?_⟩
    have hpow4 : intPow p (e + 1 + (k + 1)) = intPow p (e + 1 + k) * p := by
      have hidx : e + 1 + (k + 1) = (e + 1 + k) + 1 := by omega
      rw [hidx, intPow_add, intPow, intPow, Int.mul_one]
    rw [hpow4, Int.mul_assoc, ← ht']
    exact ht

/-! ### Part 3: Sharpness of the radius `p^(2e+1)` on `X² - a = 0` at `p = 2, e = 1` -/

private theorem sqCover_sharpness :
    eval2 sqCoverPoly 1 1 = 0 ∧
    eval1 (deriv1 (specA sqCoverPoly 1)) 1 = intPow 2 1 * 1 ∧
    (2 : Int) ∣ (1 * 1 - 1) ∧
    (intPow 2 2 ∣ ((5 : Int) - 1)) ∧
    (∀ x : Int, ¬ (intPow 2 3 ∣ eval2 sqCoverPoly 5 x)) := by
  refine ⟨rfl, rfl, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_⟩
  intro x ⟨q, hq⟩
  simp only [sqCoverPoly, eval2, eval1, intPow, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] at hq
  have hsq : x * x - 5 = 8 * q := by omega
  have hdiv : x = 8 * (x / 8) + x % 8 := by omega
  have hmod1 : 0 ≤ x % 8 := by omega
  have hmod2 : x % 8 < 8 := by omega
  let r := x % 8
  let k := x / 8
  have hxr : x = 8 * k + r := hdiv
  rw [hxr] at hsq
  have hexp : (8 * k + r) * (8 * k + r) = 8 * (8 * k * k + 2 * k * r) + r * r := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : 8 * k * r + r * (8 * k) = 8 * (2 * k * r) := by
      have ha : r * (8 * k) = 8 * k * r := Int.mul_comm r (8 * k)
      have hb : 2 * k * r = k * r + k * r := by
        have : 2 * k = k + k := by omega
        rw [this, Int.add_mul]
      rw [ha, hb, Int.mul_add, Int.mul_assoc]
    have h2 : 8 * k * (8 * k) = 8 * (8 * k * k) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [h2]
    omega
  rw [hexp] at hsq
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr <;> (rw [hr] at hsq; omega)

end OMA.S_mo_242430

theorem OMA.solution : type_of% @OMA.S_mo_242430.main := by
  refine ⟨OMA.S_mo_242430.eval1_taylor2, ?_, OMA.S_mo_242430.sqCover_sharpness⟩
  intro P p a₀ x₀ u w e hp hroot hderiv huw a' ha'
  exact ⟨OMA.S_mo_242430.hensel_step P p a₀ x₀ u w a' e hderiv huw ha',
    OMA.S_mo_242430.hensel_all_prec P p a₀ x₀ u w a' e hroot hderiv huw ha',
    OMA.S_mo_242430.hensel_unique P p a₀ x₀ u w a' e hp hderiv huw ha'⟩
