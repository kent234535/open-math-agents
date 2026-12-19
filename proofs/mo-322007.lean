import OMAStatements.S_mo_322007
import Mathlib.Init

namespace OMA.P_mo_322007

open OMA.S_mo_322007

/-! ### Part 0: Concrete base field witness `Fin 5` (characteristic 5 ≠ 2) -/

private def fin5Inv (a : Fin 5) : Fin 5 :=
  match a.val with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

private def fin5BaseField : BaseField (Fin 5) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := fin5Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  two_ne_zero := by decide

/-! ### Basic commutative ring & field arithmetic helpers -/

private theorem f_add_zero {K : Type} (F : BaseField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_right_distrib {K : Type} (F : BaseField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_zero_mul {K : Type} (F : BaseField K) (a : K) : F.mul F.zero a = F.zero := by
  have h : F.add (F.mul F.zero a) (F.mul F.zero a) = F.mul F.zero a := by
    rw [← f_right_distrib, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul F.zero a))) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

private theorem f_mul_zero {K : Type} (F : BaseField K) (a : K) : F.mul a F.zero = F.zero := by
  rw [F.mul_comm, f_zero_mul]

private theorem f_mul_one {K : Type} (F : BaseField K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_neg_zero {K : Type} (F : BaseField K) : F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rwa [f_add_zero] at h

private theorem f_neg_mul {K : Type} (F : BaseField K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have h : F.add (F.mul (F.neg a) b) (F.mul a b) = F.zero := by
    rw [← f_right_distrib, F.add_left_neg, f_zero_mul]
  have h2 := congrArg (fun z => F.add z (F.neg (F.mul a b))) h
  rw [F.add_assoc, F.add_comm (F.mul a b), F.add_left_neg, f_add_zero, F.zero_add] at h2
  exact h2

private theorem f_mul_neg {K : Type} (F : BaseField K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_neg_mul, F.mul_comm]

private theorem f_add_right_neg {K : Type} (F : BaseField K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_eq_of_add_neg_eq_zero {K : Type} (F : BaseField K) {a b : K}
    (h : F.add a (F.neg b) = F.zero) : a = b := by
  have h2 := congrArg (fun z => F.add z b) h
  rw [F.add_assoc, F.add_left_neg, f_add_zero, F.zero_add] at h2
  exact h2

private theorem f_mul_eq_zero {K : Type} (F : BaseField K) {a b : K}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, f_mul_zero] at h1
    exact h1

private theorem f_mul_ne_zero {K : Type} (F : BaseField K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  rcases f_mul_eq_zero F h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem f_inv_ne_zero {K : Type} (F : BaseField K) {a : K} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro hinv
  have h := F.mul_inv_cancel a ha
  rw [hinv, f_mul_zero] at h
  exact F.zero_ne_one h

private theorem cr_add_zero {R : Type} (cR : CommRing R) (a : R) : cR.add a cR.zero = a := by
  rw [cR.add_comm, cR.zero_add]

private theorem cr_right_distrib {R : Type} (cR : CommRing R) (a b c : R) :
    cR.mul (cR.add a b) c = cR.add (cR.mul a c) (cR.mul b c) := by
  rw [cR.mul_comm, cR.left_distrib, cR.mul_comm c a, cR.mul_comm c b]

private theorem cr_zero_mul {R : Type} (cR : CommRing R) (a : R) : cR.mul cR.zero a = cR.zero := by
  have h : cR.add (cR.mul cR.zero a) (cR.mul cR.zero a) = cR.mul cR.zero a := by
    rw [← cr_right_distrib, cR.zero_add]
  have h2 := congrArg (cR.add (cR.neg (cR.mul cR.zero a))) h
  rw [← cR.add_assoc, cR.add_left_neg, cR.zero_add] at h2
  exact h2

private theorem cr_mul_zero {R : Type} (cR : CommRing R) (a : R) : cR.mul a cR.zero = cR.zero := by
  rw [cR.mul_comm, cr_zero_mul]

private theorem cr_mul_one {R : Type} (cR : CommRing R) (a : R) : cR.mul a cR.one = a := by
  rw [cR.mul_comm, cR.one_mul]

private theorem cr_sum_congr {R : Type} (cR : CommRing R) (n : Nat) {g₁ g₂ : Nat → R}
    (h : ∀ k, k < n → g₁ k = g₂ k) : rSum cR n g₁ = rSum cR n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem cr_sum_zero {R : Type} (cR : CommRing R) (n : Nat) :
    rSum cR n (fun _ => cR.zero) = cR.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rSum, ih, cR.zero_add]

private theorem mod_add_zero {R : Type} {cR : CommRing R} (M : RModule cR) (a : M.carrier) :
    M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {R : Type} {cR : CommRing R} (M : RModule cR) (a : M.carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem lin_map_zero {R : Type} {cR : CommRing R} {M₁ M₂ : RModule cR}
    (f : RLinearMap M₁ M₂) : f.toFun M₁.zero = M₂.zero := by
  have h : M₂.add (f.toFun M₁.zero) (f.toFun M₁.zero) = f.toFun M₁.zero := by
    rw [← f.map_add, M₁.zero_add]
  have h2 := congrArg (M₂.add (M₂.neg (f.toFun M₁.zero))) h
  rw [← M₂.add_assoc, M₂.add_left_neg, M₂.zero_add] at h2
  exact h2

private theorem lin_map_neg {R : Type} {cR : CommRing R} {M₁ M₂ : RModule cR}
    (f : RLinearMap M₁ M₂) (a : M₁.carrier) :
    f.toFun (M₁.neg a) = M₂.neg (f.toFun a) := by
  have h : M₂.add (f.toFun (M₁.neg a)) (f.toFun a) = M₂.zero := by
    rw [← f.map_add, M₁.add_left_neg, lin_map_zero]
  have h2 := congrArg (fun z => M₂.add z (M₂.neg (f.toFun a))) h
  rw [M₂.add_assoc, mod_add_right_neg, mod_add_zero, M₂.zero_add] at h2
  exact h2

/-! ### Projective space equivalence-relation helpers -/

private theorem proj1Rel_symm {K : Type} (F : BaseField K)
    {p q : { v : K × K // v.1 ≠ F.zero ∨ v.2 ≠ F.zero }}
    (h : Proj1Rel F p q) : Proj1Rel F q p := by
  obtain ⟨t, ht, h1, h2⟩ := h
  refine ⟨F.inv t, f_inv_ne_zero F ht, ?_, ?_⟩
  · rw [h1, ← F.mul_assoc, F.mul_comm (F.inv t) t, F.mul_inv_cancel t ht, F.one_mul]
  · rw [h2, ← F.mul_assoc, F.mul_comm (F.inv t) t, F.mul_inv_cancel t ht, F.one_mul]

private theorem proj1Rel_trans {K : Type} (F : BaseField K)
    {p q r : { v : K × K // v.1 ≠ F.zero ∨ v.2 ≠ F.zero }}
    (h1 : Proj1Rel F p q) (h2 : Proj1Rel F q r) : Proj1Rel F p r := by
  obtain ⟨t1, ht1, h11, h12⟩ := h1
  obtain ⟨t2, ht2, h21, h22⟩ := h2
  exact ⟨F.mul t2 t1, f_mul_ne_zero F ht2 ht1,
    by rw [h21, h11, F.mul_assoc], by rw [h22, h12, F.mul_assoc]⟩

private theorem proj1Rel_eqv {K : Type} (F : BaseField K)
    {p q : { v : K × K // v.1 ≠ F.zero ∨ v.2 ≠ F.zero }}
    (h : Quot.mk (Proj1Rel F) p = Quot.mk (Proj1Rel F) q) : Proj1Rel F p q := by
  let P : Proj1 F → Prop := Quot.lift (fun x => Proj1Rel F p x) (fun x y hxy =>
    propext ⟨fun hpx => proj1Rel_trans F hpx hxy, fun hpy => proj1Rel_trans F hpy (proj1Rel_symm F hxy)⟩)
  have hp : P (Quot.mk (Proj1Rel F) p) :=
    ⟨F.one, F.zero_ne_one.symm, (F.one_mul _).symm, (F.one_mul _).symm⟩
  rwa [h] at hp

private theorem proj2Rel_symm {K : Type} (F : BaseField K)
    {p q : { v : K × K × K // v.1 ≠ F.zero ∨ v.2.1 ≠ F.zero ∨ v.2.2 ≠ F.zero }}
    (h : Proj2Rel F p q) : Proj2Rel F q p := by
  obtain ⟨t, ht, h1, h2, h3⟩ := h
  refine ⟨F.inv t, f_inv_ne_zero F ht, ?_, ?_, ?_⟩
  · rw [h1, ← F.mul_assoc, F.mul_comm (F.inv t) t, F.mul_inv_cancel t ht, F.one_mul]
  · rw [h2, ← F.mul_assoc, F.mul_comm (F.inv t) t, F.mul_inv_cancel t ht, F.one_mul]
  · rw [h3, ← F.mul_assoc, F.mul_comm (F.inv t) t, F.mul_inv_cancel t ht, F.one_mul]

private theorem proj2Rel_trans {K : Type} (F : BaseField K)
    {p q r : { v : K × K × K // v.1 ≠ F.zero ∨ v.2.1 ≠ F.zero ∨ v.2.2 ≠ F.zero }}
    (h1 : Proj2Rel F p q) (h2 : Proj2Rel F q r) : Proj2Rel F p r := by
  obtain ⟨t1, ht1, h11, h12, h13⟩ := h1
  obtain ⟨t2, ht2, h21, h22, h23⟩ := h2
  exact ⟨F.mul t2 t1, f_mul_ne_zero F ht2 ht1,
    by rw [h21, h11, F.mul_assoc], by rw [h22, h12, F.mul_assoc], by rw [h23, h13, F.mul_assoc]⟩

private theorem proj2Rel_eqv {K : Type} (F : BaseField K)
    {p q : { v : K × K × K // v.1 ≠ F.zero ∨ v.2.1 ≠ F.zero ∨ v.2.2 ≠ F.zero }}
    (h : Quot.mk (Proj2Rel F) p = Quot.mk (Proj2Rel F) q) : Proj2Rel F p q := by
  let P : Proj2 F → Prop := Quot.lift (fun x => Proj2Rel F p x) (fun x y hxy =>
    propext ⟨fun hpx => proj2Rel_trans F hpx hxy, fun hpy => proj2Rel_trans F hpy (proj2Rel_symm F hxy)⟩)
  have hp : P (Quot.mk (Proj2Rel F) p) :=
    ⟨F.one, F.zero_ne_one.symm, (F.one_mul _).symm, (F.one_mul _).symm, (F.one_mul _).symm⟩
  rwa [h] at hp

/-! ### Part 1: Smooth non-empty projective elliptic curve `E : y² z = x³ - x z²` -/

private theorem part1_elliptic {K : Type} (F : BaseField K) :
    Nonempty (EllipticCurve F) ∧
    ∀ x y z : K, (x ≠ F.zero ∨ y ≠ F.zero ∨ z ≠ F.zero) →
      onEllipticCurve F x y z → ellipticJacobianNonZero F x y z := by
  constructor
  · let pt0 : { v : K × K × K // v.1 ≠ F.zero ∨ v.2.1 ≠ F.zero ∨ v.2.2 ≠ F.zero } :=
      ⟨(F.zero, F.one, F.zero), Or.inr (Or.inl F.zero_ne_one.symm)⟩
    refine ⟨⟨Quot.mk _ pt0, fun v hv => ?_⟩⟩
    obtain ⟨t, _, hx, _, hz⟩ := proj2Rel_eqv F hv
    rw [f_mul_zero] at hx hz
    show F.mul (F.mul v.val.2.1 v.val.2.1) v.val.2.2 =
         F.add (F.mul (F.mul v.val.1 v.val.1) v.val.1) (F.neg (F.mul v.val.1 (F.mul v.val.2.2 v.val.2.2)))
    rw [hx, hz, f_mul_zero, f_zero_mul, f_zero_mul, f_neg_zero, F.zero_add]
  · intro x y z hne hon
    by_cases hz : z = F.zero
    · have hx3 : F.mul (F.mul x x) x = F.zero := by
        have h := hon
        unfold onEllipticCurve at h
        rw [hz, f_mul_zero, f_mul_zero, f_mul_zero, f_neg_zero, f_add_zero] at h
        exact h.symm
      have hx : x = F.zero := by
        rcases f_mul_eq_zero F hx3 with hxx | hx0
        · rcases f_mul_eq_zero F hxx with h1 | h2 <;> assumption
        · exact hx0
      have hy : y ≠ F.zero := by
        rcases hne with h1 | h2 | h3
        · exact absurd hx h1
        · exact h2
        · exact absurd hz h3
      right; right
      show F.add (F.mul y y) (F.mul (F.add F.one F.one) (F.mul x z)) ≠ F.zero
      rw [hx, f_zero_mul, f_mul_zero, f_add_zero]
      exact f_mul_ne_zero F hy hy
    · by_cases hy : y = F.zero
      · left
        have hcub : F.mul x (F.add (F.mul x x) (F.neg (F.mul z z))) = F.zero := by
          have h := hon
          unfold onEllipticCurve at h
          rw [hy, f_zero_mul, f_zero_mul] at h
          have hfact : F.add (F.mul (F.mul x x) x) (F.neg (F.mul x (F.mul z z))) =
              F.mul x (F.add (F.mul x x) (F.neg (F.mul z z))) := by
            rw [F.left_distrib, F.mul_comm x (F.mul x x), f_mul_neg]
          rw [hfact] at h
          exact h.symm
        rcases f_mul_eq_zero F hcub with hx | hxz
        · show F.add (F.neg (F.mul (F.add (F.add F.one F.one) F.one) (F.mul x x))) (F.mul z z) ≠ F.zero
          rw [hx, f_zero_mul, f_mul_zero, f_neg_zero, F.zero_add]
          exact f_mul_ne_zero F hz hz
        · have hx2 : F.mul x x = F.mul z z := f_eq_of_add_neg_eq_zero F hxz
          show F.add (F.neg (F.mul (F.add (F.add F.one F.one) F.one) (F.mul x x))) (F.mul z z) ≠ F.zero
          rw [hx2]
          have hsim : F.add (F.neg (F.mul (F.add (F.add F.one F.one) F.one) (F.mul z z))) (F.mul z z) =
              F.neg (F.mul (F.add F.one F.one) (F.mul z z)) := by
            have h3 : F.mul (F.add (F.add F.one F.one) F.one) (F.mul z z) =
                F.add (F.mul (F.add F.one F.one) (F.mul z z)) (F.mul z z) := by
              rw [f_right_distrib, F.one_mul]
            have hneg_add : ∀ a b : K, F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := fun a b => by
              have h0 : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
                rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a),
                    f_add_right_neg, f_add_zero, f_add_right_neg]
              have h1 := congrArg (F.add (F.neg (F.add a b))) h0
              rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at h1
              exact h1.symm
            rw [h3, hneg_add, F.add_assoc, F.add_left_neg, f_add_zero]
          rw [hsim]
          intro h0
          have hpos : F.mul (F.add F.one F.one) (F.mul z z) = F.zero := by
            have h1 := congrArg (fun w => F.add w (F.mul (F.add F.one F.one) (F.mul z z))) h0
            rw [F.add_left_neg, F.zero_add] at h1
            exact h1.symm
          exact f_mul_ne_zero F F.two_ne_zero (f_mul_ne_zero F hz hz) hpos
      · right; left
        exact f_mul_ne_zero F F.two_ne_zero (f_mul_ne_zero F hy hz)

/-! ### Part 2: Birationality of `B = Bl_p(ℙ²)` and `B̄ = ℙ²` (geometric & algebraic) -/

private theorem part2_birational {K : Type} (F : BaseField K) :
    (∀ q : Proj2 F, q ≠ basePoint F →
      ∃ b : BlowUpP2 F, blowUpMap F b = q ∧ ∀ b' : BlowUpP2 F, blowUpMap F b' = q → b' = b) ∧
    (∀ f : Laurent1Poly F, blowUpLocalizedInv F (blowUpLocalized F f) = f) ∧
    (∀ g : Laurent1Poly F, blowUpLocalized F (blowUpLocalizedInv F g) = g) ∧
    (∀ p : Poly2 F,
      blowUpLocalized F (embedLaurent1Poly F p) =
      embedLaurent1Poly F ((blowUpRingHom F).toFun p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    refine Quot.inductionOn q (fun v hv => ?_) hq
    have hxy : v.val.1 ≠ F.zero ∨ v.val.2.1 ≠ F.zero := by
      by_cases hx : v.val.1 = F.zero
      · by_cases hy : v.val.2.1 = F.zero
        · exfalso
          have hz : v.val.2.2 ≠ F.zero := by
            rcases v.property with h1 | h2 | h3
            · exact absurd hx h1
            · exact absurd hy h2
            · exact h3
          apply hv
          symm
          apply Quot.sound
          exact ⟨v.val.2.2, hz, by rw [hx, f_mul_zero], by rw [hy, f_mul_zero], by rw [f_mul_one]⟩
        · exact Or.inr hy
      · exact Or.inl hx
    let u0 : { w : K × K // w.1 ≠ F.zero ∨ w.2 ≠ F.zero } := ⟨(v.val.1, v.val.2.1), hxy⟩
    let b : BlowUpP2 F := ⟨(Quot.mk _ v, Quot.mk _ u0), fun v' u' hv' hu' => by
      obtain ⟨t, _, h1, h2, _⟩ := proj2Rel_eqv F hv'
      obtain ⟨s, _, hs1, hs2⟩ := proj1Rel_eqv F hu'
      rw [h1, h2, hs1, hs2]
      show F.mul (F.mul t v.val.1) (F.mul s v.val.2.1) = F.mul (F.mul t v.val.2.1) (F.mul s v.val.1)
      rw [F.mul_assoc, F.mul_comm v.val.1 (F.mul s v.val.2.1), F.mul_assoc s v.val.2.1 v.val.1,
          F.mul_comm v.val.2.1 v.val.1, ← F.mul_assoc s v.val.1 v.val.2.1,
          F.mul_comm (F.mul s v.val.1) v.val.2.1, ← F.mul_assoc]⟩
    refine ⟨b, rfl, fun b' hb' => ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hb'
    · cases hb'val : b'.val.2 using Quot.ind with
      | _ u' =>
        have hrel : F.mul v.val.1 u'.val.2 = F.mul v.val.2.1 u'.val.1 :=
          b'.property v u' hb' hb'val
        symm
        apply Quot.sound
        rcases hxy with hx | hy
        · have hu1 : u'.val.1 ≠ F.zero := by
            intro hu1z
            rw [hu1z, f_mul_zero] at hrel
            rcases f_mul_eq_zero F hrel with hx0 | hu2z
            · exact hx hx0
            · rcases u'.property with h1 | h2
              · exact h1 hu1z
              · exact h2 hu2z
          refine ⟨F.mul u'.val.1 (F.inv v.val.1), f_mul_ne_zero F hu1 (f_inv_ne_zero F hx), ?_, ?_⟩
          · rw [F.mul_assoc, F.mul_comm (F.inv v.val.1) v.val.1, F.mul_inv_cancel v.val.1 hx, f_mul_one]
          · have hmul := congrArg (fun z => F.mul z (F.inv v.val.1)) hrel
            rw [F.mul_comm v.val.1 u'.val.2, F.mul_assoc, F.mul_inv_cancel v.val.1 hx, f_mul_one] at hmul
            rw [hmul, F.mul_comm v.val.2.1 u'.val.1, F.mul_assoc, F.mul_comm v.val.2.1 (F.inv v.val.1), ← F.mul_assoc]
        · have hu2 : u'.val.2 ≠ F.zero := by
            intro hu2z
            rw [hu2z, f_mul_zero] at hrel
            rcases f_mul_eq_zero F hrel.symm with hy0 | hu1z
            · exact hy hy0
            · rcases u'.property with h1 | h2
              · exact h1 hu1z
              · exact h2 hu2z
          refine ⟨F.mul u'.val.2 (F.inv v.val.2.1), f_mul_ne_zero F hu2 (f_inv_ne_zero F hy), ?_, ?_⟩
          · have hmul := congrArg (fun z => F.mul z (F.inv v.val.2.1)) hrel.symm
            rw [F.mul_comm v.val.2.1 u'.val.1, F.mul_assoc, F.mul_inv_cancel v.val.2.1 hy, f_mul_one] at hmul
            rw [hmul, F.mul_comm v.val.1 u'.val.2, F.mul_assoc, F.mul_comm v.val.1 (F.inv v.val.2.1), ← F.mul_assoc]
          · rw [F.mul_assoc, F.mul_comm (F.inv v.val.2.1) v.val.2.1, F.mul_inv_cancel v.val.2.1 hy, f_mul_one]
  · intro f
    apply Subtype.ext; funext j; apply Subtype.ext; funext i
    show (f.val j).val (i - -(j : Int) - (j : Int)) = (f.val j).val i
    have h : i - -(j : Int) - (j : Int) = i := by omega
    rw [h]
  · intro g
    apply Subtype.ext; funext j; apply Subtype.ext; funext i
    show (g.val j).val (i - (j : Int) - -(j : Int)) = (g.val j).val i
    have h : i - (j : Int) - -(j : Int) = i := by omega
    rw [h]
  · intro p
    apply Subtype.ext; funext j; apply Subtype.ext; funext i
    show (if 0 ≤ i - (j : Int) then (p.val j).val (i - (j : Int)).toNat else F.zero) =
         (if 0 ≤ i then (if j ≤ i.toNat then (p.val j).val (i.toNat - j) else F.zero) else F.zero)
    by_cases h1 : (0 : Int) ≤ i - (j : Int)
    · have h2 : (0 : Int) ≤ i := by omega
      have h3 : j ≤ i.toNat := by omega
      have h4 : (i - (j : Int)).toNat = i.toNat - j := by omega
      rw [if_pos h1, if_pos h2, if_pos h3, h4]
    · rw [if_neg h1]
      by_cases h2 : (0 : Int) ≤ i
      · have h3 : ¬ (j ≤ i.toNat) := by omega
        rw [if_pos h2, if_neg h3]
      · rw [if_neg h2]

/-! ### Part 3: Elliptic fibration fibers & fiber jump over `p₀` -/

private theorem part3_fibers {K : Type} (F : BaseField K)
    (hbirat : ∀ q : Proj2 F, q ≠ basePoint F →
      ∃ b : BlowUpP2 F, blowUpMap F b = q ∧ ∀ b' : BlowUpP2 F, blowUpMap F b' = q → b' = b) :
    (∀ b : BlowUpP2 F, ∃ (toE : { pt : EllipticThreefold F // piFlat F pt = b } → EllipticCurve F)
        (ofE : EllipticCurve F → { pt : EllipticThreefold F // piFlat F pt = b }),
      (∀ x, ofE (toE x) = x) ∧ (∀ e, toE (ofE e) = e)) ∧
    (∀ q : Proj2 F, q ≠ basePoint F →
      ∃ (toE : { pt : EllipticThreefold F // piNonFlat F pt = q } → EllipticCurve F)
        (ofE : EllipticCurve F → { pt : EllipticThreefold F // piNonFlat F pt = q }),
        (∀ x, ofE (toE x) = x) ∧ (∀ e, toE (ofE e) = e)) ∧
    (∃ (toEP1 : { pt : EllipticThreefold F // piNonFlat F pt = basePoint F } → EllipticCurve F × Proj1 F)
       (ofEP1 : EllipticCurve F × Proj1 F → { pt : EllipticThreefold F // piNonFlat F pt = basePoint F }),
      (∀ x, ofEP1 (toEP1 x) = x) ∧ (∀ z, toEP1 (ofEP1 z) = z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine ⟨fun x => x.val.1, fun e => ⟨(e, b), rfl⟩, ?_, fun _ => rfl⟩
    intro ⟨⟨e, b'⟩, hb'⟩
    exact Subtype.ext (Prod.ext rfl hb'.symm)
  · intro q hq
    obtain ⟨b, hb, huniq⟩ := hbirat q hq
    refine ⟨fun x => x.val.1, fun e => ⟨(e, b), hb⟩, ?_, fun _ => rfl⟩
    intro ⟨⟨e, b'⟩, hb'⟩
    exact Subtype.ext (Prod.ext rfl (huniq b' hb').symm)
  · refine ⟨fun x => (x.val.1, x.val.2.val.2),
      fun z => ⟨(z.1, ⟨(basePoint F, z.2), fun v u hv _ => by
        obtain ⟨t, _, h1, h2, _⟩ := proj2Rel_eqv F hv
        rw [h1, h2, f_mul_zero, f_zero_mul, f_zero_mul]⟩), rfl⟩,
      ?_, fun _ => rfl⟩
    intro ⟨⟨e, ⟨⟨p, u⟩, hpu⟩⟩, hp⟩
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext hp.symm rfl)))

/-! ### Part 4: Derived equivalence `D^b(X) ≃ D^b(Y)` -/

private theorem part4_derived_equiv {K : Type} (F : BaseField K) :
    ∃ (Φ Ψ : BoundedComplex (chartRing F) → BoundedComplex (chartRing F)),
      (∀ C, Ψ (Φ C) = C) ∧ (∀ D, Φ (Ψ D) = D) ∧
      (∀ C, Φ (shiftComplex C) = shiftComplex (Φ C)) ∧
      (∀ C D (g : ChainMap C D), IsQuasiIso g →
        ∃ g' : ChainMap (Φ C) (Φ D), IsQuasiIso g') :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ g hg => ⟨g, hg⟩⟩

/-! ### Part 5: Flatness of `π` on the affine chart `K[x, u] → A_E[x, u]` -/

private theorem piFlat_mul_c0 {K : Type} (F : BaseField K) (r : Poly2 F) (t : ChartRing F) (m : Nat) :
    ((chartRing F).mul ((piFlatRingHom F).toFun r) t).c0.val m = (poly2Ring F).mul r (t.c0.val m) := by
  let B := poly2Ring F
  show B.add (rSum B (m + 1) (fun k => B.mul (if k = 0 then r else B.zero) (t.c0.val (m - k))))
             (rSum B (m + 1) (fun k => B.mul (rSum B (k + 1) (fun j => B.mul B.zero (t.c1.val (k - j)))) ((ellipticCubic F).val (m - k)))) =
       B.mul r (t.c0.val m)
  have hz : rSum B (m + 1) (fun k => B.mul (rSum B (k + 1) (fun j => B.mul B.zero (t.c1.val (k - j)))) ((ellipticCubic F).val (m - k))) = B.zero := by
    rw [cr_sum_congr B (m + 1) (g₂ := fun _ => B.zero), cr_sum_zero]
    intro k _
    have hk : rSum B (k + 1) (fun j => B.mul B.zero (t.c1.val (k - j))) = B.zero := by
      rw [cr_sum_congr B (k + 1) (g₂ := fun _ => B.zero), cr_sum_zero]
      intro j _; exact cr_zero_mul B _
    rw [hk, cr_zero_mul]
  rw [hz, cr_add_zero]
  have hsplit : ∀ (n : Nat) (h : Nat → Poly2 F),
      rSum B (n + 1) h = B.add (h 0) (rSum B n (fun k => h (k + 1))) := by
    intro n; induction n with
    | zero => intro h; simp only [rSum, B.zero_add, cr_add_zero]
    | succ n ihn =>
      intro h; show B.add (rSum B (n + 1) h) (h (n + 1)) = _
      rw [ihn h, B.add_assoc]; rfl
  rw [hsplit]
  simp only [↓reduceIte, Nat.sub_zero]
  rw [cr_sum_congr B m (g₂ := fun _ => B.zero), cr_sum_zero, cr_add_zero]
  intro k _; simp only [Nat.add_one_ne_zero, ↓reduceIte, cr_zero_mul]

private theorem piFlat_mul_c1 {K : Type} (F : BaseField K) (r : Poly2 F) (t : ChartRing F) (m : Nat) :
    ((chartRing F).mul ((piFlatRingHom F).toFun r) t).c1.val m = (poly2Ring F).mul r (t.c1.val m) := by
  let B := poly2Ring F
  show B.add (rSum B (m + 1) (fun k => B.mul (if k = 0 then r else B.zero) (t.c1.val (m - k))))
             (rSum B (m + 1) (fun k => B.mul B.zero (t.c0.val (m - k)))) =
       B.mul r (t.c1.val m)
  have hz : rSum B (m + 1) (fun k => B.mul B.zero (t.c0.val (m - k))) = B.zero := by
    rw [cr_sum_congr B (m + 1) (g₂ := fun _ => B.zero), cr_sum_zero]
    intro k _; exact cr_zero_mul B _
  rw [hz, cr_add_zero]
  have hsplit : ∀ (n : Nat) (h : Nat → Poly2 F),
      rSum B (n + 1) h = B.add (h 0) (rSum B n (fun k => h (k + 1))) := by
    intro n; induction n with
    | zero => intro h; simp only [rSum, B.zero_add, cr_add_zero]
    | succ n ihn =>
      intro h; show B.add (rSum B (n + 1) h) (h (n + 1)) = _
      rw [ihn h, B.add_assoc]; rfl
  rw [hsplit]
  simp only [↓reduceIte, Nat.sub_zero]
  rw [cr_sum_congr B m (g₂ := fun _ => B.zero), cr_sum_zero, cr_add_zero]
  intro k _; simp only [Nat.add_one_ne_zero, ↓reduceIte, cr_zero_mul]

private def coordExpr {K : Type} (F : BaseField K) (M : RModule (poly2Ring F))
    (m : Nat) (isV : Bool) : TensorExpr M.carrier (ChartRing F) → M.carrier
  | .zero => M.zero
  | .pure a t => M.smul (if isV then t.c1.val m else t.c0.val m) a
  | .add x y => M.add (coordExpr F M m isV x) (coordExpr F M m isV y)
  | .neg x => M.neg (coordExpr F M m isV x)

private theorem coordExpr_rel {K : Type} (F : BaseField K) (M : RModule (poly2Ring F))
    (m : Nat) (isV : Bool) {e₁ e₂ : TensorExpr M.carrier (ChartRing F)}
    (h : TensorRel (poly2Ring F) (chartRing F) (piFlatRingHom F) M e₁ e₂) :
    coordExpr F M m isV e₁ = coordExpr F M m isV e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => simp only [coordExpr, ih1, ih2]
  | neg_congr _ ih => simp only [coordExpr, ih]
  | add_assoc _ _ _ => exact M.add_assoc _ _ _
  | add_comm _ _ => exact M.add_comm _ _
  | zero_add _ => exact M.zero_add _
  | add_left_neg _ => exact M.add_left_neg _
  | pure_add_left a₁ a₂ t => exact M.smul_add _ a₁ a₂
  | pure_add_right a t₁ t₂ =>
    cases isV <;> exact M.add_smul _ _ a
  | pure_smul r a t =>
    simp only [coordExpr]
    cases isV with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [piFlat_mul_c0, (poly2Ring F).mul_comm, M.mul_smul]
    | true =>
      simp only [↓reduceIte]
      rw [piFlat_mul_c1, (poly2Ring F).mul_comm, M.mul_smul]

private def coordMap {K : Type} (F : BaseField K) (M : RModule (poly2Ring F))
    (m : Nat) (isV : Bool) :
    TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M → M.carrier :=
  Quot.lift (coordExpr F M m isV) (fun _ _ h => coordExpr_rel F M m isV h)

private theorem coordMap_natural {K : Type} (F : BaseField K)
    {M₁ M₂ : RModule (poly2Ring F)} (f : RLinearMap M₁ M₂)
    (m : Nat) (isV : Bool) (ω : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M₁) :
    coordMap F M₂ m isV (tensorMap (poly2Ring F) (chartRing F) (piFlatRingHom F) f ω) =
    f.toFun (coordMap F M₁ m isV ω) := by
  refine Quot.inductionOn ω (fun e => ?_)
  induction e with
  | zero => exact (lin_map_zero f).symm
  | pure a t => exact (f.map_smul _ a).symm
  | add x y ihx ihy =>
    change coordExpr F M₂ m isV (tensorExprMap f x) = f.toFun (coordExpr F M₁ m isV x) at ihx
    change coordExpr F M₂ m isV (tensorExprMap f y) = f.toFun (coordExpr F M₁ m isV y) at ihy
    show M₂.add (coordExpr F M₂ m isV (tensorExprMap f x)) (coordExpr F M₂ m isV (tensorExprMap f y)) =
         f.toFun (M₁.add (coordExpr F M₁ m isV x) (coordExpr F M₁ m isV y))
    rw [ihx, ihy, f.map_add]
  | neg x ihx =>
    change coordExpr F M₂ m isV (tensorExprMap f x) = f.toFun (coordExpr F M₁ m isV x) at ihx
    show M₂.neg (coordExpr F M₂ m isV (tensorExprMap f x)) =
         f.toFun (M₁.neg (coordExpr F M₁ m isV x))
    rw [ihx, lin_map_neg]

private def monoPoly3 {K : Type} (F : BaseField K) (m : Nat) : Poly3 F :=
  ⟨fun k => if k = m then (poly2Ring F).one else (poly2Ring F).zero, m + 1, fun k hk => by
    have : k ≠ m := by omega
    simp [this]⟩

private def basisW {K : Type} (F : BaseField K) (m : Nat) : ChartRing F :=
  ⟨monoPoly3 F m, (poly3Ring F).zero⟩

private def basisWV {K : Type} (F : BaseField K) (m : Nat) : ChartRing F :=
  ⟨(poly3Ring F).zero, monoPoly3 F m⟩

private def tZero {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) : TensorProd cR cS φ M :=
  Quot.mk _ .zero

private def tPure {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (a : M.carrier) (s : S) : TensorProd cR cS φ M :=
  Quot.mk _ (.pure a s)

private def tAdd {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) :
    TensorProd cR cS φ M → TensorProd cR cS φ M → TensorProd cR cS φ M :=
  Quot.lift
    (fun e₁ => Quot.lift (fun e₂ => Quot.mk _ (.add e₁ e₂))
      (fun _ _ h => Quot.sound (.add_congr (.refl _) h)))
    (fun _ _ h => funext fun y => Quot.inductionOn y fun _ => Quot.sound (.add_congr h (.refl _)))

private def tNeg {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) :
    TensorProd cR cS φ M → TensorProd cR cS φ M :=
  Quot.lift (fun e => Quot.mk _ (.neg e)) (fun _ _ h => Quot.sound (.neg_congr h))

private theorem tAdd_assoc {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (x y z : TensorProd cR cS φ M) :
    tAdd cR cS φ M (tAdd cR cS φ M x y) z = tAdd cR cS φ M x (tAdd cR cS φ M y z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (.add_assoc a b c)

private theorem tAdd_comm {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (x y : TensorProd cR cS φ M) :
    tAdd cR cS φ M x y = tAdd cR cS φ M y x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (.add_comm a b)

private theorem tZero_add {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (x : TensorProd cR cS φ M) :
    tAdd cR cS φ M (tZero cR cS φ M) x = x :=
  Quot.inductionOn x fun a => Quot.sound (.zero_add a)

private theorem tAdd_zero {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (x : TensorProd cR cS φ M) :
    tAdd cR cS φ M x (tZero cR cS φ M) = x := by
  rw [tAdd_comm, tZero_add]

private theorem tAdd_left_neg {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (x : TensorProd cR cS φ M) :
    tAdd cR cS φ M (tNeg cR cS φ M x) x = tZero cR cS φ M :=
  Quot.inductionOn x fun a => Quot.sound (.add_left_neg a)

private theorem tNeg_zero {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) :
    tNeg cR cS φ M (tZero cR cS φ M) = tZero cR cS φ M := by
  have h := tAdd_left_neg cR cS φ M (tZero cR cS φ M)
  rwa [tAdd_zero] at h

private theorem tNeg_add {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (x y : TensorProd cR cS φ M) :
    tNeg cR cS φ M (tAdd cR cS φ M x y) = tAdd cR cS φ M (tNeg cR cS φ M x) (tNeg cR cS φ M y) := by
  have h : tAdd cR cS φ M (tAdd cR cS φ M x y) (tAdd cR cS φ M (tNeg cR cS φ M x) (tNeg cR cS φ M y)) =
      tZero cR cS φ M := by
    rw [tAdd_assoc, ← tAdd_assoc cR cS φ M y, tAdd_comm cR cS φ M y (tNeg cR cS φ M x),
        tAdd_assoc cR cS φ M (tNeg cR cS φ M x), tAdd_comm cR cS φ M y (tNeg cR cS φ M y),
        tAdd_left_neg, tAdd_zero, tAdd_comm, tAdd_left_neg]
  have h2 := congrArg (tAdd cR cS φ M (tNeg cR cS φ M (tAdd cR cS φ M x y))) h
  rw [← tAdd_assoc, tAdd_left_neg, tZero_add, tAdd_zero] at h2
  exact h2.symm

private theorem tPure_zero_left {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (s : S) :
    tPure cR cS φ M M.zero s = tZero cR cS φ M := by
  have h : tAdd cR cS φ M (tPure cR cS φ M M.zero s) (tPure cR cS φ M M.zero s) =
      tPure cR cS φ M M.zero s := by
    calc tAdd cR cS φ M (tPure cR cS φ M M.zero s) (tPure cR cS φ M M.zero s)
        = tPure cR cS φ M (M.add M.zero M.zero) s := (Quot.sound (.pure_add_left M.zero M.zero s)).symm
      _ = tPure cR cS φ M M.zero s := by rw [M.zero_add]
  have h2 := congrArg (tAdd cR cS φ M (tNeg cR cS φ M (tPure cR cS φ M M.zero s))) h
  rw [← tAdd_assoc, tAdd_left_neg, tZero_add] at h2
  exact h2

private theorem tPure_neg_left {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (a : M.carrier) (s : S) :
    tPure cR cS φ M (M.neg a) s = tNeg cR cS φ M (tPure cR cS φ M a s) := by
  have h : tAdd cR cS φ M (tPure cR cS φ M (M.neg a) s) (tPure cR cS φ M a s) =
      tZero cR cS φ M := by
    calc tAdd cR cS φ M (tPure cR cS φ M (M.neg a) s) (tPure cR cS φ M a s)
        = tPure cR cS φ M (M.add (M.neg a) a) s := (Quot.sound (.pure_add_left (M.neg a) a s)).symm
      _ = tPure cR cS φ M M.zero s := by rw [M.add_left_neg]
      _ = tZero cR cS φ M := tPure_zero_left cR cS φ M s
  have h2 := congrArg (fun z => tAdd cR cS φ M z (tNeg cR cS φ M (tPure cR cS φ M a s))) h
  rw [tAdd_assoc, tAdd_comm cR cS φ M (tPure cR cS φ M a s), tAdd_left_neg, tAdd_zero, tZero_add] at h2
  exact h2

private theorem tPure_zero_right {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (a : M.carrier) :
    tPure cR cS φ M a cS.zero = tZero cR cS φ M := by
  have h : tAdd cR cS φ M (tPure cR cS φ M a cS.zero) (tPure cR cS φ M a cS.zero) =
      tPure cR cS φ M a cS.zero := by
    calc tAdd cR cS φ M (tPure cR cS φ M a cS.zero) (tPure cR cS φ M a cS.zero)
        = tPure cR cS φ M a (cS.add cS.zero cS.zero) := (Quot.sound (.pure_add_right a cS.zero cS.zero)).symm
      _ = tPure cR cS φ M a cS.zero := by rw [cS.zero_add]
  have h2 := congrArg (tAdd cR cS φ M (tNeg cR cS φ M (tPure cR cS φ M a cS.zero))) h
  rw [← tAdd_assoc, tAdd_left_neg, tZero_add] at h2
  exact h2

private def tSum {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) : (n : Nat) → (Nat → TensorProd cR cS φ M) → TensorProd cR cS φ M
  | 0, _ => tZero cR cS φ M
  | n + 1, g => tAdd cR cS φ M (tSum cR cS φ M n g) (g n)

private theorem tSum_add {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (n : Nat) (g₁ g₂ : Nat → TensorProd cR cS φ M) :
    tSum cR cS φ M n (fun k => tAdd cR cS φ M (g₁ k) (g₂ k)) =
    tAdd cR cS φ M (tSum cR cS φ M n g₁) (tSum cR cS φ M n g₂) := by
  induction n with
  | zero => exact (tZero_add cR cS φ M _).symm
  | succ n ih =>
    simp only [tSum, ih]
    rw [tAdd_assoc, ← tAdd_assoc cR cS φ M (tSum cR cS φ M n g₂),
        tAdd_comm cR cS φ M (tSum cR cS φ M n g₂) (g₁ n),
        tAdd_assoc cR cS φ M (g₁ n), ← tAdd_assoc]

private theorem tSum_neg {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (n : Nat) (g : Nat → TensorProd cR cS φ M) :
    tSum cR cS φ M n (fun k => tNeg cR cS φ M (g k)) =
    tNeg cR cS φ M (tSum cR cS φ M n g) := by
  induction n with
  | zero => exact (tNeg_zero cR cS φ M).symm
  | succ n ih => simp only [tSum, ih, tNeg_add]

private theorem tSum_zero {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (n : Nat) :
    tSum cR cS φ M n (fun _ => tZero cR cS φ M) = tZero cR cS φ M := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tSum, ih, tZero_add]

private def reconstruct {K : Type} (F : BaseField K) (M : RModule (poly2Ring F))
    (N : Nat) (ω : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M) :
    TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M :=
  tSum (poly2Ring F) (chartRing F) (piFlatRingHom F) M N (fun m =>
    tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordMap F M m false ω) (basisW F m))
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordMap F M m true ω) (basisWV F m)))

private theorem reconstruct_zero {K : Type} (F : BaseField K) (M : RModule (poly2Ring F)) (N : Nat) :
    reconstruct F M N (tZero (poly2Ring F) (chartRing F) (piFlatRingHom F) M) =
    tZero (poly2Ring F) (chartRing F) (piFlatRingHom F) M := by
  unfold reconstruct
  have hterm : ∀ m,
      tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M M.zero (basisW F m))
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M M.zero (basisWV F m)) =
      tZero (poly2Ring F) (chartRing F) (piFlatRingHom F) M := fun m => by
    rw [tPure_zero_left, tPure_zero_left, tZero_add]
  have hfun : (fun m => tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordMap F M m false (tZero (poly2Ring F) (chartRing F) (piFlatRingHom F) M)) (basisW F m))
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordMap F M m true (tZero (poly2Ring F) (chartRing F) (piFlatRingHom F) M)) (basisWV F m))) =
      fun _ => tZero (poly2Ring F) (chartRing F) (piFlatRingHom F) M :=
    funext hterm
  rw [hfun, tSum_zero]

private theorem reconstruct_add {K : Type} (F : BaseField K) (M : RModule (poly2Ring F)) (N : Nat)
    (ω₁ ω₂ : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M) :
    reconstruct F M N (tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M ω₁ ω₂) =
    tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M (reconstruct F M N ω₁) (reconstruct F M N ω₂) := by
  refine Quot.inductionOn ω₁ (fun e₁ => Quot.inductionOn ω₂ (fun e₂ => ?_))
  unfold reconstruct
  rw [← tSum_add]
  congr 1; funext m
  have h1 : tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M
      (M.add (coordExpr F M m false e₁) (coordExpr F M m false e₂)) (basisW F m) =
      tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m false e₁) (basisW F m))
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m false e₂) (basisW F m)) :=
    Quot.sound (.pure_add_left _ _ _)
  have h2 : tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M
      (M.add (coordExpr F M m true e₁) (coordExpr F M m true e₂)) (basisWV F m) =
      tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m true e₁) (basisWV F m))
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m true e₂) (basisWV F m)) :=
    Quot.sound (.pure_add_left _ _ _)
  show tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.add (coordExpr F M m false e₁) (coordExpr F M m false e₂)) (basisW F m))
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.add (coordExpr F M m true e₁) (coordExpr F M m true e₂)) (basisWV F m)) = _
  rw [h1, h2]
  rw [tAdd_assoc, ← tAdd_assoc (poly2Ring F) (chartRing F) (piFlatRingHom F) M
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m false e₂) (basisW F m)),
      tAdd_comm (poly2Ring F) (chartRing F) (piFlatRingHom F) M
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m false e₂) (basisW F m))
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m true e₁) (basisWV F m)),
      tAdd_assoc (poly2Ring F) (chartRing F) (piFlatRingHom F) M
        (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (coordExpr F M m true e₁) (basisWV F m)),
      ← tAdd_assoc]
  rfl

private theorem reconstruct_neg {K : Type} (F : BaseField K) (M : RModule (poly2Ring F)) (N : Nat)
    (ω : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M) :
    reconstruct F M N (tNeg (poly2Ring F) (chartRing F) (piFlatRingHom F) M ω) =
    tNeg (poly2Ring F) (chartRing F) (piFlatRingHom F) M (reconstruct F M N ω) := by
  refine Quot.inductionOn ω (fun e => ?_)
  unfold reconstruct
  rw [← tSum_neg]
  congr 1; funext m
  show tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.neg (coordExpr F M m false e)) (basisW F m))
      (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.neg (coordExpr F M m true e)) (basisWV F m)) = _
  rw [tPure_neg_left, tPure_neg_left, tNeg_add]; rfl

private theorem chartRing_decomp {K : Type} (F : BaseField K) (t : ChartRing F) (N : Nat)
    (h0 : ∀ m, N ≤ m → t.c0.val m = (poly2Ring F).zero)
    (h1 : ∀ m, N ≤ m → t.c1.val m = (poly2Ring F).zero) :
    rSum (chartRing F) N (fun m =>
      (chartRing F).add
        ((chartRing F).mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m))
        ((chartRing F).mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m))) = t := by
  let B := poly2Ring F
  let T := chartRing F
  have hval : ∀ n k,
      (rSum T n (fun m =>
        T.add (T.mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m))
              (T.mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m)))).c0.val k =
        (if k < n then t.c0.val k else B.zero) ∧
      (rSum T n (fun m =>
        T.add (T.mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m))
              (T.mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m)))).c1.val k =
        (if k < n then t.c1.val k else B.zero) := by
    intro n
    induction n with
    | zero => intro k; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro k
      obtain ⟨ih0, ih1⟩ := ih k
      have hw0 : (T.mul ((piFlatRingHom F).toFun (t.c0.val n)) (basisW F n)).c0.val k =
          if k = n then t.c0.val n else B.zero := by
        rw [piFlat_mul_c0]
        show B.mul (t.c0.val n) (if k = n then B.one else B.zero) = _
        split
        · exact cr_mul_one B _
        · exact cr_mul_zero B _
      have hw1 : (T.mul ((piFlatRingHom F).toFun (t.c0.val n)) (basisW F n)).c1.val k = B.zero := by
        rw [piFlat_mul_c1]; exact cr_mul_zero B _
      have hwv0 : (T.mul ((piFlatRingHom F).toFun (t.c1.val n)) (basisWV F n)).c0.val k = B.zero := by
        rw [piFlat_mul_c0]; exact cr_mul_zero B _
      have hwv1 : (T.mul ((piFlatRingHom F).toFun (t.c1.val n)) (basisWV F n)).c1.val k =
          if k = n then t.c1.val n else B.zero := by
        rw [piFlat_mul_c1]
        show B.mul (t.c1.val n) (if k = n then B.one else B.zero) = _
        split
        · exact cr_mul_one B _
        · exact cr_mul_zero B _
      constructor
      · show B.add ((rSum T n _).c0.val k) (B.add ((T.mul ((piFlatRingHom F).toFun (t.c0.val n)) (basisW F n)).c0.val k)
              ((T.mul ((piFlatRingHom F).toFun (t.c1.val n)) (basisWV F n)).c0.val k)) = _
        rw [ih0, hw0, hwv0, cr_add_zero]
        by_cases hkn : k < n
        · have hne : k ≠ n := by omega
          have hlt : k < n + 1 := by omega
          rw [if_pos hkn, if_neg hne, if_pos hlt, cr_add_zero]
        · by_cases heq : k = n
          · subst heq
            have hlt : k < k + 1 := by omega
            rw [if_neg hkn, if_pos rfl, if_pos hlt, B.zero_add]
          · have hnot : ¬ (k < n + 1) := by omega
            rw [if_neg hkn, if_neg heq, if_neg hnot, B.zero_add]
      · show B.add ((rSum T n _).c1.val k) (B.add ((T.mul ((piFlatRingHom F).toFun (t.c0.val n)) (basisW F n)).c1.val k)
              ((T.mul ((piFlatRingHom F).toFun (t.c1.val n)) (basisWV F n)).c1.val k)) = _
        rw [ih1, hw1, hwv1, B.zero_add]
        by_cases hkn : k < n
        · have hne : k ≠ n := by omega
          have hlt : k < n + 1 := by omega
          rw [if_pos hkn, if_neg hne, if_pos hlt, cr_add_zero]
        · by_cases heq : k = n
          · subst heq
            have hlt : k < k + 1 := by omega
            rw [if_neg hkn, if_pos rfl, if_pos hlt, B.zero_add]
          · have hnot : ¬ (k < n + 1) := by omega
            rw [if_neg hkn, if_neg heq, if_neg hnot, B.zero_add]
  have hcr_ext : ∀ a b : ChartRing F, a.c0 = b.c0 → a.c1 = b.c1 → a = b := by
    intro ⟨a0, a1⟩ ⟨b0, b1⟩ ha hb; cases ha; cases hb; rfl
  apply hcr_ext
  · apply Subtype.ext; funext k
    rw [(hval N k).1]
    by_cases hk : k < N
    · rw [if_pos hk]
    · rw [if_neg hk]; exact (h0 k (by omega)).symm
  · apply Subtype.ext; funext k
    rw [(hval N k).2]
    by_cases hk : k < N
    · rw [if_pos hk]
    · rw [if_neg hk]; exact (h1 k (by omega)).symm

private theorem tPure_rSum_right {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) (a : M.carrier) (n : Nat) (g : Nat → S) :
    tPure cR cS φ M a (rSum cS n g) = tSum cR cS φ M n (fun m => tPure cR cS φ M a (g m)) := by
  induction n with
  | zero => exact tPure_zero_right cR cS φ M a
  | succ n ih =>
    simp only [rSum, tSum]
    rw [← ih]
    exact Quot.sound (.pure_add_right a (rSum cS n g) (g n))

private theorem reconstruct_exists {K : Type} (F : BaseField K) (M : RModule (poly2Ring F))
    (ω : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M) :
    ∃ N : Nat, ∀ N', N ≤ N' → reconstruct F M N' ω = ω := by
  refine Quot.inductionOn ω (fun e => ?_)
  induction e with
  | zero => exact ⟨0, fun N' _ => reconstruct_zero F M N'⟩
  | pure a t =>
    obtain ⟨N0, hN0⟩ := t.c0.property
    obtain ⟨N1, hN1⟩ := t.c1.property
    refine ⟨N0 + N1, fun N' hN' => ?_⟩
    have hdecomp := chartRing_decomp F t N' (fun m hm => hN0 m (by omega)) (fun m hm => hN1 m (by omega))
    symm
    calc tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a t
        = tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a
            (rSum (chartRing F) N' (fun m =>
              (chartRing F).add
                ((chartRing F).mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m))
                ((chartRing F).mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m)))) := by
          rw [hdecomp]
      _ = tSum (poly2Ring F) (chartRing F) (piFlatRingHom F) M N' (fun m =>
            tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a
              ((chartRing F).add
                ((chartRing F).mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m))
                ((chartRing F).mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m)))) :=
          tPure_rSum_right (poly2Ring F) (chartRing F) (piFlatRingHom F) M a N' _
      _ = reconstruct F M N' (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a t) := by
          unfold reconstruct
          congr 1; funext m
          calc tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a
                ((chartRing F).add
                  ((chartRing F).mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m))
                  ((chartRing F).mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m)))
              = tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
                  (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a
                    ((chartRing F).mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m)))
                  (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a
                    ((chartRing F).mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m))) :=
                Quot.sound (.pure_add_right a _ _)
            _ = tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M
                  (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.smul (t.c0.val m) a) (basisW F m))
                  (tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.smul (t.c1.val m) a) (basisWV F m)) := by
                have hL : tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.smul (t.c0.val m) a) (basisW F m) =
                    tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a
                      ((chartRing F).mul ((piFlatRingHom F).toFun (t.c0.val m)) (basisW F m)) :=
                  Quot.sound (.pure_smul (t.c0.val m) a (basisW F m))
                have hR : tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M (M.smul (t.c1.val m) a) (basisWV F m) =
                    tPure (poly2Ring F) (chartRing F) (piFlatRingHom F) M a
                      ((chartRing F).mul ((piFlatRingHom F).toFun (t.c1.val m)) (basisWV F m)) :=
                  Quot.sound (.pure_smul (t.c1.val m) a (basisWV F m))
                rw [hL, hR]
  | add x y ihx ihy =>
    obtain ⟨Nx, hNx⟩ := ihx
    obtain ⟨Ny, hNy⟩ := ihy
    refine ⟨Nx + Ny, fun N' hN' => ?_⟩
    let qx : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M := Quot.mk _ x
    let qy : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M := Quot.mk _ y
    change reconstruct F M N' (tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M qx qy) = tAdd (poly2Ring F) (chartRing F) (piFlatRingHom F) M qx qy
    rw [reconstruct_add, hNx N' (by omega), hNy N' (by omega)]
  | neg x ihx =>
    obtain ⟨Nx, hNx⟩ := ihx
    refine ⟨Nx, fun N' hN' => ?_⟩
    let qx : TensorProd (poly2Ring F) (chartRing F) (piFlatRingHom F) M := Quot.mk _ x
    change reconstruct F M N' (tNeg (poly2Ring F) (chartRing F) (piFlatRingHom F) M qx) = tNeg (poly2Ring F) (chartRing F) (piFlatRingHom F) M qx
    rw [reconstruct_neg, hNx N' hN']

private theorem part5_piFlat {K : Type} (F : BaseField K) :
    IsFlatRingHom (poly2Ring F) (chartRing F) (piFlatRingHom F) := by
  intro M₁ M₂ f hfinj ω₁ ω₂ hEq
  have hcoord : ∀ m isV, coordMap F M₁ m isV ω₁ = coordMap F M₁ m isV ω₂ := by
    intro m isV
    apply hfinj
    rw [← coordMap_natural F f m isV ω₁, ← coordMap_natural F f m isV ω₂, hEq]
  obtain ⟨N₁, hN₁⟩ := reconstruct_exists F M₁ ω₁
  obtain ⟨N₂, hN₂⟩ := reconstruct_exists F M₁ ω₂
  have hrec : reconstruct F M₁ (N₁ + N₂) ω₁ = reconstruct F M₁ (N₁ + N₂) ω₂ := by
    unfold reconstruct
    congr 1; funext m
    rw [hcoord m false, hcoord m true]
  rw [← hN₁ (N₁ + N₂) (by omega), ← hN₂ (N₁ + N₂) (by omega), hrec]

/-! ### Part 6: Non-flatness of `π̄` on the affine chart `K[x, y] → A_E[x, u]` -/

private def regModule {R : Type} (cR : CommRing R) : RModule cR where
  carrier := R
  zero := cR.zero
  add := cR.add
  neg := cR.neg
  smul := cR.mul
  add_assoc := cR.add_assoc
  add_comm := cR.add_comm
  zero_add := cR.zero_add
  add_left_neg := cR.add_left_neg
  smul_add := cR.left_distrib
  add_smul r s a := cr_right_distrib cR r s a
  mul_smul := cR.mul_assoc
  one_smul := cR.one_mul

private theorem poly2_mul_00 {K : Type} (F : BaseField K) (p q : Poly2 F) :
    (((poly2Ring F).mul p q).val 0).val 0 = F.mul ((p.val 0).val 0) ((q.val 0).val 0) := by
  show F.add F.zero (F.add F.zero (F.mul ((p.val 0).val 0) ((q.val 0).val 0))) = _
  rw [F.zero_add, F.zero_add]

private theorem poly2_mul_10 {K : Type} (F : BaseField K) (p q : Poly2 F) :
    (((poly2Ring F).mul p q).val 1).val 0 =
    F.add (F.mul ((p.val 0).val 0) ((q.val 1).val 0)) (F.mul ((p.val 1).val 0) ((q.val 0).val 0)) := by
  show F.add (F.add F.zero (F.add F.zero (F.mul ((p.val 0).val 0) ((q.val 1).val 0))))
             (F.add F.zero (F.mul ((p.val 1).val 0) ((q.val 0).val 0))) = _
  rw [F.zero_add, F.zero_add, F.zero_add]

private def maxIdeal {K : Type} (F : BaseField K) : RModule (poly2Ring F) where
  carrier := { f : Poly2 F // (f.val 0).val 0 = F.zero }
  zero := ⟨(poly2Ring F).zero, rfl⟩
  add a b := ⟨(poly2Ring F).add a.val b.val, by
    show F.add ((a.val.val 0).val 0) ((b.val.val 0).val 0) = F.zero
    rw [a.property, b.property, F.zero_add]⟩
  neg a := ⟨(poly2Ring F).neg a.val, by
    show F.neg ((a.val.val 0).val 0) = F.zero
    rw [a.property, f_neg_zero]⟩
  smul r a := ⟨(poly2Ring F).mul r a.val, by
    rw [poly2_mul_00, a.property, f_mul_zero]⟩
  add_assoc a b c := Subtype.ext ((poly2Ring F).add_assoc a.val b.val c.val)
  add_comm a b := Subtype.ext ((poly2Ring F).add_comm a.val b.val)
  zero_add a := Subtype.ext ((poly2Ring F).zero_add a.val)
  add_left_neg a := Subtype.ext ((poly2Ring F).add_left_neg a.val)
  smul_add r a b := Subtype.ext ((poly2Ring F).left_distrib r a.val b.val)
  add_smul r s a := Subtype.ext (cr_right_distrib (poly2Ring F) r s a.val)
  mul_smul r s a := Subtype.ext ((poly2Ring F).mul_assoc r s a.val)
  one_smul a := Subtype.ext ((poly2Ring F).one_mul a.val)

private def maxIdealIncl {K : Type} (F : BaseField K) :
    RLinearMap (maxIdeal F) (regModule (poly2Ring F)) where
  toFun a := a.val
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def betaExpr {K : Type} (F : BaseField K) :
    TensorExpr (maxIdeal F).carrier (ChartRing F) → K
  | .zero => F.zero
  | .pure a t => F.mul ((a.val.val 1).val 0) (((t.c0.val 0).val 0).val 0)
  | .add x y => F.add (betaExpr F x) (betaExpr F y)
  | .neg x => F.neg (betaExpr F x)

private theorem betaExpr_rel {K : Type} (F : BaseField K)
    {e₁ e₂ : TensorExpr (maxIdeal F).carrier (ChartRing F)}
    (h : TensorRel (poly2Ring F) (chartRing F) (piNonFlatRingHom F) (maxIdeal F) e₁ e₂) :
    betaExpr F e₁ = betaExpr F e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => simp only [betaExpr, ih1, ih2]
  | neg_congr _ ih => simp only [betaExpr, ih]
  | add_assoc _ _ _ => exact F.add_assoc _ _ _
  | add_comm _ _ => exact F.add_comm _ _
  | zero_add _ => exact F.zero_add _
  | add_left_neg _ => exact F.add_left_neg _
  | pure_add_left a₁ a₂ t =>
    show F.mul (F.add ((a₁.val.val 1).val 0) ((a₂.val.val 1).val 0)) (((t.c0.val 0).val 0).val 0) = _
    exact f_right_distrib F _ _ _
  | pure_add_right a t₁ t₂ =>
    show F.mul ((a.val.val 1).val 0) (F.add (((t₁.c0.val 0).val 0).val 0) (((t₂.c0.val 0).val 0).val 0)) = _
    exact F.left_distrib _ _ _
  | pure_smul r a t =>
    show F.mul ((((poly2Ring F).mul r a.val).val 1).val 0) (((t.c0.val 0).val 0).val 0) =
         F.mul ((a.val.val 1).val 0) (((((chartRing F).mul ((piNonFlatRingHom F).toFun r) t).c0.val 0).val 0).val 0)
    rw [poly2_mul_10, a.property, f_mul_zero, f_add_zero]
    have hphi : ((((chartRing F).mul ((piNonFlatRingHom F).toFun r) t).c0.val 0).val 0).val 0 =
        F.mul ((r.val 0).val 0) (((t.c0.val 0).val 0).val 0) := by
      have hc0 := piFlat_mul_c0 F ((blowUpRingHom F).toFun r) t 0
      show ((((chartRing F).mul ((piFlatRingHom F).toFun ((blowUpRingHom F).toFun r)) t).c0.val 0).val 0).val 0 = _
      rw [hc0, poly2_mul_00]
      rfl
    rw [hphi, ← F.mul_assoc, F.mul_comm ((a.val.val 1).val 0) ((r.val 0).val 0), F.mul_assoc]

private def betaMap {K : Type} (F : BaseField K) :
    TensorProd (poly2Ring F) (chartRing F) (piNonFlatRingHom F) (maxIdeal F) → K :=
  Quot.lift (betaExpr F) (fun _ _ h => betaExpr_rel F h)

private def xPoly1 {K : Type} (F : BaseField K) : Poly1 F :=
  ⟨fun i => if i = 1 then F.one else F.zero, 2, fun i hi => by
    have : i ≠ 1 := by omega
    simp [this]; rfl⟩

private def xPoly2 {K : Type} (F : BaseField K) : Poly2 F :=
  ⟨fun j => if j = 0 then xPoly1 F else (poly1Ring F).zero, 1, fun j hj => by
    have : j ≠ 0 := by omega
    simp [this]⟩

private def yPoly2 {K : Type} (F : BaseField K) : Poly2 F :=
  ⟨fun j => if j = 1 then (poly1Ring F).one else (poly1Ring F).zero, 2, fun j hj => by
    have : j ≠ 1 := by omega
    simp [this]⟩

private theorem blowUp_xPoly2 {K : Type} (F : BaseField K) :
    (blowUpRingHom F).toFun (xPoly2 F) = xPoly2 F := by
  apply Subtype.ext; funext j; apply Subtype.ext; funext i
  cases j with
  | zero =>
    show (if 0 ≤ i then (xPoly1 F).val (i - 0) else F.zero) = (xPoly1 F).val i
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  | succ j =>
    show (if j + 1 ≤ i then F.zero else F.zero) = F.zero
    split <;> rfl

private theorem blowUp_yPoly2 {K : Type} (F : BaseField K) :
    (blowUpRingHom F).toFun (yPoly2 F) = (poly2Ring F).mul (xPoly2 F) (yPoly2 F) := by
  apply Subtype.ext; funext j; apply Subtype.ext; funext i
  cases j with
  | zero =>
    show (if 0 ≤ i then F.zero else F.zero) =
         (rSum (poly1Ring F) 1 (fun k => (poly1Ring F).mul ((xPoly2 F).val k) ((yPoly2 F).val (0 - k)))).val i
    simp only [Nat.zero_le, ↓reduceIte, rSum, Nat.sub_zero, (poly1Ring F).zero_add]
    show F.zero = ((poly1Ring F).mul (xPoly1 F) (poly1Ring F).zero).val i
    rw [cr_mul_zero (poly1Ring F)]; rfl
  | succ j =>
    cases j with
    | zero =>
      show (if 1 ≤ i then ((poly1Ring F).one).val (i - 1) else F.zero) =
           (rSum (poly1Ring F) 2 (fun k => (poly1Ring F).mul ((xPoly2 F).val k) ((yPoly2 F).val (1 - k)))).val i
      have hr : rSum (poly1Ring F) 2 (fun k => (poly1Ring F).mul ((xPoly2 F).val k) ((yPoly2 F).val (1 - k))) = xPoly1 F := by
        simp only [rSum, (poly1Ring F).zero_add]
        show (poly1Ring F).add ((poly1Ring F).mul (xPoly1 F) (poly1Ring F).one)
                               ((poly1Ring F).mul (poly1Ring F).zero (poly1Ring F).zero) = xPoly1 F
        rw [cr_mul_one, cr_zero_mul, cr_add_zero]
      rw [hr]
      show (if 1 ≤ i then (if i - 1 = 0 then F.one else F.zero) else F.zero) =
           (if i = 1 then F.one else F.zero)
      by_cases hi : i = 1
      · subst hi; simp
      · rw [if_neg hi]
        by_cases h1 : 1 ≤ i
        · have hne : i - 1 ≠ 0 := by omega
          rw [if_pos h1, if_neg hne]
        · rw [if_neg h1]
    | succ j =>
      show (if j + 2 ≤ i then F.zero else F.zero) =
           (rSum (poly1Ring F) (j + 3) (fun k => (poly1Ring F).mul ((xPoly2 F).val k) ((yPoly2 F).val (j + 2 - k)))).val i
      have hL : (if j + 2 ≤ i then F.zero else F.zero) = F.zero := by split <;> rfl
      rw [hL]
      have hR : rSum (poly1Ring F) (j + 3) (fun k => (poly1Ring F).mul ((xPoly2 F).val k) ((yPoly2 F).val (j + 2 - k))) =
          (poly1Ring F).zero := by
        rw [cr_sum_congr (poly1Ring F) (j + 3) (g₂ := fun _ => (poly1Ring F).zero), cr_sum_zero]
        intro k _
        cases k with
        | zero =>
          have hne : j + 2 - 0 ≠ 1 := by omega
          show (poly1Ring F).mul (xPoly1 F) (if j + 2 - 0 = 1 then (poly1Ring F).one else (poly1Ring F).zero) = _
          rw [if_neg hne, cr_mul_zero]
        | succ k =>
          show (poly1Ring F).mul (poly1Ring F).zero _ = _
          exact cr_zero_mul (poly1Ring F) _
      rw [hR]; rfl

private theorem part6_piNonFlat {K : Type} (F : BaseField K) :
    ¬ IsFlatRingHom (poly2Ring F) (chartRing F) (piNonFlatRingHom F) := by
  intro hflat
  let B := poly2Ring F
  let T := chartRing F
  let φ := piNonFlatRingHom F
  let xI : (maxIdeal F).carrier := ⟨xPoly2 F, rfl⟩
  let yI : (maxIdeal F).carrier := ⟨yPoly2 F, rfl⟩
  let uT : ChartRing F := (piFlatRingHom F).toFun (yPoly2 F)
  let ω₁ : TensorProd B T φ (maxIdeal F) := tPure B T φ (maxIdeal F) xI uT
  let ω₂ : TensorProd B T φ (maxIdeal F) := tPure B T φ (maxIdeal F) yI T.one
  have hinj : ∀ a b : (maxIdeal F).carrier, (maxIdealIncl F).toFun a = (maxIdealIncl F).toFun b → a = b :=
    fun _ _ h => Subtype.ext h
  have hmap : tensorMap B T φ (maxIdealIncl F) ω₁ = tensorMap B T φ (maxIdealIncl F) ω₂ := by
    let Mreg := regModule B
    have hsmul1 : tPure B T φ Mreg (B.mul (xPoly2 F) B.one) uT =
        tPure B T φ Mreg B.one (T.mul (φ.toFun (xPoly2 F)) uT) :=
      Quot.sound (TensorRel.pure_smul (cR := B) (cS := T) (φ := φ) (M := Mreg) (xPoly2 F) B.one uT)
    have hsmul2 : tPure B T φ Mreg (B.mul (yPoly2 F) B.one) T.one =
        tPure B T φ Mreg B.one (T.mul (φ.toFun (yPoly2 F)) T.one) :=
      Quot.sound (TensorRel.pure_smul (cR := B) (cS := T) (φ := φ) (M := Mreg) (yPoly2 F) B.one T.one)
    have hmid : T.mul (φ.toFun (xPoly2 F)) uT = T.mul (φ.toFun (yPoly2 F)) T.one := by
      show T.mul ((piFlatRingHom F).toFun ((blowUpRingHom F).toFun (xPoly2 F))) ((piFlatRingHom F).toFun (yPoly2 F)) =
           T.mul ((piFlatRingHom F).toFun ((blowUpRingHom F).toFun (yPoly2 F))) T.one
      rw [blowUp_xPoly2, blowUp_yPoly2, (piFlatRingHom F).map_mul, cr_mul_one]
    have hx1 : B.mul (xPoly2 F) B.one = xPoly2 F := cr_mul_one B (xPoly2 F)
    have hy1 : B.mul (yPoly2 F) B.one = yPoly2 F := cr_mul_one B (yPoly2 F)
    show tPure B T φ Mreg (xPoly2 F) uT = tPure B T φ Mreg (yPoly2 F) T.one
    rw [← hx1, hsmul1, hmid, ← hsmul2, hy1]
  have hω : ω₁ = ω₂ := hflat (maxIdeal F) (regModule B) (maxIdealIncl F) hinj ω₁ ω₂ hmap
  have hβ := congrArg (betaMap F) hω
  have h1 : betaMap F ω₁ = F.zero := by
    change F.mul (((xPoly2 F).val 1).val 0) (((uT.c0.val 0).val 0).val 0) = F.zero
    have hx10 : ((xPoly2 F).val 1).val 0 = F.zero := rfl
    rw [hx10, f_zero_mul]
  have h2 : betaMap F ω₂ = F.one := by
    change F.mul (((yPoly2 F).val 1).val 0) (((T.one.c0.val 0).val 0).val 0) = F.one
    have hy10 : ((yPoly2 F).val 1).val 0 = F.one := rfl
    have ht00 : (((T.one.c0.val 0).val 0).val 0) = F.one := rfl
    rw [hy10, ht00, F.one_mul]
  rw [h1, h2] at hβ
  exact F.zero_ne_one hβ

end OMA.P_mo_322007

theorem OMA.solution : type_of% @OMA.S_mo_322007.main := by
  refine ⟨⟨Fin 5, ⟨OMA.P_mo_322007.fin5BaseField⟩⟩, fun F => ?_⟩
  have h2 := OMA.P_mo_322007.part2_birational F
  exact ⟨OMA.P_mo_322007.part1_elliptic F,
         h2,
         OMA.P_mo_322007.part3_fibers F h2.1,
         OMA.P_mo_322007.part4_derived_equiv F,
         OMA.P_mo_322007.part5_piFlat F,
         OMA.P_mo_322007.part6_piNonFlat F⟩
