import OMAStatements.S_mo_324983
import Mathlib.Init

/-!
# Proof of MathOverflow 324983: Milnor's Conjecture & Forgetful Functor of Extensions

Complete first-principles proof (sole import `Mathlib.Init`, zero `Classical.choice`).
All helper lemmas are `private` and reachable from `OMA.solution`.
-/

namespace OMA.P_mo_324983

open OMA.S_mo_324983

/-! ### 1. Basic Abelian Group & Group Helpers -/

private theorem ab_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_cancel_left (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  calc
    b = A.add A.zero b := (A.zero_add b).symm
    _ = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
    _ = A.add (A.neg a) (A.add a c) := by rw [h]
    _ = A.add (A.add (A.neg a) a) c := (A.add_assoc _ _ _).symm
    _ = A.add A.zero c := by rw [A.add_left_neg]
    _ = c := A.zero_add c

private theorem ab_add_four (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  calc
    A.add (A.add a b) (A.add c d)
        = A.add a (A.add b (A.add c d)) := A.add_assoc _ _ _
    _ = A.add a (A.add (A.add b c) d) := by rw [A.add_assoc]
    _ = A.add a (A.add (A.add c b) d) := by rw [A.add_comm b c]
    _ = A.add a (A.add c (A.add b d)) := by rw [A.add_assoc]
    _ = A.add (A.add a c) (A.add b d) := (A.add_assoc _ _ _).symm

private theorem ab_eq_of_add_neg_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc
    a = A.add a A.zero := (ab_add_zero A a).symm
    _ = A.add a (A.add (A.neg b) b) := by rw [A.add_left_neg]
    _ = A.add (A.add a (A.neg b)) b := (A.add_assoc _ _ _).symm
    _ = A.add A.zero b := by rw [h]
    _ = b := A.zero_add b

private theorem ab_add_neg_cancel_right (A : AbGrp) (a b : A.Carrier) :
    A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero]

private theorem ab_add_neg_cancel_left (A : AbGrp) (a b : A.Carrier) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_left_neg, ab_add_zero]

private theorem ab_sub_eq_iff (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a (A.neg b)) c = d ↔ A.add a c = A.add b d := by
  constructor
  · intro h
    calc
      A.add a c = A.add b (A.add (A.add a (A.neg b)) c) := by
            rw [← A.add_assoc, A.add_comm b (A.add a (A.neg b)), ab_add_neg_cancel_left]
      _ = A.add b d := by rw [h]
  · intro h
    calc
      A.add (A.add a (A.neg b)) c
          = A.add (A.add a c) (A.neg b) := by
              rw [A.add_assoc, A.add_comm (A.neg b) c, ← A.add_assoc]
      _ = A.add (A.add b d) (A.neg b) := by rw [h]
      _ = A.add (A.add d b) (A.neg b) := by rw [A.add_comm b d]
      _ = d := ab_add_neg_cancel_right A d b

/-! ### 2. Part 1: Schreier–Eilenberg–MacLane Classification of Central Extensions -/

private theorem extIso_iff_cohomologous (H : Grp) (A : AbGrp) (c₁ c₂ : NormCocycle2 H A) :
    ExtIso H A c₁ c₂ ↔ Cohomologous H A c₁ c₂ := by
  constructor
  · rintro ⟨Φ, _, _, _, hmul, hker, hproj⟩
    let f : H.Carrier → A.Carrier := fun h => (Φ (A.zero, h)).1
    have hf1 : f H.one = A.zero := by
      dsimp only [f]
      rw [hker A.zero]
    have hΦ_form : ∀ (a : A.Carrier) (h : H.Carrier), Φ (a, h) = (A.add a (f h), h) := by
      intro a h
      have hdecomp : (a, h) = extMul c₁ (a, H.one) (A.zero, h) := by
        dsimp only [extMul]
        rw [ab_add_zero, c₁.one_left h, ab_add_zero, H.one_mul]
      rw [hdecomp, hmul, hker a]
      have hpair : Φ (A.zero, h) = (f h, h) :=
        Prod.ext rfl (hproj (A.zero, h))
      rw [hpair]
      dsimp only [extMul]
      rw [c₂.one_left h, ab_add_zero, H.one_mul]
    refine ⟨f, hf1, fun x y => ?_⟩
    have hm := congrArg Prod.fst (hmul (A.zero, x) (A.zero, y))
    dsimp only [extMul] at hm
    rw [A.zero_add, A.zero_add, hΦ_form (c₁.val x y) (H.mul x y),
        hΦ_form A.zero x, hΦ_form A.zero y, A.zero_add, A.zero_add] at hm
    dsimp only at hm
    rw [hm, A.add_comm (A.add (f x) (f y)) (c₂.val x y)]
  · rintro ⟨f, hf1, hcoh⟩
    let Φ : A.Carrier × H.Carrier → A.Carrier × H.Carrier := fun p => (A.add p.1 (f p.2), p.2)
    let Ψ : A.Carrier × H.Carrier → A.Carrier × H.Carrier :=
      fun q => (A.add q.1 (A.neg (f q.2)), q.2)
    refine ⟨Φ, Ψ, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      rcases p with ⟨a, h⟩
      dsimp only [Φ, Ψ]
      rw [ab_add_neg_cancel_right]
    · intro q
      rcases q with ⟨a, h⟩
      dsimp only [Φ, Ψ]
      rw [ab_add_neg_cancel_left]
    · intro p q
      rcases p with ⟨a₁, x⟩
      rcases q with ⟨a₂, y⟩
      dsimp only [Φ, extMul]
      refine Prod.ext ?_ rfl
      calc
        A.add (A.add (A.add a₁ a₂) (c₁.val x y)) (f (H.mul x y))
            = A.add (A.add a₁ a₂) (A.add (c₁.val x y) (f (H.mul x y))) := A.add_assoc _ _ _
        _ = A.add (A.add a₁ a₂) (A.add (c₂.val x y) (A.add (f x) (f y))) := by rw [hcoh x y]
        _ = A.add (A.add a₁ a₂) (A.add (A.add (f x) (f y)) (c₂.val x y)) := by
              rw [A.add_comm (c₂.val x y)]
        _ = A.add (A.add (A.add a₁ a₂) (A.add (f x) (f y))) (c₂.val x y) := (A.add_assoc _ _ _).symm
        _ = A.add (A.add (A.add a₁ (f x)) (A.add a₂ (f y))) (c₂.val x y) := by
              rw [ab_add_four A a₁ a₂ (f x) (f y)]
    · intro a
      dsimp only [Φ]
      rw [hf1, ab_add_zero]
    · intro p
      rfl

/-! ### 3. Part 2: Exact Kernel Criterion for the Forgetful Functor `g` -/

private theorem forgetfulInjective_iff_kernel_trivial (H : Grp) (A : AbGrp)
    (T : AdmissibleClass H A) :
    ForgetfulInjective T ↔
      ∀ c : NormCocycle2 H A, T.adm2 c → IsCoboundary2 H A c →
        AdmCohomologous T c (zeroCocycle H A) := by
  constructor
  · intro hInj c hc hcb
    apply hInj c (zeroCocycle H A) hc T.adm2_zero
    rcases hcb with ⟨f, hf1, hfeq⟩
    refine ⟨f, hf1, fun x y => ?_⟩
    dsimp only [zeroCocycle]
    rw [A.zero_add]
    exact hfeq x y
  · intro hKer c₁ c₂ hc₁ hc₂ hcoh
    have hd_adm : T.adm2 (subCocycle H A c₁ c₂) := T.adm2_sub c₁ c₂ hc₁ hc₂
    have hd_cb : IsCoboundary2 H A (subCocycle H A c₁ c₂) := by
      rcases hcoh with ⟨f, hf1, hfeq⟩
      refine ⟨f, hf1, fun x y => ?_⟩
      dsimp only [subCocycle]
      exact (ab_sub_eq_iff A (c₁.val x y) (c₂.val x y) (f (H.mul x y)) (A.add (f x) (f y))).mpr
        (hfeq x y)
    rcases hKer (subCocycle H A c₁ c₂) hd_adm hd_cb with ⟨g, hgT, hg1, hgeq⟩
    refine ⟨g, hgT, hg1, fun x y => ?_⟩
    have hxy := hgeq x y
    dsimp only [subCocycle, zeroCocycle] at hxy
    rw [A.zero_add] at hxy
    exact (ab_sub_eq_iff A (c₁.val x y) (c₂.val x y) (g (H.mul x y)) (A.add (g x) (g y))).mp hxy

/-! ### 4. Part 3: Milnor Degree-1 Rigidity & Splitting Uniqueness -/

private theorem grpHom_one {H : Grp} {A : AbGrp} (φ : GrpHom H A) :
    φ.map H.one = A.zero := by
  have h1 : A.add (φ.map H.one) (φ.map H.one) = A.add (φ.map H.one) A.zero := by
    calc
      A.add (φ.map H.one) (φ.map H.one)
          = φ.map (H.mul H.one H.one) := (φ.map_mul H.one H.one).symm
      _ = φ.map H.one := by rw [H.one_mul]
      _ = A.add (φ.map H.one) A.zero := (ab_add_zero A _).symm
  exact ab_cancel_left A h1

private theorem grpHom_pow {H : Grp} {A : AbGrp} (φ : GrpHom H A) (x : H.Carrier) :
    ∀ n : Nat, φ.map (grpPow H x n) = abNsmul A n (φ.map x)
  | 0 => grpHom_one φ
  | n + 1 => by
      dsimp only [grpPow, abNsmul]
      rw [φ.map_mul, grpHom_pow φ x n]

private theorem divisible_torsion_hom_zero (H : Grp) (A : AbGrp) (n : Nat)
    (hdiv : IsDivisible H n) (htor : IsTorsion A n) (φ : GrpHom H A) (h : H.Carrier) :
    φ.map h = A.zero := by
  rcases hdiv h with ⟨x, hx⟩
  rw [← hx, grpHom_pow φ x n, htor (φ.map x)]

private theorem divisible_torsion_splitting_unique (H : Grp) (A : AbGrp) (n : Nat)
    (hdiv : IsDivisible H n) (htor : IsTorsion A n)
    (f₁ f₂ : H.Carrier → A.Carrier)
    (_hf1 : f₁ H.one = A.zero) (_hf2 : f₂ H.one = A.zero)
    (hcb : ∀ x y,
      A.add (f₁ x) (A.add (f₁ y) (A.neg (f₁ (H.mul x y)))) =
      A.add (f₂ x) (A.add (f₂ y) (A.neg (f₂ (H.mul x y)))))
    (x : H.Carrier) : f₁ x = f₂ x := by
  let φ : GrpHom H A := {
    map := fun h => A.add (f₁ h) (A.neg (f₂ h))
    map_mul := fun a b => by
      have hab := hcb a b
      have h1 : A.add (A.add (f₁ a) (f₁ b)) (f₂ (H.mul a b)) =
          A.add (A.add (f₂ a) (f₂ b)) (f₁ (H.mul a b)) := by
        have hstep1 : A.add (A.add (f₁ a) (f₁ b)) (A.neg (f₁ (H.mul a b))) =
            A.add (A.add (f₂ a) (f₂ b)) (A.neg (f₂ (H.mul a b))) := by
          rw [A.add_assoc, A.add_assoc]
          exact hab
        have hstep2 : A.add (A.add (A.add (f₁ a) (f₁ b)) (A.neg (f₁ (H.mul a b))))
              (A.add (f₁ (H.mul a b)) (f₂ (H.mul a b))) =
            A.add (A.add (A.add (f₂ a) (f₂ b)) (A.neg (f₂ (H.mul a b))))
              (A.add (f₁ (H.mul a b)) (f₂ (H.mul a b))) := by
          rw [hstep1]
        have hlhs : A.add (A.add (A.add (f₁ a) (f₁ b)) (A.neg (f₁ (H.mul a b))))
              (A.add (f₁ (H.mul a b)) (f₂ (H.mul a b))) =
            A.add (A.add (f₁ a) (f₁ b)) (f₂ (H.mul a b)) := by
          rw [← A.add_assoc, ab_add_neg_cancel_left]
        have hrhs : A.add (A.add (A.add (f₂ a) (f₂ b)) (A.neg (f₂ (H.mul a b))))
              (A.add (f₁ (H.mul a b)) (f₂ (H.mul a b))) =
            A.add (A.add (f₂ a) (f₂ b)) (f₁ (H.mul a b)) := by
          rw [A.add_comm (f₁ (H.mul a b)) (f₂ (H.mul a b)), ← A.add_assoc, ab_add_neg_cancel_left]
        rw [hlhs, hrhs] at hstep2
        exact hstep2
      have h2 : A.add (A.add (f₁ a) (f₁ b)) (A.add (A.neg (f₂ a)) (A.neg (f₂ b))) =
          A.add (f₁ (H.mul a b)) (A.neg (f₂ (H.mul a b))) := by
        apply ab_cancel_left A (a := A.add (f₂ a) (f₂ b))
        have hcancel : A.add (A.add (f₂ a) (f₂ b)) (A.add (A.neg (f₂ a)) (A.neg (f₂ b))) = A.zero := by
          rw [ab_add_four, ab_add_right_neg, ab_add_right_neg, A.zero_add]
        have hleft : A.add (A.add (f₂ a) (f₂ b))
              (A.add (A.add (f₁ a) (f₁ b)) (A.add (A.neg (f₂ a)) (A.neg (f₂ b)))) =
            A.add (f₁ a) (f₁ b) := by
          rw [← A.add_assoc, A.add_comm (A.add (f₂ a) (f₂ b)) (A.add (f₁ a) (f₁ b)),
              A.add_assoc, hcancel, ab_add_zero]
        rw [hleft]
        apply ab_cancel_left A (a := f₂ (H.mul a b))
        calc
          A.add (f₂ (H.mul a b)) (A.add (f₁ a) (f₁ b))
              = A.add (A.add (f₁ a) (f₁ b)) (f₂ (H.mul a b)) := A.add_comm _ _
          _ = A.add (A.add (f₂ a) (f₂ b)) (f₁ (H.mul a b)) := h1
          _ = A.add (f₂ (H.mul a b))
                (A.add (A.add (f₂ a) (f₂ b)) (A.add (f₁ (H.mul a b)) (A.neg (f₂ (H.mul a b))))) := by
                rw [A.add_comm (f₂ (H.mul a b)), A.add_assoc (A.add (f₂ a) (f₂ b)),
                    ab_add_neg_cancel_left]
      rw [← h2, ab_add_four A (f₁ a) (f₁ b) (A.neg (f₂ a)) (A.neg (f₂ b))]
  }
  exact ab_eq_of_add_neg_zero A (divisible_torsion_hom_zero H A n hdiv htor φ x)

private theorem z3_z2_witness :
    IsDivisible z3Grp 2 ∧ IsTorsion z2AbGrp 2 ∧
    (⟨1, by omega⟩ : z3Grp.Carrier) ≠ z3Grp.one ∧ (true : z2AbGrp.Carrier) ≠ z2AbGrp.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rcases h with ⟨k, hk⟩
    refine ⟨⟨(2 * k) % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    dsimp only [grpPow, z3Grp]
    omega
  · intro a
    cases a <;> rfl
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [z3Grp] at hv
    omega
  · intro h
    cases h

/-! ### 5. Part 4: Non-Split Central Extension Witness in `H²(ℤ/2ℤ, ℤ/2ℤ)` -/

private theorem carryCocycle_not_coboundary :
    ¬ IsCoboundary2 z2Grp z2AbGrp carryCocycle := by
  rintro ⟨f, hf0, hfeq⟩
  let g : Bool → Bool := f
  have h11 : xor true (g false) = xor (g true) (g true) := hfeq true true
  have hg0 : g false = false := hf0
  rw [hg0] at h11
  cases hg1 : g true <;> rw [hg1] at h11 <;> cases h11

private theorem carryCocycle_not_extIso :
    ¬ ExtIso z2Grp z2AbGrp carryCocycle (zeroCocycle z2Grp z2AbGrp) := by
  intro hiso
  rcases (extIso_iff_cohomologous z2Grp z2AbGrp carryCocycle (zeroCocycle z2Grp z2AbGrp)).mp hiso with
    ⟨f, hf0, hfeq⟩
  apply carryCocycle_not_coboundary
  refine ⟨f, hf0, fun x y => ?_⟩
  have hxy := hfeq x y
  dsimp only [zeroCocycle, z2AbGrp] at hxy
  rw [Bool.false_xor] at hxy
  exact hxy

/-! ### 6. Part 5: Explicit Failure of Forgetful Injectivity over `ℤ` -/

private theorem doubleCarry_adm : evenClass.adm2 doubleCarryCocycle := by
  intro x y
  cases x <;> cases y
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private theorem doubleCarry_coboundary :
    IsCoboundary2 z2Grp intAbGrp doubleCarryCocycle := by
  refine ⟨fun (b : Bool) => if b then (1 : Int) else (0 : Int), rfl, fun x y => ?_⟩
  cases x <;> cases y <;> rfl

private theorem doubleCarry_not_admCohomologous :
    ¬ AdmCohomologous evenClass doubleCarryCocycle (zeroCocycle z2Grp intAbGrp) := by
  rintro ⟨f, hfEven, hf0, hfeq⟩
  let g : Bool → Int := f
  have h11 : (2 : Int) + g false = (0 : Int) + (g true + g true) := hfeq true true
  have hg0 : g false = 0 := hf0
  rcases hfEven true with ⟨k, hk⟩
  have hg1 : g true = 2 * k := hk
  omega

private theorem evenClass_not_forgetfulInjective : ¬ ForgetfulInjective evenClass := by
  intro hInj
  exact doubleCarry_not_admCohomologous
    ((forgetfulInjective_iff_kernel_trivial z2Grp intAbGrp evenClass).mp hInj
      doubleCarryCocycle doubleCarry_adm doubleCarry_coboundary)

end OMA.P_mo_324983

theorem OMA.solution : type_of% @OMA.S_mo_324983.main :=
  ⟨OMA.P_mo_324983.extIso_iff_cohomologous,
   OMA.P_mo_324983.forgetfulInjective_iff_kernel_trivial,
   ⟨OMA.P_mo_324983.divisible_torsion_hom_zero,
    OMA.P_mo_324983.divisible_torsion_splitting_unique,
    OMA.P_mo_324983.z3_z2_witness⟩,
   ⟨OMA.P_mo_324983.carryCocycle_not_coboundary,
    OMA.P_mo_324983.carryCocycle_not_extIso⟩,
   ⟨OMA.P_mo_324983.doubleCarry_adm,
    OMA.P_mo_324983.doubleCarry_coboundary,
    OMA.P_mo_324983.doubleCarry_not_admCohomologous,
    OMA.P_mo_324983.evenClass_not_forgetfulInjective⟩⟩
