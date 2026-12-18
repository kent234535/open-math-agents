import OMAStatements.S_mo_115874

/-!
# Proof of mo-115874: Hilbert vs. Narrow Hilbert Class Field for Function Fields

Proves `OMA.S_mo_115874.main` completely from first principles with zero `sorry`
and zero `Classical.choice`.
-/

namespace OMA.S_mo_115874

/-! ### Section 1: Basic Field, Power, Frobenius, and Automorphism Lemmas -/

private theorem mul_one (F : FieldObj) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem inv_mul_cancel (F : FieldObj) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]
  exact F.mul_inv_cancel a ha

private theorem mul_ne_zero (F : FieldObj) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero := congrArg (F.mul (F.inv a)) hab
  rw [← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, F.mul_zero] at h1
  exact hb h1

private theorem inv_ne_zero (F : FieldObj) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro hinv
  have h := F.mul_inv_cancel a ha
  rw [hinv, F.mul_zero] at h
  exact F.zero_ne_one h

private theorem inv_one (F : FieldObj) : F.inv F.one = F.one := by
  have h := F.mul_inv_cancel F.one (fun h => F.zero_ne_one h.symm)
  rw [F.one_mul] at h
  exact h

private theorem inv_mul (F : FieldObj) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab : F.mul a b ≠ F.zero := mul_ne_zero F ha hb
  have h1 : F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) = F.one := by
    rw [F.mul_assoc, ← F.mul_assoc b (F.inv a) (F.inv b), F.mul_comm b (F.inv a),
        F.mul_assoc (F.inv a) b (F.inv b), F.mul_inv_cancel b hb, mul_one F,
        F.mul_inv_cancel a ha]
  have h2 := congrArg (F.mul (F.inv (F.mul a b))) h1
  rw [← F.mul_assoc, inv_mul_cancel F hab, F.one_mul, mul_one F] at h2
  exact h2.symm

private theorem mul_left_cancel (F : FieldObj) {a b c : F.Carrier}
    (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, F.one_mul] at h1
  exact h1

private theorem fpow_one (F : FieldObj) (n : Nat) : fpow F F.one n = F.one := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [fpow]
    rw [ih, F.one_mul]

private theorem fpow_mul (F : FieldObj) (a b : F.Carrier) (n : Nat) :
    fpow F (F.mul a b) n = F.mul (fpow F a n) (fpow F b n) := by
  induction n with
  | zero => exact (F.one_mul F.one).symm
  | succ m ih =>
    dsimp [fpow]
    rw [ih, F.mul_assoc, F.mul_assoc, ← F.mul_assoc (fpow F b m) a b,
        F.mul_comm (fpow F b m) a, F.mul_assoc a (fpow F b m) b]

private theorem fpow_ne_zero (F : FieldObj) {a : F.Carrier} (ha : a ≠ F.zero) (n : Nat) :
    fpow F a n ≠ F.zero := by
  induction n with
  | zero => exact fun h => F.zero_ne_one h.symm
  | succ m ih => exact mul_ne_zero F ih ha

private theorem frob_one (K : FrobField) : frob K K.field.one = K.field.one :=
  fpow_one K.field K.q

private theorem frob_mul (K : FrobField) (a b : K.field.Carrier) :
    frob K (K.field.mul a b) = K.field.mul (frob K a) (frob K b) :=
  fpow_mul K.field a b K.q

private theorem frob_ne_zero (K : FrobField) {a : K.field.Carrier} (ha : a ≠ K.field.zero) :
    frob K a ≠ K.field.zero :=
  fpow_ne_zero K.field ha K.q

private theorem iterFrob_one (K : FrobField) (i : Nat) :
    iterFrob K i K.field.one = K.field.one := by
  induction i with
  | zero => rfl
  | succ m ih =>
    dsimp [iterFrob]
    rw [ih, frob_one]

private theorem iterFrob_mul (K : FrobField) (i : Nat) (a b : K.field.Carrier) :
    iterFrob K i (K.field.mul a b) = K.field.mul (iterFrob K i a) (iterFrob K i b) := by
  induction i with
  | zero => rfl
  | succ m ih =>
    dsimp [iterFrob]
    rw [ih, frob_mul]

private theorem iterFrob_ne_zero (K : FrobField) (i : Nat) {a : K.field.Carrier}
    (ha : a ≠ K.field.zero) : iterFrob K i a ≠ K.field.zero := by
  induction i with
  | zero => exact ha
  | succ m ih => exact frob_ne_zero K ih

private theorem iterFrob_add (K : FrobField) (m n : Nat) (x : K.field.Carrier) :
    iterFrob K (m + n) x = iterFrob K m (iterFrob K n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg (frob K) ih

private theorem iterFrob_mul_fix (K : FrobField) (d k : Nat) {u : K.field.Carrier}
    (hu : iterFrob K d u = u) : iterFrob K (d * k) u = u := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterFrob_add, ih, hu]

private theorem aut_fpow (K : FrobField) (σ : FieldAut K) (x : K.field.Carrier) (n : Nat) :
    σ.toFun (fpow K.field x n) = fpow K.field (σ.toFun x) n := by
  induction n with
  | zero => exact σ.map_one
  | succ m ih =>
    dsimp [fpow]
    rw [σ.map_mul, ih]

private theorem aut_iterFrob (K : FrobField) (σ : FieldAut K) (i : Nat) (x : K.field.Carrier) :
    σ.toFun (iterFrob K i x) = iterFrob K i (σ.toFun x) := by
  induction i with
  | zero => rfl
  | succ m ih =>
    dsimp [iterFrob, frob]
    rw [aut_fpow, ih]

private theorem aut_ne_zero (K : FrobField) (σ : FieldAut K) {x : K.field.Carrier}
    (hx : x ≠ K.field.zero) : σ.toFun x ≠ K.field.zero := by
  intro h
  apply hx
  have h1 := congrArg σ.invFun h
  rw [σ.left_inv] at h1
  have h0 : σ.invFun K.field.zero = K.field.zero := by
    have hm := congrArg σ.invFun σ.map_zero
    rw [σ.left_inv] at hm
    exact hm.symm
  exact Eq.trans h1 h0

/-! ### Section 2: Part 1 — Conjugation Action, Stabilizers, and Cyclic Index -/

private theorem conj_one (K : FrobField) (f : TwistPoly K) :
    twistPolyEq (conjTwistPoly K K.field.one f) f := by
  intro i
  dsimp [conjTwistPoly]
  rw [iterFrob_one, inv_one, mul_one, K.field.one_mul]

private theorem conj_mul (K : FrobField) (u v : K.field.Carrier) (f : TwistPoly K)
    (hu : u ≠ K.field.zero) (hv : v ≠ K.field.zero) :
    twistPolyEq (conjTwistPoly K u (conjTwistPoly K v f))
      (conjTwistPoly K (K.field.mul u v) f) := by
  intro i
  dsimp [conjTwistPoly]
  have hui : iterFrob K i u ≠ K.field.zero := iterFrob_ne_zero K i hu
  have hvi : iterFrob K i v ≠ K.field.zero := iterFrob_ne_zero K i hv
  rw [iterFrob_mul, inv_mul K.field hui hvi]
  rw [K.field.mul_assoc u v,
      K.field.mul_assoc v (K.field.mul (f.coeff i) (K.field.inv (iterFrob K i v))) (K.field.inv (iterFrob K i u)),
      K.field.mul_assoc (f.coeff i) (K.field.inv (iterFrob K i v)) (K.field.inv (iterFrob K i u)),
      K.field.mul_comm (K.field.inv (iterFrob K i u)) (K.field.inv (iterFrob K i v))]

private theorem signNorm_preserved (K : FrobField) (Idx : Type) (d : Nat)
    (sgn : Idx → K.field.Carrier) (φ : DrinfeldFamily K Idx) (u : K.field.Carrier)
    (hnorm : IsSignNormalized K d sgn φ) (hu : u ≠ K.field.zero)
    (hfix : iterFrob K d u = u) :
    PreservesSignNorm K sgn φ u := by
  refine ⟨hu, fun a => ?_⟩
  dsimp [conjTwistPoly]
  rcases hnorm.1 a with ⟨k, hk⟩
  rw [hk, iterFrob_mul_fix K d k hfix, ← hk, hnorm.2 a]
  rw [← K.field.mul_assoc, K.field.mul_comm u (sgn a), K.field.mul_assoc,
      K.field.mul_inv_cancel u hu, mul_one]

private theorem autScalar_in_Fq (K : FrobField) (Idx : Type) (φ : DrinfeldFamily K Idx)
    (u : K.field.Carrier) (h1 : ∃ a, (φ.phi a).coeff 1 ≠ K.field.zero)
    (haut : IsAutScalar K φ u) :
    frob K u = u := by
  rcases h1 with ⟨a, ha⟩
  have hcoeff := haut.2 a 1
  dsimp [conjTwistPoly, iterFrob] at hcoeff
  have hfu : frob K u ≠ K.field.zero := frob_ne_zero K haut.1
  have h2 : K.field.mul ((φ.phi a).coeff 1) (frob K u) =
      K.field.mul ((φ.phi a).coeff 1) u := by
    have hmul := congrArg (fun x => K.field.mul x (frob K u)) hcoeff
    rw [K.field.mul_assoc, K.field.mul_assoc, inv_mul_cancel K.field hfu, mul_one,
        K.field.mul_comm u ((φ.phi a).coeff 1)] at hmul
    exact hmul
  exact mul_left_cancel K.field ha h2

private theorem geomSum_mul (q d : Nat) (hq : 2 ≤ q) :
    (q - 1) * geomSum q d = q ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ m ih =>
    dsimp [geomSum]
    rw [Nat.mul_add, ih]
    have hq1 : 1 ≤ q := by omega
    have hpm : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hstep : (q - 1) * q ^ m = q ^ (m + 1) - q ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm (q ^ m) q, Nat.sub_mul, Nat.one_mul]
    rw [hstep]
    have hle : q ^ m ≤ q ^ (m + 1) := by
      rw [Nat.pow_succ]
      exact Nat.le_mul_of_pos_right (q ^ m) (by omega)
    omega

private theorem geomSum_gt_one (q d : Nat) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    1 < geomSum q d := by
  match d with
  | 0 => omega
  | 1 => omega
  | k + 2 =>
    have hq1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have hq2 : 2 ≤ q ^ (k + 1) := by
      rw [Nat.pow_succ]
      have : 1 * 2 ≤ q ^ k * q := Nat.mul_le_mul hq1 hq
      omega
    dsimp [geomSum]
    omega

private theorem part1 :
    (∀ (K : FrobField) (f : TwistPoly K),
      twistPolyEq (conjTwistPoly K K.field.one f) f) ∧
    (∀ (K : FrobField) (u v : K.field.Carrier) (f : TwistPoly K),
      u ≠ K.field.zero → v ≠ K.field.zero →
      twistPolyEq (conjTwistPoly K u (conjTwistPoly K v f))
        (conjTwistPoly K (K.field.mul u v) f)) ∧
    (∀ (K : FrobField) (Idx : Type) (d : Nat) (sgn : Idx → K.field.Carrier)
      (φ : DrinfeldFamily K Idx) (u : K.field.Carrier),
      IsSignNormalized K d sgn φ →
      u ≠ K.field.zero →
      iterFrob K d u = u →
      PreservesSignNorm K sgn φ u) ∧
    (∀ (K : FrobField) (Idx : Type) (φ : DrinfeldFamily K Idx) (u : K.field.Carrier),
      (∃ a, (φ.phi a).coeff 1 ≠ K.field.zero) →
      IsAutScalar K φ u →
      frob K u = u) ∧
    (∀ (q d : Nat), 2 ≤ q → 1 ≤ d →
      (q - 1) * geomSum q d = q ^ d - 1 ∧
      (geomSum q d = 1 ↔ d = 1) ∧
      (2 ≤ d → 1 < geomSum q d)) := by
  refine ⟨conj_one, conj_mul, signNorm_preserved, autScalar_in_Fq, ?_⟩
  intro q d hq hd
  refine ⟨geomSum_mul q d hq, ?_, geomSum_gt_one q d hq⟩
  constructor
  · intro h1
    match d with
    | 0 => omega
    | 1 => rfl
    | k + 2 =>
      have hgt := geomSum_gt_one q (k + 2) hq (by omega)
      omega
  · intro hd1
    subst hd1
    rfl

/-! ### Section 3: Part 2 — Galois Descent via Hilbert 90 and Obstruction to Normalized Descent -/

/-- Conjugate a `DrinfeldFamily` by a nonzero scalar `u`. -/
private def conjDrinfeld (K : FrobField) {Idx : Type} (u : K.field.Carrier)
    (hu : u ≠ K.field.zero) (φ : DrinfeldFamily K Idx) : DrinfeldFamily K Idx where
  phi := fun a => conjTwistPoly K u (φ.phi a)
  deg := φ.deg
  lead_ne_zero := fun a => by
    dsimp [conjTwistPoly]
    exact mul_ne_zero K.field hu
      (mul_ne_zero K.field (φ.lead_ne_zero a) (inv_ne_zero K.field (iterFrob_ne_zero K (φ.deg a) hu)))
  coeff_gt_deg := fun a i hi => by
    dsimp [conjTwistPoly]
    rw [φ.coeff_gt_deg a i hi, K.field.zero_mul, K.field.mul_zero]

private theorem aut_conjTwistPoly (K : FrobField) (σ : FieldAut K) (u : K.field.Carrier)
    (f : TwistPoly K) :
    twistPolyEq (actTwistPoly K σ (conjTwistPoly K u f))
      (conjTwistPoly K (σ.toFun u) (actTwistPoly K σ f)) := by
  intro i
  dsimp [actTwistPoly, conjTwistPoly]
  rw [σ.map_mul, σ.map_mul, σ.map_inv, aut_iterFrob]

private theorem part2 (K : FrobField) (G : FieldAut K → Prop) (Idx : Type) (d : Nat)
    (sgn : Idx → K.field.Carrier) (φ : DrinfeldFamily K Idx)
    (c : ∀ σ, G σ → K.field.Carrier)
    (_ : IsSignNormalized K d sgn φ)
    (hcocycle : ∀ σ (hσ : G σ), IsIsoDrinfeld K φ (actDrinfeld K σ φ) (c σ hσ)) :
    (∀ u : K.field.Carrier,
        u ≠ K.field.zero →
        (∀ σ (hσ : G σ), K.field.mul (σ.toFun u) (K.field.inv u) = c σ hσ) →
        ∃ ψ : DrinfeldFamily K Idx,
          IsIsoDrinfeld K φ ψ (K.field.inv u) ∧
          IsDefinedOver K (IsFixedField K G) ψ) ∧
    ((∃ σ, G σ ∧ ¬ (∀ a, twistPolyEq (actTwistPoly K σ (φ.phi a)) (φ.phi a))) →
        ¬ IsDefinedOver K (IsFixedField K G) φ ∧
        ((∀ v, iterFrob K d v = v → IsFixedField K G v) →
          ∀ (v : K.field.Carrier) (ψ : DrinfeldFamily K Idx),
            iterFrob K d v = v →
            IsIsoDrinfeld K φ ψ v →
            ¬ IsDefinedOver K (IsFixedField K G) ψ)) ∧
    (∀ (w : K.field.Carrier) (ψ : DrinfeldFamily K Idx) (τ : FieldAut K),
        IsIsoDrinfeld K φ ψ w →
        (∀ a i, τ.toFun ((ψ.phi a).coeff i) = (ψ.phi a).coeff i) →
        ∃ v : K.field.Carrier, IsIsoDrinfeld K φ (actDrinfeld K τ φ) v) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (2a) Hilbert 90 Galois descent: `psi = u^{-1} * phi * u` is defined over `H = K^G`
    intro u hu hcob
    have hinvu : K.field.inv u ≠ K.field.zero := inv_ne_zero K.field hu
    refine ⟨conjDrinfeld K (K.field.inv u) hinvu φ, ⟨hinvu, fun _ _ => rfl⟩, ?_⟩
    intro a i σ hσ
    have hsu : σ.toFun u ≠ K.field.zero := aut_ne_zero K σ hu
    have hinv_su : K.field.inv (σ.toFun u) ≠ K.field.zero := inv_ne_zero K.field hsu
    have hc_ne : c σ hσ ≠ K.field.zero := (hcocycle σ hσ).1
    have hprod : K.field.mul (K.field.inv (σ.toFun u)) (c σ hσ) = K.field.inv u := by
      rw [← hcob σ hσ, ← K.field.mul_assoc, inv_mul_cancel K.field hsu, K.field.one_mul]
    have h1 : σ.toFun ((conjDrinfeld K (K.field.inv u) hinvu φ).phi a |>.coeff i) =
        (conjTwistPoly K (σ.toFun (K.field.inv u)) (actTwistPoly K σ (φ.phi a))).coeff i :=
      aut_conjTwistPoly K σ (K.field.inv u) (φ.phi a) i
    have h2 : (conjTwistPoly K (σ.toFun (K.field.inv u)) (actTwistPoly K σ (φ.phi a))).coeff i =
        (conjTwistPoly K (K.field.inv (σ.toFun u)) (conjTwistPoly K (c σ hσ) (φ.phi a))).coeff i := by
      have hact : (actTwistPoly K σ (φ.phi a)).coeff i =
          (conjTwistPoly K (c σ hσ) (φ.phi a)).coeff i := (hcocycle σ hσ).2 a i
      change K.field.mul (σ.toFun (K.field.inv u))
          (K.field.mul ((actTwistPoly K σ (φ.phi a)).coeff i)
            (K.field.inv (iterFrob K i (σ.toFun (K.field.inv u))))) =
        K.field.mul (K.field.inv (σ.toFun u))
          (K.field.mul ((conjTwistPoly K (c σ hσ) (φ.phi a)).coeff i)
            (K.field.inv (iterFrob K i (K.field.inv (σ.toFun u)))))
      rw [σ.map_inv, hact]
    have h3 : (conjTwistPoly K (K.field.inv (σ.toFun u)) (conjTwistPoly K (c σ hσ) (φ.phi a))).coeff i =
        (conjTwistPoly K (K.field.mul (K.field.inv (σ.toFun u)) (c σ hσ)) (φ.phi a)).coeff i :=
      conj_mul K (K.field.inv (σ.toFun u)) (c σ hσ) (φ.phi a) hinv_su hc_ne i
    rw [h1, h2, h3, hprod]
    rfl
  · -- (2b) Obstruction to defining `phi` or any `F_{q^d}^x`-conjugate over `H`
    intro hnotfix
    rcases hnotfix with ⟨σ, hσ, hne⟩
    refine ⟨?_, ?_⟩
    · intro hdef
      apply hne
      intro a i
      exact hdef a i σ hσ
    · intro hFqd_fixed v ψ hv_fix hiso hdef_psi
      have hv_ne : v ≠ K.field.zero := hiso.1
      have hv_inv_ne : K.field.inv v ≠ K.field.zero := inv_ne_zero K.field hv_ne
      have hσv : σ.toFun v = v := hFqd_fixed v hv_fix σ hσ
      apply hne
      intro a i
      have hpsi_fix : σ.toFun ((ψ.phi a).coeff i) = (ψ.phi a).coeff i := hdef_psi a i σ hσ
      have hphi_eq : (φ.phi a).coeff i = (conjTwistPoly K (K.field.inv v) (ψ.phi a)).coeff i := by
        have h1 : (conjTwistPoly K (K.field.inv v) (ψ.phi a)).coeff i =
            (conjTwistPoly K (K.field.inv v) (conjTwistPoly K v (φ.phi a))).coeff i := by
          change K.field.mul (K.field.inv v)
              (K.field.mul ((ψ.phi a).coeff i) (K.field.inv (iterFrob K i (K.field.inv v)))) =
            K.field.mul (K.field.inv v)
              (K.field.mul ((conjTwistPoly K v (φ.phi a)).coeff i)
                (K.field.inv (iterFrob K i (K.field.inv v))))
          rw [hiso.2 a i]
        have h2 := conj_mul K (K.field.inv v) v (φ.phi a) hv_inv_ne hv_ne i
        have h3 := conj_one K (φ.phi a) i
        rw [inv_mul_cancel K.field hv_ne] at h2
        exact (Eq.trans h1 (Eq.trans h2 h3)).symm
      have hact_eq : σ.toFun ((φ.phi a).coeff i) =
          (conjTwistPoly K (σ.toFun (K.field.inv v)) (actTwistPoly K σ (ψ.phi a))).coeff i := by
        rw [hphi_eq]
        exact aut_conjTwistPoly K σ (K.field.inv v) (ψ.phi a) i
      have hact_psi : (conjTwistPoly K (σ.toFun (K.field.inv v)) (actTwistPoly K σ (ψ.phi a))).coeff i =
          (conjTwistPoly K (K.field.inv v) (ψ.phi a)).coeff i := by
        dsimp [conjTwistPoly, actTwistPoly]
        rw [σ.map_inv, hσv, hpsi_fix]
      exact Eq.trans hact_eq (Eq.trans hact_psi hphi_eq.symm)
  · -- (2c) Minimality of the field of moduli `H`
    intro w ψ τ hiso hfix_psi
    have hw : w ≠ K.field.zero := hiso.1
    have hτw : τ.toFun w ≠ K.field.zero := aut_ne_zero K τ hw
    have hinv_τw : K.field.inv (τ.toFun w) ≠ K.field.zero := inv_ne_zero K.field hτw
    refine ⟨K.field.mul (K.field.inv (τ.toFun w)) w, mul_ne_zero K.field hinv_τw hw, ?_⟩
    intro a i
    have hpsi_eq : (ψ.phi a).coeff i = (conjTwistPoly K w (φ.phi a)).coeff i := hiso.2 a i
    have hτpsi : (conjTwistPoly K (τ.toFun w) (actTwistPoly K τ (φ.phi a))).coeff i =
        (conjTwistPoly K w (φ.phi a)).coeff i := by
      have h1 := (aut_conjTwistPoly K τ w (φ.phi a) i).symm
      have h2 : (actTwistPoly K τ (conjTwistPoly K w (φ.phi a))).coeff i =
          τ.toFun ((ψ.phi a).coeff i) := by
        dsimp [actTwistPoly]
        rw [← hpsi_eq]
      exact Eq.trans h1 (Eq.trans h2 (Eq.trans (hfix_psi a i) hpsi_eq))
    have hleft : ((actDrinfeld K τ φ).phi a).coeff i =
        (conjTwistPoly K (K.field.inv (τ.toFun w))
          (conjTwistPoly K (τ.toFun w) (actTwistPoly K τ (φ.phi a)))).coeff i := by
      have h1 := conj_mul K (K.field.inv (τ.toFun w)) (τ.toFun w) (actTwistPoly K τ (φ.phi a)) hinv_τw hτw i
      rw [inv_mul_cancel K.field hτw] at h1
      have h2 := conj_one K (actTwistPoly K τ (φ.phi a)) i
      exact (Eq.trans h1 h2).symm
    have hmid : (conjTwistPoly K (K.field.inv (τ.toFun w))
          (conjTwistPoly K (τ.toFun w) (actTwistPoly K τ (φ.phi a)))).coeff i =
        (conjTwistPoly K (K.field.inv (τ.toFun w)) (conjTwistPoly K w (φ.phi a))).coeff i := by
      change K.field.mul (K.field.inv (τ.toFun w))
          (K.field.mul ((conjTwistPoly K (τ.toFun w) (actTwistPoly K τ (φ.phi a))).coeff i)
            (K.field.inv (iterFrob K i (K.field.inv (τ.toFun w))))) =
        K.field.mul (K.field.inv (τ.toFun w))
          (K.field.mul ((conjTwistPoly K w (φ.phi a)).coeff i)
            (K.field.inv (iterFrob K i (K.field.inv (τ.toFun w)))))
      rw [hτpsi]
    have hright := conj_mul K (K.field.inv (τ.toFun w)) w (φ.phi a) hinv_τw hw i
    exact Eq.trans hleft (Eq.trans hmid hright)

/-! ### Section 4: Part 3 — Concrete Finite-Field Realization (`q = 2`, `d = 2`, `H = F_4`, `H^+ = F_64`) -/

/-- The finite field `F_4 = {0, 1, w, w^2}` with `w^2 = w + 1` and `w^3 = 1`. -/
private inductive F4 : Type
  | z : F4
  | o : F4
  | w : F4
  | w2 : F4
  deriving DecidableEq

private def F4.add : F4 → F4 → F4
  | .z, y => y
  | x, .z => x
  | .o, .o => .z
  | .w, .w => .z
  | .w2, .w2 => .z
  | .o, .w => .w2
  | .w, .o => .w2
  | .o, .w2 => .w
  | .w2, .o => .w
  | .w, .w2 => .o
  | .w2, .w => .o

private def F4.mul : F4 → F4 → F4
  | .z, _ => .z
  | _, .z => .z
  | .o, y => y
  | x, .o => x
  | .w, .w => .w2
  | .w, .w2 => .o
  | .w2, .w => .o
  | .w2, .w2 => .w

private def F4.inv : F4 → F4
  | .z => .z
  | .o => .o
  | .w => .w2
  | .w2 => .w

private theorem F4.add_assoc (a b c : F4) : F4.add (F4.add a b) c = F4.add a (F4.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem F4.add_comm (a b : F4) : F4.add a b = F4.add b a := by
  cases a <;> cases b <;> rfl

private theorem F4.zero_add (a : F4) : F4.add .z a = a := by
  cases a <;> rfl

private theorem F4.add_self (a : F4) : F4.add a a = .z := by
  cases a <;> rfl

private theorem F4.mul_assoc (a b c : F4) : F4.mul (F4.mul a b) c = F4.mul a (F4.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem F4.mul_comm (a b : F4) : F4.mul a b = F4.mul b a := by
  cases a <;> cases b <;> rfl

private theorem F4.one_mul (a : F4) : F4.mul .o a = a := by
  cases a <;> rfl

private theorem F4.zero_mul (a : F4) : F4.mul .z a = .z := by
  cases a <;> rfl

private theorem F4.mul_zero (a : F4) : F4.mul a .z = .z := by
  cases a <;> rfl

private theorem F4.left_distrib (a b c : F4) :
    F4.mul a (F4.add b c) = F4.add (F4.mul a b) (F4.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem F4.mul_inv_cancel (a : F4) (ha : a ≠ .z) : F4.mul a (F4.inv a) = .o := by
  cases a with
  | z => exact absurd rfl ha
  | o => rfl
  | w => rfl
  | w2 => rfl

/-- The 64-element finite field `F_64 = F_4[x]/(x^3 - w)` represented as `(a, b, c) = a + b x + c x^2`. -/
private structure F64 where
  a : F4
  b : F4
  c : F4
  deriving DecidableEq

private def F64.zero : F64 := ⟨.z, .z, .z⟩
private def F64.one : F64 := ⟨.o, .z, .z⟩

private def F64.add (u v : F64) : F64 :=
  ⟨F4.add u.a v.a, F4.add u.b v.b, F4.add u.c v.c⟩

private def F64.mul (u v : F64) : F64 :=
  ⟨F4.add (F4.mul u.a v.a) (F4.mul .w (F4.add (F4.mul u.b v.c) (F4.mul u.c v.b))),
   F4.add (F4.add (F4.mul u.a v.b) (F4.mul u.b v.a)) (F4.mul .w (F4.mul u.c v.c)),
   F4.add (F4.add (F4.mul u.a v.c) (F4.mul u.b v.b)) (F4.mul u.c v.a)⟩

/-- Norm `N(a + b x + c x^2) = a^3 + w b^3 + w^2 c^3 + w a b c` in `F_4`. -/
private def F64.norm (u : F64) : F4 :=
  let a3 := F4.mul (F4.mul u.a u.a) u.a
  let b3 := F4.mul (F4.mul u.b u.b) u.b
  let c3 := F4.mul (F4.mul u.c u.c) u.c
  F4.add (F4.add a3 (F4.mul .w b3)) (F4.add (F4.mul .w2 c3) (F4.mul .w (F4.mul (F4.mul u.a u.b) u.c)))

/-- Explicit cofactor inverse in `F_64 = F_4[x]/(x^3 - w)`. -/
private def F64.inv (u : F64) : F64 :=
  let ninv := F4.inv (F64.norm u)
  let c0 := F4.add (F4.mul u.a u.a) (F4.mul .w (F4.mul u.b u.c))
  let c1 := F4.add (F4.mul .w (F4.mul u.c u.c)) (F4.mul u.a u.b)
  let c2 := F4.add (F4.mul u.b u.b) (F4.mul u.a u.c)
  ⟨F4.mul ninv c0, F4.mul ninv c1, F4.mul ninv c2⟩

private theorem F64.ext {u v : F64} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) : u = v := by
  cases u; cases v; cases ha; cases hb; cases hc; rfl

private theorem F64.add_assoc_thm (u v w : F64) : F64.add (F64.add u v) w = F64.add u (F64.add v w) :=
  F64.ext (F4.add_assoc _ _ _) (F4.add_assoc _ _ _) (F4.add_assoc _ _ _)

private theorem F64.add_comm_thm (u v : F64) : F64.add u v = F64.add v u :=
  F64.ext (F4.add_comm _ _) (F4.add_comm _ _) (F4.add_comm _ _)

private theorem F64.zero_add_thm (u : F64) : F64.add F64.zero u = u :=
  F64.ext (F4.zero_add _) (F4.zero_add _) (F4.zero_add _)

private theorem F64.add_self_thm (u : F64) : F64.add u u = F64.zero :=
  F64.ext (F4.add_self _) (F4.add_self _) (F4.add_self _)

private theorem F64.mul_comm_thm (u v : F64) : F64.mul u v = F64.mul v u := by
  apply F64.ext
  · dsimp [F64.mul]
    rw [F4.mul_comm u.a v.a, F4.mul_comm u.b v.c, F4.mul_comm u.c v.b, F4.add_comm (F4.mul v.c u.b)]
  · dsimp [F64.mul]
    rw [F4.mul_comm u.a v.b, F4.mul_comm u.b v.a, F4.add_comm (F4.mul v.b u.a), F4.mul_comm u.c v.c]
  · dsimp [F64.mul]
    rw [F4.mul_comm u.a v.c, F4.mul_comm u.b v.b, F4.mul_comm u.c v.a,
        F4.add_comm (F4.add (F4.mul v.c u.a) (F4.mul v.b u.b)) (F4.mul v.a u.c),
        F4.add_comm (F4.mul v.c u.a) (F4.mul v.b u.b),
        ← F4.add_assoc]

private theorem F64.one_mul_thm (u : F64) : F64.mul F64.one u = u := by
  apply F64.ext <;> dsimp [F64.mul, F64.one]
  · rw [F4.one_mul, F4.zero_mul, F4.zero_mul, F4.zero_add, F4.mul_zero, F4.add_comm, F4.zero_add]
  · rw [F4.one_mul, F4.zero_mul, F4.zero_mul, F4.mul_zero, F4.add_comm u.b .z, F4.zero_add,
        F4.add_comm u.b .z, F4.zero_add]
  · rw [F4.one_mul, F4.zero_mul, F4.zero_mul, F4.add_comm u.c .z, F4.zero_add,
        F4.add_comm u.c .z, F4.zero_add]

private theorem F64.zero_mul_thm (u : F64) : F64.mul F64.zero u = F64.zero := by
  apply F64.ext <;> dsimp [F64.mul, F64.zero] <;>
    simp only [F4.zero_mul, F4.mul_zero, F4.zero_add]

private theorem F64.mul_zero_thm (u : F64) : F64.mul u F64.zero = F64.zero := by
  rw [F64.mul_comm_thm]
  exact F64.zero_mul_thm u

private theorem F4.add_four (a b c d : F4) :
    F4.add (F4.add a b) (F4.add c d) = F4.add (F4.add a c) (F4.add b d) := by
  rw [F4.add_assoc, ← F4.add_assoc b c d, F4.add_comm b c, F4.add_assoc c b d, ← F4.add_assoc]

private theorem F64.left_distrib_thm (u v w : F64) :
    F64.mul u (F64.add v w) = F64.add (F64.mul u v) (F64.mul u w) := by
  apply F64.ext <;> dsimp [F64.mul, F64.add]
  · rw [F4.left_distrib u.a v.a w.a, F4.left_distrib u.b v.c w.c, F4.left_distrib u.c v.b w.b,
        F4.add_four, F4.left_distrib .w, F4.add_four]
  · rw [F4.left_distrib u.a v.b w.b, F4.left_distrib u.b v.a w.a, F4.left_distrib u.c v.c w.c,
        F4.left_distrib .w, F4.add_four (F4.mul u.a v.b), F4.add_four]
  · rw [F4.left_distrib u.a v.c w.c, F4.left_distrib u.b v.b w.b, F4.left_distrib u.c v.a w.a,
        F4.add_four (F4.mul u.a v.c), F4.add_four]

private inductive Basis3 : Type
  | b0 | b1 | b2

private def basisVec : Basis3 → F64
  | .b0 => ⟨.o, .z, .z⟩
  | .b1 => ⟨.z, .o, .z⟩
  | .b2 => ⟨.z, .z, .o⟩

private def F64.smul (s : F4) (u : F64) : F64 :=
  ⟨F4.mul s u.a, F4.mul s u.b, F4.mul s u.c⟩

private theorem F64.smul_mul (s : F4) (u v : F64) :
    F64.mul (F64.smul s u) v = F64.smul s (F64.mul u v) := by
  apply F64.ext <;> dsimp [F64.smul, F64.mul]
  · rw [F4.left_distrib s, F4.mul_assoc s u.a v.a, ← F4.mul_assoc s .w, F4.mul_comm s .w,
        F4.mul_assoc .w s, F4.left_distrib s, F4.mul_assoc s u.b v.c, F4.mul_assoc s u.c v.b]
  · rw [F4.left_distrib s, F4.left_distrib s, F4.mul_assoc s u.a v.b, F4.mul_assoc s u.b v.a,
        ← F4.mul_assoc s .w, F4.mul_comm s .w, F4.mul_assoc .w s, F4.mul_assoc s u.c v.c]
  · rw [F4.left_distrib s, F4.left_distrib s, F4.mul_assoc s u.a v.c,
        F4.mul_assoc s u.b v.b, F4.mul_assoc s u.c v.a]

private theorem F64.mul_smul (s : F4) (u v : F64) :
    F64.mul u (F64.smul s v) = F64.smul s (F64.mul u v) := by
  rw [F64.mul_comm_thm, F64.smul_mul, F64.mul_comm_thm]

private theorem F64.mul_assoc_thm (u v w : F64) :
    F64.mul (F64.mul u v) w = F64.mul u (F64.mul v w) := by
  have hright : ∀ x y z : F64, F64.mul (F64.add x y) z = F64.add (F64.mul x z) (F64.mul y z) := by
    intro x y z
    rw [F64.mul_comm_thm, F64.left_distrib_thm, F64.mul_comm_thm z x, F64.mul_comm_thm z y]
  have hsplit : ∀ p : F64,
      p = F64.add (F64.add (F64.smul p.a (basisVec .b0)) (F64.smul p.b (basisVec .b1)))
            (F64.smul p.c (basisVec .b2)) := by
    intro p
    apply F64.ext <;> dsimp [F64.add, F64.smul, basisVec]
    · rw [F4.mul_comm p.a .o, F4.one_mul, F4.mul_zero, F4.mul_zero,
          F4.add_comm p.a .z, F4.zero_add, F4.add_comm p.a .z, F4.zero_add]
    · rw [F4.mul_zero, F4.mul_comm p.b .o, F4.one_mul, F4.mul_zero,
          F4.zero_add, F4.add_comm p.b .z, F4.zero_add]
    · rw [F4.mul_zero, F4.mul_zero, F4.mul_comm p.c .o, F4.one_mul,
          F4.zero_add, F4.zero_add]
  have hbasis : ∀ i j k : Basis3,
      F64.mul (F64.mul (basisVec i) (basisVec j)) (basisVec k) =
      F64.mul (basisVec i) (F64.mul (basisVec j) (basisVec k)) := by
    intro i j k
    cases i <;> cases j <;> cases k <;> rfl
  have h3 : ∀ (x y : F64),
      (∀ k : Basis3, F64.mul (F64.mul x y) (basisVec k) = F64.mul x (F64.mul y (basisVec k))) →
      F64.mul (F64.mul x y) w = F64.mul x (F64.mul y w) := by
    intro x y h
    rw [hsplit w]
    rw [F64.left_distrib_thm, F64.left_distrib_thm,
        F64.left_distrib_thm, F64.left_distrib_thm,
        F64.left_distrib_thm, F64.left_distrib_thm,
        F64.mul_smul, F64.mul_smul, F64.mul_smul,
        F64.mul_smul, F64.mul_smul, F64.mul_smul,
        F64.mul_smul, F64.mul_smul, F64.mul_smul,
        h .b0, h .b1, h .b2]
  have h2 : ∀ (x : F64),
      (∀ j : Basis3, F64.mul (F64.mul x (basisVec j)) w = F64.mul x (F64.mul (basisVec j) w)) →
      F64.mul (F64.mul x v) w = F64.mul x (F64.mul v w) := by
    intro x h
    rw [hsplit v]
    rw [F64.left_distrib_thm, F64.left_distrib_thm,
        hright, hright, hright, hright,
        F64.left_distrib_thm, F64.left_distrib_thm,
        F64.mul_smul, F64.mul_smul, F64.mul_smul,
        F64.smul_mul, F64.smul_mul, F64.smul_mul,
        F64.smul_mul, F64.smul_mul, F64.smul_mul,
        F64.mul_smul, F64.mul_smul, F64.mul_smul,
        h .b0, h .b1, h .b2]
  rw [hsplit u]
  rw [hright, hright, hright, hright, hright, hright,
      F64.smul_mul, F64.smul_mul, F64.smul_mul,
      F64.smul_mul, F64.smul_mul, F64.smul_mul,
      F64.smul_mul, F64.smul_mul, F64.smul_mul,
      h2 (basisVec .b0) (fun j => h3 (basisVec .b0) (basisVec j) (hbasis .b0 j)),
      h2 (basisVec .b1) (fun j => h3 (basisVec .b1) (basisVec j) (hbasis .b1 j)),
      h2 (basisVec .b2) (fun j => h3 (basisVec .b2) (basisVec j) (hbasis .b2 j))]

private theorem F64.mul_inv_cancel_thm (u : F64) (hu : u ≠ F64.zero) :
    F64.mul u (F64.inv u) = F64.one := by
  cases u with
  | mk a b c =>
    cases a <;> cases b <;> cases c
    all_goals first | exact absurd rfl hu | rfl

private theorem F64.frob_add_thm (u v : F64) :
    F64.mul (F64.add u v) (F64.add u v) =
    F64.add (F64.mul u u) (F64.mul v v) := by
  rw [F64.left_distrib_thm, F64.mul_comm_thm (F64.add u v) u, F64.mul_comm_thm (F64.add u v) v,
      F64.left_distrib_thm, F64.left_distrib_thm, F64.mul_comm_thm v u,
      F64.add_assoc_thm, ← F64.add_assoc_thm (F64.mul u v) (F64.mul u v),
      F64.add_self_thm, F64.zero_add_thm]

private def f64FieldObj : FieldObj where
  Carrier := F64
  zero := F64.zero
  one := F64.one
  add := F64.add
  neg := fun x => x
  mul := F64.mul
  inv := F64.inv
  zero_ne_one := by decide
  add_assoc := F64.add_assoc_thm
  add_comm := F64.add_comm_thm
  zero_add := F64.zero_add_thm
  add_neg := F64.add_self_thm
  mul_assoc := F64.mul_assoc_thm
  mul_comm := F64.mul_comm_thm
  one_mul := F64.one_mul_thm
  zero_mul := F64.zero_mul_thm
  mul_zero := F64.mul_zero_thm
  left_distrib := F64.left_distrib_thm
  mul_inv_cancel := F64.mul_inv_cancel_thm
  inv_zero := rfl

private def f64FrobField : FrobField where
  field := f64FieldObj
  q := 2
  q_ge_two := Nat.le_refl 2
  frob_add := fun (a b : F64) => by
    change F64.mul (F64.mul F64.one (F64.add a b)) (F64.add a b) =
      F64.add (F64.mul (F64.mul F64.one a) a) (F64.mul (F64.mul F64.one b) b)
    rw [F64.one_mul_thm, F64.one_mul_thm, F64.one_mul_thm]
    exact F64.frob_add_thm a b

/-- The order-3 Galois automorphism `sigma(a + b x + c x^2) = a + w b x + w^2 c x^2`
    generating `Gal(F_64 / F_4)`. -/
private def sigmaF64Fun (u : F64) : F64 :=
  ⟨u.a, F4.mul .w u.b, F4.mul .w2 u.c⟩

private def sigmaF64InvFun (u : F64) : F64 :=
  ⟨u.a, F4.mul .w2 u.b, F4.mul .w u.c⟩

private def sigmaF64 : FieldAut f64FrobField where
  toFun := sigmaF64Fun
  invFun := sigmaF64InvFun
  left_inv := fun u => by
    cases u with
    | mk a b c => cases b <;> cases c <;> rfl
  right_inv := fun u => by
    cases u with
    | mk a b c => cases b <;> cases c <;> rfl
  map_zero := rfl
  map_one := rfl
  map_add := fun u v => by
    apply F64.ext <;> dsimp [sigmaF64Fun, F64.add]
    · rfl
    · exact F4.left_distrib .w u.b v.b
    · exact F4.left_distrib .w2 u.c v.c
  map_mul := fun (u v : F64) => by
    change sigmaF64Fun (F64.mul u v) = F64.mul (sigmaF64Fun u) (sigmaF64Fun v)
    have h1 : ∀ a b : F4, F4.mul (F4.mul .w a) (F4.mul .w2 b) = F4.mul a b := by
      intro a b; cases a <;> cases b <;> rfl
    have h2 : ∀ a b : F4, F4.mul (F4.mul .w2 a) (F4.mul .w b) = F4.mul a b := by
      intro a b; cases a <;> cases b <;> rfl
    have h3 : ∀ a b : F4, F4.mul .w (F4.mul (F4.mul .w2 a) (F4.mul .w2 b)) =
        F4.mul .w (F4.mul .w (F4.mul a b)) := by
      intro a b; cases a <;> cases b <;> rfl
    have h4 : ∀ a b : F4, F4.mul (F4.mul .w a) (F4.mul .w b) = F4.mul .w2 (F4.mul a b) := by
      intro a b; cases a <;> cases b <;> rfl
    apply F64.ext <;> dsimp [sigmaF64Fun, F64.mul]
    · rw [h1, h2]
    · rw [F4.left_distrib .w, F4.left_distrib .w, h3,
          ← F4.mul_assoc .w u.a v.b, F4.mul_comm .w u.a, F4.mul_assoc u.a .w v.b,
          ← F4.mul_assoc .w u.b v.a]
    · rw [F4.left_distrib .w2, F4.left_distrib .w2, h4,
          ← F4.mul_assoc .w2 u.a v.c, F4.mul_comm .w2 u.a, F4.mul_assoc u.a .w2 v.c,
          ← F4.mul_assoc .w2 u.c v.a]
  map_inv := fun u => by
    cases u with
    | mk a b c => cases a <;> cases b <;> cases c <;> rfl

/-- The sign-normalized twisted polynomial `phi = x * tau + tau^2` over `F_64` (`deg = 2`, leading coeff `1`). -/
private def phiExPoly : TwistPoly f64FrobField where
  coeff := fun i =>
    match i with
    | 1 => ⟨.z, .o, .z⟩
    | 2 => F64.one
    | _ => F64.zero
  bound := 3
  coeff_ge := fun i hi => by
    match i with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | _ + 3 => rfl

private def phiExFamily : DrinfeldFamily f64FrobField Unit where
  phi := fun _ => phiExPoly
  deg := fun _ => 2
  lead_ne_zero := fun _ h => by
    change F64.one = F64.zero at h
    exact absurd h (by decide)
  coeff_gt_deg := fun _ i hi => by
    match i with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | _ + 3 => rfl

private def f64IterFrob2 (v : F64) : F64 :=
  iterFrob f64FrobField 2 v

private theorem f64_iterFrob2_fixed_by_sigma (v : F64)
    (hv : iterFrob f64FrobField 2 v = v) : sigmaF64Fun v = v := by
  change f64IterFrob2 v = v at hv
  cases v with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;> first | rfl | exact absurd hv (by decide)

private theorem part3 :
    ∃ (K : FrobField) (G : FieldAut K → Prop) (Idx : Type)
      (sgn : Idx → K.field.Carrier) (φ ψ : DrinfeldFamily K Idx) (u : K.field.Carrier),
      K.q = 2 ∧
      IsSignNormalized K 2 sgn φ ∧
      IsIsoDrinfeld K φ ψ u ∧
      IsDefinedOver K (IsFixedField K G) ψ ∧
      ¬ IsDefinedOver K (IsFixedField K G) φ ∧
      (∀ (v : K.field.Carrier) (ψ' : DrinfeldFamily K Idx),
        iterFrob K 2 v = v →
        IsIsoDrinfeld K φ ψ' v →
        ¬ IsDefinedOver K (IsFixedField K G) ψ') := by
  let G : FieldAut f64FrobField → Prop := fun τ => τ = sigmaF64
  let sgn : Unit → F64 := fun _ => F64.one
  let c : ∀ τ, G τ → F64 := fun _ _ => ⟨.w2, .z, .z⟩
  have hnorm : IsSignNormalized f64FrobField 2 sgn phiExFamily :=
    ⟨fun _ => ⟨1, rfl⟩, fun _ => rfl⟩
  have hcocycle : ∀ τ (hτ : G τ), IsIsoDrinfeld f64FrobField phiExFamily
      (actDrinfeld f64FrobField τ phiExFamily) (c τ hτ) := by
    intro τ hτ
    subst hτ
    have hc_ne : (⟨.w2, .z, .z⟩ : F64) ≠ F64.zero := by decide
    refine ⟨hc_ne, fun _ i => ?_⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  have hp2 := part2 f64FrobField G Unit 2 sgn phiExFamily c hnorm hcocycle
  -- Hilbert 90 coboundary element `u0 = x^{-1} = (0, 0, w^2)`, so `u0^{-1} = x = (0, 1, 0)`
  let u0 : F64 := ⟨.z, .z, .w2⟩
  have hu0_ne : u0 ≠ F64.zero := by decide
  have hcob : ∀ τ (hτ : G τ), F64.mul (τ.toFun u0) (F64.inv u0) = c τ hτ := by
    intro τ hτ
    subst hτ
    rfl
  rcases hp2.1 u0 hu0_ne hcob with ⟨ψ, hiso, hdef_psi⟩
  have hnotfix : ∃ τ, G τ ∧ ¬ (∀ a, twistPolyEq (actTwistPoly f64FrobField τ (phiExFamily.phi a))
      (phiExFamily.phi a)) := by
    refine ⟨sigmaF64, rfl, fun h => ?_⟩
    have h1 := h () 1
    change (⟨.z, .w, .z⟩ : F64) = ⟨.z, .o, .z⟩ at h1
    exact absurd h1 (by decide)
  have hob := hp2.2.1 hnotfix
  have hFqd_fixed : ∀ v : F64, iterFrob f64FrobField 2 v = v →
      IsFixedField f64FrobField G v := by
    intro v hv τ hτ
    subst hτ
    exact f64_iterFrob2_fixed_by_sigma v hv
  exact ⟨f64FrobField, G, Unit, sgn, phiExFamily, ψ, F64.inv u0,
    rfl, hnorm, hiso, hdef_psi, hob.1, hob.2 hFqd_fixed⟩

/-! ### Section 5: Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_115874.main :=
  ⟨part1, part2, part3⟩

end OMA.S_mo_115874

theorem OMA.solution : type_of% @OMA.S_mo_115874.main :=
  OMA.S_mo_115874.main_proof
