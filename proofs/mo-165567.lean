import OMAStatements.S_mo_165567

namespace OMA.S_mo_165567

/-! ### Part 1: Lorentzian Hodge Index uniqueness for `κ(E) = 1` -/

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem sumFin_nonneg :
    ∀ {r : Nat} (f : Fin r → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFin f
  | 0, _, _ => by simp [sumFin]
  | _ + 1, f, hf => by
    simp only [sumFin]
    have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ _⟩ := hf ⟨0, Nat.zero_lt_succ _⟩
    have hrest : 0 ≤ sumFin (fun i => f i.succ) :=
      sumFin_nonneg (fun i => f i.succ) (fun i => hf i.succ)
    omega

private theorem sumFin_eq_zero_of_nonneg :
    ∀ {r : Nat} (f : Fin r → Int), (∀ i, 0 ≤ f i) → sumFin f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, f, hf, hsum, i => by
    simp only [sumFin] at hsum
    have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ _⟩ := hf ⟨0, Nat.zero_lt_succ _⟩
    have hrest : 0 ≤ sumFin (fun j => f j.succ) :=
      sumFin_nonneg (fun j => f j.succ) (fun j => hf j.succ)
    have hf0 : f ⟨0, Nat.zero_lt_succ _⟩ = 0 := by omega
    have hrest0 : sumFin (fun j => f j.succ) = 0 := by omega
    refine Fin.cases ?_ ?_ i
    · exact hf0
    · intro j
      exact sumFin_eq_zero_of_nonneg (fun k => f k.succ) (fun k => hf k.succ) hrest0 j

private theorem sumFin_mul_left (c : Int) :
    ∀ {r : Nat} (f : Fin r → Int), sumFin (fun i => c * f i) = c * sumFin f
  | 0, _ => by simp [sumFin]
  | _ + 1, f => by
    simp only [sumFin]
    rw [sumFin_mul_left c (fun i => f i.succ), Int.mul_add]

private theorem sq_diff_expand (w₀ v₀ a b : Int) :
    (w₀ * a - v₀ * b) * (w₀ * a - v₀ * b) =
    w₀ * w₀ * (a * a) - 2 * v₀ * w₀ * (a * b) + v₀ * v₀ * (b * b) := by
  have h1 : (w₀ * a - v₀ * b) * (w₀ * a - v₀ * b) =
      (w₀ * a) * (w₀ * a) - (w₀ * a) * (v₀ * b) - (v₀ * b) * (w₀ * a) + (v₀ * b) * (v₀ * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (w₀ * a) * (w₀ * a) = w₀ * w₀ * (a * a) := by
    rw [Int.mul_assoc, Int.mul_left_comm a w₀ a, ← Int.mul_assoc]
  have h3 : (v₀ * b) * (v₀ * b) = v₀ * v₀ * (b * b) := by
    rw [Int.mul_assoc, Int.mul_left_comm b v₀ b, ← Int.mul_assoc]
  have h4 : (w₀ * a) * (v₀ * b) = v₀ * w₀ * (a * b) := by
    rw [Int.mul_assoc, Int.mul_left_comm a v₀ b, ← Int.mul_assoc, Int.mul_comm w₀ v₀]
  have h5 : (v₀ * b) * (w₀ * a) = v₀ * w₀ * (a * b) := by
    rw [Int.mul_comm (v₀ * b) (w₀ * a), h4]
  have h6 : 2 * v₀ * w₀ * (a * b) = v₀ * w₀ * (a * b) + v₀ * w₀ * (a * b) := by
    have : 2 * v₀ = v₀ + v₀ := by omega
    rw [this, Int.add_mul, Int.add_mul]
  rw [h1, h2, h3, h4, h5, h6]
  omega

private theorem lagrange_identity (v₀ w₀ : Int) :
    ∀ {r : Nat} (v w : Fin r → Int),
      sumFin (fun i => (w₀ * v i - v₀ * w i) * (w₀ * v i - v₀ * w i)) =
      w₀ * w₀ * sumFin (fun i => v i * v i) -
      2 * v₀ * w₀ * sumFin (fun i => v i * w i) +
      v₀ * v₀ * sumFin (fun i => w i * w i)
  | 0, _, _ => by simp [sumFin]
  | _ + 1, v, w => by
    simp only [sumFin]
    rw [lagrange_identity v₀ w₀ (fun i => v i.succ) (fun i => w i.succ),
        sq_diff_expand, Int.mul_add, Int.mul_add, Int.mul_add]
    omega

private theorem lorentzDot_smul_left (r : Nat) (c : Int) (u v : VecLorentz r) :
    lorentzDot r (lSmul c u) v = c * lorentzDot r u v := by
  simp only [lorentzDot, lSmul]
  have h : sumFin (fun i => c * u.2 i * v.2 i) = c * sumFin (fun i => u.2 i * v.2 i) := by
    have hfun : (fun i => c * u.2 i * v.2 i) = (fun i => c * (u.2 i * v.2 i)) := by
      funext i; exact Int.mul_assoc c (u.2 i) (v.2 i)
    rw [hfun, sumFin_mul_left]
  rw [h, Int.mul_sub, Int.mul_assoc]

private theorem isotropic_head_ne_zero (r : Nat) (F : VecLorentz r)
    (hne : F ≠ lZero r) (hiso : lorentzDot r F F = 0) : F.1 ≠ 0 := by
  intro h0
  simp only [lorentzDot, h0, Int.zero_mul, Int.zero_sub] at hiso
  have hsum : sumFin (fun i => F.2 i * F.2 i) = 0 := by omega
  have hall := sumFin_eq_zero_of_nonneg (fun i => F.2 i * F.2 i) (fun i => sq_nonneg_int (F.2 i)) hsum
  apply hne
  rcases F with ⟨f0, fv⟩
  simp only at h0 hall
  apply Prod.ext
  · exact h0
  · funext i
    have hi : fv i * fv i = 0 := hall i
    rcases Int.mul_eq_zero.mp hi with h | h <;> exact h

private theorem lorentz_kappa1_uniqueness (r : Nat) (K F F' : VecLorentz r) (m n : Int)
    (hm : 0 < m) (hn : 0 < n) (hKF : lSmul m K = lSmul n F)
    (hFne : F ≠ lZero r) (hF'ne : F' ≠ lZero r)
    (hFiso : lorentzDot r F F = 0) (hF'iso : lorentzDot r F' F' = 0)
    (hKF' : lorentzDot r K F' = 0) :
    lorentzDot r F F' = 0 ∧ 0 < K.1 * F.1 ∧ F.1 ≠ 0 ∧ F'.1 ≠ 0 ∧ lSmul F'.1 F = lSmul F.1 F' := by
  have hdot : lorentzDot r F F' = 0 := by
    have h1 : lorentzDot r (lSmul m K) F' = lorentzDot r (lSmul n F) F' := by rw [hKF]
    rw [lorentzDot_smul_left, lorentzDot_smul_left, hKF', Int.mul_zero] at h1
    rcases Int.mul_eq_zero.mp h1.symm with hn0 | h0
    · omega
    · exact h0
  have hF0 : F.1 ≠ 0 := isotropic_head_ne_zero r F hFne hFiso
  have hF'0 : F'.1 ≠ 0 := isotropic_head_ne_zero r F' hF'ne hF'iso
  have hsumF : sumFin (fun i => F.2 i * F.2 i) = F.1 * F.1 := by
    simp only [lorentzDot] at hFiso; omega
  have hsumF' : sumFin (fun i => F'.2 i * F'.2 i) = F'.1 * F'.1 := by
    simp only [lorentzDot] at hF'iso; omega
  have hsumFF' : sumFin (fun i => F.2 i * F'.2 i) = F.1 * F'.1 := by
    simp only [lorentzDot] at hdot; omega
  have hlag := lagrange_identity F.1 F'.1 F.2 F'.2
  rw [hsumF, hsumF', hsumFF'] at hlag
  have hzero : sumFin (fun i => (F'.1 * F.2 i - F.1 * F'.2 i) * (F'.1 * F.2 i - F.1 * F'.2 i)) = 0 := by
    rw [hlag]
    have ha : F'.1 * F'.1 * (F.1 * F.1) = F.1 * F'.1 * (F.1 * F'.1) := by
      rw [Int.mul_assoc, Int.mul_left_comm F'.1 F.1 F.1, ← Int.mul_assoc,
          Int.mul_comm F'.1 F.1, Int.mul_assoc, Int.mul_comm F.1 F'.1]
    have hb : F.1 * F.1 * (F'.1 * F'.1) = F.1 * F'.1 * (F.1 * F'.1) := by
      rw [Int.mul_assoc, Int.mul_left_comm F.1 F'.1 F'.1, ← Int.mul_assoc]
    have hc : 2 * F.1 * F'.1 * (F.1 * F'.1) =
        F.1 * F'.1 * (F.1 * F'.1) + F.1 * F'.1 * (F.1 * F'.1) := by
      have : 2 * F.1 = F.1 + F.1 := by omega
      rw [this, Int.add_mul, Int.add_mul]
    rw [ha, hb, hc]
    omega
  have hcoords := sumFin_eq_zero_of_nonneg
    (fun i => (F'.1 * F.2 i - F.1 * F'.2 i) * (F'.1 * F.2 i - F.1 * F'.2 i))
    (fun i => sq_nonneg_int _) hzero
  have hKF0 : 0 < K.1 * F.1 := by
    have h1 : m * K.1 = n * F.1 := congrArg Prod.fst hKF
    have h2 : m * (K.1 * F.1) = n * (F.1 * F.1) := by
      rw [← Int.mul_assoc, h1, Int.mul_assoc]
    have hFsq : 0 < F.1 * F.1 := by
      have hge := sq_nonneg_int F.1
      have hne0 : F.1 * F.1 ≠ 0 := by
        intro h0; rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hF0 h
      omega
    have hpos : 0 < m * (K.1 * F.1) := by
      rw [h2]
      exact Int.mul_pos hn hFsq
    rcases Int.lt_trichotomy 0 (K.1 * F.1) with h | h | h
    · exact h
    · rw [← h, Int.mul_zero] at hpos; omega
    · have hle : m * (K.1 * F.1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  refine ⟨hdot, hKF0, hF0, hF'0, ?_⟩
  simp only [lSmul]
  apply Prod.ext
  · exact Int.mul_comm F'.1 F.1
  · funext i
    dsimp only
    have hi := hcoords i
    rcases Int.mul_eq_zero.mp hi with h | h <;> omega

/-! ### Part 2: Kodaira singular fiber dichotomy & canonical bundle threshold -/

private theorem kodaira_dichotomy (f : KodairaFiber) :
    isSemistable f ↔ ¬ isAdditive f := by
  cases f <;> simp [isSemistable, isAdditive]

private theorem kodaira_euler_pos (f : KodairaFiber) (hne : f ≠ .I 0) :
    1 ≤ fiberEuler f := by
  cases f with
  | I n =>
    simp only [fiberEuler]
    cases n with
    | zero => exact False.elim (hne rfl)
    | succ k => omega
  | II => simp [fiberEuler]
  | III => simp [fiberEuler]
  | IV => simp [fiberEuler]
  | Istar n => simp [fiberEuler]
  | IVstar => simp [fiberEuler]
  | IIIstar => simp [fiberEuler]
  | IIstar => simp [fiberEuler]

private theorem prodList_pos :
    ∀ (ms : List Nat), ValidMults ms → 1 ≤ prodList ms
  | [], _ => by simp [prodList]
  | m :: ms, ⟨hm, hms⟩ => by
    simp only [prodList]
    have hrest := prodList_pos ms hms
    have h1 : (1 : Int) ≤ (m : Int) := by omega
    have h2 : (1 : Int) * 1 ≤ (m : Int) * prodList ms :=
      Int.mul_le_mul h1 hrest (by omega) (by omega)
    omega

private theorem multContrib_nonneg :
    ∀ (ms : List Nat), ValidMults ms → 0 ≤ multContrib ms
  | [], _ => by simp [multContrib]
  | m :: ms, ⟨hm, hms⟩ => by
    simp only [multContrib]
    have hp := prodList_pos ms hms
    have hr := multContrib_nonneg ms hms
    have h1 : 0 ≤ ((m : Int) - 1) * prodList ms := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (m : Int) * multContrib ms := Int.mul_nonneg (by omega) hr
    omega

private theorem multContrib_pos_iff :
    ∀ (ms : List Nat), ValidMults ms → (0 < multContrib ms ↔ ms ≠ [])
  | [], _ => by simp [multContrib]
  | m :: ms, ⟨hm, hms⟩ => by
    constructor
    · intro _; exact List.cons_ne_nil m ms
    · intro _
      simp only [multContrib]
      have hp := prodList_pos ms hms
      have hr := multContrib_nonneg ms hms
      have h1 : (1 : Int) * 1 ≤ ((m : Int) - 1) * prodList ms :=
        Int.mul_le_mul (by omega) hp (by omega) (by omega)
      have h2 : 0 ≤ (m : Int) * multContrib ms := Int.mul_nonneg (by omega) hr
      omega

private theorem kodaira_ge2 (gC chi : Nat) (mults : List Nat)
    (hm : ValidMults mults) (hg : 2 ≤ gC) : 0 < kodairaCanonNum gC chi mults := by
  simp only [kodairaCanonNum]
  have hp := prodList_pos mults hm
  have hc := multContrib_nonneg mults hm
  have h1 : (1 : Int) * 1 ≤ (2 * (gC : Int) - 2 + (chi : Int)) * prodList mults :=
    Int.mul_le_mul (by omega) hp (by omega) (by omega)
  omega

private theorem kodaira_g1 (chi : Nat) (mults : List Nat) (hm : ValidMults mults) :
    0 < kodairaCanonNum 1 chi mults ↔ 1 ≤ chi ∨ mults ≠ [] := by
  simp only [kodairaCanonNum]
  have hp := prodList_pos mults hm
  have hc := multContrib_nonneg mults hm
  have hpos := multContrib_pos_iff mults hm
  have hcoef : 2 * ((1 : Nat) : Int) - 2 + (chi : Int) = (chi : Int) := by omega
  rw [hcoef]
  cases chi with
  | zero =>
    simp only [Int.ofNat_zero, Int.zero_mul, Int.zero_add, hpos]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · omega
      · exact h
  | succ k =>
    constructor
    · intro _; exact Or.inl (by omega)
    · intro _
      have h1 : (1 : Int) * 1 ≤ ((k + 1 : Nat) : Int) * prodList mults :=
        Int.mul_le_mul (by omega) hp (by omega) (by omega)
      omega

private theorem kodaira_g0_chi_ge3 (chi : Nat) (mults : List Nat)
    (hm : ValidMults mults) (hchi : 3 ≤ chi) : 0 < kodairaCanonNum 0 chi mults := by
  simp only [kodairaCanonNum]
  have hp := prodList_pos mults hm
  have hc := multContrib_nonneg mults hm
  have h1 : (1 : Int) * 1 ≤ (2 * ((0 : Nat) : Int) - 2 + (chi : Int)) * prodList mults :=
    Int.mul_le_mul (by omega) hp (by omega) (by omega)
  omega

private theorem kodaira_g0_chi2 (mults : List Nat) (hm : ValidMults mults) :
    0 < kodairaCanonNum 0 2 mults ↔ mults ≠ [] := by
  simp only [kodairaCanonNum]
  have hcoef : 2 * ((0 : Nat) : Int) - 2 + ((2 : Nat) : Int) = 0 := by omega
  rw [hcoef, Int.zero_mul, Int.zero_add]
  exact multContrib_pos_iff mults hm

private theorem kodaira_g0_chi1_two (m₁ m₂ : Nat) (h1 : 2 ≤ m₁) (h2 : 2 ≤ m₂) :
    0 < kodairaCanonNum 0 1 [m₁, m₂] ↔ ¬ (m₁ = 2 ∧ m₂ = 2) := by
  simp only [kodairaCanonNum, prodList, multContrib]
  have hsimp :
      (2 * ((0 : Nat) : Int) - 2 + ((1 : Nat) : Int)) * ((m₁ : Int) * ((m₂ : Int) * 1)) +
      (((m₁ : Int) - 1) * ((m₂ : Int) * 1) + (m₁ : Int) * (((m₂ : Int) - 1) * 1 + (m₂ : Int) * 0)) =
      ((m₁ : Int) - 1) * ((m₂ : Int) - 1) - 1 := by
    rw [Int.mul_one, Int.mul_one, Int.mul_zero, Int.add_zero,
        Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
    have hneg : (2 * ((0 : Nat) : Int) - 2 + ((1 : Nat) : Int)) = -1 := by omega
    rw [hneg, Int.neg_mul, Int.one_mul]
    omega
  rw [hsimp]
  constructor
  · intro hpos ⟨hm1, hm2⟩
    subst hm1; subst hm2
    omega
  · intro hne
    have hcase : 3 ≤ m₁ ∨ 3 ≤ m₂ := by omega
    rcases hcase with h1' | h2'
    · have hm : (2 : Int) * 1 ≤ ((m₁ : Int) - 1) * ((m₂ : Int) - 1) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    · have hm : (1 : Int) * 2 ≤ ((m₁ : Int) - 1) * ((m₂ : Int) - 1) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega

/-! ### Part 3: Sharpness at `κ(E) = 0` (K3 surfaces over `ℙ¹`) -/

private theorem k3_lattice_nonunique :
    ∃ F₁ F₂ : VecLorentz 2,
      lorentzDot 2 F₁ F₁ = 0 ∧ lorentzDot 2 F₂ F₂ = 0 ∧
      lorentzDot 2 (lZero 2) F₁ = 0 ∧ lorentzDot 2 (lZero 2) F₂ = 0 ∧
      lorentzDot 2 F₁ F₂ = 1 := by
  refine ⟨(1, fun i => if i.val = 0 then 1 else 0),
          (1, fun i => if i.val = 0 then 0 else 1), ?_⟩
  decide

private theorem k3_euler_configs :
    kodairaCanonNum 0 2 [] = 0 ∧
    totalEuler [.I 12, .I 6, .I 4, .I 2] = 24 ∧
    (∀ f, f ∈ [.I 12, .I 6, .I 4, .I 2] → isSemistable f) ∧
    totalEuler [.IIstar, .IIstar, .IV] = 24 ∧
    (∀ f, f ∈ [.IIstar, .IIstar, .IV] → isAdditive f) := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> trivial
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> trivial

private theorem k3_poly_elim_c (u v : Int) :
    24 * (u * u * u * (u - 1)) =
    24 * k3Poly u v - 15 * v * k3PolyDv u v + 3 * v * v * k3PolyDvv u v := by
  simp only [k3Poly, k3PolyDv, k3PolyDvv]
  let a := u * u * u * u + 1
  let d := u * u * u * u + 2
  let c := u * u * u * (u - 1)
  change 24 * c =
    24 * (a * (v * v * v * v) + d * (v * v) + c) -
    15 * v * (4 * a * (v * v * v) + 2 * d * v) +
    3 * v * v * (12 * a * (v * v) + 2 * d)
  have h1 : 24 * (a * (v * v * v * v) + d * (v * v) + c) =
      24 * (a * (v * v * v * v)) + 24 * (d * (v * v)) + 24 * c := by
    rw [Int.mul_add, Int.mul_add]
  have h2 : 15 * v * (4 * a * (v * v * v) + 2 * d * v) =
      60 * (a * (v * v * v * v)) + 30 * (d * (v * v)) := by
    rw [Int.mul_add]
    have ha : 15 * v * (4 * a * (v * v * v)) = 60 * (a * (v * v * v * v)) := by
      have hvv : v * (v * v * v) = v * v * v * v := by simp only [Int.mul_assoc]
      calc 15 * v * (4 * a * (v * v * v))
          = (15 * 4) * (a * (v * (v * v * v))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 60 * (a * (v * v * v * v)) := by rw [hvv]; rfl
    have hd : 15 * v * (2 * d * v) = 30 * (d * (v * v)) := by
      calc 15 * v * (2 * d * v)
          = (15 * 2) * (d * (v * v)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 30 * (d * (v * v)) := rfl
    rw [ha, hd]
  have h3 : 3 * v * v * (12 * a * (v * v) + 2 * d) =
      36 * (a * (v * v * v * v)) + 6 * (d * (v * v)) := by
    rw [Int.mul_add]
    have ha : 3 * v * v * (12 * a * (v * v)) = 36 * (a * (v * v * v * v)) := by
      have hvv : v * (v * (v * v)) = v * v * v * v := by simp only [Int.mul_assoc]
      calc 3 * v * v * (12 * a * (v * v))
          = (3 * 12) * (a * (v * (v * (v * v)))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 36 * (a * (v * v * v * v)) := by rw [hvv]; rfl
    have hd : 3 * v * v * (2 * d) = 6 * (d * (v * v)) := by
      calc 3 * v * v * (2 * d)
          = (3 * 2) * (d * (v * v)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 6 * (d * (v * v)) := rfl
    rw [ha, hd]
  rw [h1, h2, h3]
  omega

private theorem k3_poly_elim_d (u v : Int) :
    4 * ((u * u * u * u + 2) * (u * u * u * u + 2)) =
    -18 * (u * u * u * u + 1) * v * k3PolyDv u v +
    (2 * (u * u * u * u + 2) + 6 * (u * u * u * u + 1) * v * v) * k3PolyDvv u v := by
  simp only [k3PolyDv, k3PolyDvv]
  generalize u * u * u * u + 1 = a
  generalize u * u * u * u + 2 = d
  have h1 : -18 * a * v * (4 * a * (v * v * v) + 2 * d * v) =
      -72 * (a * a * (v * v * v * v)) + -36 * (a * d * (v * v)) := by
    rw [Int.mul_add]
    have ha : -18 * a * v * (4 * a * (v * v * v)) = -72 * (a * a * (v * v * v * v)) := by
      calc -18 * a * v * (4 * a * (v * v * v))
          = (-18 * 4) * (a * a * (v * v * v * v)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = -72 * (a * a * (v * v * v * v)) := rfl
    have hd : -18 * a * v * (2 * d * v) = -36 * (a * d * (v * v)) := by
      calc -18 * a * v * (2 * d * v)
          = (-18 * 2) * (a * d * (v * v)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = -36 * (a * d * (v * v)) := rfl
    rw [ha, hd]
  have h2 : (2 * d + 6 * a * v * v) * (12 * a * (v * v) + 2 * d) =
      24 * (a * d * (v * v)) + 4 * (d * d) +
      72 * (a * a * (v * v * v * v)) + 12 * (a * d * (v * v)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h2a : 2 * d * (12 * a * (v * v)) = 24 * (a * d * (v * v)) := by
      calc 2 * d * (12 * a * (v * v))
          = (2 * 12) * (a * d * (v * v)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 24 * (a * d * (v * v)) := rfl
    have h2b : 2 * d * (2 * d) = 4 * (d * d) := by
      calc 2 * d * (2 * d)
          = (2 * 2) * (d * d) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 4 * (d * d) := rfl
    have h2c : 6 * a * v * v * (12 * a * (v * v)) = 72 * (a * a * (v * v * v * v)) := by
      calc 6 * a * v * v * (12 * a * (v * v))
          = (6 * 12) * (a * a * (v * v * v * v)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 72 * (a * a * (v * v * v * v)) := rfl
    have h2d : 6 * a * v * v * (2 * d) = 12 * (a * d * (v * v)) := by
      calc 6 * a * v * v * (2 * d)
          = (6 * 2) * (a * d * (v * v)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 12 * (a * d * (v * v)) := rfl
    rw [h2a, h2b, h2c, h2d]
    omega
  rw [h1, h2]
  omega

private theorem k3_cd_bezout (u : Int) :
    (u * u * u + u * u + u - 2) * (u * u * u * (u - 1)) +
    (3 - u * u * u) * (u * u * u * u + 2) = 6 := by
  have h1 : (u * u * u + u * u + u - 2) * (u - 1) = u * u * u * u - 3 * u + 2 := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.add_mul, Int.add_mul]
    have h2u : 2 * u = u + u := by omega
    have h3u : 3 * u = u + u + u := by omega
    rw [h2u, h3u]
    omega
  have h2 : (u * u * u + u * u + u - 2) * (u * u * u * (u - 1)) =
      u * u * u * (u * u * u * u - 3 * u + 2) := by
    rw [← h1]
    simp only [Int.mul_assoc, Int.mul_comm]
  rw [h2, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add]
  have h3a : u * u * u * (u * u * u * u) = u * u * u * (u * u * u * u) := rfl
  have h3b : u * u * u * (3 * u) = 3 * (u * u * u * u) := by
    simp only [Int.mul_assoc, Int.mul_comm]
  have h3c : u * u * u * 2 = 2 * (u * u * u) := Int.mul_comm _ 2
  rw [h3b, h3c]
  omega

private theorem k3_no_triple_v_root (u v : Int) :
    ¬ (k3Poly u v = 0 ∧ k3PolyDv u v = 0 ∧ k3PolyDvv u v = 0) := by
  rintro ⟨h0, h1, h2⟩
  have hc := k3_poly_elim_c u v
  rw [h0, h1, h2, Int.mul_zero, Int.mul_zero, Int.mul_zero] at hc
  have hc0 : u * u * u * (u - 1) = 0 := by omega
  have hd := k3_poly_elim_d u v
  rw [h1, h2, Int.mul_zero, Int.mul_zero] at hd
  have hd2 : (u * u * u * u + 2) * (u * u * u * u + 2) = 0 := by omega
  have hd0 : u * u * u * u + 2 = 0 := by
    rcases Int.mul_eq_zero.mp hd2 with h | h <;> exact h
  have hbez := k3_cd_bezout u
  rw [hc0, hd0, Int.mul_zero, Int.mul_zero] at hbez
  omega

private theorem k3_inf_fiber_bezout (v : Int) :
    (6 - 4 * v * v) * k3InfFiber v + (v * v * v - v) * k3InfFiberDv v = 6 := by
  simp only [k3InfFiber, k3InfFiberDv]
  rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add]
  have h1 : 4 * v * v * (v * v * v * v) = 4 * (v * v * v * v * v * v) := by
    simp only [Int.mul_assoc]
  have h2 : 4 * v * v * (v * v) = 4 * (v * v * v * v) := by
    simp only [Int.mul_assoc]
  have h3 : 4 * v * v * 1 = 4 * (v * v) := by
    rw [Int.mul_one, Int.mul_assoc]
  have h4 : v * v * v * (4 * v * v * v) = 4 * (v * v * v * v * v * v) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h5 : v * v * v * (2 * v) = 2 * (v * v * v * v) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h6 : v * (4 * v * v * v) = 4 * (v * v * v * v) := by
    simp only [Int.mul_assoc, Int.mul_comm]
  have h7 : v * (2 * v) = 2 * (v * v) := by
    simp only [Int.mul_assoc, Int.mul_comm]
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

end OMA.S_mo_165567

theorem OMA.solution : type_of% @OMA.S_mo_165567.main := by
  refine ⟨OMA.S_mo_165567.lorentz_kappa1_uniqueness, ?_, ?_⟩
  · exact ⟨OMA.S_mo_165567.kodaira_dichotomy,
      OMA.S_mo_165567.kodaira_euler_pos,
      OMA.S_mo_165567.kodaira_ge2,
      OMA.S_mo_165567.kodaira_g1,
      OMA.S_mo_165567.kodaira_g0_chi_ge3,
      OMA.S_mo_165567.kodaira_g0_chi2,
      OMA.S_mo_165567.kodaira_g0_chi1_two⟩
  · exact ⟨OMA.S_mo_165567.k3_lattice_nonunique,
      OMA.S_mo_165567.k3_euler_configs,
      ⟨OMA.S_mo_165567.k3_no_triple_v_root,
        OMA.S_mo_165567.k3_inf_fiber_bezout,
        ⟨rfl, rfl, rfl, rfl⟩⟩⟩
