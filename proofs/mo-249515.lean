import OMAStatements.S_mo_249515

open scoped BigOperators

namespace Mo249515Proof

private lemma energy_nonneg {I : Type*} [Fintype I] (f : I → ℝ) :
    0 ≤ OMA.S_mo_249515.energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma abs_pairing_sq_le {I : Type*} [Fintype I] (f g : I → ℝ) :
    |OMA.S_mo_249515.pairing f g| ^ 2 ≤
      OMA.S_mo_249515.energy f * OMA.S_mo_249515.energy g := by
  rw [sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

private lemma pairing_add_left {I : Type*} [Fintype I] (f₁ f₂ g : I → ℝ) :
    OMA.S_mo_249515.pairing (fun i => f₁ i + f₂ i) g =
      OMA.S_mo_249515.pairing f₁ g + OMA.S_mo_249515.pairing f₂ g := by
  unfold OMA.S_mo_249515.pairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma pairing_add_right {I : Type*} [Fintype I] (f g₁ g₂ : I → ℝ) :
    OMA.S_mo_249515.pairing f (fun i => g₁ i + g₂ i) =
      OMA.S_mo_249515.pairing f g₁ + OMA.S_mo_249515.pairing f g₂ := by
  unfold OMA.S_mo_249515.pairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma energy_comp_equiv {I : Type*} [Fintype I] (e : I ≃ I) (f : I → ℝ) :
    OMA.S_mo_249515.energy (f ∘ e) = OMA.S_mo_249515.energy f :=
  Equiv.sum_comp e (fun i => (f i) ^ 2)

private lemma pairing_cloud_symm {V P : Type*} [Fintype V] [Fintype P]
    (B : Matrix P P ℝ) (hBsymm : ∀ i j, B i j = B j i)
    (f g : V × P → ℝ) :
    OMA.S_mo_249515.pairing f (OMA.S_mo_249515.cloud B g) =
      OMA.S_mo_249515.pairing (OMA.S_mo_249515.cloud B f) g := by
  unfold OMA.S_mo_249515.pairing OMA.S_mo_249515.cloud
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc ∑ p : P, f (v, p) * ∑ q : P, B p q * g (v, q)
      = ∑ p : P, ∑ q : P, f (v, p) * (B p q * g (v, q)) := by
          refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    _ = ∑ q : P, ∑ p : P, f (v, p) * (B p q * g (v, q)) := Finset.sum_comm
    _ = ∑ q : P, ∑ p : P, B q p * f (v, p) * g (v, q) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
          rw [hBsymm p q]; ring
    _ = ∑ q : P, (∑ p : P, B q p * f (v, p)) * g (v, q) := by
          refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm

private lemma cloud_add {V P : Type*} [Fintype P] (B : Matrix P P ℝ) (f g : V × P → ℝ) :
    OMA.S_mo_249515.cloud B (fun x => f x + g x) =
      fun x => OMA.S_mo_249515.cloud B f x + OMA.S_mo_249515.cloud B g x := by
  ext x
  unfold OMA.S_mo_249515.cloud
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => by ring

end Mo249515Proof

theorem OMA.solution : type_of% @OMA.S_mo_249515.main := by
  intro V P _ _ hPne r _ B hBsymm _ hBstoch α β hα hβ houter hBnorm f hf0
  let D : ℝ := (Fintype.card P : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let fbar : V → ℝ := fun v => (∑ p : P, f (v, p)) / D
  let fpar : V × P → ℝ := fun x => fbar x.1
  let fperp : V × P → ℝ := fun x => f x - fbar x.1
  have hf_decomp : f = fun x => fpar x + fperp x := by
    ext x; dsimp only [fpar, fperp]; ring
  have hfbar_sum : ∑ v : V, fbar v = 0 := by
    dsimp only [fbar]
    rw [← Finset.sum_div, ← Fintype.sum_prod_type, hf0, zero_div]
  have hfperp_cloud_sum : ∀ v : V, ∑ p : P, fperp (v, p) = 0 := by
    intro v
    dsimp only [fperp, fbar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hD_ne]
    ring
  have henergy_decomp : OMA.S_mo_249515.energy f =
      OMA.S_mo_249515.energy fpar + OMA.S_mo_249515.energy fperp := by
    unfold OMA.S_mo_249515.energy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib]
    have hcross : ∑ p : P, 2 * fbar v * fperp (v, p) = 0 := by
      rw [← Finset.mul_sum, hfperp_cloud_sum v, mul_zero]
    have hexpand : ∑ p : P, (f (v, p)) ^ 2 =
        ∑ p : P, ((fpar (v, p)) ^ 2 + (fperp (v, p)) ^ 2) +
        ∑ p : P, 2 * fbar v * fperp (v, p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [fpar, fperp]
      ring
    rw [hexpand, hcross, add_zero]
  have henergy_fpar : OMA.S_mo_249515.energy fpar = D * OMA.S_mo_249515.energy fbar := by
    unfold OMA.S_mo_249515.energy
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [fpar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
  have hcloud_par : OMA.S_mo_249515.cloud B fpar = fpar := by
    ext ⟨v, p⟩
    unfold OMA.S_mo_249515.cloud
    simp only [fpar]
    rw [← Finset.sum_mul, hBstoch p, one_mul]
  let g : V × P → ℝ := OMA.S_mo_249515.cloud B fperp
  have hcloud_f : OMA.S_mo_249515.cloud B f = fun x => fpar x + g x := by
    rw [hf_decomp, Mo249515Proof.cloud_add, hcloud_par]
  have henergy_g : OMA.S_mo_249515.energy g ≤ β ^ 2 * OMA.S_mo_249515.energy fperp := by
    unfold OMA.S_mo_249515.energy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := hBnorm (fun p => fperp (v, p)) (hfperp_cloud_sum v)
    simpa only [OMA.S_mo_249515.energy, g, OMA.S_mo_249515.cloud, Matrix.mulVec, dotProduct] using hv
  have hwalk_eq : OMA.S_mo_249515.pairing f (OMA.S_mo_249515.walk r B f) =
      OMA.S_mo_249515.pairing fpar (fpar ∘ r) +
      OMA.S_mo_249515.pairing fpar (g ∘ r) +
      OMA.S_mo_249515.pairing g (fpar ∘ r) +
      OMA.S_mo_249515.pairing g (g ∘ r) := by
    unfold OMA.S_mo_249515.walk
    rw [Mo249515Proof.pairing_cloud_symm B hBsymm, hcloud_f]
    have hcomp : (fun x => fpar x + g x) ∘ r = fun x => (fpar ∘ r) x + (g ∘ r) x := rfl
    rw [hcomp, Mo249515Proof.pairing_add_left, Mo249515Proof.pairing_add_right,
      Mo249515Proof.pairing_add_right]
    ring
  have hterm1 : |OMA.S_mo_249515.pairing fpar (fpar ∘ r)| ≤ α * OMA.S_mo_249515.energy fpar := by
    have hpar_outer : OMA.S_mo_249515.pairing fpar (fpar ∘ r) =
        D * OMA.S_mo_249515.pairing fbar (OMA.S_mo_249515.outer r fbar) := by
      unfold OMA.S_mo_249515.pairing OMA.S_mo_249515.outer
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [fpar, Function.comp_apply]
      rw [← Finset.mul_sum]
      field_simp [hD_ne]
      rfl
    rw [hpar_outer, abs_mul, abs_of_pos hD_pos, henergy_fpar]
    have h := houter fbar hfbar_sum
    nlinarith
  have hEpar_nn : 0 ≤ OMA.S_mo_249515.energy fpar := Mo249515Proof.energy_nonneg fpar
  have hEperp_nn : 0 ≤ OMA.S_mo_249515.energy fperp := Mo249515Proof.energy_nonneg fperp
  have hEg_nn : 0 ≤ OMA.S_mo_249515.energy g := Mo249515Proof.energy_nonneg g
  have hterm2 : |OMA.S_mo_249515.pairing fpar (g ∘ r)| ≤ β * OMA.S_mo_249515.energy f / 2 := by
    have hcs := Mo249515Proof.abs_pairing_sq_le fpar (g ∘ r)
    rw [Mo249515Proof.energy_comp_equiv r g] at hcs
    have hsq : |OMA.S_mo_249515.pairing fpar (g ∘ r)| ^ 2 ≤
        (β * OMA.S_mo_249515.energy f / 2) ^ 2 := by
      have h1 : OMA.S_mo_249515.energy fpar * OMA.S_mo_249515.energy g ≤
          OMA.S_mo_249515.energy fpar * (β ^ 2 * OMA.S_mo_249515.energy fperp) :=
        mul_le_mul_of_nonneg_left henergy_g hEpar_nn
      have h2 : OMA.S_mo_249515.energy fpar * (β ^ 2 * OMA.S_mo_249515.energy fperp) ≤
          (β * (OMA.S_mo_249515.energy fpar + OMA.S_mo_249515.energy fperp) / 2) ^ 2 := by
        nlinarith [sq_nonneg (β * (OMA.S_mo_249515.energy fpar - OMA.S_mo_249515.energy fperp))]
      rw [henergy_decomp]
      exact hcs.trans (h1.trans h2)
    have hrhs_nn : 0 ≤ β * OMA.S_mo_249515.energy f / 2 := by
      rw [henergy_decomp]; nlinarith
    nlinarith [abs_nonneg (OMA.S_mo_249515.pairing fpar (g ∘ r))]
  have hterm3 : |OMA.S_mo_249515.pairing g (fpar ∘ r)| ≤ β * OMA.S_mo_249515.energy f / 2 := by
    have hcs := Mo249515Proof.abs_pairing_sq_le g (fpar ∘ r)
    rw [Mo249515Proof.energy_comp_equiv r fpar] at hcs
    have hsq : |OMA.S_mo_249515.pairing g (fpar ∘ r)| ^ 2 ≤
        (β * OMA.S_mo_249515.energy f / 2) ^ 2 := by
      have h1 : OMA.S_mo_249515.energy g * OMA.S_mo_249515.energy fpar ≤
          (β ^ 2 * OMA.S_mo_249515.energy fperp) * OMA.S_mo_249515.energy fpar :=
        mul_le_mul_of_nonneg_right henergy_g hEpar_nn
      have h2 : (β ^ 2 * OMA.S_mo_249515.energy fperp) * OMA.S_mo_249515.energy fpar ≤
          (β * (OMA.S_mo_249515.energy fpar + OMA.S_mo_249515.energy fperp) / 2) ^ 2 := by
        nlinarith [sq_nonneg (β * (OMA.S_mo_249515.energy fpar - OMA.S_mo_249515.energy fperp))]
      rw [henergy_decomp]
      exact hcs.trans (h1.trans h2)
    have hrhs_nn : 0 ≤ β * OMA.S_mo_249515.energy f / 2 := by
      rw [henergy_decomp]; nlinarith
    nlinarith [abs_nonneg (OMA.S_mo_249515.pairing g (fpar ∘ r))]
  have hterm4 : |OMA.S_mo_249515.pairing g (g ∘ r)| ≤ β ^ 2 * OMA.S_mo_249515.energy fperp := by
    have hcs := Mo249515Proof.abs_pairing_sq_le g (g ∘ r)
    rw [Mo249515Proof.energy_comp_equiv r g] at hcs
    have hle_g : |OMA.S_mo_249515.pairing g (g ∘ r)| ≤ OMA.S_mo_249515.energy g := by
      nlinarith [abs_nonneg (OMA.S_mo_249515.pairing g (g ∘ r))]
    exact hle_g.trans henergy_g
  rw [hwalk_eq]
  have habs :
      |OMA.S_mo_249515.pairing fpar (fpar ∘ r) + OMA.S_mo_249515.pairing fpar (g ∘ r) +
        OMA.S_mo_249515.pairing g (fpar ∘ r) + OMA.S_mo_249515.pairing g (g ∘ r)| ≤
      |OMA.S_mo_249515.pairing fpar (fpar ∘ r)| + |OMA.S_mo_249515.pairing fpar (g ∘ r)| +
        |OMA.S_mo_249515.pairing g (fpar ∘ r)| + |OMA.S_mo_249515.pairing g (g ∘ r)| := by
    have t1 := abs_add_le
      (OMA.S_mo_249515.pairing fpar (fpar ∘ r) + OMA.S_mo_249515.pairing fpar (g ∘ r) +
        OMA.S_mo_249515.pairing g (fpar ∘ r))
      (OMA.S_mo_249515.pairing g (g ∘ r))
    have t2 := abs_add_le
      (OMA.S_mo_249515.pairing fpar (fpar ∘ r) + OMA.S_mo_249515.pairing fpar (g ∘ r))
      (OMA.S_mo_249515.pairing g (fpar ∘ r))
    have t3 := abs_add_le
      (OMA.S_mo_249515.pairing fpar (fpar ∘ r))
      (OMA.S_mo_249515.pairing fpar (g ∘ r))
    linarith
  have hfinal : α * OMA.S_mo_249515.energy fpar + β * OMA.S_mo_249515.energy f +
      β ^ 2 * OMA.S_mo_249515.energy fperp ≤ (α + β + β ^ 2) * OMA.S_mo_249515.energy f := by
    rw [henergy_decomp]
    nlinarith [sq_nonneg β]
  linarith
