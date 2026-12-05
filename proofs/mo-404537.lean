import OMAStatements.S_mo_404537
import Mathlib

/-!
# Diagonal Quotient Order in Split Type A

For `n > 0` and a finite field `F`, the index of `(ProjectiveSpecialLinearGroup.toPGL).range`
inside `ProjGenLinGroup (Fin n) F` equals `Nat.gcd n (Fintype.card F - 1)`. Lifting along the
quotient map `GL (Fin n) F →* ProjGenLinGroup (Fin n) F` and pushing forward along the surjective
determinant map `GL (Fin n) F →* Fˣ` reduces the index to that of the `n`-th power subgroup of
the cyclic group `Fˣ` of order `Fintype.card F - 1`.
-/

namespace OMA.P_mo_404537

open Matrix

private def scalarGL {n : ℕ} {F : Type*} [Field F] (c : Fˣ) : GL (Fin n) F :=
  ⟨(c : F) • (1 : Matrix (Fin n) (Fin n) F), ((c⁻¹ : Fˣ) : F) • (1 : Matrix (Fin n) (Fin n) F),
    by simp [smul_smul],
    by simp [smul_smul]⟩

private lemma scalarGL_mem_center {n : ℕ} {F : Type*} [Field F] (c : Fˣ) :
    scalarGL (n := n) c ∈ Subgroup.center (GL (Fin n) F) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext i j
  change (g.1 * ((c : F) • (1 : Matrix (Fin n) (Fin n) F))) i j =
    (((c : F) • (1 : Matrix (Fin n) (Fin n) F)) * g.1) i j
  simp [Matrix.mul_smul, Matrix.smul_mul]

private lemma scalarGL_det {n : ℕ} {F : Type*} [Field F] (c : Fˣ) :
    GeneralLinearGroup.det (scalarGL (n := n) c) = c ^ n := by
  apply Units.ext
  change (((c : F) • (1 : Matrix (Fin n) (Fin n) F)).det) = ((c ^ n : Fˣ) : F)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Units.val_pow_eq_pow_val]

private lemma center_det_mem_pow {n : ℕ} {F : Type*} [Field F] (hn : 0 < n)
    {z : GL (Fin n) F} (hz : z ∈ Subgroup.center (GL (Fin n) F)) :
    ∃ c : Fˣ, GeneralLinearGroup.det z = c ^ n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsingle_comm : ∀ (i j : Fin n), i ≠ j →
      Matrix.single i j (1 : F) * z.1 = z.1 * Matrix.single i j (1 : F) := by
    intro i j hij
    have hsq : Matrix.single i j (1 : F) * Matrix.single i j (1 : F) = 0 := by
      ext a b
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs with h1 h2 <;> simp_all [hij]
    let tr : GL (Fin n) F :=
      ⟨1 + Matrix.single i j (1 : F), 1 - Matrix.single i j (1 : F),
        by calc (1 + Matrix.single i j (1 : F)) * (1 - Matrix.single i j (1 : F))
            = 1 - Matrix.single i j 1 * Matrix.single i j 1 := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero],
        by calc (1 - Matrix.single i j (1 : F)) * (1 + Matrix.single i j (1 : F))
            = 1 - Matrix.single i j 1 * Matrix.single i j 1 := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero]⟩
    have hcomm := congr_arg Units.val (hz.comm tr).symm
    change tr.1 * z.1 = z.1 * tr.1 at hcomm
    dsimp only [tr] at hcomm
    rw [add_mul, mul_add, one_mul, mul_one] at hcomm
    exact add_left_cancel hcomm
  have hz_off : ∀ j k : Fin n, j ≠ k → z.1 j k = 0 := by
    intro j k hjk
    have h := congr_arg (fun M : Matrix (Fin n) (Fin n) F => M k k) (hsingle_comm k j hjk.symm)
    simpa [Matrix.mul_apply, Matrix.single, hjk] using h
  have hz_diag : ∀ j : Fin n, z.1 j j = z.1 i₀ i₀ := by
    intro j
    by_cases hj : j = i₀
    · rw [hj]
    · have h := congr_arg (fun M : Matrix (Fin n) (Fin n) F => M i₀ j) (hsingle_comm i₀ j (Ne.symm hj))
      simpa [Matrix.mul_apply, Matrix.single] using h
  have hc0 : z.1 i₀ i₀ ≠ 0 := by
    intro h0
    have hinv := congr_arg (fun M : Matrix (Fin n) (Fin n) F => M i₀ i₀) z.mul_inv
    change (z.1 * (z⁻¹).1) i₀ i₀ = (1 : Matrix (Fin n) (Fin n) F) i₀ i₀ at hinv
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hinv
    have hsum : ∑ r : Fin n, z.1 i₀ r * (z⁻¹).1 r i₀ = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : r = i₀
      · subst hr; simp [h0]
      · simp [hz_off i₀ r (Ne.symm hr)]
    rw [hsum] at hinv
    exact zero_ne_one hinv
  let c : Fˣ := Units.mk0 (z.1 i₀ i₀) hc0
  refine ⟨c, ?_⟩
  have hz_eq : z.1 = (c : F) • (1 : Matrix (Fin n) (Fin n) F) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [c, hz_diag i]
    · simp [hz_off i j hij, hij]
  apply Units.ext
  change z.1.det = ((c ^ n : Fˣ) : F)
  rw [hz_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Units.val_pow_eq_pow_val]

private lemma det_surjective {n : ℕ} {F : Type*} [Field F] (hn : 0 < n) :
    Function.Surjective (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) := by
  intro d
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → Fˣ := fun i => if i = i₀ then d else 1
  let g : GL (Fin n) F :=
    ⟨Matrix.diagonal (fun i => (u i : F)), Matrix.diagonal (fun i => ((u i)⁻¹ : F)),
      by simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_one],
      by simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_one]⟩
  refine ⟨g, ?_⟩
  apply Units.ext
  change (Matrix.diagonal (fun i => (u i : F))).det = (d : F)
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single i₀]
  · simp [u]
  · intro b _ hb
    simp [u, hb]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

end OMA.P_mo_404537

/-- Proves `OMA.S_mo_404537.main` by matching the pullback of `(toPGL).range` in `GL (Fin n) F`
with the preimage under `det` of `n`-th powers in `Fˣ`, then computing its index via `orderOf_pow`. -/
theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  letI := Classical.decEq F
  let q : GL (Fin n) F →* Matrix.ProjGenLinGroup (Fin n) F :=
    QuotientGroup.mk' (Subgroup.center (GL (Fin n) F))
  let K : Subgroup (Matrix.ProjGenLinGroup (Fin n) F) :=
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range
  let P : Subgroup Fˣ := (powMonoidHom n : Fˣ →* Fˣ).range
  have hcomap : K.comap q = P.comap Matrix.GeneralLinearGroup.det := by
    ext g
    simp only [Subgroup.mem_comap, K, P, MonoidHom.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨A, rfl⟩ := Quotient.exists_rep x
      have hA : Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk A) =
          q (Matrix.SpecialLinearGroup.toGL A) := rfl
      rw [hA] at hx
      have hmem : (Matrix.SpecialLinearGroup.toGL A)⁻¹ * g ∈ Subgroup.center (GL (Fin n) F) :=
        QuotientGroup.eq.mp hx
      obtain ⟨c, hc⟩ := OMA.P_mo_404537.center_det_mem_pow hn hmem
      have hdetA : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A) = 1 := by
        apply Units.ext
        exact Matrix.SpecialLinearGroup.det_coe A
      rw [map_mul, map_inv, hdetA, inv_one, one_mul] at hc
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩
      let B : GL (Fin n) F := OMA.P_mo_404537.scalarGL c⁻¹ * g
      have hBdet : B.1.det = 1 := by
        have hBd : Matrix.GeneralLinearGroup.det B = 1 := by
          dsimp only [B]
          rw [map_mul, OMA.P_mo_404537.scalarGL_det, ← hc, powMonoidHom_apply, inv_pow,
            inv_mul_cancel]
        exact congr_arg Units.val hBd
      let A : Matrix.SpecialLinearGroup (Fin n) F := ⟨B.1, hBdet⟩
      have hAg : Matrix.SpecialLinearGroup.toGL A = B := Units.ext rfl
      have hq1 : q (OMA.P_mo_404537.scalarGL c⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (OMA.P_mo_404537.scalarGL_mem_center c⁻¹)
      have hq : q (Matrix.SpecialLinearGroup.toGL A) = q g := by
        rw [hAg]
        dsimp only [B]
        rw [map_mul, hq1, one_mul]
      refine ⟨QuotientGroup.mk A, ?_⟩
      change q (Matrix.SpecialLinearGroup.toGL A) = q g
      exact hq
  have hidx1 : K.index = (K.comap q).index :=
    (Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective _)).symm
  have hidx2 : (P.comap Matrix.GeneralLinearGroup.det).index = P.index :=
    Subgroup.index_comap_of_surjective P (OMA.P_mo_404537.det_surjective hn)
  rw [hidx1, hcomap, hidx2]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hP_eq : P = Subgroup.zpowers (u ^ n) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨k, rfl⟩ := hu x
      refine ⟨k, ?_⟩
      change (u ^ n) ^ k = (u ^ k) ^ n
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    · rw [Subgroup.zpowers_le]
      exact ⟨u, rfl⟩
  rw [hP_eq]
  have hord : orderOf u = Fintype.card F - 1 := by
    have hz : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun x _ => hu x
    calc orderOf u = Nat.card (Subgroup.zpowers u) := (Nat.card_zpowers u).symm
      _ = Nat.card (⊤ : Subgroup Fˣ) := by rw [hz]
      _ = Nat.card Fˣ := Nat.card_congr Subgroup.topEquiv.toEquiv
      _ = Fintype.card Fˣ := Nat.card_eq_fintype_card
      _ = Fintype.card F - 1 := Fintype.card_units F
  have hcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hlag := Subgroup.index_mul_card (Subgroup.zpowers (u ^ n))
  rw [Nat.card_zpowers, orderOf_pow, hord, hcard] at hlag
  set m : ℕ := Fintype.card F - 1
  have hm_pos : 0 < m := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have hdiv_pos : 0 < m / m.gcd n :=
    Nat.div_pos (Nat.gcd_le_left n hm_pos) (Nat.gcd_pos_of_pos_left n hm_pos)
  have hmul : m.gcd n * (m / m.gcd n) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  exact (Nat.mul_right_cancel hdiv_pos (hlag.trans hmul.symm)).trans (Nat.gcd_comm m n)
