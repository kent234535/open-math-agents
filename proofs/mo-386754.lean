import OMAStatements.S_mo_386754

open OMA.S_mo_386754 Matrix

namespace OMA.P_mo_386754

/-! ### Part 1: Exact incidence count & double counting over `(ZMod p)^n \ {0}` -/

private theorem hyperplane_card {p n : Nat} [Fact p.Prime]
    (x : Fin n → Int) (k₀ : Fin n) (hx : (x k₀ : ZMod p) ≠ 0) :
    (Finset.univ.filter (fun a : Fin n → ZMod p => modLattice a x)).card = p ^ (n - 1) := by
  have hbij :
      (Finset.univ.filter (fun a : Fin n → ZMod p => modLattice a x)).card =
      (Finset.univ : Finset ({j : Fin n // j ≠ k₀} → ZMod p)).card := by
    refine Finset.card_bij (fun a _ j => a j.1) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      have hlat₁ : ∑ i : Fin n, a₁ i * (x i : ZMod p) = 0 := (Finset.mem_filter.mp ha₁).2
      have hlat₂ : ∑ i : Fin n, a₂ i * (x i : ZMod p) = 0 := (Finset.mem_filter.mp ha₂).2
      have hne : ∀ j : Fin n, j ≠ k₀ → a₁ j = a₂ j := fun j hj => congrFun heq ⟨j, hj⟩
      have hsum_eq :
          ∑ j ∈ Finset.univ.erase k₀, a₁ j * (x j : ZMod p) =
          ∑ j ∈ Finset.univ.erase k₀, a₂ j * (x j : ZMod p) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hne j (Finset.mem_erase.mp hj).1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at hlat₁ hlat₂
      have hk : a₁ k₀ * (x k₀ : ZMod p) = a₂ k₀ * (x k₀ : ZMod p) := by
        have h1 : a₁ k₀ * (x k₀ : ZMod p) =
            -(∑ j ∈ Finset.univ.erase k₀, a₁ j * (x j : ZMod p)) := eq_neg_of_add_eq_zero_left hlat₁
        have h2 : a₂ k₀ * (x k₀ : ZMod p) =
            -(∑ j ∈ Finset.univ.erase k₀, a₂ j * (x j : ZMod p)) := eq_neg_of_add_eq_zero_left hlat₂
        rw [h1, h2, hsum_eq]
      have hk' : a₁ k₀ = a₂ k₀ := mul_right_cancel₀ hx hk
      funext i
      by_cases hi : i = k₀
      · rw [hi, hk']
      · exact hne i hi
    · intro b _
      let b' : Fin n → ZMod p := fun j => if h : j = k₀ then 0 else b ⟨j, h⟩
      let a : Fin n → ZMod p := fun i =>
        if i = k₀ then -(x k₀ : ZMod p)⁻¹ * ∑ j ∈ Finset.univ.erase k₀, b' j * (x j : ZMod p)
        else b' i
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ∑ i : Fin n, a i * (x i : ZMod p) = 0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hrest :
            ∑ j ∈ Finset.univ.erase k₀, a j * (x j : ZMod p) =
            ∑ j ∈ Finset.univ.erase k₀, b' j * (x j : ZMod p) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [a, if_neg (Finset.mem_erase.mp hj).1]
        rw [hrest]
        simp only [a, ↓reduceIte]
        rw [mul_right_comm, neg_mul, inv_mul_cancel₀ hx, neg_one_mul, neg_add_cancel]
      · funext ⟨j, hj⟩
        simp only [a, b', if_neg hj, dif_neg hj]
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card p]
  have hsub : Fintype.card {j : Fin n // j ≠ k₀} = n - 1 := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin n => j = k₀)
    have h2 : Fintype.card {j : Fin n // j = k₀} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨k₀, rfl⟩, fun ⟨j, hj⟩ => Subtype.ext hj⟩
    rw [Fintype.card_fin, h2] at h1
    exact h1
  rw [hsub]

private theorem nonzero_hyperplane_card {p n : Nat} [Fact p.Prime]
    (x : Fin n → Int) (k₀ : Fin n) (hx : (x k₀ : ZMod p) ≠ 0) :
    (((Finset.univ : Finset (Fin n → ZMod p)).erase 0).filter
      (fun a => modLattice a x)).card = p ^ (n - 1) - 1 := by
  have h0 : (0 : Fin n → ZMod p) ∈
      Finset.univ.filter (fun a : Fin n → ZMod p => modLattice a x) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [modLattice]⟩
  have heq :
      ((Finset.univ : Finset (Fin n → ZMod p)).erase 0).filter (fun a => modLattice a x) =
      (Finset.univ.filter (fun a : Fin n → ZMod p => modLattice a x)).erase 0 := by
    ext a
    simp [and_comm]
  rw [heq, Finset.card_erase_of_mem h0, hyperplane_card x k₀ hx]

private theorem double_counting_incidence
    (p n : Nat) [Fact p.Prime] (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0) :
    ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
      (S.filter (fun x => modLattice a x)).card =
      S.card * (p ^ (n - 1) - 1) := by
  calc
    ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
        (S.filter (fun x => modLattice a x)).card
        = ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
            ∑ x ∈ S, if modLattice a x then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.card_filter]
    _ = ∑ x ∈ S,
          ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
            if modLattice a x then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, (p ^ (n - 1) - 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.card_filter]
          rcases hS x hx with ⟨k₀, hk₀⟩
          exact nonzero_hyperplane_card x k₀ hk₀
    _ = S.card * (p ^ (n - 1) - 1) := by
          rw [Finset.sum_const, smul_eq_mul]

/-! ### Part 2: Bounded-time existence & centrally symmetric `2p` bound -/

private theorem card_nonzero_vecs (p n : Nat) [Fact p.Prime] :
    ((Finset.univ : Finset (Fin n → ZMod p)).erase 0).card = p ^ n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    ZMod.card p, Fintype.card_fin]

private theorem bounded_search_general
    (p n : Nat) [Fact p.Prime] (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0)
    (hcard : S.card * (p ^ (n - 1) - 1) < p ^ n - 1) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  by_contra hall
  push Not at hall
  have hge : ∀ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
      1 ≤ (S.filter (fun x => modLattice a x)).card := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rcases hall a ha0 with ⟨x, hxS, hxlat⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxlat⟩⟩
  have hsum : p ^ n - 1 ≤
      ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
        (S.filter (fun x => modLattice a x)).card := by
    calc
      p ^ n - 1 = ∑ _a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0, 1 := by
            rw [Finset.sum_const, card_nonzero_vecs, smul_eq_mul, mul_one]
      _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
            (S.filter (fun x => modLattice a x)).card := Finset.sum_le_sum hge
  rw [double_counting_incidence p n S hS] at hsum
  omega

private theorem modLattice_neg {p n : Nat} (a : Fin n → ZMod p) (x : Fin n → Int)
    (hx : modLattice a x) : modLattice a (-x) := by
  show ∑ i : Fin n, a i * ((-x i : Int) : ZMod p) = 0
  have h : (∑ i : Fin n, a i * ((-x i : Int) : ZMod p)) =
      -(∑ i : Fin n, a i * (x i : ZMod p)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_neg, mul_neg]
  rw [h, hx, neg_zero]

private theorem bounded_search_symmetric
    (p n : Nat) [Fact p.Prime] (hn : 2 ≤ n) (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0)
    (hsym : ∀ x ∈ S, -x ∈ S) (h0 : (0 : Fin n → Int) ∉ S) (hcard : S.card ≤ 2 * p) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  by_contra hall
  push Not at hall
  have hge2 : ∀ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
      2 ≤ (S.filter (fun x => modLattice a x)).card := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rcases hall a ha0 with ⟨x, hxS, hxlat⟩
    have hne : x ≠ -x := by
      intro heq
      have hx0 : x = 0 := by
        funext i
        have hi : x i = -x i := congrFun heq i
        change x i = 0
        omega
      exact h0 (hx0 ▸ hxS)
    have hsub : ({x, -x} : Finset (Fin n → Int)) ⊆ S.filter (fun y => modLattice a y) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_filter.mpr ⟨hxS, hxlat⟩
      · rw [Finset.mem_singleton.mp hy']
        exact Finset.mem_filter.mpr ⟨hsym x hxS, modLattice_neg a x hxlat⟩
    have hpair : ({x, -x} : Finset (Fin n → Int)).card = 2 := Finset.card_pair hne
    exact hpair ▸ Finset.card_le_card hsub
  have hsum : 2 * (p ^ n - 1) ≤
      ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
        (S.filter (fun x => modLattice a x)).card := by
    calc
      2 * (p ^ n - 1) = ∑ _a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0, 2 := by
            rw [Finset.sum_const, card_nonzero_vecs, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
            (S.filter (fun x => modLattice a x)).card := Finset.sum_le_sum hge2
  rw [double_counting_incidence p n S hS] at hsum
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hpow_ge : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have hpow_eq : p * p ^ (n - 1) = p ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  have hle : S.card * (p ^ (n - 1) - 1) ≤ 2 * p * (p ^ (n - 1) - 1) :=
    Nat.mul_le_mul_right _ hcard
  have hexp : 2 * p * (p ^ (n - 1) - 1) = 2 * (p ^ n - p) := by
    rw [mul_assoc, Nat.mul_sub_left_distrib, mul_one, hpow_eq]
  have hp_le_pn : p ≤ p ^ n := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ### Part 3: Prime-modulus primitive reduction -/

private theorem primitive_reduction
    (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (x : Fin n → Int) (k : Int)
    (hk : ¬ ((p : Int) ∣ k)) :
    modLattice a (fun i => k * x i) ↔ modLattice a x := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h)
  have hfactor :
      (∑ i : Fin n, a i * ((k * x i : Int) : ZMod p)) =
      (k : ZMod p) * ∑ i : Fin n, a i * (x i : ZMod p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, mul_left_comm]
  show (∑ i : Fin n, a i * ((k * x i : Int) : ZMod p)) = 0 ↔
       (∑ i : Fin n, a i * (x i : ZMod p)) = 0
  rw [hfactor, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hk0, fun h => Or.inr h⟩

/-! ### Part 4: Explicit generating matrix & exact determinant `p` -/

private theorem genMatrix_det {p n : Nat} [Fact p.Prime]
    (a : Fin n → ZMod p) (k₀ : Fin n) :
    (genMatrix a k₀).det = (p : Int) := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    have hdiag : genMatrix a k₀ k₀ k₀ = (p : Int) := by simp [genMatrix]
    have hones : ∏ j ∈ Finset.univ.erase k₀, genMatrix a k₀ j j = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ k₀ := (Finset.mem_erase.mp hj).1
      simp [genMatrix, hne]
    rw [hdiag, hones, mul_one]
  · intro σ _ hne
    have hprod0 : ∏ j : Fin n, genMatrix a k₀ (σ j) j = 0 := by
      by_contra hnz
      have hall : ∀ j : Fin n, genMatrix a k₀ (σ j) j ≠ 0 :=
        fun j => (Finset.prod_ne_zero_iff.mp hnz) j (Finset.mem_univ j)
      have hfix0 : σ k₀ = k₀ := by
        have h := hall k₀
        simp only [genMatrix, ↓reduceIte] at h
        by_contra hne0
        exact h (if_neg hne0)
      have hfix : ∀ j : Fin n, σ j = j := by
        intro j
        by_cases hj : j = k₀
        · rw [hj, hfix0]
        · have h := hall j
          simp only [genMatrix, if_neg hj] at h
          by_cases h1 : σ j = j
          · exact h1
          · exfalso
            have h2 : σ j ≠ k₀ := fun heq => hj (σ.injective (heq.trans hfix0.symm))
            exact h (by rw [if_neg h1, if_neg h2])
      exact hne (Equiv.ext hfix)
    rw [hprod0, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem genMatrix_mulVec_ne {p n : Nat} [Fact p.Prime]
    (a : Fin n → ZMod p) (k₀ i : Fin n) (hi : i ≠ k₀) (z : Fin n → Int) :
    (genMatrix a k₀ *ᵥ z) i = z i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [genMatrix, hi]
  · intro j _ hji
    by_cases hj : j = k₀
    · simp [genMatrix, hj, hi]
    · simp [genMatrix, hj, hji.symm, hi]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem genMatrix_mulVec_eq {p n : Nat} [Fact p.Prime]
    (a : Fin n → ZMod p) (k₀ : Fin n) (z : Fin n → Int) :
    (genMatrix a k₀ *ᵥ z) k₀ =
      (p : Int) * z k₀ -
        ∑ j ∈ Finset.univ.erase k₀, (((a k₀)⁻¹ * a j).val : Int) * z j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hk : genMatrix a k₀ k₀ k₀ * z k₀ = (p : Int) * z k₀ := by simp [genMatrix]
  have hrest :
      ∑ j ∈ Finset.univ.erase k₀, genMatrix a k₀ k₀ j * z j =
      -(∑ j ∈ Finset.univ.erase k₀, (((a k₀)⁻¹ * a j).val : Int) * z j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ k₀ := (Finset.mem_erase.mp hj).1
    simp [genMatrix, hne, Ne.symm hne]
  rw [hk, hrest, sub_eq_add_neg]

private theorem genMatrix_characterization
    (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (k₀ : Fin n) (hk₀ : a k₀ ≠ 0) :
    (genMatrix a k₀).det = (p : Int) ∧
    (∀ x : Fin n → Int,
      modLattice a x ↔ ∃ z : Fin n → Int, genMatrix a k₀ *ᵥ z = x) := by
  refine ⟨genMatrix_det a k₀, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hzmod :
        ((x k₀ + ∑ j ∈ Finset.univ.erase k₀, (((a k₀)⁻¹ * a j).val : Int) * x j : Int) : ZMod p) =
        0 := by
      push_cast
      have hval :
          ∑ j ∈ Finset.univ.erase k₀, ((((a k₀)⁻¹ * a j).val : Nat) : ZMod p) * (x j : ZMod p) =
          (a k₀)⁻¹ * ∑ j ∈ Finset.univ.erase k₀, a j * (x j : ZMod p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ZMod.natCast_zmod_val, mul_assoc]
      rw [hval]
      have hx' : ∑ j ∈ Finset.univ.erase k₀, a j * (x j : ZMod p) = -(a k₀ * (x k₀ : ZMod p)) := by
        have h : ∑ i : Fin n, a i * (x i : ZMod p) = 0 := hx
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at h
        exact eq_neg_of_add_eq_zero_right h
      rw [hx', mul_neg, ← mul_assoc, inv_mul_cancel₀ hk₀, one_mul, add_neg_cancel]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzmod with ⟨q, hq⟩
    let z : Fin n → Int := fun j => if j = k₀ then q else x j
    refine ⟨z, ?_⟩
    funext i
    by_cases hi : i = k₀
    · rw [hi, genMatrix_mulVec_eq]
      have hsum :
          ∑ j ∈ Finset.univ.erase k₀, (((a k₀)⁻¹ * a j).val : Int) * z j =
          ∑ j ∈ Finset.univ.erase k₀, (((a k₀)⁻¹ * a j).val : Int) * x j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [z, if_neg (Finset.mem_erase.mp hj).1]
      rw [hsum]
      simp only [z, ↓reduceIte]
      omega
    · rw [genMatrix_mulVec_ne a k₀ i hi]
      simp only [z, if_neg hi]
  · rintro ⟨z, rfl⟩
    show ∑ i : Fin n, a i * ((genMatrix a k₀ *ᵥ z) i : ZMod p) = 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hrest :
        ∑ j ∈ Finset.univ.erase k₀, a j * ((genMatrix a k₀ *ᵥ z) j : ZMod p) =
        ∑ j ∈ Finset.univ.erase k₀, a j * (z j : ZMod p) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [genMatrix_mulVec_ne a k₀ j (Finset.mem_erase.mp hj).1]
    rw [hrest, genMatrix_mulVec_eq]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_sub, mul_neg, Finset.mul_sum]
    have hterm :
        ∑ j ∈ Finset.univ.erase k₀,
          a k₀ * (((((a k₀)⁻¹ * a j).val : Nat) : ZMod p) * (z j : ZMod p)) =
        ∑ j ∈ Finset.univ.erase k₀, a j * (z j : ZMod p) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk₀, one_mul]
    rw [hterm, neg_add_cancel]

/-! ### Part 5: Concrete witness `n = 2, p = 5, a = (1, 2)` -/

private theorem witness_n2_p5 :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a : Fin 2 → ZMod 5 := fun i => if i.1 = 0 then 1 else 2
    (genMatrix a 0).det = 5 ∧
    ∀ x : Fin 2 → Int, modLattice a x → x ≠ 0 → 5 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a : Fin 2 → ZMod 5 := fun i => if i.1 = 0 then 1 else 2
  refine ⟨genMatrix_det a 0, fun x hx hne => ?_⟩
  have h5 : ((x 0 + 2 * x 1 : Int) : ZMod 5) = 0 := by
    have h : ∑ i : Fin 2, a i * (x i : ZMod 5) = 0 := hx
    rw [Fin.sum_univ_two] at h
    simp only [a, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, one_mul] at h
    push_cast
    exact h
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (x 0 + 2 * x 1) 5).mp h5 with ⟨u, hu⟩
  have hu' : x 0 + 2 * x 1 = 5 * u := hu
  have hv' : 2 * x 0 - x 1 = 5 * (2 * u - x 1) := by omega
  let v : Int := 2 * u - x 1
  have hid : 5 * (x 0 ^ 2 + x 1 ^ 2) = 5 * (5 * (u ^ 2 + v ^ 2)) := by
    have h1 : 5 * (x 0 ^ 2 + x 1 ^ 2) = (x 0 + 2 * x 1) ^ 2 + (2 * x 0 - x 1) ^ 2 := by ring
    rw [h1, hu', hv']
    change (5 * u) ^ 2 + (5 * v) ^ 2 = 5 * (5 * (u ^ 2 + v ^ 2))
    ring
  have hnorm : x 0 ^ 2 + x 1 ^ 2 = 5 * (u ^ 2 + v ^ 2) := by omega
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    have h0sq : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
    have h1sq : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
    by_contra hle
    have hsum0 : x 0 ^ 2 + x 1 ^ 2 = 0 := by omega
    have hx0 : x 0 = 0 := by
      have : x 0 ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp this
    have hx1 : x 1 = 0 := by
      have : x 1 ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp this
    apply hne
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
  omega

end OMA.P_mo_386754

theorem OMA.solution : type_of% @OMA.S_mo_386754.main :=
  ⟨OMA.P_mo_386754.double_counting_incidence,
   OMA.P_mo_386754.bounded_search_general,
   OMA.P_mo_386754.bounded_search_symmetric,
   OMA.P_mo_386754.primitive_reduction,
   OMA.P_mo_386754.genMatrix_characterization,
   OMA.P_mo_386754.witness_n2_p5⟩
