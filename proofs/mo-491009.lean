import OMAStatements.S_mo_491009
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OMA.P_mo_491009

open OMA.S_mo_491009

private def toEvenVec (g : ℕ) (v : Fin (2 * g) → ZMod 2) : evenSubmodule g :=
  ⟨fun i =>
    if h1 : i.1 < 2 * g then v ⟨i.1, h1⟩
    else if i.1 = 2 * g then ∑ k : Fin (2 * g), v k
    else 0,
    by
      change (∑ i : Fin (2 * g + 2),
        (if h1 : i.1 < 2 * g then v ⟨i.1, h1⟩
         else if i.1 = 2 * g then ∑ k : Fin (2 * g), v k
         else 0)) = 0
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last (2 * g + 1)).1 < 2 * g) ∧ (Fin.last (2 * g + 1)).1 ≠ 2 * g := by
        simp
      have hpen : ¬ ((Fin.last (2 * g)).castSucc.1 < 2 * g) ∧ (Fin.last (2 * g)).castSucc.1 = 2 * g := by
        simp
      have hinit : (∑ i : Fin (2 * g),
          (if h1 : i.castSucc.castSucc.1 < 2 * g then v ⟨i.castSucc.castSucc.1, h1⟩
           else if i.castSucc.castSucc.1 = 2 * g then ∑ k : Fin (2 * g), v k
           else 0)) = ∑ k : Fin (2 * g), v k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hinit]
      have h2g : ¬ (2 * g < 2 * g) := Nat.lt_irrefl _
      simp only [hlast.1, hlast.2, hpen.2, h2g, ↓reduceDIte, ↓reduceIte, add_zero]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2 _⟩

private def toJ2Linear (g : ℕ) : (Fin (2 * g) → ZMod 2) →ₗ[ZMod 2] J2 g where
  toFun v := Submodule.Quotient.mk (toEvenVec g v)
  map_add' v w := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    ext i
    simp only [toEvenVec, Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' c v := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    ext i
    simp only [toEvenVec, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [Finset.mul_sum]

private def fromJ2Linear (g : ℕ) : J2 g →ₗ[ZMod 2] (Fin (2 * g) → ZMod 2) :=
  Submodule.liftQ (Submodule.span (ZMod 2) {allOnesVec g})
    { toFun := fun u k => u.1 ⟨k.1, by omega⟩ + u.1 ⟨2 * g + 1, by omega⟩
      map_add' := fun u v => by
        ext k
        simp only [Submodule.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c u => by
        ext k
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    (by
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      ext k
      change c * 1 + c * 1 = 0
      fin_cases c <;> decide)

private def j2Equiv (g : ℕ) : (Fin (2 * g) → ZMod 2) ≃ₗ[ZMod 2] J2 g :=
  LinearEquiv.ofLinearMap (toJ2Linear g) (fromJ2Linear g)
    (by
      ext u
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        fromJ2Linear, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, toJ2Linear]
      rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
      refine ⟨u.1 ⟨2 * g + 1, by omega⟩, ?_⟩
      ext i
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, allOnesVec, mul_one,
        Submodule.coe_sub, Pi.sub_apply, toEvenVec]
      by_cases h1 : i.1 < 2 * g
      · simp only [h1, ↓reduceDIte]
        have hfin : (⟨i.1, by omega⟩ : Fin (2 * g + 2)) = i := Fin.ext rfl
        rw [hfin]
        have hz : ∀ a b : ZMod 2, a = (b + a) - b := by decide
        exact hz _ _
      · by_cases h2 : i.1 = 2 * g
        · rw [dif_neg h1, if_pos h2]
          have hsum_u : ∑ j : Fin (2 * g + 2), u.1 j = 0 := u.2
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_u
          have hsum_part : (∑ k : Fin (2 * g), (u.1 ⟨k.1, by omega⟩ + u.1 ⟨2 * g + 1, by omega⟩)) =
              (∑ k : Fin (2 * g), u.1 k.castSucc.castSucc) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            have h2g : ((2 * g : ℕ) : ZMod 2) = 0 := by
              rw [Nat.cast_mul, Nat.cast_ofNat]
              have h0 : (2 : ZMod 2) = 0 := rfl
              rw [h0, zero_mul]
            rw [h2g, zero_mul, add_zero]
            rfl
          rw [hsum_part]
          have hi_eq : i = (Fin.last (2 * g)).castSucc := Fin.ext (by simp [h2])
          have hlast_eq : (⟨2 * g + 1, by omega⟩ : Fin (2 * g + 2)) = Fin.last (2 * g + 1) :=
            Fin.ext (by simp)
          rw [hi_eq, hlast_eq]
          have hrel : ∀ a b c : ZMod 2, a + b + c = 0 → c = a - b := by decide
          exact hrel _ _ _ hsum_u
        · have hi_eq : i = ⟨2 * g + 1, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
          rw [dif_neg h1, if_neg h2, zero_sub, hi_eq]
          have hneg : ∀ a : ZMod 2, a = -a := by decide
          exact hneg _)
    (by
      ext v k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toJ2Linear, fromJ2Linear,
        Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, toEvenVec]
      have hk : k.1 < 2 * g := k.2
      have hlast1 : ¬ (2 * g + 1 < 2 * g) := by omega
      have hlast2 : 2 * g + 1 ≠ 2 * g := by omega
      rw [dif_pos hk, dif_neg hlast1, if_neg hlast2, add_zero])

private theorem part1_finrank (g : ℕ) :
    Module.finrank (ZMod 2) (J2 g) = 2 * g := by
  rw [← (j2Equiv g).finrank_eq, Module.finrank_fin_fun]

private lemma weilForm_mk (g : ℕ) (u v : evenSubmodule g) :
    weilForm g (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      ∑ i : Fin (2 * g + 2), u.1 i * v.1 i := by
  rfl

private lemma weilForm_alt (g : ℕ) (x : J2 g) :
    weilForm g x x = 0 := by
  refine Quotient.inductionOn' x fun u => ?_
  change ∑ i : Fin (2 * g + 2), u.1 i * u.1 i = 0
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  simp only [hsq]
  exact u.2

private lemma weilForm_nondeg (g : ℕ) (x : J2 g)
    (hx : ∀ y : J2 g, weilForm g x y = 0) : x = 0 := by
  refine Quotient.inductionOn' x (fun u hu => ?_) hx
  change Submodule.Quotient.mk u = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  refine ⟨u.1 ⟨0, by omega⟩, ?_⟩
  ext i
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, allOnesVec, mul_one]
  have hpair : weilForm g (Submodule.Quotient.mk u) (ePair g ⟨0, by omega⟩ i) = 0 :=
    hu (ePair g ⟨0, by omega⟩ i)
  rw [ePair, weilForm_mk] at hpair
  have hcalc : (∑ k : Fin (2 * g + 2),
      u.1 k * ((Pi.single (⟨0, by omega⟩ : Fin (2 * g + 2)) (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) k +
        (Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) k)) = u.1 ⟨0, by omega⟩ + u.1 i := by
    simp only [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact heq _ _ (by rw [← hcalc]; exact hpair)

private lemma weilForm_ePair (g : ℕ) (i j k l : Fin (2 * g + 2)) (hij : i ≠ j) (hkl : k ≠ l) :
    weilForm g (ePair g i j) (ePair g k l) =
      ((({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card : ZMod 2) := by
  rw [ePair, ePair, weilForm_mk]
  have hchar : ∀ (a b m : Fin (2 * g + 2)), a ≠ b →
      (Pi.single a (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m +
        (Pi.single b (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m =
        if m ∈ ({a, b} : Finset (Fin (2 * g + 2))) then 1 else 0 := by
    intro a b m hab
    simp only [Pi.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hma : m = a
    · subst hma
      simp [hab]
    · by_cases hmb : m = b
      · subst hmb
        simp [hma]
      · simp [hma, hmb]
  have hsum : (∑ m : Fin (2 * g + 2),
      ((Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m +
        (Pi.single j (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m) *
      ((Pi.single k (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m +
        (Pi.single l (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m)) =
      ∑ m : Fin (2 * g + 2),
        if m ∈ ({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l} then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hchar i j m hij, hchar k l m hkl]
    simp only [Finset.mem_inter]
    split_ifs <;> simp_all
  change (∑ m : Fin (2 * g + 2),
      ((Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m +
        (Pi.single j (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m) *
      ((Pi.single k (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m +
        (Pi.single l (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m)) = _
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem part2_symplectic (g : ℕ) :
    (∀ x : J2 g, weilForm g x x = 0) ∧
    (∀ x : J2 g, (∀ y : J2 g, weilForm g x y = 0) → x = 0) ∧
    (∀ i j k l : Fin (2 * g + 2), i ≠ j → k ≠ l →
      weilForm g (ePair g i j) (ePair g k l) =
        ((({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card : ZMod 2)) :=
  ⟨weilForm_alt g, weilForm_nondeg g, weilForm_ePair g⟩

private lemma zmod2Sign_add (K : Type) [Field K] (a b : ZMod 2) :
    (if a + b = 0 then (1 : K) else -1) =
      (if a = 0 then (1 : K) else -1) * (if b = 0 then (1 : K) else -1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h10, h11]

private lemma zmod2Sign_natCast (K : Type) [Field K] (n : ℕ) :
    (if (n : ZMod 2) = 0 then (1 : K) else -1) = (-1 : K) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, zmod2Sign_add K (n : ZMod 2) 1, ih, pow_succ]
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h1]

private theorem part3_field_pairing (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (g : ℕ) :
    (∀ x y z : J2 g, weilPairingK K g (x + y) z = weilPairingK K g x z * weilPairingK K g y z) ∧
    (∀ x y z : J2 g, weilPairingK K g x (y + z) = weilPairingK K g x y * weilPairingK K g x z) ∧
    (∀ x : J2 g, weilPairingK K g x x = 1) ∧
    (∀ x : J2 g, (∀ y : J2 g, weilPairingK K g x y = 1) → x = 0) ∧
    (∀ i j k l : Fin (2 * g + 2), i ≠ j → k ≠ l →
      weilPairingK K g (ePair g i j) (ePair g k l) =
        (-1 : K) ^ (({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [weilPairingK, map_add, LinearMap.add_apply]
    exact zmod2Sign_add K _ _
  · intro x y z
    simp only [weilPairingK, map_add]
    exact zmod2Sign_add K _ _
  · intro x
    simp [weilPairingK, weilForm_alt]
  · intro x hx
    apply weilForm_nondeg g x
    intro y
    have hy := hx y
    simp only [weilPairingK] at hy
    by_contra hne
    rw [if_neg hne] at hy
    have h2zero : (2 : K) = 0 := by
      calc (2 : K) = 1 + 1 := by ring
        _ = 1 + (-1) := by rw [hy]
        _ = 0 := add_neg_cancel 1
    exact h2 h2zero
  · intro i j k l hij hkl
    simp only [weilPairingK, weilForm_ePair g i j k l hij hkl]
    exact zmod2Sign_natCast K _

private theorem part4_mumford_derivation (K : Type) [Field K] (g : ℕ)
    (c : Fin (2 * g + 2) → K) (hc : Function.Injective c) :
    (∀ i j k l : Fin (2 * g + 2),
      i ≠ j → k ≠ l → Disjoint ({i, j} : Finset (Fin (2 * g + 2))) {k, l} →
      (weierstrassRat c i j (c k) / weierstrassRat c i j (c l)) /
        (weierstrassRat c k l (c i) / weierstrassRat c k l (c j)) =
        weilPairingK K g (ePair g i j) (ePair g k l)) ∧
    (∀ i j l : Fin (2 * g + 2),
      i ≠ j → i ≠ l → j ≠ l →
      ((c i - c l) / (c i - c j)) /
        ((weierstrassRat c i l (c j))⁻¹ * weierstrassRat c i j (c l)) =
        weilPairingK K g (ePair g i j) (ePair g i l)) := by
  constructor
  · intro i j k l hij hkl hdisj
    have hcard : (({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    have hpair : weilPairingK K g (ePair g i j) (ePair g k l) = 1 := by
      simp [weilPairingK, weilForm_ePair g i j k l hij hkl, hcard]
    rw [hpair]
    have hki : k ≠ i := fun h => Finset.disjoint_left.mp hdisj (show k ∈ ({i, j} : Finset _) by simp [h]) (by simp)
    have hkj : k ≠ j := fun h => Finset.disjoint_left.mp hdisj (show k ∈ ({i, j} : Finset _) by simp [h]) (by simp)
    have hli : l ≠ i := fun h => Finset.disjoint_left.mp hdisj (show l ∈ ({i, j} : Finset _) by simp [h]) (by simp)
    have hlj : l ≠ j := fun h => Finset.disjoint_left.mp hdisj (show l ∈ ({i, j} : Finset _) by simp [h]) (by simp)
    have h1 : c i - c k ≠ 0 := sub_ne_zero.mpr (hc.ne hki.symm)
    have h2 : c i - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hli.symm)
    have h3 : c j - c k ≠ 0 := sub_ne_zero.mpr (hc.ne hkj.symm)
    have h4 : c j - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hlj.symm)
    have hrat_k : weierstrassRat c i j (c k) = (c i - c k) / (c j - c k) := by
      simp only [weierstrassRat]
      rw [← neg_sub (c i) (c k), ← neg_sub (c j) (c k), neg_div_neg_eq]
    have hrat_l : weierstrassRat c i j (c l) = (c i - c l) / (c j - c l) := by
      simp only [weierstrassRat]
      rw [← neg_sub (c i) (c l), ← neg_sub (c j) (c l), neg_div_neg_eq]
    rw [hrat_k, hrat_l]
    simp only [weierstrassRat]
    have hnum_eq : ((c i - c k) / (c j - c k)) / ((c i - c l) / (c j - c l)) =
        ((c i - c k) / (c i - c l)) / ((c j - c k) / (c j - c l)) := by
      rw [div_div_div_eq, div_div_div_eq]
      congr 1
      ring
    rw [hnum_eq]
    exact div_self (div_ne_zero (div_ne_zero h1 h2) (div_ne_zero h3 h4))
  · intro i j l hij hil hjl
    have hinter : ({i, j} : Finset (Fin (2 * g + 2))) ∩ {i, l} = {i} := by
      ext m
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hm1 | hm1, hm2 | hm2⟩
        · exact hm1
        · exact hm1
        · exact absurd (hm1.symm.trans hm2) hij.symm
        · exact absurd (hm1.symm.trans hm2) hjl
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hcard : (({i, j} : Finset (Fin (2 * g + 2))) ∩ {i, l}).card = 1 := by
      rw [hinter, Finset.card_singleton]
    have hpair : weilPairingK K g (ePair g i j) (ePair g i l) = -1 := by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [weilPairingK, weilForm_ePair g i j i l hij hil, hcard]
      simp [h10]
    rw [hpair]
    have h1 : c i - c j ≠ 0 := sub_ne_zero.mpr (hc.ne hij)
    have h2 : c i - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hil)
    have h3 : c j - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hjl)
    have hr1 : (weierstrassRat c i l (c j))⁻¹ = (c j - c l) / (-(c i - c j)) := by
      simp only [weierstrassRat, inv_div]
      rw [← neg_sub (c i) (c j)]
    have hr2 : weierstrassRat c i j (c l) = (c i - c l) / (c j - c l) := by
      simp only [weierstrassRat]
      rw [← neg_sub (c i) (c l), ← neg_sub (c j) (c l), neg_div_neg_eq]
    rw [hr1, hr2]
    have hprod : ((c j - c l) / -(c i - c j)) * ((c i - c l) / (c j - c l)) =
        -((c i - c l) / (c i - c j)) := by
      rw [div_mul_div_comm, mul_comm (c j - c l) (c i - c l), mul_div_mul_right _ _ h3, div_neg]
    rw [hprod, div_neg, div_self (div_ne_zero h2 h1)]

end OMA.P_mo_491009

theorem OMA.solution : type_of% @OMA.S_mo_491009.main :=
  ⟨OMA.P_mo_491009.part1_finrank,
   OMA.P_mo_491009.part2_symplectic,
   OMA.P_mo_491009.part3_field_pairing,
   OMA.P_mo_491009.part4_mumford_derivation⟩
