import OMAStatements.S_mo_131869

/-!
# MathOverflow 131869: Global sections of structure sheaf on the toric Calabi-Yau (Proof)

Source: https://mathoverflow.net/questions/131869
Title: global sections of structure sheaf on the toric Calabi-Yau
-/

namespace OMA.P_mo_131869

open OMA.S_mo_131869

/-! ### Part 1: General toric presentation theorem -/

private theorem hilbertMap_single {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) (i : Fin m) (n : ℕ) :
    hilbertMap H (Finsupp.single i n) = n • H i := by
  change ∑ j : Fin m, (Finsupp.single i n j) • H j = n • H i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem toricPresentationHom_monomial (k : Type) [CommRing k] {d m : ℕ}
    {P : LatticePolytope d} (H : Fin m → dualConeSubmonoid P) (u : Fin m →₀ ℕ) (c : k) :
    toricPresentationHom k H (MvPolynomial.monomial u c) =
      AddMonoidAlgebra.single (hilbertMap H u) c := by
  change AddMonoidAlgebra.mapDomainRingHom k (hilbertMap H) (AddMonoidAlgebra.single u c) =
    AddMonoidAlgebra.single (hilbertMap H u) c
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private theorem toricPresentationHom_X (k : Type) [CommRing k] {d m : ℕ}
    {P : LatticePolytope d} (H : Fin m → dualConeSubmonoid P) (i : Fin m) :
    toricPresentationHom k H (MvPolynomial.X i) = AddMonoidAlgebra.single (H i) (1 : k) := by
  rw [MvPolynomial.X, toricPresentationHom_monomial, hilbertMap_single, one_smul]

private theorem toricPresentationHom_surjective (k : Type) [CommRing k] {d m : ℕ}
    {P : LatticePolytope d} (H : Fin m → dualConeSubmonoid P) (hgen : IsGeneratingSet H) :
    Function.Surjective (toricPresentationHom k H) := by
  classical
  intro y
  have hy : y = ∑ s ∈ y.coeff.support, AddMonoidAlgebra.single s (y.coeff s) :=
    (AddMonoidAlgebra.sum_coeff_single y).symm
  choose pre hpre using hgen
  refine ⟨∑ s ∈ y.coeff.support, MvPolynomial.monomial (pre s) (y.coeff s), ?_⟩
  rw [map_sum]
  conv_rhs => rw [hy]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toricPresentationHom_monomial, hpre s]

private theorem mapDomain_apply_eq_fiber_sum {k : Type} [CommRing k] {d m : ℕ}
    {P : LatticePolytope d} (H : Fin m → dualConeSubmonoid P)
    (p : MvPolynomial (Fin m) k) (s : dualConeSubmonoid P) :
    (toricPresentationHom k H p).coeff s =
      ∑ u ∈ p.support with hilbertMap H u = s, MvPolynomial.coeff u p := by
  classical
  have hp_img :
      toricPresentationHom k H p =
        ∑ u ∈ p.support, AddMonoidAlgebra.single (hilbertMap H u) (MvPolynomial.coeff u p) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact toricPresentationHom_monomial k H u (MvPolynomial.coeff u p)
  have hcoeff_finset : ∀ (t : Finset (Fin m →₀ ℕ)) (f : (Fin m →₀ ℕ) → AddMonoidAlgebra k (dualConeSubmonoid P)),
      (∑ u ∈ t, f u).coeff s = ∑ u ∈ t, (f u).coeff s := by
    intro t f
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hp_img, hcoeff_finset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [AddMonoidAlgebra.coeff_single]
  by_cases h : hilbertMap H u = s
  · simp [h]
  · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]

private theorem ker_toricPresentationHom_eq_toricIdeal (k : Type) [CommRing k] {d m : ℕ}
    {P : LatticePolytope d} (H : Fin m → dualConeSubmonoid P) :
    RingHom.ker (toricPresentationHom k H) = toricIdeal k H := by
  classical
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [MvPolynomial.as_sum p]
    have hfib :=
      (Finset.sum_fiberwise_of_maps_to
        (s := p.support)
        (t := p.support.image (hilbertMap H))
        (g := hilbertMap H)
        (fun u hu => Finset.mem_image_of_mem _ hu)
        (fun u => MvPolynomial.monomial u (MvPolynomial.coeff u p))).symm
    rw [hfib]
    refine Submodule.sum_mem _ fun s hs => ?_
    rcases Finset.mem_image.mp hs with ⟨u0, _, hu0⟩
    have hcoeff_zero : ∑ u ∈ p.support with hilbertMap H u = s, MvPolynomial.coeff u p = 0 := by
      rw [← mapDomain_apply_eq_fiber_sum H p s, hp]
      rfl
    have hrewrite :
        ∑ u ∈ p.support with hilbertMap H u = s,
            MvPolynomial.monomial u (MvPolynomial.coeff u p) =
          ∑ u ∈ p.support with hilbertMap H u = s,
            MvPolynomial.C (MvPolynomial.coeff u p) *
              (MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial u0 (1 : k)) := by
      have hterm : ∀ u : Fin m →₀ ℕ,
          MvPolynomial.C (MvPolynomial.coeff u p) *
              (MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial u0 (1 : k)) =
            MvPolynomial.monomial u (MvPolynomial.coeff u p) -
              MvPolynomial.monomial u0 (MvPolynomial.coeff u p) := by
        intro u
        rw [mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hzero :
          ∑ u ∈ p.support with hilbertMap H u = s,
            MvPolynomial.monomial u0 (MvPolynomial.coeff u p) = 0 := by
        rw [← map_sum (MvPolynomial.monomial u0), hcoeff_zero, map_zero]
      rw [hzero, sub_zero]
    rw [hrewrite]
    refine Submodule.sum_mem _ fun u hu => ?_
    have hus : hilbertMap H u = s := (Finset.mem_filter.mp hu).2
    refine Ideal.mul_mem_left _ _ ?_
    exact Ideal.subset_span ⟨u, u0, hus.trans hu0.symm, rfl⟩
  · rw [toricIdeal, Ideal.span_le]
    intro p hp
    rcases hp with ⟨u, v, huv, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
      toricPresentationHom_monomial, toricPresentationHom_monomial, huv, sub_self]

/-! ### Part 2: Concrete toric Calabi-Yau 3-fold (the conifold) -/

private theorem sum_fin3 {M : Type} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp [add_assoc]

private theorem sum_fin4 {M : Type} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp [add_assoc]

private theorem dotProd_vec3 (m : Fin 3 → ℤ) (a b c : ℤ) :
    dotProd m (vec3 a b c) = m 0 * a + m 1 * b + m 2 * c := by
  simp [dotProd, sum_fin3, vec3]

private theorem conifold_mem_iff (m : Fin 3 → ℤ) :
    m ∈ dualConeSubmonoid conifoldPolytope ↔
      0 ≤ m 2 ∧ 0 ≤ m 0 + m 2 ∧ 0 ≤ m 1 + m 2 ∧ 0 ≤ m 0 + m 1 + m 2 := by
  simp only [dualConeSubmonoid, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, conifoldPolytope, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, dotProd_vec3]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem hilbertMap_conifold_coords (u : Fin 4 →₀ ℕ) :
    (hilbertMap conifoldHilbert u).1 0 = (u 0 : ℤ) - (u 2 : ℤ) ∧
    (hilbertMap conifoldHilbert u).1 1 = (u 1 : ℤ) - (u 3 : ℤ) ∧
    (hilbertMap conifoldHilbert u).1 2 = (u 2 : ℤ) + (u 3 : ℤ) := by
  have hval : (hilbertMap conifoldHilbert u).1 =
      ∑ i : Fin 4, u i • (conifoldHilbert i).1 := by
    change (∑ i : Fin 4, u i • conifoldHilbert i).1 = _
    rw [AddSubmonoid.coe_finsetSum]
    rfl
  rw [hval, sum_fin4]
  refine ⟨?_, ?_, ?_⟩
  · simp [conifoldHilbert, vec3]; omega
  · simp [conifoldHilbert, vec3]; omega
  · simp [conifoldHilbert, vec3]

private theorem conifold_generating : IsGeneratingSet conifoldHilbert := by
  intro s
  have hmem := (conifold_mem_iff s.1).mp s.2
  rcases hmem with ⟨hw, huw, hvw, huvw⟩
  let u0 : ℤ := s.1 0
  let v0 : ℤ := s.1 1
  let w0 : ℤ := s.1 2
  let p : ℕ := (-u0).toNat
  let q : ℕ := (-v0).toNat
  let r : ℕ := (w0 - (p : ℤ) - (q : ℤ)).toNat
  let a2 : ℕ := p + r
  let a3 : ℕ := q
  let a0 : ℕ := (u0 + (a2 : ℤ)).toNat
  let a1 : ℕ := (v0 + (a3 : ℤ)).toNat
  let e : Fin 4 →₀ ℕ :=
    Finsupp.single 0 a0 + Finsupp.single 1 a1 + Finsupp.single 2 a2 + Finsupp.single 3 a3
  refine ⟨e, ?_⟩
  have he0 : e 0 = a0 := by simp [e]
  have he1 : e 1 = a1 := by simp [e]
  have he2 : e 2 = a2 := by simp [e]
  have he3 : e 3 = a3 := by simp [e]
  have hc := hilbertMap_conifold_coords e
  rw [he0, he1, he2, he3] at hc
  apply Subtype.ext
  funext j
  fin_cases j
  · change (hilbertMap conifoldHilbert e).1 0 = s.1 0
    rw [hc.1]
    change ((u0 + ((p + r : ℕ) : ℤ)).toNat : ℤ) - ((p + r : ℕ) : ℤ) = u0
    omega
  · change (hilbertMap conifoldHilbert e).1 1 = s.1 1
    rw [hc.2.1]
    change ((v0 + (q : ℤ)).toNat : ℤ) - (q : ℤ) = v0
    omega
  · change (hilbertMap conifoldHilbert e).1 2 = s.1 2
    rw [hc.2.2]
    change ((p + r : ℕ) : ℤ) + (q : ℤ) = w0
    omega

private theorem conifold_irreducible (i : Fin 4) : IsIrreducible (conifoldHilbert i) := by
  fin_cases i
  · refine ⟨?_, ?_⟩
    · intro h
      have h0 : (conifoldHilbert 0).1 0 = 0 := congrArg (fun x => x.1 0) h
      simp [conifoldHilbert, vec3] at h0
    · intro a b hab
      have ha := (conifold_mem_iff a.1).mp a.2
      have hb := (conifold_mem_iff b.1).mp b.2
      have h0 : a.1 0 + b.1 0 = 1 := congrArg (fun x => x.1 0) hab
      have h1 : a.1 1 + b.1 1 = 0 := congrArg (fun x => x.1 1) hab
      have h2 : a.1 2 + b.1 2 = 0 := congrArg (fun x => x.1 2) hab
      have hcases : (a.1 0 = 0 ∧ a.1 1 = 0 ∧ a.1 2 = 0) ∨
          (b.1 0 = 0 ∧ b.1 1 = 0 ∧ b.1 2 = 0) := by omega
      rcases hcases with ⟨ha0, ha1, ha2⟩ | ⟨hb0, hb1, hb2⟩
      · left; apply Subtype.ext; funext j; fin_cases j <;> assumption
      · right; apply Subtype.ext; funext j; fin_cases j <;> assumption
  · refine ⟨?_, ?_⟩
    · intro h
      have h1 : (conifoldHilbert 1).1 1 = 0 := congrArg (fun x => x.1 1) h
      simp [conifoldHilbert, vec3] at h1
    · intro a b hab
      have ha := (conifold_mem_iff a.1).mp a.2
      have hb := (conifold_mem_iff b.1).mp b.2
      have h0 : a.1 0 + b.1 0 = 0 := congrArg (fun x => x.1 0) hab
      have h1 : a.1 1 + b.1 1 = 1 := congrArg (fun x => x.1 1) hab
      have h2 : a.1 2 + b.1 2 = 0 := congrArg (fun x => x.1 2) hab
      have hcases : (a.1 0 = 0 ∧ a.1 1 = 0 ∧ a.1 2 = 0) ∨
          (b.1 0 = 0 ∧ b.1 1 = 0 ∧ b.1 2 = 0) := by omega
      rcases hcases with ⟨ha0, ha1, ha2⟩ | ⟨hb0, hb1, hb2⟩
      · left; apply Subtype.ext; funext j; fin_cases j <;> assumption
      · right; apply Subtype.ext; funext j; fin_cases j <;> assumption
  · refine ⟨?_, ?_⟩
    · intro h
      have h2 : (conifoldHilbert 2).1 2 = 0 := congrArg (fun x => x.1 2) h
      simp [conifoldHilbert, vec3] at h2
    · intro a b hab
      have ha := (conifold_mem_iff a.1).mp a.2
      have hb := (conifold_mem_iff b.1).mp b.2
      have h0 : a.1 0 + b.1 0 = -1 := congrArg (fun x => x.1 0) hab
      have h1 : a.1 1 + b.1 1 = 0 := congrArg (fun x => x.1 1) hab
      have h2 : a.1 2 + b.1 2 = 1 := congrArg (fun x => x.1 2) hab
      have hcases : (a.1 0 = 0 ∧ a.1 1 = 0 ∧ a.1 2 = 0) ∨
          (b.1 0 = 0 ∧ b.1 1 = 0 ∧ b.1 2 = 0) := by omega
      rcases hcases with ⟨ha0, ha1, ha2⟩ | ⟨hb0, hb1, hb2⟩
      · left; apply Subtype.ext; funext j; fin_cases j <;> assumption
      · right; apply Subtype.ext; funext j; fin_cases j <;> assumption
  · refine ⟨?_, ?_⟩
    · intro h
      have h2 : (conifoldHilbert 3).1 2 = 0 := congrArg (fun x => x.1 2) h
      simp [conifoldHilbert, vec3] at h2
    · intro a b hab
      have ha := (conifold_mem_iff a.1).mp a.2
      have hb := (conifold_mem_iff b.1).mp b.2
      have h0 : a.1 0 + b.1 0 = 0 := congrArg (fun x => x.1 0) hab
      have h1 : a.1 1 + b.1 1 = -1 := congrArg (fun x => x.1 1) hab
      have h2 : a.1 2 + b.1 2 = 1 := congrArg (fun x => x.1 2) hab
      have hcases : (a.1 0 = 0 ∧ a.1 1 = 0 ∧ a.1 2 = 0) ∨
          (b.1 0 = 0 ∧ b.1 1 = 0 ∧ b.1 2 = 0) := by omega
      rcases hcases with ⟨ha0, ha1, ha2⟩ | ⟨hb0, hb1, hb2⟩
      · left; apply Subtype.ext; funext j; fin_cases j <;> assumption
      · right; apply Subtype.ext; funext j; fin_cases j <;> assumption

private theorem conifold_isHilbertBasis : IsHilbertBasis conifoldPolytope conifoldHilbert :=
  ⟨conifold_generating, conifold_irreducible⟩

private theorem monomial_add_one {k : Type} [CommRing k] {m : ℕ} (u v : Fin m →₀ ℕ) :
    MvPolynomial.monomial (u + v) (1 : k) =
      MvPolynomial.monomial u (1 : k) * MvPolynomial.monomial v (1 : k) := by
  rw [MvPolynomial.monomial_mul, one_mul]

private theorem monomial_nsmul_one {k : Type} [CommRing k] {m : ℕ} (d : ℕ) (u : Fin m →₀ ℕ) :
    MvPolynomial.monomial (d • u) (1 : k) = (MvPolynomial.monomial u (1 : k)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [succ_nsmul, monomial_add_one, ih, pow_succ]

private theorem binomial_in_conifold_span {k : Type} [CommRing k] (u v : Fin 4 →₀ ℕ)
    (huv : hilbertMap conifoldHilbert u = hilbertMap conifoldHilbert v)
    (hle : v 2 ≤ u 2) :
    MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v (1 : k) ∈
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 2 -
        MvPolynomial.X 1 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) k)) := by
  have hcu := hilbertMap_conifold_coords u
  have hcv := hilbertMap_conifold_coords v
  have h0 : (u 0 : ℤ) - (u 2 : ℤ) = (v 0 : ℤ) - (v 2 : ℤ) := by
    rw [← hcu.1, ← hcv.1, huv]
  have h1 : (u 1 : ℤ) - (u 3 : ℤ) = (v 1 : ℤ) - (v 3 : ℤ) := by
    rw [← hcu.2.1, ← hcv.2.1, huv]
  have h2 : (u 2 : ℤ) + (u 3 : ℤ) = (v 2 : ℤ) + (v 3 : ℤ) := by
    rw [← hcu.2.2, ← hcv.2.2, huv]
  let d : ℕ := u 2 - v 2
  let w : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (v 0) + Finsupp.single 1 (u 1) +
    Finsupp.single 2 (v 2) + Finsupp.single 3 (u 3)
  let e02 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let e13 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
  have hu_eq : u = w + d • e02 := by
    ext j
    fin_cases j <;> simp [w, e02, d] <;> omega
  have hv_eq : v = w + d • e13 := by
    ext j
    fin_cases j <;> simp [w, e13, d] <;> omega
  set x02 : MvPolynomial (Fin 4) k := MvPolynomial.X 0 * MvPolynomial.X 2
  set x13 : MvPolynomial (Fin 4) k := MvPolynomial.X 1 * MvPolynomial.X 3
  have h02_val : MvPolynomial.monomial e02 (1 : k) = x02 := by
    dsimp only [e02, x02]
    rw [monomial_add_one, MvPolynomial.X, MvPolynomial.X]
  have h13_val : MvPolynomial.monomial e13 (1 : k) = x13 := by
    dsimp only [e13, x13]
    rw [monomial_add_one, MvPolynomial.X, MvPolynomial.X]
  have hfactor :
      MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v (1 : k) =
        MvPolynomial.monomial w (1 : k) * (x02 ^ d - x13 ^ d) := by
    rw [hu_eq, hv_eq]
    rw [monomial_add_one w (d • e02), monomial_add_one w (d • e13)]
    rw [monomial_nsmul_one d e02, monomial_nsmul_one d e13, h02_val, h13_val, mul_sub]
  have hpow_mem : ∀ n : ℕ, x02 ^ n - x13 ^ n ∈
      Ideal.span ({x02 - x13} : Set (MvPolynomial (Fin 4) k)) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hdecomp : x02 ^ (n + 1) - x13 ^ (n + 1) =
          x02 ^ n * (x02 - x13) + (x02 ^ n - x13 ^ n) * x13 := by
        rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
      rw [hdecomp]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ ih)
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  rw [hfactor]
  exact Ideal.mul_mem_left _ _ (hpow_mem d)

private theorem toricIdeal_conifold_eq_span (k : Type) [CommRing k] :
    toricIdeal k conifoldHilbert =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 2 -
        MvPolynomial.X 1 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) k)) := by
  apply le_antisymm
  · rw [toricIdeal, Ideal.span_le]
    intro p hp
    rcases hp with ⟨u, v, huv, rfl⟩
    rw [SetLike.mem_coe]
    rcases le_total (v 2) (u 2) with hle | hge
    · exact binomial_in_conifold_span u v huv hle
    · have hmem := binomial_in_conifold_span (k := k) v u huv.symm hge
      have hneg := Submodule.neg_mem _ hmem
      simpa [neg_sub] using hneg
  · rw [Ideal.span_le]
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [SetLike.mem_coe]
    let e02 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
    let e13 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
    have hmap : hilbertMap conifoldHilbert e02 = hilbertMap conifoldHilbert e13 := by
      have h1 := hilbertMap_conifold_coords e02
      have h2 := hilbertMap_conifold_coords e13
      apply Subtype.ext
      funext j
      fin_cases j
      · change (hilbertMap conifoldHilbert e02).1 0 = (hilbertMap conifoldHilbert e13).1 0
        rw [h1.1, h2.1]; simp [e02, e13]
      · change (hilbertMap conifoldHilbert e02).1 1 = (hilbertMap conifoldHilbert e13).1 1
        rw [h1.2.1, h2.2.1]; simp [e02, e13]
      · change (hilbertMap conifoldHilbert e02).1 2 = (hilbertMap conifoldHilbert e13).1 2
        rw [h1.2.2, h2.2.2]; simp [e02, e13]
    have hpoly :
        (MvPolynomial.X (R := k) (0 : Fin 4) * MvPolynomial.X 2 -
          MvPolynomial.X (R := k) (1 : Fin 4) * MvPolynomial.X 3) =
        MvPolynomial.monomial e02 (1 : k) - MvPolynomial.monomial e13 (1 : k) := by
      rw [show e02 = Finsupp.single 0 1 + Finsupp.single 2 1 from rfl,
        show e13 = Finsupp.single 1 1 + Finsupp.single 3 1 from rfl,
        monomial_add_one, monomial_add_one, ← MvPolynomial.X, ← MvPolynomial.X,
        ← MvPolynomial.X, ← MvPolynomial.X]
    exact Ideal.subset_span ⟨e02, e13, hmap, hpoly⟩

theorem main_proof :
    (∀ (k : Type) [CommRing k] (d m : ℕ) (P : LatticePolytope d)
        (H : Fin m → dualConeSubmonoid P),
      (∀ i : Fin m,
        toricPresentationHom k H (MvPolynomial.X i) = AddMonoidAlgebra.single (H i) (1 : k)) ∧
      RingHom.ker (toricPresentationHom k H) = toricIdeal k H ∧
      (IsGeneratingSet H →
        Function.Surjective (toricPresentationHom k H) ∧
        Nonempty (MvPolynomial (Fin m) k ⧸ toricIdeal k H ≃+*
          AddMonoidAlgebra k (dualConeSubmonoid P)))) ∧
    (IsHilbertBasis conifoldPolytope conifoldHilbert ∧
      ∀ (k : Type) [CommRing k],
        toricIdeal k conifoldHilbert =
          Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 2 -
            MvPolynomial.X 1 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) k)) ∧
        Nonempty (MvPolynomial (Fin 4) k ⧸
          Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 2 -
            MvPolynomial.X 1 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) k)) ≃+*
          AddMonoidAlgebra k (dualConeSubmonoid conifoldPolytope))) := by
  refine ⟨?_, ?_⟩
  · intro k _ d m P H
    refine ⟨toricPresentationHom_X k H, ker_toricPresentationHom_eq_toricIdeal k H, ?_⟩
    intro hgen
    have hsurj := toricPresentationHom_surjective k H hgen
    refine ⟨hsurj, ?_⟩
    have hker := ker_toricPresentationHom_eq_toricIdeal k H
    exact ⟨(Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)⟩
  · refine ⟨conifold_isHilbertBasis, ?_⟩
    intro k _
    have hspan := toricIdeal_conifold_eq_span k
    refine ⟨hspan, ?_⟩
    have hsurj := toricPresentationHom_surjective k conifoldHilbert conifold_generating
    have hker : RingHom.ker (toricPresentationHom k conifoldHilbert) =
        Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.X 1 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) k)) :=
      (ker_toricPresentationHom_eq_toricIdeal k conifoldHilbert).trans hspan
    exact ⟨(Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)⟩

end OMA.P_mo_131869

theorem OMA.solution : type_of% @OMA.S_mo_131869.main :=
  OMA.P_mo_131869.main_proof
