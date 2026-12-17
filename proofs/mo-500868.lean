import OMAStatements.S_mo_500868

/-!
# Proof for `mo-500868`: Inverse Limit of Homology Groups of the Unit Group of Number Fields
-/

namespace OMA.P_mo_500868

open OMA.S_mo_500868

/-! ## Section 1: Parts 1–3 — Group homology `H₀(G, M)` & norm-induced transition maps -/

private lemma part1_norm_aug :
    ∀ (G M : Type) [Group G] [Fintype (⊤ : Subgroup G)] [CommGroup M] [MulDistribMulAction G M],
      augSubgroup G M ≤ MonoidHom.ker (normHom (⊤ : Subgroup G) M) := by
  intro G M _ _ _ _
  rw [augSubgroup, Subgroup.closure_le]
  rintro _ ⟨g, x, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  apply Subtype.ext
  change (∏ h : (⊤ : Subgroup G), (h : G) • (g • x)) =
    ∏ h : (⊤ : Subgroup G), (h : G) • x
  refine Finset.prod_bij (fun h _ => ⟨h.1 * g, trivial⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h)))
    (fun b _ => ⟨⟨b.1 * g⁻¹, trivial⟩, Finset.mem_univ _, by
      apply Subtype.ext; simp⟩)
    (fun h _ => by rw [← mul_smul])

private lemma normHom_smul {G : Type} [Group G] (H : Subgroup G) [H.Normal] [Fintype H]
    (M : Type) [CommGroup M] [MulDistribMulAction G M] (g : G) (x : M) :
    (normHom H M (g • x)).1 = g • (normHom H M x).1 := by
  change (∏ h : H, (h : G) • (g • x)) = g • ∏ h : H, (h : G) • x
  change _ = MulDistribMulAction.toMonoidHom M g (∏ h : H, (h : G) • x)
  rw [map_prod]
  refine Finset.prod_bij (fun h _ => ⟨g⁻¹ * h.1 * g, by
      simpa [mul_assoc] using ‹H.Normal›.conj_mem h.1 h.2 g⁻¹⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => by
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      exact mul_left_cancel (mul_right_cancel h'))
    (fun b _ => ⟨⟨g * b.1 * g⁻¹, ‹H.Normal›.conj_mem b.1 b.2 g⟩, Finset.mem_univ _, by
      apply Subtype.ext
      simp [mul_assoc]⟩)
    (fun h _ => by
      change (h : G) • (g • x) = g • ((g⁻¹ * (h : G) * g) • x)
      rw [← mul_smul, ← mul_smul]
      congr 1
      simp [mul_assoc])

private lemma part2_normH0_trans :
    ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] [Fintype H] (M : Type)
        [CommGroup M] [MulDistribMulAction G M],
      ∃ trans : H0 G M →* H0 (G ⧸ H) (fixedSubgroup H M),
        ∀ x : M, trans (QuotientGroup.mk x) = QuotientGroup.mk (normHom H M x) := by
  intro G _ H _ _ M _ _
  let φ : M →* H0 (G ⧸ H) (fixedSubgroup H M) :=
    (QuotientGroup.mk' (augSubgroup (G ⧸ H) (fixedSubgroup H M))).comp (normHom H M)
  have hker : augSubgroup G M ≤ MonoidHom.ker φ := by
    rw [augSubgroup, Subgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    change QuotientGroup.mk (normHom H M ((g • x) * x⁻¹)) = 1
    rw [QuotientGroup.eq_one_iff]
    let q : G ⧸ H := QuotientGroup.mk g
    have hq_mem : (Quotient.out q)⁻¹ * g ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      simp [q, QuotientGroup.mk_mul, Quotient.out_eq]
    have hsm : normHom H M (g • x) = q • normHom H M x := by
      apply Subtype.ext
      rw [normHom_smul]
      change g • (normHom H M x).1 = Quotient.out q • (normHom H M x).1
      calc g • (normHom H M x).1
          = (Quotient.out q * ((Quotient.out q)⁻¹ * g)) • (normHom H M x).1 := by
              congr 1; simp
        _ = Quotient.out q • (((Quotient.out q)⁻¹ * g) • (normHom H M x).1) := mul_smul _ _ _
        _ = Quotient.out q • (normHom H M x).1 := by
              rw [(normHom H M x).2 _ hq_mem]
    rw [map_mul, map_inv, hsm]
    exact Subgroup.subset_closure ⟨q, normHom H M x, rfl⟩
  refine ⟨QuotientGroup.lift (augSubgroup G M) φ hker, fun x => rfl⟩

private lemma part3_norm_transitivity :
    ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] [Fintype (⊤ : Subgroup G)]
        [Fintype H] [Fintype (⊤ : Subgroup (G ⧸ H))]
        (M : Type) [CommGroup M] [MulDistribMulAction G M] (x : M),
      ((normHom (⊤ : Subgroup (G ⧸ H)) (fixedSubgroup H M) (normHom H M x)).1 : M) =
        (normHom (⊤ : Subgroup G) M x).1 := by
  intro G _ H _ _ _ _ M _ _ x
  change ((∏ q : (⊤ : Subgroup (G ⧸ H)), q.1 • normHom H M x : fixedSubgroup H M) : M) =
    ∏ g : (⊤ : Subgroup G), g.1 • x
  rw [SubmonoidClass.coe_finsetProd]
  have h1 : ∀ q : (⊤ : Subgroup (G ⧸ H)),
      (q.1 • normHom H M x).1 = ∏ h : H, (Quotient.out q.1 * h.1) • x := by
    intro q
    change Quotient.out q.1 • (∏ h : H, h.1 • x) = _
    change MulDistribMulAction.toMonoidHom M (Quotient.out q.1) (∏ h : H, h.1 • x) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun h _ => ?_
    change Quotient.out q.1 • (h.1 • x) = (Quotient.out q.1 * h.1) • x
    rw [← mul_smul]
  rw [Finset.prod_congr rfl fun q _ => h1 q, ← Finset.prod_product']
  refine Finset.prod_bij (fun p _ => ⟨Quotient.out p.1.1 * p.2.1, trivial⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ h => by
      have hval := congrArg Subtype.val h
      have hq : p₁.1 = p₂.1 := by
        apply Subtype.ext
        have hmk := congrArg (QuotientGroup.mk (s := H)) hval
        have hp1 : (QuotientGroup.mk p₁.2.1 : G ⧸ H) = 1 :=
          (QuotientGroup.eq_one_iff p₁.2.1).mpr p₁.2.2
        have hp2 : (QuotientGroup.mk p₂.2.1 : G ⧸ H) = 1 :=
          (QuotientGroup.eq_one_iff p₂.2.1).mpr p₂.2.2
        simp only [QuotientGroup.mk_mul, Quotient.out_eq, hp1, hp2, mul_one] at hmk
        exact hmk
      have hh : p₁.2 = p₂.2 := by
        have hq' : Quotient.out p₁.1.1 = Quotient.out p₂.1.1 := by rw [hq]
        rw [hq'] at hval
        exact Subtype.ext (mul_left_cancel hval)
      exact Prod.ext hq hh)
    (fun g _ => by
      let q : (⊤ : Subgroup (G ⧸ H)) := ⟨QuotientGroup.mk g.1, trivial⟩
      have hmem : (Quotient.out q.1)⁻¹ * g.1 ∈ H := by
        rw [← QuotientGroup.eq_one_iff]
        simp [q, QuotientGroup.mk_mul, Quotient.out_eq]
      refine ⟨(q, ⟨(Quotient.out q.1)⁻¹ * g.1, hmem⟩), Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      simp)
    (fun _ _ => rfl)

/-! ## Section 2: Parts 4 & 5 — Inverse limit projection & finite-tower stabilization -/

private lemma part4_invLimit_proj :
    ∀ (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
        (τ : ∀ {i j : I}, i ≤ j → A j →* A i) (U_K : Type) [CommGroup U_K]
        (π : ∀ i : I, A i →* U_K),
        (∀ {i j : I} (h : i ≤ j) (y : A j), π i (τ h y) = π j y) →
        ∀ (i₀ : I), (∀ j : I, i₀ ≤ j) →
      ∃ π_lim : invLimit I A τ →* U_K,
        (∀ x : invLimit I A τ, π_lim x = π i₀ (x.1 i₀)) ∧
        ((∀ i : I, Function.Injective (π i)) → Function.Injective π_lim) := by
  intro I _ A _ τ U_K _ π hcompat i₀ hbot
  let π_lim : invLimit I A τ →* U_K :=
    { toFun := fun x => π i₀ (x.1 i₀)
      map_one' := map_one (π i₀)
      map_mul' := fun x y => map_mul (π i₀) (x.1 i₀) (y.1 i₀) }
  refine ⟨π_lim, fun _ => rfl, fun hinj x y hxy => ?_⟩
  apply Subtype.ext
  funext j
  apply hinj j
  have hx : π j (x.1 j) = π i₀ (x.1 i₀) := by
    rw [← hcompat (hbot j) (x.1 j), x.2 (hbot j)]
  have hy : π j (y.1 j) = π i₀ (y.1 i₀) := by
    rw [← hcompat (hbot j) (y.1 j), y.2 (hbot j)]
  rw [hx, hy]
  exact hxy

private lemma part5_invLimit_top :
    ∀ (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
        (τ : ∀ {i j : I}, i ≤ j → A j →* A i),
        (∀ (i : I) (h : i ≤ i) (y : A i), τ h y = y) →
        (∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (y : A k),
          τ hij (τ hjk y) = τ (le_trans hij hjk) y) →
        ∀ (L_max : I), (∀ i : I, i ≤ L_max) →
      Nonempty (invLimit I A τ ≃* A L_max) := by
  intro I _ A _ τ hτ_id hτ_comp L_max htop
  refine ⟨{
    toFun := fun x => x.1 L_max
    invFun := fun y => ⟨fun i => τ (htop i) y, fun {_ _} hij => hτ_comp hij (htop _) y⟩
    map_mul' := fun _ _ => rfl
    left_inv := fun x => by
      apply Subtype.ext
      funext i
      exact x.2 (htop i)
    right_inv := fun y => hτ_id L_max (htop L_max) y
  }⟩

/-! ## Section 3: Part 6 — Profinite non-finitely-generated obstruction for arbitrary prime `p` -/

private lemma towerGroup_pow_p (p n : ℕ) (v : towerGroup p n) : v ^ p = 1 := by
  funext i
  change (v i) ^ p = 1
  have h1 : ∀ a : Multiplicative (ZMod p), a ^ p = 1 := fun a => by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd a) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  exact h1 (v i)

private lemma card_closure_le_pow {p n : ℕ} [hp : Fact (Nat.Prime p)] (T : Finset (towerGroup p n)) :
    Nat.card (Subgroup.closure (T : Set (towerGroup p n))) ≤ p ^ T.card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv (ZMod p) Multiplicative.ofAdd
  let φ : (T → Multiplicative (ZMod p)) →* towerGroup p n :=
    { toFun := fun c => ∏ t : T, t.1 ^ (Multiplicative.toAdd (c t)).val
      map_one' := by simp
      map_mul' := fun c₁ c₂ => by
        simp only [Pi.mul_apply, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        have hexp : ∀ a b : ZMod p, ∀ v : towerGroup p n,
            v ^ (a + b).val = v ^ a.val * v ^ b.val := by
          intro a b v
          rw [ZMod.val_add]
          have hdiv := Nat.div_add_mod (a.val + b.val) p
          have hpv : v ^ p = 1 := towerGroup_pow_p p n v
          calc v ^ ((a.val + b.val) % p)
              = v ^ ((a.val + b.val) % p) * (v ^ p) ^ ((a.val + b.val) / p) := by
                  rw [hpv, one_pow, mul_one]
            _ = v ^ ((a.val + b.val) % p + p * ((a.val + b.val) / p)) := by
                  rw [← pow_mul, ← pow_add]
            _ = v ^ (a.val + b.val) := by rw [add_comm ((a.val + b.val) % p), hdiv]
            _ = v ^ a.val * v ^ b.val := pow_add v a.val b.val
        exact hexp (Multiplicative.toAdd (c₁ t)) (Multiplicative.toAdd (c₂ t)) t.1 }
  have hle : Subgroup.closure (T : Set (towerGroup p n)) ≤ φ.range := by
    rw [Subgroup.closure_le]
    intro t ht
    refine ⟨fun s => if s.1 = t then Multiplicative.ofAdd 1 else 1, ?_⟩
    change (∏ s : T, s.1 ^ (Multiplicative.toAdd (if s.1 = t then Multiplicative.ofAdd (1 : ZMod p) else 1)).val) = t
    rw [Fintype.prod_eq_single ⟨t, ht⟩]
    · simp only [ite_true, toAdd_ofAdd, ZMod.val_one, pow_one]
    · intro s hne
      have hne' : s.1 ≠ t := fun h => hne (Subtype.ext h)
      simp [hne']
  have : Finite ↥φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hcard_le : Nat.card (Subgroup.closure (T : Set (towerGroup p n))) ≤ Nat.card φ.range :=
    Subgroup.card_le_of_le hle
  have hrange_le : Nat.card φ.range ≤ Nat.card (T → Multiplicative (ZMod p)) :=
    Nat.card_le_card_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hdom : Nat.card (T → Multiplicative (ZMod p)) = p ^ T.card := by
    rw [Nat.card_congr (Equiv.piCongrRight fun _ => Multiplicative.toAdd),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, ZMod.card]
  exact hcard_le.trans (hrange_le.trans_eq hdom)

private lemma part6_tower_obstruction :
    ∀ (p : ℕ) [Fact (Nat.Prime p)],
      (∀ n : ℕ, Nat.card (towerGroup p n) = p ^ n) ∧
      (∀ {n m : ℕ} (h : n ≤ m), Function.Surjective (towerProj p h)) ∧
      (∀ S : Finset (invLimit ℕ (towerGroup p) (fun h => towerProj p h)),
        ∃ (n : ℕ) (π_n : invLimit ℕ (towerGroup p) (fun h => towerProj p h) →* towerGroup p n),
          Function.Surjective π_n ∧
          Subgroup.map π_n (Subgroup.closure (S : Set _)) ≠ ⊤) := by
  intro p hp
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcard : ∀ n : ℕ, Nat.card (towerGroup p n) = p ^ n := by
    intro n
    rw [Nat.card_congr (Equiv.piCongrRight fun _ => Multiplicative.toAdd),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hsurj : ∀ {n m : ℕ} (h : n ≤ m), Function.Surjective (towerProj p h) := by
    intro n m h w
    refine ⟨fun i => if hi : i.1 < n then w ⟨i.1, hi⟩ else 1, ?_⟩
    funext i
    change (if hi : i.1 < n then w ⟨i.1, hi⟩ else 1) = w i
    rw [dif_pos i.2]
  refine ⟨hcard, hsurj, fun S => ?_⟩
  let n := S.card + 1
  let X := invLimit ℕ (towerGroup p) (fun h => towerProj p h)
  let π_n : X →* towerGroup p n :=
    { toFun := fun x => x.1 n
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ_surj : Function.Surjective π_n := by
    intro w
    refine ⟨⟨fun k i => if hi : i.1 < n then w ⟨i.1, hi⟩ else 1, fun {_ _} h => by
      funext i
      rfl⟩, ?_⟩
    funext i
    change (if hi : i.1 < n then w ⟨i.1, hi⟩ else 1) = w i
    rw [dif_pos i.2]
  have hne : Subgroup.map π_n (Subgroup.closure (S : Set X)) ≠ ⊤ := by
    intro htop
    have himg : Subgroup.map π_n (Subgroup.closure (S : Set X)) =
        Subgroup.closure ((S.image π_n : Finset (towerGroup p n)) : Set (towerGroup p n)) := by
      rw [MonoidHom.map_closure, Finset.coe_image]
    rw [himg] at htop
    have hcard_top : Nat.card (Subgroup.closure ((S.image π_n : Finset (towerGroup p n)) :
        Set (towerGroup p n))) = p ^ n := by
      rw [htop, Subgroup.card_top, hcard n]
    have hle : p ^ n ≤ p ^ (S.image π_n).card := by
      rw [← hcard_top]
      exact card_closure_le_pow (S.image π_n)
    have hlt : (S.image π_n).card < n := (Finset.card_image_le).trans_lt (Nat.lt_succ_self S.card)
    have hp1 : 1 < p := hp.out.one_lt
    have hstrict : p ^ (S.image π_n).card < p ^ n := Nat.pow_lt_pow_right hp1 hlt
    omega
  exact ⟨n, π_n, hπ_surj, hne⟩

end OMA.P_mo_500868

theorem OMA.solution : type_of% @OMA.S_mo_500868.main :=
  ⟨OMA.P_mo_500868.part1_norm_aug,
   OMA.P_mo_500868.part2_normH0_trans,
   OMA.P_mo_500868.part3_norm_transitivity,
   OMA.P_mo_500868.part4_invLimit_proj,
   OMA.P_mo_500868.part5_invLimit_top,
   OMA.P_mo_500868.part6_tower_obstruction⟩
