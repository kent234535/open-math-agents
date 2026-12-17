import OMAStatements.S_mo_463410

/-!
# Proof of `OMA.S_mo_463410.main`

We prove all four parts of `OMA.S_mo_463410.main`:
1. For any surjective homomorphism `π m : G →* Q m` and finite-index subgroup `H ≤ G`,
   setting `K = (H.map (π m)).comap (π m)` gives `H ≤ K`, `K.index = (H.map (π m)).index`,
   and `H.relIndex K * K.index = H.index`, yielding divisibility and the upper bound.
2. When `ker(π M) ≤ H` and `M ∣ m`, compatibility gives `ker(π m) ≤ ker(π M) ≤ H`, so
   `(H.map (π m)).comap (π m) = H`, stabilizing the index to `H.index` and identifying
   `H.map (π m)` with the preimage of `H.map (π M)` under `ρ m M`.
3. For `C ≤ N` of index `2` and `¬ H ≤ C`, the canonical coset map
   `H ⧸ C.subgroupOf H → N ⧸ C` is injective, giving `0 < C.relIndex H ≤ 2`, and
   `C.relIndex H ≠ 1`, so `C.relIndex H = 2`; comparing two factorizations of
   `(H ⊓ C).index` yields `H.index = H.relIndex C = (H.comap C.subtype).index`.
4. Taking `G = ℕ → Bool` and `Q m = Fin m → Bool` under bitwise `xor`, with `H = ⊥`,
   gives `(H.map (π m)).index = 2 ^ m`, which is unbounded.
-/

namespace OMA.S_mo_463410.Proof

open OMA.S_mo_463410

private lemma comap_map_index_of_surjective {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (H : Subgroup G) :
    ((H.map f).comap f).index = (H.map f).index := by
  rw [Subgroup.index_comap]
  have hrange : f.range = ⊤ := MonoidHom.range_eq_top.mpr hf
  rw [hrange, Subgroup.relIndex_top_right]

private lemma part1_bounded_index {G : Type*} [Group G]
    {Q : ℕ → Type*} [∀ m, Group (Q m)]
    {π : ∀ m, G →* Q m} {ρ : ∀ m d, d ∣ m → Q m →* Q d}
    {H : Subgroup G}
    (hsys : IsAdelicReductionSystem Q π ρ)
    (hfin : H.index ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (H.map (π m)).index ∣ H.index ∧ (H.map (π m)).index ≤ H.index := by
  let K : Subgroup G := (H.map (π m)).comap (π m)
  have hle : H ≤ K := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hmul : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hle
  have hK : K.index = (H.map (π m)).index :=
    comap_map_index_of_surjective (π m) (hsys.1 m hm) H
  rw [hK] at hmul
  have hdvd : (H.map (π m)).index ∣ H.index := ⟨H.relIndex K, by rw [Nat.mul_comm]; exact hmul.symm⟩
  have hrel_ne : H.relIndex K ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hmul
    exact hfin hmul.symm
  have hle_idx : (H.map (π m)).index ≤ H.index := by
    calc
      (H.map (π m)).index = 1 * (H.map (π m)).index := (Nat.one_mul _).symm
      _ ≤ H.relIndex K * (H.map (π m)).index := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hrel_ne)
      _ = H.index := hmul
  exact ⟨hdvd, hle_idx⟩

private lemma part2_conductor_stabilization {G : Type*} [Group G]
    {Q : ℕ → Type*} [∀ m, Group (Q m)]
    {π : ∀ m, G →* Q m} {ρ : ∀ m d, d ∣ m → Q m →* Q d}
    {H : Subgroup G} {M : ℕ}
    (hsys : IsAdelicReductionSystem Q π ρ)
    (hcond : HasConductor π H M)
    {m : ℕ} (hm : 1 ≤ m) (h : M ∣ m) :
    (H.map (π m)).index = H.index ∧
    H.map (π m) = (H.map (π M)).comap (ρ m M h) := by
  have hker_le : (π m).ker ≤ H := by
    intro g hg
    apply hcond.2
    show π M g = 1
    rw [← hsys.2 m M hcond.1 hm h g, hg, map_one]
  have hcomap_eq : (H.map (π m)).comap (π m) = H := by
    ext g
    constructor
    · rintro ⟨x, hx, hxq⟩
      have hker : x⁻¹ * g ∈ (π m).ker := by
        show π m (x⁻¹ * g) = 1
        rw [map_mul, map_inv, hxq, inv_mul_cancel]
      have hg : x * (x⁻¹ * g) ∈ H := H.mul_mem hx (hker_le hker)
      simpa [mul_inv_cancel_left] using hg
    · intro hg
      exact ⟨g, hg, rfl⟩
  have hidx : (H.map (π m)).index = H.index := by
    rw [← comap_map_index_of_surjective (π m) (hsys.1 m hm) H, hcomap_eq]
  have hmap_eq : H.map (π m) = (H.map (π M)).comap (ρ m M h) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hsys.2 m M hcond.1 hm h x).symm⟩
    · rintro ⟨x, hx, hxq⟩
      rcases hsys.1 m hm q with ⟨g, rfl⟩
      have hM_eq : π M x = π M g := by
        rw [hxq, hsys.2 m M hcond.1 hm h g]
      have hker : x⁻¹ * g ∈ (π M).ker := by
        show π M (x⁻¹ * g) = 1
        rw [map_mul, map_inv, hM_eq, inv_mul_cancel]
      have hg : x * (x⁻¹ * g) ∈ H := H.mul_mem hx (hcond.2 hker)
      refine ⟨g, ?_, rfl⟩
      simpa [mul_inv_cancel_left] using hg
  exact ⟨hidx, hmap_eq⟩

private lemma part3_normalizer_index {N : Type*} [Group N]
    {C H : Subgroup N} (hC : C.index = 2) (hnot : ¬ H ≤ C) :
    H.index = (H.comap C.subtype).index := by
  have hcomap : (H.comap C.subtype).index = H.relIndex C := by
    rw [Subgroup.index_comap, Subgroup.range_subtype]
  have hrel_inf_C : (H ⊓ C).relIndex C = H.relIndex C := by
    change ((H ⊓ C).subgroupOf C).index = (H.subgroupOf C).index
    congr 1
    ext ⟨x, _⟩
    simp
  have hrel_inf_H : (H ⊓ C).relIndex H = C.relIndex H := by
    change ((H ⊓ C).subgroupOf H).index = (C.subgroupOf H).index
    congr 1
    ext ⟨x, _⟩
    simp
  have hinfC : H.relIndex C * C.index = (H ⊓ C).index := by
    rw [← hrel_inf_C]
    exact Subgroup.relIndex_mul_index inf_le_right
  have hinfH : C.relIndex H * H.index = (H ⊓ C).index := by
    rw [← hrel_inf_H]
    exact Subgroup.relIndex_mul_index inf_le_left
  have hfinC : Finite (N ⧸ C) :=
    Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, hC]; decide)
  let φ : (H ⧸ C.subgroupOf H) → (N ⧸ C) :=
    Quotient.lift (fun x : H => (x.1 : N ⧸ C)) (fun a b hab => by
      exact (@QuotientGroup.eq N _ C a.1 b.1).mpr
        ((@QuotientGroup.leftRel_apply H _ (C.subgroupOf H) a b).mp hab))
  have hφ : Function.Injective φ := by
    intro q1 q2 hq
    refine Quotient.inductionOn₂ q1 q2 (fun a b hab => ?_) hq
    change (a.1 : N ⧸ C) = (b.1 : N ⧸ C) at hab
    exact (@QuotientGroup.eq H _ (C.subgroupOf H) a b).mpr
      ((@QuotientGroup.eq N _ C a.1 b.1).mp hab)
  have hfinH : Finite (H ⧸ C.subgroupOf H) := Finite.of_injective φ hφ
  have hle2 : C.relIndex H ≤ 2 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, ← hC, Subgroup.index_eq_card]
    exact Nat.card_le_card_of_injective φ hφ
  have hpos : 0 < C.relIndex H := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    exact Nat.card_pos
  have hne1 : C.relIndex H ≠ 1 := by
    intro h1
    exact hnot (Subgroup.relIndex_eq_one.mp h1)
  have hrel2 : C.relIndex H = 2 := by omega
  rw [hC] at hinfC
  rw [hrel2] at hinfH
  rw [hcomap]
  omega

private lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

private lemma part4_unbounded_counterexample :
    ∃ (G : Type) (_ : Group G) (Q : ℕ → Type) (_ : ∀ m, Group (Q m))
      (π : ∀ m, G →* Q m) (ρ : ∀ m d, d ∣ m → Q m →* Q d)
      (H : Subgroup G),
      IsAdelicReductionSystem Q π ρ ∧
      ∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ B < (H.map (π m)).index := by
  let boolGrp : ∀ (α : Type), Group (α → Bool) := fun α =>
    { mul := fun f g a => xor (f a) (g a)
      one := fun _ => false
      inv := fun f => f
      mul_assoc := fun f g h => by
        funext a
        change xor (xor (f a) (g a)) (h a) = xor (f a) (xor (g a) (h a))
        cases f a <;> cases g a <;> cases h a <;> rfl
      one_mul := fun f => by
        funext a
        change xor false (f a) = f a
        cases f a <;> rfl
      mul_one := fun f => by
        funext a
        change xor (f a) false = f a
        cases f a <;> rfl
      inv_mul_cancel := fun f => by
        funext a
        change xor (f a) (f a) = false
        cases f a <;> rfl }
  let G : Type := ℕ → Bool
  let _ : Group G := boolGrp ℕ
  let Q : ℕ → Type := fun m => Fin m → Bool
  let _ : ∀ m, Group (Q m) := fun m => boolGrp (Fin m)
  let π : ∀ m, G →* Q m := fun m =>
    { toFun := fun f i => f i.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ρ : ∀ m d, d ∣ m → Q m →* Q d := fun m d _ =>
    if hdm : d ≤ m then
      { toFun := fun q i => q ⟨i.val, Nat.lt_of_lt_of_le i.isLt hdm⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    else
      1
  have hsys : IsAdelicReductionSystem Q π ρ := by
    refine ⟨?_, ?_⟩
    · intro m _ q
      refine ⟨fun n => if hn : n < m then q ⟨n, hn⟩ else false, ?_⟩
      funext i
      change (if hn : i.val < m then q ⟨i.val, hn⟩ else false) = q i
      rw [dif_pos i.isLt]
    · intro m d _ hm h g
      have hdm : d ≤ m := Nat.le_of_dvd (by omega) h
      funext i
      change (if hdm' : d ≤ m then
        ({ toFun := fun (q : Q m) (j : Fin d) => q ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdm'⟩
           map_one' := rfl
           map_mul' := fun _ _ => rfl } : Q m →* Q d)
        else 1) (π m g) i = π d g i
      rw [dif_pos hdm]
      rfl
  refine ⟨G, inferInstance, Q, inferInstance, π, ρ, ⊥, hsys, ?_⟩
  intro B
  refine ⟨B + 1, by omega, ?_⟩
  have hbot : (⊥ : Subgroup G).map (π (B + 1)) = ⊥ := Subgroup.map_bot (π (B + 1))
  rw [hbot, Subgroup.index_bot]
  have hcard : Nat.card (Q (B + 1)) = 2 ^ (B + 1) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Fin (B + 1) → Bool) = 2 ^ (B + 1)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  have hlt := lt_two_pow (B + 1)
  omega

end OMA.S_mo_463410.Proof

theorem OMA.solution : type_of% @OMA.S_mo_463410.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ Q _ π ρ H hsys hfin m hm
    exact OMA.S_mo_463410.Proof.part1_bounded_index hsys hfin hm
  · intro G _ Q _ π ρ H M hsys hcond m hm h
    exact OMA.S_mo_463410.Proof.part2_conductor_stabilization hsys hcond hm h
  · intro N _ C H hC hnot
    exact OMA.S_mo_463410.Proof.part3_normalizer_index hC hnot
  · exact OMA.S_mo_463410.Proof.part4_unbounded_counterexample
