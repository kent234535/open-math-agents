import OMAStatements.S_mo_369217
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Prod

namespace OMA.S_mo_369217.Proof

open OMA.S_mo_369217

private lemma my_sum_product {α β M : Type} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (f : α × β → M) :
    (∑ p ∈ s ×ˢ t, f p) = ∑ a ∈ s, ∑ b ∈ t, f (a, b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hdisj : Disjoint (t.map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩) (s ×ˢ t) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨b, _, rfl⟩
        exact ha (Finset.mem_product.mp hp2).1
      have hins : insert a s ×ˢ t =
          t.map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ ∪ s ×ˢ t := by
        ext ⟨x, y⟩
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨rfl | hx, hy⟩
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr ⟨hx, hy⟩
        · rintro (⟨b, hb, h⟩ | ⟨hx, hy⟩)
          · cases h
            exact ⟨Or.inl rfl, hb⟩
          · exact ⟨Or.inr hx, hy⟩
      rw [hins, Finset.sum_union hdisj, Finset.sum_map, ih, Finset.sum_insert ha]
      rfl

private lemma my_sum_comm {α β M : Type} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (f : α → β → M) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_insert ha]

private lemma smooth_subalgebra_and_reg (G k : Type) [Group G] [Field k] :
    (∃ S : Subalgebra k (G → k), ∀ f : G → k, f ∈ S ↔ IsLocallyConstant f) ∧
    (∀ (h : G) (f : G → k), IsLocallyConstant f →
      IsLocallyConstant (leftReg h f) ∧ IsLocallyConstant (rightReg h f)) ∧
    (∀ (x y : G) (f : G → k),
      leftReg x (rightReg y f) = rightReg y (leftReg x f) ∧
      leftReg (x * y) f = leftReg x (leftReg y f) ∧
      rightReg (x * y) f = rightReg x (rightReg y f)) := by
  have hconst : ∀ c : k, IsLocallyConstant (fun _ : G => c) := by
    intro c
    refine ⟨⊤, ⟨fun _ _ _ => trivial⟩, ?_, fun _ _ _ => rfl⟩
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := by
      refine ⟨fun a b => ?_⟩
      refine QuotientGroup.induction_on a fun g₁ => ?_
      refine QuotientGroup.induction_on b fun g₂ => ?_
      exact (QuotientGroup.eq).mpr trivial
    infer_instance
  have hinf : ∀ {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal]
      [Finite (G ⧸ N₁)] [Finite (G ⧸ N₂)],
      (N₁ ⊓ N₂).Normal ∧ Finite (G ⧸ (N₁ ⊓ N₂)) := by
    intro N₁ N₂ _ _ _ _
    let _ : Fintype (G ⧸ N₁) := Fintype.ofFinite (G ⧸ N₁)
    let _ : Fintype (G ⧸ N₂) := Fintype.ofFinite (G ⧸ N₂)
    refine ⟨Subgroup.normal_inf_normal N₁ N₂, ?_⟩
    let φ : G ⧸ (N₁ ⊓ N₂) → (G ⧸ N₁) × (G ⧸ N₂) :=
      fun q => (QuotientGroup.map (N₁ ⊓ N₂) N₁ (MonoidHom.id G) inf_le_left q,
        QuotientGroup.map (N₁ ⊓ N₂) N₂ (MonoidHom.id G) inf_le_right q)
    refine Finite.of_injective φ ?_
    intro a b hab
    refine QuotientGroup.induction_on a (fun g₁ => ?_) hab
    refine QuotientGroup.induction_on b (fun g₂ => ?_)
    intro hpair
    have h1 : (g₁ : G ⧸ N₁) = (g₂ : G ⧸ N₁) := congrArg Prod.fst hpair
    have h2 : (g₁ : G ⧸ N₂) = (g₂ : G ⧸ N₂) := congrArg Prod.snd hpair
    exact (QuotientGroup.eq).mpr ⟨(QuotientGroup.eq).mp h1, (QuotientGroup.eq).mp h2⟩
  let S : Subalgebra k (G → k) :=
    { carrier := { f : G → k | IsLocallyConstant f }
      mul_mem' := by
        rintro f₁ f₂ ⟨N₁, hN₁, hF₁, hf₁⟩ ⟨N₂, hN₂, hF₂, hf₂⟩
        rcases @hinf N₁ N₂ hN₁ hN₂ hF₁ hF₂ with ⟨hN, hF⟩
        refine ⟨N₁ ⊓ N₂, hN, hF, fun g n hn => ?_⟩
        change f₁ (g * n) * f₂ (g * n) = f₁ g * f₂ g
        rw [hf₁ g n hn.1, hf₂ g n hn.2]
      add_mem' := by
        rintro f₁ f₂ ⟨N₁, hN₁, hF₁, hf₁⟩ ⟨N₂, hN₂, hF₂, hf₂⟩
        rcases @hinf N₁ N₂ hN₁ hN₂ hF₁ hF₂ with ⟨hN, hF⟩
        refine ⟨N₁ ⊓ N₂, hN, hF, fun g n hn => ?_⟩
        change f₁ (g * n) + f₂ (g * n) = f₁ g + f₂ g
        rw [hf₁ g n hn.1, hf₂ g n hn.2]
      algebraMap_mem' := fun c => hconst c }
  refine ⟨⟨S, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · intro h f ⟨N, hN, hF, hf⟩
    refine ⟨⟨N, hN, hF, fun g n hn => ?_⟩, ⟨N, hN, hF, fun g n hn => ?_⟩⟩
    · dsimp [leftReg]
      rw [← mul_assoc, hf (h⁻¹ * g) n hn]
    · dsimp [rightReg]
      have hconj : h⁻¹ * n * h ∈ N := by
        simpa using hN.conj_mem n hn h⁻¹
      have hmul : g * n * h = (g * h) * (h⁻¹ * n * h) := by
        rw [mul_assoc g h, mul_assoc h⁻¹ n h, ← mul_assoc h h⁻¹, mul_inv_cancel, one_mul, mul_assoc]
      rw [hmul, hf (g * h) (h⁻¹ * n * h) hconj]
  · intro x y f
    refine ⟨?_, ?_, ?_⟩
    · funext g
      simp [leftReg, rightReg, mul_assoc]
    · funext g
      simp [leftReg, mul_inv_rev, mul_assoc]
    · funext g
      simp [rightReg, mul_assoc]

private lemma card_ne_zero_in_charZero (Q k : Type) [Group Q] [Fintype Q] [Field k] [CharZero k] :
    (Fintype.card Q : k) ≠ 0 := by
  have : Nonempty Q := ⟨1⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private lemma haarAvg_surj_inflation (Q₁ Q₂ k : Type)
    [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k] [CharZero k]
    (π : Q₂ →* Q₁) (hsurj : Function.Surjective π) (f : Q₁ → k) :
    haarAvg (f ∘ π) = haarAvg f := by
  classical
  let _ : Fintype π.ker := Subtype.fintype (fun x : Q₂ => x ∈ π.ker)
  let s : Q₁ → Q₂ := fun y => (hsurj y).choose
  have hs : ∀ y : Q₁, π (s y) = y := fun y => (hsurj y).choose_spec
  let e : Q₁ × π.ker ≃ Q₂ :=
    { toFun := fun p => s p.1 * p.2.1
      invFun := fun x =>
        (π x, ⟨(s (π x))⁻¹ * x, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hs (π x), inv_mul_cancel]⟩)
      left_inv := fun ⟨y, ⟨z, hz⟩⟩ => by
        have hπ : π (s y * z) = y := by
          rw [map_mul, hs y, MonoidHom.mem_ker.mp hz, mul_one]
        apply Prod.ext
        · exact hπ
        · apply Subtype.ext
          dsimp
          rw [hπ, inv_mul_cancel_left]
      right_inv := fun x => by
        dsimp
        rw [mul_inv_cancel_left] }
  have hcard : Fintype.card Q₂ = Fintype.card Q₁ * Fintype.card π.ker := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
  have hsum : (∑ x : Q₂, f (π x)) = (Fintype.card π.ker : k) * ∑ y : Q₁, f y := by
    rw [← Equiv.sum_comp e (fun x => f (π x)), ← Finset.univ_product_univ, my_sum_product]
    have hinner : ∀ y : Q₁, (∑ z : π.ker, f (π (s y * z.1))) = (Fintype.card π.ker : k) * f y := by
      intro y
      have hconst : ∀ z : π.ker, f (π (s y * z.1)) = f y := by
        intro z
        rw [map_mul, hs y, MonoidHom.mem_ker.mp z.2, mul_one]
      rw [Finset.sum_congr rfl fun z _ => hconst z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [e]
    simp_rw [hinner, ← Finset.mul_sum]
  have hker_ne : (Fintype.card π.ker : k) ≠ 0 := card_ne_zero_in_charZero π.ker k
  unfold haarAvg
  change (Fintype.card Q₂ : k)⁻¹ * (∑ x : Q₂, f (π x)) = (Fintype.card Q₁ : k)⁻¹ * ∑ y : Q₁, f y
  rw [hcard, Nat.cast_mul, hsum, mul_inv]
  rw [mul_assoc (Fintype.card Q₁ : k)⁻¹, ← mul_assoc (Fintype.card π.ker : k)⁻¹,
    inv_mul_cancel₀ hker_ne, one_mul]

private lemma haarAvg_invariance (Q k : Type) [Group Q] [Fintype Q] [Field k] [CharZero k]
    (h : Q) (f : Q → k) :
    haarAvg (fun _ : Q => (1 : k)) = 1 ∧
    haarAvg (leftReg h f) = haarAvg f ∧
    haarAvg (rightReg h f) = haarAvg f ∧
    haarAvg (fun x : Q => f x⁻¹) = haarAvg f := by
  have hQ : (Fintype.card Q : k) ≠ 0 := card_ne_zero_in_charZero Q k
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold haarAvg
    simp [hQ]
  · unfold haarAvg leftReg
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) f
  · unfold haarAvg rightReg
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight h) f
  · unfold haarAvg
    congr 1
    exact Equiv.sum_comp (Equiv.inv Q) f

private lemma groupConv_assoc_aux (Q k : Type) [Group Q] [Fintype Q] [Field k]
    (f₁ f₂ f₃ : Q → k) :
    groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) := by
  funext x
  unfold groupConv
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [my_sum_comm (M := k)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hshift : (∑ z : Q, (Fintype.card Q : k)⁻¹ * (f₁ y * f₂ (y⁻¹ * z) * f₃ (z⁻¹ * x))) =
      ∑ w : Q, (Fintype.card Q : k)⁻¹ * (f₁ y * f₂ w * f₃ (w⁻¹ * (y⁻¹ * x))) := by
    refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun z => ?_
    change (Fintype.card Q : k)⁻¹ * (f₁ y * f₂ (y⁻¹ * z) * f₃ (z⁻¹ * x)) =
      (Fintype.card Q : k)⁻¹ * (f₁ y * f₂ (y⁻¹ * z) * f₃ ((y⁻¹ * z)⁻¹ * (y⁻¹ * x)))
    rw [mul_inv_rev, inv_inv, mul_assoc z⁻¹ y, mul_inv_cancel_left]
  calc ∑ z : Q, (Fintype.card Q : k)⁻¹ * (f₁ y * f₂ (y⁻¹ * z)) * f₃ (z⁻¹ * x)
      = ∑ z : Q, (Fintype.card Q : k)⁻¹ * (f₁ y * f₂ (y⁻¹ * z) * f₃ (z⁻¹ * x)) := by
          refine Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
    _ = ∑ w : Q, (Fintype.card Q : k)⁻¹ * (f₁ y * f₂ w * f₃ (w⁻¹ * (y⁻¹ * x))) := hshift
    _ = ∑ w : Q, f₁ y * ((Fintype.card Q : k)⁻¹ * (f₂ w * f₃ (w⁻¹ * (y⁻¹ * x)))) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_assoc (f₁ y), mul_left_comm (Fintype.card Q : k)⁻¹ (f₁ y)]

private lemma groupConv_leftReg_aux (Q k : Type) [Group Q] [Fintype Q] [Field k]
    (h : Q) (f₁ f₂ : Q → k) :
    leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ := by
  funext x
  unfold leftReg groupConv
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun y => ?_
  change f₁ y * f₂ (y⁻¹ * (h⁻¹ * x)) = f₁ (h⁻¹ * (h * y)) * f₂ ((h * y)⁻¹ * x)
  rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

private lemma groupConv_rightReg_aux (Q k : Type) [Group Q] [Fintype Q] [Field k]
    (h : Q) (f₁ f₂ : Q → k) :
    rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) := by
  funext x
  unfold rightReg groupConv
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp
  rw [mul_assoc]

private lemma groupConv_class_center_aux (Q k : Type) [Group Q] [Fintype Q] [Field k]
    (f₁ f₂ : Q → k) (hclass : IsClassFn f₁) :
    groupConv f₁ f₂ = groupConv f₂ f₁ := by
  funext x
  unfold groupConv
  congr 1
  let e : Q ≃ Q :=
    { toFun := fun y => y⁻¹ * x
      invFun := fun z => x * z⁻¹
      left_inv := fun y => by
        dsimp
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
      right_inv := fun z => by
        dsimp
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] }
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change f₁ y * f₂ (y⁻¹ * x) = f₂ (y⁻¹ * x) * f₁ ((y⁻¹ * x)⁻¹ * x)
  have h1 : f₁ y = f₁ ((y⁻¹ * x)⁻¹ * x) := by
    have hconj : (y⁻¹ * x)⁻¹ * x = x⁻¹ * y * (x⁻¹)⁻¹ := by
      rw [mul_inv_rev, inv_inv, inv_inv]
    rw [hconj, hclass x⁻¹ y]
  rw [h1, mul_comm]

private lemma groupConv_algebra_and_class_center (Q k : Type)
    [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
    (h : Q) (f₁ f₂ f₃ : Q → k) :
    groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) ∧
    groupConv convUnit f₁ = f₁ ∧
    groupConv f₁ convUnit = f₁ ∧
    leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ ∧
    rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) ∧
    (IsClassFn f₁ → groupConv f₁ f₂ = groupConv f₂ f₁) := by
  have hQ : (Fintype.card Q : k) ≠ 0 := card_ne_zero_in_charZero Q k
  refine ⟨groupConv_assoc_aux Q k f₁ f₂ f₃, ?_, ?_,
    groupConv_leftReg_aux Q k h f₁ f₂,
    groupConv_rightReg_aux Q k h f₁ f₂,
    groupConv_class_center_aux Q k f₁ f₂⟩
  · funext x
    unfold groupConv convUnit
    rw [Finset.sum_eq_single (1 : Q)]
    · simp only [↓reduceIte, inv_one, one_mul, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul]
    · intro y _ hy
      simp [hy]
    · intro h1
      exact absurd (Finset.mem_univ (1 : Q)) h1
  · funext x
    unfold groupConv convUnit
    rw [Finset.sum_eq_single x]
    · simp only [inv_mul_cancel, ↓reduceIte]
      rw [mul_left_comm, inv_mul_cancel₀ hQ, mul_one]
    · intro y _ hy
      have hne : y⁻¹ * x ≠ 1 := fun heq => hy (inv_mul_eq_one.mp heq)
      simp [hne]
    · intro hx
      exact absurd (Finset.mem_univ x) hx

private lemma plancherel_idempotent_theorems (Q k : Type) [Group Q] [Fintype Q] [Field k]
    (d : k) (χ : Q → k) (hd : d ≠ 0) (hclass : IsClassFn χ) (hschur : groupConv χ χ = d⁻¹ • χ) :
    groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ ∧
    (∀ f : Q → k, groupConv (plancherelIdem d χ) f = groupConv f (plancherelIdem d χ)) ∧
    (∀ (h : Q) (f : Q → k),
      leftReg h (groupConv (plancherelIdem d χ) f) =
        groupConv (plancherelIdem d χ) (leftReg h f) ∧
      rightReg h (groupConv (plancherelIdem d χ) f) =
        groupConv (plancherelIdem d χ) (rightReg h f)) ∧
    (∀ (d' : k) (ψ : Q → k), groupConv χ ψ = 0 →
      groupConv (plancherelIdem d χ) (plancherelIdem d' ψ) = 0) := by
  have hclass_idem : IsClassFn (plancherelIdem d χ) := by
    intro h x
    unfold plancherelIdem
    rw [hclass h x]
  have hcenter : ∀ f : Q → k, groupConv (plancherelIdem d χ) f = groupConv f (plancherelIdem d χ) :=
    fun f => groupConv_class_center_aux Q k (plancherelIdem d χ) f hclass_idem
  have hidem : groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ := by
    funext x
    have hx := congr_fun hschur x
    dsimp [groupConv, plancherelIdem] at hx ⊢
    calc (Fintype.card Q : k)⁻¹ * ∑ y : Q, (d * χ y) * (d * χ (y⁻¹ * x))
        = (d * d) * ((Fintype.card Q : k)⁻¹ * ∑ y : Q, χ y * χ (y⁻¹ * x)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_assoc d (χ y), mul_left_comm (χ y) d, ← mul_assoc d d,
              mul_left_comm (Fintype.card Q : k)⁻¹ (d * d)]
      _ = (d * d) * (d⁻¹ * χ x) := by rw [hx]
      _ = d * (d * d⁻¹) * χ x := by rw [mul_assoc d d, ← mul_assoc d d⁻¹, ← mul_assoc d]
      _ = d * 1 * χ x := by rw [mul_inv_cancel₀ hd]
      _ = d * χ x := by rw [mul_one]
  refine ⟨hidem, hcenter, ?_, ?_⟩
  · intro h f
    refine ⟨?_, groupConv_rightReg_aux Q k h (plancherelIdem d χ) f⟩
    rw [hcenter f, groupConv_leftReg_aux Q k h f (plancherelIdem d χ), ← hcenter (leftReg h f)]
  · intro d' ψ horth
    funext x
    have hx := congr_fun horth x
    dsimp [groupConv, plancherelIdem] at hx ⊢
    calc (Fintype.card Q : k)⁻¹ * ∑ y : Q, (d * χ y) * (d' * ψ (y⁻¹ * x))
        = (d * d') * ((Fintype.card Q : k)⁻¹ * ∑ y : Q, χ y * ψ (y⁻¹ * x)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_assoc d (χ y), mul_left_comm (χ y) d', ← mul_assoc d d',
              mul_left_comm (Fintype.card Q : k)⁻¹ (d * d')]
      _ = (d * d') * 0 := by rw [hx]
      _ = 0 := mul_zero _

private lemma plancherel_formula_and_deg_sq (Q k ι : Type)
    [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k] [Fintype ι]
    (d : ι → k) (χ : ι → Q → k)
    (hcomp : (∑ i : ι, plancherelIdem (d i) (χ i)) = convUnit) :
    (∀ f : Q → k, f 1 = ∑ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹)) ∧
    ((∀ i : ι, χ i 1 = d i) → (∑ i : ι, d i * d i) = (Fintype.card Q : k)) := by
  refine ⟨?_, ?_⟩
  · intro f
    have hunit : groupConv convUnit f 1 = f 1 := by
      have h := (groupConv_algebra_and_class_center Q k 1 f f f).2.1
      exact congr_fun h 1
    rw [← hunit, ← hcomp]
    unfold groupConv haarAvg plancherelIdem
    simp only [Finset.sum_apply, mul_one, Finset.sum_mul, Finset.mul_sum]
    rw [my_sum_comm (M := k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc (d i), mul_left_comm (Fintype.card Q : k)⁻¹ (d i)]
  · intro hdim
    have h1 := congr_fun hcomp (1 : Q)
    simp only [Finset.sum_apply, plancherelIdem, convUnit, ↓reduceIte] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => by rw [hdim i]

private lemma inflation_conv_and_idem (Q₁ Q₂ k : Type)
    [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k] [CharZero k]
    (π : Q₂ →* Q₁) (hsurj : Function.Surjective π) :
    (∀ f₁ f₂ : Q₁ → k, groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π) ∧
    (∀ (d : k) (χ : Q₁ → k),
      groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ →
      groupConv (plancherelIdem d (χ ∘ π)) (plancherelIdem d (χ ∘ π)) =
        plancherelIdem d (χ ∘ π) ∧ (χ ∘ π) 1 = χ 1) := by
  have hconv : ∀ f₁ f₂ : Q₁ → k, groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π := by
    intro f₁ f₂
    funext x
    have havg := haarAvg_surj_inflation Q₁ Q₂ k π hsurj (fun y => f₁ y * f₂ (y⁻¹ * π x))
    unfold haarAvg at havg
    unfold groupConv
    change (Fintype.card Q₂ : k)⁻¹ * ∑ y : Q₂, f₁ (π y) * f₂ (π (y⁻¹ * x)) =
      (Fintype.card Q₁ : k)⁻¹ * ∑ y : Q₁, f₁ y * f₂ (y⁻¹ * π x)
    have hrewrite : (∑ y : Q₂, f₁ (π y) * f₂ (π (y⁻¹ * x))) =
        ∑ y : Q₂, (fun z => f₁ z * f₂ (z⁻¹ * π x)) (π y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, map_inv]
    rw [hrewrite]
    exact havg
  refine ⟨hconv, fun d χ hidem => ?_⟩
  have hcomp_eq : plancherelIdem d (χ ∘ π) = (plancherelIdem d χ) ∘ π := rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp_eq, hconv, hidem]
  · change χ (π 1) = χ 1
    rw [map_one]

end OMA.S_mo_369217.Proof

theorem OMA.solution : type_of% @OMA.S_mo_369217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_369217.Proof.smooth_subalgebra_and_reg
  · exact OMA.S_mo_369217.Proof.haarAvg_surj_inflation
  · exact OMA.S_mo_369217.Proof.haarAvg_invariance
  · exact OMA.S_mo_369217.Proof.groupConv_algebra_and_class_center
  · exact OMA.S_mo_369217.Proof.plancherel_idempotent_theorems
  · exact OMA.S_mo_369217.Proof.plancherel_formula_and_deg_sq
  · exact OMA.S_mo_369217.Proof.inflation_conv_and_idem
