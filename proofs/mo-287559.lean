import OMAStatements.S_mo_287559
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm

open OMA.S_mo_287559

namespace OMA.P_mo_287559

private theorem card_centralizer_involution_ge_two {G : Type} [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) :
    2 ≤ Nat.card (Subgroup.centralizer ({t} : Set G)) := by
  classical
  let H := Subgroup.centralizer ({t} : Set G)
  have h1 : (1 : G) ∈ H := H.one_mem
  have htH : t ∈ H := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
  let f : Bool → H := fun b => if b then ⟨1, h1⟩ else ⟨t, htH⟩
  have hf : Function.Injective f := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; exact ht1 (congrArg Subtype.val hb)
    · exfalso; exact ht1 (congrArg Subtype.val hb).symm
    · rfl
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_bool, ← Nat.card_eq_fintype_card] at hc
  exact hc

private theorem card_involutions_ge_index {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (t : G) (ht2 : t * t = 1) (ht1 : t ≠ 1) :
    (Subgroup.centralizer ({t} : Set G)).index ≤
      (Finset.univ.filter (fun x : G => x * x = 1 ∧ x ≠ 1)).card := by
  classical
  let H := Subgroup.centralizer ({t} : Set G)
  let I : Finset G := Finset.univ.filter (fun x : G => x * x = 1 ∧ x ≠ 1)
  have hwd : ∀ a b : G, (QuotientGroup.leftRel H) a b → a * t * a⁻¹ = b * t * b⁻¹ := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hcomm : t * (a⁻¹ * b) = (a⁻¹ * b) * t := Subgroup.mem_centralizer_iff.mp hab t rfl
    calc a * t * a⁻¹
        = a * t * a⁻¹ * (b * b⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = a * (t * (a⁻¹ * b)) * b⁻¹ := by simp only [mul_assoc]
      _ = a * ((a⁻¹ * b) * t) * b⁻¹ := by rw [hcomm]
      _ = (a * a⁻¹) * b * t * b⁻¹ := by simp only [mul_assoc]
      _ = b * t * b⁻¹ := by rw [mul_inv_cancel, one_mul]
  let φ : (G ⧸ H) → G := Quotient.lift (fun a : G => a * t * a⁻¹) hwd
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) hq
    change a * t * a⁻¹ = b * t * b⁻¹ at hab
    rw [QuotientGroup.eq]
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    calc t * (a⁻¹ * b)
        = (a⁻¹ * a) * t * a⁻¹ * b := by simp only [inv_mul_cancel, one_mul, mul_assoc]
      _ = a⁻¹ * (a * t * a⁻¹) * b := by simp only [mul_assoc]
      _ = a⁻¹ * (b * t * b⁻¹) * b := by rw [hab]
      _ = a⁻¹ * b * t * (b⁻¹ * b) := by simp only [mul_assoc]
      _ = a⁻¹ * b * t := by rw [inv_mul_cancel, mul_one]
  have hmem : ∀ q : G ⧸ H, φ q ∈ I := by
    intro q
    refine Quotient.inductionOn q (fun a => ?_)
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    change (a * t * a⁻¹) * (a * t * a⁻¹) = 1 ∧ a * t * a⁻¹ ≠ 1
    refine ⟨?_, ?_⟩
    · calc (a * t * a⁻¹) * (a * t * a⁻¹)
          = a * t * (a⁻¹ * a) * t * a⁻¹ := by simp only [mul_assoc]
        _ = a * (t * t) * a⁻¹ := by rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
        _ = a * 1 * a⁻¹ := by rw [ht2]
        _ = 1 := by rw [mul_one, mul_inv_cancel]
    · intro h
      apply ht1
      calc t = (a⁻¹ * a) * t * (a⁻¹ * a) := by rw [inv_mul_cancel, one_mul, mul_one]
        _ = a⁻¹ * (a * t * a⁻¹) * a := by simp only [mul_assoc]
        _ = a⁻¹ * 1 * a := by rw [h]
        _ = 1 := by rw [mul_one, inv_mul_cancel]
  let ψ : (G ⧸ H) → I := fun q => ⟨φ q, hmem q⟩
  have hψ_inj : Function.Injective ψ := fun q₁ q₂ h => hinj (congrArg Subtype.val h)
  have hcard : Fintype.card (G ⧸ H) ≤ Fintype.card I := Fintype.card_le_of_injective ψ hψ_inj
  rw [Fintype.card_coe] at hcard
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hcard

private theorem fiber_card_le_centralizer {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I : Finset G) (hI : ∀ a ∈ I, a * a = 1) (x : G) :
    ((I ×ˢ I).filter (fun p => p.1 ≠ p.2 ∧ p.1 * p.2 = x)).card ≤
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  classical
  let F := (I ×ˢ I).filter (fun p => p.1 ≠ p.2 ∧ p.1 * p.2 = x)
  by_cases hne : F.Nonempty
  · rcases hne with ⟨⟨a₀, b₀⟩, h₀⟩
    simp only [F, Finset.mem_filter, Finset.mem_product] at h₀
    have ha₀2 : a₀ * a₀ = 1 := hI a₀ h₀.1.1
    have hb₀2 : b₀ * b₀ = 1 := hI b₀ h₀.1.2
    have hinv_eq : ∀ a b : G, a * a = 1 → b * b = 1 → a * b = x → a * x = x⁻¹ * a := by
      intro a b ha2 hb2 hab
      have hxinv : x⁻¹ = b * a := by
        apply inv_eq_of_mul_eq_one_right
        calc x * (b * a) = (a * b) * (b * a) := by rw [hab]
          _ = a * (b * b) * a := by simp only [mul_assoc]
          _ = a * 1 * a := by rw [hb2]
          _ = a * a := by rw [mul_one]
          _ = 1 := ha2
      calc a * x = a * (a * b) := by rw [hab]
        _ = (a * a) * b := by rw [mul_assoc]
        _ = b := by rw [ha2, one_mul]
        _ = b * (a * a) := by rw [ha2, mul_one]
        _ = (b * a) * a := by rw [mul_assoc]
        _ = x⁻¹ * a := by rw [hxinv]
    have ha₀_inv : x * a₀ = a₀ * x⁻¹ := by
      have h1 : a₀ * x = x⁻¹ * a₀ := hinv_eq a₀ b₀ ha₀2 hb₀2 h₀.2.2
      calc x * a₀ = (a₀ * a₀) * x * a₀ := by rw [ha₀2, one_mul]
        _ = a₀ * (a₀ * x) * a₀ := by simp only [mul_assoc]
        _ = a₀ * (x⁻¹ * a₀) * a₀ := by rw [h1]
        _ = a₀ * x⁻¹ * (a₀ * a₀) := by simp only [mul_assoc]
        _ = a₀ * x⁻¹ := by rw [ha₀2, mul_one]
    let ψ : F → Subgroup.centralizer ({x} : Set G) := fun p =>
      ⟨a₀ * p.1.1, by
        have hp := p.2
        simp only [F, Finset.mem_filter, Finset.mem_product] at hp
        have ha2 : p.1.1 * p.1.1 = 1 := hI p.1.1 hp.1.1
        have hb2 : p.1.2 * p.1.2 = 1 := hI p.1.2 hp.1.2
        have ha_inv : p.1.1 * x = x⁻¹ * p.1.1 := hinv_eq p.1.1 p.1.2 ha2 hb2 hp.2.2
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        calc x * (a₀ * p.1.1)
            = (x * a₀) * p.1.1 := by rw [mul_assoc]
          _ = (a₀ * x⁻¹) * p.1.1 := by rw [ha₀_inv]
          _ = a₀ * (x⁻¹ * p.1.1) := by rw [mul_assoc]
          _ = a₀ * (p.1.1 * x) := by rw [ha_inv]
          _ = (a₀ * p.1.1) * x := by rw [mul_assoc]⟩
    have hψ_inj : Function.Injective ψ := by
      intro p₁ p₂ h
      have ha : a₀ * p₁.1.1 = a₀ * p₂.1.1 := congrArg Subtype.val h
      have ha' : p₁.1.1 = p₂.1.1 := mul_left_cancel ha
      have hp₁ := p₁.2
      have hp₂ := p₂.2
      simp only [F, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hb : p₁.1.2 = p₂.1.2 := by
        have hmul : p₁.1.1 * p₁.1.2 = p₁.1.1 * p₂.1.2 := by rw [hp₁.2.2, ← hp₂.2.2, ha']
        exact mul_left_cancel hmul
      exact Subtype.ext (Prod.ext ha' hb)
    have hcard := Fintype.card_le_of_injective ψ hψ_inj
    rw [Fintype.card_coe] at hcard
    rw [Nat.card_eq_fintype_card]
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change F.card ≤ _
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

private theorem sum_le_card_mul {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → Nat) (M : Nat) (h : ∀ a ∈ s, f a ≤ M) :
    ∑ a ∈ s, f a ≤ s.card * M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
    have h1 : f a ≤ M := h a (Finset.mem_insert_self a s)
    have h2 : ∑ b ∈ s, f b ≤ s.card * M :=
      ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    omega

private theorem part1_fintype {G : Type} [Group G] [Fintype G] [DecidableEq G] (t : G)
    (ht2 : t * t = 1) (ht1 : t ≠ 1)
    (h2n : 2 * Nat.card (Subgroup.centralizer ({t} : Set G)) ≤ Nat.card G) :
    ∃ x : G, x ≠ 1 ∧
      (Subgroup.centralizer ({x} : Set G)).index <
        2 * (Nat.card (Subgroup.centralizer ({t} : Set G))) ^ 2 := by
  let n := Nat.card (Subgroup.centralizer ({t} : Set G))
  let g := Nat.card G
  let H := Subgroup.centralizer ({t} : Set G)
  let I : Finset G := Finset.univ.filter (fun x : G => x * x = 1 ∧ x ≠ 1)
  have hI_card : H.index ≤ I.card := card_involutions_ge_index t ht2 ht1
  have hlag : H.index * n = g := Subgroup.index_mul_card H
  have hIn : g ≤ I.card * n := by
    calc g = H.index * n := hlag.symm
      _ ≤ I.card * n := Nat.mul_le_mul_right n hI_card
  have hn2 : 2 ≤ n := card_centralizer_involution_ge_two t ht1
  let S : Finset (G × G) := (I ×ˢ I).filter (fun p => p.1 ≠ p.2)
  let T : Finset G := Finset.univ.erase (1 : G)
  have hS_card : S.card = I.card * (I.card - 1) := by
    let D : Finset (G × G) := I.image (fun a => (a, a))
    have hD_sub : D ⊆ I ×ˢ I := by
      intro p hp
      simp only [D, Finset.mem_image] at hp
      rcases hp with ⟨a, ha, rfl⟩
      exact Finset.mem_product.mpr ⟨ha, ha⟩
    have hS_sdiff : S = (I ×ˢ I) \ D := by
      ext ⟨a, b⟩
      simp only [S, D, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne⟩
        refine ⟨⟨ha, hb⟩, ?_⟩
        rintro ⟨c, _, rfl, hcb⟩
        exact hne hcb
      · rintro ⟨⟨ha, hb⟩, hnd⟩
        refine ⟨⟨ha, hb⟩, ?_⟩
        intro hab
        subst hab
        exact hnd ⟨a, ha, rfl, rfl⟩
    have hD_card : D.card = I.card :=
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
    rw [hS_sdiff, Finset.card_sdiff_of_subset hD_sub, Finset.card_product, hD_card]
    have hIpos : 1 ≤ I.card := by
      have : t ∈ I := by simp [I, ht2, ht1]
      exact Finset.card_pos.mpr ⟨t, this⟩
    have hmul_sub : I.card * (I.card - 1) + I.card = I.card * I.card := by
      calc I.card * (I.card - 1) + I.card
          = I.card * (I.card - 1) + I.card * 1 := by rw [mul_one]
        _ = I.card * (I.card - 1 + 1) := by rw [← Nat.mul_add]
        _ = I.card * I.card := by rw [Nat.sub_add_cancel hIpos]
    omega
  have hT_card : T.card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ T := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, I, Finset.mem_univ, true_and] at hp
    simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
    intro hmul
    apply hp.2
    calc p.1 = p.1 * 1 := (mul_one _).symm
      _ = p.1 * (p.2 * p.2) := by rw [hp.1.2.1]
      _ = (p.1 * p.2) * p.2 := by rw [mul_assoc]
      _ = 1 * p.2 := by rw [hmul]
      _ = p.2 := one_mul _
  have hsum : S.card = ∑ x ∈ T, (S.filter (fun p => p.1 * p.2 = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hTne : T.Nonempty := ⟨t, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ _⟩⟩
  rcases T.exists_max_image (fun x => (S.filter (fun p => p.1 * p.2 = x)).card) hTne with
    ⟨x, hxT, hmax⟩
  have hxcard : S.card ≤ T.card * (S.filter (fun p => p.1 * p.2 = x)).card := by
    rw [hsum]
    exact sum_le_card_mul T (fun y => (S.filter (fun p => p.1 * p.2 = y)).card)
      (S.filter (fun p => p.1 * p.2 = x)).card hmax
  have hx1 : x ≠ 1 := (Finset.mem_erase.mp hxT).1
  have hfib_eq : S.filter (fun p => p.1 * p.2 = x) =
      (I ×ˢ I).filter (fun p => p.1 ≠ p.2 ∧ p.1 * p.2 = x) := by
    ext p
    simp only [S, Finset.mem_filter]
    tauto
  have hI_sq : ∀ a ∈ I, a * a = 1 := fun a ha => (Finset.mem_filter.mp ha).2.1
  have hfib_le : (S.filter (fun p => p.1 * p.2 = x)).card ≤
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    rw [hfib_eq]
    exact fiber_card_le_centralizer I hI_sq x
  let Hx := Subgroup.centralizer ({x} : Set G)
  let c := Nat.card Hx
  have hbound : I.card * (I.card - 1) ≤ (g - 1) * c := by
    calc I.card * (I.card - 1) = S.card := hS_card.symm
      _ ≤ T.card * (S.filter (fun p => p.1 * p.2 = x)).card := hxcard
      _ = (g - 1) * (S.filter (fun p => p.1 * p.2 = x)).card := by rw [hT_card]
      _ ≤ (g - 1) * c := Nat.mul_le_mul_left (g - 1) hfib_le
  have hI1 : 1 ≤ I.card := by
    have : t ∈ I := by simp [I, ht2, ht1]
    exact Finset.card_pos.mpr ⟨t, this⟩
  have hgx : g < 2 * n ^ 2 * c := by
    have hg4 : 4 ≤ g := by omega
    have h1 : g * (g - n) ≤ n ^ 2 * (I.card * (I.card - 1)) := by
      have hsub : g - n ≤ (I.card - 1) * n := by
        have : n + (I.card - 1) * n = I.card * n := by
          calc n + (I.card - 1) * n
              = 1 * n + (I.card - 1) * n := by rw [one_mul]
            _ = (1 + (I.card - 1)) * n := by rw [← Nat.add_mul]
            _ = I.card * n := by rw [Nat.add_sub_of_le hI1]
        omega
      calc g * (g - n)
          ≤ (I.card * n) * ((I.card - 1) * n) := Nat.mul_le_mul hIn hsub
        _ = n ^ 2 * (I.card * (I.card - 1)) := by
          simp only [sq, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h2 : g * (g - n) ≤ n ^ 2 * ((g - 1) * c) :=
      le_trans h1 (Nat.mul_le_mul_left (n ^ 2) hbound)
    have h3 : g * g ≤ 2 * (g * (g - n)) := by
      have h2gn : g ≤ 2 * (g - n) := by omega
      calc g * g ≤ g * (2 * (g - n)) := Nat.mul_le_mul_left g h2gn
        _ = 2 * (g * (g - n)) := by
          simp only [Nat.mul_left_comm]
    have h4 : g * (g - 1) < g * g :=
      Nat.mul_lt_mul_of_pos_left (by omega : g - 1 < g) (by omega : 0 < g)
    have h5 : g * (g - 1) < (2 * n ^ 2 * c) * (g - 1) := by
      calc g * (g - 1) < g * g := h4
        _ ≤ 2 * (g * (g - n)) := h3
        _ ≤ 2 * (n ^ 2 * ((g - 1) * c)) := Nat.mul_le_mul_left 2 h2
        _ = (2 * n ^ 2 * c) * (g - 1) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.lt_of_mul_lt_mul_right h5
  have hlagx : Hx.index * c = g := Subgroup.index_mul_card Hx
  have hidx_lt : Hx.index < 2 * n ^ 2 := by
    rw [← hlagx] at hgx
    exact Nat.lt_of_mul_lt_mul_right hgx
  exact ⟨x, hx1, hidx_lt⟩

private theorem part1 :
    ∀ (G : Type) [Group G] [Finite G] (t : G),
      t * t = 1 → t ≠ 1 →
      let n := Nat.card (Subgroup.centralizer ({t} : Set G))
      2 * n ≤ Nat.card G →
      ∃ x : G, x ≠ 1 ∧ (Subgroup.centralizer ({x} : Set G)).index < 2 * n ^ 2 :=
  fun G _ _ t ht2 ht1 h2n =>
    @part1_fintype G _ (Fintype.ofFinite G) (Classical.decEq G) t ht2 ht1 h2n

private theorem part2_fintype {G : Type} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
    (t : G) (ht2 : t * t = 1) (ht1 : t ≠ 1) :
    Nat.card G ≤ (2 * (Nat.card (Subgroup.centralizer ({t} : Set G))) ^ 2).factorial := by
  let n := Nat.card (Subgroup.centralizer ({t} : Set G))
  let H := Subgroup.centralizer ({t} : Set G)
  have hn2 : 2 ≤ n := card_centralizer_involution_ge_two t ht1
  by_cases hsmall : Nat.card G < 2 * n
  · have hle1 : 2 * n ≤ 2 * n ^ 2 := by
      have : n ≤ n * n := Nat.le_mul_self n
      rw [sq]
      omega
    have hle2 : 2 * n ^ 2 ≤ (2 * n ^ 2).factorial := Nat.self_le_factorial _
    exact le_trans (le_of_lt hsmall) (le_trans hle1 hle2)
  · push Not at hsmall
    rcases part1_fintype t ht2 ht1 hsmall with ⟨x, hx1, hidx⟩
    let Hx := Subgroup.centralizer ({x} : Set G)
    have hHx_ne_top : Hx ≠ ⊤ := by
      intro htop
      have hxZ : x ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hg : g ∈ Hx := by rw [htop]; trivial
        exact (Subgroup.mem_centralizer_iff.mp hg x rfl).symm
      have hZ_ne_bot : Subgroup.center G ≠ ⊥ := by
        intro hbot
        rw [hbot, Subgroup.mem_bot] at hxZ
        exact hx1 hxZ
      have hZ_top : Subgroup.center G = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance).resolve_left
          hZ_ne_bot
      have hH_top : H = ⊤ := by
        ext g
        simp only [Subgroup.mem_top, iff_true, H, Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have hgZ : g ∈ Subgroup.center G := by rw [hZ_top]; trivial
        exact Subgroup.mem_center_iff.mp hgZ t
      have hneq : n = Nat.card G := by
        change Nat.card H = Nat.card G
        rw [hH_top, Nat.card_congr Subgroup.topEquiv.toEquiv]
      omega
    let φ : G →* Equiv.Perm (G ⧸ Hx) := MulAction.toPermHom G (G ⧸ Hx)
    have hker_le : φ.ker ≤ Hx := by
      intro g hg
      have hfix : φ g ((1 : G) : G ⧸ Hx) = ((1 : G) : G ⧸ Hx) := by
        rw [MonoidHom.mem_ker.mp hg]
        rfl
      change ((g * 1 : G) : G ⧸ Hx) = ((1 : G) : G ⧸ Hx) at hfix
      rw [mul_one, QuotientGroup.eq] at hfix
      simpa using Hx.inv_mem hfix
    have hker_ne_top : φ.ker ≠ ⊤ := by
      intro htop
      apply hHx_ne_top
      exact top_unique (htop ▸ hker_le)
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    classical
    have hcard_le : Fintype.card G ≤ Fintype.card (Equiv.Perm (G ⧸ Hx)) :=
      Fintype.card_le_of_injective φ hinj
    rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card] at hcard_le
    exact le_trans hcard_le (Nat.factorial_le hidx.le)

private theorem part2 :
    ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (t : G),
      t * t = 1 → t ≠ 1 →
      let n := Nat.card (Subgroup.centralizer ({t} : Set G))
      Nat.card G ≤ (2 * n ^ 2).factorial :=
  fun G _ _ _ t ht2 ht1 =>
    @part2_fintype G _ (Fintype.ofFinite G) (Classical.decEq G) _ t ht2 ht1

end OMA.P_mo_287559

theorem OMA.solution : type_of% @OMA.S_mo_287559.main :=
  ⟨OMA.P_mo_287559.part1, OMA.P_mo_287559.part2⟩
