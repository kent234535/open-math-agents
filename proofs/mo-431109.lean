import OMAStatements.S_mo_431109
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_mo_431109

open OMA.S_mo_431109

/-! ### Part 1: Finite-dimensional coalgebra cobar complex, duality with `HH^*(A^*, M)`, and cointegral vanishing -/

private lemma convMul_assoc {k : Type*} [CommRing k] {m : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε u : Fin m → k} (hcoalg : isCoalg Δ ε u)
    (φ ψ χ : Fin m → k) :
    convMul Δ (convMul Δ φ ψ) χ = convMul Δ φ (convMul Δ ψ χ) := by
  funext i
  unfold convMul
  calc
    ∑ s : Fin m, ∑ c : Fin m, Δ i s c * (∑ a : Fin m, ∑ b : Fin m, Δ s a b * φ a * ψ b) * χ c
      = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          (∑ s : Fin m, Δ i s c * Δ s a b) * φ a * ψ b * χ c := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext c
          rw [Finset.sum_comm]
          arg 2; ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          (∑ s : Fin m, Δ i a s * Δ s b c) * φ a * ψ b * χ c := by
        simp_rw [hcoalg.1]
    _ = ∑ a : Fin m, ∑ s : Fin m, Δ i a s * φ a *
          (∑ b : Fin m, ∑ c : Fin m, Δ s b c * ψ b * χ c) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_rhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
          arg 2; ext b
          rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro s _
        ring

private lemma convMul_one_left {k : Type*} [CommRing k] {m : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε u : Fin m → k} (hcoalg : isCoalg Δ ε u)
    (φ : Fin m → k) : convMul Δ ε φ = φ := by
  funext i
  unfold convMul
  rw [Finset.sum_comm]
  calc
    ∑ a : Fin m, ∑ s : Fin m, Δ i s a * ε s * φ a
      = ∑ a : Fin m, (∑ s : Fin m, Δ i s a * ε s) * φ a := by
        simp_rw [Finset.sum_mul]
    _ = ∑ a : Fin m, (if i = a then (1 : k) else 0) * φ a := by
        simp_rw [hcoalg.2.1]
    _ = φ i := by simp

private lemma convMul_one_right {k : Type*} [CommRing k] {m : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε u : Fin m → k} (hcoalg : isCoalg Δ ε u)
    (φ : Fin m → k) : convMul Δ φ ε = φ := by
  funext i
  unfold convMul
  calc
    ∑ a : Fin m, ∑ s : Fin m, Δ i a s * φ a * ε s
      = ∑ a : Fin m, (∑ s : Fin m, Δ i a s * ε s) * φ a := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro s _
        ring
    _ = ∑ a : Fin m, (if i = a then (1 : k) else 0) * φ a := by
        simp_rw [hcoalg.2.2.1]
    _ = φ i := by simp

private lemma leftDualAct_mul {k : Type*} [CommRing k] {m r : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε : Fin m → k}
    {ρ : Fin r → Fin r → Fin m → k} (hcomod : isRightComod Δ ε ρ)
    (φ ψ : Fin m → k) (v : Fin r → k) :
    leftDualAct ρ (convMul Δ φ ψ) v = leftDualAct ρ φ (leftDualAct ρ ψ v) := by
  funext s
  unfold leftDualAct convMul
  calc
    ∑ p : Fin r, ∑ c : Fin m, (∑ b : Fin m, ∑ a : Fin m, Δ c b a * φ b * ψ a) * ρ p s c * v p
      = ∑ p : Fin r, ∑ b : Fin m, ∑ a : Fin m,
          (∑ c : Fin m, ρ p s c * Δ c b a) * φ b * ψ a * v p := by
        apply Finset.sum_congr rfl; intro p _
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _
        ring
    _ = ∑ p : Fin r, ∑ b : Fin m, ∑ a : Fin m,
          (∑ q : Fin r, ρ p q a * ρ q s b) * φ b * ψ a * v p := by
        simp_rw [← hcomod.1]
    _ = ∑ q : Fin r, ∑ b : Fin m, φ b * ρ q s b *
          (∑ p : Fin r, ∑ a : Fin m, ψ a * ρ p q a * v p) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs =>
          arg 2; ext p
          rw [Finset.sum_comm]
          arg 2; ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
          arg 2; ext q
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro a _
        ring

private lemma leftDualAct_one {k : Type*} [CommRing k] {m r : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε : Fin m → k}
    {ρ : Fin r → Fin r → Fin m → k} (hcomod : isRightComod Δ ε ρ)
    (v : Fin r → k) : leftDualAct ρ ε v = v := by
  funext s
  unfold leftDualAct
  calc
    ∑ p : Fin r, ∑ a : Fin m, ε a * ρ p s a * v p
      = ∑ p : Fin r, (∑ a : Fin m, ρ p s a * ε a) * v p := by
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        ring
    _ = ∑ p : Fin r, (if p = s then (1 : k) else 0) * v p := by
        simp_rw [hcomod.2]
    _ = v s := by simp

private lemma rightTrivAct_mul {k : Type*} [CommRing k] {m r : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε u : Fin m → k} (hcoalg : isCoalg Δ ε u)
    (v : Fin r → k) (φ ψ : Fin m → k) :
    rightTrivAct u v (convMul Δ φ ψ) = rightTrivAct u (rightTrivAct u v φ) ψ := by
  funext s
  unfold rightTrivAct convMul
  have hscalar : ∑ c : Fin m, (∑ b : Fin m, ∑ a : Fin m, Δ c b a * φ b * ψ a) * u c =
      (∑ a : Fin m, ψ a * u a) * (∑ b : Fin m, φ b * u b) := by
    calc
      ∑ c : Fin m, (∑ b : Fin m, ∑ a : Fin m, Δ c b a * φ b * ψ a) * u c
        = ∑ b : Fin m, ∑ a : Fin m, (∑ c : Fin m, u c * Δ c b a) * φ b * ψ a := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro c _
          ring
      _ = ∑ b : Fin m, ∑ a : Fin m, (u b * u a) * φ b * ψ a := by
          simp_rw [hcoalg.2.2.2.1]
      _ = (∑ a : Fin m, ψ a * u a) * (∑ b : Fin m, φ b * u b) := by
          rw [Finset.sum_mul_sum, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro a _
          ring
  rw [hscalar]; ring

private lemma leftDualAct_rightTrivAct {k : Type*} [CommRing k] {m r : ℕ}
    (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (φ ψ : Fin m → k) (v : Fin r → k) :
    leftDualAct ρ φ (rightTrivAct u v ψ) = rightTrivAct u (leftDualAct ρ φ v) ψ := by
  funext s
  unfold leftDualAct rightTrivAct
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro a _
  ring

private lemma cobarDiff_zero_iff {k : Type*} [CommRing k] {m r : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k)
    (ρ : Fin r → Fin r → Fin m → k) (v : Fin r → k) :
    cobarDiff Δ u ρ 0 (fun _ => v) = 0 ↔
      ∀ (a : Fin m) (s : Fin r), ∑ p : Fin r, ρ p s a * v p = u a * v s := by
  constructor
  · intro h a s
    have hv := congr_fun (congr_fun h (fun _ => a)) s
    unfold cobarDiff at hv
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one,
      neg_mul, one_mul, Pi.zero_apply] at hv
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hv)
  · intro h
    funext β s
    unfold cobarDiff
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one,
      neg_mul, one_mul, Pi.zero_apply]
    have h0 : β (Fin.last 0) = β 0 := rfl
    rw [h0, h (β 0) s, add_neg_cancel]

private lemma dualEvalMap_inj {k : Type*} [CommRing k] {m r : ℕ} (n : ℕ)
    (c₁ c₂ : (Fin n → Fin m) → Fin r → k)
    (h : dualEvalMap n c₁ = dualEvalMap n c₂) : c₁ = c₂ := by
  funext α s
  let φs : Fin n → Fin m → k := fun t x => if x = α t then 1 else 0
  have hev := congr_fun (congr_fun h φs) s
  have hval : ∀ c : (Fin n → Fin m) → Fin r → k, dualEvalMap n c φs s = c α s := by
    intro c
    unfold dualEvalMap
    rw [Finset.sum_eq_single α]
    · simp [φs]
    · intro α' _ hne
      have hex : ∃ t : Fin n, α' t ≠ α t := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨t, ht⟩
      have hprod : (∏ i : Fin n, φs i (α' i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [φs, ht])
      rw [hprod, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
  rw [hval c₁, hval c₂] at hev
  exact hev

private def expandIdx {α : Type*} {n : ℕ} (j : Fin n) (αf : Fin n → α) (b₁ b₂ : α)
    (t : Fin (n + 1)) : α :=
  if h1 : t.val < j.val then αf ⟨t.val, by omega⟩
  else if t.val = j.val then b₁
  else if t.val = j.val + 1 then b₂
  else αf ⟨t.val - 1, by omega⟩

private lemma contractIdx_expandIdx {α : Type*} {n : ℕ} (j : Fin n) (αf : Fin n → α) (b₁ b₂ : α) :
    contractIdx j (expandIdx j αf b₁ b₂) (αf j) = αf := by
  funext t
  unfold contractIdx expandIdx
  by_cases h1 : t.val < j.val
  · simp [h1]
  · by_cases h2 : t.val = j.val
    · have ht : t = j := Fin.ext h2
      simp [ht]
    · have hlt1 : ¬t.val + 1 < j.val := by omega
      have hne1 : t.val + 1 ≠ j.val := by omega
      simp [h1, h2, hlt1, hne1]

private lemma expandIdx_contractIdx {α : Type*} {n : ℕ} (j : Fin n)
    (β : Fin (n + 1) → α) (a : α) :
    expandIdx j (contractIdx j β a) (β j.castSucc) (β j.succ) = β := by
  funext t
  unfold expandIdx contractIdx
  by_cases h1 : t.val < j.val
  · simp [h1]
  · by_cases h2 : t.val = j.val
    · have ht : t = j.castSucc := Fin.ext h2
      simp [ht]
    · by_cases h3 : t.val = j.val + 1
      · have ht : t = j.succ := Fin.ext h3
        simp [ht]
      · have hlt : ¬t.val - 1 < j.val := by omega
        have hne : t.val - 1 ≠ j.val := by omega
        have hadd : t.val - 1 + 1 = t.val := by omega
        simp [h1, h2, h3, hlt, hne, hadd]

private lemma prod_expandIdx {k : Type*} [CommRing k] {m n : ℕ} (j : Fin n)
    (φs : Fin (n + 1) → Fin m → k) (αf : Fin n → Fin m) (b₁ b₂ : Fin m) :
    (∏ t : Fin (n + 1), φs t (expandIdx j αf b₁ b₂ t)) =
      φs j.castSucc b₁ * φs j.succ b₂ *
        ∏ t ∈ Finset.univ.erase j,
          (contractIdx j φs (convMul (fun _ _ _ => (0 : k)) (φs j.castSucc) (φs j.succ))) t (αf t) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j.castSucc)]
  have hsucc_mem : j.succ ∈ Finset.univ.erase j.castSucc := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h; have := congr_arg Fin.val h; simp at this
  rw [← Finset.mul_prod_erase _ _ hsucc_mem]
  have h1 : expandIdx j αf b₁ b₂ j.castSucc = b₁ := by
    unfold expandIdx; simp
  have h2 : expandIdx j αf b₁ b₂ j.succ = b₂ := by
    unfold expandIdx; simp [show ¬j.val + 1 < j.val by omega]
  rw [h1, h2, ← mul_assoc]
  congr 1
  refine Finset.prod_bij (fun t _ =>
      if h : t.val < j.val then (⟨t.val, by omega⟩ : Fin n) else ⟨t.val - 1, by omega⟩)
    ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
    have ht1 : t.val ≠ j.val := fun h => ht.2 (Fin.ext h)
    have ht2 : t.val ≠ j.val + 1 := fun h => ht.1 (Fin.ext h)
    split_ifs with h
    · intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    · intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht₁ ht₂
    have h1a : t₁.val ≠ j.val := fun h => ht₁.2 (Fin.ext h)
    have h1b : t₁.val ≠ j.val + 1 := fun h => ht₁.1 (Fin.ext h)
    have h2a : t₂.val ≠ j.val := fun h => ht₂.2 (Fin.ext h)
    have h2b : t₂.val ≠ j.val + 1 := fun h => ht₂.1 (Fin.ext h)
    apply Fin.ext
    have hv := congr_arg Fin.val heq
    split_ifs at hv <;> dsimp at hv <;> omega
  · intro t ht
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
    have htj : t.val ≠ j.val := fun h => ht (Fin.ext h)
    by_cases hlt : t.val < j.val
    · refine ⟨⟨t.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
                fun h => by have := congr_arg Fin.val h; simp at this; omega⟩
      · simp [hlt]
    · refine ⟨⟨t.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
                fun h => by have := congr_arg Fin.val h; simp at this; omega⟩
      · simp [show ¬t.val + 1 < j.val by omega]
  · intro t ht
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
    have ht1 : t.val ≠ j.val := fun h => ht.2 (Fin.ext h)
    have ht2 : t.val ≠ j.val + 1 := fun h => ht.1 (Fin.ext h)
    unfold expandIdx contractIdx
    by_cases h : t.val < j.val
    · simp only [dif_pos h]
    · have hlt : ¬t.val - 1 < j.val := by omega
      have hne : t.val - 1 ≠ j.val := by omega
      have hadd : t.val - 1 + 1 = t.val := by omega
      simp only [dif_neg h, if_neg ht1, if_neg ht2, dif_neg hlt, if_neg hne]
      have ht_eq : (⟨t.val - 1 + 1, by omega⟩ : Fin (n + 1)) = t := Fin.ext hadd
      rw [ht_eq]

private lemma prod_contractIdx_any {k : Type*} [CommRing k] {m n : ℕ} (j : Fin n)
    (φs : Fin (n + 1) → Fin m → k) (ψ₁ ψ₂ : Fin m → k) (αf : Fin n → Fin m) :
    (∏ t ∈ Finset.univ.erase j, contractIdx j φs ψ₁ t (αf t)) =
      ∏ t ∈ Finset.univ.erase j, contractIdx j φs ψ₂ t (αf t) := by
  apply Finset.prod_congr rfl
  intro t ht
  simp only [Finset.mem_erase] at ht
  have hne : t.val ≠ j.val := fun h => ht.1 (Fin.ext h)
  unfold contractIdx
  by_cases h1 : t.val < j.val
  · simp only [dif_pos h1]
  · simp only [dif_neg h1, if_neg hne]

private lemma dualEvalMap_cobarDiff {k : Type*} [CommRing k] {m r : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (n : ℕ) (c : (Fin n → Fin m) → Fin r → k) :
    dualEvalMap (n + 1) (cobarDiff Δ u ρ n c) =
      assocHochDiff Δ u ρ n (dualEvalMap n c) := by
  funext φs s
  unfold dualEvalMap cobarDiff assocHochDiff
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · -- Term 0: left action via ρ
      unfold leftDualAct
      let e₀ : (Fin m × (Fin n → Fin m)) ≃ (Fin (n + 1) → Fin m) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun β => (β 0, fun t => β t.succ)
          left_inv := fun ⟨b, α⟩ => Prod.ext (by simp) (funext fun t => by simp)
          right_inv := fun β => by
            funext t
            refine Fin.cases ?_ (fun t' => ?_) t <;> simp }
      rw [← Fintype.sum_equiv e₀ (fun p => (∏ t : Fin (n + 1), φs t (e₀ p t)) *
          ∑ p_1 : Fin r, ρ p_1 s (e₀ p 0) * c (fun t => e₀ p t.succ) p_1) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [e₀, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro α _
      ring
    · -- Middle terms: convolution via Δ
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      let ej : ((Fin n → Fin m) × Fin m × Fin m) ≃ ((Fin (n + 1) → Fin m) × Fin m) :=
        { toFun := fun ⟨α, b₁, b₂⟩ => (expandIdx j α b₁ b₂, α j)
          invFun := fun ⟨β, a⟩ => (contractIdx j β a, β j.castSucc, β j.succ)
          left_inv := fun ⟨α, b₁, b₂⟩ => by
            refine Prod.ext (contractIdx_expandIdx j α b₁ b₂) (Prod.ext ?_ ?_)
            · unfold expandIdx; simp
            · unfold expandIdx; simp [show ¬j.val + 1 < j.val by omega]
          right_inv := fun ⟨β, a⟩ => by
            refine Prod.ext (expandIdx_contractIdx j β a) ?_
            unfold contractIdx; simp }
      calc
        ∑ β : Fin (n + 1) → Fin m,
            ∑ a : Fin m, (∏ t : Fin (n + 1), φs t (β t)) *
              ((-1 : k) ^ (j.val + 1) * (Δ a (β j.castSucc) (β j.succ) * c (contractIdx j β a) s))
          = ∑ p : (Fin (n + 1) → Fin m) × Fin m,
              (∏ t : Fin (n + 1), φs t (p.1 t)) *
                ((-1 : k) ^ (j.val + 1) * (Δ p.2 (p.1 j.castSucc) (p.1 j.succ) *
                  c (contractIdx j p.1 p.2) s)) :=
            (Fintype.sum_prod_type (fun p : (Fin (n + 1) → Fin m) × Fin m =>
              (∏ t : Fin (n + 1), φs t (p.1 t)) *
                ((-1 : k) ^ (j.val + 1) * (Δ p.2 (p.1 j.castSucc) (p.1 j.succ) *
                  c (contractIdx j p.1 p.2) s)))).symm
        _ = ∑ q : (Fin n → Fin m) × Fin m × Fin m,
              (∏ t : Fin (n + 1), φs t ((ej q).1 t)) *
                ((-1 : k) ^ (j.val + 1) * (Δ (ej q).2 ((ej q).1 j.castSucc) ((ej q).1 j.succ) *
                  c (contractIdx j (ej q).1 (ej q).2) s)) :=
            (Fintype.sum_equiv ej
              (fun q : (Fin n → Fin m) × Fin m × Fin m =>
                (∏ t : Fin (n + 1), φs t ((ej q).1 t)) *
                  ((-1 : k) ^ (j.val + 1) * (Δ (ej q).2 ((ej q).1 j.castSucc) ((ej q).1 j.succ) *
                    c (contractIdx j (ej q).1 (ej q).2) s)))
              (fun p : (Fin (n + 1) → Fin m) × Fin m =>
                (∏ t : Fin (n + 1), φs t (p.1 t)) *
                  ((-1 : k) ^ (j.val + 1) * (Δ p.2 (p.1 j.castSucc) (p.1 j.succ) *
                    c (contractIdx j p.1 p.2) s)))
              (fun _ => rfl)).symm
        _ = ∑ α : Fin n → Fin m, (-1 : k) ^ (j.val + 1) *
              ((∏ t : Fin n, contractIdx j φs (convMul Δ (φs j.castSucc) (φs j.succ)) t (α t)) *
                c α s) := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro α _
            rw [Fintype.sum_prod_type]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hcj : contractIdx j φs (convMul Δ (φs j.castSucc) (φs j.succ)) j (α j) =
                ∑ b₁ : Fin m, ∑ b₂ : Fin m, Δ (α j) b₁ b₂ * φs j.castSucc b₁ * φs j.succ b₂ := by
              unfold contractIdx convMul; simp
            rw [hcj]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b₁ _
            apply Finset.sum_congr rfl; intro b₂ _
            have h1 : (ej (α, b₁, b₂)).1 j.castSucc = b₁ := by unfold ej expandIdx; simp
            have h2 : (ej (α, b₁, b₂)).1 j.succ = b₂ := by
              unfold ej expandIdx; simp [show ¬j.val + 1 < j.val by omega]
            have h3 : contractIdx j (ej (α, b₁, b₂)).1 (ej (α, b₁, b₂)).2 = α :=
              contractIdx_expandIdx j α b₁ b₂
            have h4 : (ej (α, b₁, b₂)).2 = α j := rfl
            rw [h1, h2, h3, h4]
            dsimp [ej]
            rw [prod_expandIdx j φs α b₁ b₂,
                prod_contractIdx_any j φs _ (convMul Δ (φs j.castSucc) (φs j.succ)) α]
            ring
  · -- Last term: right trivial action via u
    unfold rightTrivAct
    let e_last : ((Fin n → Fin m) × Fin m) ≃ (Fin (n + 1) → Fin m) :=
      { toFun := fun ⟨α, b⟩ => snocIdx α b
        invFun := fun β => (fun t => β t.castSucc, β (Fin.last n))
        left_inv := fun ⟨α, b⟩ => by
          refine Prod.ext (funext fun t => ?_) ?_
          · unfold snocIdx; simp [t.isLt]
          · unfold snocIdx; simp
        right_inv := fun β => by
          funext t
          unfold snocIdx
          by_cases h : t.val < n
          · simp [h]
          · have ht : t = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [ht] }
    rw [← Fintype.sum_equiv e_last (fun p => (∏ t : Fin (n + 1), φs t (e_last p t)) *
        ((-1 : k) ^ (n + 1) * u (e_last p (Fin.last n)) * c (fun t => e_last p t.castSucc) s)) _
        (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    have hprod : (∏ t : Fin (n + 1), φs t (snocIdx α b t)) =
        (∏ t : Fin n, φs t.castSucc (α t)) * φs (Fin.last n) b := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl; intro t _
        unfold snocIdx; simp [t.isLt]
      · unfold snocIdx; simp
    have hlast : snocIdx α b (Fin.last n) = b := by unfold snocIdx; simp
    have hcast : (fun t : Fin n => snocIdx α b t.castSucc) = α := by
      funext t; unfold snocIdx; simp [t.isLt]
    dsimp [e_last]
    rw [hprod, hlast, hcast]
    ring

/-- Cosimplicial face map `d_i` on associative Hochschild cochains `f : (Fin n → Fin m → k) → Fin r → k`. -/
private def assocFace {k : Type*} [CommRing k] {m r : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (n : ℕ) (i : Fin (n + 2)) (f : (Fin n → Fin m → k) → Fin r → k)
    (φs : Fin (n + 1) → Fin m → k) (s : Fin r) : k :=
  if h0 : i.val = 0 then
    leftDualAct ρ (φs 0) (f (fun t => φs t.succ)) s
  else if hlast : i.val = n + 1 then
    rightTrivAct u (f (fun t => φs t.castSucc)) (φs (Fin.last n)) s
  else
    f (contractIdx ⟨i.val - 1, by omega⟩ φs
      (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩))) s

private lemma assocHochDiff_eq_sum_face {k : Type*} [CommRing k] {m r : ℕ}
    (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (n : ℕ) (f : (Fin n → Fin m → k) → Fin r → k) (φs : Fin (n + 1) → Fin m → k) (s : Fin r) :
    assocHochDiff Δ u ρ n f φs s =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val * assocFace Δ u ρ n i f φs s := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  unfold assocHochDiff
  have h0 : (-1 : k) ^ (0 : Fin (n + 2)).val * assocFace Δ u ρ n 0 f φs s =
      leftDualAct ρ (φs 0) (f (fun t => φs t.succ)) s := by
    unfold assocFace; simp
  have hlast : (-1 : k) ^ (Fin.last n).succ.val * assocFace Δ u ρ n (Fin.last n).succ f φs s =
      (-1 : k) ^ (n + 1) * rightTrivAct u (f (fun t => φs t.castSucc)) (φs (Fin.last n)) s := by
    unfold assocFace; simp
  rw [h0, hlast]
  have hmid : (∑ j : Fin n, (-1 : k) ^ j.castSucc.succ.val *
        assocFace Δ u ρ n j.castSucc.succ f φs s) =
      ∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        f (contractIdx j φs (convMul Δ (φs j.castSucc) (φs j.succ))) s := by
    apply Finset.sum_congr rfl; intro j _
    unfold assocFace
    have h1 : j.castSucc.succ.val = j.val + 1 := by simp
    have hne0 : j.castSucc.succ.val ≠ 0 := by omega
    have hnel : j.castSucc.succ.val ≠ n + 1 := by omega
    rw [dif_neg hne0, dif_neg hnel]
    simp only [h1, Nat.add_sub_cancel]
    rfl
  rw [hmid]; ring

private lemma contractIdx_succ_eq {α : Type*} {n : ℕ} (j : Fin n) (φs : Fin (n + 2) → α) (a : α) :
    (fun t : Fin n => contractIdx j.succ φs a t.succ) =
      contractIdx j (fun t : Fin (n + 1) => φs t.succ) a := by
  funext t
  unfold contractIdx
  by_cases hlt : t.val < j.val
  · simp [hlt]
  · by_cases heq : t.val = j.val
    · simp [heq]
    · simp [hlt, heq]

private lemma contractIdx_contractIdx_lt {α : Type*} {n : ℕ}
    (i : Fin n) (j : Fin (n + 1)) (hij : i.val + 1 < j.val)
    (φs : Fin (n + 2) → α) (a b : α) :
    contractIdx i (contractIdx j φs b) a =
      contractIdx ⟨j.val - 1, by omega⟩ (contractIdx i.castSucc φs a) b := by
  funext t
  unfold contractIdx
  by_cases h1 : t.val < i.val
  · have h2 : t.val < j.val := by omega
    have h3 : t.val < j.val - 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : t.val = i.val
    · simp [h2, show i.val < j.val - 1 by omega]
    · by_cases h3 : t.val < j.val - 1
      · have h4 : t.val + 1 < j.val := by omega
        simp [h1, h2, h3, h4]
      · by_cases h4 : t.val = j.val - 1
        · simp [h4, show ¬(j.val - 1) < i.val by omega, show j.val - 1 ≠ i.val by omega,
            show (j.val - 1) + 1 = j.val by omega]
        · have h5 : ¬t.val + 1 < j.val := by omega
          have h6 : t.val + 1 ≠ j.val := by omega
          have h7 : ¬t.val + 1 < i.val := by omega
          have h8 : t.val + 1 ≠ i.val := by omega
          simp [h1, h2, h3, h4, h5, h6, h7, h8]

private lemma assocFace_comm {k : Type*} [CommRing k] {m r : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε u : Fin m → k}
    {ρ : Fin r → Fin r → Fin m → k}
    (hcoalg : isCoalg Δ ε u) (hcomod : isRightComod Δ ε ρ)
    (n : ℕ) (f : (Fin n → Fin m → k) → Fin r → k)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (φs : Fin (n + 2) → Fin m → k) (s : Fin r) :
    assocFace Δ u ρ (n + 1) j (assocFace Δ u ρ n i f) φs s =
      assocFace Δ u ρ (n + 1) ⟨i.val, by omega⟩
        (assocFace Δ u ρ n ⟨j.val - 1, by omega⟩ f) φs s := by
  by_cases hi0 : i.val = 0
  · -- i = 0, j ≥ 1
    by_cases hj1 : j.val = 1
    · -- i = 0, j = 1: leftDualAct associativity
      unfold assocFace; dsimp only
      have hne0 : j.val ≠ 0 := by omega
      have hnel : j.val ≠ n + 2 := by omega
      have hsub0 : j.val - 1 = 0 := by omega
      simp only [dif_neg hne0, dif_neg hnel, dif_pos hi0, dif_pos hsub0]
      have hidx1 : (⟨j.val, by omega⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ := Fin.ext hj1
      have hc0 : contractIdx ⟨j.val - 1, by omega⟩ φs
          (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩)) 0 =
          convMul Δ (φs 0) (φs (0 : Fin (n + 1)).succ) := by
        unfold contractIdx; simp [hsub0, hidx1]
      have hcsucc : (fun t : Fin n => contractIdx ⟨j.val - 1, by omega⟩ φs
          (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩)) t.succ) =
          fun t : Fin n => φs t.succ.succ := by
        funext t; unfold contractIdx; simp [hsub0]; rfl
      rw [hc0, hcsucc]
      exact congr_fun (leftDualAct_mul hcomod (φs 0) (φs (0 : Fin (n + 1)).succ)
        (f (fun t => φs t.succ.succ))) s
    · by_cases hjl : j.val = n + 2
      · -- i = 0, j = n + 2: left and right actions commute
        unfold assocFace; dsimp only
        have hne0 : j.val ≠ 0 := by omega
        have hsub0 : j.val - 1 ≠ 0 := by omega
        have hsubl : j.val - 1 = n + 1 := by omega
        simp only [dif_neg hne0, dif_pos hjl, dif_pos hi0, dif_neg hsub0, dif_pos hsubl]
        have hlast : (fun t : Fin n => φs t.castSucc.succ) = fun t : Fin n => φs t.succ.castSucc := by
          funext t; rfl
        have hlast0 : φs (0 : Fin (n + 1)).castSucc = φs 0 := rfl
        have hlastn : φs (Fin.last n).succ = φs (Fin.last (n + 1)) := rfl
        rw [hlast, hlast0, hlastn]
        exact (congr_fun (leftDualAct_rightTrivAct u ρ (φs 0) (φs (Fin.last (n + 1)))
          (f (fun t => φs t.succ.castSucc))) s).symm
      · -- i = 0, 2 ≤ j ≤ n + 1
        unfold assocFace; dsimp only
        have hne0 : j.val ≠ 0 := by omega
        have hsub0 : j.val - 1 ≠ 0 := by omega
        have hsubl : j.val - 1 ≠ n + 1 := by omega
        simp only [dif_neg hne0, dif_neg hjl, dif_pos hi0, dif_neg hsub0, dif_neg hsubl]
        have hc0 : contractIdx ⟨j.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩)) 0 = φs 0 := by
          unfold contractIdx; simp [show 0 < j.val - 1 by omega]
        rw [hc0]
        refine congr_arg (fun v => leftDualAct ρ (φs 0) v s) ?_
        funext s'
        have hjs : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = (⟨j.val - 1 - 1, by omega⟩ : Fin n).succ := by
          ext; dsimp; omega
        have ha1 : φs (⟨j.val - 1 - 1, by omega⟩ : Fin (n + 1)).succ = φs ⟨j.val - 1, by omega⟩ := by
          congr 1; ext; dsimp; omega
        have ha2 : φs (⟨j.val - 1, by omega⟩ : Fin (n + 1)).succ = φs ⟨j.val, by omega⟩ := by
          congr 1; ext; dsimp; omega
        rw [ha1, ha2, hjs, contractIdx_succ_eq]
  · -- i ≥ 1, j > i
    by_cases hjl : j.val = n + 2
    · -- j = n + 2, 1 ≤ i ≤ n + 1
      by_cases hil : i.val = n + 1
      · -- i = n + 1, j = n + 2: rightTrivAct associativity
        unfold assocFace; dsimp only
        have hne0 : j.val ≠ 0 := by omega
        have hsub0 : j.val - 1 ≠ 0 := by omega
        have hsubl : j.val - 1 = n + 1 := by omega
        have hinl : i.val ≠ n + 2 := by omega
        simp only [dif_neg hne0, dif_pos hjl, dif_neg hi0, dif_pos hil, dif_neg hinl, dif_neg hsub0, dif_pos hsubl]
        have hlast : contractIdx ⟨i.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩)) (Fin.last n) =
            convMul Δ (φs (Fin.last n).castSucc) (φs (Fin.last (n + 1))) := by
          unfold contractIdx
          simp [show n = i.val - 1 by omega]
          congr 1 <;> (congr 1; ext; simp; omega)
        have hcast : (fun t : Fin n => contractIdx ⟨i.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩)) t.castSucc) =
            fun t : Fin n => φs t.castSucc.castSucc := by
          funext t; unfold contractIdx
          simp [show t.val < i.val - 1 by omega]; rfl
        rw [hlast, hcast]
        exact (congr_fun (rightTrivAct_mul hcoalg (f (fun t => φs t.castSucc.castSucc))
          (φs (Fin.last n).castSucc) (φs (Fin.last (n + 1)))) s).symm
      · -- 1 ≤ i ≤ n, j = n + 2
        unfold assocFace; dsimp only
        have hne0 : j.val ≠ 0 := by omega
        have hsub0 : j.val - 1 ≠ 0 := by omega
        have hsubl : j.val - 1 = n + 1 := by omega
        have hinl : i.val ≠ n + 2 := by omega
        simp only [dif_neg hne0, dif_pos hjl, dif_neg hi0, dif_neg hil, dif_neg hinl, dif_neg hsub0, dif_pos hsubl]
        have hlast : contractIdx ⟨i.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩)) (Fin.last n) =
            φs (Fin.last (n + 1)) := by
          unfold contractIdx
          simp [show ¬n < i.val - 1 by omega, show n ≠ i.val - 1 by omega]; rfl
        rw [hlast]
        congr 2
    · -- 1 ≤ i < j ≤ n + 1
      unfold assocFace; dsimp only
      have hj0 : j.val ≠ 0 := by omega
      have hsub0 : j.val - 1 ≠ 0 := by omega
      have hsubl : j.val - 1 ≠ n + 1 := by omega
      have hil : i.val ≠ n + 1 := by omega
      have hinl : i.val ≠ n + 2 := by omega
      rw [dif_neg hj0, dif_neg hjl, dif_neg hi0, dif_neg hil, dif_neg hi0, dif_neg hinl,
          dif_neg hsub0, dif_neg hsubl]
      congr 1
      by_cases hadj : j.val = i.val + 1
      · -- Adjacent: convMul associativity
        have hL1 : contractIdx ⟨j.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩)) ⟨i.val - 1, by omega⟩ =
            φs ⟨i.val - 1, by omega⟩ := by
          unfold contractIdx; simp [show i.val - 1 < j.val - 1 by omega]
        have hL2 : contractIdx ⟨j.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩)) ⟨i.val, by omega⟩ =
            convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩) := by
          unfold contractIdx; simp [show i.val = j.val - 1 by omega]
        have hR1 : contractIdx ⟨i.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩)) ⟨j.val - 2, by omega⟩ =
            convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩) := by
          unfold contractIdx; simp [show j.val - 2 = i.val - 1 by omega]
        have hR2 : contractIdx ⟨i.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩)) ⟨j.val - 1, by omega⟩ =
            φs ⟨j.val, by omega⟩ := by
          unfold contractIdx
          simp [show ¬j.val - 1 < i.val - 1 by omega, show j.val - 1 ≠ i.val - 1 by omega]
          congr 1; ext; dsimp; omega
        have hsub1 : (⟨j.val - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsub2 : (⟨j.val - 1 - 1, by omega⟩ : Fin n) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hsub1, hsub2, hL1, hL2, hR1, hR2]
        have heq_idx : (⟨j.val - 1, by omega⟩ : Fin (n + 2)) = ⟨i.val, by omega⟩ := by
          ext; dsimp; omega
        rw [heq_idx, ← convMul_assoc hcoalg]
        funext t
        unfold contractIdx
        by_cases ht1 : t.val < i.val - 1
        · simp [ht1, show t.val < j.val - 1 by omega, show t.val < j.val - 2 by omega]
        · by_cases ht2 : t.val = i.val - 1
          · simp [ht2, show i.val - 1 = j.val - 2 by omega]
          · simp [ht1, ht2, show ¬t.val < j.val - 2 by omega, show t.val ≠ j.val - 2 by omega,
                  show ¬t.val + 1 < j.val - 1 by omega, show t.val + 1 ≠ j.val - 1 by omega,
                  show ¬t.val + 1 < i.val - 1 by omega, show t.val + 1 ≠ i.val - 1 by omega]
      · -- Non-adjacent: i + 1 < j
        have hlt : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < (⟨j.val - 1, by omega⟩ : Fin (n + 1)).val := by
          dsimp; omega
        have hL1 : contractIdx ⟨j.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩)) ⟨i.val - 1, by omega⟩ =
            φs ⟨i.val - 1, by omega⟩ := by
          unfold contractIdx; simp [show i.val - 1 < j.val - 1 by omega]
        have hL2 : contractIdx ⟨j.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩)) ⟨i.val, by omega⟩ =
            φs ⟨i.val, by omega⟩ := by
          unfold contractIdx; simp [show i.val < j.val - 1 by omega]
        have hR1 : contractIdx ⟨i.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩)) ⟨j.val - 2, by omega⟩ =
            φs ⟨j.val - 1, by omega⟩ := by
          unfold contractIdx
          simp [show ¬j.val - 2 < i.val - 1 by omega, show j.val - 2 ≠ i.val - 1 by omega]
          congr 1; ext; dsimp; omega
        have hR2 : contractIdx ⟨i.val - 1, by omega⟩ φs
            (convMul Δ (φs ⟨i.val - 1, by omega⟩) (φs ⟨i.val, by omega⟩)) ⟨j.val - 1, by omega⟩ =
            φs ⟨j.val, by omega⟩ := by
          unfold contractIdx
          simp [show ¬j.val - 1 < i.val - 1 by omega, show j.val - 1 ≠ i.val - 1 by omega]
          congr 1; ext; dsimp; omega
        have hsub1 : (⟨j.val - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsub2 : (⟨j.val - 1 - 1, by omega⟩ : Fin n) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hsub1, hsub2, hL1, hL2, hR1, hR2]
        exact contractIdx_contractIdx_lt ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hlt φs _ _

private lemma cosimplicial_sum_zero {k : Type*} [CommRing k] (N : ℕ)
    (F : Fin (N + 1) → Fin (N + 2) → k)
    (hcomm : ∀ (i : Fin (N + 1)) (j : Fin (N + 2)), i.val < j.val →
      F i j = F ⟨j.val - 1, by omega⟩ ⟨i.val, by omega⟩) :
    ∑ j : Fin (N + 2), ∑ i : Fin (N + 1), (-1 : k) ^ (i.val + j.val) * F i j = 0 := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin (N + 2) × Fin (N + 1) =>
    (-1 : k) ^ (p.2.val + p.1.val) * F p.2 p.1)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (N + 2) × Fin (N + 1) => p.2.val < p.1.val)]
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (N + 2) × Fin (N + 1) => p.2.val < p.1.val),
        (-1 : k) ^ (p.2.val + p.1.val) * F p.2 p.1 =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin (N + 2) × Fin (N + 1) => ¬p.2.val < p.1.val),
        (-1 : k) ^ (p.2.val + p.1.val) * F p.2 p.1 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp =>
        (⟨p.2.val, by have := (Finset.mem_filter.mp hp).2; omega⟩,
         ⟨p.1.val - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 := congr_arg (fun q => q.1.val) heq
      have h2 := congr_arg (fun q => q.2.val) heq
      dsimp at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hcomm p.2 p.1 hp]
      have hexp : p.2.val + p.1.val = (p.1.val - 1 + p.2.val) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  rw [hbij, neg_add_cancel]

private lemma assocHochDiff_comp_zero {k : Type*} [CommRing k] {m r : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε u : Fin m → k}
    {ρ : Fin r → Fin r → Fin m → k}
    (hcoalg : isCoalg Δ ε u) (hcomod : isRightComod Δ ε ρ)
    (n : ℕ) (f : (Fin n → Fin m → k) → Fin r → k) :
    assocHochDiff Δ u ρ (n + 1) (assocHochDiff Δ u ρ n f) = 0 := by
  funext φs s
  rw [assocHochDiff_eq_sum_face]
  have hlin : ∀ j : Fin (n + 3),
      assocFace Δ u ρ (n + 1) j (assocHochDiff Δ u ρ n f) φs s =
        ∑ i : Fin (n + 2), (-1 : k) ^ i.val *
          assocFace Δ u ρ (n + 1) j (assocFace Δ u ρ n i f) φs s := by
    intro j
    have hstep : ∀ g : (Fin (n + 1) → Fin m → k) → Fin r → k,
        assocFace Δ u ρ (n + 1) j g φs s =
          if h0 : j.val = 0 then leftDualAct ρ (φs 0) (g (fun t => φs t.succ)) s
          else if hlast : j.val = n + 2 then rightTrivAct u (g (fun t => φs t.castSucc)) (φs (Fin.last (n + 1))) s
          else g (contractIdx ⟨j.val - 1, by omega⟩ φs (convMul Δ (φs ⟨j.val - 1, by omega⟩) (φs ⟨j.val, by omega⟩))) s :=
      fun _ => rfl
    simp_rw [hstep]
    split_ifs with h0 hlast
    · unfold leftDualAct
      simp_rw [assocHochDiff_eq_sum_face, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext p
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro a _
      ring
    · unfold rightTrivAct
      simp_rw [assocHochDiff_eq_sum_face, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      ring
    · exact assocHochDiff_eq_sum_face Δ u ρ n f _ s
  simp_rw [hlin, Finset.mul_sum, ← mul_assoc, ← pow_add]
  have hpow : ∀ (j : Fin (n + 3)) (i : Fin (n + 2)),
      (-1 : k) ^ (j.val + i.val) = (-1 : k) ^ (i.val + j.val) := by
    intro j i; rw [add_comm]
  simp_rw [hpow]
  exact cosimplicial_sum_zero (n + 1)
    (fun i j => assocFace Δ u ρ (n + 1) j (assocFace Δ u ρ n i f) φs s)
    (fun i j hij => assocFace_comm hcoalg hcomod n f i j hij φs s)

private lemma cobarDiff_comp_zero {k : Type*} [CommRing k] {m r : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {ε u : Fin m → k}
    {ρ : Fin r → Fin r → Fin m → k}
    (hcoalg : isCoalg Δ ε u) (hcomod : isRightComod Δ ε ρ)
    (n : ℕ) (c : (Fin n → Fin m) → Fin r → k) :
    cobarDiff Δ u ρ (n + 1) (cobarDiff Δ u ρ n c) = 0 := by
  apply dualEvalMap_inj (n + 2)
  rw [dualEvalMap_cobarDiff, dualEvalMap_cobarDiff,
      assocHochDiff_comp_zero hcoalg hcomod n (dualEvalMap n c)]
  funext φs s
  unfold dualEvalMap
  simp

private lemma cobarDiff_homotopy {k : Type*} [CommRing k] {m r : ℕ}
    {Δ : Fin m → Fin m → Fin m → k} {u intg : Fin m → k}
    {ρ : Fin r → Fin r → Fin m → k} (hint : isRightIntegral Δ u intg)
    (n : ℕ) (c : (Fin (n + 1) → Fin m) → Fin r → k) :
    cobarDiff Δ u ρ n (cobarHomotopy intg n c) +
      cobarHomotopy intg (n + 1) (cobarDiff Δ u ρ (n + 1) c) = c := by
  funext β s
  simp only [Pi.add_apply]
  unfold cobarDiff cobarHomotopy
  -- Split the middle sum of `cobarDiff (n+1)` at `j = Fin.last n`
  have hsplit : ∀ b : Fin m,
      (∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) *
        ∑ a : Fin m, Δ a (snocIdx β b j.castSucc) (snocIdx β b j.succ) *
          c (contractIdx j (snocIdx β b) a) s) =
      (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        ∑ a : Fin m, Δ a (β j.castSucc) (β j.succ) *
          c (snocIdx (contractIdx j β a) b) s) +
      (-1 : k) ^ (n + 1) *
        ∑ a : Fin m, Δ a (β (Fin.last n)) b * c (snocIdx (fun t => β t.castSucc) a) s := by
    intro b
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      congr 1
      apply Finset.sum_congr rfl; intro a _
      have h1 : snocIdx β b j.castSucc.castSucc = β j.castSucc := by
        unfold snocIdx; simp [show j.val < n + 1 by omega]; rfl
      have h2 : snocIdx β b j.castSucc.succ = β j.succ := by
        unfold snocIdx; simp [show j.val + 1 < n + 1 by omega]; rfl
      have h3 : contractIdx j.castSucc (snocIdx β b) a = snocIdx (contractIdx j β a) b := by
        funext t
        unfold contractIdx snocIdx
        by_cases hlt : t.val < j.val
        · simp [hlt, show t.val < n by omega, show t.val < n + 1 by omega]
        · by_cases heq : t.val = j.val
          · simp [heq, show j.val < n by omega]
          · by_cases htn : t.val < n
            · simp [hlt, heq, htn, show t.val + 1 < n + 1 by omega]
            · simp [hlt, heq, htn, show ¬t.val + 1 < n + 1 by omega]
      rw [h1, h2, h3]
    · have h1 : snocIdx β b (Fin.last n).castSucc = β (Fin.last n) := by
        unfold snocIdx; simp; rfl
      have h2 : snocIdx β b (Fin.last n).succ = b := by
        unfold snocIdx; simp
      have h3 : ∀ a : Fin m, contractIdx (Fin.last n) (snocIdx β b) a =
          snocIdx (fun t => β t.castSucc) a := by
        intro a; funext t
        unfold contractIdx snocIdx
        by_cases hlt : t.val < n
        · simp [hlt, show t.val < n + 1 by omega]
        · simp [show t.val = n by omega]
      simp only [Fin.val_last, h1, h2, h3]
  have hsnoc0 : ∀ b : Fin m, snocIdx β b 0 = β 0 := fun b => by
    unfold snocIdx; simp
  have hsnoc_succ : ∀ b : Fin m, (fun t : Fin (n + 1) => snocIdx β b t.succ) =
      snocIdx (fun t : Fin n => β t.succ) b := by
    intro b; funext t; unfold snocIdx
    by_cases h : t.val < n
    · simp [h, show t.val + 1 < n + 1 by omega]
    · simp [h, show ¬t.val + 1 < n + 1 by omega]
  have hsnoc_last : ∀ b : Fin m, snocIdx β b (Fin.last (n + 1)) = b := fun b => by
    unfold snocIdx; simp
  have hsnoc_cast : ∀ b : Fin m, (fun t : Fin (n + 1) => snocIdx β b t.castSucc) = β := by
    intro b; funext t; unfold snocIdx; simp [t.isLt]
  simp_rw [hsplit, hsnoc0, hsnoc_succ, hsnoc_last, hsnoc_cast]
  -- Distribute sums and cancel all terms except `c β s`
  have hterm_last :
      (-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
        ((-1 : k) ^ (n + 2) * u b * c β s) = c β s := by
    have hpow : (-1 : k) ^ (n + 2) * (-1 : k) ^ (n + 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b * ((-1 : k) ^ (n + 2) * u b * c β s)
        = ((-1 : k) ^ (n + 2) * (-1 : k) ^ (n + 2)) * (∑ b : Fin m, u b * intg b) * c β s := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro b _; ring
      _ = 1 * 1 * c β s := by rw [hpow, hint.1]
      _ = c β s := by ring
  have hterm_n :
      (-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
        ((-1 : k) ^ (n + 1) * ∑ a : Fin m, Δ a (β (Fin.last n)) b *
          c (snocIdx (fun t => β t.castSucc) a) s) =
      - ((-1 : k) ^ (n + 1) * u (β (Fin.last n)) *
        ((-1 : k) ^ (n + 1) * ∑ a : Fin m, intg a *
          c (snocIdx (fun t => β t.castSucc) a) s)) := by
    have hpow1 : (-1 : k) ^ (n + 2) * (-1 : k) ^ (n + 1) = -1 := by
      rw [← pow_add, show (n + 2) + (n + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hpow2 : (-1 : k) ^ (n + 1) * (-1 : k) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
          ((-1 : k) ^ (n + 1) * ∑ a : Fin m, Δ a (β (Fin.last n)) b *
            c (snocIdx (fun t => β t.castSucc) a) s)
        = ((-1 : k) ^ (n + 2) * (-1 : k) ^ (n + 1)) *
          ∑ a : Fin m, (∑ b : Fin m, Δ a (β (Fin.last n)) b * intg b) *
            c (snocIdx (fun t => β t.castSucc) a) s := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring
      _ = (-1) * ∑ a : Fin m, (intg a * u (β (Fin.last n))) *
            c (snocIdx (fun t => β t.castSucc) a) s := by
          rw [hpow1]; simp_rw [hint.2]
      _ = - ((-1 : k) ^ (n + 1) * u (β (Fin.last n)) *
          ((-1 : k) ^ (n + 1) * ∑ a : Fin m, intg a *
            c (snocIdx (fun t => β t.castSucc) a) s)) := by
          rw [show (-1 : k) ^ (n + 1) * u (β (Fin.last n)) *
              ((-1 : k) ^ (n + 1) * ∑ a : Fin m, intg a *
                c (snocIdx (fun t => β t.castSucc) a) s) =
              ((-1 : k) ^ (n + 1) * (-1 : k) ^ (n + 1)) * u (β (Fin.last n)) *
                ∑ a : Fin m, intg a * c (snocIdx (fun t => β t.castSucc) a) s by ring]
          rw [hpow2, one_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro a _; ring
  have hterm_0 :
      (-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
        (∑ p : Fin r, ρ p s (β 0) * c (snocIdx (fun t => β t.succ) b) p) =
      - (∑ p : Fin r, ρ p s (β 0) *
        ((-1 : k) ^ (n + 1) * ∑ b : Fin m, intg b * c (snocIdx (fun t => β t.succ) b) p)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro b _
    rw [pow_succ]; ring
  have hterm_mid :
      (-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
        (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
          ∑ a : Fin m, Δ a (β j.castSucc) (β j.succ) * c (snocIdx (contractIdx j β a) b) s) =
      - (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        ∑ a : Fin m, Δ a (β j.castSucc) (β j.succ) *
          ((-1 : k) ^ (n + 1) * ∑ b : Fin m, intg b * c (snocIdx (contractIdx j β a) b) s)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [pow_succ]; ring
  have hdist :
      (-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
        ((∑ p : Fin r, ρ p s (β 0) * c (snocIdx (fun t => β t.succ) b) p) +
          ((∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
            ∑ a : Fin m, Δ a (β j.castSucc) (β j.succ) * c (snocIdx (contractIdx j β a) b) s) +
            (-1 : k) ^ (n + 1) * ∑ a : Fin m, Δ a (β (Fin.last n)) b *
              c (snocIdx (fun t => β t.castSucc) a) s) +
          (-1 : k) ^ (n + 2) * u b * c β s) =
      ((-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
          (∑ p : Fin r, ρ p s (β 0) * c (snocIdx (fun t => β t.succ) b) p)) +
      ((-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
          (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
            ∑ a : Fin m, Δ a (β j.castSucc) (β j.succ) * c (snocIdx (contractIdx j β a) b) s)) +
      ((-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b *
          ((-1 : k) ^ (n + 1) * ∑ a : Fin m, Δ a (β (Fin.last n)) b *
            c (snocIdx (fun t => β t.castSucc) a) s)) +
      ((-1 : k) ^ (n + 2) * ∑ b : Fin m, intg b * ((-1 : k) ^ (n + 2) * u b * c β s)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, add_assoc]
  rw [hdist, hterm_0, hterm_mid, hterm_n, hterm_last]
  ring

/-! ### Part 2: Multiplicative group `𝔾_m` (`HH¹(k[𝔾_m], k[𝔾_m]) ≠ 0` vs. `H^n_Hoch(𝔾_m, M) = 0`) -/

private lemma lp_C_mul_T_eq_single {k : Type*} [CommRing k] (c : k) (w : ℤ) :
    LaurentPolynomial.C c * LaurentPolynomial.T w = AddMonoidAlgebra.single w c := by
  rw [LaurentPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LaurentPolynomial.T, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]

private lemma lp_C_eq_single {k : Type*} [CommRing k] (c : k) :
    LaurentPolynomial.C c = AddMonoidAlgebra.single (0 : ℤ) c := by
  have h := lp_C_mul_T_eq_single c 0
  rw [LaurentPolynomial.T_zero, mul_one] at h
  exact h

private noncomputable def eulerDerivProof (k : Type*) [CommRing k]
    (f : LaurentPolynomial k) : LaurentPolynomial k :=
  f.coeff.sum (fun w c => LaurentPolynomial.C ((w : k) * c) * LaurentPolynomial.T w)

private lemma eulerDerivProof_single {k : Type*} [CommRing k] (w : ℤ) (c : k) :
    eulerDerivProof k (LaurentPolynomial.C c * LaurentPolynomial.T w) =
      LaurentPolynomial.C ((w : k) * c) * LaurentPolynomial.T w := by
  unfold eulerDerivProof
  rw [lp_C_mul_T_eq_single, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

private lemma eulerDerivProof_add {k : Type*} [CommRing k] (f g : LaurentPolynomial k) :
    eulerDerivProof k (f + g) = eulerDerivProof k f + eulerDerivProof k g := by
  unfold eulerDerivProof
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro w; simp
  · intro w c₁ c₂; rw [mul_add, map_add, add_mul]

private lemma eulerDerivProof_smul {k : Type*} [CommRing k] (a : k) (f : LaurentPolynomial k) :
    eulerDerivProof k (a • f) = a • eulerDerivProof k f := by
  unfold eulerDerivProof
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (by intro w; simp)]
  rw [Finsupp.smul_sum]
  apply Finsupp.sum_congr; intro w _
  rw [show (w : k) * (a • f.coeff w) = a * ((w : k) * f.coeff w) by simp [smul_eq_mul]; ring]
  rw [map_mul, mul_assoc, LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]

private lemma eulerDerivProof_mul {k : Type*} [CommRing k] (f g : LaurentPolynomial k) :
    eulerDerivProof k (f * g) = f * eulerDerivProof k g + eulerDerivProof k f * g := by
  induction f using LaurentPolynomial.induction_on' with
  | C_mul_T w₁ c₁ =>
    induction g using LaurentPolynomial.induction_on' with
    | C_mul_T w₂ c₂ =>
      have hmul : (LaurentPolynomial.C c₁ * LaurentPolynomial.T w₁) *
          (LaurentPolynomial.C c₂ * LaurentPolynomial.T w₂) =
          LaurentPolynomial.C (c₁ * c₂) * LaurentPolynomial.T (w₁ + w₂) := by
        rw [LaurentPolynomial.T_add, map_mul]; ring
      rw [hmul, eulerDerivProof_single, eulerDerivProof_single, eulerDerivProof_single]
      rw [LaurentPolynomial.T_add]
      push_cast
      simp only [add_mul, map_add, map_mul]
      ring
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, eulerDerivProof_add, ih₁, ih₂, eulerDerivProof_add, mul_add, mul_add]
      ring
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, eulerDerivProof_add, ih₁, ih₂, eulerDerivProof_add, add_mul, add_mul]
    ring

private lemma gm_part2a (k : Type) [Field k] :
    (∃ D : LaurentPolynomial k → LaurentPolynomial k,
      (∀ f g, D (f + g) = D f + D g) ∧
      (∀ (c : k) f, D (c • f) = c • D f) ∧
      (∀ f g, D (f * g) = f * D g + D f * g) ∧
      D (LaurentPolynomial.T (1 : ℤ)) ≠ 0) ∧
    (∀ h f : LaurentPolynomial k, h * f - f * h = 0) := by
  refine ⟨⟨eulerDerivProof k, eulerDerivProof_add, eulerDerivProof_smul,
    eulerDerivProof_mul, ?_⟩, fun h f => by rw [mul_comm, sub_self]⟩
  have h1 : LaurentPolynomial.T (1 : ℤ) =
      LaurentPolynomial.C (1 : k) * LaurentPolynomial.T (1 : ℤ) := by simp
  rw [h1, eulerDerivProof_single]
  simp only [Int.cast_one, mul_one, map_one, one_mul]
  intro hzero
  have hcoeff := congr_arg (fun p : LaurentPolynomial k => p.coeff 1) hzero
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero] at hcoeff
  simp at hcoeff

private def gmFace {k : Type*} [CommRing k] {I : Type*} (wt : I → ℤ)
    (n : ℕ) (i : Fin (n + 2)) (c : (Fin n → ℤ) → I → k)
    (β : Fin (n + 1) → ℤ) (x : I) : k :=
  if h0 : i.val = 0 then
    if β 0 = wt x then c (fun t => β t.succ) x else 0
  else if hlast : i.val = n + 1 then
    if β (Fin.last n) = 0 then c (fun t => β t.castSucc) x else 0
  else
    if β ⟨i.val - 1, by omega⟩ = β ⟨i.val, by omega⟩ then
      c (contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩)) x
    else 0

private lemma gmCobarDiff_eq_sum_face {k : Type*} [CommRing k] {I : Type*} (wt : I → ℤ)
    (n : ℕ) (c : (Fin n → ℤ) → I → k) (β : Fin (n + 1) → ℤ) (x : I) :
    gmCobarDiff wt n c β x =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val * gmFace wt n i c β x := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  unfold gmCobarDiff
  have h0 : (-1 : k) ^ (0 : Fin (n + 2)).val * gmFace wt n 0 c β x =
      if β 0 = wt x then c (fun t => β t.succ) x else 0 := by
    unfold gmFace; simp
  have hlast : (-1 : k) ^ (Fin.last n).succ.val * gmFace wt n (Fin.last n).succ c β x =
      (-1 : k) ^ (n + 1) * (if β (Fin.last n) = 0 then c (fun t => β t.castSucc) x else 0) := by
    unfold gmFace; simp
  rw [h0, hlast]
  have hmid : (∑ j : Fin n, (-1 : k) ^ j.castSucc.succ.val *
        gmFace wt n j.castSucc.succ c β x) =
      ∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        (if β j.castSucc = β j.succ then c (contractIdx j β (β j.castSucc)) x else 0) := by
    apply Finset.sum_congr rfl; intro j _
    unfold gmFace
    have h1 : j.castSucc.succ.val = j.val + 1 := by simp
    rw [dif_neg (by omega), dif_neg (by omega)]
    simp only [h1, Nat.add_sub_cancel]
    rfl
  rw [hmid]; ring

private lemma gmFace_comm {k : Type*} [CommRing k] {I : Type*} (wt : I → ℤ)
    (n : ℕ) (c : (Fin n → ℤ) → I → k)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (β : Fin (n + 2) → ℤ) (x : I) :
    gmFace wt (n + 1) j (gmFace wt n i c) β x =
      gmFace wt (n + 1) ⟨i.val, by omega⟩ (gmFace wt n ⟨j.val - 1, by omega⟩ c) β x := by
  by_cases hi0 : i.val = 0
  · by_cases hj1 : j.val = 1
    · unfold gmFace; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos hi0, dif_pos hi0, dif_pos (by omega)]
      have h0 : (⟨j.val - 1, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext (by dsimp; omega)
      have h1 : (⟨j.val, by omega⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ := Fin.ext hj1
      have hc0 : contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩) 0 = β 0 := by
        unfold contractIdx; simp [show j.val - 1 = 0 by omega]
      have hcs : (fun t : Fin n => contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩) t.succ) =
          fun t : Fin n => β t.succ.succ := by
        funext t; unfold contractIdx; simp [show j.val - 1 = 0 by omega]; rfl
      simp only [h0, h1]
      split_ifs <;> simp_all
    · by_cases hjl : j.val = n + 2
      · unfold gmFace; dsimp only
        rw [dif_neg (by omega), dif_pos hjl, dif_pos hi0, dif_pos hi0, dif_neg (by omega), dif_pos (by omega)]
        have hlast0 : β (0 : Fin (n + 1)).castSucc = β 0 := rfl
        have hlastn : β (Fin.last n).succ = β (Fin.last (n + 1)) := rfl
        have hcomm : (fun t : Fin n => β t.castSucc.succ) = fun t : Fin n => β t.succ.castSucc := rfl
        simp only [hlast0, hlastn, hcomm]
        split_ifs <;> rfl
      · unfold gmFace; dsimp only
        rw [dif_neg (by omega), dif_neg hjl, dif_pos hi0, dif_pos hi0, dif_neg (by omega), dif_neg (by omega)]
        have hc0 : contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩) 0 = β 0 := by
          unfold contractIdx; simp [show 0 < j.val - 1 by omega]
        rw [hc0]
        have h1 : β (⟨j.val - 1 - 1, by omega⟩ : Fin (n + 1)).succ = β ⟨j.val - 1, by omega⟩ := by
          congr 1; ext; dsimp; omega
        have h2 : β (⟨j.val - 1, by omega⟩ : Fin (n + 1)).succ = β ⟨j.val, by omega⟩ := by
          congr 1; ext; dsimp; omega
        simp only [h1, h2]
        split_ifs <;> try rfl
        have hjs : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = (⟨j.val - 1 - 1, by omega⟩ : Fin n).succ := by
          ext; dsimp; omega
        rw [hjs, contractIdx_succ_eq]
  · by_cases hjl : j.val = n + 2
    · by_cases hil : i.val = n + 1
      · unfold gmFace; dsimp only
        rw [dif_neg (by omega), dif_pos hjl, dif_neg hi0, dif_pos hil, dif_neg hi0, dif_neg (by omega),
            dif_neg (by omega), dif_pos (by omega)]
        have hlast : contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩) (Fin.last n) =
            β (Fin.last n).castSucc := by
          unfold contractIdx; simp [show n = i.val - 1 by omega]
          congr 1; ext; simp; omega
        have hcast : (fun t : Fin n => contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩) t.castSucc) =
            fun t : Fin n => β t.castSucc.castSucc := by
          funext t; unfold contractIdx; simp [show t.val < i.val - 1 by omega]; rfl
        have h1 : (⟨i.val - 1, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by
          ext; simp; omega
        have h2 : (⟨i.val, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
          ext; simp; omega
        rw [hlast, hcast, h1, h2]
        split_ifs <;> simp_all
      · unfold gmFace; dsimp only
        rw [dif_neg (by omega), dif_pos hjl, dif_neg hi0, dif_neg hil, dif_neg hi0, dif_neg (by omega),
            dif_neg (by omega), dif_pos (by omega)]
        have hlast : contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩) (Fin.last n) =
            β (Fin.last (n + 1)) := by
          unfold contractIdx; simp [show ¬n < i.val - 1 by omega, show n ≠ i.val - 1 by omega]; rfl
        have hcast1 : β (⟨i.val - 1, by omega⟩ : Fin (n + 1)).castSucc = β ⟨i.val - 1, by omega⟩ := rfl
        have hcast2 : β (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc = β ⟨i.val, by omega⟩ := rfl
        simp only [hlast, hcast1, hcast2]
        split_ifs <;> try rfl
    · unfold gmFace; dsimp only
      rw [dif_neg (by omega), dif_neg hjl, dif_neg hi0, dif_neg (by omega), dif_neg hi0, dif_neg (by omega),
          dif_neg (by omega), dif_neg (by omega)]
      by_cases hadj : j.val = i.val + 1
      · have hL1 : contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩) ⟨i.val - 1, by omega⟩ =
            β ⟨i.val - 1, by omega⟩ := by
          unfold contractIdx; simp [show i.val - 1 < j.val - 1 by omega]
        have hL2 : contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩) ⟨i.val, by omega⟩ =
            β ⟨j.val - 1, by omega⟩ := by
          unfold contractIdx; simp [show i.val = j.val - 1 by omega]
        have hR1 : contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩) ⟨j.val - 2, by omega⟩ =
            β ⟨i.val - 1, by omega⟩ := by
          unfold contractIdx; simp [show j.val - 2 = i.val - 1 by omega]
        have hR2 : contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩ =
            β ⟨j.val, by omega⟩ := by
          unfold contractIdx
          simp [show ¬j.val - 1 < i.val - 1 by omega, show j.val - 1 ≠ i.val - 1 by omega]
          congr 1; ext; dsimp; omega
        have hsub1 : (⟨j.val - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsub2 : (⟨j.val - 1 - 1, by omega⟩ : Fin n) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq_idx : (⟨j.val - 1, by omega⟩ : Fin (n + 2)) = ⟨i.val, by omega⟩ := by
          ext; dsimp; omega
        rw [hsub1, hsub2, hL1, hL2, hR1, hR2, heq_idx]
        split_ifs
        · congr 1; funext t; unfold contractIdx
          by_cases ht1 : t.val < i.val - 1
          · simp [ht1, show t.val < j.val - 1 by omega, show t.val < j.val - 2 by omega]
          · by_cases ht2 : t.val = i.val - 1
            · simp [ht2, show i.val - 1 = j.val - 2 by omega]
            · simp [ht1, ht2, show ¬t.val < j.val - 2 by omega, show t.val ≠ j.val - 2 by omega,
                    show ¬t.val + 1 < j.val - 1 by omega, show t.val + 1 ≠ j.val - 1 by omega,
                    show ¬t.val + 1 < i.val - 1 by omega, show t.val + 1 ≠ i.val - 1 by omega]
        all_goals simp_all
      · have hlt : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < (⟨j.val - 1, by omega⟩ : Fin (n + 1)).val := by
          dsimp; omega
        have hL1 : contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩) ⟨i.val - 1, by omega⟩ =
            β ⟨i.val - 1, by omega⟩ := by
          unfold contractIdx; simp [show i.val - 1 < j.val - 1 by omega]
        have hL2 : contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩) ⟨i.val, by omega⟩ =
            β ⟨i.val, by omega⟩ := by
          unfold contractIdx; simp [show i.val < j.val - 1 by omega]
        have hR1 : contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩) ⟨j.val - 2, by omega⟩ =
            β ⟨j.val - 1, by omega⟩ := by
          unfold contractIdx
          simp [show ¬j.val - 2 < i.val - 1 by omega, show j.val - 2 ≠ i.val - 1 by omega]
          congr 1; ext; dsimp; omega
        have hR2 : contractIdx ⟨i.val - 1, by omega⟩ β (β ⟨i.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩ =
            β ⟨j.val, by omega⟩ := by
          unfold contractIdx
          simp [show ¬j.val - 1 < i.val - 1 by omega, show j.val - 1 ≠ i.val - 1 by omega]
          congr 1; ext; dsimp; omega
        have hsub1 : (⟨j.val - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsub2 : (⟨j.val - 1 - 1, by omega⟩ : Fin n) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hsub1, hsub2, hL1, hL2, hR1, hR2]
        split_ifs <;> try rfl
        congr 1
        exact contractIdx_contractIdx_lt ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hlt β _ _

private lemma gmCobarDiff_comp_zero {k : Type*} [CommRing k] {I : Type*} (wt : I → ℤ)
    (n : ℕ) (c : (Fin n → ℤ) → I → k) :
    gmCobarDiff wt (n + 1) (gmCobarDiff wt n c) = 0 := by
  funext β x
  rw [gmCobarDiff_eq_sum_face]
  have hlin : ∀ j : Fin (n + 3),
      gmFace wt (n + 1) j (gmCobarDiff wt n c) β x =
        ∑ i : Fin (n + 2), (-1 : k) ^ i.val * gmFace wt (n + 1) j (gmFace wt n i c) β x := by
    intro j
    have hstep : ∀ f : (Fin (n + 1) → ℤ) → I → k,
        gmFace wt (n + 1) j f β x =
          if h0 : j.val = 0 then (if β 0 = wt x then f (fun t => β t.succ) x else 0)
          else if hlast : j.val = n + 2 then (if β (Fin.last (n + 1)) = 0 then f (fun t => β t.castSucc) x else 0)
          else (if β ⟨j.val - 1, by omega⟩ = β ⟨j.val, by omega⟩ then
            f (contractIdx ⟨j.val - 1, by omega⟩ β (β ⟨j.val - 1, by omega⟩)) x else 0) :=
      fun _ => rfl
    simp_rw [hstep]
    split_ifs
    · exact gmCobarDiff_eq_sum_face wt n c _ x
    · simp
    · exact gmCobarDiff_eq_sum_face wt n c _ x
    · simp
    · exact gmCobarDiff_eq_sum_face wt n c _ x
    · simp
  simp_rw [hlin, Finset.mul_sum, ← mul_assoc, ← pow_add]
  have hpow : ∀ (j : Fin (n + 3)) (i : Fin (n + 2)),
      (-1 : k) ^ (j.val + i.val) = (-1 : k) ^ (i.val + j.val) := fun j i => by rw [add_comm]
  simp_rw [hpow]
  exact cosimplicial_sum_zero (n + 1)
    (fun i j => gmFace wt (n + 1) j (gmFace wt n i c) β x)
    (fun i j hij => gmFace_comm wt n c i j hij β x)

private lemma gmCobarDiff_zero_iff {k : Type*} [CommRing k] {I : Type*} (wt : I → ℤ)
    (v : I → k) :
    gmCobarDiff wt 0 (fun _ => v) = 0 ↔ ∀ i : I, wt i ≠ 0 → v i = 0 := by
  constructor
  · intro h i hwt
    have hv := congr_fun (congr_fun h (fun _ => 0)) i
    unfold gmCobarDiff at hv
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one,
      neg_mul, one_mul, Pi.zero_apply] at hv
    have hne : (0 : ℤ) ≠ wt i := hwt.symm
    simp only [hne, ↓reduceIte, zero_add, neg_eq_zero] at hv
    exact hv
  · intro h
    funext β i
    unfold gmCobarDiff
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one,
      neg_mul, one_mul, Pi.zero_apply]
    have h0 : β (Fin.last 0) = β 0 := rfl
    rw [h0]
    by_cases hw : wt i = 0
    · rw [hw]; split_ifs <;> simp
    · rw [h i hw]; split_ifs <;> simp

private lemma gmCobarDiff_homotopy {k : Type*} [CommRing k] {I : Type*} (wt : I → ℤ)
    (n : ℕ) (c : (Fin (n + 1) → ℤ) → I → k) :
    gmCobarDiff wt n (gmHomotopy n c) +
      gmHomotopy (n + 1) (gmCobarDiff wt (n + 1) c) = c := by
  funext β x
  simp only [Pi.add_apply]
  unfold gmCobarDiff gmHomotopy
  dsimp only
  rw [Fin.sum_univ_castSucc]
  have hsnoc0 : snocIdx β 0 0 = β 0 := by unfold snocIdx; simp
  have hsnoc_succ : (fun t : Fin (n + 1) => snocIdx β 0 t.succ) =
      snocIdx (fun t : Fin n => β t.succ) 0 := by
    funext t; unfold snocIdx
    by_cases h : t.val < n
    · simp [h, show t.val + 1 < n + 1 by omega]
    · simp [h, show ¬t.val + 1 < n + 1 by omega]
  have hsnoc_last : snocIdx β 0 (Fin.last (n + 1)) = 0 := by unfold snocIdx; simp
  have hsnoc_cast : (fun t : Fin (n + 1) => snocIdx β 0 t.castSucc) = β := by
    funext t; unfold snocIdx; simp [t.isLt]
  have hmid : (∑ j : Fin n, (-1 : k) ^ (j.castSucc.val + 1) *
        (if snocIdx β 0 j.castSucc.castSucc = snocIdx β 0 j.castSucc.succ then
          c (contractIdx j.castSucc (snocIdx β 0) (snocIdx β 0 j.castSucc.castSucc)) x else 0)) =
      ∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        (if β j.castSucc = β j.succ then
          c (snocIdx (contractIdx j β (β j.castSucc)) 0) x else 0) := by
    apply Finset.sum_congr rfl; intro j _
    have h1 : snocIdx β 0 j.castSucc.castSucc = β j.castSucc := by
      unfold snocIdx; simp [show j.val < n + 1 by omega]; rfl
    have h2 : snocIdx β 0 j.castSucc.succ = β j.succ := by
      unfold snocIdx; simp [show j.val + 1 < n + 1 by omega]; rfl
    have h3 : contractIdx j.castSucc (snocIdx β 0) (β j.castSucc) =
        snocIdx (contractIdx j β (β j.castSucc)) 0 := by
      funext t; unfold contractIdx snocIdx
      by_cases hlt : t.val < j.val
      · simp [hlt, show t.val < n by omega, show t.val < n + 1 by omega]
      · by_cases heq : t.val = j.val
        · simp [heq, show j.val < n by omega]
        · by_cases htn : t.val < n
          · simp [hlt, heq, htn, show t.val + 1 < n + 1 by omega]
          · simp [hlt, heq, htn, show ¬t.val + 1 < n + 1 by omega]
    rw [h1, h2, h3]; rfl
  have hlast_mid : snocIdx β 0 (Fin.last n).castSucc = β (Fin.last n) := by
    unfold snocIdx; simp; rfl
  have hlast_mid2 : snocIdx β 0 (Fin.last n).succ = 0 := by
    unfold snocIdx; simp
  have hlast_contract : contractIdx (Fin.last n) (snocIdx β 0) (β (Fin.last n)) =
      snocIdx (fun t => β t.castSucc) (β (Fin.last n)) := by
    funext t; unfold contractIdx snocIdx
    by_cases hlt : t.val < n
    · simp [hlt, show t.val < n + 1 by omega]
    · simp [show t.val = n by omega]
  have hlast_eq : (if β (Fin.last n) = 0 then
        c (snocIdx (fun t => β t.castSucc) (β (Fin.last n))) x else 0) =
      if β (Fin.last n) = 0 then c (snocIdx (fun t => β t.castSucc) 0) x else 0 := by
    split_ifs with h
    · rw [h]
    · rfl
  rw [hsnoc0, hsnoc_succ, hsnoc_last, hsnoc_cast, hmid, hlast_mid, hlast_mid2, hlast_contract,
      hlast_eq, if_pos rfl]
  simp only [Fin.val_last]
  have hpow1 : (-1 : k) ^ (n + 2) * (-1 : k) ^ (n + 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpow2 : (-1 : k) ^ (n + 2) * (-1 : k) ^ (n + 1) = -1 := by
    rw [← pow_add, show (n + 2) + (n + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hpow3 : (-1 : k) ^ (n + 1) * (-1 : k) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h0_cancel :
      (if β 0 = wt x then (-1 : k) ^ (n + 1) * c (snocIdx (fun t => β t.succ) 0) x else 0) +
      (-1 : k) ^ (n + 2) * (if β 0 = wt x then c (snocIdx (fun t => β t.succ) 0) x else 0) = 0 := by
    split_ifs
    · rw [pow_succ]; ring
    · simp
  have hmid_cancel :
      (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        (if β j.castSucc = β j.succ then
          (-1 : k) ^ (n + 1) * c (snocIdx (contractIdx j β (β j.castSucc)) 0) x else 0)) +
      (-1 : k) ^ (n + 2) * (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        (if β j.castSucc = β j.succ then
          c (snocIdx (contractIdx j β (β j.castSucc)) 0) x else 0)) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    split_ifs
    · rw [pow_succ]; ring
    · simp
  have hlast_cancel :
      (-1 : k) ^ (n + 1) * (if β (Fin.last n) = 0 then
        (-1 : k) ^ (n + 1) * c (snocIdx (fun t => β t.castSucc) 0) x else 0) +
      (-1 : k) ^ (n + 2) * ((-1 : k) ^ (n + 1) * (if β (Fin.last n) = 0 then
        c (snocIdx (fun t => β t.castSucc) 0) x else 0)) = 0 := by
    split_ifs
    · rw [← mul_assoc, hpow3, ← mul_assoc, hpow2]; ring
    · simp
  calc
    (if β 0 = wt x then (-1 : k) ^ (n + 1) * c (snocIdx (fun t => β t.succ) 0) x else 0) +
      (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
        (if β j.castSucc = β j.succ then
          (-1 : k) ^ (n + 1) * c (snocIdx (contractIdx j β (β j.castSucc)) 0) x else 0)) +
      (-1 : k) ^ (n + 1) * (if β (Fin.last n) = 0 then
        (-1 : k) ^ (n + 1) * c (snocIdx (fun t => β t.castSucc) 0) x else 0) +
      (-1 : k) ^ (n + 2) *
        ((if β 0 = wt x then c (snocIdx (fun t => β t.succ) 0) x else 0) +
          ((∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
            (if β j.castSucc = β j.succ then
              c (snocIdx (contractIdx j β (β j.castSucc)) 0) x else 0)) +
            (-1 : k) ^ (n + 1) * (if β (Fin.last n) = 0 then
              c (snocIdx (fun t => β t.castSucc) 0) x else 0)) +
          (-1 : k) ^ (n + 2) * c β x)
      = ((if β 0 = wt x then (-1 : k) ^ (n + 1) * c (snocIdx (fun t => β t.succ) 0) x else 0) +
          (-1 : k) ^ (n + 2) * (if β 0 = wt x then c (snocIdx (fun t => β t.succ) 0) x else 0)) +
        ((∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
          (if β j.castSucc = β j.succ then
            (-1 : k) ^ (n + 1) * c (snocIdx (contractIdx j β (β j.castSucc)) 0) x else 0)) +
          (-1 : k) ^ (n + 2) * (∑ j : Fin n, (-1 : k) ^ (j.val + 1) *
            (if β j.castSucc = β j.succ then
              c (snocIdx (contractIdx j β (β j.castSucc)) 0) x else 0))) +
        ((-1 : k) ^ (n + 1) * (if β (Fin.last n) = 0 then
            (-1 : k) ^ (n + 1) * c (snocIdx (fun t => β t.castSucc) 0) x else 0) +
          (-1 : k) ^ (n + 2) * ((-1 : k) ^ (n + 1) * (if β (Fin.last n) = 0 then
            c (snocIdx (fun t => β t.castSucc) 0) x else 0))) +
        ((-1 : k) ^ (n + 2) * (-1 : k) ^ (n + 2)) * c β x := by ring
    _ = 0 + 0 + 0 + 1 * c β x := by rw [h0_cancel, hmid_cancel, hlast_cancel, hpow1]
    _ = c β x := by ring

/-! ### Part 3: Positive-characteristic non-vanishing for reductive `SL_2` -/

private lemma symPMat_poly_identity {R : Type*} [CommRing R] (p : ℕ)
    (a b c d : R) (u v : Polynomial R) (i : Fin (p + 1)) :
    (Polynomial.C a * u + Polynomial.C c * v) ^ i.val *
      (Polynomial.C b * u + Polynomial.C d * v) ^ (p - i.val) =
      ∑ j : Fin (p + 1), Polynomial.C (symPMat p a b c d j i) * u ^ j.val * v ^ (p - j.val) := by
  rw [add_pow, add_pow, Finset.sum_mul_sum]
  have hre :
      ∑ x ∈ Finset.range (i.val + 1) ×ˢ Finset.range (p - i.val + 1),
        (Polynomial.C a * u) ^ x.1 * (Polynomial.C c * v) ^ (i.val - x.1) * ↑(i.val.choose x.1) *
          ((Polynomial.C b * u) ^ x.2 * (Polynomial.C d * v) ^ (p - i.val - x.2) *
            ↑((p - i.val).choose x.2)) =
      ∑ j : Fin (p + 1),
        ∑ r ∈ Finset.range (j.val + 1),
          (if r ≤ i.val ∧ j.val - r ≤ p - i.val then
            Polynomial.C (((Nat.choose i.val r * Nat.choose (p - i.val) (j.val - r) : ℕ) : R) *
              a ^ r * c ^ (i.val - r) * b ^ (j.val - r) * d ^ ((p - i.val) - (j.val - r))) *
              u ^ j.val * v ^ (p - j.val)
          else 0) := by
    symm
    rw [← Finset.sum_sigma (s := Finset.univ) (t := fun j : Fin (p + 1) => Finset.range (j.val + 1))
      (f := fun x : (j : Fin (p + 1)) × ℕ =>
        if x.2 ≤ i.val ∧ x.1.val - x.2 ≤ p - i.val then
          Polynomial.C (((Nat.choose i.val x.2 * Nat.choose (p - i.val) (x.1.val - x.2) : ℕ) : R) *
            a ^ x.2 * c ^ (i.val - x.2) * b ^ (x.1.val - x.2) *
            d ^ ((p - i.val) - (x.1.val - x.2))) *
            u ^ x.1.val * v ^ (p - x.1.val)
        else 0)]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun x : (j : Fin (p + 1)) × ℕ => x.2 ≤ i.val ∧ x.1.val - x.2 ≤ p - i.val)]
    have hzero :
        ∑ x ∈ (Finset.univ.sigma (fun j : Fin (p + 1) => Finset.range (j.val + 1))).filter
          (fun x => ¬(x.2 ≤ i.val ∧ x.1.val - x.2 ≤ p - i.val)),
          (if x.2 ≤ i.val ∧ x.1.val - x.2 ≤ p - i.val then
            Polynomial.C (((Nat.choose i.val x.2 * Nat.choose (p - i.val) (x.1.val - x.2) : ℕ) : R) *
              a ^ x.2 * c ^ (i.val - x.2) * b ^ (x.1.val - x.2) *
              d ^ ((p - i.val) - (x.1.val - x.2))) *
              u ^ x.1.val * v ^ (p - x.1.val)
          else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_filter] at hx
      rw [if_neg hx.2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun x _ => (x.2, x.1.val - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
        true_and, Finset.mem_product] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
        true_and] at hx₁ hx₂
      have h1 : x₁.2 = x₂.2 := congr_arg Prod.fst heq
      have h2 : x₁.1.val - x₁.2 = x₂.1.val - x₂.2 := congr_arg Prod.snd heq
      cases x₁ with | mk j₁ r₁ =>
      cases x₂ with | mk j₂ r₂ =>
      dsimp at h1 h2 hx₁ hx₂
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst h1; subst hj; rfl
    · intro y hy
      simp only [Finset.mem_product, Finset.mem_range] at hy
      have hsum_le : y.1 + y.2 < p + 1 := by omega
      refine ⟨⟨⟨y.1 + y.2, hsum_le⟩, y.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
          true_and]
        omega
      · exact Prod.ext rfl (by dsimp; omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
        true_and] at hx
      rw [if_pos hx.2]
      have hu : u ^ x.1.val = u ^ x.2 * u ^ (x.1.val - x.2) := by
        rw [← pow_add]; congr 1; omega
      have hv : v ^ (p - x.1.val) = v ^ (i.val - x.2) * v ^ ((p - i.val) - (x.1.val - x.2)) := by
        rw [← pow_add]; congr 1; omega
      rw [hu, hv, mul_pow, mul_pow, mul_pow, mul_pow]
      simp only [map_mul, map_pow, map_natCast, Nat.cast_mul]
      ring
  rw [← Finset.sum_product', hre]
  apply Finset.sum_congr rfl; intro j _
  unfold symPMat
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  split_ifs <;> simp

private lemma symPMat_one {R : Type*} [CommRing R] (p : ℕ) :
    symPMat (R := R) p 1 0 0 1 = 1 := by
  ext j i
  rw [Matrix.one_apply]
  have hid := symPMat_poly_identity p (1 : R) 0 0 1 Polynomial.X 1 i
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, one_pow, mul_one] at hid
  have hcoeff := congr_arg (fun P => P.coeff j.val) hid
  rw [Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff] at hcoeff
  have hrhs : (∑ x : Fin (p + 1), (Polynomial.C (symPMat p (1 : R) 0 0 1 x i) * Polynomial.X ^ x.val).coeff j.val) =
      symPMat p (1 : R) 0 0 1 j i := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj
      have hne : j.val ≠ x.val := fun h => hxj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [hrhs] at hcoeff
  rw [← hcoeff]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [hji, hne]

private lemma symPMat_mul {R : Type*} [CommRing R] (p : ℕ)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    symPMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
    symPMat p a₁ b₁ c₁ d₁ * symPMat p a₂ b₂ c₂ d₂ := by
  ext j i
  rw [Matrix.mul_apply]
  let u : Polynomial R := Polynomial.C a₁ * Polynomial.X + Polynomial.C c₁
  let v : Polynomial R := Polynomial.C b₁ * Polynomial.X + Polynomial.C d₁
  have h1 := symPMat_poly_identity p a₂ b₂ c₂ d₂ u v i
  have hL1 : Polynomial.C a₂ * u + Polynomial.C c₂ * v =
      Polynomial.C (a₁ * a₂ + b₁ * c₂) * Polynomial.X + Polynomial.C (c₁ * a₂ + d₁ * c₂) * 1 := by
    dsimp [u, v]; simp only [map_add, map_mul, mul_one]; ring
  have hL2 : Polynomial.C b₂ * u + Polynomial.C d₂ * v =
      Polynomial.C (a₁ * b₂ + b₁ * d₂) * Polynomial.X + Polynomial.C (c₁ * b₂ + d₁ * d₂) * 1 := by
    dsimp [u, v]; simp only [map_add, map_mul, mul_one]; ring
  rw [hL1, hL2] at h1
  have h2 := symPMat_poly_identity p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
    (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) Polynomial.X 1 i
  have h3 : ∀ k : Fin (p + 1),
      u ^ k.val * v ^ (p - k.val) =
        ∑ m : Fin (p + 1), Polynomial.C (symPMat p a₁ b₁ c₁ d₁ m k) * Polynomial.X ^ m.val := by
    intro k
    have hk := symPMat_poly_identity p a₁ b₁ c₁ d₁ Polynomial.X 1 k
    simpa [u, v] using hk
  have hpoly :
      (∑ m : Fin (p + 1), Polynomial.C (symPMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
          (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) m i) * Polynomial.X ^ m.val) =
      ∑ m : Fin (p + 1), Polynomial.C (∑ k : Fin (p + 1), symPMat p a₁ b₁ c₁ d₁ m k *
          symPMat p a₂ b₂ c₂ d₂ k i) * Polynomial.X ^ m.val := by
    calc
      _ = (Polynomial.C (a₁ * a₂ + b₁ * c₂) * Polynomial.X + Polynomial.C (c₁ * a₂ + d₁ * c₂) * 1) ^ i.val *
            (Polynomial.C (a₁ * b₂ + b₁ * d₂) * Polynomial.X + Polynomial.C (c₁ * b₂ + d₁ * d₂) * 1) ^ (p - i.val) := by
          simpa using h2.symm
      _ = ∑ k : Fin (p + 1), Polynomial.C (symPMat p a₂ b₂ c₂ d₂ k i) * (u ^ k.val * v ^ (p - k.val)) := by
          simpa [mul_assoc] using h1
      _ = ∑ k : Fin (p + 1), Polynomial.C (symPMat p a₂ b₂ c₂ d₂ k i) *
            ∑ m : Fin (p + 1), Polynomial.C (symPMat p a₁ b₁ c₁ d₁ m k) * Polynomial.X ^ m.val := by
          simp_rw [h3]
      _ = ∑ m : Fin (p + 1), Polynomial.C (∑ k : Fin (p + 1), symPMat p a₁ b₁ c₁ d₁ m k *
            symPMat p a₂ b₂ c₂ d₂ k i) * Polynomial.X ^ m.val := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [map_mul]; ring
  have hcoeff := congr_arg (fun P => P.coeff j.val) hpoly
  simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  have hsimp : ∀ f : Fin (p + 1) → R,
      (∑ x : Fin (p + 1), if j.val = x.val then f x else 0) = f j := by
    intro f
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; rw [if_neg (fun h => hxj (Fin.ext h.symm))]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [hsimp, hsimp] at hcoeff
  exact hcoeff

private lemma symPMat_charp_vanish {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} [CharP k p] (hp : Nat.Prime p) (a b c d : R) (j : Fin (p - 1)) :
    symPMat p a b c d ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 ∧
    symPMat p a b c d ⟨j.val + 1, by omega⟩ ⟨p, by omega⟩ = 0 := by
  have hp0 : (p : R) = 0 := by
    have h1 : (p : k) = 0 := CharP.cast_eq_zero k p
    rw [← map_natCast (algebraMap k R) p, h1, map_zero]
  have hch : ((Nat.choose p (j.val + 1) : ℕ) : R) = 0 := by
    have hdvd : p ∣ Nat.choose p (j.val + 1) :=
      hp.dvd_choose_self (by omega) (by omega)
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.cast_mul, hp0, zero_mul]
  constructor
  · unfold symPMat; dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [show j.val + 1 ≤ p by omega, hch]
    · intro r _ hr0
      rw [if_neg (by omega)]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · unfold symPMat; dsimp only
    rw [Finset.sum_eq_single (j.val + 1)]
    · simp [show j.val + 1 ≤ p by omega, hch]
    · intro r hr hne
      simp only [Finset.mem_range] at hr
      rw [if_neg (by omega)]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))

private lemma symPMat_corner_entries {R : Type*} [CommRing R] {p : ℕ} (hp : 2 ≤ p)
    (a b c d : R) :
    symPMat p a b c d ⟨0, by omega⟩ ⟨0, by omega⟩ = d ^ p ∧
    symPMat p a b c d ⟨0, by omega⟩ ⟨p, by omega⟩ = c ^ p ∧
    symPMat p a b c d ⟨p, by omega⟩ ⟨0, by omega⟩ = b ^ p ∧
    symPMat p a b c d ⟨p, by omega⟩ ⟨p, by omega⟩ = a ^ p ∧
    (∀ i : Fin (p - 1),
      symPMat p a b c d ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ = c ^ (i.val + 1) * d ^ (p - (i.val + 1)) ∧
      symPMat p a b c d ⟨p, by omega⟩ ⟨i.val + 1, by omega⟩ = a ^ (i.val + 1) * b ^ (p - (i.val + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold symPMat; simp
  · unfold symPMat; simp
  · unfold symPMat; dsimp only
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0; rw [if_neg (by omega)]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · unfold symPMat; dsimp only
    rw [Finset.sum_eq_single p]
    · simp
    · intro r hr hrp; simp only [Finset.mem_range] at hr; rw [if_neg (by omega)]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · unfold symPMat; dsimp only
    simp only [Nat.reduceAdd, Finset.sum_range_one, Nat.zero_le, tsub_zero, and_self, ↓reduceIte,
      Nat.choose_zero_right, mul_one, Nat.cast_one, pow_zero, one_mul]
  · unfold symPMat; dsimp only
    rw [Finset.sum_eq_single (i.val + 1)]
    · simp
    · intro r hr hne; simp only [Finset.mem_range] at hr; rw [if_neg (by omega)]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))

private lemma sum_fin_succ_split {R : Type*} [CommRing R] {p : ℕ} (hp : 2 ≤ p)
    (f : Fin (p + 1) → R) :
    (∑ k : Fin (p + 1), f k) =
      f ⟨0, by omega⟩ + f ⟨p, by omega⟩ +
        ∑ k : Fin (p - 1), f ⟨k.val + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  have h1 : (∑ k : Fin p, f k.succ) =
      (∑ k : Fin (p - 1), f ⟨k.val + 1, by omega⟩) + f ⟨p, by omega⟩ := by
    have hpm : p = (p - 1) + 1 := by omega
    let e : Fin ((p - 1) + 1) ≃ Fin p := finCongr hpm.symm
    rw [← Fintype.sum_equiv e (fun x => f (e x).succ) (fun x => f x.succ) (fun _ => rfl)]
    rw [Fin.sum_univ_castSucc]
    congr 1; congr 1; ext
    show (e (Fin.last (p - 1))).val + 1 = p
    simp [e]; omega
  rw [h1]
  have h0 : (0 : Fin (p + 1)) = ⟨0, by omega⟩ := rfl
  rw [h0]; ring

private lemma sl2_part3b {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} [CharP k p] (hp : Nat.Prime p)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R)
    (hdet1 : a₁ * d₁ - b₁ * c₁ = 1) (hdet2 : a₂ * d₂ - b₂ * c₂ = 1) :
    (∀ j : Fin (p - 1),
      symPMat p a₁ b₁ c₁ d₁ ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      symPMat p a₁ b₁ c₁ d₁ ⟨j.val + 1, by omega⟩ ⟨p, by omega⟩ = 0) ∧
    frobTwistMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      frobTwistMat p a₁ b₁ c₁ d₁ * frobTwistMat p a₂ b₂ c₂ d₂ ∧
    quotSymMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      quotSymMat p a₁ b₁ c₁ d₁ * quotSymMat p a₂ b₂ c₂ d₂ ∧
    quotSymMat p a₁ b₁ c₁ d₁ * quotSymMat p d₁ (-b₁) (-c₁) a₁ = 1 ∧
    sl2Cocycle p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      frobTwistMat p a₁ b₁ c₁ d₁ * sl2Cocycle p a₂ b₂ c₂ d₂ *
        quotSymMat p d₁ (-b₁) (-c₁) a₁ +
      sl2Cocycle p a₁ b₁ c₁ d₁ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hvan1 := symPMat_charp_vanish (k := k) hp a₁ b₁ c₁ d₁
  have hvan2 := symPMat_charp_vanish (k := k) hp a₂ b₂ c₂ d₂
  have hcor1 := symPMat_corner_entries hp2 a₁ b₁ c₁ d₁
  have hcor2 := symPMat_corner_entries hp2 a₂ b₂ c₂ d₂
  have hcor12 := symPMat_corner_entries hp2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
    (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂)
  have hmul := symPMat_mul p a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
  have hfrob : frobTwistMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      frobTwistMat p a₁ b₁ c₁ d₁ * frobTwistMat p a₂ b₂ c₂ d₂ := by
    ext r s
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s
    · have hm := congr_fun (congr_fun hmul ⟨0, by omega⟩) ⟨0, by omega⟩
      rw [Matrix.mul_apply, sum_fin_succ_split hp2] at hm
      have h0 : ∑ k : Fin (p - 1), symPMat p a₁ b₁ c₁ d₁ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
          symPMat p a₂ b₂ c₂ d₂ ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [(hvan2 k).1, mul_zero]
      rw [h0, add_zero, hcor12.1, hcor1.1, hcor1.2.1, hcor2.1, hcor2.2.2.1] at hm
      simpa [frobTwistMat] using hm
    · have hm := congr_fun (congr_fun hmul ⟨0, by omega⟩) ⟨p, by omega⟩
      rw [Matrix.mul_apply, sum_fin_succ_split hp2] at hm
      have h0 : ∑ k : Fin (p - 1), symPMat p a₁ b₁ c₁ d₁ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
          symPMat p a₂ b₂ c₂ d₂ ⟨k.val + 1, by omega⟩ ⟨p, by omega⟩ = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [(hvan2 k).2, mul_zero]
      rw [h0, add_zero, hcor12.2.1, hcor1.1, hcor1.2.1, hcor2.2.1, hcor2.2.2.2.1] at hm
      simpa [frobTwistMat] using hm
    · have hm := congr_fun (congr_fun hmul ⟨p, by omega⟩) ⟨0, by omega⟩
      rw [Matrix.mul_apply, sum_fin_succ_split hp2] at hm
      have h0 : ∑ k : Fin (p - 1), symPMat p a₁ b₁ c₁ d₁ ⟨p, by omega⟩ ⟨k.val + 1, by omega⟩ *
          symPMat p a₂ b₂ c₂ d₂ ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [(hvan2 k).1, mul_zero]
      rw [h0, add_zero, hcor12.2.2.1, hcor1.2.2.1, hcor1.2.2.2.1, hcor2.1, hcor2.2.2.1] at hm
      simpa [frobTwistMat] using hm
    · have hm := congr_fun (congr_fun hmul ⟨p, by omega⟩) ⟨p, by omega⟩
      rw [Matrix.mul_apply, sum_fin_succ_split hp2] at hm
      have h0 : ∑ k : Fin (p - 1), symPMat p a₁ b₁ c₁ d₁ ⟨p, by omega⟩ ⟨k.val + 1, by omega⟩ *
          symPMat p a₂ b₂ c₂ d₂ ⟨k.val + 1, by omega⟩ ⟨p, by omega⟩ = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [(hvan2 k).2, mul_zero]
      rw [h0, add_zero, hcor12.2.2.2.1, hcor1.2.2.1, hcor1.2.2.2.1, hcor2.2.1, hcor2.2.2.2.1] at hm
      simpa [frobTwistMat] using hm
  have hquot_any : ∀ (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : R),
      quotSymMat p (x₁ * x₂ + y₁ * z₂) (x₁ * y₂ + y₁ * w₂)
        (z₁ * x₂ + w₁ * z₂) (z₁ * y₂ + w₁ * w₂) =
      quotSymMat p x₁ y₁ z₁ w₁ * quotSymMat p x₂ y₂ z₂ w₂ := by
    intro x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂
    ext j i
    rw [Matrix.mul_apply]
    have hm := congr_fun (congr_fun (symPMat_mul p x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂)
      ⟨j.val + 1, by omega⟩) ⟨i.val + 1, by omega⟩
    rw [Matrix.mul_apply, sum_fin_succ_split hp2] at hm
    have hv := symPMat_charp_vanish (k := k) hp x₁ y₁ z₁ w₁ j
    rw [hv.1, hv.2, zero_mul, zero_mul, add_zero, zero_add] at hm
    exact hm
  have hquot_one : quotSymMat (R := R) p 1 0 0 1 = 1 := by
    ext j i
    rw [Matrix.one_apply]
    have h1 := congr_fun (congr_fun (symPMat_one (R := R) p) ⟨j.val + 1, by omega⟩) ⟨i.val + 1, by omega⟩
    rw [Matrix.one_apply] at h1
    by_cases hji : j = i
    · subst hji; simpa [quotSymMat] using h1
    · have hne : (⟨j.val + 1, by omega⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; exact hji (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
      simpa [quotSymMat, hji, hne] using h1
  have hinv1 : quotSymMat p a₁ b₁ c₁ d₁ * quotSymMat p d₁ (-b₁) (-c₁) a₁ = 1 := by
    rw [← hquot_any]
    have h1 : a₁ * d₁ + b₁ * -c₁ = 1 := by rw [← hdet1]; ring
    have h2 : a₁ * -b₁ + b₁ * a₁ = 0 := by ring
    have h3 : c₁ * d₁ + d₁ * -c₁ = 0 := by ring
    have h4 : c₁ * -b₁ + d₁ * a₁ = 1 := by rw [← hdet1]; ring
    rw [h1, h2, h3, h4, hquot_one]
  have hinv2 : quotSymMat p a₂ b₂ c₂ d₂ * quotSymMat p d₂ (-b₂) (-c₂) a₂ = 1 := by
    rw [← hquot_any]
    have h1 : a₂ * d₂ + b₂ * -c₂ = 1 := by rw [← hdet2]; ring
    have h2 : a₂ * -b₂ + b₂ * a₂ = 0 := by ring
    have h3 : c₂ * d₂ + d₂ * -c₂ = 0 := by ring
    have h4 : c₂ * -b₂ + d₂ * a₂ = 1 := by rw [← hdet2]; ring
    rw [h1, h2, h3, h4, hquot_one]
  have hext : extBlockMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      frobTwistMat p a₁ b₁ c₁ d₁ * extBlockMat p a₂ b₂ c₂ d₂ +
      extBlockMat p a₁ b₁ c₁ d₁ * quotSymMat p a₂ b₂ c₂ d₂ := by
    ext r i
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r
    · have hm := congr_fun (congr_fun hmul ⟨0, by omega⟩) ⟨i.val + 1, by omega⟩
      rw [Matrix.mul_apply, sum_fin_succ_split hp2] at hm
      rw [(hcor12.2.2.2.2 i).1, hcor1.1, hcor1.2.1, (hcor2.2.2.2.2 i).1, (hcor2.2.2.2.2 i).2] at hm
      have hmid : (∑ k : Fin (p - 1), symPMat p a₁ b₁ c₁ d₁ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
          symPMat p a₂ b₂ c₂ d₂ ⟨k.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩) =
          ∑ k : Fin (p - 1), extBlockMat p a₁ b₁ c₁ d₁ 0 k * quotSymMat p a₂ b₂ c₂ d₂ k i := by
        apply Finset.sum_congr rfl; intro k _
        rw [(hcor1.2.2.2.2 k).1]; rfl
      rw [hmid] at hm
      simpa [frobTwistMat, extBlockMat] using hm
    · have hm := congr_fun (congr_fun hmul ⟨p, by omega⟩) ⟨i.val + 1, by omega⟩
      rw [Matrix.mul_apply, sum_fin_succ_split hp2] at hm
      rw [(hcor12.2.2.2.2 i).2, hcor1.2.2.1, hcor1.2.2.2.1, (hcor2.2.2.2.2 i).1, (hcor2.2.2.2.2 i).2] at hm
      have hmid : (∑ k : Fin (p - 1), symPMat p a₁ b₁ c₁ d₁ ⟨p, by omega⟩ ⟨k.val + 1, by omega⟩ *
          symPMat p a₂ b₂ c₂ d₂ ⟨k.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩) =
          ∑ k : Fin (p - 1), extBlockMat p a₁ b₁ c₁ d₁ 1 k * quotSymMat p a₂ b₂ c₂ d₂ k i := by
        apply Finset.sum_congr rfl; intro k _
        rw [(hcor1.2.2.2.2 k).2]; rfl
      rw [hmid] at hm
      simpa [frobTwistMat, extBlockMat] using hm
  have hcoc : sl2Cocycle p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      frobTwistMat p a₁ b₁ c₁ d₁ * sl2Cocycle p a₂ b₂ c₂ d₂ *
        quotSymMat p d₁ (-b₁) (-c₁) a₁ +
      sl2Cocycle p a₁ b₁ c₁ d₁ := by
    unfold sl2Cocycle
    have hqinv : quotSymMat p (c₁ * b₂ + d₁ * d₂) (-(a₁ * b₂ + b₁ * d₂))
        (-(c₁ * a₂ + d₁ * c₂)) (a₁ * a₂ + b₁ * c₂) =
        quotSymMat p d₂ (-b₂) (-c₂) a₂ * quotSymMat p d₁ (-b₁) (-c₁) a₁ := by
      rw [← hquot_any]
      congr 1 <;> ring
    rw [hext, hqinv, Matrix.add_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (quotSymMat p a₂ b₂ c₂ d₂), hinv2, Matrix.one_mul]
  exact ⟨hvan1, hfrob, hquot_any a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂, hinv1, hcoc⟩

private lemma sl2_part3c (k : Type) [Field k] (p : ℕ) [CharP k p] (hp : Nat.Prime p) :
    ¬ ∃ Φ : Matrix (Fin 2) (Fin (p - 1)) k,
      ∀ (R : Type) [CommRing R] [Algebra k R] (a b c d : R),
        a * d - b * c = 1 →
        sl2Cocycle p a b c d =
          frobTwistMat p a b c d * Φ.map (algebraMap k R) *
            quotSymMat p d (-b) (-c) a -
          Φ.map (algebraMap k R) := by
  have hp2 : 2 ≤ p := hp.two_le
  rintro ⟨Φ, hΦ⟩
  -- Step 1: Evaluate on the diagonal torus `diag(T 1, T (-1))` in `LaurentPolynomial k`
  have htorus := hΦ (LaurentPolynomial k) (LaurentPolynomial.T 1) 0 0 (LaurentPolynomial.T (-1))
    (by rw [← LaurentPolynomial.T_add]; simp)
  have hPhi_zero : Φ = 0 := by
    ext r i
    have hdiag_ext : extBlockMat p (LaurentPolynomial.T (1 : ℤ)) (0 : LaurentPolynomial k) 0
        (LaurentPolynomial.T (-1)) = 0 := by
      ext r' i'
      unfold extBlockMat
      split_ifs
      · rw [zero_pow (by omega), zero_mul]; rfl
      · rw [zero_pow (by omega), mul_zero]; rfl
    have hdiag_coc : sl2Cocycle p (LaurentPolynomial.T (1 : ℤ)) (0 : LaurentPolynomial k) 0
        (LaurentPolynomial.T (-1)) = 0 := by
      unfold sl2Cocycle; rw [hdiag_ext, Matrix.zero_mul]
    rw [hdiag_coc] at htorus
    have hdiag_quot : ∀ j' i' : Fin (p - 1),
        quotSymMat p (LaurentPolynomial.T (-1 : ℤ)) (-(0 : LaurentPolynomial k)) (-0)
          (LaurentPolynomial.T 1) j' i' =
        if j' = i' then LaurentPolynomial.T ((p : ℤ) - 2 * (i'.val + 1 : ℤ)) else 0 := by
      intro j' i'
      unfold quotSymMat symPMat; dsimp only
      simp only [neg_zero]
      by_cases hji : j' = i'
      · subst hji
        rw [if_pos rfl]
        rw [Finset.sum_eq_single (j'.val + 1)]
        · simp only [le_refl, tsub_self, zero_le, and_self, ↓reduceIte, Nat.choose_self,
            Nat.choose_zero_right, mul_one, Nat.cast_one, one_mul, pow_zero, mul_one]
          rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
          congr 1; omega
        · intro t ht hne
          simp only [Finset.mem_range] at ht
          split_ifs with hc
          · rw [zero_pow (by omega)]; ring
          · rfl
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [if_neg hji]
        apply Finset.sum_eq_zero; intro t ht
        simp only [Finset.mem_range] at ht
        split_ifs with hc
        · have hne : j'.val ≠ i'.val := fun h => hji (Fin.ext h)
          by_cases hti : t = i'.val + 1
          · rw [show (0 : LaurentPolynomial k) ^ (j'.val + 1 - t) = 0 from zero_pow (by omega)]; ring
          · rw [show (0 : LaurentPolynomial k) ^ (i'.val + 1 - t) = 0 from zero_pow (by omega)]; ring
        · rfl
    have hent := congr_fun (congr_fun htorus r) i
    simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply] at hent
    rw [Finset.sum_eq_single i] at hent
    · rw [hdiag_quot i i, if_pos rfl] at hent
      rw [Fin.sum_univ_two] at hent
      have hmap : ∀ c : k, algebraMap k (LaurentPolynomial k) c = LaurentPolynomial.C c := by
        intro c; exact (LaurentPolynomial.C_eq_algebraMap c).symm
      fin_cases r
      · simp only [frobTwistMat, Fin.val_zero, Fin.val_one, zero_pow (by omega : p ≠ 0),
          zero_mul, add_zero, hmap] at hent
        rw [LaurentPolynomial.T_pow, mul_comm (LaurentPolynomial.T _), mul_assoc,
            ← LaurentPolynomial.T_add] at hent
        have hexp : (p : ℤ) * (-1 : ℤ) + ((p : ℤ) - 2 * (i.val + 1 : ℤ)) = -2 * (i.val + 1 : ℤ) := by ring
        rw [hexp] at hent
        have hcoef := congr_arg (fun P : LaurentPolynomial k => P.coeff (-2 * (i.val + 1 : ℤ))) hent
        rw [lp_C_mul_T_eq_single, lp_C_eq_single, AddMonoidAlgebra.coeff_zero,
          AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
          AddMonoidAlgebra.coeff_single] at hcoef
        simp only [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by omega : (-2 * (i.val + 1 : ℤ)) ≠ 0), sub_zero] at hcoef
        exact hcoef.symm
      · simp only [frobTwistMat, Fin.val_zero, Fin.val_one, zero_pow (by omega : p ≠ 0),
          zero_mul, zero_add, hmap] at hent
        rw [LaurentPolynomial.T_pow, mul_comm (LaurentPolynomial.T _), mul_assoc,
            ← LaurentPolynomial.T_add] at hent
        have hexp : (p : ℤ) * (1 : ℤ) + ((p : ℤ) - 2 * (i.val + 1 : ℤ)) = 2 * (p : ℤ) - 2 * (i.val + 1 : ℤ) := by ring
        rw [hexp] at hent
        have hcoef := congr_arg (fun P : LaurentPolynomial k => P.coeff (2 * (p : ℤ) - 2 * (i.val + 1 : ℤ))) hent
        rw [lp_C_mul_T_eq_single, lp_C_eq_single, AddMonoidAlgebra.coeff_zero,
          AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
          AddMonoidAlgebra.coeff_single] at hcoef
        simp only [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by omega : (2 * (p : ℤ) - 2 * (i.val + 1 : ℤ)) ≠ 0), sub_zero] at hcoef
        exact hcoef.symm
    · intro k' _ hk'
      rw [hdiag_quot k' i, if_neg hk', mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  -- Step 2: Evaluate on the unipotent matrix `[[1, 1], [0, 1]] ∈ SL_2(k)`
  have hunip := hΦ k 1 1 0 1 (by norm_num)
  rw [hPhi_zero] at hunip
  have hmap0 : (0 : Matrix (Fin 2) (Fin (p - 1)) k).map (algebraMap k k) = 0 := by
    ext r i; simp
  rw [hmap0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hunip
  have hinv := (sl2_part3b (k := k) hp (1 : k) (-1) 0 1 1 1 0 1 (by norm_num) (by norm_num)).2.2.2.1
  simp only [neg_neg, neg_zero] at hinv
  have hext0 : extBlockMat p (1 : k) 1 0 1 = 0 := by
    have hcoc_eq : sl2Cocycle p (1 : k) 1 0 1 =
        extBlockMat p (1 : k) 1 0 1 * quotSymMat p (1 : k) (-1) 0 1 := by
      unfold sl2Cocycle; simp only [neg_zero]
    rw [hcoc_eq] at hunip
    calc
      extBlockMat p (1 : k) 1 0 1
        = extBlockMat p (1 : k) 1 0 1 * (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) k) :=
          (Matrix.mul_one _).symm
      _ = extBlockMat p (1 : k) 1 0 1 *
            (quotSymMat p (1 : k) (-1) 0 1 * quotSymMat p (1 : k) 1 0 1) := by rw [hinv]
      _ = (extBlockMat p (1 : k) 1 0 1 * quotSymMat p (1 : k) (-1) 0 1) *
            quotSymMat p (1 : k) 1 0 1 := (Matrix.mul_assoc _ _ _).symm
      _ = (0 : Matrix (Fin 2) (Fin (p - 1)) k) * quotSymMat p (1 : k) 1 0 1 := by rw [hunip]
      _ = 0 := Matrix.zero_mul _
  have hent := congr_fun (congr_fun hext0 1) ⟨0, by omega⟩
  simp only [extBlockMat, Fin.val_one, one_ne_zero, ↓reduceIte, one_pow, mul_one,
    Matrix.zero_apply] at hent

end OMA.P_mo_431109

theorem OMA.solution : type_of% @OMA.S_mo_431109.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ m r Δ ε u ρ hcoalg hcomod
    exact ⟨OMA.P_mo_431109.convMul_assoc hcoalg,
      fun φ => ⟨OMA.P_mo_431109.convMul_one_left hcoalg φ,
        OMA.P_mo_431109.convMul_one_right hcoalg φ⟩,
      OMA.P_mo_431109.leftDualAct_mul hcomod,
      OMA.P_mo_431109.leftDualAct_one hcomod,
      OMA.P_mo_431109.cobarDiff_comp_zero hcoalg hcomod,
      OMA.P_mo_431109.cobarDiff_zero_iff Δ u ρ,
      OMA.P_mo_431109.dualEvalMap_inj,
      OMA.P_mo_431109.dualEvalMap_cobarDiff Δ u ρ,
      fun intg hint => OMA.P_mo_431109.cobarDiff_homotopy hint⟩
  · intro k _
    exact ⟨OMA.P_mo_431109.gm_part2a k, fun I wt =>
      ⟨OMA.P_mo_431109.gmCobarDiff_comp_zero wt,
       OMA.P_mo_431109.gmCobarDiff_zero_iff wt,
       OMA.P_mo_431109.gmCobarDiff_homotopy wt⟩⟩
  · intro k _ p _ hp
    exact ⟨fun R _ _ => ⟨OMA.P_mo_431109.symPMat_one p, OMA.P_mo_431109.symPMat_mul p⟩,
      fun R _ _ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h1 h2 =>
        OMA.P_mo_431109.sl2_part3b (k := k) hp a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h1 h2,
      OMA.P_mo_431109.sl2_part3c k p hp⟩
