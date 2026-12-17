import OMAStatements.S_mse_359158

namespace OMA.S_mse_359158.Proof

open OMA.S_mse_359158

/-!
## Section 1: Additive Group Sum and Cellular Coboundary Lemmas
-/

private lemma addSum_zero {A : Type} [AddCommGroup A] :
    ∀ n : Nat, addSum (fun _ => (0 : A)) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [addSum, addSum_zero n, add_zero]

private lemma addSum_congr {A : Type} [AddCommGroup A] {f g : Nat → A} :
    ∀ n : Nat, (∀ i : Nat, i < n → f i = g i) → addSum f n = addSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [addSum, addSum_congr n (fun i hi => h i (by omega)), h n (by omega)]

private lemma addSum_single_zero {A : Type} [AddCommGroup A] (x : A) :
    ∀ k : Nat, addSum (fun i => if i = 0 then x else 0) (k + 1) = x
  | 0 => by simp [addSum]
  | k + 1 => by
    change addSum (fun i => if i = 0 then x else 0) (k + 1) +
      (if k + 1 = 0 then x else 0) = x
    rw [addSum_single_zero x k]
    simp

private lemma add_four_swap {A : Type} [AddCommGroup A] (a b c d : A) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b (c + d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c (b + d)]

private lemma addSum_double {A : Type} [AddCommGroup A] (α : Nat → A) :
    ∀ n : Nat, addSum (fun i => α i + α i) n = addSum α n + addSum α n
  | 0 => by simp [addSum]
  | n + 1 => by
    simp only [addSum, addSum_double α n]
    exact add_four_swap (addSum α n) (addSum α n) (α n) (α n)

private lemma orientCoboundary_eq_zero {A : Type} [AddCommGroup A] (g : Nat) (α : Nat → A) :
    orientCoboundary g α = 0 := by
  unfold orientCoboundary
  have h0 : addSum (fun i => (α (2 * i) + α (2 * i + 1)) - α (2 * i) - α (2 * i + 1)) g =
      addSum (fun _ => (0 : A)) g := by
    refine addSum_congr g fun i _ => ?_
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (α (2 * i)) (α (2 * i + 1)),
        add_assoc (α (2 * i + 1)) (α (2 * i)) (-α (2 * i)), add_neg_cancel, add_zero,
        add_neg_cancel]
  rw [h0]
  exact addSum_zero g

/-!
## Section 2: Principal `G`-Bundles for Connected `G` over `Σ_g`, `N_c`, and `Σ_{g, k}`
-/

private lemma part1_orientable (A : Type) [AddCommGroup A] (g : Nat) :
    (∀ c1 c2 : A, OrientBundleEq A g c1 c2 ↔ c1 = c2) ∧
    ((∀ x : A, x = 0) → ∀ c : A, OrientBundleEq A g c 0) := by
  have hiff : ∀ c1 c2 : A, OrientBundleEq A g c1 c2 ↔ c1 = c2 := by
    intro c1 c2
    constructor
    · rintro ⟨α, hα⟩
      rw [orientCoboundary_eq_zero] at hα
      have h1 : c1 - c2 + c2 = 0 + c2 := congrArg (fun z => z + c2) hα
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
      exact h1
    · intro heq
      subst heq
      refine ⟨fun _ => 0, ?_⟩
      rw [orientCoboundary_eq_zero, sub_eq_add_neg, add_neg_cancel]
  refine ⟨hiff, fun hsc c => (hiff c 0).mpr (hsc c)⟩

private lemma part2_nonorientable (A : Type) [AddCommGroup A] (c : Nat) (hc : 1 ≤ c) :
    (∀ c1 c2 : A, NonOrientBundleEq A c c1 c2 ↔ ∃ x : A, c1 - c2 = x + x) ∧
    (∀ x : A, NonOrientBundleEq A c x x) ∧
    (∀ x y : A, NonOrientBundleEq A c x y → NonOrientBundleEq A c y x) ∧
    (∀ x y z : A, NonOrientBundleEq A c x y → NonOrientBundleEq A c y z →
      NonOrientBundleEq A c x z) ∧
    ((∀ y : A, ∃ x : A, y = x + x) → ∀ c0 : A, NonOrientBundleEq A c c0 0) := by
  have hiff : ∀ c1 c2 : A, NonOrientBundleEq A c c1 c2 ↔ ∃ x : A, c1 - c2 = x + x := by
    intro c1 c2
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨addSum α c, ?_⟩
      rw [hα]
      exact addSum_double α c
    · rintro ⟨x, hx⟩
      cases c with
      | zero => omega
      | succ c' =>
        refine ⟨fun i => if i = 0 then x else 0, ?_⟩
        rw [hx]
        unfold nonOrientCoboundary
        have hcongr :
            addSum (fun i => (if i = 0 then x else 0) + (if i = 0 then x else 0)) (c' + 1) =
            addSum (fun i => if i = 0 then x + x else 0) (c' + 1) := by
          refine addSum_congr (c' + 1) fun i _ => ?_
          by_cases hi : i = 0
          · simp [hi]
          · simp [hi]
        rw [hcongr, addSum_single_zero (x + x) c']
  refine ⟨hiff, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hiff x x).mpr ⟨0, by rw [sub_eq_add_neg, add_neg_cancel, add_zero]⟩
  · intro x y hxy
    obtain ⟨w, hw⟩ := (hiff x y).mp hxy
    refine (hiff y x).mpr ⟨-w, ?_⟩
    have hneg : -(x - y) = -(w + w) := congrArg Neg.neg hw
    have hlhs : -(x - y) = y - x := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
    have hrhs : -(w + w) = -w + -w := neg_add_rev w w
    rw [← hlhs, hneg, hrhs]
  · intro x y z hxy hyz
    obtain ⟨w1, hw1⟩ := (hiff x y).mp hxy
    obtain ⟨w2, hw2⟩ := (hiff y z).mp hyz
    refine (hiff x z).mpr ⟨w1 + w2, ?_⟩
    have hsum : (x - y) + (y - z) = (w1 + w1) + (w2 + w2) := by rw [hw1, hw2]
    have hlhs : (x - y) + (y - z) = x - z := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc x (-y) (y + -z),
          ← add_assoc (-y) y (-z), neg_add_cancel, zero_add]
    have hrhs : (w1 + w1) + (w2 + w2) = (w1 + w2) + (w1 + w2) :=
      add_four_swap w1 w1 w2 w2
    rw [← hlhs, hsum, hrhs]
  · intro hdiv c0
    obtain ⟨x, hx⟩ := hdiv c0
    refine (hiff c0 0).mpr ⟨x, ?_⟩
    have hneg0 : -(0 : A) = 0 := by
      have h := add_neg_cancel (0 : A)
      rwa [zero_add] at h
    rw [sub_eq_add_neg, hneg0, add_zero]
    exact hx

private lemma part3_unitary_nonorientable (c : Nat) (hc : 1 ≤ c) :
    (∀ z : Int, NonOrientBundleEq Int c z 0 ∨ NonOrientBundleEq Int c z 1) ∧
    ¬ NonOrientBundleEq Int c 0 1 := by
  have hiff := (part2_nonorientable Int c hc).1
  constructor
  · intro z
    have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · left
      exact (hiff z 0).mpr ⟨z / 2, by omega⟩
    · right
      exact (hiff z 1).mpr ⟨z / 2, by omega⟩
  · intro h01
    obtain ⟨x, hx⟩ := (hiff 0 1).mp h01
    omega

private lemma part4_punctured (A : Type) [AddCommGroup A] (g k : Nat) (hk : 1 ≤ k)
    (c1 c2 : A) : PuncBundleEq A g k c1 c2 := by
  cases k with
  | zero => omega
  | succ k' =>
    refine ⟨fun i => if i = 2 * g then c1 - c2 else 0, ?_⟩
    unfold puncCoboundary
    rw [orientCoboundary_eq_zero, zero_add]
    have hcongr :
        addSum (fun j => if 2 * g + j = 2 * g then c1 - c2 else 0) (k' + 1) =
        addSum (fun j => if j = 0 then c1 - c2 else 0) (k' + 1) := by
      refine addSum_congr (k' + 1) fun j _ => ?_
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj]
    rw [hcongr, addSum_single_zero (c1 - c2) k']

/-!
## Section 3: General (Possibly Disconnected) `G` via `π₀(G)` Surface Representations
-/

private lemma conj_inv {Q : Type} [Group Q] (q x : Q) :
    (q * x * q⁻¹)⁻¹ = q * x⁻¹ * q⁻¹ := by
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

private lemma conj_mul {Q : Type} [Group Q] (q x y : Q) :
    (q * x * q⁻¹) * (q * y * q⁻¹) = q * (x * y) * q⁻¹ := by
  rw [mul_assoc (q * x) q⁻¹ (q * y * q⁻¹), ← mul_assoc q⁻¹ (q * y) q⁻¹,
      ← mul_assoc q⁻¹ q y, inv_mul_cancel, one_mul, ← mul_assoc, ← mul_assoc]

private lemma surfaceCommProd_conj {Q : Type} [Group Q] {a b a' b' : Nat → Q} {q : Q} :
    ∀ g : Nat, (∀ i : Nat, i < g → a' i = q * a i * q⁻¹ ∧ b' i = q * b i * q⁻¹) →
      surfaceCommProd a' b' g = q * surfaceCommProd a b g * q⁻¹
  | 0, _ => by
    simp only [surfaceCommProd, mul_one, mul_inv_cancel]
  | g + 1, h => by
    simp only [surfaceCommProd]
    have ih := surfaceCommProd_conj g (fun i hi => h i (by omega))
    obtain ⟨ha, hb⟩ := h g (by omega)
    rw [ih, ha, hb, conj_inv, conj_inv, conj_mul, conj_mul, conj_mul, conj_mul]

private lemma surfaceCommProd_abelian {Q : Type} [Group Q]
    (hcomm : ∀ x y : Q, x * y = y * x) (a b : Nat → Q) :
    ∀ g : Nat, surfaceCommProd a b g = 1
  | 0 => rfl
  | g + 1 => by
    simp only [surfaceCommProd, surfaceCommProd_abelian hcomm a b g, one_mul]
    rw [mul_assoc (a g) (b g) (a g)⁻¹, hcomm (b g) (a g)⁻¹, ← mul_assoc (a g) (a g)⁻¹ (b g),
        mul_inv_cancel, one_mul, mul_inv_cancel]

private lemma part5_disconnected (Q : Type) [Group Q] (g : Nat) :
    (∀ a b : Nat → Q, SurfaceRepConj Q g a b a b) ∧
    (∀ a b a' b' : Nat → Q, SurfaceRepConj Q g a b a' b' → SurfaceRepConj Q g a' b' a b) ∧
    (∀ a b a' b' a'' b'' : Nat → Q,
      SurfaceRepConj Q g a b a' b' → SurfaceRepConj Q g a' b' a'' b'' →
      SurfaceRepConj Q g a b a'' b'') ∧
    (∀ a b a' b' : Nat → Q,
      IsSurfaceRep Q g a b → SurfaceRepConj Q g a b a' b' → IsSurfaceRep Q g a' b') ∧
    (g = 0 → ∀ a b a' b' : Nat → Q, IsSurfaceRep Q g a b ∧ SurfaceRepConj Q g a b a' b') ∧
    ((∀ x y : Q, x * y = y * x) →
      (∀ a b : Nat → Q, IsSurfaceRep Q g a b) ∧
      (∀ a b a' b' : Nat → Q,
        SurfaceRepConj Q g a b a' b' ↔ ∀ i : Nat, i < g → a' i = a i ∧ b' i = b i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have h1inv : (1 : Q)⁻¹ = 1 := by
      have h := mul_inv_cancel (1 : Q)
      rwa [one_mul] at h
    refine ⟨1, fun i _ => ?_⟩
    simp [h1inv]
  · intro a b a' b' ⟨q, hq⟩
    refine ⟨q⁻¹, fun i hi => ?_⟩
    obtain ⟨ha, hb⟩ := hq i hi
    constructor
    · rw [ha, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
    · rw [hb, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
  · intro a b a' b' a'' b'' ⟨q1, hq1⟩ ⟨q2, hq2⟩
    refine ⟨q2 * q1, fun i hi => ?_⟩
    obtain ⟨ha1, hb1⟩ := hq1 i hi
    obtain ⟨ha2, hb2⟩ := hq2 i hi
    constructor
    · rw [ha2, ha1, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc q2 q1]
    · rw [hb2, hb1, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc q2 q1]
  · intro a b a' b' hrep ⟨q, hq⟩
    unfold IsSurfaceRep at hrep ⊢
    rw [surfaceCommProd_conj g hq, hrep, mul_one, mul_inv_cancel]
  · intro hg a b a' b'
    subst hg
    exact ⟨rfl, ⟨1, fun _ hi => by omega⟩⟩
  · intro hcomm
    refine ⟨fun a b => surfaceCommProd_abelian hcomm a b g, fun a b a' b' => ?_⟩
    constructor
    · rintro ⟨q, hq⟩ i hi
      obtain ⟨ha, hb⟩ := hq i hi
      rw [hcomm q (a i), mul_assoc, mul_inv_cancel, mul_one] at ha
      rw [hcomm q (b i), mul_assoc, mul_inv_cancel, mul_one] at hb
      exact ⟨ha, hb⟩
    · intro h
      have h1inv : (1 : Q)⁻¹ = 1 := by
        have h1 := mul_inv_cancel (1 : Q)
        rwa [one_mul] at h1
      refine ⟨1, fun i hi => ?_⟩
      obtain ⟨ha, hb⟩ := h i hi
      simp [ha, hb, h1inv]

/-!
## Section 4: Final Assembly
-/

private theorem main_proved : type_of% @OMA.S_mse_359158.main :=
  ⟨fun A _ g => part1_orientable A g,
   fun A _ c hc => part2_nonorientable A c hc,
   fun c hc => part3_unitary_nonorientable c hc,
   fun A _ g k hk c1 c2 => part4_punctured A g k hk c1 c2,
   fun Q _ g => part5_disconnected Q g⟩

end OMA.S_mse_359158.Proof

theorem OMA.solution : type_of% @OMA.S_mse_359158.main :=
  OMA.S_mse_359158.Proof.main_proved
