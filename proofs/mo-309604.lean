import OMAStatements.S_mo_309604

/-!
# Proof of MO 309604: Non-Spin Closed 5-Manifold with Nonzero $\beta_4$ and Orientable $\mathrm{PD}(a)$

Constructive first-principles proof using only `OMAStatements.S_mo_309604` (zero `Classical.choice`).
-/

namespace OMA.P_mo_309604

open OMA.S_mo_309604

/-! ## Section 1: Finite Sums over `Int` and Cochain Algebra -/

private theorem sumFinInt_zero (n : Nat) :
    sumFinInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinInt, ih, Int.add_zero]

private theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  rw [funext h]

private theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, ih]
    omega

private theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, ih]
    omega

private theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction n with
  | zero => simp only [sumFinInt, Int.mul_zero]
  | succ n ih =>
    simp only [sumFinInt, ih, Int.mul_add]

private theorem sumFinInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c := by
  induction n with
  | zero => simp only [sumFinInt, Int.zero_mul]
  | succ n ih =>
    simp only [sumFinInt, ih, Int.add_mul]

private theorem sumFinInt_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    exact (sumFinInt_zero n).symm
  | succ m ih =>
    simp only [sumFinInt, ih, sumFinInt_add]

private theorem cobd_cobd {r : Nat → Nat}
    {bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int}
    (hC : IsChainComplex r bd) (k : Nat) (φ : Fin (r k) → Int) (j : Fin (r (k + 2))) :
    cobd bd (k + 1) (cobd bd k φ) j = 0 := by
  simp only [cobd]
  rw [sumFinInt_congr (fun t => (sumFinInt_mul_left (bd (k + 1) t j) _).symm)]
  rw [sumFinInt_comm]
  refine (sumFinInt_congr fun i => ?_).trans (sumFinInt_zero (r k))
  rw [sumFinInt_congr (fun t => show bd (k + 1) t j * (bd k i t * φ i) =
    (bd k i t * bd (k + 1) t j) * φ i by
    rw [Int.mul_comm (bd (k + 1) t j), Int.mul_assoc, Int.mul_comm (φ i), ← Int.mul_assoc])]
  rw [sumFinInt_mul_right, hC k i j, Int.zero_mul]

private theorem cobd_add {r : Nat → Nat}
    (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ₁ φ₂ : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => φ₁ i + φ₂ i) j = cobd bd k φ₁ j + cobd bd k φ₂ j := by
  simp only [cobd]
  rw [sumFinInt_congr (fun i => Int.mul_add _ _ _), sumFinInt_add]

private theorem cobd_sub {r : Nat → Nat}
    (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ₁ φ₂ : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => φ₁ i - φ₂ i) j = cobd bd k φ₁ j - cobd bd k φ₂ j := by
  simp only [cobd]
  rw [sumFinInt_congr (fun i => Int.mul_sub _ _ _), sumFinInt_sub]

private theorem cobd_mul_left {r : Nat → Nat}
    (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (c : Int) (φ : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => c * φ i) j = c * cobd bd k φ j := by
  simp only [cobd]
  rw [sumFinInt_congr (fun i => show bd k i j * (c * φ i) = c * (bd k i j * φ i) by
    rw [← Int.mul_assoc, Int.mul_comm (bd k i j) c, Int.mul_assoc])]
  exact sumFinInt_mul_left c _

private theorem two_pow_ne_zero (n : Nat) : ((2 ^ n : Nat) : Int) ≠ 0 := by
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide)
  omega

private theorem mul_ediv_of_emod_zero {x m : Int} (h : x % m = 0) :
    m * (x / m) = x :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)

private theorem int_mul_cancel_left {m a : Int} (hm : m ≠ 0) (h : m * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact absurd h1 hm
  · exact h2

/-! ## Section 2: Part 1 — General $2^n$-Bockstein Cohomology Operation -/

private theorem part1 (n : Nat) (r : Nat → Nat)
    (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int) (hC : IsChainComplex r bd) :
    (∀ (k : Nat) (φ : Fin (r k) → Int),
      IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ →
      IsCocycleMod 2 bd (k + 1) (bockstein n bd k φ)) ∧
    (∀ (k : Nat) (φ₁ φ₂ : Fin (r k) → Int),
      IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₁ →
      (∀ i, (φ₂ i - φ₁ i) % ((2 ^ n : Nat) : Int) = 0) →
      CohomEqMod 2 bd k (bockstein n bd k φ₂) (bockstein n bd k φ₁)) ∧
    (∀ (k : Nat) (φ : Fin (r (k + 1)) → Int),
      IsCoboundaryMod ((2 ^ n : Nat) : Int) bd k φ →
      IsCoboundaryMod 2 bd (k + 1) (bockstein n bd (k + 1) φ)) ∧
    (∀ (k : Nat) (φ₁ φ₂ : Fin (r k) → Int),
      IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₁ →
      IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₂ →
      ∀ j, (bockstein n bd k (fun i => φ₁ i + φ₂ i) j -
        (bockstein n bd k φ₁ j + bockstein n bd k φ₂ j)) % 2 = 0) := by
  have hmne : ((2 ^ n : Nat) : Int) ≠ 0 := two_pow_ne_zero n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) β_{2^n} maps mod-2^n cocycles to mod-2 cocycles
    intro k φ hφ j
    let q : Fin (r (k + 1)) → Int := fun t => cobd bd k φ t / ((2 ^ n : Nat) : Int)
    have hmq : ∀ t, ((2 ^ n : Nat) : Int) * q t = cobd bd k φ t :=
      fun t => mul_ediv_of_emod_zero (hφ t)
    have hcobd_q : cobd bd (k + 1) q j = 0 := by
      apply int_mul_cancel_left hmne
      rw [← cobd_mul_left]
      have hfun : (fun t => ((2 ^ n : Nat) : Int) * q t) = cobd bd k φ := funext hmq
      rw [hfun]
      exact cobd_cobd hC k φ j
    let η : Fin (r (k + 1)) → Int := fun t => q t / 2
    have hq_decomp : ∀ t, bockstein n bd k φ t = q t - 2 * η t := by
      intro t
      change q t % 2 = q t - 2 * (q t / 2)
      omega
    have hfun2 : bockstein n bd k φ = fun t => q t - 2 * η t := funext hq_decomp
    rw [hfun2, cobd_sub, hcobd_q, cobd_mul_left]
    omega
  · -- (1b) Independence of integer lift up to mod-2 coboundary
    intro k φ₁ φ₂ hφ₁ hdiff
    let η : Fin (r k) → Int := fun i => (φ₂ i - φ₁ i) / ((2 ^ n : Nat) : Int)
    refine ⟨η, fun j => ?_⟩
    have hφ2_eq : φ₂ = fun i => φ₁ i + ((2 ^ n : Nat) : Int) * η i := by
      funext i
      have h : ((2 ^ n : Nat) : Int) * η i = φ₂ i - φ₁ i := mul_ediv_of_emod_zero (hdiff i)
      omega
    have hq1 : ((2 ^ n : Nat) : Int) * (cobd bd k φ₁ j / ((2 ^ n : Nat) : Int)) = cobd bd k φ₁ j :=
      mul_ediv_of_emod_zero (hφ₁ j)
    have hcobd2 : cobd bd k φ₂ j =
        ((2 ^ n : Nat) : Int) * (cobd bd k φ₁ j / ((2 ^ n : Nat) : Int) + cobd bd k η j) := by
      rw [hφ2_eq, cobd_add, cobd_mul_left, Int.mul_add, hq1]
    have hdiv2 : cobd bd k φ₂ j / ((2 ^ n : Nat) : Int) =
        cobd bd k φ₁ j / ((2 ^ n : Nat) : Int) + cobd bd k η j := by
      rw [hcobd2, Int.mul_ediv_cancel_left _ hmne]
    simp only [bockstein]
    rw [hdiv2]
    omega
  · -- (1c) Coboundary invariance
    intro k φ ⟨ψ, hψ⟩
    let η : Fin (r (k + 1)) → Int := fun i => (φ i - cobd bd k ψ i) / ((2 ^ n : Nat) : Int)
    refine ⟨η, fun j => ?_⟩
    have hφ_eq : φ = fun i => cobd bd k ψ i + ((2 ^ n : Nat) : Int) * η i := by
      funext i
      have h : ((2 ^ n : Nat) : Int) * η i = φ i - cobd bd k ψ i := mul_ediv_of_emod_zero (hψ i)
      omega
    have hcobd : cobd bd (k + 1) φ j = ((2 ^ n : Nat) : Int) * cobd bd (k + 1) η j := by
      rw [hφ_eq, cobd_add, cobd_cobd hC k ψ j, Int.zero_add, cobd_mul_left]
    have hdiv : cobd bd (k + 1) φ j / ((2 ^ n : Nat) : Int) = cobd bd (k + 1) η j := by
      rw [hcobd, Int.mul_ediv_cancel_left _ hmne]
    simp only [bockstein]
    rw [hdiv]
    omega
  · -- (1d) Additivity mod 2
    intro k φ₁ φ₂ hφ₁ hφ₂ j
    have hq1 : ((2 ^ n : Nat) : Int) * (cobd bd k φ₁ j / ((2 ^ n : Nat) : Int)) = cobd bd k φ₁ j :=
      mul_ediv_of_emod_zero (hφ₁ j)
    have hq2 : ((2 ^ n : Nat) : Int) * (cobd bd k φ₂ j / ((2 ^ n : Nat) : Int)) = cobd bd k φ₂ j :=
      mul_ediv_of_emod_zero (hφ₂ j)
    have hsum : cobd bd k (fun i => φ₁ i + φ₂ i) j =
        ((2 ^ n : Nat) : Int) *
          (cobd bd k φ₁ j / ((2 ^ n : Nat) : Int) + cobd bd k φ₂ j / ((2 ^ n : Nat) : Int)) := by
      rw [cobd_add, Int.mul_add, hq1, hq2]
    have hdiv : cobd bd k (fun i => φ₁ i + φ₂ i) j / ((2 ^ n : Nat) : Int) =
        cobd bd k φ₁ j / ((2 ^ n : Nat) : Int) + cobd bd k φ₂ j / ((2 ^ n : Nat) : Int) := by
      rw [hsum, Int.mul_ediv_cancel_left _ hmne]
    simp only [bockstein]
    rw [hdiv]
    omega

/-! ## Section 3: Part 2 — Comparison with $\mathbb{RP}^5$ and $\mathbb{RP}^4$ -/

private theorem part2 :
    IsChainComplex rRP5 bdRP5 ∧
    IsChainComplex rRP4 bdRP4 ∧
    IsCocycleMod 4 bdRP5 1 cocycleRP5 ∧
    ¬ IsCoboundaryMod 2 bdRP5 1 (bockstein 2 bdRP5 1 cocycleRP5) ∧
    (∀ a : Fin (rRP5 1) → Int, a 0 % 2 ≠ 0 →
      ¬ IsCoboundaryMod 2 bdRP5 1 (bockstein 1 bdRP5 1 a)) ∧
    (∀ c : Fin (rRP4 4) → Int, bdApply bdRP4 3 c = (fun _ => 0) → c 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i j
    match k with
    | 0 | 1 | 2 | 3 => simp [bdRP5, sumFinInt]
    | k + 4 => exact Fin.elim0 j
  · intro k i j
    match k with
    | 0 | 1 | 2 => simp [bdRP4, sumFinInt]
    | k + 3 => exact Fin.elim0 j
  · unfold IsCocycleMod; decide
  · rintro ⟨ψ, hψ⟩
    have h := hψ 0
    simp [bockstein, cobd, bdRP5, cocycleRP5, sumFinInt] at h
  · intro a ha ⟨ψ, hψ⟩
    have h := hψ 0
    simp [bockstein, cobd, bdRP5, sumFinInt] at h
    omega
  · intro c hc
    have h := congrFun hc 0
    simp [bdApply, bdRP4, sumFinInt] at h
    omega

/-! ## Section 4: Part 3 — $M = (S^1 \times \mathbb{CP}^2) \# (L(4,1) \times S^2)$ is Orientable Non-Spin -/

private theorem part3 :
    IsChainComplex rM bdM ∧
    (∀ c : Fin (rM 5) → Int, bdApply bdM 4 c = (fun _ => 0)) ∧
    (∀ k : Nat, k ≤ 5 → ∀ a : Fin (rM k) → Bool,
      (∃ i, a i = true) → ∃ b : Fin (rM (5 - k)) → Bool, pdPairM k a b = true) ∧
    (∀ φ : Fin (rM 4) → Int, IsCocycleMod 2 bdM 4 φ →
      ∀ j : Fin (rM 5), bockstein 1 bdM 4 φ j = 0) ∧
    (∃ v2 : Fin (rM 2) → Bool,
      (∃ i, v2 i = true) ∧
      (∀ x : Fin (rM 3) → Bool, pdPairM 2 v2 x = sq2Deg3M x) ∧
      (∀ v2' : Fin (rM 2) → Bool,
        (∀ x : Fin (rM 3) → Bool, pdPairM 2 v2' x = sq2Deg3M x) → v2' = v2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k i j
    match k with
    | 0 | 1 | 2 | 3 => simp [bdM, sumFinInt]
    | k + 4 => exact Fin.elim0 j
  · intro c
    funext i
    simp [bdApply, bdM, sumFinInt]
  · intro k hk a ⟨i, hi⟩
    match k with
    | 0 =>
      refine ⟨fun _ => true, ?_⟩
      match i with
      | ⟨0, _⟩ => simp [pdPairM]; exact hi
    | 1 =>
      match i with
      | ⟨0, _⟩ => refine ⟨fun j => j.val == 0, ?_⟩; simp [pdPairM]; exact hi
      | ⟨1, _⟩ => refine ⟨fun j => j.val == 1, ?_⟩; simp [pdPairM]; exact hi
    | 2 =>
      match i with
      | ⟨0, _⟩ => refine ⟨fun j => j.val == 0, ?_⟩; simp [pdPairM]; exact hi
      | ⟨1, _⟩ => refine ⟨fun j => j.val == 2, ?_⟩; simp [pdPairM]; exact hi
      | ⟨2, _⟩ => refine ⟨fun j => j.val == 1, ?_⟩; simp [pdPairM]; exact hi
    | 3 =>
      match i with
      | ⟨0, _⟩ => refine ⟨fun j => j.val == 0, ?_⟩; simp [pdPairM]; exact hi
      | ⟨1, _⟩ => refine ⟨fun j => j.val == 2, ?_⟩; simp [pdPairM]; exact hi
      | ⟨2, _⟩ => refine ⟨fun j => j.val == 1, ?_⟩; simp [pdPairM]; exact hi
    | 4 =>
      match i with
      | ⟨0, _⟩ => refine ⟨fun j => j.val == 0, ?_⟩; simp [pdPairM]; exact hi
      | ⟨1, _⟩ => refine ⟨fun j => j.val == 1, ?_⟩; simp [pdPairM]; exact hi
    | 5 =>
      refine ⟨fun _ => true, ?_⟩
      match i with
      | ⟨0, _⟩ => simp [pdPairM]; exact hi
    | k + 6 => omega
  · intro φ _ j
    simp [bockstein, cobd, bdM, sumFinInt]
  · refine ⟨fun i => i.val == 0, ⟨0, rfl⟩, ?_, ?_⟩
    · intro x
      simp [pdPairM, sq2Deg3M]
    · intro v2' hv2'
      have h0 := hv2' (fun j => j.val == 0)
      have h1 := hv2' (fun j => j.val == 2)
      have h2 := hv2' (fun j => j.val == 1)
      simp [pdPairM, sq2Deg3M] at h0 h1 h2
      funext i
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2

/-! ## Section 5: Part 4 — Nonzero $2^2$-Bockstein $\beta_4$ on $M$ -/

private theorem part4 :
    IsCocycleMod 4 bdM 1 cocycleU ∧
    ¬ IsCoboundaryMod 2 bdM 1 (bockstein 2 bdM 1 cocycleU) := by
  refine ⟨?_, ?_⟩
  · unfold IsCocycleMod; decide
  · rintro ⟨ψ, hψ⟩
    have h := hψ 1
    simp [bockstein, cobd, bdM, cocycleU, sumFinInt] at h
    omega

/-! ## Section 6: Part 5 — Nonzero $a \in H^1(M; \mathbb{Z}/2)$ with Orientable $\mathrm{PD}(a) = \mathbb{CP}^2$ -/

private theorem part5 :
    IsChainComplex rCP2 bdCP2 ∧
    IsChainMap rCP2 bdCP2 rM bdM inclCP2 ∧
    IsCocycleInt bdM 1 cocycleA ∧
    IsCocycleMod 2 bdM 1 cocycleA ∧
    ¬ IsCoboundaryMod 2 bdM 0 cocycleA ∧
    (∀ j, bockstein 1 bdM 1 cocycleA j = 0) ∧
    (∀ j, cupSq1M (fun i => cocycleA i % 2 != 0) j = false) ∧
    bdApply bdCP2 3 fundCP2 = (fun _ => 0) ∧
    (∀ i : Fin (rM 4), pushforwardChain inclCP2 4 fundCP2 i = if i.val = 0 then 1 else 0) ∧
    (pdPairM 1 (fun i => cocycleA i % 2 != 0)
      (fun i => pushforwardChain inclCP2 4 fundCP2 i % 2 != 0) = true) ∧
    (∀ j : Fin (rCP2 1), pullbackCochain inclCP2 1 cocycleA j = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i j
    simp only [bdCP2, Int.zero_mul]
    exact sumFinInt_zero _
  · intro k i j
    match k with
    | 0 | 2 => exact Fin.elim0 j
    | 1 | 3 => simp [bdCP2, bdM, inclCP2, sumFinInt]
    | k + 4 => exact Fin.elim0 j
  · unfold IsCocycleInt; decide
  · unfold IsCocycleMod; decide
  · rintro ⟨ψ, hψ⟩
    have h := hψ 0
    simp [cobd, bdM, cocycleA, sumFinInt] at h
  · decide
  · intro j; rfl
  · funext i
    exact Fin.elim0 i
  · decide
  · decide
  · intro j
    exact Fin.elim0 j

end OMA.P_mo_309604

theorem OMA.solution : type_of% @OMA.S_mo_309604.main :=
  ⟨OMA.P_mo_309604.part1, OMA.P_mo_309604.part2, OMA.P_mo_309604.part3,
   OMA.P_mo_309604.part4, OMA.P_mo_309604.part5⟩
