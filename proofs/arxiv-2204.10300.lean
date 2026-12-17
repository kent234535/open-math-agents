import OMAStatements.S_arxiv_2204_10300
import Mathlib.Analysis.Real.Sqrt

-- ===== Part 1 =====
namespace OMA.S_arxiv_2204_10300.Part1

private lemma smul_eq_of_right_inv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M N : Matrix ι ι ℂ} {c d : ℂ} (hMN : M * N = 1) (h : c • M = d • M) : c = d := by
  have h1 : c • (1 : Matrix ι ι ℂ) = d • (1 : Matrix ι ι ℂ) := by
    calc
      c • (1 : Matrix ι ι ℂ) = c • (M * N) := by rw [hMN]
      _ = (c • M) * N := (Matrix.smul_mul c M N).symm
      _ = (d • M) * N := by rw [h]
      _ = d • (M * N) := Matrix.smul_mul d M N
      _ = d • (1 : Matrix ι ι ℂ) := by rw [hMN]
  let i₀ : ι := Classical.arbitrary ι
  have h2 := congrFun (congrFun h1 i₀) i₀
  simpa using h2

private lemma kronMat_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    kronMat (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : i₁ = j₁
  · by_cases h2 : i₂ = j₂
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

private lemma kronMat_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A₁ A₂ : Matrix ι₁ ι₁ ℂ) (B₁ B₂ : Matrix ι₂ ι₂ ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  exact mul_mul_mul_comm (A₁ i₁ k₁) (B₁ i₂ k₂) (A₂ k₁ j₁) (B₂ k₂ j₂)

private lemma kronMat_smul {ι₁ ι₂ : Type*} (a b : ℂ)
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kronMat (a • A) (b • B) = (a * b) • kronMat A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_mul_mul_comm a (A i₁ j₁) b (B i₂ j₂)

private lemma matTrace_kronMat {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    matTrace (kronMat A B) = matTrace A * matTrace B := by
  simp only [matTrace, kronMat, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]

private lemma kronRep_isProjRep {G ι₁ ι₂ : Type*} [Group G]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {P : G → Matrix ι₁ ι₁ ℂ} {α : G → G → ℂ}
    {Q : G → Matrix ι₂ ι₂ ℂ} {β : G → G → ℂ}
    (hP : IsProjRep P α) (hQ : IsProjRep Q β) :
    IsProjRep (kronRep P Q) (fun x y => α x y * β x y) := by
  rcases hP with ⟨hα0, hPinv, hP1, hPmul⟩
  rcases hQ with ⟨hβ0, hQinv, hQ1, hQmul⟩
  refine ⟨fun x y => mul_ne_zero (hα0 x y) (hβ0 x y), ?_, ?_, ?_⟩
  · intro x
    rcases hPinv x with ⟨PxInv, hPxR, hPxL⟩
    rcases hQinv x with ⟨QxInv, hQxR, hQxL⟩
    refine ⟨kronMat PxInv QxInv, ?_, ?_⟩
    · simp only [kronRep, kronMat_mul, hPxR, hQxR, kronMat_one]
    · simp only [kronRep, kronMat_mul, hPxL, hQxL, kronMat_one]
  · simp only [kronRep, hP1, hQ1, kronMat_one]
  · intro x y
    simp only [kronRep, hPmul x y, hQmul x y, kronMat_smul, kronMat_mul]

theorem part1_proj_rep_cocycle_and_tensor_calculus :
    ∀ {G ι₁ ι₂ : Type*} [Group G]
        [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
        [Fintype ι₂] [DecidableEq ι₂]
        (P : G → Matrix ι₁ ι₁ ℂ) (α : G → G → ℂ)
        (Q : G → Matrix ι₂ ι₂ ℂ) (β : G → G → ℂ),
      IsProjRep P α →
      (∀ x : G, α 1 x = 1 ∧ α x 1 = 1) ∧
      (∀ x y z : G, α x y * α (x * y) z = α x (y * z) * α y z) ∧
      (IsProjRep Q β →
        IsProjRep (kronRep P Q) (fun x y => α x y * β x y) ∧
        ∀ g : G, charOfRep (kronRep P Q) g = charOfRep P g * charOfRep Q g) ∧
      (IsProjRep Q (fun x y => (α x y)⁻¹) →
        IsOrdinaryRep (kronRep P Q)) ∧
      (∀ μ : G → ℂ, μ 1 = 1 → (∀ x, μ x ≠ 0) →
        IsProjRep (fun x => μ x • P x)
          (fun x y => μ (x * y) * (μ x * μ y)⁻¹ * α x y)) := by
  intro G ι₁ ι₂ _ _ _ _ _ _ P α Q β hP
  rcases hP with ⟨hα0, hPinv, hP1, hPmul⟩
  have hP' : IsProjRep P α := ⟨hα0, hPinv, hP1, hPmul⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases hPinv x with ⟨PxInv, hPxR, _⟩
    constructor
    · have hL : α 1 x • P x = (1 : ℂ) • P x := by
        calc
          α 1 x • P x = α 1 x • (1 * P x) := by rw [Matrix.one_mul]
          _ = α 1 x • (P 1 * P x) := by rw [hP1]
          _ = P (1 * x) := (hPmul 1 x).symm
          _ = P x := by rw [one_mul]
          _ = (1 : ℂ) • P x := (one_smul ℂ (P x)).symm
      exact smul_eq_of_right_inv hPxR hL
    · have hR : α x 1 • P x = (1 : ℂ) • P x := by
        calc
          α x 1 • P x = α x 1 • (P x * 1) := by rw [Matrix.mul_one]
          _ = α x 1 • (P x * P 1) := by rw [hP1]
          _ = P (x * 1) := (hPmul x 1).symm
          _ = P x := by rw [mul_one]
          _ = (1 : ℂ) • P x := (one_smul ℂ (P x)).symm
      exact smul_eq_of_right_inv hPxR hR
  · intro x y z
    rcases hPinv x with ⟨PxInv, hPxR, _⟩
    rcases hPinv y with ⟨PyInv, hPyR, _⟩
    rcases hPinv z with ⟨PzInv, hPzR, _⟩
    have hxyzInv : (P x * P y * P z) * (PzInv * PyInv * PxInv) = 1 := by
      calc
        (P x * P y * P z) * (PzInv * PyInv * PxInv)
          = P x * P y * (P z * PzInv) * PyInv * PxInv := by simp only [Matrix.mul_assoc]
        _ = P x * (P y * PyInv) * PxInv := by
              rw [hPzR, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = P x * PxInv := by rw [hPyR, Matrix.mul_one]
        _ = 1 := hPxR
    have hL : P ((x * y) * z) = (α x y * α (x * y) z) • (P x * P y * P z) := by
      rw [hPmul (x * y) z, hPmul x y, Matrix.smul_mul, smul_smul, mul_comm (α (x * y) z)]
    have hR : P (x * (y * z)) = (α x (y * z) * α y z) • (P x * P y * P z) := by
      rw [hPmul x (y * z), hPmul y z, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
    have hEq : (α x y * α (x * y) z) • (P x * P y * P z) =
        (α x (y * z) * α y z) • (P x * P y * P z) := by
      rw [← hL, ← hR, mul_assoc]
    exact smul_eq_of_right_inv hxyzInv hEq
  · intro hQ
    refine ⟨kronRep_isProjRep hP' hQ, fun g => matTrace_kronMat (P g) (Q g)⟩
  · intro hQinv
    have hK := kronRep_isProjRep hP' hQinv
    have hOne : (fun x y : G => α x y * (α x y)⁻¹) = (fun _ _ => (1 : ℂ)) := by
      funext x y
      exact mul_inv_cancel₀ (hα0 x y)
    simpa only [IsOrdinaryRep, hOne] using hK
  · intro μ hμ1 hμ0
    refine ⟨fun x y => mul_ne_zero (mul_ne_zero (hμ0 (x * y))
      (inv_ne_zero (mul_ne_zero (hμ0 x) (hμ0 y)))) (hα0 x y), ?_, ?_, ?_⟩
    · intro x
      rcases hPinv x with ⟨PxInv, hPxR, hPxL⟩
      refine ⟨(μ x)⁻¹ • PxInv, ?_, ?_⟩
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hμ0 x), hPxR, one_smul]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hμ0 x), hPxL, one_smul]
    · simp only [hμ1, hP1, one_smul]
    · intro x y
      calc
        μ (x * y) • P (x * y)
          = μ (x * y) • (α x y • (P x * P y)) := by rw [hPmul x y]
        _ = (μ (x * y) * α x y) • (P x * P y) := by rw [smul_smul]
        _ = (μ (x * y) * (μ x * μ y)⁻¹ * α x y * (μ x * μ y)) • (P x * P y) := by
              congr 1
              rw [mul_assoc (μ (x * y) * (μ x * μ y)⁻¹), mul_comm (α x y), ← mul_assoc,
                mul_assoc (μ (x * y)), inv_mul_cancel₀ (mul_ne_zero (hμ0 x) (hμ0 y)), mul_one]
        _ = (μ (x * y) * (μ x * μ y)⁻¹ * α x y) • ((μ x • P x) * (μ y • P y)) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc, mul_comm (μ y) (μ x)]

end OMA.S_arxiv_2204_10300.Part1

-- ===== Part 2 =====
namespace OMA.S_arxiv_2204_10300.Part2

private lemma scalar_eq_of_smul_one_eq {ι : Type*} [DecidableEq ι] [Nonempty ι]
    {s₁ s₂ : ℂ} (h : s₁ • (1 : Matrix ι ι ℂ) = s₂ • (1 : Matrix ι ι ℂ)) :
    s₁ = s₂ := by
  let i₀ : ι := Classical.arbitrary ι
  have hi := congrArg (fun M : Matrix ι ι ℂ => M i₀ i₀) h
  simpa using hi

private lemma exists_mul_of_mem_sup_normal {G : Type*} [Group G]
    (N H : Subgroup G) [hN : N.Normal] {x : G} (hx : x ∈ N ⊔ H) :
    ∃ n ∈ N, ∃ h ∈ H, x = n * h := by
  have hx' : x ∈ Subgroup.closure ((N : Set G) ∪ (H : Set G)) := by
    rwa [← Subgroup.sup_eq_closure]
  refine Subgroup.closure_induction
    (p := fun y _ => ∃ n ∈ N, ∃ h ∈ H, y = n * h)
    (fun y hy => ?_) ?_ ?_ ?_ hx'
  · rcases hy with hyN | hyH
    · exact ⟨y, hyN, 1, H.one_mem, (mul_one y).symm⟩
    · exact ⟨1, N.one_mem, y, hyH, (one_mul y).symm⟩
  · exact ⟨1, N.one_mem, 1, H.one_mem, (mul_one 1).symm⟩
  · rintro _ _ _ _ ⟨n₁, hn₁, h₁, hh₁, rfl⟩ ⟨n₂, hn₂, h₂, hh₂, rfl⟩
    refine ⟨n₁ * (h₁ * n₂ * h₁⁻¹), N.mul_mem hn₁ (hN.conj_mem n₂ hn₂ h₁),
      h₁ * h₂, H.mul_mem hh₁ hh₂, ?_⟩
    group
  · rintro _ _ ⟨n, hn, h, hh, rfl⟩
    refine ⟨h⁻¹ * n⁻¹ * h, ?_, h⁻¹, H.inv_mem hh, ?_⟩
    · have hc := hN.conj_mem n⁻¹ (N.inv_mem hn) h⁻¹
      simpa [inv_inv] using hc
    · group

private lemma part2_refl {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (N : Subgroup G) (θ : N → ℂ) (P : G → Matrix ι ι ℂ) (α : G → G → ℂ)
    (hN : N.Normal) (hP : IsAssociatedProjRep N θ P α) :
    CentralTripleGe N (⊤ : Subgroup G) θ (fun m => θ ⟨(m : G), m.2⟩)
      P α (fun h => P h.1) (fun h₁ h₂ => α h₁.1 h₂.1) := by
  rcases hP with ⟨⟨hα_ne, hP_inv, hP_one, hP_mul⟩, htr, hmulN, hαN, hcent⟩
  refine ⟨hN, sup_top_eq N, le_top,
    ⟨⟨hα_ne, hP_inv, hP_one, hP_mul⟩, htr, hmulN, hαN, hcent⟩,
    ?_, fun _ _ => rfl, ?_⟩
  · refine ⟨⟨fun h₁ h₂ => hα_ne h₁.1 h₂.1, fun h => hP_inv h.1, hP_one,
        fun h₁ h₂ => hP_mul h₁.1 h₂.1⟩,
      fun m => htr ⟨m.1.1, m.2⟩,
      fun g m => hmulN g.1 ⟨m.1.1, m.2⟩,
      fun g₁ g₂ n₁ n₂ => hαN g₁.1 g₂.1 ⟨n₁.1.1, n₁.2⟩ ⟨n₂.1.1, n₂.2⟩,
      ?_⟩
    intro c hc
    have hcG : c.1 ∈ Subgroup.centralizer (N : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro n hn
      have hn' : (⟨n, trivial⟩ : (⊤ : Subgroup G)) ∈ N.subgroupOf (⊤ : Subgroup G) := hn
      have hcomm := Subgroup.mem_centralizer_iff.1 hc ⟨n, trivial⟩ hn'
      exact congrArg Subtype.val hcomm
    exact hcent c.1 hcG
  · intro c hc _
    rcases hcent c hc with ⟨s, hs⟩
    exact ⟨s, hs, hs⟩

private lemma part2_trans {G ι₁ ι₂ ι₃ : Type*} [Group G]
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
    (N H K : Subgroup G)
    (θ : N → ℂ) (φ : N.subgroupOf H → ℂ) (ψ : N.subgroupOf K → ℂ)
    (P : G → Matrix ι₁ ι₁ ℂ) (α : G → G → ℂ)
    (P' : H → Matrix ι₂ ι₂ ℂ) (α' : H → H → ℂ)
    (P'' : K → Matrix ι₃ ι₃ ℂ) (α'' : K → K → ℂ)
    (hKH : K ≤ H)
    (h1 : CentralTripleGe N H θ φ P α P' α')
    (h2 : CentralTripleGe (N.subgroupOf H) (K.subgroupOf H) φ
      (fun m => ψ ⟨⟨m.1.1.1, m.1.2⟩, m.2⟩) P' α'
      (fun k => P'' ⟨k.1.1, k.2⟩) (fun k₁ k₂ => α'' ⟨k₁.1.1, k₁.2⟩ ⟨k₂.1.1, k₂.2⟩)) :
    CentralTripleGe N K θ ψ P α P'' α'' := by
  rcases h1 with ⟨hN, hNH, hCG, hP, _, hα1, hC1⟩
  rcases h2 with ⟨hNH_norm, hNK_H, hCH, _, hP''_2, hα2, hC2⟩
  have hNK : N ⊔ K = ⊤ := by
    have hH_le : H ≤ N ⊔ K := by
      have : (N.subgroupOf H).Normal := hNH_norm
      intro x hx
      have hx' : (⟨x, hx⟩ : H) ∈ (N.subgroupOf H) ⊔ (K.subgroupOf H) := by
        rw [hNK_H]
        trivial
      rcases exists_mul_of_mem_sup_normal (N.subgroupOf H) (K.subgroupOf H) hx' with
        ⟨n, hn, k, hk, hnk⟩
      have hmul : x = n.1 * k.1 := congrArg Subtype.val hnk
      rw [hmul]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hk)
    exact top_le_iff.1 (by
      calc
        (⊤ : Subgroup G) = N ⊔ H := hNH.symm
        _ ≤ N ⊔ (N ⊔ K) := sup_le_sup_left hH_le N
        _ = N ⊔ K := by rw [← sup_assoc, sup_idem])
  have hmem_CH : ∀ {c : G}, c ∈ Subgroup.centralizer (N : Set G) →
      ∀ (hcH : c ∈ H),
        (⟨c, hcH⟩ : H) ∈ Subgroup.centralizer ((N.subgroupOf H : Subgroup H) : Set H) := by
    intro c hc hcH
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.1 hc m.1 hm
  have hCK : Subgroup.centralizer (N : Set G) ≤ K := by
    intro c hc
    have hcH : c ∈ H := hCG hc
    exact hCH (hmem_CH hc hcH)
  let toKH : K → K.subgroupOf H := fun k => ⟨⟨k.1, hKH k.2⟩, k.2⟩
  have hP'' : IsAssociatedProjRep (N.subgroupOf K) ψ P'' α'' := by
    rcases hP''_2 with ⟨⟨hα_ne, hinv, hone, hmul⟩, htr, hmulN, hαN, hcent⟩
    refine ⟨⟨fun k₁ k₂ => hα_ne (toKH k₁) (toKH k₂),
        fun k => hinv (toKH k),
        hone,
        fun k₁ k₂ => hmul (toKH k₁) (toKH k₂)⟩,
      fun m => htr ⟨toKH m.1, m.2⟩,
      fun k m => hmulN (toKH k) ⟨toKH m.1, m.2⟩,
      fun k₁ k₂ m₁ m₂ => hαN (toKH k₁) (toKH k₂) ⟨toKH m₁.1, m₁.2⟩ ⟨toKH m₂.1, m₂.2⟩,
      ?_⟩
    intro c hc
    have hc_KH : toKH c ∈
        Subgroup.centralizer
          (((N.subgroupOf H).subgroupOf (K.subgroupOf H) : Subgroup (K.subgroupOf H)) :
            Set (K.subgroupOf H)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      have hmK : (⟨m.1.1, m.2⟩ : K) ∈ N.subgroupOf K := hm
      have hcomm := Subgroup.mem_centralizer_iff.1 hc ⟨m.1.1, m.2⟩ hmK
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : K => x.1) hcomm
    exact hcent (toKH c) hc_KH
  refine ⟨hN, hNK, hCK, hP, hP'', ?_, ?_⟩
  · intro k₁ k₂
    calc
      α k₁.1 k₂.1 = α' ⟨k₁.1, hKH k₁.2⟩ ⟨k₂.1, hKH k₂.2⟩ := hα1 ⟨k₁.1, hKH k₁.2⟩ ⟨k₂.1, hKH k₂.2⟩
      _ = α'' k₁ k₂ := hα2 (toKH k₁) (toKH k₂)
  · intro c hc hcK
    have hcH : c ∈ H := hKH hcK
    rcases hC1 c hc hcH with ⟨s₁, hPc, hP'c₁⟩
    rcases hC2 ⟨c, hcH⟩ (hmem_CH hc hcH) hcK with ⟨s₂, hP'c₂, hP''c⟩
    have hs : s₁ = s₂ := scalar_eq_of_smul_one_eq (hP'c₁.symm.trans hP'c₂)
    exact ⟨s₁, hPc, hs.symm ▸ hP''c⟩

private lemma part2_dedekind_and_quotient {G : Type*} [Group G]
    (N H : Subgroup G) [hN : N.Normal] (hNH : N ⊔ H = ⊤) :
    (∀ J : Subgroup G, N ≤ J → N ⊔ (J ⊓ H) = J) ∧
    Nonempty (H ⧸ N.subgroupOf H ≃* G ⧸ N) := by
  constructor
  · intro J hNJ
    apply le_antisymm
    · exact sup_le hNJ inf_le_left
    · intro x hxJ
      have hxNH : x ∈ N ⊔ H := by
        rw [hNH]
        trivial
      rcases exists_mul_of_mem_sup_normal N H hxNH with ⟨n, hn, h, hh, rfl⟩
      have hhJ : h ∈ J := by
        have hmul : n⁻¹ * (n * h) ∈ J := J.mul_mem (J.inv_mem (hNJ hn)) hxJ
        simpa [inv_mul_cancel_left] using hmul
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right ⟨hhJ, hh⟩)
  · let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
    have hf : ∀ m ∈ N.subgroupOf H, f m = 1 := by
      intro m hm
      exact (QuotientGroup.eq_one_iff m.1).2 hm
    let φ : H ⧸ N.subgroupOf H →* G ⧸ N := QuotientGroup.lift (N.subgroupOf H) f hf
    have hbij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ hq
        refine QuotientGroup.induction_on q₁ (fun h₁ => ?_) q₂ hq
        intro q₂
        refine QuotientGroup.induction_on q₂ (fun h₂ hq => ?_)
        have hmk : (QuotientGroup.mk h₁.1 : G ⧸ N) = QuotientGroup.mk h₂.1 := hq
        have hmem : h₁.1⁻¹ * h₂.1 ∈ N := QuotientGroup.eq.1 hmk
        exact QuotientGroup.eq.2 hmem
      · intro q
        refine QuotientGroup.induction_on q (fun g => ?_)
        have hgNH : g ∈ N ⊔ H := by
          rw [hNH]
          trivial
        rcases exists_mul_of_mem_sup_normal N H hgNH with ⟨n, hn, h, hh, rfl⟩
        refine ⟨QuotientGroup.mk ⟨h, hh⟩, ?_⟩
        change (QuotientGroup.mk h : G ⧸ N) = QuotientGroup.mk (n * h)
        apply QuotientGroup.eq.2
        have hconj : h⁻¹ * n * h ∈ N := by
          have hc := hN.conj_mem n hn h⁻¹
          simpa [inv_inv] using hc
        simpa [mul_assoc] using hconj
    exact ⟨MulEquiv.ofBijective φ hbij⟩

theorem part2_central_triple_order_and_quotient_iso :
    (∀ {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
        (N : Subgroup G) (θ : N → ℂ) (P : G → Matrix ι ι ℂ) (α : G → G → ℂ),
        N.Normal → IsAssociatedProjRep N θ P α →
        CentralTripleGe N (⊤ : Subgroup G) θ (fun m => θ ⟨(m : G), m.2⟩)
          P α (fun h => P h.1) (fun h₁ h₂ => α h₁.1 h₂.1)) ∧
    (∀ {G ι₁ ι₂ ι₃ : Type*} [Group G]
        [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
        [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
        [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
        (N H K : Subgroup G)
        (θ : N → ℂ) (φ : N.subgroupOf H → ℂ) (ψ : N.subgroupOf K → ℂ)
        (P : G → Matrix ι₁ ι₁ ℂ) (α : G → G → ℂ)
        (P' : H → Matrix ι₂ ι₂ ℂ) (α' : H → H → ℂ)
        (P'' : K → Matrix ι₃ ι₃ ℂ) (α'' : K → K → ℂ),
        K ≤ H →
        CentralTripleGe N H θ φ P α P' α' →
        CentralTripleGe (N.subgroupOf H) (K.subgroupOf H) φ
          (fun m => ψ ⟨⟨m.1.1.1, m.1.2⟩, m.2⟩) P' α'
          (fun k => P'' ⟨k.1.1, k.2⟩) (fun k₁ k₂ => α'' ⟨k₁.1.1, k₁.2⟩ ⟨k₂.1.1, k₂.2⟩) →
        CentralTripleGe N K θ ψ P α P'' α'') ∧
    (∀ {G : Type*} [Group G] (N H : Subgroup G) [N.Normal],
        N ⊔ H = ⊤ →
        (∀ J : Subgroup G, N ≤ J → N ⊔ (J ⊓ H) = J) ∧
        Nonempty (H ⧸ N.subgroupOf H ≃* G ⧸ N)) :=
  ⟨fun N θ P α hN hP => part2_refl N θ P α hN hP,
   fun N H K θ φ ψ P α P' α' P'' α'' hKH h1 h2 =>
     part2_trans N H K θ φ ψ P α P' α' P'' α'' hKH h1 h2,
   fun N H _ hNH => part2_dedekind_and_quotient N H hNH⟩

end OMA.S_arxiv_2204_10300.Part2

-- ===== Part 3 =====
namespace OMA.S_arxiv_2204_10300.Part3

open OMA.S_arxiv_2204_10300

private lemma kronMat_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    kronMat (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁
  · by_cases h2 : i₂ = j₂
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

private lemma kronMat_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A₁ A₂ : Matrix ι₁ ι₁ ℂ) (B₁ B₂ : Matrix ι₂ ι₂ ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k₁ _
  apply Finset.sum_congr rfl
  intro k₂ _
  ring

private lemma kronMat_smul {ι₁ ι₂ : Type*}
    (c d : ℂ) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kronMat (c • A) (d • B) = (c * d) • kronMat A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma matTrace_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matTrace (1 : Matrix ι ι ℂ) = (Fintype.card ι : ℂ) := by
  unfold matTrace
  simp

private lemma matTrace_kronMat {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    matTrace (kronMat A B) = matTrace A * matTrace B := by
  unfold matTrace kronMat
  simp only [Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]

private lemma isOrdinaryRep_kronRep_inv {G ι₁ ι₂ : Type*} [Group G]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (P : G → Matrix ι₁ ι₁ ℂ) (α : G → G → ℂ) (Q : G → Matrix ι₂ ι₂ ℂ)
    (hP : IsProjRep P α) (hQ : IsProjRep Q (fun x y => (α x y)⁻¹)) :
    IsOrdinaryRep (kronRep P Q) := by
  rcases hP with ⟨hα_ne, hP_inv, hP_one, hP_mul⟩
  rcases hQ with ⟨_, hQ_inv, hQ_one, hQ_mul⟩
  refine ⟨fun _ _ => one_ne_zero, ?_, ?_, ?_⟩
  · intro x
    rcases hP_inv x with ⟨Pinv, hP1, hP2⟩
    rcases hQ_inv x with ⟨Qinv, hQ1, hQ2⟩
    refine ⟨kronMat Pinv Qinv, ?_, ?_⟩
    · simp only [kronRep, kronMat_mul, hP1, hQ1, kronMat_one]
    · simp only [kronRep, kronMat_mul, hP2, hQ2, kronMat_one]
  · simp only [kronRep, hP_one, hQ_one, kronMat_one]
  · intro x y
    simp only [kronRep, hP_mul x y, hQ_mul x y, kronMat_smul,
      mul_inv_cancel₀ (hα_ne x y), kronMat_mul]

theorem part3_strong_isomorphism_and_gallagher_correspondence :
    ∀ {G ι ι' ιQ : Type*} [Group G]
        [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        [Fintype ιQ] [DecidableEq ιQ]
        (N H : Subgroup G) (θ : N → ℂ) (φ : N.subgroupOf H → ℂ)
        (P : G → Matrix ι ι ℂ) (α : G → G → ℂ)
        (P' : H → Matrix ι' ι' ℂ) (α' : H → H → ℂ)
        (Q : G → Matrix ιQ ιQ ℂ),
      CentralTripleGe N H θ φ P α P' α' →
      IsProjRep Q (fun x y => (α x y)⁻¹) →
      (∀ n : N, Q n = 1) →
      IsOrdinaryRep (kronRep P Q) ∧
      IsOrdinaryRep (kronRep P' (fun h : H => Q h.1)) ∧
      (∀ n : N, charOfRep (kronRep P Q) n = (Fintype.card ιQ : ℂ) * θ n) ∧
      (∀ m : N.subgroupOf H,
        charOfRep (kronRep P' (fun h : H => Q h.1)) m = (Fintype.card ιQ : ℂ) * φ m) ∧
      Fintype.card (ι × ιQ) * Fintype.card ι' = Fintype.card (ι' × ιQ) * Fintype.card ι ∧
      (∀ p : ℕ, Nat.Prime p → ¬ p ∣ Fintype.card ι → ¬ p ∣ Fintype.card ι' →
        (¬ p ∣ Fintype.card (ι × ιQ) ↔ ¬ p ∣ Fintype.card (ι' × ιQ))) ∧
      (∀ (c : G), c ∈ Subgroup.centralizer (N : Set G) → ∀ (hcH : c ∈ H) (μ : ℂ),
        Q c = μ • 1 →
        ∃ s : ℂ, kronRep P Q c = (s * μ) • 1 ∧
          kronRep P' (fun h : H => Q h.1) ⟨c, hcH⟩ = (s * μ) • 1) := by
  intro G ι ι' ιQ _ _ _ _ _ _ _ N H θ φ P α P' α' Q hGe hQ hQn
  rcases hGe with ⟨_, _, _, hAssocP, hAssocP', hα_eq, hCent⟩
  have hQ_res : IsProjRep (fun h : H => Q h.1) (fun h₁ h₂ => (α' h₁ h₂)⁻¹) := by
    rcases hQ with ⟨hQ_ne, hQ_inv, hQ_one, hQ_mul⟩
    refine ⟨?_, fun h => hQ_inv h.1, hQ_one, ?_⟩
    · intro h₁ h₂
      dsimp only
      rw [← hα_eq h₁ h₂]
      exact hQ_ne h₁.1 h₂.1
    · intro h₁ h₂
      dsimp only
      rw [← hα_eq h₁ h₂]
      exact hQ_mul h₁.1 h₂.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOrdinaryRep_kronRep_inv P α Q hAssocP.1 hQ
  · exact isOrdinaryRep_kronRep_inv P' α' (fun h : H => Q h.1) hAssocP'.1 hQ_res
  · intro n
    unfold charOfRep kronRep
    rw [matTrace_kronMat, hAssocP.2.1 n, hQn n, matTrace_one, mul_comm]
  · intro m
    unfold charOfRep kronRep
    dsimp only
    have hmN : (m.1 : G) ∈ N := m.2
    rw [matTrace_kronMat, hAssocP'.2.1 m, hQn ⟨m.1.1, hmN⟩, matTrace_one, mul_comm]
  · rw [Fintype.card_prod, Fintype.card_prod]
    ring
  · intro p hp hι hι'
    rw [Fintype.card_prod, Fintype.card_prod, hp.dvd_mul, hp.dvd_mul]
    tauto
  · intro c hc hcH μ hQc
    rcases hCent c hc hcH with ⟨s, hsP, hsP'⟩
    refine ⟨s, ?_, ?_⟩
    · simp only [kronRep, hsP, hQc, kronMat_smul, kronMat_one]
    · simp only [kronRep, hsP', hQc, kronMat_smul, kronMat_one]

end OMA.S_arxiv_2204_10300.Part3

-- ===== Part 4 =====
namespace OMA.S_arxiv_2204_10300.Part4

open OMA.S_arxiv_2204_10300

private lemma kronMat_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    kronMat (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : i₁ = j₁
  · by_cases h₂ : i₂ = j₂
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · simp [h₁]

private lemma kronMat_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A C : Matrix ι₁ ι₁ ℂ) (B D : Matrix ι₂ ι₂ ℂ) :
    kronMat (A * C) (B * D) = kronMat A B * kronMat C D := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k₂ _
  ring

private lemma kronMat_smul_smul {ι₁ ι₂ : Type*} (s₁ s₂ : ℂ)
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kronMat (s₁ • A) (s₂ • B) = (s₁ * s₂) • kronMat A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma matTrace_kronMat {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    matTrace (kronMat A B) = matTrace A * matTrace B := by
  simp only [matTrace, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i₁ _
  rw [Finset.mul_sum]

private lemma isProjRep_extKron {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {P₁ : G₁ → Matrix ι₁ ι₁ ℂ} {α₁ : G₁ → G₁ → ℂ}
    {P₂ : G₂ → Matrix ι₂ ι₂ ℂ} {α₂ : G₂ → G₂ → ℂ}
    (h₁ : IsProjRep P₁ α₁) (h₂ : IsProjRep P₂ α₂) :
    IsProjRep (extKronRep P₁ P₂) (fun x y => α₁ x.1 y.1 * α₂ x.2 y.2) := by
  rcases h₁ with ⟨hα₁, hinv₁, hone₁, hmul₁⟩
  rcases h₂ with ⟨hα₂, hinv₂, hone₂, hmul₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact mul_ne_zero (hα₁ x.1 y.1) (hα₂ x.2 y.2)
  · intro x
    rcases hinv₁ x.1 with ⟨Q₁, hQ₁r, hQ₁l⟩
    rcases hinv₂ x.2 with ⟨Q₂, hQ₂r, hQ₂l⟩
    refine ⟨kronMat Q₁ Q₂, ?_, ?_⟩
    · simp only [extKronRep, ← kronMat_mul, hQ₁r, hQ₂r, kronMat_one]
    · simp only [extKronRep, ← kronMat_mul, hQ₁l, hQ₂l, kronMat_one]
  · simp only [extKronRep, Prod.fst_one, Prod.snd_one, hone₁, hone₂, kronMat_one]
  · intro x y
    simp only [extKronRep, Prod.fst_mul, Prod.snd_mul, hmul₁, hmul₂, kronMat_smul_smul, kronMat_mul]

private lemma prod_normal {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {N₁ : Subgroup G₁} {N₂ : Subgroup G₂} (h₁ : N₁.Normal) (h₂ : N₂.Normal) :
    (N₁.prod N₂).Normal := by
  refine ⟨fun n hn g => ?_⟩
  exact ⟨h₁.conj_mem n.1 hn.1 g.1, h₂.conj_mem n.2 hn.2 g.2⟩

private lemma prod_sup_eq_top {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {N₁ H₁ : Subgroup G₁} {N₂ H₂ : Subgroup G₂}
    (h₁ : N₁ ⊔ H₁ = ⊤) (h₂ : N₂ ⊔ H₂ = ⊤) :
    (N₁.prod N₂) ⊔ (H₁.prod H₂) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hfst : (g.1, (1 : G₂)) ∈ (N₁.prod N₂) ⊔ (H₁.prod H₂) := by
    have hle : N₁ ⊔ H₁ ≤ ((N₁.prod N₂) ⊔ (H₁.prod H₂)).comap (MonoidHom.inl G₁ G₂) := by
      refine sup_le ?_ ?_
      · intro x hx
        exact Subgroup.mem_sup_left ⟨hx, N₂.one_mem⟩
      · intro x hx
        exact Subgroup.mem_sup_right ⟨hx, H₂.one_mem⟩
    have hg1 : g.1 ∈ N₁ ⊔ H₁ := by rw [h₁]; trivial
    exact hle hg1
  have hsnd : ((1 : G₁), g.2) ∈ (N₁.prod N₂) ⊔ (H₁.prod H₂) := by
    have hle : N₂ ⊔ H₂ ≤ ((N₁.prod N₂) ⊔ (H₁.prod H₂)).comap (MonoidHom.inr G₁ G₂) := by
      refine sup_le ?_ ?_
      · intro y hy
        exact Subgroup.mem_sup_left ⟨N₁.one_mem, hy⟩
      · intro y hy
        exact Subgroup.mem_sup_right ⟨H₁.one_mem, hy⟩
    have hg2 : g.2 ∈ N₂ ⊔ H₂ := by rw [h₂]; trivial
    exact hle hg2
  have hmul : (g.1, (1 : G₂)) * ((1 : G₁), g.2) = g := by
    ext <;> simp
  rw [← hmul]
  exact ((N₁.prod N₂) ⊔ (H₁.prod H₂)).mul_mem hfst hsnd

private lemma mem_centralizer_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {N₁ : Subgroup G₁} {N₂ : Subgroup G₂} {c : G₁ × G₂}
    (hc : c ∈ Subgroup.centralizer ((N₁.prod N₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂))) :
    c.1 ∈ Subgroup.centralizer (N₁ : Set G₁) ∧ c.2 ∈ Subgroup.centralizer (N₂ : Set G₂) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  refine ⟨?_, ?_⟩
  · intro n₁ hn₁
    have h := hc (n₁, 1) ⟨hn₁, N₂.one_mem⟩
    exact congrArg Prod.fst h
  · intro n₂ hn₂
    have h := hc (1, n₂) ⟨N₁.one_mem, hn₂⟩
    exact congrArg Prod.snd h

private lemma mem_centralizer_subgroupOf_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {N₁ H₁ : Subgroup G₁} {N₂ H₂ : Subgroup G₂} {c : H₁.prod H₂}
    (hc : c ∈ Subgroup.centralizer
      ((((N₁.prod N₂).subgroupOf (H₁.prod H₂)) : Subgroup (H₁.prod H₂)) : Set (H₁.prod H₂))) :
    (⟨c.1.1, c.2.1⟩ : H₁) ∈ Subgroup.centralizer ((N₁.subgroupOf H₁ : Subgroup H₁) : Set H₁) ∧
    (⟨c.1.2, c.2.2⟩ : H₂) ∈ Subgroup.centralizer ((N₂.subgroupOf H₂ : Subgroup H₂) : Set H₂) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  refine ⟨?_, ?_⟩
  · intro n₁ hn₁
    have hmem : (⟨(n₁.1, 1), ⟨n₁.2, H₂.one_mem⟩⟩ : H₁.prod H₂) ∈
        ((N₁.prod N₂).subgroupOf (H₁.prod H₂) : Subgroup (H₁.prod H₂)) := ⟨hn₁, N₂.one_mem⟩
    have h := hc ⟨(n₁.1, 1), ⟨n₁.2, H₂.one_mem⟩⟩ hmem
    ext
    exact congrArg (fun x : H₁.prod H₂ => x.1.1) h
  · intro n₂ hn₂
    have hmem : (⟨(1, n₂.1), ⟨H₁.one_mem, n₂.2⟩⟩ : H₁.prod H₂) ∈
        ((N₁.prod N₂).subgroupOf (H₁.prod H₂) : Subgroup (H₁.prod H₂)) := ⟨N₁.one_mem, hn₂⟩
    have h := hc ⟨(1, n₂.1), ⟨H₁.one_mem, n₂.2⟩⟩ hmem
    ext
    exact congrArg (fun x : H₁.prod H₂ => x.1.2) h

private lemma isAssociatedProjRep_prod {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    {θ₁ : N₁ → ℂ} {θ₂ : N₂ → ℂ}
    {P₁ : G₁ → Matrix ι₁ ι₁ ℂ} {α₁ : G₁ → G₁ → ℂ}
    {P₂ : G₂ → Matrix ι₂ ι₂ ℂ} {α₂ : G₂ → G₂ → ℂ}
    (h₁ : IsAssociatedProjRep N₁ θ₁ P₁ α₁)
    (h₂ : IsAssociatedProjRep N₂ θ₂ P₂ α₂) :
    IsAssociatedProjRep (N₁.prod N₂)
      (fun n => θ₁ ⟨n.1.1, n.2.1⟩ * θ₂ ⟨n.1.2, n.2.2⟩)
      (extKronRep P₁ P₂) (fun x y => α₁ x.1 y.1 * α₂ x.2 y.2) := by
  rcases h₁ with ⟨hp₁, htr₁, hmul₁, hinf₁, hcent₁⟩
  rcases h₂ with ⟨hp₂, htr₂, hmul₂, hinf₂, hcent₂⟩
  refine ⟨isProjRep_extKron hp₁ hp₂, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [extKronRep, matTrace_kronMat]
    rw [htr₁ ⟨n.1.1, n.2.1⟩, htr₂ ⟨n.1.2, n.2.2⟩]
  · intro g n
    constructor
    · simp only [extKronRep, Prod.fst_mul, Prod.snd_mul, ← kronMat_mul]
      rw [(hmul₁ g.1 ⟨n.1.1, n.2.1⟩).1, (hmul₂ g.2 ⟨n.1.2, n.2.2⟩).1]
    · simp only [extKronRep, Prod.fst_mul, Prod.snd_mul, ← kronMat_mul]
      rw [(hmul₁ g.1 ⟨n.1.1, n.2.1⟩).2, (hmul₂ g.2 ⟨n.1.2, n.2.2⟩).2]
  · intro g₁ g₂ n₁ n₂
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [hinf₁ g₁.1 g₂.1 ⟨n₁.1.1, n₁.2.1⟩ ⟨n₂.1.1, n₂.2.1⟩,
        hinf₂ g₁.2 g₂.2 ⟨n₁.1.2, n₁.2.2⟩ ⟨n₂.1.2, n₂.2.2⟩]
  · intro c hc
    rcases mem_centralizer_prod hc with ⟨hc₁, hc₂⟩
    rcases hcent₁ c.1 hc₁ with ⟨s₁, hs₁⟩
    rcases hcent₂ c.2 hc₂ with ⟨s₂, hs₂⟩
    refine ⟨s₁ * s₂, ?_⟩
    simp only [extKronRep, hs₁, hs₂, kronMat_smul_smul, kronMat_one]

private lemma isAssociatedProjRep_subgroupOf_prod {G₁ G₂ ι₁' ι₂' : Type*} [Group G₁] [Group G₂]
    [Fintype ι₁'] [DecidableEq ι₁'] [Fintype ι₂'] [DecidableEq ι₂']
    {N₁ H₁ : Subgroup G₁} {N₂ H₂ : Subgroup G₂}
    {φ₁ : N₁.subgroupOf H₁ → ℂ} {φ₂ : N₂.subgroupOf H₂ → ℂ}
    {P₁' : H₁ → Matrix ι₁' ι₁' ℂ} {α₁' : H₁ → H₁ → ℂ}
    {P₂' : H₂ → Matrix ι₂' ι₂' ℂ} {α₂' : H₂ → H₂ → ℂ}
    (h₁ : IsAssociatedProjRep (N₁.subgroupOf H₁) φ₁ P₁' α₁')
    (h₂ : IsAssociatedProjRep (N₂.subgroupOf H₂) φ₂ P₂' α₂') :
    IsAssociatedProjRep ((N₁.prod N₂).subgroupOf (H₁.prod H₂))
      (fun m => φ₁ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩ * φ₂ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩)
      (fun h => kronMat (P₁' ⟨h.1.1, h.2.1⟩) (P₂' ⟨h.1.2, h.2.2⟩))
      (fun h₁ h₂ => α₁' ⟨h₁.1.1, h₁.2.1⟩ ⟨h₂.1.1, h₂.2.1⟩ *
        α₂' ⟨h₁.1.2, h₁.2.2⟩ ⟨h₂.1.2, h₂.2.2⟩) := by
  rcases h₁ with ⟨⟨hα₁, hinv₁, hone₁, hpmul₁⟩, htr₁, hmul₁, hinf₁, hcent₁⟩
  rcases h₂ with ⟨⟨hα₂, hinv₂, hone₂, hpmul₂⟩, htr₂, hmul₂, hinf₂, hcent₂⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact mul_ne_zero (hα₁ ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩) (hα₂ ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩)
  · intro x
    rcases hinv₁ ⟨x.1.1, x.2.1⟩ with ⟨Q₁, hQ₁r, hQ₁l⟩
    rcases hinv₂ ⟨x.1.2, x.2.2⟩ with ⟨Q₂, hQ₂r, hQ₂l⟩
    refine ⟨kronMat Q₁ Q₂, ?_, ?_⟩
    · rw [← kronMat_mul, hQ₁r, hQ₂r, kronMat_one]
    · rw [← kronMat_mul, hQ₁l, hQ₂l, kronMat_one]
  · change kronMat (P₁' 1) (P₂' 1) = 1
    rw [hone₁, hone₂, kronMat_one]
  · intro x y
    have hx₁ : (⟨(x * y).1.1, (x * y).2.1⟩ : H₁) = ⟨x.1.1, x.2.1⟩ * ⟨y.1.1, y.2.1⟩ := rfl
    have hx₂ : (⟨(x * y).1.2, (x * y).2.2⟩ : H₂) = ⟨x.1.2, x.2.2⟩ * ⟨y.1.2, y.2.2⟩ := rfl
    dsimp only
    rw [hx₁, hx₂, hpmul₁, hpmul₂, kronMat_smul_smul, kronMat_mul]
  · intro m
    rw [matTrace_kronMat]
    rw [htr₁ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩, htr₂ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩]
  · intro g m
    have hg₁ : (⟨(g * m.1).1.1, (g * m.1).2.1⟩ : H₁) =
        ⟨g.1.1, g.2.1⟩ * (⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩ : N₁.subgroupOf H₁).1 := rfl
    have hg₂ : (⟨(g * m.1).1.2, (g * m.1).2.2⟩ : H₂) =
        ⟨g.1.2, g.2.2⟩ * (⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩ : N₂.subgroupOf H₂).1 := rfl
    have hm₁ : (⟨(m.1 * g).1.1, (m.1 * g).2.1⟩ : H₁) =
        (⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩ : N₁.subgroupOf H₁).1 * ⟨g.1.1, g.2.1⟩ := rfl
    have hm₂ : (⟨(m.1 * g).1.2, (m.1 * g).2.2⟩ : H₂) =
        (⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩ : N₂.subgroupOf H₂).1 * ⟨g.1.2, g.2.2⟩ := rfl
    constructor
    · dsimp only
      rw [hg₁, hg₂, ← kronMat_mul,
          (hmul₁ ⟨g.1.1, g.2.1⟩ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩).1,
          (hmul₂ ⟨g.1.2, g.2.2⟩ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩).1]
    · dsimp only
      rw [hm₁, hm₂, ← kronMat_mul,
          (hmul₁ ⟨g.1.1, g.2.1⟩ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩).2,
          (hmul₂ ⟨g.1.2, g.2.2⟩ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩).2]
  · intro g₁ g₂ m₁ m₂
    have ha₁ : (⟨(g₁ * m₁.1).1.1, (g₁ * m₁.1).2.1⟩ : H₁) =
        ⟨g₁.1.1, g₁.2.1⟩ * (⟨⟨m₁.1.1.1, m₁.1.2.1⟩, m₁.2.1⟩ : N₁.subgroupOf H₁).1 := rfl
    have hb₁ : (⟨(g₂ * m₂.1).1.1, (g₂ * m₂.1).2.1⟩ : H₁) =
        ⟨g₂.1.1, g₂.2.1⟩ * (⟨⟨m₂.1.1.1, m₂.1.2.1⟩, m₂.2.1⟩ : N₁.subgroupOf H₁).1 := rfl
    have ha₂ : (⟨(g₁ * m₁.1).1.2, (g₁ * m₁.1).2.2⟩ : H₂) =
        ⟨g₁.1.2, g₁.2.2⟩ * (⟨⟨m₁.1.1.2, m₁.1.2.2⟩, m₁.2.2⟩ : N₂.subgroupOf H₂).1 := rfl
    have hb₂ : (⟨(g₂ * m₂.1).1.2, (g₂ * m₂.1).2.2⟩ : H₂) =
        ⟨g₂.1.2, g₂.2.2⟩ * (⟨⟨m₂.1.1.2, m₂.1.2.2⟩, m₂.2.2⟩ : N₂.subgroupOf H₂).1 := rfl
    dsimp only
    rw [ha₁, hb₁, ha₂, hb₂,
        hinf₁ ⟨g₁.1.1, g₁.2.1⟩ ⟨g₂.1.1, g₂.2.1⟩
          ⟨⟨m₁.1.1.1, m₁.1.2.1⟩, m₁.2.1⟩ ⟨⟨m₂.1.1.1, m₂.1.2.1⟩, m₂.2.1⟩,
        hinf₂ ⟨g₁.1.2, g₁.2.2⟩ ⟨g₂.1.2, g₂.2.2⟩
          ⟨⟨m₁.1.1.2, m₁.1.2.2⟩, m₁.2.2⟩ ⟨⟨m₂.1.1.2, m₂.1.2.2⟩, m₂.2.2⟩]
  · intro c hc
    rcases mem_centralizer_subgroupOf_prod hc with ⟨hc₁, hc₂⟩
    rcases hcent₁ ⟨c.1.1, c.2.1⟩ hc₁ with ⟨s₁, hs₁⟩
    rcases hcent₂ ⟨c.1.2, c.2.2⟩ hc₂ with ⟨s₂, hs₂⟩
    refine ⟨s₁ * s₂, ?_⟩
    dsimp only
    rw [hs₁, hs₂, kronMat_smul_smul, kronMat_one]

private lemma centralTripleGe_prod {G₁ G₂ ι₁ ι₁' ι₂ ι₂' : Type*} [Group G₁] [Group G₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₁'] [DecidableEq ι₁']
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₂'] [DecidableEq ι₂']
    (N₁ H₁ : Subgroup G₁) (N₂ H₂ : Subgroup G₂)
    (θ₁ : N₁ → ℂ) (φ₁ : N₁.subgroupOf H₁ → ℂ)
    (θ₂ : N₂ → ℂ) (φ₂ : N₂.subgroupOf H₂ → ℂ)
    (P₁ : G₁ → Matrix ι₁ ι₁ ℂ) (α₁ : G₁ → G₁ → ℂ)
    (P₁' : H₁ → Matrix ι₁' ι₁' ℂ) (α₁' : H₁ → H₁ → ℂ)
    (P₂ : G₂ → Matrix ι₂ ι₂ ℂ) (α₂ : G₂ → G₂ → ℂ)
    (P₂' : H₂ → Matrix ι₂' ι₂' ℂ) (α₂' : H₂ → H₂ → ℂ)
    (h₁ : CentralTripleGe N₁ H₁ θ₁ φ₁ P₁ α₁ P₁' α₁')
    (h₂ : CentralTripleGe N₂ H₂ θ₂ φ₂ P₂ α₂ P₂' α₂') :
    CentralTripleGe (N₁.prod N₂) (H₁.prod H₂)
      (fun n => θ₁ ⟨n.1.1, n.2.1⟩ * θ₂ ⟨n.1.2, n.2.2⟩)
      (fun m => φ₁ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩ * φ₂ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩)
      (extKronRep P₁ P₂) (fun x y => α₁ x.1 y.1 * α₂ x.2 y.2)
      (fun h => kronMat (P₁' ⟨h.1.1, h.2.1⟩) (P₂' ⟨h.1.2, h.2.2⟩))
      (fun h₁ h₂ => α₁' ⟨h₁.1.1, h₁.2.1⟩ ⟨h₂.1.1, h₂.2.1⟩ *
        α₂' ⟨h₁.1.2, h₁.2.2⟩ ⟨h₂.1.2, h₂.2.2⟩) := by
  rcases h₁ with ⟨hN₁, hsup₁, hcent₁, hassoc₁, hassoc₁', hαeq₁, hsc₁⟩
  rcases h₂ with ⟨hN₂, hsup₂, hcent₂, hassoc₂, hassoc₂', hαeq₂, hsc₂⟩
  refine ⟨prod_normal hN₁ hN₂, prod_sup_eq_top hsup₁ hsup₂, ?_,
    isAssociatedProjRep_prod hassoc₁ hassoc₂,
    isAssociatedProjRep_subgroupOf_prod hassoc₁' hassoc₂', ?_, ?_⟩
  · intro c hc
    rcases mem_centralizer_prod hc with ⟨hc₁, hc₂⟩
    exact ⟨hcent₁ hc₁, hcent₂ hc₂⟩
  · intro x y
    dsimp only
    rw [hαeq₁ ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩, hαeq₂ ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩]
  · intro c hc hcH
    rcases mem_centralizer_prod hc with ⟨hc₁, hc₂⟩
    rcases hsc₁ c.1 hc₁ hcH.1 with ⟨s₁, hP₁, hP₁'⟩
    rcases hsc₂ c.2 hc₂ hcH.2 with ⟨s₂, hP₂, hP₂'⟩
    refine ⟨s₁ * s₂, ?_, ?_⟩
    · simp only [extKronRep, hP₁, hP₂, kronMat_smul_smul, kronMat_one]
    · simp only [hP₁', hP₂', kronMat_smul_smul, kronMat_one]

private lemma frattini_argument {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [hN : N.Normal] (p : ℕ) [Fact (Nat.Prime p)] (P : Sylow p N) :
    N ⊔ Subgroup.normalizer (((P : Subgroup N).map N.subtype) : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let φ : MulAut N :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * g, by
        simpa [inv_inv] using hN.conj_mem x.1 x.2 g⁻¹⟩
      left_inv := fun x => by ext; group
      right_inv := fun x => by ext; group
      map_mul' := fun x y => by ext; simp only [Subgroup.coe_mul]; group }
  let Q : Sylow p N := φ • P
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N Q P
  have hnorm : n.1 * g ∈ Subgroup.normalizer (((P : Subgroup N).map N.subtype) : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨y, hyP, rfl⟩
      have hyQ : φ y ∈ (Q : Subgroup N) := ⟨y, hyP, rfl⟩
      have hny : n * φ y * n⁻¹ ∈ (P : Subgroup N) := by
        rw [← hn]
        exact ⟨φ y, hyQ, rfl⟩
      refine ⟨n * φ y * n⁻¹, hny, ?_⟩
      change n.1 * (g * y.1 * g⁻¹) * n.1⁻¹ = n.1 * g * y.1 * (n.1 * g)⁻¹
      group
    · rintro ⟨z, hzP, hz⟩
      have hzQ : n⁻¹ * z * n ∈ (Q : Subgroup N) := by
        rw [← hn] at hzP
        rcases hzP with ⟨w, hwQ, hw⟩
        have hw' : n * w * n⁻¹ = z := hw
        have hweq : n⁻¹ * z * n = w := by
          rw [← hw']; group
        rw [hweq]
        exact hwQ
      rcases hzQ with ⟨y, hyP, hy⟩
      have hyx : y.1 = x := by
        have h1 : (φ y).1 = (n⁻¹ * z * n).1 := congrArg Subtype.val hy
        change g * y.1 * g⁻¹ = n.1⁻¹ * z.1 * n.1 at h1
        have h2 : n.1 * g * y.1 * (n.1 * g)⁻¹ = z.1 := by
          calc n.1 * g * y.1 * (n.1 * g)⁻¹
              = n.1 * (g * y.1 * g⁻¹) * n.1⁻¹ := by group
            _ = n.1 * (n.1⁻¹ * z.1 * n.1) * n.1⁻¹ := by rw [h1]
            _ = z.1 := by group
        have h3 : n.1 * g * y.1 * (n.1 * g)⁻¹ = n.1 * g * x * (n.1 * g)⁻¹ := h2.trans hz
        have h4 := mul_right_cancel h3
        exact mul_left_cancel h4
      exact ⟨y, hyP, hyx⟩
  have hg : g = n.1⁻¹ * (n.1 * g) := by group
  rw [hg]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (N.inv_mem n.2)) (Subgroup.mem_sup_right hnorm)

private lemma normal_sylow_normalizer_eq_top {G : Type*} [Group G] (p : ℕ) (P : Sylow p G)
    (hN : (P : Subgroup G).Normal) :
    Subgroup.normalizer ((P : Subgroup G) : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact hN.conj_mem x hx g
  · intro hx
    have h := hN.conj_mem (g * x * g⁻¹) hx g⁻¹
    simpa [mul_assoc] using h

theorem part4_direct_product_central_triples_and_frattini :
    (∀ {G₁ G₂ ι₁ ι₁' ι₂ ι₂' : Type*} [Group G₁] [Group G₂]
        [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₁'] [DecidableEq ι₁']
        [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₂'] [DecidableEq ι₂']
        (N₁ H₁ : Subgroup G₁) (N₂ H₂ : Subgroup G₂)
        (θ₁ : N₁ → ℂ) (φ₁ : N₁.subgroupOf H₁ → ℂ)
        (θ₂ : N₂ → ℂ) (φ₂ : N₂.subgroupOf H₂ → ℂ)
        (P₁ : G₁ → Matrix ι₁ ι₁ ℂ) (α₁ : G₁ → G₁ → ℂ)
        (P₁' : H₁ → Matrix ι₁' ι₁' ℂ) (α₁' : H₁ → H₁ → ℂ)
        (P₂ : G₂ → Matrix ι₂ ι₂ ℂ) (α₂ : G₂ → G₂ → ℂ)
        (P₂' : H₂ → Matrix ι₂' ι₂' ℂ) (α₂' : H₂ → H₂ → ℂ),
        CentralTripleGe N₁ H₁ θ₁ φ₁ P₁ α₁ P₁' α₁' →
        CentralTripleGe N₂ H₂ θ₂ φ₂ P₂ α₂ P₂' α₂' →
        CentralTripleGe (N₁.prod N₂) (H₁.prod H₂)
          (fun n => θ₁ ⟨n.1.1, n.2.1⟩ * θ₂ ⟨n.1.2, n.2.2⟩)
          (fun m => φ₁ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩ * φ₂ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩)
          (extKronRep P₁ P₂) (fun x y => α₁ x.1 y.1 * α₂ x.2 y.2)
          (fun h => kronMat (P₁' ⟨h.1.1, h.2.1⟩) (P₂' ⟨h.1.2, h.2.2⟩))
          (fun h₁ h₂ => α₁' ⟨h₁.1.1, h₁.2.1⟩ ⟨h₂.1.1, h₂.2.1⟩ *
            α₂' ⟨h₁.1.2, h₁.2.2⟩ ⟨h₂.1.2, h₂.2.2⟩)) ∧
    (∀ {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
        (p : ℕ) [Fact (Nat.Prime p)] (P : Sylow p N),
        N ⊔ Subgroup.normalizer (((P : Subgroup N).map N.subtype) : Set G) = ⊤) ∧
    (∀ {G : Type*} [Group G] (p : ℕ) (P : Sylow p G),
        (P : Subgroup G).Normal → Subgroup.normalizer (P : Set G) = ⊤) :=
  ⟨fun N₁ H₁ N₂ H₂ θ₁ φ₁ θ₂ φ₂ P₁ α₁ P₁' α₁' P₂ α₂ P₂' α₂' h₁ h₂ =>
      centralTripleGe_prod N₁ H₁ N₂ H₂ θ₁ φ₁ θ₂ φ₂ P₁ α₁ P₁' α₁' P₂ α₂ P₂' α₂' h₁ h₂,
   fun N _ p _ P => frattini_argument N p P,
   fun p P hN => normal_sylow_normalizer_eq_top p P hN⟩

end OMA.S_arxiv_2204_10300.Part4

-- ===== Part 5 =====
/-!
# Flagship #7 `arxiv-2204.10300` — Part 5: Non-Trivial Projective 2-Cocycle & Pauli Representation

Self-contained proof of `part5_nontrivial_projective_cocycle_pauli` inside
`namespace OMA.S_arxiv_2204_10300.Part5`.
-/

namespace OMA.S_arxiv_2204_10300.Part5

open OMA.S_arxiv_2204_10300

private lemma pauliCocycle_ne_zero (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliCocycle x y ≠ 0 := by
  unfold pauliCocycle
  split_ifs <;> norm_num

private lemma pauliCocycle_mul_self (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliCocycle x y * pauliCocycle x y = 1 := by
  unfold pauliCocycle
  split_ifs <;> norm_num

private lemma pauliRep_one : pauliRep 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliRep]

private lemma pauliRep_mul (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliRep (x * y) = pauliCocycle x y • (pauliRep x * pauliRep y) := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = x :=
    ⟨Multiplicative.toAdd x, rfl⟩
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = y :=
    ⟨Multiplicative.toAdd y, rfl⟩
  have hZ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
    intro a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hZ a₁ with rfl | rfl <;> rcases hZ b₁ with rfl | rfl <;>
    rcases hZ a₂ with rfl | rfl <;> rcases hZ b₂ with rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliRep, pauliCocycle, Matrix.mul_apply, Fin.sum_univ_two, ← ofAdd_add, h11])

private lemma pauliRep_isProjRep : IsProjRep pauliRep pauliCocycle := by
  refine ⟨pauliCocycle_ne_zero, ?_, pauliRep_one, pauliRep_mul⟩
  intro x
  refine ⟨pauliCocycle x x • pauliRep x, ?_, ?_⟩
  · have hsq : x * x = 1 := by
      obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = x :=
        ⟨Multiplicative.toAdd x, rfl⟩
      fin_cases a <;> fin_cases b <;> decide
    have hmul := pauliRep_mul x x
    rw [hsq, pauliRep_one] at hmul
    rw [Matrix.mul_smul, ← hmul]
  · have hsq : x * x = 1 := by
      obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = x :=
        ⟨Multiplicative.toAdd x, rfl⟩
      fin_cases a <;> fin_cases b <;> decide
    have hmul := pauliRep_mul x x
    rw [hsq, pauliRep_one] at hmul
    rw [Matrix.smul_mul, ← hmul]

private lemma pauliCocycle_not_coboundary :
    ¬ ∃ μ : Multiplicative (ZMod 2 × ZMod 2) → ℂ,
      (∀ x, μ x ≠ 0) ∧
      (∀ x y, pauliCocycle x y = μ (x * y) * (μ x * μ y)⁻¹) := by
  rintro ⟨μ, _, hμ⟩
  set x : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
  set y : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))
  have hcomm : pauliCocycle x y = pauliCocycle y x := by
    rw [hμ x y, hμ y x, mul_comm x y, mul_comm (μ x) (μ y)]
  have hxy : pauliCocycle x y = 1 := by
    simp [pauliCocycle, x, y]
  have hyx : pauliCocycle y x = -1 := by
    simp [pauliCocycle, x, y]
  rw [hxy, hyx] at hcomm
  norm_num at hcomm

private lemma kronMat_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    kronMat (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

private lemma kronMat_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A₁ A₂ : Matrix ι₁ ι₁ ℂ) (B₁ B₂ : Matrix ι₂ ι₂ ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  ring

private lemma kronMat_smul {ι₁ ι₂ : Type*} (c₁ c₂ : ℂ)
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kronMat (c₁ • A) (c₂ • B) = (c₁ * c₂) • kronMat A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma kronRep_pauli_ordinary : IsOrdinaryRep (kronRep pauliRep pauliRep) := by
  obtain ⟨_, hinv, hone, hmul⟩ := pauliRep_isProjRep
  refine ⟨fun _ _ => one_ne_zero, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨Q, hQ1, hQ2⟩ := hinv x
    refine ⟨kronMat Q Q, ?_, ?_⟩
    · simp only [kronRep, kronMat_mul, hQ1, kronMat_one]
    · simp only [kronRep, kronMat_mul, hQ2, kronMat_one]
  · simp only [kronRep, hone, kronMat_one]
  · intro x y
    simp only [kronRep, hmul x y, kronMat_smul, pauliCocycle_mul_self, kronMat_mul]

theorem part5_nontrivial_projective_cocycle_pauli :
    IsProjRep pauliRep pauliCocycle ∧
    (¬ ∃ μ : Multiplicative (ZMod 2 × ZMod 2) → ℂ,
      (∀ x, μ x ≠ 0) ∧
      (∀ x y, pauliCocycle x y = μ (x * y) * (μ x * μ y)⁻¹)) ∧
    IsOrdinaryRep (kronRep pauliRep pauliRep) :=
  ⟨pauliRep_isProjRep, pauliCocycle_not_coboundary, kronRep_pauli_ordinary⟩

end OMA.S_arxiv_2204_10300.Part5

-- ===== Part 6 =====
/-!
# Flagship `arxiv-2204.10300` — Part 6: Complete McKay Conjecture Verification on `S_3`

This standalone module proves `part6_mckay_s3_all_primes`:
1. Constructs the 3 pairwise-orthogonal irreducible complex representations of `S_3`
   (trivial, sign, and 2-dimensional standard representation with integer entries) and
   verifies `1^2 + 1^2 + 2^2 = |S_3|`.
2. Exhibits the self-normalizing Sylow `2`-subgroup `P_2 = ⟨(0 1)⟩` of order `2`.
3. Verifies that the Sylow `3`-subgroup `A_3` is normal of order `3` with normalizer `⊤`.
-/

namespace OMA.S_arxiv_2204_10300.Part6

open OMA.S_arxiv_2204_10300

private def rep1Int (_ : Equiv.Perm (Fin 3)) : Matrix (Fin 1) (Fin 1) ℤ := 1

private def rep2Int (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 1) (Fin 1) ℤ :=
  (Equiv.Perm.sign σ : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ)

private def rep3Int (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 =>
    (if σ.symm i.castSucc = j.castSucc then (1 : ℤ) else 0) -
    (if σ.symm i.castSucc = ⟨2, by omega⟩ then (1 : ℤ) else 0)

private def castMat {ι : Type*} (M : Matrix ι ι ℤ) : Matrix ι ι ℂ :=
  M.map (Int.castRingHom ℂ)

private def rep1 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 1) (Fin 1) ℂ := castMat (rep1Int σ)
private def rep2 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 1) (Fin 1) ℂ := castMat (rep2Int σ)
private def rep3 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ := castMat (rep3Int σ)

private lemma castMat_one {ι : Type*} [DecidableEq ι] :
    castMat (1 : Matrix ι ι ℤ) = (1 : Matrix ι ι ℂ) := by
  ext i j
  simp [castMat, Matrix.one_apply]

private lemma castMat_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℤ) :
    castMat (A * B) = castMat A * castMat B := by
  ext i j
  simp [castMat, Matrix.mul_apply]

private lemma ordRep_of_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Equiv.Perm (Fin 3) → Matrix ι ι ℤ)
    (h1 : R 1 = 1)
    (hmul : ∀ σ τ, R (σ * τ) = R σ * R τ) :
    IsOrdinaryRep (fun σ => castMat (R σ)) := by
  refine ⟨fun _ _ => one_ne_zero, ?_, ?_, ?_⟩
  · intro σ
    refine ⟨castMat (R σ⁻¹), ?_, ?_⟩
    · rw [← castMat_mul, ← hmul, mul_inv_cancel, h1, castMat_one]
    · rw [← castMat_mul, ← hmul, inv_mul_cancel, h1, castMat_one]
  · dsimp only; rw [h1, castMat_one]
  · intro σ τ
    dsimp only; rw [hmul, castMat_mul, one_smul]

private lemma rep1Int_one : rep1Int 1 = 1 := rfl
private lemma rep1Int_mul : ∀ σ τ : Equiv.Perm (Fin 3), rep1Int (σ * τ) = rep1Int σ * rep1Int τ := by
  decide

private lemma rep2Int_one : rep2Int 1 = 1 := by decide
private lemma rep2Int_mul : ∀ σ τ : Equiv.Perm (Fin 3), rep2Int (σ * τ) = rep2Int σ * rep2Int τ := by
  decide

private lemma rep3Int_one : rep3Int 1 = 1 := by decide
private lemma rep3Int_mul : ∀ σ τ : Equiv.Perm (Fin 3), rep3Int (σ * τ) = rep3Int σ * rep3Int τ := by
  decide

private def intTrace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) : ℤ :=
  ∑ i : ι, A i i

private lemma charOfRep_castMat {ι : Type*} [Fintype ι]
    (R : Equiv.Perm (Fin 3) → Matrix ι ι ℤ) (σ : Equiv.Perm (Fin 3)) :
    charOfRep (fun g => castMat (R g)) σ = (intTrace (R σ) : ℂ) := by
  simp [charOfRep, matTrace, castMat, intTrace]

private lemma charInner_castMat {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (R : Equiv.Perm (Fin 3) → Matrix ι₁ ι₁ ℤ)
    (S : Equiv.Perm (Fin 3) → Matrix ι₂ ι₂ ℤ) :
    charInner (charOfRep (fun g => castMat (R g))) (charOfRep (fun g => castMat (S g))) =
      ((Fintype.card (Equiv.Perm (Fin 3)) : ℂ)⁻¹) *
        ((∑ σ : Equiv.Perm (Fin 3), intTrace (R σ) * intTrace (S σ) : ℤ) : ℂ) := by
  unfold charInner
  congr 1
  simp only [charOfRep_castMat, map_intCast, Int.cast_sum, Int.cast_mul]

private lemma inner11_int :
    (∑ σ : Equiv.Perm (Fin 3), intTrace (rep1Int σ) * intTrace (rep1Int σ)) = 6 := by decide
private lemma inner22_int :
    (∑ σ : Equiv.Perm (Fin 3), intTrace (rep2Int σ) * intTrace (rep2Int σ)) = 6 := by decide
private lemma inner33_int :
    (∑ σ : Equiv.Perm (Fin 3), intTrace (rep3Int σ) * intTrace (rep3Int σ)) = 6 := by decide
private lemma inner12_int :
    (∑ σ : Equiv.Perm (Fin 3), intTrace (rep1Int σ) * intTrace (rep2Int σ)) = 0 := by decide
private lemma inner13_int :
    (∑ σ : Equiv.Perm (Fin 3), intTrace (rep1Int σ) * intTrace (rep3Int σ)) = 0 := by decide
private lemma inner23_int :
    (∑ σ : Equiv.Perm (Fin 3), intTrace (rep2Int σ) * intTrace (rep3Int σ)) = 0 := by decide

private lemma card_s3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

private def t01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private lemma t01_sq : t01 * t01 = 1 := by decide
private lemma t01_ne_one : t01 ≠ 1 := by decide

private lemma orderOf_t01 : orderOf t01 = 2 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by rw [sq, t01_sq], fun m hm0 hm2 => ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  simpa using t01_ne_one

private lemma mem_zpowers_t01_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ Subgroup.zpowers t01 ↔ σ = 1 ∨ σ = t01 := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [← zpow_mod_orderOf, orderOf_t01]
    have hmod : k % (2 : ℕ) = 0 ∨ k % (2 : ℕ) = 1 := by omega
    rcases hmod with h0 | h1
    · left; rw [h0]; simp
    · right; rw [h1]; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma normalizer_zpowers_t01 :
    Subgroup.normalizer (Subgroup.zpowers t01 : Set (Equiv.Perm (Fin 3))) =
      Subgroup.zpowers t01 := by
  apply le_antisymm _ Subgroup.le_normalizer
  intro σ hσ
  rw [Subgroup.mem_normalizer_iff] at hσ
  have hconj : σ * t01 * σ⁻¹ ∈ Subgroup.zpowers t01 :=
    (hσ t01).mp (Subgroup.mem_zpowers t01)
  rw [mem_zpowers_t01_iff] at hconj ⊢
  have hdec : ∀ g : Equiv.Perm (Fin 3),
      (g * t01 * g⁻¹ = 1 ∨ g * t01 * g⁻¹ = t01) → (g = 1 ∨ g = t01) := by
    decide
  exact hdec σ hconj

private lemma card_a3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem part6_mckay_s3_all_primes :
    (∃ (R₁ : Equiv.Perm (Fin 3) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₂ : Equiv.Perm (Fin 3) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₃ : Equiv.Perm (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ),
        IsIrredRep R₁ ∧ IsIrredRep R₂ ∧ IsIrredRep R₃ ∧
        charInner (charOfRep R₁) (charOfRep R₂) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₃) = 0 ∧
        1 ^ 2 + 1 ^ 2 + 2 ^ 2 = Fintype.card (Equiv.Perm (Fin 3))) ∧
    (∃ P₂ : Subgroup (Equiv.Perm (Fin 3)),
        Nat.card P₂ = 2 ∧
        Subgroup.normalizer (P₂ : Set (Equiv.Perm (Fin 3))) = P₂) ∧
    ((alternatingGroup (Fin 3)).Normal ∧
        Nat.card (alternatingGroup (Fin 3)) = 3 ∧
        Subgroup.normalizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rep1, rep2, rep3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨ordRep_of_int rep1Int rep1Int_one rep1Int_mul, ?_⟩
      rw [show rep1 = fun g => castMat (rep1Int g) from rfl, charInner_castMat,
        inner11_int, card_s3]
      norm_num
    · refine ⟨ordRep_of_int rep2Int rep2Int_one rep2Int_mul, ?_⟩
      rw [show rep2 = fun g => castMat (rep2Int g) from rfl, charInner_castMat,
        inner22_int, card_s3]
      norm_num
    · refine ⟨ordRep_of_int rep3Int rep3Int_one rep3Int_mul, ?_⟩
      rw [show rep3 = fun g => castMat (rep3Int g) from rfl, charInner_castMat,
        inner33_int, card_s3]
      norm_num
    · rw [show rep1 = fun g => castMat (rep1Int g) from rfl,
        show rep2 = fun g => castMat (rep2Int g) from rfl, charInner_castMat, inner12_int]
      simp
    · rw [show rep1 = fun g => castMat (rep1Int g) from rfl,
        show rep3 = fun g => castMat (rep3Int g) from rfl, charInner_castMat, inner13_int]
      simp
    · rw [show rep2 = fun g => castMat (rep2Int g) from rfl,
        show rep3 = fun g => castMat (rep3Int g) from rfl, charInner_castMat, inner23_int]
      simp
    · rw [card_s3]; norm_num
  · refine ⟨Subgroup.zpowers t01, ?_, normalizer_zpowers_t01⟩
    rw [Nat.card_zpowers, orderOf_t01]
  · refine ⟨inferInstance, card_a3, ?_⟩
    exact Subgroup.normalizer_eq_top_iff.mpr inferInstance

end OMA.S_arxiv_2204_10300.Part6

-- ===== Part 7 =====
open scoped BigOperators

namespace OMA.S_arxiv_2204_10300.Part7

open OMA.S_arxiv_2204_10300

/-! ### Section 1: Primitive Cube Root of Unity and `A_4 → Fin 3` Quotient -/

private noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omega_sq : omega ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega, sq]
    linarith
  · simp [omega, sq]
    ring

private lemma omega_cube : omega ^ 3 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : omega ^ 3 = omega ^ 2 * omega := by ring
  rw [h2, omega_sq]
  apply Complex.ext
  · simp [omega]
    linarith
  · simp [omega]
    ring

private lemma one_add_omega_add_omega_sq : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq]
  apply Complex.ext
  · simp [omega]
    ring
  · simp [omega]

private lemma star_omega : starRingEnd ℂ omega = omega ^ 2 := by
  rw [omega_sq]
  apply Complex.ext <;> simp [omega]

private lemma star_omega_sq : starRingEnd ℂ (omega ^ 2) = omega := by
  rw [omega_sq]
  apply Complex.ext <;> simp [omega]

private lemma omega_pow_mod (n : ℕ) : omega ^ (n % 3) = omega ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]

private def a4Quot (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
  if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then 0
  else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then 1
  else 2

private lemma a4Quot_one : a4Quot (1 : Equiv.Perm (Fin 4)) = 0 := by decide

private lemma a4Quot_mul (g h : alternatingGroup (Fin 4)) :
    a4Quot (g.1 * h.1) = a4Quot g.1 + a4Quot h.1 := by
  revert g h
  decide

private lemma a4_card : Fintype.card (alternatingGroup (Fin 4)) = 12 := by decide

private lemma a4Quot_fiber_card (k : Fin 3) :
    (Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k)).card = 4 := by
  revert k
  decide

private lemma sum_over_a4Quot_fibers (f : alternatingGroup (Fin 4) → ℂ) :
    ∑ g : alternatingGroup (Fin 4), f g =
      ∑ k : Fin 3, ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k), f g := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : alternatingGroup (Fin 4) => a4Quot g.1)
    (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)]

private lemma sum_of_a4Quot_fn (h : Fin 3 → ℂ) :
    ∑ g : alternatingGroup (Fin 4), h (a4Quot g.1) = 4 * (h 0 + h 1 + h 2) := by
  rw [sum_over_a4Quot_fibers]
  have hfib : ∀ k : Fin 3,
      ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k),
        h (a4Quot g.1) = 4 * h k := by
    intro k
    calc
      ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k), h (a4Quot g.1)
          = ∑ _g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k), h k := by
              refine Finset.sum_congr rfl ?_
              intro g hg
              rw [(Finset.mem_filter.mp hg).2]
      _ = ((Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k)).card : ℂ) * h k := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * h k := by rw [a4Quot_fiber_card k]; norm_num
  simp_rw [hfib]
  rw [Fin.sum_univ_three]
  ring

/-! ### Section 2: Four Irreducible Representations of `A_4` -/

private noncomputable def a4Rep1 : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)

private noncomputable def a4Rep2 : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ :=
  fun g => (omega ^ (a4Quot g.1).val) • (1 : Matrix (Fin 1) (Fin 1) ℂ)

private noncomputable def a4Rep3 : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ :=
  fun g => (omega ^ (2 * (a4Quot g.1).val)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)

private lemma scalar_rep_isOrdinary {G : Type*} [Group G] (χ : G → ℂ)
    (h1 : χ 1 = 1) (hmul : ∀ x y : G, χ (x * y) = χ x * χ y) :
    IsOrdinaryRep (fun g : G => χ g • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  refine ⟨fun _ _ => one_ne_zero, ?_, ?_, ?_⟩
  · intro x
    refine ⟨χ x⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ), ?_, ?_⟩
    · simp [smul_smul, ← hmul, h1]
    · simp [smul_smul, ← hmul, h1]
  · simp [h1]
  · intro x y
    simp [hmul, smul_smul, mul_comm]

private lemma a4Rep1_ordinary : IsOrdinaryRep a4Rep1 :=
  ⟨fun _ _ => one_ne_zero, fun _ => ⟨1, mul_one 1, one_mul 1⟩, rfl, fun _ _ => by simp [a4Rep1]⟩

private lemma a4Rep2_ordinary : IsOrdinaryRep a4Rep2 := by
  refine scalar_rep_isOrdinary (fun g : alternatingGroup (Fin 4) => omega ^ (a4Quot g.1).val) ?_ ?_
  · show omega ^ (a4Quot (1 : Equiv.Perm (Fin 4))).val = 1
    rw [a4Quot_one]
    simp
  · intro x y
    show omega ^ (a4Quot (x.1 * y.1)).val = omega ^ (a4Quot x.1).val * omega ^ (a4Quot y.1).val
    rw [a4Quot_mul x y, Fin.val_add, omega_pow_mod, pow_add]

private lemma a4Rep3_ordinary : IsOrdinaryRep a4Rep3 := by
  refine scalar_rep_isOrdinary (fun g : alternatingGroup (Fin 4) => omega ^ (2 * (a4Quot g.1).val)) ?_ ?_
  · show omega ^ (2 * (a4Quot (1 : Equiv.Perm (Fin 4))).val) = 1
    rw [a4Quot_one]
    simp
  · intro x y
    show omega ^ (2 * (a4Quot (x.1 * y.1)).val) =
      omega ^ (2 * (a4Quot x.1).val) * omega ^ (2 * (a4Quot y.1).val)
    rw [a4Quot_mul x y, Fin.val_add, ← omega_pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      omega_pow_mod, mul_add, pow_add]

private lemma char_a4Rep1 (g : alternatingGroup (Fin 4)) : charOfRep a4Rep1 g = 1 := by
  simp [charOfRep, matTrace, a4Rep1]

private lemma char_a4Rep2 (g : alternatingGroup (Fin 4)) :
    charOfRep a4Rep2 g = omega ^ (a4Quot g.1).val := by
  simp [charOfRep, matTrace, a4Rep2]

private lemma char_a4Rep3 (g : alternatingGroup (Fin 4)) :
    charOfRep a4Rep3 g = omega ^ (2 * (a4Quot g.1).val) := by
  simp [charOfRep, matTrace, a4Rep3]

private def a4Rep4Mat (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 =>
    (if σ j.castSucc = i.castSucc then (1 : ℂ) else 0) -
    (if σ 3 = i.castSucc then (1 : ℂ) else 0)

private lemma a4Rep4Mat_one : a4Rep4Mat 1 = 1 := by
  ext i j
  simp only [a4Rep4Mat, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]
  have h3 : (3 : Fin 4) ≠ i.castSucc := by
    fin_cases i <;> decide
  have hcast : j.castSucc = i.castSucc ↔ i = j := by
    fin_cases i <;> fin_cases j <;> decide
  simp [h3, hcast]

private lemma a4Rep4Mat_mul (σ τ : Equiv.Perm (Fin 4)) :
    a4Rep4Mat (σ * τ) = a4Rep4Mat σ * a4Rep4Mat τ := by
  ext i j
  simp only [a4Rep4Mat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  have hcol : ∀ a : Fin 4,
      ∑ k : Fin 3,
        ((if σ k.castSucc = i.castSucc then (1 : ℂ) else 0) -
          (if σ 3 = i.castSucc then (1 : ℂ) else 0)) *
        (if a = k.castSucc then (1 : ℂ) else 0) =
      (if σ a = i.castSucc then (1 : ℂ) else 0) -
        (if σ 3 = i.castSucc then (1 : ℂ) else 0) := by
    intro a
    fin_cases a
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
  have hsplit :
      ∑ k : Fin 3,
        ((if σ k.castSucc = i.castSucc then (1 : ℂ) else 0) -
          (if σ 3 = i.castSucc then (1 : ℂ) else 0)) *
        ((if τ j.castSucc = k.castSucc then (1 : ℂ) else 0) -
          (if τ 3 = k.castSucc then (1 : ℂ) else 0)) =
      (∑ k : Fin 3,
        ((if σ k.castSucc = i.castSucc then (1 : ℂ) else 0) -
          (if σ 3 = i.castSucc then (1 : ℂ) else 0)) *
        (if τ j.castSucc = k.castSucc then (1 : ℂ) else 0)) -
      (∑ k : Fin 3,
        ((if σ k.castSucc = i.castSucc then (1 : ℂ) else 0) -
          (if σ 3 = i.castSucc then (1 : ℂ) else 0)) *
        (if τ 3 = k.castSucc then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hsplit, hcol (τ j.castSucc), hcol (τ 3), sub_sub_sub_cancel_right]
  rfl

private def a4Rep4 : alternatingGroup (Fin 4) → Matrix (Fin 3) (Fin 3) ℂ :=
  fun g => a4Rep4Mat g.1

private lemma a4Rep4_ordinary : IsOrdinaryRep a4Rep4 := by
  refine ⟨fun _ _ => one_ne_zero, ?_, ?_, ?_⟩
  · intro x
    refine ⟨a4Rep4 x⁻¹, ?_, ?_⟩
    · simp only [a4Rep4, ← a4Rep4Mat_mul, Subgroup.coe_inv, mul_inv_cancel, a4Rep4Mat_one]
    · simp only [a4Rep4, ← a4Rep4Mat_mul, Subgroup.coe_inv, inv_mul_cancel, a4Rep4Mat_one]
  · exact a4Rep4Mat_one
  · intro x y
    simp only [a4Rep4, Subgroup.coe_mul, one_smul]
    exact a4Rep4Mat_mul x.1 y.1

private def fixedCount (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (if σ 0 = 0 then 1 else 0) + (if σ 1 = 1 then 1 else 0) +
  (if σ 2 = 2 then 1 else 0) + (if σ 3 = 3 then 1 else 0)

private lemma char_a4Rep4 (g : alternatingGroup (Fin 4)) :
    charOfRep a4Rep4 g = (((fixedCount g.1 : ℤ) - 1 : ℤ) : ℂ) := by
  simp only [charOfRep, matTrace, a4Rep4, a4Rep4Mat, Matrix.of_apply, Fin.sum_univ_three,
    fixedCount, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hsub :
      (if g.1 3 = (3 : Fin 4) then (1 : ℂ) else 0) - 1 =
      -((if g.1 3 = (0 : Fin 4) then (1 : ℂ) else 0) +
        (if g.1 3 = (1 : Fin 4) then (1 : ℂ) else 0) +
        (if g.1 3 = (2 : Fin 4) then (1 : ℂ) else 0)) := by
    generalize g.1 3 = x
    fin_cases x <;> simp
  have hcast0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have hcast1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have hcast2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  rw [hcast0, hcast1, hcast2]
  push_cast
  rw [add_sub_assoc, hsub]
  ring

/-! ### Section 3: Character Inner Products and Irreducibility -/

private lemma a4_rep4_norm_int :
    ∑ g : alternatingGroup (Fin 4), ((fixedCount g.1 : ℤ) - 1) ^ 2 = 12 := by
  decide

private lemma a4_rep4_fiber_sum_int (k : Fin 3) :
    ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k),
      ((fixedCount g.1 : ℤ) - 1) = 0 := by
  revert k
  decide

private lemma a4_inner_11 : charInner (charOfRep a4Rep1) (charOfRep a4Rep1) = 1 := by
  unfold charInner
  rw [a4_card]
  have hs : ∑ g : alternatingGroup (Fin 4),
      charOfRep a4Rep1 g * starRingEnd ℂ (charOfRep a4Rep1 g) = 12 := by
    have h := sum_of_a4Quot_fn (fun _ => (1 : ℂ))
    simpa [char_a4Rep1] using h.trans (by norm_num)
  rw [hs]
  norm_num

private lemma a4_inner_22 : charInner (charOfRep a4Rep2) (charOfRep a4Rep2) = 1 := by
  unfold charInner
  rw [a4_card]
  have hterm : ∀ g : alternatingGroup (Fin 4),
      charOfRep a4Rep2 g * starRingEnd ℂ (charOfRep a4Rep2 g) =
        omega ^ (a4Quot g.1).val * starRingEnd ℂ (omega ^ (a4Quot g.1).val) := by
    intro g
    rw [char_a4Rep2]
  simp_rw [hterm]
  rw [sum_of_a4Quot_fn (fun k : Fin 3 => omega ^ k.val * starRingEnd ℂ (omega ^ k.val))]
  simp only [Fin.val_zero, pow_zero, map_one, mul_one, Fin.val_one, pow_one, star_omega,
    Fin.val_two, star_omega_sq]
  have h1 : omega * omega ^ 2 = 1 := by
    calc omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := omega_cube
  have h2 : omega ^ 2 * omega = 1 := by
    calc omega ^ 2 * omega = omega ^ 3 := by ring
      _ = 1 := omega_cube
  rw [h1, h2]
  norm_num

private lemma a4_inner_33 : charInner (charOfRep a4Rep3) (charOfRep a4Rep3) = 1 := by
  unfold charInner
  rw [a4_card]
  have hterm : ∀ g : alternatingGroup (Fin 4),
      charOfRep a4Rep3 g * starRingEnd ℂ (charOfRep a4Rep3 g) =
        omega ^ (2 * (a4Quot g.1).val) * starRingEnd ℂ (omega ^ (2 * (a4Quot g.1).val)) := by
    intro g
    rw [char_a4Rep3]
  simp_rw [hterm]
  rw [sum_of_a4Quot_fn (fun k : Fin 3 => omega ^ (2 * k.val) * starRingEnd ℂ (omega ^ (2 * k.val)))]
  have h4 : omega ^ 4 = omega := by
    calc omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [omega_cube, one_mul]
  simp only [Fin.val_zero, mul_zero, pow_zero, map_one, mul_one, Fin.val_one, mul_one,
    star_omega_sq, Fin.val_two, show 2 * 2 = 4 from rfl, h4, star_omega]
  have h1 : omega ^ 2 * omega = 1 := by
    calc omega ^ 2 * omega = omega ^ 3 := by ring
      _ = 1 := omega_cube
  have h2 : omega * omega ^ 2 = 1 := by
    calc omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := omega_cube
  rw [h1, h2]
  norm_num

private lemma a4_inner_44 : charInner (charOfRep a4Rep4) (charOfRep a4Rep4) = 1 := by
  unfold charInner
  rw [a4_card]
  have hs : ∑ g : alternatingGroup (Fin 4),
      charOfRep a4Rep4 g * starRingEnd ℂ (charOfRep a4Rep4 g) = 12 := by
    have hcongr : ∀ g : alternatingGroup (Fin 4),
        charOfRep a4Rep4 g * starRingEnd ℂ (charOfRep a4Rep4 g) =
          ((((fixedCount g.1 : ℤ) - 1) ^ 2 : ℤ) : ℂ) := by
      intro g
      rw [char_a4Rep4, map_intCast]
      push_cast
      ring
    simp_rw [hcongr]
    rw [← Int.cast_sum, a4_rep4_norm_int]
    norm_num
  rw [hs]
  norm_num

private lemma a4_inner_12 : charInner (charOfRep a4Rep1) (charOfRep a4Rep2) = 0 := by
  unfold charInner
  rw [a4_card]
  have hterm : ∀ g : alternatingGroup (Fin 4),
      charOfRep a4Rep1 g * starRingEnd ℂ (charOfRep a4Rep2 g) =
        starRingEnd ℂ (omega ^ (a4Quot g.1).val) := by
    intro g
    rw [char_a4Rep1, char_a4Rep2, one_mul]
  simp_rw [hterm]
  rw [sum_of_a4Quot_fn (fun k : Fin 3 => starRingEnd ℂ (omega ^ k.val))]
  simp only [Fin.val_zero, pow_zero, map_one, Fin.val_one, pow_one, star_omega,
    Fin.val_two, star_omega_sq]
  have hz : 1 + omega ^ 2 + omega = 0 := by
    calc 1 + omega ^ 2 + omega = 1 + omega + omega ^ 2 := by ring
      _ = 0 := one_add_omega_add_omega_sq
  rw [hz, mul_zero, mul_zero]

private lemma a4_inner_13 : charInner (charOfRep a4Rep1) (charOfRep a4Rep3) = 0 := by
  unfold charInner
  rw [a4_card]
  have hterm : ∀ g : alternatingGroup (Fin 4),
      charOfRep a4Rep1 g * starRingEnd ℂ (charOfRep a4Rep3 g) =
        starRingEnd ℂ (omega ^ (2 * (a4Quot g.1).val)) := by
    intro g
    rw [char_a4Rep1, char_a4Rep3, one_mul]
  simp_rw [hterm]
  rw [sum_of_a4Quot_fn (fun k : Fin 3 => starRingEnd ℂ (omega ^ (2 * k.val)))]
  have h4 : omega ^ 4 = omega := by
    calc omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [omega_cube, one_mul]
  simp only [Fin.val_zero, mul_zero, pow_zero, map_one, Fin.val_one, mul_one,
    star_omega_sq, Fin.val_two, show 2 * 2 = 4 from rfl, h4, star_omega]
  rw [one_add_omega_add_omega_sq, mul_zero, mul_zero]

private lemma a4_inner_23 : charInner (charOfRep a4Rep2) (charOfRep a4Rep3) = 0 := by
  unfold charInner
  rw [a4_card]
  have hterm : ∀ g : alternatingGroup (Fin 4),
      charOfRep a4Rep2 g * starRingEnd ℂ (charOfRep a4Rep3 g) =
        omega ^ (a4Quot g.1).val * starRingEnd ℂ (omega ^ (2 * (a4Quot g.1).val)) := by
    intro g
    rw [char_a4Rep2, char_a4Rep3]
  simp_rw [hterm]
  rw [sum_of_a4Quot_fn (fun k : Fin 3 => omega ^ k.val * starRingEnd ℂ (omega ^ (2 * k.val)))]
  have h4 : omega ^ 4 = omega := by
    calc omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [omega_cube, one_mul]
  have h24 : omega ^ 2 * omega ^ 2 = omega := by
    calc omega ^ 2 * omega ^ 2 = omega ^ 4 := by ring
      _ = omega := h4
  simp only [Fin.val_zero, pow_zero, mul_zero, map_one, mul_one, Fin.val_one, pow_one,
    star_omega_sq, Fin.val_two, show 2 * 2 = 4 from rfl, h4, star_omega, h24]
  have hz : 1 + omega * omega + omega = 0 := by
    calc 1 + omega * omega + omega = 1 + omega + omega ^ 2 := by ring
      _ = 0 := one_add_omega_add_omega_sq
  rw [hz, mul_zero, mul_zero]

private lemma a4_inner_quot_4 (h : Fin 3 → ℂ) :
    charInner (fun g : alternatingGroup (Fin 4) => h (a4Quot g.1)) (charOfRep a4Rep4) = 0 := by
  unfold charInner
  rw [sum_over_a4Quot_fibers]
  have hfib : ∀ k : Fin 3,
      ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k),
        h (a4Quot g.1) * starRingEnd ℂ (charOfRep a4Rep4 g) = 0 := by
    intro k
    calc
      ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k),
          h (a4Quot g.1) * starRingEnd ℂ (charOfRep a4Rep4 g)
          = ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k),
              h k * (((fixedCount g.1 : ℤ) - 1 : ℤ) : ℂ) := by
              refine Finset.sum_congr rfl ?_
              intro g hg
              rw [(Finset.mem_filter.mp hg).2, char_a4Rep4, map_intCast]
      _ = h k * ∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k),
              (((fixedCount g.1 : ℤ) - 1 : ℤ) : ℂ) := by
            rw [← Finset.mul_sum]
      _ = h k * ((∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 4) => a4Quot g.1 = k),
              ((fixedCount g.1 : ℤ) - 1) : ℤ) : ℂ) := by
            rw [Int.cast_sum]
      _ = 0 := by rw [a4_rep4_fiber_sum_int k, Int.cast_zero, mul_zero]
  simp_rw [hfib, Finset.sum_const_zero, mul_zero]

private lemma a4_inner_14 : charInner (charOfRep a4Rep1) (charOfRep a4Rep4) = 0 := by
  have heq : charOfRep a4Rep1 = fun g : alternatingGroup (Fin 4) => (fun _ : Fin 3 => (1 : ℂ)) (a4Quot g.1) := by
    funext g
    exact char_a4Rep1 g
  rw [heq]
  exact a4_inner_quot_4 (fun _ => 1)

private lemma a4_inner_24 : charInner (charOfRep a4Rep2) (charOfRep a4Rep4) = 0 := by
  have heq : charOfRep a4Rep2 = fun g : alternatingGroup (Fin 4) => (fun k : Fin 3 => omega ^ k.val) (a4Quot g.1) := by
    funext g
    exact char_a4Rep2 g
  rw [heq]
  exact a4_inner_quot_4 (fun k => omega ^ k.val)

private lemma a4_inner_34 : charInner (charOfRep a4Rep3) (charOfRep a4Rep4) = 0 := by
  have heq : charOfRep a4Rep3 = fun g : alternatingGroup (Fin 4) => (fun k : Fin 3 => omega ^ (2 * k.val)) (a4Quot g.1) := by
    funext g
    exact char_a4Rep3 g
  rw [heq]
  exact a4_inner_quot_4 (fun k => omega ^ (2 * k.val))

/-! ### Section 4: Self-Normalizing Sylow `3`-Subgroup of `A_4` -/

private def c3Perm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

private lemma c3Perm_mem_a4 : c3Perm ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

private def c3 : alternatingGroup (Fin 4) := ⟨c3Perm, c3Perm_mem_a4⟩

private lemma c3_cube : c3 ^ 3 = 1 := by
  apply Subtype.ext
  decide

private lemma c3_zpow_mem (k : ℤ) : c3 ^ k = 1 ∨ c3 ^ k = c3 ∨ c3 ^ k = c3 ^ 2 := by
  have hmod : c3 ^ k = c3 ^ (k % 3) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 3]
    rw [zpow_add, zpow_mul, show c3 ^ (3 : ℤ) = 1 from c3_cube, one_zpow, one_mul]
  rw [hmod]
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  interval_cases (k % 3)
  · left; rfl
  · right; left; simp
  · right; right; rfl

private lemma mem_zpowers_c3_iff (g : alternatingGroup (Fin 4)) :
    g ∈ Subgroup.zpowers c3 ↔ g = 1 ∨ g = c3 ∨ g = c3 ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact c3_zpow_mem k
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rfl⟩

private lemma card_zpowers_c3 : Nat.card (Subgroup.zpowers c3) = 3 := by
  rw [Nat.card_eq_fintype_card]
  have hfin : Fintype.card (Subgroup.zpowers c3) =
      (Finset.univ.filter (fun g : alternatingGroup (Fin 4) => g = 1 ∨ g = c3 ∨ g = c3 ^ 2)).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact Equiv.subtypeEquivRight (fun g => mem_zpowers_c3_iff g)
  rw [hfin]
  decide

private lemma normalizer_zpowers_c3 :
    Subgroup.normalizer (Subgroup.zpowers c3 : Set (alternatingGroup (Fin 4))) =
      Subgroup.zpowers c3 := by
  ext g
  constructor
  · intro hg
    rw [Subgroup.mem_normalizer_iff] at hg
    have hconj : g * c3 * g⁻¹ ∈ Subgroup.zpowers c3 :=
      (hg c3).mp (Subgroup.mem_zpowers c3)
    rw [mem_zpowers_c3_iff] at hconj ⊢
    have hdec : ∀ x : alternatingGroup (Fin 4),
        (x * c3 * x⁻¹ = 1 ∨ x * c3 * x⁻¹ = c3 ∨ x * c3 * x⁻¹ = c3 ^ 2) →
        (x = 1 ∨ x = c3 ∨ x = c3 ^ 2) := by
      decide
    exact hdec g hconj
  · intro hg
    exact Subgroup.le_normalizer hg

/-! ### Section 5: Proper Central Isomorphic Character Triple on `S_4` -/

private def s4H : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)

private lemma swap01_sq : (Equiv.swap (0 : Fin 4) 1) ^ 2 = 1 := by decide

private lemma mem_s4H_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ s4H ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    have hmod : (Equiv.swap (0 : Fin 4) 1) ^ k = (Equiv.swap (0 : Fin 4) 1) ^ (k % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 2]
      rw [zpow_add, zpow_mul, show (Equiv.swap (0 : Fin 4) 1) ^ (2 : ℤ) = 1 from swap01_sq,
        one_zpow, one_mul]
    rw [hmod]
    have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
    have h2 : k % 2 < 2 := Int.emod_lt_of_pos k (by norm_num)
    interval_cases (k % 2)
    · left; rfl
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma s4H_ne_top : s4H ≠ ⊤ := by
  intro htop
  have hmem : Equiv.swap (2 : Fin 4) 3 ∈ s4H := by
    rw [htop]
    trivial
  rw [mem_s4H_iff] at hmem
  have hne : ¬ (Equiv.swap (2 : Fin 4) 3 = 1 ∨ Equiv.swap (2 : Fin 4) 3 = Equiv.swap 0 1) := by
    decide
  exact hne hmem

private lemma a4_centralizer_eq_bot :
    Subgroup.centralizer (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = ⊥ := by
  ext σ
  rw [Subgroup.mem_bot, Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    have h1 : c3Perm * σ = σ * c3Perm := h c3Perm c3Perm_mem_a4
    have h2mem : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    have h2 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * σ =
        σ * (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) :=
      h (Equiv.swap 0 1 * Equiv.swap 2 3) h2mem
    have hdec : ∀ x : Equiv.Perm (Fin 4),
        c3Perm * x = x * c3Perm →
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * x =
          x * (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) →
        x = 1 := by
      decide
    exact hdec σ h1 h2
  · rintro rfl τ _
    simp

private lemma a4_sup_s4H_eq_top : alternatingGroup (Fin 4) ⊔ s4H = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  by_cases hsign : Equiv.Perm.sign σ = 1
  · exact Subgroup.mem_sup_left (by simpa [Equiv.Perm.mem_alternatingGroup] using hsign)
  · have hneg : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd h1 hsign
      · exact hm1
    have hprod_mem : σ * Equiv.swap 0 1 ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hneg,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
      decide
    have hswap_mem : Equiv.swap (0 : Fin 4) 1 ∈ s4H :=
      (mem_s4H_iff _).mpr (Or.inr rfl)
    have hmul : (σ * Equiv.swap 0 1) * Equiv.swap 0 1 = σ := by
      rw [mul_assoc, show Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 1 = 1 from by decide, mul_one]
    rw [← hmul]
    exact Subgroup.mul_mem_sup hprod_mem hswap_mem

private lemma trivial_associated_proj {G : Type*} [Group G] (N : Subgroup G) :
    IsAssociatedProjRep N (fun _ => (1 : ℂ))
      (fun _ : G => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => 1) := by
  refine ⟨⟨fun _ _ => one_ne_zero, fun _ => ⟨1, mul_one 1, one_mul 1⟩, rfl,
    fun _ _ => by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro _
    simp [matTrace]
  · intro _ _
    simp
  · intro _ _ _ _
    rfl
  · intro _ _
    exact ⟨1, by simp⟩

/-! ### Section 6: Public Export -/

theorem part7_mckay_a4_and_s4_central_triple :
    (∃ (R₁ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₂ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₃ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₄ : alternatingGroup (Fin 4) → Matrix (Fin 3) (Fin 3) ℂ),
        IsIrredRep R₁ ∧ IsIrredRep R₂ ∧ IsIrredRep R₃ ∧ IsIrredRep R₄ ∧
        charInner (charOfRep R₁) (charOfRep R₂) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₄) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₄) = 0 ∧
        charInner (charOfRep R₃) (charOfRep R₄) = 0 ∧
        1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 3 ^ 2 = Fintype.card (alternatingGroup (Fin 4))) ∧
    (∃ P₃ : Subgroup (alternatingGroup (Fin 4)),
        Nat.card P₃ = 3 ∧
        Subgroup.normalizer (P₃ : Set (alternatingGroup (Fin 4))) = P₃) ∧
    (let H : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (Equiv.swap 0 1);
     H ≠ ⊤ ∧
     Subgroup.centralizer (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = ⊥ ∧
     CentralTripleGe (alternatingGroup (Fin 4)) H
       (fun _ => 1) (fun _ => 1)
       (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => 1)
       (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨a4Rep1, a4Rep2, a4Rep3, a4Rep4,
      ⟨a4Rep1_ordinary, a4_inner_11⟩,
      ⟨a4Rep2_ordinary, a4_inner_22⟩,
      ⟨a4Rep3_ordinary, a4_inner_33⟩,
      ⟨a4Rep4_ordinary, a4_inner_44⟩,
      a4_inner_12, a4_inner_13, a4_inner_14,
      a4_inner_23, a4_inner_24, a4_inner_34, ?_⟩
    rw [a4_card]
    norm_num
  · exact ⟨Subgroup.zpowers c3, card_zpowers_c3, normalizer_zpowers_c3⟩
  · refine ⟨s4H_ne_top, a4_centralizer_eq_bot, ?_⟩
    refine ⟨inferInstance, a4_sup_s4H_eq_top, ?_,
      trivial_associated_proj (alternatingGroup (Fin 4)),
      trivial_associated_proj ((alternatingGroup (Fin 4)).subgroupOf s4H),
      fun _ _ => rfl,
      fun _ _ _ => ⟨1, by simp, by simp⟩⟩
    rw [a4_centralizer_eq_bot]
    exact bot_le

end OMA.S_arxiv_2204_10300.Part7

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10300.main :=
  ⟨OMA.S_arxiv_2204_10300.Part1.part1_proj_rep_cocycle_and_tensor_calculus,
   OMA.S_arxiv_2204_10300.Part2.part2_central_triple_order_and_quotient_iso,
   OMA.S_arxiv_2204_10300.Part3.part3_strong_isomorphism_and_gallagher_correspondence,
   OMA.S_arxiv_2204_10300.Part4.part4_direct_product_central_triples_and_frattini,
   OMA.S_arxiv_2204_10300.Part5.part5_nontrivial_projective_cocycle_pauli,
   OMA.S_arxiv_2204_10300.Part6.part6_mckay_s3_all_primes,
   OMA.S_arxiv_2204_10300.Part7.part7_mckay_a4_and_s4_central_triple⟩
