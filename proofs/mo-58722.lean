import OMAStatements.S_mo_58722
import Mathlib.Init

namespace OMA.P_mo_58722

open OMA.S_mo_58722

/-! ## Section 1: Slope Algebra & Rank-1 Semistability -/

private theorem slope_lt_le_trans {a b c : Int} {ra rb rc : Nat}
    (hra : 0 < ra) (hrb : 0 < rb) (hrc : 0 < rc)
    (hab : a * (rb : Int) < b * (ra : Int))
    (hbc : b * (rc : Int) ≤ c * (rb : Int)) :
    a * (rc : Int) < c * (ra : Int) := by
  have hrb_pos : (0 : Int) < (rb : Int) := Int.natCast_pos.mpr hrb
  have hra_nonneg : (0 : Int) ≤ (ra : Int) := Int.natCast_nonneg _
  have hrc_pos : (0 : Int) < (rc : Int) := Int.natCast_pos.mpr hrc
  have h1 : (a * (rb : Int)) * (rc : Int) < (b * (ra : Int)) * (rc : Int) :=
    Int.mul_lt_mul_of_pos_right hab hrc_pos
  have h2 : (b * (rc : Int)) * (ra : Int) ≤ (c * (rb : Int)) * (ra : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc hra_nonneg
  have hmid : (b * (ra : Int)) * (rc : Int) = (b * (rc : Int)) * (ra : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (ra : Int) (rc : Int), ← Int.mul_assoc]
  have hlt : (a * (rb : Int)) * (rc : Int) < (c * (rb : Int)) * (ra : Int) := by
    rw [hmid] at h1
    exact Int.lt_of_lt_of_le h1 h2
  have hlhs : (a * (rb : Int)) * (rc : Int) = (a * (rc : Int)) * (rb : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (rb : Int) (rc : Int), ← Int.mul_assoc]
  have hrhs : (c * (rb : Int)) * (ra : Int) = (c * (ra : Int)) * (rb : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (rb : Int) (ra : Int), ← Int.mul_assoc]
  rw [hlhs, hrhs] at hlt
  have _ := hra
  by_cases hle : c * (ra : Int) ≤ a * (rc : Int)
  · exfalso
    have hbad := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hrb_pos)
    omega
  · omega

private theorem slope_eq_of_add {df dk : Int} {rf rk : Nat}
    (hrf : 0 < rf) (hrk : 0 < rk)
    (heq : df * ((rf + rk : Nat) : Int) = (df + dk) * (rf : Int)) :
    df * (rk : Int) = dk * (rf : Int) := by
  have _ := hrf
  have _ := hrk
  have hcast : ((rf + rk : Nat) : Int) = (rf : Int) + (rk : Int) := by omega
  rw [hcast, Int.mul_add, Int.add_mul] at heq
  omega

private theorem slope_le_cancel {df dk dq : Int} {rf rq rk : Nat}
    (hrk : 0 < rk)
    (h1 : df * (rk : Int) = dk * (rf : Int))
    (h2 : dk * (rq : Int) ≤ dq * (rk : Int)) :
    df * (rq : Int) ≤ dq * (rf : Int) := by
  have hrk_pos : (0 : Int) < (rk : Int) := Int.natCast_pos.mpr hrk
  have hrq_nonneg : (0 : Int) ≤ (rq : Int) := Int.natCast_nonneg _
  have hrf_nonneg : (0 : Int) ≤ (rf : Int) := Int.natCast_nonneg _
  have ha : (df * (rk : Int)) * (rq : Int) = (dk * (rf : Int)) * (rq : Int) :=
    congrArg (· * (rq : Int)) h1
  have hb : (dk * (rq : Int)) * (rf : Int) ≤ (dq * (rk : Int)) * (rf : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 hrf_nonneg
  have hm1 : (dk * (rf : Int)) * (rq : Int) = (dk * (rq : Int)) * (rf : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (rf : Int) (rq : Int), ← Int.mul_assoc]
  have hm2 : (df * (rk : Int)) * (rq : Int) = (df * (rq : Int)) * (rk : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (rk : Int) (rq : Int), ← Int.mul_assoc]
  have hm3 : (dq * (rk : Int)) * (rf : Int) = (dq * (rf : Int)) * (rk : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (rk : Int) (rf : Int), ← Int.mul_assoc]
  rw [hm1] at ha
  rw [hm2] at ha
  rw [hm3] at hb
  have hle : (df * (rq : Int)) * (rk : Int) ≤ (dq * (rf : Int)) * (rk : Int) := by
    rw [ha]; exact hb
  have _ := hrq_nonneg
  by_cases hgt : dq * (rf : Int) < df * (rq : Int)
  · exfalso
    have hbad := Int.mul_lt_mul_of_pos_right hgt hrk_pos
    omega
  · omega

private theorem rank_one_semistable (C : SlopeCategory) (L : C.Obj) (h : C.rk L = 1) :
    IsSemistable C L := by
  refine ⟨by omega, fun A B hex hA hB => ?_⟩
  have hadd := C.rk_add hex
  omega

private theorem twoStepHN_unique_aux (C : SlopeCategory) (E F₁ Q₁ F₂ Q₂ : C.Obj)
    (h1 : IsTwoStepHN C E F₁ Q₁) (h2 : IsTwoStepHN C E F₂ Q₂)
    (hle : slopeLe C F₂ F₁) :
    C.rk F₁ = C.rk F₂ ∧ C.deg F₁ = C.deg F₂ := by
  rcases h1 with ⟨hex1, hssF1, hssQ1, hlt1⟩
  rcases h2 with ⟨hex2, hssF2, hssQ2, hlt2⟩
  have hltQ2F1 : slopeLt C Q₂ F₁ :=
    slope_lt_le_trans hssQ2.1 hssF2.1 hssF1.1 hlt2 hle
  cases C.hn_sub_compat hex1 hex2 hssF1.1 hssQ1.1 hssF2.1 hssQ2.1
    hssF1.2 hssQ2.2 hltQ2F1 with
  | inl heq => exact heq
  | inr hsub =>
    exfalso
    rcases hsub with ⟨hrk_lt, K, hexK1, hexK2⟩
    have hrkK : 0 < C.rk K := by
      have := C.rk_add hexK1
      omega
    have hle12 : slopeLe C F₁ F₂ := hssF2.2 F₁ K hexK1 hssF1.1 hrkK
    have heq12 : C.deg F₁ * (C.rk F₂ : Int) = C.deg F₂ * (C.rk F₁ : Int) := by
      have ha : C.deg F₁ * (C.rk F₂ : Int) ≤ C.deg F₂ * (C.rk F₁ : Int) := hle12
      have hb : C.deg F₂ * (C.rk F₁ : Int) ≤ C.deg F₁ * (C.rk F₂ : Int) := hle
      omega
    have hrk_addK := C.rk_add hexK1
    have hdeg_addK := C.deg_add hexK1
    rw [hrk_addK, hdeg_addK] at heq12
    have hslopeK := slope_eq_of_add hssF1.1 hrkK heq12
    have hleKQ1 : slopeLe C K Q₁ := hssQ1.2 K Q₂ hexK2 hrkK hssQ2.1
    have hleF1Q1 : slopeLe C F₁ Q₁ := slope_le_cancel hrkK hslopeK hleKQ1
    have : C.deg F₁ * (C.rk Q₁ : Int) ≤ C.deg Q₁ * (C.rk F₁ : Int) := hleF1Q1
    have : C.deg Q₁ * (C.rk F₁ : Int) < C.deg F₁ * (C.rk Q₁ : Int) := hlt1
    omega

private theorem twoStepHN_unique (C : SlopeCategory) (E F₁ Q₁ F₂ Q₂ : C.Obj)
    (h1 : IsTwoStepHN C E F₁ Q₁) (h2 : IsTwoStepHN C E F₂ Q₂) :
    C.rk F₁ = C.rk F₂ ∧ C.deg F₁ = C.deg F₂ := by
  by_cases hle : slopeLe C F₂ F₁
  · exact twoStepHN_unique_aux C E F₁ Q₁ F₂ Q₂ h1 h2 hle
  · have hle' : slopeLe C F₁ F₂ := by
      unfold slopeLe at hle ⊢
      omega
    have hsym := twoStepHN_unique_aux C E F₂ Q₂ F₁ Q₁ h2 h1 hle'
    exact ⟨hsym.1.symm, hsym.2.symm⟩

private theorem hasHNRanks_not_semistable (C : SlopeCategory) (E : C.Obj) (r₁ r₂ : Nat)
    (h : HasHNRanks C E r₁ r₂) : ¬ IsSemistable C E := by
  rintro ⟨_, hss⟩
  rcases h with ⟨F, Q, ⟨hex, hssF, hssQ, hlt⟩, _, _⟩
  have hle := hss F Q hex hssF.1 hssQ.1
  have hrk := C.rk_add hex
  have hdeg := C.deg_add hex
  unfold slopeLe at hle
  unfold slopeLt at hlt
  rw [hrk, hdeg] at hle
  have hcast : ((C.rk F + C.rk Q : Nat) : Int) = (C.rk F : Int) + (C.rk Q : Int) := by omega
  rw [hcast, Int.mul_add, Int.add_mul] at hle
  omega

/-! ## Section 2: Concrete Split-Bundle Semistability & Witnesses -/

private theorem split_const_sum (a : Int) (l : List Int) (hall : ∀ y ∈ l, y = a) :
    intListSum l = a * (l.length : Int) := by
  induction l with
  | nil => simp [intListSum]
  | cons x xs ih =>
    dsimp [intListSum, List.length]
    have hx : x = a := hall x List.mem_cons_self
    have hxs := ih (fun w hw => hall w (List.mem_cons_of_mem x hw))
    rw [hx, hxs, Int.mul_add, Int.mul_one]
    omega

private theorem split_mem_of_sub {A E B : List Int} (hex : SplitShortExact A E B) :
    ∀ x ∈ A, x ∈ E := by
  intro x hx
  have hpos : 0 < countInt x A := by
    clear hex B
    induction A with
    | nil => cases hx
    | cons y ys ih =>
      dsimp [countInt]
      cases hx with
      | head => simp
      | tail _ hmem =>
        by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy]; exact ih hmem
  have hE : 0 < countInt x E := by
    have := hex x
    omega
  clear hex hx hpos
  induction E with
  | nil => simp [countInt] at hE
  | cons z zs ih =>
    dsimp [countInt] at hE
    by_cases hxz : x = z
    · subst hxz; exact List.mem_cons_self
    · simp [hxz] at hE
      exact List.mem_cons_of_mem z (ih hE)

private theorem split_const_semistable (a : Int) (l : List Int) (hl : 0 < l.length)
    (hall : ∀ y ∈ l, y = a) : IsSemistable splitSlopeCat l := by
  refine ⟨hl, fun A B hex _ _ => ?_⟩
  let A' : List Int := A
  let B' : List Int := B
  have hex' : SplitShortExact A' l B' := hex
  have hA_all : ∀ y ∈ A', y = a := fun y hy => hall y (split_mem_of_sub hex' y hy)
  have hsA : intListSum A' = a * (A'.length : Int) := split_const_sum a A' hA_all
  have hsL : intListSum l = a * (l.length : Int) := split_const_sum a l hall
  change intListSum A' * (l.length : Int) ≤ intListSum l * (A'.length : Int)
  rw [hsA, hsL, Int.mul_assoc, Int.mul_comm (A'.length : Int) (l.length : Int), ← Int.mul_assoc]
  exact Int.le_refl _

/-! ## Section 3: Main Proof -/

private theorem main_proof :
    (∀ (C : SlopeCategory) (L : C.Obj), C.rk L = 1 → IsSemistable C L) ∧
    (∀ (C : SlopeCategory) (E F₁ Q₁ F₂ Q₂ : C.Obj),
      IsTwoStepHN C E F₁ Q₁ → IsTwoStepHN C E F₂ Q₂ →
      C.rk F₁ = C.rk F₂ ∧ C.deg F₁ = C.deg F₂) ∧
    (∀ (C : SlopeCategory) (E : C.Obj) (r₁ r₂ : Nat),
      HasHNRanks C E r₁ r₂ → ¬ IsSemistable C E) ∧
    (∀ (C : SlopeCategory) (E : C.Obj), C.rk E = 4 →
      (HasHNRanks C E 3 1 ↔
        ∃ F L, C.ShortExact F E L ∧ C.rk F = 3 ∧ C.rk L = 1 ∧
          IsSemistable C F ∧ 4 * C.deg F > 3 * C.deg E) ∧
      (HasHNRanks C E 1 3 ↔
        ∃ L Q, C.ShortExact L E Q ∧ C.rk L = 1 ∧ C.rk Q = 3 ∧
          IsSemistable C Q ∧ 4 * C.deg L > C.deg E) ∧
      (HasHNRanks C E 2 2 ↔
        ∃ F Q, C.ShortExact F E Q ∧ C.rk F = 2 ∧ C.rk Q = 2 ∧
          IsSemistable C F ∧ IsSemistable C Q ∧ 2 * C.deg F > C.deg E)) ∧
    (HasHNRanks splitSlopeCat ([1, 1, 1, 0] : List Int) 3 1 ∧
      HasHNRanks splitSlopeCat ([1, 1, 0, 0] : List Int) 2 2 ∧
      HasHNRanks splitSlopeCat ([1, 0, 0, 0] : List Int) 1 3) := by
  refine ⟨rank_one_semistable, twoStepHN_unique, hasHNRanks_not_semistable, ?_, ?_⟩
  · -- (2) Explicit criteria for (3,1), (1,3), (2,2)
    intro C E hE
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨F, L, ⟨hex, hssF, _, hlt⟩, hrF, hrL⟩
        refine ⟨F, L, hex, hrF, hrL, hssF, ?_⟩
        have hdeg := C.deg_add hex
        unfold slopeLt at hlt
        rw [hrF, hrL] at hlt
        omega
      · rintro ⟨F, L, hex, hrF, hrL, hssF, hdeg_ineq⟩
        refine ⟨F, L, ⟨hex, hssF, rank_one_semistable C L hrL, ?_⟩, hrF, hrL⟩
        have hdeg := C.deg_add hex
        unfold slopeLt
        rw [hrF, hrL]
        omega
    · constructor
      · rintro ⟨L, Q, ⟨hex, _, hssQ, hlt⟩, hrL, hrQ⟩
        refine ⟨L, Q, hex, hrL, hrQ, hssQ, ?_⟩
        have hdeg := C.deg_add hex
        unfold slopeLt at hlt
        rw [hrL, hrQ] at hlt
        omega
      · rintro ⟨L, Q, hex, hrL, hrQ, hssQ, hdeg_ineq⟩
        refine ⟨L, Q, ⟨hex, rank_one_semistable C L hrL, hssQ, ?_⟩, hrL, hrQ⟩
        have hdeg := C.deg_add hex
        unfold slopeLt
        rw [hrL, hrQ]
        omega
    · constructor
      · rintro ⟨F, Q, ⟨hex, hssF, hssQ, hlt⟩, hrF, hrQ⟩
        refine ⟨F, Q, hex, hrF, hrQ, hssF, hssQ, ?_⟩
        have hdeg := C.deg_add hex
        unfold slopeLt at hlt
        rw [hrF, hrQ] at hlt
        omega
      · rintro ⟨F, Q, hex, hrF, hrQ, hssF, hssQ, hdeg_ineq⟩
        refine ⟨F, Q, ⟨hex, hssF, hssQ, ?_⟩, hrF, hrQ⟩
        have hdeg := C.deg_add hex
        unfold slopeLt
        rw [hrF, hrQ]
        omega
  · -- (3) Concrete split-bundle realizations on ℙ²
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨[1, 1, 1], [0], ⟨?_, ?_, ?_, ?_⟩, rfl, rfl⟩
      · intro x; dsimp [countInt]; by_cases hx1 : x = 1 <;> by_cases hx0 : x = 0 <;> simp [hx1, hx0]
      · exact split_const_semistable 1 [1, 1, 1] (by decide) (fun y hy => by simp at hy; exact hy)
      · exact rank_one_semistable splitSlopeCat [0] rfl
      · dsimp [slopeLt, splitSlopeCat, intListSum]; omega
    · refine ⟨[1, 1], [0, 0], ⟨?_, ?_, ?_, ?_⟩, rfl, rfl⟩
      · intro x; dsimp [countInt]; by_cases hx1 : x = 1 <;> by_cases hx0 : x = 0 <;> simp [hx1, hx0]
      · exact split_const_semistable 1 [1, 1] (by decide) (fun y hy => by simp at hy; exact hy)
      · exact split_const_semistable 0 [0, 0] (by decide) (fun y hy => by simp at hy; exact hy)
      · dsimp [slopeLt, splitSlopeCat, intListSum]; omega
    · refine ⟨[1], [0, 0, 0], ⟨?_, ?_, ?_, ?_⟩, rfl, rfl⟩
      · intro x; dsimp [countInt]; by_cases hx1 : x = 1 <;> by_cases hx0 : x = 0 <;> simp [hx1, hx0]
      · exact rank_one_semistable splitSlopeCat [1] rfl
      · exact split_const_semistable 0 [0, 0, 0] (by decide) (fun y hy => by simp at hy; exact hy)
      · dsimp [slopeLt, splitSlopeCat, intListSum]; omega

end OMA.P_mo_58722

theorem OMA.solution : type_of% @OMA.S_mo_58722.main := OMA.P_mo_58722.main_proof
