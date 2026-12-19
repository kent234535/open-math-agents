import OMAStatements.S_mo_284348
import Mathlib.Tactic.Ring

open OMA.S_mo_284348

private theorem formula {n : ℕ} (hn : n ≤ 2) (A : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    (1 - t • A).det = 1 - A.trace * t + (if n = 2 then A.det else 0) * t^2 := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl|rfl|rfl
  · simp [Matrix.det_isEmpty, Matrix.trace_eq_zero_of_isEmpty]
  · simp [Matrix.trace_fin_one, mul_comm]
  · simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_284348.main := by
  intro V _ _ _ hV ι I N F conj mon
  obtain ⟨c,hc⟩ := mon
  let W := fixedKernel I N
  have stable (x : V) (h : x ∈ W) : F x ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [hc, h.1, map_zero, smul_zero]
    · intro i
      obtain ⟨j,hj⟩ := conj i
      rw [hj,h.2 j]
  let f : W →ₗ[ℂ] W := F.toLinearMap.restrict stable
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (F.injective (congrArg Subtype.val e))
  let T := LinearEquiv.ofBijective f (LinearMap.injective_iff_surjective.mp inj |>
    fun surj => ⟨inj,surj⟩)
  refine ⟨T,fun _ => rfl,?_⟩
  intro n b A
  have hn : Module.finrank ℂ W = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hle : n ≤ 2 := hn ▸ hV ▸ W.finrank_le
  have hdet : A.det ≠ 0 := by
    dsimp only [A]
    rw [LinearMap.det_toMatrix]
    exact T.isUnit_det'.ne_zero
  refine ⟨hle,?_,hdet,formula hle A,?_,?_⟩
  · rw [← hn, ← hV, ← Submodule.eq_top_iff_finrank_eq]
    constructor
    · intro h
      have mem (x : V) : x ∈ W := by rw [h]; exact Submodule.mem_top
      exact ⟨LinearMap.ext fun x => (mem x).1, fun i => LinearMap.ext fun x => (mem x).2 i⟩
    · rintro ⟨e,h⟩
      apply top_unique
      intro x _
      exact ⟨by rw [e]; rfl, fun i => by rw [h]; rfl⟩
  · rintro rfl
    exact Matrix.trace_eq_zero_of_isEmpty _
  · rintro rfl
    rwa [Matrix.trace_fin_one, ← Matrix.det_fin_one A]
