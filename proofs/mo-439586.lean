import OMAStatements.S_mo_439586

open OMA.S_mo_439586

theorem OMA.solution : type_of% @OMA.S_mo_439586.main := by
  intro G ι X _ _ _ chart N Ω chartInjective _ omegaInReference normalizes
  have sectorSubset (v w : ι → ℝ) :
      sector chart w ⊆ sector chart v ↔ ∀ i, v i ≤ w i := by
    constructor
    · intro included i
      by_contra! hi
      let x : ι → ℝ := fun k => w k + (v i - w i) / 2
      have hx : chart x ∈ sector chart w :=
        ⟨x, fun k => by dsimp [x]; linarith, rfl⟩
      obtain ⟨y, hy, hxy⟩ := included hx
      have hcoord : v i < x i :=
        (chartInjective hxy) ▸ (show v i < y i from hy i)
      dsimp [x] at hcoord
      linarith
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, fun i => lt_of_le_of_lt (h i) (hy i), rfl⟩
  have fixerBridge (v : ι → ℝ) (b : G) :
      b ∈ directionFixers chart ↔
        ∃ w, sector chart w ⊆ sector chart v ∧ b ∈ fixer (sector chart w) := by
    change (b ∈ ⋃ u, fixer (sector chart u)) ↔ _
    constructor
    · intro hb
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hb
      let w : ι → ℝ := fun i => max (u i) (v i)
      have insideU : sector chart w ⊆ sector chart u :=
        (sectorSubset u w).2 fun _ => le_max_left _ _
      have insideV : sector chart w ⊆ sector chart v :=
        (sectorSubset v w).2 fun _ => le_max_right _ _
      exact ⟨w, insideV, fun x hx => hu x (insideU hx)⟩
    · rintro ⟨w, _, hw⟩
      exact Set.mem_iUnion.mpr ⟨w, hw⟩
  refine ⟨sectorSubset, fixerBridge, ?_⟩
  intro decompose C hC
  obtain ⟨⟨g, v⟩, rfl⟩ := hC
  obtain ⟨p, hp, n, hn, b, hb, hgnb⟩ := decompose g
  obtain ⟨w, hwv, hbw⟩ := (fixerBridge v b).mp hb
  refine ⟨translate p (Set.range chart), ⟨p, rfl⟩, ?_,
    translate g (sector chart w), ⟨(g, w), rfl⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨x, omegaInReference hx, hp x hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hwv hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxA : x ∈ Set.range chart := by
      obtain ⟨y, _, rfl⟩ := hx
      exact ⟨y, rfl⟩
    have hnx : n • x ∈ Set.range chart := by
      rw [← normalizes n hn]
      exact ⟨x, hxA, rfl⟩
    refine ⟨n • x, hnx, ?_⟩
    change p • (n • x) = g • x
    rw [hgnb, mul_smul, mul_smul, hbw x hx]
