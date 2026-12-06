import OMAStatements.S_mo_162178
import Mathlib

/-!
# Proof of MathOverflow 162178: Enumerating lattice subpolytopes without duplicates

Given a convex lattice polytope `P = hull S` with `S` its full set of lattice points:
1. Full-dimensional contained lattice polytopes `K` correspond bijectively via `B ↦ hull B`
   to `fullClosed S B` subsets (with inverse `K ↦ S ∩ K`).
2. When `B ⊊ S` is `fullClosed`, choosing `x ∈ S \ B` minimal with respect to the partial
   order `y ≤ x ↔ y ∈ hull (insert x B)` ensures `hull (insert x B) ∩ S = insert x B`,
   giving a canonical parent insertion tree of exact depth `S.card - B.card`.
-/

namespace OMA.Mo162178

open Set OMA.S_mo_162178
open scoped Classical

private lemma contained_of_fullClosed {d : ℕ} {S B : Finset (Space d)}
    (hS : ∀ x, x ∈ S ↔ integral x ∧ x ∈ hull S) (hB : fullClosed S B) :
    contained S (hull B) := by
  refine ⟨convexHull_mono (Finset.coe_subset.mpr hB.1), ?_, B, ?_, rfl⟩
  · change affineSpan ℝ (convexHull ℝ (B : Set (Space d))) = spanPts S
    rw [affineSpan_convexHull]
    exact hB.2.2
  · intro v hv
    exact ((hS v).mp (hB.1 hv)).1

private lemma fullClosed_filter_of_contained {d : ℕ} {S : Finset (Space d)}
    (hS : ∀ x, x ∈ S ↔ integral x ∧ x ∈ hull S) {K : Set (Space d)}
    (hK : contained S K) :
    let B := S.filter (fun x => x ∈ K)
    fullClosed S B ∧ hull B = K := by
  rcases hK with ⟨hK_sub, hK_span, V, hV_int, rfl⟩
  let B := S.filter (fun x => x ∈ hull V)
  have hVB : (V : Set (Space d)) ⊆ B := by
    intro v hv
    have hvh : v ∈ hull V := subset_convexHull ℝ (V : Set (Space d)) hv
    have hvS : v ∈ S := (hS v).mpr ⟨hV_int v hv, hK_sub hvh⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hvS, hvh⟩)
  have hB_eq : hull B = hull V := by
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ (V : Set (Space d)))
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · exact convexHull_mono hVB
  refine ⟨⟨Finset.filter_subset _ S, ?_, ?_⟩, hB_eq⟩
  · intro x hxS hxB
    rw [hB_eq] at hxB
    exact Finset.mem_filter.mpr ⟨hxS, hxB⟩
  · change affineSpan ℝ (B : Set (Space d)) = spanPts S
    rw [← affineSpan_convexHull (B : Set (Space d))]
    change affineSpan ℝ (hull B) = spanPts S
    rw [hB_eq]
    exact hK_span

private def joinSet {d : ℕ} (x : Space d) (C : Set (Space d)) : Set (Space d) :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ b ∈ C, z = t • x + (1 - t) • b}

private lemma hull_insert_subset_joinSet {d : ℕ} (x : Space d) (B : Finset (Space d))
    (hBne : (hull B).Nonempty) :
    hull (insert x B) ⊆ joinSet x (hull B) := by
  apply convexHull_min
  · intro z hz
    rcases Finset.mem_coe.mp hz |> Finset.mem_insert.mp with rfl | hzB
    · rcases hBne with ⟨b₀, hb₀⟩
      exact ⟨1, zero_le_one, le_rfl, b₀, hb₀, by simp⟩
    · exact ⟨0, le_rfl, zero_le_one, z, subset_convexHull ℝ (B : Set (Space d)) hzB, by simp⟩
  · apply convex_iff_forall_pos.mpr
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases hz₁ with ⟨t₁, ht₁0, ht₁1, b₁, hb₁, rfl⟩
    rcases hz₂ with ⟨t₂, ht₂0, ht₂1, b₂, hb₂, rfl⟩
    let t : ℝ := a * t₁ + b * t₂
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by nlinarith
    have h1t : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by linarith
    by_cases hzero : 1 - t = 0
    · have ha1 : a * (1 - t₁) = 0 := by nlinarith
      have hb1 : b * (1 - t₂) = 0 := by nlinarith
      have ht₁_eq : t₁ = 1 := by nlinarith
      have ht₂_eq : t₂ = 1 := by nlinarith
      rcases hBne with ⟨b₀, hb₀⟩
      refine ⟨1, zero_le_one, le_rfl, b₀, hb₀, ?_⟩
      rw [ht₁_eq, ht₂_eq]
      simp [sub_self]
      have : a • x + b • x = (a + b) • x := by module
      rw [this, hab, one_smul]
    · have hpos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
      let w₁ : ℝ := a * (1 - t₁) / (1 - t)
      let w₂ : ℝ := b * (1 - t₂) / (1 - t)
      have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg ha.le (by linarith)) hpos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hb.le (by linarith)) hpos.le
      have hwsum : w₁ + w₂ = 1 := by
        dsimp [w₁, w₂]
        field_simp [hzero]
        linarith
      have hb' : w₁ • b₁ + w₂ • b₂ ∈ hull B :=
        (convex_convexHull ℝ (B : Set (Space d))) hb₁ hb₂ hw₁ hw₂ hwsum
      refine ⟨t, ht0, ht1, w₁ • b₁ + w₂ • b₂, hb', ?_⟩
      have hs₁ : (1 - t) * w₁ = a * (1 - t₁) := by
        dsimp [w₁]
        field_simp [hzero]
      have hs₂ : (1 - t) * w₂ = b * (1 - t₂) := by
        dsimp [w₂]
        field_simp [hzero]
      calc a • (t₁ • x + (1 - t₁) • b₁) + b • (t₂ • x + (1 - t₂) • b₂)
          = (a * t₁ + b * t₂) • x + (a * (1 - t₁)) • b₁ + (b * (1 - t₂)) • b₂ := by module
        _ = t • x + ((1 - t) * w₁) • b₁ + ((1 - t) * w₂) • b₂ := by rw [← hs₁, ← hs₂]
        _ = t • x + (1 - t) • (w₁ • b₁ + w₂ • b₂) := by module

private lemma antisymm_hull_insert {d : ℕ} {S B : Finset (Space d)}
    (hB : fullClosed S B) (hBne : (hull B).Nonempty)
    {x y : Space d} (hxT : x ∈ S \ B) (hyT : y ∈ S \ B)
    (hyx : y ∈ hull (insert x B)) (hxy : x ∈ hull (insert y B)) :
    y = x := by
  have hxS : x ∈ S := (Finset.mem_sdiff.mp hxT).1
  have hxB : x ∉ B := (Finset.mem_sdiff.mp hxT).2
  have hyS : y ∈ S := (Finset.mem_sdiff.mp hyT).1
  have hyB : y ∉ B := (Finset.mem_sdiff.mp hyT).2
  rcases hull_insert_subset_joinSet x B hBne hyx with ⟨t, ht0, ht1, b₁, hb₁, hy_eq⟩
  rcases hull_insert_subset_joinSet y B hBne hxy with ⟨s, hs0, hs1, b₂, hb₂, hx_eq⟩
  have htpos : 0 < t := by
    by_contra hle
    have ht_zero : t = 0 := le_antisymm (not_lt.mp hle) ht0
    rw [ht_zero, zero_smul, zero_add, sub_zero, one_smul] at hy_eq
    exact hyB (hB.2.1 y hyS (hy_eq ▸ hb₁))
  have hspos : 0 < s := by
    by_contra hle
    have hs_zero : s = 0 := le_antisymm (not_lt.mp hle) hs0
    rw [hs_zero, zero_smul, zero_add, sub_zero, one_smul] at hx_eq
    exact hxB (hB.2.1 x hxS (hx_eq ▸ hb₂))
  have hst1 : s * t = 1 := by
    by_contra hne
    have hst_le : s * t ≤ 1 := by nlinarith
    have hst_lt : s * t < 1 := lt_of_le_of_ne hst_le hne
    have hden : 0 < 1 - s * t := by linarith
    let c₁ : ℝ := s * (1 - t) / (1 - s * t)
    let c₂ : ℝ := (1 - s) / (1 - s * t)
    have hc₁ : 0 ≤ c₁ := div_nonneg (mul_nonneg hs0 (by linarith)) hden.le
    have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) hden.le
    have hcsum : c₁ + c₂ = 1 := by
      dsimp [c₁, c₂]
      field_simp [hden.ne']
      ring
    have hx_in : c₁ • b₁ + c₂ • b₂ ∈ hull B :=
      (convex_convexHull ℝ (B : Set (Space d))) hb₁ hb₂ hc₁ hc₂ hcsum
    have hcomb : x = c₁ • b₁ + c₂ • b₂ := by
      have hx1 : (1 - s * t) • x = (s * (1 - t)) • b₁ + (1 - s) • b₂ := by
        calc (1 - s * t) • x
            = x - (s * t) • x := by module
          _ = (s • y + (1 - s) • b₂) - (s * t) • x := by
              conv_lhs => arg 1; rw [hx_eq]
          _ = (s • (t • x + (1 - t) • b₁) + (1 - s) • b₂) - (s * t) • x := by rw [hy_eq]
          _ = (s * (1 - t)) • b₁ + (1 - s) • b₂ := by module
      have hs1 : (1 - s * t) * c₁ = s * (1 - t) := by
        dsimp [c₁]
        field_simp [hden.ne']
      have hs2 : (1 - s * t) * c₂ = 1 - s := by
        dsimp [c₂]
        field_simp [hden.ne']
      have hx2 : (1 - s * t) • x = (1 - s * t) • (c₁ • b₁ + c₂ • b₂) := by
        rw [hx1, ← hs1, ← hs2]
        module
      exact smul_right_injective (Space d) hden.ne' hx2
    exact hxB (hB.2.1 x hxS (hcomb ▸ hx_in))
  have ht_one : t = 1 := by nlinarith
  rw [ht_one, one_smul, sub_self, zero_smul, add_zero] at hy_eq
  exact hy_eq

private lemma exists_closed_insert {d : ℕ} {S B : Finset (Space d)}
    (hB : fullClosed S B) (hne : B ≠ S) :
    ∃ x ∈ S \ B, fullClosed S (insert x B) := by
  let T := S \ B
  have hTne : T.Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hSB
    exact hne (Finset.Subset.antisymm hB.1 hSB)
  have hBne : (hull B).Nonempty := by
    by_cases hBe : B = ∅
    · rcases hTne with ⟨s, hs⟩
      have hsS : s ∈ S := (Finset.mem_sdiff.mp hs).1
      have hsSpan : s ∈ spanPts S := subset_affineSpan ℝ (S : Set (Space d)) hsS
      rw [← hB.2.2, hBe] at hsSpan
      dsimp [spanPts] at hsSpan
      rw [Finset.coe_empty] at hsSpan
      have hle : affineSpan ℝ (∅ : Set (Space d)) ≤ ⊥ := affineSpan_le.mpr (Set.empty_subset _)
      exact False.elim (hle hsSpan)
    · rcases Finset.nonempty_iff_ne_empty.mpr hBe with ⟨b, hb⟩
      exact ⟨b, subset_convexHull ℝ (B : Set (Space d)) hb⟩
  let below : Space d → Finset (Space d) := fun x => T.filter (fun y => y ∈ hull (insert x B))
  rcases T.exists_min_image (fun x => (below x).card) hTne with ⟨x, hxT, hmin⟩
  refine ⟨x, hxT, ?_⟩
  have hsub : insert x B ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxT).1, hB.1⟩
  refine ⟨hsub, ?_, ?_⟩
  · intro y hyS hyhull
    by_cases hyB : y ∈ B
    · exact Finset.mem_insert_of_mem hyB
    · have hyT : y ∈ T := Finset.mem_sdiff.mpr ⟨hyS, hyB⟩
      have hbelow_sub : below y ⊆ below x := by
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        have hiy_sub : hull (insert y B) ⊆ hull (insert x B) := by
          dsimp [hull]
          rw [Finset.coe_insert]
          apply convexHull_min _ (convex_convexHull ℝ ((insert x B : Finset (Space d)) : Set (Space d)))
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hwB
          · exact hyhull
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hwB)))
        exact hiy_sub hz.2
      have hbelow_eq : below y = below x :=
        Finset.eq_of_subset_of_card_le hbelow_sub (hmin y hyT)
      have hx_in_below : x ∈ below x :=
        Finset.mem_filter.mpr ⟨hxT, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self x B))⟩
      rw [← hbelow_eq, Finset.mem_filter] at hx_in_below
      have hy_eq_x : y = x :=
        antisymm_hull_insert hB hBne hxT hyT hyhull hx_in_below.2
      exact hy_eq_x ▸ Finset.mem_insert_self x B
  · apply le_antisymm
    · exact affineSpan_mono ℝ (Finset.coe_subset.mpr hsub)
    · rw [← hB.2.2]
      exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.subset_insert x B))

theorem main : type_of% @OMA.S_mo_162178.main := by
  intro d S hS
  constructor
  · refine ⟨Equiv.ofBijective
      (fun B => ⟨hull B.val, contained_of_fullClosed hS B.2⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro B₁ B₂ h
      have heq : hull B₁.val = hull B₂.val := congrArg Subtype.val h
      apply Subtype.ext
      apply Finset.ext
      intro x
      constructor
      · intro hx
        have hxS : x ∈ S := B₁.2.1 hx
        have hxH : x ∈ hull B₂.val := heq ▸ subset_convexHull ℝ (B₁.val : Set (Space d)) hx
        exact B₂.2.2.1 x hxS hxH
      · intro hx
        have hxS : x ∈ S := B₂.2.1 hx
        have hxH : x ∈ hull B₁.val := heq.symm ▸ subset_convexHull ℝ (B₂.val : Set (Space d)) hx
        exact B₁.2.2.1 x hxS hxH
    · intro ⟨K, hK⟩
      rcases fullClosed_filter_of_contained hS hK with ⟨hB, hB_eq⟩
      exact ⟨⟨S.filter (fun x => x ∈ K), hB⟩, Subtype.ext hB_eq⟩
  · let step : {B // fullClosed S B} → {B // fullClosed S B} := fun B =>
      if h : B.val = S then B
      else
        let ex := exists_closed_insert B.2 h
        ⟨insert (Classical.choose ex) B.val, (Classical.choose_spec ex).2⟩
    refine ⟨step, ?_, ?_, ?_⟩
    · intro B hBS
      dsimp [step]
      rw [dif_pos hBS]
      exact hBS
    · intro B hBne
      dsimp [step]
      rw [dif_neg hBne]
      let ex := exists_closed_insert B.2 hBne
      exact ⟨Classical.choose ex, (Classical.choose_spec ex).1, rfl⟩
    · have hiter : ∀ k (B : {B // fullClosed S B}),
          S.card - B.val.card = k → (step^[k] B).val = S := by
        intro k
        induction k with
        | zero =>
          intro B hk
          have hle : S.card ≤ B.val.card := Nat.sub_eq_zero_iff_le.mp hk
          exact Finset.eq_of_subset_of_card_le B.2.1 hle
        | succ m ih =>
          intro B hk
          have hlt : B.val.card < S.card := by omega
          have hne : B.val ≠ S := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          rw [Function.iterate_add_apply, Function.iterate_one]
          let x := Classical.choose (exists_closed_insert B.2 hne)
          have hxT : x ∈ S \ B.val := (Classical.choose_spec (exists_closed_insert B.2 hne)).1
          have hx_not : x ∉ B.val := (Finset.mem_sdiff.mp hxT).2
          have hstep_val : (step B).val = insert x B.val := by
            dsimp [step]
            rw [dif_neg hne]
          have hcard : (step B).val.card = B.val.card + 1 := by
            rw [hstep_val, Finset.card_insert_of_notMem hx_not]
          apply ih (step B)
          omega
      intro B
      exact hiter (S.card - B.val.card) B rfl

end OMA.Mo162178

theorem OMA.solution : type_of% @OMA.S_mo_162178.main := OMA.Mo162178.main
