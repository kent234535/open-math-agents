import OMAStatements.S_mo_508999

namespace OMA.S_mo_508999

/-! ### 1. Lower bounds for closed 1-manifold and 2-pseudomanifold simplicial complexes -/

private theorem part1_sc1d_lower_bound (K : SimplicialComplex1D) :
    3 ≤ Fintype.card K.V ∧ 3 ≤ K.E.card := by
  obtain ⟨v⟩ := K.nonempty
  have hdeg : (K.E.filter (fun e => v ∈ e)).card = 2 := K.vertex_deg v
  obtain ⟨e₁, e₂, he₁₂, hfilt⟩ := Finset.card_eq_two.mp hdeg
  have he₁_mem : e₁ ∈ K.E.filter (fun e => v ∈ e) := by rw [hfilt]; simp
  have he₂_mem : e₂ ∈ K.E.filter (fun e => v ∈ e) := by rw [hfilt]; simp
  rw [Finset.mem_filter] at he₁_mem he₂_mem
  have hcard1 : (e₁.erase v).card = 1 := by
    rw [Finset.card_erase_of_mem he₁_mem.2, K.edge_card e₁ he₁_mem.1]
  have hcard2 : (e₂.erase v).card = 1 := by
    rw [Finset.card_erase_of_mem he₂_mem.2, K.edge_card e₂ he₂_mem.1]
  obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨u₂, hu₂⟩ := Finset.card_eq_one.mp hcard2
  have hu₁_mem : u₁ ∈ e₁.erase v := by rw [hu₁]; simp
  have hu₂_mem : u₂ ∈ e₂.erase v := by rw [hu₂]; simp
  have hu₁_ne : u₁ ≠ v := (Finset.mem_erase.mp hu₁_mem).1
  have hu₂_ne : u₂ ≠ v := (Finset.mem_erase.mp hu₂_mem).1
  have he₁_eq : e₁ = {v, u₁} := by
    rw [← Finset.insert_erase he₁_mem.2, hu₁]
  have he₂_eq : e₂ = {v, u₂} := by
    rw [← Finset.insert_erase he₂_mem.2, hu₂]
  have hu₁₂ : u₁ ≠ u₂ := by
    intro h
    apply he₁₂
    rw [he₁_eq, he₂_eq, h]
  have hV : 3 ≤ Fintype.card K.V := by
    have htri : ({v, u₁, u₂} : Finset K.V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hu₁₂]
      · simp [hu₁_ne.symm, hu₂_ne.symm]
    calc 3 = ({v, u₁, u₂} : Finset K.V).card := htri.symm
      _ ≤ (Finset.univ : Finset K.V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card K.V := Finset.card_univ
  have hdouble : 2 * K.E.card = 2 * Fintype.card K.V := by
    have hlhs : ∑ e ∈ K.E, ∑ w : K.V, (if w ∈ e then (1 : ℕ) else 0) = 2 * K.E.card := by
      calc ∑ e ∈ K.E, ∑ w : K.V, (if w ∈ e then (1 : ℕ) else 0)
          = ∑ e ∈ K.E, e.card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp
        _ = ∑ _e ∈ K.E, 2 := Finset.sum_congr rfl fun e he => K.edge_card e he
        _ = 2 * K.E.card := by simp [Nat.mul_comm]
    have hrhs : ∑ w : K.V, ∑ e ∈ K.E, (if w ∈ e then (1 : ℕ) else 0) = 2 * Fintype.card K.V := by
      calc ∑ w : K.V, ∑ e ∈ K.E, (if w ∈ e then (1 : ℕ) else 0)
          = ∑ w : K.V, (K.E.filter (fun e => w ∈ e)).card := by
            refine Finset.sum_congr rfl fun w _ => ?_
            simp [Finset.sum_ite]
        _ = ∑ _w : K.V, 2 := Finset.sum_congr rfl fun w _ => K.vertex_deg w
        _ = 2 * Fintype.card K.V := by simp [Nat.mul_comm]
    rw [← hlhs, ← hrhs, Finset.sum_comm]
  exact ⟨hV, by omega⟩

private theorem sc2d_other_face (K : SimplicialComplex2D) {t₀ e : Finset K.V}
    (ht₀ : t₀ ∈ K.F) (he_sub : e ⊆ t₀) (he_card : e.card = 2) :
    ∃ t' ∈ K.F, t' ≠ t₀ ∧ e ⊆ t' := by
  have hmem : t₀ ∈ K.F.filter (fun t => e ⊆ t) := Finset.mem_filter.mpr ⟨ht₀, he_sub⟩
  have hne0 : (K.F.filter (fun t => e ⊆ t)).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨t₀, hmem⟩
  have hcard2 : (K.F.filter (fun t => e ⊆ t)).card = 2 :=
    (K.edge_link e he_card).resolve_left hne0
  obtain ⟨x, y, hxy, hfilt⟩ := Finset.card_eq_two.mp hcard2
  have hx : x ∈ K.F.filter (fun t => e ⊆ t) := by rw [hfilt]; simp
  have hy : y ∈ K.F.filter (fun t => e ⊆ t) := by rw [hfilt]; simp
  rw [Finset.mem_filter] at hx hy
  by_cases hxt : x = t₀
  · exact ⟨y, hy.1, fun h => hxy (hxt.trans h.symm), hy.2⟩
  · exact ⟨x, hx.1, hxt, hx.2⟩

private theorem part2_sc2d_lower_bound (K : SimplicialComplex2D) :
    4 ≤ Fintype.card K.V ∧ 4 ≤ K.F.card := by
  obtain ⟨t₀, ht₀⟩ := K.nonempty
  obtain ⟨a, b, c, hab, hac, hbc, ht₀_eq⟩ := Finset.card_eq_three.mp (K.face_card t₀ ht₀)
  have hab_card : ({a, b} : Finset K.V).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hab]
  have hbc_card : ({b, c} : Finset K.V).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hbc]
  have hac_card : ({a, c} : Finset K.V).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hac]
  have hab_sub : ({a, b} : Finset K.V) ⊆ t₀ := by
    rw [ht₀_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hbc_sub : ({b, c} : Finset K.V) ⊆ t₀ := by
    rw [ht₀_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hac_sub : ({a, c} : Finset K.V) ⊆ t₀ := by
    rw [ht₀_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  obtain ⟨t₁, ht₁, ht₁_ne, ht₁_sub⟩ := sc2d_other_face K ht₀ hab_sub hab_card
  obtain ⟨t₂, ht₂, ht₂_ne, ht₂_sub⟩ := sc2d_other_face K ht₀ hbc_sub hbc_card
  obtain ⟨t₃, ht₃, ht₃_ne, ht₃_sub⟩ := sc2d_other_face K ht₀ hac_sub hac_card
  have hc_not_t₁ : c ∉ t₁ := by
    intro hc
    apply ht₁_ne
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [ht₀_eq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ht₁_sub (by simp)
      · exact ht₁_sub (by simp)
      · exact hc
    · rw [K.face_card t₁ ht₁, K.face_card t₀ ht₀]
  have hb_not_t₃ : b ∉ t₃ := by
    intro hb
    apply ht₃_ne
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [ht₀_eq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ht₃_sub (by simp)
      · exact hb
      · exact ht₃_sub (by simp)
    · rw [K.face_card t₃ ht₃, K.face_card t₀ ht₀]
  have hsdiff : (t₁ \ ({a, b} : Finset K.V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset ht₁_sub, K.face_card t₁ ht₁, hab_card]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hsdiff
  have hd_mem : d ∈ t₁ \ ({a, b} : Finset K.V) := by rw [hd]; simp
  rw [Finset.mem_sdiff] at hd_mem
  have hda : d ≠ a := fun h => hd_mem.2 (by simp [h])
  have hdb : d ≠ b := fun h => hd_mem.2 (by simp [h])
  have hdc : d ≠ c := fun h => hc_not_t₁ (h ▸ hd_mem.1)
  have hV : 4 ≤ Fintype.card K.V := by
    have h4 : ({a, b, c, d} : Finset K.V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hdc.symm]
      · simp [hbc, hdb.symm]
      · simp [hab, hac, hda.symm]
    calc 4 = ({a, b, c, d} : Finset K.V).card := h4.symm
      _ ≤ (Finset.univ : Finset K.V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card K.V := Finset.card_univ
  have ht₁₂ : t₁ ≠ t₂ := fun h => hc_not_t₁ (h ▸ ht₂_sub (by simp))
  have ht₁₃ : t₁ ≠ t₃ := fun h => hc_not_t₁ (h ▸ ht₃_sub (by simp))
  have ht₂₃ : t₂ ≠ t₃ := fun h => hb_not_t₃ (h ▸ ht₂_sub (by simp))
  have hF : 4 ≤ K.F.card := by
    have hsub : ({t₀, t₁, t₂, t₃} : Finset (Finset K.V)) ⊆ K.F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({t₀, t₁, t₂, t₃} : Finset (Finset K.V)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ht₂₃]
      · simp [ht₁₂, ht₁₃]
      · simp [ht₁_ne.symm, ht₂_ne.symm, ht₃_ne.symm]
    calc 4 = ({t₀, t₁, t₂, t₃} : Finset (Finset K.V)).card := h4.symm
      _ ≤ K.F.card := Finset.card_le_card hsub
  exact ⟨hV, hF⟩

/-! ### 2. Concrete minimal $\Delta$-sets for $S^1$ and $S^2$ -/

private theorem part3_stdCycle1 :
    IsConnectedOriented1Manifold (stdCycle 1 (by decide)) ∧
    Fintype.card (stdCycle 1 (by decide)).V = 1 ∧
    Fintype.card (stdCycle 1 (by decide)).E = 1 ∧
    ¬ IsSimple1D (stdCycle 1 (by decide)) := by
  refine ⟨⟨?_, ?_, ⟨⟨0, by decide⟩⟩, ?_⟩, Fintype.card_fin 1, Fintype.card_fin 1, ?_⟩
  · constructor
    · intro a b _; exact Fin.ext (by omega)
    · intro b; exact ⟨⟨0, by decide⟩, Fin.ext (by omega)⟩
  · exact Function.bijective_id
  · intro u v
    exact (Fin.ext (by omega) : u = v) ▸ Relation.ReflTransGen.refl
  · intro h
    exact h.1 ⟨0, by decide⟩ (Fin.ext (by decide))

private theorem part4_sphere2DeltaSet :
    Fintype.card sphere2DeltaSet.V = 3 ∧
    Fintype.card sphere2DeltaSet.E = 3 ∧
    Fintype.card sphere2DeltaSet.F = 2 ∧
    eulerChar2D sphere2DeltaSet = 2 ∧
    ∀ e : sphere2DeltaSet.E, edgeIncidence2D sphere2DeltaSet e = 2 := by
  exact ⟨Fintype.card_fin 3, Fintype.card_fin 3, Fintype.card_fin 2, by decide, by decide⟩

/-! ### 3. Euler characteristic and 1D generalized Pachner completeness for $\Delta$-sets -/

private theorem part5_eulerChar1D_zero (X : DeltaSet1D) (hX : IsConnectedOriented1Manifold X) :
    eulerChar1D X = 0 := by
  unfold eulerChar1D
  have hcard : Fintype.card X.E = Fintype.card X.V := Fintype.card_of_bijective hX.2.1
  rw [hcard, sub_self]

private theorem deltaSet1DIso_symm {X Y : DeltaSet1D} (h : DeltaSet1DIso X Y) :
    DeltaSet1DIso Y X := by
  rcases h with ⟨eV, eE, h0, h1⟩
  refine ⟨eV.symm, eE.symm, ?_, ?_⟩
  · intro e
    apply eV.injective
    rw [eV.apply_symm_apply, h0, eE.apply_symm_apply]
  · intro e
    apply eV.injective
    rw [eV.apply_symm_apply, h1, eE.apply_symm_apply]

private theorem isConnectedOriented1Manifold_iso_stdCycle
    (X : DeltaSet1D) (hX : IsConnectedOriented1Manifold X) :
    ∃ (n : ℕ) (hn : 0 < n), DeltaSet1DIso (stdCycle n hn) X := by
  let e₀ : X.E ≃ X.V := Equiv.ofBijective X.d₀ hX.1
  let e₁ : X.E ≃ X.V := Equiv.ofBijective X.d₁ hX.2.1
  let σ : X.V ≃ X.V := e₁.symm.trans e₀
  have hstep : ∀ a b : X.V, step1D X a b ↔ σ a = b := by
    intro a b
    constructor
    · rintro ⟨e, rfl, rfl⟩
      change X.d₀ (e₁.symm (e₁ e)) = X.d₀ e
      rw [e₁.symm_apply_apply]
    · intro h
      refine ⟨e₁.symm a, e₁.apply_symm_apply a, h⟩
  have hreach : ∀ u v : X.V, Relation.ReflTransGen (step1D X) u v → ∃ k : ℕ, (σ^[k]) u = v := by
    intro u v h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk]
      exact (hstep _ _).mp hbc
  obtain ⟨v₀⟩ := hX.2.2.1
  let n : ℕ := Fintype.card X.V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let φ : Fin n → X.V := fun i => (σ^[i.val]) v₀
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hper : ∃ d : ℕ, 0 < d ∧ d < n ∧ (σ^[d]) v₀ = v₀ := by
      rcases hlt_or with hlt | hlt
      · refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt, ?_⟩
        apply (σ.injective.iterate i.val)
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        exact hij.symm
      · refine ⟨i.val - j.val, Nat.sub_pos_of_lt hlt, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt, ?_⟩
        apply (σ.injective.iterate j.val)
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        exact hij
    rcases hper with ⟨d, hd_pos, hd_lt, hd_fix⟩
    have hmod : ∀ k : ℕ, (σ^[k]) v₀ = (σ^[k % d]) v₀ := by
      intro k
      have hdiv : ∀ q : ℕ, (σ^[d * q]) v₀ = v₀ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih =>
          rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hd_fix]
      have hdecomp : k = k % d + d * (k / d) := by
        rw [Nat.add_comm, Nat.div_add_mod]
      conv_lhs => rw [hdecomp]
      rw [Function.iterate_add_apply, hdiv]
    let ψ : Fin d → X.V := fun r => (σ^[r.val]) v₀
    have hψ_surj : Function.Surjective ψ := by
      intro v
      obtain ⟨k, hk⟩ := hreach v₀ v (hX.2.2.2 v₀ v)
      refine ⟨⟨k % d, Nat.mod_lt k hd_pos⟩, ?_⟩
      change (σ^[k % d]) v₀ = v
      rw [← hmod k, hk]
    have hle : n ≤ d := by
      calc n = Fintype.card X.V := rfl
        _ ≤ Fintype.card (Fin d) := Fintype.card_le_of_surjective ψ hψ_surj
        _ = d := Fintype.card_fin d
    omega
  have hφ_bij : Function.Bijective φ := by
    have hcard : Fintype.card (Fin n) = Fintype.card X.V := Fintype.card_fin n
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  have hσn : (σ^[n]) v₀ = v₀ := by
    obtain ⟨r, hr⟩ := hφ_bij.2 ((σ^[n]) v₀)
    by_cases hr0 : r.val = 0
    · rw [← hr]; change (σ^[r.val]) v₀ = v₀; rw [hr0]; rfl
    · have hr_pos : 0 < r.val := Nat.pos_of_ne_zero hr0
      have h1 : σ ((σ^[r.val - 1]) v₀) = σ ((σ^[n - 1]) v₀) := by
        rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr_pos,
          ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        exact hr
      have h2 := σ.injective h1
      have h3 : φ ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ =
          φ ⟨n - 1, Nat.sub_lt hn (by decide)⟩ := h2
      have h4 := congrArg Fin.val (hφ_inj h3)
      dsimp only at h4
      omega
  have hφ_succ : ∀ i : Fin n, σ (φ i) = φ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
    intro i
    change σ ((σ^[i.val]) v₀) = (σ^[(i.val + 1) % n]) v₀
    rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one]
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self, hσn]; rfl
    · have hlt : i.val + 1 < n := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hlast
      rw [Nat.mod_eq_of_lt hlt]
  let eV : Fin n ≃ X.V := Equiv.ofBijective φ hφ_bij
  let eE : Fin n ≃ X.E := eV.trans e₁.symm
  refine ⟨n, hn, eV, eE, ?_, ?_⟩
  · intro i
    change φ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ = X.d₀ (e₁.symm (φ i))
    exact (hφ_succ i).symm
  · intro i
    change φ i = X.d₁ (e₁.symm (φ i))
    exact (e₁.apply_symm_apply (φ i)).symm

private theorem subdivide1D_stdCycle_iso (n : ℕ) (hn : 0 < n) :
    DeltaSet1DIso (subdivide1D (stdCycle n hn) ⟨n - 1, Nat.sub_lt hn (by decide)⟩)
      (stdCycle (n + 1) (Nat.succ_pos n)) := by
  let e : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun o => match o with
        | none => ⟨n, Nat.lt_succ_self n⟩
        | some i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      invFun := fun j =>
        if h : j.val < n then some ⟨j.val, h⟩ else none
      left_inv := fun o => by
        cases o with
        | none => simp
        | some i => simp [i.isLt]
      right_inv := fun j => by
        by_cases h : j.val < n
        · simp [h]
        · have hj : j.val = n := by omega
          simp [Fin.ext_iff, hj] }
  refine ⟨e, e, ?_, ?_⟩
  · intro o
    cases o with
    | none =>
      apply Fin.ext
      change ((n - 1) + 1) % n = (n + 1) % (n + 1)
      rw [Nat.sub_add_cancel hn, Nat.mod_self, Nat.mod_self]
    | some i =>
      dsimp only [subdivide1D, stdCycle]
      split_ifs with hi
      · apply Fin.ext
        change n = (i.val + 1) % (n + 1)
        have hival : i.val = n - 1 := congrArg Fin.val hi
        rw [hival, Nat.sub_add_cancel hn, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      · have hival : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
        have hlt_n : i.val + 1 < n := by omega
        have hlt_n1 : i.val + 1 < n + 1 := Nat.lt_succ_of_lt hlt_n
        apply Fin.ext
        change (i.val + 1) % n = (i.val + 1) % (n + 1)
        rw [Nat.mod_eq_of_lt hlt_n, Nat.mod_eq_of_lt hlt_n1]
  · intro o
    cases o with
    | none => rfl
    | some _ => rfl

private theorem stdCycle_pachner_step (n : ℕ) (hn : 0 < n) :
    Pachner1DEquiv (stdCycle n hn) (stdCycle (n + 1) (Nat.succ_pos n)) := by
  refine Relation.EqvGen.trans _
    (subdivide1D (stdCycle n hn) ⟨n - 1, Nat.sub_lt hn (by decide)⟩) _ ?_ ?_
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨n - 1, Nat.sub_lt hn (by decide)⟩, rfl⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inl (subdivide1D_stdCycle_iso n hn))

private theorem stdCycle1_pachner_any (n : ℕ) (hn : 0 < n) :
    Pachner1DEquiv (stdCycle 1 (by decide)) (stdCycle n hn) := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ k ih =>
    cases k with
    | zero => exact Relation.EqvGen.refl _
    | succ m =>
      exact Relation.EqvGen.trans _ (stdCycle (m + 1) (Nat.succ_pos m)) _
        (ih (Nat.succ_pos m)) (stdCycle_pachner_step (m + 1) (Nat.succ_pos m))

private theorem part6_pachner1D_complete (X Y : DeltaSet1D)
    (hX : IsConnectedOriented1Manifold X) (hY : IsConnectedOriented1Manifold Y) :
    Pachner1DEquiv X Y := by
  obtain ⟨nX, hnX, hisoX⟩ := isConnectedOriented1Manifold_iso_stdCycle X hX
  obtain ⟨nY, hnY, hisoY⟩ := isConnectedOriented1Manifold_iso_stdCycle Y hY
  have h1 : Pachner1DEquiv X (stdCycle nX hnX) :=
    Relation.EqvGen.rel _ _ (Or.inl (deltaSet1DIso_symm hisoX))
  have h2 : Pachner1DEquiv (stdCycle nX hnX) (stdCycle 1 (by decide)) :=
    Relation.EqvGen.symm _ _ (stdCycle1_pachner_any nX hnX)
  have h3 : Pachner1DEquiv (stdCycle 1 (by decide)) (stdCycle nY hnY) :=
    stdCycle1_pachner_any nY hnY
  have h4 : Pachner1DEquiv (stdCycle nY hnY) Y :=
    Relation.EqvGen.rel _ _ (Or.inl hisoY)
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4))

/-! ### 4. Second barycentric subdivision bridge to simple simplicial complexes -/

private theorem sd1D_preserves_manifold (X : DeltaSet1D)
    (hX : IsConnectedOriented1Manifold X) :
    IsConnectedOriented1Manifold (sd1D X) := by
  have hd0 : Function.Bijective (sd1D X).d₀ := by
    constructor
    · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
      cases b₁ <;> cases b₂
      · simp only [sd1D, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at h
        exact Prod.ext h rfl
      · simp [sd1D] at h
      · simp [sd1D] at h
      · simp only [sd1D, ↓reduceIte, Sum.inl.injEq] at h
        exact Prod.ext (hX.1.1 h) rfl
    · intro v
      cases v with
      | inl w =>
        obtain ⟨e, he⟩ := hX.1.2 w
        exact ⟨(e, true), by simp [sd1D, he]⟩
      | inr e =>
        exact ⟨(e, false), by simp [sd1D]⟩
  have hd1 : Function.Bijective (sd1D X).d₁ := by
    constructor
    · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
      cases b₁ <;> cases b₂
      · simp only [sd1D, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at h
        exact Prod.ext (hX.2.1.1 h) rfl
      · simp [sd1D] at h
      · simp [sd1D] at h
      · simp only [sd1D, ↓reduceIte, Sum.inr.injEq] at h
        exact Prod.ext h rfl
    · intro v
      cases v with
      | inl w =>
        obtain ⟨e, he⟩ := hX.2.1.2 w
        exact ⟨(e, false), by simp [sd1D, he]⟩
      | inr e =>
        exact ⟨(e, true), by simp [sd1D]⟩
  obtain ⟨v₀⟩ := hX.2.2.1
  have hlift : ∀ a b : X.V, Relation.ReflTransGen (step1D X) a b →
      Relation.ReflTransGen (step1D (sd1D X)) (Sum.inl a) (Sum.inl b) := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b' c' _ hbc ih =>
      rcases hbc with ⟨e, he1, he0⟩
      have hs1 : step1D (sd1D X) (Sum.inl b') (Sum.inr e) :=
        ⟨(e, false), by simp [sd1D, he1], by simp [sd1D]⟩
      have hs2 : step1D (sd1D X) (Sum.inr e) (Sum.inl c') :=
        ⟨(e, true), by simp [sd1D], by simp [sd1D, he0]⟩
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail ih hs1) hs2
  have hconn : ∀ u v : (sd1D X).V, Relation.ReflTransGen (step1D (sd1D X)) u v := by
    intro u v
    cases u with
    | inl a =>
      cases v with
      | inl b => exact hlift a b (hX.2.2.2 a b)
      | inr e =>
        have hs : step1D (sd1D X) (Sum.inl (X.d₁ e)) (Sum.inr e) :=
          ⟨(e, false), by simp [sd1D], by simp [sd1D]⟩
        exact Relation.ReflTransGen.tail (hlift a (X.d₁ e) (hX.2.2.2 a (X.d₁ e))) hs
    | inr e₁ =>
      have hs1 : step1D (sd1D X) (Sum.inr e₁) (Sum.inl (X.d₀ e₁)) :=
        ⟨(e₁, true), by simp [sd1D], by simp [sd1D]⟩
      cases v with
      | inl b =>
        exact Relation.ReflTransGen.head hs1 (hlift (X.d₀ e₁) b (hX.2.2.2 (X.d₀ e₁) b))
      | inr e₂ =>
        have hs2 : step1D (sd1D X) (Sum.inl (X.d₁ e₂)) (Sum.inr e₂) :=
          ⟨(e₂, false), by simp [sd1D], by simp [sd1D]⟩
        exact Relation.ReflTransGen.head hs1
          (Relation.ReflTransGen.tail (hlift (X.d₀ e₁) (X.d₁ e₂) (hX.2.2.2 (X.d₀ e₁) (X.d₁ e₂))) hs2)
  exact ⟨hd0, hd1, ⟨Sum.inl v₀⟩, hconn⟩

private theorem isSimple1D_stdCycle {n : ℕ} (hn : 3 ≤ n) :
    IsSimple1D (stdCycle n (by omega)) := by
  constructor
  · intro e h
    have hv := congrArg Fin.val h
    change (e.val + 1) % n = e.val at hv
    by_cases hlast : e.val + 1 = n
    · rw [hlast, Nat.mod_self] at hv
      omega
    · have hlt : e.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      omega
  · intro e₁ e₂ h
    rcases h with ⟨_, h1⟩ | ⟨h01, h10⟩
    · exact h1
    · have hv1 := congrArg Fin.val h01
      have hv2 := congrArg Fin.val h10
      change (e₁.val + 1) % n = e₂.val at hv1
      change e₁.val = (e₂.val + 1) % n at hv2
      have hsum : (e₁.val + 2) % n = e₁.val := by
        calc (e₁.val + 2) % n = ((e₁.val + 1) + 1) % n := by rfl
          _ = ((e₁.val + 1) % n + 1) % n := by simp [Nat.add_mod]
          _ = (e₂.val + 1) % n := by rw [hv1]
          _ = e₁.val := hv2.symm
      have he1 := e₁.isLt
      by_cases hlt : e₁.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
      · have hlt2 : e₁.val + 2 - n < n := by omega
        have hmod : (e₁.val + 2) % n = e₁.val + 2 - n := by
          have hadd : e₁.val + 2 = (e₁.val + 2 - n) + n := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod] at hsum
        omega

private theorem isSimple1D_of_iso {X Y : DeltaSet1D} (hiso : DeltaSet1DIso X Y)
    (hX : IsSimple1D X) : IsSimple1D Y := by
  rcases hiso with ⟨eV, eE, h0, h1⟩
  constructor
  · intro e h
    have h' : X.d₀ (eE.symm e) = X.d₁ (eE.symm e) := by
      apply eV.injective
      rw [h0, h1, eE.apply_symm_apply]
      exact h
    exact hX.1 (eE.symm e) h'
  · intro e₁ e₂ h
    apply eE.symm.injective
    apply hX.2 (eE.symm e₁) (eE.symm e₂)
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      constructor
      · apply eV.injective; rw [h0, h0, eE.apply_symm_apply, eE.apply_symm_apply]; exact ha
      · apply eV.injective; rw [h1, h1, eE.apply_symm_apply, eE.apply_symm_apply]; exact hb
    · right
      constructor
      · apply eV.injective; rw [h0, h1, eE.apply_symm_apply, eE.apply_symm_apply]; exact ha
      · apply eV.injective; rw [h1, h0, eE.apply_symm_apply, eE.apply_symm_apply]; exact hb

private theorem part7_sd1D_bridge (X : DeltaSet1D) (hX : IsConnectedOriented1Manifold X) :
    IsConnectedOriented1Manifold (sd1D (sd1D X)) ∧
    IsSimple1D (sd1D (sd1D X)) ∧
    Pachner1DEquiv X (sd1D (sd1D X)) := by
  have h1 : IsConnectedOriented1Manifold (sd1D X) := sd1D_preserves_manifold X hX
  have h2 : IsConnectedOriented1Manifold (sd1D (sd1D X)) := sd1D_preserves_manifold (sd1D X) h1
  obtain ⟨m, hm, hiso⟩ := isConnectedOriented1Manifold_iso_stdCycle (sd1D (sd1D X)) h2
  have hm_card : m = Fintype.card (sd1D (sd1D X)).V := by
    rcases hiso with ⟨eV, _, _, _⟩
    rw [← Fintype.card_fin m]
    exact Fintype.card_congr eV
  have hcard_sd : ∀ Y : DeltaSet1D, IsConnectedOriented1Manifold Y →
      Fintype.card (sd1D Y).V = 2 * Fintype.card Y.V := by
    intro Y hY
    change Fintype.card (Y.V ⊕ Y.E) = 2 * Fintype.card Y.V
    rw [Fintype.card_sum, Fintype.card_of_bijective hY.2.1]
    omega
  have hpos : 1 ≤ Fintype.card X.V := Fintype.card_pos_iff.mpr hX.2.2.1
  have hm3 : 3 ≤ m := by
    rw [hm_card, hcard_sd (sd1D X) h1, hcard_sd X hX]
    omega
  exact ⟨h2, isSimple1D_of_iso hiso (isSimple1D_stdCycle hm3),
    part6_pachner1D_complete X (sd1D (sd1D X)) hX h2⟩

/-! ### 5. 2D Pachner moves: Euler characteristic invariance and concrete $S^2$ subdivision -/

private theorem card_subtype_ne {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } + 1 = Fintype.card α := by
  have hcard : Fintype.card { x : α // x ≠ a } =
      (Finset.univ.filter (fun x : α => x ≠ a)).card := Fintype.card_subtype _
  have hfilt : Finset.univ.filter (fun x : α => x ≠ a) = (Finset.univ : Finset α).erase a := by
    ext x
    simp
  rw [hcard, hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hle : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

private theorem card_subtype_ne_two {α : Type} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Fintype.card { x : α // x ≠ a ∧ x ≠ b } + 2 = Fintype.card α := by
  have hcard : Fintype.card { x : α // x ≠ a ∧ x ≠ b } =
      (Finset.univ.filter (fun x : α => x ≠ a ∧ x ≠ b)).card := Fintype.card_subtype _
  have hfilt : Finset.univ.filter (fun x : α => x ≠ a ∧ x ≠ b) =
      (Finset.univ : Finset α) \ ({a, b} : Finset α) := by
    ext x
    simp [not_or]
  have h2 : ({a, b} : Finset α).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hab]
  rw [hcard, hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h2]
  have hle : 2 ≤ Fintype.card α := by
    calc 2 = ({a, b} : Finset α).card := h2.symm
      _ ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card α := Finset.card_univ
  omega

private theorem part8_pachner2D_1to3_euler (X : DeltaSet2D) (t₀ : X.F) :
    eulerChar2D (pachner2D_1to3 X t₀) = eulerChar2D X := by
  unfold eulerChar2D
  change (Fintype.card (Option X.V) : ℤ) - (Fintype.card (X.E ⊕ Fin 3) : ℤ) +
      (Fintype.card ({ t : X.F // t ≠ t₀ } ⊕ Fin 3) : ℤ) =
    (Fintype.card X.V : ℤ) - (Fintype.card X.E : ℤ) + (Fintype.card X.F : ℤ)
  have hV : Fintype.card (Option X.V) = Fintype.card X.V + 1 := Fintype.card_option
  have hE : Fintype.card (X.E ⊕ Fin 3) = Fintype.card X.E + 3 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hF : Fintype.card ({ t : X.F // t ≠ t₀ } ⊕ Fin 3) = Fintype.card X.F + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have hsub := card_subtype_ne t₀
    omega
  rw [hV, hE, hF]
  omega

private theorem part9_pachner2D_2to2_euler (X : DeltaSet2D) (e₀ : X.E) (t₁ t₂ : X.F)
    (hne : t₁ ≠ t₂)
    (ht₁ : X.d₂F t₁ = e₀) (ht₂ : X.d₂F t₂ = e₀)
    (ha₁ : X.d₀F t₁ ≠ e₀) (hb₁ : X.d₁F t₁ ≠ e₀)
    (ha₂ : X.d₀F t₂ ≠ e₀) (hb₂ : X.d₁F t₂ ≠ e₀)
    (hrest : ∀ t : X.F, t ≠ t₁ → t ≠ t₂ →
      X.d₀F t ≠ e₀ ∧ X.d₁F t ≠ e₀ ∧ X.d₂F t ≠ e₀) :
    eulerChar2D (pachner2D_2to2 X e₀ t₁ t₂ ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest) =
      eulerChar2D X := by
  unfold eulerChar2D
  change (Fintype.card X.V : ℤ) - (Fintype.card ({ e : X.E // e ≠ e₀ } ⊕ Unit) : ℤ) +
      (Fintype.card ({ t : X.F // t ≠ t₁ ∧ t ≠ t₂ } ⊕ Bool) : ℤ) =
    (Fintype.card X.V : ℤ) - (Fintype.card X.E : ℤ) + (Fintype.card X.F : ℤ)
  have hE : Fintype.card ({ e : X.E // e ≠ e₀ } ⊕ Unit) = Fintype.card X.E := by
    rw [Fintype.card_sum, Fintype.card_unit]
    exact card_subtype_ne e₀
  have hF : Fintype.card ({ t : X.F // t ≠ t₁ ∧ t ≠ t₂ } ⊕ Bool) = Fintype.card X.F := by
    rw [Fintype.card_sum, Fintype.card_bool]
    exact card_subtype_ne_two hne
  rw [hE, hF]

private theorem part10_sphere2_subdivide :
    let S' := pachner2D_1to3 sphere2DeltaSet ⟨0, by decide⟩;
    Fintype.card S'.V = 4 ∧ Fintype.card S'.E = 6 ∧ Fintype.card S'.F = 4 ∧
    eulerChar2D S' = 2 ∧ ∀ e : S'.E, edgeIncidence2D S' e = 2 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

end OMA.S_mo_508999

theorem OMA.solution : type_of% @OMA.S_mo_508999.main := by
  exact ⟨OMA.S_mo_508999.part1_sc1d_lower_bound,
    OMA.S_mo_508999.part2_sc2d_lower_bound,
    OMA.S_mo_508999.part3_stdCycle1,
    OMA.S_mo_508999.part4_sphere2DeltaSet,
    OMA.S_mo_508999.part5_eulerChar1D_zero,
    OMA.S_mo_508999.part6_pachner1D_complete,
    OMA.S_mo_508999.part7_sd1D_bridge,
    OMA.S_mo_508999.part8_pachner2D_1to3_euler,
    OMA.S_mo_508999.part9_pachner2D_2to2_euler,
    OMA.S_mo_508999.part10_sphere2_subdivide⟩
