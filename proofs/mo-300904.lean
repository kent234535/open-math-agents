import OMAStatements.S_mo_300904

namespace OMA.P_mo_300904

open OMA.S_mo_300904

/-! ### Section 1: Part 1 - Finite-group Frobenius reciprocity & conjugate-subgroup invariance -/

private theorem finset_mul_sum {α : Type*} (s : Finset α) (f : α → ℤ) (a : ℤ) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [Finset.sum_cons, mul_add, ih]

private theorem finset_sum_comm {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℤ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [Finset.sum_cons, Finset.sum_add_distrib, ih]

private theorem part1_frob (G : Type) [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (χ : G → ℤ) (ψ : H → ℤ) (hχ : IsClassFun G χ) :
    charInner G χ (indCharSum H ψ) = (Fintype.card G : ℤ) * charInner H (fun h => χ h.1) ψ := by
  dsimp [charInner, indCharSum]
  simp_rw [finset_mul_sum]
  rw [finset_sum_comm]
  have hinner : ∀ x : G,
      (∑ g : G, χ g * if h : x * g⁻¹ * x⁻¹ ∈ H then ψ ⟨x * g⁻¹ * x⁻¹, h⟩ else 0) =
      ∑ h : H, χ h.1 * ψ h⁻¹ := by
    intro x
    let e : G ≃ G := (Equiv.inv G).trans ((Equiv.mulLeft x).trans (Equiv.mulRight x⁻¹))
    have he_apply : ∀ g : G, e g = x * g⁻¹ * x⁻¹ := fun _ => rfl
    have he_symm : ∀ y : G, e.symm y = x⁻¹ * y⁻¹ * x := fun y => by
      dsimp [e]; simp [mul_assoc]
    rw [Fintype.sum_equiv e _ (fun y => χ (e.symm y) * if h : y ∈ H then ψ ⟨y, h⟩ else 0)
      (fun g => by rw [e.symm_apply_apply, he_apply])]
    have hχ_rew : ∀ y : G, χ (e.symm y) = χ y⁻¹ := fun y => by
      rw [he_symm]
      have := hχ x⁻¹ y⁻¹
      simpa using this
    simp_rw [hχ_rew, mul_dite, mul_zero]
    have hsub : (∑ y : G, if h : y ∈ H then χ y⁻¹ * ψ ⟨y, h⟩ else 0) =
        ∑ h : H, χ h.1⁻¹ * ψ h := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)]
      have hzero : (∑ y ∈ Finset.univ.filter (fun y => ¬ y ∈ H),
          if h : y ∈ H then χ y⁻¹ * ψ ⟨y, h⟩ else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rw [Finset.mem_filter] at hy
        exact dif_neg hy.2
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun h _ => ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩)
        (fun y hy => dif_pos (Finset.mem_filter.mp hy).2)
    rw [hsub]
    let eH : H ≃ H := Equiv.inv H
    rw [Fintype.sum_equiv eH _ (fun h : H => χ h.1 * ψ h⁻¹) (fun h => by simp [eH])]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, finset_mul_sum]

private theorem part1_conj (G : Type) [Group G] [Fintype G] (H₁ H₂ : Subgroup G)
    [DecidablePred (· ∈ H₁)] [DecidablePred (· ∈ H₂)]
    (σ : G) (hconj : ∀ g : G, σ * g * σ⁻¹ ∈ H₂ ↔ g ∈ H₁)
    (ψ : H₁ → ℤ) (g : G) :
    indCharSum H₁ ψ g =
      indCharSum H₂ (fun h₂ => ψ ⟨σ⁻¹ * h₂.1 * σ, (hconj _).mp (by simp [mul_assoc, h₂.2])⟩) g := by
  dsimp [indCharSum]
  let e : G ≃ G := Equiv.mulLeft σ
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  dsimp [e]
  have heq : (σ * x) * g * (σ * x)⁻¹ = σ * (x * g * x⁻¹) * σ⁻¹ := by
    simp [mul_assoc]
  by_cases h1 : x * g * x⁻¹ ∈ H₁
  · have h2 : (σ * x) * g * (σ * x)⁻¹ ∈ H₂ := by rw [heq]; exact (hconj _).mpr h1
    rw [dif_pos h1, dif_pos h2]
    congr 1
    apply Subtype.ext
    simp [mul_assoc]
  · have h2 : ¬ ((σ * x) * g * (σ * x)⁻¹ ∈ H₂) := by rw [heq]; exact fun h => h1 ((hconj _).mp h)
    rw [dif_neg h1, dif_neg h2]

/-! ### Section 2: Part 2 - General Pieri & Dual Pieri Littlewood–Richardson Theorems -/

private theorem getD_eq_getElem_nat (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem getD_eq_zero_of_ge {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

private theorem getD_pos_of_part {l : List ℕ} (hl : IsPartition l) {i : ℕ} (hi : i < l.length) :
    0 < l.getD i 0 := by
  rw [getD_eq_getElem_nat _ hi]
  exact hl.1 l[i] (List.getElem_mem hi)

private theorem getD_antitone_of_part {l : List ℕ} (hl : IsPartition l) {i j : ℕ} (hij : i ≤ j) :
    l.getD j 0 ≤ l.getD i 0 := by
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [getD_eq_getElem_nat _ hi, getD_eq_getElem_nat _ hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hl.2 i j hi hj hlt
  · rw [getD_eq_zero_of_ge (Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

private theorem partSubset_length_le {mu lam : List ℕ} (hmu : IsPartition mu)
    (hsub : PartSubset mu lam) : mu.length ≤ lam.length := by
  by_contra hlt
  have h1 : lam.length < mu.length := Nat.lt_of_not_le hlt
  have hpos : 0 < mu.getD lam.length 0 := getD_pos_of_part hmu h1
  have hle : mu.getD lam.length 0 ≤ lam.getD lam.length 0 := hsub lam.length
  rw [getD_eq_zero_of_ge le_rfl] at hle
  omega

private theorem list_sum_eq_range_getD (l : List ℕ) :
    l.sum = ((List.range l.length).map (fun i => l.getD i 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.sum_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, List.sum_cons]
    congr 1

private theorem range_getD_sum_extend (l : List ℕ) {n : ℕ} (hn : l.length ≤ n) :
    ((List.range n).map (fun i => l.getD i 0)).sum = l.sum := by
  induction n with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    subst this; rfl
  | succ k ih =>
    by_cases hle : l.length ≤ k
    · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          getD_eq_zero_of_ge hle, add_zero]
      exact ih hle
    · have heq : l.length = k + 1 := by omega
      rw [← heq]
      exact (list_sum_eq_range_getD l).symm

private theorem revReadWord_length_add {mu lam : List ℕ} (hmu : IsPartition mu)
    (hsub : PartSubset mu lam) (T : ℕ → ℕ → ℕ) :
    mu.sum + (revReadWord mu lam T).length = lam.sum := by
  have hlen : mu.length ≤ lam.length := partSubset_length_le hmu hsub
  have hrw : (revReadWord mu lam T).length =
      ((List.range lam.length).map (fun i => lam.getD i 0 - mu.getD i 0)).sum := by
    dsimp [revReadWord, rowRevWord]
    rw [List.length_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, rowRevWord, List.length_reverse, List.length_map, List.length_range]
  rw [hrw, ← range_getD_sum_extend mu hlen, list_sum_eq_range_getD lam]
  have hgen : ∀ n : ℕ,
      ((List.range n).map (fun i => mu.getD i 0)).sum +
      ((List.range n).map (fun i => lam.getD i 0 - mu.getD i 0)).sum =
      ((List.range n).map (fun i => lam.getD i 0)).sum := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hle := hsub k
      omega
  exact hgen lam.length

private theorem mem_rowRevWord_iff {mu lam : List ℕ} {T : ℕ → ℕ → ℕ} {i x : ℕ} :
    x ∈ rowRevWord mu lam T i ↔ ∃ j, InSkew mu lam i j ∧ T i j = x := by
  dsimp [rowRevWord, InSkew]
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨k, hk, hkx⟩
    rw [List.mem_range] at hk
    exact ⟨mu.getD i 0 + k, ⟨Nat.le_add_right _ _, by omega⟩, hkx⟩
  · rintro ⟨j, ⟨h1, h2⟩, hjx⟩
    refine ⟨j - mu.getD i 0, List.mem_range.mpr (by omega), ?_⟩
    have : mu.getD i 0 + (j - mu.getD i 0) = j := by omega
    rw [this]; exact hjx

private theorem mem_revReadWord_iff {mu lam : List ℕ} {T : ℕ → ℕ → ℕ} {x : ℕ} :
    x ∈ revReadWord mu lam T ↔ ∃ i j, InSkew mu lam i j ∧ T i j = x := by
  dsimp [revReadWord]
  rw [List.mem_flatten]
  constructor
  · rintro ⟨row, hrow, hx⟩
    rw [List.mem_map] at hrow
    rcases hrow with ⟨i, _, rfl⟩
    rcases mem_rowRevWord_iff.mp hx with ⟨j, hsk, hj⟩
    exact ⟨i, j, hsk, hj⟩
  · rintro ⟨i, j, hsk, hj⟩
    have hi : i < lam.length := by
      by_contra hge
      have h0 := getD_eq_zero_of_ge (Nat.le_of_not_lt hge)
      have := hsk.2; omega
    exact ⟨rowRevWord mu lam T i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
      mem_rowRevWord_iff.mpr ⟨j, hsk, hj⟩⟩

private theorem list_eq_replicate_of_all_eq {w : List ℕ} {c : ℕ} (h : ∀ x ∈ w, x = c) :
    w = List.replicate w.length c := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ha : a = c := h a List.mem_cons_self
    have ht : ∀ x ∈ t, x = c := fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [ha, List.length_cons, List.replicate_succ, ← ih ht]

private theorem isLatticeWord_replicate_one (r : ℕ) : IsLatticeWord (List.replicate r 1) := by
  intro k hk a ha
  rw [List.take_replicate]
  by_cases ha1 : a = 1
  · subst ha1
    have h2 : (List.replicate (min k r) 1).count 2 = 0 := List.count_eq_zero.mpr (by simp)
    rw [h2]; exact Nat.zero_le _
  · have h2 : (List.replicate (min k r) 1).count (a + 1) = 0 :=
      List.count_eq_zero.mpr (by simp; omega)
    rw [h2]; exact Nat.zero_le _

private theorem part2a_pieri (mu lam : List ℕ) (r : ℕ)
    (hmu : IsPartition mu) (hlam : IsPartition lam) (hsub : PartSubset mu lam) (_ : 0 < r) :
    ((∃ T, IsLRTableau mu lam [r] T) ↔ IsHorizStrip mu lam r) ∧
    (∀ T₁ T₂, IsLRTableau mu lam [r] T₁ → IsLRTableau mu lam [r] T₂ → T₁ = T₂) := by
  have hall1 : ∀ T, IsLRTableau mu lam [r] T →
      ∀ i j, InSkew mu lam i j → T i j = 1 := by
    intro T ⟨hssyt, hcnt, _⟩ i j hsk
    have hpos : 0 < T i j := (hssyt.1 i j).mp hsk
    have hmem : T i j ∈ revReadWord mu lam T := mem_revReadWord_iff.mpr ⟨i, j, hsk, rfl⟩
    have hcpos : 0 < (revReadWord mu lam T).count (T i j) := List.count_pos_iff.mpr hmem
    have hce := hcnt (T i j) hpos
    by_contra hne
    have hge2 : 2 ≤ T i j := by omega
    have hzero : ([r] : List ℕ).getD (T i j - 1) 0 = 0 := by
      have : ([r] : List ℕ).length ≤ T i j - 1 := by simp; omega
      exact getD_eq_zero_of_ge this
    omega
  constructor
  · constructor
    · rintro ⟨T, hT⟩
      have h1 := hall1 T hT
      have hrep : revReadWord mu lam T = List.replicate (revReadWord mu lam T).length 1 := by
        apply list_eq_replicate_of_all_eq
        intro x hx
        rcases mem_revReadWord_iff.mp hx with ⟨i, j, hsk, rfl⟩
        exact h1 i j hsk
      have hlen_r : (revReadWord mu lam T).length = r := by
        have hc := hT.2.1 1 le_rfl
        rw [hrep, List.count_replicate_self] at hc
        simpa using hc
      have hsum : lam.sum = mu.sum + r := by
        have := revReadWord_length_add hmu hsub T
        omega
      refine ⟨hsub, hsum, fun i => ?_⟩
      by_contra hgt
      have hlt : mu.getD i 0 < lam.getD (i + 1) 0 := Nat.lt_of_not_le hgt
      have hle_lam : lam.getD (i + 1) 0 ≤ lam.getD i 0 :=
        getD_antitone_of_part hlam (Nat.le_succ i)
      have hle_mu : mu.getD (i + 1) 0 ≤ mu.getD i 0 :=
        getD_antitone_of_part hmu (Nat.le_succ i)
      have hsk1 : InSkew mu lam i (mu.getD i 0) := ⟨le_rfl, lt_of_lt_of_le hlt hle_lam⟩
      have hsk2 : InSkew mu lam (i + 1) (mu.getD i 0) := ⟨hle_mu, hlt⟩
      have hltT := hT.1.2.2 i (i + 1) (mu.getD i 0) hsk1 hsk2 (Nat.lt_succ_self i)
      rw [h1 i _ hsk1, h1 (i + 1) _ hsk2] at hltT
      omega
    · rintro ⟨_, hsum, hhor⟩
      let T : ℕ → ℕ → ℕ := fun i j => if mu.getD i 0 ≤ j ∧ j < lam.getD i 0 then 1 else 0
      refine ⟨T, ?_, ?_, ?_⟩
      · refine ⟨fun i j => ?_, fun i j₁ j₂ h1 h2 _ => ?_, fun i₁ i₂ j h1 h2 hlt => ?_⟩
        · dsimp [T, InSkew]
          by_cases h : mu.getD i 0 ≤ j ∧ j < lam.getD i 0
          · rw [if_pos h]; exact ⟨fun _ => Nat.zero_lt_one, fun _ => h⟩
          · rw [if_neg h]; exact ⟨fun h' => absurd h' h, fun h0 => by omega⟩
        · dsimp [T]; dsimp [InSkew] at h1 h2; rw [if_pos h1, if_pos h2]
        · have hle1 : lam.getD i₂ 0 ≤ lam.getD (i₁ + 1) 0 := getD_antitone_of_part hlam hlt
          have hle2 : lam.getD (i₁ + 1) 0 ≤ mu.getD i₁ 0 := hhor i₁
          have := h1.1; have := h2.2; omega
      · have hrep : revReadWord mu lam T = List.replicate r 1 := by
          have hlen : (revReadWord mu lam T).length = r := by
            have := revReadWord_length_add hmu hsub T; omega
          rw [← hlen]
          apply list_eq_replicate_of_all_eq
          intro x hx
          rcases mem_revReadWord_iff.mp hx with ⟨i, j, hsk, rfl⟩
          dsimp [T]; dsimp [InSkew] at hsk; rw [if_pos hsk]
        intro a ha
        rw [hrep]
        by_cases ha1 : a = 1
        · subst ha1; simp
        · have hne : a ≠ 1 := ha1
          have hcnt0 : (List.replicate r 1).count a = 0 :=
            List.count_eq_zero.mpr (by simp [hne])
          have hget0 : ([r] : List ℕ).getD (a - 1) 0 = 0 :=
            getD_eq_zero_of_ge (by simp; omega)
          rw [hcnt0, hget0]
      · have hrep : revReadWord mu lam T = List.replicate r 1 := by
          have hlen : (revReadWord mu lam T).length = r := by
            have := revReadWord_length_add hmu hsub T; omega
          rw [← hlen]
          apply list_eq_replicate_of_all_eq
          intro x hx
          rcases mem_revReadWord_iff.mp hx with ⟨i, j, hsk, rfl⟩
          dsimp [T]; dsimp [InSkew] at hsk; rw [if_pos hsk]
        rw [hrep]
        exact isLatticeWord_replicate_one r
  · intro T₁ T₂ h1 h2
    funext i j
    by_cases hsk : InSkew mu lam i j
    · rw [hall1 T₁ h1 i j hsk, hall1 T₂ h2 i j hsk]
    · have hz1 : T₁ i j = 0 := by
        have := (h1.1.1 i j).not.mp hsk; omega
      have hz2 : T₂ i j = 0 := by
        have := (h2.1.1 i j).not.mp hsk; omega
      rw [hz1, hz2]

/-! ### Section 2b: Dual Pieri's rule (`ν = List.replicate r 1`) -/

private theorem lattice_word_replicate_one {w : List ℕ} {r : ℕ}
    (hpos : ∀ x ∈ w, 1 ≤ x)
    (hcnt : ∀ a : ℕ, 1 ≤ a → w.count a = (List.replicate r 1).getD (a - 1) 0)
    (hlat : IsLatticeWord w) :
    w = (List.range r).map (· + 1) := by
  have hmem_le : ∀ x ∈ w, x ≤ r := by
    intro x hx
    have hx1 : 1 ≤ x := hpos x hx
    have hc : 0 < w.count x := List.count_pos_iff.mpr hx
    rw [hcnt x hx1] at hc
    by_contra hgt
    have : (List.replicate r 1).length ≤ x - 1 := by simp; omega
    rw [getD_eq_zero_of_ge this] at hc
    omega
  have hcnt_le1 : ∀ a : ℕ, w.count a ≤ 1 := by
    intro a
    by_cases ha : 1 ≤ a
    · rw [hcnt a ha]
      by_cases har : a - 1 < r
      · rw [getD_eq_getElem_nat _ (by simpa using har), List.getElem_replicate]
      · rw [getD_eq_zero_of_ge (by simp; omega)]; exact Nat.zero_le 1
    · have ha0 : a = 0 := by omega
      subst ha0
      have : 0 ∉ w := fun h0 => by have := hpos 0 h0; omega
      rw [List.count_eq_zero.mpr this]; exact Nat.zero_le 1
  have hnodup : w.Nodup := List.nodup_iff_count_le_one.mpr hcnt_le1
  have hlen : w.length = r := by
    have hsub1 : ∀ x ∈ w, x ∈ (List.range r).map (· + 1) := by
      intro x hx
      rw [List.mem_map]
      exact ⟨x - 1, List.mem_range.mpr (by have := hpos x hx; have := hmem_le x hx; omega), by
        have := hpos x hx; omega⟩
    have hsub2 : ∀ x ∈ (List.range r).map (· + 1), x ∈ w := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      rw [← List.count_pos_iff, hcnt (k + 1) (by omega)]
      rw [getD_eq_getElem_nat _ (by simp; omega), List.getElem_replicate]
      omega
    have hperm : w.Perm ((List.range r).map (· + 1)) := by
      refine (List.perm_ext_iff_of_nodup hnodup ?_).mpr (fun x => ⟨hsub1 x, hsub2 x⟩)
      exact List.nodup_range.map (fun _ _ h => by omega)
    rw [hperm.length_eq, List.length_map, List.length_range]
  have hget : ∀ k : ℕ, (hk : k < r) → w[k]'(by omega) = k + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      set x := w[k]'(by omega) with hx_def
      have hx_mem : x ∈ w := List.getElem_mem (by omega)
      have hx1 : 1 ≤ x := hpos x hx_mem
      have hx_gt : k < x := by
        by_contra hle
        have hlt : x - 1 < k := by omega
        have hprev : w[x - 1]'(by omega) = x := by
          have := ih (x - 1) hlt (by omega); omega
        have hne : w[x - 1]'(by omega) ≠ w[k]'(by omega) := by
          intro heq
          have hfin : (⟨x - 1, by omega⟩ : Fin w.length) = ⟨k, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hnodup heq
          have := congrArg Fin.val hfin; simp at this; omega
        exact hne (hprev.trans hx_def)
      have hx_le : x ≤ k + 1 := by
        by_contra hgt
        have hxa : 1 ≤ x - 1 := by omega
        have hlat_step := hlat (k + 1) (by omega) (x - 1) hxa
        have hxm1 : x - 1 + 1 = x := by omega
        rw [hxm1] at hlat_step
        have hc_x : 0 < (w.take (k + 1)).count x := by
          rw [List.count_pos_iff]
          have htake_eq : (w.take (k + 1))[k]'(by simp; omega) = x := by
            rw [List.getElem_take]
          rw [← htake_eq]
          exact List.getElem_mem (by simp; omega)
        have hc_xm1 : (w.take (k + 1)).count (x - 1) = 0 := by
          rw [List.count_eq_zero]
          intro hmem_t
          rw [List.mem_iff_getElem] at hmem_t
          rcases hmem_t with ⟨j, hj, hj_eq⟩
          rw [List.length_take, Nat.min_eq_left (by omega)] at hj
          rw [List.getElem_take] at hj_eq
          by_cases hjk : j < k
          · have := ih j hjk (by omega); omega
          · have hjeq : j = k := by omega
            subst hjeq
            rw [← hx_def] at hj_eq; omega
        omega
      omega
  apply List.ext_getElem (by rw [hlen, List.length_map, List.length_range])
  intro i hi1 hi2
  rw [List.getElem_map, List.getElem_range]
  exact hget i (by omega)

private theorem isLatticeWord_range_succ (r : ℕ) :
    IsLatticeWord ((List.range r).map (· + 1)) := by
  intro k hk a ha
  rw [List.length_map, List.length_range] at hk
  rw [← List.map_take, List.take_range, Nat.min_eq_left hk]
  have hcnt : ∀ m b : ℕ, 1 ≤ b → (((List.range m).map (· + 1)).count b) = if b ≤ m then 1 else 0 := by
    intro m b hb
    have hnod : ((List.range m).map (· + 1)).Nodup := List.nodup_range.map (fun _ _ h => by omega)
    by_cases hbm : b ≤ m
    · rw [if_pos hbm]
      have hmem : b ∈ (List.range m).map (· + 1) :=
        List.mem_map.mpr ⟨b - 1, List.mem_range.mpr (by omega), by omega⟩
      have hle := List.nodup_iff_count_le_one.mp hnod b
      have hpos := List.count_pos_iff.mpr hmem
      omega
    · rw [if_neg hbm]
      refine List.count_eq_zero.mpr (fun hmem => ?_)
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj; omega
  rw [hcnt k (a + 1) (by omega), hcnt k a ha]
  split_ifs <;> omega

private theorem revReadWord_of_vertStrip {mu lam : List ℕ} (hvert : IsVertStrip mu lam r)
    (T : ℕ → ℕ → ℕ) :
    revReadWord mu lam T =
      ((List.range lam.length).filter (fun i => mu.getD i 0 < lam.getD i 0)).map
        (fun i => T i (mu.getD i 0)) := by
  dsimp [revReadWord]
  have hgen : ∀ l : List ℕ,
      (l.map (rowRevWord mu lam T)).flatten =
        (l.filter (fun i => mu.getD i 0 < lam.getD i 0)).map (fun i => T i (mu.getD i 0)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih =>
      rw [List.map_cons, List.flatten_cons, ih, List.filter_cons]
      have hle1 : mu.getD i 0 ≤ lam.getD i 0 := hvert.1 i
      have hle2 : lam.getD i 0 ≤ mu.getD i 0 + 1 := hvert.2.2 i
      by_cases hlt : mu.getD i 0 < lam.getD i 0
      · have hdiff : lam.getD i 0 - mu.getD i 0 = 1 := by omega
        have hrow : rowRevWord mu lam T i = [T i (mu.getD i 0)] := by
          dsimp [rowRevWord]; rw [hdiff]; simp
        rw [hrow, if_pos (decide_eq_true hlt), List.map_cons, List.singleton_append]
      · have hdiff : lam.getD i 0 - mu.getD i 0 = 0 := by omega
        have hrow : rowRevWord mu lam T i = [] := by
          dsimp [rowRevWord]; rw [hdiff]; rfl
        rw [hrow, if_neg (by rw [decide_eq_false hlt]; decide), List.nil_append]
  exact hgen (List.range lam.length)

private theorem part2b_dual_pieri (mu lam : List ℕ) (r : ℕ)
    (hmu : IsPartition mu) (_ : IsPartition lam) (hsub : PartSubset mu lam) (_ : 0 < r) :
    ((∃ T, IsLRTableau mu lam (List.replicate r 1) T) ↔ IsVertStrip mu lam r) ∧
    (∀ T₁ T₂, IsLRTableau mu lam (List.replicate r 1) T₁ →
      IsLRTableau mu lam (List.replicate r 1) T₂ → T₁ = T₂) := by
  have hword_eq : ∀ T, IsLRTableau mu lam (List.replicate r 1) T →
      revReadWord mu lam T = (List.range r).map (· + 1) := by
    intro T ⟨hssyt, hcnt, hlat⟩
    apply lattice_word_replicate_one _ hcnt hlat
    intro x hx
    rcases mem_revReadWord_iff.mp hx with ⟨i, j, hsk, rfl⟩
    exact (hssyt.1 i j).mp hsk
  have hvis_of_lr : ∀ T, IsLRTableau mu lam (List.replicate r 1) T → IsVertStrip mu lam r := by
    intro T hT
    have hw := hword_eq T hT
    have hlen : (revReadWord mu lam T).length = r := by
      rw [hw, List.length_map, List.length_range]
    have hsum : lam.sum = mu.sum + r := by
      have := revReadWord_length_add hmu hsub T; omega
    refine ⟨hsub, hsum, fun i => ?_⟩
    by_contra hgt
    have h2 : mu.getD i 0 + 2 ≤ lam.getD i 0 := by omega
    have hi : i < lam.length := by
      by_contra hge
      have h0 := getD_eq_zero_of_ge (Nat.le_of_not_lt hge); omega
    -- Row i has at least 2 boxes: (i, a) and (i, a+1)
    set a := mu.getD i 0
    have hsk0 : InSkew mu lam i a := ⟨le_rfl, by omega⟩
    have hsk1 : InSkew mu lam i (a + 1) := ⟨Nat.le_succ a, by omega⟩
    have hleT : T i a ≤ T i (a + 1) := hT.1.2.1 i a (a + 1) hsk0 hsk1 (Nat.le_succ a)
    -- In revReadWord, rowRevWord i is a contiguous sublist, and T i (a+1) appears BEFORE T i a!
    have hstrict : (revReadWord mu lam T).Pairwise (· < ·) := by
      rw [hw]
      exact List.pairwise_iff_getElem.mpr (fun a b ha hb hlt => by simp [List.getElem_map, List.getElem_range]; omega)
    have hrow_pw : (rowRevWord mu lam T i).Pairwise (· < ·) := by
      have hmem_r : rowRevWord mu lam T i ∈ (List.range lam.length).map (rowRevWord mu lam T) :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      exact (List.pairwise_flatten.mp hstrict).1 _ hmem_r
    -- Extract indices of T i (a+1) and T i a in rowRevWord i
    have hba : 2 ≤ lam.getD i 0 - a := by omega
    have hlen_row : (rowRevWord mu lam T i).length = lam.getD i 0 - a := by
      simp only [rowRevWord, List.length_reverse, List.length_map, List.length_range]; rfl
    have hidx1 : (lam.getD i 0 - a) - 2 < (rowRevWord mu lam T i).length := by omega
    have hidx0 : (lam.getD i 0 - a) - 1 < (rowRevWord mu lam T i).length := by omega
    have hlt_val : (rowRevWord mu lam T i)[(lam.getD i 0 - a) - 2]'hidx1 <
        (rowRevWord mu lam T i)[(lam.getD i 0 - a) - 1]'hidx0 :=
      List.pairwise_iff_getElem.mp hrow_pw _ _ hidx1 hidx0 (by omega)
    have hval1 : (rowRevWord mu lam T i)[(lam.getD i 0 - a) - 2]'hidx1 = T i (a + 1) := by
      simp only [rowRevWord, List.getElem_reverse, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range]
      congr 1; omega
    have hval0 : (rowRevWord mu lam T i)[(lam.getD i 0 - a) - 1]'hidx0 = T i a := by
      simp only [rowRevWord, List.getElem_reverse, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range]
      congr 1; omega
    rw [hval1, hval0] at hlt_val
    omega
  constructor
  · constructor
    · rintro ⟨T, hT⟩; exact hvis_of_lr T hT
    · intro hvert
      -- Assign row i (when mu_i < lam_i) the entry 1 + #{k < i | mu_k < lam_k}
      let rows := (List.range lam.length).filter (fun i => mu.getD i 0 < lam.getD i 0)
      let T : ℕ → ℕ → ℕ := fun i j =>
        if mu.getD i 0 ≤ j ∧ j < lam.getD i 0 then
          ((List.range i).filter (fun k => mu.getD k 0 < lam.getD k 0)).length + 1
        else 0
      have hrows_len : rows.length = r := by
        have hlen_w : (revReadWord mu lam T).length = r := by
          have := revReadWord_length_add hmu hsub T
          have := hvert.2.1; omega
        rw [revReadWord_of_vertStrip hvert T, List.length_map] at hlen_w
        exact hlen_w
      have hword_T : revReadWord mu lam T = (List.range r).map (· + 1) := by
        rw [revReadWord_of_vertStrip hvert T]
        have hgen : ∀ n : ℕ,
            ((List.range n).filter (fun i => mu.getD i 0 < lam.getD i 0)).map
              (fun i => T i (mu.getD i 0)) =
            (List.range ((List.range n).filter (fun i => mu.getD i 0 < lam.getD i 0)).length).map (· + 1) := by
          intro n
          induction n with
          | zero => rfl
          | succ m ih =>
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
            by_cases hm : mu.getD m 0 < lam.getD m 0
            · rw [if_pos (decide_eq_true hm), List.map_append, ih, List.map_singleton,
                  List.length_append, List.length_singleton, List.range_succ, List.map_append,
                  List.map_singleton]
              congr 1
              dsimp [T]; rw [if_pos ⟨le_rfl, hm⟩]
            · rw [if_neg (by rw [decide_eq_false hm]; decide), List.append_nil]
              exact ih
        rw [hgen lam.length, hrows_len]
      refine ⟨T, ?_, ?_, ?_⟩
      · refine ⟨fun i j => ?_, fun i j₁ j₂ h1 h2 _ => ?_, fun i₁ i₂ j h1 h2 hlt => ?_⟩
        · dsimp [T, InSkew]
          by_cases h : mu.getD i 0 ≤ j ∧ j < lam.getD i 0
          · rw [if_pos h]; exact ⟨fun _ => Nat.succ_pos _, fun _ => h⟩
          · rw [if_neg h]; exact ⟨fun h' => absurd h' h, fun h0 => by omega⟩
        · dsimp [T]; dsimp [InSkew] at h1 h2; rw [if_pos h1, if_pos h2]
        · dsimp [T]; dsimp [InSkew] at h1 h2; rw [if_pos h1, if_pos h2]
          have hlt1 : mu.getD i₁ 0 < lam.getD i₁ 0 := lt_of_le_of_lt h1.1 h1.2
          have hsplit : List.range i₂ = List.range i₁ ++ i₁ :: (List.range (i₂ - i₁ - 1)).map (· + (i₁ + 1)) := by
            have h1' : i₂ = i₁ + (i₂ - i₁) := by omega
            have h2' : i₂ - i₁ = 1 + (i₂ - i₁ - 1) := by omega
            rw [h1', List.range_add, h2', List.range_add]
            simp [List.range_one]; omega
          rw [hsplit, List.filter_append, List.filter_cons, if_pos (decide_eq_true hlt1),
              List.length_append, List.length_cons]
          omega
      · intro a ha
        rw [hword_T]
        have hnod : ((List.range r).map (· + 1)).Nodup := List.nodup_range.map (fun _ _ h => by omega)
        by_cases har : a ≤ r
        · have hmem : a ∈ (List.range r).map (· + 1) :=
            List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩
          have hle := List.nodup_iff_count_le_one.mp hnod a
          have hpos := List.count_pos_iff.mpr hmem
          rw [getD_eq_getElem_nat _ (by simp; omega), List.getElem_replicate]
          omega
        · have hcnt0 : ((List.range r).map (· + 1)).count a = 0 := by
            refine List.count_eq_zero.mpr (fun hmem => ?_)
            rw [List.mem_map] at hmem
            rcases hmem with ⟨j, hj, rfl⟩
            rw [List.mem_range] at hj; omega
          rw [hcnt0, getD_eq_zero_of_ge (by simp; omega)]
      · rw [hword_T]
        exact isLatticeWord_range_succ r
  · intro T₁ T₂ h1 h2
    have hv := hvis_of_lr T₁ h1
    have hw1 := hword_eq T₁ h1
    have hw2 := hword_eq T₂ h2
    have hmap_eq :
        ((List.range lam.length).filter (fun i => mu.getD i 0 < lam.getD i 0)).map
          (fun i => T₁ i (mu.getD i 0)) =
        ((List.range lam.length).filter (fun i => mu.getD i 0 < lam.getD i 0)).map
          (fun i => T₂ i (mu.getD i 0)) := by
      rw [← revReadWord_of_vertStrip hv T₁, ← revReadWord_of_vertStrip hv T₂, hw1, hw2]
    funext i j
    by_cases hsk : InSkew mu lam i j
    · have hj_eq : j = mu.getD i 0 := by
        have := hsk.1; have := hsk.2; have := hv.2.2 i; omega
      subst hj_eq
      have hi : i < lam.length := by
        by_contra hge
        have h0 := getD_eq_zero_of_ge (Nat.le_of_not_lt hge)
        have := hsk.2; omega
      have hmem : i ∈ (List.range lam.length).filter (fun k => mu.getD k 0 < lam.getD k 0) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true (lt_of_le_of_lt hsk.1 hsk.2)⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hidx_eq⟩
      have hget := congrArg (fun l => l.getD idx 0) hmap_eq
      rw [getD_eq_getElem_nat _ (by simp; exact hidx),
          getD_eq_getElem_nat _ (by simp; exact hidx),
          List.getElem_map, List.getElem_map, hidx_eq] at hget
      exact hget
    · have hz1 : T₁ i j = 0 := by have := (h1.1.1 i j).not.mp hsk; omega
      have hz2 : T₂ i j = 0 := by have := (h2.1.1 i j).not.mp hsk; omega
      rw [hz1, hz2]

/-! ### Section 3: Part 3 - Multiplicity 2 for `c((2,1),(2,1);(3,2,1)) = 2` & Counterexample -/

private theorem revReadWord_321_21 (T : ℕ → ℕ → ℕ) :
    revReadWord [2, 1] [3, 2, 1] T = [T 0 2, T 1 1, T 2 0] := by
  rfl

private theorem inSkew_321_21_iff (i j : ℕ) :
    InSkew [2, 1] [3, 2, 1] i j ↔ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by
  dsimp [InSkew]
  rcases i with _ | _ | _ | i
  · simp; omega
  · simp; omega
  · simp
  · simp [List.getD]

private theorem part3_mult2 :
    ∃ T₁ T₂ : ℕ → ℕ → ℕ,
      T₁ ≠ T₂ ∧
      IsLRTableau [2, 1] [3, 2, 1] [2, 1] T₁ ∧
      IsLRTableau [2, 1] [3, 2, 1] [2, 1] T₂ ∧
      (∀ T, IsLRTableau [2, 1] [3, 2, 1] [2, 1] T → T = T₁ ∨ T = T₂) := by
  let T₁ : ℕ → ℕ → ℕ := fun i j =>
    if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 2 else if i = 2 ∧ j = 0 then 1 else 0
  let T₂ : ℕ → ℕ → ℕ := fun i j =>
    if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 2 else 0
  refine ⟨T₁, T₂, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 1) 1
    dsimp [T₁, T₂] at this
    omega
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j; rw [inSkew_321_21_iff]; dsimp [T₁]; split_ifs <;> omega
    · intro i j₁ j₂ h1 h2 _
      rw [inSkew_321_21_iff] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
    · intro i₁ i₂ j h1 h2 hlt
      rw [inSkew_321_21_iff] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
    · intro a ha
      rw [revReadWord_321_21]
      dsimp [T₁]
      rcases a with _ | _ | _ | a
      · omega
      · decide
      · decide
      · have h0 : ([1, 2, 1] : List ℕ).count (a + 3) = 0 := List.count_eq_zero.mpr (by simp)
        have hg : ([2, 1] : List ℕ).getD (a + 2) 0 = 0 := getD_eq_zero_of_ge (by simp)
        exact h0.trans hg.symm
    · intro k hk a ha
      rw [revReadWord_321_21] at hk ⊢
      dsimp [T₁] at hk ⊢
      have hk3 : k ≤ 3 := hk
      by_cases ha2 : a ≤ 2
      · rcases k with _ | _ | _ | _ | k
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · omega
      · have h0 : (([1, 2, 1] : List ℕ).take k).count (a + 1) = 0 := by
          refine List.count_eq_zero.mpr (fun h => ?_)
          have hm := List.mem_of_mem_take h
          simp at hm; omega
        rw [h0]; exact Nat.zero_le _
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j; rw [inSkew_321_21_iff]; dsimp [T₂]; split_ifs <;> omega
    · intro i j₁ j₂ h1 h2 _
      rw [inSkew_321_21_iff] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
    · intro i₁ i₂ j h1 h2 hlt
      rw [inSkew_321_21_iff] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
    · intro a ha
      rw [revReadWord_321_21]
      dsimp [T₂]
      rcases a with _ | _ | _ | a
      · omega
      · decide
      · decide
      · have h0 : ([1, 1, 2] : List ℕ).count (a + 3) = 0 := List.count_eq_zero.mpr (by simp)
        have hg : ([2, 1] : List ℕ).getD (a + 2) 0 = 0 := getD_eq_zero_of_ge (by simp)
        exact h0.trans hg.symm
    · intro k hk a ha
      rw [revReadWord_321_21] at hk ⊢
      dsimp [T₂] at hk ⊢
      have hk3 : k ≤ 3 := hk
      by_cases ha2 : a ≤ 2
      · rcases k with _ | _ | _ | _ | k
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · rcases a with _ | _ | _ | a <;> first | omega | decide
        · omega
      · have h0 : (([1, 1, 2] : List ℕ).take k).count (a + 1) = 0 := by
          refine List.count_eq_zero.mpr (fun h => ?_)
          have hm := List.mem_of_mem_take h
          simp at hm; omega
        rw [h0]; exact Nat.zero_le _
  · intro T ⟨hssyt, hcnt, hlat⟩
    have hc1 : ([T 0 2, T 1 1, T 2 0] : List ℕ).count 1 = 2 := by
      simpa [revReadWord_321_21] using hcnt 1 le_rfl
    have hc2 : ([T 0 2, T 1 1, T 2 0] : List ℕ).count 2 = 1 := by
      simpa [revReadWord_321_21] using hcnt 2 (by omega)
    have hbound : ∀ x ∈ ([T 0 2, T 1 1, T 2 0] : List ℕ), x = 1 ∨ x = 2 := by
      intro x hx
      have hpos : 0 < x := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hssyt.1 0 2).mp ((inSkew_321_21_iff 0 2).mpr (Or.inl ⟨rfl, rfl⟩))
        · exact (hssyt.1 1 1).mp ((inSkew_321_21_iff 1 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact (hssyt.1 2 0).mp ((inSkew_321_21_iff 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      have hc : 0 < (revReadWord [2, 1] [3, 2, 1] T).count x := by
        rw [revReadWord_321_21]; exact List.count_pos_iff.mpr hx
      rw [hcnt x hpos] at hc
      by_contra hne
      have hge3 : 3 ≤ x := by omega
      have h0 : ([2, 1] : List ℕ).getD (x - 1) 0 = 0 := getD_eq_zero_of_ge (by simp; omega)
      omega
    have ha : T 0 2 = 1 ∨ T 0 2 = 2 := hbound (T 0 2) (by simp)
    have hb : T 1 1 = 1 ∨ T 1 1 = 2 := hbound (T 1 1) (by simp)
    have hc : T 2 0 = 1 ∨ T 2 0 = 2 := hbound (T 2 0) (by simp)
    have hlat1 : ([T 0 2] : List ℕ).count 2 ≤ ([T 0 2] : List ℕ).count 1 := by
      have := hlat 1 (by simp [revReadWord_321_21]) 1 le_rfl
      simpa [revReadWord_321_21] using this
    have ha1 : T 0 2 = 1 := by
      rcases ha with h | h
      · exact h
      · rw [h] at hlat1; simp at hlat1
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · rw [ha1, hb, hc] at hc2; simp at hc2
    · right
      funext i j
      by_cases hsk : InSkew [2, 1] [3, 2, 1] i j
      · rw [inSkew_321_21_iff] at hsk
        rcases hsk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T₂, ha1, hb, hc]
      · have h0 : T i j = 0 := by have := (hssyt.1 i j).not.mp hsk; omega
        rw [inSkew_321_21_iff] at hsk
        dsimp [T₂]
        split_ifs with h1 h2 h3
        · exact absurd (Or.inl h1) hsk
        · exact absurd (Or.inr (Or.inl h2)) hsk
        · exact absurd (Or.inr (Or.inr h3)) hsk
        · exact h0
    · left
      funext i j
      by_cases hsk : InSkew [2, 1] [3, 2, 1] i j
      · rw [inSkew_321_21_iff] at hsk
        rcases hsk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T₁, ha1, hb, hc]
      · have h0 : T i j = 0 := by have := (hssyt.1 i j).not.mp hsk; omega
        rw [inSkew_321_21_iff] at hsk
        dsimp [T₁]
        split_ifs with h1 h2 h3
        · exact absurd (Or.inl h1) hsk
        · exact absurd (Or.inr (Or.inl h2)) hsk
        · exact absurd (Or.inr (Or.inr h3)) hsk
        · exact h0
    · rw [ha1, hb, hc] at hc2; simp at hc2

private theorem part3_counterexample :
    ∃ T_bad : ℕ → ℕ → ℕ,
      IsSkewSSYT [2, 1] [3, 2, 1] T_bad ∧
      HasContent [2, 1] [3, 2, 1] T_bad [2, 1] ∧
      ¬ IsLatticeWord (revReadWord [2, 1] [3, 2, 1] T_bad) := by
  let T_bad : ℕ → ℕ → ℕ := fun i j =>
    if i = 0 ∧ j = 2 then 2 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 1 else 0
  refine ⟨T_bad, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j; rw [inSkew_321_21_iff]; dsimp [T_bad]; split_ifs <;> omega
  · intro i j₁ j₂ h1 h2 _
    rw [inSkew_321_21_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  · intro i₁ i₂ j h1 h2 hlt
    rw [inSkew_321_21_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  · intro a ha
    rw [revReadWord_321_21]
    dsimp [T_bad]
    rcases a with _ | _ | _ | a
    · omega
    · decide
    · decide
    · have h0 : ([2, 1, 1] : List ℕ).count (a + 3) = 0 := List.count_eq_zero.mpr (by simp)
      have hg : ([2, 1] : List ℕ).getD (a + 2) 0 = 0 := getD_eq_zero_of_ge (by simp)
      exact h0.trans hg.symm
  · intro hlat
    have h1 := hlat 1 (by simp [revReadWord_321_21]) 1 le_rfl
    rw [revReadWord_321_21] at h1
    dsimp [T_bad] at h1
    simp at h1

/-! ### Section 4: Part 4 - `S_4` Character Orthogonality & Exact LR Bridge on `S_2 × S_2 ≤ S_4` -/

private theorem fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  rcases i with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | v
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · omega

private theorem part4_orthog (i j : Fin 5) :
    charInner (Equiv.Perm (Fin 4)) (irrepS4 i) (irrepS4 j) = if i = j then 24 else 0 := by
  revert i j
  decide

private theorem fixPts4_conj (g σ : Equiv.Perm (Fin 4)) :
    fixPts4 (g * σ * g⁻¹) = fixPts4 σ := by
  dsimp [fixPts4]
  refine Finset.card_bij (fun i _ => g.symm i) ?_ ?_ ?_
  · intro i hi
    have hi' : (g * σ * g⁻¹) i = i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := congrArg (fun x => g.symm x) hi'
    simpa [Equiv.Perm.mul_apply] using h
  · intro i₁ _ i₂ _ h
    exact g.symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨g j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [Equiv.symm_apply_apply, hj]

private theorem fixPtsSq4_conj (g σ : Equiv.Perm (Fin 4)) :
    fixPtsSq4 (g * σ * g⁻¹) = fixPtsSq4 σ := by
  have hsq : (g * σ * g⁻¹) * (g * σ * g⁻¹) = g * (σ * σ) * g⁻¹ := by
    simp [mul_assoc]
  show fixPts4 ((g * σ * g⁻¹) * (g * σ * g⁻¹)) = fixPts4 (σ * σ)
  rw [hsq]
  exact fixPts4_conj g (σ * σ)

private theorem irrepS4_isClassFun (idx : Fin 5) :
    IsClassFun (Equiv.Perm (Fin 4)) (irrepS4 idx) := by
  intro g σ
  have hsgn : Equiv.Perm.sign (g * σ * g⁻¹) = Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign g), mul_assoc, mul_inv_cancel, mul_one]
  dsimp [irrepS4]
  rw [hsgn, fixPts4_conj, fixPtsSq4_conj]

private theorem part4_lr_bridge (muSgn nuSgn : Bool) (idx : Fin 5) :
    let mu := if muSgn then [1, 1] else [2]
    let lam := partS4 idx
    let cond := if nuSgn then IsVertStrip mu lam 2 else IsHorizStrip mu lam 2
    (cond → charInner (Equiv.Perm (Fin 4)) (irrepS4 idx) (indCharSum youngSubgroup22 (irrepS22 muSgn nuSgn)) = 96) ∧
    (¬ cond → charInner (Equiv.Perm (Fin 4)) (irrepS4 idx) (indCharSum youngSubgroup22 (irrepS22 muSgn nuSgn)) = 0) := by
  have hcheck : ∀ (mu lam : List ℕ) (n : ℕ), mu.length ≤ n → lam.length ≤ n →
      (IsHorizStrip mu lam 2 ↔
        (∀ i : Fin n, mu.getD i.1 0 ≤ lam.getD i.1 0) ∧
        lam.sum = mu.sum + 2 ∧
        (∀ i : Fin n, lam.getD (i.1 + 1) 0 ≤ mu.getD i.1 0)) := by
    intro mu lam n hmu hlam
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun i => h1 i.1, h2, fun i => h3 i.1⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, h2, fun i => ?_⟩
      · by_cases hi : i < n
        · exact h1 ⟨i, hi⟩
        · rw [getD_eq_zero_of_ge (by omega)]; exact Nat.zero_le _
      · by_cases hi : i < n
        · exact h3 ⟨i, hi⟩
        · rw [getD_eq_zero_of_ge (by omega)]; exact Nat.zero_le _
  have hvcheck : ∀ (mu lam : List ℕ) (n : ℕ), mu.length ≤ n → lam.length ≤ n →
      (IsVertStrip mu lam 2 ↔
        (∀ i : Fin n, mu.getD i.1 0 ≤ lam.getD i.1 0) ∧
        lam.sum = mu.sum + 2 ∧
        (∀ i : Fin n, lam.getD i.1 0 ≤ mu.getD i.1 0 + 1)) := by
    intro mu lam n hmu hlam
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun i => h1 i.1, h2, fun i => h3 i.1⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, h2, fun i => ?_⟩
      · by_cases hi : i < n
        · exact h1 ⟨i, hi⟩
        · rw [getD_eq_zero_of_ge (by omega)]; exact Nat.zero_le _
      · by_cases hi : i < n
        · exact h3 ⟨i, hi⟩
        · rw [getD_eq_zero_of_ge (by omega)]; exact Nat.zero_le _
  dsimp only; rw [part1_frob _ youngSubgroup22 _ _ (irrepS4_isClassFun idx)]; revert idx; cases muSgn <;> cases nuSgn <;> (simp only [Bool.false_eq_true, ↓reduceIte]; refine fin5_cases ?_ ?_ ?_ ?_ ?_)
  · -- mu = [2], nu = [2], lam = [4]: horiz = true, val = 96
    rw [show partS4 0 = [4] from rfl]
    rw [hcheck [2] [4] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [2], nu = [2], lam = [3, 1]: horiz = true, val = 96
    rw [show partS4 1 = [3, 1] from rfl]
    rw [hcheck [2] [3, 1] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [2], nu = [2], lam = [2, 2]: horiz = true, val = 96
    rw [show partS4 2 = [2, 2] from rfl]
    rw [hcheck [2] [2, 2] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [2], nu = [2], lam = [2, 1, 1]: horiz = false, val = 0
    rw [show partS4 3 = [2, 1, 1] from rfl]
    rw [hcheck [2] [2, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [2], nu = [2], lam = [1, 1, 1, 1]: horiz = false, val = 0
    rw [show partS4 4 = [1, 1, 1, 1] from rfl]
    rw [hcheck [2] [1, 1, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [2], nu = [1, 1], lam = [4]: vert = false, val = 0
    rw [show partS4 0 = [4] from rfl]
    rw [hvcheck [2] [4] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [2], nu = [1, 1], lam = [3, 1]: vert = true, val = 96
    rw [show partS4 1 = [3, 1] from rfl]
    rw [hvcheck [2] [3, 1] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [2], nu = [1, 1], lam = [2, 2]: vert = false, val = 0
    rw [show partS4 2 = [2, 2] from rfl]
    rw [hvcheck [2] [2, 2] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [2], nu = [1, 1], lam = [2, 1, 1]: vert = true, val = 96
    rw [show partS4 3 = [2, 1, 1] from rfl]
    rw [hvcheck [2] [2, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [2], nu = [1, 1], lam = [1, 1, 1, 1]: vert = false, val = 0
    rw [show partS4 4 = [1, 1, 1, 1] from rfl]
    rw [hvcheck [2] [1, 1, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [1, 1], nu = [2], lam = [4]: horiz = false, val = 0
    rw [show partS4 0 = [4] from rfl]
    rw [hcheck [1, 1] [4] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [1, 1], nu = [2], lam = [3, 1]: horiz = true, val = 96
    rw [show partS4 1 = [3, 1] from rfl]
    rw [hcheck [1, 1] [3, 1] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [1, 1], nu = [2], lam = [2, 2]: horiz = false, val = 0
    rw [show partS4 2 = [2, 2] from rfl]
    rw [hcheck [1, 1] [2, 2] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [1, 1], nu = [2], lam = [2, 1, 1]: horiz = true, val = 96
    rw [show partS4 3 = [2, 1, 1] from rfl]
    rw [hcheck [1, 1] [2, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [1, 1], nu = [2], lam = [1, 1, 1, 1]: horiz = false, val = 0
    rw [show partS4 4 = [1, 1, 1, 1] from rfl]
    rw [hcheck [1, 1] [1, 1, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [1, 1], nu = [1, 1], lam = [4]: vert = false, val = 0
    rw [show partS4 0 = [4] from rfl]
    rw [hvcheck [1, 1] [4] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [1, 1], nu = [1, 1], lam = [3, 1]: vert = false, val = 0
    rw [show partS4 1 = [3, 1] from rfl]
    rw [hvcheck [1, 1] [3, 1] 4 (by decide) (by decide)]
    exact ⟨fun h => absurd h (by decide), fun _ => by decide⟩
  · -- mu = [1, 1], nu = [1, 1], lam = [2, 2]: vert = true, val = 96
    rw [show partS4 2 = [2, 2] from rfl]
    rw [hvcheck [1, 1] [2, 2] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [1, 1], nu = [1, 1], lam = [2, 1, 1]: vert = true, val = 96
    rw [show partS4 3 = [2, 1, 1] from rfl]
    rw [hvcheck [1, 1] [2, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩
  · -- mu = [1, 1], nu = [1, 1], lam = [1, 1, 1, 1]: vert = true, val = 96
    rw [show partS4 4 = [1, 1, 1, 1] from rfl]
    rw [hvcheck [1, 1] [1, 1, 1, 1] 4 (by decide) (by decide)]
    exact ⟨fun _ => by decide, fun h => absurd (by decide) h⟩

end OMA.P_mo_300904

open OMA.S_mo_300904
open OMA.P_mo_300904

theorem OMA.solution : type_of% @OMA.S_mo_300904.main :=
  ⟨part1_frob, part1_conj, part2a_pieri, part2b_dual_pieri,
   part3_mult2, part3_counterexample, part4_orthog, part4_lr_bridge⟩
