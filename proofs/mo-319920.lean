import OMAStatements.S_mo_319920

/-!
# Proof of MathOverflow 319920

We prove `¬ @PathConnectedSpace (ℕ → ℝ) OMA.S_mo_319920.boxTopology`.
Given any continuous path `γ : [0, 1] → ℕ → ℝ` from `fun _ => 0` to `fun _ => 1` with respect to
the box topology, every coordinate `t ↦ γ t n` is continuous. Letting `s n` be the largest time in
`[0, 1]` where `γ t n = 0` (`s n < 1`), compactness of `[0, 1]` yields a subsequence `s (φ k) → t*`.
In either case (whether `γ t* (φ k) ≠ 0` infinitely often or `= 0` eventually), we obtain a
strictly increasing coordinate sequence `n_k` and times `u_k → t*` with `γ (u_k) (n_k) ≠ γ t* (n_k)`.
The open box `∏ i, V i` avoiding `γ (u_k) (n_k)` in coordinate `n_k` contains `γ t*` while missing
every `γ (u_k)`, contradicting continuity of `γ` at `t*`.
-/

open Set Filter Topology

namespace OMA.P_mo_319920

private lemma exists_strictMono_subseq {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ k ≥ N, P k) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, P (ψ m) := by
  classical
  let f : ℕ → ℕ := Nat.rec (Nat.find (h 0)) fun _ prev => Nat.find (h (prev + 1))
  have hf_step : ∀ m, f m + 1 ≤ f (m + 1) := by
    intro m
    exact (Nat.find_spec (h (f m + 1))).1
  have hf_P : ∀ m, P (f m) := by
    intro m
    induction m with
    | zero => exact (Nat.find_spec (h 0)).2
    | succ m _ => exact (Nat.find_spec (h (f m + 1))).2
  exact ⟨f, strictMono_nat_of_lt_succ fun m => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf_step m),
    hf_P⟩

private lemma box_not_pathConnected (hpc : @PathConnectedSpace (ℕ → ℝ) OMA.S_mo_319920.boxTopology) :
    False := by
  classical
  let : TopologicalSpace (ℕ → ℝ) := OMA.S_mo_319920.boxTopology
  have hpc' : PathConnectedSpace (ℕ → ℝ) := hpc
  let x₀ : ℕ → ℝ := fun _ => 0
  let x₁ : ℕ → ℝ := fun _ => 1
  let γ : Path x₀ x₁ := @PathConnectedSpace.somePath (ℕ → ℝ) _ hpc' x₀ x₁
  have hγ_cont : Continuous γ := γ.continuous
  have h_coord_cont : ∀ n : ℕ, Continuous (fun t : unitInterval => γ t n) := by
    intro n
    rw [continuous_def]
    intro W hW
    let U : Set (ℕ → ℝ) := Set.pi Set.univ (fun i => if i = n then W else Set.univ)
    have hU_open : IsOpen U := by
      refine TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨fun i => if i = n then W else Set.univ, ?_, rfl⟩
      intro i
      dsimp only
      split_ifs
      · exact hW
      · exact isOpen_univ
    have hpre : (fun t : unitInterval => γ t n) ⁻¹' W = γ ⁻¹' U := by
      ext t
      simp [U]
    rw [hpre]
    exact hγ_cont.isOpen_preimage U hU_open
  let A : ℕ → Set ℝ := fun n =>
    Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | (γ (Set.projIcc 0 1 zero_le_one t)) n = 0}
  have hA0 : ∀ n, (0 : ℝ) ∈ A n := by
    intro n
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    show (γ (Set.projIcc 0 1 zero_le_one 0)) n = 0
    rw [Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact congrFun γ.source n
  have hAbdd : ∀ n, BddAbove (A n) := fun n => ⟨1, fun _ ht => ht.1.2⟩
  have hA_closed : ∀ n, IsClosed (A n) := by
    intro n
    refine isClosed_Icc.inter ?_
    have hg : Continuous (fun t : ℝ => (γ (Set.projIcc 0 1 zero_le_one t)) n) :=
      (h_coord_cont n).comp continuous_projIcc
    exact isClosed_singleton.preimage hg
  let s : ℕ → ℝ := fun n => sSup (A n)
  have hs_in_A : ∀ n, s n ∈ A n := fun n => (hA_closed n).csSup_mem ⟨0, hA0 n⟩ (hAbdd n)
  have hs_Icc : ∀ n, s n ∈ Set.Icc (0 : ℝ) 1 := fun n => (hs_in_A n).1
  have hs_zero : ∀ n, (γ ⟨s n, hs_Icc n⟩) n = 0 := by
    intro n
    have hz : (γ (Set.projIcc 0 1 zero_le_one (s n))) n = 0 := (hs_in_A n).2
    rwa [Set.projIcc_of_mem zero_le_one (hs_Icc n)] at hz
  have h1_not : ∀ n, (1 : ℝ) ∉ A n := by
    intro n h1
    have hz : (γ (Set.projIcc 0 1 zero_le_one 1)) n = 0 := h1.2
    rw [Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩] at hz
    have htar : (γ 1) n = 1 := congrFun γ.target n
    change (γ 1) n = 0 at hz
    linarith
  have hs_lt_one : ∀ n, s n < 1 := fun n =>
    lt_of_le_of_ne (hs_Icc n).2 fun h => h1_not n (h ▸ hs_in_A n)
  have h_gt_s_ne : ∀ n (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), s n < t → (γ ⟨t, ht⟩) n ≠ 0 := by
    intro n t ht hlt hzero
    have htA : t ∈ A n := by
      refine ⟨ht, ?_⟩
      show (γ (Set.projIcc 0 1 zero_le_one t)) n = 0
      rw [Set.projIcc_of_mem zero_le_one ht]
      exact hzero
    exact not_le_of_gt hlt (le_csSup (hAbdd n) htA)
  rcases isCompact_Icc.tendsto_subseq hs_Icc with ⟨tstar, htstar_Icc, φ, hφ_mono, hφ_lim⟩
  let t₀ : unitInterval := ⟨tstar, htstar_Icc⟩
  have h_pair : ∃ (nseq : ℕ → ℕ) (u : ℕ → unitInterval),
      StrictMono nseq ∧ Tendsto u atTop (𝓝 t₀) ∧
      ∀ m, (γ (u m)) (nseq m) ≠ (γ t₀) (nseq m) := by
    by_cases hfreq : ∀ N : ℕ, ∃ k ≥ N, (γ t₀) (φ k) ≠ 0
    · rcases exists_strictMono_subseq hfreq with ⟨ψ, hψ_mono, hψ_ne⟩
      refine ⟨fun m => φ (ψ m), fun m => ⟨s (φ (ψ m)), hs_Icc _⟩, hφ_mono.comp hψ_mono, ?_, ?_⟩
      · rw [tendsto_subtype_rng]
        exact hφ_lim.comp hψ_mono.tendsto_atTop
      · intro m
        rw [hs_zero]
        exact (hψ_ne m).symm
    · push Not at hfreq
      rcases hfreq with ⟨K, hK⟩
      have htstar_ne_one : tstar ≠ 1 := by
        intro heq
        have ht0_one : t₀ = (1 : unitInterval) := Subtype.ext heq
        have h1 : (γ t₀) (φ K) = 1 := by
          rw [ht0_one]
          exact congrFun γ.target (φ K)
        have h0 : (γ t₀) (φ K) = 0 := hK K le_rfl
        linarith
      let nseq : ℕ → ℕ := fun m => φ (m + K)
      let u_real : ℕ → ℝ := fun m => min 1 (max (s (nseq m)) tstar + 1 / ((m : ℝ) + 2))
      have hu_Icc : ∀ m, u_real m ∈ Set.Icc (0 : ℝ) 1 := by
        intro m
        refine ⟨?_, min_le_left _ _⟩
        refine le_min zero_le_one ?_
        have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
        have hmax : 0 ≤ max (s (nseq m)) tstar := le_trans htstar_Icc.1 (le_max_right _ _)
        linarith
      have hu_gt_s : ∀ m, s (nseq m) < u_real m := by
        intro m
        refine lt_min (hs_lt_one _) ?_
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith [le_max_left (s (nseq m)) tstar]
      have hu_lim : Tendsto u_real atTop (𝓝 tstar) := by
        have hs_lim' : Tendsto (fun m => s (nseq m)) atTop (𝓝 tstar) :=
          hφ_lim.comp (tendsto_add_atTop_nat K)
        have hmax_lim : Tendsto (fun m => max (s (nseq m)) tstar) atTop (𝓝 (max tstar tstar)) :=
          hs_lim'.max tendsto_const_nhds
        have hinv_lim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine (hbase.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
          dsimp [Function.comp]
          push_cast
          ring
        have hsum_lim : Tendsto (fun m => max (s (nseq m)) tstar + 1 / ((m : ℝ) + 2))
            atTop (𝓝 (max tstar tstar + 0)) := hmax_lim.add hinv_lim
        have hmin_lim := (tendsto_const_nhds (x := (1 : ℝ))).min hsum_lim
        simpa [u_real, min_eq_right htstar_Icc.2] using hmin_lim
      refine ⟨nseq, fun m => ⟨u_real m, hu_Icc m⟩,
        fun a b hab => hφ_mono (Nat.add_lt_add_right hab K), ?_, ?_⟩
      · rw [tendsto_subtype_rng]
        exact hu_lim
      · intro m
        rw [hK (m + K) (Nat.le_add_left K m)]
        exact h_gt_s_ne (nseq m) (u_real m) (hu_Icc m) (hu_gt_s m)
  rcases h_pair with ⟨nseq, u, hn_mono, hu_lim, hne⟩
  let V : ℕ → Set ℝ := fun i =>
    if h : ∃ m, nseq m = i then ({(γ (u h.choose)) i}ᶜ) else Set.univ
  have hV_open : ∀ i, IsOpen (V i) := by
    intro i
    dsimp [V]
    split_ifs
    · exact isClosed_singleton.isOpen_compl
    · exact isOpen_univ
  let U : Set (ℕ → ℝ) := Set.pi Set.univ V
  have hU_open : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, hV_open, rfl⟩
  have ht0_in_U : γ t₀ ∈ U := by
    intro i _
    dsimp [V]
    split_ifs with h
    · set m' := Classical.choose h
      have hch : nseq m' = i := Classical.choose_spec h
      intro hmem
      rw [Set.mem_singleton_iff] at hmem
      apply hne m'
      rw [hch]
      exact hmem.symm
    · exact Set.mem_univ _
  have hγ_tendsto : Tendsto (fun m => γ (u m)) atTop (𝓝 (γ t₀)) :=
    (hγ_cont.tendsto t₀).comp hu_lim
  have hev : ∀ᶠ m in atTop, γ (u m) ∈ U := hγ_tendsto.eventually (hU_open.mem_nhds ht0_in_U)
  rcases eventually_atTop.1 hev with ⟨M, hM⟩
  have h_in := hM M le_rfl (nseq M) (Set.mem_univ _)
  have hex : ∃ m, nseq m = nseq M := ⟨M, rfl⟩
  have hch_eq : hex.choose = M := hn_mono.injective hex.choose_spec
  dsimp [V] at h_in
  rw [dif_pos hex] at h_in
  rw [hch_eq] at h_in
  exact h_in rfl

end OMA.P_mo_319920

/-- Negative proof of `OMA.S_mo_319920.main`: the countable box power of `ℝ` is not path connected. -/
theorem OMA.solution : type_of% @OMA.S_mo_319920.main :=
  OMA.P_mo_319920.box_not_pathConnected
