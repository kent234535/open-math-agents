import OMAStatements.S_mo_462388

/-!
# Separability and metrizability of finite-field products (Proof)

We prove `OMA.S_mo_462388.main`.
With the discrete topology on `ZMod p` for prime `p`, the countable product `Nat -> ZMod p`
is metrizable, while `(Nat -> Bool) -> ZMod p` is compact by Tychonoff and totally
disconnected as a product of discrete spaces. It is separable because functions depending
on finitely many initial coordinates of `Nat -> Bool` form a countable dense subset, and it
fails to be first-countable (hence is not metrizable) because any countable family of
finite-support cylinders misses an index `s0 : Nat -> Bool` by uncountability of `Nat -> Bool`.
-/

namespace OMA.P_mo_462388

open Classical

private noncomputable def cyl (p : ℕ) (k : ℕ) (g : (Fin k → Bool) → ZMod p) :
    (ℕ → Bool) → ZMod p :=
  fun s => g (fun i => s i)

private lemma dense_cyl (p : ℕ) :
    @Dense ((ℕ → Bool) → ZMod p)
      (@Pi.topologicalSpace (ℕ → Bool) (fun _ => ZMod p) (fun _ => ⊥))
      (Set.range fun q : Σ k : ℕ, (Fin k → Bool) → ZMod p => cyl p q.1 q.2) := by
  let : TopologicalSpace (ZMod p) := ⊥
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨f, hf⟩ := hUne
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hIU⟩ := hU f hf
  let K : ℕ := (I ×ˢ I).sup fun st =>
    if h : st.1 ≠ st.2 then Nat.find (Function.ne_iff.mp h) + 1 else 0
  have hproj_inj : ∀ s ∈ I, ∀ t ∈ I,
      (fun i : Fin K => s i) = (fun i : Fin K => t i) → s = t := by
    intro s hs t ht heq
    by_contra hst
    have hmem : (s, t) ∈ I ×ˢ I := Finset.mem_product.mpr ⟨hs, ht⟩
    have hlt : Nat.find (Function.ne_iff.mp hst) < K := by
      have hle : (if h : s ≠ t then Nat.find (Function.ne_iff.mp h) + 1 else 0) ≤ K :=
        Finset.le_sup (f := fun st : (ℕ → Bool) × (ℕ → Bool) =>
          if h : st.1 ≠ st.2 then Nat.find (Function.ne_iff.mp h) + 1 else 0) hmem
      rw [dif_pos hst] at hle
      omega
    have hdiff := Nat.find_spec (Function.ne_iff.mp hst)
    have hsame := congr_fun heq ⟨Nat.find (Function.ne_iff.mp hst), hlt⟩
    exact hdiff hsame
  let g : (Fin K → Bool) → ZMod p := fun w =>
    if h : ∃ s ∈ I, (fun i : Fin K => s i) = w then f (Classical.choose h) else 0
  refine ⟨cyl p K g, hIU ?_, ⟨⟨K, g⟩, rfl⟩⟩
  intro s hs
  have hex : ∃ s' ∈ I, (fun i : Fin K => s' i) = (fun i : Fin K => s i) := ⟨s, hs, rfl⟩
  have hch_mem : Classical.choose hex ∈ I := (Classical.choose_spec hex).1
  have hch_eq : (fun i : Fin K => (Classical.choose hex) i) = (fun i : Fin K => s i) :=
    (Classical.choose_spec hex).2
  have hs_eq : Classical.choose hex = s := hproj_inj _ hch_mem s hs hch_eq
  have hcyl_eq : cyl p K g s = f s := by
    change g (fun i : Fin K => s i) = f s
    simp only [g, dif_pos hex, hs_eq]
  rw [hcyl_eq]
  exact (hu s hs).2

private lemma not_metrizable_cantor_pow (p : ℕ) (hp : Nat.Prime p) :
    letI : TopologicalSpace (ZMod p) := ⊥
    ¬ TopologicalSpace.MetrizableSpace ((ℕ → Bool) → ZMod p) := by
  let : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  intro hmet
  have : TopologicalSpace.MetrizableSpace ((ℕ → Bool) → ZMod p) := hmet
  obtain ⟨b, hb⟩ := Filter.exists_antitone_basis (nhds (0 : (ℕ → Bool) → ZMod p))
  have hmem_pi : ∀ n : ℕ, ∃ I : Finset (ℕ → Bool),
      {g : (ℕ → Bool) → ZMod p | ∀ s ∈ I, g s = 0} ⊆ b n := by
    intro n
    have hbn : b n ∈ nhds (0 : (ℕ → Bool) → ZMod p) := hb.mem n
    obtain ⟨U, hUsub, hUopen, hU0⟩ := mem_nhds_iff.mp hbn
    rw [isOpen_pi_iff] at hUopen
    obtain ⟨I, u, hu, hIU⟩ := hUopen 0 hU0
    refine ⟨I, fun g hg => hUsub (hIU fun s hs => ?_)⟩
    simpa [hg s hs] using (hu s hs).2
  choose I hI using hmem_pi
  have hcnt : (⋃ n : ℕ, (I n : Set (ℕ → Bool))).Countable :=
    Set.countable_iUnion fun n => (I n).countable_toSet
  have hex_not : ∃ s₀ : ℕ → Bool, s₀ ∉ ⋃ n : ℕ, (I n : Set (ℕ → Bool)) := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set (ℕ → Bool)).Countable :=
      hcnt.mono fun s _ => hall s
    have : Countable (ℕ → Bool) := Set.countable_univ_iff.mp huniv
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨m, hm⟩ := hg (fun n => !(g n n))
    have hcontr : g m m = !(g m m) := congr_fun hm m
    cases hgm : g m m <;> simp [hgm] at hcontr
  obtain ⟨s₀, hs₀⟩ := hex_not
  have hU0 : {g : (ℕ → Bool) → ZMod p | g s₀ = 0} ∈ nhds (0 : (ℕ → Bool) → ZMod p) := by
    refine IsOpen.mem_nhds ?_ rfl
    change IsOpen ((fun g : (ℕ → Bool) → ZMod p => g s₀) ⁻¹' {(0 : ZMod p)})
    exact (isOpen_discrete ({(0 : ZMod p)} : Set (ZMod p))).preimage (continuous_apply s₀)
  obtain ⟨n, hbn⟩ := hb.mem_iff.mp hU0
  let g₀ : (ℕ → Bool) → ZMod p := fun s => if s = s₀ then 1 else 0
  have hg₀_mem : g₀ ∈ {g : (ℕ → Bool) → ZMod p | ∀ s ∈ I n, g s = 0} := by
    intro s hs
    have hne : s ≠ s₀ := fun heq => hs₀ (Set.mem_iUnion.mpr ⟨n, heq ▸ hs⟩)
    simp [g₀, hne]
  have hg₀_0 : g₀ s₀ = 0 := hbn (hI n hg₀_mem)
  simp [g₀] at hg₀_0

end OMA.P_mo_462388

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  let : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : CompactSpace (ZMod p) := Finite.compactSpace
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨Set.range fun q : Σ k : ℕ, (Fin k → Bool) → ZMod p =>
        OMA.P_mo_462388.cyl p q.1 q.2, Set.countable_range _, ?_⟩
    exact OMA.P_mo_462388.dense_cyl p
  · exact OMA.P_mo_462388.not_metrizable_cantor_pow p hp
