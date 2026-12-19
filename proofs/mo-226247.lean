import OMAStatements.S_mo_226247

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_226247.main := by
  intro X E ι _ _ _ _ _ _ c u cover conn hu s hs hs0
  obtain ⟨a, ha⟩ := hs0
  constructor
  · rintro ⟨t, ht, b, hb⟩
    let p : X → ℂ := fun x => s x * t x
    have hp (i : ι) : AnalyticOnNhd ℂ (p ∘ c i) (c i).source := by
      intro z hz
      apply ((hs i z hz).mul (ht i z hz)).congr
      filter_upwards [(c i).open_source.mem_nhds hz] with w hw
      change s (c i w) * u i w * (t (c i w) / u i w) = s (c i w) * t (c i w)
      rw [mul_assoc, mul_div_cancel₀ _ (hu i w hw)]
    have cp : Continuous p := by
      apply continuous_iff_continuousAt.mpr
      intro x
      obtain ⟨i, hi⟩ := cover x
      exact ((c i).continuousAt_iff_continuousAt_comp_right hi).mpr
        ((hp i _ ((c i).map_target hi)).continuousAt)
    obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cp.norm.continuousOn
    have po : IsOpen {x | p x = p m} := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      change p x = p m at hx
      obtain ⟨i, hi⟩ := cover x
      have mx : IsMaxOn (norm ∘ (p ∘ c i)) (c i).source ((c i).symm x) := by
        intro z _
        change ‖p (c i z)‖ ≤ ‖p (c i ((c i).symm x))‖
        rw [(c i).right_inv hi, hx]
        exact hm (mem_univ _)
      have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (conn i)
        (c i).open_source (hp i).differentiableOn ((c i).map_target hi) mx
      filter_upwards [(c i).open_target.mem_nhds hi] with y hy
      have e : p (c i ((c i).symm y)) = p (c i ((c i).symm x)) :=
        he ((c i).map_target hy)
      rwa [(c i).right_inv hy, (c i).right_inv hi, hx] at e
    have pp : {x | p x = p m} = univ :=
      IsClopen.eq_univ ⟨isClosed_eq cp continuous_const, po⟩ ⟨m, rfl⟩
    have constp (x : X) : p x = p m := show x ∈ {x | p x = p m} from by rw [pp]; trivial
    intro x hx
    have zero (y : X) : s y * t y = 0 := by
      change p y = 0
      rw [constp y, ← constp x]
      exact mul_eq_zero_of_left hx _
    let Z := interior {y | t y = 0}
    have za : a ∈ Z := by
      obtain ⟨i, hi⟩ := cover a
      have hv := (hs i _ ((c i).map_target hi)).continuousAt.comp
        ((c i).continuousAt_symm hi)
      have hn : s (c i ((c i).symm a)) * u i ((c i).symm a) ≠ 0 := by
        rw [(c i).right_inv hi]
        exact mul_ne_zero ha (hu i _ ((c i).map_target hi))
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hv.eventually_ne hn, (c i).open_target.mem_nhds hi] with y h hy
      change s (c i ((c i).symm y)) * u i ((c i).symm y) ≠ 0 at h
      rw [(c i).right_inv hy] at h
      exact (mul_eq_zero.mp (zero y)).resolve_left (fun e => h (mul_eq_zero_of_left e _))
    have zc : IsClosed Z := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      obtain ⟨i, hi⟩ := cover y
      filter_upwards [(c i).open_target.mem_nhds hi] with w hw
      intro zw
      have ev : (fun z => t (c i z) / u i z) =ᶠ[𝓝 ((c i).symm w)] fun _ => 0 := by
        have hn : ∀ᶠ z in 𝓝 ((c i).symm w), c i z ∈ Z :=
          ((c i).continuousAt ((c i).map_target hw)).eventually
            (isOpen_interior.mem_nhds (by rw [(c i).right_inv hw]; exact zw : c i ((c i).symm w) ∈ Z))
        filter_upwards [hn] with z hz
        rw [show t (c i z) = 0 from (show c i z ∈ {y | t y = 0} from interior_subset hz), zero_div]
      have e := (ht i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (conn i) ((c i).map_target hw) ev
      apply hy
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(c i).open_target.mem_nhds hi] with v h
      have eq : t (c i ((c i).symm v)) / u i ((c i).symm v) = 0 :=
        e ((c i).map_target h)
      rw [(c i).right_inv h, div_eq_iff (hu i _ ((c i).map_target h)), zero_mul] at eq
      exact eq
    have zu : Z = univ := IsClopen.eq_univ ⟨zc, isOpen_interior⟩ ⟨a, za⟩
    exact hb (show b ∈ {y | t y = 0} from interior_subset (show b ∈ Z by rw [zu]; trivial))
  · intro hn
    refine ⟨fun x => (s x)⁻¹, ?_, a, inv_ne_zero ha⟩
    intro i z hz
    apply ((hs i z hz).inv (mul_ne_zero (hn _) (hu i z hz))).congr
    filter_upwards with w
    change (s (c i w) * u i w)⁻¹ = (s (c i w))⁻¹ / u i w
    rw [div_eq_mul_inv, mul_inv]
