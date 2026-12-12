import OMAStatements.S_mo_247518

open SimpleGraph Set OMA.S_mo_247518

namespace OMA.ColmezEndEdges

variable {V : Type} {G : SimpleGraph V}

private theorem walk_eq (hT : G.IsTree) {x y : V} {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)

private theorem end_iff_neighbor (hT : G.IsTree) {A : Set V} (hA : PathClosed G A)
    {u v : V} : EndEdge G A u v ↔ OnlyNeighbor G A u v := by
  constructor
  · rintro ⟨hu, hv, huv, hend⟩
    refine ⟨hu, hv, huv, fun w hw huw => ?_⟩
    have hm := hend w hw huw.ne.symm huw.toWalk huw.isPath_toWalk
    exact hT.isAcyclic.eq_snd_of_adj_start huw.isPath_toWalk huv hm |>.symm
  · rintro ⟨hu, hv, huv, huniq⟩
    refine ⟨hu, hv, huv, fun z hz hzu p hp => ?_⟩
    have hn := p.not_nil_of_ne hzu.symm
    have hm : p.snd ∈ p.support := p.getVert_mem_support 1
    rw [← huniq p.snd (hA hu hz p hp hm) (p.adj_snd hn)]
    exact hm

private theorem remove_end {A : Set V} (hA : PathClosed G A) {u v : V}
    (he : EndEdge G A u v) : PathClosed G (A \ {u}) := by
  intro x y hx hy p hp z hz
  refine ⟨hA hx.1 hy.1 p hp hz, ?_⟩
  intro hzu
  have hu : u ∈ p.support := (Set.mem_singleton_iff.mp hzu) ▸ hz
  obtain ⟨q, r, hq, hr, hpq⟩ := hp.mem_support_iff_exists_append.mp hu
  have hxne : x ≠ u := fun h => hx.2 (Set.mem_singleton_iff.mpr h)
  have hyne : y ≠ u := fun h => hy.2 (Set.mem_singleton_iff.mpr h)
  have hvq : v ∈ q.support := by
    simpa using he.2.2.2 x hx.1 hxne q.reverse hq.reverse
  have hvr := he.2.2.2 y hy.1 hyne r hr
  have hp' : (q.append r).IsPath := hpq ▸ hp
  exact (hp'.ne_of_mem_support_of_append he.2.2.1.ne.symm hvq hvr) rfl

private theorem removable_iff_end (hT : G.IsTree) {A : Set V} (hA : PathClosed G A)
    {u : V} (hu : u ∈ A) (hother : ∃ z ∈ A, z ≠ u) :
    PathClosed G (A \ {u}) ↔ ∃! v, EndEdge G A u v := by
  constructor
  · intro hremove
    obtain ⟨z, hz, hzu⟩ := hother
    obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist u z
    let v := p.snd
    have huv : G.Adj u v := p.adj_snd (p.not_nil_of_ne hzu.symm)
    have hv : v ∈ A := hA hu hz p hp (p.getVert_mem_support 1)
    have huniq : ∀ w ∈ A, G.Adj u w → w = v := by
      intro w hw huw
      by_contra hne
      let q : G.Walk w v := .cons huw.symm huv.toWalk
      have hq : q.IsPath := huv.isPath_toWalk.cons (by simp [huw.ne.symm, hne])
      exact (hremove ⟨hw, by simpa using huw.ne.symm⟩
        ⟨hv, by simpa using huv.ne.symm⟩ q hq (z := u) (by simp [q])).2 rfl
    exact ⟨v, (end_iff_neighbor hT hA).2 ⟨hu, hv, huv, huniq⟩,
      fun w hw => huniq w hw.2.1 hw.2.2.1⟩
  · rintro ⟨v, hv, _⟩
    exact remove_end hA hv

private theorem subset_hull (S : Set V) : S ⊆ hull G S :=
  fun _ hx _ _ hsub => hsub hx

private theorem hull_closed (S : Set V) : PathClosed G (hull G S) := by
  intro x y hx hy p hp z hz B hB hsub
  exact hB (hx B hB hsub) (hy B hB hsub) p hp hz

private theorem hull_finite (hT : G.IsTree) {S : Set V} (hS : S.Finite)
    (root : V) : (hull G S).Finite := by
  classical
  let p : ∀ y : V, G.Walk root y :=
    fun y => (hT.connected.exists_path_of_dist root y).choose
  have hp (y : V) : (p y).IsPath :=
    (hT.connected.exists_path_of_dist root y).choose_spec.1
  let F := hS.toFinset.biUnion fun y => (p y).support.toFinset
  have mem_F (x : V) : x ∈ F ↔ ∃ y ∈ S, x ∈ (p y).support := by
    simp [F, Set.Finite.mem_toFinset]
  have hF : PathClosed G (F : Set V) := by
    intro x y hx hy q hq z hz
    obtain ⟨a, ha, hxa⟩ := (mem_F x).mp hx
    obtain ⟨b, hb, hyb⟩ := (mem_F y).mp hy
    let q₁ := (p a).takeUntil x hxa
    let q₂ := (p b).takeUntil y hyb
    let w := q₁.reverse.append q₂
    have heq := walk_eq hT hq w.toPath.property
    have hw : z ∈ w.support :=
      w.support_toPath_subset_support (heq ▸ hz)
    rcases (Walk.mem_support_append_iff _ _).mp hw with hz₁ | hz₂
    · have hz₁' : z ∈ q₁.support := by simpa using hz₁
      exact (mem_F z).mpr ⟨a, ha, (p a).support_takeUntil_subset_support hxa hz₁'⟩
    · exact (mem_F z).mpr ⟨b, hb, (p b).support_takeUntil_subset_support hyb hz₂⟩
  exact F.finite_toSet.subset fun x hx =>
    hx _ hF fun y hy => (mem_F y).mpr ⟨y, hy, (p y).end_mem_support⟩

private theorem end_in_support {S : Set V} {u v : V}
    (he : EndEdge G (hull G S) u v) : u ∈ S := by
  classical
  by_contra hu
  have hsub : S ⊆ hull G S \ {u} :=
    fun x hx => ⟨subset_hull S hx, fun h => hu ((Set.mem_singleton_iff.mp h) ▸ hx)⟩
  exact (he.1 _ (remove_end (hull_closed S) he) hsub).2 rfl

private theorem exists_end_outside (hT : G.IsTree) {A C : Set V}
    (hA : PathClosed G A) (hC : PathClosed G C) (hfin : A.Finite)
    (hnt : A.Nontrivial) (hout : ∃ x ∈ A, x ∉ C) :
    ∃ u v, EndEdge G A u v ∧ u ∉ C := by
  classical
  obtain ⟨root, hrA, hroot, hz⟩ :
      ∃ root ∈ A, (root ∈ C ∨ Disjoint A C) ∧
        ∃ z ∈ A, z ∉ C ∧ root ≠ z := by
    by_cases h : (A ∩ C).Nonempty
    · obtain ⟨root, hroot⟩ := h
      obtain ⟨z, hzA, hzC⟩ := hout
      exact ⟨root, hroot.1, Or.inl hroot.2, z, hzA, hzC,
        fun heq => hzC (heq ▸ hroot.2)⟩
    · have hd : Disjoint A C := Set.disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp h)
      obtain ⟨root, hr, z, hz, hne⟩ := hnt
      exact ⟨root, hr, Or.inr hd, z, hz, fun hzc => Set.disjoint_left.mp hd hz hzc, hne⟩
  obtain ⟨z, hzA, hzC, hrz⟩ := hz
  let hF := hfin.subset (show A \ C ⊆ A from Set.sdiff_subset)
  obtain ⟨u, hu, hmax⟩ :=
    hF.toFinset.exists_max_image (G.dist root) ⟨z, hF.mem_toFinset.mpr ⟨hzA, hzC⟩⟩
  have hu' := hF.mem_toFinset.mp hu
  have hn : root ≠ u := by
    intro heq
    have hle := hmax z (hF.mem_toFinset.mpr ⟨hzA, hzC⟩)
    have hpos := hT.connected.pos_dist_of_ne hrz
    rw [← heq, G.dist_self] at hle
    exact (Nat.not_lt_of_ge hle) hpos
  obtain ⟨p, hp, hl⟩ := hT.connected.exists_path_of_dist root u
  let v := p.reverse.snd
  have huv : G.Adj u v := p.reverse.adj_snd (p.reverse.not_nil_of_ne hn.symm)
  have hv : v ∈ A := hA hu'.1 hrA p.reverse hp.reverse (p.reverse.getVert_mem_support 1)
  refine ⟨u, v, (end_iff_neighbor hT hA).mpr ⟨hu'.1, hv, huv, ?_⟩, hu'.2⟩
  intro w hw huw
  by_contra hne
  have hwp : w ∉ p.support := by
    intro hm
    exact hne (hT.isAcyclic.eq_snd_of_adj_start hp.reverse huw (by simpa using hm))
  have hq := hp.concat hwp huw
  have hwC : w ∉ C := by
    intro hwc
    rcases hroot with hrc | hd
    · exact hu'.2 (hC hrc hwc _ hq (p.support_subset_support_concat huw p.end_mem_support))
    · exact Set.disjoint_left.mp hd hw hwc
  obtain ⟨q, hq', hql⟩ := hT.connected.exists_path_of_dist root w
  have hEq := walk_eq hT hq hq'
  have hstep : G.dist root w = G.dist root u + 1 := by
    rw [← hql, ← hEq, p.length_concat, hl]
  have hle := hmax w (hF.mem_toFinset.mpr ⟨hw, hwC⟩)
  omega

private theorem endpoint_data (hT : G.IsTree) {S A₁ A₂ : Set V}
    (hfin : S.Finite) (hnt : S.Nontrivial)
    (h₁ : PathClosed G A₁) (h₂ : PathClosed G A₂) (hsub : S ⊆ A₁ ∪ A₂) :
    let A := hull G S
    (∀ u v, EndEdge G A u v →
      u ∈ S ∧
      (u ∉ A₁ ∩ A₂ →
        (u ∈ A₁ \ A₂ ∧ ((A₁ ∩ A₂).Nonempty → v ∈ A₁)) ∨
        (u ∈ A₂ \ A₁ ∧ ((A₁ ∩ A₂).Nonempty → v ∈ A₂)))) ∧
    (¬ S ⊆ A₁ ∩ A₂ ↔ ∃ u v, EndEdge G A u v ∧ u ∉ A₁ ∩ A₂) := by
  classical
  dsimp
  have hC : PathClosed G (A₁ ∩ A₂) := by
    intro x y hx hy p hp z hz
    exact ⟨h₁ hx.1 hy.1 p hp hz, h₂ hx.2 hy.2 p hp hz⟩
  constructor
  · intro u v he
    have hu := end_in_support he
    refine ⟨hu, fun hnot => ?_⟩
    have hmem (B D : Set V) (hB : PathClosed G B) (hD : PathClosed G D)
        (huB : u ∈ B) (huD : u ∉ D) (hsBD : S ⊆ B ∪ D)
        (hmeet : (B ∩ D).Nonempty) : v ∈ B := by
      by_cases hd : S ⊆ B
      · exact he.2.1 B hB hd
      · obtain ⟨t, ht, htB⟩ := Set.not_subset.mp hd
        have htD : t ∈ D := (hsBD ht).resolve_left htB
        obtain ⟨e, he₀⟩ := hmeet
        obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist u e
        obtain ⟨q, hq, _⟩ := hT.connected.exists_path_of_dist e t
        let w := p.append q
        have hvw := he.2.2.2 t (subset_hull S ht) (fun h => huD (h ▸ htD))
          w.toPath w.toPath.property
        rcases (Walk.mem_support_append_iff _ _).mp
            (w.support_toPath_subset_support hvw) with hvp | hvq
        · exact hB huB he₀.1 p hp hvp
        · have hvD := hD he₀.2 htD q hq hvq
          by_contra hvB
          have havoid : v ∉ p.reverse.support := fun hv =>
            hvB (hB huB he₀.1 p hp (by simpa using hv))
          have huv := he.2.2.1
          exact huD (hD he₀.2 hvD _ (hp.reverse.concat havoid huv)
            (p.reverse.support_subset_support_concat huv p.reverse.end_mem_support))
    rcases hsub hu with h | h
    · have h' : u ∉ A₂ := fun h' => hnot ⟨h, h'⟩
      exact Or.inl ⟨⟨h, h'⟩, hmem A₁ A₂ h₁ h₂ h h' hsub⟩
    · have h' : u ∉ A₁ := fun h' => hnot ⟨h', h⟩
      exact Or.inr ⟨⟨h, h'⟩,
        fun hm => hmem A₂ A₁ h₂ h₁ h h'
          (by simpa [Set.union_comm] using hsub)
          (by simpa [Set.inter_comm] using hm)⟩
  · constructor
    · intro h
      obtain ⟨x, hx, hxc⟩ := Set.not_subset.mp h
      obtain ⟨y, hy, z, hz, hyz⟩ := hnt
      exact exists_end_outside hT (hull_closed S) hC (hull_finite hT hfin y)
        ⟨y, subset_hull S hy, z, subset_hull S hz, hyz⟩ ⟨x, subset_hull S hx, hxc⟩
    · rintro ⟨u, v, he, huc⟩ h
      exact huc (h (end_in_support he))

end OMA.ColmezEndEdges

theorem OMA.solution : type_of% @OMA.S_mo_247518.main := by
  intro V G hT
  exact ⟨fun _ hA _ _ => OMA.ColmezEndEdges.end_iff_neighbor hT hA,
    fun _ hA _ hu ho => OMA.ColmezEndEdges.removable_iff_end hT hA hu ho,
    fun _ _ _ hf hn h₁ h₂ hs => OMA.ColmezEndEdges.endpoint_data hT hf hn h₁ h₂ hs⟩
