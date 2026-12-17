import OMAStatements.S_mo_250179

namespace OMA.P_mo_250179

open OMA.S_mo_250179

private theorem switchSign_symm {V : Type} {σ : V → V → Bool}
    (hσ : ∀ u v : V, σ u v = σ v u) (f : V → Bool) (u v : V) :
    switchSign σ f u v = switchSign σ f v u := by
  unfold switchSign
  rw [hσ u v]
  cases σ v u <;> cases f u <;> cases f v <;> rfl

private theorem walkParity_append {V : Type} {G : SimpleGraph V} (σ : V → V → Bool)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkParity σ (p.append q) = xor (walkParity σ p) (walkParity σ q) := by
  induction p with
  | nil => simp [walkParity]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkParity, ih]
    cases σ _ _ <;> cases walkParity σ p <;> cases walkParity σ q <;> rfl

private theorem walkParity_concat {V : Type} {G : SimpleGraph V} (σ : V → V → Bool)
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    walkParity σ (p.concat h) = xor (walkParity σ p) (σ v w) := by
  rw [SimpleGraph.Walk.concat_eq_append, walkParity_append]
  simp [walkParity]

private theorem walkParity_reverse {V : Type} {G : SimpleGraph V} {σ : V → V → Bool}
    (hσ : ∀ u v : V, σ u v = σ v u) {u v : V} (p : G.Walk u v) :
    walkParity σ p.reverse = walkParity σ p := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkParity_append]
    simp only [walkParity, ih, hσ b a, Bool.xor_false]
    cases σ a b <;> cases walkParity σ p <;> rfl

private theorem walkParity_eq_xor_of_potential {V : Type} {G : SimpleGraph V}
    {σ : V → V → Bool} {f : V → Bool}
    (hf : ∀ u v : V, G.Adj u v → σ u v = xor (f u) (f v))
    {u v : V} (p : G.Walk u v) :
    walkParity σ p = xor (f u) (f v) := by
  induction p with
  | nil => simp [walkParity]
  | cons h p ih =>
    simp only [walkParity, hf _ _ h, ih]
    cases f _ <;> cases f _ <;> cases f _ <;> rfl

private theorem walk_decompose_last {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hlen : 1 ≤ p.length) :
    ∃ (u : V) (q : G.Walk a u) (h : G.Adj u b), p = q.concat h := by
  induction p with
  | nil => simp at hlen
  | @cons a c b h₁ p ih =>
    cases p with
    | nil => exact ⟨a, .nil, h₁, rfl⟩
    | @cons _ d _ h₂ p' =>
      obtain ⟨u, q, hlast, hq⟩ := ih (by simp)
      refine ⟨u, .cons h₁ q, hlast, ?_⟩
      simp [hq]

private theorem isTrail_of_three_le_length_of_tail_nodup {V : Type} {G : SimpleGraph V}
    {v : V} (c : G.Walk v v) (hlen : 3 ≤ c.length) (hnodup : c.support.tail.Nodup) :
    c.IsTrail := by
  rw [SimpleGraph.Walk.isTrail_def]
  cases c with
  | nil => simp at hlen
  | @cons _ u _ h₁ p =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    have hp_nodup : p.support.Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hnodup
    have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' hp_nodup
    refine ⟨?_, hp_path.isTrail.edges_nodup⟩
    intro hmem
    have hp_len : 2 ≤ p.length := by
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
    obtain ⟨w, q, hlast, hp_eq⟩ := walk_decompose_last p (by omega)
    rw [hp_eq, SimpleGraph.Walk.edges_concat] at hmem
    simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hq_mem | heq
    · have hv_mem : v ∈ q.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q hq_mem
      rw [hp_eq, SimpleGraph.Walk.support_concat] at hp_nodup
      have hdup := List.nodup_append.mp hp_nodup
      exact hdup.2.2 v hv_mem v (List.mem_singleton_self v) rfl
    · have hu_eq_w : u = w := by
        have h1 : (s(v, u) : Sym2 V) = s(w, v) := heq
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨hvw, _⟩ | ⟨_, huw⟩
        · exact absurd hvw (G.ne_of_adj hlast).symm
        · exact huw
      have hq_len : 1 ≤ q.length := by
        rw [hp_eq, SimpleGraph.Walk.length_concat] at hp_len
        omega
      cases q with
      | nil => cases hq_len
      | @cons _ x _ hx q' =>
        rw [hp_eq, SimpleGraph.Walk.support_concat] at hp_nodup
        simp only [SimpleGraph.Walk.support_cons, List.cons_append, List.nodup_cons] at hp_nodup
        have hw_mem : w ∈ q'.support ++ [v] :=
          List.mem_append_left _ (SimpleGraph.Walk.end_mem_support q')
        exact hp_nodup.1 (hu_eq_w ▸ hw_mem)

private theorem isCycle_of_three_le_length_of_tail_nodup {V : Type} {G : SimpleGraph V}
    {v : V} (c : G.Walk v v) (hlen : 3 ≤ c.length) (hnodup : c.support.tail.Nodup) :
    c.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨isTrail_of_three_le_length_of_tail_nodup c hlen hnodup, ?_, hnodup⟩
  intro hnil
  subst hnil
  simp at hlen

private theorem connected_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have : Nonempty ({v} : Set V) := ⟨⟨v, Set.mem_singleton v⟩⟩
  refine ⟨fun a b => ?_⟩
  have hab : a = b := Subtype.ext (by
    have ha : a.1 = v := a.2
    have hb : b.1 = v := b.2
    rw [ha, hb])
  rw [hab]

private theorem connected_of_walk {V : Type} {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) :
    (G.induce {x : V | x ∈ q.support}).Connected := by
  have hreach : ∀ (x : {x : V | x ∈ q.support}),
      (G.induce {x : V | x ∈ q.support}).Reachable ⟨a, SimpleGraph.Walk.start_mem_support q⟩ x := by
    intro ⟨x, hx⟩
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact SimpleGraph.Reachable.refl _
    | @cons u w z h p ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact SimpleGraph.Reachable.refl _
      · have hstep : (G.induce {x : V | x ∈ (SimpleGraph.Walk.cons h p).support}).Adj
            ⟨u, SimpleGraph.Walk.start_mem_support _⟩
            ⟨w, by simp [SimpleGraph.Walk.support_cons]⟩ := h
        have hsub : ∀ y : V, y ∈ p.support → y ∈ (SimpleGraph.Walk.cons h p).support :=
          fun y hy => by simp [SimpleGraph.Walk.support_cons, hy]
        obtain ⟨walk_p⟩ := ih hx'
        let f : G.induce {y : V | y ∈ p.support} →g
            G.induce {y : V | y ∈ (SimpleGraph.Walk.cons h p).support} :=
          { toFun := fun y => ⟨y.1, hsub y.1 y.2⟩
            map_rel' := fun hadj => hadj }
        exact ⟨SimpleGraph.Walk.cons hstep (walk_p.map f)⟩
  have : Nonempty {x : V | x ∈ q.support} := ⟨⟨a, SimpleGraph.Walk.start_mem_support q⟩⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

-- Part 1: Unsigned K_3-minor-free ↔ IsAcyclic

private theorem not_isMinor_K3_of_isAcyclic {V : Type} (G : SimpleGraph V)
    (hacyc : G.IsAcyclic) : ¬ IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  rintro ⟨φ, _, hdisj, hconn, hadj⟩
  obtain ⟨u0, hu0, v1, hv1, h01⟩ := hadj 0 1 (by decide)
  obtain ⟨u1, hu1, v2, hv2, h12⟩ := hadj 1 2 (by decide)
  obtain ⟨u2, hu2, v0, hv0, h20⟩ := hadj 2 0 (by decide)
  obtain ⟨w0⟩ := (hconn 0).preconnected ⟨v0, hv0⟩ ⟨u0, hu0⟩
  obtain ⟨w1⟩ := (hconn 1).preconnected ⟨v1, hv1⟩ ⟨u1, hu1⟩
  obtain ⟨w2⟩ := (hconn 2).preconnected ⟨v2, hv2⟩ ⟨u2, hu2⟩
  let p0 := w0.toPath
  let p1 := w1.toPath
  let p2 := w2.toPath
  let q0 : G.Walk v0 u0 := p0.1.map (⟨Subtype.val, fun h => h⟩ : G.induce (φ 0) →g G)
  let q1 : G.Walk v1 u1 := p1.1.map (⟨Subtype.val, fun h => h⟩ : G.induce (φ 1) →g G)
  let q2 : G.Walk v2 u2 := p2.1.map (⟨Subtype.val, fun h => h⟩ : G.induce (φ 2) →g G)
  have hq0_nodup : q0.support.Nodup := by
    dsimp only [q0]
    rw [SimpleGraph.Walk.support_map]
    exact p0.2.support_nodup.map Subtype.val_injective
  have hq1_nodup : q1.support.Nodup := by
    dsimp only [q1]
    rw [SimpleGraph.Walk.support_map]
    exact p1.2.support_nodup.map Subtype.val_injective
  have hq2_nodup : q2.support.Nodup := by
    dsimp only [q2]
    rw [SimpleGraph.Walk.support_map]
    exact p2.2.support_nodup.map Subtype.val_injective
  have hq0_mem : ∀ x ∈ q0.support, x ∈ φ 0 := by
    intro x hx
    dsimp only [q0] at hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hq1_mem : ∀ x ∈ q1.support, x ∈ φ 1 := by
    intro x hx
    dsimp only [q1] at hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hq2_mem : ∀ x ∈ q2.support, x ∈ φ 2 := by
    intro x hx
    dsimp only [q2] at hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  let c : G.Walk v0 v0 :=
    q0.append (.cons h01 (q1.append (.cons h12 (q2.append (.cons h20 .nil)))))
  have hc_len : 3 ≤ c.length := by
    dsimp only [c]
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil]
    omega
  have hc_sup : c.support.tail = q0.support.tail ++ q1.support ++ q2.support ++ [v0] := by
    dsimp only [c]
    simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.append_assoc]
    cases hq0 : q0.support with
    | nil => exact absurd hq0 (SimpleGraph.Walk.support_ne_nil q0)
    | cons a l => simp
  have hc_tail_nodup : c.support.tail.Nodup := by
    rw [hc_sup]
    have hcons : v0 :: q0.support.tail = q0.support := SimpleGraph.Walk.cons_tail_support q0
    rw [← hcons, List.nodup_cons] at hq0_nodup
    have h0_mem : ∀ x ∈ q0.support.tail, x ∈ φ 0 := fun x hx =>
      hq0_mem x (List.mem_of_mem_tail hx)
    have hdisj01 : ∀ x ∈ q0.support.tail, ∀ y ∈ q1.support, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      exact Set.disjoint_left.mp (hdisj 0 1 (by decide)) (h0_mem x hx) (hq1_mem x hy)
    have hdisj02 : ∀ x ∈ q0.support.tail, ∀ y ∈ q2.support, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      exact Set.disjoint_left.mp (hdisj 0 2 (by decide)) (h0_mem x hx) (hq2_mem x hy)
    have hdisj12 : ∀ x ∈ q1.support, ∀ y ∈ q2.support, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      exact Set.disjoint_left.mp (hdisj 1 2 (by decide)) (hq1_mem x hx) (hq2_mem x hy)
    have hdisj1v : ∀ x ∈ q1.support, x ≠ v0 := by
      intro x hx hxy
      subst hxy
      exact Set.disjoint_left.mp (hdisj 0 1 (by decide)) hv0 (hq1_mem x hx)
    have hdisj2v : ∀ x ∈ q2.support, x ≠ v0 := by
      intro x hx hxy
      subst hxy
      exact Set.disjoint_left.mp (hdisj 0 2 (by decide)) hv0 (hq2_mem x hx)
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hq0_nodup.2, hq1_nodup, hdisj01⟩, hq2_nodup, ?_⟩, List.nodup_singleton v0, ?_⟩
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx0 | hx1
      · exact hdisj02 x hx0 y hy
      · exact hdisj12 x hx1 y hy
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rcases List.mem_append.mp hx with hx01 | hx2
      · rcases List.mem_append.mp hx01 with hx0 | hx1
        · intro h; subst h; exact hq0_nodup.1 hx0
        · exact hdisj1v x hx1
      · exact hdisj2v x hx2
  exact hacyc c (isCycle_of_three_le_length_of_tail_nodup c hc_len hc_tail_nodup)

private theorem isMinor_K3_of_not_isAcyclic {V : Type} (G : SimpleGraph V)
    (hnot : ¬ G.IsAcyclic) : IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  unfold SimpleGraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨v0, c, hcyc⟩ := hnot
  have hlen : 3 ≤ c.length := hcyc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ v1 _ h01 p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ v2 _ h12 p2 =>
      have hp2_len : 1 ≤ p2.length := by simp at hlen; omega
      obtain ⟨u, q, hlast, hp2_eq⟩ := walk_decompose_last p2 hp2_len
      have htail : (v1 :: (q.support ++ [v0])).Nodup := by
        have hnd := hcyc.support_nodup
        rw [hp2_eq] at hnd
        simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat] using hnd
      rw [List.nodup_cons] at htail
      have hv1_not_q : v1 ∉ q.support := fun h => htail.1 (List.mem_append_left _ h)
      have hv1_ne_v0 : v1 ≠ v0 := fun h => htail.1 (List.mem_append_right _ (by simp [h]))
      have hv0_not_q : v0 ∉ q.support := by
        have hnd := List.nodup_append.mp htail.2
        intro h
        exact hnd.2.2 v0 h v0 (List.mem_singleton_self v0) rfl
      let φ : Fin 3 → Set V := fun i =>
        match i with
        | ⟨0, _⟩ => {v0}
        | ⟨1, _⟩ => {v1}
        | ⟨2, _⟩ => {x : V | x ∈ q.support}
      refine ⟨φ, ?_, ?_, ?_, ?_⟩
      · intro w
        fin_cases w
        · exact ⟨v0, Set.mem_singleton v0⟩
        · exact ⟨v1, Set.mem_singleton v1⟩
        · exact ⟨v2, SimpleGraph.Walk.start_mem_support q⟩
      · intro w1 w2 hne
        fin_cases w1 <;> fin_cases w2 <;> try contradiction
        · exact Set.disjoint_singleton.mpr hv1_ne_v0.symm
        · exact Set.disjoint_singleton_left.mpr hv0_not_q
        · exact Set.disjoint_singleton.mpr hv1_ne_v0
        · exact Set.disjoint_singleton_left.mpr hv1_not_q
        · exact Set.disjoint_singleton_right.mpr hv0_not_q
        · exact Set.disjoint_singleton_right.mpr hv1_not_q
      · intro w
        fin_cases w
        · exact connected_singleton G v0
        · exact connected_singleton G v1
        · exact connected_of_walk q
      · intro w1 w2 hadj
        have hne : w1 ≠ w2 := hadj
        fin_cases w1 <;> fin_cases w2 <;> try contradiction
        · exact ⟨v0, rfl, v1, rfl, h01⟩
        · exact ⟨v0, rfl, u, SimpleGraph.Walk.end_mem_support q, G.symm.symm _ _ hlast⟩
        · exact ⟨v1, rfl, v0, rfl, G.symm.symm _ _ h01⟩
        · exact ⟨v1, rfl, v2, SimpleGraph.Walk.start_mem_support q, h12⟩
        · exact ⟨u, SimpleGraph.Walk.end_mem_support q, v0, rfl, hlast⟩
        · exact ⟨v2, SimpleGraph.Walk.start_mem_support q, v1, rfl, G.symm.symm _ _ h12⟩

private theorem not_isMinor_K3_iff_isAcyclic {V : Type} (G : SimpleGraph V) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 3)) G ↔ G.IsAcyclic :=
  ⟨fun h => by_contra fun hn => h (isMinor_K3_of_not_isAcyclic G hn),
    not_isMinor_K3_of_isAcyclic G⟩

-- Part 2: Signed odd-K_3-minor-free ↔ IsBalanced ↔ even cycles

private theorem not_isSignedMinor_oddK3_of_isBalanced {V : Type} (G : SimpleGraph V)
    (σ : V → V → Bool) (hbal : IsBalanced G σ) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ := by
  obtain ⟨g, hg⟩ := hbal
  rintro ⟨f, φ, hne, _, hconn, hadj⟩
  let h : V → Bool := fun x => xor (g x) (f x)
  have hsw : ∀ u v : V, G.Adj u v → switchSign σ f u v = xor (h u) (h v) := by
    intro u v huv
    unfold switchSign
    dsimp only [h]
    rw [hg u v huv]
    cases g u <;> cases g v <;> cases f u <;> cases f v <;> rfl
  have hconst : ∀ (w : Fin 3) (u v : V), u ∈ φ w → v ∈ φ w → h u = h v := by
    intro w u v hu hv
    obtain ⟨p⟩ := (hconn w).preconnected ⟨u, hu⟩ ⟨v, hv⟩
    have hp : ∀ {a b : {x : V | x ∈ φ w}},
        ((evenSubgraph G (switchSign σ f)).induce (φ w)).Walk a b → h a.1 = h b.1 := by
      intro a b walk
      induction walk with
      | nil => rfl
      | @cons a' b' _ hedge _ ih =>
        have h0 : switchSign σ f a'.1 b'.1 = false := hedge.2.1
        rw [hsw a'.1 b'.1 hedge.1] at h0
        have heq : h a'.1 = h b'.1 := by
          revert h0; cases h a'.1 <;> cases h b'.1 <;> decide
        exact heq.trans ih
    exact hp p
  obtain ⟨x0, hx0⟩ := hne 0
  obtain ⟨x1, hx1⟩ := hne 1
  obtain ⟨x2, hx2⟩ := hne 2
  have h01 : h x0 ≠ h x1 := by
    obtain ⟨u, hu, v, hv, huv, hodd⟩ := hadj 0 1 (by decide)
    rw [hconst 0 x0 u hx0 hu, hconst 1 x1 v hx1 hv]
    rw [hsw u v huv] at hodd
    intro heq; rw [heq] at hodd; simp [oddSign] at hodd
  have h12 : h x1 ≠ h x2 := by
    obtain ⟨u, hu, v, hv, huv, hodd⟩ := hadj 1 2 (by decide)
    rw [hconst 1 x1 u hx1 hu, hconst 2 x2 v hx2 hv]
    rw [hsw u v huv] at hodd
    intro heq; rw [heq] at hodd; simp [oddSign] at hodd
  have h02 : h x0 ≠ h x2 := by
    obtain ⟨u, hu, v, hv, huv, hodd⟩ := hadj 0 2 (by decide)
    rw [hconst 0 x0 u hx0 hu, hconst 2 x2 v hx2 hv]
    rw [hsw u v huv] at hodd
    intro heq; rw [heq] at hodd; simp [oddSign] at hodd
  cases h_0 : h x0 <;> cases h_1 : h x1 <;> cases h_2 : h x2 <;> simp_all

private theorem exists_shorter_closed_split {V : Type} {G : SimpleGraph V}
    (σ : V → V → Bool) {u v : V} (p' : G.Walk u v) (hdup : ¬ p'.support.Nodup) :
    ∃ (w : V) (b : G.Walk w w) (r : G.Walk u v),
      0 < b.length ∧ b.length ≤ p'.length ∧ r.length < p'.length ∧
      walkParity σ p' = xor (walkParity σ b) (walkParity σ r) := by
  classical
  induction p' with
  | nil => exact absurd (List.nodup_singleton _) hdup
  | @cons u x v h q ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hdup
    by_cases hu : u ∈ q.support
    · refine ⟨u, .cons h (q.takeUntil u hu), q.dropUntil u hu, ?_, ?_, ?_, ?_⟩
      · simp
      · simp only [SimpleGraph.Walk.length_cons]
        have hle := SimpleGraph.Walk.length_takeUntil_le_length q hu
        omega
      · simp only [SimpleGraph.Walk.length_cons]
        have hle := SimpleGraph.Walk.length_dropUntil_le_length q hu
        omega
      · have hspec : (q.takeUntil u hu).append (q.dropUntil u hu) = q :=
          SimpleGraph.Walk.take_spec q hu
        have hpar_q : walkParity σ q =
            xor (walkParity σ (q.takeUntil u hu)) (walkParity σ (q.dropUntil u hu)) := by
          rw [← walkParity_append, hspec]
        simp only [walkParity, hpar_q]
        cases σ u x <;> cases walkParity σ (q.takeUntil u hu) <;>
          cases walkParity σ (q.dropUntil u hu) <;> rfl
    · have hq : ¬ q.support.Nodup := fun hnd => hdup ⟨hu, hnd⟩
      obtain ⟨w, b, r', hb_pos, hb_le, hr_lt, hpar⟩ := ih hq
      refine ⟨w, b, .cons h r', hb_pos, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · simp only [walkParity, hpar]
        cases σ u x <;> cases walkParity σ b <;> cases walkParity σ r' <;> rfl

private theorem exists_odd_cycle_of_odd_closed_walk {V : Type} {G : SimpleGraph V}
    {σ : V → V → Bool} (hσ : ∀ u v : V, σ u v = σ v u)
    (hex : ∃ (v : V) (p : G.Walk v v), walkParity σ p = true) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ walkParity σ c = true := by
  classical
  have hnat : ∃ n : ℕ, ∃ (v : V) (p : G.Walk v v), p.length = n ∧ walkParity σ p = true := by
    obtain ⟨v, p, hp⟩ := hex
    exact ⟨p.length, v, p, rfl, hp⟩
  let n := Nat.find hnat
  obtain ⟨v, p, hplen, hppar⟩ := Nat.find_spec hnat
  have hmin : ∀ (w : V) (q : G.Walk w w), q.length < n → walkParity σ q = false := by
    intro w q hlt
    by_contra hne
    have htrue : walkParity σ q = true := by
      cases hq : walkParity σ q
      · exact absurd hq hne
      · rfl
    exact Nat.find_min hnat hlt ⟨w, q, rfl, htrue⟩
  have hlen3 : 3 ≤ p.length := by
    cases p with
    | nil => simp [walkParity] at hppar
    | @cons _ u _ h1 p1 =>
      cases p1 with
      | nil => exact absurd rfl (G.ne_of_adj h1)
      | @cons _ w _ h2 p2 =>
        cases p2 with
        | nil =>
          simp only [walkParity, hσ v u] at hppar
          cases σ u v <;> simp at hppar
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons]
          omega
  have htail_nodup : p.support.tail.Nodup := by
    by_contra hdup
    cases p with
    | nil => simp at hlen3
    | @cons _ u _ h1 p' =>
      have hp'_dup : ¬ p'.support.Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using hdup
      obtain ⟨w, b, r, _, hb_le, hr_lt, hpar⟩ := exists_shorter_closed_split σ p' hp'_dup
      have hb_lt : b.length < n := by
        dsimp only [n]; rw [← hplen]; simp only [SimpleGraph.Walk.length_cons]; omega
      have hq_lt : (SimpleGraph.Walk.cons h1 r).length < n := by
        dsimp only [n]; rw [← hplen]; simp only [SimpleGraph.Walk.length_cons]; omega
      have hb_even : walkParity σ b = false := hmin w b hb_lt
      have hq_even : walkParity σ (.cons h1 r) = false := hmin v (.cons h1 r) hq_lt
      simp only [walkParity, hpar, hb_even] at hppar hq_even
      cases σ v u <;> cases walkParity σ r <;> simp_all
  exact ⟨v, p, isCycle_of_three_le_length_of_tail_nodup p hlen3 htail_nodup, hppar⟩

private theorem isBalanced_iff_forall_cycle_even {V : Type} (G : SimpleGraph V)
    {σ : V → V → Bool} (hσ : ∀ u v : V, σ u v = σ v u) :
    IsBalanced G σ ↔ ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkParity σ c = false := by
  constructor
  · rintro ⟨f, hf⟩ v c _
    rw [walkParity_eq_xor_of_potential hf c]
    simp
  · intro heven
    have hall_closed : ∀ (v : V) (p : G.Walk v v), walkParity σ p = false := by
      intro v p
      by_contra hne
      have htrue : walkParity σ p = true := by
        cases hp : walkParity σ p
        · exact absurd hp hne
        · rfl
      obtain ⟨w, c, hcyc, hodd⟩ := exists_odd_cycle_of_odd_closed_walk hσ ⟨v, p, htrue⟩
      rw [heven w c hcyc] at hodd
      exact Bool.false_ne_true hodd
    let rep : G.ConnectedComponent → V := fun C => Quot.out C
    have hreach_rep : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
      intro v
      exact SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
    let f : V → Bool := fun v =>
      walkParity σ (Classical.choice (hreach_rep v))
    refine ⟨f, fun u v huv => ?_⟩
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound huv.reachable
    let r := rep (G.connectedComponentMk u)
    let pu : G.Walk r u := Classical.choice (hreach_rep u)
    let pv_raw : G.Walk (rep (G.connectedComponentMk v)) v := Classical.choice (hreach_rep v)
    let pv : G.Walk r v := pv_raw.copy (congrArg rep hcomp.symm) rfl
    have hfv : f v = walkParity σ pv := by
      dsimp only [f, pv, pv_raw]
      have hcast : ∀ {a b : V} (hab : a = b) (p : G.Walk a v),
          walkParity σ (p.copy hab rfl) = walkParity σ p := by
        rintro a _ rfl p; rfl
      exact (hcast _ _).symm
    let loop : G.Walk r r := pu.append (.cons huv pv.reverse)
    have hloop := hall_closed r loop
    dsimp only [loop] at hloop
    rw [walkParity_append, walkParity, walkParity_reverse hσ] at hloop
    have hfu : f u = walkParity σ pu := rfl
    rw [← hfu, ← hfv] at hloop
    revert hloop
    cases f u <;> cases f v <;> cases σ u v <;> decide

private theorem takeUntil_end_of_nodup {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) (hnodup : q.support.Nodup) :
    q.takeUntil b (SimpleGraph.Walk.end_mem_support q) = q := by
  induction q with
  | nil => rfl
  | @cons u w z h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    have hu_ne_z : u ≠ z := fun heq => hnodup.1 (heq ▸ SimpleGraph.Walk.end_mem_support p)
    rw [SimpleGraph.Walk.takeUntil_cons (SimpleGraph.Walk.end_mem_support p) hu_ne_z]
    congr 1
    exact ih hnodup.2

private theorem even_connected_of_path_potential {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {σ : V → V → Bool} (hσ : ∀ u v : V, σ u v = σ v u)
    {a b : V} (q : G.Walk a b) (hnodup : q.support.Nodup)
    (f : V → Bool)
    (hf : ∀ x (hx : x ∈ q.support), f x = walkParity σ (q.takeUntil x hx)) :
    ((evenSubgraph G (switchSign σ f)).induce {x : V | x ∈ q.support}).Connected := by
  have : Nonempty {x : V | x ∈ q.support} := ⟨⟨a, SimpleGraph.Walk.start_mem_support q⟩⟩
  have hprefix : ∀ {u v : V} (p : G.Walk u v) (hp : p.support.Nodup)
      (g : V → Bool)
      (hg : ∀ y (hy : y ∈ p.support), g y = walkParity σ (p.takeUntil y hy))
      (t : V) (ht : t ∈ p.support),
      ((evenSubgraph G (switchSign σ g)).induce {y : V | y ∈ p.support}).Reachable
        ⟨u, SimpleGraph.Walk.start_mem_support p⟩ ⟨t, ht⟩ := by
    intro u v p
    induction p with
    | nil =>
      intro _ g _ t ht
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
      subst ht
      exact SimpleGraph.Reachable.refl _
    | @cons u z v h p' ih =>
      intro hp g hg t ht
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact SimpleGraph.Reachable.refl _
      · have hu_ne_z : u ≠ z := G.ne_of_adj h
        have hgu : g u = false := by
          rw [hg u (SimpleGraph.Walk.start_mem_support _)]
          simp [walkParity]
        have hgz : g z = σ u z := by
          rw [hg z (by simp [SimpleGraph.Walk.support_cons])]
          rw [SimpleGraph.Walk.takeUntil_cons (SimpleGraph.Walk.start_mem_support p') hu_ne_z,
            SimpleGraph.Walk.takeUntil_first]
          simp [walkParity]
        have hedge : (evenSubgraph G (switchSign σ g)).Adj u z := by
          refine ⟨h, ?_, ?_⟩
          · unfold switchSign; rw [hgu, hgz]; cases σ u z <;> rfl
          · rw [switchSign_symm hσ]; unfold switchSign; rw [hgu, hgz]; cases σ u z <;> rfl
        let g' : V → Bool := fun y => xor (σ u z) (g y)
        have hg' : ∀ y (hy : y ∈ p'.support), g' y = walkParity σ (p'.takeUntil y hy) := by
          intro y hy
          dsimp only [g']
          have hy_ne_u : y ≠ u := fun heq => hp.1 (heq ▸ hy)
          rw [hg y (by simp [SimpleGraph.Walk.support_cons, hy])]
          rw [SimpleGraph.Walk.takeUntil_cons hy hy_ne_u.symm]
          simp only [walkParity]
          cases σ u z <;> cases walkParity σ (p'.takeUntil y hy) <;> rfl
        obtain ⟨wp⟩ := ih hp.2 g' hg' t ht'
        have hsw_eq : ∀ y₁ y₂ : V, switchSign σ g' y₁ y₂ = switchSign σ g y₁ y₂ := by
          intro y₁ y₂
          unfold switchSign; dsimp only [g']
          cases σ u z <;> cases σ y₁ y₂ <;> cases g y₁ <;> cases g y₂ <;> rfl
        let hom : (evenSubgraph G (switchSign σ g')).induce {y : V | y ∈ p'.support} →g
            (evenSubgraph G (switchSign σ g)).induce
              {y : V | y ∈ (SimpleGraph.Walk.cons h p').support} :=
          { toFun := fun y => ⟨y.1, List.mem_cons_of_mem u y.2⟩
            map_rel' := fun hadj => ⟨hadj.1, by rw [← hsw_eq]; exact hadj.2.1,
              by rw [← hsw_eq]; exact hadj.2.2⟩ }
        have hstep : ((evenSubgraph G (switchSign σ g)).induce
            {y : V | y ∈ (SimpleGraph.Walk.cons h p').support}).Adj
            ⟨u, SimpleGraph.Walk.start_mem_support _⟩
            ⟨z, List.mem_cons_of_mem u (SimpleGraph.Walk.start_mem_support p')⟩ := hedge
        exact ⟨SimpleGraph.Walk.cons hstep (wp.map hom)⟩
  exact ⟨fun x y => (hprefix q hnodup f hf x.1 x.2).symm.trans (hprefix q hnodup f hf y.1 y.2)⟩

private theorem isSignedMinor_oddK3_of_not_isBalanced {V : Type} (G : SimpleGraph V)
    {σ : V → V → Bool} (hσ : ∀ u v : V, σ u v = σ v u) (hnbal : ¬ IsBalanced G σ) :
    IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ := by
  classical
  rw [isBalanced_iff_forall_cycle_even G hσ] at hnbal
  push Not at hnbal
  obtain ⟨v0, c, hcyc, hodd⟩ := hnbal
  have hodd_true : walkParity σ c = true := by
    cases hc : walkParity σ c
    · exact absurd hc hodd
    · rfl
  have hlen : 3 ≤ c.length := hcyc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ v1 _ h01 p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ v2 _ h12 p2 =>
      have hp2_len : 1 ≤ p2.length := by simp at hlen; omega
      obtain ⟨u, q, hlast, hp2_eq⟩ := walk_decompose_last p2 hp2_len
      have htail : (v1 :: (q.support ++ [v0])).Nodup := by
        have hnd := hcyc.support_nodup
        rw [hp2_eq] at hnd
        simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat] using hnd
      rw [List.nodup_cons] at htail
      have hv1_not_q : v1 ∉ q.support := fun h => htail.1 (List.mem_append_left _ h)
      have hv1_ne_v0 : v1 ≠ v0 := fun h => htail.1 (List.mem_append_right _ (by simp [h]))
      have hv0_not_q : v0 ∉ q.support := by
        have hnd := List.nodup_append.mp htail.2
        intro h
        exact hnd.2.2 v0 h v0 (List.mem_singleton_self v0) rfl
      have hq_nodup : q.support.Nodup := (List.nodup_append.mp htail.2).1
      let f : V → Bool := fun x =>
        if hx : x ∈ q.support then walkParity σ (q.takeUntil x hx)
        else if x = v1 then xor (σ v1 v2) true
        else if x = v0 then xor (σ u v0) (xor (walkParity σ q) true)
        else false
      have hf_q : ∀ x (hx : x ∈ q.support), f x = walkParity σ (q.takeUntil x hx) := by
        intro x hx; dsimp only [f]; rw [dif_pos hx]
      have hf_v2 : f v2 = false := by
        rw [hf_q v2 (SimpleGraph.Walk.start_mem_support q)]
        simp [walkParity]
      have hf_u : f u = walkParity σ q := by
        rw [hf_q u (SimpleGraph.Walk.end_mem_support q), takeUntil_end_of_nodup q hq_nodup]
      have hf_v1 : f v1 = xor (σ v1 v2) true := by
        dsimp only [f]; rw [dif_neg hv1_not_q, if_pos rfl]
      have hf_v0 : f v0 = xor (σ u v0) (xor (walkParity σ q) true) := by
        dsimp only [f]; rw [dif_neg hv0_not_q, if_neg hv1_ne_v0.symm, if_pos rfl]
      have hpar_eq : xor (σ v0 v1) (xor (σ v1 v2) (xor (walkParity σ q) (σ u v0))) = true := by
        rw [hp2_eq] at hodd_true
        simpa [walkParity, walkParity_concat] using hodd_true
      have hsw01 : switchSign σ f v0 v1 = true := by
        unfold switchSign
        rw [hf_v0, hf_v1]
        revert hpar_eq
        cases σ v0 v1 <;> cases σ v1 v2 <;> cases walkParity σ q <;> cases σ u v0 <;> decide
      have hsw12 : switchSign σ f v1 v2 = true := by
        unfold switchSign
        rw [hf_v1, hf_v2]
        cases σ v1 v2 <;> rfl
      have hsw20 : switchSign σ f u v0 = true := by
        unfold switchSign
        rw [hf_u, hf_v0]
        cases σ u v0 <;> cases walkParity σ q <;> rfl
      let φ : Fin 3 → Set V := fun i =>
        match i with
        | ⟨0, _⟩ => {v0}
        | ⟨1, _⟩ => {v1}
        | ⟨2, _⟩ => {x : V | x ∈ q.support}
      refine ⟨f, φ, ?_, ?_, ?_, ?_⟩
      · intro w
        fin_cases w
        · exact ⟨v0, Set.mem_singleton v0⟩
        · exact ⟨v1, Set.mem_singleton v1⟩
        · exact ⟨v2, SimpleGraph.Walk.start_mem_support q⟩
      · intro w1 w2 hne
        fin_cases w1 <;> fin_cases w2 <;> try contradiction
        · exact Set.disjoint_singleton.mpr hv1_ne_v0.symm
        · exact Set.disjoint_singleton_left.mpr hv0_not_q
        · exact Set.disjoint_singleton.mpr hv1_ne_v0
        · exact Set.disjoint_singleton_left.mpr hv1_not_q
        · exact Set.disjoint_singleton_right.mpr hv0_not_q
        · exact Set.disjoint_singleton_right.mpr hv1_not_q
      · intro w
        fin_cases w
        · exact connected_singleton _ v0
        · exact connected_singleton _ v1
        · exact even_connected_of_path_potential hσ q hq_nodup f hf_q
      · intro w1 w2 hadj
        have hne : w1 ≠ w2 := hadj
        fin_cases w1 <;> fin_cases w2 <;> try contradiction
        · exact ⟨v0, rfl, v1, rfl, h01, hsw01⟩
        · exact ⟨v0, rfl, u, SimpleGraph.Walk.end_mem_support q, G.symm.symm _ _ hlast,
            by rw [switchSign_symm hσ]; exact hsw20⟩
        · exact ⟨v1, rfl, v0, rfl, G.symm.symm _ _ h01,
            by rw [switchSign_symm hσ]; exact hsw01⟩
        · exact ⟨v1, rfl, v2, SimpleGraph.Walk.start_mem_support q, h12, hsw12⟩
        · exact ⟨u, SimpleGraph.Walk.end_mem_support q, v0, rfl, hlast, hsw20⟩
        · exact ⟨v2, SimpleGraph.Walk.start_mem_support q, v1, rfl, G.symm.symm _ _ h12,
            by rw [switchSign_symm hσ]; exact hsw12⟩

private theorem signed_treewidth_one_char {V : Type} (G : SimpleGraph V) (σ : V → V → Bool)
    (hσ : ∀ u v : V, σ u v = σ v u) :
    (¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ ↔ IsBalanced G σ) ∧
    (IsBalanced G σ ↔ ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkParity σ c = false) := by
  refine ⟨⟨fun h => by_contra fun hnb => h (isSignedMinor_oddK3_of_not_isBalanced G hσ hnb),
    not_isSignedMinor_oddK3_of_isBalanced G σ⟩, isBalanced_iff_forall_cycle_even G hσ⟩

-- Part 3: All-odd specialization ↔ IsBipartite

private theorem odd_graph_iff_isBipartite {V : Type} (G : SimpleGraph V) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G oddSign ↔ G.IsBipartite := by
  rw [(signed_treewidth_one_char G oddSign (fun _ _ => rfl)).1]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if f v then (1 : Fin 2) else 0) ?_⟩
    intro u v huv
    have h := hf u v huv
    simp only [oddSign] at h
    cases hu : f u <;> cases hv : f v <;> simp_all
  · rintro ⟨col⟩
    refine ⟨fun v => decide (col v = 0), fun u v huv => ?_⟩
    have hne : col u ≠ col v := col.valid huv
    simp only [oddSign]
    match hu : col u, hv : col v with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (hu.trans hv.symm) hne
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (hu.trans hv.symm) hne

-- Part 4: Separation between signed and unsigned treewidth ≤ 1

private theorem acyclic_forbids_oddK3 {V : Type} (G : SimpleGraph V) (σ : V → V → Bool)
    (hσ : ∀ u v : V, σ u v = σ v u) (hacyc : G.IsAcyclic) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ := by
  rw [(signed_treewidth_one_char G σ hσ).1, (signed_treewidth_one_char G σ hσ).2]
  intro v c hcyc
  exact absurd hcyc (hacyc c)

private theorem complete_separation (n : ℕ) (hn : 3 ≤ n) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign (⊤ : SimpleGraph (Fin n)) evenSign ∧
    IsMinor (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin n)) ∧
    IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign (⊤ : SimpleGraph (Fin n)) oddSign := by
  have heven_bal : IsBalanced (⊤ : SimpleGraph (Fin n)) evenSign :=
    ⟨fun _ => false, fun _ _ _ => rfl⟩
  refine ⟨not_isSignedMinor_oddK3_of_isBalanced _ _ heven_bal, ?_, ?_⟩
  · let φ : Fin 3 → Set (Fin n) := fun i => {⟨i.1, by omega⟩}
    refine ⟨φ, fun w => ⟨⟨w.1, by omega⟩, rfl⟩, ?_, fun w => connected_singleton _ _, ?_⟩
    · intro w1 w2 hne
      apply Set.disjoint_singleton.mpr
      intro heq
      apply hne
      apply Fin.ext
      exact congrArg (Fin.val (n := n)) heq
    · intro w1 w2 hadj
      refine ⟨⟨w1.1, by omega⟩, rfl, ⟨w2.1, by omega⟩, rfl, ?_⟩
      intro heq
      exact hadj (Fin.ext (congrArg (Fin.val (n := n)) heq))
  · let φ : Fin 3 → Set (Fin n) := fun i => {⟨i.1, by omega⟩}
    refine ⟨fun _ => false, φ, fun w => ⟨⟨w.1, by omega⟩, rfl⟩, ?_,
      fun w => connected_singleton _ _, ?_⟩
    · intro w1 w2 hne
      apply Set.disjoint_singleton.mpr
      intro heq
      apply hne
      apply Fin.ext
      exact congrArg (Fin.val (n := n)) heq
    · intro w1 w2 hadj
      refine ⟨⟨w1.1, by omega⟩, rfl, ⟨w2.1, by omega⟩, rfl, ?_, rfl⟩
      intro heq
      exact hadj (Fin.ext (congrArg (Fin.val (n := n)) heq))

end OMA.P_mo_250179

theorem OMA.solution : type_of% @OMA.S_mo_250179.main :=
  ⟨fun _ G => OMA.P_mo_250179.not_isMinor_K3_iff_isAcyclic G,
   fun _ G σ hσ => OMA.P_mo_250179.signed_treewidth_one_char G σ hσ,
   fun _ G => OMA.P_mo_250179.odd_graph_iff_isBipartite G,
   fun _ G σ hσ hacyc => OMA.P_mo_250179.acyclic_forbids_oddK3 G σ hσ hacyc,
   OMA.P_mo_250179.complete_separation⟩
