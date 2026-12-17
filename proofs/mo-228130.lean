import OMAStatements.S_mo_228130

open OMA.S_mo_228130

namespace OMA.S_mo_228130.Proof

/-! ### Section 1: Oriented Star Tree Helper (Parts 2a and 3a) -/

private inductive StarVertex (A B : Type) where
  | center
  | inLeaf (a : A)
  | outLeaf (b : B)

private def starDirGraph (A B : Type) : DirGraph (StarVertex A B) where
  edge
    | .inLeaf _, .center => True
    | .center, .outLeaf _ => True
    | _, _ => False
  irrefl x := by cases x <;> intro h <;> exact h

private theorem star_undirEdge_iff {A B : Type} (x y : StarVertex A B) :
    ((starDirGraph A B).edge x y ∨ (starDirGraph A B).edge y x) ↔
      (x = .center ∧ y ≠ .center) ∨ (x ≠ .center ∧ y = .center) := by
  cases x <;> cases y <;> simp [starDirGraph]

private theorem star_undirPath_len_le_3 {A B : Type} :
    ∀ (p : List (StarVertex A B)), UndirPath (starDirGraph A B) p → p.length ≤ 3
  | [], h => False.elim h.1
  | [_], _ => Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 1))
  | [_, _], _ => Nat.le_succ _
  | [_, _, _], _ => Nat.le_refl _
  | x :: y :: z :: w :: rest, ⟨hwalk, hnodup⟩ => by
    rcases hwalk with ⟨hxy, hyz, hzw, _⟩
    rw [star_undirEdge_iff] at hxy hyz hzw
    have hnd : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hx, hnodup1⟩
      rw [List.nodup_cons] at hnodup1
      rcases hnodup1 with ⟨hy, hnodup2⟩
      rw [List.nodup_cons] at hnodup2
      rcases hnodup2 with ⟨hz, _⟩
      exact ⟨fun h => hx (by simp [h]), fun h => hx (by simp [h]), fun h => hx (by simp [h]),
             fun h => hy (by simp [h]), fun h => hy (by simp [h]), fun h => hz (by simp [h])⟩
    rcases hxy with ⟨rfl, hyc⟩ | ⟨hxc, rfl⟩
    · rcases hyz with ⟨hyc', _⟩ | ⟨_, rfl⟩
      · exact absurd hyc' hyc
      · exact absurd rfl hnd.2.1
    · rcases hyz with ⟨_, hzc⟩ | ⟨hcc, _⟩
      · rcases hzw with ⟨hzc', _⟩ | ⟨_, rfl⟩
        · exact absurd hzc' hzc
        · exact absurd rfl hnd.2.2.2.2.1
      · exact absurd rfl hcc

private theorem star_undirPath_unique {A B : Type} :
    ∀ (p q : List (StarVertex A B)),
      UndirPath (starDirGraph A B) p →
      UndirPath (starDirGraph A B) q →
      p.head? = q.head? →
      p.getLast? = q.getLast? →
      p = q := by
  intro p q hp hq hhead hlast
  have hplen := star_undirPath_len_le_3 p hp
  have hqlen := star_undirPath_len_le_3 q hq
  match p, q with
  | [], _ => exact False.elim hp.1
  | _, [] => exact False.elim hq.1
  | [x], [y] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [hhead]
  | [x], [y, z] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    rw [hhead] at hlast
    have hnd := hq.2
    rw [List.nodup_cons] at hnd
    exact absurd (by simp [hlast]) hnd.1
  | [x], [y, z, w] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    rw [hhead] at hlast
    have hnd := hq.2
    rw [List.nodup_cons] at hnd
    exact absurd (by simp [hlast]) hnd.1
  | [y, z], [x] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    rw [← hhead] at hlast
    have hnd := hp.2
    rw [List.nodup_cons] at hnd
    exact absurd (by simp [hlast]) hnd.1
  | [y, z, w], [x] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    rw [← hhead] at hlast
    have hnd := hp.2
    rw [List.nodup_cons] at hnd
    exact absurd (by simp [hlast]) hnd.1
  | [x₁, x₂], [y₁, y₂] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    rw [hhead, hlast]
  | [x₁, x₂], [y₁, y₂, y₃] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    rcases hp.1 with ⟨h12, _⟩
    rcases hq.1 with ⟨h12', h23', _⟩
    rw [star_undirEdge_iff] at h12 h12' h23'
    have hnd := hq.2
    rw [List.nodup_cons] at hnd
    rcases h12 with ⟨rfl, hx2⟩ | ⟨hx1, rfl⟩
    · rcases h12' with ⟨_, hy2⟩ | ⟨hc, _⟩
      · rcases h23' with ⟨hy2', _⟩ | ⟨_, rfl⟩
        · exact absurd hy2' hy2
        · exact absurd rfl hx2
      · exact absurd rfl hc
    · rcases h12' with ⟨hc, _⟩ | ⟨_, rfl⟩
      · exact absurd hc hx1
      · rcases h23' with ⟨_, hc'⟩ | ⟨hc', _⟩
        · exact absurd rfl hc'
        · exact absurd rfl hc'
  | [y₁, y₂, y₃], [x₁, x₂] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    rcases hq.1 with ⟨h12, _⟩
    rcases hp.1 with ⟨h12', h23', _⟩
    rw [star_undirEdge_iff] at h12 h12' h23'
    have hnd := hp.2
    rw [List.nodup_cons] at hnd
    rcases h12 with ⟨rfl, hx2⟩ | ⟨hx1, rfl⟩
    · rcases h12' with ⟨_, hy2⟩ | ⟨hc, _⟩
      · rcases h23' with ⟨hy2', _⟩ | ⟨_, rfl⟩
        · exact absurd hy2' hy2
        · exact absurd rfl hx2
      · exact absurd rfl hc
    · rcases h12' with ⟨hc, _⟩ | ⟨_, rfl⟩
      · exact absurd hc hx1
      · rcases h23' with ⟨_, hc'⟩ | ⟨hc', _⟩
        · exact absurd rfl hc'
        · exact absurd rfl hc'
  | [x₁, x₂, x₃], [y₁, y₂, y₃] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    rcases hp.1 with ⟨h12, h23, _⟩
    rcases hq.1 with ⟨h12', h23', _⟩
    rw [star_undirEdge_iff] at h12 h23 h12' h23'
    have hndp := hp.2
    rw [List.nodup_cons] at hndp
    have hx2c : x₂ = .center := by
      rcases h12 with ⟨rfl, hx2⟩ | ⟨_, rfl⟩
      · rcases h23 with ⟨hx2', _⟩ | ⟨_, rfl⟩
        · exact absurd hx2' hx2
        · exact absurd (by simp) hndp.1
      · rfl
    have hndq := hq.2
    rw [List.nodup_cons] at hndq
    have hy2c : y₂ = .center := by
      rcases h12' with ⟨rfl, hy2⟩ | ⟨_, rfl⟩
      · rcases h23' with ⟨hy2', _⟩ | ⟨_, rfl⟩
        · exact absurd hy2' hy2
        · exact absurd (by simp) hndq.1
      · rfl
    rw [hx2c, hy2c]
  | _ :: _ :: _ :: _ :: _, _ => simp at hplen
  | _, _ :: _ :: _ :: _ :: _ => simp at hqlen

private theorem starDirGraph_isDirTree (A B : Type) : IsDirTree (starDirGraph A B) := by
  refine ⟨?_, ?_, star_undirPath_unique⟩
  · intro x y h1 h2
    cases x <;> cases y <;> simp [starDirGraph] at h1 h2
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨[x], rfl, rfl, trivial, (by simp)⟩
    · cases x with
      | center =>
        exact ⟨[.center, y], rfl, rfl,
          ⟨(star_undirEdge_iff .center y).mpr (Or.inl ⟨rfl, fun h => hxy h.symm⟩), trivial⟩,
          by simp [hxy]⟩
      | inLeaf a =>
        cases y with
        | center =>
          exact ⟨[.inLeaf a, .center], rfl, rfl,
            ⟨Or.inl trivial, trivial⟩, by simp⟩
        | inLeaf a' =>
          exact ⟨[.inLeaf a, .center, .inLeaf a'], rfl, rfl,
            ⟨Or.inl trivial, Or.inr trivial, trivial⟩,
            by simp [hxy]⟩
        | outLeaf b =>
          exact ⟨[.inLeaf a, .center, .outLeaf b], rfl, rfl,
            ⟨Or.inl trivial, Or.inl trivial, trivial⟩, by simp⟩
      | outLeaf b =>
        cases y with
        | center =>
          exact ⟨[.outLeaf b, .center], rfl, rfl,
            ⟨Or.inr trivial, trivial⟩, by simp⟩
        | inLeaf a =>
          exact ⟨[.outLeaf b, .center, .inLeaf a], rfl, rfl,
            ⟨Or.inr trivial, Or.inr trivial, trivial⟩, by simp⟩
        | outLeaf b' =>
          exact ⟨[.outLeaf b, .center, .outLeaf b'], rfl, rfl,
            ⟨Or.inr trivial, Or.inl trivial, trivial⟩,
            by simp [hxy]⟩

/-! ### Section 2: Part 2a — `k22SplitGraph` is an Unrooted Directed Path Graph -/

private theorem part2a_k22_unrooted : IsUnrootedDPG k22SplitGraph := by
  let P : K22SplitVertex → List (StarVertex (Fin 2) (Fin 2))
    | .u i => [.inLeaf i]
    | .w j => [.outLeaf j]
    | .e i j => [.inLeaf i, .center, .outLeaf j]
  refine ⟨StarVertex (Fin 2) (Fin 2), starDirGraph (Fin 2) (Fin 2), P,
    starDirGraph_isDirTree (Fin 2) (Fin 2), ?_, ?_⟩
  · intro v
    cases v with
    | u i => exact ⟨trivial, by rw [List.nodup_cons]; simp⟩
    | w j => exact ⟨trivial, by rw [List.nodup_cons]; simp⟩
    | e i j => exact ⟨⟨trivial, trivial, trivial⟩, by rw [List.nodup_cons, List.nodup_cons]; simp⟩
  · intro x y hne
    cases x <;> cases y <;> simp only [k22SplitGraph, k22SplitAdj, P]
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      injection h2 with hi
      exact hne (congrArg K22SplitVertex.u hi)
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      cases h2
    · constructor
      · intro h; subst h; exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz1
        subst hz1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
        rcases hz2 with h | h | h
        · injection h with hi; exact hi.symm
        · cases h
        · cases h
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      cases h2
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      injection h2 with hj
      exact hne (congrArg K22SplitVertex.w hj)
    · constructor
      · intro h; subst h; exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz1
        subst hz1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
        rcases hz2 with h | h | h
        · cases h
        · cases h
        · injection h with hj; exact hj.symm
    · constructor
      · intro h; subst h; exact ⟨_, by simp, List.mem_singleton.mpr rfl⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz2
        subst hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with h | h | h
        · injection h with hi; exact hi.symm
        · cases h
        · cases h
    · constructor
      · intro h; subst h; exact ⟨_, by simp, List.mem_singleton.mpr rfl⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz2
        subst hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with h | h | h
        · cases h
        · cases h
        · injection h with hj; exact hj.symm
    · constructor
      · intro _; exact ⟨.center, by simp, by simp⟩
      · intro _
        apply Classical.byContradiction; intro h
        have hi : _ = _ := Classical.byContradiction (fun h1 => h (Or.inl h1))
        have hj : _ = _ := Classical.byContradiction (fun h2 => h (Or.inr h2))
        exact hne (by rw [hi, hj])

/-! ### Section 3: Rooted Tree Prefix Theory & Part 2b (`¬ IsRootedDPG k22SplitGraph`) -/

private theorem dirWalk_to_undirWalk {W : Type} {D : DirGraph W} :
    ∀ {p : List W}, DirWalk D p → UndirWalk D p
  | [], h => h
  | [_], _ => trivial
  | _ :: _ :: _, ⟨he, hrest⟩ => ⟨Or.inl he, dirWalk_to_undirWalk hrest⟩

private theorem dirPath_to_undirPath {W : Type} {D : DirGraph W} {p : List W}
    (hp : DirPath D p) : UndirPath D p :=
  ⟨dirWalk_to_undirWalk hp.1, hp.2⟩

private theorem dirWalk_append_singleton {W : Type} {D : DirGraph W} :
    ∀ {p : List W} {a b : W},
      DirWalk D p → p.getLast? = some a → D.edge a b → DirWalk D (p ++ [b])
  | [], _, _, h, _, _ => False.elim h
  | [x], a, b, _, hlast, hab => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    exact ⟨hab, trivial⟩
  | x :: y :: rest, a, b, ⟨hxy, hrest⟩, hlast, hab => by
    simp only [List.getLast?_cons_cons] at hlast
    exact ⟨hxy, dirWalk_append_singleton hrest hlast hab⟩

private theorem dirWalk_suffix_of_mem {W : Type} {D : DirGraph W} :
    ∀ {p : List W} {x y : W},
      DirPath D p → p.getLast? = some y → x ∈ p →
      ∃ s : List W, s.head? = some x ∧ s.getLast? = some y ∧ DirPath D s
  | [], _, _, h, _, _ => False.elim h.1
  | [a], x, y, hp, hlast, hx => by
    simp only [List.mem_singleton] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hx; subst hlast
    exact ⟨[x], rfl, rfl, hp⟩
  | a :: b :: rest, x, y, ⟨⟨hab, hrest⟩, hnd⟩, hlast, hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨x :: b :: rest, rfl, hlast, ⟨⟨hab, hrest⟩, hnd⟩⟩
    · rw [List.nodup_cons] at hnd
      simp only [List.getLast?_cons_cons] at hlast
      exact dirWalk_suffix_of_mem ⟨hrest, hnd.2⟩ hlast hx'

private theorem rootPath_append_edge {W : Type} {D : DirGraph W}
    (hT : IsDirTree D) {r a b : W} {pa pb : List W}
    (hpa_h : pa.head? = some r) (hpa_l : pa.getLast? = some a) (hpa : DirPath D pa)
    (hpb_h : pb.head? = some r) (hpb_l : pb.getLast? = some b) (hpb : DirPath D pb)
    (hab : D.edge a b) :
    pb = pa ++ [b] := by
  have hb_notin : b ∉ pa := by
    intro hb_in
    obtain ⟨s, hs_h, hs_l, hs⟩ := dirWalk_suffix_of_mem hpa hpa_l hb_in
    have hba_ne : b ≠ a := fun h => D.irrefl a (h ▸ hab)
    have h_two : UndirPath D [b, a] :=
      ⟨⟨Or.inr hab, trivial⟩, by simp [hba_ne]⟩
    have hseq : s = [b, a] :=
      hT.2.2 s [b, a] (dirPath_to_undirPath hs) h_two hs_h hs_l
    rw [hseq] at hs
    exact hT.1 a b hab hs.1.1
  have hwalk' : DirWalk D (pa ++ [b]) := dirWalk_append_singleton hpa.1 hpa_l hab
  have hnd' : (pa ++ [b]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hpa.2, (by simp), fun x hx y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxb
      subst hxb
      exact hb_notin hx⟩
  have hhead' : (pa ++ [b]).head? = some r := by
    cases pa with
    | nil => exact False.elim hpa.1
    | cons h t => simpa using hpa_h
  have hlast' : (pa ++ [b]).getLast? = some b := by
    simp
  exact hT.2.2 pb (pa ++ [b]) (dirPath_to_undirPath hpb)
    (dirPath_to_undirPath ⟨hwalk', hnd'⟩) (hpb_h.trans hhead'.symm) (hpb_l.trans hlast'.symm)

private theorem rootPath_dirWalk_eq {W : Type} {D : DirGraph W}
    (hT : IsDirTree D) {r : W} (rootP : W → List W)
    (hroot : ∀ x, (rootP x).head? = some r ∧ (rootP x).getLast? = some x ∧ DirPath D (rootP x)) :
    ∀ {q : List W} {x y : W},
      DirWalk D q → q.head? = some x → q.getLast? = some y →
      rootP y = rootP x ++ q.tail
  | [], _, _, h, _, _ => False.elim h
  | [a], x, y, _, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    simp
  | a :: b :: rest, x, y, ⟨hab, hrest⟩, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.getLast?_cons_cons] at hl
    have hrb : rootP b = rootP a ++ [b] :=
      rootPath_append_edge hT (hroot a).1 (hroot a).2.1 (hroot a).2.2
        (hroot b).1 (hroot b).2.1 (hroot b).2.2 hab
    have hih := rootPath_dirWalk_eq hT rootP hroot hrest rfl hl
    rw [hih, hrb]
    simp [List.append_assoc]

private theorem list_isPrefix_linear {α : Type} :
    ∀ {l₁ l₂ l : List α}, l₁ <+: l → l₂ <+: l → l₁.length ≤ l₂.length → l₁ <+: l₂
  | [], _, _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | a :: t₁, b :: t₂, [], h1, _, _ => by
    rcases h1 with ⟨s, hs⟩; simp at hs
  | a :: t₁, b :: t₂, c :: t, h1, h2, hlen => by
    rcases h1 with ⟨s₁, hs₁⟩
    rcases h2 with ⟨s₂, hs₂⟩
    injection hs₁ with ha ht₁
    injection hs₂ with hb ht₂
    subst ha; subst hb
    have hsub := list_isPrefix_linear ⟨s₁, ht₁⟩ ⟨s₂, ht₂⟩ (by simpa using hlen)
    rcases hsub with ⟨s, hs⟩
    exact ⟨s, by simp [hs]⟩

private theorem rootPath_prefix_of_mem {W : Type} {D : DirGraph W}
    (hT : IsDirTree D) {r : W} (rootP : W → List W)
    (hroot : ∀ x, (rootP x).head? = some r ∧ (rootP x).getLast? = some x ∧ DirPath D (rootP x))
    {q : List W} {x y z : W}
    (hq : DirWalk D q) (hh : q.head? = some x) (hl : q.getLast? = some y) (hz : z ∈ q) :
    rootP x <+: rootP z ∧ rootP z <+: rootP y := by
  induction q generalizing x with
  | nil => exact False.elim hq
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hz
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hz; subst hl
      exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    | cons b rest' =>
      rcases hq with ⟨hab, hrest⟩
      simp only [List.getLast?_cons_cons] at hl
      have hrb : rootP b = rootP a ++ [b] :=
        rootPath_append_edge hT (hroot a).1 (hroot a).2.1 (hroot a).2.2
          (hroot b).1 (hroot b).2.1 (hroot b).2.2 hab
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · have hwalk_ab : DirWalk D (z :: b :: rest') := ⟨hab, hrest⟩
        have hry := rootPath_dirWalk_eq hT rootP hroot hwalk_ab rfl hl
        exact ⟨List.prefix_refl _, ⟨b :: rest', hry.symm⟩⟩
      · obtain ⟨h1, h2⟩ := ih hrest rfl hl hz'
        rw [hrb] at h1
        exact ⟨List.IsPrefix.trans ⟨[b], rfl⟩ h1, h2⟩

private theorem mem_of_rootPath_between {W : Type} {D : DirGraph W}
    (hT : IsDirTree D) {r : W} (rootP : W → List W)
    (hroot : ∀ x, (rootP x).head? = some r ∧ (rootP x).getLast? = some x ∧ DirPath D (rootP x))
    {q : List W} {x y z : W}
    (hq : DirWalk D q) (hh : q.head? = some x) (hl : q.getLast? = some y)
    (h1 : rootP x <+: rootP z) (h2 : rootP z <+: rootP y) :
    z ∈ q := by
  have hry : rootP y = rootP x ++ q.tail := rootPath_dirWalk_eq hT rootP hroot hq hh hl
  rcases h1 with ⟨s₁, hs₁⟩
  rcases h2 with ⟨s₂, hs₂⟩
  rw [hry, ← hs₁, List.append_assoc] at hs₂
  have htail : s₁ ++ s₂ = q.tail := List.append_cancel_left hs₂
  cases s₁ with
  | nil =>
    simp only [List.append_nil] at hs₁
    have hxz : x = z := by
      have h1' := (hroot x).2.1
      have h2' := (hroot z).2.1
      rw [hs₁] at h1'
      rw [h1'] at h2'
      exact Option.some.inj h2'
    subst hxz
    cases q with
    | nil => exact False.elim hq
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact List.mem_cons_self
  | cons a t =>
    have hzl : (a :: t).getLast? = some z := by
      have h2' := (hroot z).2.1
      rw [← hs₁, List.getLast?_append] at h2'
      cases hgl : (a :: t).getLast? with
      | none => exact False.elim (by simp at hgl)
      | some w =>
        rw [hgl] at h2'
        exact h2'
    have hz_in_s1 : z ∈ a :: t := List.mem_of_getLast? hzl
    have hz_in_tail : z ∈ q.tail := by
      rw [← htail]
      exact List.mem_append_left s₂ hz_in_s1
    cases q with
    | nil => exact False.elim hq
    | cons hd tl => exact List.mem_cons_of_mem hd hz_in_tail

private theorem dirPath_head_last {W : Type} {D : DirGraph W} {q : List W} (hq : DirPath D q) :
    ∃ x y, q.head? = some x ∧ q.getLast? = some y := by
  cases q with
  | nil => exact False.elim hq.1
  | cons a t =>
    cases hgl : (a :: t).getLast? with
    | none => simp at hgl
    | some y => exact ⟨a, y, rfl, rfl⟩

private theorem part2b_k22_not_rooted : ¬ IsRootedDPG k22SplitGraph := by
  rintro ⟨W, D, P, ⟨hT, r, hreach⟩, hP_path, hP_adj⟩
  let rootP : W → List W := fun w => Classical.choose (hreach w)
  have hroot : ∀ w, (rootP w).head? = some r ∧ (rootP w).getLast? = some w ∧ DirPath D (rootP w) :=
    fun w => Classical.choose_spec (hreach w)
  let top : K22SplitVertex → W := fun v => Classical.choose (dirPath_head_last (hP_path v))
  let bot : K22SplitVertex → W := fun v => Classical.choose (Classical.choose_spec (dirPath_head_last (hP_path v)))
  have htb : ∀ v, (P v).head? = some (top v) ∧ (P v).getLast? = some (bot v) :=
    fun v => Classical.choose_spec (Classical.choose_spec (dirPath_head_last (hP_path v)))
  have hmem_iff : ∀ (v : K22SplitVertex) (z : W),
      z ∈ P v ↔ rootP (top v) <+: rootP z ∧ rootP z <+: rootP (bot v) := by
    intro v z
    constructor
    · intro hz
      exact rootPath_prefix_of_mem hT rootP hroot (hP_path v).1 (htb v).1 (htb v).2 hz
    · rintro ⟨h1, h2⟩
      exact mem_of_rootPath_between hT rootP hroot (hP_path v).1 (htb v).1 (htb v).2 h1 h2
  have hclique_meet : ∀ i₁ j₁ i₂ j₂ : Fin 2, ∃ z, z ∈ P (.e i₁ j₁) ∧ z ∈ P (.e i₂ j₂) := by
    intro i₁ j₁ i₂ j₂
    by_cases h : K22SplitVertex.e i₁ j₁ = K22SplitVertex.e i₂ j₂
    · rw [h]
      exact ⟨top (.e i₂ j₂), List.mem_of_head? (htb (.e i₂ j₂)).1, List.mem_of_head? (htb (.e i₂ j₂)).1⟩
    · have hadj : k22SplitGraph.adj (.e i₁ j₁) (.e i₂ j₂) := by
        simp only [k22SplitGraph, k22SplitAdj]
        apply Classical.byContradiction; intro hne
        have hi : i₁ = i₂ := Classical.byContradiction (fun h1 => hne (Or.inl h1))
        have hj : j₁ = j₂ := Classical.byContradiction (fun h2 => hne (Or.inr h2))
        exact h (by rw [hi, hj])
      exact (hP_adj _ _ h).mp hadj
  have hex_max : ∃ i₀ j₀ : Fin 2, ∀ i j : Fin 2,
      (rootP (top (.e i j))).length ≤ (rootP (top (.e i₀ j₀))).length := by
    let d := fun i j => (rootP (top (.e i j))).length
    by_cases h1 : d 0 0 ≥ d 0 1 ∧ d 0 0 ≥ d 1 0 ∧ d 0 0 ≥ d 1 1
    · refine ⟨0, 0, fun i j => ?_⟩
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact Nat.le_refl _
      | ⟨0, _⟩, ⟨1, _⟩ => exact h1.1
      | ⟨1, _⟩, ⟨0, _⟩ => exact h1.2.1
      | ⟨1, _⟩, ⟨1, _⟩ => exact h1.2.2
      | ⟨_ + 2, h⟩, _ => omega
      | _, ⟨_ + 2, h⟩ => omega
    · by_cases h2 : d 0 1 ≥ d 0 0 ∧ d 0 1 ≥ d 1 0 ∧ d 0 1 ≥ d 1 1
      · refine ⟨0, 1, fun i j => ?_⟩
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact h2.1
        | ⟨0, _⟩, ⟨1, _⟩ => exact Nat.le_refl _
        | ⟨1, _⟩, ⟨0, _⟩ => exact h2.2.1
        | ⟨1, _⟩, ⟨1, _⟩ => exact h2.2.2
        | ⟨_ + 2, h⟩, _ => omega
        | _, ⟨_ + 2, h⟩ => omega
      · by_cases h3 : d 1 0 ≥ d 0 0 ∧ d 1 0 ≥ d 0 1 ∧ d 1 0 ≥ d 1 1
        · refine ⟨1, 0, fun i j => ?_⟩
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => exact h3.1
          | ⟨0, _⟩, ⟨1, _⟩ => exact h3.2.1
          | ⟨1, _⟩, ⟨0, _⟩ => exact Nat.le_refl _
          | ⟨1, _⟩, ⟨1, _⟩ => exact h3.2.2
          | ⟨_ + 2, h⟩, _ => omega
          | _, ⟨_ + 2, h⟩ => omega
        · have h4 : d 1 1 ≥ d 0 0 ∧ d 1 1 ≥ d 0 1 ∧ d 1 1 ≥ d 1 0 := by omega
          refine ⟨1, 1, fun i j => ?_⟩
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => exact h4.1
          | ⟨0, _⟩, ⟨1, _⟩ => exact h4.2.1
          | ⟨1, _⟩, ⟨0, _⟩ => exact h4.2.2
          | ⟨1, _⟩, ⟨1, _⟩ => exact Nat.le_refl _
          | ⟨_ + 2, h⟩, _ => omega
          | _, ⟨_ + 2, h⟩ => omega
  obtain ⟨i₀, j₀, hmax⟩ := hex_max
  let c : W := top (.e i₀ j₀)
  have hc_in : ∀ i j : Fin 2, c ∈ P (.e i j) := by
    intro i j
    obtain ⟨z, hz1, hz2⟩ := hclique_meet i₀ j₀ i j
    have hz1' := (hmem_iff (.e i₀ j₀) z).mp hz1
    have hz2' := (hmem_iff (.e i j) z).mp hz2
    have hpre : rootP (top (.e i j)) <+: rootP c :=
      list_isPrefix_linear hz2'.1 hz1'.1 (hmax i j)
    exact (hmem_iff (.e i j) c).mpr ⟨hpre, List.IsPrefix.trans hz1'.1 hz2'.2⟩
  have hc_not_u : ∀ i : Fin 2, c ∉ P (.u i) := by
    intro i hc
    let i' : Fin 2 := if i = 0 then 1 else 0
    have hii' : i ≠ i' := by
      dsimp only [i']
      by_cases h0 : i = 0
      · rw [if_pos h0, h0]; decide
      · rw [if_neg h0]; exact h0
    have hadj : k22SplitGraph.adj (.u i) (.e i' 0) :=
      (hP_adj _ _ (by intro h; cases h)).mpr ⟨c, hc, hc_in i' 0⟩
    simp only [k22SplitGraph, k22SplitAdj] at hadj
    exact hii' hadj.symm
  have hc_not_w : ∀ j : Fin 2, c ∉ P (.w j) := by
    intro j hc
    let j' : Fin 2 := if j = 0 then 1 else 0
    have hjj' : j ≠ j' := by
      dsimp only [j']
      by_cases h0 : j = 0
      · rw [if_pos h0, h0]; decide
      · rw [if_neg h0]; exact h0
    have hadj : k22SplitGraph.adj (.w j) (.e 0 j') :=
      (hP_adj _ _ (by intro h; cases h)).mpr ⟨c, hc, hc_in 0 j'⟩
    simp only [k22SplitGraph, k22SplitAdj] at hadj
    exact hjj' hadj.symm
  have hup_down_point : ∀ (v : K22SplitVertex) (i j : Fin 2) (z : W),
      z ∈ P (.e i j) →
      rootP z <+: rootP c ∨ rootP c <+: rootP z := by
    intro v i j z hze
    have hze' := (hmem_iff (.e i j) z).mp hze
    have hce' := (hmem_iff (.e i j) c).mp (hc_in i j)
    by_cases hlen : (rootP z).length ≤ (rootP c).length
    · exact Or.inl (list_isPrefix_linear hze'.2 hce'.2 hlen)
    · exact Or.inr (list_isPrefix_linear hce'.2 hze'.2 (by omega))
  let IsUp (v : K22SplitVertex) : Prop := ∃ z ∈ P v, rootP z <+: rootP c
  -- Two disjoint non-c vertices cannot both be UP unless one's e-neighbors are a subset of the other's
  have hnot_two_up : ∀ x y : K22SplitVertex,
      c ∉ P x → c ∉ P y → (∀ z, z ∈ P x → z ∉ P y) →
      IsUp x → IsUp y →
      (∀ i j, k22SplitGraph.adj x (.e i j) → k22SplitGraph.adj y (.e i j)) ∨
      (∀ i j, k22SplitGraph.adj y (.e i j) → k22SplitGraph.adj x (.e i j)) := by
    have hstep : ∀ (a b : K22SplitVertex) (za zb : W),
        c ∉ P a → c ∉ P b → (∀ z, z ∈ P a → z ∉ P b) →
        za ∈ P a → rootP za <+: rootP c →
        zb ∈ P b → rootP zb <+: rootP c →
        (rootP za).length ≤ (rootP zb).length →
        ∀ i j, k22SplitGraph.adj a (.e i j) → k22SplitGraph.adj b (.e i j) := by
      intro a b za zb hca hcb hdisj hza_in hza_pre hzb_in hzb_pre hlen i j hadj
      have hne_ae : a ≠ .e i j := fun h => hca (h ▸ hc_in i j)
      have hne_be : b ≠ .e i j := fun h => hcb (h ▸ hc_in i j)
      obtain ⟨z, hza, hze⟩ := (hP_adj a (.e i j) hne_ae).mp hadj
      have hz_pre_c : rootP z <+: rootP c := by
        rcases hup_down_point a i j z hze with h | h
        · exact h
        · have h1 := (hmem_iff a za).mp hza_in
          have h2 := (hmem_iff a z).mp hza
          have hc_mem : c ∈ P a :=
            (hmem_iff a c).mpr ⟨List.IsPrefix.trans h1.1 hza_pre, List.IsPrefix.trans h h2.2⟩
          exact False.elim (hca hc_mem)
      have hz_lt_zb : (rootP z).length ≤ (rootP zb).length := by
        apply Classical.byContradiction; intro hgt
        have h1 := (hmem_iff a za).mp hza_in
        have h2 := (hmem_iff a z).mp hza
        have hza_zb : rootP za <+: rootP zb := list_isPrefix_linear hza_pre hzb_pre hlen
        have hzb_z : rootP zb <+: rootP z := list_isPrefix_linear hzb_pre hz_pre_c (by omega)
        have hzb_a : zb ∈ P a :=
          (hmem_iff a zb).mpr ⟨List.IsPrefix.trans h1.1 hza_zb, List.IsPrefix.trans hzb_z h2.2⟩
        exact hdisj zb hzb_a hzb_in
      have hz_zb : rootP z <+: rootP zb := list_isPrefix_linear hz_pre_c hzb_pre hz_lt_zb
      have hze' := (hmem_iff (.e i j) z).mp hze
      have hce' := (hmem_iff (.e i j) c).mp (hc_in i j)
      have hzb_e : zb ∈ P (.e i j) :=
        (hmem_iff (.e i j) zb).mpr ⟨List.IsPrefix.trans hze'.1 hz_zb, List.IsPrefix.trans hzb_pre hce'.2⟩
      exact (hP_adj b (.e i j) hne_be).mpr ⟨zb, hzb_in, hzb_e⟩
    intro x y hcx hcy hdisj ⟨zx, hzx_in, hzx_pre⟩ ⟨zy, hzy_in, hzy_pre⟩
    by_cases hlen : (rootP zx).length ≤ (rootP zy).length
    · exact Or.inl (hstep x y zx zy hcx hcy hdisj hzx_in hzx_pre hzy_in hzy_pre hlen)
    · exact Or.inr (hstep y x zy zx hcy hcx (fun z hzy hzx => hdisj z hzx hzy) hzy_in hzy_pre hzx_in hzx_pre (by omega))
  -- Two disjoint non-c vertices sharing an e-neighbor cannot both be DOWN unless one's e-neighbors are a subset of the other's
  have hnot_two_down : ∀ x y : K22SplitVertex,
      c ∉ P x → c ∉ P y → (∀ z, z ∈ P x → z ∉ P y) →
      ¬ IsUp x → ¬ IsUp y →
      (∃ i₁ j₁, k22SplitGraph.adj x (.e i₁ j₁) ∧ k22SplitGraph.adj y (.e i₁ j₁)) →
      (∀ i j, k22SplitGraph.adj x (.e i j) → k22SplitGraph.adj y (.e i j)) ∨
      (∀ i j, k22SplitGraph.adj y (.e i j) → k22SplitGraph.adj x (.e i j)) := by
    have hstep : ∀ (a b : K22SplitVertex) (za zb : W),
        c ∉ P a → c ∉ P b → (∀ z, z ∈ P a → z ∉ P b) →
        ¬ IsUp b →
        za ∈ P a → rootP c <+: rootP za →
        zb ∈ P b → rootP za <+: rootP zb →
        ∀ i j, k22SplitGraph.adj b (.e i j) → k22SplitGraph.adj a (.e i j) := by
      intro a b za zb hca hcb hdisj hnb hza_in hc_za hzb_in hza_zb i j hadj
      have hne_ae : a ≠ .e i j := fun h => hca (h ▸ hc_in i j)
      have hne_be : b ≠ .e i j := fun h => hcb (h ▸ hc_in i j)
      obtain ⟨z', hz'b, hz'e⟩ := (hP_adj b (.e i j) hne_be).mp hadj
      have hc_z' : rootP c <+: rootP z' := by
        rcases hup_down_point b i j z' hz'e with h | h
        · exact False.elim (hnb ⟨z', hz'b, h⟩)
        · exact h
      have hza_z' : rootP za <+: rootP z' := by
        have hzb' := (hmem_iff b zb).mp hzb_in
        have hz'' := (hmem_iff b z').mp hz'b
        by_cases hlen : (rootP zb).length ≤ (rootP z').length
        · exact List.IsPrefix.trans hza_zb (list_isPrefix_linear hzb'.2 hz''.2 hlen)
        · have hz'_zb : rootP z' <+: rootP zb := list_isPrefix_linear hz''.2 hzb'.2 (by omega)
          by_cases hlen2 : (rootP za).length ≤ (rootP z').length
          · exact list_isPrefix_linear hza_zb hz'_zb hlen2
          · have hz'_za : rootP z' <+: rootP za := list_isPrefix_linear hz'_zb hza_zb (by omega)
            have hza_b : za ∈ P b :=
              (hmem_iff b za).mpr ⟨List.IsPrefix.trans hz''.1 hz'_za, List.IsPrefix.trans hza_zb hzb'.2⟩
            exact False.elim (hdisj za hza_in hza_b)
      have hce' := (hmem_iff (.e i j) c).mp (hc_in i j)
      have hz'e' := (hmem_iff (.e i j) z').mp hz'e
      have hza_e : za ∈ P (.e i j) :=
        (hmem_iff (.e i j) za).mpr ⟨List.IsPrefix.trans hce'.1 hc_za, List.IsPrefix.trans hza_z' hz'e'.2⟩
      exact (hP_adj a (.e i j) hne_ae).mpr ⟨za, hza_in, hza_e⟩
    intro x y hcx hcy hdisj hnx hny ⟨i₁, j₁, hxe, hye⟩
    have hne_xe : x ≠ .e i₁ j₁ := fun h => hcx (h ▸ hc_in i₁ j₁)
    have hne_ye : y ≠ .e i₁ j₁ := fun h => hcy (h ▸ hc_in i₁ j₁)
    obtain ⟨zx, hzx_x, hzx_e⟩ := (hP_adj x (.e i₁ j₁) hne_xe).mp hxe
    obtain ⟨zy, hzy_y, hzy_e⟩ := (hP_adj y (.e i₁ j₁) hne_ye).mp hye
    have hc_zx : rootP c <+: rootP zx := by
      rcases hup_down_point x i₁ j₁ zx hzx_e with h | h
      · exact False.elim (hnx ⟨zx, hzx_x, h⟩)
      · exact h
    have hc_zy : rootP c <+: rootP zy := by
      rcases hup_down_point y i₁ j₁ zy hzy_e with h | h
      · exact False.elim (hny ⟨zy, hzy_y, h⟩)
      · exact h
    have hzx_e' := (hmem_iff (.e i₁ j₁) zx).mp hzx_e
    have hzy_e' := (hmem_iff (.e i₁ j₁) zy).mp hzy_e
    by_cases hlen : (rootP zx).length ≤ (rootP zy).length
    · have hzx_zy : rootP zx <+: rootP zy := list_isPrefix_linear hzx_e'.2 hzy_e'.2 hlen
      exact Or.inr (hstep x y zx zy hcx hcy hdisj hny hzx_x hc_zx hzy_y hzx_zy)
    · have hzy_zx : rootP zy <+: rootP zx := list_isPrefix_linear hzy_e'.2 hzx_e'.2 (by omega)
      exact Or.inl (hstep y x zy zx hcy hcx (fun z hzy hzx => hdisj z hzx hzy) hnx hzy_y hc_zy hzx_x hzy_zx)
  -- No two distinct vertices in {u 0, u 1, w 0, w 1} have comparable e-neighborhoods
  have hdisj_ind : ∀ x y : K22SplitVertex, x ≠ y → ¬ k22SplitGraph.adj x y → ∀ z, z ∈ P x → z ∉ P y :=
    fun x y hne hna z hzx hzy => hna ((hP_adj x y hne).mpr ⟨z, hzx, hzy⟩)
  have hno_sub_uu : ¬ ((∀ i j, k22SplitGraph.adj (.u 0) (.e i j) → k22SplitGraph.adj (.u 1) (.e i j)) ∨
      (∀ i j, k22SplitGraph.adj (.u 1) (.e i j) → k22SplitGraph.adj (.u 0) (.e i j))) := by
    rintro (h | h)
    · have h01 : (0 : Fin 2) = 1 := h 0 0 rfl; exact absurd h01 (by decide)
    · have h10 : (1 : Fin 2) = 0 := h 1 0 rfl; exact absurd h10 (by decide)
  have hno_sub_ww : ¬ ((∀ i j, k22SplitGraph.adj (.w 0) (.e i j) → k22SplitGraph.adj (.w 1) (.e i j)) ∨
      (∀ i j, k22SplitGraph.adj (.w 1) (.e i j) → k22SplitGraph.adj (.w 0) (.e i j))) := by
    rintro (h | h)
    · have h01 : (0 : Fin 2) = 1 := h 0 0 rfl; exact absurd h01 (by decide)
    · have h10 : (1 : Fin 2) = 0 := h 0 1 rfl; exact absurd h10 (by decide)
  have hno_sub_uw : ∀ i j : Fin 2,
      ¬ ((∀ a b, k22SplitGraph.adj (.u i) (.e a b) → k22SplitGraph.adj (.w j) (.e a b)) ∨
        (∀ a b, k22SplitGraph.adj (.w j) (.e a b) → k22SplitGraph.adj (.u i) (.e a b))) := by
    intro i j
    let i' : Fin 2 := if i = 0 then 1 else 0
    let j' : Fin 2 := if j = 0 then 1 else 0
    have hii' : i ≠ i' := by
      dsimp only [i']
      by_cases h0 : i = 0
      · rw [if_pos h0, h0]; decide
      · rw [if_neg h0]; exact h0
    have hjj' : j ≠ j' := by
      dsimp only [j']
      by_cases h0 : j = 0
      · rw [if_pos h0, h0]; decide
      · rw [if_neg h0]; exact h0
    rintro (h | h)
    · have := h i j' rfl; exact hjj' this.symm
    · have := h i' j rfl; exact hii' this.symm
  -- Pigeonhole on UP/DOWN for u 0, u 1, w 0, w 1
  have hnot_both_u_up : ¬ (IsUp (.u 0) ∧ IsUp (.u 1)) := fun ⟨h0, h1⟩ =>
    hno_sub_uu (hnot_two_up (.u 0) (.u 1) (hc_not_u 0) (hc_not_u 1)
      (hdisj_ind (.u 0) (.u 1) (by decide) (fun h => h)) h0 h1)
  have hnot_both_w_up : ¬ (IsUp (.w 0) ∧ IsUp (.w 1)) := fun ⟨h0, h1⟩ =>
    hno_sub_ww (hnot_two_up (.w 0) (.w 1) (hc_not_w 0) (hc_not_w 1)
      (hdisj_ind (.w 0) (.w 1) (by decide) (fun h => h)) h0 h1)
  have hnot_uw_up : ∀ i j : Fin 2, ¬ (IsUp (.u i) ∧ IsUp (.w j)) := fun i j ⟨hu, hw⟩ =>
    hno_sub_uw i j (hnot_two_up (.u i) (.w j) (hc_not_u i) (hc_not_w j)
      (hdisj_ind (.u i) (.w j) (by intro h; cases h) (fun h => h)) hu hw)
  have hnot_uw_down : ∀ i j : Fin 2, ¬ (¬ IsUp (.u i) ∧ ¬ IsUp (.w j)) := fun i j ⟨hnu, hnw⟩ =>
    hno_sub_uw i j (hnot_two_down (.u i) (.w j) (hc_not_u i) (hc_not_w j)
      (hdisj_ind (.u i) (.w j) (by intro h; cases h) (fun h => h)) hnu hnw ⟨i, j, rfl, rfl⟩)
  by_cases hu0 : IsUp (.u 0)
  · have hnw0 : ¬ IsUp (.w 0) := fun hw0 => hnot_uw_up 0 0 ⟨hu0, hw0⟩
    have hnw1 : ¬ IsUp (.w 1) := fun hw1 => hnot_uw_up 0 1 ⟨hu0, hw1⟩
    have hu1 : IsUp (.u 1) := Classical.byContradiction (fun hnu1 => hnot_uw_down 1 0 ⟨hnu1, hnw0⟩)
    exact hnot_both_u_up ⟨hu0, hu1⟩
  · have hw0 : IsUp (.w 0) := Classical.byContradiction (fun hnw0 => hnot_uw_down 0 0 ⟨hu0, hnw0⟩)
    have hw1 : IsUp (.w 1) := Classical.byContradiction (fun hnw1 => hnot_uw_down 0 1 ⟨hu0, hnw1⟩)
    exact hnot_both_w_up ⟨hw0, hw1⟩

/-! ### Section 4: Part 3a — Every `bptGraph G` is an Unrooted Directed Path Graph -/

private theorem part3a_bpt_unrooted (n : Nat) (G : SimpleGraph (Fin n)) :
    IsUnrootedDPG (bptGraph G) := by
  let P : ReductionVertex G → List (StarVertex (PaddedVertex n) (PaddedEdge G))
    | .pv x => [.inLeaf x]
    | .pe e => [.outLeaf e]
    | .cl e b => [.inLeaf (paddedEnd e b), .center, .outLeaf e]
  refine ⟨StarVertex (PaddedVertex n) (PaddedEdge G),
    starDirGraph (PaddedVertex n) (PaddedEdge G), P,
    starDirGraph_isDirTree (PaddedVertex n) (PaddedEdge G), ?_, ?_⟩
  · intro v
    cases v with
    | pv x => exact ⟨trivial, by rw [List.nodup_cons]; simp⟩
    | pe e => exact ⟨trivial, by rw [List.nodup_cons]; simp⟩
    | cl e b => exact ⟨⟨trivial, trivial, trivial⟩, by rw [List.nodup_cons, List.nodup_cons]; simp⟩
  · intro x y hne
    cases x <;> cases y <;> simp only [bptGraph, bptAdj, P]
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      injection h2 with hx
      exact hne (congrArg ReductionVertex.pv hx)
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      cases h2
    · constructor
      · intro h; subst h; exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz1
        subst hz1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
        rcases hz2 with h | h | h
        · injection h
        · cases h
        · cases h
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      cases h2
    · simp only [List.mem_singleton, false_iff, not_exists]
      intro w ⟨h1, h2⟩
      rw [h1] at h2
      injection h2 with he
      exact hne (congrArg ReductionVertex.pe he)
    · constructor
      · intro h; subst h; exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz1
        subst hz1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
        rcases hz2 with h | h | h
        · cases h
        · cases h
        · injection h with he; exact he.symm
    · constructor
      · intro h; subst h; exact ⟨_, by simp, List.mem_singleton.mpr rfl⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz2
        subst hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with h | h | h
        · injection h
        · cases h
        · cases h
    · constructor
      · intro h; subst h; exact ⟨_, by simp, List.mem_singleton.mpr rfl⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [List.mem_singleton] at hz2
        subst hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with h | h | h
        · cases h
        · cases h
        · injection h with he; exact he.symm
    · constructor
      · intro _; exact ⟨.center, by simp, by simp⟩
      · intro _
        apply Classical.byContradiction; intro h
        have he : _ = _ := Classical.byContradiction (fun h1 => h (Or.inl h1))
        have hb : _ = _ := Classical.byContradiction (fun h2 => h (Or.inr h2))
        exact hne (by rw [he, hb])

/-! ### Section 5: Part 3b — GI-Completeness Equivalence `G₁ ≅ G₂ ↔ bptGraph G₁ ≅ bptGraph G₂` -/

private def mapPV {n₁ n₂ : Nat} (f : Fin n₁ → Fin n₂) : PaddedVertex n₁ → PaddedVertex n₂
  | .orig v => .orig (f v)
  | .leaf v i => .leaf (f v) i

private def mapPE {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (hf_inj : ∀ u v, f u = f v → u = v)
    (hf_adj : ∀ u v, G₁.adj u v → G₂.adj (f u) (f v)) :
    PaddedEdge G₁ → PaddedEdge G₂
  | .origEdge u v hlt hadj =>
    if h : (f u).val < (f v).val then
      .origEdge (f u) (f v) h (hf_adj u v hadj)
    else
      .origEdge (f v) (f u) (by
        have hne : f u ≠ f v := fun heq => by have := hf_inj u v heq; omega
        have hne_val : (f u).val ≠ (f v).val := fun hv => hne (Fin.ext hv)
        omega) (G₂.symm _ _ (hf_adj u v hadj))
  | .leafEdge v i => .leafEdge (f v) i

private def mapFlip {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)}
    (f : Fin n₁ → Fin n₂) : PaddedEdge G₁ → Bool → Bool
  | .origEdge u v _ _, b => if (f u).val < (f v).val then b else !b
  | .leafEdge _ _, b => b

private def mapRV {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (hf_inj : ∀ u v, f u = f v → u = v)
    (hf_adj : ∀ u v, G₁.adj u v → G₂.adj (f u) (f v)) :
    ReductionVertex G₁ → ReductionVertex G₂
  | .pv x => .pv (mapPV f x)
  | .pe e => .pe (mapPE f hf_inj hf_adj e)
  | .cl e b => .cl (mapPE f hf_inj hf_adj e) (mapFlip f e b)

private theorem paddedEnd_mapPE {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (hf_inj : ∀ u v, f u = f v → u = v)
    (hf_adj : ∀ u v, G₁.adj u v → G₂.adj (f u) (f v))
    (e : PaddedEdge G₁) (b : Bool) :
    paddedEnd (mapPE f hf_inj hf_adj e) (mapFlip f e b) = mapPV f (paddedEnd e b) := by
  cases e with
  | origEdge u v hlt hadj =>
    simp only [mapPE, mapFlip]
    split
    · cases b <;> rfl
    · cases b <;> rfl
  | leafEdge v i =>
    cases b <;> rfl

private theorem mapRV_inv {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (g : Fin n₂ → Fin n₁)
    (hgf : ∀ v, g (f v) = v)
    (hf_inj : ∀ u v, f u = f v → u = v) (hg_inj : ∀ u v, g u = g v → u = v)
    (hf_adj : ∀ u v, G₁.adj u v → G₂.adj (f u) (f v))
    (hg_adj : ∀ u v, G₂.adj u v → G₁.adj (g u) (g v)) :
    ∀ x : ReductionVertex G₁, mapRV g hg_inj hg_adj (mapRV f hf_inj hf_adj x) = x := by
  have hpe_inv : ∀ e : PaddedEdge G₁, mapPE g hg_inj hg_adj (mapPE f hf_inj hf_adj e) = e := by
    intro e
    cases e with
    | origEdge u v hlt hadj =>
      by_cases hlt' : (f u).val < (f v).val
      · simp only [mapPE, dif_pos hlt', hgf, dif_pos hlt]
      · have hnot : ¬ (v.val < u.val) := by omega
        simp only [mapPE, dif_neg hlt', hgf, dif_neg hnot]
    | leafEdge v i =>
      simp only [mapPE, hgf]
  intro x
  cases x with
  | pv p =>
    cases p <;> simp only [mapRV, mapPV, hgf]
  | pe e =>
    simp only [mapRV, hpe_inv]
  | cl e b =>
    simp only [mapRV]
    have heq := hpe_inv e
    have hbeq : mapFlip g (mapPE f hf_inj hf_adj e) (mapFlip f e b) = b := by
      cases e with
      | origEdge u v hlt hadj =>
        by_cases hlt' : (f u).val < (f v).val
        · simp only [mapPE, mapFlip, dif_pos hlt', if_pos hlt', hgf, if_pos hlt]
        · have hnot : ¬ (v.val < u.val) := by omega
          simp only [mapPE, mapFlip, dif_neg hlt', if_neg hlt', hgf, if_neg hnot]
          cases b <;> rfl
      | leafEdge v i => rfl
    rw [heq, hbeq]

private theorem bpt_iso_forward {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (hiso : GraphIso G₁ G₂) : GraphIso (bptGraph G₁) (bptGraph G₂) := by
  rcases hiso with ⟨f, g, hgf, hfg, hadj⟩
  have hf_inj : ∀ u v, f u = f v → u = v := fun u v h => by rw [← hgf u, ← hgf v, h]
  have hg_inj : ∀ u v, g u = g v → u = v := fun u v h => by rw [← hfg u, ← hfg v, h]
  have hf_adj : ∀ u v, G₁.adj u v → G₂.adj (f u) (f v) := fun u v h => (hadj u v).mp h
  have hg_adj : ∀ u v, G₂.adj u v → G₁.adj (g u) (g v) := fun u v h => by
    rw [hadj, hfg, hfg]; exact h
  let F := mapRV f hf_inj hf_adj
  let G' := mapRV g hg_inj hg_adj
  have hGF : ∀ x, G' (F x) = x := mapRV_inv f g hgf hf_inj hg_inj hf_adj hg_adj
  have hFG : ∀ y, F (G' y) = y := mapRV_inv g f hfg hg_inj hf_inj hg_adj hf_adj
  have hF_inj : ∀ x y, F x = F y → x = y := fun x y h => by rw [← hGF x, ← hGF y, h]
  have hmapPV_inj : ∀ x y, mapPV f x = mapPV f y → x = y := by
    intro x y h
    cases x <;> cases y <;> simp only [mapPV] at h
    · injection h with hv; exact congrArg PaddedVertex.orig (hf_inj _ _ hv)
    · cases h
    · cases h
    · injection h with hv hi; rw [hf_inj _ _ hv, hi]
  have hmapPE_inj : ∀ e₁ e₂, mapPE f hf_inj hf_adj e₁ = mapPE f hf_inj hf_adj e₂ → e₁ = e₂ := by
    intro e₁ e₂ h
    have := hF_inj (.pe e₁) (.pe e₂) (congrArg ReductionVertex.pe h)
    injection this
  refine ⟨F, G', hGF, hFG, fun x y => ?_⟩
  cases x <;> cases y <;> simp only [bptGraph, bptAdj, F, mapRV]
  · rw [paddedEnd_mapPE]
    exact ⟨fun h => congrArg (mapPV f) h, fun h => hmapPV_inj _ _ h⟩
  · exact ⟨fun h => congrArg (mapPE f hf_inj hf_adj) h, fun h => hmapPE_inj _ _ h⟩
  · rw [paddedEnd_mapPE]
    exact ⟨fun h => congrArg (mapPV f) h, fun h => hmapPV_inj _ _ h⟩
  · exact ⟨fun h => congrArg (mapPE f hf_inj hf_adj) h, fun h => hmapPE_inj _ _ h⟩
  · constructor
    · intro h
      apply Classical.byContradiction; intro hneg
      have he : mapPE f hf_inj hf_adj _ = mapPE f hf_inj hf_adj _ :=
        Classical.byContradiction (fun h1 => hneg (Or.inl h1))
      have hb : mapFlip f _ _ = mapFlip f _ _ :=
        Classical.byContradiction (fun h2 => hneg (Or.inr h2))
      have hcl : F (.cl _ _) = F (.cl _ _) := congrArg₂ ReductionVertex.cl he hb
      have hcl' := hF_inj _ _ hcl
      injection hcl' with he' hb'
      rcases h with h1 | h2
      · exact h1 he'
      · exact h2 hb'
    · intro h
      apply Classical.byContradiction; intro hneg
      have he : _ = _ := Classical.byContradiction (fun h1 => hneg (Or.inl h1))
      have hb : _ = _ := Classical.byContradiction (fun h2 => hneg (Or.inr h2))
      subst he; subst hb
      rcases h with h1 | h2
      · exact h1 rfl
      · exact h2 rfl

-- First-order graph invariants characterizing the 4 vertex layers of `bptGraph G` (for `n > 0`)

private def IsCliqueV {V : Type} (H : SimpleGraph V) (x : V) : Prop :=
  ∀ y z, y ≠ x → z ≠ x → ¬ H.adj x y → ¬ H.adj x z → ¬ H.adj y z

private def HasAtLeast3N {V : Type} (H : SimpleGraph V) (x : V) : Prop :=
  ∃ c₁ c₂ c₃, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ H.adj x c₁ ∧ H.adj x c₂ ∧ H.adj x c₃

private def HasExact2N {V : Type} (H : SimpleGraph V) (x : V) : Prop :=
  ∃ c₁ c₂, c₁ ≠ c₂ ∧ ∀ c, H.adj x c ↔ c = c₁ ∨ c = c₂

private theorem isCliqueV_iff {n : Nat} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (x : ReductionVertex G) :
    IsCliqueV (bptGraph G) x ↔ ∃ e b, x = .cl e b := by
  constructor
  · intro hcl
    cases x with
    | cl e b => exact ⟨e, b, rfl⟩
    | pv p =>
      cases p with
      | orig v =>
        let e := PaddedEdge.leafEdge (G := G) v 0
        have hbad := hcl (.pe e) (.cl e true)
          (by intro h; cases h) (by intro h; cases h)
          (by simp [bptGraph, bptAdj])
          (by simp [bptGraph, bptAdj, e, paddedEnd])
        exact False.elim (hbad (by simp [bptGraph, bptAdj]))
      | leaf v i =>
        let e := PaddedEdge.leafEdge (G := G) v i
        have hbad := hcl (.pe e) (.cl e false)
          (by intro h; cases h) (by intro h; cases h)
          (by simp [bptGraph, bptAdj])
          (by simp [bptGraph, bptAdj, e, paddedEnd])
        exact False.elim (hbad (by simp [bptGraph, bptAdj]))
    | pe e =>
      let v0 : Fin n := ⟨0, hn⟩
      let e0 := PaddedEdge.leafEdge (G := G) v0 0
      let e1 := PaddedEdge.leafEdge (G := G) v0 1
      have hne01 : e0 ≠ e1 := by intro h; injection h with _ hi; exact absurd hi (by decide)
      have hex : ∃ e' : PaddedEdge G, e' ≠ e := by
        by_cases h : e = e0
        · exact ⟨e1, fun he => hne01 (h ▸ he).symm⟩
        · exact ⟨e0, fun he => h he.symm⟩
      obtain ⟨e', he'⟩ := hex
      have hbad := hcl (.pe e') (.cl e' false)
        (fun h => he' (by injection h)) (by intro h; cases h)
        (by simp [bptGraph, bptAdj])
        (by simp [bptGraph, bptAdj]; exact he')
      exact False.elim (hbad (by simp [bptGraph, bptAdj]))
  · rintro ⟨e, b, rfl⟩ y z hy hz hxy hxz hyz
    cases y with
    | cl e₁ b₁ =>
      apply hxy
      simp only [bptGraph, bptAdj]
      apply Classical.byContradiction; intro h
      have he : e = e₁ := Classical.byContradiction (fun h1 => h (Or.inl h1))
      have hb : b = b₁ := Classical.byContradiction (fun h2 => h (Or.inr h2))
      exact hy (by rw [he, hb])
    | pv _ =>
      cases z with
      | cl e₂ b₂ =>
        apply hxz
        simp only [bptGraph, bptAdj]
        apply Classical.byContradiction; intro h
        have he : e = e₂ := Classical.byContradiction (fun h1 => h (Or.inl h1))
        have hb : b = b₂ := Classical.byContradiction (fun h2 => h (Or.inr h2))
        exact hz (by rw [he, hb])
      | pv _ => exact hyz
      | pe _ => exact hyz
    | pe _ =>
      cases z with
      | cl e₂ b₂ =>
        apply hxz
        simp only [bptGraph, bptAdj]
        apply Classical.byContradiction; intro h
        have he : e = e₂ := Classical.byContradiction (fun h1 => h (Or.inl h1))
        have hb : b = b₂ := Classical.byContradiction (fun h2 => h (Or.inr h2))
        exact hz (by rw [he, hb])
      | pv _ => exact hyz
      | pe _ => exact hyz

private theorem isOrigV_iff {n : Nat} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (x : ReductionVertex G) :
    (¬ IsCliqueV (bptGraph G) x ∧ HasAtLeast3N (bptGraph G) x) ↔ ∃ v : Fin n, x = .pv (.orig v) := by
  constructor
  · rintro ⟨hncl, c₁, c₂, c₃, h12, h13, h23, ha1, ha2, ha3⟩
    cases x with
    | cl e b => exact False.elim (hncl ((isCliqueV_iff hn G (.cl e b)).mpr ⟨e, b, rfl⟩))
    | pe e =>
      cases c₁ with
      | pv _ => exact False.elim ha1
      | pe _ => exact False.elim ha1
      | cl e₁ b₁ =>
        simp only [bptGraph, bptAdj] at ha1; subst ha1
        cases c₂ with
        | pv _ => exact False.elim ha2
        | pe _ => exact False.elim ha2
        | cl e₂ b₂ =>
          simp only [bptGraph, bptAdj] at ha2; subst ha2
          cases c₃ with
          | pv _ => exact False.elim ha3
          | pe _ => exact False.elim ha3
          | cl e₃ b₃ =>
            simp only [bptGraph, bptAdj] at ha3; subst ha3
            cases b₁ <;> cases b₂ <;> cases b₃
            · exact False.elim (h12 rfl)
            · exact False.elim (h12 rfl)
            · exact False.elim (h13 rfl)
            · exact False.elim (h23 rfl)
            · exact False.elim (h23 rfl)
            · exact False.elim (h13 rfl)
            · exact False.elim (h12 rfl)
            · exact False.elim (h12 rfl)
    | pv p =>
      cases p with
      | orig v => exact ⟨v, rfl⟩
      | leaf v i =>
        have huniq : ∀ c, (bptGraph G).adj (.pv (.leaf v i)) c →
            c = .cl (.leafEdge v i) true := by
          intro c hc
          cases c with
          | pv _ => exact False.elim hc
          | pe _ => exact False.elim hc
          | cl e b =>
            cases e with
            | origEdge _ _ _ _ => cases b <;> cases hc
            | leafEdge v' i' =>
              cases b with
              | false => cases hc
              | true =>
                simp only [bptGraph, bptAdj, paddedEnd] at hc
                injection hc with hv hi
                rw [hv, hi]
        exact False.elim (h12 ((huniq c₁ ha1).trans (huniq c₂ ha2).symm))
  · rintro ⟨v, rfl⟩
    refine ⟨fun hcl => ?_,
      .cl (.leafEdge v 0) false, .cl (.leafEdge v 1) false, .cl (.leafEdge v 2) false,
      ?_, ?_, ?_, rfl, rfl, rfl⟩
    · rcases (isCliqueV_iff hn G (.pv (.orig v))).mp hcl with ⟨_, _, h⟩
      cases h
    · intro h; injection h with he _; injection he with _ hi; exact absurd hi (by decide)
    · intro h; injection h with he _; injection he with _ hi; exact absurd hi (by decide)
    · intro h; injection h with he _; injection he with _ hi; exact absurd hi (by decide)

private theorem isEdgeV_iff {n : Nat} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (x : ReductionVertex G) :
    (¬ IsCliqueV (bptGraph G) x ∧ HasExact2N (bptGraph G) x) ↔ ∃ e : PaddedEdge G, x = .pe e := by
  constructor
  · rintro ⟨hncl, c₁, c₂, h12, hiff⟩
    cases x with
    | cl e b => exact False.elim (hncl ((isCliqueV_iff hn G (.cl e b)).mpr ⟨e, b, rfl⟩))
    | pe e => exact ⟨e, rfl⟩
    | pv p =>
      cases p with
      | orig v =>
        have ha0 : (bptGraph G).adj (.pv (.orig v)) (.cl (.leafEdge v 0) false) := rfl
        have ha1 : (bptGraph G).adj (.pv (.orig v)) (.cl (.leafEdge v 1) false) := rfl
        have ha2 : (bptGraph G).adj (.pv (.orig v)) (.cl (.leafEdge v 2) false) := rfl
        have h0 := (hiff _).mp ha0
        have h1 := (hiff _).mp ha1
        have h2 := (hiff _).mp ha2
        have ne01 : (ReductionVertex.cl (G := G) (.leafEdge v 0) false) ≠ .cl (.leafEdge v 1) false := by
          intro h; injection h with he _; injection he with _ hi; exact absurd hi (by decide)
        have ne02 : (ReductionVertex.cl (G := G) (.leafEdge v 0) false) ≠ .cl (.leafEdge v 2) false := by
          intro h; injection h with he _; injection he with _ hi; exact absurd hi (by decide)
        have ne12 : (ReductionVertex.cl (G := G) (.leafEdge v 1) false) ≠ .cl (.leafEdge v 2) false := by
          intro h; injection h with he _; injection he with _ hi; exact absurd hi (by decide)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact False.elim (ne01 (h0.trans h1.symm))
        · exact False.elim (ne01 (h0.trans h1.symm))
        · exact False.elim (ne02 (h0.trans h2.symm))
        · exact False.elim (ne12 (h1.trans h2.symm))
        · exact False.elim (ne12 (h1.trans h2.symm))
        · exact False.elim (ne02 (h0.trans h2.symm))
        · exact False.elim (ne01 (h0.trans h1.symm))
        · exact False.elim (ne01 (h0.trans h1.symm))
      | leaf v i =>
        have huniq : ∀ c, (bptGraph G).adj (.pv (.leaf v i)) c →
            c = .cl (.leafEdge v i) true := by
          intro c hc
          cases c with
          | pv _ => exact False.elim hc
          | pe _ => exact False.elim hc
          | cl e b =>
            cases e with
            | origEdge _ _ _ _ => cases b <;> cases hc
            | leafEdge v' i' =>
              cases b with
              | false => cases hc
              | true =>
                simp only [bptGraph, bptAdj, paddedEnd] at hc
                injection hc with hv hi
                rw [hv, hi]
        have h1 := huniq c₁ ((hiff c₁).mpr (Or.inl rfl))
        have h2 := huniq c₂ ((hiff c₂).mpr (Or.inr rfl))
        exact False.elim (h12 (h1.trans h2.symm))
  · rintro ⟨e, rfl⟩
    refine ⟨fun hcl => ?_, ⟨.cl e false, .cl e true, (by intro h; cases h), fun c => ?_⟩⟩
    · rcases (isCliqueV_iff hn G (.pe e)).mp hcl with ⟨_, _, h⟩
      cases h
    · cases c with
      | pv _ => simp [bptGraph, bptAdj]
      | pe _ => simp [bptGraph, bptAdj]
      | cl e' b' =>
        simp only [bptGraph, bptAdj]
        constructor
        · intro h; subst h; cases b'
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h)
          · injection h
          · injection h

private theorem iso_preserves_isCliqueV {V W : Type} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (f : V → W) (g : W → V) (hgf : ∀ v, g (f v) = v) (hfg : ∀ w, f (g w) = w)
    (hadj : ∀ u v, H₁.adj u v ↔ H₂.adj (f u) (f v)) (x : V) :
    IsCliqueV H₁ x ↔ IsCliqueV H₂ (f x) := by
  have hf_inj : ∀ u v, f u = f v → u = v := fun u v h => by rw [← hgf u, ← hgf v, h]
  constructor
  · intro h y z hy hz hxy hxz hyz
    have h1 : g y ≠ x := fun heq => hy (by rw [← hfg y, heq])
    have h2 : g z ≠ x := fun heq => hz (by rw [← hfg z, heq])
    have h3 : ¬ H₁.adj x (g y) := fun h => hxy (by rw [← hfg y]; exact (hadj _ _).mp h)
    have h4 : ¬ H₁.adj x (g z) := fun h => hxz (by rw [← hfg z]; exact (hadj _ _).mp h)
    have h5 : H₁.adj (g y) (g z) := (hadj _ _).mpr (by rw [hfg, hfg]; exact hyz)
    exact h (g y) (g z) h1 h2 h3 h4 h5
  · intro h y z hy hz hxy hxz hyz
    exact h (f y) (f z) (fun heq => hy (hf_inj _ _ heq)) (fun heq => hz (hf_inj _ _ heq))
      (fun h' => hxy ((hadj _ _).mpr h')) (fun h' => hxz ((hadj _ _).mpr h'))
      ((hadj _ _).mp hyz)

private theorem iso_preserves_has3N {V W : Type} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (f : V → W) (g : W → V) (hgf : ∀ v, g (f v) = v) (hfg : ∀ w, f (g w) = w)
    (hadj : ∀ u v, H₁.adj u v ↔ H₂.adj (f u) (f v)) (x : V) :
    HasAtLeast3N H₁ x ↔ HasAtLeast3N H₂ (f x) := by
  have hf_inj : ∀ u v, f u = f v → u = v := fun u v h => by rw [← hgf u, ← hgf v, h]
  have hg_inj : ∀ u v, g u = g v → u = v := fun u v h => by rw [← hfg u, ← hfg v, h]
  constructor
  · rintro ⟨c₁, c₂, c₃, h12, h13, h23, a1, a2, a3⟩
    exact ⟨f c₁, f c₂, f c₃, fun h => h12 (hf_inj _ _ h), fun h => h13 (hf_inj _ _ h),
      fun h => h23 (hf_inj _ _ h), (hadj _ _).mp a1, (hadj _ _).mp a2, (hadj _ _).mp a3⟩
  · rintro ⟨c₁, c₂, c₃, h12, h13, h23, a1, a2, a3⟩
    exact ⟨g c₁, g c₂, g c₃, fun h => h12 (hg_inj _ _ h), fun h => h13 (hg_inj _ _ h),
      fun h => h23 (hg_inj _ _ h),
      (hadj _ _).mpr (by rw [hfg]; exact a1),
      (hadj _ _).mpr (by rw [hfg]; exact a2),
      (hadj _ _).mpr (by rw [hfg]; exact a3)⟩

private theorem iso_preserves_has2N {V W : Type} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (f : V → W) (g : W → V) (hgf : ∀ v, g (f v) = v) (hfg : ∀ w, f (g w) = w)
    (hadj : ∀ u v, H₁.adj u v ↔ H₂.adj (f u) (f v)) (x : V) :
    HasExact2N H₁ x ↔ HasExact2N H₂ (f x) := by
  have hf_inj : ∀ u v, f u = f v → u = v := fun u v h => by rw [← hgf u, ← hgf v, h]
  have hg_inj : ∀ u v, g u = g v → u = v := fun u v h => by rw [← hfg u, ← hfg v, h]
  constructor
  · rintro ⟨c₁, c₂, h12, hiff⟩
    refine ⟨f c₁, f c₂, fun h => h12 (hf_inj _ _ h), fun c => ?_⟩
    have ha : H₂.adj (f x) c ↔ H₁.adj x (g c) := by
      rw [hadj, hfg]
    rw [ha, hiff]
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [← hfg c, h])
      · exact Or.inr (by rw [← hfg c, h])
    · rintro (rfl | rfl)
      · exact Or.inl (hgf c₁)
      · exact Or.inr (hgf c₂)
  · rintro ⟨c₁, c₂, h12, hiff⟩
    refine ⟨g c₁, g c₂, fun h => h12 (hg_inj _ _ h), fun c => ?_⟩
    rw [hadj, hiff]
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [← hgf c, h])
      · exact Or.inr (by rw [← hgf c, h])
    · rintro (rfl | rfl)
      · exact Or.inl (hfg c₁)
      · exact Or.inr (hfg c₂)

private theorem bpt_adj_orig_iff {n : Nat} (hn : 0 < n) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    G.adj u v ↔
      u ≠ v ∧
      ∃ y, (¬ IsCliqueV (bptGraph G) y ∧ HasExact2N (bptGraph G) y) ∧
        (∃ c₁, (bptGraph G).adj (.pv (.orig u)) c₁ ∧ (bptGraph G).adj y c₁) ∧
        (∃ c₂, (bptGraph G).adj (.pv (.orig v)) c₂ ∧ (bptGraph G).adj y c₂) := by
  constructor
  · intro huv
    have hne : u ≠ v := fun h => G.loopless u (h ▸ huv)
    have hne_val : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
    refine ⟨hne, ?_⟩
    by_cases hlt : u.val < v.val
    · let e := PaddedEdge.origEdge (G := G) u v hlt huv
      exact ⟨.pe e, (isEdgeV_iff hn G (.pe e)).mpr ⟨e, rfl⟩,
        ⟨.cl e false, rfl, rfl⟩, ⟨.cl e true, rfl, rfl⟩⟩
    · let e := PaddedEdge.origEdge (G := G) v u (by omega) (G.symm u v huv)
      exact ⟨.pe e, (isEdgeV_iff hn G (.pe e)).mpr ⟨e, rfl⟩,
        ⟨.cl e true, rfl, rfl⟩, ⟨.cl e false, rfl, rfl⟩⟩
  · rintro ⟨hne, y, hy_edge, ⟨c₁, huc1, hyc1⟩, ⟨c₂, hvc2, hyc2⟩⟩
    obtain ⟨e, rfl⟩ := (isEdgeV_iff hn G y).mp hy_edge
    cases c₁ with
    | pv _ => exact False.elim hyc1
    | pe _ => exact False.elim hyc1
    | cl e₁ b₁ =>
      simp only [bptGraph, bptAdj] at hyc1; subst hyc1
      cases c₂ with
      | pv _ => exact False.elim hyc2
      | pe _ => exact False.elim hyc2
      | cl e₂ b₂ =>
        simp only [bptGraph, bptAdj] at hyc2; subst hyc2
        simp only [bptGraph, bptAdj] at huc1 hvc2
        cases e₂ with
        | origEdge a b hlt hadj =>
          cases b₁ <;> cases b₂ <;> simp only [paddedEnd] at huc1 hvc2
          · injection huc1 with ha; injection hvc2 with hb; exact absurd (ha.trans hb.symm) hne
          · injection huc1 with ha; injection hvc2 with hb; rw [ha, hb]; exact hadj
          · injection huc1 with ha; injection hvc2 with hb; rw [ha, hb]; exact G.symm a b hadj
          · injection huc1 with ha; injection hvc2 with hb; exact absurd (ha.trans hb.symm) hne
        | leafEdge w i =>
          cases b₁ <;> cases b₂ <;> simp only [paddedEnd] at huc1 hvc2
          · injection huc1 with hu; injection hvc2 with hv; exact absurd (hu.trans hv.symm) hne
          · cases hvc2
          · cases huc1
          · cases huc1

private theorem bpt_iso_backward {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (hiso : GraphIso (bptGraph G₁) (bptGraph G₂)) : GraphIso G₁ G₂ := by
  rcases hiso with ⟨F, G', hGF, hFG, hFadj⟩
  cases n₁ with
  | zero =>
    cases n₂ with
    | zero =>
      exact ⟨fun v => Fin.elim0 v, fun w => Fin.elim0 w, fun v => Fin.elim0 v,
        fun w => Fin.elim0 w, fun u => Fin.elim0 u⟩
    | succ m₂ =>
      have x : ReductionVertex G₁ := G' (.pv (.orig ⟨0, Nat.zero_lt_succ m₂⟩))
      cases x with
      | pv p => cases p with | orig v => exact Fin.elim0 v | leaf v _ => exact Fin.elim0 v
      | pe e => cases e with | origEdge u _ _ _ => exact Fin.elim0 u | leafEdge v _ => exact Fin.elim0 v
      | cl e _ => cases e with | origEdge u _ _ _ => exact Fin.elim0 u | leafEdge v _ => exact Fin.elim0 v
  | succ m₁ =>
    cases n₂ with
    | zero =>
      have y : ReductionVertex G₂ := F (.pv (.orig ⟨0, Nat.zero_lt_succ m₁⟩))
      cases y with
      | pv p => cases p with | orig v => exact Fin.elim0 v | leaf v _ => exact Fin.elim0 v
      | pe e => cases e with | origEdge u _ _ _ => exact Fin.elim0 u | leafEdge v _ => exact Fin.elim0 v
      | cl e _ => cases e with | origEdge u _ _ _ => exact Fin.elim0 u | leafEdge v _ => exact Fin.elim0 v
    | succ m₂ =>
      have hn₁ : 0 < m₁ + 1 := Nat.zero_lt_succ m₁
      have hn₂ : 0 < m₂ + 1 := Nat.zero_lt_succ m₂
      have hGadj : ∀ x y, (bptGraph G₂).adj x y ↔ (bptGraph G₁).adj (G' x) (G' y) := by
        intro x y
        rw [hFadj (G' x) (G' y), hFG, hFG]
      have hf_ex : ∀ v : Fin (m₁ + 1), ∃ w : Fin (m₂ + 1), F (.pv (.orig v)) = .pv (.orig w) := by
        intro v
        have h1 : ¬ IsCliqueV (bptGraph G₁) (.pv (.orig v)) ∧ HasAtLeast3N (bptGraph G₁) (.pv (.orig v)) :=
          (isOrigV_iff hn₁ G₁ _).mpr ⟨v, rfl⟩
        have h2 : ¬ IsCliqueV (bptGraph G₂) (F (.pv (.orig v))) ∧ HasAtLeast3N (bptGraph G₂) (F (.pv (.orig v))) :=
          ⟨fun hc => h1.1 ((iso_preserves_isCliqueV F G' hGF hFG hFadj _).mpr hc),
           (iso_preserves_has3N F G' hGF hFG hFadj _).mp h1.2⟩
        exact (isOrigV_iff hn₂ G₂ _).mp h2
      have hg_ex : ∀ w : Fin (m₂ + 1), ∃ v : Fin (m₁ + 1), G' (.pv (.orig w)) = .pv (.orig v) := by
        intro w
        have h1 : ¬ IsCliqueV (bptGraph G₂) (.pv (.orig w)) ∧ HasAtLeast3N (bptGraph G₂) (.pv (.orig w)) :=
          (isOrigV_iff hn₂ G₂ _).mpr ⟨w, rfl⟩
        have h2 : ¬ IsCliqueV (bptGraph G₁) (G' (.pv (.orig w))) ∧ HasAtLeast3N (bptGraph G₁) (G' (.pv (.orig w))) :=
          ⟨fun hc => h1.1 ((iso_preserves_isCliqueV G' F hFG hGF hGadj _).mpr hc),
           (iso_preserves_has3N G' F hFG hGF hGadj _).mp h1.2⟩
        exact (isOrigV_iff hn₁ G₁ _).mp h2
      let f : Fin (m₁ + 1) → Fin (m₂ + 1) := fun v => Classical.choose (hf_ex v)
      let g : Fin (m₂ + 1) → Fin (m₁ + 1) := fun w => Classical.choose (hg_ex w)
      have hf_spec : ∀ v, F (.pv (.orig v)) = .pv (.orig (f v)) := fun v => Classical.choose_spec (hf_ex v)
      have hg_spec : ∀ w, G' (.pv (.orig w)) = .pv (.orig (g w)) := fun w => Classical.choose_spec (hg_ex w)
      have hgf : ∀ v, g (f v) = v := by
        intro v
        have h1 : ReductionVertex.pv (G := G₁) (.orig (g (f v))) = .pv (.orig v) := by
          rw [← hg_spec (f v), ← hf_spec v, hGF]
        injection h1 with hp
        injection hp
      have hfg : ∀ w, f (g w) = w := by
        intro w
        have h1 : ReductionVertex.pv (G := G₂) (.orig (f (g w))) = .pv (.orig w) := by
          rw [← hf_spec (g w), ← hg_spec w, hFG]
        injection h1 with hp
        injection hp
      refine ⟨f, g, hgf, hfg, fun u v => ?_⟩
      rw [bpt_adj_orig_iff hn₁ G₁ u v, bpt_adj_orig_iff hn₂ G₂ (f u) (f v)]
      have hf_inj : ∀ a b, f a = f b → a = b := fun a b h => by rw [← hgf a, ← hgf b, h]
      constructor
      · rintro ⟨hne, y, ⟨hncl, h2n⟩, ⟨c₁, huc1, hyc1⟩, ⟨c₂, hvc2, hyc2⟩⟩
        refine ⟨fun heq => hne (hf_inj u v heq), F y,
          ⟨fun hc => hncl ((iso_preserves_isCliqueV F G' hGF hFG hFadj y).mpr hc),
           (iso_preserves_has2N F G' hGF hFG hFadj y).mp h2n⟩,
          ⟨F c₁, by rw [← hf_spec u]; exact (hFadj _ _).mp huc1, (hFadj _ _).mp hyc1⟩,
          ⟨F c₂, by rw [← hf_spec v]; exact (hFadj _ _).mp hvc2, (hFadj _ _).mp hyc2⟩⟩
      · rintro ⟨hne, y, ⟨hncl, h2n⟩, ⟨c₁, huc1, hyc1⟩, ⟨c₂, hvc2, hyc2⟩⟩
        refine ⟨fun heq => hne (congrArg f heq), G' y,
          ⟨fun hc => hncl ((iso_preserves_isCliqueV G' F hFG hGF hGadj y).mpr hc),
           (iso_preserves_has2N G' F hFG hGF hGadj y).mp h2n⟩,
          ⟨G' c₁, ?_, (hGadj _ _).mp hyc1⟩,
          ⟨G' c₂, ?_, (hGadj _ _).mp hyc2⟩⟩
        · have := (hGadj _ _).mp huc1
          rw [hg_spec, hgf] at this
          exact this
        · have := (hGadj _ _).mp hvc2
          rw [hg_spec, hgf] at this
          exact this

private theorem part3b_bpt_iso (n₁ n₂ : Nat) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    GraphIso G₁ G₂ ↔ GraphIso (bptGraph G₁) (bptGraph G₂) :=
  ⟨bpt_iso_forward, bpt_iso_backward⟩

end OMA.S_mo_228130.Proof

theorem OMA.solution : type_of% @OMA.S_mo_228130.main := by
  refine ⟨?_, ⟨OMA.S_mo_228130.Proof.part2a_k22_unrooted,
               OMA.S_mo_228130.Proof.part2b_k22_not_rooted⟩,
          OMA.S_mo_228130.Proof.part3a_bpt_unrooted,
          OMA.S_mo_228130.Proof.part3b_bpt_iso⟩
  intro V G ⟨W, D, P, hRT, hP_path, hP_adj⟩
  exact ⟨W, D, P, hRT.1, hP_path, hP_adj⟩
