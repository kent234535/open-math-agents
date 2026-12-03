import OMAStatements.S_mo_185749

open OMA.S_mo_185749

private theorem mem_tables {n : ℕ} (K : Finset (Fin n)) (f g h : Vertex n) :
    h ∈ tables K f g ↔ Depends K h ∧ f = h ∘ g := by
  classical
  unfold tables
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, funext fun x => (ht x).symm⟩
    intro x y hxy
    change t (project K x) = t (project K y)
    exact congrArg t (funext fun i => hxy i i.property)
  · rintro ⟨hd, hf⟩
    let fill : ({i : Fin n // i ∈ K} → Bool) → Word n :=
      fun v i => if hi : i ∈ K then v ⟨i, hi⟩ else false
    have hfill (x : Word n) : h (fill (project K x)) = h x := by
      apply hd
      intro i hi
      simp [fill, project, hi]
    refine ⟨h ∘ fill, ?_, funext hfill⟩
    intro x
    exact (hfill (g x)).trans (congrFun hf x).symm

private theorem count_eq {n : ℕ} (k : ℕ) (f g : Vertex n) :
    edgeCount k f g = tableCount k f g := by
  classical
  unfold edgeCount tableCount
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_powersetCard, Finset.subset_univ, mem_tables, Labels]
  constructor
  · rintro ⟨⟨K, hK, hd⟩, hf⟩
    exact ⟨K, hK, hd, hf⟩
  · rintro ⟨K, hK, hd, hf⟩
    exact ⟨⟨K, hK, hd⟩, hf⟩

theorem OMA.solution : type_of% @OMA.S_mo_185749.main := by
  intro n k a b
  have h : (edgeCount k : Vertex n → Vertex n → ℕ) = tableCount k :=
    funext fun f => funext fun g => count_eq k f g
  rw [h]
