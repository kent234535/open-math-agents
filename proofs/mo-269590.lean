import OMAStatements.S_mo_269590

open OMA.S_mo_269590

private def discrete (A : Type) : SSet where
  obj _ := A
  res _ x := x
  id_res _ _ := rfl
  comp_res _ _ _ := rfl

private theorem diagonal (I : Type) (X : I → SSet) :
    ∃ Y : SSet, ∀ i, ¬ ∃ f : Y.obj 0 → (X i).obj 0, ∀ a b, f a = f b → a = b := by
  let U : Type := Σ i, (X i).obj 0
  refine ⟨discrete (U → Prop), ?_⟩
  intro i h
  obtain ⟨f, hf⟩ := h
  let j : (U → Prop) → U := fun s => ⟨i, f s⟩
  have hij : ∀ s t, j s = j t → s = t := by
    intro s t e
    exact hf s t (eq_of_heq (Sigma.mk.inj e).2)
  let D : U → Prop := fun b => ∀ s : U → Prop, j s = b → ¬ s b
  have hn : ¬ D (j D) := fun hD => hD D rfl hD
  exact hn (fun s hs => by rw [hij s D hs]; exact hn)

private def largeCat (w : WeakMaps) : Relative where
  Obj := SSet
  Hom := MapS
  ident := idS
  mul := compS
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  W := w.mem
  ids := w.ids
  closed := w.comp

theorem OMA.solution : type_of% @OMA.S_mo_269590.main := by
  refine ⟨diagonal, ?_, fun w => ⟨largeCat w, rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩⟩
  intro J obj ho I p hp
  obtain ⟨Y, hY⟩ := diagonal I (fun i => obj (p i))
  obtain ⟨j, hj⟩ := ho Y
  obtain ⟨i, hi⟩ := hp j
  apply hY i
  rw [hi, hj]
  exact ⟨fun a => a, fun _ _ h => h⟩
