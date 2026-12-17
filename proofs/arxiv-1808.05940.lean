import OMAStatements.S_arxiv_1808_05940

open OMA.S_arxiv_1808_05940

private def unskipIdx {n : Nat} (v w : Fin n) (hw : w ≠ v) : Fin (n - 1) :=
  if h : w.val < v.val then
    ⟨w.val, by omega⟩
  else
    ⟨w.val - 1, by
      have hne : w.val ≠ v.val := fun e => hw (Fin.ext e)
      omega⟩

private theorem skipIdx_ne {n : Nat} (v : Fin n) (i : Fin (n - 1)) : skipIdx v i ≠ v := by
  intro heq
  have hval : (skipIdx v i).val = v.val := congrArg Fin.val heq
  unfold skipIdx at hval
  if h : i.val < v.val then
    simp [h] at hval; omega
  else
    simp [h] at hval; omega

private theorem skipIdx_inj {n : Nat} (v : Fin n) {i j : Fin (n - 1)}
    (h : skipIdx v i = skipIdx v j) : i = j := by
  have hval : (skipIdx v i).val = (skipIdx v j).val := congrArg Fin.val h
  unfold skipIdx at hval
  apply Fin.ext
  if hi : i.val < v.val then
    if hj : j.val < v.val then simp [hi, hj] at hval; omega
    else simp [hi, hj] at hval; omega
  else
    if hj : j.val < v.val then simp [hi, hj] at hval; omega
    else simp [hi, hj] at hval; omega

private theorem skipIdx_unskipIdx {n : Nat} (v w : Fin n) (hw : w ≠ v) :
    skipIdx v (unskipIdx v w hw) = w := by
  apply Fin.ext
  unfold skipIdx unskipIdx
  if h : w.val < v.val then
    simp [h]
  else
    have hne : w.val ≠ v.val := fun e => hw (Fin.ext e)
    have hlt : ¬ (w.val - 1 < v.val) := by omega
    simp [h, hlt]
    omega

private theorem planar_of_minor {H G : FinGraph} (h : IsMinor H G) (hG : IsPlanar G) :
    IsPlanar H :=
  ⟨fun h5 => hG.1 (IsMinor.trans h5 h), fun h33 => hG.2 (IsMinor.trans h33 h)⟩

private theorem delVertex_iso {H G : FinGraph} (h : IsIso H G) (v : Fin G.n) :
    ∃ v' : Fin H.n, IsIso (delVertex H v') (delVertex G v) := by
  rcases h with ⟨f, g, hfg, hgf, hadj⟩
  refine ⟨g v, ?_⟩
  have hf_ne : ∀ i : Fin (H.n - 1), f (skipIdx (g v) i) ≠ v := by
    intro i heq
    apply skipIdx_ne (g v) i
    calc skipIdx (g v) i = g (f (skipIdx (g v) i)) := (hfg _).symm
      _ = g v := congrArg g heq
  have hg_ne : ∀ j : Fin (G.n - 1), g (skipIdx v j) ≠ g v := by
    intro j heq
    apply skipIdx_ne v j
    calc skipIdx v j = f (g (skipIdx v j)) := (hgf _).symm
      _ = f (g v) := congrArg f heq
      _ = v := hgf v
  refine ⟨fun i => unskipIdx v (f (skipIdx (g v) i)) (hf_ne i),
          fun j => unskipIdx (g v) (g (skipIdx v j)) (hg_ne j), ?_, ?_, ?_⟩
  · intro i
    apply skipIdx_inj (g v)
    simp only
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx, hfg]
  · intro j
    apply skipIdx_inj v
    simp only
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx, hgf]
  · intro i j
    show H.adj (skipIdx (g v) i) (skipIdx (g v) j) =
         G.adj (skipIdx v (unskipIdx v (f (skipIdx (g v) i)) (hf_ne i)))
               (skipIdx v (unskipIdx v (f (skipIdx (g v) j)) (hf_ne j)))
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx]
    exact hadj _ _

private theorem delVertex_comm_iso (G : FinGraph) (u a : Fin G.n) (hua : u ≠ a) :
    IsIso (delVertex (delVertex G u) (unskipIdx u a (Ne.symm hua)))
          (delVertex (delVertex G a) (unskipIdx a u hua)) := by
  let a' : Fin (G.n - 1) := unskipIdx u a (Ne.symm hua)
  let u' : Fin (G.n - 1) := unskipIdx a u hua
  have h1 : ∀ i : Fin (G.n - 1 - 1), skipIdx u (skipIdx a' i) ≠ a := by
    intro i heq
    apply skipIdx_ne a' i
    apply skipIdx_inj u
    rw [skipIdx_unskipIdx]
    exact heq
  have h2 : ∀ i : Fin (G.n - 1 - 1), unskipIdx a (skipIdx u (skipIdx a' i)) (h1 i) ≠ u' := by
    intro i heq
    apply skipIdx_ne u (skipIdx a' i)
    have := congrArg (skipIdx a) heq
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
    exact this
  have h3 : ∀ j : Fin (G.n - 1 - 1), skipIdx a (skipIdx u' j) ≠ u := by
    intro j heq
    apply skipIdx_ne u' j
    apply skipIdx_inj a
    rw [skipIdx_unskipIdx]
    exact heq
  have h4 : ∀ j : Fin (G.n - 1 - 1), unskipIdx u (skipIdx a (skipIdx u' j)) (h3 j) ≠ a' := by
    intro j heq
    apply skipIdx_ne a (skipIdx u' j)
    have := congrArg (skipIdx u) heq
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
    exact this
  let f : Fin (G.n - 1 - 1) → Fin (G.n - 1 - 1) :=
    fun i => unskipIdx u' (unskipIdx a (skipIdx u (skipIdx a' i)) (h1 i)) (h2 i)
  let g : Fin (G.n - 1 - 1) → Fin (G.n - 1 - 1) :=
    fun j => unskipIdx a' (unskipIdx u (skipIdx a (skipIdx u' j)) (h3 j)) (h4 j)
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro (i : Fin (G.n - 1 - 1))
    apply skipIdx_inj a'
    apply skipIdx_inj u
    simp only [f, g]
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx]
  · intro (j : Fin (G.n - 1 - 1))
    apply skipIdx_inj u'
    apply skipIdx_inj a
    simp only [f, g]
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx]
  · intro (i : Fin (G.n - 1 - 1)) (j : Fin (G.n - 1 - 1))
    show G.adj (skipIdx u (skipIdx a' i)) (skipIdx u (skipIdx a' j)) =
         G.adj (skipIdx a (skipIdx u' (f i))) (skipIdx a (skipIdx u' (f j)))
    simp only [f]
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx]

private theorem delVertex_delEdge_same_iso (G : FinGraph) (u v a : Fin G.n)
    (ha : a = u ∨ a = v) :
    IsIso (delVertex (delEdge G u v) a) (delVertex G a) := by
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  show (if (skipIdx a i = u ∧ skipIdx a j = v) ∨ (skipIdx a i = v ∧ skipIdx a j = u)
        then false else G.adj (skipIdx a i) (skipIdx a j)) =
       G.adj (skipIdx a i) (skipIdx a j)
  have hne : ¬ ((skipIdx a i = u ∧ skipIdx a j = v) ∨ (skipIdx a i = v ∧ skipIdx a j = u)) := by
    intro h
    cases ha with
    | inl hau =>
      subst hau
      cases h with
      | inl h1 => exact skipIdx_ne a i h1.1
      | inr h2 => exact skipIdx_ne a j h2.2
    | inr hav =>
      subst hav
      cases h with
      | inl h1 => exact skipIdx_ne a j h1.2
      | inr h2 => exact skipIdx_ne a i h2.1
  simp [hne]

private theorem delVertex_delEdge_diff_iso (G : FinGraph) (u v a : Fin G.n)
    (hau : a ≠ u) (hav : a ≠ v) :
    IsIso (delVertex (delEdge G u v) a)
          (delEdge (delVertex G a) (unskipIdx a u (Ne.symm hau)) (unskipIdx a v (Ne.symm hav))) := by
  let u' : Fin (G.n - 1) := unskipIdx a u (Ne.symm hau)
  let v' : Fin (G.n - 1) := unskipIdx a v (Ne.symm hav)
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, ?_⟩
  intro (i : Fin (G.n - 1)) (j : Fin (G.n - 1))
  show (if (skipIdx a i = u ∧ skipIdx a j = v) ∨ (skipIdx a i = v ∧ skipIdx a j = u)
        then false else G.adj (skipIdx a i) (skipIdx a j)) =
       (if (i = u' ∧ j = v') ∨ (i = v' ∧ j = u')
        then false else G.adj (skipIdx a i) (skipIdx a j))
  have hiff :
      ((skipIdx a i = u ∧ skipIdx a j = v) ∨ (skipIdx a i = v ∧ skipIdx a j = u)) ↔
      ((i = u' ∧ j = v') ∨ (i = v' ∧ j = u')) := by
    constructor
    · intro h
      cases h with
      | inl h1 =>
        left
        exact ⟨by apply skipIdx_inj a; rw [skipIdx_unskipIdx]; exact h1.1,
               by apply skipIdx_inj a; rw [skipIdx_unskipIdx]; exact h1.2⟩
      | inr h2 =>
        right
        exact ⟨by apply skipIdx_inj a; rw [skipIdx_unskipIdx]; exact h2.1,
               by apply skipIdx_inj a; rw [skipIdx_unskipIdx]; exact h2.2⟩
    · intro h
      cases h with
      | inl h1 =>
        left
        exact ⟨by rw [h1.1, skipIdx_unskipIdx], by rw [h1.2, skipIdx_unskipIdx]⟩
      | inr h2 =>
        right
        exact ⟨by rw [h2.1, skipIdx_unskipIdx], by rw [h2.2, skipIdx_unskipIdx]⟩
  if hc : (skipIdx a i = u ∧ skipIdx a j = v) ∨ (skipIdx a i = v ∧ skipIdx a j = u) then
    have hc' := hiff.mp hc
    simp [hc, hc']
  else
    have hc' : ¬ ((i = u' ∧ j = v') ∨ (i = v' ∧ j = u')) := fun h => hc (hiff.mpr h)
    simp [hc, hc']

private theorem delVertex_contractEdge_endpoint_iso (G : FinGraph) (u v : Fin G.n) (huv : u ≠ v) :
    IsIso (delVertex (contractEdge G u v) (unskipIdx v u huv))
          (delVertex (delVertex G v) (unskipIdx v u huv)) := by
  let u' := unskipIdx v u huv
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  show (contractEdge G u v).adj (skipIdx u' i) (skipIdx u' j) =
       G.adj (skipIdx v (skipIdx u' i)) (skipIdx v (skipIdx u' j))
  unfold contractEdge
  simp only
  if hij : skipIdx u' i = skipIdx u' j then
    have heq : i = j := skipIdx_inj u' hij
    subst heq
    simp [G.irrefl]
  else
    have hxi : skipIdx v (skipIdx u' i) ≠ u := by
      intro h
      apply skipIdx_ne u' i
      apply skipIdx_inj v
      rw [skipIdx_unskipIdx]
      exact h
    have hyj : skipIdx v (skipIdx u' j) ≠ u := by
      intro h
      apply skipIdx_ne u' j
      apply skipIdx_inj v
      rw [skipIdx_unskipIdx]
      exact h
    simp [hij, hxi, hyj]

private theorem delVertex_contractEdge_diff_iso (G : FinGraph) (u v a : Fin G.n)
    (hau : a ≠ u) (hav : a ≠ v) :
    IsIso (delVertex (contractEdge G u v) (unskipIdx v a hav))
          (contractEdge (delVertex G a) (unskipIdx a u (Ne.symm hau)) (unskipIdx a v (Ne.symm hav))) := by
  let a' := unskipIdx v a hav
  let u' := unskipIdx a u (Ne.symm hau)
  let v' := unskipIdx a v (Ne.symm hav)
  have h1 : ∀ i : Fin (G.n - 1 - 1), skipIdx v (skipIdx a' i) ≠ a := by
    intro i heq
    apply skipIdx_ne a' i
    apply skipIdx_inj v
    rw [skipIdx_unskipIdx]
    exact heq
  have h2 : ∀ i : Fin (G.n - 1 - 1), unskipIdx a (skipIdx v (skipIdx a' i)) (h1 i) ≠ v' := by
    intro i heq
    apply skipIdx_ne v (skipIdx a' i)
    have := congrArg (skipIdx a) heq
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
    exact this
  have h3 : ∀ j : Fin (G.n - 1 - 1), skipIdx a (skipIdx v' j) ≠ v := by
    intro j heq
    apply skipIdx_ne v' j
    apply skipIdx_inj a
    rw [skipIdx_unskipIdx]
    exact heq
  have h4 : ∀ j : Fin (G.n - 1 - 1), unskipIdx v (skipIdx a (skipIdx v' j)) (h3 j) ≠ a' := by
    intro j heq
    apply skipIdx_ne a (skipIdx v' j)
    have := congrArg (skipIdx v) heq
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
    exact this
  let f : Fin (G.n - 1 - 1) → Fin (G.n - 1 - 1) :=
    fun i => unskipIdx v' (unskipIdx a (skipIdx v (skipIdx a' i)) (h1 i)) (h2 i)
  let g : Fin (G.n - 1 - 1) → Fin (G.n - 1 - 1) :=
    fun j => unskipIdx a' (unskipIdx v (skipIdx a (skipIdx v' j)) (h3 j)) (h4 j)
  have hfg : ∀ i, g (f i) = i := by
    intro i
    apply skipIdx_inj a'
    apply skipIdx_inj v
    simp only [f, g]
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx]
  have hgf : ∀ j, f (g j) = j := by
    intro j
    apply skipIdx_inj v'
    apply skipIdx_inj a
    simp only [f, g]
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx, skipIdx_unskipIdx]
  have hf_val : ∀ i, skipIdx a (skipIdx v' (f i)) = skipIdx v (skipIdx a' i) := by
    intro i
    simp only [f]
    rw [skipIdx_unskipIdx, skipIdx_unskipIdx]
  refine ⟨f, g, hfg, hgf, fun i j => ?_⟩
  show (contractEdge G u v).adj (skipIdx a' i) (skipIdx a' j) =
       (contractEdge (delVertex G a) u' v').adj (f i) (f j)
  unfold contractEdge delVertex
  simp only
  if hij : i = j then
    subst hij
    simp
  else
    have hsi : skipIdx a' i ≠ skipIdx a' j := fun h => hij (skipIdx_inj a' h)
    have hfi : f i ≠ f j := fun h => hij (by rw [← hfg i, ← hfg j, h])
    simp only [hsi, hfi, ↓reduceIte]
    have hxu_iff : skipIdx v (skipIdx a' i) = u ↔ skipIdx v' (f i) = u' := by
      constructor
      · intro h
        apply skipIdx_inj a
        rw [hf_val i, skipIdx_unskipIdx]
        exact h
      · intro h
        rw [← hf_val i, h, skipIdx_unskipIdx]
    have hyu_iff : skipIdx v (skipIdx a' j) = u ↔ skipIdx v' (f j) = u' := by
      constructor
      · intro h
        apply skipIdx_inj a
        rw [hf_val j, skipIdx_unskipIdx]
        exact h
      · intro h
        rw [← hf_val j, h, skipIdx_unskipIdx]
    if hxu : skipIdx v (skipIdx a' i) = u then
      have hxu' := hxu_iff.mp hxu
      simp only [hxu, hxu', ↓reduceIte, hf_val j, u', v', skipIdx_unskipIdx]
    else
      have hxu' : skipIdx v' (f i) ≠ u' := fun h => hxu (hxu_iff.mpr h)
      if hyu : skipIdx v (skipIdx a' j) = u then
        have hyu' := hyu_iff.mp hyu
        simp only [hxu, hxu', hyu, hyu', ↓reduceIte, hf_val i, u', v', skipIdx_unskipIdx]
      else
        have hyu' : skipIdx v' (f j) ≠ u' := fun h => hyu (hyu_iff.mpr h)
        simp only [hxu, hxu', hyu, hyu', ↓reduceIte, hf_val i, hf_val j]

private theorem apex_of_minor {H G : FinGraph} (h : IsMinor H G) (hG : IsApex G) : IsApex H := by
  induction h with
  | iso hiso =>
    cases hG with
    | inl hpl => exact Or.inl (planar_of_minor (IsMinor.iso hiso) hpl)
    | inr hex =>
      rcases hex with ⟨v, hv⟩
      rcases delVertex_iso hiso v with ⟨v', hv'⟩
      exact Or.inr ⟨v', planar_of_minor (IsMinor.iso hv') hv⟩
  | @delVertex G u =>
    cases hG with
    | inl hpl => exact Or.inl (planar_of_minor (IsMinor.delVertex u) hpl)
    | inr hex =>
      rcases hex with ⟨a, ha⟩
      if hua : u = a then
        subst hua
        exact Or.inl ha
      else
        refine Or.inr ⟨unskipIdx u a (Ne.symm hua), ?_⟩
        have hiso := delVertex_comm_iso G u a hua
        have hmin : IsMinor (delVertex (delVertex G u) (unskipIdx u a (Ne.symm hua))) (delVertex G a) :=
          IsMinor.trans (IsMinor.iso hiso) (IsMinor.delVertex (G := delVertex G a) (unskipIdx a u hua))
        exact planar_of_minor hmin ha
  | @delEdge G u v =>
    cases hG with
    | inl hpl => exact Or.inl (planar_of_minor (IsMinor.delEdge u v) hpl)
    | inr hex =>
      rcases hex with ⟨a, ha⟩
      refine Or.inr ⟨a, ?_⟩
      if hau : a = u then
        exact planar_of_minor (IsMinor.iso (delVertex_delEdge_same_iso G u v a (Or.inl hau))) ha
      else if hav : a = v then
        exact planar_of_minor (IsMinor.iso (delVertex_delEdge_same_iso G u v a (Or.inr hav))) ha
      else
        have hiso := delVertex_delEdge_diff_iso G u v a hau hav
        have hmin := IsMinor.trans (IsMinor.iso hiso)
          (IsMinor.delEdge (G := delVertex G a) (unskipIdx a u (Ne.symm hau)) (unskipIdx a v (Ne.symm hav)))
        exact planar_of_minor hmin ha
  | @contractEdge G u v huv =>
    cases hG with
    | inl hpl => exact Or.inl (planar_of_minor (IsMinor.contractEdge u v huv) hpl)
    | inr hex =>
      rcases hex with ⟨a, ha⟩
      have hne : u ≠ v := by
        intro heq; subst heq; rw [G.irrefl u] at huv; cases huv
      if hav : a = v then
        subst hav
        refine Or.inr ⟨unskipIdx a u hne, ?_⟩
        have hiso := delVertex_contractEdge_endpoint_iso G u a hne
        have hmin := IsMinor.trans (IsMinor.iso hiso)
          (IsMinor.delVertex (G := delVertex G a) (unskipIdx a u hne))
        exact planar_of_minor hmin ha
      else if hau : a = u then
        subst hau
        refine Or.inr ⟨unskipIdx v a hne, ?_⟩
        have hiso1 := delVertex_contractEdge_endpoint_iso G a v hne
        have hiso2 := delVertex_comm_iso G v a (Ne.symm hne)
        have hmin := IsMinor.trans (IsMinor.iso hiso1)
          (IsMinor.trans (IsMinor.iso hiso2)
            (IsMinor.delVertex (G := delVertex G a) (unskipIdx a v (Ne.symm hne))))
        exact planar_of_minor hmin ha
      else
        refine Or.inr ⟨unskipIdx v a hav, ?_⟩
        have hiso := delVertex_contractEdge_diff_iso G u v a hau hav
        have hadj' : (delVertex G a).adj (unskipIdx a u (Ne.symm hau)) (unskipIdx a v (Ne.symm hav)) = true := by
          show G.adj (skipIdx a (unskipIdx a u (Ne.symm hau))) (skipIdx a (unskipIdx a v (Ne.symm hav))) = true
          rw [skipIdx_unskipIdx, skipIdx_unskipIdx]
          exact huv
        have hmin := IsMinor.trans (IsMinor.iso hiso)
          (IsMinor.contractEdge (G := delVertex G a)
            (unskipIdx a u (Ne.symm hau)) (unskipIdx a v (Ne.symm hav)) hadj')
        exact planar_of_minor hmin ha
  | trans _ _ ih1 ih2 => exact ih1 (ih2 hG)

private theorem fin_bij_eq_card {n m : Nat} (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ j, f (g j) = j) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m' => exact absurd (g ⟨0, Nat.zero_lt_succ m'⟩).isLt (Nat.not_lt_zero _)
  | succ n' ih =>
    let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
    let j₀ : Fin m := f last
    have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
    have hf_ne : ∀ i : Fin n', f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ j₀ := by
      intro i heq
      have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n' + 1)) = last := by
        rw [← hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, heq, hfg last]
      have h2 := congrArg Fin.val h1
      simp only [last] at h2
      omega
    have hg_lt : ∀ j : Fin (m - 1), (g (skipIdx j₀ j)).val < n' := by
      intro j
      have hne : g (skipIdx j₀ j) ≠ last := by
        intro heq
        apply skipIdx_ne j₀ j
        rw [← hgf (skipIdx j₀ j), heq]
      have hval : (g (skipIdx j₀ j)).val ≠ n' := fun e => hne (Fin.ext e)
      have hlt := (g (skipIdx j₀ j)).isLt
      omega
    have hrec := ih
      (fun i => unskipIdx j₀ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hf_ne i))
      (fun j => ⟨(g (skipIdx j₀ j)).val, hg_lt j⟩)
      (fun i => by
        apply Fin.ext
        simp only [skipIdx_unskipIdx, hfg])
      (fun j => by
        apply skipIdx_inj j₀
        rw [skipIdx_unskipIdx]
        exact hgf (skipIdx j₀ j))
    omega

private theorem minor_le_card {H G : FinGraph} (h : IsMinor H G) : H.n ≤ G.n := by
  induction h with
  | iso hiso =>
    rcases hiso with ⟨f, g, hfg, hgf, _⟩
    exact Nat.le_of_eq (fin_bij_eq_card f g hfg hgf)
  | delVertex _ => exact Nat.sub_le _ _
  | delEdge _ _ => exact Nat.le_refl _
  | contractEdge _ _ _ => exact Nat.sub_le _ _
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2

private theorem skipIdx_zero {n : Nat} (i : Fin n) :
    skipIdx (0 : Fin (n + 1)) i = Fin.succ i := by
  apply Fin.ext
  unfold skipIdx
  simp [Fin.succ]

private theorem skipIdx_succ {n : Nat} (v : Fin n) (i : Fin n) :
    skipIdx (Fin.succ v) i =
      if h : i.val = 0 then (0 : Fin (n + 1))
      else Fin.succ (skipIdx v ⟨i.val - 1, by omega⟩) := by
  apply Fin.ext
  if h0 : i.val = 0 then
    unfold skipIdx
    simp [h0, Fin.succ]
  else
    unfold skipIdx
    simp only [h0, ↓reduceDIte, Fin.succ]
    if hlt : i.val - 1 < v.val then
      have hlt' : i.val < v.val + 1 := by omega
      simp [hlt, hlt']
      omega
    else
      have hlt' : ¬ (i.val < v.val + 1) := by omega
      simp [hlt, hlt']
      omega

private theorem countFin_split {n : Nat} (v : Fin n) (p : Fin n → Bool) :
    countFin n p = (if p v then 1 else 0) + countFin (n - 1) (fun i => p (skipIdx v i)) := by
  induction n with
  | zero => exact absurd v.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    unfold countFin
    cases hv : v.val with
    | zero =>
      have hv0 : v = (0 : Fin (k + 1)) := Fin.ext hv
      subst hv0
      rw [List.finRange_succ, List.filter_cons]
      have hmap : ((List.finRange k).map Fin.succ).filter p =
                  ((List.finRange k).filter (fun i => p (skipIdx (0 : Fin (k + 1)) i))).map Fin.succ := by
        rw [List.filter_map]
        congr 1
      cases hp : p (0 : Fin (k + 1))
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hmap, List.length_map]
        rfl
      · simp only [↓reduceIte]
        rw [hmap, List.length_cons, List.length_map]
        change ((List.finRange k).filter (fun i => p (skipIdx (0 : Fin (k + 1)) i))).length + 1 =
               1 + ((List.finRange k).filter (fun i => p (skipIdx (0 : Fin (k + 1)) i))).length
        omega
    | succ v' =>
      have hvlt : v' < k := by have := v.isLt; omega
      have hveq : v = Fin.succ ⟨v', hvlt⟩ := Fin.ext (by simp [Fin.succ, hv])
      subst hveq
      have hih := ih ⟨v', hvlt⟩ (fun i => p (Fin.succ i))
      unfold countFin at hih
      rw [List.finRange_succ, List.filter_cons]
      cases k with
      | zero => exact absurd hvlt (Nat.not_lt_zero _)
      | succ k' =>
        have hstep1 : ((List.finRange (k' + 1)).map Fin.succ).filter p =
                      ((List.finRange (k' + 1)).filter (fun i => p (Fin.succ i))).map Fin.succ := by
          rw [List.filter_map]; rfl
        have hstep2 : (List.finRange (k' + 1)).filter (fun i => p (skipIdx (Fin.succ ⟨v', hvlt⟩) i)) =
            (if p (0 : Fin (k' + 2)) then [(0 : Fin (k' + 1))] else []) ++
            ((List.finRange k').filter (fun (i : Fin k') => p (Fin.succ (skipIdx ⟨v', hvlt⟩ i)))).map Fin.succ := by
          rw [List.finRange_succ, List.filter_cons, List.filter_map]
          have h0 : skipIdx (Fin.succ ⟨v', hvlt⟩) (0 : Fin (k' + 1)) = (0 : Fin (k' + 2)) := by
            rw [skipIdx_succ]; simp
          have htail : (List.finRange k').filter ((fun i => p (skipIdx (Fin.succ ⟨v', hvlt⟩) i)) ∘ Fin.succ) =
                       (List.finRange k').filter (fun (i : Fin k') => p (Fin.succ (skipIdx ⟨v', hvlt⟩ i))) := by
            apply List.filter_congr
            intro i _
            simp only [Function.comp_apply]
            rw [skipIdx_succ]
            have hne : (Fin.succ i).val ≠ 0 := by simp [Fin.succ]
            simp only [hne, ↓reduceDIte]
            have heq : (⟨(Fin.succ i).val - 1, by simp [Fin.succ]⟩ : Fin k') = i := by
              apply Fin.ext; simp [Fin.succ]
            rw [heq]
          rw [h0, htail]
          cases p (0 : Fin (k' + 2)) <;> simp
        rw [hstep1]
        change (if p (0 : Fin (k' + 2)) = true then
                  (0 : Fin (k' + 2)) :: ((List.finRange (k' + 1)).filter (fun i => p (Fin.succ i))).map Fin.succ
                else ((List.finRange (k' + 1)).filter (fun i => p (Fin.succ i))).map Fin.succ).length =
               (if p (Fin.succ ⟨v', hvlt⟩) = true then 1 else 0) +
               ((List.finRange (k' + 1)).filter (fun i => p (skipIdx (Fin.succ ⟨v', hvlt⟩) i))).length
        rw [hstep2]
        change ((List.finRange (k' + 1)).filter (fun i => p (Fin.succ i))).length =
               (if p (Fin.succ ⟨v', hvlt⟩) = true then 1 else 0) +
               ((List.finRange k').filter (fun (i : Fin k') => p (Fin.succ (skipIdx ⟨v', hvlt⟩ i)))).length at hih
        cases hp0 : p (0 : Fin (k' + 2))
        · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_map]
          exact hih
        · simp only [↓reduceIte, List.length_cons, List.length_map, List.length_append,
                     List.length_nil]
          omega

private theorem countFin_bij {n m : Nat} (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ j, f (g j) = j)
    (p : Fin n → Bool) (q : Fin m → Bool) (hpq : ∀ i, p i = q (f i)) :
    countFin n p = countFin m q := by
  induction n generalizing m with
  | zero =>
    have hm : 0 = m := fin_bij_eq_card f g hfg hgf
    subst hm
    rfl
  | succ n' ih =>
    let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
    let j₀ : Fin m := f last
    have hf_ne : ∀ i : Fin n', f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ j₀ := by
      intro i heq
      have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n' + 1)) = last := by
        rw [← hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, heq, hfg last]
      have h2 := congrArg Fin.val h1
      simp only [last] at h2
      omega
    have hg_lt : ∀ j : Fin (m - 1), (g (skipIdx j₀ j)).val < n' := by
      intro j
      have hne : g (skipIdx j₀ j) ≠ last := by
        intro heq
        apply skipIdx_ne j₀ j
        rw [← hgf (skipIdx j₀ j), heq]
      have hval : (g (skipIdx j₀ j)).val ≠ n' := fun e => hne (Fin.ext e)
      have hlt := (g (skipIdx j₀ j)).isLt
      omega
    have hsplitL := countFin_split last p
    have hsplitR := countFin_split j₀ q
    have hskip_last : ∀ i : Fin n', skipIdx last i = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
      intro i
      apply Fin.ext
      unfold skipIdx
      have hlt : i.val < last.val := i.isLt
      simp [hlt]
    have hrec := ih
      (fun i => unskipIdx j₀ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hf_ne i))
      (fun j => ⟨(g (skipIdx j₀ j)).val, hg_lt j⟩)
      (fun i => by apply Fin.ext; simp only [skipIdx_unskipIdx, hfg])
      (fun j => by apply skipIdx_inj j₀; rw [skipIdx_unskipIdx]; exact hgf (skipIdx j₀ j))
      (fun i => p (skipIdx last i))
      (fun j => q (skipIdx j₀ j))
      (fun i => by rw [hskip_last i, skipIdx_unskipIdx]; exact hpq _)
    rw [hsplitL, hsplitR, hpq last]
    change (if q j₀ then 1 else 0) + countFin n' (fun i => p (skipIdx last i)) =
           (if q j₀ then 1 else 0) + countFin (m - 1) (fun j => q (skipIdx j₀ j))
    rw [hrec]

private def sumFin (n : Nat) (w : Fin n → Nat) : Nat :=
  ((List.finRange n).map w).sum

private theorem sumFin_split {n : Nat} (v : Fin n) (w : Fin n → Nat) :
    sumFin n w = w v + sumFin (n - 1) (fun i => w (skipIdx v i)) := by
  induction n with
  | zero => exact absurd v.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    unfold sumFin
    cases hv : v.val with
    | zero =>
      have hv0 : v = (0 : Fin (k + 1)) := Fin.ext hv
      subst hv0
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      congr 2
    | succ v' =>
      have hvlt : v' < k := by have := v.isLt; omega
      have hveq : v = Fin.succ ⟨v', hvlt⟩ := Fin.ext (by simp [Fin.succ, hv])
      subst hveq
      have hih := ih ⟨v', hvlt⟩ (fun i => w (Fin.succ i))
      unfold sumFin at hih
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      cases k with
      | zero => exact absurd hvlt (Nat.not_lt_zero _)
      | succ k' =>
        have hstep : (List.finRange (k' + 1)).map (fun i => w (skipIdx (Fin.succ ⟨v', hvlt⟩) i)) =
            w (0 : Fin (k' + 2)) ::
            (List.finRange k').map (fun (i : Fin k') => w (Fin.succ (skipIdx ⟨v', hvlt⟩ i))) := by
          rw [List.finRange_succ, List.map_cons, List.map_map]
          have h0 : skipIdx (Fin.succ ⟨v', hvlt⟩) (0 : Fin (k' + 1)) = (0 : Fin (k' + 2)) := by
            rw [skipIdx_succ]; simp
          rw [h0]
          congr 1
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          rw [skipIdx_succ]
          have hne : (Fin.succ i).val ≠ 0 := by simp [Fin.succ]
          simp only [hne, ↓reduceDIte]
          have heq : (⟨(Fin.succ i).val - 1, by simp [Fin.succ]⟩ : Fin k') = i := by
            apply Fin.ext; simp [Fin.succ]
          rw [heq]
        change w (0 : Fin (k' + 2)) + ((List.finRange (k' + 1)).map (w ∘ Fin.succ)).sum =
               w (Fin.succ ⟨v', hvlt⟩) + ((List.finRange (k' + 1)).map (fun i => w (skipIdx (Fin.succ ⟨v', hvlt⟩) i))).sum
        change ((List.finRange (k' + 1)).map (fun i => w (Fin.succ i))).sum =
               w (Fin.succ ⟨v', hvlt⟩) + ((List.finRange k').map (fun (i : Fin k') => w (Fin.succ (skipIdx ⟨v', hvlt⟩ i)))).sum at hih
        rw [hstep, List.sum_cons]
        have hcomp : (List.finRange (k' + 1)).map (w ∘ Fin.succ) =
                     (List.finRange (k' + 1)).map (fun i => w (Fin.succ i)) := rfl
        rw [hcomp, hih]
        omega

private theorem sumFin_bij {n m : Nat} (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ j, f (g j) = j)
    (w₁ : Fin n → Nat) (w₂ : Fin m → Nat) (hw : ∀ i, w₁ i = w₂ (f i)) :
    sumFin n w₁ = sumFin m w₂ := by
  induction n generalizing m with
  | zero =>
    have hm : 0 = m := fin_bij_eq_card f g hfg hgf
    subst hm
    rfl
  | succ n' ih =>
    let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
    let j₀ : Fin m := f last
    have hf_ne : ∀ i : Fin n', f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ j₀ := by
      intro i heq
      have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n' + 1)) = last := by
        rw [← hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, heq, hfg last]
      have h2 := congrArg Fin.val h1
      simp only [last] at h2
      omega
    have hg_lt : ∀ j : Fin (m - 1), (g (skipIdx j₀ j)).val < n' := by
      intro j
      have hne : g (skipIdx j₀ j) ≠ last := by
        intro heq
        apply skipIdx_ne j₀ j
        rw [← hgf (skipIdx j₀ j), heq]
      have hval : (g (skipIdx j₀ j)).val ≠ n' := fun e => hne (Fin.ext e)
      have hlt := (g (skipIdx j₀ j)).isLt
      omega
    have hsplitL := sumFin_split last w₁
    have hsplitR := sumFin_split j₀ w₂
    have hskip_last : ∀ i : Fin n', skipIdx last i = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
      intro i
      apply Fin.ext
      unfold skipIdx
      have hlt : i.val < last.val := i.isLt
      simp [hlt]
    have hrec := ih
      (fun i => unskipIdx j₀ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hf_ne i))
      (fun j => ⟨(g (skipIdx j₀ j)).val, hg_lt j⟩)
      (fun i => by apply Fin.ext; simp only [skipIdx_unskipIdx, hfg])
      (fun j => by apply skipIdx_inj j₀; rw [skipIdx_unskipIdx]; exact hgf (skipIdx j₀ j))
      (fun i => w₁ (skipIdx last i))
      (fun j => w₂ (skipIdx j₀ j))
      (fun i => by rw [hskip_last i, skipIdx_unskipIdx]; exact hw _)
    rw [hsplitL, hsplitR, hw last]
    change w₂ j₀ + sumFin n' (fun i => w₁ (skipIdx last i)) =
           w₂ j₀ + sumFin (m - 1) (fun j => w₂ (skipIdx j₀ j))
    rw [hrec]

private theorem iso_twiceEdgeCount {H G : FinGraph} (h : IsIso H G) :
    twiceEdgeCount H = twiceEdgeCount G := by
  rcases h with ⟨f, g, hfg, hgf, hadj⟩
  exact sumFin_bij f g hfg hgf
    (fun i => countFin H.n (fun j => H.adj i j))
    (fun i => countFin G.n (fun j => G.adj i j))
    (fun i => countFin_bij f g hfg hgf _ _ (fun j => hadj i j))

private theorem filter_length_le {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p a
    · cases hq : q a
      · exact ih
      · exact Nat.le_trans ih (Nat.le_succ _)
    · have hq : q a = true := hpq a hp
      rw [hq]
      exact Nat.succ_le_succ ih

private theorem map_sum_le {α : Type} (l : List α) (f g : α → Nat)
    (hfg : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (hfg a) ih

private theorem delEdge_twiceEdgeCount_le (G : FinGraph) (u v : Fin G.n) :
    twiceEdgeCount (delEdge G u v) ≤ twiceEdgeCount G := by
  unfold twiceEdgeCount
  apply map_sum_le
  intro (i : Fin G.n)
  unfold countFin
  apply filter_length_le
  intro (j : Fin G.n) h
  change (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else G.adj i j) = true at h
  split at h
  · cases h
  · exact h

private theorem minor_same_card_le_edges {H G : FinGraph} (h : IsMinor H G) (hn : H.n = G.n) :
    twiceEdgeCount H ≤ twiceEdgeCount G := by
  induction h with
  | iso hiso => exact Nat.le_of_eq (iso_twiceEdgeCount hiso)
  | @delVertex G v =>
    have hlt := v.isLt
    change G.n - 1 = G.n at hn
    omega
  | @delEdge G u v => exact delEdge_twiceEdgeCount_le G u v
  | @contractEdge G u v _ =>
    have hlt := u.isLt
    change G.n - 1 = G.n at hn
    omega
  | @trans A B C h1 h2 ih1 ih2 =>
    have hle1 := minor_le_card h1
    have hle2 := minor_le_card h2
    have heq1 : A.n = B.n := by omega
    have heq2 : B.n = C.n := by omega
    exact Nat.le_trans (ih1 heq1) (ih2 heq2)

private theorem planar_of_card_le_four (G : FinGraph) (hG : G.n ≤ 4) : IsPlanar G := by
  constructor
  · intro h5
    have hle := minor_le_card h5
    change 5 ≤ G.n at hle
    omega
  · intro h33
    have hle := minor_le_card h33
    change 6 ≤ G.n at hle
    omega

private theorem delVertex_completeGraph_iso (k : Nat) (v : Fin (k + 1)) :
    IsIso (completeGraph k) (delVertex (completeGraph (k + 1)) v) := by
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  show decide (i ≠ j) = decide (skipIdx v i ≠ skipIdx v j)
  simp only [decide_eq_decide]
  constructor
  · intro h heq; exact h (skipIdx_inj v heq)
  · intro h heq; exact h (congrArg (skipIdx v) heq)

private theorem k5_minus_edge_fewer_edges :
    ∀ u v : Fin 5, u ≠ v → twiceEdgeCount (delEdge (completeGraph 5) u v) < twiceEdgeCount (completeGraph 5) := by
  decide

private theorem k6_minor_minimal_non_apex : IsMinorMinimalNonApex (completeGraph 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hapex
    cases hapex with
    | inl hpl =>
      have hiso := delVertex_completeGraph_iso 5 (0 : Fin 6)
      have h5 : IsMinor (completeGraph 5) (completeGraph 6) :=
        IsMinor.trans (IsMinor.iso hiso) (IsMinor.delVertex (G := completeGraph 6) (0 : Fin 6))
      exact hpl.1 h5
    | inr hex =>
      rcases hex with ⟨v, hv⟩
      have hiso := delVertex_completeGraph_iso 5 v
      exact hv.1 (IsMinor.iso hiso)
  · intro v
    refine Or.inr ⟨⟨0, Nat.zero_lt_succ 4⟩, ?_⟩
    exact planar_of_card_le_four _ (Nat.le_refl 4)
  · intro (u : Fin 6) (v : Fin 6) huv
    have hne : u ≠ v := by
      intro heq; subst heq; simp [completeGraph] at huv
    let w : Fin 6 :=
      if u.val ≠ 0 ∧ v.val ≠ 0 then ⟨0, by omega⟩
      else if u.val ≠ 1 ∧ v.val ≠ 1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    have hwu : w ≠ u := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [w] at hval
      split at hval
      · next h0 => dsimp only at hval; omega
      · split at hval
        · next h1 => dsimp only at hval; omega
        · next h0 h1 =>
          dsimp only at hval
          have hne_val : u.val ≠ v.val := fun e => hne (Fin.ext e)
          omega
    have hwv : w ≠ v := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [w] at hval
      split at hval
      · next h0 => dsimp only at hval; omega
      · split at hval
        · next h1 => dsimp only at hval; omega
        · next h0 h1 =>
          dsimp only at hval
          have hne_val : u.val ≠ v.val := fun e => hne (Fin.ext e)
          omega
    refine Or.inr ⟨w, ?_⟩
    let u' : Fin 5 := unskipIdx w u (Ne.symm hwu)
    let v' : Fin 5 := unskipIdx w v (Ne.symm hwv)
    have huv' : u' ≠ v' := by
      intro heq
      apply hne
      have hskip := congrArg (skipIdx w) heq
      dsimp only [u', v'] at hskip
      rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at hskip
      exact hskip
    have hiso1 := delVertex_delEdge_diff_iso (completeGraph 6) u v w hwu hwv
    have hiso2 : IsIso (delEdge (delVertex (completeGraph 6) w) u' v')
                       (delEdge (completeGraph 5) u' v') := by
      refine ⟨id, id, fun _ => rfl, fun _ => rfl, ?_⟩
      intro (i : Fin 5) (j : Fin 5)
      show (if (i = u' ∧ j = v') ∨ (i = v' ∧ j = u') then false
            else decide (skipIdx w i ≠ skipIdx w j)) =
           (if (i = u' ∧ j = v') ∨ (i = v' ∧ j = u') then false
            else decide (i ≠ j))
      if hc : (i = u' ∧ j = v') ∨ (i = v' ∧ j = u') then
        simp [hc]
      else
        simp only [hc, ↓reduceIte, decide_eq_decide]
        constructor
        · intro h heq; exact h (congrArg (skipIdx w) heq)
        · intro h heq; exact h (skipIdx_inj w heq)
    have heq_edges : twiceEdgeCount (delVertex (delEdge (completeGraph 6) u v) w) =
                     twiceEdgeCount (delEdge (completeGraph 5) u' v') :=
      (iso_twiceEdgeCount hiso1).trans (iso_twiceEdgeCount hiso2)
    constructor
    · intro h5
      have hle := minor_same_card_le_edges h5 rfl
      rw [heq_edges] at hle
      have hlt := k5_minus_edge_fewer_edges u' v' huv'
      omega
    · intro h33
      have hle := minor_le_card h33
      change 6 ≤ 5 at hle
      omega
  · intro u v _
    refine Or.inr ⟨⟨0, Nat.zero_lt_succ 4⟩, ?_⟩
    exact planar_of_card_le_four _ (Nat.le_refl 4)

private theorem finRange_filter_skip {n : Nat} (w : Fin n) (S : Fin n → Bool) (hw : S w = false) :
    (List.finRange n).filter S =
    ((List.finRange (n - 1)).filter (fun i => S (skipIdx w i))).map (skipIdx w) := by
  induction n with
  | zero => exact absurd w.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    cases hvw : w.val with
    | zero =>
      have hw0 : w = (0 : Fin (k + 1)) := Fin.ext hvw
      subst hw0
      rw [List.finRange_succ, List.filter_cons, hw]
      simp only [List.filter_map]
      change ((List.finRange k).filter (S ∘ Fin.succ)).map Fin.succ =
             ((List.finRange k).filter (fun i => S (skipIdx (0 : Fin (k + 1)) i))).map (skipIdx (0 : Fin (k + 1)))
      have hcongr : (List.finRange k).filter (S ∘ Fin.succ) =
                    (List.finRange k).filter (fun i => S (skipIdx (0 : Fin (k + 1)) i)) := by
        apply List.filter_congr
        intro i _
        simp only [Function.comp_apply, skipIdx_zero]
      rw [hcongr]
      apply List.map_congr_left
      intro i _
      exact (skipIdx_zero i).symm
    | succ w' =>
      have hwlt : w' < k := by have := w.isLt; omega
      have hweq : w = Fin.succ ⟨w', hwlt⟩ := Fin.ext (by simp [Fin.succ, hvw])
      subst hweq
      have hih := ih ⟨w', hwlt⟩ (fun i => S (Fin.succ i)) hw
      cases k with
      | zero => exact absurd hwlt (Nat.not_lt_zero _)
      | succ k' =>
        rw [List.finRange_succ, List.filter_cons, List.filter_map]
        have hstepR :
            ((List.finRange (k' + 1)).filter (fun i => S (skipIdx (Fin.succ ⟨w', hwlt⟩) i))).map
              (skipIdx (Fin.succ ⟨w', hwlt⟩)) =
            (if S (0 : Fin (k' + 2)) then [(0 : Fin (k' + 2))] else []) ++
            (((List.finRange k').filter (fun (i : Fin k') => S (Fin.succ (skipIdx ⟨w', hwlt⟩ i)))).map
              (skipIdx ⟨w', hwlt⟩)).map Fin.succ := by
          rw [List.finRange_succ, List.filter_cons]
          have h0 : skipIdx (Fin.succ ⟨w', hwlt⟩) (0 : Fin (k' + 1)) = (0 : Fin (k' + 2)) := by
            rw [skipIdx_succ]; simp
          rw [h0]
          have htail :
              (((List.finRange k').map Fin.succ).filter (fun i => S (skipIdx (Fin.succ ⟨w', hwlt⟩) i))).map
                (skipIdx (Fin.succ ⟨w', hwlt⟩)) =
              (((List.finRange k').filter (fun (i : Fin k') => S (Fin.succ (skipIdx ⟨w', hwlt⟩ i)))).map
                (skipIdx ⟨w', hwlt⟩)).map Fin.succ := by
            rw [List.filter_map, List.map_map, List.map_map]
            have hf : (List.finRange k').filter ((fun i => S (skipIdx (Fin.succ ⟨w', hwlt⟩) i)) ∘ Fin.succ) =
                      (List.finRange k').filter (fun (i : Fin k') => S (Fin.succ (skipIdx ⟨w', hwlt⟩ i))) := by
              apply List.filter_congr
              intro i _
              simp only [Function.comp_apply]
              rw [skipIdx_succ]
              have hne : (Fin.succ i).val ≠ 0 := by simp [Fin.succ]
              simp only [hne, ↓reduceDIte]
              have heq : (⟨(Fin.succ i).val - 1, by simp [Fin.succ]⟩ : Fin k') = i := by
                apply Fin.ext; simp [Fin.succ]
              rw [heq]
            rw [hf]
            apply List.map_congr_left
            intro i _
            simp only [Function.comp_apply]
            rw [skipIdx_succ]
            have hne : (Fin.succ i).val ≠ 0 := by simp [Fin.succ]
            simp only [hne, ↓reduceDIte]
            have heq : (⟨(Fin.succ i).val - 1, by simp [Fin.succ]⟩ : Fin k') = i := by
              apply Fin.ext; simp [Fin.succ]
            rw [heq]
          cases hS0 : S (0 : Fin (k' + 2))
          · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact htail
          · simp only [↓reduceIte, List.map_cons, List.cons_append, List.nil_append, h0]
            exact congrArg (List.cons _) htail
        change (if S (0 : Fin (k' + 2)) = true then
                  (0 : Fin (k' + 2)) :: ((List.finRange (k' + 1)).filter (S ∘ Fin.succ)).map Fin.succ
                else ((List.finRange (k' + 1)).filter (S ∘ Fin.succ)).map Fin.succ) =
               ((List.finRange (k' + 1)).filter (fun i => S (skipIdx (Fin.succ ⟨w', hwlt⟩) i))).map
                 (skipIdx (Fin.succ ⟨w', hwlt⟩))
        change (List.finRange (k' + 1)).filter (fun i => S (Fin.succ i)) =
               ((List.finRange k').filter (fun (i : Fin k') => S (Fin.succ (skipIdx ⟨w', hwlt⟩ i)))).map
                 (skipIdx ⟨w', hwlt⟩) at hih
        rw [hstepR, ← hih]
        have hcomp : (List.finRange (k' + 1)).filter (S ∘ Fin.succ) =
                     (List.finRange (k' + 1)).filter (fun i => S (Fin.succ i)) := rfl
        rw [hcomp]
        cases S (0 : Fin (k' + 2)) <;> simp

private theorem inducedSubgraph_delVertex_iso (G : FinGraph) (S : Fin G.n → Bool)
    (w : Fin G.n) (hw : S w = false) :
    IsIso (inducedSubgraph G S) (inducedSubgraph (delVertex G w) (fun i => S (skipIdx w i))) := by
  have hlist := finRange_filter_skip w S hw
  have hlen : (inducedSubgraph G S).n = (inducedSubgraph (delVertex G w) (fun i => S (skipIdx w i))).n := by
    change ((List.finRange G.n).filter S).length =
           ((List.finRange (G.n - 1)).filter (fun i => S (skipIdx w i))).length
    rw [hlist, List.length_map]
  refine ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  show G.adj (((List.finRange G.n).filter S)[i.val]'i.isLt)
             (((List.finRange G.n).filter S)[j.val]'j.isLt) =
       G.adj (skipIdx w (((List.finRange (G.n - 1)).filter (fun k => S (skipIdx w k)))[i.val]'(Fin.cast hlen i).isLt))
             (skipIdx w (((List.finRange (G.n - 1)).filter (fun k => S (skipIdx w k)))[j.val]'(Fin.cast hlen j).isLt))
  have hget : ∀ (k : Fin (inducedSubgraph G S).n),
      ((List.finRange G.n).filter S)[k.val]'k.isLt =
      skipIdx w (((List.finRange (G.n - 1)).filter (fun m => S (skipIdx w m)))[k.val]'(Fin.cast hlen k).isLt) := by
    intro k
    have hk1 : ((List.finRange G.n).filter S)[k.val]'k.isLt =
               (((List.finRange (G.n - 1)).filter (fun m => S (skipIdx w m))).map (skipIdx w))[k.val]'(by rw [← hlist]; exact k.isLt) := by
      congr 1
    rw [hk1, List.getElem_map]
    rfl
  rw [hget i, hget j]

private theorem inducedSubgraph_all_true_iso (G : FinGraph) (S : Fin G.n → Bool)
    (hS : ∀ v, S v = true) : IsIso (inducedSubgraph G S) G := by
  have hlist : (List.finRange G.n).filter S = List.finRange G.n := by
    rw [List.filter_eq_self]
    intro v _; exact hS v
  have hlen : (inducedSubgraph G S).n = G.n := by
    change ((List.finRange G.n).filter S).length = G.n
    rw [hlist, List.length_finRange]
  refine ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  show G.adj (((List.finRange G.n).filter S)[i.val]'i.isLt)
             (((List.finRange G.n).filter S)[j.val]'j.isLt) =
       G.adj (Fin.cast hlen i) (Fin.cast hlen j)
  have hget : ∀ (k : Fin (inducedSubgraph G S).n),
      ((List.finRange G.n).filter S)[k.val]'k.isLt = Fin.cast hlen k := by
    intro k
    have hk : ((List.finRange G.n).filter S)[k.val]'k.isLt =
              (List.finRange G.n)[k.val]'(by rw [← hlist]; exact k.isLt) := by
      congr 1
    rw [hk, List.getElem_finRange]
    rfl
  rw [hget i, hget j]

private theorem inducedSubgraph_isMinor_aux (k : Nat) :
    ∀ (G : FinGraph) (S : Fin G.n → Bool),
      countFin G.n (fun v => !S v) = k → IsMinor (inducedSubgraph G S) G := by
  induction k with
  | zero =>
    intro G S h0
    have hS : ∀ v : Fin G.n, S v = true := by
      intro v
      cases hv : S v
      · have hmem : v ∈ (List.finRange G.n).filter (fun x => !S x) := by
          rw [List.mem_filter]
          exact ⟨List.mem_finRange v, by simp [hv]⟩
        have hpos : 0 < ((List.finRange G.n).filter (fun x => !S x)).length :=
          List.length_pos_of_mem hmem
        unfold countFin at h0
        omega
      · rfl
    exact IsMinor.iso (inducedSubgraph_all_true_iso G S hS)
  | succ k' ih =>
    intro G S hk
    unfold countFin at hk
    cases hfl : (List.finRange G.n).filter (fun v => !S v) with
    | nil => rw [hfl] at hk; simp at hk
    | cons w rest =>
      have hw_mem : w ∈ (List.finRange G.n).filter (fun v => !S v) := by
        rw [hfl]; exact List.mem_cons_self
      have hw_not : (!S w) = true := (List.mem_filter.mp hw_mem).2
      have hw : S w = false := by cases hSw : S w <;> simp [hSw] at hw_not ⊢
      have hsplit := countFin_split w (fun v => !S v)
      have hcnt : countFin (G.n - 1) (fun i => !S (skipIdx w i)) = k' := by
        unfold countFin at hsplit ⊢
        rw [hfl] at hsplit hk
        simp only [hw, Bool.not_false, ↓reduceIte, List.length_cons] at hsplit hk
        omega
      have hiso := inducedSubgraph_delVertex_iso G S w hw
      have hsub := ih (delVertex G w) (fun i => S (skipIdx w i)) hcnt
      exact IsMinor.trans (IsMinor.iso hiso) (IsMinor.trans hsub (IsMinor.delVertex w))

private theorem inducedSubgraph_isMinor (G : FinGraph) (S : Fin G.n → Bool) :
    IsMinor (inducedSubgraph G S) G :=
  inducedSubgraph_isMinor_aux (countFin G.n (fun v => !S v)) G S rfl

private theorem not_apex_of_disjoint_nonplanar (G : FinGraph) (S₁ S₂ : Fin G.n → Bool)
    (hdisj : ∀ v, ¬ (S₁ v = true ∧ S₂ v = true))
    (h₁ : ¬ IsPlanar (inducedSubgraph G S₁))
    (h₂ : ¬ IsPlanar (inducedSubgraph G S₂)) : ¬ IsApex G := by
  intro hapex
  cases hapex with
  | inl hpl =>
    exact h₁ (planar_of_minor (inducedSubgraph_isMinor G S₁) hpl)
  | inr hex =>
    rcases hex with ⟨v, hv⟩
    cases h1v : S₁ v
    · have hiso := inducedSubgraph_delVertex_iso G S₁ v h1v
      have hmin := IsMinor.trans (IsMinor.iso hiso) (inducedSubgraph_isMinor (delVertex G v) _)
      exact h₁ (planar_of_minor hmin hv)
    · have h2v : S₂ v = false := by
        cases h2v' : S₂ v
        · rfl
        · exact absurd ⟨h1v, h2v'⟩ (hdisj v)
      have hiso := inducedSubgraph_delVertex_iso G S₂ v h2v
      have hmin := IsMinor.trans (IsMinor.iso hiso) (inducedSubgraph_isMinor (delVertex G v) _)
      exact h₂ (planar_of_minor hmin hv)

private theorem finRange_append_split (a b : Nat) :
    List.finRange (a + b) =
    (List.finRange a).map (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) ++
    (List.finRange b).map (fun j => ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_finRange]
    if hia : i < a then
      rw [List.getElem_append_left (by simp [hia]), List.getElem_map, List.getElem_finRange]
      apply Fin.ext
      simp
    else
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      apply Fin.ext
      simp only [Fin.val_cast]
      omega

private theorem disjointUnion_left_iso (G₁ G₂ : FinGraph) :
    IsIso G₁ (inducedSubgraph (disjointUnion G₁ G₂) (fun i => decide (i.val < G₁.n))) := by
  let S : Fin (G₁.n + G₂.n) → Bool := fun i => decide (i.val < G₁.n)
  have hlist : (List.finRange (G₁.n + G₂.n)).filter S =
      (List.finRange G₁.n).map (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right G₁.n G₂.n)⟩) := by
    rw [finRange_append_split, List.filter_append]
    have h1 : ((List.finRange G₁.n).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right G₁.n G₂.n)⟩ : Fin (G₁.n + G₂.n)))).filter S =
              (List.finRange G₁.n).map (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right G₁.n G₂.n)⟩) := by
      rw [List.filter_eq_self]
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      simp [S, i.isLt]
    have h2 : ((List.finRange G₂.n).map (fun j => (⟨G₁.n + j.val, Nat.add_lt_add_left j.isLt G₁.n⟩ : Fin (G₁.n + G₂.n)))).filter S = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      simp [S]
    rw [h1, h2, List.append_nil]
  have hlen : G₁.n = (inducedSubgraph (disjointUnion G₁ G₂) S).n := by
    change G₁.n = ((List.finRange (G₁.n + G₂.n)).filter S).length
    rw [hlist, List.length_map, List.length_finRange]
  refine ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  show G₁.adj i j = (disjointUnion G₁ G₂).adj
    (((List.finRange (G₁.n + G₂.n)).filter S)[i.val]'(Fin.cast hlen i).isLt)
    (((List.finRange (G₁.n + G₂.n)).filter S)[j.val]'(Fin.cast hlen j).isLt)
  have hget : ∀ k : Fin G₁.n,
      ((List.finRange (G₁.n + G₂.n)).filter S)[k.val]'(Fin.cast hlen k).isLt =
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right G₁.n G₂.n)⟩ := by
    intro k
    have hk : ((List.finRange (G₁.n + G₂.n)).filter S)[k.val]'(Fin.cast hlen k).isLt =
              ((List.finRange G₁.n).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right G₁.n G₂.n)⟩ : Fin (G₁.n + G₂.n))))[k.val]'(by simp [k.isLt]) := by
      congr 1
    rw [hk, List.getElem_map, List.getElem_finRange]
    apply Fin.ext
    simp
  rw [hget i, hget j]
  unfold disjointUnion
  simp [i.isLt, j.isLt]

private theorem disjointUnion_right_iso (G₁ G₂ : FinGraph) :
    IsIso G₂ (inducedSubgraph (disjointUnion G₁ G₂) (fun i => decide (¬ i.val < G₁.n))) := by
  let S : Fin (G₁.n + G₂.n) → Bool := fun i => decide (¬ i.val < G₁.n)
  have hlist : (List.finRange (G₁.n + G₂.n)).filter S =
      (List.finRange G₂.n).map (fun j => ⟨G₁.n + j.val, Nat.add_lt_add_left j.isLt G₁.n⟩) := by
    rw [finRange_append_split, List.filter_append]
    have h1 : ((List.finRange G₁.n).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right G₁.n G₂.n)⟩ : Fin (G₁.n + G₂.n)))).filter S = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      simp [S, i.isLt]
    have h2 : ((List.finRange G₂.n).map (fun j => (⟨G₁.n + j.val, Nat.add_lt_add_left j.isLt G₁.n⟩ : Fin (G₁.n + G₂.n)))).filter S =
              (List.finRange G₂.n).map (fun j => ⟨G₁.n + j.val, Nat.add_lt_add_left j.isLt G₁.n⟩) := by
      rw [List.filter_eq_self]
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      simp [S]
    rw [h1, h2, List.nil_append]
  have hlen : G₂.n = (inducedSubgraph (disjointUnion G₁ G₂) S).n := by
    change G₂.n = ((List.finRange (G₁.n + G₂.n)).filter S).length
    rw [hlist, List.length_map, List.length_finRange]
  refine ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  show G₂.adj i j = (disjointUnion G₁ G₂).adj
    (((List.finRange (G₁.n + G₂.n)).filter S)[i.val]'(Fin.cast hlen i).isLt)
    (((List.finRange (G₁.n + G₂.n)).filter S)[j.val]'(Fin.cast hlen j).isLt)
  have hget : ∀ k : Fin G₂.n,
      ((List.finRange (G₁.n + G₂.n)).filter S)[k.val]'(Fin.cast hlen k).isLt =
      ⟨G₁.n + k.val, Nat.add_lt_add_left k.isLt G₁.n⟩ := by
    intro k
    have hk : ((List.finRange (G₁.n + G₂.n)).filter S)[k.val]'(Fin.cast hlen k).isLt =
              ((List.finRange G₂.n).map (fun j => (⟨G₁.n + j.val, Nat.add_lt_add_left j.isLt G₁.n⟩ : Fin (G₁.n + G₂.n))))[k.val]'(by simp [k.isLt]) := by
      congr 1
    rw [hk, List.getElem_map, List.getElem_finRange]
    apply Fin.ext
    simp
  rw [hget i, hget j]
  unfold disjointUnion
  have hi : ¬ (G₁.n + i.val < G₁.n) := by omega
  have hj : ¬ (G₁.n + j.val < G₁.n) := by omega
  simp only [hi, hj, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem disjointUnion_non_apex (G₁ G₂ : FinGraph)
    (h₁ : ¬ IsPlanar G₁) (h₂ : ¬ IsPlanar G₂) : ¬ IsApex (disjointUnion G₁ G₂) := by
  apply not_apex_of_disjoint_nonplanar (disjointUnion G₁ G₂)
    (fun i => decide (i.val < G₁.n)) (fun i => decide (¬ i.val < G₁.n))
  · intro v ⟨ha, hb⟩
    simp only [decide_eq_true_eq] at ha hb
    exact hb ha
  · intro hpl
    exact h₁ (planar_of_minor (IsMinor.iso (disjointUnion_left_iso G₁ G₂)) hpl)
  · intro hpl
    exact h₂ (planar_of_minor (IsMinor.iso (disjointUnion_right_iso G₁ G₂)) hpl)

private theorem sides_disjoint {n : Nat} (x y : Fin n) (sideA : Fin n → Bool) (hxy : x ≠ y) :
    ∀ v : Fin n, ¬ (side1MinusX x y sideA v = true ∧ side2MinusY x y sideA v = true) := by
  intro v ⟨h1, h2⟩
  unfold side1MinusX at h1
  unfold side2MinusY at h2
  simp only [decide_eq_true_eq] at h1 h2
  cases h1 with
  | inl hvy =>
    cases h2 with
    | inl hvx => exact hxy (hvx.symm.trans hvy)
    | inr h2' => exact h2'.1 hvy
  | inr h1' =>
    cases h2 with
    | inl hvx => exact h1'.1 hvx
    | inr h2' => rw [h1'.2] at h2'; cases h2'.2

private theorem inducedSubgraph_delEdge_outside_iso (G : FinGraph) (S : Fin G.n → Bool)
    (u v : Fin G.n) (hmiss : S u = false ∨ S v = false) :
    IsIso (inducedSubgraph G S) (inducedSubgraph (delEdge G u v) S) := by
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  let xi := ((List.finRange G.n).filter S)[i.val]'i.isLt
  let xj := ((List.finRange G.n).filter S)[j.val]'j.isLt
  show G.adj xi xj = (delEdge G u v).adj xi xj
  have hi_mem : xi ∈ (List.finRange G.n).filter S := List.getElem_mem _
  have hj_mem : xj ∈ (List.finRange G.n).filter S := List.getElem_mem _
  have hSi : S xi = true := (List.mem_filter.mp hi_mem).2
  have hSj : S xj = true := (List.mem_filter.mp hj_mem).2
  unfold delEdge
  simp only
  have hne : ¬ ((xi = u ∧ xj = v) ∨ (xi = v ∧ xj = u)) := by
    intro h
    cases hmiss with
    | inl hu =>
      cases h with
      | inl h1 => rw [h1.1, hu] at hSi; cases hSi
      | inr h2 => rw [h2.2, hu] at hSj; cases hSj
    | inr hv =>
      cases h with
      | inl h1 => rw [h1.2, hv] at hSj; cases hSj
      | inr h2 => rw [h2.1, hv] at hSi; cases hSi
  simp [hne]

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05940.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h hG => planar_of_minor h hG
  · exact fun _ _ h hG => apex_of_minor h hG
  · exact fun _ _ h => minor_le_card h
  · exact fun _ _ h hn => minor_same_card_le_edges h hn
  · exact k6_minor_minimal_non_apex
  · exact disjointUnion_non_apex
  · intro G x y sideA hsep h1 h2
    exact not_apex_of_disjoint_nonplanar G (side1MinusX x y sideA) (side2MinusY x y sideA)
      (sides_disjoint x y sideA hsep.1) h1 h2
  · intro G x y u sideA hmin hsep hux huy huA hadj ⟨h1, h2⟩
    have hapex' : IsApex (delEdge G x u) := hmin.2.2.1 x u hadj
    have hS1x : side1MinusX x y sideA x = false := by
      unfold side1MinusX
      simp [hsep.1]
    have hS2u : side2MinusY x y sideA u = false := by
      unfold side2MinusY
      simp [hux, huA]
    have h1' : ¬ IsPlanar (inducedSubgraph (delEdge G x u) (side1MinusX x y sideA)) := by
      intro hpl
      exact h1 (planar_of_minor (IsMinor.iso (inducedSubgraph_delEdge_outside_iso G _ x u (Or.inl hS1x))) hpl)
    have h2' : ¬ IsPlanar (inducedSubgraph (delEdge G x u) (side2MinusY x y sideA)) := by
      intro hpl
      exact h2 (planar_of_minor (IsMinor.iso (inducedSubgraph_delEdge_outside_iso G _ x u (Or.inr hS2u))) hpl)
    exact not_apex_of_disjoint_nonplanar (delEdge G x u)
      (side1MinusX x y sideA) (side2MinusY x y sideA)
      (sides_disjoint x y sideA hsep.1) h1' h2' hapex'
