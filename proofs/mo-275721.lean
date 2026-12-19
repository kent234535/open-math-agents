import OMAStatements.S_mo_275721

open OMA.S_mo_275721

private theorem agree (D : ChartData) (ht : FrameTest D)
    (i j : D.I) (V : D.O) (hi : D.sub V (D.chart i)) (hj : D.sub V (D.chart j)) :
    ∀ x : D.E V, D.eval i hi x = D.eval j hj x := by
  apply D.spans i V hi (fun x => D.eval i hi x = D.eval j hj x)
  · rw [D.evalZero, D.evalZero]
  · intro b
    have test : D.eval i (D.left (D.chart i) j) (D.pull (D.left (D.chart i) j) (D.frame i b)) =
        D.eval j (D.right (D.chart i) j) (D.pull (D.left (D.chart i) j) (D.frame i b)) := ht i j b
    have h := congrArg (D.res (D.both hi hj)) test
    rw [D.natural, D.natural, D.pullComp] at h
    exact h
  · intro x y hx hy
    rw [D.evalAdd, D.evalAdd, hx, hy]
  · intro a x hx
    rw [D.evalSmul, D.evalSmul, hx]

private def Values (D : ChartData) (V : D.O) (x : D.E V) (a : D.R V) : Prop :=
  ∀ i W (h : D.sub W V) (k : D.sub W (D.chart i)),
    D.res h a = D.eval i k (D.pull h x)

private theorem assemble (D : ChartData) (ht : FrameTest D) (V : D.O) (x : D.E V) :
    ∃ a, Values D V x a := by
  let f := fun i => D.eval i (D.right V i) (D.pull (D.left V i) x)
  have compat : ∀ i j W (hi : D.sub W (D.cut V i)) (hj : D.sub W (D.cut V j)),
      D.res hi (f i) = D.res hj (f j) := by
    intro i j W hi hj
    dsimp only [f]
    rw [D.natural, D.natural, D.pullComp, D.pullComp]
    exact agree D ht i j W _ _ _
  obtain ⟨a, ha⟩ := D.glue V f compat
  refine ⟨a, ?_⟩
  intro i W h k
  have he := congrArg (D.res (D.both h k)) (ha i)
  dsimp only [f] at he
  rw [D.resComp, D.natural, D.pullComp] at he
  exact he

private theorem descend (D : ChartData) (ht : FrameTest D) :
    ∃ f, ExtendsEval D f ∧ ∀ g, ExtendsEval D g → g = f := by
  let f := fun V x => Classical.choose (assemble D ht V x)
  have hf : ∀ V x, Values D V x (f V x) := fun V x => Classical.choose_spec (assemble D ht V x)
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i V h x
    have he := hf V x i V (D.refl V) h
    rw [D.resId, D.pullId] at he
    exact he
  · intro W V h x
    apply D.separated
    intro i
    rw [D.resComp, hf V x i _ _ (D.right W i), hf W _ i _ _ (D.right W i), D.pullComp]
  · intro V x y
    apply D.separated
    intro i
    rw [D.resPlus, hf V _ i _ _ (D.right V i), hf V x i _ _ (D.right V i),
      hf V y i _ _ (D.right V i), D.pullAdd, D.evalAdd]
  · intro V a x
    apply D.separated
    intro i
    rw [D.resMul, hf V _ i _ _ (D.right V i), hf V x i _ _ (D.right V i),
      D.pullSmul, D.evalSmul]
  · intro g hg
    funext V x
    apply D.separated
    intro i
    rw [hg.2.1, hg.1 i _ (D.right V i), hf V x i _ _ (D.right V i)]

theorem OMA.solution : type_of% @OMA.S_mo_275721.main := by
  intro D
  refine ⟨⟨descend D, ?_⟩, ?_⟩
  · rintro ⟨f, hf, _⟩ i j b
    exact (hf.1 i _ (D.left (D.chart i) j) _).symm.trans
      (hf.1 j _ (D.right (D.chart i) j) _)
  · intro hu f hf V a i
    obtain ⟨x, hx⟩ := hu i (D.cut V i) (D.right V i)
    refine ⟨D.smul (D.res (D.left V i) a) x, ?_⟩
    rw [hf.2.2.2, hf.1 i _ (D.right V i), hx, D.mulOne]
