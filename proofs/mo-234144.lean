import OMAStatements.S_mo_234144

open OMA.S_mo_234144

private def ThreadAt (T : Tower) (n : Nat) :=
  {x : ∀ r, (T.stage r).obj n // ∀ r, (T.down r).fn n (x (r + 1)) = x r}

private def towerLimit (T : Tower) : SSet where
  obj := ThreadAt T
  res := fun {m n} f x =>
    ⟨fun r => (T.stage r).res f (x.val r), fun r =>
      ((T.down r).nat f (x.val (r + 1))).trans
        (congrArg ((T.stage r).res f) (x.property r))⟩
  rid := by
    intro n x
    apply Subtype.ext
    funext r
    exact (T.stage r).rid n (x.val r)
  comp := by
    intro l m n g f x
    apply Subtype.ext
    funext r
    exact (T.stage r).comp g f (x.val r)

private def projection (T : Tower) (r : Nat) : SMap (towerLimit T) (T.stage r) where
  fn := fun _ x => x.val r
  nat := fun _ _ => rfl

private theorem cone_limit (T : Tower) : LimitCone T (towerLimit T) (projection T) := by
  refine ⟨fun _ x => x.property, ?_, ?_⟩
  · intro n x hx
    exact ⟨⟨x, hx⟩, fun r => rfl⟩
  · intro n x y h
    exact Subtype.ext (funext h)

private def sendHorn {X Y : SSet} {n : Nat} {k : Fin (n + 1)}
    (g : SMap X Y) (a : Horn X n k) : Horn Y n k where
  face := fun {m} f h => g.fn m (a.face f h)
  nat := fun f u h hu =>
    (congrArg (g.fn _) (a.nat f u h hu)).trans (g.nat u (a.face f h))

-- Degree zero starts the lift. Each new degree must lift the previous choice.
private theorem reedy_lift (A : Nat → Type) (R : ∀ r, A (r+1) → A r → Prop)
    (start : Nonempty (A 0)) (step : ∀ r x, ∃ y, R r y x) :
    ∃ x : ∀ r, A r, ∀ r, R r (x (r+1)) (x r) := by
  let x : ∀ r, A r := Nat.rec (motive := A) (Classical.choice start)
    (fun r v => Classical.choose (step r v))
  exact ⟨x, fun r => Classical.choose_spec (step r (x r))⟩

theorem OMA.solution : type_of% @OMA.S_mo_234144.main := by
  intro T
  refine ⟨⟨towerLimit T, projection T, cone_limit T⟩, ?_⟩
  intro base fibr L π cone n hn k a
  let b := fun r => sendHorn (π r) a
  let A := fun r => {x : (T.stage r).obj n // Fills (b r) x}
  let R := fun (r : Nat) (y : A (r+1)) (x : A r) => (T.down r).fn n y.val = x.val
  obtain ⟨x0, h0⟩ := base n hn k (b 0)
  have step : ∀ r (x : A r), ∃ y : A (r+1), R r y x := by
    intro r x
    have comm : ∀ m (f : SimplexMap m n) (h : InHorn k f),
        (T.stage r).res f x.val = (T.down r).fn m ((b (r+1)).face f h) := by
      intro m f h
      exact (x.property m f h).trans (cone.1 m (a.face f h) r).symm
    obtain ⟨y, hy, lift⟩ := fibr r n hn k (b (r+1)) x.val comm
    exact ⟨⟨y, hy⟩, lift⟩
  obtain ⟨xs, hxs⟩ := reedy_lift A R ⟨⟨x0, h0⟩⟩ step
  obtain ⟨y, hy⟩ := cone.2.1 n (fun r => (xs r).val) hxs
  refine ⟨y, ?_⟩
  intro m f h
  apply cone.2.2
  intro r
  rw [(π r).nat, hy r]
  exact (xs r).property m f h
