import OMAStatements.S_mo_446884

namespace OMA.S_mo_446884

private theorem twistedK0_ext {X : SmallGroupoid} {A : AbGrp} {P : Twist X A}
    {s t : TwistedK0 X A P} (h : ∀ x, s.sec x = t.sec x) : s = t := by
  cases s
  cases t
  congr
  funext x
  exact h x

private def abAutSymm {A : AbGrp} (e : AbAut A) : AbAut A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_zero := by
    calc
      e.invFun A.zero = e.invFun (e.toFun A.zero) := by rw [e.map_zero]
      _ = A.zero := e.left_inv A.zero
  map_add a b := by
    calc
      e.invFun (A.add a b)
          = e.invFun (A.add (e.toFun (e.invFun a)) (e.toFun (e.invFun b))) := by
              rw [e.right_inv, e.right_inv]
      _ = e.invFun (e.toFun (A.add (e.invFun a) (e.invFun b))) := by
              rw [e.map_add]
      _ = A.add (e.invFun a) (e.invFun b) := e.left_inv _

private def twistIsoSymm {X : SmallGroupoid} {A : AbGrp} {P Q : Twist X A}
    (φ : TwistIso P Q) : TwistIso Q P where
  iso x := abAutSymm (φ.iso x)
  natural {x y} γ a := by
    show (φ.iso y).invFun ((Q.act γ).toFun a) = (P.act γ).toFun ((φ.iso x).invFun a)
    calc
      (φ.iso y).invFun ((Q.act γ).toFun a)
          = (φ.iso y).invFun ((Q.act γ).toFun ((φ.iso x).toFun ((φ.iso x).invFun a))) := by
              rw [(φ.iso x).right_inv]
      _ = (φ.iso y).invFun ((φ.iso y).toFun ((P.act γ).toFun ((φ.iso x).invFun a))) := by
              rw [φ.natural]
      _ = (P.act γ).toFun ((φ.iso x).invFun a) := (φ.iso y).left_inv _

private theorem part1_homotopy_invariance
    (X Y : SmallGroupoid) (A : AbGrp) (f g : GrpdMap X Y) (P : Twist Y A)
    (H : Homotopy f g) :
    let τ := homotopyTransport H P
    (transportK0 τ TwistedK0.zero = TwistedK0.zero) ∧
    (∀ s t, transportK0 τ (TwistedK0.add s t) =
            TwistedK0.add (transportK0 τ s) (transportK0 τ t)) ∧
    (∃ inv : TwistedK0 X A (pullbackTwist g P) → TwistedK0 X A (pullbackTwist f P),
      (∀ s, inv (transportK0 τ s) = s) ∧
      (∀ t, transportK0 τ (inv t) = t)) ∧
    (∀ s : TwistedK0 Y A P,
      transportK0 τ (pullbackK0 f P s) = pullbackK0 g P s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply twistedK0_ext
    intro x
    exact (P.act (H.path x)).map_zero
  · intro s t
    apply twistedK0_ext
    intro x
    exact (P.act (H.path x)).map_add (s.sec x) (t.sec x)
  · refine ⟨transportK0 (twistIsoSymm (homotopyTransport H P)), ?_, ?_⟩
    · intro s
      apply twistedK0_ext
      intro x
      exact (P.act (H.path x)).left_inv (s.sec x)
    · intro t
      apply twistedK0_ext
      intro x
      exact (P.act (H.path x)).right_inv (t.sec x)
  · intro s
    apply twistedK0_ext
    intro x
    exact s.flat (H.path x)

private theorem part2a_functoriality
    (X Y : SmallGroupoid) (A : AbGrp) (f g h : GrpdMap X Y) (P : Twist Y A)
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) :
    (∀ s, transportK0 (homotopyTransport (Homotopy.refl f) P) s = s) ∧
    (∀ s, transportK0 (homotopyTransport (Homotopy.trans H₁ H₂) P) s =
          transportK0 (homotopyTransport H₂ P)
            (transportK0 (homotopyTransport H₁ P) s)) := by
  refine ⟨?_, ?_⟩
  · intro s
    apply twistedK0_ext
    intro x
    exact P.act_id (f.obj x) (s.sec x)
  · intro s
    apply twistedK0_ext
    intro x
    exact P.act_comp (H₂.path x) (H₁.path x) (s.sec x)

private theorem part2b_monodromy
    (X Y : SmallGroupoid) (A : AbGrp) (f g : GrpdMap X Y) (P : Twist Y A)
    (H₁ H₂ : Homotopy f g) :
    (∀ s : TwistedK0 Y A P,
      transportK0 (homotopyTransport H₁ P) (pullbackK0 f P s) =
      transportK0 (homotopyTransport H₂ P) (pullbackK0 f P s)) ∧
    ((∀ s, transportK0 (homotopyTransport H₁ P) s =
           transportK0 (homotopyTransport H₂ P) s) ↔
     (∀ (s : TwistedK0 X A (pullbackTwist f P)) (x : X.Obj),
       (P.act (Y.comp (Y.inv (H₂.path x)) (H₁.path x))).toFun (s.sec x) =
       s.sec x)) := by
  refine ⟨?_, ?_⟩
  · intro s
    have h₁ := (part1_homotopy_invariance X Y A f g P H₁).2.2.2 s
    have h₂ := (part1_homotopy_invariance X Y A f g P H₂).2.2.2 s
    exact h₁.trans h₂.symm
  · constructor
    · intro h s x
      have hx : (P.act (H₁.path x)).toFun (s.sec x) =
                (P.act (H₂.path x)).toFun (s.sec x) :=
        congrArg (fun t => t.sec x) (h s)
      calc
        (P.act (Y.comp (Y.inv (H₂.path x)) (H₁.path x))).toFun (s.sec x)
            = (P.act (Y.inv (H₂.path x))).toFun ((P.act (H₁.path x)).toFun (s.sec x)) :=
                P.act_comp _ _ _
        _ = (P.act (Y.inv (H₂.path x))).toFun ((P.act (H₂.path x)).toFun (s.sec x)) := by
                rw [hx]
        _ = (P.act (Y.comp (Y.inv (H₂.path x)) (H₂.path x))).toFun (s.sec x) :=
                (P.act_comp _ _ _).symm
        _ = (P.act (Y.id (f.obj x))).toFun (s.sec x) := by rw [Y.inv_comp]
        _ = s.sec x := P.act_id _ _
    · intro h s
      apply twistedK0_ext
      intro x
      calc
        (P.act (H₁.path x)).toFun (s.sec x)
            = (P.act (Y.comp (Y.id (g.obj x)) (H₁.path x))).toFun (s.sec x) := by
                rw [Y.id_comp]
        _ = (P.act (Y.comp (Y.comp (H₂.path x) (Y.inv (H₂.path x))) (H₁.path x))).toFun (s.sec x) := by
                rw [Y.comp_inv]
        _ = (P.act (Y.comp (H₂.path x) (Y.comp (Y.inv (H₂.path x)) (H₁.path x)))).toFun (s.sec x) := by
                rw [Y.comp_assoc]
        _ = (P.act (H₂.path x)).toFun
              ((P.act (Y.comp (Y.inv (H₂.path x)) (H₁.path x))).toFun (s.sec x)) :=
                P.act_comp _ _ _
        _ = (P.act (H₂.path x)).toFun (s.sec x) := by rw [h s x]

private theorem int_eq_zero_of_neg_eq {a : Int} (h : -a = a) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have : Int.negSucc k = Int.ofNat (k + 1) := h
      exact nomatch this
  | negSucc k =>
    have : Int.ofNat (k + 1) = Int.negSucc k := h
    exact nomatch this

private theorem part3_no_canonical_iso :
    (∃ H₀ H₁ : Homotopy basepointMap basepointMap,
      ∃ s : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist),
        transportK0 (homotopyTransport H₀ mobiusTwist) s ≠
        transportK0 (homotopyTransport H₁ mobiusTwist) s) ∧
    (¬ ∃ ψ : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist) →
             TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist),
       ∀ H : Homotopy basepointMap basepointMap,
       ∀ s, ψ s = transportK0 (homotopyTransport H mobiusTwist) s) ∧
    (∀ s : TwistedK0 circleGrpd intAbGrp mobiusTwist, s.sec () = 0) := by
  let H₀ : Homotopy basepointMap basepointMap := Homotopy.refl basepointMap
  let H₁ : Homotopy basepointMap basepointMap :=
    { path := fun _ => (1 : Int)
      natural := fun _ => rfl }
  let s₁ : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist) :=
    { sec := fun _ => (1 : Int)
      flat := fun _ => rfl }
  have hneq : transportK0 (homotopyTransport H₀ mobiusTwist) s₁ ≠
              transportK0 (homotopyTransport H₁ mobiusTwist) s₁ := by
    intro heq
    have hval : (1 : Int) = -1 := congrArg (fun t => t.sec ()) heq
    exact absurd hval (by decide)
  refine ⟨⟨H₀, H₁, s₁, hneq⟩, ?_, ?_⟩
  · rintro ⟨ψ, hψ⟩
    exact hneq ((hψ H₀ s₁).symm.trans (hψ H₁ s₁))
  · intro s
    have hflat : -(s.sec ()) = s.sec () := s.flat (1 : Int)
    exact int_eq_zero_of_neg_eq hflat

private theorem part4_canonical_cases
    (X Y : SmallGroupoid) (A : AbGrp) (f g : GrpdMap X Y) (P : Twist Y A)
    (H₁ H₂ : Homotopy f g)
    (hc : SimplyConnected Y ∨ Nonempty (TwistIso P (constantTwist Y A))) :
    ∀ s, transportK0 (homotopyTransport H₁ P) s =
         transportK0 (homotopyTransport H₂ P) s := by
  intro s
  apply twistedK0_ext
  intro x
  cases hc with
  | inl hsc =>
    change (P.act (H₁.path x)).toFun (s.sec x) = (P.act (H₂.path x)).toFun (s.sec x)
    have hp : H₁.path x = H₂.path x := hsc (H₁.path x) (H₂.path x)
    rw [hp]
  | inr hφ =>
    cases hφ with
    | intro φ =>
    have h1 : (φ.iso (g.obj x)).toFun ((P.act (H₁.path x)).toFun (s.sec x)) =
              (φ.iso (f.obj x)).toFun (s.sec x) := φ.natural (H₁.path x) (s.sec x)
    have h2 : (φ.iso (g.obj x)).toFun ((P.act (H₂.path x)).toFun (s.sec x)) =
              (φ.iso (f.obj x)).toFun (s.sec x) := φ.natural (H₂.path x) (s.sec x)
    calc
      (P.act (H₁.path x)).toFun (s.sec x)
          = (φ.iso (g.obj x)).invFun
              ((φ.iso (g.obj x)).toFun ((P.act (H₁.path x)).toFun (s.sec x))) :=
              ((φ.iso (g.obj x)).left_inv _).symm
      _ = (φ.iso (g.obj x)).invFun
              ((φ.iso (g.obj x)).toFun ((P.act (H₂.path x)).toFun (s.sec x))) := by
              rw [h1, ← h2]
      _ = (P.act (H₂.path x)).toFun (s.sec x) := (φ.iso (g.obj x)).left_inv _

end OMA.S_mo_446884

theorem OMA.solution : type_of% @OMA.S_mo_446884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_446884.part1_homotopy_invariance
  · exact OMA.S_mo_446884.part2a_functoriality
  · exact OMA.S_mo_446884.part2b_monodromy
  · exact OMA.S_mo_446884.part3_no_canonical_iso
  · exact OMA.S_mo_446884.part4_canonical_cases
