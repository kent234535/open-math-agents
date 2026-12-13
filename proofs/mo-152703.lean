import OMAStatements.S_mo_152703

namespace OMA.S_mo_152703

private theorem cf_weaken {Atom : Type} {ι : Type} {Idx : ι → Type}
    {Γ Δ Γ' Δ' : Form Atom Idx → Prop}
    (hL : ∀ X, Γ X → Γ' X) (hR : ∀ X, Δ X → Δ' X)
    (d : CFProof Atom Idx Γ Δ) : CFProof Atom Idx Γ' Δ' := by
  induction d generalizing Γ' Δ' with
  | ax p hΓ hΔ =>
    exact .ax p (hL _ hΓ) (hR _ hΔ)
  | negL A hΓ _ ih =>
    refine .negL A (hL _ hΓ) (ih hL ?_)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (hR _ hX)
  | negR A hΔ _ ih =>
    refine .negR A (hR _ hΔ) (ih ?_ hR)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (hL _ hX)
  | conjL i f k hΓ _ ih =>
    refine .conjL i f k (hL _ hΓ) (ih ?_ hR)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (hL _ hX)
  | conjR i f hΔ _ ih =>
    refine .conjR i f (hR _ hΔ) (fun k => ih k hL ?_)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (hR _ hX)
  | disjL i f hΓ _ ih =>
    refine .disjL i f (hL _ hΓ) (fun k => ih k ?_ hR)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (hL _ hX)
  | disjR i f k hΔ _ ih =>
    refine .disjR i f k (hR _ hΔ) (ih hL ?_)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (hR _ hX)

private theorem cf_inv_negL_aux {Atom : Type} {ι : Type} {Idx : ι → Type}
    {A : Form Atom Idx} {Γ' Δ : Form Atom Idx → Prop}
    (d : CFProof Atom Idx Γ' Δ) :
    ∀ {Γ : Form Atom Idx → Prop},
      (∀ X, Γ' X → X = .neg A ∨ Γ X) →
      CFProof Atom Idx Γ (seqInsert A Δ) := by
  induction d with
  | ax p hΓ hΔ =>
    intro Γ hSub
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · exact .ax p hP (Or.inr hΔ)
  | negL B hΓ _ ih =>
    intro Γ hSub
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
      have h1 := ih hSub
      refine cf_weaken (fun _ h => h) ?_ h1
      intro X hX
      rcases hX with rfl | rfl | hX
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hX
    · refine .negL B hP ?_
      have h1 := ih hSub
      refine cf_weaken (fun _ h => h) ?_ h1
      intro X hX
      rcases hX with rfl | rfl | hX
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX)
  | negR B hΔ _ ih =>
    intro Γ hSub
    refine .negR B (Or.inr hΔ) (ih ?_)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inr (Or.inl rfl)
    · rcases hSub _ hX with rfl | hX'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX')
  | conjL i f k hΓ _ ih =>
    intro Γ hSub
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .conjL i f k hP (ih ?_)
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | conjR i f hΔ _ ih =>
    intro Γ hSub
    refine .conjR i f (Or.inr hΔ) (fun k => ?_)
    refine cf_weaken (fun _ h => h) ?_ (ih k hSub)
    intro X hX
    rcases hX with rfl | rfl | hX
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | disjL i f hΓ _ ih =>
    intro Γ hSub
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .disjL i f hP (fun k => ih k ?_)
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | disjR i f k hΔ _ ih =>
    intro Γ hSub
    refine .disjR i f k (Or.inr hΔ) ?_
    refine cf_weaken (fun _ h => h) ?_ (ih hSub)
    intro X hX
    rcases hX with rfl | rfl | hX
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)

private theorem cf_inv_negR_aux {Atom : Type} {ι : Type} {Idx : ι → Type}
    {A : Form Atom Idx} {Γ Δ' : Form Atom Idx → Prop}
    (d : CFProof Atom Idx Γ Δ') :
    ∀ {Δ : Form Atom Idx → Prop},
      (∀ X, Δ' X → X = .neg A ∨ Δ X) →
      CFProof Atom Idx (seqInsert A Γ) Δ := by
  induction d with
  | ax p hΓ hΔ =>
    intro Δ hSub
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · exact .ax p (Or.inr hΓ) hP
  | negL B hΓ _ ih =>
    intro Δ hSub
    refine .negL B (Or.inr hΓ) (ih ?_)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inr (Or.inl rfl)
    · rcases hSub _ hX with rfl | hX'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX')
  | negR B hΔ _ ih =>
    intro Δ hSub
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
      have h1 := ih hSub
      refine cf_weaken ?_ (fun _ h => h) h1
      intro X hX
      rcases hX with rfl | rfl | hX
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hX
    · refine .negR B hP ?_
      have h1 := ih hSub
      refine cf_weaken ?_ (fun _ h => h) h1
      intro X hX
      rcases hX with rfl | rfl | hX
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX)
  | conjL i f k hΓ _ ih =>
    intro Δ hSub
    refine .conjL i f k (Or.inr hΓ) ?_
    refine cf_weaken ?_ (fun _ h => h) (ih hSub)
    intro X hX
    rcases hX with rfl | rfl | hX
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | conjR i f hΔ _ ih =>
    intro Δ hSub
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · refine .conjR i f hP (fun k => ih k ?_)
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | disjL i f hΓ _ ih =>
    intro Δ hSub
    refine .disjL i f (Or.inr hΓ) (fun k => ?_)
    refine cf_weaken ?_ (fun _ h => h) (ih k hSub)
    intro X hX
    rcases hX with rfl | rfl | hX
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | disjR i f k hΔ _ ih =>
    intro Δ hSub
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · refine .disjR i f k hP (ih ?_)
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')

private theorem cf_inv_conjR_aux {Atom : Type} {ι : Type} {Idx : ι → Type}
    {i : ι} {f : Idx i → Form Atom Idx} {Γ Δ' : Form Atom Idx → Prop}
    (d : CFProof Atom Idx Γ Δ') :
    ∀ {Δ : Form Atom Idx → Prop},
      (∀ X, Δ' X → X = .conj i f ∨ Δ X) →
      ∀ k : Idx i, CFProof Atom Idx Γ (seqInsert (f k) Δ) := by
  induction d with
  | ax p hΓ hΔ =>
    intro Δ hSub k
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · exact .ax p hΓ (Or.inr hP)
  | negL B hΓ _ ih =>
    intro Δ hSub k
    refine .negL B hΓ ?_
    have h1 := ih (Δ := seqInsert B Δ) ?_ k
    · refine cf_weaken (fun _ h => h) ?_ h1
      intro X hX
      rcases hX with rfl | rfl | hX
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX)
    · intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | negR B hΔ _ ih =>
    intro Δ hSub k
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · exact .negR B (Or.inr hP) (ih hSub k)
  | conjL j g m hΓ _ ih =>
    intro Δ hSub k
    exact .conjL j g m hΓ (ih hSub k)
  | conjR j g hΔ _ ih =>
    intro Δ hSub k
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
      have h1 := ih k (Δ := seqInsert (f k) Δ) ?_ k
      · refine cf_weaken (fun _ h => h) ?_ h1
        intro X hX
        rcases hX with rfl | rfl | hX
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr hX
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
    · refine .conjR j g (Or.inr hP) (fun m => ?_)
      have h1 := ih m (Δ := seqInsert (g m) Δ) ?_ k
      · refine cf_weaken (fun _ h => h) ?_ h1
        intro X hX
        rcases hX with rfl | rfl | hX
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX)
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
  | disjL j g hΓ _ ih =>
    intro Δ hSub k
    exact .disjL j g hΓ (fun m => ih m hSub k)
  | disjR j g m hΔ _ ih =>
    intro Δ hSub k
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · refine .disjR j g m (Or.inr hP) ?_
      have h1 := ih (Δ := seqInsert (g m) Δ) ?_ k
      · refine cf_weaken (fun _ h => h) ?_ h1
        intro X hX
        rcases hX with rfl | rfl | hX
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX)
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')

private theorem cf_inv_disjL_aux {Atom : Type} {ι : Type} {Idx : ι → Type}
    {i : ι} {f : Idx i → Form Atom Idx} {Γ' Δ : Form Atom Idx → Prop}
    (d : CFProof Atom Idx Γ' Δ) :
    ∀ {Γ : Form Atom Idx → Prop},
      (∀ X, Γ' X → X = .disj i f ∨ Γ X) →
      ∀ k : Idx i, CFProof Atom Idx (seqInsert (f k) Γ) Δ := by
  induction d with
  | ax p hΓ hΔ =>
    intro Γ hSub k
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · exact .ax p (Or.inr hP) hΔ
  | negL B hΓ _ ih =>
    intro Γ hSub k
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · exact .negL B (Or.inr hP) (ih hSub k)
  | negR B hΔ _ ih =>
    intro Γ hSub k
    refine .negR B hΔ ?_
    have h1 := ih (Γ := seqInsert B Γ) ?_ k
    · refine cf_weaken ?_ (fun _ h => h) h1
      intro X hX
      rcases hX with rfl | rfl | hX
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX)
    · intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | conjL j g m hΓ _ ih =>
    intro Γ hSub k
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .conjL j g m (Or.inr hP) ?_
      have h1 := ih (Γ := seqInsert (g m) Γ) ?_ k
      · refine cf_weaken ?_ (fun _ h => h) h1
        intro X hX
        rcases hX with rfl | rfl | hX
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX)
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
  | conjR j g hΔ _ ih =>
    intro Γ hSub k
    exact .conjR j g hΔ (fun m => ih m hSub k)
  | disjL j g hΓ _ ih =>
    intro Γ hSub k
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
      have h1 := ih k (Γ := seqInsert (f k) Γ) ?_ k
      · refine cf_weaken ?_ (fun _ h => h) h1
        intro X hX
        rcases hX with rfl | rfl | hX
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr hX
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
    · refine .disjL j g (Or.inr hP) (fun m => ?_)
      have h1 := ih m (Γ := seqInsert (g m) Γ) ?_ k
      · refine cf_weaken ?_ (fun _ h => h) h1
        intro X hX
        rcases hX with rfl | rfl | hX
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX)
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
  | disjR j g m hΔ _ ih =>
    intro Γ hSub k
    exact .disjR j g m hΔ (ih hSub k)

private theorem cf_cut_atom {Atom : Type} {ι : Type} {Idx : ι → Type}
    (p : Atom) {Γ' Δ : Form Atom Idx → Prop}
    (dR : CFProof Atom Idx Γ' Δ) :
    ∀ {Γ : Form Atom Idx → Prop},
      (∀ X, Γ' X → X = .atom p ∨ Γ X) →
      CFProof Atom Idx Γ (seqInsert (.atom p) Δ) →
      CFProof Atom Idx Γ Δ := by
  induction dR with
  | ax q hΓ hΔ =>
    intro Γ hSub dL
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
      refine cf_weaken (fun _ h => h) ?_ dL
      intro X hX
      rcases hX with rfl | hX
      · exact hΔ
      · exact hX
    · exact .ax q hP hΔ
  | negL B hΓ _ ih =>
    intro Γ hSub dL
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .negL B hP (ih hSub ?_)
      refine cf_weaken (fun _ h => h) ?_ dL
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX)
  | negR B hΔ _ ih =>
    intro Γ hSub dL
    refine .negR B hΔ (ih ?_ ?_)
    · intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
    · exact cf_weaken (fun _ h => Or.inr h) (fun _ h => h) dL
  | conjL i f k hΓ _ ih =>
    intro Γ hSub dL
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .conjL i f k hP (ih ?_ ?_)
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
      · exact cf_weaken (fun _ h => Or.inr h) (fun _ h => h) dL
  | conjR i f hΔ _ ih =>
    intro Γ hSub dL
    refine .conjR i f hΔ (fun k => ih k hSub ?_)
    refine cf_weaken (fun _ h => h) ?_ dL
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | disjL i f hΓ _ ih =>
    intro Γ hSub dL
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .disjL i f hP (fun k => ih k ?_ ?_)
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
      · exact cf_weaken (fun _ h => Or.inr h) (fun _ h => h) dL
  | disjR i f k hΔ _ ih =>
    intro Γ hSub dL
    refine .disjR i f k hΔ (ih hSub ?_)
    refine cf_weaken (fun _ h => h) ?_ dL
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)

private theorem cf_cut_conj {Atom : Type} {ι : Type} {Idx : ι → Type}
    {i : ι} {f : Idx i → Form Atom Idx}
    (hCutSub : ∀ (k : Idx i) {Γ Δ : Form Atom Idx → Prop},
      CFProof Atom Idx Γ (seqInsert (f k) Δ) →
      CFProof Atom Idx (seqInsert (f k) Γ) Δ →
      CFProof Atom Idx Γ Δ)
    {Γ' Δ : Form Atom Idx → Prop}
    (dR : CFProof Atom Idx Γ' Δ) :
    ∀ {Γ : Form Atom Idx → Prop},
      (∀ X, Γ' X → X = .conj i f ∨ Γ X) →
      (∀ k : Idx i, CFProof Atom Idx Γ (seqInsert (f k) Δ)) →
      CFProof Atom Idx Γ Δ := by
  induction dR with
  | ax p hΓ hΔ =>
    intro Γ hSub _
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · exact .ax p hP hΔ
  | negL B hΓ _ ih =>
    intro Γ hSub dL
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .negL B hP (ih hSub (fun k => ?_))
      refine cf_weaken (fun _ h => h) ?_ (dL k)
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX)
  | negR B hΔ _ ih =>
    intro Γ hSub dL
    refine .negR B hΔ (ih ?_ (fun k => cf_weaken (fun _ h => Or.inr h) (fun _ h => h) (dL k)))
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inr (Or.inl rfl)
    · rcases hSub _ hX with rfl | hX'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX')
  | conjL j g k hΓ _ ih =>
    intro Γ hSub dL
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
      have h1 : CFProof Atom Idx (seqInsert (f k) Γ) _ :=
        ih (Γ := seqInsert (f k) Γ) ?_
          (fun m => cf_weaken (fun _ h => Or.inr h) (fun _ h => h) (dL m))
      · exact hCutSub k (dL k) h1
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
    · refine .conjL j g k hP (ih ?_ (fun m => cf_weaken (fun _ h => Or.inr h) (fun _ h => h) (dL m)))
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | conjR j g hΔ _ ih =>
    intro Γ hSub dL
    refine .conjR j g hΔ (fun m => ih m hSub (fun k => ?_))
    refine cf_weaken (fun _ h => h) ?_ (dL k)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | disjL j g hΓ _ ih =>
    intro Γ hSub dL
    rcases hSub _ hΓ with hEq | hP
    · cases hEq
    · refine .disjL j g hP
        (fun m => ih m ?_ (fun k => cf_weaken (fun _ h => Or.inr h) (fun _ h => h) (dL k)))
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | disjR j g m hΔ _ ih =>
    intro Γ hSub dL
    refine .disjR j g m hΔ (ih hSub (fun k => ?_))
    refine cf_weaken (fun _ h => h) ?_ (dL k)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)

private theorem cf_cut_disj {Atom : Type} {ι : Type} {Idx : ι → Type}
    {i : ι} {f : Idx i → Form Atom Idx}
    (hCutSub : ∀ (k : Idx i) {Γ Δ : Form Atom Idx → Prop},
      CFProof Atom Idx Γ (seqInsert (f k) Δ) →
      CFProof Atom Idx (seqInsert (f k) Γ) Δ →
      CFProof Atom Idx Γ Δ)
    {Γ Δ' : Form Atom Idx → Prop}
    (dL : CFProof Atom Idx Γ Δ') :
    ∀ {Δ : Form Atom Idx → Prop},
      (∀ X, Δ' X → X = .disj i f ∨ Δ X) →
      (∀ k : Idx i, CFProof Atom Idx (seqInsert (f k) Γ) Δ) →
      CFProof Atom Idx Γ Δ := by
  induction dL with
  | ax p hΓ hΔ =>
    intro Δ hSub _
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · exact .ax p hΓ hP
  | negL B hΓ _ ih =>
    intro Δ hSub dR
    refine .negL B hΓ (ih ?_ (fun k => cf_weaken (fun _ h => h) (fun _ h => Or.inr h) (dR k)))
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inr (Or.inl rfl)
    · rcases hSub _ hX with rfl | hX'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX')
  | negR B hΔ _ ih =>
    intro Δ hSub dR
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · refine .negR B hP (ih hSub (fun k => ?_))
      refine cf_weaken ?_ (fun _ h => h) (dR k)
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hX)
  | conjL j g m hΓ _ ih =>
    intro Δ hSub dR
    refine .conjL j g m hΓ (ih hSub (fun k => ?_))
    refine cf_weaken ?_ (fun _ h => h) (dR k)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | conjR j g hΔ _ ih =>
    intro Δ hSub dR
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
    · refine .conjR j g hP
        (fun m => ih m ?_ (fun k => cf_weaken (fun _ h => h) (fun _ h => Or.inr h) (dR k)))
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')
  | disjL j g hΓ _ ih =>
    intro Δ hSub dR
    refine .disjL j g hΓ (fun m => ih m hSub (fun k => ?_))
    refine cf_weaken ?_ (fun _ h => h) (dR k)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | disjR j g k hΔ _ ih =>
    intro Δ hSub dR
    rcases hSub _ hΔ with hEq | hP
    · cases hEq
      have h1 : CFProof Atom Idx _ (seqInsert (f k) Δ) :=
        ih (Δ := seqInsert (f k) Δ) ?_
          (fun m => cf_weaken (fun _ h => h) (fun _ h => Or.inr h) (dR m))
      · exact hCutSub k h1 (dR k)
      · intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX')
    · refine .disjR j g k hP (ih ?_ (fun m => cf_weaken (fun _ h => h) (fun _ h => Or.inr h) (dR m)))
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hX')

private theorem cf_singleCut {Atom : Type} {ι : Type} {Idx : ι → Type}
    (A : Form Atom Idx) :
    ∀ {Γ Δ : Form Atom Idx → Prop},
      CFProof Atom Idx Γ (seqInsert A Δ) →
      CFProof Atom Idx (seqInsert A Γ) Δ →
      CFProof Atom Idx Γ Δ := by
  induction A with
  | atom p =>
    intro Γ Δ dL dR
    exact cf_cut_atom p dR (fun _ h => h) dL
  | neg B ih =>
    intro Γ Δ dL dR
    exact ih (cf_inv_negL_aux dR (fun _ h => h)) (cf_inv_negR_aux dL (fun _ h => h))
  | conj i f ih =>
    intro Γ Δ dL dR
    exact cf_cut_conj (fun k => ih k) dR (fun _ h => h) (cf_inv_conjR_aux dL (fun _ h => h))
  | disj i f ih =>
    intro Γ Δ dL dR
    exact cf_cut_disj (fun k => ih k) dL (fun _ h => h) (cf_inv_disjL_aux dR (fun _ h => h))

private theorem cf_simCut_aux {Atom : Type} {ι : Type} {Idx : ι → Type}
    {J : Type} {A : J → Form Atom Idx} {Γ' Δ : Form Atom Idx → Prop}
    (dR : CFProof Atom Idx Γ' Δ) :
    ∀ {Γ : Form Atom Idx → Prop},
      (∀ X, Γ' X → seqRange A X ∨ Γ X) →
      (∀ α : J, CFProof Atom Idx Γ (seqInsert (A α) Δ)) →
      CFProof Atom Idx Γ Δ := by
  induction dR with
  | ax p hΓ hΔ =>
    intro Γ hSub dL
    rcases hSub _ hΓ with ⟨α, hEq⟩ | hP
    · refine cf_weaken (fun _ h => h) ?_ (dL α)
      intro X hX
      rcases hX with rfl | hX
      · exact hEq ▸ hΔ
      · exact hX
    · exact .ax p hP hΔ
  | negL B hΓ _ ih =>
    intro Γ hSub dL
    have h1 : CFProof Atom Idx Γ (seqInsert B _) :=
      ih hSub (fun α => cf_weaken (fun _ h => h)
        (fun X hX => match hX with | Or.inl rfl => Or.inl rfl | Or.inr h => Or.inr (Or.inr h))
        (dL α))
    rcases hSub _ hΓ with ⟨α, hEq⟩ | hP
    · have h2 : CFProof Atom Idx (seqInsert (.neg B) Γ) _ :=
        .negL B (Or.inl rfl) (cf_weaken (fun _ h => Or.inr h) (fun _ h => h) h1)
      exact cf_singleCut (.neg B) (hEq ▸ dL α) h2
    · exact .negL B hP h1
  | negR B hΔ _ ih =>
    intro Γ hSub dL
    refine .negR B hΔ (ih ?_ (fun α => cf_weaken (fun _ h => Or.inr h) (fun _ h => h) (dL α)))
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inr (Or.inl rfl)
    · rcases hSub _ hX with hR | hX'
      · exact Or.inl hR
      · exact Or.inr (Or.inr hX')
  | conjL i f k hΓ _ ih =>
    intro Γ hSub dL
    have h1 : CFProof Atom Idx (seqInsert (f k) Γ) _ :=
      ih (Γ := seqInsert (f k) Γ) ?_
        (fun α => cf_weaken (fun _ h => Or.inr h) (fun _ h => h) (dL α))
    · rcases hSub _ hΓ with ⟨α, hEq⟩ | hP
      · have h2 : CFProof Atom Idx (seqInsert (.conj i f) Γ) _ :=
          .conjL i f k (Or.inl rfl)
            (cf_weaken
              (fun X hX => match hX with | Or.inl rfl => Or.inl rfl | Or.inr h => Or.inr (Or.inr h))
              (fun _ h => h) h1)
        exact cf_singleCut (.conj i f) (hEq ▸ dL α) h2
      · exact .conjL i f k hP h1
    · intro X hX
      rcases hX with rfl | hX
      · exact Or.inr (Or.inl rfl)
      · rcases hSub _ hX with hR | hX'
        · exact Or.inl hR
        · exact Or.inr (Or.inr hX')
  | conjR i f hΔ _ ih =>
    intro Γ hSub dL
    refine .conjR i f hΔ (fun k => ih k hSub (fun α => ?_))
    refine cf_weaken (fun _ h => h) ?_ (dL α)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)
  | disjL i f hΓ _ ih =>
    intro Γ hSub dL
    have h1 : ∀ k : Idx i, CFProof Atom Idx (seqInsert (f k) Γ) _ := fun k =>
      ih k (Γ := seqInsert (f k) Γ) (by
        intro X hX
        rcases hX with rfl | hX
        · exact Or.inr (Or.inl rfl)
        · rcases hSub _ hX with hR | hX'
          · exact Or.inl hR
          · exact Or.inr (Or.inr hX'))
        (fun α => cf_weaken (fun _ h => Or.inr h) (fun _ h => h) (dL α))
    rcases hSub _ hΓ with ⟨α, hEq⟩ | hP
    · have h2 : CFProof Atom Idx (seqInsert (.disj i f) Γ) _ :=
        .disjL i f (Or.inl rfl) (fun k =>
          cf_weaken
            (fun X hX => match hX with | Or.inl rfl => Or.inl rfl | Or.inr h => Or.inr (Or.inr h))
            (fun _ h => h) (h1 k))
      exact cf_singleCut (.disj i f) (hEq ▸ dL α) h2
    · exact .disjL i f hP h1
  | disjR i f k hΔ _ ih =>
    intro Γ hSub dL
    refine .disjR i f k hΔ (ih hSub (fun α => ?_))
    refine cf_weaken (fun _ h => h) ?_ (dL α)
    intro X hX
    rcases hX with rfl | hX
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hX)

private theorem cf_simCut {Atom : Type} {ι : Type} {Idx : ι → Type}
    {Γ Δ Θ Λ : Form Atom Idx → Prop} {J : Type} (A : J → Form Atom Idx)
    (dL : ∀ α : J, CFProof Atom Idx Γ (seqInsert (A α) Δ))
    (dR : CFProof Atom Idx (seqUnion (seqRange A) Θ) Λ) :
    CFProof Atom Idx (seqUnion Γ Θ) (seqUnion Δ Λ) := by
  have dR' : CFProof Atom Idx (seqUnion (seqRange A) Θ) (seqUnion Δ Λ) :=
    cf_weaken (fun _ h => h) (fun _ h => Or.inr h) dR
  refine cf_simCut_aux (A := A) dR' ?_ (fun α => ?_)
  · intro X hX
    rcases hX with hR | hΘ
    · exact Or.inl hR
    · exact Or.inr (Or.inr hΘ)
  · refine cf_weaken (fun _ h => Or.inl h) ?_ (dL α)
    intro X hX
    rcases hX with rfl | hΔ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hΔ)

private theorem proof_to_cf {Atom : Type} {ι : Type} {Idx : ι → Type}
    {Γ Δ : Form Atom Idx → Prop}
    (d : Proof Atom Idx Γ Δ) : CFProof Atom Idx Γ Δ := by
  induction d with
  | ax p hΓ hΔ => exact .ax p hΓ hΔ
  | negL A hΓ _ ih => exact .negL A hΓ ih
  | negR A hΔ _ ih => exact .negR A hΔ ih
  | conjL i f k hΓ _ ih => exact .conjL i f k hΓ ih
  | conjR i f hΔ _ ih => exact .conjR i f hΔ ih
  | disjL i f hΓ _ ih => exact .disjL i f hΓ ih
  | disjR i f k hΔ _ ih => exact .disjR i f k hΔ ih
  | simCut A _ _ ihL ihR => exact cf_simCut A ihL ihR

private theorem cf_to_proof {Atom : Type} {ι : Type} {Idx : ι → Type}
    {Γ Δ : Form Atom Idx → Prop}
    (d : CFProof Atom Idx Γ Δ) : Proof Atom Idx Γ Δ := by
  induction d with
  | ax p hΓ hΔ => exact .ax p hΓ hΔ
  | negL A hΓ _ ih => exact .negL A hΓ ih
  | negR A hΔ _ ih => exact .negR A hΔ ih
  | conjL i f k hΓ _ ih => exact .conjL i f k hΓ ih
  | conjR i f hΔ _ ih => exact .conjR i f hΔ ih
  | disjL i f hΓ _ ih => exact .disjL i f hΓ ih
  | disjR i f k hΔ _ ih => exact .disjR i f k hΔ ih

private theorem cf_id {Atom : Type} {ι : Type} {Idx : ι → Type}
    (A : Form Atom Idx) :
    ∀ {Γ Δ : Form Atom Idx → Prop}, Γ A → Δ A → CFProof Atom Idx Γ Δ := by
  induction A with
  | atom p =>
    intro Γ Δ hΓ hΔ
    exact .ax p hΓ hΔ
  | neg B ih =>
    intro Γ Δ hΓ hΔ
    exact .negL B hΓ (.negR B (Or.inr hΔ) (ih (Or.inl rfl) (Or.inl rfl)))
  | conj i f ih =>
    intro Γ Δ hΓ hΔ
    refine .conjR i f hΔ (fun k => ?_)
    exact .conjL i f k hΓ (ih k (Or.inl rfl) (Or.inl rfl))
  | disj i f ih =>
    intro Γ Δ hΓ hΔ
    refine .disjL i f hΓ (fun k => ?_)
    exact .disjR i f k hΔ (ih k (Or.inl rfl) (Or.inl rfl))

private theorem subform_trans {Atom : Type} {ι : Type} {Idx : ι → Type}
    {A B C : Form Atom Idx} (h1 : Subform A B) (h2 : Subform B C) : Subform A C := by
  induction h2 with
  | refl => exact h1
  | neg _ ih => exact .neg ih
  | conj k _ ih => exact .conj k ih
  | disj k _ ih => exact .disj k ih

private theorem cf_to_cfIn {Atom : Type} {ι : Type} {Idx : ι → Type}
    {P : Form Atom Idx → Prop}
    (hNeg : ∀ B, P (.neg B) → P B)
    (hConj : ∀ i f k, P (.conj i f) → P (f k))
    (hDisj : ∀ i f k, P (.disj i f) → P (f k))
    {Γ Δ : Form Atom Idx → Prop}
    (d : CFProof Atom Idx Γ Δ)
    (hΓ : ∀ X, Γ X → P X) (hΔ : ∀ Y, Δ Y → P Y) :
    CFProofIn Atom Idx P Γ Δ := by
  induction d with
  | ax p hL hR =>
    exact .ax p (hΓ _ hL) hL hR
  | negL A hL _ ih =>
    have hPA : P A := hNeg A (hΓ _ hL)
    refine .negL A (hΓ _ hL) hPA hL (ih hΓ ?_)
    intro Y hY
    rcases hY with rfl | hY
    · exact hPA
    · exact hΔ _ hY
  | negR A hR _ ih =>
    have hPA : P A := hNeg A (hΔ _ hR)
    refine .negR A (hΔ _ hR) hPA hR (ih ?_ hΔ)
    intro X hX
    rcases hX with rfl | hX
    · exact hPA
    · exact hΓ _ hX
  | conjL i f k hL _ ih =>
    have hPk : P (f k) := hConj i f k (hΓ _ hL)
    refine .conjL i f k (hΓ _ hL) hPk hL (ih ?_ hΔ)
    intro X hX
    rcases hX with rfl | hX
    · exact hPk
    · exact hΓ _ hX
  | conjR i f hR _ ih =>
    have hPk : ∀ k, P (f k) := fun k => hConj i f k (hΔ _ hR)
    refine .conjR i f (hΔ _ hR) hPk hR (fun k => ih k hΓ ?_)
    intro Y hY
    rcases hY with rfl | hY
    · exact hPk k
    · exact hΔ _ hY
  | disjL i f hL _ ih =>
    have hPk : ∀ k, P (f k) := fun k => hDisj i f k (hΓ _ hL)
    refine .disjL i f (hΓ _ hL) hPk hL (fun k => ih k ?_ hΔ)
    intro X hX
    rcases hX with rfl | hX
    · exact hPk k
    · exact hΓ _ hX
  | disjR i f k hR _ ih =>
    have hPk : P (f k) := hDisj i f k (hΔ _ hR)
    refine .disjR i f k (hΔ _ hR) hPk hR (ih hΓ ?_)
    intro Y hY
    rcases hY with rfl | hY
    · exact hPk
    · exact hΔ _ hY

private theorem cf_empty_false {Atom : Type} {ι : Type} {Idx : ι → Type}
    (d : CFProof Atom Idx (fun _ => False) (fun _ => False)) : False := by
  cases d with
  | ax _ h _ => exact h
  | negL _ h _ => exact h
  | negR _ h _ => exact h
  | conjL _ _ _ h _ => exact h
  | conjR _ _ h _ => exact h
  | disjL _ _ h _ => exact h
  | disjR _ _ _ h _ => exact h

end OMA.S_mo_152703

theorem OMA.solution : type_of% @OMA.S_mo_152703.main := by
  intro Atom ι Idx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ Δ
    exact ⟨OMA.S_mo_152703.proof_to_cf, OMA.S_mo_152703.cf_to_proof⟩
  · intro Γ Δ Θ Λ J A dL dR
    exact OMA.S_mo_152703.cf_simCut A dL dR
  · intro Γ Δ A hΓ hΔ
    exact OMA.S_mo_152703.cf_id A hΓ hΔ
  · intro Γ Δ d
    have hcf := OMA.S_mo_152703.proof_to_cf d
    refine OMA.S_mo_152703.cf_to_cfIn ?_ ?_ ?_ hcf ?_ ?_
    · intro B ⟨A, hA, hSub⟩
      exact ⟨A, hA, OMA.S_mo_152703.subform_trans (.neg (.refl B)) hSub⟩
    · intro i f k ⟨A, hA, hSub⟩
      exact ⟨A, hA, OMA.S_mo_152703.subform_trans (.conj k (.refl (f k))) hSub⟩
    · intro i f k ⟨A, hA, hSub⟩
      exact ⟨A, hA, OMA.S_mo_152703.subform_trans (.disj k (.refl (f k))) hSub⟩
    · intro X hX
      exact ⟨X, Or.inl hX, .refl X⟩
    · intro Y hY
      exact ⟨Y, Or.inr hY, .refl Y⟩
  · intro d
    exact OMA.S_mo_152703.cf_empty_false (OMA.S_mo_152703.proof_to_cf d)
