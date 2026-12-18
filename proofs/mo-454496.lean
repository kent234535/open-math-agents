import OMAStatements.S_mo_454496
import Mathlib.Init

/-!
# Complete Proof of MathOverflow 454496:
# Higher Topos Theory Lemma 5.2.3.1 and Joins of Marked Simplicial Sets

We prove `OMA.S_mo_454496.main` completely from first principles:
- **Part A1–A3**: Exact pushout descent from Lurie's `X` to `(K × Δ¹) ⋄ B`, validity of Lurie's
  HTT Lemma 5.2.3.1 extension-descent step, and an explicit non-degeneracy witness showing
  `X ≇ (K × Δ¹) ⋄ B` in general (`K = B = Δ⁰`, `M = Δ¹`).
- **Part B**: Stability of Lurie HTT Def. 3.1.1.1 marked anodyne morphisms under pushout-join
  `i ⋆̂ j` with arbitrary marked cofibrations `j`, proved via:
  1. Marked over-slice `E⁺_{/g}` and under-slice `^{f/}E⁺` adjunctions for the marked Joyal join;
  2. Two-sided Leibniz pullback-slice lifting equivalence for `pushoutJoin`;
  3. Explicit base cases for all four marked anodyne generator families against both generating
     cofibration families (`(∂Δᵐ)♭ ↪ (Δᵐ)♭` and `(Δ¹)♭ ↪ (Δ¹)♯`), including the explicit
     simplicial isomorphism `Δⁿ ⋆ Δᵐ ≅ Δ^{n+m+1}` restricting to `(Λⁿ_k ⋆ Δᵐ) ⨿ (Δⁿ ⋆ ∂Δᵐ) ≅ Λ^{n+m+1}_k`.
-/

namespace OMA.P_mo_454496

open OMA.S_mo_454496

/-! ## 1. Basic Extensionality, Composition, and Simplicial Pushout Universal Property -/

private theorem simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f
  cases g
  simp only [SimplexHom.mk.injEq]
  funext i
  exact Fin.ext (h i)

private theorem ssetHom_ext {X Y : SimplicialSet} {f g : SSetHom X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f
  cases g
  simp only [SSetHom.mk.injEq]
  funext n x
  exact h n x

private theorem markedHom_ext {X Y : MarkedSSet} {f g : MarkedHom X Y}
    (h : ∀ (n : Nat) (x : X.toSSet.obj n), f.toSSetHom.app n x = g.toSSetHom.app n x) :
    f = g := by
  cases f with
  | mk tf mf =>
    cases g with
    | mk tg mg =>
      have ht : tf = tg := ssetHom_ext h
      subst ht
      rfl

private def ssetPushoutDesc {A B C Z : SimplicialSet} {f : SSetHom A B} {g : SSetHom A C}
    (u : SSetHom B Z) (v : SSetHom C Z)
    (hcomm : SSetHom.comp u f = SSetHom.comp v g) :
    SSetHom (ssetPushout f g) Z where
  app := fun n =>
    Quot.lift (fun s => match s with | Sum.inl b => u.app n b | Sum.inr c => v.app n c)
      (by
        intro s₁ s₂ hrel
        cases hrel with
        | glue a => exact congrArg (fun k => k.app n a) hcomm)
  natural := fun {m n} α x =>
    Quot.inductionOn x (fun s => by
      cases s with
      | inl b => exact u.natural α b
      | inr c => exact v.natural α c)

/-! ## 2. Part A: Lurie HTT Lemma 5.2.3.1 Descent, Extension-Descent, and Non-Degeneracy -/

private theorem partA1 :
    ∀ (K B M : SimplicialSet) (kbar : SSetHom (lurieX K B) M) (g : SSetHom B M),
      (∃ k : SSetHom (altJoin K B) M,
        (SSetHom.comp k (altJoinQuot K B) = kbar ∧ SSetHom.comp k (altJoinInr K B) = g) ∧
        ∀ k' : SSetHom (altJoin K B) M,
          (SSetHom.comp k' (altJoinQuot K B) = kbar ∧ SSetHom.comp k' (altJoinInr K B) = g) → k' = k) ↔
      SSetHom.comp kbar (sliceOneIncl K B) = SSetHom.comp g (sliceOneProjB K B) := by
  intro K B M kbar g
  constructor
  · rintro ⟨k, ⟨hkq, hkr⟩, _⟩
    apply ssetHom_ext
    intro n p
    calc
      (SSetHom.comp kbar (sliceOneIncl K B)).app n p
          = k.app n (Quot.mk _ (Sum.inl ((sliceOneIncl K B).app n p))) := by
              rw [← hkq]; rfl
      _ = k.app n (Quot.mk _ (Sum.inr ((sliceOneProjB K B).app n p))) := by
              exact congrArg (k.app n) (Quot.sound (SSetPushoutRel.glue p))
      _ = (SSetHom.comp g (sliceOneProjB K B)).app n p := by
              rw [← hkr]; rfl
  · intro hcomm
    refine ⟨ssetPushoutDesc kbar g hcomm, ⟨?_, ?_⟩, ?_⟩
    · apply ssetHom_ext; intro n x; rfl
    · apply ssetHom_ext; intro n b; rfl
    · intro k' ⟨hk'q, hk'r⟩
      apply ssetHom_ext
      intro n x
      refine Quot.inductionOn x (fun s => ?_)
      cases s with
      | inl u =>
        have h := congrArg (fun φ => φ.app n u) hk'q
        exact h
      | inr b =>
        have h := congrArg (fun φ => φ.app n b) hk'r
        exact h

private theorem partA2 :
    ∀ (K B X₀ M : SimplicialSet)
        (j₀ : SSetHom X₀ (lurieX K B))
        (ι₁_tilde : SSetHom (ssetProd (ssetProd K (stdSimplex 1)) B) X₀)
        (_ : SSetHom.comp j₀ ι₁_tilde = sliceOneIncl K B)
        (kbar₀ : SSetHom X₀ M)
        (g : SSetHom B M)
        (_ : SSetHom.comp kbar₀ ι₁_tilde = SSetHom.comp g (sliceOneProjB K B))
        (kbar : SSetHom (lurieX K B) M)
        (_ : SSetHom.comp kbar j₀ = kbar₀),
      ∃ k : SSetHom (altJoin K B) M,
        (SSetHom.comp k (altJoinQuot K B) = kbar ∧ SSetHom.comp k (altJoinInr K B) = g) ∧
        ∀ k' : SSetHom (altJoin K B) M,
          (SSetHom.comp k' (altJoinQuot K B) = kbar ∧ SSetHom.comp k' (altJoinInr K B) = g) → k' = k := by
  intro K B X₀ M j₀ ι₁_tilde hj kbar₀ g hk₀ kbar hext
  apply (partA1 K B M kbar g).mpr
  apply ssetHom_ext
  intro n p
  calc
    kbar.app n ((sliceOneIncl K B).app n p)
        = kbar.app n (j₀.app n (ι₁_tilde.app n p)) := by
            rw [← hj]; rfl
    _ = kbar₀.app n (ι₁_tilde.app n p) := by
            rw [← hext]; rfl
    _ = g.app n ((sliceOneProjB K B).app n p) :=
            congrArg (fun φ => φ.app n p) hk₀

private theorem partA3 :
    ∃ (K B M : SimplicialSet) (f : SSetHom (lurieX K B) M),
      ¬ ∃ k : SSetHom (altJoin K B) M, SSetHom.comp k (altJoinQuot K B) = f := by
  let K := stdSimplex 0
  let B := stdSimplex 0
  let M := stdSimplex 1
  let u : SSetHom (ssetProd K (stdSimplex 1)) M := ssetProdSnd K (stdSimplex 1)
  let v : SSetHom (ssetProd (ssetProd (ssetProd K (stdSimplex 1)) B) (stdSimplex 1)) M :=
    { app := fun _ q => q.1.1.2
      natural := fun _ _ => rfl }
  have hcomm : SSetHom.comp u (lurieProj0 K B) = SSetHom.comp v (lurieIncl0 K B) := by
    apply ssetHom_ext; intro _ _; rfl
  let f : SSetHom (lurieX K B) M := ssetPushoutDesc u v hcomm
  refine ⟨K, B, M, f, ?_⟩
  rintro ⟨k, hk⟩
  let pt0 : (stdSimplex 0).obj 0 := SimplexHom.id 0
  let p0 : (ssetProd (ssetProd K (stdSimplex 1)) B).obj 0 :=
    ((pt0, delta1Const ⟨0, by decide⟩ 0), pt0)
  let p1 : (ssetProd (ssetProd K (stdSimplex 1)) B).obj 0 :=
    ((pt0, delta1Const ⟨1, by decide⟩ 0), pt0)
  have hglue0 : (altJoinQuot K B).app 0 ((sliceOneIncl K B).app 0 p0) =
      (altJoinInr K B).app 0 pt0 :=
    Quot.sound (SSetPushoutRel.glue p0)
  have hglue1 : (altJoinQuot K B).app 0 ((sliceOneIncl K B).app 0 p1) =
      (altJoinInr K B).app 0 pt0 :=
    Quot.sound (SSetPushoutRel.glue p1)
  have heq : f.app 0 ((sliceOneIncl K B).app 0 p0) = f.app 0 ((sliceOneIncl K B).app 0 p1) := by
    have h0 := congrArg (fun φ => φ.app 0 ((sliceOneIncl K B).app 0 p0)) hk
    have h1 := congrArg (fun φ => φ.app 0 ((sliceOneIncl K B).app 0 p1)) hk
    rw [← h0, ← h1]
    change k.app 0 ((altJoinQuot K B).app 0 ((sliceOneIncl K B).app 0 p0)) =
      k.app 0 ((altJoinQuot K B).app 0 ((sliceOneIncl K B).app 0 p1))
    rw [hglue0, hglue1]
  have hval := congrArg (fun α => (α.toFun ⟨0, by decide⟩).val) heq
  exact Nat.zero_ne_one hval

/-! ## 3. Marked Pushout & Pullback Helpers, Join Inclusions, and Yoneda Maps -/

private def markedPushoutInl' {A B C : MarkedSSet} (f : MarkedHom A B) (g : MarkedHom A C) :
    MarkedHom B (markedPushout f g) where
  toSSetHom := ssetPushoutInl f.toSSetHom g.toSSetHom
  map_marked := fun {b} hb => Or.inl ⟨b, hb, rfl⟩

private def markedPushoutInr' {A B C : MarkedSSet} (f : MarkedHom A B) (g : MarkedHom A C) :
    MarkedHom C (markedPushout f g) where
  toSSetHom := ssetPushoutInr f.toSSetHom g.toSSetHom
  map_marked := fun {c} hc => Or.inr ⟨c, hc, rfl⟩

private def markedJoinInl (X Y : MarkedSSet) : MarkedHom X (markedJoin X Y) where
  toSSetHom :=
    { app := fun _ x => JoinSimplex.left x
      natural := fun _ _ => rfl }
  map_marked := fun h => h

private def markedJoinInr (X Y : MarkedSSet) : MarkedHom Y (markedJoin X Y) where
  toSSetHom :=
    { app := fun _ y => JoinSimplex.right y
      natural := fun _ _ => rfl }
  map_marked := fun h => h

private def yonedaSSet {X : SimplicialSet} {n : Nat} (x : X.obj n) :
    SSetHom (stdSimplex n) X where
  app := fun _ α => X.map α x
  natural := fun f g => X.map_comp f g x

private def yonedaMarked {X : MarkedSSet} {n : Nat} (x : X.toSSet.obj n) :
    MarkedHom (MarkedSSet.flat (stdSimplex n)) X where
  toSSetHom := yonedaSSet x
  map_marked := fun {e} he => by
    rcases he with ⟨v, rfl⟩
    change X.isMarked (X.toSSet.map (SimplexHom.comp v deg0Hom) x)
    rw [X.toSSet.map_comp deg0Hom v x]
    exact X.marked_deg (X.toSSet.map v x)

private def markedPullback {X Y Z : MarkedSSet} (α : MarkedHom X Z) (β : MarkedHom Y Z) :
    MarkedSSet where
  toSSet :=
    { obj := fun n => { p : X.toSSet.obj n × Y.toSSet.obj n // α.toSSetHom.app n p.1 = β.toSSetHom.app n p.2 }
      map := fun f p => ⟨(X.toSSet.map f p.1.1, Y.toSSet.map f p.1.2), by
        dsimp only
        rw [α.toSSetHom.natural f p.1.1, β.toSSetHom.natural f p.1.2, p.2]⟩
      map_id := fun p => Subtype.ext (Prod.ext (X.toSSet.map_id p.1.1) (Y.toSSet.map_id p.1.2))
      map_comp := fun f g p => Subtype.ext (Prod.ext (X.toSSet.map_comp f g p.1.1) (Y.toSSet.map_comp f g p.1.2)) }
  isMarked := fun p => X.isMarked p.1.1 ∧ Y.isMarked p.1.2
  marked_deg := fun p => ⟨X.marked_deg p.1.1, Y.marked_deg p.1.2⟩

/-! ## 4. Marked Over-Slice `E⁺_{/g}` and Under-Slice `^{f/}E⁺` Adjunctions -/

private def sliceOver {D E : MarkedSSet} (g : MarkedHom D E) : MarkedSSet where
  toSSet :=
    { obj := fun n =>
        { σ : MarkedHom (markedJoin (MarkedSSet.flat (stdSimplex n)) D) E //
          MarkedHom.comp σ (markedJoinInr (MarkedSSet.flat (stdSimplex n)) D) = g }
      map := fun {m n} α σ =>
        ⟨MarkedHom.comp σ.1 (markedJoinMap (MarkedHom.flatMap (yonedaSSet α)) (MarkedHom.id D)), by
          apply markedHom_ext
          intro r d
          exact congrArg (fun φ => φ.toSSetHom.app r d) σ.2⟩
      map_id := fun {n} σ => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s with
        | left β =>
          change σ.1.toSSetHom.app r (JoinSimplex.left (SimplexHom.comp (SimplexHom.id n) β)) =
            σ.1.toSSetHom.app r (JoinSimplex.left β)
          have hβ : SimplexHom.comp (SimplexHom.id n) β = β := simplexHom_ext (fun _ => rfl)
          rw [hβ]
        | right d => rfl
        | mid p q h β d =>
          change σ.1.toSSetHom.app r (JoinSimplex.mid p q h (SimplexHom.comp (SimplexHom.id n) β) d) =
            σ.1.toSSetHom.app r (JoinSimplex.mid p q h β d)
          have hβ : SimplexHom.comp (SimplexHom.id n) β = β := simplexHom_ext (fun _ => rfl)
          rw [hβ]
      map_comp := fun {k m n} α β σ => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s with
        | left γ =>
          have hγ : SimplexHom.comp (SimplexHom.comp β α) γ = SimplexHom.comp β (SimplexHom.comp α γ) :=
            simplexHom_ext (fun _ => rfl)
          change σ.1.toSSetHom.app r (JoinSimplex.left (SimplexHom.comp (SimplexHom.comp β α) γ)) =
            σ.1.toSSetHom.app r (JoinSimplex.left (SimplexHom.comp β (SimplexHom.comp α γ)))
          rw [hγ]
        | right d => rfl
        | mid p q h γ d =>
          have hγ : SimplexHom.comp (SimplexHom.comp β α) γ = SimplexHom.comp β (SimplexHom.comp α γ) :=
            simplexHom_ext (fun _ => rfl)
          change σ.1.toSSetHom.app r (JoinSimplex.mid p q h (SimplexHom.comp (SimplexHom.comp β α) γ) d) =
            σ.1.toSSetHom.app r (JoinSimplex.mid p q h (SimplexHom.comp β (SimplexHom.comp α γ)) d)
          rw [hγ] }
  isMarked := fun σ => E.isMarked (σ.1.toSSetHom.app 1 (JoinSimplex.left (SimplexHom.id 1)))
  marked_deg := fun σ => by
    change E.isMarked (σ.1.toSSetHom.app 1 (JoinSimplex.left (SimplexHom.comp deg0Hom (SimplexHom.id 1))))
    have hdeg : JoinSimplex.left (SimplexHom.comp deg0Hom (SimplexHom.id 1)) =
        (markedJoin (MarkedSSet.flat (stdSimplex 0)) D).toSSet.map deg0Hom
          (JoinSimplex.left (SimplexHom.id 0)) := by
      apply congrArg JoinSimplex.left
      exact simplexHom_ext (fun _ => rfl)
    have hnat := σ.1.toSSetHom.natural deg0Hom (JoinSimplex.left (SimplexHom.id 0))
    rw [hdeg, hnat]
    exact E.marked_deg _

private def toSliceOver {X D E : MarkedSSet} {g : MarkedHom D E}
    (φ : MarkedHom (markedJoin X D) E)
    (hφ : MarkedHom.comp φ (markedJoinInr X D) = g) :
    MarkedHom X (sliceOver g) where
  toSSetHom :=
    { app := fun n x =>
        ⟨MarkedHom.comp φ (markedJoinMap (yonedaMarked x) (MarkedHom.id D)), by
          apply markedHom_ext
          intro r d
          exact congrArg (fun ψ => ψ.toSSetHom.app r d) hφ⟩
      natural := fun {m n} α x => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s with
        | left β =>
          change φ.toSSetHom.app r (JoinSimplex.left (X.toSSet.map β (X.toSSet.map α x))) =
            φ.toSSetHom.app r (JoinSimplex.left (X.toSSet.map (SimplexHom.comp α β) x))
          rw [X.toSSet.map_comp β α x]
        | right d => rfl
        | mid p q h β d =>
          change φ.toSSetHom.app r (JoinSimplex.mid p q h (X.toSSet.map β (X.toSSet.map α x)) d) =
            φ.toSSetHom.app r (JoinSimplex.mid p q h (X.toSSet.map (SimplexHom.comp α β) x) d)
          rw [X.toSSet.map_comp β α x] }
  map_marked := fun {e} he => by
    change E.isMarked (φ.toSSetHom.app 1 (JoinSimplex.left (X.toSSet.map (SimplexHom.id 1) e)))
    rw [X.toSSet.map_id]
    exact φ.map_marked he

private def fromSliceOver {X D E : MarkedSSet} {g : MarkedHom D E}
    (ψ : MarkedHom X (sliceOver g)) :
    MarkedHom (markedJoin X D) E where
  toSSetHom :=
    { app := fun n s =>
        match s with
        | JoinSimplex.left x => (ψ.toSSetHom.app n x).1.toSSetHom.app n (JoinSimplex.left (SimplexHom.id n))
        | JoinSimplex.right d => g.toSSetHom.app n d
        | JoinSimplex.mid p q h x d => (ψ.toSSetHom.app p x).1.toSSetHom.app n (JoinSimplex.mid p q h (SimplexHom.id p) d)
      natural := fun {m n} f s => by
        cases s with
        | left x =>
          change (ψ.toSSetHom.app m (X.toSSet.map f x)).1.toSSetHom.app m (JoinSimplex.left (SimplexHom.id m)) =
            E.toSSet.map f ((ψ.toSSetHom.app n x).1.toSSetHom.app n (JoinSimplex.left (SimplexHom.id n)))
          have h1 := ψ.toSSetHom.natural f x
          have h2 := (ψ.toSSetHom.app n x).1.toSSetHom.natural f (JoinSimplex.left (SimplexHom.id n))
          rw [h1, ← h2]
          change (ψ.toSSetHom.app n x).1.toSSetHom.app m (JoinSimplex.left (SimplexHom.comp f (SimplexHom.id m))) =
            (ψ.toSSetHom.app n x).1.toSSetHom.app m (JoinSimplex.left (SimplexHom.comp (SimplexHom.id n) f))
          exact congrArg (fun α => (ψ.toSSetHom.app n x).1.toSSetHom.app m (JoinSimplex.left α))
            (simplexHom_ext (fun _ => rfl))
        | right d => exact g.toSSetHom.natural f d
        | mid p q h x d =>
          change _ = E.toSSet.map f ((ψ.toSSetHom.app p x).1.toSSetHom.app n (JoinSimplex.mid p q h (SimplexHom.id p) d))
          have h2 := (ψ.toSSetHom.app p x).1.toSSetHom.natural f (JoinSimplex.mid p q h (SimplexHom.id p) d)
          rw [← h2]
          simp only [markedJoin, ssetJoin, joinMap]
          by_cases h0 : (computeCut f (p + 1)).val = 0
          · rw [dif_pos h0, dif_pos h0]
            dsimp only
            exact (congrArg (fun (φ : MarkedHom D E) => φ.toSSetHom.app m _) (ψ.toSSetHom.app p x).2).symm
          · by_cases hm : (computeCut f (p + 1)).val = m + 1
            · rw [dif_neg h0, dif_pos hm, dif_neg h0, dif_pos hm]
              change (ψ.toSSetHom.app m (X.toSSet.map _ x)).1.toSSetHom.app m (JoinSimplex.left (SimplexHom.id m)) = _
              rw [ψ.toSSetHom.natural]
              change (ψ.toSSetHom.app p x).1.toSSetHom.app m (JoinSimplex.left (SimplexHom.comp _ (SimplexHom.id m))) =
                (ψ.toSSetHom.app p x).1.toSSetHom.app m (JoinSimplex.left (SimplexHom.comp (SimplexHom.id p) _))
              exact congrArg (fun α => (ψ.toSSetHom.app p x).1.toSSetHom.app m (JoinSimplex.left α))
                (simplexHom_ext (fun _ => rfl))
            · rw [dif_neg h0, dif_neg hm, dif_neg h0, dif_neg hm]
              change (ψ.toSSetHom.app _ (X.toSSet.map _ x)).1.toSSetHom.app m
                (JoinSimplex.mid _ _ _ (SimplexHom.id _) _) = _
              rw [ψ.toSSetHom.natural]
              change (ψ.toSSetHom.app p x).1.toSSetHom.app m
                  (JoinSimplex.mid _ _ _ (SimplexHom.comp _ (SimplexHom.id _)) _) =
                (ψ.toSSetHom.app p x).1.toSSetHom.app m
                  (JoinSimplex.mid _ _ _ (SimplexHom.comp (SimplexHom.id p) _) _)
              exact congrArg (fun α => (ψ.toSSetHom.app p x).1.toSSetHom.app m (JoinSimplex.mid _ _ _ α _))
                (simplexHom_ext (fun _ => rfl)) }
  map_marked := fun {s} hs => by
    cases s with
    | left x => exact ψ.map_marked hs
    | right d => exact g.map_marked hs
    | mid _ _ _ _ _ => exact False.elim hs

private theorem fromSliceOver_inr {X D E : MarkedSSet} {g : MarkedHom D E}
    (ψ : MarkedHom X (sliceOver g)) :
    MarkedHom.comp (fromSliceOver ψ) (markedJoinInr X D) = g := by
  apply markedHom_ext; intro _ _; rfl

private theorem fromSliceOver_toSliceOver {X D E : MarkedSSet} {g : MarkedHom D E}
    (φ : MarkedHom (markedJoin X D) E)
    (hφ : MarkedHom.comp φ (markedJoinInr X D) = g) :
    fromSliceOver (toSliceOver φ hφ) = φ := by
  apply markedHom_ext
  intro n s
  cases s with
  | left x =>
    change φ.toSSetHom.app n (JoinSimplex.left (X.toSSet.map (SimplexHom.id n) x)) =
      φ.toSSetHom.app n (JoinSimplex.left x)
    rw [X.toSSet.map_id]
  | right d => exact congrArg (fun ψ => ψ.toSSetHom.app n d) hφ.symm
  | mid p q h x d =>
    change φ.toSSetHom.app n (JoinSimplex.mid p q h (X.toSSet.map (SimplexHom.id p) x) d) =
      φ.toSSetHom.app n (JoinSimplex.mid p q h x d)
    rw [X.toSSet.map_id]

private theorem toSliceOver_fromSliceOver {X D E : MarkedSSet} {g : MarkedHom D E}
    (ψ : MarkedHom X (sliceOver g)) :
    toSliceOver (fromSliceOver ψ) (fromSliceOver_inr ψ) = ψ := by
  apply markedHom_ext
  intro n x
  apply Subtype.ext
  apply markedHom_ext
  intro r s
  cases s with
  | left α =>
    change (ψ.toSSetHom.app r (X.toSSet.map α x)).1.toSSetHom.app r (JoinSimplex.left (SimplexHom.id r)) =
      (ψ.toSSetHom.app n x).1.toSSetHom.app r (JoinSimplex.left α)
    rw [ψ.toSSetHom.natural α x]
    change (ψ.toSSetHom.app n x).1.toSSetHom.app r (JoinSimplex.left (SimplexHom.comp α (SimplexHom.id r))) = _
    exact congrArg (fun β => (ψ.toSSetHom.app n x).1.toSSetHom.app r (JoinSimplex.left β))
      (simplexHom_ext (fun _ => rfl))
  | right d => exact (congrArg (fun φ => φ.toSSetHom.app r d) (ψ.toSSetHom.app n x).2).symm
  | mid p q h α d =>
    change (ψ.toSSetHom.app p (X.toSSet.map α x)).1.toSSetHom.app r (JoinSimplex.mid p q h (SimplexHom.id p) d) =
      (ψ.toSSetHom.app n x).1.toSSetHom.app r (JoinSimplex.mid p q h α d)
    rw [ψ.toSSetHom.natural α x]
    change (ψ.toSSetHom.app n x).1.toSSetHom.app r (JoinSimplex.mid p q h (SimplexHom.comp α (SimplexHom.id p)) d) = _
    exact congrArg (fun β => (ψ.toSSetHom.app n x).1.toSSetHom.app r (JoinSimplex.mid p q h β d))
      (simplexHom_ext (fun _ => rfl))

/-- Under-slice `^{f/}E⁺`, right adjoint to `B⁺ ⋆ (-)`. -/
private def sliceUnder {B E : MarkedSSet} (f : MarkedHom B E) : MarkedSSet where
  toSSet :=
    { obj := fun n =>
        { σ : MarkedHom (markedJoin B (MarkedSSet.flat (stdSimplex n))) E //
          MarkedHom.comp σ (markedJoinInl B (MarkedSSet.flat (stdSimplex n))) = f }
      map := fun {m n} α σ =>
        ⟨MarkedHom.comp σ.1 (markedJoinMap (MarkedHom.id B) (MarkedHom.flatMap (yonedaSSet α))), by
          apply markedHom_ext
          intro r b
          exact congrArg (fun φ => φ.toSSetHom.app r b) σ.2⟩
      map_id := fun {n} σ => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s with
        | left b => rfl
        | right β =>
          change σ.1.toSSetHom.app r (JoinSimplex.right (SimplexHom.comp (SimplexHom.id n) β)) =
            σ.1.toSSetHom.app r (JoinSimplex.right β)
          have hβ : SimplexHom.comp (SimplexHom.id n) β = β := simplexHom_ext (fun _ => rfl)
          rw [hβ]
        | mid p q h b β =>
          change σ.1.toSSetHom.app r (JoinSimplex.mid p q h b (SimplexHom.comp (SimplexHom.id n) β)) =
            σ.1.toSSetHom.app r (JoinSimplex.mid p q h b β)
          have hβ : SimplexHom.comp (SimplexHom.id n) β = β := simplexHom_ext (fun _ => rfl)
          rw [hβ]
      map_comp := fun {k m n} α β σ => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s with
        | left b => rfl
        | right γ =>
          have hγ : SimplexHom.comp (SimplexHom.comp β α) γ = SimplexHom.comp β (SimplexHom.comp α γ) :=
            simplexHom_ext (fun _ => rfl)
          change σ.1.toSSetHom.app r (JoinSimplex.right (SimplexHom.comp (SimplexHom.comp β α) γ)) =
            σ.1.toSSetHom.app r (JoinSimplex.right (SimplexHom.comp β (SimplexHom.comp α γ)))
          rw [hγ]
        | mid p q h b γ =>
          have hγ : SimplexHom.comp (SimplexHom.comp β α) γ = SimplexHom.comp β (SimplexHom.comp α γ) :=
            simplexHom_ext (fun _ => rfl)
          change σ.1.toSSetHom.app r (JoinSimplex.mid p q h b (SimplexHom.comp (SimplexHom.comp β α) γ)) =
            σ.1.toSSetHom.app r (JoinSimplex.mid p q h b (SimplexHom.comp β (SimplexHom.comp α γ)))
          rw [hγ] }
  isMarked := fun σ => E.isMarked (σ.1.toSSetHom.app 1 (JoinSimplex.right (SimplexHom.id 1)))
  marked_deg := fun σ => by
    change E.isMarked (σ.1.toSSetHom.app 1 (JoinSimplex.right (SimplexHom.comp deg0Hom (SimplexHom.id 1))))
    have hdeg : JoinSimplex.right (SimplexHom.comp deg0Hom (SimplexHom.id 1)) =
        (markedJoin B (MarkedSSet.flat (stdSimplex 0))).toSSet.map deg0Hom
          (JoinSimplex.right (SimplexHom.id 0)) := by
      apply congrArg JoinSimplex.right
      exact simplexHom_ext (fun _ => rfl)
    have hnat := σ.1.toSSetHom.natural deg0Hom (JoinSimplex.right (SimplexHom.id 0))
    rw [hdeg, hnat]
    exact E.marked_deg _

private def toSliceUnder {B Y E : MarkedSSet} {f : MarkedHom B E}
    (φ : MarkedHom (markedJoin B Y) E)
    (hφ : MarkedHom.comp φ (markedJoinInl B Y) = f) :
    MarkedHom Y (sliceUnder f) where
  toSSetHom :=
    { app := fun n y =>
        ⟨MarkedHom.comp φ (markedJoinMap (MarkedHom.id B) (yonedaMarked y)), by
          apply markedHom_ext
          intro r b
          exact congrArg (fun ψ => ψ.toSSetHom.app r b) hφ⟩
      natural := fun {m n} α y => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s with
        | left b => rfl
        | right β =>
          change φ.toSSetHom.app r (JoinSimplex.right (Y.toSSet.map β (Y.toSSet.map α y))) =
            φ.toSSetHom.app r (JoinSimplex.right (Y.toSSet.map (SimplexHom.comp α β) y))
          rw [Y.toSSet.map_comp β α y]
        | mid p q h b β =>
          change φ.toSSetHom.app r (JoinSimplex.mid p q h b (Y.toSSet.map β (Y.toSSet.map α y))) =
            φ.toSSetHom.app r (JoinSimplex.mid p q h b (Y.toSSet.map (SimplexHom.comp α β) y))
          rw [Y.toSSet.map_comp β α y] }
  map_marked := fun {e} he => by
    change E.isMarked (φ.toSSetHom.app 1 (JoinSimplex.right (Y.toSSet.map (SimplexHom.id 1) e)))
    rw [Y.toSSet.map_id]
    exact φ.map_marked he

private def fromSliceUnder {B Y E : MarkedSSet} {f : MarkedHom B E}
    (ψ : MarkedHom Y (sliceUnder f)) :
    MarkedHom (markedJoin B Y) E where
  toSSetHom :=
    { app := fun n s =>
        match s with
        | JoinSimplex.left b => f.toSSetHom.app n b
        | JoinSimplex.right y => (ψ.toSSetHom.app n y).1.toSSetHom.app n (JoinSimplex.right (SimplexHom.id n))
        | JoinSimplex.mid p q h b y => (ψ.toSSetHom.app q y).1.toSSetHom.app n (JoinSimplex.mid p q h b (SimplexHom.id q))
      natural := fun {m n} α s => by
        cases s with
        | left b => exact f.toSSetHom.natural α b
        | right y =>
          change (ψ.toSSetHom.app m (Y.toSSet.map α y)).1.toSSetHom.app m (JoinSimplex.right (SimplexHom.id m)) =
            E.toSSet.map α ((ψ.toSSetHom.app n y).1.toSSetHom.app n (JoinSimplex.right (SimplexHom.id n)))
          have h1 := ψ.toSSetHom.natural α y
          have h2 := (ψ.toSSetHom.app n y).1.toSSetHom.natural α (JoinSimplex.right (SimplexHom.id n))
          rw [h1, ← h2]
          change (ψ.toSSetHom.app n y).1.toSSetHom.app m (JoinSimplex.right (SimplexHom.comp α (SimplexHom.id m))) =
            (ψ.toSSetHom.app n y).1.toSSetHom.app m (JoinSimplex.right (SimplexHom.comp (SimplexHom.id n) α))
          exact congrArg (fun β => (ψ.toSSetHom.app n y).1.toSSetHom.app m (JoinSimplex.right β))
            (simplexHom_ext (fun _ => rfl))
        | mid p q h b y =>
          change _ = E.toSSet.map α ((ψ.toSSetHom.app q y).1.toSSetHom.app n (JoinSimplex.mid p q h b (SimplexHom.id q)))
          have h2 := (ψ.toSSetHom.app q y).1.toSSetHom.natural α (JoinSimplex.mid p q h b (SimplexHom.id q))
          rw [← h2]
          simp only [markedJoin, ssetJoin, joinMap]
          by_cases h0 : (computeCut α (p + 1)).val = 0
          · rw [dif_pos h0, dif_pos h0]
            change (ψ.toSSetHom.app m (Y.toSSet.map _ y)).1.toSSetHom.app m (JoinSimplex.right (SimplexHom.id m)) = _
            rw [ψ.toSSetHom.natural]
            change (ψ.toSSetHom.app q y).1.toSSetHom.app m (JoinSimplex.right (SimplexHom.comp _ (SimplexHom.id m))) =
              (ψ.toSSetHom.app q y).1.toSSetHom.app m (JoinSimplex.right (SimplexHom.comp (SimplexHom.id q) _))
            exact congrArg (fun β => (ψ.toSSetHom.app q y).1.toSSetHom.app m (JoinSimplex.right β))
              (simplexHom_ext (fun _ => rfl))
          · by_cases hm : (computeCut α (p + 1)).val = m + 1
            · rw [dif_neg h0, dif_pos hm, dif_neg h0, dif_pos hm]
              dsimp only
              exact (congrArg (fun (φ : MarkedHom B E) => φ.toSSetHom.app m _) (ψ.toSSetHom.app q y).2).symm
            · rw [dif_neg h0, dif_neg hm, dif_neg h0, dif_neg hm]
              change (ψ.toSSetHom.app _ (Y.toSSet.map _ y)).1.toSSetHom.app m
                (JoinSimplex.mid _ _ _ _ (SimplexHom.id _)) = _
              rw [ψ.toSSetHom.natural]
              change (ψ.toSSetHom.app q y).1.toSSetHom.app m
                  (JoinSimplex.mid _ _ _ _ (SimplexHom.comp _ (SimplexHom.id _))) =
                (ψ.toSSetHom.app q y).1.toSSetHom.app m
                  (JoinSimplex.mid _ _ _ _ (SimplexHom.comp (SimplexHom.id q) _))
              exact congrArg (fun β => (ψ.toSSetHom.app q y).1.toSSetHom.app m (JoinSimplex.mid _ _ _ _ β))
                (simplexHom_ext (fun _ => rfl)) }
  map_marked := fun {s} hs => by
    cases s with
    | left b => exact f.map_marked hs
    | right y => exact ψ.map_marked hs
    | mid _ _ _ _ _ => exact False.elim hs

private theorem fromSliceUnder_inl {B Y E : MarkedSSet} {f : MarkedHom B E}
    (ψ : MarkedHom Y (sliceUnder f)) :
    MarkedHom.comp (fromSliceUnder ψ) (markedJoinInl B Y) = f := by
  apply markedHom_ext; intro _ _; rfl

private theorem fromSliceUnder_toSliceUnder {B Y E : MarkedSSet} {f : MarkedHom B E}
    (φ : MarkedHom (markedJoin B Y) E)
    (hφ : MarkedHom.comp φ (markedJoinInl B Y) = f) :
    fromSliceUnder (toSliceUnder φ hφ) = φ := by
  apply markedHom_ext
  intro n s
  cases s with
  | left b => exact congrArg (fun ψ => ψ.toSSetHom.app n b) hφ.symm
  | right y =>
    change φ.toSSetHom.app n (JoinSimplex.right (Y.toSSet.map (SimplexHom.id n) y)) =
      φ.toSSetHom.app n (JoinSimplex.right y)
    rw [Y.toSSet.map_id]
  | mid p q h b y =>
    change φ.toSSetHom.app n (JoinSimplex.mid p q h b (Y.toSSet.map (SimplexHom.id q) y)) =
      φ.toSSetHom.app n (JoinSimplex.mid p q h b y)
    rw [Y.toSSet.map_id]

private theorem toSliceUnder_fromSliceUnder {B Y E : MarkedSSet} {f : MarkedHom B E}
    (ψ : MarkedHom Y (sliceUnder f)) :
    toSliceUnder (fromSliceUnder ψ) (fromSliceUnder_inl ψ) = ψ := by
  apply markedHom_ext
  intro n y
  apply Subtype.ext
  apply markedHom_ext
  intro r s
  cases s with
  | left b => exact (congrArg (fun φ => φ.toSSetHom.app r b) (ψ.toSSetHom.app n y).2).symm
  | right α =>
    change (ψ.toSSetHom.app r (Y.toSSet.map α y)).1.toSSetHom.app r (JoinSimplex.right (SimplexHom.id r)) =
      (ψ.toSSetHom.app n y).1.toSSetHom.app r (JoinSimplex.right α)
    rw [ψ.toSSetHom.natural α y]
    change (ψ.toSSetHom.app n y).1.toSSetHom.app r (JoinSimplex.right (SimplexHom.comp α (SimplexHom.id r))) = _
    exact congrArg (fun β => (ψ.toSSetHom.app n y).1.toSSetHom.app r (JoinSimplex.right β))
      (simplexHom_ext (fun _ => rfl))
  | mid p q h b α =>
    change (ψ.toSSetHom.app q (Y.toSSet.map α y)).1.toSSetHom.app r (JoinSimplex.mid p q h b (SimplexHom.id q)) =
      (ψ.toSSetHom.app n y).1.toSSetHom.app r (JoinSimplex.mid p q h b α)
    rw [ψ.toSSetHom.natural α y]
    change (ψ.toSSetHom.app n y).1.toSSetHom.app r (JoinSimplex.mid p q h b (SimplexHom.comp α (SimplexHom.id q))) = _
    exact congrArg (fun β => (ψ.toSSetHom.app n y).1.toSSetHom.app r (JoinSimplex.mid p q h b β))
      (simplexHom_ext (fun _ => rfl))

/-! ## 5. Pullback-Slice Maps and Two-Sided Leibniz Lifting Equivalences -/

private def sliceOverPost {D E S : MarkedSSet} (p : MarkedHom E S) (g : MarkedHom D E) :
    MarkedHom (sliceOver g) (sliceOver (MarkedHom.comp p g)) where
  toSSetHom :=
    { app := fun _ σ =>
        ⟨MarkedHom.comp p σ.1, by
          apply markedHom_ext; intro r d
          exact congrArg (fun φ => p.toSSetHom.app r (φ.toSSetHom.app r d)) σ.2⟩
      natural := fun _ _ => Subtype.ext (markedHom_ext (fun _ _ => rfl)) }
  map_marked := fun h => p.map_marked h

private def sliceOverPre {C D E : MarkedSSet} (j : MarkedHom C D) (g : MarkedHom D E) :
    MarkedHom (sliceOver g) (sliceOver (MarkedHom.comp g j)) where
  toSSetHom :=
    { app := fun n σ =>
        ⟨MarkedHom.comp σ.1 (markedJoinMap (MarkedHom.id (MarkedSSet.flat (stdSimplex n))) j), by
          apply markedHom_ext; intro r c
          exact congrArg (fun φ => φ.toSSetHom.app r (j.toSSetHom.app r c)) σ.2⟩
      natural := fun {m n} α σ => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s <;> rfl }
  map_marked := fun h => h

private def pullbackSliceOver {C D E S : MarkedSSet} (j : MarkedHom C D) (p : MarkedHom E S)
    (g : MarkedHom D E) :
    MarkedHom (sliceOver g)
      (markedPullback
        (sliceOverPost p (MarkedHom.comp g j))
        (sliceOverPre j (MarkedHom.comp p g))) where
  toSSetHom :=
    { app := fun n σ =>
        ⟨((sliceOverPre j g).toSSetHom.app n σ, (sliceOverPost p g).toSSetHom.app n σ),
          Subtype.ext (markedHom_ext (fun _ _ => rfl))⟩
      natural := fun _ _ => Subtype.ext (Prod.ext
        (Subtype.ext (markedHom_ext (fun _ s => by cases s <;> rfl)))
        (Subtype.ext (markedHom_ext (fun _ _ => rfl)))) }
  map_marked := fun h => ⟨h, p.map_marked h⟩

private def sliceUnderPost {B E S : MarkedSSet} (p : MarkedHom E S) (f : MarkedHom B E) :
    MarkedHom (sliceUnder f) (sliceUnder (MarkedHom.comp p f)) where
  toSSetHom :=
    { app := fun _ σ =>
        ⟨MarkedHom.comp p σ.1, by
          apply markedHom_ext; intro r b
          exact congrArg (fun φ => p.toSSetHom.app r (φ.toSSetHom.app r b)) σ.2⟩
      natural := fun _ _ => Subtype.ext (markedHom_ext (fun _ _ => rfl)) }
  map_marked := fun h => p.map_marked h

private def sliceUnderPre {A B E : MarkedSSet} (i : MarkedHom A B) (f : MarkedHom B E) :
    MarkedHom (sliceUnder f) (sliceUnder (MarkedHom.comp f i)) where
  toSSetHom :=
    { app := fun n σ =>
        ⟨MarkedHom.comp σ.1 (markedJoinMap i (MarkedHom.id (MarkedSSet.flat (stdSimplex n)))), by
          apply markedHom_ext; intro r a
          exact congrArg (fun φ => φ.toSSetHom.app r (i.toSSetHom.app r a)) σ.2⟩
      natural := fun {m n} α σ => by
        apply Subtype.ext
        apply markedHom_ext
        intro r s
        cases s <;> rfl }
  map_marked := fun h => h

private def pullbackSliceUnder {A B E S : MarkedSSet} (i : MarkedHom A B) (p : MarkedHom E S)
    (f : MarkedHom B E) :
    MarkedHom (sliceUnder f)
      (markedPullback
        (sliceUnderPost p (MarkedHom.comp f i))
        (sliceUnderPre i (MarkedHom.comp p f))) where
  toSSetHom :=
    { app := fun n σ =>
        ⟨((sliceUnderPre i f).toSSetHom.app n σ, (sliceUnderPost p f).toSSetHom.app n σ),
          Subtype.ext (markedHom_ext (fun _ _ => rfl))⟩
      natural := fun _ _ => Subtype.ext (Prod.ext
        (Subtype.ext (markedHom_ext (fun _ s => by cases s <;> rfl)))
        (Subtype.ext (markedHom_ext (fun _ _ => rfl)))) }
  map_marked := fun h => ⟨h, p.map_marked h⟩

/-- Equivalence (1): LLP of `i` against `pullbackSliceOver j p g` for all `g` implies LLP of `i ⋆̂ j` against `p`. -/
private theorem llp_pushoutJoin_of_sliceOver {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (H : ∀ g : MarkedHom D E, MarkedHasLLP i (pullbackSliceOver j p g)) :
    MarkedHasLLP (pushoutJoin i j) p := by
  intro u v hcomm
  let u1 : MarkedHom (markedJoin A D) E :=
    MarkedHom.comp u (markedPushoutInl' (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let u2 : MarkedHom (markedJoin B C) E :=
    MarkedHom.comp u (markedPushoutInr' (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let g : MarkedHom D E := MarkedHom.comp u1 (markedJoinInr A D)
  have hu2_inr : MarkedHom.comp u2 (markedJoinInr B C) = MarkedHom.comp g j := by
    apply markedHom_ext
    intro n c
    exact (congrArg (u.toSSetHom.app n) (Quot.sound (SSetPushoutRel.glue (JoinSimplex.right c)))).symm
  have hv_inr : MarkedHom.comp v (markedJoinInr B D) = MarkedHom.comp p g := by
    apply markedHom_ext
    intro n d
    have h := congrArg (fun φ => φ.toSSetHom.app n (Quot.mk _ (Sum.inl (JoinSimplex.right d)))) hcomm
    exact h.symm
  let u_adj : MarkedHom A (sliceOver g) := toSliceOver u1 rfl
  let v_adj : MarkedHom B
      (markedPullback (sliceOverPost p (MarkedHom.comp g j)) (sliceOverPre j (MarkedHom.comp p g))) :=
    { toSSetHom :=
        { app := fun n b =>
            ⟨((toSliceOver u2 hu2_inr).toSSetHom.app n b, (toSliceOver v hv_inr).toSSetHom.app n b), by
              apply Subtype.ext
              apply markedHom_ext
              intro r s
              cases s with
              | left α =>
                exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.left (B.toSSet.map α b))))) hcomm
              | right c =>
                exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.right c)))) hcomm
              | mid p₀ q₀ h₀ α c =>
                exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ (B.toSSet.map α b) c)))) hcomm⟩
          natural := fun α b => Subtype.ext (Prod.ext
            ((toSliceOver u2 hu2_inr).toSSetHom.natural α b)
            ((toSliceOver v hv_inr).toSSetHom.natural α b)) }
      map_marked := fun h => ⟨(toSliceOver u2 hu2_inr).map_marked h, (toSliceOver v hv_inr).map_marked h⟩ }
  have hsq : MarkedHom.comp (pullbackSliceOver j p g) u_adj = MarkedHom.comp v_adj i := by
    apply markedHom_ext
    intro n a
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply markedHom_ext
      intro r s
      cases s with
      | left α =>
        have hgl := congrArg (u.toSSetHom.app r)
          (Quot.sound (SSetPushoutRel.glue
            (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
            (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (JoinSimplex.left (A.toSSet.map α a))))
        have hnat := i.toSSetHom.natural α a
        change u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.left (A.toSSet.map α a)))) =
          u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.left (B.toSSet.map α (i.toSSetHom.app n a)))))
        rw [← hnat]; exact hgl
      | right c =>
        exact congrArg (u.toSSetHom.app r)
          (Quot.sound (SSetPushoutRel.glue
            (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
            (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (JoinSimplex.right c)))
      | mid p₀ q₀ h₀ α c =>
        have hgl := congrArg (u.toSSetHom.app r)
          (Quot.sound (SSetPushoutRel.glue
            (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
            (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (JoinSimplex.mid p₀ q₀ h₀ (A.toSSet.map α a) c)))
        have hnat := i.toSSetHom.natural α a
        change u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ (A.toSSet.map α a) (j.toSSetHom.app q₀ c)))) =
          u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ (B.toSSet.map α (i.toSSetHom.app n a)) c)))
        rw [← hnat]; exact hgl
    · apply Subtype.ext
      apply markedHom_ext
      intro r s
      cases s with
      | left α =>
        have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.left (A.toSSet.map α a))))) hcomm
        have hnat := i.toSSetHom.natural α a
        change p.toSSetHom.app r (u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.left (A.toSSet.map α a))))) =
          v.toSSetHom.app r (JoinSimplex.left (B.toSSet.map α (i.toSSetHom.app n a)))
        rw [← hnat]; exact h1
      | right d =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.right d)))) hcomm
      | mid p₀ q₀ h₀ α d =>
        have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ (A.toSSet.map α a) d)))) hcomm
        have hnat := i.toSSetHom.natural α a
        change p.toSSetHom.app r (u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ (A.toSSet.map α a) d)))) =
          v.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ (B.toSSet.map α (i.toSSetHom.app n a)) d)
        rw [← hnat]; exact h1
  rcases H g u_adj v_adj hsq with ⟨h_adj, hh1, hh2⟩
  refine ⟨fromSliceOver h_adj, ?_, ?_⟩
  · apply markedHom_ext
    intro n x
    refine Quot.inductionOn x (fun s => ?_)
    cases s with
    | inl ad =>
      have h1 : MarkedHom.comp (fromSliceOver h_adj) (markedJoinMap i (MarkedHom.id D)) = u1 := by
        rw [← fromSliceOver_toSliceOver u1 rfl]
        apply markedHom_ext
        intro r t
        cases t with
        | left a =>
          have ha := congrArg (fun φ => φ.toSSetHom.app r a) hh1
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.left (SimplexHom.id r))) ha
        | right d => rfl
        | mid p₀ q₀ h₀ a d =>
          have ha := congrArg (fun φ => φ.toSSetHom.app p₀ a) hh1
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ (SimplexHom.id p₀) d)) ha
      exact congrArg (fun φ => φ.toSSetHom.app n ad) h1
    | inr bc =>
      have h2 : MarkedHom.comp (fromSliceOver h_adj) (markedJoinMap (MarkedHom.id B) j) = u2 := by
        rw [← fromSliceOver_toSliceOver u2 hu2_inr]
        apply markedHom_ext
        intro r t
        cases t with
        | left b =>
          have hb := congrArg (fun φ => (φ.toSSetHom.app r b).1.1) hh2
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.left (SimplexHom.id r))) hb
        | right c => rfl
        | mid p₀ q₀ h₀ b c =>
          have hb := congrArg (fun φ => (φ.toSSetHom.app p₀ b).1.1) hh2
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ (SimplexHom.id p₀) c)) hb
      exact congrArg (fun φ => φ.toSSetHom.app n bc) h2
  · rw [← fromSliceOver_toSliceOver v hv_inr]
    apply markedHom_ext
    intro r t
    cases t with
    | left b =>
      have hb := congrArg (fun φ => (φ.toSSetHom.app r b).1.2) hh2
      exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.left (SimplexHom.id r))) hb
    | right d => rfl
    | mid p₀ q₀ h₀ b d =>
      have hb := congrArg (fun φ => (φ.toSSetHom.app p₀ b).1.2) hh2
      exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ (SimplexHom.id p₀) d)) hb

/-- Equivalence (2): LLP of `i ⋆̂ j` against `p` implies LLP of `i` against `pullbackSliceOver j p g`. -/
private theorem llp_sliceOver_of_pushoutJoin {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (H : MarkedHasLLP (pushoutJoin i j) p) (g : MarkedHom D E) :
    MarkedHasLLP i (pullbackSliceOver j p g) := by
  intro u_adj v_adj hsq
  let v1 : MarkedHom B (sliceOver (MarkedHom.comp g j)) :=
    { toSSetHom :=
        { app := fun n b => (v_adj.toSSetHom.app n b).1.1
          natural := fun α b => congrArg (fun q => q.1.1) (v_adj.toSSetHom.natural α b) }
      map_marked := fun h => (v_adj.map_marked h).1 }
  let v2 : MarkedHom B (sliceOver (MarkedHom.comp p g)) :=
    { toSSetHom :=
        { app := fun n b => (v_adj.toSSetHom.app n b).1.2
          natural := fun α b => congrArg (fun q => q.1.2) (v_adj.toSSetHom.natural α b) }
      map_marked := fun h => (v_adj.map_marked h).2 }
  let u1 : MarkedHom (markedJoin A D) E := fromSliceOver u_adj
  let u2 : MarkedHom (markedJoin B C) E := fromSliceOver v1
  let w : MarkedHom (markedJoin B D) S := fromSliceOver v2
  have hu_comm :
      MarkedHom.comp u1 (markedJoinMap (MarkedHom.id A) j) =
      MarkedHom.comp u2 (markedJoinMap i (MarkedHom.id C)) := by
    apply markedHom_ext
    intro n s
    cases s with
    | left a =>
      have ha := congrArg (fun φ => (φ.toSSetHom.app n a).1.1) hsq
      exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.left (SimplexHom.id n))) ha
    | right c => rfl
    | mid p₀ q₀ h₀ a c =>
      have ha := congrArg (fun φ => (φ.toSSetHom.app p₀ a).1.1) hsq
      exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.mid p₀ q₀ h₀ (SimplexHom.id p₀) c)) ha
  let u : MarkedHom (markedPushout (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C))) E :=
    markedPushoutDesc u1 u2 hu_comm
  have hp_comm : MarkedHom.comp p u = MarkedHom.comp w (pushoutJoin i j) := by
    apply markedHom_ext
    intro n x
    refine Quot.inductionOn x (fun s => ?_)
    cases s with
    | inl ad =>
      cases ad with
      | left a =>
        have ha := congrArg (fun φ => (φ.toSSetHom.app n a).1.2) hsq
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.left (SimplexHom.id n))) ha
      | right d => rfl
      | mid p₀ q₀ h₀ a d =>
        have ha := congrArg (fun φ => (φ.toSSetHom.app p₀ a).1.2) hsq
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.mid p₀ q₀ h₀ (SimplexHom.id p₀) d)) ha
    | inr bc =>
      cases bc with
      | left b =>
        have hb := (v_adj.toSSetHom.app n b).2
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.left (SimplexHom.id n))) hb
      | right c => rfl
      | mid p₀ q₀ h₀ b c =>
        have hb := (v_adj.toSSetHom.app p₀ b).2
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.mid p₀ q₀ h₀ (SimplexHom.id p₀) c)) hb
  rcases H u w hp_comm with ⟨h, hh1, hh2⟩
  have hh_inr : MarkedHom.comp h (markedJoinInr B D) = g := by
    apply markedHom_ext
    intro n d
    have h1 := congrArg (fun φ => φ.toSSetHom.app n (Quot.mk _ (Sum.inl (JoinSimplex.right d)))) hh1
    exact h1
  refine ⟨toSliceOver h hh_inr, ?_, ?_⟩
  · rw [← toSliceOver_fromSliceOver u_adj]
    apply markedHom_ext
    intro n a
    apply Subtype.ext
    apply markedHom_ext
    intro r s
    cases s with
    | left α =>
      have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.left (A.toSSet.map α a))))) hh1
      have hnat := i.toSSetHom.natural α a
      change h.toSSetHom.app r (JoinSimplex.left (B.toSSet.map α (i.toSSetHom.app n a))) =
        u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.left (A.toSSet.map α a))))
      rw [← hnat]; exact h1
    | right d =>
      exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.right d)))) hh1
    | mid p₀ q₀ h₀ α d =>
      have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ (A.toSSet.map α a) d)))) hh1
      have hnat := i.toSSetHom.natural α a
      change h.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ (B.toSSet.map α (i.toSSetHom.app n a)) d) =
        u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ (A.toSSet.map α a) d)))
      rw [← hnat]; exact h1
  · apply markedHom_ext
    intro n b
    apply Subtype.ext
    apply Prod.ext
    · have hv1 := congrArg (fun φ => φ.toSSetHom.app n b) (toSliceOver_fromSliceOver v1)
      change _ = v1.toSSetHom.app n b
      rw [← hv1]
      apply Subtype.ext
      apply markedHom_ext
      intro r s
      cases s with
      | left α =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.left (B.toSSet.map α b))))) hh1
      | right c =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.right c)))) hh1
      | mid p₀ q₀ h₀ α c =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ (B.toSSet.map α b) c)))) hh1
    · have hv2 := congrArg (fun φ => φ.toSSetHom.app n b) (toSliceOver_fromSliceOver v2)
      change _ = v2.toSSetHom.app n b
      rw [← hv2]
      apply Subtype.ext
      apply markedHom_ext
      intro r s
      exact congrArg (fun φ => φ.toSSetHom.app r
        ((markedJoinMap (yonedaMarked b) (MarkedHom.id D)).toSSetHom.app r s)) hh2

/-- Equivalence (3): LLP of `j` against `pullbackSliceUnder i p f` for all `f` implies LLP of `i ⋆̂ j` against `p`. -/
private theorem llp_pushoutJoin_of_sliceUnder {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (H : ∀ f : MarkedHom B E, MarkedHasLLP j (pullbackSliceUnder i p f)) :
    MarkedHasLLP (pushoutJoin i j) p := by
  intro u v hcomm
  let u1 : MarkedHom (markedJoin A D) E :=
    MarkedHom.comp u (markedPushoutInl' (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let u2 : MarkedHom (markedJoin B C) E :=
    MarkedHom.comp u (markedPushoutInr' (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let f : MarkedHom B E := MarkedHom.comp u2 (markedJoinInl B C)
  have hu1_inl : MarkedHom.comp u1 (markedJoinInl A D) = MarkedHom.comp f i := by
    apply markedHom_ext
    intro n a
    exact congrArg (u.toSSetHom.app n)
      (Quot.sound (SSetPushoutRel.glue
        (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
        (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (JoinSimplex.left a)))
  have hv_inl : MarkedHom.comp v (markedJoinInl B D) = MarkedHom.comp p f := by
    apply markedHom_ext
    intro n b
    have h := congrArg (fun φ => φ.toSSetHom.app n (Quot.mk _ (Sum.inr (JoinSimplex.left b)))) hcomm
    exact h.symm
  let u_adj : MarkedHom C (sliceUnder f) := toSliceUnder u2 rfl
  let v_adj : MarkedHom D
      (markedPullback (sliceUnderPost p (MarkedHom.comp f i)) (sliceUnderPre i (MarkedHom.comp p f))) :=
    { toSSetHom :=
        { app := fun n d =>
            ⟨((toSliceUnder u1 hu1_inl).toSSetHom.app n d, (toSliceUnder v hv_inl).toSSetHom.app n d), by
              apply Subtype.ext
              apply markedHom_ext
              intro r s
              cases s with
              | left a =>
                exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.left a)))) hcomm
              | right α =>
                exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.right (D.toSSet.map α d))))) hcomm
              | mid p₀ q₀ h₀ a α =>
                exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ a (D.toSSet.map α d))))) hcomm⟩
          natural := fun α d => Subtype.ext (Prod.ext
            ((toSliceUnder u1 hu1_inl).toSSetHom.natural α d)
            ((toSliceUnder v hv_inl).toSSetHom.natural α d)) }
      map_marked := fun h => ⟨(toSliceUnder u1 hu1_inl).map_marked h, (toSliceUnder v hv_inl).map_marked h⟩ }
  have hsq : MarkedHom.comp (pullbackSliceUnder i p f) u_adj = MarkedHom.comp v_adj j := by
    apply markedHom_ext
    intro n c
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply markedHom_ext
      intro r s
      cases s with
      | left a =>
        exact (congrArg (u.toSSetHom.app r)
          (Quot.sound (SSetPushoutRel.glue
            (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
            (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (JoinSimplex.left a)))).symm
      | right α =>
        have hgl := (congrArg (u.toSSetHom.app r)
          (Quot.sound (SSetPushoutRel.glue
            (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
            (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (JoinSimplex.right (C.toSSet.map α c))))).symm
        have hnat := j.toSSetHom.natural α c
        change u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.right (C.toSSet.map α c)))) =
          u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.right (D.toSSet.map α (j.toSSetHom.app n c)))))
        rw [← hnat]; exact hgl
      | mid p₀ q₀ h₀ a α =>
        have hgl := (congrArg (u.toSSetHom.app r)
          (Quot.sound (SSetPushoutRel.glue
            (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
            (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (JoinSimplex.mid p₀ q₀ h₀ a (C.toSSet.map α c))))).symm
        have hnat := j.toSSetHom.natural α c
        change u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ (i.toSSetHom.app p₀ a) (C.toSSet.map α c)))) =
          u.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ a (D.toSSet.map α (j.toSSetHom.app n c)))))
        rw [← hnat]; exact hgl
    · apply Subtype.ext
      apply markedHom_ext
      intro r s
      cases s with
      | left b =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.left b)))) hcomm
      | right α =>
        have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.right (C.toSSet.map α c))))) hcomm
        have hnat := j.toSSetHom.natural α c
        change p.toSSetHom.app r (u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.right (C.toSSet.map α c))))) =
          v.toSSetHom.app r (JoinSimplex.right (D.toSSet.map α (j.toSSetHom.app n c)))
        rw [← hnat]; exact h1
      | mid p₀ q₀ h₀ b α =>
        have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ b (C.toSSet.map α c))))) hcomm
        have hnat := j.toSSetHom.natural α c
        change p.toSSetHom.app r (u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ b (C.toSSet.map α c))))) =
          v.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ b (D.toSSet.map α (j.toSSetHom.app n c)))
        rw [← hnat]; exact h1
  rcases H f u_adj v_adj hsq with ⟨h_adj, hh1, hh2⟩
  refine ⟨fromSliceUnder h_adj, ?_, ?_⟩
  · apply markedHom_ext
    intro n x
    refine Quot.inductionOn x (fun s => ?_)
    cases s with
    | inl ad =>
      have h1 : MarkedHom.comp (fromSliceUnder h_adj) (markedJoinMap i (MarkedHom.id D)) = u1 := by
        rw [← fromSliceUnder_toSliceUnder u1 hu1_inl]
        apply markedHom_ext
        intro r t
        cases t with
        | left a => rfl
        | right d =>
          have hd := congrArg (fun φ => (φ.toSSetHom.app r d).1.1) hh2
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.right (SimplexHom.id r))) hd
        | mid p₀ q₀ h₀ a d =>
          have hd := congrArg (fun φ => (φ.toSSetHom.app q₀ d).1.1) hh2
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ a (SimplexHom.id q₀))) hd
      exact congrArg (fun φ => φ.toSSetHom.app n ad) h1
    | inr bc =>
      have h2 : MarkedHom.comp (fromSliceUnder h_adj) (markedJoinMap (MarkedHom.id B) j) = u2 := by
        rw [← fromSliceUnder_toSliceUnder u2 rfl]
        apply markedHom_ext
        intro r t
        cases t with
        | left b => rfl
        | right c =>
          have hc := congrArg (fun φ => φ.toSSetHom.app r c) hh1
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.right (SimplexHom.id r))) hc
        | mid p₀ q₀ h₀ b c =>
          have hc := congrArg (fun φ => φ.toSSetHom.app q₀ c) hh1
          exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ b (SimplexHom.id q₀))) hc
      exact congrArg (fun φ => φ.toSSetHom.app n bc) h2
  · rw [← fromSliceUnder_toSliceUnder v hv_inl]
    apply markedHom_ext
    intro r t
    cases t with
    | left b => rfl
    | right d =>
      have hd := congrArg (fun φ => (φ.toSSetHom.app r d).1.2) hh2
      exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.right (SimplexHom.id r))) hd
    | mid p₀ q₀ h₀ b d =>
      have hd := congrArg (fun φ => (φ.toSSetHom.app q₀ d).1.2) hh2
      exact congrArg (fun σ => σ.1.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ b (SimplexHom.id q₀))) hd

/-- Equivalence (4): LLP of `i ⋆̂ j` against `p` implies LLP of `j` against `pullbackSliceUnder i p f`. -/
private theorem llp_sliceUnder_of_pushoutJoin {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (H : MarkedHasLLP (pushoutJoin i j) p) (f : MarkedHom B E) :
    MarkedHasLLP j (pullbackSliceUnder i p f) := by
  intro u_adj v_adj hsq
  let v1 : MarkedHom D (sliceUnder (MarkedHom.comp f i)) :=
    { toSSetHom :=
        { app := fun n d => (v_adj.toSSetHom.app n d).1.1
          natural := fun α d => congrArg (fun q => q.1.1) (v_adj.toSSetHom.natural α d) }
      map_marked := fun h => (v_adj.map_marked h).1 }
  let v2 : MarkedHom D (sliceUnder (MarkedHom.comp p f)) :=
    { toSSetHom :=
        { app := fun n d => (v_adj.toSSetHom.app n d).1.2
          natural := fun α d => congrArg (fun q => q.1.2) (v_adj.toSSetHom.natural α d) }
      map_marked := fun h => (v_adj.map_marked h).2 }
  let u1 : MarkedHom (markedJoin A D) E := fromSliceUnder v1
  let u2 : MarkedHom (markedJoin B C) E := fromSliceUnder u_adj
  let w : MarkedHom (markedJoin B D) S := fromSliceUnder v2
  have hu_comm :
      MarkedHom.comp u1 (markedJoinMap (MarkedHom.id A) j) =
      MarkedHom.comp u2 (markedJoinMap i (MarkedHom.id C)) := by
    apply markedHom_ext
    intro n s
    cases s with
    | left a => rfl
    | right c =>
      have hc := congrArg (fun φ => (φ.toSSetHom.app n c).1.1) hsq
      exact (congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.right (SimplexHom.id n))) hc).symm
    | mid p₀ q₀ h₀ a c =>
      have hc := congrArg (fun φ => (φ.toSSetHom.app q₀ c).1.1) hsq
      exact (congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.mid p₀ q₀ h₀ a (SimplexHom.id q₀))) hc).symm
  let u : MarkedHom (markedPushout (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C))) E :=
    markedPushoutDesc u1 u2 hu_comm
  have hp_comm : MarkedHom.comp p u = MarkedHom.comp w (pushoutJoin i j) := by
    apply markedHom_ext
    intro n x
    refine Quot.inductionOn x (fun s => ?_)
    cases s with
    | inl ad =>
      cases ad with
      | left a => rfl
      | right d =>
        have hd := (v_adj.toSSetHom.app n d).2
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.right (SimplexHom.id n))) hd
      | mid p₀ q₀ h₀ a d =>
        have hd := (v_adj.toSSetHom.app q₀ d).2
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.mid p₀ q₀ h₀ a (SimplexHom.id q₀))) hd
    | inr bc =>
      cases bc with
      | left b => rfl
      | right c =>
        have hc := congrArg (fun φ => (φ.toSSetHom.app n c).1.2) hsq
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.right (SimplexHom.id n))) hc
      | mid p₀ q₀ h₀ b c =>
        have hc := congrArg (fun φ => (φ.toSSetHom.app q₀ c).1.2) hsq
        exact congrArg (fun σ => σ.1.toSSetHom.app n (JoinSimplex.mid p₀ q₀ h₀ b (SimplexHom.id q₀))) hc
  rcases H u w hp_comm with ⟨h, hh1, hh2⟩
  have hh_inl : MarkedHom.comp h (markedJoinInl B D) = f := by
    apply markedHom_ext
    intro n b
    exact congrArg (fun φ => φ.toSSetHom.app n (Quot.mk _ (Sum.inr (JoinSimplex.left b)))) hh1
  refine ⟨toSliceUnder h hh_inl, ?_, ?_⟩
  · rw [← toSliceUnder_fromSliceUnder u_adj]
    apply markedHom_ext
    intro n c
    apply Subtype.ext
    apply markedHom_ext
    intro r s
    cases s with
    | left b =>
      exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.left b)))) hh1
    | right α =>
      have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.right (C.toSSet.map α c))))) hh1
      have hnat := j.toSSetHom.natural α c
      change h.toSSetHom.app r (JoinSimplex.right (D.toSSet.map α (j.toSSetHom.app n c))) =
        u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.right (C.toSSet.map α c))))
      rw [← hnat]; exact h1
    | mid p₀ q₀ h₀ b α =>
      have h1 := congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ b (C.toSSet.map α c))))) hh1
      have hnat := j.toSSetHom.natural α c
      change h.toSSetHom.app r (JoinSimplex.mid p₀ q₀ h₀ b (D.toSSet.map α (j.toSSetHom.app n c))) =
        u.toSSetHom.app r (Quot.mk _ (Sum.inr (JoinSimplex.mid p₀ q₀ h₀ b (C.toSSet.map α c))))
      rw [← hnat]; exact h1
  · apply markedHom_ext
    intro n d
    apply Subtype.ext
    apply Prod.ext
    · have hv1 := congrArg (fun φ => φ.toSSetHom.app n d) (toSliceUnder_fromSliceUnder v1)
      change _ = v1.toSSetHom.app n d
      rw [← hv1]
      apply Subtype.ext
      apply markedHom_ext
      intro r s
      cases s with
      | left a =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.left a)))) hh1
      | right α =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.right (D.toSSet.map α d))))) hh1
      | mid p₀ q₀ h₀ a α =>
        exact congrArg (fun φ => φ.toSSetHom.app r (Quot.mk _ (Sum.inl (JoinSimplex.mid p₀ q₀ h₀ a (D.toSSet.map α d))))) hh1
    · have hv2 := congrArg (fun φ => φ.toSSetHom.app n d) (toSliceUnder_fromSliceUnder v2)
      change _ = v2.toSSetHom.app n d
      rw [← hv2]
      apply Subtype.ext
      apply markedHom_ext
      intro r s
      exact congrArg (fun φ => φ.toSSetHom.app r
        ((markedJoinMap (MarkedHom.id B) (yonedaMarked d)).toSSetHom.app r s)) hh2

/-! ## 6. Base Case Lemmas: Identity-on-Underlying-SSet and Horn-Boundary Pushout-Joins -/

/-- Base case lemma 1: If `j` is the identity on underlying simplicial sets (e.g. `(Δ¹)♭ ↪ (Δ¹)♯`),
then `i ⋆̂ j` is an isomorphism in `MarkedSSet`, hence has the LLP against every `p`. -/
private theorem llp_pushoutJoin_id_right {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (hCD : C.toSSet = D.toSSet)
    (hj : ∀ (n : Nat) (c : C.toSSet.obj n), hCD ▸ c = j.toSSetHom.app n c) :
    MarkedHasLLP (pushoutJoin i j) p := by
  cases C with
  | mk Cs Cm Cdeg =>
    cases D with
    | mk Ds Dm Ddeg =>
      dsimp only at hCD
      subst hCD
      have hj_eq : j.toSSetHom = SSetHom.id Cs := ssetHom_ext (fun n c => (hj n c).symm)
      intro u v hcomm
      let u1 := MarkedHom.comp u (markedPushoutInl' (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id ⟨Cs, Cm, Cdeg⟩)))
      let u2 := MarkedHom.comp u (markedPushoutInr' (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id ⟨Cs, Cm, Cdeg⟩)))
      let h : MarkedHom (markedJoin B ⟨Cs, Dm, Ddeg⟩) E :=
        { toSSetHom := u2.toSSetHom
          map_marked := fun {s} hs => by
            cases s with
            | left b => exact u2.map_marked hs
            | right d =>
              have hgl : u1.toSSetHom.app 1 (JoinSimplex.right (j.toSSetHom.app 1 d)) =
                  u2.toSSetHom.app 1 (JoinSimplex.right d) :=
                congrArg (u.toSSetHom.app 1)
                  (Quot.sound (SSetPushoutRel.glue
                    (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
                    (g := (markedJoinMap i (MarkedHom.id ⟨Cs, Cm, Cdeg⟩)).toSSetHom)
                    (JoinSimplex.right d)))
              rw [hj_eq] at hgl
              rw [← hgl]
              exact u1.map_marked hs
            | mid _ _ _ _ _ => exact False.elim hs }
      refine ⟨h, ?_, ?_⟩
      · apply markedHom_ext
        intro n x
        refine Quot.inductionOn x (fun s => ?_)
        cases s with
        | inl ad =>
          have hgl : u1.toSSetHom.app n ((markedJoinMap (MarkedHom.id A) j).toSSetHom.app n ad) =
              u2.toSSetHom.app n ((markedJoinMap i (MarkedHom.id ⟨Cs, Cm, Cdeg⟩)).toSSetHom.app n ad) :=
            congrArg (u.toSSetHom.app n) (Quot.sound (SSetPushoutRel.glue ad))
          have hjd : (markedJoinMap (MarkedHom.id A) j).toSSetHom.app n ad = ad := by
            cases ad with
            | left a => rfl
            | right d => exact congrArg JoinSimplex.right (congrArg (fun φ => φ.app n d) hj_eq)
            | mid p q h₀ a d => exact congrArg (JoinSimplex.mid p q h₀ a) (congrArg (fun φ => φ.app q d) hj_eq)
          rw [hjd] at hgl
          exact hgl.symm
        | inr bc =>
          change u2.toSSetHom.app n ((markedJoinMap (MarkedHom.id B) j).toSSetHom.app n bc) = u2.toSSetHom.app n bc
          have hjb : (markedJoinMap (MarkedHom.id B) j).toSSetHom.app n bc = bc := by
            cases bc with
            | left b => rfl
            | right c => exact congrArg JoinSimplex.right (congrArg (fun φ => φ.app n c) hj_eq)
            | mid p q h₀ b c => exact congrArg (JoinSimplex.mid p q h₀ b) (congrArg (fun φ => φ.app q c) hj_eq)
          rw [hjb]
      · apply markedHom_ext
        intro n bd
        have h1 := congrArg (fun φ => φ.toSSetHom.app n (Quot.mk _ (Sum.inr bd))) hcomm
        have hjb : (markedJoinMap (MarkedHom.id B) j).toSSetHom.app n bd = bd := by
          cases bd with
          | left b => rfl
          | right d => exact congrArg JoinSimplex.right (congrArg (fun φ => φ.app n d) hj_eq)
          | mid p q h₀ b d => exact congrArg (JoinSimplex.mid p q h₀ b) (congrArg (fun φ => φ.app q d) hj_eq)
        change p.toSSetHom.app n (u2.toSSetHom.app n bd) = v.toSSetHom.app n bd
        exact h1.trans (congrArg (v.toSSetHom.app n) hjb)

/-- Base case lemma 2: If `i` is the identity on underlying simplicial sets (covers Generators (3) & (4))
and `i` has LLP against `p`, then `i ⋆̂ j` has LLP against `p` for every `j`. -/
private theorem llp_pushoutJoin_id_left {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (hAB : A.toSSet = B.toSSet)
    (hi : ∀ (n : Nat) (a : A.toSSet.obj n), hAB ▸ a = i.toSSetHom.app n a)
    (hLLP : MarkedHasLLP i p) :
    MarkedHasLLP (pushoutJoin i j) p := by
  cases A with
  | mk As Am Adeg =>
    cases B with
    | mk Bs Bm Bdeg =>
      dsimp only at hAB
      subst hAB
      have hi_eq : i.toSSetHom = SSetHom.id As := ssetHom_ext (fun n a => (hi n a).symm)
      intro u v hcomm
      let u1 := MarkedHom.comp u (markedPushoutInl' (markedJoinMap (MarkedHom.id ⟨As, Am, Adeg⟩) j) (markedJoinMap i (MarkedHom.id C)))
      let u2 := MarkedHom.comp u (markedPushoutInr' (markedJoinMap (MarkedHom.id ⟨As, Am, Adeg⟩) j) (markedJoinMap i (MarkedHom.id C)))
      have hu1_inl_marked : ∀ {b : As.obj 1}, Bm b → E.isMarked (u1.toSSetHom.app 1 (JoinSimplex.left b)) := by
        intro b hb
        let u0 : MarkedHom ⟨As, Am, Adeg⟩ E := MarkedHom.comp u1 (markedJoinInl ⟨As, Am, Adeg⟩ D)
        let v0 : MarkedHom ⟨As, Bm, Bdeg⟩ S := MarkedHom.comp v (markedJoinInl ⟨As, Bm, Bdeg⟩ D)
        have hsq0 : MarkedHom.comp p u0 = MarkedHom.comp v0 i := by
          apply markedHom_ext
          intro n a
          exact congrArg (fun φ => φ.toSSetHom.app n (Quot.mk _ (Sum.inl (JoinSimplex.left a)))) hcomm
        rcases hLLP u0 v0 hsq0 with ⟨h0, hh0, _⟩
        have heq : h0.toSSetHom.app 1 b = u1.toSSetHom.app 1 (JoinSimplex.left b) := by
          have h := congrArg (fun φ => φ.toSSetHom.app 1 b) hh0
          have hib : i.toSSetHom.app 1 b = b := congrArg (fun φ => φ.app 1 b) hi_eq
          change h0.toSSetHom.app 1 (i.toSSetHom.app 1 b) = u1.toSSetHom.app 1 (JoinSimplex.left b) at h
          rw [hib] at h
          exact h
        rw [← heq]
        exact h0.map_marked hb
      let h : MarkedHom (markedJoin ⟨As, Bm, Bdeg⟩ D) E :=
        { toSSetHom := u1.toSSetHom
          map_marked := fun {s} hs => by
            cases s with
            | left b => exact hu1_inl_marked hs
            | right d => exact u1.map_marked hs
            | mid _ _ _ _ _ => exact False.elim hs }
      refine ⟨h, ?_, ?_⟩
      · apply markedHom_ext
        intro n x
        refine Quot.inductionOn x (fun s => ?_)
        cases s with
        | inl ad =>
          change u1.toSSetHom.app n ((markedJoinMap i (MarkedHom.id D)).toSSetHom.app n ad) = u1.toSSetHom.app n ad
          have hid : (markedJoinMap i (MarkedHom.id D)).toSSetHom.app n ad = ad := by
            cases ad with
            | left a => exact congrArg JoinSimplex.left (congrArg (fun φ => φ.app n a) hi_eq)
            | right d => rfl
            | mid p q h₀ a d => exact congrArg (fun z => JoinSimplex.mid p q h₀ z d) (congrArg (fun φ => φ.app p a) hi_eq)
          rw [hid]
        | inr bc =>
          have hgl : u1.toSSetHom.app n ((markedJoinMap (MarkedHom.id ⟨As, Am, Adeg⟩) j).toSSetHom.app n bc) =
              u2.toSSetHom.app n ((markedJoinMap i (MarkedHom.id C)).toSSetHom.app n bc) :=
            congrArg (u.toSSetHom.app n) (Quot.sound (SSetPushoutRel.glue bc))
          have hic : (markedJoinMap i (MarkedHom.id C)).toSSetHom.app n bc = bc := by
            cases bc with
            | left b => exact congrArg JoinSimplex.left (congrArg (fun φ => φ.app n b) hi_eq)
            | right c => rfl
            | mid p q h₀ b c => exact congrArg (fun z => JoinSimplex.mid p q h₀ z c) (congrArg (fun φ => φ.app p b) hi_eq)
          rw [hic] at hgl
          exact hgl
      · apply markedHom_ext
        intro n bd
        have h1 := congrArg (fun φ => φ.toSSetHom.app n (Quot.mk _ (Sum.inl bd))) hcomm
        have hid : (markedJoinMap i (MarkedHom.id D)).toSSetHom.app n bd = bd := by
          cases bd with
          | left b => exact congrArg JoinSimplex.left (congrArg (fun φ => φ.app n b) hi_eq)
          | right d => rfl
          | mid p q h₀ b d => exact congrArg (fun z => JoinSimplex.mid p q h₀ z d) (congrArg (fun φ => φ.app p b) hi_eq)
        change p.toSSetHom.app n (u1.toSSetHom.app n bd) = v.toSSetHom.app n bd
        exact h1.trans (congrArg (v.toSSetHom.app n) hid)

/-! ## 7. The Simplicial Isomorphism `Δⁿ ⋆ Δᵐ ≅ Δ^{n+m+1}` and Horn-Boundary Pushout-Join -/

/-- Forward map `Δⁿ ⋆ Δᵐ → Δ^{n+m+1}`. -/
private def joinDeltaFwd (n m : Nat) :
    SSetHom (ssetJoin (stdSimplex n) (stdSimplex m)) (stdSimplex (n + m + 1)) where
  app := fun r s =>
    match s with
    | JoinSimplex.left α =>
      { toFun := fun i => ⟨(α.toFun i).val, by have := (α.toFun i).isLt; omega⟩
        monotone := fun hij => α.monotone hij }
    | JoinSimplex.right β =>
      { toFun := fun i => ⟨n + 1 + (β.toFun i).val, by have := (β.toFun i).isLt; omega⟩
        monotone := fun hij => Nat.add_le_add_left (β.monotone hij) (n + 1) }
    | JoinSimplex.mid p q h α β =>
      { toFun := fun i =>
          if hi : i.val ≤ p then
            ⟨(α.toFun ⟨i.val, by omega⟩).val, by have := (α.toFun ⟨i.val, by omega⟩).isLt; omega⟩
          else
            ⟨n + 1 + (β.toFun ⟨i.val - (p + 1), by omega⟩).val,
              by have := (β.toFun ⟨i.val - (p + 1), by omega⟩).isLt; omega⟩
        monotone := fun {i j} hij => by
          by_cases hi : i.val ≤ p <;> by_cases hj : j.val ≤ p
          · simp only [dif_pos hi, dif_pos hj]
            exact α.monotone hij
          · simp only [dif_pos hi, dif_neg hj]
            have := (α.toFun ⟨i.val, by omega⟩).isLt
            omega
          · omega
          · simp only [dif_neg hi, dif_neg hj]
            have hsub : i.val - (p + 1) ≤ j.val - (p + 1) := Nat.sub_le_sub_right hij (p + 1)
            exact Nat.add_le_add_left (β.monotone hsub) (n + 1) }
  natural := fun {r₁ r₂} f s => by
    apply simplexHom_ext
    intro i
    cases s with
    | left α => rfl
    | right β => rfl
    | mid p q h α β =>
      simp only [ssetJoin, joinMap, stdSimplex, SimplexHom.comp]
      by_cases h0 : (computeCut f (p + 1)).val = 0
      · rw [dif_pos h0]
        have hge : ¬ (f.toFun i).val ≤ p := by
          intro hle
          have := ((computeCut f (p + 1)).lt_iff i).mp (by omega)
          omega
        dsimp only [restrictRight]
        rw [dif_neg hge]
        exact congrArg (fun idx => n + 1 + (β.toFun idx).val)
          (Fin.ext (by
            dsimp only
            exact congrArg (fun j => (f.toFun j).val - (p + 1)) (Fin.ext (Nat.zero_add _))))
      · by_cases hm : (computeCut f (p + 1)).val = r₁ + 1
        · rw [dif_neg h0, dif_pos hm]
          have hle : (f.toFun i).val ≤ p := by
            have := ((computeCut f (p + 1)).lt_iff i).mpr (by omega)
            omega
          dsimp only [restrictLeft]
          rw [dif_pos hle]
        · rw [dif_neg h0, dif_neg hm]
          by_cases hi : i.val ≤ (computeCut f (p + 1)).val - 1
          · have hle : (f.toFun i).val ≤ p := by
              have := ((computeCut f (p + 1)).lt_iff i).mpr (by omega)
              omega
            dsimp only
            rw [dif_pos hi, dif_pos hle]
            rfl
          · have hge : ¬ (f.toFun i).val ≤ p := by
              intro hle
              have := ((computeCut f (p + 1)).lt_iff i).mp (by omega)
              omega
            dsimp only
            rw [dif_neg hi, dif_neg hge]
            dsimp only [restrictRight]
            have hcut := (computeCut f (p + 1)).le
            exact congrArg (fun idx => n + 1 + (β.toFun idx).val)
              (Fin.ext (by
                dsimp only
                exact congrArg (fun j => (f.toFun j).val - (p + 1)) (Fin.ext (by dsimp only; omega))))

/-- Inverse map `Δ^{n+m+1} → Δⁿ ⋆ Δᵐ`, defined directly via `joinMap` on the top simplex. -/
private def joinDeltaInv (n m : Nat) :
    SSetHom (stdSimplex (n + m + 1)) (ssetJoin (stdSimplex n) (stdSimplex m)) where
  app := fun _ γ =>
    (ssetJoin (stdSimplex n) (stdSimplex m)).map γ
      (JoinSimplex.mid n m rfl (SimplexHom.id n) (SimplexHom.id m))
  natural := fun f γ =>
    (ssetJoin (stdSimplex n) (stdSimplex m)).map_comp f γ
      (JoinSimplex.mid n m rfl (SimplexHom.id n) (SimplexHom.id m))

private theorem joinDeltaFwd_inv (n m : Nat) :
    SSetHom.comp (joinDeltaFwd n m) (joinDeltaInv n m) = SSetHom.id (stdSimplex (n + m + 1)) := by
  apply ssetHom_ext
  intro r γ
  apply simplexHom_ext
  intro i
  change (((joinDeltaFwd n m).app r ((joinDeltaInv n m).app r γ)).toFun i).val = (γ.toFun i).val
  have htop : (joinDeltaFwd n m).app (n + m + 1)
      (JoinSimplex.mid n m rfl (SimplexHom.id n) (SimplexHom.id m)) = SimplexHom.id (n + m + 1) := by
    apply simplexHom_ext
    intro j
    dsimp only [joinDeltaFwd, SimplexHom.id]
    by_cases hj : j.val ≤ n
    · rw [dif_pos hj]
    · rw [dif_neg hj]; dsimp only; omega
  have hnat := (joinDeltaFwd n m).natural γ (JoinSimplex.mid n m rfl (SimplexHom.id n) (SimplexHom.id m))
  have heq : (joinDeltaFwd n m).app r ((joinDeltaInv n m).app r γ) = γ := by
    change (joinDeltaFwd n m).app r ((ssetJoin (stdSimplex n) (stdSimplex m)).map γ
      (JoinSimplex.mid n m rfl (SimplexHom.id n) (SimplexHom.id m))) = γ
    rw [hnat, htop]
    exact simplexHom_ext (fun _ => rfl)
  exact congrArg (fun φ => (φ.toFun i).val) heq

private theorem joinDeltaInv_fwd (n m : Nat) :
    SSetHom.comp (joinDeltaInv n m) (joinDeltaFwd n m) =
    SSetHom.id (ssetJoin (stdSimplex n) (stdSimplex m)) := by
  apply ssetHom_ext
  intro r s
  have cutUnique : ∀ (γ : SimplexHom r (n + m + 1)) (c k : Nat), k ≤ r + 1 →
      (∀ i : Fin (r + 1), (γ.toFun i).val < c ↔ i.val < k) → (computeCut γ c).val = k := by
    intro γ c k hk h
    have hle := (computeCut γ c).le
    by_cases hlt : (computeCut γ c).val < k
    · let idx : Fin (r + 1) := ⟨(computeCut γ c).val, by omega⟩
      have h1 := (h idx).mpr hlt
      have h2 := ((computeCut γ c).lt_iff idx).mp h1
      dsimp [idx] at h2; omega
    · by_cases hgt : k < (computeCut γ c).val
      · let idx : Fin (r + 1) := ⟨k, by omega⟩
        have h1 := ((computeCut γ c).lt_iff idx).mpr hgt
        have h2 := (h idx).mp h1
        dsimp [idx] at h2; omega
      · omega
  cases s with
  | left α =>
    change joinMap ((joinDeltaFwd n m).app r (JoinSimplex.left α))
      (JoinSimplex.mid (X := stdSimplex n) (Y := stdSimplex m) n m rfl (SimplexHom.id n) (SimplexHom.id m)) =
      JoinSimplex.left α
    simp only [joinMap]
    have hc : (computeCut ((joinDeltaFwd n m).app r (JoinSimplex.left α)) (n + 1)).val = r + 1 :=
      cutUnique _ (n + 1) (r + 1) (Nat.le_refl _) (fun i => by
        have := (α.toFun i).isLt
        exact ⟨fun _ => i.isLt, fun _ => this⟩)
    have h0 : ¬ (computeCut ((joinDeltaFwd n m).app r (JoinSimplex.left α)) (n + 1)).val = 0 := by omega
    rw [dif_neg h0, dif_pos hc]
    exact congrArg JoinSimplex.left (simplexHom_ext (fun _ => rfl))
  | right β =>
    change joinMap ((joinDeltaFwd n m).app r (JoinSimplex.right β))
      (JoinSimplex.mid (X := stdSimplex n) (Y := stdSimplex m) n m rfl (SimplexHom.id n) (SimplexHom.id m)) =
      JoinSimplex.right β
    simp only [joinMap]
    have hc : (computeCut ((joinDeltaFwd n m).app r (JoinSimplex.right β)) (n + 1)).val = 0 :=
      cutUnique _ (n + 1) 0 (Nat.zero_le _) (fun i => by
        dsimp only [joinDeltaFwd]; omega)
    rw [dif_pos hc]
    exact congrArg JoinSimplex.right (simplexHom_ext (fun i => by
      dsimp only [stdSimplex, SimplexHom.comp, SimplexHom.id, restrictRight, joinDeltaFwd]
      have harg : (⟨0 + i.val, by omega⟩ : Fin (r + 1)) = i := Fin.ext (Nat.zero_add _)
      rw [harg]
      omega))
  | mid p q h α β =>
    change joinMap ((joinDeltaFwd n m).app r (JoinSimplex.mid p q h α β))
      (JoinSimplex.mid (X := stdSimplex n) (Y := stdSimplex m) n m rfl (SimplexHom.id n) (SimplexHom.id m)) =
      JoinSimplex.mid p q h α β
    simp only [joinMap]
    have hc : (computeCut ((joinDeltaFwd n m).app r (JoinSimplex.mid p q h α β)) (n + 1)).val = p + 1 := by
      refine cutUnique _ (n + 1) (p + 1) (by omega) (fun i => ?_)
      dsimp only [joinDeltaFwd]
      by_cases hi : i.val ≤ p
      · rw [dif_pos hi]
        have := (α.toFun ⟨i.val, by omega⟩).isLt
        exact ⟨fun _ => by omega, fun _ => this⟩
      · rw [dif_neg hi]
        exact ⟨fun hlt => by dsimp only at hlt; omega, fun hlt => by omega⟩
    have h0 : ¬ (computeCut ((joinDeltaFwd n m).app r (JoinSimplex.mid p q h α β)) (n + 1)).val = 0 := by omega
    have hr : ¬ (computeCut ((joinDeltaFwd n m).app r (JoinSimplex.mid p q h α β)) (n + 1)).val = r + 1 := by omega
    rw [dif_neg h0, dif_neg hr]
    have midEq : ∀ {p₁ q₁ p₂ q₂ : Nat} {h₁ : p₁ + q₁ + 1 = r} {h₂ : p₂ + q₂ + 1 = r}
        {x₁ : SimplexHom p₁ n} {x₂ : SimplexHom p₂ n} {y₁ : SimplexHom q₁ m} {y₂ : SimplexHom q₂ m}
        (hp : p₁ = p₂) (hq : q₁ = q₂),
        (∀ i : Fin (p₁ + 1), (x₁.toFun i).val = (x₂.toFun ⟨i.val, by omega⟩).val) →
        (∀ j : Fin (q₁ + 1), (y₁.toFun j).val = (y₂.toFun ⟨j.val, by omega⟩).val) →
        JoinSimplex.mid (X := stdSimplex n) (Y := stdSimplex m) p₁ q₁ h₁ x₁ y₁ =
        JoinSimplex.mid (X := stdSimplex n) (Y := stdSimplex m) p₂ q₂ h₂ x₂ y₂ := by
      intro p₁ q₁ p₂ q₂ h₁ h₂ x₁ x₂ y₁ y₂ hp hq hx hy
      subst hp; subst hq
      rw [simplexHom_ext hx, simplexHom_ext hy]
    refine midEq (hp := by omega) (hq := by omega) ?_ ?_
    · intro i
      dsimp only [stdSimplex, SimplexHom.comp, SimplexHom.id, restrictLeft, joinDeltaFwd]
      rw [dif_pos (show i.val ≤ p by omega)]
    · intro j
      dsimp only [stdSimplex, SimplexHom.comp, SimplexHom.id, restrictRight, joinDeltaFwd]
      dsimp only [joinDeltaFwd] at hc
      split
      · omega
      · exact (Nat.add_sub_cancel_left (n + 1) _).trans (congrArg (fun idx => (β.toFun idx).val) (Fin.ext (by dsimp only; omega)))

/-- Decidable check whether a vertex `v` is missed by `α : [r] → [N]`. -/
private def missesVertex {r N : Nat} (α : SimplexHom r N) (v : Nat) : Bool :=
  let rec go : (i : Nat) → i ≤ r + 1 → Bool
    | 0, _ => true
    | i + 1, hi => if (α.toFun ⟨i, hi⟩).val == v then false else go i (Nat.le_of_succ_le hi)
  go (r + 1) (Nat.le_refl _)

private theorem missesVertex_eq_true_iff {r N : Nat} (α : SimplexHom r N) (v : Nat) :
    missesVertex α v = true ↔ ∀ i : Fin (r + 1), (α.toFun i).val ≠ v := by
  have hgo : ∀ (k : Nat) (hk : k ≤ r + 1),
      missesVertex.go α v k hk = true ↔ ∀ i : Fin (r + 1), i.val < k → (α.toFun i).val ≠ v := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ _ hi => by omega, fun _ => rfl⟩
    | succ k ih =>
      intro hk
      simp only [missesVertex.go]
      by_cases h : (α.toFun ⟨k, hk⟩).val = v
      · have hbeq : ((α.toFun ⟨k, hk⟩).val == v) = true := by simp [h]
        rw [hbeq]
        simp only [ite_true, Bool.false_eq_true, false_iff]
        intro hall
        exact hall ⟨k, hk⟩ (Nat.lt_succ_self k) h
      · have hbeq : ((α.toFun ⟨k, hk⟩).val == v) = false := by
          cases hb : ((α.toFun ⟨k, hk⟩).val == v)
          · rfl
          · exact absurd (eq_of_beq hb) h
        rw [hbeq]
        simp only [Bool.false_eq_true, ite_false, ih (Nat.le_of_succ_le hk)]
        constructor
        · intro hall i hi
          by_cases hlt : i.val < k
          · exact hall i hlt
          · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
            subst heq
            exact h
        · intro hall i hi
          exact hall i (Nat.lt_succ_of_lt hi)
  constructor
  · intro hm i
    exact (hgo (r + 1) (Nat.le_refl _)).mp hm i i.isLt
  · intro hall
    exact (hgo (r + 1) (Nat.le_refl _)).mpr (fun i _ => hall i)

/-- Constructively search `{0, ..., n}` for a vertex `≠ k` missed by `γ : [r] → [n + m + 1]`. -/
private def findMissedLeft {r n m : Nat} (k : Fin (n + 1)) (γ : SimplexHom r (n + m + 1)) :
    (t : Nat) → t ≤ n + 1 → Option { v : Fin (n + 1) // v ≠ k ∧ ∀ i : Fin (r + 1), (γ.toFun i).val ≠ v.val }
  | 0, _ => none
  | t + 1, ht =>
    if hne : t ≠ k.val then
      if hm : missesVertex γ t = true then
        some ⟨⟨t, ht⟩, fun heq => hne (congrArg Fin.val heq), (missesVertex_eq_true_iff γ t).mp hm⟩
      else
        findMissedLeft k γ t (Nat.le_of_succ_le ht)
    else
      findMissedLeft k γ t (Nat.le_of_succ_le ht)

private theorem findMissedLeft_none {r n m : Nat} (k : Fin (n + 1)) (γ : SimplexHom r (n + m + 1)) :
    ∀ (t : Nat) (ht : t ≤ n + 1),
      findMissedLeft k γ t ht = none →
      ∀ v : Fin (n + 1), v.val < t → v ≠ k → ¬ (∀ i : Fin (r + 1), (γ.toFun i).val ≠ v.val)
  | 0, _, _, _, hv, _, _ => by omega
  | t + 1, ht, hnone, v, hv, hvk, hall => by
    simp only [findMissedLeft] at hnone
    by_cases hlt : v.val < t
    · by_cases htk : t ≠ k.val
      · rw [dif_pos htk] at hnone
        by_cases hm : missesVertex γ t = true
        · rw [dif_pos hm] at hnone; cases hnone
        · rw [dif_neg hm] at hnone
          exact findMissedLeft_none k γ t (Nat.le_of_succ_le ht) hnone v hlt hvk hall
      · rw [dif_neg htk] at hnone
        exact findMissedLeft_none k γ t (Nat.le_of_succ_le ht) hnone v hlt hvk hall
    · have hvt : v.val = t := by omega
      have htk : t ≠ k.val := fun heq => hvk (Fin.ext (by omega))
      rw [dif_pos htk] at hnone
      have hm : missesVertex γ t = true :=
        (missesVertex_eq_true_iff γ t).mpr (fun i => by rw [← hvt]; exact hall i)
      rw [dif_pos hm] at hnone
      cases hnone

/-- Transport `MarkedHasLLP` along an isomorphism of arrows in `MarkedSSet`. -/
private theorem llp_of_arrowIso {A₁ B₁ A₂ B₂ E S : MarkedSSet}
    (i₁ : MarkedHom A₁ B₁) (i₂ : MarkedHom A₂ B₂) (p : MarkedHom E S)
    (eA : MarkedHom A₁ A₂) (eAInv : MarkedHom A₂ A₁)
    (eB : MarkedHom B₁ B₂) (eBInv : MarkedHom B₂ B₁)
    (hA_lr : MarkedHom.comp eAInv eA = MarkedHom.id A₁)
    (hB_lr : MarkedHom.comp eBInv eB = MarkedHom.id B₁)
    (hsq_fwd : MarkedHom.comp eB i₁ = MarkedHom.comp i₂ eA)
    (hsq_inv : MarkedHom.comp eBInv i₂ = MarkedHom.comp i₁ eAInv)
    (H : MarkedHasLLP i₂ p) :
    MarkedHasLLP i₁ p := by
  intro u v hcomm
  have hsq2 : MarkedHom.comp p (MarkedHom.comp u eAInv) = MarkedHom.comp (MarkedHom.comp v eBInv) i₂ := by
    apply markedHom_ext
    intro n a₂
    have h1 := congrArg (fun φ => φ.toSSetHom.app n (eAInv.toSSetHom.app n a₂)) hcomm
    have h2 := congrArg (fun φ => v.toSSetHom.app n (φ.toSSetHom.app n a₂)) hsq_inv
    exact h1.trans h2.symm
  rcases H (MarkedHom.comp u eAInv) (MarkedHom.comp v eBInv) hsq2 with ⟨h₂, hh₂u, hh₂v⟩
  refine ⟨MarkedHom.comp h₂ eB, ?_, ?_⟩
  · apply markedHom_ext
    intro n a₁
    calc
      h₂.toSSetHom.app n (eB.toSSetHom.app n (i₁.toSSetHom.app n a₁))
          = h₂.toSSetHom.app n (i₂.toSSetHom.app n (eA.toSSetHom.app n a₁)) :=
              congrArg (h₂.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n a₁) hsq_fwd)
      _ = u.toSSetHom.app n (eAInv.toSSetHom.app n (eA.toSSetHom.app n a₁)) :=
              congrArg (fun φ => φ.toSSetHom.app n (eA.toSSetHom.app n a₁)) hh₂u
      _ = u.toSSetHom.app n a₁ :=
              congrArg (u.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n a₁) hA_lr)
  · apply markedHom_ext
    intro n b₁
    calc
      p.toSSetHom.app n (h₂.toSSetHom.app n (eB.toSSetHom.app n b₁))
          = v.toSSetHom.app n (eBInv.toSSetHom.app n (eB.toSSetHom.app n b₁)) :=
              congrArg (fun φ => φ.toSSetHom.app n (eB.toSSetHom.app n b₁)) hh₂v
      _ = v.toSSetHom.app n b₁ :=
              congrArg (v.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n b₁) hB_lr)

/-! ## 8. Clean Horn-Boundary Isomorphism (Parameterized by `1 ≤ n`) -/

private theorem joinDeltaFwd_inHorn_left' {n m r : Nat} (hn : 1 ≤ n) (k : Fin (n + 1))
    (s : JoinSimplex (hornSimplex n k) (stdSimplex m) r) :
    inHorn (n + m + 1) ⟨k.val, by omega⟩
      ((joinDeltaFwd n m).app r ((ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r s)) := by
  cases s with
  | left α =>
    rcases α.2 with ⟨v, hvk, hv⟩
    refine ⟨⟨v.val, by omega⟩, fun h => hvk (Fin.ext (congrArg (fun x : Fin (n + m + 2) => x.val) h)), fun i h => ?_⟩
    exact hv i (Fin.ext (congrArg (fun x : Fin (n + m + 2) => x.val) h))
  | right β =>
    let v : Fin (n + m + 2) := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hvk : v ≠ ⟨k.val, by omega⟩ := by
      dsimp only [v]
      by_cases hk : k.val = 0
      · rw [if_pos hk]; intro h; have h1 := congrArg (fun x : Fin (n + m + 2) => x.val) h; dsimp only at h1; omega
      · rw [if_neg hk]; intro h; have h1 := congrArg (fun x : Fin (n + m + 2) => x.val) h; dsimp only at h1; omega
    have hvle : v.val ≤ n := by
      dsimp only [v]
      by_cases hk : k.val = 0
      · rw [if_pos hk]; dsimp only; omega
      · rw [if_neg hk]; dsimp only; omega
    refine ⟨v, hvk, fun i h => ?_⟩
    have h1 := congrArg (fun x : Fin (n + m + 2) => x.val) h
    dsimp only [joinDeltaFwd, ssetJoinMap] at h1
    omega
  | mid p q h α β =>
    rcases α.2 with ⟨v, hvk, hv⟩
    refine ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + m + 2) => x.val) heq)), fun i hi => ?_⟩
    have hval := congrArg (fun x : Fin (n + m + 2) => x.val) hi
    dsimp only [joinDeltaFwd, ssetJoinMap] at hval
    by_cases hip : i.val ≤ p
    · rw [dif_pos hip] at hval
      exact hv ⟨i.val, by omega⟩ (Fin.ext hval)
    · rw [dif_neg hip] at hval
      dsimp only at hval
      have := v.isLt
      omega

private theorem joinDeltaFwd_inHorn_right {n m r : Nat} (k : Fin (n + 1))
    (s : JoinSimplex (stdSimplex n) (boundarySimplex m) r) :
    inHorn (n + m + 1) ⟨k.val, by omega⟩
      ((joinDeltaFwd n m).app r ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r s)) := by
  cases s with
  | left α =>
    refine ⟨⟨n + 1, by omega⟩, fun h => by
      have h1 := congrArg (fun x : Fin (n + m + 2) => x.val) h
      dsimp only at h1; have := k.isLt; omega, fun i hi => ?_⟩
    have hval := congrArg (fun x : Fin (n + m + 2) => x.val) hi
    dsimp only [joinDeltaFwd, ssetJoinMap] at hval
    have := (α.toFun i).isLt
    omega
  | right β =>
    rcases β.2 with ⟨v, hv⟩
    refine ⟨⟨n + 1 + v.val, by have := v.isLt; omega⟩, fun h => by
      have h1 := congrArg (fun x : Fin (n + m + 2) => x.val) h
      dsimp only at h1; have := k.isLt; omega, fun i hi => ?_⟩
    have hval := congrArg (fun x : Fin (n + m + 2) => x.val) hi
    change n + 1 + (β.1.toFun i).val = n + 1 + v.val at hval
    exact hv i (Fin.ext (by omega))
  | mid p q h α β =>
    rcases β.2 with ⟨v, hv⟩
    refine ⟨⟨n + 1 + v.val, by have := v.isLt; omega⟩, fun heq => by
      have h1 := congrArg (fun x : Fin (n + m + 2) => x.val) heq
      dsimp only at h1; have := k.isLt; omega, fun i hi => ?_⟩
    have hval := congrArg (fun x : Fin (n + m + 2) => x.val) hi
    dsimp only [joinDeltaFwd, ssetJoinMap] at hval
    by_cases hip : i.val ≤ p
    · rw [dif_pos hip] at hval
      dsimp only at hval
      have := (α.toFun ⟨i.val, by omega⟩).isLt
      omega
    · rw [dif_neg hip] at hval
      change n + 1 + (β.1.toFun ⟨i.val - (p + 1), by omega⟩).val = n + 1 + v.val at hval
      exact hv ⟨i.val - (p + 1), by omega⟩ (Fin.ext (by omega))

/-- Canonical map `(Λⁿ_k ⋆ Δᵐ) ⨿ (Δⁿ ⋆ ∂Δᵐ) → Δⁿ ⋆ Δᵐ` on underlying simplicial sets. -/
private def hornBoundaryPushoutMap (n m : Nat) (k : Fin (n + 1)) :
    SSetHom
      (ssetPushout
        (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
        (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))))
      (ssetJoin (stdSimplex n) (stdSimplex m)) :=
  ssetPushoutDesc
    (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m)))
    (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m))
    (ssetHom_ext (fun _ s => by cases s <;> rfl))

/-- Reusable injectivity of `hornBoundaryPushoutMap`. -/
private theorem hornBoundaryPushout_inj (n m r : Nat) (k : Fin (n + 1))
    (x y : Quot (SSetPushoutRel
      (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
      (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))) r))
    (hxy : (hornBoundaryPushoutMap n m k).app r x = (hornBoundaryPushoutMap n m k).app r y) : x = y := by
  have hqeq : ∀
      (s₁ : JoinSimplex (hornSimplex n k) (stdSimplex m) r)
      (s₂ : JoinSimplex (stdSimplex n) (boundarySimplex m) r),
      (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r s₁ =
      (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r s₂ →
      (Quot.mk (SSetPushoutRel
        (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
        (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))) r) (Sum.inl s₁)) =
      Quot.mk _ (Sum.inr s₂) := by
    intro s₁ s₂ heq
    cases s₁ with
    | left α₁ =>
      cases s₂ with
      | left α₂ =>
        have hα : α₁.1 = α₂ := by cases heq; rfl
        subst hα
        exact Quot.sound (SSetPushoutRel.glue
          (f := ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
          (g := ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))
          (JoinSimplex.left α₁))
      | right _ => cases heq
      | mid _ _ _ _ _ => cases heq
    | right β₁ =>
      cases s₂ with
      | left _ => cases heq
      | right β₂ =>
        have hβ : β₁ = β₂.1 := by cases heq; rfl
        subst hβ
        exact Quot.sound (SSetPushoutRel.glue
          (f := ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
          (g := ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))
          (JoinSimplex.right β₂))
      | mid _ _ _ _ _ => cases heq
    | mid p₁ q₁ h₁ α₁ β₁ =>
      cases s₂ with
      | left _ => cases heq
      | right _ => cases heq
      | mid p₂ q₂ h₂ α₂ β₂ =>
        cases heq
        exact Quot.sound (SSetPushoutRel.glue
          (f := ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
          (g := ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))
          (JoinSimplex.mid p₁ q₁ h₁ α₁ β₂))
  refine Quot.inductionOn x (fun sx => Quot.inductionOn y (fun sy => ?_)) hxy
  intro hxy
  cases sx with
  | inl s₁ =>
    cases sy with
    | inl s₂ =>
      apply congrArg (fun z => Quot.mk _ (Sum.inl z))
      cases s₁ with
      | left α₁ =>
        cases s₂ with
        | left α₂ => cases α₁; cases α₂; cases hxy; rfl
        | right _ => cases hxy
        | mid _ _ _ _ _ => cases hxy
      | right β₁ =>
        cases s₂ with
        | left _ => cases hxy
        | right β₂ => cases hxy; rfl
        | mid _ _ _ _ _ => cases hxy
      | mid p₁ q₁ h₁ α₁ β₁ =>
        cases s₂ with
        | left _ => cases hxy
        | right _ => cases hxy
        | mid p₂ q₂ h₂ α₂ β₂ => cases α₁; cases α₂; cases hxy; rfl
    | inr s₂ => exact hqeq s₁ s₂ hxy
  | inr s₁ =>
    cases sy with
    | inl s₂ => exact (hqeq s₂ s₁ hxy.symm).symm
    | inr s₂ =>
      apply congrArg (fun z => Quot.mk _ (Sum.inr z))
      cases s₁ with
      | left α₁ =>
        cases s₂ with
        | left α₂ => cases hxy; rfl
        | right _ => cases hxy
        | mid _ _ _ _ _ => cases hxy
      | right β₁ =>
        cases s₂ with
        | left _ => cases hxy
        | right β₂ => cases β₁; cases β₂; cases hxy; rfl
        | mid _ _ _ _ _ => cases hxy
      | mid p₁ q₁ h₁ α₁ β₁ =>
        cases s₂ with
        | left _ => cases hxy
        | right _ => cases hxy
        | mid p₂ q₂ h₂ α₂ β₂ => cases β₁; cases β₂; cases hxy; rfl

/-- Underlying function of `hornBoundaryInvSSet`. -/
private def hornBoundaryInvApp (n m : Nat) (k : Fin (n + 1)) (r : Nat)
    (γ : (hornSimplex (n + m + 1) ⟨k.val, by omega⟩).obj r) :
    (ssetPushout
      (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
      (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))).obj r :=
  match hL : findMissedLeft k γ.1 (n + 1) (Nat.le_refl _) with
  | some ⟨v, hvk, hv⟩ =>
    let s := (joinDeltaInv n m).app r γ.1
    have hs : JoinSimplex (hornSimplex n k) (stdSimplex m) r :=
      match hdef : s with
      | JoinSimplex.left α =>
        JoinSimplex.left ⟨α, ⟨v, hvk, fun i hi => by
          have h1 := congrArg (fun φ => ((joinDeltaFwd n m).app r φ).toFun i |>.val) hdef
          have h2 := congrArg (fun φ => (φ.app r γ.1).toFun i |>.val) (joinDeltaFwd_inv n m)
          dsimp only [SSetHom.comp, SSetHom.id] at h2
          rw [h2] at h1
          exact hv i (h1.trans (congrArg Fin.val hi))⟩⟩
      | JoinSimplex.right β => JoinSimplex.right β
      | JoinSimplex.mid p q h α β =>
        JoinSimplex.mid p q h ⟨α, ⟨v, hvk, fun i hi => by
          have h1 := congrArg (fun φ => ((joinDeltaFwd n m).app r φ).toFun ⟨i.val, by omega⟩ |>.val) hdef
          have h2 := congrArg (fun φ => (φ.app r γ.1).toFun ⟨i.val, by omega⟩ |>.val) (joinDeltaFwd_inv n m)
          dsimp only [SSetHom.comp, SSetHom.id] at h2
          rw [h2] at h1
          dsimp only [joinDeltaFwd] at h1
          rw [dif_pos (show i.val ≤ p by omega)] at h1
          exact hv ⟨i.val, by omega⟩ (h1.trans (congrArg Fin.val hi))⟩⟩ β
    Quot.mk _ (Sum.inl hs)
  | none =>
    have hmissR : ∃ w : Fin (m + 1), ∀ i : Fin (r + 1), (γ.1.toFun i).val ≠ n + 1 + w.val := by
      rcases γ.2 with ⟨w, hwk, hw⟩
      by_cases hwn : w.val ≤ n
      · exfalso
        exact findMissedLeft_none k γ.1 (n + 1) (Nat.le_refl _) hL ⟨w.val, by omega⟩ (by omega)
          (fun heq => hwk (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq))) (fun i heq => hw i (Fin.ext heq))
      · refine ⟨⟨w.val - (n + 1), by have := w.isLt; omega⟩, fun i hi => ?_⟩
        exact hw i (Fin.ext (by dsimp at hi; omega))
    let s := (joinDeltaInv n m).app r γ.1
    have hs : JoinSimplex (stdSimplex n) (boundarySimplex m) r :=
      match hdef : s with
      | JoinSimplex.left α => JoinSimplex.left α
      | JoinSimplex.right β =>
        JoinSimplex.right ⟨β, by
          rcases hmissR with ⟨w, hw⟩
          refine ⟨w, fun i hi => ?_⟩
          have h1 := congrArg (fun φ => ((joinDeltaFwd n m).app r φ).toFun i |>.val) hdef
          have h2 := congrArg (fun φ => (φ.app r γ.1).toFun i |>.val) (joinDeltaFwd_inv n m)
          dsimp only [SSetHom.comp, SSetHom.id] at h2
          rw [h2] at h1
          dsimp only [joinDeltaFwd] at h1
          exact hw i (h1.trans (congrArg (fun z => n + 1 + z.val) hi))⟩
      | JoinSimplex.mid p q h α β =>
        JoinSimplex.mid p q h α ⟨β, by
          rcases hmissR with ⟨w, hw⟩
          refine ⟨w, fun j hj => ?_⟩
          let idx : Fin (r + 1) := ⟨p + 1 + j.val, by omega⟩
          have h1 := congrArg (fun φ => ((joinDeltaFwd n m).app r φ).toFun idx |>.val) hdef
          have h2 := congrArg (fun φ => (φ.app r γ.1).toFun idx |>.val) (joinDeltaFwd_inv n m)
          dsimp only [SSetHom.comp, SSetHom.id] at h2
          rw [h2] at h1
          dsimp only [joinDeltaFwd] at h1
          rw [dif_neg (show ¬ idx.val ≤ p by dsimp [idx]; omega)] at h1
          have hsub : (⟨idx.val - (p + 1), by omega⟩ : Fin (q + 1)) = j := Fin.ext (by dsimp only [idx]; omega)
          have h1' : (γ.1.toFun idx).val = n + 1 + (β.toFun j).val :=
            h1.trans (congrArg (fun z => n + 1 + (β.toFun z).val) hsub)
          exact hw idx (h1'.trans (congrArg (fun z => n + 1 + z.val) hj))⟩
    Quot.mk _ (Sum.inr hs)

private theorem hornBoundaryInvApp_pushout (n m r : Nat) (k : Fin (n + 1))
    (γ : (hornSimplex (n + m + 1) ⟨k.val, by omega⟩).obj r) :
    (hornBoundaryPushoutMap n m k).app r (hornBoundaryInvApp n m k r γ) = (joinDeltaInv n m).app r γ.1 := by
  dsimp only [hornBoundaryInvApp, hornBoundaryPushoutMap]
  split
  · dsimp only [ssetPushoutDesc]
    split <;> symm <;> assumption
  · dsimp only [ssetPushoutDesc]
    split <;> symm <;> assumption

/-- Inverse of `joinDeltaFwd` restricted to `Λ^{n+m+1}_k → (Λⁿ_k ⋆ Δᵐ) ⨿ (Δⁿ ⋆ ∂Δᵐ)`. -/
private def hornBoundaryInvSSet (n m : Nat) (k : Fin (n + 1)) :
    SSetHom (hornSimplex (n + m + 1) ⟨k.val, by omega⟩)
      (ssetPushout
        (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
        (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))) where
  app := hornBoundaryInvApp n m k
  natural := fun {r₁ r₂} f γ => by
    apply hornBoundaryPushout_inj n m r₁ k
    rw [hornBoundaryInvApp_pushout n m r₁ k ((hornSimplex (n + m + 1) ⟨k.val, by omega⟩).map f γ)]
    rw [(hornBoundaryPushoutMap n m k).natural f (hornBoundaryInvApp n m k r₂ γ)]
    rw [hornBoundaryInvApp_pushout n m r₂ k γ]
    exact (joinDeltaInv n m).natural f γ.1

/-- Base case lemma 3a: Generator (1) `(Λⁿ_k)♭ ↪ (Δⁿ)♭` (`0 < k < n`) pushout-joined with `(∂Δᵐ)♭ ↪ (Δᵐ)♭`. -/
private theorem llp_pushoutJoin_gen1_boundary {E S : MarkedSSet} (p : MarkedHom E S)
    (hp : HasRLPMarkedAnodyneGen p) (n m : Nat) (k : Fin (n + 1)) (hk0 : 0 < k.val) (hkn : k.val < n) :
    MarkedHasLLP (pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))) p := by
  have hn : 1 ≤ n := by omega
  let eB : MarkedHom (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m)))
      (MarkedSSet.flat (stdSimplex (n + m + 1))) :=
    { toSSetHom := joinDeltaFwd n m
      map_marked := fun {s} hs => by
        cases s with
        | left α =>
          rcases hs with ⟨x, rfl⟩
          exact ⟨(joinDeltaFwd n m).app 0 (JoinSimplex.left x),
            ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.left x)).symm⟩
        | right β =>
          rcases hs with ⟨y, rfl⟩
          exact ⟨(joinDeltaFwd n m).app 0 (JoinSimplex.right y),
            ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.right y)).symm⟩
        | mid _ _ _ _ _ => exact False.elim hs }
  let eBInv : MarkedHom (MarkedSSet.flat (stdSimplex (n + m + 1)))
      (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m))) :=
    { toSSetHom := joinDeltaInv n m
      map_marked := fun {e} he => by
        rcases he with ⟨v, rfl⟩
        have hnat := (joinDeltaInv n m).natural deg0Hom v
        change (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m))).isMarked
          ((joinDeltaInv n m).app 1 ((stdSimplex (n + m + 1)).map deg0Hom v))
        rw [hnat]
        exact (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m))).marked_deg _ }
  let A₁ := markedPushout
    (markedJoinMap (MarkedHom.id (MarkedSSet.flat (hornSimplex n k))) (MarkedHom.flatMap (boundaryIncl m)))
    (markedJoinMap (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.id (MarkedSSet.flat (boundarySimplex m))))
  let A₂ := MarkedSSet.flat (hornSimplex (n + m + 1) ⟨k.val, by omega⟩)
  let eA : MarkedHom A₁ A₂ :=
    { toSSetHom := ssetPushoutDesc
        { app := fun r s => ⟨(joinDeltaFwd n m).app r
            ((ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r s),
            joinDeltaFwd_inHorn_left' hn k s⟩
          natural := fun α s => Subtype.ext (by
            have h1 := (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).natural α s
            have h2 := (joinDeltaFwd n m).natural α ((ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app _ s)
            exact (congrArg ((joinDeltaFwd n m).app _) h1).trans h2) }
        { app := fun r s => ⟨(joinDeltaFwd n m).app r
            ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r s),
            joinDeltaFwd_inHorn_right k s⟩
          natural := fun α s => Subtype.ext (by
            have h1 := (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).natural α s
            have h2 := (joinDeltaFwd n m).natural α ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app _ s)
            exact (congrArg ((joinDeltaFwd n m).app _) h1).trans h2) }
        (ssetHom_ext (fun r s => Subtype.ext (by cases s <;> rfl)))
      map_marked := fun {e} he => by
        rcases he with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
        · cases b with
          | left α =>
            rcases hb with ⟨x, rfl⟩
            refine ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.left x.1), joinDeltaFwd_inHorn_left' hn k (JoinSimplex.left x)⟩, ?_⟩
            exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.left x.1)).symm
          | right β =>
            rcases hb with ⟨y, rfl⟩
            refine ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.right y), joinDeltaFwd_inHorn_left' hn k (JoinSimplex.right y)⟩, ?_⟩
            exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.right y)).symm
          | mid _ _ _ _ _ => exact False.elim hb
        · cases c with
          | left α =>
            rcases hc with ⟨x, rfl⟩
            refine ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.left x), joinDeltaFwd_inHorn_right k (JoinSimplex.left x)⟩, ?_⟩
            exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.left x)).symm
          | right β =>
            rcases hc with ⟨y, rfl⟩
            refine ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.right y.1), joinDeltaFwd_inHorn_right k (JoinSimplex.right y)⟩, ?_⟩
            exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.right y.1)).symm
          | mid _ _ _ _ _ => exact False.elim hc }
  let eAInv : MarkedHom A₂ A₁ :=
    { toSSetHom := hornBoundaryInvSSet n m k
      map_marked := fun {e} he => by
        rcases he with ⟨v, rfl⟩
        have hnat := (hornBoundaryInvSSet n m k).natural deg0Hom v
        change A₁.isMarked ((hornBoundaryInvSSet n m k).app 1 ((hornSimplex (n + m + 1) ⟨k.val, by omega⟩).map deg0Hom v))
        rw [hnat]
        exact A₁.marked_deg _ }
  have hsq_fwd : MarkedHom.comp eB (pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))) =
      MarkedHom.comp (MarkedHom.flatMap (hornIncl (n + m + 1) ⟨k.val, by omega⟩)) eA := by
    apply markedHom_ext
    intro r x
    refine Quot.inductionOn x (fun s => ?_)
    cases s <;> rfl
  have hB_lr : MarkedHom.comp eBInv eB =
      MarkedHom.id (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m))) :=
    markedHom_ext (fun r s => congrArg (fun φ => φ.app r s) (joinDeltaInv_fwd n m))
  have hdesc_all : ∀ (r : Nat) (y : A₁.toSSet.obj r),
      (hornBoundaryPushoutMap n m k).app r y =
      (pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r y := by
    intro r y
    refine Quot.inductionOn y (fun s => ?_)
    cases s with
    | inl t => cases t <;> rfl
    | inr t => cases t <;> rfl
  have hsq_inv : MarkedHom.comp eBInv (MarkedHom.flatMap (hornIncl (n + m + 1) ⟨k.val, by omega⟩)) =
      MarkedHom.comp (pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))) eAInv := by
    apply markedHom_ext
    intro r γ
    exact (hornBoundaryInvApp_pushout n m r k γ).symm.trans (hdesc_all r ((hornBoundaryInvSSet n m k).app r γ))
  have hA_lr : MarkedHom.comp eAInv eA = MarkedHom.id A₁ := by
    apply markedHom_ext
    intro r x
    have hdesc := hdesc_all r
    apply hornBoundaryPushout_inj n m r k
    rw [hdesc, hdesc]
    have h1 : (pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r
          ((MarkedHom.comp eAInv eA).toSSetHom.app r x) =
        eBInv.toSSetHom.app r ((MarkedHom.flatMap (hornIncl (n + m + 1) ⟨k.val, by omega⟩)).toSSetHom.app r
          (eA.toSSetHom.app r x)) :=
      (congrArg (fun φ => φ.toSSetHom.app r (eA.toSSetHom.app r x)) hsq_inv).symm
    have h2 : eBInv.toSSetHom.app r ((MarkedHom.flatMap (hornIncl (n + m + 1) ⟨k.val, by omega⟩)).toSSetHom.app r
          (eA.toSSetHom.app r x)) =
        eBInv.toSSetHom.app r (eB.toSSetHom.app r
          ((pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x)) :=
      congrArg (eBInv.toSSetHom.app r) (congrArg (fun φ => φ.toSSetHom.app r x) hsq_fwd).symm
    have h3 : eBInv.toSSetHom.app r (eB.toSSetHom.app r
          ((pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x)) =
        (pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x :=
      congrArg (fun φ => φ.toSSetHom.app r
        ((pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x)) hB_lr
    exact h1.trans (h2.trans h3)
  exact llp_of_arrowIso _ _ p eA eAInv eB eBInv hA_lr hB_lr hsq_fwd hsq_inv
    (hp.1 (n + m + 1) ⟨k.val, by omega⟩ hk0 (show (⟨k.val, by omega⟩ : Fin (n + m + 2)).val < n + m + 1 by dsimp only; omega))

/-- Base case lemma 3b: Generator (2) `(Λⁿ_0, {01}) ↪ (Δⁿ, {01})` (`1 ≤ n`) pushout-joined with `(∂Δᵐ)♭ ↪ (Δᵐ)♭`. -/
private theorem llp_pushoutJoin_gen2_boundary {E S : MarkedSSet} (p : MarkedHom E S)
    (hp : HasRLPMarkedAnodyneGen p) (n m : Nat) (hn : 1 ≤ n) :
    MarkedHasLLP (pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))) p := by
  have hnm : 1 ≤ n + m + 1 := by omega
  let k0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let eB : MarkedHom (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m)))
      (deltaMarked01 (n + m + 1) hnm) :=
    { toSSetHom := joinDeltaFwd n m
      map_marked := fun {s} hs => by
        cases s with
        | left α =>
          rcases hs with ⟨x, rfl⟩ | rfl
          · exact Or.inl ⟨(joinDeltaFwd n m).app 0 (JoinSimplex.left x),
              ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.left x)).symm⟩
          · exact Or.inr (simplexHom_ext (fun _ => rfl))
        | right β =>
          rcases hs with ⟨y, rfl⟩
          exact Or.inl ⟨(joinDeltaFwd n m).app 0 (JoinSimplex.right y),
            ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.right y)).symm⟩
        | mid _ _ _ _ _ => exact False.elim hs }
  let eBInv : MarkedHom (deltaMarked01 (n + m + 1) hnm)
      (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m))) :=
    { toSSetHom := joinDeltaInv n m
      map_marked := fun {e} he => by
        rcases he with ⟨v, rfl⟩ | rfl
        · have hnat := (joinDeltaInv n m).natural deg0Hom v
          change (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m))).isMarked
            ((joinDeltaInv n m).app 1 ((stdSimplex (n + m + 1)).map deg0Hom v))
          rw [hnat]
          exact (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m))).marked_deg _
        · have heq : (joinDeltaInv n m).app 1 (edge01 (n + m + 1) hnm) =
              JoinSimplex.left (edge01 n hn) := by
            have h1 : (joinDeltaFwd n m).app 1 (JoinSimplex.left (edge01 n hn)) = edge01 (n + m + 1) hnm :=
              simplexHom_ext (fun _ => rfl)
            rw [← h1]
            exact congrArg (fun φ => φ.app 1 (JoinSimplex.left (edge01 n hn))) (joinDeltaInv_fwd n m)
          rw [heq]
          exact Or.inr rfl }
  let A₁ := markedPushout
    (markedJoinMap (MarkedHom.id (horn0Marked01 n hn)) (MarkedHom.flatMap (boundaryIncl m)))
    (markedJoinMap (markedLeftHornIncl n hn) (MarkedHom.id (MarkedSSet.flat (boundarySimplex m))))
  let A₂ := horn0Marked01 (n + m + 1) hnm
  let eA : MarkedHom A₁ A₂ :=
    { toSSetHom := ssetPushoutDesc
        { app := fun r s => ⟨(joinDeltaFwd n m).app r
            ((ssetJoinMap (hornIncl n k0) (SSetHom.id (stdSimplex m))).app r s),
            joinDeltaFwd_inHorn_left' hn k0 s⟩
          natural := fun α s => Subtype.ext (by
            have h1 := (ssetJoinMap (hornIncl n k0) (SSetHom.id (stdSimplex m))).natural α s
            have h2 := (joinDeltaFwd n m).natural α ((ssetJoinMap (hornIncl n k0) (SSetHom.id (stdSimplex m))).app _ s)
            exact (congrArg ((joinDeltaFwd n m).app _) h1).trans h2) }
        { app := fun r s => ⟨(joinDeltaFwd n m).app r
            ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r s),
            joinDeltaFwd_inHorn_right k0 s⟩
          natural := fun α s => Subtype.ext (by
            have h1 := (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).natural α s
            have h2 := (joinDeltaFwd n m).natural α ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app _ s)
            exact (congrArg ((joinDeltaFwd n m).app _) h1).trans h2) }
        (ssetHom_ext (fun r s => Subtype.ext (by cases s <;> rfl)))
      map_marked := fun {e} he => by
        rcases he with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
        · cases b with
          | left α =>
            rcases hb with ⟨x, rfl⟩ | h01
            · refine Or.inl ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.left x.1),
                joinDeltaFwd_inHorn_left' hn k0 (JoinSimplex.left x)⟩, ?_⟩
              exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.left x.1)).symm
            · refine Or.inr (simplexHom_ext (fun i => ?_))
              change (((joinDeltaFwd n m).app 1 (JoinSimplex.left α.1)).toFun i).val = i.val
              rw [h01]; rfl
          | right β =>
            rcases hb with ⟨y, rfl⟩
            refine Or.inl ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.right y),
              joinDeltaFwd_inHorn_left' hn k0 (JoinSimplex.right y)⟩, ?_⟩
            exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.right y)).symm
          | mid _ _ _ _ _ => exact False.elim hb
        · cases c with
          | left α =>
            rcases hc with ⟨x, rfl⟩ | rfl
            · refine Or.inl ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.left x),
                joinDeltaFwd_inHorn_right k0 (JoinSimplex.left x)⟩, ?_⟩
              exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.left x)).symm
            · exact Or.inr (simplexHom_ext (fun _ => rfl))
          | right β =>
            rcases hc with ⟨y, rfl⟩
            refine Or.inl ⟨⟨(joinDeltaFwd n m).app 0 (JoinSimplex.right y.1),
              joinDeltaFwd_inHorn_right k0 (JoinSimplex.right y)⟩, ?_⟩
            exact Subtype.ext ((joinDeltaFwd n m).natural deg0Hom (JoinSimplex.right y.1)).symm
          | mid _ _ _ _ _ => exact False.elim hc }
  let eAInv : MarkedHom A₂ A₁ :=
    { toSSetHom := hornBoundaryInvSSet n m k0
      map_marked := fun {e} he => by
        rcases he with ⟨v, rfl⟩ | h01
        · have hnat := (hornBoundaryInvSSet n m k0).natural deg0Hom v
          change A₁.isMarked ((hornBoundaryInvSSet n m k0).app 1 ((hornSimplex (n + m + 1) ⟨k0.val, by omega⟩).map deg0Hom v))
          rw [hnat]
          exact A₁.marked_deg _
        · refine Or.inr ⟨JoinSimplex.left (edge01 n hn), Or.inr rfl, ?_⟩
          apply hornBoundaryPushout_inj n m 1 k0
          change _ = (hornBoundaryPushoutMap n m k0).app 1 (hornBoundaryInvApp n m k0 1 e)
          rw [hornBoundaryInvApp_pushout n m 1 k0 e, h01]
          have h2 : (joinDeltaFwd n m).app 1 (JoinSimplex.left (edge01 n hn)) = edge01 (n + m + 1) hnm :=
            simplexHom_ext (fun _ => rfl)
          rw [← h2]
          exact (congrArg (fun φ => φ.app 1 (JoinSimplex.left (edge01 n hn))) (joinDeltaInv_fwd n m)).symm }
  have hsq_fwd : MarkedHom.comp eB (pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))) =
      MarkedHom.comp (markedLeftHornIncl (n + m + 1) hnm) eA := by
    apply markedHom_ext
    intro r x
    refine Quot.inductionOn x (fun s => ?_)
    cases s <;> rfl
  have hB_lr : MarkedHom.comp eBInv eB =
      MarkedHom.id (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m))) :=
    markedHom_ext (fun r s => congrArg (fun φ => φ.app r s) (joinDeltaInv_fwd n m))
  have hdesc_all : ∀ (r : Nat) (y : A₁.toSSet.obj r),
      (hornBoundaryPushoutMap n m k0).app r y =
      (pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r y := by
    intro r y
    refine Quot.inductionOn y (fun s => ?_)
    cases s with
    | inl t => cases t <;> rfl
    | inr t => cases t <;> rfl
  have hsq_inv : MarkedHom.comp eBInv (markedLeftHornIncl (n + m + 1) hnm) =
      MarkedHom.comp (pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))) eAInv := by
    apply markedHom_ext
    intro r γ
    exact (hornBoundaryInvApp_pushout n m r k0 γ).symm.trans (hdesc_all r ((hornBoundaryInvSSet n m k0).app r γ))
  have hA_lr : MarkedHom.comp eAInv eA = MarkedHom.id A₁ := by
    apply markedHom_ext
    intro r x
    have hdesc := hdesc_all r
    apply hornBoundaryPushout_inj n m r k0
    rw [hdesc, hdesc]
    have h1 : (pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r
          ((MarkedHom.comp eAInv eA).toSSetHom.app r x) =
        eBInv.toSSetHom.app r ((markedLeftHornIncl (n + m + 1) hnm).toSSetHom.app r (eA.toSSetHom.app r x)) :=
      (congrArg (fun φ => φ.toSSetHom.app r (eA.toSSetHom.app r x)) hsq_inv).symm
    have h2 : eBInv.toSSetHom.app r ((markedLeftHornIncl (n + m + 1) hnm).toSSetHom.app r (eA.toSSetHom.app r x)) =
        eBInv.toSSetHom.app r (eB.toSSetHom.app r
          ((pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x)) :=
      congrArg (eBInv.toSSetHom.app r) (congrArg (fun φ => φ.toSSetHom.app r x) hsq_fwd).symm
    have h3 : eBInv.toSSetHom.app r (eB.toSSetHom.app r
          ((pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x)) =
        (pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x :=
      congrArg (fun φ => φ.toSSetHom.app r
        ((pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r x)) hB_lr
    exact h1.trans (h2.trans h3)
  exact llp_of_arrowIso _ _ p eA eAInv eB eBInv hA_lr hB_lr hsq_fwd hsq_inv
    (hp.2.1 (n + m + 1) hnm)

/-! ## 9. Part B: Full Pushout-Join Stability via the Two-Sided Adjunction Chain -/

private theorem partB :
    ∀ (A B C D : MarkedSSet) (i : MarkedHom A B) (j : MarkedHom C D),
      IsMarkedAnodyne i → IsMarkedCofibration j → IsMarkedAnodyne (pushoutJoin i j) := by
  intro A B C D i j hi hj E S p hp
  apply llp_pushoutJoin_of_sliceOver i j p
  intro g
  apply hi _ _ (pullbackSliceOver j p g)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k hk0 hkn
    apply llp_sliceOver_of_pushoutJoin _ j p _ g
    apply llp_pushoutJoin_of_sliceUnder _ j p
    intro f
    apply hj _ _ (pullbackSliceUnder _ p f)
    refine ⟨?_, ?_⟩
    · intro m
      exact llp_sliceUnder_of_pushoutJoin _ _ p (llp_pushoutJoin_gen1_boundary p hp n m k hk0 hkn) f
    · exact llp_sliceUnder_of_pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (flatToSharp (stdSimplex 1)) p
        (llp_pushoutJoin_id_right (MarkedHom.flatMap (hornIncl n k)) (flatToSharp (stdSimplex 1)) p rfl (fun _ _ => rfl)) f
  · intro n hn
    apply llp_sliceOver_of_pushoutJoin _ j p _ g
    apply llp_pushoutJoin_of_sliceUnder _ j p
    intro f
    apply hj _ _ (pullbackSliceUnder _ p f)
    refine ⟨?_, ?_⟩
    · intro m
      exact llp_sliceUnder_of_pushoutJoin _ _ p (llp_pushoutJoin_gen2_boundary p hp n m hn) f
    · exact llp_sliceUnder_of_pushoutJoin (markedLeftHornIncl n hn) (flatToSharp (stdSimplex 1)) p
        (llp_pushoutJoin_id_right (markedLeftHornIncl n hn) (flatToSharp (stdSimplex 1)) p rfl (fun _ _ => rfl)) f
  · exact llp_sliceOver_of_pushoutJoin twoOfThreeIncl j p
      (llp_pushoutJoin_id_left twoOfThreeIncl j p rfl (fun _ _ => rfl) hp.2.2.1) g
  · intro K hK
    exact llp_sliceOver_of_pushoutJoin (flatToSharp K) j p
      (llp_pushoutJoin_id_left (flatToSharp K) j p rfl (fun _ _ => rfl) (hp.2.2.2 K hK)) g

end OMA.P_mo_454496

theorem OMA.solution : type_of% @OMA.S_mo_454496.main :=
  ⟨OMA.P_mo_454496.partA1, OMA.P_mo_454496.partA2, OMA.P_mo_454496.partA3, OMA.P_mo_454496.partB⟩
