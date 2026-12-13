import OMAStatements.S_mo_196215

/-!
# Proof of MathOverflow 196215

Complete formal proof of `OMA.S_mo_196215.main` with zero additional imports beyond
`OMAStatements.S_mo_196215`.
-/

namespace OMA.P_mo_196215

open OMA.S_mo_196215

universe u

/-! ### Section 0: Basic Additive Category Algebra -/

section AdditiveAlgebra

variable (C : AdditiveCategory.{u})

private theorem add_zero {X Y : C.Obj} (f : C.Hom X Y) : C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem add_neg_cancel {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero X Y := by
  rw [C.add_comm, C.neg_add_cancel]

private theorem neg_zero {X Y : C.Obj} : C.neg (C.zero X Y) = C.zero X Y := by
  calc C.neg (C.zero X Y)
      = C.add (C.neg (C.zero X Y)) (C.zero X Y) := (add_zero C _).symm
    _ = C.zero X Y := C.neg_add_cancel _

private theorem neg_neg {X Y : C.Obj} (f : C.Hom X Y) : C.neg (C.neg f) = f := by
  calc C.neg (C.neg f)
      = C.add (C.neg (C.neg f)) (C.zero X Y) := (add_zero C _).symm
    _ = C.add (C.neg (C.neg f)) (C.add (C.neg f) f) := by rw [C.neg_add_cancel]
    _ = C.add (C.add (C.neg (C.neg f)) (C.neg f)) f := (C.add_assoc _ _ _).symm
    _ = f := by rw [C.neg_add_cancel, C.zero_add]

private theorem add_left_cancel {X Y : C.Obj} {f g h : C.Hom X Y}
    (H : C.add f g = C.add f h) : g = h := by
  calc g = C.add (C.zero X Y) g := (C.zero_add g).symm
    _ = C.add (C.add (C.neg f) f) g := by rw [C.neg_add_cancel]
    _ = C.add (C.neg f) (C.add f g) := C.add_assoc _ _ _
    _ = C.add (C.neg f) (C.add f h) := by rw [H]
    _ = C.add (C.add (C.neg f) f) h := (C.add_assoc _ _ _).symm
    _ = h := by rw [C.neg_add_cancel, C.zero_add]

private theorem add_right_cancel {X Y : C.Obj} {f g h : C.Hom X Y}
    (H : C.add g f = C.add h f) : g = h := by
  apply add_left_cancel C (f := f)
  rw [C.add_comm f g, C.add_comm f h, H]

private theorem eq_neg_of_add_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (H : C.add f g = C.zero X Y) : f = C.neg g := by
  apply add_right_cancel C (f := g)
  rw [H, C.neg_add_cancel]

private theorem eq_of_add_neg_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (H : C.add f (C.neg g) = C.zero X Y) : f = g := by
  have h1 := eq_neg_of_add_eq_zero C H
  rw [neg_neg C] at h1
  exact h1

private theorem comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply eq_neg_of_add_eq_zero C
  rw [← C.comp_add, C.neg_add_cancel, C.comp_zero]

private theorem neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply eq_neg_of_add_eq_zero C
  rw [← C.add_comp, C.neg_add_cancel, C.zero_comp]

private theorem neg_add {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  symm
  apply eq_neg_of_add_eq_zero C
  calc C.add (C.add (C.neg f) (C.neg g)) (C.add f g)
      = C.add (C.neg f) (C.add (C.neg g) (C.add f g)) := C.add_assoc _ _ _
    _ = C.add (C.neg f) (C.add (C.neg g) (C.add g f)) := by rw [C.add_comm f g]
    _ = C.add (C.neg f) (C.add (C.add (C.neg g) g) f) := by rw [← C.add_assoc (C.neg g)]
    _ = C.add (C.neg f) f := by rw [C.neg_add_cancel, C.zero_add]
    _ = C.zero X Y := C.neg_add_cancel f

private theorem hom_from_zeroObj {Z X : C.Obj} (hZ : IsZeroObj C Z) (f : C.Hom Z X) :
    f = C.zero Z X := by
  calc f = C.comp f (C.id Z) := (C.comp_id f).symm
    _ = C.comp f (C.zero Z Z) := by rw [hZ]
    _ = C.zero Z X := C.comp_zero f

private theorem hom_to_zeroObj {X Z : C.Obj} (hZ : IsZeroObj C Z) (f : C.Hom X Z) :
    f = C.zero X Z := by
  calc f = C.comp (C.id Z) f := (C.id_comp f).symm
    _ = C.comp (C.zero Z Z) f := by rw [hZ]
    _ = C.zero X Z := C.zero_comp f

private theorem isMono_of_isKernel {K X Y : C.Obj} {k : C.Hom K X} {f : C.Hom X Y}
    (hk : IsKernel C k f) : IsMono C k := by
  intro W g₁ g₂ heq
  have h0 : C.comp f (C.comp k g₁) = C.zero W Y := by
    rw [C.assoc, hk.1, C.zero_comp]
  obtain ⟨u, _, hu⟩ := hk.2 (C.comp k g₁) h0
  exact (hu g₁ rfl).trans (hu g₂ heq.symm).symm

private theorem isEpi_of_isCokernel {X Y Q : C.Obj} {q : C.Hom Y Q} {f : C.Hom X Y}
    (hq : IsCokernel C q f) : IsEpi C q := by
  intro Z g₁ g₂ heq
  have h0 : C.comp (C.comp g₁ q) f = C.zero X Z := by
    rw [← C.assoc, hq.1, C.comp_zero]
  obtain ⟨u, _, hu⟩ := hq.2 (C.comp g₁ q) h0
  exact (hu g₁ rfl).trans (hu g₂ heq.symm).symm

private theorem isIso_of_isMono_of_isEpi_of_abelian (hAb : IsAbelianCategory C)
    {X Y : C.Obj} {f : C.Hom X Y} (hm : IsMono C f) (he : IsEpi C f) :
    C.IsIso f := by
  obtain ⟨Z, g, hker⟩ := hAb.2.2.1 f hm
  have hg0 : g = C.zero Y Z := he g (C.zero Y Z) (by rw [hker.1, C.zero_comp])
  have hgid : C.comp g (C.id Y) = C.zero Y Z := by rw [hg0, C.zero_comp]
  obtain ⟨s, hs, _⟩ := hker.2 (C.id Y) hgid
  refine ⟨s, ?_, hs⟩
  exact hm (C.comp s f) (C.id X) (by rw [C.assoc, hs, C.id_comp, C.comp_id])

private theorem isMono_of_retraction {X Y : C.Obj} {i : C.Hom X Y} {r : C.Hom Y X}
    (hri : C.comp r i = C.id X) : IsMono C i := by
  intro W g₁ g₂ heq
  calc g₁ = C.comp (C.id X) g₁ := (C.id_comp g₁).symm
    _ = C.comp (C.comp r i) g₁ := by rw [hri]
    _ = C.comp r (C.comp i g₁) := (C.assoc r i g₁).symm
    _ = C.comp r (C.comp i g₂) := by rw [heq]
    _ = C.comp (C.comp r i) g₂ := C.assoc r i g₂
    _ = g₂ := by rw [hri, C.id_comp]

private theorem isEpi_of_section {Y Z : C.Obj} {p : C.Hom Y Z} {s : C.Hom Z Y}
    (hps : C.comp p s = C.id Z) : IsEpi C p := by
  intro W g₁ g₂ heq
  calc g₁ = C.comp g₁ (C.id Z) := (C.comp_id g₁).symm
    _ = C.comp g₁ (C.comp p s) := by rw [hps]
    _ = C.comp (C.comp g₁ p) s := C.assoc g₁ p s
    _ = C.comp (C.comp g₂ p) s := by rw [heq]
    _ = C.comp g₂ (C.comp p s) := (C.assoc g₂ p s).symm
    _ = g₂ := by rw [hps, C.comp_id]

private theorem isKernel_biproduct_inl (X Z : C.Obj) :
    IsKernel C (C.inl X Z) (C.snd X Z) := by
  refine ⟨C.snd_inl X Z, fun {W} t ht => ?_⟩
  refine ⟨C.comp (C.fst X Z) t, ?_, fun u hu => ?_⟩
  · calc C.comp (C.inl X Z) (C.comp (C.fst X Z) t)
        = C.comp (C.comp (C.inl X Z) (C.fst X Z)) t := C.assoc _ _ _
      _ = C.add (C.comp (C.comp (C.inl X Z) (C.fst X Z)) t)
            (C.comp (C.comp (C.inr X Z) (C.snd X Z)) t) := by
          rw [← C.assoc (C.inr X Z), ht, C.comp_zero, add_zero C]
      _ = C.comp (C.add (C.comp (C.inl X Z) (C.fst X Z))
            (C.comp (C.inr X Z) (C.snd X Z))) t := (C.add_comp _ _ _).symm
      _ = t := by rw [C.inl_fst_add_inr_snd, C.id_comp]
  · rw [← hu, C.assoc, C.fst_inl, C.id_comp]

private theorem isCokernel_biproduct_snd (X Z : C.Obj) :
    IsCokernel C (C.snd X Z) (C.inl X Z) := by
  refine ⟨C.snd_inl X Z, fun {W} t ht => ?_⟩
  refine ⟨C.comp t (C.inr X Z), ?_, fun u hu => ?_⟩
  · calc C.comp (C.comp t (C.inr X Z)) (C.snd X Z)
        = C.comp t (C.comp (C.inr X Z) (C.snd X Z)) := (C.assoc _ _ _).symm
      _ = C.add (C.comp t (C.comp (C.inl X Z) (C.fst X Z)))
            (C.comp t (C.comp (C.inr X Z) (C.snd X Z))) := by
          rw [C.assoc t (C.inl X Z), ht, C.zero_comp, C.zero_add]
      _ = C.comp t (C.add (C.comp (C.inl X Z) (C.fst X Z))
            (C.comp (C.inr X Z) (C.snd X Z))) := (C.comp_add _ _ _).symm
      _ = t := by rw [C.inl_fst_add_inr_snd, C.comp_id]
  · rw [← hu, ← C.assoc, C.snd_inr, C.comp_id]

private theorem isSplitConflation_biproduct (X Z : C.Obj) :
    IsSplitConflation C (C.inl X Z) (C.snd X Z) :=
  ⟨isKernel_biproduct_inl C X Z, isCokernel_biproduct_snd C X Z, ⟨C.fst X Z, C.fst_inl X Z⟩⟩

private theorem splitConflation_data {X Y Z : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z}
    (h : IsSplitConflation C i p) :
    ∃ (r : C.Hom Y X) (s : C.Hom Z Y),
      C.comp r i = C.id X ∧ C.comp p s = C.id Z ∧ C.comp r s = C.zero Z X ∧
      C.add (C.comp i r) (C.comp s p) = C.id Y := by
  rcases h with ⟨hker, hcok, ⟨r, hri⟩⟩
  have h1 : C.comp (C.add (C.id Y) (C.neg (C.comp i r))) i = C.zero X Y := by
    rw [C.add_comp, C.id_comp, neg_comp C, ← C.assoc, hri, C.comp_id, add_neg_cancel C]
  obtain ⟨s, hs, _⟩ := hcok.2 (C.add (C.id Y) (C.neg (C.comp i r))) h1
  have hsum : C.add (C.comp i r) (C.comp s p) = C.id Y := by
    rw [hs, C.add_comm (C.comp i r), C.add_assoc, C.neg_add_cancel, add_zero C]
  have hps : C.comp p s = C.id Z := by
    apply isEpi_of_isCokernel C hcok
    calc C.comp (C.comp p s) p = C.comp p (C.comp s p) := (C.assoc _ _ _).symm
      _ = C.add (C.comp p (C.comp i r)) (C.comp p (C.comp s p)) := by
          rw [C.assoc p i r, hker.1, C.zero_comp, C.zero_add]
      _ = C.comp p (C.add (C.comp i r) (C.comp s p)) := (C.comp_add _ _ _).symm
      _ = C.comp (C.id Z) p := by rw [hsum, C.comp_id, C.id_comp]
  have hrs : C.comp r s = C.zero Z X := by
    apply isEpi_of_isCokernel C hcok
    calc C.comp (C.comp r s) p = C.comp r (C.comp s p) := (C.assoc _ _ _).symm
      _ = C.comp r (C.add (C.id Y) (C.neg (C.comp i r))) := by rw [hs]
      _ = C.add (C.comp r (C.id Y)) (C.comp r (C.neg (C.comp i r))) := C.comp_add _ _ _
      _ = C.add r (C.neg r) := by
          rw [C.comp_id, comp_neg C, C.assoc, hri, C.id_comp]
      _ = C.comp (C.zero Z X) p := by rw [add_neg_cancel C, C.zero_comp]
  exact ⟨r, s, hri, hps, hrs, hsum⟩

private theorem isKernel_of_iso {X Y Z X' Y' Z' : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y Z} {i' : C.Hom X' Y'} {p' : C.Hom Y' Z'}
    {fX : C.Hom X X'} {fY : C.Hom Y Y'} {fZ : C.Hom Z Z'}
    (hX : C.IsIso fX) (hY : C.IsIso fY) (hZ : C.IsIso fZ)
    (hi : C.comp fY i = C.comp i' fX) (hp : C.comp fZ p = C.comp p' fY)
    (hker : IsKernel C i p) : IsKernel C i' p' := by
  rcases hX with ⟨gX, hgXfX, hfXgX⟩
  rcases hY with ⟨gY, hgYfY, hfYgY⟩
  rcases hZ with ⟨gZ, hgZfZ, hfZgZ⟩
  have hpi' : C.comp p' i' = C.zero X' Z' := by
    calc C.comp p' i' = C.comp p' (C.comp i' (C.comp fX gX)) := by rw [hfXgX, C.comp_id]
      _ = C.comp (C.comp p' (C.comp i' fX)) gX := by rw [C.assoc, C.assoc, ← C.assoc p']
      _ = C.comp (C.comp (C.comp p' fY) i) gX := by rw [← hi, C.assoc]
      _ = C.comp (C.comp fZ (C.comp p i)) gX := by rw [← hp, ← C.assoc fZ]
      _ = C.zero X' Z' := by rw [hker.1, C.comp_zero, C.zero_comp]
  refine ⟨hpi', fun {W} t ht => ?_⟩
  have hpt : C.comp p (C.comp gY t) = C.zero W Z := by
    calc C.comp p (C.comp gY t)
        = C.comp (C.comp gZ fZ) (C.comp p (C.comp gY t)) := by rw [hgZfZ, C.id_comp]
      _ = C.comp gZ (C.comp (C.comp fZ p) (C.comp gY t)) := by rw [← C.assoc, C.assoc fZ]
      _ = C.comp gZ (C.comp p' (C.comp (C.comp fY gY) t)) := by rw [hp, ← C.assoc, C.assoc fY]
      _ = C.zero W Z := by rw [hfYgY, C.id_comp, ht, C.comp_zero]
  obtain ⟨u, hu, hunique⟩ := hker.2 (C.comp gY t) hpt
  refine ⟨C.comp fX u, ?_, fun v hv => ?_⟩
  · calc C.comp i' (C.comp fX u) = C.comp (C.comp i' fX) u := C.assoc _ _ _
      _ = C.comp (C.comp fY i) u := by rw [← hi]
      _ = C.comp fY (C.comp i u) := (C.assoc _ _ _).symm
      _ = C.comp (C.comp fY gY) t := by rw [hu, C.assoc]
      _ = t := by rw [hfYgY, C.id_comp]
  · have hgv : C.comp i (C.comp gX v) = C.comp gY t := by
      calc C.comp i (C.comp gX v)
          = C.comp (C.comp gY fY) (C.comp i (C.comp gX v)) := by rw [hgYfY, C.id_comp]
        _ = C.comp gY (C.comp (C.comp fY i) (C.comp gX v)) := by rw [← C.assoc, C.assoc fY]
        _ = C.comp gY (C.comp i' (C.comp (C.comp fX gX) v)) := by rw [hi, ← C.assoc, C.assoc fX]
        _ = C.comp gY t := by rw [hfXgX, C.id_comp, hv]
    have hgu := hunique (C.comp gX v) hgv
    calc v = C.comp (C.comp fX gX) v := by rw [hfXgX, C.id_comp]
      _ = C.comp fX (C.comp gX v) := (C.assoc _ _ _).symm
      _ = C.comp fX u := by rw [hgu]

private theorem isCokernel_of_iso {X Y Z X' Y' Z' : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y Z} {i' : C.Hom X' Y'} {p' : C.Hom Y' Z'}
    {fX : C.Hom X X'} {fY : C.Hom Y Y'} {fZ : C.Hom Z Z'}
    (hX : C.IsIso fX) (hY : C.IsIso fY) (hZ : C.IsIso fZ)
    (hi : C.comp fY i = C.comp i' fX) (hp : C.comp fZ p = C.comp p' fY)
    (hcok : IsCokernel C p i) : IsCokernel C p' i' := by
  rcases hX with ⟨gX, hgXfX, hfXgX⟩
  rcases hY with ⟨gY, hgYfY, hfYgY⟩
  rcases hZ with ⟨gZ, hgZfZ, hfZgZ⟩
  have hpi' : C.comp p' i' = C.zero X' Z' := by
    calc C.comp p' i' = C.comp p' (C.comp i' (C.comp fX gX)) := by rw [hfXgX, C.comp_id]
      _ = C.comp (C.comp p' (C.comp i' fX)) gX := by rw [C.assoc, C.assoc, ← C.assoc p']
      _ = C.comp (C.comp (C.comp p' fY) i) gX := by rw [← hi, C.assoc]
      _ = C.comp (C.comp fZ (C.comp p i)) gX := by rw [← hp, ← C.assoc fZ]
      _ = C.zero X' Z' := by rw [hcok.1, C.comp_zero, C.zero_comp]
  refine ⟨hpi', fun {W} t ht => ?_⟩
  have hti : C.comp (C.comp t fY) i = C.zero X W := by
    rw [← C.assoc, hi, C.assoc, ht, C.zero_comp]
  obtain ⟨u, hu, hunique⟩ := hcok.2 (C.comp t fY) hti
  refine ⟨C.comp u gZ, ?_, fun v hv => ?_⟩
  · calc C.comp (C.comp u gZ) p'
        = C.comp (C.comp (C.comp u gZ) p') (C.comp fY gY) := by rw [hfYgY, C.comp_id]
      _ = C.comp (C.comp u (C.comp gZ (C.comp p' fY))) gY := by
          rw [C.assoc, ← C.assoc (C.comp u gZ), ← C.assoc u]
      _ = C.comp (C.comp u (C.comp (C.comp gZ fZ) p)) gY := by rw [← hp, C.assoc gZ]
      _ = C.comp (C.comp t fY) gY := by rw [hgZfZ, C.id_comp, hu]
      _ = t := by rw [← C.assoc, hfYgY, C.comp_id]
  · have hvf : C.comp (C.comp v fZ) p = C.comp t fY := by
      rw [← C.assoc, hp, C.assoc, hv]
    have hvu := hunique (C.comp v fZ) hvf
    calc v = C.comp v (C.comp fZ gZ) := by rw [hfZgZ, C.comp_id]
      _ = C.comp (C.comp v fZ) gZ := C.assoc _ _ _
      _ = C.comp u gZ := by rw [hvu]

end AdditiveAlgebra

/-! ### Section 1: Part (1) — `IsAbelianCategory (banachModCat A) ↔ Subsingleton A` -/

section BanachModules

variable (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- When `A` is the zero Banach algebra (`Subsingleton A`), every unital left Banach `A`-module
is subsingleton. -/
private theorem banachModule_subsingleton_of_subsingleton [Subsingleton A]
    (M : BanachModule A) : Subsingleton M.carrier := by
  constructor
  intro x y
  have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
  have hx : x = 0 := by
    calc x = (1 : A) • x := (one_smul A x).symm
      _ = (0 : A) • x := by rw [h10]
      _ = 0 := zero_smul A x
  have hy : y = 0 := by
    calc y = (1 : A) • y := (one_smul A y).symm
      _ = (0 : A) • y := by rw [h10]
      _ = 0 := zero_smul A y
  rw [hx, hy]

private theorem banachModCat_isAbelian_of_subsingleton [Subsingleton A] :
    IsAbelianCategory (banachModCat A) := by
  have hhom_sub : ∀ (M N : BanachModule A) (f g : (banachModCat A).Hom M N), f = g := by
    intro M N f g
    have hsub : Subsingleton N.carrier := banachModule_subsingleton_of_subsingleton A N
    cases f with | up f' =>
    cases g with | up g' =>
    congr 1; apply ContinuousLinearMap.ext; intro x; exact @Subsingleton.elim _ hsub _ _
  have hker_all : ∀ {K M N : BanachModule A} (k : (banachModCat A).Hom K M)
      (f : (banachModCat A).Hom M N), IsKernel (banachModCat A) k f := by
    intro K M N k f
    refine ⟨hhom_sub K N _ _, fun {W} t _ => ?_⟩
    exact ⟨(banachModCat A).zero W K, hhom_sub W M _ _, fun u _ => hhom_sub W K u _⟩
  have hcok_all : ∀ {M N Q : BanachModule A} (q : (banachModCat A).Hom N Q)
      (f : (banachModCat A).Hom M N), IsCokernel (banachModCat A) q f := by
    intro M N Q q f
    refine ⟨hhom_sub M Q _ _, fun {Z} t _ => ?_⟩
    exact ⟨(banachModCat A).zero Q Z, hhom_sub N Z _ _, fun u _ => hhom_sub Q Z u _⟩
  refine ⟨fun {M N} f => ⟨M, (banachModCat A).id M, hker_all _ f⟩,
          fun {M N} f => ⟨N, (banachModCat A).id N, hcok_all _ f⟩,
          fun {M N} f _ => ⟨N, (banachModCat A).id N, hker_all f _⟩,
          fun {M N} f _ => ⟨M, (banachModCat A).id M, hcok_all f _⟩⟩

/-- Scalar multiplication of `A` on `ℓ¹(ℕ, A)` by coordinatewise left multiplication. -/
private noncomputable def l1SMul (a : A) (x : lp (fun _ : ℕ => A) 1) :
    lp (fun _ : ℕ => A) 1 :=
  ⟨fun n => a * x.1 n, Memℓp.const_mul (lp.memℓp x) a⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem l1_norm_eq_tsum (x : lp (fun _ : ℕ => A) 1) :
    ‖x‖ = ∑' n : ℕ, ‖x.1 n‖ := by
  have h := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (1 : ENNReal).toReal) x
  simpa using h

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem l1_summable_norm (x : lp (fun _ : ℕ => A) 1) :
    Summable (fun n : ℕ => ‖x.1 n‖) := by
  have hm := lp.memℓp x
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)] at hm
  simpa using hm

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem l1SMul_norm_le (a : A) (x : lp (fun _ : ℕ => A) 1) :
    ‖l1SMul A a x‖ ≤ ‖a‖ * ‖x‖ := by
  rw [l1_norm_eq_tsum A (l1SMul A a x), l1_norm_eq_tsum A x, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => norm_mul_le a (x.1 n))
    (l1_summable_norm A (l1SMul A a x)) ((l1_summable_norm A x).mul_left ‖a‖)

/-- The left Banach `A`-module `ℓ¹(ℕ, A)`. -/
private noncomputable def l1BanachModule : BanachModule A where
  carrier := lp (fun _ : ℕ => A) 1
  moduleA :=
    { smul := l1SMul A
      one_smul := fun x => by ext n; exact one_mul (x.1 n)
      mul_smul := fun a b x => by ext n; exact mul_assoc a b (x.1 n)
      smul_zero := fun a => by ext n; exact mul_zero a
      smul_add := fun a x y => by ext n; exact mul_add a (x.1 n) (y.1 n)
      add_smul := fun a b x => by ext n; exact add_mul a b (x.1 n)
      zero_smul := fun x => by ext n; exact zero_mul (x.1 n) }
  boundedSMulA :=
    IsBoundedSMul.of_norm_smul_le (fun a x => l1SMul_norm_le A a x)

/-- The diagonal operator `T : ℓ¹(ℕ, A) → ℓ¹(ℕ, A)` given by `(T x)_n = (n + 1)⁻¹ • x_n`. -/
private noncomputable def diagLinearMap :
    (l1BanachModule A).carrier →ₗ[A] (l1BanachModule A).carrier where
  toFun := fun x =>
    ⟨fun n => ((n + 1 : ℝ)⁻¹) • x.1 n,
      Memℓp.mono' (lp.memℓp x) (fun n => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hinv : ((n + 1 : ℝ)⁻¹) ≤ 1 := by
          rw [inv_le_one₀ (by positivity)]
          linarith
        calc ((n + 1 : ℝ)⁻¹) * ‖x.1 n‖ ≤ 1 * ‖x.1 n‖ :=
              mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
          _ = ‖x.1 n‖ := one_mul _)⟩
  map_add' := fun x y => by apply lp.ext; funext n; exact smul_add _ _ _
  map_smul' := fun a x => by
    apply lp.ext; funext n
    change ((n + 1 : ℝ)⁻¹) • (a * x.1 n) = a * (((n + 1 : ℝ)⁻¹) • x.1 n)
    exact (Algebra.mul_smul_comm ((n + 1 : ℝ)⁻¹) a (x.1 n)).symm

private noncomputable def diagOp :
    (banachModCat A).Hom (l1BanachModule A) (l1BanachModule A) :=
  ULift.up <| LinearMap.mkContinuous (diagLinearMap A) 1 (fun x => by
    rw [one_mul]
    calc ‖(diagLinearMap A x : lp (fun _ : ℕ => A) 1)‖
        = ∑' n : ℕ, ‖(diagLinearMap A x).1 n‖ := l1_norm_eq_tsum A (diagLinearMap A x)
      _ ≤ ∑' n : ℕ, ‖x.1 n‖ := by
          refine Summable.tsum_le_tsum (fun n => ?_)
            (l1_summable_norm A (diagLinearMap A x)) (l1_summable_norm A x)
          change ‖((n + 1 : ℝ)⁻¹) • x.1 n‖ ≤ ‖x.1 n‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hinv : ((n + 1 : ℝ)⁻¹) ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            linarith
          calc ((n + 1 : ℝ)⁻¹) * ‖x.1 n‖ ≤ 1 * ‖x.1 n‖ :=
                mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
            _ = ‖x.1 n‖ := one_mul _
      _ = ‖(x : lp (fun _ : ℕ => A) 1)‖ := (l1_norm_eq_tsum A x).symm)

private theorem diagOp_isMono : IsMono (banachModCat A) (diagOp A) := by
  intro (W : BanachModule A) f g hfg
  cases f with | up f' =>
  cases g with | up g' =>
  congr 1
  apply ContinuousLinearMap.ext; intro w; apply lp.ext; funext n
  have h1 : (diagOp A).down (f' w) = (diagOp A).down (g' w) := by
    have := congrArg (fun h => h.down w) hfg
    exact this
  have h2 : ((n + 1 : ℝ)⁻¹) • (f' w).1 n = ((n + 1 : ℝ)⁻¹) • (g' w).1 n :=
    congrArg (fun z => z.1 n) h1
  have h3 := congrArg (fun z : A => (n + 1 : ℝ) • z) h2
  simp only [smul_smul, mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0), one_smul] at h3
  exact h3

private theorem diagOp_apply_single (n : ℕ) (a : A) :
    (diagOp A).down (lp.single (E := fun _ : ℕ => A) 1 n a) =
      lp.single (E := fun _ : ℕ => A) 1 n (((n + 1 : ℝ)⁻¹) • a) := by
  apply lp.ext; funext k
  change ((k + 1 : ℝ)⁻¹) • (lp.single (E := fun _ : ℕ => A) 1 n a).1 k =
    (lp.single (E := fun _ : ℕ => A) 1 n (((n + 1 : ℝ)⁻¹) • a)).1 k
  by_cases hk : k = n
  · subst hk; simp [lp.single_apply]
  · simp [lp.single_apply, hk]

private theorem diagOp_isEpi : IsEpi (banachModCat A) (diagOp A) := by
  intro (Z : BanachModule A) f g hfg
  cases f with | up f' =>
  cases g with | up g' =>
  congr 1
  apply ContinuousLinearMap.ext; intro x
  have hsingle : ∀ n : ℕ, f' (lp.single 1 n (x.1 n)) = g' (lp.single 1 n (x.1 n)) := by
    intro n
    have hpre : lp.single 1 n (x.1 n) = (diagOp A).down (lp.single 1 n ((n + 1 : ℝ) • x.1 n)) := by
      rw [diagOp_apply_single, smul_smul, inv_mul_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0),
        one_smul]
    rw [hpre]
    exact congrArg (fun h => h.down (lp.single 1 n ((n + 1 : ℝ) • x.1 n))) hfg
  have hsum : HasSum (fun n : ℕ => lp.single (E := fun _ : ℕ => A) 1 n (x.1 n)) x :=
    lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) x
  have hf := hsum.map f' f'.continuous
  have hg := hsum.map g' g'.continuous
  have hf' : HasSum (g' ∘ fun n => lp.single (E := fun _ : ℕ => A) 1 n (x.1 n)) (f' x) := by
    convert hf using 1
    · funext n
      exact (hsingle n).symm
    · rfl
  exact hf'.unique hg

private theorem diagOp_not_isIso (a₀ : A) (ha₀ : a₀ ≠ 0) :
    ¬ (banachModCat A).IsIso (diagOp A) := by
  rintro ⟨S, hST, _⟩
  have hcont : Continuous S.down := S.down.continuous
  have hS0 : S.down 0 = 0 := S.down.map_zero
  have hlim_x : Filter.Tendsto
      (fun k : ℕ => (diagOp A).down (lp.single 1 k a₀)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ k : ℕ, ‖(diagOp A).down (lp.single 1 k a₀)‖ = ((k + 1 : ℝ)⁻¹) * ‖a₀‖ := by
      intro k
      rw [diagOp_apply_single]
      calc ‖(lp.single (E := fun _ : ℕ => A) 1 k (((k + 1 : ℝ)⁻¹) • a₀))‖
          = ‖((k + 1 : ℝ)⁻¹) • a₀‖ :=
            lp.norm_single (E := fun _ : ℕ => A) (by simp : (0 : ENNReal) < 1) k (((k + 1 : ℝ)⁻¹) • a₀)
        _ = ((k + 1 : ℝ)⁻¹) * ‖a₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp_rw [hnorm]
    have hinv : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using hinv.mul_const ‖a₀‖
  have hlim_S : Filter.Tendsto
      (fun k : ℕ => S.down ((diagOp A).down (lp.single 1 k a₀))) Filter.atTop (nhds 0) := by
    rw [← hS0]
    exact (hcont.tendsto 0).comp hlim_x
  have hnorm_S : Filter.Tendsto
      (fun k : ℕ => ‖S.down ((diagOp A).down (lp.single 1 k a₀))‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlim_S
  have hconst : ∀ k : ℕ, ‖S.down ((diagOp A).down (lp.single 1 k a₀))‖ = ‖a₀‖ := by
    intro k
    have hSTk : S.down ((diagOp A).down (lp.single 1 k a₀)) = lp.single 1 k a₀ :=
      congrArg (fun h => h.down (lp.single 1 k a₀)) hST
    rw [hSTk]; exact lp.norm_single (E := fun _ : ℕ => A) (by simp : (0 : ENNReal) < 1) k a₀
  simp_rw [hconst] at hnorm_S
  have h0 : ‖a₀‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_S
  exact ha₀ (norm_eq_zero.mp h0)

private theorem part1_banach_abelian_iff :
    IsAbelianCategory (banachModCat A) ↔ Subsingleton A := by
  constructor
  · intro hAb
    by_contra hnot
    have hne : ∃ a₀ : A, a₀ ≠ 0 := by
      by_contra hall
      apply hnot
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := by
        by_contra hxn; exact hall ⟨x, hxn⟩
      have hy : y = 0 := by
        by_contra hyn; exact hall ⟨y, hyn⟩
      rw [hx, hy]
    rcases hne with ⟨a₀, ha₀⟩
    have hiso : (banachModCat A).IsIso (diagOp A) :=
      isIso_of_isMono_of_isEpi_of_abelian (banachModCat A) hAb
        (diagOp_isMono A) (diagOp_isEpi A)
    exact diagOp_not_isIso A a₀ ha₀ hiso
  · intro hSub
    exact banachModCat_isAbelian_of_subsingleton A

end BanachModules

/-! ### Section 2: Part (2) — Split Exact Structure on Every Additive Category -/

section SplitExactStructure

variable (C : AdditiveCategory.{u})

private theorem isSplitConflation_closed_under_iso {X Y Z X' Y' Z' : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y Z} {i' : C.Hom X' Y'} {p' : C.Hom Y' Z'}
    (fX : C.Hom X X') (fY : C.Hom Y Y') (fZ : C.Hom Z Z')
    (hX : C.IsIso fX) (hY : C.IsIso fY) (hZ : C.IsIso fZ)
    (hi : C.comp fY i = C.comp i' fX) (hp : C.comp fZ p = C.comp p' fY)
    (h : IsSplitConflation C i p) : IsSplitConflation C i' p' := by
  rcases h with ⟨hker, hcok, ⟨r, hri⟩⟩
  refine ⟨isKernel_of_iso C hX hY hZ hi hp hker,
          isCokernel_of_iso C hX hY hZ hi hp hcok, ?_⟩
  rcases hX with ⟨gX, _, hfXgX⟩
  rcases hY with ⟨gY, hgYfY, _⟩
  refine ⟨C.comp fX (C.comp r gY), ?_⟩
  calc C.comp (C.comp fX (C.comp r gY)) i'
      = C.comp (C.comp fX (C.comp r gY)) (C.comp i' (C.comp fX gX)) := by rw [hfXgX, C.comp_id]
    _ = C.comp (C.comp fX (C.comp r (C.comp gY (C.comp i' fX)))) gX := by
        rw [← C.assoc fX, ← C.assoc r, C.assoc i', C.assoc gY, C.assoc r, C.assoc fX]
    _ = C.comp (C.comp fX (C.comp r (C.comp (C.comp gY fY) i))) gX := by
        rw [← hi, C.assoc gY]
    _ = C.comp (C.comp fX (C.comp r i)) gX := by rw [hgYfY, C.id_comp]
    _ = C.id X' := by rw [hri, C.comp_id, hfXgX]

private theorem isSplitConflation_id_inflation (X : C.Obj) :
    IsSplitConflation C (C.id X) (C.zero X C.zeroObj) := by
  refine ⟨⟨C.zero_comp _, fun {W} t _ => ⟨t, C.id_comp t, fun u hu => by rw [← hu, C.id_comp]⟩⟩,
          ⟨C.zero_comp _, fun {W} t ht => ?_⟩, ⟨C.id X, C.id_comp _⟩⟩
  rw [C.comp_id] at ht
  refine ⟨C.zero C.zeroObj W, ?_, fun u _ => hom_from_zeroObj C C.zeroObj_id u⟩
  dsimp only; rw [C.comp_zero, ht]

private theorem isSplitConflation_id_deflation (X : C.Obj) :
    IsSplitConflation C (C.zero C.zeroObj X) (C.id X) := by
  refine ⟨⟨C.comp_zero _, fun {W} t ht => ?_⟩,
          ⟨C.comp_zero _, fun {W} t _ => ⟨t, C.comp_id t, fun u hu => by rw [← hu, C.comp_id]⟩⟩,
          ⟨C.zero X C.zeroObj, (hom_to_zeroObj C C.zeroObj_id _).trans C.zeroObj_id.symm⟩⟩
  rw [C.id_comp] at ht
  refine ⟨C.zero W C.zeroObj, ?_, fun u _ => hom_to_zeroObj C C.zeroObj_id u⟩
  dsimp only; rw [C.zero_comp, ht]

private theorem isSplitConflation_comp_inflation {X Y Z W U : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y W} {j : C.Hom Y Z} {q : C.Hom Z U}
    (hi : IsSplitConflation C i p) (hj : IsSplitConflation C j q) :
    ∃ (V : C.Obj) (r : C.Hom Z V), IsSplitConflation C (C.comp j i) r := by
  obtain ⟨r₁, s₁, hr₁i, hps₁, hr₁s₁, hsum₁⟩ := splitConflation_data C hi
  obtain ⟨r₂, s₂, hr₂j, hqs₂, hr₂s₂, hsum₂⟩ := splitConflation_data C hj
  let V := C.biproduct W U
  let r : C.Hom Z V := C.add (C.comp (C.inl W U) (C.comp p r₂)) (C.comp (C.inr W U) q)
  let ret : C.Hom Z X := C.comp r₁ r₂
  let sec : C.Hom V Z := C.add (C.comp (C.comp j s₁) (C.fst W U)) (C.comp s₂ (C.snd W U))
  have hret_ji : C.comp ret (C.comp j i) = C.id X := by
    calc C.comp (C.comp r₁ r₂) (C.comp j i)
        = C.comp r₁ (C.comp (C.comp r₂ j) i) := by rw [← C.assoc, C.assoc r₂]
      _ = C.id X := by rw [hr₂j, C.id_comp, hr₁i]
  have hr_ji : C.comp r (C.comp j i) = C.zero X V := by
    rw [C.add_comp, ← C.assoc (C.inl W U), ← C.assoc p, C.assoc r₂ j i, hr₂j, C.id_comp,
      hi.1.1, C.comp_zero, C.zero_add, ← C.assoc (C.inr W U), C.assoc q j i, hj.1.1,
      C.zero_comp, C.comp_zero]
  have hr_sec : C.comp r sec = C.id V := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    have h1 : C.comp (C.comp (C.inl W U) (C.comp p r₂)) (C.comp (C.comp j s₁) (C.fst W U)) =
        C.comp (C.inl W U) (C.fst W U) := by
      rw [← C.assoc, ← C.assoc, C.assoc r₂, C.assoc r₂, hr₂j, C.id_comp,
        C.assoc p s₁, hps₁, C.id_comp]
    have h2 : C.comp (C.comp (C.inl W U) (C.comp p r₂)) (C.comp s₂ (C.snd W U)) = C.zero V V := by
      rw [← C.assoc, ← C.assoc, C.assoc r₂, hr₂s₂, C.zero_comp, C.comp_zero, C.comp_zero]
    have h3 : C.comp (C.comp (C.inr W U) q) (C.comp (C.comp j s₁) (C.fst W U)) = C.zero V V := by
      rw [← C.assoc, C.assoc q, C.assoc q, hj.1.1, C.zero_comp, C.zero_comp, C.comp_zero]
    have h4 : C.comp (C.comp (C.inr W U) q) (C.comp s₂ (C.snd W U)) =
        C.comp (C.inr W U) (C.snd W U) := by
      rw [← C.assoc, C.assoc q, hqs₂, C.id_comp]
    rw [h1, h2, h3, h4, add_zero C, C.zero_add, C.inl_fst_add_inr_snd]
  have hdecomp : C.add (C.comp (C.comp j i) ret) (C.comp sec r) = C.id Z := by
    have hsr : C.comp sec r = C.add (C.comp j (C.comp s₁ (C.comp p r₂))) (C.comp s₂ q) := by
      rw [C.add_comp, C.comp_add, C.comp_add]
      have a1 : C.comp (C.comp (C.comp j s₁) (C.fst W U)) (C.comp (C.inl W U) (C.comp p r₂)) =
          C.comp j (C.comp s₁ (C.comp p r₂)) := by
        rw [← C.assoc, C.assoc (C.fst W U), C.fst_inl, C.id_comp, ← C.assoc]
      have a2 : C.comp (C.comp (C.comp j s₁) (C.fst W U)) (C.comp (C.inr W U) q) = C.zero Z Z := by
        rw [← C.assoc, C.assoc (C.fst W U), C.fst_inr, C.zero_comp, C.comp_zero]
      have a3 : C.comp (C.comp s₂ (C.snd W U)) (C.comp (C.inl W U) (C.comp p r₂)) = C.zero Z Z := by
        rw [← C.assoc, C.assoc (C.snd W U), C.snd_inl, C.zero_comp, C.comp_zero]
      have a4 : C.comp (C.comp s₂ (C.snd W U)) (C.comp (C.inr W U) q) = C.comp s₂ q := by
        rw [← C.assoc, C.assoc (C.snd W U), C.snd_inr, C.id_comp]
      rw [a1, a2, a3, a4, add_zero C, C.zero_add]
    rw [hsr, ← C.add_assoc]
    have hmid : C.add (C.comp (C.comp j i) ret) (C.comp j (C.comp s₁ (C.comp p r₂))) =
        C.comp j r₂ := by
      calc C.add (C.comp (C.comp j i) (C.comp r₁ r₂)) (C.comp j (C.comp s₁ (C.comp p r₂)))
          = C.add (C.comp j (C.comp (C.comp i r₁) r₂)) (C.comp j (C.comp (C.comp s₁ p) r₂)) := by
              rw [← C.assoc j i, C.assoc i r₁, C.assoc s₁ p]
        _ = C.comp j (C.comp (C.add (C.comp i r₁) (C.comp s₁ p)) r₂) := by
              rw [← C.comp_add, ← C.add_comp]
        _ = C.comp j r₂ := by rw [hsum₁, C.id_comp]
    rw [hmid, hsum₂]
  refine ⟨V, r, ?_, ?_, ⟨ret, hret_ji⟩⟩
  · refine ⟨hr_ji, fun {T} t ht => ?_⟩
    refine ⟨C.comp ret t, ?_, fun u hu => ?_⟩
    · calc C.comp (C.comp j i) (C.comp ret t)
          = C.add (C.comp (C.comp (C.comp j i) ret) t) (C.comp (C.comp sec r) t) := by
              rw [C.assoc, ← C.assoc sec, ht, C.comp_zero, add_zero C]
        _ = C.comp (C.add (C.comp (C.comp j i) ret) (C.comp sec r)) t := (C.add_comp _ _ _).symm
        _ = t := by rw [hdecomp, C.id_comp]
    · rw [← hu, C.assoc, hret_ji, C.id_comp]
  · refine ⟨hr_ji, fun {T} t ht => ?_⟩
    refine ⟨C.comp t sec, ?_, fun u hu => ?_⟩
    · calc C.comp (C.comp t sec) r
          = C.add (C.comp t (C.comp (C.comp j i) ret)) (C.comp t (C.comp sec r)) := by
              rw [← C.assoc, C.assoc t (C.comp j i), ht, C.zero_comp, C.zero_add]
        _ = C.comp t (C.add (C.comp (C.comp j i) ret) (C.comp sec r)) := (C.comp_add _ _ _).symm
        _ = t := by rw [hdecomp, C.comp_id]
    · rw [← hu, ← C.assoc, hr_sec, C.comp_id]

private theorem isSplitConflation_comp_deflation {X Y Z W U : C.Obj}
    {i : C.Hom W X} {p : C.Hom X Y} {j : C.Hom U Y} {q : C.Hom Y Z}
    (hp : IsSplitConflation C i p) (hq : IsSplitConflation C j q) :
    ∃ (V : C.Obj) (k : C.Hom V X), IsSplitConflation C k (C.comp q p) := by
  obtain ⟨r₁, s₁, hr₁i, hps₁, hr₁s₁, hsum₁⟩ := splitConflation_data C hp
  obtain ⟨r₂, s₂, hr₂j, hqs₂, hr₂s₂, hsum₂⟩ := splitConflation_data C hq
  let V := C.biproduct W U
  let k : C.Hom V X := C.add (C.comp i (C.fst W U)) (C.comp (C.comp s₁ j) (C.snd W U))
  let ret : C.Hom X V := C.add (C.comp (C.inl W U) r₁) (C.comp (C.inr W U) (C.comp r₂ p))
  let sec : C.Hom Z X := C.comp s₁ s₂
  have hqp_sec : C.comp (C.comp q p) sec = C.id Z := by
    calc C.comp (C.comp q p) (C.comp s₁ s₂)
        = C.comp q (C.comp (C.comp p s₁) s₂) := by rw [← C.assoc, C.assoc p]
      _ = C.id Z := by rw [hps₁, C.id_comp, hqs₂]
  have hqp_k : C.comp (C.comp q p) k = C.zero V Z := by
    rw [C.comp_add, C.assoc (C.comp q p), ← C.assoc q, hp.1.1, C.comp_zero, C.zero_comp,
      C.zero_add, C.assoc (C.comp q p), ← C.assoc q, C.assoc p s₁ j, hps₁, C.id_comp,
      hq.1.1, C.zero_comp]
  have hret_k : C.comp ret k = C.id V := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    have h1 : C.comp (C.comp (C.inl W U) r₁) (C.comp i (C.fst W U)) =
        C.comp (C.inl W U) (C.fst W U) := by
      rw [← C.assoc, C.assoc r₁, hr₁i, C.id_comp]
    have h2 : C.comp (C.comp (C.inl W U) r₁) (C.comp (C.comp s₁ j) (C.snd W U)) = C.zero V V := by
      rw [← C.assoc, C.assoc r₁, C.assoc r₁, hr₁s₁, C.zero_comp, C.zero_comp, C.comp_zero]
    have h3 : C.comp (C.comp (C.inr W U) (C.comp r₂ p)) (C.comp i (C.fst W U)) = C.zero V V := by
      rw [← C.assoc, ← C.assoc, C.assoc p, hp.1.1, C.zero_comp, C.comp_zero, C.comp_zero]
    have h4 : C.comp (C.comp (C.inr W U) (C.comp r₂ p)) (C.comp (C.comp s₁ j) (C.snd W U)) =
        C.comp (C.inr W U) (C.snd W U) := by
      rw [← C.assoc, ← C.assoc, C.assoc p, C.assoc p, hps₁, C.id_comp,
        C.assoc r₂ j, hr₂j, C.id_comp]
    rw [h1, h2, h3, h4, add_zero C, C.zero_add, C.inl_fst_add_inr_snd]
  have hdecomp : C.add (C.comp k ret) (C.comp sec (C.comp q p)) = C.id X := by
    have hkr : C.comp k ret = C.add (C.comp i r₁) (C.comp s₁ (C.comp (C.comp j r₂) p)) := by
      rw [C.add_comp, C.comp_add, C.comp_add]
      have a1 : C.comp (C.comp i (C.fst W U)) (C.comp (C.inl W U) r₁) = C.comp i r₁ := by
        rw [← C.assoc, C.assoc (C.fst W U), C.fst_inl, C.id_comp]
      have a2 : C.comp (C.comp i (C.fst W U)) (C.comp (C.inr W U) (C.comp r₂ p)) = C.zero X X := by
        rw [← C.assoc, C.assoc (C.fst W U), C.fst_inr, C.zero_comp, C.comp_zero]
      have a3 : C.comp (C.comp (C.comp s₁ j) (C.snd W U)) (C.comp (C.inl W U) r₁) = C.zero X X := by
        rw [← C.assoc, C.assoc (C.snd W U), C.snd_inl, C.zero_comp, C.comp_zero]
      have a4 : C.comp (C.comp (C.comp s₁ j) (C.snd W U)) (C.comp (C.inr W U) (C.comp r₂ p)) =
          C.comp s₁ (C.comp (C.comp j r₂) p) := by
        rw [← C.assoc, C.assoc (C.snd W U), C.snd_inr, C.id_comp, ← C.assoc, C.assoc j r₂]
      rw [a1, a2, a3, a4, add_zero C, C.zero_add]
    rw [hkr, C.add_assoc]
    have hmid : C.add (C.comp s₁ (C.comp (C.comp j r₂) p)) (C.comp sec (C.comp q p)) =
        C.comp s₁ p := by
      calc C.add (C.comp s₁ (C.comp (C.comp j r₂) p)) (C.comp (C.comp s₁ s₂) (C.comp q p))
          = C.add (C.comp s₁ (C.comp (C.comp j r₂) p)) (C.comp s₁ (C.comp (C.comp s₂ q) p)) := by
              rw [← C.assoc s₁ s₂, C.assoc s₂ q]
        _ = C.comp s₁ (C.comp (C.add (C.comp j r₂) (C.comp s₂ q)) p) := by
              rw [← C.comp_add, ← C.add_comp]
        _ = C.comp s₁ p := by rw [hsum₂, C.id_comp]
    rw [hmid, hsum₁]
  refine ⟨V, k, ?_, ?_, ⟨ret, hret_k⟩⟩
  · refine ⟨hqp_k, fun {T} t ht => ?_⟩
    refine ⟨C.comp ret t, ?_, fun u hu => ?_⟩
    · calc C.comp k (C.comp ret t)
          = C.add (C.comp (C.comp k ret) t) (C.comp (C.comp sec (C.comp q p)) t) := by
              rw [C.assoc, ← C.assoc sec, ht, C.comp_zero, add_zero C]
        _ = C.comp (C.add (C.comp k ret) (C.comp sec (C.comp q p))) t := (C.add_comp _ _ _).symm
        _ = t := by rw [hdecomp, C.id_comp]
    · rw [← hu, C.assoc, hret_k, C.id_comp]
  · refine ⟨hqp_k, fun {T} t ht => ?_⟩
    refine ⟨C.comp t sec, ?_, fun u hu => ?_⟩
    · calc C.comp (C.comp t sec) (C.comp q p)
          = C.add (C.comp t (C.comp k ret)) (C.comp t (C.comp sec (C.comp q p))) := by
              rw [← C.assoc, C.assoc t k, ht, C.zero_comp, C.zero_add]
        _ = C.comp t (C.add (C.comp k ret) (C.comp sec (C.comp q p))) := (C.comp_add _ _ _).symm
        _ = t := by rw [hdecomp, C.comp_id]
    · rw [← hu, ← C.assoc, hqp_sec, C.comp_id]

private theorem isSplitConflation_pushout {X Y Z X' : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y Z} (f : C.Hom X X') (h : IsSplitConflation C i p) :
    ∃ (Y' : C.Obj) (i' : C.Hom X' Y') (g : C.Hom Y Y') (p' : C.Hom Y' Z),
      IsPushout C i f g i' ∧ IsSplitConflation C i' p' := by
  obtain ⟨r, s, hri, hps, hrs, hsum⟩ := splitConflation_data C h
  let Y' := C.biproduct X' Z
  let i' := C.inl X' Z
  let p' := C.snd X' Z
  let g : C.Hom Y Y' := C.add (C.comp (C.inl X' Z) (C.comp f r)) (C.comp (C.inr X' Z) p)
  refine ⟨Y', i', g, p', ?_, isSplitConflation_biproduct C X' Z⟩
  refine ⟨?_, fun {W} v₁ v₂ hv => ?_⟩
  · rw [C.add_comp, ← C.assoc, ← C.assoc, hri, C.comp_id, ← C.assoc, h.1.1, C.comp_zero,
      add_zero C]
  · let u : C.Hom Y' W := C.add (C.comp v₂ (C.fst X' Z)) (C.comp (C.comp v₁ s) (C.snd X' Z))
    refine ⟨u, ⟨?_, ?_⟩, fun u' ⟨hu₁, hu₂⟩ => ?_⟩
    · calc C.comp u g
          = C.add (C.comp u (C.comp (C.inl X' Z) (C.comp f r)))
              (C.comp u (C.comp (C.inr X' Z) p)) := C.comp_add _ _ _
        _ = C.add (C.comp (C.comp v₂ f) r) (C.comp (C.comp v₁ s) p) := by
            have h1 : C.comp u (C.comp (C.inl X' Z) (C.comp f r)) = C.comp (C.comp v₂ f) r := by
              rw [C.add_comp, ← C.assoc, C.assoc (C.fst X' Z), C.fst_inl, C.id_comp,
                ← C.assoc, C.assoc (C.snd X' Z), C.snd_inl, C.zero_comp, C.comp_zero,
                add_zero C, C.assoc]
            have h2 : C.comp u (C.comp (C.inr X' Z) p) = C.comp (C.comp v₁ s) p := by
              rw [C.add_comp, ← C.assoc, C.assoc (C.fst X' Z), C.fst_inr, C.zero_comp,
                C.comp_zero, C.zero_add, ← C.assoc, C.assoc (C.snd X' Z), C.snd_inr, C.id_comp]
            rw [h1, h2]
        _ = C.add (C.comp v₁ (C.comp i r)) (C.comp v₁ (C.comp s p)) := by
            rw [← hv, ← C.assoc, ← C.assoc]
        _ = v₁ := by rw [← C.comp_add, hsum, C.comp_id]
    · rw [C.add_comp, ← C.assoc, C.fst_inl, C.comp_id, ← C.assoc, C.snd_inl, C.comp_zero,
        add_zero C]
    · have hu's : C.comp u' (C.inr X' Z) = C.comp v₁ s := by
        calc C.comp u' (C.inr X' Z)
            = C.comp u' (C.comp g s) := by
                rw [C.add_comp, ← C.assoc, ← C.assoc, hrs, C.comp_zero, C.comp_zero,
                  C.zero_add, ← C.assoc, hps, C.comp_id]
          _ = C.comp v₁ s := by rw [C.assoc, hu₁]
      calc u' = C.comp u' (C.id Y') := (C.comp_id u').symm
        _ = C.comp u' (C.add (C.comp (C.inl X' Z) (C.fst X' Z))
              (C.comp (C.inr X' Z) (C.snd X' Z))) := by rw [C.inl_fst_add_inr_snd]
        _ = u := by rw [C.comp_add, C.assoc, hu₂, C.assoc, hu's]

private theorem isSplitConflation_pullback {X Y Z Z' : C.Obj}
    {i : C.Hom X Y} {p : C.Hom Y Z} (f : C.Hom Z' Z) (h : IsSplitConflation C i p) :
    ∃ (Y' : C.Obj) (i' : C.Hom X Y') (g : C.Hom Y' Y) (p' : C.Hom Y' Z'),
      IsPullback C g p' p f ∧ IsSplitConflation C i' p' := by
  obtain ⟨r, s, hri, hps, hrs, hsum⟩ := splitConflation_data C h
  let Y' := C.biproduct X Z'
  let i' := C.inl X Z'
  let p' := C.snd X Z'
  let g : C.Hom Y' Y := C.add (C.comp i (C.fst X Z')) (C.comp (C.comp s f) (C.snd X Z'))
  refine ⟨Y', i', g, p', ?_, isSplitConflation_biproduct C X Z'⟩
  refine ⟨?_, fun {W} u₁ u₂ hu => ?_⟩
  · rw [C.comp_add, C.assoc p i, h.1.1, C.zero_comp, C.zero_add,
      C.assoc p, C.assoc p, hps, C.id_comp]
  · let hmap : C.Hom W Y' := C.add (C.comp (C.inl X Z') (C.comp r u₁)) (C.comp (C.inr X Z') u₂)
    refine ⟨hmap, ⟨?_, ?_⟩, fun h' ⟨hh₁, hh₂⟩ => ?_⟩
    · calc C.comp g hmap
          = C.add (C.comp (C.comp i (C.fst X Z')) hmap)
              (C.comp (C.comp (C.comp s f) (C.snd X Z')) hmap) := C.add_comp _ _ _
        _ = C.add (C.comp i (C.comp r u₁)) (C.comp s (C.comp f u₂)) := by
            have h1 : C.comp (C.comp i (C.fst X Z')) hmap = C.comp i (C.comp r u₁) := by
              rw [C.comp_add, ← C.assoc, C.assoc (C.fst X Z'), C.fst_inl, C.id_comp,
                ← C.assoc, C.assoc (C.fst X Z'), C.fst_inr, C.zero_comp, C.comp_zero, add_zero C]
            have h2 : C.comp (C.comp (C.comp s f) (C.snd X Z')) hmap = C.comp s (C.comp f u₂) := by
              rw [C.comp_add, ← C.assoc, C.assoc (C.snd X Z'), C.snd_inl, C.zero_comp,
                C.comp_zero, C.zero_add, ← C.assoc, C.assoc (C.snd X Z'), C.snd_inr, C.id_comp,
                ← C.assoc]
            rw [h1, h2]
        _ = C.add (C.comp (C.comp i r) u₁) (C.comp (C.comp s p) u₁) := by
            rw [← hu, C.assoc, C.assoc]
        _ = u₁ := by rw [← C.add_comp, hsum, C.id_comp]
    · rw [C.comp_add, C.assoc, C.snd_inl, C.zero_comp, C.zero_add, C.assoc, C.snd_inr, C.id_comp]
    · have hh'1 : C.comp (C.fst X Z') h' = C.comp r u₁ := by
        calc C.comp (C.fst X Z') h'
            = C.comp (C.comp r g) h' := by
                rw [C.comp_add, C.assoc r i, hri, C.id_comp, C.assoc r, C.assoc r, hrs,
                  C.zero_comp, C.zero_comp, add_zero C]
          _ = C.comp r u₁ := by rw [← C.assoc, hh₁]
      calc h' = C.comp (C.id Y') h' := (C.id_comp h').symm
        _ = C.comp (C.add (C.comp (C.inl X Z') (C.fst X Z'))
              (C.comp (C.inr X Z') (C.snd X Z'))) h' := by rw [C.inl_fst_add_inr_snd]
        _ = hmap := by rw [C.add_comp, ← C.assoc, hh'1, ← C.assoc, hh₂]

private def splitExactStructure : ExactStructure C where
  conflation := fun i p => IsSplitConflation C i p
  isKernel_of_conflation := fun h => h.1
  isCokernel_of_conflation := fun h => h.2.1
  closed_under_iso := isSplitConflation_closed_under_iso C
  id_inflation := isSplitConflation_id_inflation C
  id_deflation := isSplitConflation_id_deflation C
  comp_inflation := isSplitConflation_comp_inflation C
  comp_deflation := isSplitConflation_comp_deflation C
  pushout_inflation := isSplitConflation_pushout C
  pullback_deflation := isSplitConflation_pullback C

/-- Every exact structure on `C` contains all split conflations (Bühler Lemma 2.7). -/
private theorem exactStructure_contains_split (E' : ExactStructure C)
    {X Y Z : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z} (h : IsSplitConflation C i p) :
    E'.conflation i p := by
  -- Pull back `X → 0` along `Z → 0` using `E'.id_inflation X` and `E'.pullback_deflation`
  have hidX : E'.conflation (C.id X) (C.zero X C.zeroObj) := E'.id_inflation X
  obtain ⟨Y', i', g, p', hpb, hconf'⟩ := E'.pullback_deflation (C.zero Z C.zeroObj) hidX
  -- Show `Y' ≅ X ⊕ Z` with `p'` corresponding to `snd X Z`
  have hcomp0 : C.comp (C.zero X C.zeroObj) (C.fst X Z) =
      C.comp (C.zero Z C.zeroObj) (C.snd X Z) := by
    rw [C.zero_comp, C.zero_comp]
  obtain ⟨φ, ⟨hφg, hφp⟩, _⟩ := hpb.2 (C.fst X Z) (C.snd X Z) hcomp0
  let ψ : C.Hom Y' (C.biproduct X Z) :=
    C.add (C.comp (C.inl X Z) g) (C.comp (C.inr X Z) p')
  have hψφ : C.comp ψ φ = C.id (C.biproduct X Z) := by
    rw [C.add_comp, ← C.assoc, hφg, ← C.assoc, hφp, C.inl_fst_add_inr_snd]
  have hφψ : C.comp φ ψ = C.id Y' := by
    have hpb_eq : C.comp (C.zero X C.zeroObj) g = C.comp (C.zero Z C.zeroObj) p' := hpb.1
    obtain ⟨u, _, hu⟩ := hpb.2 g p' hpb_eq
    have h1 : C.comp g (C.comp φ ψ) = g := by
      rw [C.assoc, hφg, C.comp_add, C.assoc, C.fst_inl, C.id_comp, C.assoc, C.fst_inr,
        C.zero_comp, add_zero C]
    have h2 : C.comp p' (C.comp φ ψ) = p' := by
      rw [C.assoc, hφp, C.comp_add, C.assoc, C.snd_inl, C.zero_comp, C.zero_add,
        C.assoc, C.snd_inr, C.id_comp]
    exact (hu (C.comp φ ψ) ⟨h1, h2⟩).trans (hu (C.id Y') ⟨C.comp_id g, C.comp_id p'⟩).symm
  -- Since `i'` is a kernel of `p'` and `inl X Z` is a kernel of `snd X Z`, `ψ ∘ i' = inl ∘ α`
  -- for an iso `α : X → X`
  have hpi'0 : C.comp (C.snd X Z) (C.comp ψ i') = C.zero X Z := by
    have hsp : C.comp (C.snd X Z) ψ = p' := by
      rw [C.comp_add, C.assoc, C.snd_inl, C.zero_comp, C.zero_add, C.assoc, C.snd_inr, C.id_comp]
    rw [C.assoc, hsp, (E'.isKernel_of_conflation hconf').1]
  obtain ⟨α, hα, _⟩ := (isKernel_biproduct_inl C X Z).2 (C.comp ψ i') hpi'0
  have hp'φinl : C.comp p' (C.comp φ (C.inl X Z)) = C.zero X Z := by
    rw [C.assoc, hφp, C.snd_inl]
  obtain ⟨β, hβ, _⟩ := (E'.isKernel_of_conflation hconf').2 (C.comp φ (C.inl X Z)) hp'φinl
  have hαβ : C.comp α β = C.id X := by
    apply isMono_of_isKernel C (isKernel_biproduct_inl C X Z)
    calc C.comp (C.inl X Z) (C.comp α β)
        = C.comp (C.comp (C.inl X Z) α) β := C.assoc _ _ _
      _ = C.comp (C.comp ψ i') β := by rw [hα]
      _ = C.comp ψ (C.comp i' β) := (C.assoc _ _ _).symm
      _ = C.comp (C.comp ψ φ) (C.inl X Z) := by rw [hβ, C.assoc]
      _ = C.comp (C.inl X Z) (C.id X) := by rw [hψφ, C.id_comp, C.comp_id]
  have hβα : C.comp β α = C.id X := by
    apply isMono_of_isKernel C (E'.isKernel_of_conflation hconf')
    calc C.comp i' (C.comp β α)
        = C.comp (C.comp i' β) α := C.assoc _ _ _
      _ = C.comp (C.comp φ (C.inl X Z)) α := by rw [hβ]
      _ = C.comp φ (C.comp (C.inl X Z) α) := (C.assoc _ _ _).symm
      _ = C.comp (C.comp φ ψ) i' := by rw [hα, C.assoc]
      _ = C.comp i' (C.id X) := by rw [hφψ, C.id_comp, C.comp_id]
  have hbiproduct_in_E' : E'.conflation (C.inl X Z) (C.snd X Z) := by
    apply E'.closed_under_iso α ψ (C.id Z)
      ⟨β, hβα, hαβ⟩ ⟨φ, hφψ, hψφ⟩ ⟨C.id Z, C.id_comp _, C.id_comp _⟩
      hα.symm _ hconf'
    rw [C.id_comp, C.comp_add, C.assoc, C.snd_inl, C.zero_comp, C.zero_add,
      C.assoc, C.snd_inr, C.id_comp]
  -- Now transfer `(inl X Z, snd X Z)` to `(i, p)` via the splitting isomorphism `X ⊕ Z ≅ Y`
  obtain ⟨r, s, hri, hps, hrs, hsum⟩ := splitConflation_data C h
  let u : C.Hom (C.biproduct X Z) Y := C.add (C.comp i (C.fst X Z)) (C.comp s (C.snd X Z))
  let v : C.Hom Y (C.biproduct X Z) := C.add (C.comp (C.inl X Z) r) (C.comp (C.inr X Z) p)
  have hvu : C.comp v u = C.id (C.biproduct X Z) := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    have t1 : C.comp (C.comp (C.inl X Z) r) (C.comp i (C.fst X Z)) =
        C.comp (C.inl X Z) (C.fst X Z) := by
      rw [← C.assoc, C.assoc r, hri, C.id_comp]
    have t2 : C.comp (C.comp (C.inl X Z) r) (C.comp s (C.snd X Z)) = C.zero _ _ := by
      rw [← C.assoc, C.assoc r, hrs, C.zero_comp, C.comp_zero]
    have t3 : C.comp (C.comp (C.inr X Z) p) (C.comp i (C.fst X Z)) = C.zero _ _ := by
      rw [← C.assoc, C.assoc p, h.1.1, C.zero_comp, C.comp_zero]
    have t4 : C.comp (C.comp (C.inr X Z) p) (C.comp s (C.snd X Z)) =
        C.comp (C.inr X Z) (C.snd X Z) := by
      rw [← C.assoc, C.assoc p, hps, C.id_comp]
    rw [t1, t2, t3, t4, add_zero C, C.zero_add, C.inl_fst_add_inr_snd]
  have huv : C.comp u v = C.id Y := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    have t1 : C.comp (C.comp i (C.fst X Z)) (C.comp (C.inl X Z) r) = C.comp i r := by
      rw [← C.assoc, C.assoc (C.fst X Z), C.fst_inl, C.id_comp]
    have t2 : C.comp (C.comp i (C.fst X Z)) (C.comp (C.inr X Z) p) = C.zero Y Y := by
      rw [← C.assoc, C.assoc (C.fst X Z), C.fst_inr, C.zero_comp, C.comp_zero]
    have t3 : C.comp (C.comp s (C.snd X Z)) (C.comp (C.inl X Z) r) = C.zero Y Y := by
      rw [← C.assoc, C.assoc (C.snd X Z), C.snd_inl, C.zero_comp, C.comp_zero]
    have t4 : C.comp (C.comp s (C.snd X Z)) (C.comp (C.inr X Z) p) = C.comp s p := by
      rw [← C.assoc, C.assoc (C.snd X Z), C.snd_inr, C.id_comp]
    rw [t1, t2, t3, t4, add_zero C, C.zero_add, hsum]
  apply E'.closed_under_iso (C.id X) u (C.id Z)
    ⟨C.id X, C.id_comp _, C.id_comp _⟩ ⟨v, hvu, huv⟩ ⟨C.id Z, C.id_comp _, C.id_comp _⟩
    _ _ hbiproduct_in_E'
  · rw [C.add_comp, ← C.assoc, C.fst_inl, C.comp_id, ← C.assoc, C.snd_inl, C.comp_zero,
      add_zero C]
  · rw [C.id_comp, C.comp_add, C.assoc, h.1.1, C.zero_comp, C.zero_add,
      C.assoc, hps, C.id_comp]

end SplitExactStructure

/-! ### Section 3: Part (3) — Maximum Exact Structure on Every Quasi-Abelian Category -/

section QuasiAbelian

variable (Q : QuasiAbelianCategory.{u})

private theorem has_pushout_of_quasiAbelian {W X Y : Q.Obj}
    (f : Q.Hom W X) (g : Q.Hom W Y) :
    ∃ (P : Q.Obj) (q₁ : Q.Hom X P) (q₂ : Q.Hom Y P),
      IsPushout Q.toAdditiveCategory f g q₁ q₂ := by
  let C := Q.toAdditiveCategory
  let h : C.Hom W (C.biproduct X Y) :=
    C.add (C.comp (C.inl X Y) f) (C.neg (C.comp (C.inr X Y) g))
  obtain ⟨P, c, hcok⟩ := Q.hasCokernel h
  let q₁ := C.comp c (C.inl X Y)
  let q₂ := C.comp c (C.inr X Y)
  refine ⟨P, q₁, q₂, ?_, fun {Z} v₁ v₂ hv => ?_⟩
  · apply eq_of_add_neg_eq_zero C
    calc C.add (C.comp q₁ f) (C.neg (C.comp q₂ g))
        = C.add (C.comp c (C.comp (C.inl X Y) f))
            (C.comp c (C.neg (C.comp (C.inr X Y) g))) := by
            rw [← C.assoc, ← C.assoc, comp_neg C]
      _ = C.comp c h := (C.comp_add _ _ _).symm
      _ = C.zero W P := hcok.1
  · let v : C.Hom (C.biproduct X Y) Z :=
      C.add (C.comp v₁ (C.fst X Y)) (C.comp v₂ (C.snd X Y))
    have hvh : C.comp v h = C.zero W Z := by
      rw [C.comp_add, comp_neg C]
      have h1 : C.comp v (C.comp (C.inl X Y) f) = C.comp v₁ f := by
        rw [C.add_comp, ← C.assoc, C.assoc (C.fst X Y), C.fst_inl, C.id_comp,
          ← C.assoc, C.assoc (C.snd X Y), C.snd_inl, C.zero_comp, C.comp_zero, add_zero C]
      have h2 : C.comp v (C.comp (C.inr X Y) g) = C.comp v₂ g := by
        rw [C.add_comp, ← C.assoc, C.assoc (C.fst X Y), C.fst_inr, C.zero_comp,
          C.comp_zero, C.zero_add, ← C.assoc, C.assoc (C.snd X Y), C.snd_inr, C.id_comp]
      rw [h1, h2, hv, add_neg_cancel C]
    obtain ⟨u, hu, hunique⟩ := hcok.2 v hvh
    refine ⟨u, ⟨?_, ?_⟩, fun u' ⟨hu'₁, hu'₂⟩ => ?_⟩
    · calc C.comp u q₁ = C.comp (C.comp u c) (C.inl X Y) := C.assoc _ _ _
        _ = C.comp v (C.inl X Y) := by rw [hu]
        _ = v₁ := by
            rw [C.add_comp, ← C.assoc, C.fst_inl, C.comp_id, ← C.assoc, C.snd_inl,
              C.comp_zero, add_zero C]
    · calc C.comp u q₂ = C.comp (C.comp u c) (C.inr X Y) := C.assoc _ _ _
        _ = C.comp v (C.inr X Y) := by rw [hu]
        _ = v₂ := by
            rw [C.add_comp, ← C.assoc, C.fst_inr, C.comp_zero, C.zero_add,
              ← C.assoc, C.snd_inr, C.comp_id]
    · apply hunique
      calc C.comp u' c = C.comp (C.comp u' c) (C.id (C.biproduct X Y)) := (C.comp_id _).symm
        _ = C.comp (C.comp u' c)
              (C.add (C.comp (C.inl X Y) (C.fst X Y)) (C.comp (C.inr X Y) (C.snd X Y))) := by
            rw [C.inl_fst_add_inr_snd]
        _ = v := by
            rw [C.comp_add, C.assoc (C.comp u' c) (C.inl X Y), ← C.assoc u' c (C.inl X Y),
              C.assoc (C.comp u' c) (C.inr X Y), ← C.assoc u' c (C.inr X Y)]
            exact congrArg₂ C.add (congrArg (fun h => C.comp h (C.fst X Y)) hu'₁)
              (congrArg (fun h => C.comp h (C.snd X Y)) hu'₂)

private theorem has_pullback_of_quasiAbelian {X Y Z : Q.Obj}
    (f : Q.Hom X Z) (g : Q.Hom Y Z) :
    ∃ (P : Q.Obj) (p₁ : Q.Hom P X) (p₂ : Q.Hom P Y),
      IsPullback Q.toAdditiveCategory p₁ p₂ f g := by
  let C := Q.toAdditiveCategory
  let h : C.Hom (C.biproduct X Y) Z :=
    C.add (C.comp f (C.fst X Y)) (C.neg (C.comp g (C.snd X Y)))
  obtain ⟨P, k, hker⟩ := Q.hasKernel h
  let p₁ := C.comp (C.fst X Y) k
  let p₂ := C.comp (C.snd X Y) k
  refine ⟨P, p₁, p₂, ?_, fun {W} u₁ u₂ hu => ?_⟩
  · apply eq_of_add_neg_eq_zero C
    calc C.add (C.comp f p₁) (C.neg (C.comp g p₂))
        = C.add (C.comp (C.comp f (C.fst X Y)) k)
            (C.comp (C.neg (C.comp g (C.snd X Y))) k) := by
            rw [C.assoc, C.assoc, neg_comp C]
      _ = C.comp h k := (C.add_comp _ _ _).symm
      _ = C.zero P Z := hker.1
  · let u : C.Hom W (C.biproduct X Y) :=
      C.add (C.comp (C.inl X Y) u₁) (C.comp (C.inr X Y) u₂)
    have hhu : C.comp h u = C.zero W Z := by
      rw [C.add_comp, neg_comp C]
      have h1 : C.comp (C.comp f (C.fst X Y)) u = C.comp f u₁ := by
        rw [C.comp_add, ← C.assoc, C.assoc (C.fst X Y), C.fst_inl, C.id_comp,
          ← C.assoc, C.assoc (C.fst X Y), C.fst_inr, C.zero_comp, C.comp_zero, add_zero C]
      have h2 : C.comp (C.comp g (C.snd X Y)) u = C.comp g u₂ := by
        rw [C.comp_add, ← C.assoc, C.assoc (C.snd X Y), C.snd_inl, C.zero_comp,
          C.comp_zero, C.zero_add, ← C.assoc, C.assoc (C.snd X Y), C.snd_inr, C.id_comp]
      rw [h1, h2, hu, add_neg_cancel C]
    obtain ⟨m, hm, hunique⟩ := hker.2 u hhu
    refine ⟨m, ⟨?_, ?_⟩, fun m' ⟨hm'₁, hm'₂⟩ => ?_⟩
    · calc C.comp p₁ m = C.comp (C.fst X Y) (C.comp k m) := (C.assoc _ _ _).symm
        _ = C.comp (C.fst X Y) u := by rw [hm]
        _ = u₁ := by
            rw [C.comp_add, C.assoc, C.fst_inl, C.id_comp, C.assoc, C.fst_inr,
              C.zero_comp, add_zero C]
    · calc C.comp p₂ m = C.comp (C.snd X Y) (C.comp k m) := (C.assoc _ _ _).symm
        _ = C.comp (C.snd X Y) u := by rw [hm]
        _ = u₂ := by
            rw [C.comp_add, C.assoc, C.snd_inl, C.zero_comp, C.zero_add,
              C.assoc, C.snd_inr, C.id_comp]
    · apply hunique
      calc C.comp k m' = C.comp (C.id (C.biproduct X Y)) (C.comp k m') := (C.id_comp _).symm
        _ = C.comp (C.add (C.comp (C.inl X Y) (C.fst X Y)) (C.comp (C.inr X Y) (C.snd X Y)))
              (C.comp k m') := by rw [C.inl_fst_add_inr_snd]
        _ = u := by
            rw [C.add_comp, ← C.assoc (C.inl X Y), C.assoc (C.fst X Y),
              ← C.assoc (C.inr X Y), C.assoc (C.snd X Y)]
            exact congrArg₂ C.add (congrArg (C.comp (C.inl X Y)) hm'₁)
              (congrArg (C.comp (C.inr X Y)) hm'₂)

/-- If `i` is a kernel of some morphism, then `i` is a kernel of its own cokernel. -/
private theorem isKernel_of_cokernel_of_isKernel {X Y Z W : Q.Obj}
    {i : Q.Hom X Y} {g : Q.Hom Y Z} {p : Q.Hom Y W}
    (hker : IsKernel Q.toAdditiveCategory i g) (hcok : IsCokernel Q.toAdditiveCategory p i) :
    IsKernel Q.toAdditiveCategory i p := by
  let C := Q.toAdditiveCategory
  obtain ⟨u, hu, _⟩ := hcok.2 g hker.1
  refine ⟨hcok.1, fun {T} t ht => ?_⟩
  have hgt : C.comp g t = C.zero T Z := by
    rw [← hu, ← C.assoc, ht, C.comp_zero]
  exact hker.2 t hgt

/-- Dual: if `p` is a cokernel of some morphism, then `p` is a cokernel of its own kernel. -/
private theorem isCokernel_of_kernel_of_isCokernel {W X Y Z : Q.Obj}
    {p : Q.Hom Y Z} {g : Q.Hom W Y} {i : Q.Hom X Y}
    (hcok : IsCokernel Q.toAdditiveCategory p g) (hker : IsKernel Q.toAdditiveCategory i p) :
    IsCokernel Q.toAdditiveCategory p i := by
  let C := Q.toAdditiveCategory
  obtain ⟨u, hu, _⟩ := hker.2 g hcok.1
  refine ⟨hker.1, fun {T} t ht => ?_⟩
  have htg : C.comp t g = C.zero W T := by
    rw [← hu, C.assoc, ht, C.zero_comp]
  exact hcok.2 t htg

/-- Schneiders Prop. 1.1.7 / Bühler Prop. 4.4: in a quasi-abelian category, the composition
of two kernels is a kernel. -/
private theorem comp_kernel_of_quasiAbelian {X Y Z W U : Q.Obj}
    {i : Q.Hom X Y} {p : Q.Hom Y W} {j : Q.Hom Y Z} {q : Q.Hom Z U}
    (hi : IsKernel Q.toAdditiveCategory i p) (hp : IsCokernel Q.toAdditiveCategory p i)
    (hj : IsKernel Q.toAdditiveCategory j q) :
    ∃ (V : Q.Obj) (r : Q.Hom Z V),
      IsKernel Q.toAdditiveCategory (Q.comp j i) r ∧
      IsCokernel Q.toAdditiveCategory r (Q.comp j i) := by
  let C := Q.toAdditiveCategory
  obtain ⟨P, k₁, k₂, hpo⟩ := has_pushout_of_quasiAbelian Q j p
  -- `j` is a kernel, so its pushout `k₂ : W → P` along `p` is a kernel (hence mono)
  obtain ⟨D, gD, hk₂ker⟩ := Q.pushout_kernel ⟨U, q, hj⟩ hpo
  have hk₂mono : IsMono C k₂ := isMono_of_isKernel C hk₂ker
  -- Claim: `j ∘ i` is a kernel of `k₁ : Z → P`
  have hker_ji : IsKernel C (C.comp j i) k₁ := by
    refine ⟨?_, fun {T} t ht => ?_⟩
    · rw [C.assoc, hpo.1, ← C.assoc, hp.1, C.comp_zero]
    · -- First factor `t` through `j` using `q : Z → U`
      have hqj0 : C.comp q j = C.comp (C.zero W U) p := by rw [hj.1, C.zero_comp]
      obtain ⟨u, ⟨huq, _⟩, _⟩ := hpo.2 q (C.zero W U) hqj0
      have hqt : C.comp q t = C.zero T U := by
        rw [← huq, ← C.assoc, ht, C.comp_zero]
      obtain ⟨s, hs, _⟩ := hj.2 t hqt
      -- Next show `p ∘ s = 0` using `IsMono k₂`
      have hps : C.comp p s = C.zero T W := by
        apply hk₂mono
        rw [C.comp_zero, C.assoc, ← hpo.1, ← C.assoc, hs, ht]
      obtain ⟨v, hv, _⟩ := hi.2 s hps
      refine ⟨v, ?_, fun v' hv' => ?_⟩
      · dsimp only; rw [← C.assoc, hv, hs]
      · have hji_mono : IsMono C (C.comp j i) := fun {S} a b hab => by
          apply isMono_of_isKernel C hi
          apply isMono_of_isKernel C hj
          rw [C.assoc, C.assoc]; exact hab
        exact hji_mono v' v (by rw [hv', ← C.assoc, hv, hs])
  obtain ⟨V, r, hrcok⟩ := Q.hasCokernel (C.comp j i)
  exact ⟨V, r, isKernel_of_cokernel_of_isKernel Q hker_ji hrcok, hrcok⟩

/-- Dual of Schneiders Prop. 1.1.7 / Bühler Prop. 4.4: in a quasi-abelian category, the
composition of two cokernels is a cokernel. -/
private theorem comp_cokernel_of_quasiAbelian {X Y Z W U : Q.Obj}
    {i : Q.Hom W X} {p : Q.Hom X Y} {j : Q.Hom U Y} {q : Q.Hom Y Z}
    (hp : IsCokernel Q.toAdditiveCategory p i)
    (hj : IsKernel Q.toAdditiveCategory j q) (hq : IsCokernel Q.toAdditiveCategory q j) :
    ∃ (V : Q.Obj) (k : Q.Hom V X),
      IsKernel Q.toAdditiveCategory k (Q.comp q p) ∧
      IsCokernel Q.toAdditiveCategory (Q.comp q p) k := by
  let C := Q.toAdditiveCategory
  obtain ⟨P, k₁, k₂, hpb⟩ := has_pullback_of_quasiAbelian Q p j
  -- `p` is a cokernel, so its pullback `k₂ : P → U` along `j` is a cokernel (hence epi)
  obtain ⟨D, gD, hk₂cok⟩ := Q.pullback_cokernel ⟨W, i, hp⟩ hpb
  have hk₂epi : IsEpi C k₂ := isEpi_of_isCokernel C hk₂cok
  -- Claim: `q ∘ p` is a cokernel of `k₁ : P → X`
  have hcok_qp : IsCokernel C (C.comp q p) k₁ := by
    refine ⟨?_, fun {T} t ht => ?_⟩
    · rw [← C.assoc, hpb.1, C.assoc, hj.1, C.zero_comp]
    · have hpi0 : C.comp p i = C.comp j (C.zero W U) := by rw [hp.1, C.comp_zero]
      obtain ⟨u, ⟨hui, _⟩, _⟩ := hpb.2 i (C.zero W U) hpi0
      have hti : C.comp t i = C.zero W T := by
        rw [← hui, C.assoc, ht, C.zero_comp]
      obtain ⟨s, hs, _⟩ := hp.2 t hti
      have hsj : C.comp s j = C.zero U T := by
        apply hk₂epi
        rw [C.zero_comp, ← C.assoc, ← hpb.1, C.assoc, hs, ht]
      obtain ⟨v, hv, _⟩ := hq.2 s hsj
      refine ⟨v, ?_, fun v' hv' => ?_⟩
      · dsimp only; rw [C.assoc, hv, hs]
      · have hqp_epi : IsEpi C (C.comp q p) := fun {S} a b hab => by
          apply isEpi_of_isCokernel C hq
          apply isEpi_of_isCokernel C hp
          rw [← C.assoc, ← C.assoc]; exact hab
        exact hqp_epi v' v (by rw [hv', C.assoc, hv, hs])
  obtain ⟨V, k, hkker⟩ := Q.hasKernel (C.comp q p)
  exact ⟨V, k, hkker, isCokernel_of_kernel_of_isCokernel Q hcok_qp hkker⟩

private def maxExactStructure : ExactStructure Q.toAdditiveCategory where
  conflation := fun i p =>
    IsKernel Q.toAdditiveCategory i p ∧ IsCokernel Q.toAdditiveCategory p i
  isKernel_of_conflation := fun h => h.1
  isCokernel_of_conflation := fun h => h.2
  closed_under_iso := fun fX fY fZ hX hY hZ hi hp h =>
    ⟨isKernel_of_iso Q.toAdditiveCategory hX hY hZ hi hp h.1,
     isCokernel_of_iso Q.toAdditiveCategory hX hY hZ hi hp h.2⟩
  id_inflation := fun X =>
    ⟨(isSplitConflation_id_inflation Q.toAdditiveCategory X).1,
     (isSplitConflation_id_inflation Q.toAdditiveCategory X).2.1⟩
  id_deflation := fun X =>
    ⟨(isSplitConflation_id_deflation Q.toAdditiveCategory X).1,
     (isSplitConflation_id_deflation Q.toAdditiveCategory X).2.1⟩
  comp_inflation := fun hi hj => comp_kernel_of_quasiAbelian Q hi.1 hi.2 hj.1
  comp_deflation := fun hp hq => comp_cokernel_of_quasiAbelian Q hp.2 hq.1 hq.2
  pushout_inflation := fun {X Y Z X'} {i p} f h => by
    let C := Q.toAdditiveCategory
    obtain ⟨Y', g, i', hpo⟩ := has_pushout_of_quasiAbelian Q i f
    obtain ⟨D, hD, hi'ker⟩ := Q.pushout_kernel ⟨Z, p, h.1⟩ hpo
    -- Show `p` descends to a cokernel `p' : Y' → Z` of `i'`
    have hp_eq : C.comp p i = C.comp (C.zero X' Z) f := by rw [h.1.1, C.zero_comp]
    obtain ⟨p', ⟨hp'g, hp'i'⟩, _⟩ := hpo.2 p (C.zero X' Z) hp_eq
    have hp'cok : IsCokernel C p' i' := by
      refine ⟨hp'i', fun {T} t ht => ?_⟩
      have htg : C.comp (C.comp t g) i = C.zero X T := by
        rw [← C.assoc, hpo.1, C.assoc, ht, C.zero_comp]
      obtain ⟨u, hu, hunique⟩ := h.2.2 (C.comp t g) htg
      refine ⟨u, ?_, fun u' hu' => ?_⟩
      · have h1 : C.comp (C.comp u p') g = C.comp t g := by
          rw [← C.assoc, hp'g, hu]
        have h2 : C.comp (C.comp u p') i' = C.comp t i' := by
          rw [← C.assoc, hp'i', C.comp_zero, ht]
        obtain ⟨m, _, hm⟩ := hpo.2 (C.comp t g) (C.comp t i') (by rw [← C.assoc, hpo.1, C.assoc])
        exact (hm (C.comp u p') ⟨h1, h2⟩).trans (hm t ⟨rfl, rfl⟩).symm
      · apply hunique
        rw [← hp'g, C.assoc, hu']
    exact ⟨Y', i', g, p', hpo, isKernel_of_cokernel_of_isKernel Q hi'ker hp'cok, hp'cok⟩
  pullback_deflation := fun {X Y Z Z'} {i p} f h => by
    let C := Q.toAdditiveCategory
    obtain ⟨Y', g, p', hpb⟩ := has_pullback_of_quasiAbelian Q p f
    obtain ⟨D, hD, hp'cok⟩ := Q.pullback_cokernel ⟨X, i, h.2⟩ hpb
    have hi_eq : C.comp p i = C.comp f (C.zero X Z') := by rw [h.1.1, C.comp_zero]
    obtain ⟨i', ⟨hgi', hp'i'⟩, _⟩ := hpb.2 i (C.zero X Z') hi_eq
    have hi'ker : IsKernel C i' p' := by
      refine ⟨hp'i', fun {T} t ht => ?_⟩
      have hgt : C.comp p (C.comp g t) = C.zero T Z := by
        rw [C.assoc, hpb.1, ← C.assoc, ht, C.comp_zero]
      obtain ⟨u, hu, hunique⟩ := h.1.2 (C.comp g t) hgt
      refine ⟨u, ?_, fun u' hu' => ?_⟩
      · have h1 : C.comp g (C.comp i' u) = C.comp g t := by
          rw [C.assoc, hgi', hu]
        have h2 : C.comp p' (C.comp i' u) = C.comp p' t := by
          rw [C.assoc, hp'i', C.zero_comp, ht]
        obtain ⟨m, _, hm⟩ := hpb.2 (C.comp g t) (C.comp p' t) (by rw [C.assoc, hpb.1, ← C.assoc])
        exact (hm (C.comp i' u) ⟨h1, h2⟩).trans (hm t ⟨rfl, rfl⟩).symm
      · apply hunique
        rw [← hgi', ← C.assoc, hu']
    exact ⟨Y', i', g, p', hpb, hi'ker, isCokernel_of_kernel_of_isCokernel Q hp'cok hi'ker⟩

end QuasiAbelian

/-! ### Section 4: Part (4) — Universal Property and Nontriviality of `D^b(C, E)` -/

section DerivedCategoryProperties

variable (C : AdditiveCategory.{u}) (E : ExactStructure C)

private theorem locFunctor_inverts_quasiIso {X Y : BoundedChainComplex C}
    (s : (HomotopyCat C).Hom X Y) (hs : IsQuasiIso E s) :
    (DerivedCat C E).IsIso ((locFunctor C E).map s) := by
  refine ⟨Quot.mk _ (.bwd s hs (.nil _)), ?_, ?_⟩
  · change derivedAppendLeft (.bwd s hs (.nil _)) (Quot.mk _ (.fwd s (.nil _))) = Quot.mk _ (.nil _)
    exact Quot.sound (DerivedRel.bwd_fwd s hs (.nil _))
  · change derivedAppendLeft (.fwd s (.nil _)) (Quot.mk _ (.bwd s hs (.nil _))) = Quot.mk _ (.nil _)
    exact Quot.sound (DerivedRel.fwd_bwd s hs (.nil _))

private noncomputable def isoInv {T : RawCategory.{u}} {X Y : T.Obj} {f : T.Hom X Y}
    (h : T.IsIso f) : T.Hom Y X :=
  Classical.choose (show ∃ g : T.Hom Y X, T.comp g f = T.id X ∧ T.comp f g = T.id Y from h)

private theorem isoInv_comp {T : RawCategory.{u}} {X Y : T.Obj} {f : T.Hom X Y}
    (h : T.IsIso f) : T.comp (isoInv h) f = T.id X :=
  (Classical.choose_spec (show ∃ g : T.Hom Y X, T.comp g f = T.id X ∧ T.comp f g = T.id Y from h)).1

private theorem comp_isoInv {T : RawCategory.{u}} {X Y : T.Obj} {f : T.Hom X Y}
    (h : T.IsIso f) : T.comp f (isoInv h) = T.id Y :=
  (Classical.choose_spec (show ∃ g : T.Hom Y X, T.comp g f = T.id X ∧ T.comp f g = T.id Y from h)).2

/-- Evaluation of a zigzag in a target category `T` along a functor `F : K^b(C) → T` that
inverts all `E`-quasi-isomorphisms. -/
private noncomputable def evalZigzag (T : RawCategory.{u}) (F : CatFunctor (HomotopyCat C) T)
    (hF : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
      IsQuasiIso E s → T.IsIso (F.map s))
    {X Y : BoundedChainComplex C} : DerivedZigzag E X Y → T.Hom (F.obj X) (F.obj Y)
  | .nil _ => T.id (F.obj X)
  | .fwd f p => T.comp (F.map f) (evalZigzag T F hF p)
  | .bwd s hs p => T.comp (isoInv (hF s hs)) (evalZigzag T F hF p)

private theorem evalZigzag_respects_rel (T : RawCategory.{u}) (F : CatFunctor (HomotopyCat C) T)
    (hF : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
      IsQuasiIso E s → T.IsIso (F.map s))
    {X Y : BoundedChainComplex C} {p q : DerivedZigzag E X Y} (h : DerivedRel E p q) :
    evalZigzag C E T F hF p = evalZigzag C E T F hF q := by
  induction h with
  | fwd_id p =>
    simp only [evalZigzag]
    exact (congrArg (fun u => T.comp u _) (F.map_id _)).trans (T.id_comp _)
  | fwd_comp g f p =>
    simp only [evalZigzag]
    exact (congrArg (fun u => T.comp u _) (F.map_comp g f)).trans (T.assoc _ _ _).symm
  | bwd_fwd s hs p =>
    simp only [evalZigzag, T.assoc, isoInv_comp (hF s hs), T.id_comp]
  | fwd_bwd s hs p =>
    simp only [evalZigzag, T.assoc, comp_isoInv (hF s hs), T.id_comp]
  | cong_fwd f _ ih =>
    simp only [evalZigzag, ih]
  | cong_bwd s hs _ ih =>
    simp only [evalZigzag, ih]

private theorem evalZigzag_append (T : RawCategory.{u}) (F : CatFunctor (HomotopyCat C) T)
    (hF : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
      IsQuasiIso E s → T.IsIso (F.map s))
    {X Y Z : BoundedChainComplex C} (q : DerivedZigzag E Y Z) (p : DerivedZigzag E X Y) :
    evalZigzag C E T F hF (q.append p) =
      T.comp (evalZigzag C E T F hF q) (evalZigzag C E T F hF p) := by
  induction q with
  | nil => simp only [DerivedZigzag.append, evalZigzag, T.id_comp]
  | fwd f q' ih => simp only [DerivedZigzag.append, evalZigzag, ih, T.assoc]
  | bwd s hs q' ih => simp only [DerivedZigzag.append, evalZigzag, ih, T.assoc]

private theorem derivedCat_universal (T : RawCategory.{u}) (F : CatFunctor (HomotopyCat C) T)
    (hF : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
      IsQuasiIso E s → T.IsIso (F.map s)) :
    ∃! G : CatFunctor (DerivedCat C E) T,
      CatFunctor.compCat G (locFunctor C E) = F := by
  let G : CatFunctor (DerivedCat C E) T :=
    { obj := F.obj
      map := fun {X Y} => Quot.lift (evalZigzag C E T F hF)
        (fun _ _ h => evalZigzag_respects_rel C E T F hF h)
      map_id := fun _ => rfl
      map_comp := fun {X Y Z} qq qp =>
        Quot.inductionOn qq fun q =>
          Quot.inductionOn qp fun p => by
            have hmk : ∀ {A B D : BoundedChainComplex C}
                (r : DerivedZigzag E B D) (u : DerivedZigzag E A B),
                derivedAppendLeft r (Quot.mk (@DerivedRel C E A B) u) =
                  Quot.mk (@DerivedRel C E A D) (r.append u) := by
              intro A B D r u
              induction r with
              | nil => rfl
              | fwd f r' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
              | bwd s hs r' ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
            change Quot.lift (evalZigzag C E T F hF) _ (derivedAppendLeft q (Quot.mk _ p)) = _
            rw [hmk q p]
            exact evalZigzag_append C E T F hF q p }
  have hGQ : CatFunctor.compCat G (locFunctor C E) = F := by
    cases F with | mk Fobj Fmap Fmid Fmcomp =>
    simp only [CatFunctor.compCat, G, locFunctor]
    congr 1
    funext X Y f
    change T.comp (Fmap f) (T.id (Fobj X)) = Fmap f
    exact T.comp_id (Fmap f)
  refine ⟨G, hGQ, fun G' hG' => ?_⟩
  have hobj : G'.obj = G.obj := by
    have := congrArg CatFunctor.obj hG'
    exact this
  cases G' with | mk G'obj G'map G'mid G'mcomp =>
  dsimp only at hobj
  subst hobj
  congr 1
  funext X Y qp
  refine Quot.inductionOn qp fun p => ?_
  clear qp
  have hG'fwd : ∀ {A B : BoundedChainComplex C} (f : (HomotopyCat C).Hom A B),
      G'map (Quot.mk _ (.fwd f (.nil A))) = F.map f := by
    intro A B f
    have hheq : HEq (G'map ((locFunctor C E).map f)) (F.map f) := by
      rw [← hG']; rfl
    exact eq_of_heq hheq
  have hG'bwd : ∀ {A B : BoundedChainComplex C} (s : (HomotopyCat C).Hom B A) (hs : IsQuasiIso E s),
      G'map (Quot.mk _ (.bwd s hs (.nil A))) = isoInv (hF s hs) := by
    intro A B s hs
    have hcomp_s : T.comp (G'map (Quot.mk _ (.bwd s hs (.nil A)))) (F.map s) = T.id (F.obj B) := by
      rw [← hG'fwd s]
      refine (G'mcomp _ _).symm.trans ?_
      have hrel : (DerivedCat C E).comp (Quot.mk _ (.bwd s hs (.nil A))) (Quot.mk _ (.fwd s (.nil B))) =
          (DerivedCat C E).id B := Quot.sound (DerivedRel.bwd_fwd s hs (.nil B))
      rw [hrel]
      exact G'mid B
    calc G'map (Quot.mk _ (.bwd s hs (.nil A)))
        = T.comp (G'map (Quot.mk _ (.bwd s hs (.nil A)))) (T.id (F.obj A)) := (T.comp_id _).symm
      _ = T.comp (G'map (Quot.mk _ (.bwd s hs (.nil A))))
            (T.comp (F.map s) (isoInv (hF s hs))) := by
          rw [comp_isoInv (hF s hs)]
      _ = T.comp (T.comp (G'map (Quot.mk _ (.bwd s hs (.nil A)))) (F.map s))
            (isoInv (hF s hs)) := T.assoc _ _ _
      _ = isoInv (hF s hs) := by rw [hcomp_s, T.id_comp]
  induction p with
  | nil => exact G'mid _
  | fwd f p' ih =>
    have hsplit : (Quot.mk (@DerivedRel C E _ _) (.fwd f p') : (DerivedCat C E).Hom _ _) =
        (DerivedCat C E).comp (Quot.mk _ (.fwd f (.nil _))) (Quot.mk _ p') := rfl
    rw [hsplit]
    exact (G'mcomp _ _).trans (by rw [hG'fwd f, ih]; rfl)
  | bwd s hs p' ih =>
    have hsplit : (Quot.mk (@DerivedRel C E _ _) (.bwd s hs p') : (DerivedCat C E).Hom _ _) =
        (DerivedCat C E).comp (Quot.mk _ (.bwd s hs (.nil _))) (Quot.mk _ p') := rfl
    rw [hsplit]
    exact (G'mcomp _ _).trans (by rw [hG'bwd s hs, ih]; rfl)

/-- Helper: `conflation i p` with `i` negated on the left is still a conflation. -/
private theorem conflation_neg_left {X Y Z : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z}
    (h : E.conflation i p) : E.conflation (C.neg i) p := by
  apply E.closed_under_iso (C.neg (C.id X)) (C.id Y) (C.id Z)
    ⟨C.neg (C.id X), by rw [neg_comp C, comp_neg C, neg_neg C, C.id_comp],
                     by rw [neg_comp C, comp_neg C, neg_neg C, C.id_comp]⟩
    ⟨C.id Y, C.id_comp _, C.id_comp _⟩
    ⟨C.id Z, C.id_comp _, C.id_comp _⟩ _ _ h
  · rw [C.id_comp, comp_neg C, neg_comp C, neg_neg C, C.comp_id]
  · rw [C.id_comp, C.comp_id]

/-- Helper: if `Y` is isomorphic to `X` degreewise (here `X ⊕ 0`), conflation transfers. -/
private theorem conflation_biproduct_zero_right {X Y Z : C.Obj} {i : C.Hom X Y} {p : C.Hom Y Z}
    (h : E.conflation i p) :
    E.conflation (C.comp (C.inl Y C.zeroObj) i) (C.comp p (C.fst Y C.zeroObj)) := by
  have hfst_inl : C.comp (C.fst Y C.zeroObj) (C.inl Y C.zeroObj) = C.id Y := C.fst_inl Y C.zeroObj
  have hinl_fst : C.comp (C.inl Y C.zeroObj) (C.fst Y C.zeroObj) = C.id (C.biproduct Y C.zeroObj) := by
    have h0 : C.comp (C.inr Y C.zeroObj) (C.snd Y C.zeroObj) = C.zero _ _ := by
      rw [← C.comp_id (C.inr Y C.zeroObj), C.zeroObj_id, C.comp_zero, C.zero_comp]
    rw [← C.inl_fst_add_inr_snd, h0, add_zero C]
  apply E.closed_under_iso (C.id X) (C.inl Y C.zeroObj) (C.id Z)
    ⟨C.id X, C.id_comp _, C.id_comp _⟩
    ⟨C.fst Y C.zeroObj, hfst_inl, hinl_fst⟩
    ⟨C.id Z, C.id_comp _, C.id_comp _⟩ _ _ h
  · rw [C.comp_id]
  · rw [C.id_comp, ← C.assoc, hfst_inl, C.comp_id]

/-- Helper: if `Y` is a zero object, then `(0 : 0 → Y, 0 : Y → 0)` is a conflation in `E`. -/
private theorem conflation_zero_of_isZeroObj {A : C.Obj} (hA : IsZeroObj C A) :
    E.conflation (C.zero C.zeroObj A) (C.zero A C.zeroObj) := by
  have hiso : C.IsIso (C.zero C.zeroObj A) :=
    ⟨C.zero A C.zeroObj, (C.comp_zero _).trans C.zeroObj_id.symm, (C.comp_zero _).trans hA.symm⟩
  apply E.closed_under_iso (C.id C.zeroObj) (C.zero C.zeroObj A) (C.id C.zeroObj)
    ⟨C.id C.zeroObj, C.id_comp _, C.id_comp _⟩
    hiso
    ⟨C.id C.zeroObj, C.id_comp _, C.id_comp _⟩
    _ _ (E.id_inflation C.zeroObj)
  · rw [C.comp_id]
  · rw [C.id_comp, C.zero_comp]

/-- For any conflation `(i, p)` in `E`, the 3-term complex `conflationComplex i p` is
isomorphic to `zeroComplex C` in `D^b(C, E)`. -/
private theorem conflationComplex_iso_zero_in_derived {X Y Z : C.Obj}
    (i : C.Hom X Y) (p : C.Hom Y Z) (hE : E.conflation i p) :
    (DerivedCat C E).Isomorphic
      (conflationComplex i p (E.isKernel_of_conflation hE).1) (zeroComplex C) := by
  let K := conflationComplex i p (E.isKernel_of_conflation hE).1
  let z : ChainMap K (zeroComplex C) :=
    ⟨fun n => C.zero (K.obj n) ((zeroComplex C).obj n), fun _ => by rw [C.comp_zero, C.zero_comp]⟩
  have hacyc : IsAcyclic E (mappingCone z) := by
    let W : ℤ → C.Obj := fun n =>
      if n = 0 then X
      else if n = 1 then Z
      else C.zeroObj
    let m : ∀ n : ℤ, C.Hom (W n) ((mappingCone z).obj n) := fun n =>
      if h0 : n = 0 then by
        subst h0
        exact C.comp (C.inl Y C.zeroObj) (C.neg i)
      else if h1 : n = 1 then by
        subst h1
        exact C.comp (C.inl Z C.zeroObj) (C.neg (C.id Z))
      else
        C.zero _ _
    let e : ∀ n : ℤ, C.Hom ((mappingCone z).obj n) (W (n + 1)) := fun n =>
      if hm1 : n = -1 then by
        subst hm1
        exact C.comp (C.id X) (C.fst X C.zeroObj)
      else if h0 : n = 0 then by
        subst h0
        exact C.comp p (C.fst Y C.zeroObj)
      else
        C.zero _ _
    refine ⟨W, m, e, ?_, ?_⟩
    · intro n
      have hcone_d : (mappingCone z).d n =
          C.comp (C.inl (K.obj (n + 1 + 1)) C.zeroObj)
            (C.comp (C.neg (K.d (n + 1))) (C.fst (K.obj (n + 1)) C.zeroObj)) := by
        dsimp only [mappingCone, zeroComplex]
        have hzero_inr : C.comp (C.inr (K.obj (n + 1 + 1)) C.zeroObj)
            (C.add (C.comp (z.f (n + 1)) (C.fst (K.obj (n + 1)) C.zeroObj))
              (C.comp (C.zero C.zeroObj C.zeroObj) (C.snd (K.obj (n + 1)) C.zeroObj))) =
            C.zero _ _ := by
          rw [← C.comp_id (C.inr _ _), C.zeroObj_id, C.comp_zero, C.zero_comp]
        rw [hzero_inr, add_zero C]
      rw [hcone_d]
      by_cases hm1 : n = -1
      · subst hm1
        change C.comp (C.comp (C.inl Y C.zeroObj) (C.neg i)) (C.comp (C.id X) (C.fst X C.zeroObj)) =
          C.comp (C.inl Y C.zeroObj) (C.comp (C.neg i) (C.fst X C.zeroObj))
        rw [C.id_comp, ← C.assoc]
      · by_cases h0 : n = 0
        · subst h0
          change C.comp (C.comp (C.inl Z C.zeroObj) (C.neg (C.id Z)))
              (C.comp p (C.fst Y C.zeroObj)) =
            C.comp (C.inl Z C.zeroObj) (C.comp (C.neg p) (C.fst Y C.zeroObj))
          rw [← C.assoc, C.assoc (C.neg (C.id Z)), neg_comp C, C.id_comp]
        · have he0 : e n = C.zero _ _ := by
            simp only [e, dif_neg hm1, dif_neg h0]
          have hKd0 : K.d (n + 1) = C.zero _ _ := by
            have hn0 : n + 1 ≠ 0 := by omega
            have hn1 : n + 1 ≠ 1 := by omega
            simp only [K, conflationComplex, dif_neg hn0, dif_neg hn1]
          rw [he0, hKd0, C.comp_zero, neg_zero C, C.zero_comp, C.comp_zero]; rfl
    · intro n
      by_cases hm1 : n = -1
      · subst hm1
        have h := conflation_biproduct_zero_right C E (E.id_deflation X)
        have h0 : C.comp (C.inl X C.zeroObj) (C.zero C.zeroObj X) =
            C.zero C.zeroObj (C.biproduct X C.zeroObj) := C.comp_zero _
        rw [h0] at h
        exact h
      · by_cases h0 : n = 0
        · subst h0
          exact conflation_biproduct_zero_right C E (conflation_neg_left C E hE)
        · by_cases h1 : n = 1
          · subst h1
            have h := conflation_biproduct_zero_right C E (conflation_neg_left C E (E.id_inflation Z))
            have h0' : C.comp (C.zero Z C.zeroObj) (C.fst Z C.zeroObj) =
                C.zero (C.biproduct Z C.zeroObj) C.zeroObj := C.zero_comp _
            rw [h0'] at h
            exact h
          · have hm0 : m n = C.zero _ _ := by simp only [m, dif_neg h0, dif_neg h1]
            have he0 : e n = C.zero _ _ := by simp only [e, dif_neg hm1, dif_neg h0]
            have hW0 : W n = C.zeroObj := by simp only [W, if_neg h0, if_neg h1]
            have hW1 : W (n + 1) = C.zeroObj := by
              have ha : n + 1 ≠ 0 := by omega
              have hb : n + 1 ≠ 1 := by omega
              simp only [W, if_neg ha, if_neg hb]
            have hK0 : IsZeroObj C ((mappingCone z).obj n) := by
              apply (mappingCone z).bounded n
              change n < min (0 - 1) 0 ∨ max (2 - 1) 0 < n
              omega
            rw [hm0, he0]
            have hgoal : E.conflation (C.zero (W n) ((mappingCone z).obj n))
                (C.zero ((mappingCone z).obj n) (W (n + 1))) := by
              rw [hW0, hW1]
              exact conflation_zero_of_isZeroObj C E hK0
            exact hgoal
  exact ⟨(locFunctor C E).map (Quot.mk _ z), locFunctor_inverts_quasiIso C E _ ⟨z, rfl, hacyc⟩⟩

/-- If `(i, p)` is a non-split conflation in `E`, then `conflationComplex i p` is NOT
isomorphic to `zeroComplex C` in `K^b(C)`. -/
private theorem conflationComplex_not_iso_zero_in_homotopy {X Y Z : C.Obj}
    (i : C.Hom X Y) (p : C.Hom Y Z) (hE : E.conflation i p) (hns : ¬ IsSplitConflation C i p) :
    ¬ (HomotopyCat C).Isomorphic
      (conflationComplex i p (E.isKernel_of_conflation hE).1) (zeroComplex C) := by
  let K := conflationComplex i p (E.isKernel_of_conflation hE).1
  rintro ⟨qf, qg, hgf, _⟩
  refine Quot.inductionOn qf (fun f => Quot.inductionOn qg (fun g => ?_)) hgf
  intro heq
  have hgf0 : ChainMap.compMap g f =
      ⟨fun n => C.zero (K.obj n) (K.obj n), fun _ => by rw [C.comp_zero, C.zero_comp]⟩ := by
    simp only [ChainMap.compMap]
    congr 1
    funext n
    have hg0 : g.f n = C.zero ((zeroComplex C).obj n) (K.obj n) :=
      hom_from_zeroObj C C.zeroObj_id (g.f n)
    rw [hg0, C.zero_comp]
  have hrel : Relation.EqvGen (@ChainHomotopy C K K)
      ⟨fun n => C.zero (K.obj n) (K.obj n), fun _ => by rw [C.comp_zero, C.zero_comp]⟩
      (ChainMap.idMap K) := by
    apply Quot.eq.mp
    rw [← hgf0]
    exact heq
  have hhtpy_eqv : ∀ (u v : ChainMap K K),
      Relation.EqvGen (@ChainHomotopy C K K) u v → ChainHomotopy u v := by
    intro u v huv
    induction huv with
    | rel a b h => exact h
    | refl a =>
      refine ⟨fun n => C.zero _ _, fun n => ?_⟩
      rw [add_neg_cancel C, C.comp_zero, C.zero_comp, C.zero_add]
    | symm a b _ ih =>
      rcases ih with ⟨h, hh⟩
      refine ⟨fun n => C.neg (h n), fun n => ?_⟩
      calc C.add (b.f (n + 1)) (C.neg (a.f (n + 1)))
          = C.neg (C.add (a.f (n + 1)) (C.neg (b.f (n + 1)))) := by
              rw [neg_add C, neg_neg C, C.add_comm]
        _ = C.neg (C.add (C.comp (K.d n) (h n)) (C.comp (h (n + 1)) (K.d (n + 1)))) := by
              rw [hh n]
        _ = C.add (C.comp (K.d n) (C.neg (h n))) (C.comp (C.neg (h (n + 1))) (K.d (n + 1))) := by
              rw [neg_add C, comp_neg C, neg_comp C]
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with ⟨h₁, hh₁⟩
      rcases ih2 with ⟨h₂, hh₂⟩
      refine ⟨fun n => C.add (h₁ n) (h₂ n), fun n => ?_⟩
      calc C.add (a.f (n + 1)) (C.neg (c.f (n + 1)))
          = C.add (C.add (a.f (n + 1)) (C.neg (b.f (n + 1))))
              (C.add (b.f (n + 1)) (C.neg (c.f (n + 1)))) := by
              rw [C.add_assoc, ← C.add_assoc (C.neg (b.f (n + 1))), C.neg_add_cancel, C.zero_add]
        _ = C.add (C.add (C.comp (K.d n) (h₁ n)) (C.comp (h₁ (n + 1)) (K.d (n + 1))))
              (C.add (C.comp (K.d n) (h₂ n)) (C.comp (h₂ (n + 1)) (K.d (n + 1)))) := by
              rw [hh₁ n, hh₂ n]
        _ = C.add (C.comp (K.d n) (C.add (h₁ n) (h₂ n)))
              (C.comp (C.add (h₁ (n + 1)) (h₂ (n + 1))) (K.d (n + 1))) := by
              rw [C.comp_add, C.add_comp, C.add_assoc, C.add_assoc]
              congr 1
              rw [← C.add_assoc (C.comp (h₁ (n + 1)) (K.d (n + 1))),
                C.add_comm (C.comp (h₁ (n + 1)) (K.d (n + 1))), C.add_assoc]
  obtain ⟨h, hh⟩ := hhtpy_eqv _ _ hrel
  have hneg1 := hh (-1)
  have hdm1 : K.d (-1) = C.zero (K.obj (-1)) (K.obj (-1 + 1)) := by
    simp only [K, conflationComplex]
    rfl
  rw [hdm1, C.zero_comp, C.zero_add] at hneg1
  have hm1 : (-1 : ℤ) + 1 = 0 := by omega
  rw [hm1] at hneg1
  let r0 : C.Hom Y X := h 0
  have h0 : C.neg (C.id X) = C.comp r0 i := by
    rw [C.zero_add] at hneg1
    exact hneg1
  have hret : C.comp (C.neg r0) i = C.id X := by
    rw [neg_comp C, ← h0, neg_neg C]
  exact hns ⟨E.isKernel_of_conflation hE, E.isCokernel_of_conflation hE, ⟨C.neg r0, hret⟩⟩

end DerivedCategoryProperties

/-! ### Section 5: Part (5) — `D^b(C, E_split) ≅ K^b(C)` and Weak Idempotent Completeness -/

section SplitDerivedCategory

variable (C : AdditiveCategory.{u})

/-- Every `E_split`-acyclic bounded cochain complex is contractible (no idempotent completeness
needed). -/
private theorem isContractible_of_isAcyclic_split (E : ExactStructure C)
    (hE : ∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
      E.conflation i p ↔ IsSplitConflation C i p)
    (X : BoundedChainComplex C) (hacyc : IsAcyclic E X) :
    IsContractible C X := by
  rcases hacyc with ⟨Z, m, e, hme, hconf⟩
  have hdata : ∀ n : ℤ, ∃ (r : C.Hom (X.obj n) (Z n)) (s : C.Hom (Z (n + 1)) (X.obj n)),
      C.comp r (m n) = C.id (Z n) ∧ C.comp (e n) s = C.id (Z (n + 1)) ∧
      C.comp r s = C.zero (Z (n + 1)) (Z n) ∧
      C.add (C.comp (m n) r) (C.comp s (e n)) = C.id (X.obj n) :=
    fun n => splitConflation_data C ((hE (m n) (e n)).mp (hconf n))
  choose r s hrm hes _ hsum using hdata
  refine ⟨fun n => C.comp (s n) (r (n + 1)), fun n => ?_⟩
  show C.add (C.id (X.obj (n + 1))) (C.neg (C.zero _ _)) = _
  rw [neg_zero C, add_zero C, ← hme n, ← hme (n + 1)]
  calc C.id (X.obj (n + 1))
      = C.add (C.comp (m (n + 1)) (r (n + 1))) (C.comp (s (n + 1)) (e (n + 1))) := (hsum (n + 1)).symm
    _ = C.add (C.comp (m (n + 1)) (C.comp (C.id (Z (n + 1))) (r (n + 1))))
          (C.comp (s (n + 1)) (C.comp (C.id (Z (n + 1 + 1))) (e (n + 1)))) := by
          rw [C.id_comp, C.id_comp]
    _ = C.add (C.comp (m (n + 1)) (C.comp (C.comp (e n) (s n)) (r (n + 1))))
          (C.comp (s (n + 1)) (C.comp (C.comp (r (n + 1 + 1)) (m (n + 1 + 1))) (e (n + 1)))) := by
          rw [hes n, hrm (n + 1 + 1)]
    _ = C.add (C.comp (C.comp (m (n + 1)) (e n)) (C.comp (s n) (r (n + 1))))
          (C.comp (C.comp (s (n + 1)) (r (n + 1 + 1))) (C.comp (m (n + 1 + 1)) (e (n + 1)))) := by
          rw [← C.assoc (e n), C.assoc (m (n + 1)), ← C.assoc (r (n + 1 + 1)), C.assoc (s (n + 1))]

/-- In any additive category `C`, if `mappingCone f` is contractible, then `f` is a homotopy
equivalence (an isomorphism in `K^b(C)`). -/
private theorem isIso_in_homotopyCat_of_contractible_cone {X Y : BoundedChainComplex C}
    (f : ChainMap X Y) (hcone : IsContractible C (mappingCone f)) :
    (HomotopyCat C).IsIso (Quot.mk (@ChainHomotopy C X Y) f) := by
  rcases hcone with ⟨H, hH⟩
  let dC : ∀ n : ℤ, C.Hom (C.biproduct (X.obj (n + 1)) (Y.obj n))
      (C.biproduct (X.obj (n + 1 + 1)) (Y.obj (n + 1))) := fun n => (mappingCone f).d n
  let HC : ∀ n : ℤ, C.Hom (C.biproduct (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
      (C.biproduct (X.obj (n + 1)) (Y.obj n)) := fun n => H n
  let a : ∀ n : ℤ, C.Hom (X.obj (n + 1 + 1)) (X.obj (n + 1)) :=
    fun n => C.comp (C.fst (X.obj (n + 1)) (Y.obj n))
      (C.comp (HC n) (C.inl (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
  let b : ∀ n : ℤ, C.Hom (Y.obj (n + 1)) (X.obj (n + 1)) :=
    fun n => C.comp (C.fst (X.obj (n + 1)) (Y.obj n))
      (C.comp (HC n) (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
  let k : ∀ n : ℤ, C.Hom (Y.obj (n + 1)) (Y.obj n) :=
    fun n => C.comp (C.snd (X.obj (n + 1)) (Y.obj n))
      (C.comp (HC n) (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
  let b' : ∀ n : ℤ, C.Hom (Y.obj n) (X.obj n) := fun n =>
    (show n - 1 + 1 = n by omega) ▸ b (n - 1)
  have hb'_succ : ∀ n : ℤ, b' (n + 1) = b n := by
    intro n
    dsimp only [b']
    generalize (show n + 1 - 1 + 1 = n + 1 by omega) = h
    generalize hsub : n + 1 - 1 = m at h ⊢
    have hm : m = n := by omega
    subst hm
    rfl
  let a' : ∀ n : ℤ, C.Hom (X.obj (n + 1)) (X.obj n) := fun n =>
    (show n - 1 + 1 = n by omega) ▸ a (n - 1)
  have ha'_succ : ∀ n : ℤ, a' (n + 1) = a n := by
    intro n
    dsimp only [a']
    generalize (show n + 1 - 1 + 1 = n + 1 by omega) = h
    generalize hsub : n + 1 - 1 = m at h ⊢
    have hm : m = n := by omega
    subst hm
    rfl
  have hfst_d : ∀ n : ℤ,
      C.comp (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1))) (dC n) =
        C.comp (C.neg (X.d (n + 1))) (C.fst (X.obj (n + 1)) (Y.obj n)) := by
    intro n
    show C.comp (C.fst _ _) (C.add _ _) = _
    rw [C.comp_add, C.assoc, C.fst_inl, C.id_comp, C.assoc, C.fst_inr, C.zero_comp, add_zero C]
  have hsnd_d : ∀ n : ℤ,
      C.comp (C.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1))) (dC n) =
        C.add (C.comp (f.f (n + 1)) (C.fst (X.obj (n + 1)) (Y.obj n)))
          (C.comp (Y.d n) (C.snd (X.obj (n + 1)) (Y.obj n))) := by
    intro n
    show C.comp (C.snd _ _) (C.add _ _) = _
    rw [C.comp_add, C.assoc, C.snd_inl, C.zero_comp, C.zero_add, C.assoc, C.snd_inr, C.id_comp]
  have hd_inl : ∀ n : ℤ,
      C.comp (dC n) (C.inl (X.obj (n + 1)) (Y.obj n)) =
        C.add (C.comp (C.inl (X.obj (n + 1 + 1)) (Y.obj (n + 1))) (C.neg (X.d (n + 1))))
          (C.comp (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1))) (f.f (n + 1))) := by
    intro n
    show C.comp (C.add _ _) (C.inl _ _) = _
    rw [C.add_comp, ← C.assoc, ← C.assoc, C.fst_inl, C.comp_id, ← C.assoc,
      C.add_comp, ← C.assoc, C.fst_inl, C.comp_id, ← C.assoc, C.snd_inl, C.comp_zero, add_zero C]
  have hd_inr : ∀ n : ℤ,
      C.comp (dC n) (C.inr (X.obj (n + 1)) (Y.obj n)) =
        C.comp (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1))) (Y.d n) := by
    intro n
    show C.comp (C.add _ _) (C.inr _ _) = _
    rw [C.add_comp, ← C.assoc, ← C.assoc, C.fst_inr, C.comp_zero, C.comp_zero, C.zero_add,
      ← C.assoc, C.add_comp, ← C.assoc, C.fst_inr, C.comp_zero, C.zero_add,
      ← C.assoc, C.snd_inr, C.comp_id]
  have hHid : ∀ n : ℤ,
      C.id (C.biproduct (X.obj (n + 1 + 1)) (Y.obj (n + 1))) =
        C.add (C.comp (dC n) (HC n))
          (C.comp (HC (n + 1)) (dC (n + 1))) := by
    intro n
    have h := hH n
    change C.add (C.id _) (C.neg (C.zero _ _)) = _ at h
    rw [neg_zero C, add_zero C] at h
    exact h
  have hb_comm : ∀ n : ℤ, C.comp (X.d (n + 1)) (b n) = C.comp (b (n + 1)) (Y.d (n + 1)) := by
    intro n
    have h12 := congrArg
      (fun u => C.comp (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.comp u (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1))))) (hHid n)
    rw [C.id_comp, C.fst_inr] at h12; rw [C.add_comp, C.comp_add] at h12
    have t1 : C.comp (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.comp (C.comp (dC n) (HC n))
          (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))) =
        C.neg (C.comp (X.d (n + 1)) (b n)) := by
      rw [C.assoc (C.fst _ _), C.assoc (C.fst _ _), hfst_d n, ← C.assoc, ← C.assoc, neg_comp C]
    have t2 : C.comp (C.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.comp (C.comp (HC (n + 1)) (dC (n + 1)))
          (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))) =
        C.comp (b (n + 1)) (Y.d (n + 1)) := by
      rw [← C.assoc (HC (n + 1)), hd_inr (n + 1), C.assoc (HC (n + 1)), C.assoc (C.fst _ _)]
    rw [t1, t2] at h12
    have h0 := eq_neg_of_add_eq_zero C (by rw [C.add_comm]; exact h12.symm)
    rw [neg_neg C] at h0
    exact h0.symm
  let bMap : ChainMap Y X :=
    ⟨b', fun n => by
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hb'_succ m, hb'_succ (m + 1)]
      exact hb_comm m⟩
  have h11_all : ∀ m : ℤ,
      C.add (C.comp (b (m + 1)) (f.f (m + 1 + 1))) (C.neg (C.id (X.obj (m + 1 + 1)))) =
        C.add (C.comp (X.d (m + 1)) (a m)) (C.comp (a (m + 1)) (X.d (m + 1 + 1))) := by
    intro m
    have h11 := congrArg
      (fun u => C.comp (C.fst (X.obj (m + 1 + 1)) (Y.obj (m + 1)))
        (C.comp u (C.inl (X.obj (m + 1 + 1)) (Y.obj (m + 1))))) (hHid m)
    rw [C.id_comp, C.fst_inl] at h11; rw [C.add_comp, C.comp_add] at h11
    have s1 : C.comp (C.fst (X.obj (m + 1 + 1)) (Y.obj (m + 1)))
        (C.comp (C.comp (dC m) (HC m))
          (C.inl (X.obj (m + 1 + 1)) (Y.obj (m + 1)))) =
        C.neg (C.comp (X.d (m + 1)) (a m)) := by
      rw [C.assoc (C.fst _ _), C.assoc (C.fst _ _), hfst_d m, ← C.assoc, ← C.assoc, neg_comp C]
    have s2 : C.comp (C.fst (X.obj (m + 1 + 1)) (Y.obj (m + 1)))
        (C.comp (C.comp (HC (m + 1)) (dC (m + 1)))
          (C.inl (X.obj (m + 1 + 1)) (Y.obj (m + 1)))) =
        C.add (C.neg (C.comp (a (m + 1)) (X.d (m + 1 + 1))))
          (C.comp (b (m + 1)) (f.f (m + 1 + 1))) := by
      rw [← C.assoc (HC (m + 1)), hd_inl (m + 1), C.comp_add, C.comp_add,
        C.assoc (HC (m + 1)), C.assoc (C.fst _ _), comp_neg C,
        C.assoc (HC (m + 1)), C.assoc (C.fst _ _), ← C.assoc (C.fst _ _),
        C.assoc (C.fst _ _) (C.comp (HC (m + 1)) (C.inr _ _))]
    rw [s1, s2] at h11
    apply add_right_cancel C (f := C.id (X.obj (m + 1 + 1)))
    rw [C.add_assoc, C.neg_add_cancel, add_zero C, h11]
    set u := C.comp (X.d (m + 1)) (a m)
    set v := C.comp (a (m + 1)) (X.d (m + 1 + 1))
    rw [C.add_assoc u v, ← C.add_assoc v (C.neg u), C.add_comm v (C.neg u),
      C.add_assoc (C.neg u) v, ← C.add_assoc u (C.neg u), add_neg_cancel C, C.zero_add,
      ← C.add_assoc v (C.neg v), add_neg_cancel C, C.zero_add]
  have hbf : ChainHomotopy (ChainMap.compMap bMap f) (ChainMap.idMap X) := by
    refine ⟨a', fun n => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    show C.add (C.comp (b' (m + 1 + 1)) (f.f (m + 1 + 1))) (C.neg (C.id (X.obj (m + 1 + 1)))) =
      C.add (C.comp (X.d (m + 1)) (a' (m + 1))) (C.comp (a' (m + 1 + 1)) (X.d (m + 1 + 1)))
    rw [hb'_succ (m + 1), ha'_succ m, ha'_succ (m + 1)]
    exact h11_all m
  have hfb : ChainHomotopy (ChainMap.compMap f bMap) (ChainMap.idMap Y) := by
    refine ⟨fun n => C.neg (k n), fun n => ?_⟩
    have h22 := congrArg
      (fun u => C.comp (C.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.comp u (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1))))) (hHid n)
    rw [C.id_comp, C.snd_inr] at h22; rw [C.add_comp, C.comp_add] at h22
    have t1 : C.comp (C.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.comp (C.comp (dC n) (HC n))
          (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))) =
        C.add (C.comp (f.f (n + 1)) (b n)) (C.comp (Y.d n) (k n)) := by
      rw [C.assoc (C.snd _ _), C.assoc (C.snd _ _), hsnd_d n, C.add_comp, C.add_comp,
        ← C.assoc (f.f (n + 1)), ← C.assoc (f.f (n + 1)),
        ← C.assoc (Y.d n), ← C.assoc (Y.d n),
        ← C.assoc (C.fst _ _), ← C.assoc (C.snd _ _)]
    have t2 : C.comp (C.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
        (C.comp (C.comp (HC (n + 1)) (dC (n + 1)))
          (C.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))) =
        C.comp (k (n + 1)) (Y.d (n + 1)) := by
      rw [← C.assoc (HC (n + 1)), hd_inr (n + 1), C.assoc (HC (n + 1)), C.assoc (C.snd _ _)]
    rw [t1, t2] at h22
    show C.add (C.comp (f.f (n + 1)) (b' (n + 1))) (C.neg (C.id (Y.obj (n + 1)))) =
      C.add (C.comp (Y.d n) (C.neg (k n))) (C.comp (C.neg (k (n + 1))) (Y.d (n + 1)))
    rw [hb'_succ n, comp_neg C, neg_comp C, ← neg_add C]
    apply add_right_cancel C (f := C.id (Y.obj (n + 1)))
    rw [C.add_assoc, C.neg_add_cancel, add_zero C, h22, C.add_assoc,
      C.add_comm (C.comp (f.f (n + 1)) (b n)), ← C.add_assoc, C.neg_add_cancel, C.zero_add]
  exact ⟨Quot.mk _ bMap, Quot.sound hbf, Quot.sound hfb⟩

/-- Step data at degree `n` for splitting a bounded contractible complex under weak idempotent
completeness. -/
private structure SplitStep (X : BoundedChainComplex C)
    (h : ∀ n : ℤ, C.Hom (X.obj (n + 1)) (X.obj n)) (n : ℤ) where
  Z : C.Obj
  m : C.Hom Z (X.obj n)
  r : C.Hom (X.obj n) Z
  r_comp_m : C.comp r m = C.id Z
  d_comp_m : C.comp (X.d n) m = C.zero Z (X.obj (n + 1))
  id_eq : C.id (X.obj n) = C.add (C.comp m r) (C.comp (h n) (X.d n))

/-- Under weak idempotent completeness, every bounded contractible complex is split-acyclic. -/
private theorem isAcyclic_split_of_isContractible_of_wic
    (hWIC : IsWeaklyIdempotentComplete C) (E : ExactStructure C)
    (hE : ∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
      E.conflation i p ↔ IsSplitConflation C i p)
    (X : BoundedChainComplex C) (hcon : IsContractible C X) :
    IsAcyclic E X := by
  rcases hcon with ⟨h, hh⟩
  have hdh : ∀ n : ℤ, C.id (X.obj (n + 1)) =
      C.add (C.comp (X.d n) (h n)) (C.comp (h (n + 1)) (X.d (n + 1))) := by
    intro n
    have hn := hh n
    change C.add (C.id _) (C.neg (C.zero _ _)) = _ at hn
    rw [neg_zero C, add_zero C] at hn
    exact hn
  have hstep : ∀ (n : ℤ) (S : SplitStep C X h n),
      ∃ (S' : SplitStep C X h (n + 1)) (e : C.Hom (X.obj n) S'.Z),
        C.comp S'.m e = X.d n ∧ IsSplitConflation C S.m e := by
    intro n S
    obtain ⟨Z', e, hcok⟩ := hWIC.1 S.m S.r S.r_comp_m
    have hker : IsKernel C S.m e := by
      refine ⟨hcok.1, fun {W} t ht => ?_⟩
      have h1 : C.comp (C.add (C.id (X.obj n)) (C.neg (C.comp S.m S.r))) S.m =
          C.zero S.Z (X.obj n) := by
        rw [C.add_comp, C.id_comp, neg_comp C, ← C.assoc, S.r_comp_m, C.comp_id, add_neg_cancel C]
      obtain ⟨s, hs, _⟩ := hcok.2 (C.add (C.id (X.obj n)) (C.neg (C.comp S.m S.r))) h1
      have hsum : C.add (C.comp S.m S.r) (C.comp s e) = C.id (X.obj n) := by
        rw [hs, C.add_comm (C.comp S.m S.r), C.add_assoc, C.neg_add_cancel, add_zero C]
      refine ⟨C.comp S.r t, ?_, fun u hu => by rw [← hu, C.assoc, S.r_comp_m, C.id_comp]⟩
      calc C.comp S.m (C.comp S.r t)
          = C.add (C.comp (C.comp S.m S.r) t) (C.comp (C.comp s e) t) := by
              rw [C.assoc, ← C.assoc s, ht, C.comp_zero, add_zero C]
        _ = C.comp (C.add (C.comp S.m S.r) (C.comp s e)) t := (C.add_comp _ _ _).symm
        _ = t := by rw [hsum, C.id_comp]
    have hsplit : IsSplitConflation C S.m e := ⟨hker, hcok, ⟨S.r, S.r_comp_m⟩⟩
    obtain ⟨m', hm', _⟩ := hcok.2 (X.d n) S.d_comp_m
    let r_next : C.Hom (X.obj (n + 1)) Z' := C.comp e (h n)
    have hr_next_m' : C.comp r_next m' = C.id Z' := by
      apply isEpi_of_isCokernel C hcok
      calc C.comp (C.comp r_next m') e
          = C.comp e (C.comp (h n) (C.comp m' e)) := by rw [← C.assoc, ← C.assoc]
        _ = C.comp e (C.comp (h n) (X.d n)) := by rw [hm']
        _ = C.add (C.comp e (C.comp S.m S.r)) (C.comp e (C.comp (h n) (X.d n))) := by
            rw [C.assoc e S.m S.r, hcok.1, C.zero_comp, C.zero_add]
        _ = C.comp e (C.add (C.comp S.m S.r) (C.comp (h n) (X.d n))) := (C.comp_add _ _ _).symm
        _ = C.comp (C.id Z') e := by rw [← S.id_eq, C.comp_id, C.id_comp]
    have hdm' : C.comp (X.d (n + 1)) m' = C.zero Z' (X.obj (n + 1 + 1)) := by
      apply isEpi_of_isCokernel C hcok
      rw [← C.assoc, hm', X.d_comp_d n, C.zero_comp]
    have hid_next : C.id (X.obj (n + 1)) =
        C.add (C.comp m' r_next) (C.comp (h (n + 1)) (X.d (n + 1))) := by
      have h0 := hdh n
      rw [← hm', ← C.assoc m' e (h n)] at h0
      exact h0
    exact ⟨⟨Z', m', r_next, hr_next_m', hdm', hid_next⟩, e, hm', hsplit⟩
  -- Base case at any `n ≤ X.lo`: `X.obj (n - 1)` is a zero object
  let hbase_at : ∀ n : ℤ, n ≤ X.lo → SplitStep C X h n := fun n hn =>
    { Z := C.zeroObj
      m := C.zero C.zeroObj (X.obj n)
      r := C.zero (X.obj n) C.zeroObj
      r_comp_m := (C.comp_zero _).trans C.zeroObj_id.symm
      d_comp_m := C.comp_zero _
      id_eq := by
        obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
        have hm0 : IsZeroObj C (X.obj m) := X.bounded m (Or.inl (by omega))
        have h0 := hdh m
        rw [hom_from_zeroObj C hm0 (X.d m), C.zero_comp] at h0
        rw [C.comp_zero]
        exact h0 }
  -- Build a `ℕ`-indexed sequence `seq : ∀ k : ℕ, SplitStep C X h (X.lo + k)` via `Nat.rec`
  let seq : ∀ k : ℕ, SplitStep C X h (X.lo + k) :=
    Nat.rec
      (hbase_at (X.lo + (0 : ℕ)) (by omega))
      (fun k Sk =>
        have hEq : X.lo + (k : ℤ) + 1 = X.lo + ((k + 1 : ℕ) : ℤ) := by omega
        hEq ▸ Classical.choose (hstep (X.lo + k) Sk))
  -- Transport `SplitStep` across `n = X.lo + k` for `X.lo ≤ n`, else `hbase_at n`
  let stepAt : ∀ n : ℤ, SplitStep C X h n := fun n =>
    if hle : X.lo ≤ n then
      (show X.lo + ((n - X.lo).toNat : ℤ) = n by omega) ▸ seq (n - X.lo).toNat
    else
      hbase_at n (by omega)
  -- For `X.lo ≤ n`, `stepAt (n + 1)` is the successor of `stepAt n`!
  have hstepAt_succ : ∀ (n : ℤ) (hle : X.lo ≤ n),
      ∃ e : C.Hom (X.obj n) (stepAt (n + 1)).Z,
        C.comp (stepAt (n + 1)).m e = X.d n ∧ IsSplitConflation C (stepAt n).m e := by
    intro n hle
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = X.lo + (k : ℤ) := ⟨(n - X.lo).toNat, by omega⟩
    have hspec := Classical.choose_spec (hstep (X.lo + k) (seq k))
    have hk0 : (X.lo + (k : ℤ) - X.lo).toNat = k := by omega
    have hk1 : (X.lo + (k : ℤ) + 1 - X.lo).toNat = k + 1 := by omega
    have hle1 : X.lo ≤ X.lo + (k : ℤ) + 1 := by omega
    have hs0 : stepAt (X.lo + (k : ℤ)) = seq k := by
      dsimp only [stepAt]
      rw [dif_pos hle]
      generalize_proofs hEq
      have : (X.lo + (k : ℤ) - X.lo).toNat = k := hk0
      revert hEq
      rw [this]
      intro hEq
      rfl
    have hs1 : stepAt (X.lo + (k : ℤ) + 1) = Classical.choose (hstep (X.lo + k) (seq k)) := by
      have hrec : ∀ {a b : ℤ} (h1 : a = b) (h2 : b = a) (S : SplitStep C X h a),
          (h2 ▸ h1 ▸ S) = S := by
        intro a b h1 h2 S; cases h1; rfl
      dsimp only [stepAt]
      rw [dif_pos hle1]
      generalize_proofs hEq1
      revert hEq1
      rw [hk1]
      intro hEq1
      exact hrec _ hEq1 _
    rw [hs0, hs1]
    exact hspec
  have he_exists : ∀ n : ℤ,
      ∃ e : C.Hom (X.obj n) (stepAt (n + 1)).Z,
        C.comp (stepAt (n + 1)).m e = X.d n ∧ IsSplitConflation C (stepAt n).m e := by
    intro n
    by_cases hle : X.lo ≤ n
    · exact hstepAt_succ n hle
    · refine ⟨C.zero (X.obj n) (stepAt (n + 1)).Z, ?_, ?_⟩
      · have hXn0 : IsZeroObj C (X.obj n) := X.bounded n (Or.inl (by omega))
        exact (hom_from_zeroObj C hXn0 _).trans (hom_from_zeroObj C hXn0 (X.d n)).symm
      · have hXn0 : IsZeroObj C (X.obj n) := X.bounded n (Or.inl (by omega))
        have hZn0 : IsZeroObj C (stepAt n).Z := by
          dsimp only [stepAt]; rw [dif_neg hle]; exact C.zeroObj_id
        have hZn10 : IsZeroObj C (stepAt (n + 1)).Z := by
          have hZ_eq : ∀ {a b : ℤ} (hab : a = b) (S : SplitStep C X h a), (hab ▸ S).Z = S.Z := by
            intro a b hab S; cases hab; rfl
          by_cases hle1 : X.lo ≤ n + 1
          · have h0 : (n + 1 - X.lo).toNat = 0 := by omega
            dsimp only [stepAt]
            rw [dif_pos hle1, hZ_eq, h0]
            exact C.zeroObj_id
          · dsimp only [stepAt]; rw [dif_neg hle1]; exact C.zeroObj_id
        refine ⟨⟨hom_to_zeroObj C hZn10 _, fun {W} t _ =>
                  ⟨C.zero W (stepAt n).Z,
                   (hom_to_zeroObj C hXn0 _).trans (hom_to_zeroObj C hXn0 t).symm,
                   fun u _ => hom_to_zeroObj C hZn0 u⟩⟩,
                ⟨hom_to_zeroObj C hZn10 _, fun {W} t _ =>
                  ⟨C.zero (stepAt (n + 1)).Z W,
                   (hom_from_zeroObj C hXn0 _).trans (hom_from_zeroObj C hXn0 t).symm,
                   fun u _ => hom_from_zeroObj C hZn10 u⟩⟩,
                ⟨C.zero (X.obj n) (stepAt n).Z, (hom_to_zeroObj C hZn0 _).trans hZn0.symm⟩⟩
  choose e he_d he_split using he_exists
  exact ⟨fun n => (stepAt n).Z, fun n => (stepAt n).m, e, he_d, fun n => (hE _ _).mpr (he_split n)⟩

end SplitDerivedCategory

end OMA.P_mo_196215

/-- Official OMA solution theorem matching `OMA.S_mo_196215.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_196215.main := by
  open OMA.S_mo_196215 OMA.P_mo_196215 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _
    exact part1_banach_abelian_iff A
  · intro C
    exact ⟨splitExactStructure C, fun _ _ => Iff.rfl,
           fun E' {_ _ _} _ _ h => exactStructure_contains_split C E' h⟩
  · intro Q
    exact ⟨maxExactStructure Q, fun _ _ => Iff.rfl,
           fun E' {_ _ _} _ _ h => ⟨E'.isKernel_of_conflation h, E'.isCokernel_of_conflation h⟩⟩
  · intro C E
    refine ⟨fun s hs => locFunctor_inverts_quasiIso C E s hs,
            fun T F hF => derivedCat_universal C E T F hF,
            fun i p hE hns =>
              ⟨conflationComplex_iso_zero_in_derived C E i p hE,
               conflationComplex_not_iso_zero_in_homotopy C E i p hE hns⟩⟩
  · intro C E hE
    have h1 : ∀ X : BoundedChainComplex C, IsAcyclic E X → IsContractible C X :=
      fun X hX => isContractible_of_isAcyclic_split C E hE X hX
    have h2 : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
        IsQuasiIso E s → (HomotopyCat C).IsIso s := by
      intro X Y s ⟨f, hf, hacyc⟩
      rw [← hf]
      exact isIso_in_homotopyCat_of_contractible_cone C f (h1 (mappingCone f) hacyc)
    have h3 : ∃ R : CatFunctor (DerivedCat C E) (HomotopyCat C),
        CatFunctor.compCat R (locFunctor C E) = CatFunctor.idCat (HomotopyCat C) ∧
        CatFunctor.compCat (locFunctor C E) R = CatFunctor.idCat (DerivedCat C E) := by
      obtain ⟨R, hRQ, _⟩ := derivedCat_universal C E (HomotopyCat C) (CatFunctor.idCat (HomotopyCat C))
        (fun s hs => h2 s hs)
      obtain ⟨_, _, huniq⟩ := derivedCat_universal C E (DerivedCat C E) (locFunctor C E)
        (fun s hs => locFunctor_inverts_quasiIso C E s hs)
      have hQR_comp : CatFunctor.compCat (CatFunctor.compCat (locFunctor C E) R) (locFunctor C E) =
          locFunctor C E := by
        have hassoc : CatFunctor.compCat (CatFunctor.compCat (locFunctor C E) R) (locFunctor C E) =
            CatFunctor.compCat (locFunctor C E) (CatFunctor.compCat R (locFunctor C E)) := rfl
        rw [hassoc, hRQ]
        rfl
      have hid_comp : CatFunctor.compCat (CatFunctor.idCat (DerivedCat C E)) (locFunctor C E) =
          locFunctor C E := rfl
      have hQR : CatFunctor.compCat (locFunctor C E) R = CatFunctor.idCat (DerivedCat C E) :=
        (huniq _ hQR_comp).trans (huniq _ hid_comp).symm
      exact ⟨R, hRQ, hQR⟩
    have h4 : IsWeaklyIdempotentComplete C →
        ∀ X : BoundedChainComplex C, IsAcyclic E X ↔ IsContractible C X :=
      fun hWIC X => ⟨h1 X, isAcyclic_split_of_isContractible_of_wic C hWIC E hE X⟩
    exact ⟨h1, h2, h3, h4⟩
