import OMAStatements.S_mo_303293

namespace OMA.P_mo_303293

open OMA.S_mo_303293

section Part1

private theorem iso_ortho_right (C : CatData) {A B X Y : C.Obj}
    (e : C.Hom A B) (f : C.Hom X Y) (hf : IsIso C f) : Ortho C e f := by
  rcases hf with ⟨g, hgf, hfg⟩
  intro u v hsq
  refine ⟨C.comp g v, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, ← hsq, ← C.comp_assoc, hgf, C.id_comp]
  · rw [← C.comp_assoc, hfg, C.id_comp]
  · intro h' _ hfh'
    rw [← hfh', ← C.comp_assoc, hgf, C.id_comp]

private theorem iso_rightOrtho (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    {X Y : C.Obj} (f : C.Hom X Y) (hf : IsIso C f) : RightOrtho C L f :=
  fun e _ => iso_ortho_right C e f hf

private theorem comp_rightOrtho (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z)
    (hf : RightOrtho C L f) (hg : RightOrtho C L g) : RightOrtho C L (C.comp g f) := by
  intro A B e he u v hsq
  have hsq1 : C.comp g (C.comp f u) = C.comp v e := by
    rw [← C.comp_assoc, hsq]
  rcases hg e he (C.comp f u) v hsq1 with ⟨k, ⟨hke, hgk⟩, hkuniq⟩
  rcases hf e he u k hke.symm with ⟨h, ⟨hhe, hfh⟩, hhuniq⟩
  refine ⟨h, ⟨hhe, ?_⟩, ?_⟩
  · rw [C.comp_assoc, hfh, hgk]
  · intro h' hh'e hgf'
    have hfh' : C.comp f h' = k := by
      apply hkuniq (C.comp f h')
      · rw [C.comp_assoc, hh'e]
      · rw [← C.comp_assoc, hgf']
    exact hhuniq h' hh'e hfh'

private theorem pullback_rightOrtho_clean (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    {P A B Y : C.Obj} (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A Y) (g : C.Hom B Y)
    (hpb : IsPullback C p₁ p₂ f g) (hg : RightOrtho C L g) : RightOrtho C L p₁ := by
  rcases hpb with ⟨hcomm, huniv⟩
  intro U V e he u v hsq
  have hsq1 : C.comp g (C.comp p₂ u) = C.comp (C.comp f v) e := by
    rw [← C.comp_assoc, ← hcomm, C.comp_assoc, hsq, ← C.comp_assoc]
  rcases hg e he (C.comp p₂ u) (C.comp f v) hsq1 with ⟨k, ⟨hke, hgk⟩, hkuniq⟩
  rcases huniv v k hgk.symm with ⟨h, ⟨hp1h, hp2h⟩, hpbuniq⟩
  refine ⟨h, ⟨?_, hp1h⟩, ?_⟩
  · have hucomm : C.comp f (C.comp p₁ u) = C.comp g (C.comp p₂ u) := by
      rw [← C.comp_assoc, ← C.comp_assoc, hcomm]
    rcases huniv (C.comp p₁ u) (C.comp p₂ u) hucomm with ⟨w, _, hwuniq⟩
    have h1 : C.comp h e = w := hwuniq (C.comp h e)
      (by rw [← C.comp_assoc, hp1h, hsq]) (by rw [← C.comp_assoc, hp2h, hke])
    have h2 : u = w := hwuniq u rfl rfl
    exact h1.trans h2.symm
  · intro h' hh'e hp1h'
    have hp2h' : C.comp p₂ h' = k := by
      apply hkuniq (C.comp p₂ h')
      · rw [C.comp_assoc, hh'e]
      · rw [← C.comp_assoc, ← hcomm, C.comp_assoc, hp1h']
    exact hpbuniq h' hp1h' hp2h'

private theorem retract_rightOrtho (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y)
    (hret : IsRetract C f g) (hg : RightOrtho C L g) : RightOrtho C L f := by
  rcases hret with ⟨i₁, r₁, i₂, r₂, hri1, hri2, hgi1, hfr1⟩
  intro U V e he u v hsq
  have hsq1 : C.comp g (C.comp i₁ u) = C.comp (C.comp i₂ v) e := by
    rw [← C.comp_assoc, hgi1, C.comp_assoc, hsq, ← C.comp_assoc]
  rcases hg e he (C.comp i₁ u) (C.comp i₂ v) hsq1 with ⟨k, ⟨hke, hgk⟩, hkuniq⟩
  refine ⟨C.comp r₁ k, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, hke, ← C.comp_assoc, hri1, C.id_comp]
  · rw [← C.comp_assoc, hfr1, C.comp_assoc, hgk, ← C.comp_assoc, hri2, C.id_comp]
  · intro h' hh'e hfh'
    have hik : C.comp i₁ h' = k := by
      apply hkuniq (C.comp i₁ h')
      · rw [C.comp_assoc, hh'e]
      · rw [← C.comp_assoc, hgi1, C.comp_assoc, hfh']
    rw [← hik, ← C.comp_assoc, hri1, C.id_comp]

private theorem right_cancel_mono (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z)
    (hgf : RightOrtho C L (C.comp g f)) (hg : IsMono C g) : RightOrtho C L f := by
  intro U V e he u v hsq
  have hsq1 : C.comp (C.comp g f) u = C.comp (C.comp g v) e := by
    rw [C.comp_assoc, hsq, ← C.comp_assoc]
  rcases hgf e he u (C.comp g v) hsq1 with ⟨h, ⟨hhe, hgfh⟩, huniq⟩
  refine ⟨h, ⟨hhe, ?_⟩, ?_⟩
  · apply hg
    rw [← C.comp_assoc, hgfh]
  · intro h' hh'e hfh'
    apply huniq h' hh'e
    rw [C.comp_assoc, hfh']

end Part1

section Part2

private theorem splitEpi_isEffectiveEpi (C : CatData) {A B K : C.Obj}
    (e : C.Hom A B) (p₁ p₂ : C.Hom K A)
    (hsplit : IsSplitEpi C e) (hkp : IsPullback C p₁ p₂ e e) : IsEffectiveEpi C e := by
  rcases hsplit with ⟨s, hes⟩
  rcases hkp with ⟨hcomm, huniv⟩
  refine ⟨K, p₁, p₂, ⟨hcomm, huniv⟩, hcomm, ?_⟩
  intro T q hq
  refine ⟨C.comp q s, ?_, ?_⟩
  · have heid : C.comp e (C.id A) = C.comp e (C.comp s e) := by
      rw [C.comp_id, ← C.comp_assoc, hes, C.id_comp]
    rcases huniv (C.id A) (C.comp s e) heid with ⟨u, ⟨hp1u, hp2u⟩, _⟩
    calc C.comp (C.comp q s) e
        = C.comp q (C.comp s e) := C.comp_assoc q s e
      _ = C.comp q (C.comp p₂ u) := by rw [hp2u]
      _ = C.comp (C.comp q p₂) u := (C.comp_assoc q p₂ u).symm
      _ = C.comp (C.comp q p₁) u := by rw [hq]
      _ = C.comp q (C.comp p₁ u) := C.comp_assoc q p₁ u
      _ = C.comp q (C.id A) := by rw [hp1u]
      _ = q := C.comp_id q
  · intro h' hh'
    calc h' = C.comp h' (C.id B) := (C.comp_id h').symm
      _ = C.comp h' (C.comp e s) := by rw [hes]
      _ = C.comp (C.comp h' e) s := (C.comp_assoc h' e s).symm
      _ = C.comp q s := by rw [hh']

private theorem coequalizer_isEpi (C : CatData) {K A B : C.Obj}
    (p₁ p₂ : C.Hom K A) (e : C.Hom A B) (hcoeq : IsCoequalizer C p₁ p₂ e) : IsEpi C e := by
  rcases hcoeq with ⟨hcomm, huniv⟩
  intro Z a b hab
  have hq : C.comp (C.comp a e) p₁ = C.comp (C.comp a e) p₂ := by
    rw [C.comp_assoc, hcomm, ← C.comp_assoc]
  rcases huniv (C.comp a e) hq with ⟨h, _, huniq⟩
  have ha : a = h := huniq a rfl
  have hb : b = h := huniq b hab.symm
  exact ha.trans hb.symm

private theorem effEpi_isEpi (C : CatData) {A B : C.Obj}
    (e : C.Hom A B) (he : IsEffectiveEpi C e) : IsEpi C e := by
  rcases he with ⟨K, p₁, p₂, _, hcoeq⟩
  exact coequalizer_isEpi C p₁ p₂ e hcoeq

private theorem regMono_rightOrtho_epi (C : CatData) {X Y : C.Obj}
    (m : C.Hom X Y) (hm : IsRegMono C m) : RightOrtho C (IsEpi C) m := by
  rcases hm with ⟨Z, f, g, hfm, huniv⟩
  intro A B e he u v hsq
  have hfv : C.comp f v = C.comp g v := by
    apply he
    calc C.comp (C.comp f v) e
        = C.comp f (C.comp v e) := C.comp_assoc f v e
      _ = C.comp f (C.comp m u) := by rw [hsq]
      _ = C.comp (C.comp f m) u := (C.comp_assoc f m u).symm
      _ = C.comp (C.comp g m) u := by rw [hfm]
      _ = C.comp g (C.comp m u) := C.comp_assoc g m u
      _ = C.comp g (C.comp v e) := by rw [hsq]
      _ = C.comp (C.comp g v) e := (C.comp_assoc g v e).symm
  rcases huniv v hfv with ⟨h, hmh, huniq⟩
  refine ⟨h, ⟨?_, hmh⟩, ?_⟩
  · have hmu : C.comp f (C.comp m u) = C.comp g (C.comp m u) := by
      rw [← C.comp_assoc, ← C.comp_assoc, hfm]
    rcases huniv (C.comp m u) hmu with ⟨w, _, hwuniq⟩
    have h1 : C.comp h e = w := hwuniq (C.comp h e) (by rw [← C.comp_assoc, hmh, hsq])
    have h2 : u = w := hwuniq u rfl
    exact h1.trans h2.symm
  · intro h' _ hmh'
    exact huniq h' hmh'

private theorem mono_rightOrtho_effEpi (C : CatData) {X Y : C.Obj}
    (m : C.Hom X Y) (hm : IsMono C m) : RightOrtho C (IsEffectiveEpi C) m := by
  intro A B e he u v hsq
  rcases he with ⟨K, p₁, p₂, _, hcomm, huniv⟩
  have hup : C.comp u p₁ = C.comp u p₂ := by
    apply hm
    calc C.comp m (C.comp u p₁)
        = C.comp (C.comp m u) p₁ := (C.comp_assoc m u p₁).symm
      _ = C.comp (C.comp v e) p₁ := by rw [hsq]
      _ = C.comp v (C.comp e p₁) := C.comp_assoc v e p₁
      _ = C.comp v (C.comp e p₂) := by rw [hcomm]
      _ = C.comp (C.comp v e) p₂ := (C.comp_assoc v e p₂).symm
      _ = C.comp (C.comp m u) p₂ := by rw [hsq]
      _ = C.comp m (C.comp u p₂) := C.comp_assoc m u p₂
  rcases huniv u hup with ⟨h, hhe, huniq⟩
  have hepi : IsEpi C e := coequalizer_isEpi C p₁ p₂ e ⟨hcomm, huniv⟩
  refine ⟨h, ⟨hhe, ?_⟩, ?_⟩
  · apply hepi
    rw [C.comp_assoc, hhe, hsq]
  · intro h' hh'e _
    exact huniq h' hh'e

private theorem rightOrtho_splitEpi_isMono (C : CatData) (hcop : HasBinCoprod C)
    {X Y : C.Obj} (m : C.Hom X Y) (hm : RightOrtho C (IsSplitEpi C) m) : IsMono C m := by
  intro Z a b hab
  rcases hcop Z Z with ⟨S, inl, inr, hcopUniv⟩
  rcases hcopUniv (C.id Z) (C.id Z) with ⟨codiag, ⟨hcdl, hcdr⟩, hcdUniq⟩
  rcases hcopUniv a b with ⟨ab, ⟨habl, habr⟩, _⟩
  have hsplit : IsSplitEpi C codiag := ⟨inl, hcdl⟩
  have hsq : C.comp m ab = C.comp (C.comp m a) codiag := by
    rcases hcopUniv (C.comp m a) (C.comp m a) with ⟨w, _, hwuniq⟩
    have h1 : C.comp m ab = w := hwuniq (C.comp m ab)
      (by rw [C.comp_assoc, habl]) (by rw [C.comp_assoc, habr, hab])
    have h2 : C.comp (C.comp m a) codiag = w := hwuniq (C.comp (C.comp m a) codiag)
      (by rw [C.comp_assoc, hcdl, C.comp_id]) (by rw [C.comp_assoc, hcdr, C.comp_id])
    exact h1.trans h2.symm
  rcases hm codiag hsplit ab (C.comp m a) hsq with ⟨h, ⟨hhcd, _⟩, _⟩
  calc a = C.comp ab inl := habl.symm
    _ = C.comp (C.comp h codiag) inl := by rw [hhcd]
    _ = C.comp h (C.comp codiag inl) := C.comp_assoc h codiag inl
    _ = C.comp h (C.id Z) := by rw [hcdl]
    _ = C.comp h (C.comp codiag inr) := by rw [hcdr]
    _ = C.comp (C.comp h codiag) inr := (C.comp_assoc h codiag inr).symm
    _ = C.comp ab inr := by rw [hhcd]
    _ = b := habr

private theorem effEpi_rightOrtho_iff_mono (C : CatData)
    (hkp : HasKernelPairs C) (hcop : HasBinCoprod C)
    {X Y : C.Obj} (m : C.Hom X Y) :
    RightOrtho C (IsEffectiveEpi C) m ↔ IsMono C m := by
  constructor
  · intro hm
    apply rightOrtho_splitEpi_isMono C hcop m
    intro A B e hsplit
    rcases hkp e with ⟨K, p₁, p₂, hpb⟩
    exact hm e (splitEpi_isEffectiveEpi C e p₁ p₂ hsplit hpb)
  · exact mono_rightOrtho_effEpi C m

end Part2

section Part3

private theorem iso_ortho_left (C : CatData) {A B X Y : C.Obj}
    (e : C.Hom A B) (m : C.Hom X Y) (he : IsIso C e) : Ortho C e m := by
  rcases he with ⟨g, hge, heg⟩
  intro u v hsq
  refine ⟨C.comp u g, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, hge, C.comp_id]
  · rw [← C.comp_assoc, hsq, C.comp_assoc, heg, C.comp_id]
  · intro h' hh'e _
    rw [← hh'e, C.comp_assoc, heg, C.comp_id]

private theorem ofs_inter_iso (C : CatData)
    (L R : ∀ {A B : C.Obj}, C.Hom A B → Prop) (hofs : IsOFS C L R)
    {X Y : C.Obj} (f : C.Hom X Y) : (L f ∧ R f) ↔ IsIso C f := by
  rcases hofs with ⟨hR, hL, _⟩
  constructor
  · rintro ⟨hl, hr⟩
    have hortho : Ortho C f f := ((hR f).mp hr) f hl
    have hsq : C.comp f (C.id X) = C.comp (C.id Y) f := by
      rw [C.comp_id, C.id_comp]
    rcases hortho (C.id X) (C.id Y) hsq with ⟨g, ⟨hgf, hfg⟩, _⟩
    exact ⟨g, hgf, hfg⟩
  · intro hiso
    exact ⟨(hL f).mpr (fun m _ => iso_ortho_left C f m hiso),
      (hR f).mpr (iso_rightOrtho C L f hiso)⟩

private theorem ofs_R_sub_mono (C : CatData)
    (L R : ∀ {A B : C.Obj}, C.Hom A B → Prop) (hofs : IsOFS C L R)
    (hcop : HasBinCoprod C)
    (hsplitL : ∀ {A B : C.Obj} (e : C.Hom A B), IsSplitEpi C e → L e)
    {X Y : C.Obj} (m : C.Hom X Y) (hm : R m) : IsMono C m := by
  apply rightOrtho_splitEpi_isMono C hcop m
  intro A B e hsplit
  exact ((hofs.1 m).mp hm) e (hsplitL e hsplit)

private theorem ofs_R_eq_mono_iff (C : CatData)
    (L R : ∀ {A B : C.Obj}, C.Hom A B → Prop) (hofs : IsOFS C L R)
    (hcop : HasBinCoprod C)
    (hsplitL : ∀ {A B : C.Obj} (e : C.Hom A B), IsSplitEpi C e → L e) :
    (∀ {X Y : C.Obj} (m : C.Hom X Y), R m ↔ IsMono C m) ↔
      (∀ {A B : C.Obj} (l : C.Hom A B), L l → IsMono C l → IsIso C l) := by
  constructor
  · intro hReq A B l hLl hMl
    exact (ofs_inter_iso C L R hofs l).mp ⟨hLl, (hReq l).mpr hMl⟩
  · intro hLMiso X Y m
    constructor
    · exact ofs_R_sub_mono C L R hofs hcop hsplitL m
    · intro hm
      rcases hofs.2.2 m with ⟨M, l, r, hLl, hRr, hrl⟩
      have hMl : IsMono C l := by
        intro Z a b hab
        apply hm
        rw [← hrl, C.comp_assoc, C.comp_assoc, hab]
      have hIsol : IsIso C l := hLMiso l hLl hMl
      have hRl : R l := ((ofs_inter_iso C L R hofs l).mpr hIsol).2
      rw [← hrl]
      exact (hofs.1 (C.comp r l)).mpr (comp_rightOrtho C L l r ((hofs.1 l).mp hRl) ((hofs.1 r).mp hRr))

end Part3

section Part4

private theorem posetHom_ext {A B : FinPoset} {f g : PosetHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk ff mf =>
    cases g with
    | mk fg mg =>
      have hfun : ff = fg := funext h
      subst hfun
      rfl

private theorem discToChain_isMono : IsMono finPosetCat discToChain := by
  intro Z a b hab
  apply posetHom_ext
  intro x
  exact congrArg (fun (f : PosetHom Z boolChain) => f.toFun x) hab

private theorem discToChain_isEpi : IsEpi finPosetCat discToChain := by
  intro Z a b hab
  apply posetHom_ext
  intro x
  exact congrArg (fun (f : PosetHom boolDisc Z) => f.toFun x) hab

private theorem discToChain_not_isIso : ¬ IsIso finPosetCat discToChain := by
  rintro ⟨g, hgf, _⟩
  have hg0 : g.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
    congrArg (fun (f : PosetHom boolDisc boolDisc) => f.toFun ⟨0, by decide⟩) hgf
  have hg1 : g.toFun ⟨1, by decide⟩ = ⟨1, by decide⟩ :=
    congrArg (fun (f : PosetHom boolDisc boolDisc) => f.toFun ⟨1, by decide⟩) hgf
  have hle : boolChain.le ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    show (0 : Nat) ≤ 1
    decide
  have hmono : boolDisc.le (g.toFun ⟨0, by decide⟩) (g.toFun ⟨1, by decide⟩) := g.monotone hle
  rw [hg0, hg1] at hmono
  have h01 : (0 : Nat) = 1 := congrArg Fin.val hmono
  exact Nat.zero_ne_one h01

private theorem discToChain_not_rightOrtho_epi :
    ¬ RightOrtho finPosetCat (IsEpi finPosetCat) discToChain := by
  intro hortho
  have hsq : finPosetCat.comp discToChain (finPosetCat.id boolDisc) =
      finPosetCat.comp (finPosetCat.id boolChain) discToChain := rfl
  rcases hortho discToChain discToChain_isEpi
      (finPosetCat.id boolDisc) (finPosetCat.id boolChain) hsq with ⟨g, ⟨hg1, hg2⟩, _⟩
  exact discToChain_not_isIso ⟨g, hg1, hg2⟩

private theorem discToChain_rightOrtho_effEpi :
    RightOrtho finPosetCat (IsEffectiveEpi finPosetCat) discToChain :=
  mono_rightOrtho_effEpi finPosetCat discToChain discToChain_isMono

private theorem discToChain_not_effEpi : ¬ IsEffectiveEpi finPosetCat discToChain := by
  intro heff
  have hsq : finPosetCat.comp discToChain (finPosetCat.id boolDisc) =
      finPosetCat.comp (finPosetCat.id boolChain) discToChain := rfl
  rcases discToChain_rightOrtho_effEpi discToChain heff
      (finPosetCat.id boolDisc) (finPosetCat.id boolChain) hsq with ⟨g, ⟨hg1, hg2⟩, _⟩
  exact discToChain_not_isIso ⟨g, hg1, hg2⟩

end Part4

theorem main_proof : type_of% @OMA.S_mo_303293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C L
    exact ⟨fun f => iso_rightOrtho C L f,
      fun f g => comp_rightOrtho C L f g,
      fun p₁ p₂ f g => pullback_rightOrtho_clean C L p₁ p₂ f g,
      fun f g => retract_rightOrtho C L f g,
      fun f g => right_cancel_mono C L f g⟩
  · intro C
    exact ⟨fun e p₁ p₂ => splitEpi_isEffectiveEpi C e p₁ p₂,
      fun e => effEpi_isEpi C e,
      fun m => regMono_rightOrtho_epi C m,
      fun m => mono_rightOrtho_effEpi C m,
      fun hcop {_ _} m => rightOrtho_splitEpi_isMono C hcop m,
      fun hkp hcop {_ _} m => effEpi_rightOrtho_iff_mono C hkp hcop m⟩
  · intro C L R hofs
    exact ⟨fun f => ofs_inter_iso C L R hofs f,
      fun hcop hsplitL => ⟨fun m => ofs_R_sub_mono C L R hofs hcop hsplitL m,
        ofs_R_eq_mono_iff C L R hofs hcop hsplitL⟩⟩
  · exact ⟨discToChain_isMono, discToChain_isEpi, discToChain_not_isIso,
      discToChain_not_rightOrtho_epi, discToChain_rightOrtho_effEpi, discToChain_not_effEpi⟩

end OMA.P_mo_303293

theorem OMA.solution : type_of% @OMA.S_mo_303293.main := OMA.P_mo_303293.main_proof
