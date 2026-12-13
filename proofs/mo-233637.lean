import OMAStatements.S_mo_233637

namespace OMA.P_mo_233637

open OMA.S_mo_233637

private lemma hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 := by
    rw [← hf 0 0, add_zero]
  calc
    f 0 = 0 + f 0 := (zero_add (f 0)).symm
    _ = (-f 0 + f 0) + f 0 := by rw [neg_add_cancel]
    _ = -f 0 + (f 0 + f 0) := add_assoc (-f 0) (f 0) (f 0)
    _ = -f 0 + f 0 := by rw [h1]
    _ = 0 := neg_add_cancel (f 0)

private lemma smul_zero_left {R M : Type} [Ring R] [AddCommGroup M]
    {smul : R → M → M} (hsmul : IsModuleAction smul) (x : M) :
    smul 0 x = 0 := by
  have h1 : smul 0 x + smul 0 x = smul 0 x := by
    rw [← hsmul.2.2.1 0 0 x, add_zero]
  calc
    smul 0 x = 0 + smul 0 x := (zero_add (smul 0 x)).symm
    _ = (-smul 0 x + smul 0 x) + smul 0 x := by rw [neg_add_cancel]
    _ = -smul 0 x + (smul 0 x + smul 0 x) := add_assoc (-smul 0 x) (smul 0 x) (smul 0 x)
    _ = -smul 0 x + smul 0 x := by rw [h1]
    _ = 0 := neg_add_cancel (smul 0 x)

private lemma smul_zero_right {R M : Type} [Ring R] [AddCommGroup M]
    {smul : R → M → M} (hsmul : IsModuleAction smul) (r : R) :
    smul r 0 = 0 :=
  hom_zero (f := smul r) (hsmul.2.2.2 r)

private lemma subsingleton_iff_of_iso {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {φ : A → B} (hφ : IsGroupIso φ) :
    IsSubsingletonGroup A ↔ IsSubsingletonGroup B := by
  rcases hφ with ⟨h_hom, h_inj, h_surj⟩
  constructor
  · intro hA b
    rcases h_surj b with ⟨a, rfl⟩
    rw [hA a, hom_zero h_hom]
  · intro hB a
    apply h_inj a 0
    rw [hom_zero h_hom, hB (φ a)]

private lemma subsingleton_between_zeros {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C}
    (hf : IsAddHom f) (hex : IsExactAt f g)
    (hA : IsSubsingletonGroup A) (hC : IsSubsingletonGroup C) :
    IsSubsingletonGroup B := by
  intro b
  rcases (hex b).mp (hC (g b)) with ⟨a, rfl⟩
  rw [hA a, hom_zero hf]

private lemma main_proof :
    (∀ (H : Nat → Type) [∀ i, AddCommGroup (H i)],
      (∀ t d : Nat, HasDepth H t → HasDim H d → t ≤ d) ∧
      (∀ t1 t2 : Nat, HasDepth H t1 → HasDepth H t2 → t1 = t2) ∧
      (∀ d1 d2 : Nat, HasDim H d1 → HasDim H d2 → d1 = d2) ∧
      (∀ t d : Nat, HasDepth H t → HasDim H d →
        (t = d ↔ ∀ i : Nat, i ≠ d → IsSubsingletonGroup (H i)))) ∧
    (∀ (H1 H2 : Nat → Type) [∀ i, AddCommGroup (H1 i)] [∀ i, AddCommGroup (H2 i)],
      (∀ i : Nat, ∃ φ : H1 i → H2 i, IsGroupIso φ) →
      (∀ t : Nat, HasDepth H1 t ↔ HasDepth H2 t) ∧
      (∀ d : Nat, HasDim H1 d ↔ HasDim H2 d) ∧
      ((∃ d : Nat, HasDepth H1 d ∧ HasDim H1 d) ↔ (∃ d : Nat, HasDepth H2 d ∧ HasDim H2 d))) ∧
    (∀ (R : Type) [CommRing R] (H : Nat → Type) [∀ i, AddCommGroup (H i)]
        (smul : ∀ i, R → H i → H i),
      (∀ i, IsModuleAction (smul i)) →
      (∀ i : Nat, IsIdeal (Annihilator (smul i))) ∧
      (∀ d : Nat, IsIdeal (fun r : R => ∀ i : Nat, i < d → Annihilator (smul i) r)) ∧
      (∀ i : Nat, IsSubsingletonGroup (H i) ↔ Annihilator (smul i) 1) ∧
      (∀ i : Nat, IsSubsingletonGroup (H i) ↔ ∀ r : R, Annihilator (smul i) r) ∧
      (∀ t d : Nat, HasDepth H t → HasDim H d →
        (t = d ↔ ∀ i : Nat, i < d → Annihilator (smul i) 1)) ∧
      (∀ (t d : Nat) (m p : R → Prop),
        HasDepth H t → HasDim H d →
        (∀ J : R → Prop, IsIdeal J → (∀ r : R, m r → J r) → (∀ r : R, J r → m r) ∨ J 1) →
        (∀ i : Nat, i < d → ∀ r : R, m r → Annihilator (smul i) r) →
        IsIdeal p → ¬ p 1 →
        (∀ r : R, (∀ i : Nat, i < d → Annihilator (smul i) r) → p r) →
        t < d ∧ (∀ r : R, p r ↔ m r))) ∧
    (∀ (H1 H2 H3 : Nat → Type)
        [∀ i, AddCommGroup (H1 i)] [∀ i, AddCommGroup (H2 i)] [∀ i, AddCommGroup (H3 i)]
        (α : ∀ i, H1 i → H2 i) (β : ∀ i, H2 i → H3 i) (δ : ∀ i, H3 i → H1 (i + 1)),
      IsLocalCohomLES H1 H2 H3 α β δ →
      (∀ t : Nat,
        (∀ i : Nat, i < t → IsSubsingletonGroup (H1 i)) →
        (∀ i : Nat, i < t → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, i < t → IsSubsingletonGroup (H2 i)) ∧
      (∀ t : Nat,
        (∀ i : Nat, i < t → IsSubsingletonGroup (H2 i)) →
        (∀ i : Nat, i + 1 < t → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, i < t → IsSubsingletonGroup (H1 i)) ∧
      (∀ d : Nat,
        (∀ i : Nat, d < i → IsSubsingletonGroup (H1 i)) →
        (∀ i : Nat, d < i → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, d < i → IsSubsingletonGroup (H2 i))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Depth-dimension inequality, uniqueness, and Cohen-Macaulay characterization.
    intro H _
    have hle : ∀ t d : Nat, HasDepth H t → HasDim H d → t ≤ d := fun t d ht hd =>
      Nat.le_of_not_lt fun hdt => hd.2 (ht.1 d hdt)
    refine ⟨hle, ?_, ?_, ?_⟩
    · intro t1 t2 h1 h2
      exact Nat.le_antisymm
        (Nat.le_of_not_lt fun h => h2.2 (h1.1 t2 h))
        (Nat.le_of_not_lt fun h => h1.2 (h2.1 t1 h))
    · intro d1 d2 h1 h2
      exact Nat.le_antisymm
        (Nat.le_of_not_lt fun h => h1.2 (h2.1 d1 h))
        (Nat.le_of_not_lt fun h => h2.2 (h1.1 d2 h))
    · intro t d ht hd
      constructor
      · intro htd i hne
        subst htd
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt => exact ht.1 i hlt
        | inr hgt => exact hd.1 i hgt
      · intro hvan
        have htd : t ≤ d := hle t d ht hd
        exact Nat.le_antisymm htd (Nat.le_of_not_lt fun hlt => ht.2 (hvan t (Nat.ne_of_lt hlt)))
  · -- Part 2: Invariance and Cohen-Macaulay transfer under local cohomology isomorphism.
    intro H1 H2 _ _ hiso
    have hsub : ∀ i : Nat, IsSubsingletonGroup (H1 i) ↔ IsSubsingletonGroup (H2 i) := by
      intro i
      rcases hiso i with ⟨φ, hφ⟩
      exact subsingleton_iff_of_iso hφ
    have hDepth : ∀ t : Nat, HasDepth H1 t ↔ HasDepth H2 t := by
      intro t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hi => (hsub i).mp (h1 i hi), fun h => h2 ((hsub t).mpr h)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hi => (hsub i).mpr (h1 i hi), fun h => h2 ((hsub t).mp h)⟩
    have hDim : ∀ d : Nat, HasDim H1 d ↔ HasDim H2 d := by
      intro d
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hi => (hsub i).mp (h1 i hi), fun h => h2 ((hsub d).mpr h)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hi => (hsub i).mpr (h1 i hi), fun h => h2 ((hsub d).mp h)⟩
    refine ⟨hDepth, hDim, ?_⟩
    constructor
    · rintro ⟨d, h1, h2⟩
      exact ⟨d, (hDepth d).mp h1, (hDim d).mp h2⟩
    · rintro ⟨d, h1, h2⟩
      exact ⟨d, (hDepth d).mpr h1, (hDim d).mpr h2⟩
  · -- Part 3: Annihilator ideals and non-Cohen-Macaulay locus criteria.
    intro R _ H _ smul hsmul
    have hIdeal_i : ∀ i : Nat, IsIdeal (Annihilator (smul i)) := by
      intro i
      refine ⟨fun x => smul_zero_left (hsmul i) x, ?_, ?_⟩
      · intro r s hr hs x
        rw [(hsmul i).2.2.1 r s x, hr x, hs x, add_zero]
      · intro r s hs x
        rw [(hsmul i).2.1 r s x, hs x, smul_zero_right (hsmul i) r]
    have hIdeal_a : ∀ d : Nat, IsIdeal (fun r : R => ∀ i : Nat, i < d → Annihilator (smul i) r) := by
      intro d
      refine ⟨fun i _ => (hIdeal_i i).1, ?_, ?_⟩
      · intro r s hr hs i hi
        exact (hIdeal_i i).2.1 r s (hr i hi) (hs i hi)
      · intro r s hs i hi
        exact (hIdeal_i i).2.2 r s (hs i hi)
    have hAnn1 : ∀ i : Nat, IsSubsingletonGroup (H i) ↔ Annihilator (smul i) 1 := by
      intro i
      constructor
      · intro h0 x
        rw [(hsmul i).1 x, h0 x]
      · intro h1 x
        rw [← (hsmul i).1 x, h1 x]
    have hAnnAll : ∀ i : Nat, IsSubsingletonGroup (H i) ↔ ∀ r : R, Annihilator (smul i) r := by
      intro i
      constructor
      · intro h0 r x
        rw [h0 x, smul_zero_right (hsmul i) r]
      · intro hall
        exact (hAnn1 i).mpr (hall 1)
    refine ⟨hIdeal_i, hIdeal_a, hAnn1, hAnnAll, ?_, ?_⟩
    · intro t d ht hd
      constructor
      · intro htd i hi
        subst htd
        exact (hAnn1 i).mp (ht.1 i hi)
      · intro hall
        have htd : t ≤ d := Nat.le_of_not_lt fun hdt => hd.2 (ht.1 d hdt)
        exact Nat.le_antisymm htd (Nat.le_of_not_lt fun hlt =>
          ht.2 ((hAnn1 t).mpr (hall t hlt)))
    · intro t d m p ht hd hmax hm hp_id hp_prop hp_sub
      have hmp : ∀ r : R, m r → p r := fun r hmr => hp_sub r (fun i hi => hm i hi r hmr)
      have hpm : ∀ r : R, p r → m r := by
        cases hmax p hp_id hmp with
        | inl h => exact h
        | inr h1 => exact absurd h1 hp_prop
      have htd : t ≤ d := Nat.le_of_not_lt fun hdt => hd.2 (ht.1 d hdt)
      have hne : t ≠ d := by
        intro heq
        subst heq
        exact hp_prop (hp_sub 1 (fun i hi => (hAnn1 i).mp (ht.1 i hi)))
      have hlt : t < d := by
        cases Nat.lt_or_gt_of_ne hne with
        | inl h => exact h
        | inr h => exact absurd h (Nat.not_lt.mpr htd)
      exact ⟨hlt, fun r => ⟨hpm r, hmp r⟩⟩
  · -- Part 4: Long exact sequence depth and dimension propagation bounds.
    intro H1 H2 H3 _ _ _ α β δ hLES
    rcases hLES with ⟨hα, _, hδ, hα0_inj, hex_αβ, _, hex_δα⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t h1 h3 i hi
      exact subsingleton_between_zeros (hα i) (hex_αβ i) (h1 i hi) (h3 i hi)
    · intro t h2 h3 i hi
      cases i with
      | zero =>
        intro x
        apply hα0_inj x 0
        rw [hom_zero (hα 0), h2 0 hi (α 0 x)]
      | succ j =>
        exact subsingleton_between_zeros (hδ j) (hex_δα j) (h3 j hi) (h2 (j + 1) hi)
    · intro d h1 h3 i hi
      exact subsingleton_between_zeros (hα i) (hex_αβ i) (h1 i hi) (h3 i hi)

end OMA.P_mo_233637

theorem OMA.solution : type_of% @OMA.S_mo_233637.main :=
  OMA.P_mo_233637.main_proof
