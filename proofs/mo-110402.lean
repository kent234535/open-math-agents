import OMAStatements.S_mo_110402

namespace OMA.P_mo_110402

open OMA.S_mo_110402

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

private lemma hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) (x : A) : f (-x) = -f x := by
  have h1 : f x + f (-x) = 0 := by
    rw [← hf x (-x), add_neg_cancel, hom_zero hf]
  calc
    f (-x) = 0 + f (-x) := (zero_add (f (-x))).symm
    _ = (-f x + f x) + f (-x) := by rw [neg_add_cancel]
    _ = -f x + (f x + f (-x)) := add_assoc (-f x) (f x) (f (-x))
    _ = -f x + 0 := by rw [h1]
    _ = -f x := add_zero (-f x)

private lemma inj_of_ker_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) (hker : ∀ a : A, f a = 0 → a = 0) :
    ∀ a1 a2 : A, f a1 = f a2 → a1 = a2 := by
  intro a1 a2 h
  have h0 : f (a1 + -a2) = 0 := by
    rw [hf, hom_neg hf, h, add_neg_cancel]
  have hd : a1 + -a2 = 0 := hker (a1 + -a2) h0
  calc
    a1 = a1 + 0 := (add_zero a1).symm
    _ = a1 + (-a2 + a2) := by rw [neg_add_cancel]
    _ = (a1 + -a2) + a2 := (add_assoc a1 (-a2) a2).symm
    _ = 0 + a2 := by rw [hd]
    _ = a2 := zero_add a2

private lemma filtration_vanish {G L : Nat → Type}
    [∀ r, AddCommGroup (G r)] [∀ r, AddCommGroup (L r)]
    {ι : ∀ r, L (r + 1) → G (r + 1)} {π : ∀ r, G (r + 1) → G r}
    (hFilt : IsMultiplicityFiltration G L ι π) :
    ∀ n : Nat, (∀ r : Nat, 1 ≤ r → r ≤ n → IsSubsingletonGroup (L r)) →
      IsSubsingletonGroup (G n) := by
  rcases hFilt with ⟨hG0, hι_hom, _, _, hex⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact hG0
  | succ n ih =>
    intro hL
    have hGn : IsSubsingletonGroup (G n) :=
      ih (fun r hr1 hr2 => hL r hr1 (Nat.le_succ_of_le hr2))
    have hLsucc : IsSubsingletonGroup (L (n + 1)) :=
      hL (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl (n + 1))
    intro g
    have hπg : π n g = 0 := hGn (π n g)
    rcases (hex n g).mp hπg with ⟨l, rfl⟩
    rw [hLsucc l, hom_zero (hι_hom n)]

private lemma int_sub_mul_lt_zero {a s : Int} {r : Nat}
    (hs : 0 ≤ s) (hr : 1 ≤ r) (has : a < s) :
    a - (r : Int) * s < 0 := by
  have hr1 : (1 : Int) ≤ (r : Int) := Int.ofNat_le.mpr hr
  have hrs : s ≤ (r : Int) * s := by
    have h := Int.mul_le_mul_of_nonneg_right hr1 hs
    rw [Int.one_mul] at h
    exact h
  have hlt : a < (r : Int) * s := Int.lt_of_lt_of_le has hrs
  have hsub := Int.sub_lt_sub_right hlt ((r : Int) * s)
  rwa [Int.sub_self] at hsub

private lemma int_neg_mul_pos_lt_nonneg {d e : Nat} {s : Int}
    (hd : d ≤ 3) (he : 1 ≤ e) (hs : 0 ≤ s) :
    ((d : Int) - 4) * (e : Int) < s := by
  have hd3 : (d : Int) ≤ 3 := Int.ofNat_le.mpr hd
  have hd4 : (d : Int) - 4 ≤ -1 := by
    have h := Int.sub_le_sub_right hd3 4
    exact h
  have he0 : (0 : Int) ≤ (e : Int) := Int.natCast_nonneg e
  have he1 : (1 : Int) ≤ (e : Int) := Int.ofNat_le.mpr he
  have hmul : ((d : Int) - 4) * (e : Int) ≤ (-1 : Int) * (e : Int) :=
    Int.mul_le_mul_of_nonneg_right hd4 he0
  have hneg : (-1 : Int) * (e : Int) ≤ -1 := by
    rw [Int.neg_mul, Int.one_mul]
    exact Int.neg_le_neg he1
  have hlt0 : ((d : Int) - 4) * (e : Int) < 0 :=
    Int.lt_of_le_of_lt (Int.le_trans hmul hneg) (by decide)
  exact Int.lt_of_lt_of_le hlt0 hs

private lemma main_proof :
    ∀ (H1Cred H1C Ext2 H2Cred H2C H0Fw k : Type)
      [AddCommGroup H1Cred] [AddCommGroup H1C] [AddCommGroup Ext2]
      [AddCommGroup H2Cred] [AddCommGroup H2C] [AddCommGroup H0Fw] [AddCommGroup k]
      (u1 : H1Cred → H1C) (δ1 : H1C → Ext2) (j2 : Ext2 → H2Cred) (u2 : H2Cred → H2C)
      (pair : Ext2 → H0Fw → k),
      IsExtLES u1 δ1 j2 u2 →
      IsNonDegeneratePairing pair →
      ((IsSubsingletonGroup Ext2 ↔
          (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
          (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2)) ∧
       (IsSubsingletonGroup Ext2 → IsGroupIso u2)) ∧
      ((IsSubsingletonGroup Ext2 ↔ IsSubsingletonGroup H0Fw) ∧
       (IsSubsingletonGroup H0Fw ↔
          (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
          (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2))) ∧
      (∀ (m : Nat) (G L : Nat → Type)
          [∀ r, AddCommGroup (G r)] [∀ r, AddCommGroup (L r)]
          (ι : ∀ r, L (r + 1) → G (r + 1)) (π : ∀ r, G (r + 1) → G r)
          (iso : G (m - 1) → H0Fw),
          2 ≤ m →
          IsMultiplicityFiltration G L ι π →
          IsGroupIso iso →
          ((∀ r : Nat, 1 ≤ r → r ≤ m - 1 → IsSubsingletonGroup (L r)) →
            IsSubsingletonGroup Ext2) ∧
          ((∃ x : L (m - 1), x ≠ 0) → ¬ IsSubsingletonGroup Ext2) ∧
          (∀ (d e : Nat) (s : Int),
            1 ≤ e →
            0 ≤ s →
            (∀ r : Nat, 1 ≤ r → ((d : Int) - 4) * (e : Int) - (r : Int) * s < 0 →
              IsSubsingletonGroup (L r)) →
            (((d : Int) - 4) * (e : Int) < s → IsSubsingletonGroup Ext2) ∧
            (d ≤ 3 → IsSubsingletonGroup Ext2) ∧
            (d = 4 → 1 ≤ s → IsSubsingletonGroup Ext2))) := by
  intro H1Cred H1C Ext2 H2Cred H2C H0Fw k _ _ _ _ _ _ _ u1 δ1 j2 u2 pair hLES hPair
  rcases hLES with ⟨_, hδ1_hom, hj2_hom, hu2_hom, hex1, hex2, hex3, hu2_surj⟩
  rcases hPair with ⟨hpairL, hpairR, hnondegL, hnondegR⟩
  -- Part 1: Exact cohomological criterion.
  have hPart1_iff :
      IsSubsingletonGroup Ext2 ↔
        (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
        (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2) := by
    constructor
    · intro hExt0
      refine ⟨?_, ?_⟩
      · intro y
        exact (hex1 y).mp (hExt0 (δ1 y))
      · apply inj_of_ker_zero hu2_hom
        intro x hx
        rcases (hex3 x).mp hx with ⟨e, rfl⟩
        rw [hExt0 e, hom_zero hj2_hom]
    · rintro ⟨hu1_surj, hu2_inj⟩ e
      have hje0 : j2 e = 0 := by
        apply hu2_inj (j2 e) 0
        rw [hom_zero hu2_hom]
        exact (hex3 (j2 e)).mpr ⟨e, rfl⟩
      rcases (hex2 e).mp hje0 with ⟨y, rfl⟩
      exact (hex1 y).mpr (hu1_surj y)
  have hPart1_iso : IsSubsingletonGroup Ext2 → IsGroupIso u2 := fun hExt0 =>
    ⟨hu2_hom, (hPart1_iff.mp hExt0).2, hu2_surj⟩
  -- Part 2: Serre duality equivalence.
  have hPart2_iff : IsSubsingletonGroup Ext2 ↔ IsSubsingletonGroup H0Fw := by
    constructor
    · intro hExt0 b
      apply hnondegR b
      intro a
      rw [hExt0 a]
      exact hom_zero (f := fun x => pair x b) (fun a1 a2 => hpairL a1 a2 b)
    · intro hH0 a
      apply hnondegL a
      intro b
      rw [hH0 b]
      exact hom_zero (f := fun y => pair a y) (fun b1 b2 => hpairR a b1 b2)
  have hPart2_comb :
      IsSubsingletonGroup H0Fw ↔
        (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
        (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2) :=
    Iff.trans hPart2_iff.symm hPart1_iff
  -- Parts 3 & 4: Multiplicity filtration, sharp obstruction, and degree criterion.
  refine ⟨⟨hPart1_iff, hPart1_iso⟩, ⟨hPart2_iff, hPart2_comb⟩, ?_⟩
  intro m G L _ _ ι π iso hm hFilt hiso
  rcases hiso with ⟨hiso_hom, hiso_inj, hiso_surj⟩
  have hVanishFromL :
      (∀ r : Nat, 1 ≤ r → r ≤ m - 1 → IsSubsingletonGroup (L r)) →
      IsSubsingletonGroup Ext2 := by
    intro hL
    have hGm : IsSubsingletonGroup (G (m - 1)) := filtration_vanish hFilt (m - 1) hL
    apply hPart2_iff.mpr
    intro b
    rcases hiso_surj b with ⟨g, rfl⟩
    rw [hGm g, hom_zero hiso_hom]
  have hObstruct : (∃ x : L (m - 1), x ≠ 0) → ¬ IsSubsingletonGroup Ext2 := by
    rintro ⟨x, hx⟩ hExt0
    have hH0 : IsSubsingletonGroup H0Fw := hPart2_iff.mp hExt0
    have hm1 : (m - 2) + 1 = m - 1 := by
      cases m with
      | zero => exact absurd hm (by decide)
      | succ m' =>
        cases m' with
        | zero => exact absurd hm (by decide)
        | succ m'' => rfl
    have hGm0 : IsSubsingletonGroup (G (m - 1)) := by
      intro g
      apply hiso_inj g 0
      rw [hom_zero hiso_hom, hH0 (iso g)]
    have hx' : ∃ y : L ((m - 2) + 1), y ≠ 0 := by
      rw [hm1]
      exact ⟨x, hx⟩
    rcases hx' with ⟨y, hy⟩
    have hGm0' : IsSubsingletonGroup (G ((m - 2) + 1)) := by
      rw [hm1]
      exact hGm0
    have hy0 : y = 0 := by
      apply hFilt.2.2.2.1 (m - 2) y 0
      rw [hom_zero (hFilt.2.1 (m - 2)), hGm0' (ι (m - 2) y)]
    exact hy hy0
  refine ⟨hVanishFromL, hObstruct, ?_⟩
  intro d e s he hs hDegVan
  have hMainDeg : ((d : Int) - 4) * (e : Int) < s → IsSubsingletonGroup Ext2 := by
    intro hlt
    apply hVanishFromL
    intro r hr _
    exact hDegVan r hr (int_sub_mul_lt_zero hs hr hlt)
  refine ⟨hMainDeg, ?_, ?_⟩
  · intro hd3
    exact hMainDeg (int_neg_mul_pos_lt_nonneg hd3 he hs)
  · intro hd4 hs1
    apply hMainDeg
    rw [hd4]
    have h0 : (((4 : Nat) : Int) - 4) * (e : Int) = 0 := by
      change ((4 : Int) - 4) * (e : Int) = 0
      rw [Int.sub_self, Int.zero_mul]
    rw [h0]
    exact Int.lt_of_lt_of_le (by decide) hs1

end OMA.P_mo_110402

theorem OMA.solution : type_of% @OMA.S_mo_110402.main :=
  OMA.P_mo_110402.main_proof
