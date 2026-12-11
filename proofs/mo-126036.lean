import OMAStatements.S_mo_126036

/-!
# Proof of Trivializing Principal Bundles on a Curve over a Finite Field (mo-126036)

Complete formal proof of all four parts of `OMA.S_mo_126036.main`:
1. Additive Hilbert 90 + non-abelian `H^1` dévissage for smooth connected unipotent groups.
2. Multiplicative Hilbert 90 + cohomological descent for central extensions (`PGL_n` and
   split reductive groups).
3. Constructive root-datum `z`-extension theorem: every root datum `Ψ` admits a central
   extension `Ψ'` by a split torus of rank `m` with torsion-free `X̃_* / Q̃^∨`.
4. Non-split norm-1 torus obstruction: `t ∈ k(t)^×` is `σ`-invariant yet not a norm from
   `F(t)^×` by vanishing-order parity at `t = 0`.
-/

namespace OMA.P_mo_126036

open OMA.S_mo_126036

-- ============================================================================
-- Section 1: List Summation & Left-Translation Invariance on Finite Groups
-- ============================================================================

private theorem listSum_add {α L : Type} [Field L] (l : List α) (f g : α → L) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih]
    rw [add_assoc, add_left_comm (g a) (listSum (l.map f)), ← add_assoc, ← add_assoc]

private theorem listSum_neg {α L : Type} [Field L] (l : List α) (f : α → L) :
    listSum (l.map (fun x => -f x)) = -listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih, neg_add]

private theorem listSum_mul_left {α L : Type} [Field L] (l : List α) (c : L) (f : α → L) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih, mul_add]

private theorem listSum_act {Γ L : Type} [Field L] {gΓ : FiniteGroup Γ}
    (F : GaloisFieldAction Γ L gΓ) (σ : Γ) (l : List Γ) (f : Γ → L) :
    F.act σ (listSum (l.map f)) = listSum (l.map (fun x => F.act σ (f x))) := by
  induction l with
  | nil => exact F.act_zero σ
  | cons a l ih =>
    simp only [List.map_cons, listSum, F.act_add, ih]

private theorem fieldAct_neg {Γ L : Type} [Field L] {gΓ : FiniteGroup Γ}
    (F : GaloisFieldAction Γ L gΓ) (σ : Γ) (x : L) :
    F.act σ (-x) = -F.act σ x := by
  have h : F.act σ (-x) + F.act σ x = 0 := by
    rw [← F.act_add, neg_add_cancel, F.act_zero]
  exact eq_neg_of_add_eq_zero_left h

private theorem listSum_erase {α L : Type} [DecidableEq α] [Field L]
    (l : List α) (a : α) (ha : a ∈ l) (f : α → L) :
    listSum (l.map f) = f a + listSum ((l.erase a).map f) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head, listSum]
    · have hne : (b == a) = false := beq_false_of_ne hba
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hba
        · exact hmem
      have her : (b :: l).erase a = b :: l.erase a := by
        simp [hne]
      rw [her, List.map_cons, List.map_cons, listSum, listSum, ih ha', add_left_comm]

private theorem mem_erase_of_nodup {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {a x : α} :
    x ∈ l.erase a ↔ x ∈ l ∧ x ≠ a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hb_not_mem, hnd_l⟩
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hx
        refine ⟨Or.inr hx, ?_⟩
        intro hxb
        subst hxb
        exact hb_not_mem hx
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
    · have hne : (b == a) = false := beq_false_of_ne hba
      have her : (b :: l).erase a = b :: l.erase a := by
        simp [hne]
      rw [her, List.mem_cons, List.mem_cons, ih hnd_l]
      constructor
      · rintro (rfl | ⟨hx, hxa⟩)
        · exact ⟨Or.inl rfl, hba⟩
        · exact ⟨Or.inr hx, hxa⟩
      · rintro ⟨rfl | hx, hxa⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxa⟩

private theorem nodup_erase {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (a : α) :
    (l.erase a).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hb_not_mem, hnd_l⟩
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head, hnd_l]
    · have hne : (b == a) = false := beq_false_of_ne hba
      have her : (b :: l).erase a = b :: l.erase a := by
        simp [hne]
      rw [her, List.nodup_cons]
      refine ⟨?_, ih hnd_l⟩
      intro hb
      exact hb_not_mem ((mem_erase_of_nodup hnd_l).mp hb).1

private theorem listSum_perm_nodup {α L : Type} [DecidableEq α] [Field L]
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → L) :
    listSum (l1.map f) = listSum (l2.map f) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b l2' =>
      have hb : b ∈ ([] : List α) := (heq b).mpr (List.mem_cons_self ..)
      cases hb
  | cons a l1' ih =>
    rw [List.nodup_cons] at h1
    rcases h1 with ⟨ha_not, hnd1⟩
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    rw [listSum_erase l2 a ha2 f]
    simp only [List.map_cons, listSum]
    congr 1
    apply ih (l2.erase a) hnd1 (nodup_erase h2 a)
    intro x
    rw [mem_erase_of_nodup h2, ← heq x, List.mem_cons]
    constructor
    · intro hx
      refine ⟨Or.inr hx, ?_⟩
      intro hxa
      subst hxa
      exact ha_not hx
    · rintro ⟨rfl | hx, hne⟩
      · exact absurd rfl hne
      · exact hx

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha, hnd_l⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd_l⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b a hfb
    subst hab
    exact ha hb

private theorem listSum_mul_shift {Γ L : Type} [DecidableEq Γ] [Field L]
    (gΓ : FiniteGroup Γ) (σ : Γ) (f : Γ → L) :
    listSum (gΓ.elems.map (fun τ => f (gΓ.mul σ τ))) = listSum (gΓ.elems.map f) := by
  have hmap : gΓ.elems.map (fun τ => f (gΓ.mul σ τ)) = (gΓ.elems.map (gΓ.mul σ)).map f := by
    rw [List.map_map]
    rfl
  rw [hmap]
  apply listSum_perm_nodup (gΓ.elems.map (gΓ.mul σ)) gΓ.elems
  · apply nodup_map_inj _ gΓ.nodup_elems
    intro x y hxy
    have h1 := congrArg (gΓ.mul (gΓ.inv σ)) hxy
    rw [← gΓ.mul_assoc, ← gΓ.mul_assoc, gΓ.inv_mul_cancel, gΓ.one_mul, gΓ.one_mul] at h1
    exact h1
  · exact gΓ.nodup_elems
  · intro x
    constructor
    · intro _
      exact gΓ.mem_elems x
    · intro _
      rw [List.mem_map]
      refine ⟨gΓ.mul (gΓ.inv σ) x, gΓ.mem_elems _, ?_⟩
      rw [← gΓ.mul_assoc, gΓ.mul_inv_cancel, gΓ.one_mul]

-- ============================================================================
-- Section 2: Part 1 — Additive Hilbert 90 & Unipotent Dévissage
-- ============================================================================

private theorem additive_hilbert90 {Γ L : Type} [DecidableEq Γ] [Field L]
    (gΓ : FiniteGroup Γ) (F : GaloisFieldAction Γ L gΓ)
    (hθ : ∃ θ : L, listSum (gΓ.elems.map (fun τ => F.act τ θ)) = 1) :
    TrivialH1 (addGalAction F) := by
  rcases hθ with ⟨θ, htr⟩
  intro c hc
  let b : L := -listSum (gΓ.elems.map (fun τ => c τ * F.act τ θ))
  refine ⟨b, ?_⟩
  intro σ
  have hact_b : F.act σ b = b + c σ := by
    show F.act σ (-listSum (gΓ.elems.map (fun τ => c τ * F.act τ θ))) =
      -listSum (gΓ.elems.map (fun τ => c τ * F.act τ θ)) + c σ
    rw [fieldAct_neg, listSum_act]
    have hterm : ∀ τ : Γ, F.act σ (c τ * F.act τ θ) =
        c (gΓ.mul σ τ) * F.act (gΓ.mul σ τ) θ + -(c σ * F.act (gΓ.mul σ τ) θ) := by
      intro τ
      rw [F.act_mul, ← F.act_mul_group]
      have hcoc : c (gΓ.mul σ τ) = c σ + F.act σ (c τ) := hc σ τ
      have hsub : F.act σ (c τ) = c (gΓ.mul σ τ) + -c σ := by
        rw [hcoc, add_comm (c σ), add_assoc, add_neg_cancel, add_zero]
      rw [hsub, add_mul, neg_mul]
    have hmap_eq : gΓ.elems.map (fun τ => F.act σ (c τ * F.act τ θ)) =
        gΓ.elems.map (fun τ => c (gΓ.mul σ τ) * F.act (gΓ.mul σ τ) θ +
          -(c σ * F.act (gΓ.mul σ τ) θ)) := by
      congr 1
      funext τ
      exact hterm τ
    rw [hmap_eq, listSum_add, listSum_neg,
      listSum_mul_shift gΓ σ (fun τ => c τ * F.act τ θ),
      listSum_mul_left, listSum_mul_shift gΓ σ (fun τ => F.act τ θ), htr, mul_one,
      neg_add, neg_neg]
  show c σ = -b + F.act σ b
  rw [hact_b, ← add_assoc, neg_add_cancel, zero_add]

private theorem galAct_inv {Γ G : Type} {gΓ : FiniteGroup Γ} (A : GalAction Γ G gΓ)
    (σ : Γ) (x : G) : A.act σ (A.inv x) = A.inv (A.act σ x) := by
  have h1 : A.mul (A.act σ (A.inv x)) (A.act σ x) = A.one := by
    rw [← A.act_mul_elem, A.inv_mul_cancel, A.act_one_elem]
  have h2 := congrArg (fun y => A.mul y (A.inv (A.act σ x))) h1
  simp only [A.mul_assoc, A.mul_inv_cancel, A.mul_one, A.one_mul] at h2
  exact h2

private theorem gal_mul_inv_rev {Γ G : Type} {gΓ : FiniteGroup Γ} (A : GalAction Γ G gΓ)
    (x y : G) : A.inv (A.mul x y) = A.mul (A.inv y) (A.inv x) := by
  have h1 : A.mul (A.mul x y) (A.mul (A.inv y) (A.inv x)) = A.one := by
    rw [A.mul_assoc, ← A.mul_assoc y (A.inv y), A.mul_inv_cancel, A.one_mul, A.mul_inv_cancel]
  have h2 := congrArg (fun z => A.mul (A.inv (A.mul x y)) z) h1
  rw [← A.mul_assoc (A.inv (A.mul x y)) (A.mul x y), A.inv_mul_cancel, A.one_mul, A.mul_one] at h2
  exact h2.symm

private theorem h1_devissage {Γ N E Q : Type} {gΓ : FiniteGroup Γ}
    {AN : GalAction Γ N gΓ} {AE : GalAction Γ E gΓ} {AQ : GalAction Γ Q gΓ}
    (ses : GalSES AN AE AQ) (hN : TrivialH1 AN) (hQ : TrivialH1 AQ) :
    TrivialH1 AE := by
  intro c hc
  let cQ : Γ → Q := fun σ => ses.proj (c σ)
  have hcQ : IsOneCocycle AQ cQ := by
    intro σ τ
    show ses.proj (c (gΓ.mul σ τ)) = AQ.mul (ses.proj (c σ)) (AQ.act σ (ses.proj (c τ)))
    rw [hc σ τ, ses.proj_mul, ses.proj_act]
  obtain ⟨q, hq⟩ := hQ cQ hcQ
  obtain ⟨e, he⟩ := ses.proj_surj q
  let c' : Γ → E := fun σ => AE.mul (AE.mul e (c σ)) (AE.inv (AE.act σ e))
  have hc'_coc : IsOneCocycle AE c' := by
    intro σ τ
    show AE.mul (AE.mul e (c (gΓ.mul σ τ))) (AE.inv (AE.act (gΓ.mul σ τ) e)) =
      AE.mul (AE.mul (AE.mul e (c σ)) (AE.inv (AE.act σ e)))
        (AE.act σ (AE.mul (AE.mul e (c τ)) (AE.inv (AE.act τ e))))
    rw [hc σ τ, AE.act_mul_elem, AE.act_mul_elem, galAct_inv AE, ← AE.act_mul_group]
    rw [AE.mul_assoc (AE.mul e (c σ)) (AE.inv (AE.act σ e)),
      ← AE.mul_assoc (AE.inv (AE.act σ e)) (AE.mul (AE.act σ e) (AE.act σ (c τ))),
      ← AE.mul_assoc (AE.inv (AE.act σ e)) (AE.act σ e),
      AE.inv_mul_cancel, AE.one_mul,
      ← AE.mul_assoc (AE.mul e (c σ)) (AE.act σ (c τ)),
      AE.mul_assoc e (c σ) (AE.act σ (c τ))]
  have hproj_inv : ∀ x : E, ses.proj (AE.inv x) = AQ.inv (ses.proj x) := by
    intro x
    have h1 : AQ.mul (ses.proj (AE.inv x)) (ses.proj x) = AQ.one := by
      rw [← ses.proj_mul, AE.inv_mul_cancel]
      have h := ses.proj_mul AE.one AE.one
      rw [AE.one_mul] at h
      have h' := congrArg (fun z => AQ.mul (AQ.inv (ses.proj AE.one)) z) h
      rw [← AQ.mul_assoc, AQ.inv_mul_cancel, AQ.one_mul] at h'
      exact h'.symm
    have h2 := congrArg (fun z => AQ.mul z (AQ.inv (ses.proj x))) h1
    simp only [AQ.mul_assoc, AQ.mul_inv_cancel, AQ.mul_one, AQ.one_mul] at h2
    exact h2
  have hc'_ker : ∀ σ : Γ, ∃ n : N, ses.incl n = c' σ := by
    intro σ
    rw [← ses.exact (c' σ)]
    show ses.proj (AE.mul (AE.mul e (c σ)) (AE.inv (AE.act σ e))) = AQ.one
    rw [ses.proj_mul, ses.proj_mul, hproj_inv, ses.proj_act, he]
    have hqσ : ses.proj (c σ) = AQ.mul (AQ.inv q) (AQ.act σ q) := hq σ
    rw [hqσ, ← AQ.mul_assoc q (AQ.inv q), AQ.mul_inv_cancel, AQ.one_mul, AQ.mul_inv_cancel]
  let cN : Γ → N := fun σ => Classical.choose (hc'_ker σ)
  have hcN : ∀ σ : Γ, ses.incl (cN σ) = c' σ := fun σ => Classical.choose_spec (hc'_ker σ)
  have hcN_coc : IsOneCocycle AN cN := by
    intro σ τ
    apply ses.incl_inj
    rw [hcN (gΓ.mul σ τ), hc'_coc σ τ, ses.incl_mul, ses.incl_act, hcN σ, hcN τ]
  obtain ⟨n0, hn0⟩ := hN cN hcN_coc
  have hincl_inv : ∀ n : N, ses.incl (AN.inv n) = AE.inv (ses.incl n) := by
    intro n
    have h1 : AE.mul (ses.incl (AN.inv n)) (ses.incl n) = AE.one := by
      rw [← ses.incl_mul, AN.inv_mul_cancel]
      have h := ses.incl_mul AN.one AN.one
      rw [AN.one_mul] at h
      have h' := congrArg (fun z => AE.mul (AE.inv (ses.incl AN.one)) z) h
      rw [← AE.mul_assoc, AE.inv_mul_cancel, AE.one_mul] at h'
      exact h'.symm
    have h2 := congrArg (fun z => AE.mul z (AE.inv (ses.incl n))) h1
    simp only [AE.mul_assoc, AE.mul_inv_cancel, AE.mul_one, AE.one_mul] at h2
    exact h2
  refine ⟨AE.mul (ses.incl n0) e, ?_⟩
  intro σ
  have h1 : c' σ = AE.mul (AE.inv (ses.incl n0)) (AE.act σ (ses.incl n0)) := by
    rw [← hcN σ, hn0 σ, ses.incl_mul, hincl_inv, ses.incl_act]
  have h2 : AE.mul (AE.inv e) (AE.mul (c' σ) (AE.act σ e)) = c σ := by
    show AE.mul (AE.inv e) (AE.mul (AE.mul (AE.mul e (c σ)) (AE.inv (AE.act σ e))) (AE.act σ e)) = c σ
    rw [AE.mul_assoc (AE.mul e (c σ)), AE.inv_mul_cancel, AE.mul_one,
      ← AE.mul_assoc, AE.inv_mul_cancel, AE.one_mul]
  rw [gal_mul_inv_rev AE, AE.act_mul_elem, AE.mul_assoc, ← AE.mul_assoc (AE.inv (ses.incl n0)),
    ← h1, h2]

private theorem part1 (Γ L : Type) [DecidableEq Γ] [Field L]
    (gΓ : FiniteGroup Γ) (F : GaloisFieldAction Γ L gΓ)
    (hθ : ∃ θ : L, listSum (gΓ.elems.map (fun τ => F.act τ θ)) = 1) :
    TrivialH1 (addGalAction F) ∧
    (∀ (N E Q : Type) (AN : GalAction Γ N gΓ) (AE : GalAction Γ E gΓ) (AQ : GalAction Γ Q gΓ),
      GalSES AN AE AQ → TrivialH1 AN → TrivialH1 AQ → TrivialH1 AE) ∧
    (∀ (U : Type) (AU : GalAction Γ U gΓ), UnipotentFiltered L F AU → TrivialH1 AU) := by
  have hadd := additive_hilbert90 gΓ F hθ
  refine ⟨hadd, fun _ _ _ _ _ _ ses hN hQ => h1_devissage ses hN hQ, ?_⟩
  intro U AU hfilt
  induction hfilt with
  | base AU htriv =>
    intro c _
    refine ⟨AU.one, ?_⟩
    intro σ
    rw [htriv (c σ), AU.act_one_elem, AU.mul_one]
    have hinv : AU.inv AU.one = AU.one := by
      have h := AU.mul_inv_cancel AU.one
      rw [AU.one_mul] at h
      exact h
    rw [hinv]
  | step ses _ ih =>
    exact h1_devissage ses ih hadd

-- ============================================================================
-- Section 3: Part 2 — Multiplicative Hilbert 90 & Central Extension Descent
-- ============================================================================

private theorem part2 :
    (∀ (Γ L : Type) [DecidableEq Γ] [Field L] (gΓ : FiniteGroup Γ) (F : GaloisFieldAction Γ L gΓ)
      (c : Γ → { x : L // x ≠ 0 }),
      IsOneCocycle (unitGalAction F) c →
      (∃ θ : L, listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ)) ≠ 0) →
      IsOneCoboundary (unitGalAction F) c) ∧
    (∀ (D : CentralExtensionDiagram),
      (∀ z : D.H2XT, z = D.e2XT) →
      (∀ w : D.H1KtG, w = D.eKtG) →
      (∀ x : D.H1XG, ∃ y : D.H1XtG, D.piX y = x) ∧
      (∀ x : D.H1XG, D.resG x = D.eKG)) := by
  constructor
  · intro Γ L _ _ gΓ F c hc ⟨θ, hb_ne⟩
    let bval : L := listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ))
    have hact_b : ∀ σ : Γ, F.act σ bval = (c σ).1⁻¹ * bval := by
      intro σ
      show F.act σ (listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ))) =
        (c σ).1⁻¹ * listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ))
      rw [listSum_act]
      have hterm : ∀ τ : Γ, F.act σ ((c τ).1 * F.act τ θ) =
          (c σ).1⁻¹ * ((c (gΓ.mul σ τ)).1 * F.act (gΓ.mul σ τ) θ) := by
        intro τ
        rw [F.act_mul, ← F.act_mul_group]
        have hcoc : (c (gΓ.mul σ τ)).1 = (c σ).1 * F.act σ (c τ).1 :=
          congrArg Subtype.val (hc σ τ)
        rw [hcoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (c σ).2, one_mul]
      have hmap_eq : gΓ.elems.map (fun τ => F.act σ ((c τ).1 * F.act τ θ)) =
          gΓ.elems.map (fun τ => (c σ).1⁻¹ * ((c (gΓ.mul σ τ)).1 * F.act (gΓ.mul σ τ) θ)) := by
        congr 1
        funext τ
        exact hterm τ
      rw [hmap_eq, listSum_mul_left, listSum_mul_shift gΓ σ (fun τ => (c τ).1 * F.act τ θ)]
    refine ⟨⟨bval⁻¹, inv_ne_zero hb_ne⟩, ?_⟩
    intro σ
    apply Subtype.ext
    show (c σ).1 = (bval⁻¹)⁻¹ * F.act σ bval⁻¹
    have hact_inv : F.act σ bval⁻¹ = (F.act σ bval)⁻¹ := by
      have h1 : F.act σ bval⁻¹ * F.act σ bval = 1 := by
        rw [← F.act_mul, inv_mul_cancel₀ hb_ne, F.act_one_elem]
      exact eq_inv_of_mul_eq_one_left h1
    rw [inv_inv, hact_inv, hact_b σ, mul_inv, inv_inv, mul_comm (c σ).1 bval⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]
  · intro D h2 hk
    have hsurj : ∀ x : D.H1XG, ∃ y : D.H1XtG, D.piX y = x := fun x => D.exactX x (h2 (D.deltaX x))
    refine ⟨hsurj, ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    rw [D.comm y, hk (D.restG y), D.piK_base]

-- ============================================================================
-- Section 4: Part 3 — Constructive Root-Datum z-Extension Theorem
-- ============================================================================

private theorem vecDot_zero_right : ∀ {r : Nat} (u : Fin r → Int),
    vecDot u (fun _ => 0) = 0
  | 0, _ => rfl
  | _ + 1, u => by
    simp only [vecDot, Int.mul_zero, Int.zero_add]
    exact vecDot_zero_right (fun i => u i.succ)

private theorem vecDot_snoc : ∀ {n : Nat} (u v : Fin (n + 1) → Int),
    vecDot u v = vecDot (fun i : Fin n => u i.castSucc) (fun i : Fin n => v i.castSucc) +
      u (Fin.last n) * v (Fin.last n)
  | 0, u, v => by
    simp only [vecDot, Int.add_zero, Int.zero_add]
    rfl
  | n + 1, u, v => by
    change u 0 * v 0 + vecDot (fun i => u i.succ) (fun i => v i.succ) =
      (u (0 : Fin (n + 1)).castSucc * v (0 : Fin (n + 1)).castSucc +
        vecDot (fun i : Fin n => u i.succ.castSucc) (fun i : Fin n => v i.succ.castSucc)) +
      u (Fin.last (n + 1)) * v (Fin.last (n + 1))
    rw [vecDot_snoc (fun i => u i.succ) (fun i => v i.succ), Int.add_assoc]
    rfl

private theorem vecDot_split : ∀ {r m : Nat} (u v : Fin (r + m) → Int),
    (∀ j : Fin (r + m), r ≤ j.1 → u j = 0) →
    vecDot u v =
      vecDot (fun j : Fin r => u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right r m)⟩)
             (fun j : Fin r => v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right r m)⟩)
  | _, 0, _, _, _ => rfl
  | r, m + 1, u, v, hu => by
    rw [vecDot_snoc u v]
    have hlast : u (Fin.last (r.add m)) = 0 := hu (Fin.last (r.add m)) (by simp [Fin.last])
    rw [hlast, Int.zero_mul, Int.add_zero]
    exact vecDot_split (fun i => u i.castSucc) (fun i => v i.castSucc)
      (fun j hj => hu j.castSucc hj)

private theorem linComb_zero_right : ∀ {m : Nat} (c : Fin m → Int),
    linComb c (fun _ => 0) = 0
  | 0, _ => rfl
  | _ + 1, c => by
    simp only [linComb, Int.mul_zero, Int.zero_add]
    exact linComb_zero_right (fun i => c i.succ)

private theorem linComb_mul_left : ∀ {m : Nat} (k : Int) (c a : Fin m → Int),
    linComb (fun i => k * c i) a = k * linComb c a
  | 0, _, _, _ => by simp [linComb]
  | _ + 1, k, c, a => by
    simp only [linComb, linComb_mul_left, Int.mul_add, Int.mul_assoc]

private theorem linComb_delta : ∀ {m : Nat} (c : Fin m → Int) (i0 : Fin m),
    linComb c (fun i => if i0.1 = i.1 then 1 else 0) = c i0
  | 0, _, i0 => Fin.elim0 i0
  | m + 1, c, i0 => by
    cases i0 using Fin.cases with
    | zero =>
      change c 0 * (if (0 : Fin (m + 1)).1 = (0 : Fin (m + 1)).1 then 1 else 0) +
        linComb (fun i => c i.succ) (fun i => if (0 : Fin (m + 1)).1 = i.succ.1 then 1 else 0) = c 0
      have hfun : (fun i : Fin m => if (0 : Fin (m + 1)).1 = i.succ.1 then (1 : Int) else 0) = fun _ => 0 := by
        funext i
        simp
      rw [hfun, linComb_zero_right, Int.add_zero, if_pos rfl, Int.mul_one]
    | succ i0' =>
      have h0 : ¬ (i0'.succ.1 = (0 : Fin (m + 1)).1) := by simp
      simp only [linComb, h0, ↓reduceIte, Int.mul_zero, Int.zero_add]
      have hfun : (fun i : Fin m => if i0'.succ.1 = i.succ.1 then (1 : Int) else 0) =
          (fun i : Fin m => if i0'.1 = i.1 then (1 : Int) else 0) := by
        funext i
        simp [Fin.val_succ]
      rw [hfun]
      exact linComb_delta (fun i => c i.succ) i0'

private theorem part3 (r m : Nat) (Ψ : RootDatum r m) :
    ∃ (Ψ' : RootDatum (r + m) m)
      (π : (Fin (r + m) → Int) → (Fin r → Int))
      (ι : (Fin m → Int) → (Fin (r + m) → Int)),
      (∀ v : Fin r → Int, ∃ w : Fin (r + m) → Int, π w = v) ∧
      (∀ t1 t2 : Fin m → Int, ι t1 = ι t2 → t1 = t2) ∧
      (∀ w : Fin (r + m) → Int, (∀ j : Fin r, π w j = 0) ↔ ∃ t : Fin m → Int, ι t = w) ∧
      (∀ i : Fin m, π (Ψ'.coroots i) = Ψ.coroots i) ∧
      (∀ (i : Fin m) (t : Fin m → Int), vecDot (Ψ'.roots i) (ι t) = 0) ∧
      (∀ i j : Fin m, vecDot (Ψ'.roots i) (Ψ'.coroots j) = vecDot (Ψ.roots i) (Ψ.coroots j)) ∧
      IsSimplyConnectedCoroots Ψ'.coroots := by
  let roots' : Fin m → (Fin (r + m) → Int) :=
    fun i j => if h : j.1 < r then Ψ.roots i ⟨j.1, h⟩ else 0
  let coroots' : Fin m → (Fin (r + m) → Int) :=
    fun i j => if h : j.1 < r then Ψ.coroots i ⟨j.1, h⟩ else if j.1 - r = i.1 then 1 else 0
  have hpair : ∀ i j : Fin m, vecDot (roots' i) (coroots' j) = vecDot (Ψ.roots i) (Ψ.coroots j) := by
    intro i j
    rw [vecDot_split (roots' i) (coroots' j)]
    · congr 1
      · funext k; simp [roots', k.2]
      · funext k; simp [coroots', k.2]
    · intro k hk
      simp [roots', Nat.not_lt_of_le hk]
  let Ψ' : RootDatum (r + m) m :=
    { roots := roots'
      coroots := coroots'
      cartan_two := fun i => (hpair i i).trans (Ψ.cartan_two i) }
  let π : (Fin (r + m) → Int) → (Fin r → Int) :=
    fun w j => w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right r m)⟩
  let ι : (Fin m → Int) → (Fin (r + m) → Int) :=
    fun t j => if h : j.1 < r then 0 else t ⟨j.1 - r, by omega⟩
  refine ⟨Ψ', π, ι, ?_, ?_, ?_, ?_, ?_, hpair, ?_⟩
  · intro v
    refine ⟨fun j => if h : j.1 < r then v ⟨j.1, h⟩ else 0, ?_⟩
    funext j
    simp [π, j.2]
  · intro t1 t2 hEq
    funext i
    have hval := congrFun hEq ⟨r + i.1, by omega⟩
    have hnotlt : ¬ (r + i.1 < r) := by omega
    simp only [ι, dif_neg hnotlt] at hval
    have hidx : (⟨r + i.1 - r, by omega⟩ : Fin m) = i := by
      apply Fin.ext
      simp
    rw [hidx] at hval
    exact hval
  · intro w
    constructor
    · intro hker
      refine ⟨fun i => w ⟨r + i.1, by omega⟩, ?_⟩
      funext j
      by_cases hlt : j.1 < r
      · simp only [ι, dif_pos hlt]
        exact (hker ⟨j.1, hlt⟩).symm
      · simp only [ι, dif_neg hlt]
        congr 1
        apply Fin.ext
        simp only
        omega
    · rintro ⟨t, rfl⟩ j
      simp [π, ι, j.2]
  · intro i
    funext j
    simp [π, Ψ', coroots', j.2]
  · intro i t
    rw [vecDot_split (Ψ'.roots i) (ι t)]
    · have hzero : (fun j : Fin r => ι t ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right r m)⟩) =
          fun _ => 0 := by
        funext j
        simp [ι, j.2]
      rw [hzero, vecDot_zero_right]
    · intro k hk
      simp [Ψ', roots', Nat.not_lt_of_le hk]
  · intro v k hk ⟨c, hc⟩
    have hc_eq : ∀ i0 : Fin m, c i0 = k * v ⟨r + i0.1, by omega⟩ := by
      intro i0
      have hval := hc ⟨r + i0.1, by omega⟩
      have hnotlt : ¬ (r + i0.1 < r) := by omega
      have hfun : (fun i : Fin m => Ψ'.coroots i ⟨r + i0.1, by omega⟩) =
          (fun i : Fin m => if i0.1 = i.1 then 1 else 0) := by
        funext i
        simp only [Ψ', coroots', dif_neg hnotlt, Nat.add_sub_cancel_left]
      rw [hfun, linComb_delta] at hval
      exact hval.symm
    let c' : Fin m → Int := fun i0 => v ⟨r + i0.1, by omega⟩
    refine ⟨c', ?_⟩
    intro j
    have hj := hc j
    have hcfun : c = fun i => k * c' i := by
      funext i
      exact hc_eq i
    rw [hcfun, linComb_mul_left] at hj
    exact Int.eq_of_mul_eq_mul_left hk hj

-- ============================================================================
-- Section 5: Part 4 — Non-Split Norm-1 Torus Obstruction over k(t)
-- ============================================================================

private theorem polyCoeff_add {F : Type} [Field F] (p q : Poly F) (i : Nat) :
    polyCoeff (polyAdd p q) i = polyCoeff p i + polyCoeff q i := by
  induction p generalizing q i with
  | nil => simp [polyAdd, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b q =>
      cases i with
      | zero => rfl
      | succ i => exact ih q i

private theorem polyCoeff_smul {F : Type} [Field F] (c : F) (p : Poly F) (i : Nat) :
    polyCoeff (polySmul c p) i = c * polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [polySmul, polyCoeff]
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem polyCoeff_map {F : Type} [Field F] (I : FieldInvolution F) (p : Poly F) (i : Nat) :
    polyCoeff (polyMap I.σ p) i = I.σ (polyCoeff p i) := by
  induction p generalizing i with
  | nil => simp [polyMap, polyCoeff, I.map_zero]
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def polyVal0 {F : Type} [Field F] [DecidableEq F] : Poly F → Nat
  | [] => 0
  | a :: p => if a = 0 then polyVal0 p + 1 else 0

private theorem polyVal0_spec {F : Type} [Field F] [DecidableEq F] (p : Poly F)
    (hp : ¬ polyEquiv p []) :
    (∀ i, i < polyVal0 p → polyCoeff p i = 0) ∧ polyCoeff p (polyVal0 p) ≠ 0 := by
  induction p with
  | nil => exact absurd (fun _ => rfl) hp
  | cons a p ih =>
    simp only [polyVal0]
    by_cases ha : a = 0
    · rw [if_pos ha]
      have hp' : ¬ polyEquiv p [] := by
        intro h0
        apply hp
        intro i
        cases i with
        | zero => exact ha
        | succ i => exact h0 i
      obtain ⟨hvan, hne⟩ := ih hp'
      refine ⟨?_, hne⟩
      intro i hi
      cases i with
      | zero => exact ha
      | succ i => exact hvan i (Nat.lt_of_succ_lt_succ hi)
    · rw [if_neg ha]
      exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), ha⟩

private theorem polyVal0_unique {F : Type} [Field F] [DecidableEq F] (p : Poly F) (k : Nat)
    (hvan : ∀ i, i < k → polyCoeff p i = 0) (hne : polyCoeff p k ≠ 0) :
    polyVal0 p = k := by
  have hp : ¬ polyEquiv p [] := fun h0 => hne (h0 k)
  obtain ⟨hvan0, hne0⟩ := polyVal0_spec p hp
  by_cases hlt : polyVal0 p < k
  · exact absurd (hvan (polyVal0 p) hlt) hne0
  · by_cases hgt : k < polyVal0 p
    · exact absurd (hvan0 k hgt) hne
    · omega

private theorem polyCoeff_mul_val0 {F : Type} [Field F] (p q : Poly F) (kp kq : Nat)
    (hp : ∀ i, i < kp → polyCoeff p i = 0)
    (hq : ∀ j, j < kq → polyCoeff q j = 0) :
    (∀ m, m < kp + kq → polyCoeff (polyMul p q) m = 0) ∧
    polyCoeff (polyMul p q) (kp + kq) = polyCoeff p kp * polyCoeff q kq := by
  induction p generalizing kp with
  | nil =>
    exact ⟨fun _ _ => rfl, by simp [polyMul, polyCoeff]⟩
  | cons a p ih =>
    cases kp with
    | zero =>
      constructor
      · intro m hm
        have hmq : m < kq := by omega
        rw [polyMul, polyCoeff_add, polyCoeff_smul, hq m hmq, mul_zero, zero_add]
        cases m with
        | zero => rfl
        | succ m =>
          have h0 : ∀ i, i < 0 → polyCoeff p i = 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
          exact (ih 0 h0).1 m (by omega)
      · rw [Nat.zero_add, polyMul, polyCoeff_add, polyCoeff_smul]
        cases kq with
        | zero => simp [polyCoeff]
        | succ kq =>
          simp only [polyCoeff]
          have h0 : ∀ i, i < 0 → polyCoeff p i = 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
          rw [(ih 0 h0).1 kq (by omega), add_zero]
    | succ kp =>
      have ha : a = 0 := hp 0 (Nat.succ_pos kp)
      have hp' : ∀ i, i < kp → polyCoeff p i = 0 := fun i hi => hp (i + 1) (Nat.succ_lt_succ hi)
      obtain ⟨ih_lt, ih_eq⟩ := ih kp hp'
      constructor
      · intro m hm
        rw [polyMul, polyCoeff_add, polyCoeff_smul, ha, zero_mul, zero_add]
        cases m with
        | zero => rfl
        | succ m => exact ih_lt m (by omega)
      · have hidx : kp + 1 + kq = (kp + kq) + 1 := by omega
        rw [hidx, polyMul, polyCoeff_add, polyCoeff_smul, ha, zero_mul, zero_add]
        exact ih_eq

private theorem polyVal0_mul {F : Type} [Field F] [DecidableEq F] (p q : Poly F)
    (hp : ¬ polyEquiv p []) (hq : ¬ polyEquiv q []) :
    ¬ polyEquiv (polyMul p q) [] ∧ polyVal0 (polyMul p q) = polyVal0 p + polyVal0 q := by
  obtain ⟨hvp, hnp⟩ := polyVal0_spec p hp
  obtain ⟨hvq, hnq⟩ := polyVal0_spec q hq
  obtain ⟨hvm, hnm⟩ := polyCoeff_mul_val0 p q (polyVal0 p) (polyVal0 q) hvp hvq
  have hne : polyCoeff (polyMul p q) (polyVal0 p + polyVal0 q) ≠ 0 := by
    rw [hnm]
    exact mul_ne_zero hnp hnq
  exact ⟨fun h0 => hne (h0 _), polyVal0_unique (polyMul p q) (polyVal0 p + polyVal0 q) hvm hne⟩

private theorem polyVal0_map {F : Type} [Field F] [DecidableEq F] (I : FieldInvolution F)
    (p : Poly F) (hp : ¬ polyEquiv p []) :
    ¬ polyEquiv (polyMap I.σ p) [] ∧ polyVal0 (polyMap I.σ p) = polyVal0 p := by
  obtain ⟨hvp, hnp⟩ := polyVal0_spec p hp
  have hsig_ne : ∀ x : F, x ≠ 0 → I.σ x ≠ 0 := by
    intro x hx h0
    have h1 := congrArg I.σ h0
    rw [I.invol, I.map_zero] at h1
    exact hx h1
  have hv' : ∀ i, i < polyVal0 p → polyCoeff (polyMap I.σ p) i = 0 := by
    intro i hi
    rw [polyCoeff_map, hvp i hi, I.map_zero]
  have hn' : polyCoeff (polyMap I.σ p) (polyVal0 p) ≠ 0 := by
    rw [polyCoeff_map]
    exact hsig_ne _ hnp
  exact ⟨fun h0 => hn' (h0 _), polyVal0_unique (polyMap I.σ p) (polyVal0 p) hv' hn'⟩

private theorem part4 (F : Type) [Field F] [DecidableEq F] (I : FieldInvolution F) :
    IsRatInvariant I ([0, 1], [1]) ∧ ¬ IsRatNorm I ([0, 1], [1]) := by
  constructor
  · show ratEquiv (polyMap I.σ [0, 1], polyMap I.σ [1]) ([0, 1], [1])
    simp only [ratEquiv, polyMap, I.map_zero, I.map_one]
    exact fun _ => rfl
  · rintro ⟨p, q, hp, hq, heq⟩
    have hmap_p := polyVal0_map I p hp
    have hmap_q := polyVal0_map I q hq
    have hnorm_p := polyVal0_mul p (polyMap I.σ p) hp hmap_p.1
    have hnorm_q := polyVal0_mul q (polyMap I.σ q) hq hmap_q.1
    have ht_ne : ¬ polyEquiv ([0, (1 : F)] : Poly F) [] := fun h0 => one_ne_zero (h0 1)
    have h1_ne : ¬ polyEquiv ([(1 : F)] : Poly F) [] := fun h0 => one_ne_zero (h0 0)
    have hlhs := polyVal0_mul [0, 1] (polyMul q (polyMap I.σ q)) ht_ne hnorm_q.1
    have hrhs := polyVal0_mul (polyMul p (polyMap I.σ p)) [1] hnorm_p.1 h1_ne
    have hval_t : polyVal0 ([0, (1 : F)] : Poly F) = 1 := by
      simp [polyVal0]
    have hval_1 : polyVal0 ([(1 : F)] : Poly F) = 0 := by
      simp [polyVal0]
    have hval_eq : polyVal0 (polyMul [0, 1] (polyMul q (polyMap I.σ q))) =
        polyVal0 (polyMul (polyMul p (polyMap I.σ p)) [1]) := by
      obtain ⟨hvr, hnr⟩ := polyVal0_spec _ hrhs.1
      exact polyVal0_unique _ _ (fun i hi => (heq i).trans (hvr i hi))
        (by rw [heq _]; exact hnr)
    rw [hlhs.2, hrhs.2, hval_t, hval_1, hnorm_q.2, hnorm_p.2, hmap_q.2, hmap_p.2] at hval_eq
    omega

end OMA.P_mo_126036

-- ============================================================================
-- Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_126036.main :=
  ⟨OMA.P_mo_126036.part1, OMA.P_mo_126036.part2, OMA.P_mo_126036.part3, OMA.P_mo_126036.part4⟩
