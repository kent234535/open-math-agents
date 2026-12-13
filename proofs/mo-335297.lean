import OMAStatements.S_mo_335297

open OMA.S_mo_335297

namespace OMA.P_mo_335297

/-! ### Part 1: Simplicial diamond property, Forman's Exclusion Lemma, and matching uniqueness -/

private theorem facet_diamond {n : Nat} {ρ σ τ : Finset (Fin n)}
    (hρσ : IsFacet ρ σ) (hστ : IsFacet σ τ) :
    ∃ σ' : Finset (Fin n), σ' ≠ σ ∧ IsFacet ρ σ' ∧ IsFacet σ' τ := by
  have hρσ_c : σ.card = ρ.card + 1 := hρσ.2
  have hστ_c : τ.card = σ.card + 1 := hστ.2
  have hsdiff_pos : 0 < (τ \ σ).card := by
    rw [Finset.card_sdiff_of_subset hστ.1]
    omega
  rcases Finset.card_pos.mp hsdiff_pos with ⟨b, hb⟩
  rw [Finset.mem_sdiff] at hb
  have hb_not_ρ : b ∉ ρ := fun h => hb.2 (hρσ.1 h)
  refine ⟨insert b ρ, ?_, ?_, ?_⟩
  · intro heq
    exact hb.2 (heq ▸ Finset.mem_insert_self b ρ)
  · refine ⟨Finset.subset_insert b ρ, ?_⟩
    rw [Finset.card_insert_of_notMem hb_not_ρ]
  · refine ⟨Finset.insert_subset hb.1 (hρσ.1.trans hστ.1), ?_⟩
    rw [Finset.card_insert_of_notMem hb_not_ρ]
    omega

private theorem coface_partner_unique {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hm : IsDiscreteMorse K f)
    {σ τ1 τ2 : Finset (Fin n)} (h1 : FormanPair K f σ τ1) (h2 : FormanPair K f σ τ2) :
    τ1 = τ2 := by
  have hmem1 : τ1 ∈ cofaceExceptions K f σ :=
    Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩
  have hmem2 : τ2 ∈ cofaceExceptions K f σ :=
    Finset.mem_filter.mpr ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩
  exact Finset.card_le_one.mp (hm σ h1.1).1 τ1 hmem1 τ2 hmem2

private theorem face_partner_unique {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hm : IsDiscreteMorse K f)
    {σ1 σ2 τ : Finset (Fin n)} (h1 : FormanPair K f σ1 τ) (h2 : FormanPair K f σ2 τ) :
    σ1 = σ2 := by
  have hmem1 : σ1 ∈ faceExceptions K f τ :=
    Finset.mem_filter.mpr ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
  have hmem2 : σ2 ∈ faceExceptions K f τ :=
    Finset.mem_filter.mpr ⟨h2.1, h2.2.2.1, h2.2.2.2⟩
  exact Finset.card_le_one.mp (hm τ h1.2.1).2 σ1 hmem1 σ2 hmem2

private theorem forman_exclusion_contradiction {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hK : IsSimplicialComplex K) (hm : IsDiscreteMorse K f)
    {ρ σ τ : Finset (Fin n)} (hρσ : FormanPair K f ρ σ) (hστ : FormanPair K f σ τ) :
    False := by
  rcases facet_diamond hρσ.2.2.1 hστ.2.2.1 with ⟨σ', hne, hρσ', hσ'τ⟩
  have hρ_ne : ρ.Nonempty := hK.1 ρ hρσ.1
  have hσ'_ne : σ'.Nonempty := hρ_ne.mono hρσ'.1
  have hσ'K : σ' ∈ K := hK.2 τ hστ.2.1 σ' hσ'τ.1 hσ'_ne
  have hlt1 : f ρ < f σ' := by
    rcases Decidable.em (f σ' ≤ f ρ) with hle | hgt
    · exfalso
      have heq : σ' = σ :=
        coface_partner_unique hm ⟨hρσ.1, hσ'K, hρσ', hle⟩ hρσ
      exact hne heq
    · omega
  have hlt2 : f σ' < f τ := by
    rcases Decidable.em (f τ ≤ f σ') with hle | hgt
    · exfalso
      have heq : σ' = σ :=
        face_partner_unique hm ⟨hσ'K, hστ.2.1, hσ'τ, hle⟩ hστ
      exact hne heq
    · omega
  have hle1 : f τ ≤ f σ := hστ.2.2.2
  have hle2 : f σ ≤ f ρ := hρσ.2.2.2
  omega

private theorem forman_exclusion {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hK : IsSimplicialComplex K) (hm : IsDiscreteMorse K f)
    (σ : Finset (Fin n)) (hσ : σ ∈ K) :
    (∀ τ, ¬ FormanPair K f σ τ) ∨ (∀ ρ, ¬ FormanPair K f ρ σ) := by
  rcases Decidable.em ((cofaceExceptions K f σ).card = 0) with hc0 | hcpos
  · left
    intro τ hpair
    have hmem : τ ∈ cofaceExceptions K f σ :=
      Finset.mem_filter.mpr ⟨hpair.2.1, hpair.2.2.1, hpair.2.2.2⟩
    have hpos : 0 < (cofaceExceptions K f σ).card := Finset.card_pos.mpr ⟨τ, hmem⟩
    omega
  · right
    have hpos : 0 < (cofaceExceptions K f σ).card := Nat.pos_of_ne_zero hcpos
    rcases Finset.card_pos.mp hpos with ⟨τ, hτ⟩
    rw [cofaceExceptions, Finset.mem_filter] at hτ
    intro ρ hρσ
    exact forman_exclusion_contradiction hK hm hρσ ⟨hσ, hτ.1, hτ.2.1, hτ.2.2⟩

/-! ### Part 2: Strict descent and acyclicity of Forman `V`-paths -/

private theorem vstep_lt {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hm : IsDiscreteMorse K f)
    {σ σ' : Finset (Fin n)} (h : VStep K f σ σ') :
    f σ' < f σ := by
  rcases h with ⟨τ, hpair, hσ'K, hfac, hne⟩
  have hlt : f σ' < f τ := by
    rcases Decidable.em (f τ ≤ f σ') with hle | hgt
    · exfalso
      have heq : σ' = σ := face_partner_unique hm ⟨hσ'K, hpair.2.1, hfac, hle⟩ hpair
      exact hne heq
    · omega
  have hle : f τ ≤ f σ := hpair.2.2.2
  omega

private theorem vpath_strict_descent {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hm : IsDiscreteMorse K f)
    {σ σ' : Finset (Fin n)} (hp : VPath K f σ σ') :
    f σ' < f σ ∧ σ' ≠ σ := by
  have hlt : f σ' < f σ := by
    induction hp with
    | single hs => exact vstep_lt hm hs
    | step hs _ ih => exact Int.lt_trans ih (vstep_lt hm hs)
  refine ⟨hlt, ?_⟩
  intro heq
  subst heq
  omega

/-! ### Part 3: Euler characteristic invariance under discrete Morse de-noising -/

private theorem card_tails_eq_heads {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hm : IsDiscreteMorse K f) (r : Nat) (hr : r < 2) :
    ((K.filter (fun σ => (cofaceExceptions K f σ).card ≠ 0)).filter (fun σ => σ.card % 2 = r)).card =
    ((K.filter (fun τ => (faceExceptions K f τ).card ≠ 0)).filter (fun τ => τ.card % 2 = 1 - r)).card := by
  let Tr := (K.filter (fun σ => (cofaceExceptions K f σ).card ≠ 0)).filter (fun σ => σ.card % 2 = r)
  let Hr := (K.filter (fun τ => (faceExceptions K f τ).card ≠ 0)).filter (fun τ => τ.card % 2 = 1 - r)
  change Tr.card = Hr.card
  have hex : ∀ σ ∈ Tr, ∃ τ : Finset (Fin n), FormanPair K f σ τ := by
    intro σ hσ
    rw [Finset.mem_filter, Finset.mem_filter] at hσ
    have hpos : 0 < (cofaceExceptions K f σ).card := Nat.pos_of_ne_zero hσ.1.2
    rcases Finset.card_pos.mp hpos with ⟨τ, hτ⟩
    rw [cofaceExceptions, Finset.mem_filter] at hτ
    exact ⟨τ, hσ.1.1, hτ.1, hτ.2.1, hτ.2.2⟩
  refine Finset.card_bij (fun σ hσ => (hex σ hσ).choose) ?_ ?_ ?_
  · intro σ hσ
    have hpair : FormanPair K f σ (hex σ hσ).choose := (hex σ hσ).choose_spec
    have hσ_mod : σ.card % 2 = r := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨hpair.2.1, ?_⟩, ?_⟩
    · have hmem : σ ∈ faceExceptions K f (hex σ hσ).choose :=
        Finset.mem_filter.mpr ⟨hpair.1, hpair.2.2.1, hpair.2.2.2⟩
      exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨σ, hmem⟩)
    · have hcard : (hex σ hσ).choose.card = σ.card + 1 := hpair.2.2.1.2
      omega
  · intro σ1 hσ1 σ2 hσ2 heq
    have hpair1 : FormanPair K f σ1 (hex σ1 hσ1).choose := (hex σ1 hσ1).choose_spec
    have hpair2 : FormanPair K f σ2 (hex σ2 hσ2).choose := (hex σ2 hσ2).choose_spec
    rw [heq] at hpair1
    exact face_partner_unique hm hpair1 hpair2
  · intro τ hτ
    rw [Finset.mem_filter, Finset.mem_filter] at hτ
    have hpos : 0 < (faceExceptions K f τ).card := Nat.pos_of_ne_zero hτ.1.2
    rcases Finset.card_pos.mp hpos with ⟨σ, hσ⟩
    rw [faceExceptions, Finset.mem_filter] at hσ
    have hpair : FormanPair K f σ τ := ⟨hσ.1, hτ.1.1, hσ.2.1, hσ.2.2⟩
    have hσ_mem : σ ∈ Tr := by
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨hσ.1, ?_⟩, ?_⟩
      · have hmem : τ ∈ cofaceExceptions K f σ :=
          Finset.mem_filter.mpr ⟨hτ.1.1, hσ.2.1, hσ.2.2⟩
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨τ, hmem⟩)
      · have hcard : τ.card = σ.card + 1 := hσ.2.1.2
        have hτ_mod : τ.card % 2 = 1 - r := hτ.2
        omega
    refine ⟨σ, hσ_mem, ?_⟩
    exact coface_partner_unique hm (hex σ hσ_mem).choose_spec hpair

private theorem card_partition_parity {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hK : IsSimplicialComplex K) (hm : IsDiscreteMorse K f) (r : Nat) :
    (K.filter (fun σ => σ.card % 2 = r)).card =
      ((criticalSimplices K f).filter (fun σ => σ.card % 2 = r)).card +
      ((K.filter (fun σ => (cofaceExceptions K f σ).card ≠ 0)).filter (fun σ => σ.card % 2 = r)).card +
      ((K.filter (fun τ => (faceExceptions K f τ).card ≠ 0)).filter (fun τ => τ.card % 2 = r)).card := by
  let Kr := K.filter (fun σ => σ.card % 2 = r)
  let Cr := (criticalSimplices K f).filter (fun σ => σ.card % 2 = r)
  let Tr := (K.filter (fun σ => (cofaceExceptions K f σ).card ≠ 0)).filter (fun σ => σ.card % 2 = r)
  let Hr := (K.filter (fun τ => (faceExceptions K f τ).card ≠ 0)).filter (fun τ => τ.card % 2 = r)
  change Kr.card = Cr.card + Tr.card + Hr.card
  have hdisjCT : Disjoint Cr Tr := by
    rw [Finset.disjoint_left]
    intro σ hC hT
    rw [Finset.mem_filter, criticalSimplices, Finset.mem_filter] at hC
    rw [Finset.mem_filter, Finset.mem_filter] at hT
    exact hT.1.2 hC.1.2.1
  have hdisjCH : Disjoint Cr Hr := by
    rw [Finset.disjoint_left]
    intro σ hC hH
    rw [Finset.mem_filter, criticalSimplices, Finset.mem_filter] at hC
    rw [Finset.mem_filter, Finset.mem_filter] at hH
    exact hH.1.2 hC.1.2.2
  have hdisjTH : Disjoint Tr Hr := by
    rw [Finset.disjoint_left]
    intro σ hT hH
    rw [Finset.mem_filter, Finset.mem_filter] at hT hH
    have hposT : 0 < (cofaceExceptions K f σ).card := Nat.pos_of_ne_zero hT.1.2
    have hposH : 0 < (faceExceptions K f σ).card := Nat.pos_of_ne_zero hH.1.2
    rcases Finset.card_pos.mp hposT with ⟨τ, hτ⟩
    rcases Finset.card_pos.mp hposH with ⟨ρ, hρ⟩
    rw [cofaceExceptions, Finset.mem_filter] at hτ
    rw [faceExceptions, Finset.mem_filter] at hρ
    exact forman_exclusion_contradiction hK hm ⟨hρ.1, hT.1.1, hρ.2.1, hρ.2.2⟩
      ⟨hT.1.1, hτ.1, hτ.2.1, hτ.2.2⟩
  have hdisjCT_H : Disjoint (Cr ∪ Tr) Hr := Finset.disjoint_union_left.mpr ⟨hdisjCH, hdisjTH⟩
  have hunion : Cr ∪ Tr ∪ Hr = Kr := by
    ext σ
    simp only [Finset.mem_union, Cr, Tr, Hr, Kr, criticalSimplices, Finset.mem_filter]
    constructor
    · rintro ((⟨⟨hKσ, _, _⟩, hmod⟩ | ⟨⟨hKσ, _⟩, hmod⟩) | ⟨⟨hKσ, _⟩, hmod⟩)
      · exact ⟨hKσ, hmod⟩
      · exact ⟨hKσ, hmod⟩
      · exact ⟨hKσ, hmod⟩
    · rintro ⟨hKσ, hmod⟩
      rcases Decidable.em ((cofaceExceptions K f σ).card = 0) with hc0 | hcne
      · rcases Decidable.em ((faceExceptions K f σ).card = 0) with hf0 | hfne
        · left; left; exact ⟨⟨hKσ, hc0, hf0⟩, hmod⟩
        · right; exact ⟨⟨hKσ, hfne⟩, hmod⟩
      · left; right; exact ⟨⟨hKσ, hcne⟩, hmod⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisjCT_H, Finset.card_union_of_disjoint hdisjCT]

private theorem eulerChar_critical_eq {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hK : IsSimplicialComplex K) (hm : IsDiscreteMorse K f) :
    eulerChar (criticalSimplices K f) = eulerChar K := by
  have hp1 := card_partition_parity hK hm 1
  have hp0 := card_partition_parity hK hm 0
  have hb1 := card_tails_eq_heads hm 1 (by omega)
  have hb0 := card_tails_eq_heads hm 0 (by omega)
  change ((K.filter (fun σ => (cofaceExceptions K f σ).card ≠ 0)).filter (fun σ => σ.card % 2 = 1)).card =
    ((K.filter (fun τ => (faceExceptions K f τ).card ≠ 0)).filter (fun τ => τ.card % 2 = 0)).card at hb1
  change ((K.filter (fun σ => (cofaceExceptions K f σ).card ≠ 0)).filter (fun σ => σ.card % 2 = 0)).card =
    ((K.filter (fun τ => (faceExceptions K f τ).card ≠ 0)).filter (fun τ => τ.card % 2 = 1)).card at hb0
  unfold eulerChar
  omega

/-! ### Part 4: Sublevel-set persistence compatibility and strict monotonicity -/

private theorem monotone_of_subset {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hK : IsSimplicialComplex K) (hmono : IsMonotoneFiltration K f) :
    ∀ (d : Nat) (ρ τ : Finset (Fin n)),
      τ ∈ K → ρ ⊆ τ → ρ.Nonempty → τ.card - ρ.card = d → f ρ ≤ f τ := by
  intro d
  induction d with
  | zero =>
    intro ρ τ _ hsub _ hdiff
    have hcard : τ.card ≤ ρ.card := by omega
    have heq : ρ = τ := Finset.eq_of_subset_of_card_le hsub hcard
    rw [heq]
  | succ d ih =>
    intro ρ τ hτ hsub hne hdiff
    have hsdiff_pos : 0 < (τ \ ρ).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    rcases Finset.card_pos.mp hsdiff_pos with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    let ρ' := insert x ρ
    have hρ'sub : ρ' ⊆ τ := Finset.insert_subset hx.1 hsub
    have hρ'ne : ρ'.Nonempty := hne.mono (Finset.subset_insert x ρ)
    have hρK : ρ ∈ K := hK.2 τ hτ ρ hsub hne
    have hρ'K : ρ' ∈ K := hK.2 τ hτ ρ' hρ'sub hρ'ne
    have hfac : IsFacet ρ ρ' := ⟨Finset.subset_insert x ρ, Finset.card_insert_of_notMem hx.2⟩
    have hstep : f ρ ≤ f ρ' := hmono ρ hρK ρ' hρ'K hfac
    have hdiff' : τ.card - ρ'.card = d := by
      rw [Finset.card_insert_of_notMem hx.2]
      omega
    exact Int.le_trans hstep (ih ρ' τ hτ hρ'sub hρ'ne hdiff')

private theorem sublevel_isSimplicialComplex {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hK : IsSimplicialComplex K)
    (hmono : IsMonotoneFiltration K f) (t : Int) :
    IsSimplicialComplex (K.filter (fun σ => f σ ≤ t)) := by
  refine ⟨?_, ?_⟩
  · intro σ hσ
    exact hK.1 σ (Finset.mem_filter.mp hσ).1
  · intro τ hτ ρ hsub hne
    rw [Finset.mem_filter] at hτ ⊢
    refine ⟨hK.2 τ hτ.1 ρ hsub hne, ?_⟩
    exact Int.le_trans (monotone_of_subset hK hmono (τ.card - ρ.card) ρ τ hτ.1 hsub hne rfl) hτ.2

private theorem strictlyMonotone_morse_all_critical {n : Nat} {K : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → Int} (hstrict : IsStrictlyMonotone K f) :
    IsDiscreteMorse K f ∧ criticalSimplices K f = K := by
  have hco0 : ∀ σ ∈ K, (cofaceExceptions K f σ).card = 0 := by
    intro σ hσ
    rw [Finset.card_eq_zero, cofaceExceptions, Finset.filter_eq_empty_iff]
    intro τ hτ ⟨hfac, hle⟩
    have hlt := hstrict σ hσ τ hτ hfac
    omega
  have hfa0 : ∀ σ ∈ K, (faceExceptions K f σ).card = 0 := by
    intro σ hσ
    rw [Finset.card_eq_zero, faceExceptions, Finset.filter_eq_empty_iff]
    intro ρ hρ ⟨hfac, hle⟩
    have hlt := hstrict ρ hρ σ hσ hfac
    omega
  refine ⟨?_, ?_⟩
  · intro σ hσ
    rw [hco0 σ hσ, hfa0 σ hσ]
    exact ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  · ext σ
    rw [criticalSimplices, Finset.mem_filter]
    constructor
    · intro h; exact h.1
    · intro hσ; exact ⟨hσ, hco0 σ hσ, hfa0 σ hσ⟩

/-! ### Part 5: Clique complex and induced max-weight monotone filtration -/

private theorem foldl_mono {α : Type} (xs : List α) (g1 g2 : Int → α → Int)
    (hstep : ∀ a b, a ≤ b → ∀ x, g1 a x ≤ g2 b x) :
    ∀ a b : Int, a ≤ b → xs.foldl g1 a ≤ xs.foldl g2 b := by
  induction xs with
  | nil => intro a b hab; exact hab
  | cons x xs ih =>
    intro a b hab
    exact ih (g1 a x) (g2 b x) (hstep a b hab x)

private theorem inner_fold_ge {n : Nat} (w : Fin n → Fin n → Int) (τ : Finset (Fin n))
    (u : Fin n) (xs : List (Fin n)) :
    ∀ a : Int, a ≤ xs.foldl (fun acc v => if v ∈ τ then max acc (w u v) else acc) a := by
  induction xs with
  | nil => intro a; exact Int.le_refl a
  | cons v xs ih =>
    intro a
    dsimp [List.foldl]
    have h1 : a ≤ (if v ∈ τ then max a (w u v) else a) := by
      rcases Decidable.em (v ∈ τ) with hv | hv
      · simp [hv]
      · simp [hv]
    exact Int.le_trans h1 (ih _)

private theorem cliqueComplex_and_weight {n : Nat} (adj : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → Int) (base : Int) :
    IsSimplicialComplex (cliqueComplex adj) ∧
    IsMonotoneFiltration (cliqueComplex adj) (cliqueWeight w base) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro σ hσ
      exact (Finset.mem_filter.mp hσ).2.1
    · intro τ hτ ρ hsub hne
      rw [cliqueComplex, Finset.mem_filter] at hτ ⊢
      refine ⟨?_, hne, ?_⟩
      · rw [Finset.mem_powerset]
        intro x _
        exact List.mem_toFinset.mpr (List.mem_finRange x)
      · intro u hu v hv huv
        exact hτ.2.2 u (hsub hu) v (hsub hv) huv
  · intro σ _ τ _ hfac
    have hsub : σ ⊆ τ := hfac.1
    unfold cliqueWeight
    refine foldl_mono (List.finRange n) _ _ ?_ base base (Int.le_refl base)
    intro a b hab u
    rcases Decidable.em (u ∈ σ) with huσ | huσ
    · have huτ : u ∈ τ := hsub huσ
      simp only [huσ, huτ, ↓reduceIte]
      refine foldl_mono (List.finRange n) _ _ ?_ a b hab
      intro a2 b2 hab2 v
      rcases Decidable.em (v ∈ σ) with hvσ | hvσ
      · have hvτ : v ∈ τ := hsub hvσ
        simp only [hvσ, hvτ, ↓reduceIte]
        exact max_le_max_right (w u v) hab2
      · rcases Decidable.em (v ∈ τ) with hvτ | hvτ
        · simp only [hvσ, hvτ, ↓reduceIte]
          exact Int.le_trans hab2 (le_max_left b2 (w u v))
        · simp only [hvσ, hvτ, ↓reduceIte]
          exact hab2
    · rcases Decidable.em (u ∈ τ) with huτ | huτ
      · simp only [huσ, huτ, ↓reduceIte]
        exact Int.le_trans hab (inner_fold_ge w τ u (List.finRange n) b)
      · simp only [huσ, huτ, ↓reduceIte]
        exact hab

/-! ### Part 6: Concrete de-noising witness on the 7-simplex filled triangle `Δ²` -/

private def triangleComplex : Finset (Finset (Fin 3)) :=
  (List.finRange 3).toFinset.powerset.filter Finset.Nonempty

private def fStrictTri (σ : Finset (Fin 3)) : Int :=
  (σ.card : Int)

private def fDenoiseTri (σ : Finset (Fin 3)) : Int :=
  if (⟨2, by omega⟩ : Fin 3) ∈ σ then
    if (⟨1, by omega⟩ : Fin 3) ∈ σ then 3 else 2
  else
    if (⟨1, by omega⟩ : Fin 3) ∈ σ then 1 else 0

private theorem triangle_witness :
    ∃ (K : Finset (Finset (Fin 3))) (fStrict fDenoise : Finset (Fin 3) → Int),
      IsSimplicialComplex K ∧
      K.card = 7 ∧
      eulerChar K = 1 ∧
      IsDiscreteMorse K fStrict ∧
      IsDiscreteMorse K fDenoise ∧
      (criticalSimplices K fStrict).card = 7 ∧
      (criticalSimplices K fDenoise).card = 1 := by
  refine ⟨triangleComplex, fStrictTri, fDenoiseTri, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro σ hσ
      exact (Finset.mem_filter.mp hσ).2
    · intro _ _ ρ _ hne
      rw [triangleComplex, Finset.mem_filter]
      refine ⟨?_, hne⟩
      rw [Finset.mem_powerset]
      intro x _
      exact List.mem_toFinset.mpr (List.mem_finRange x)
  · decide
  · decide
  · unfold IsDiscreteMorse; decide
  · unfold IsDiscreteMorse; decide
  · decide
  · decide

end OMA.P_mo_335297

theorem OMA.solution : type_of% @OMA.S_mo_335297.main :=
  ⟨fun _ _ _ hK hm =>
     ⟨OMA.P_mo_335297.forman_exclusion hK hm,
      fun _ _ _ h1 h2 => OMA.P_mo_335297.coface_partner_unique hm h1 h2,
      fun _ _ _ h1 h2 => OMA.P_mo_335297.face_partner_unique hm h1 h2⟩,
   fun _ _ _ _ hm _ _ hp => OMA.P_mo_335297.vpath_strict_descent hm hp,
   fun _ _ _ hK hm => OMA.P_mo_335297.eulerChar_critical_eq hK hm,
   fun _ _ _ hK =>
     ⟨fun hmono t => OMA.P_mo_335297.sublevel_isSimplicialComplex hK hmono t,
      fun hstrict => OMA.P_mo_335297.strictlyMonotone_morse_all_critical hstrict⟩,
   fun _ adj w base => OMA.P_mo_335297.cliqueComplex_and_weight adj w base,
   OMA.P_mo_335297.triangle_witness⟩
