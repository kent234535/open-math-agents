import OMAStatements.S_mo_232169

open OMA.S_mo_232169

/-! ### Part 1: Concrete symmetric-power filtration & direct-sum decomposition -/

private lemma symFiltDeg_le (r₁ r₂ n : ℕ) (m : SymMono (r₁ + r₂) n) :
    symFiltDeg r₁ r₂ n m ≤ n := by
  have hsum : ∑ i : Fin r₁, m.1 (Fin.castAdd r₂ i) + ∑ j : Fin r₂, m.1 (Fin.natAdd r₁ j) = n := by
    rw [← Fin.sum_univ_add, m.2]
  simp only [symFiltDeg]
  omega

private def splitMono (r₁ r₂ n p : ℕ) (x : SymSlice r₁ r₂ n p) :
    SymMono r₁ p × SymMono r₂ (n - p) :=
  (⟨fun i => x.1.1 (Fin.castAdd r₂ i), x.2⟩,
   ⟨fun j => x.1.1 (Fin.natAdd r₁ j), by
     have hsum : ∑ i : Fin r₁, x.1.1 (Fin.castAdd r₂ i) +
         ∑ j : Fin r₂, x.1.1 (Fin.natAdd r₁ j) = n := by
       rw [← Fin.sum_univ_add, x.1.2]
     have hp : ∑ i : Fin r₁, x.1.1 (Fin.castAdd r₂ i) = p := x.2
     dsimp only
     omega⟩)

private def joinMono (r₁ r₂ n p : ℕ) (hp : p ≤ n)
    (y : SymMono r₁ p × SymMono r₂ (n - p)) : SymSlice r₁ r₂ n p :=
  ⟨⟨Fin.addCases y.1.1 y.2.1, by
      rw [Fin.sum_univ_add]
      have h1 : ∑ i : Fin r₁, Fin.addCases y.1.1 y.2.1 (Fin.castAdd r₂ i) = p := by
        simpa [Fin.addCases_left] using y.1.2
      have h2 : ∑ j : Fin r₂, Fin.addCases y.1.1 y.2.1 (Fin.natAdd r₁ j) = n - p := by
        simpa [Fin.addCases_right] using y.2.2
      omega⟩,
   by
     simp only [symFiltDeg]
     simpa [Fin.addCases_left] using y.1.2⟩

private lemma join_splitMono (r₁ r₂ n p : ℕ) (hp : p ≤ n) (x : SymSlice r₁ r₂ n p) :
    joinMono r₁ r₂ n p hp (splitMono r₁ r₂ n p x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [joinMono, splitMono]
  · simp [joinMono, splitMono]

private lemma split_joinMono (r₁ r₂ n p : ℕ) (hp : p ≤ n)
    (y : SymMono r₁ p × SymMono r₂ (n - p)) :
    splitMono r₁ r₂ n p (joinMono r₁ r₂ n p hp y) = y := by
  rcases y with ⟨y₁, y₂⟩
  apply Prod.ext
  · apply Subtype.ext
    funext i
    simp [splitMono, joinMono]
  · apply Subtype.ext
    funext j
    simp [splitMono, joinMono]

private lemma part1 (r₁ r₂ n : ℕ) :
    (∀ m : SymMono (r₁ + r₂) n, symFiltDeg r₁ r₂ n m ≤ n) ∧
    (∀ p : ℕ, p ≤ n →
      ∃ (f : SymSlice r₁ r₂ n p → SymMono r₁ p × SymMono r₂ (n - p))
        (g : SymMono r₁ p × SymMono r₂ (n - p) → SymSlice r₁ r₂ n p),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) ∧
    (∃ (f : SymMono (r₁ + r₂) n → Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1))
       (g : (Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1)) → SymMono (r₁ + r₂) n),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) := by
  refine ⟨symFiltDeg_le r₁ r₂ n,
    fun p hp => ⟨splitMono r₁ r₂ n p, joinMono r₁ r₂ n p hp,
      join_splitMono r₁ r₂ n p hp, split_joinMono r₁ r₂ n p hp⟩, ?_⟩
  let f : SymMono (r₁ + r₂) n → Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1) :=
    fun m => ⟨⟨symFiltDeg r₁ r₂ n m, Nat.lt_succ_of_le (symFiltDeg_le r₁ r₂ n m)⟩,
      splitMono r₁ r₂ n (symFiltDeg r₁ r₂ n m) ⟨m, rfl⟩⟩
  let g : (Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1)) → SymMono (r₁ + r₂) n :=
    fun ⟨p, y⟩ => (joinMono r₁ r₂ n p.1 (Nat.lt_succ_iff.mp p.2) y).1
  refine ⟨f, g, fun m => ?_, fun ⟨p, y⟩ => ?_⟩
  · have h := join_splitMono r₁ r₂ n (symFiltDeg r₁ r₂ n m) (symFiltDeg_le r₁ r₂ n m) ⟨m, rfl⟩
    exact congrArg Subtype.val h
  · have hdeg : symFiltDeg r₁ r₂ n (joinMono r₁ r₂ n p.1 (Nat.lt_succ_iff.mp p.2) y).1 = p.1 :=
      (joinMono r₁ r₂ n p.1 (Nat.lt_succ_iff.mp p.2) y).2
    have hfin : (⟨symFiltDeg r₁ r₂ n (g ⟨p, y⟩),
        Nat.lt_succ_of_le (symFiltDeg_le r₁ r₂ n (g ⟨p, y⟩))⟩ : Fin (n + 1)) = p :=
      Fin.ext hdeg
    refine Sigma.ext hfin ?_
    have hsp := split_joinMono r₁ r₂ n p.1 (Nat.lt_succ_iff.mp p.2) y
    cases p with
    | mk pv hpv =>
      dsimp only [f, g] at hdeg hfin ⊢
      have heq : ∀ (q : ℕ) (hq : q = pv) (m' : SymMono (r₁ + r₂) n)
          (hm' : symFiltDeg r₁ r₂ n m' = q),
          HEq (splitMono r₁ r₂ n q ⟨m', hm'⟩)
              (splitMono r₁ r₂ n pv ⟨m', hq ▸ hm'⟩) := by
        intro q hq
        subst hq
        intro _ _
        rfl
      exact (heq _ hdeg _ rfl).trans (heq_of_eq hsp)

/-! ### Part 2: Hartshorne Prop. 2.2 (Direct sum of ample vector bundles) -/

private lemma exists_uniform_bound (P : ℕ → ℕ → Prop)
    (h : ∀ p, ∃ N, ∀ q, N ≤ q → P p q) :
    ∀ M, ∃ B, ∀ p, p < M → ∀ q, B ≤ q → P p q
  | 0 => ⟨0, fun _ hp => (Nat.not_lt_zero _ hp).elim⟩
  | M + 1 => by
      rcases exists_uniform_bound P h M with ⟨B₁, hB₁⟩
      rcases h M with ⟨B₂, hB₂⟩
      refine ⟨max B₁ B₂, fun p hp q hq => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact hB₁ p hlt q (le_trans (le_max_left B₁ B₂) hq)
      · rw [heq]
        exact hB₂ q (le_trans (le_max_right B₁ B₂) hq)

private lemma hartshorne_direct_sum_mp {Obj : Type} (O_X : Obj)
    (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (IsGlobGen : Obj → Prop) (E' E'' Esum : Obj)
    (htens_gg : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (htens_comm : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hO_X : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (hsum : ∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
      ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E'')))
    (hE' : IsHartshorneAmple tens sym IsGlobGen E')
    (hE'' : IsHartshorneAmple tens sym IsGlobGen E'') :
    IsHartshorneAmple tens sym IsGlobGen Esum := by
  intro F
  rcases hE' O_X with ⟨M₁, hM₁⟩
  rcases hE'' F with ⟨M₂, hM₂⟩
  rcases exists_uniform_bound
      (fun p q => IsGlobGen (tens (tens F (sym p E')) (sym q E'')))
      (fun p => hE'' (tens F (sym p E'))) M₁ with ⟨B₁, hB₁⟩
  rcases exists_uniform_bound
      (fun q p => IsGlobGen (tens (tens F (sym q E'')) (sym p E')))
      (fun q => hE' (tens F (sym q E''))) M₂ with ⟨B₂, hB₂⟩
  refine ⟨max (M₁ + M₂) (max (M₁ + B₁) (M₂ + B₂)), fun n hn => ?_⟩
  rw [hsum]
  intro p hp
  rcases Nat.lt_or_ge p M₁ with hp1 | hp1
  · have hq : B₁ ≤ n - p := by omega
    exact hB₁ p hp1 (n - p) hq
  · rcases Nat.lt_or_ge (n - p) M₂ with hq2 | hq2
    · have hp_ge : B₂ ≤ p := by omega
      exact (htens_comm F (sym p E') (sym (n - p) E'')).mpr (hB₂ (n - p) hq2 p hp_ge)
    · have hgg1 : IsGlobGen (sym p E') := (hO_X _).mp (hM₁ p hp1)
      have hgg2 : IsGlobGen (tens F (sym (n - p) E'')) := hM₂ (n - p) hq2
      exact (htens_comm F (sym p E') (sym (n - p) E'')).mpr (htens_gg _ _ hgg2 hgg1)

private lemma part2 (Obj : Type) (O_X : Obj)
    (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (IsGlobGen : Obj → Prop) (E' E'' Esum : Obj)
    (htens_gg : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (htens_comm : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hO_X : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (hsum : ∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
      ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E'')))
    (hsym0_r : ∀ F n, IsGlobGen (tens (tens F (sym n E')) (sym 0 E'')) ↔ IsGlobGen (tens F (sym n E')))
    (hsym0_l : ∀ F n, IsGlobGen (tens (tens F (sym 0 E')) (sym n E'')) ↔ IsGlobGen (tens F (sym n E''))) :
    IsHartshorneAmple tens sym IsGlobGen Esum ↔
      IsHartshorneAmple tens sym IsGlobGen E' ∧ IsHartshorneAmple tens sym IsGlobGen E'' := by
  constructor
  · intro hEsum
    constructor
    · intro F
      rcases hEsum F with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hall := (hsum F n).mp (hN n hn)
      have hnn := hall n (le_refl n)
      rw [Nat.sub_self] at hnn
      exact (hsym0_r F n).mp hnn
    · intro F
      rcases hEsum F with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hall := (hsum F n).mp (hN n hn)
      have h0n := hall 0 (Nat.zero_le n)
      rw [Nat.sub_zero] at h0n
      exact (hsym0_l F n).mp h0n
  · rintro ⟨hE', hE''⟩
    exact hartshorne_direct_sum_mp O_X tens sym IsGlobGen E' E'' Esum
      htens_gg htens_comm hO_X hsum hE' hE''

/-! ### Part 3: Hartshorne Prop. 3.4 (Extensions of 2 and m ≥ 1 ample bundles, arbitrary dim) -/

private lemma vanish_of_filtration {Obj : Type} (SES : Obj → Obj → Obj → Prop) (zeroObj : Obj)
    (Vanish : ℕ → Obj → Prop)
    (hVzero : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hVses : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B) :
    ∀ {k : ℕ} {Q : Fin k → Obj} {B : Obj},
      HasFiltration SES zeroObj k Q B →
      (∀ (j : Fin k) (i : ℕ), 1 ≤ i → Vanish i (Q j)) →
      ∀ i, 1 ≤ i → Vanish i B
  | 0, _, _, hfilt, _, i, hi => by
      rw [hfilt]
      exact hVzero i hi
  | k + 1, Q, B, ⟨A, hA, hses⟩, hQ, i, hi =>
      hVses A B (Q 0) hses i hi
        (vanish_of_filtration SES zeroObj Vanish hVzero hVses hA
          (fun j i' hi' => hQ j.succ i' hi') i hi)
        (hQ 0 i hi)

private lemma globGen_of_filtration {Obj : Type} (SES : Obj → Obj → Obj → Prop) (zeroObj : Obj)
    (IsGlobGen : Obj → Prop) (Vanish : ℕ → Obj → Prop)
    (hGGzero : IsGlobGen zeroObj)
    (hVzero : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hVses : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B)
    (hGGses : ∀ A B C, SES A B C → IsGlobGen A → IsGlobGen C → Vanish 1 A → IsGlobGen B) :
    ∀ {k : ℕ} {Q : Fin k → Obj} {B : Obj},
      HasFiltration SES zeroObj k Q B →
      (∀ j : Fin k, IsGlobGen (Q j)) →
      (∀ (j : Fin k) (i : ℕ), 1 ≤ i → Vanish i (Q j)) →
      IsGlobGen B
  | 0, _, _, hfilt, _, _ => by
      rw [hfilt]
      exact hGGzero
  | k + 1, Q, B, ⟨A, hA, hses⟩, hQgg, hQv =>
      hGGses A B (Q 0) hses
        (globGen_of_filtration SES zeroObj IsGlobGen Vanish hGGzero hVzero hVses hGGses hA
          (fun j => hQgg j.succ) (fun j i hi => hQv j.succ i hi))
        (hQgg 0)
        (vanish_of_filtration SES zeroObj Vanish hVzero hVses hA
          (fun j i hi => hQv j.succ i hi) 1 (le_refl 1))

private lemma part3a {Obj : Type} (O_X zeroObj : Obj)
    (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (SES : Obj → Obj → Obj → Prop) (IsGlobGen : Obj → Prop) (Vanish : ℕ → Obj → Prop)
    (hGGzero : IsGlobGen zeroObj)
    (hVzero : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hVses : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B)
    (hGGses : ∀ A B C, SES A B C → IsGlobGen A → IsGlobGen C → Vanish 1 A → IsGlobGen B)
    (htens_gg : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (htens_comm : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hO_X : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (hsum_exists : ∀ E' E'', ∃ Esum : Obj,
      (∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
        ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E''))) ∧
      (∀ F n i, 1 ≤ i → Vanish i (tens F (sym n Esum)) →
        ∀ p : ℕ, p ≤ n → Vanish i (tens (tens F (sym p E')) (sym (n - p) E''))))
    (hcoh_of_ample : ∀ E, IsHartshorneAmple tens sym IsGlobGen E → IsCohAmple tens sym Vanish E)
    {E' E E'' : Obj}
    (hE' : IsHartshorneAmple tens sym IsGlobGen E')
    (hE'' : IsHartshorneAmple tens sym IsGlobGen E'')
    (hext : IsBundleExt tens sym SES zeroObj E' E E'') :
    IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E := by
  rcases hsum_exists E' E'' with ⟨Esum, hsum_gg, hsum_v⟩
  have hEsum_ample : IsHartshorneAmple tens sym IsGlobGen Esum :=
    hartshorne_direct_sum_mp O_X tens sym IsGlobGen E' E'' Esum
      htens_gg htens_comm hO_X hsum_gg hE' hE''
  have hEsum_coh : IsCohAmple tens sym Vanish Esum :=
    hcoh_of_ample Esum hEsum_ample
  constructor
  · intro F
    rcases hEsum_ample F with ⟨N₁, hN₁⟩
    rcases hEsum_coh F with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hgg_pieces : ∀ p : Fin (n + 1),
        IsGlobGen (tens (tens F (sym p.1 E')) (sym (n - p.1) E'')) :=
      fun p => (hsum_gg F n).mp (hN₁ n (le_trans (le_max_left N₁ N₂) hn)) p.1
        (Nat.lt_succ_iff.mp p.2)
    have hv_pieces : ∀ (p : Fin (n + 1)) (i : ℕ), 1 ≤ i →
        Vanish i (tens (tens F (sym p.1 E')) (sym (n - p.1) E'')) :=
      fun p i hi => hsum_v F n i hi (hN₂ n (le_trans (le_max_right N₁ N₂) hn) i hi) p.1
        (Nat.lt_succ_iff.mp p.2)
    exact globGen_of_filtration SES zeroObj IsGlobGen Vanish hGGzero hVzero hVses hGGses
      (hext F n) hgg_pieces hv_pieces
  · intro F
    rcases hEsum_coh F with ⟨N, hN⟩
    refine ⟨N, fun n hn i hi => ?_⟩
    have hv_pieces : ∀ (p : Fin (n + 1)) (j : ℕ), 1 ≤ j →
        Vanish j (tens (tens F (sym p.1 E')) (sym (n - p.1) E'')) :=
      fun p j hj => hsum_v F n j hj (hN n hn j hj) p.1 (Nat.lt_succ_iff.mp p.2)
    exact vanish_of_filtration SES zeroObj Vanish hVzero hVses (hext F n) hv_pieces i hi

private lemma part3b {Obj : Type} (O_X zeroObj : Obj)
    (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (SES : Obj → Obj → Obj → Prop) (IsGlobGen : Obj → Prop) (Vanish : ℕ → Obj → Prop)
    (hGGzero : IsGlobGen zeroObj)
    (hVzero : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hVses : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B)
    (hGGses : ∀ A B C, SES A B C → IsGlobGen A → IsGlobGen C → Vanish 1 A → IsGlobGen B)
    (htens_gg : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (htens_comm : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hO_X : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (hsum_exists : ∀ E' E'', ∃ Esum : Obj,
      (∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
        ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E''))) ∧
      (∀ F n i, 1 ≤ i → Vanish i (tens F (sym n Esum)) →
        ∀ p : ℕ, p ≤ n → Vanish i (tens (tens F (sym p E')) (sym (n - p) E''))))
    (hcoh_of_ample : ∀ E, IsHartshorneAmple tens sym IsGlobGen E → IsCohAmple tens sym Vanish E) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (Q : Fin m → Obj) (E : Obj),
      (∀ k : Fin m, IsHartshorneAmple tens sym IsGlobGen (Q k)) →
      IsIteratedExt tens sym SES zeroObj m Q E →
      IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E
  | 0, hm, _, _, _, _ => (Nat.not_succ_le_zero 0 hm).elim
  | 1, _, Q, E, hQ, hext => by
      rw [show E = Q 0 from hext]
      exact ⟨hQ 0, hcoh_of_ample (Q 0) (hQ 0)⟩
  | m + 2, _, Q, E, hQ, ⟨E', hE'ext, hstep⟩ => by
      have hE' := part3b O_X zeroObj tens sym SES IsGlobGen Vanish
        hGGzero hVzero hVses hGGses htens_gg htens_comm hO_X hsum_exists hcoh_of_ample
        (m + 1) (Nat.succ_pos m) (fun j => Q j.castSucc) E' (fun j => hQ j.castSucc) hE'ext
      exact part3a O_X zeroObj tens sym SES IsGlobGen Vanish
        hGGzero hVzero hVses hGGses htens_gg htens_comm hO_X hsum_exists hcoh_of_ample
        hE'.1 (hQ (Fin.last (m + 1))) hstep

theorem OMA.solution : type_of% @OMA.S_mo_232169.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro Obj O_X tens sym IsGlobGen E' E'' Esum htens_gg htens_comm hO_X hsum hsym0_r hsym0_l
    exact part2 Obj O_X tens sym IsGlobGen E' E'' Esum
      htens_gg htens_comm hO_X hsum hsym0_r hsym0_l
  · intro Obj O_X zeroObj tens sym SES IsGlobGen Vanish
      hGGzero hVzero hVses hGGses htens_gg htens_comm hO_X hsum_exists hcoh_of_ample
    refine ⟨?_, ?_⟩
    · intro E' E E'' hE' hE'' hext
      exact part3a O_X zeroObj tens sym SES IsGlobGen Vanish
        hGGzero hVzero hVses hGGses htens_gg htens_comm hO_X hsum_exists hcoh_of_ample
        hE' hE'' hext
    · intro m hm Q E hQ hext
      exact part3b O_X zeroObj tens sym SES IsGlobGen Vanish
        hGGzero hVzero hVses hGGses htens_gg htens_comm hO_X hsum_exists hcoh_of_ample
        m hm Q E hQ hext
