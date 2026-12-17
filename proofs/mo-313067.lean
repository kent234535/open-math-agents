import OMAStatements.S_mo_313067

namespace OMA.S_mo_313067

/-! ### Part 1: Universal inequality `cupLength + 1 ≤ bettiSum` -/

private lemma list_length_le_sum {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : 1 ≤ a := hl a List.mem_cons_self
      have ht : t.length ≤ t.sum := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, List.sum_cons]
      omega

private lemma prod_take_mem_graded {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    (h1 : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j))
    {r : ℕ} (d : Fin r → ℕ) (a : Fin r → A) (ha : ∀ i, a i ∈ 𝒜 (d i)) :
    ∀ m : ℕ, m ≤ r →
      ((List.ofFn a).take m).prod ∈ 𝒜 (((List.ofFn d).take m).sum) := by
  intro m
  induction m with
  | zero =>
      intro _
      simpa using h1
  | succ m ih =>
      intro hm
      have hmlt : m < r := Nat.lt_of_succ_le hm
      have htake_a : (List.ofFn a).take (m + 1) =
          (List.ofFn a).take m ++ [a ⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]
        simp
      have htake_d : (List.ofFn d).take (m + 1) =
          (List.ofFn d).take m ++ [d ⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]
        simp
      rw [htake_a, htake_d, List.prod_append, List.prod_singleton,
          List.sum_append, List.sum_singleton]
      exact hmul _ _ _ (ih (Nat.le_of_lt hmlt)) _ (ha ⟨m, hmlt⟩)

private lemma prod_take_ne_zero {A : Type*} [Ring A] {r : ℕ} (a : Fin r → A)
    (hprod : (List.ofFn a).prod ≠ 0) (m : ℕ) :
    ((List.ofFn a).take m).prod ≠ 0 := by
  intro h0
  apply hprod
  have hsplit : List.ofFn a = (List.ofFn a).take m ++ (List.ofFn a).drop m :=
    (List.take_append_drop m (List.ofFn a)).symm
  rw [hsplit, List.prod_append, h0, zero_mul]

private lemma sum_take_strictMono {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) :
    StrictMono (fun j : Fin (r + 1) => ((List.ofFn d).take j.1).sum) := by
  intro i j hij
  have hstep : ∀ k : ℕ, k < r →
      ((List.ofFn d).take k).sum < ((List.ofFn d).take (k + 1)).sum := by
    intro k hk
    have htake : (List.ofFn d).take (k + 1) =
        (List.ofFn d).take k ++ [d ⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk])]
      simp
    rw [htake, List.sum_append, List.sum_singleton]
    exact Nat.lt_add_of_pos_right (hd ⟨k, hk⟩)
  have hlt : ∀ a b : ℕ, a < b → b ≤ r →
      ((List.ofFn d).take a).sum < ((List.ofFn d).take b).sum := by
    intro a b hab
    induction hab with
    | refl =>
        intro hb
        exact hstep a (Nat.lt_of_succ_le hb)
    | @step m _ ih =>
        intro hm
        exact lt_trans (ih (Nat.le_of_succ_le hm)) (hstep m (Nat.lt_of_succ_le hm))
  exact hlt i.1 j.1 hij (Nat.le_of_lt_succ j.2)

private lemma tuple_len_add_one_le_bettiSum
    (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (N : ℕ)
    (h1 : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j))
    (hvan : ∀ d : ℕ, N < d → 𝒜 d = ⊥)
    (hfin : ∀ d : ℕ, d ≤ N → Module.Finite k (𝒜 d))
    {r : ℕ} (d : Fin r → ℕ) (a : Fin r → A)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, a i ∈ 𝒜 (d i))
    (hprod : (List.ofFn a).prod ≠ 0) :
    r + 1 ≤ bettiSum k 𝒜 N := by
  let f : Fin (r + 1) → ℕ := fun j => ((List.ofFn d).take j.1).sum
  have hf_inj : Function.Injective f := (sum_take_strictMono d hd).injective
  have hf_le : ∀ j : Fin (r + 1), f j ≤ N := by
    intro j
    by_contra hgt
    push Not at hgt
    have hmem : ((List.ofFn a).take j.1).prod ∈ 𝒜 (f j) :=
      prod_take_mem_graded 𝒜 h1 hmul d a ha j.1 (Nat.le_of_lt_succ j.2)
    rw [hvan (f j) hgt] at hmem
    exact prod_take_ne_zero a hprod j.1 ((Submodule.mem_bot k).mp hmem)
  have hf_pos : ∀ j : Fin (r + 1), 1 ≤ Module.finrank k (𝒜 (f j)) := by
    intro j
    have : Module.Finite k (𝒜 (f j)) := hfin (f j) (hf_le j)
    have hmem : ((List.ofFn a).take j.1).prod ∈ 𝒜 (f j) :=
      prod_take_mem_graded 𝒜 h1 hmul d a ha j.1 (Nat.le_of_lt_succ j.2)
    have hne : (⟨((List.ofFn a).take j.1).prod, hmem⟩ : 𝒜 (f j)) ≠ 0 := by
      intro h0
      exact prod_take_ne_zero a hprod j.1 (congrArg Subtype.val h0)
    have : Nontrivial (𝒜 (f j)) := ⟨⟨⟨_, hmem⟩, 0, hne⟩⟩
    exact Module.finrank_pos
  let T : Finset ℕ := Finset.univ.image f
  have hT_sub : T ⊆ Finset.range (N + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_le j))
  have hT_card : T.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  calc
    r + 1 = ∑ _x ∈ T, 1 := by simp [hT_card]
    _ ≤ ∑ x ∈ T, Module.finrank k (𝒜 x) := by
        apply Finset.sum_le_sum
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact hf_pos j
    _ ≤ ∑ x ∈ Finset.range (N + 1), Module.finrank k (𝒜 x) :=
        Finset.sum_le_sum_of_subset hT_sub
    _ = bettiSum k 𝒜 N := rfl

private lemma cupLength_add_one_le_bettiSum
    (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (N : ℕ)
    (h1 : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j))
    (hvan : ∀ d : ℕ, N < d → 𝒜 d = ⊥)
    (hfin : ∀ d : ℕ, d ≤ N → Module.Finite k (𝒜 d))
    (h1ne : (1 : A) ≠ 0) :
    cupLength k 𝒜 + 1 ≤ (bettiSum k 𝒜 N : ℕ∞) := by
  have hBpos : 1 ≤ bettiSum k 𝒜 N :=
    tuple_len_add_one_le_bettiSum k A 𝒜 N h1 hmul hvan hfin
      (r := 0) Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (by simpa using h1ne)
  have hcl : cupLength k 𝒜 ≤ ((bettiSum k 𝒜 N - 1 : ℕ) : ℕ∞) := by
    apply sSup_le
    rintro n ⟨r, rfl, d, a, hd, ha, hprod⟩
    have hr := tuple_len_add_one_le_bettiSum k A 𝒜 N h1 hmul hvan hfin d a hd ha hprod
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hr)
  calc
    cupLength k 𝒜 + 1 ≤ ((bettiSum k 𝒜 N - 1 : ℕ) : ℕ∞) + 1 := add_le_add hcl le_rfl
    _ = ((bettiSum k 𝒜 N - 1 + 1 : ℕ) : ℕ∞) := by norm_cast
    _ = (bettiSum k 𝒜 N : ℕ∞) := by rw [Nat.sub_add_cancel hBpos]

/-! ### Part 2: Universal inequality `cupLength + 1 ≤ lsCat` -/

private lemma prod_take_mem_vanish {X : Type*} {R : Type*} [CommRing R] {A : Type*}
    [Ring A] [Algebra R A] (vanish : Set X → Submodule R A)
    (hprod : ∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V))
    (L : List (Set X)) {r : ℕ} (a : Fin r → A) (hle : L.length ≤ r)
    (hmem : ∀ j : Fin L.length, a ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ ∈ vanish L[j.1]) :
    ∀ t : ℕ, 1 ≤ t → (ht : t ≤ L.length) →
      ((List.ofFn a).take t).prod ∈ vanish (⋃ j : Fin t, L[j.1]'(Nat.lt_of_lt_of_le j.2 ht)) := by
  intro t
  induction t with
  | zero =>
      intro h1 _
      omega
  | succ t ih =>
      intro _ ht
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · have h0lt : 0 < r := Nat.lt_of_lt_of_le ht hle
        have htake : (List.ofFn a).take 1 = [a ⟨0, h0lt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [h0lt])]
          simp
        rw [htake, List.prod_singleton]
        have hunion : (⋃ j : Fin 1, L[j.1]'(Nat.lt_of_lt_of_le j.2 ht)) = L[0]'ht := by
          ext x
          simp
        rw [hunion]
        exact hmem ⟨0, ht⟩
      · have htlt : t < L.length := Nat.lt_of_succ_le ht
        have htr : t < r := Nat.lt_of_lt_of_le htlt hle
        have htake : (List.ofFn a).take (t + 1) =
            (List.ofFn a).take t ++ [a ⟨t, htr⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [htr])]
          simp
        rw [htake, List.prod_append, List.prod_singleton]
        have hunion : (⋃ j : Fin (t + 1), L[j.1]'(Nat.lt_of_lt_of_le j.2 ht)) =
            (⋃ j : Fin t, L[j.1]'(Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt htlt))) ∪ L[t]'htlt := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨⟨k, hk⟩, hxk⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkt | rfl
            · exact Or.inl ⟨⟨k, hkt⟩, hxk⟩
            · exact Or.inr hxk
          · rintro (⟨⟨k, hk⟩, hxk⟩ | hxt)
            · exact ⟨⟨k, Nat.lt_succ_of_lt hk⟩, hxk⟩
            · exact ⟨⟨t, Nat.lt_succ_self t⟩, hxt⟩
        rw [hunion]
        exact hprod _ _ _ (ih htpos (Nat.le_of_lt htlt)) _ (hmem ⟨t, htlt⟩)

private lemma cupLength_add_one_le_lsCat
    (X : Type*) [TopologicalSpace X] [Nonempty X]
    (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) (vanish : Set X → Submodule R A)
    (hnull : ∀ U : Set X, IsOpen U →
      (∃ x₀ : X, ContinuousMap.Homotopic
        ⟨(Subtype.val : U → X), continuous_subtype_val⟩
        (ContinuousMap.const U x₀)) →
      ∀ d : ℕ, 0 < d → 𝒜 d ≤ vanish U)
    (hprod : ∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V))
    (huniv : vanish Set.univ = ⊥) :
    cupLength R 𝒜 + 1 ≤ lsCat X := by
  apply le_sInf
  rintro c ⟨U, hcov, hopen, hcontr, rfl⟩
  have hUpos : 1 ≤ U.card := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx : x₀ ∈ (⋃ u ∈ U, u) := by
      rw [hcov]
      trivial
    rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, _⟩
    exact Finset.one_le_card.mpr ⟨u, hu⟩
  have hcl : cupLength R 𝒜 ≤ ((U.card - 1 : ℕ) : ℕ∞) := by
    apply sSup_le
    rintro n ⟨r, rfl, d, a, hd, ha, hne⟩
    have hrlt : r < U.card := by
      by_contra hge
      push Not at hge
      let L : List (Set X) := U.toList
      have hLlen : L.length = U.card := Finset.length_toList U
      have hle : L.length ≤ r := by omega
      have hmem : ∀ j : Fin L.length,
          a ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ ∈ vanish L[j.1] := by
        intro j
        have huU : L[j.1] ∈ U := Finset.mem_toList.mp (List.getElem_mem j.2)
        exact hnull L[j.1] (hopen L[j.1] huU) (hcontr L[j.1] huU) _ (hd _) (ha _)
      have hLpos : 1 ≤ L.length := by omega
      have hvanL : ((List.ofFn a).take L.length).prod ∈
          vanish (⋃ j : Fin L.length, L[j.1]) :=
        prod_take_mem_vanish vanish hprod L a hle hmem L.length hLpos le_rfl
      have hunion : (⋃ j : Fin L.length, L[j.1]) = Set.univ := by
        rw [← hcov]
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨j, hxj⟩
          exact ⟨L[j.1], Finset.mem_toList.mp (List.getElem_mem j.2), hxj⟩
        · rintro ⟨u, hu, hxu⟩
          have huL : u ∈ L := Finset.mem_toList.mpr hu
          rcases List.getElem_of_mem huL with ⟨k, hk, rfl⟩
          exact ⟨⟨k, hk⟩, hxu⟩
      rw [hunion, huniv] at hvanL
      exact prod_take_ne_zero a hne L.length ((Submodule.mem_bot R).mp hvanL)
    exact_mod_cast Nat.le_sub_one_of_lt hrlt
  calc
    cupLength R 𝒜 + 1 ≤ ((U.card - 1 : ℕ) : ℕ∞) + 1 := add_le_add hcl le_rfl
    _ = ((U.card - 1 + 1 : ℕ) : ℕ∞) := by norm_cast
    _ = (U.card : ℕ∞) := by rw [Nat.sub_add_cancel hUpos]

/-! ### Part 3: Lusternik–Schnirelmann category of unit spheres `S^n` -/

private lemma lsCat_sphere_le_two (n : ℕ) :
    lsCat (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤ 2 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0]
  have he0_mem : e0 ∈ S := by
    simp [S, he0_norm]
  have hme0_mem : -e0 ∈ S := by
    simp [S, he0_norm]
  let pPos : S := ⟨e0, he0_mem⟩
  let pNeg : S := ⟨-e0, hme0_mem⟩
  let Upos : Set S := { x : S | (-1 / 2 : ℝ) < x.1 i0 }
  let Uneg : Set S := { x : S | x.1 i0 < (1 / 2 : ℝ) }
  have hcoord_cont : Continuous (fun x : S => x.1 i0) :=
    (EuclideanSpace.proj i0).continuous.comp continuous_subtype_val
  have hUpos_open : IsOpen Upos := isOpen_lt continuous_const hcoord_cont
  have hUneg_open : IsOpen Uneg := isOpen_lt hcoord_cont continuous_const
  have hUpos_contr : ContinuousMap.Homotopic
      ⟨(Subtype.val : Upos → S), continuous_subtype_val⟩
      (ContinuousMap.const Upos pPos) := by
    let seg : unitInterval × Upos → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun p => (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • e0
    have hseg_ne : ∀ p : unitInterval × Upos, seg p ≠ 0 := by
      intro ⟨t, x⟩ h0
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hxnorm : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2
      have heq : (1 - (t : ℝ)) • x.1.1 = -((t : ℝ) • e0) :=
        eq_neg_of_add_eq_zero_left h0
      have hnorm_eq : ‖(1 - (t : ℝ)) • x.1.1‖ = ‖-((t : ℝ) • e0)‖ :=
        congrArg norm heq
      rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          Real.norm_of_nonneg ht0, hxnorm, he0_norm, mul_one, mul_one] at hnorm_eq
      have ht_half : (t : ℝ) = 1 / 2 := by linarith
      have hcoord : seg (t, x) i0 = 0 := by
        rw [h0]
        rfl
      have hcoord' : (1 - (t : ℝ)) * x.1.1 i0 + (t : ℝ) * 1 = 0 := by
        simpa [seg, e0, PiLp.single_apply] using hcoord
      rw [ht_half] at hcoord'
      have hxgt : (-1 / 2 : ℝ) < x.1.1 i0 := x.2
      linarith
    have hseg_cont : Continuous seg := by
      have h1 : Continuous (fun p : unitInterval × Upos => (1 - (p.1 : ℝ)) • p.2.1.1) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      have h2 : Continuous (fun p : unitInterval × Upos => (p.1 : ℝ) • e0) :=
        (continuous_subtype_val.comp continuous_fst).smul continuous_const
      exact h1.add h2
    have hnorm_ne : ∀ p : unitInterval × Upos, ‖seg p‖ ≠ 0 :=
      fun p => norm_ne_zero_iff.mpr (hseg_ne p)
    have htoS : ∀ p : unitInterval × Upos, (‖seg p‖⁻¹ • seg p) ∈ S := by
      intro p
      simp [S, norm_smul, inv_mul_cancel₀ (hnorm_ne p)]
    refine ⟨{
      toFun := fun p => ⟨‖seg p‖⁻¹ • seg p, htoS p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ htoS
        exact (hseg_cont.norm.inv₀ hnorm_ne).smul hseg_cont
      map_zero_left := fun x => by
        apply Subtype.ext
        have hxnorm : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2
        simp [seg, hxnorm]
      map_one_left := fun x => by
        apply Subtype.ext
        simp [seg, pPos, he0_norm]
    }⟩
  have hUneg_contr : ContinuousMap.Homotopic
      ⟨(Subtype.val : Uneg → S), continuous_subtype_val⟩
      (ContinuousMap.const Uneg pNeg) := by
    let seg : unitInterval × Uneg → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun p => (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (-e0)
    have hseg_ne : ∀ p : unitInterval × Uneg, seg p ≠ 0 := by
      intro ⟨t, x⟩ h0
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hxnorm : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2
      have heq : (1 - (t : ℝ)) • x.1.1 = -((t : ℝ) • (-e0)) :=
        eq_neg_of_add_eq_zero_left h0
      have hnorm_eq : ‖(1 - (t : ℝ)) • x.1.1‖ = ‖-((t : ℝ) • (-e0))‖ :=
        congrArg norm heq
      rw [norm_smul, norm_neg, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          Real.norm_of_nonneg ht0, hxnorm, he0_norm, mul_one, mul_one] at hnorm_eq
      have ht_half : (t : ℝ) = 1 / 2 := by linarith
      have hcoord : seg (t, x) i0 = 0 := by
        rw [h0]
        rfl
      have hcoord' : (1 - (t : ℝ)) * x.1.1 i0 + (t : ℝ) * (-1) = 0 := by
        simpa [seg, e0, PiLp.single_apply] using hcoord
      rw [ht_half] at hcoord'
      have hxlt : x.1.1 i0 < (1 / 2 : ℝ) := x.2
      linarith
    have hseg_cont : Continuous seg := by
      have h1 : Continuous (fun p : unitInterval × Uneg => (1 - (p.1 : ℝ)) • p.2.1.1) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      have h2 : Continuous (fun p : unitInterval × Uneg => (p.1 : ℝ) • (-e0)) :=
        (continuous_subtype_val.comp continuous_fst).smul continuous_const
      exact h1.add h2
    have hnorm_ne : ∀ p : unitInterval × Uneg, ‖seg p‖ ≠ 0 :=
      fun p => norm_ne_zero_iff.mpr (hseg_ne p)
    have htoS : ∀ p : unitInterval × Uneg, (‖seg p‖⁻¹ • seg p) ∈ S := by
      intro p
      simp [S, norm_smul, inv_mul_cancel₀ (hnorm_ne p)]
    refine ⟨{
      toFun := fun p => ⟨‖seg p‖⁻¹ • seg p, htoS p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ htoS
        exact (hseg_cont.norm.inv₀ hnorm_ne).smul hseg_cont
      map_zero_left := fun x => by
        apply Subtype.ext
        have hxnorm : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2
        simp [seg, hxnorm]
      map_one_left := fun x => by
        apply Subtype.ext
        simp [seg, pNeg, he0_norm]
    }⟩
  let U : Finset (Set S) := {Upos, Uneg}
  have hcov : (⋃ u ∈ U, u) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases lt_or_ge (x.1 i0) (1 / 2 : ℝ) with hlt | hge
    · exact ⟨Uneg, by simp [U], hlt⟩
    · refine ⟨Upos, by simp [U], ?_⟩
      show (-1 / 2 : ℝ) < x.1 i0
      linarith
  have hopen : ∀ u ∈ U, IsOpen u := by
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hUpos_open
    · exact hUneg_open
  have hcontr : ∀ u ∈ U, ∃ x₀ : S,
      ContinuousMap.Homotopic
        ⟨(Subtype.val : u → S), continuous_subtype_val⟩
        (ContinuousMap.const u x₀) := by
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨pPos, hUpos_contr⟩
    · exact ⟨pNeg, hUneg_contr⟩
  have hmem : (U.card : ℕ∞) ∈
      { (V.card : ℕ∞) | (V : Finset (Set S))
        (_ : (⋃ u ∈ V, u) = Set.univ)
        (_ : ∀ u ∈ V, IsOpen u)
        (_ : ∀ u ∈ V, ∃ x₀ : S,
          ContinuousMap.Homotopic
            ⟨(Subtype.val : u → S), continuous_subtype_val⟩
            (ContinuousMap.const u x₀)) } :=
    ⟨U, hcov, hopen, hcontr, rfl⟩
  calc
    lsCat S ≤ (U.card : ℕ∞) := sInf_le hmem
    _ ≤ 2 := by
        have hcard : U.card ≤ 2 := Finset.card_le_two
        exact_mod_cast hcard

/-! ### Part 4: Closed orientable surface cohomology algebra `H*(Σ_g; ℚ)` -/

private lemma sympVec_zero (g : ℕ) : sympVec g 0 = 0 := by
  ext i
  simp [sympVec]

private lemma sympVec_add (g : ℕ) (v₁ v₂ : Fin (2 * g) → ℚ) :
    sympVec g (v₁ + v₂) = sympVec g v₁ + sympVec g v₂ := by
  ext i
  simp only [sympVec, Pi.add_apply]
  split_ifs <;> ring

private lemma sympVec_smul (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) :
    sympVec g (c • v) = c • sympVec g v := by
  ext i
  simp only [sympVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma surfMat_zero (g : ℕ) :
    surfMat g 0 0 0 = (0 : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) := by
  ext i j
  simp [surfMat, sympVec_zero]

private lemma surfMat_one (g : ℕ) :
    surfMat g 1 0 0 = (1 : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) := by
  ext i j
  simp only [surfMat, Matrix.of_apply, Matrix.one_apply, Pi.zero_apply, sympVec_zero]
  split_ifs <;> try rfl
  all_goals
    simp only [Fin.ext_iff] at *
    omega

private lemma surfMat_add (g : ℕ) (c₁ c₂ : ℚ) (v₁ v₂ : Fin (2 * g) → ℚ) (z₁ z₂ : ℚ) :
    surfMat g c₁ v₁ z₁ + surfMat g c₂ v₂ z₂ = surfMat g (c₁ + c₂) (v₁ + v₂) (z₁ + z₂) := by
  ext i j
  simp only [Matrix.add_apply, surfMat, Matrix.of_apply, Pi.add_apply, sympVec_add]
  split_ifs <;> ring

private lemma surfMat_smul (g : ℕ) (r c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ) :
    r • surfMat g c v z = surfMat g (r * c) (r • v) (r * z) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, surfMat, Matrix.of_apply, Pi.smul_apply, sympVec_smul]
  split_ifs <;> ring

private lemma surfMat_mul (g : ℕ) (c₁ c₂ : ℚ) (v₁ v₂ : Fin (2 * g) → ℚ) (z₁ z₂ : ℚ) :
    surfMat g c₁ v₁ z₁ * surfMat g c₂ v₂ z₂ =
      surfMat g (c₁ * c₂) (c₁ • v₂ + c₂ • v₁)
        (c₁ * z₂ + z₁ * c₂ + ∑ m : Fin (2 * g), v₁ m * sympVec g v₂ m) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [surfMat, Matrix.of_apply]
  by_cases hi0 : i.1 = 0
  · by_cases hj0 : j.1 = 0
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * g + 2))]
      · simp [hi0, hj0]
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
        simp [hj0, hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hjtop : j.1 = 2 * g + 1
      · have hsplit :
            ∑ k : Fin (2 * g + 2),
              (if i.1 = 0 ∧ k.1 = 0 then c₁
                else if i.1 = 2 * g + 1 ∧ k.1 = 2 * g + 1 then c₁
                else if i.1 = 0 ∧ k.1 = 2 * g + 1 then z₁
                else if h : i.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ 2 * g then v₁ ⟨k.1 - 1, by omega⟩
                else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ k.1 = 2 * g + 1 then
                  sympVec g v₁ ⟨i.1 - 1, by omega⟩
                else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = k.1 then c₁
                else 0) *
              (if k.1 = 0 ∧ j.1 = 0 then c₂
                else if k.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
                else if k.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
                else if h : k.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then v₂ ⟨j.1 - 1, by omega⟩
                else if h : 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                  sympVec g v₂ ⟨k.1 - 1, by omega⟩
                else if 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ k.1 = j.1 then c₂
                else 0) =
            c₁ * z₂ + z₁ * c₂ + ∑ m : Fin (2 * g), v₁ m * sympVec g v₂ m := by
          rw [Fin.sum_univ_succ]
          have h0 :
              (if i.1 = 0 ∧ (0 : Fin (2 * g + 2)).1 = 0 then c₁
                else if i.1 = 2 * g + 1 ∧ (0 : Fin (2 * g + 2)).1 = 2 * g + 1 then c₁
                else if i.1 = 0 ∧ (0 : Fin (2 * g + 2)).1 = 2 * g + 1 then z₁
                else if h : i.1 = 0 ∧ 1 ≤ (0 : Fin (2 * g + 2)).1 ∧ (0 : Fin (2 * g + 2)).1 ≤ 2 * g then
                  v₁ ⟨(0 : Fin (2 * g + 2)).1 - 1, by omega⟩
                else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ (0 : Fin (2 * g + 2)).1 = 2 * g + 1 then
                  sympVec g v₁ ⟨i.1 - 1, by omega⟩
                else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = (0 : Fin (2 * g + 2)).1 then c₁
                else 0) *
              (if (0 : Fin (2 * g + 2)).1 = 0 ∧ j.1 = 0 then c₂
                else if (0 : Fin (2 * g + 2)).1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
                else if (0 : Fin (2 * g + 2)).1 = 0 ∧ j.1 = 2 * g + 1 then z₂
                else if h : (0 : Fin (2 * g + 2)).1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then
                  v₂ ⟨j.1 - 1, by omega⟩
                else if h : 1 ≤ (0 : Fin (2 * g + 2)).1 ∧ (0 : Fin (2 * g + 2)).1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                  sympVec g v₂ ⟨(0 : Fin (2 * g + 2)).1 - 1, by omega⟩
                else if 1 ≤ (0 : Fin (2 * g + 2)).1 ∧ (0 : Fin (2 * g + 2)).1 ≤ 2 * g ∧ (0 : Fin (2 * g + 2)).1 = j.1 then c₂
                else 0) = c₁ * z₂ := by
            simp [hi0, hjtop]
          rw [h0, Fin.sum_univ_castSucc]
          have hlast :
              (if i.1 = 0 ∧ (Fin.last (2 * g)).succ.1 = 0 then c₁
                else if i.1 = 2 * g + 1 ∧ (Fin.last (2 * g)).succ.1 = 2 * g + 1 then c₁
                else if i.1 = 0 ∧ (Fin.last (2 * g)).succ.1 = 2 * g + 1 then z₁
                else if h : i.1 = 0 ∧ 1 ≤ (Fin.last (2 * g)).succ.1 ∧ (Fin.last (2 * g)).succ.1 ≤ 2 * g then
                  v₁ ⟨(Fin.last (2 * g)).succ.1 - 1, by omega⟩
                else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ (Fin.last (2 * g)).succ.1 = 2 * g + 1 then
                  sympVec g v₁ ⟨i.1 - 1, by omega⟩
                else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = (Fin.last (2 * g)).succ.1 then c₁
                else 0) *
              (if (Fin.last (2 * g)).succ.1 = 0 ∧ j.1 = 0 then c₂
                else if (Fin.last (2 * g)).succ.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
                else if (Fin.last (2 * g)).succ.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
                else if h : (Fin.last (2 * g)).succ.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then
                  v₂ ⟨j.1 - 1, by omega⟩
                else if h : 1 ≤ (Fin.last (2 * g)).succ.1 ∧ (Fin.last (2 * g)).succ.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                  sympVec g v₂ ⟨(Fin.last (2 * g)).succ.1 - 1, by omega⟩
                else if 1 ≤ (Fin.last (2 * g)).succ.1 ∧ (Fin.last (2 * g)).succ.1 ≤ 2 * g ∧ (Fin.last (2 * g)).succ.1 = j.1 then c₂
                else 0) = z₁ * c₂ := by
            simp [hi0, hjtop]
          rw [hlast]
          have hmid :
              ∑ m : Fin (2 * g),
                (if i.1 = 0 ∧ m.castSucc.succ.1 = 0 then c₁
                  else if i.1 = 2 * g + 1 ∧ m.castSucc.succ.1 = 2 * g + 1 then c₁
                  else if i.1 = 0 ∧ m.castSucc.succ.1 = 2 * g + 1 then z₁
                  else if h : i.1 = 0 ∧ 1 ≤ m.castSucc.succ.1 ∧ m.castSucc.succ.1 ≤ 2 * g then
                    v₁ ⟨m.castSucc.succ.1 - 1, by omega⟩
                  else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ m.castSucc.succ.1 = 2 * g + 1 then
                    sympVec g v₁ ⟨i.1 - 1, by omega⟩
                  else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = m.castSucc.succ.1 then c₁
                  else 0) *
                (if m.castSucc.succ.1 = 0 ∧ j.1 = 0 then c₂
                  else if m.castSucc.succ.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
                  else if m.castSucc.succ.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
                  else if h : m.castSucc.succ.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then
                    v₂ ⟨j.1 - 1, by omega⟩
                  else if h : 1 ≤ m.castSucc.succ.1 ∧ m.castSucc.succ.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                    sympVec g v₂ ⟨m.castSucc.succ.1 - 1, by omega⟩
                  else if 1 ≤ m.castSucc.succ.1 ∧ m.castSucc.succ.1 ≤ 2 * g ∧ m.castSucc.succ.1 = j.1 then c₂
                  else 0) =
              ∑ m : Fin (2 * g), v₁ m * sympVec g v₂ m := by
            apply Finset.sum_congr rfl
            intro m _
            have hmne : m.1 ≠ 2 * g := by omega
            simp [hi0, hjtop, hmne]
          rw [hmid]
          ring
        rw [hsplit]
        simp [hi0, hjtop]
      · have hj1 : 1 ≤ j.1 := by omega
        have hj2 : j.1 ≤ 2 * g := by omega
        have hsum :
            ∑ k : Fin (2 * g + 2),
              (if i.1 = 0 ∧ k.1 = 0 then c₁
                else if i.1 = 2 * g + 1 ∧ k.1 = 2 * g + 1 then c₁
                else if i.1 = 0 ∧ k.1 = 2 * g + 1 then z₁
                else if h : i.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ 2 * g then v₁ ⟨k.1 - 1, by omega⟩
                else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ k.1 = 2 * g + 1 then
                  sympVec g v₁ ⟨i.1 - 1, by omega⟩
                else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = k.1 then c₁
                else 0) *
              (if k.1 = 0 ∧ j.1 = 0 then c₂
                else if k.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
                else if k.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
                else if h : k.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then v₂ ⟨j.1 - 1, by omega⟩
                else if h : 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                  sympVec g v₂ ⟨k.1 - 1, by omega⟩
                else if 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ k.1 = j.1 then c₂
                else 0) =
            c₁ * v₂ ⟨j.1 - 1, by omega⟩ + v₁ ⟨j.1 - 1, by omega⟩ * c₂ := by
          let s : Finset (Fin (2 * g + 2)) := {⟨0, by omega⟩, j}
          have hsub : ∀ k ∈ Finset.univ, k ∉ s →
              (if i.1 = 0 ∧ k.1 = 0 then c₁
                else if i.1 = 2 * g + 1 ∧ k.1 = 2 * g + 1 then c₁
                else if i.1 = 0 ∧ k.1 = 2 * g + 1 then z₁
                else if h : i.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ 2 * g then v₁ ⟨k.1 - 1, by omega⟩
                else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ k.1 = 2 * g + 1 then
                  sympVec g v₁ ⟨i.1 - 1, by omega⟩
                else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = k.1 then c₁
                else 0) *
              (if k.1 = 0 ∧ j.1 = 0 then c₂
                else if k.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
                else if k.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
                else if h : k.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then v₂ ⟨j.1 - 1, by omega⟩
                else if h : 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                  sympVec g v₂ ⟨k.1 - 1, by omega⟩
                else if 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ k.1 = j.1 then c₂
                else 0) = 0 := by
            intro k _ hk
            simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hk0 : k.1 ≠ 0 := fun h => hk.1 (Fin.ext h)
            have hkj : k.1 ≠ j.1 := fun h => hk.2 (Fin.ext h)
            simp [hj0, hjtop, hk0, hkj]
          rw [← Finset.sum_subset (Finset.subset_univ s) hsub]
          have hne : (⟨0, by omega⟩ : Fin (2 * g + 2)) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
          rw [Finset.sum_pair hne]
          simp [hi0, hj0, hjtop, hj1, hj2]
        rw [hsum]
        simp [hi0, hj0, hjtop, hj1, hj2]
        ring
  · by_cases hitop : i.1 = 2 * g + 1
    · by_cases hjtop : j.1 = 2 * g + 1
      · rw [Finset.sum_eq_single (⟨2 * g + 1, by omega⟩ : Fin (2 * g + 2))]
        · simp [hitop, hjtop]
        · intro k _ hk
          have hkt : k.1 ≠ 2 * g + 1 := fun h => hk (Fin.ext h)
          simp [hitop, hkt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : ∀ k ∈ (Finset.univ : Finset (Fin (2 * g + 2))),
            (if i.1 = 0 ∧ k.1 = 0 then c₁
              else if i.1 = 2 * g + 1 ∧ k.1 = 2 * g + 1 then c₁
              else if i.1 = 0 ∧ k.1 = 2 * g + 1 then z₁
              else if h : i.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ 2 * g then v₁ ⟨k.1 - 1, by omega⟩
              else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ k.1 = 2 * g + 1 then
                sympVec g v₁ ⟨i.1 - 1, by omega⟩
              else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = k.1 then c₁
              else 0) *
            (if k.1 = 0 ∧ j.1 = 0 then c₂
              else if k.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
              else if k.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
              else if h : k.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then v₂ ⟨j.1 - 1, by omega⟩
              else if h : 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                sympVec g v₂ ⟨k.1 - 1, by omega⟩
              else if 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ k.1 = j.1 then c₂
              else 0) = 0 := by
          intro k _
          by_cases hkt : k.1 = 2 * g + 1
          · simp [hitop, hjtop, hkt]
          · simp [hitop, hkt]
        rw [Finset.sum_eq_zero h0]
        simp [hitop, hjtop]
    · have hi1 : 1 ≤ i.1 := by omega
      have hi2 : i.1 ≤ 2 * g := by omega
      by_cases hjtop : j.1 = 2 * g + 1
      · let s : Finset (Fin (2 * g + 2)) := {i, ⟨2 * g + 1, by omega⟩}
        have hsub : ∀ k ∈ Finset.univ, k ∉ s →
            (if i.1 = 0 ∧ k.1 = 0 then c₁
              else if i.1 = 2 * g + 1 ∧ k.1 = 2 * g + 1 then c₁
              else if i.1 = 0 ∧ k.1 = 2 * g + 1 then z₁
              else if h : i.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ 2 * g then v₁ ⟨k.1 - 1, by omega⟩
              else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ k.1 = 2 * g + 1 then
                sympVec g v₁ ⟨i.1 - 1, by omega⟩
              else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = k.1 then c₁
              else 0) *
            (if k.1 = 0 ∧ j.1 = 0 then c₂
              else if k.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
              else if k.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
              else if h : k.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then v₂ ⟨j.1 - 1, by omega⟩
              else if h : 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                sympVec g v₂ ⟨k.1 - 1, by omega⟩
              else if 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ k.1 = j.1 then c₂
              else 0) = 0 := by
          intro k _ hk
          simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hki : i.1 ≠ k.1 := fun h => hk.1 (Fin.ext h.symm)
          have hkt : k.1 ≠ 2 * g + 1 := fun h => hk.2 (Fin.ext h)
          simp [hi0, hitop, hki, hkt]
        rw [← Finset.sum_subset (Finset.subset_univ s) hsub]
        have hne : i ≠ ⟨2 * g + 1, by omega⟩ := fun h => hitop (congrArg Fin.val h)
        rw [Finset.sum_pair hne]
        simp [hi0, hitop, hi1, hi2, hjtop, sympVec_add, sympVec_smul]
        ring
      · by_cases hij : i.1 = j.1
        · have hj0 : j.1 ≠ 0 := by omega
          have hj1 : 1 ≤ j.1 := by omega
          have hj2 : j.1 ≤ 2 * g := by omega
          have hj0' : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
          rw [Finset.sum_eq_single i]
          · simp [hj0', hj1, hj2, hjtop, hij]
          · intro k _ hk
            have hki : i.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
            by_cases hkt : k.1 = 2 * g + 1
            · simp [hi0, hitop, hjtop, hkt]
            · simp [hi0, hitop, hki, hkt]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : ∀ k ∈ (Finset.univ : Finset (Fin (2 * g + 2))),
              (if i.1 = 0 ∧ k.1 = 0 then c₁
                else if i.1 = 2 * g + 1 ∧ k.1 = 2 * g + 1 then c₁
                else if i.1 = 0 ∧ k.1 = 2 * g + 1 then z₁
                else if h : i.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ 2 * g then v₁ ⟨k.1 - 1, by omega⟩
                else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ k.1 = 2 * g + 1 then
                  sympVec g v₁ ⟨i.1 - 1, by omega⟩
                else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = k.1 then c₁
                else 0) *
              (if k.1 = 0 ∧ j.1 = 0 then c₂
                else if k.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c₂
                else if k.1 = 0 ∧ j.1 = 2 * g + 1 then z₂
                else if h : k.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then v₂ ⟨j.1 - 1, by omega⟩
                else if h : 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then
                  sympVec g v₂ ⟨k.1 - 1, by omega⟩
                else if 1 ≤ k.1 ∧ k.1 ≤ 2 * g ∧ k.1 = j.1 then c₂
                else 0) = 0 := by
            intro k _
            by_cases hki : i.1 = k.1
            · simp [hi0, hitop, hjtop, ← hki, hij]
            · by_cases hkt : k.1 = 2 * g + 1
              · simp [hi0, hitop, hjtop, hkt]
              · simp [hi0, hitop, hki, hkt]
          rw [Finset.sum_eq_zero h0]
          simp [hi0, hitop, hi1, hi2, hjtop, hij]

private lemma surfPiece_one_mem_iff (g : ℕ)
    (M : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) :
    M ∈ surfPiece g 1 ↔ ∃ v : Fin (2 * g) → ℚ, M = surfMat g 0 v 0 := by
  let f : (Fin (2 * g) → ℚ) →ₗ[ℚ] Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ :=
    { toFun := fun v => surfMat g 0 v 0
      map_add' := fun v₁ v₂ => by simpa using (surfMat_add g 0 0 v₁ v₂ 0 0).symm
      map_smul' := fun r v => by simpa using (surfMat_smul g r 0 v 0).symm }
  have hrange : surfPiece g 1 = LinearMap.range f := by
    simp only [surfPiece]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨v, rfl⟩
  rw [hrange]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩

private lemma surfPiece_mul (g : ℕ) :
    ∀ i j : ℕ, ∀ a ∈ surfPiece g i, ∀ b ∈ surfPiece g j, a * b ∈ surfPiece g (i + j) := by
  intro i j a ha b hb
  match i, j with
  | 0, 0 =>
      simp only [surfPiece, Submodule.mem_span_singleton] at ha hb ⊢
      rcases ha with ⟨r, rfl⟩
      rcases hb with ⟨s, rfl⟩
      refine ⟨r * s, ?_⟩
      rw [smul_mul_smul_comm, surfMat_one, mul_one]
  | 0, 1 =>
      simp only [surfPiece, Submodule.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [surfPiece_one_mem_iff] at hb ⊢
      rcases hb with ⟨v, rfl⟩
      refine ⟨r • v, ?_⟩
      rw [smul_mul_assoc, surfMat_one, one_mul, surfMat_smul]
      simp
  | 0, 2 =>
      simp only [surfPiece, Submodule.mem_span_singleton] at ha hb ⊢
      rcases ha with ⟨r, rfl⟩
      rcases hb with ⟨s, rfl⟩
      refine ⟨r * s, ?_⟩
      rw [smul_mul_smul_comm, surfMat_one, one_mul]
  | 1, 0 =>
      rw [surfPiece_one_mem_iff] at ha
      rcases ha with ⟨v, rfl⟩
      simp only [surfPiece, Submodule.mem_span_singleton] at hb
      rcases hb with ⟨s, rfl⟩
      rw [surfPiece_one_mem_iff]
      refine ⟨s • v, ?_⟩
      rw [mul_smul_comm, surfMat_one, mul_one, surfMat_smul]
      simp
  | 1, 1 =>
      rw [surfPiece_one_mem_iff] at ha hb
      rcases ha with ⟨v₁, rfl⟩
      rcases hb with ⟨v₂, rfl⟩
      simp only [surfPiece, Submodule.mem_span_singleton]
      refine ⟨∑ m : Fin (2 * g), v₁ m * sympVec g v₂ m, ?_⟩
      rw [surfMat_mul, surfMat_smul]
      simp
  | 1, 2 =>
      rw [surfPiece_one_mem_iff] at ha
      rcases ha with ⟨v, rfl⟩
      simp only [surfPiece, Submodule.mem_span_singleton] at hb
      rcases hb with ⟨s, rfl⟩
      simp only [surfPiece, Submodule.mem_bot]
      rw [mul_smul_comm, surfMat_mul]
      simp [sympVec_zero, surfMat_zero]
  | 2, 0 =>
      simp only [surfPiece, Submodule.mem_span_singleton] at ha hb ⊢
      rcases ha with ⟨r, rfl⟩
      rcases hb with ⟨s, rfl⟩
      refine ⟨r * s, ?_⟩
      rw [smul_mul_smul_comm, surfMat_one, mul_one]
  | 2, 1 =>
      simp only [surfPiece, Submodule.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [surfPiece_one_mem_iff] at hb
      rcases hb with ⟨v, rfl⟩
      simp only [surfPiece, Submodule.mem_bot]
      rw [smul_mul_assoc, surfMat_mul]
      simp [surfMat_zero]
  | 2, 2 =>
      simp only [surfPiece, Submodule.mem_span_singleton] at ha hb
      rcases ha with ⟨r, rfl⟩
      rcases hb with ⟨s, rfl⟩
      simp only [surfPiece, Submodule.mem_bot]
      rw [smul_mul_smul_comm, surfMat_mul]
      simp [surfMat_zero]
  | _ + 3, _ =>
      rw [surfPiece, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact Submodule.zero_mem _
  | _, _ + 3 =>
      rw [surfPiece, Submodule.mem_bot] at hb
      rw [hb, mul_zero]
      exact Submodule.zero_mem _

private lemma surfPiece_bettiSum (g : ℕ) :
    bettiSum ℚ (surfPiece g) 2 = 2 + 2 * g := by
  have h0ne : surfMat g 1 0 0 ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [surfMat] at this
  have h2ne : surfMat g 0 0 1 ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, by omega⟩) ⟨2 * g + 1, by omega⟩
    simp [surfMat] at this
  have hdim0 : Module.finrank ℚ (surfPiece g 0) = 1 :=
    finrank_span_singleton h0ne
  have hdim2 : Module.finrank ℚ (surfPiece g 2) = 1 :=
    finrank_span_singleton h2ne
  have hdim1 : Module.finrank ℚ (surfPiece g 1) = 2 * g := by
    let f : (Fin (2 * g) → ℚ) →ₗ[ℚ] Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ :=
      { toFun := fun v => surfMat g 0 v 0
        map_add' := fun v₁ v₂ => by simpa using (surfMat_add g 0 0 v₁ v₂ 0 0).symm
        map_smul' := fun r v => by simpa using (surfMat_smul g r 0 v 0).symm }
    have hinj : Function.Injective f := by
      intro v₁ v₂ h
      ext m
      have hm := congrFun (congrFun h ⟨0, by omega⟩) ⟨m.1 + 1, by omega⟩
      have hm_ne : m.1 ≠ 2 * g := by omega
      simpa [f, surfMat, hm_ne] using hm
    have hrange : surfPiece g 1 = LinearMap.range f := by
      ext M
      rw [surfPiece_one_mem_iff]
      simp [f, eq_comm]
    rw [hrange, ← (LinearEquiv.ofInjective f hinj).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  simp only [bettiSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
             zero_add, hdim0, hdim1, hdim2]
  omega

private lemma surfPiece_cupLength (g : ℕ) (hg : 1 ≤ g) :
    cupLength ℚ (surfPiece g) = 2 := by
  apply le_antisymm
  · apply sSup_le
    rintro n ⟨r, rfl, d, a, hd, ha, hprod⟩
    have hr : r ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have hmem := prod_take_mem_graded (surfPiece g)
        (by rw [← surfMat_one]; exact Submodule.subset_span (Set.mem_singleton _))
        (surfPiece_mul g) d a ha r le_rfl
      have hsum_ge : 3 ≤ ((List.ofFn d).take r).sum := by
        have hlen : ((List.ofFn d).take r).length = r := by simp
        have hge : ∀ x ∈ (List.ofFn d).take r, 1 ≤ x := by
          intro x hx
          have hx' : x ∈ List.ofFn d := List.mem_of_mem_take hx
          rcases List.mem_ofFn.mp hx' with ⟨i, rfl⟩
          exact hd i
        have hsum := list_length_le_sum hge
        omega
      have hbot : surfPiece g (((List.ofFn d).take r).sum) = ⊥ := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hsum_ge
        rw [hm, Nat.add_comm 3 m]
        rfl
      rw [hbot] at hmem
      have htake_all : (List.ofFn a).take r = List.ofFn a := List.take_of_length_le (by simp)
      rw [htake_all] at hmem
      exact hprod ((Submodule.mem_bot ℚ).mp hmem)
    exact_mod_cast hr
  · apply le_sSup
    let v₁ : Fin (2 * g) → ℚ := Pi.single ⟨0, by omega⟩ 1
    let v₂ : Fin (2 * g) → ℚ := Pi.single ⟨1, by omega⟩ 1
    refine ⟨2, rfl, ![1, 1], ![surfMat g 0 v₁ 0, surfMat g 0 v₂ 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i
      fin_cases i
      · exact (surfPiece_one_mem_iff g _).mpr ⟨v₁, rfl⟩
      · exact (surfPiece_one_mem_iff g _).mpr ⟨v₂, rfl⟩
    · simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
                 Matrix.cons_val_one, List.prod_cons, List.prod_nil, mul_one, surfMat_mul]
      intro h0
      have hval := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨2 * g + 1, by omega⟩
      have hsum : ∑ m : Fin (2 * g), v₁ m * sympVec g v₂ m = -1 := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * g))]
        · simp [v₁, v₂, sympVec]
        · intro m _ hm
          have : v₁ m = 0 := Pi.single_eq_of_ne hm 1
          rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [surfMat, hsum] at hval

/-! ### Part 5: Nilpotent shift matrices, `H*(ℝP^{2k+1}; ℚ)`, and `H*(ℝP^{2k+1}; 𝔽₂)` -/

private lemma shiftMat_pow_apply (R : Type*) [CommRing R] (m : ℕ) :
    ∀ d : ℕ, ∀ i j : Fin m,
      (shiftMat R m ^ d) i j = if i.1 + d = j.1 then 1 else 0 := by
  intro d
  induction d with
  | zero =>
      intro i j
      simp [Matrix.one_apply, Fin.ext_iff]
  | succ d ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases h : i.1 + (d + 1) = j.1
      · have hilt : i.1 + d < m := by omega
        have h' : i.1 + d + 1 = j.1 := by omega
        rw [Finset.sum_eq_single (⟨i.1 + d, hilt⟩ : Fin m)]
        · rw [ih]
          simp [shiftMat, h, h']
        · intro k _ hk
          rw [ih]
          have hne : i.1 + d ≠ k.1 := fun he => hk (Fin.ext he.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro k _
        rw [ih]
        by_cases hk : i.1 + d = k.1
        · have hk1 : k.1 + 1 ≠ j.1 := by omega
          simp [shiftMat, hk, hk1]
        · simp [hk]

private lemma shiftMat_pow_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    {m d : ℕ} (hd : d < m) : shiftMat R m ^ d ≠ 0 := by
  intro h0
  have h := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨d, hd⟩
  rw [shiftMat_pow_apply] at h
  simp at h

private lemma shiftMat_pow_eq_zero (R : Type*) [CommRing R] {m d : ℕ} (hd : m ≤ d) :
    shiftMat R m ^ d = 0 := by
  ext i j
  rw [shiftMat_pow_apply]
  have hne : i.1 + d ≠ j.1 := by omega
  simp [hne]

private lemma truncPolyPiece_mul (R : Type*) [CommRing R] (m : ℕ) :
    ∀ i j : ℕ, ∀ a ∈ truncPolyPiece R m i, ∀ b ∈ truncPolyPiece R m j,
      a * b ∈ truncPolyPiece R m (i + j) := by
  intro i j a ha b hb
  by_cases hi : i < m
  · by_cases hj : j < m
    · rw [truncPolyPiece, if_pos hi, Submodule.mem_span_singleton] at ha
      rw [truncPolyPiece, if_pos hj, Submodule.mem_span_singleton] at hb
      rcases ha with ⟨r, rfl⟩
      rcases hb with ⟨s, rfl⟩
      rw [smul_mul_smul_comm, ← pow_add]
      by_cases hij : i + j < m
      · rw [truncPolyPiece, if_pos hij, Submodule.mem_span_singleton]
        exact ⟨r * s, rfl⟩
      · rw [shiftMat_pow_eq_zero R (Nat.le_of_not_lt hij), smul_zero]
        exact Submodule.zero_mem _
    · rw [truncPolyPiece, if_neg hj, Submodule.mem_bot] at hb
      rw [hb, mul_zero]
      exact Submodule.zero_mem _
  · rw [truncPolyPiece, if_neg hi, Submodule.mem_bot] at ha
    rw [ha, zero_mul]
    exact Submodule.zero_mem _

private lemma truncPolyPiece_cupLength (R : Type*) [CommRing R] [Nontrivial R]
    (m : ℕ) (hm : 1 ≤ m) :
    cupLength R (truncPolyPiece R m) = ((m - 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · apply sSup_le
    rintro n ⟨r, rfl, d, a, hd, ha, hprod⟩
    have hr : r ≤ m - 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 : Matrix (Fin m) (Fin m) R) ∈ truncPolyPiece R m 0 := by
        rw [truncPolyPiece, if_pos (by omega), pow_zero]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hmem := prod_take_mem_graded (truncPolyPiece R m) h1 (truncPolyPiece_mul R m)
        d a ha r le_rfl
      have hsum_ge : m ≤ ((List.ofFn d).take r).sum := by
        have hlen : ((List.ofFn d).take r).length = r := by simp
        have hge : ∀ x ∈ (List.ofFn d).take r, 1 ≤ x := by
          intro x hx
          have hx' : x ∈ List.ofFn d := List.mem_of_mem_take hx
          rcases List.mem_ofFn.mp hx' with ⟨i, rfl⟩
          exact hd i
        have hsum := list_length_le_sum hge
        omega
      have hbot : truncPolyPiece R m (((List.ofFn d).take r).sum) = ⊥ := by
        rw [truncPolyPiece, if_neg (by omega)]
      rw [hbot] at hmem
      have htake_all : (List.ofFn a).take r = List.ofFn a := List.take_of_length_le (by simp)
      rw [htake_all] at hmem
      exact hprod ((Submodule.mem_bot R).mp hmem)
    exact_mod_cast hr
  · apply le_sSup
    refine ⟨m - 1, rfl, fun _ => 1, fun _ => shiftMat R m, ?_, ?_, ?_⟩
    · intro _; exact Nat.zero_lt_one
    · intro _
      rcases Nat.eq_or_lt_of_le hm with rfl | hmlt
      · rename_i i; exact i.elim0
      · rw [truncPolyPiece, if_pos hmlt, pow_one]
        exact Submodule.subset_span (Set.mem_singleton _)
    · rw [List.ofFn_const, List.prod_replicate]
      exact shiftMat_pow_ne_zero R (by omega)

private lemma rpOddRatPiece_mul (k : ℕ) :
    ∀ i j : ℕ, ∀ a ∈ rpOddRatPiece k i, ∀ b ∈ rpOddRatPiece k j,
      a * b ∈ rpOddRatPiece k (i + j) := by
  intro i j a ha b hb
  by_cases hi0 : i = 0
  · subst hi0
    rw [rpOddRatPiece, if_pos rfl, pow_zero, Submodule.mem_span_singleton] at ha
    rcases ha with ⟨r, rfl⟩
    rw [zero_add, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ r hb
  · by_cases hi1 : i = 2 * k + 1
    · subst hi1
      by_cases hj0 : j = 0
      · subst hj0
        rw [rpOddRatPiece, if_pos rfl, pow_zero, Submodule.mem_span_singleton] at hb
        rcases hb with ⟨s, rfl⟩
        rw [add_zero, mul_smul_comm, mul_one]
        exact Submodule.smul_mem _ s ha
      · by_cases hj1 : j = 2 * k + 1
        · subst hj1
          rw [rpOddRatPiece, if_neg (by omega), if_pos rfl, Submodule.mem_span_singleton] at ha hb
          rcases ha with ⟨r, rfl⟩
          rcases hb with ⟨s, rfl⟩
          rw [smul_mul_smul_comm, ← pow_add, shiftMat_pow_eq_zero ℚ (by omega), smul_zero]
          exact Submodule.zero_mem _
        · rw [rpOddRatPiece, if_neg hj0, if_neg hj1, Submodule.mem_bot] at hb
          rw [hb, mul_zero]
          exact Submodule.zero_mem _
    · rw [rpOddRatPiece, if_neg hi0, if_neg hi1, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact Submodule.zero_mem _

private lemma rpOddRatPiece_bettiSum (k : ℕ) :
    bettiSum ℚ (rpOddRatPiece k) (2 * k + 1) = 2 := by
  have hdim0 : Module.finrank ℚ (rpOddRatPiece k 0) = 1 := by
    rw [rpOddRatPiece, if_pos rfl]
    exact finrank_span_singleton (shiftMat_pow_ne_zero ℚ (by omega))
  have hdim1 : Module.finrank ℚ (rpOddRatPiece k (2 * k + 1)) = 1 := by
    rw [rpOddRatPiece, if_neg (by omega), if_pos rfl]
    exact finrank_span_singleton (shiftMat_pow_ne_zero ℚ (by omega))
  have hother : ∀ d ∈ Finset.range (2 * k + 2), d ≠ 0 → d ≠ 2 * k + 1 →
      Module.finrank ℚ (rpOddRatPiece k d) = 0 := by
    intro d _ hd0 hd1
    rw [rpOddRatPiece, if_neg hd0, if_neg hd1, finrank_bot]
  let s : Finset ℕ := {0, 2 * k + 1}
  have hsub : s ⊆ Finset.range (2 * k + 2) := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ d ∈ Finset.range (2 * k + 2), d ∉ s →
      Module.finrank ℚ (rpOddRatPiece k d) = 0 := by
    intro d hd hds
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hds
    exact hother d hd hds.1 hds.2
  rw [bettiSum, ← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega), hdim0, hdim1]

private lemma rpOddRatPiece_cupLength (k : ℕ) :
    cupLength ℚ (rpOddRatPiece k) = 1 := by
  apply le_antisymm
  · apply sSup_le
    rintro n ⟨r, rfl, d, a, hd, ha, hprod⟩
    have hr : r ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rpOddRatPiece k 0 := by
        rw [rpOddRatPiece, if_pos rfl, pow_zero]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hmem := prod_take_mem_graded (rpOddRatPiece k) h1 (rpOddRatPiece_mul k)
        d a ha r le_rfl
      have hdi : ∀ i : Fin r, d i = 2 * k + 1 := by
        intro i
        by_contra hne
        have hbot : rpOddRatPiece k (d i) = ⊥ := by
          rw [rpOddRatPiece, if_neg (by have := hd i; omega), if_neg hne]
        have hai := ha i
        rw [hbot, Submodule.mem_bot] at hai
        apply hprod
        have hmemL : (0 : Matrix (Fin 2) (Fin 2) ℚ) ∈ List.ofFn a := by
          rw [← hai]
          exact List.mem_ofFn.mpr ⟨i, rfl⟩
        exact List.prod_eq_zero hmemL
      have hsum : ((List.ofFn d).take r).sum = r * (2 * k + 1) := by
        have htake_all : (List.ofFn d).take r = List.ofFn d := List.take_of_length_le (by simp)
        rw [htake_all]
        have hconst : List.ofFn d = List.replicate r (2 * k + 1) := by
          rw [← List.ofFn_const]
          congr 1
          funext i
          exact hdi i
        rw [hconst, List.sum_replicate, smul_eq_mul]
      have hbot : rpOddRatPiece k (((List.ofFn d).take r).sum) = ⊥ := by
        rw [hsum, rpOddRatPiece, if_neg (by nlinarith), if_neg (by nlinarith)]
      rw [hbot] at hmem
      have htake_all : (List.ofFn a).take r = List.ofFn a := List.take_of_length_le (by simp)
      rw [htake_all] at hmem
      exact hprod ((Submodule.mem_bot ℚ).mp hmem)
    exact_mod_cast hr
  · apply le_sSup
    refine ⟨1, rfl, fun _ => 2 * k + 1, fun _ => shiftMat ℚ 2, ?_, ?_, ?_⟩
    · intro _; exact Nat.succ_pos (2 * k)
    · intro _
      rw [rpOddRatPiece, if_neg (Nat.succ_ne_zero (2 * k)), if_pos rfl, pow_one]
      exact Submodule.subset_span (Set.mem_singleton _)
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      simpa [pow_one] using shiftMat_pow_ne_zero ℚ (m := 2) (d := 1) (by omega)

end OMA.S_mo_313067

theorem OMA.solution : type_of% @OMA.S_mo_313067.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A _ _ 𝒜 N h1 hmul hvan hfin h1ne
    exact OMA.S_mo_313067.cupLength_add_one_le_bettiSum k A 𝒜 N h1 hmul hvan hfin h1ne
  · intro X _ _ R _ A _ _ 𝒜 vanish hnull hprod huniv
    exact OMA.S_mo_313067.cupLength_add_one_le_lsCat X R A 𝒜 vanish hnull hprod huniv
  · intro n
    exact OMA.S_mo_313067.lsCat_sphere_le_two n
  · intro g hg
    refine ⟨?_, OMA.S_mo_313067.surfPiece_mul g, OMA.S_mo_313067.surfPiece_bettiSum g,
            OMA.S_mo_313067.surfPiece_cupLength g hg⟩
    rw [OMA.S_mo_313067.surfPiece, ← OMA.S_mo_313067.surfMat_one g]
    exact Submodule.subset_span (Set.mem_singleton _)
  · intro k
    have hcl2 : OMA.S_mo_313067.cupLength (ZMod 2)
        (OMA.S_mo_313067.truncPolyPiece (ZMod 2) (2 * k + 2)) = ((2 * k + 1 : ℕ) : ℕ∞) := by
      simpa using OMA.S_mo_313067.truncPolyPiece_cupLength (ZMod 2) (2 * k + 2) (by omega)
    refine ⟨?_, OMA.S_mo_313067.rpOddRatPiece_mul k, OMA.S_mo_313067.rpOddRatPiece_bettiSum k,
            OMA.S_mo_313067.rpOddRatPiece_cupLength k, hcl2, ?_⟩
    · rw [OMA.S_mo_313067.rpOddRatPiece, if_pos rfl, pow_zero]
      exact Submodule.subset_span (Set.mem_singleton _)
    · intro X _ _ vanish hnull hprod huniv
      have hle := OMA.S_mo_313067.cupLength_add_one_le_lsCat X (ZMod 2)
        (Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) (ZMod 2))
        (OMA.S_mo_313067.truncPolyPiece (ZMod 2) (2 * k + 2)) vanish hnull hprod huniv
      have h11 : ((2 * k + 1 : ℕ) : ℕ∞) + 1 = ((2 * k + 2 : ℕ) : ℕ∞) := by norm_cast
      rw [hcl2, h11] at hle
      exact hle
