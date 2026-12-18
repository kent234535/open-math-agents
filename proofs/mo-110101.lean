import OMAStatements.S_mo_110101

/-!
# Proof of MathOverflow 110101: Compact Objects in Triangulated and Infinity Categories

All auxiliary definitions and lemmas are `private`; only `OMA.solution` is exported.
-/

open OMA.S_mo_110101
open scoped BigOperators

namespace OMA.P_mo_110101

noncomputable section

/-! ### Private Proof Helpers -/

private lemma my_smul_sum {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {α : Type} (s : Finset α) (r : R) (f : α → M) :
    r • ∑ i ∈ s, f i = ∑ i ∈ s, r • f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, smul_add, ih]

private lemma my_sum_apply {α β γ : Type} [AddCommMonoid γ] (s : Finset α) (f : α → β → γ) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, Pi.add_apply, ih]

private def intIcc (a b : ℤ) : Finset ℤ :=
  (Finset.range (Int.toNat (b - a + 1))).image (fun k : ℕ => a + (k : ℤ))

private lemma mem_intIcc {a b n : ℤ} : n ∈ intIcc a b ↔ a ≤ n ∧ n ≤ b := by
  simp only [intIcc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨Int.toNat (n - a), ?_, ?_⟩ <;> omega


private lemma DirectSumMod.ext' {R : Type} [CommRing R] {I : Type}
    {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    {x y : DirectSumMod R A} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x
  cases y
  congr 1
  funext i
  exact h i

private lemma directSumLift_eq_sum {R : Type} [CommRing R] {I : Type}
    {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    {M : Type} [AddCommGroup M] [Module R M]
    (g : ∀ i, A i →ₗ[R] M) (a : DirectSumMod R A) (s : Finset I)
    (hs : ∀ i, i ∉ s → a.val i = 0) :
    directSumLift g a = ∑ i ∈ s, g i (a.val i) := by
  classical
  change ∑ i ∈ Classical.choose a.finite_support, g i (a.val i) = ∑ i ∈ s, g i (a.val i)
  have h0 := Classical.choose_spec a.finite_support
  have h1 : ∑ i ∈ Classical.choose a.finite_support, g i (a.val i) =
      ∑ i ∈ Classical.choose a.finite_support ∪ s, g i (a.val i) :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [h0 i hi, map_zero]
  have h2 : ∑ i ∈ s, g i (a.val i) =
      ∑ i ∈ Classical.choose a.finite_support ∪ s, g i (a.val i) :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [hs i hi, map_zero]
  rw [h1, h2]

private lemma directSumLift_single {R : Type} [CommRing R] {I : Type}
    {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    {M : Type} [AddCommGroup M] [Module R M]
    (g : ∀ i, A i →ₗ[R] M) (i : I) (x : A i) :
    directSumLift g (directSumSingle i x) = g i x := by
  classical
  rw [directSumLift_eq_sum g _ {i}]
  · simp [directSumSingle]
  · intro j hj
    have hne : j ≠ i := by simpa using hj
    simp [directSumSingle, hne]

private lemma colimitModMk_eq_of_le {R : Type} [CommRing R] {I : Type}
    [Preorder I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) {i j : I} (hij : i ≤ j) (x : M.obj i) :
    colimitModMk M j (M.map hij x) = colimitModMk M i x :=
  Quotient.sound ⟨j, le_refl j, hij, by rw [M.map_id]⟩

private lemma colimitModMk_zero {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) (i : I) :
    colimitModMk M i 0 = 0 := by
  obtain ⟨k, h1, h2⟩ := directed_of (· ≤ ·) i (Classical.arbitrary I)
  exact Quotient.sound ⟨k, h1, h2, by rw [map_zero, map_zero]⟩

private lemma colimitModMk_add {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) (i : I) (x y : M.obj i) :
    colimitModMk M i (x + y) = colimitModMk M i x + colimitModMk M i y := by
  set k := Classical.choose (directed_of (· ≤ ·) i i)
  have hk := Classical.choose_spec (directed_of (· ≤ ·) i i)
  exact Quotient.sound ⟨k, hk.1, le_refl k, by rw [M.map_id, map_add]⟩

private lemma colimitModMk_sub {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) (i : I) (x y : M.obj i) :
    colimitModMk M i (x - y) = colimitModMk M i x - colimitModMk M i y := by
  rw [sub_eq_add_neg, colimitModMk_add, sub_eq_add_neg]
  rfl

private lemma colimitModMk_eq_zero_iff {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) (i : I) (x : M.obj i) :
    colimitModMk M i x = 0 ↔ ∃ (k : I) (hik : i ≤ k), M.map hik x = 0 := by
  constructor
  · intro h
    have hrel : directedModRel M ⟨i, x⟩ ⟨Classical.arbitrary I, 0⟩ := Quotient.exact h
    rcases hrel with ⟨k, hik, h0k, heq⟩
    rw [map_zero] at heq
    exact ⟨k, hik, heq⟩
  · rintro ⟨k, hik, h0⟩
    rw [← colimitModMk_eq_of_le M hik x, h0, colimitModMk_zero]

private lemma colimitModMk_eq_iff {R : Type} [CommRing R] {I : Type}
    [Preorder I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) (i j : I) (x : M.obj i) (y : M.obj j) :
    colimitModMk M i x = colimitModMk M j y ↔
      ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k), M.map hik x = M.map hjk y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private lemma exists_upper_bound_finset {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {α : Type} (s : Finset α) (f : α → I) :
    ∃ k : I, ∀ a ∈ s, f a ≤ k := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary I, fun _ h => by simp at h⟩
  | @insert a t _ ih =>
    rcases ih with ⟨k₁, hk₁⟩
    obtain ⟨k, h1, h2⟩ := directed_of (· ≤ ·) (f a) k₁
    refine ⟨k, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact h1
    · exact le_trans (hk₁ b hb') h2

private lemma seqSystem_mapLe_id {R : Type} [CommRing R] (S : SeqSystem R)
    (k : ℕ) (n : ℤ) (x : (S.obj k).X n) :
    (S.mapLe (le_refl k)).f n x = x :=
  (seqToDirected S).map_id k n x

private lemma seqSystem_mapLe_succ {R : Type} [CommRing R] (S : SeqSystem R)
    (k : ℕ) (n : ℤ) (x : (S.obj k).X n) :
    (S.mapLe (Nat.le_succ k)).f n x = (S.step k).f n x := by
  unfold SeqSystem.mapLe
  have h1 : ∀ (a : ℕ) (ha : a = 1) (ea : k + a = k + 1),
      (ea ▸ S.iterStep k a).f n x = (S.step k).f n x := by
    intro a ha ea; subst ha; rfl
  exact h1 (k + 1 - k) (Nat.add_sub_cancel_left k 1) (Nat.add_sub_of_le (Nat.le_succ k))

private lemma seqSystem_mapLe_step {R : Type} [CommRing R] (S : SeqSystem R)
    {j k : ℕ} (h : j ≤ k) (n : ℤ) (x : (S.obj j).X n) :
    (S.step k).f n ((S.mapLe h).f n x) = (S.mapLe (Nat.le_succ_of_le h)).f n x := by
  have hcomp := (seqToDirected S).map_comp h (Nat.le_succ k) n x
  change (S.mapLe (le_trans h (Nat.le_succ k))).f n x =
    (S.mapLe (Nat.le_succ k)).f n ((S.mapLe h).f n x) at hcomp
  rw [seqSystem_mapLe_succ] at hcomp
  exact hcomp.symm

/-! ### Part 2: AB5 exactness of 1-categorical filtered colimits -/

private theorem part2_colimitMap_isQuasiIso
    (R : Type) [CommRing R] {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D E : DirectedSystem R I} (α : DirectedSystemMap D E)
    (hα : ∀ i, IsQuasiIso (α.map i)) : IsQuasiIso (colimitMap α) := by
  intro n
  constructor
  · intro x hdx hw
    induction x using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨i, xi⟩
      have hdx' : colimitModMk (D.degSystem (n + 1 + 1)) i ((D.obj i).d (n + 1) xi) = 0 := hdx
      rw [colimitModMk_eq_zero_iff] at hdx'
      rcases hdx' with ⟨i₁, hii₁, hdi₁⟩
      change (D.map hii₁).f (n + 1 + 1) ((D.obj i).d (n + 1) xi) = 0 at hdi₁
      rcases hw with ⟨w, hdw⟩
      induction w using Quotient.inductionOn with
      | h q =>
        rcases q with ⟨j, yj⟩
        have hdw' : colimitModMk (E.degSystem (n + 1)) j ((E.obj j).d n yj) =
            colimitModMk (E.degSystem (n + 1)) i ((α.map i).f (n + 1) xi) := hdw
        rw [colimitModMk_eq_iff] at hdw'
        rcases hdw' with ⟨k₁, hjk₁, hik₁, heq₁⟩
        change (E.map hjk₁).f (n + 1) ((E.obj j).d n yj) =
          (E.map hik₁).f (n + 1) ((α.map i).f (n + 1) xi) at heq₁
        obtain ⟨k, hk1, hk2⟩ := directed_of (· ≤ ·) i₁ k₁
        have hik : i ≤ k := le_trans hii₁ hk1
        have hjk : j ≤ k := le_trans hjk₁ hk2
        have hxk_cocycle : (D.obj k).d (n + 1) ((D.map hik).f (n + 1) xi) = 0 := by
          rw [D.map_comp hii₁ hk1, (D.map hk1).comm]
          have : (D.obj i₁).d (n + 1) ((D.map hii₁).f (n + 1) xi) = 0 := by
            rw [(D.map hii₁).comm]; exact hdi₁
          rw [this, map_zero]
        have hαxk : (E.obj k).d n ((E.map hjk).f n yj) =
            (α.map k).f (n + 1) ((D.map hik).f (n + 1) xi) := by
          rw [E.map_comp hjk₁ hk2, (E.map hk2).comm, (E.map hjk₁).comm, heq₁,
              ← E.map_comp hik₁ hk2, α.comm]
        obtain ⟨z, hz⟩ := (hα k n).1 ((D.map hik).f (n + 1) xi) hxk_cocycle
          ⟨(E.map hjk).f n yj, hαxk⟩
        refine ⟨colimitModMk (D.degSystem n) k z, ?_⟩
        change colimitModMk (D.degSystem (n + 1)) k ((D.obj k).d n z) =
          colimitModMk (D.degSystem (n + 1)) i xi
        rw [hz]
        exact colimitModMk_eq_of_le (D.degSystem (n + 1)) hik xi
  · intro z hdz
    induction z using Quotient.inductionOn with
    | h q =>
      rcases q with ⟨i, yi⟩
      have hdz' : colimitModMk (E.degSystem (n + 1 + 1)) i ((E.obj i).d (n + 1) yi) = 0 := hdz
      rw [colimitModMk_eq_zero_iff] at hdz'
      rcases hdz' with ⟨k, hik, hdk⟩
      change (E.map hik).f (n + 1 + 1) ((E.obj i).d (n + 1) yi) = 0 at hdk
      have hyk : (E.obj k).d (n + 1) ((E.map hik).f (n + 1) yi) = 0 := by
        rw [(E.map hik).comm]; exact hdk
      obtain ⟨x, hdx, w, hw⟩ := (hα k n).2 ((E.map hik).f (n + 1) yi) hyk
      refine ⟨colimitModMk (D.degSystem (n + 1)) k x, ?_, colimitModMk (E.degSystem n) k w, ?_⟩
      · change colimitModMk (D.degSystem (n + 1 + 1)) k ((D.obj k).d (n + 1) x) = 0
        rw [hdx]
        exact colimitModMk_zero (D.degSystem (n + 1 + 1)) k
      · change colimitModMk (E.degSystem (n + 1)) k ((α.map k).f (n + 1) x) -
            colimitModMk (E.degSystem (n + 1)) i yi =
          colimitModMk (E.degSystem (n + 1)) k ((E.obj k).d n w)
        rw [← colimitModMk_eq_of_le (E.degSystem (n + 1)) hik yi, ← colimitModMk_sub, hw]

/-! ### Part 3: Canonical map `telToColim S` is always a quasi-isomorphism -/

private lemma oneMinusShift_injective {R : Type} [CommRing R] (S : SeqSystem R) (n : ℤ)
    (a : DirectSumMod R (fun k => (S.obj k).X n))
    (h : (oneMinusShift S).f n a = 0) : a = 0 := by
  apply DirectSumMod.ext'
  intro k
  change a.val k = 0
  induction k with
  | zero =>
    exact congrArg (fun z => z.val 0) h
  | succ k ih =>
    have hk : ((oneMinusShift S).f n a).val (k + 1) = (0 : (S.obj (k + 1)).X n) :=
      congrArg (fun z => z.val (k + 1)) h
    change a.val (k + 1) - (S.step k).f n (a.val k) = 0 at hk
    rw [ih, map_zero, sub_zero] at hk
    exact hk

private lemma oneMinusShift_ker_colim {R : Type} [CommRing R] (S : SeqSystem R) (n : ℤ)
    (b : DirectSumMod R (fun k => (S.obj k).X n))
    (hb : directSumLift (A := fun k => (S.obj k).X n)
      (fun k => (colimitInl (seqToDirected S) k).f n) b = 0) :
    ∃ u : DirectSumMod R (fun k => (S.obj k).X n), (oneMinusShift S).f n u = b := by
  classical
  rcases b.finite_support with ⟨sb, hsb⟩
  set N := sb.sup id + 1
  have hbound : ∀ k, N ≤ k → b.val k = 0 := fun k hk =>
    hsb k fun hmem => by
      have hle : k ≤ sb.sup id := Finset.le_sup (f := id) hmem
      omega
  have hb_sum : directSumLift (A := fun k => (S.obj k).X n)
      (fun k => (colimitInl (seqToDirected S) k).f n) b =
      ∑ k ∈ Finset.range N, colimitModMk ((seqToDirected S).degSystem n) k (b.val k) := by
    exact directSumLift_eq_sum (A := fun k => (S.obj k).X n)
      (fun k => (colimitInl (seqToDirected S) k).f n) b (Finset.range N)
      (fun k hk => hbound k (not_lt.mp (Finset.mem_range.not.mp hk)))
  have hpush : ∀ (m : ℕ),
      ∑ k ∈ Finset.range m, colimitModMk ((seqToDirected S).degSystem n) k (b.val k) =
        colimitModMk ((seqToDirected S).degSystem n) m
          (∑ k ∈ Finset.range m,
            (if h : k ≤ m then (S.mapLe h).f n (b.val k) else (0 : (S.obj m).X n))) := by
    intro m
    have hterm : ∀ k ∈ Finset.range m,
        colimitModMk ((seqToDirected S).degSystem n) k (b.val k) =
          colimitModMk ((seqToDirected S).degSystem n) m
            (if h : k ≤ m then (S.mapLe h).f n (b.val k) else (0 : (S.obj m).X n)) := by
      intro k hk
      have hkm : k ≤ m := Nat.le_of_lt (Finset.mem_range.mp hk)
      simp only [hkm, ↓reduceDIte]
      exact (colimitModMk_eq_of_le ((seqToDirected S).degSystem n) hkm (b.val k)).symm
    rw [Finset.sum_congr rfl hterm]
    clear hterm
    induction (Finset.range m) using Finset.induction with
    | empty => simp [colimitModMk_zero]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, colimitModMk_add, ih]
  rw [hb_sum, hpush N] at hb
  have hb' : colimitModMk ((seqToDirected S).degSystem n) N
      (∑ k ∈ Finset.range N,
        (if h : k ≤ N then (S.mapLe h).f n (b.val k) else (0 : (S.obj N).X n))) = 0 := hb
  rw [colimitModMk_eq_zero_iff] at hb'
  rcases hb' with ⟨L, hNL, hL0⟩
  change (S.mapLe hNL).f n
      (∑ k ∈ Finset.range N,
        if h : k ≤ N then (S.mapLe h).f n (b.val k) else (0 : (S.obj N).X n)) = 0 at hL0
  have hsumL : ∑ k ∈ Finset.range (L + 1),
      (if h : k ≤ L then (S.mapLe h).f n (b.val k) else (0 : (S.obj L).X n)) = 0 := by
    have hsplit : ∑ k ∈ Finset.range (L + 1),
        (if h : k ≤ L then (S.mapLe h).f n (b.val k) else (0 : (S.obj L).X n)) =
      ∑ k ∈ Finset.range N,
        (if h : k ≤ L then (S.mapLe h).f n (b.val k) else (0 : (S.obj L).X n)) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      by_cases h : k ≤ L
      · rw [dif_pos h, hbound k hk, map_zero]
      · rw [dif_neg h]
    rw [hsplit]
    have hmap : (S.mapLe hNL).f n
        (∑ k ∈ Finset.range N, if h : k ≤ N then (S.mapLe h).f n (b.val k) else (0 : (S.obj N).X n)) =
      ∑ k ∈ Finset.range N, if h : k ≤ L then (S.mapLe h).f n (b.val k) else (0 : (S.obj L).X n) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hkL : k ≤ L := le_trans hkN hNL
      rw [dif_pos hkN, dif_pos hkL]
      exact ((seqToDirected S).map_comp hkN hNL n (b.val k)).symm
    rw [← hmap]
    exact hL0
  let uVal : ∀ k, (S.obj k).X n := fun k =>
    if k < L then
      ∑ j ∈ Finset.range (k + 1),
        if h : j ≤ k then (S.mapLe h).f n (b.val j) else (0 : (S.obj k).X n)
    else 0
  refine ⟨⟨uVal, ⟨Finset.range L, fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    simp [uVal, not_lt.mpr hk]⟩⟩, ?_⟩
  apply DirectSumMod.ext'
  intro k
  cases k with
  | zero =>
    change uVal 0 = b.val 0
    by_cases h0 : 0 < L
    · simp only [uVal, h0, ↓reduceIte]
      rw [Finset.sum_range_one, dif_pos (le_refl 0), seqSystem_mapLe_id]
    · omega
  | succ k =>
    change uVal (k + 1) - (S.step k).f n (uVal k) = b.val (k + 1)
    by_cases hkL : k + 1 < L
    · have hkL' : k < L := by omega
      simp only [uVal, hkL, hkL', ↓reduceIte]
      rw [Finset.sum_range_succ, dif_pos (le_refl (k + 1)),
          seqSystem_mapLe_id S (k + 1) n (b.val (k + 1)), map_sum]
      have heq : ∑ j ∈ Finset.range (k + 1),
          (if h : j ≤ k + 1 then (S.mapLe h).f n (b.val j) else (0 : (S.obj (k + 1)).X n)) =
        ∑ j ∈ Finset.range (k + 1),
          (S.step k).f n (if h : j ≤ k then (S.mapLe h).f n (b.val j) else (0 : (S.obj k).X n)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [dif_pos hjk, dif_pos (Nat.le_succ_of_le hjk), seqSystem_mapLe_step]
      rw [heq]
      abel
    · by_cases heqL : k + 1 = L
      · subst heqL
        have hkL' : k < k + 1 := Nat.lt_succ_self k
        simp only [uVal, hkL, hkL', ↓reduceIte]
        have h0' : (S.step k).f n (∑ j ∈ Finset.range (k + 1),
              if h : j ≤ k then (S.mapLe h).f n (b.val j) else (0 : (S.obj k).X n)) = 0 := by
          rw [map_sum]
          have h1 : ∑ j ∈ Finset.range (k + 1),
              (S.step k).f n (if h : j ≤ k then (S.mapLe h).f n (b.val j) else (0 : (S.obj k).X n)) =
            ∑ j ∈ Finset.range (k + 1),
              if h : j ≤ k + 1 then (S.mapLe h).f n (b.val j) else (0 : (S.obj (k + 1)).X n) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            rw [dif_pos hjk, dif_pos (Nat.le_succ_of_le hjk), seqSystem_mapLe_step]
          rw [h1]
          have h2 := hsumL
          rw [Finset.sum_range_succ, dif_pos (le_refl (k + 1)),
              seqSystem_mapLe_id S (k + 1) n (b.val (k + 1)), hbound (k + 1) hNL, add_zero] at h2
          exact h2
        rw [h0', sub_zero, hbound (k + 1) hNL]
      · have hkL' : ¬ (k < L) := by omega
        simp only [uVal, hkL, hkL', ↓reduceIte, map_zero, sub_zero]
        exact (hbound (k + 1) (by omega)).symm

private theorem part3_telToColim_isQuasiIso
    (R : Type) [CommRing R] (S : SeqSystem R) : IsQuasiIso (telToColim S) := by
  intro n
  constructor
  · rintro ⟨p1, p2⟩ hdp hw
    have hp2 : (oneMinusShift S).f (n + 1 + 1) p1 + (directSumComplex S.obj).d (n + 1) p2 = 0 :=
      congrArg Prod.snd hdp
    rcases hw with ⟨w, hdw⟩
    induction w using Quotient.inductionOn with
    | h q =>
      rcases q with ⟨j, yj⟩
      let yj' : (S.obj j).X n := yj
      let sng : DirectSumMod R (fun k => (S.obj k).X n) :=
        directSumSingle (A := fun k => (S.obj k).X n) j yj'
      let b : DirectSumMod R (fun k => (S.obj k).X (n + 1)) :=
        p2 - (directSumComplex S.obj).d n sng
      have hb_colim : directSumLift (A := fun k => (S.obj k).X (n + 1))
          (fun k => (colimitInl (seqToDirected S) k).f (n + 1)) b = 0 := by
        let p2' : DirectSumMod R (fun k => (S.obj k).X (n + 1)) := p2
        let dsng : DirectSumMod R (fun k => (S.obj k).X (n + 1)) := (directSumComplex S.obj).d n sng
        change directSumLift (A := fun k => (S.obj k).X (n + 1))
          (fun k => (colimitInl (seqToDirected S) k).f (n + 1)) (p2' - dsng) = 0
        rw [map_sub]
        have h1 : directSumLift (A := fun k => (S.obj k).X (n + 1))
            (fun k => (colimitInl (seqToDirected S) k).f (n + 1)) p2' =
            colimitModMk ((seqToDirected S).degSystem (n + 1)) j ((S.obj j).d n yj') := hdw.symm
        have h2 : directSumLift (A := fun k => (S.obj k).X (n + 1))
            (fun k => (colimitInl (seqToDirected S) k).f (n + 1)) dsng =
            colimitModMk ((seqToDirected S).degSystem (n + 1)) j ((S.obj j).d n yj') := by
          have hd := (directSumInl S.obj j).comm n yj'
          change dsng =
            directSumSingle (A := fun k => (S.obj k).X (n + 1)) j ((S.obj j).d n yj') at hd
          rw [hd]
          exact directSumLift_single (A := fun k => (S.obj k).X (n + 1))
            (fun k => (colimitInl (seqToDirected S) k).f (n + 1)) j ((S.obj j).d n yj')
        rw [h1, h2]; exact sub_self _
      obtain ⟨u, hu⟩ := oneMinusShift_ker_colim S (n + 1) b hb_colim
      refine ⟨(u, sng), ?_⟩
      apply Prod.ext
      · change -(directSumComplex S.obj).d (n + 1) u = p1
        have hdiff : (oneMinusShift S).f (n + 1 + 1) (-(directSumComplex S.obj).d (n + 1) u - p1) = 0 := by
          rw [map_sub, map_neg, ← (oneMinusShift S).comm (n + 1) u, hu]
          change -(directSumComplex S.obj).d (n + 1)
              (p2 - (directSumComplex S.obj).d n sng) -
            (oneMinusShift S).f (n + 1 + 1) p1 = 0
          rw [map_sub, (directSumComplex S.obj).d_comp_d n sng, sub_zero]
          calc -(directSumComplex S.obj).d (n + 1) p2 - (oneMinusShift S).f (n + 1 + 1) p1
              = -((oneMinusShift S).f (n + 1 + 1) p1 + (directSumComplex S.obj).d (n + 1) p2) := by abel
            _ = -0 := by rw [hp2]
            _ = 0 := neg_zero
        exact sub_eq_zero.mp (oneMinusShift_injective S (n + 1 + 1) _ hdiff)
      · change (oneMinusShift S).f (n + 1) u + (directSumComplex S.obj).d n sng = p2
        rw [hu]
        exact sub_add_cancel p2 _
  · intro z hdz
    induction z using Quotient.inductionOn with
    | h q =>
      rcases q with ⟨j, yj⟩
      let yj' : (S.obj j).X (n + 1) := yj
      have hdz' : colimitModMk ((seqToDirected S).degSystem (n + 1 + 1)) j
          (((seqToDirected S).obj j).d (n + 1) yj) = 0 := hdz
      rw [colimitModMk_eq_zero_iff ((seqToDirected S).degSystem (n + 1 + 1)) j] at hdz'
      rcases hdz' with ⟨k, hjk, hdk⟩
      change (S.mapLe hjk).f (n + 1 + 1) ((S.obj j).d (n + 1) yj') = 0 at hdk
      let yk : (S.obj k).X (n + 1) := (S.mapLe hjk).f (n + 1) yj'
      have hdyk : (S.obj k).d (n + 1) yk = 0 := by
        change (S.obj k).d (n + 1) ((S.mapLe hjk).f (n + 1) yj') = 0
        rw [(S.mapLe hjk).comm]
        exact hdk
      refine ⟨(0, directSumSingle (A := fun m => (S.obj m).X (n + 1)) k yk), ?_, 0, ?_⟩
      · apply Prod.ext
        · change -(directSumComplex S.obj).d (n + 1 + 1) 0 = 0
          rw [map_zero, neg_zero]
        · change (oneMinusShift S).f (n + 1 + 1) 0 +
              (directSumComplex S.obj).d (n + 1) (directSumSingle (A := fun m => (S.obj m).X (n + 1)) k yk) = 0
          rw [map_zero, zero_add]
          have hd := (directSumInl S.obj k).comm (n + 1) yk
          change (directSumComplex S.obj).d (n + 1) (directSumSingle (A := fun m => (S.obj m).X (n + 1)) k yk) =
            directSumSingle (A := fun m => (S.obj m).X (n + 1 + 1)) k ((S.obj k).d (n + 1) yk) at hd
          rw [hd, hdyk]
          apply DirectSumMod.ext'; intro m
          change (directSumSingle (A := fun m => (S.obj m).X (n + 1 + 1)) k 0).val m = 0
          by_cases hm : m = k
          · subst hm; simp [directSumSingle]
          · simp [directSumSingle, hm]
      · let lhs : FilteredColimitMod R ((seqToDirected S).degSystem (n + 1)) :=
          directSumLift (A := fun m => (S.obj m).X (n + 1))
            (fun m => (colimitInl (seqToDirected S) m).f (n + 1))
            (directSumSingle (A := fun m => (S.obj m).X (n + 1)) k yk)
        let rhs : FilteredColimitMod R ((seqToDirected S).degSystem (n + 1)) :=
          colimitModMk ((seqToDirected S).degSystem (n + 1)) j yj'
        have hlhs : lhs = colimitModMk ((seqToDirected S).degSystem (n + 1)) k yk :=
          directSumLift_single (A := fun m => (S.obj m).X (n + 1))
            (fun m => (colimitInl (seqToDirected S) m).f (n + 1)) k yk
        change lhs - rhs = (filteredColimitComplex (seqToDirected S)).d n 0
        rw [hlhs, map_zero]
        change colimitModMk ((seqToDirected S).degSystem (n + 1)) k ((S.mapLe hjk).f (n + 1) yj') -
          colimitModMk ((seqToDirected S).degSystem (n + 1)) j yj' = 0
        have heq : colimitModMk ((seqToDirected S).degSystem (n + 1)) k ((S.mapLe hjk).f (n + 1) yj') =
            colimitModMk ((seqToDirected S).degSystem (n + 1)) j yj' :=
          colimitModMk_eq_of_le ((seqToDirected S).degSystem (n + 1)) hjk yj'
        rw [heq, sub_self]

/-! ### Part 1: Direct-sum compactness ↔ sequential homotopy-colimit (telescope) compactness -/

private def shiftComplex {R : Type} [CommRing R] (C : CochainComplex R) : CochainComplex R where
  X n := C.X (n + 1)
  d n := -C.d (n + 1)
  d_comp_d n x := by
    change -C.d (n + 1 + 1) (-C.d (n + 1) x) = 0
    rw [map_neg, C.d_comp_d, neg_zero, neg_zero]

private def shiftMap {R : Type} [CommRing R] {C D : CochainComplex R}
    (u : CochainMap C D) : CochainMap (shiftComplex C) (shiftComplex D) where
  f n := u.f (n + 1)
  comm n x := by
    let x' : C.X (n + 1) := x
    change -D.d (n + 1) (u.f (n + 1) x') = u.f (n + 1 + 1) (-C.d (n + 1) x')
    rw [map_neg, u.comm (n + 1) x']

private def coneInl {R : Type} [CommRing R] {C D : CochainComplex R}
    (u : CochainMap C D) : CochainMap D (coneComplex u) where
  f n :=
    { toFun := fun y => (0, y)
      map_add' := fun y₁ y₂ => by
        change ((0 : C.X (n + 1)), y₁ + y₂) = ((0 : C.X (n + 1)) + 0, y₁ + y₂)
        rw [add_zero]
      map_smul' := fun r y => by
        change ((0 : C.X (n + 1)), r • y) = (r • (0 : C.X (n + 1)), r • y)
        rw [smul_zero] }
  comm n y := by
    apply Prod.ext
    · change -C.d (n + 1) 0 = 0
      rw [map_zero, neg_zero]
    · change u.f (n + 1) 0 + D.d n y = D.d n y
      rw [map_zero, zero_add]

private def coneOut {R : Type} [CommRing R] {C D : CochainComplex R}
    (u : CochainMap C D) : CochainMap (coneComplex u) (shiftComplex C) where
  f _ :=
    { toFun := fun p => p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm _ _ := rfl

private def castLinear {R : Type} [CommRing R] {P Q : CochainComplex R}
    (k : ℤ → ℤ) (hk : ∀ m, k m + 1 = m)
    (F : ∀ n, P.X (n + 1) →ₗ[R] Q.X (n + 1)) (m : ℤ) : P.X m →ₗ[R] Q.X m where
  toFun x := hk m ▸ F (k m) ((hk m).symm ▸ x)
  map_add' x y := by
    have hc : ∀ (a b : ℤ) (hab : a = b) (p q : P.X b) (G : P.X a →ₗ[R] Q.X a),
        hab ▸ G (hab.symm ▸ (p + q)) = hab ▸ G (hab.symm ▸ p) + hab ▸ G (hab.symm ▸ q) := by
      rintro a _ rfl p q G; exact map_add G p q
    exact hc (k m + 1) m (hk m) x y (F (k m))
  map_smul' r x := by
    have hc : ∀ (a b : ℤ) (hab : a = b) (p : P.X b) (G : P.X a →ₗ[R] Q.X a),
        hab ▸ G (hab.symm ▸ (r • p)) = r • (hab ▸ G (hab.symm ▸ p)) := by
      rintro a _ rfl p G; exact map_smul G r p
    exact hc (k m + 1) m (hk m) x (F (k m))

private lemma castLinear_succ {R : Type} [CommRing R] {P Q : CochainComplex R}
    (k : ℤ → ℤ) (hk : ∀ m, k m + 1 = m) (hk_succ : ∀ n, k (n + 1) = n)
    (F : ∀ n, P.X (n + 1) →ₗ[R] Q.X (n + 1)) (n : ℤ) (x : P.X (n + 1)) :
    castLinear k hk F (n + 1) x = F n x := by
  have hsub : ∀ (a : ℤ) (ha : a = n) (ea : a + 1 = n + 1),
      ea ▸ F a (ea.symm ▸ x) = F n x := by
    intro a ha ea; subst ha; rfl
  exact hsub (k (n + 1)) (hk_succ n) (hk (n + 1))

private lemma homK_cone_exact_at_D {R : Type} [CommRing R] (P : CochainComplex R)
    {C D : CochainComplex R} (u : CochainMap C D) (f : CochainMap P D)
    (h : postcompK P (coneInl u) (Quotient.mk (homKSetoid P D) f) = 0) :
    ∃ g : CochainMap P C, postcompK P u (Quotient.mk (homKSetoid P C) g) =
      Quotient.mk (homKSetoid P D) f := by
  have hrel : ChainHomotopic ((coneInl u).comp f) (CochainMap.zero P (coneComplex u)) :=
    Quotient.exact h
  rcases hrel with ⟨H⟩
  let fstH : ∀ n, P.X (n + 1) →ₗ[R] C.X (n + 1) := fun n =>
    { toFun := fun x => (H.h n x).1
      map_add' := fun x y => congrArg Prod.fst (map_add (H.h n) x y)
      map_smul' := fun r x => congrArg Prod.fst (map_smul (H.h n) r x) }
  let gFun : ∀ m, P.X m →ₗ[R] C.X m :=
    castLinear (fun m => m - 1) (fun m => Int.sub_add_cancel m 1) fstH
  have hg_succ : ∀ n x, gFun (n + 1) x = (H.h n x).1 :=
    fun n x => castLinear_succ (fun m => m - 1) (fun m => Int.sub_add_cancel m 1)
      (fun n => Int.add_sub_cancel n 1) fstH n x
  let g : CochainMap P C :=
    { f := gFun
      comm := fun m x => by
        have hsucc : ∀ (k : ℤ) (y : P.X (k + 1)),
            C.d (k + 1) (gFun (k + 1) y) = gFun (k + 1 + 1) (P.d (k + 1) y) := by
          intro k y
          rw [hg_succ k y, hg_succ (k + 1) (P.d (k + 1) y)]
          have hhom := congrArg Prod.fst (H.homotopy k y)
          change (0 : C.X (k + 1 + 1)) - 0 =
            -C.d (k + 1) (H.h k y).1 + (H.h (k + 1) (P.d (k + 1) y)).1 at hhom
          rw [sub_self] at hhom
          calc C.d (k + 1) (H.h k y).1
              = C.d (k + 1) (H.h k y).1 + 0 := (add_zero _).symm
            _ = C.d (k + 1) (H.h k y).1 +
                (-C.d (k + 1) (H.h k y).1 + (H.h (k + 1) (P.d (k + 1) y)).1) := by rw [← hhom]
            _ = (H.h (k + 1) (P.d (k + 1) y)).1 := by abel
        have hcast : ∀ {a b : ℤ} (hab : a = b) (z : P.X b),
            (C.d a (gFun a (hab.symm ▸ z)) = gFun (a + 1) (P.d a (hab.symm ▸ z))) →
            C.d b (gFun b z) = gFun (b + 1) (P.d b z) := by
          rintro a _ rfl z hz; exact hz
        exact hcast (Int.sub_add_cancel m 1) x (hsucc (m - 1) ((Int.sub_add_cancel m 1).symm ▸ x)) }
  refine ⟨g, Quotient.sound ⟨{
    h := fun n =>
      { toFun := fun x => -(H.h n x).2
        map_add' := fun x y => by
          have := congrArg Prod.snd (map_add (H.h n) x y)
          change (H.h n (x + y)).2 = (H.h n x).2 + (H.h n y).2 at this
          rw [this, neg_add]
        map_smul' := fun r x => by
          have := congrArg Prod.snd (map_smul (H.h n) r x)
          change (H.h n (r • x)).2 = r • (H.h n x).2 at this
          simp only [RingHom.id_apply]; rw [this, smul_neg] }
    homotopy := fun n x => by
      have hhom := congrArg Prod.snd (H.homotopy n x)
      change f.f (n + 1) x - 0 =
        (u.f (n + 1) (H.h n x).1 + D.d n (H.h n x).2) + (H.h (n + 1) (P.d (n + 1) x)).2 at hhom
      rw [sub_zero] at hhom
      change u.f (n + 1) (gFun (n + 1) x) - f.f (n + 1) x =
        D.d n (-(H.h n x).2) + -(H.h (n + 1) (P.d (n + 1) x)).2
      rw [hg_succ n x, hhom, map_neg]
      abel }⟩⟩

private lemma homK_cone_exact_at_Cone {R : Type} [CommRing R] (P : CochainComplex R)
    {C D : CochainComplex R} (u : CochainMap C D) (w : CochainMap P (coneComplex u))
    (h : postcompK P (coneOut u) (Quotient.mk (homKSetoid P (coneComplex u)) w) = 0) :
    ∃ f : CochainMap P D, postcompK P (coneInl u) (Quotient.mk (homKSetoid P D) f) =
      Quotient.mk (homKSetoid P (coneComplex u)) w := by
  have hrel : ChainHomotopic ((coneOut u).comp w) (CochainMap.zero P (shiftComplex C)) :=
    Quotient.exact h
  rcases hrel with ⟨H⟩
  let hC : ∀ n, P.X (n + 1) →ₗ[R] C.X (n + 1) := fun n => H.h n
  let hShift : ∀ m, P.X m →ₗ[R] C.X m :=
    castLinear (fun m => m - 1) (fun m => Int.sub_add_cancel m 1) hC
  have hhShift : ∀ n x, hShift (n + 1) x = hC n x :=
    fun n x => castLinear_succ (fun m => m - 1) (fun m => Int.sub_add_cancel m 1)
      (fun n => Int.add_sub_cancel n 1) hC n x
  have hhom_all : ∀ m x, (w.f m x).1 = -C.d m (hShift m x) + hShift (m + 1) (P.d m x) := by
    intro m x
    have hsucc : ∀ (k : ℤ) (y : P.X (k + 1)),
        (w.f (k + 1) y).1 = -C.d (k + 1) (hShift (k + 1) y) + hShift (k + 1 + 1) (P.d (k + 1) y) := by
      intro k y
      rw [hhShift k y, hhShift (k + 1) (P.d (k + 1) y)]
      have hh := H.homotopy k y
      change (w.f (k + 1) y).1 - 0 = -C.d (k + 1) (hC k y) + hC (k + 1) (P.d (k + 1) y) at hh
      rw [sub_zero] at hh
      exact hh
    have hcast : ∀ {a b : ℤ} (hab : a = b) (z : P.X b),
        ((w.f a (hab.symm ▸ z)).1 = -C.d a (hShift a (hab.symm ▸ z)) + hShift (a + 1) (P.d a (hab.symm ▸ z))) →
        (w.f b z).1 = -C.d b (hShift b z) + hShift (b + 1) (P.d b z) := by
      rintro a _ rfl z hz; exact hz
    exact hcast (Int.sub_add_cancel m 1) x (hsucc (m - 1) ((Int.sub_add_cancel m 1).symm ▸ x))
  let f : CochainMap P D :=
    { f := fun m =>
        { toFun := fun x => (w.f m x).2 - u.f m (hShift m x)
          map_add' := fun x y => by
            have := congrArg Prod.snd (map_add (w.f m) x y)
            change (w.f m (x + y)).2 = (w.f m x).2 + (w.f m y).2 at this
            rw [this, map_add, map_add]; abel
          map_smul' := fun r x => by
            have := congrArg Prod.snd (map_smul (w.f m) r x)
            change (w.f m (r • x)).2 = r • (w.f m x).2 at this
            simp only [RingHom.id_apply]; rw [this, map_smul, map_smul, smul_sub] }
      comm := fun m x => by
        have hw2 := congrArg Prod.snd (w.comm m x)
        change u.f (m + 1) (w.f m x).1 + D.d m (w.f m x).2 = (w.f (m + 1) (P.d m x)).2 at hw2
        change D.d m ((w.f m x).2 - u.f m (hShift m x)) =
          (w.f (m + 1) (P.d m x)).2 - u.f (m + 1) (hShift (m + 1) (P.d m x))
        rw [map_sub, u.comm]
        have hw1 := hhom_all m x
        have hstep : u.f (m + 1) (w.f m x).1 + u.f (m + 1) (C.d m (hShift m x)) =
            u.f (m + 1) (hShift (m + 1) (P.d m x)) := by
          rw [← map_add, hw1, neg_add_cancel_comm]
        calc D.d m (w.f m x).2 - u.f (m + 1) (C.d m (hShift m x))
            = (u.f (m + 1) (w.f m x).1 + D.d m (w.f m x).2) -
              (u.f (m + 1) (w.f m x).1 + u.f (m + 1) (C.d m (hShift m x))) := by abel
          _ = (w.f (m + 1) (P.d m x)).2 - u.f (m + 1) (hShift (m + 1) (P.d m x)) := by
              rw [hw2, hstep] }
  refine ⟨f, Quotient.sound ⟨{
    h := fun n =>
      { toFun := fun x => (-H.h n x, (0 : D.X n))
        map_add' := fun x y => by
          apply Prod.ext
          · change -H.h n (x + y) = -H.h n x + -H.h n y; rw [map_add, neg_add]
          · change (0 : D.X n) = 0 + 0; rw [add_zero]
        map_smul' := fun r x => by
          apply Prod.ext
          · change -H.h n (r • x) = r • (-H.h n x); rw [map_smul, smul_neg]
          · change (0 : D.X n) = r • 0; rw [smul_zero] }
    homotopy := fun n x => by
      apply Prod.ext
      · let z1 : C.X (n + 1) := H.h n x
        let z2 : C.X (n + 1 + 1) := H.h (n + 1) (P.d (n + 1) x)
        change (0 : C.X (n + 1 + 1)) - (w.f (n + 1) x).1 = -C.d (n + 1) (-z1) + -z2
        have hh := H.homotopy n x
        change (w.f (n + 1) x).1 - 0 = -C.d (n + 1) z1 + z2 at hh
        rw [sub_zero] at hh
        rw [zero_sub, hh, map_neg]
        abel
      · change ((w.f (n + 1) x).2 - u.f (n + 1) (hShift (n + 1) x)) - (w.f (n + 1) x).2 =
          (u.f (n + 1) (-(H.h n x : C.X (n + 1))) + D.d n 0) + 0
        rw [hhShift n x]
        let z : C.X (n + 1) := H.h n x
        change ((w.f (n + 1) x).2 - u.f (n + 1) z) - (w.f (n + 1) x).2 =
          (u.f (n + 1) (-z) + D.d n 0) + 0
        rw [map_neg, map_zero, add_zero, add_zero]
        abel }⟩⟩

private lemma homK_cone_comp_out {R : Type} [CommRing R] (P : CochainComplex R)
    {C D : CochainComplex R} (u : CochainMap C D) (w : CochainMap P (coneComplex u)) :
    postcompK P (shiftMap u) (postcompK P (coneOut u) (Quotient.mk (homKSetoid P (coneComplex u)) w)) = 0 := by
  apply Quotient.sound
  refine ⟨{
    h := fun n =>
      { toFun := fun x => (w.f (n + 1) x).2
        map_add' := fun x y => congrArg Prod.snd (map_add (w.f (n + 1)) x y)
        map_smul' := fun r x => congrArg Prod.snd (map_smul (w.f (n + 1)) r x) }
    homotopy := fun n x => by
      have hw2 := congrArg Prod.snd (w.comm (n + 1) x)
      change u.f (n + 1 + 1) (w.f (n + 1) x).1 + D.d (n + 1) (w.f (n + 1) x).2 =
        (w.f (n + 1 + 1) (P.d (n + 1) x)).2 at hw2
      change u.f (n + 1 + 1) (w.f (n + 1) x).1 - 0 =
        -D.d (n + 1) (w.f (n + 1) x).2 + (w.f (n + 1 + 1) (P.d (n + 1) x)).2
      rw [sub_zero, ← hw2]
      abel }⟩

private def shiftDirectSumIso {R : Type} [CommRing R] (F : ℕ → CochainComplex R) :
    CochainMap (shiftComplex (directSumComplex F)) (directSumComplex (fun k => shiftComplex (F k))) where
  f n :=
    { toFun := fun a => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm n a := by
    apply DirectSumMod.ext'
    intro k
    change -(F k).d (n + 1) (a.val k) = -(F k).d (n + 1) (a.val k)
    rfl

private def shiftDirectSumIsoInv {R : Type} [CommRing R] (F : ℕ → CochainComplex R) :
    CochainMap (directSumComplex (fun k => shiftComplex (F k))) (shiftComplex (directSumComplex F)) where
  f n :=
    { toFun := fun a => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm n a := by
    apply DirectSumMod.ext'
    intro k
    change -(F k).d (n + 1) (a.val k) = -(F k).d (n + 1) (a.val k)
    rfl

private lemma part1_forward {R : Type} [CommRing R] (P : CochainComplex R)
    (hDS : ∀ (F : ℕ → CochainComplex R), Function.Bijective (directSumHomMap P F))
    (S : SeqSystem R) : Function.Bijective (telHomMap P S) := by
  let qMod : DirectSumMod R (fun k => HomK P (S.obj k)) →ₗ[R]
      FilteredColimitMod R (homDirectedSystem P (seqToDirected S)) :=
    directSumLift (A := fun k => HomK P (S.obj k)) fun k =>
      { toFun := colimitModMk (homDirectedSystem P (seqToDirected S)) k
        map_add' := fun x y => colimitModMk_add (homDirectedSystem P (seqToDirected S)) k x y
        map_smul' := fun _ _ => rfl }
  have htel_factor : ∀ a : DirectSumMod R (fun k => HomK P (S.obj k)),
      telHomMap P S (qMod a) = postcompK P (coneInl (oneMinusShift S)) (directSumHomMap P S.obj a) := by
    intro a
    classical
    rcases a.finite_support with ⟨s, hs⟩
    change telHomMap P S (directSumLift _ a) = postcompK P (coneInl (oneMinusShift S)) (directSumLift _ a)
    rw [directSumLift_eq_sum _ a s hs, directSumLift_eq_sum _ a s hs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change telHomMap P S (colimitModMk (homDirectedSystem P (seqToDirected S)) k (a.val k)) =
      postcompK P (coneInl (oneMinusShift S)) (postcompK P (directSumInl S.obj k) (a.val k))
    induction a.val k using Quotient.inductionOn with
    | h f =>
      change Quotient.mk (homKSetoid P (telescopeComplex S)) ((telInl S k).comp f) =
        Quotient.mk (homKSetoid P (telescopeComplex S))
          ((coneInl (oneMinusShift S)).comp ((directSumInl S.obj k).comp f))
      rfl
  let homOneMinusShift : ∀ (T : SeqSystem R),
      DirectSumMod R (fun k => HomK P (T.obj k)) →ₗ[R]
        DirectSumMod R (fun k => HomK P (T.obj k)) := fun T =>
    { toFun := fun a =>
        ⟨fun k => match k with
          | 0 => a.val 0
          | k + 1 => a.val (k + 1) - postcompK P (T.step k) (a.val k), by
          classical
          rcases a.finite_support with ⟨s, hs⟩
          refine ⟨s ∪ s.image (· + 1), fun k hk => ?_⟩
          rw [Finset.mem_union, not_or] at hk
          cases k with
          | zero => exact hs 0 hk.1
          | succ k =>
            have hk' : k ∉ s := fun h => hk.2 (Finset.mem_image.mpr ⟨k, h, rfl⟩)
            change a.val (k + 1) - postcompK P (T.step k) (a.val k) = 0
            rw [hs (k + 1) hk.1, hs k hk', map_zero, sub_zero]⟩
      map_add' := fun a b => by
        apply DirectSumMod.ext'; intro k
        cases k with
        | zero => rfl
        | succ k =>
          change (a.val (k + 1) + b.val (k + 1)) - postcompK P (T.step k) (a.val k + b.val k) =
            (a.val (k + 1) - postcompK P (T.step k) (a.val k)) +
            (b.val (k + 1) - postcompK P (T.step k) (b.val k))
          rw [map_add]; abel
      map_smul' := fun r a => by
        apply DirectSumMod.ext'; intro k
        cases k with
        | zero => rfl
        | succ k =>
          change r • a.val (k + 1) - postcompK P (T.step k) (r • a.val k) =
            r • (a.val (k + 1) - postcompK P (T.step k) (a.val k))
          rw [map_smul, smul_sub] }
  have hhomOMS_inj : ∀ (T : SeqSystem R) (a : DirectSumMod R (fun k => HomK P (T.obj k))),
      homOneMinusShift T a = 0 → a = 0 := by
    intro T a h
    apply DirectSumMod.ext'; intro k
    change a.val k = 0
    induction k with
    | zero => exact congrArg (fun z => z.val 0) h
    | succ k ih =>
      have hk := congrArg (fun z => z.val (k + 1)) h
      change a.val (k + 1) - postcompK P (T.step k) (a.val k) = 0 at hk
      rw [ih, map_zero, sub_zero] at hk
      exact hk
  have hhomOMS_nat : ∀ (T : SeqSystem R) (a : DirectSumMod R (fun k => HomK P (T.obj k))),
      directSumHomMap P T.obj (homOneMinusShift T a) =
        postcompK P (oneMinusShift T) (directSumHomMap P T.obj a) := by
    intro T a
    classical
    rcases a.finite_support with ⟨s, hs⟩
    set N := s.sup id + 1
    have hbound : ∀ k, N ≤ k → a.val k = 0 := fun k hk =>
      hs k fun hmem => by
        have hle : k ≤ s.sup id := Finset.le_sup (f := id) hmem
        omega
    have hsupp1 : ∀ k, k ∉ Finset.range (N + 1) → (homOneMinusShift T a).val k = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      cases k with
      | zero => omega
      | succ k =>
        change a.val (k + 1) - postcompK P (T.step k) (a.val k) = 0
        rw [hbound (k + 1) (by omega), hbound k (by omega), map_zero, sub_zero]
    change directSumLift _ (homOneMinusShift T a) = postcompK P (oneMinusShift T) (directSumLift _ a)
    rw [directSumLift_eq_sum _ (homOneMinusShift T a) (Finset.range (N + 1)) hsupp1,
        directSumLift_eq_sum _ a (Finset.range N) (fun k hk => hbound k (not_lt.mp (Finset.mem_range.not.mp hk))),
        map_sum]
    have hstep_nat : ∀ (k : ℕ) (x : HomK P (T.obj k)),
        postcompK P (oneMinusShift T) (postcompK P (directSumInl T.obj k) x) =
          postcompK P (directSumInl T.obj k) x -
          postcompK P (directSumInl T.obj (k + 1)) (postcompK P (T.step k) x) := by
      intro k x
      induction x using Quotient.inductionOn with
      | h f =>
        apply Quotient.sound
        refine ⟨{
          h := fun _ => 0
          homotopy := fun n v => by
            simp only [LinearMap.zero_apply, map_zero, add_zero]
            change ((oneMinusShift T).f (n + 1) ((directSumInl T.obj k).f (n + 1) (f.f (n + 1) v))) -
                (((directSumInl T.obj k).f (n + 1) (f.f (n + 1) v)) +
                 -((directSumInl T.obj (k + 1)).f (n + 1) ((T.step k).f (n + 1) (f.f (n + 1) v)))) = 0
            apply DirectSumMod.ext'; intro m
            cases m with
            | zero =>
              rw [sub_eq_add_neg]
              change (directSumSingle (R := R) (A := fun j => (T.obj j).X (n + 1)) k (f.f (n + 1) v)).val 0 +
                -((directSumSingle (R := R) (A := fun j => (T.obj j).X (n + 1)) k (f.f (n + 1) v)).val 0 +
                 -(directSumSingle (R := R) (A := fun j => (T.obj j).X (n + 1)) (k + 1)
                    ((T.step k).f (n + 1) (f.f (n + 1) v))).val 0) = 0
              simp [directSumSingle]
            | succ m =>
              rw [sub_eq_add_neg]
              change ((directSumSingle (R := R) (A := fun j => (T.obj j).X (n + 1)) k (f.f (n + 1) v)).val (m + 1) -
                  (T.step m).f (n + 1)
                    ((directSumSingle (R := R) (A := fun j => (T.obj j).X (n + 1)) k (f.f (n + 1) v)).val m)) +
                -((directSumSingle (R := R) (A := fun j => (T.obj j).X (n + 1)) k (f.f (n + 1) v)).val (m + 1) +
                 -(directSumSingle (R := R) (A := fun j => (T.obj j).X (n + 1)) (k + 1)
                    ((T.step k).f (n + 1) (f.f (n + 1) v))).val (m + 1)) = 0
              by_cases hmk : m = k
              · subst hmk; simp [directSumSingle]
              · by_cases hmk1 : m + 1 = k
                · subst hmk1; simp [directSumSingle]
                · simp [directSumSingle, hmk, hmk1] }⟩
    have hlhs : ∀ m, ∑ k ∈ Finset.range (m + 1),
        postcompK P (directSumInl T.obj k) ((homOneMinusShift T a).val k) =
      (∑ k ∈ Finset.range m,
        (postcompK P (directSumInl T.obj k) (a.val k) -
         postcompK P (directSumInl T.obj (k + 1)) (postcompK P (T.step k) (a.val k)))) +
      postcompK P (directSumInl T.obj m) (a.val m) := by
      intro m
      induction m with
      | zero => simp [homOneMinusShift]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        change ((∑ k ∈ Finset.range m,
            (postcompK P (directSumInl T.obj k) (a.val k) -
             postcompK P (directSumInl T.obj (k + 1)) (postcompK P (T.step k) (a.val k)))) +
          postcompK P (directSumInl T.obj m) (a.val m)) +
          postcompK P (directSumInl T.obj (m + 1))
            (a.val (m + 1) - postcompK P (T.step m) (a.val m)) = _
        rw [map_sub]
        abel
    rw [hlhs N, hbound N (le_refl N), map_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => (hstep_nat k (a.val k)).symm
  constructor
  · intro x y hxy
    have hdiff : telHomMap P S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    set z := x - y
    revert hdiff
    induction z using Quotient.inductionOn with
    | h p =>
      intro hdiff
      rcases p with ⟨k, xk⟩
      have hqz : qMod (directSumSingle (A := fun m => HomK P (S.obj m)) k xk) =
          colimitModMk (homDirectedSystem P (seqToDirected S)) k xk := by
        exact directSumLift_single _ k xk
      change telHomMap P S (colimitModMk (homDirectedSystem P (seqToDirected S)) k xk) = 0 at hdiff
      rw [← hqz, htel_factor] at hdiff
      generalize hf : directSumHomMap P S.obj (directSumSingle (A := fun m => HomK P (S.obj m)) k xk) = hDS_a at hdiff
      induction hDS_a using Quotient.inductionOn with
      | h f =>
        obtain ⟨g, hg⟩ := homK_cone_exact_at_D P (oneMinusShift S) f hdiff
        obtain ⟨b, hb⟩ := (hDS S.obj).2 (Quotient.mk (homKSetoid P (directSumComplex S.obj)) g)
        rw [← hb, ← hhomOMS_nat S b, ← hf] at hg
        have heq_a : homOneMinusShift S b =
            directSumSingle (A := fun m => HomK P (S.obj m)) k xk :=
          (hDS S.obj).1 hg
        change colimitModMk (homDirectedSystem P (seqToDirected S)) k xk = 0
        rw [← hqz, ← heq_a]
        classical
        rcases b.finite_support with ⟨sb, hsb⟩
        set M := sb.sup id + 1
        have hbd : ∀ m, M ≤ m → b.val m = 0 := fun m hm =>
          hsb m fun hmem => by
            have hle : m ≤ sb.sup id := Finset.le_sup (f := id) hmem
            omega
        have hsupp : ∀ m, m ∉ Finset.range (M + 1) → (homOneMinusShift S b).val m = 0 := by
          intro m hm
          rw [Finset.mem_range, not_lt] at hm
          cases m with
          | zero => omega
          | succ m =>
            change b.val (m + 1) - postcompK P (S.step m) (b.val m) = 0
            rw [hbd (m + 1) (by omega), hbd m (by omega), map_zero, sub_zero]
        rw [directSumLift_eq_sum _ (homOneMinusShift S b) (Finset.range (M + 1)) hsupp]
        have htele : ∀ n, ∑ m ∈ Finset.range (n + 1),
            colimitModMk (homDirectedSystem P (seqToDirected S)) m ((homOneMinusShift S b).val m) =
            colimitModMk (homDirectedSystem P (seqToDirected S)) n (b.val n) := by
          intro n
          induction n with
          | zero => simp [homOneMinusShift]
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            change colimitModMk (homDirectedSystem P (seqToDirected S)) n (b.val n) +
              colimitModMk (homDirectedSystem P (seqToDirected S)) (n + 1)
                (b.val (n + 1) - postcompK P (S.step n) (b.val n)) = _
            have hsub : colimitModMk (homDirectedSystem P (seqToDirected S)) (n + 1)
                (b.val (n + 1) - postcompK P (S.step n) (b.val n)) =
              colimitModMk (homDirectedSystem P (seqToDirected S)) (n + 1) (b.val (n + 1)) -
              colimitModMk (homDirectedSystem P (seqToDirected S)) (n + 1) (postcompK P (S.step n) (b.val n)) :=
              colimitModMk_sub (homDirectedSystem P (seqToDirected S)) (n + 1)
                (b.val (n + 1)) (postcompK P (S.step n) (b.val n))
            rw [hsub]
            have hstep_eq : colimitModMk (homDirectedSystem P (seqToDirected S)) (n + 1)
                (postcompK P (S.step n) (b.val n)) =
                colimitModMk (homDirectedSystem P (seqToDirected S)) n (b.val n) := by
              have h1 := colimitModMk_eq_of_le (homDirectedSystem P (seqToDirected S))
                (Nat.le_succ n) (b.val n)
              have h2 : (homDirectedSystem P (seqToDirected S)).map (Nat.le_succ n) (b.val n) =
                  postcompK P (S.step n) (b.val n) := by
                induction b.val n using Quotient.inductionOn with
                | h u =>
                  apply Quotient.sound
                  refine ⟨{
                    h := fun _ => 0
                    homotopy := fun deg v => by
                      change (S.mapLe (Nat.le_succ n)).f (deg + 1) (u.f (deg + 1) v) -
                        (S.step n).f (deg + 1) (u.f (deg + 1) v) = _
                      rw [seqSystem_mapLe_succ, sub_self]
                      simp only [LinearMap.zero_apply, map_zero, add_zero]; rfl }⟩
              rw [← h2]; exact h1
            rw [hstep_eq]; abel
        change ∑ m ∈ Finset.range (M + 1), colimitModMk (homDirectedSystem P (seqToDirected S)) m ((homOneMinusShift S b).val m) = 0
        rw [htele M, hbd M (le_refl M)]
        exact colimitModMk_zero (homDirectedSystem P (seqToDirected S)) M
  · intro w
    induction w using Quotient.inductionOn with
    | h w0 =>
      let S' : SeqSystem R :=
        { obj := fun k => shiftComplex (S.obj k)
          step := fun k => shiftMap (S.step k) }
      have hout : postcompK P (coneOut (oneMinusShift S))
          (Quotient.mk (homKSetoid P (telescopeComplex S)) w0) = 0 := by
        have hcomp0 := homK_cone_comp_out P (oneMinusShift S) w0
        set y := postcompK P (coneOut (oneMinusShift S))
          (Quotient.mk (homKSetoid P (telescopeComplex S)) w0)
        obtain ⟨a, ha⟩ := (hDS S'.obj).2 (postcompK P (shiftDirectSumIso S.obj) y)
        have hcomm : postcompK P (shiftDirectSumIso S.obj)
            (postcompK P (shiftMap (oneMinusShift S)) y) =
            postcompK P (oneMinusShift S') (postcompK P (shiftDirectSumIso S.obj) y) := by
          induction y using Quotient.inductionOn with
          | h u => rfl
        have hzero1 : directSumHomMap P S'.obj (homOneMinusShift S' a) = 0 := by
          rw [hhomOMS_nat S' a, ha, ← hcomm, hcomp0, map_zero]
        have ha0 : homOneMinusShift S' a = 0 := by
          apply (hDS S'.obj).1
          rw [hzero1, map_zero]
        have ha_zero : a = 0 := hhomOMS_inj S' a ha0
        rw [ha_zero, map_zero] at ha
        have hinv : postcompK P (shiftDirectSumIsoInv S.obj)
            (postcompK P (shiftDirectSumIso S.obj) y) = y := by
          induction y using Quotient.inductionOn with
          | h u => rfl
        rw [← hinv, ← ha, map_zero]
      obtain ⟨f, hf⟩ := homK_cone_exact_at_Cone P (oneMinusShift S) w0 hout
      obtain ⟨a, ha⟩ := (hDS S.obj).2 (Quotient.mk (homKSetoid P (directSumComplex S.obj)) f)
      refine ⟨qMod a, ?_⟩
      rw [htel_factor, ha, hf]

private def partialSumComplex {R : Type} [CommRing R] (F : ℕ → CochainComplex R) (m : ℕ) :
    CochainComplex R where
  X n := (j : Fin (m + 1)) → (F j.1).X n
  d n :=
    { toFun := fun x j => (F j.1).d n (x j)
      map_add' := fun x y => funext fun j => map_add ((F j.1).d n) (x j) (y j)
      map_smul' := fun r x => funext fun j => map_smul ((F j.1).d n) r (x j) }
  d_comp_d n x := funext fun j => (F j.1).d_comp_d n (x j)

private def partialSumSeq {R : Type} [CommRing R] (F : ℕ → CochainComplex R) : SeqSystem R where
  obj := partialSumComplex F
  step m :=
    { f := fun n =>
        { toFun := fun x j => if h : j.1 < m + 1 then x ⟨j.1, h⟩ else (0 : (F j.1).X n)
          map_add' := fun x y => funext fun j => by
            change (if h : j.1 < m + 1 then (x + y) ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
              (if h : j.1 < m + 1 then x ⟨j.1, h⟩ else 0) +
              (if h : j.1 < m + 1 then y ⟨j.1, h⟩ else 0)
            by_cases h : j.1 < m + 1
            · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
            · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
          map_smul' := fun r x => funext fun j => by
            change (if h : j.1 < m + 1 then (r • x) ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
              r • (if h : j.1 < m + 1 then x ⟨j.1, h⟩ else 0)
            by_cases h : j.1 < m + 1
            · rw [dif_pos h, dif_pos h]; rfl
            · rw [dif_neg h, dif_neg h, smul_zero] }
      comm := fun n x => funext fun j => by
        change (F j.1).d n (if h : j.1 < m + 1 then x ⟨j.1, h⟩ else 0) =
          if h : j.1 < m + 1 then (F j.1).d n (x ⟨j.1, h⟩) else 0
        by_cases h : j.1 < m + 1 <;> simp [h] }

private lemma partialSumSeq_mapLe_val {R : Type} [CommRing R] (F : ℕ → CochainComplex R)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (n : ℤ) (x : (partialSumComplex F m₁).X n) (j : Fin (m₂ + 1)) :
    ((partialSumSeq F).mapLe hle).f n x j =
      if h : j.1 < m₁ + 1 then x ⟨j.1, h⟩ else (0 : (F j.1).X n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hiter : ∀ (k : ℕ) (y : (partialSumComplex F m₁).X n) (j' : Fin (m₁ + k + 1)),
      ((partialSumSeq F).iterStep m₁ k).f n y j' =
        if h : j'.1 < m₁ + 1 then y ⟨j'.1, h⟩ else (0 : (F j'.1).X n) := by
    intro k
    induction k with
    | zero =>
      intro y j'
      have hj : j'.1 < m₁ + 1 := j'.2
      change y j' = if h : j'.1 < m₁ + 1 then y ⟨j'.1, h⟩ else 0
      rw [dif_pos hj]
    | succ k ih =>
      intro y j'
      change (if h1 : j'.1 < m₁ + k + 1 then
          ((partialSumSeq F).iterStep m₁ k).f n y ⟨j'.1, h1⟩ else (0 : (F j'.1).X n)) = _
      by_cases h1 : j'.1 < m₁ + k + 1
      · rw [dif_pos h1, ih y ⟨j'.1, h1⟩]
      · have h2 : ¬ (j'.1 < m₁ + 1) := by omega
        rw [dif_neg h1, dif_neg h2]
  have hgen : ∀ (a : ℕ) (ha : a = d) (ea : m₁ + a = m₁ + d),
      (ea ▸ (partialSumSeq F).iterStep m₁ a).f n x j =
        if h : j.1 < m₁ + 1 then x ⟨j.1, h⟩ else (0 : (F j.1).X n) := by
    intro a ha ea
    subst ha
    exact hiter a x j
  exact hgen (m₁ + d - m₁) (Nat.add_sub_cancel_left m₁ d) (Nat.add_sub_of_le hle)

private def partialSumEval {R : Type} [CommRing R] (F : ℕ → CochainComplex R)
    (n : ℤ) (m : ℕ) : (partialSumComplex F m).X n →ₗ[R] (directSumComplex F).X n where
  toFun x :=
    ⟨fun k => if h : k < m + 1 then x ⟨k, h⟩ else (0 : (F k).X n),
     ⟨Finset.range (m + 1), fun k hk => by
       rw [Finset.mem_range, not_lt] at hk
       simp [not_lt.mpr hk]⟩⟩
  map_add' x y := by
    apply DirectSumMod.ext'; intro k
    change (if h : k < m + 1 then (x + y) ⟨k, h⟩ else (0 : (F k).X n)) =
      (if h : k < m + 1 then x ⟨k, h⟩ else 0) + (if h : k < m + 1 then y ⟨k, h⟩ else 0)
    by_cases h : k < m + 1
    · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' r x := by
    apply DirectSumMod.ext'; intro k
    change (if h : k < m + 1 then (r • x) ⟨k, h⟩ else (0 : (F k).X n)) =
      r • (if h : k < m + 1 then x ⟨k, h⟩ else 0)
    by_cases h : k < m + 1
    · rw [dif_pos h, dif_pos h]; rfl
    · rw [dif_neg h, dif_neg h, smul_zero]

private def partialSumPhi {R : Type} [CommRing R] (F : ℕ → CochainComplex R) :
    CochainMap (telescopeComplex (partialSumSeq F)) (directSumComplex F) where
  f n :=
    { toFun := fun p => directSumLift (A := fun m => (partialSumComplex F m).X n)
        (partialSumEval F n) p.2
      map_add' := fun p q => map_add (directSumLift (A := fun m => (partialSumComplex F m).X n)
        (partialSumEval F n)) p.2 q.2
      map_smul' := fun r p => map_smul (directSumLift (A := fun m => (partialSumComplex F m).X n)
        (partialSumEval F n)) r p.2 }
  comm n p := by
    rcases p with ⟨p1, p2⟩
    let t1 : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1)) :=
      (oneMinusShift (partialSumSeq F)).f (n + 1) p1
    let t2 : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1)) :=
      (directSumComplex (partialSumSeq F).obj).d n p2
    change (directSumComplex F).d n
        (directSumLift (A := fun m => (partialSumComplex F m).X n) (partialSumEval F n) p2) =
      directSumLift (A := fun m => (partialSumComplex F m).X (n + 1)) (partialSumEval F (n + 1)) (t1 + t2)
    rw [map_add]
    have hkill : directSumLift (A := fun m => (partialSumComplex F m).X (n + 1))
        (partialSumEval F (n + 1)) ((oneMinusShift (partialSumSeq F)).f (n + 1) p1) = 0 := by
      classical
      rcases p1.finite_support with ⟨sp, hsp⟩
      set N := sp.sup id + 1
      have hbd : ∀ m, N ≤ m → p1.val m = 0 := fun m hm =>
        hsp m fun hmem => by
          have hle : m ≤ sp.sup id := Finset.le_sup (f := id) hmem
          omega
      have hsupp : ∀ m, m ∉ Finset.range (N + 1) →
          ((oneMinusShift (partialSumSeq F)).f (n + 1) p1).val m = 0 := by
        intro m hm
        rw [Finset.mem_range, not_lt] at hm
        cases m with
        | zero => omega
        | succ m =>
          change p1.val (m + 1) - ((partialSumSeq F).step m).f (n + 1) (p1.val m) = 0
          rw [hbd (m + 1) (by omega), hbd m (by omega), map_zero, sub_zero]
      rw [directSumLift_eq_sum (partialSumEval F (n + 1)) _ (Finset.range (N + 1)) hsupp]
      have hstep : ∀ m (x : (partialSumComplex F m).X (n + 1)),
          partialSumEval F (n + 1) (m + 1) (((partialSumSeq F).step m).f (n + 1) x) =
          partialSumEval F (n + 1) m x := by
        intro m x
        apply DirectSumMod.ext'; intro k
        change (if h1 : k < m + 1 + 1 then
            (if h2 : k < m + 1 then x ⟨k, h2⟩ else (0 : (F k).X (n + 1))) else 0) =
          (if h2 : k < m + 1 then x ⟨k, h2⟩ else 0)
        by_cases h2 : k < m + 1
        · have h1 : k < m + 1 + 1 := by omega
          simp [h1, h2]
        · by_cases h1 : k < m + 1 + 1 <;> simp [h1, h2]
      have htele : ∀ m, ∑ j ∈ Finset.range (m + 1),
          partialSumEval F (n + 1) j (((oneMinusShift (partialSumSeq F)).f (n + 1) p1).val j) =
          partialSumEval F (n + 1) m (p1.val m) := by
        intro m
        induction m with
        | zero => rw [Finset.sum_range_one]; rfl
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          let v1 : (partialSumComplex F (m + 1)).X (n + 1) := p1.val (m + 1)
          let v2 : (partialSumComplex F (m + 1)).X (n + 1) := ((partialSumSeq F).step m).f (n + 1) (p1.val m)
          change partialSumEval F (n + 1) m (p1.val m) +
            partialSumEval F (n + 1) (m + 1) (v1 - v2) =
            partialSumEval F (n + 1) (m + 1) v1
          rw [map_sub, hstep m (p1.val m)]
          abel
      rw [htele N, hbd N (le_refl N)]
      exact map_zero (partialSumEval F (n + 1) N)
    rw [hkill, zero_add]
    classical
    rcases p2.finite_support with ⟨s2, hs2⟩
    have hsupp2 : ∀ m, m ∉ s2 → ((directSumComplex (partialSumSeq F).obj).d n p2).val m = 0 := by
      intro m hm
      change (partialSumComplex F m).d n (p2.val m) = 0
      rw [hs2 m hm]; exact map_zero ((partialSumComplex F m).d n)
    rw [directSumLift_eq_sum (partialSumEval F n) p2 s2 hs2,
        directSumLift_eq_sum (partialSumEval F (n + 1)) t2 s2 hsupp2,
        map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    apply DirectSumMod.ext'; intro k
    change (F k).d n (if h : k < m + 1 then p2.val m ⟨k, h⟩ else 0) =
      if h : k < m + 1 then (F k).d n (p2.val m ⟨k, h⟩) else 0
    by_cases h : k < m + 1 <;> simp [h]

private def castNat {R : Type} [CommRing R] (F : ℕ → CochainComplex R) (n : ℤ)
    {a b : ℕ} (h : a = b) (x : (F a).X n) : (F b).X n :=
  h ▸ x

private lemma castNat_zero {R : Type} [CommRing R] (F : ℕ → CochainComplex R) (n : ℤ)
    {a b : ℕ} (h : a = b) : castNat F n h 0 = 0 := by
  subst h; rfl

private lemma castNat_add {R : Type} [CommRing R] (F : ℕ → CochainComplex R) (n : ℤ)
    {a b : ℕ} (h : a = b) (x y : (F a).X n) :
    castNat F n h (x + y) = castNat F n h x + castNat F n h y := by
  subst h; rfl

private lemma castNat_smul {R : Type} [CommRing R] (F : ℕ → CochainComplex R) (n : ℤ)
    {a b : ℕ} (h : a = b) (r : R) (x : (F a).X n) :
    castNat F n h (r • x) = r • castNat F n h x := by
  subst h; rfl

private lemma castNat_d {R : Type} [CommRing R] (F : ℕ → CochainComplex R) (n : ℤ)
    {a b : ℕ} (h : a = b) (x : (F a).X n) :
    (F b).d n (castNat F n h x) = castNat F (n + 1) h ((F a).d n x) := by
  subst h; rfl

private def partialSumPsi {R : Type} [CommRing R] (F : ℕ → CochainComplex R) :
    CochainMap (directSumComplex F) (telescopeComplex (partialSumSeq F)) where
  f n :=
    { toFun := fun a =>
        ((0 : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1))),
         ⟨fun m j => if h : m = j.1 then castNat F n h (a.val m) else (0 : (F j.1).X n), by
           rcases a.finite_support with ⟨s, hs⟩
           refine ⟨s, fun m hm => funext fun j => ?_⟩
           change (if h : m = j.1 then castNat F n h (a.val m) else (0 : (F j.1).X n)) = 0
           by_cases h : m = j.1
           · rw [dif_pos h, hs m hm, castNat_zero]
           · rw [dif_neg h]⟩)
      map_add' := fun a b => by
        apply Prod.ext
        · change (0 : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1))) = 0 + 0
          rw [add_zero]
        · apply DirectSumMod.ext'; intro m; funext j
          change (if h : m = j.1 then castNat F n h (a.val m + b.val m) else (0 : (F j.1).X n)) =
            (if h : m = j.1 then castNat F n h (a.val m) else 0) +
            (if h : m = j.1 then castNat F n h (b.val m) else 0)
          by_cases h : m = j.1
          · rw [dif_pos h, dif_pos h, dif_pos h, castNat_add]
          · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      map_smul' := fun r a => by
        apply Prod.ext
        · change (0 : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1))) = r • 0
          rw [smul_zero]
        · apply DirectSumMod.ext'; intro m; funext j
          change (if h : m = j.1 then castNat F n h (r • a.val m) else (0 : (F j.1).X n)) =
            r • (if h : m = j.1 then castNat F n h (a.val m) else 0)
          by_cases h : m = j.1
          · rw [dif_pos h, dif_pos h, castNat_smul]
          · rw [dif_neg h, dif_neg h, smul_zero] }
  comm n a := by
    apply Prod.ext
    · change -(directSumComplex (partialSumSeq F).obj).d (n + 1) 0 = 0
      rw [map_zero, neg_zero]
    · change (oneMinusShift (partialSumSeq F)).f (n + 1) 0 + _ = _
      rw [map_zero, zero_add]
      apply DirectSumMod.ext'; intro m; funext j
      change (F j.1).d n (if h : m = j.1 then castNat F n h (a.val m) else 0) =
        if h : m = j.1 then castNat F (n + 1) h ((F m).d n (a.val m)) else 0
      by_cases h : m = j.1
      · rw [dif_pos h, dif_pos h, castNat_d]
      · rw [dif_neg h, dif_neg h, map_zero]

private lemma partialSum_phi_comp_psi {R : Type} [CommRing R] (F : ℕ → CochainComplex R) :
    (partialSumPhi F).comp (partialSumPsi F) = CochainMap.id (directSumComplex F) := by
  have hfun : ∀ n (a : (directSumComplex F).X n),
      ((partialSumPhi F).comp (partialSumPsi F)).f n a = a := by
    intro n a
    classical
    rcases a.finite_support with ⟨s, hs⟩
    let b : DirectSumMod R (fun m => (partialSumComplex F m).X n) := ((partialSumPsi F).f n a).2
    have hb : ∀ m, m ∉ s → b.val m = 0 := fun m hm => funext fun j => by
      change (if h : m = j.1 then castNat F n h (a.val m) else (0 : (F j.1).X n)) = 0
      by_cases h : m = j.1
      · rw [dif_pos h, hs m hm, castNat_zero]
      · rw [dif_neg h]
    change directSumLift (A := fun m => (partialSumComplex F m).X n) (partialSumEval F n) b = a
    rw [directSumLift_eq_sum (A := fun m => (partialSumComplex F m).X n) _ b s hb]
    apply DirectSumMod.ext'; intro k
    have hval_sum : ∀ (t : Finset ℕ) (g : ℕ → (directSumComplex F).X n),
        (∑ m ∈ t, g m).val k = ∑ m ∈ t, (g m).val k := by
      intro t g
      induction t using Finset.induction with
      | empty => rfl
      | @insert x t hxt ih =>
        rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
        exact congrArg ((g x).val k + ·) ih
    rw [hval_sum]
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single k]
      · have hlt : k < k + 1 := Nat.lt_succ_self k
        change (if h : k < k + 1 then
            (if h' : k = k then castNat F n h' (a.val k) else (0 : (F k).X n)) else 0) = a.val k
        rw [dif_pos hlt, dif_pos rfl]; rfl
      · intro m _ hmk
        change (if h : k < m + 1 then
            (if h' : m = k then castNat F n h' (a.val m) else (0 : (F k).X n)) else 0) = 0
        by_cases h : k < m + 1
        · rw [dif_pos h, dif_neg hmk]
        · rw [dif_neg h]
      · intro hnot; exact absurd hk hnot
    · rw [hs k hk]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmk : m ≠ k := fun h => hk (h ▸ hm)
      change (if h : k < m + 1 then
          (if h' : m = k then castNat F n h' (a.val m) else (0 : (F k).X n)) else 0) = 0
      by_cases h : k < m + 1
      · rw [dif_pos h, dif_neg hmk]
      · rw [dif_neg h]
  cases h1 : (partialSumPhi F).comp (partialSumPsi F)
  congr 1
  funext n
  ext a
  have := hfun n a
  rw [h1] at this
  exact this

private lemma partialSum_psi_comp_phi_homotopic {R : Type} [CommRing R] (F : ℕ → CochainComplex R) :
    ChainHomotopic (CochainMap.id (telescopeComplex (partialSumSeq F)))
      ((partialSumPsi F).comp (partialSumPhi F)) := by
  classical
  have hsum_indep : ∀ (n : ℤ) (x : DirectSumMod R (fun m => (partialSumComplex F m).X n))
      (M₁ M₂ : ℕ) (h1 : ∀ i, M₁ ≤ i → x.val i = 0) (h2 : ∀ i, M₂ ≤ i → x.val i = 0)
      (m : ℕ) (j : Fin (m + 1)),
      (∑ i ∈ (Finset.range M₁).filter (fun i => m < i),
        if h : j.1 < i + 1 then x.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
      (∑ i ∈ (Finset.range M₂).filter (fun i => m < i),
        if h : j.1 < i + 1 then x.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) := by
    intro n x M₁ M₂ h1 h2 m j
    let M := max M₁ M₂
    have hA : (∑ i ∈ (Finset.range M₁).filter (fun i => m < i),
        if h : j.1 < i + 1 then x.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
      (∑ i ∈ (Finset.range M).filter (fun i => m < i),
        if h : j.1 < i + 1 then x.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) := by
      apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (le_max_left _ _)))
      intro i hi hnot
      have hi' : ¬ (i < M₁) := fun hlt =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hi).2⟩)
      have hx0 := h1 i (not_lt.mp hi')
      by_cases h : j.1 < i + 1
      · rw [dif_pos h, hx0]; rfl
      · rw [dif_neg h]
    have hB : (∑ i ∈ (Finset.range M₂).filter (fun i => m < i),
        if h : j.1 < i + 1 then x.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
      (∑ i ∈ (Finset.range M).filter (fun i => m < i),
        if h : j.1 < i + 1 then x.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) := by
      apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (le_max_right _ _)))
      intro i hi hnot
      have hi' : ¬ (i < M₂) := fun hlt =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hi).2⟩)
      have hx0 := h2 i (not_lt.mp hi')
      by_cases h : j.1 < i + 1
      · rw [dif_pos h, hx0]; rfl
      · rw [dif_neg h]
    rw [hA, hB]
  have hsup_bd : ∀ {α : ℕ → Type} [∀ m, Zero (α m)] (s : Finset ℕ) (f : ∀ m, α m),
      (∀ i, i ∉ s → f i = 0) → ∀ i, s.sup id + 1 ≤ i → f i = 0 := by
    intro α _ s f hs i hi
    apply hs i
    intro hmem
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
  let uMap : ∀ n, DirectSumMod R (fun m => (partialSumComplex F m).X n) →ₗ[R]
      DirectSumMod R (fun m => (partialSumComplex F m).X n) := fun n =>
    { toFun := fun b =>
        let s := Classical.choose b.finite_support
        let N := s.sup id + 1
        ⟨fun m j => -(∑ i ∈ (Finset.range N).filter (fun i => m < i),
            if h : j.1 < i + 1 then b.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)),
         ⟨Finset.range N, fun m hm => funext fun j => by
           rw [Finset.mem_range, not_lt] at hm
           have hemp : (Finset.range N).filter (fun i => m < i) = ∅ := by
             ext i
             simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
             omega
           change -(∑ i ∈ (Finset.range N).filter (fun i => m < i),
             if h : j.1 < i + 1 then b.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) = 0
           rw [hemp, Finset.sum_empty, neg_zero]⟩⟩
      map_add' := fun a b => by
        apply DirectSumMod.ext'; intro m; funext j
        set sab := Classical.choose (a + b).finite_support
        set sa := Classical.choose a.finite_support
        set sb := Classical.choose b.finite_support
        set M := max (sab.sup id + 1) (max (sa.sup id + 1) (sb.sup id + 1))
        have hbd_ab := hsup_bd sab (a + b).val (Classical.choose_spec (a + b).finite_support)
        have hbd_a := hsup_bd sa a.val (Classical.choose_spec a.finite_support)
        have hbd_b := hsup_bd sb b.val (Classical.choose_spec b.finite_support)
        change -(∑ i ∈ (Finset.range (sab.sup id + 1)).filter (fun i => m < i),
            if h : j.1 < i + 1 then (a + b).val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
          -(∑ i ∈ (Finset.range (sa.sup id + 1)).filter (fun i => m < i),
            if h : j.1 < i + 1 then a.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) +
          -(∑ i ∈ (Finset.range (sb.sup id + 1)).filter (fun i => m < i),
            if h : j.1 < i + 1 then b.val i ⟨j.1, h⟩ else (0 : (F j.1).X n))
        rw [hsum_indep n (a + b) _ M hbd_ab (fun i hi => hbd_ab i (le_trans (le_max_left _ _) hi)) m j,
            hsum_indep n a _ M hbd_a (fun i hi => hbd_a i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi)) m j,
            hsum_indep n b _ M hbd_b (fun i hi => hbd_b i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi)) m j,
            ← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j.1 < i + 1
        · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
        · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      map_smul' := fun r a => by
        apply DirectSumMod.ext'; intro m; funext j
        set sra := Classical.choose (r • a).finite_support
        set sa := Classical.choose a.finite_support
        set M := max (sra.sup id + 1) (sa.sup id + 1)
        have hbd_ra := hsup_bd sra (r • a).val (Classical.choose_spec (r • a).finite_support)
        have hbd_a := hsup_bd sa a.val (Classical.choose_spec a.finite_support)
        change -(∑ i ∈ (Finset.range (sra.sup id + 1)).filter (fun i => m < i),
            if h : j.1 < i + 1 then (r • a).val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
          r • (-(∑ i ∈ (Finset.range (sa.sup id + 1)).filter (fun i => m < i),
            if h : j.1 < i + 1 then a.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)))
        rw [hsum_indep n (r • a) _ M hbd_ra (fun i hi => hbd_ra i (le_trans (le_max_left _ _) hi)) m j,
            hsum_indep n a _ M hbd_a (fun i hi => hbd_a i (le_trans (le_max_right _ _) hi)) m j,
            smul_neg]
        congr 1
        rw [my_smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j.1 < i + 1
        · rw [dif_pos h, dif_pos h]; rfl
        · rw [dif_neg h, dif_neg h, smul_zero] }
  have hu_eval : ∀ (n : ℤ) (b : DirectSumMod R (fun m => (partialSumComplex F m).X n))
      (M : ℕ) (hM : ∀ i, M ≤ i → b.val i = 0) (m : ℕ) (j : Fin (m + 1)),
      (uMap n b).val m j = -(∑ i ∈ (Finset.range M).filter (fun i => m < i),
        if h : j.1 < i + 1 then b.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) := by
    intro n b M hM m j
    set sb := Classical.choose b.finite_support
    have hM₁ := hsup_bd sb b.val (Classical.choose_spec b.finite_support)
    change -(∑ i ∈ (Finset.range (sb.sup id + 1)).filter (fun i => m < i),
        if h : j.1 < i + 1 then b.val i ⟨j.1, h⟩ else (0 : (F j.1).X n)) = _
    congr 1
    exact hsum_indep n b _ M hM₁ hM m j
  have hu_comm : ∀ n (b : DirectSumMod R (fun m => (partialSumComplex F m).X n)),
      (directSumComplex (partialSumSeq F).obj).d n (uMap n b) =
        uMap (n + 1) ((directSumComplex (partialSumSeq F).obj).d n b) := by
    intro n b
    rcases b.finite_support with ⟨sb, hsb⟩
    set M := sb.sup id + 1
    have hM := hsup_bd sb b.val hsb
    have hMd : ∀ i, M ≤ i → ((directSumComplex (partialSumSeq F).obj).d n b).val i = 0 := fun i hi => by
      change (partialSumComplex F i).d n (b.val i) = 0
      rw [hM i hi, map_zero]
    apply DirectSumMod.ext'; intro m; funext j
    change (F j.1).d n ((uMap n b).val m j) = _
    rw [hu_eval n b M hM m j, hu_eval (n + 1) _ M hMd m j, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j.1 < i + 1
    · rw [dif_pos h, dif_pos h]; rfl
    · rw [dif_neg h, dif_neg h, map_zero]
  have hu_left : ∀ n (p1 : DirectSumMod R (fun m => (partialSumComplex F m).X n)),
      uMap n ((oneMinusShift (partialSumSeq F)).f n p1) = p1 := by
    intro n p1
    rcases p1.finite_support with ⟨sp, hsp⟩
    set N := sp.sup id + 1
    have hN := hsup_bd sp p1.val hsp
    have hN1 : ∀ i, N + 1 ≤ i → ((oneMinusShift (partialSumSeq F)).f n p1).val i = 0 := fun i hi => by
      cases i with
      | zero => omega
      | succ i =>
        let v1 : (partialSumComplex F (i + 1)).X n := p1.val (i + 1)
        let v2 : (partialSumComplex F (i + 1)).X n := ((partialSumSeq F).step i).f n (p1.val i)
        change v1 - v2 = 0
        have hv1 : v1 = 0 := hN (i + 1) (by omega)
        have hv2 : v2 = 0 := by
          change ((partialSumSeq F).step i).f n (p1.val i) = 0
          rw [hN i (by omega)]; exact map_zero (((partialSumSeq F).step i).f n)
        rw [hv1, hv2, sub_zero]
    apply DirectSumMod.ext'; intro m; funext j
    by_cases hmN : m < N
    · rw [hu_eval n _ (N + 1) hN1 m j]
      have htele : ∀ d : ℕ,
          (∑ i ∈ (Finset.range (m + 1 + d)).filter (fun i => m < i),
            if h : j.1 < i + 1 then
              ((oneMinusShift (partialSumSeq F)).f n p1).val i ⟨j.1, h⟩
            else (0 : (F j.1).X n)) =
          (if h : j.1 < m + d + 1 then p1.val (m + d) ⟨j.1, h⟩ else (0 : (F j.1).X n)) - p1.val m j := by
        intro d
        induction d with
        | zero =>
          have hemp : (Finset.range (m + 1 + 0)).filter (fun i => m < i) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
          rw [hemp, Finset.sum_empty]; simp only [Nat.add_zero]; rw [dif_pos j.2, sub_self]
        | succ d ih =>
          have hfilt : (Finset.range (m + 1 + (d + 1))).filter (fun i => m < i) =
              insert (m + d + 1) ((Finset.range (m + 1 + d)).filter (fun i => m < i)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
          have hnot : m + d + 1 ∉ (Finset.range (m + 1 + d)).filter (fun i => m < i) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.sum_insert hnot, ih]
          have hj1 : j.1 < m + d + 1 + 1 := by have := j.2; omega
          have hj0 : j.1 < m + d + 1 := by have := j.2; omega
          rw [dif_pos hj1, dif_pos hj0]
          change (p1.val (m + d + 1) ⟨j.1, hj1⟩ -
              (if h : j.1 < m + d + 1 then p1.val (m + d) ⟨j.1, h⟩ else (0 : (F j.1).X n))) +
            (p1.val (m + d) ⟨j.1, hj0⟩ - p1.val m j) =
            (if h : j.1 < m + (d + 1) + 1 then p1.val (m + (d + 1)) ⟨j.1, h⟩ else (0 : (F j.1).X n)) - p1.val m j
          have hj1' : j.1 < m + (d + 1) + 1 := by omega
          rw [dif_pos hj0, dif_pos hj1']
          change (p1.val (m + d + 1) ⟨j.1, hj1⟩ - p1.val (m + d) ⟨j.1, hj0⟩) +
            (p1.val (m + d) ⟨j.1, hj0⟩ - p1.val m j) =
            p1.val (m + d + 1) ⟨j.1, hj1⟩ - p1.val m j
          abel
      have hNd : N + 1 = m + 1 + (N - m) := by omega
      rw [hNd, htele (N - m)]
      have hmNm : m + (N - m) = N := by omega
      have h0 : (if h : j.1 < m + (N - m) + 1 then p1.val (m + (N - m)) ⟨j.1, h⟩ else (0 : (F j.1).X n)) = 0 := by
        rw [hmNm]
        by_cases h : j.1 < N + 1
        · rw [dif_pos h, hN N (le_refl N)]; rfl
        · rw [dif_neg h]
      rw [h0, zero_sub, neg_neg]
    · rw [hu_eval n _ (N + 1) hN1 m j, hN m (not_lt.mp hmN)]
      have hemp : (Finset.range (N + 1)).filter (fun i => m < i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
      rw [hemp, Finset.sum_empty, neg_zero]; rfl
  have hu_right : ∀ n (p2 : (directSumComplex (partialSumSeq F).obj).X n),
      (oneMinusShift (partialSumSeq F)).f n (uMap n p2) =
        p2 - ((partialSumPsi F).f n ((partialSumPhi F).f n (0, p2))).2 := by
    intro n p2
    rcases p2.finite_support with ⟨s2, hs2⟩
    set N := s2.sup id + 1
    have hN := hsup_bd s2 p2.val hs2
    have hphi_val : ∀ k : ℕ, ((partialSumPhi F).f n (0, p2)).val k =
        ∑ i ∈ Finset.range N, if h : k < i + 1 then p2.val i ⟨k, h⟩ else (0 : (F k).X n) := by
      intro k
      change (directSumLift (partialSumEval F n) p2).val k = _
      rw [directSumLift_eq_sum (partialSumEval F n) p2 (Finset.range N)
          (fun i hi => hN i (not_lt.mp (Finset.mem_range.not.mp hi)))]
      have hval_sum : ∀ (t : Finset ℕ) (g : ℕ → (directSumComplex F).X n),
          (∑ i ∈ t, g i).val k = ∑ i ∈ t, (g i).val k := by
        intro t g
        induction t using Finset.induction with
        | empty => rfl
        | @insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
          exact congrArg ((g x).val k + ·) ih
      rw [hval_sum]
      rfl
    apply DirectSumMod.ext'; intro m; funext j
    cases m with
    | zero =>
      have hj0 : j.1 = 0 := by have := j.2; omega
      rw [sub_eq_add_neg]
      change (uMap n p2).val 0 j =
        p2.val 0 j + -(if h : 0 = j.1 then castNat F n h (((partialSumPhi F).f n (0, p2)).val 0) else 0)
      rw [← sub_eq_add_neg]
      rw [hu_eval n p2 N hN 0 j]
      have hjEq : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hj0
      subst hjEq
      rw [dif_pos rfl]
      change -(∑ i ∈ (Finset.range N).filter (fun i => 0 < i),
          if h : 0 < i + 1 then p2.val i ⟨0, h⟩ else (0 : (F 0).X n)) =
        p2.val 0 ⟨0, Nat.zero_lt_one⟩ - ((partialSumPhi F).f n (0, p2)).val 0
      rw [hphi_val 0]
      have hsplit : (Finset.range N) =
          insert 0 ((Finset.range N).filter (fun i => 0 < i)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
      have h0not : 0 ∉ (Finset.range N).filter (fun i => 0 < i) := by
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      conv_rhs => rw [hsplit]
      rw [Finset.sum_insert h0not, dif_pos Nat.zero_lt_one, sub_add_eq_sub_sub, sub_self, zero_sub]
    | succ m =>
      rw [sub_eq_add_neg]
      change (uMap n p2).val (m + 1) j -
          (if h : j.1 < m + 1 then (uMap n p2).val m ⟨j.1, h⟩ else (0 : (F j.1).X n)) =
        p2.val (m + 1) j + -(if h : m + 1 = j.1 then
          castNat F n h (((partialSumPhi F).f n (0, p2)).val (m + 1)) else 0)
      rw [← sub_eq_add_neg]
      rw [hu_eval n p2 N hN (m + 1) j]
      by_cases hj : j.1 < m + 1
      · have hjne : m + 1 ≠ j.1 := by omega
        rw [dif_pos hj, dif_neg hjne, sub_zero, hu_eval n p2 N hN m ⟨j.1, hj⟩]
        by_cases hmN : m + 1 < N
        · have hfilt : (Finset.range N).filter (fun i => m < i) =
              insert (m + 1) ((Finset.range N).filter (fun i => m + 1 < i)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ (Finset.range N).filter (fun i => m + 1 < i) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.sum_insert hnot, dif_pos j.2]
          abel
        · have hemp1 : (Finset.range N).filter (fun i => m + 1 < i) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
          have hemp2 : (Finset.range N).filter (fun i => m < i) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
          rw [hemp1, hemp2, hN (m + 1) (not_lt.mp hmN)]
          simp only [Finset.sum_empty, neg_zero, sub_zero]; rfl
      · have hjeq : j.1 = m + 1 := by have := j.2; omega
        rw [dif_neg hj, sub_zero]
        have hjFin : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hjeq
        subst hjFin
        rw [dif_pos rfl]
        change -(∑ i ∈ (Finset.range N).filter (fun i => m + 1 < i),
            if h : m + 1 < i + 1 then p2.val i ⟨m + 1, h⟩ else (0 : (F (m + 1)).X n)) =
          p2.val (m + 1) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ -
            ((partialSumPhi F).f n (0, p2)).val (m + 1)
        rw [hphi_val (m + 1)]
        have hsum_ge : (∑ i ∈ Finset.range N,
              if h : m + 1 < i + 1 then p2.val i ⟨m + 1, h⟩ else (0 : (F (m + 1)).X n)) =
            (∑ i ∈ (Finset.range N).filter (fun i => m < i),
              if h : m + 1 < i + 1 then p2.val i ⟨m + 1, h⟩ else (0 : (F (m + 1)).X n)) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i hi hnot
          have hle : ¬ (m + 1 < i + 1) := by
            simp only [Finset.mem_filter, hi, true_and] at hnot
            omega
          rw [dif_neg hle]
        rw [hsum_ge]
        by_cases hmN : m + 1 < N
        · have hfilt : (Finset.range N).filter (fun i => m < i) =
              insert (m + 1) ((Finset.range N).filter (fun i => m + 1 < i)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ (Finset.range N).filter (fun i => m + 1 < i) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.sum_insert hnot, dif_pos (Nat.lt_succ_self (m + 1))]
          abel
        · have hemp1 : (Finset.range N).filter (fun i => m + 1 < i) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
          have hemp2 : (Finset.range N).filter (fun i => m < i) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
          rw [hemp1, hemp2, hN (m + 1) (not_lt.mp hmN)]
          simp only [Finset.sum_empty, neg_zero, sub_zero]
          change (0 : (F (m + 1)).X n) = (0 : (partialSumComplex F (m + 1)).X n) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          rfl
  refine ⟨{
    h := fun n =>
      { toFun := fun p => (uMap (n + 1) p.2, 0)
        map_add' := fun p q => by
          rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          apply Prod.ext
          · change uMap (n + 1) (p2 + q2) = uMap (n + 1) p2 + uMap (n + 1) q2
            exact map_add (uMap (n + 1)) p2 q2
          · change (0 : DirectSumMod R (fun m => (partialSumComplex F m).X n)) = 0 + 0
            rw [add_zero]
        map_smul' := fun r p => by
          rcases p with ⟨p1, p2⟩
          apply Prod.ext
          · change uMap (n + 1) (r • p2) = r • uMap (n + 1) p2
            exact map_smul (uMap (n + 1)) r p2
          · change (0 : DirectSumMod R (fun m => (partialSumComplex F m).X n)) = r • 0
            rw [smul_zero] }
    homotopy := fun n p => by
      rcases p with ⟨p1, p2⟩
      apply Prod.ext
      · let p1' : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1 + 1)) := p1
        let d1 : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1 + 1)) :=
          (directSumComplex (partialSumSeq F).obj).d (n + 1) (uMap (n + 1) p2)
        let oms : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1 + 1)) :=
          (oneMinusShift (partialSumSeq F)).f (n + 1 + 1) p1
        let dp2 : DirectSumMod R (fun m => (partialSumComplex F m).X (n + 1 + 1)) :=
          (directSumComplex (partialSumSeq F).obj).d (n + 1) p2
        change p1' - 0 = -d1 + uMap (n + 1 + 1) (oms + dp2)
        rw [sub_zero, map_add (uMap (n + 1 + 1)), hu_left (n + 1 + 1) p1', ← hu_comm (n + 1) p2]
        abel
      · change p2 - ((partialSumPsi F).f (n + 1) ((partialSumPhi F).f (n + 1) (p1, p2))).2 =
          ((oneMinusShift (partialSumSeq F)).f (n + 1) (uMap (n + 1) p2) +
            (directSumComplex (partialSumSeq F).obj).d n 0) + 0
        rw [map_zero, add_zero, add_zero, hu_right]
        rfl }⟩

private lemma part1_backward {R : Type} [CommRing R] (P : CochainComplex R)
    (hTel : ∀ (S : SeqSystem R), Function.Bijective (telHomMap P S))
    (F : ℕ → CochainComplex R) : Function.Bijective (directSumHomMap P F) := by
  let S := partialSumSeq F
  let inlFin : ∀ (m : ℕ) (k : Fin (m + 1)), CochainMap (F k.1) (partialSumComplex F m) := fun m k =>
    { f := fun n =>
        { toFun := fun x j => if h : k.1 = j.1 then castNat F n h x else (0 : (F j.1).X n)
          map_add' := fun x y => funext fun j => by
            change (if h : k.1 = j.1 then castNat F n h (x + y) else (0 : (F j.1).X n)) =
              (if h : k.1 = j.1 then castNat F n h x else 0) +
              (if h : k.1 = j.1 then castNat F n h y else 0)
            by_cases h : k.1 = j.1
            · rw [dif_pos h, dif_pos h, dif_pos h, castNat_add]
            · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
          map_smul' := fun r x => funext fun j => by
            change (if h : k.1 = j.1 then castNat F n h (r • x) else (0 : (F j.1).X n)) =
              r • (if h : k.1 = j.1 then castNat F n h x else 0)
            by_cases h : k.1 = j.1
            · rw [dif_pos h, dif_pos h, castNat_smul]
            · rw [dif_neg h, dif_neg h, smul_zero] }
      comm := fun n x => funext fun j => by
        change (F j.1).d n (if h : k.1 = j.1 then castNat F n h x else 0) =
          if h : k.1 = j.1 then castNat F (n + 1) h ((F k.1).d n x) else 0
        by_cases h : k.1 = j.1
        · rw [dif_pos h, dif_pos h, castNat_d]
        · rw [dif_neg h, dif_neg h, map_zero] }
  let projFin : ∀ (m k : ℕ) (_ : k < m + 1), CochainMap (partialSumComplex F m) (F k) := fun m k h =>
    { f := fun n =>
        { toFun := fun x => x ⟨k, h⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun _ _ => rfl }
  let alpha : DirectSumMod R (fun k => HomK P (F k)) →ₗ[R]
      FilteredColimitMod R (homDirectedSystem P (seqToDirected S)) :=
    directSumLift (A := fun k => HomK P (F k)) fun k =>
      { toFun := fun x =>
          colimitModMk (homDirectedSystem P (seqToDirected S)) k
            (postcompK P (inlFin k ⟨k, Nat.lt_succ_self k⟩) x)
        map_add' := fun x y => by rw [map_add]; exact colimitModMk_add (homDirectedSystem P (seqToDirected S)) k _ _
        map_smul' := fun r x => by rw [map_smul]; rfl }
  have halpha_bij : Function.Bijective alpha := by
    let beta : FilteredColimitMod R (homDirectedSystem P (seqToDirected S)) →ₗ[R]
        DirectSumMod R (fun k => HomK P (F k)) :=
      colimitModLift
        (fun m =>
          { toFun := fun x =>
              ⟨fun k => if h : k < m + 1 then postcompK P (projFin m k h) x else 0,
               ⟨Finset.range (m + 1), fun k hk => by
                 rw [Finset.mem_range, not_lt] at hk; simp [not_lt.mpr hk]⟩⟩
            map_add' := fun x y => by
              apply DirectSumMod.ext'; intro k
              change (if h : k < m + 1 then postcompK P (projFin m k h) (x + y) else 0) =
                (if h : k < m + 1 then postcompK P (projFin m k h) x else 0) +
                (if h : k < m + 1 then postcompK P (projFin m k h) y else 0)
              by_cases h : k < m + 1
              · rw [dif_pos h, dif_pos h, dif_pos h]; exact map_add (postcompK P (projFin m k h)) x y
              · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
            map_smul' := fun r x => by
              apply DirectSumMod.ext'; intro k
              change (if h : k < m + 1 then postcompK P (projFin m k h) (r • x) else 0) =
                r • (if h : k < m + 1 then postcompK P (projFin m k h) x else 0)
              by_cases h : k < m + 1
              · rw [dif_pos h, dif_pos h]; exact map_smul (postcompK P (projFin m k h)) r x
              · rw [dif_neg h, dif_neg h, smul_zero] })
        (fun {m₁ m₂} hle x => by
          apply DirectSumMod.ext'; intro k
          induction x using Quotient.inductionOn with
          | h f =>
            change (if h2 : k < m₂ + 1 then
                postcompK P (projFin m₂ k h2)
                  ((homDirectedSystem P (seqToDirected S)).map hle
                    (Quotient.mk (homKSetoid P (partialSumComplex F m₁)) f))
              else 0) =
              (if h1 : k < m₁ + 1 then
                postcompK P (projFin m₁ k h1)
                  (Quotient.mk (homKSetoid P (partialSumComplex F m₁)) f)
              else 0)
            by_cases h1 : k < m₁ + 1
            · have h2 : k < m₂ + 1 := by omega
              rw [dif_pos h2, dif_pos h1]
              apply Quotient.sound
              refine ⟨{
                h := fun _ => 0
                homotopy := fun n v => by
                  simp only [LinearMap.zero_apply, map_zero, add_zero]
                  change ((S.mapLe hle).f (n + 1) (f.f (n + 1) v)) ⟨k, h2⟩ -
                    f.f (n + 1) v ⟨k, h1⟩ = 0
                  rw [partialSumSeq_mapLe_val F hle (n + 1) (f.f (n + 1) v) ⟨k, h2⟩,
                      dif_pos h1, sub_self] }⟩
            · by_cases h2 : k < m₂ + 1
              · rw [dif_pos h2, dif_neg h1]
                apply Quotient.sound
                refine ⟨{
                  h := fun _ => 0
                  homotopy := fun n v => by
                    simp only [LinearMap.zero_apply, map_zero, add_zero]
                    change ((S.mapLe hle).f (n + 1) (f.f (n + 1) v)) ⟨k, h2⟩ - 0 = 0
                    rw [partialSumSeq_mapLe_val F hle (n + 1) (f.f (n + 1) v) ⟨k, h2⟩,
                        dif_neg h1, sub_self] }⟩
              · rw [dif_neg h2, dif_neg h1])
    have hba : ∀ a, beta (alpha a) = a := by
      intro a
      classical
      rcases a.finite_support with ⟨s, hs⟩
      rw [directSumLift_eq_sum _ a s hs, map_sum]
      apply DirectSumMod.ext'; intro k
      have hval_sum : ∀ (t : Finset ℕ) (g : ℕ → DirectSumMod R (fun r => HomK P (F r))),
          (∑ i ∈ t, g i).val k = ∑ i ∈ t, (g i).val k := by
        intro t g
        induction t using Finset.induction with
        | empty => rfl
        | @insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
          exact congrArg ((g x).val k + ·) ih
      rw [hval_sum]
      by_cases hk : k ∈ s
      · rw [Finset.sum_eq_single k]
        · change (if h : k < k + 1 then
              postcompK P (projFin k k h) (postcompK P (inlFin k ⟨k, Nat.lt_succ_self k⟩) (a.val k))
            else 0) = a.val k
          rw [dif_pos (Nat.lt_succ_self k)]
          induction a.val k using Quotient.inductionOn with
          | h f =>
            apply Quotient.sound
            refine ⟨{
              h := fun _ => 0
              homotopy := fun n v => by
                simp only [LinearMap.zero_apply, map_zero, add_zero]
                change (if h : k = k then castNat F (n + 1) h (f.f (n + 1) v) else 0) -
                  f.f (n + 1) v = 0
                rw [dif_pos rfl]; exact sub_self _ }⟩
        · intro i _ hik
          change (if h : k < i + 1 then
              postcompK P (projFin i k h) (postcompK P (inlFin i ⟨i, Nat.lt_succ_self i⟩) (a.val i))
            else 0) = 0
          by_cases h : k < i + 1
          · rw [dif_pos h]
            induction a.val i using Quotient.inductionOn with
            | h f =>
              apply Quotient.sound
              refine ⟨{
                h := fun _ => 0
                homotopy := fun n v => by
                  simp only [LinearMap.zero_apply, map_zero, add_zero]
                  change (if h' : i = k then castNat F (n + 1) h' (f.f (n + 1) v) else 0) - 0 = 0
                  rw [dif_neg hik, sub_self] }⟩
          · rw [dif_neg h]
        · intro hnot; exact absurd hk hnot
      · rw [hs k hk]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hik : i ≠ k := fun h => hk (h ▸ hi)
        change (if h : k < i + 1 then
            postcompK P (projFin i k h) (postcompK P (inlFin i ⟨i, Nat.lt_succ_self i⟩) (a.val i))
          else 0) = 0
        by_cases h : k < i + 1
        · rw [dif_pos h]
          induction a.val i using Quotient.inductionOn with
          | h f =>
            apply Quotient.sound
            refine ⟨{
              h := fun _ => 0
              homotopy := fun n v => by
                simp only [LinearMap.zero_apply, map_zero, add_zero]
                change (if h' : i = k then castNat F (n + 1) h' (f.f (n + 1) v) else 0) - 0 = 0
                rw [dif_neg hik, sub_self] }⟩
        · rw [dif_neg h]
    have hab : ∀ z, alpha (beta z) = z := by
      intro z
      induction z using Quotient.inductionOn with
      | h p =>
        rcases p with ⟨m, xm⟩
        induction xm using Quotient.inductionOn with
        | h f =>
          classical
          change directSumLift _ (beta (colimitModMk (homDirectedSystem P (seqToDirected S)) m
            (Quotient.mk (homKSetoid P (partialSumComplex F m)) f))) = _
          rw [directSumLift_eq_sum _ _ (Finset.range (m + 1))]
          · have hterm : ∀ k ∈ Finset.range (m + 1),
                colimitModMk (homDirectedSystem P (seqToDirected S)) k
                  (postcompK P (inlFin k ⟨k, Nat.lt_succ_self k⟩)
                    (if h : k < m + 1 then
                      postcompK P (projFin m k h) (Quotient.mk (homKSetoid P (partialSumComplex F m)) f)
                    else 0)) =
                colimitModMk (homDirectedSystem P (seqToDirected S)) m
                  (if h : k < m + 1 then
                    postcompK P (inlFin m ⟨k, h⟩) (postcompK P (projFin m k h)
                      (Quotient.mk (homKSetoid P (partialSumComplex F m)) f))
                  else 0) := by
              intro k hk
              have hkm : k < m + 1 := Finset.mem_range.mp hk
              have hle : k ≤ m := Nat.le_of_lt_succ hkm
              simp only [hkm, ↓reduceDIte]
              rw [← colimitModMk_eq_of_le (homDirectedSystem P (seqToDirected S)) hle (postcompK P (inlFin k ⟨k, Nat.lt_succ_self k⟩) (postcompK P (projFin m k hkm) (Quotient.mk (homKSetoid P (partialSumComplex F m)) f)))]
              congr 1
              apply Quotient.sound
              refine ⟨{
                h := fun _ => 0
                homotopy := fun n v => by
                  simp only [LinearMap.zero_apply, map_zero, add_zero]
                  funext j
                  change ((S.mapLe hle).f (n + 1)
                      (fun r : Fin (k + 1) =>
                        if h : k = r.1 then castNat F (n + 1) h (f.f (n + 1) v ⟨k, hkm⟩) else 0)) j -
                    (if h : k = j.1 then castNat F (n + 1) h (f.f (n + 1) v ⟨k, hkm⟩) else 0) = 0
                  have hval := partialSumSeq_mapLe_val F hle (n + 1)
                    (fun r : Fin (k + 1) =>
                      if h : k = r.1 then castNat F (n + 1) h (f.f (n + 1) v ⟨k, hkm⟩) else (0 : (F r.1).X (n + 1))) j
                  rw [hval]
                  by_cases h1 : j.1 < k + 1
                  · rw [dif_pos h1, sub_self]
                  · have hne : k ≠ j.1 := by omega
                    rw [dif_neg h1, dif_neg hne, sub_self] }⟩
            change ∑ k ∈ Finset.range (m + 1),
              colimitModMk (homDirectedSystem P (seqToDirected S)) k
                (postcompK P (inlFin k ⟨k, Nat.lt_succ_self k⟩)
                  (if h : k < m + 1 then
                    postcompK P (projFin m k h) (Quotient.mk (homKSetoid P (partialSumComplex F m)) f)
                  else 0)) = _
            rw [Finset.sum_congr rfl hterm]
            have hsum_mk : ∀ (t : Finset ℕ) (g : ℕ → (homDirectedSystem P (seqToDirected S)).obj m),
                ∑ k ∈ t, colimitModMk (homDirectedSystem P (seqToDirected S)) m (g k) =
                colimitModMk (homDirectedSystem P (seqToDirected S)) m (∑ k ∈ t, g k) := by
              intro t g
              induction t using Finset.induction with
              | empty => rw [Finset.sum_empty, Finset.sum_empty, colimitModMk_zero]
              | @insert a t hat ih =>
                rw [Finset.sum_insert hat, Finset.sum_insert hat, ih, ← colimitModMk_add]
            rw [hsum_mk (Finset.range (m + 1)) (fun k =>
              if h : k < m + 1 then
                postcompK P (inlFin m ⟨k, h⟩) (postcompK P (projFin m k h)
                  (Quotient.mk (homKSetoid P (partialSumComplex F m)) f))
              else 0)]
            congr 1
            have hsum_f : ∀ (s : Finset ℕ) (hs : ∀ k ∈ s, k < m + 1),
                ∑ k ∈ s, (if h : k < m + 1 then
                    postcompK P (inlFin m ⟨k, h⟩) (postcompK P (projFin m k h)
                      (Quotient.mk (homKSetoid P (partialSumComplex F m)) f))
                  else 0) =
                Quotient.mk (homKSetoid P (partialSumComplex F m))
                  { f := fun n =>
                      { toFun := fun v j => if j.1 ∈ s then f.f n v j else (0 : (F j.1).X n)
                        map_add' := fun v w => funext fun j => by
                          change (if j.1 ∈ s then f.f n (v + w) j else (0 : (F j.1).X n)) =
                            (if j.1 ∈ s then f.f n v j else 0) + (if j.1 ∈ s then f.f n w j else 0)
                          by_cases hj : j.1 ∈ s
                          · rw [if_pos hj, if_pos hj, if_pos hj]; exact congrFun (map_add (f.f n) v w) j
                          · rw [if_neg hj, if_neg hj, if_neg hj, add_zero]
                        map_smul' := fun r v => funext fun j => by
                          change (if j.1 ∈ s then f.f n (r • v) j else (0 : (F j.1).X n)) =
                            r • (if j.1 ∈ s then f.f n v j else 0)
                          by_cases hj : j.1 ∈ s
                          · rw [if_pos hj, if_pos hj]; exact congrFun (map_smul (f.f n) r v) j
                          · rw [if_neg hj, if_neg hj, smul_zero] }
                    comm := fun n v => funext fun j => by
                      change (F j.1).d n (if j.1 ∈ s then f.f n v j else 0) =
                        if j.1 ∈ s then f.f (n + 1) (P.d n v) j else 0
                      by_cases hj : j.1 ∈ s
                      · rw [if_pos hj, if_pos hj]
                        exact congrFun (f.comm n v) j
                      · simp [hj] } := by
              intro s
              induction s using Finset.induction with
              | empty =>
                intro _
                rw [Finset.sum_empty]
                apply Quotient.sound
                refine ⟨{
                  h := fun _ => 0
                  homotopy := fun n v => by
                    simp only [LinearMap.zero_apply, map_zero, add_zero]
                    funext j; change (0 : (F j.1).X (n + 1)) - 0 = 0; exact sub_self 0 }⟩
              | @insert a t hat ih =>
                intro hs
                have ha : a < m + 1 := hs a (Finset.mem_insert_self a t)
                rw [Finset.sum_insert hat, ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)), dif_pos ha]
                apply Quotient.sound
                refine ⟨{
                  h := fun _ => 0
                  homotopy := fun n v => by
                    simp only [LinearMap.zero_apply, map_zero, add_zero]
                    funext j
                    change ((if h : a = j.1 then castNat F (n + 1) h (f.f (n + 1) v ⟨a, ha⟩) else 0) +
                        (if j.1 ∈ t then f.f (n + 1) v j else 0)) -
                      (if j.1 ∈ insert a t then f.f (n + 1) v j else 0) = 0
                    by_cases hja : a = j.1
                    · have hnot : j.1 ∉ t := hja ▸ hat
                      have hfin : j = ⟨a, ha⟩ := Fin.ext hja.symm
                      subst hfin
                      rw [dif_pos rfl, if_neg hnot, if_pos (Finset.mem_insert_self _ _), add_zero]
                      exact sub_self _
                    · by_cases hjt : j.1 ∈ t
                      · rw [dif_neg hja, zero_add, if_pos hjt, if_pos (Finset.mem_insert_of_mem hjt), sub_self]
                      · have hnot : j.1 ∉ insert a t := by simp [Ne.symm hja, hjt]
                        rw [dif_neg hja, zero_add, if_neg hjt, if_neg hnot, sub_self] }⟩
            change (∑ k ∈ Finset.range (m + 1),
              if h : k < m + 1 then
                postcompK P (inlFin m ⟨k, h⟩) (postcompK P (projFin m k h)
                  (Quotient.mk (homKSetoid P (partialSumComplex F m)) f))
              else 0) = Quotient.mk (homKSetoid P (partialSumComplex F m)) f
            rw [hsum_f (Finset.range (m + 1)) (fun k hk => Finset.mem_range.mp hk)]
            apply Quotient.sound
            refine ⟨{
              h := fun _ => 0
              homotopy := fun n v => by
                simp only [LinearMap.zero_apply, map_zero, add_zero]
                funext j
                have hj : j.1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr j.2
                change (if j.1 ∈ Finset.range (m + 1) then f.f (n + 1) v j else 0) - f.f (n + 1) v j = 0
                rw [if_pos hj, sub_self] }⟩
          · intro k hk
            rw [Finset.mem_range, not_lt] at hk
            change (if h : k < m + 1 then _ else 0) = 0
            simp [not_lt.mpr hk]
    exact ⟨Function.LeftInverse.injective hba, Function.RightInverse.surjective hab⟩
  have hphi_bij : Function.Bijective (postcompK P (partialSumPhi F)) := by
    have hL : Function.LeftInverse (postcompK P (partialSumPsi F)) (postcompK P (partialSumPhi F)) := by
      intro x
      induction x using Quotient.inductionOn with
      | h f =>
        rcases partialSum_psi_comp_phi_homotopic F with ⟨H⟩
        apply Quotient.sound
        refine ⟨{
          h := fun n => -(H.h n).comp (f.f (n + 1))
          homotopy := fun n v => by
            have hh := H.homotopy n (f.f (n + 1) v)
            change ((partialSumPsi F).comp (partialSumPhi F)).f (n + 1) (f.f (n + 1) v) -
                f.f (n + 1) v =
              (telescopeComplex S).d n (-(H.h n (f.f (n + 1) v))) +
                -(H.h (n + 1) (f.f (n + 1 + 1) (P.d (n + 1) v)))
            change f.f (n + 1) v - ((partialSumPsi F).comp (partialSumPhi F)).f (n + 1) (f.f (n + 1) v) =
              (telescopeComplex S).d n (H.h n (f.f (n + 1) v)) +
                H.h (n + 1) ((telescopeComplex S).d (n + 1) (f.f (n + 1) v)) at hh
            rw [f.comm] at hh
            rw [map_neg, ← neg_add, ← hh, neg_sub] }⟩
    have hR : Function.RightInverse (postcompK P (partialSumPsi F)) (postcompK P (partialSumPhi F)) := by
      intro x
      induction x using Quotient.inductionOn with
      | h f =>
        apply Quotient.sound
        refine ⟨{
          h := fun _ => 0
          homotopy := fun n v => by
            simp only [LinearMap.zero_apply, map_zero, add_zero]
            have hcomp : ((partialSumPhi F).comp (partialSumPsi F)).f (n + 1) (f.f (n + 1) v) =
                f.f (n + 1) v := by
              rw [partialSum_phi_comp_psi F]; rfl
            change ((partialSumPhi F).comp (partialSumPsi F)).f (n + 1) (f.f (n + 1) v) -
              f.f (n + 1) v = 0
            rw [hcomp, sub_self] }⟩
    exact ⟨hL.injective, hR.surjective⟩
  have hcomp_eq : (directSumHomMap P F : _ → _) =
      (postcompK P (partialSumPhi F)) ∘ (telHomMap P S) ∘ alpha := by
    funext a
    classical
    rcases a.finite_support with ⟨s, hs⟩
    change directSumLift (fun k => postcompK P (directSumInl F k)) a =
      postcompK P (partialSumPhi F) (telHomMap P S (directSumLift _ a))
    rw [directSumLift_eq_sum _ a s hs, directSumLift_eq_sum _ a s hs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    induction a.val k using Quotient.inductionOn with
    | h f =>
      apply Quotient.sound
      refine ⟨{
        h := fun _ => 0
        homotopy := fun n v => by
          simp only [LinearMap.zero_apply, map_zero, add_zero]
          let lhs : (directSumComplex F).X (n + 1) :=
            directSumSingle (A := fun j => (F j).X (n + 1)) k (f.f (n + 1) v)
          let rhs : (directSumComplex F).X (n + 1) :=
            directSumLift (partialSumEval F (n + 1))
              (directSumSingle (A := fun m => (partialSumComplex F m).X (n + 1)) k
                (fun j : Fin (k + 1) =>
                  if h : k = j.1 then castNat F (n + 1) h (f.f (n + 1) v) else 0))
          change lhs - rhs = 0
          have hrhs : rhs = partialSumEval F (n + 1) k
              (fun j : Fin (k + 1) =>
                if h : k = j.1 then castNat F (n + 1) h (f.f (n + 1) v) else 0) :=
            directSumLift_single (partialSumEval F (n + 1)) k _
          rw [hrhs, sub_eq_zero]
          apply DirectSumMod.ext'; intro r
          by_cases h : r = k
          · subst h
            change (directSumSingle (A := fun j => (F j).X (n + 1)) r (f.f (n + 1) v)).val r =
              (if h1 : r < r + 1 then (if h2 : r = r then castNat F (n + 1) h2 (f.f (n + 1) v) else 0) else 0)
            simp [directSumSingle, castNat]
          · have hne : k ≠ r := Ne.symm h
            change (directSumSingle (A := fun j => (F j).X (n + 1)) k (f.f (n + 1) v)).val r =
              (if h1 : r < k + 1 then (if h2 : k = r then castNat F (n + 1) h2 (f.f (n + 1) v) else 0) else 0)
            by_cases h1 : r < k + 1
            · simp [directSumSingle, h, hne, h1]
            · simp [directSumSingle, h, h1] }⟩
  rw [hcomp_eq]
  exact hphi_bij.comp ((hTel S).comp halpha_bij)

/-! ### Part 4: Strict perfect complexes — K-projectivity, direct sums, and 1-categorical filtered colimits -/

private def stdBasis {R : Type} [CommRing R] {m : ℕ} (j : Fin m) : Fin m → R :=
  fun i => if i = j then 1 else 0

private def linOfBasis {R : Type} [CommRing R] {m : ℕ} {M : Type} [AddCommGroup M] [Module R M]
    (v : Fin m → M) : (Fin m → R) →ₗ[R] M where
  toFun c := ∑ j : Fin m, c j • v j
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [RingHom.id_apply]
    rw [my_smul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma linOfBasis_apply_stdBasis {R : Type} [CommRing R] {m : ℕ}
    {M : Type} [AddCommGroup M] [Module R M] (v : Fin m → M) (j : Fin m) :
    linOfBasis (R := R) v (stdBasis (R := R) j) = v j := by
  change ∑ i : Fin m, (if i = j then (1 : R) else 0) • v i = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma linearMap_eq_linOfBasis {R : Type} [CommRing R] {m : ℕ}
    {M : Type} [AddCommGroup M] [Module R M]
    (f : (Fin m → R) →ₗ[R] M) (c : Fin m → R) :
    f c = ∑ j : Fin m, c j • f (stdBasis j) := by
  have hc : c = ∑ j : Fin m, c j • stdBasis (R := R) j := by
    funext i
    rw [my_sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [stdBasis]
    · intro j _ hji; simp [stdBasis, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  conv_lhs => rw [hc]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => map_smul f (c j) (stdBasis j)


private lemma strictPerfect_map_eq_sum {R : Type} [CommRing R] (P : StrictPerfect R) (n : ℤ)
    {M : Type} [AddCommGroup M] [Module R M]
    (f : P.toCochainComplex.X n →ₗ[R] M) (c : P.toCochainComplex.X n) :
    f c = ∑ j : Fin (P.rank n), c j • f (stdBasis j) :=
  linearMap_eq_linOfBasis (R := R) (m := P.rank n) f c

private def castX {R : Type} [CommRing R] (C : CochainComplex R) {a b : ℤ}
    (h : a = b) (x : C.X a) : C.X b :=
  h ▸ x

private lemma castX_zero {R : Type} [CommRing R] (C : CochainComplex R) {a b : ℤ} (h : a = b) :
    castX C h 0 = 0 := by subst h; rfl

private lemma castX_add {R : Type} [CommRing R] (C : CochainComplex R) {a b : ℤ} (h : a = b)
    (x y : C.X a) : castX C h (x + y) = castX C h x + castX C h y := by subst h; rfl

private lemma castX_neg {R : Type} [CommRing R] (C : CochainComplex R) {a b : ℤ} (h : a = b)
    (x : C.X a) : castX C h (-x) = -castX C h x := by subst h; rfl

private lemma castX_smul {R : Type} [CommRing R] (C : CochainComplex R) {a b : ℤ} (h : a = b)
    (r : R) (x : C.X a) : castX C h (r • x) = r • castX C h x := by subst h; rfl

private lemma castX_trans {R : Type} [CommRing R] (C : CochainComplex R) {a b c : ℤ}
    (h1 : a = b) (h2 : b = c) (x : C.X a) :
    castX C h2 (castX C h1 x) = castX C (h1.trans h2) x := by subst h1; subst h2; rfl

private lemma castX_rfl {R : Type} [CommRing R] (C : CochainComplex R) {a : ℤ} (h : a = a)
    (x : C.X a) : castX C h x = x := rfl

private lemma castX_d {R : Type} [CommRing R] (C : CochainComplex R) {a b : ℤ} (h : a = b)
    (x : C.X a) : C.d b (castX C h x) = castX C (congrArg (· + 1) h) (C.d a x) := by subst h; rfl

private def IsAcyclic {R : Type} [CommRing R] (A : CochainComplex R) : Prop :=
  ∀ (n : ℤ) (x : A.X (n + 1)), A.d (n + 1) x = 0 → ∃ y : A.X n, A.d n y = x

private lemma strictPerfect_acyclic_nullHomotopic {R : Type} [CommRing R]
    (P : StrictPerfect R) {A : CochainComplex R} (hA : IsAcyclic A)
    (g : CochainMap P.toCochainComplex A) :
    ChainHomotopic g (CochainMap.zero P.toCochainComplex A) := by
  have hstep : ∀ (d : ℕ), ∃ h : ∀ n : ℤ, P.toCochainComplex.X (n + 1) →ₗ[R] A.X n,
      ∀ n : ℤ, P.hi - (d : ℤ) ≤ n → ∀ x : P.toCochainComplex.X (n + 1),
        g.f (n + 1) x = A.d n (h n x) + h (n + 1) (P.toCochainComplex.d (n + 1) x) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ => 0, fun n hn x => ?_⟩
      have hrank : P.rank (n + 1) = 0 := P.rank_eq_zero (n + 1) (Or.inr (by omega))
      have hx0 : x = 0 := funext fun j => Fin.elim0 (hrank ▸ j)
      rw [hx0, map_zero, map_zero, map_zero, map_zero, map_zero, add_zero]
    | succ d ih =>
      rcases ih with ⟨h, hh⟩
      let k : ℤ := P.hi - ((d + 1 : ℕ) : ℤ)
      have hcocycle : ∀ j : Fin (P.rank (k + 1)),
          A.d (k + 1) (g.f (k + 1) (stdBasis j) - h (k + 1) (P.d (k + 1) (stdBasis j))) = 0 := by
        intro j
        rw [map_sub, g.comm (k + 1) (stdBasis j)]
        have hk1 : P.hi - (d : ℤ) ≤ k + 1 := by omega
        have h1 := hh (k + 1) hk1 (P.d (k + 1) (stdBasis j))
        change g.f (k + 1 + 1) (P.d (k + 1) (stdBasis j)) =
          A.d (k + 1) (h (k + 1) (P.d (k + 1) (stdBasis j))) +
            h (k + 1 + 1) (P.d (k + 1 + 1) (P.d (k + 1) (stdBasis j))) at h1
        rw [P.d_comp_d] at h1
        change g.f (k + 1 + 1) (P.toCochainComplex.d (k + 1) (stdBasis j)) = A.d (k + 1) (h (k + 1) (P.toCochainComplex.d (k + 1) (stdBasis j))) + h (k + 1 + 1) 0 at h1
        rw [map_zero, add_zero] at h1
        rw [h1]; exact sub_self _
      have hlift : ∀ j : Fin (P.rank (k + 1)),
          ∃ v : A.X k, A.d k v = g.f (k + 1) (stdBasis j) - h (k + 1) (P.d (k + 1) (stdBasis j)) :=
        fun j => hA k _ (hcocycle j)
      let hk_map : P.toCochainComplex.X (k + 1) →ₗ[R] A.X k :=
        linOfBasis (fun j => Classical.choose (hlift j))
      let h' : ∀ n : ℤ, P.toCochainComplex.X (n + 1) →ₗ[R] A.X n := fun n =>
        if heq : n = k then heq ▸ hk_map else h n
      refine ⟨h', fun n hn x => ?_⟩
      by_cases hnk : n = k
      · subst hnk
        have hne : k + 1 ≠ k := by omega
        have hh1 : h' k = hk_map := dif_pos rfl
        have hh2 : h' (k + 1) = h (k + 1) := dif_neg hne
        rw [hh1, hh2]
        change g.f (k + 1) x = ((A.d k).comp hk_map) x + ((h (k + 1)).comp (P.toCochainComplex.d (k + 1))) x
        rw [strictPerfect_map_eq_sum P (k + 1) (g.f (k + 1)) x,
            strictPerfect_map_eq_sum P (k + 1) ((A.d k).comp hk_map) x,
            strictPerfect_map_eq_sum P (k + 1) ((h (k + 1)).comp (P.toCochainComplex.d (k + 1))) x,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_add]
        congr 1
        change g.f (k + 1) (stdBasis j) =
          A.d k (linOfBasis (fun j => Classical.choose (hlift j)) (stdBasis (R := R) j)) +
            h (k + 1) (P.d (k + 1) (stdBasis j))
        rw [linOfBasis_apply_stdBasis, Classical.choose_spec (hlift j)]
        abel
      · have hgt : P.hi - (d : ℤ) ≤ n := by omega
        have hne2 : n + 1 ≠ k := by omega
        have hh1 : h' n = h n := dif_neg hnk
        have hh2 : h' (n + 1) = h (n + 1) := dif_neg hne2
        rw [hh1, hh2]
        exact hh n hgt x
  let D : ℕ := Int.toNat (max 0 (P.hi - P.lo + 2))
  rcases hstep D with ⟨h, hh⟩
  refine ⟨{
    h := fun n => if n < P.lo - 1 then 0 else h n
    homotopy := fun n x => by
      change g.f (n + 1) x - 0 = _
      rw [sub_zero]
      by_cases hlo : n < P.lo - 1
      · have hrank : P.rank (n + 1) = 0 := P.rank_eq_zero (n + 1) (Or.inl (by omega))
        have hx0 : x = 0 := funext fun j => Fin.elim0 (hrank ▸ j)
        rw [hx0, map_zero, map_zero, map_zero, map_zero, map_zero, add_zero]
      · have hge : P.hi - (D : ℤ) ≤ n := by omega
        have hge2 : ¬ (n + 1 < P.lo - 1) := by omega
        simp only [hlo, hge2, ↓reduceIte]
        exact hh n hge x }⟩

private lemma coneComplex_acyclic_of_isQuasiIso {R : Type} [CommRing R]
    {C D : CochainComplex R} (f : CochainMap C D) (hf : IsQuasiIso f) :
    IsAcyclic (coneComplex f) := by
  intro n p hp
  rcases p with ⟨x, y⟩
  have hx : C.d (n + 1 + 1) x = 0 := by
    have h1 := congrArg Prod.fst hp
    change -C.d (n + 1 + 1) x = 0 at h1
    exact neg_eq_zero.mp h1
  have hy : f.f (n + 1 + 1) x + D.d (n + 1) y = 0 := congrArg Prod.snd hp
  have hfx : D.d (n + 1) (-y) = f.f (n + 1 + 1) x := by
    rw [map_neg]
    calc -D.d (n + 1) y = (f.f (n + 1 + 1) x + D.d (n + 1) y) - D.d (n + 1) y := by
            rw [hy]; abel
      _ = f.f (n + 1 + 1) x := by abel
  obtain ⟨u, hu⟩ := (hf (n + 1)).1 x hx ⟨-y, hfx⟩
  have hdyu : D.d (n + 1) (y + f.f (n + 1) u) = 0 := by
    rw [map_add, f.comm, hu]
    calc D.d (n + 1) y + f.f (n + 1 + 1) x = f.f (n + 1 + 1) x + D.d (n + 1) y := add_comm _ _
      _ = 0 := hy
  obtain ⟨v, hdv, w, hw⟩ := (hf n).2 (y + f.f (n + 1) u) hdyu
  refine ⟨(-u + v, -w), ?_⟩
  apply Prod.ext
  · change -C.d (n + 1) (-u + v) = x
    rw [map_add, map_neg, hu, hdv, add_zero, neg_neg]
  · change f.f (n + 1) (-u + v) + D.d n (-w) = y
    rw [map_add, map_neg, map_neg]
    calc -f.f (n + 1) u + f.f (n + 1) v + -D.d n w
        = -f.f (n + 1) u + f.f (n + 1) v - (f.f (n + 1) v - (y + f.f (n + 1) u)) := by
            rw [← hw]; abel
      _ = y := by abel

private lemma part4a_strictPerfect_kProjective {R : Type} [CommRing R]
    (P : StrictPerfect R) {C D : CochainComplex R} (f : CochainMap C D) (hf : IsQuasiIso f) :
    Function.Bijective (postcompK P.toCochainComplex f) := by
  have hA : IsAcyclic (coneComplex f) := coneComplex_acyclic_of_isQuasiIso f hf
  constructor
  · intro x y hxy
    have hdiff : postcompK P.toCochainComplex f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    set z := x - y
    revert hdiff
    induction z using Quotient.inductionOn with
    | h g =>
      intro hdiff
      have hrel : ChainHomotopic (f.comp g) (CochainMap.zero P.toCochainComplex D) :=
        Quotient.exact hdiff
      rcases hrel with ⟨H⟩
      let shiftNegCone : CochainComplex R :=
        { X := fun m => (coneComplex f).X (m - 1)
          d := fun m =>
            { toFun := fun p => castX (coneComplex f) (by omega) (-(coneComplex f).d (m - 1) p)
              map_add' := fun p q => by rw [map_add, neg_add, castX_add]
              map_smul' := fun r p => by simp only [RingHom.id_apply]; rw [map_smul, ← smul_neg, castX_smul] }
          d_comp_d := fun m p => by
            change castX (coneComplex f) _ (-(coneComplex f).d (m + 1 - 1)
              (castX (coneComplex f) _ (-(coneComplex f).d (m - 1) p))) = 0
            rw [castX_d (coneComplex f), map_neg, (coneComplex f).d_comp_d, neg_zero, castX_zero, neg_zero, castX_zero] }
      have hA_neg : IsAcyclic shiftNegCone := by
        intro m p hp
        change castX (coneComplex f) _ (-(coneComplex f).d (m + 1 - 1) p) = 0 at hp
        have hp' : (coneComplex f).d (m - 1 + 1) (castX (coneComplex f) (by omega) p) = 0 := by
          rw [castX_d (coneComplex f)]
          have hneg : -(coneComplex f).d (m + 1 - 1) p = 0 := by
            have h0 := congrArg (castX (coneComplex f) (by omega : m + 1 + 1 - 1 = m + 1 - 1 + 1)) hp
            rw [castX_trans, castX_rfl, castX_zero] at h0
            exact h0
          rw [neg_eq_zero.mp hneg, castX_zero]
        obtain ⟨y, hy⟩ := hA (m - 1) (castX (coneComplex f) (by omega) p) hp'
        refine ⟨-y, ?_⟩
        change castX (coneComplex f) _ (-(coneComplex f).d (m - 1) (-y)) = p
        rw [map_neg, neg_neg, hy, castX_trans, castX_rfl]
      let w : CochainMap P.toCochainComplex shiftNegCone :=
        { f := fun m =>
            { toFun := fun x =>
                (castX C (by omega) (g.f m x),
                 -H.h (m - 1) (castX P.toCochainComplex (by omega) x))
              map_add' := fun x y => by
                apply Prod.ext
                · change castX C _ (g.f m (x + y)) = castX C _ (g.f m x) + castX C _ (g.f m y)
                  rw [map_add, castX_add]
                · change -H.h (m - 1) (castX P.toCochainComplex _ (x + y)) =
                    -H.h (m - 1) (castX P.toCochainComplex _ x) + -H.h (m - 1) (castX P.toCochainComplex _ y)
                  rw [castX_add, map_add, neg_add]
              map_smul' := fun r x => by
                apply Prod.ext
                · change castX C _ (g.f m (r • x)) = r • castX C _ (g.f m x)
                  rw [map_smul, castX_smul]
                · change -H.h (m - 1) (castX P.toCochainComplex _ (r • x)) =
                    r • (-H.h (m - 1) (castX P.toCochainComplex _ x))
                  rw [castX_smul, map_smul, smul_neg] }
          comm := fun m x => by
            have hhom := H.homotopy (m - 1) (castX P.toCochainComplex (by omega) x)
            change f.f (m - 1 + 1) (g.f (m - 1 + 1) (castX P.toCochainComplex _ x)) - 0 =
              D.d (m - 1) (H.h (m - 1) (castX P.toCochainComplex _ x)) +
              H.h (m - 1 + 1) (P.toCochainComplex.d (m - 1 + 1) (castX P.toCochainComplex _ x)) at hhom
            rw [sub_zero] at hhom
            have hcast_prod : ∀ {a b : ℤ} (hab : a = b) (p1 : C.X (a + 1)) (p2 : D.X a),
                castX (coneComplex f) hab (p1, p2) =
                  (castX C (congrArg (· + 1) hab) p1, castX D hab p2) := by
              rintro a _ rfl p1 p2; rfl
            change castX (coneComplex f) _ (-(coneComplex f).d (m - 1)
                (castX C _ (g.f m x), -H.h (m - 1) (castX P.toCochainComplex _ x))) =
              (castX C _ (g.f (m + 1) (P.toCochainComplex.d m x)),
               -H.h (m + 1 - 1) (castX P.toCochainComplex _ (P.toCochainComplex.d m x)))
            have hneg_pair : -(coneComplex f).d (m - 1)
                (castX C (by omega) (g.f m x), -H.h (m - 1) (castX P.toCochainComplex (by omega) x)) =
                (C.d (m - 1 + 1) (castX C (by omega) (g.f m x)),
                 -(f.f (m - 1 + 1) (castX C (by omega) (g.f m x)) +
                   D.d (m - 1) (-H.h (m - 1) (castX P.toCochainComplex (by omega) x)))) := by
              apply Prod.ext
              · change -(-C.d (m - 1 + 1) (castX C _ (g.f m x))) = _
                rw [neg_neg]
              · rfl
            rw [hneg_pair, hcast_prod]
            apply Prod.ext
            · rw [castX_d C, g.comm, castX_trans]
            · have hg_cast : ∀ {a b : ℤ} (hab : a = b) (v : P.toCochainComplex.X a),
                  g.f b (castX P.toCochainComplex hab v) = castX C hab (g.f a v) := by
                rintro a _ rfl v; rfl
              have hH_cast : ∀ {a b : ℤ} (hab : a = b) (v : P.toCochainComplex.X (a + 1)),
                  castX D hab (H.h a v) = H.h b (castX P.toCochainComplex (congrArg (· + 1) hab) v) := by
                rintro a _ rfl v; rfl
              rw [← hg_cast, map_neg]
              have hstep : -(f.f (m - 1 + 1) (g.f (m - 1 + 1) (castX P.toCochainComplex (by omega) x)) +
                  -D.d (m - 1) (H.h (m - 1) (castX P.toCochainComplex (by omega) x))) =
                -H.h (m - 1 + 1) (P.toCochainComplex.d (m - 1 + 1) (castX P.toCochainComplex (by omega) x)) := by
                rw [hhom]; abel
              rw [hstep, castX_neg, hH_cast, castX_d P.toCochainComplex, castX_trans] }
      rcases strictPerfect_acyclic_nullHomotopic P hA_neg w with ⟨K⟩
      apply Quotient.sound
      refine ⟨{
        h := fun n =>
          { toFun := fun x => castX C (by omega) (K.h n x).1
            map_add' := fun x y => by
              have h1 := congrArg Prod.fst (map_add (K.h n) x y)
              change (K.h n (x + y)).1 = (K.h n x).1 + (K.h n y).1 at h1
              rw [h1, castX_add]
            map_smul' := fun r x => by
              change castX C _ (K.h n (r • x)).1 = r • castX C _ (K.h n x).1
              have h1 := congrArg Prod.fst (map_smul (K.h n) r x)
              change (K.h n (r • x)).1 = r • (K.h n x).1 at h1
              rw [h1, castX_smul] }
        homotopy := fun n x => by
          have hkh := K.homotopy n x
          change w.f (n + 1) x - 0 =
            shiftNegCone.d n (K.h n x) + K.h (n + 1) (P.toCochainComplex.d (n + 1) x) at hkh
          rw [sub_zero] at hkh
          have h1 := congrArg Prod.fst hkh
          have hcast_fst : ∀ {a b : ℤ} (hab : a = b) (p : (coneComplex f).X a),
              (castX (coneComplex f) hab p).1 = castX C (congrArg (· + 1) hab) p.1 := by
            rintro a _ rfl p; rfl
          change castX C (by omega : n + 1 = n + 1 - 1 + 1) (g.f (n + 1) x) =
            (castX (coneComplex f) (by omega : n - 1 + 1 = n + 1 - 1)
              (-(coneComplex f).d (n - 1) (K.h n x))).1 +
            (K.h (n + 1) (P.toCochainComplex.d (n + 1) x)).1 at h1
          rw [hcast_fst] at h1
          have hneg1 : (-(coneComplex f).d (n - 1) (K.h n x)).1 = C.d (n - 1 + 1) (K.h n x).1 := by
            change -(-C.d (n - 1 + 1) (K.h n x).1) = _
            rw [neg_neg]
          rw [hneg1] at h1
          have h2 := congrArg (castX C (by omega : n + 1 - 1 + 1 = n + 1)) h1
          rw [castX_trans, castX_rfl, castX_add, castX_trans] at h2
          change g.f (n + 1) x - 0 =
            C.d n (castX C _ (K.h n x).1) + castX C _ (K.h (n + 1) (P.toCochainComplex.d (n + 1) x)).1
          rw [sub_zero, h2, castX_d C] }⟩
  · intro y
    induction y using Quotient.inductionOn with
    | h g =>
      have hzero : postcompK P.toCochainComplex (coneInl f)
          (Quotient.mk (homKSetoid P.toCochainComplex D) g) = 0 :=
        Quotient.sound (strictPerfect_acyclic_nullHomotopic P hA ((coneInl f).comp g))
      obtain ⟨k, hk⟩ := homK_cone_exact_at_D P.toCochainComplex f g hzero
      exact ⟨Quotient.mk (homKSetoid P.toCochainComplex C) k, hk⟩

private lemma part4b_strictPerfect_directSum {R : Type} [CommRing R]
    (P : StrictPerfect R) {I : Type} (F : I → CochainComplex R) :
    Function.Bijective (directSumHomMap P.toCochainComplex F) := by
  classical
  constructor
  · intro a b hab
    have hdiff : directSumHomMap P.toCochainComplex F (a - b) = 0 := by rw [map_sub, hab, sub_self]
    suffices h0 : a - b = 0 from sub_eq_zero.mp h0
    set c := a - b
    rcases c.finite_support with ⟨s, hs⟩
    let rep : ∀ i : I, CochainMap P.toCochainComplex (F i) := fun i =>
      if i ∈ s then Quotient.out (c.val i) else CochainMap.zero P.toCochainComplex (F i)
    have hrep : ∀ i, Quotient.mk (homKSetoid P.toCochainComplex (F i)) (rep i) = c.val i := by
      intro i
      by_cases hi : i ∈ s
      · simp only [rep, hi, ↓reduceIte, Quotient.out_eq]
      · simp only [rep, hi, ↓reduceIte, hs i hi]; rfl
    have hsum_eq : directSumHomMap P.toCochainComplex F c =
        Quotient.mk (homKSetoid P.toCochainComplex (directSumComplex F))
          { f := fun n =>
              { toFun := fun x =>
                  ⟨fun i => (rep i).f n x,
                   ⟨s, fun i hi => by simp [rep, hi, CochainMap.zero]⟩⟩
                map_add' := fun x y => by
                  apply DirectSumMod.ext'; intro i; exact map_add ((rep i).f n) x y
                map_smul' := fun r x => by
                  apply DirectSumMod.ext'; intro i; exact map_smul ((rep i).f n) r x }
            comm := fun n x => by
              apply DirectSumMod.ext'; intro i; exact (rep i).comm n x } := by
      change directSumLift _ c = _
      rw [directSumLift_eq_sum _ c s hs]
      have hsub : ∀ t : Finset I,
          ∑ i ∈ t, postcompK P.toCochainComplex (directSumInl F i) (c.val i) =
          Quotient.mk (homKSetoid P.toCochainComplex (directSumComplex F))
            { f := fun n =>
                { toFun := fun x =>
                    ⟨fun i => if i ∈ t then (rep i).f n x else 0,
                     ⟨t, fun i hi => by simp [hi]⟩⟩
                  map_add' := fun x y => by
                    apply DirectSumMod.ext'; intro i
                    change (if i ∈ t then (rep i).f n (x + y) else 0) =
                      (if i ∈ t then (rep i).f n x else 0) + (if i ∈ t then (rep i).f n y else 0)
                    by_cases hi : i ∈ t
                    · simp only [hi, ↓reduceIte, map_add]
                    · simp only [hi, ↓reduceIte, add_zero]
                  map_smul' := fun r x => by
                    apply DirectSumMod.ext'; intro i
                    change (if i ∈ t then (rep i).f n (r • x) else 0) =
                      r • (if i ∈ t then (rep i).f n x else 0)
                    by_cases hi : i ∈ t
                    · simp only [hi, ↓reduceIte, map_smul]
                    · simp only [hi, ↓reduceIte, smul_zero] }
              comm := fun n x => by
                apply DirectSumMod.ext'; intro i
                change (F i).d n (if i ∈ t then (rep i).f n x else 0) =
                  if i ∈ t then (rep i).f (n + 1) (P.toCochainComplex.d n x) else 0
                by_cases hi : i ∈ t
                · rw [if_pos hi, if_pos hi, (rep i).comm]
                · simp [hi] } := by
        intro t
        induction t using Finset.induction with
        | empty =>
          rw [Finset.sum_empty]
          apply Quotient.sound
          refine ⟨{
            h := fun _ => 0
            homotopy := fun n x => by
              simp only [LinearMap.zero_apply, map_zero, add_zero]
              apply DirectSumMod.ext'; intro i; change (0 : (F i).X (n + 1)) + -(0 : (F i).X (n + 1)) = 0; simp }⟩
        | @insert j t hjt ih =>
          rw [Finset.sum_insert hjt, ih, ← hrep j]
          apply Quotient.sound
          refine ⟨{
            h := fun _ => 0
            homotopy := fun n x => by
              simp only [LinearMap.zero_apply, map_zero, add_zero]
              apply DirectSumMod.ext'; intro i
              change ((if h : i = j then h ▸ (rep j).f (n + 1) x else 0) +
                  (if i ∈ t then (rep i).f (n + 1) x else 0)) +
                -(if i ∈ insert j t then (rep i).f (n + 1) x else 0) = 0
              rw [← sub_eq_add_neg]
              by_cases hij : i = j
              · subst hij; simp [hjt]
              · have hmem : i ∈ insert j t ↔ i ∈ t := by simp [hij]
                simp [hij, hmem] }⟩
      rw [hsub s]
      apply Quotient.sound
      refine ⟨{
        h := fun _ => 0
        homotopy := fun n x => by
          simp only [LinearMap.zero_apply, map_zero, add_zero]
          apply DirectSumMod.ext'; intro i
          change (if i ∈ s then (rep i).f (n + 1) x else 0) + -((rep i).f (n + 1) x) = 0
          by_cases hi : i ∈ s
          · rw [if_pos hi, add_neg_cancel]
          · simp only [rep, hi, ↓reduceIte, CochainMap.zero, LinearMap.zero_apply, neg_zero, add_zero] }⟩
    rw [hsum_eq] at hdiff
    rcases Quotient.exact hdiff with ⟨H⟩
    apply DirectSumMod.ext'; intro i
    rw [← hrep i]
    apply Quotient.sound
    refine ⟨{
      h := fun n =>
        { toFun := fun x => (H.h n x).val i
          map_add' := fun x y => congrArg (fun z => z.val i) (map_add (H.h n) x y)
          map_smul' := fun r x => congrArg (fun z => z.val i) (map_smul (H.h n) r x) }
      homotopy := fun n x => by
        rw [sub_eq_add_neg]
        change (rep i).f (n + 1) x + -(0 : (F i).X (n + 1)) =
          (F i).d n ((H.h n x).val i) + (H.h (n + 1) (P.toCochainComplex.d (n + 1) x)).val i
        exact congrArg (fun z => z.val i) (H.homotopy n x) }⟩
  · intro y
    induction y using Quotient.inductionOn with
    | h g =>
      let degs : Finset ℤ := intIcc P.lo P.hi
      let suppOfDeg : ℤ → Finset I := fun n =>
        Finset.univ.biUnion fun j : Fin (P.rank n) =>
          Classical.choose (g.f n (stdBasis j)).finite_support
      let S : Finset I := degs.biUnion suppOfDeg
      have hg_supp : ∀ (n : ℤ) (x : P.toCochainComplex.X n) (i : I),
          i ∉ S → (g.f n x).val i = 0 := by
        intro n x i hi
        by_cases hdeg : P.lo ≤ n ∧ n ≤ P.hi
        · rw [strictPerfect_map_eq_sum P n (g.f n) x]
          have hval_sum : ∀ (t : Finset (Fin (P.rank n))) (u : Fin (P.rank n) → (directSumComplex F).X n),
              (∑ j ∈ t, u j).val i = ∑ j ∈ t, (u j).val i := by
            intro t u
            induction t using Finset.induction with
            | empty => rfl
            | @insert a t hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat]
              exact congrArg ((u a).val i + ·) ih
          rw [hval_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          change x j • (g.f n (stdBasis j)).val i = 0
          have hnot : i ∉ Classical.choose (g.f n (stdBasis j)).finite_support := by
            intro hmem
            apply hi
            refine Finset.mem_biUnion.mpr ⟨n, mem_intIcc.mpr hdeg, ?_⟩
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩
          rw [Classical.choose_spec (g.f n (stdBasis j)).finite_support i hnot, smul_zero]
        · have hrank : P.rank n = 0 := P.rank_eq_zero n (by omega)
          have hx0 : x = 0 := funext fun j => Fin.elim0 (hrank ▸ j)
          rw [hx0, map_zero]; rfl
      let gi : ∀ i : I, CochainMap P.toCochainComplex (F i) := fun i =>
        { f := fun n =>
            { toFun := fun x => (g.f n x).val i
              map_add' := fun x y => congrArg (fun z => z.val i) (map_add (g.f n) x y)
              map_smul' := fun r x => congrArg (fun z => z.val i) (map_smul (g.f n) r x) }
          comm := fun n x => congrArg (fun z => z.val i) (g.comm n x) }
      let a : DirectSumMod R (fun i => HomK P.toCochainComplex (F i)) :=
        ⟨fun i => if i ∈ S then Quotient.mk (homKSetoid P.toCochainComplex (F i)) (gi i) else 0,
         ⟨S, fun i hi => by simp [hi]⟩⟩
      refine ⟨a, ?_⟩
      change directSumLift _ a = _
      rw [directSumLift_eq_sum _ a S (fun i hi => by simp [a, hi])]
      have hsub : ∀ t : Finset I, (∀ i ∈ t, i ∈ S) →
          ∑ i ∈ t, postcompK P.toCochainComplex (directSumInl F i) (a.val i) =
          Quotient.mk (homKSetoid P.toCochainComplex (directSumComplex F))
            { f := fun n =>
                { toFun := fun x =>
                    ⟨fun i => if i ∈ t then (g.f n x).val i else 0,
                     ⟨t, fun i hi => by simp [hi]⟩⟩
                  map_add' := fun x y => by
                    apply DirectSumMod.ext'; intro i
                    change (if i ∈ t then (g.f n (x + y)).val i else 0) =
                      (if i ∈ t then (g.f n x).val i else 0) + (if i ∈ t then (g.f n y).val i else 0)
                    by_cases hi : i ∈ t
                    · simp only [hi, ↓reduceIte]; exact congrArg (fun z => z.val i) (map_add (g.f n) x y)
                    · simp only [hi, ↓reduceIte, add_zero]
                  map_smul' := fun r x => by
                    apply DirectSumMod.ext'; intro i
                    change (if i ∈ t then (g.f n (r • x)).val i else 0) =
                      r • (if i ∈ t then (g.f n x).val i else 0)
                    by_cases hi : i ∈ t
                    · simp only [hi, ↓reduceIte]; exact congrArg (fun z => z.val i) (map_smul (g.f n) r x)
                    · simp only [hi, ↓reduceIte, smul_zero] }
              comm := fun n x => by
                apply DirectSumMod.ext'; intro i
                change (F i).d n (if i ∈ t then (g.f n x).val i else 0) =
                  if i ∈ t then (g.f (n + 1) (P.toCochainComplex.d n x)).val i else 0
                by_cases hi : i ∈ t
                · rw [if_pos hi, if_pos hi]; exact congrArg (fun z => z.val i) (g.comm n x)
                · simp [hi] } := by
        intro t
        induction t using Finset.induction with
        | empty =>
          intro _
          rw [Finset.sum_empty]
          apply Quotient.sound
          refine ⟨{
            h := fun _ => 0
            homotopy := fun n x => by
              simp only [LinearMap.zero_apply, map_zero, add_zero]
              apply DirectSumMod.ext'; intro i; change (0 : (F i).X (n + 1)) + -(0 : (F i).X (n + 1)) = 0; simp }⟩
        | @insert j t hjt ih =>
          intro ht
          have hjS : j ∈ S := ht j (Finset.mem_insert_self j t)
          rw [Finset.sum_insert hjt, ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))]
          change postcompK P.toCochainComplex (directSumInl F j)
              (if j ∈ S then Quotient.mk (homKSetoid P.toCochainComplex (F j)) (gi j) else 0) + _ = _
          rw [if_pos hjS]
          apply Quotient.sound
          refine ⟨{
            h := fun _ => 0
            homotopy := fun n x => by
              simp only [LinearMap.zero_apply, map_zero, add_zero]
              apply DirectSumMod.ext'; intro i
              change ((if h : i = j then h ▸ (g.f (n + 1) x).val j else 0) +
                  (if i ∈ t then (g.f (n + 1) x).val i else 0)) +
                -(if i ∈ insert j t then (g.f (n + 1) x).val i else 0) = 0
              rw [← sub_eq_add_neg]
              by_cases hij : i = j
              · subst hij; simp [hjt]
              · have hmem : i ∈ insert j t ↔ i ∈ t := by simp [hij]
                simp [hij, hmem] }⟩
      rw [hsub S (fun _ h => h)]
      apply Quotient.sound
      refine ⟨{
        h := fun _ => 0
        homotopy := fun n x => by
          simp only [LinearMap.zero_apply, map_zero, add_zero]
          apply DirectSumMod.ext'; intro i
          change (if i ∈ S then (g.f (n + 1) x).val i else 0) + -((g.f (n + 1) x).val i) = 0
          by_cases hi : i ∈ S
          · rw [if_pos hi, add_neg_cancel]
          · rw [if_neg hi, hg_supp (n + 1) x i hi, neg_zero, add_zero] }⟩

private lemma part4c_strictPerfect_colimit {R : Type} [CommRing R]
    (P : StrictPerfect R) {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : DirectedSystem R I) :
    Function.Bijective (colimitHomMap P.toCochainComplex D) := by
  classical
  have hsum_mk : ∀ (n : ℤ) (k : I) {α : Type} (t : Finset α) (u : α → (D.obj k).X n),
      colimitModMk (D.degSystem n) k (∑ j ∈ t, u j) =
        ∑ j ∈ t, colimitModMk (D.degSystem n) k (u j) := by
    intro n k α t u
    induction t using Finset.induction with
    | empty => simp [colimitModMk_zero]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, colimitModMk_add, ih]
  constructor
  · intro x y hxy
    have hdiff : colimitHomMap P.toCochainComplex D (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    set z := x - y
    revert hdiff
    induction z using Quotient.inductionOn with
    | h p =>
      intro hdiff
      rcases p with ⟨i, xi⟩
      induction xi using Quotient.inductionOn with
      | h f =>
        have hrel : ChainHomotopic ((colimitInl D i).comp f)
            (CochainMap.zero P.toCochainComplex (filteredColimitComplex D)) :=
          Quotient.exact hdiff
        rcases hrel with ⟨H⟩
        let degs1 : Finset ℤ := intIcc (P.lo - 1) (P.hi - 1)
        let basis1 : Finset (Σ n : ℤ, Fin (P.rank (n + 1))) :=
          degs1.sigma fun n => Finset.univ
        let idxH : (Σ n : ℤ, Fin (P.rank (n + 1))) → I := fun q =>
          (Quotient.out (H.h q.1 (stdBasis q.2))).1
        obtain ⟨k₀', hk₀'⟩ := exists_upper_bound_finset basis1 idxH
        obtain ⟨k₀, hik₀, hk₀'k₀⟩ := directed_of (· ≤ ·) i k₀'
        have hlift_H : ∀ (q : Σ n : ℤ, Fin (P.rank (n + 1))), q ∈ basis1 →
            ∃ v : (D.obj k₀).X q.1,
              colimitModMk (D.degSystem q.1) k₀ v = H.h q.1 (stdBasis q.2) := by
          intro q hq
          set r := Quotient.out (H.h q.1 (stdBasis q.2))
          have hle : r.1 ≤ k₀ := le_trans (hk₀' q hq) hk₀'k₀
          refine ⟨(D.map hle).f q.1 r.2, ?_⟩
          rw [colimitModMk_eq_of_le (D.degSystem q.1) hle r.2]
          exact Quotient.out_eq _
        let h₀ : ∀ n : ℤ, P.toCochainComplex.X (n + 1) →ₗ[R] (D.obj k₀).X n := fun n =>
          if hmem : P.lo - 1 ≤ n ∧ n ≤ P.hi - 1 then
            linOfBasis fun j =>
              Classical.choose (hlift_H ⟨n, j⟩
                (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩))
          else 0
        have hh₀_colim : ∀ (n : ℤ) (v : P.toCochainComplex.X (n + 1)),
            colimitModMk (D.degSystem n) k₀ (h₀ n v) = H.h n v := by
          intro n v
          by_cases hmem : P.lo - 1 ≤ n ∧ n ≤ P.hi - 1
          · rw [strictPerfect_map_eq_sum P (n + 1) (h₀ n) v, strictPerfect_map_eq_sum P (n + 1) (H.h n) v, hsum_mk]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsmul : ∀ (r : R) (u : (D.obj k₀).X n),
                colimitModMk (D.degSystem n) k₀ (r • u) = r • colimitModMk (D.degSystem n) k₀ u :=
              fun _ _ => rfl
            rw [hsmul]
            congr 1
            have hh0j : h₀ n (stdBasis j) = Classical.choose (hlift_H ⟨n, j⟩
                (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩)) := by
              change (if h : P.lo - 1 ≤ n ∧ n ≤ P.hi - 1 then
                linOfBasis fun j => Classical.choose (hlift_H ⟨n, j⟩
                  (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr h, Finset.mem_univ j⟩)) else 0) (stdBasis j) = _
              rw [dif_pos hmem]
              exact linOfBasis_apply_stdBasis (R := R) _ j
            rw [hh0j]
            exact Classical.choose_spec (hlift_H ⟨n, j⟩
              (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩))
          · have hrank : P.rank (n + 1) = 0 := P.rank_eq_zero (n + 1) (by omega)
            have hv0 : v = 0 := funext fun j => Fin.elim0 (hrank ▸ j)
            rw [hv0, map_zero (h₀ n), map_zero (H.h n)]
            exact colimitModMk_zero (D.degSystem n) k₀
        have heq_at : ∀ q : Σ n : ℤ, Fin (P.rank (n + 1)),
            ∃ (k : I) (hk : k₀ ≤ k),
              (D.map (le_trans hik₀ hk)).f (q.1 + 1) (f.f (q.1 + 1) (stdBasis q.2)) =
              (D.obj k).d q.1 ((D.map hk).f q.1 (h₀ q.1 (stdBasis q.2))) +
              (D.map hk).f (q.1 + 1) (h₀ (q.1 + 1) (P.d (q.1 + 1) (stdBasis q.2))) := by
          intro q
          have hzero : colimitModMk (D.degSystem (q.1 + 1)) k₀
              ((D.map hik₀).f (q.1 + 1) (f.f (q.1 + 1) (stdBasis q.2)) -
                ((D.obj k₀).d q.1 (h₀ q.1 (stdBasis q.2)) +
                 h₀ (q.1 + 1) (P.d (q.1 + 1) (stdBasis q.2)))) = 0 := by
            rw [colimitModMk_sub, colimitModMk_add,
                colimitModMk_eq_of_le (D.degSystem (q.1 + 1)) hik₀]
            have hd1 : colimitModMk (D.degSystem (q.1 + 1)) k₀
                ((D.obj k₀).d q.1 (h₀ q.1 (stdBasis q.2))) =
                (filteredColimitComplex D).d q.1 (H.h q.1 (stdBasis q.2)) := by
              rw [← hh₀_colim q.1 (stdBasis q.2)]; rfl
            rw [hd1, hh₀_colim (q.1 + 1) (P.d (q.1 + 1) (stdBasis q.2))]
            have hhom := H.homotopy q.1 (stdBasis q.2)
            change colimitModMk (D.degSystem (q.1 + 1)) i (f.f (q.1 + 1) (stdBasis q.2)) - 0 =
              (filteredColimitComplex D).d q.1 (H.h q.1 (stdBasis q.2)) +
              H.h (q.1 + 1) (P.d (q.1 + 1) (stdBasis q.2)) at hhom
            rw [sub_zero] at hhom
            let lhs : FilteredColimitMod R (D.degSystem (q.1 + 1)) :=
              colimitModMk (D.degSystem (q.1 + 1)) i (f.f (q.1 + 1) (stdBasis q.2))
            let rhs : FilteredColimitMod R (D.degSystem (q.1 + 1)) :=
              (filteredColimitComplex D).d q.1 (H.h q.1 (stdBasis q.2)) +
               H.h (q.1 + 1) (P.d (q.1 + 1) (stdBasis q.2))
            change lhs - rhs = 0
            have heq : lhs = rhs := hhom
            rw [heq, sub_self]
          rw [colimitModMk_eq_zero_iff] at hzero
          rcases hzero with ⟨k, hk, h0k⟩
          refine ⟨k, hk, ?_⟩
          rw [map_sub, map_add, ← D.map_comp hik₀ hk, ← (D.map hk).comm] at h0k
          exact sub_eq_zero.mp h0k
        obtain ⟨k₁, hk₁⟩ := exists_upper_bound_finset basis1 (fun q => Classical.choose (heq_at q))
        obtain ⟨k, hk₀k, hk₁k⟩ := directed_of (· ≤ ·) k₀ k₁
        have hik : i ≤ k := le_trans hik₀ hk₀k
        change colimitModMk (homDirectedSystem P.toCochainComplex D) i (Quotient.mk (homKSetoid P.toCochainComplex (D.obj i)) f) = 0
        rw [← colimitModMk_eq_of_le (homDirectedSystem P.toCochainComplex D) hik (Quotient.mk (homKSetoid P.toCochainComplex (D.obj i)) f)]
        have hzeroK : (homDirectedSystem P.toCochainComplex D).map hik
            (Quotient.mk (homKSetoid P.toCochainComplex (D.obj i)) f) = 0 := by
          apply Quotient.sound
          refine ⟨{
            h := fun n => ((D.map hk₀k).f n).comp (h₀ n)
            homotopy := fun n v => by
              change (D.map hik).f (n + 1) (f.f (n + 1) v) - 0 =
                (D.obj k).d n ((D.map hk₀k).f n (h₀ n v)) +
                (D.map hk₀k).f (n + 1) (h₀ (n + 1) (P.d (n + 1) v))
              rw [sub_zero]
              by_cases hmem : P.lo - 1 ≤ n ∧ n ≤ P.hi - 1
              · change (((D.map hik).f (n + 1)).comp (f.f (n + 1))) v =
                  (((D.obj k).d n).comp (((D.map hk₀k).f n).comp (h₀ n))) v +
                  (((D.map hk₀k).f (n + 1)).comp ((h₀ (n + 1)).comp (P.toCochainComplex.d (n + 1)))) v
                rw [strictPerfect_map_eq_sum P (n + 1) (((D.map hik).f (n + 1)).comp (f.f (n + 1))) v,
                    strictPerfect_map_eq_sum P (n + 1) (((D.obj k).d n).comp (((D.map hk₀k).f n).comp (h₀ n))) v,
                    strictPerfect_map_eq_sum P (n + 1) (((D.map hk₀k).f (n + 1)).comp ((h₀ (n + 1)).comp (P.toCochainComplex.d (n + 1)))) v,
                    ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← smul_add]
                congr 1
                set q : Σ m : ℤ, Fin (P.rank (m + 1)) := ⟨n, j⟩
                have hq : q ∈ basis1 :=
                  Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩
                set kq := Classical.choose (heq_at q)
                rcases Classical.choose_spec (heq_at q) with ⟨hk₀q, hqk⟩
                have hqk_le : kq ≤ k := le_trans (hk₁ q hq) hk₁k
                have hpush := congrArg ((D.map hqk_le).f (n + 1)) hqk
                rw [map_add, ← D.map_comp (le_trans hik₀ hk₀q) hqk_le,
                    ← (D.map hqk_le).comm, ← D.map_comp hk₀q hqk_le,
                    ← D.map_comp hk₀q hqk_le] at hpush
                exact hpush
              · have hrank : P.rank (n + 1) = 0 := P.rank_eq_zero (n + 1) (by omega)
                have hv0 : v = 0 := funext fun j => Fin.elim0 (hrank ▸ j)
                rw [hv0, map_zero (f.f (n + 1)), map_zero ((D.map hik).f (n + 1)),
                    map_zero (h₀ n), map_zero ((D.map hk₀k).f n), map_zero ((D.obj k).d n)]
                change (0 : (D.obj k).X (n + 1)) = 0 + (D.map hk₀k).f (n + 1) (h₀ (n + 1) (P.d (n + 1) 0))
                rw [map_zero (P.d (n + 1))]
                change (0 : (D.obj k).X (n + 1)) = 0 + (D.map hk₀k).f (n + 1) (h₀ (n + 1) 0)
                rw [map_zero (h₀ (n + 1)), map_zero ((D.map hk₀k).f (n + 1)), add_zero] }⟩
        rw [hzeroK, colimitModMk_zero]
  · intro y
    induction y using Quotient.inductionOn with
    | h g =>
      let degs : Finset ℤ := intIcc P.lo P.hi
      let basis : Finset (Σ n : ℤ, Fin (P.rank n)) :=
        degs.sigma fun n => Finset.univ
      let idxG : (Σ n : ℤ, Fin (P.rank n)) → I := fun q =>
        (Quotient.out (g.f q.1 (stdBasis q.2))).1
      obtain ⟨k₀, hk₀⟩ := exists_upper_bound_finset basis idxG
      have hlift_G : ∀ (q : Σ n : ℤ, Fin (P.rank n)), q ∈ basis →
          ∃ v : (D.obj k₀).X q.1,
            colimitModMk (D.degSystem q.1) k₀ v = g.f q.1 (stdBasis q.2) := by
        intro q hq
        set r := Quotient.out (g.f q.1 (stdBasis q.2))
        have hle : r.1 ≤ k₀ := hk₀ q hq
        refine ⟨(D.map hle).f q.1 r.2, ?_⟩
        rw [colimitModMk_eq_of_le (D.degSystem q.1) hle r.2]
        exact Quotient.out_eq _
      let g₀ : ∀ n : ℤ, P.toCochainComplex.X n →ₗ[R] (D.obj k₀).X n := fun n =>
        if hmem : P.lo ≤ n ∧ n ≤ P.hi then
          linOfBasis fun j =>
            Classical.choose (hlift_G ⟨n, j⟩
              (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩))
        else 0
      have hg₀_colim : ∀ (n : ℤ) (v : P.toCochainComplex.X n),
          colimitModMk (D.degSystem n) k₀ (g₀ n v) = g.f n v := by
        intro n v
        by_cases hmem : P.lo ≤ n ∧ n ≤ P.hi
        · rw [strictPerfect_map_eq_sum P n (g₀ n) v, strictPerfect_map_eq_sum P n (g.f n) v, hsum_mk]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsmul : ∀ (r : R) (u : (D.obj k₀).X n),
              colimitModMk (D.degSystem n) k₀ (r • u) = r • colimitModMk (D.degSystem n) k₀ u :=
            fun _ _ => rfl
          rw [hsmul]
          congr 1
          have hg0j : g₀ n (stdBasis j) = Classical.choose (hlift_G ⟨n, j⟩
              (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩)) := by
            change (if h : P.lo ≤ n ∧ n ≤ P.hi then
              linOfBasis fun j => Classical.choose (hlift_G ⟨n, j⟩
                (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr h, Finset.mem_univ j⟩)) else 0) (stdBasis j) = _
            rw [dif_pos hmem]
            exact linOfBasis_apply_stdBasis (R := R) _ j
          rw [hg0j]
          exact Classical.choose_spec (hlift_G ⟨n, j⟩
            (Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩))
        · have hrank : P.rank n = 0 := P.rank_eq_zero n (by omega)
          have hv0 : v = 0 := funext fun j => Fin.elim0 (hrank ▸ j)
          rw [hv0, map_zero (g₀ n), map_zero (g.f n)]
          exact colimitModMk_zero (D.degSystem n) k₀
      have hcomm_at : ∀ q : Σ n : ℤ, Fin (P.rank n),
          ∃ (k : I) (hk : k₀ ≤ k),
            (D.obj k).d q.1 ((D.map hk).f q.1 (g₀ q.1 (stdBasis q.2))) =
              (D.map hk).f (q.1 + 1) (g₀ (q.1 + 1) (P.d q.1 (stdBasis q.2))) := by
        intro q
        have hzero : colimitModMk (D.degSystem (q.1 + 1)) k₀
            ((D.obj k₀).d q.1 (g₀ q.1 (stdBasis q.2)) - g₀ (q.1 + 1) (P.d q.1 (stdBasis q.2))) = 0 := by
          rw [colimitModMk_sub]
          have hd1 : colimitModMk (D.degSystem (q.1 + 1)) k₀ ((D.obj k₀).d q.1 (g₀ q.1 (stdBasis q.2))) =
              (filteredColimitComplex D).d q.1 (g.f q.1 (stdBasis q.2)) := by
            rw [← hg₀_colim q.1 (stdBasis q.2)]; rfl
          rw [hd1, hg₀_colim (q.1 + 1) (P.d q.1 (stdBasis q.2)), g.comm q.1 (stdBasis q.2)]; exact sub_self _
        rw [colimitModMk_eq_zero_iff] at hzero
        rcases hzero with ⟨k, hk, h0k⟩
        refine ⟨k, hk, ?_⟩
        rw [map_sub, ← (D.map hk).comm] at h0k
        exact sub_eq_zero.mp h0k
      obtain ⟨k₁, hk₁⟩ := exists_upper_bound_finset basis (fun q => Classical.choose (hcomm_at q))
      obtain ⟨k, hk₀k, hk₁k⟩ := directed_of (· ≤ ·) k₀ k₁
      let gk : CochainMap P.toCochainComplex (D.obj k) :=
        { f := fun n => ((D.map hk₀k).f n).comp (g₀ n)
          comm := fun n v => by
            by_cases hmem : P.lo ≤ n ∧ n ≤ P.hi
            · change (((D.obj k).d n).comp (((D.map hk₀k).f n).comp (g₀ n))) v =
                ((((D.map hk₀k).f (n + 1)).comp (g₀ (n + 1))).comp (P.toCochainComplex.d n)) v
              rw [strictPerfect_map_eq_sum P n (((D.obj k).d n).comp (((D.map hk₀k).f n).comp (g₀ n))) v,
                  strictPerfect_map_eq_sum P n ((((D.map hk₀k).f (n + 1)).comp (g₀ (n + 1))).comp (P.toCochainComplex.d n)) v]
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              set q : Σ m : ℤ, Fin (P.rank m) := ⟨n, j⟩
              have hq : q ∈ basis :=
                Finset.mem_sigma.mpr ⟨mem_intIcc.mpr hmem, Finset.mem_univ j⟩
              set kq := Classical.choose (hcomm_at q)
              rcases Classical.choose_spec (hcomm_at q) with ⟨hk₀q, hqk⟩
              have hqk_le : kq ≤ k := le_trans (hk₁ q hq) hk₁k
              have hpush := congrArg ((D.map hqk_le).f (n + 1)) hqk
              rw [← (D.map hqk_le).comm, ← D.map_comp hk₀q hqk_le,
                  ← D.map_comp hk₀q hqk_le] at hpush
              exact hpush
            · have hrank : P.rank n = 0 := P.rank_eq_zero n (by omega)
              have hv0 : v = 0 := funext fun j => Fin.elim0 (hrank ▸ j)
              simp only [hv0, map_zero] }
      refine ⟨colimitModMk (homDirectedSystem P.toCochainComplex D) k
        (Quotient.mk (homKSetoid P.toCochainComplex (D.obj k)) gk), ?_⟩
      change postcompK P.toCochainComplex (colimitInl D k)
        (Quotient.mk (homKSetoid P.toCochainComplex (D.obj k)) gk) =
        Quotient.mk (homKSetoid P.toCochainComplex (filteredColimitComplex D)) g
      apply Quotient.sound
      refine ⟨{
        h := fun _ => 0
        homotopy := fun n v => by
          simp only [LinearMap.zero_apply, map_zero, add_zero]
          let lhs : FilteredColimitMod R (D.degSystem (n + 1)) :=
            colimitModMk (D.degSystem (n + 1)) k ((D.map hk₀k).f (n + 1) (g₀ (n + 1) v))
          let rhs : FilteredColimitMod R (D.degSystem (n + 1)) := g.f (n + 1) v
          change lhs - rhs = 0
          have heq : lhs = rhs := by
            change colimitModMk (D.degSystem (n + 1)) k ((D.map hk₀k).f (n + 1) (g₀ (n + 1) v)) = g.f (n + 1) v
            rw [colimitModMk_eq_of_le (D.degSystem (n + 1)) hk₀k, hg₀_colim]
          rw [heq, sub_self] }⟩


end

end OMA.P_mo_110101

theorem OMA.solution : type_of% @OMA.S_mo_110101.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ P
    exact ⟨OMA.P_mo_110101.part1_forward P, OMA.P_mo_110101.part1_backward P⟩
  · intro R _ I _ _ _ D E α hα
    exact OMA.P_mo_110101.part2_colimitMap_isQuasiIso R α hα
  · intro R _ S
    exact OMA.P_mo_110101.part3_telToColim_isQuasiIso R S
  · intro R _ P
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C D f hf
      exact OMA.P_mo_110101.part4a_strictPerfect_kProjective P f hf
    · intro I F
      exact OMA.P_mo_110101.part4b_strictPerfect_directSum P F
    · intro I _ _ _ D
      exact OMA.P_mo_110101.part4c_strictPerfect_colimit P D
    · intro S
      exact OMA.P_mo_110101.part4a_strictPerfect_kProjective P (telToColim S)
        (OMA.P_mo_110101.part3_telToColim_isQuasiIso R S)
