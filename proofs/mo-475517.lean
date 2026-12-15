import OMAStatements.S_mo_475517

namespace OMA.P_mo_475517

open OMA.S_mo_475517

section ListAndPrefixHelpers

private lemma nat_exists_min (P : ℕ → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  have hstrong : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro hn
        by_cases hlt : ∃ k < n, P k
        · rcases hlt with ⟨k, hkn, hk⟩
          exact ih k hkn hk
        · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩
  rcases h with ⟨n, hn⟩
  exact hstrong n hn

private lemma list_reverse_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l a, P l → P (l ++ [a])) : ∀ s : List α, P s := by
  intro s
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons a t ih =>
        rw [List.reverse_cons]
        exact hsnoc t.reverse a ih
  simpa [List.reverse_reverse] using hrev s.reverse

private lemma prefixOf_length {α : Type} (f : ℕ → α) : ∀ n : ℕ, (prefixOf f n).length = n
  | 0 => rfl
  | n + 1 => by
      dsimp only [prefixOf]
      rw [List.length_append, prefixOf_length f n]
      rfl

private lemma prefixOf_getElem {α : Type} (f : ℕ → α) :
    ∀ (n i : ℕ) (hi : i < (prefixOf f n).length), (prefixOf f n)[i]'hi = f i
  | 0, _, hi => by cases hi
  | n + 1, i, hi => by
      have hlen : (prefixOf f n).length = n := prefixOf_length f n
      have hi' : i < n + 1 := by
        rw [prefixOf_length] at hi
        exact hi
      dsimp only [prefixOf] at hi ⊢
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by rw [hlen]; exact hlt)]
        exact prefixOf_getElem f n i (by rw [hlen]; exact hlt)
      · have heq : i = n := by omega
        subst heq
        rw [List.getElem_append_right (by rw [hlen])]
        simp [hlen]

private lemma isTree_take {α : Type} {T : List α → Prop} (hT : IsTree T) :
    ∀ (s : List α) (m : ℕ), m ≤ s.length → T s → T (s.take m) := by
  intro s
  refine list_reverse_ind (P := fun s => ∀ m, m ≤ s.length → T s → T (s.take m)) ?_ ?_ s
  · intro m _ h
    simpa using h
  · intro l a ih m hm h
    rw [List.length_append, List.length_singleton] at hm
    by_cases heq : m = l.length + 1
    · subst heq
      rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton])]
      exact h
    · have hle : m ≤ l.length := by omega
      rw [List.take_append_of_le_length hle]
      exact ih m hle (hT l a h)

private lemma list_take_zip {α β : Type} (l₁ : List α) (l₂ : List β) (n : ℕ) :
    (List.zip l₁ l₂).take n = List.zip (l₁.take n) (l₂.take n) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_zip, List.length_zip, List.length_take, List.length_take]
    omega
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_zip, List.getElem_zip, List.getElem_take, List.getElem_take]

private def encodeList : List ℕ → ℕ
  | [] => 0
  | a :: t => Nat.pair a (encodeList t) + 1

private def decodeList (n : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | m + 1 =>
      have _ : (Nat.unpair m).2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      (Nat.unpair m).1 :: decodeList (Nat.unpair m).2
termination_by n

private lemma decodeList_encodeList : ∀ u : List ℕ, decodeList (encodeList u) = u
  | [] => by
      unfold encodeList
      rw [decodeList.eq_def]
  | a :: t => by
      unfold encodeList
      rw [decodeList.eq_def]
      dsimp only
      rw [Nat.unpair_pair, decodeList_encodeList t]

private lemma zip_prefixOf {α β : Type} (f : ℕ → α) (g : ℕ → β) :
    ∀ n : ℕ, List.zip (prefixOf f n) (prefixOf g n) = prefixOf (fun i => (f i, g i)) n
  | 0 => rfl
  | n + 1 => by
      dsimp only [prefixOf]
      rw [List.zip_append (by rw [prefixOf_length, prefixOf_length]), zip_prefixOf f g n]
      rfl

end ListAndPrefixHelpers

section SigmaAlgebraClosures

private lemma isBorel_congr {S T : (ℕ → Bool) → Prop} (h : ∀ X, S X ↔ T X)
    (hS : IsBorel S) : IsBorel T := by
  have heq : S = T := funext (fun X => propext (h X))
  exact heq ▸ hS

private lemma isBorel_const_true : IsBorel (fun _ => True) := by
  apply isBorel_congr (S := fun X => ∃ k : ℕ, (if k = 0 then X 0 = true else ¬ (X 0 = true)))
  · intro X
    constructor
    · intro _; trivial
    · intro _
      by_cases h : X 0 = true
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  · apply IsBorel.iUnion
    intro k
    by_cases hk : k = 0
    · exact isBorel_congr (fun X => by simp [hk]) (IsBorel.cyl 0 true)
    · exact isBorel_congr (fun X => by simp [hk]) (IsBorel.compl (IsBorel.cyl 0 true))

private lemma isBorel_const_false : IsBorel (fun _ => False) := by
  apply isBorel_congr (S := fun _ => ¬ True)
  · intro _; simp
  · exact IsBorel.compl isBorel_const_true

private lemma isBorel_or {S T : (ℕ → Bool) → Prop} (hS : IsBorel S) (hT : IsBorel T) :
    IsBorel (fun X => S X ∨ T X) := by
  apply isBorel_congr (S := fun X => ∃ k : ℕ, if k = 0 then S X else T X)
  · intro X
    constructor
    · rintro ⟨k, hk⟩
      by_cases h0 : k = 0
      · left; simpa [h0] using hk
      · right; simpa [h0] using hk
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  · apply IsBorel.iUnion
    intro k
    by_cases h0 : k = 0
    · exact isBorel_congr (fun X => by simp [h0]) hS
    · exact isBorel_congr (fun X => by simp [h0]) hT

private lemma isBorel_and {S T : (ℕ → Bool) → Prop} (hS : IsBorel S) (hT : IsBorel T) :
    IsBorel (fun X => S X ∧ T X) := by
  apply isBorel_congr (S := fun X => ¬ (¬ S X ∨ ¬ T X))
  · intro X
    constructor
    · intro h
      by_contra hnt
      apply h
      by_cases hs : S X
      · right; intro ht; exact hnt ⟨hs, ht⟩
      · left; exact hs
    · rintro ⟨hs, ht⟩ (hns | hnt)
      · exact hns hs
      · exact hnt ht
  · exact IsBorel.compl (isBorel_or (IsBorel.compl hS) (IsBorel.compl hT))

private lemma isBorel_iInter {F : ℕ → (ℕ → Bool) → Prop} (hF : ∀ k, IsBorel (F k)) :
    IsBorel (fun X => ∀ k, F k X) := by
  apply isBorel_congr (S := fun X => ¬ ∃ k, ¬ F k X)
  · intro X
    constructor
    · intro h k
      by_contra hnk
      exact h ⟨k, hnk⟩
    · rintro h ⟨k, hnk⟩
      exact hnk (h k)
  · exact IsBorel.compl (IsBorel.iUnion (fun k => IsBorel.compl (hF k)))

private lemma isBorel_of_prefix :
    ∀ (n : ℕ) (P : List Bool → Prop), IsBorel (fun X => P (prefixOf X n))
  | 0, P => by
      by_cases h : P []
      · exact isBorel_congr (fun _ => ⟨fun _ => h, fun _ => trivial⟩) isBorel_const_true
      · exact isBorel_congr (fun _ => ⟨False.elim, fun hp => h hp⟩) isBorel_const_false
  | n + 1, P => by
      have hF := isBorel_of_prefix n (fun s => P (s ++ [false]))
      have hT := isBorel_of_prefix n (fun s => P (s ++ [true]))
      have hcomb := isBorel_or
        (isBorel_and (IsBorel.cyl n false) hF)
        (isBorel_and (IsBorel.cyl n true) hT)
      apply isBorel_congr _ hcomb
      intro X
      dsimp only [prefixOf]
      cases hXn : X n with
      | false => simp
      | true => simp

private lemma isBorel2_congr {R₁ R₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h : ∀ X Y, R₁ X Y ↔ R₂ X Y) (hR : IsBorel2 R₁) : IsBorel2 R₂ := by
  have heq : R₁ = R₂ := funext (fun X => funext (fun Y => propext (h X Y)))
  exact heq ▸ hR

private lemma isBorel2_const_true : IsBorel2 (fun _ _ => True) := by
  apply isBorel2_congr (R₁ := fun X _ => ∃ k : ℕ, if k = 0 then X 0 = true else ¬ (X 0 = true))
  · intro X _
    constructor
    · intro _; trivial
    · intro _
      by_cases h : X 0 = true
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  · apply IsBorel2.iUnion
    intro k
    by_cases h0 : k = 0
    · exact isBorel2_congr (fun X _ => by simp [h0]) (IsBorel2.cylX 0 true)
    · exact isBorel2_congr (fun X _ => by simp [h0]) (IsBorel2.compl (IsBorel2.cylX 0 true))

private lemma isBorel2_const_false : IsBorel2 (fun _ _ => False) := by
  apply isBorel2_congr (R₁ := fun _ _ => ¬ True)
  · intro _ _; simp
  · exact IsBorel2.compl isBorel2_const_true

private lemma isBorel2_or {R₁ R₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h1 : IsBorel2 R₁) (h2 : IsBorel2 R₂) : IsBorel2 (fun X Y => R₁ X Y ∨ R₂ X Y) := by
  apply isBorel2_congr (R₁ := fun X Y => ∃ k : ℕ, if k = 0 then R₁ X Y else R₂ X Y)
  · intro X Y
    constructor
    · rintro ⟨k, hk⟩
      by_cases h0 : k = 0
      · left; simpa [h0] using hk
      · right; simpa [h0] using hk
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  · apply IsBorel2.iUnion
    intro k
    by_cases h0 : k = 0
    · exact isBorel2_congr (fun X Y => by simp [h0]) h1
    · exact isBorel2_congr (fun X Y => by simp [h0]) h2

private lemma isBorel2_and {R₁ R₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h1 : IsBorel2 R₁) (h2 : IsBorel2 R₂) : IsBorel2 (fun X Y => R₁ X Y ∧ R₂ X Y) := by
  apply isBorel2_congr (R₁ := fun X Y => ¬ (¬ R₁ X Y ∨ ¬ R₂ X Y))
  · intro X Y
    constructor
    · intro h
      by_contra hnt
      apply h
      by_cases h1x : R₁ X Y
      · right; intro h2x; exact hnt ⟨h1x, h2x⟩
      · left; exact h1x
    · rintro ⟨h1x, h2x⟩ (hn1 | hn2)
      · exact hn1 h1x
      · exact hn2 h2x
  · exact IsBorel2.compl (isBorel2_or (IsBorel2.compl h1) (IsBorel2.compl h2))

private lemma isSigma11_congr {S T : (ℕ → Bool) → Prop} (h : ∀ X, S X ↔ T X)
    (hS : IsSigma11Measurable S) : IsSigma11Measurable T := by
  have heq : S = T := funext (fun X => propext (h X))
  exact heq ▸ hS

private lemma isSigma11_const_true : IsSigma11Measurable (fun _ => True) := by
  apply IsSigma11Measurable.analytic
  refine ⟨fun _ => True, fun _ _ _ => trivial, fun _ => ?_⟩
  exact ⟨fun _ => ⟨fun _ => 0, fun _ => trivial⟩, fun _ => trivial⟩

private lemma isSigma11_const_false : IsSigma11Measurable (fun _ => False) := by
  apply isSigma11_congr (S := fun _ => ¬ True)
  · intro _; simp
  · exact IsSigma11Measurable.compl isSigma11_const_true

private lemma isSigma11_or {S T : (ℕ → Bool) → Prop}
    (hS : IsSigma11Measurable S) (hT : IsSigma11Measurable T) :
    IsSigma11Measurable (fun X => S X ∨ T X) := by
  apply isSigma11_congr (S := fun X => ∃ k : ℕ, if k = 0 then S X else T X)
  · intro X
    constructor
    · rintro ⟨k, hk⟩
      by_cases h0 : k = 0
      · left; simpa [h0] using hk
      · right; simpa [h0] using hk
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  · apply IsSigma11Measurable.iUnion
    intro k
    by_cases h0 : k = 0
    · exact isSigma11_congr (fun X => by simp [h0]) hS
    · exact isSigma11_congr (fun X => by simp [h0]) hT

private lemma isSigma11_and {S T : (ℕ → Bool) → Prop}
    (hS : IsSigma11Measurable S) (hT : IsSigma11Measurable T) :
    IsSigma11Measurable (fun X => S X ∧ T X) := by
  apply isSigma11_congr (S := fun X => ¬ (¬ S X ∨ ¬ T X))
  · intro X
    constructor
    · intro h
      by_contra hnt
      apply h
      by_cases hs : S X
      · right; intro ht; exact hnt ⟨hs, ht⟩
      · left; exact hs
    · rintro ⟨hs, ht⟩ (hns | hnt)
      · exact hns hs
      · exact hnt ht
  · exact IsSigma11Measurable.compl
      (isSigma11_or (IsSigma11Measurable.compl hS) (IsSigma11Measurable.compl hT))

private lemma isSigma11_finInter {F : ℕ → (ℕ → Bool) → Prop} :
    ∀ (n : ℕ), (∀ m < n, IsSigma11Measurable (F m)) →
      IsSigma11Measurable (fun X => ∀ m < n, F m X)
  | 0, _ => by
      apply isSigma11_congr (S := fun _ => True)
      · intro _; constructor
        · intro _ m hm; omega
        · intro _; trivial
      · exact isSigma11_const_true
  | n + 1, hF => by
      have hprev := isSigma11_finInter n (fun m hm => hF m (Nat.lt_succ_of_lt hm))
      have hlast := hF n (Nat.lt_succ_self n)
      apply isSigma11_congr _ (isSigma11_and hprev hlast)
      intro X
      constructor
      · rintro ⟨hp, hl⟩ m hm
        by_cases hlt : m < n
        · exact hp m hlt
        · have heq : m = n := by omega
          subst heq
          exact hl
      · intro h
        exact ⟨fun m hm => h m (Nat.lt_succ_of_lt hm), h n (Nat.lt_succ_self n)⟩

private lemma isSigma11_listUnion {F : List ℕ → (ℕ → Bool) → Prop}
    (hF : ∀ u : List ℕ, IsSigma11Measurable (F u)) :
    IsSigma11Measurable (fun X => ∃ u : List ℕ, F u X) := by
  apply isSigma11_congr (S := fun X => ∃ k : ℕ, F (decodeList k) X)
  · intro X
    constructor
    · rintro ⟨k, hk⟩; exact ⟨decodeList k, hk⟩
    · rintro ⟨u, hu⟩; exact ⟨encodeList u, by rw [decodeList_encodeList]; exact hu⟩
  · exact IsSigma11Measurable.iUnion (fun k => hF (decodeList k))

end SigmaAlgebraClosures

section Part1ArithToBorel

private lemma part1_arith_borel :
    ∀ (φ : ArithFormula) (env : ℕ → ℕ), IsBorel2 (fun X Y => φ.eval X Y env)
  | .eq t₁ t₂, env => by
      dsimp only [ArithFormula.eval]
      by_cases h : t₁.eval env = t₂.eval env
      · exact isBorel2_congr (fun _ _ => ⟨fun _ => h, fun _ => trivial⟩) isBorel2_const_true
      · exact isBorel2_congr (fun _ _ => ⟨False.elim, fun heq => h heq⟩) isBorel2_const_false
  | .memX t, env => IsBorel2.cylX (t.eval env) true
  | .memY t, env => IsBorel2.cylY (t.eval env) true
  | .not φ, env => IsBorel2.compl (part1_arith_borel φ env)
  | .and φ ψ, env => isBorel2_and (part1_arith_borel φ env) (part1_arith_borel ψ env)
  | .existsN φ, env => IsBorel2.iUnion (fun k => part1_arith_borel φ (updateEnv env k))

end Part1ArithToBorel

section Part2BorelToAnalytic

private lemma isAnalytic2_congr {R₁ R₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h : ∀ X Y, R₁ X Y ↔ R₂ X Y) (hA : IsAnalytic2 R₁) : IsAnalytic2 R₂ := by
  rcases hA with ⟨T, hT, hEq⟩
  exact ⟨T, hT, fun X Y => (h X Y).symm.trans (hEq X Y)⟩

private lemma isAnalytic2_cylX (m : ℕ) (b : Bool) : IsAnalytic2 (fun X _ => X m = b) := by
  refine ⟨fun s => ∀ (h : m < s.length), (s[m]'h).1 = b, ?_, ?_⟩
  · intro s a hs hm
    have h1 := hs (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left hm] at h1
    exact h1
  · intro X Y
    constructor
    · intro hX
      refine ⟨fun _ => 0, fun n hn => ?_⟩
      rw [prefixOf_getElem]
      exact hX
    · rintro ⟨α, hα⟩
      have h1 := hα (m + 1) (by rw [prefixOf_length]; omega)
      rw [prefixOf_getElem] at h1
      exact h1

private lemma isAnalytic2_cylY (m : ℕ) (b : Bool) : IsAnalytic2 (fun _ Y => Y m = b) := by
  refine ⟨fun s => ∀ (h : m < s.length), (s[m]'h).2.1 = b, ?_, ?_⟩
  · intro s a hs hm
    have h1 := hs (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left hm] at h1
    exact h1
  · intro X Y
    constructor
    · intro hY
      refine ⟨fun _ => 0, fun n hn => ?_⟩
      rw [prefixOf_getElem]
      exact hY
    · rintro ⟨α, hα⟩
      have h1 := hα (m + 1) (by rw [prefixOf_length]; omega)
      rw [prefixOf_getElem] at h1
      exact h1

private def shiftTriple (s : List (Bool × Bool × ℕ)) :
    ∀ (m : ℕ), m + 1 ≤ s.length → List (Bool × Bool × ℕ)
  | 0, _ => []
  | m + 1, hm =>
      shiftTriple s m (by omega) ++
        [((s[m]'(by omega)).1, (s[m]'(by omega)).2.1, (s[m + 1]'(by omega)).2.2)]

private lemma shiftTriple_append (s : List (Bool × Bool × ℕ)) (a : Bool × Bool × ℕ) :
    ∀ (m : ℕ) (hm : m + 1 ≤ s.length),
      shiftTriple (s ++ [a]) m (by rw [List.length_append, List.length_singleton]; omega) =
        shiftTriple s m hm
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [shiftTriple]
      rw [shiftTriple_append s a m (by omega),
          List.getElem_append_left (by omega),
          List.getElem_append_left (by omega)]

private lemma shiftTriple_prefixOf (X Y : ℕ → Bool) (α : ℕ → ℕ) (n : ℕ) :
    ∀ (m : ℕ) (hm : m + 1 ≤ (prefixOf (fun i => (X i, Y i, α i)) n).length),
      shiftTriple (prefixOf (fun i => (X i, Y i, α i)) n) m hm =
        prefixOf (fun i => (X i, Y i, α (i + 1))) m
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [shiftTriple, prefixOf]
      rw [shiftTriple_prefixOf X Y α n m (by omega),
          prefixOf_getElem, prefixOf_getElem]

private lemma isAnalytic2_iUnion {F : ℕ → (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hF : ∀ k, IsAnalytic2 (F k)) : IsAnalytic2 (fun X Y => ∃ k, F k X Y) := by
  let T : ℕ → List (Bool × Bool × ℕ) → Prop := fun k => Classical.choose (hF k)
  have hEq : ∀ k X Y, F k X Y ↔
      ∃ α : ℕ → ℕ, ∀ n : ℕ, T k (prefixOf (fun i => (X i, Y i, α i)) n) :=
    fun k => (Classical.choose_spec (hF k)).2
  let Tu : List (Bool × Bool × ℕ) → Prop := fun s =>
    ∀ (h0 : 0 < s.length) (m : ℕ) (hm : m + 1 ≤ s.length),
      T (s[0]'h0).2.2 (shiftTriple s m hm)
  refine ⟨Tu, ?_, ?_⟩
  · intro s a hs h0 m hm
    have h1 := hs (by rw [List.length_append, List.length_singleton]; omega) m
      (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left h0, shiftTriple_append s a m hm] at h1
    exact h1
  · intro X Y
    constructor
    · rintro ⟨k, hFk⟩
      rcases (hEq k X Y).mp hFk with ⟨α, hα⟩
      let β : ℕ → ℕ := fun i => match i with | 0 => k | i + 1 => α i
      refine ⟨β, fun n h0 m hm => ?_⟩
      rw [prefixOf_getElem, shiftTriple_prefixOf X Y β n m hm]
      exact hα m
    · rintro ⟨β, hβ⟩
      refine ⟨β 0, (hEq (β 0) X Y).mpr ⟨fun i => β (i + 1), fun m => ?_⟩⟩
      have h0 : 0 < (prefixOf (fun i => (X i, Y i, β i)) (m + 1)).length := by
        rw [prefixOf_length]; exact Nat.zero_lt_succ m
      have hm1 : m + 1 ≤ (prefixOf (fun i => (X i, Y i, β i)) (m + 1)).length := by
        rw [prefixOf_length]
      have h1 := hβ (m + 1) h0 m hm1
      rw [prefixOf_getElem, shiftTriple_prefixOf X Y β (m + 1) m hm1] at h1
      exact h1

private def extractRow (s : List (Bool × Bool × ℕ)) (k : ℕ) :
    ∀ (m : ℕ), (∀ i < m, Nat.pair k i < s.length) → List (Bool × Bool × ℕ)
  | 0, _ => []
  | m + 1, hm =>
      have hpm : Nat.pair k m < s.length := hm m (Nat.lt_succ_self m)
      have hml : m < s.length := Nat.lt_of_le_of_lt (Nat.right_le_pair k m) hpm
      extractRow s k m (fun i hi => hm i (Nat.lt_succ_of_lt hi)) ++
        [((s[m]'hml).1, (s[m]'hml).2.1, (s[Nat.pair k m]'hpm).2.2)]

private lemma extractRow_append (s : List (Bool × Bool × ℕ)) (a : Bool × Bool × ℕ) (k : ℕ) :
    ∀ (m : ℕ) (hm : ∀ i < m, Nat.pair k i < s.length),
      extractRow (s ++ [a]) k m (fun i hi => by
          rw [List.length_append, List.length_singleton]; have := hm i hi; omega) =
        extractRow s k m hm
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [extractRow]
      have hpm : Nat.pair k m < s.length := hm m (Nat.lt_succ_self m)
      have hml : m < s.length := Nat.lt_of_le_of_lt (Nat.right_le_pair k m) hpm
      rw [extractRow_append s a k m (fun i hi => hm i (Nat.lt_succ_of_lt hi)),
          List.getElem_append_left hml, List.getElem_append_left hpm]

private lemma extractRow_prefixOf (X Y : ℕ → Bool) (α : ℕ → ℕ) (n k : ℕ) :
    ∀ (m : ℕ) (hm : ∀ i < m, Nat.pair k i < (prefixOf (fun i => (X i, Y i, α i)) n).length),
      extractRow (prefixOf (fun i => (X i, Y i, α i)) n) k m hm =
        prefixOf (fun i => (X i, Y i, α (Nat.pair k i))) m
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [extractRow, prefixOf]
      rw [extractRow_prefixOf X Y α n k m (fun i hi => hm i (Nat.lt_succ_of_lt hi)),
          prefixOf_getElem, prefixOf_getElem]

private def maxPair (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (maxPair k m) (Nat.pair k m + 1)

private lemma lt_maxPair (k : ℕ) : ∀ (m i : ℕ), i < m → Nat.pair k i < maxPair k m
  | 0, _, hi => by omega
  | m + 1, i, hi => by
      dsimp only [maxPair]
      by_cases hlt : i < m
      · exact Nat.lt_of_lt_of_le (lt_maxPair k m i hlt) (Nat.le_max_left _ _)
      · have heq : i = m := by omega
        subst heq
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

private lemma isAnalytic2_iInter {F : ℕ → (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hF : ∀ k, IsAnalytic2 (F k)) : IsAnalytic2 (fun X Y => ∀ k, F k X Y) := by
  let T : ℕ → List (Bool × Bool × ℕ) → Prop := fun k => Classical.choose (hF k)
  have hEq : ∀ k X Y, F k X Y ↔
      ∃ α : ℕ → ℕ, ∀ n : ℕ, T k (prefixOf (fun i => (X i, Y i, α i)) n) :=
    fun k => (Classical.choose_spec (hF k)).2
  let Ti : List (Bool × Bool × ℕ) → Prop := fun s =>
    ∀ (k m : ℕ) (hm : ∀ i < m, Nat.pair k i < s.length), T k (extractRow s k m hm)
  refine ⟨Ti, ?_, ?_⟩
  · intro s a hs k m hm
    have h1 := hs k m (fun i hi => by
      rw [List.length_append, List.length_singleton]; have := hm i hi; omega)
    rw [extractRow_append s a k m hm] at h1
    exact h1
  · intro X Y
    constructor
    · intro hAll
      have hα : ∀ k, ∃ α : ℕ → ℕ, ∀ n, T k (prefixOf (fun i => (X i, Y i, α i)) n) :=
        fun k => (hEq k X Y).mp (hAll k)
      let f : ℕ → ℕ → ℕ := fun k => Classical.choose (hα k)
      have hf : ∀ k n, T k (prefixOf (fun i => (X i, Y i, f k i)) n) :=
        fun k => Classical.choose_spec (hα k)
      let α : ℕ → ℕ := fun p => f (Nat.unpair p).1 (Nat.unpair p).2
      refine ⟨α, fun n k m hm => ?_⟩
      rw [extractRow_prefixOf X Y α n k m hm]
      have heqfn : (fun i => (X i, Y i, α (Nat.pair k i))) = (fun i => (X i, Y i, f k i)) := by
        funext i
        dsimp only [α]
        rw [Nat.unpair_pair]
      rw [heqfn]
      exact hf k m
    · rintro ⟨α, hα⟩ k
      refine (hEq k X Y).mpr ⟨fun i => α (Nat.pair k i), fun m => ?_⟩
      have hm : ∀ i < m, Nat.pair k i < (prefixOf (fun i => (X i, Y i, α i)) (maxPair k m)).length := by
        rw [prefixOf_length]
        exact lt_maxPair k m
      have h1 := hα (maxPair k m) k m hm
      rw [extractRow_prefixOf X Y α (maxPair k m) k m hm] at h1
      exact h1

private lemma borel2_analytic_pair {R : (ℕ → Bool) → (ℕ → Bool) → Prop} (hR : IsBorel2 R) :
    IsAnalytic2 R ∧ IsAnalytic2 (fun X Y => ¬ R X Y) := by
  induction hR with
  | cylX n b =>
      refine ⟨isAnalytic2_cylX n b, ?_⟩
      apply isAnalytic2_congr (R₁ := fun X _ => X n = !b)
      · intro X _
        cases hX : X n <;> cases b <;> simp [hX]
      · exact isAnalytic2_cylX n (!b)
  | cylY n b =>
      refine ⟨isAnalytic2_cylY n b, ?_⟩
      apply isAnalytic2_congr (R₁ := fun _ Y => Y n = !b)
      · intro _ Y
        cases hY : Y n <;> cases b <;> simp [hY]
      · exact isAnalytic2_cylY n (!b)
  | compl _ ih =>
      refine ⟨ih.2, ?_⟩
      apply isAnalytic2_congr (R₁ := _) _ ih.1
      intro X Y
      exact not_not.symm
  | @iUnion F _ ih =>
      refine ⟨isAnalytic2_iUnion (fun k => (ih k).1), ?_⟩
      apply isAnalytic2_congr (R₁ := fun X Y => ∀ k, ¬ F k X Y)
      · intro X Y
        exact not_exists.symm
      · exact isAnalytic2_iInter (fun k => (ih k).2)

private lemma part2_borel_analytic (R : (ℕ → Bool) → (ℕ → Bool) → Prop) (hR : IsBorel2 R) :
    IsAnalytic2 R :=
  (borel2_analytic_pair hR).1

end Part2BorelToAnalytic

section Part3JankovVonNeumann

private def decodeY (w : ℕ) : Bool := (w % 2 == 1)
private def decodeA (w : ℕ) : ℕ := w / 2
private def encodeYA (y : Bool) (a : ℕ) : ℕ := 2 * a + (if y then 1 else 0)

private lemma decodeY_encodeYA (y : Bool) (a : ℕ) : decodeY (encodeYA y a) = y := by
  cases y <;> simp [decodeY, encodeYA]

private lemma decodeA_encodeYA (y : Bool) (a : ℕ) : decodeA (encodeYA y a) = a := by
  cases y
  · simp [decodeA, encodeYA]
  · simp [decodeA, encodeYA]; omega

private def Extensible (T' : List (Bool × ℕ) → Prop) (X : ℕ → Bool) (u : List ℕ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ (i : ℕ) (hi : i < u.length), w i = u[i]'hi) ∧
    ∀ k : ℕ, T' (prefixOf (fun i => (X i, w i)) k)

private lemma extensible_isAnalytic (T' : List (Bool × ℕ) → Prop) (hT' : IsTree T')
    (u : List ℕ) : IsAnalytic (fun X => Extensible T' X u) := by
  let Tu : List (Bool × ℕ) → Prop := fun s =>
    T' s ∧ ∀ (i : ℕ) (hi : i < s.length) (hu : i < u.length), (s[i]'hi).2 = u[i]'hu
  refine ⟨Tu, ?_, ?_⟩
  · intro s a ⟨hs1, hs2⟩
    refine ⟨hT' s a hs1, fun i hi hu => ?_⟩
    have h1 := hs2 i (by rw [List.length_append, List.length_singleton]; omega) hu
    rw [List.getElem_append_left hi] at h1
    exact h1
  · intro X
    constructor
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨w, fun n => ⟨hw2 n, fun i hi hu => ?_⟩⟩
      rw [prefixOf_getElem]
      exact hw1 i hu
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_, fun n => (hw n).1⟩
      intro i hu
      have h1 := (hw u.length).2 i (by rw [prefixOf_length]; exact hu) hu
      rw [prefixOf_getElem] at h1
      exact h1

private noncomputable def leftStep (T' : List (Bool × ℕ) → Prop) (X : ℕ → Bool)
    (u : List ℕ) (hu : Extensible T' X u) :
    { m : ℕ // Extensible T' X (u ++ [m]) ∧ ∀ k < m, ¬ Extensible T' X (u ++ [k]) } :=
  have hex : ∃ m : ℕ, Extensible T' X (u ++ [m]) := by
    rcases hu with ⟨w, hw1, hw2⟩
    refine ⟨w u.length, w, ?_, hw2⟩
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < u.length
    · rw [List.getElem_append_left hlt]
      exact hw1 i hlt
    · have heq : i = u.length := by omega
      rw [List.getElem_append_right (by omega)]
      simp [heq]
  have hmin := nat_exists_min (fun m => Extensible T' X (u ++ [m])) hex
  ⟨Classical.choose hmin, Classical.choose_spec hmin⟩

private noncomputable def leftPrefix (T' : List (Bool × ℕ) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, Extensible T' X []) (X : ℕ → Bool) :
    (n : ℕ) → { u : List ℕ // u.length = n ∧ Extensible T' X u }
  | 0 => ⟨[], rfl, hExt0 X⟩
  | n + 1 =>
      let prev := leftPrefix T' hExt0 X n
      let s := leftStep T' X prev.1 prev.2.2
      ⟨prev.1 ++ [s.1], by rw [List.length_append, List.length_singleton, prev.2.1], s.2.1⟩

private lemma leftPrefix_step_spec (T' : List (Bool × ℕ) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, Extensible T' X []) (X : ℕ → Bool) (n : ℕ) :
    ∃ m₀ : ℕ,
      (leftPrefix T' hExt0 X (n + 1)).1 = (leftPrefix T' hExt0 X n).1 ++ [m₀] ∧
      Extensible T' X ((leftPrefix T' hExt0 X n).1 ++ [m₀]) ∧
      ∀ m < m₀, ¬ Extensible T' X ((leftPrefix T' hExt0 X n).1 ++ [m]) := by
  let prev := leftPrefix T' hExt0 X n
  let s := leftStep T' X prev.1 prev.2.2
  exact ⟨s.1, rfl, s.2.1, s.2.2⟩

private noncomputable def leftBranch (T' : List (Bool × ℕ) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, Extensible T' X []) (X : ℕ → Bool) (n : ℕ) : ℕ :=
  ((leftPrefix T' hExt0 X (n + 1)).1)[n]'(by rw [(leftPrefix T' hExt0 X (n + 1)).2.1]; omega)

private lemma prefixOf_leftBranch (T' : List (Bool × ℕ) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, Extensible T' X []) (X : ℕ → Bool) :
    ∀ n : ℕ, prefixOf (leftBranch T' hExt0 X) n = (leftPrefix T' hExt0 X n).1
  | 0 => rfl
  | n + 1 => by
      dsimp only [prefixOf]
      rw [prefixOf_leftBranch T' hExt0 X n]
      rcases leftPrefix_step_spec T' hExt0 X n with ⟨m₀, hstep, _, _⟩
      have hval : leftBranch T' hExt0 X n = m₀ := by
        unfold leftBranch
        have hlen : (leftPrefix T' hExt0 X n).1.length = n := (leftPrefix T' hExt0 X n).2.1
        have hg : ((leftPrefix T' hExt0 X (n + 1)).1)[n]'(by
            rw [(leftPrefix T' hExt0 X (n + 1)).2.1]; omega) =
          ((leftPrefix T' hExt0 X n).1 ++ [m₀])[n]'(by
            rw [List.length_append, List.length_singleton, hlen]; omega) := by
          simp [hstep]
        rw [hg, List.getElem_append_right (by rw [hlen])]
        simp [hlen]
      rw [hval, hstep]

private lemma leftBranch_in_tree (T' : List (Bool × ℕ) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, Extensible T' X []) (X : ℕ → Bool) (n : ℕ) :
    T' (prefixOf (fun i => (X i, leftBranch T' hExt0 X i)) n) := by
  rcases (leftPrefix T' hExt0 X n).2.2 with ⟨w, hw1, hw2⟩
  have heq : prefixOf (fun i => (X i, leftBranch T' hExt0 X i)) n =
      prefixOf (fun i => (X i, w i)) n := by
    apply List.ext_getElem
    · rw [prefixOf_length, prefixOf_length]
    · intro i h1 h2
      rw [prefixOf_getElem, prefixOf_getElem]
      have hlt : i < n := by rw [prefixOf_length] at h1; exact h1
      have hlen : (leftPrefix T' hExt0 X n).1.length = n := (leftPrefix T' hExt0 X n).2.1
      have hwi := hw1 i (by rw [hlen]; exact hlt)
      have hlb : leftBranch T' hExt0 X i = ((leftPrefix T' hExt0 X n).1)[i]'(by rw [hlen]; exact hlt) := by
        have hpr := prefixOf_leftBranch T' hExt0 X n
        have hg := prefixOf_getElem (leftBranch T' hExt0 X) n i (by rw [prefixOf_length]; exact hlt)
        simpa [hpr] using hg.symm
      rw [hlb, hwi]
  rw [heq]
  exact hw2 n

private lemma leftPrefix_eq_iff (T' : List (Bool × ℕ) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, Extensible T' X []) (X : ℕ → Bool) :
    ∀ u : List ℕ,
      (leftPrefix T' hExt0 X u.length).1 = u ↔
        Extensible T' X u ∧
        ∀ (i : ℕ) (hi : i < u.length) (m : ℕ),
          m < u[i]'hi → ¬ Extensible T' X (u.take i ++ [m]) := by
  intro u
  refine list_reverse_ind (P := fun u =>
      (leftPrefix T' hExt0 X u.length).1 = u ↔
        Extensible T' X u ∧
        ∀ (i : ℕ) (hi : i < u.length) (m : ℕ),
          m < u[i]'hi → ¬ Extensible T' X (u.take i ++ [m])) ?_ ?_ u
  · constructor
    · intro _
      exact ⟨hExt0 X, fun _ hi => by cases hi⟩
    · intro _
      rfl
  · intro v a ih
    have hlen : (v ++ [a]).length = v.length + 1 := by
      rw [List.length_append, List.length_singleton]
    have hpref_len : (leftPrefix T' hExt0 X (v ++ [a]).length).1 =
        (leftPrefix T' hExt0 X (v.length + 1)).1 := by rw [hlen]
    rw [hpref_len]
    rcases leftPrefix_step_spec T' hExt0 X v.length with ⟨m₀, hstep, hm₀_ext, hm₀_min⟩
    rw [hstep]
    constructor
    · intro hEq
      have h1 : (leftPrefix T' hExt0 X v.length).1 = v ∧ m₀ = a := by
        have hpair := List.append_inj hEq (by rw [(leftPrefix T' hExt0 X v.length).2.1])
        exact ⟨hpair.1, by simpa using hpair.2⟩
      rcases h1 with ⟨hv, hma⟩
      subst hma
      rw [hv] at hm₀_ext hm₀_min
      have ihv := ih.mp hv
      refine ⟨hm₀_ext, fun i hi m hm => ?_⟩
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < v.length
      · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        rw [List.getElem_append_left hlt] at hm
        exact ihv.2 i hlt m hm
      · have heq : i = v.length := by omega
        subst heq
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        rw [List.getElem_append_right (Nat.le_refl _)] at hm
        simp at hm
        exact hm₀_min m hm
    · rintro ⟨hext_va, hmin_va⟩
      have hext_v : Extensible T' X v := by
        rcases hext_va with ⟨w, hw1, hw2⟩
        refine ⟨w, fun i hi => ?_, hw2⟩
        have h1 := hw1 i (by rw [List.length_append, List.length_singleton]; omega)
        rw [List.getElem_append_left hi] at h1
        exact h1
      have hv : (leftPrefix T' hExt0 X v.length).1 = v := by
        apply ih.mpr
        refine ⟨hext_v, fun i hi m hm => ?_⟩
        have h1 := hmin_va i (by rw [List.length_append, List.length_singleton]; omega) m
          (by rw [List.getElem_append_left hi]; exact hm)
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at h1
        exact h1
      rw [hv] at hm₀_ext hm₀_min ⊢
      have hma : m₀ = a := by
        by_cases hlt : m₀ < a
        · exfalso
          have h1 := hmin_va v.length (by rw [List.length_append, List.length_singleton]; omega) m₀
            (by rw [List.getElem_append_right (Nat.le_refl _)]; simp; exact hlt)
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at h1
          exact h1 hm₀_ext
        · by_cases hgt : a < m₀
          · exact absurd hext_va (hm₀_min a hgt)
          · omega
      rw [hma]

private lemma leftPrefix_eq_isSigma11 (T' : List (Bool × ℕ) → Prop) (hT' : IsTree T')
    (hExt0 : ∀ X : ℕ → Bool, Extensible T' X []) (u : List ℕ) :
    IsSigma11Measurable (fun X => (leftPrefix T' hExt0 X u.length).1 = u) := by
  apply isSigma11_congr (fun X => (leftPrefix_eq_iff T' hExt0 X u).symm)
  apply isSigma11_and
  · exact IsSigma11Measurable.analytic (extensible_isAnalytic T' hT' u)
  · have haux :
        ∀ (k : ℕ) (hk : k ≤ u.length),
          IsSigma11Measurable (fun X =>
            ∀ (i : ℕ) (hi : i < k) (m : ℕ),
              m < u[i]'(Nat.lt_of_lt_of_le hi hk) → ¬ Extensible T' X (u.take i ++ [m])) := by
      intro k
      induction k with
      | zero =>
          intro _
          apply isSigma11_congr (S := fun _ => True)
          · intro _; constructor
            · intro _ _ hi; omega
            · intro _; trivial
          · exact isSigma11_const_true
      | succ k ih =>
          intro hk
          have hprev := ih (Nat.le_of_succ_le hk)
          have hcur : IsSigma11Measurable (fun X =>
              ∀ m < u[k]'(by omega), ¬ Extensible T' X (u.take k ++ [m])) :=
            isSigma11_finInter (u[k]'(by omega)) (fun m _ =>
              IsSigma11Measurable.compl (IsSigma11Measurable.analytic
                (extensible_isAnalytic T' hT' (u.take k ++ [m]))))
          apply isSigma11_congr _ (isSigma11_and hprev hcur)
          intro X
          constructor
          · rintro ⟨hp, hc⟩ i hi m hm
            by_cases hlt : i < k
            · exact hp i hlt m hm
            · have heq : i = k := by omega
              subst heq
              exact hc m hm
          · intro h
            exact ⟨fun i hi m hm => h i (Nat.lt_succ_of_lt hi) m hm,
                   fun m hm => h k (Nat.lt_succ_self k) m hm⟩
    exact haux u.length (Nat.le_refl _)

private lemma part3_jankov_von_neumann
    (R : (ℕ → Bool) → (ℕ → Bool) → Prop)
    (hR : IsAnalytic2 R)
    (hTot : ∀ X : ℕ → Bool, ∃ Y : ℕ → Bool, R X Y) :
    ∃ Z : (ℕ → Bool) → (ℕ → Bool),
      (∀ X : ℕ → Bool, R X (Z X)) ∧
      (∀ B : (ℕ → Bool) → Prop, IsBorel B → IsSigma11Measurable (fun X => B (Z X))) := by
  rcases hR with ⟨T, hT, hEq⟩
  let T' : List (Bool × ℕ) → Prop := fun s =>
    T (s.map (fun p => (p.1, decodeY p.2, decodeA p.2)))
  have hT' : IsTree T' := by
    intro s a h
    dsimp only [T'] at h ⊢
    rw [List.map_append] at h
    exact hT _ _ h
  have hExt0 : ∀ X : ℕ → Bool, Extensible T' X [] := by
    intro X
    rcases hTot X with ⟨Y, hXY⟩
    rcases (hEq X Y).mp hXY with ⟨α, hα⟩
    refine ⟨fun i => encodeYA (Y i) (α i), (fun _ hi => by cases hi), fun n => ?_⟩
    dsimp only [T']
    have hmap : (prefixOf (fun i => (X i, encodeYA (Y i) (α i))) n).map
        (fun p => (p.1, decodeY p.2, decodeA p.2)) =
        prefixOf (fun i => (X i, Y i, α i)) n := by
      induction n with
      | zero => rfl
      | succ m ih =>
          dsimp only [prefixOf]
          rw [List.map_append, ih]
          simp [decodeY_encodeYA, decodeA_encodeYA]
    rw [hmap]
    exact hα n
  let Z : (ℕ → Bool) → (ℕ → Bool) := fun X i => decodeY (leftBranch T' hExt0 X i)
  refine ⟨Z, ?_, ?_⟩
  · intro X
    refine (hEq X (Z X)).mpr ⟨fun i => decodeA (leftBranch T' hExt0 X i), fun n => ?_⟩
    have hmap : (prefixOf (fun i => (X i, leftBranch T' hExt0 X i)) n).map
        (fun p => (p.1, decodeY p.2, decodeA p.2)) =
        prefixOf (fun i => (X i, Z X i, decodeA (leftBranch T' hExt0 X i))) n := by
      induction n with
      | zero => rfl
      | succ m ih =>
          dsimp only [prefixOf]
          rw [List.map_append, ih]
          rfl
    have h1 := leftBranch_in_tree T' hExt0 X n
    dsimp only [T'] at h1
    rw [hmap] at h1
    exact h1
  · intro B hB
    induction hB with
    | cyl n b =>
        have hcyl : IsSigma11Measurable (fun X =>
            ∃ u : List ℕ,
              (∃ hlen : u.length = n + 1, decodeY (u[n]'(by omega)) = b) ∧
              (leftPrefix T' hExt0 X u.length).1 = u) := by
          apply isSigma11_listUnion
          intro u
          by_cases hcond : ∃ hlen : u.length = n + 1, decodeY (u[n]'(by omega)) = b
          · apply isSigma11_congr (fun X => ⟨fun h => ⟨hcond, h⟩, fun h => h.2⟩)
            exact leftPrefix_eq_isSigma11 T' hT' hExt0 u
          · apply isSigma11_congr (fun _ => ⟨False.elim, fun h => hcond h.1⟩)
            exact isSigma11_const_false
        apply isSigma11_congr _ hcyl
        intro X
        constructor
        · rintro ⟨u, ⟨hlen, hdec⟩, hpref⟩
          dsimp only [Z, leftBranch]
          have hpref' : (leftPrefix T' hExt0 X (n + 1)).1 = u := by
            rw [← hlen]
            exact hpref
          have hget : ((leftPrefix T' hExt0 X (n + 1)).1)[n]'(by
              rw [(leftPrefix T' hExt0 X (n + 1)).2.1]; omega) = u[n]'(by omega) := by
            simp [hpref']
          rw [hget]
          exact hdec
        · intro hZb
          refine ⟨(leftPrefix T' hExt0 X (n + 1)).1, ?_, ?_⟩
          · exact ⟨(leftPrefix T' hExt0 X (n + 1)).2.1, hZb⟩
          · rw [(leftPrefix T' hExt0 X (n + 1)).2.1]
    | compl _ ih => exact IsSigma11Measurable.compl ih
    | iUnion _ ih => exact IsSigma11Measurable.iUnion ih

private lemma part4_arith_uniformization
    (φ : ArithFormula) (env : ℕ → ℕ)
    (hTot : ∀ X : ℕ → Bool, ∃ Y : ℕ → Bool, φ.eval X Y env) :
    ∃ Z : (ℕ → Bool) → (ℕ → Bool),
      (∀ X : ℕ → Bool, φ.eval X (Z X) env) ∧
      (∀ B : (ℕ → Bool) → Prop, IsBorel B → IsSigma11Measurable (fun X => B (Z X))) :=
  part3_jankov_von_neumann (fun X Y => φ.eval X Y env)
    (part2_borel_analytic _ (part1_arith_borel φ env)) hTot

end Part3JankovVonNeumann

section Part5ClosedBorelUniformization

private def ExtB (T : List (Bool × Bool) → Prop) (X : ℕ → Bool) (u : List Bool) : Prop :=
  ∃ Y : ℕ → Bool, (∀ (i : ℕ) (hi : i < u.length), Y i = u[i]'hi) ∧
    ∀ k : ℕ, T (prefixOf (fun i => (X i, Y i)) k)

private def FinExtB (T : List (Bool × Bool) → Prop) (X : ℕ → Bool) (u : List Bool) (m : ℕ) : Prop :=
  ∃ v : List Bool, ∃ hlen : v.length = u.length + m,
    (∀ (i : ℕ) (hi : i < u.length), v[i]'(by omega) = u[i]'hi) ∧
    T (List.zip (prefixOf X (u.length + m)) v)

private lemma finExtB_branch (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (X : ℕ → Bool) (w : List Bool) (hInf : ∀ m : ℕ, FinExtB T X w m) :
    (∀ m : ℕ, FinExtB T X (w ++ [false]) m) ∨ (∀ m : ℕ, FinExtB T X (w ++ [true]) m) := by
  by_contra hboth
  have hF : ∃ m₁, ¬ FinExtB T X (w ++ [false]) m₁ := by
    by_contra hall
    apply hboth; left; intro m; by_contra h; exact hall ⟨m, h⟩
  have hTr : ∃ m₂, ¬ FinExtB T X (w ++ [true]) m₂ := by
    by_contra hall
    apply hboth; right; intro m; by_contra h; exact hall ⟨m, h⟩
  rcases hF with ⟨m₁, hm₁⟩
  rcases hTr with ⟨m₂, hm₂⟩
  let M := max m₁ m₂ + 1
  rcases hInf M with ⟨v, hvlen, hvw, hvT⟩
  have hwn : w.length < v.length := by omega
  cases hbit : v[w.length]'hwn with
  | false =>
      apply hm₁
      refine ⟨v.take (w.length + 1 + m₁), ?_, ?_, ?_⟩
      · rw [List.length_take, List.length_append, List.length_singleton]
        omega
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rw [List.getElem_take]
        by_cases hlt : i < w.length
        · rw [List.getElem_append_left hlt]
          exact hvw i hlt
        · have heq : i = w.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simpa using hbit
      · have hle : w.length + 1 + m₁ ≤ (List.zip (prefixOf X (w.length + M)) v).length := by
          rw [List.length_zip, prefixOf_length, hvlen]
          omega
        have htake := isTree_take hT _ (w.length + 1 + m₁) hle hvT
        have hzip : (List.zip (prefixOf X (w.length + M)) v).take (w.length + 1 + m₁) =
            List.zip (prefixOf X ((w ++ [false]).length + m₁)) (v.take (w.length + 1 + m₁)) := by
          rw [list_take_zip]
          congr 1
          apply List.ext_getElem
          · rw [List.length_take, prefixOf_length, prefixOf_length,
                List.length_append, List.length_singleton]
            omega
          · intro i h1 h2
            rw [List.getElem_take, prefixOf_getElem, prefixOf_getElem]
        rw [hzip] at htake
        exact htake
  | true =>
      apply hm₂
      refine ⟨v.take (w.length + 1 + m₂), ?_, ?_, ?_⟩
      · rw [List.length_take, List.length_append, List.length_singleton]
        omega
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rw [List.getElem_take]
        by_cases hlt : i < w.length
        · rw [List.getElem_append_left hlt]
          exact hvw i hlt
        · have heq : i = w.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simpa using hbit
      · have hle : w.length + 1 + m₂ ≤ (List.zip (prefixOf X (w.length + M)) v).length := by
          rw [List.length_zip, prefixOf_length, hvlen]
          omega
        have htake := isTree_take hT _ (w.length + 1 + m₂) hle hvT
        have hzip : (List.zip (prefixOf X (w.length + M)) v).take (w.length + 1 + m₂) =
            List.zip (prefixOf X ((w ++ [true]).length + m₂)) (v.take (w.length + 1 + m₂)) := by
          rw [list_take_zip]
          congr 1
          apply List.ext_getElem
          · rw [List.length_take, prefixOf_length, prefixOf_length,
                List.length_append, List.length_singleton]
            omega
          · intro i h1 h2
            rw [List.getElem_take, prefixOf_getElem, prefixOf_getElem]
        rw [hzip] at htake
        exact htake

private noncomputable def konigChain (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (X : ℕ → Bool) (u : List Bool) (hInf : ∀ m : ℕ, FinExtB T X u m) :
    (k : ℕ) → { w : List Bool // w.length = u.length + k ∧ ∀ m : ℕ, FinExtB T X w m }
  | 0 => ⟨u, rfl, hInf⟩
  | k + 1 =>
      let prev := konigChain T hT X u hInf k
      letI : Decidable (∀ m : ℕ, FinExtB T X (prev.1 ++ [false]) m) := Classical.dec _
      if hF : ∀ m : ℕ, FinExtB T X (prev.1 ++ [false]) m then
        ⟨prev.1 ++ [false], by rw [List.length_append, List.length_singleton, prev.2.1]; omega, hF⟩
      else
        ⟨prev.1 ++ [true], by rw [List.length_append, List.length_singleton, prev.2.1]; omega,
          (finExtB_branch T hT X prev.1 prev.2.2).resolve_left hF⟩

private lemma konigChain_step (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (X : ℕ → Bool) (u : List Bool) (hInf : ∀ m : ℕ, FinExtB T X u m) (k : ℕ) :
    ∃ b : Bool, (konigChain T hT X u hInf (k + 1)).1 = (konigChain T hT X u hInf k).1 ++ [b] := by
  classical
  dsimp only [konigChain]
  split_ifs
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private lemma konigChain_getElem_le (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (X : ℕ → Bool) (u : List Bool) (hInf : ∀ m : ℕ, FinExtB T X u m) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      ∀ (i : ℕ) (h1 : i < (konigChain T hT X u hInf k₁).1.length)
        (h2 : i < (konigChain T hT X u hInf k₂).1.length),
      (konigChain T hT X u hInf k₂).1[i]'h2 = (konigChain T hT X u hInf k₁).1[i]'h1 := by
  intro k₁ k₂ hle
  induction k₂ with
  | zero =>
      have hk : k₁ = 0 := by omega
      subst hk
      intro _ _ _; rfl
  | succ k ih =>
      by_cases heq : k₁ = k + 1
      · subst heq; intro _ _ _; rfl
      · have hle' : k₁ ≤ k := by omega
        intro i h1 h2
        rcases konigChain_step T hT X u hInf k with ⟨b, hstep⟩
        have hklen : i < (konigChain T hT X u hInf k).1.length := by
          rw [(konigChain T hT X u hInf k).2.1]
          rw [(konigChain T hT X u hInf k₁).2.1] at h1
          omega
        have hg : (konigChain T hT X u hInf (k + 1)).1[i]'h2 =
            ((konigChain T hT X u hInf k).1 ++ [b])[i]'(by
              rw [List.length_append, List.length_singleton]; omega) := by
          simp [hstep]
        rw [hg, List.getElem_append_left hklen]
        exact ih hle' i h1 hklen

private lemma extB_iff_finExtB (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (X : ℕ → Bool) (u : List Bool) :
    ExtB T X u ↔ ∀ m : ℕ, FinExtB T X u m := by
  constructor
  · rintro ⟨Y, hYu, hYT⟩ m
    refine ⟨prefixOf Y (u.length + m), prefixOf_length Y _, ?_, ?_⟩
    · intro i hi
      rw [prefixOf_getElem]
      exact hYu i hi
    · rw [zip_prefixOf]
      exact hYT (u.length + m)
  · intro hInf
    let Y : ℕ → Bool := fun i =>
      ((konigChain T hT X u hInf (i + 1)).1)[i]'(by
        rw [(konigChain T hT X u hInf (i + 1)).2.1]; omega)
    refine ⟨Y, ?_, ?_⟩
    · intro i hi
      exact konigChain_getElem_le T hT X u hInf (Nat.zero_le (i + 1)) i hi
        (by rw [(konigChain T hT X u hInf (i + 1)).2.1]; omega)
    · intro n
      have h0 := (konigChain T hT X u hInf n).2.2 0
      rcases h0 with ⟨v, hvlen, hvw, hvT⟩
      have hlen_w : (konigChain T hT X u hInf n).1.length = u.length + n :=
        (konigChain T hT X u hInf n).2.1
      have hle : n ≤ (List.zip (prefixOf X ((konigChain T hT X u hInf n).1.length + 0)) v).length := by
        rw [List.length_zip, prefixOf_length, hvlen, hlen_w]
        omega
      have htake := isTree_take hT _ n hle hvT
      have hzip : (List.zip (prefixOf X ((konigChain T hT X u hInf n).1.length + 0)) v).take n =
          prefixOf (fun i => (X i, Y i)) n := by
        rw [list_take_zip, ← zip_prefixOf]
        congr 1
        · apply List.ext_getElem
          · rw [List.length_take, prefixOf_length, prefixOf_length, hlen_w]
            omega
          · intro i h1 h2
            rw [List.getElem_take, prefixOf_getElem, prefixOf_getElem]
        · apply List.ext_getElem
          · rw [List.length_take, hvlen, prefixOf_length, hlen_w]
            omega
          · intro i h1 h2
            rw [List.getElem_take, prefixOf_getElem]
            have hi_lt : i < n := by rw [prefixOf_length] at h2; exact h2
            have hi_w : i < (konigChain T hT X u hInf n).1.length := by rw [hlen_w]; omega
            rw [hvw i hi_w]
            exact konigChain_getElem_le T hT X u hInf (by omega : i + 1 ≤ n) i
              (by rw [(konigChain T hT X u hInf (i + 1)).2.1]; omega) hi_w
      rw [hzip] at htake
      exact htake

private lemma extB_isBorel (T : List (Bool × Bool) → Prop) (hT : IsTree T) (u : List Bool) :
    IsBorel (fun X => ExtB T X u) := by
  apply isBorel_congr (fun X => (extB_iff_finExtB T hT X u).symm)
  apply isBorel_iInter
  intro m
  exact isBorel_of_prefix (u.length + m) (fun sx =>
    ∃ v : List Bool, ∃ hlen : v.length = u.length + m,
      (∀ (i : ℕ) (hi : i < u.length), v[i]'(by omega) = u[i]'hi) ∧
      T (List.zip sx v))

private noncomputable def lexPrefix (T : List (Bool × Bool) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, ExtB T X []) (X : ℕ → Bool) :
    (n : ℕ) → { u : List Bool // u.length = n ∧ ExtB T X u }
  | 0 => ⟨[], rfl, hExt0 X⟩
  | n + 1 =>
      let prev := lexPrefix T hExt0 X n
      letI : Decidable (ExtB T X (prev.1 ++ [false])) := Classical.dec _
      if hF : ExtB T X (prev.1 ++ [false]) then
        ⟨prev.1 ++ [false], by rw [List.length_append, List.length_singleton, prev.2.1], hF⟩
      else
        have hTr : ExtB T X (prev.1 ++ [true]) := by
          rcases prev.2.2 with ⟨Y, hYu, hYT⟩
          cases hYn : Y n with
          | false =>
              exfalso
              apply hF
              refine ⟨Y, ?_, hYT⟩
              intro i hi
              rw [List.length_append, List.length_singleton, prev.2.1] at hi
              by_cases hlt : i < n
              · rw [List.getElem_append_left (by rw [prev.2.1]; exact hlt)]
                exact hYu i (by rw [prev.2.1]; exact hlt)
              · have heq : i = n := by omega
                rw [List.getElem_append_right (by rw [prev.2.1]; omega)]
                simp [prev.2.1, heq, hYn]
          | true =>
              refine ⟨Y, ?_, hYT⟩
              intro i hi
              rw [List.length_append, List.length_singleton, prev.2.1] at hi
              by_cases hlt : i < n
              · rw [List.getElem_append_left (by rw [prev.2.1]; exact hlt)]
                exact hYu i (by rw [prev.2.1]; exact hlt)
              · have heq : i = n := by omega
                rw [List.getElem_append_right (by rw [prev.2.1]; omega)]
                simp [prev.2.1, heq, hYn]
        ⟨prev.1 ++ [true], by rw [List.length_append, List.length_singleton, prev.2.1], hTr⟩

private noncomputable def lexBranch (T : List (Bool × Bool) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, ExtB T X []) (X : ℕ → Bool) (n : ℕ) : Bool :=
  ((lexPrefix T hExt0 X (n + 1)).1)[n]'(by rw [(lexPrefix T hExt0 X (n + 1)).2.1]; omega)

private lemma prefixOf_lexBranch (T : List (Bool × Bool) → Prop)
    (hExt0 : ∀ X : ℕ → Bool, ExtB T X []) (X : ℕ → Bool) :
    ∀ n : ℕ, prefixOf (lexBranch T hExt0 X) n = (lexPrefix T hExt0 X n).1
  | 0 => rfl
  | n + 1 => by
      dsimp only [prefixOf]
      rw [prefixOf_lexBranch T hExt0 X n]
      have hstep : ∃ b : Bool, (lexPrefix T hExt0 X (n + 1)).1 = (lexPrefix T hExt0 X n).1 ++ [b] := by
        classical
        dsimp only [lexPrefix]
        split_ifs
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      rcases hstep with ⟨b, hb⟩
      have hval : lexBranch T hExt0 X n = b := by
        unfold lexBranch
        have hlen : (lexPrefix T hExt0 X n).1.length = n := (lexPrefix T hExt0 X n).2.1
        have hg : ((lexPrefix T hExt0 X (n + 1)).1)[n]'(by
            rw [(lexPrefix T hExt0 X (n + 1)).2.1]; omega) =
          ((lexPrefix T hExt0 X n).1 ++ [b])[n]'(by
            rw [List.length_append, List.length_singleton, hlen]; omega) := by
          simp [hb]
        rw [hg, List.getElem_append_right (by rw [hlen])]
        simp [hlen]
      rw [hval, hb]

private lemma lexPrefix_eq_isBorel (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (hExt0 : ∀ X : ℕ → Bool, ExtB T X []) :
    ∀ u : List Bool, IsBorel (fun X => (lexPrefix T hExt0 X u.length).1 = u) := by
  intro u
  refine list_reverse_ind
    (P := fun u => IsBorel (fun X => (lexPrefix T hExt0 X u.length).1 = u)) ?_ ?_ u
  · exact isBorel_congr (fun _ => ⟨fun _ => rfl, fun _ => trivial⟩) isBorel_const_true
  · intro v b ih
    have hlen : (v ++ [b]).length = v.length + 1 := by
      rw [List.length_append, List.length_singleton]
    cases b with
    | false =>
        have hcomb := isBorel_and ih (extB_isBorel T hT (v ++ [false]))
        apply isBorel_congr _ hcomb
        intro X
        rw [hlen]
        constructor
        · rintro ⟨hv, hF⟩
          classical
          dsimp only [lexPrefix]
          rw [dif_pos (by rw [hv]; exact hF)]
          dsimp only
          rw [hv]
        · intro hEq
          classical
          dsimp only [lexPrefix] at hEq
          split_ifs at hEq with hF
          · have hpair := List.append_inj hEq (by rw [(lexPrefix T hExt0 X v.length).2.1])
            rw [hpair.1] at hF
            exact ⟨hpair.1, hF⟩
          · have hpair := List.append_inj hEq (by rw [(lexPrefix T hExt0 X v.length).2.1])
            simp at hpair
    | true =>
        have hcomb := isBorel_and ih (IsBorel.compl (extB_isBorel T hT (v ++ [false])))
        apply isBorel_congr _ hcomb
        intro X
        rw [hlen]
        constructor
        · rintro ⟨hv, hF⟩
          classical
          dsimp only [lexPrefix]
          rw [dif_neg (by rw [hv]; exact hF)]
          dsimp only
          rw [hv]
        · intro hEq
          classical
          dsimp only [lexPrefix] at hEq
          split_ifs at hEq with hF
          · have hpair := List.append_inj hEq (by rw [(lexPrefix T hExt0 X v.length).2.1])
            simp at hpair
          · have hpair := List.append_inj hEq (by rw [(lexPrefix T hExt0 X v.length).2.1])
            rw [hpair.1] at hF
            exact ⟨hpair.1, hF⟩

private lemma isBorel_allBoolLists (P : List Bool → (ℕ → Bool) → Prop) :
    ∀ n : ℕ, (∀ u : List Bool, u.length = n → IsBorel (P u)) →
      IsBorel (fun X => ∃ u : List Bool, u.length = n ∧ P u X)
  | 0, hP => by
      apply isBorel_congr _ (hP [] rfl)
      intro X
      constructor
      · intro h; exact ⟨[], rfl, h⟩
      · rintro ⟨u, hlen, hu⟩
        cases u with
        | nil => exact hu
        | cons _ _ => simp at hlen
  | n + 1, hP => by
      have hF := isBorel_allBoolLists (fun u X => P (false :: u) X) n
        (fun u hu => hP (false :: u) (by simp [hu]))
      have hT := isBorel_allBoolLists (fun u X => P (true :: u) X) n
        (fun u hu => hP (true :: u) (by simp [hu]))
      apply isBorel_congr _ (isBorel_or hF hT)
      intro X
      constructor
      · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
        · exact ⟨false :: u, by simp [hu], h⟩
        · exact ⟨true :: u, by simp [hu], h⟩
      · rintro ⟨u, hu, h⟩
        cases u with
        | nil => simp at hu
        | cons b tl =>
            cases b with
            | false => left; exact ⟨tl, by simpa using hu, h⟩
            | true => right; exact ⟨tl, by simpa using hu, h⟩

private lemma part5_closed_borel_uniformization
    (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (hTot : ∀ X : ℕ → Bool, ∃ Y : ℕ → Bool, ∀ n : ℕ, T (prefixOf (fun i => (X i, Y i)) n)) :
    ∃ Z : (ℕ → Bool) → (ℕ → Bool),
      (∀ X : ℕ → Bool, ∀ n : ℕ, T (prefixOf (fun i => (X i, Z X i)) n)) ∧
      (∀ B : (ℕ → Bool) → Prop, IsBorel B → IsBorel (fun X => B (Z X))) := by
  have hExt0 : ∀ X : ℕ → Bool, ExtB T X [] := by
    intro X
    rcases hTot X with ⟨Y, hY⟩
    exact ⟨Y, (fun _ hi => by cases hi), hY⟩
  let Z : (ℕ → Bool) → (ℕ → Bool) := lexBranch T hExt0
  refine ⟨Z, ?_, ?_⟩
  · intro X n
    rcases (lexPrefix T hExt0 X n).2.2 with ⟨Y, hYu, hYT⟩
    have heq : prefixOf (fun i => (X i, Z X i)) n = prefixOf (fun i => (X i, Y i)) n := by
      apply List.ext_getElem
      · rw [prefixOf_length, prefixOf_length]
      · intro i h1 h2
        rw [prefixOf_getElem, prefixOf_getElem]
        have hlt : i < n := by rw [prefixOf_length] at h1; exact h1
        have hlen : (lexPrefix T hExt0 X n).1.length = n := (lexPrefix T hExt0 X n).2.1
        have hYi := hYu i (by rw [hlen]; exact hlt)
        have hlb : Z X i = ((lexPrefix T hExt0 X n).1)[i]'(by rw [hlen]; exact hlt) := by
          have hpr := prefixOf_lexBranch T hExt0 X n
          have hg := prefixOf_getElem (lexBranch T hExt0 X) n i (by rw [prefixOf_length]; exact hlt)
          simpa [Z, hpr] using hg.symm
        rw [hlb, hYi]
    rw [heq]
    exact hYT n
  · intro B hB
    induction hB with
    | cyl n b =>
        have hcyl : IsBorel (fun X =>
            ∃ u : List Bool, u.length = n + 1 ∧
              ((∃ hlen : u.length = n + 1, u[n]'(by omega) = b) ∧
                (lexPrefix T hExt0 X u.length).1 = u)) := by
          apply isBorel_allBoolLists
          intro u hu
          by_cases hbit : u[n]'(by omega) = b
          · apply isBorel_congr (fun X => ⟨fun h => ⟨⟨hu, hbit⟩, h⟩, fun h => h.2⟩)
            exact lexPrefix_eq_isBorel T hT hExt0 u
          · apply isBorel_congr (fun _ => ⟨False.elim, fun h => hbit h.1.2⟩)
            exact isBorel_const_false
        apply isBorel_congr _ hcyl
        intro X
        constructor
        · rintro ⟨u, hlen, ⟨_, hbit⟩, hpref⟩
          dsimp only [Z, lexBranch]
          have hpref' : (lexPrefix T hExt0 X (n + 1)).1 = u := by
            rw [← hlen]
            exact hpref
          have hget : ((lexPrefix T hExt0 X (n + 1)).1)[n]'(by
              rw [(lexPrefix T hExt0 X (n + 1)).2.1]; omega) = u[n]'(by omega) := by
            simp [hpref']
          rw [hget]
          exact hbit
        · intro hZb
          refine ⟨(lexPrefix T hExt0 X (n + 1)).1, (lexPrefix T hExt0 X (n + 1)).2.1, ?_, ?_⟩
          · exact ⟨(lexPrefix T hExt0 X (n + 1)).2.1, hZb⟩
          · rw [(lexPrefix T hExt0 X (n + 1)).2.1]
    | compl _ ih => exact IsBorel.compl ih
    | iUnion _ ih => exact IsBorel.iUnion ih

end Part5ClosedBorelUniformization

end OMA.P_mo_475517

theorem OMA.solution : type_of% @OMA.S_mo_475517.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_475517.part1_arith_borel
  · exact OMA.P_mo_475517.part2_borel_analytic
  · exact OMA.P_mo_475517.part3_jankov_von_neumann
  · exact OMA.P_mo_475517.part4_arith_uniformization
  · exact OMA.P_mo_475517.part5_closed_borel_uniformization
