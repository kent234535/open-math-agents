import OMAStatements.S_mo_361038

namespace OMA.S_mo_361038

universe u

/-! ### Section 1: Basic Set and Finite-Set Utilities -/

private theorem set_ext {E : Type u} {X Y : E → Prop} (h : ∀ a : E, X a ↔ Y a) : X = Y := by
  funext a
  exact propext (h a)

private theorem exists_diff_of_extensive_ne {E : Type u} (hLEM : LEM)
    {X Y : E → Prop} (hsub : SubSet X Y) (hne : Y ≠ X) :
    ∃ a : E, Y a ∧ ¬ X a := by
  cases hLEM (∃ a : E, Y a ∧ ¬ X a) with
  | inl h => exact h
  | inr hno =>
    exfalso
    apply hne
    apply set_ext
    intro a
    constructor
    · intro hYa
      cases hLEM (X a) with
      | inl hXa => exact hXa
      | inr hnXa => exact False.elim (hno ⟨a, hYa, hnXa⟩)
    · exact hsub a

private theorem finite_subset_of_list {E : Type u} (hLEM : LEM)
    (X : E → Prop) (L : List E) (hL : ∀ a : E, X a → a ∈ L) :
    IsFiniteSet X := by
  induction L generalizing X with
  | nil =>
    refine ⟨[], fun a => ⟨fun hXa => hL a hXa, fun h => False.elim (List.not_mem_nil h)⟩⟩
  | cons b tl ih =>
    let X' : E → Prop := fun a => X a ∧ a ∈ tl
    obtain ⟨L', hL'⟩ := ih X' (fun a ha => ha.2)
    cases hLEM (X b) with
    | inl hXb =>
      refine ⟨b :: L', fun a => ?_⟩
      constructor
      · intro hXa
        cases List.mem_cons.mp (hL a hXa) with
        | inl hab => rw [hab]; exact List.mem_cons_self
        | inr hatl => exact List.mem_cons_of_mem b ((hL' a).mp ⟨hXa, hatl⟩)
      · intro hmem
        cases List.mem_cons.mp hmem with
        | inl hab => rw [hab]; exact hXb
        | inr haL' => exact ((hL' a).mpr haL').1
    | inr hnXb =>
      refine ⟨L', fun a => ?_⟩
      constructor
      · intro hXa
        cases List.mem_cons.mp (hL a hXa) with
        | inl hab => rw [hab] at hXa; exact False.elim (hnXb hXa)
        | inr hatl => exact (hL' a).mp ⟨hXa, hatl⟩
      · intro haL'
        exact ((hL' a).mpr haL').1

private theorem finite_subset_mono {E : Type u} (hLEM : LEM)
    {X Y : E → Prop} (hsub : SubSet X Y) (hY : IsFiniteSet Y) :
    IsFiniteSet X := by
  obtain ⟨L, hL⟩ := hY
  exact finite_subset_of_list hLEM X L (fun a hXa => (hL a).mp (hsub a hXa))

private theorem finite_union {E : Type u} {X Y : E → Prop}
    (hX : IsFiniteSet X) (hY : IsFiniteSet Y) :
    IsFiniteSet (unionSet X Y) := by
  obtain ⟨L₁, hL₁⟩ := hX
  obtain ⟨L₂, hL₂⟩ := hY
  refine ⟨L₁ ++ L₂, fun a => ?_⟩
  rw [List.mem_append]
  exact ⟨fun h => h.elim (fun hx => Or.inl ((hL₁ a).mp hx)) (fun hy => Or.inr ((hL₂ a).mp hy)),
    fun h => h.elim (fun hx => Or.inl ((hL₁ a).mpr hx)) (fun hy => Or.inr ((hL₂ a).mpr hy))⟩

private def listMax : List Nat → Nat
  | [] => 0
  | n :: tl => max n (listMax tl)

private theorem le_listMax_of_mem {L : List Nat} {n : Nat} (h : n ∈ L) : n ≤ listMax L := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons m tl ih =>
    cases List.mem_cons.mp h with
    | inl hnm => rw [hnm]; exact Nat.le_max_left m (listMax tl)
    | inr htl => exact Nat.le_trans (ih htl) (Nat.le_max_right m (listMax tl))

private theorem not_finite_compl_singleton (a : Nat) :
    ¬ IsFiniteSet (fun n : Nat => n ≠ a) := by
  rintro ⟨L, hL⟩
  let m := max a (listMax L) + 1
  have hne : m ≠ a := by
    intro heq
    have h1 : a ≤ max a (listMax L) := Nat.le_max_left a (listMax L)
    have h2 : max a (listMax L) + 1 ≤ max a (listMax L) := by
      simpa [m, heq] using h1
    exact Nat.not_succ_le_self _ h2
  have hmem : m ∈ L := (hL m).mp hne
  have hle : m ≤ listMax L := le_listMax_of_mem hmem
  have h2 : listMax L ≤ max a (listMax L) := Nat.le_max_right a (listMax L)
  exact Nat.not_succ_le_self _ (Nat.le_trans hle h2)

private theorem not_finite_even :
    ¬ IsFiniteSet (fun n : Nat => n % 2 = 0) := by
  rintro ⟨L, hL⟩
  let m := 2 * (listMax L + 1)
  have heven : m % 2 = 0 := Nat.mul_mod_right 2 (listMax L + 1)
  have hmem : m ∈ L := (hL m).mp heven
  have hle : m ≤ listMax L := le_listMax_of_mem hmem
  have h1 : listMax L + 1 ≤ 2 * (listMax L + 1) := by
    have : 1 * (listMax L + 1) ≤ 2 * (listMax L + 1) :=
      Nat.mul_le_mul_right (listMax L + 1) (Nat.le_succ 1)
    simpa [Nat.one_mul] using this
  exact Nat.not_succ_le_self (listMax L) (Nat.le_trans h1 hle)

/-! ### Section 2: Part 1 — Redundancy of (ii), Monotonicity, Finite Fixation -/

private theorem surj_cech_empty {E : Type u} {φ : (E → Prop) → (E → Prop)}
    (hφ : IsSurjectiveCech φ) : φ emptySet = emptySet := by
  obtain ⟨hext, _, hsurj⟩ := hφ
  obtain ⟨X, hX⟩ := hsurj emptySet
  have hXeq : X = emptySet := by
    apply set_ext
    intro a
    refine ⟨fun hXa => ?_, fun h => False.elim h⟩
    have h1 : φ X a := hext X a hXa
    rw [hX] at h1
    exact h1
  exact (congrArg φ hXeq.symm).trans hX

private theorem surj_cech_mono {E : Type u} {φ : (E → Prop) → (E → Prop)}
    (hφ : IsSurjectiveCech φ) {X Y : E → Prop} (hsub : SubSet X Y) :
    SubSet (φ X) (φ Y) := by
  obtain ⟨_, hadd, _⟩ := hφ
  have hunion : unionSet X Y = Y := by
    apply set_ext
    intro a
    exact ⟨fun h => h.elim (hsub a) id, Or.inr⟩
  intro a ha
  have h1 : unionSet (φ X) (φ Y) a := Or.inl ha
  rw [← hadd X Y, hunion] at h1
  exact h1

private theorem surj_cech_singleton {E : Type u} (hLEM : LEM)
    {φ : (E → Prop) → (E → Prop)} (hφ : IsSurjectiveCech φ) (a : E) :
    φ (fun x => x = a) = (fun x => x = a) := by
  obtain ⟨X, hX⟩ := hφ.2.2 (fun x => x = a)
  have hXsub : ∀ x : E, X x → x = a := by
    intro x hXx
    have h1 : φ X x := hφ.1 X x hXx
    rw [hX] at h1
    exact h1
  have hXa : X a := by
    cases hLEM (X a) with
    | inl h => exact h
    | inr hna =>
      exfalso
      have hXempty : X = emptySet := by
        apply set_ext
        intro x
        refine ⟨fun hXx => ?_, fun h => False.elim h⟩
        rw [hXsub x hXx] at hXx
        exact hna hXx
      rw [hXempty, surj_cech_empty hφ] at hX
      have h1 : emptySet a = (a = a) := congrFun hX a
      have h2 : emptySet a := h1.mpr rfl
      exact h2
  have hXeq : X = (fun x => x = a) := by
    apply set_ext
    intro x
    exact ⟨hXsub x, fun heq => heq ▸ hXa⟩
  exact (congrArg φ hXeq.symm).trans hX

private theorem surj_cech_fix_list {E : Type u} (hLEM : LEM)
    {φ : (E → Prop) → (E → Prop)} (hφ : IsSurjectiveCech φ) (L : List E) :
    φ (fun x => x ∈ L) = (fun x => x ∈ L) := by
  induction L with
  | nil =>
    have heq : (fun x : E => x ∈ ([] : List E)) = emptySet :=
      set_ext (fun _ => ⟨fun h => False.elim (List.not_mem_nil h), False.elim⟩)
    rw [heq, surj_cech_empty hφ]
  | cons a tl ih =>
    have hunion : (fun x : E => x ∈ a :: tl) = unionSet (fun x => x = a) (fun x => x ∈ tl) :=
      set_ext (fun _ => List.mem_cons)
    rw [hunion, hφ.2.1, surj_cech_singleton hLEM hφ a, ih]

private theorem surj_cech_fix_finite {E : Type u} (hLEM : LEM)
    {φ : (E → Prop) → (E → Prop)} (hφ : IsSurjectiveCech φ)
    (F : E → Prop) (hF : IsFiniteSet F) : φ F = F := by
  obtain ⟨L, hL⟩ := hF
  have heq : F = (fun x => x ∈ L) := set_ext hL
  rw [heq, surj_cech_fix_list hLEM hφ L]

private theorem part1_structure :
    LEM → ∀ (E : Type u) (φ : (E → Prop) → (E → Prop)),
      IsSurjectiveCech φ →
      IsCechClosure φ ∧
      (∀ X Y : E → Prop, SubSet X Y → SubSet (φ X) (φ Y)) ∧
      (∀ F : E → Prop, IsFiniteSet F → φ F = F) ∧
      (IsFiniteType E → ¬ IsNontrivial φ) := by
  intro hLEM E φ hφ
  refine ⟨⟨hφ.1, surj_cech_empty hφ, hφ.2.1⟩,
    fun _ _ hsub => surj_cech_mono hφ hsub,
    fun F hF => surj_cech_fix_finite hLEM hφ F hF,
    fun hFin ⟨X, hne⟩ => ?_⟩
  obtain ⟨L, hL⟩ := hFin
  have hXfin : IsFiniteSet X := finite_subset_of_list hLEM X L (fun a _ => hL a)
  exact hne (surj_cech_fix_finite hLEM hφ X hXfin)

/-! ### Section 3: Part 2 — Kuratowski (Idempotence) and Injectivity Obstructions -/

private theorem part2_obstructions :
    LEM → ∀ (E : Type u) (φ : (E → Prop) → (E → Prop)),
      IsSurjectiveCech φ → IsNontrivial φ →
      (¬ ∀ X : E → Prop, φ (φ X) = φ X) ∧
      (¬ Function.Injective φ) := by
  intro hLEM E φ hφ hnt
  constructor
  · intro hidem
    obtain ⟨Y, hYne⟩ := hnt
    obtain ⟨X, hX⟩ := hφ.2.2 Y
    apply hYne
    rw [← hX, hidem X]
  · intro hinj
    obtain ⟨X, hXne⟩ := hnt
    obtain ⟨a, haφ, hna⟩ := exists_diff_of_extensive_ne hLEM (hφ.1 X) hXne
    let X' : E → Prop := unionSet X (fun x => x = a)
    have hφeq : φ X' = φ X := by
      rw [hφ.2.1, surj_cech_singleton hLEM hφ a]
      apply set_ext
      intro x
      constructor
      · rintro (hx | rfl)
        · exact hx
        · exact haφ
      · exact Or.inl
    have hXeq : X' = X := hinj hφeq
    have haX' : X' a := Or.inr rfl
    rw [hXeq] at haX'
    exact hna haX'

/-! ### Section 4: Part 3 — Strict Super-Frechet Filter on Nat -/

private theorem part3_super_frechet_filter :
    LEM → ∀ (φ : (Nat → Prop) → (Nat → Prop)),
      IsSurjectiveCech φ → IsNontrivial φ →
      ∃ F : (Nat → Prop) → Prop,
        IsProperFilter F ∧
        (∀ X : Nat → Prop, IsCofinite X → F X) ∧
        (∃ X : Nat → Prop, F X ∧ ¬ IsCofinite X) := by
  intro hLEM φ hφ hnt
  obtain ⟨A, hAne⟩ := hnt
  obtain ⟨a, haφA, hnaA⟩ := exists_diff_of_extensive_ne hLEM (hφ.1 A) hAne
  let G : (Nat → Prop) → Prop := fun X => ¬ φ (fun n => ¬ X n ∧ n ≠ a) a
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- ¬ G emptySet
    intro hGemp
    apply hGemp
    have hsub : SubSet A (fun n => ¬ emptySet n ∧ n ≠ a) := by
      intro n hn
      exact ⟨fun h => h, fun heq => hnaA (heq ▸ hn)⟩
    exact surj_cech_mono hφ hsub a haφA
  · -- G univSet
    have heq : (fun n : Nat => ¬ univSet n ∧ n ≠ a) = emptySet :=
      set_ext (fun _ => ⟨fun h => h.1 trivial, False.elim⟩)
    simp only [G, heq, surj_cech_empty hφ]
    exact id
  · -- upward closed
    intro X Y hsub hGX hGY
    apply hGX
    have hsub' : SubSet (fun n => ¬ Y n ∧ n ≠ a) (fun n => ¬ X n ∧ n ≠ a) :=
      fun n ⟨hnY, hne⟩ => ⟨fun hX => hnY (hsub n hX), hne⟩
    exact surj_cech_mono hφ hsub' a hGY
  · -- binary intersection
    intro X Y hGX hGY hGXY
    have heq : (fun n : Nat => ¬ interSet X Y n ∧ n ≠ a) =
        unionSet (fun n => ¬ X n ∧ n ≠ a) (fun n => ¬ Y n ∧ n ≠ a) := by
      apply set_ext
      intro n
      constructor
      · rintro ⟨hnXY, hne⟩
        cases hLEM (X n) with
        | inr hnX => exact Or.inl ⟨hnX, hne⟩
        | inl hX => exact Or.inr ⟨fun hY => hnXY ⟨hX, hY⟩, hne⟩
      · rintro (⟨hnX, hne⟩ | ⟨hnY, hne⟩)
        · exact ⟨fun h => hnX h.1, hne⟩
        · exact ⟨fun h => hnY h.2, hne⟩
    simp only [heq, hφ.2.1] at hGXY
    cases hGXY with
    | inl h1 => exact hGX h1
    | inr h2 => exact hGY h2
  · -- contains every cofinite set
    intro X hXcof
    have hfin : IsFiniteSet (fun n : Nat => ¬ X n ∧ n ≠ a) :=
      finite_subset_mono hLEM (fun _ h => h.1) hXcof
    simp only [G, surj_cech_fix_finite hLEM hφ _ hfin]
    exact fun h => h.2 rfl
  · -- strictly extends Frechet: take X = ¬ B where φ B = (· ≠ a)
    obtain ⟨B, hB⟩ := hφ.2.2 (fun n => n ≠ a)
    refine ⟨fun n => ¬ B n, ?_, ?_⟩
    · have heq : (fun n : Nat => ¬ (¬ B n) ∧ n ≠ a) = B := by
        apply set_ext
        intro n
        constructor
        · rintro ⟨hnnB, _⟩
          cases hLEM (B n) with
          | inl h => exact h
          | inr hn => exact False.elim (hnnB hn)
        · intro hBn
          have hne : n ≠ a := by
            have h1 : φ B n := hφ.1 B n hBn
            rw [hB] at h1
            exact h1
          exact ⟨fun hn => hn hBn, hne⟩
      simp only [G, heq, hB]
      exact fun h => h rfl
    · intro hXcof
      have hsubB : SubSet B (fun n => ¬ ¬ B n) := fun _ hBn hnot => hnot hBn
      have hBfin : IsFiniteSet B := finite_subset_mono hLEM hsubB hXcof
      have hBeq : φ B = B := surj_cech_fix_finite hLEM hφ B hBfin
      rw [hB] at hBeq
      rw [← hBeq] at hBfin
      exact not_finite_compl_singleton a hBfin

/-! ### Section 5: Part 4 — Infinite Strictly Descending Preimage Tower under DC0 -/

private theorem part4_descending_tower :
    DependentChoice0 → LEM → ∀ (φ : (Nat → Prop) → (Nat → Prop)),
      IsSurjectiveCech φ →
      ∀ X₀ : Nat → Prop, φ X₀ ≠ X₀ →
        ∃ seq : Nat → (Nat → Prop),
          seq 0 = X₀ ∧
          (∀ n : Nat, φ (seq (n + 1)) = seq n) ∧
          (∀ n : Nat, SubSet (seq (n + 1)) (seq n) ∧ seq (n + 1) ≠ seq n) ∧
          (∀ n : Nat, ¬ IsFiniteSet (seq n)) := by
  intro hDC hLEM φ hφ X₀ hX₀ne
  let NonFixed := { X : Nat → Prop // φ X ≠ X }
  let R : NonFixed → NonFixed → Prop := fun s t => φ t.val = s.val
  have hR : ∀ s : NonFixed, ∃ t : NonFixed, R s t := by
    intro ⟨X, hXne⟩
    obtain ⟨Y, hY⟩ := hφ.2.2 X
    have hYne : φ Y ≠ Y := by
      intro heq
      rw [heq] at hY
      rw [← hY, heq] at hXne
      exact hXne rfl
    exact ⟨⟨Y, hYne⟩, hY⟩
  obtain ⟨g, hg0, hgstep⟩ := hDC NonFixed R hR ⟨X₀, hX₀ne⟩
  let seq : Nat → (Nat → Prop) := fun n => (g n).val
  refine ⟨seq, ?_, fun n => hgstep n, fun n => ?_, fun n hfin => ?_⟩
  · simp only [seq, hg0]
  · refine ⟨fun a ha => ?_, fun heq => ?_⟩
    · have h1 : φ (seq (n + 1)) a := hφ.1 (seq (n + 1)) a ha
      rw [hgstep n] at h1
      exact h1
    · have h1 : φ (seq (n + 1)) = seq (n + 1) := (hgstep n).trans heq.symm
      exact (g (n + 1)).property h1
  · exact (g n).property (surj_cech_fix_finite hLEM hφ (seq n) hfin)

/-! ### Section 6: Part 5 — Choiceless Nontrivial Idempotent Cech Closure without Surjectivity -/

private theorem part5_cofinite_closure :
    LEM → ∃ φ : (Nat → Prop) → (Nat → Prop),
      IsCechClosure φ ∧
      IsNontrivial φ ∧
      (∀ X : Nat → Prop, φ (φ X) = φ X) := by
  intro hLEM
  let φ : (Nat → Prop) → (Nat → Prop) := fun X n => X n ∨ ¬ IsFiniteSet X
  have hfin_empty : IsFiniteSet (emptySet (E := Nat)) :=
    ⟨[], fun _ => ⟨False.elim, fun h => False.elim (List.not_mem_nil h)⟩⟩
  refine ⟨φ, ⟨fun _ _ h => Or.inl h, ?_, ?_⟩, ?_, ?_⟩
  · -- φ emptySet = emptySet
    apply set_ext
    intro n
    exact ⟨fun h => h.elim False.elim (fun hnf => hnf hfin_empty), False.elim⟩
  · -- finite additivity
    intro X Y
    apply set_ext
    intro n
    constructor
    · rintro ((hX | hY) | hnf)
      · exact Or.inl (Or.inl hX)
      · exact Or.inr (Or.inl hY)
      · cases hLEM (IsFiniteSet X) with
        | inr hnfX => exact Or.inl (Or.inr hnfX)
        | inl hfX =>
          cases hLEM (IsFiniteSet Y) with
          | inr hnfY => exact Or.inr (Or.inr hnfY)
          | inl hfY => exact False.elim (hnf (finite_union hfX hfY))
    · rintro ((hX | hnfX) | (hY | hnfY))
      · exact Or.inl (Or.inl hX)
      · exact Or.inr (fun hfin => hnfX (finite_subset_mono hLEM (fun _ => Or.inl) hfin))
      · exact Or.inl (Or.inr hY)
      · exact Or.inr (fun hfin => hnfY (finite_subset_mono hLEM (fun _ => Or.inr) hfin))
  · -- nontrivial (even numbers)
    refine ⟨fun n => n % 2 = 0, fun heq => ?_⟩
    have h1 : φ (fun n => n % 2 = 0) 1 := Or.inr not_finite_even
    rw [heq] at h1
    cases h1
  · -- idempotent
    intro X
    apply set_ext
    intro n
    constructor
    · rintro ((hX | hnfX) | hnfφ)
      · exact Or.inl hX
      · exact Or.inr hnfX
      · cases hLEM (IsFiniteSet X) with
        | inr hnfX => exact Or.inr hnfX
        | inl hfX =>
          exfalso
          apply hnfφ
          have hφX : φ X = X := set_ext (fun _ => ⟨fun h => h.elim id (fun hnf => False.elim (hnf hfX)), Or.inl⟩)
          rw [hφX]
          exact hfX
    · exact Or.inl

/-! ### Main Theorem -/

private theorem main_proof :
    (LEM → ∀ (E : Type u) (φ : (E → Prop) → (E → Prop)),
      IsSurjectiveCech φ →
      IsCechClosure φ ∧
      (∀ X Y : E → Prop, SubSet X Y → SubSet (φ X) (φ Y)) ∧
      (∀ F : E → Prop, IsFiniteSet F → φ F = F) ∧
      (IsFiniteType E → ¬ IsNontrivial φ)) ∧
    (LEM → ∀ (E : Type u) (φ : (E → Prop) → (E → Prop)),
      IsSurjectiveCech φ → IsNontrivial φ →
      (¬ ∀ X : E → Prop, φ (φ X) = φ X) ∧
      (¬ Function.Injective φ)) ∧
    (LEM → ∀ (φ : (Nat → Prop) → (Nat → Prop)),
      IsSurjectiveCech φ → IsNontrivial φ →
      ∃ F : (Nat → Prop) → Prop,
        IsProperFilter F ∧
        (∀ X : Nat → Prop, IsCofinite X → F X) ∧
        (∃ X : Nat → Prop, F X ∧ ¬ IsCofinite X)) ∧
    (DependentChoice0 → LEM → ∀ (φ : (Nat → Prop) → (Nat → Prop)),
      IsSurjectiveCech φ →
      ∀ X₀ : Nat → Prop, φ X₀ ≠ X₀ →
        ∃ seq : Nat → (Nat → Prop),
          seq 0 = X₀ ∧
          (∀ n : Nat, φ (seq (n + 1)) = seq n) ∧
          (∀ n : Nat, SubSet (seq (n + 1)) (seq n) ∧ seq (n + 1) ≠ seq n) ∧
          (∀ n : Nat, ¬ IsFiniteSet (seq n))) ∧
    (LEM → ∃ φ : (Nat → Prop) → (Nat → Prop),
      IsCechClosure φ ∧
      IsNontrivial φ ∧
      (∀ X : Nat → Prop, φ (φ X) = φ X)) :=
  ⟨part1_structure, part2_obstructions, part3_super_frechet_filter,
    part4_descending_tower, part5_cofinite_closure⟩

end OMA.S_mo_361038

theorem OMA.solution : type_of% @OMA.S_mo_361038.main :=
  OMA.S_mo_361038.main_proof
