import OMAStatements.S_mo_384060

/-!
# Proof of mo-384060: Unique Smashing Extensions of t-Structures from Compact Objects
-/

namespace OMA.P_mo_384060

open OMA.S_mo_384060

/-! ### Basic triangulated category lemmas -/

private theorem hom_shift_unshift (T : TriCat) (X Y : T.Obj) :
    T.HomZero (T.shift X) Y ↔ T.HomZero X (T.unshift Y) := by
  have h := T.hom_shift X (T.unshift Y)
  rw [T.shift_unshift] at h
  exact h

private theorem unshift_inj (T : TriCat) {X Y : T.Obj} (h : T.unshift X = T.unshift Y) :
    X = Y := by
  have h1 := congrArg T.shift h
  rw [T.shift_unshift, T.shift_unshift] at h1
  exact h1

/-! ### Part 1: Orthogonality duality, automatic coproduct closure, truncation compatibility -/

private theorem tstruct_U_iff (T : TriCat) (t : TStructure T) (X : T.Obj) :
    t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y) := by
  constructor
  · intro hX Y hY
    exact t.orth X Y hX hY
  · intro horth
    have ⟨A, B, hA, hB, htri⟩ := t.trunc X
    have hXB : T.HomZero X (T.unshift B) := horth B hB
    have hAB : T.HomZero (T.shift A) (T.unshift B) := t.orth (T.shift A) B (t.U_shift A hA) hB
    have hrot := T.tri_rot A X (T.unshift B) htri
    have hBB : T.HomZero (T.unshift B) (T.unshift B) :=
      T.tri_hom_left X (T.unshift B) (T.shift A) (T.unshift B) hrot hXB hAB
    have hAX : A = X := T.tri_eq_of_zero_right A X (T.unshift B) htri hBB
    rw [← hAX]
    exact hA

private theorem tstruct_V_iff (T : TriCat) (t : TStructure T) (Y : T.Obj) :
    t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y := by
  constructor
  · intro hY X hX
    exact (hom_shift_unshift T X Y).mpr (t.orth X Y hX hY)
  · intro horth
    have ⟨A, B, hA, hB, htri⟩ := t.trunc (T.unshift Y)
    have hAY : T.HomZero A (T.unshift Y) := (hom_shift_unshift T A Y).mp (horth A hA)
    have hAB : T.HomZero A (T.unshift (T.unshift B)) :=
      t.orth A (T.unshift B) hA (t.V_unshift B hB)
    have hrot := T.tri_rot_inv A (T.unshift Y) (T.unshift B) htri
    have hAA : T.HomZero A A :=
      T.tri_hom_right (T.unshift (T.unshift B)) A (T.unshift Y) A hrot hAB hAY
    have hYB : T.unshift Y = T.unshift B :=
      T.tri_eq_of_zero_left A (T.unshift Y) (T.unshift B) htri hAA
    rw [unshift_inj T hYB]
    exact hB

private theorem tstruct_U_coprodClosed (T : TriCat) (t : TStructure T) :
    CoprodClosed T t.U := by
  intro I f hf
  rw [tstruct_U_iff]
  intro Y hY
  rw [T.hom_coprod_left]
  intro i
  exact t.orth (f i) Y (hf i) hY

private theorem tstruct_V_ext (T : TriCat) (t : TStructure T) {A B C : T.Obj}
    (htri : T.DistTri A B C) (hA : t.V A) (hC : t.V C) : t.V B := by
  rw [tstruct_V_iff]
  intro X hX
  have h1 := (tstruct_V_iff T t A).mp hA X hX
  have h2 := (tstruct_V_iff T t C).mp hC X hX
  exact T.tri_hom_right A B C (T.shift X) htri h1 h2

private theorem part1 (T : TriCat) (t : TStructure T) :
    (∀ X, t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y)) ∧
    (∀ Y, t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y) ∧
    CoprodClosed T t.U ∧
    (∀ (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀),
      (∀ C, T₀ C → T₀ (T.unshift C)) →
      (Extends t t₀ ↔
        ∀ C, T₀ C → ∀ A B, t₀.U₀ A → t₀.V₀ B →
          T.DistTri A C (T.unshift B) → t.U A ∧ t.V B)) := by
  refine ⟨tstruct_U_iff T t, tstruct_V_iff T t, tstruct_U_coprodClosed T t, ?_⟩
  intro T₀ t₀ hT₀_un
  constructor
  · intro ⟨hU, hV⟩ C _ A B hA hB _
    exact ⟨(hU A (t₀.U₀_sub A hA)).mpr hA, (hV B (t₀.V₀_sub B hB)).mpr hB⟩
  · intro hcompat
    have hU0_to_U : ∀ C, t₀.U₀ C → t.U C := by
      intro C hC
      have ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ C (t₀.U₀_sub C hC)
      have hCB : T.HomZero C (T.unshift B) := t₀.orth₀ C B hC hB
      have hAB : T.HomZero (T.shift A) (T.unshift B) :=
        t₀.orth₀ (T.shift A) B (t₀.U₀_shift A hA) hB
      have hBB : T.HomZero (T.unshift B) (T.unshift B) :=
        T.tri_hom_left C (T.unshift B) (T.shift A) (T.unshift B)
          (T.tri_rot A C (T.unshift B) htri) hCB hAB
      have hAC : A = C := T.tri_eq_of_zero_right A C (T.unshift B) htri hBB
      rw [← hAC]
      exact (hcompat C (t₀.U₀_sub C hC) A B hA hB htri).1
    have hV0_to_V : ∀ C, t₀.V₀ C → t.V C := by
      intro C hC
      have hCu : T₀ (T.unshift C) := hT₀_un C (t₀.V₀_sub C hC)
      have ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ (T.unshift C) hCu
      have hAC : T.HomZero A (T.unshift C) := t₀.orth₀ A C hA hC
      have hAB : T.HomZero A (T.unshift (T.unshift B)) :=
        t₀.orth₀ A (T.unshift B) hA (t₀.V₀_unshift B hB)
      have hAA : T.HomZero A A :=
        T.tri_hom_right (T.unshift (T.unshift B)) A (T.unshift C) A
          (T.tri_rot_inv A (T.unshift C) (T.unshift B) htri) hAB hAC
      have hCB : T.unshift C = T.unshift B :=
        T.tri_eq_of_zero_left A (T.unshift C) (T.unshift B) htri hAA
      rw [unshift_inj T hCB]
      exact (hcompat (T.unshift C) hCu A B hA hB htri).2
    refine ⟨?_, ?_⟩
    · intro C hC
      refine ⟨?_, hU0_to_U C⟩
      intro htC
      have ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ C hC
      have ⟨htA, htB⟩ := hcompat C hC A B hA hB htri
      have hCB : T.HomZero C (T.unshift B) := t.orth C B htC htB
      have hAB : T.HomZero (T.shift A) (T.unshift B) :=
        t.orth (T.shift A) B (t.U_shift A htA) htB
      have hBB : T.HomZero (T.unshift B) (T.unshift B) :=
        T.tri_hom_left C (T.unshift B) (T.shift A) (T.unshift B)
          (T.tri_rot A C (T.unshift B) htri) hCB hAB
      have hAC : A = C := T.tri_eq_of_zero_right A C (T.unshift B) htri hBB
      rw [← hAC]
      exact hA
    · intro C hC
      refine ⟨?_, hV0_to_V C⟩
      intro htC
      have hCu : T₀ (T.unshift C) := hT₀_un C hC
      have ⟨A, B, hA, hB, htri⟩ := t₀.trunc₀ (T.unshift C) hCu
      have ⟨htA, htB⟩ := hcompat (T.unshift C) hCu A B hA hB htri
      have hAC : T.HomZero A (T.unshift C) := t.orth A C htA htC
      have hAB : T.HomZero A (T.unshift (T.unshift B)) :=
        t.orth A (T.unshift B) htA (t.V_unshift B htB)
      have hAA : T.HomZero A A :=
        T.tri_hom_right (T.unshift (T.unshift B)) A (T.unshift C) A
          (T.tri_rot_inv A (T.unshift C) (T.unshift B) htri) hAB hAC
      have hCB : T.unshift C = T.unshift B :=
        T.tri_eq_of_zero_left A (T.unshift C) (T.unshift B) htri hAA
      rw [unshift_inj T hCB]
      exact hB

/-! ### Part 2: Universal sandwich for every smashing extension -/

private theorem sandwich_core {T : TriCat} {T₀ : T.Obj → Prop} (t₀ : SubTStructure T T₀)
    (t : TStructure T) (hsmash : IsSmashing t) (hext : Extends t t₀) :
    (∀ X, Ucg t₀ X → t.U X) ∧
    (∀ X, t.U X → Umax t₀ X) ∧
    (∀ Y, Vmin t₀ Y → t.V Y) ∧
    (∀ Y, t.V Y → Vcg t₀ Y) := by
  have hV_le_Vcg : ∀ Y, t.V Y → Vcg t₀ Y := by
    intro Y hY C hC
    have htC : t.U C := (hext.1 C (t₀.U₀_sub C hC)).mpr hC
    exact (tstruct_V_iff T t Y).mp hY C htC
  have hVmin_le_V : ∀ Y, Vmin t₀ Y → t.V Y := by
    intro Y hY
    induction hY with
    | of_base hC => exact (hext.2 _ (t₀.V₀_sub _ hC)).mpr hC
    | of_unshift _ ih => exact t.V_unshift _ ih
    | of_ext htri _ _ ihA ihC => exact tstruct_V_ext T t htri ihA ihC
    | of_coprod _ ih => exact hsmash _ _ ih
  refine ⟨?_, ?_, hVmin_le_V, hV_le_Vcg⟩
  · intro X hX
    rw [tstruct_U_iff]
    intro Y hY
    exact hX Y (hV_le_Vcg Y hY)
  · intro X hX Y hY
    exact t.orth X Y hX (hVmin_le_V Y hY)

private theorem part2 (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
    (hcomp : ∀ C, T₀ C → IsCompact T C) (hT₀_sh : ∀ C, T₀ C → T₀ (T.shift C)) :
    CoprodClosed T (Vcg t₀) ∧
    (∀ t : TStructure T, IsSmashing t → Extends t t₀ →
      (∀ X, Ucg t₀ X → t.U X) ∧
      (∀ X, t.U X → Umax t₀ X) ∧
      (∀ Y, Vmin t₀ Y → t.V Y) ∧
      (∀ Y, t.V Y → Vcg t₀ Y)) := by
  refine ⟨?_, fun t hs he => sandwich_core t₀ t hs he⟩
  intro I f hf C hC
  have hCsh : IsCompact T (T.shift C) := hcomp (T.shift C) (hT₀_sh C (t₀.U₀_sub C hC))
  rw [hCsh I f]
  intro i
  exact hf i C hC

/-! ### Part 3: Exact necessary and sufficient uniqueness criterion -/

private theorem tstructEq_of_V_eq {T : TriCat} {t₁ t₂ : TStructure T}
    (hV : ∀ Y, t₁.V Y ↔ t₂.V Y) : TStructEq t₁ t₂ := by
  refine ⟨?_, hV⟩
  intro X
  rw [tstruct_U_iff T t₁ X, tstruct_U_iff T t₂ X]
  exact ⟨fun h Y hY => h Y ((hV Y).mpr hY), fun h Y hY => h Y ((hV Y).mp hY)⟩

private theorem part3 (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀) :
    ((∀ Y, Vcg t₀ Y → Vmin t₀ Y) →
      ∀ t₁ t₂ : TStructure T,
        IsSmashing t₁ → Extends t₁ t₀ →
        IsSmashing t₂ → Extends t₂ t₀ →
        TStructEq t₁ t₂) ∧
    (∀ t_cg t_max : TStructure T,
      (∀ Y, t_cg.V Y ↔ Vcg t₀ Y) →
      (∀ Y, t_max.V Y ↔ Vmin t₀ Y) →
      IsSmashing t_cg → Extends t_cg t₀ →
      IsSmashing t_max → Extends t_max t₀ →
      ((∀ t₁ t₂ : TStructure T,
          IsSmashing t₁ → Extends t₁ t₀ →
          IsSmashing t₂ → Extends t₂ t₀ →
          TStructEq t₁ t₂) ↔
       (∀ Y, Vcg t₀ Y ↔ Vmin t₀ Y))) := by
  have hsuff : (∀ Y, Vcg t₀ Y → Vmin t₀ Y) →
      ∀ t₁ t₂ : TStructure T,
        IsSmashing t₁ → Extends t₁ t₀ →
        IsSmashing t₂ → Extends t₂ t₀ →
        TStructEq t₁ t₂ := by
    intro hle t₁ t₂ hs₁ he₁ hs₂ he₂
    have s₁ := sandwich_core t₀ t₁ hs₁ he₁
    have s₂ := sandwich_core t₀ t₂ hs₂ he₂
    apply tstructEq_of_V_eq
    intro Y
    exact ⟨fun h1 => s₂.2.2.1 Y (hle Y (s₁.2.2.2 Y h1)),
           fun h2 => s₁.2.2.1 Y (hle Y (s₂.2.2.2 Y h2))⟩
  refine ⟨hsuff, ?_⟩
  intro t_cg t_max hcg_V hmax_V hcg_s hcg_e hmax_s hmax_e
  constructor
  · intro huniq Y
    have heq := huniq t_cg t_max hcg_s hcg_e hmax_s hmax_e
    rw [← hcg_V Y, ← hmax_V Y]
    exact heq.2 Y
  · intro hiff
    exact hsuff (fun Y hY => (hiff Y).mp hY)

/-! ### Part 4: Positive compactly generated model (`GrCat`) -/

private def grDistTri (A B C : Int → Prop) : Prop :=
  ∀ n : Int,
    (B n → A n ∨ C n) ∧
    (A n → B n ∨ C (n - 1)) ∧
    (C n → B n ∨ A (n + 1))

private def grCat : TriCat where
  Obj := Int → Prop
  zero := fun _ => False
  shift X := fun n => X (n + 1)
  unshift X := fun n => X (n - 1)
  HomZero X Y := ∀ n : Int, ¬(X n ∧ Y n)
  DistTri := grDistTri
  Coprod I f := fun n => ∃ i : I, f i n
  shift_unshift X := by funext n; simp
  unshift_shift X := by funext n; simp
  shift_zero := rfl
  hom_zero_left _ _ h := h.1
  hom_zero_right _ _ h := h.2
  hom_shift X Y := by
    constructor
    · intro h n hn
      have h1 := h (n - 1)
      simp at h1
      exact h1 hn.1 hn.2
    · intro h n hn
      exact h (n + 1) hn
  tri_rot A B C h n := by
    refine ⟨(h n).2.2, ?_, ?_⟩
    · intro hBn
      cases (h n).1 hBn with
      | inl hAn =>
        right; dsimp only
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub]; exact hAn
      | inr hCn => exact Or.inl hCn
    · intro hAn1
      cases (h (n + 1)).2.1 hAn1 with
      | inl hBn1 => exact Or.inr hBn1
      | inr hCn =>
        left
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub] at hCn; exact hCn
  tri_rot_inv A B C h n := by
    refine ⟨?_, ?_, ?_⟩
    · intro hAn
      cases (h n).2.1 hAn with
      | inl hBn => exact Or.inr hBn
      | inr hCn1 => exact Or.inl hCn1
    · intro hCn1
      cases (h (n - 1)).2.2 hCn1 with
      | inl hBn1 =>
        right
        exact hBn1
      | inr hAn =>
        left
        have hadd : n - 1 + 1 = n := by omega
        rw [hadd] at hAn; exact hAn
    · intro hBn
      cases (h n).1 hBn with
      | inl hAn => exact Or.inl hAn
      | inr hCn =>
        right; dsimp only
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub]; exact hCn
  tri_triv_l X n := ⟨fun h => Or.inl h, fun h => Or.inl h, fun h => False.elim h⟩
  tri_triv_r X n := ⟨fun h => Or.inr h, fun h => False.elim h, fun h => Or.inl h⟩
  tri_hom_left A B C W h hAW hCW n hBW := by
    cases (h n).1 hBW.1 with
    | inl hAn => exact hAW n ⟨hAn, hBW.2⟩
    | inr hCn => exact hCW n ⟨hCn, hBW.2⟩
  tri_hom_right A B C W h hWA hWC n hWB := by
    cases (h n).1 hWB.2 with
    | inl hAn => exact hWA n ⟨hWB.1, hAn⟩
    | inr hCn => exact hWC n ⟨hWB.1, hCn⟩
  tri_eq_of_zero_right A B C h hC := by
    funext n
    apply propext
    constructor
    · intro hAn
      cases (h n).2.1 hAn with
      | inl hBn => exact hBn
      | inr hCn1 => exact False.elim (hC (n - 1) ⟨hCn1, hCn1⟩)
    · intro hBn
      cases (h n).1 hBn with
      | inl hAn => exact hAn
      | inr hCn => exact False.elim (hC n ⟨hCn, hCn⟩)
  tri_eq_of_zero_left A B C h hA := by
    funext n
    apply propext
    constructor
    · intro hBn
      cases (h n).1 hBn with
      | inl hAn => exact False.elim (hA n ⟨hAn, hAn⟩)
      | inr hCn => exact hCn
    · intro hCn
      cases (h n).2.2 hCn with
      | inl hBn => exact hBn
      | inr hAn1 => exact False.elim (hA (n + 1) ⟨hAn1, hAn1⟩)
  hom_coprod_left I f W := by
    constructor
    · intro h i n hfn
      exact h n ⟨⟨i, hfn.1⟩, hfn.2⟩
    · intro h n ⟨⟨i, hfi⟩, hWn⟩
      exact h i n ⟨hfi, hWn⟩

private def grCompact (C : Int → Prop) : Prop :=
  ∃ N : Nat, ∀ n : Int, C n → -(N : Int) ≤ n ∧ n ≤ (N : Int)

private def grSingleton (k : Int) : Int → Prop := fun n => n = k

private theorem grSingleton_compact (k : Int) : grCompact (grSingleton k) := by
  refine ⟨k.natAbs, fun n hn => ?_⟩
  rw [hn]
  omega

private def grSubT : SubTStructure grCat grCompact where
  U₀ C := grCompact C ∧ ∀ n : Int, C n → n ≤ 0
  V₀ C := grCompact C ∧ ∀ n : Int, C n → 0 ≤ n
  U₀_sub _ h := h.1
  V₀_sub _ h := h.1
  U₀_shift C h := by
    have ⟨N, hN⟩ := h.1
    refine ⟨⟨N + 1, fun n hn => ?_⟩, fun n hn => ?_⟩
    · have := hN (n + 1) hn; omega
    · have := h.2 (n + 1) hn; omega
  V₀_unshift C h := by
    have ⟨N, hN⟩ := h.1
    refine ⟨⟨N + 1, fun n hn => ?_⟩, fun n hn => ?_⟩
    · have := hN (n - 1) hn; omega
    · have := h.2 (n - 1) hn; omega
  orth₀ C D hC hD n hn := by
    have h1 := hC.2 n hn.1
    have h2 := hD.2 (n - 1) hn.2
    omega
  trunc₀ C hC := by
    have ⟨N, hN⟩ := hC
    let A : Int → Prop := fun n => C n ∧ n ≤ 0
    let B : Int → Prop := fun n => C (n + 1) ∧ 0 ≤ n
    refine ⟨A, B, ?_, ?_, ?_⟩
    · exact ⟨⟨N, fun n hn => hN n hn.1⟩, fun n hn => hn.2⟩
    · refine ⟨⟨N + 1, fun n hn => ?_⟩, fun n hn => hn.2⟩
      have := hN (n + 1) hn.1; omega
    · intro n
      refine ⟨?_, fun h => Or.inl h.1, fun h => ?_⟩
      · intro hCn
        by_cases hle : n ≤ 0
        · exact Or.inl ⟨hCn, hle⟩
        · right
          dsimp only [grCat, B]
          have hsub : n - 1 + 1 = n := by omega
          rw [hsub]
          exact ⟨hCn, by omega⟩
      · left
        dsimp only [grCat, B] at h
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub] at h
        exact h.1

private def grStdT : TStructure grCat where
  U X := ∀ n : Int, X n → n ≤ 0
  V X := ∀ n : Int, X n → 0 ≤ n
  U_shift X h n hn := by have := h (n + 1) hn; omega
  V_unshift X h n hn := by have := h (n - 1) hn; omega
  orth X Y hX hY n hn := by
    have h1 := hX n hn.1
    have h2 := hY (n - 1) hn.2
    omega
  trunc X := by
    let A : Int → Prop := fun n => X n ∧ n ≤ 0
    let B : Int → Prop := fun n => X (n + 1) ∧ 0 ≤ n
    refine ⟨A, B, fun _ h => h.2, fun _ h => h.2, ?_⟩
    intro n
    refine ⟨?_, fun h => Or.inl h.1, fun h => ?_⟩
    · intro hXn
      by_cases hle : n ≤ 0
      · exact Or.inl ⟨hXn, hle⟩
      · right
        dsimp only [grCat, B]
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub]
        exact ⟨hXn, by omega⟩
    · left
      dsimp only [grCat, B] at h
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at h
      exact h.1

private theorem part4 :
    ∃ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀) (t : TStructure T),
      IsCompactlyGenerated T T₀ ∧
      IsSmashing t ∧ Extends t t₀ ∧
      ∀ t' : TStructure T, IsSmashing t' → Extends t' t₀ → TStructEq t' t := by
  refine ⟨grCat, grCompact, grSubT, grStdT, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro C _ I f
      constructor
      · intro h i n hfn; exact h n ⟨hfn.1, ⟨i, hfn.2⟩⟩
      · intro h n ⟨hCn, ⟨i, hfn⟩⟩; exact h i n ⟨hCn, hfn⟩
    · intro Y hY n hYn
      exact hY (grSingleton n) (grSingleton_compact n) n ⟨rfl, hYn.1⟩
  · intro I f hf n ⟨i, hfi⟩
    exact hf i n hfi
  · refine ⟨fun C hC => ⟨fun h => ⟨hC, h⟩, fun h => h.2⟩,
            fun C hC => ⟨fun h => ⟨hC, h⟩, fun h => h.2⟩⟩
  · intro t' hs' he'
    have hVcg_Vmin : ∀ Y, Vcg grSubT Y → Vmin grSubT Y := by
      intro Y hY
      have hnonneg : ∀ n : Int, Y n → 0 ≤ n := by
        intro n hYn
        by_cases hle : 0 ≤ n
        · exact hle
        · exfalso
          have hC : grSubT.U₀ (grSingleton (n + 1)) :=
            ⟨grSingleton_compact (n + 1), fun k hk => by rw [hk]; omega⟩
          have h0 := hY (grSingleton (n + 1)) hC n
          apply h0
          exact ⟨rfl, hYn⟩
      have hcop : Vmin grSubT
          (grCat.Coprod { n : Int // Y n } (fun p => grSingleton p.1)) := by
        apply Vmin.of_coprod
        intro p
        apply Vmin.of_base
        exact ⟨grSingleton_compact p.1, fun k hk => by rw [hk]; exact hnonneg p.1 p.2⟩
      have heq : grCat.Coprod { n : Int // Y n } (fun p => grSingleton p.1) = Y := by
        funext n
        apply propext
        exact ⟨fun ⟨p, hp⟩ => by rw [hp]; exact p.2, fun hYn => ⟨⟨n, hYn⟩, rfl⟩⟩
      rw [← heq]
      exact hcop
    have hs_std : IsSmashing grStdT := fun I f hf n ⟨i, hfi⟩ => hf i n hfi
    have he_std : Extends grStdT grSubT :=
      ⟨fun C hC => ⟨fun h => ⟨hC, h⟩, fun h => h.2⟩,
       fun C hC => ⟨fun h => ⟨hC, h⟩, fun h => h.2⟩⟩
    exact (part3 grCat grCompact grSubT).1 hVcg_Vmin t' grStdT hs' he' hs_std he_std

/-! ### Part 5: Negative compactly generated model (`AsymGrCat`) -/

private def asymCat : TriCat where
  Obj := (Int → Prop) × (Int → Prop)
  zero := (fun _ => False, fun _ => False)
  shift X := (fun n => X.1 (n + 1), fun n => X.2 (n + 1))
  unshift X := (fun n => X.1 (n - 1), fun n => X.2 (n - 1))
  HomZero X Y :=
    ∀ n : Int, ¬(X.1 n ∧ Y.1 n) ∧ ¬(X.1 n ∧ Y.2 n) ∧ ¬(X.2 n ∧ Y.2 n)
  DistTri A B C := grDistTri A.1 B.1 C.1 ∧ grDistTri A.2 B.2 C.2
  Coprod I f := (fun n => ∃ i : I, (f i).1 n, fun n => ∃ i : I, (f i).2 n)
  shift_unshift X := by
    cases X with | mk X1 X2 =>
    congr 1 <;> (funext n; simp)
  unshift_shift X := by
    cases X with | mk X1 X2 =>
    congr 1 <;> (funext n; simp)
  shift_zero := rfl
  hom_zero_left _ _ := ⟨fun h => h.1, fun h => h.1, fun h => h.1⟩
  hom_zero_right _ _ := ⟨fun h => h.2, fun h => h.2, fun h => h.2⟩
  hom_shift X Y := by
    constructor
    · intro h n
      have h1 := h (n - 1)
      simp only [Int.sub_add_cancel] at h1
      exact h1
    · intro h n
      exact h (n + 1)
  tri_rot A B C h := ⟨grCat.tri_rot A.1 B.1 C.1 h.1, grCat.tri_rot A.2 B.2 C.2 h.2⟩
  tri_rot_inv A B C h := ⟨grCat.tri_rot_inv A.1 B.1 C.1 h.1, grCat.tri_rot_inv A.2 B.2 C.2 h.2⟩
  tri_triv_l X := ⟨grCat.tri_triv_l X.1, grCat.tri_triv_l X.2⟩
  tri_triv_r X := ⟨grCat.tri_triv_r X.1, grCat.tri_triv_r X.2⟩
  tri_hom_left A B C W h hAW hCW n := by
    refine ⟨?_, ?_, ?_⟩
    · intro h1; cases (h.1 n).1 h1.1 with
      | inl hA => exact (hAW n).1 ⟨hA, h1.2⟩
      | inr hC => exact (hCW n).1 ⟨hC, h1.2⟩
    · intro h1; cases (h.1 n).1 h1.1 with
      | inl hA => exact (hAW n).2.1 ⟨hA, h1.2⟩
      | inr hC => exact (hCW n).2.1 ⟨hC, h1.2⟩
    · intro h1; cases (h.2 n).1 h1.1 with
      | inl hA => exact (hAW n).2.2 ⟨hA, h1.2⟩
      | inr hC => exact (hCW n).2.2 ⟨hC, h1.2⟩
  tri_hom_right A B C W h hWA hWC n := by
    refine ⟨?_, ?_, ?_⟩
    · intro h1; cases (h.1 n).1 h1.2 with
      | inl hA => exact (hWA n).1 ⟨h1.1, hA⟩
      | inr hC => exact (hWC n).1 ⟨h1.1, hC⟩
    · intro h1; cases (h.2 n).1 h1.2 with
      | inl hA => exact (hWA n).2.1 ⟨h1.1, hA⟩
      | inr hC => exact (hWC n).2.1 ⟨h1.1, hC⟩
    · intro h1; cases (h.2 n).1 h1.2 with
      | inl hA => exact (hWA n).2.2 ⟨h1.1, hA⟩
      | inr hC => exact (hWC n).2.2 ⟨h1.1, hC⟩
  tri_eq_of_zero_right A B C h hC := by
    have h1 := grCat.tri_eq_of_zero_right A.1 B.1 C.1 h.1 (fun n hn => (hC n).1 hn)
    have h2 := grCat.tri_eq_of_zero_right A.2 B.2 C.2 h.2 (fun n hn => (hC n).2.2 hn)
    cases A; cases B; simp only at h1 h2; subst h1; subst h2; rfl
  tri_eq_of_zero_left A B C h hA := by
    have h1 := grCat.tri_eq_of_zero_left A.1 B.1 C.1 h.1 (fun n hn => (hA n).1 hn)
    have h2 := grCat.tri_eq_of_zero_left A.2 B.2 C.2 h.2 (fun n hn => (hA n).2.2 hn)
    cases B; cases C; simp only at h1 h2; subst h1; subst h2; rfl
  hom_coprod_left I f W := by
    constructor
    · intro h i n
      exact ⟨fun h1 => (h n).1 ⟨⟨i, h1.1⟩, h1.2⟩,
             fun h1 => (h n).2.1 ⟨⟨i, h1.1⟩, h1.2⟩,
             fun h1 => (h n).2.2 ⟨⟨i, h1.1⟩, h1.2⟩⟩
    · intro h n
      exact ⟨fun ⟨⟨i, h1⟩, h2⟩ => (h i n).1 ⟨h1, h2⟩,
             fun ⟨⟨i, h1⟩, h2⟩ => (h i n).2.1 ⟨h1, h2⟩,
             fun ⟨⟨i, h1⟩, h2⟩ => (h i n).2.2 ⟨h1, h2⟩⟩

private def asymT0 (X : (Int → Prop) × (Int → Prop)) : Prop :=
  ∀ n : Int, ¬ X.2 n

private def asymSubT : SubTStructure asymCat asymT0 where
  U₀ C := (∀ n, ¬ C.1 n) ∧ (∀ n, ¬ C.2 n)
  V₀ C := ∀ n, ¬ C.2 n
  U₀_sub _ h := h.2
  V₀_sub _ h := h
  U₀_shift C h := ⟨fun n => h.1 (n + 1), fun n => h.2 (n + 1)⟩
  V₀_unshift C h n := h (n - 1)
  orth₀ C _ hC _ n :=
    ⟨fun h => hC.1 n h.1, fun h => hC.1 n h.1, fun h => hC.2 n h.1⟩
  trunc₀ C hC := by
    refine ⟨asymCat.zero, asymCat.shift C, ⟨fun _ h => h, fun _ h => h⟩,
      fun n => hC (n + 1), ?_⟩
    rw [asymCat.unshift_shift]
    exact asymCat.tri_triv_r C

private def asymT1 : TStructure asymCat where
  U X := (∀ n, ¬ X.1 n) ∧ (∀ n, ¬ X.2 n)
  V _ := True
  U_shift X h := ⟨fun n => h.1 (n + 1), fun n => h.2 (n + 1)⟩
  V_unshift _ _ := trivial
  orth X _ hX _ n :=
    ⟨fun h => hX.1 n h.1, fun h => hX.1 n h.1, fun h => hX.2 n h.1⟩
  trunc X := by
    refine ⟨asymCat.zero, asymCat.shift X, ⟨fun _ h => h, fun _ h => h⟩, trivial, ?_⟩
    rw [asymCat.unshift_shift]
    exact asymCat.tri_triv_r X

private def asymT2 : TStructure asymCat where
  U X := ∀ n, ¬ X.1 n
  V X := ∀ n, ¬ X.2 n
  U_shift X h n := h (n + 1)
  V_unshift X h n := h (n - 1)
  orth X Y hX hY n :=
    ⟨fun h => hX n h.1, fun h => hX n h.1, fun h => hY (n - 1) h.2⟩
  trunc X := by
    let A : (Int → Prop) × (Int → Prop) := (fun _ => False, X.2)
    let B : (Int → Prop) × (Int → Prop) := (fun n => X.1 (n + 1), fun _ => False)
    refine ⟨A, B, fun _ h => h, fun _ h => h, ?_⟩
    refine ⟨?_, ?_⟩
    · intro n
      dsimp only [asymCat, A, B]
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub]
      exact ⟨fun h => Or.inr h, fun h => False.elim h, fun h => Or.inl h⟩
    · intro n
      dsimp only [asymCat, A, B]
      exact ⟨fun h => Or.inl h, fun h => Or.inl h, fun h => False.elim h⟩

private theorem part5 :
    ∃ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
      (t₁ t₂ : TStructure T),
      IsCompactlyGenerated T T₀ ∧
      IsSmashing t₁ ∧ Extends t₁ t₀ ∧
      IsSmashing t₂ ∧ Extends t₂ t₀ ∧
      ¬ TStructEq t₁ t₂ := by
  refine ⟨asymCat, asymT0, asymSubT, asymT1, asymT2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro C _ I f
      constructor
      · intro h i n
        exact ⟨fun h1 => (h n).1 ⟨h1.1, ⟨i, h1.2⟩⟩,
               fun h1 => (h n).2.1 ⟨h1.1, ⟨i, h1.2⟩⟩,
               fun h1 => (h n).2.2 ⟨h1.1, ⟨i, h1.2⟩⟩⟩
      · intro h n
        exact ⟨fun ⟨h1, ⟨i, h2⟩⟩ => (h i n).1 ⟨h1, h2⟩,
               fun ⟨h1, ⟨i, h2⟩⟩ => (h i n).2.1 ⟨h1, h2⟩,
               fun ⟨h1, ⟨i, h2⟩⟩ => (h i n).2.2 ⟨h1, h2⟩⟩
    · intro Y hY n
      have h0 := hY (grSingleton n, fun _ => False) (fun _ h => h) n
      exact ⟨fun h => h0.1 ⟨rfl, h.1⟩, fun h => h0.1 ⟨rfl, h.1⟩, fun h => h0.2.1 ⟨rfl, h.1⟩⟩
  · intro _ _ _; trivial
  · exact ⟨fun _ _ => Iff.rfl, fun C hC => ⟨fun _ => hC, fun _ => trivial⟩⟩
  · intro I f hf n ⟨i, hfi⟩; exact hf i n hfi
  · exact ⟨fun C hC => ⟨fun h => ⟨h, hC⟩, fun h => h.1⟩, fun _ _ => Iff.rfl⟩
  · intro heq
    let X₀ : (Int → Prop) × (Int → Prop) := (fun _ => False, grSingleton 0)
    have h2 : asymT2.U X₀ := fun _ h => h
    have h1 : asymT1.U X₀ := (heq.1 X₀).mpr h2
    exact h1.2 0 rfl

theorem main_proof : type_of% @OMA.S_mo_384060.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P_mo_384060

theorem OMA.solution : type_of% @OMA.S_mo_384060.main :=
  OMA.P_mo_384060.main_proof
