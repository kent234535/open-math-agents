import OMAStatements.S_mo_466770

open OMA.S_mo_466770

namespace OMA.P_mo_466770

/-! ### §1. Boolean Algebra Closure Helpers -/

private theorem mem_true {X : Type 0} (B : BoolAlgSet X) : B.mem (fun _ => True) := by
  have h : (fun _ : X => True) = (fun _ : X => ¬ False) := by
    funext _
    exact propext ⟨fun _ h => h, fun _ => trivial⟩
  rw [h]
  exact B.mem_compl _ B.mem_false

private theorem mem_union {X : Type 0} (B : BoolAlgSet X) {A C : X → Prop}
    (hA : B.mem A) (hC : B.mem C) : B.mem (fun x => A x ∨ C x) := by
  have h : (fun x : X => A x ∨ C x) = (fun x : X => ¬ (¬ A x ∧ ¬ C x)) := by
    funext x
    apply propext
    constructor
    · intro hor ⟨hna, hnc⟩
      cases hor with
      | inl ha => exact hna ha
      | inr hc => exact hnc hc
    · intro hnn
      cases Classical.em (A x) with
      | inl ha => exact Or.inl ha
      | inr hna =>
        cases Classical.em (C x) with
        | inl hc => exact Or.inr hc
        | inr hnc => exact False.elim (hnn ⟨hna, hnc⟩)
  rw [h]
  exact B.mem_compl _ (B.mem_inter _ _ (B.mem_compl _ hA) (B.mem_compl _ hC))

private theorem mem_listInter {X : Type 0} (B : BoolAlgSet X) :
    ∀ (L : List (X → Prop)), (∀ A, A ∈ L → B.mem A) →
      B.mem (fun x => ∀ A, A ∈ L → A x)
  | [], _ => by
      have h : (fun x : X => ∀ A : X → Prop, A ∈ ([] : List (X → Prop)) → A x) =
          (fun _ : X => True) := by
        funext _
        exact propext ⟨fun _ => trivial, fun _ _ h => nomatch h⟩
      rw [h]
      exact mem_true B
  | A :: L, hL => by
      have hA : B.mem A := hL A (List.Mem.head L)
      have hRest : B.mem (fun x => ∀ E, E ∈ L → E x) :=
        mem_listInter B L (fun E hE => hL E (List.Mem.tail A hE))
      have h : (fun x : X => ∀ E, E ∈ A :: L → E x) =
          (fun x : X => A x ∧ ∀ E, E ∈ L → E x) := by
        funext x
        apply propext
        constructor
        · intro hall
          exact ⟨hall A (List.Mem.head L), fun E hE => hall E (List.Mem.tail A hE)⟩
        · intro ⟨ha, hrest⟩ E hE
          cases hE with
          | head => exact ha
          | tail _ htail => exact hrest E htail
      rw [h]
      exact B.mem_inter _ _ hA hRest

private theorem mem_listUnion {X : Type 0} (B : BoolAlgSet X) :
    ∀ (L : List (X → Prop)), (∀ A, A ∈ L → B.mem A) →
      B.mem (fun x => ∃ A, A ∈ L ∧ A x)
  | [], _ => by
      have h : (fun x : X => ∃ A : X → Prop, A ∈ ([] : List (X → Prop)) ∧ A x) =
          (fun _ : X => False) := by
        funext _
        exact propext ⟨(fun h => by rcases h with ⟨_, hm, _⟩; cases hm), (fun h => False.elim h)⟩
      rw [h]
      exact B.mem_false
  | A :: L, hL => by
      have hA : B.mem A := hL A (List.Mem.head L)
      have hRest : B.mem (fun x => ∃ E, E ∈ L ∧ E x) :=
        mem_listUnion B L (fun E hE => hL E (List.Mem.tail A hE))
      have h : (fun x : X => ∃ E, E ∈ A :: L ∧ E x) =
          (fun x : X => A x ∨ ∃ E, E ∈ L ∧ E x) := by
        funext x
        apply propext
        constructor
        · intro ⟨E, hE, hEx⟩
          cases hE with
          | head => exact Or.inl hEx
          | tail _ htail => exact Or.inr ⟨E, htail, hEx⟩
        · intro hor
          cases hor with
          | inl ha => exact ⟨A, List.Mem.head L, ha⟩
          | inr hrest => rcases hrest with ⟨E, htail, hEx⟩; exact ⟨E, List.Mem.tail A htail, hEx⟩
      rw [h]
      exact mem_union B hA hRest

/-! ### §2. Part 1: Stone Characterization of Maximal Compact Abstract Logics -/

private def extMem {X : Type 0} (B : BoolAlgSet X) (x₀ : X) (E : X → Prop) : Prop :=
  ∃ A C : X → Prop, B.mem A ∧ B.mem C ∧ E = fun z => (z = x₀ ∧ A z) ∨ (z ≠ x₀ ∧ C z)

private def extBoolAlg {X : Type 0} (B : BoolAlgSet X) (x₀ : X) : BoolAlgSet X where
  mem := extMem B x₀
  mem_false := by
    refine ⟨fun _ => False, fun _ => False, B.mem_false, B.mem_false, ?_⟩
    funext z
    apply propext
    constructor
    · intro h; exact False.elim h
    · intro h; cases h with | inl h1 => exact h1.2 | inr h2 => exact h2.2
  mem_compl := by
    intro E ⟨A, C, hA, hC, hE⟩
    refine ⟨fun z => ¬ A z, fun z => ¬ C z, B.mem_compl A hA, B.mem_compl C hC, ?_⟩
    rw [hE]
    funext z
    apply propext
    constructor
    · intro hnot
      cases Classical.em (z = x₀) with
      | inl heq => exact Or.inl ⟨heq, fun ha => hnot (Or.inl ⟨heq, ha⟩)⟩
      | inr hne => exact Or.inr ⟨hne, fun hc => hnot (Or.inr ⟨hne, hc⟩)⟩
    · intro hor1 hor2
      cases hor1 with
      | inl h1 =>
        cases hor2 with
        | inl h2 => exact h1.2 h2.2
        | inr h2 => exact h2.1 h1.1
      | inr h1 =>
        cases hor2 with
        | inl h2 => exact h1.1 h2.1
        | inr h2 => exact h1.2 h2.2
  mem_inter := by
    intro E₁ E₂ ⟨A₁, C₁, hA₁, hC₁, hE₁⟩ ⟨A₂, C₂, hA₂, hC₂, hE₂⟩
    refine ⟨fun z => A₁ z ∧ A₂ z, fun z => C₁ z ∧ C₂ z,
      B.mem_inter A₁ A₂ hA₁ hA₂, B.mem_inter C₁ C₂ hC₁ hC₂, ?_⟩
    rw [hE₁, hE₂]
    funext z
    apply propext
    constructor
    · intro ⟨h1, h2⟩
      cases h1 with
      | inl ha1 =>
        cases h2 with
        | inl ha2 => exact Or.inl ⟨ha1.1, ha1.2, ha2.2⟩
        | inr hc2 => exact False.elim (hc2.1 ha1.1)
      | inr hc1 =>
        cases h2 with
        | inl ha2 => exact False.elim (hc1.1 ha2.1)
        | inr hc2 => exact Or.inr ⟨hc1.1, hc1.2, hc2.2⟩
    · intro hor
      cases hor with
      | inl ha => exact ⟨Or.inl ⟨ha.1, ha.2.1⟩, Or.inl ⟨ha.1, ha.2.2⟩⟩
      | inr hc => exact ⟨Or.inr ⟨hc.1, hc.2.1⟩, Or.inr ⟨hc.1, hc.2.2⟩⟩

private theorem extBoolAlg_le {X : Type 0} (B : BoolAlgSet X) (x₀ : X) :
    AlgLe B (extBoolAlg B x₀) := by
  intro A hA
  refine ⟨A, A, hA, hA, ?_⟩
  funext z
  apply propext
  constructor
  · intro haz
    cases Classical.em (z = x₀) with
    | inl heq => exact Or.inl ⟨heq, haz⟩
    | inr hne => exact Or.inr ⟨hne, haz⟩
  · intro hor
    cases hor with
    | inl h1 => exact h1.2
    | inr h2 => exact h2.2

private theorem extBoolAlg_lt {X : Type 0} (B : BoolAlgSet X) {x₀ x₁ : X}
    (hne : x₀ ≠ x₁) (heq : ∀ A : X → Prop, B.mem A → (A x₀ ↔ A x₁)) :
    AlgLt B (extBoolAlg B x₀) := by
  refine ⟨extBoolAlg_le B x₀, fun z => z = x₀, ?_, ?_⟩
  · refine ⟨fun _ => True, fun _ => False, mem_true B, B.mem_false, ?_⟩
    funext z
    apply propext
    constructor
    · intro hz; exact Or.inl ⟨hz, trivial⟩
    · intro hor
      cases hor with
      | inl h1 => exact h1.1
      | inr h2 => exact False.elim h2.2
  · intro hmem
    have h := (heq (fun z => z = x₀) hmem).mp rfl
    exact hne h.symm

private theorem list_match_exists {X : Type 0} (F : (X → Prop) → Prop) (x₀ : X) :
    ∀ (L : List (X → Prop)),
      (∀ C, C ∈ L → ∃ E : X → Prop, F E ∧ ∀ z, z ≠ x₀ → (E z ↔ C z)) →
      ∃ LE : List (X → Prop),
        (∀ E, E ∈ LE → F E) ∧
        ∀ C, C ∈ L → ∃ E, E ∈ LE ∧ ∀ z, z ≠ x₀ → (E z ↔ C z)
  | [], _ => ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | C :: L, hL => by
      rcases hL C (List.Mem.head L) with ⟨E₀, hFE₀, hiff₀⟩
      rcases list_match_exists F x₀ L (fun D hD => hL D (List.Mem.tail C hD)) with ⟨LE, hFLE, hmatch⟩
      refine ⟨E₀ :: LE, ?_, ?_⟩
      · intro E hE
        cases hE with
        | head => exact hFE₀
        | tail _ ht => exact hFLE E ht
      · intro D hD
        cases hD with
        | head => exact ⟨E₀, List.Mem.head LE, hiff₀⟩
        | tail _ ht =>
          rcases hmatch D ht with ⟨E, hELE, hiff⟩
          exact ⟨E, List.Mem.tail E₀ hELE, hiff⟩

private theorem extBoolAlg_compact {X : Type 0} (B : BoolAlgSet X) (hComp : IsCompactAlg B)
    {x₀ x₁ : X} (hne : x₀ ≠ x₁) (heq : ∀ A : X → Prop, B.mem A → (A x₀ ↔ A x₁)) :
    IsCompactAlg (extBoolAlg B x₀) := by
  intro F hFB hFIP
  cases Classical.em (∀ E, F E → E x₀) with
  | inl hall => exact ⟨x₀, hall⟩
  | inr hnotall =>
    have hex : ∃ E₀, F E₀ ∧ ¬ E₀ x₀ :=
      Classical.byContradiction (fun h => hnotall (fun E hFE =>
        Classical.byContradiction (fun hnx => h ⟨E, hFE, hnx⟩)))
    rcases hex with ⟨E₀, hFE₀, hnE₀⟩
    let G : (X → Prop) → Prop :=
      fun C => B.mem C ∧ ∃ E : X → Prop, F E ∧ ∀ z, z ≠ x₀ → (E z ↔ C z)
    have hGB : ∀ C, G C → B.mem C := fun C hC => hC.1
    have hGFIP : HasFIP G := by
      intro L hL
      rcases list_match_exists F x₀ L (fun C hC => (hL C hC).2) with ⟨LE, hFLE, hmatch⟩
      have hE0LE : ∀ E, E ∈ E₀ :: LE → F E := by
        intro E hE
        cases hE with
        | head => exact hFE₀
        | tail _ ht => exact hFLE E ht
      rcases hFIP (E₀ :: LE) hE0LE with ⟨z, hz⟩
      have hz0 : E₀ z := hz E₀ (List.Mem.head LE)
      have hzne : z ≠ x₀ := fun h => hnE₀ (h ▸ hz0)
      refine ⟨z, fun C hC => ?_⟩
      rcases hmatch C hC with ⟨E, hELE, hiff⟩
      exact (hiff z hzne).mp (hz E (List.Mem.tail E₀ hELE))
    rcases hComp G hGB hGFIP with ⟨y, hy⟩
    have hmem_of_ne : ∀ (w : X), w ≠ x₀ → (∀ C, G C → C w) → ∀ E, F E → E w := by
      intro w hwne hGw E hFE
      rcases hFB E hFE with ⟨A, C, _, hC, hEeq⟩
      have hiff : ∀ z, z ≠ x₀ → (E z ↔ C z) := by
        intro z hzne
        rw [hEeq]
        constructor
        · intro hor
          cases hor with
          | inl h1 => exact False.elim (hzne h1.1)
          | inr h2 => exact h2.2
        · intro hcz; exact Or.inr ⟨hzne, hcz⟩
      have hCw : C w := hGw C ⟨hC, E, hFE, hiff⟩
      exact (hiff w hwne).mpr hCw
    cases Classical.em (y = x₀) with
    | inr hyne => exact ⟨y, hmem_of_ne y hyne hy⟩
    | inl hyeq =>
      have hx1G : ∀ C, G C → C x₁ := by
        intro C hGC
        have hCy : C y := hy C hGC
        rw [hyeq] at hCy
        exact (heq C hGC.1).mp hCy
      exact ⟨x₁, hmem_of_ne x₁ hne.symm hx1G⟩

private theorem filter_B_list {X : Type 0} (B : BoolAlgSet X) (S : X → Prop) (x : X) :
    ∀ (L : List (X → Prop)),
      (∀ E, E ∈ L → E = (fun z => ¬ S z) ∨ (B.mem E ∧ E x)) →
      ∃ LB : List (X → Prop),
        (∀ A, A ∈ LB → B.mem A ∧ A x) ∧
        ∀ z, (∀ A, A ∈ LB → A z) → ¬ S z → ∀ E, E ∈ L → E z
  | [], _ => ⟨[], (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | E :: L, hL => by
      rcases filter_B_list B S x L (fun D hD => hL D (List.Mem.tail E hD)) with ⟨LB, hLB, hcov⟩
      cases hL E (List.Mem.head L) with
      | inl hEq =>
        refine ⟨LB, hLB, fun z hz hns D hD => ?_⟩
        cases hD with
        | head => rw [hEq]; exact hns
        | tail _ ht => exact hcov z hz hns D ht
      | inr hBE =>
        refine ⟨E :: LB, ?_, fun z hz hns D hD => ?_⟩
        · intro A hA
          cases hA with
          | head => exact hBE
          | tail _ ht => exact hLB A ht
        · cases hD with
          | head => exact hz E (List.Mem.head LB)
          | tail _ ht => exact hcov z (fun A hA => hz A (List.Mem.tail E hA)) hns D ht

private theorem filter_cover_list {X : Type 0} (B : BoolAlgSet X) (S : X → Prop) :
    ∀ (L : List (X → Prop)),
      (∀ E, E ∈ L → E = S ∨ ∃ A : X → Prop, B.mem A ∧ (∀ z, A z → S z) ∧ E = fun z => ¬ A z) →
      ∃ LA : List (X → Prop),
        (∀ A, A ∈ LA → B.mem A ∧ ∀ z, A z → S z) ∧
        ∀ z, S z → (∀ A, A ∈ LA → ¬ A z) → ∀ E, E ∈ L → E z
  | [], _ => ⟨[], (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | E :: L, hL => by
      rcases filter_cover_list B S L (fun D hD => hL D (List.Mem.tail E hD)) with ⟨LA, hLA, hcov⟩
      cases hL E (List.Mem.head L) with
      | inl hEq =>
        refine ⟨LA, hLA, fun z hSz hno D hD => ?_⟩
        cases hD with
        | head => rw [hEq]; exact hSz
        | tail _ ht => exact hcov z hSz hno D ht
      | inr hEx =>
        rcases hEx with ⟨A₀, hBA₀, hSub₀, hEq⟩
        refine ⟨A₀ :: LA, ?_, fun z hSz hno D hD => ?_⟩
        · intro A hA
          cases hA with
          | head => exact ⟨hBA₀, hSub₀⟩
          | tail _ ht => exact hLA A ht
        · cases hD with
          | head =>
            rw [hEq]
            exact hno A₀ (List.Mem.head LA)
          | tail _ ht =>
            exact hcov z hSz (fun A hA => hno A (List.Mem.tail A₀ hA)) D ht

private theorem maximalCompact_of_separating {X : Type 0} (B : BoolAlgSet X)
    (hComp : IsCompactAlg B) (hSep : SeparatesPoints B) : IsMaximalCompact B := by
  refine ⟨hComp, fun B' ⟨hLe, S, hSB', hnSB⟩ hComp' => ?_⟩
  have hpoint : ∀ x : X, S x → ∃ A : X → Prop, B.mem A ∧ A x ∧ ∀ z, A z → S z := by
    intro x hSx
    let Fx : (X → Prop) → Prop := fun E => E = (fun z => ¬ S z) ∨ (B.mem E ∧ E x)
    have hFxB' : ∀ E, Fx E → B'.mem E := by
      intro E hE
      cases hE with
      | inl hEq => rw [hEq]; exact B'.mem_compl S hSB'
      | inr hBE => exact hLe E hBE.1
    have hnoCommon : ¬ ∃ z : X, ∀ E, Fx E → E z := by
      rintro ⟨z, hz⟩
      have hnsz : ¬ S z := hz (fun w => ¬ S w) (Or.inl rfl)
      have hxz : x ≠ z := fun h => hnsz (h ▸ hSx)
      have hnotiff : ¬ (∀ D : X → Prop, B.mem D → (D x ↔ D z)) := fun h => hxz (hSep x z h)
      have hexD : ∃ D : X → Prop, B.mem D ∧ ¬ (D x ↔ D z) :=
        Classical.byContradiction (fun h => hnotiff (fun D hD =>
          Classical.byContradiction (fun hni => h ⟨D, hD, hni⟩)))
      rcases hexD with ⟨D, hBD, hni⟩
      cases Classical.em (D x) with
      | inl hDx =>
        have hDz : D z := hz D (Or.inr ⟨hBD, hDx⟩)
        exact hni ⟨fun _ => hDz, fun _ => hDx⟩
      | inr hnDx =>
        have hDz : D z :=
          Classical.byContradiction (fun hnDz => hni ⟨fun h => False.elim (hnDx h), fun h => False.elim (hnDz h)⟩)
        have hnDz : ¬ D z := hz (fun w => ¬ D w) (Or.inr ⟨B.mem_compl D hBD, hnDx⟩)
        exact hnDz hDz
    have hnotFIP : ¬ HasFIP Fx := fun hFIP => hnoCommon (hComp' Fx hFxB' hFIP)
    have hexL : ∃ L : List (X → Prop), (∀ E, E ∈ L → Fx E) ∧ ¬ ∃ z : X, ∀ E, E ∈ L → E z :=
      Classical.byContradiction (fun h => hnotFIP (fun L hL =>
        Classical.byContradiction (fun hno => h ⟨L, hL, hno⟩)))
    rcases hexL with ⟨L, hL, hLempty⟩
    rcases filter_B_list B S x L hL with ⟨LB, hLB, hcov⟩
    refine ⟨fun z => ∀ A, A ∈ LB → A z, mem_listInter B LB (fun A hA => (hLB A hA).1),
      fun A hA => (hLB A hA).2, fun z hz => ?_⟩
    exact Classical.byContradiction (fun hnsz => hLempty ⟨z, hcov z hz hnsz⟩)
  let G : (X → Prop) → Prop :=
    fun E => E = S ∨ ∃ A : X → Prop, B.mem A ∧ (∀ z, A z → S z) ∧ E = fun z => ¬ A z
  have hGB' : ∀ E, G E → B'.mem E := by
    intro E hE
    cases hE with
    | inl hEq => rw [hEq]; exact hSB'
    | inr hEx =>
      rcases hEx with ⟨A, hBA, _, hEq⟩
      rw [hEq]
      exact B'.mem_compl A (hLe A hBA)
  have hnoG : ¬ ∃ z : X, ∀ E, G E → E z := by
    rintro ⟨z, hz⟩
    have hSz : S z := hz S (Or.inl rfl)
    rcases hpoint z hSz with ⟨A, hBA, hAz, hSub⟩
    have hnAz : ¬ A z := hz (fun w => ¬ A w) (Or.inr ⟨A, hBA, hSub, rfl⟩)
    exact hnAz hAz
  have hnotFIPG : ¬ HasFIP G := fun hFIP => hnoG (hComp' G hGB' hFIP)
  have hexLG : ∃ L : List (X → Prop), (∀ E, E ∈ L → G E) ∧ ¬ ∃ z : X, ∀ E, E ∈ L → E z :=
    Classical.byContradiction (fun h => hnotFIPG (fun L hL =>
      Classical.byContradiction (fun hno => h ⟨L, hL, hno⟩)))
  rcases hexLG with ⟨LG, hLG, hLGempty⟩
  rcases filter_cover_list B S LG hLG with ⟨LA, hLA, hcov⟩
  have hUmem : B.mem (fun z => ∃ A, A ∈ LA ∧ A z) :=
    mem_listUnion B LA (fun A hA => (hLA A hA).1)
  have hSU : S = fun z => ∃ A, A ∈ LA ∧ A z := by
    funext z
    apply propext
    constructor
    · intro hSz
      exact Classical.byContradiction (fun hno =>
        hLGempty ⟨z, hcov z hSz (fun A hA hAz => hno ⟨A, hA, hAz⟩)⟩)
    · intro ⟨A, hA, hAz⟩
      exact (hLA A hA).2 z hAz
  rw [hSU] at hnSB
  exact hnSB hUmem

private theorem part1_stone_characterization (X : Type 0) (B : BoolAlgSet X) :
    (IsMaximalCompact B ↔ IsCompactAlg B ∧ SeparatesPoints B) ∧
    (IsCompactAlg B → ¬ SeparatesPoints B → ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B') := by
  have hExt : IsCompactAlg B → ¬ SeparatesPoints B →
      ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B' := by
    intro hComp hnSep
    have hex : ∃ x₀ x₁ : X, x₀ ≠ x₁ ∧ ∀ A : X → Prop, B.mem A → (A x₀ ↔ A x₁) := by
      apply Classical.byContradiction
      intro hno
      apply hnSep
      intro x y hiff
      exact Classical.byContradiction (fun hne => hno ⟨x, y, hne, hiff⟩)
    rcases hex with ⟨x₀, x₁, hne, hiff⟩
    exact ⟨extBoolAlg B x₀, extBoolAlg_lt B hne hiff, extBoolAlg_compact B hComp hne hiff⟩
  refine ⟨?_, hExt⟩
  constructor
  · intro ⟨hComp, hMax⟩
    refine ⟨hComp, Classical.byContradiction (fun hnSep => ?_)⟩
    rcases hExt hComp hnSep with ⟨B', hLt, hComp'⟩
    exact hMax B' hLt hComp'
  · intro ⟨hComp, hSep⟩
    exact maximalCompact_of_separating B hComp hSep

/-! ### §3. Part 2: Set-Sized Cantor Obstruction -/

private theorem no_inj_powerset (T : Type 0) : ¬ ∃ f : (T → Prop) → T, IsInj f := by
  rintro ⟨f, hinj⟩
  let D : T → Prop := fun t => ∃ P : T → Prop, f P = t ∧ ¬ P t
  have hiff : D (f D) ↔ ¬ D (f D) := by
    constructor
    · rintro ⟨P, hPeq, hnP⟩
      have hPD : P = D := hinj P D hPeq
      rw [hPD] at hnP
      exact hnP
    · intro hnD
      exact ⟨D, rfl, hnD⟩
  have hnD : ¬ D (f D) := fun h => (hiff.mp h) h
  exact hnD (hiff.mpr hnD)

private theorem part2_cantor_obstruction (S : Type 0) :
    (∀ (X : Type 0) (B : BoolAlgSet X),
      (¬ ∃ f : X → (S → Prop), IsInj f) →
      IsIndexedBy B S → IsCompactAlg B →
      ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B') ∧
    (∀ (B : BoolAlgSet ((S → Prop) → Prop)),
      IsIndexedBy B S → IsCompactAlg B → ¬ IsMaximalCompact B) := by
  have hMain : ∀ (X : Type 0) (B : BoolAlgSet X),
      (¬ ∃ f : X → (S → Prop), IsInj f) →
      IsIndexedBy B S → IsCompactAlg B →
      ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B' := by
    intro X B hNoInj ⟨sat, hsat⟩ hComp
    have hnSep : ¬ SeparatesPoints B := by
      intro hSep
      apply hNoInj
      refine ⟨fun x s => sat s x, fun x y hxy => ?_⟩
      apply hSep x y
      intro A hBA
      rcases hsat A hBA with ⟨s, rfl⟩
      have h := congrFun hxy s
      exact Iff.of_eq h
    exact (part1_stone_characterization X B).2 hComp hnSep
  refine ⟨hMain, fun B hIdx hComp hMax => ?_⟩
  rcases hMain ((S → Prop) → Prop) B (no_inj_powerset (S → Prop)) hIdx hComp with ⟨B', hLt, hComp'⟩
  exact hMax.2 B' hLt hComp'

/-! ### §4. Part 3: Regular-Logic Upward Lowenheim-Skolem & Cardinality Indefinability -/

private def addConsts (τ : RegVocab) (α : Type 0) : RegVocab where
  Rel := τ.Rel
  arity := τ.arity
  Const := Sum τ.Const α

private def addConstsEmb (τ : RegVocab) (α : Type 0) : VocabEmb τ (addConsts τ α) where
  relMap := id
  rel_inj := fun _ _ h => h
  arity_eq := fun _ => rfl
  constMap := Sum.inl
  const_inj := fun _ _ h => Sum.inl.inj h

private noncomputable def idxOf {α : Type 0} (a : α) : List α → Nat
  | [] => 0
  | x :: xs =>
    letI : Decidable (a = x) := Classical.propDecidable (a = x)
    if a = x then 0 else idxOf a xs + 1

private theorem idxOf_inj {α : Type 0} :
    ∀ (pts : List α) {a b : α}, a ∈ pts → b ∈ pts → idxOf a pts = idxOf b pts → a = b
  | [], _, _, ha, _, _ => nomatch ha
  | x :: xs, a, b, ha, hb, heq => by
      dsimp only [idxOf] at heq
      cases Classical.em (a = x) with
      | inl hax =>
        cases Classical.em (b = x) with
        | inl hbx => exact hax.trans hbx.symm
        | inr hnbx =>
          simp only [if_pos hax, if_neg hnbx] at heq
          exact Nat.noConfusion heq
      | inr hnax =>
        cases Classical.em (b = x) with
        | inl hbx =>
          simp only [if_neg hnax, if_pos hbx] at heq
          exact Nat.noConfusion heq
        | inr hnbx =>
          simp only [if_neg hnax, if_neg hnbx] at heq
          have ha' : a ∈ xs := by
            cases ha with
            | head => exact False.elim (hnax rfl)
            | tail _ ht => exact ht
          have hb' : b ∈ xs := by
            cases hb with
            | head => exact False.elim (hnbx rfl)
            | tail _ ht => exact ht
          exact idxOf_inj xs ha' hb' (Nat.succ.inj heq)

private theorem extract_const_list (L : RegularLogic) (τ : RegVocab) (α : Type 0)
    (φ : L.Sent τ) :
    ∀ (Γ : List (L.Sent (addConsts τ α))),
      (∀ ψ, ψ ∈ Γ →
        ψ = L.rename (addConstsEmb τ α) φ ∨
        ∃ a b : α, a ≠ b ∧ ψ = L.neg (L.eqConst (Sum.inr a) (Sum.inr b))) →
      ∃ pts : List α, ∀ ψ, ψ ∈ Γ →
        ψ = L.rename (addConstsEmb τ α) φ ∨
        ∃ a b : α, a ≠ b ∧ a ∈ pts ∧ b ∈ pts ∧ ψ = L.neg (L.eqConst (Sum.inr a) (Sum.inr b))
  | [], _ => ⟨[], fun _ h => nomatch h⟩
  | ψ :: Γ, hΓ => by
      rcases extract_const_list L τ α φ Γ (fun χ hχ => hΓ χ (List.Mem.tail ψ hχ)) with ⟨pts, hpts⟩
      cases hΓ ψ (List.Mem.head Γ) with
      | inl hEq =>
        refine ⟨pts, fun χ hχ => ?_⟩
        cases hχ with
        | head => exact Or.inl hEq
        | tail _ ht => exact hpts χ ht
      | inr hEx =>
        rcases hEx with ⟨a, b, hab, hEq⟩
        refine ⟨a :: b :: pts, fun χ hχ => ?_⟩
        cases hχ with
        | head =>
          exact Or.inr ⟨a, b, hab, List.Mem.head (b :: pts), List.Mem.tail a (List.Mem.head pts), hEq⟩
        | tail _ ht =>
          cases hpts χ ht with
          | inl h => exact Or.inl h
          | inr h2 =>
            rcases h2 with ⟨a', b', hab', ha', hb', hEq'⟩
            exact Or.inr ⟨a', b', hab',
              List.Mem.tail a (List.Mem.tail b ha'),
              List.Mem.tail a (List.Mem.tail b hb'), hEq'⟩

private theorem part3_upward_LS (L : RegularLogic) (hComp : IsCompactLogic L)
    (τ : RegVocab) (φ : L.Sent τ)
    (hInf : ∃ (M : RegStruct τ) (ι : Nat → M.Carrier), L.Sat M φ ∧ IsInj ι) :
    (∀ α : Type 0, ∃ (N : RegStruct τ) (g : α → N.Carrier), L.Sat N φ ∧ IsInj g) ∧
    (¬ ∃ α : Type 0, ∀ N : RegStruct τ, L.Sat N φ → ∃ h : N.Carrier → α, IsInj h) := by
  have hUp : ∀ α : Type 0, ∃ (N : RegStruct τ) (g : α → N.Carrier), L.Sat N φ ∧ IsInj g := by
    intro α
    rcases hInf with ⟨M, ι, hMφ, hι⟩
    let emb := addConstsEmb τ α
    let T : L.Sent (addConsts τ α) → Prop :=
      fun ψ => ψ = L.rename emb φ ∨
        ∃ a b : α, a ≠ b ∧ ψ = L.neg (L.eqConst (Sum.inr a) (Sum.inr b))
    have hFinSat : ∀ Γ : List (L.Sent (addConsts τ α)), (∀ ψ, ψ ∈ Γ → T ψ) →
        ∃ M' : RegStruct (addConsts τ α), ∀ ψ, ψ ∈ Γ → L.Sat M' ψ := by
      intro Γ hΓ
      rcases extract_const_list L τ α φ Γ hΓ with ⟨pts, hpts⟩
      let M' : RegStruct (addConsts τ α) :=
        { Carrier := M.Carrier
          nonempty := M.nonempty
          relInterp := M.relInterp
          constInterp := fun c =>
            match c with
            | Sum.inl c₀ => M.constInterp c₀
            | Sum.inr a => ι (idxOf a pts) }
      refine ⟨M', fun ψ hψ => ?_⟩
      cases hpts ψ hψ with
      | inl hEq =>
        rw [hEq, L.reduct_sat emb M' φ]
        exact hMφ
      | inr hEx =>
        rcases hEx with ⟨a, b, hab, ha, hb, hEq⟩
        rw [hEq, L.sat_neg]
        intro hsat
        have hval : M'.constInterp (Sum.inr a) = M'.constInterp (Sum.inr b) :=
          (L.sat_eqConst M' (Sum.inr a) (Sum.inr b)).mp hsat
        exact hab (idxOf_inj pts ha hb (hι _ _ hval))
    rcases hComp (addConsts τ α) T hFinSat with ⟨N', hN'⟩
    refine ⟨reductStruct emb N', fun a => N'.constInterp (Sum.inr a), ?_, ?_⟩
    · exact (L.reduct_sat emb N' φ).mp (hN' (L.rename emb φ) (Or.inl rfl))
    · intro a b hab
      exact Classical.byContradiction (fun hne => by
        have hsat := hN' _ (Or.inr ⟨a, b, hne, rfl⟩)
        rw [L.sat_neg] at hsat
        exact hsat ((L.sat_eqConst N' (Sum.inr a) (Sum.inr b)).mpr hab))
  refine ⟨hUp, ?_⟩
  rintro ⟨α, hBound⟩
  rcases hUp (α → Prop) with ⟨N, g, hNφ, hg⟩
  rcases hBound N hNφ with ⟨h, hh⟩
  exact no_inj_powerset α ⟨fun P => h (g P), fun P Q hPQ => hg P Q (hh (g P) (g Q) hPQ)⟩

/-! ### §5. Part 4: Concrete Infinite Maximal Compact Logic & Failure of Chain Unions -/

private theorem isBoundedNat_union {P Q : Nat → Prop}
    (hP : IsBoundedNat P) (hQ : IsBoundedNat Q) :
    IsBoundedNat (fun n => P n ∨ Q n) := by
  rcases hP with ⟨N₁, hN₁⟩
  rcases hQ with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  cases hn with
  | inl hp =>
    have h1 := hN₁ n hp
    omega
  | inr hq =>
    have h2 := hN₂ n hq
    omega

private theorem isBoundedNat_mono {P Q : Nat → Prop}
    (hP : IsBoundedNat P) (hsub : ∀ n, Q n → P n) : IsBoundedNat Q := by
  rcases hP with ⟨N, hN⟩
  exact ⟨N, fun n hn => hN n (hsub n hn)⟩

private def onePointAlg : BoolAlgSet (Option Nat) where
  mem := onePointMem
  mem_false := Or.inl ⟨fun h => h, ⟨0, fun _ h => False.elim h⟩⟩
  mem_compl := by
    intro A hA
    cases hA with
    | inl h =>
      refine Or.inr ⟨h.1, isBoundedNat_mono h.2 (fun n hn => ?_)⟩
      exact Classical.byContradiction hn
    | inr h =>
      refine Or.inl ⟨fun hnn => hnn h.1, h.2⟩
  mem_inter := by
    intro A B hA hB
    cases hA with
    | inl hA' =>
      exact Or.inl ⟨fun h => hA'.1 h.1, isBoundedNat_mono hA'.2 (fun _ h => h.1)⟩
    | inr hA' =>
      cases hB with
      | inl hB' =>
        exact Or.inl ⟨fun h => hB'.1 h.2, isBoundedNat_mono hB'.2 (fun _ h => h.2)⟩
      | inr hB' =>
        refine Or.inr ⟨⟨hA'.1, hB'.1⟩,
          isBoundedNat_mono (isBoundedNat_union hA'.2 hB'.2) (fun n hn => ?_)⟩
        cases Classical.em (A (some n)) with
        | inr hna => exact Or.inl hna
        | inl ha => exact Or.inr (fun hb => hn ⟨ha, hb⟩)

private theorem onePointAlg_separates : SeparatesPoints onePointAlg := by
  intro x y hiff
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some m =>
      let A : Option Nat → Prop := fun o => o = some m
      have hA : onePointAlg.mem A :=
        Or.inl ⟨(fun h => by cases h),
          ⟨m + 1, fun n hn => by
            have heq : n = m := Option.some.inj hn
            omega⟩⟩
      have hnone : none = some m := (hiff A hA).mpr rfl
      cases hnone
  | some n =>
    let A : Option Nat → Prop := fun o => o = some n
    have hA : onePointAlg.mem A :=
      Or.inl ⟨(fun h => by cases h),
        ⟨n + 1, fun k hk => by
          have heq : k = n := Option.some.inj hk
          omega⟩⟩
    have hy : y = some n := (hiff A hA).mp rfl
    exact hy.symm

private theorem bounded_fip_nat {α : Type 0} (embed : Nat → α) (F : (α → Prop) → Prop) :
    ∀ (k : Nat) (P : Nat → Prop),
      (∀ n, P n → n < k) →
      (∀ L : List (α → Prop), (∀ A, A ∈ L → F A) → ∃ n : Nat, P n ∧ ∀ A, A ∈ L → A (embed n)) →
      ∃ n : Nat, P n ∧ ∀ A, F A → A (embed n)
  | 0, _, hlt, hfin => by
      rcases hfin [] (fun _ h => nomatch h) with ⟨n, hPn, _⟩
      have h0 := hlt n hPn
      omega
  | k + 1, P, hlt, hfin => by
      cases Classical.em (P k ∧ ∀ A, F A → A (embed k)) with
      | inl hk => exact ⟨k, hk⟩
      | inr hnk =>
        cases Classical.em (P k) with
        | inr hnPk =>
          exact bounded_fip_nat embed F k P
            (fun n hPn => by
              have hle := hlt n hPn
              have hne : n ≠ k := fun h => hnPk (h ▸ hPn)
              omega)
            hfin
        | inl hPk =>
          have hex : ∃ A₀, F A₀ ∧ ¬ A₀ (embed k) :=
            Classical.byContradiction (fun h => hnk ⟨hPk, fun A hFA =>
              Classical.byContradiction (fun hna => h ⟨A, hFA, hna⟩)⟩)
          rcases hex with ⟨A₀, hFA₀, hnA₀⟩
          let P' : Nat → Prop := fun n => P n ∧ n < k
          have hfin' : ∀ L : List (α → Prop), (∀ A, A ∈ L → F A) →
              ∃ n : Nat, P' n ∧ ∀ A, A ∈ L → A (embed n) := by
            intro L hL
            have hAL : ∀ A, A ∈ A₀ :: L → F A := by
              intro A hA
              cases hA with
              | head => exact hFA₀
              | tail _ ht => exact hL A ht
            rcases hfin (A₀ :: L) hAL with ⟨n, hPn, hn⟩
            have hA0n : A₀ (embed n) := hn A₀ (List.Mem.head L)
            have hne : n ≠ k := fun h => hnA₀ (h ▸ hA0n)
            have hle := hlt n hPn
            exact ⟨n, ⟨hPn, by omega⟩, fun A hA => hn A (List.Mem.tail A₀ hA)⟩
          rcases bounded_fip_nat embed F k P' (fun _ h => h.2) hfin' with ⟨n, hP'n, hn⟩
          exact ⟨n, hP'n.1, hn⟩

private theorem onePointAlg_compact : IsCompactAlg onePointAlg := by
  intro F hFB hFIP
  cases Classical.em (∀ A, F A → A none) with
  | inl hnone => exact ⟨none, hnone⟩
  | inr hnnone =>
    have hex : ∃ A₀, F A₀ ∧ ¬ A₀ none :=
      Classical.byContradiction (fun h => hnnone (fun A hFA =>
        Classical.byContradiction (fun hna => h ⟨A, hFA, hna⟩)))
    rcases hex with ⟨A₀, hFA₀, hnA₀⟩
    have hBdd : IsBoundedNat (fun n => A₀ (some n)) := by
      cases hFB A₀ hFA₀ with
      | inl h => exact h.2
      | inr h => exact False.elim (hnA₀ h.1)
    rcases hBdd with ⟨N, hN⟩
    have hfin : ∀ L : List (Option Nat → Prop), (∀ A, A ∈ L → F A) →
        ∃ n : Nat, A₀ (some n) ∧ ∀ A, A ∈ L → A (some n) := by
      intro L hL
      have hAL : ∀ A, A ∈ A₀ :: L → F A := by
        intro A hA
        cases hA with
        | head => exact hFA₀
        | tail _ ht => exact hL A ht
      rcases hFIP (A₀ :: L) hAL with ⟨x, hx⟩
      have hx0 : A₀ x := hx A₀ (List.Mem.head L)
      cases x with
      | none => exact False.elim (hnA₀ hx0)
      | some n => exact ⟨n, hx0, fun A hA => hx A (List.Mem.tail A₀ hA)⟩
    rcases bounded_fip_nat some F N (fun n => A₀ (some n)) hN hfin with ⟨n, _, hn⟩
    exact ⟨some n, hn⟩

private def chainAlg (n : Nat) : BoolAlgSet Nat where
  mem A := ∀ i j : Nat, n ≤ i → n ≤ j → (A i ↔ A j)
  mem_false _ _ _ _ := Iff.rfl
  mem_compl _ hA i j hi hj := not_congr (hA i j hi hj)
  mem_inter _ _ hA hB i j hi hj := and_congr (hA i j hi hj) (hB i j hi hj)

private theorem chainAlg_lt (n : Nat) : AlgLt (chainAlg n) (chainAlg (n + 1)) := by
  refine ⟨fun A hA i j hi hj => hA i j (by omega) (by omega), fun k => k = n, ?_, ?_⟩
  · intro i j hi hj
    exact ⟨fun h => by omega, fun h => by omega⟩
  · intro h
    have h1 := (h n (n + 1) (Nat.le_refl n) (Nat.le_succ n)).mp rfl
    omega

private theorem chainAlg_compact (n : Nat) : IsCompactAlg (chainAlg n) := by
  intro F hFB hFIP
  cases Classical.em (∀ A, F A → A n) with
  | inl hn => exact ⟨n, hn⟩
  | inr hnn =>
    have hex : ∃ A₀, F A₀ ∧ ¬ A₀ n :=
      Classical.byContradiction (fun h => hnn (fun A hFA =>
        Classical.byContradiction (fun hna => h ⟨A, hFA, hna⟩)))
    rcases hex with ⟨A₀, hFA₀, hnA₀⟩
    have hlt : ∀ k : Nat, A₀ k → k < n := by
      intro k hk
      apply Classical.byContradiction
      intro hnlt
      have hge : n ≤ k := Nat.le_of_not_lt hnlt
      exact hnA₀ ((hFB A₀ hFA₀ k n hge (Nat.le_refl n)).mp hk)
    have hfin : ∀ L : List (Nat → Prop), (∀ A, A ∈ L → F A) →
        ∃ k : Nat, A₀ k ∧ ∀ A, A ∈ L → A k := by
      intro L hL
      have hAL : ∀ A, A ∈ A₀ :: L → F A := by
        intro A hA
        cases hA with
        | head => exact hFA₀
        | tail _ ht => exact hL A ht
      rcases hFIP (A₀ :: L) hAL with ⟨k, hk⟩
      exact ⟨k, hk A₀ (List.Mem.head L), fun A hA => hk A (List.Mem.tail A₀ hA)⟩
    rcases bounded_fip_nat id F n A₀ hlt hfin with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

private def unionChainAlg : BoolAlgSet Nat where
  mem A := ∃ n : Nat, (chainAlg n).mem A
  mem_false := ⟨0, (chainAlg 0).mem_false⟩
  mem_compl _ := fun ⟨n, hn⟩ => ⟨n, (chainAlg n).mem_compl _ hn⟩
  mem_inter _ _ := fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ =>
    ⟨max n₁ n₂, fun i j hi hj =>
      and_congr (h₁ i j (by omega) (by omega)) (h₂ i j (by omega) (by omega))⟩

private theorem tail_list_fip :
    ∀ (L : List (Nat → Prop)),
      (∀ A, A ∈ L → ∃ n : Nat, A = fun k => n ≤ k) →
      ∃ M : Nat, ∀ A, A ∈ L → A M
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | A :: L, hL => by
      rcases hL A (List.Mem.head L) with ⟨n, hEq⟩
      rcases tail_list_fip L (fun D hD => hL D (List.Mem.tail A hD)) with ⟨M, hM⟩
      refine ⟨max n M, fun D hD => ?_⟩
      cases hD with
      | head =>
        rw [hEq]
        omega
      | tail _ ht =>
        rcases hL D (List.Mem.tail A ht) with ⟨m, hDm⟩
        have hmM : m ≤ M := by
          have := hM D ht
          rw [hDm] at this
          exact this
        rw [hDm]
        omega

private theorem unionChainAlg_not_compact : ¬ IsCompactAlg unionChainAlg := by
  intro hComp
  let F : (Nat → Prop) → Prop := fun A => ∃ n : Nat, A = fun k => n ≤ k
  have hFU : ∀ A, F A → unionChainAlg.mem A := by
    intro A hA
    rcases hA with ⟨n, rfl⟩
    exact ⟨n, fun i j hi hj => ⟨fun _ => hj, fun _ => hi⟩⟩
  rcases hComp F hFU tail_list_fip with ⟨k, hk⟩
  have hbad : k + 1 ≤ k := hk (fun m => k + 1 ≤ m) ⟨k + 1, rfl⟩
  omega

private theorem part4_concrete_and_chain :
    (∃ B : BoolAlgSet (Option Nat), (∀ A, B.mem A ↔ onePointMem A) ∧ IsMaximalCompact B) ∧
    (∃ (C : Nat → BoolAlgSet Nat) (U : BoolAlgSet Nat),
      (∀ n : Nat, IsCompactAlg (C n) ∧ AlgLt (C n) (C (n + 1))) ∧
      (∀ A : Nat → Prop, U.mem A ↔ ∃ n : Nat, (C n).mem A) ∧
      ¬ IsCompactAlg U) :=
  ⟨⟨onePointAlg, fun _ => Iff.rfl,
      maximalCompact_of_separating onePointAlg onePointAlg_compact onePointAlg_separates⟩,
    ⟨chainAlg, unionChainAlg,
      fun n => ⟨chainAlg_compact n, chainAlg_lt n⟩,
      fun _ => Iff.rfl,
      unionChainAlg_not_compact⟩⟩

end OMA.P_mo_466770

theorem OMA.solution : type_of% @OMA.S_mo_466770.main :=
  ⟨OMA.P_mo_466770.part1_stone_characterization,
   OMA.P_mo_466770.part2_cantor_obstruction,
   OMA.P_mo_466770.part3_upward_LS,
   OMA.P_mo_466770.part4_concrete_and_chain⟩
