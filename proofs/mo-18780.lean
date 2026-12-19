import OMAStatements.S_mo_18780

namespace OMA.S_mo_18780

private theorem bEq_refl {X : Type} (A : BSet X) : bEq A A := fun _ => rfl

private theorem bEq_symm {X : Type} {A B : BSet X} (h : bEq A B) : bEq B A :=
  fun x => (h x).symm

private theorem bEq_trans {X : Type} {A B C : BSet X} (h1 : bEq A B) (h2 : bEq B C) : bEq A C :=
  fun x => (h1 x).trans (h2 x)

private theorem bCompl_bCompl {X : Type} (A : BSet X) : bEq (bCompl (bCompl A)) A := by
  intro x; dsimp only [bCompl]; cases A x <;> rfl

private theorem bInter_bUniv {X : Type} (A : BSet X) : bEq (bInter A bUniv) A := by
  intro x; dsimp only [bInter, bUniv]; cases A x <;> rfl

private theorem bUniv_bInter {X : Type} (A : BSet X) : bEq (bInter bUniv A) A := by
  intro x; dsimp only [bInter, bUniv]; cases A x <;> rfl

private theorem bUnion_bEmpty {X : Type} (A : BSet X) : bEq (bUnion A bEmpty) A := by
  intro x; dsimp only [bUnion, bEmpty]; cases A x <;> rfl

private theorem bFinUnion_append {X : Type} (L1 L2 : List (BSet X)) :
    bEq (bFinUnion (L1 ++ L2)) (bUnion (bFinUnion L1) (bFinUnion L2)) := by
  induction L1 with
  | nil =>
    intro x; dsimp only [List.nil_append, bFinUnion, bUnion, bEmpty]; cases bFinUnion L2 x <;> rfl
  | cons A As ih =>
    intro x
    dsimp only [List.cons_append, bFinUnion, bUnion]
    rw [ih x]
    dsimp only [bUnion]
    cases A x <;> cases bFinUnion As x <;> cases bFinUnion L2 x <;> rfl

private theorem isClosed_univ {X : Type} (T : DecTopSpace X) : IsClosed T bUniv :=
  T.open_ext bEmpty (bCompl bUniv) (fun _ => rfl) T.open_empty

private theorem isClosed_inter {X : Type} (T : DecTopSpace X) {A B : BSet X}
    (hA : IsClosed T A) (hB : IsClosed T B) : IsClosed T (bInter A B) := by
  apply T.open_ext (bUnion (bCompl A) (bCompl B)) (bCompl (bInter A B))
  · intro x; dsimp only [bUnion, bCompl, bInter]; cases A x <;> cases B x <;> rfl
  · exact T.open_union _ _ hA hB

private theorem isLocallyClosed_of_open {X : Type} (T : DecTopSpace X) {U : BSet X}
    (hU : T.isOpen U) : IsLocallyClosed T U :=
  ⟨U, bUniv, hU, isClosed_univ T, bEq_symm (bInter_bUniv U)⟩

private theorem isLocallyClosed_of_closed {X : Type} (T : DecTopSpace X) {C : BSet X}
    (hC : IsClosed T C) : IsLocallyClosed T C :=
  ⟨bUniv, C, T.open_univ, hC, bEq_symm (bUniv_bInter C)⟩

private theorem isLocallyClosed_inter {X : Type} (T : DecTopSpace X) {A B : BSet X}
    (hA : IsLocallyClosed T A) (hB : IsLocallyClosed T B) : IsLocallyClosed T (bInter A B) := by
  rcases hA with ⟨U1, C1, hU1, hC1, hEq1⟩
  rcases hB with ⟨U2, C2, hU2, hC2, hEq2⟩
  refine ⟨bInter U1 U2, bInter C1 C2, T.open_inter _ _ hU1 hU2, isClosed_inter T hC1 hC2, ?_⟩
  intro x
  dsimp only [bInter]
  rw [hEq1 x, hEq2 x]
  dsimp only [bInter]
  cases U1 x <;> cases C1 x <;> cases U2 x <;> cases C2 x <;> rfl

private theorem isConstructible_ext {X : Type} (T : DecTopSpace X) {A B : BSet X}
    (h : bEq A B) (hA : IsConstructible T A) : IsConstructible T B := by
  rcases hA with ⟨Ls, hLs, hEq⟩
  exact ⟨Ls, hLs, bEq_trans (bEq_symm h) hEq⟩

private theorem isConstructible_empty {X : Type} (T : DecTopSpace X) : IsConstructible T bEmpty :=
  ⟨[], (fun _ h => nomatch h), bEq_refl bEmpty⟩

private theorem isConstructible_of_locallyClosed {X : Type} (T : DecTopSpace X) {L : BSet X}
    (hL : IsLocallyClosed T L) : IsConstructible T L :=
  ⟨[L], (fun M hM => by
      cases hM with
      | head => exact hL
      | tail _ h => nomatch h),
    bEq_symm (bUnion_bEmpty L)⟩

private theorem isConstructible_union {X : Type} (T : DecTopSpace X) {A B : BSet X}
    (hA : IsConstructible T A) (hB : IsConstructible T B) : IsConstructible T (bUnion A B) := by
  rcases hA with ⟨Ls1, hLs1, hEq1⟩
  rcases hB with ⟨Ls2, hLs2, hEq2⟩
  refine ⟨Ls1 ++ Ls2, ?_, ?_⟩
  · intro L hL
    cases List.mem_append.mp hL with
    | inl h1 => exact hLs1 L h1
    | inr h2 => exact hLs2 L h2
  · intro x
    rw [bFinUnion_append Ls1 Ls2 x]
    dsimp only [bUnion]
    rw [hEq1 x, hEq2 x]

private theorem bFinUnion_map_inter {X : Type} (A : BSet X) (Ls : List (BSet X)) :
    bEq (bInter A (bFinUnion Ls)) (bFinUnion (Ls.map (fun B => bInter A B))) := by
  induction Ls with
  | nil =>
    intro x; dsimp only [List.map, bFinUnion, bInter, bEmpty]; cases A x <;> rfl
  | cons B Bs ih =>
    intro x
    dsimp only [List.map, bFinUnion, bInter, bUnion]
    have h := ih x
    dsimp only [bInter] at h
    rw [← h]
    cases A x <;> cases B x <;> cases bFinUnion Bs x <;> rfl

private theorem isConstructible_inter_lc {X : Type} (T : DecTopSpace X) {A B : BSet X}
    (hA : IsLocallyClosed T A) (hB : IsConstructible T B) : IsConstructible T (bInter A B) := by
  rcases hB with ⟨Ls, hLs, hEq⟩
  refine ⟨Ls.map (fun M => bInter A M), ?_, ?_⟩
  · intro L hL
    rcases List.mem_map.mp hL with ⟨M, hM, rfl⟩
    exact isLocallyClosed_inter T hA (hLs M hM)
  · intro x
    have h1 : bInter A B x = bInter A (bFinUnion Ls) x := by
      dsimp only [bInter]; rw [hEq x]
    rw [h1, bFinUnion_map_inter A Ls x]

private theorem isConstructible_inter {X : Type} (T : DecTopSpace X) {A B : BSet X}
    (hA : IsConstructible T A) (hB : IsConstructible T B) : IsConstructible T (bInter A B) := by
  rcases hA with ⟨Ls, hLs, hEq⟩
  have hmain : ∀ M : List (BSet X), (∀ L ∈ M, IsLocallyClosed T L) →
      IsConstructible T (bInter (bFinUnion M) B) := by
    intro M hM
    induction M with
    | nil =>
      apply isConstructible_ext T _ (isConstructible_empty T)
      intro x; dsimp only [bFinUnion, bInter, bEmpty]; rfl
    | cons L Ms ih =>
      have h1 := isConstructible_inter_lc T (hM L (List.Mem.head _)) hB
      have h2 := ih (fun N hN => hM N (List.Mem.tail _ hN))
      apply isConstructible_ext T _ (isConstructible_union T h1 h2)
      intro x; dsimp only [bFinUnion, bInter, bUnion]
      cases L x <;> cases bFinUnion Ms x <;> cases B x <;> rfl
  apply isConstructible_ext T _ (hmain Ls hLs)
  intro x; dsimp only [bInter]; rw [hEq x]

private theorem isConstructible_compl_lc {X : Type} (T : DecTopSpace X) {L : BSet X}
    (hL : IsLocallyClosed T L) : IsConstructible T (bCompl L) := by
  rcases hL with ⟨U, C, hU, hC, hEq⟩
  have h1 : IsLocallyClosed T (bCompl U) :=
    isLocallyClosed_of_closed T (T.open_ext U (bCompl (bCompl U)) (bEq_symm (bCompl_bCompl U)) hU)
  have h2 : IsLocallyClosed T (bInter U (bCompl C)) :=
    isLocallyClosed_of_open T (T.open_inter U (bCompl C) hU hC)
  apply isConstructible_ext T _
    (isConstructible_union T (isConstructible_of_locallyClosed T h1)
                             (isConstructible_of_locallyClosed T h2))
  intro x
  dsimp only [bUnion, bCompl, bInter]
  rw [hEq x]
  dsimp only [bInter]
  cases U x <;> cases C x <;> rfl

private theorem isConstructible_compl {X : Type} (T : DecTopSpace X) {A : BSet X}
    (hA : IsConstructible T A) : IsConstructible T (bCompl A) := by
  rcases hA with ⟨Ls, hLs, hEq⟩
  have hmain : ∀ M : List (BSet X), (∀ L ∈ M, IsLocallyClosed T L) →
      IsConstructible T (bCompl (bFinUnion M)) := by
    intro M hM
    induction M with
    | nil =>
      apply isConstructible_ext T _ (isConstructible_of_locallyClosed T (isLocallyClosed_of_open T T.open_univ))
      intro x; rfl
    | cons L Ms ih =>
      have h1 := isConstructible_compl_lc T (hM L (List.Mem.head _))
      have h2 := ih (fun N hN => hM N (List.Mem.tail _ hN))
      apply isConstructible_ext T _ (isConstructible_inter T h1 h2)
      intro x; dsimp only [bFinUnion, bCompl, bInter, bUnion]
      cases L x <;> cases bFinUnion Ms x <;> rfl
  apply isConstructible_ext T _ (hmain Ls hLs)
  intro x; dsimp only [bCompl]; rw [hEq x]

private def splitByPair {X : Type} (A1 A2 : BSet X) : List (BSet X) → List (BSet X)
  | [] => []
  | D :: Ds => bInter D A1 :: bInter D A2 :: splitByPair A1 A2 Ds

private theorem splitByPair_mem {X : Type} {A1 A2 : BSet X} {Ds : List (BSet X)} {S : BSet X}
    (hS : S ∈ splitByPair A1 A2 Ds) :
    ∃ D ∈ Ds, S = bInter D A1 ∨ S = bInter D A2 := by
  induction Ds with
  | nil => nomatch hS
  | cons D Ds' ih =>
    dsimp only [splitByPair] at hS
    cases hS with
    | head => exact ⟨D, List.Mem.head _, Or.inl rfl⟩
    | tail _ h1 =>
      cases h1 with
      | head => exact ⟨D, List.Mem.head _, Or.inr rfl⟩
      | tail _ h2 =>
        rcases ih h2 with ⟨E, hE, hEq⟩
        exact ⟨E, List.Mem.tail _ hE, hEq⟩

private theorem splitByPair_disjoint {X : Type} {A1 A2 : BSet X}
    (hA : ∀ x : X, ¬ (A1 x = true ∧ A2 x = true)) :
    ∀ Ds : List (BSet X), PairwiseDisjoint Ds → PairwiseDisjoint (splitByPair A1 A2 Ds)
  | [], _ => trivial
  | D :: Ds, ⟨hD, hDs⟩ => by
    refine ⟨?_, ?_, splitByPair_disjoint hA Ds hDs⟩
    · intro B hB x ⟨h1, h2⟩
      dsimp only [bInter] at h1
      cases hDx : D x <;> cases hA1x : A1 x
      · rw [hDx] at h1; exact Bool.false_ne_true h1
      · rw [hDx] at h1; exact Bool.false_ne_true h1
      · rw [hDx, hA1x] at h1; exact Bool.false_ne_true h1
      · cases hB with
        | head =>
          dsimp only [bInter] at h2
          rw [hDx] at h2
          exact hA x ⟨hA1x, by simpa using h2⟩
        | tail _ hB' =>
          rcases splitByPair_mem hB' with ⟨E, hE, rfl | rfl⟩
          · dsimp only [bInter] at h2
            cases hEx : E x
            · rw [hEx] at h2; exact Bool.false_ne_true h2
            · exact hD E hE x ⟨hDx, hEx⟩
          · dsimp only [bInter] at h2
            cases hEx : E x
            · rw [hEx] at h2; exact Bool.false_ne_true h2
            · exact hD E hE x ⟨hDx, hEx⟩
    · intro B hB x ⟨h1, h2⟩
      dsimp only [bInter] at h1
      cases hDx : D x
      · rw [hDx] at h1; exact Bool.false_ne_true h1
      · rcases splitByPair_mem hB with ⟨E, hE, rfl | rfl⟩
        · dsimp only [bInter] at h2
          cases hEx : E x
          · rw [hEx] at h2; exact Bool.false_ne_true h2
          · exact hD E hE x ⟨hDx, hEx⟩
        · dsimp only [bInter] at h2
          cases hEx : E x
          · rw [hEx] at h2; exact Bool.false_ne_true h2
          · exact hD E hE x ⟨hDx, hEx⟩

private theorem splitByPair_union {X : Type} (A1 A2 : BSet X) (Ds : List (BSet X)) :
    bEq (bFinUnion (splitByPair A1 A2 Ds)) (bInter (bFinUnion Ds) (bUnion A1 A2)) := by
  induction Ds with
  | nil => intro x; rfl
  | cons D Ds' ih =>
    intro x
    dsimp only [splitByPair, bFinUnion, bUnion, bInter]
    rw [ih x]
    dsimp only [bInter, bUnion]
    cases D x <;> cases bFinUnion Ds' x <;> cases A1 x <;> cases A2 x <;> rfl

private theorem disjoint_stratification_of_constructible {X : Type} (T : DecTopSpace X)
    {S : BSet X} (hS : IsConstructible T S) : HasDisjointStratification T S := by
  rcases hS with ⟨Ls, hLs, hEq⟩
  have hmain : ∀ M : List (BSet X), (∀ L ∈ M, IsLocallyClosed T L) →
      HasDisjointStratification T (bFinUnion M) := by
    intro M hM
    induction M with
    | nil => exact ⟨[], (fun _ h => nomatch h), trivial, bEq_refl bEmpty⟩
    | cons L Ms ih =>
      have hL := hM L (List.Mem.head _)
      rcases ih (fun N hN => hM N (List.Mem.tail _ hN)) with ⟨Ds, hDs_lc, hDs_disj, hDs_eq⟩
      rcases hL with ⟨U, C, hU, hC, hLEq⟩
      let A1 : BSet X := bCompl U
      let A2 : BSet X := bInter U (bCompl C)
      have hA1_lc : IsLocallyClosed T A1 :=
        isLocallyClosed_of_closed T (T.open_ext U (bCompl (bCompl U)) (bEq_symm (bCompl_bCompl U)) hU)
      have hA2_lc : IsLocallyClosed T A2 :=
        isLocallyClosed_of_open T (T.open_inter U (bCompl C) hU hC)
      have hA_disj : ∀ x : X, ¬ (A1 x = true ∧ A2 x = true) := by
        intro x ⟨h1, h2⟩
        dsimp only [A1, A2, bCompl, bInter] at h1 h2
        cases hUx : U x <;> rw [hUx] at h1 h2
        · exact Bool.false_ne_true h2
        · exact Bool.false_ne_true h1
      refine ⟨L :: splitByPair A1 A2 Ds, ?_, ?_, ?_⟩
      · intro B hB
        cases hB with
        | head => exact ⟨U, C, hU, hC, hLEq⟩
        | tail _ hB' =>
          rcases splitByPair_mem hB' with ⟨D, hD, rfl | rfl⟩
          · exact isLocallyClosed_inter T (hDs_lc D hD) hA1_lc
          · exact isLocallyClosed_inter T (hDs_lc D hD) hA2_lc
      · refine ⟨?_, splitByPair_disjoint hA_disj Ds hDs_disj⟩
        intro B hB x ⟨hLx, hBx⟩
        rw [hLEq x] at hLx
        dsimp only [bInter] at hLx
        cases hUx : U x <;> cases hCx : C x <;> rw [hUx, hCx] at hLx
        · exact Bool.false_ne_true hLx
        · exact Bool.false_ne_true hLx
        · exact Bool.false_ne_true hLx
        · rcases splitByPair_mem hB with ⟨D, _, rfl | rfl⟩
          · dsimp only [bInter, A1, bCompl] at hBx
            rw [hUx] at hBx
            cases hDx : D x <;> rw [hDx] at hBx <;> exact Bool.false_ne_true hBx
          · dsimp only [bInter, A2, bCompl] at hBx
            rw [hUx, hCx] at hBx
            cases hDx : D x <;> rw [hDx] at hBx <;> exact Bool.false_ne_true hBx
      · intro x
        dsimp only [bFinUnion, bUnion]
        rw [splitByPair_union A1 A2 Ds x, hDs_eq x]
        dsimp only [bInter, bUnion, A1, A2, bCompl]
        have hLx := hLEq x
        dsimp only [bInter] at hLx
        rw [hLx]
        cases U x <;> cases C x <;> cases bFinUnion Ds x <;> rfl
  rcases hmain Ls hLs with ⟨Ds, hDs_lc, hDs_disj, hDs_eq⟩
  exact ⟨Ds, hDs_lc, hDs_disj, bEq_trans hEq hDs_eq⟩

private theorem boolSubalg_contains_constructible {X : Type} (T : DecTopSpace X)
    (B : BoolSubalg X) (hOpen : ∀ U : BSet X, T.isOpen U → B.mem U)
    {S : BSet X} (hS : IsConstructible T S) : B.mem S := by
  rcases hS with ⟨Ls, hLs, hEq⟩
  have hmain : ∀ M : List (BSet X), (∀ L ∈ M, IsLocallyClosed T L) → B.mem (bFinUnion M) := by
    intro M hM
    induction M with
    | nil => exact B.mem_empty
    | cons L Ms ih =>
      rcases hM L (List.Mem.head _) with ⟨U, C, hU, hC, hLEq⟩
      have hBU : B.mem U := hOpen U hU
      have hBC : B.mem C := B.ext (bCompl (bCompl C)) C (bCompl_bCompl C) (B.mem_compl _ (hOpen _ hC))
      have hBL : B.mem L := B.ext (bInter U C) L (bEq_symm hLEq) (B.mem_inter U C hBU hBC)
      exact B.mem_union L (bFinUnion Ms) hBL (ih (fun N hN => hM N (List.Mem.tail _ hN)))
  exact B.ext (bFinUnion Ls) S (bEq_symm hEq) (hmain Ls hLs)

private theorem pillar1_proof : Pillar1ConstructibleBooleanAlgebra := by
  intro X T
  refine ⟨fun U hU => isConstructible_of_locallyClosed T (isLocallyClosed_of_open T hU),
          fun C hC => isConstructible_of_locallyClosed T (isLocallyClosed_of_closed T hC),
          fun L hL => isConstructible_of_locallyClosed T hL,
          isConstructible_empty T,
          fun _ _ hA hB => isConstructible_union T hA hB,
          fun _ _ hA hB => isConstructible_inter T hA hB,
          fun _ hA => isConstructible_compl T hA,
          fun _ hS => disjoint_stratification_of_constructible T hS,
          fun B hOpen _ hS => boolSubalg_contains_constructible T B hOpen hS⟩

private def patchTopology {X : Type} (T : DecTopSpace X) : DecTopSpace X where
  isOpen := IsConstructible T
  open_ext := fun _ _ h hA => isConstructible_ext T h hA
  open_empty := isConstructible_empty T
  open_univ := isConstructible_of_locallyClosed T (isLocallyClosed_of_open T T.open_univ)
  open_union := fun _ _ hA hB => isConstructible_union T hA hB
  open_inter := fun _ _ hA hB => isConstructible_inter T hA hB

private theorem preimage_bFinUnion {X Y : Type} (f : X → Y) (Ls : List (BSet Y)) :
    bEq (bPreimage f (bFinUnion Ls)) (bFinUnion (Ls.map (fun S => bPreimage f S))) := by
  induction Ls with
  | nil => intro x; rfl
  | cons S Ss ih =>
    intro x
    dsimp only [bPreimage, bFinUnion, bUnion, List.map]
    rw [← ih x]
    rfl

private theorem pillar2_proof : Pillar2AbstractConstructibleSpaceFunctoriality := by
  constructor
  · intro X T
    refine ⟨patchTopology T, fun _ => Iff.rfl,
            fun U hU => isConstructible_of_locallyClosed T (isLocallyClosed_of_open T hU),
            fun S hS => ⟨hS, isConstructible_compl T hS⟩, ?_⟩
    intro S
    constructor
    · intro hS
      let B : BoolSubalg X := {
        mem := IsConstructible T
        ext := fun _ _ h hA => isConstructible_ext T h hA
        mem_empty := isConstructible_empty T
        mem_compl := fun _ hA => isConstructible_compl T hA
        mem_union := fun _ _ hA hB => isConstructible_union T hA hB
        mem_inter := fun _ _ hA hB => isConstructible_inter T hA hB
      }
      exact boolSubalg_contains_constructible (patchTopology T) B (fun _ hU => hU) hS
    · intro hS
      exact isConstructible_of_locallyClosed (patchTopology T)
        (isLocallyClosed_of_open (patchTopology T) hS)
  · intro X Y T1 T2 f S hS
    rcases hS with ⟨Ls, hLs, hEq⟩
    refine ⟨Ls.map (fun L => bPreimage f.toFun L), ?_, ?_⟩
    · intro M hM
      rcases List.mem_map.mp hM with ⟨L, hL, rfl⟩
      rcases hLs L hL with ⟨U, C, hU, hC, hLEq⟩
      refine ⟨bPreimage f.toFun U, bPreimage f.toFun C, f.continuous U hU, ?_, ?_⟩
      · exact f.continuous (bCompl C) hC
      · intro x; exact hLEq (f.toFun x)
    · intro x
      have h1 : bPreimage f.toFun S x = bPreimage f.toFun (bFinUnion Ls) x := hEq (f.toFun x)
      rw [h1, preimage_bFinUnion f.toFun Ls x]

private def rOne : RatQ := rOfInt 1

private def rNeg (x : RatQ) : RatQ :=
  Quot.lift (fun p => Quot.mk ratRel (-p.1, p.2))
    (fun _ _ hp => Quot.sound (by
      dsimp only [ratRel] at hp ⊢
      rw [Int.neg_mul, Int.neg_mul, hp]))
    x

private def rSub (x y : RatQ) : RatQ := rAdd x (rNeg y)

private theorem ratDen_pos (d : Nat) : (0 : Int) < ratDen d := by
  unfold ratDen
  exact Int.ofNat_lt.mpr (Nat.succ_pos d)

private theorem ratDen_mul_sub (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ratDen (a * b - 1) = Int.ofNat a * Int.ofNat b := by
  unfold ratDen
  have h1 : a * b - 1 + 1 = a * b := Nat.sub_add_cancel (Nat.mul_pos ha hb)
  rw [h1]; rfl

private theorem ratRel_refl (p : RatRaw) : ratRel p p := rfl

private theorem ratRel_symm {p q : RatRaw} (h : ratRel p q) : ratRel q p := h.symm

private theorem ratRel_trans {p q r : RatRaw} (h1 : ratRel p q) (h2 : ratRel q r) :
    ratRel p r := by
  dsimp only [ratRel] at *
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (ratDen_pos q.2))
  calc p.1 * ratDen r.2 * ratDen q.2
      = (p.1 * ratDen q.2) * ratDen r.2 := by ac_rfl
    _ = (q.1 * ratDen p.2) * ratDen r.2 := by rw [h1]
    _ = (q.1 * ratDen r.2) * ratDen p.2 := by ac_rfl
    _ = (r.1 * ratDen q.2) * ratDen p.2 := by rw [h2]
    _ = r.1 * ratDen p.2 * ratDen q.2 := by ac_rfl

private theorem ratQ_eq_iff (p q : RatRaw) : Quot.mk ratRel p = Quot.mk ratRel q ↔ ratRel p q := by
  constructor
  · intro h
    let f : RatQ → Prop := Quot.lift (fun r => ratRel p r)
      (fun r₁ r₂ hr => propext ⟨fun hpr => ratRel_trans hpr hr,
                                fun hpr => ratRel_trans hpr (ratRel_symm hr)⟩)
    have hp : f (Quot.mk ratRel p) := ratRel_refl p
    rw [h] at hp
    exact hp
  · exact Quot.sound

private theorem rEqBool_true_iff (x y : RatQ) : rEqBool x y = true ↔ x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      change decide (p.1 * ratDen q.2 = q.1 * ratDen p.2) = true ↔ Quot.mk ratRel p = Quot.mk ratRel q
      rw [decide_eq_true_iff, ratQ_eq_iff]; exact Iff.rfl

private theorem rEqBool_false_iff (x y : RatQ) : rEqBool x y = false ↔ x ≠ y := by
  cases h : rEqBool x y
  · exact ⟨fun _ heq => Bool.false_ne_true (h.symm.trans ((rEqBool_true_iff x y).mpr heq)),
           fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' Bool.false_ne_true.symm,
           fun hne => absurd ((rEqBool_true_iff x y).mp h) hne⟩

private theorem rAdd_comm (x y : RatQ) : rAdd x y = rAdd y x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      apply Quot.sound
      dsimp only [ratRel, ratAddRaw]
      rw [ratDen_mul_sub (p.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
          ratDen_mul_sub (q.2 + 1) (p.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
          Int.add_comm (p.1 * ratDen q.2), Int.mul_comm (Int.ofNat (q.2 + 1))]

private theorem rAdd_assoc (x y z : RatQ) : rAdd (rAdd x y) z = rAdd x (rAdd y z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        apply Quot.sound
        dsimp only [ratRel, ratAddRaw]
        have hpos_pq : 0 < (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hpos_qr : 0 < (q.2 + 1) * (r.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hpq_sub : (p.2 + 1) * (q.2 + 1) - 1 + 1 = (p.2 + 1) * (q.2 + 1) :=
          Nat.sub_add_cancel hpos_pq
        have hqr_sub : (q.2 + 1) * (r.2 + 1) - 1 + 1 = (q.2 + 1) * (r.2 + 1) :=
          Nat.sub_add_cancel hpos_qr
        rw [hpq_sub, hqr_sub,
            ratDen_mul_sub ((p.2 + 1) * (q.2 + 1)) (r.2 + 1) hpos_pq (Nat.succ_pos _),
            ratDen_mul_sub (p.2 + 1) ((q.2 + 1) * (r.2 + 1)) (Nat.succ_pos _) hpos_qr,
            ratDen_mul_sub (p.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
            ratDen_mul_sub (q.2 + 1) (r.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        have hmul_assoc : Int.ofNat ((p.2 + 1) * (q.2 + 1)) * ratDen r.2 =
            ratDen p.2 * Int.ofNat ((q.2 + 1) * (r.2 + 1)) := by
          have h1 : Int.ofNat ((p.2 + 1) * (q.2 + 1)) = ratDen p.2 * ratDen q.2 := rfl
          have h2 : Int.ofNat ((q.2 + 1) * (r.2 + 1)) = ratDen q.2 * ratDen r.2 := rfl
          rw [h1, h2, Int.mul_assoc]
        change ((p.1 * ratDen q.2 + q.1 * ratDen p.2) * ratDen r.2 +
                r.1 * (ratDen p.2 * ratDen q.2)) *
                (ratDen p.2 * Int.ofNat ((q.2 + 1) * (r.2 + 1))) =
               (p.1 * (ratDen q.2 * ratDen r.2) +
                (q.1 * ratDen r.2 + r.1 * ratDen q.2) * ratDen p.2) *
                (Int.ofNat ((p.2 + 1) * (q.2 + 1)) * ratDen r.2)
        rw [hmul_assoc]
        congr 1
        rw [Int.add_mul, Int.add_mul, Int.add_assoc]
        congr 1
        · ac_rfl
        · congr 1 <;> ac_rfl

private theorem rZero_add (x : RatQ) : rAdd rZero x = x := by
  induction x using Quot.ind with
  | _ p =>
    apply Quot.sound
    dsimp only [ratRel, ratAddRaw]
    rw [ratDen_mul_sub 1 (p.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
    change (0 * ratDen p.2 + p.1 * 1) * ratDen p.2 = p.1 * (1 * ratDen p.2)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

private theorem rAdd_zero (x : RatQ) : rAdd x rZero = x := by
  rw [rAdd_comm, rZero_add]

private theorem rAdd_neg (x : RatQ) : rAdd x (rNeg x) = rZero := by
  induction x using Quot.ind with
  | _ p =>
    apply Quot.sound
    dsimp only [ratRel, ratAddRaw]
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

private theorem rMul_comm (x y : RatQ) : rMul x y = rMul y x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      apply Quot.sound
      dsimp only [ratRel, ratMulRaw]
      rw [ratDen_mul_sub (p.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
          ratDen_mul_sub (q.2 + 1) (p.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
      ac_rfl

private theorem rMul_assoc (x y z : RatQ) : rMul (rMul x y) z = rMul x (rMul y z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        apply Quot.sound
        dsimp only [ratRel, ratMulRaw]
        have hpos_pq : 0 < (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hpos_qr : 0 < (q.2 + 1) * (r.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rw [Nat.sub_add_cancel hpos_pq, Nat.sub_add_cancel hpos_qr,
            ratDen_mul_sub ((p.2 + 1) * (q.2 + 1)) (r.2 + 1) hpos_pq (Nat.succ_pos _),
            ratDen_mul_sub (p.2 + 1) ((q.2 + 1) * (r.2 + 1)) (Nat.succ_pos _) hpos_qr]
        have h1 : Int.ofNat ((p.2 + 1) * (q.2 + 1)) = ratDen p.2 * ratDen q.2 := rfl
        have h2 : Int.ofNat ((q.2 + 1) * (r.2 + 1)) = ratDen q.2 * ratDen r.2 := rfl
        rw [h1, h2]; unfold ratDen; ac_rfl

private theorem rOne_mul (x : RatQ) : rMul rOne x = x := by
  induction x using Quot.ind with
  | _ p =>
    apply Quot.sound
    dsimp only [ratRel, ratMulRaw]
    rw [ratDen_mul_sub 1 (p.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
    change (1 * p.1) * ratDen p.2 = p.1 * (1 * ratDen p.2)
    rw [Int.one_mul, Int.one_mul]

private theorem rMul_one (x : RatQ) : rMul x rOne = x := by
  rw [rMul_comm, rOne_mul]

private theorem rZero_mul (x : RatQ) : rMul rZero x = rZero := by
  induction x using Quot.ind with
  | _ p =>
    apply Quot.sound
    dsimp only [ratRel, ratMulRaw]
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

private theorem rMul_zero (x : RatQ) : rMul x rZero = rZero := by
  rw [rMul_comm, rZero_mul]

private theorem rLeft_distrib (x y z : RatQ) : rMul x (rAdd y z) = rAdd (rMul x y) (rMul x z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        apply Quot.sound
        dsimp only [ratRel, ratAddRaw, ratMulRaw]
        have hpq : 0 < (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hpr : 0 < (p.2 + 1) * (r.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hqr : 0 < (q.2 + 1) * (r.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rw [Nat.sub_add_cancel hpq, Nat.sub_add_cancel hpr, Nat.sub_add_cancel hqr,
            ratDen_mul_sub (p.2 + 1) ((q.2 + 1) * (r.2 + 1)) (Nat.succ_pos _) hqr,
            ratDen_mul_sub ((p.2 + 1) * (q.2 + 1)) ((p.2 + 1) * (r.2 + 1)) hpq hpr,
            ratDen_mul_sub (p.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
            ratDen_mul_sub (p.2 + 1) (r.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        have h1 : Int.ofNat ((p.2 + 1) * (q.2 + 1)) = ratDen p.2 * ratDen q.2 := rfl
        have h2 : Int.ofNat ((p.2 + 1) * (r.2 + 1)) = ratDen p.2 * ratDen r.2 := rfl
        have h3 : Int.ofNat ((q.2 + 1) * (r.2 + 1)) = ratDen q.2 * ratDen r.2 := rfl
        rw [h1, h2, h3]
        change p.1 * (q.1 * ratDen r.2 + r.1 * ratDen q.2) *
                ((ratDen p.2 * ratDen q.2) * (ratDen p.2 * ratDen r.2)) =
               (p.1 * q.1 * (ratDen p.2 * ratDen r.2) + p.1 * r.1 * (ratDen p.2 * ratDen q.2)) *
                (ratDen p.2 * (ratDen q.2 * ratDen r.2))
        rw [Int.mul_add, Int.add_mul, Int.add_mul]
        congr 1 <;> ac_rfl

private theorem rRight_distrib (x y z : RatQ) : rMul (rAdd x y) z = rAdd (rMul x z) (rMul y z) := by
  rw [rMul_comm, rLeft_distrib, rMul_comm z x, rMul_comm z y]

private theorem rNeg_mul (x y : RatQ) : rMul (rNeg x) y = rNeg (rMul x y) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      apply Quot.sound
      dsimp only [ratRel, ratMulRaw]
      rw [Int.neg_mul, Int.neg_mul]

private theorem rMul_neg (x y : RatQ) : rMul x (rNeg y) = rNeg (rMul x y) := by
  rw [rMul_comm, rNeg_mul, rMul_comm]

private theorem rOfInt_add (a b : Int) : rOfInt (a + b) = rAdd (rOfInt a) (rOfInt b) := by
  apply Quot.sound
  dsimp only [ratRel, ratAddRaw, ratDen]
  change (a + b) * 1 = (a * 1 + b * 1) * 1
  simp [Int.mul_one]

private theorem rOfInt_neg (a : Int) : rOfInt (-a) = rNeg (rOfInt a) := rfl

private theorem rOfInt_inj {a b : Int} (h : rOfInt a = rOfInt b) : a = b := by
  have hrel := (ratQ_eq_iff _ _).mp h
  dsimp only [ratRel, ratDen] at hrel
  change a * 1 = b * 1 at hrel
  rw [Int.mul_one, Int.mul_one] at hrel
  exact hrel

private theorem rMul_eq_zero {x y : RatQ} (h : rMul x y = rZero) : x = rZero ∨ y = rZero := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      have hrel := (ratQ_eq_iff _ _).mp h
      dsimp only [ratRel, ratMulRaw] at hrel
      change (p.1 * q.1) * 1 = 0 * ratDen ((p.2 + 1) * (q.2 + 1) - 1) at hrel
      rw [Int.mul_one, Int.zero_mul] at hrel
      cases Int.mul_eq_zero.mp hrel with
      | inl hp =>
        left; apply Quot.sound; dsimp only [ratRel]; rw [hp, Int.zero_mul, Int.zero_mul]
      | inr hq =>
        right; apply Quot.sound; dsimp only [ratRel]; rw [hq, Int.zero_mul, Int.zero_mul]

private theorem rInv_exists {x : RatQ} (hx : x ≠ rZero) : ∃ xinv : RatQ, rMul x xinv = rOne := by
  induction x using Quot.ind with
  | _ p =>
    have hpne : p.1 ≠ 0 := by
      intro h0; apply hx; apply Quot.sound; dsimp only [ratRel]; rw [h0, Int.zero_mul, Int.zero_mul]
    have hna_pos : 0 < p.1.natAbs := Int.natAbs_pos.mpr hpne
    have hsub : p.1.natAbs - 1 + 1 = p.1.natAbs := Nat.sub_add_cancel hna_pos
    cases hsign : decide (0 ≤ p.1) with
    | true =>
      have hp0 : 0 ≤ p.1 := of_decide_eq_true hsign
      refine ⟨Quot.mk ratRel (ratDen p.2, p.1.natAbs - 1), ?_⟩
      apply Quot.sound
      dsimp only [ratRel, ratMulRaw]
      rw [ratDen_mul_sub (p.2 + 1) (p.1.natAbs - 1 + 1) (Nat.succ_pos _) (Nat.succ_pos _), hsub]
      change (p.1 * ratDen p.2) * 1 = 1 * (ratDen p.2 * Int.ofNat p.1.natAbs)
      have hna : Int.ofNat p.1.natAbs = p.1 := Int.natAbs_of_nonneg hp0
      rw [hna, Int.mul_one, Int.one_mul, Int.mul_comm]
    | false =>
      have hpneg : 0 ≤ -p.1 := by
        have h := of_decide_eq_false hsign; omega
      refine ⟨Quot.mk ratRel (-ratDen p.2, p.1.natAbs - 1), ?_⟩
      apply Quot.sound
      dsimp only [ratRel, ratMulRaw]
      rw [ratDen_mul_sub (p.2 + 1) (p.1.natAbs - 1 + 1) (Nat.succ_pos _) (Nat.succ_pos _), hsub]
      change (p.1 * -ratDen p.2) * 1 = 1 * (ratDen p.2 * Int.ofNat p.1.natAbs)
      have hna : Int.ofNat p.1.natAbs = -p.1 := by
        rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg hpneg
      rw [hna, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

private abbrev PolyQ := List RatQ

private def evalPolyQ : PolyQ → RatQ → RatQ
  | [], _ => rZero
  | c :: cs, x => rAdd c (rMul x (evalPolyQ cs x))

private def synDivQ (r : RatQ) : PolyQ → PolyQ
  | [] => []
  | [_] => []
  | _ :: c' :: cs => evalPolyQ (c' :: cs) r :: synDivQ r (c' :: cs)

private theorem synDivQ_length (r : RatQ) : ∀ p : PolyQ, (synDivQ r p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs => by
      dsimp only [synDivQ, List.length]
      rw [synDivQ_length r (c' :: cs)]
      dsimp only [List.length]
      omega

private theorem evalPolyQ_synDivQ (r x : RatQ) :
    ∀ p : PolyQ, evalPolyQ p x = rAdd (evalPolyQ p r) (rMul (rSub x r) (evalPolyQ (synDivQ r p) x))
  | [] => by dsimp only [synDivQ, evalPolyQ]; rw [rMul_zero, rAdd_zero]
  | [c] => by dsimp only [synDivQ, evalPolyQ]; rw [rMul_zero, rAdd_zero, rMul_zero, rAdd_zero, rMul_zero, rAdd_zero]
  | c :: c' :: cs => by
      have ih := evalPolyQ_synDivQ r x (c' :: cs)
      change rAdd c (rMul x (evalPolyQ (c' :: cs) x)) =
             rAdd (rAdd c (rMul r (evalPolyQ (c' :: cs) r)))
                  (rMul (rSub x r) (rAdd (evalPolyQ (c' :: cs) r) (rMul x (evalPolyQ (synDivQ r (c' :: cs)) x))))
      rw [ih]
      dsimp only [rSub]
      rw [rLeft_distrib x, rLeft_distrib (rAdd x (rNeg r)), rRight_distrib x (rNeg r),
          rRight_distrib x (rNeg r), rRight_distrib x (rNeg r), rNeg_mul, rNeg_mul, rNeg_mul]
      let A := evalPolyQ (c' :: cs) r
      let B := evalPolyQ (synDivQ r (c' :: cs)) x
      change rAdd c (rAdd (rMul x A) (rMul x (rAdd (rMul x B) (rNeg (rMul r B))))) =
             rAdd (rAdd c (rMul r A))
                  (rAdd (rAdd (rMul x A) (rNeg (rMul r A)))
                        (rAdd (rMul x (rMul x B)) (rNeg (rMul r (rMul x B)))))
      have hB : rMul x (rAdd (rMul x B) (rNeg (rMul r B))) =
          rAdd (rMul x (rMul x B)) (rNeg (rMul r (rMul x B))) := by
        rw [rLeft_distrib, rMul_neg]
        congr 2
        rw [← rMul_assoc, rMul_comm x r, rMul_assoc]
      rw [hB]
      have hA : rAdd (rAdd c (rMul r A)) (rAdd (rMul x A) (rNeg (rMul r A))) =
          rAdd c (rMul x A) := by
        calc rAdd (rAdd c (rMul r A)) (rAdd (rMul x A) (rNeg (rMul r A)))
            = rAdd c (rAdd (rMul r A) (rAdd (rNeg (rMul r A)) (rMul x A))) := by
              rw [rAdd_assoc, rAdd_comm (rMul x A) (rNeg (rMul r A))]
          _ = rAdd c (rAdd (rAdd (rMul r A) (rNeg (rMul r A))) (rMul x A)) := by
              rw [rAdd_assoc]
          _ = rAdd c (rMul x A) := by rw [rAdd_neg, rZero_add]
      rw [← rAdd_assoc (rAdd c (rMul r A)), hA, rAdd_assoc]

private theorem polyQ_eq_zero_of_vanish_pos :
    ∀ (n : Nat) (p : PolyQ), p.length ≤ n →
      (∀ k : Nat, 1 ≤ k → k ≤ n → evalPolyQ p (rOfInt (Int.ofNat k)) = rZero) →
      ∀ x : RatQ, evalPolyQ p x = rZero
  | 0, p, hlen, _, x => by
      cases p with
      | nil => rfl
      | cons _ _ => simp at hlen
  | n + 1, p, hlen, hvan, x => by
      let r := rOfInt (Int.ofNat (n + 1))
      have hr : evalPolyQ p r = rZero := hvan (n + 1) (by omega) (Nat.le_refl _)
      have hq_len : (synDivQ r p).length ≤ n := by rw [synDivQ_length]; omega
      have hq_van : ∀ k : Nat, 1 ≤ k → k ≤ n →
          evalPolyQ (synDivQ r p) (rOfInt (Int.ofNat k)) = rZero := by
        intro k hk1 hkn
        have hfac := evalPolyQ_synDivQ r (rOfInt (Int.ofNat k)) p
        rw [hr, rZero_add, hvan k hk1 (by omega)] at hfac
        cases rMul_eq_zero hfac.symm with
        | inl hsub0 =>
          have hkr : rOfInt (Int.ofNat k) = r := by
            calc rOfInt (Int.ofNat k)
                = rAdd (rOfInt (Int.ofNat k)) rZero := (rAdd_zero _).symm
              _ = rAdd (rOfInt (Int.ofNat k)) (rAdd (rNeg r) r) := by rw [rAdd_comm (rNeg r), rAdd_neg]
              _ = rAdd (rSub (rOfInt (Int.ofNat k)) r) r := (rAdd_assoc _ _ _).symm
              _ = rAdd rZero r := by rw [hsub0]
              _ = r := rZero_add r
          have heq : k = n + 1 := Int.ofNat.inj (rOfInt_inj hkr)
          omega
        | inr hq0 => exact hq0
      have hq0 := polyQ_eq_zero_of_vanish_pos n (synDivQ r p) hq_len hq_van x
      rw [evalPolyQ_synDivQ r x p, hr, hq0, rMul_zero, rAdd_zero]

private theorem evalPoly1_eq_evalPolyQ (p : Poly1) (z : RatQ) :
    evalPoly1 p z = evalPolyQ (p.map rOfInt) z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [evalPoly1, List.map, evalPolyQ]
    rw [ih]

private theorem evalPoly2_eq_evalPolyQ (P : Poly2) (x z : RatQ) :
    evalPoly2 P (x, z) = evalPolyQ (P.map (fun p => evalPoly1 p z)) x := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [evalPoly2, List.map, evalPolyQ]
    rw [ih]

private def poly1Add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: poly1Add as bs

private def poly1Neg (p : Poly1) : Poly1 := p.map (fun c => -c)

private def poly1Scale (k : Int) (p : Poly1) : Poly1 := p.map (fun c => k * c)

private def poly1Mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: as, q => poly1Add (poly1Scale a q) (0 :: poly1Mul as q)

private theorem evalPoly1_add (p q : Poly1) (z : RatQ) :
    evalPoly1 (poly1Add p q) z = rAdd (evalPoly1 p z) (evalPoly1 q z) := by
  induction p generalizing q with
  | nil => dsimp only [poly1Add, evalPoly1]; rw [rZero_add]
  | cons a as ih =>
    cases q with
    | nil => dsimp only [poly1Add, evalPoly1]; rw [rAdd_zero]
    | cons b bs =>
      dsimp only [poly1Add, evalPoly1]
      rw [rOfInt_add, ih bs, rLeft_distrib]
      calc rAdd (rAdd (rOfInt a) (rOfInt b)) (rAdd (rMul z (evalPoly1 as z)) (rMul z (evalPoly1 bs z)))
          = rAdd (rOfInt a) (rAdd (rOfInt b) (rAdd (rMul z (evalPoly1 as z)) (rMul z (evalPoly1 bs z)))) :=
            rAdd_assoc _ _ _
        _ = rAdd (rOfInt a) (rAdd (rMul z (evalPoly1 as z)) (rAdd (rOfInt b) (rMul z (evalPoly1 bs z)))) := by
            congr 1
            rw [← rAdd_assoc, rAdd_comm (rOfInt b), rAdd_assoc]
        _ = rAdd (rAdd (rOfInt a) (rMul z (evalPoly1 as z))) (rAdd (rOfInt b) (rMul z (evalPoly1 bs z))) :=
            (rAdd_assoc _ _ _).symm

private theorem evalPoly1_neg (p : Poly1) (z : RatQ) :
    evalPoly1 (poly1Neg p) z = rNeg (evalPoly1 p z) := by
  induction p with
  | nil =>
    apply Quot.sound; dsimp only [ratRel]; decide
  | cons a as ih =>
    change rAdd (rOfInt (-a)) (rMul z (evalPoly1 (poly1Neg as) z)) = rNeg (rAdd (rOfInt a) (rMul z (evalPoly1 as z)))
    rw [rOfInt_neg, ih, rMul_neg]
    have hneg_add : ∀ u v : RatQ, rAdd (rNeg u) (rNeg v) = rNeg (rAdd u v) := by
      intro u v
      have h : rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v)) = rZero := by
        calc rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v))
            = rAdd u (rAdd v (rAdd (rNeg v) (rNeg u))) := by rw [rAdd_assoc, rAdd_comm (rNeg u)]
          _ = rAdd u (rAdd (rAdd v (rNeg v)) (rNeg u)) := by rw [rAdd_assoc]
          _ = rAdd u (rNeg u) := by rw [rAdd_neg, rZero_add]
          _ = rZero := rAdd_neg u
      calc rAdd (rNeg u) (rNeg v)
          = rAdd (rNeg (rAdd u v)) (rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v))) := by
            rw [← rAdd_assoc, rAdd_comm (rNeg (rAdd u v)), rAdd_neg, rZero_add]
        _ = rNeg (rAdd u v) := by rw [h, rAdd_zero]
    exact hneg_add _ _

private theorem evalPoly1_scale (k : Int) (p : Poly1) (z : RatQ) :
    evalPoly1 (poly1Scale k p) z = rMul (rOfInt k) (evalPoly1 p z) := by
  induction p with
  | nil => dsimp only [poly1Scale, List.map, evalPoly1]; rw [rMul_zero]
  | cons a as ih =>
    change rAdd (rOfInt (k * a)) (rMul z (evalPoly1 (poly1Scale k as) z)) = rMul (rOfInt k) (rAdd (rOfInt a) (rMul z (evalPoly1 as z)))
    have hmul : rOfInt (k * a) = rMul (rOfInt k) (rOfInt a) := by
      apply Quot.sound; simp [ratRel, ratMulRaw, ratDen]
    rw [hmul, ih, rLeft_distrib]
    congr 1
    rw [← rMul_assoc, rMul_comm z (rOfInt k), rMul_assoc]

private theorem evalPoly1_mul (p q : Poly1) (z : RatQ) :
    evalPoly1 (poly1Mul p q) z = rMul (evalPoly1 p z) (evalPoly1 q z) := by
  induction p with
  | nil => dsimp only [poly1Mul, evalPoly1]; rw [rZero_mul]
  | cons a as ih =>
    dsimp only [poly1Mul, evalPoly1]
    rw [evalPoly1_add, evalPoly1_scale]
    dsimp only [evalPoly1]
    change rAdd (rMul (rOfInt a) (evalPoly1 q z)) (rAdd rZero (rMul z (evalPoly1 (poly1Mul as q) z))) = _
    rw [rZero_add, ih, rRight_distrib, rMul_assoc]

private def poly2Add : Poly2 → Poly2 → Poly2
  | [], Q => Q
  | P, [] => P
  | p :: ps, q :: qs => poly1Add p q :: poly2Add ps qs

private def poly2Neg (P : Poly2) : Poly2 := P.map poly1Neg

private def poly2Scale (p : Poly1) (Q : Poly2) : Poly2 := Q.map (poly1Mul p)

private def poly2Mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | p :: ps, Q => poly2Add (poly2Scale p Q) ([] :: poly2Mul ps Q)

private theorem evalPoly2_add (P Q : Poly2) (pt : Aff2) :
    evalPoly2 (poly2Add P Q) pt = rAdd (evalPoly2 P pt) (evalPoly2 Q pt) := by
  rcases pt with ⟨x, z⟩
  induction P generalizing Q with
  | nil => dsimp only [poly2Add, evalPoly2]; rw [rZero_add]
  | cons p ps ih =>
    cases Q with
    | nil => dsimp only [poly2Add, evalPoly2]; rw [rAdd_zero]
    | cons q qs =>
      dsimp only [poly2Add, evalPoly2]
      rw [evalPoly1_add, ih qs, rLeft_distrib]
      calc rAdd (rAdd (evalPoly1 p z) (evalPoly1 q z))
                (rAdd (rMul x (evalPoly2 ps (x, z))) (rMul x (evalPoly2 qs (x, z))))
          = rAdd (evalPoly1 p z)
                (rAdd (evalPoly1 q z) (rAdd (rMul x (evalPoly2 ps (x, z))) (rMul x (evalPoly2 qs (x, z))))) :=
            rAdd_assoc _ _ _
        _ = rAdd (evalPoly1 p z)
                (rAdd (rMul x (evalPoly2 ps (x, z))) (rAdd (evalPoly1 q z) (rMul x (evalPoly2 qs (x, z))))) := by
            congr 1; rw [← rAdd_assoc, rAdd_comm (evalPoly1 q z), rAdd_assoc]
        _ = rAdd (rAdd (evalPoly1 p z) (rMul x (evalPoly2 ps (x, z))))
                (rAdd (evalPoly1 q z) (rMul x (evalPoly2 qs (x, z)))) :=
            (rAdd_assoc _ _ _).symm

private theorem evalPoly2_neg (P : Poly2) (pt : Aff2) :
    evalPoly2 (poly2Neg P) pt = rNeg (evalPoly2 P pt) := by
  rcases pt with ⟨x, z⟩
  induction P with
  | nil => apply Quot.sound; dsimp only [ratRel]; decide
  | cons p ps ih =>
    change rAdd (evalPoly1 (poly1Neg p) z) (rMul x (evalPoly2 (poly2Neg ps) (x, z))) = rNeg (rAdd (evalPoly1 p z) (rMul x (evalPoly2 ps (x, z))))
    rw [evalPoly1_neg, ih, rMul_neg]
    have hneg_add : ∀ u v : RatQ, rAdd (rNeg u) (rNeg v) = rNeg (rAdd u v) := by
      intro u v
      have h : rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v)) = rZero := by
        calc rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v))
            = rAdd u (rAdd v (rAdd (rNeg v) (rNeg u))) := by rw [rAdd_assoc, rAdd_comm (rNeg u)]
          _ = rAdd u (rAdd (rAdd v (rNeg v)) (rNeg u)) := by rw [rAdd_assoc]
          _ = rAdd u (rNeg u) := by rw [rAdd_neg, rZero_add]
          _ = rZero := rAdd_neg u
      calc rAdd (rNeg u) (rNeg v)
          = rAdd (rNeg (rAdd u v)) (rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v))) := by
            rw [← rAdd_assoc, rAdd_comm (rNeg (rAdd u v)), rAdd_neg, rZero_add]
        _ = rNeg (rAdd u v) := by rw [h, rAdd_zero]
    exact hneg_add _ _

private theorem evalPoly2_scale (p : Poly1) (Q : Poly2) (pt : Aff2) :
    evalPoly2 (poly2Scale p Q) pt = rMul (evalPoly1 p pt.2) (evalPoly2 Q pt) := by
  rcases pt with ⟨x, z⟩
  induction Q with
  | nil => dsimp only [poly2Scale, List.map, evalPoly2]; rw [rMul_zero]
  | cons q qs ih =>
    change rAdd (evalPoly1 (poly1Mul p q) z) (rMul x (evalPoly2 (poly2Scale p qs) (x, z))) = rMul (evalPoly1 p z) (rAdd (evalPoly1 q z) (rMul x (evalPoly2 qs (x, z))))
    rw [evalPoly1_mul, ih, rLeft_distrib]
    congr 1
    rw [← rMul_assoc, rMul_comm x (evalPoly1 p z), rMul_assoc]

private theorem evalPoly2_mul (P Q : Poly2) (pt : Aff2) :
    evalPoly2 (poly2Mul P Q) pt = rMul (evalPoly2 P pt) (evalPoly2 Q pt) := by
  rcases pt with ⟨x, z⟩
  induction P with
  | nil => dsimp only [poly2Mul, evalPoly2]; rw [rZero_mul]
  | cons p ps ih =>
    dsimp only [poly2Mul, evalPoly2]
    rw [evalPoly2_add, evalPoly2_scale]
    dsimp only [evalPoly2, evalPoly1]
    rw [rZero_add, ih, rRight_distrib, rMul_assoc]

private theorem zarZeroSet_true_iff (ps : List Poly2) (pt : Aff2) :
    zarZeroSet ps pt = true ↔ ∀ P ∈ ps, evalPoly2 P pt = rZero := by
  unfold zarZeroSet
  rw [List.all_eq_true]
  constructor
  · intro h P hP; exact (rEqBool_true_iff _ _).mp (h P hP)
  · intro h P hP; exact (rEqBool_true_iff _ _).mpr (h P hP)

private theorem isZarClosed_empty : IsZarClosed bEmpty := by
  refine ⟨[[[1]]], fun pt => ?_⟩
  cases h : zarZeroSet [[[1]]] pt
  · rfl
  · have h1 := (zarZeroSet_true_iff [[[1]]] pt).mp h [[1]] (List.Mem.head _)
    dsimp only [evalPoly2, evalPoly1] at h1
    rw [rMul_zero, rAdd_zero, rMul_zero, rAdd_zero] at h1
    exact absurd (rOfInt_inj h1) (by decide)

private theorem isZarClosed_univ : IsZarClosed bUniv :=
  ⟨[], fun _ => rfl⟩

private theorem isZarClosed_inter {A B : BSet Aff2} (hA : IsZarClosed A) (hB : IsZarClosed B) :
    IsZarClosed (bInter A B) := by
  rcases hA with ⟨ps1, h1⟩
  rcases hB with ⟨ps2, h2⟩
  refine ⟨ps1 ++ ps2, fun pt => ?_⟩
  dsimp only [bInter]
  rw [h1 pt, h2 pt]
  cases ha : zarZeroSet ps1 pt <;> cases hb : zarZeroSet ps2 pt
  · symm
    cases hc : zarZeroSet (ps1 ++ ps2) pt
    · rfl
    · have hall := (zarZeroSet_true_iff _ _).mp hc
      have hpa : zarZeroSet ps1 pt = true :=
        (zarZeroSet_true_iff _ _).mpr (fun P hP => hall P (List.mem_append.mpr (Or.inl hP)))
      rw [ha] at hpa; exact absurd hpa Bool.false_ne_true
  · symm
    cases hc : zarZeroSet (ps1 ++ ps2) pt
    · rfl
    · have hall := (zarZeroSet_true_iff _ _).mp hc
      have hpa : zarZeroSet ps1 pt = true :=
        (zarZeroSet_true_iff _ _).mpr (fun P hP => hall P (List.mem_append.mpr (Or.inl hP)))
      rw [ha] at hpa; exact absurd hpa Bool.false_ne_true
  · symm
    cases hc : zarZeroSet (ps1 ++ ps2) pt
    · rfl
    · have hall := (zarZeroSet_true_iff _ _).mp hc
      have hpb : zarZeroSet ps2 pt = true :=
        (zarZeroSet_true_iff _ _).mpr (fun P hP => hall P (List.mem_append.mpr (Or.inr hP)))
      rw [hb] at hpb; exact absurd hpb Bool.false_ne_true
  · symm
    apply (zarZeroSet_true_iff _ _).mpr
    intro P hP
    cases List.mem_append.mp hP with
    | inl hP1 => exact (zarZeroSet_true_iff _ _).mp ha P hP1
    | inr hP2 => exact (zarZeroSet_true_iff _ _).mp hb P hP2

private def poly2PairProds (ps1 ps2 : List Poly2) : List Poly2 :=
  ps1.flatMap (fun P => ps2.map (fun Q => poly2Mul P Q))

private theorem isZarClosed_union {A B : BSet Aff2} (hA : IsZarClosed A) (hB : IsZarClosed B) :
    IsZarClosed (bUnion A B) := by
  rcases hA with ⟨ps1, h1⟩
  rcases hB with ⟨ps2, h2⟩
  refine ⟨poly2PairProds ps1 ps2, fun pt => ?_⟩
  dsimp only [bUnion]
  rw [h1 pt, h2 pt]
  cases ha : zarZeroSet ps1 pt <;> cases hb : zarZeroSet ps2 pt
  · symm
    cases hc : zarZeroSet (poly2PairProds ps1 ps2) pt
    · rfl
    · exfalso
      have hne1 : ∃ P ∈ ps1, evalPoly2 P pt ≠ rZero := by
        have hfalse : ¬ (∀ P ∈ ps1, evalPoly2 P pt = rZero) := fun hall =>
          Bool.false_ne_true (ha.symm.trans ((zarZeroSet_true_iff _ _).mpr hall))
        -- Constructively find the first non-vanishing polynomial in ps1
        clear h1 h2 hc hb
        induction ps1 with
        | nil => exact absurd (fun _ h => nomatch h) hfalse
        | cons P ps ih =>
          cases he : rEqBool (evalPoly2 P pt) rZero with
          | false => exact ⟨P, List.Mem.head _, (rEqBool_false_iff _ _).mp he⟩
          | true =>
            have hP0 := (rEqBool_true_iff _ _).mp he
            have hsub : zarZeroSet ps pt = false := by
              unfold zarZeroSet at ha ⊢
              simp only [List.all_cons, he, Bool.true_and] at ha
              exact ha
            have hsub' : ¬ (∀ Q ∈ ps, evalPoly2 Q pt = rZero) := fun hall =>
              Bool.false_ne_true (hsub.symm.trans ((zarZeroSet_true_iff _ _).mpr hall))
            rcases ih hsub hsub' with ⟨Q, hQ, hQne⟩
            exact ⟨Q, List.Mem.tail _ hQ, hQne⟩
      have hne2 : ∃ Q ∈ ps2, evalPoly2 Q pt ≠ rZero := by
        have hfalse : ¬ (∀ Q ∈ ps2, evalPoly2 Q pt = rZero) := fun hall =>
          Bool.false_ne_true (hb.symm.trans ((zarZeroSet_true_iff _ _).mpr hall))
        clear h1 h2 hc ha hne1
        induction ps2 with
        | nil => exact absurd (fun _ h => nomatch h) hfalse
        | cons Q qs ih =>
          cases he : rEqBool (evalPoly2 Q pt) rZero with
          | false => exact ⟨Q, List.Mem.head _, (rEqBool_false_iff _ _).mp he⟩
          | true =>
            have hsub : zarZeroSet qs pt = false := by
              unfold zarZeroSet at hb ⊢
              simp only [List.all_cons, he, Bool.true_and] at hb
              exact hb
            have hsub' : ¬ (∀ R ∈ qs, evalPoly2 R pt = rZero) := fun hall =>
              Bool.false_ne_true (hsub.symm.trans ((zarZeroSet_true_iff _ _).mpr hall))
            rcases ih hsub hsub' with ⟨R, hR, hRne⟩
            exact ⟨R, List.Mem.tail _ hR, hRne⟩
      rcases hne1 with ⟨P, hP, hPne⟩
      rcases hne2 with ⟨Q, hQ, hQne⟩
      have hmem : poly2Mul P Q ∈ poly2PairProds ps1 ps2 :=
        List.mem_flatMap.mpr ⟨P, hP, List.mem_map.mpr ⟨Q, hQ, rfl⟩⟩
      have hmul0 := (zarZeroSet_true_iff _ _).mp hc (poly2Mul P Q) hmem
      rw [evalPoly2_mul] at hmul0
      cases rMul_eq_zero hmul0 with
      | inl h0 => exact hPne h0
      | inr h0 => exact hQne h0
  · symm
    apply (zarZeroSet_true_iff _ _).mpr
    intro R hR
    rcases List.mem_flatMap.mp hR with ⟨P, _, hR'⟩
    rcases List.mem_map.mp hR' with ⟨Q, hQ, rfl⟩
    rw [evalPoly2_mul, (zarZeroSet_true_iff _ _).mp hb Q hQ, rMul_zero]
  · symm
    apply (zarZeroSet_true_iff _ _).mpr
    intro R hR
    rcases List.mem_flatMap.mp hR with ⟨P, hP, hR'⟩
    rcases List.mem_map.mp hR' with ⟨Q, _, rfl⟩
    rw [evalPoly2_mul, (zarZeroSet_true_iff _ _).mp ha P hP, rZero_mul]
  · symm
    apply (zarZeroSet_true_iff _ _).mpr
    intro R hR
    rcases List.mem_flatMap.mp hR with ⟨P, hP, hR'⟩
    rcases List.mem_map.mp hR' with ⟨Q, _, rfl⟩
    rw [evalPoly2_mul, (zarZeroSet_true_iff _ _).mp ha P hP, rZero_mul]

private def zariskiTop : DecTopSpace Aff2 where
  isOpen := IsZarOpen
  open_ext := fun A B h ⟨ps, hps⟩ =>
    ⟨ps, fun pt => by rw [← hps pt]; dsimp only [bCompl]; rw [h pt]⟩
  open_empty := by
    rcases isZarClosed_univ with ⟨ps, hps⟩
    exact ⟨ps, fun pt => hps pt⟩
  open_univ := by
    rcases isZarClosed_empty with ⟨ps, hps⟩
    exact ⟨ps, fun pt => hps pt⟩
  open_union := fun A B hA hB => by
    rcases isZarClosed_inter hA hB with ⟨ps, hps⟩
    refine ⟨ps, fun pt => ?_⟩
    rw [← hps pt]
    dsimp only [bCompl, bUnion, bInter]
    cases A pt <;> cases B pt <;> rfl
  open_inter := fun A B hA hB => by
    rcases isZarClosed_union hA hB with ⟨ps, hps⟩
    refine ⟨ps, fun pt => ?_⟩
    rw [← hps pt]
    dsimp only [bCompl, bUnion, bInter]
    cases A pt <;> cases B pt <;> rfl

private theorem poly2_vanish_on_blowupImage (P : Poly2)
    (hvan : ∀ pt : Aff2, blowupImage pt = true → evalPoly2 P pt = rZero) :
    ∀ pt : Aff2, evalPoly2 P pt = rZero := by
  intro ⟨x, z⟩
  rw [evalPoly2_eq_evalPolyQ]
  let Q : PolyQ := P.map (fun p => evalPoly1 p z)
  apply polyQ_eq_zero_of_vanish_pos Q.length Q (Nat.le_refl _)
  intro k hk1 _
  rw [← evalPoly2_eq_evalPolyQ]
  apply hvan (rOfInt (Int.ofNat k), z)
  dsimp only [blowupImage]
  have hne : rOfInt (Int.ofNat k) ≠ rZero := fun h => by
    have heq : k = 0 := Int.ofNat.inj (rOfInt_inj h); omega
  rw [(rEqBool_false_iff _ _).mpr hne]; rfl

private theorem blowupImage_exact (pt : Aff2) :
    blowupImage pt = true ↔ ∃ q : Aff2, blowupMap q = pt := by
  rcases pt with ⟨x, z⟩
  constructor
  · intro h
    dsimp only [blowupImage] at h
    cases hx : rEqBool x rZero with
    | false =>
      have hxne : x ≠ rZero := (rEqBool_false_iff _ _).mp hx
      rcases rInv_exists hxne with ⟨xinv, hxinv⟩
      refine ⟨(x, rMul xinv z), ?_⟩
      dsimp only [blowupMap]
      congr 1
      rw [← rMul_assoc, hxinv, rOne_mul]
    | true =>
      rw [hx] at h
      have hx0 : x = rZero := (rEqBool_true_iff _ _).mp hx
      have hz0 : z = rZero := (rEqBool_true_iff _ _).mp (by simpa using h)
      refine ⟨(rZero, rZero), ?_⟩
      dsimp only [blowupMap]
      rw [hx0, hz0, rZero_mul]
  · rintro ⟨⟨qx, qy⟩, heq⟩
    dsimp only [blowupMap] at heq
    have h1 : qx = x := congrArg Prod.fst heq
    have h2 : rMul qx qy = z := congrArg Prod.snd heq
    dsimp only [blowupImage]
    cases hx : rEqBool x rZero with
    | false => rfl
    | true =>
      have hx0 : x = rZero := (rEqBool_true_iff _ _).mp hx
      have hz0 : z = rZero := by rw [← h2, h1, hx0, rZero_mul]
      rw [(rEqBool_true_iff _ _).mpr hz0]; rfl

private theorem blowupImage_stratification : HasDisjointStratification zariskiTop blowupImage := by
  let U : BSet Aff2 := fun pt => !(rEqBool pt.1 rZero)
  let C : BSet Aff2 := fun pt => rEqBool pt.1 rZero && rEqBool pt.2 rZero
  have hU_open : zariskiTop.isOpen U := by
    refine ⟨[[[], [1]]], fun pt => ?_⟩
    dsimp only [bCompl, U, zarZeroSet, List.all, evalPoly2, evalPoly1]
    have h1 : rOfInt 1 = rOne := rfl
    rw [h1, rMul_zero, rAdd_zero, rMul_zero, rAdd_zero, rMul_one, rZero_add, Bool.and_true]
    cases rEqBool pt.1 rZero <;> rfl
  have hC_closed : IsClosed zariskiTop C := by
    refine ⟨[[[], [1]], [[0, 1]]], fun pt => ?_⟩
    dsimp only [bCompl, C, zarZeroSet, List.all, evalPoly2, evalPoly1]
    have h0 : rOfInt 0 = rZero := rfl
    have h1 : rOfInt 1 = rOne := rfl
    rw [h0, h1, rMul_zero, rAdd_zero, rMul_zero, rAdd_zero, rMul_one, rZero_add,
        rMul_one, rZero_add, rAdd_zero, Bool.and_true]
    cases rEqBool pt.1 rZero <;> cases rEqBool pt.2 rZero <;> rfl
  refine ⟨[U, C], ?_, ?_, ?_⟩
  · intro L hL
    cases hL with
    | head => exact isLocallyClosed_of_open zariskiTop hU_open
    | tail _ h1 =>
      cases h1 with
      | head => exact isLocallyClosed_of_closed zariskiTop hC_closed
      | tail _ h2 => nomatch h2
  · refine ⟨?_, (fun _ h => nomatch h), trivial⟩
    intro B hB pt ⟨h1, h2⟩
    cases hB with
    | head =>
      dsimp only [U, C] at h1 h2
      cases hx : rEqBool pt.1 rZero <;> rw [hx] at h1 h2
      · exact Bool.false_ne_true h2
      · exact Bool.false_ne_true h1
    | tail _ h => nomatch h
  · intro pt
    dsimp only [blowupImage, bFinUnion, bUnion, bEmpty, U, C]
    cases rEqBool pt.1 rZero <;> cases rEqBool pt.2 rZero <;> rfl

private theorem blowupImage_not_locallyClosed : ¬ IsLocallyClosed zariskiTop blowupImage := by
  rintro ⟨U, C, hU, hC, hEq⟩
  rcases hC with ⟨cs, hcs⟩

  have hC_all : ∀ pt : Aff2, C pt = true := by
    intro pt
    have hEqC : C pt = zarZeroSet cs pt := by
      have h := hcs pt
      dsimp only [bCompl] at h
      cases hCpt : C pt <;> rw [hCpt] at h <;> exact h
    rw [hEqC]
    apply (zarZeroSet_true_iff cs pt).mpr
    intro P hP
    apply poly2_vanish_on_blowupImage P
    intro q hq
    have hqC : C q = true := by
      have he := hEq q
      rw [hq] at he
      dsimp only [bInter] at he
      cases hCq : C q
      · rw [hCq, Bool.and_false] at he; exact absurd he Bool.false_ne_true.symm
      · rfl
    have hqZ : zarZeroSet cs q = true := by
      have h := hcs q; dsimp only [bCompl] at h; rw [hqC] at h; exact h.symm
    exact (zarZeroSet_true_iff cs q).mp hqZ P hP
  rcases hU with ⟨us, hus⟩
  have h00_in : blowupImage (rZero, rZero) = true := by
    dsimp only [blowupImage]; rw [(rEqBool_true_iff _ _).mpr rfl]; cases rEqBool rZero rZero <;> rfl
  have h00_U : U (rZero, rZero) = true := by
    have he := hEq (rZero, rZero)
    dsimp only [bInter] at he
    rw [h00_in, hC_all (rZero, rZero), Bool.and_true] at he
    exact he.symm
  have h00_Zfalse : zarZeroSet us (rZero, rZero) = false := by
    have h := hus (rZero, rZero)
    dsimp only [bCompl] at h
    rw [h00_U] at h
    exact h.symm
  have hexP : ∃ P ∈ us, evalPoly2 P (rZero, rZero) ≠ rZero := by
    have hfalse : ¬ (∀ P ∈ us, evalPoly2 P (rZero, rZero) = rZero) := fun hall =>
      Bool.false_ne_true (h00_Zfalse.symm.trans ((zarZeroSet_true_iff _ _).mpr hall))
    clear hcs hus hC_all
    induction us with
    | nil => exact absurd (fun _ h => nomatch h) hfalse
    | cons P ps ih =>
      cases he : rEqBool (evalPoly2 P (rZero, rZero)) rZero with
      | false => exact ⟨P, List.Mem.head _, (rEqBool_false_iff _ _).mp he⟩
      | true =>
        have hsub : zarZeroSet ps (rZero, rZero) = false := by
          unfold zarZeroSet at h00_Zfalse ⊢
          simp only [List.all_cons, he, Bool.true_and] at h00_Zfalse
          exact h00_Zfalse
        have hsub' : ¬ (∀ Q ∈ ps, evalPoly2 Q (rZero, rZero) = rZero) := fun hall =>
          Bool.false_ne_true (hsub.symm.trans ((zarZeroSet_true_iff _ _).mpr hall))
        rcases ih hsub hsub' with ⟨Q, hQ, hQne⟩
        exact ⟨Q, List.Mem.tail _ hQ, hQne⟩
  rcases hexP with ⟨P, hP, hPne⟩
  -- For every k ≥ 1, (0, k) ∉ blowupImage, so U (0, k) = false, so evalPoly2 P (0, k) = 0
  have hP0z : ∀ k : Nat, 1 ≤ k → evalPoly2 P (rZero, rOfInt (Int.ofNat k)) = rZero := by
    intro k hk1
    have hnot : blowupImage (rZero, rOfInt (Int.ofNat k)) = false := by
      dsimp only [blowupImage]
      rw [(rEqBool_true_iff _ _).mpr rfl]
      have hkne : rOfInt (Int.ofNat k) ≠ rZero := fun h => by have : k = 0 := Int.ofNat.inj (rOfInt_inj h); omega
      rw [(rEqBool_false_iff _ _).mpr hkne]; rfl
    have hUfalse : U (rZero, rOfInt (Int.ofNat k)) = false := by
      have he := hEq (rZero, rOfInt (Int.ofNat k))
      dsimp only [bInter] at he
      rw [hnot, hC_all, Bool.and_true] at he
      exact he.symm
    have hZtrue : zarZeroSet us (rZero, rOfInt (Int.ofNat k)) = true := by
      have h := hus (rZero, rOfInt (Int.ofNat k))
      dsimp only [bCompl] at h
      rw [hUfalse] at h
      exact h.symm
    exact (zarZeroSet_true_iff us _).mp hZtrue P hP
  cases P with
  | nil => exact hPne rfl
  | cons p ps =>
    have hp0 : evalPoly1 p rZero = rZero := by
      rw [evalPoly1_eq_evalPolyQ]
      apply polyQ_eq_zero_of_vanish_pos (p.map rOfInt).length (p.map rOfInt) (Nat.le_refl _)
      intro k hk1 _
      rw [← evalPoly1_eq_evalPolyQ]
      have hk := hP0z k hk1
      dsimp only [evalPoly2] at hk
      rw [rZero_mul, rAdd_zero] at hk
      exact hk
    apply hPne
    dsimp only [evalPoly2]
    rw [hp0, rZero_mul, rAdd_zero]

private theorem pillar3_proof : Pillar3ChevalleyNonLocallyClosedImage := by
  refine ⟨zariskiTop, fun _ => Iff.rfl, blowupImage_exact, ?_, blowupImage_stratification,
          poly2_vanish_on_blowupImage, blowupImage_not_locallyClosed⟩
  rcases blowupImage_stratification with ⟨Ls, hLs, _, hEq⟩
  exact ⟨Ls, hLs, hEq⟩

private def polyQAdd : PolyQ → PolyQ → PolyQ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => rAdd a b :: polyQAdd as bs

private def polyQNeg (p : PolyQ) : PolyQ := p.map rNeg

private theorem evalPolyQ_add (p q : PolyQ) (t : RatQ) :
    evalPolyQ (polyQAdd p q) t = rAdd (evalPolyQ p t) (evalPolyQ q t) := by
  induction p generalizing q with
  | nil => dsimp only [polyQAdd, evalPolyQ]; rw [rZero_add]
  | cons a as ih =>
    cases q with
    | nil => dsimp only [polyQAdd, evalPolyQ]; rw [rAdd_zero]
    | cons b bs =>
      dsimp only [polyQAdd, evalPolyQ]
      rw [ih bs, rLeft_distrib]
      calc rAdd (rAdd a b) (rAdd (rMul t (evalPolyQ as t)) (rMul t (evalPolyQ bs t)))
          = rAdd a (rAdd b (rAdd (rMul t (evalPolyQ as t)) (rMul t (evalPolyQ bs t)))) :=
            rAdd_assoc _ _ _
        _ = rAdd a (rAdd (rMul t (evalPolyQ as t)) (rAdd b (rMul t (evalPolyQ bs t)))) := by
            congr 1; rw [← rAdd_assoc, rAdd_comm b, rAdd_assoc]
        _ = rAdd (rAdd a (rMul t (evalPolyQ as t))) (rAdd b (rMul t (evalPolyQ bs t))) :=
            (rAdd_assoc _ _ _).symm

private theorem evalPolyQ_neg (p : PolyQ) (t : RatQ) :
    evalPolyQ (polyQNeg p) t = rNeg (evalPolyQ p t) := by
  induction p with
  | nil => apply Quot.sound; dsimp only [ratRel]; decide
  | cons a as ih =>
    change rAdd (rNeg a) (rMul t (evalPolyQ (polyQNeg as) t)) = rNeg (rAdd a (rMul t (evalPolyQ as t)))
    rw [ih, rMul_neg]
    have hneg_add : ∀ u v : RatQ, rAdd (rNeg u) (rNeg v) = rNeg (rAdd u v) := by
      intro u v
      have h : rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v)) = rZero := by
        calc rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v))
            = rAdd u (rAdd v (rAdd (rNeg v) (rNeg u))) := by rw [rAdd_assoc, rAdd_comm (rNeg u)]
          _ = rAdd u (rAdd (rAdd v (rNeg v)) (rNeg u)) := by rw [rAdd_assoc]
          _ = rAdd u (rNeg u) := by rw [rAdd_neg, rZero_add]
          _ = rZero := rAdd_neg u
      calc rAdd (rNeg u) (rNeg v)
          = rAdd (rNeg (rAdd u v)) (rAdd (rAdd u v) (rAdd (rNeg u) (rNeg v))) := by
            rw [← rAdd_assoc, rAdd_comm (rNeg (rAdd u v)), rAdd_neg, rZero_add]
        _ = rNeg (rAdd u v) := by rw [h, rAdd_zero]
    exact hneg_add _ _

private def substNegSq : Poly2 → PolyQ
  | [] => []
  | p :: ps => polyQAdd (p.map rOfInt) (rZero :: rZero :: polyQNeg (substNegSq ps))

private theorem evalPolyQ_substNegSq (P : Poly2) (t : RatQ) :
    evalPolyQ (substNegSq P) t = evalPoly2 P (rNeg (rMul t t), t) := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [substNegSq, evalPoly2]
    rw [evalPolyQ_add, ← evalPoly1_eq_evalPolyQ]
    dsimp only [evalPolyQ]
    rw [evalPolyQ_neg, ih, rZero_add, rMul_neg, rZero_add, rMul_neg, rNeg_mul, rMul_assoc]

private theorem testCurve_eval (pt : Aff2) :
    evalPoly2 testCurvePoly pt = rAdd rOne (rMul pt.1 (rMul pt.2 pt.2)) := by
  dsimp only [testCurvePoly, evalPoly2, evalPoly1]
  change rAdd (rAdd rOne (rMul pt.2 rZero))
              (rMul pt.1 (rAdd (rAdd rZero (rMul pt.2 (rAdd rZero (rMul pt.2 (rAdd rOne (rMul pt.2 rZero))))))
                               (rMul pt.1 rZero))) = _
  rw [rMul_zero, rAdd_zero, rMul_zero, rAdd_zero, rMul_one, rZero_add, rZero_add]

private theorem pillar4_proof : Pillar4ZariskiClosureVsRingedQuotient := by
  refine ⟨?_, ?_, ⟨[testCurvePoly], bEq_refl testCurve⟩, ?_, ?_, ?_, ?_⟩
  · -- (1) Injectivity of pullback f^* on polynomial functions
    intro P Q heq pt
    have hdiff : evalPoly2 (poly2Add P (poly2Neg Q)) pt = rZero := by
      apply poly2_vanish_on_blowupImage
      intro q hq
      rcases (blowupImage_exact q).mp hq with ⟨r, rfl⟩
      rw [evalPoly2_add, evalPoly2_neg, heq r, rAdd_neg]
    rw [evalPoly2_add, evalPoly2_neg] at hdiff
    calc evalPoly2 P pt
        = rAdd (evalPoly2 P pt) rZero := (rAdd_zero _).symm
      _ = rAdd (evalPoly2 P pt) (rAdd (rNeg (evalPoly2 Q pt)) (evalPoly2 Q pt)) := by
          rw [rAdd_comm (rNeg _), rAdd_neg]
      _ = rAdd (rAdd (evalPoly2 P pt) (rNeg (evalPoly2 Q pt))) (evalPoly2 Q pt) :=
          (rAdd_assoc _ _ _).symm
      _ = evalPoly2 Q pt := by rw [hdiff, rZero_add]
  · -- (2) Non-surjectivity: y is not in the image of f^*
    rintro ⟨P, hP⟩
    have h0 := hP (rZero, rZero)
    have h1 := hP (rZero, rOne)
    have hbm : blowupMap (rZero, rZero) = blowupMap (rZero, rOne) := by
      dsimp only [blowupMap]; rw [rZero_mul, rZero_mul]
    rw [hbm] at h0
    have h01 : rZero = rOne := h0.symm.trans h1
    exact absurd (rOfInt_inj h01) (by decide)
  · -- (4) Saturation of testCurve for ~_f
    intro p q hbm
    dsimp only [blowupMap] at hbm
    have h1 : p.1 = q.1 := (Prod.mk.inj hbm).1
    have h2 : rMul p.1 p.2 = rMul q.1 q.2 := (Prod.mk.inj hbm).2
    cases hx : rEqBool p.1 rZero with
    | true =>
      have hp1 : p.1 = rZero := (rEqBool_true_iff _ _).mp hx
      have hq1 : q.1 = rZero := h1.symm.trans hp1
      have hne : rOne ≠ rZero := fun h => absurd (rOfInt_inj h) (by decide)
      have hfp : testCurve p = false := by
        dsimp only [testCurve, zarZeroSet, List.all]
        rw [testCurve_eval, hp1, rZero_mul, rAdd_zero, (rEqBool_false_iff _ _).mpr hne]; rfl
      have hfq : testCurve q = false := by
        dsimp only [testCurve, zarZeroSet, List.all]
        rw [testCurve_eval, hq1, rZero_mul, rAdd_zero, (rEqBool_false_iff _ _).mpr hne]; rfl
      rw [hfp, hfq]
    | false =>
      have hp1ne : p.1 ≠ rZero := (rEqBool_false_iff _ _).mp hx
      rcases rInv_exists hp1ne with ⟨pinv, hpinv⟩
      have hp2q2 : p.2 = q.2 := by
        calc p.2 = rMul rOne p.2 := (rOne_mul _).symm
          _ = rMul (rMul pinv p.1) p.2 := by rw [rMul_comm pinv, hpinv]
          _ = rMul pinv (rMul p.1 p.2) := rMul_assoc _ _ _
          _ = rMul pinv (rMul q.1 q.2) := by rw [h2]
          _ = rMul (rMul pinv p.1) q.2 := by rw [← h1, rMul_assoc]
          _ = q.2 := by rw [rMul_comm pinv, hpinv, rOne_mul]
      have hpq : p = q := by
        cases p; cases q; dsimp only at h1 hp2q2; rw [h1, hp2q2]
      rw [hpq]
  · -- (5) Exact image of testCurve under blowupMap is testCurveImage
    intro ⟨x, z⟩
    constructor
    · intro h
      dsimp only [testCurveImage] at h
      cases hx : rEqBool x rZero with
      | true => rw [hx] at h; exact absurd h Bool.false_ne_true
      | false =>
        rw [hx] at h
        have hxne : x ≠ rZero := (rEqBool_false_iff _ _).mp hx
        have hxz : rAdd x (rMul z z) = rZero := (rEqBool_true_iff _ _).mp (by simpa using h)
        rcases rInv_exists hxne with ⟨xinv, hxinv⟩
        refine ⟨(x, rMul xinv z), ?_, ?_⟩
        · dsimp only [testCurve, zarZeroSet, List.all]
          rw [testCurve_eval]
          have hval : rAdd rOne (rMul x (rMul (rMul xinv z) (rMul xinv z))) = rZero := by
            have hmid : rMul x (rMul (rMul xinv z) (rMul xinv z)) = rMul xinv (rMul z z) := by
              calc rMul x (rMul (rMul xinv z) (rMul xinv z))
                  = rMul (rMul x xinv) (rMul z (rMul xinv z)) := by
                    rw [← rMul_assoc, ← rMul_assoc x xinv z, rMul_assoc (rMul x xinv)]
                _ = rMul z (rMul xinv z) := by rw [hxinv, rOne_mul]
                _ = rMul xinv (rMul z z) := by rw [← rMul_assoc, rMul_comm z xinv, rMul_assoc]
            rw [hmid]
            calc rAdd rOne (rMul xinv (rMul z z))
                = rAdd (rMul xinv x) (rMul xinv (rMul z z)) := by rw [rMul_comm xinv x, hxinv]
              _ = rMul xinv (rAdd x (rMul z z)) := (rLeft_distrib _ _ _).symm
              _ = rZero := by rw [hxz, rMul_zero]
          rw [hval, (rEqBool_true_iff _ _).mpr rfl]; rfl
        · dsimp only [blowupMap]; congr 1; rw [← rMul_assoc, hxinv, rOne_mul]
    · rintro ⟨⟨qx, qy⟩, hqF, hbm⟩
      dsimp only [blowupMap] at hbm
      have h1 : qx = x := congrArg Prod.fst hbm
      have h2 : rMul qx qy = z := congrArg Prod.snd hbm
      have hF0 : rAdd rOne (rMul qx (rMul qy qy)) = rZero := by
        have h := (zarZeroSet_true_iff [testCurvePoly] (qx, qy)).mp hqF testCurvePoly (List.Mem.head _)
        rw [testCurve_eval] at h; exact h
      have hxne : x ≠ rZero := by
        intro hx0
        rw [h1, hx0, rZero_mul, rAdd_zero] at hF0
        exact absurd (rOfInt_inj hF0) (by decide)
      have hxz : rAdd x (rMul z z) = rZero := by
        calc rAdd x (rMul z z)
            = rAdd (rMul x rOne) (rMul (rMul x qy) (rMul x qy)) := by rw [rMul_one, ← h2, h1]
          _ = rAdd (rMul x rOne) (rMul x (rMul x (rMul qy qy))) := by
              congr 1
              calc rMul (rMul x qy) (rMul x qy)
                  = rMul x (rMul qy (rMul x qy)) := rMul_assoc _ _ _
                _ = rMul x (rMul x (rMul qy qy)) := by
                    congr 1; rw [← rMul_assoc, rMul_comm qy x, rMul_assoc]
          _ = rMul x (rAdd rOne (rMul x (rMul qy qy))) := (rLeft_distrib _ _ _).symm
          _ = rZero := by rw [← h1, hF0, rMul_zero]
      dsimp only [testCurveImage]
      rw [(rEqBool_false_iff _ _).mpr hxne, (rEqBool_true_iff _ _).mpr hxz]; rfl
  · -- (6) testCurveImage ⊆ blowupImage
    intro pt h
    dsimp only [testCurveImage, blowupImage] at h ⊢
    cases hx : rEqBool pt.1 rZero
    · simp
    · simp [hx] at h
  · -- (7) Non-closedness of testCurveImage in the subspace Zariski topology on blowupImage
    intro C ⟨cs, hcs⟩ hsub
    refine ⟨?_, ?_, ?_⟩
    · rw [hcs (rZero, rZero)]
      apply (zarZeroSet_true_iff cs (rZero, rZero)).mpr
      intro P hP
      have h0 : evalPolyQ (substNegSq P) rZero = rZero := by
        apply polyQ_eq_zero_of_vanish_pos (substNegSq P).length (substNegSq P) (Nat.le_refl _)
        intro k hk1 _
        rw [evalPolyQ_substNegSq]
        let t := rOfInt (Int.ofNat k)
        let pt : Aff2 := (rNeg (rMul t t), t)
        have htne : t ≠ rZero := fun h => by have : k = 0 := Int.ofNat.inj (rOfInt_inj h); omega
        have hxne : rNeg (rMul t t) ≠ rZero := by
          intro h0
          have htt : rMul t t = rZero := by
            calc rMul t t = rAdd (rMul t t) rZero := (rAdd_zero _).symm
              _ = rAdd (rMul t t) (rNeg (rMul t t)) := by rw [h0]
              _ = rZero := rAdd_neg _
          cases rMul_eq_zero htt with
          | inl h => exact htne h
          | inr h => exact htne h
        have hsum0 : rAdd (rNeg (rMul t t)) (rMul t t) = rZero := by rw [rAdd_comm, rAdd_neg]
        have hpt_in : testCurveImage pt = true := by
          dsimp only [testCurveImage, pt]
          rw [(rEqBool_false_iff _ _).mpr hxne, (rEqBool_true_iff _ _).mpr hsum0]; rfl
        have hpt_C : zarZeroSet cs pt = true := by rw [← hcs pt]; exact hsub pt hpt_in
        exact (zarZeroSet_true_iff cs pt).mp hpt_C P hP
      rw [evalPolyQ_substNegSq] at h0
      have hneg0 : rNeg (rMul rZero rZero) = rZero := by
        rw [rZero_mul]; apply Quot.sound; dsimp only [ratRel]; decide
      rw [hneg0] at h0
      exact h0
    · dsimp only [blowupImage]; rw [(rEqBool_true_iff _ _).mpr rfl]; cases rEqBool rZero rZero <;> rfl
    · dsimp only [testCurveImage]; rw [(rEqBool_true_iff _ _).mpr rfl]; rfl

private theorem patchLaws_proof : PatchLaws := by
  constructor
  · intro X T
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨bUniv, (pillar1_proof X T).1 _ T.open_univ, rfl, fun _ _ => trivial⟩
    · intro _ h
      exact False.elim h
    · intro U V hU hV x hx
      obtain ⟨B, hB, bx, hBU⟩ := hU x hx.1
      obtain ⟨C, hC, cx, hCV⟩ := hV x hx.2
      refine ⟨bInter B C, isConstructible_inter T hB hC, ?_, ?_⟩
      · exact Bool.and_eq_true_iff.mpr ⟨bx, cx⟩
      · intro y hy
        obtain ⟨by', cy⟩ := Bool.and_eq_true_iff.mp hy
        exact ⟨hBU y by', hCV y cy⟩
    · intro A hA x hx
      obtain ⟨U, au, ux⟩ := hx
      obtain ⟨B, hB, bx, hBU⟩ := hA U au x ux
      exact ⟨B, hB, bx, fun y hy => ⟨U, au, hBU y hy⟩⟩
    · intro B hB
      constructor
      · exact fun _ hx => ⟨B, hB, hx, fun _ hy => hy⟩
      · intro x hx
        refine ⟨bCompl B, isConstructible_compl T hB, ?_, ?_⟩
        · cases he : B x with
          | true => exact False.elim (hx he)
          | false => simp only [bCompl, he, Bool.not_false]
        · intro y hy he
          simp [bCompl, he] at hy
  · intro X Y T S f V hV x hx
    obtain ⟨B, hB, bx, hBV⟩ := hV _ hx
    exact ⟨bPreimage f.toFun B, pillar2_proof.2 X Y T S f B hB, bx,
      fun y hy => hBV (f.toFun y) hy⟩

end OMA.S_mo_18780

theorem OMA.solution : type_of% @OMA.S_mo_18780.main :=
  ⟨OMA.S_mo_18780.patchLaws_proof, OMA.S_mo_18780.pillar1_proof,
   OMA.S_mo_18780.pillar2_proof,
   OMA.S_mo_18780.pillar3_proof,
   OMA.S_mo_18780.pillar4_proof⟩
