import OMAStatements.S_mo_340147

/-!
# Proof of MO 340147: Pullbacks of Simple Homotopy Equivalences

Complete first-principles proof of all five parts of `OMA.S_mo_340147.main`:
1. Euler characteristic invariance under formal deformations.
2. Counterexample showing naive pullback of an elementary expansion fails for general maps.
3. Pullback of formal deformations along finite `d`-sheeted coverings.
4. Pullback of formal deformations along product projections `Y × F → Y`.
5. Well-definedness, multiplicativity, and `0`-preservation of the Whitehead group
   transfer `g^! : Wh(G) → Wh(H)` for finite-index subgroups `H ≤ G`.
-/

namespace OMA.P_mo_340147

open OMA.S_mo_340147

/-! ## Section 1: Euler Characteristic Invariance Under Formal Deformations -/

private def dimSign (d : Nat) : Int :=
  if d % 2 = 0 then (1 : Int) else (-1 : Int)

private theorem foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + f hd)]
    omega

private theorem filter_foldl_eq_ite {α : Type} (p : α → Bool) (f : α → Int) (l : List α) :
    (l.filter p).foldl (fun acc x => acc + f x) 0 =
    l.foldl (fun acc x => acc + if p x then f x else 0) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p hd
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      rw [foldl_add_shift, foldl_add_shift (fun x => if p x then f x else 0), ih]

private theorem foldl_sum_diff_two {α : Type} (dec : DecidableEq α) (f : α → Int)
    (p q : α → Bool) (a b : α) (hab : a ≠ b)
    (l : List α) (hnodup : l.Nodup) (ha : a ∈ l) (hb : b ∈ l)
    (hpa : p a = false) (hpb : p b = false)
    (hqa : q a = true) (hqb : q b = true)
    (hrest : ∀ c, c ≠ a → c ≠ b → q c = p c) :
    l.foldl (fun acc x => acc + if q x then f x else 0) 0 =
    l.foldl (fun acc x => acc + if p x then f x else 0) 0 + f a + f b := by
  have hgen : ∀ (l : List α), l.Nodup →
      l.foldl (fun acc x => acc + if q x then f x else 0) 0 =
      l.foldl (fun acc x => acc + if p x then f x else 0) 0 +
        (if a ∈ l then f a else 0) + (if b ∈ l then f b else 0) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [foldl_add_shift (fun x => if q x then f x else 0) tl]
      rw [foldl_add_shift (fun x => if p x then f x else 0) tl]
      rw [ih hnd.2]
      by_cases hda : hd = a
      · subst hda
        have hdb : hd ≠ b := hab
        have hna : hd ∉ tl := hnd.1
        simp only [List.mem_cons, true_or, ↓reduceIte, hna, hqa, hpa, Bool.false_eq_true]
        have hmem_b : (b = hd ∨ b ∈ tl) ↔ b ∈ tl := ⟨fun h => h.resolve_left (Ne.symm hdb), Or.inr⟩
        simp only [hmem_b]
        omega
      · by_cases hdb : hd = b
        · subst hdb
          have hnb : hd ∉ tl := hnd.1
          simp only [List.mem_cons, true_or, ↓reduceIte, hnb, hqb, hpb, Bool.false_eq_true]
          have hmem_a : (a = hd ∨ a ∈ tl) ↔ a ∈ tl := ⟨fun h => h.resolve_left (Ne.symm hda), Or.inr⟩
          simp only [hmem_a]
          omega
        · have hqhd : q hd = p hd := hrest hd hda hdb
          rw [hqhd]
          have hmem_a : (a = hd ∨ a ∈ tl) ↔ a ∈ tl := ⟨fun h => h.resolve_left (Ne.symm hda), Or.inr⟩
          have hmem_b : (b = hd ∨ b ∈ tl) ↔ b ∈ tl := ⟨fun h => h.resolve_left (Ne.symm hdb), Or.inr⟩
          simp only [List.mem_cons]
          simp only [hmem_a, hmem_b]
          omega
  have h := hgen l hnodup
  simp only [ha, hb, ↓reduceIte] at h
  exact h

private theorem eulerChar_elemExpansion (X : CellComplex) (A B : Subcomplex X)
    (h : ElemExpansion X A B) : eulerChar X A = eulerChar X B := by
  rcases h with ⟨a, b, ha, hb, hdim, _, _, _, hB⟩
  have hab : a ≠ b := fun heq => by rw [heq] at hdim; omega
  change List.foldl (fun acc c => acc + dimSign (X.dim c)) 0 (X.enum.filter A.mem) =
         List.foldl (fun acc c => acc + dimSign (X.dim c)) 0 (X.enum.filter B.mem)
  rw [filter_foldl_eq_ite A.mem (fun c => dimSign (X.dim c)) X.enum]
  rw [filter_foldl_eq_ite B.mem (fun c => dimSign (X.dim c)) X.enum]
  have hBa : B.mem a = true := by
    rw [hB a]
    have h1 : @decide (a = a) (X.decEq a a) = true := by
      simp only [decide_eq_true_eq]
    rw [h1]
    simp
  have hBb : B.mem b = true := by
    rw [hB b]
    have h1 : @decide (b = b) (X.decEq b b) = true := by
      simp only [decide_eq_true_eq]
    rw [h1]
    simp
  have hrest : ∀ c, c ≠ a → c ≠ b → B.mem c = A.mem c := by
    intro c hca hcb
    rw [hB c]
    have h1 : @decide (c = a) (X.decEq c a) = false := by
      simp only [decide_eq_false_iff_not]; exact hca
    have h2 : @decide (c = b) (X.decEq c b) = false := by
      simp only [decide_eq_false_iff_not]; exact hcb
    rw [h1, h2]
    simp
  have hsum := foldl_sum_diff_two X.decEq (fun c => dimSign (X.dim c))
    A.mem B.mem a b hab X.enum X.enum_nodup
    (X.enum_complete a) (X.enum_complete b) ha hb hBa hBb hrest
  have hsign : dimSign (X.dim a) + dimSign (X.dim b) = 0 := by
    rw [hdim]
    simp only [dimSign]
    by_cases he : X.dim a % 2 = 0
    · have ho : (X.dim a + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have he' : (X.dim a + 1) % 2 = 0 := by omega
      simp [he, he']
  rw [hsum]
  omega

private theorem part1_eulerChar_invariant (X : CellComplex) (A B : Subcomplex X)
    (h : FormalDeformation X A B) : eulerChar X A = eulerChar X B := by
  induction h with
  | refl _ => rfl
  | step hstep _ ih =>
    rcases hstep with hexp | hcol
    · exact (eulerChar_elemExpansion X _ _ hexp).trans ih
    · exact (eulerChar_elemExpansion X _ _ hcol).symm.trans ih

/-! ## Section 2: Counterexample to Naive Pullback of Elementary Expansions -/

private theorem part2_counterexample :
    ElemExpansion intervalComplex leftVertexSub (fullSub intervalComplex) ∧
    ¬ FormalDeformation pointComplex
        (pullbackSub rightVertexIncl leftVertexSub)
        (pullbackSub rightVertexIncl (fullSub intervalComplex)) := by
  constructor
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, rfl, rfl, rfl, Or.inr rfl, ?_, ?_, ?_⟩
    · intro c _ hne2 hne1
      match c with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd rfl hne1
      | ⟨2, _⟩ => exact absurd rfl hne2
    · intro c hface hne1
      rcases hface with rfl | h12
      · exact absurd rfl hne1
      · exact absurd h12 (by decide)
    · intro c
      match c with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
  · intro hdef
    have hchi := part1_eulerChar_invariant pointComplex _ _ hdef
    have h0 : eulerChar pointComplex (pullbackSub rightVertexIncl leftVertexSub) = 0 := rfl
    have h1 : eulerChar pointComplex (pullbackSub rightVertexIncl (fullSub intervalComplex)) = 1 := rfl
    rw [h0, h1] at hchi
    omega

/-! ## Section 3: Formal Deformation Transitivity, Symmetry, and Finite Coverings -/

private theorem formalDeformation_trans {X : CellComplex} {A B C : Subcomplex X}
    (h₁ : FormalDeformation X A B) (h₂ : FormalDeformation X B C) :
    FormalDeformation X A C := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact FormalDeformation.step hs (ih h₂)

private theorem formalDeformation_symm {X : CellComplex} {A B : Subcomplex X}
    (h : FormalDeformation X A B) : FormalDeformation X B A := by
  induction h with
  | refl A => exact FormalDeformation.refl A
  | @step A' B' C' hs _ ih =>
    have hrev : ElemStep X B' A' := by
      rcases hs with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    exact formalDeformation_trans ih (FormalDeformation.step hrev (FormalDeformation.refl A'))

private theorem subcomplex_ext {X : CellComplex} {A B : Subcomplex X}
    (h : ∀ c, A.mem c = B.mem c) : A = B := by
  cases A; cases B
  simp only [Subcomplex.mk.injEq]
  funext c
  exact h c

private theorem pullback_elemExpansion_covering {Z Y : CellComplex} {d : Nat} {g : CellMap Z Y}
    (cov : FiniteCovering d g) (A B : Subcomplex Y) (hexp : ElemExpansion Y A B) :
    FormalDeformation Z (pullbackSub g A) (pullbackSub g B) := by
  rcases hexp with ⟨a, b, ha, hb, hdim, hfab, hfacesB, hfacesA, hB⟩
  have hab : a ≠ b := fun heq => by rw [heq] at hdim; omega
  -- For each sheet k : Fin d, b_k is the k-th lift of b, and a_k is the unique face of b_k over a
  let bk : Fin d → Z.cells := fun k => (cov.fiber b k).val
  have hgbk : ∀ k : Fin d, g.toFun (bk k) = b := fun k => (cov.fiber b k).property
  have hbk_inj : ∀ k₁ k₂ : Fin d, bk k₁ = bk k₂ → k₁ = k₂ := by
    intro k₁ k₂ heq
    have hsub : cov.fiber b k₁ = cov.fiber b k₂ := Subtype.ext heq
    have hinv := congrArg (cov.fiberInv b) hsub
    rw [cov.fiber_left_inv, cov.fiber_left_inv] at hinv
    exact hinv
  -- Every z with g z = b is bk k for k = cov.fiberInv b ⟨z, hz⟩
  have hbk_surj : ∀ z : Z.cells, g.toFun z = b → ∃ k : Fin d, bk k = z := by
    intro z hz
    refine ⟨cov.fiberInv b ⟨z, hz⟩, ?_⟩
    exact congrArg Subtype.val (cov.fiber_right_inv b ⟨z, hz⟩)
  -- Define a_k as the unique cell over a which is a face of b_k
  -- We avoid Classical.choose by extracting from unique_face_lift via the fiber of a!
  -- Wait: for each k, is there a unique j : Fin d such that Z.face (cov.fiber a j).val (bk k)?
  -- YES! And Fin d is finite, so we can find it constructively using List.finRange!
  let isPaired (k : Fin d) (z : Z.cells) : Bool :=
    @decide (g.toFun z = a) (Y.decEq (g.toFun z) a) &&
    @decide (Z.face z (bk k)) (Z.decFace z (bk k))
  have hpair_exists : ∀ k : Fin d,
      ∃ z : Z.cells, (Z.face z (bk k) ∧ g.toFun z = a) ∧
        ∀ w : Z.cells, Z.face w (bk k) → g.toFun w = a → w = z := by
    intro k
    exact cov.unique_face_lift (bk k) a (by rw [hgbk k]; exact hfab)
  -- For any z : Z.cells with g z = a, there is a unique sheet k : Fin d such that Z.face z (bk k)
  have hsheet_of_a : ∀ z : Z.cells, g.toFun z = a →
      ∃ k : Fin d, Z.face z (bk k) ∧ ∀ k' : Fin d, Z.face z (bk k') → k' = k := by
    intro z hz
    rcases cov.unique_coface_lift z b (by rw [hz]; exact hfab) with ⟨w, ⟨hzw, hgw⟩, huniq⟩
    rcases hbk_surj w hgw with ⟨k, hbk_eq⟩
    refine ⟨k, hbk_eq.symm ▸ hzw, ?_⟩
    intro k' hzk'
    have heqw : bk k' = w := huniq (bk k') hzk' (hgbk k')
    exact hbk_inj k' k (heqw.trans hbk_eq.symm)
  -- Decidable membership in stage m (0 ≤ m ≤ d):
  -- z is in stage m iff A.mem (g z) = true OR (g z = b ∧ sheet(z) < m) OR (g z = a ∧ coface_sheet(z) < m)
  let inStage (m : Nat) (z : Z.cells) : Bool :=
    A.mem (g.toFun z) ||
    (@dite _ (g.toFun z = b) (Y.decEq (g.toFun z) b)
      (fun hzb => decide ((cov.fiberInv b ⟨z, hzb⟩).val < m))
      (fun _ => false)) ||
    ((List.finRange d).any fun k =>
      decide (k.val < m) && isPaired k z)
  -- Characterize inStage m z = true
  have hinStage_iff : ∀ (m : Nat) (z : Z.cells),
      inStage m z = true ↔
      A.mem (g.toFun z) = true ∨
      (∃ k : Fin d, k.val < m ∧ z = bk k) ∨
      (∃ k : Fin d, k.val < m ∧ g.toFun z = a ∧ Z.face z (bk k)) := by
    intro m z
    simp only [inStage, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((hA | hBcase) | ⟨k, hk, hpair⟩)
      · exact Or.inl hA
      · split at hBcase
        · rename_i hzb
          simp only [decide_eq_true_eq] at hBcase
          refine Or.inr (Or.inl ⟨cov.fiberInv b ⟨z, hzb⟩, hBcase, ?_⟩)
          exact (congrArg Subtype.val (cov.fiber_right_inv b ⟨z, hzb⟩)).symm
        · exact absurd hBcase Bool.false_ne_true
      · simp only [isPaired, Bool.and_eq_true, decide_eq_true_eq] at hpair
        exact Or.inr (Or.inr ⟨k, hk, hpair.1, hpair.2⟩)
    · rintro (hA | ⟨k, hk, rfl⟩ | ⟨k, hk, hza, hfz⟩)
      · exact Or.inl (Or.inl hA)
      · left; right
        rw [dif_pos (hgbk k)]
        simp only [decide_eq_true_eq]
        have hsub : (⟨bk k, hgbk k⟩ : { z : Z.cells // g.toFun z = b }) = cov.fiber b k := rfl
        rw [hsub, cov.fiber_left_inv]
        exact hk
      · right
        refine ⟨k, hk, ?_⟩
        simp only [isPaired, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hza, hfz⟩
  -- Each stage m is a valid subcomplex of Z
  let stageSub (m : Nat) : Subcomplex Z :=
    { mem := inStage m
      closed := by
        intro x y hy hxy
        rw [hinStage_iff] at hy ⊢
        rcases hy with hA | ⟨k, hk, rfl⟩ | ⟨k, hk, hya, hfyk⟩
        · exact Or.inl (A.closed hA (g.map_face hxy))
        · by_cases hgx : g.toFun x = b
          · have hxb : x = bk k := by
              rcases cov.unique_face_lift (bk k) b (by rw [hgbk k]; exact Y.face_refl b) with
                ⟨_, _, huniq⟩
              have h1 := huniq x hxy hgx
              have h2 := huniq (bk k) (Z.face_refl (bk k)) (hgbk k)
              exact h1.trans h2.symm
            exact Or.inr (Or.inl ⟨k, hk, hxb⟩)
          · by_cases hgxa : g.toFun x = a
            · exact Or.inr (Or.inr ⟨k, hk, hgxa, hxy⟩)
            · have hf : Y.face (g.toFun x) b := by
                rw [← hgbk k]; exact g.map_face hxy
              exact Or.inl (hfacesB (g.toFun x) hf hgx hgxa)
        · by_cases hgxa : g.toFun x = a
          · have hxy_eq : x = y := by
              rcases cov.unique_face_lift y a (by rw [hya]; exact Y.face_refl a) with
                ⟨_, _, huniq⟩
              exact (huniq x hxy hgxa).trans (huniq y (Z.face_refl y) hya).symm
            rw [hxy_eq]
            exact Or.inr (Or.inr ⟨k, hk, hya, hfyk⟩)
          · have hf : Y.face (g.toFun x) a := by
              rw [← hya]; exact g.map_face hxy
            exact Or.inl (hfacesA (g.toFun x) hf hgxa) }
  -- Stage 0 equals pullbackSub g A
  have hstage0 : stageSub 0 = pullbackSub g A := by
    apply subcomplex_ext
    intro z
    cases h1 : (stageSub 0).mem z <;> cases h2 : (pullbackSub g A).mem z
    · rfl
    · exfalso
      have : (stageSub 0).mem z = true := (hinStage_iff 0 z).mpr (Or.inl h2)
      rw [h1] at this; exact Bool.false_ne_true this
    · exfalso
      have h := (hinStage_iff 0 z).mp h1
      rcases h with hA | ⟨k, hk, _⟩ | ⟨k, hk, _, _⟩
      · exact Bool.false_ne_true (h2.symm.trans hA)
      · omega
      · omega
    · rfl
  -- Stage d equals pullbackSub g B
  have hstaged : stageSub d = pullbackSub g B := by
    apply subcomplex_ext
    intro z
    have hBz : (pullbackSub g B).mem z = true ↔
        A.mem (g.toFun z) = true ∨ g.toFun z = a ∨ g.toFun z = b := by
      simp only [pullbackSub, hB, Bool.or_eq_true, decide_eq_true_eq]
      exact or_assoc
    cases h1 : (stageSub d).mem z <;> cases h2 : (pullbackSub g B).mem z
    · rfl
    · exfalso
      have h := hBz.mp h2
      have hst : (stageSub d).mem z = true := by
        rw [hinStage_iff]
        rcases h with hA | hza | hzb
        · exact Or.inl hA
        · rcases hsheet_of_a z hza with ⟨k, hzk, _⟩
          exact Or.inr (Or.inr ⟨k, k.isLt, hza, hzk⟩)
        · rcases hbk_surj z hzb with ⟨k, hbk_eq⟩
          exact Or.inr (Or.inl ⟨k, k.isLt, hbk_eq.symm⟩)
      rw [h1] at hst; exact Bool.false_ne_true hst
    · exfalso
      have h := (hinStage_iff d z).mp h1
      have hpb : (pullbackSub g B).mem z = true := by
        rw [hBz]
        rcases h with hA | ⟨k, _, rfl⟩ | ⟨k, _, hza, _⟩
        · exact Or.inl hA
        · exact Or.inr (Or.inr (hgbk k))
        · exact Or.inr (Or.inl hza)
      rw [h2] at hpb; exact Bool.false_ne_true hpb
    · rfl
  -- Step from stage m to stage (m + 1) is an elementary expansion for m < d
  have hstep : ∀ (m : Nat) (hm : m < d), ElemExpansion Z (stageSub m) (stageSub (m + 1)) := by
    intro m hm
    let km : Fin d := ⟨m, hm⟩
    rcases hpair_exists km with ⟨am, ⟨hfam, hgam⟩, huniq_am⟩
    refine ⟨am, bk km, ?_, ?_, ?_, hfam, ?_, ?_, ?_⟩
    · -- stageSub m .mem am = false
      cases hmem : (stageSub m).mem am
      · rfl
      · exfalso
        have h := (hinStage_iff m am).mp hmem
        rcases h with hA | ⟨k, _, heq⟩ | ⟨k, hk, _, hfk⟩
        · rw [hgam, ha] at hA; exact Bool.false_ne_true hA
        · have : a = b := hgam.symm.trans (congrArg g.toFun heq |>.trans (hgbk k))
          exact hab this
        · rcases hsheet_of_a am hgam with ⟨k0, _, huniq_k⟩
          have hk1 : k = k0 := huniq_k k hfk
          have hk2 : km = k0 := huniq_k km hfam
          have : k = km := hk1.trans hk2.symm
          subst this
          simp only [km] at hk; omega
    · -- stageSub m .mem (bk km) = false
      cases hmem : (stageSub m).mem (bk km)
      · rfl
      · exfalso
        have h := (hinStage_iff m (bk km)).mp hmem
        rcases h with hA | ⟨k, hk, heq⟩ | ⟨k, _, hga, _⟩
        · rw [hgbk km, hb] at hA; exact Bool.false_ne_true hA
        · have : km = k := hbk_inj km k heq
          subst this; simp only [km] at hk; omega
        · exact hab (hga.symm.trans (hgbk km))
    · -- Z.dim (bk km) = Z.dim am + 1
      rw [← g.map_dim (bk km), ← g.map_dim am, hgbk km, hgam, hdim]
    · -- proper faces of bk km other than am are in stageSub m
      intro c hfcb hneb hnea
      rw [hinStage_iff]
      left
      have hgb : g.toFun c ≠ b := by
        intro hcb
        rcases cov.unique_face_lift (bk km) b (by rw [hgbk km]; exact Y.face_refl b) with
          ⟨_, _, huniq⟩
        exact hneb ((huniq c hfcb hcb).trans (huniq (bk km) (Z.face_refl _) (hgbk km)).symm)
      have hga : g.toFun c ≠ a := by
        intro hca
        exact hnea (huniq_am c hfcb hca)
      have hfY : Y.face (g.toFun c) b := by rw [← hgbk km]; exact g.map_face hfcb
      exact hfacesB (g.toFun c) hfY hgb hga
    · -- proper faces of am are in stageSub m
      intro c hfca hnea
      rw [hinStage_iff]
      left
      have hga : g.toFun c ≠ a := by
        intro hca
        rcases cov.unique_face_lift am a (by rw [hgam]; exact Y.face_refl a) with
          ⟨_, _, huniq⟩
        exact hnea ((huniq c hfca hca).trans (huniq am (Z.face_refl _) hgam).symm)
      have hfY : Y.face (g.toFun c) a := by rw [← hgam]; exact g.map_face hfca
      exact hfacesA (g.toFun c) hfY hga
    · -- stageSub (m + 1) .mem c = stageSub m .mem c || (c = am) || (c = bk km)
      intro c
      have hlhs := hinStage_iff (m + 1) c
      have hrhs := hinStage_iff m c
      cases h1 : (stageSub (m + 1)).mem c <;>
      cases h2 : ((stageSub m).mem c || @decide (c = am) (Z.decEq c am) ||
                  @decide (c = bk km) (Z.decEq c (bk km)))
      · rfl
      · exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        have htrue : (stageSub (m + 1)).mem c = true := by
          rw [hlhs]
          rcases h2 with (hsm | rfl) | rfl
          · rcases hrhs.mp hsm with hA | ⟨k, hk, hck⟩ | ⟨k, hk, hca, hfk⟩
            · exact Or.inl hA
            · exact Or.inr (Or.inl ⟨k, by omega, hck⟩)
            · exact Or.inr (Or.inr ⟨k, by omega, hca, hfk⟩)
          · exact Or.inr (Or.inr ⟨km, by simp only [km]; omega, hgam, hfam⟩)
          · exact Or.inr (Or.inl ⟨km, by simp only [km]; omega, rfl⟩)
        rw [h1] at htrue; exact Bool.false_ne_true htrue
      · exfalso
        have htrue : ((stageSub m).mem c || @decide (c = am) (Z.decEq c am) ||
                      @decide (c = bk km) (Z.decEq c (bk km))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rcases hlhs.mp h1 with hA | ⟨k, hk, hck⟩ | ⟨k, hk, hca, hfk⟩
          · exact Or.inl (Or.inl (hrhs.mpr (Or.inl hA)))
          · by_cases hkm : k.val < m
            · exact Or.inl (Or.inl (hrhs.mpr (Or.inr (Or.inl ⟨k, hkm, hck⟩))))
            · have hk_eq : k = km := Fin.ext (by simp only [km]; omega)
              subst hk_eq
              exact Or.inr hck
          · by_cases hkm : k.val < m
            · exact Or.inl (Or.inl (hrhs.mpr (Or.inr (Or.inr ⟨k, hkm, hca, hfk⟩))))
            · have hk_eq : k = km := Fin.ext (by simp only [km]; omega)
              subst hk_eq
              exact Or.inl (Or.inr (huniq_am c hfk hca))
        rw [h2] at htrue; exact Bool.false_ne_true htrue
      · rfl
  -- Compose the d elementary expansions from stage 0 to stage d
  have hchain : ∀ (m : Nat), m ≤ d → FormalDeformation Z (stageSub 0) (stageSub m) := by
    intro m
    induction m with
    | zero => intro _; exact FormalDeformation.refl (stageSub 0)
    | succ m ih =>
      intro hm
      exact formalDeformation_trans (ih (by omega))
        (FormalDeformation.step (Or.inl (hstep m (by omega))) (FormalDeformation.refl _))
  rw [← hstage0, ← hstaged]
  exact hchain d (Nat.le_refl d)

private theorem part3_covering_pullback {Z Y : CellComplex} {d : Nat} {g : CellMap Z Y}
    (cov : FiniteCovering d g) (A B : Subcomplex Y) (h : FormalDeformation Y A B) :
    FormalDeformation Z (pullbackSub g A) (pullbackSub g B) := by
  induction h with
  | refl A => exact FormalDeformation.refl (pullbackSub g A)
  | step hs _ ih =>
    rcases hs with hexp | hcol
    · exact formalDeformation_trans (pullback_elemExpansion_covering cov _ _ hexp) ih
    · exact formalDeformation_trans
        (formalDeformation_symm (pullback_elemExpansion_covering cov _ _ hcol)) ih

/-! ## Section 4: Pullback of Formal Deformations Along Products `Y × F → Y` -/

private def insertByDim (F : CellComplex) (x : F.cells) : List F.cells → List F.cells
  | [] => [x]
  | y :: ys => if F.dim x ≤ F.dim y then x :: y :: ys else y :: insertByDim F x ys

private def sortByDim (F : CellComplex) : List F.cells → List F.cells
  | [] => []
  | x :: xs => insertByDim F x (sortByDim F xs)

private theorem mem_insertByDim (F : CellComplex) (x y : F.cells) (l : List F.cells) :
    y ∈ insertByDim F x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertByDim]
  | cons hd tl ih =>
    simp only [insertByDim]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h1 | h2 | h3)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)
      · rintro (h1 | h2 | h3)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)

private theorem mem_sortByDim (F : CellComplex) (x : F.cells) (l : List F.cells) :
    x ∈ sortByDim F l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortByDim]
  | cons hd tl ih =>
    simp only [sortByDim, mem_insertByDim, List.mem_cons, ih]

private theorem nodup_insertByDim (F : CellComplex) (x : F.cells) (l : List F.cells)
    (hx : x ∉ l) (hl : l.Nodup) : (insertByDim F x l).Nodup := by
  induction l with
  | nil => simp [insertByDim]
  | cons hd tl ih =>
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons, not_or] at hx
    simp only [insertByDim]
    split
    · rw [List.nodup_cons]
      exact ⟨by simp [List.mem_cons, hx.1, hx.2], List.nodup_cons.mpr hl⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ih hx.2 hl.2⟩
      rw [mem_insertByDim]
      rintro (heq | hmem)
      · exact hx.1 heq.symm
      · exact hl.1 hmem

private theorem nodup_sortByDim (F : CellComplex) (l : List F.cells) (hl : l.Nodup) :
    (sortByDim F l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rw [List.nodup_cons] at hl
    exact nodup_insertByDim F hd (sortByDim F tl)
      (fun h => hl.1 ((mem_sortByDim F hd tl).mp h)) (ih hl.2)

private def isDimSorted (F : CellComplex) : List F.cells → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, F.dim x ≤ F.dim y) ∧ isDimSorted F xs

private theorem sorted_insertByDim (F : CellComplex) (x : F.cells) (l : List F.cells)
    (hl : isDimSorted F l) : isDimSorted F (insertByDim F x l) := by
  induction l with
  | nil => exact ⟨fun _ h => absurd h (List.not_mem_nil), trivial⟩
  | cons hd tl ih =>
    rcases hl with ⟨hhd, htl⟩
    simp only [insertByDim]
    split
    · rename_i hle
      refine ⟨?_, hhd, htl⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hytl
      · exact hle
      · exact Nat.le_trans hle (hhd y hytl)
    · rename_i hgt
      refine ⟨?_, ih htl⟩
      intro y hy
      rw [mem_insertByDim] at hy
      rcases hy with rfl | hytl
      · omega
      · exact hhd y hytl

private theorem sorted_sortByDim (F : CellComplex) (l : List F.cells) :
    isDimSorted F (sortByDim F l) := by
  induction l with
  | nil => trivial
  | cons hd tl ih => exact sorted_insertByDim F hd (sortByDim F tl) ih

private theorem sorted_index_lt {F : CellComplex} {l : List F.cells} (hs : isDimSorted F l)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (hdim : F.dim (l[i]'hi) < F.dim (l[j]'hj)) : i < j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    rcases hs with ⟨hhd, htl⟩
    cases i with
    | zero =>
      cases j with
      | zero => simp at hdim
      | succ j' => omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hdim
        have hmem : tl[i']'(by simp at hi; omega) ∈ tl := List.getElem_mem _
        have hle := hhd _ hmem
        omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hdim
        have hlt := ih htl (by simp at hi; omega) (by simp at hj; omega) hdim
        omega

private theorem elem_in_take_iff {α : Type} (l : List α) (k : Nat) (x : α) :
    x ∈ l.take k ↔ ∃ i : Nat, ∃ hi : i < l.length, i < k ∧ l[i]'hi = x := by
  induction l generalizing k with
  | nil => simp
  | cons hd tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hik, hget⟩)
        · exact ⟨0, by simp, by omega, rfl⟩
        · exact ⟨i + 1, by simp; omega, by omega, hget⟩
      · rintro ⟨i, hi, hik, hget⟩
        cases i with
        | zero => exact Or.inl hget.symm
        | succ i' => exact Or.inr ⟨i', by simp at hi; omega, by omega, hget⟩

private theorem prod_elemExpansion (Y F : CellComplex) (A B : Subcomplex Y)
    (hexp : ElemExpansion Y A B) :
    FormalDeformation (prodComplex Y F) (prodSub Y F A) (prodSub Y F B) := by
  rcases hexp with ⟨a, b, ha, hb, hdim, hfab, hfacesB, hfacesA, hB⟩
  have hab : a ≠ b := fun heq => by rw [heq] at hdim; omega
  let fs : List F.cells := sortByDim F F.enum
  have hfs_nodup : fs.Nodup := nodup_sortByDim F F.enum F.enum_nodup
  have hfs_complete : ∀ f : F.cells, f ∈ fs := fun f => (mem_sortByDim F f F.enum).mpr (F.enum_complete f)
  have hfs_sorted : isDimSorted F fs := sorted_sortByDim F F.enum
  -- Helper: check if f is in fs.take k
  let inTake (k : Nat) (f : F.cells) : Bool :=
    (fs.take k).any (fun x => @decide (x = f) (F.decEq x f))
  have hinTake_iff : ∀ (k : Nat) (f : F.cells), inTake k f = true ↔ f ∈ fs.take k := by
    intro k f
    simp only [inTake, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hf; exact ⟨f, hf, rfl⟩
  -- Key property: if f ∈ fs.take k and f' is a face of f, then f' ∈ fs.take k
  have htake_closed : ∀ (k : Nat) (f f' : F.cells),
      f ∈ fs.take k → F.face f' f → f' ∈ fs.take k := by
    intro k f f' hf hface
    by_cases heq : f' = f
    · exact heq ▸ hf
    · rw [elem_in_take_iff] at hf ⊢
      rcases hf with ⟨j, hj, hjk, hgetj⟩
      have hmem' := hfs_complete f'
      rcases List.mem_iff_getElem.mp hmem' with ⟨i, hi, hgeti⟩
      have hdim_lt : F.dim (fs[i]'hi) < F.dim (fs[j]'hj) := by
        rw [hgeti, hgetj]
        exact F.face_dim_lt hface heq
      have hij : i < j := sorted_index_lt hfs_sorted hi hj hdim_lt
      exact ⟨i, hi, by omega, hgeti⟩
  -- Proper face of fs[k] is in fs.take k
  have hproper_in_take : ∀ (k : Nat) (hk : k < fs.length) (f' : F.cells),
      F.face f' (fs[k]'hk) → f' ≠ fs[k]'hk → f' ∈ fs.take k := by
    intro k hk f' hface hne
    rw [elem_in_take_iff]
    rcases List.mem_iff_getElem.mp (hfs_complete f') with ⟨i, hi, hgeti⟩
    have hdim_lt : F.dim (fs[i]'hi) < F.dim (fs[k]'hk) := by
      rw [hgeti]
      exact F.face_dim_lt hface hne
    exact ⟨i, hi, sorted_index_lt hfs_sorted hi hk hdim_lt, hgeti⟩
  -- Define stage subcomplex S_k in Y × F
  let stageSub (k : Nat) : Subcomplex (prodComplex Y F) :=
    { mem := fun p =>
        A.mem p.1 ||
        ((@decide (p.1 = a) (Y.decEq p.1 a) || @decide (p.1 = b) (Y.decEq p.1 b)) && inTake k p.2)
      closed := by
        intro x y hy hface
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinTake_iff] at hy ⊢
        rcases hy with hA | ⟨hyeq, hytake⟩
        · exact Or.inl (A.closed hA hface.1)
        · have hxtake : x.2 ∈ fs.take k := htake_closed k y.2 x.2 hytake hface.2
          rcases hyeq with hya | hyb
          · by_cases hxa : x.1 = a
            · exact Or.inr ⟨Or.inl hxa, hxtake⟩
            · exact Or.inl (hfacesA x.1 (hya ▸ hface.1) hxa)
          · by_cases hxb : x.1 = b
            · exact Or.inr ⟨Or.inr hxb, hxtake⟩
            · by_cases hxa : x.1 = a
              · exact Or.inr ⟨Or.inl hxa, hxtake⟩
              · exact Or.inl (hfacesB x.1 (hyb ▸ hface.1) hxb hxa) }
  have hstage0 : stageSub 0 = prodSub Y F A := by
    apply subcomplex_ext
    intro p
    simp [stageSub, prodSub, inTake]
  have hstageEnd : stageSub fs.length = prodSub Y F B := by
    apply subcomplex_ext
    intro p
    have htakeAll : inTake fs.length p.2 = true := by
      rw [hinTake_iff, List.take_length]
      exact hfs_complete p.2
    simp only [stageSub, prodSub, hB, htakeAll, Bool.and_true]
    cases A.mem p.1 <;> cases (@decide (p.1 = a) (Y.decEq p.1 a)) <;>
    cases (@decide (p.1 = b) (Y.decEq p.1 b)) <;> rfl
  have hstep : ∀ (k : Nat) (hk : k < fs.length),
      ElemExpansion (prodComplex Y F) (stageSub k) (stageSub (k + 1)) := by
    intro k hk
    let fk : F.cells := fs[k]'hk
    have hfk_not_take : fk ∉ fs.take k := by
      rw [elem_in_take_iff]
      rintro ⟨i, hi, hik, hget⟩
      have hnodup_inj : ∀ (l : List F.cells), l.Nodup →
          ∀ (p q : Nat) (hp : p < l.length) (hq : q < l.length), l[p]'hp = l[q]'hq → p = q := by
        intro l
        induction l with
        | nil => intro _ p _ hp; simp only [List.length_nil] at hp; omega
        | cons hd tl ih =>
          intro hnd p q hp hq heq
          rcases List.nodup_cons.mp hnd with ⟨hnotmem, htl⟩
          simp only [List.length_cons] at hp hq
          cases p with
          | zero =>
            cases q with
            | zero => rfl
            | succ q' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exact absurd (heq ▸ List.getElem_mem (by omega : q' < tl.length)) hnotmem
          | succ p' =>
            cases q with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exact absurd (heq.symm ▸ List.getElem_mem (by omega : p' < tl.length)) hnotmem
            | succ q' =>
              simp only [List.getElem_cons_succ] at heq
              exact congrArg Nat.succ (ih htl p' q' (by omega) (by omega) heq)
      have heq := hnodup_inj fs hfs_nodup i k hi hk hget
      omega
    have hfk_not_inTake : inTake k fk = false := by
      cases h : inTake k fk
      · rfl
      · exact absurd ((hinTake_iff k fk).mp h) hfk_not_take
    refine ⟨(a, fk), (b, fk), ?_, ?_, ?_, ⟨hfab, F.face_refl fk⟩, ?_, ?_, ?_⟩
    · simp [stageSub, ha, hfk_not_inTake]
    · simp [stageSub, hb, hfk_not_inTake]
    · simp only [prodComplex, hdim]; omega
    · -- proper faces of (b, fk) other than (a, fk)
      intro c hfc hneb hnea
      simp only [stageSub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinTake_iff]
      by_cases hcf : c.2 = fk
      · have hcb : c.1 ≠ b := fun h1 => hneb (Prod.ext h1 hcf)
        have hca : c.1 ≠ a := fun h1 => hnea (Prod.ext h1 hcf)
        exact Or.inl (hfacesB c.1 hfc.1 hcb hca)
      · have hctake : c.2 ∈ fs.take k := hproper_in_take k hk c.2 hfc.2 hcf
        by_cases hcb : c.1 = b
        · exact Or.inr ⟨Or.inr hcb, hctake⟩
        · by_cases hca : c.1 = a
          · exact Or.inr ⟨Or.inl hca, hctake⟩
          · exact Or.inl (hfacesB c.1 hfc.1 hcb hca)
    · -- proper faces of (a, fk)
      intro c hfc hnea
      simp only [stageSub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinTake_iff]
      by_cases hcf : c.2 = fk
      · have hca : c.1 ≠ a := fun h1 => hnea (Prod.ext h1 hcf)
        exact Or.inl (hfacesA c.1 hfc.1 hca)
      · have hctake : c.2 ∈ fs.take k := hproper_in_take k hk c.2 hfc.2 hcf
        by_cases hca : c.1 = a
        · exact Or.inr ⟨Or.inl hca, hctake⟩
        · exact Or.inl (hfacesA c.1 hfc.1 hca)
    · -- membership in stageSub (k + 1)
      intro c
      have htake_succ : c.2 ∈ fs.take (k + 1) ↔ c.2 ∈ fs.take k ∨ c.2 = fk := by
        rw [elem_in_take_iff, elem_in_take_iff]
        constructor
        · rintro ⟨i, hi, hik, hget⟩
          by_cases hik' : i < k
          · exact Or.inl ⟨i, hi, hik', hget⟩
          · have hik_eq : i = k := by omega
            subst hik_eq
            exact Or.inr hget.symm
        · rintro (⟨i, hi, hik, hget⟩ | hcfk)
          · exact ⟨i, hi, by omega, hget⟩
          · exact ⟨k, hk, by omega, hcfk.symm⟩
      cases h1 : (stageSub (k + 1)).mem c <;>
      cases h2 : ((stageSub k).mem c ||
                  @decide (c = (a, fk)) ((prodComplex Y F).decEq c (a, fk)) ||
                  @decide (c = (b, fk)) ((prodComplex Y F).decEq c (b, fk)))
      · rfl
      · exfalso
        simp only [stageSub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinTake_iff] at h2
        have ht : (stageSub (k + 1)).mem c = true := by
          simp only [stageSub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinTake_iff,
                     htake_succ]
          rcases h2 with ((hA | ⟨hcab, hct⟩) | hca) | hcb
          · exact Or.inl hA
          · exact Or.inr ⟨hcab, Or.inl hct⟩
          · rw [hca]; exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
          · rw [hcb]; exact Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
        rw [h1] at ht; exact Bool.false_ne_true ht
      · exfalso
        simp only [stageSub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinTake_iff,
                   htake_succ] at h1
        have ht : ((stageSub k).mem c ||
                  @decide (c = (a, fk)) ((prodComplex Y F).decEq c (a, fk)) ||
                  @decide (c = (b, fk)) ((prodComplex Y F).decEq c (b, fk))) = true := by
          simp only [stageSub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinTake_iff]
          rcases h1 with hA | ⟨hcab, hct | hcfk⟩
          · exact Or.inl (Or.inl (Or.inl hA))
          · exact Or.inl (Or.inl (Or.inr ⟨hcab, hct⟩))
          · rcases hcab with hca | hcb
            · exact Or.inl (Or.inr (Prod.ext hca hcfk))
            · exact Or.inr (Prod.ext hcb hcfk)
        rw [h2] at ht; exact Bool.false_ne_true ht
      · rfl
  have hchain : ∀ (k : Nat), k ≤ fs.length →
      FormalDeformation (prodComplex Y F) (stageSub 0) (stageSub k) := by
    intro k
    induction k with
    | zero => intro _; exact FormalDeformation.refl (stageSub 0)
    | succ k ih =>
      intro hk
      exact formalDeformation_trans (ih (by omega))
        (FormalDeformation.step (Or.inl (hstep k (by omega))) (FormalDeformation.refl _))
  rw [← hstage0, ← hstageEnd]
  exact hchain fs.length (Nat.le_refl fs.length)

private theorem part4_product_pullback (Y F : CellComplex) (A B : Subcomplex Y)
    (h : FormalDeformation Y A B) :
    FormalDeformation (prodComplex Y F) (prodSub Y F A) (prodSub Y F B) := by
  induction h with
  | refl A => exact FormalDeformation.refl (prodSub Y F A)
  | step hs _ ih =>
    rcases hs with hexp | hcol
    · exact formalDeformation_trans (prod_elemExpansion Y F _ _ hexp) ih
    · exact formalDeformation_trans
        (formalDeformation_symm (prod_elemExpansion Y F _ _ hcol)) ih

/-! ## Section 5: Group Ring Identities, Transfer Ring Homomorphism, and Whitehead Group Transfer -/

private theorem zgCoeff_foldl_shift_p (G : GroupData) (l : List (Int × G.G)) (g : G.G) (init : Int) :
    l.foldl (fun acc p => @ite _ (p.2 = g) (G.decEq p.2 g) (acc + p.1) acc) init =
    init + zgCoeff G l g := by
  induction l generalizing init with
  | nil => simp [zgCoeff]
  | cons hd tl ih =>
    simp only [zgCoeff, List.foldl_cons]
    rw [ih, ih (@ite _ (hd.2 = g) (G.decEq hd.2 g) (0 + hd.1) 0)]
    split <;> omega

private theorem zgCoeff_append_p (G : GroupData) (l₁ l₂ : List (Int × G.G)) (g : G.G) :
    zgCoeff G (l₁ ++ l₂) g = zgCoeff G l₁ g + zgCoeff G l₂ g := by
  simp only [zgCoeff, List.foldl_append]
  exact zgCoeff_foldl_shift_p G l₂ g _

private theorem zgCoeff_scale_p (G : GroupData) (c : Int) (a : G.G)
    (l : List (Int × G.G)) (g : G.G) :
    zgCoeff G (l.map fun p => (c * p.1, G.mul a p.2)) g =
    c * zgCoeff G l (G.mul (G.inv a) g) := by
  induction l with
  | nil => simp [zgCoeff]
  | cons hd tl ih =>
    have hcons : hd :: tl = [hd] ++ tl := rfl
    have hmap : (hd :: tl).map (fun p => (c * p.1, G.mul a p.2)) =
        [(c * hd.1, G.mul a hd.2)] ++ tl.map (fun p => (c * p.1, G.mul a p.2)) := rfl
    rw [hmap, zgCoeff_append_p, hcons, zgCoeff_append_p, ih]
    simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
    have hiff : G.mul a hd.2 = g ↔ hd.2 = G.mul (G.inv a) g := by
      constructor
      · intro h; rw [← h, ← G.mul_assoc, G.inv_mul, G.one_mul]
      · intro h; rw [h, ← G.mul_assoc, G.mul_inv, G.one_mul]
    by_cases h : hd.2 = G.mul (G.inv a) g
    · rw [if_pos (hiff.mpr h), if_pos h, Int.zero_add, Int.zero_add, Int.mul_add]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]; simp

private theorem zgCoeff_mul_p (G : GroupData) (l₁ l₂ : List (Int × G.G)) (g : G.G) :
    zgCoeff G (l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)) g =
    l₁.foldl (fun acc p₁ => acc + p₁.1 * zgCoeff G l₂ (G.mul (G.inv p₁.2) g)) 0 := by
  induction l₁ with
  | nil => simp [zgCoeff]
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.foldl_cons]
    rw [zgCoeff_append_p, zgCoeff_scale_p, ih]
    rw [foldl_add_shift (fun p₁ : Int × G.G => p₁.1 * zgCoeff G l₂ (G.mul (G.inv p₁.2) g)) tl (0 + hd.1 * zgCoeff G l₂ (G.mul (G.inv hd.2) g))]
    omega

private theorem zgCoeff_neg_p (G : GroupData) (l : List (Int × G.G)) (g : G.G) :
    zgCoeff G (l.map fun p => (-p.1, p.2)) g = - zgCoeff G l g := by
  induction l with
  | nil => simp [zgCoeff]
  | cons hd tl ih =>
    have hcons : hd :: tl = [hd] ++ tl := rfl
    have hmap : (hd :: tl).map (fun p => (-p.1, p.2)) =
        [(-hd.1, hd.2)] ++ tl.map (fun p => (-p.1, p.2)) := rfl
    rw [hmap, zgCoeff_append_p, hcons, zgCoeff_append_p, ih]
    simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
    split <;> omega

private theorem zg_add_zero {G : GroupData} (x : ZG G) : ZG.add x (ZG.zero G) = x := by
  induction x using Quot.ind with
  | _ l =>
    apply Quot.sound
    intro g
    rw [zgCoeff_append_p]
    simp [zgCoeff]

private theorem zg_zero_add {G : GroupData} (x : ZG G) : ZG.add (ZG.zero G) x = x := by
  induction x using Quot.ind with
  | _ l =>
    apply Quot.sound
    intro g
    rw [zgCoeff_append_p]
    simp [zgCoeff]

private theorem zg_add_assoc {G : GroupData} (x y z : ZG G) :
    ZG.add (ZG.add x y) z = ZG.add x (ZG.add y z) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      induction z using Quot.ind with
      | _ l₃ =>
        apply Quot.sound
        intro g
        rw [zgCoeff_append_p, zgCoeff_append_p, zgCoeff_append_p, zgCoeff_append_p]
        omega

private theorem zg_add_comm {G : GroupData} (x y : ZG G) : ZG.add x y = ZG.add y x := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      apply Quot.sound
      intro g
      rw [zgCoeff_append_p, zgCoeff_append_p]
      omega

private theorem zg_add_neg_self {G : GroupData} (x : ZG G) :
    ZG.add x (ZG.neg x) = ZG.zero G := by
  induction x using Quot.ind with
  | _ l =>
    apply Quot.sound
    intro g
    rw [zgCoeff_append_p, zgCoeff_neg_p]
    simp only [zgCoeff, List.foldl_nil]
    omega

private theorem zg_mul_zero {G : GroupData} (x : ZG G) : ZG.mul x (ZG.zero G) = ZG.zero G := by
  induction x using Quot.ind with
  | _ l =>
    apply Quot.sound
    intro g
    rw [zgCoeff_mul_p]
    have h0 : ∀ (k : List (Int × G.G)) (init : Int),
        k.foldl (fun acc p₁ => acc + p₁.1 * zgCoeff G [] (G.mul (G.inv p₁.2) g)) init = init := by
      intro k
      induction k with
      | nil => intro init; rfl
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons]
        have hz : zgCoeff G [] (G.mul (G.inv hd.2) g) = 0 := rfl
        rw [hz, Int.mul_zero, Int.add_zero]
        exact ih init
    exact h0 l 0

private theorem zg_zero_mul {G : GroupData} (x : ZG G) : ZG.mul (ZG.zero G) x = ZG.zero G := by
  induction x using Quot.ind with
  | _ l =>
    apply Quot.sound
    intro g
    simp [zgCoeff]

private theorem zg_one_mul {G : GroupData} (x : ZG G) : ZG.mul (ZG.one G) x = x := by
  induction x using Quot.ind with
  | _ l =>
    apply Quot.sound
    intro g
    rw [zgCoeff_mul_p]
    have hinv1 : G.inv G.one = G.one := by
      have := G.mul_inv G.one
      rw [G.one_mul] at this
      exact this
    simp [hinv1, G.one_mul]

private theorem zg_mul_one {G : GroupData} (x : ZG G) : ZG.mul x (ZG.one G) = x := by
  induction x using Quot.ind with
  | _ l =>
    apply Quot.sound
    intro g
    rw [zgCoeff_mul_p]
    have h1 : ∀ (k : List (Int × G.G)),
        k.foldl (fun acc p₁ => acc + p₁.1 * zgCoeff G [(1, G.one)] (G.mul (G.inv p₁.2) g)) 0 =
        zgCoeff G k g := by
      intro k
      induction k with
      | nil => rfl
      | cons hd tl ih =>
        have hcons : hd :: tl = [hd] ++ tl := rfl
        rw [hcons, zgCoeff_append_p]
        simp only [List.cons_append, List.nil_append, List.foldl_cons]
        rw [foldl_add_shift (fun p₁ : Int × G.G => p₁.1 * zgCoeff G [(1, G.one)] (G.mul (G.inv p₁.2) g)) tl, ih]
        have hiff : G.one = G.mul (G.inv hd.2) g ↔ hd.2 = g := by
          constructor
          · intro h
            have := congrArg (G.mul hd.2) h
            rw [G.mul_one, ← G.mul_assoc, G.mul_inv, G.one_mul] at this
            exact this
          · intro h
            rw [h, G.inv_mul]
        simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
        by_cases h : hd.2 = g
        · rw [if_pos (hiff.mpr h), if_pos h]; omega
        · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]; omega
    exact h1 l

private theorem zg_left_distrib {G : GroupData} (x y z : ZG G) :
    ZG.mul x (ZG.add y z) = ZG.add (ZG.mul x y) (ZG.mul x z) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      induction z using Quot.ind with
      | _ l₃ =>
        apply Quot.sound
        intro g
        rw [zgCoeff_append_p, zgCoeff_mul_p, zgCoeff_mul_p, zgCoeff_mul_p]
        induction l₁ with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.foldl_cons]
          rw [foldl_add_shift (fun p₁ : Int × G.G => p₁.1 * zgCoeff G (l₂ ++ l₃) (G.mul (G.inv p₁.2) g)) tl]
          rw [foldl_add_shift (fun p₁ : Int × G.G => p₁.1 * zgCoeff G l₂ (G.mul (G.inv p₁.2) g)) tl]
          rw [foldl_add_shift (fun p₁ : Int × G.G => p₁.1 * zgCoeff G l₃ (G.mul (G.inv p₁.2) g)) tl]
          rw [ih, zgCoeff_append_p, Int.mul_add]
          omega

private theorem zg_right_distrib {G : GroupData} (x y z : ZG G) :
    ZG.mul (ZG.add x y) z = ZG.add (ZG.mul x z) (ZG.mul y z) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      induction z using Quot.ind with
      | _ l₃ =>
        apply Quot.sound
        intro g
        rw [List.flatMap_append, zgCoeff_append_p]

private theorem zg_mul_assoc {G : GroupData} (x y z : ZG G) :
    ZG.mul (ZG.mul x y) z = ZG.mul x (ZG.mul y z) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      induction z using Quot.ind with
      | _ l₃ =>
        apply Quot.sound
        intro g
        have hstepC : ∀ (hd bhd : Int × G.G) (c : List (Int × G.G)),
            (c.map fun p₃ => (hd.1 * bhd.1 * p₃.1, G.mul (G.mul hd.2 bhd.2) p₃.2)) =
            (c.map fun p₃ => (bhd.1 * p₃.1, G.mul bhd.2 p₃.2)).map
              fun p₂₃ => (hd.1 * p₂₃.1, G.mul hd.2 p₂₃.2) := by
          intro hd bhd c
          induction c with
          | nil => rfl
          | cons chd ctl cih =>
            simp only [List.map_cons]; rw [Int.mul_assoc, G.mul_assoc, cih]
        have hstepB : ∀ (hd : Int × G.G) (b c : List (Int × G.G)),
            (b.map fun p₂ => (hd.1 * p₂.1, G.mul hd.2 p₂.2)).flatMap
              (fun p₁₂ => c.map fun p₃ => (p₁₂.1 * p₃.1, G.mul p₁₂.2 p₃.2)) =
            (b.flatMap fun p₂ => c.map fun p₃ => (p₂.1 * p₃.1, G.mul p₂.2 p₃.2)).map
              fun p₂₃ => (hd.1 * p₂₃.1, G.mul hd.2 p₂₃.2) := by
          intro hd b c
          induction b with
          | nil => rfl
          | cons bhd btl bih =>
            simp only [List.map_cons, List.flatMap_cons, List.map_append, bih, hstepC]
        have hflat : ∀ (a b c : List (Int × G.G)),
            (a.flatMap fun p₁ => b.map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)).flatMap
              (fun p₁₂ => c.map fun p₃ => (p₁₂.1 * p₃.1, G.mul p₁₂.2 p₃.2)) =
            a.flatMap fun p₁ =>
              (b.flatMap fun p₂ => c.map fun p₃ => (p₂.1 * p₃.1, G.mul p₂.2 p₃.2)).map
                fun p₂₃ => (p₁.1 * p₂₃.1, G.mul p₁.2 p₂₃.2) := by
          intro a b c
          induction a with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.flatMap_cons, List.flatMap_append, ih, hstepB]
        change zgCoeff G ((l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)).flatMap
          fun p₁₂ => l₃.map fun p₃ => (p₁₂.1 * p₃.1, G.mul p₁₂.2 p₃.2)) g = _
        rw [hflat l₁ l₂ l₃]

private theorem zg_neg_mul {G : GroupData} (x y : ZG G) :
    ZG.mul (ZG.neg x) y = ZG.neg (ZG.mul x y) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      apply Quot.sound
      intro g
      rw [zgCoeff_neg_p, zgCoeff_mul_p, zgCoeff_mul_p]
      induction l₁ with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.foldl_cons]
        rw [foldl_add_shift (fun p₁ : Int × G.G => p₁.1 * zgCoeff G l₂ (G.mul (G.inv p₁.2) g)) (tl.map _)]
        rw [foldl_add_shift (fun p₁ : Int × G.G => p₁.1 * zgCoeff G l₂ (G.mul (G.inv p₁.2) g)) tl]
        rw [ih, Int.neg_mul]
        omega

private theorem zg_signedUnit_mul {G : GroupData} (s₁ s₂ : Bool) (g₁ g₂ : G.G) :
    ZG.mul (ZG.signedUnit G s₁ g₁) (ZG.signedUnit G s₂ g₂) =
    ZG.signedUnit G (xor s₁ s₂) (G.mul g₁ g₂) := by
  apply Quot.sound
  intro g
  cases s₁ <;> cases s₂ <;> simp [zgCoeff]

private theorem zg_signedUnit_true_one {G : GroupData} :
    ZG.signedUnit G true G.one = ZG.neg (ZG.one G) := rfl

/-! ### Finite sums and matrix algebra over `ℤ[G]` -/

private theorem zgSum_congr {G : GroupData} {n : Nat} (f g : Fin n → ZG G)
    (h : ∀ i, f i = g i) : zgSum n f = zgSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zgSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩) (fun i => h _), h]

private theorem zgSum_zero {G : GroupData} (n : Nat) :
    zgSum n (fun _ => ZG.zero G) = ZG.zero G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zgSum, ih, zg_add_zero]

private theorem zgSum_add {G : GroupData} (n : Nat) (f g : Fin n → ZG G) :
    zgSum n (fun i => ZG.add (f i) (g i)) = ZG.add (zgSum n f) (zgSum n g) := by
  induction n with
  | zero => simp [zgSum, zg_add_zero]
  | succ n ih =>
    simp only [zgSum]
    rw [ih]
    rw [zg_add_assoc (zgSum n (fun i => f ⟨i.val, by omega⟩)),
        ← zg_add_assoc (zgSum n (fun i => g ⟨i.val, by omega⟩)),
        zg_add_comm (zgSum n (fun i => g ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩),
        zg_add_assoc (f ⟨n, by omega⟩),
        ← zg_add_assoc (zgSum n (fun i => f ⟨i.val, by omega⟩))]

private theorem zgSum_mul_left {G : GroupData} (n : Nat) (c : ZG G) (f : Fin n → ZG G) :
    ZG.mul c (zgSum n f) = zgSum n (fun i => ZG.mul c (f i)) := by
  induction n with
  | zero => exact zg_mul_zero c
  | succ n ih =>
    simp only [zgSum, zg_left_distrib, ih]

private theorem zgSum_mul_right {G : GroupData} (n : Nat) (f : Fin n → ZG G) (c : ZG G) :
    ZG.mul (zgSum n f) c = zgSum n (fun i => ZG.mul (f i) c) := by
  induction n with
  | zero => exact zg_zero_mul c
  | succ n ih =>
    simp only [zgSum, zg_right_distrib, ih]

private theorem zgSum_swap {G : GroupData} (m n : Nat) (f : Fin m → Fin n → ZG G) :
    zgSum m (fun i => zgSum n (fun j => f i j)) =
    zgSum n (fun j => zgSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [zgSum]
    exact (zgSum_zero n).symm
  | succ m ih =>
    simp only [zgSum]
    rw [ih, ← zgSum_add]

private theorem zgSum_single {G : GroupData} {n : Nat} (k : Fin n) (f : Fin n → ZG G)
    (h : ∀ i : Fin n, i ≠ k → f i = ZG.zero G) : zgSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [zgSum]
    by_cases hkn : k.val = n
    · have hk_eq : k = ⟨n, by omega⟩ := Fin.ext hkn
      rw [hk_eq]
      have h0 : zgSum n (fun i => f ⟨i.val, by omega⟩) = ZG.zero G := by
        rw [zgSum_congr _ (fun _ => ZG.zero G)]
        · exact zgSum_zero n
        · intro i
          exact h ⟨i.val, by omega⟩ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
      rw [h0, zg_zero_add]
    · have hlt : k.val < n := by omega
      have hlast : f ⟨n, by omega⟩ = ZG.zero G :=
        h ⟨n, by omega⟩ (fun heq => hkn (congrArg Fin.val heq).symm)
      rw [hlast, zg_add_zero]
      exact ih ⟨k.val, hlt⟩ (fun i => f ⟨i.val, by omega⟩) (fun i hi =>
        h ⟨i.val, by omega⟩ (fun heq => hi (Fin.ext (show i.val = k.val from congrArg Fin.val heq))))

private theorem zgSum_split_mul {G : GroupData} (n d : Nat) (_hd : 0 < d)
    (f : Fin (n * d) → ZG G) :
    zgSum (n * d) f =
    zgSum n (fun p => zgSum d (fun i => f ⟨p.val * d + i.val, by
      have hp := p.isLt; have hi := i.isLt
      have : (p.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d hp
      rw [Nat.add_mul, Nat.one_mul] at this
      omega⟩)) := by
  induction n with
  | zero =>
    have h0 : 0 * d = 0 := Nat.zero_mul d
    have hcast0 : ∀ (a : Nat) (ha : a = 0) (g : Fin a → ZG G), zgSum a g = ZG.zero G := by
      intro a ha g; subst ha; rfl
    exact hcast0 (0 * d) h0 f
  | succ n ih =>
    have hsplit : ∀ (m : Nat) (g : Fin (n * d + m) → ZG G),
        zgSum (n * d + m) g =
        ZG.add (zgSum (n * d) (fun x => g ⟨x.val, by omega⟩))
               (zgSum m (fun i => g ⟨n * d + i.val, by omega⟩)) := by
      intro m
      induction m with
      | zero =>
        intro g
        simp only [zgSum, zg_add_zero]
        rfl
      | succ m ihm =>
        intro g
        change ZG.add (zgSum (n * d + m) (fun x => g ⟨x.val, by omega⟩)) (g ⟨n * d + m, by omega⟩) =
               ZG.add (zgSum (n * d) (fun x => g ⟨x.val, by omega⟩))
                      (ZG.add (zgSum m (fun i => g ⟨n * d + i.val, by omega⟩)) (g ⟨n * d + m, by omega⟩))
        rw [ihm (fun x => g ⟨x.val, by omega⟩), zg_add_assoc]
    have heq : (n + 1) * d = n * d + d := by rw [Nat.add_mul, Nat.one_mul]
    have hcast : ∀ (a b : Nat) (hab : a = b) (g : Fin a → ZG G),
        zgSum a g = zgSum b (fun i => g ⟨i.val, hab ▸ i.isLt⟩) := by
      intro a b hab g; subst hab; rfl
    rw [hcast ((n + 1) * d) (n * d + d) heq f, hsplit d, ih]
    simp only [zgSum]

private theorem matMul_id_left {n : Nat} {G : GroupData} (A : Mat n G) :
    matMul (matId n G) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [zgSum_single i]
  · simp [zg_one_mul]
  · intro k hk
    rw [if_neg (Ne.symm hk), zg_zero_mul]

private theorem matMul_id_right {n : Nat} {G : GroupData} (A : Mat n G) :
    matMul A (matId n G) = A := by
  funext i j
  simp only [matMul, matId]
  rw [zgSum_single j]
  · simp [zg_mul_one]
  · intro k hk
    rw [if_neg hk, zg_mul_zero]

private theorem matMul_assoc {n : Nat} {G : GroupData} (A B C : Mat n G) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc zgSum n (fun k => ZG.mul (zgSum n (fun l => ZG.mul (A i l) (B l k))) (C k j))
      = zgSum n (fun k => zgSum n (fun l => ZG.mul (ZG.mul (A i l) (B l k)) (C k j))) :=
        zgSum_congr _ _ (fun k => zgSum_mul_right n _ _)
    _ = zgSum n (fun l => zgSum n (fun k => ZG.mul (ZG.mul (A i l) (B l k)) (C k j))) :=
        zgSum_swap n n _
    _ = zgSum n (fun l => ZG.mul (A i l) (zgSum n (fun k => ZG.mul (B l k) (C k j)))) :=
        zgSum_congr _ _ (fun l => by
          rw [zgSum_mul_left]
          exact zgSum_congr _ _ (fun k => zg_mul_assoc _ _ _))


private theorem zgCoeff_scale_right_p (G : GroupData) (c : Int) (b : G.G)
    (l : List (Int × G.G)) (g : G.G) :
    zgCoeff G (l.map fun p => (p.1 * c, G.mul p.2 b)) g =
    zgCoeff G l (G.mul g (G.inv b)) * c := by
  induction l with
  | nil => simp [zgCoeff]
  | cons hd tl ih =>
    have hcons : hd :: tl = [hd] ++ tl := rfl
    have hmap : (hd :: tl).map (fun p => (p.1 * c, G.mul p.2 b)) =
        [(hd.1 * c, G.mul hd.2 b)] ++ tl.map (fun p => (p.1 * c, G.mul p.2 b)) := rfl
    rw [hmap, zgCoeff_append_p, hcons, zgCoeff_append_p, ih]
    simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
    have hiff : G.mul hd.2 b = g ↔ hd.2 = G.mul g (G.inv b) := by
      constructor
      · intro h; rw [← h, G.mul_assoc, G.mul_inv, G.mul_one]
      · intro h; rw [h, G.mul_assoc, G.inv_mul, G.mul_one]
    by_cases h : hd.2 = G.mul g (G.inv b)
    · rw [if_pos (hiff.mpr h), if_pos h, Int.zero_add, Int.zero_add, Int.add_mul]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]; simp

private theorem zg_neg_one_mul_neg_one (G : GroupData) :
    ZG.mul (ZG.neg (ZG.one G)) (ZG.neg (ZG.one G)) = ZG.one G := by
  apply Quot.sound
  intro g
  simp [zgCoeff, G.one_mul]

private theorem zg_neg_add_self {G : GroupData} (x : ZG G) :
    ZG.add (ZG.neg x) x = ZG.zero G := by
  rw [zg_add_comm, zg_add_neg_self]

/-! ### Transfer ring homomorphism on `ℤ[G]` and `Mat n G` -/

private theorem finiteIndex_pos {G H : GroupData} {d : Nat}
    (S : FiniteIndexSubgroup G H d) : 0 < d := by
  have h := (S.decomp G.one).1.isLt
  omega

private theorem incl_inv {G H : GroupData} {d : Nat}
    (S : FiniteIndexSubgroup G H d) (h : H.G) :
    S.incl (H.inv h) = G.inv (S.incl h) := by
  have h1 : G.mul (S.incl h) (S.incl (H.inv h)) = G.one := by
    rw [← S.incl_mul, H.mul_inv, S.incl_one]
  have h2 := congrArg (G.mul (G.inv (S.incl h))) h1
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h2
  exact h2

private theorem zgCoeff_transferElemList_p {G H : GroupData} {d : Nat}
    (S : FiniteIndexSubgroup G H d) (l : List (Int × G.G)) (i j : Fin d) (h : H.G) :
    zgCoeff H (transferElemList S l i j) h =
    zgCoeff G l (G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j))) := by
  induction l with
  | nil => simp [transferElemList, zgCoeff]
  | cons hd tl ih =>
    have hcons : hd :: tl = [hd] ++ tl := rfl
    rw [hcons, zgCoeff_append_p]
    have hsplit : transferElemList S ([hd] ++ tl) i j =
        transferElemList S [hd] i j ++ transferElemList S tl i j := by
      simp only [transferElemList, List.filter_append, List.map_append]
    rw [hsplit, zgCoeff_append_p, ih]
    congr 1
    simp only [transferElemList, List.filter_cons, List.filter_nil]
    have hiff : ((S.decomp (G.mul hd.2 (S.transversal j))).1 = i ∧
                 (S.decomp (G.mul hd.2 (S.transversal j))).2 = h) ↔
                hd.2 = G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j)) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hspec := S.decomp_spec (G.mul hd.2 (S.transversal j))
        rw [h1, h2] at hspec
        have hmul := congrArg (fun x => G.mul x (G.inv (S.transversal j))) hspec
        rw [G.mul_assoc hd.2 (S.transversal j) (G.inv (S.transversal j)),
            G.mul_inv, G.mul_one] at hmul
        exact hmul.symm
      · intro heq
        have hm : G.mul hd.2 (S.transversal j) = G.mul (S.transversal i) (S.incl h) := by
          rw [heq, G.mul_assoc, G.inv_mul, G.mul_one]
        rw [hm, S.decomp_unique]
        exact ⟨rfl, rfl⟩
    by_cases h1 : (S.decomp (G.mul hd.2 (S.transversal j))).1 = i
    · by_cases h2 : (S.decomp (G.mul hd.2 (S.transversal j))).2 = h
      · have h3 := hiff.mp ⟨h1, h2⟩
        simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.map_nil, zgCoeff,
                   List.foldl_cons, List.foldl_nil]
        rw [if_pos h2, if_pos h3]
      · have h3 : hd.2 ≠ G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j)) :=
          fun hc => h2 (hiff.mpr hc).2
        simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.map_nil, zgCoeff,
                   List.foldl_cons, List.foldl_nil]
        rw [if_neg h2, if_neg h3]
    · have h3 : hd.2 ≠ G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j)) :=
        fun hc => h1 (hiff.mpr hc).1
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, zgCoeff,
                 List.foldl_cons, List.foldl_nil]
      rw [if_neg h3]

private theorem transferElem_zero {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d)
    (i j : Fin d) : transferElem S (ZG.zero G) i j = ZG.zero H := by
  apply Quot.sound
  intro h
  simp [transferElemList, zgCoeff]

private theorem transferElem_one {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d)
    (i j : Fin d) : transferElem S (ZG.one G) i j = if i = j then ZG.one H else ZG.zero H := by
  have hde : S.decomp (G.mul G.one (S.transversal j)) = (j, H.one) := by
    rw [G.one_mul, ← G.mul_one (S.transversal j), ← S.incl_one, S.decomp_unique]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    apply Quot.sound
    intro h
    simp [transferElemList, hde, zgCoeff]
  · rw [if_neg hij]
    apply Quot.sound
    intro h
    have hne : j ≠ i := fun hc => hij hc.symm
    simp [transferElemList, hde, hne, zgCoeff]

private theorem transferElem_add {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d)
    (x y : ZG G) (i j : Fin d) :
    transferElem S (ZG.add x y) i j = ZG.add (transferElem S x i j) (transferElem S y i j) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      apply Quot.sound
      intro h
      rw [zgCoeff_transferElemList_p, zgCoeff_append_p, zgCoeff_append_p,
          zgCoeff_transferElemList_p, zgCoeff_transferElemList_p]

private theorem transferElem_zgSum {G H : GroupData} {d n : Nat} (S : FiniteIndexSubgroup G H d)
    (f : Fin n → ZG G) (i j : Fin d) :
    transferElem S (zgSum n f) i j = zgSum n (fun k => transferElem S (f k) i j) := by
  induction n with
  | zero => exact transferElem_zero S i j
  | succ n ih =>
    simp only [zgSum, transferElem_add, ih]

private theorem transferElem_signedUnit {G H : GroupData} {d : Nat}
    (S : FiniteIndexSubgroup G H d) (neg : Bool) (g : G.G) (i j : Fin d) :
    transferElem S (ZG.signedUnit G neg g) i j =
    if (S.decomp (G.mul g (S.transversal j))).1 = i then
      ZG.signedUnit H neg (S.decomp (G.mul g (S.transversal j))).2
    else ZG.zero H := by
  by_cases h1 : (S.decomp (G.mul g (S.transversal j))).1 = i
  · rw [if_pos h1]
    apply Quot.sound
    intro h
    simp [transferElemList, h1, zgCoeff]
  · rw [if_neg h1]
    apply Quot.sound
    intro h
    simp [transferElemList, h1, zgCoeff]

private theorem transferElem_mul {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d)
    (x y : ZG G) (i j : Fin d) :
    transferElem S (ZG.mul x y) i j =
    zgSum d (fun k => ZG.mul (transferElem S x i k) (transferElem S y k j)) := by
  induction y using Quot.ind with
  | _ l₂ =>
    induction l₂ with
    | nil =>
      change transferElem S (ZG.mul x (ZG.zero G)) i j = _
      rw [zg_mul_zero, transferElem_zero]
      symm
      rw [zgSum_congr _ (fun _ => ZG.zero H)]
      · exact zgSum_zero d
      · intro k; change ZG.mul _ (transferElem S (ZG.zero G) k j) = _; rw [transferElem_zero, zg_mul_zero]
    | cons hd tl ih =>
      let y₁ : ZG G := Quot.mk (zgRel G) [hd]
      let y₂ : ZG G := Quot.mk (zgRel G) tl
      have hsplit : (Quot.mk (zgRel G) (hd :: tl) : ZG G) = ZG.add y₁ y₂ := rfl
      have hlhs : transferElem S (ZG.mul x (Quot.mk (zgRel G) (hd :: tl))) i j =
          ZG.add (transferElem S (ZG.mul x y₁) i j)
                 (transferElem S (ZG.mul x y₂) i j) := by
        rw [hsplit, zg_left_distrib x y₁ y₂, transferElem_add]
      have hhd_add : ∀ k : Fin d,
          ZG.mul (transferElem S x i k)
                 (transferElem S (Quot.mk (zgRel G) (hd :: tl)) k j) =
          ZG.add (ZG.mul (transferElem S x i k) (transferElem S y₁ k j))
                 (ZG.mul (transferElem S x i k) (transferElem S y₂ k j)) := by
        intro k
        rw [hsplit, transferElem_add S y₁ y₂ k j, zg_left_distrib]
      change transferElem S (ZG.mul x (Quot.mk (zgRel G) (hd :: tl))) i j = _
      rw [hlhs, ih, zgSum_congr _ _ hhd_add, zgSum_add]
      congr 1
      rcases hd with ⟨c, b⟩
      let dec := S.decomp (G.mul b (S.transversal j))
      let k₀ : Fin d := dec.1
      let h₀ : H.G := dec.2
      have hspec : G.mul (S.transversal k₀) (S.incl h₀) = G.mul b (S.transversal j) :=
        S.decomp_spec (G.mul b (S.transversal j))
      have hterm_k : ∀ k : Fin d, k ≠ k₀ →
          transferElem S (Quot.mk (zgRel G) [(c, b)]) k j = ZG.zero H := by
        intro k hk
        apply Quot.sound
        intro h
        have hne : (S.decomp (G.mul b (S.transversal j))).1 ≠ k := fun hc => hk hc.symm
        simp [transferElemList, hne, zgCoeff]
      rw [zgSum_single k₀]
      · induction x using Quot.ind with
        | _ l₁ =>
          apply Quot.sound
          intro h
          have htr_hd : transferElemList S [(c, b)] k₀ j = [(c, h₀)] := by
            simp [transferElemList, k₀, h₀, dec]
          have hflat_r : ∀ (K : GroupData) (l : List (Int × K.G)) (c' : Int) (b' : K.G),
              (l.flatMap fun p₁ => [(c', b')].map fun p₂ => (p₁.1 * p₂.1, K.mul p₁.2 p₂.2)) =
              l.map fun p₁ => (p₁.1 * c', K.mul p₁.2 b') := by
            intro K l c' b'
            induction l with
            | nil => rfl
            | cons a as iha => rw [List.flatMap_cons, iha]; rfl
          change zgCoeff H (transferElemList S
            (l₁.flatMap fun p₁ => [(c, b)].map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)) i j) h =
            zgCoeff H ((transferElemList S l₁ i k₀).flatMap fun p₁ =>
              (transferElemList S [(c, b)] k₀ j).map fun p₂ => (p₁.1 * p₂.1, H.mul p₁.2 p₂.2)) h
          rw [htr_hd, hflat_r G l₁ c b, hflat_r H (transferElemList S l₁ i k₀) c h₀]
          rw [zgCoeff_transferElemList_p, zgCoeff_scale_right_p, zgCoeff_scale_right_p,
              zgCoeff_transferElemList_p]
          congr 2
          -- Need: ((t_i * incl h) * t_j⁻¹) * b⁻¹ = (t_i * incl (h * h₀⁻¹)) * t_{k₀}⁻¹
          have hinv_eq : G.mul (G.inv (S.transversal j)) (G.inv b) =
                         G.mul (G.inv (S.incl h₀)) (G.inv (S.transversal k₀)) := by
            have h1 : G.mul (G.mul b (S.transversal j))
                            (G.mul (G.inv (S.transversal j)) (G.inv b)) = G.one := by
              rw [G.mul_assoc, ← G.mul_assoc (S.transversal j), G.mul_inv, G.one_mul, G.mul_inv]
            rw [← hspec] at h1
            have h2 := congrArg (G.mul (G.inv (S.transversal k₀))) h1
            rw [← G.mul_assoc, ← G.mul_assoc (G.inv (S.transversal k₀)),
                G.inv_mul, G.one_mul, G.mul_one] at h2
            have h3 := congrArg (G.mul (G.inv (S.incl h₀))) h2
            rw [← G.mul_assoc, G.inv_mul, G.one_mul] at h3
            exact h3
          rw [G.mul_assoc (G.mul (S.transversal i) (S.incl h)), hinv_eq,
              S.incl_mul, incl_inv S h₀, G.mul_assoc, G.mul_assoc, G.mul_assoc]
      · intro k hk
        rw [hterm_k k hk, zg_mul_zero]

private theorem transferMat_id {G H : GroupData} {d n : Nat}
    (S : FiniteIndexSubgroup G H d) :
    transferMat S (matId n G) = matId (n * d) H := by
  have hd := finiteIndex_pos S
  funext a b
  simp only [transferMat, hd, ↓reduceDIte, matId]
  by_cases hq : a.val / d = b.val / d
  · have hfin : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) =
                ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ := Fin.ext hq
    rw [if_pos hfin, transferElem_one]
    by_cases hr : a.val % d = b.val % d
    · have hab : a = b := by
        apply Fin.ext
        have ha := Nat.div_add_mod a.val d
        have hb := Nat.div_add_mod b.val d
        rw [hq, hr] at ha
        omega
      have hfinr : (⟨a.val % d, Nat.mod_lt a.val hd⟩ : Fin d) = ⟨b.val % d, Nat.mod_lt b.val hd⟩ :=
        Fin.ext hr
      rw [if_pos hfinr, if_pos hab]
    · have hab : a ≠ b := fun hc => hr (by rw [hc])
      have hfinr : (⟨a.val % d, Nat.mod_lt a.val hd⟩ : Fin d) ≠ ⟨b.val % d, Nat.mod_lt b.val hd⟩ :=
        fun hc => hr (congrArg Fin.val hc)
      rw [if_neg hfinr, if_neg hab]
  · have hab : a ≠ b := fun hc => hq (by rw [hc])
    have hfin : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) ≠
                ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ :=
      fun hc => hq (congrArg Fin.val hc)
    rw [if_neg hfin, transferElem_zero, if_neg hab]

private theorem transferMat_mul {G H : GroupData} {d n : Nat}
    (S : FiniteIndexSubgroup G H d) (A B : Mat n G) :
    transferMat S (matMul A B) = matMul (transferMat S A) (transferMat S B) := by
  have hd := finiteIndex_pos S
  funext a b
  simp only [transferMat, hd, ↓reduceDIte, matMul]
  rw [zgSum_split_mul n d hd, transferElem_zgSum]
  apply zgSum_congr
  intro p
  rw [transferElem_mul]
  apply zgSum_congr
  intro k
  have hdiv : (p.val * d + k.val) / d = p.val := by
    rw [Nat.mul_comm p.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hmod : (p.val * d + k.val) % d = k.val := by
    rw [Nat.mul_comm p.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  have hp_eq : (⟨(p.val * d + k.val) / d,
    Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ (by
      have hp := p.isLt; have hk := k.isLt
      have : (p.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d hp
      rw [Nat.add_mul, Nat.one_mul] at this; omega))⟩ : Fin n) = p := Fin.ext hdiv
  have hk_eq : (⟨(p.val * d + k.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = k := Fin.ext hmod
  simp only [hp_eq, hk_eq]

/-! ### `GL` constructors and Whitehead group transfer -/

private theorem gl_ext {n : Nat} {G : GroupData} {A B : GL n G} (h : A.mat = B.mat) : A = B := by
  cases A with
  | mk Am Ai Ali Ari =>
    cases B with
    | mk Bm Bi Bli Bri =>
      simp only at h
      subst h
      have hi : Ai = Bi := by
        calc Ai = matMul Ai (matId n G) := (matMul_id_right Ai).symm
             _ = matMul Ai (matMul Am Bi) := by rw [Bri]
             _ = matMul (matMul Ai Am) Bi := (matMul_assoc Ai Am Bi).symm
             _ = matMul (matId n G) Bi := by rw [Ali]
             _ = Bi := matMul_id_left Bi
      subst hi
      rfl

private def glId (n : Nat) (G : GroupData) : GL n G where
  mat := matId n G
  inv := matId n G
  left_inv := matMul_id_left (matId n G)
  right_inv := matMul_id_left (matId n G)

private def glMul {n : Nat} {G : GroupData} (A B : GL n G) : GL n G where
  mat := matMul A.mat B.mat
  inv := matMul B.inv A.inv
  left_inv := by
    rw [matMul_assoc, ← matMul_assoc A.inv A.mat B.mat, A.left_inv, matMul_id_left, B.left_inv]
  right_inv := by
    rw [matMul_assoc, ← matMul_assoc B.mat B.inv A.inv, B.right_inv, matMul_id_left, A.right_inv]

private def glTransfer {G H : GroupData} {d n : Nat}
    (S : FiniteIndexSubgroup G H d) (A : GL n G) : GL (n * d) H where
  mat := transferMat S A.mat
  inv := transferMat S A.inv
  left_inv := by rw [← transferMat_mul, A.left_inv, transferMat_id]
  right_inv := by rw [← transferMat_mul, A.right_inv, transferMat_id]

private theorem elemMat_mul_self_neg {n : Nat} {G : GroupData} (i j : Fin n) (hij : i ≠ j)
    (r : ZG G) : matMul (elemMat i j r) (elemMat i j (ZG.neg r)) = matId n G := by
  funext a b
  simp only [matMul, matId]
  by_cases ha : a = i
  · subst a
    have hsum : zgSum n (fun k => ZG.mul (elemMat i j r i k) (elemMat i j (ZG.neg r) k b)) =
        ZG.add (ZG.mul (elemMat i j r i i) (elemMat i j (ZG.neg r) i b))
               (ZG.mul (elemMat i j r i j) (elemMat i j (ZG.neg r) j b)) := by
      -- Split off the two nonzero indices i and j
      have hterm : ∀ k : Fin n,
          ZG.mul (elemMat i j r i k) (elemMat i j (ZG.neg r) k b) =
          ZG.add (if k = i then ZG.mul (elemMat i j r i i) (elemMat i j (ZG.neg r) i b) else ZG.zero G)
                 (if k = j then ZG.mul (elemMat i j r i j) (elemMat i j (ZG.neg r) j b) else ZG.zero G) := by
        intro k
        by_cases hki : k = i
        · subst hki
          rw [if_pos rfl, if_neg hij, zg_add_zero]
        · by_cases hkj : k = j
          · subst hkj
            rw [if_neg (Ne.symm hij), if_pos rfl, zg_zero_add]
          · rw [if_neg hki, if_neg hkj, zg_add_zero]
            simp only [elemMat, hkj, and_false, ↓reduceIte, Ne.symm hki, zg_zero_mul]
      rw [zgSum_congr _ _ hterm, zgSum_add]
      rw [zgSum_single i _ (fun k hk => if_neg hk), if_pos rfl]
      rw [zgSum_single j _ (fun k hk => if_neg hk), if_pos rfl]
    rw [hsum]
    simp only [elemMat, hij, Ne.symm hij, and_false, false_and, true_and, ↓reduceIte, zg_one_mul]
    by_cases hbi : i = b
    · subst b
      simp only [hij, Ne.symm hij, ↓reduceIte, zg_mul_zero, zg_add_zero]
    · by_cases hbj : j = b
      · subst b
        simp only [hbi, ↓reduceIte, zg_mul_one, zg_neg_add_self]
      · simp only [hbi, hbj, Ne.symm hbj, ↓reduceIte, zg_mul_zero, zg_add_zero]
  · rw [zgSum_single a]
    · simp only [elemMat, ha, false_and, ↓reduceIte, zg_one_mul]
    · intro k hk
      simp only [elemMat]
      have h1 : ¬ (a = i ∧ k = j) := fun hc => ha hc.1
      rw [if_neg h1, if_neg (Ne.symm hk), zg_zero_mul]

private def glElem {n : Nat} {G : GroupData} (i j : Fin n) (hij : i ≠ j) (r : ZG G) : GL n G where
  mat := elemMat i j r
  inv := elemMat i j (ZG.neg r)
  left_inv := by
    have h := elemMat_mul_self_neg i j hij (ZG.neg r)
    have hneg : ZG.neg (ZG.neg r) = r := by
      induction r using Quot.ind with
      | _ l =>
        apply Quot.sound
        intro g
        rw [zgCoeff_neg_p, zgCoeff_neg_p]
        omega
    rw [hneg] at h
    exact h
  right_inv := elemMat_mul_self_neg i j hij r

private theorem diagUnitMat_mul_inv {n : Nat} {G : GroupData} (i : Fin n) (neg : Bool) (g : G.G) :
    matMul (diagUnitMat i neg g) (diagUnitMat i neg (G.inv g)) = matId n G := by
  funext a b
  simp only [matMul, matId]
  rw [zgSum_single a]
  · simp only [diagUnitMat]
    by_cases hai : a = i
    · subst a
      by_cases hbi : i = b
      · subst b
        simp only [and_self, ↓reduceIte, zg_signedUnit_mul, G.mul_inv]
        cases neg <;> rfl
      · simp only [hbi, Ne.symm hbi, and_false, and_self, ↓reduceIte, zg_mul_zero]
    · simp only [hai, false_and, ↓reduceIte, zg_one_mul]
  · intro k hk
    simp only [diagUnitMat]
    have h1 : ¬ (a = i ∧ k = i) := fun hc => hk (by rw [hc.1, hc.2])
    rw [if_neg h1, if_neg (Ne.symm hk), zg_zero_mul]

private def glDiagUnit {n : Nat} {G : GroupData} (i : Fin n) (neg : Bool) (g : G.G) : GL n G where
  mat := diagUnitMat i neg g
  inv := diagUnitMat i neg (G.inv g)
  left_inv := by
    have h := diagUnitMat_mul_inv i neg (G.inv g)
    have hinv : G.inv (G.inv g) = g := by
      have h1 := G.inv_mul (G.inv g)
      have h2 := congrArg (fun x => G.mul x g) h1
      rw [G.mul_assoc, G.inv_mul, G.mul_one, G.one_mul] at h2
      exact h2
    rw [hinv] at h
    exact h
  right_inv := diagUnitMat_mul_inv i neg g

/-! ### Stabilization under transfer -/

private theorem whRel_cast {G : GroupData} {m n : Nat} (h : m = n) (A : GL m G) (B : GL n G)
    (hmat : ∀ (i j : Fin m), A.mat i j = B.mat ⟨i.val, h ▸ i.isLt⟩ ⟨j.val, h ▸ j.isLt⟩) :
    WhRel G ⟨m, A⟩ ⟨n, B⟩ := by
  subst h
  have hAB : A = B := gl_ext (funext fun i => funext fun j => hmat i j)
  subst hAB
  exact WhRel.refl _

private def stabGL {n : Nat} {G : GroupData} (A : GL n G) : GL (n + 1) G where
  mat := stabMat A.mat
  inv := stabMat A.inv
  left_inv := by
    funext i j
    simp only [matMul, matId, zgSum, stabMat]
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · have hlast : ZG.mul (if hi : i.val < n then if h' : n < n then A.inv ⟨i.val, hi⟩ ⟨n, h'⟩ else ZG.zero G else if n < n then ZG.zero G else ZG.one G)
                            (if h' : n < n then if hj : j.val < n then A.mat ⟨n, h'⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G) =
            ZG.zero G := by
          simp [hi, hj, zg_zero_mul]
        rw [hlast, zg_add_zero]
        have hsum : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.inv ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.mat ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            matMul A.inv A.mat ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          simp only [matMul]
          apply zgSum_congr
          intro k
          simp [hi, hj, k.isLt]
        rw [hsum, A.left_inv]
        simp only [matId]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := fun hc => hij (Fin.ext (congrArg (fun x : Fin n => x.val) hc))
          rw [if_neg hne, if_neg hij]
      · have hzero : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.inv ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.mat ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            ZG.zero G := by
          rw [zgSum_congr _ (fun _ => ZG.zero G) (fun k => by simp [hi, hj, k.isLt, zg_mul_zero])]
          exact zgSum_zero n
        rw [hzero, zg_zero_add]
        simp only [hi, hj, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, zg_zero_mul]
        have hij : i ≠ j := fun hc => hj (hc ▸ hi)
        rw [if_neg hij]
    · by_cases hj : j.val < n
      · have hzero : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.inv ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.mat ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            ZG.zero G := by
          rw [zgSum_congr _ (fun _ => ZG.zero G) (fun k => by simp [hi, hj, k.isLt, zg_zero_mul])]
          exact zgSum_zero n
        rw [hzero, zg_zero_add]
        simp only [hi, hj, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, zg_mul_zero]
        have hij : i ≠ j := fun hc => hi (hc ▸ hj)
        rw [if_neg hij]
      · have hzero : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.inv ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.mat ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            ZG.zero G := by
          rw [zgSum_congr _ (fun _ => ZG.zero G) (fun k => by simp [hi, hj, k.isLt, zg_zero_mul])]
          exact zgSum_zero n
        rw [hzero, zg_zero_add]
        simp only [hi, hj, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, zg_one_mul]
        have hij : i = j := Fin.ext (by omega)
        rw [if_pos hij]
  right_inv := by
    funext i j
    simp only [matMul, matId, zgSum, stabMat]
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · have hlast : ZG.mul (if hi : i.val < n then if h' : n < n then A.mat ⟨i.val, hi⟩ ⟨n, h'⟩ else ZG.zero G else if n < n then ZG.zero G else ZG.one G)
                            (if h' : n < n then if hj : j.val < n then A.inv ⟨n, h'⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G) =
            ZG.zero G := by
          simp [hi, hj, zg_zero_mul]
        rw [hlast, zg_add_zero]
        have hsum : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.mat ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.inv ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            matMul A.mat A.inv ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          simp only [matMul]
          apply zgSum_congr
          intro k
          simp [hi, hj, k.isLt]
        rw [hsum, A.right_inv]
        simp only [matId]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := fun hc => hij (Fin.ext (congrArg (fun x : Fin n => x.val) hc))
          rw [if_neg hne, if_neg hij]
      · have hzero : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.mat ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.inv ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            ZG.zero G := by
          rw [zgSum_congr _ (fun _ => ZG.zero G) (fun k => by simp [hi, hj, k.isLt, zg_mul_zero])]
          exact zgSum_zero n
        rw [hzero, zg_zero_add]
        simp only [hi, hj, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, zg_zero_mul]
        have hij : i ≠ j := fun hc => hj (hc ▸ hi)
        rw [if_neg hij]
    · by_cases hj : j.val < n
      · have hzero : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.mat ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.inv ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            ZG.zero G := by
          rw [zgSum_congr _ (fun _ => ZG.zero G) (fun k => by simp [hi, hj, k.isLt, zg_zero_mul])]
          exact zgSum_zero n
        rw [hzero, zg_zero_add]
        simp only [hi, hj, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, zg_mul_zero]
        have hij : i ≠ j := fun hc => hi (hc ▸ hj)
        rw [if_neg hij]
      · have hzero : zgSum n (fun k => ZG.mul
            (if hi : i.val < n then if hk : k.val < n then A.mat ⟨i.val, hi⟩ ⟨k.val, hk⟩ else ZG.zero G else if k.val < n then ZG.zero G else ZG.one G)
            (if hk : k.val < n then if hj : j.val < n then A.inv ⟨k.val, hk⟩ ⟨j.val, hj⟩ else ZG.zero G else if j.val < n then ZG.zero G else ZG.one G)) =
            ZG.zero G := by
          rw [zgSum_congr _ (fun _ => ZG.zero G) (fun k => by simp [hi, hj, k.isLt, zg_zero_mul])]
          exact zgSum_zero n
        rw [hzero, zg_zero_add]
        simp only [hi, hj, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, zg_one_mul]
        have hij : i = j := Fin.ext (by omega)
        rw [if_pos hij]

private def stabGLIter {G : GroupData} : (k : Nat) → {n : Nat} → GL n G → GL (n + k) G
  | 0, _, A => A
  | k + 1, _, A => stabGL (stabGLIter k A)

private theorem whRel_stabGLIter {G : GroupData} (k : Nat) {n : Nat} (A : GL n G) :
    WhRel G ⟨n, A⟩ ⟨n + k, stabGLIter k A⟩ := by
  induction k with
  | zero => exact WhRel.refl _
  | succ k ih =>
    exact WhRel.trans ih (WhRel.stab (stabGLIter k A) (stabGL (stabGLIter k A)) rfl)

private theorem stabGLIter_mat {G : GroupData} (k : Nat) {n : Nat} (A : GL n G)
    (i j : Fin (n + k)) :
    (stabGLIter k A).mat i j =
    if hi : i.val < n then
      if hj : j.val < n then A.mat ⟨i.val, hi⟩ ⟨j.val, hj⟩ else ZG.zero G
    else
      if j.val < n then ZG.zero G else if i = j then ZG.one G else ZG.zero G := by
  induction k with
  | zero =>
    simp [stabGLIter]
  | succ k ih =>
    change stabMat (stabGLIter k A).mat i j = _
    simp only [stabMat]
    by_cases hik : i.val < n + k
    · by_cases hjk : j.val < n + k
      · simp only [hik, hjk, ↓reduceDIte]
        rw [ih ⟨i.val, hik⟩ ⟨j.val, hjk⟩]
        by_cases hi : i.val < n
        · by_cases hj : j.val < n
          · simp only [hi, hj, ↓reduceDIte]
          · simp only [hi, hj, ↓reduceDIte]
        · by_cases hj : j.val < n
          · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
          · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.val, hik⟩ : Fin (n + k)) ≠ ⟨j.val, hjk⟩ :=
                fun hc => hij (Fin.ext (congrArg (fun x : Fin (n + k) => x.val) hc))
              rw [if_neg hne, if_neg hij]
      · simp only [hik, hjk, ↓reduceDIte]
        have hj : ¬ j.val < n := by omega
        by_cases hi : i.val < n
        · simp only [hi, hj, ↓reduceDIte]
        · have hij : i ≠ j := fun hc => hjk (hc ▸ hik)
          simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte]
    · by_cases hjk : j.val < n + k
      · simp only [hik, hjk, ↓reduceDIte, ↓reduceIte]
        have hi : ¬ i.val < n := by omega
        by_cases hj : j.val < n
        · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
        · have hij : i ≠ j := fun hc => hik (hc ▸ hjk)
          simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte]
      · simp only [hik, hjk, ↓reduceDIte, ↓reduceIte]
        have hj : ¬ j.val < n := by omega
        have hij : i = j := Fin.ext (by omega)
        simp only [hj, hij, ↓reduceDIte, ↓reduceIte]

/-! ### Off-diagonal block elementary matrices under transfer -/

private theorem whRel_blockElemLeft {G : GroupData} {n d : Nat} (hd : 0 < d)
    (i j : Fin n) (hij : i ≠ j) (B : Fin d → Fin d → ZG G) (A : GL (n * d) G) :
    ∃ C : GL (n * d) G,
      (∀ (a b : Fin (n * d)),
        C.mat a b =
          if a.val / d = i.val ∧ b.val / d = j.val then
            B ⟨a.val % d, Nat.mod_lt a.val hd⟩ ⟨b.val % d, Nat.mod_lt b.val hd⟩
          else if a = b then ZG.one G else ZG.zero G) ∧
      WhRel G ⟨n * d, glMul C A⟩ ⟨n * d, A⟩ := by
  suffices h : ∀ (k : Nat), k ≤ d * d →
      ∃ C : GL (n * d) G,
        (∀ (a b : Fin (n * d)),
          C.mat a b =
            if a.val / d = i.val ∧ b.val / d = j.val ∧ (a.val % d) * d + (b.val % d) < k then
              B ⟨a.val % d, Nat.mod_lt a.val hd⟩ ⟨b.val % d, Nat.mod_lt b.val hd⟩
            else if a = b then ZG.one G else ZG.zero G) ∧
        WhRel G ⟨n * d, glMul C A⟩ ⟨n * d, A⟩ by
    rcases h (d * d) (Nat.le_refl _) with ⟨C, hCmat, hCrel⟩
    refine ⟨C, fun a b => ?_, hCrel⟩
    rw [hCmat a b]
    have hlt : (a.val % d) * d + (b.val % d) < d * d := by
      have ha := Nat.mod_lt a.val hd
      have hb := Nat.mod_lt b.val hd
      have : (a.val % d + 1) * d ≤ d * d := Nat.mul_le_mul_right d ha
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    simp [hlt]
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨glId (n * d) G, ?_, ?_⟩
    · intro a b
      simp [glId, matId]
    · have heq : glMul (glId (n * d) G) A = A := gl_ext (matMul_id_left A.mat)
      rw [heq]
      exact WhRel.refl _
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨C, hCmat, hCrel⟩
    have hkd : k / d < d := Nat.div_lt_of_lt_mul (by omega)
    let p : Fin d := ⟨k / d, hkd⟩
    let q : Fin d := ⟨k % d, Nat.mod_lt k hd⟩
    have hrow_lt : i.val * d + p.val < n * d := by
      have : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hcol_lt : j.val * d + q.val < n * d := by
      have : (j.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d j.isLt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    let row : Fin (n * d) := ⟨i.val * d + p.val, hrow_lt⟩
    let col : Fin (n * d) := ⟨j.val * d + q.val, hcol_lt⟩
    have hrow_div : row.val / d = i.val := by
      simp only [row]
      rw [Nat.mul_comm i.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.isLt, Nat.add_zero]
    have hrow_mod : row.val % d = p.val := by
      simp only [row]
      rw [Nat.mul_comm i.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
    have hcol_div : col.val / d = j.val := by
      simp only [col]
      rw [Nat.mul_comm j.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have hcol_mod : col.val % d = q.val := by
      simp only [col]
      rw [Nat.mul_comm j.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    have hrc_ne : row ≠ col := by
      intro heq
      have hdiv := congrArg (fun x : Fin (n * d) => x.val / d) heq
      rw [hrow_div, hcol_div] at hdiv
      exact hij (Fin.ext hdiv)
    let E := glElem row col hrc_ne (B p q)
    refine ⟨glMul E C, ?_, ?_⟩
    · intro a b
      simp only [glMul, matMul, E, glElem]
      by_cases ha : a = row
      · subst ha
        -- Split sum into a = row and col
        have hterm : ∀ x : Fin (n * d),
            ZG.mul (elemMat row col (B p q) row x) (C.mat x b) =
            ZG.add (if x = row then ZG.mul (elemMat row col (B p q) row row) (C.mat row b) else ZG.zero G)
                   (if x = col then ZG.mul (elemMat row col (B p q) row col) (C.mat col b) else ZG.zero G) := by
          intro x
          by_cases hxr : x = row
          · subst hxr; rw [if_pos rfl, if_neg hrc_ne, zg_add_zero]
          · by_cases hxc : x = col
            · subst hxc; rw [if_neg (Ne.symm hrc_ne), if_pos rfl, zg_zero_add]
            · rw [if_neg hxr, if_neg hxc, zg_add_zero]
              simp only [elemMat, hxc, and_false, ↓reduceIte, Ne.symm hxr, zg_zero_mul]
        rw [zgSum_congr _ _ hterm, zgSum_add]
        rw [zgSum_single row _ (fun x hx => if_neg hx), if_pos rfl]
        rw [zgSum_single col _ (fun x hx => if_neg hx), if_pos rfl]
        simp only [elemMat, hrc_ne, and_false, and_self, ↓reduceIte, zg_one_mul]
        -- Note C.mat col b = if col = b then 1 else 0 because col / d = j ≠ i
        have hCcol : C.mat col b = if col = b then ZG.one G else ZG.zero G := by
          rw [hCmat col b, hcol_div]
          have hji : j.val ≠ i.val := fun hc => hij (Fin.ext hc.symm)
          simp [hji]
        rw [hCcol, hCmat row b]
        by_cases hb : col = b
        · subst hb
          rw [if_pos rfl, zg_mul_one]
          have hidx : (row.val % d) * d + (col.val % d) = k := by
            rw [hrow_mod, hcol_mod]
            simp only [p, q]
            have := Nat.div_add_mod k d
            rw [Nat.mul_comm] at this
            exact this
          have hnotlt : ¬ (row.val % d) * d + (col.val % d) < k := by omega
          have hlt : (row.val % d) * d + (col.val % d) < k + 1 := by omega
          rw [if_neg (fun hc => hnotlt hc.2.2), if_neg hrc_ne, zg_zero_add]
          rw [if_pos ⟨hrow_div, hcol_div, hlt⟩]
          have hp_eq : (⟨row.val % d, Nat.mod_lt row.val hd⟩ : Fin d) = p := Fin.ext hrow_mod
          have hq_eq : (⟨col.val % d, Nat.mod_lt col.val hd⟩ : Fin d) = q := Fin.ext hcol_mod
          simp only [hp_eq, hq_eq]
        · rw [if_neg hb, zg_mul_zero, zg_add_zero]
          by_cases hcond : row.val / d = i.val ∧ b.val / d = j.val
          · have hne_k : (row.val % d) * d + (b.val % d) ≠ k := by
              intro heq
              apply hb
              apply Fin.ext
              have h1 := Nat.div_add_mod b.val d
              have h2 := Nat.div_add_mod k d
              have hb_mod : b.val % d = k % d := by
                have hm := congrArg (fun x => x % d) heq
                rw [Nat.mul_comm (row.val % d) d, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt b.val hd)] at hm
                exact hm
              simp only [col, q]
              rw [hcond.2, hb_mod] at h1
              rw [Nat.mul_comm] at h1
              omega
            have hiff_lt : (row.val % d) * d + (b.val % d) < k ↔ (row.val % d) * d + (b.val % d) < k + 1 := by
              omega
            by_cases hlt : (row.val % d) * d + (b.val % d) < k
            · rw [if_pos ⟨hcond.1, hcond.2, hlt⟩, if_pos ⟨hcond.1, hcond.2, hiff_lt.mp hlt⟩]
            · have h1 : ¬ (row.val / d = i.val ∧ b.val / d = j.val ∧ (row.val % d) * d + (b.val % d) < k) :=
                fun hc => hlt hc.2.2
              have h2 : ¬ (row.val / d = i.val ∧ b.val / d = j.val ∧ (row.val % d) * d + (b.val % d) < k + 1) :=
                fun hc => hlt (hiff_lt.mpr hc.2.2)
              rw [if_neg h1, if_neg h2]
          · have h1 : ¬ (row.val / d = i.val ∧ b.val / d = j.val ∧ (row.val % d) * d + (b.val % d) < k) :=
              fun hc => hcond ⟨hc.1, hc.2.1⟩
            have h2 : ¬ (row.val / d = i.val ∧ b.val / d = j.val ∧ (row.val % d) * d + (b.val % d) < k + 1) :=
              fun hc => hcond ⟨hc.1, hc.2.1⟩
            rw [if_neg h1, if_neg h2]
      · rw [zgSum_single a]
        · simp only [elemMat, ha, false_and, ↓reduceIte, zg_one_mul, hCmat a b]
          by_cases hcond : a.val / d = i.val ∧ b.val / d = j.val
          · have hne_k : (a.val % d) * d + (b.val % d) ≠ k := by
              intro heq
              apply ha
              apply Fin.ext
              have h1 := Nat.div_add_mod a.val d
              have ha_mod : a.val % d = k / d := by
                have hm := congrArg (fun x => x / d) heq
                rw [Nat.mul_comm (a.val % d) d, Nat.mul_add_div hd,
                    Nat.div_eq_of_lt (Nat.mod_lt b.val hd), Nat.add_zero] at hm
                exact hm
              simp only [row, p]
              rw [hcond.1, ha_mod] at h1
              rw [Nat.mul_comm] at h1
              omega
            have hiff_lt : (a.val % d) * d + (b.val % d) < k ↔ (a.val % d) * d + (b.val % d) < k + 1 := by
              omega
            by_cases hlt : (a.val % d) * d + (b.val % d) < k
            · rw [if_pos ⟨hcond.1, hcond.2, hlt⟩, if_pos ⟨hcond.1, hcond.2, hiff_lt.mp hlt⟩]
            · have h1 : ¬ (a.val / d = i.val ∧ b.val / d = j.val ∧ (a.val % d) * d + (b.val % d) < k) :=
                fun hc => hlt hc.2.2
              have h2 : ¬ (a.val / d = i.val ∧ b.val / d = j.val ∧ (a.val % d) * d + (b.val % d) < k + 1) :=
                fun hc => hlt (hiff_lt.mpr hc.2.2)
              rw [if_neg h1, if_neg h2]
          · have h1 : ¬ (a.val / d = i.val ∧ b.val / d = j.val ∧ (a.val % d) * d + (b.val % d) < k) :=
              fun hc => hcond ⟨hc.1, hc.2.1⟩
            have h2 : ¬ (a.val / d = i.val ∧ b.val / d = j.val ∧ (a.val % d) * d + (b.val % d) < k + 1) :=
              fun hc => hcond ⟨hc.1, hc.2.1⟩
            rw [if_neg h1, if_neg h2]
        · intro x hx
          simp only [elemMat]
          have h1 : ¬ (a = row ∧ x = col) := fun hc => ha hc.1
          rw [if_neg h1, if_neg (Ne.symm hx), zg_zero_mul]
    · have hassoc : glMul (glMul E C) A = glMul E (glMul C A) :=
        gl_ext (matMul_assoc E.mat C.mat A.mat)
      rw [hassoc]
      exact WhRel.trans (WhRel.elemLeft row col hrc_ne (B p q) (glMul C A) (glMul E (glMul C A)) rfl) hCrel

/-! ### Swap matrices, permutations, and diagonal trivial-unit matrices -/

private def swapFn {m : Nat} (a b : Fin m) (x : Fin m) : Fin m :=
  if x = a then b else if x = b then a else x

private theorem swapFn_invol {m : Nat} (a b x : Fin m) :
    swapFn a b (swapFn a b x) = x := by
  simp only [swapFn]
  by_cases hxa : x = a
  · subst x
    by_cases hab : b = a
    · subst b; simp
    · simp [hab]
  · by_cases hxb : x = b
    · subst x; simp [hxa]
    · simp [hxa, hxb]

private def permMat {m : Nat} (G : GroupData) (π : Fin m → Fin m) : Mat m G :=
  fun i j => if π j = i then ZG.one G else ZG.zero G

private def glPerm {m : Nat} (G : GroupData) (π πinv : Fin m → Fin m)
    (hl : ∀ x, πinv (π x) = x) (hr : ∀ x, π (πinv x) = x) : GL m G where
  mat := permMat G π
  inv := permMat G πinv
  left_inv := by
    funext i j
    simp only [matMul, permMat, matId]
    rw [zgSum_single (π j)]
    · rw [if_pos rfl, hl j, zg_mul_one]; by_cases hij : i = j <;> simp [hij, Ne.symm]
    · intro k hk
      rw [if_neg (Ne.symm hk), zg_mul_zero]
  right_inv := by
    funext i j
    simp only [matMul, permMat, matId]
    rw [zgSum_single (πinv j)]
    · rw [if_pos rfl, hr j, zg_mul_one]; by_cases hij : i = j <;> simp [hij, Ne.symm]
    · intro k hk
      rw [if_neg (Ne.symm hk), zg_mul_zero]

private theorem permMat_comp {m : Nat} (G : GroupData) (π₁ π₂ : Fin m → Fin m) :
    matMul (permMat G π₁) (permMat G π₂) = permMat G (fun x => π₁ (π₂ x)) := by
  funext i j
  simp only [matMul, permMat]
  rw [zgSum_single (π₂ j)]
  · rw [if_pos rfl, zg_mul_one]
  · intro k hk
    rw [if_neg (Ne.symm hk), zg_mul_zero]

private theorem matMul_elemMat_left {m : Nat} {G : GroupData} (a b : Fin m) (hab : a ≠ b)
    (r : ZG G) (M : Mat m G) (i j : Fin m) :
    matMul (elemMat a b r) M i j =
    if i = a then ZG.add (M a j) (ZG.mul r (M b j)) else M i j := by
  simp only [matMul]
  by_cases hi : i = a
  · subst i
    rw [if_pos rfl]
    have hterm : ∀ k : Fin m,
        ZG.mul (elemMat a b r a k) (M k j) =
        ZG.add (if k = a then M a j else ZG.zero G)
               (if k = b then ZG.mul r (M b j) else ZG.zero G) := by
      intro k
      by_cases hka : k = a
      · subst k
        simp only [elemMat, hab, and_false, ↓reduceIte, zg_add_zero, zg_one_mul]
      · by_cases hkb : k = b
        · subst k
          simp only [elemMat, Ne.symm hab, and_self, ↓reduceIte, zg_zero_add]
        · simp only [elemMat, hka, hkb, Ne.symm hka, and_false, ↓reduceIte, zg_add_zero, zg_zero_mul]
    rw [zgSum_congr _ _ hterm, zgSum_add]
    rw [zgSum_single a _ (fun k hk => if_neg hk), if_pos rfl]
    rw [zgSum_single b _ (fun k hk => if_neg hk), if_pos rfl]
  · rw [if_neg hi, zgSum_single i]
    · simp only [elemMat, hi, false_and, ↓reduceIte, zg_one_mul]
    · intro k hk
      simp only [elemMat, hi, false_and, Ne.symm hk, ↓reduceIte, zg_zero_mul]

private theorem matMul_diagUnitMat_left {m : Nat} {G : GroupData} (a : Fin m)
    (neg : Bool) (g : G.G) (M : Mat m G) (i j : Fin m) :
    matMul (diagUnitMat a neg g) M i j =
    if i = a then ZG.mul (ZG.signedUnit G neg g) (M a j) else M i j := by
  simp only [matMul]
  rw [zgSum_single i]
  · simp only [diagUnitMat]
    by_cases hi : i = a
    · subst i; simp only [and_self, ↓reduceIte]
    · simp only [hi, false_and, ↓reduceIte, zg_one_mul]
  · intro k hk
    simp only [diagUnitMat]
    have h1 : ¬ (i = a ∧ k = a) := fun hc => hk (by rw [hc.1, hc.2])
    rw [if_neg h1, if_neg (Ne.symm hk), zg_zero_mul]

private theorem swapMat_factor {m : Nat} (G : GroupData) (a b : Fin m) (hab : a ≠ b) :
    matMul (diagUnitMat b true G.one)
      (matMul (elemMat a b (ZG.one G))
        (matMul (elemMat b a (ZG.neg (ZG.one G)))
          (elemMat a b (ZG.one G)))) = permMat G (swapFn a b) := by
  funext i j
  rw [matMul_diagUnitMat_left]
  rw [matMul_elemMat_left a b hab, matMul_elemMat_left a b hab]
  rw [matMul_elemMat_left b a (Ne.symm hab), matMul_elemMat_left b a (Ne.symm hab)]
  rw [matMul_elemMat_left b a (Ne.symm hab)]
  simp only [elemMat, permMat, swapFn, zg_signedUnit_true_one]
  by_cases hi_a : i = a
  · subst i
    by_cases hjb : j = b
    · subst j
      simp only [hab, Ne.symm hab, and_self, false_and, ↓reduceIte,
                 zg_neg_mul, zg_one_mul, zg_add_neg_self, zg_add_zero]
    · by_cases hja : j = a
      · subst j
        simp only [hab, Ne.symm hab, and_false, ↓reduceIte,
                   zg_neg_mul, zg_one_mul, zg_zero_add, zg_add_neg_self]
      · simp only [hab, Ne.symm hab, hja, hjb, Ne.symm hja, Ne.symm hjb,
                   and_false, ↓reduceIte, zg_mul_zero, zg_add_zero]
  · by_cases hi_b : i = b
    · subst i
      by_cases hja : j = a
      · subst j
        simp only [hab, Ne.symm hab, and_false, ↓reduceIte,
                   zg_zero_add, zg_mul_one, zg_neg_one_mul_neg_one]
      · by_cases hjb : j = b
        · subst j
          simp only [hab, Ne.symm hab, and_self, false_and, ↓reduceIte,
                     zg_neg_mul, zg_one_mul, zg_add_neg_self, zg_mul_zero]
        · simp only [Ne.symm hab, hja, hjb, Ne.symm hja, Ne.symm hjb,
                     and_false, ↓reduceIte, zg_mul_zero, zg_add_zero]
    · by_cases hja : j = a
      · subst j
        simp only [hi_a, hi_b, Ne.symm hi_b, false_and, ↓reduceIte]
      · by_cases hjb : j = b
        · subst j
          simp only [hi_a, hi_b, Ne.symm hi_a, Ne.symm hab, false_and, ↓reduceIte]
        · by_cases hji : j = i
          · subst j
            simp only [hi_a, hi_b, false_and, ↓reduceIte]
          · simp only [hi_a, hi_b, hja, hjb, hji, Ne.symm hji, false_and, ↓reduceIte]

private theorem whRel_swapLeft {m : Nat} {G : GroupData} (a b : Fin m) (hab : a ≠ b)
    (A : GL m G) :
    WhRel G ⟨m, glMul (glPerm G (swapFn a b) (swapFn a b) (swapFn_invol a b) (swapFn_invol a b)) A⟩
            ⟨m, A⟩ := by
  let E1 := glElem a b hab (ZG.one G)
  let E2 := glElem b a (Ne.symm hab) (ZG.neg (ZG.one G))
  let E3 := glElem a b hab (ZG.one G)
  let D  := glDiagUnit b true G.one
  let A1 := glMul E3 A
  let A2 := glMul E2 A1
  let A3 := glMul E1 A2
  let A4 := glMul D A3
  have h1 : WhRel G ⟨m, A1⟩ ⟨m, A⟩ := WhRel.elemLeft a b hab (ZG.one G) A A1 rfl
  have h2 : WhRel G ⟨m, A2⟩ ⟨m, A1⟩ := WhRel.elemLeft b a (Ne.symm hab) (ZG.neg (ZG.one G)) A1 A2 rfl
  have h3 : WhRel G ⟨m, A3⟩ ⟨m, A2⟩ := WhRel.elemLeft a b hab (ZG.one G) A2 A3 rfl
  have h4 : WhRel G ⟨m, A4⟩ ⟨m, A3⟩ := WhRel.diagLeft b true G.one A3 A4 rfl
  have htot : WhRel G ⟨m, A4⟩ ⟨m, A⟩ := WhRel.trans h4 (WhRel.trans h3 (WhRel.trans h2 h1))
  have hmat : A4.mat = (glMul (glPerm G (swapFn a b) (swapFn a b) (swapFn_invol a b) (swapFn_invol a b)) A).mat := by
    simp only [A4, A3, A2, A1, D, E1, E2, E3, glMul, glDiagUnit, glElem, glPerm]
    rw [← matMul_assoc, ← matMul_assoc, ← matMul_assoc,
        matMul_assoc (diagUnitMat b true G.one),
        matMul_assoc (diagUnitMat b true G.one),
        matMul_assoc (elemMat a b (ZG.one G)),
        swapMat_factor G a b hab]
  rw [gl_ext hmat] at htot
  exact htot

private theorem whRel_permLeft {m : Nat} {G : GroupData} (π πinv : Fin m → Fin m)
    (hl : ∀ x, πinv (π x) = x) (hr : ∀ x, π (πinv x) = x) (A : GL m G) :
    WhRel G ⟨m, glMul (glPerm G π πinv hl hr) A⟩ ⟨m, A⟩ := by
  suffices h : ∀ (k : Nat), k ≤ m →
      ∀ (σ σinv : Fin m → Fin m)
        (hsl : ∀ x, σinv (σ x) = x) (hsr : ∀ x, σ (σinv x) = x),
        (∀ x : Fin m, k ≤ x.val → σ x = x) →
        WhRel G ⟨m, glMul (glPerm G σ σinv hsl hsr) A⟩ ⟨m, A⟩ by
    exact h m (Nat.le_refl m) π πinv hl hr (fun x hx => by have := x.isLt; omega)
  intro k
  induction k with
  | zero =>
    intro _ σ σinv hsl hsr hfix
    have hid : (glMul (glPerm G σ σinv hsl hsr) A) = A := by
      apply gl_ext
      have hσ : permMat G σ = matId m G := by
        funext i j
        simp only [permMat, matId, hfix j (Nat.zero_le _)]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg (Ne.symm hij), if_neg hij]
      simp only [glMul, glPerm, hσ, matMul_id_left]
    rw [hid]
    exact WhRel.refl _
  | succ k ih =>
    intro hk σ σinv hsl hsr hfix
    let a : Fin m := ⟨k, by omega⟩
    let b : Fin m := σ a
    by_cases hab : a = b
    · apply ih (by omega) σ σinv hsl hsr
      intro x hx
      by_cases hxk : x.val = k
      · have hxa : x = a := Fin.ext hxk
        rw [hxa]; exact hab.symm
      · exact hfix x (by omega)
    · have hb_le : b.val ≤ k := by
        apply Classical.byContradiction; intro hgt
        have hge : k + 1 ≤ b.val := by omega
        have hfb : σ b = b := hfix b hge
        have heq : b = a := by
          have := congrArg σinv hfb
          rw [hsl, show σinv b = a from hsl a] at this
          exact this
        exact hab heq.symm
      let σ' : Fin m → Fin m := fun x => swapFn a b (σ x)
      let σ'inv : Fin m → Fin m := fun x => σinv (swapFn a b x)
      have hsl' : ∀ x, σ'inv (σ' x) = x := fun x => by
        simp only [σ', σ'inv, swapFn_invol, hsl]
      have hsr' : ∀ x, σ' (σ'inv x) = x := fun x => by
        simp only [σ', σ'inv, hsr, swapFn_invol]
      have hfix' : ∀ x : Fin m, k ≤ x.val → σ' x = x := by
        intro x hx
        by_cases hxk : x.val = k
        · have hxa : x = a := Fin.ext hxk
          subst hxa
          simp only [σ', b, swapFn, Ne.symm hab, ↓reduceIte]
        · have hxgt : k + 1 ≤ x.val := by omega
          have hfx : σ x = x := hfix x hxgt
          have hxa : x ≠ a := fun hc => hxk (congrArg Fin.val hc)
          have hxb : x ≠ b := fun hc => by have := congrArg Fin.val hc; omega
          simp only [σ', hfx, swapFn, if_neg hxa, if_neg hxb]
      have hih := ih (by omega) σ' σ'inv hsl' hsr' hfix'
      have hsw := whRel_swapLeft a b hab (glMul (glPerm G σ' σ'inv hsl' hsr') A)
      have hcomp : glMul (glPerm G (swapFn a b) (swapFn a b) (swapFn_invol a b) (swapFn_invol a b))
                         (glMul (glPerm G σ' σ'inv hsl' hsr') A) =
                   glMul (glPerm G σ σinv hsl hsr) A := by
        apply gl_ext
        simp only [glMul, glPerm]
        rw [← matMul_assoc, permMat_comp]
        congr 1
        funext i j
        simp only [permMat, σ', swapFn_invol]
      rw [hcomp] at hsw
      exact WhRel.trans hsw hih

private theorem whRel_diagBlockLeft {G : GroupData} {m : Nat}
    (P : Fin m → Bool) (neg : Bool) (u : Fin m → G.G) (A : GL m G) :
    ∃ D : GL m G,
      (∀ i j : Fin m, D.mat i j =
        if i = j then (if P i then ZG.signedUnit G neg (u i) else ZG.one G) else ZG.zero G) ∧
      WhRel G ⟨m, glMul D A⟩ ⟨m, A⟩ := by
  suffices h : ∀ (k : Nat), k ≤ m →
      ∃ D : GL m G,
        (∀ i j : Fin m, D.mat i j =
          if i = j then (if i.val < k ∧ P i then ZG.signedUnit G neg (u i) else ZG.one G)
          else ZG.zero G) ∧
        WhRel G ⟨m, glMul D A⟩ ⟨m, A⟩ by
    rcases h m (Nat.le_refl m) with ⟨D, hDmat, hDrel⟩
    refine ⟨D, fun i j => ?_, hDrel⟩
    rw [hDmat i j]
    simp [i.isLt]
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨glId m G, ?_, ?_⟩
    · intro i j; simp [glId, matId]
    · have heq : glMul (glId m G) A = A := gl_ext (matMul_id_left A.mat)
      rw [heq]; exact WhRel.refl _
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨D, hDmat, hDrel⟩
    let a : Fin m := ⟨k, by omega⟩
    by_cases hPa : P a
    · let Du := glDiagUnit a neg (u a)
      refine ⟨glMul Du D, ?_, ?_⟩
      · intro i j
        simp only [glMul, Du, glDiagUnit]
        rw [matMul_diagUnitMat_left]
        by_cases hia : i = a
        · subst i
          rw [if_pos rfl, hDmat a j]
          by_cases haj : a = j
          · subst j
            have hnotlt : ¬ a.val < k := by simp [a]
            have hlt : a.val < k + 1 := by simp [a]
            simp only [hnotlt, false_and, ↓reduceIte, zg_mul_one, hlt, hPa, and_self]
          · simp only [haj, ↓reduceIte, zg_mul_zero]
        · rw [if_neg hia, hDmat i j]
          by_cases hij : i = j
          · subst j
            have hne : i.val ≠ k := fun hc => hia (Fin.ext hc)
            have hiff : i.val < k ↔ i.val < k + 1 := by omega
            by_cases hlt : i.val < k
            · simp only [hlt, hiff.mp hlt, true_and, ↓reduceIte]
            · have hlt' : ¬ i.val < k + 1 := fun h' => hlt (hiff.mpr h')
              simp only [hlt, hlt', false_and, ↓reduceIte]
          · simp only [hij, ↓reduceIte]
      · have hassoc : glMul (glMul Du D) A = glMul Du (glMul D A) :=
          gl_ext (matMul_assoc Du.mat D.mat A.mat)
        rw [hassoc]
        exact WhRel.trans (WhRel.diagLeft a neg (u a) (glMul D A) (glMul Du (glMul D A)) rfl) hDrel
    · refine ⟨D, ?_, hDrel⟩
      intro i j
      rw [hDmat i j]
      by_cases hij : i = j
      · subst j
        by_cases hia : i = a
        · subst i
          have hPaf : P a = false := by cases h : P a; rfl; exact absurd h hPa
          simp only [hPaf, Bool.false_eq_true, and_false, ↓reduceIte]
        · have hne : i.val ≠ k := fun hc => hia (Fin.ext hc)
          have hiff : i.val < k ↔ i.val < k + 1 := by omega
          by_cases hlt : i.val < k
          · simp only [hlt, hiff.mp hlt, true_and, ↓reduceIte]
          · have hlt' : ¬ i.val < k + 1 := fun h' => hlt (hiff.mpr h')
            simp only [hlt, hlt', false_and, ↓reduceIte]
      · rw [if_neg hij, if_neg hij]

/-! ### Main Whitehead transfer theorem -/

private theorem whRel_transfer {G H : GroupData} {d : Nat}
    (S : FiniteIndexSubgroup G H d) {x y : Σ n, GL n G} (h : WhRel G x y) :
    WhRel H ⟨x.1 * d, glTransfer S x.2⟩ ⟨y.1 * d, glTransfer S y.2⟩ := by
  have hd := finiteIndex_pos S
  induction h with
  | refl x => exact WhRel.refl _
  | symm _ ih => exact WhRel.symm ih
  | trans _ _ ih₁ ih₂ => exact WhRel.trans ih₁ ih₂
  | stab A As hAs =>
    rename_i n
    have hdim : n * d + d = (n + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    have hiter := whRel_stabGLIter d (glTransfer S A)
    have hcast : WhRel H ⟨n * d + d, stabGLIter d (glTransfer S A)⟩ ⟨(n + 1) * d, glTransfer S As⟩ := by
      apply whRel_cast hdim
      intro a b
      rw [stabGLIter_mat]
      simp only [glTransfer, transferMat, hd, ↓reduceDIte, hAs, stabMat]
      by_cases ha : a.val < n * d
      · have haq : a.val / d < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ ha)
        by_cases hb : b.val < n * d
        · have hbq : b.val / d < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ hb)
          simp [ha, hb, haq, hbq]
        · have hbq : ¬ b.val / d < n := by
            intro hc
            have := Nat.div_add_mod b.val d
            have hm := Nat.mod_lt b.val hd
            have : (b.val / d + 1) * d ≤ n * d := Nat.mul_le_mul_right d hc
            rw [Nat.add_mul, Nat.one_mul] at this
            rw [Nat.mul_comm] at this
            omega
          simp [ha, hb, haq, hbq, transferElem_zero]
      · have haq : ¬ a.val / d < n := by
          intro hc
          have := Nat.div_add_mod a.val d
          have hm := Nat.mod_lt a.val hd
          have : (a.val / d + 1) * d ≤ n * d := Nat.mul_le_mul_right d hc
          rw [Nat.add_mul, Nat.one_mul] at this
          rw [Nat.mul_comm] at this
          omega
        by_cases hb : b.val < n * d
        · have hbq : b.val / d < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ hb)
          simp [ha, hb, haq, hbq, transferElem_zero]
        · have hbq : ¬ b.val / d < n := by
            intro hc
            have := Nat.div_add_mod b.val d
            have hm := Nat.mod_lt b.val hd
            have : (b.val / d + 1) * d ≤ n * d := Nat.mul_le_mul_right d hc
            rw [Nat.add_mul, Nat.one_mul] at this
            rw [Nat.mul_comm] at this
            omega
          simp only [ha, hb, haq, hbq, ↓reduceDIte, ↓reduceIte, transferElem_one]
          have ha_lt : a.val < d * (n + 1) := by
            have h := a.isLt; rw [Nat.mul_comm d (n + 1), ← hdim]; exact h
          have hb_lt : b.val < d * (n + 1) := by
            have h := b.isLt; rw [Nat.mul_comm d (n + 1), ← hdim]; exact h
          have ha_eq : a.val / d = n := by
            have := Nat.div_lt_of_lt_mul ha_lt; omega
          have hb_eq : b.val / d = n := by
            have := Nat.div_lt_of_lt_mul hb_lt; omega
          by_cases hab : a = b
          · subst hab; simp
          · have hrm : (⟨a.val % d, Nat.mod_lt a.val hd⟩ : Fin d) ≠ ⟨b.val % d, Nat.mod_lt b.val hd⟩ := by
              intro hc
              apply hab
              apply Fin.ext
              have h1 := Nat.div_add_mod a.val d
              have h2 := Nat.div_add_mod b.val d
              have h3 : a.val % d = b.val % d := congrArg (fun x : Fin d => x.val) hc
              rw [ha_eq, h3] at h1
              rw [hb_eq] at h2
              omega
            rw [if_neg hab, if_neg hrm]
    exact WhRel.trans hiter hcast
  | elemLeft i j hij r A B hB =>
    rename_i n
    rcases whRel_blockElemLeft hd i j hij (fun p q => transferElem S r p q) (glTransfer S A) with
      ⟨C, hCmat, hCrel⟩
    have hCeq : C.mat = transferMat S (elemMat i j r) := by
      funext a b
      rw [hCmat a b]
      simp only [transferMat, hd, ↓reduceDIte, elemMat]
      by_cases hcond : a.val / d = i.val ∧ b.val / d = j.val
      · have hfin : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) = i ∧
                    (⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ : Fin n) = j :=
          ⟨Fin.ext hcond.1, Fin.ext hcond.2⟩
        rw [if_pos hcond, if_pos hfin]
      · have hfin : ¬ ((⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) = i ∧
                       (⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ : Fin n) = j) :=
          fun hc => hcond ⟨congrArg Fin.val hc.1, congrArg Fin.val hc.2⟩
        rw [if_neg hcond, if_neg hfin]
        by_cases hq : a.val / d = b.val / d
        · have hfq : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) =
                     ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ := Fin.ext hq
          rw [if_pos hfq, transferElem_one]
          by_cases hr : a.val % d = b.val % d
          · have hab : a = b := by
              apply Fin.ext
              have h1 := Nat.div_add_mod a.val d
              have h2 := Nat.div_add_mod b.val d
              rw [hq, hr] at h1
              omega
            rw [if_pos hab, if_pos (Fin.ext hr)]
          · have hab : a ≠ b := fun hc => hr (by rw [hc])
            have hfr : (⟨a.val % d, Nat.mod_lt a.val hd⟩ : Fin d) ≠ ⟨b.val % d, Nat.mod_lt b.val hd⟩ :=
              fun hc => hr (congrArg Fin.val hc)
            rw [if_neg hab, if_neg hfr]
        · have hfq : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) ≠
                     ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ :=
            fun hc => hq (congrArg Fin.val hc)
          have hab : a ≠ b := fun hc => hq (by rw [hc])
          rw [if_neg hab, if_neg hfq, transferElem_zero]
    have hBeq : glTransfer S B = glMul C (glTransfer S A) := by
      apply gl_ext
      simp only [glTransfer, glMul, hB, transferMat_mul, hCeq]
    rw [hBeq]
    exact hCrel
  | diagLeft i neg g A B hB =>
    rename_i n
    -- Define the coset permutation σ on block i and its inverse σinv
    let σ : Fin d → Fin d := fun q => (S.decomp (G.mul g (S.transversal q))).1
    let u : Fin d → H.G := fun q => (S.decomp (G.mul g (S.transversal q))).2
    let σinv : Fin d → Fin d := fun p => (S.decomp (G.mul (G.inv g) (S.transversal p))).1
    have hσ_left : ∀ q : Fin d, σinv (σ q) = q := by
      intro q
      have hspec := S.decomp_spec (G.mul g (S.transversal q))
      have hmul : G.mul (G.inv g) (S.transversal (σ q)) = G.mul (S.transversal q) (S.incl (H.inv (u q))) := by
        have h1 := congrArg (G.mul (G.inv g)) hspec
        rw [← G.mul_assoc (G.inv g) g, G.inv_mul, G.one_mul] at h1
        have h2 := congrArg (fun x => G.mul x (G.inv (S.incl (u q)))) h1
        rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, ← incl_inv S (u q)] at h2
        exact h2
      simp only [σinv, hmul, S.decomp_unique]
    have hσ_right : ∀ p : Fin d, σ (σinv p) = p := by
      intro p
      have hspec := S.decomp_spec (G.mul (G.inv g) (S.transversal p))
      let h1 := (S.decomp (G.mul (G.inv g) (S.transversal p))).2
      have hmul : G.mul g (S.transversal (σinv p)) = G.mul (S.transversal p) (S.incl (H.inv h1)) := by
        have h2 := congrArg (G.mul g) hspec
        rw [← G.mul_assoc g (G.inv g), G.mul_inv, G.one_mul] at h2
        have h3 := congrArg (fun x => G.mul x (G.inv (S.incl h1))) h2
        rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, ← incl_inv S h1] at h3
        exact h3
      simp only [σ, hmul, S.decomp_unique]
    -- Lift σ to Fin (n * d) acting only on block i
    let π : Fin (n * d) → Fin (n * d) := fun x =>
      if x.val / d = i.val then
        ⟨i.val * d + (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).val, by
          have : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
          rw [Nat.add_mul, Nat.one_mul] at this
          have := (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).isLt
          omega⟩
      else x
    let πinv : Fin (n * d) → Fin (n * d) := fun x =>
      if x.val / d = i.val then
        ⟨i.val * d + (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).val, by
          have : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
          rw [Nat.add_mul, Nat.one_mul] at this
          have := (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).isLt
          omega⟩
      else x
    have hπ_left : ∀ x : Fin (n * d), πinv (π x) = x := by
      intro x
      simp only [π, πinv]
      by_cases hx : x.val / d = i.val
      · rw [if_pos hx]
        have hdiv : (i.val * d + (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) / d = i.val := by
          rw [Nat.mul_comm i.val d, Nat.mul_add_div hd,
              Nat.div_eq_of_lt (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).isLt, Nat.add_zero]
        have hmod : (i.val * d + (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) % d =
            (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).val := by
          rw [Nat.mul_comm i.val d, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).isLt]
        rw [if_pos hdiv]
        apply Fin.ext
        have hfin : (⟨(i.val * d + (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) % d, Nat.mod_lt _ hd⟩ : Fin d) =
            σ ⟨x.val % d, Nat.mod_lt x.val hd⟩ := Fin.ext hmod
        change i.val * d + (σinv ⟨(i.val * d + (σ ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) % d, Nat.mod_lt _ hd⟩).val = x.val
        rw [hfin, hσ_left]
        have hdm := Nat.div_add_mod x.val d
        rw [hx, Nat.mul_comm] at hdm
        exact hdm
      · rw [if_neg hx, if_neg hx]
    have hπ_right : ∀ x : Fin (n * d), π (πinv x) = x := by
      intro x
      simp only [π, πinv]
      by_cases hx : x.val / d = i.val
      · rw [if_pos hx]
        have hdiv : (i.val * d + (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) / d = i.val := by
          rw [Nat.mul_comm i.val d, Nat.mul_add_div hd,
              Nat.div_eq_of_lt (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).isLt, Nat.add_zero]
        have hmod : (i.val * d + (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) % d =
            (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).val := by
          rw [Nat.mul_comm i.val d, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).isLt]
        rw [if_pos hdiv]
        apply Fin.ext
        have hfin : (⟨(i.val * d + (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) % d, Nat.mod_lt _ hd⟩ : Fin d) =
            σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩ := Fin.ext hmod
        change i.val * d + (σ ⟨(i.val * d + (σinv ⟨x.val % d, Nat.mod_lt x.val hd⟩).val) % d, Nat.mod_lt _ hd⟩).val = x.val
        rw [hfin, hσ_right]
        have hdm := Nat.div_add_mod x.val d
        rw [hx, Nat.mul_comm] at hdm
        exact hdm
      · rw [if_neg hx, if_neg hx]
    let Pgl := glPerm H π πinv hπ_left hπ_right
    let P_ind : Fin (n * d) → Bool := fun a => decide (a.val / d = i.val)
    let u_row : Fin (n * d) → H.G := fun a => u (σinv ⟨a.val % d, Nat.mod_lt a.val hd⟩)
    rcases whRel_diagBlockLeft P_ind neg u_row (glMul Pgl (glTransfer S A)) with ⟨D, hDmat, hDrel⟩
    have hPrel := whRel_permLeft π πinv hπ_left hπ_right (glTransfer S A)
    have hDP_mat : matMul D.mat Pgl.mat = transferMat S (diagUnitMat i neg g) := by
      funext a b
      simp only [matMul, Pgl, glPerm, permMat, transferMat, hd, ↓reduceDIte, diagUnitMat]
      rw [zgSum_single a]
      · rw [hDmat a a, if_pos rfl]
        by_cases ha : a.val / d = i.val
        · have hPa : P_ind a = true := by simp [P_ind, ha]
          rw [if_pos hPa]
          by_cases hb : b.val / d = i.val
          · have hfin : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) = i ∧
                        (⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ : Fin n) = i :=
              ⟨Fin.ext ha, Fin.ext hb⟩
            rw [if_pos hfin, transferElem_signedUnit]
            have hπb : π b = a ↔ σ ⟨b.val % d, Nat.mod_lt b.val hd⟩ = ⟨a.val % d, Nat.mod_lt a.val hd⟩ := by
              simp only [π, hb, ↓reduceIte]
              constructor
              · intro heq
                have hv : i.val * d + (σ ⟨b.val % d, Nat.mod_lt b.val hd⟩).val = a.val := congrArg Fin.val heq
                have hdm := Nat.div_add_mod a.val d
                rw [ha, Nat.mul_comm] at hdm
                exact Fin.ext (show (σ ⟨b.val % d, Nat.mod_lt b.val hd⟩).val = a.val % d by omega)
              · intro heq
                apply Fin.ext
                have hdm := Nat.div_add_mod a.val d
                rw [ha, Nat.mul_comm] at hdm
                have hv : (σ ⟨b.val % d, Nat.mod_lt b.val hd⟩).val = a.val % d := congrArg Fin.val heq
                change i.val * d + (σ ⟨b.val % d, Nat.mod_lt b.val hd⟩).val = a.val
                omega
            by_cases hσb : σ ⟨b.val % d, Nat.mod_lt b.val hd⟩ = ⟨a.val % d, Nat.mod_lt a.val hd⟩
            · rw [if_pos (hπb.mpr hσb), zg_mul_one, if_pos hσb]
              simp only [u_row, ← hσb, hσ_left]
              rfl
            · rw [if_neg (fun hc => hσb (hπb.mp hc)), zg_mul_zero, if_neg hσb]
          · have hfin : ¬ ((⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) = i ∧
                           (⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ : Fin n) = i) :=
              fun hc => hb (congrArg Fin.val hc.2)
            have hfq : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) ≠
                       ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ :=
              fun hc => hb (by have h := congrArg Fin.val hc; simp only at h; rw [← h, ha])
            have hπb : π b ≠ a := by
              simp only [π, hb, ↓reduceIte]
              intro hc; subst hc; exact hb ha
            rw [if_neg hπb, zg_mul_zero, if_neg hfin, if_neg hfq, transferElem_zero]
        · have hPa : P_ind a = false := by simp [P_ind, ha]
          rw [if_neg (by simp [hPa]), zg_one_mul]
          have hfin : ¬ ((⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) = i ∧
                         (⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ : Fin n) = i) :=
            fun hc => ha (congrArg Fin.val hc.1)
          rw [if_neg hfin]
          by_cases hb : b.val / d = i.val
          · have hπb : π b ≠ a := by
              simp only [π, hb, ↓reduceIte]
              intro heq
              have hdiv : (i.val * d + (σ ⟨b.val % d, Nat.mod_lt b.val hd⟩).val) / d = a.val / d :=
                congrArg (fun x : Fin (n * d) => x.val / d) heq
              rw [Nat.mul_comm i.val d, Nat.mul_add_div hd,
                  Nat.div_eq_of_lt (σ ⟨b.val % d, Nat.mod_lt b.val hd⟩).isLt, Nat.add_zero] at hdiv
              exact ha hdiv.symm
            have hfq : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) ≠
                       ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ :=
              fun hc => ha (by have h := congrArg Fin.val hc; simp only at h; rw [h, hb])
            rw [if_neg hπb, if_neg hfq, transferElem_zero]
          · simp only [π, hb, ↓reduceIte]
            by_cases hq : a.val / d = b.val / d
            · have hfq : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) =
                         ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ := Fin.ext hq
              rw [if_pos hfq, transferElem_one]
              by_cases hr : a.val % d = b.val % d
              · have hab : b = a := by
                  apply Fin.ext
                  have h1 := Nat.div_add_mod a.val d
                  have h2 := Nat.div_add_mod b.val d
                  rw [hq, hr] at h1
                  omega
                rw [if_pos hab, if_pos (Fin.ext hr)]
              · have hab : b ≠ a := fun hc => hr (by rw [hc])
                have hfr : (⟨a.val % d, Nat.mod_lt a.val hd⟩ : Fin d) ≠ ⟨b.val % d, Nat.mod_lt b.val hd⟩ :=
                  fun hc => hr (congrArg Fin.val hc)
                rw [if_neg hab, if_neg hfr]
            · have hfq : (⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩ : Fin n) ≠
                         ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩ :=
                fun hc => hq (congrArg Fin.val hc)
              have hab : b ≠ a := fun hc => hq (by rw [hc])
              rw [if_neg hab, if_neg hfq, transferElem_zero]
      · intro k hk
        rw [hDmat a k, if_neg (Ne.symm hk), zg_zero_mul]
    have hBeq : glTransfer S B = glMul D (glMul Pgl (glTransfer S A)) := by
      apply gl_ext
      simp only [glTransfer, glMul, hB, transferMat_mul, ← matMul_assoc, hDP_mat]
    rw [hBeq]
    exact WhRel.trans hDrel hPrel
  | mulCongr A A' B B' AB A'B' _ _ hAB hA'B' ihA ihB =>
    exact WhRel.mulCongr (glTransfer S A) (glTransfer S A') (glTransfer S B) (glTransfer S B')
      (glTransfer S AB) (glTransfer S A'B') ihA ihB
      (by simp only [glTransfer, hAB, transferMat_mul])
      (by simp only [glTransfer, hA'B', transferMat_mul])

private theorem part5_whitehead_transfer {G H : GroupData} {d : Nat}
    (S : FiniteIndexSubgroup G H d) :
    ∃ tr : Wh G → Wh H,
      tr (whZero G) = whZero H ∧
      (∀ (n : Nat) (A : GL n G) (At : GL (n * d) H),
        At.mat = transferMat S A.mat →
        tr (Quot.mk (WhRel G) ⟨n, A⟩) = Quot.mk (WhRel H) ⟨n * d, At⟩) ∧
      (∀ (n : Nat) (A B AB : GL n G) (At Bt ABt : GL (n * d) H),
        AB.mat = matMul A.mat B.mat →
        At.mat = transferMat S A.mat →
        Bt.mat = transferMat S B.mat →
        ABt.mat = matMul At.mat Bt.mat →
        tr (Quot.mk (WhRel G) ⟨n, AB⟩) = Quot.mk (WhRel H) ⟨n * d, ABt⟩) := by
  let tr : Wh G → Wh H :=
    Quot.lift (fun x => Quot.mk (WhRel H) ⟨x.1 * d, glTransfer S x.2⟩)
      (fun _ _ hrel => Quot.sound (whRel_transfer S hrel))
  refine ⟨tr, ?_, ?_, ?_⟩
  · -- tr (whZero G) = whZero H
    have hd := finiteIndex_pos S
    have h1d : 1 + (d - 1) = 1 * d := by omega
    have hstab := whRel_stabGLIter (d - 1) (glId 1 H)
    have hcast : WhRel H ⟨1 + (d - 1), stabGLIter (d - 1) (glId 1 H)⟩
        ⟨1 * d, glTransfer S (glId 1 G)⟩ := by
      apply whRel_cast h1d
      intro a b
      rw [stabGLIter_mat]
      simp only [glTransfer, glId, transferMat_id, matId]
      by_cases ha : a.val < 1
      · by_cases hb : b.val < 1
        · have hab : (⟨a.val, ha⟩ : Fin 1) = ⟨b.val, hb⟩ := Fin.ext (show a.val = b.val by omega)
          have hab' : (⟨a.val, h1d ▸ a.isLt⟩ : Fin (1 * d)) = ⟨b.val, h1d ▸ b.isLt⟩ :=
            Fin.ext (show a.val = b.val by omega)
          simp only [ha, hb, ↓reduceDIte, hab, hab', ↓reduceIte]
        · have hab' : (⟨a.val, h1d ▸ a.isLt⟩ : Fin (1 * d)) ≠ ⟨b.val, h1d ▸ b.isLt⟩ :=
            fun hc => hb (by have h : a.val = b.val := congrArg (fun x : Fin (1 * d) => x.val) hc; omega)
          simp only [ha, hb, ↓reduceDIte, hab', ↓reduceIte]
      · by_cases hb : b.val < 1
        · have hab' : (⟨a.val, h1d ▸ a.isLt⟩ : Fin (1 * d)) ≠ ⟨b.val, h1d ▸ b.isLt⟩ :=
            fun hc => ha (by have h : a.val = b.val := congrArg (fun x : Fin (1 * d) => x.val) hc; omega)
          simp only [ha, hb, ↓reduceDIte, hab', ↓reduceIte]
        · simp only [ha, hb, ↓reduceDIte, ↓reduceIte]
          by_cases hab : a = b
          · subst hab; simp
          · have hab' : (⟨a.val, h1d ▸ a.isLt⟩ : Fin (1 * d)) ≠ ⟨b.val, h1d ▸ b.isLt⟩ :=
              fun hc => hab (Fin.ext (congrArg (fun x : Fin (1 * d) => x.val) hc))
            rw [if_neg hab, if_neg hab']
    have hrel : WhRel H ⟨1 * d, glTransfer S (glId 1 G)⟩ ⟨1, glId 1 H⟩ :=
      WhRel.symm (WhRel.trans hstab hcast)
    have hzeroG : whZero G = Quot.mk (WhRel G) ⟨1, glId 1 G⟩ := by
      unfold whZero
      congr 1
    have hzeroH : whZero H = Quot.mk (WhRel H) ⟨1, glId 1 H⟩ := by
      unfold whZero
      congr 1
    rw [hzeroG, hzeroH]
    exact Quot.sound hrel
  · -- Agreement with transferMat
    intro n A At hAt
    have heq : glTransfer S A = At := gl_ext hAt.symm
    change Quot.mk (WhRel H) ⟨n * d, glTransfer S A⟩ = Quot.mk (WhRel H) ⟨n * d, At⟩
    rw [heq]
  · -- Multiplicativity
    intro n A B AB At Bt ABt hAB hAt hBt hABt
    have heq : glTransfer S AB = ABt := by
      apply gl_ext
      simp only [glTransfer, hAB, transferMat_mul, ← hAt, ← hBt, ← hABt]
    change Quot.mk (WhRel H) ⟨n * d, glTransfer S AB⟩ = Quot.mk (WhRel H) ⟨n * d, ABt⟩
    rw [heq]

end OMA.P_mo_340147

/-- Complete proof of MO 340147 (`OMA.S_mo_340147.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_340147.main :=
  ⟨OMA.P_mo_340147.part1_eulerChar_invariant,
   OMA.P_mo_340147.part2_counterexample,
   fun hcov => OMA.P_mo_340147.part3_covering_pullback hcov,
   OMA.P_mo_340147.part4_product_pullback,
   fun S => OMA.P_mo_340147.part5_whitehead_transfer S⟩
