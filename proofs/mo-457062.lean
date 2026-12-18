import OMAStatements.S_mo_457062

open OMA.S_mo_457062

/-!
# Proof for `mo-457062`: Definability of `*`-Recursive Sets Without Power Set

First-principles proof of `OMA.S_mo_457062.main` using only `Mathlib.Init`:
1. `BSForm` combinators and uniform first-order definitions for `<`, `0`, `succ`,
   `IsNatOrd`, `IsRecCode`, `EvalStep`, `IsValidEvalGraph`, `StarRecFun`, and `IsStarRecSet`.
2. Ordinal well-ordering theory and Gödel pairing inequalities inside any model of `mo-457062`.
3. Existence, uniqueness, and totality of the universal `*`-recursive evaluation class `F_univ`
   by lexicographic transfinite induction on `(code, arg)` — without Power Set.
4. Uniform `BSForm`-definability of `IsStarRecSet`.
5. Boundedness and Boolean closure of `*`-recursive sets.
6. Concrete Gödel shell pairing bijection and order-isomorphism on `Nat`.
-/

/-! ## Section 1: `BSForm` Combinators and Uniform Definitions -/

private def bNot (φ : BSForm) : BSForm := .imp φ .bot
private def bOr (φ ψ : BSForm) : BSForm := .imp (bNot φ) ψ
private def bAnd (φ ψ : BSForm) : BSForm := bNot (.imp φ (bNot ψ))
private def bIff (φ ψ : BSForm) : BSForm := bAnd (.imp φ ψ) (.imp ψ φ)
private def bEx0 (φ : BSForm) : BSForm := bNot (.all0 (bNot φ))
private def bEx1 (φ : BSForm) : BSForm := bNot (.all1 (bNot φ))

private lemma bsSat_bNot (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (φ : BSForm) :
    BSSat M ρ0 ρ1 (bNot φ) ↔ ¬ BSSat M ρ0 ρ1 φ := Iff.rfl

private lemma bsSat_bOr (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (φ ψ : BSForm) :
    BSSat M ρ0 ρ1 (bOr φ ψ) ↔ BSSat M ρ0 ρ1 φ ∨ BSSat M ρ0 ρ1 ψ := by
  simp only [bOr, bNot, BSSat]
  exact ⟨fun h => Classical.byCases Or.inl (fun hn => Or.inr (h hn)),
         fun h hn => h.elim (fun hp => False.elim (hn hp)) id⟩

private lemma bsSat_bAnd (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (φ ψ : BSForm) :
    BSSat M ρ0 ρ1 (bAnd φ ψ) ↔ BSSat M ρ0 ρ1 φ ∧ BSSat M ρ0 ρ1 ψ := by
  simp only [bAnd, bNot, BSSat]
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun hn => h (fun hp _ => hn hp)),
           Classical.byContradiction (fun hn => h (fun _ hq => hn hq))⟩
  · rintro ⟨hp, hq⟩ h
    exact h hp hq

private lemma bsSat_bIff (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (φ ψ : BSForm) :
    BSSat M ρ0 ρ1 (bIff φ ψ) ↔ (BSSat M ρ0 ρ1 φ ↔ BSSat M ρ0 ρ1 ψ) := by
  rw [bIff, bsSat_bAnd]
  simp only [BSSat]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private lemma bsSat_bEx0 (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (φ : BSForm) :
    BSSat M ρ0 ρ1 (bEx0 φ) ↔ ∃ x : M.Ord, BSSat M (extendEnv ρ0 x) ρ1 φ := by
  simp only [bEx0, bNot, BSSat]
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun x hx => hne ⟨x, hx⟩))
  · rintro ⟨x, hx⟩ hall
    exact hall x hx

private lemma bsSat_bEx1 (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (φ : BSForm) :
    BSSat M ρ0 ρ1 (bEx1 φ) ↔ ∃ X : M.Cls, BSSat M ρ0 (extendEnv ρ1 X) φ := by
  simp only [bEx1, bNot, BSSat]
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun X hX => hne ⟨X, hX⟩))
  · rintro ⟨X, hX⟩ hall
    exact hall X hX

private def env1 {α : Type} (a : α) : Nat → α := fun _ => a
private def env2 {α : Type} (a b : α) : Nat → α := extendEnv (env1 b) a
private def env3 {α : Type} (a b c : α) : Nat → α := extendEnv (env2 b c) a
private def env4 {α : Type} (a b c d : α) : Nat → α := extendEnv (env3 b c d) a
private def env6 {α : Type} (a b c d e f : α) : Nat → α :=
  extendEnv (extendEnv (env4 c d e f) b) a

private def isSingForm (xIdx XIdx : Nat) : BSForm :=
  .all0 (bIff (.mem 0 XIdx) (.eq0 0 (xIdx + 1)))

private lemma bsSat_isSingForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (xIdx XIdx : Nat) :
    BSSat M ρ0 ρ1 (isSingForm xIdx XIdx) ↔ IsSingleton M (ρ0 xIdx) (ρ1 XIdx) := by
  simp only [isSingForm, bsSat_bIff, BSSat, extendEnv, IsSingleton]

private def ordLtForm (xIdx yIdx : Nat) : BSForm :=
  bEx1 (bEx1 (bAnd (isSingForm xIdx 1) (bAnd (isSingForm yIdx 0) (.prec 1 0))))

private lemma bsSat_ordLtForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (xIdx yIdx : Nat) :
    BSSat M ρ0 ρ1 (ordLtForm xIdx yIdx) ↔ OrdLt M (ρ0 xIdx) (ρ0 yIdx) := by
  simp only [ordLtForm, bsSat_bEx1, bsSat_bAnd, bsSat_isSingForm, BSSat, extendEnv, OrdLt]

private def ordLeForm (xIdx yIdx : Nat) : BSForm :=
  bOr (ordLtForm xIdx yIdx) (.eq0 xIdx yIdx)

private lemma bsSat_ordLeForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (xIdx yIdx : Nat) :
    BSSat M ρ0 ρ1 (ordLeForm xIdx yIdx) ↔ OrdLe M (ρ0 xIdx) (ρ0 yIdx) := by
  simp only [ordLeForm, bsSat_bOr, bsSat_ordLtForm, BSSat, OrdLe]

private def isZeroForm (xIdx : Nat) : BSForm :=
  .all0 (bNot (ordLtForm 0 (xIdx + 1)))

private lemma bsSat_isZeroForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (xIdx : Nat) :
    BSSat M ρ0 ρ1 (isZeroForm xIdx) ↔ IsZeroOrd M (ρ0 xIdx) := by
  simp only [isZeroForm, bsSat_bNot, bsSat_ordLtForm, BSSat, extendEnv, IsZeroOrd]

private def isSuccForm (xIdx yIdx : Nat) : BSForm :=
  bAnd (ordLtForm xIdx yIdx) (.all0 (.imp (ordLtForm 0 (yIdx + 1)) (ordLeForm 0 (xIdx + 1))))

private lemma bsSat_isSuccForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (xIdx yIdx : Nat) :
    BSSat M ρ0 ρ1 (isSuccForm xIdx yIdx) ↔ IsSuccOrd M (ρ0 xIdx) (ρ0 yIdx) := by
  simp only [isSuccForm, bsSat_bAnd, bsSat_ordLtForm, bsSat_ordLeForm, BSSat, extendEnv, IsSuccOrd]

private def isNatOrdForm : Nat → Nat → BSForm
  | 0, xIdx => isZeroForm xIdx
  | n + 1, xIdx => bEx0 (bAnd (isNatOrdForm n 0) (isSuccForm 0 (xIdx + 1)))

private lemma bsSat_isNatOrdForm (M : OrdClassStruct) :
    ∀ (n : Nat) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (xIdx : Nat),
      BSSat M ρ0 ρ1 (isNatOrdForm n xIdx) ↔ IsNatOrd M n (ρ0 xIdx)
  | 0, ρ0, ρ1, xIdx => bsSat_isZeroForm M ρ0 ρ1 xIdx
  | n + 1, ρ0, ρ1, xIdx => by
      simp only [isNatOrdForm, bsSat_bEx0, bsSat_bAnd, bsSat_isSuccForm, extendEnv, IsNatOrd]
      constructor
      · rintro ⟨y, hy, hs⟩
        exact ⟨y, (bsSat_isNatOrdForm M n (extendEnv ρ0 y) ρ1 0).mp hy, hs⟩
      · rintro ⟨y, hy, hs⟩
        exact ⟨y, (bsSat_isNatOrdForm M n (extendEnv ρ0 y) ρ1 0).mpr hy, hs⟩

private def memPairForm (aIdx bIdx FIdx : Nat) : BSForm :=
  bEx0 (bAnd (.gpair (aIdx + 1) (bIdx + 1) 0) (.mem 0 FIdx))

private lemma bsSat_memPairForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (aIdx bIdx FIdx : Nat) :
    BSSat M ρ0 ρ1 (memPairForm aIdx bIdx FIdx) ↔ M.mem (M.gpair (ρ0 aIdx) (ρ0 bIdx)) (ρ1 FIdx) := by
  simp only [memPairForm, bsSat_bEx0, bsSat_bAnd, BSSat, extendEnv]
  exact ⟨fun ⟨p, hp, hmem⟩ => hp ▸ hmem, fun h => ⟨M.gpair (ρ0 aIdx) (ρ0 bIdx), rfl, h⟩⟩

private def memTripleForm (cIdx xIdx vIdx FIdx : Nat) : BSForm :=
  bEx0 (bAnd (.gpair (xIdx + 1) (vIdx + 1) 0) (memPairForm (cIdx + 1) 0 FIdx))

private lemma bsSat_memTripleForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (cIdx xIdx vIdx FIdx : Nat) :
    BSSat M ρ0 ρ1 (memTripleForm cIdx xIdx vIdx FIdx) ↔
      M.mem (M.gpair (ρ0 cIdx) (M.gpair (ρ0 xIdx) (ρ0 vIdx))) (ρ1 FIdx) := by
  simp only [memTripleForm, bsSat_bEx0, bsSat_bAnd, bsSat_memPairForm, BSSat, extendEnv]
  exact ⟨fun ⟨p, hp, hmem⟩ => hp ▸ hmem,
         fun h => ⟨M.gpair (ρ0 xIdx) (ρ0 vIdx), rfl, h⟩⟩

private def isRecCodeClosedForm (CIdx : Nat) : BSForm :=
  bAnd
    (.all0 (.imp (isZeroForm 0)
      (bAnd (.all0 (.imp (isNatOrdForm 0 0) (memPairForm 1 0 CIdx)))
      (bAnd (.all0 (.imp (isNatOrdForm 1 0) (memPairForm 1 0 CIdx)))
      (bAnd (.all0 (.imp (isNatOrdForm 2 0) (memPairForm 1 0 CIdx)))
      (bAnd (.all0 (.imp (isNatOrdForm 3 0) (memPairForm 1 0 CIdx)))
      (bAnd (.all0 (.imp (isNatOrdForm 4 0) (memPairForm 1 0 CIdx)))
      (bAnd (.all0 (.imp (isNatOrdForm 5 0) (memPairForm 1 0 CIdx)))
      (bAnd (.all0 (.imp (isNatOrdForm 6 0) (memPairForm 1 0 CIdx)))
            (.all0 (.imp (isNatOrdForm 7 0) (memPairForm 1 0 CIdx))))))))))))
    (.all0 (.imp (bOr (isNatOrdForm 1 0) (bOr (isNatOrdForm 2 0) (isNatOrdForm 3 0)))
      (.all0 (.all0 (.imp (.mem 1 CIdx) (.imp (.mem 0 CIdx)
        (bEx0 (bAnd (.gpair 2 1 0) (memPairForm 3 0 CIdx)))))))))

private lemma bsSat_isRecCodeClosedForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (CIdx : Nat) :
    BSSat M ρ0 ρ1 (isRecCodeClosedForm CIdx) ↔ IsRecCodeClosed M (ρ1 CIdx) := by
  simp only [isRecCodeClosedForm, bsSat_bAnd, bsSat_bOr, bsSat_bEx0, bsSat_isZeroForm,
    bsSat_isNatOrdForm, bsSat_memPairForm, BSSat, extendEnv, IsRecCodeClosed]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro z hz k hk n hn
      have hkz := h1 z hz
      match k, hk with
      | 0, _ => exact hkz.1 n hn
      | 1, _ => exact hkz.2.1 n hn
      | 2, _ => exact hkz.2.2.1 n hn
      | 3, _ => exact hkz.2.2.2.1 n hn
      | 4, _ => exact hkz.2.2.2.2.1 n hn
      | 5, _ => exact hkz.2.2.2.2.2.1 n hn
      | 6, _ => exact hkz.2.2.2.2.2.2.1 n hn
      | 7, _ => exact hkz.2.2.2.2.2.2.2 n hn
    · intro t ht g h hg hh
      rcases h2 t ht g h hg hh with ⟨p, hp, hmem⟩
      exact hp ▸ hmem
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ⟨fun n hn => h1 z hz 0 (by decide) n hn,
             fun n hn => h1 z hz 1 (by decide) n hn,
             fun n hn => h1 z hz 2 (by decide) n hn,
             fun n hn => h1 z hz 3 (by decide) n hn,
             fun n hn => h1 z hz 4 (by decide) n hn,
             fun n hn => h1 z hz 5 (by decide) n hn,
             fun n hn => h1 z hz 6 (by decide) n hn,
             fun n hn => h1 z hz 7 (by decide) n hn⟩
    · intro t ht g h hg hh
      exact ⟨M.gpair g h, rfl, h2 t ht g h hg hh⟩

private def isRecCodeForm (cIdx : Nat) : BSForm :=
  .all1 (.imp (isRecCodeClosedForm 0) (.mem cIdx 0))

private lemma bsSat_isRecCodeForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (cIdx : Nat) :
    BSSat M ρ0 ρ1 (isRecCodeForm cIdx) ↔ IsRecCode M (ρ0 cIdx) := by
  simp only [isRecCodeForm, bsSat_isRecCodeClosedForm, BSSat, extendEnv, IsRecCode]

private def recMinStepForm (FIdx cIdx gIdx hIdx b0Idx b1Idx zIdx dIdx gVar wVar rVar : Nat) : BSForm :=
  bAnd
    (bEx0 (bAnd (.gpair (dIdx + 1) (b1Idx + 1) 0) (memTripleForm (hIdx + 1) 0 (gVar + 1) FIdx)))
    (bAnd
      (bOr
        (bAnd (ordLeForm gVar b1Idx)
          (bAnd (bNot (.eq0 gVar b1Idx))
            (bEx0 (bAnd (.gpair (b0Idx + 1) (gVar + 1) 0) (memTripleForm (cIdx + 1) 0 (wVar + 1) FIdx)))))
        (bAnd (bNot (bAnd (ordLeForm gVar b1Idx) (bNot (.eq0 gVar b1Idx))))
          (.eq0 wVar zIdx)))
      (bEx0 (bAnd (.gpair (b1Idx + 1) (wVar + 1) 0)
        (bEx0 (bAnd (.gpair (dIdx + 2) 1 0) (memTripleForm (gIdx + 2) 0 (rVar + 2) FIdx))))))

private lemma bsSat_recMinStepForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (FIdx cIdx gIdx hIdx b0Idx b1Idx zIdx dIdx gVar wVar rVar : Nat) :
    BSSat M ρ0 ρ1 (recMinStepForm FIdx cIdx gIdx hIdx b0Idx b1Idx zIdx dIdx gVar wVar rVar) ↔
      M.mem (M.gpair (ρ0 hIdx) (M.gpair (M.gpair (ρ0 dIdx) (ρ0 b1Idx)) (ρ0 gVar))) (ρ1 FIdx) ∧
      ((OrdLe M (ρ0 gVar) (ρ0 b1Idx) ∧ ρ0 gVar ≠ ρ0 b1Idx ∧
          M.mem (M.gpair (ρ0 cIdx) (M.gpair (M.gpair (ρ0 b0Idx) (ρ0 gVar)) (ρ0 wVar))) (ρ1 FIdx)) ∨
       (¬ (OrdLe M (ρ0 gVar) (ρ0 b1Idx) ∧ ρ0 gVar ≠ ρ0 b1Idx) ∧ ρ0 wVar = ρ0 zIdx)) ∧
      M.mem (M.gpair (ρ0 gIdx) (M.gpair (M.gpair (ρ0 dIdx) (M.gpair (ρ0 b1Idx) (ρ0 wVar))) (ρ0 rVar))) (ρ1 FIdx) := by
  simp only [recMinStepForm, bsSat_bAnd, bsSat_bOr, bsSat_bNot, bsSat_bEx0,
    bsSat_ordLeForm, bsSat_memTripleForm, BSSat, extendEnv]
  constructor
  · rintro ⟨⟨p1, hp1, hm1⟩, hmid, ⟨p2, hp2, p3, hp3, hm3⟩⟩
    subst hp2; subst hp3
    refine ⟨hp1 ▸ hm1, ?_, hm3⟩
    rcases hmid with ⟨hle, hne, p4, hp4, hm4⟩ | hright
    · exact Or.inl ⟨hle, hne, hp4 ▸ hm4⟩
    · exact Or.inr hright
  · rintro ⟨hm1, hmid, hm3⟩
    refine ⟨⟨M.gpair (ρ0 dIdx) (ρ0 b1Idx), rfl, hm1⟩, ?_,
            ⟨M.gpair (ρ0 b1Idx) (ρ0 wVar), rfl, M.gpair (ρ0 dIdx) (M.gpair (ρ0 b1Idx) (ρ0 wVar)), rfl, hm3⟩⟩
    rcases hmid with ⟨hle, hne, hm4⟩ | hright
    · exact Or.inl ⟨hle, hne, M.gpair (ρ0 b0Idx) (ρ0 gVar), rfl, hm4⟩
    · exact Or.inr hright

private def evalStepForm (FIdx cIdx xIdx vIdx : Nat) : BSForm :=
  let b0 : BSForm := bAnd (isNatOrdForm 0 0) (bAnd (.gpair 1 0 (cIdx + 2)) (.eq0 (vIdx + 2) (xIdx + 2)))
  let b1 : BSForm := bAnd (isNatOrdForm 1 0) (bAnd (.gpair 1 0 (cIdx + 2)) (bEx0 (.gpair (vIdx + 3) 0 (xIdx + 3))))
  let b2 : BSForm := bAnd (isNatOrdForm 2 0) (bAnd (.gpair 1 0 (cIdx + 2)) (bEx0 (.gpair 0 (vIdx + 3) (xIdx + 3))))
  let b3 : BSForm := bAnd (isNatOrdForm 3 0) (bAnd (.gpair 1 0 (cIdx + 2))
    (bEx0 (bEx0 (bEx0 (bAnd (.gpair 2 1 (xIdx + 5)) (bAnd (isNatOrdForm 1 0)
      (bOr (bAnd (bOr (ordLtForm 4 2) (ordLtForm 4 1)) (.eq0 (vIdx + 5) 0))
           (bAnd (.eq0 2 4) (bAnd (.eq0 1 4) (.eq0 (vIdx + 5) 4))))))))))
  let b4 : BSForm := bAnd (isNatOrdForm 4 0) (bAnd (.gpair 1 0 (cIdx + 2))
    (bEx0 (bEx0 (bEx0 (bAnd (.gpair 2 1 (xIdx + 5)) (bAnd (isNatOrdForm 1 0)
      (bOr (bAnd (ordLtForm 2 1) (.eq0 (vIdx + 5) 0))
           (bAnd (bNot (ordLtForm 2 1)) (.eq0 (vIdx + 5) 4)))))))))
  let b5 : BSForm := bAnd (isNatOrdForm 5 0) (bAnd (.gpair 1 0 (cIdx + 2))
    (bEx0 (bEx0 (bEx0 (bAnd (.gpair 2 1 (xIdx + 5)) (bAnd (isNatOrdForm 1 0)
      (bOr (bAnd (.eq0 2 1) (.eq0 (vIdx + 5) 0))
           (bAnd (bNot (.eq0 2 1)) (.eq0 (vIdx + 5) 4)))))))))
  let b6 : BSForm := bAnd (isNatOrdForm 6 0) (bAnd (.gpair 1 0 (cIdx + 2))
    (bEx0 (bAnd (isNatOrdForm 1 0)
      (bOr (bAnd (.eq0 (xIdx + 3) 2) (.eq0 (vIdx + 3) 0))
           (bAnd (bNot (.eq0 (xIdx + 3) 2)) (.eq0 (vIdx + 3) 2))))))
  let b7 : BSForm := bAnd (isNatOrdForm 7 0) (bAnd (.gpair 1 0 (cIdx + 2))
    (bEx0 (bEx0 (bAnd (.gpair 1 0 (xIdx + 4))
      (bOr (bAnd (ordLtForm 0 1) (.eq0 (vIdx + 4) 0))
           (bAnd (bNot (ordLtForm 0 1)) (.eq0 (vIdx + 4) 1)))))))
  let basePart : BSForm :=
    bEx0 (bEx0 (bAnd (isZeroForm 1)
      (bOr b0 (bOr b1 (bOr b2 (bOr b3 (bOr b4 (bOr b5 (bOr b6 b7)))))))))
  let compPart : BSForm :=
    bEx0 (bEx0 (bEx0 (bEx0
      (bAnd (isNatOrdForm 1 3)
        (bAnd (bEx0 (bAnd (.gpair 3 2 0) (.gpair 4 0 (cIdx + 5))))
          (bAnd (memTripleForm 1 (xIdx + 4) 0 FIdx)
                (memTripleForm 2 0 (vIdx + 4) FIdx)))))))
  let pairPart : BSForm :=
    bEx0 (bEx0 (bEx0 (bEx0 (bEx0
      (bAnd (isNatOrdForm 2 4)
        (bAnd (bEx0 (bAnd (.gpair 4 3 0) (.gpair 5 0 (cIdx + 6))))
          (bAnd (memTripleForm 3 (xIdx + 5) 1 FIdx)
            (bAnd (memTripleForm 2 (xIdx + 5) 0 FIdx)
                  (.gpair 1 0 (vIdx + 5))))))))))
  let recMinPart : BSForm :=
    bEx0 (bEx0 (bEx0 (bEx0 (bEx0 (bEx0
      (bAnd (isNatOrdForm 3 5)
        (bAnd (isZeroForm 0)
          (bAnd (bEx0 (bAnd (.gpair 5 4 0) (.gpair 6 0 (cIdx + 7))))
            (bAnd (.gpair 2 1 (xIdx + 6))
              (bAnd
                (.all0 (.imp (ordLtForm 0 3)
                  (bEx0 (bEx0 (bEx0
                    (recMinStepForm FIdx (cIdx + 10) 8 7 6 5 4 3 2 1 0))))))
                (bOr
                  (bAnd (ordLtForm (vIdx + 6) 2)
                    (bAnd
                      (bEx0 (bEx0 (bEx0
                        (bAnd (recMinStepForm FIdx (cIdx + 9) 7 6 5 4 3 (vIdx + 9) 2 1 0)
                              (ordLtForm 3 0)))))
                      (.all0 (.imp (ordLtForm 0 (vIdx + 7))
                        (.all0 (.all0 (.all0
                          (.imp (recMinStepForm FIdx (cIdx + 10) 8 7 6 5 4 3 2 1 0)
                                (.eq0 0 4)))))))))
                  (bAnd (.eq0 (vIdx + 6) 2)
                    (.all0 (.imp (ordLtForm 0 3)
                      (.all0 (.all0 (.all0
                        (.imp (recMinStepForm FIdx (cIdx + 10) 8 7 6 5 4 3 2 1 0)
                              (.eq0 0 4)))))))))))))))))))
  bOr basePart (bOr compPart (bOr pairPart recMinPart))

private lemma bsSat_evalStepForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (FIdx cIdx xIdx vIdx : Nat) :
    BSSat M ρ0 ρ1 (evalStepForm FIdx cIdx xIdx vIdx) ↔
      EvalStep M (ρ1 FIdx) (ρ0 cIdx) (ρ0 xIdx) (ρ0 vIdx) := by
  simp only [evalStepForm, bsSat_bOr, bsSat_bAnd, bsSat_bNot, bsSat_bEx0,
    bsSat_isZeroForm, bsSat_isNatOrdForm, bsSat_ordLtForm, bsSat_memTripleForm,
    bsSat_recMinStepForm, BSSat, extendEnv, EvalStep]
  constructor
  · rintro (h | h | h | h)
    · left
      rcases h with ⟨z, n, hz, hbase⟩
      refine ⟨z, n, hz, ?_⟩
      rcases hbase with ⟨h0, hc, hv⟩ | ⟨h1, hc, b, hb⟩ | ⟨h2, hc, a, ha⟩ |
        ⟨h3, hc, a, b, one, hab, hone, hcase⟩ | ⟨h4, hc, a, b, one, hab, hone, hcase⟩ |
        ⟨h5, hc, a, b, one, hab, hone, hcase⟩ | ⟨h6, hc, one, hone, hcase⟩ |
        ⟨h7, hc, β, p, hbp, hcase⟩
      · exact Or.inl ⟨h0, hc.symm, hv⟩
      · exact Or.inr (Or.inl ⟨h1, hc.symm, b, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hc.symm, a, ha⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hc.symm, a, b, one, hab, hone, hcase⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hc.symm, a, b, one, hab, hone, hcase⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, hc.symm, a, b, one, hab, hone, hcase⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, hc.symm, one, hone, hcase⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7, hc.symm, β, p, hbp, hcase⟩))))))
    · right; left
      rcases h with ⟨t, g, h', y, ht, ⟨p, hp, hc⟩, hm1, hm2⟩
      exact ⟨t, g, h', y, ht, (hp ▸ hc).symm, hm1, hm2⟩
    · right; right; left
      rcases h with ⟨t, g, h', v₁, v₂, ht, ⟨p, hp, hc⟩, hm1, hm2, hv⟩
      exact ⟨t, g, h', v₁, v₂, ht, (hp ▸ hc).symm, hm1, hm2, hv.symm⟩
    · right; right; right
      rcases h with ⟨t, g, h', β₀, β₁, z, ht, hz, ⟨p, hp, hc⟩, hx, hall, hmin⟩
      refine ⟨t, g, h', β₀, β₁, z, ht, hz, (hp ▸ hc).symm, hx, hall, ?_⟩
      rcases hmin with ⟨hv, ⟨γ, w, r, ⟨h1, h2, h3⟩, h4⟩, hlt⟩ | ⟨heq, hall0⟩
      · exact Or.inl ⟨hv, ⟨γ, w, r, h1, h2, h3, h4⟩,
          fun δ hδ γ w r h1 h2 h3 => hlt δ hδ γ w r ⟨h1, h2, h3⟩⟩
      · exact Or.inr ⟨heq, fun δ hδ γ w r h1 h2 h3 => hall0 δ hδ γ w r ⟨h1, h2, h3⟩⟩
  · rintro (h | h | h | h)
    · left
      rcases h with ⟨z, n, hz, hbase⟩
      refine ⟨z, n, hz, ?_⟩
      rcases hbase with ⟨h0, hc, hv⟩ | ⟨h1, hc, b, hb⟩ | ⟨h2, hc, a, ha⟩ |
        ⟨h3, hc, a, b, one, hab, hone, hcase⟩ | ⟨h4, hc, a, b, one, hab, hone, hcase⟩ |
        ⟨h5, hc, a, b, one, hab, hone, hcase⟩ | ⟨h6, hc, one, hone, hcase⟩ |
        ⟨h7, hc, β, p, hbp, hcase⟩
      · exact Or.inl ⟨h0, hc.symm, hv⟩
      · exact Or.inr (Or.inl ⟨h1, hc.symm, b, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hc.symm, a, ha⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hc.symm, a, b, one, hab, hone, hcase⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hc.symm, a, b, one, hab, hone, hcase⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, hc.symm, a, b, one, hab, hone, hcase⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, hc.symm, one, hone, hcase⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7, hc.symm, β, p, hbp, hcase⟩))))))
    · right; left
      rcases h with ⟨t, g, h', y, ht, hc, hm1, hm2⟩
      exact ⟨t, g, h', y, ht, ⟨M.gpair g h', rfl, hc.symm⟩, hm1, hm2⟩
    · right; right; left
      rcases h with ⟨t, g, h', v₁, v₂, ht, hc, hm1, hm2, hv⟩
      exact ⟨t, g, h', v₁, v₂, ht, ⟨M.gpair g h', rfl, hc.symm⟩, hm1, hm2, hv.symm⟩
    · right; right; right
      rcases h with ⟨t, g, h', β₀, β₁, z, ht, hz, hc, hx, hall, hmin⟩
      refine ⟨t, g, h', β₀, β₁, z, ht, hz, ⟨M.gpair g h', rfl, hc.symm⟩, hx, hall, ?_⟩
      rcases hmin with ⟨hv, ⟨γ, w, r, h1, h2, h3, h4⟩, hlt⟩ | ⟨heq, hall0⟩
      · exact Or.inl ⟨hv, ⟨γ, w, r, ⟨h1, h2, h3⟩, h4⟩,
          fun δ hδ γ w r ⟨h1, h2, h3⟩ => hlt δ hδ γ w r h1 h2 h3⟩
      · exact Or.inr ⟨heq, fun δ hδ γ w r ⟨h1, h2, h3⟩ => hall0 δ hδ γ w r h1 h2 h3⟩

private def isValidEvalGraphForm (FIdx : Nat) : BSForm :=
  bAnd
    (.all0 (.all0 (.all0 (.imp (memTripleForm 2 1 0 FIdx) (isRecCodeForm 2)))))
    (bAnd
      (.all0 (.all0 (.all0 (.all0
        (.imp (memTripleForm 3 2 1 FIdx) (.imp (memTripleForm 3 2 0 FIdx) (.eq0 1 0)))))))
      (.all0 (.all0 (.all0 (.imp (memTripleForm 2 1 0 FIdx) (evalStepForm FIdx 2 1 0))))))

private lemma bsSat_isValidEvalGraphForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (FIdx : Nat) :
    BSSat M ρ0 ρ1 (isValidEvalGraphForm FIdx) ↔ IsValidEvalGraph M (ρ1 FIdx) := by
  simp only [isValidEvalGraphForm, bsSat_bAnd, bsSat_memTripleForm, bsSat_isRecCodeForm,
    bsSat_evalStepForm, BSSat, extendEnv, IsValidEvalGraph]

private def starRecFunForm (cIdx xIdx vIdx : Nat) : BSForm :=
  bEx1 (bAnd (isValidEvalGraphForm 0) (memTripleForm cIdx xIdx vIdx 0))

private lemma bsSat_starRecFunForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (cIdx xIdx vIdx : Nat) :
    BSSat M ρ0 ρ1 (starRecFunForm cIdx xIdx vIdx) ↔ StarRecFun M (ρ0 cIdx) (ρ0 xIdx) (ρ0 vIdx) := by
  simp only [starRecFunForm, bsSat_bEx1, bsSat_bAnd, bsSat_isValidEvalGraphForm,
    bsSat_memTripleForm, extendEnv, StarRecFun]

private def starRecSetForm : BSForm :=
  bEx0 (bEx0 (bEx0 (bEx0
    (bAnd (isRecCodeForm 2)
      (bAnd (isZeroForm 0)
        (.all0
          (bIff (.mem 0 0)
            (bAnd (ordLtForm 0 4)
              (bEx0 (bEx0
                (bAnd (.gpair 2 4 0)
                  (bAnd (starRecFunForm 5 0 1) (ordLtForm 3 1)))))))))))))

private lemma bsSat_starRecSetForm (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (X : M.Cls) :
    BSSat M ρ0 (extendEnv ρ1 X) starRecSetForm ↔ IsStarRecSet M X := by
  simp only [starRecSetForm, bsSat_bEx0, bsSat_bAnd, bsSat_bIff, bsSat_isRecCodeForm,
    bsSat_isZeroForm, bsSat_ordLtForm, bsSat_starRecFunForm, BSSat, extendEnv, IsStarRecSet]
  constructor
  · rintro ⟨α, c, γ, z, hc, hz, hall⟩
    refine ⟨α, c, γ, z, hc, hz, fun η => ?_⟩
    rw [hall η]
    constructor
    · rintro ⟨hlt, v, p, hp, hfun, hzv⟩
      exact ⟨hlt, v, hp ▸ hfun, hzv⟩
    · rintro ⟨hlt, v, hfun, hzv⟩
      exact ⟨hlt, v, M.gpair η γ, rfl, hfun, hzv⟩
  · rintro ⟨α, c, γ, z, hc, hz, hall⟩
    refine ⟨α, c, γ, z, hc, hz, fun η => ?_⟩
    rw [hall η]
    constructor
    · rintro ⟨hlt, v, hfun, hzv⟩
      exact ⟨hlt, v, M.gpair η γ, rfl, hfun, hzv⟩
    · rintro ⟨hlt, v, p, hp, hfun, hzv⟩
      exact ⟨hlt, v, hp ▸ hfun, hzv⟩

/-! ## Section 2: Ordinal Theory & Gödel Pairing Inequalities -/

private lemma exists_ord_cls {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) :
    Nonempty M.Ord ∧ Nonempty M.Cls := by
  rcases hM.2.2.2.2.2.2.1 with ⟨l, ⟨_, X, _, _, _⟩, _⟩
  exact ⟨⟨l⟩, ⟨X⟩⟩

private lemma exists_singleton {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) (x : M.Ord) :
    ∃ X : M.Cls, IsSingleton M x X := by
  rcases (exists_ord_cls hM).2 with ⟨C0⟩
  rcases hM.2.1 (.eq0 0 1) (env1 x) (env1 C0) with ⟨X, hX⟩
  exact ⟨X, fun z => by simpa [BSSat, extendEnv, env1] using hX z⟩

private lemma singleton_uniq {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {x : M.Ord} {X Y : M.Cls} (hX : IsSingleton M x X) (hY : IsSingleton M x Y) : X = Y :=
  hM.1 X Y (fun z => (hX z).trans (hY z).symm)

private lemma singleton_inj {M : OrdClassStruct} {x y : M.Ord} {X : M.Cls}
    (hX : IsSingleton M x X) (hY : IsSingleton M y X) : x = y :=
  (hY x).mp ((hX x).mpr rfl)

private lemma ordLt_irrefl {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) (x : M.Ord) :
    ¬ OrdLt M x x := by
  rintro ⟨X, Y, hX, hY, hprec⟩
  rw [singleton_uniq hM hX hY] at hprec
  exact hM.2.2.1 Y hprec

private lemma ordLt_trans {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {x y z : M.Ord} (hxy : OrdLt M x y) (hyz : OrdLt M y z) : OrdLt M x z := by
  rcases hxy with ⟨X, Y₁, hX, hY₁, h1⟩
  rcases hyz with ⟨Y₂, Z, hY₂, hZ, h2⟩
  rw [singleton_uniq hM hY₁ hY₂] at h1
  exact ⟨X, Z, hX, hZ, hM.2.2.2.1 X Y₂ Z h1 h2⟩

private lemma ordLt_trichotomy {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) (x y : M.Ord) :
    OrdLt M x y ∨ x = y ∨ OrdLt M y x := by
  rcases exists_singleton hM x with ⟨X, hX⟩
  rcases exists_singleton hM y with ⟨Y, hY⟩
  rcases hM.2.2.2.2.1 X Y with h | heq | h
  · exact Or.inl ⟨X, Y, hX, hY, h⟩
  · subst heq
    exact Or.inr (Or.inl (singleton_inj hX hY))
  · exact Or.inr (Or.inr ⟨Y, X, hY, hX, h⟩)

private lemma ordLt_asym {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {x y : M.Ord} (h1 : OrdLt M x y) (h2 : OrdLt M y x) : False :=
  ordLt_irrefl hM x (ordLt_trans hM h1 h2)

private lemma ordLe_refl {M : OrdClassStruct} (x : M.Ord) : OrdLe M x x := Or.inr rfl

private lemma ordLe_trans {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {x y z : M.Ord} (h1 : OrdLe M x y) (h2 : OrdLe M y z) : OrdLe M x z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (ordLt_trans hM h1 h2)
    · exact Or.inl h1
  · exact h2

private lemma ordLt_of_le_of_lt {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {x y z : M.Ord} (h1 : OrdLe M x y) (h2 : OrdLt M y z) : OrdLt M x z := by
  rcases h1 with h1 | rfl
  · exact ordLt_trans hM h1 h2
  · exact h2

private lemma ordLt_of_lt_of_le {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {x y z : M.Ord} (h1 : OrdLt M x y) (h2 : OrdLe M y z) : OrdLt M x z := by
  rcases h2 with h2 | rfl
  · exact ordLt_trans hM h1 h2
  · exact h1

private lemma ordLe_iff_not_lt {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) (x y : M.Ord) :
    OrdLe M x y ↔ ¬ OrdLt M y x := by
  constructor
  · rintro (h | rfl) hyx
    · exact ordLt_asym hM h hyx
    · exact ordLt_irrefl hM x hyx
  · intro h
    rcases ordLt_trichotomy hM x y with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exact False.elim (h hgt)

private def liftCls : Nat → BSForm → BSForm
  | _, .eq0 i j => .eq0 i j
  | k, .eq1 i j => .eq1 (if i < k then i else i + 1) (if j < k then j else j + 1)
  | k, .mem i j => .mem i (if j < k then j else j + 1)
  | k, .prec i j => .prec (if i < k then i else i + 1) (if j < k then j else j + 1)
  | _, .gpair i j m => .gpair i j m
  | _, .bot => .bot
  | k, .imp φ ψ => .imp (liftCls k φ) (liftCls k ψ)
  | k, .all0 φ => .all0 (liftCls k φ)
  | k, .all1 φ => .all1 (liftCls (k + 1) φ)

private lemma bsSat_liftCls (M : OrdClassStruct) :
    ∀ (φ : BSForm) (k : Nat) (ρ0 : Nat → M.Ord) (ρ1 ρ1' : Nat → M.Cls),
      (∀ i, i < k → ρ1' i = ρ1 i) → (∀ i, k ≤ i → ρ1' (i + 1) = ρ1 i) →
      (BSSat M ρ0 ρ1' (liftCls k φ) ↔ BSSat M ρ0 ρ1 φ)
  | .eq0 _ _, _, _, _, _, _, _ => Iff.rfl
  | .eq1 i j, k, _, ρ1, ρ1', hlt, hge => by
      simp only [liftCls, BSSat]
      have hi : ρ1' (if i < k then i else i + 1) = ρ1 i := by
        split
        · rename_i h; exact hlt i h
        · rename_i h; exact hge i (Nat.not_lt.mp h)
      have hj : ρ1' (if j < k then j else j + 1) = ρ1 j := by
        split
        · rename_i h; exact hlt j h
        · rename_i h; exact hge j (Nat.not_lt.mp h)
      rw [hi, hj]
  | .mem i j, k, _, ρ1, ρ1', hlt, hge => by
      simp only [liftCls, BSSat]
      have hj : ρ1' (if j < k then j else j + 1) = ρ1 j := by
        split
        · rename_i h; exact hlt j h
        · rename_i h; exact hge j (Nat.not_lt.mp h)
      rw [hj]
  | .prec i j, k, _, ρ1, ρ1', hlt, hge => by
      simp only [liftCls, BSSat]
      have hi : ρ1' (if i < k then i else i + 1) = ρ1 i := by
        split
        · rename_i h; exact hlt i h
        · rename_i h; exact hge i (Nat.not_lt.mp h)
      have hj : ρ1' (if j < k then j else j + 1) = ρ1 j := by
        split
        · rename_i h; exact hlt j h
        · rename_i h; exact hge j (Nat.not_lt.mp h)
      rw [hi, hj]
  | .gpair _ _ _, _, _, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .imp φ ψ, k, ρ0, ρ1, ρ1', hlt, hge => by
      simp only [liftCls, BSSat]
      rw [bsSat_liftCls M φ k ρ0 ρ1 ρ1' hlt hge, bsSat_liftCls M ψ k ρ0 ρ1 ρ1' hlt hge]
  | .all0 φ, k, ρ0, ρ1, ρ1', hlt, hge => by
      simp only [liftCls, BSSat]
      exact ⟨fun h x => (bsSat_liftCls M φ k (extendEnv ρ0 x) ρ1 ρ1' hlt hge).mp (h x),
             fun h x => (bsSat_liftCls M φ k (extendEnv ρ0 x) ρ1 ρ1' hlt hge).mpr (h x)⟩
  | .all1 φ, k, ρ0, ρ1, ρ1', hlt, hge => by
      simp only [liftCls, BSSat]
      have hlt' : ∀ X i, i < k + 1 → extendEnv ρ1' X i = extendEnv ρ1 X i := by
        intro X i hi
        cases i with
        | zero => rfl
        | succ j => exact hlt j (Nat.lt_of_succ_lt_succ hi)
      have hge' : ∀ X i, k + 1 ≤ i → extendEnv ρ1' X (i + 1) = extendEnv ρ1 X i := by
        intro X i hi
        cases i with
        | zero => exact absurd hi (Nat.not_le.mpr (Nat.succ_pos k))
        | succ j => exact hge j (Nat.le_of_succ_le_succ hi)
      exact ⟨fun h X => (bsSat_liftCls M φ (k + 1) ρ0 (extendEnv ρ1 X) (extendEnv ρ1' X) (hlt' X) (hge' X)).mp (h X),
             fun h X => (bsSat_liftCls M φ (k + 1) ρ0 (extendEnv ρ1 X) (extendEnv ρ1' X) (hlt' X) (hge' X)).mpr (h X)⟩

private lemma bsSat_liftCls0 (M : OrdClassStruct) (φ : BSForm) (ρ0 : Nat → M.Ord)
    (ρ1 : Nat → M.Cls) (X : M.Cls) :
    BSSat M ρ0 (extendEnv ρ1 X) (liftCls 0 φ) ↔ BSSat M ρ0 ρ1 φ :=
  bsSat_liftCls M φ 0 ρ0 ρ1 (extendEnv ρ1 X) (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl)

private lemma ord_wellFounded {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    (φ : BSForm) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls)
    (hex : ∃ x : M.Ord, BSSat M (extendEnv ρ0 x) ρ1 φ) :
    ∃ x : M.Ord, BSSat M (extendEnv ρ0 x) ρ1 φ ∧
      ∀ y : M.Ord, OrdLt M y x → ¬ BSSat M (extendEnv ρ0 y) ρ1 φ := by
  let ψ : BSForm := bEx0 (bAnd (isSingForm 0 0) (liftCls 0 φ))
  have hexC : ∃ X : M.Cls, BSSat M ρ0 (extendEnv ρ1 X) ψ := by
    rcases hex with ⟨x, hx⟩
    rcases exists_singleton hM x with ⟨X, hX⟩
    refine ⟨X, ?_⟩
    simp only [ψ, bsSat_bEx0, bsSat_bAnd, bsSat_isSingForm, bsSat_liftCls0, extendEnv]
    exact ⟨x, hX, hx⟩
  rcases hM.2.2.2.2.2.1 ψ ρ0 ρ1 hexC with ⟨X₀, hX₀, hmin⟩
  simp only [ψ, bsSat_bEx0, bsSat_bAnd, bsSat_isSingForm, bsSat_liftCls0, extendEnv] at hX₀
  rcases hX₀ with ⟨x₀, hsing₀, hx₀⟩
  refine ⟨x₀, hx₀, fun y hyx hy => ?_⟩
  rcases exists_singleton hM y with ⟨Y, hY⟩
  have hprec : M.prec Y X₀ := by
    rcases hyx with ⟨Y', X', hY', hX', hp⟩
    rw [singleton_uniq hM hY' hY, singleton_uniq hM hX' hsing₀] at hp
    exact hp
  apply hmin Y hprec
  simp only [ψ, bsSat_bEx0, bsSat_bAnd, bsSat_isSingForm, bsSat_liftCls0, extendEnv]
  exact ⟨y, hY, hy⟩

private lemma exists_zeroOrd {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) :
    ∃ z : M.Ord, IsZeroOrd M z := by
  rcases (exists_ord_cls hM).1 with ⟨x0⟩
  rcases (exists_ord_cls hM).2 with ⟨C0⟩
  have hex : ∃ x : M.Ord, BSSat M (extendEnv (env1 x0) x) (env1 C0) (.eq0 0 0) := ⟨x0, rfl⟩
  rcases ord_wellFounded hM (.eq0 0 0) (env1 x0) (env1 C0) hex with ⟨z, _, hmin⟩
  exact ⟨z, fun y hyz => hmin y hyz rfl⟩

private lemma zeroOrd_uniq {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z₁ z₂ : M.Ord} (h1 : IsZeroOrd M z₁) (h2 : IsZeroOrd M z₂) : z₁ = z₂ := by
  rcases ordLt_trichotomy hM z₁ z₂ with hlt | heq | hgt
  · exact False.elim (h2 z₁ hlt)
  · exact heq
  · exact False.elim (h1 z₂ hgt)

private lemma zeroOrd_le {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z : M.Ord} (hz : IsZeroOrd M z) (x : M.Ord) : OrdLe M z x :=
  (ordLe_iff_not_lt hM z x).mpr (hz x)

private lemma exists_succOrd {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) (x : M.Ord) :
    ∃ y : M.Ord, IsSuccOrd M x y := by
  rcases (exists_ord_cls hM).2 with ⟨C0⟩
  rcases hM.2.2.2.2.2.2.2.2.2.1 x with ⟨κ, _, hxκ⟩
  have hex : ∃ y : M.Ord, BSSat M (extendEnv (env1 x) y) (env1 C0) (ordLtForm 1 0) := by
    refine ⟨κ, ?_⟩
    simpa [bsSat_ordLtForm, extendEnv, env1] using hxκ
  rcases ord_wellFounded hM (ordLtForm 1 0) (env1 x) (env1 C0) hex with ⟨y, hy, hmin⟩
  simp only [bsSat_ordLtForm, extendEnv, env1] at hy
  refine ⟨y, hy, fun z hzy => (ordLe_iff_not_lt hM z x).mpr (fun hxz => ?_)⟩
  exact hmin z hzy (by simpa [bsSat_ordLtForm, extendEnv, env1] using hxz)

private lemma succOrd_uniq {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {x y₁ y₂ : M.Ord} (h1 : IsSuccOrd M x y₁) (h2 : IsSuccOrd M x y₂) : y₁ = y₂ := by
  rcases ordLt_trichotomy hM y₁ y₂ with hlt | heq | hgt
  · exact False.elim (((ordLe_iff_not_lt hM y₁ x).mp (h2.2 y₁ hlt)) h1.1)
  · exact heq
  · exact False.elim (((ordLe_iff_not_lt hM y₂ x).mp (h1.2 y₂ hgt)) h2.1)

private lemma exists_natOrd {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) :
    ∀ n : Nat, ∃ x : M.Ord, IsNatOrd M n x
  | 0 => exists_zeroOrd hM
  | n + 1 => by
      rcases exists_natOrd hM n with ⟨y, hy⟩
      rcases exists_succOrd hM y with ⟨x, hx⟩
      exact ⟨x, y, hy, hx⟩

private lemma natOrd_uniq {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) :
    ∀ {n : Nat} {x y : M.Ord}, IsNatOrd M n x → IsNatOrd M n y → x = y
  | 0, _, _, hx, hy => zeroOrd_uniq hM hx hy
  | _ + 1, _, _, ⟨x', hx', hsx⟩, ⟨y', hy', hsy⟩ => by
      have heq : x' = y' := natOrd_uniq hM hx' hy'
      subst heq
      exact succOrd_uniq hM hsx hsy

private lemma natOrd_lt_of_lt {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) :
    ∀ {m n : Nat} {x y : M.Ord}, m < n → IsNatOrd M m x → IsNatOrd M n y → OrdLt M x y
  | m, n + 1, x, y, hlt, hx, ⟨y', hy', hsy⟩ => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact ordLt_trans hM (natOrd_lt_of_lt hM h hx hy') hsy.1
      · rw [natOrd_uniq hM hx hy']
        exact hsy.1

private lemma natOrd_ne_of_ne {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {m n : Nat} {x y : M.Ord} (hne : m ≠ n) (hx : IsNatOrd M m x) (hy : IsNatOrd M n y) :
    x ≠ y := by
  intro heq
  subst heq
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ordLt_irrefl hM x (natOrd_lt_of_lt hM h hx hy)
  · exact ordLt_irrefl hM x (natOrd_lt_of_lt hM h hy hx)

private lemma godelPairLt_of_cases {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {a b c d : M.Ord} (h : GodelPairLt M a b c d) : OrdLt M (M.gpair a b) (M.gpair c d) :=
  (hM.2.2.2.2.2.2.2.2.2.2.2 a b c d).mpr h

private lemma godelPairLt_trichotomy {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    (a b c d : M.Ord) :
    GodelPairLt M a b c d ∨ (a = c ∧ b = d) ∨ GodelPairLt M c d a b := by
  rcases ordLt_trichotomy hM a b with hab | hab | hba
  · rcases ordLt_trichotomy hM c d with hcd | hcd | hdc
    · rcases ordLt_trichotomy hM b d with hbd | rfl | hdb
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbd, hab, hcd⟩))))
      · rcases ordLt_trichotomy hM a c with hac | rfl | hca
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hab, hcd, hac⟩))))))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcd, hab, hca⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdb, hcd, hab⟩)))))
    · subst hcd
      rcases ordLt_trichotomy hM b c with hbc | rfl | hcb
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hbc, hab, ordLe_refl c⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hab, ordLe_refl b⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcb, ordLe_refl c, hab⟩)))
    · rcases ordLt_trichotomy hM b c with hbc | rfl | hcb
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hbc, hab, Or.inl hdc⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hab, Or.inl hdc⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcb, Or.inl hdc, hab⟩)))
  · subst hab
    rcases ordLt_trichotomy hM c d with hcd | hcd | hdc
    · rcases ordLt_trichotomy hM a d with had | rfl | hda
      · exact Or.inl (Or.inr (Or.inl ⟨had, ordLe_refl a, hcd⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hcd, ordLe_refl a⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hda, hcd, ordLe_refl a⟩))))
    · subst hcd
      rcases ordLt_trichotomy hM a c with hac | rfl | hca
      · exact Or.inl (Or.inl ⟨hac, ordLe_refl a, ordLe_refl c⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hca, ordLe_refl c, ordLe_refl a⟩))
    · rcases ordLt_trichotomy hM a c with hac | rfl | hca
      · exact Or.inl (Or.inl ⟨hac, ordLe_refl a, Or.inl hdc⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hdc, ordLe_refl a, hdc⟩))))))
      · exact Or.inr (Or.inr (Or.inl ⟨hca, Or.inl hdc, ordLe_refl a⟩))
  · rcases ordLt_trichotomy hM c d with hcd | hcd | hdc
    · rcases ordLt_trichotomy hM a d with had | rfl | hda
      · exact Or.inl (Or.inr (Or.inl ⟨had, Or.inl hba, hcd⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hcd, Or.inl hba⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hda, hcd, Or.inl hba⟩))))
    · subst hcd
      rcases ordLt_trichotomy hM a c with hac | rfl | hca
      · exact Or.inl (Or.inl ⟨hac, Or.inl hba, ordLe_refl c⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hba, ordLe_refl a, hba⟩)))))
      · exact Or.inr (Or.inr (Or.inl ⟨hca, ordLe_refl c, Or.inl hba⟩))
    · rcases ordLt_trichotomy hM a c with hac | rfl | hca
      · exact Or.inl (Or.inl ⟨hac, Or.inl hba, Or.inl hdc⟩)
      · rcases ordLt_trichotomy hM b d with hbd | rfl | hdb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hba, Or.inl hdc, hbd⟩)))))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hdc, Or.inl hba, hdb⟩))))))
      · exact Or.inr (Or.inr (Or.inl ⟨hca, Or.inl hdc, Or.inl hba⟩))

private lemma gpair_inj {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {a b c d : M.Ord} (h : M.gpair a b = M.gpair c d) : a = c ∧ b = d := by
  rcases godelPairLt_trichotomy hM a b c d with hlt | heq | hgt
  · have := godelPairLt_of_cases hM hlt
    rw [h] at this
    exact False.elim (ordLt_irrefl hM _ this)
  · exact heq
  · have := godelPairLt_of_cases hM hgt
    rw [h] at this
    exact False.elim (ordLt_irrefl hM _ this)

private lemma ord_le_gpair_zero {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z : M.Ord} (hz : IsZeroOrd M z) (y : M.Ord) : OrdLe M y (M.gpair z y) := by
  apply Classical.byContradiction
  intro hnot
  rcases (exists_ord_cls hM).2 with ⟨C0⟩
  have hlt : OrdLt M (M.gpair z y) y := by
    rcases ordLt_trichotomy hM y (M.gpair z y) with h | h | h
    · exact False.elim (hnot (Or.inl h))
    · exact False.elim (hnot (Or.inr h))
    · exact h
  let φ : BSForm := bEx0 (bAnd (.gpair 2 1 0) (ordLtForm 0 1))
  have hex : ∃ u : M.Ord, BSSat M (extendEnv (env1 z) u) (env1 C0) φ := by
    refine ⟨y, ?_⟩
    simp only [φ, bsSat_bEx0, bsSat_bAnd, bsSat_ordLtForm, BSSat, extendEnv, env1]
    exact ⟨M.gpair z y, rfl, hlt⟩
  rcases ord_wellFounded hM φ (env1 z) (env1 C0) hex with ⟨u, hu, hmin⟩
  simp only [φ, bsSat_bEx0, bsSat_bAnd, bsSat_ordLtForm, BSSat, extendEnv, env1] at hu
  rcases hu with ⟨p, hp, hpu⟩
  subst hp
  have hmono : OrdLt M (M.gpair z (M.gpair z u)) (M.gpair z u) := by
    apply godelPairLt_of_cases hM
    rcases zeroOrd_le hM hz (M.gpair z u) with hzp | hzp
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpu, hzp, ordLt_trans hM hzp hpu⟩)))
    · rw [← hzp]
      exact Or.inr (Or.inl ⟨hzp ▸ hpu, ordLe_refl z, hzp ▸ hpu⟩)
  apply hmin (M.gpair z u) hpu
  simp only [φ, bsSat_bEx0, bsSat_bAnd, bsSat_ordLtForm, BSSat, extendEnv, env1]
  exact ⟨M.gpair z (M.gpair z u), rfl, hmono⟩

private lemma ord_le_gpair {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) (a b : M.Ord) :
    OrdLe M a (M.gpair a b) ∧ OrdLe M b (M.gpair a b) := by
  rcases exists_zeroOrd hM with ⟨z, hz⟩
  have h0m : ∀ m : M.Ord, OrdLe M m (M.gpair z m) := ord_le_gpair_zero hM hz
  have hle_max : ∀ m : M.Ord, OrdLe M a m → OrdLe M b m → (m = a ∨ m = b) →
      OrdLe M m (M.gpair a b) := by
    intro m ham hbm hmeq
    have hzm : OrdLe M (M.gpair z m) (M.gpair a b) := by
      rcases godelPairLt_trichotomy hM z m a b with hlt | ⟨rfl, rfl⟩ | hgt
      · exact Or.inl (godelPairLt_of_cases hM hlt)
      · exact Or.inr rfl
      · exfalso
        have hlt_ab : OrdLt M (M.gpair a b) (M.gpair z m) := godelPairLt_of_cases hM hgt
        rcases zeroOrd_le hM hz m with hzm_lt | hzm_eq
        · rcases hgt with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩ |
            ⟨_, _, h3, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, h4⟩
          · exact (ordLe_iff_not_lt hM m z).mp h3 hzm_lt
          · rcases hmeq with rfl | rfl
            · exact ordLt_irrefl hM m h1
            · exact (ordLe_iff_not_lt hM m a).mp h2 h1
          · exact (ordLe_iff_not_lt hM m z).mp h3 hzm_lt
          · rcases hmeq with rfl | rfl
            · exact ordLt_asym hM h2 h1
            · exact ordLt_irrefl hM m h1
          · exact (ordLe_iff_not_lt hM m z).mp h3 hzm_lt
          · exact (ordLe_iff_not_lt hM m z).mp h3 hzm_lt
          · exact hz a h4
        · subst hzm_eq
          have ha0 : a = z := by rcases ham with h | rfl; exact False.elim (hz a h); rfl
          have hb0 : b = z := by rcases hbm with h | rfl; exact False.elim (hz b h); rfl
          rw [ha0, hb0] at hlt_ab
          exact ordLt_irrefl hM _ hlt_ab
    exact ordLe_trans hM (h0m m) hzm
  rcases ordLt_trichotomy hM a b with hab | rfl | hba
  · have hb : OrdLe M b (M.gpair a b) := hle_max b (Or.inl hab) (ordLe_refl b) (Or.inr rfl)
    exact ⟨ordLe_trans hM (Or.inl hab) hb, hb⟩
  · have ha : OrdLe M a (M.gpair a a) := hle_max a (ordLe_refl a) (ordLe_refl a) (Or.inl rfl)
    exact ⟨ha, ha⟩
  · have ha : OrdLe M a (M.gpair a b) := hle_max a (ordLe_refl a) (Or.inl hba) (Or.inl rfl)
    exact ⟨ha, ordLe_trans hM (Or.inl hba) ha⟩

private lemma ord_lt_gpair_pos {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z t p : M.Ord} (hz : IsZeroOrd M z) (hzt : OrdLt M z t) :
    OrdLt M p (M.gpair t p) := by
  have h1 : OrdLe M p (M.gpair z p) := ord_le_gpair_zero hM hz p
  have h2 : OrdLt M (M.gpair z p) (M.gpair t p) := by
    apply godelPairLt_of_cases hM
    rcases zeroOrd_le hM hz p with hzp | rfl
    · rcases ordLt_trichotomy hM t p with htp | rfl | hpt
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hzp, htp, hzt⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hzp, ordLe_refl t⟩)))))
      · exact Or.inr (Or.inr (Or.inl ⟨hpt, hzp, Or.inl hpt⟩))
    · exact Or.inl ⟨hzt, ordLe_refl z, Or.inl hzt⟩
  exact ordLt_of_le_of_lt hM h1 h2

private lemma ord_lt_gpair_snd {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {β₀ γ β₁ : M.Ord} (h : OrdLt M γ β₁) :
    OrdLt M (M.gpair β₀ γ) (M.gpair β₀ β₁) := by
  apply godelPairLt_of_cases hM
  rcases ordLt_trichotomy hM β₁ β₀ with hlt | heq | hgt
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (ordLt_trans hM h hlt), Or.inl hlt, h⟩))))
  · subst heq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl h, ordLe_refl β₁, h⟩))))
  · rcases ordLt_trichotomy hM γ β₀ with hγ | rfl | hγ
    · exact Or.inr (Or.inl ⟨hgt, Or.inl hγ, hgt⟩)
    · exact Or.inr (Or.inl ⟨hgt, ordLe_refl γ, hgt⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hγ, hgt⟩)))

/-! ## Section 3: Universal `*`-Recursive Evaluation Class `F_univ` -/

private lemma isRecCode_base {M : OrdClassStruct} {z n : M.Ord} {k : Nat}
    (hz : IsZeroOrd M z) (hk : k ≤ 7) (hn : IsNatOrd M k n) :
    IsRecCode M (M.gpair z n) :=
  fun _ hC => hC.1 z hz k hk n hn

private lemma isRecCode_compound {M : OrdClassStruct} {t g h : M.Ord}
    (ht : IsNatOrd M 1 t ∨ IsNatOrd M 2 t ∨ IsNatOrd M 3 t)
    (hg : IsRecCode M g) (hh : IsRecCode M h) :
    IsRecCode M (M.gpair t (M.gpair g h)) :=
  fun C hC => hC.2 t ht g h (hg C hC) (hh C hC)

private lemma isRecCode_cases {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {c : M.Ord} (hc : IsRecCode M c) :
    (∃ z n : M.Ord, IsZeroOrd M z ∧
      (IsNatOrd M 0 n ∨ IsNatOrd M 1 n ∨ IsNatOrd M 2 n ∨ IsNatOrd M 3 n ∨
       IsNatOrd M 4 n ∨ IsNatOrd M 5 n ∨ IsNatOrd M 6 n ∨ IsNatOrd M 7 n) ∧
      c = M.gpair z n) ∨
    (∃ t g h : M.Ord, (IsNatOrd M 1 t ∨ IsNatOrd M 2 t ∨ IsNatOrd M 3 t) ∧
      IsRecCode M g ∧ IsRecCode M h ∧ c = M.gpair t (M.gpair g h)) := by
  rcases (exists_ord_cls hM).1 with ⟨x0⟩
  rcases (exists_ord_cls hM).2 with ⟨C0⟩
  let φ : BSForm :=
    bOr
      (bEx0 (bEx0 (bAnd (isZeroForm 1)
        (bAnd (bOr (isNatOrdForm 0 0) (bOr (isNatOrdForm 1 0) (bOr (isNatOrdForm 2 0)
              (bOr (isNatOrdForm 3 0) (bOr (isNatOrdForm 4 0) (bOr (isNatOrdForm 5 0)
              (bOr (isNatOrdForm 6 0) (isNatOrdForm 7 0))))))))
              (.gpair 1 0 2)))))
      (bEx0 (bEx0 (bEx0 (bAnd (bOr (isNatOrdForm 1 2) (bOr (isNatOrdForm 2 2) (isNatOrdForm 3 2)))
        (bAnd (isRecCodeForm 1)
          (bAnd (isRecCodeForm 0)
            (bEx0 (bAnd (.gpair 2 1 0) (.gpair 3 0 4)))))))))
  rcases hM.2.1 φ (env1 x0) (env1 C0) with ⟨C, hC⟩
  have hC_spec : ∀ u : M.Ord, M.mem u C ↔
      (∃ z n : M.Ord, IsZeroOrd M z ∧
        (IsNatOrd M 0 n ∨ IsNatOrd M 1 n ∨ IsNatOrd M 2 n ∨ IsNatOrd M 3 n ∨
         IsNatOrd M 4 n ∨ IsNatOrd M 5 n ∨ IsNatOrd M 6 n ∨ IsNatOrd M 7 n) ∧
        u = M.gpair z n) ∨
      (∃ t g h : M.Ord, (IsNatOrd M 1 t ∨ IsNatOrd M 2 t ∨ IsNatOrd M 3 t) ∧
        IsRecCode M g ∧ IsRecCode M h ∧ u = M.gpair t (M.gpair g h)) := by
    intro u
    rw [hC u]
    simp only [φ, bsSat_bOr, bsSat_bEx0, bsSat_bAnd, bsSat_isZeroForm, bsSat_isNatOrdForm,
      bsSat_isRecCodeForm, BSSat, extendEnv]
    constructor
    · rintro (⟨z, n, hz, hn, heq⟩ | ⟨t, g, h, ht, hg, hh, p, hp, heq⟩)
      · exact Or.inl ⟨z, n, hz, hn, heq.symm⟩
      · exact Or.inr ⟨t, g, h, ht, hg, hh, (hp ▸ heq).symm⟩
    · rintro (⟨z, n, hz, hn, heq⟩ | ⟨t, g, h, ht, hg, hh, heq⟩)
      · exact Or.inl ⟨z, n, hz, hn, heq.symm⟩
      · exact Or.inr ⟨t, g, h, ht, hg, hh, M.gpair g h, rfl, heq.symm⟩
  have hC_closed : IsRecCodeClosed M C := by
    refine ⟨?_, ?_⟩
    · intro z hz k hk n hn
      rw [hC_spec]
      left
      refine ⟨z, n, hz, ?_, rfl⟩
      match k, hk with
      | 0, _ => exact Or.inl hn
      | 1, _ => exact Or.inr (Or.inl hn)
      | 2, _ => exact Or.inr (Or.inr (Or.inl hn))
      | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl hn)))
      | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn))))
      | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn)))))
      | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn))))))
      | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn))))))
    · intro t ht g h hg hh
      have hg' : IsRecCode M g := by
        rcases (hC_spec g).mp hg with ⟨z, n, hz, hn, rfl⟩ | ⟨t', g', h', ht', hg', hh', rfl⟩
        · rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact isRecCode_base hz (by decide) h0
          · exact isRecCode_base hz (by decide) h1
          · exact isRecCode_base hz (by decide) h2
          · exact isRecCode_base hz (by decide) h3
          · exact isRecCode_base hz (by decide) h4
          · exact isRecCode_base hz (by decide) h5
          · exact isRecCode_base hz (by decide) h6
          · exact isRecCode_base hz (by decide) h7
        · exact isRecCode_compound ht' hg' hh'
      have hh' : IsRecCode M h := by
        rcases (hC_spec h).mp hh with ⟨z, n, hz, hn, rfl⟩ | ⟨t', g', h', ht', hg', hh', rfl⟩
        · rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact isRecCode_base hz (by decide) h0
          · exact isRecCode_base hz (by decide) h1
          · exact isRecCode_base hz (by decide) h2
          · exact isRecCode_base hz (by decide) h3
          · exact isRecCode_base hz (by decide) h4
          · exact isRecCode_base hz (by decide) h5
          · exact isRecCode_base hz (by decide) h6
          · exact isRecCode_base hz (by decide) h7
        · exact isRecCode_compound ht' hg' hh'
      exact (hC_spec _).mpr (Or.inr ⟨t, g, h, ht, hg', hh', rfl⟩)
  exact (hC_spec c).mp (hc C hC_closed)

private lemma evalStep_mono_sv {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {F₁ F₂ : M.Cls}
    (hsub : ∀ t : M.Ord, M.mem t F₁ → M.mem t F₂)
    (hsv : ∀ c x v₁ v₂ : M.Ord,
      M.mem (M.gpair c (M.gpair x v₁)) F₂ → M.mem (M.gpair c (M.gpair x v₂)) F₂ → v₁ = v₂)
    {c x v : M.Ord} (h : EvalStep M F₁ c x v) : EvalStep M F₂ c x v := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · rcases h with ⟨t, g, h', y, ht, hc, hm1, hm2⟩
    exact Or.inr (Or.inl ⟨t, g, h', y, ht, hc, hsub _ hm1, hsub _ hm2⟩)
  · rcases h with ⟨t, g, h', v₁, v₂, ht, hc, hm1, hm2, hv⟩
    exact Or.inr (Or.inr (Or.inl ⟨t, g, h', v₁, v₂, ht, hc, hsub _ hm1, hsub _ hm2, hv⟩))
  · rcases h with ⟨t, g, h', β₀, β₁, z, ht, hz, hc, hx, hall, hmin⟩
    have lift_wit : ∀ δ γ w r,
        M.mem (M.gpair h' (M.gpair (M.gpair δ β₁) γ)) F₁ →
        ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ) w)) F₁) ∨
         (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) →
        M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) F₁ →
        M.mem (M.gpair h' (M.gpair (M.gpair δ β₁) γ)) F₂ ∧
        ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ) w)) F₂) ∨
         (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) ∧
        M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) F₂ := by
      intro δ γ w r hm1 hm2 hm3
      refine ⟨hsub _ hm1, ?_, hsub _ hm3⟩
      rcases hm2 with ⟨h1, h2, h3⟩ | hr
      · exact Or.inl ⟨h1, h2, hsub _ h3⟩
      · exact Or.inr hr
    have match_wit : ∀ δ γ w r γ' w' r',
        M.mem (M.gpair h' (M.gpair (M.gpair δ β₁) γ)) F₁ →
        ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ) w)) F₁) ∨
         (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) →
        M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) F₁ →
        M.mem (M.gpair h' (M.gpair (M.gpair δ β₁) γ')) F₂ →
        ((OrdLe M γ' β₁ ∧ γ' ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ') w')) F₂) ∨
         (¬ (OrdLe M γ' β₁ ∧ γ' ≠ β₁) ∧ w' = z)) →
        M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w')) r')) F₂ → r' = r := by
      intro δ γ w r γ' w' r' hm1 hm2 hm3 hm1' hm2' hm3'
      have hγ : γ' = γ := hsv h' _ γ' γ hm1' (hsub _ hm1)
      subst hγ
      have hw : w' = w := by
        rcases hm2 with ⟨h1, h2, h3⟩ | ⟨hn, rfl⟩
        · rcases hm2' with ⟨_, _, h3'⟩ | ⟨hn', _⟩
          · exact hsv c _ w' w h3' (hsub _ h3)
          · exact False.elim (hn' ⟨h1, h2⟩)
        · rcases hm2' with ⟨h1', h2', _⟩ | ⟨_, rfl⟩
          · exact False.elim (hn ⟨h1', h2'⟩)
          · rfl
      subst hw
      exact hsv g _ r' r hm3' (hsub _ hm3)
    right; right; right
    refine ⟨t, g, h', β₀, β₁, z, ht, hz, hc, hx, ?_, ?_⟩
    · intro δ hδ
      rcases hall δ hδ with ⟨γ, w, r, hm1, hm2, hm3⟩
      exact ⟨γ, w, r, lift_wit δ γ w r hm1 hm2 hm3⟩
    · rcases hmin with ⟨hv, ⟨γ, w, r, hm1, hm2, hm3, hzr⟩, hlt0⟩ | ⟨rfl, hall0⟩
      · left
        refine ⟨hv, ⟨γ, w, r, (lift_wit v γ w r hm1 hm2 hm3).1,
          (lift_wit v γ w r hm1 hm2 hm3).2.1, (lift_wit v γ w r hm1 hm2 hm3).2.2, hzr⟩, ?_⟩
        intro δ hδv γ' w' r' hm1' hm2' hm3'
        rcases hall δ (ordLt_trans hM hδv hv) with ⟨γ, w, r, hm1, hm2, hm3⟩
        exact (match_wit δ γ w r γ' w' r' hm1 hm2 hm3 hm1' hm2' hm3').trans
          (hlt0 δ hδv γ w r hm1 hm2 hm3)
      · right
        refine ⟨rfl, fun δ hδ γ' w' r' hm1' hm2' hm3' => ?_⟩
        rcases hall δ hδ with ⟨γ, w, r, hm1, hm2, hm3⟩
        exact (match_wit δ γ w r γ' w' r' hm1 hm2 hm3 hm1' hm2' hm3').trans
          (hall0 δ hδ γ w r hm1 hm2 hm3)

private lemma subcode_lt {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {k : Nat} {t : M.Ord} (g h : M.Ord) (hk : 0 < k) (ht : IsNatOrd M k t) :
    OrdLt M g (M.gpair t (M.gpair g h)) ∧ OrdLt M h (M.gpair t (M.gpair g h)) := by
  rcases exists_zeroOrd hM with ⟨z, hz⟩
  have hzt : OrdLt M z t := natOrd_lt_of_lt hM (m := 0) hk hz ht
  have hgh : OrdLt M (M.gpair g h) (M.gpair t (M.gpair g h)) := ord_lt_gpair_pos hM hz hzt
  have hle := ord_le_gpair hM g h
  exact ⟨ordLt_of_le_of_lt hM hle.1 hgh, ordLt_of_le_of_lt hM hle.2 hgh⟩

/-- Any two valid partial evaluation graphs agree on every common `(c, x)`. -/
private lemma evalGraph_agree {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {F₁ F₂ : M.Cls} (hF₁ : IsValidEvalGraph M F₁) (hF₂ : IsValidEvalGraph M F₂) :
    ∀ c x v₁ v₂ : M.Ord,
      M.mem (M.gpair c (M.gpair x v₁)) F₁ → M.mem (M.gpair c (M.gpair x v₂)) F₂ → v₁ = v₂ := by
  apply Classical.byContradiction
  intro hnot
  rcases (exists_ord_cls hM).1 with ⟨x0⟩
  let φc : BSForm :=
    bEx0 (bEx0 (bEx0 (bAnd (memTripleForm 3 2 1 0)
      (bAnd (memTripleForm 3 2 0 1) (bNot (.eq0 1 0))))))
  have hex_c : ∃ c : M.Ord, BSSat M (extendEnv (env1 x0) c) (env2 F₁ F₂) φc := by
    apply Classical.byContradiction
    intro hne
    apply hnot
    intro c x v₁ v₂ h1 h2
    apply Classical.byContradiction
    intro hv
    apply hne
    refine ⟨c, ?_⟩
    simp only [φc, bsSat_bEx0, bsSat_bAnd, bsSat_bNot, bsSat_memTripleForm, BSSat, extendEnv, env2, env1]
    exact ⟨x, v₁, v₂, h1, h2, hv⟩
  rcases ord_wellFounded hM φc (env1 x0) (env2 F₁ F₂) hex_c with ⟨c, hc_sat, hc_min⟩
  simp only [φc, bsSat_bEx0, bsSat_bAnd, bsSat_bNot, bsSat_memTripleForm, BSSat, extendEnv, env2, env1] at hc_sat
  let φx : BSForm :=
    bEx0 (bEx0 (bAnd (memTripleForm 3 2 1 0)
      (bAnd (memTripleForm 3 2 0 1) (bNot (.eq0 1 0)))))
  have hex_x : ∃ x : M.Ord, BSSat M (extendEnv (env1 c) x) (env2 F₁ F₂) φx := by
    rcases hc_sat with ⟨x, v₁, v₂, h1, h2, hv⟩
    refine ⟨x, ?_⟩
    simp only [φx, bsSat_bEx0, bsSat_bAnd, bsSat_bNot, bsSat_memTripleForm, BSSat, extendEnv, env2, env1]
    exact ⟨v₁, v₂, h1, h2, hv⟩
  rcases ord_wellFounded hM φx (env1 c) (env2 F₁ F₂) hex_x with ⟨x, hx_sat, hx_min⟩
  simp only [φx, bsSat_bEx0, bsSat_bAnd, bsSat_bNot, bsSat_memTripleForm, BSSat, extendEnv, env2, env1] at hx_sat
  rcases hx_sat with ⟨v₁, v₂, h1, h2, hvne⟩
  have hagree_c : ∀ c' x' u₁ u₂ : M.Ord, OrdLt M c' c →
      M.mem (M.gpair c' (M.gpair x' u₁)) F₁ → M.mem (M.gpair c' (M.gpair x' u₂)) F₂ → u₁ = u₂ := by
    intro c' x' u₁ u₂ hlt hm1 hm2
    apply Classical.byContradiction
    intro hne
    apply hc_min c' hlt
    simp only [φc, bsSat_bEx0, bsSat_bAnd, bsSat_bNot, bsSat_memTripleForm, BSSat, extendEnv, env2, env1]
    exact ⟨x', u₁, u₂, hm1, hm2, hne⟩
  have hagree_x : ∀ x' u₁ u₂ : M.Ord, OrdLt M x' x →
      M.mem (M.gpair c (M.gpair x' u₁)) F₁ → M.mem (M.gpair c (M.gpair x' u₂)) F₂ → u₁ = u₂ := by
    intro x' u₁ u₂ hlt hm1 hm2
    apply Classical.byContradiction
    intro hne
    apply hx_min x' hlt
    simp only [φx, bsSat_bEx0, bsSat_bAnd, bsSat_bNot, bsSat_memTripleForm, BSSat, extendEnv, env2, env1]
    exact ⟨u₁, u₂, hm1, hm2, hne⟩
  have hs1 := hF₁.2.2 c x v₁ h1
  have hs2 := hF₂.2.2 c x v₂ h2
  have base_ne_comp : ∀ {z n t p : M.Ord} {k : Nat},
      IsZeroOrd M z → 0 < k → IsNatOrd M k t → M.gpair z n = M.gpair t p → False := by
    intro z n t p k hz hk ht heq
    exact natOrd_ne_of_ne hM (m := 0) (Nat.ne_of_lt hk) hz ht (gpair_inj hM heq).1
  apply hvne
  rcases hs1 with ⟨z₁, n₁, hz₁, hb1⟩ | ⟨t₁, g₁, h₁', y₁, ht₁, hc₁, hm11, hm12⟩ |
    ⟨t₁, g₁, h₁', u₁, w₁, ht₁, hc₁, hm11, hm12, hv1⟩ |
    ⟨t₁, g₁, h₁', β₀₁, β₁₁, z₁, ht₁, hz₁, hc₁, hx₁, hall₁, hmin₁⟩
  · -- F₁ is base
    rcases hs2 with ⟨z₂, n₂, hz₂, hb2⟩ | ⟨t₂, g₂, h₂', _, ht₂, hc₂, _, _⟩ |
      ⟨t₂, g₂, h₂', _, _, ht₂, hc₂, _, _, _⟩ | ⟨t₂, g₂, h₂', _, _, _, ht₂, _, hc₂, _, _, _⟩
    · have hz_eq : z₁ = z₂ := zeroOrd_uniq hM hz₁ hz₂
      subst hz_eq
      rcases hb1 with ⟨hn1, hc1, hv1⟩ | ⟨hn1, hc1, b₁, hb1'⟩ | ⟨hn1, hc1, a₁, ha1'⟩ |
        ⟨hn1, hc1, a₁, b₁, one₁, hab1, hone1, hcase1⟩ | ⟨hn1, hc1, a₁, b₁, one₁, hab1, hone1, hcase1⟩ |
        ⟨hn1, hc1, a₁, b₁, one₁, hab1, hone1, hcase1⟩ | ⟨hn1, hc1, one₁, hone1, hcase1⟩ |
        ⟨hn1, hc1, β₁, p₁, hbp1, hcase1⟩ <;>
      rcases hb2 with ⟨hn2, hc2, hv2⟩ | ⟨hn2, hc2, b₂, hb2'⟩ | ⟨hn2, hc2, a₂, ha2'⟩ |
        ⟨hn2, hc2, a₂, b₂, one₂, hab2, hone2, hcase2⟩ | ⟨hn2, hc2, a₂, b₂, one₂, hab2, hone2, hcase2⟩ |
        ⟨hn2, hc2, a₂, b₂, one₂, hab2, hone2, hcase2⟩ | ⟨hn2, hc2, one₂, hone2, hcase2⟩ |
        ⟨hn2, hc2, β₂, p₂, hbp2, hcase2⟩
      all_goals
        try (exfalso; exact natOrd_ne_of_ne hM (by decide) hn1 hn2 (gpair_inj hM (hc1.symm.trans hc2)).2)
      · exact hv1.trans hv2.symm
      · exact (gpair_inj hM (hb1'.trans hb2'.symm)).1
      · exact (gpair_inj hM (ha1'.trans ha2'.symm)).2
      · have ⟨ha, hb⟩ := gpair_inj hM (hab1.trans hab2.symm)
        have hone := natOrd_uniq hM hone1 hone2
        subst ha; subst hb; subst hone
        rcases hcase1 with ⟨hpos1, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hcase2 with ⟨hpos2, rfl⟩ | ⟨ha0, hb0, rfl⟩
        · rfl
        · rcases hpos1 with h | h <;> exact False.elim (ordLt_irrefl hM _ (by first | (rw [ha0] at h; exact h) | (rw [hb0] at h; exact h)))
        · rcases hpos2 with h | h <;> exact False.elim (ordLt_irrefl hM _ h)
        · rfl
      · have ⟨ha, hb⟩ := gpair_inj hM (hab1.trans hab2.symm)
        have hone := natOrd_uniq hM hone1 hone2
        subst ha; subst hb; subst hone
        rcases hcase1 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcase2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact False.elim (h' h)
        · exact False.elim (h h')
        · rfl
      · have ⟨ha, hb⟩ := gpair_inj hM (hab1.trans hab2.symm)
        have hone := natOrd_uniq hM hone1 hone2
        subst ha; subst hb; subst hone
        rcases hcase1 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcase2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact False.elim (h' h)
        · exact False.elim (h h')
        · rfl
      · have hone := natOrd_uniq hM hone1 hone2
        subst hone
        rcases hcase1 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcase2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact False.elim (h' h)
        · exact False.elim (h h')
        · rfl
      · have ⟨hβ, hp⟩ := gpair_inj hM (hbp1.trans hbp2.symm)
        subst hβ; subst hp
        rcases hcase1 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcase2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · rfl
        · exact False.elim (h' h)
        · exact False.elim (h h')
        · rfl
    · exfalso; rcases hb1 with ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ |
        ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ <;>
        exact base_ne_comp hz₁ (by decide) ht₂ (hc1.symm.trans hc₂)
    · exfalso; rcases hb1 with ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ |
        ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ <;>
        exact base_ne_comp hz₁ (by decide) ht₂ (hc1.symm.trans hc₂)
    · exfalso; rcases hb1 with ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ |
        ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ <;>
        exact base_ne_comp hz₁ (by decide) ht₂ (hc1.symm.trans hc₂)
  · -- F₁ is comp (tag 1)
    rcases hs2 with ⟨z₂, _, hz₂, hb2⟩ | ⟨t₂, g₂, h₂', y₂, _, hc₂, hm21, hm22⟩ |
      ⟨t₂, _, _, _, _, ht₂, hc₂, _, _, _⟩ | ⟨t₂, _, _, _, _, _, ht₂, _, hc₂, _, _, _⟩
    · exfalso; rcases hb2 with ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ |
        ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ <;>
        exact base_ne_comp hz₂ (by decide) ht₁ (hc2.symm.trans hc₁)
    · have ⟨_, hgh⟩ := gpair_inj hM (hc₁.symm.trans hc₂)
      have ⟨hg, hh⟩ := gpair_inj hM hgh
      subst hg; subst hh
      have ⟨hg_lt, hh_lt⟩ := subcode_lt hM g₁ h₁' (by decide) ht₁
      rw [← hc₁] at hg_lt hh_lt
      have hy : y₁ = y₂ := hagree_c h₁' x y₁ y₂ hh_lt hm11 hm21
      subst hy
      exact hagree_c g₁ y₁ v₁ v₂ hg_lt hm12 hm22
    · exfalso; exact natOrd_ne_of_ne hM (by decide) ht₁ ht₂ (gpair_inj hM (hc₁.symm.trans hc₂)).1
    · exfalso; exact natOrd_ne_of_ne hM (by decide) ht₁ ht₂ (gpair_inj hM (hc₁.symm.trans hc₂)).1
  · -- F₁ is pair (tag 2)
    rcases hs2 with ⟨z₂, _, hz₂, hb2⟩ | ⟨t₂, _, _, _, ht₂, hc₂, _, _⟩ |
      ⟨t₂, g₂, h₂', u₂, w₂, _, hc₂, hm21, hm22, hv2⟩ | ⟨t₂, _, _, _, _, _, ht₂, _, hc₂, _, _, _⟩
    · exfalso; rcases hb2 with ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ |
        ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ <;>
        exact base_ne_comp hz₂ (by decide) ht₁ (hc2.symm.trans hc₁)
    · exfalso; exact natOrd_ne_of_ne hM (by decide) ht₁ ht₂ (gpair_inj hM (hc₁.symm.trans hc₂)).1
    · have ⟨_, hgh⟩ := gpair_inj hM (hc₁.symm.trans hc₂)
      have ⟨hg, hh⟩ := gpair_inj hM hgh
      subst hg; subst hh
      have ⟨hg_lt, hh_lt⟩ := subcode_lt hM g₁ h₁' (by decide) ht₁
      rw [← hc₁] at hg_lt hh_lt
      have hu : u₁ = u₂ := hagree_c g₁ x u₁ u₂ hg_lt hm11 hm21
      have hw : w₁ = w₂ := hagree_c h₁' x w₁ w₂ hh_lt hm12 hm22
      rw [hv1, hv2, hu, hw]
    · exfalso; exact natOrd_ne_of_ne hM (by decide) ht₁ ht₂ (gpair_inj hM (hc₁.symm.trans hc₂)).1
  · -- F₁ is recmin (tag 3)
    rcases hs2 with ⟨z₂, _, hz₂, hb2⟩ | ⟨t₂, _, _, _, ht₂, hc₂, _, _⟩ |
      ⟨t₂, _, _, _, _, ht₂, hc₂, _, _, _⟩ |
      ⟨t₂, g₂, h₂', β₀₂, β₁₂, z₂, _, hz₂, hc₂, hx₂, hall₂, hmin₂⟩
    · exfalso; rcases hb2 with ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ |
        ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ <;>
        exact base_ne_comp hz₂ (by decide) ht₁ (hc2.symm.trans hc₁)
    · exfalso; exact natOrd_ne_of_ne hM (by decide) ht₁ ht₂ (gpair_inj hM (hc₁.symm.trans hc₂)).1
    · exfalso; exact natOrd_ne_of_ne hM (by decide) ht₁ ht₂ (gpair_inj hM (hc₁.symm.trans hc₂)).1
    · have ⟨_, hgh⟩ := gpair_inj hM (hc₁.symm.trans hc₂)
      have ⟨hg, hh⟩ := gpair_inj hM hgh
      have ⟨hβ0, hβ1⟩ := gpair_inj hM (hx₁.trans hx₂.symm)
      have hz_eq := zeroOrd_uniq hM hz₁ hz₂
      subst hg; subst hh; subst hβ0; subst hβ1; subst hz_eq
      have ⟨hg_lt, hh_lt⟩ := subcode_lt hM g₁ h₁' (by decide) ht₁
      rw [← hc₁] at hg_lt hh_lt
      have hres_agree : ∀ δ γ₁ w₁ r₁ γ₂ w₂ r₂,
          M.mem (M.gpair h₁' (M.gpair (M.gpair δ β₁₁) γ₁)) F₁ →
          ((OrdLe M γ₁ β₁₁ ∧ γ₁ ≠ β₁₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀₁ γ₁) w₁)) F₁) ∨
           (¬ (OrdLe M γ₁ β₁₁ ∧ γ₁ ≠ β₁₁) ∧ w₁ = z₁)) →
          M.mem (M.gpair g₁ (M.gpair (M.gpair δ (M.gpair β₁₁ w₁)) r₁)) F₁ →
          M.mem (M.gpair h₁' (M.gpair (M.gpair δ β₁₁) γ₂)) F₂ →
          ((OrdLe M γ₂ β₁₁ ∧ γ₂ ≠ β₁₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀₁ γ₂) w₂)) F₂) ∨
           (¬ (OrdLe M γ₂ β₁₁ ∧ γ₂ ≠ β₁₁) ∧ w₂ = z₁)) →
          M.mem (M.gpair g₁ (M.gpair (M.gpair δ (M.gpair β₁₁ w₂)) r₂)) F₂ → r₁ = r₂ := by
        intro δ γ₁ w₁ r₁ γ₂ w₂ r₂ hm1a hm1b hm1c hm2a hm2b hm2c
        have hγ : γ₁ = γ₂ := hagree_c h₁' _ γ₁ γ₂ hh_lt hm1a hm2a
        subst hγ
        have hw : w₁ = w₂ := by
          rcases hm1b with ⟨hle, hne, hcw1⟩ | ⟨hn, rfl⟩
          · rcases hm2b with ⟨_, _, hcw2⟩ | ⟨hn', _⟩
            · have hγlt : OrdLt M γ₁ β₁₁ := by
                rcases hle with h | rfl
                · exact h
                · exact False.elim (hne rfl)
              have hxlt : OrdLt M (M.gpair β₀₁ γ₁) x := hx₁ ▸ ord_lt_gpair_snd hM hγlt
              exact hagree_x _ w₁ w₂ hxlt hcw1 hcw2
            · exact False.elim (hn' ⟨hle, hne⟩)
          · rcases hm2b with ⟨hle', hne', _⟩ | ⟨_, rfl⟩
            · exact False.elim (hn ⟨hle', hne'⟩)
            · rfl
        subst hw
        exact hagree_c g₁ _ r₁ r₂ hg_lt hm1c hm2c
      rcases hmin₁ with ⟨hv1_lt, ⟨γ₁, w₁, r₁, hm1a, hm1b, hm1c, hzr1⟩, hlt1⟩ | ⟨rfl, hall01⟩ <;>
      rcases hmin₂ with ⟨hv2_lt, ⟨γ₂, w₂, r₂, hm2a, hm2b, hm2c, hzr2⟩, hlt2⟩ | ⟨rfl, hall02⟩
      · rcases ordLt_trichotomy hM v₁ v₂ with h12 | heq | h21
        · exfalso
          rcases hall₂ v₁ hv1_lt with ⟨γ₂', w₂', r₂', hm2a', hm2b', hm2c'⟩
          have hr := hres_agree v₁ γ₁ w₁ r₁ γ₂' w₂' r₂' hm1a hm1b hm1c hm2a' hm2b' hm2c'
          have h0 := hlt2 v₁ h12 γ₂' w₂' r₂' hm2a' hm2b' hm2c'
          rw [hr, h0] at hzr1
          exact ordLt_irrefl hM z₁ hzr1
        · exact heq
        · exfalso
          rcases hall₁ v₂ hv2_lt with ⟨γ₁', w₁', r₁', hm1a', hm1b', hm1c'⟩
          have hr := hres_agree v₂ γ₁' w₁' r₁' γ₂ w₂ r₂ hm1a' hm1b' hm1c' hm2a hm2b hm2c
          have h0 := hlt1 v₂ h21 γ₁' w₁' r₁' hm1a' hm1b' hm1c'
          rw [← hr, h0] at hzr2
          exact ordLt_irrefl hM z₁ hzr2
      · exfalso
        rcases hall₂ v₁ hv1_lt with ⟨γ₂', w₂', r₂', hm2a', hm2b', hm2c'⟩
        have hr := hres_agree v₁ γ₁ w₁ r₁ γ₂' w₂' r₂' hm1a hm1b hm1c hm2a' hm2b' hm2c'
        have h0 := hall02 v₁ hv1_lt γ₂' w₂' r₂' hm2a' hm2b' hm2c'
        rw [hr, h0] at hzr1
        exact ordLt_irrefl hM z₁ hzr1
      · exfalso
        rcases hall₁ v₂ hv2_lt with ⟨γ₁', w₁', r₁', hm1a', hm1b', hm1c'⟩
        have hr := hres_agree v₂ γ₁' w₁' r₁' γ₂ w₂ r₂ hm1a' hm1b' hm1c' hm2a hm2b hm2c
        have h0 := hall01 v₂ hv2_lt γ₁' w₁' r₁' hm1a' hm1b' hm1c'
        rw [← hr, h0] at hzr2
        exact ordLt_irrefl hM z₁ hzr2
      · rfl

/-- Existence, totality, and uniqueness of the universal `*`-recursive evaluation class `F_univ`. -/
private theorem exists_univ_evalGraph {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) :
    ∃ F : M.Cls, IsValidEvalGraph M F ∧
      (∀ c x : M.Ord, IsRecCode M c → ∃ v : M.Ord,
        M.mem (M.gpair c (M.gpair x v)) F ∧
        ∀ v' : M.Ord, M.mem (M.gpair c (M.gpair x v')) F → v' = v) ∧
      (∀ F' : M.Cls, IsValidEvalGraph M F' →
        (∀ c x : M.Ord, IsRecCode M c → ∃ v : M.Ord, M.mem (M.gpair c (M.gpair x v)) F') →
        F' = F) := by
  rcases (exists_ord_cls hM).1 with ⟨x0⟩
  rcases (exists_ord_cls hM).2 with ⟨C0⟩
  let φF : BSForm :=
    bEx0 (bEx0 (bEx0 (bEx0
      (bAnd (.gpair 2 1 0) (bAnd (.gpair 3 0 4) (starRecFunForm 3 2 1))))))
  rcases hM.2.1 φF (env1 x0) (env1 C0) with ⟨Fu, hFu⟩
  have hFu_mem : ∀ c x v : M.Ord,
      M.mem (M.gpair c (M.gpair x v)) Fu ↔ StarRecFun M c x v := by
    intro c x v
    rw [hFu _]
    simp only [φF, bsSat_bEx0, bsSat_bAnd, bsSat_starRecFunForm, BSSat, extendEnv]
    constructor
    · rintro ⟨c', x', v', p, hp, hcp, hfun⟩
      have ⟨hc, hxp⟩ := gpair_inj hM (hp ▸ hcp)
      have ⟨hx, hv⟩ := gpair_inj hM hxp
      subst hc; subst hx; subst hv
      exact hfun
    · intro hfun
      exact ⟨c, x, v, M.gpair x v, rfl, rfl, hfun⟩
  have hFu_sub : ∀ {F' : M.Cls}, IsValidEvalGraph M F' → ∀ t : M.Ord, M.mem t F' → M.mem t Fu := by
    intro F' hF' t ht
    rcases hM.2.2.2.2.2.2.2.2.2.2.1 t with ⟨c, p, rfl⟩
    rcases hM.2.2.2.2.2.2.2.2.2.2.1 p with ⟨x, v, rfl⟩
    exact (hFu_mem c x v).mpr ⟨F', hF', ht⟩
  have hFu_sv : ∀ c x v₁ v₂ : M.Ord,
      M.mem (M.gpair c (M.gpair x v₁)) Fu → M.mem (M.gpair c (M.gpair x v₂)) Fu → v₁ = v₂ := by
    intro c x v₁ v₂ h1 h2
    rcases (hFu_mem c x v₁).mp h1 with ⟨F₁, hF₁, hm1⟩
    rcases (hFu_mem c x v₂).mp h2 with ⟨F₂, hF₂, hm2⟩
    exact evalGraph_agree hM hF₁ hF₂ c x v₁ v₂ hm1 hm2
  have hFu_valid : IsValidEvalGraph M Fu := by
    refine ⟨?_, hFu_sv, ?_⟩
    · intro c x v h
      rcases (hFu_mem c x v).mp h with ⟨F', hF', hm⟩
      exact hF'.1 c x v hm
    · intro c x v h
      rcases (hFu_mem c x v).mp h with ⟨F', hF', hm⟩
      exact evalStep_mono_sv hM (hFu_sub hF') hFu_sv (hF'.2.2 c x v hm)
  have hFu_insert : ∀ c x v : M.Ord, IsRecCode M c →
      (¬ ∃ v' : M.Ord, M.mem (M.gpair c (M.gpair x v')) Fu) →
      EvalStep M Fu c x v → M.mem (M.gpair c (M.gpair x v)) Fu := by
    intro c x v hc hnone hstep
    let φins : BSForm := bOr (.mem 0 0) (bEx0 (bAnd (.gpair 3 4 0) (.gpair 2 0 1)))
    rcases hM.2.1 φins (env3 c x v) (env1 Fu) with ⟨F', hF'⟩
    have hF'_spec : ∀ t : M.Ord, M.mem t F' ↔ M.mem t Fu ∨ t = M.gpair c (M.gpair x v) := by
      intro t
      rw [hF' t]
      simp only [φins, bsSat_bOr, bsSat_bEx0, bsSat_bAnd, BSSat, extendEnv, env3, env2, env1]
      constructor
      · rintro (h | ⟨p, hp, hcp⟩)
        · exact Or.inl h
        · exact Or.inr (hp ▸ hcp).symm
      · rintro (h | rfl)
        · exact Or.inl h
        · exact Or.inr ⟨M.gpair x v, rfl, rfl⟩
    have hsub' : ∀ t : M.Ord, M.mem t Fu → M.mem t F' := fun t ht => (hF'_spec t).mpr (Or.inl ht)
    have hsv' : ∀ c' x' v₁ v₂ : M.Ord,
        M.mem (M.gpair c' (M.gpair x' v₁)) F' → M.mem (M.gpair c' (M.gpair x' v₂)) F' → v₁ = v₂ := by
      intro c' x' v₁ v₂ h1 h2
      rcases (hF'_spec _).mp h1 with h1 | h1 <;> rcases (hF'_spec _).mp h2 with h2 | h2
      · exact hFu_sv c' x' v₁ v₂ h1 h2
      · have ⟨hc', hxp⟩ := gpair_inj hM h2
        have ⟨hx', _⟩ := gpair_inj hM hxp
        subst hc'; subst hx'
        exact False.elim (hnone ⟨v₁, h1⟩)
      · have ⟨hc', hxp⟩ := gpair_inj hM h1
        have ⟨hx', _⟩ := gpair_inj hM hxp
        subst hc'; subst hx'
        exact False.elim (hnone ⟨v₂, h2⟩)
      · have ⟨_, hxp⟩ := gpair_inj hM (h1.trans h2.symm)
        exact (gpair_inj hM hxp).2
    have hF'_valid : IsValidEvalGraph M F' := by
      refine ⟨?_, hsv', ?_⟩
      · intro c' x' v' hm
        rcases (hF'_spec _).mp hm with hm | hm
        · exact hFu_valid.1 c' x' v' hm
        · have ⟨hc', _⟩ := gpair_inj hM hm
          exact hc' ▸ hc
      · intro c' x' v' hm
        rcases (hF'_spec _).mp hm with hm | hm
        · exact evalStep_mono_sv hM hsub' hsv' (hFu_valid.2.2 c' x' v' hm)
        · have ⟨hc', hxp⟩ := gpair_inj hM hm
          have ⟨hx', hv'⟩ := gpair_inj hM hxp
          subst hc'; subst hx'; subst hv'
          exact evalStep_mono_sv hM hsub' hsv' hstep
    exact (hFu_mem c x v).mpr ⟨F', hF'_valid, (hF'_spec _).mpr (Or.inr rfl)⟩
  have hFu_total : ∀ c x : M.Ord, IsRecCode M c → ∃ v : M.Ord, M.mem (M.gpair c (M.gpair x v)) Fu := by
    apply Classical.byContradiction
    intro hnot
    let φc : BSForm := bAnd (isRecCodeForm 0) (bEx0 (bNot (bEx0 (memTripleForm 2 1 0 0))))
    have hex_c : ∃ c : M.Ord, BSSat M (extendEnv (env1 x0) c) (env1 Fu) φc := by
      apply Classical.byContradiction
      intro hne
      apply hnot
      intro c x hc
      apply Classical.byContradiction
      intro hnv
      apply hne
      refine ⟨c, ?_⟩
      simp only [φc, bsSat_bAnd, bsSat_isRecCodeForm, bsSat_bEx0, bsSat_bNot, bsSat_memTripleForm,
        extendEnv, env1]
      exact ⟨hc, x, hnv⟩
    rcases ord_wellFounded hM φc (env1 x0) (env1 Fu) hex_c with ⟨c, hc_sat, hc_min⟩
    simp only [φc, bsSat_bAnd, bsSat_isRecCodeForm, bsSat_bEx0, bsSat_bNot, bsSat_memTripleForm,
      extendEnv, env1] at hc_sat
    rcases hc_sat with ⟨hc_code, x_wit, hnv_wit⟩
    let φx : BSForm := bNot (bEx0 (memTripleForm 2 1 0 0))
    have hex_x : ∃ x : M.Ord, BSSat M (extendEnv (env1 c) x) (env1 Fu) φx := by
      refine ⟨x_wit, ?_⟩
      simp only [φx, bsSat_bNot, bsSat_bEx0, bsSat_memTripleForm, extendEnv, env1]
      exact hnv_wit
    rcases ord_wellFounded hM φx (env1 c) (env1 Fu) hex_x with ⟨x, hnone, hx_min⟩
    simp only [φx, bsSat_bNot, bsSat_bEx0, bsSat_memTripleForm, extendEnv, env1] at hnone
    have hdef_c : ∀ c' x' : M.Ord, IsRecCode M c' → OrdLt M c' c →
        ∃ v' : M.Ord, M.mem (M.gpair c' (M.gpair x' v')) Fu := by
      intro c' x' hc' hlt
      apply Classical.byContradiction
      intro hnv
      apply hc_min c' hlt
      simp only [φc, bsSat_bAnd, bsSat_isRecCodeForm, bsSat_bEx0, bsSat_bNot, bsSat_memTripleForm,
        extendEnv, env1]
      exact ⟨hc', x', hnv⟩
    have hdef_x : ∀ x' : M.Ord, OrdLt M x' x →
        ∃ v' : M.Ord, M.mem (M.gpair c (M.gpair x' v')) Fu := by
      intro x' hlt
      apply Classical.byContradiction
      intro hnv
      apply hx_min x' hlt
      simp only [φx, bsSat_bNot, bsSat_bEx0, bsSat_memTripleForm, extendEnv, env1]
      exact hnv
    rcases exists_natOrd hM 1 with ⟨one, hone⟩
    rcases isRecCode_cases hM hc_code with ⟨z, n, hz, hn, rfl⟩ | ⟨t, g, h', ht, hg, hh, rfl⟩
    · -- Base codes 0..7
      rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hnone ⟨x, hFu_insert _ x x hc_code hnone (Or.inl ⟨z, n, hz, Or.inl ⟨h0, rfl, rfl⟩⟩)⟩
      · rcases hM.2.2.2.2.2.2.2.2.2.2.1 x with ⟨a, b, hab⟩
        exact hnone ⟨a, hFu_insert _ x a hc_code hnone (Or.inl ⟨z, n, hz, Or.inr (Or.inl ⟨h1, rfl, b, hab⟩)⟩)⟩
      · rcases hM.2.2.2.2.2.2.2.2.2.2.1 x with ⟨a, b, hab⟩
        exact hnone ⟨b, hFu_insert _ x b hc_code hnone (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inl ⟨h2, rfl, a, hab⟩))⟩)⟩
      · rcases hM.2.2.2.2.2.2.2.2.2.2.1 x with ⟨a, b, hab⟩
        rcases zeroOrd_le hM hz a with ha | rfl
        · exact hnone ⟨one, hFu_insert _ x one hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl, a, b, one, hab, hone, Or.inl ⟨Or.inl ha, rfl⟩⟩)))⟩)⟩
        · rcases zeroOrd_le hM hz b with hb | rfl
          · exact hnone ⟨one, hFu_insert _ x one hc_code hnone
              (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl, z, b, one, hab, hone, Or.inl ⟨Or.inr hb, rfl⟩⟩)))⟩)⟩
          · exact hnone ⟨z, hFu_insert _ x z hc_code hnone
              (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl, z, z, one, hab, hone, Or.inr ⟨rfl, rfl, rfl⟩⟩)))⟩)⟩
      · rcases hM.2.2.2.2.2.2.2.2.2.2.1 x with ⟨a, b, hab⟩
        exact Classical.byCases
          (fun hlt : OrdLt M a b => hnone ⟨one, hFu_insert _ x one hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl, a, b, one, hab, hone, Or.inl ⟨hlt, rfl⟩⟩))))⟩)⟩)
          (fun hnlt => hnone ⟨z, hFu_insert _ x z hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl, a, b, one, hab, hone, Or.inr ⟨hnlt, rfl⟩⟩))))⟩)⟩)
      · rcases hM.2.2.2.2.2.2.2.2.2.2.1 x with ⟨a, b, hab⟩
        exact Classical.byCases
          (fun heq : a = b => hnone ⟨one, hFu_insert _ x one hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl, a, b, one, hab, hone, Or.inl ⟨heq, rfl⟩⟩)))))⟩)⟩)
          (fun hne => hnone ⟨z, hFu_insert _ x z hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl, a, b, one, hab, hone, Or.inr ⟨hne, rfl⟩⟩)))))⟩)⟩)
      · exact Classical.byCases
          (fun heq : x = z => hnone ⟨one, hFu_insert _ x one hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, rfl, one, hone, Or.inl ⟨heq, rfl⟩⟩))))))⟩)⟩)
          (fun hne => hnone ⟨z, hFu_insert _ x z hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, rfl, one, hone, Or.inr ⟨hne, rfl⟩⟩))))))⟩)⟩)
      · rcases hM.2.2.2.2.2.2.2.2.2.2.1 x with ⟨β, p, hbp⟩
        exact Classical.byCases
          (fun hlt : OrdLt M p β => hnone ⟨p, hFu_insert _ x p hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7, rfl, β, p, hbp, Or.inl ⟨hlt, rfl⟩⟩))))))⟩)⟩)
          (fun hnlt => hnone ⟨β, hFu_insert _ x β hc_code hnone
            (Or.inl ⟨z, n, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7, rfl, β, p, hbp, Or.inr ⟨hnlt, rfl⟩⟩))))))⟩)⟩)
    · -- Compound codes: comp (1), pair (2), recmin (3)
      rcases ht with h1 | h2 | h3
      · have ⟨hg_lt, hh_lt⟩ := subcode_lt hM g h' (by decide) h1
        rcases hdef_c h' x hh hh_lt with ⟨y, hy⟩
        rcases hdef_c g y hg hg_lt with ⟨v, hv⟩
        exact hnone ⟨v, hFu_insert _ x v hc_code hnone (Or.inr (Or.inl ⟨t, g, h', y, h1, rfl, hy, hv⟩))⟩
      · have ⟨hg_lt, hh_lt⟩ := subcode_lt hM g h' (by decide) h2
        rcases hdef_c g x hg hg_lt with ⟨v₁, hv₁⟩
        rcases hdef_c h' x hh hh_lt with ⟨v₂, hv₂⟩
        exact hnone ⟨M.gpair v₁ v₂, hFu_insert _ x (M.gpair v₁ v₂) hc_code hnone
          (Or.inr (Or.inr (Or.inl ⟨t, g, h', v₁, v₂, h2, rfl, hv₁, hv₂, rfl⟩)))⟩
      · have ⟨hg_lt, hh_lt⟩ := subcode_lt hM g h' (by decide) h3
        rcases exists_zeroOrd hM with ⟨z, hz⟩
        rcases hM.2.2.2.2.2.2.2.2.2.2.1 x with ⟨β₀, β₁, hx⟩
        have hall : ∀ δ : M.Ord, OrdLt M δ β₀ →
            ∃ γ w r : M.Ord,
              M.mem (M.gpair h' (M.gpair (M.gpair δ β₁) γ)) Fu ∧
              ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair (M.gpair t (M.gpair g h')) (M.gpair (M.gpair β₀ γ) w)) Fu) ∨
               (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) ∧
              M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) Fu := by
          intro δ _
          rcases hdef_c h' (M.gpair δ β₁) hh hh_lt with ⟨γ, hγ⟩
          have hw_ex : ∃ w : M.Ord,
              (OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair (M.gpair t (M.gpair g h')) (M.gpair (M.gpair β₀ γ) w)) Fu) ∨
              (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z) := by
            exact Classical.byCases
              (fun hcond : OrdLe M γ β₁ ∧ γ ≠ β₁ => by
                have hγlt : OrdLt M γ β₁ := by
                  rcases hcond.1 with h | h
                  · exact h
                  · exact False.elim (hcond.2 h)
                have hxlt : OrdLt M (M.gpair β₀ γ) x := hx ▸ ord_lt_gpair_snd hM hγlt
                rcases hdef_x (M.gpair β₀ γ) hxlt with ⟨w, hw⟩
                exact ⟨w, Or.inl ⟨hcond.1, hcond.2, hw⟩⟩)
              (fun hncond => ⟨z, Or.inr ⟨hncond, rfl⟩⟩)
          rcases hw_ex with ⟨w, hw⟩
          rcases hdef_c g (M.gpair δ (M.gpair β₁ w)) hg hg_lt with ⟨r, hr⟩
          exact ⟨γ, w, r, hγ, hw, hr⟩
        -- Search for minimal δ < β₀ with r > z
        let ρp : Nat → M.Ord := env6 (M.gpair t (M.gpair g h')) g h' β₀ β₁ z
        -- In extendEnv ρp δ: 0=δ, 1=c, 2=g, 3=h', 4=β₀, 5=β₁, 6=z
        let φd : BSForm :=
          bAnd (ordLtForm 0 4)
            (bEx0 (bEx0 (bEx0
              (bAnd (recMinStepForm 0 4 5 6 7 8 9 3 2 1 0) (ordLtForm 9 0)))))
        have hφd_iff : ∀ δ : M.Ord, BSSat M (extendEnv ρp δ) (env1 Fu) φd ↔
            OrdLt M δ β₀ ∧ ∃ γ w r : M.Ord,
              M.mem (M.gpair h' (M.gpair (M.gpair δ β₁) γ)) Fu ∧
              ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair (M.gpair t (M.gpair g h')) (M.gpair (M.gpair β₀ γ) w)) Fu) ∨
               (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) ∧
              M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) Fu ∧
              OrdLt M z r := by
          intro δ
          simp only [φd, bsSat_bAnd, bsSat_ordLtForm, bsSat_bEx0, bsSat_recMinStepForm,
            extendEnv, ρp, env6, env4, env3, env2, env1]
          exact ⟨fun ⟨h1, γ, w, r, ⟨h2, h3, h4⟩, h5⟩ => ⟨h1, γ, w, r, h2, h3, h4, h5⟩,
                 fun ⟨h1, γ, w, r, h2, h3, h4, h5⟩ => ⟨h1, γ, w, r, ⟨h2, h3, h4⟩, h5⟩⟩
        exact Classical.byCases
          (fun hex_d : ∃ δ : M.Ord, BSSat M (extendEnv ρp δ) (env1 Fu) φd => by
            rcases ord_wellFounded hM φd ρp (env1 Fu) hex_d with ⟨v, hv_sat, hv_min⟩
            rcases (hφd_iff v).mp hv_sat with ⟨hv_lt, γ, w, r, hm1, hm2, hm3, hzr⟩
            have hstep : EvalStep M Fu (M.gpair t (M.gpair g h')) x v := by
              right; right; right
              refine ⟨t, g, h', β₀, β₁, z, h3, hz, rfl, hx, hall, Or.inl ⟨hv_lt, ⟨γ, w, r, hm1, hm2, hm3, hzr⟩, ?_⟩⟩
              intro δ hδv γ' w' r' hm1' hm2' hm3'
              rcases zeroOrd_le hM hz r' with hzr' | rfl
              · exfalso
                apply hv_min δ hδv
                exact (hφd_iff δ).mpr ⟨ordLt_trans hM hδv hv_lt, γ', w', r', hm1', hm2', hm3', hzr'⟩
              · rfl
            exact hnone ⟨v, hFu_insert _ x v hc_code hnone hstep⟩)
          (fun hno_d => by
            have hstep : EvalStep M Fu (M.gpair t (M.gpair g h')) x β₀ := by
              right; right; right
              refine ⟨t, g, h', β₀, β₁, z, h3, hz, rfl, hx, hall, Or.inr ⟨rfl, ?_⟩⟩
              intro δ hδ γ' w' r' hm1' hm2' hm3'
              rcases zeroOrd_le hM hz r' with hzr' | rfl
              · exfalso
                exact hno_d ⟨δ, (hφd_iff δ).mpr ⟨hδ, γ', w', r', hm1', hm2', hm3', hzr'⟩⟩
              · rfl
            exact hnone ⟨β₀, hFu_insert _ x β₀ hc_code hnone hstep⟩)
  refine ⟨Fu, hFu_valid, ?_, ?_⟩
  · intro c x hc
    rcases hFu_total c x hc with ⟨v, hv⟩
    exact ⟨v, hv, fun v' hv' => hFu_sv c x v' v hv' hv⟩
  · intro F' hF' htot'
    apply hM.1 F' Fu
    intro t
    rcases hM.2.2.2.2.2.2.2.2.2.2.1 t with ⟨c, p, rfl⟩
    rcases hM.2.2.2.2.2.2.2.2.2.2.1 p with ⟨x, v, rfl⟩
    constructor
    · exact fun h => hFu_sub hF' _ h
    · intro h
      have hc : IsRecCode M c := hFu_valid.1 c x v h
      rcases htot' c x hc with ⟨v', hv'⟩
      have heq : v' = v := evalGraph_agree hM hF' hFu_valid c x v' v hv' h
      exact heq ▸ hv'

/-! ## Section 4 & 5: Evaluator Helpers and Closure Properties of `*`-Recursive Sets -/

private lemma starRecFun_uniq {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {c x v₁ v₂ : M.Ord} (h1 : StarRecFun M c x v₁) (h2 : StarRecFun M c x v₂) : v₁ = v₂ := by
  rcases h1 with ⟨F₁, hF₁, hm1⟩
  rcases h2 with ⟨F₂, hF₂, hm2⟩
  exact evalGraph_agree hM hF₁ hF₂ c x v₁ v₂ hm1 hm2

private lemma starRecFun_total {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {c : M.Ord} (hc : IsRecCode M c) (x : M.Ord) : ∃ v : M.Ord, StarRecFun M c x v := by
  rcases exists_univ_evalGraph hM with ⟨F, hF, htot, _⟩
  rcases htot c x hc with ⟨v, hv, _⟩
  exact ⟨v, F, hF, hv⟩

private lemma starRecFun_evalStep {M : OrdClassStruct}
    {c x v : M.Ord} (h : StarRecFun M c x v) :
    ∃ F : M.Cls, IsValidEvalGraph M F ∧ M.mem (M.gpair c (M.gpair x v)) F ∧ EvalStep M F c x v := by
  rcases h with ⟨F, hF, hm⟩
  exact ⟨F, hF, hm, hF.2.2 c x v hm⟩

private lemma starRecFun_fst {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z one a b : M.Ord} (hz : IsZeroOrd M z) (h1 : IsNatOrd M 1 one) :
    StarRecFun M (M.gpair z one) (M.gpair a b) a := by
  rcases starRecFun_total hM (isRecCode_base hz (by decide) h1) (M.gpair a b) with ⟨v, hv⟩
  rcases starRecFun_evalStep hv with ⟨F, _, _, hs⟩
  have heq : v = a := by
    rcases hs with ⟨z', n', hz', hb⟩ | ⟨t', _, _, _, ht', hc', _, _⟩ |
      ⟨t', _, _, _, _, ht', hc', _, _, _⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
    · rw [zeroOrd_uniq hM hz' hz] at hb
      rcases hb with ⟨hn', hc', _⟩ | ⟨_, _, b', hb'⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ |
        ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩
      all_goals try (exfalso; exact natOrd_ne_of_ne hM (by decide) h1 hn' (gpair_inj hM hc').2)
      exact (gpair_inj hM hb').1
    · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
    · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
    · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  exact heq ▸ hv

private lemma starRecFun_snd {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z two a b : M.Ord} (hz : IsZeroOrd M z) (h2 : IsNatOrd M 2 two) :
    StarRecFun M (M.gpair z two) (M.gpair a b) b := by
  rcases starRecFun_total hM (isRecCode_base hz (by decide) h2) (M.gpair a b) with ⟨v, hv⟩
  rcases starRecFun_evalStep hv with ⟨F, _, _, hs⟩
  have heq : v = b := by
    rcases hs with ⟨z', n', hz', hb⟩ | ⟨t', _, _, _, ht', hc', _, _⟩ |
      ⟨t', _, _, _, _, ht', hc', _, _, _⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
    · rw [zeroOrd_uniq hM hz' hz] at hb
      rcases hb with ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨_, _, a', ha'⟩ | ⟨hn', hc', _⟩ |
        ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩
      all_goals try (exfalso; exact natOrd_ne_of_ne hM (by decide) h2 hn' (gpair_inj hM hc').2)
      exact (gpair_inj hM ha').2
    · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
    · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
    · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  exact heq ▸ hv

private lemma starRecFun_or {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z one three a b : M.Ord} (hz : IsZeroOrd M z) (h1 : IsNatOrd M 1 one) (h3 : IsNatOrd M 3 three) :
    ∃ v : M.Ord, StarRecFun M (M.gpair z three) (M.gpair a b) v ∧
      (OrdLt M z v ↔ OrdLt M z a ∨ OrdLt M z b) := by
  rcases starRecFun_total hM (isRecCode_base hz (by decide) h3) (M.gpair a b) with ⟨v, hv⟩
  rcases starRecFun_evalStep hv with ⟨F, _, _, hs⟩
  refine ⟨v, hv, ?_⟩
  rcases hs with ⟨z', n', hz', hb⟩ | ⟨t', _, _, _, ht', hc', _, _⟩ |
    ⟨t', _, _, _, _, ht', hc', _, _, _⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
  · rw [zeroOrd_uniq hM hz' hz] at hb
    rcases hb with ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ |
      ⟨_, _, a', b', one', hab', hone', hcase⟩ | ⟨hn', hc', _⟩ |
      ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩
    all_goals try (exfalso; exact natOrd_ne_of_ne hM (by decide) h3 hn' (gpair_inj hM hc').2)
    have ⟨ha, hb'⟩ := gpair_inj hM hab'
    have hone := natOrd_uniq hM h1 hone'
    subst ha; subst hb'; subst hone
    have h01 : OrdLt M z one := natOrd_lt_of_lt hM (m := 0) (by decide) hz h1
    rcases hcase with ⟨hpos, hvone⟩ | ⟨haz, hbz, hvz⟩
    · rw [hvone]; exact ⟨fun _ => hpos, fun _ => h01⟩
    · rw [haz, hbz, hvz]
      exact ⟨fun h => False.elim (ordLt_irrefl hM z h),
             fun h => h.elim (fun h => False.elim (ordLt_irrefl hM z h)) (fun h => False.elim (ordLt_irrefl hM z h))⟩
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1

private lemma starRecFun_lt {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z one four a b : M.Ord} (hz : IsZeroOrd M z) (h1 : IsNatOrd M 1 one) (h4 : IsNatOrd M 4 four) :
    ∃ v : M.Ord, StarRecFun M (M.gpair z four) (M.gpair a b) v ∧
      (OrdLt M z v ↔ OrdLt M a b) := by
  rcases starRecFun_total hM (isRecCode_base hz (by decide) h4) (M.gpair a b) with ⟨v, hv⟩
  rcases starRecFun_evalStep hv with ⟨F, _, _, hs⟩
  refine ⟨v, hv, ?_⟩
  rcases hs with ⟨z', n', hz', hb⟩ | ⟨t', _, _, _, ht', hc', _, _⟩ |
    ⟨t', _, _, _, _, ht', hc', _, _, _⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
  · rw [zeroOrd_uniq hM hz' hz] at hb
    rcases hb with ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ |
      ⟨_, _, a', b', one', hab', hone', hcase⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩
    all_goals try (exfalso; exact natOrd_ne_of_ne hM (by decide) h4 hn' (gpair_inj hM hc').2)
    have ⟨ha, hb'⟩ := gpair_inj hM hab'
    have hone := natOrd_uniq hM h1 hone'
    subst ha; subst hb'; subst hone
    have h01 : OrdLt M z one := natOrd_lt_of_lt hM (m := 0) (by decide) hz h1
    rcases hcase with ⟨hlt, hvone⟩ | ⟨hnlt, hvz⟩
    · rw [hvone]; exact ⟨fun _ => hlt, fun _ => h01⟩
    · rw [hvz]; exact ⟨fun h => False.elim (ordLt_irrefl hM z h), fun h => False.elim (hnlt h)⟩
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1

private lemma starRecFun_eq {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z one five a b : M.Ord} (hz : IsZeroOrd M z) (h1 : IsNatOrd M 1 one) (h5 : IsNatOrd M 5 five) :
    ∃ v : M.Ord, StarRecFun M (M.gpair z five) (M.gpair a b) v ∧
      (OrdLt M z v ↔ a = b) := by
  rcases starRecFun_total hM (isRecCode_base hz (by decide) h5) (M.gpair a b) with ⟨v, hv⟩
  rcases starRecFun_evalStep hv with ⟨F, _, _, hs⟩
  refine ⟨v, hv, ?_⟩
  rcases hs with ⟨z', n', hz', hb⟩ | ⟨t', _, _, _, ht', hc', _, _⟩ |
    ⟨t', _, _, _, _, ht', hc', _, _, _⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
  · rw [zeroOrd_uniq hM hz' hz] at hb
    rcases hb with ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ |
      ⟨hn', hc', _⟩ | ⟨_, _, a', b', one', hab', hone', hcase⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩
    all_goals try (exfalso; exact natOrd_ne_of_ne hM (by decide) h5 hn' (gpair_inj hM hc').2)
    have ⟨ha, hb'⟩ := gpair_inj hM hab'
    have hone := natOrd_uniq hM h1 hone'
    subst ha; subst hb'; subst hone
    have h01 : OrdLt M z one := natOrd_lt_of_lt hM (m := 0) (by decide) hz h1
    rcases hcase with ⟨heq, hvone⟩ | ⟨hne, hvz⟩
    · rw [hvone]; exact ⟨fun _ => heq, fun _ => h01⟩
    · rw [hvz]; exact ⟨fun h => False.elim (ordLt_irrefl hM z h), fun h => False.elim (hne h)⟩
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1

private lemma starRecFun_not {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {z one six x : M.Ord} (hz : IsZeroOrd M z) (h1 : IsNatOrd M 1 one) (h6 : IsNatOrd M 6 six) :
    ∃ v : M.Ord, StarRecFun M (M.gpair z six) x v ∧
      (OrdLt M z v ↔ ¬ OrdLt M z x) := by
  rcases starRecFun_total hM (isRecCode_base hz (by decide) h6) x with ⟨v, hv⟩
  rcases starRecFun_evalStep hv with ⟨F, _, _, hs⟩
  refine ⟨v, hv, ?_⟩
  rcases hs with ⟨z', n', hz', hb⟩ | ⟨t', _, _, _, ht', hc', _, _⟩ |
    ⟨t', _, _, _, _, ht', hc', _, _, _⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
  · rw [zeroOrd_uniq hM hz' hz] at hb
    rcases hb with ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ |
      ⟨hn', hc', _⟩ | ⟨hn', hc', _⟩ | ⟨_, _, one', hone', hcase⟩ | ⟨hn', hc', _⟩
    all_goals try (exfalso; exact natOrd_ne_of_ne hM (by decide) h6 hn' (gpair_inj hM hc').2)
    have hone := natOrd_uniq hM h1 hone'
    subst hone
    have h01 : OrdLt M z one := natOrd_lt_of_lt hM (m := 0) (by decide) hz h1
    rcases hcase with ⟨hxz, hvone⟩ | ⟨hne, hvz⟩
    · rw [hxz, hvone]; exact ⟨fun _ => ordLt_irrefl hM z, fun _ => h01⟩
    · rw [hvz]
      have hzx : OrdLt M z x := by
        rcases zeroOrd_le hM hz x with h | h
        · exact h
        · exact False.elim (hne h.symm)
      exact ⟨fun h => False.elim (ordLt_irrefl hM z h), fun hn => False.elim (hn hzx)⟩
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1
  · exfalso; exact natOrd_ne_of_ne hM (m := 0) (by decide) hz ht' (gpair_inj hM hc').1

private lemma starRecFun_comp {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {one g h x y v : M.Ord} (h1 : IsNatOrd M 1 one) (hg : IsRecCode M g) (hh : IsRecCode M h)
    (hy : StarRecFun M h x y) (hv : StarRecFun M g y v) :
    StarRecFun M (M.gpair one (M.gpair g h)) x v := by
  have hc : IsRecCode M (M.gpair one (M.gpair g h)) := isRecCode_compound (Or.inl h1) hg hh
  rcases starRecFun_total hM hc x with ⟨v', hv'⟩
  rcases starRecFun_evalStep hv' with ⟨F, hF, _, hs⟩
  have heq : v' = v := by
    rcases hs with ⟨z', _, hz', hb⟩ | ⟨_, g', h'', y', _, hc', hm1, hm2⟩ |
      ⟨t', _, _, _, _, ht', hc', _, _, _⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
    · exfalso; rcases hb with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ |
        ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;>
        exact natOrd_ne_of_ne hM (m := 0) (by decide) hz' h1 (gpair_inj hM hc'.symm).1
    · have ⟨_, hgh⟩ := gpair_inj hM hc'
      have ⟨hg', hh'⟩ := gpair_inj hM hgh
      subst hg'; subst hh'
      have hy' : y' = y := starRecFun_uniq hM ⟨F, hF, hm1⟩ hy
      subst hy'
      exact starRecFun_uniq hM ⟨F, hF, hm2⟩ hv
    · exfalso; exact natOrd_ne_of_ne hM (by decide) h1 ht' (gpair_inj hM hc').1
    · exfalso; exact natOrd_ne_of_ne hM (by decide) h1 ht' (gpair_inj hM hc').1
  exact heq ▸ hv'

private lemma starRecFun_pair {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {two g h x v₁ v₂ : M.Ord} (h2 : IsNatOrd M 2 two) (hg : IsRecCode M g) (hh : IsRecCode M h)
    (hv₁ : StarRecFun M g x v₁) (hv₂ : StarRecFun M h x v₂) :
    StarRecFun M (M.gpair two (M.gpair g h)) x (M.gpair v₁ v₂) := by
  have hc : IsRecCode M (M.gpair two (M.gpair g h)) := isRecCode_compound (Or.inr (Or.inl h2)) hg hh
  rcases starRecFun_total hM hc x with ⟨v', hv'⟩
  rcases starRecFun_evalStep hv' with ⟨F, hF, _, hs⟩
  have heq : v' = M.gpair v₁ v₂ := by
    rcases hs with ⟨z', _, hz', hb⟩ | ⟨t', _, _, _, ht', hc', _, _⟩ |
      ⟨_, g', h'', u₁, u₂, _, hc', hm1, hm2, hv'eq⟩ | ⟨t', _, _, _, _, _, ht', _, hc', _, _, _⟩
    · exfalso; rcases hb with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ |
        ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;>
        exact natOrd_ne_of_ne hM (m := 0) (by decide) hz' h2 (gpair_inj hM hc'.symm).1
    · exfalso; exact natOrd_ne_of_ne hM (by decide) h2 ht' (gpair_inj hM hc').1
    · have ⟨_, hgh⟩ := gpair_inj hM hc'
      have ⟨hg', hh'⟩ := gpair_inj hM hgh
      subst hg'; subst hh'
      have hu1 : u₁ = v₁ := starRecFun_uniq hM ⟨F, hF, hm1⟩ hv₁
      have hu2 : u₂ = v₂ := starRecFun_uniq hM ⟨F, hF, hm2⟩ hv₂
      rw [hv'eq, hu1, hu2]
    · exfalso; exact natOrd_ne_of_ne hM (by decide) h2 ht' (gpair_inj hM hc').1
  exact heq ▸ hv'

/-- Given a `*`-recursive set `X`, build a code `c_notX` and parameter `γ'` such that
`FUN(c_notX, G(η, γ')) > 0 ↔ ¬ M.mem η X` for every ordinal `η`. -/
private lemma exists_notMem_code {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M)
    {X : M.Cls} (hX : IsStarRecSet M X) :
    ∃ (c γ' z : M.Ord), IsRecCode M c ∧ IsZeroOrd M z ∧
      ∀ η : M.Ord, ∃ v : M.Ord, StarRecFun M c (M.gpair η γ') v ∧
        (OrdLt M z v ↔ ¬ M.mem η X) := by
  rcases hX with ⟨α, c₀, γ, z, hc₀, hz, hspec⟩
  rcases exists_natOrd hM 1 with ⟨n1, hn1⟩
  rcases exists_natOrd hM 2 with ⟨n2, hn2⟩
  rcases exists_natOrd hM 3 with ⟨n3, hn3⟩
  rcases exists_natOrd hM 4 with ⟨n4, hn4⟩
  rcases exists_natOrd hM 6 with ⟨n6, hn6⟩
  let cFst := M.gpair z n1
  let cSnd := M.gpair z n2
  let cOr  := M.gpair z n3
  let cLt  := M.gpair z n4
  let cNot := M.gpair z n6
  have hcFst : IsRecCode M cFst := isRecCode_base hz (by decide) hn1
  have hcSnd : IsRecCode M cSnd := isRecCode_base hz (by decide) hn2
  have hcOr  : IsRecCode M cOr  := isRecCode_base hz (by decide) hn3
  have hcLt  : IsRecCode M cLt  := isRecCode_base hz (by decide) hn4
  have hcNot : IsRecCode M cNot := isRecCode_base hz (by decide) hn6
  let comp (g h : M.Ord) : M.Ord := M.gpair n1 (M.gpair g h)
  let pairF (g h : M.Ord) : M.Ord := M.gpair n2 (M.gpair g h)
  let p1 := pairF cFst (comp cFst cSnd)
  let notInBound := comp cNot (comp cLt p1)
  let p2 := pairF cFst (comp cSnd cSnd)
  let notInPred := comp cNot (comp c₀ p2)
  let cRes := comp cOr (pairF notInBound notInPred)
  have hp1 : IsRecCode M p1 :=
    isRecCode_compound (Or.inr (Or.inl hn2)) hcFst (isRecCode_compound (Or.inl hn1) hcFst hcSnd)
  have hnb : IsRecCode M notInBound :=
    isRecCode_compound (Or.inl hn1) hcNot (isRecCode_compound (Or.inl hn1) hcLt hp1)
  have hp2 : IsRecCode M p2 :=
    isRecCode_compound (Or.inr (Or.inl hn2)) hcFst (isRecCode_compound (Or.inl hn1) hcSnd hcSnd)
  have hnp : IsRecCode M notInPred :=
    isRecCode_compound (Or.inl hn1) hcNot (isRecCode_compound (Or.inl hn1) hc₀ hp2)
  have hcRes : IsRecCode M cRes :=
    isRecCode_compound (Or.inl hn1) hcOr (isRecCode_compound (Or.inr (Or.inl hn2)) hnb hnp)
  refine ⟨cRes, M.gpair α γ, z, hcRes, hz, fun η => ?_⟩
  let x := M.gpair η (M.gpair α γ)
  have h_fst : StarRecFun M cFst x η := starRecFun_fst hM hz hn1
  have h_snd : StarRecFun M cSnd x (M.gpair α γ) := starRecFun_snd hM hz hn2
  have h_α : StarRecFun M (comp cFst cSnd) x α :=
    starRecFun_comp hM hn1 hcFst hcSnd h_snd (starRecFun_fst hM hz hn1)
  have h_γ : StarRecFun M (comp cSnd cSnd) x γ :=
    starRecFun_comp hM hn1 hcSnd hcSnd h_snd (starRecFun_snd hM hz hn2)
  have h_p1 : StarRecFun M p1 x (M.gpair η α) :=
    starRecFun_pair hM hn2 hcFst (isRecCode_compound (Or.inl hn1) hcFst hcSnd) h_fst h_α
  have h_p2 : StarRecFun M p2 x (M.gpair η γ) :=
    starRecFun_pair hM hn2 hcFst (isRecCode_compound (Or.inl hn1) hcSnd hcSnd) h_fst h_γ
  rcases starRecFun_lt hM hz hn1 hn4 (a := η) (b := α) with ⟨vlt, hvlt, hvlt_iff⟩
  have h_inB : StarRecFun M (comp cLt p1) x vlt := starRecFun_comp hM hn1 hcLt hp1 h_p1 hvlt
  rcases starRecFun_not hM hz hn1 hn6 (x := vlt) with ⟨vnb, hvnb, hvnb_iff⟩
  have h_nb : StarRecFun M notInBound x vnb :=
    starRecFun_comp hM hn1 hcNot (isRecCode_compound (Or.inl hn1) hcLt hp1) h_inB hvnb
  rcases starRecFun_total hM hc₀ (M.gpair η γ) with ⟨vc, hvc⟩
  have h_c0 : StarRecFun M (comp c₀ p2) x vc := starRecFun_comp hM hn1 hc₀ hp2 h_p2 hvc
  rcases starRecFun_not hM hz hn1 hn6 (x := vc) with ⟨vnp, hvnp, hvnp_iff⟩
  have h_np : StarRecFun M notInPred x vnp :=
    starRecFun_comp hM hn1 hcNot (isRecCode_compound (Or.inl hn1) hc₀ hp2) h_c0 hvnp
  have h_pr : StarRecFun M (pairF notInBound notInPred) x (M.gpair vnb vnp) :=
    starRecFun_pair hM hn2 hnb hnp h_nb h_np
  rcases starRecFun_or hM hz hn1 hn3 (a := vnb) (b := vnp) with ⟨vres, hvres, hvres_iff⟩
  have h_res : StarRecFun M cRes x vres :=
    starRecFun_comp hM hn1 hcOr (isRecCode_compound (Or.inr (Or.inl hn2)) hnb hnp) h_pr hvres
  refine ⟨vres, h_res, ?_⟩
  rw [hvres_iff, hvnb_iff, hvlt_iff, hvnp_iff, hspec η]
  constructor
  · rintro (hnlt | hnv) ⟨hlt, v', hv', hzv'⟩
    · exact hnlt hlt
    · rw [starRecFun_uniq hM hv' hvc] at hzv'
      exact hnv hzv'
  · intro hnot
    exact Classical.byCases
      (fun hlt : OrdLt M η α => Or.inr (fun hzv => hnot ⟨hlt, vc, hvc, hzv⟩))
      (fun hnlt => Or.inl hnlt)

private lemma starRecSet_closure {M : OrdClassStruct} (hM : SatisfiesOrdClassTheory M) :
    (∀ X : M.Cls, IsStarRecSet M X → ∃ α : M.Ord, ∀ η : M.Ord, M.mem η X → OrdLt M η α) ∧
    (∃ E : M.Cls, (∀ η : M.Ord, ¬ M.mem η E) ∧ IsStarRecSet M E) ∧
    (∀ α : M.Ord, ∃ I : M.Cls, (∀ η : M.Ord, M.mem η I ↔ OrdLt M η α) ∧ IsStarRecSet M I) ∧
    (∀ α : M.Ord, ∃ S : M.Cls, IsSingleton M α S ∧ IsStarRecSet M S) ∧
    (∀ X : M.Cls, IsStarRecSet M X → ∀ α : M.Ord,
      ∃ C : M.Cls, (∀ η : M.Ord, M.mem η C ↔ OrdLt M η α ∧ ¬ M.mem η X) ∧ IsStarRecSet M C) ∧
    (∀ X Y : M.Cls, IsStarRecSet M X → IsStarRecSet M Y →
      (∃ U : M.Cls, (∀ η : M.Ord, M.mem η U ↔ M.mem η X ∨ M.mem η Y) ∧ IsStarRecSet M U) ∧
      (∃ I : M.Cls, (∀ η : M.Ord, M.mem η I ↔ M.mem η X ∧ M.mem η Y) ∧ IsStarRecSet M I)) := by
  rcases exists_zeroOrd hM with ⟨z, hz⟩
  rcases exists_natOrd hM 1 with ⟨n1, hn1⟩
  rcases exists_natOrd hM 2 with ⟨n2, hn2⟩
  rcases exists_natOrd hM 3 with ⟨n3, hn3⟩
  rcases exists_natOrd hM 5 with ⟨n5, hn5⟩
  rcases exists_natOrd hM 6 with ⟨n6, hn6⟩
  rcases (exists_ord_cls hM).2 with ⟨C0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Boundedness
    rintro X ⟨α, _, _, _, _, _, hspec⟩
    exact ⟨α, fun η h => ((hspec η).mp h).1⟩
  · -- Empty set
    rcases hM.2.1 .bot (env1 z) (env1 C0) with ⟨E, hE⟩
    have hE0 : ∀ η, ¬ M.mem η E := fun η h => (hE η).mp h
    refine ⟨E, hE0, z, M.gpair z z, z, z, isRecCode_base (k := 0) hz (by decide) hz, hz, fun η => ?_⟩
    exact ⟨fun h => False.elim (hE0 η h), fun h => False.elim (hz η h.1)⟩
  · -- Initial segment `{η | η < α}`
    intro α
    rcases hM.2.1 (ordLtForm 0 1) (env1 α) (env1 C0) with ⟨I, hI⟩
    have hIspec : ∀ η, M.mem η I ↔ OrdLt M η α := fun η => by
      simpa [bsSat_ordLtForm, extendEnv, env1] using hI η
    let cNot := M.gpair z n6
    let cSnd := M.gpair z n2
    let cConst1 := M.gpair n1 (M.gpair cNot cSnd)
    have hc1 : IsRecCode M cConst1 :=
      isRecCode_compound (Or.inl hn1) (isRecCode_base hz (by decide) hn6) (isRecCode_base hz (by decide) hn2)
    refine ⟨I, hIspec, α, cConst1, z, z, hc1, hz, fun η => ?_⟩
    rw [hIspec η]
    constructor
    · intro hlt
      have hsnd : StarRecFun M cSnd (M.gpair η z) z := starRecFun_snd hM hz hn2
      rcases starRecFun_not hM hz hn1 hn6 (x := z) with ⟨v, hv, hv_iff⟩
      have hcomp : StarRecFun M cConst1 (M.gpair η z) v :=
        starRecFun_comp hM hn1 (isRecCode_base hz (by decide) hn6) (isRecCode_base hz (by decide) hn2) hsnd hv
      exact ⟨hlt, v, hcomp, hv_iff.mpr (ordLt_irrefl hM z)⟩
    · exact fun h => h.1
  · -- Singleton `{α}`
    intro α
    rcases exists_singleton hM α with ⟨S, hS⟩
    rcases exists_succOrd hM α with ⟨sα, hsα⟩
    let cEq := M.gpair z n5
    have hcEq : IsRecCode M cEq := isRecCode_base hz (by decide) hn5
    refine ⟨S, hS, sα, cEq, α, z, hcEq, hz, fun η => ?_⟩
    rw [hS η]
    constructor
    · rintro rfl
      rcases starRecFun_eq hM hz hn1 hn5 (a := η) (b := η) with ⟨v, hv, hv_iff⟩
      exact ⟨hsα.1, v, hv, hv_iff.mpr rfl⟩
    · rintro ⟨_, v, hv, hzv⟩
      rcases starRecFun_eq hM hz hn1 hn5 (a := η) (b := α) with ⟨v', hv', hv'_iff⟩
      rw [starRecFun_uniq hM hv hv'] at hzv
      exact hv'_iff.mp hzv
  · -- Bounded complement `{η < α | η ∉ X}`
    intro X hX α
    rcases exists_notMem_code hM hX with ⟨c, γ', z', hc, hz', hcode⟩
    rcases hM.2.1 (bAnd (ordLtForm 0 1) (bNot (.mem 0 0))) (env1 α) (env1 X) with ⟨C, hC⟩
    have hCspec : ∀ η, M.mem η C ↔ OrdLt M η α ∧ ¬ M.mem η X := fun η => by
      simpa [bsSat_bAnd, bsSat_ordLtForm, bsSat_bNot, BSSat, extendEnv, env1] using hC η
    refine ⟨C, hCspec, α, c, γ', z', hc, hz', fun η => ?_⟩
    rw [hCspec η]
    rcases hcode η with ⟨v, hv, hv_iff⟩
    constructor
    · rintro ⟨hlt, hnmem⟩
      exact ⟨hlt, v, hv, hv_iff.mpr hnmem⟩
    · rintro ⟨hlt, v', hv', hzv'⟩
      rw [starRecFun_uniq hM hv' hv] at hzv'
      exact ⟨hlt, hv_iff.mp hzv'⟩
  · -- Union and Intersection of two `*`-recursive sets
    intro X Y hX hY
    rcases hX with ⟨α₁, c₁, γ₁, z₁, hc₁, hz₁, hXspec⟩
    rcases hY with ⟨α₂, c₂, γ₂, z₂, hc₂, hz₂, hYspec⟩
    have hX' : IsStarRecSet M X := ⟨α₁, c₁, γ₁, z₁, hc₁, hz₁, hXspec⟩
    have hY' : IsStarRecSet M Y := ⟨α₂, c₂, γ₂, z₂, hc₂, hz₂, hYspec⟩
    rcases exists_notMem_code hM hX' with ⟨cnX, γX, zX, hcnX, hzX, hXnot⟩
    rcases exists_notMem_code hM hY' with ⟨cnY, γY, zY, hcnY, hzY, hYnot⟩
    have hzX_eq : zX = z := zeroOrd_uniq hM hzX hz
    have hzY_eq : zY = z := zeroOrd_uniq hM hzY hz
    rw [hzX_eq] at hXnot
    rw [hzY_eq] at hYnot
    have hmax : ∃ α : M.Ord, OrdLe M α₁ α ∧ OrdLe M α₂ α := by
      rcases ordLt_trichotomy hM α₁ α₂ with h | rfl | h
      · exact ⟨α₂, Or.inl h, ordLe_refl α₂⟩
      · exact ⟨α₁, ordLe_refl α₁, ordLe_refl α₁⟩
      · exact ⟨α₁, ordLe_refl α₁, Or.inl h⟩
    rcases hmax with ⟨α, hα₁, hα₂⟩
    let cFst := M.gpair z n1
    let cSnd := M.gpair z n2
    let cOr  := M.gpair z n3
    let cNot := M.gpair z n6
    have hcFst : IsRecCode M cFst := isRecCode_base hz (by decide) hn1
    have hcSnd : IsRecCode M cSnd := isRecCode_base hz (by decide) hn2
    have hcOr  : IsRecCode M cOr  := isRecCode_base hz (by decide) hn3
    have hcNot : IsRecCode M cNot := isRecCode_base hz (by decide) hn6
    let comp (g h : M.Ord) : M.Ord := M.gpair n1 (M.gpair g h)
    let pairF (g h : M.Ord) : M.Ord := M.gpair n2 (M.gpair g h)
    let pX := pairF cFst (comp cFst cSnd)
    let pY := pairF cFst (comp cSnd cSnd)
    let notX := comp cnX pX
    let notY := comp cnY pY
    let inX  := comp cNot notX
    let inY  := comp cNot notY
    let cUnion := comp cOr (pairF inX inY)
    let cInter := comp cNot (comp cOr (pairF notX notY))
    have hpX : IsRecCode M pX :=
      isRecCode_compound (Or.inr (Or.inl hn2)) hcFst (isRecCode_compound (Or.inl hn1) hcFst hcSnd)
    have hpY : IsRecCode M pY :=
      isRecCode_compound (Or.inr (Or.inl hn2)) hcFst (isRecCode_compound (Or.inl hn1) hcSnd hcSnd)
    have hnotX : IsRecCode M notX := isRecCode_compound (Or.inl hn1) hcnX hpX
    have hnotY : IsRecCode M notY := isRecCode_compound (Or.inl hn1) hcnY hpY
    have hinX  : IsRecCode M inX  := isRecCode_compound (Or.inl hn1) hcNot hnotX
    have hinY  : IsRecCode M inY  := isRecCode_compound (Or.inl hn1) hcNot hnotY
    have hcU   : IsRecCode M cUnion :=
      isRecCode_compound (Or.inl hn1) hcOr (isRecCode_compound (Or.inr (Or.inl hn2)) hinX hinY)
    have hcI   : IsRecCode M cInter :=
      isRecCode_compound (Or.inl hn1) hcNot
        (isRecCode_compound (Or.inl hn1) hcOr (isRecCode_compound (Or.inr (Or.inl hn2)) hnotX hnotY))
    have eval_both : ∀ η : M.Ord,
        ∃ vnX vnY : M.Ord,
          StarRecFun M notX (M.gpair η (M.gpair γX γY)) vnX ∧ (OrdLt M z vnX ↔ ¬ M.mem η X) ∧
          StarRecFun M notY (M.gpair η (M.gpair γX γY)) vnY ∧ (OrdLt M z vnY ↔ ¬ M.mem η Y) := by
      intro η
      let x := M.gpair η (M.gpair γX γY)
      have hfst : StarRecFun M cFst x η := starRecFun_fst hM hz hn1
      have hsnd : StarRecFun M cSnd x (M.gpair γX γY) := starRecFun_snd hM hz hn2
      have hγX : StarRecFun M (comp cFst cSnd) x γX :=
        starRecFun_comp hM hn1 hcFst hcSnd hsnd (starRecFun_fst hM hz hn1)
      have hγY : StarRecFun M (comp cSnd cSnd) x γY :=
        starRecFun_comp hM hn1 hcSnd hcSnd hsnd (starRecFun_snd hM hz hn2)
      have hpX_ev : StarRecFun M pX x (M.gpair η γX) :=
        starRecFun_pair hM hn2 hcFst (isRecCode_compound (Or.inl hn1) hcFst hcSnd) hfst hγX
      have hpY_ev : StarRecFun M pY x (M.gpair η γY) :=
        starRecFun_pair hM hn2 hcFst (isRecCode_compound (Or.inl hn1) hcSnd hcSnd) hfst hγY
      rcases hXnot η with ⟨vnX, hvnX, hvnX_iff⟩
      rcases hYnot η with ⟨vnY, hvnY, hvnY_iff⟩
      exact ⟨vnX, vnY,
        starRecFun_comp hM hn1 hcnX hpX hpX_ev hvnX, hvnX_iff,
        starRecFun_comp hM hn1 hcnY hpY hpY_ev hvnY, hvnY_iff⟩
    constructor
    · -- Union
      rcases hM.2.1 (bOr (.mem 0 0) (.mem 0 1)) (env1 z) (env2 X Y) with ⟨U, hU⟩
      have hUspec : ∀ η, M.mem η U ↔ M.mem η X ∨ M.mem η Y := fun η => by
        simpa [bsSat_bOr, BSSat, extendEnv, env2, env1] using hU η
      refine ⟨U, hUspec, α, cUnion, M.gpair γX γY, z, hcU, hz, fun η => ?_⟩
      rw [hUspec η]
      rcases eval_both η with ⟨vnX, vnY, hvnX, hvnX_iff, hvnY, hvnY_iff⟩
      rcases starRecFun_not hM hz hn1 hn6 (x := vnX) with ⟨viX, hviX, hviX_iff⟩
      rcases starRecFun_not hM hz hn1 hn6 (x := vnY) with ⟨viY, hviY, hviY_iff⟩
      have h_inX : StarRecFun M inX (M.gpair η (M.gpair γX γY)) viX :=
        starRecFun_comp hM hn1 hcNot hnotX hvnX hviX
      have h_inY : StarRecFun M inY (M.gpair η (M.gpair γX γY)) viY :=
        starRecFun_comp hM hn1 hcNot hnotY hvnY hviY
      have h_pr : StarRecFun M (pairF inX inY) (M.gpair η (M.gpair γX γY)) (M.gpair viX viY) :=
        starRecFun_pair hM hn2 hinX hinY h_inX h_inY
      rcases starRecFun_or hM hz hn1 hn3 (a := viX) (b := viY) with ⟨vu, hvu, hvu_iff⟩
      have h_u : StarRecFun M cUnion (M.gpair η (M.gpair γX γY)) vu :=
        starRecFun_comp hM hn1 hcOr (isRecCode_compound (Or.inr (Or.inl hn2)) hinX hinY) h_pr hvu
      have hvu_pos : OrdLt M z vu ↔ M.mem η X ∨ M.mem η Y := by
        rw [hvu_iff, hviX_iff, hviY_iff, hvnX_iff, hvnY_iff]
        exact ⟨fun h => h.elim (fun h1 => Or.inl (Classical.byContradiction h1))
                               (fun h2 => Or.inr (Classical.byContradiction h2)),
               fun h => h.elim (fun h1 => Or.inl (fun hn => hn h1))
                               (fun h2 => Or.inr (fun hn => hn h2))⟩
      constructor
      · intro hor
        have hlt : OrdLt M η α := hor.elim
          (fun hx => ordLt_of_lt_of_le hM ((hXspec η).mp hx).1 hα₁)
          (fun hy => ordLt_of_lt_of_le hM ((hYspec η).mp hy).1 hα₂)
        exact ⟨hlt, vu, h_u, hvu_pos.mpr hor⟩
      · rintro ⟨_, v', hv', hzv'⟩
        rw [starRecFun_uniq hM hv' h_u] at hzv'
        exact hvu_pos.mp hzv'
    · -- Intersection
      rcases hM.2.1 (bAnd (.mem 0 0) (.mem 0 1)) (env1 z) (env2 X Y) with ⟨I, hI⟩
      have hIspec : ∀ η, M.mem η I ↔ M.mem η X ∧ M.mem η Y := fun η => by
        simpa [bsSat_bAnd, BSSat, extendEnv, env2, env1] using hI η
      refine ⟨I, hIspec, α, cInter, M.gpair γX γY, z, hcI, hz, fun η => ?_⟩
      rw [hIspec η]
      rcases eval_both η with ⟨vnX, vnY, hvnX, hvnX_iff, hvnY, hvnY_iff⟩
      have h_pr : StarRecFun M (pairF notX notY) (M.gpair η (M.gpair γX γY)) (M.gpair vnX vnY) :=
        starRecFun_pair hM hn2 hnotX hnotY hvnX hvnY
      rcases starRecFun_or hM hz hn1 hn3 (a := vnX) (b := vnY) with ⟨vor, hvor, hvor_iff⟩
      have h_or : StarRecFun M (comp cOr (pairF notX notY)) (M.gpair η (M.gpair γX γY)) vor :=
        starRecFun_comp hM hn1 hcOr (isRecCode_compound (Or.inr (Or.inl hn2)) hnotX hnotY) h_pr hvor
      rcases starRecFun_not hM hz hn1 hn6 (x := vor) with ⟨vi, hvi, hvi_iff⟩
      have h_i : StarRecFun M cInter (M.gpair η (M.gpair γX γY)) vi :=
        starRecFun_comp hM hn1 hcNot
          (isRecCode_compound (Or.inl hn1) hcOr (isRecCode_compound (Or.inr (Or.inl hn2)) hnotX hnotY))
          h_or hvi
      have hvi_pos : OrdLt M z vi ↔ M.mem η X ∧ M.mem η Y := by
        rw [hvi_iff, hvor_iff, hvnX_iff, hvnY_iff]
        exact ⟨fun h => ⟨Classical.byContradiction (fun hn => h (Or.inl hn)),
                         Classical.byContradiction (fun hn => h (Or.inr hn))⟩,
               fun ⟨hx, hy⟩ hor => hor.elim (fun hn => hn hx) (fun hn => hn hy)⟩
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨ordLt_of_lt_of_le hM ((hXspec η).mp hx).1 hα₁, vi, h_i, hvi_pos.mpr ⟨hx, hy⟩⟩
      · rintro ⟨_, v', hv', hzv'⟩
        rw [starRecFun_uniq hM hv' h_i] at hzv'
        exact hvi_pos.mp hzv'

/-! ## Section 6: Concrete Gödel Shell Pairing on `Nat` and Final Assembly -/

private lemma exists_sq_bracket : ∀ n : Nat, ∃ m : Nat, m * m ≤ n ∧ n < (m + 1) * (m + 1)
  | 0 => ⟨0, by decide, by decide⟩
  | n + 1 => by
      rcases exists_sq_bracket n with ⟨m, hle, hlt⟩
      by_cases h : n + 1 < (m + 1) * (m + 1)
      · exact ⟨m, Nat.le_trans hle (Nat.le_succ n), h⟩
      · have heq : n + 1 = (m + 1) * (m + 1) := by omega
        refine ⟨m + 1, heq ▸ Nat.le_refl _, ?_⟩
        rw [heq]
        have h1 : (m + 1) * (m + 1) < (m + 2) * (m + 2) := by
          have : (m + 2) * (m + 2) = (m + 1) * (m + 1) + 2 * (m + 1) + 1 := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            omega
          omega
        exact h1

private lemma natGodelPair_surj (n : Nat) : ∃ a b : Nat, natGodelPair a b = n := by
  rcases exists_sq_bracket n with ⟨m, hle, hlt⟩
  have hsq : (m + 1) * (m + 1) = m * m + m + m + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  by_cases h : n - m * m < m
  · refine ⟨n - m * m, m, ?_⟩
    simp only [natGodelPair, h, ite_true]
    omega
  · refine ⟨m, n - m * m - m, ?_⟩
    have hnot : ¬ (m < n - m * m - m) := by omega
    simp only [natGodelPair, hnot, ite_false]
    omega

private lemma natGodelPair_bounds (a b : Nat) :
    max a b * max a b ≤ natGodelPair a b ∧
    natGodelPair a b < (max a b + 1) * (max a b + 1) := by
  unfold natGodelPair
  by_cases h : a < b
  · have hm : max a b = b := Nat.max_eq_right (Nat.le_of_lt h)
    rw [if_pos h, hm]
    have hsq : (b + 1) * (b + 1) = b * b + b + b + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  · have hm : max a b = a := Nat.max_eq_left (Nat.le_of_not_lt h)
    rw [if_neg h, hm]
    have hsq : (a + 1) * (a + 1) = a * a + a + a + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

private lemma natGodelPair_lt_iff (a b c d : Nat) :
    natGodelPair a b < natGodelPair c d ↔ natGodelPairLt a b c d := by
  have hb1 := natGodelPair_bounds a b
  have hb2 := natGodelPair_bounds c d
  have hsq_mono : ∀ x y : Nat, x < y → (x + 1) * (x + 1) ≤ y * y :=
    fun x y h => Nat.mul_le_mul h h
  constructor
  · intro hlt
    by_cases hm : max a b < max c d
    · exact Or.inl hm
    · by_cases hm2 : max c d < max a b
      · exfalso
        have hle := hsq_mono (max c d) (max a b) hm2
        omega
      · have hmeq : max a b = max c d := by omega
        right
        refine ⟨hmeq, ?_⟩
        unfold natGodelPair at hlt
        by_cases hab : a < b <;> by_cases hcd : c < d
        · rw [if_pos hab, if_pos hcd] at hlt
          have h1 : max a b = b := Nat.max_eq_right (Nat.le_of_lt hab)
          have h2 : max c d = d := Nat.max_eq_right (Nat.le_of_lt hcd)
          have hbd : b = d := by omega
          rw [hbd] at hlt
          exact Or.inl (by omega)
        · have h1 : max a b = b := Nat.max_eq_right (Nat.le_of_lt hab)
          have h2 : max c d = c := Nat.max_eq_left (Nat.le_of_not_lt hcd)
          exact Or.inl (by omega)
        · rw [if_neg hab, if_pos hcd] at hlt
          have h1 : max a b = a := Nat.max_eq_left (Nat.le_of_not_lt hab)
          have h2 : max c d = d := Nat.max_eq_right (Nat.le_of_lt hcd)
          have had : a = d := by omega
          rw [had] at hlt
          omega
        · rw [if_neg hab, if_neg hcd] at hlt
          have h1 : max a b = a := Nat.max_eq_left (Nat.le_of_not_lt hab)
          have h2 : max c d = c := Nat.max_eq_left (Nat.le_of_not_lt hcd)
          have hac : a = c := by omega
          rw [hac] at hlt
          exact Or.inr ⟨hac, by omega⟩
  · rintro (hm | ⟨hmeq, hlex⟩)
    · have hle := hsq_mono (max a b) (max c d) hm
      omega
    · unfold natGodelPair
      by_cases hab : a < b <;> by_cases hcd : c < d
      · rw [if_pos hab, if_pos hcd]
        have h1 : max a b = b := Nat.max_eq_right (Nat.le_of_lt hab)
        have h2 : max c d = d := Nat.max_eq_right (Nat.le_of_lt hcd)
        have hbd : b = d := by omega
        rw [hbd]
        rcases hlex with hac | ⟨rfl, hbd'⟩
        · omega
        · omega
      · rw [if_pos hab, if_neg hcd]
        have h1 : max a b = b := Nat.max_eq_right (Nat.le_of_lt hab)
        have h2 : max c d = c := Nat.max_eq_left (Nat.le_of_not_lt hcd)
        have hbc : b = c := by omega
        rw [hbc]
        omega
      · rw [if_neg hab, if_pos hcd]
        have h1 : max a b = a := Nat.max_eq_left (Nat.le_of_not_lt hab)
        have h2 : max c d = d := Nat.max_eq_right (Nat.le_of_lt hcd)
        rcases hlex with hac | ⟨rfl, _⟩ <;> omega
      · rw [if_neg hab, if_neg hcd]
        have h1 : max a b = a := Nat.max_eq_left (Nat.le_of_not_lt hab)
        have h2 : max c d = c := Nat.max_eq_left (Nat.le_of_not_lt hcd)
        have hac : a = c := by omega
        rw [hac]
        rcases hlex with hlt | ⟨_, hbd⟩ <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_457062.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Ordinal structure & strict sub-code inequalities
    intro M hM
    exact ⟨exists_zeroOrd hM, exists_succOrd hM, ord_le_gpair hM,
      fun _ _ _ hz hzt => ord_lt_gpair_pos hM hz hzt⟩
  · -- (2) Existence, uniqueness, and totality of the universal `*`-recursive evaluator class
    intro M hM
    exact exists_univ_evalGraph hM
  · -- (3) Uniform `BSForm`-definability of `*`-recursive sets across all models
    exact ⟨starRecSetForm, fun M _ ρ0 ρ1 X => bsSat_starRecSetForm M ρ0 ρ1 X⟩
  · -- (4) Boundedness & structural closure of `*`-recursive sets
    intro M hM
    exact starRecSet_closure hM
  · -- (5) Concrete non-degenerate Gödel pairing on `Nat`
    exact ⟨natGodelPair_surj, natGodelPair_lt_iff, rfl, rfl, rfl, rfl, rfl⟩
