import OMAStatements.S_mo_267254

open OMA.S_mo_267254

namespace OMA.P_mo_267254

/-! ### Part 1: Interval-character composition additivity -/

private theorem intervalChar_add (n i m j : Nat) (him : i ≤ m) (hmj : m ≤ j) (k : Fin n) :
    addChar (intervalChar n i m) (intervalChar n m j) k = intervalChar n i j k := by
  unfold addChar intervalChar
  rcases Decidable.em (i ≤ k.val ∧ k.val < m) with h1 | h1 <;>
  rcases Decidable.em (m ≤ k.val ∧ k.val < j) with h2 | h2 <;>
  rcases Decidable.em (i ≤ k.val ∧ k.val < j) with h3 | h3 <;>
  simp [h1, h2, h3] <;> omega

/-! ### Parts 2–4: Exact graded & global injectivity criteria and interval-character injectivity -/

private theorem hom_map_sub {n : Nat} {A M : Type} [CommRing A] [CommRing M]
    {gA : GradedRing n A} {gM : GradedRing n M}
    (Φ : GradedHom gA gM) (a b : A) :
    Φ.toFun (a - b) = Φ.toFun a - Φ.toFun b := by
  have h1 : Φ.toFun (a - b) + Φ.toFun b = Φ.toFun a := by
    rw [← Φ.map_add, sub_add_cancel]
  calc
    Φ.toFun (a - b) = Φ.toFun (a - b) + 0 := (add_zero _).symm
    _ = Φ.toFun (a - b) + (Φ.toFun b + -Φ.toFun b) := by rw [add_neg_cancel]
    _ = (Φ.toFun (a - b) + Φ.toFun b) + -Φ.toFun b := (add_assoc _ _ _).symm
    _ = Φ.toFun a + -Φ.toFun b := by rw [h1]
    _ = Φ.toFun a - Φ.toFun b := (sub_eq_add_neg _ _).symm

private theorem pieceInjective_iff {n : Nat} {A M : Type} [CommRing A] [CommRing M]
    (gA : GradedRing n A) (gM : GradedRing n M) (Φ : GradedHom gA gM) (χ : Fin n → Nat) :
    PieceInjective Φ χ ↔ ∀ a : A, gA.grade χ a → Φ.toFun a = 0 → quiverIdeal Φ a := by
  constructor
  · intro hinj a ha h0
    have hq : Quotient.mk (idealSetoid Φ) a = Quotient.mk (idealSetoid Φ) (0 : A) := by
      apply hinj
      · exact ⟨a, ha, rfl⟩
      · exact ⟨0, gA.zero_mem χ, rfl⟩
      · change Φ.toFun a = Φ.toFun 0
        rw [h0, Φ.map_zero]
    have hrel : idealRel Φ a 0 := Quotient.exact hq
    dsimp [idealRel] at hrel
    have hsub0 : a - 0 = a := by rw [← add_zero (a - 0)]; exact sub_add_cancel a 0
    rw [hsub0] at hrel
    exact hrel
  · intro hker q1 q2 hq1 hq2 heq
    rcases hq1 with ⟨a, ha, rfl⟩
    rcases hq2 with ⟨b, hb, rfl⟩
    have hfa : Φ.toFun a = Φ.toFun b := heq
    have hgrade : gA.grade χ (a - b) := by
      rw [sub_eq_add_neg]
      exact gA.add_mem χ ha (gA.neg_mem χ hb)
    have hzero : Φ.toFun (a - b) = 0 := by
      rw [hom_map_sub, hfa, sub_self]
    exact Quotient.sound (hker (a - b) hgrade hzero)

private theorem globalInjective_iff {n : Nat} {A M : Type} [CommRing A] [CommRing M]
    (gA : GradedRing n A) (gM : GradedRing n M) (Φ : GradedHom gA gM) :
    (∀ q1 q2 : QuiverQuot Φ, inducedMap Φ q1 = inducedMap Φ q2 → q1 = q2) ↔
      ∀ a : A, Φ.toFun a = 0 → quiverIdeal Φ a := by
  constructor
  · intro hinj a h0
    have hq : Quotient.mk (idealSetoid Φ) a = Quotient.mk (idealSetoid Φ) (0 : A) := by
      apply hinj
      change Φ.toFun a = Φ.toFun 0
      rw [h0, Φ.map_zero]
    have hrel : idealRel Φ a 0 := Quotient.exact hq
    dsimp [idealRel] at hrel
    have hsub0 : a - 0 = a := by rw [← add_zero (a - 0)]; exact sub_add_cancel a 0
    rw [hsub0] at hrel
    exact hrel
  · intro hker q1 q2
    refine Quotient.inductionOn₂ q1 q2 (fun a b heq => ?_)
    have hfa : Φ.toFun a = Φ.toFun b := heq
    have hzero : Φ.toFun (a - b) = 0 := by
      rw [hom_map_sub, hfa, sub_self]
    exact Quotient.sound (hker (a - b) hzero)

private theorem interval_piece_inj_bij {n : Nat} {A M : Type} [CommRing A] [CommRing M]
    (gA : GradedRing n A) (gM : GradedRing n M) (Φ : GradedHom gA gM)
    (i j : Nat) (hij : i < j) (hjn : j ≤ n) :
    PieceInjective Φ (intervalChar n i j) ∧
    ((∀ y : M, gM.grade (intervalChar n i j) y →
        ∃ a : A, gA.grade (intervalChar n i j) a ∧ Φ.toFun a = y) →
      ∀ y : M, gM.grade (intervalChar n i j) y →
        ∃ q : QuiverQuot Φ, quotGrade Φ (intervalChar n i j) q ∧
          inducedMap Φ q = y ∧
          ∀ q' : QuiverQuot Φ, quotGrade Φ (intervalChar n i j) q' →
            inducedMap Φ q' = y → q' = q) := by
  have hinj : PieceInjective Φ (intervalChar n i j) := by
    rw [pieceInjective_iff]
    intro a ha h0
    exact IdealGen.gen ⟨h0, i, j, hij, hjn, ha⟩
  refine ⟨hinj, ?_⟩
  intro hsurj y hy
  rcases hsurj y hy with ⟨a, ha, hfa⟩
  refine ⟨Quotient.mk (idealSetoid Φ) a, ⟨a, ha, rfl⟩, hfa, ?_⟩
  intro q' hq' hfq'
  exact hinj q' (Quotient.mk (idealSetoid Φ) a) hq' ⟨a, ha, rfl⟩ (hfq'.trans hfa.symm)

/-! ### Generic square-zero / cube-zero graded algebra `ℤ ⊕ L ⊕ Q` via symmetric bilinear `bil` -/

private structure ZMod where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Int → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  zero_smul : ∀ x, smul 0 x = zero
  one_smul : ∀ x, smul 1 x = x
  smul_zero : ∀ c, smul c zero = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)

private structure SymBilin (L Q : ZMod) where
  bil : L.Carrier → L.Carrier → Q.Carrier
  comm : ∀ x y, bil x y = bil y x
  zero_left : ∀ y, bil L.zero y = Q.zero
  add_left : ∀ x1 x2 y, bil (L.add x1 x2) y = Q.add (bil x1 y) (bil x2 y)
  smul_left : ∀ c x y, bil (L.smul c x) y = Q.smul c (bil x y)

private theorem SymBilin.zero_right {L Q : ZMod} (B : SymBilin L Q) (x : L.Carrier) :
    B.bil x L.zero = Q.zero := by
  rw [B.comm, B.zero_left]

private theorem SymBilin.add_right {L Q : ZMod} (B : SymBilin L Q) (x y1 y2 : L.Carrier) :
    B.bil x (L.add y1 y2) = Q.add (B.bil x y1) (B.bil x y2) := by
  rw [B.comm, B.add_left, B.comm y1 x, B.comm y2 x]

private theorem SymBilin.smul_right {L Q : ZMod} (B : SymBilin L Q) (c : Int) (x y : L.Carrier) :
    B.bil x (L.smul c y) = Q.smul c (B.bil x y) := by
  rw [B.comm, B.smul_left, B.comm]

private structure TruncAlg {L Q : ZMod} (_B : SymBilin L Q) where
  c : Int
  l : L.Carrier
  q : Q.Carrier

private theorem zmod_add_swap (M : ZMod) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private instance instZeroTruncAlg {L Q : ZMod} (B : SymBilin L Q) : Zero (TruncAlg B) :=
  ⟨⟨0, L.zero, Q.zero⟩⟩

private instance instOneTruncAlg {L Q : ZMod} (B : SymBilin L Q) : One (TruncAlg B) :=
  ⟨⟨1, L.zero, Q.zero⟩⟩

private instance instAddTruncAlg {L Q : ZMod} (B : SymBilin L Q) : Add (TruncAlg B) :=
  ⟨fun a b => ⟨a.c + b.c, L.add a.l b.l, Q.add a.q b.q⟩⟩

private instance instNegTruncAlg {L Q : ZMod} (B : SymBilin L Q) : Neg (TruncAlg B) :=
  ⟨fun a => ⟨-a.c, L.neg a.l, Q.neg a.q⟩⟩

private instance instMulTruncAlg {L Q : ZMod} (B : SymBilin L Q) : Mul (TruncAlg B) :=
  ⟨fun a b =>
    ⟨a.c * b.c,
     L.add (L.smul a.c b.l) (L.smul b.c a.l),
     Q.add (Q.add (Q.smul a.c b.q) (Q.smul b.c a.q)) (B.bil a.l b.l)⟩⟩

private instance instCommRingTruncAlg {L Q : ZMod} (B : SymBilin L Q) : CommRing (TruncAlg B) where
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    · exact Int.add_assoc _ _ _
    · exact L.add_assoc _ _ _
    · exact Q.add_assoc _ _ _
  zero_add := fun a => by
    cases a
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    · exact Int.zero_add _
    · exact L.zero_add _
    · exact Q.zero_add _
  add_zero := fun a => by
    cases a
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    · exact Int.add_zero _
    · exact L.add_zero _
    · exact Q.add_zero _
  add_comm := fun a b => by
    cases a; cases b
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    · exact Int.add_comm _ _
    · exact L.add_comm _ _
    · exact Q.add_comm _ _
  neg_add_cancel := fun a => by
    cases a
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    · exact Int.add_left_neg _
    · exact L.neg_add_cancel _
    · exact Q.neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  one_mul := fun a => by
    cases a with
    | mk ca la qa =>
    change TruncAlg.mk (1 * ca) (L.add (L.smul 1 la) (L.smul ca L.zero))
      (Q.add (Q.add (Q.smul 1 qa) (Q.smul ca Q.zero)) (B.bil L.zero la)) = TruncAlg.mk ca la qa
    congr 1
    · exact Int.one_mul _
    · rw [L.one_smul, L.smul_zero, L.add_zero]
    · rw [Q.one_smul, Q.smul_zero, Q.add_zero, B.zero_left, Q.add_zero]
  mul_one := fun a => by
    cases a with
    | mk ca la qa =>
    change TruncAlg.mk (ca * 1) (L.add (L.smul ca L.zero) (L.smul 1 la))
      (Q.add (Q.add (Q.smul ca Q.zero) (Q.smul 1 qa)) (B.bil la L.zero)) = TruncAlg.mk ca la qa
    congr 1
    · exact Int.mul_one _
    · rw [L.smul_zero, L.one_smul, L.zero_add]
    · rw [Q.smul_zero, Q.one_smul, Q.zero_add, B.zero_right, Q.add_zero]
  zero_mul := fun a => by
    cases a with
    | mk ca la qa =>
    change TruncAlg.mk (0 * ca) (L.add (L.smul 0 la) (L.smul ca L.zero))
      (Q.add (Q.add (Q.smul 0 qa) (Q.smul ca Q.zero)) (B.bil L.zero la)) = TruncAlg.mk 0 L.zero Q.zero
    congr 1
    · exact Int.zero_mul _
    · rw [L.zero_smul, L.smul_zero, L.add_zero]
    · rw [Q.zero_smul, Q.smul_zero, Q.add_zero, B.zero_left, Q.add_zero]
  mul_zero := fun a => by
    cases a with
    | mk ca la qa =>
    change TruncAlg.mk (ca * 0) (L.add (L.smul ca L.zero) (L.smul 0 la))
      (Q.add (Q.add (Q.smul ca Q.zero) (Q.smul 0 qa)) (B.bil la L.zero)) = TruncAlg.mk 0 L.zero Q.zero
    congr 1
    · exact Int.mul_zero _
    · rw [L.smul_zero, L.zero_smul, L.add_zero]
    · rw [Q.smul_zero, Q.zero_smul, Q.add_zero, B.zero_right, Q.add_zero]
  mul_comm := fun a b => by
    cases a; cases b
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    · exact Int.mul_comm _ _
    · exact L.add_comm _ _
    · rw [Q.add_comm (Q.smul _ _), B.comm]
  left_distrib := fun a b c => by
    cases a with
    | mk ca la qa =>
    cases b with
    | mk cb lb qb =>
    cases c with
    | mk cc lc qc =>
    change TruncAlg.mk (ca * (cb + cc))
        (L.add (L.smul ca (L.add lb lc)) (L.smul (cb + cc) la))
        (Q.add (Q.add (Q.smul ca (Q.add qb qc)) (Q.smul (cb + cc) qa)) (B.bil la (L.add lb lc))) =
      TruncAlg.mk (ca * cb + ca * cc)
        (L.add (L.add (L.smul ca lb) (L.smul cb la)) (L.add (L.smul ca lc) (L.smul cc la)))
        (Q.add (Q.add (Q.add (Q.smul ca qb) (Q.smul cb qa)) (B.bil la lb))
               (Q.add (Q.add (Q.smul ca qc) (Q.smul cc qa)) (B.bil la lc)))
    congr 1
    · exact Int.mul_add _ _ _
    · rw [L.smul_add, L.add_smul, zmod_add_swap]
    · rw [Q.smul_add, Q.add_smul, B.add_right, zmod_add_swap Q (Q.smul ca qb), zmod_add_swap]
  right_distrib := fun a b c => by
    cases a with
    | mk ca la qa =>
    cases b with
    | mk cb lb qb =>
    cases c with
    | mk cc lc qc =>
    change TruncAlg.mk ((ca + cb) * cc)
        (L.add (L.smul (ca + cb) lc) (L.smul cc (L.add la lb)))
        (Q.add (Q.add (Q.smul (ca + cb) qc) (Q.smul cc (Q.add qa qb))) (B.bil (L.add la lb) lc)) =
      TruncAlg.mk (ca * cc + cb * cc)
        (L.add (L.add (L.smul ca lc) (L.smul cc la)) (L.add (L.smul cb lc) (L.smul cc lb)))
        (Q.add (Q.add (Q.add (Q.smul ca qc) (Q.smul cc qa)) (B.bil la lc))
               (Q.add (Q.add (Q.smul cb qc) (Q.smul cc qb)) (B.bil lb lc)))
    congr 1
    · exact Int.add_mul _ _ _
    · rw [L.add_smul, L.smul_add, zmod_add_swap]
    · rw [Q.add_smul, Q.smul_add, B.add_left, zmod_add_swap Q (Q.smul ca qc), zmod_add_swap]
  mul_assoc := fun a b c => by
    cases a with
    | mk ca la qa =>
    cases b with
    | mk cb lb qb =>
    cases c with
    | mk cc lc qc =>
    change TruncAlg.mk ((ca * cb) * cc)
        (L.add (L.smul (ca * cb) lc) (L.smul cc (L.add (L.smul ca lb) (L.smul cb la))))
        (Q.add (Q.add (Q.smul (ca * cb) qc)
          (Q.smul cc (Q.add (Q.add (Q.smul ca qb) (Q.smul cb qa)) (B.bil la lb))))
          (B.bil (L.add (L.smul ca lb) (L.smul cb la)) lc)) =
      TruncAlg.mk (ca * (cb * cc))
        (L.add (L.smul ca (L.add (L.smul cb lc) (L.smul cc lb))) (L.smul (cb * cc) la))
        (Q.add (Q.add (Q.smul ca (Q.add (Q.add (Q.smul cb qc) (Q.smul cc qb)) (B.bil lb lc)))
          (Q.smul (cb * cc) qa))
          (B.bil la (L.add (L.smul cb lc) (L.smul cc lb))))
    congr 1
    · exact Int.mul_assoc ca cb cc
    · rw [L.smul_add, L.smul_add, ← L.mul_smul, ← L.mul_smul, ← L.mul_smul, ← L.mul_smul]
      rw [Int.mul_comm cc ca, Int.mul_comm cc cb, L.add_assoc]
    · rw [Q.smul_add, Q.smul_add, Q.smul_add, Q.smul_add]
      rw [B.add_left, B.smul_left, B.smul_left, B.add_right, B.smul_right, B.smul_right]
      rw [← Q.mul_smul, ← Q.mul_smul, ← Q.mul_smul, ← Q.mul_smul]
      rw [Int.mul_comm cc ca, Int.mul_comm cc cb]
      have hq1 : Q.add (Q.add (Q.smul (ca * cb) qc) (Q.add (Q.smul (ca * cc) qb) (Q.smul (cb * cc) qa)))
          (Q.add (Q.smul cc (B.bil la lb)) (Q.add (Q.smul ca (B.bil lb lc)) (Q.smul cb (B.bil la lc)))) =
          Q.add (Q.add (Q.smul (ca * cb) qc) (Q.add (Q.add (Q.smul (ca * cc) qb) (Q.smul (cb * cc) qa)) (Q.smul cc (B.bil la lb))))
          (Q.add (Q.smul ca (B.bil lb lc)) (Q.smul cb (B.bil la lc))) := by
        rw [Q.add_assoc (Q.smul (ca * cb) qc), ← Q.add_assoc (Q.add (Q.smul (ca * cc) qb) (Q.smul (cb * cc) qa)),
          ← Q.add_assoc]
      have hq2 : Q.add (Q.add (Q.smul (ca * cb) qc) (Q.add (Q.smul (ca * cc) qb) (Q.smul (cb * cc) qa)))
          (Q.add (Q.smul cc (B.bil la lb)) (Q.add (Q.smul ca (B.bil lb lc)) (Q.smul cb (B.bil la lc)))) =
          Q.add (Q.add (Q.add (Q.add (Q.smul (ca * cb) qc) (Q.smul (ca * cc) qb)) (Q.smul ca (B.bil lb lc))) (Q.smul (cb * cc) qa))
          (Q.add (Q.smul cb (B.bil la lc)) (Q.smul cc (B.bil la lb))) := by
        rw [Q.add_comm (Q.smul cc (B.bil la lb)), Q.add_comm (Q.smul ca (B.bil lb lc))]
        rw [← Q.add_assoc (Q.smul (ca * cb) qc) (Q.smul (ca * cc) qb)]
        rw [zmod_add_swap Q (Q.add (Q.smul (ca * cb) qc) (Q.smul (ca * cc) qb)) (Q.smul (cb * cc) qa)
          (Q.add (Q.smul cb (B.bil la lc)) (Q.smul ca (B.bil lb lc))) (Q.smul cc (B.bil la lb))]
        rw [Q.add_comm (Q.smul cb (B.bil la lc)) (Q.smul ca (B.bil lb lc))]
        rw [← Q.add_assoc (Q.add (Q.smul (ca * cb) qc) (Q.smul (ca * cc) qb)) (Q.smul ca (B.bil lb lc))]
        rw [zmod_add_swap Q (Q.add (Q.add (Q.smul (ca * cb) qc) (Q.smul (ca * cc) qb)) (Q.smul ca (B.bil lb lc)))
          (Q.smul cb (B.bil la lc)) (Q.smul (cb * cc) qa) (Q.smul cc (B.bil la lb))]
      exact hq1.symm.trans hq2

private abbrev truncGrade {L Q : ZMod} {B : SymBilin L Q} (χ : Fin 1 → Nat) (a : TruncAlg B) : Prop :=
  (χ ⟨0, by omega⟩ = 0 ∧ a.l = L.zero ∧ a.q = Q.zero) ∨
  (χ ⟨0, by omega⟩ = 1 ∧ a.c = 0 ∧ a.q = Q.zero) ∨
  (χ ⟨0, by omega⟩ = 2 ∧ a.c = 0 ∧ a.l = L.zero) ∨
  a = 0

private abbrev truncGradedRing {L Q : ZMod} (B : SymBilin L Q) : GradedRing 1 (TruncAlg B) where
  grade := truncGrade
  zero_mem := fun _ => Or.inr (Or.inr (Or.inr rfl))
  add_mem := fun χ {a b} ha hb => by
    rcases ha with ⟨h0, hal, haq⟩ | ⟨h1, hac, haq⟩ | ⟨h2, hac, hal⟩ | rfl
    · rcases hb with ⟨_, hbl, hbq⟩ | ⟨hb1, _, _⟩ | ⟨hb2, _, _⟩ | rfl
      · left; exact ⟨h0, by change L.add a.l b.l = L.zero; rw [hal, hbl, L.add_zero],
          by change Q.add a.q b.q = Q.zero; rw [haq, hbq, Q.add_zero]⟩
      · omega
      · omega
      · left; rw [add_zero]; exact ⟨h0, hal, haq⟩
    · rcases hb with ⟨hb0, _, _⟩ | ⟨_, hbc, hbq⟩ | ⟨hb2, _, _⟩ | rfl
      · omega
      · right; left; exact ⟨h1, by change a.c + b.c = 0; rw [hac, hbc]; rfl,
          by change Q.add a.q b.q = Q.zero; rw [haq, hbq, Q.add_zero]⟩
      · omega
      · right; left; rw [add_zero]; exact ⟨h1, hac, haq⟩
    · rcases hb with ⟨hb0, _, _⟩ | ⟨hb1, _, _⟩ | ⟨_, hbc, hbl⟩ | rfl
      · omega
      · omega
      · right; right; left; exact ⟨h2, by change a.c + b.c = 0; rw [hac, hbc]; rfl,
          by change L.add a.l b.l = L.zero; rw [hal, hbl, L.add_zero]⟩
      · right; right; left; rw [add_zero]; exact ⟨h2, hac, hal⟩
    · rw [zero_add]; exact hb
  neg_mem := fun χ {a} ha => by
    have hLneg : L.neg L.zero = L.zero := by
      have h := L.neg_add_cancel L.zero
      rw [L.add_zero] at h; exact h
    have hQneg : Q.neg Q.zero = Q.zero := by
      have h := Q.neg_add_cancel Q.zero
      rw [Q.add_zero] at h; exact h
    rcases ha with ⟨h0, hal, haq⟩ | ⟨h1, hac, haq⟩ | ⟨h2, hac, hal⟩ | rfl
    · left; exact ⟨h0, by change L.neg a.l = L.zero; rw [hal, hLneg],
        by change Q.neg a.q = Q.zero; rw [haq, hQneg]⟩
    · right; left; exact ⟨h1, by change -a.c = 0; rw [hac]; rfl,
        by change Q.neg a.q = Q.zero; rw [haq, hQneg]⟩
    · right; right; left; exact ⟨h2, by change -a.c = 0; rw [hac]; rfl,
        by change L.neg a.l = L.zero; rw [hal, hLneg]⟩
    · right; right; right
      change TruncAlg.mk (-0) (L.neg L.zero) (Q.neg Q.zero) = TruncAlg.mk 0 L.zero Q.zero
      rw [hLneg, hQneg]; rfl
  mul_mem := fun χ1 χ2 {a b} ha hb => by
    rcases ha with ⟨ha0, hal, haq⟩ | ⟨ha1, hac, haq⟩ | ⟨ha2, hac, hal⟩ | rfl
    · rcases hb with ⟨hb0, hbl, hbq⟩ | ⟨hb1, hbc, hbq⟩ | ⟨hb2, hbc, hbl⟩ | rfl
      · left
        refine ⟨by change χ1 ⟨0, by omega⟩ + χ2 ⟨0, by omega⟩ = 0; rw [ha0, hb0], ?_, ?_⟩
        · change L.add (L.smul a.c b.l) (L.smul b.c a.l) = L.zero
          rw [hal, hbl, L.smul_zero, L.smul_zero, L.add_zero]
        · change Q.add (Q.add (Q.smul a.c b.q) (Q.smul b.c a.q)) (B.bil a.l b.l) = Q.zero
          rw [haq, hbq, hal, Q.smul_zero, Q.smul_zero, Q.add_zero, B.zero_left, Q.add_zero]
      · right; left
        refine ⟨by change χ1 ⟨0, by omega⟩ + χ2 ⟨0, by omega⟩ = 1; rw [ha0, hb1], ?_, ?_⟩
        · change a.c * b.c = 0; rw [hbc, Int.mul_zero]
        · change Q.add (Q.add (Q.smul a.c b.q) (Q.smul b.c a.q)) (B.bil a.l b.l) = Q.zero
          rw [haq, hbq, hal, Q.smul_zero, Q.smul_zero, Q.add_zero, B.zero_left, Q.add_zero]
      · right; right; left
        refine ⟨by change χ1 ⟨0, by omega⟩ + χ2 ⟨0, by omega⟩ = 2; rw [ha0, hb2], ?_, ?_⟩
        · change a.c * b.c = 0; rw [hbc, Int.mul_zero]
        · change L.add (L.smul a.c b.l) (L.smul b.c a.l) = L.zero
          rw [hal, hbl, L.smul_zero, L.smul_zero, L.add_zero]
      · right; right; right; exact mul_zero a
    · rcases hb with ⟨hb0, hbl, hbq⟩ | ⟨hb1, hbc, hbq⟩ | ⟨hb2, hbc, hbl⟩ | rfl
      · right; left
        refine ⟨by change χ1 ⟨0, by omega⟩ + χ2 ⟨0, by omega⟩ = 1; rw [ha1, hb0], ?_, ?_⟩
        · change a.c * b.c = 0; rw [hac, Int.zero_mul]
        · change Q.add (Q.add (Q.smul a.c b.q) (Q.smul b.c a.q)) (B.bil a.l b.l) = Q.zero
          rw [haq, hbq, hbl, Q.smul_zero, Q.smul_zero, Q.add_zero, B.zero_right, Q.add_zero]
      · right; right; left
        refine ⟨by change χ1 ⟨0, by omega⟩ + χ2 ⟨0, by omega⟩ = 2; rw [ha1, hb1], ?_, ?_⟩
        · change a.c * b.c = 0; rw [hac, Int.zero_mul]
        · change L.add (L.smul a.c b.l) (L.smul b.c a.l) = L.zero
          rw [hac, hbc, L.zero_smul, L.zero_smul, L.add_zero]
      · right; right; right
        change TruncAlg.mk (a.c * b.c) (L.add (L.smul a.c b.l) (L.smul b.c a.l))
          (Q.add (Q.add (Q.smul a.c b.q) (Q.smul b.c a.q)) (B.bil a.l b.l)) =
          TruncAlg.mk 0 L.zero Q.zero
        rw [hac, hbc, hbl, Int.zero_mul, L.zero_smul, L.zero_smul, L.add_zero,
          Q.zero_smul, Q.zero_smul, Q.add_zero, B.zero_right, Q.add_zero]
      · right; right; right; exact mul_zero a
    · rcases hb with ⟨hb0, hbl, hbq⟩ | ⟨hb1, hbc, hbq⟩ | ⟨hb2, hbc, hbl⟩ | rfl
      · right; right; left
        refine ⟨by change χ1 ⟨0, by omega⟩ + χ2 ⟨0, by omega⟩ = 2; rw [ha2, hb0], ?_, ?_⟩
        · change a.c * b.c = 0; rw [hac, Int.zero_mul]
        · change L.add (L.smul a.c b.l) (L.smul b.c a.l) = L.zero
          rw [hal, hbl, L.smul_zero, L.smul_zero, L.add_zero]
      · right; right; right
        change TruncAlg.mk (a.c * b.c) (L.add (L.smul a.c b.l) (L.smul b.c a.l))
          (Q.add (Q.add (Q.smul a.c b.q) (Q.smul b.c a.q)) (B.bil a.l b.l)) =
          TruncAlg.mk 0 L.zero Q.zero
        rw [hac, hbc, hal, Int.zero_mul, L.zero_smul, L.zero_smul, L.add_zero,
          Q.zero_smul, Q.zero_smul, Q.add_zero, B.zero_left, Q.add_zero]
      · right; right; right
        change TruncAlg.mk (a.c * b.c) (L.add (L.smul a.c b.l) (L.smul b.c a.l))
          (Q.add (Q.add (Q.smul a.c b.q) (Q.smul b.c a.q)) (B.bil a.l b.l)) =
          TruncAlg.mk 0 L.zero Q.zero
        rw [hac, hbc, hal, Int.zero_mul, L.zero_smul, L.zero_smul, L.add_zero,
          Q.zero_smul, Q.zero_smul, Q.add_zero, B.zero_left, Q.add_zero]
      · right; right; right; exact mul_zero a
    · right; right; right; exact zero_mul b

/-! ### Concrete `ZMod` instances for Veronese conic (`E₁ = O_{ℙ¹}(2)`) and `O_{ℙ¹}(1)` -/

private def zmodVec (k : Nat) : ZMod where
  Carrier := Fin k → Int
  zero := fun _ => 0
  add := fun f g i => f i + g i
  neg := fun f i => -f i
  smul := fun c f i => c * f i
  add_assoc := fun f g h => funext fun i => Int.add_assoc (f i) (g i) (h i)
  zero_add := fun f => funext fun i => Int.zero_add (f i)
  add_zero := fun f => funext fun i => Int.add_zero (f i)
  add_comm := fun f g => funext fun i => Int.add_comm (f i) (g i)
  neg_add_cancel := fun f => funext fun i => Int.add_left_neg (f i)
  zero_smul := fun f => funext fun i => Int.zero_mul (f i)
  one_smul := fun f => funext fun i => Int.one_mul (f i)
  smul_zero := fun c => funext fun _ => Int.mul_zero c
  smul_add := fun c f g => funext fun i => Int.mul_add c (f i) (g i)
  add_smul := fun c d f => funext fun i => Int.add_mul c d (f i)
  mul_smul := fun c d f => funext fun i => Int.mul_assoc c d (f i)

private theorem int_add_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, ← Int.add_assoc b c d, Int.add_comm b c, Int.add_assoc c b d, ← Int.add_assoc]

/-- Symmetric bilinear multiplication `L × L → Sym²(L)` for `L = ℤ³` (`x₀, x₁, x₂`). -/
private def bilVeroneseA : SymBilin (zmodVec 3) (zmodVec 6) where
  bil := fun a b i =>
    match i.val with
    | 0 => a ⟨0, by omega⟩ * b ⟨0, by omega⟩
    | 1 => a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩
    | 2 => a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩
    | 3 => a ⟨1, by omega⟩ * b ⟨1, by omega⟩
    | 4 => a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩
    | _ => a ⟨2, by omega⟩ * b ⟨2, by omega⟩
  comm := fun a b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 3 | 5 => exact Int.mul_comm _ _
    | 1 =>
      change a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩ =
        b ⟨0, by omega⟩ * a ⟨1, by omega⟩ + b ⟨1, by omega⟩ * a ⟨0, by omega⟩
      rw [Int.mul_comm (a _), Int.mul_comm (a _), Int.add_comm]
    | 2 =>
      change a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩ =
        b ⟨0, by omega⟩ * a ⟨2, by omega⟩ + b ⟨2, by omega⟩ * a ⟨0, by omega⟩
      rw [Int.mul_comm (a _), Int.mul_comm (a _), Int.add_comm]
    | 4 =>
      change a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩ =
        b ⟨1, by omega⟩ * a ⟨2, by omega⟩ + b ⟨2, by omega⟩ * a ⟨1, by omega⟩
      rw [Int.mul_comm (a _), Int.mul_comm (a _), Int.add_comm]
  zero_left := fun b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [zmodVec]
  add_left := fun a1 a2 b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 3 | 5 => exact Int.add_mul _ _ _
    | 1 =>
      change (a1 ⟨0, by omega⟩ + a2 ⟨0, by omega⟩) * b ⟨1, by omega⟩ +
        (a1 ⟨1, by omega⟩ + a2 ⟨1, by omega⟩) * b ⟨0, by omega⟩ =
        (a1 ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a1 ⟨1, by omega⟩ * b ⟨0, by omega⟩) +
        (a2 ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a2 ⟨1, by omega⟩ * b ⟨0, by omega⟩)
      rw [Int.add_mul, Int.add_mul, int_add_swap]
    | 2 =>
      change (a1 ⟨0, by omega⟩ + a2 ⟨0, by omega⟩) * b ⟨2, by omega⟩ +
        (a1 ⟨2, by omega⟩ + a2 ⟨2, by omega⟩) * b ⟨0, by omega⟩ =
        (a1 ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a1 ⟨2, by omega⟩ * b ⟨0, by omega⟩) +
        (a2 ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a2 ⟨2, by omega⟩ * b ⟨0, by omega⟩)
      rw [Int.add_mul, Int.add_mul, int_add_swap]
    | 4 =>
      change (a1 ⟨1, by omega⟩ + a2 ⟨1, by omega⟩) * b ⟨2, by omega⟩ +
        (a1 ⟨2, by omega⟩ + a2 ⟨2, by omega⟩) * b ⟨1, by omega⟩ =
        (a1 ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a1 ⟨2, by omega⟩ * b ⟨1, by omega⟩) +
        (a2 ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a2 ⟨2, by omega⟩ * b ⟨1, by omega⟩)
      rw [Int.add_mul, Int.add_mul, int_add_swap]
  smul_left := fun c a b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 3 | 5 => exact Int.mul_assoc c _ _
    | 1 =>
      change c * a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + c * a ⟨1, by omega⟩ * b ⟨0, by omega⟩ =
        c * (a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩)
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    | 2 =>
      change c * a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + c * a ⟨2, by omega⟩ * b ⟨0, by omega⟩ =
        c * (a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩)
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    | 4 =>
      change c * a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + c * a ⟨2, by omega⟩ * b ⟨1, by omega⟩ =
        c * (a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩)
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

/-- Symmetric bilinear multiplication on `H⁰(ℙ¹, O(2)) = ⟨u², uv, v²⟩ → H⁰(ℙ¹, O(4))`. -/
private def bilVeroneseM : SymBilin (zmodVec 3) (zmodVec 5) where
  bil := fun a b i =>
    match i.val with
    | 0 => a ⟨0, by omega⟩ * b ⟨0, by omega⟩
    | 1 => a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩
    | 2 => (a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩) +
           a ⟨1, by omega⟩ * b ⟨1, by omega⟩
    | 3 => a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩
    | _ => a ⟨2, by omega⟩ * b ⟨2, by omega⟩
  comm := fun a b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 4 => exact Int.mul_comm _ _
    | 1 =>
      change a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩ =
        b ⟨0, by omega⟩ * a ⟨1, by omega⟩ + b ⟨1, by omega⟩ * a ⟨0, by omega⟩
      rw [Int.mul_comm (a _), Int.mul_comm (a _), Int.add_comm]
    | 2 =>
      change (a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩) +
          a ⟨1, by omega⟩ * b ⟨1, by omega⟩ =
        (b ⟨0, by omega⟩ * a ⟨2, by omega⟩ + b ⟨2, by omega⟩ * a ⟨0, by omega⟩) +
          b ⟨1, by omega⟩ * a ⟨1, by omega⟩
      rw [Int.mul_comm (a ⟨0, by omega⟩), Int.mul_comm (a ⟨2, by omega⟩),
        Int.add_comm (b ⟨2, by omega⟩ * a ⟨0, by omega⟩), Int.mul_comm (a ⟨1, by omega⟩)]
    | 3 =>
      change a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩ =
        b ⟨1, by omega⟩ * a ⟨2, by omega⟩ + b ⟨2, by omega⟩ * a ⟨1, by omega⟩
      rw [Int.mul_comm (a _), Int.mul_comm (a _), Int.add_comm]
  zero_left := fun b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 1 | 2 | 3 | 4 => simp [zmodVec]
  add_left := fun a1 a2 b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 4 => exact Int.add_mul _ _ _
    | 1 =>
      change (a1 ⟨0, by omega⟩ + a2 ⟨0, by omega⟩) * b ⟨1, by omega⟩ +
        (a1 ⟨1, by omega⟩ + a2 ⟨1, by omega⟩) * b ⟨0, by omega⟩ =
        (a1 ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a1 ⟨1, by omega⟩ * b ⟨0, by omega⟩) +
        (a2 ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a2 ⟨1, by omega⟩ * b ⟨0, by omega⟩)
      rw [Int.add_mul, Int.add_mul, int_add_swap]
    | 3 =>
      change (a1 ⟨1, by omega⟩ + a2 ⟨1, by omega⟩) * b ⟨2, by omega⟩ +
        (a1 ⟨2, by omega⟩ + a2 ⟨2, by omega⟩) * b ⟨1, by omega⟩ =
        (a1 ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a1 ⟨2, by omega⟩ * b ⟨1, by omega⟩) +
        (a2 ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a2 ⟨2, by omega⟩ * b ⟨1, by omega⟩)
      rw [Int.add_mul, Int.add_mul, int_add_swap]
    | 2 =>
      change ((a1 ⟨0, by omega⟩ + a2 ⟨0, by omega⟩) * b ⟨2, by omega⟩ +
          (a1 ⟨2, by omega⟩ + a2 ⟨2, by omega⟩) * b ⟨0, by omega⟩) +
        (a1 ⟨1, by omega⟩ + a2 ⟨1, by omega⟩) * b ⟨1, by omega⟩ =
        ((a1 ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a1 ⟨2, by omega⟩ * b ⟨0, by omega⟩) +
          a1 ⟨1, by omega⟩ * b ⟨1, by omega⟩) +
        ((a2 ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a2 ⟨2, by omega⟩ * b ⟨0, by omega⟩) +
          a2 ⟨1, by omega⟩ * b ⟨1, by omega⟩)
      rw [Int.add_mul, Int.add_mul, Int.add_mul, int_add_swap (a1 ⟨0, by omega⟩ * b ⟨2, by omega⟩),
        int_add_swap]
  smul_left := fun c a b => funext fun ⟨i, hi⟩ => by
    match i with
    | 0 | 4 => exact Int.mul_assoc c _ _
    | 1 =>
      change c * a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + c * a ⟨1, by omega⟩ * b ⟨0, by omega⟩ =
        c * (a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩)
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    | 3 =>
      change c * a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + c * a ⟨2, by omega⟩ * b ⟨1, by omega⟩ =
        c * (a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩)
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    | 2 =>
      change (c * a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + c * a ⟨2, by omega⟩ * b ⟨0, by omega⟩) +
          c * a ⟨1, by omega⟩ * b ⟨1, by omega⟩ =
        c * ((a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩) +
          a ⟨1, by omega⟩ * b ⟨1, by omega⟩)
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

private abbrev VeroneseA : Type := TruncAlg bilVeroneseA
private abbrev VeroneseM : Type := TruncAlg bilVeroneseM

private abbrev gradedVeroneseA : GradedRing 1 VeroneseA := truncGradedRing bilVeroneseA
private abbrev gradedVeroneseM : GradedRing 1 VeroneseM := truncGradedRing bilVeroneseM

private def veroneseQMap (q : Fin 6 → Int) (i : Fin 5) : Int :=
  match i.val with
  | 0 => q ⟨0, by omega⟩
  | 1 => q ⟨1, by omega⟩
  | 2 => q ⟨2, by omega⟩ + q ⟨3, by omega⟩
  | 3 => q ⟨4, by omega⟩
  | _ => q ⟨5, by omega⟩

private def veroneseHom : GradedHom gradedVeroneseA gradedVeroneseM where
  toFun := fun a => ⟨a.c, a.l, veroneseQMap a.q⟩
  map_zero := by
    change (⟨0, fun _ => 0, veroneseQMap (fun _ => 0)⟩ : VeroneseM) = 0
    congr 1
    funext ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  map_add := fun a b => by
    cases a; cases b
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    funext ⟨i, hi⟩
    match i with
    | 0 | 1 | 3 | 4 => rfl
    | 2 => exact int_add_swap _ _ _ _
  map_mul := fun a b => by
    cases a with
    | mk ca la qa =>
    cases b with
    | mk cb lb qb =>
    change TruncAlg.mk _ _ _ = TruncAlg.mk _ _ _
    congr 1
    funext ⟨i, hi⟩
    match i with
    | 0 | 1 | 3 | 4 => rfl
    | 2 =>
      change ((ca * qb ⟨2, by omega⟩ + cb * qa ⟨2, by omega⟩) +
          (la ⟨0, by omega⟩ * lb ⟨2, by omega⟩ + la ⟨2, by omega⟩ * lb ⟨0, by omega⟩)) +
        ((ca * qb ⟨3, by omega⟩ + cb * qa ⟨3, by omega⟩) +
          la ⟨1, by omega⟩ * lb ⟨1, by omega⟩) =
        (ca * (qb ⟨2, by omega⟩ + qb ⟨3, by omega⟩) + cb * (qa ⟨2, by omega⟩ + qa ⟨3, by omega⟩)) +
        ((la ⟨0, by omega⟩ * lb ⟨2, by omega⟩ + la ⟨2, by omega⟩ * lb ⟨0, by omega⟩) +
          la ⟨1, by omega⟩ * lb ⟨1, by omega⟩)
      rw [int_add_swap (ca * qb ⟨2, by omega⟩ + cb * qa ⟨2, by omega⟩),
        int_add_swap (ca * qb ⟨2, by omega⟩), Int.mul_add, Int.mul_add]
  map_grade := fun χ {a} ha => by
    have hq0 : veroneseQMap (fun _ => 0) = (fun _ => 0) := by
      funext ⟨i, hi⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
    rcases ha with ⟨h0, hal, haq⟩ | ⟨h1, hac, haq⟩ | ⟨h2, hac, hal⟩ | rfl
    · left; exact ⟨h0, hal, by rw [haq]; exact hq0⟩
    · right; left; exact ⟨h1, hac, by rw [haq]; exact hq0⟩
    · right; right; left; exact ⟨h2, hac, hal⟩
    · right; right; right
      change (⟨0, fun _ => 0, veroneseQMap (fun _ => 0)⟩ : VeroneseM) = 0
      rw [hq0]; rfl

private theorem veronese_witness :
    ∃ (A M : Type) (instA : CommRing A) (instM : CommRing M)
      (gA : @GradedRing 1 A instA) (gM : @GradedRing 1 M instM)
      (Φ : @GradedHom 1 A M instA instM gA gM),
      (∃ x : A, gA.grade (fun _ => 1) x ∧ Φ.toFun x ≠ 0) ∧
      @PieceInjective 1 A M instA instM gA gM Φ (fun _ => 1) ∧
      ¬ @PieceInjective 1 A M instA instM gA gM Φ (fun _ => 2) := by
  refine ⟨VeroneseA, VeroneseM, inferInstance, inferInstance,
    gradedVeroneseA, gradedVeroneseM, veroneseHom, ?_, ?_, ?_⟩
  · let x0 : VeroneseA := ⟨0, fun i => if i.val = 0 then 1 else 0, fun _ => 0⟩
    refine ⟨x0, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
    intro h0
    have hl : (veroneseHom.toFun x0).l ⟨0, by omega⟩ = (0 : VeroneseM).l ⟨0, by omega⟩ :=
      congrArg (fun t => t.l ⟨0, by omega⟩) h0
    have h10 : (1 : Int) = 0 := hl
    exact absurd h10 (by decide)
  · have hchar : (fun _ : Fin 1 => (1 : Nat)) = intervalChar 1 0 1 := by
      funext ⟨k, hk⟩
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    rw [hchar]
    exact (interval_piece_inj_bij gradedVeroneseA gradedVeroneseM
      veroneseHom 0 1 (by omega) (by omega)).1
  · intro hinj2
    have hIzero : ∀ x : VeroneseA, quiverIdeal veroneseHom x → x = 0 := by
      intro x hx
      induction hx with
      | zero => rfl
      | @gen x hrel =>
        rcases hrel with ⟨hf0, i, j, hij, hj1, hgr⟩
        have hi0 : i = 0 := by omega
        have hj1' : j = 1 := by omega
        subst hi0; subst hj1'
        have hl0 : x.l = (zmodVec 3).zero := congrArg (fun t : VeroneseM => t.l) hf0
        rcases hgr with ⟨h0, _, _⟩ | ⟨_, hxc, hxq⟩ | ⟨h2, _, _⟩ | hx0
        · exfalso; exact absurd h0 (by decide)
        · cases x; simp only at hxc hxq hl0; subst hxc; subst hxq; subst hl0; rfl
        · exfalso; exact absurd h2 (by decide)
        · exact hx0
      | add _ _ ih1 ih2 => rw [ih1, ih2, add_zero]
      | mul r _ ih => rw [ih, mul_zero]
    let f : VeroneseA :=
      ⟨0, fun _ => 0, fun i => if i.val = 2 then 1 else if i.val = 3 then -1 else 0⟩
    have hf_grade : gradedVeroneseA.grade (fun _ => 2) f :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have hf_ker : veroneseHom.toFun f = 0 := by
      change (⟨0, fun _ => 0, veroneseQMap f.q⟩ : VeroneseM) = 0
      congr 1
      funext ⟨i, hi⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
    have hf_ideal : quiverIdeal veroneseHom f :=
      (pieceInjective_iff gradedVeroneseA gradedVeroneseM veroneseHom (fun _ => 2)).mp
        hinj2 f hf_grade hf_ker
    have hf0 : f = 0 := hIzero f hf_ideal
    have hq2 : f.q ⟨2, by omega⟩ = (0 : VeroneseA).q ⟨2, by omega⟩ :=
      congrArg (fun t => t.q ⟨2, by omega⟩) hf0
    have h10 : (1 : Int) = 0 := hq2
    exact absurd h10 (by decide)

/-! ### Global injectivity witness (`E₁ = O_{ℙ¹}(1)`, identity graded map) -/

private def idVeroneseHom : GradedHom gradedVeroneseA gradedVeroneseA where
  toFun := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_grade := fun _ _ ha => ha

private theorem global_injective_witness :
    ∃ (A M : Type) (instA : CommRing A) (instM : CommRing M)
      (gA : @GradedRing 1 A instA) (gM : @GradedRing 1 M instM)
      (Φ : @GradedHom 1 A M instA instM gA gM),
      (∃ x : A, gA.grade (fun _ => 1) x ∧ Φ.toFun x ≠ 0) ∧
      (∃ y : A, gA.grade (fun _ => 2) y ∧ Φ.toFun y ≠ 0) ∧
      ∀ χ : Fin 1 → Nat, @PieceInjective 1 A M instA instM gA gM Φ χ := by
  refine ⟨VeroneseA, VeroneseA, inferInstance, inferInstance,
    gradedVeroneseA, gradedVeroneseA, idVeroneseHom, ?_, ?_, ?_⟩
  · let x : VeroneseA := ⟨0, fun i => if i.val = 0 then 1 else 0, fun _ => 0⟩
    refine ⟨x, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
    intro h0
    have hl : x.l ⟨0, by omega⟩ = (0 : VeroneseA).l ⟨0, by omega⟩ :=
      congrArg (fun t => t.l ⟨0, by omega⟩) h0
    have h10 : (1 : Int) = 0 := hl
    exact absurd h10 (by decide)
  · let y : VeroneseA := ⟨0, fun _ => 0, fun i => if i.val = 0 then 1 else 0⟩
    refine ⟨y, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩
    intro h0
    have hq : y.q ⟨0, by omega⟩ = (0 : VeroneseA).q ⟨0, by omega⟩ :=
      congrArg (fun t => t.q ⟨0, by omega⟩) h0
    have h10 : (1 : Int) = 0 := hq
    exact absurd h10 (by decide)
  · intro χ
    rw [pieceInjective_iff]
    intro a _ h0
    have ha0 : a = 0 := h0
    rw [ha0]
    exact IdealGen.zero

end OMA.P_mo_267254

theorem OMA.solution : type_of% @OMA.S_mo_267254.main :=
  ⟨OMA.P_mo_267254.intervalChar_add,
   fun _ _ _ _ _ gA gM Φ χ => OMA.P_mo_267254.pieceInjective_iff gA gM Φ χ,
   fun _ _ _ _ _ gA gM Φ => OMA.P_mo_267254.globalInjective_iff gA gM Φ,
   fun _ _ _ _ _ gA gM Φ i j hij hjn => OMA.P_mo_267254.interval_piece_inj_bij gA gM Φ i j hij hjn,
   OMA.P_mo_267254.veronese_witness,
   OMA.P_mo_267254.global_injective_witness⟩
