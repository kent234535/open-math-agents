import OMAStatements.S_mo_6799

open OMA.S_mo_6799

-- ============================================================================
-- Section 1: Abelian Group and Field Algebra Helpers
-- ============================================================================

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) :
    A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hsum : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a,
        A.add_assoc a, A.add_left_neg, ab_add_zero, A.add_left_neg]
  have h := congrArg (fun z => A.add z (A.neg (A.add a b))) hsum
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h
  exact h.symm

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) :
    A.neg (A.neg a) = a := by
  have h1 := A.add_left_neg (A.neg a)
  have h2 := congrArg (fun z => A.add z a) h1
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_add4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc a b, ← A.add_assoc b c d, A.add_comm b c,
      A.add_assoc c b d, ← A.add_assoc a c]

private theorem ab_eq_of_sub_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun z => A.add z b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem ab_hom_zero {A B : AbGrp} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2

private theorem ab_hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have hsum : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, ab_hom_zero]
  have h := congrArg (fun z => B.add z (B.neg (f.toFun x))) hsum
  rw [B.add_assoc, ab_add_right_neg, ab_add_zero, B.zero_add] at h
  exact h

private theorem ab_hom_sub {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y)) := by
  rw [f.map_add, ab_hom_neg]

private theorem fld_add_zero (K : FieldData) (a : K.Carrier) :
    K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem fld_add_right_neg (K : FieldData) (a : K.Carrier) :
    K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem fld_neg_zero (K : FieldData) :
    K.neg K.zero = K.zero := by
  have h := K.add_left_neg K.zero
  rw [fld_add_zero] at h
  exact h

private theorem fld_mul_zero (K : FieldData) (a : K.Carrier) :
    K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h1
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2

private theorem fld_zero_mul (K : FieldData) (a : K.Carrier) :
    K.mul K.zero a = K.zero := by
  rw [K.mul_comm, fld_mul_zero]

private theorem fld_mul_neg (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have hsum : K.add (K.mul a (K.neg b)) (K.mul a b) = K.zero := by
    rw [← K.left_distrib, K.add_left_neg, fld_mul_zero]
  have h := congrArg (fun z => K.add z (K.neg (K.mul a b))) hsum
  rw [K.add_assoc, fld_add_right_neg, fld_add_zero, K.zero_add] at h
  exact h

private theorem fld_neg_add (K : FieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have hsum : K.add (K.add (K.neg a) (K.neg b)) (K.add a b) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc (K.neg b), K.add_comm (K.neg b) a,
        K.add_assoc a, K.add_left_neg, fld_add_zero, K.add_left_neg]
  have h := congrArg (fun z => K.add z (K.neg (K.add a b))) hsum
  rw [K.add_assoc, fld_add_right_neg, fld_add_zero, K.zero_add] at h
  exact h.symm

private theorem fld_right_distrib (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem fld_add4 (K : FieldData) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc a b, ← K.add_assoc b c d, K.add_comm b c,
      K.add_assoc c b d, ← K.add_assoc a c]

private theorem fld_mul_left_comm (K : FieldData) (a b c : K.Carrier) :
    K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

-- ============================================================================
-- Section 2: Part 1 — Two-Chart Cech Lifting Obstruction Criterion
-- ============================================================================

private theorem part1_cech_obstruction (S : TwoChartHomSystem) (f : GlobalQ S)
    (l : LocalLift S f) :
    (∃ δ : S.homK₀₁.Carrier,
      IsObstructionCocycle S l δ ∧
      (∀ δ', IsObstructionCocycle S l δ' → δ' = δ)) ∧
    (∀ (l' : LocalLift S f) (δ δ' : S.homK₀₁.Carrier),
      IsObstructionCocycle S l δ → IsObstructionCocycle S l' δ' →
      IsCechCoboundary S (S.homK₀₁.add δ (S.homK₀₁.neg δ'))) ∧
    (∀ δ : S.homK₀₁.Carrier, IsObstructionCocycle S l δ →
      ((∃ g : GlobalI S, IsGlobalLift S f g) ↔ IsCechCoboundary S δ)) := by
  have hex : ∃ δ : S.homK₀₁.Carrier, IsObstructionCocycle S l δ := by
    have hπ : S.π₀₁.toFun (S.homI₀₁.add (S.resI₀.toFun l.l₀) (S.homI₀₁.neg (S.resI₁.toFun l.l₁))) =
        S.homQ₀₁.zero := by
      rw [ab_hom_sub, ← S.resQ₀_π₀, ← S.resQ₁_π₁, l.lift₀, l.lift₁, f.compat, ab_add_right_neg]
    exact S.exact₀₁ _ hπ
  have hindep : ∀ (l' : LocalLift S f) (δ δ' : S.homK₀₁.Carrier),
      IsObstructionCocycle S l δ → IsObstructionCocycle S l' δ' →
      IsCechCoboundary S (S.homK₀₁.add δ (S.homK₀₁.neg δ')) := by
    intro l' δ δ' hδ hδ'
    have h0 : S.π₀.toFun (S.homI₀.add l.l₀ (S.homI₀.neg l'.l₀)) = S.homQ₀.zero := by
      rw [ab_hom_sub, l.lift₀, l'.lift₀, ab_add_right_neg]
    have h1 : S.π₁.toFun (S.homI₁.add l.l₁ (S.homI₁.neg l'.l₁)) = S.homQ₁.zero := by
      rw [ab_hom_sub, l.lift₁, l'.lift₁, ab_add_right_neg]
    rcases S.exact₀ _ h0 with ⟨k₀, hk₀⟩
    rcases S.exact₁ _ h1 with ⟨k₁, hk₁⟩
    refine ⟨k₀, k₁, S.ι₀₁_inj _ _ ?_⟩
    rw [ab_hom_sub, hδ, hδ', ab_hom_sub, ← S.resI₀_ι₀, ← S.resI₁_ι₁, hk₀, hk₁,
        ab_hom_sub, ab_hom_sub]
    rw [ab_neg_add S.homI₀₁, ab_neg_neg S.homI₀₁,
        ab_neg_add S.homI₀₁, ab_neg_neg S.homI₀₁,
        ab_add4 S.homI₀₁ (S.resI₀.toFun l.l₀) (S.homI₀₁.neg (S.resI₁.toFun l.l₁))
          (S.homI₀₁.neg (S.resI₀.toFun l'.l₀)) (S.resI₁.toFun l'.l₁),
        S.homI₀₁.add_comm (S.homI₀₁.neg (S.resI₁.toFun l.l₁)) (S.resI₁.toFun l'.l₁),
        S.homI₀₁.add_comm (S.resI₁.toFun l'.l₁) (S.homI₀₁.neg (S.resI₁.toFun l.l₁))]
  refine ⟨?_, hindep, ?_⟩
  · rcases hex with ⟨δ, hδ⟩
    exact ⟨δ, hδ, fun δ' hδ' => S.ι₀₁_inj _ _ (Eq.trans hδ' hδ.symm)⟩
  · intro δ hδ
    constructor
    · rintro ⟨g, hg₀, hg₁⟩
      let lg : LocalLift S f := ⟨g.g₀, g.g₁, hg₀, hg₁⟩
      have h0 : IsObstructionCocycle S lg S.homK₀₁.zero := by
        dsimp only [IsObstructionCocycle, lg]
        rw [ab_hom_zero, g.compat, ab_add_right_neg]
      have hcb := hindep lg δ S.homK₀₁.zero hδ h0
      rw [ab_neg_zero, ab_add_zero] at hcb
      exact hcb
    · rintro ⟨k₀, k₁, hcb⟩
      let g₀ := S.homI₀.add l.l₀ (S.homI₀.neg (S.ι₀.toFun k₀))
      let g₁ := S.homI₁.add l.l₁ (S.homI₁.neg (S.ι₁.toFun k₁))
      have hcompat : S.resI₀.toFun g₀ = S.resI₁.toFun g₁ := by
        apply ab_eq_of_sub_eq_zero S.homI₀₁
        dsimp only [g₀, g₁]
        rw [ab_hom_sub, ab_hom_sub, S.resI₀_ι₀, S.resI₁_ι₁,
            ab_neg_add S.homI₀₁, ab_neg_neg S.homI₀₁,
            ab_add4 S.homI₀₁ (S.resI₀.toFun l.l₀) (S.homI₀₁.neg (S.ι₀₁.toFun (S.resK₀.toFun k₀)))
              (S.homI₀₁.neg (S.resI₁.toFun l.l₁)) (S.ι₀₁.toFun (S.resK₁.toFun k₁)),
            ← hδ, hcb, ab_hom_sub,
            ab_add4 S.homI₀₁, ab_add_right_neg, S.homI₀₁.add_left_neg, S.homI₀₁.zero_add]
      refine ⟨⟨g₀, g₁, hcompat⟩, ?_, ?_⟩
      · dsimp only [g₀]
        rw [ab_hom_sub, l.lift₀, S.π₀_ι₀, ab_neg_zero, ab_add_zero]
      · dsimp only [g₁]
        rw [ab_hom_sub, l.lift₁, S.π₁_ι₁, ab_neg_zero, ab_add_zero]

-- ============================================================================
-- Section 3: Part 2 — Projective Counterexample on P^1_K
-- ============================================================================

private def monomialT (K : FieldData) : PolyFun K :=
  ⟨fun n => if n = 1 then K.one else K.zero,
   ⟨2, fun n hn => by
     have hne : n ≠ 1 := by omega
     exact if_neg hne⟩⟩

private def p1LocalLift (K : FieldData) :
    LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K) where
  l₀ := ⟨monomialT K, rfl⟩
  l₁ := polyZero K
  lift₀ := rfl
  lift₁ := rfl

private theorem part2_p1_counterexample (K : FieldData) :
    (∃ l : LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K),
      ∃ δ : (p1TrivialBundleSystem K).homK₀₁.Carrier,
        IsObstructionCocycle (p1TrivialBundleSystem K) l δ ∧
        ¬ IsCechCoboundary (p1TrivialBundleSystem K) δ) ∧
    (¬ ∃ g : GlobalI (p1TrivialBundleSystem K),
        IsGlobalLift (p1TrivialBundleSystem K) (p1EvalMorph K) g) := by
  let S := p1TrivialBundleSystem K
  let f := p1EvalMorph K
  let l := p1LocalLift K
  let δ : S.homK₀₁.Carrier := (resPos K).toFun (monomialT K)
  have hδ : IsObstructionCocycle S l δ := by
    dsimp only [IsObstructionCocycle, S, l, δ, p1TrivialBundleSystem, p1LocalLift]
    have hz : (resNeg K).toFun (polyAbGrp K).zero = (laurAbGrp K).zero := ab_hom_zero (resNeg K)
    change (resPos K).toFun (monomialT K) =
      (laurAbGrp K).add ((resPos K).toFun (monomialT K))
        ((laurAbGrp K).neg ((resNeg K).toFun (polyAbGrp K).zero))
    rw [hz, ab_neg_zero (laurAbGrp K), ab_add_zero (laurAbGrp K)]
  have hnotcb : ¬ IsCechCoboundary S δ := by
    rintro ⟨k₀, k₁, hcb⟩
    have h1 := congrArg (fun p : LaurFun K => p.1 (1 : Int)) hcb
    have hlhs : δ.1 (1 : Int) = K.one := rfl
    have hrhs : (S.homK₀₁.add (S.resK₀.toFun k₀) (S.homK₀₁.neg (S.resK₁.toFun k₁))).1 (1 : Int) =
        K.zero := by
      dsimp only [S, p1TrivialBundleSystem, laurAbGrp, laurAdd, laurNeg, resPos, resNeg]
      have hpos : (0 : Int) ≤ 1 := by decide
      have hneg : ¬ ((1 : Int) ≤ 0) := by decide
      rw [if_pos hpos, if_neg hneg]
      change K.add (k₀.1.1 1) (K.neg K.zero) = K.zero
      rw [k₀.2.2, fld_neg_zero, K.zero_add]
    rw [hlhs, hrhs] at h1
    exact K.zero_ne_one h1.symm
  have hnolift : ¬ ∃ g : GlobalI S, IsGlobalLift S f g := by
    intro hg
    exact hnotcb (((part1_cech_obstruction S f l).2.2 δ hδ).mp hg)
  exact ⟨⟨l, δ, hδ, hnotcb⟩, hnolift⟩

-- ============================================================================
-- Section 4: Part 3 — Positive Resolutions Keeping X = {0} Fixed
-- ============================================================================

private def constOne (K : FieldData) : PolyFun K :=
  ⟨fun n => if n = 0 then K.one else K.zero,
   ⟨1, fun n hn => by
     have hne : n ≠ 0 := by omega
     exact if_neg hne⟩⟩

private theorem part3_positive_resolutions (K : FieldData) :
    (∃ l₀ : (p1TrivialBundleSystem K).homI₀.Carrier,
      (p1TrivialBundleSystem K).π₀.toFun l₀ = K.one) ∧
    (∃ g : GlobalI (p1TwistedBundleSystem K),
      IsGlobalLift (p1TwistedBundleSystem K) (p1TwistedEvalMorph K) g) := by
  constructor
  · exact ⟨⟨monomialT K, rfl⟩, rfl⟩
  · have hcompat : (p1TwistedBundleSystem K).resI₀.toFun (constOne K) =
        (p1TwistedBundleSystem K).resI₁.toFun (constOne K) := by
      apply Subtype.ext
      funext n
      dsimp only [p1TwistedBundleSystem, resPos, resNeg, constOne]
      rcases Decidable.em (n = 0) with h0 | h0
      · subst h0
        rfl
      · rcases Decidable.em (0 ≤ n) with hp | hp
        · have hn : ¬ (n ≤ 0) := by omega
          have hto : n.toNat ≠ 0 := by omega
          rw [if_pos hp, if_neg hto, if_neg hn]
        · have hn : n ≤ 0 := by omega
          have hto : (-n).toNat ≠ 0 := by omega
          rw [if_neg hp, if_pos hn, if_neg hto]
    exact ⟨⟨constOne K, constOne K, hcompat⟩, rfl, rfl⟩

-- ============================================================================
-- Section 5: Part 4 — Non-LCI Singular Affine Witness
-- ============================================================================

private def det3 (K : FieldData)
    (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : K.Carrier) : K.Carrier :=
  K.add
    (K.mul x₁ (K.add (K.mul y₂ z₃) (K.neg (K.mul y₃ z₂))))
    (K.add
      (K.neg (K.mul x₂ (K.add (K.mul y₁ z₃) (K.neg (K.mul y₃ z₁)))))
      (K.mul x₃ (K.add (K.mul y₁ z₂) (K.neg (K.mul y₂ z₁)))))

private theorem det3_id (K : FieldData) :
    det3 K K.one K.zero K.zero K.zero K.one K.zero K.zero K.zero K.one = K.one := by
  dsimp only [det3]
  rw [K.one_mul, fld_zero_mul, fld_mul_zero, fld_neg_zero, fld_add_zero,
      fld_zero_mul, fld_zero_mul, fld_neg_zero, fld_add_zero, K.one_mul, fld_add_zero]

private theorem det3_alt23 (K : FieldData)
    (x₁ x₂ x₃ y₁ y₂ y₃ : K.Carrier) :
    det3 K x₁ x₂ x₃ y₁ y₂ y₃ y₁ y₂ y₃ = K.zero := by
  dsimp only [det3]
  rw [K.mul_comm y₃ y₂, fld_add_right_neg, fld_mul_zero,
      K.mul_comm y₃ y₁, fld_add_right_neg, fld_mul_zero, fld_neg_zero,
      K.mul_comm y₂ y₁, fld_add_right_neg, fld_mul_zero, K.zero_add, K.zero_add]

private theorem det3_alt12 (K : FieldData)
    (x₁ x₂ x₃ z₁ z₂ z₃ : K.Carrier) :
    det3 K x₁ x₂ x₃ x₁ x₂ x₃ z₁ z₂ z₃ = K.zero := by
  dsimp only [det3]
  rw [K.left_distrib, K.left_distrib, K.left_distrib,
      fld_mul_neg, fld_mul_neg, fld_mul_neg,
      fld_neg_add,
      show K.neg (K.neg (K.mul x₂ (K.mul x₃ z₁))) = K.mul x₂ (K.mul x₃ z₁) from
        ab_neg_neg (fieldAbGrp K) _]
  have h1 : K.mul x₁ (K.mul x₂ z₃) = K.mul x₂ (K.mul x₁ z₃) := fld_mul_left_comm K x₁ x₂ z₃
  have h2 : K.mul x₁ (K.mul x₃ z₂) = K.mul x₃ (K.mul x₁ z₂) := fld_mul_left_comm K x₁ x₃ z₂
  have h3 : K.mul x₂ (K.mul x₃ z₁) = K.mul x₃ (K.mul x₂ z₁) := fld_mul_left_comm K x₂ x₃ z₁
  rw [h1, h2, h3]
  have hcancel : ∀ p q r : K.Carrier,
      K.add (K.add p (K.neg q)) (K.add (K.add (K.neg p) r) (K.add q (K.neg r))) = K.zero := by
    intro p q r
    rw [fld_add4 K (K.neg p) r q (K.neg r),
        K.add_comm r (K.neg r), K.add_left_neg, fld_add_zero,
        fld_add4 K p (K.neg q) (K.neg p) q,
        fld_add_right_neg, K.add_left_neg, K.zero_add]
  exact hcancel _ _ _

private theorem det3_alt13 (K : FieldData)
    (x₁ x₂ x₃ y₁ y₂ y₃ : K.Carrier) :
    det3 K x₁ x₂ x₃ y₁ y₂ y₃ x₁ x₂ x₃ = K.zero := by
  dsimp only [det3]
  rw [K.left_distrib, K.left_distrib, K.left_distrib,
      fld_mul_neg, fld_mul_neg, fld_mul_neg,
      fld_neg_add,
      show K.neg (K.neg (K.mul x₂ (K.mul y₃ x₁))) = K.mul x₂ (K.mul y₃ x₁) from
        ab_neg_neg (fieldAbGrp K) _]
  have h1 : K.mul x₁ (K.mul y₂ x₃) = K.mul x₃ (K.mul y₂ x₁) := by
    rw [K.mul_comm y₂ x₃, fld_mul_left_comm K x₁ x₃ y₂, K.mul_comm y₂ x₁]
  have h2 : K.mul x₁ (K.mul y₃ x₂) = K.mul x₂ (K.mul y₃ x₁) := by
    rw [K.mul_comm y₃ x₂, fld_mul_left_comm K x₁ x₂ y₃, K.mul_comm y₃ x₁]
  have h3 : K.mul x₂ (K.mul y₁ x₃) = K.mul x₃ (K.mul y₁ x₂) := by
    rw [K.mul_comm y₁ x₃, fld_mul_left_comm K x₂ x₃ y₁, K.mul_comm y₁ x₂]
  rw [h1, h2, h3]
  have hcancel : ∀ p q r : K.Carrier,
      K.add (K.add p (K.neg q)) (K.add (K.add (K.neg r) q) (K.add r (K.neg p))) = K.zero := by
    intro p q r
    rw [fld_add4 K (K.neg r) q r (K.neg p),
        K.add_left_neg, K.zero_add,
        fld_add4 K p (K.neg q) q (K.neg p),
        K.add_comm p q, fld_add4 K q p (K.neg q) (K.neg p),
        fld_add_right_neg, fld_add_right_neg, K.zero_add]
  exact hcancel _ _ _

private theorem det3_combine (K : FieldData) (a b p₁ q₁ p₂ q₂ p₃ q₃ : K.Carrier) :
    K.add (K.add (K.mul a p₁) (K.mul b q₁))
      (K.add (K.neg (K.add (K.mul a p₂) (K.mul b q₂)))
             (K.add (K.mul a p₃) (K.mul b q₃))) =
    K.add (K.mul a (K.add p₁ (K.add (K.neg p₂) p₃)))
          (K.mul b (K.add q₁ (K.add (K.neg q₂) q₃))) := by
  rw [fld_neg_add,
      fld_add4 K (K.neg (K.mul a p₂)) (K.neg (K.mul b q₂)) (K.mul a p₃) (K.mul b q₃),
      fld_add4 K (K.mul a p₁) (K.mul b q₁) _ _,
      K.left_distrib a p₁, K.left_distrib a (K.neg p₂) p₃, fld_mul_neg,
      K.left_distrib b q₁, K.left_distrib b (K.neg q₂) q₃, fld_mul_neg]

private theorem det3_lin1 (K : FieldData) (a b : K.Carrier)
    (u₁ u₂ u₃ v₁ v₂ v₃ y₁ y₂ y₃ z₁ z₂ z₃ : K.Carrier) :
    det3 K (K.add (K.mul a u₁) (K.mul b v₁))
           (K.add (K.mul a u₂) (K.mul b v₂))
           (K.add (K.mul a u₃) (K.mul b v₃))
           y₁ y₂ y₃ z₁ z₂ z₃ =
    K.add (K.mul a (det3 K u₁ u₂ u₃ y₁ y₂ y₃ z₁ z₂ z₃))
          (K.mul b (det3 K v₁ v₂ v₃ y₁ y₂ y₃ z₁ z₂ z₃)) := by
  have h1 : ∀ u v m : K.Carrier,
      K.mul (K.add (K.mul a u) (K.mul b v)) m =
        K.add (K.mul a (K.mul u m)) (K.mul b (K.mul v m)) := by
    intro u v m
    rw [fld_right_distrib, K.mul_assoc, K.mul_assoc]
  dsimp only [det3]
  rw [h1 u₁ v₁, h1 u₂ v₂, h1 u₃ v₃]
  exact det3_combine K a b _ _ _ _ _ _

private theorem det3_lin2 (K : FieldData) (a b : K.Carrier)
    (x₁ x₂ x₃ u₁ u₂ u₃ v₁ v₂ v₃ z₁ z₂ z₃ : K.Carrier) :
    det3 K x₁ x₂ x₃
           (K.add (K.mul a u₁) (K.mul b v₁))
           (K.add (K.mul a u₂) (K.mul b v₂))
           (K.add (K.mul a u₃) (K.mul b v₃))
           z₁ z₂ z₃ =
    K.add (K.mul a (det3 K x₁ x₂ x₃ u₁ u₂ u₃ z₁ z₂ z₃))
          (K.mul b (det3 K x₁ x₂ x₃ v₁ v₂ v₃ z₁ z₂ z₃)) := by
  have hpair : ∀ x p₁ q₁ r₁ p₂ q₂ r₂ : K.Carrier,
      K.mul x (K.add (K.mul (K.add (K.mul a p₁) (K.mul b q₁)) r₁)
                     (K.neg (K.mul (K.add (K.mul a p₂) (K.mul b q₂)) r₂))) =
      K.add (K.mul a (K.mul x (K.add (K.mul p₁ r₁) (K.neg (K.mul p₂ r₂)))))
            (K.mul b (K.mul x (K.add (K.mul q₁ r₁) (K.neg (K.mul q₂ r₂))))) := by
    intro x p₁ q₁ r₁ p₂ q₂ r₂
    rw [fld_right_distrib, fld_right_distrib, fld_neg_add,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc,
        fld_add4,
        ← fld_mul_neg K a, ← fld_mul_neg K b,
        ← K.left_distrib a, ← K.left_distrib b,
        K.left_distrib x,
        fld_mul_left_comm K x a, fld_mul_left_comm K x b]
  dsimp only [det3]
  rw [hpair x₁, hpair x₂, hpair x₃]
  exact det3_combine K a b _ _ _ _ _ _

private theorem det3_lin3 (K : FieldData) (a b : K.Carrier)
    (x₁ x₂ x₃ y₁ y₂ y₃ u₁ u₂ u₃ v₁ v₂ v₃ : K.Carrier) :
    det3 K x₁ x₂ x₃ y₁ y₂ y₃
           (K.add (K.mul a u₁) (K.mul b v₁))
           (K.add (K.mul a u₂) (K.mul b v₂))
           (K.add (K.mul a u₃) (K.mul b v₃)) =
    K.add (K.mul a (det3 K x₁ x₂ x₃ y₁ y₂ y₃ u₁ u₂ u₃))
          (K.mul b (det3 K x₁ x₂ x₃ y₁ y₂ y₃ v₁ v₂ v₃)) := by
  have hpair : ∀ x y₁' u₁' v₁' y₂' u₂' v₂' : K.Carrier,
      K.mul x (K.add (K.mul y₁' (K.add (K.mul a u₁') (K.mul b v₁')))
                     (K.neg (K.mul y₂' (K.add (K.mul a u₂') (K.mul b v₂'))))) =
      K.add (K.mul a (K.mul x (K.add (K.mul y₁' u₁') (K.neg (K.mul y₂' u₂')))))
            (K.mul b (K.mul x (K.add (K.mul y₁' v₁') (K.neg (K.mul y₂' v₂'))))) := by
    intro x y₁' u₁' v₁' y₂' u₂' v₂'
    rw [K.left_distrib y₁', K.left_distrib y₂', fld_neg_add,
        fld_mul_left_comm K y₁' a, fld_mul_left_comm K y₁' b,
        fld_mul_left_comm K y₂' a, fld_mul_left_comm K y₂' b,
        fld_add4,
        ← fld_mul_neg K a, ← fld_mul_neg K b,
        ← K.left_distrib a, ← K.left_distrib b,
        K.left_distrib x,
        fld_mul_left_comm K x a, fld_mul_left_comm K x b]
  dsimp only [det3]
  rw [hpair x₁, hpair x₂, hpair x₃]
  exact det3_combine K a b _ _ _ _ _ _

private theorem det3_span2_zero (K : FieldData)
    (a₁ b₁ a₂ b₂ a₃ b₃ u₁ u₂ u₃ v₁ v₂ v₃ : K.Carrier) :
    det3 K (K.add (K.mul a₁ u₁) (K.mul b₁ v₁))
           (K.add (K.mul a₁ u₂) (K.mul b₁ v₂))
           (K.add (K.mul a₁ u₃) (K.mul b₁ v₃))
           (K.add (K.mul a₂ u₁) (K.mul b₂ v₁))
           (K.add (K.mul a₂ u₂) (K.mul b₂ v₂))
           (K.add (K.mul a₂ u₃) (K.mul b₂ v₃))
           (K.add (K.mul a₃ u₁) (K.mul b₃ v₁))
           (K.add (K.mul a₃ u₂) (K.mul b₃ v₂))
           (K.add (K.mul a₃ u₃) (K.mul b₃ v₃)) = K.zero := by
  rw [det3_lin1, det3_lin2, det3_lin2,
      det3_lin3, det3_lin3, det3_lin3, det3_lin3,
      det3_alt12, det3_alt12, det3_alt13, det3_alt23,
      det3_alt23, det3_alt13, det3_alt12, det3_alt12]
  simp only [fld_mul_zero, K.zero_add]

private def linPoly1 {K : FieldData} (c00 c10 c01 : K.Carrier) : BivPoly K :=
  ⟨fun i j => match i, j with
     | 0, 0 => c00
     | 1, 0 => c10
     | 0, 1 => c01
     | _, _ => K.zero,
   ⟨2, fun i j hij => by
     match i, j with
     | 0, 0 => omega
     | 1, 0 => omega
     | 0, 1 => omega
     | 0, _ + 2 => rfl
     | 1, _ + 1 => rfl
     | _ + 2, _ => rfl⟩⟩

private theorem part4_non_lci_witness (K : FieldData) :
    (∀ u v : BivPoly K, InFatIdeal u → InFatIdeal v →
      ¬ ∀ (w₁ w₂ w₃ : K.Carrier),
          ∃ (a b : K.Carrier),
            K.add (K.mul a (u.1 2 0)) (K.mul b (v.1 2 0)) = w₁ ∧
            K.add (K.mul a (u.1 1 1)) (K.mul b (v.1 1 1)) = w₂ ∧
            K.add (K.mul a (u.1 0 2)) (K.mul b (v.1 0 2)) = w₃) ∧
    (∀ p₁ p₂ p₃ : BivPoly K,
      InFatIdeal (fatGlobalLift p₁ p₂ p₃) ∧
      fatProj (fatGlobalLift p₁ p₂ p₃) = fatConormalMap p₁ p₂ p₃) ∧
    (∀ q : FatConormal K,
      ∃ p₁ p₂ p₃ : BivPoly K, fatConormalMap p₁ p₂ p₃ = q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v _ _ hspan
    rcases hspan K.one K.zero K.zero with ⟨a₁, b₁, h11, h12, h13⟩
    rcases hspan K.zero K.one K.zero with ⟨a₂, b₂, h21, h22, h23⟩
    rcases hspan K.zero K.zero K.one with ⟨a₃, b₃, h31, h32, h33⟩
    have hdet := det3_span2_zero K a₁ b₁ a₂ b₂ a₃ b₃
      (u.1 2 0) (u.1 1 1) (u.1 0 2) (v.1 2 0) (v.1 1 1) (v.1 0 2)
    rw [h11, h12, h13, h21, h22, h23, h31, h32, h33, det3_id] at hdet
    exact K.zero_ne_one hdet.symm
  · intro p₁ p₂ p₃
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · dsimp only [fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2]
      rw [K.zero_add, K.zero_add]
    · dsimp only [fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2]
      rw [K.zero_add, K.zero_add]
    · dsimp only [fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2]
      rw [K.zero_add, K.zero_add]
  · intro q
    refine ⟨linPoly1 q.c20 q.c30 q.c21,
            linPoly1 q.c11 K.zero q.c12,
            linPoly1 q.c02 K.zero q.c03, ?_⟩
    cases q with
    | mk c20 c11 c02 c30 c21 c12 c03 =>
      dsimp only [fatConormalMap, fatProj, fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2, linPoly1]
      congr 1 <;> simp only [K.zero_add, fld_add_zero]

-- ============================================================================
-- Section 6: Top-Level Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_6799.main :=
  ⟨part1_cech_obstruction,
   part2_p1_counterexample,
   part3_positive_resolutions,
   part4_non_lci_witness⟩
