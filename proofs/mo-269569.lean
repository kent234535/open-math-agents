import OMAStatements.S_mo_269569
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace OMA.S_mo_269569_Proof

open scoped unitInterval

/-!
## Section 1: Homeomorphism and Product Equivalences for `FundamentalGroup`
-/

/-- A homeomorphism induces a group isomorphism on fundamental groups. -/
private noncomputable def fundamentalGroupHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
  left_inv := by
    intro p
    induction p using Quotient.ind with
    | _ γ =>
      rw [FundamentalGroup.mapOfEq_apply]
      have hmap : Path.Homotopic.Quotient.map
          ((FundamentalGroup.map ⟨e, e.continuous⟩ x) ⟦γ⟧) ⟨e.symm, e.symm.continuous⟩ =
          ⟦(γ.map e.continuous).map e.symm.continuous⟧ := rfl
      rw [hmap]
      apply Quotient.sound
      have heq : ((γ.map e.continuous).map e.symm.continuous).cast
          (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = γ := by
        ext t
        exact e.symm_apply_apply (γ t)
      change Path.Homotopic (((γ.map e.continuous).map e.symm.continuous).cast _ _) γ
      rw [heq]
  right_inv := by
    intro p
    rw [FundamentalGroup.mapOfEq_apply]
    induction p using Quotient.ind with
    | _ γ =>
      have hcast : (Path.Homotopic.Quotient.map ⟦γ⟧ ⟨e.symm, e.symm.continuous⟩).cast
          (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm =
          ⟦(γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm⟧ :=
        rfl
      rw [hcast]
      apply Quotient.sound
      have heq : ((γ.map e.symm.continuous).cast
          (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm).map e.continuous = γ := by
        ext t
        exact e.apply_symm_apply (γ t)
      change Path.Homotopic _ γ
      dsimp only
      rw [heq]
  map_mul' := (FundamentalGroup.map ⟨e, e.continuous⟩ x).map_mul

/-- Pairing two paths into a path in the product space. -/
private def pathProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ x₁ : X} {y₀ y₁ : Y} (p : Path x₀ x₁) (q : Path y₀ y₁) :
    Path (x₀, y₀) (x₁, y₁) where
  toFun t := (p t, q t)
  continuous_toFun := p.continuous.prodMk q.continuous
  source' := Prod.ext p.source q.source
  target' := Prod.ext p.target q.target

/-- Pairing of homotopic paths is homotopic in the product space. -/
private lemma pathProd_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ x₁ : X} {y₀ y₁ : Y} {p₁ p₂ : Path x₀ x₁} {q₁ q₂ : Path y₀ y₁}
    (hp : Path.Homotopic p₁ p₂) (hq : Path.Homotopic q₁ q₂) :
    Path.Homotopic (pathProd p₁ q₁) (pathProd p₂ q₂) := by
  obtain ⟨Hp⟩ := hp
  obtain ⟨Hq⟩ := hq
  refine ⟨{
    toFun := fun st => (Hp st, Hq st)
    continuous_toFun := Hp.continuous.prodMk Hq.continuous
    map_zero_left := fun t => Prod.ext (Hp.map_zero_left t) (Hq.map_zero_left t)
    map_one_left := fun t => Prod.ext (Hp.map_one_left t) (Hq.map_one_left t)
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · exact Prod.ext (Hp.prop' s 0 (Or.inl rfl)) (Hq.prop' s 0 (Or.inl rfl))
      · exact Prod.ext (Hp.prop' s 1 (Or.inr rfl)) (Hq.prop' s 1 (Or.inr rfl))
  }⟩

/-- Fundamental group of a product space splits as the direct product of fundamental groups. -/
private noncomputable def fundamentalGroupProdEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun := MonoidHom.prod
    (FundamentalGroup.map ContinuousMap.fst (x, y))
    (FundamentalGroup.map ContinuousMap.snd (x, y))
  invFun pq := Quotient.liftOn₂ pq.1 pq.2
    (fun p q => ⟦pathProd p q⟧)
    (fun _ _ _ _ hp hq => Quotient.sound (pathProd_homotopic hp hq))
  left_inv := by
    intro p
    induction p using Quotient.ind with
    | _ γ =>
      change ⟦pathProd (γ.map continuous_fst) (γ.map continuous_snd)⟧ = ⟦γ⟧
      congr 1
  right_inv := by
    rintro ⟨p, q⟩
    induction p using Quotient.ind with
    | _ γ₁ =>
      induction q using Quotient.ind with
      | _ γ₂ =>
        apply Prod.ext
        · change ⟦(pathProd γ₁ γ₂).map continuous_fst⟧ = ⟦γ₁⟧
          congr 1
        · change ⟦(pathProd γ₁ γ₂).map continuous_snd⟧ = ⟦γ₂⟧
          congr 1
  map_mul' := (MonoidHom.prod
    (FundamentalGroup.map ContinuousMap.fst (x, y))
    (FundamentalGroup.map ContinuousMap.snd (x, y))).map_mul

/-!
## Section 2: Universal Countability of `FundamentalGroup U x` for Open `U ⊆ ℝ^n`
-/

/-- The straight-line segment between two points of `ℝ^n` lies inside `U`. -/
private def IsSegIn {n : ℕ} (U : Set (Fin n → ℝ)) (u v : Fin n → ℝ) : Prop :=
  ∀ t : I, (1 - (t : ℝ)) • u + (t : ℝ) • v ∈ U

/-- Straight-line path inside `U` between two points whose connecting segment lies in `U`. -/
private def segPath {n : ℕ} {U : Set (Fin n → ℝ)} (a b : U) (h : IsSegIn U a.1 b.1) :
    Path a b where
  toFun t := ⟨(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1, h t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  source' := by ext i; simp
  target' := by ext i; simp

/-- Reversing a straight-line segment is the symmetric path. -/
private lemma segPath_symm {n : ℕ} {U : Set (Fin n → ℝ)} (a b : U)
    (h₁ : IsSegIn U a.1 b.1) (h₂ : IsSegIn U b.1 a.1) :
    (segPath a b h₁).symm = segPath b a h₂ := by
  ext t i
  simp [segPath, Path.symm, add_comm]

/-- Any path inside an open ball `Metric.ball c ε ⊆ U` is homotopic to the straight-line path. -/
private lemma path_homotopic_segPath_of_ball {n : ℕ} {U : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {ε : ℝ} (hball : Metric.ball c ε ⊆ U)
    {a b : U} (p : Path a b) (hp : ∀ t : I, (p t).1 ∈ Metric.ball c ε)
    (hseg : IsSegIn U a.1 b.1) :
    Path.Homotopic p (segPath a b hseg) := by
  have hmem : ∀ s t : I,
      (1 - (s : ℝ)) • (p t).1 + (s : ℝ) • ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) ∈ U := by
    intro s t
    apply hball
    have ha : a.1 ∈ Metric.ball c ε := by simpa [p.source] using hp 0
    have hb : b.1 ∈ Metric.ball c ε := by simpa [p.target] using hp 1
    have hconv : Convex ℝ (Metric.ball c ε) := convex_ball c ε
    have hlin : (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ∈ Metric.ball c ε :=
      hconv ha hb (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    exact hconv (hp t) hlin (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))
  refine ⟨{
    toFun := fun st =>
      ⟨(1 - (st.1 : ℝ)) • (p st.2).1 + (st.1 : ℝ) • ((1 - (st.2 : ℝ)) • a.1 + (st.2 : ℝ) • b.1),
       hmem st.1 st.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hc1 : Continuous (fun st : I × I => (st.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc2 : Continuous (fun st : I × I => (st.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      have hcp : Continuous (fun st : I × I => (p st.2).1) :=
        continuous_subtype_val.comp (p.continuous.comp continuous_snd)
      exact ((continuous_const.sub hc1).smul hcp).add
        (hc1.smul (((continuous_const.sub hc2).smul continuous_const).add
          (hc2.smul continuous_const)))
    map_zero_left := fun t => by ext i; simp
    map_one_left := fun t => by ext i; simp [segPath]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · ext i; simp [p.source]; ring
      · ext i; simp [p.target]; ring
  }⟩

/-- First half of a path on `[0, 1/2]`. -/
private noncomputable def pathFirstHalf {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    Path a (p ⟨1 / 2, by norm_num, by norm_num⟩) where
  toFun t := p ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  continuous_toFun := p.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.div_const 2) _)
  source' := by simp [p.source]
  target' := rfl

/-- Second half of a path on `[1/2, 1]`. -/
private noncomputable def pathSecondHalf {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    Path (p ⟨1 / 2, by norm_num, by norm_num⟩) b where
  toFun t := p ⟨(1 + (t : ℝ)) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  continuous_toFun := p.continuous.comp
    (Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const 2) _)
  source' := by simp
  target' := by
    have h1 : (⟨(1 + ((1 : I) : ℝ)) / 2, by linarith [(1 : I).2.1], by linarith [(1 : I).2.2]⟩ : I) = 1 := by
      ext; norm_num
    rw [h1, p.target]

private lemma path_trans_halves_eq {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    (pathFirstHalf p).trans (pathSecondHalf p) = p := by
  ext t
  simp only [Path.trans_apply, pathFirstHalf, pathSecondHalf, Path.coe_mk_mk]
  split_ifs with ht
  · congr 1; ext; dsimp; ring
  · congr 1; ext; dsimp; ring

/-- Decode a finite list of rational interior vertices into a homotopy class of paths in `U`. -/
private noncomputable def decodeChain {n : ℕ} (U : Set (Fin n → ℝ)) :
    ∀ (a b : U), List (Fin n → ℚ) → Option (Path.Homotopic.Quotient a b)
  | a, b, [] =>
      letI := Classical.propDecidable
      if h : IsSegIn U a.1 b.1 then some ⟦segPath a b h⟧ else none
  | a, b, q :: l =>
      letI := Classical.propDecidable
      let qR : Fin n → ℝ := fun i => (q i : ℝ)
      if hq : qR ∈ U then
        if hseg : IsSegIn U a.1 qR then
          (decodeChain U ⟨qR, hq⟩ b l).map (fun rest =>
            Path.Homotopic.Quotient.trans ⟦segPath a ⟨qR, hq⟩ hseg⟧ rest)
        else none
      else none

/-- Concatenating two decoded rational chains yields the `trans` of their homotopy classes. -/
private lemma decodeChain_append {n : ℕ} (U : Set (Fin n → ℝ)) :
    ∀ (l₁ l₂ : List (Fin n → ℚ)) (a c : U) (q : Fin n → ℚ)
      (hq : (fun i => (q i : ℝ)) ∈ U)
      (γ₁ : Path.Homotopic.Quotient a ⟨fun i => (q i : ℝ), hq⟩)
      (γ₂ : Path.Homotopic.Quotient ⟨fun i => (q i : ℝ), hq⟩ c),
      decodeChain U a ⟨fun i => (q i : ℝ), hq⟩ l₁ = some γ₁ →
      decodeChain U ⟨fun i => (q i : ℝ), hq⟩ c l₂ = some γ₂ →
      decodeChain U a c (l₁ ++ q :: l₂) = some (γ₁.trans γ₂)
  | [], l₂, a, c, q, hq, γ₁, γ₂, h₁, h₂ => by
      simp only [List.nil_append, decodeChain] at h₁ ⊢
      split_ifs at h₁ with hseg
      · injection h₁ with hγ₁
        subst hγ₁
        simp only [dif_pos hq, dif_pos hseg, h₂, Option.map_some]
  | r :: l₁, l₂, a, c, q, hq, γ₁, γ₂, h₁, h₂ => by
      simp only [List.cons_append, decodeChain] at h₁ ⊢
      split_ifs at h₁ with hr hseg
      · cases hrest : decodeChain U ⟨fun i => (r i : ℝ), hr⟩ ⟨fun i => (q i : ℝ), hq⟩ l₁ with
        | none => simp [hrest] at h₁
        | some rest =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h₁
          subst h₁
          have ih := decodeChain_append U l₁ l₂ ⟨fun i => (r i : ℝ), hr⟩ c q hq
            rest γ₂ hrest h₂
          simp only [dif_pos hr, dif_pos hseg, ih, Option.map_some]
          congr 1
          exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

/-- Any point in `ℝ^n` can be approximated within `δ > 0` by a rational point. -/
private lemma exists_rat_dist_lt {n : ℕ} (v : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, dist (fun i => (q i : ℝ)) v < δ := by
  have hcoord : ∀ i : Fin n, ∃ r : ℚ, |(r : ℝ) - v i| < δ := by
    intro i
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right (v i) hδ)
    refine ⟨r, ?_⟩
    rw [abs_lt]
    constructor <;> linarith
  choose q hq using hcoord
  refine ⟨q, ?_⟩
  rw [dist_pi_lt_iff hδ]
  intro i
  simpa [Real.dist_eq] using hq i

/-- Base case (`k = 0`) of dyadic rational-chain approximation. -/
private lemma exists_decodeChain_base {n : ℕ} {U : Set (Fin n → ℝ)} {ε : ℝ} (hε : 0 < ε)
    {a b a' b' : U} (p : Path a b)
    (hball : ∀ t : I, Metric.ball (p t).1 ε ⊆ U)
    (hosc : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ 0 →
      dist (p s).1 (p t).1 < ε / 3)
    (ha' : dist a'.1 a.1 < ε / 3) (hb' : dist b'.1 b.1 < ε / 3) :
    ∃ (ha : IsSegIn U a'.1 a.1) (hb : IsSegIn U b.1 b'.1) (l : List (Fin n → ℚ)),
      decodeChain U a' b' l =
        some (Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.trans (⟦segPath a' a ha⟧ : Path.Homotopic.Quotient a' a) ⟦p⟧)
          (⟦segPath b b' hb⟧ : Path.Homotopic.Quotient b b')) := by
      have hB : Metric.ball (p 0).1 ε ⊆ U := hball 0
      have ha_eq : (p 0).1 = a.1 := congrArg Subtype.val p.source
      have hb_eq : (p 1).1 = b.1 := congrArg Subtype.val p.target
      have hconv : Convex ℝ (Metric.ball (p 0).1 ε) := convex_ball (p 0).1 ε
      have ha'_in : a'.1 ∈ Metric.ball (p 0).1 ε := by
        rw [Metric.mem_ball, ha_eq]; linarith
      have ha_in : a.1 ∈ Metric.ball (p 0).1 ε := by
        rw [Metric.mem_ball, ha_eq, dist_self]; exact hε
      have hp_in : ∀ t : I, (p t).1 ∈ Metric.ball (p 0).1 ε := by
        intro t
        rw [Metric.mem_ball]
        have hdist : |(t : ℝ) - (0 : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ 0 := by
          simp [abs_of_nonneg t.2.1, t.2.2]
        have := hosc t 0 hdist
        linarith
      have hb_in : b.1 ∈ Metric.ball (p 0).1 ε := by
        rw [← hb_eq]; exact hp_in 1
      have hb'_in : b'.1 ∈ Metric.ball (p 0).1 ε := by
        rw [Metric.mem_ball]
        have h1 : dist b'.1 (p 1).1 < ε / 3 := by rw [hb_eq]; exact hb'
        have h2 : dist (p 1).1 (p 0).1 < ε / 3 := by
          apply hosc 1 0
          simp
        linarith [dist_triangle b'.1 (p 1).1 (p 0).1]
      have ha_seg : IsSegIn U a'.1 a.1 := fun t =>
        hB (hconv ha'_in ha_in (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)))
      have hb_seg : IsSegIn U b.1 b'.1 := fun t =>
        hB (hconv hb_in hb'_in (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)))
      have hab_seg : IsSegIn U a'.1 b'.1 := fun t =>
        hB (hconv ha'_in hb'_in (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)))
      refine ⟨ha_seg, hb_seg, [], ?_⟩
      simp only [decodeChain, dif_pos hab_seg]
      congr 1
      symm
      apply Quotient.sound
      apply path_homotopic_segPath_of_ball hB ((segPath a' a ha_seg).trans p |>.trans (segPath b b' hb_seg))
      intro t
      simp only [Path.trans_apply]
      split_ifs
      · exact hconv ha'_in ha_in (sub_nonneg.mpr (Set.Icc.coe_le_one _))
          (Set.Icc.coe_nonneg _) (sub_add_cancel 1 _)
      · exact hp_in _
      · exact hconv hb_in hb'_in (sub_nonneg.mpr (Set.Icc.coe_le_one _))
          (Set.Icc.coe_nonneg _) (sub_add_cancel 1 _)
/-- Cancelling an intermediate round-trip in a concatenation of homotopy classes. -/
private lemma quotient_trans_cancel_mid {X : Type*} [TopologicalSpace X]
    {a' a m q b b' : X}
    (gA : Path.Homotopic.Quotient a' a) (gL : Path.Homotopic.Quotient a m)
    (gM1 : Path.Homotopic.Quotient m q) (gM2 : Path.Homotopic.Quotient q m)
    (gR : Path.Homotopic.Quotient m b) (gB : Path.Homotopic.Quotient b b')
    (gp : Path.Homotopic.Quotient a b)
    (hcancel : gM1.trans gM2 = Path.Homotopic.Quotient.refl m)
    (htr : gL.trans gR = gp) :
    ((gA.trans gL).trans gM1).trans ((gM2.trans gR).trans gB) = (gA.trans gp).trans gB := by
  calc
    ((gA.trans gL).trans gM1).trans ((gM2.trans gR).trans gB)
      = ((gA.trans gL).trans ((gM1.trans gM2).trans gR)).trans gB := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = ((gA.trans gL).trans ((Path.Homotopic.Quotient.refl m).trans gR)).trans gB := by
          rw [hcancel]
    _ = ((gA.trans gL).trans gR).trans gB := by
          rw [Path.Homotopic.Quotient.refl_trans]
    _ = (gA.trans (gL.trans gR)).trans gB := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = (gA.trans gp).trans gB := by
          rw [htr]

/-- Dyadic rational-chain approximation of any path with bounded oscillation on `1 / 2^k` blocks. -/
private lemma exists_decodeChain_of_dyadic {n : ℕ} {U : Set (Fin n → ℝ)} {ε : ℝ} (hε : 0 < ε) :
    ∀ (k : ℕ) {a b a' b' : U} (p : Path a b),
      (∀ t : I, Metric.ball (p t).1 ε ⊆ U) →
      (∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ k →
        dist (p s).1 (p t).1 < ε / 3) →
      dist a'.1 a.1 < ε / 3 →
      dist b'.1 b.1 < ε / 3 →
      ∃ (ha : IsSegIn U a'.1 a.1) (hb : IsSegIn U b.1 b'.1) (l : List (Fin n → ℚ)),
        decodeChain U a' b' l =
          some (Path.Homotopic.Quotient.trans
            (Path.Homotopic.Quotient.trans (⟦segPath a' a ha⟧ : Path.Homotopic.Quotient a' a) ⟦p⟧)
            (⟦segPath b b' hb⟧ : Path.Homotopic.Quotient b b')) := by
  intro k
  induction k with
  | zero =>
      intro a b a' b' p hball hosc ha' hb'
      exact exists_decodeChain_base hε p hball hosc ha' hb'
  | succ k ih =>
      intro a b a' b' p hball hosc ha' hb'
      let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
      obtain ⟨q, hq_dist⟩ := exists_rat_dist_lt (p mid).1 (by linarith : 0 < ε / 3)
      have hq_mem : (fun i => (q i : ℝ)) ∈ U :=
        hball mid (by rw [Metric.mem_ball]; linarith)
      let qU : U := ⟨fun i => (q i : ℝ), hq_mem⟩
      have hballL : ∀ t : I, Metric.ball ((pathFirstHalf p) t).1 ε ⊆ U :=
        fun t => hball _
      have hballR : ∀ t : I, Metric.ball ((pathSecondHalf p) t).1 ε ⊆ U :=
        fun t => hball _
      have hoscL : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ k →
          dist ((pathFirstHalf p) s).1 ((pathFirstHalf p) t).1 < ε / 3 := by
        intro s t hst
        apply hosc
        have hdiv : |((s : ℝ) / 2) - ((t : ℝ) / 2)| = |(s : ℝ) - (t : ℝ)| / 2 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hdiv, pow_succ, ← div_div]
        linarith
      have hoscR : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ k →
          dist ((pathSecondHalf p) s).1 ((pathSecondHalf p) t).1 < ε / 3 := by
        intro s t hst
        apply hosc
        have hdiv : |((1 + (s : ℝ)) / 2) - ((1 + (t : ℝ)) / 2)| = |(s : ℝ) - (t : ℝ)| / 2 := by
          have : (1 + (s : ℝ)) / 2 - (1 + (t : ℝ)) / 2 = ((s : ℝ) - (t : ℝ)) / 2 := by ring
          rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hdiv, pow_succ, ← div_div]
        linarith
      obtain ⟨haL, hmqL, lL, hL⟩ :=
        ih (a' := a') (b' := qU) (pathFirstHalf p) hballL hoscL ha' hq_dist
      obtain ⟨hqmR, hbR, lR, hR⟩ :=
        ih (a' := qU) (b' := b') (pathSecondHalf p) hballR hoscR hq_dist hb'
      refine ⟨haL, hbR, lL ++ q :: lR, ?_⟩
      have happ := decodeChain_append U lL lR a' b' q hq_mem _ _ hL hR
      rw [happ]
      congr 1
      have hcancel : Path.Homotopic.Quotient.trans
          (⟦segPath (p mid) qU hmqL⟧ : Path.Homotopic.Quotient (p mid) qU)
          (⟦segPath qU (p mid) hqmR⟧ : Path.Homotopic.Quotient qU (p mid)) =
          Path.Homotopic.Quotient.refl (p mid) := by
        rw [← segPath_symm (p mid) qU hmqL hqmR]
        exact Quotient.sound (Path.Homotopic.trans_symm _)
      have htr : Path.Homotopic.Quotient.trans
          (⟦pathFirstHalf p⟧ : Path.Homotopic.Quotient a (p mid))
          (⟦pathSecondHalf p⟧ : Path.Homotopic.Quotient (p mid) b) =
          (⟦p⟧ : Path.Homotopic.Quotient a b) := by
        change ⟦(pathFirstHalf p).trans (pathSecondHalf p)⟧ = ⟦p⟧
        rw [path_trans_halves_eq]
      exact quotient_trans_cancel_mid _ _ _ _ _ _ _ hcancel htr

/-- Compact image of a path in an open set `U ⊆ ℝ^n` has a uniform positive ball radius in `U`. -/
private lemma exists_uniform_ball_of_path {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {x : U} (p : Path x x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : I, Metric.ball (p t).1 ε ⊆ U := by
  have hcover : ∀ t : I, ∃ r : ℝ, 0 < r ∧ Metric.ball (p t).1 r ⊆ U :=
    fun t => Metric.isOpen_iff.mp hU (p t).1 (p t).2
  choose r hr_pos hr_sub using hcover
  have hopen : ∀ t : I, IsOpen {s : I | dist (p s).1 (p t).1 < r t / 2} := fun t =>
    isOpen_lt ((continuous_subtype_val.comp p.continuous).dist continuous_const) continuous_const
  have hmem : (Set.univ : Set I) ⊆ ⋃ t : I, {s : I | dist (p s).1 (p t).1 < r t / 2} := by
    intro s _
    exact Set.mem_iUnion.mpr ⟨s, by simp [hr_pos s]⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hopen hmem
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have := hF (Set.mem_univ (0 : I))
    simp [hempty] at this
  refine ⟨F.inf' hFne (fun t => r t / 2), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro t _
    linarith [hr_pos t]
  · intro s y hy
    have hs := hF (Set.mem_univ s)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hs
    obtain ⟨t, htF, hst⟩ := hs
    apply hr_sub t
    rw [Metric.mem_ball] at hy ⊢
    have hinf : F.inf' hFne (fun u => r u / 2) ≤ r t / 2 := Finset.inf'_le _ htF
    linarith [dist_triangle y (p s).1 (p t).1]

/-- Universal countability: `FundamentalGroup U x` is countable for every open `U ⊆ ℝ^n`. -/
private theorem countable_fundamentalGroup_open_rn (n : ℕ) (U : Set (Fin n → ℝ))
    (hU : IsOpen U) (x : U) : Countable (FundamentalGroup U x) := by
  let decode : List (Fin n → ℚ) → FundamentalGroup U x :=
    fun l => (decodeChain U x x l).getD ⟦Path.refl x⟧
  have hsurj : Function.Surjective decode := by
    intro γ
    induction γ using Quotient.ind with
    | _ p =>
      obtain ⟨ε, hε, hball⟩ := exists_uniform_ball_of_path hU p
      have huc : UniformContinuous (fun t : I => (p t).1) :=
        CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp p.continuous)
      rw [Metric.uniformContinuous_iff] at huc
      obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / 3) (by linarith)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      have hosc : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ k →
          dist (p s).1 (p t).1 < ε / 3 := by
        intro s t hst
        apply hδ_bound
        rw [Subtype.dist_eq, Real.dist_eq]
        have hpow : (1 : ℝ) / (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]
        linarith
      obtain ⟨ha, hb, l, hl⟩ := exists_decodeChain_of_dyadic hε k (a' := x) (b' := x) p hball hosc
        (by rw [dist_self]; linarith) (by rw [dist_self]; linarith)
      refine ⟨l, ?_⟩
      change (decodeChain U x x l).getD ⟦Path.refl x⟧ = ⟦p⟧
      rw [hl]
      dsimp only [Option.getD]
      have hseg_refl : ∀ h : IsSegIn U x.1 x.1, segPath x x h = Path.refl x := by
        intro h
        ext t i
        simp [segPath]
        ring
      rw [hseg_refl ha]
      let hp_q : Path.Homotopic.Quotient x x := ⟦p⟧
      change ((Path.Homotopic.Quotient.refl x).trans hp_q).trans
        (Path.Homotopic.Quotient.refl x) = hp_q
      rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  exact hsurj.countable

/-!
## Section 3: `π₁(ℂ \ {0}, 1) ≃* Multiplicative ℤ` via Path Lifting of `Complex.exp`
-/

/-- The basepoint `1` in `ℂ \ {0}`. -/
private def puncturedOne : {z : ℂ // z ≠ 0} := ⟨1, one_ne_zero⟩

/-- Any complex number `w` with `‖w - 1‖ < 1` lies in `Complex.slitPlane`. -/
private lemma mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)
  have := (abs_lt.mp (lt_of_le_of_lt hre hw)).1
  linarith

/-- Dyadic path lifting for `Complex.exp : ℂ → ℂ \ {0}`. -/
private lemma exists_exp_lift_of_dyadic :
    ∀ (k : ℕ) (f : I → {z : ℂ // z ≠ 0}), Continuous f →
      (∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ k →
        ‖(f t).1 - (f s).1‖ < ‖(f s).1‖) →
      ∀ c₀ : ℂ, Complex.exp c₀ = (f 0).1 →
      ∃ g : I → ℂ, Continuous g ∧ g 0 = c₀ ∧ ∀ t : I, Complex.exp (g t) = (f t).1
  | 0, f, hf, hosc, c₀, hc₀ => by
      let g : I → ℂ := fun t => c₀ + Complex.log ((f t).1 / (f 0).1)
      have hdiv_slit : ∀ t : I, (f t).1 / (f 0).1 ∈ Complex.slitPlane := by
        intro t
        apply mem_slitPlane_of_norm_sub_one_lt_one
        have hf0 : (f 0).1 ≠ 0 := (f 0).2
        have hsub : (f t).1 / (f 0).1 - 1 = ((f t).1 - (f 0).1) / (f 0).1 := by
          field_simp [hf0]
        rw [hsub, norm_div, div_lt_one (norm_pos_iff.mpr hf0)]
        apply hosc 0 t
        simp [abs_of_nonneg t.2.1, t.2.2]
      refine ⟨g, ?_, ?_, ?_⟩
      · refine continuous_const.add ?_
        rw [continuous_iff_continuousAt]
        intro t
        have hdiv_cont : Continuous (fun u : I => (f u).1 / (f 0).1) :=
          (continuous_subtype_val.comp hf).div_const (f 0).1
        exact ContinuousAt.comp (g := Complex.log) (f := fun u : I => (f u).1 / (f 0).1)
          (continuousAt_clog (hdiv_slit t)) hdiv_cont.continuousAt
      · simp [g, div_self (f 0).2]
      · intro t
        simp only [g, Complex.exp_add, hc₀]
        have hne : (f t).1 / (f 0).1 ≠ 0 := div_ne_zero (f t).2 (f 0).2
        rw [Complex.exp_log hne, mul_div_cancel₀ _ (f 0).2]
  | k + 1, f, hf, hosc, c₀, hc₀ => by
      let fL : I → {z : ℂ // z ≠ 0} :=
        fun t => f ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      let fR : I → {z : ℂ // z ≠ 0} :=
        fun t => f ⟨(1 + (t : ℝ)) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      have hfL : Continuous fL := hf.comp
        (Continuous.subtype_mk (continuous_subtype_val.div_const 2) _)
      have hfR : Continuous fR := hf.comp
        (Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const 2) _)
      have hoscL : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ k →
          ‖(fL t).1 - (fL s).1‖ < ‖(fL s).1‖ := by
        intro s t hst
        apply hosc
        have hdiv : |((s : ℝ) / 2) - ((t : ℝ) / 2)| = |(s : ℝ) - (t : ℝ)| / 2 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hdiv, pow_succ, ← div_div]
        linarith
      have hoscR : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ k →
          ‖(fR t).1 - (fR s).1‖ < ‖(fR s).1‖ := by
        intro s t hst
        apply hosc
        have hdiv : |((1 + (s : ℝ)) / 2) - ((1 + (t : ℝ)) / 2)| = |(s : ℝ) - (t : ℝ)| / 2 := by
          have : (1 + (s : ℝ)) / 2 - (1 + (t : ℝ)) / 2 = ((s : ℝ) - (t : ℝ)) / 2 := by ring
          rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hdiv, pow_succ, ← div_div]
        linarith
      have hc0L : Complex.exp c₀ = (fL 0).1 := by
        have h0 : (⟨(0 : ℝ) / 2, by norm_num, by norm_num⟩ : I) = 0 := by ext; norm_num
        simpa [fL, h0] using hc₀
      obtain ⟨gL, hgL_cont, hgL0, hgL_exp⟩ := exists_exp_lift_of_dyadic k fL hfL hoscL c₀ hc0L
      have hc1R : Complex.exp (gL 1) = (fR 0).1 := by
        have h1 : (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : I) =
            ⟨(1 + (0 : ℝ)) / 2, by norm_num, by norm_num⟩ := by ext; norm_num
        simpa [fL, fR, h1] using hgL_exp 1
      obtain ⟨gR, hgR_cont, hgR0, hgR_exp⟩ := exists_exp_lift_of_dyadic k fR hfR hoscR (gL 1) hc1R
      let pL : Path c₀ (gL 1) := ⟨⟨gL, hgL_cont⟩, hgL0, rfl⟩
      let pR : Path (gL 1) (gR 1) := ⟨⟨gR, hgR_cont⟩, hgR0, rfl⟩
      let p := pL.trans pR
      refine ⟨p, p.continuous, p.source, ?_⟩
      intro t
      simp only [p, Path.trans_apply, pL, pR, Path.coe_mk_mk]
      split_ifs with ht
      · rw [hgL_exp]
        change (f ⟨(2 * (t : ℝ)) / 2, _⟩).1 = (f t).1
        congr 2; ext; dsimp; ring
      · rw [hgR_exp]
        change (f ⟨(1 + (2 * (t : ℝ) - 1)) / 2, _⟩).1 = (f t).1
        congr 2; ext; dsimp; ring

/-- Every continuous path `I → ℂ \ {0}` starting at `1` lifts uniquely to a continuous path
in `ℂ` starting at `0`. -/
private lemma exists_exp_lift (f : I → {z : ℂ // z ≠ 0}) (hf : Continuous f)
    (hf0 : f 0 = puncturedOne) :
    ∃ g : I → ℂ, Continuous g ∧ g 0 = 0 ∧ ∀ t : I, Complex.exp (g t) = (f t).1 := by
  have hnorm_cont : Continuous (fun t : I => ‖(f t).1‖) :=
    continuous_norm.comp (continuous_subtype_val.comp hf)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hnorm_cont.continuousOn
  have hm_pos : 0 < ‖(f t₀).1‖ := norm_pos_iff.mpr (f t₀).2
  have huc : UniformContinuous (fun t : I => (f t).1) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp hf)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc ‖(f t₀).1‖ hm_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  apply exists_exp_lift_of_dyadic k f hf
  · intro s t hst
    have hlt : dist (f t).1 (f s).1 < ‖(f t₀).1‖ := by
      apply hδ_bound
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      have hpow : (1 : ℝ) / (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]
      linarith
    have hle : ‖(f t₀).1‖ ≤ ‖(f s).1‖ := ht₀ (Set.mem_univ s)
    rw [dist_eq_norm] at hlt
    linarith
  · simp [hf0, puncturedOne]

/-- Uniqueness of continuous lifts along `Complex.exp` on `I`. -/
private lemma exp_lift_unique {g₁ g₂ : I → ℂ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (h0 : g₁ 0 = g₂ 0) (hexp : ∀ t : I, Complex.exp (g₁ t) = Complex.exp (g₂ t)) :
    g₁ = g₂ := by
  exact Complex.isCoveringMap_exp.eq_of_comp_eq h₁ h₂ (by ext t; exact hexp t) (a := 0) h0

/-- Chosen continuous lift of a loop at `1` in `ℂ \ {0}` starting at `0`. -/
private noncomputable def loopLift (p : Path puncturedOne puncturedOne) : I → ℂ :=
  (exists_exp_lift p p.continuous p.source).choose

private lemma loopLift_continuous (p : Path puncturedOne puncturedOne) :
    Continuous (loopLift p) :=
  (exists_exp_lift p p.continuous p.source).choose_spec.1

private lemma loopLift_zero (p : Path puncturedOne puncturedOne) :
    loopLift p 0 = 0 :=
  (exists_exp_lift p p.continuous p.source).choose_spec.2.1

private lemma loopLift_exp (p : Path puncturedOne puncturedOne) (t : I) :
    Complex.exp (loopLift p t) = (p t).1 :=
  (exists_exp_lift p p.continuous p.source).choose_spec.2.2 t

/-- Homotopic loops at `1` in `ℂ \ {0}` have lifts with the same endpoint at `1`. -/
private lemma loopLift_one_eq_of_homotopic {p q : Path puncturedOne puncturedOne}
    (hpq : Path.Homotopic p q) : loopLift p 1 = loopLift q 1 := by
  obtain ⟨H⟩ := hpq
  have hH0 : ∀ s : I, H (s, 0) = puncturedOne := fun s =>
    (H.prop' s 0 (Or.inl rfl)).trans p.source
  have hH1 : ∀ s : I, H (s, 1) = puncturedOne := fun s =>
    (H.prop' s 1 (Or.inr rfl)).trans p.target
  let slice (s : I) : Path puncturedOne puncturedOne := {
    toFun := fun t => H (s, t)
    continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
    source' := hH0 s
    target' := hH1 s
  }
  have hnorm_cont : Continuous (fun st : I × I => ‖(H st).1‖) :=
    continuous_norm.comp (continuous_subtype_val.comp H.continuous)
  obtain ⟨st₀, _, hst₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hnorm_cont.continuousOn
  have hm_pos : 0 < ‖(H st₀).1‖ := norm_pos_iff.mpr (H st₀).2
  have huc : UniformContinuous (fun st : I × I => (H st).1) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp H.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc ‖(H st₀).1‖ hm_pos
  have hloc : IsLocallyConstant (fun s : I => loopLift (slice s) 1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have hslit : ∀ t : I, (H (s, t)).1 / (H (s₀, t)).1 ∈ Complex.slitPlane := by
      intro t
      apply mem_slitPlane_of_norm_sub_one_lt_one
      have hne : (H (s₀, t)).1 ≠ 0 := (H (s₀, t)).2
      have hsub : (H (s, t)).1 / (H (s₀, t)).1 - 1 =
          ((H (s, t)).1 - (H (s₀, t)).1) / (H (s₀, t)).1 := by field_simp [hne]
      rw [hsub, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
      have hdist : dist (s, t) (s₀, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact Metric.mem_ball.mp hs
      have hlt := hδ_bound hdist
      rw [dist_eq_norm] at hlt
      exact lt_of_lt_of_le hlt (hst₀ (Set.mem_univ (s₀, t)))
    let g : I → ℂ := fun t => loopLift (slice s₀) t + Complex.log ((H (s, t)).1 / (H (s₀, t)).1)
    have hg_cont : Continuous g := by
      refine (loopLift_continuous (slice s₀)).add ?_
      rw [continuous_iff_continuousAt]
      intro t
      have hdiv_cont : Continuous (fun u : I => (H (s, u)).1 / (H (s₀, u)).1) :=
        (continuous_subtype_val.comp (slice s).continuous).div
          (continuous_subtype_val.comp (slice s₀).continuous)
          (fun u => (slice s₀ u).2)
      exact ContinuousAt.comp (g := Complex.log) (f := fun u : I => (H (s, u)).1 / (H (s₀, u)).1)
        (continuousAt_clog (hslit t)) hdiv_cont.continuousAt
    have hg0 : g 0 = 0 := by
      simp [g, loopLift_zero, hH0 s, hH0 s₀, puncturedOne]
    have hg_exp : ∀ t : I, Complex.exp (g t) = (slice s t).1 := by
      intro t
      simp only [g, Complex.exp_add, loopLift_exp]
      have hne : (H (s, t)).1 / (H (s₀, t)).1 ≠ 0 := div_ne_zero (H (s, t)).2 (H (s₀, t)).2
      rw [Complex.exp_log hne]
      exact mul_div_cancel₀ _ (H (s₀, t)).2
    have huniq : loopLift (slice s) = g :=
      exp_lift_unique (loopLift_continuous (slice s)) hg_cont
        (by rw [loopLift_zero, hg0]) (fun t => by rw [loopLift_exp, hg_exp])
    rw [huniq]
    simp [g, hH1 s, hH1 s₀, puncturedOne]
  have h01 : loopLift (slice 0) 1 = loopLift (slice 1) 1 :=
    hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)
  have hsp : slice 0 = p := by ext t; exact congrArg Subtype.val (H.map_zero_left t)
  have hsq : slice 1 = q := by ext t; exact congrArg Subtype.val (H.map_one_left t)
  simpa [hsp, hsq] using h01

private lemma loopLift_exp_one (p : Path puncturedOne puncturedOne) :
    Complex.exp (loopLift p 1) = 1 :=
  (loopLift_exp p 1).trans (congrArg Subtype.val p.target)

/-- Winding number of a loop at `1` in `ℂ \ {0}` as an element of `ℤ`. -/
private noncomputable def loopWinding (p : Path puncturedOne puncturedOne) : ℤ :=
  (Complex.exp_eq_one_iff.mp (loopLift_exp_one p)).choose

private lemma loopLift_one_eq_winding (p : Path puncturedOne puncturedOne) :
    loopLift p 1 = (loopWinding p : ℂ) * (2 * Real.pi * Complex.I) :=
  (Complex.exp_eq_one_iff.mp (loopLift_exp_one p)).choose_spec

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero

/-- Fundamental group of `ℂ \ {0}` at `1` is isomorphic to `Multiplicative ℤ`. -/
private noncomputable def fundamentalGroupPuncturedComplex :
    FundamentalGroup {z : ℂ // z ≠ 0} puncturedOne ≃* Multiplicative ℤ := by
  let toFun : FundamentalGroup {z : ℂ // z ≠ 0} puncturedOne → Multiplicative ℤ :=
    Quotient.lift (fun p => Multiplicative.ofAdd (loopWinding p)) (fun p q hpq => by
      congr 1
      have h1 := loopLift_one_eq_of_homotopic hpq
      rw [loopLift_one_eq_winding p, loopLift_one_eq_winding q] at h1
      exact Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero h1))
  let toHom : FundamentalGroup {z : ℂ // z ≠ 0} puncturedOne →* Multiplicative ℤ := {
    toFun := toFun
    map_one' := by
      change Multiplicative.ofAdd (loopWinding (Path.refl puncturedOne)) = 1
      have huniq : loopLift (Path.refl puncturedOne) = fun _ => 0 :=
        exp_lift_unique (loopLift_continuous _) continuous_const (loopLift_zero _)
          (fun t => by rw [loopLift_exp, Complex.exp_zero]; rfl)
      have h1 : (loopWinding (Path.refl puncturedOne) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
        rw [← loopLift_one_eq_winding, huniq]
      have hz : loopWinding (Path.refl puncturedOne) = 0 :=
        Int.cast_injective (by simpa using mul_right_cancel₀ two_pi_I_ne_zero (by simpa using h1))
      simp [hz]
    map_mul' := fun x y => by
      induction x using Quotient.ind with
      | _ p =>
        induction y using Quotient.ind with
        | _ q =>
          change Multiplicative.ofAdd (loopWinding (q.trans p)) =
            Multiplicative.ofAdd (loopWinding p) * Multiplicative.ofAdd (loopWinding q)
          rw [← ofAdd_add, add_comm]
          congr 1
          let gq : Path (0 : ℂ) (loopLift q 1) :=
            ⟨⟨loopLift q, loopLift_continuous q⟩, loopLift_zero q, rfl⟩
          let gp : Path (loopLift q 1) (loopLift q 1 + loopLift p 1) :=
            ⟨⟨fun t => loopLift q 1 + loopLift p t,
              continuous_const.add (loopLift_continuous p)⟩,
              by simp [loopLift_zero], rfl⟩
          let g := gq.trans gp
          have huniq : loopLift (q.trans p) = g := by
            apply exp_lift_unique (loopLift_continuous (q.trans p)) g.continuous
              (by rw [loopLift_zero, g.source])
            intro t
            rw [loopLift_exp]
            simp only [Path.trans_apply, g, gq, gp, Path.coe_mk_mk]
            split_ifs
            · exact (loopLift_exp q _).symm
            · rw [Complex.exp_add, loopLift_exp_one q, one_mul, loopLift_exp p _]
          have h1 : loopLift (q.trans p) 1 = loopLift q 1 + loopLift p 1 := by
            rw [huniq]; exact g.target
          rw [loopLift_one_eq_winding, loopLift_one_eq_winding, loopLift_one_eq_winding,
            ← add_mul, ← Int.cast_add] at h1
          exact Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero h1)
  }
  refine MulEquiv.ofBijective toHom ⟨?_, ?_⟩
  · intro x y hxy
    have hmul : toHom (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have htriv : x * y⁻¹ = 1 := by
      generalize hxy' : x * y⁻¹ = z at hmul ⊢
      induction z using Quotient.ind with
      | _ p =>
        have hw : loopWinding p = 0 := by
          have : Multiplicative.ofAdd (loopWinding p) = Multiplicative.ofAdd (0 : ℤ) := hmul
          exact Multiplicative.ofAdd.injective this
        have hg1 : loopLift p 1 = 0 := by rw [loopLift_one_eq_winding, hw]; simp
        let g : Path (0 : ℂ) 0 := ⟨⟨loopLift p, loopLift_continuous p⟩, loopLift_zero p, hg1⟩
        have hhom : Path.Homotopic g (Path.refl 0) :=
          SimplyConnectedSpace.paths_homotopic g (Path.refl 0)
        obtain ⟨H⟩ := hhom
        apply Quotient.sound
        refine ⟨{
          toFun := fun st => ⟨Complex.exp (H st), Complex.exp_ne_zero _⟩
          continuous_toFun :=
            Continuous.subtype_mk (Complex.continuous_exp.comp H.continuous) _
          map_zero_left := fun t => by
            ext
            have h0 : H (0, t) = loopLift p t := H.map_zero_left t
            change Complex.exp (H (0, t)) = (p t).1
            rw [h0, loopLift_exp p t]
          map_one_left := fun t => by
            ext
            have h1 : H (1, t) = 0 := H.map_one_left t
            change Complex.exp (H (1, t)) = 1
            rw [h1, Complex.exp_zero]
          prop' := fun s t ht => by
            rcases ht with rfl | rfl
            · ext
              have h0 : H (s, 0) = 0 := (H.prop' s 0 (Or.inl rfl)).trans g.source
              change Complex.exp (H (s, 0)) = (p 0).1
              rw [h0, Complex.exp_zero, congrArg Subtype.val p.source]
              rfl
            · ext
              have h1 : H (s, 1) = 0 := (H.prop' s 1 (Or.inr rfl)).trans g.target
              change Complex.exp (H (s, 1)) = (p 1).1
              rw [h1, Complex.exp_zero, congrArg Subtype.val p.target]
              rfl
        }⟩
    exact eq_of_mul_inv_eq_one htriv
  · intro m
    let k : ℤ := Multiplicative.toAdd m
    let c : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
    let γ : Path puncturedOne puncturedOne := {
      toFun := fun t => ⟨Complex.exp ((t : ℝ) * c), Complex.exp_ne_zero _⟩
      continuous_toFun := Continuous.subtype_mk (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)) _
      source' := by ext; simp [puncturedOne]
      target' := by
        ext
        change Complex.exp ((1 : ℝ) * c) = 1
        rw [Complex.ofReal_one, one_mul]
        exact Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩
    }
    refine ⟨⟦γ⟧, ?_⟩
    have huniq : loopLift γ = fun t : I => (t : ℝ) * c := by
      apply exp_lift_unique (loopLift_continuous γ)
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
        (by rw [loopLift_zero]; simp)
      intro t
      exact loopLift_exp γ t
    have h1 : (loopWinding γ : ℂ) * (2 * Real.pi * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← loopLift_one_eq_winding, huniq]; simp [c]
    have hw : loopWinding γ = k :=
      Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero h1)
    change Multiplicative.ofAdd (loopWinding γ) = m
    simp [hw, k]

/-!
## Section 4: Geometric Homeomorphisms and Assembly of `OMA.solution`
-/

/-- Homeomorphism between `U × ℝ` and the open cylinder `{(v, t) | v ∈ U} ⊆ ℝ^(n+1)`. -/
private def openCylinderHomeomorph {n : ℕ} (U : Set (Fin n → ℝ)) :
    U × ℝ ≃ₜ {v : Fin (n + 1) → ℝ | (fun i => v i.castSucc) ∈ U} where
  toFun p := ⟨Fin.snoc (α := fun _ => ℝ) p.1.1 p.2, by
    change (fun i : Fin n => Fin.snoc (α := fun _ => ℝ) p.1.1 p.2 i.castSucc) ∈ U
    simp [Fin.snoc_castSucc, p.1.2]⟩
  invFun w := (⟨fun i => w.1 i.castSucc, w.2⟩, w.1 (Fin.last n))
  left_inv p := by
    apply Prod.ext
    · ext i; simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv w := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.snoc_castSucc]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      exact continuous_snd
    · intro j
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := Continuous.prodMk
    (Continuous.subtype_mk (continuous_pi fun i =>
      (continuous_apply i.castSucc).comp continuous_subtype_val) _)
    ((continuous_apply (Fin.last n)).comp continuous_subtype_val)

/-- Homeomorphism between `U₁ × U₂` and the open product set in `ℝ^(m+k)`. -/
private def openProdHomeomorph {m k : ℕ} (U₁ : Set (Fin m → ℝ)) (U₂ : Set (Fin k → ℝ)) :
    U₁ × U₂ ≃ₜ {v : Fin (m + k) → ℝ |
      (fun i => v (Fin.castAdd k i)) ∈ U₁ ∧ (fun j => v (Fin.natAdd m j)) ∈ U₂} where
  toFun p := ⟨Fin.append p.1.1 p.2.1, by
    refine ⟨?_, ?_⟩
    · simp [Fin.append_left, p.1.2]
    · simp [Fin.append_right, p.2.2]⟩
  invFun w := (⟨fun i => w.1 (Fin.castAdd k i), w.2.1⟩, ⟨fun j => w.1 (Fin.natAdd m j), w.2.2⟩)
  left_inv p := by
    apply Prod.ext
    · ext i; simp [Fin.append_left]
    · ext j; simp [Fin.append_right]
  right_inv w := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    · intro j
      simp only [Fin.append_right]
      exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      exact (continuous_apply (Fin.castAdd k i)).comp continuous_subtype_val
    · refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
      exact (continuous_apply (Fin.natAdd m j)).comp continuous_subtype_val

/-- Homeomorphism between `ℂ \ {0}` and `ℝ² \ {0}`. -/
private def puncturedComplexHomeomorphR2 :
    {z : ℂ // z ≠ 0} ≃ₜ {v : Fin 2 → ℝ | v 0 ≠ 0 ∨ v 1 ≠ 0} where
  toFun z := ⟨![z.1.re, z.1.im], by
    by_contra h
    have h0 : z.1.re = 0 := by
      by_contra hne; exact h (Or.inl hne)
    have h1 : z.1.im = 0 := by
      by_contra hne; exact h (Or.inr hne)
    exact z.2 (Complex.ext h0 h1)⟩
  invFun v := ⟨⟨v.1 0, v.1 1⟩, by
    intro h
    rcases v.2 with h0 | h1
    · exact h0 (congrArg Complex.re h)
    · exact h1 (congrArg Complex.im h)⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  right_inv v := by
    ext i
    fin_cases i
    · rfl
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hc0 : Continuous (fun v : {v : Fin 2 → ℝ | v 0 ≠ 0 ∨ v 1 ≠ 0} => v.1 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have hc1 : Continuous (fun v : {v : Fin 2 → ℝ | v 0 ≠ 0 ∨ v 1 ≠ 0} => v.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have heq : (fun v : {v : Fin 2 → ℝ | v 0 ≠ 0 ∨ v 1 ≠ 0} => (⟨v.1 0, v.1 1⟩ : ℂ)) =
        fun v => (v.1 0 : ℂ) + (v.1 1 : ℂ) * Complex.I := by
      funext v; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp hc0).add
      ((Complex.continuous_ofReal.comp hc1).mul continuous_const)

/-- `ℝ² \ {0}` is open and has fundamental group `Multiplicative ℤ`. -/
private lemma exists_open_r2_pi1_int :
    ∃ (U : Set (Fin 2 → ℝ)), IsOpen U ∧ ∃ x : U,
      Nonempty (FundamentalGroup U x ≃* Multiplicative ℤ) := by
  let U : Set (Fin 2 → ℝ) := {v : Fin 2 → ℝ | v 0 ≠ 0 ∨ v 1 ≠ 0}
  have hU : IsOpen U :=
    (isOpen_ne_fun (continuous_apply 0) continuous_const).union
      (isOpen_ne_fun (continuous_apply 1) continuous_const)
  let x : U := puncturedComplexHomeomorphR2 puncturedOne
  refine ⟨U, hU, x, ⟨?_⟩⟩
  exact (fundamentalGroupHomeomorph puncturedComplexHomeomorphR2 puncturedOne).symm.trans
    fundamentalGroupPuncturedComplex

end OMA.S_mo_269569_Proof

theorem OMA.solution : type_of% @OMA.S_mo_269569.main := by
  have h_dim : ∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsOpen U → ∀ x : U,
      ∃ (U' : Set (Fin (n + 1) → ℝ)), IsOpen U' ∧ ∃ x' : U',
        Nonempty (FundamentalGroup U x ≃* FundamentalGroup U' x') := by
    intro n U hU x
    let U' : Set (Fin (n + 1) → ℝ) := {v | (fun i => v i.castSucc) ∈ U}
    have hU' : IsOpen U' :=
      hU.preimage (continuous_pi fun i => continuous_apply i.castSucc)
    let e := OMA.S_mo_269569_Proof.openCylinderHomeomorph U
    refine ⟨U', hU', e (x, 0), ⟨?_⟩⟩
    haveI : Subsingleton (FundamentalGroup ℝ 0) := inferInstance
    let eR : FundamentalGroup U x ≃* FundamentalGroup U x × FundamentalGroup ℝ 0 := {
      toFun := fun g => (g, 1)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, b⟩ => Prod.ext rfl (Subsingleton.elim 1 b)
      map_mul' := fun _ _ => Prod.ext rfl (mul_one 1).symm
    }
    exact (eR.trans (OMA.S_mo_269569_Proof.fundamentalGroupProdEquiv x (0 : ℝ)).symm).trans
      (OMA.S_mo_269569_Proof.fundamentalGroupHomeomorph e (x, 0))
  have h_prod : ∀ (m k : ℕ) (U₁ : Set (Fin m → ℝ)) (U₂ : Set (Fin k → ℝ)),
      IsOpen U₁ → IsOpen U₂ → ∀ (x₁ : U₁) (x₂ : U₂),
        ∃ (W : Set (Fin (m + k) → ℝ)), IsOpen W ∧ ∃ w : W,
          Nonempty (FundamentalGroup W w ≃*
            FundamentalGroup U₁ x₁ × FundamentalGroup U₂ x₂) := by
    intro m k U₁ U₂ hU₁ hU₂ x₁ x₂
    let W : Set (Fin (m + k) → ℝ) :=
      {v | (fun i => v (Fin.castAdd k i)) ∈ U₁ ∧ (fun j => v (Fin.natAdd m j)) ∈ U₂}
    have hW : IsOpen W :=
      (hU₁.preimage (continuous_pi fun i => continuous_apply (Fin.castAdd k i))).inter
        (hU₂.preimage (continuous_pi fun j => continuous_apply (Fin.natAdd m j)))
    let e := OMA.S_mo_269569_Proof.openProdHomeomorph U₁ U₂
    refine ⟨W, hW, e (x₁, x₂), ⟨?_⟩⟩
    exact (OMA.S_mo_269569_Proof.fundamentalGroupHomeomorph e (x₁, x₂)).symm.trans
      (OMA.S_mo_269569_Proof.fundamentalGroupProdEquiv x₁ x₂)
  refine ⟨OMA.S_mo_269569_Proof.countable_fundamentalGroup_open_rn, ?_, h_dim, h_prod, ?_, ?_, ?_⟩
  · intro U hU x
    refine ⟨fun e => ?_⟩
    have hcnt : Countable (FundamentalGroup U x) :=
      OMA.S_mo_269569_Proof.countable_fundamentalGroup_open_rn 4 U hU x
    have hcntR : Countable ℝ :=
      @Function.Injective.countable _ _ hcnt _
        (e.symm.toEquiv.trans Multiplicative.toAdd).injective
    exact not_countable_iff.mpr inferInstance hcntR
  · refine ⟨Set.univ, isOpen_univ, ⟨0, Set.mem_univ _⟩, ?_⟩
    have he : (Set.univ : Set (Fin 3 → ℝ)) ≃ₜ (Fin 3 → ℝ) := Homeomorph.Set.univ (Fin 3 → ℝ)
    have hsc : SimplyConnectedSpace (Set.univ : Set (Fin 3 → ℝ)) :=
      he.toHomotopyEquiv.simplyConnectedSpace
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q =>
        exact Quotient.sound (@SimplyConnectedSpace.paths_homotopic _ _ hsc _ _ p q)
  · obtain ⟨U₂, hU₂, x₂, ⟨e₂⟩⟩ := OMA.S_mo_269569_Proof.exists_open_r2_pi1_int
    obtain ⟨U₃, hU₃, x₃, ⟨e₃⟩⟩ := h_dim 2 U₂ hU₂ x₂
    exact ⟨U₃, hU₃, x₃, ⟨e₃.symm.trans e₂⟩⟩
  · obtain ⟨U₂, hU₂, x₂, ⟨e₂⟩⟩ := OMA.S_mo_269569_Proof.exists_open_r2_pi1_int
    obtain ⟨W, hW, w, ⟨eW⟩⟩ := h_prod 2 2 U₂ U₂ hU₂ hU₂ x₂ x₂
    exact ⟨W, hW, w, ⟨eW.trans (MulEquiv.prodCongr e₂ e₂)⟩⟩
