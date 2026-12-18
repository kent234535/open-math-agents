import OMAStatements.S_mo_453352
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_453352

/-! ## Section 1: First-Order Syntax, Renaming, Connectives, and Language Embeddings -/

private def finLift {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)

private lemma snoc_comp_finLift {m n : ℕ} (f : Fin m → Fin n) (env : Fin n → ℝ) (x : ℝ) :
    Fin.snoc env x ∘ finLift f = Fin.snoc (env ∘ f) x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [finLift]
  · intro j
    simp [finLift]

private def liftTerm {L : RealLang} {m n : ℕ} (f : Fin m → Fin n) : RTerm L m → RTerm L n
  | .var i => .var (f i)
  | .add h t₁ t₂ => .add h (liftTerm f t₁) (liftTerm f t₂)
  | .mul h t₁ t₂ => .mul h (liftTerm f t₁) (liftTerm f t₂)
  | .exp h t => .exp h (liftTerm f t)

private lemma evalTerm_liftTerm {L : RealLang} {m n : ℕ} (f : Fin m → Fin n)
    (t : RTerm L m) (env : Fin n → ℝ) :
    evalTerm (liftTerm f t) env = evalTerm t (env ∘ f) := by
  induction t with
  | var i => rfl
  | add _ _ _ ih₁ ih₂ => simp [liftTerm, evalTerm, ih₁, ih₂]
  | mul _ _ _ ih₁ ih₂ => simp [liftTerm, evalTerm, ih₁, ih₂]
  | exp _ _ ih => simp [liftTerm, evalTerm, ih]

private def liftFormula {L : RealLang} : ∀ {m n : ℕ}, (Fin m → Fin n) → RFormula L m → RFormula L n
  | _, _, f, .eq t₁ t₂ => .eq (liftTerm f t₁) (liftTerm f t₂)
  | _, _, f, .lt t₁ t₂ => .lt (liftTerm f t₁) (liftTerm f t₂)
  | _, _, f, .predU t => .predU (liftTerm f t)
  | _, _, f, .neg φ => .neg (liftFormula f φ)
  | _, _, f, .and φ ψ => .and (liftFormula f φ) (liftFormula f ψ)
  | _, _, f, .ex φ => .ex (liftFormula (finLift f) φ)

private lemma satisfies_liftFormula {L : RealLang} (A : Set ℝ) :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (φ : RFormula L m) (env : Fin n → ℝ),
      Satisfies A (liftFormula f φ) env ↔ Satisfies A φ (env ∘ f)
  | _, _, f, .eq t₁ t₂, env => by simp [liftFormula, Satisfies, evalTerm_liftTerm]
  | _, _, f, .lt t₁ t₂, env => by simp [liftFormula, Satisfies, evalTerm_liftTerm]
  | _, _, f, .predU t, env => by simp [liftFormula, Satisfies, evalTerm_liftTerm]
  | _, _, f, .neg φ, env => not_congr (satisfies_liftFormula A f φ env)
  | _, _, f, .and φ ψ, env =>
      and_congr (satisfies_liftFormula A f φ env) (satisfies_liftFormula A f ψ env)
  | _, _, f, .ex φ, env =>
      exists_congr fun x => by
        rw [satisfies_liftFormula A (finLift f) φ (Fin.snoc env x), snoc_comp_finLift]

private def fOr {L : RealLang} {n : ℕ} (φ ψ : RFormula L n) : RFormula L n :=
  .neg (.and (.neg φ) (.neg ψ))

private lemma satisfies_fOr {L : RealLang} (A : Set ℝ) {n : ℕ} (φ ψ : RFormula L n)
    (env : Fin n → ℝ) :
    Satisfies A (fOr φ ψ) env ↔ Satisfies A φ env ∨ Satisfies A ψ env := by
  simp only [fOr, Satisfies]
  tauto

private def fImp {L : RealLang} {n : ℕ} (φ ψ : RFormula L n) : RFormula L n :=
  fOr (.neg φ) ψ

private lemma satisfies_fImp {L : RealLang} (A : Set ℝ) {n : ℕ} (φ ψ : RFormula L n)
    (env : Fin n → ℝ) :
    Satisfies A (fImp φ ψ) env ↔ (Satisfies A φ env → Satisfies A ψ env) := by
  simp only [fImp, satisfies_fOr, Satisfies]
  tauto

private def fAll {L : RealLang} {n : ℕ} (φ : RFormula L (n + 1)) : RFormula L n :=
  .neg (.ex (.neg φ))

private lemma satisfies_fAll {L : RealLang} (A : Set ℝ) {n : ℕ} (φ : RFormula L (n + 1))
    (env : Fin n → ℝ) :
    Satisfies A (fAll φ) env ↔ ∀ x : ℝ, Satisfies A φ (Fin.snoc env x) := by
  simp only [fAll, Satisfies]
  push Not
  rfl

private def fLe {L : RealLang} {n : ℕ} (t₁ t₂ : RTerm L n) : RFormula L n :=
  fOr (.lt t₁ t₂) (.eq t₁ t₂)

private lemma satisfies_fLe {L : RealLang} (A : Set ℝ) {n : ℕ} (t₁ t₂ : RTerm L n)
    (env : Fin n → ℝ) :
    Satisfies A (fLe t₁ t₂) env ↔ evalTerm t₁ env ≤ evalTerm t₂ env := by
  simp only [fLe, satisfies_fOr, Satisfies, le_iff_lt_or_eq]

private def substVar {L : RealLang} {n : ℕ} (φ : RFormula L 1) (i : Fin n) : RFormula L n :=
  liftFormula (fun _ => i) φ

private lemma satisfies_substVar {L : RealLang} (A : Set ℝ) {n : ℕ} (φ : RFormula L 1)
    (i : Fin n) (env : Fin n → ℝ) :
    Satisfies A (substVar φ i) env ↔ env i ∈ definableSet φ A := by
  rw [substVar, satisfies_liftFormula]
  rfl

private def embedTerm {L₁ L₂ : RealLang}
    (ha : L₁.hasAdd = true → L₂.hasAdd = true)
    (hm : L₁.hasMul = true → L₂.hasMul = true)
    (he : L₁.hasExp = true → L₂.hasExp = true)
    {n : ℕ} : RTerm L₁ n → RTerm L₂ n
  | .var i => .var i
  | .add h t₁ t₂ => .add (ha h) (embedTerm ha hm he t₁) (embedTerm ha hm he t₂)
  | .mul h t₁ t₂ => .mul (hm h) (embedTerm ha hm he t₁) (embedTerm ha hm he t₂)
  | .exp h t => .exp (he h) (embedTerm ha hm he t)

private lemma evalTerm_embedTerm {L₁ L₂ : RealLang}
    (ha : L₁.hasAdd = true → L₂.hasAdd = true)
    (hm : L₁.hasMul = true → L₂.hasMul = true)
    (he : L₁.hasExp = true → L₂.hasExp = true)
    {n : ℕ} (t : RTerm L₁ n) (env : Fin n → ℝ) :
    evalTerm (embedTerm ha hm he t) env = evalTerm t env := by
  induction t with
  | var i => rfl
  | add _ _ _ ih₁ ih₂ => simp [embedTerm, evalTerm, ih₁, ih₂]
  | mul _ _ _ ih₁ ih₂ => simp [embedTerm, evalTerm, ih₁, ih₂]
  | exp _ _ ih => simp [embedTerm, evalTerm, ih]

private def embedFormula {L₁ L₂ : RealLang}
    (ha : L₁.hasAdd = true → L₂.hasAdd = true)
    (hm : L₁.hasMul = true → L₂.hasMul = true)
    (he : L₁.hasExp = true → L₂.hasExp = true) :
    ∀ {n : ℕ}, RFormula L₁ n → RFormula L₂ n
  | _, .eq t₁ t₂ => .eq (embedTerm ha hm he t₁) (embedTerm ha hm he t₂)
  | _, .lt t₁ t₂ => .lt (embedTerm ha hm he t₁) (embedTerm ha hm he t₂)
  | _, .predU t => .predU (embedTerm ha hm he t)
  | _, .neg φ => .neg (embedFormula ha hm he φ)
  | _, .and φ ψ => .and (embedFormula ha hm he φ) (embedFormula ha hm he ψ)
  | _, .ex φ => .ex (embedFormula ha hm he φ)

private lemma satisfies_embedFormula {L₁ L₂ : RealLang}
    (ha : L₁.hasAdd = true → L₂.hasAdd = true)
    (hm : L₁.hasMul = true → L₂.hasMul = true)
    (he : L₁.hasExp = true → L₂.hasExp = true)
    (A : Set ℝ) : ∀ {n : ℕ} (φ : RFormula L₁ n) (env : Fin n → ℝ),
      Satisfies A (embedFormula ha hm he φ) env ↔ Satisfies A φ env
  | _, .eq t₁ t₂, env => by simp [embedFormula, Satisfies, evalTerm_embedTerm]
  | _, .lt t₁ t₂, env => by simp [embedFormula, Satisfies, evalTerm_embedTerm]
  | _, .predU t, env => by simp [embedFormula, Satisfies, evalTerm_embedTerm]
  | _, .neg φ, env => not_congr (satisfies_embedFormula ha hm he A φ env)
  | _, .and φ ψ, env =>
      and_congr (satisfies_embedFormula ha hm he A φ env) (satisfies_embedFormula ha hm he A ψ env)
  | _, .ex φ, env => exists_congr fun x => satisfies_embedFormula ha hm he A φ (Fin.snoc env x)

private lemma isOrdinator_mono {L₁ L₂ : RealLang}
    (ha : L₁.hasAdd = true → L₂.hasAdd = true)
    (hm : L₁.hasMul = true → L₂.hasMul = true)
    (he : L₁.hasExp = true → L₂.hasExp = true)
    {F : Ordinal.{0} → Ordinal.{0}} (h : IsOrdinator L₁ F) : IsOrdinator L₂ F := by
  rcases h with ⟨φ, C, hC, hspec⟩
  refine ⟨embedFormula ha hm he φ, C, hC, fun α hα A hA => ?_⟩
  have heq : definableSet (embedFormula ha hm he φ) A = definableSet φ A := by
    ext x
    exact satisfies_embedFormula ha hm he A φ (fun _ => x)
  rw [heq]
  exact hspec α hα A hA

private lemma part1_monotonicity (F : Ordinal.{0} → Ordinal.{0}) :
    (IsOrdinator .ord F → IsOrdinator .add F) ∧
    (IsOrdinator .add F → IsOrdinator .ring F) ∧
    (IsOrdinator .ring F → IsOrdinator .exp F) :=
  ⟨isOrdinator_mono (by decide) (by decide) (by decide),
   isOrdinator_mono (by decide) (by decide) (by decide),
   isOrdinator_mono (by decide) (by decide) (by decide)⟩

/-! ## Section 2: Club Sets in `ω₁` and Countable Ordinals -/

private lemma lt_omega1_iff (o : Ordinal.{0}) : o < omega1 ↔ o.card ≤ Cardinal.aleph0 := by
  rw [omega1, ← Cardinal.ord_aleph 1, Cardinal.lt_ord, Cardinal.lt_aleph_one_iff]

private lemma countable_Iio_of_lt_omega1 {o : Ordinal.{0}} (ho : o < omega1) :
    (Set.Iio o).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable]
  have hmk := Cardinal.mk_Iio_ordinal o
  have hcard : o.card ≤ Cardinal.aleph0 := (lt_omega1_iff o).mp ho
  rw [hmk]
  have : Cardinal.lift.{1, 0} o.card ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 :=
    Cardinal.lift_le.mpr hcard
  simpa using this

private lemma iSup_lt_omega1 (f : ℕ → Ordinal.{0}) (hf : ∀ n, f n < omega1) :
    (⨆ n, f n) < omega1 := by
  rw [lt_omega1_iff]
  have hsub : Set.Iio (⨆ n, f n) ⊆ ⋃ n, Set.Iio (f n) := by
    intro x hx
    rw [Set.mem_Iio, Ordinal.lt_iSup_iff] at hx
    rcases hx with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hcnt : (Set.Iio (⨆ n, f n)).Countable :=
    (Set.countable_iUnion fun n => countable_Iio_of_lt_omega1 (hf n)).mono hsub
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal] at hcnt
  have : Cardinal.lift.{1, 0} (⨆ n, f n).card ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := by
    simpa using hcnt
  exact Cardinal.lift_le.mp this

private lemma succ_lt_omega1 {o : Ordinal.{0}} (ho : o < omega1) : o + 1 < omega1 := by
  have hlim : Order.IsSuccLimit omega1 := by
    rw [omega1, ← Cardinal.ord_aleph 1]
    exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have := hlim.succ_lt ho
  simpa [Order.succ_eq_add_one] using this

private lemma natCast_lt_omega1 (n : ℕ) : (n : Ordinal.{0}) < omega1 := by
  rw [lt_omega1_iff]
  simp [(Cardinal.natCast_lt_aleph0 (n := n)).le]

private lemma isClub_Iio_omega1 : IsClub (Set.Iio omega1) := by
  refine ⟨fun _ h => h, fun β hβ => ⟨β + 1, succ_lt_omega1 hβ, Order.lt_succ β⟩,
    fun γ hγ _ _ => hγ⟩

private lemma isClub_Ici (γ : Ordinal.{0}) (hγ : γ < omega1) :
    IsClub {α : Ordinal.{0} | γ ≤ α ∧ α < omega1} := by
  refine ⟨fun _ h => h.2, fun β hβ => ?_, fun δ hδ hlim hcof => ?_⟩
  · refine ⟨max γ β + 1, ⟨le_trans (le_max_left γ β) (Order.le_succ _),
      succ_lt_omega1 (max_lt hγ hβ)⟩, lt_of_le_of_lt (le_max_right γ β) (Order.lt_succ _)⟩
  · refine ⟨?_, hδ⟩
    rcases hcof 0 hlim.bot_lt with ⟨α, hα, _, hαδ⟩
    exact le_trans hα.1 (le_of_lt hαδ)

private lemma isClub_inter {C₁ C₂ : Set Ordinal.{0}} (h₁ : IsClub C₁) (h₂ : IsClub C₂) :
    IsClub (C₁ ∩ C₂) := by
  refine ⟨fun α hα => h₁.1 α hα.1, ?_, fun γ hγ hlim hcof => ?_⟩
  · intro β hβ
    let next1 : ∀ x : Ordinal.{0}, x < omega1 → {y : Ordinal.{0} // y ∈ C₁ ∧ x < y} :=
      fun x hx => ⟨Classical.choose (h₁.2.1 x hx), Classical.choose_spec (h₁.2.1 x hx)⟩
    let next2 : ∀ x : Ordinal.{0}, x < omega1 → {y : Ordinal.{0} // y ∈ C₂ ∧ x < y} :=
      fun x hx => ⟨Classical.choose (h₂.2.1 x hx), Classical.choose_spec (h₂.2.1 x hx)⟩
    let seq : ℕ → {x : Ordinal.{0} // x < omega1} :=
      Nat.rec ⟨(next1 β hβ).1, h₁.1 _ (next1 β hβ).2.1⟩
        (fun n cur =>
          if n % 2 = 0 then ⟨(next2 cur.1 cur.2).1, h₂.1 _ (next2 cur.1 cur.2).2.1⟩
          else ⟨(next1 cur.1 cur.2).1, h₁.1 _ (next1 cur.1 cur.2).2.1⟩)
    have hlt_step : ∀ n, (seq n).1 < (seq (n + 1)).1 := by
      intro n
      dsimp only [seq]
      split_ifs
      · exact (next2 (seq n).1 (seq n).2).2.2
      · exact (next1 (seq n).1 (seq n).2).2.2
    have hmem1 : ∀ k, (seq (2 * k)).1 ∈ C₁ := by
      intro k
      cases k with
      | zero => exact (next1 β hβ).2.1
      | succ m =>
          have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
          have hrew : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [hrew]
          dsimp only [seq]
          rw [if_neg hodd]
          exact (next1 (seq (2 * m + 1)).1 (seq (2 * m + 1)).2).2.1
    have hmem2 : ∀ k, (seq (2 * k + 1)).1 ∈ C₂ := by
      intro k
      have heven : (2 * k) % 2 = 0 := by omega
      dsimp only [seq]
      rw [if_pos heven]
      exact (next2 (seq (2 * k)).1 (seq (2 * k)).2).2.1
    let lam : Ordinal.{0} := ⨆ n, (seq n).1
    have hlam_lt : lam < omega1 := iSup_lt_omega1 (fun n => (seq n).1) (fun n => (seq n).2)
    have hseq_lt : ∀ n, (seq n).1 < lam := fun n =>
      Ordinal.lt_iSup_iff.mpr ⟨n + 1, hlt_step n⟩
    have hmono : StrictMono (fun n => (seq n).1) := strictMono_nat_of_lt_succ hlt_step
    have hlam_lim : Order.IsSuccLimit lam := by
      refine ⟨?_, ?_⟩
      · intro hmin
        have hlt0 : (seq 0).1 < lam := hseq_lt 0
        exact not_lt_of_ge (hmin (le_of_lt hlt0)) hlt0
      · intro x hx
        rcases Ordinal.lt_iSup_iff.mp hx.1 with ⟨n, hn⟩
        exact hx.2 hn (hseq_lt n)
    have hlam1 : lam ∈ C₁ := h₁.2.2 lam hlam_lt hlam_lim fun x hx => by
      rcases Ordinal.lt_iSup_iff.mp hx with ⟨n, hn⟩
      have hlt_idx : n < 2 * (n + 1) := by omega
      exact ⟨(seq (2 * (n + 1))).1, hmem1 (n + 1), lt_trans hn (hmono hlt_idx), hseq_lt (2 * (n + 1))⟩
    have hlam2 : lam ∈ C₂ := h₂.2.2 lam hlam_lt hlam_lim fun x hx => by
      rcases Ordinal.lt_iSup_iff.mp hx with ⟨n, hn⟩
      have hlt_idx : n < 2 * n + 1 := by omega
      exact ⟨(seq (2 * n + 1)).1, hmem2 n, lt_trans hn (hmono hlt_idx), hseq_lt (2 * n + 1)⟩
    exact ⟨lam, ⟨hlam1, hlam2⟩, lt_trans (next1 β hβ).2.2 (hseq_lt 0)⟩
  · exact ⟨h₁.2.2 γ hγ hlim fun β hβ =>
        let ⟨α, hα, h1, h2⟩ := hcof β hβ; ⟨α, hα.1, h1, h2⟩,
      h₂.2.2 γ hγ hlim fun β hβ =>
        let ⟨α, hα, h1, h2⟩ := hcof β hβ; ⟨α, hα.2, h1, h2⟩⟩

/-! ## Section 3: Order-Type Helpers for Subsets of `ℝ` -/

private lemma isWellOrder_of_wf {A : Set ℝ} (hwf : WellFounded (fun x y : A => x.1 < y.1)) :
    IsWellOrder A (fun x y : A => x.1 < y.1) :=
  { trichotomous := fun _ _ h1 h2 => Subtype.ext (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))
    wf := hwf }

private lemma hasOrderType_of_orderIso {A B : Set ℝ} {α : Ordinal.{0}}
    (hA : HasOrderType A α) (e : A ≃o B) : HasOrderType B α := by
  rcases hA with ⟨woA, htypeA⟩
  have hrel : (fun x y : A => x.1 < y.1) ≃r (fun x y : B => x.1 < y.1) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} => e.lt_iff_lt }
  have woB : IsWellOrder B (fun x y : B => x.1 < y.1) :=
    isWellOrder_of_wf (RelHomClass.wellFounded hrel.symm woA.wf)
  refine ⟨woB, ?_⟩
  rw [← htypeA]
  exact (@Ordinal.type_eq B A _ _ woB woA).mpr ⟨hrel.symm⟩

private lemma hasOrderType_of_strictMono_image {A : Set ℝ} {α : Ordinal.{0}}
    {f : ℝ → ℝ} (hf : StrictMono f) (hA : HasOrderType A α) :
    HasOrderType (f '' A) α := by
  let e : A ≃o (f '' A) :=
    { toFun := fun x => ⟨f x.1, Set.mem_image_of_mem f x.2⟩
      invFun := fun y =>
        ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x => Subtype.ext (hf.injective (Classical.choose_spec (Set.mem_image_of_mem f x.2)).2)
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2).2
      map_rel_iff' := fun {a b} => hf.le_iff_le }
  exact hasOrderType_of_orderIso hA e

private lemma hasOrderType_subset_le {A B : Set ℝ} {α β : Ordinal.{0}}
    (hsub : A ⊆ B) (hA : HasOrderType A α) (hB : HasOrderType B β) : α ≤ β := by
  rcases hA with ⟨woA, rfl⟩
  rcases hB with ⟨woB, rfl⟩
  rw [@Ordinal.type_le_iff' A B _ _ woA woB]
  exact ⟨⟨⟨fun x => ⟨x.1, hsub x.2⟩, fun _ _ h => Subtype.ext (congr_arg (fun y : B => y.1) h)⟩, Iff.rfl⟩⟩

private lemma hasOrderType_empty : HasOrderType (∅ : Set ℝ) 0 := by
  have wo : IsWellOrder (∅ : Set ℝ) (fun x y => x.1 < y.1) :=
    isWellOrder_of_wf ⟨fun x => x.2.elim⟩
  refine ⟨wo, ?_⟩
  exact Ordinal.type_eq_zero_of_empty _

private lemma hasOrderType_iff_relIso_Iio {A : Set ℝ} {α : Ordinal.{0}} :
    HasOrderType A α ↔ Nonempty ((fun x y : A => x.1 < y.1) ≃r (fun x y : Set.Iio α => x.1 < y.1)) := by
  have woIio : IsWellOrder (Set.Iio α) (fun x y : Set.Iio α => x < y) := inferInstance
  constructor
  · rintro ⟨woA, rfl⟩
    have htype : @Ordinal.type (Set.Iio (@Ordinal.type A _ woA)) (fun x y => x < y) woIio =
        Ordinal.lift.{1, 0} (@Ordinal.type A _ woA) := Ordinal.type_lt_Iio _
    have hlift : Ordinal.lift.{1, 0} (@Ordinal.type A _ woA) =
        Ordinal.lift.{0, 1} (@Ordinal.type (Set.Iio (@Ordinal.type A _ woA)) (fun x y => x < y) woIio) := by
      rw [htype, Ordinal.lift_id']
    exact (@Ordinal.lift_type_eq.{0, 1, 0} A (Set.Iio _) _ _ woA woIio).mp hlift
  · rintro ⟨e⟩
    have woA : IsWellOrder A (fun x y => x.1 < y.1) :=
      isWellOrder_of_wf (RelHomClass.wellFounded e woIio.wf)
    refine ⟨woA, ?_⟩
    have hlift : Ordinal.lift.{1, 0} (@Ordinal.type A _ woA) = Ordinal.lift.{1, 0} α := by
      have h1 := (@Ordinal.lift_type_eq.{0, 1, 0} A (Set.Iio α) _ _ woA woIio).mpr ⟨e⟩
      have htype : @Ordinal.type (Set.Iio α) (fun x y => x < y) woIio = Ordinal.lift.{1, 0} α :=
        Ordinal.type_lt_Iio α
      rw [htype, Ordinal.lift_id'] at h1
      exact h1
    exact Ordinal.lift_inj.mp hlift

private lemma hasOrderType_singleton (a : ℝ) : HasOrderType ({a} : Set ℝ) 1 := by
  refine hasOrderType_iff_relIso_Iio.mpr ⟨{
    toFun := fun _ => ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
    invFun := fun _ => ⟨a, rfl⟩
    left_inv := fun x => Subtype.ext x.2.symm
    right_inv := fun y => Subtype.ext (Order.lt_one_iff.mp y.2).symm
    map_rel_iff' := fun {x y} => by
      have hx : x.1 = a := x.2
      have hy : y.1 = a := y.2
      simp [hx, hy] }⟩

private lemma hasOrderType_union_lt {X Y : Set ℝ} {β γ : Ordinal.{0}}
    (hX : HasOrderType X β) (hY : HasOrderType Y γ)
    (hlt : ∀ x ∈ X, ∀ y ∈ Y, x < y) :
    HasOrderType (X ∪ Y) (β + γ) := by
  classical
  rcases hX with ⟨woX, rfl⟩
  rcases hY with ⟨woY, rfl⟩
  have hdisj : Disjoint X Y := Set.disjoint_left.mpr fun x hx hy => lt_irrefl x (hlt x hx x hy)
  let rSum : X ⊕ Y → X ⊕ Y → Prop :=
    Sum.Lex (fun a b : X => a.1 < b.1) (fun a b : Y => a.1 < b.1)
  have : IsWellOrder X (fun a b : X => a.1 < b.1) := woX
  have : IsWellOrder Y (fun a b : Y => a.1 < b.1) := woY
  have woSum : IsWellOrder (X ⊕ Y) rSum := inferInstance
  let e : (X ⊕ Y) ≃ (X ∪ Y : Set ℝ) :=
    { toFun := fun s => match s with
        | .inl x => ⟨x.1, Or.inl x.2⟩
        | .inr y => ⟨y.1, Or.inr y.2⟩
      invFun := fun z =>
        if h : z.1 ∈ X then .inl ⟨z.1, h⟩
        else .inr ⟨z.1, z.2.resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
            have hny : y.1 ∉ X := fun hx => Set.disjoint_left.mp hdisj hx y.2
            simp [hny]
      right_inv := fun z => by
        by_cases h : z.1 ∈ X <;> simp [h] }
  have hrel : rSum ≃r (fun a b : (X ∪ Y : Set ℝ) => a.1 < b.1) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        cases a with
        | inl x₁ =>
            cases b with
            | inl x₂ =>
                change x₁.1 < x₂.1 ↔ Sum.Lex (fun a b : X => a.1 < b.1) (fun a b : Y => a.1 < b.1) (.inl x₁) (.inl x₂)
                exact ⟨fun h => Sum.Lex.inl h, fun h => by cases h; assumption⟩
            | inr y₂ =>
                change x₁.1 < y₂.1 ↔ Sum.Lex (fun a b : X => a.1 < b.1) (fun a b : Y => a.1 < b.1) (.inl x₁) (.inr y₂)
                exact ⟨fun _ => Sum.Lex.sep x₁ y₂, fun _ => hlt x₁.1 x₁.2 y₂.1 y₂.2⟩
        | inr y₁ =>
            cases b with
            | inl x₂ =>
                change y₁.1 < x₂.1 ↔ Sum.Lex (fun a b : X => a.1 < b.1) (fun a b : Y => a.1 < b.1) (.inr y₁) (.inl x₂)
                exact ⟨fun h => False.elim (lt_irrefl _ (lt_trans h (hlt x₂.1 x₂.2 y₁.1 y₁.2))),
                  fun h => by cases h⟩
            | inr y₂ =>
                change y₁.1 < y₂.1 ↔ Sum.Lex (fun a b : X => a.1 < b.1) (fun a b : Y => a.1 < b.1) (.inr y₁) (.inr y₂)
                exact ⟨fun h => Sum.Lex.inr h, fun h => by cases h; assumption⟩ }
  have woU : IsWellOrder (X ∪ Y : Set ℝ) (fun a b => a.1 < b.1) :=
    isWellOrder_of_wf (RelHomClass.wellFounded hrel.symm woSum.wf)
  refine ⟨woU, ?_⟩
  rw [← Ordinal.type_sum_lex]
  exact (@Ordinal.type_eq (X ∪ Y : Set ℝ) (X ⊕ Y) _ _ woU woSum).mpr ⟨hrel.symm⟩

/-! ## Section 4: Basic `(.ord)` Ordinators (Identity and Finite Constants) -/

private lemma isOrdinator_ord_id : IsOrdinator .ord id := by
  refine ⟨.predU (.var 0), Set.Iio omega1, isClub_Iio_omega1, fun α _ A hA => ?_⟩
  have heq : definableSet (.predU (.var 0) : RFormula .ord 1) A = A := by
    ext x; rfl
  rw [heq]; exact hA

private def atMostN : ℕ → RFormula .ord 1
  | 0 => .lt (.var 0) (.var 0)
  | n + 1 =>
      .and (.predU (.var 0))
        (fAll (fImp (.and (.predU (.var 1)) (.lt (.var 1) (.var 0))) (substVar (atMostN n) 1)))

private lemma satisfies_atMostN_succ (A : Set ℝ) (n : ℕ) (x : ℝ) :
    x ∈ definableSet (atMostN (n + 1)) A ↔
      x ∈ A ∧ ∀ y ∈ A, y < x → y ∈ definableSet (atMostN n) A := by
  change Satisfies A (atMostN (n + 1)) (fun _ => x) ↔ _
  simp only [atMostN, Satisfies, satisfies_fAll, satisfies_fImp, satisfies_substVar, evalTerm]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y hy hyx => ?_⟩
    have := hall y
    simp only [Fin.snoc] at this
    exact this ⟨hy, hyx⟩
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y => ?_⟩
    simp only [Fin.snoc]
    rintro ⟨hy, hyx⟩
    exact hall y hy hyx

private lemma atMostN_subset (A : Set ℝ) : ∀ n : ℕ, definableSet (atMostN n) A ⊆ A
  | 0, x, h => by
      change x < x at h
      exact False.elim (lt_irrefl x h)
  | _ + 1, x, h => ((satisfies_atMostN_succ A _ x).mp h).1

private lemma atMostN_downward (A : Set ℝ) :
    ∀ (n : ℕ) {x y : ℝ}, y ∈ A → y < x → x ∈ definableSet (atMostN n) A →
      y ∈ definableSet (atMostN n) A
  | 0, x, _, _, _, hx => by
      change x < x at hx
      exact False.elim (lt_irrefl x hx)
  | n + 1, x, y, hyA, hyx, hx => by
      rw [satisfies_atMostN_succ] at hx ⊢
      refine ⟨hyA, fun z hzA hzy => hx.2 z hzA (lt_trans hzy hyx)⟩

private lemma atMostN_orderType (A : Set ℝ) {α : Ordinal.{0}} (hA : HasOrderType A α) :
    ∀ n : ℕ, (n : Ordinal.{0}) ≤ α → HasOrderType (definableSet (atMostN n) A) (n : Ordinal.{0})
  | 0, _ => by
      have heq : definableSet (atMostN 0) A = ∅ := by
        ext x; exact ⟨fun h => lt_irrefl x h, False.elim⟩
      rw [heq]; simpa using hasOrderType_empty
  | n + 1, hle => by
      have hnle : (n : Ordinal.{0}) ≤ α := le_trans (by norm_cast; omega) hle
      have hprev := atMostN_orderType A hA n hnle
      have hdiff_ne : (A \ definableSet (atMostN n) A).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hα_le : α ≤ (n : Ordinal.{0}) := hasOrderType_subset_le hemp hA hprev
        have hlt : (n : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by norm_cast; omega
        exact not_lt_of_ge (le_trans hle hα_le) hlt
      rcases hA with ⟨woA, htypeA⟩
      have hsub_ne : {a : A | a.1 ∉ definableSet (atMostN n) A}.Nonempty := by
        rcases hdiff_ne with ⟨x, hxA, hxn⟩
        exact ⟨⟨x, hxA⟩, hxn⟩
      let m : A := woA.wf.min _ hsub_ne
      have hm_not : m.1 ∉ definableSet (atMostN n) A := woA.wf.min_mem _ hsub_ne
      have hm_min : ∀ y ∈ A, y < m.1 → y ∈ definableSet (atMostN n) A := by
        intro y hyA hym
        by_contra hyn
        exact woA.wf.not_lt_min {a : A | a.1 ∉ definableSet (atMostN n) A}
          (x := ⟨y, hyA⟩) hyn hym
      have hprev_lt : ∀ y ∈ definableSet (atMostN n) A, y < m.1 := by
        intro y hy
        have hyA : y ∈ A := atMostN_subset A n hy
        rcases lt_trichotomy y m.1 with hlt | heq | hgt
        · exact hlt
        · exact False.elim (hm_not (heq ▸ hy))
        · exact False.elim (hm_not (atMostN_downward A n m.2 hgt hy))
      have heq_set : definableSet (atMostN (n + 1)) A = definableSet (atMostN n) A ∪ {m.1} := by
        ext x
        rw [satisfies_atMostN_succ, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxA, hall⟩
          rcases lt_trichotomy x m.1 with hlt | heq | hgt
          · exact Or.inl (hm_min x hxA hlt)
          · exact Or.inr heq
          · exact False.elim (hm_not (hall m.1 m.2 hgt))
        · rintro (hx | rfl)
          · refine ⟨atMostN_subset A n hx, fun y hyA hyx => atMostN_downward A n hyA hyx hx⟩
          · exact ⟨m.2, hm_min⟩
      rw [heq_set]
      have hU := hasOrderType_union_lt hprev (hasOrderType_singleton m.1) (fun x hx y hy => by
        rw [Set.mem_singleton_iff] at hy
        exact hy ▸ hprev_lt x hx)
      simpa [Nat.cast_add, Nat.cast_one] using hU

private lemma isOrdinator_ord_const (n : ℕ) :
    IsOrdinator .ord (fun _ => (n : Ordinal.{0})) := by
  refine ⟨atMostN n, {α | (n : Ordinal.{0}) ≤ α ∧ α < omega1},
    isClub_Ici (n : Ordinal.{0}) (natCast_lt_omega1 n), fun α hα A hA =>
      atMostN_orderType A hA n hα.1⟩

/-! ## Section 5: Arithmetic Closure & Polynomial Ordinators in `ring` and `exp` -/

private def fIsZero {L : RealLang} (hadd : L.hasAdd = true) {n : ℕ} (t : RTerm L n) : RFormula L n :=
  .eq (.add hadd t t) t

private lemma satisfies_fIsZero {L : RealLang} (hadd : L.hasAdd = true) (A : Set ℝ) {n : ℕ}
    (t : RTerm L n) (env : Fin n → ℝ) :
    Satisfies A (fIsZero hadd t) env ↔ evalTerm t env = 0 := by
  simp only [fIsZero, Satisfies, evalTerm]
  constructor <;> intro h <;> linarith

private def fIsOne {L : RealLang} (hadd : L.hasAdd = true) (hmul : L.hasMul = true) {n : ℕ}
    (t : RTerm L n) : RFormula L n :=
  .and (.neg (fIsZero hadd t)) (.eq (.mul hmul t t) t)

private lemma satisfies_fIsOne {L : RealLang} (hadd : L.hasAdd = true) (hmul : L.hasMul = true)
    (A : Set ℝ) {n : ℕ} (t : RTerm L n) (env : Fin n → ℝ) :
    Satisfies A (fIsOne hadd hmul t) env ↔ evalTerm t env = 1 := by
  simp only [fIsOne, Satisfies, satisfies_fIsZero, evalTerm]
  constructor
  · rintro ⟨hne, hsq⟩
    have hfac : evalTerm t env * (evalTerm t env - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact False.elim (hne h0)
    · linarith
  · intro h; rw [h]; norm_num

private noncomputable def squash (x : ℝ) : ℝ :=
  if 0 ≤ x then (2 * x + 1) / (2 * (1 + x)) else 1 / (2 * (1 - x))

private lemma squash_pos (x : ℝ) : 0 < squash x := by
  unfold squash
  split_ifs with hx
  · positivity
  · have hlt : x < 0 := lt_of_not_ge hx
    have h1 : 0 < 2 * (1 - x) := by linarith
    exact div_pos zero_lt_one h1

private lemma squash_lt_one (x : ℝ) : squash x < 1 := by
  unfold squash
  split_ifs with hx
  · rw [div_lt_one (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

private lemma squash_strictMono : StrictMono squash := by
  intro a b hab
  unfold squash
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [ha, hb, ↓reduceIte]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · linarith
  · simp only [ha, hb, ↓reduceIte]
    have h1 : 1 / (2 * (1 - a)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : 1 / 2 ≤ (2 * b + 1) / (2 * (1 + b)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith
  · simp only [ha, hb, ↓reduceIte]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith

private def fSquashRel {L : RealLang} (hadd : L.hasAdd = true) (hmul : L.hasMul = true)
    {n : ℕ} (ix iy : Fin n) : RFormula L n :=
  let x : RTerm L (n + 2) := .var ix.castSucc.castSucc
  let y : RTerm L (n + 2) := .var iy.castSucc.castSucc
  let z : RTerm L (n + 2) := .var (Fin.last n).castSucc
  let u : RTerm L (n + 2) := .var (Fin.last (n + 1))
  let twoY : RTerm L (n + 2) := .add hadd y y
  let twoX : RTerm L (n + 2) := .add hadd x x
  .ex (.ex (.and (fIsZero hadd z) (.and (fIsOne hadd hmul u)
    (fOr
      (.and (fLe z x) (.eq (.mul hmul twoY (.add hadd u x)) (.add hadd twoX u)))
      (.and (.lt x z) (.eq twoY (.add hadd u (.mul hmul twoY x))))))))

private lemma satisfies_fSquashRel {L : RealLang} (hadd : L.hasAdd = true) (hmul : L.hasMul = true)
    (A : Set ℝ) {n : ℕ} (ix iy : Fin n) (env : Fin n → ℝ) :
    Satisfies A (fSquashRel hadd hmul ix iy) env ↔ env iy = squash (env ix) := by
  simp only [fSquashRel, Satisfies, satisfies_fIsZero, satisfies_fIsOne, satisfies_fOr,
    satisfies_fLe, evalTerm]
  constructor
  · rintro ⟨z, u, hz, hu, hcases⟩
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hz hu hcases
    subst hz; subst hu
    unfold squash
    rcases hcases with ⟨hx0, heq⟩ | ⟨hx0, heq⟩
    · simp only [hx0, ↓reduceIte]
      have hpos : (0 : ℝ) < 2 * (1 + env ix) := by linarith
      rw [eq_div_iff (ne_of_gt hpos)]
      linarith
    · have hnot : ¬ (0 : ℝ) ≤ env ix := not_le.mpr hx0
      simp only [hnot, ↓reduceIte]
      have hpos : (0 : ℝ) < 2 * (1 - env ix) := by linarith
      rw [eq_div_iff (ne_of_gt hpos)]
      linarith
  · intro hy
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      unfold squash at hy
      by_cases hx0 : (0 : ℝ) ≤ env ix
      · left
        simp only [hx0, ↓reduceIte] at hy
        have hpos : (0 : ℝ) < 2 * (1 + env ix) := by linarith
        have hmul_eq : env iy * (2 * (1 + env ix)) = 2 * env ix + 1 := by
          rw [hy, div_mul_cancel₀ _ (ne_of_gt hpos)]
        exact ⟨hx0, by linarith⟩
      · right
        simp only [hx0, ↓reduceIte] at hy
        have hlt : env ix < 0 := lt_of_not_ge hx0
        have hpos : (0 : ℝ) < 2 * (1 - env ix) := by linarith
        have hmul_eq : env iy * (2 * (1 - env ix)) = 1 := by
          rw [hy, div_mul_cancel₀ _ (ne_of_gt hpos)]
        exact ⟨hlt, by linarith⟩

private def fSquashImg {L : RealLang} (hadd : L.hasAdd = true) (hmul : L.hasMul = true)
    (φ : RFormula L 1) : RFormula L 1 :=
  .ex (.and (substVar φ 1) (fSquashRel hadd hmul 1 0))

private lemma definableSet_fSquashImg {L : RealLang} (hadd : L.hasAdd = true)
    (hmul : L.hasMul = true) (φ : RFormula L 1) (A : Set ℝ) :
    definableSet (fSquashImg hadd hmul φ) A = squash '' definableSet φ A := by
  ext y
  change Satisfies A (fSquashImg hadd hmul φ) (fun _ => y) ↔ _
  simp only [fSquashImg, Satisfies, satisfies_substVar, satisfies_fSquashRel, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨x, ?_, ?_⟩
    · simpa [Fin.snoc] using hx
    · simpa [Fin.snoc] using hy.symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · simpa [Fin.snoc] using hx
    · simp [Fin.snoc]

private lemma isOrdinator_add_of_ring {L : RealLang}
    (hadd : L.hasAdd = true) (hmul : L.hasMul = true)
    {F G : Ordinal.{0} → Ordinal.{0}} (hF : IsOrdinator L F) (hG : IsOrdinator L G) :
    IsOrdinator L (fun α => F α + G α) := by
  rcases hF with ⟨φ, C₁, hC₁, hspec₁⟩
  rcases hG with ⟨ψ, C₂, hC₂, hspec₂⟩
  let φS := fSquashImg hadd hmul φ
  let ψS := fSquashImg hadd hmul ψ
  let χ : RFormula L 1 :=
    fOr φS (.ex (.ex (.and (fIsOne hadd hmul (.var 1))
      (.and (substVar ψS 2) (.eq (.var 0) (.add hadd (.var 1) (.var 2)))))))
  refine ⟨χ, C₁ ∩ C₂, isClub_inter hC₁ hC₂, fun α hα A hA => ?_⟩
  have hX : HasOrderType (definableSet φS A) (F α) := by
    rw [definableSet_fSquashImg]
    exact hasOrderType_of_strictMono_image squash_strictMono (hspec₁ α hα.1 A hA)
  have hY : HasOrderType ((fun y => 1 + y) '' definableSet ψS A) (G α) := by
    rw [definableSet_fSquashImg]
    exact hasOrderType_of_strictMono_image (strictMono_id.const_add 1)
      (hasOrderType_of_strictMono_image squash_strictMono (hspec₂ α hα.2 A hA))
  have hdef : definableSet χ A = definableSet φS A ∪ ((fun y => 1 + y) '' definableSet ψS A) := by
    ext z
    change Satisfies A χ (fun _ => z) ↔ _
    simp only [χ, satisfies_fOr, Satisfies, satisfies_fIsOne, satisfies_substVar, evalTerm,
      Set.mem_union, Set.mem_image]
    constructor
    · rintro (hz | ⟨u, y, hu, hy, heq⟩)
      · exact Or.inl hz
      · right
        have hu' : u = 1 := by simpa [Fin.snoc] using hu
        have hy' : y ∈ definableSet ψS A := by simpa [Fin.snoc] using hy
        have heq' : z = u + y := by simpa [Fin.snoc] using heq
        exact ⟨y, hy', by rw [← hu', ← heq']⟩
    · rintro (hz | ⟨y, hy, rfl⟩)
      · exact Or.inl hz
      · right
        refine ⟨1, y, ?_, ?_, ?_⟩ <;> simp [Fin.snoc, hy]
  rw [hdef]
  refine hasOrderType_union_lt hX hY fun x hx z hz => ?_
  rw [definableSet_fSquashImg] at hx
  rcases hx with ⟨x₀, _, rfl⟩
  rcases hz with ⟨y, hy, rfl⟩
  rw [definableSet_fSquashImg] at hy
  rcases hy with ⟨y₀, _, rfl⟩
  linarith [squash_lt_one x₀, squash_pos y₀]

private lemma isOrdinator_mul_of_ring {L : RealLang}
    (hadd : L.hasAdd = true) (hmul : L.hasMul = true)
    {F G : Ordinal.{0} → Ordinal.{0}} (hF : IsOrdinator L F) (hG : IsOrdinator L G) :
    IsOrdinator L (fun α => F α * G α) := by
  classical
  rcases hF with ⟨φ, C₁, hC₁, hspec₁⟩
  rcases hG with ⟨ψ, C₂, hC₂, hspec₂⟩
  let φS := fSquashImg hadd hmul φ
  let ψS := fSquashImg hadd hmul ψ
  let nextBound : RFormula L 3 :=
    fOr
      (.and (.lt (.var 1) (.var 2)) (.and (substVar ψS 2)
        (fAll (fImp (.and (substVar ψS 3) (.lt (.var 1) (.var 3))) (fLe (.var 2) (.var 3))))))
      (.and (fIsOne hadd hmul (.var 2))
        (fAll (fImp (substVar ψS 3) (fLe (.var 3) (.var 1)))))
  let χ : RFormula L 1 :=
    .ex (.ex (.ex
      (.and (substVar ψS 1)
        (.and (liftFormula (fun i : Fin 3 => i.castSucc) nextBound)
          (.and (substVar φS 3)
            (.eq (.add hadd (.var 0) (.mul hmul (.var 1) (.var 3)))
              (.add hadd (.var 1) (.mul hmul (.var 2) (.var 3)))))))))
  refine ⟨χ, C₁ ∩ C₂, isClub_inter hC₁ hC₂, fun α hα A hA => ?_⟩
  have hX : HasOrderType (definableSet φS A) (F α) := by
    rw [definableSet_fSquashImg]
    exact hasOrderType_of_strictMono_image squash_strictMono (hspec₁ α hα.1 A hA)
  have hY : HasOrderType (definableSet ψS A) (G α) := by
    rw [definableSet_fSquashImg]
    exact hasOrderType_of_strictMono_image squash_strictMono (hspec₂ α hα.2 A hA)
  have hX_mem : ∀ a ∈ definableSet φS A, 0 < a ∧ a < 1 := by
    intro a ha
    rw [definableSet_fSquashImg] at ha
    rcases ha with ⟨x, _, rfl⟩
    exact ⟨squash_pos x, squash_lt_one x⟩
  have hY_mem : ∀ b ∈ definableSet ψS A, 0 < b ∧ b < 1 := by
    intro b hb
    rw [definableSet_fSquashImg] at hb
    rcases hb with ⟨y, _, rfl⟩
    exact ⟨squash_pos y, squash_lt_one y⟩
  rcases hX with ⟨woX, htypeX⟩
  rcases hY with ⟨woY, htypeY⟩
  have : IsWellOrder (definableSet φS A) (fun a b => a.1 < b.1) := woX
  have : IsWellOrder (definableSet ψS A) (fun a b => a.1 < b.1) := woY
  let upper : definableSet ψS A → ℝ := fun b =>
    if h : {c : definableSet ψS A | b.1 < c.1}.Nonempty then (woY.wf.min _ h).1 else 1
  have hupper_gt : ∀ b : definableSet ψS A, b.1 < upper b := by
    intro b
    dsimp only [upper]
    split_ifs with h
    · exact woY.wf.min_mem _ h
    · exact (hY_mem b.1 b.2).2
  have hupper_le_next : ∀ b c : definableSet ψS A, b.1 < c.1 → upper b ≤ c.1 := by
    intro b c hbc
    dsimp only [upper]
    have hne : {d : definableSet ψS A | b.1 < d.1}.Nonempty := ⟨c, hbc⟩
    simp only [hne, ↓reduceDIte]
    by_contra hgt
    push Not at hgt
    exact woY.wf.not_lt_min {d : definableSet ψS A | b.1 < d.1} (x := c) hbc hgt
  have hupper_spec : ∀ (b : definableSet ψS A) (bp : ℝ),
      ((b.1 < bp ∧ bp ∈ definableSet ψS A ∧ ∀ c ∈ definableSet ψS A, b.1 < c → bp ≤ c) ∨
        (bp = 1 ∧ ∀ c ∈ definableSet ψS A, c ≤ b.1)) ↔ bp = upper b := by
    intro b bp
    constructor
    · rintro (⟨hbp_gt, hbp_mem, hbp_min⟩ | ⟨rfl, hmax⟩)
      · have hne : {d : definableSet ψS A | b.1 < d.1}.Nonempty := ⟨⟨bp, hbp_mem⟩, hbp_gt⟩
        dsimp only [upper]
        simp only [hne, ↓reduceDIte]
        have hmin_mem : b.1 < (woY.wf.min _ hne).1 := woY.wf.min_mem _ hne
        have hle1 : bp ≤ (woY.wf.min _ hne).1 := hbp_min _ (woY.wf.min _ hne).2 hmin_mem
        have hle2 : (woY.wf.min _ hne).1 ≤ bp := by
          by_contra hgt; push Not at hgt
          exact woY.wf.not_lt_min {d : definableSet ψS A | b.1 < d.1} (x := ⟨bp, hbp_mem⟩) hbp_gt hgt
        exact le_antisymm hle1 hle2
      · have hnot : ¬ {d : definableSet ψS A | b.1 < d.1}.Nonempty := by
          rintro ⟨d, hd⟩; exact not_lt_of_ge (hmax d.1 d.2) hd
        dsimp only [upper]
        simp only [hnot, ↓reduceDIte]
    · rintro rfl
      dsimp only [upper]
      split_ifs with h
      · left
        refine ⟨woY.wf.min_mem _ h, (woY.wf.min _ h).2, fun c hc hbc => ?_⟩
        by_contra hgt; push Not at hgt
        exact woY.wf.not_lt_min {d : definableSet ψS A | b.1 < d.1} (x := ⟨c, hc⟩) hbc hgt
      · right
        refine ⟨rfl, fun c hc => ?_⟩
        by_contra hgt; push Not at hgt
        exact h ⟨⟨c, hc⟩, hgt⟩
  let mapF : definableSet ψS A × definableSet φS A → ℝ :=
    fun p => p.1.1 + (upper p.1 - p.1.1) * p.2.1
  have hmap_strict : ∀ p q : definableSet ψS A × definableSet φS A,
      Prod.Lex (fun u v : definableSet ψS A => u.1 < v.1)
        (fun u v : definableSet φS A => u.1 < v.1) p q ↔ mapF p < mapF q := by
    intro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    have ha₁ := hX_mem a₁.1 a₁.2
    have ha₂ := hX_mem a₂.1 a₂.2
    have hlt₁ : b₁.1 < mapF (b₁, a₁) ∧ mapF (b₁, a₁) < upper b₁ := by
      dsimp only [mapF]
      have hgap : 0 < upper b₁ - b₁.1 := sub_pos.mpr (hupper_gt b₁)
      exact ⟨by nlinarith, by nlinarith⟩
    have hlt₂ : b₂.1 < mapF (b₂, a₂) ∧ mapF (b₂, a₂) < upper b₂ := by
      dsimp only [mapF]
      have hgap : 0 < upper b₂ - b₂.1 := sub_pos.mpr (hupper_gt b₂)
      exact ⟨by nlinarith, by nlinarith⟩
    constructor
    · intro hlex
      cases hlex with
      | left _ _ hb =>
          have hup : upper b₁ ≤ b₂.1 := hupper_le_next b₁ b₂ hb
          linarith [hlt₁.2, hlt₂.1]
      | right _ ha =>
          dsimp only [mapF]
          have hgap : 0 < upper b₁ - b₁.1 := sub_pos.mpr (hupper_gt b₁)
          nlinarith
    · intro hlt
      rcases lt_trichotomy b₁.1 b₂.1 with hb | hb | hb
      · exact Prod.Lex.left _ _ hb
      · have hbeq : b₁ = b₂ := Subtype.ext hb
        subst hbeq
        dsimp only [mapF] at hlt
        have hgap : 0 < upper b₁ - b₁.1 := sub_pos.mpr (hupper_gt b₁)
        have ha : a₁.1 < a₂.1 := by nlinarith
        exact Prod.Lex.right _ ha
      · have hup : upper b₂ ≤ b₁.1 := hupper_le_next b₂ b₁ hb
        linarith [hlt₁.1, hlt₂.2]
  have hdef : definableSet χ A = Set.range mapF := by
    ext z
    change Satisfies A χ (fun _ => z) ↔ _
    simp only [χ, Satisfies, satisfies_substVar, satisfies_liftFormula, nextBound,
      satisfies_fOr, satisfies_fAll, satisfies_fImp, satisfies_fLe, satisfies_fIsOne,
      evalTerm, Set.mem_range]
    constructor
    · rintro ⟨b, bp, a, hb, hnb, ha, heq⟩
      have hb' : b ∈ definableSet ψS A := by simpa [Fin.snoc] using hb
      have ha' : a ∈ definableSet φS A := by simpa [Fin.snoc] using ha
      have heq' : z + b * a = b + bp * a := by simpa [Fin.snoc] using heq
      have hbp : bp = upper ⟨b, hb'⟩ := (hupper_spec ⟨b, hb'⟩ bp).mp (by
        rcases hnb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · left
          refine ⟨by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2, fun c hc hbc => ?_⟩
          have := h3 c
          simp only [Fin.snoc] at this
          exact this ⟨hc, hbc⟩
        · right
          refine ⟨by simpa [Fin.snoc] using h1, fun c hc => ?_⟩
          have := h2 c
          simp only [Fin.snoc] at this
          exact this hc)
      refine ⟨(⟨b, hb'⟩, ⟨a, ha'⟩), ?_⟩
      dsimp only [mapF]
      rw [← hbp]
      linarith
    · rintro ⟨⟨b, a⟩, rfl⟩
      refine ⟨b.1, upper b, a.1, ?_, ?_, ?_, ?_⟩
      · simp [Fin.snoc, b.2]
      · rcases (hupper_spec b (upper b)).mpr rfl with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · left
          refine ⟨by simp [Fin.snoc, h1], by simp [Fin.snoc, h2], fun c => ?_⟩
          simp only [Fin.snoc]
          rintro ⟨hc, hbc⟩
          exact h3 c hc hbc
        · right
          refine ⟨by simp [Fin.snoc, h1], fun c => ?_⟩
          simp only [Fin.snoc]
          intro hc
          exact h2 c hc
      · simp [Fin.snoc, a.2]
      · simp only [Fin.snoc, mapF]
        change b.1 + (upper b - b.1) * a.1 + b.1 * a.1 = b.1 + upper b * a.1
        ring
  have hmap_inj : Function.Injective mapF := by
    intro p q hpq
    by_contra hne
    have htri : Prod.Lex (fun u v : definableSet ψS A => u.1 < v.1)
        (fun u v : definableSet φS A => u.1 < v.1) p q ∨
      Prod.Lex (fun u v : definableSet ψS A => u.1 < v.1)
        (fun u v : definableSet φS A => u.1 < v.1) q p := by
      rcases lt_trichotomy p.1.1 q.1.1 with hb | hb | hb
      · exact Or.inl (Prod.Lex.left _ _ hb)
      · have h1 : p.1 = q.1 := Subtype.ext hb
        rcases lt_trichotomy p.2.1 q.2.1 with ha | ha | ha
        · left; cases p; cases q; dsimp at h1; subst h1; exact Prod.Lex.right _ ha
        · exact False.elim (hne (Prod.ext h1 (Subtype.ext ha)))
        · right; cases p; cases q; dsimp at h1; subst h1; exact Prod.Lex.right _ ha
      · exact Or.inr (Prod.Lex.left _ _ hb)
    rcases htri with h | h
    · exact lt_irrefl _ (hpq ▸ (hmap_strict p q).mp h)
    · exact lt_irrefl _ (hpq ▸ (hmap_strict q p).mp h)
  let rProd : (definableSet ψS A × definableSet φS A) →
      (definableSet ψS A × definableSet φS A) → Prop :=
    Prod.Lex (fun u v : definableSet ψS A => u.1 < v.1)
      (fun u v : definableSet φS A => u.1 < v.1)
  have woProd : IsWellOrder (definableSet ψS A × definableSet φS A) rProd := inferInstance
  let e : (definableSet ψS A × definableSet φS A) ≃ definableSet χ A :=
    { toFun := fun p => ⟨mapF p, by rw [hdef]; exact Set.mem_range_self p⟩
      invFun := fun z => Classical.choose (show z.1 ∈ Set.range mapF by rw [← hdef]; exact z.2)
      left_inv := fun p => hmap_inj (Classical.choose_spec
        (show mapF p ∈ Set.range mapF by exact Set.mem_range_self p))
      right_inv := fun z => Subtype.ext (Classical.choose_spec
        (show z.1 ∈ Set.range mapF by rw [← hdef]; exact z.2)) }
  have hrel : rProd ≃r (fun u v : definableSet χ A => u.1 < v.1) :=
    { toEquiv := e
      map_rel_iff' := fun {p q} => (hmap_strict p q).symm }
  have woZ : IsWellOrder (definableSet χ A) (fun u v => u.1 < v.1) :=
    isWellOrder_of_wf (RelHomClass.wellFounded hrel.symm woProd.wf)
  refine ⟨woZ, ?_⟩
  dsimp only
  rw [← htypeX, ← htypeY, ← Ordinal.type_prod_lex]
  exact (@Ordinal.type_eq (definableSet χ A) _ _ _ woZ woProd).mpr ⟨hrel.symm⟩

private lemma isOrdinator_ring_pow : ∀ n : ℕ, 1 ≤ n → IsOrdinator .ring (fun α => α ^ n)
  | 0, h => by omega
  | 1, _ => by
      have hid : IsOrdinator .ring (fun α => α) :=
        (part1_monotonicity id).2.1 ((part1_monotonicity id).1 isOrdinator_ord_id)
      simpa [pow_one] using hid
  | n + 2, _ => by
      have ih := isOrdinator_ring_pow (n + 1) (by omega)
      have hid : IsOrdinator .ring (fun α => α) :=
        (part1_monotonicity id).2.1 ((part1_monotonicity id).1 isOrdinator_ord_id)
      have hmul := isOrdinator_mul_of_ring (L := .ring) rfl rfl ih hid
      simpa [pow_succ] using hmul

/-! ## Section 6: Automorphism Obstruction for `(ℝ; <)` and Closed Embeddings of Countable Ordinals -/

private lemma satisfies_ord_aut (h : ℝ ≃o ℝ) (A : Set ℝ) :
    ∀ {n : ℕ} (φ : RFormula .ord n) (env : Fin n → ℝ),
      Satisfies (h '' A) φ (h ∘ env) ↔ Satisfies A φ env
  | _, .eq (.var i) (.var j), env => by
      simp [Satisfies, evalTerm, h.injective.eq_iff]
  | _, .lt (.var i) (.var j), env => by
      simp [Satisfies, evalTerm, h.lt_iff_lt]
  | _, .predU (.var i), env => by
      simp [Satisfies, evalTerm, h.injective.mem_set_image]
  | _, .neg φ, env => not_congr (satisfies_ord_aut h A φ env)
  | _, .and φ ψ, env =>
      and_congr (satisfies_ord_aut h A φ env) (satisfies_ord_aut h A ψ env)
  | _, .ex φ, env => by
      simp only [Satisfies]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨h.symm y, ?_⟩
        have hcomp : h ∘ Fin.snoc env (h.symm y) = Fin.snoc (h ∘ env) y := by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        exact (satisfies_ord_aut h A φ (Fin.snoc env (h.symm y))).mp (hcomp.symm ▸ hy)
      · rintro ⟨x, hx⟩
        refine ⟨h x, ?_⟩
        have hcomp : h ∘ Fin.snoc env x = Fin.snoc (h ∘ env) (h x) := by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        exact hcomp ▸ (satisfies_ord_aut h A φ (Fin.snoc env x)).mpr hx

private noncomputable def localBump (u v x y : ℝ) (t : ℝ) : ℝ :=
  if t ≤ u then t
  else if t ≤ x then u + (y - u) / (x - u) * (t - u)
  else if t < v then y + (v - y) / (v - x) * (t - x)
  else t

private lemma localBump_strictMono {u v x y : ℝ} (hux : u < x) (hxv : x < v)
    (huy : u < y) (hyv : y < v) : StrictMono (localBump u v x y) := by
  have hx0 : 0 < x - u := sub_pos.mpr hux
  have hvx : 0 < v - x := sub_pos.mpr hxv
  have hy0 : 0 < y - u := sub_pos.mpr huy
  have hvy : 0 < v - y := sub_pos.mpr hyv
  have h1 : 0 < (y - u) / (x - u) := div_pos hy0 hx0
  have h2 : 0 < (v - y) / (v - x) := div_pos hvy hvx
  intro a b hab
  unfold localBump
  split_ifs with ha1 hb1 hb2 hb3 ha2 hb4 hb5 hb6 ha3 hb7 hb8 hb9
  · exact hab
  · have : 0 < (y - u) / (x - u) * (b - u) := mul_pos h1 (sub_pos.mpr (lt_of_not_ge hb1))
    linarith
  · have : 0 < (v - y) / (v - x) * (b - x) := mul_pos h2 (sub_pos.mpr (lt_of_not_ge hb2))
    linarith
  · linarith
  · linarith
  · nlinarith
  · have hle : u + (y - u) / (x - u) * (a - u) ≤ y := by
      have : (y - u) / (x - u) * (a - u) ≤ (y - u) / (x - u) * (x - u) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1)
      rw [div_mul_cancel₀ _ (ne_of_gt hx0)] at this
      linarith
    have hgt : y < y + (v - y) / (v - x) * (b - x) := by
      have : 0 < (v - y) / (v - x) * (b - x) := mul_pos h2 (sub_pos.mpr (lt_of_not_ge hb5))
      linarith
    linarith
  · have hle : u + (y - u) / (x - u) * (a - u) ≤ y := by
      have : (y - u) / (x - u) * (a - u) ≤ (y - u) / (x - u) * (x - u) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1)
      rw [div_mul_cancel₀ _ (ne_of_gt hx0)] at this
      linarith
    linarith
  · linarith
  · linarith
  · nlinarith
  · have hlt : y + (v - y) / (v - x) * (a - x) < v := by
      have : (v - y) / (v - x) * (a - x) < (v - y) / (v - x) * (v - x) :=
        mul_lt_mul_of_pos_left (by linarith) h2
      rw [div_mul_cancel₀ _ (ne_of_gt hvx)] at this
      linarith
    linarith
  · linarith
  · linarith
  · linarith
  · exact hab

private noncomputable def localBumpIso {u v x y : ℝ} (hux : u < x) (hxv : x < v)
    (huy : u < y) (hyv : y < v) : ℝ ≃o ℝ :=
  { toFun := localBump u v x y
    invFun := localBump u v y x
    left_inv := fun t => by
      have hx0 : x - u ≠ 0 := ne_of_gt (sub_pos.mpr hux)
      have hvx : v - x ≠ 0 := ne_of_gt (sub_pos.mpr hxv)
      have hy0 : y - u ≠ 0 := ne_of_gt (sub_pos.mpr huy)
      have hvy : v - y ≠ 0 := ne_of_gt (sub_pos.mpr hyv)
      have h1 : 0 < (y - u) / (x - u) := div_pos (sub_pos.mpr huy) (sub_pos.mpr hux)
      have h2 : 0 < (v - y) / (v - x) := div_pos (sub_pos.mpr hyv) (sub_pos.mpr hxv)
      unfold localBump
      by_cases ht1 : t ≤ u
      · simp [ht1]
      · by_cases ht2 : t ≤ x
        · simp only [ht1, ht2, ↓reduceIte]
          have hgt_u : ¬ (u + (y - u) / (x - u) * (t - u) ≤ u) := by
            push Not
            have : 0 < (y - u) / (x - u) * (t - u) := mul_pos h1 (sub_pos.mpr (lt_of_not_ge ht1))
            linarith
          have hle_y : u + (y - u) / (x - u) * (t - u) ≤ y := by
            have : (y - u) / (x - u) * (t - u) ≤ (y - u) / (x - u) * (x - u) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1)
            rw [div_mul_cancel₀ _ hx0] at this; linarith
          simp only [hgt_u, hle_y, ↓reduceIte]
          field_simp [hx0, hy0]; ring
        · by_cases ht3 : t < v
          · simp only [ht1, ht2, ht3, ↓reduceIte]
            have hgt_y : ¬ (y + (v - y) / (v - x) * (t - x) ≤ y) := by
              push Not
              have : 0 < (v - y) / (v - x) * (t - x) := mul_pos h2 (sub_pos.mpr (lt_of_not_ge ht2))
              linarith
            have hgt_u : ¬ (y + (v - y) / (v - x) * (t - x) ≤ u) := by
              intro h; exact hgt_y (le_trans h (le_of_lt huy))
            have hlt_v : y + (v - y) / (v - x) * (t - x) < v := by
              have : (v - y) / (v - x) * (t - x) < (v - y) / (v - x) * (v - x) :=
                mul_lt_mul_of_pos_left (by linarith) h2
              rw [div_mul_cancel₀ _ hvx] at this; linarith
            simp only [hgt_u, hgt_y, hlt_v, ↓reduceIte]
            field_simp [hvx, hvy]; ring
          · simp only [ht1, ht2, ht3, ↓reduceIte]
            have hny : ¬ t ≤ y := by linarith
            simp [hny]
    right_inv := fun t => by
      have hx0 : x - u ≠ 0 := ne_of_gt (sub_pos.mpr hux)
      have hvx : v - x ≠ 0 := ne_of_gt (sub_pos.mpr hxv)
      have hy0 : y - u ≠ 0 := ne_of_gt (sub_pos.mpr huy)
      have hvy : v - y ≠ 0 := ne_of_gt (sub_pos.mpr hyv)
      have h1 : 0 < (x - u) / (y - u) := div_pos (sub_pos.mpr hux) (sub_pos.mpr huy)
      have h2 : 0 < (v - x) / (v - y) := div_pos (sub_pos.mpr hxv) (sub_pos.mpr hyv)
      unfold localBump
      by_cases ht1 : t ≤ u
      · simp [ht1]
      · by_cases ht2 : t ≤ y
        · simp only [ht1, ht2, ↓reduceIte]
          have hgt_u : ¬ (u + (x - u) / (y - u) * (t - u) ≤ u) := by
            push Not
            have : 0 < (x - u) / (y - u) * (t - u) := mul_pos h1 (sub_pos.mpr (lt_of_not_ge ht1))
            linarith
          have hle_x : u + (x - u) / (y - u) * (t - u) ≤ x := by
            have : (x - u) / (y - u) * (t - u) ≤ (x - u) / (y - u) * (y - u) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1)
            rw [div_mul_cancel₀ _ hy0] at this; linarith
          simp only [hgt_u, hle_x, ↓reduceIte]
          field_simp [hx0, hy0]; ring
        · by_cases ht3 : t < v
          · simp only [ht1, ht2, ht3, ↓reduceIte]
            have hgt_x : ¬ (x + (v - x) / (v - y) * (t - y) ≤ x) := by
              push Not
              have : 0 < (v - x) / (v - y) * (t - y) := mul_pos h2 (sub_pos.mpr (lt_of_not_ge ht2))
              linarith
            have hgt_u : ¬ (x + (v - x) / (v - y) * (t - y) ≤ u) := by
              intro h; exact hgt_x (le_trans h (le_of_lt hux))
            have hlt_v : x + (v - x) / (v - y) * (t - y) < v := by
              have : (v - x) / (v - y) * (t - y) < (v - x) / (v - y) * (v - y) :=
                mul_lt_mul_of_pos_left (by linarith) h2
              rw [div_mul_cancel₀ _ hvy] at this; linarith
            simp only [hgt_u, hgt_x, hlt_v, ↓reduceIte]
            field_simp [hvx, hvy]; ring
          · simp only [ht1, ht2, ht3, ↓reduceIte]
            have hnx : ¬ t ≤ x := by linarith
            simp [hnx]
    map_rel_iff' := fun {a b} => (localBump_strictMono hux hxv huy hyv).le_iff_le }

private lemma definableSet_ord_subset_of_closed {φ : RFormula .ord 1} {A : Set ℝ}
    (hclosed : IsClosed A) {β : Ordinal.{0}} (hwo : HasOrderType (definableSet φ A) β) :
    definableSet φ A ⊆ A := by
  intro x hx
  by_contra hxA
  have hopen : IsOpen Aᶜ := hclosed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen x hxA with ⟨ε, hε, hball⟩
  have hsub_ivl : Set.Ioo (x - ε) (x + ε) ⊆ definableSet φ A := by
    intro y hy
    have hux : x - ε < x := by linarith
    have hxv : x < x + ε := by linarith
    let h := localBumpIso hux hxv hy.1 hy.2
    have hfixA : h '' A = A := by
      ext a
      constructor
      · rintro ⟨a₀, ha₀, rfl⟩
        have hout : a₀ ≤ x - ε ∨ x + ε ≤ a₀ := by
          by_contra hin
          push Not at hin
          have hdist : dist a₀ x < ε := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith
          exact hball hdist ha₀
        have heq : h a₀ = a₀ := by
          change localBump (x - ε) (x + ε) x y a₀ = a₀
          unfold localBump
          rcases hout with h1 | h2
          · simp [h1]
          · have h1 : ¬ a₀ ≤ x - ε := by linarith
            have h2' : ¬ a₀ ≤ x := by linarith
            have h3 : ¬ a₀ < x + ε := not_lt.mpr h2
            simp [h1, h2', h3]
        rwa [heq]
      · intro ha
        have hout : a ≤ x - ε ∨ x + ε ≤ a := by
          by_contra hin
          push Not at hin
          have hdist : dist a x < ε := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith
          exact hball hdist ha
        have heq : h a = a := by
          change localBump (x - ε) (x + ε) x y a = a
          unfold localBump
          rcases hout with h1 | h2
          · simp [h1]
          · have h1 : ¬ a ≤ x - ε := by linarith
            have h2' : ¬ a ≤ x := by linarith
            have h3 : ¬ a < x + ε := not_lt.mpr h2
            simp [h1, h2', h3]
        exact ⟨a, ha, heq⟩
    have hhx : h x = y := by
      change localBump (x - ε) (x + ε) x y x = y
      unfold localBump
      have h1 : ¬ x ≤ x - ε := by linarith
      have h2 : x ≤ x := le_refl x
      have hx0 : x - (x - ε) ≠ 0 := by linarith
      simp only [h1, h2, ↓reduceIte]
      rw [div_mul_cancel₀ _ hx0]; ring
    have hsat := (satisfies_ord_aut h A φ (fun _ => x)).mpr hx
    rw [hfixA] at hsat
    have hfun : h ∘ (fun _ : Fin 1 => x) = (fun _ : Fin 1 => y) := by
      funext _; exact hhx
    rwa [hfun] at hsat
  rcases hwo with ⟨wo, _⟩
  let seq : ℕ → definableSet φ A := fun n =>
    ⟨x + ε / (n + 2 : ℝ), hsub_ivl ⟨by
      have : (0 : ℝ) < ε / (n + 2 : ℝ) := by positivity
      linarith, by
      have h2 : (1 : ℝ) < (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : ε / (n + 2 : ℝ) < ε := div_lt_self hε h2
      linarith⟩⟩
  have hdesc : ∀ n, (seq (n + 1)).1 < (seq n).1 := fun n => by
    dsimp only [seq]
    have : ε / ((n + 1 : ℕ) + 2 : ℝ) < ε / (n + 2 : ℝ) := by
      apply div_lt_div_of_pos_left hε (by positivity)
      push_cast; linarith
    linarith
  have hne : (Set.range seq).Nonempty := ⟨seq 0, ⟨0, rfl⟩⟩
  let m := wo.wf.min (Set.range seq) hne
  rcases wo.wf.min_mem (Set.range seq) hne with ⟨k, hk⟩
  have hlt : (seq (k + 1)).1 < m.1 := by
    have hval : (seq k).1 = m.1 := congr_arg Subtype.val hk
    rw [← hval]
    exact hdesc k
  exact wo.wf.not_lt_min (Set.range seq) (x := seq (k + 1)) ⟨k + 1, rfl⟩ hlt

-- Reusable helper: union of strictly ordered blocks matching a cofinal sequence `f : ℕ → Ordinal`
private lemma hasOrderType_iUnion_blocks {β : Ordinal.{0}} {f : ℕ → Ordinal.{0}}
    {S : ℕ → Set ℝ}
    (hf0 : f 0 = 0) (hf_lt : ∀ n, f n < β) (hf_mono : StrictMono f)
    (hf_cof : ∀ o < β, ∃ n, o < f n)
    (hblocks : ∀ n, HasOrderType (S n) (f (n + 1) - f n))
    (hlt_blocks : ∀ {n m : ℕ}, n < m → ∀ x ∈ S n, ∀ y ∈ S m, x < y) :
    HasOrderType (⋃ n, S n) β := by
  classical
  have hblock_iso : ∀ n, Nonempty ((fun x y : S n => x.1 < y.1) ≃r
      (fun x y : Set.Ico (f n) (f (n + 1)) => x.1 < y.1)) := by
    intro n
    have hfn_le : f n ≤ f (n + 1) := le_of_lt (hf_mono (Nat.lt_succ_self n))
    have hsub_eq : f n + (f (n + 1) - f n) = f (n + 1) := Ordinal.add_sub_cancel_of_le hfn_le
    have hIco_iso : (fun x y : Set.Iio (f (n + 1) - f n) => x.1 < y.1) ≃r
        (fun x y : Set.Ico (f n) (f (n + 1)) => x.1 < y.1) :=
      { toFun := fun z => ⟨f n + z.1,
          ⟨le_add_right (le_refl (f n)), by
            have := (add_lt_add_iff_left (f n)).mpr z.2
            rwa [hsub_eq] at this⟩⟩
        invFun := fun z => ⟨z.1 - f n, by
          have h1 : f n + (z.1 - f n) = z.1 := Ordinal.add_sub_cancel_of_le z.2.1
          have h2 : f n + (z.1 - f n) < f n + (f (n + 1) - f n) := by
            rw [h1, hsub_eq]; exact z.2.2
          exact (add_lt_add_iff_left (f n)).mp h2⟩
        left_inv := fun z => Subtype.ext (Ordinal.add_sub_cancel (f n) z.1)
        right_inv := fun z => Subtype.ext (Ordinal.add_sub_cancel_of_le z.2.1)
        map_rel_iff' := fun {u v} => add_lt_add_iff_left (f n) }
    rcases hasOrderType_iff_relIso_Iio.mp (hblocks n) with ⟨e1⟩
    exact ⟨e1.trans hIco_iso⟩
  let eBlock : ∀ n, (fun x y : S n => x.1 < y.1) ≃r
      (fun x y : Set.Ico (f n) (f (n + 1)) => x.1 < y.1) := fun n => Classical.choice (hblock_iso n)
  have hcover : ∀ o < β, ∃ n, f n ≤ o ∧ o < f (n + 1) := by
    intro o ho
    have hex : ∃ m, o < f m := hf_cof o ho
    let m := Nat.find hex
    have hm : o < f m := Nat.find_spec hex
    have hm0 : m ≠ 0 := by intro h; rw [h, hf0] at hm; exact not_lt_bot hm
    rcases Nat.exists_eq_succ_of_ne_zero hm0 with ⟨n, hn⟩
    refine ⟨n, le_of_not_gt (Nat.find_min hex ?_), ?_⟩
    · change n < m
      omega
    · simpa [hn] using hm
  have hblock_uniq : ∀ {n m : ℕ} {x : ℝ}, x ∈ S n → x ∈ S m → n = m := by
    intro n m x hn hm
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (lt_irrefl x (hlt_blocks h x hn x hm))
    · exact h
    · exact False.elim (lt_irrefl x (hlt_blocks h x hm x hn))
  have hIco_uniq : ∀ {n m : ℕ} {o : Ordinal.{0}},
      f n ≤ o → o < f (n + 1) → f m ≤ o → o < f (m + 1) → n = m := by
    intro n m o h1 h2 h3 h4
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (not_lt_of_ge (le_trans (hf_mono.monotone h) h3) h2)
    · exact h
    · exact False.elim (not_lt_of_ge (le_trans (hf_mono.monotone h) h1) h4)
  let U : Set ℝ := ⋃ n, S n
  let toIio : U → Set.Iio β := fun x =>
    let n := Classical.choose (Set.mem_iUnion.mp x.2)
    let hxn := Classical.choose_spec (Set.mem_iUnion.mp x.2)
    let y := eBlock n ⟨x.1, hxn⟩
    ⟨y.1, lt_trans y.2.2 (hf_lt (n + 1))⟩
  let ofIio : Set.Iio β → U := fun o =>
    let n := Classical.choose (hcover o.1 o.2)
    let hn := Classical.choose_spec (hcover o.1 o.2)
    let x := (eBlock n).symm ⟨o.1, hn⟩
    ⟨x.1, Set.mem_iUnion.mpr ⟨n, x.2⟩⟩
  have hto_of : ∀ o : Set.Iio β, toIio (ofIio o) = o := by
    intro o
    let n := Classical.choose (hcover o.1 o.2)
    let hn := Classical.choose_spec (hcover o.1 o.2)
    let x := (eBlock n).symm ⟨o.1, hn⟩
    have hmem : x.1 ∈ U := Set.mem_iUnion.mpr ⟨n, x.2⟩
    let m := Classical.choose (Set.mem_iUnion.mp hmem)
    have hxm : x.1 ∈ S m := Classical.choose_spec (Set.mem_iUnion.mp hmem)
    have hmn : m = n := hblock_uniq hxm x.2
    apply Subtype.ext
    change (eBlock m ⟨x.1, hxm⟩).1 = o.1
    have hcast : ∀ (k : ℕ) (hk : x.1 ∈ S k) (heq : k = n),
        (eBlock k ⟨x.1, hk⟩).1 = (eBlock n ⟨x.1, x.2⟩).1 := by
      intro k hk heq; subst heq; rfl
    rw [hcast m hxm hmn]
    exact congr_arg Subtype.val ((eBlock n).apply_symm_apply ⟨o.1, hn⟩)
  have hof_to : ∀ x : U, ofIio (toIio x) = x := by
    intro x
    let n := Classical.choose (Set.mem_iUnion.mp x.2)
    let hxn := Classical.choose_spec (Set.mem_iUnion.mp x.2)
    let y := eBlock n ⟨x.1, hxn⟩
    have hy_lt : y.1 < β := lt_trans y.2.2 (hf_lt (n + 1))
    let m := Classical.choose (hcover y.1 hy_lt)
    have hm := Classical.choose_spec (hcover y.1 hy_lt)
    have hmn : m = n := hIco_uniq hm.1 hm.2 y.2.1 y.2.2
    apply Subtype.ext
    change ((eBlock m).symm ⟨y.1, hm⟩).1 = x.1
    have hcast : ∀ (k : ℕ) (hk : f k ≤ y.1 ∧ y.1 < f (k + 1)) (heq : k = n),
        ((eBlock k).symm ⟨y.1, hk⟩).1 = ((eBlock n).symm ⟨y.1, y.2⟩).1 := by
      intro k hk heq; subst heq; rfl
    rw [hcast m hm hmn]
    exact congr_arg Subtype.val ((eBlock n).symm_apply_apply ⟨x.1, hxn⟩)
  have hto_lt : ∀ x₁ x₂ : U, x₁.1 < x₂.1 ↔ (toIio x₁).1 < (toIio x₂).1 := by
    intro x₁ x₂
    let n₁ := Classical.choose (Set.mem_iUnion.mp x₁.2)
    have hx₁ := Classical.choose_spec (Set.mem_iUnion.mp x₁.2)
    let n₂ := Classical.choose (Set.mem_iUnion.mp x₂.2)
    have hx₂ := Classical.choose_spec (Set.mem_iUnion.mp x₂.2)
    change x₁.1 < x₂.1 ↔ (eBlock n₁ ⟨x₁.1, hx₁⟩).1 < (eBlock n₂ ⟨x₂.1, hx₂⟩).1
    rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · constructor
      · intro _
        exact lt_of_lt_of_le (eBlock n₁ ⟨x₁.1, hx₁⟩).2.2
          (le_trans (hf_mono.monotone hlt) (eBlock n₂ ⟨x₂.1, hx₂⟩).2.1)
      · intro _; exact hlt_blocks hlt x₁.1 hx₁ x₂.1 hx₂
    · have hcast : ∀ (k : ℕ) (hk : x₂.1 ∈ S k) (hkn : n₁ = k),
          (x₁.1 < x₂.1 ↔ (eBlock n₁ ⟨x₁.1, hx₁⟩).1 < (eBlock k ⟨x₂.1, hk⟩).1) := by
        intro k hk hkn; subst hkn
        exact ((eBlock n₁).map_rel_iff (a := ⟨x₁.1, hx₁⟩) (b := ⟨x₂.1, hk⟩)).symm
      exact hcast n₂ hx₂ heq
    · constructor
      · intro h; exact False.elim (lt_irrefl x₁.1 (lt_trans h (hlt_blocks hgt x₂.1 hx₂ x₁.1 hx₁)))
      · intro h
        have h1 : (eBlock n₂ ⟨x₂.1, hx₂⟩).1 < f (n₂ + 1) := (eBlock n₂ ⟨x₂.1, hx₂⟩).2.2
        have h2 : f (n₂ + 1) ≤ f n₁ := hf_mono.monotone hgt
        have h3 : f n₁ ≤ (eBlock n₁ ⟨x₁.1, hx₁⟩).1 := (eBlock n₁ ⟨x₁.1, hx₁⟩).2.1
        exact False.elim (lt_irrefl _ (lt_trans h (lt_of_lt_of_le h1 (le_trans h2 h3))))
  exact hasOrderType_iff_relIso_Iio.mpr
    ⟨{ toFun := toIio, invFun := ofIio, left_inv := hof_to, right_inv := hto_of,
       map_rel_iff' := fun {x₁ x₂} => (hto_lt x₁ x₂).symm }⟩

private lemma exists_pred_of_not_limit {β : Ordinal.{0}} (h0 : β ≠ 0) (hlim : ¬ Order.IsSuccLimit β) :
    ∃ γ : Ordinal.{0}, γ + 1 = β := by
  have hnotmin : ¬ IsMin β := fun h => h0 (le_antisymm (h (bot_le)) bot_le)
  have hnotpre : ¬ Order.IsSuccPrelimit β := fun hpre => hlim ⟨hnotmin, hpre⟩
  unfold Order.IsSuccPrelimit at hnotpre
  push Not at hnotpre
  rcases hnotpre with ⟨γ, hcov⟩
  exact ⟨γ, by simpa [Order.succ_eq_add_one] using hcov.succ_eq⟩

private lemma exists_cofinal_succ_seq {β : Ordinal.{0}} (hβ : β < omega1)
    (hlim : Order.IsSuccLimit β) :
    ∃ f : ℕ → Ordinal.{0},
      f 0 = 0 ∧ (∀ n, f n < β) ∧ StrictMono f ∧ (∀ o < β, ∃ n, o < f n) ∧
      (∀ n, ∃ δ : Ordinal.{0}, δ < β ∧ f (n + 1) - f n = δ + 1) := by
  have h0 : β ≠ 0 := ne_of_gt hlim.bot_lt
  have hcnt : (Set.Iio β).Countable := countable_Iio_of_lt_omega1 hβ
  have hne_Iio : (Set.Iio β).Nonempty := ⟨0, hlim.bot_lt⟩
  rcases hcnt.exists_eq_range hne_Iio with ⟨g, hg⟩
  have hg_lt : ∀ n, g n < β := fun n => by
    have : g n ∈ Set.Iio β := by rw [hg]; exact Set.mem_range_self n
    exact this
  let f : ℕ → Ordinal.{0} := Nat.rec 0 (fun n prev => max (prev + 1) (g n + 1))
  have hf_lt : ∀ n, f n < β := by
    intro n
    induction n with
    | zero => exact hlim.bot_lt
    | succ k ihk =>
        dsimp only [f]
        refine max_lt ?_ ?_
        · simpa [Order.succ_eq_add_one] using hlim.succ_lt ihk
        · simpa [Order.succ_eq_add_one] using hlim.succ_lt (hg_lt k)
  have hf_step : ∀ n, f n < f (n + 1) := fun n =>
    lt_of_lt_of_le (Order.lt_succ (f n)) (le_max_left _ _)
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_step
  have hf_cof : ∀ o < β, ∃ n, o < f n := by
    intro o ho
    have ho_mem : o ∈ Set.range g := by rw [← hg]; exact ho
    rcases ho_mem with ⟨n, rfl⟩
    exact ⟨n + 1, lt_of_lt_of_le (Order.lt_succ (g n)) (le_max_right _ _)⟩
  refine ⟨f, rfl, hf_lt, hf_mono, hf_cof, fun n => ?_⟩
  let p : Ordinal.{0} := max (f n) (g n)
  have hp_eq : f (n + 1) = p + 1 := by dsimp only [f, p]; rw [max_add_add_right]
  let δ : Ordinal.{0} := p - f n
  have hadd_p : f n + δ = p := Ordinal.add_sub_cancel_of_le (le_max_left _ _)
  have hδ_lt : δ < β := lt_of_le_of_lt (Ordinal.sub_le_self p (f n)) (max_lt (hf_lt n) (hg_lt n))
  have hsub_eq : f (n + 1) - f n = δ + 1 := by
    have : f n + (δ + 1) = f (n + 1) := by rw [← add_assoc, hadd_p, hp_eq]
    rw [← this, Ordinal.add_sub_cancel]
  exact ⟨δ, hδ_lt, hsub_eq⟩

private lemma exists_closed_succ_embedding :
    ∀ (β : Ordinal.{0}), β < omega1 →
      ∀ (a b : ℝ), a < b →
        ∃ S : Set ℝ, IsClosed S ∧ S ⊆ Set.Icc a b ∧ HasOrderType S (β + 1) := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
  intro hβ a b hab
  by_cases h0 : β = 0
  · subst h0
    refine ⟨{a}, isClosed_singleton, Set.singleton_subset_iff.mpr ⟨le_refl a, le_of_lt hab⟩, ?_⟩
    simpa using hasOrderType_singleton a
  · by_cases hlim : Order.IsSuccLimit β
    · rcases exists_cofinal_succ_seq hβ hlim with ⟨f, hf0, hf_lt, hf_mono, hf_cof, hpred⟩
      let c : ℕ → ℝ := fun n => b - (b - a) / (2 : ℝ) ^ n
      let d : ℕ → ℝ := fun n => b - 3 * (b - a) / (4 * (2 : ℝ) ^ n)
      have hcd : ∀ n, c n < d n := fun n => by
        dsimp only [c, d]
        have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have : 3 * (b - a) / (4 * (2 : ℝ) ^ n) < (b - a) / (2 : ℝ) ^ n := by
          rw [div_lt_div_iff₀ (by positivity) hpow]; nlinarith
        linarith
      have hdc : ∀ n, d n < c (n + 1) := fun n => by
        dsimp only [c, d]
        have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have : (b - a) / (2 : ℝ) ^ (n + 1) < 3 * (b - a) / (4 * (2 : ℝ) ^ n) := by
          rw [pow_succ, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hc_ge : ∀ n, a ≤ c n := fun n => by
        dsimp only [c]
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have : (b - a) / (2 : ℝ) ^ n ≤ b - a := div_le_self (by linarith) hpow
        linarith
      have hd_lt : ∀ n, d n < b := fun n => by
        dsimp only [d]
        have : (0 : ℝ) < 3 * (b - a) / (4 * (2 : ℝ) ^ n) := by positivity
        linarith
      let chosen : ∀ n : ℕ, {S : Set ℝ // IsClosed S ∧ S ⊆ Set.Icc (c n) (d n) ∧
          HasOrderType S (f (n + 1) - f n)} := fun n =>
        let hδ := Classical.choose_spec (hpred n)
        let hres := ih (Classical.choose (hpred n)) hδ.1 (lt_trans hδ.1 hβ) (c n) (d n) (hcd n)
        ⟨Classical.choose hres, (Classical.choose_spec hres).1, (Classical.choose_spec hres).2.1,
          Eq.mp (congr_arg (HasOrderType (Classical.choose hres)) hδ.2.symm)
            (Classical.choose_spec hres).2.2⟩
      let U : Set ℝ := ⋃ n, (chosen n).1
      let S : Set ℝ := U ∪ {b}
      have hS_sub : S ⊆ Set.Icc a b := by
        rintro x (hx | hx)
        · rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
          have hsub := (chosen n).2.2.1 hxn
          exact ⟨le_trans (hc_ge n) hsub.1, le_of_lt (lt_of_le_of_lt hsub.2 (hd_lt n))⟩
        · rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact ⟨le_of_lt hab, le_refl b⟩
      have hS_closed : IsClosed S := by
        rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro x hx
        have hxb : x ≠ b := fun h => hx (Or.inr h)
        by_cases hgt : b < x
        · refine ⟨x - b, sub_pos.mpr hgt, fun y hy hyS => ?_⟩
          have hyle : y ≤ b := (hS_sub hyS).2
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
          linarith
        · have hlt_b : x < b := lt_of_le_of_ne (le_of_not_gt hgt) hxb
          obtain ⟨N, hN⟩ : ∃ N : ℕ, x < c N := by
            obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (b - x))
            refine ⟨N, ?_⟩
            dsimp only [c]
            have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
            have hdiv : (b - a) / (2 : ℝ) ^ N < b - x := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : (b - a) / (b - x) < (2 : ℝ) ^ N := lt_trans hN h2N
              rw [div_lt_iff₀ (sub_pos.mpr hlt_b)] at h1
              linarith
            linarith
          let F : Set ℝ := ⋃ n : Fin N, (chosen n.1).1
          have hF_closed : IsClosed F := isClosed_iUnion_of_finite fun n => (chosen n.1).2.1
          have hxF : x ∉ F := fun h => by
            rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
            exact hx (Or.inl (Set.mem_iUnion.mpr ⟨n.1, hn⟩))
          rcases Metric.isOpen_iff.mp hF_closed.isOpen_compl x hxF with ⟨δ₁, hδ₁, hball₁⟩
          let δ := min δ₁ (c N - x)
          refine ⟨δ, lt_min hδ₁ (sub_pos.mpr hN), fun y hy hyS => ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
          have hy_lt_cN : y < c N := by
            have : δ ≤ c N - x := min_le_right _ _
            linarith
          have hy_lt_b : y < b := lt_trans hy_lt_cN (lt_trans (hcd N) (hd_lt N))
          rcases hyS with hyU | hyb
          · rcases Set.mem_iUnion.mp hyU with ⟨n, hyn⟩
            by_cases hn : n < N
            · have hy_b1 : y ∈ Metric.ball x δ₁ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                have : δ ≤ δ₁ := min_le_left _ _
                constructor <;> linarith
              exact hball₁ hy_b1 (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hyn⟩)
            · have hcN_le : c N ≤ c n := by
                have hle : N ≤ n := Nat.le_of_not_lt hn
                dsimp only [c]
                have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hle
                have : (b - a) / (2 : ℝ) ^ n ≤ (b - a) / (2 : ℝ) ^ N :=
                  div_le_div_of_nonneg_left (by linarith) (by positivity) hpow
                linarith
              have hcn_le_y : c n ≤ y := ((chosen n).2.2.1 hyn).1
              linarith
          · rw [Set.mem_singleton_iff] at hyb
            exact lt_irrefl b (hyb ▸ hy_lt_b)
      have hlt_blocks : ∀ {n m : ℕ}, n < m → ∀ x ∈ (chosen n).1, ∀ y ∈ (chosen m).1, x < y := by
        intro n m hnm x hx y hy
        have hx_le : x ≤ d n := ((chosen n).2.2.1 hx).2
        have hy_ge : c m ≤ y := ((chosen m).2.2.1 hy).1
        have hcm : c (n + 1) ≤ c m := by
          dsimp only [c]
          have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hnm
          have : (b - a) / (2 : ℝ) ^ m ≤ (b - a) / (2 : ℝ) ^ (n + 1) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hpow
          linarith
        linarith [hdc n]
      have hU_ot : HasOrderType U β :=
        hasOrderType_iUnion_blocks hf0 hf_lt hf_mono hf_cof (fun n => (chosen n).2.2.2) hlt_blocks
      refine ⟨S, hS_closed, hS_sub, hasOrderType_union_lt hU_ot (hasOrderType_singleton b) fun x hx y hy => ?_⟩
      rw [Set.mem_singleton_iff] at hy
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact hy ▸ lt_of_le_of_lt ((chosen n).2.2.1 hxn).2 (hd_lt n)
    · rcases exists_pred_of_not_limit h0 hlim with ⟨γ, hγ_eq⟩
      have hγ_lt : γ < β := hγ_eq ▸ Order.lt_succ γ
      have ham : a < (a + b) / 2 := by linarith
      have hmb : (a + b) / 2 < b := by linarith
      rcases ih γ hγ_lt (lt_trans hγ_lt hβ) a ((a + b) / 2) ham with ⟨S₀, hS₀_cl, hS₀_sub, hS₀_ot⟩
      refine ⟨S₀ ∪ {b}, hS₀_cl.union isClosed_singleton, ?_, ?_⟩
      · rintro x (hx | hx)
        · exact ⟨(hS₀_sub hx).1, le_of_lt (lt_of_le_of_lt (hS₀_sub hx).2 hmb)⟩
        · rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact ⟨le_of_lt hab, le_refl b⟩
      · rw [← hγ_eq]
        exact hasOrderType_union_lt hS₀_ot (hasOrderType_singleton b) fun x hx y hy => by
          rw [Set.mem_singleton_iff] at hy
          exact hy ▸ lt_of_le_of_lt (hS₀_sub hx).2 hmb

private lemma exists_closed_embedding {α : Ordinal.{0}} (hα : α < omega1) :
    ∃ A : Set ℝ, IsClosed A ∧ HasOrderType A α := by
  by_cases h0 : α = 0
  · exact ⟨∅, isClosed_empty, h0 ▸ hasOrderType_empty⟩
  · by_cases hlim : Order.IsSuccLimit α
    · rcases exists_cofinal_succ_seq hα hlim with ⟨f, hf0, hf_lt, hf_mono, hf_cof, hpred⟩
      let chosen : ∀ n : ℕ, {S : Set ℝ // IsClosed S ∧ S ⊆ Set.Icc (n : ℝ) ((n : ℝ) + 1 / 2) ∧
          HasOrderType S (f (n + 1) - f n)} := fun n =>
        let hδ := Classical.choose_spec (hpred n)
        let hres := exists_closed_succ_embedding (Classical.choose (hpred n))
          (lt_trans hδ.1 hα) (n : ℝ) ((n : ℝ) + 1 / 2) (by linarith)
        ⟨Classical.choose hres, (Classical.choose_spec hres).1, (Classical.choose_spec hres).2.1,
          Eq.mp (congr_arg (HasOrderType (Classical.choose hres)) hδ.2.symm)
            (Classical.choose_spec hres).2.2⟩
      let U : Set ℝ := ⋃ n, (chosen n).1
      have hU_closed : IsClosed U := by
        rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro x hx
        obtain ⟨N, hN⟩ := exists_nat_gt x
        let F : Set ℝ := ⋃ n : Fin N, (chosen n.1).1
        have hF_closed : IsClosed F := isClosed_iUnion_of_finite fun n => (chosen n.1).2.1
        have hxF : x ∉ F := fun h => by
          rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
          exact hx (Set.mem_iUnion.mpr ⟨n.1, hn⟩)
        rcases Metric.isOpen_iff.mp hF_closed.isOpen_compl x hxF with ⟨δ₁, hδ₁, hball₁⟩
        let δ := min δ₁ ((N : ℝ) - x)
        refine ⟨δ, lt_min hδ₁ (sub_pos.mpr hN), fun y hy hyU => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have hy_lt_N : y < (N : ℝ) := by
          have : δ ≤ (N : ℝ) - x := min_le_right _ _
          linarith
        rcases Set.mem_iUnion.mp hyU with ⟨n, hyn⟩
        by_cases hn : n < N
        · have hy_b1 : y ∈ Metric.ball x δ₁ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have : δ ≤ δ₁ := min_le_left _ _
            constructor <;> linarith
          exact hball₁ hy_b1 (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hyn⟩)
        · have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hn
          have hn_le_y : (n : ℝ) ≤ y := ((chosen n).2.2.1 hyn).1
          linarith
      have hlt_blocks : ∀ {n m : ℕ}, n < m → ∀ x ∈ (chosen n).1, ∀ y ∈ (chosen m).1, x < y := by
        intro n m hnm x hx y hy
        have hx_le : x ≤ (n : ℝ) + 1 / 2 := ((chosen n).2.2.1 hx).2
        have hy_ge : (m : ℝ) ≤ y := ((chosen m).2.2.1 hy).1
        have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
        linarith
      exact ⟨U, hU_closed,
        hasOrderType_iUnion_blocks hf0 hf_lt hf_mono hf_cof (fun n => (chosen n).2.2.2) hlt_blocks⟩
    · rcases exists_pred_of_not_limit h0 hlim with ⟨β, hβ_eq⟩
      have hβ_lt : β < omega1 := lt_trans (hβ_eq ▸ Order.lt_succ β) hα
      rcases exists_closed_succ_embedding β hβ_lt 0 1 (by norm_num) with ⟨S, hcl, _, hot⟩
      exact ⟨S, hcl, hβ_eq ▸ hot⟩

private lemma part3_ord_obstruction :
    (∀ F : Ordinal.{0} → Ordinal.{0},
      IsOrdinator .ord F → ∃ C : Set Ordinal.{0}, IsClub C ∧ ∀ α ∈ C, F α ≤ α) ∧
    ¬ IsOrdinator .ord (fun α => α ^ 2) ∧
    ¬ IsOrdinator .ord (fun α => α + 1) := by
  have hobstr : ∀ F : Ordinal.{0} → Ordinal.{0},
      IsOrdinator .ord F → ∃ C : Set Ordinal.{0}, IsClub C ∧ ∀ α ∈ C, F α ≤ α := by
    intro F ⟨φ, C, hC, hspec⟩
    refine ⟨C, hC, fun α hα => ?_⟩
    rcases exists_closed_embedding (hC.1 α hα) with ⟨A, hcl, hA⟩
    have hdef := hspec α hα A hA
    have hsub := definableSet_ord_subset_of_closed hcl hdef
    exact hasOrderType_subset_le hsub hdef hA
  refine ⟨hobstr, ?_, ?_⟩
  · intro hsq
    rcases hobstr _ hsq with ⟨C, hC, hle⟩
    rcases hC.2.1 1 (by simpa using natCast_lt_omega1 1) with ⟨α, hαC, h1lt⟩
    have hα_pos : 0 < α := lt_trans zero_lt_one h1lt
    have hlt : α < α ^ 2 := by
      rw [sq]
      have h2 : (1 : Ordinal.{0}) + 1 ≤ α := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt h1lt
      have hle : α + α ≤ α * α := by
        calc α + α = α * (1 + 1) := by rw [mul_add, mul_one]
        _ ≤ α * α := mul_le_mul_right h2 α
      have hlt_add : α < α + α := by simpa using (add_lt_add_iff_left α).mpr hα_pos
      exact lt_of_lt_of_le hlt_add hle
    exact not_lt_of_ge (hle α hαC) hlt
  · intro hsucc
    rcases hobstr _ hsucc with ⟨C, hC, hle⟩
    rcases hC.2.1 0 (by simpa using natCast_lt_omega1 0) with ⟨α, hαC, _⟩
    exact not_lt_of_ge (hle α hαC) (Order.lt_succ α)

/-! ## Section 7: Exponential Logistic Rescaling & Closure in `(ℝ; <, +, ×, exp)` -/

private lemma part4_exp_logistic_and_closure :
    (∃ ψ : RFormula .exp 2,
      ∀ x y : ℝ, Satisfies ∅ ψ (env2 x y) ↔ y = (1 + Real.exp (-x))⁻¹) ∧
    (∀ F G : Ordinal.{0} → Ordinal.{0},
      IsOrdinator .exp F → IsOrdinator .exp G →
      IsOrdinator .exp (fun α => F α + G α) ∧ IsOrdinator .exp (fun α => F α * G α)) := by
  refine ⟨?_, fun F G hF hG =>
    ⟨isOrdinator_add_of_ring rfl rfl hF hG, isOrdinator_mul_of_ring rfl rfl hF hG⟩⟩
  let ψ : RFormula .exp 2 :=
    .ex (.ex (.and (fIsOne rfl rfl (.var 2))
      (.and (fIsZero rfl (.add rfl (.var 3) (.var 0)))
        (.eq (.mul rfl (.var 1) (.add rfl (.var 2) (.exp rfl (.var 3)))) (.var 2)))))
  refine ⟨ψ, fun x y => ?_⟩
  simp only [ψ, Satisfies]
  constructor
  · rintro ⟨u, z, hu, hz, heq⟩
    have hu' : u = 1 := by
      simpa [evalTerm, Fin.snoc] using (satisfies_fIsOne (L := .exp) rfl rfl ∅ (.var 2) _).mp hu
    have hz' : z + x = 0 := by
      simpa [evalTerm, Fin.snoc, env2] using
        (satisfies_fIsZero (L := .exp) rfl ∅ (.add rfl (.var 3) (.var 0)) _).mp hz
    have heq' : y * (u + Real.exp z) = u := by simpa [evalTerm, Fin.snoc, env2] using heq
    have hz_eq : z = -x := by linarith
    rw [hu', hz_eq] at heq'
    exact eq_inv_of_mul_eq_one_left heq'
  · intro hy
    refine ⟨1, -x, ?_, ?_, ?_⟩
    · exact (satisfies_fIsOne (L := .exp) rfl rfl ∅ (.var 2) _).mpr (by simp [evalTerm, Fin.snoc])
    · exact (satisfies_fIsZero (L := .exp) rfl ∅ (.add rfl (.var 3) (.var 0)) _).mpr
        (by simp [evalTerm, Fin.snoc, env2])
    · have hpos : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
      have hev : evalTerm (.mul (L := .exp) rfl (.var 1) (.add rfl (.var 2) (.exp rfl (.var 3))))
          (Fin.snoc (Fin.snoc (env2 x y) 1) (-x)) = y * (1 + Real.exp (-x)) := by
        simp [evalTerm, Fin.snoc, env2]
      have hev2 : evalTerm (.var 2 : RTerm .exp 4) (Fin.snoc (Fin.snoc (env2 x y) 1) (-x)) = 1 := by
        simp [evalTerm, Fin.snoc]
      rw [hev, hev2, hy, inv_mul_cancel₀ (ne_of_gt hpos)]

end OMA.S_mo_453352

theorem OMA.solution : type_of% @OMA.S_mo_453352.main :=
  ⟨OMA.S_mo_453352.part1_monotonicity,
   ⟨OMA.S_mo_453352.isOrdinator_ord_id,
    OMA.S_mo_453352.isOrdinator_ord_const,
    fun _ _ hF hG =>
      ⟨OMA.S_mo_453352.isOrdinator_add_of_ring rfl rfl hF hG,
       OMA.S_mo_453352.isOrdinator_mul_of_ring rfl rfl hF hG⟩,
    fun n hn =>
      ⟨OMA.S_mo_453352.isOrdinator_ring_pow n hn,
       (OMA.S_mo_453352.part1_monotonicity _).2.2 (OMA.S_mo_453352.isOrdinator_ring_pow n hn)⟩⟩,
   OMA.S_mo_453352.part3_ord_obstruction,
   OMA.S_mo_453352.part4_exp_logistic_and_closure⟩
