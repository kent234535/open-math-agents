import OMAStatements.S_mo_456653
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_456653

open FirstOrder Language OMA.S_mo_456653

/-! ## Realization helpers -/

private lemma realize_equal_bf {M : Type*} [arithLang.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : arithLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.equal t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

private lemma realize_zeroTerm_nat {α : Type*} (v : α → ℕ) :
    (zeroTerm : arithLang.Term α).realize v = 0 := rfl

private lemma realize_oneTerm_nat {α : Type*} (v : α → ℕ) :
    (oneTerm : arithLang.Term α).realize v = 1 := rfl

private lemma realize_addTerm_nat {α : Type*} (v : α → ℕ) (t₁ t₂ : arithLang.Term α) :
    (addTerm t₁ t₂).realize v = t₁.realize v + t₂.realize v := rfl

private lemma realize_mulTerm_nat {α : Type*} (v : α → ℕ) (t₁ t₂ : arithLang.Term α) :
    (mulTerm t₁ t₂).realize v = t₁.realize v * t₂.realize v := rfl

private lemma realize_ltFormula_nat {α : Type*} {n : ℕ}
    (t₁ t₂ : arithLang.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) :
    (ltFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) := Iff.rfl

private lemma realize_sentence_not {M : Type*} [arithLang.Structure M] (φ : arithLang.Sentence) :
    (M ⊨ φ.not) ↔ ¬ (M ⊨ φ) :=
  BoundedFormula.realize_not

private lemma snoc_zero {M : Type*} (f : Fin 0 → M) (x : M) :
    (Fin.snoc f x : Fin 1 → M) 0 = x := by
  simp [Fin.snoc]

private lemma snoc_snoc_one {M : Type*} (f : Fin 0 → M) (x y : M) :
    (Fin.snoc (Fin.snoc f x : Fin 1 → M) y : Fin 2 → M) 1 = y := by
  simp [Fin.snoc]

private lemma snoc_snoc_comp_lift {M : Type*} {n : ℕ} (ys : Fin n → M) (x z : M) :
    (Fin.snoc (Fin.snoc ys x) z ∘
      fun i : Fin (n + 1) => if (i : ℕ) < n then i.castSucc else i.succ) = Fin.snoc ys z := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Function.comp_apply, Fin.snoc_last]
  · intro j
    simp [Function.comp_apply, Fin.snoc_castSucc]

/-! ## Soundness of `PA` in `ℕ` -/

private lemma pa_sound : ℕ ⊨ PA := by
  rw [Theory.model_iff]
  rintro s (hs | ⟨n, φ, rfl⟩)
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
        realize_addTerm_nat, realize_zeroTerm_nat]
    · simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
        realize_addTerm_nat, realize_oneTerm_nat, Nat.add_assoc]
    · simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
        realize_mulTerm_nat, realize_zeroTerm_nat]
    · simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
        realize_mulTerm_nat, realize_addTerm_nat, realize_oneTerm_nat, Nat.mul_add]
    · simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_not, realize_ltFormula_nat, realize_zeroTerm_nat]
    · simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, BoundedFormula.realize_sup, realize_equal_bf,
        realize_ltFormula_nat, realize_addTerm_nat, realize_oneTerm_nat, Nat.le_iff_lt_or_eq]
    · simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_not, realize_ltFormula_nat]
  · rw [Sentence.Realize, inductionAxiom, BoundedFormula.realize_alls]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      realize_equal_bf, realize_zeroTerm_nat, realize_addTerm_nat, realize_oneTerm_nat,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    intro ys ⟨hbase, hstep⟩ x
    induction x with
    | zero =>
        exact hbase 0 rfl
    | succ k ih =>
        have hk := hstep k ih (k + 1) rfl
        rw [BoundedFormula.realize_liftAt_one (Nat.le_succ n)] at hk
        simpa [snoc_snoc_comp_lift] using hk

/-! ## Canonical numeral embedding into any model of `PA` -/

private def zeroM (M : Type*) [arithLang.Structure M] : M :=
  Structure.funMap (L := arithLang) (n := 0) false Fin.elim0

private def oneM (M : Type*) [arithLang.Structure M] : M :=
  Structure.funMap (L := arithLang) (n := 0) true Fin.elim0

private def addM {M : Type*} [arithLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := arithLang) (n := 2) false ![x, y]

private def mulM {M : Type*} [arithLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := arithLang) (n := 2) true ![x, y]

private def ltM {M : Type*} [arithLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := arithLang) (n := 2) () ![x, y]

private def emb (M : Type*) [arithLang.Structure M] (n : ℕ) : M :=
  (numeral n).realize Empty.elim

private lemma realize_zeroTerm {M : Type*} [arithLang.Structure M] {α : Type*} (v : α → M) :
    (zeroTerm : arithLang.Term α).realize v = zeroM M := by
  simp [zeroTerm, zeroM, Term.realize]
  congr 1
  funext i
  exact i.elim0

private lemma realize_oneTerm {M : Type*} [arithLang.Structure M] {α : Type*} (v : α → M) :
    (oneTerm : arithLang.Term α).realize v = oneM M := by
  simp [oneTerm, oneM, Term.realize]
  congr 1
  funext i
  exact i.elim0

private lemma realize_addTerm {M : Type*} [arithLang.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : arithLang.Term α) :
    (addTerm t₁ t₂).realize v = addM (t₁.realize v) (t₂.realize v) := by
  simp [addTerm, addM, Term.realize]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma realize_mulTerm {M : Type*} [arithLang.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : arithLang.Term α) :
    (mulTerm t₁ t₂).realize v = mulM (t₁.realize v) (t₂.realize v) := by
  simp [mulTerm, mulM, Term.realize]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma realize_ltFormula {M : Type*} [arithLang.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : arithLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (ltFormula t₁ t₂).Realize v xs ↔
      ltM (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  show Structure.RelMap (L := arithLang) (n := 2) ()
      (fun i => (![t₁, t₂] i).realize (Sum.elim v xs)) ↔
    Structure.RelMap (L := arithLang) (n := 2) ()
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)]
  have h : (fun i => (![t₁, t₂] i).realize (Sum.elim v xs)) =
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private lemma emb_zero (M : Type*) [arithLang.Structure M] : emb M 0 = zeroM M :=
  realize_zeroTerm Empty.elim

private lemma emb_succ (M : Type*) [arithLang.Structure M] (n : ℕ) :
    emb M (n + 1) = addM (emb M n) (oneM M) := by
  simp [emb, numeral, realize_addTerm, realize_oneTerm]

private lemma comp_snoc {A B : Type*} {n : ℕ} (f : A → B) (xs : Fin n → A) (a : A) :
    Fin.snoc (f ∘ xs) (f a) = f ∘ Fin.snoc xs a := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j
    simp [Fin.snoc_castSucc]

private lemma realize_liftAt_last {M : Type*} [arithLang.Structure M] {n : ℕ}
    (t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M) (y : M) :
    (t.liftAt 1 n).realize (Sum.elim Empty.elim (Fin.snoc xs y)) =
      t.realize (Sum.elim Empty.elim xs) := by
  rw [Term.realize_liftAt]
  congr 1
  funext s
  cases s with
  | inl e => exact e.elim
  | inr i =>
      simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, i.isLt, ↓reduceIte]
      change (Fin.snoc xs y : Fin (n + 1) → M) i.castSucc = xs i
      simp [Fin.snoc_castSucc]

section ModelPA

variable (M : Type*) [arithLang.Structure M] [M ⊨ PA]

private lemma pa_add_zero (x : M) : addM x (zeroM M) = x := by
  have h : M ⊨ BoundedFormula.all
      (BoundedFormula.equal (addTerm (Term.var (Sum.inr 0)) zeroTerm)
        (Term.var (Sum.inr 0))) :=
    Theory.realize_sentence_of_mem PA (Or.inl (by simp))
  simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
    realize_addTerm, realize_zeroTerm, snoc_zero] using h x

private lemma pa_add_succ (x y : M) : addM x (addM y (oneM M)) = addM (addM x y) (oneM M) := by
  have h : M ⊨ BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (addTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) oneTerm))) :=
    Theory.realize_sentence_of_mem PA (Or.inl (by simp))
  simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
    realize_addTerm, realize_oneTerm, snoc_zero, snoc_snoc_one] using h x y

private lemma pa_mul_zero (x : M) : mulM x (zeroM M) = zeroM M := by
  have h : M ⊨ BoundedFormula.all
      (BoundedFormula.equal (mulTerm (Term.var (Sum.inr 0)) zeroTerm) zeroTerm) :=
    Theory.realize_sentence_of_mem PA (Or.inl (by simp))
  simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
    realize_mulTerm, realize_zeroTerm, snoc_zero] using h x

private lemma pa_mul_succ (x y : M) : mulM x (addM y (oneM M)) = addM (mulM x y) x := by
  have h : M ⊨ BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (mulTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
          (Term.var (Sum.inr 0))))) :=
    Theory.realize_sentence_of_mem PA (Or.inl (by simp))
  simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, realize_equal_bf,
    realize_mulTerm, realize_addTerm, realize_oneTerm, snoc_zero, snoc_snoc_one] using h x y

private lemma pa_not_lt_zero (x : M) : ¬ ltM x (zeroM M) := by
  have h : M ⊨ BoundedFormula.all (ltFormula (Term.var (Sum.inr 0)) zeroTerm).not :=
    Theory.realize_sentence_of_mem PA (Or.inl (by simp))
  simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_ltFormula, realize_zeroTerm, snoc_zero] using h x

private lemma pa_lt_succ_iff (x y : M) : ltM x (addM y (oneM M)) ↔ ltM x y ∨ x = y := by
  have h : M ⊨ BoundedFormula.all (BoundedFormula.all
      ((ltFormula (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm)).iff
        (ltFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊔
          BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))) :=
    Theory.realize_sentence_of_mem PA (Or.inl (by simp))
  simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_equal_bf,
    realize_ltFormula, realize_addTerm, realize_oneTerm, snoc_zero, snoc_snoc_one] using h x y

private lemma pa_lt_irrefl (x : M) : ¬ ltM x x := by
  have h : M ⊨ BoundedFormula.all
      (ltFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))).not :=
    Theory.realize_sentence_of_mem PA (Or.inl (by simp))
  simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_ltFormula, snoc_zero] using h x

private lemma pa_zero_add (x : M) : addM (zeroM M) x = x := by
  let φ : arithLang.BoundedFormula Empty 1 :=
    BoundedFormula.equal (addTerm zeroTerm (Term.var (Sum.inr 0))) (Term.var (Sum.inr 0))
  have hind : M ⊨ inductionAxiom φ :=
    Theory.realize_sentence_of_mem PA (Or.inr ⟨0, φ, rfl⟩)
  rw [Sentence.Realize, inductionAxiom, BoundedFormula.realize_alls] at hind
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    realize_equal_bf, realize_zeroTerm, realize_addTerm, realize_oneTerm,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc] at hind
  have hres := hind Fin.elim0 ⟨?_, ?_⟩ x
  · simpa [φ, realize_equal_bf, realize_addTerm, realize_zeroTerm, snoc_zero] using hres
  · intro y hy
    rw [hy]
    simpa [φ, realize_equal_bf, realize_addTerm, realize_zeroTerm, snoc_zero] using
      pa_add_zero M (zeroM M)
  · intro y hy z hz
    rw [BoundedFormula.realize_liftAt_one (Nat.le_succ 0), snoc_snoc_comp_lift]
    simp only [φ, realize_equal_bf, realize_addTerm, realize_zeroTerm,
      Term.realize_var, Sum.elim_inr, snoc_zero] at hy ⊢
    rw [hz, pa_add_succ, hy]

private lemma emb_one : emb M 1 = oneM M := by
  rw [emb_succ, emb_zero, pa_zero_add]

private lemma emb_add (a b : ℕ) : emb M (a + b) = addM (emb M a) (emb M b) := by
  induction b with
  | zero =>
      rw [Nat.add_zero, emb_zero, pa_add_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, emb_succ, emb_succ, ih, pa_add_succ]

private lemma emb_mul (a b : ℕ) : emb M (a * b) = mulM (emb M a) (emb M b) := by
  induction b with
  | zero =>
      rw [Nat.mul_zero, emb_zero, pa_mul_zero]
  | succ b ih =>
      rw [Nat.mul_succ, emb_add, ih, emb_succ, pa_mul_succ]

private lemma ltM_emb_iff_exists (x : M) (n : ℕ) :
    ltM x (emb M n) ↔ ∃ k < n, x = emb M k := by
  induction n with
  | zero =>
      rw [emb_zero]
      exact ⟨fun h => (pa_not_lt_zero M x h).elim, fun ⟨_, hk, _⟩ => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
      rw [emb_succ, pa_lt_succ_iff, ih]
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, rfl⟩
        · exact Or.inr rfl

private lemma emb_lt_of_lt {a b : ℕ} (h : a < b) : ltM (emb M a) (emb M b) :=
  (ltM_emb_iff_exists M (emb M a) b).mpr ⟨a, h, rfl⟩

private lemma emb_injective : Function.Injective (emb M) := by
  intro a b hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := emb_lt_of_lt M hlt
    rw [hab] at h
    exact pa_lt_irrefl M (emb M b) h
  · have h := emb_lt_of_lt M hgt
    rw [hab] at h
    exact pa_lt_irrefl M (emb M b) h

private lemma emb_lt_iff (a b : ℕ) : ltM (emb M a) (emb M b) ↔ a < b := by
  constructor
  · intro h
    rcases (ltM_emb_iff_exists M (emb M a) b).mp h with ⟨k, hk, heq⟩
    have := emb_injective M heq
    simpa [this] using hk
  · exact emb_lt_of_lt M

private lemma realize_term_emb {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    t.realize (Sum.elim Empty.elim (emb M ∘ xs)) =
      emb M (t.realize (Sum.elim Empty.elim xs)) := by
  induction t with
  | var s =>
      cases s with
      | inl e => exact e.elim
      | inr i => rfl
  | func f ts ih =>
      rename_i l
      match l, f with
      | 0, false =>
          have h1 : (Term.func (L := arithLang) (l := 0) false ts).realize
              (Sum.elim Empty.elim (emb M ∘ xs)) = zeroM M := by
            simp [Term.realize, zeroM]
            congr 1; funext i; exact i.elim0
          have h2 : (Term.func (L := arithLang) (l := 0) false ts).realize
              (Sum.elim Empty.elim xs) = 0 := rfl
          rw [h1, h2, emb_zero]
      | 0, true =>
          have h1 : (Term.func (L := arithLang) (l := 0) true ts).realize
              (Sum.elim Empty.elim (emb M ∘ xs)) = oneM M := by
            simp [Term.realize, oneM]
            congr 1; funext i; exact i.elim0
          have h2 : (Term.func (L := arithLang) (l := 0) true ts).realize
              (Sum.elim Empty.elim xs) = 1 := rfl
          rw [h1, h2, emb_one]
      | 2, false =>
          have h1 : (Term.func (L := arithLang) (l := 2) false ts).realize
              (Sum.elim Empty.elim (emb M ∘ xs)) =
              addM ((ts 0).realize (Sum.elim Empty.elim (emb M ∘ xs)))
                ((ts 1).realize (Sum.elim Empty.elim (emb M ∘ xs))) := by
            simp [Term.realize, addM]
            congr 1; funext i; fin_cases i <;> rfl
          have h2 : (Term.func (L := arithLang) (l := 2) false ts).realize
              (Sum.elim Empty.elim xs) =
              (ts 0).realize (Sum.elim Empty.elim xs) +
                (ts 1).realize (Sum.elim Empty.elim xs) := rfl
          rw [h1, h2, ih 0, ih 1, emb_add]
      | 2, true =>
          have h1 : (Term.func (L := arithLang) (l := 2) true ts).realize
              (Sum.elim Empty.elim (emb M ∘ xs)) =
              mulM ((ts 0).realize (Sum.elim Empty.elim (emb M ∘ xs)))
                ((ts 1).realize (Sum.elim Empty.elim (emb M ∘ xs))) := by
            simp [Term.realize, mulM]
            congr 1; funext i; fin_cases i <;> rfl
          have h2 : (Term.func (L := arithLang) (l := 2) true ts).realize
              (Sum.elim Empty.elim xs) =
              (ts 0).realize (Sum.elim Empty.elim xs) *
                (ts 1).realize (Sum.elim Empty.elim xs) := rfl
          rw [h1, h2, ih 0, ih 1, emb_mul]
      | 1, f => exact Empty.elim f
      | _ + 3, f => exact Empty.elim f

/-! ## `Δ₀` absoluteness and `Σ₁`/`Π₁` persistence -/

private lemma delta0_abs {n : ℕ} {φ : arithLang.BoundedFormula Empty n}
    (hφ : IsDelta0 φ) (xs : Fin n → ℕ) :
    φ.Realize Empty.elim (emb M ∘ xs) ↔ φ.Realize Empty.elim xs := by
  induction hφ with
  | falsum =>
      rfl
  | equal t₁ t₂ =>
      simp only [realize_equal_bf, realize_term_emb]
      exact (emb_injective M).eq_iff
  | lt t₁ t₂ =>
      rw [realize_ltFormula, realize_ltFormula_nat, realize_term_emb, realize_term_emb]
      exact emb_lt_iff M _ _
  | imp _ _ ih1 ih2 =>
      simp only [BoundedFormula.realize_imp, ih1, ih2]
  | bdAll t _ ih =>
      simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_ltFormula, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last, realize_liftAt_last, realize_term_emb]
      constructor
      · intro h k hk
        have h' := h (emb M k) ((emb_lt_iff M _ _).mpr hk)
        rw [comp_snoc] at h'
        exact (ih (Fin.snoc xs k)).mp h'
      · intro h y hy
        rcases (ltM_emb_iff_exists M y _).mp hy with ⟨k, hk, rfl⟩
        rw [comp_snoc]
        exact (ih (Fin.snoc xs k)).mpr (h k hk)
  | bdEx t _ ih =>
      simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last, realize_liftAt_last, realize_term_emb]
      constructor
      · rintro ⟨y, hy, hψ⟩
        rcases (ltM_emb_iff_exists M y _).mp hy with ⟨k, hk, rfl⟩
        rw [comp_snoc] at hψ
        exact ⟨k, hk, (ih (Fin.snoc xs k)).mp hψ⟩
      · rintro ⟨k, hk, hψ⟩
        refine ⟨emb M k, (emb_lt_iff M _ _).mpr hk, ?_⟩
        rw [comp_snoc]
        exact (ih (Fin.snoc xs k)).mpr hψ

private lemma sigma1_upward {n : ℕ} {φ : arithLang.BoundedFormula Empty n}
    (hφ : IsSigma1 φ) :
    ∀ xs : Fin n → ℕ, φ.Realize Empty.elim xs → φ.Realize Empty.elim (emb M ∘ xs) := by
  refine @IsSigma1.rec
    (motive_1 := fun {n} φ _ => ∀ xs : Fin n → ℕ,
      φ.Realize Empty.elim xs → φ.Realize Empty.elim (emb M ∘ xs))
    (motive_2 := fun {n} φ _ => ∀ xs : Fin n → ℕ,
      φ.Realize Empty.elim (emb M ∘ xs) → φ.Realize Empty.elim xs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n φ hφ
  · intro _ _ h xs
    exact (delta0_abs M h xs).mpr
  · intro _ _ _ _ _ ih1 ih2 xs
    simp only [BoundedFormula.realize_inf]
    exact fun ⟨a, b⟩ => ⟨ih1 xs a, ih2 xs b⟩
  · intro _ _ _ _ _ ih1 ih2 xs
    simp only [BoundedFormula.realize_sup]
    exact fun h => h.elim (fun a => Or.inl (ih1 xs a)) (fun b => Or.inr (ih2 xs b))
  · intro _ _ _ ih xs
    simp only [BoundedFormula.realize_not]
    exact fun hn hm => hn (ih xs hm)
  · intro _ _ _ _ _ ih1 ih2 xs
    simp only [BoundedFormula.realize_imp]
    exact fun h hm => ih2 xs (h (ih1 xs hm))
  · intro _ t _ _ ih xs
    simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_ltFormula, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, realize_liftAt_last, realize_term_emb]
    intro hnat y hy
    rcases (ltM_emb_iff_exists M y _).mp hy with ⟨k, hk, rfl⟩
    rw [comp_snoc]
    exact ih (Fin.snoc xs k) (hnat k hk)
  · intro _ t _ _ ih xs
    simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_ltFormula, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, realize_liftAt_last, realize_term_emb]
    rintro ⟨k, hk, hψ⟩
    refine ⟨emb M k, (emb_lt_iff M _ _).mpr hk, ?_⟩
    rw [comp_snoc]
    exact ih (Fin.snoc xs k) hψ
  · intro _ _ _ ih xs
    simp only [BoundedFormula.realize_ex]
    rintro ⟨k, hψ⟩
    refine ⟨emb M k, ?_⟩
    rw [comp_snoc]
    exact ih (Fin.snoc xs k) hψ
  · intro _ _ h xs
    exact (delta0_abs M h xs).mp
  · intro _ _ _ _ _ ih1 ih2 xs
    simp only [BoundedFormula.realize_inf]
    exact fun ⟨a, b⟩ => ⟨ih1 xs a, ih2 xs b⟩
  · intro _ _ _ _ _ ih1 ih2 xs
    simp only [BoundedFormula.realize_sup]
    exact fun h => h.elim (fun a => Or.inl (ih1 xs a)) (fun b => Or.inr (ih2 xs b))
  · intro _ _ _ ih xs
    simp only [BoundedFormula.realize_not]
    exact fun hm hn => hm (ih xs hn)
  · intro _ _ _ _ _ ih1 ih2 xs
    simp only [BoundedFormula.realize_imp]
    exact fun hm hn => ih2 xs (hm (ih1 xs hn))
  · intro _ t _ _ ih xs
    simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_ltFormula, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, realize_liftAt_last, realize_term_emb]
    intro hm k hk
    have h' := hm (emb M k) ((emb_lt_iff M _ _).mpr hk)
    rw [comp_snoc] at h'
    exact ih (Fin.snoc xs k) h'
  · intro _ t _ _ ih xs
    simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_ltFormula, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, realize_liftAt_last, realize_term_emb]
    rintro ⟨y, hy, hψ⟩
    rcases (ltM_emb_iff_exists M y _).mp hy with ⟨k, hk, rfl⟩
    rw [comp_snoc] at hψ
    exact ⟨k, hk, ih (Fin.snoc xs k) hψ⟩
  · intro _ _ _ ih xs
    simp only [BoundedFormula.realize_all]
    intro hm k
    have h' := hm (emb M k)
    rw [comp_snoc] at h'
    exact ih (Fin.snoc xs k) h'

end ModelPA

/-! ## `Σ₁`-completeness of `PA` -/

private lemma sigma1_complete (σ : arithLang.Sentence) (hσ : IsSigma1 σ) (hnat : ℕ ⊨ σ) :
    PA ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff]
  intro M
  have hnat' : BoundedFormula.Realize (M := ℕ) σ Empty.elim Fin.elim0 := by
    rw [Sentence.Realize, Formula.Realize] at hnat
    convert hnat using 1
  have h := sigma1_upward (M := M) hσ Fin.elim0 hnat'
  rw [Sentence.Realize, Formula.Realize]
  convert h using 1

/-! ## Preservation of the syntactic hierarchy under `liftAt 1 m` -/

private lemma term_liftAt_comm {n m : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
    (t.liftAt 1 n).liftAt 1 m = (t.liftAt 1 m).liftAt 1 (n + 1) := by
  induction t with
  | var s =>
      cases s with
      | inl e => exact e.elim
      | inr i =>
          simp only [Term.liftAt, Term.relabel, Sum.map_inr]
          congr 1; congr 1
          ext
          have hi : i.val < n := i.isLt
          by_cases hmi : i.val < m
          · have h2 : i.val < n + 1 := Nat.lt_succ_of_lt hi
            simp [hi, hmi, h2]
          · have h2 : i.val + 1 < n + 1 := Nat.add_lt_add_right hi 1
            simp [hi, hmi, h2]
  | func f ts ih =>
      simp only [Term.liftAt, Term.relabel]
      congr 1
      funext i
      exact ih i

private lemma var_last_liftAt {n m : ℕ} (hm : m ≤ n) :
    (Term.var (L := arithLang) (α := Empty ⊕ Fin (n + 1)) (Sum.inr (Fin.last n))).liftAt 1 m =
      Term.var (Sum.inr (Fin.last (n + 1))) := by
  simp only [Term.liftAt, Term.relabel, Sum.map_inr]
  congr 1; congr 1
  ext
  have h : ¬ (n < m) := Nat.not_lt_of_ge hm
  simp [Fin.last, h]

private lemma ltFormula_liftAt {n m : ℕ} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    (ltFormula t₁ t₂).liftAt 1 m = ltFormula (t₁.liftAt 1 m) (t₂.liftAt 1 m) := by
  simp only [ltFormula, BoundedFormula.liftAt, BoundedFormula.mapTermRel]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma liftAt_all {n m : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1)) :
    (BoundedFormula.all φ).liftAt 1 m = BoundedFormula.all (φ.liftAt 1 m) := by
  simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.castLE_rfl]

private lemma liftAt_imp {n m : ℕ} (φ ψ : arithLang.BoundedFormula Empty n) :
    (BoundedFormula.imp φ ψ).liftAt 1 m = BoundedFormula.imp (φ.liftAt 1 m) (ψ.liftAt 1 m) := rfl

private lemma liftAt_not {n m : ℕ} (φ : arithLang.BoundedFormula Empty n) :
    φ.not.liftAt 1 m = (φ.liftAt 1 m).not := rfl

private lemma liftAt_inf {n m : ℕ} (φ ψ : arithLang.BoundedFormula Empty n) :
    (φ ⊓ ψ).liftAt 1 m = φ.liftAt 1 m ⊓ ψ.liftAt 1 m := rfl

private lemma liftAt_sup {n m : ℕ} (φ ψ : arithLang.BoundedFormula Empty n) :
    (φ ⊔ ψ).liftAt 1 m = φ.liftAt 1 m ⊔ ψ.liftAt 1 m := rfl

private lemma liftAt_ex {n m : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1)) :
    φ.ex.liftAt 1 m = (φ.liftAt 1 m).ex := by
  simp [BoundedFormula.ex, liftAt_not, liftAt_all]

private lemma bdAll_liftAt {n m : ℕ} (hm : m ≤ n) (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) :
    (bdAll t φ).liftAt 1 m = bdAll (t.liftAt 1 m) (φ.liftAt 1 m) := by
  rw [bdAll, liftAt_all, liftAt_imp, ltFormula_liftAt, var_last_liftAt hm, term_liftAt_comm]
  rfl

private lemma bdEx_liftAt {n m : ℕ} (hm : m ≤ n) (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) :
    (bdEx t φ).liftAt 1 m = bdEx (t.liftAt 1 m) (φ.liftAt 1 m) := by
  rw [bdEx, liftAt_ex, liftAt_inf, ltFormula_liftAt, var_last_liftAt hm, term_liftAt_comm]
  rfl

private lemma isDelta0_liftAt {n m : ℕ} (hm : m ≤ n)
    {φ : arithLang.BoundedFormula Empty n} (hφ : IsDelta0 φ) :
    IsDelta0 (φ.liftAt 1 m) := by
  induction hφ generalizing m with
  | falsum =>
      exact IsDelta0.falsum
  | equal t₁ t₂ =>
      exact IsDelta0.equal (t₁.liftAt 1 m) (t₂.liftAt 1 m)
  | lt t₁ t₂ =>
      rw [ltFormula_liftAt]
      exact IsDelta0.lt _ _
  | imp _ _ ih1 ih2 =>
      exact IsDelta0.imp (ih1 hm) (ih2 hm)
  | bdAll t _ ih =>
      rw [bdAll_liftAt hm]
      exact IsDelta0.bdAll _ (ih (Nat.le_succ_of_le hm))
  | bdEx t _ ih =>
      rw [bdEx_liftAt hm]
      exact IsDelta0.bdEx _ (ih (Nat.le_succ_of_le hm))

private lemma isSigma1_liftAt {n : ℕ} {φ : arithLang.BoundedFormula Empty n}
    (hφ : IsSigma1 φ) :
    ∀ {m : ℕ}, m ≤ n → IsSigma1 (φ.liftAt 1 m) := by
  refine @IsSigma1.rec
    (motive_1 := fun {n} φ _ => ∀ {m : ℕ}, m ≤ n → IsSigma1 (φ.liftAt 1 m))
    (motive_2 := fun {n} φ _ => ∀ {m : ℕ}, m ≤ n → IsPi1 (φ.liftAt 1 m))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n φ hφ
  · intro _ _ h _ hm
    exact IsSigma1.of_delta0 (isDelta0_liftAt hm h)
  · intro _ _ _ _ _ ih1 ih2 _ hm
    rw [liftAt_inf]
    exact IsSigma1.inf (ih1 hm) (ih2 hm)
  · intro _ _ _ _ _ ih1 ih2 _ hm
    rw [liftAt_sup]
    exact IsSigma1.sup (ih1 hm) (ih2 hm)
  · intro _ _ _ ih _ hm
    rw [liftAt_not]
    exact IsSigma1.not_pi1 (ih hm)
  · intro _ _ _ _ _ ih1 ih2 _ hm
    rw [liftAt_imp]
    exact IsSigma1.imp (ih1 hm) (ih2 hm)
  · intro _ _ _ _ ih _ hm
    rw [bdAll_liftAt hm]
    exact IsSigma1.bdAll _ (ih (Nat.le_succ_of_le hm))
  · intro _ _ _ _ ih _ hm
    rw [bdEx_liftAt hm]
    exact IsSigma1.bdEx _ (ih (Nat.le_succ_of_le hm))
  · intro _ _ _ ih _ hm
    rw [liftAt_ex]
    exact IsSigma1.ex (ih (Nat.le_succ_of_le hm))
  · intro _ _ h _ hm
    exact IsPi1.of_delta0 (isDelta0_liftAt hm h)
  · intro _ _ _ _ _ ih1 ih2 _ hm
    rw [liftAt_inf]
    exact IsPi1.inf (ih1 hm) (ih2 hm)
  · intro _ _ _ _ _ ih1 ih2 _ hm
    rw [liftAt_sup]
    exact IsPi1.sup (ih1 hm) (ih2 hm)
  · intro _ _ _ ih _ hm
    rw [liftAt_not]
    exact IsPi1.not_sigma1 (ih hm)
  · intro _ _ _ _ _ ih1 ih2 _ hm
    rw [liftAt_imp]
    exact IsPi1.imp (ih1 hm) (ih2 hm)
  · intro _ _ _ _ ih _ hm
    rw [bdAll_liftAt hm]
    exact IsPi1.bdAll _ (ih (Nat.le_succ_of_le hm))
  · intro _ _ _ _ ih _ hm
    rw [bdEx_liftAt hm]
    exact IsPi1.bdEx _ (ih (Nat.le_succ_of_le hm))
  · intro _ _ _ ih _ hm
    rw [liftAt_all]
    exact IsPi1.all (ih (Nat.le_succ_of_le hm))

private lemma realize_all_liftAt_zero {M : Type*} [arithLang.Structure M] [Nonempty M]
    (ψ : arithLang.Sentence) :
    (M ⊨ BoundedFormula.all (ψ.liftAt 1 0)) ↔ (M ⊨ ψ) := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
  constructor
  · intro h
    obtain ⟨m⟩ := ‹Nonempty M›
    have hm := h m
    rw [BoundedFormula.realize_liftAt_one_self] at hm
    simpa [Subsingleton.elim (Fin.snoc (default : Fin 0 → M) m ∘ Fin.castSucc) default] using hm
  · intro h m
    rw [BoundedFormula.realize_liftAt_one_self]
    simpa [Subsingleton.elim (Fin.snoc (default : Fin 0 → M) m ∘ Fin.castSucc) default] using h

/-! ## Main proof -/

private theorem main_proof :
    (ℕ ⊨ PA) ∧
    (∀ P : arithLang.BoundedFormula Empty 1,
      (Indep PA (BoundedFormula.all P) → (ℕ ⊨ BoundedFormula.all P)) ↔
      (¬ (ℕ ⊨ BoundedFormula.all P) → PA ⊨ᵇ (BoundedFormula.all P).not)) ∧
    (∀ σ : arithLang.Sentence, IsSigma1 σ → (ℕ ⊨ σ) → PA ⊨ᵇ σ) ∧
    (∀ P : arithLang.BoundedFormula Empty 1, IsPi1 P →
      (∀ n : ℕ, ¬ (ℕ ⊨ instNumeral P n) → PA ⊨ᵇ (instNumeral P n).not) ∧
      (Indep PA (BoundedFormula.all P) → (ℕ ⊨ BoundedFormula.all P))) ∧
    (∀ σ : arithLang.Sentence, IsPi1 σ → Indep PA σ →
      ∃ P : arithLang.BoundedFormula Empty 1,
        IsSigma1 P ∧ Indep PA (BoundedFormula.all P) ∧ ¬ (ℕ ⊨ BoundedFormula.all P)) := by
  have : ℕ ⊨ PA := pa_sound
  refine ⟨pa_sound, ?_, sigma1_complete, ?_, ?_⟩
  · intro P
    constructor
    · intro h hnot
      by_contra hnotref
      have hnotprov : ¬ (PA ⊨ᵇ BoundedFormula.all P) := fun hp =>
        hnot (hp.realize_sentence ℕ)
      exact hnot (h ⟨hnotprov, hnotref⟩)
    · intro h ⟨_, hnotref⟩
      by_contra hnot
      exact hnotref (h hnot)
  · intro P hP
    constructor
    · intro n hnot
      have hpi : IsPi1 (instNumeral P n) :=
        IsPi1.all (IsPi1.imp (IsSigma1.of_delta0 (IsDelta0.equal _ _)) hP)
      have hsig : IsSigma1 (instNumeral P n).not := IsSigma1.not_pi1 hpi
      exact sigma1_complete _ hsig ((realize_sentence_not _).mpr hnot)
    · intro ⟨_, hnotref⟩
      by_contra hnot
      have hsig : IsSigma1 (BoundedFormula.all P).not :=
        IsSigma1.not_pi1 (IsPi1.all hP)
      exact hnotref (sigma1_complete _ hsig ((realize_sentence_not _).mpr hnot))
  · intro σ hσ ⟨hnotprov, hnotref⟩
    refine ⟨σ.not.liftAt 1 0, isSigma1_liftAt (IsSigma1.not_pi1 hσ) (Nat.le_refl 0), ?_, ?_⟩
    · constructor
      · intro hmod
        apply hnotref
        rw [Theory.models_sentence_iff] at hmod ⊢
        intro M
        exact (realize_all_liftAt_zero (M := M) σ.not).mp (hmod M)
      · intro hmod
        apply hnotprov
        rw [Theory.models_sentence_iff] at hmod ⊢
        intro M
        have hM := hmod M
        rw [realize_sentence_not, realize_all_liftAt_zero (M := M) σ.not,
          realize_sentence_not, not_not] at hM
        exact hM
    · rw [realize_all_liftAt_zero (M := ℕ) σ.not, realize_sentence_not, not_not]
      by_contra hnot
      exact hnotref (sigma1_complete σ.not (IsSigma1.not_pi1 hσ)
        ((realize_sentence_not _).mpr hnot))

end OMA.P_mo_456653

theorem OMA.solution : type_of% @OMA.S_mo_456653.main := OMA.P_mo_456653.main_proof
