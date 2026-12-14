import OMAStatements.S_mo_307746
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_307746

open FirstOrder Language OMA.S_mo_307746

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

private lemma comp_snoc {A B : Type*} {n : ℕ} (f : A → B) (xs : Fin n → A) (a : A) :
    Fin.snoc (f ∘ xs) (f a) = f ∘ Fin.snoc xs a := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j
    simp [Fin.snoc_castSucc]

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

/-! ## Numerals and canonical embedding into any model of `PA` -/

private def numeral {α : Type*} : ℕ → arithLang.Term α
  | 0 => zeroTerm
  | n + 1 => addTerm (numeral n) oneTerm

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

private lemma realize_numeral_gen {M : Type*} [arithLang.Structure M] {α : Type*} (v : α → M) :
    ∀ n : ℕ, (numeral n : arithLang.Term α).realize v = emb M n
  | 0 => by
      rw [numeral, realize_zeroTerm, emb_zero]
  | n + 1 => by
      rw [numeral, realize_addTerm, realize_oneTerm, realize_numeral_gen v n, emb_succ]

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

/-! ## `Δ₀` absoluteness -/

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

end ModelPA

/-! ## Syntactic hierarchy properties (`Δ₀ ⊆ Σ_k, Π_k` and monotonicity) -/

private lemma delta0_to_hierarchy :
    ∀ k : ℕ, ∀ {n : ℕ} {φ : arithLang.BoundedFormula Empty n},
      IsDelta0 φ → IsSigmaN k φ ∧ IsPiN k φ
  | 0, _, _, h => ⟨IsSigmaN.of_delta0 h, IsPiN.of_delta0 h⟩
  | k + 1, _, _, h =>
      let ih := delta0_to_hierarchy k h
      ⟨IsSigmaN.of_pi_pred ih.2, IsPiN.of_sigma_pred ih.1⟩

private lemma not_sigma_isPi :
    ∀ {k n : ℕ} {φ : arithLang.BoundedFormula Empty n},
      IsSigmaN k φ → IsPiN k φ.not
  | 0, _, _, IsSigmaN.of_delta0 h =>
      IsPiN.of_delta0 (IsDelta0.imp h IsDelta0.falsum)
  | _ + 1, _, _, h =>
      IsPiN.not_sigma h

private lemma not_pi_isSigma :
    ∀ {k n : ℕ} {φ : arithLang.BoundedFormula Empty n},
      IsPiN k φ → IsSigmaN k φ.not
  | 0, _, _, IsPiN.of_delta0 h =>
      IsSigmaN.of_delta0 (IsDelta0.imp h IsDelta0.falsum)
  | _ + 1, _, _, h =>
      IsSigmaN.not_pi h

private lemma sigma_pi_lift_one :
    (∀ {k n : ℕ} {φ : arithLang.BoundedFormula Empty n}, IsSigmaN k φ → IsSigmaN (k + 1) φ) ∧
    (∀ {k n : ℕ} {φ : arithLang.BoundedFormula Empty n}, IsPiN k φ → IsPiN (k + 1) φ) := by
  refine ⟨?_, ?_⟩
  · intro k n φ h
    exact @IsSigmaN.rec
      (motive_1 := fun k n φ _ => IsSigmaN (k + 1) φ)
      (motive_2 := fun k n φ _ => IsPiN (k + 1) φ)
      (fun h => IsSigmaN.of_pi_pred (IsPiN.of_delta0 h))
      (fun _ ih => IsSigmaN.of_pi_pred ih)
      (fun _ _ ih1 ih2 => IsSigmaN.inf ih1 ih2)
      (fun _ _ ih1 ih2 => IsSigmaN.sup ih1 ih2)
      (fun _ ih => IsSigmaN.not_pi ih)
      (fun _ _ ih1 ih2 => IsSigmaN.imp ih1 ih2)
      (fun t _ _ ih => IsSigmaN.bdAll t ih)
      (fun t _ _ ih => IsSigmaN.bdEx t ih)
      (fun _ ih => IsSigmaN.ex ih)
      (fun h => IsPiN.of_sigma_pred (IsSigmaN.of_delta0 h))
      (fun _ ih => IsPiN.of_sigma_pred ih)
      (fun _ _ ih1 ih2 => IsPiN.inf ih1 ih2)
      (fun _ _ ih1 ih2 => IsPiN.sup ih1 ih2)
      (fun _ ih => IsPiN.not_sigma ih)
      (fun _ _ ih1 ih2 => IsPiN.imp ih1 ih2)
      (fun t _ _ ih => IsPiN.bdAll t ih)
      (fun t _ _ ih => IsPiN.bdEx t ih)
      (fun _ ih => IsPiN.all ih)
      k n φ h
  · intro k n φ h
    exact @IsPiN.rec
      (motive_1 := fun k n φ _ => IsSigmaN (k + 1) φ)
      (motive_2 := fun k n φ _ => IsPiN (k + 1) φ)
      (fun h => IsSigmaN.of_pi_pred (IsPiN.of_delta0 h))
      (fun _ ih => IsSigmaN.of_pi_pred ih)
      (fun _ _ ih1 ih2 => IsSigmaN.inf ih1 ih2)
      (fun _ _ ih1 ih2 => IsSigmaN.sup ih1 ih2)
      (fun _ ih => IsSigmaN.not_pi ih)
      (fun _ _ ih1 ih2 => IsSigmaN.imp ih1 ih2)
      (fun t _ _ ih => IsSigmaN.bdAll t ih)
      (fun t _ _ ih => IsSigmaN.bdEx t ih)
      (fun _ ih => IsSigmaN.ex ih)
      (fun h => IsPiN.of_sigma_pred (IsSigmaN.of_delta0 h))
      (fun _ ih => IsPiN.of_sigma_pred ih)
      (fun _ _ ih1 ih2 => IsPiN.inf ih1 ih2)
      (fun _ _ ih1 ih2 => IsPiN.sup ih1 ih2)
      (fun _ ih => IsPiN.not_sigma ih)
      (fun _ _ ih1 ih2 => IsPiN.imp ih1 ih2)
      (fun t _ _ ih => IsPiN.bdAll t ih)
      (fun t _ _ ih => IsPiN.bdEx t ih)
      (fun _ ih => IsPiN.all ih)
      k n φ h

private lemma pi_mono {k m n : ℕ} (hkm : k ≤ m) {φ : arithLang.BoundedFormula Empty n}
    (hφ : IsPiN k φ) : IsPiN m φ := by
  induction hkm with
  | refl => exact hφ
  | step _ ih => exact sigma_pi_lift_one.2 ih

/-! ## Numeral tuple instantiation preserving `Δ₀`, `Σ_k`, and `Π_k` -/

private def wrapOne {m : ℕ} (a : ℕ) (φ : arithLang.BoundedFormula Empty (m + 1)) :
    arithLang.BoundedFormula Empty m :=
  bdEx (addTerm (numeral a) oneTerm)
    (BoundedFormula.equal (Term.var (Sum.inr (Fin.last m))) (numeral a) ⊓ φ)

private def instTuple : ∀ {m : ℕ}, arithLang.BoundedFormula Empty m → (Fin m → ℕ) → arithLang.Sentence
  | 0, φ, _ => φ
  | _ + 1, φ, xs => instTuple (wrapOne (xs (Fin.last _)) φ) (fun i => xs i.castSucc)

private lemma wrapOne_isSigmaN :
    ∀ {k m : ℕ} (a : ℕ) {φ : arithLang.BoundedFormula Empty (m + 1)},
      IsSigmaN k φ → IsSigmaN k (wrapOne a φ)
  | 0, _, _, _, IsSigmaN.of_delta0 h =>
      IsSigmaN.of_delta0 (IsDelta0.bdEx _ (IsDelta0.imp (IsDelta0.imp (IsDelta0.equal _ _) (IsDelta0.imp h IsDelta0.falsum)) IsDelta0.falsum))
  | k + 1, _, _, _, h =>
      IsSigmaN.bdEx _
        (IsSigmaN.inf (delta0_to_hierarchy (k + 1) (IsDelta0.equal _ _)).1 h)

private lemma wrapOne_isPiN :
    ∀ {k m : ℕ} (a : ℕ) {φ : arithLang.BoundedFormula Empty (m + 1)},
      IsPiN k φ → IsPiN k (wrapOne a φ)
  | 0, _, _, _, IsPiN.of_delta0 h =>
      IsPiN.of_delta0 (IsDelta0.bdEx _ (IsDelta0.imp (IsDelta0.imp (IsDelta0.equal _ _) (IsDelta0.imp h IsDelta0.falsum)) IsDelta0.falsum))
  | k + 1, _, _, _, h =>
      IsPiN.bdEx _
        (IsPiN.inf (delta0_to_hierarchy (k + 1) (IsDelta0.equal _ _)).2 h)

private lemma instTuple_isSigmaN {k : ℕ} :
    ∀ {m : ℕ} {φ : arithLang.BoundedFormula Empty m} (xs : Fin m → ℕ),
      IsSigmaN k φ → IsSigmaN k (instTuple φ xs)
  | 0, _, _, h => h
  | m + 1, _, xs, h =>
      instTuple_isSigmaN (fun i => xs i.castSucc) (wrapOne_isSigmaN (xs (Fin.last m)) h)

private lemma instTuple_isPiN {k : ℕ} :
    ∀ {m : ℕ} {φ : arithLang.BoundedFormula Empty m} (xs : Fin m → ℕ),
      IsPiN k φ → IsPiN k (instTuple φ xs)
  | 0, _, _, h => h
  | m + 1, _, xs, h =>
      instTuple_isPiN (fun i => xs i.castSucc) (wrapOne_isPiN (xs (Fin.last m)) h)

private lemma realize_wrapOne {M : Type*} [arithLang.Structure M] [M ⊨ PA] {m : ℕ}
    (a : ℕ) (φ : arithLang.BoundedFormula Empty (m + 1)) (ys : Fin m → ℕ) :
    (wrapOne a φ).Realize Empty.elim (emb M ∘ ys) ↔
      φ.Realize Empty.elim (emb M ∘ Fin.snoc ys a) := by
  simp only [wrapOne, bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_ltFormula, realize_equal_bf, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, realize_liftAt_last, realize_addTerm, realize_oneTerm,
    realize_numeral_gen]
  constructor
  · rintro ⟨y, _, rfl, hφ⟩
    rw [comp_snoc] at hφ
    exact hφ
  · intro hφ
    refine ⟨emb M a, ?_, rfl, ?_⟩
    · rw [← emb_succ]
      exact emb_lt_of_lt M (Nat.lt_succ_self a)
    · rw [comp_snoc]
      exact hφ

private lemma realize_instTuple (M : Type*) [arithLang.Structure M] [M ⊨ PA] :
    ∀ {m : ℕ} (φ : arithLang.BoundedFormula Empty m) (xs : Fin m → ℕ),
      (M ⊨ instTuple φ xs) ↔ φ.Realize Empty.elim (emb M ∘ xs)
  | 0, φ, xs => by
      rw [instTuple, Sentence.Realize, Formula.Realize]
      have h1 : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
      have h2 : (default : Fin 0 → M) = emb M ∘ xs := Subsingleton.elim _ _
      rw [h1, h2]
  | m + 1, φ, xs => by
      rw [instTuple, realize_instTuple M (wrapOne (xs (Fin.last m)) φ) (fun i => xs i.castSucc)]
      rw [realize_wrapOne]
      have hsnoc : Fin.snoc (fun i => xs i.castSucc) (xs (Fin.last m)) = xs := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j
          simp [Fin.snoc_castSucc]
      rw [hsnoc]

private lemma emb_nat : ∀ n : ℕ, emb ℕ n = n
  | 0 => rfl
  | n + 1 => by
      change (numeral n).realize Empty.elim + 1 = n + 1
      have ih : (numeral n).realize Empty.elim = n := emb_nat n
      rw [ih]

private lemma realize_instTuple_nat {m : ℕ} (φ : arithLang.BoundedFormula Empty m)
    (xs : Fin m → ℕ) :
    (ℕ ⊨ instTuple φ xs) ↔ φ.Realize Empty.elim xs := by
  have : ℕ ⊨ PA := pa_sound
  rw [realize_instTuple ℕ φ xs]
  have h : emb ℕ ∘ xs = xs := by
    funext i
    exact emb_nat (xs i)
  rw [h]

/-! ## `Σ_k`-completeness and `Π_k`-refutability of `approxTheory k` -/

private lemma approxTheory_sound (k : ℕ) : ℕ ⊨ approxTheory k := by
  rw [approxTheory, Theory.model_union_iff]
  refine ⟨pa_sound, ?_⟩
  rw [Theory.model_iff]
  rintro ψ ⟨_, hnat⟩
  exact hnat

private lemma approxTheory_pa_le (k : ℕ) : PA ⊆ approxTheory k :=
  Set.subset_union_left

private lemma sigmak_complete_rec :
    (∀ {k n : ℕ} {φ : arithLang.BoundedFormula Empty n}, IsSigmaN k φ →
      1 ≤ k → ∀ xs : Fin n → ℕ, φ.Realize Empty.elim xs →
        approxTheory k ⊨ᵇ instTuple φ xs) ∧
    (∀ {k n : ℕ} {φ : arithLang.BoundedFormula Empty n}, IsPiN k φ →
      1 ≤ k → ∀ xs : Fin n → ℕ, ¬ φ.Realize Empty.elim xs →
        approxTheory k ⊨ᵇ (instTuple φ xs).not) := by
  have hmain : ∀ {k n : ℕ} {φ : arithLang.BoundedFormula Empty n}, IsSigmaN k φ →
      1 ≤ k → ∀ xs : Fin n → ℕ, φ.Realize Empty.elim xs →
        approxTheory k ⊨ᵇ instTuple φ xs := by
    intro k n φ h
    refine @IsSigmaN.rec
      (motive_1 := fun k n φ _ => 1 ≤ k → ∀ xs : Fin n → ℕ,
        φ.Realize Empty.elim xs → approxTheory k ⊨ᵇ instTuple φ xs)
      (motive_2 := fun k n φ _ => 1 ≤ k → ∀ xs : Fin n → ℕ,
        ¬ φ.Realize Empty.elim xs → approxTheory k ⊨ᵇ (instTuple φ xs).not)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      k n φ h
    · intro _ _ _ h1
      exact (Nat.not_lt_zero _ h1).elim
    · intro k' _ φ' hpi _ _ xs hreal
      apply Theory.models_sentence_of_mem
      refine Or.inr ⟨instTuple_isPiN xs hpi, ?_⟩
      exact (realize_instTuple_nat φ' xs).mpr hreal
    · intro k' _ φ' ψ' _ _ ih1 ih2 hk xs hreal
      rw [BoundedFormula.realize_inf] at hreal
      have h1 := ih1 hk xs hreal.1
      have h2 := ih2 hk xs hreal.2
      rw [Theory.models_sentence_iff] at h1 h2 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_instTuple M (φ' ⊓ ψ') xs, BoundedFormula.realize_inf]
      exact ⟨(realize_instTuple M φ' xs).mp (h1 M), (realize_instTuple M ψ' xs).mp (h2 M)⟩
    · intro k' _ φ' ψ' _ _ ih1 ih2 hk xs hreal
      rw [BoundedFormula.realize_sup] at hreal
      rw [Theory.models_sentence_iff]
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_instTuple M (φ' ⊔ ψ') xs, BoundedFormula.realize_sup]
      rcases hreal with ha | hb
      · exact Or.inl ((realize_instTuple M φ' xs).mp
          ((Theory.models_sentence_iff.mp (ih1 hk xs ha)) M))
      · exact Or.inr ((realize_instTuple M ψ' xs).mp
          ((Theory.models_sentence_iff.mp (ih2 hk xs hb)) M))
    · intro k' _ φ' _ ih hk xs hreal
      rw [BoundedFormula.realize_not] at hreal
      have h1 := ih hk xs hreal
      rw [Theory.models_sentence_iff] at h1 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      have hm := h1 M
      rw [realize_sentence_not, realize_instTuple M φ' xs] at hm
      rw [realize_instTuple M φ'.not xs, BoundedFormula.realize_not]
      exact hm
    · intro k' _ φ' ψ' _ _ ih1 ih2 hk xs hreal
      rw [BoundedFormula.realize_imp] at hreal
      rw [Theory.models_sentence_iff]
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_instTuple M (BoundedFormula.imp φ' ψ') xs, BoundedFormula.realize_imp]
      by_cases hφ : φ'.Realize Empty.elim xs
      · intro _
        exact (realize_instTuple M ψ' xs).mp
          ((Theory.models_sentence_iff.mp (ih2 hk xs (hreal hφ))) M)
      · intro hm
        have hnot := (Theory.models_sentence_iff.mp (ih1 hk xs hφ)) M
        rw [realize_sentence_not, realize_instTuple M φ' xs] at hnot
        exact (hnot hm).elim
    · intro k' _ t φ' _ ih hk xs hreal
      simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_ltFormula_nat, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last] at hreal
      have hbound : ∀ j < t.realize (Sum.elim Empty.elim xs),
          approxTheory (k' + 1) ⊨ᵇ instTuple φ' (Fin.snoc xs j) :=
        fun j hj => ih hk (Fin.snoc xs j) (hreal j hj)
      rw [Theory.models_sentence_iff]
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_instTuple M (bdAll t φ') xs]
      simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_ltFormula, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last, realize_term_emb]
      intro y hy
      rcases (ltM_emb_iff_exists M y _).mp hy with ⟨j, hj, rfl⟩
      rw [comp_snoc]
      exact (realize_instTuple M φ' (Fin.snoc xs j)).mp
        ((Theory.models_sentence_iff.mp (hbound j hj)) M)
    · intro k' _ t φ' _ ih hk xs hreal
      simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula_nat, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last] at hreal
      rcases hreal with ⟨j, hj', hφ⟩
      have h1 := ih hk (Fin.snoc xs j) hφ
      rw [Theory.models_sentence_iff] at h1 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_instTuple M (bdEx t φ') xs]
      simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last, realize_term_emb]
      refine ⟨emb M j, (emb_lt_iff M _ _).mpr hj', ?_⟩
      rw [comp_snoc]
      exact (realize_instTuple M φ' (Fin.snoc xs j)).mp (h1 M)
    · intro k' _ φ' _ ih hk xs hreal
      rw [BoundedFormula.realize_ex] at hreal
      rcases hreal with ⟨j, hφ⟩
      have h1 := ih hk (Fin.snoc xs j) hφ
      rw [Theory.models_sentence_iff] at h1 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_instTuple M φ'.ex xs, BoundedFormula.realize_ex]
      refine ⟨emb M j, ?_⟩
      rw [comp_snoc]
      exact (realize_instTuple M φ' (Fin.snoc xs j)).mp (h1 M)
    · intro _ _ _ h1
      exact (Nat.not_lt_zero _ h1).elim
    · intro k' _ φ' hsig _ _ xs hnot
      apply Theory.models_sentence_of_mem
      refine Or.inr ⟨not_sigma_isPi (instTuple_isSigmaN xs hsig), ?_⟩
      rw [realize_sentence_not, realize_instTuple_nat]
      exact hnot
    · intro k' _ φ' ψ' _ _ ih1 ih2 hk xs hnot
      rw [BoundedFormula.realize_inf, not_and_or] at hnot
      rw [Theory.models_sentence_iff]
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_sentence_not, realize_instTuple M (φ' ⊓ ψ') xs, BoundedFormula.realize_inf,
        not_and_or]
      rcases hnot with ha | hb
      · have hm := (Theory.models_sentence_iff.mp (ih1 hk xs ha)) M
        rw [realize_sentence_not, realize_instTuple M φ' xs] at hm
        exact Or.inl hm
      · have hm := (Theory.models_sentence_iff.mp (ih2 hk xs hb)) M
        rw [realize_sentence_not, realize_instTuple M ψ' xs] at hm
        exact Or.inr hm
    · intro k' _ φ' ψ' _ _ ih1 ih2 hk xs hnot
      rw [BoundedFormula.realize_sup, not_or] at hnot
      have h1 := ih1 hk xs hnot.1
      have h2 := ih2 hk xs hnot.2
      rw [Theory.models_sentence_iff] at h1 h2 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      have hm1 := h1 M
      have hm2 := h2 M
      rw [realize_sentence_not, realize_instTuple M φ' xs] at hm1
      rw [realize_sentence_not, realize_instTuple M ψ' xs] at hm2
      rw [realize_sentence_not, realize_instTuple M (φ' ⊔ ψ') xs, BoundedFormula.realize_sup,
        not_or]
      exact ⟨hm1, hm2⟩
    · intro k' _ φ' _ ih hk xs hnot
      rw [BoundedFormula.realize_not, not_not] at hnot
      have h1 := ih hk xs hnot
      rw [Theory.models_sentence_iff] at h1 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_sentence_not, realize_instTuple M φ'.not xs, BoundedFormula.realize_not,
        not_not]
      exact (realize_instTuple M φ' xs).mp (h1 M)
    · intro k' _ φ' ψ' _ _ ih1 ih2 hk xs hnot
      rw [BoundedFormula.realize_imp, Classical.not_imp] at hnot
      have h1 := ih1 hk xs hnot.1
      have h2 := ih2 hk xs hnot.2
      rw [Theory.models_sentence_iff] at h1 h2 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      have hm1 := (realize_instTuple M φ' xs).mp (h1 M)
      have hm2 := h2 M
      rw [realize_sentence_not, realize_instTuple M ψ' xs] at hm2
      rw [realize_sentence_not, realize_instTuple M (BoundedFormula.imp φ' ψ') xs,
        BoundedFormula.realize_imp, Classical.not_imp]
      exact ⟨hm1, hm2⟩
    · intro k' _ t φ' _ ih hk xs hnot
      simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_ltFormula_nat, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last, not_forall] at hnot
      rcases hnot with ⟨j, hj', hφ⟩
      have h1 := ih hk (Fin.snoc xs j) hφ
      rw [Theory.models_sentence_iff] at h1 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      have hm := h1 M
      rw [realize_sentence_not, realize_instTuple M φ' (Fin.snoc xs j)] at hm
      rw [realize_sentence_not, realize_instTuple M (bdAll t φ') xs]
      simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_ltFormula, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last, realize_term_emb, not_forall]
      refine ⟨emb M j, (emb_lt_iff M _ _).mpr hj', ?_⟩
      rw [comp_snoc]
      exact hm
    · intro k' _ t φ' _ ih hk xs hnot
      simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula_nat, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last, not_exists, not_and] at hnot
      have hbound : ∀ j < t.realize (Sum.elim Empty.elim xs),
          approxTheory (k' + 1) ⊨ᵇ (instTuple φ' (Fin.snoc xs j)).not :=
        fun j hj => ih hk (Fin.snoc xs j) (hnot j hj)
      rw [Theory.models_sentence_iff]
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      rw [realize_sentence_not, realize_instTuple M (bdEx t φ') xs]
      simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_ltFormula, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_liftAt_last, realize_term_emb, not_exists, not_and]
      intro y hy hφ
      rcases (ltM_emb_iff_exists M y _).mp hy with ⟨j, hj, rfl⟩
      rw [comp_snoc] at hφ
      have hm := (Theory.models_sentence_iff.mp (hbound j hj)) M
      rw [realize_sentence_not, realize_instTuple M φ' (Fin.snoc xs j)] at hm
      exact hm hφ
    · intro k' _ φ' _ ih hk xs hnot
      rw [BoundedFormula.realize_all, not_forall] at hnot
      rcases hnot with ⟨j, hφ⟩
      have h1 := ih hk (Fin.snoc xs j) hφ
      rw [Theory.models_sentence_iff] at h1 ⊢
      intro M
      have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le (k' + 1))
      have hm := h1 M
      rw [realize_sentence_not, realize_instTuple M φ' (Fin.snoc xs j)] at hm
      rw [realize_sentence_not, realize_instTuple M (BoundedFormula.all φ') xs,
        BoundedFormula.realize_all, not_forall]
      refine ⟨emb M j, ?_⟩
      rw [comp_snoc]
      exact hm
  refine ⟨hmain, ?_⟩
  intro k n φ hpi hk xs hnot
  have hsig : IsSigmaN k φ.not := not_pi_isSigma hpi
  have h1 := hmain hsig hk xs (by rw [BoundedFormula.realize_not]; exact hnot)
  rw [Theory.models_sentence_iff] at h1 ⊢
  intro M
  have : ↑M ⊨ PA := Theory.Model.mono (M := ↑M) inferInstance (approxTheory_pa_le k)
  have hm := h1 M
  rw [realize_instTuple M φ.not xs, BoundedFormula.realize_not] at hm
  rw [realize_sentence_not, realize_instTuple M φ xs]
  exact hm

private lemma delta0_pa_complete (ψ : arithLang.Sentence) (hψ : IsPiN 0 ψ) (hnat : ℕ ⊨ ψ) :
    PA ⊨ᵇ ψ := by
  cases hψ with
  | of_delta0 h =>
      rw [Theory.models_sentence_iff]
      intro M
      have hnat' : BoundedFormula.Realize (M := ℕ) ψ Empty.elim Fin.elim0 := by
        rw [Sentence.Realize, Formula.Realize] at hnat
        convert hnat using 1
      have hm := (delta0_abs (M := M) h Fin.elim0).mpr hnat'
      rw [Sentence.Realize, Formula.Realize]
      convert hm using 1

private lemma models_mono {T T' : arithLang.Theory} (hsub : T ⊆ T') {σ : arithLang.Sentence}
    (h : T ⊨ᵇ σ) : T' ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff]
  intro M
  have : ↑M ⊨ T := Theory.Model.mono (M := ↑M) inferInstance hsub
  exact h.realize_sentence ↑M

private lemma approx1_eq_pa_conseq : conseqSet (approxTheory 1) = conseqSet PA := by
  ext σ
  change (approxTheory 1 ⊨ᵇ σ) ↔ (PA ⊨ᵇ σ)
  constructor
  · intro h
    rw [Theory.models_sentence_iff] at h ⊢
    intro M
    have : ↑M ⊨ approxTheory 1 := by
      rw [approxTheory, Theory.model_union_iff]
      refine ⟨inferInstance, ?_⟩
      rw [Theory.model_iff]
      rintro ψ ⟨hpi, hnat⟩
      exact (delta0_pa_complete ψ hpi hnat).realize_sentence ↑M
    exact h ⟨M⟩
  · exact models_mono (approxTheory_pa_le 1)

/-! ## Main proof -/

private theorem main_proof :
    (∀ k : ℕ, 1 ≤ k →
      (ℕ ⊨ approxTheory k) ∧
      conseqSet (approxTheory k) ⊆ truthSet ∧
      truthSet ⊆ irrefSet (approxTheory k)) ∧
    (conseqSet (approxTheory 1) = conseqSet PA ∧ irrefSet (approxTheory 1) = irrefSet PA) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ σ : arithLang.Sentence, IsSigmaN k σ →
        (σ ∈ conseqSet (approxTheory k) ↔ σ ∈ truthSet)) ∧
      (∀ σ : arithLang.Sentence, IsPiN k σ →
        (σ ∈ irrefSet (approxTheory k) ↔ σ ∈ truthSet))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ U : arithLang.Theory,
      (ℕ ⊨ U) → PA ⊆ U → { σ | IsSigmaN k σ ∧ σ ∈ truthSet } ⊆ conseqSet U →
      conseqSet (approxTheory k) ⊆ conseqSet U ∧ irrefSet U ⊆ irrefSet (approxTheory k)) ∧
    (∀ k m : ℕ, 1 ≤ k → k ≤ m →
      conseqSet (approxTheory k) ⊆ conseqSet (approxTheory m) ∧
      irrefSet (approxTheory m) ⊆ irrefSet (approxTheory k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    have : ℕ ⊨ approxTheory k := approxTheory_sound k
    refine ⟨approxTheory_sound k, ?_, ?_⟩
    · intro σ hσ
      exact hσ.realize_sentence ℕ
    · intro σ hσ hnot
      have hfalse : ℕ ⊨ σ.not := hnot.realize_sentence ℕ
      exact ((realize_sentence_not σ).mp hfalse) hσ
  · refine ⟨approx1_eq_pa_conseq, ?_⟩
    ext σ
    change ¬ (approxTheory 1 ⊨ᵇ σ.not) ↔ ¬ (PA ⊨ᵇ σ.not)
    have hmem : σ.not ∈ conseqSet (approxTheory 1) ↔ σ.not ∈ conseqSet PA := by
      rw [approx1_eq_pa_conseq]
    exact not_congr hmem
  · intro k hk
    have : ℕ ⊨ approxTheory k := approxTheory_sound k
    refine ⟨?_, ?_⟩
    · intro σ hσ
      constructor
      · intro h
        exact h.realize_sentence ℕ
      · intro hnat
        change ℕ ⊨ σ at hnat
        have hnat' : BoundedFormula.Realize (M := ℕ) σ Empty.elim Fin.elim0 := by
          rw [Sentence.Realize, Formula.Realize] at hnat
          convert hnat using 1
        exact sigmak_complete_rec.1 hσ hk Fin.elim0 hnat'
    · intro σ hσ
      constructor
      · intro hirref
        by_contra hnot
        change ¬ (ℕ ⊨ σ) at hnot
        have hnot' : ¬ BoundedFormula.Realize (M := ℕ) σ Empty.elim Fin.elim0 := by
          rw [Sentence.Realize, Formula.Realize] at hnot
          intro h
          apply hnot
          convert h using 1
        exact hirref (sigmak_complete_rec.2 hσ hk Fin.elim0 hnot')
      · intro hnat hnot
        have hfalse : ℕ ⊨ σ.not := hnot.realize_sentence ℕ
        exact ((realize_sentence_not σ).mp hfalse) hnat
  · intro k hk U _ hPA hSig
    have hsub : approxTheory k ⊆ conseqSet U := by
      rintro ψ (hpa | ⟨hpi, hnat⟩)
      · exact Theory.models_sentence_of_mem (hPA hpa)
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        simp only [Nat.add_sub_cancel] at hpi
        exact hSig ⟨IsSigmaN.of_pi_pred hpi, hnat⟩
    have hcon : conseqSet (approxTheory k) ⊆ conseqSet U := by
      intro σ hσ
      change approxTheory k ⊨ᵇ σ at hσ
      change U ⊨ᵇ σ
      rw [Theory.models_sentence_iff]
      intro M
      have : ↑M ⊨ approxTheory k := by
        rw [Theory.model_iff]
        intro ψ hψ
        exact (hsub hψ).realize_sentence ↑M
      exact hσ.realize_sentence ↑M
    refine ⟨hcon, ?_⟩
    intro σ hirref hnot
    exact hirref (hcon hnot)
  · intro k m _ hkm
    have hsub : approxTheory k ⊆ approxTheory m := by
      rintro ψ (hpa | ⟨hpi, hnat⟩)
      · exact Or.inl hpa
      · exact Or.inr ⟨pi_mono (Nat.sub_le_sub_right hkm 1) hpi, hnat⟩
    have hcon : conseqSet (approxTheory k) ⊆ conseqSet (approxTheory m) := by
      intro σ hσ
      exact models_mono hsub hσ
    refine ⟨hcon, ?_⟩
    intro σ hirref hnot
    exact hirref (hcon hnot)

end OMA.P_mo_307746

theorem OMA.solution : type_of% @OMA.S_mo_307746.main := OMA.P_mo_307746.main_proof
