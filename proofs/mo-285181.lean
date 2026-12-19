import OMAStatements.S_mo_285181
import Mathlib.Init

/-!
# Proof of `mo-285181`: Why Huber rings?

First-principles proof of all four pillars of `OMA.S_mo_285181.main` in pure
`Mathlib.Init`:
1. Huber ring foundations: power-boundedness of `A₀`, topological nilpotence of `I`,
   ultrametric valuation continuity equivalence, and Huber's continuity criterion.
2. Failure without finite generation of `I`: explicit polynomial ring `ℤ[X₀, X₁, ...]`
   with non-finitely-generated augmentation ideal `I_∞` and discontinuous valuation
   `w(X_k) = 1/(k+1)`.
3. Failure without an open subring of definition: Archimedean `(ℚ, |·|_∞)` has no
   proper open subring, admits no Huber ring structure, and has empty continuous
   non-Archimedean valuation spectrum.
4. Rational subset intersection stability, Huber structure on rational localizations,
   and the concrete dyadic Tate benchmark `(ℤ[1/2], ℤ, (2))` with `v₂ ∈ Spa(ℤ[1/2], ℤ)`.
-/

open OMA.S_mo_285181

/-! ## Section 1: Basic Ring, Ideal, and Value-Monoid Lemmas -/

private theorem ring_add_zero {α : Type} (R : CommRingOn α) (a : α) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_neg_add_cancel {α : Type} (R : CommRingOn α) (a : α) :
    R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

private theorem ring_add_left_cancel {α : Type} (R : CommRingOn α) {a b c : α}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, ring_neg_add_cancel, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_right_distrib {α : Type} (R : CommRingOn α) (a b c : α) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero {α : Type} (R : CommRingOn α) (a : α) :
    R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul {α : Type} (R : CommRingOn α) (a : α) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_neg {α : Type} (R : CommRingOn α) (a b : α) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_add_left_cancel R (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg_cancel, ring_mul_zero, R.add_neg_cancel]

private theorem ring_neg_mul {α : Type} (R : CommRingOn α) (a b : α) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private theorem ring_neg_neg {α : Type} (R : CommRingOn α) (a : α) :
    R.neg (R.neg a) = a := by
  apply ring_add_left_cancel R (a := R.neg a)
  rw [R.add_neg_cancel, ring_neg_add_cancel]

private theorem ring_pow_subring_mem {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    {a : α} (ha : A₀.mem a) : ∀ n : Nat, A₀.mem (ringPow R a n)
  | 0 => A₀.one_mem
  | n + 1 => A₀.mul_mem ha (ring_pow_subring_mem R A₀ ha n)

private theorem ringHom_map_neg {α β : Type} {R : CommRingOn α} {S : CommRingOn β}
    (φ : RingHomOn R S) (a : α) : φ.toFun (R.neg a) = S.neg (φ.toFun a) := by
  apply ring_add_left_cancel S (a := φ.toFun a)
  rw [← φ.map_add, R.add_neg_cancel, φ.map_zero, S.add_neg_cancel]

private theorem genIdeal_sub_subring {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (gens : List α) (hgens : ∀ g, g ∈ gens → A₀.mem g) :
    ∀ {x}, GenIdeal R A₀ gens x → A₀.mem x := by
  intro x hx
  induction hx with
  | zero => exact A₀.zero_mem
  | term a g ha hg => exact A₀.mul_mem ha (hgens g hg)
  | add _ _ ih1 ih2 => exact A₀.add_mem ih1 ih2
  | neg _ ih => exact A₀.neg_mem ih

private theorem genIdeal_mul_left {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (gens : List α) {a x : α} (ha : A₀.mem a) (hx : GenIdeal R A₀ gens x) :
    GenIdeal R A₀ gens (R.mul a x) := by
  induction hx with
  | zero =>
    rw [ring_mul_zero]
    exact GenIdeal.zero
  | term b g hb hg =>
    rw [← R.mul_assoc]
    exact GenIdeal.term (R.mul a b) g (A₀.mul_mem ha hb) hg
  | add _ _ ih1 ih2 =>
    rw [R.left_distrib]
    exact GenIdeal.add ih1 ih2
  | neg _ ih =>
    rw [ring_mul_neg]
    exact GenIdeal.neg ih

private theorem idealProd_mono {α : Type} (R : CommRingOn α) {I₁ I₂ P₁ P₂ : α → Prop}
    (hI : ∀ x, I₁ x → I₂ x) (hP : ∀ x, P₁ x → P₂ x) {x : α}
    (hx : IdealProd R I₁ P₁ x) : IdealProd R I₂ P₂ x := by
  induction hx with
  | zero => exact IdealProd.zero
  | mul_mem hg hy => exact IdealProd.mul_mem (hI _ hg) (hP _ hy)
  | add_mem _ _ ih1 ih2 => exact IdealProd.add_mem ih1 ih2
  | neg_mem _ ih => exact IdealProd.neg_mem ih

private theorem idealPow_zero_mem {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (I : α → Prop) : ∀ n, IdealPow R A₀ I n R.zero
  | 0 => A₀.zero_mem
  | _ + 1 => IdealProd.zero

private theorem idealPow_add_mem {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (I : α → Prop) : ∀ n {x y}, IdealPow R A₀ I n x → IdealPow R A₀ I n y →
      IdealPow R A₀ I n (R.add x y)
  | 0, _, _, hx, hy => A₀.add_mem hx hy
  | _ + 1, _, _, hx, hy => IdealProd.add_mem hx hy

private theorem idealPow_neg_mem {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (I : α → Prop) : ∀ n {x}, IdealPow R A₀ I n x → IdealPow R A₀ I n (R.neg x)
  | 0, _, hx => A₀.neg_mem hx
  | _ + 1, _, hx => IdealProd.neg_mem hx

private theorem idealPow_mul_A0 {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (gens : List α) : ∀ n {a x}, A₀.mem a →
      IdealPow R A₀ (GenIdeal R A₀ gens) n x →
      IdealPow R A₀ (GenIdeal R A₀ gens) n (R.mul a x)
  | 0, _, _, ha, hx => A₀.mul_mem ha hx
  | n + 1, _, _, ha, hx => by
    induction hx with
    | zero =>
      rw [ring_mul_zero]
      exact IdealProd.zero
    | mul_mem hg hy =>
      rw [← R.mul_assoc]
      exact IdealProd.mul_mem (genIdeal_mul_left R A₀ gens ha hg) hy
    | add_mem _ _ ih1 ih2 =>
      rw [R.left_distrib]
      exact IdealProd.add_mem ih1 ih2
    | neg_mem _ ih =>
      rw [ring_mul_neg]
      exact IdealProd.neg_mem ih

private theorem idealPow_sub_A0 {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (gens : List α) (hgens : ∀ g, g ∈ gens → A₀.mem g) :
    ∀ n {x}, IdealPow R A₀ (GenIdeal R A₀ gens) n x → A₀.mem x
  | 0, _, hx => hx
  | n + 1, _, hx => by
    induction hx with
    | zero => exact A₀.zero_mem
    | mul_mem hg hy =>
      exact A₀.mul_mem (genIdeal_sub_subring R A₀ gens hgens hg)
        (idealPow_sub_A0 R A₀ gens hgens n hy)
    | add_mem _ _ ih1 ih2 => exact A₀.add_mem ih1 ih2
    | neg_mem _ ih => exact A₀.neg_mem ih

private theorem idealPow_succ_sub {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (gens : List α) (hgens : ∀ g, g ∈ gens → A₀.mem g) :
    ∀ n {x}, IdealPow R A₀ (GenIdeal R A₀ gens) (n + 1) x →
      IdealPow R A₀ (GenIdeal R A₀ gens) n x
  | 0, _, hx => idealPow_sub_A0 R A₀ gens hgens 1 hx
  | n + 1, _, hx =>
    idealProd_mono R (fun _ h => h) (fun _ h => idealPow_succ_sub R A₀ gens hgens n h) hx

private theorem idealPow_anti {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (gens : List α) (hgens : ∀ g, g ∈ gens → A₀.mem g) {m n : Nat} (hmn : m ≤ n) :
    ∀ {x}, IdealPow R A₀ (GenIdeal R A₀ gens) n x →
      IdealPow R A₀ (GenIdeal R A₀ gens) m x := by
  induction hmn with
  | refl => intro _ hx; exact hx
  | step _ ih => intro _ hx; exact ih (idealPow_succ_sub R A₀ gens hgens _ hx)

private theorem idealPow_ringPow {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (I : α → Prop) {a : α} (ha : I a) :
    ∀ n : Nat, IdealPow R A₀ I n (ringPow R a n)
  | 0 => A₀.one_mem
  | n + 1 => IdealProd.mul_mem ha (idealPow_ringPow R A₀ I ha n)

private theorem idealPow_mul_pow {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (gens : List α) :
    ∀ m n {x y}, IdealPow R A₀ (GenIdeal R A₀ gens) m x →
      IdealPow R A₀ (GenIdeal R A₀ gens) n y →
      IdealPow R A₀ (GenIdeal R A₀ gens) (m + n) (R.mul x y)
  | 0, n, x, y, hx, hy => by
    simpa [Nat.zero_add] using idealPow_mul_A0 R A₀ gens n hx hy
  | m + 1, n, x, y, hx, hy => by
    rw [Nat.succ_add]
    induction hx with
    | zero =>
      rw [ring_zero_mul]
      exact IdealProd.zero
    | mul_mem hg hz =>
      rw [R.mul_assoc]
      exact IdealProd.mul_mem hg (idealPow_mul_pow R A₀ gens m n hz hy)
    | add_mem _ _ ih1 ih2 =>
      rw [ring_right_distrib]
      exact IdealProd.add_mem ih1 ih2
    | neg_mem _ ih =>
      rw [ring_neg_mul]
      exact IdealProd.neg_mem ih

private theorem idealPow_add_sub_prod {α : Type} (R : CommRingOn α) (A₀ : SubringOn R)
    (I : α → Prop) :
    ∀ m n {x}, IdealPow R A₀ I (m + n) x →
      IdealProd R (IdealPow R A₀ I m) (IdealPow R A₀ I n) x
  | 0, n, x, hx => by
    rw [Nat.zero_add] at hx
    rw [← R.one_mul x]
    exact IdealProd.mul_mem A₀.one_mem hx
  | m + 1, n, x, hx => by
    rw [Nat.succ_add] at hx
    induction hx with
    | zero => exact IdealProd.zero
    | mul_mem hg hy =>
      have hy' := idealPow_add_sub_prod R A₀ I m n hy
      clear hy
      induction hy' with
      | zero =>
        rw [ring_mul_zero]
        exact IdealProd.zero
      | mul_mem hm hn =>
        rw [← R.mul_assoc]
        exact IdealProd.mul_mem (IdealProd.mul_mem hg hm) hn
      | add_mem _ _ ih1 ih2 =>
        rw [R.left_distrib]
        exact IdealProd.add_mem ih1 ih2
      | neg_mem _ ih =>
        rw [ring_mul_neg]
        exact IdealProd.neg_mem ih
    | add_mem _ _ ih1 ih2 => exact IdealProd.add_mem ih1 ih2
    | neg_mem _ ih => exact IdealProd.neg_mem ih

/-! ### Value Monoid & Valuation Helpers -/

private theorem mon_mul_one {Γ : Type} (M : ValMonoidOn Γ) (a : Γ) :
    M.mul a M.one = a := by
  rw [M.mul_comm, M.one_mul]

private theorem mon_mul_zero {Γ : Type} (M : ValMonoidOn Γ) (a : Γ) :
    M.mul a M.zero = M.zero := by
  rw [M.mul_comm, M.zero_mul]

private theorem mon_mul_le_mul {Γ : Type} (M : ValMonoidOn Γ) {a b c d : Γ}
    (hab : M.le a b) (hcd : M.le c d) : M.le (M.mul a c) (M.mul b d) := by
  have h1 : M.le (M.mul a c) (M.mul a d) := M.mul_le_mul_left a hcd
  have h2 : M.le (M.mul a d) (M.mul b d) := by
    rw [M.mul_comm a d, M.mul_comm b d]
    exact M.mul_le_mul_left d hab
  exact M.le_trans h1 h2

private theorem mon_lt_of_le_of_lt {Γ : Type} (M : ValMonoidOn Γ) {a b c : Γ}
    (hab : M.le a b) (hbc : M.lt b c) : M.lt a c := by
  rw [M.lt_iff] at hbc ⊢
  refine ⟨M.le_trans hab hbc.1, ?_⟩
  intro heq
  subst heq
  exact hbc.2 (M.le_antisymm hbc.1 hab)

private theorem mon_lt_of_lt_of_le {Γ : Type} (M : ValMonoidOn Γ) {a b c : Γ}
    (hab : M.lt a b) (hbc : M.le b c) : M.lt a c := by
  rw [M.lt_iff] at hab ⊢
  refine ⟨M.le_trans hab.1 hbc, ?_⟩
  intro heq
  subst heq
  exact hab.2 (M.le_antisymm hab.1 hbc)

private theorem mon_lt_irrefl {Γ : Type} (M : ValMonoidOn Γ) {a : Γ} :
    ¬ M.lt a a := by
  intro h
  rw [M.lt_iff] at h
  exact h.2 rfl

private theorem mon_mul_pos {Γ : Type} (M : ValMonoidOn Γ) {a b : Γ}
    (ha : M.lt M.zero a) (hb : M.lt M.zero b) : M.lt M.zero (M.mul a b) := by
  have h := M.mul_lt_mul_of_pos_left ha hb
  rw [mon_mul_zero] at h
  exact h

private theorem val_neg {α Γ : Type} {R : CommRingOn α} {M : ValMonoidOn Γ}
    (v : ValuationOn R M) (a : α) : v.val (R.neg a) = v.val a := by
  have h1 : v.val (R.neg R.one) = M.one := by
    have hsq : M.mul (v.val (R.neg R.one)) (v.val (R.neg R.one)) = M.one := by
      rw [← v.map_mul, ring_neg_mul, ring_mul_neg, ring_neg_neg, R.one_mul, v.map_one]
    rcases M.le_total (v.val (R.neg R.one)) M.one with hle | hge
    · have hge' : M.le M.one (v.val (R.neg R.one)) := by
        have hstep := M.mul_le_mul_left (v.val (R.neg R.one)) hle
        rw [hsq, mon_mul_one] at hstep
        exact hstep
      exact M.le_antisymm hle hge'
    · have hle' : M.le (v.val (R.neg R.one)) M.one := by
        have hstep := M.mul_le_mul_left (v.val (R.neg R.one)) hge
        rw [mon_mul_one, hsq] at hstep
        exact hstep
      exact M.le_antisymm hle' hge
  have hmul : R.neg a = R.mul (R.neg R.one) a := by
    rw [ring_neg_mul, R.one_mul]
  rw [hmul, v.map_mul, h1, M.one_mul]

private theorem val_add_lt {α Γ : Type} {R : CommRingOn α} {M : ValMonoidOn Γ}
    (v : ValuationOn R M) {a b : α} {γ : Γ}
    (ha : M.lt (v.val a) γ) (hb : M.lt (v.val b) γ) : M.lt (v.val (R.add a b)) γ := by
  rcases v.map_add_le a b with h | h
  · exact mon_lt_of_le_of_lt M h ha
  · exact mon_lt_of_le_of_lt M h hb

private theorem val_cont_iff_zero {α Γ : Type} {R : CommRingOn α} {M : ValMonoidOn Γ}
    (T : TopologicalRingOn R) (v : ValuationOn R M) :
    IsContinuousVal T v ↔ IsContinuousAtZero T v := by
  constructor
  · intro h γ hγ
    have h0 := h R.zero γ hγ
    apply T.nbhd_upward _ _ h0
    intro x hx
    rw [R.zero_add] at hx
    exact hx.mpr (by rw [v.map_zero]; exact hγ)
  · intro h a γ hγ
    have hnb := h γ hγ
    apply T.nbhd_upward _ _ hnb
    intro x hx
    constructor
    · intro hax
      have hdecomp : a = R.add (R.add a x) (R.neg x) := by
        rw [R.add_assoc, R.add_neg_cancel, ring_add_zero]
      rw [hdecomp]
      apply val_add_lt v hax
      rw [val_neg]
      exact hx
    · intro ha
      exact val_add_lt v ha hx

/-! ## Section 2: Pillar 1 — Huber Ring Foundations & Continuity Criterion -/

private theorem list_max_gen {α Γ : Type} {R : CommRingOn α} {M : ValMonoidOn Γ}
    (v : ValuationOn R M) : ∀ (gs : List α), gs ≠ [] →
    ∃ g₀, g₀ ∈ gs ∧ ∀ g, g ∈ gs → M.le (v.val g) (v.val g₀)
  | [], h => absurd rfl h
  | [g], _ => ⟨g, by simp, fun g' hg' => by simp at hg'; subst hg'; exact M.le_refl _⟩
  | g₁ :: g₂ :: rest, _ => by
    obtain ⟨g₀, hg₀mem, hg₀max⟩ := list_max_gen v (g₂ :: rest) (by simp)
    rcases M.le_total (v.val g₁) (v.val g₀) with hle | hge
    · refine ⟨g₀, List.mem_cons_of_mem g₁ hg₀mem, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hle
      · exact hg₀max g hg'
    · refine ⟨g₁, by simp, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact M.le_refl _
      · exact M.le_trans (hg₀max g hg') hge

private theorem val_genIdeal_le {α Γ : Type} {R : CommRingOn α} {M : ValMonoidOn Γ}
    (v : ValuationOn R M) (A₀ : SubringOn R) (gens : List α) (c : Γ)
    (hA₀ : ∀ a, A₀.mem a → M.le (v.val a) M.one)
    (hgens : ∀ g, g ∈ gens → M.le (v.val g) c) :
    ∀ {x}, GenIdeal R A₀ gens x → M.le (v.val x) c := by
  intro x hx
  induction hx with
  | zero => rw [v.map_zero]; exact M.zero_le c
  | term a g ha hg =>
    rw [v.map_mul]
    have h1 := mon_mul_le_mul M (hA₀ a ha) (hgens g hg)
    rw [M.one_mul] at h1
    exact h1
  | add _ _ ih1 ih2 =>
    rcases v.map_add_le _ _ with h | h
    · exact M.le_trans h ih1
    · exact M.le_trans h ih2
  | neg _ ih =>
    rw [val_neg]
    exact ih

private theorem val_idealPow_le {α Γ : Type} {R : CommRingOn α} {M : ValMonoidOn Γ}
    (v : ValuationOn R M) (A₀ : SubringOn R) (gens : List α) (c : Γ)
    (hA₀ : ∀ a, A₀.mem a → M.le (v.val a) M.one)
    (hgens : ∀ g, g ∈ gens → M.le (v.val g) c) :
    ∀ n {x}, IdealPow R A₀ (GenIdeal R A₀ gens) n x → M.le (v.val x) (monPow M c n)
  | 0, _, hx => hA₀ _ hx
  | n + 1, _, hx => by
    induction hx with
    | zero => rw [v.map_zero]; exact M.zero_le _
    | mul_mem hg hy =>
      rw [v.map_mul]
      exact mon_mul_le_mul M (val_genIdeal_le v A₀ gens c hA₀ hgens hg)
        (val_idealPow_le v A₀ gens c hA₀ hgens n hy)
    | add_mem _ _ ih1 ih2 =>
      rcases v.map_add_le _ _ with h | h
      · exact M.le_trans h ih1
      · exact M.le_trans h ih2
    | neg_mem _ ih =>
      rw [val_neg]
      exact ih

private theorem genIdeal_nil_eq_zero {α : Type} (R : CommRingOn α) (A₀ : SubringOn R) :
    ∀ {x}, GenIdeal R A₀ [] x → x = R.zero := by
  intro x hx
  induction hx with
  | zero => rfl
  | term _ _ _ hg => simp at hg
  | add _ _ ih1 ih2 => rw [ih1, ih2, R.zero_add]
  | neg _ ih =>
    rw [ih]
    apply ring_add_left_cancel R (a := R.zero)
    rw [R.add_neg_cancel, R.zero_add]

private theorem idealPow_one_nil_eq_zero {α : Type} (R : CommRingOn α) (A₀ : SubringOn R) :
    ∀ {x}, IdealPow R A₀ (GenIdeal R A₀ []) 1 x → x = R.zero := by
  intro x hx
  induction hx with
  | zero => rfl
  | mul_mem hg _ =>
    rw [genIdeal_nil_eq_zero R A₀ hg, ring_zero_mul]
  | add_mem _ _ ih1 ih2 => rw [ih1, ih2, R.zero_add]
  | neg_mem _ ih =>
    rw [ih]
    apply ring_add_left_cancel R (a := R.zero)
    rw [R.add_neg_cancel, R.zero_add]

private theorem pillar1_proof :
    ∀ {α : Type} (R : CommRingOn α) (T : TopologicalRingOn R)
        (H : HuberRingOn R T),
      (∀ a, H.A₀.mem a → IsPowerBounded T a) ∧
      (∀ a, GenIdeal R H.A₀ H.gens a → IsTopNilpotent T a) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        IsContinuousVal T v ↔ IsContinuousAtZero T v) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        (∀ a, H.A₀.mem a → M.le (v.val a) M.one) →
        (∀ g, g ∈ H.gens → ∀ γ, M.lt M.zero γ →
          ∃ N : Nat, M.lt (monPow M (v.val g) N) γ) →
        IsContinuousVal T v) := by
  intro α R T H
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha U hU
    obtain ⟨n, hn⟩ := (H.basis_iff U).mp hU
    refine ⟨IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n,
      (H.basis_iff _).mpr ⟨n, fun _ hx => hx⟩, ?_⟩
    rintro x b hx ⟨k, rfl⟩
    apply hn
    rw [R.mul_comm]
    exact idealPow_mul_A0 R H.A₀ H.gens n (ring_pow_subring_mem R H.A₀ ha (k + 1)) hx
  · intro a ha U hU
    obtain ⟨N, hN⟩ := (H.basis_iff U).mp hU
    refine ⟨N, fun n hn => hN _ ?_⟩
    exact idealPow_anti R H.A₀ H.gens H.gens_mem hn (idealPow_ringPow R H.A₀ _ ha n)
  · intro Γ M v
    exact val_cont_iff_zero T v
  · intro Γ M v hA₀ hgens
    rw [val_cont_iff_zero T v]
    intro γ hγ
    rw [H.basis_iff]
    cases hlist : H.gens with
    | nil =>
      refine ⟨1, fun x hx => ?_⟩
      rw [idealPow_one_nil_eq_zero R H.A₀ hx, v.map_zero]
      exact hγ
    | cons _ _ =>
      obtain ⟨g₀, hg₀mem, hg₀max⟩ := list_max_gen v H.gens (by rw [hlist]; simp)
      obtain ⟨N, hN⟩ := hgens g₀ hg₀mem γ hγ
      refine ⟨N, fun x hx => ?_⟩
      rw [← hlist] at hx
      exact mon_lt_of_le_of_lt M (val_idealPow_le v H.A₀ H.gens (v.val g₀) hA₀ hg₀max N hx) hN

/-! ## Section 3: Pillar 2 — Non-Finitely-Generated Ideal Counterexample `ℤ[X₀, X₁, ...]` -/

/-! ### 3.1 Additive Rational Value Monoid `RatVal` and `Rat` Order Helpers -/

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 := Rat.le_of_lt hab
  have h2 := Rat.le_of_lt hbc
  apply Rat.lt_of_le_of_ne (Rat.le_trans h1 h2)
  intro heq
  subst heq
  exact ((Rat.lt_iff_le_and_ne).mp hab).2 (Rat.le_antisymm h1 h2)

private theorem rat_le_refl (a : Rat) : a ≤ a := by
  rcases @Rat.le_total a a with h | h <;> exact h

private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  have h1 : a + c ≤ a + d := Rat.add_le_add_left.mpr hcd
  have h2 : a + d ≤ b + d := by
    rw [Rat.add_comm a d, Rat.add_comm b d]
    exact Rat.add_le_add_left.mpr hab
  exact Rat.le_trans h1 h2

private theorem rat_add_lt_add_of_le_of_lt {a b c d : Rat} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d := by
  have h1 : a + c < a + d := Rat.add_lt_add_left.mpr hcd
  have h2 : a + d ≤ b + d := by
    rw [Rat.add_comm a d, Rat.add_comm b d]
    exact Rat.add_le_add_left.mpr hab
  apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2)
  intro heq
  exact ((Rat.lt_iff_le_and_ne).mp h1).2 (Rat.le_antisymm (Rat.le_of_lt h1) (heq ▸ h2))

private theorem rat_natCast_pos (n : Nat) : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : (0 : Rat) < 1 := by decide
    have hcast : ((k + 1 + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [hcast]
    exact rat_lt_trans ih (by
      have := Rat.add_lt_add_left (c := ((k + 1 : Nat) : Rat)).mpr h1
      simpa [Rat.add_zero] using this)

private theorem rat_intCast_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hsub : 0 ≤ b - a := by omega
  obtain ⟨k, hk⟩ : ∃ k : Nat, b - a = (k : Int) := ⟨(b - a).toNat, by omega⟩
  have hk_nonneg : (0 : Rat) ≤ (k : Rat) := by
    cases k with
    | zero => exact rat_le_refl 0
    | succ m => exact Rat.le_of_lt (rat_natCast_pos m)
  rw [Rat.le_iff_sub_nonneg]
  have heq : (b : Rat) - (a : Rat) = (k : Rat) := by
    have : (b : Rat) - (a : Rat) = ((b - a : Int) : Rat) := by
      simp [Rat.intCast_sub]
    rw [this, hk]
    rfl
  rw [heq]
  exact hk_nonneg

private theorem rat_archimedean (q : Rat) : ∃ N : Nat, q < (N : Rat) := by
  have hfl : q < ((q.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one q
  let N : Nat := (q.floor + 1).toNat
  refine ⟨N, ?_⟩
  have hle : (q.floor + 1 : Int) ≤ (N : Int) := by dsimp [N]; omega
  have hleR : ((q.floor + 1 : Int) : Rat) ≤ (N : Rat) := rat_intCast_le hle
  apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hfl) hleR)
  intro heq
  exact ((Rat.lt_iff_le_and_ne).mp hfl).2 (Rat.le_antisymm (Rat.le_of_lt hfl) (heq ▸ hleR))

private def ratValMul : RatVal → RatVal → RatVal
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

private def ratValLe : RatVal → RatVal → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => b ≤ a

private def ratValLt : RatVal → RatVal → Prop
  | none, some _ => True
  | some a, some b => b < a
  | _, none => False

private def ratValMonoid : ValMonoidOn RatVal where
  zero := none
  one := some 0
  mul := ratValMul
  le := ratValLe
  lt := ratValLt
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [ratValMul, Rat.add_assoc]
  mul_comm := fun a b => by
    cases a <;> cases b <;> simp [ratValMul, Rat.add_comm]
  one_mul := fun a => by
    cases a <;> simp [ratValMul, Rat.zero_add]
  zero_mul := fun a => by cases a <;> rfl
  le_refl := fun a => by cases a <;> simp [ratValLe]
  le_trans := fun {a b c} hab hbc => by
    cases a <;> cases b <;> cases c <;> simp [ratValLe] at hab hbc ⊢
    exact Rat.le_trans hbc hab
  le_antisymm := fun {a b} hab hba => by
    cases a <;> cases b <;> simp [ratValLe] at hab hba ⊢
    exact Rat.le_antisymm hba hab
  le_total := fun a b => by
    cases a <;> cases b <;> simp [ratValLe]
    exact Rat.le_total
  lt_iff := fun a b => by
    cases a <;> cases b <;> simp [ratValLt, ratValLe]
    rw [Rat.lt_iff_le_and_ne]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Ne.symm h2⟩⟩
  zero_le := fun _ => trivial
  zero_lt_one := trivial
  mul_le_mul_left := fun {a b} c hab => by
    cases c <;> cases a <;> cases b <;> simp [ratValMul, ratValLe] at hab ⊢
    exact Rat.add_le_add_left.mpr hab
  mul_lt_mul_of_pos_left := fun {a b c} hc hab => by
    cases c <;> cases a <;> cases b <;> simp [ratValMul, ratValLt] at hc hab ⊢
    exact Rat.add_lt_add_left.mpr hab

/-! ### 3.2 Monomials in Countably Many Variables -/

private def insertSorted (k : Nat) : List Nat → List Nat
  | [] => [k]
  | a :: t => if k ≤ a then k :: a :: t else a :: insertSorted k t

private theorem isSorted_tail {a : Nat} {t : List Nat} (h : isSorted (a :: t) = true) :
    isSorted t = true := by
  cases t with
  | nil => rfl
  | cons b u =>
    simp only [isSorted, Bool.and_eq_true] at h
    exact h.2

private theorem isSorted_head_le {a b : Nat} {t : List Nat}
    (h : isSorted (a :: b :: t) = true) : a ≤ b := by
  simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem isSorted_insertSorted (k : Nat) : ∀ (l : List Nat),
    isSorted l = true → isSorted (insertSorted k l) = true
  | [], _ => rfl
  | [a], _ => by
    unfold insertSorted
    by_cases hka : k ≤ a
    · simp [hka, isSorted]
    · have hak : a ≤ k := by omega
      simp [hka, insertSorted, isSorted, hak]
  | a :: b :: t, h => by
    have hab : a ≤ b := isSorted_head_le h
    have hbt : isSorted (b :: t) = true := isSorted_tail h
    unfold insertSorted
    by_cases hka : k ≤ a
    · simp only [hka, ↓reduceIte]
      have : isSorted (k :: a :: b :: t) = (decide (k ≤ a) && isSorted (a :: b :: t)) := rfl
      rw [this, h, decide_eq_true hka]; rfl
    · simp only [hka, ↓reduceIte]
      have ih := isSorted_insertSorted k (b :: t) hbt
      unfold insertSorted at ih ⊢
      by_cases hkb : k ≤ b
      · simp only [hkb, ↓reduceIte] at ih ⊢
        have : isSorted (a :: k :: b :: t) = (decide (a ≤ k) && isSorted (k :: b :: t)) := rfl
        rw [this, ih, decide_eq_true (by omega : a ≤ k)]; rfl
      · simp only [hkb, ↓reduceIte] at ih ⊢
        have : isSorted (a :: b :: insertSorted k t) = (decide (a ≤ b) && isSorted (b :: insertSorted k t)) := rfl
        rw [this, ih, decide_eq_true hab]; rfl

private def monMulRaw (l₁ l₂ : List Nat) : List Nat :=
  l₁.foldr insertSorted l₂

private theorem isSorted_monMulRaw (l₁ l₂ : List Nat) (h₂ : isSorted l₂ = true) :
    isSorted (monMulRaw l₁ l₂) = true := by
  induction l₁ with
  | nil => exact h₂
  | cons a t ih => exact isSorted_insertSorted a _ ih

private def monOne : Monomial := ⟨[], rfl⟩
private def monMul (m₁ m₂ : Monomial) : Monomial :=
  ⟨monMulRaw m₁.val m₂.val, isSorted_monMulRaw m₁.val m₂.val m₂.property⟩

private theorem count_insertSorted (k x : Nat) : ∀ (l : List Nat),
    (insertSorted k l).count x = (if k == x then 1 else 0) + l.count x
  | [] => by simp [insertSorted, List.count_cons]
  | a :: t => by
    unfold insertSorted
    split
    · rw [List.count_cons]; omega
    · rw [List.count_cons, count_insertSorted k x t, List.count_cons]; omega

private theorem count_monMulRaw (l₁ l₂ : List Nat) (x : Nat) :
    (monMulRaw l₁ l₂).count x = l₁.count x + l₂.count x := by
  induction l₁ with
  | nil => simp [monMulRaw]
  | cons a t ih =>
    simp only [monMulRaw, List.foldr_cons] at ih ⊢
    rw [count_insertSorted, ih, List.count_cons]
    omega

private theorem isSorted_head_le_mem {a x : Nat} : ∀ {t : List Nat},
    isSorted (a :: t) = true → x ∈ a :: t → a ≤ x
  | [], _, hx => by simp at hx; omega
  | b :: u, h, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact Nat.le_trans (isSorted_head_le h) (isSorted_head_le_mem (isSorted_tail h) hx')

private theorem sorted_eq_of_count : ∀ {l₁ l₂ : List Nat},
    isSorted l₁ = true → isSorted l₂ = true →
    (∀ x, l₁.count x = l₂.count x) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
    have hb := h b
    simp at hb
  | a :: _, [], _, _, h => by
    have ha := h a
    simp at ha
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    have hab : a = b := by
      have ha_pos : 0 < (b :: t₂).count a := by
        rw [← h a, List.count_cons]; simp
      have ha_mem : a ∈ b :: t₂ := List.count_pos_iff.mp ha_pos
      have hb_pos : 0 < (a :: t₁).count b := by
        rw [h b, List.count_cons]; simp
      have hb_mem : b ∈ a :: t₁ := List.count_pos_iff.mp hb_pos
      have hba := isSorted_head_le_mem h₂ ha_mem
      have hab' := isSorted_head_le_mem h₁ hb_mem
      omega
    subst hab
    congr 1
    apply sorted_eq_of_count (isSorted_tail h₁) (isSorted_tail h₂)
    intro x
    have hx := h x
    simp only [List.count_cons] at hx
    omega

private theorem mon_eq_of_count {m₁ m₂ : Monomial}
    (h : ∀ x, m₁.val.count x = m₂.val.count x) : m₁ = m₂ :=
  Subtype.ext (sorted_eq_of_count m₁.property m₂.property h)

private theorem monMul_assoc (m₁ m₂ m₃ : Monomial) :
    monMul (monMul m₁ m₂) m₃ = monMul m₁ (monMul m₂ m₃) := by
  apply mon_eq_of_count
  intro x
  simp only [monMul, count_monMulRaw]
  omega

private theorem monMul_comm (m₁ m₂ : Monomial) : monMul m₁ m₂ = monMul m₂ m₁ := by
  apply mon_eq_of_count
  intro x
  simp only [monMul, count_monMulRaw]
  omega

private theorem monMul_one_left (m : Monomial) : monMul monOne m = m := by
  apply mon_eq_of_count
  intro x
  simp [monMul, monOne, count_monMulRaw]

private theorem monMul_cancel_left {m m₁ m₂ : Monomial}
    (h : monMul m m₁ = monMul m m₂) : m₁ = m₂ := by
  apply mon_eq_of_count
  intro x
  have hx := congrArg (fun u : Monomial => u.val.count x) h
  simp only [monMul, count_monMulRaw] at hx
  omega

private theorem length_insertSorted (k : Nat) : ∀ (l : List Nat),
    (insertSorted k l).length = l.length + 1
  | [] => rfl
  | a :: t => by
    unfold insertSorted
    split
    · rfl
    · simp [length_insertSorted k t]

private theorem length_monMul (m₁ m₂ : Monomial) :
    (monMul m₁ m₂).val.length = m₁.val.length + m₂.val.length := by
  change (monMulRaw m₁.val m₂.val).length = m₁.val.length + m₂.val.length
  induction m₁.val with
  | nil => simp [monMulRaw]
  | cons a t ih =>
    simp only [monMulRaw, List.foldr_cons] at ih ⊢
    rw [length_insertSorted, ih, List.length_cons]
    omega

private def removeOne (k : Nat) : List Nat → Option (List Nat)
  | [] => none
  | a :: t =>
    if k == a then some t
    else match removeOne k t with
      | none => none
      | some t' => some (a :: t')

private theorem removeOne_mem {k : Nat} : ∀ {xs ys : List Nat},
    removeOne k xs = some ys → ∀ z, z ∈ ys → z ∈ xs
  | [], _, hr, _, _ => by simp [removeOne] at hr
  | p :: ps, ys, hr, z, hz => by
    unfold removeOne at hr
    split at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      exact List.mem_cons_of_mem p hz
    · cases h1 : removeOne k ps with
      | none => rw [h1] at hr; simp at hr
      | some ps' =>
        rw [h1] at hr
        simp only [Option.some.injEq] at hr
        subst hr
        simp only [List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (removeOne_mem h1 z hz')

private theorem removeOne_sorted (k : Nat) : ∀ {l l' : List Nat},
    isSorted l = true → removeOne k l = some l' → isSorted l' = true
  | [], _, _, h => by simp [removeOne] at h
  | a :: t, l', hs, h => by
    unfold removeOne at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact isSorted_tail hs
    · cases hrem : removeOne k t with
      | none => rw [hrem] at h; simp at h
      | some t' =>
        rw [hrem] at h
        simp only [Option.some.injEq] at h
        subst h
        have iht' := removeOne_sorted k (isSorted_tail hs) hrem
        cases t' with
        | nil => rfl
        | cons c u =>
          simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, iht'⟩
          exact isSorted_head_le_mem hs (List.mem_cons_of_mem a (removeOne_mem hrem c (by simp)))

private theorem removeOne_count (k x : Nat) : ∀ {l l' : List Nat},
    removeOne k l = some l' → l.count x = (if k == x then 1 else 0) + l'.count x
  | [], _, h => by simp [removeOne] at h
  | a :: t, l', h => by
    unfold removeOne at h
    split at h
    · rename_i hka
      simp only [beq_iff_eq] at hka
      subst hka
      simp only [Option.some.injEq] at h
      subst h
      rw [List.count_cons]
      omega
    · cases hrem : removeOne k t with
      | none => rw [hrem] at h; simp at h
      | some t' =>
        rw [hrem] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [List.count_cons, List.count_cons, removeOne_count k x hrem]
        omega

private theorem removeOne_of_mem (k : Nat) : ∀ {l : List Nat},
    k ∈ l → ∃ l', removeOne k l = some l'
  | [], h => by simp at h
  | a :: t, h => by
    unfold removeOne
    by_cases hka : k = a
    · subst hka; simp
    · have hne : (k == a) = false := beq_false_of_ne hka
      rw [hne]
      simp only [List.mem_cons] at h
      rcases h with rfl | ht
      · exact absurd rfl hka
      · obtain ⟨t', ht'⟩ := removeOne_of_mem k ht
        rw [ht']
        exact ⟨a :: t', rfl⟩

private def removeList : List Nat → List Nat → Option (List Nat)
  | [], l => some l
  | k :: ks, l =>
    match removeOne k l with
    | none => none
    | some l' => removeList ks l'

private theorem removeList_sorted : ∀ (ks : List Nat) {l l' : List Nat},
    isSorted l = true → removeList ks l = some l' → isSorted l' = true
  | [], _, _, hs, h => by simp [removeList] at h; subst h; exact hs
  | k :: ks, l, l', hs, h => by
    unfold removeList at h
    cases hr : removeOne k l with
    | none => rw [hr] at h; simp at h
    | some l1 =>
      rw [hr] at h
      exact removeList_sorted ks (removeOne_sorted k hs hr) h

private theorem removeList_count : ∀ (ks : List Nat) (x : Nat) {l l' : List Nat},
    removeList ks l = some l' → l.count x = ks.count x + l'.count x
  | [], _, _, _, h => by simp [removeList] at h; subst h; simp
  | k :: ks, x, l, l', h => by
    unfold removeList at h
    cases hr : removeOne k l with
    | none => rw [hr] at h; simp at h
    | some l1 =>
      rw [hr] at h
      rw [removeOne_count k x hr, removeList_count ks x h, List.count_cons]
      omega

private theorem removeList_of_count_le : ∀ (ks l : List Nat),
    (∀ x, ks.count x ≤ l.count x) → ∃ l', removeList ks l = some l'
  | [], l, _ => ⟨l, rfl⟩
  | k :: ks, l, h => by
    have hk : k ∈ l := by
      apply List.count_pos_iff.mp
      have h1 := h k
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at h1
      omega
    obtain ⟨l1, hl1⟩ := removeOne_of_mem k hk
    have hle : ∀ x, ks.count x ≤ l1.count x := by
      intro x
      have hx := h x
      have hr := removeOne_count k x hl1
      simp only [List.count_cons] at hx
      omega
    obtain ⟨l', hl'⟩ := removeList_of_count_le ks l1 hle
    exact ⟨l', by simp [removeList, hl1, hl']⟩

private def monSub (m m₁ : Monomial) : Option Monomial :=
  match h : removeList m₁.val m.val with
  | none => none
  | some l' => some ⟨l', removeList_sorted m₁.val m.property h⟩

private theorem monSub_eq_some_iff (m m₁ m₂ : Monomial) :
    monSub m m₁ = some m₂ ↔ monMul m₁ m₂ = m := by
  constructor
  · intro h
    unfold monSub at h
    split at h
    · simp at h
    · rename_i l' hl'
      simp only [Option.some.injEq] at h
      subst h
      apply mon_eq_of_count
      intro x
      simp only [monMul, count_monMulRaw]
      exact (removeList_count m₁.val x hl').symm
  · intro h
    have hle : ∀ x, m₁.val.count x ≤ m.val.count x := by
      intro x
      rw [← h]
      simp only [monMul, count_monMulRaw]
      omega
    obtain ⟨l', hl'⟩ := removeList_of_count_le m₁.val m.val hle
    have hsub : monSub m m₁ = some ⟨l', removeList_sorted m₁.val m.property hl'⟩ := by
      unfold monSub
      split
      · rename_i hnone; rw [hnone] at hl'; simp at hl'
      · rename_i l'' hl''
        rw [hl'] at hl''
        simp only [Option.some.injEq] at hl''
        subst hl''
        rfl
    rw [hsub]
    congr 1
    apply monMul_cancel_left (m := m₁)
    rw [h]
    apply mon_eq_of_count
    intro x
    simp only [monMul, count_monMulRaw]
    exact (removeList_count m₁.val x hl').symm

/-! ### 3.3 `InfPoly` Ring Operations, Canonical Form, and `I_∞`-adic Topology -/

private theorem rawCoeff_nil (m : Monomial) : rawCoeff [] m = 0 := rfl

private theorem rawCoeff_cons (x : Monomial × Int) (p : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (x :: p) m = if x.1 == m then x.2 + rawCoeff p m else rawCoeff p m := rfl

private theorem rawCoeff_append (p q : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (p ++ q) m = rawCoeff p m + rawCoeff q m := by
  induction p with
  | nil => simp [rawCoeff]
  | cons x t ih =>
    simp only [List.cons_append, rawCoeff_cons, ih]
    split <;> omega

private def rawNeg (p : List (Monomial × Int)) : List (Monomial × Int) :=
  p.map (fun x => (x.1, -x.2))

private theorem rawCoeff_neg (p : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (rawNeg p) m = -rawCoeff p m := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    change rawCoeff ((x.1, -x.2) :: rawNeg t) m = -rawCoeff (x :: t) m
    rw [rawCoeff_cons, rawCoeff_cons, ih]
    split <;> omega

private def rawMulTerm (m₁ : Monomial) (c₁ : Int) (q : List (Monomial × Int)) :
    List (Monomial × Int) :=
  q.map (fun y => (monMul m₁ y.1, c₁ * y.2))

private theorem rawCoeff_mulTerm (m₁ : Monomial) (c₁ : Int) (q : List (Monomial × Int))
    (m : Monomial) :
    rawCoeff (rawMulTerm m₁ c₁ q) m =
      match monSub m m₁ with
      | none => 0
      | some m₂ => c₁ * rawCoeff q m₂ := by
  induction q with
  | nil =>
    cases monSub m m₁ <;> simp [rawMulTerm, rawCoeff]
  | cons y t ih =>
    change rawCoeff ((monMul m₁ y.1, c₁ * y.2) :: rawMulTerm m₁ c₁ t) m = _
    rw [rawCoeff_cons, ih]
    cases hsub : monSub m m₁ with
    | none =>
      have hne : (monMul m₁ y.1 == m) = false := by
        apply beq_false_of_ne
        intro heq
        have := (monSub_eq_some_iff m m₁ y.1).mpr heq
        rw [hsub] at this
        simp at this
      simp [hne]
    | some m₂ =>
      dsimp only
      rw [rawCoeff_cons]
      have hiff : (monMul m₁ y.1 == m) = (y.1 == m₂) := by
        cases h1 : (monMul m₁ y.1 == m) with
        | true =>
          have heq : monMul m₁ y.1 = m := beq_iff_eq.mp h1
          have h2 : monSub m m₁ = some y.1 := (monSub_eq_some_iff m m₁ y.1).mpr heq
          rw [hsub] at h2
          simp only [Option.some.injEq] at h2
          subst h2
          simp
        | false =>
          symm
          apply beq_false_of_ne
          intro heq
          have h2 : monMul m₁ m₂ = m := (monSub_eq_some_iff m m₁ m₂).mp hsub
          rw [heq, h2] at h1
          simp at h1
      rw [hiff]
      split
      · rw [Int.mul_add]
      · rfl

private def rawMul (p q : List (Monomial × Int)) : List (Monomial × Int) :=
  p.flatMap (fun x => rawMulTerm x.1 x.2 q)

private theorem rawCoeff_mul_nil_left (q : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (rawMul [] q) m = 0 := rfl

private theorem rawCoeff_mul_cons_left (x : Monomial × Int) (p q : List (Monomial × Int))
    (m : Monomial) :
    rawCoeff (rawMul (x :: p) q) m =
      rawCoeff (rawMulTerm x.1 x.2 q) m + rawCoeff (rawMul p q) m := by
  simp only [rawMul, List.flatMap_cons, rawCoeff_append]

private theorem rawCoeff_mul_comm (p q : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (rawMul p q) m = rawCoeff (rawMul q p) m := by
  induction p with
  | nil =>
    induction q with
    | nil => rfl
    | cons y t ihq =>
      rw [rawCoeff_mul_nil_left, rawCoeff_mul_cons_left, rawCoeff_mulTerm]
      cases monSub m y.1 <;> simp [rawCoeff_nil, ← ihq, rawCoeff_mul_nil_left]
  | cons x t ihp =>
    rw [rawCoeff_mul_cons_left, ihp]
    clear ihp
    induction q with
    | nil =>
      rw [rawCoeff_mulTerm]
      cases monSub m x.1 <;> simp [rawCoeff_nil, rawCoeff_mul_nil_left]
    | cons y u ihq =>
      rw [rawCoeff_mul_cons_left, rawCoeff_mul_cons_left, ← ihq]
      simp only [rawMulTerm, List.map_cons, rawCoeff_cons]
      have hcomm : (monMul x.1 y.1 == m) = (monMul y.1 x.1 == m) := by
        rw [monMul_comm]
      rw [hcomm]
      split
      · rw [Int.mul_comm x.2 y.2]; omega
      · omega

private theorem rawCoeff_mul_respects_right (p : List (Monomial × Int))
    {q₁ q₂ : List (Monomial × Int)} (hq : infPolyRel q₁ q₂) (m : Monomial) :
    rawCoeff (rawMul p q₁) m = rawCoeff (rawMul p q₂) m := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    rw [rawCoeff_mul_cons_left, rawCoeff_mul_cons_left, ih,
      rawCoeff_mulTerm, rawCoeff_mulTerm]
    cases monSub m x.1 with
    | none => rfl
    | some m₂ => dsimp only; rw [hq m₂]

private theorem rawCoeff_mul_respects {p₁ p₂ q₁ q₂ : List (Monomial × Int)}
    (hp : infPolyRel p₁ p₂) (hq : infPolyRel q₁ q₂) (m : Monomial) :
    rawCoeff (rawMul p₁ q₁) m = rawCoeff (rawMul p₂ q₂) m := by
  rw [rawCoeff_mul_respects_right p₁ hq m, rawCoeff_mul_comm p₁ q₂ m,
    rawCoeff_mul_respects_right q₂ hp m, rawCoeff_mul_comm q₂ p₂ m]

private theorem rawCoeff_mul_append_left (p₁ p₂ q : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (rawMul (p₁ ++ p₂) q) m = rawCoeff (rawMul p₁ q) m + rawCoeff (rawMul p₂ q) m := by
  simp only [rawMul, List.flatMap_append, rawCoeff_append]

private theorem rawCoeff_mulTerm_append (m₁ : Monomial) (c₁ : Int)
    (q₁ q₂ : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (rawMulTerm m₁ c₁ (q₁ ++ q₂)) m =
      rawCoeff (rawMulTerm m₁ c₁ q₁) m + rawCoeff (rawMulTerm m₁ c₁ q₂) m := by
  simp only [rawMulTerm, List.map_append, rawCoeff_append]

private theorem rawCoeff_mulTerm_mulTerm (m₁ m₂ : Monomial) (c₁ c₂ : Int)
    (r : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (rawMulTerm (monMul m₁ m₂) (c₁ * c₂) r) m =
      rawCoeff (rawMulTerm m₁ c₁ (rawMulTerm m₂ c₂ r)) m := by
  induction r with
  | nil => rfl
  | cons z v ih =>
    change rawCoeff ((monMul (monMul m₁ m₂) z.1, c₁ * c₂ * z.2) :: rawMulTerm (monMul m₁ m₂) (c₁ * c₂) v) m =
      rawCoeff ((monMul m₁ (monMul m₂ z.1), c₁ * (c₂ * z.2)) :: rawMulTerm m₁ c₁ (rawMulTerm m₂ c₂ v)) m
    rw [rawCoeff_cons, rawCoeff_cons, monMul_assoc, Int.mul_assoc, ih]

private theorem rawCoeff_mul_assoc (p q r : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (rawMul (rawMul p q) r) m = rawCoeff (rawMul p (rawMul q r)) m := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    rw [rawCoeff_mul_cons_left]
    have hflat : rawMul (rawMul (x :: t) q) r =
        rawMul (rawMulTerm x.1 x.2 q) r ++ rawMul (rawMul t q) r := by
      simp only [rawMul, List.flatMap_cons, List.flatMap_append]
    rw [hflat, rawCoeff_append, ih]
    congr 1
    clear ih hflat t
    induction q with
    | nil => rfl
    | cons y u ihq =>
      change rawCoeff (rawMul ((monMul x.1 y.1, x.2 * y.2) :: rawMulTerm x.1 x.2 u) r) m =
        rawCoeff (rawMulTerm x.1 x.2 (rawMulTerm y.1 y.2 r ++ rawMul u r)) m
      rw [rawCoeff_mul_cons_left, rawCoeff_mulTerm_append, ihq, rawCoeff_mulTerm_mulTerm]

private def infPolyAdd (a b : InfPoly) : InfPoly :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk infPolyRel (p ++ q))
      (fun _ _ hq => Quot.sound (fun m => by rw [rawCoeff_append, rawCoeff_append, hq m])) b)
    (fun _ _ hp => by
      induction b using Quot.ind with
      | _ q => exact Quot.sound (fun m => by rw [rawCoeff_append, rawCoeff_append, hp m])) a

private def infPolyNeg : InfPoly → InfPoly :=
  Quot.lift (fun p => Quot.mk infPolyRel (rawNeg p))
    (fun _ _ hp => Quot.sound (fun m => by rw [rawCoeff_neg, rawCoeff_neg, hp m]))

private def infPolyMul (a b : InfPoly) : InfPoly :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk infPolyRel (rawMul p q))
      (fun _ _ hq => Quot.sound (fun m => rawCoeff_mul_respects (fun _ => rfl) hq m)) b)
    (fun _ _ hp => by
      induction b using Quot.ind with
      | _ q => exact Quot.sound (fun m => rawCoeff_mul_respects hp (fun _ => rfl) m)) a

private def infPolyRing : CommRingOn InfPoly where
  zero := Quot.mk infPolyRel []
  one := Quot.mk infPolyRel [(monOne, 1)]
  add := infPolyAdd
  mul := infPolyMul
  neg := infPolyNeg
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact Quot.sound (fun m => by simp only [rawCoeff_append]; omega)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    exact Quot.sound (fun m => by simp only [rawCoeff_append]; omega)
  zero_add := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun m => by rfl)
  add_neg_cancel := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun m => by rw [rawCoeff_append, rawCoeff_neg, rawCoeff_nil]; omega)
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact Quot.sound (fun m => rawCoeff_mul_assoc p q r m)
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    exact Quot.sound (fun m => rawCoeff_mul_comm p q m)
  one_mul := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound (fun m => by
      rw [rawCoeff_mul_cons_left, rawCoeff_mul_nil_left, Int.add_zero, rawCoeff_mulTerm]
      have hsub : monSub m monOne = some m :=
        (monSub_eq_some_iff m monOne m).mpr (monMul_one_left m)
      rw [hsub]
      exact Int.one_mul _)
  left_distrib := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact Quot.sound (fun m => by
      rw [rawCoeff_mul_comm p (q ++ r) m, rawCoeff_mul_append_left,
        rawCoeff_mul_comm q p m, rawCoeff_mul_comm r p m, rawCoeff_append])

private def mergeTerm (m : Monomial) (c : Int) : List (Monomial × Int) → List (Monomial × Int)
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: t =>
    if m == m' then
      if c + c' == 0 then t else (m', c + c') :: t
    else (m', c') :: mergeTerm m c t

private theorem rawCoeff_mergeTerm (m : Monomial) (c : Int) (p : List (Monomial × Int))
    (k : Monomial) :
    rawCoeff (mergeTerm m c p) k = (if m == k then c else 0) + rawCoeff p k := by
  induction p with
  | nil =>
    unfold mergeTerm
    by_cases hc : c = 0
    · subst hc; simp [rawCoeff]
    · have hcf : (c == 0) = false := beq_false_of_ne hc
      rw [hcf]
      simp only [Bool.false_eq_true, ↓reduceIte, rawCoeff_cons, rawCoeff_nil]
      split <;> simp
  | cons x t ih =>
    rcases x with ⟨m', c'⟩
    unfold mergeTerm
    by_cases hmm : m = m'
    · subst hmm
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hsum : c + c' = 0
      · simp only [hsum, beq_self_eq_true, ↓reduceIte, rawCoeff_cons]
        split <;> omega
      · have hsf : (c + c' == 0) = false := beq_false_of_ne hsum
        rw [hsf]
        simp only [Bool.false_eq_true, ↓reduceIte, rawCoeff_cons]
        split <;> omega
    · have hmf : (m == m') = false := beq_false_of_ne hmm
      rw [hmf]
      simp only [Bool.false_eq_true, ↓reduceIte, rawCoeff_cons, ih]
      split <;> omega

private def canonPoly (p : List (Monomial × Int)) : List (Monomial × Int) :=
  p.foldr (fun x acc => mergeTerm x.1 x.2 acc) []

private theorem canonPoly_rel (p : List (Monomial × Int)) : infPolyRel (canonPoly p) p := by
  intro k
  induction p with
  | nil => rfl
  | cons x t ih =>
    simp only [canonPoly, List.foldr_cons] at ih ⊢
    rw [rawCoeff_mergeTerm, ih, rawCoeff_cons]
    split <;> omega

private theorem mergeTerm_mem_mon {m : Monomial} {c : Int} {p : List (Monomial × Int)}
    {x : Monomial × Int} (hx : x ∈ mergeTerm m c p) :
    x.1 = m ∨ ∃ y ∈ p, y.1 = x.1 := by
  induction p with
  | nil =>
    unfold mergeTerm at hx
    split at hx
    · simp at hx
    · simp at hx; subst hx; exact Or.inl rfl
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    unfold mergeTerm at hx
    split at hx
    · rename_i hmm
      split at hx
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact Or.inl (beq_iff_eq.mp hmm).symm
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ htl, rfl⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact Or.inr ⟨(m', c'), by simp, rfl⟩
      · rcases ih htl with h1 | ⟨y, hy, hy1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy1⟩

private theorem mergeTerm_inv (m : Monomial) (c : Int) (p : List (Monomial × Int))
    (hnd : (p.map Prod.fst).Nodup) (hnz : ∀ x ∈ p, x.2 ≠ 0) :
    ((mergeTerm m c p).map Prod.fst).Nodup ∧ ∀ x ∈ mergeTerm m c p, x.2 ≠ 0 := by
  induction p with
  | nil =>
    unfold mergeTerm
    by_cases hc : c = 0
    · subst hc; simp
    · have hcf : (c == 0) = false := beq_false_of_ne hc
      rw [hcf]
      simp [hc]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have htl_nz : ∀ x ∈ tl, x.2 ≠ 0 := fun x hx => hnz x (List.mem_cons_of_mem _ hx)
    unfold mergeTerm
    by_cases hmm : m = m'
    · subst hmm
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hsum : c + c' = 0
      · simp only [hsum, beq_self_eq_true, ↓reduceIte]
        exact ⟨hnd.2, htl_nz⟩
      · have hsf : (c + c' == 0) = false := beq_false_of_ne hsum
        rw [hsf]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨⟨hnd.1, hnd.2⟩, fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hsum
        · exact htl_nz x hx'
    · have hmf : (m == m') = false := beq_false_of_ne hmm
      rw [hmf]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      obtain ⟨ih_nd, ih_nz⟩ := ih hnd.2 htl_nz
      refine ⟨⟨?_, ih_nd⟩, fun x hx => ?_⟩
      · intro hmem
        simp only [List.mem_map] at hmem
        obtain ⟨y, hy, hym⟩ := hmem
        rcases mergeTerm_mem_mon hy with heq | ⟨z, hz, hz1⟩
        · exact hmm (heq.symm.trans hym)
        · exact hnd.1 (List.mem_map.mpr ⟨z, hz, hz1.trans hym⟩)
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hnz (m', c') (by simp)
        · exact ih_nz x hx'

private theorem canonPoly_inv (p : List (Monomial × Int)) :
    ((canonPoly p).map Prod.fst).Nodup ∧ ∀ x ∈ canonPoly p, x.2 ≠ 0 := by
  induction p with
  | nil => simp [canonPoly]
  | cons x t ih =>
    exact mergeTerm_inv x.1 x.2 (canonPoly t) ih.1 ih.2

private theorem rawCoeff_of_nodup {p : List (Monomial × Int)}
    (hnd : (p.map Prod.fst).Nodup) {m : Monomial} {c : Int} (hmem : (m, c) ∈ p) :
    rawCoeff p m = c := by
  induction p with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · rw [rawCoeff_cons, beq_self_eq_true, if_pos rfl]
      have h0 : rawCoeff tl m = 0 := by
        have hnot : ∀ y ∈ tl, y.1 ≠ m := fun y hy heq =>
          hnd.1 (List.mem_map.mpr ⟨y, hy, heq⟩)
        clear ih hnd
        induction tl with
        | nil => rfl
        | cons z zs ihz =>
          rw [rawCoeff_cons, beq_false_of_ne (hnot z (by simp)), if_neg (by decide)]
          exact ihz (fun y hy => hnot y (List.mem_cons_of_mem z hy))
      omega
    · rw [rawCoeff_cons]
      have hne : hd.1 ≠ m := by
        intro heq
        exact hnd.1 (List.mem_map.mpr ⟨(m, c), htl, heq.symm⟩)
      rw [beq_false_of_ne hne, if_neg (by decide)]
      exact ih hnd.2 htl

private theorem rawCoeff_nonzero_mem_canon {p : List (Monomial × Int)} {m : Monomial}
    (hm : rawCoeff p m ≠ 0) : ∃ c : Int, (m, c) ∈ canonPoly p ∧ c = rawCoeff p m := by
  have hrel := canonPoly_rel p m
  rw [← hrel] at hm ⊢
  have haux : ∀ (l : List (Monomial × Int)), (l.map Prod.fst).Nodup →
      rawCoeff l m ≠ 0 → ∃ c : Int, (m, c) ∈ l ∧ c = rawCoeff l m := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons hd tl ih =>
      intro hnd hne
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hhd : hd.1 = m
      · refine ⟨hd.2, ?_, ?_⟩
        · rcases hd with ⟨m', c'⟩; dsimp at hhd; subst hhd; simp
        · rcases hd with ⟨m', c'⟩; dsimp at hhd; subst hhd
          exact (rawCoeff_of_nodup (by simp [List.nodup_cons, hnd.1, hnd.2]) (by simp)).symm
      · rw [rawCoeff_cons, beq_false_of_ne hhd, if_neg (by decide)] at hne ⊢
        obtain ⟨c, hc, hceq⟩ := ih hnd.2 hne
        exact ⟨c, List.mem_cons_of_mem hd hc, hceq⟩
  exact haux (canonPoly p) (canonPoly_inv p).1 hm

private theorem rawCoeff_mul_nonzero_decomp {p q : List (Monomial × Int)} {m : Monomial}
    (h : rawCoeff (rawMul p q) m ≠ 0) :
    ∃ m₁ m₂ : Monomial, rawCoeff p m₁ ≠ 0 ∧ rawCoeff q m₂ ≠ 0 ∧ monMul m₁ m₂ = m := by
  have hrel : rawCoeff (rawMul (canonPoly p) q) m = rawCoeff (rawMul p q) m :=
    rawCoeff_mul_respects (canonPoly_rel p) (fun _ => rfl) m
  rw [← hrel] at h
  have hfind : ∀ (l : List (Monomial × Int)),
      rawCoeff (rawMul l q) m ≠ 0 →
      ∃ x ∈ l, rawCoeff (rawMulTerm x.1 x.2 q) m ≠ 0 := by
    intro l
    induction l with
    | nil => intro hn; exact absurd rfl hn
    | cons x t ih =>
      intro hn
      rw [rawCoeff_mul_cons_left] at hn
      by_cases hx : rawCoeff (rawMulTerm x.1 x.2 q) m = 0
      · rw [hx, Int.zero_add] at hn
        obtain ⟨y, hy, hyn⟩ := ih hn
        exact ⟨y, List.mem_cons_of_mem x hy, hyn⟩
      · exact ⟨x, by simp, hx⟩
  obtain ⟨x, hxmem, hxne⟩ := hfind (canonPoly p) h
  rw [rawCoeff_mulTerm] at hxne
  cases hsub : monSub m x.1 with
  | none => rw [hsub] at hxne; exact absurd rfl hxne
  | some m₂ =>
    rw [hsub] at hxne
    dsimp only at hxne
    have hm₂ : monMul x.1 m₂ = m := (monSub_eq_some_iff m x.1 m₂).mp hsub
    have hq₂ : rawCoeff q m₂ ≠ 0 := by
      intro hz; rw [hz, Int.mul_zero] at hxne; exact hxne rfl
    have hp₁ : rawCoeff p x.1 ≠ 0 := by
      rw [← canonPoly_rel p x.1]
      have heq := rawCoeff_of_nodup (canonPoly_inv p).1 hxmem
      rw [heq]
      exact (canonPoly_inv p).2 x hxmem
    exact ⟨x.1, m₂, hp₁, hq₂, hm₂⟩

private def infPolyTop : TopologicalRingOn infPolyRing where
  IsNbhdZero := fun U => ∃ n : Nat, ∀ p, infPolyDegGe n p → U p
  nbhd_univ := ⟨0, fun _ _ => trivial⟩
  nbhd_zero := fun _ ⟨n, hn⟩ => hn _ (fun _ hm => absurd rfl hm)
  nbhd_upward := fun _ _ ⟨n, hn⟩ hsub => ⟨n, fun p hp => hsub p (hn p hp)⟩
  nbhd_inter := fun _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ =>
    ⟨Nat.max n₁ n₂, fun p hp => by
      induction p using Quot.ind with | _ l =>
      exact ⟨h₁ _ (fun m hm => Nat.le_trans (Nat.le_max_left n₁ n₂) (hp m hm)),
             h₂ _ (fun m hm => Nat.le_trans (Nat.le_max_right n₁ n₂) (hp m hm))⟩⟩
  nbhd_add := fun _ ⟨n, hn⟩ =>
    ⟨infPolyDegGe n, ⟨n, fun _ h => h⟩, fun x y hx hy => by
      apply hn
      induction x using Quot.ind with | _ p =>
      induction y using Quot.ind with | _ q =>
      intro m hm
      rw [rawCoeff_append] at hm
      by_cases hp : rawCoeff p m = 0
      · rw [hp, Int.zero_add] at hm; exact hy m hm
      · exact hx m hp⟩
  nbhd_neg := fun _ ⟨n, hn⟩ =>
    ⟨infPolyDegGe n, ⟨n, fun _ h => h⟩, fun x hx => by
      apply hn
      induction x using Quot.ind with | _ p =>
      intro m hm
      rw [rawCoeff_neg] at hm
      exact hx m (fun h0 => hm (by rw [h0]; rfl))⟩
  nbhd_mul := fun _ ⟨n, hn⟩ =>
    ⟨infPolyDegGe n, ⟨n, fun _ h => h⟩, fun x y hx _ => by
      apply hn
      induction x using Quot.ind with | _ p =>
      induction y using Quot.ind with | _ q =>
      intro m hm
      obtain ⟨m₁, m₂, hp₁, _, hmul⟩ := rawCoeff_mul_nonzero_decomp hm
      rw [← hmul, length_monMul]
      exact Nat.le_trans (hx m₁ hp₁) (Nat.le_add_right _ _)⟩
  nbhd_smul := fun a _ ⟨n, hn⟩ =>
    ⟨infPolyDegGe n, ⟨n, fun _ h => h⟩, fun x hx => by
      apply hn
      induction a using Quot.ind with | _ p =>
      induction x using Quot.ind with | _ q =>
      intro m hm
      obtain ⟨m₁, m₂, _, hq₂, hmul⟩ := rawCoeff_mul_nonzero_decomp hm
      rw [← hmul, length_monMul]
      exact Nat.le_trans (hx m₂ hq₂) (Nat.le_add_left _ _)⟩

/-! ### 3.4 Non-Finite-Generation of `I_∞` via Single-Variable Evaluation Homomorphism -/

private def evalMonAt (k : Nat) (m : Monomial) : Int :=
  if m.val.all (· == k) then 1 else 0

private theorem evalMonAt_mul (k : Nat) (m₁ m₂ : Monomial) :
    evalMonAt k (monMul m₁ m₂) = evalMonAt k m₁ * evalMonAt k m₂ := by
  have hall : ∀ (l : List Nat), l.all (· == k) = true ↔ ∀ x ∈ l, x = k := by
    intro l
    simp only [List.all_eq_true, beq_iff_eq]
  have hmem : ∀ x, x ∈ (monMul m₁ m₂).val ↔ x ∈ m₁.val ∨ x ∈ m₂.val := by
    intro x
    rw [← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff]
    simp only [monMul, count_monMulRaw]
    omega
  unfold evalMonAt
  cases h1 : m₁.val.all (· == k) <;> cases h2 : m₂.val.all (· == k)
  · have h12 : (monMul m₁ m₂).val.all (· == k) = false := by
      cases h : (monMul m₁ m₂).val.all (· == k) with
      | false => rfl
      | true =>
        have ha := (hall _).mp h
        have h1t : m₁.val.all (· == k) = true :=
          (hall _).mpr (fun x hx => ha x ((hmem x).mpr (Or.inl hx)))
        rw [h1] at h1t; cases h1t
    rw [h12]; rfl
  · have h12 : (monMul m₁ m₂).val.all (· == k) = false := by
      cases h : (monMul m₁ m₂).val.all (· == k) with
      | false => rfl
      | true =>
        have ha := (hall _).mp h
        have h1t : m₁.val.all (· == k) = true :=
          (hall _).mpr (fun x hx => ha x ((hmem x).mpr (Or.inl hx)))
        rw [h1] at h1t; cases h1t
    rw [h12]; rfl
  · have h12 : (monMul m₁ m₂).val.all (· == k) = false := by
      cases h : (monMul m₁ m₂).val.all (· == k) with
      | false => rfl
      | true =>
        have ha := (hall _).mp h
        have h2t : m₂.val.all (· == k) = true :=
          (hall _).mpr (fun x hx => ha x ((hmem x).mpr (Or.inr hx)))
        rw [h2] at h2t; cases h2t
    rw [h12]; rfl
  · have h12 : (monMul m₁ m₂).val.all (· == k) = true := by
      apply (hall _).mpr
      intro x hx
      rcases (hmem x).mp hx with hx1 | hx2
      · exact (hall _).mp h1 x hx1
      · exact (hall _).mp h2 x hx2
    rw [h12]; rfl

private def rawEvalAt (k : Nat) (p : List (Monomial × Int)) : Int :=
  p.foldr (fun x acc => x.2 * evalMonAt k x.1 + acc) 0

private theorem rawEvalAt_append (k : Nat) (p q : List (Monomial × Int)) :
    rawEvalAt k (p ++ q) = rawEvalAt k p + rawEvalAt k q := by
  induction p with
  | nil => simp [rawEvalAt]
  | cons x t ih => simp only [List.cons_append, rawEvalAt, List.foldr_cons] at ih ⊢; omega

private theorem rawEvalAt_neg (k : Nat) (p : List (Monomial × Int)) :
    rawEvalAt k (rawNeg p) = -rawEvalAt k p := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    simp only [rawNeg, List.map_cons, rawEvalAt, List.foldr_cons] at ih ⊢
    rw [Int.neg_mul]; omega

private theorem rawEvalAt_mulTerm (k : Nat) (m₁ : Monomial) (c₁ : Int)
    (q : List (Monomial × Int)) :
    rawEvalAt k (rawMulTerm m₁ c₁ q) = c₁ * evalMonAt k m₁ * rawEvalAt k q := by
  induction q with
  | nil => simp [rawMulTerm, rawEvalAt]
  | cons y t ih =>
    simp only [rawMulTerm, List.map_cons, rawEvalAt, List.foldr_cons] at ih ⊢
    rw [ih, evalMonAt_mul, Int.mul_add]
    have h : c₁ * y.2 * (evalMonAt k m₁ * evalMonAt k y.1) =
        c₁ * evalMonAt k m₁ * (y.2 * evalMonAt k y.1) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm y.2 (evalMonAt k m₁)]
    rw [h]

private theorem rawEvalAt_mul (k : Nat) (p q : List (Monomial × Int)) :
    rawEvalAt k (rawMul p q) = rawEvalAt k p * rawEvalAt k q := by
  induction p with
  | nil => simp [rawMul, rawEvalAt]
  | cons x t ih =>
    simp only [rawMul, List.flatMap_cons] at ih ⊢
    rw [rawEvalAt_append, rawEvalAt_mulTerm, ih]
    change x.2 * evalMonAt k x.1 * rawEvalAt k q + rawEvalAt k t * rawEvalAt k q =
      (x.2 * evalMonAt k x.1 + rawEvalAt k t) * rawEvalAt k q
    rw [Int.add_mul]

private theorem rawEvalAt_mergeTerm (k : Nat) (m : Monomial) (c : Int)
    (p : List (Monomial × Int)) :
    rawEvalAt k (mergeTerm m c p) = c * evalMonAt k m + rawEvalAt k p := by
  induction p with
  | nil =>
    unfold mergeTerm
    by_cases hc : c = 0
    · subst hc; simp [rawEvalAt]
    · rw [beq_false_of_ne hc]; simp [rawEvalAt]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    unfold mergeTerm
    by_cases hmm : m = m'
    · subst hmm
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hsum : c + c' = 0
      · simp only [hsum, beq_self_eq_true, ↓reduceIte, rawEvalAt, List.foldr_cons]
        have : c * evalMonAt k m + c' * evalMonAt k m = 0 := by
          rw [← Int.add_mul, hsum, Int.zero_mul]
        omega
      · rw [beq_false_of_ne hsum]
        simp only [Bool.false_eq_true, ↓reduceIte, rawEvalAt, List.foldr_cons, Int.add_mul]
        omega
    · rw [beq_false_of_ne hmm]
      simp only [Bool.false_eq_true, ↓reduceIte, rawEvalAt, List.foldr_cons] at ih ⊢
      rw [ih]; omega

private theorem rawEvalAt_canon (k : Nat) (p : List (Monomial × Int)) :
    rawEvalAt k (canonPoly p) = rawEvalAt k p := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    change rawEvalAt k (mergeTerm x.1 x.2 (canonPoly t)) = x.2 * evalMonAt k x.1 + rawEvalAt k t
    rw [rawEvalAt_mergeTerm, ih]

private theorem rawEvalAt_respects (k : Nat) {p q : List (Monomial × Int)}
    (h : infPolyRel p q) : rawEvalAt k p = rawEvalAt k q := by
  have hsum_eq : ∀ (l₁ l₂ : List (Monomial × Int)),
      (l₁.map Prod.fst).Nodup → (∀ x ∈ l₁, x.2 ≠ 0) →
      (l₂.map Prod.fst).Nodup → (∀ x ∈ l₂, x.2 ≠ 0) →
      infPolyRel l₁ l₂ → rawEvalAt k l₁ = rawEvalAt k l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hnd₂ hnz₂ hrel
      cases l₂ with
      | nil => rfl
      | cons y ys =>
        exfalso
        have h0 : rawCoeff (y :: ys) y.1 = 0 := (hrel y.1).symm
        have hy : rawCoeff (y :: ys) y.1 = y.2 := rawCoeff_of_nodup hnd₂ (by simp)
        exact hnz₂ y (by simp) (hy.symm.trans h0)
    | cons x xs ih =>
      intro l₂ hnd₁ hnz₁ hnd₂ hnz₂ hrel
      simp only [List.map_cons, List.nodup_cons] at hnd₁
      have hx_in : x ∈ l₂ := by
        have hfind : ∀ (ys : List (Monomial × Int)), (ys.map Prod.fst).Nodup →
            rawCoeff ys x.1 = x.2 → x.2 ≠ 0 → x ∈ ys := by
          intro ys
          induction ys with
          | nil => intro _ hc hne; exact absurd hc.symm hne
          | cons y yt ihy =>
            intro hndy hc hne
            simp only [List.map_cons, List.nodup_cons] at hndy
            by_cases hyx : y.1 = x.1
            · have hyc : rawCoeff (y :: yt) y.1 = y.2 :=
                rawCoeff_of_nodup (by simp [List.nodup_cons, hndy.1, hndy.2]) (by simp)
              rw [← hyx, hyc] at hc
              rcases x with ⟨xm, xc⟩; rcases y with ⟨ym, yc⟩
              dsimp at hyx hc; subst hyx; subst hc; simp
            · rw [rawCoeff_cons, beq_false_of_ne hyx, if_neg (by decide)] at hc
              exact List.mem_cons_of_mem y (ihy hndy.2 hc hne)
        have hxc : rawCoeff l₂ x.1 = x.2 := by
          have hnd_full : ((x :: xs).map Prod.fst).Nodup := by
            simp only [List.map_cons, List.nodup_cons]; exact hnd₁
          have hmem_x : (x.1, x.2) ∈ x :: xs := List.mem_cons_self
          rw [← hrel x.1, rawCoeff_of_nodup hnd_full hmem_x]
        exact hfind l₂ hnd₂ hxc (hnz₁ x (by simp))
      let l₂' := l₂.filter (fun y => !(y.1 == x.1))
      have hsplit : rawEvalAt k l₂ = x.2 * evalMonAt k x.1 + rawEvalAt k l₂' := by
        have hs : ∀ (ys : List (Monomial × Int)), (ys.map Prod.fst).Nodup → x ∈ ys →
            rawEvalAt k ys = x.2 * evalMonAt k x.1 +
              rawEvalAt k (ys.filter (fun y => !(y.1 == x.1))) := by
          intro ys
          induction ys with
          | nil => intro _ hm; simp at hm
          | cons y yt ihy =>
            intro hndy hm
            simp only [List.map_cons, List.nodup_cons] at hndy
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hyt
            · have hfilt : yt.filter (fun z => !(z.1 == x.1)) = yt := by
                apply List.filter_eq_self.mpr
                intro z hz
                have hne : z.1 ≠ x.1 := fun heq => hndy.1 (List.mem_map.mpr ⟨z, hz, heq⟩)
                simp [beq_false_of_ne hne]
              simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hfilt]
              rfl
            · have hne : y.1 ≠ x.1 := fun heq =>
                hndy.1 (List.mem_map.mpr ⟨x, hyt, heq.symm⟩)
              have ih' := ihy hndy.2 hyt
              simp only [List.filter_cons, beq_false_of_ne hne, Bool.not_false, ↓reduceIte]
              change y.2 * evalMonAt k y.1 + rawEvalAt k yt =
                x.2 * evalMonAt k x.1 + (y.2 * evalMonAt k y.1 + rawEvalAt k (yt.filter (fun y => !(y.1 == x.1))))
              rw [ih']
              omega
        exact hs l₂ hnd₂ hx_in
      rw [hsplit]
      change x.2 * evalMonAt k x.1 + rawEvalAt k xs = x.2 * evalMonAt k x.1 + rawEvalAt k l₂'
      congr 1
      apply ih l₂' hnd₁.2 (fun y hy => hnz₁ y (List.mem_cons_of_mem x hy))
      · have hndf : ∀ (ys : List (Monomial × Int)), (ys.map Prod.fst).Nodup →
            ((ys.filter (fun y => !(y.1 == x.1))).map Prod.fst).Nodup := by
          intro ys
          induction ys with
          | nil => intro _; simp
          | cons y yt ihy =>
            intro hndy
            simp only [List.map_cons, List.nodup_cons] at hndy
            simp only [List.filter_cons]
            split
            · simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => hndy.1 ?_, ihy hndy.2⟩
              simp only [List.mem_map, List.mem_filter] at hm ⊢
              obtain ⟨z, ⟨hz, _⟩, hzm⟩ := hm
              exact ⟨z, hz, hzm⟩
            · exact ihy hndy.2
        exact hndf l₂ hnd₂
      · intro y hy
        simp only [l₂', List.mem_filter] at hy
        exact hnz₂ y hy.1
      · intro m
        by_cases hmx : m = x.1
        · subst hmx
          have h1 : rawCoeff xs x.1 = 0 := by
            have haux : ∀ (l : List (Monomial × Int)), (∀ y ∈ l, y.1 ≠ x.1) → rawCoeff l x.1 = 0 := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons z zs ihz =>
                intro hnot
                rw [rawCoeff_cons, beq_false_of_ne (hnot z (by simp)), if_neg (by decide)]
                exact ihz (fun y hy => hnot y (List.mem_cons_of_mem z hy))
            exact haux xs (fun y hy heq => hnd₁.1 (List.mem_map.mpr ⟨y, hy, heq⟩))
          have h2 : rawCoeff l₂' x.1 = 0 := by
            have hf : ∀ (ys : List (Monomial × Int)),
                rawCoeff (ys.filter (fun y => !(y.1 == x.1))) x.1 = 0 := by
              intro ys
              induction ys with
              | nil => rfl
              | cons y yt ihy =>
                simp only [List.filter_cons]
                cases hyx : (y.1 == x.1) with
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ihy
                | false =>
                  simp only [Bool.not_false, ↓reduceIte, rawCoeff_cons, hyx, Bool.false_eq_true]
                  exact ihy
            exact hf l₂
          rw [h1, h2]
        · have h1 := hrel m
          rw [rawCoeff_cons, beq_false_of_ne (Ne.symm hmx), if_neg (by decide)] at h1
          rw [h1]
          have hf : ∀ (ys : List (Monomial × Int)),
              rawCoeff ys m = rawCoeff (ys.filter (fun y => !(y.1 == x.1))) m := by
            intro ys
            induction ys with
            | nil => rfl
            | cons y yt ihy =>
              simp only [List.filter_cons]
              cases hyx : (y.1 == x.1) with
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hyxm : y.1 = x.1 := beq_iff_eq.mp hyx
                rw [rawCoeff_cons, hyxm, beq_false_of_ne (Ne.symm hmx), if_neg (by decide), ihy]
              | false =>
                simp only [Bool.not_false, ↓reduceIte, rawCoeff_cons, ihy]
          exact hf l₂
  rw [← rawEvalAt_canon k p, ← rawEvalAt_canon k q]
  apply hsum_eq (canonPoly p) (canonPoly q) (canonPoly_inv p).1 (canonPoly_inv p).2
    (canonPoly_inv q).1 (canonPoly_inv q).2
  intro m
  rw [canonPoly_rel p m, h m, canonPoly_rel q m]

private def evalAt (k : Nat) : InfPoly → Int :=
  Quot.lift (rawEvalAt k) (fun _ _ h => rawEvalAt_respects k h)

private theorem evalAt_zero (k : Nat) : evalAt k infPolyRing.zero = 0 := rfl
private theorem evalAt_add (k : Nat) (a b : InfPoly) :
    evalAt k (infPolyRing.add a b) = evalAt k a + evalAt k b := by
  induction a using Quot.ind with | _ p =>
  induction b using Quot.ind with | _ q =>
  exact rawEvalAt_append k p q
private theorem evalAt_neg (k : Nat) (a : InfPoly) :
    evalAt k (infPolyRing.neg a) = -evalAt k a := by
  induction a using Quot.ind with | _ p =>
  exact rawEvalAt_neg k p
private theorem evalAt_mul (k : Nat) (a b : InfPoly) :
    evalAt k (infPolyRing.mul a b) = evalAt k a * evalAt k b := by
  induction a using Quot.ind with | _ p =>
  induction b using Quot.ind with | _ q =>
  exact rawEvalAt_mul k p q

private theorem evalAt_var_self (k : Nat) : evalAt k (infPolyVar k) = 1 := by
  change 1 * evalMonAt k ⟨[k], rfl⟩ + 0 = 1
  simp [evalMonAt]

private def listMaxNat : List Nat → Nat
  | [] => 0
  | a :: t => Nat.max a (listMaxNat t)

private theorem le_listMaxNat {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ listMaxNat l
  | [], h => by simp at h
  | a :: t, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | ht
    · exact Nat.le_max_left x (listMaxNat t)
    · exact Nat.le_trans (le_listMaxNat ht) (Nat.le_max_right a (listMaxNat t))

private def rawMaxVar (p : List (Monomial × Int)) : Nat :=
  (canonPoly p).foldr (fun x acc => Nat.max (listMaxNat x.1.val) acc) 0

private theorem rawMaxVar_bound (p : List (Monomial × Int)) (m : Monomial)
    (hm : rawCoeff p m ≠ 0) (v : Nat) (hv : v ∈ m.val) : v ≤ rawMaxVar p := by
  obtain ⟨c, hc, _⟩ := rawCoeff_nonzero_mem_canon hm
  have haux : ∀ (l : List (Monomial × Int)), (m, c) ∈ l →
      listMaxNat m.val ≤ l.foldr (fun x acc => Nat.max (listMaxNat x.1.val) acc) 0 := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons hd tl ih =>
      intro h
      simp only [List.mem_cons] at h
      rcases h with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
  exact Nat.le_trans (le_listMaxNat hv) (haux (canonPoly p) hc)

private theorem evalAt_eq_zero_of_degGe_and_gt {p : List (Monomial × Int)} {k : Nat}
    (hdeg : ∀ m : Monomial, rawCoeff p m ≠ 0 → 1 ≤ m.val.length)
    (hgt : rawMaxVar p < k) : rawEvalAt k p = 0 := by
  rw [← rawEvalAt_canon k p]
  have haux : ∀ (l : List (Monomial × Int)),
      (∀ x ∈ l, 1 ≤ x.1.val.length ∧ ∀ v ∈ x.1.val, v < k) → rawEvalAt k l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x t ih =>
      change x.2 * evalMonAt k x.1 + rawEvalAt k t = 0
      rw [ih (fun y hy => hl y (List.mem_cons_of_mem x hy)), Int.add_zero]
      have hx := hl x (by simp)
      cases hval : x.1.val with
      | nil => have hlen := hx.1; rw [hval] at hlen; simp at hlen
      | cons v vs =>
        have hvk : v < k := hx.2 v (by rw [hval]; simp)
        have hall : x.1.val.all (· == k) = false := by
          rw [hval]
          simp [beq_false_of_ne (Nat.ne_of_lt hvk)]
        rw [evalMonAt, hall]; exact Int.mul_zero x.2
  apply haux (canonPoly p)
  intro x hx
  have hne : rawCoeff p x.1 ≠ 0 := by
    rw [← canonPoly_rel p x.1, rawCoeff_of_nodup (canonPoly_inv p).1 hx]
    exact (canonPoly_inv p).2 x hx
  exact ⟨hdeg x.1 hne, fun v hv => Nat.lt_of_le_of_lt (rawMaxVar_bound p x.1 hne v hv) hgt⟩

private theorem infPoly_not_fg (gens : List InfPoly)
    (hgens : ∀ g, g ∈ gens → infPolyDegGe 1 g) :
    ∃ k : Nat, ¬ GenIdeal infPolyRing (univSubring infPolyRing) gens (infPolyVar k) := by
  have hex : ∃ K : Nat, ∀ k, K ≤ k → ∀ g, g ∈ gens → evalAt k g = 0 := by
    induction gens with
    | nil => exact ⟨0, fun _ _ _ hg => by simp at hg⟩
    | cons g gs ih =>
      obtain ⟨K₁, hK₁⟩ := ih (fun g' hg' => hgens g' (List.mem_cons_of_mem g hg'))
      have hg_deg : infPolyDegGe 1 g := hgens g (by simp)
      induction g using Quot.ind with | _ p =>
      refine ⟨Nat.max K₁ (rawMaxVar p + 1), fun k hk g' hg' => ?_⟩
      have hp : ∀ m : Monomial, rawCoeff p m ≠ 0 → 1 ≤ m.val.length := hg_deg
      rcases List.mem_cons.mp hg' with rfl | hgs
      · have hk2 : rawMaxVar p + 1 ≤ k := Nat.le_trans (Nat.le_max_right K₁ _) hk
        exact evalAt_eq_zero_of_degGe_and_gt hp (by omega)
      · have hk1 : K₁ ≤ k := Nat.le_trans (Nat.le_max_left K₁ _) hk
        exact hK₁ k hk1 g' hgs
  obtain ⟨K, hK⟩ := hex
  refine ⟨K, fun hmem => ?_⟩
  have hzero : ∀ {x}, GenIdeal infPolyRing (univSubring infPolyRing) gens x → evalAt K x = 0 := by
    intro x hx
    induction hx with
    | zero => exact evalAt_zero K
    | term a g _ hg => rw [evalAt_mul, hK K (Nat.le_refl K) g hg, Int.mul_zero]
    | add _ _ ih1 ih2 => rw [evalAt_add, ih1, ih2]; rfl
    | neg _ ih => rw [evalAt_neg, ih]; rfl
  have h1 := hzero hmem
  rw [evalAt_var_self] at h1
  omega

/-! ### 3.5 Explicit Valuation `v_∞` on `ℤ[X₀, X₁, ...]` and Its Discontinuity -/

private def monWeight (m : Monomial) : Rat :=
  m.val.foldr (fun k acc => (1 : Rat) / ((k + 1 : Nat) : Rat) + acc) 0

private theorem monWeight_insertSorted (k : Nat) : ∀ (l : List Nat),
    (insertSorted k l).foldr (fun j acc => (1 : Rat) / ((j + 1 : Nat) : Rat) + acc) 0 =
      (1 : Rat) / ((k + 1 : Nat) : Rat) +
        l.foldr (fun j acc => (1 : Rat) / ((j + 1 : Nat) : Rat) + acc) 0
  | [] => rfl
  | a :: t => by
    unfold insertSorted
    split
    · rfl
    · simp only [List.foldr_cons, monWeight_insertSorted k t]
      rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm ((1 : Rat) / ((a + 1 : Nat) : Rat))]

private theorem monWeight_mul (m₁ m₂ : Monomial) :
    monWeight (monMul m₁ m₂) = monWeight m₁ + monWeight m₂ := by
  unfold monWeight
  change (monMulRaw m₁.val m₂.val).foldr _ 0 = _
  induction m₁.val with
  | nil => simp [monMulRaw, Rat.zero_add]
  | cons a t ih =>
    simp only [monMulRaw, List.foldr_cons] at ih ⊢
    rw [monWeight_insertSorted, ih, Rat.add_assoc]

private theorem monWeight_nonneg (m : Monomial) : (0 : Rat) ≤ monWeight m := by
  unfold monWeight
  induction m.val with
  | nil => exact rat_le_refl 0
  | cons k t ih =>
    simp only [List.foldr_cons]
    have hpos : (0 : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.one_mul, Rat.inv_pos]
      exact rat_natCast_pos k
    have hsum := rat_add_le_add (Rat.le_of_lt hpos) ih
    simpa [Rat.zero_add] using hsum

private def monExpLt (m₁ m₂ : Monomial) : Prop :=
  ∃ k : Nat, (∀ j, k < j → m₁.val.count j = m₂.val.count j) ∧
    m₁.val.count k < m₂.val.count k

private theorem monExpLt_irrefl (m : Monomial) : ¬ monExpLt m m := by
  rintro ⟨k, _, hlt⟩; omega

private theorem monExpLt_trans {a b c : Monomial}
    (hab : monExpLt a b) (hbc : monExpLt b c) : monExpLt a c := by
  obtain ⟨k₁, h₁eq, h₁lt⟩ := hab
  obtain ⟨k₂, h₂eq, h₂lt⟩ := hbc
  by_cases h : k₁ < k₂
  · refine ⟨k₂, fun j hj => (h₁eq j (Nat.lt_trans h hj)).trans (h₂eq j hj), ?_⟩
    rw [h₁eq k₂ h]; exact h₂lt
  · by_cases h' : k₂ < k₁
    · refine ⟨k₁, fun j hj => (h₁eq j hj).trans (h₂eq j (Nat.lt_trans h' hj)), ?_⟩
      rw [← h₂eq k₁ h']; exact h₁lt
    · have heq : k₁ = k₂ := by omega
      subst heq
      refine ⟨k₁, fun j hj => (h₁eq j hj).trans (h₂eq j hj), Nat.lt_trans h₁lt h₂lt⟩

private theorem monExpLt_mul_left (m a b : Monomial) (hab : monExpLt a b) :
    monExpLt (monMul m a) (monMul m b) := by
  obtain ⟨k, heq, hlt⟩ := hab
  refine ⟨k, fun j hj => ?_, ?_⟩
  · simp only [monMul, count_monMulRaw, heq j hj]
  · simp only [monMul, count_monMulRaw]; omega

private theorem monExpLt_trichotomy (a b : Monomial) :
    monExpLt a b ∨ a = b ∨ monExpLt b a := by
  let B := Nat.max (listMaxNat a.val) (listMaxNat b.val) + 1
  have hgt : ∀ j, B ≤ j → a.val.count j = b.val.count j := by
    intro j hj
    have ha : j ∉ a.val := fun hm => by
      have h1 : j ≤ Nat.max (listMaxNat a.val) (listMaxNat b.val) :=
        Nat.le_trans (le_listMaxNat hm) (Nat.le_max_left _ _)
      dsimp [B] at hj; omega
    have hb : j ∉ b.val := fun hm => by
      have h1 : j ≤ Nat.max (listMaxNat a.val) (listMaxNat b.val) :=
        Nat.le_trans (le_listMaxNat hm) (Nat.le_max_right _ _)
      dsimp [B] at hj; omega
    rw [List.count_eq_zero.mpr ha, List.count_eq_zero.mpr hb]
  have haux : ∀ n : Nat, (∀ j, n ≤ j → a.val.count j = b.val.count j) →
      monExpLt a b ∨ (∀ j, a.val.count j = b.val.count j) ∨ monExpLt b a := by
    intro n
    induction n with
    | zero => intro h; exact Or.inr (Or.inl (fun j => h j (Nat.zero_le j)))
    | succ k ih =>
      intro h
      by_cases hk : a.val.count k = b.val.count k
      · exact ih (fun j hj => by
          by_cases hjk : j = k
          · subst hjk; exact hk
          · exact h j (by omega))
      · by_cases hlt : a.val.count k < b.val.count k
        · exact Or.inl ⟨k, fun j hj => h j (by omega), hlt⟩
        · exact Or.inr (Or.inr ⟨k, fun j hj => (h j (by omega)).symm, by omega⟩)
  rcases haux B hgt with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (mon_eq_of_count h2))
  · exact Or.inr (Or.inr h3)

private def monOrderLt (a b : Monomial) : Prop :=
  monWeight a < monWeight b ∨ (monWeight a = monWeight b ∧ monExpLt a b)

private theorem monOrderLt_trans {a b c : Monomial}
    (hab : monOrderLt a b) (hbc : monOrderLt b c) : monOrderLt a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (rat_lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, monExpLt_trans h1' h2'⟩

private theorem monOrderLt_irrefl (a : Monomial) : ¬ monOrderLt a a := by
  rintro (h | ⟨_, h⟩)
  · exact ((Rat.lt_iff_le_and_ne).mp h).2 rfl
  · exact monExpLt_irrefl a h

private theorem monOrderLt_trichotomy (a b : Monomial) :
    monOrderLt a b ∨ a = b ∨ monOrderLt b a := by
  rcases @Rat.le_total (monWeight a) (monWeight b) with hle | hge
  · by_cases heq : monWeight a = monWeight b
    · rcases monExpLt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))
    · exact Or.inl (Or.inl (Rat.lt_of_le_of_ne hle heq))
  · by_cases heq : monWeight b = monWeight a
    · rcases monExpLt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨heq.symm, h1⟩)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr ⟨heq, h3⟩))
    · exact Or.inr (Or.inr (Or.inl (Rat.lt_of_le_of_ne hge heq)))

private theorem monOrderLt_mul_add {a₁ a₂ b₁ b₂ : Monomial}
    (h₁ : monOrderLt a₁ b₁ ∨ a₁ = b₁) (h₂ : monOrderLt a₂ b₂ ∨ a₂ = b₂)
    (hne : a₁ ≠ b₁ ∨ a₂ ≠ b₂) :
    monOrderLt (monMul a₁ a₂) (monMul b₁ b₂) := by
  have hle1 : monWeight a₁ ≤ monWeight b₁ := by
    rcases h₁ with (h | ⟨h, _⟩) | rfl
    · exact Rat.le_of_lt h
    · rw [h]; exact rat_le_refl _
    · exact rat_le_refl _
  have hle2 : monWeight a₂ ≤ monWeight b₂ := by
    rcases h₂ with (h | ⟨h, _⟩) | rfl
    · exact Rat.le_of_lt h
    · rw [h]; exact rat_le_refl _
    · exact rat_le_refl _
  rcases h₁ with (h1lt | ⟨h1eq, h1exp⟩) | rfl
  · exact Or.inl (by
      rw [monWeight_mul, monWeight_mul, Rat.add_comm (monWeight a₁), Rat.add_comm (monWeight b₁)]
      exact rat_add_lt_add_of_le_of_lt hle2 h1lt)
  · rcases h₂ with (h2lt | ⟨h2eq, h2exp⟩) | rfl
    · exact Or.inl (by
        rw [monWeight_mul, monWeight_mul]
        exact rat_add_lt_add_of_le_of_lt hle1 h2lt)
    · exact Or.inr ⟨by rw [monWeight_mul, monWeight_mul, h1eq, h2eq],
        monExpLt_trans (by rw [monMul_comm a₁, monMul_comm b₁]; exact monExpLt_mul_left a₂ a₁ b₁ h1exp)
          (monExpLt_mul_left b₁ a₂ b₂ h2exp)⟩
    · exact Or.inr ⟨by rw [monWeight_mul, monWeight_mul, h1eq],
        by rw [monMul_comm a₁, monMul_comm b₁]; exact monExpLt_mul_left a₂ a₁ b₁ h1exp⟩
  · rcases h₂ with (h2lt | ⟨h2eq, h2exp⟩) | rfl
    · exact Or.inl (by
        rw [monWeight_mul, monWeight_mul]
        exact rat_add_lt_add_of_le_of_lt hle1 h2lt)
    · exact Or.inr ⟨by rw [monWeight_mul, monWeight_mul, h2eq],
        monExpLt_mul_left a₁ a₂ b₂ h2exp⟩
    · rcases hne with h | h <;> exact absurd rfl h

private def minWeightList : List (Monomial × Int) → RatVal
  | [] => none
  | (m, _) :: t =>
    match minWeightList t with
    | none => some (monWeight m)
    | some w => if monWeight m ≤ w then some (monWeight m) else some w

private theorem minWeightList_none_iff (l : List (Monomial × Int)) :
    minWeightList l = none ↔ l = [] := by
  cases l with
  | nil => simp [minWeightList]
  | cons x t =>
    rcases x with ⟨m, c⟩
    simp only [minWeightList, List.cons_ne_nil, iff_false]
    cases minWeightList t with
    | none => simp
    | some w =>
      dsimp only
      split <;> simp

private theorem minWeightList_le_mem {l : List (Monomial × Int)} {w : Rat}
    (hw : minWeightList l = some w) :
    ∀ x ∈ l, w ≤ monWeight x.1 := by
  induction l generalizing w with
  | nil => simp [minWeightList] at hw
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [minWeightList] at hw
    cases htl : minWeightList tl with
    | none =>
      rw [htl] at hw
      simp only [Option.some.injEq] at hw
      subst hw
      have hnil := (minWeightList_none_iff tl).mp htl
      subst hnil
      intro x hx; simp at hx; subst hx; exact rat_le_refl _
    | some w' =>
      rw [htl] at hw
      dsimp only at hw
      by_cases hle : monWeight m ≤ w'
      · rw [if_pos hle] at hw
        simp only [Option.some.injEq] at hw
        subst hw
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact rat_le_refl _
        · exact Rat.le_trans hle (ih htl x hxt)
      · rw [if_neg hle] at hw
        simp only [Option.some.injEq] at hw
        subst hw
        have hle' : w' ≤ monWeight m := by
          rcases @Rat.le_total (monWeight m) w' with h | h
          · exact absurd h hle
          · exact h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact hle'
        · exact ih htl x hxt

private theorem minWeightList_mem_exists {l : List (Monomial × Int)} {w : Rat}
    (hw : minWeightList l = some w) :
    ∃ x ∈ l, monWeight x.1 = w := by
  induction l generalizing w with
  | nil => simp [minWeightList] at hw
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [minWeightList] at hw
    cases htl : minWeightList tl with
    | none =>
      rw [htl] at hw
      simp only [Option.some.injEq] at hw
      subst hw
      exact ⟨(m, c), by simp, rfl⟩
    | some w' =>
      rw [htl] at hw
      dsimp only at hw
      by_cases hle : monWeight m ≤ w'
      · rw [if_pos hle] at hw
        simp only [Option.some.injEq] at hw
        subst hw
        exact ⟨(m, c), by simp, rfl⟩
      · rw [if_neg hle] at hw
        simp only [Option.some.injEq] at hw
        subst hw
        obtain ⟨x, hx, hxw⟩ := ih htl
        exact ⟨x, List.mem_cons_of_mem _ hx, hxw⟩

private def rawInfPolyVal (p : List (Monomial × Int)) : RatVal :=
  minWeightList (canonPoly p)

private theorem rawInfPolyVal_respects {p q : List (Monomial × Int)}
    (h : infPolyRel p q) : rawInfPolyVal p = rawInfPolyVal q := by
  unfold rawInfPolyVal
  cases hp : minWeightList (canonPoly p) with
  | none =>
    cases hq : minWeightList (canonPoly q) with
    | none => rfl
    | some wq =>
      exfalso
      obtain ⟨x, hx, _⟩ := minWeightList_mem_exists hq
      have hne : rawCoeff q x.1 ≠ 0 := by
        rw [← canonPoly_rel q x.1, rawCoeff_of_nodup (canonPoly_inv q).1 hx]
        exact (canonPoly_inv q).2 x hx
      rw [← h x.1] at hne
      obtain ⟨c, hc, _⟩ := rawCoeff_nonzero_mem_canon hne
      have hnil := (minWeightList_none_iff (canonPoly p)).mp hp
      rw [hnil] at hc; simp at hc
  | some wp =>
    cases hq : minWeightList (canonPoly q) with
    | none =>
      exfalso
      obtain ⟨x, hx, _⟩ := minWeightList_mem_exists hp
      have hne : rawCoeff p x.1 ≠ 0 := by
        rw [← canonPoly_rel p x.1, rawCoeff_of_nodup (canonPoly_inv p).1 hx]
        exact (canonPoly_inv p).2 x hx
      rw [h x.1] at hne
      obtain ⟨c, hc, _⟩ := rawCoeff_nonzero_mem_canon hne
      have hnil := (minWeightList_none_iff (canonPoly q)).mp hq
      rw [hnil] at hc; simp at hc
    | some wq =>
      congr 1
      apply Rat.le_antisymm
      · obtain ⟨x, hx, hxw⟩ := minWeightList_mem_exists hq
        have hne : rawCoeff q x.1 ≠ 0 := by
          rw [← canonPoly_rel q x.1, rawCoeff_of_nodup (canonPoly_inv q).1 hx]
          exact (canonPoly_inv q).2 x hx
        rw [← h x.1] at hne
        obtain ⟨c, hc, _⟩ := rawCoeff_nonzero_mem_canon hne
        have := minWeightList_le_mem hp (x.1, c) hc
        rwa [hxw] at this
      · obtain ⟨x, hx, hxw⟩ := minWeightList_mem_exists hp
        have hne : rawCoeff p x.1 ≠ 0 := by
          rw [← canonPoly_rel p x.1, rawCoeff_of_nodup (canonPoly_inv p).1 hx]
          exact (canonPoly_inv p).2 x hx
        rw [h x.1] at hne
        obtain ⟨c, hc, _⟩ := rawCoeff_nonzero_mem_canon hne
        have := minWeightList_le_mem hq (x.1, c) hc
        rwa [hxw] at this

private theorem list_min_monOrder : ∀ (l : List (Monomial × Int)), l ≠ [] →
    ∃ x ∈ l, ∀ y ∈ l, monOrderLt x.1 y.1 ∨ x.1 = y.1
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, fun y hy => by simp at hy; subst hy; exact Or.inr rfl⟩
  | x :: y :: t, _ => by
    obtain ⟨z, hz, hzmin⟩ := list_min_monOrder (y :: t) (by simp)
    rcases monOrderLt_trichotomy x.1 z.1 with h1 | h2 | h3
    · refine ⟨x, by simp, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inr rfl
      · rcases hzmin u hu' with hzu | hzeq
        · exact Or.inl (monOrderLt_trans h1 hzu)
        · exact Or.inl (hzeq ▸ h1)
    · refine ⟨x, by simp, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inr rfl
      · rw [h2]; exact hzmin u hu'
    · refine ⟨z, List.mem_cons_of_mem x hz, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inl h3
      · exact hzmin u hu'

private theorem rawInfPolyVal_mul (p q : List (Monomial × Int)) :
    rawInfPolyVal (rawMul p q) = ratValMul (rawInfPolyVal p) (rawInfPolyVal q) := by
  unfold rawInfPolyVal
  cases hp : minWeightList (canonPoly p) with
  | none =>
    have hnil := (minWeightList_none_iff _).mp hp
    have hrel : infPolyRel (rawMul p q) [] := by
      intro m
      rw [← rawCoeff_mul_respects (canonPoly_rel p) (fun _ => rfl) m, hnil]
      rfl
    have hval := rawInfPolyVal_respects hrel
    unfold rawInfPolyVal at hval
    rw [hval]
    rfl
  | some wp =>
    cases hq : minWeightList (canonPoly q) with
    | none =>
      have hnil := (minWeightList_none_iff _).mp hq
      have hrel : infPolyRel (rawMul p q) [] := by
        intro m
        rw [← rawCoeff_mul_respects (fun _ => rfl) (canonPoly_rel q) m,
          rawCoeff_mul_comm, hnil]
        rfl
      have hval := rawInfPolyVal_respects hrel
      unfold rawInfPolyVal at hval
      rw [hval]
      rfl
    | some wq =>
      have hp_ne : canonPoly p ≠ [] := fun h => by
        rw [(minWeightList_none_iff _).mpr h] at hp; cases hp
      have hq_ne : canonPoly q ≠ [] := fun h => by
        rw [(minWeightList_none_iff _).mpr h] at hq; cases hq
      obtain ⟨x₁, hx₁, hx₁min⟩ := list_min_monOrder (canonPoly p) hp_ne
      obtain ⟨x₂, hx₂, hx₂min⟩ := list_min_monOrder (canonPoly q) hq_ne
      have hx₁w : monWeight x₁.1 = wp := by
        apply Rat.le_antisymm
        · obtain ⟨y, hy, hyw⟩ := minWeightList_mem_exists hp
          rcases hx₁min y hy with (hlt | ⟨heq, _⟩) | heq
          · exact Rat.le_of_lt (hyw ▸ hlt)
          · rw [heq, hyw]; exact rat_le_refl _
          · rw [heq, hyw]; exact rat_le_refl _
        · exact minWeightList_le_mem hp x₁ hx₁
      have hx₂w : monWeight x₂.1 = wq := by
        apply Rat.le_antisymm
        · obtain ⟨y, hy, hyw⟩ := minWeightList_mem_exists hq
          rcases hx₂min y hy with (hlt | ⟨heq, _⟩) | heq
          · exact Rat.le_of_lt (hyw ▸ hlt)
          · rw [heq, hyw]; exact rat_le_refl _
          · rw [heq, hyw]; exact rat_le_refl _
        · exact minWeightList_le_mem hq x₂ hx₂
      let mStar := monMul x₁.1 x₂.1
      have hcoeff_star : rawCoeff (rawMul p q) mStar ≠ 0 := by
        rw [← rawCoeff_mul_respects (canonPoly_rel p) (canonPoly_rel q) mStar]
        have huniq : ∀ y₁ ∈ canonPoly p, ∀ y₂ ∈ canonPoly q,
            monMul y₁.1 y₂.1 = mStar → y₁ = x₁ ∧ y₂ = x₂ := by
          intro y₁ hy₁ y₂ hy₂ hmul
          have h1 : y₁.1 = x₁.1 ∧ y₂.1 = x₂.1 := by
            apply Classical.byContradiction
            intro hne
            have hne' : x₁.1 ≠ y₁.1 ∨ x₂.1 ≠ y₂.1 := by
              by_cases h : x₁.1 = y₁.1
              · exact Or.inr (fun h' => hne ⟨h.symm, h'.symm⟩)
              · exact Or.inl h
            have hlt := monOrderLt_mul_add (hx₁min y₁ hy₁) (hx₂min y₂ hy₂) hne'
            rw [hmul] at hlt
            exact monOrderLt_irrefl mStar hlt
          rcases h1 with ⟨h1a, h1b⟩
          have heq1 : y₁ = x₁ := by
            have hc1 := rawCoeff_of_nodup (canonPoly_inv p).1 hy₁
            have hc2 := rawCoeff_of_nodup (canonPoly_inv p).1 hx₁
            rcases y₁ with ⟨ym, yc⟩; rcases x₁ with ⟨xm, xc⟩
            dsimp at h1a hc1 hc2; subst h1a; congr 1; omega
          have heq2 : y₂ = x₂ := by
            have hc1 := rawCoeff_of_nodup (canonPoly_inv q).1 hy₂
            have hc2 := rawCoeff_of_nodup (canonPoly_inv q).1 hx₂
            rcases y₂ with ⟨ym, yc⟩; rcases x₂ with ⟨xm, xc⟩
            dsimp at h1b hc1 hc2; subst h1b; congr 1; omega
          exact ⟨heq1, heq2⟩
        have hcalc : ∀ (l : List (Monomial × Int)), (l.map Prod.fst).Nodup →
            (∀ y ∈ l, ∀ y₂ ∈ canonPoly q, monMul y.1 y₂.1 = mStar → y = x₁ ∧ y₂ = x₂) →
            rawCoeff (rawMul l (canonPoly q)) mStar =
              if x₁ ∈ l then x₁.2 * x₂.2 else 0 := by
          intro l
          induction l with
          | nil => intro _ _; simp [rawCoeff_mul_nil_left]
          | cons y t ih =>
            intro hnd hu
            simp only [List.map_cons, List.nodup_cons] at hnd
            rw [rawCoeff_mul_cons_left, ih hnd.2 (fun z hz => hu z (List.mem_cons_of_mem y hz))]
            by_cases hyx : y = x₁
            · rcases hyx with rfl
              have hnot : y ∉ t := fun hm =>
                hnd.1 (List.mem_map.mpr ⟨y, hm, rfl⟩)
              rw [if_neg hnot, Int.add_zero, if_pos (by simp)]
              rw [rawCoeff_mulTerm, (monSub_eq_some_iff mStar y.1 x₂.1).mpr rfl]
              dsimp only
              rw [rawCoeff_of_nodup (canonPoly_inv q).1 hx₂]
            · have hy0 : rawCoeff (rawMulTerm y.1 y.2 (canonPoly q)) mStar = 0 := by
                rw [rawCoeff_mulTerm]
                cases hsub : monSub mStar y.1 with
                | none => rfl
                | some m₂ =>
                  dsimp only
                  by_cases hq2 : rawCoeff (canonPoly q) m₂ = 0
                  · rw [hq2, Int.mul_zero]
                  · exfalso
                    have hm2 := (monSub_eq_some_iff mStar y.1 m₂).mp hsub
                    have hrel2 : rawCoeff q m₂ ≠ 0 := by rwa [← canonPoly_rel q m₂]
                    obtain ⟨c₂, hc₂, _⟩ := rawCoeff_nonzero_mem_canon hrel2
                    exact hyx (hu y (by simp) (m₂, c₂) hc₂ hm2).1
              rw [hy0, Int.zero_add]
              simp [List.mem_cons, Ne.symm hyx]
        rw [hcalc (canonPoly p) (canonPoly_inv p).1 huniq, if_pos hx₁]
        exact Int.mul_ne_zero ((canonPoly_inv p).2 x₁ hx₁) ((canonPoly_inv q).2 x₂ hx₂)
      obtain ⟨cStar, hcStar, _⟩ := rawCoeff_nonzero_mem_canon hcoeff_star
      cases hpq : minWeightList (canonPoly (rawMul p q)) with
      | none =>
        have hnil := (minWeightList_none_iff _).mp hpq
        rw [hnil] at hcStar; simp at hcStar
      | some wpq =>
        simp only [ratValMul]
        congr 1
        apply Rat.le_antisymm
        · have hle := minWeightList_le_mem hpq (mStar, cStar) hcStar
          dsimp at hle
          rw [monWeight_mul, hx₁w, hx₂w] at hle
          exact hle
        · obtain ⟨z, hz, hzw⟩ := minWeightList_mem_exists hpq
          have hzne : rawCoeff (rawMul p q) z.1 ≠ 0 := by
            rw [← canonPoly_rel (rawMul p q) z.1, rawCoeff_of_nodup (canonPoly_inv _).1 hz]
            exact (canonPoly_inv _).2 z hz
          obtain ⟨m₁, m₂, hp₁, hq₂, hmul⟩ := rawCoeff_mul_nonzero_decomp hzne
          obtain ⟨c₁, hc₁, _⟩ := rawCoeff_nonzero_mem_canon hp₁
          obtain ⟨c₂, hc₂, _⟩ := rawCoeff_nonzero_mem_canon hq₂
          have hw1 := minWeightList_le_mem hp (m₁, c₁) hc₁
          have hw2 := minWeightList_le_mem hq (m₂, c₂) hc₂
          rw [← hzw, ← hmul, monWeight_mul]
          exact rat_add_le_add hw1 hw2

private def infPolyValFun : InfPoly → RatVal :=
  Quot.lift rawInfPolyVal (fun _ _ h => rawInfPolyVal_respects h)

private def infPolyVal : ValuationOn infPolyRing ratValMonoid where
  val := infPolyValFun
  map_zero := by
    dsimp only [infPolyValFun, infPolyRing, ratValMonoid]
    rfl
  map_one := by
    show rawInfPolyVal [(monOne, 1)] = some 0
    simp [rawInfPolyVal, canonPoly, mergeTerm, minWeightList, monWeight, monOne]
  map_mul := fun a b => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q => exact rawInfPolyVal_mul p q
  map_add_le := fun a b => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
      dsimp only [infPolyValFun, infPolyRing, ratValMonoid, infPolyAdd]
      unfold rawInfPolyVal
      cases hpq : minWeightList (canonPoly (p ++ q)) with
      | none => exact Or.inl trivial
      | some wpq =>
        obtain ⟨z, hz, hzw⟩ := minWeightList_mem_exists hpq
        have hzne : rawCoeff (p ++ q) z.1 ≠ 0 := by
          rw [← canonPoly_rel (p ++ q) z.1, rawCoeff_of_nodup (canonPoly_inv _).1 hz]
          exact (canonPoly_inv _).2 z hz
        rw [rawCoeff_append] at hzne
        by_cases hpz : rawCoeff p z.1 = 0
        · rw [hpz, Int.zero_add] at hzne
          obtain ⟨c, hc, _⟩ := rawCoeff_nonzero_mem_canon hzne
          cases hq : minWeightList (canonPoly q) with
          | none =>
            have hnil := (minWeightList_none_iff _).mp hq
            rw [hnil] at hc; simp at hc
          | some wq =>
            right
            have := minWeightList_le_mem hq (z.1, c) hc
            rwa [hzw] at this
        · obtain ⟨c, hc, _⟩ := rawCoeff_nonzero_mem_canon hpz
          cases hp : minWeightList (canonPoly p) with
          | none =>
            have hnil := (minWeightList_none_iff _).mp hp
            rw [hnil] at hc; simp at hc
          | some wp =>
            left
            have := minWeightList_le_mem hp (z.1, c) hc
            rwa [hzw] at this

private theorem monPow_ratVal_some (r : Rat) : ∀ n : Nat,
    monPow ratValMonoid (some r) n = some ((n : Rat) * r)
  | 0 => by simp [monPow, ratValMonoid]
  | n + 1 => by
    unfold monPow
    rw [monPow_ratVal_some r n]
    simp only [ratValMonoid, ratValMul]
    congr 1
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast, Rat.mul_comm ((n : Rat) + 1) r, Rat.mul_add, Rat.mul_one,
      Rat.add_comm, Rat.mul_comm r (n : Rat)]

private theorem isSorted_replicate (n k : Nat) : isSorted (List.replicate n k) = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [List.replicate_succ, isSorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, ih⟩

private theorem foldr_weight_replicate (n k : Nat) :
    (List.replicate n k).foldr (fun j acc => (1 : Rat) / ((j + 1 : Nat) : Rat) + acc) 0 =
      (n : Rat) * ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
  induction n with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, List.foldr_cons, ih]
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast, Rat.mul_comm ((j : Rat) + 1), Rat.mul_add, Rat.mul_one,
      Rat.add_comm, Rat.mul_comm _ (j : Rat)]

private theorem pillar2_proof :
    ∃ (R : CommRingOn InfPoly) (T : TopologicalRingOn R)
        (M : ValMonoidOn RatVal) (v : ValuationOn R M),
      (∀ U, T.IsNbhdZero U ↔ ∃ n : Nat, ∀ p, infPolyDegGe n p → U p) ∧
      (∀ gens : List InfPoly,
        (∀ g, g ∈ gens → infPolyDegGe 1 g) →
        ∃ k : Nat, ¬ GenIdeal R (univSubring R) gens (infPolyVar k)) ∧
      (∀ p, M.le (v.val p) M.one) ∧
      (∀ k : Nat, ∀ γ : RatVal, M.lt M.zero γ →
        ∃ N : Nat, M.lt (monPow M (v.val (infPolyVar k)) N) γ) ∧
      ¬ IsContinuousVal T v := by
  refine ⟨infPolyRing, infPolyTop, ratValMonoid, infPolyVal,
    fun _ => Iff.rfl, infPoly_not_fg, ?_, ?_, ?_⟩
  · intro p
    induction p using Quot.ind with
    | _ l =>
    dsimp only [infPolyVal, infPolyValFun, ratValMonoid]
    unfold rawInfPolyVal
    cases hl : minWeightList (canonPoly l) with
    | none => trivial
    | some w =>
      obtain ⟨x, _, hxw⟩ := minWeightList_mem_exists hl
      rw [← hxw]
      exact monWeight_nonneg x.1
  · intro k γ hγ
    cases γ with
    | none => cases hγ
    | some q =>
      have hv : infPolyVal.val (infPolyVar k) = some ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        dsimp only [infPolyVal, infPolyValFun, infPolyVar]
        show rawInfPolyVal [(⟨[k], rfl⟩, 1)] = _
        simp [rawInfPolyVal, canonPoly, mergeTerm, minWeightList, monWeight, Rat.add_zero]
      rw [hv]
      obtain ⟨N, hN⟩ := rat_archimedean (q * ((k + 1 : Nat) : Rat))
      refine ⟨N, ?_⟩
      rw [monPow_ratVal_some]
      change q < (N : Rat) * ((1 : Rat) / ((k + 1 : Nat) : Rat))
      have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos k
      have hne : ((k + 1 : Nat) : Rat) ≠ 0 := Ne.symm ((Rat.lt_iff_le_and_ne).mp hpos).2
      have hinv : (0 : Rat) < ((k + 1 : Nat) : Rat)⁻¹ := Rat.inv_pos.mpr hpos
      have hmul := Rat.mul_lt_mul_of_pos_right hN hinv
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hmul
      rwa [Rat.div_def, Rat.one_mul]
  · intro hcont
    rw [val_cont_iff_zero] at hcont
    have hnb := hcont (some ((1 : Rat) / 2)) trivial
    obtain ⟨n, hn⟩ := hnb
    let k := 2 * n + 1
    have hsorted : isSorted (List.replicate n k) = true := isSorted_replicate n k
    let m : Monomial := ⟨List.replicate n k, hsorted⟩
    let p : InfPoly := Quot.mk infPolyRel [(m, 1)]
    have hdeg : infPolyDegGe n p := by
      intro m' hm'
      rw [rawCoeff_cons, rawCoeff_nil] at hm'
      split at hm'
      · rename_i heq
        have hmeq : m = m' := beq_iff_eq.mp heq
        rw [← hmeq]
        simp [m]
      · exact absurd rfl hm'
    have hlt := hn p hdeg
    dsimp only at hlt
    have hval : infPolyVal.val p = some (monWeight m) := by
      dsimp only [infPolyVal, infPolyValFun, p]
      show rawInfPolyVal [(m, 1)] = some (monWeight m)
      simp [rawInfPolyVal, canonPoly, mergeTerm, minWeightList]
    rw [hval] at hlt
    change (1 : Rat) / 2 < monWeight m at hlt
    have hwm : monWeight m = (n : Rat) * ((1 : Rat) / ((k + 1 : Nat) : Rat)) :=
      foldr_weight_replicate n k
    rw [hwm] at hlt
    have hposk : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos k
    have hnek : ((k + 1 : Nat) : Rat) ≠ 0 := Ne.symm ((Rat.lt_iff_le_and_ne).mp hposk).2
    have hmul1 := Rat.mul_lt_mul_of_pos_right hlt hposk
    have hdivk : (1 : Rat) / ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat) = 1 := by
      rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ hnek]
    rw [Rat.mul_assoc, hdivk, Rat.mul_one] at hmul1
    have hpos2 : (0 : Rat) < (2 : Rat) := by decide
    have hmul2 := Rat.mul_lt_mul_of_pos_left hmul1 hpos2
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have hleft : (2 : Rat) * ((1 : Rat) / 2 * ((k + 1 : Nat) : Rat)) = ((k + 1 : Nat) : Rat) := by
      rw [← Rat.mul_assoc, Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ h2ne, Rat.one_mul]
    rw [hleft] at hmul2
    have hright : (2 : Rat) * (n : Rat) = ((2 * n : Nat) : Rat) := by
      simp [Rat.natCast_mul]
    rw [hright] at hmul2
    have hle : ((2 * n : Nat) : Rat) ≤ ((k + 1 : Nat) : Rat) := by
      apply rat_intCast_le
      dsimp [k]; omega
    exact ((Rat.lt_iff_le_and_ne).mp hmul2).2 (Rat.le_antisymm (Rat.le_of_lt hmul2) hle)

/-! ## Section 4: Pillar 3 — Archimedean `(ℚ, |·|_∞)` Failure -/

private def ratRing : CommRingOn Rat where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add

private theorem rat_neg_lt_neg {a b : Rat} (h : a < b) : -b < -a := by
  rw [Rat.lt_iff_sub_pos] at h ⊢
  have heq : -a - -b = b - a := by
    rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
  rwa [heq]

private theorem rat_neg_lt_zero {a : Rat} (h : 0 < a) : -a < 0 := by
  have := rat_neg_lt_neg h
  simpa using this

private theorem rat_half_pos {ε : Rat} (hε : 0 < ε) : 0 < ε / 2 := by
  rw [Rat.div_def]
  exact Rat.mul_pos hε (Rat.inv_pos.mpr (by decide))

private theorem rat_half_add_half (ε : Rat) : ε / 2 + ε / 2 = ε := by
  rw [Rat.div_def, ← Rat.mul_add]
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
    rw [← Rat.natCast_add]
  have h1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
    calc (2 : Rat)⁻¹ + (2 : Rat)⁻¹
        = 1 * (2 : Rat)⁻¹ + 1 * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = (1 + 1) * (2 : Rat)⁻¹ := by rw [← Rat.add_mul]
      _ = (2 : Rat) * (2 : Rat)⁻¹ := by rw [← h2]
      _ = 1 := Rat.mul_inv_cancel 2 h2ne
  rw [h1, Rat.mul_one]

private theorem rat_mul_bound {a x δ : Rat} (_hδ : 0 < δ) (h1 : -δ < x) (h2 : x < δ)
    (ha : 0 < a) : -(a * δ) < a * x ∧ a * x < a * δ := by
  constructor
  · have := Rat.mul_lt_mul_of_pos_left h1 ha
    simpa [Rat.mul_neg] using this
  · exact Rat.mul_lt_mul_of_pos_left h2 ha

private theorem rat_abs_bound {x δ : Rat} (hδ : 0 < δ) (hx1 : -δ < x) (hx2 : x < δ)
    {y : Rat} (hy1 : -δ < y) (hy2 : y < δ) : -(δ * δ) < x * y ∧ x * y < δ * δ := by
  rcases @Rat.le_total 0 x with hx0 | hx0
  · by_cases hxz : x = 0
    · subst hxz
      simp only [Rat.zero_mul]
      exact ⟨rat_neg_lt_zero (Rat.mul_pos hδ hδ), Rat.mul_pos hδ hδ⟩
    · have hxpos : 0 < x := Rat.lt_of_le_of_ne hx0 (Ne.symm hxz)
      have ⟨hl, hr⟩ := rat_mul_bound hδ hy1 hy2 hxpos
      have hxd : x * δ < δ * δ := Rat.mul_lt_mul_of_pos_right hx2 hδ
      exact ⟨rat_lt_trans (rat_neg_lt_neg hxd) hl, rat_lt_trans hr hxd⟩
  · by_cases hxz : x = 0
    · subst hxz
      simp only [Rat.zero_mul]
      exact ⟨rat_neg_lt_zero (Rat.mul_pos hδ hδ), Rat.mul_pos hδ hδ⟩
    · have hnxpos : 0 < -x := by
        have hlt : x < 0 := Rat.lt_of_le_of_ne hx0 hxz
        have := rat_neg_lt_neg hlt
        simpa using this
      have hnxlt : -x < δ := by
        have := rat_neg_lt_neg hx1
        simpa [Rat.neg_neg] using this
      have ⟨hl, hr⟩ := rat_mul_bound hδ hy1 hy2 hnxpos
      have hxd : (-x) * δ < δ * δ := Rat.mul_lt_mul_of_pos_right hnxlt hδ
      have hxy : -((-x) * y) = x * y := by rw [Rat.neg_mul, Rat.neg_neg]
      have h1 : x * y < δ * δ := by
        have := rat_neg_lt_neg hl
        rw [Rat.neg_neg, hxy] at this
        exact rat_lt_trans this hxd
      have h2 : -(δ * δ) < x * y := by
        have := rat_neg_lt_neg hr
        rw [hxy] at this
        exact rat_lt_trans (rat_neg_lt_neg hxd) this
      exact ⟨h2, h1⟩

private def ratMin (a b : Rat) : Rat := if a ≤ b then a else b

private theorem ratMin_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < ratMin a b := by
  unfold ratMin; split <;> assumption

private theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := by
  unfold ratMin
  split
  · exact rat_le_refl a
  · rename_i h; rcases @Rat.le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

private theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := by
  unfold ratMin
  split
  · assumption
  · exact rat_le_refl b

private theorem rat_le_of_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  rw [Rat.le_iff_sub_nonneg] at h ⊢
  have heq : -a - -b = b - a := by
    rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
  rwa [heq]

private def ratArchTop : TopologicalRingOn ratRing where
  IsNbhdZero := ratArchNbhd
  nbhd_univ := ⟨1, by decide, fun _ _ => trivial⟩
  nbhd_zero := fun _ ⟨ε, hε, h⟩ => h 0 ⟨rat_neg_lt_zero hε, hε⟩
  nbhd_upward := fun _ _ ⟨ε, hε, h⟩ hsub => ⟨ε, hε, fun q hq => hsub q (h q hq)⟩
  nbhd_inter := fun _ _ ⟨ε₁, hε₁, h₁⟩ ⟨ε₂, hε₂, h₂⟩ =>
    ⟨ratMin ε₁ ε₂, ratMin_pos hε₁ hε₂, fun q ⟨hl, hr⟩ =>
      ⟨h₁ q ⟨by
          have hle := rat_le_of_le_neg (ratMin_le_left ε₁ ε₂)
          exact Rat.lt_of_le_of_ne (Rat.le_trans hle (Rat.le_of_lt hl)) (fun heq =>
            ((Rat.lt_iff_le_and_ne).mp hl).2 (Rat.le_antisymm (Rat.le_of_lt hl) (heq ▸ hle))),
        by
          have hle := ratMin_le_left ε₁ ε₂
          exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hr) hle) (fun heq =>
            ((Rat.lt_iff_le_and_ne).mp hr).2 (Rat.le_antisymm (Rat.le_of_lt hr) (heq ▸ hle)))⟩,
       h₂ q ⟨by
          have hle := rat_le_of_le_neg (ratMin_le_right ε₁ ε₂)
          exact Rat.lt_of_le_of_ne (Rat.le_trans hle (Rat.le_of_lt hl)) (fun heq =>
            ((Rat.lt_iff_le_and_ne).mp hl).2 (Rat.le_antisymm (Rat.le_of_lt hl) (heq ▸ hle))),
        by
          have hle := ratMin_le_right ε₁ ε₂
          exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hr) hle) (fun heq =>
            ((Rat.lt_iff_le_and_ne).mp hr).2 (Rat.le_antisymm (Rat.le_of_lt hr) (heq ▸ hle)))⟩⟩⟩
  nbhd_add := fun U ⟨ε, hε, hU⟩ =>
    ⟨fun x => -(ε / 2) < x ∧ x < ε / 2,
     ⟨ε / 2, rat_half_pos hε, fun _ h => h⟩,
     fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
       apply hU
       have hsum1 : -(ε / 2) + -(ε / 2) < x + y :=
         rat_add_lt_add_of_le_of_lt (Rat.le_of_lt hx1) hy1
       have hsum2 : x + y < ε / 2 + ε / 2 :=
         rat_add_lt_add_of_le_of_lt (Rat.le_of_lt hx2) hy2
       rw [rat_half_add_half] at hsum2
       have hneg : -(ε / 2) + -(ε / 2) = -ε := by
         rw [← Rat.neg_add, rat_half_add_half]
       rw [hneg] at hsum1
       exact ⟨hsum1, hsum2⟩⟩
  nbhd_neg := fun U ⟨ε, hε, hU⟩ =>
    ⟨fun x => -ε < x ∧ x < ε, ⟨ε, hε, fun _ h => h⟩, fun x ⟨h1, h2⟩ =>
      hU (-x) ⟨rat_neg_lt_neg h2, by simpa [Rat.neg_neg] using rat_neg_lt_neg h1⟩⟩
  nbhd_mul := fun U ⟨ε, hε, hU⟩ => by
    let δ := ratMin ε 1
    have hδ : 0 < δ := ratMin_pos hε (by decide)
    have hδ1 : δ ≤ 1 := ratMin_le_right ε 1
    have hδε : δ ≤ ε := ratMin_le_left ε 1
    have hδsq : δ * δ ≤ ε := by
      have h1 : δ * δ ≤ δ * 1 := Rat.mul_le_mul_of_nonneg_left hδ1 (Rat.le_of_lt hδ)
      rw [Rat.mul_one] at h1
      exact Rat.le_trans h1 hδε
    refine ⟨fun x => -δ < x ∧ x < δ, ⟨δ, hδ, fun _ h => h⟩, fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ?_⟩
    obtain ⟨hl, hr⟩ := rat_abs_bound hδ hx1 hx2 hy1 hy2
    apply hU
    change -ε < x * y ∧ x * y < ε
    refine ⟨?_, ?_⟩
    · have hle := rat_le_of_le_neg hδsq
      exact Rat.lt_of_le_of_ne (Rat.le_trans hle (Rat.le_of_lt hl)) (fun heq =>
        ((Rat.lt_iff_le_and_ne).mp hl).2 (Rat.le_antisymm (Rat.le_of_lt hl) (heq ▸ hle)))
    · exact Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hr) hδsq) (fun heq =>
        ((Rat.lt_iff_le_and_ne).mp hr).2 (Rat.le_antisymm (Rat.le_of_lt hr) (heq ▸ hδsq)))
  nbhd_smul := fun a U ⟨ε, hε, hU⟩ => by
    -- Choose δ = ε / (|a| + 1)
    let absA : Rat := if 0 ≤ a then a else -a
    have habs_nn : 0 ≤ absA := by
      dsimp [absA]
      split
      · assumption
      · rename_i h
        have hlt' : a < 0 := by
          rcases @Rat.le_total a 0 with h1 | h2
          · exact Rat.lt_of_le_of_ne h1 (fun heq => h (heq ▸ rat_le_refl 0))
          · exact absurd h2 h
        exact Rat.le_of_lt (by simpa using rat_neg_lt_neg hlt')
    have hden_pos : 0 < absA + 1 := by
      have h1 := rat_add_lt_add_of_le_of_lt habs_nn (by decide : (0 : Rat) < 1)
      simpa [Rat.zero_add] using h1
    have hden_ne : absA + 1 ≠ 0 := Ne.symm ((Rat.lt_iff_le_and_ne).mp hden_pos).2
    let δ := ε / (absA + 1)
    have hδ : 0 < δ := by
      dsimp [δ]
      rw [Rat.div_def]
      exact Rat.mul_pos hε (Rat.inv_pos.mpr hden_pos)
    refine ⟨fun x => -δ < x ∧ x < δ, ⟨δ, hδ, fun _ h => h⟩, fun x ⟨hx1, hx2⟩ => ?_⟩
    apply hU
    change -ε < a * x ∧ a * x < ε
    have ha_le : absA < absA + 1 := by
      have := Rat.add_lt_add_left (c := absA).mpr (by decide : (0 : Rat) < 1)
      simpa [Rat.add_zero] using this
    have hprod : absA * δ < ε := by
      have h1 := Rat.mul_lt_mul_of_pos_right ha_le hδ
      have h2 : (absA + 1) * δ = ε := by
        dsimp [δ]
        rw [Rat.div_def, Rat.mul_comm ε, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.one_mul]
      rwa [h2] at h1
    rcases @Rat.le_total 0 a with ha0 | ha0
    · have habs_eq : absA = a := by dsimp [absA]; rw [if_pos ha0]
      rw [habs_eq] at hprod
      by_cases haz : a = 0
      · subst haz; simp only [Rat.zero_mul]; exact ⟨rat_neg_lt_zero hε, hε⟩
      · have hapos : 0 < a := Rat.lt_of_le_of_ne ha0 (Ne.symm haz)
        obtain ⟨hl, hr⟩ := rat_mul_bound hδ hx1 hx2 hapos
        exact ⟨rat_lt_trans (rat_neg_lt_neg hprod) hl, rat_lt_trans hr hprod⟩
    · by_cases haz : a = 0
      · subst haz; simp only [Rat.zero_mul]; exact ⟨rat_neg_lt_zero hε, hε⟩
      · have haneg : a < 0 := Rat.lt_of_le_of_ne ha0 haz
        have hnot : ¬ (0 ≤ a) := fun h => ((Rat.lt_iff_le_and_ne).mp haneg).2 (Rat.le_antisymm ha0 h)
        have habs_eq : absA = -a := by dsimp [absA]; rw [if_neg hnot]
        rw [habs_eq] at hprod
        have hnapos : 0 < -a := by simpa using rat_neg_lt_neg haneg
        obtain ⟨hl, hr⟩ := rat_mul_bound hδ hx1 hx2 hnapos
        refine ⟨?_, ?_⟩
        · have hax : -((-a) * x) = a * x := by rw [Rat.neg_mul, Rat.neg_neg]
          have := rat_neg_lt_neg hr
          rw [hax] at this
          exact rat_lt_trans (rat_neg_lt_neg hprod) this
        · have hax : -((-a) * x) = a * x := by rw [Rat.neg_mul, Rat.neg_neg]
          have := rat_neg_lt_neg hl
          rw [Rat.neg_neg, hax] at this
          exact rat_lt_trans this hprod

private theorem subring_natMul_mem (A₀ : SubringOn ratRing) {x : Rat} (hx : A₀.mem x) :
    ∀ n : Nat, A₀.mem ((n : Rat) * x)
  | 0 => by
    have h0 : ((0 : Nat) : Rat) * x = ratRing.zero := Rat.zero_mul x
    rw [h0]
    exact A₀.zero_mem
  | n + 1 => by
    have hcast : ((n + 1 : Nat) : Rat) * x = (n : Rat) * x + x := by
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hc, Rat.mul_comm ((n : Rat) + 1), Rat.mul_add, Rat.mul_one, Rat.mul_comm x]
    rw [hcast]
    exact A₀.add_mem (subring_natMul_mem A₀ hx n) hx

private theorem ratArch_open_subring_univ (A₀ : SubringOn ratRing)
    (hopen : ratArchTop.IsNbhdZero A₀.mem) (q : Rat) : A₀.mem q := by
  obtain ⟨ε, hε, hball⟩ := hopen
  let absQ : Rat := if 0 ≤ q then q else -q
  obtain ⟨N, hN⟩ := rat_archimedean (absQ / ε)
  let n : Nat := N + 1
  have hn_pos : (0 : Rat) < (n : Rat) := rat_natCast_pos N
  have hn_ne : (n : Rat) ≠ 0 := Ne.symm ((Rat.lt_iff_le_and_ne).mp hn_pos).2
  have hN_lt_n : (N : Rat) < (n : Rat) := by
    have hc : (n : Rat) = (N : Rat) + 1 := by simp [n, Rat.natCast_add]
    rw [hc]
    have := Rat.add_lt_add_left (c := (N : Rat)).mpr (by decide : (0 : Rat) < 1)
    simpa [Rat.add_zero] using this
  have habs_lt : absQ / ε < (n : Rat) := rat_lt_trans hN hN_lt_n
  have hε_ne : ε ≠ 0 := Ne.symm ((Rat.lt_iff_le_and_ne).mp hε).2
  have habs_mul : absQ < (n : Rat) * ε := by
    have h1 := Rat.mul_lt_mul_of_pos_right habs_lt hε
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hε_ne, Rat.mul_one] at h1
    exact h1
  have hqn_in : -(ε) < q / (n : Rat) ∧ q / (n : Rat) < ε := by
    have hinv_pos : (0 : Rat) < (n : Rat)⁻¹ := Rat.inv_pos.mpr hn_pos
    have hq_le : q ≤ absQ := by
      dsimp [absQ]; split
      · exact rat_le_refl q
      · rename_i h
        rcases @Rat.le_total q 0 with h1 | h2
        · exact Rat.le_trans h1 (by simpa using rat_le_of_le_neg h1)
        · exact absurd h2 h
    have hnq_le : -q ≤ absQ := by
      dsimp [absQ]; split
      · rename_i h; exact Rat.le_trans (by simpa using rat_le_of_le_neg h) h
      · exact rat_le_refl (-q)
    have h1 : q < (n : Rat) * ε :=
      Rat.lt_of_le_of_ne (Rat.le_trans hq_le (Rat.le_of_lt habs_mul)) (fun heq =>
        ((Rat.lt_iff_le_and_ne).mp habs_mul).2 (Rat.le_antisymm (Rat.le_of_lt habs_mul) (heq ▸ hq_le)))
    have h2 : -q < (n : Rat) * ε :=
      Rat.lt_of_le_of_ne (Rat.le_trans hnq_le (Rat.le_of_lt habs_mul)) (fun heq =>
        ((Rat.lt_iff_le_and_ne).mp habs_mul).2 (Rat.le_antisymm (Rat.le_of_lt habs_mul) (heq ▸ hnq_le)))
    have hr : q / (n : Rat) < ε := by
      rw [Rat.div_def]
      have := Rat.mul_lt_mul_of_pos_right h1 hinv_pos
      rwa [Rat.mul_comm (n : Rat) ε, Rat.mul_assoc, Rat.mul_inv_cancel _ hn_ne, Rat.mul_one] at this
    have hl : -ε < q / (n : Rat) := by
      have h2' := Rat.mul_lt_mul_of_pos_right h2 hinv_pos
      rw [Rat.mul_comm (n : Rat) ε, Rat.mul_assoc, Rat.mul_inv_cancel _ hn_ne, Rat.mul_one] at h2'
      have hneg := rat_neg_lt_neg h2'
      rwa [Rat.neg_mul, Rat.neg_neg, ← Rat.div_def] at hneg
    exact ⟨hl, hr⟩
  have hmem_qn : A₀.mem (q / (n : Rat)) := hball (q / (n : Rat)) hqn_in
  have hmem_n := subring_natMul_mem A₀ hmem_qn n
  have hcancel : (n : Rat) * (q / (n : Rat)) = q := by
    rw [Rat.div_def, Rat.mul_comm q, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hn_ne, Rat.one_mul]
  rwa [hcancel] at hmem_n

private theorem val_natCast_le_one {Γ : Type} (M : ValMonoidOn Γ)
    (v : ValuationOn ratRing M) : ∀ n : Nat, M.le (v.val (n : Rat)) M.one
  | 0 => by
    change M.le (v.val ratRing.zero) M.one
    rw [v.map_zero]
    exact M.zero_le M.one
  | n + 1 => by
    have hc : ((n + 1 : Nat) : Rat) = ratRing.add (n : Rat) ratRing.one := by
      simp [ratRing, Rat.natCast_add]
    rw [hc]
    rcases v.map_add_le (n : Rat) ratRing.one with h | h
    · exact M.le_trans h (val_natCast_le_one M v n)
    · rw [v.map_one] at h; exact h

private theorem pillar3_proof :
    ∃ (R : CommRingOn Rat) (T : TopologicalRingOn R),
      R.zero = 0 ∧ R.one = 1 ∧ R.add = (· + ·) ∧ R.mul = (· * ·) ∧
      R.neg = (- ·) ∧
      (∀ U, T.IsNbhdZero U ↔ ratArchNbhd U) ∧
      (∀ A₀ : SubringOn R, T.IsNbhdZero A₀.mem → ∀ q : Rat, A₀.mem q) ∧
      (HuberRingOn R T → False) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        ¬ IsContinuousVal T v) := by
  refine ⟨ratRing, ratArchTop, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl,
    ratArch_open_subring_univ, ?_, ?_⟩
  · intro H
    have hA₀ : ∀ q : Rat, H.A₀.mem q := ratArch_open_subring_univ H.A₀ H.A₀_open
    by_cases hnz : ∃ g, g ∈ H.gens ∧ g ≠ (0 : Rat)
    · obtain ⟨g, hgmem, hgne⟩ := hnz
      have h1I : GenIdeal ratRing H.A₀ H.gens (1 : Rat) := by
        have heq : (1 : Rat) = ratRing.mul g⁻¹ g := by
          change 1 = g⁻¹ * g
          rw [Rat.mul_comm, Rat.mul_inv_cancel g hgne]
        rw [heq]
        exact GenIdeal.term g⁻¹ g (hA₀ g⁻¹) hgmem
      have h1pow : ∀ n : Nat, IdealPow ratRing H.A₀ (GenIdeal ratRing H.A₀ H.gens) n (1 : Rat) := by
        intro n
        induction n with
        | zero => exact hA₀ 1
        | succ k ih =>
          have : (1 : Rat) = ratRing.mul 1 1 := (Rat.one_mul 1).symm
          rw [this]
          exact IdealProd.mul_mem h1I ih
      have hhalf_pos : (0 : Rat) < 1 / 2 := rat_half_pos (by decide : (0 : Rat) < 1)
      have hball : ratArchTop.IsNbhdZero (fun q : Rat => -(1 / 2 : Rat) < q ∧ q < (1 / 2 : Rat)) :=
        ⟨1 / 2, hhalf_pos, fun _ h => h⟩
      obtain ⟨n, hn⟩ := (H.basis_iff _).mp hball
      have h1in := hn 1 (h1pow n)
      have h2lt := Rat.mul_lt_mul_of_pos_right h1in.2 (by decide : (0 : Rat) < 2)
      rw [Rat.one_mul, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)] at h2lt
      exact absurd h2lt (by decide)
    · have hall0 : ∀ g, g ∈ H.gens → g = (0 : Rat) := by
        intro g hg
        exact Classical.byContradiction fun hne => hnz ⟨g, hg, hne⟩
      have hI0 : ∀ {x}, GenIdeal ratRing H.A₀ H.gens x → x = (0 : Rat) := by
        intro x hx
        induction hx with
        | zero => rfl
        | term a g _ hg => rw [hall0 g hg]; exact ring_mul_zero ratRing a
        | add _ _ ih1 ih2 => rw [ih1, ih2]; exact Rat.zero_add 0
        | neg _ ih => rw [ih]; exact Rat.neg_zero
      have hI1 : ∀ {x}, IdealPow ratRing H.A₀ (GenIdeal ratRing H.A₀ H.gens) 1 x → x = (0 : Rat) := by
        intro x hx
        induction hx with
        | zero => rfl
        | mul_mem hg _ => rw [hI0 hg]; exact ring_zero_mul ratRing _
        | add_mem _ _ ih1 ih2 => rw [ih1, ih2]; exact Rat.zero_add 0
        | neg_mem _ ih => rw [ih]; exact Rat.neg_zero
      have hzero_open : ratArchTop.IsNbhdZero (fun x : Rat => x = 0) :=
        (H.basis_iff _).mpr ⟨1, fun x hx => hI1 hx⟩
      obtain ⟨ε, hε, hball⟩ := hzero_open
      have hhalf_in : -(ε) < ε / 2 ∧ ε / 2 < ε := by
        have hp := rat_half_pos hε
        refine ⟨rat_lt_trans (rat_neg_lt_zero hε) hp, ?_⟩
        have := Rat.add_lt_add_left (c := ε / 2).mpr hp
        rw [Rat.add_zero, rat_half_add_half] at this
        exact this
      have hhalf0 : ε / 2 = 0 := hball (ε / 2) hhalf_in
      exact ((Rat.lt_iff_le_and_ne).mp (rat_half_pos hε)).2 hhalf0.symm
  · intro Γ M v hcont
    rw [val_cont_iff_zero] at hcont
    obtain ⟨ε, hε, hball⟩ := hcont M.one M.zero_lt_one
    obtain ⟨N, hN⟩ := rat_archimedean ε⁻¹
    let n : Nat := N + 1
    have hn_pos : (0 : Rat) < (n : Rat) := rat_natCast_pos N
    have hn_ne : (n : Rat) ≠ 0 := Ne.symm ((Rat.lt_iff_le_and_ne).mp hn_pos).2
    have hε_ne : ε ≠ 0 := Ne.symm ((Rat.lt_iff_le_and_ne).mp hε).2
    have hinv_lt_n : ε⁻¹ < (n : Rat) := rat_lt_trans hN (by
      have hc : (n : Rat) = (N : Rat) + 1 := by simp [n, Rat.natCast_add]
      rw [hc]
      have := Rat.add_lt_add_left (c := (N : Rat)).mpr (by decide : (0 : Rat) < 1)
      simpa [Rat.add_zero] using this)
    have h1n_lt_ε : (n : Rat)⁻¹ < ε := by
      have h1 := Rat.mul_lt_mul_of_pos_right hinv_lt_n hε
      rw [Rat.inv_mul_cancel _ hε_ne] at h1
      have h2 := Rat.mul_lt_mul_of_pos_left h1 (Rat.inv_pos.mpr hn_pos)
      rwa [Rat.mul_one, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hn_ne, Rat.one_mul] at h2
    have hvn_inv : M.lt (v.val (n : Rat)⁻¹) M.one :=
      hball (n : Rat)⁻¹ ⟨rat_lt_trans (rat_neg_lt_zero hε) (Rat.inv_pos.mpr hn_pos), h1n_lt_ε⟩
    have hvn_le : M.le (v.val (n : Rat)) M.one := val_natCast_le_one M v n
    have h1eq : M.mul (v.val (n : Rat)) (v.val (n : Rat)⁻¹) = M.one := by
      rw [← v.map_mul]
      change v.val ((n : Rat) * (n : Rat)⁻¹) = M.one
      rw [Rat.mul_inv_cancel _ hn_ne]
      exact v.map_one
    have hprod_le : M.le (M.mul (v.val (n : Rat)) (v.val (n : Rat)⁻¹)) (v.val (n : Rat)⁻¹) := by
      have h := mon_mul_le_mul M hvn_le (M.le_refl (v.val (n : Rat)⁻¹))
      rwa [M.one_mul] at h
    rw [h1eq] at hprod_le
    exact mon_lt_irrefl M (mon_lt_of_le_of_lt M hprod_le hvn_inv)

/-! ## Section 5: Pillar 4 — Rational Subsets, Localization, and Dyadic Tate Benchmark -/

private theorem genIdeal_prod_sub {α : Type} (R : CommRingOn α) (ts₁ ts₂ : List α) :
    ∀ {x}, IdealProd R (GenIdeal R (univSubring R) ts₁) (GenIdeal R (univSubring R) ts₂) x →
      GenIdeal R (univSubring R) (listProd R ts₁ ts₂) x := by
  intro x hx
  induction hx with
  | zero => exact GenIdeal.zero
  | mul_mem hg₁ hg₂ =>
    induction hg₁ with
    | zero => rw [ring_zero_mul]; exact GenIdeal.zero
    | term a₁ t₁ _ ht₁ =>
      induction hg₂ with
      | zero => rw [ring_mul_zero]; exact GenIdeal.zero
      | term a₂ t₂ _ ht₂ =>
        have heq : R.mul (R.mul a₁ t₁) (R.mul a₂ t₂) = R.mul (R.mul a₁ a₂) (R.mul t₁ t₂) := by
          rw [R.mul_assoc, ← R.mul_assoc t₁ a₂ t₂, R.mul_comm t₁ a₂, R.mul_assoc a₂ t₁ t₂, ← R.mul_assoc]
        rw [heq]
        apply GenIdeal.term (R.mul a₁ a₂) (R.mul t₁ t₂) trivial
        simp only [listProd, List.mem_flatMap, List.mem_map]
        exact ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      | add _ _ ih1 ih2 => rw [R.left_distrib]; exact GenIdeal.add ih1 ih2
      | neg _ ih => rw [ring_mul_neg]; exact GenIdeal.neg ih
    | add _ _ ih1 ih2 => rw [ring_right_distrib]; exact GenIdeal.add ih1 ih2
    | neg _ ih => rw [ring_neg_mul]; exact GenIdeal.neg ih
  | add_mem _ _ ih1 ih2 => exact GenIdeal.add ih1 ih2
  | neg_mem _ ih => exact GenIdeal.neg ih

private theorem mon_cancel_le_of_pos_right {Γ : Type} (M : ValMonoidOn Γ) {a b c : Γ}
    (hc : M.lt M.zero c) (h : M.le (M.mul a c) (M.mul b c)) : M.le a b := by
  rcases M.le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · rw [heq]; exact M.le_refl b
    · exfalso
      have hlt : M.lt b a := (M.lt_iff b a).mpr ⟨hba, Ne.symm heq⟩
      have hmul := M.mul_lt_mul_of_pos_left hc hlt
      rw [M.mul_comm c b, M.mul_comm c a] at hmul
      exact mon_lt_irrefl M (mon_lt_of_lt_of_le M hmul h)

private theorem pillar4_part1 :
    ∀ {α : Type} (R : CommRingOn α) (T : TopologicalRingOn R)
        (_H : HuberRingOn R T) (Aplus : SubringOn R)
        (ts₁ ts₂ : List α) (s₁ s₂ : α),
        s₁ ∈ ts₁ → s₂ ∈ ts₂ →
        T.IsNbhdZero (GenIdeal R (univSubring R) ts₁) →
        T.IsNbhdZero (GenIdeal R (univSubring R) ts₂) →
        T.IsNbhdZero (GenIdeal R (univSubring R) (listProd R ts₁ ts₂)) ∧
        (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
          (InRationalSubset T Aplus ts₁ s₁ v ∧ InRationalSubset T Aplus ts₂ s₂ v) ↔
          InRationalSubset T Aplus (listProd R ts₁ ts₂) (R.mul s₁ s₂) v) := by
  intro α R T H Aplus ts₁ ts₂ s₁ s₂ hs₁ hs₂ hopen₁ hopen₂
  constructor
  · obtain ⟨n₁, hn₁⟩ := (H.basis_iff _).mp hopen₁
    obtain ⟨n₂, hn₂⟩ := (H.basis_iff _).mp hopen₂
    rw [H.basis_iff]
    refine ⟨n₁ + n₂, fun x hx => ?_⟩
    have hprod := idealPow_add_sub_prod R H.A₀ (GenIdeal R H.A₀ H.gens) n₁ n₂ hx
    exact genIdeal_prod_sub R ts₁ ts₂ (idealProd_mono R hn₁ hn₂ hprod)
  · intro Γ M v
    constructor
    · rintro ⟨⟨hspa, hs₁pos, hle₁⟩, ⟨_, hs₂pos, hle₂⟩⟩
      refine ⟨hspa, ?_, ?_⟩
      · rw [v.map_mul]; exact mon_mul_pos M hs₁pos hs₂pos
      · intro t ht
        simp only [listProd, List.mem_flatMap, List.mem_map] at ht
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
        rw [v.map_mul, v.map_mul]
        exact mon_mul_le_mul M (hle₁ t₁ ht₁) (hle₂ t₂ ht₂)
    · rintro ⟨hspa, hspos, hle⟩
      rw [v.map_mul] at hspos
      have hs₁pos : M.lt M.zero (v.val s₁) := by
        rw [M.lt_iff]
        refine ⟨M.zero_le _, fun hz => ?_⟩
        rw [← hz, M.zero_mul] at hspos
        exact mon_lt_irrefl M hspos
      have hs₂pos : M.lt M.zero (v.val s₂) := by
        rw [M.lt_iff]
        refine ⟨M.zero_le _, fun hz => ?_⟩
        rw [← hz, mon_mul_zero] at hspos
        exact mon_lt_irrefl M hspos
      refine ⟨⟨hspa, hs₁pos, fun t₁ ht₁ => ?_⟩, ⟨hspa, hs₂pos, fun t₂ ht₂ => ?_⟩⟩
      · have hprod : M.le (v.val (R.mul t₁ s₂)) (v.val (R.mul s₁ s₂)) := by
          apply hle
          simp only [listProd, List.mem_flatMap, List.mem_map]
          exact ⟨t₁, ht₁, s₂, hs₂, rfl⟩
        rw [v.map_mul, v.map_mul] at hprod
        exact mon_cancel_le_of_pos_right M hs₂pos hprod
      · have hprod : M.le (v.val (R.mul s₁ t₂)) (v.val (R.mul s₁ s₂)) := by
          apply hle
          simp only [listProd, List.mem_flatMap, List.mem_map]
          exact ⟨s₁, hs₁, t₂, ht₂, rfl⟩
        rw [v.map_mul, v.map_mul, M.mul_comm (v.val s₁) (v.val t₂), M.mul_comm (v.val s₁) (v.val s₂)] at hprod
        exact mon_cancel_le_of_pos_right M hs₁pos hprod

/-! ### 5.2 Rational Localization Preserves Huber Ring Structure -/

private theorem map_genIdeal {α β : Type} {R : CommRingOn α} {S : CommRingOn β}
    (ι : RingHomOn R S) (A₀ : SubringOn R) (gens : List α) (ws : List β) :
    ∀ {x}, GenIdeal R A₀ gens x →
      GenIdeal S (adjoinSubring ι A₀ ws) (gens.map ι.toFun) (ι.toFun x) := by
  intro x hx
  induction hx with
  | zero => rw [ι.map_zero]; exact GenIdeal.zero
  | term a g ha hg =>
    rw [ι.map_mul]
    exact GenIdeal.term (ι.toFun a) (ι.toFun g) (AdjoinSubringMem.of_base ha)
      (List.mem_map.mpr ⟨g, hg, rfl⟩)
  | add _ _ ih1 ih2 => rw [ι.map_add]; exact GenIdeal.add ih1 ih2
  | neg _ ih => rw [ringHom_map_neg]; exact GenIdeal.neg ih

private theorem map_idealPow {α β : Type} {R : CommRingOn α} {S : CommRingOn β}
    (ι : RingHomOn R S) (A₀ : SubringOn R) (gens : List α) (ws : List β) :
    ∀ n {x}, IdealPow R A₀ (GenIdeal R A₀ gens) n x →
      IdealPow S (adjoinSubring ι A₀ ws)
        (GenIdeal S (adjoinSubring ι A₀ ws) (gens.map ι.toFun)) n (ι.toFun x)
  | 0, _, hx => AdjoinSubringMem.of_base hx
  | n + 1, _, hx => by
    induction hx with
    | zero => rw [ι.map_zero]; exact IdealProd.zero
    | mul_mem hg hy =>
      rw [ι.map_mul]
      exact IdealProd.mul_mem (map_genIdeal ι A₀ gens ws hg) (map_idealPow ι A₀ gens ws n hy)
    | add_mem _ _ ih1 ih2 => rw [ι.map_add]; exact IdealProd.add_mem ih1 ih2
    | neg_mem _ ih => rw [ringHom_map_neg]; exact IdealProd.neg_mem ih

private theorem idealPow_loc_mul_x {α β : Type} {R : CommRingOn α} {S : CommRingOn β}
    (ι : RingHomOn R S) (A₀ : SubringOn R) (gens : List α) (ws : List β)
    (x : β) (k : Nat)
    (hk : ∀ y : α, IdealPow R A₀ (GenIdeal R A₀ gens) k y →
      (adjoinSubring ι A₀ ws).mem (S.mul (ι.toFun y) x)) :
    ∀ {z}, IdealPow S (adjoinSubring ι A₀ ws)
      (GenIdeal S (adjoinSubring ι A₀ ws) (gens.map ι.toFun)) k z →
      (adjoinSubring ι A₀ ws).mem (S.mul x z) := by
  let B₀ := adjoinSubring ι A₀ ws
  let I_S := GenIdeal S B₀ (gens.map ι.toFun)

  have hmain : ∀ (m : Nat) (u : β),
      (∀ y : α, IdealPow R A₀ (GenIdeal R A₀ gens) m y → B₀.mem (S.mul (ι.toFun y) u)) →
      ∀ {z : β}, IdealPow S B₀ I_S m z → B₀.mem (S.mul z u) := by
    intro m
    induction m with
    | zero =>
      intro u hu z hz
      have hu1 : B₀.mem (S.mul (ι.toFun R.one) u) := hu R.one A₀.one_mem
      rw [ι.map_one, S.one_mul] at hu1
      exact B₀.mul_mem hz hu1
    | succ m ih =>
      intro u hu z hz
      induction hz with
      | zero => rw [ring_zero_mul]; exact B₀.zero_mem
      | mul_mem hg hy =>
        rename_i g₀ y₀
        induction hg with
        | zero => rw [ring_zero_mul, ring_zero_mul]; exact B₀.zero_mem
        | term b gs hb hgs =>
          simp only [List.mem_map] at hgs
          obtain ⟨g, hgmem, rfl⟩ := hgs
          have hshift : ∀ y : α, IdealPow R A₀ (GenIdeal R A₀ gens) m y →
              B₀.mem (S.mul (ι.toFun y) (S.mul (ι.toFun g) u)) := by
            intro y hy
            have hgI : GenIdeal R A₀ gens g := by
              rw [← R.one_mul g]
              exact GenIdeal.term R.one g A₀.one_mem hgmem
            have hgy : IdealPow R A₀ (GenIdeal R A₀ gens) (m + 1) (R.mul g y) :=
              IdealProd.mul_mem hgI hy
            have hmem := hu (R.mul g y) hgy
            rw [ι.map_mul, S.mul_comm (ι.toFun g) (ι.toFun y), S.mul_assoc] at hmem
            exact hmem
          have hyu : B₀.mem (S.mul y₀ (S.mul (ι.toFun g) u)) := ih (S.mul (ι.toFun g) u) hshift hy
          have hrearr : S.mul (S.mul (S.mul b (ι.toFun g)) y₀) u =
              S.mul b (S.mul y₀ (S.mul (ι.toFun g) u)) := by
            rw [S.mul_assoc, S.mul_assoc, ← S.mul_assoc (ι.toFun g) y₀ u,
              S.mul_comm (ι.toFun g) y₀, S.mul_assoc]
          rw [hrearr]
          exact B₀.mul_mem hb hyu
        | add _ _ ih1 ih2 =>
          rw [ring_right_distrib, ring_right_distrib]
          exact B₀.add_mem ih1 ih2
        | neg _ ihg =>
          rw [ring_neg_mul, ring_neg_mul]
          exact B₀.neg_mem ihg
      | add_mem _ _ ih1 ih2 =>
        rw [ring_right_distrib]
        exact B₀.add_mem ih1 ih2
      | neg_mem _ ihz =>
        rw [ring_neg_mul]
        exact B₀.neg_mem ihz
  intro z hz
  rw [S.mul_comm]
  exact hmain k x hk hz

private theorem pillar4_part2 :
    ∀ {α β : Type} (R : CommRingOn α) (S : CommRingOn β)
      (T : TopologicalRingOn R) (H : HuberRingOn R T)
      (ι : RingHomOn R S) (ws : List β),
      (∀ x : β, ∃ n : Nat, ∀ y : α,
        IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n y →
        (adjoinSubring ι H.A₀ ws).mem (S.mul (ι.toFun y) x)) →
      ∃ (T_S : TopologicalRingOn S) (H_S : HuberRingOn S T_S),
        H_S.A₀ = adjoinSubring ι H.A₀ ws ∧
        H_S.gens = H.gens.map ι.toFun ∧
        IsContinuousHom T T_S ι := by
  intro α β R S T H ι ws hloc
  let B₀ := adjoinSubring ι H.A₀ ws
  let gensS := H.gens.map ι.toFun
  have hgensS : ∀ g, g ∈ gensS → B₀.mem g := by
    intro g hg
    simp only [gensS, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact AdjoinSubringMem.of_base (H.gens_mem g₀ hg₀)
  let I_S := GenIdeal S B₀ gensS
  let T_S : TopologicalRingOn S := {
    IsNbhdZero := fun U => ∃ n : Nat, ∀ z, IdealPow S B₀ I_S n z → U z
    nbhd_univ := ⟨0, fun _ _ => trivial⟩
    nbhd_zero := fun _ ⟨n, hn⟩ => hn _ (idealPow_zero_mem S B₀ I_S n)
    nbhd_upward := fun _ _ ⟨n, hn⟩ hsub => ⟨n, fun z hz => hsub z (hn z hz)⟩
    nbhd_inter := fun _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ =>
      ⟨Nat.max n₁ n₂, fun z hz =>
        ⟨h₁ z (idealPow_anti S B₀ gensS hgensS (Nat.le_max_left n₁ n₂) hz),
         h₂ z (idealPow_anti S B₀ gensS hgensS (Nat.le_max_right n₁ n₂) hz)⟩⟩
    nbhd_add := fun _ ⟨n, hn⟩ =>
      ⟨IdealPow S B₀ I_S n, ⟨n, fun _ h => h⟩,
       fun x y hx hy => hn _ (idealPow_add_mem S B₀ I_S n hx hy)⟩
    nbhd_neg := fun _ ⟨n, hn⟩ =>
      ⟨IdealPow S B₀ I_S n, ⟨n, fun _ h => h⟩,
       fun x hx => hn _ (idealPow_neg_mem S B₀ I_S n hx)⟩
    nbhd_mul := fun _ ⟨n, hn⟩ =>
      ⟨IdealPow S B₀ I_S n, ⟨n, fun _ h => h⟩,
       fun x y hx hy => hn _ (idealPow_anti S B₀ gensS hgensS (Nat.le_add_right n n)
         (idealPow_mul_pow S B₀ gensS n n hx hy))⟩
    nbhd_smul := fun x _ ⟨n, hn⟩ => by
      obtain ⟨k, hk⟩ := hloc x
      refine ⟨IdealPow S B₀ I_S (k + n), ⟨k + n, fun _ h => h⟩, fun z hz => ?_⟩
      apply hn
      have hprod := idealPow_add_sub_prod S B₀ I_S k n hz
      clear hz
      induction hprod with
      | zero => rw [ring_mul_zero]; exact idealPow_zero_mem S B₀ I_S n
      | mul_mem hzk hzn =>
        rename_i z₁ z₂
        rw [← S.mul_assoc]
        exact idealPow_mul_A0 S B₀ gensS n (idealPow_loc_mul_x ι H.A₀ H.gens ws x k hk hzk) hzn
      | add_mem _ _ ih1 ih2 => rw [S.left_distrib]; exact idealPow_add_mem S B₀ I_S n ih1 ih2
      | neg_mem _ ih => rw [ring_mul_neg]; exact idealPow_neg_mem S B₀ I_S n ih
  }
  let H_S : HuberRingOn S T_S := {
    A₀ := B₀
    A₀_open := ⟨0, fun _ h => h⟩
    gens := gensS
    gens_mem := hgensS
    basis_iff := fun _ => Iff.rfl
  }
  refine ⟨T_S, H_S, rfl, rfl, fun U ⟨n, hn⟩ => ?_⟩
  rw [H.basis_iff]
  refine ⟨n, fun a ha => hn (ι.toFun a) (map_idealPow ι H.A₀ H.gens ws n ha)⟩

/-! ### 5.3 Concrete Positive Benchmark: Dyadic Tate Ring `(ℤ[1/2], ℤ, (2))` -/

private def intValMul : IntVal → IntVal → IntVal
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

private def intValLe : IntVal → IntVal → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => b ≤ a

private def intValLt : IntVal → IntVal → Prop
  | none, some _ => True
  | some a, some b => b < a
  | _, none => False

private def intValMonoid : ValMonoidOn IntVal where
  zero := none
  one := some 0
  mul := intValMul
  le := intValLe
  lt := intValLt
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [intValMul]; omega
  mul_comm := fun a b => by
    cases a <;> cases b <;> simp [intValMul]; omega
  one_mul := fun a => by cases a <;> simp [intValMul]
  zero_mul := fun a => by cases a <;> rfl
  le_refl := fun a => by cases a <;> simp [intValLe]
  le_trans := fun {a b c} hab hbc => by
    cases a <;> cases b <;> cases c <;> simp [intValLe] at hab hbc ⊢; omega
  le_antisymm := fun {a b} hab hba => by
    cases a <;> cases b <;> simp [intValLe] at hab hba ⊢; omega
  le_total := fun a b => by
    cases a <;> cases b <;> simp [intValLe]; omega
  lt_iff := fun a b => by
    cases a <;> cases b <;> simp [intValLt, intValLe]; omega
  zero_le := fun _ => trivial
  zero_lt_one := trivial
  mul_le_mul_left := fun {a b} c hab => by
    cases c <;> cases a <;> cases b <;> simp [intValMul, intValLe] at hab ⊢; omega
  mul_lt_mul_of_pos_left := fun {a b c} hc hab => by
    cases c <;> cases a <;> cases b <;> simp [intValMul, intValLt] at hc hab ⊢; omega

private theorem int_pow2_ne_zero (k : Nat) : (2 : Int) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_ne_zero ih (by decide)

private theorem dyadicRel_add {a₁ a₂ b₁ b₂ : Int × Nat}
    (ha : dyadicRel a₁ a₂) (hb : dyadicRel b₁ b₂) :
    dyadicRel (a₁.1 * (2 : Int) ^ b₁.2 + b₁.1 * (2 : Int) ^ a₁.2, a₁.2 + b₁.2)
      (a₂.1 * (2 : Int) ^ b₂.2 + b₂.1 * (2 : Int) ^ a₂.2, a₂.2 + b₂.2) := by
  unfold dyadicRel at ha hb ⊢
  rw [Int.add_mul, Int.add_mul, Int.pow_add, Int.pow_add]
  have h1 : a₁.1 * (2 : Int) ^ b₁.2 * ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) =
      a₂.1 * (2 : Int) ^ b₂.2 * ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) := by
    calc a₁.1 * (2 : Int) ^ b₁.2 * ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2)
        = (a₁.1 * (2 : Int) ^ a₂.2) * ((2 : Int) ^ b₁.2 * (2 : Int) ^ b₂.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((2 : Int) ^ b₁.2),
            ← Int.mul_assoc ((2 : Int) ^ a₂.2), Int.mul_comm ((2 : Int) ^ a₂.2),
            Int.mul_assoc]
      _ = (a₂.1 * (2 : Int) ^ a₁.2) * ((2 : Int) ^ b₁.2 * (2 : Int) ^ b₂.2) := by rw [ha]
      _ = a₂.1 * (2 : Int) ^ b₂.2 * ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((2 : Int) ^ a₁.2),
            Int.mul_left_comm ((2 : Int) ^ b₁.2), Int.mul_comm ((2 : Int) ^ b₁.2),
            Int.mul_left_comm ((2 : Int) ^ a₁.2) ((2 : Int) ^ b₂.2)]
  have h2 : b₁.1 * (2 : Int) ^ a₁.2 * ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2) =
      b₂.1 * (2 : Int) ^ a₂.2 * ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) := by
    calc b₁.1 * (2 : Int) ^ a₁.2 * ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2)
        = (b₁.1 * (2 : Int) ^ b₂.2) * ((2 : Int) ^ a₁.2 * (2 : Int) ^ a₂.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a₂.2) ((2 : Int) ^ b₂.2),
            Int.mul_left_comm ((2 : Int) ^ a₁.2) ((2 : Int) ^ b₂.2), ← Int.mul_assoc]
      _ = (b₂.1 * (2 : Int) ^ b₁.2) * ((2 : Int) ^ a₁.2 * (2 : Int) ^ a₂.2) := by rw [hb]
      _ = b₂.1 * (2 : Int) ^ a₂.2 * ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a₁.2) ((2 : Int) ^ a₂.2),
            Int.mul_left_comm ((2 : Int) ^ b₁.2) ((2 : Int) ^ a₂.2),
            Int.mul_comm ((2 : Int) ^ b₁.2) ((2 : Int) ^ a₁.2), ← Int.mul_assoc]
  rw [h1, h2]

private theorem dyadicRel_mul {a₁ a₂ b₁ b₂ : Int × Nat}
    (ha : dyadicRel a₁ a₂) (hb : dyadicRel b₁ b₂) :
    dyadicRel (a₁.1 * b₁.1, a₁.2 + b₁.2) (a₂.1 * b₂.1, a₂.2 + b₂.2) := by
  unfold dyadicRel at ha hb ⊢
  rw [Int.pow_add, Int.pow_add]
  calc a₁.1 * b₁.1 * ((2 : Int) ^ a₂.2 * (2 : Int) ^ b₂.2)
      = (a₁.1 * (2 : Int) ^ a₂.2) * (b₁.1 * (2 : Int) ^ b₂.2) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b₁.1 ((2 : Int) ^ a₂.2),
          ← Int.mul_assoc]
    _ = (a₂.1 * (2 : Int) ^ a₁.2) * (b₂.1 * (2 : Int) ^ b₁.2) := by rw [ha, hb]
    _ = a₂.1 * b₂.1 * ((2 : Int) ^ a₁.2 * (2 : Int) ^ b₁.2) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((2 : Int) ^ a₁.2) b₂.1,
          ← Int.mul_assoc]

private def dyadicAdd (a b : OMA.S_mo_285181.Dyadic) : OMA.S_mo_285181.Dyadic :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk dyadicRel (x.1 * (2 : Int) ^ y.2 + y.1 * (2 : Int) ^ x.2, x.2 + y.2))
      (fun _ _ hy => Quot.sound (dyadicRel_add rfl hy)) b)
    (fun _ _ hx => by
      induction b using Quot.ind with | _ y => exact Quot.sound (dyadicRel_add hx rfl)) a

private def dyadicMul (a b : OMA.S_mo_285181.Dyadic) : OMA.S_mo_285181.Dyadic :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk dyadicRel (x.1 * y.1, x.2 + y.2))
      (fun _ _ hy => Quot.sound (dyadicRel_mul rfl hy)) b)
    (fun _ _ hx => by
      induction b using Quot.ind with | _ y => exact Quot.sound (dyadicRel_mul hx rfl)) a

private def dyadicNeg : OMA.S_mo_285181.Dyadic → OMA.S_mo_285181.Dyadic :=
  Quot.lift (fun a => Quot.mk dyadicRel (-a.1, a.2))
    (fun _ _ ha => Quot.sound (by unfold dyadicRel at ha ⊢; rw [Int.neg_mul, Int.neg_mul, ha]))

private def dyadicRing : CommRingOn OMA.S_mo_285181.Dyadic where
  zero := dyadicOfInt 0
  one := dyadicOfInt 1
  add := dyadicAdd
  mul := dyadicMul
  neg := dyadicNeg
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (by
      unfold dyadicRel
      simp only [Int.pow_add, Int.add_mul]
      have h1 : x.1 * (2 : Int) ^ y.2 * (2 : Int) ^ z.2 * ((2 : Int) ^ x.2 * ((2 : Int) ^ y.2 * (2 : Int) ^ z.2)) =
          x.1 * ((2 : Int) ^ y.2 * (2 : Int) ^ z.2) * ((2 : Int) ^ x.2 * (2 : Int) ^ y.2 * (2 : Int) ^ z.2) := by
        simp only [Int.mul_assoc]
      have h2 : y.1 * (2 : Int) ^ x.2 * (2 : Int) ^ z.2 * ((2 : Int) ^ x.2 * ((2 : Int) ^ y.2 * (2 : Int) ^ z.2)) =
          y.1 * (2 : Int) ^ z.2 * (2 : Int) ^ x.2 * ((2 : Int) ^ x.2 * (2 : Int) ^ y.2 * (2 : Int) ^ z.2) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm ((2 : Int) ^ x.2) ((2 : Int) ^ z.2)]
      have h3 : z.1 * ((2 : Int) ^ x.2 * (2 : Int) ^ y.2) * ((2 : Int) ^ x.2 * ((2 : Int) ^ y.2 * (2 : Int) ^ z.2)) =
          z.1 * (2 : Int) ^ y.2 * (2 : Int) ^ x.2 * ((2 : Int) ^ x.2 * (2 : Int) ^ y.2 * (2 : Int) ^ z.2) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm ((2 : Int) ^ x.2) ((2 : Int) ^ y.2)]
      rw [h1, h2, h3, Int.add_assoc])
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (by
      unfold dyadicRel
      rw [Nat.add_comm y.2 x.2, Int.add_comm (x.1 * (2 : Int) ^ y.2)])
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (by
      unfold dyadicRel
      simp [Int.pow_zero, Int.zero_mul, Int.mul_one, Nat.zero_add])
  add_neg_cancel := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (by
      unfold dyadicRel
      simp [Int.pow_zero, Int.zero_mul, Int.mul_one, Int.neg_mul]; omega)
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (by
      unfold dyadicRel
      dsimp only
      simp only [Nat.add_assoc, Int.mul_assoc])
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (by
      unfold dyadicRel
      rw [Nat.add_comm, Int.mul_comm x.1 y.1])
  one_mul := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (by
      unfold dyadicRel
      simp [Int.one_mul, Nat.zero_add])
  left_distrib := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (by
      unfold dyadicRel
      simp only [Int.pow_add, Int.mul_add, Int.add_mul]
      have h1 : x.1 * (y.1 * (2 : Int) ^ z.2) * ((2 : Int) ^ x.2 * (2 : Int) ^ y.2 * ((2 : Int) ^ x.2 * (2 : Int) ^ z.2)) =
          x.1 * y.1 * ((2 : Int) ^ x.2 * (2 : Int) ^ z.2) * ((2 : Int) ^ x.2 * ((2 : Int) ^ y.2 * (2 : Int) ^ z.2)) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm ((2 : Int) ^ z.2) ((2 : Int) ^ x.2),
          Int.mul_left_comm ((2 : Int) ^ y.2) ((2 : Int) ^ x.2)]
      have h2 : x.1 * (z.1 * (2 : Int) ^ y.2) * ((2 : Int) ^ x.2 * (2 : Int) ^ y.2 * ((2 : Int) ^ x.2 * (2 : Int) ^ z.2)) =
          x.1 * z.1 * ((2 : Int) ^ x.2 * (2 : Int) ^ y.2) * ((2 : Int) ^ x.2 * ((2 : Int) ^ y.2 * (2 : Int) ^ z.2)) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm ((2 : Int) ^ y.2) ((2 : Int) ^ x.2),
          Int.mul_left_comm ((2 : Int) ^ y.2) ((2 : Int) ^ x.2)]
      rw [h1, h2])

private theorem dyadicOfInt_add (a b : Int) :
    dyadicRing.add (dyadicOfInt a) (dyadicOfInt b) = dyadicOfInt (a + b) :=
  Quot.sound (by unfold dyadicRel; simp [Int.pow_zero, Int.mul_one])

private theorem dyadicOfInt_mul (a b : Int) :
    dyadicRing.mul (dyadicOfInt a) (dyadicOfInt b) = dyadicOfInt (a * b) :=
  Quot.sound (by unfold dyadicRel; simp)

private theorem dyadicOfInt_neg (a : Int) :
    dyadicRing.neg (dyadicOfInt a) = dyadicOfInt (-a) :=
  Quot.sound (by unfold dyadicRel; simp)

private def dyadicZ : SubringOn dyadicRing where
  mem := fun x => ∃ a : Int, x = dyadicOfInt a
  zero_mem := ⟨0, rfl⟩
  one_mem := ⟨1, rfl⟩
  add_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, dyadicOfInt_add]⟩
  mul_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [ha, hb, dyadicOfInt_mul]⟩
  neg_mem := fun ⟨a, ha⟩ => ⟨-a, by rw [ha, dyadicOfInt_neg]⟩

private theorem dyadic_idealPow_mem_iff (n : Nat) (x : OMA.S_mo_285181.Dyadic) :
    IdealPow dyadicRing dyadicZ (GenIdeal dyadicRing dyadicZ [dyadicOfInt 2]) n x ↔
      ∃ a : Int, x = dyadicOfInt (a * (2 : Int) ^ n) := by
  constructor
  · induction n generalizing x with
    | zero =>
      rintro ⟨a, rfl⟩
      exact ⟨a, by simp [Int.pow_zero, Int.mul_one]⟩
    | succ k ih =>
      intro hx
      induction hx with
      | zero => exact ⟨0, by simp [Int.zero_mul]; rfl⟩
      | mul_mem hg hy =>
        rename_i g₀ y₀
        obtain ⟨b, rfl⟩ := ih _ hy
        have hgb : ∃ c : Int, g₀ = dyadicOfInt (c * 2) := by
          induction hg with
          | zero => exact ⟨0, by simp [Int.zero_mul]; rfl⟩
          | term u g hu hgm =>
            simp only [List.mem_singleton] at hgm
            subst hgm
            obtain ⟨c, rfl⟩ := hu
            exact ⟨c, dyadicOfInt_mul c 2⟩
          | add _ _ ih1 ih2 =>
            obtain ⟨c₁, hc₁⟩ := ih1
            obtain ⟨c₂, hc₂⟩ := ih2
            exact ⟨c₁ + c₂, by rw [hc₁, hc₂, dyadicOfInt_add, Int.add_mul]⟩
          | neg _ ihg =>
            obtain ⟨c, hc⟩ := ihg
            exact ⟨-c, by rw [hc, dyadicOfInt_neg, Int.neg_mul]⟩
        obtain ⟨c, hc⟩ := hgb
        rw [hc, dyadicOfInt_mul]
        refine ⟨c * b, ?_⟩
        congr 1
        rw [Int.pow_succ]
        rw [Int.mul_assoc, Int.mul_left_comm (2 : Int) b, ← Int.mul_assoc, Int.mul_comm (2 : Int)]
      | add_mem _ _ ih1 ih2 =>
        obtain ⟨a₁, ha₁⟩ := ih1
        obtain ⟨a₂, ha₂⟩ := ih2
        exact ⟨a₁ + a₂, by rw [ha₁, ha₂, dyadicOfInt_add, Int.add_mul]⟩
      | neg_mem _ ihx =>
        obtain ⟨a, ha⟩ := ihx
        exact ⟨-a, by rw [ha, dyadicOfInt_neg, Int.neg_mul]⟩
  · rintro ⟨a, rfl⟩
    induction n generalizing a with
    | zero => exact ⟨a, by simp [Int.pow_zero, Int.mul_one]⟩
    | succ k ih =>
      have h2I : GenIdeal dyadicRing dyadicZ [dyadicOfInt 2] (dyadicOfInt 2) := by
        have hmul12 : dyadicRing.mul (dyadicOfInt 1) (dyadicOfInt 2) = dyadicOfInt 2 := by
          rw [dyadicOfInt_mul]; rfl
        have hterm : GenIdeal dyadicRing dyadicZ [dyadicOfInt 2]
            (dyadicRing.mul (dyadicOfInt 1) (dyadicOfInt 2)) :=
          GenIdeal.term (dyadicOfInt 1) (dyadicOfInt 2) ⟨1, rfl⟩ (by simp)
        rwa [hmul12] at hterm
      have heq : dyadicOfInt (a * (2 : Int) ^ (k + 1)) =
          dyadicRing.mul (dyadicOfInt 2) (dyadicOfInt (a * (2 : Int) ^ k)) := by
        rw [dyadicOfInt_mul, Int.pow_succ, Int.mul_comm (2 : Int), Int.mul_assoc]
      rw [heq]
      exact IdealProd.mul_mem h2I (ih a)

private def padic2Nat (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + padic2Nat (n / 2)
  else 0
termination_by n

private theorem padic2Nat_two_mul {n : Nat} (hn : n ≠ 0) :
    padic2Nat (2 * n) = 1 + padic2Nat n := by
  conv => lhs; unfold padic2Nat
  have h2n : 2 * n ≠ 0 := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [h2n, hmod, hdiv]

private theorem padic2Nat_one : padic2Nat 1 = 0 := by
  unfold padic2Nat; simp

private theorem nat_pow2_ne_zero (k : Nat) : 2 ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_ne_zero ih (by decide)

private theorem padic2Nat_two : padic2Nat 2 = 1 := by
  have h : padic2Nat (2 * 1) = 1 + padic2Nat 1 := padic2Nat_two_mul (by decide)
  rw [padic2Nat_one] at h; exact h

private theorem padic2Nat_pow2 (k : Nat) : padic2Nat (2 ^ k) = k := by
  induction k with
  | zero => exact padic2Nat_one
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hnz : 2 ^ m ≠ 0 := nat_pow2_ne_zero _
    rw [hpow, padic2Nat_two_mul hnz, ih]
    omega

private theorem padic2Nat_mul : ∀ {a b : Nat}, a ≠ 0 → b ≠ 0 →
    padic2Nat (a * b) = padic2Nat a + padic2Nat b := by
  intro a b
  have hstrong : ∀ s : Nat, ∀ a b : Nat, a + b ≤ s → a ≠ 0 → b ≠ 0 →
      padic2Nat (a * b) = padic2Nat a + padic2Nat b := by
    intro s
    induction s with
    | zero => intro a b hs ha _; omega
    | succ s ih =>
      intro a b hs ha hb
      by_cases ha2 : a % 2 = 0
      · have ha' : a / 2 ≠ 0 := by omega
        have haeq : a = 2 * (a / 2) := by omega
        have hmul : a * b = 2 * ((a / 2) * b) := by
          conv => lhs; rw [haeq]
          rw [Nat.mul_assoc]
        rw [hmul, padic2Nat_two_mul (Nat.mul_ne_zero ha' hb),
          ih (a / 2) b (by omega) ha' hb]
        conv => rhs; rw [haeq, padic2Nat_two_mul ha']
        omega
      · by_cases hb2 : b % 2 = 0
        · have hb' : b / 2 ≠ 0 := by omega
          have hmul : a * b = 2 * (a * (b / 2)) := by
            have hbeq : b = 2 * (b / 2) := by omega
            conv => lhs; rw [hbeq]
            rw [Nat.mul_left_comm]
          have hbeq : b = 2 * (b / 2) := by omega
          rw [hmul, padic2Nat_two_mul (Nat.mul_ne_zero ha hb'),
            ih a (b / 2) (by omega) ha hb']
          conv => rhs; rw [hbeq, padic2Nat_two_mul hb']
          omega
        · have hab_mod : (a * b) % 2 = 1 := by
            have ha1 : a % 2 = 1 := by omega
            have hb1 : b % 2 = 1 := by omega
            rw [Nat.mul_mod, ha1, hb1]
          have hab_nz : a * b ≠ 0 := Nat.mul_ne_zero ha hb
          have h1 : padic2Nat (a * b) = 0 := by
            unfold padic2Nat; simp [hab_nz, hab_mod]
          have h2 : padic2Nat a = 0 := by unfold padic2Nat; simp [ha, ha2]
          have h3 : padic2Nat b = 0 := by unfold padic2Nat; simp [hb, hb2]
          rw [h1, h2, h3]
  exact hstrong (a + b) a b (Nat.le_refl _)

private theorem pow2_dvd_padic2Nat : ∀ (n : Nat), 2 ^ padic2Nat n ∣ n := by
  intro n
  have hstrong : ∀ s n : Nat, n ≤ s → 2 ^ padic2Nat n ∣ n := by
    intro s
    induction s with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      rw [hn0]
      exact Nat.dvd_zero _
    | succ s ih =>
      intro n hn
      by_cases h0 : n = 0
      · subst h0; exact Nat.dvd_zero _
      · by_cases h2 : n % 2 = 0
        · have hn' : n / 2 ≤ s := by omega
          have hne' : n / 2 ≠ 0 := by omega
          have hneq : n = 2 * (n / 2) := by omega
          have hstep : 2 ^ padic2Nat n = 2 * 2 ^ padic2Nat (n / 2) := by
            conv => lhs; rw [hneq, padic2Nat_two_mul hne']
            rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          rw [hstep]
          obtain ⟨q, hq⟩ := ih (n / 2) hn'
          exact ⟨q, by conv => lhs; rw [hneq]; rw [hq, ← Nat.mul_assoc]⟩
        · have h0' : padic2Nat n = 0 := by unfold padic2Nat; simp [h0, h2]
          rw [h0', Nat.pow_zero]
          exact Nat.one_dvd n
  exact hstrong n n (Nat.le_refl n)

private theorem le_padic2Nat_of_pow2_dvd {k n : Nat} (hn : n ≠ 0) (hdvd : 2 ^ k ∣ n) :
    k ≤ padic2Nat n := by
  obtain ⟨q, hq⟩ := hdvd
  have hqnz : q ≠ 0 := by
    intro h0; subst h0; simp at hq; exact hn hq
  rw [hq, padic2Nat_mul (nat_pow2_ne_zero _) hqnz, padic2Nat_pow2]
  omega

private def rawDyadicVal2 (x : Int × Nat) : IntVal :=
  if x.1 = 0 then none else some ((padic2Nat x.1.natAbs : Int) - (x.2 : Int))

private theorem rawDyadicVal2_respects {x y : Int × Nat} (h : dyadicRel x y) :
    rawDyadicVal2 x = rawDyadicVal2 y := by
  unfold dyadicRel at h
  unfold rawDyadicVal2
  by_cases hx : x.1 = 0
  · have hy : y.1 = 0 := by
      rw [hx, Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h.symm with hy0 | hp0
      · exact hy0
      · exact absurd hp0 (int_pow2_ne_zero x.2)
    simp [hx, hy]
  · have hy : y.1 ≠ 0 := by
      intro hy0
      rw [hy0, Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h with hx0 | hp0
      · exact hx hx0
      · exact absurd hp0 (int_pow2_ne_zero y.2)
    simp only [hx, hy, ↓reduceIte]
    congr 1
    have habs : (x.1 * (2 : Int) ^ y.2).natAbs = (y.1 * (2 : Int) ^ x.2).natAbs :=
      congrArg Int.natAbs h
    have hpowAbs : ∀ m : Nat, ((2 : Int) ^ m).natAbs = 2 ^ m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]; rfl
    rw [Int.natAbs_mul, Int.natAbs_mul, hpowAbs y.2, hpowAbs x.2] at habs
    have h1 := congrArg padic2Nat habs
    have hxnz : x.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
    have hynz : y.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
    rw [padic2Nat_mul hxnz (nat_pow2_ne_zero _),
      padic2Nat_mul hynz (nat_pow2_ne_zero _),
      padic2Nat_pow2, padic2Nat_pow2] at h1
    omega

private def dyadicVal2Fun : OMA.S_mo_285181.Dyadic → IntVal :=
  Quot.lift rawDyadicVal2 (fun _ _ h => rawDyadicVal2_respects h)

private theorem int_pow2_dvd_add {m : Nat} {a b : Int}
    (ha : 2 ^ m ∣ a.natAbs) (hb : 2 ^ m ∣ b.natAbs) : 2 ^ m ∣ (a + b).natAbs := by
  have haI : ((2 ^ m : Nat) : Int) ∣ a := Int.ofNat_dvd_left.mpr ha
  have hbI : ((2 ^ m : Nat) : Int) ∣ b := Int.ofNat_dvd_left.mpr hb
  exact Int.ofNat_dvd_left.mp (Int.dvd_add haI hbI)

private def dyadicVal2 : ValuationOn dyadicRing intValMonoid where
  val := dyadicVal2Fun
  map_zero := by change rawDyadicVal2 (0, 0) = none; simp [rawDyadicVal2]
  map_one := by change rawDyadicVal2 (1, 0) = some 0; simp [rawDyadicVal2, padic2Nat_one]
  map_mul := fun a b => by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
      dsimp only [dyadicVal2Fun, dyadicRing, intValMonoid, dyadicMul]
      unfold rawDyadicVal2
      by_cases hx : x.1 = 0
      · simp [hx, Int.zero_mul, intValMul]
      · by_cases hy : y.1 = 0
        · simp [hx, hy, Int.mul_zero, intValMul]
        · have hxy : x.1 * y.1 ≠ 0 := Int.mul_ne_zero hx hy
          simp only [hx, hy, hxy, ↓reduceIte, intValMul]
          congr 1
          rw [Int.natAbs_mul, padic2Nat_mul (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)]
          omega
  map_add_le := fun a b => by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
      dsimp only [dyadicVal2Fun, dyadicRing, intValMonoid, dyadicAdd]
      unfold rawDyadicVal2
      by_cases hsum : x.1 * (2 : Int) ^ y.2 + y.1 * (2 : Int) ^ x.2 = 0
      · simp [hsum, intValLe]
      · by_cases hx : x.1 = 0
        · have hy : y.1 ≠ 0 := by
            intro hy0; apply hsum; simp [hx, hy0]
          have hsum' : y.1 * (2 : Int) ^ x.2 ≠ 0 := by
            intro h0; apply hsum; rw [hx, Int.zero_mul, Int.zero_add]; exact h0
          right
          simp only [hx, hy, Int.zero_mul, Int.zero_add, hsum', ↓reduceIte, intValLe]
          have hpowAbs : ((2 : Int) ^ x.2).natAbs = 2 ^ x.2 := by
            induction x.2 with
            | zero => rfl
            | succ k ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]; rfl
          rw [Int.natAbs_mul, hpowAbs, padic2Nat_mul (Int.natAbs_ne_zero.mpr hy)
            (nat_pow2_ne_zero _), padic2Nat_pow2]
          omega
        · by_cases hy : y.1 = 0
          · have hsum' : x.1 * (2 : Int) ^ y.2 ≠ 0 := by
              intro h0; apply hsum; rw [hy, Int.zero_mul, Int.add_zero]; exact h0
            left
            simp only [hx, hy, Int.zero_mul, Int.add_zero, hsum', ↓reduceIte, intValLe]
            have hpowAbs : ((2 : Int) ^ y.2).natAbs = 2 ^ y.2 := by
              induction y.2 with
              | zero => rfl
              | succ k ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]; rfl
            rw [Int.natAbs_mul, hpowAbs, padic2Nat_mul (Int.natAbs_ne_zero.mpr hx)
              (nat_pow2_ne_zero _), padic2Nat_pow2]
            omega
          · simp only [hsum, hx, hy, ↓reduceIte, intValLe]
            let v1 := padic2Nat x.1.natAbs + y.2
            let v2 := padic2Nat y.1.natAbs + x.2
            let m := Nat.min v1 v2
            have hpowAbs : ∀ k : Nat, ((2 : Int) ^ k).natAbs = 2 ^ k := by
              intro k
              induction k with
              | zero => rfl
              | succ j ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]; rfl
            have hd1 : 2 ^ m ∣ (x.1 * (2 : Int) ^ y.2).natAbs := by
              rw [Int.natAbs_mul, hpowAbs y.2]
              have h1 : 2 ^ v1 ∣ x.1.natAbs * 2 ^ y.2 := by
                dsimp [v1]
                rw [Nat.pow_add]
                exact Nat.mul_dvd_mul_right (pow2_dvd_padic2Nat x.1.natAbs) (2 ^ y.2)
              exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left v1 v2)) h1
            have hd2 : 2 ^ m ∣ (y.1 * (2 : Int) ^ x.2).natAbs := by
              rw [Int.natAbs_mul, hpowAbs x.2]
              have h2 : 2 ^ v2 ∣ y.1.natAbs * 2 ^ x.2 := by
                dsimp [v2]
                rw [Nat.pow_add]
                exact Nat.mul_dvd_mul_right (pow2_dvd_padic2Nat y.1.natAbs) (2 ^ x.2)
              exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right v1 v2)) h2
            have hle := le_padic2Nat_of_pow2_dvd (Int.natAbs_ne_zero.mpr hsum)
              (int_pow2_dvd_add hd1 hd2)
            by_cases hcmp : v1 ≤ v2
            · left
              have hm : m = v1 := Nat.min_eq_left hcmp
              rw [hm] at hle
              dsimp [v1] at hle
              omega
            · right
              have hm : m = v2 := Nat.min_eq_right (by omega)
              rw [hm] at hle
              dsimp [v2] at hle
              omega

private theorem pillar4_part3 :
    ∃ (R : CommRingOn OMA.S_mo_285181.Dyadic) (T : TopologicalRingOn R)
      (H : HuberRingOn R T) (M : ValMonoidOn IntVal) (v : ValuationOn R M),
      R.mul (dyadicOfInt 2) dyadicHalf = R.one ∧
      (∀ x, H.A₀.mem x ↔ ∃ a : Int, x = dyadicOfInt a) ∧
      H.gens = [dyadicOfInt 2] ∧
      InSpa T H.A₀ v ∧
      M.lt (v.val (dyadicOfInt 2)) M.one ∧
      M.lt M.one (v.val dyadicHalf) := by
  let gensD : List OMA.S_mo_285181.Dyadic := [dyadicOfInt 2]
  have hgensD : ∀ g, g ∈ gensD → dyadicZ.mem g := by
    intro g hg; simp only [gensD, List.mem_singleton] at hg; subst hg; exact ⟨2, rfl⟩
  let I_D := GenIdeal dyadicRing dyadicZ gensD
  let T_D : TopologicalRingOn dyadicRing := {
    IsNbhdZero := fun U => ∃ n : Nat, ∀ x, IdealPow dyadicRing dyadicZ I_D n x → U x
    nbhd_univ := ⟨0, fun _ _ => trivial⟩
    nbhd_zero := fun _ ⟨n, hn⟩ => hn _ (idealPow_zero_mem dyadicRing dyadicZ I_D n)
    nbhd_upward := fun _ _ ⟨n, hn⟩ hsub => ⟨n, fun x hx => hsub x (hn x hx)⟩
    nbhd_inter := fun _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ =>
      ⟨Nat.max n₁ n₂, fun x hx =>
        ⟨h₁ x (idealPow_anti dyadicRing dyadicZ gensD hgensD (Nat.le_max_left n₁ n₂) hx),
         h₂ x (idealPow_anti dyadicRing dyadicZ gensD hgensD (Nat.le_max_right n₁ n₂) hx)⟩⟩
    nbhd_add := fun _ ⟨n, hn⟩ =>
      ⟨IdealPow dyadicRing dyadicZ I_D n, ⟨n, fun _ h => h⟩,
       fun x y hx hy => hn _ (idealPow_add_mem dyadicRing dyadicZ I_D n hx hy)⟩
    nbhd_neg := fun _ ⟨n, hn⟩ =>
      ⟨IdealPow dyadicRing dyadicZ I_D n, ⟨n, fun _ h => h⟩,
       fun x hx => hn _ (idealPow_neg_mem dyadicRing dyadicZ I_D n hx)⟩
    nbhd_mul := fun _ ⟨n, hn⟩ =>
      ⟨IdealPow dyadicRing dyadicZ I_D n, ⟨n, fun _ h => h⟩,
       fun x y hx hy => hn _ (idealPow_anti dyadicRing dyadicZ gensD hgensD (Nat.le_add_right n n)
         (idealPow_mul_pow dyadicRing dyadicZ gensD n n hx hy))⟩
    nbhd_smul := fun a _ ⟨n, hn⟩ => by
      induction a using Quot.ind with
      | _ p =>
      refine ⟨IdealPow dyadicRing dyadicZ I_D (n + p.2), ⟨n + p.2, fun _ h => h⟩, fun x hx => ?_⟩
      apply hn
      obtain ⟨c, rfl⟩ := (dyadic_idealPow_mem_iff (n + p.2) x).mp hx
      apply (dyadic_idealPow_mem_iff n _).mpr
      refine ⟨p.1 * c, ?_⟩
      apply Quot.sound
      unfold dyadicRel
      simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.pow_add]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm c ((2 : Int) ^ n)]
  }
  let H_D : HuberRingOn dyadicRing T_D := {
    A₀ := dyadicZ
    A₀_open := ⟨0, fun _ h => h⟩
    gens := gensD
    gens_mem := hgensD
    basis_iff := fun _ => Iff.rfl
  }
  have hv_le : ∀ a, H_D.A₀.mem a → intValMonoid.le (dyadicVal2.val a) intValMonoid.one := by
    rintro _ ⟨a, rfl⟩
    dsimp only [dyadicVal2, dyadicVal2Fun, dyadicOfInt, intValMonoid]
    unfold rawDyadicVal2
    split
    · trivial
    · simp only [intValLe]; omega
  have hv2 : dyadicVal2.val (dyadicOfInt 2) = some 1 := by
    dsimp only [dyadicVal2, dyadicVal2Fun, dyadicOfInt]
    show rawDyadicVal2 (2, 0) = some 1
    simp [rawDyadicVal2, padic2Nat_two]
  have hv_half : dyadicVal2.val dyadicHalf = some (-1) := by
    dsimp only [dyadicVal2, dyadicVal2Fun, dyadicHalf]
    show rawDyadicVal2 (1, 1) = some (-1)
    simp [rawDyadicVal2, padic2Nat_one]
  have hcont : IsContinuousVal T_D dyadicVal2 := by
    apply (pillar1_proof dyadicRing T_D H_D).2.2.2 intValMonoid dyadicVal2 hv_le
    intro g hg γ hγ
    simp only [H_D, gensD, List.mem_singleton] at hg
    subst hg
    rw [hv2]
    cases γ with
    | none => cases hγ
    | some m =>
      have hpow : ∀ N : Nat, monPow intValMonoid (some 1) N = some (N : Int) := by
        intro N
        induction N with
        | zero => rfl
        | succ k ih =>
          unfold monPow
          rw [ih]
          simp only [intValMonoid, intValMul]
          congr 1; omega
      refine ⟨m.toNat + 1, ?_⟩
      rw [hpow]
      change m < ((m.toNat + 1 : Nat) : Int)
      omega
  refine ⟨dyadicRing, T_D, H_D, intValMonoid, dyadicVal2, ?_, fun _ => Iff.rfl, rfl,
    ⟨hcont, hv_le⟩, ?_, ?_⟩
  · apply Quot.sound
    unfold dyadicRel
    decide
  · rw [hv2]; change (0 : Int) < 1; decide
  · rw [hv_half]; change (-1 : Int) < 0; decide

private theorem pillar4_proof :
    (∀ {α : Type} (R : CommRingOn α) (T : TopologicalRingOn R)
        (_H : HuberRingOn R T) (Aplus : SubringOn R)
        (ts₁ ts₂ : List α) (s₁ s₂ : α),
        s₁ ∈ ts₁ → s₂ ∈ ts₂ →
        T.IsNbhdZero (GenIdeal R (univSubring R) ts₁) →
        T.IsNbhdZero (GenIdeal R (univSubring R) ts₂) →
        T.IsNbhdZero (GenIdeal R (univSubring R) (listProd R ts₁ ts₂)) ∧
        (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
          (InRationalSubset T Aplus ts₁ s₁ v ∧ InRationalSubset T Aplus ts₂ s₂ v) ↔
          InRationalSubset T Aplus (listProd R ts₁ ts₂) (R.mul s₁ s₂) v)) ∧
     (∀ {α β : Type} (R : CommRingOn α) (S : CommRingOn β)
        (T : TopologicalRingOn R) (H : HuberRingOn R T)
        (ι : RingHomOn R S) (ws : List β),
        (∀ x : β, ∃ n : Nat, ∀ y : α,
          IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n y →
          (adjoinSubring ι H.A₀ ws).mem (S.mul (ι.toFun y) x)) →
        ∃ (T_S : TopologicalRingOn S) (H_S : HuberRingOn S T_S),
          H_S.A₀ = adjoinSubring ι H.A₀ ws ∧
          H_S.gens = H.gens.map ι.toFun ∧
          IsContinuousHom T T_S ι) ∧
     (∃ (R : CommRingOn OMA.S_mo_285181.Dyadic) (T : TopologicalRingOn R)
        (H : HuberRingOn R T) (M : ValMonoidOn IntVal) (v : ValuationOn R M),
        R.mul (dyadicOfInt 2) dyadicHalf = R.one ∧
        (∀ x, H.A₀.mem x ↔ ∃ a : Int, x = dyadicOfInt a) ∧
        H.gens = [dyadicOfInt 2] ∧
        InSpa T H.A₀ v ∧
        M.lt (v.val (dyadicOfInt 2)) M.one ∧
        M.lt M.one (v.val dyadicHalf)) :=
  ⟨pillar4_part1, pillar4_part2, pillar4_part3⟩

/-! ## Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_285181.main :=
  ⟨pillar1_proof, pillar2_proof, pillar3_proof, pillar4_proof⟩
