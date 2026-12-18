import OMAStatements.S_mo_323241

namespace OMA.S_mo_323241

/-! ## Part 1: Strict Partial Order, Well-Foundedness, Rank Properties, Universality & Interpretability -/

private lemma provLt_wf (T : OrdinalTheory) : WellFounded T.provLt :=
  (InvImage.wf T.val wellFounded_lt).mono fun _ _ h => T.sound h

private lemma provLt_irrefl (T : OrdinalTheory) (φ : T.Form) : ¬ T.provLt φ φ :=
  fun h => lt_irrefl (T.val φ) (T.sound h)

private lemma provLt_asymm (T : OrdinalTheory) (φ ψ : T.Form)
    (h1 : T.provLt φ ψ) : ¬ T.provLt ψ φ :=
  fun h2 => lt_asymm (T.sound h1) (T.sound h2)

private lemma acc_rank_eq_ordRank (T : OrdinalTheory) (φ : T.Form)
    (h : Acc T.provLt φ) : h.rank = ordRank T φ := by
  unfold ordRank
  have heq : h = (provLt_wf T).apply φ := Subsingleton.elim _ _
  rw [heq]

private lemma ordRank_eq (T : OrdinalTheory) (φ : T.Form) :
    ordRank T φ = ⨆ ψ : {ψ : T.Form // T.provLt ψ φ}, Order.succ (ordRank T ψ.1) := by
  unfold ordRank
  rw [Acc.rank_eq]

private lemma ordRank_lt_of_provLt (T : OrdinalTheory) {ψ φ : T.Form}
    (h : T.provLt ψ φ) : ordRank T ψ < ordRank T φ := by
  have hlt := Acc.rank_lt_of_rel ((provLt_wf T).apply φ) h
  rwa [acc_rank_eq_ordRank T ψ _, acc_rank_eq_ordRank T φ _] at hlt

private lemma ordRank_le_val (T : OrdinalTheory) (φ : T.Form) :
    ordRank T φ ≤ T.val φ := by
  refine (provLt_wf T).induction (C := fun x => ordRank T x ≤ T.val x) φ fun x ih => ?_
  rw [ordRank_eq]
  refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
  exact Order.succ_le_of_lt ((ih y hy).trans_lt (T.sound hy))

private lemma ordRank_downward (T : OrdinalTheory) (φ : T.Form) (α : Ordinal)
    (hα : α ≤ ordRank T φ) : ∃ ψ : T.Form, ordRank T ψ = α := by
  have hα' : α ≤ ((provLt_wf T).apply φ).rank := by
    rwa [acc_rank_eq_ordRank T φ _]
  rcases Acc.mem_range_rank_of_le ((provLt_wf T).apply φ) hα' with ⟨ψ, hacc, heq⟩
  exact ⟨ψ, (acc_rank_eq_ordRank T ψ hacc).symm.trans heq⟩

private lemma ordRank_universal (T : OrdinalTheory) (N : Type) (r : N → N → Prop)
    (hwf : WellFounded r) (ι : N → T.Form)
    (hι : ∀ a b : N, r a b → T.provLt (ι a) (ι b)) (a : N) :
    (hwf.apply a).rank ≤ ordRank T (ι a) := by
  refine hwf.induction (C := fun x => (hwf.apply x).rank ≤ ordRank T (ι x)) a fun x ih => ?_
  rw [(hwf.apply x).rank_eq]
  refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
  have heq : ((hwf.apply x).inv hy).rank = (hwf.apply y).rank := by
    have hsub : (hwf.apply x).inv hy = hwf.apply y := Subsingleton.elim _ _
    rw [hsub]
  rw [heq]
  exact Order.succ_le_of_lt ((ih y hy).trans_lt (ordRank_lt_of_provLt T (hι y x hy)))

private lemma ordRank_mono_interp (T₁ T₂ : OrdinalTheory) (F : T₁.Form → T₂.Form)
    (hF : IsOrderPreservingInterp T₁ T₂ F) (φ : T₁.Form) :
    ordRank T₁ φ ≤ ordRank T₂ (F φ) := by
  have h := ordRank_universal T₂ T₁.Form T₁.provLt (provLt_wf T₁) F hF φ
  rwa [acc_rank_eq_ordRank T₁ φ _] at h

private lemma ordRank_eq_initial_interp (T₁ T₂ : OrdinalTheory) (F : T₁.Form → T₂.Form)
    (hF : IsInitialInterp T₁ T₂ F) (φ : T₁.Form) :
    ordRank T₁ φ = ordRank T₂ (F φ) := by
  refine le_antisymm (ordRank_mono_interp T₁ T₂ F hF.1 φ) ?_
  refine (provLt_wf T₁).induction (C := fun x => ordRank T₂ (F x) ≤ ordRank T₁ x) φ fun x ih => ?_
  rw [ordRank_eq T₂ (F x)]
  refine Ordinal.iSup_le fun ⟨y₂, hy₂⟩ => ?_
  rcases hF.2 x y₂ hy₂ with ⟨y₁, hy₁, rfl⟩
  exact Order.succ_le_of_lt ((ih y₁ hy₁).trans_lt (ordRank_lt_of_provLt T₁ hy₁))

/-! ## Part 2: Countability Bound and Fundamental-Sequence Limit/Overshoot Theorem -/

private lemma ordRank_iSup_lt_omega1 (T : OrdinalTheory) (hc : Countable T.Form) :
    (⨆ φ : T.Form, Order.succ (ordRank T φ)) < (Cardinal.aleph 1).ord := by
  set S : Ordinal := ⨆ φ : T.Form, Order.succ (ordRank T φ)
  have hsub : Set.Iio S ⊆ Set.range (ordRank T) := by
    intro α hα
    rw [Set.mem_Iio, Ordinal.lt_iSup_iff] at hα
    rcases hα with ⟨φ, hφ⟩
    rw [Order.lt_succ_iff] at hφ
    exact ordRank_downward T φ α hφ
  have hrange_ct : (Set.range (ordRank T)).Countable := Set.countable_range (ordRank T)
  have hIio_ct : (Set.Iio S).Countable := hrange_ct.mono hsub
  have : Countable (Set.Iio S) := Set.countable_coe_iff.mpr hIio_ct
  have hcard_le : S.card ≤ Cardinal.aleph0 := by
    rw [← Cardinal.lift_le.{1}, ← Cardinal.mk_Iio_ordinal S, Cardinal.lift_aleph0]
    exact Cardinal.mk_le_aleph0
  rw [Cardinal.lt_ord]
  have haleph : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact hcard_le.trans_lt haleph

private lemma part2_countable_bound (T : OrdinalTheory) (hc : Countable T.Form) :
    (∀ φ : T.Form, ordRank T φ < (Cardinal.aleph 1).ord) ∧
    (⨆ φ : T.Form, Order.succ (ordRank T φ)) < (Cardinal.aleph 1).ord := by
  have hsup := ordRank_iSup_lt_omega1 T hc
  refine ⟨fun φ => ?_, hsup⟩
  have hle : ordRank T φ < ⨆ ψ : T.Form, Order.succ (ordRank T ψ) :=
    (Order.lt_succ (ordRank T φ)).trans_le (Ordinal.le_iSup (fun ψ => Order.succ (ordRank T ψ)) φ)
  exact hle.trans hsup

private lemma part2_fund_seq (T : OrdinalTheory) (s : ℕ → T.Form) (φ : T.Form)
    (_hs_inc : ∀ n : ℕ, T.provLt (s n) (s (n + 1)))
    (hs_lt : ∀ n : ℕ, T.provLt (s n) φ) :
    (⨆ n : ℕ, Order.succ (ordRank T (s n))) ≤ ordRank T φ ∧
    ((∀ ψ : T.Form, T.provLt ψ φ → ∃ n : ℕ, T.provLt ψ (s n)) →
      ordRank T φ = ⨆ n : ℕ, ordRank T (s n)) := by
  constructor
  · exact Ordinal.iSup_le fun n => Order.succ_le_of_lt (ordRank_lt_of_provLt T (hs_lt n))
  · intro hcof
    refine le_antisymm ?_ ?_
    · rw [ordRank_eq]
      refine Ordinal.iSup_le fun ⟨ψ, hψ⟩ => ?_
      rcases hcof ψ hψ with ⟨n, hψn⟩
      exact (Order.succ_le_of_lt (ordRank_lt_of_provLt T hψn)).trans
        (Ordinal.le_iSup (fun k => ordRank T (s k)) n)
    · exact Ordinal.iSup_le fun n => le_of_lt (ordRank_lt_of_provLt T (hs_lt n))

/-! ## Part 3: Sigma_1-Spectrum Incompleteness Obstruction (Rathjen-Möllerfeld / Rucker) -/

private lemma rank_ge_of_mono_below (T : OrdinalTheory) (β : Ordinal)
    (rep : {α : Ordinal // α < β} → T.Form) (α₀ : {α : Ordinal // α < β})
    (hmono : ∀ γ₁ γ₂ : {γ : Ordinal // γ < β}, γ₁.1 < γ₂.1 → γ₂.1 ≤ α₀.1 →
      T.provLt (rep γ₁) (rep γ₂)) :
    ∀ γ : {γ : Ordinal // γ < β}, γ.1 ≤ α₀.1 → γ.1 ≤ ordRank T (rep γ) := by
  intro γ hγle
  have hmain : ∀ x : Ordinal, ∀ hx : x < β, x ≤ α₀.1 → x ≤ ordRank T (rep ⟨x, hx⟩) := by
    intro x
    refine wellFounded_lt.induction
      (C := fun a => ∀ haβ : a < β, a ≤ α₀.1 → a ≤ ordRank T (rep ⟨a, haβ⟩)) x
      fun a ih haβ ha_le => ?_
    by_contra hlt
    push Not at hlt
    have hrβ : ordRank T (rep ⟨a, haβ⟩) < β := hlt.trans haβ
    have hr_le : ordRank T (rep ⟨a, haβ⟩) ≤ α₀.1 := (le_of_lt hlt).trans ha_le
    have hge := ih (ordRank T (rep ⟨a, haβ⟩)) hlt hrβ hr_le
    have hprov : T.provLt (rep ⟨ordRank T (rep ⟨a, haβ⟩), hrβ⟩) (rep ⟨a, haβ⟩) :=
      hmono ⟨ordRank T (rep ⟨a, haβ⟩), hrβ⟩ ⟨a, haβ⟩ hlt ha_le
    have hstrict := ordRank_lt_of_provLt T hprov
    exact lt_irrefl _ (hge.trans_lt hstrict)
  exact hmain γ.1 γ.2 hγle

private lemma part3_spectrum_obstruction (T : OrdinalTheory) (β : Ordinal)
    (rep : {α : Ordinal // α < β} → T.Form) (hdefs : HasDefsBelow T β rep) :
    ((∀ α₁ α₂ : {α : Ordinal // α < β}, α₁.1 < α₂.1 → T.provLt (rep α₁) (rep α₂)) →
      (∀ α : {α : Ordinal // α < β}, ordRank T (rep α) = α.1) ∧
      β ≤ ⨆ φ : T.Form, Order.succ (ordRank T φ)) ∧
    ((⨆ φ : T.Form, Order.succ (ordRank T φ)) < β →
      ∃ α₁ α₂ : {α : Ordinal // α < β},
        T.val (rep α₁) < T.val (rep α₂) ∧ ¬ T.provLt (rep α₁) (rep α₂)) ∧
    (Countable T.Form → (Cardinal.aleph 1).ord ≤ β →
      ∃ α₁ α₂ : {α : Ordinal // α < β},
        T.val (rep α₁) < T.val (rep α₂) ∧ ¬ T.provLt (rep α₁) (rep α₂)) ∧
    (∀ α : {α : Ordinal // α < β}, ordRank T (rep α) < α.1 →
      ∃ γ₁ γ₂ : {γ : Ordinal // γ < β},
        γ₁.1 < γ₂.1 ∧ γ₂.1 ≤ α.1 ∧
        T.val (rep γ₁) < T.val (rep γ₂) ∧ ¬ T.provLt (rep γ₁) (rep γ₂)) := by
  have h3a :
      (∀ α₁ α₂ : {α : Ordinal // α < β}, α₁.1 < α₂.1 → T.provLt (rep α₁) (rep α₂)) →
        (∀ α : {α : Ordinal // α < β}, ordRank T (rep α) = α.1) ∧
        β ≤ ⨆ φ : T.Form, Order.succ (ordRank T φ) := by
    intro hmono
    have heq : ∀ α : {α : Ordinal // α < β}, ordRank T (rep α) = α.1 := fun α => by
      have hge := rank_ge_of_mono_below T β rep α (fun γ₁ γ₂ hlt _ => hmono γ₁ γ₂ hlt) α le_rfl
      have hle : ordRank T (rep α) ≤ α.1 := by
        simpa [hdefs α] using ordRank_le_val T (rep α)
      exact le_antisymm hle hge
    refine ⟨heq, ?_⟩
    by_contra hlt
    push Not at hlt
    let α : {α : Ordinal // α < β} := ⟨⨆ φ : T.Form, Order.succ (ordRank T φ), hlt⟩
    have h1 : α.1 = ordRank T (rep α) := (heq α).symm
    have h2 : ordRank T (rep α) < ⨆ φ : T.Form, Order.succ (ordRank T φ) :=
      (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun φ => Order.succ (ordRank T φ)) (rep α))
    exact lt_irrefl _ (h1.trans_lt h2)
  have h3b :
      (⨆ φ : T.Form, Order.succ (ordRank T φ)) < β →
        ∃ α₁ α₂ : {α : Ordinal // α < β},
          T.val (rep α₁) < T.val (rep α₂) ∧ ¬ T.provLt (rep α₁) (rep α₂) := by
    intro hlt
    by_contra hall
    push Not at hall
    have hmono : ∀ α₁ α₂ : {α : Ordinal // α < β}, α₁.1 < α₂.1 → T.provLt (rep α₁) (rep α₂) := by
      intro α₁ α₂ h12
      exact hall α₁ α₂ (by simpa [hdefs α₁, hdefs α₂] using h12)
    exact lt_irrefl _ (hlt.trans_le (h3a hmono).2)
  refine ⟨h3a, h3b, ?_, ?_⟩
  · intro hc hle
    exact h3b ((ordRank_iSup_lt_omega1 T hc).trans_le hle)
  · intro α hunder
    by_contra hall
    push Not at hall
    have hmono : ∀ γ₁ γ₂ : {γ : Ordinal // γ < β}, γ₁.1 < γ₂.1 → γ₂.1 ≤ α.1 →
        T.provLt (rep γ₁) (rep γ₂) := by
      intro γ₁ γ₂ h12 h2α
      exact hall γ₁ γ₂ h12 h2α (by simpa [hdefs γ₁, hdefs γ₂] using h12)
    have hge := rank_ge_of_mono_below T β rep α hmono α le_rfl
    exact lt_irrefl _ (hunder.trans_le hge)

/-! ## Part 4: Concrete Countable Instantiation with Uncountable Denotation `ω₁` -/

private inductive ToyForm : Type
  | num (n : ℕ)
  | fOmega
  | fOmega1
  | fExtra

private def toyEncode : ToyForm → ℕ
  | ToyForm.fOmega => 0
  | ToyForm.fOmega1 => 1
  | ToyForm.fExtra => 2
  | ToyForm.num n => n + 3

private lemma toyEncode_injective : Function.Injective toyEncode := by
  intro a b h
  cases a <;> cases b <;> simp [toyEncode] at h ⊢
  exact h

private lemma toyForm_countable : Countable ToyForm :=
  toyEncode_injective.countable

private noncomputable def toyVal : ToyForm → Ordinal
  | ToyForm.num n => (n : Ordinal)
  | ToyForm.fOmega => Ordinal.omega0
  | ToyForm.fOmega1 => (Cardinal.aleph 1).ord
  | ToyForm.fExtra => Ordinal.omega0 + 1

private def toyProvLt : ToyForm → ToyForm → Prop
  | ToyForm.num m, ToyForm.num n => m < n
  | ToyForm.num _, ToyForm.fOmega => True
  | ToyForm.num _, ToyForm.fOmega1 => True
  | ToyForm.num _, ToyForm.fExtra => True
  | ToyForm.fOmega, ToyForm.fOmega1 => True
  | ToyForm.fOmega, ToyForm.fExtra => True
  | _, _ => False

private lemma omega0_lt_omega1 : Ordinal.omega0 < (Cardinal.aleph 1).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_omega0, ← Cardinal.aleph_zero]
  exact Cardinal.aleph_lt_aleph.mpr zero_lt_one

private lemma omega0_add_one_lt_omega1 : Ordinal.omega0 + 1 < (Cardinal.aleph 1).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt omega0_lt_omega1

private noncomputable def toyTheory : OrdinalTheory where
  Form := ToyForm
  provLt := toyProvLt
  trans := by
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;> simp [toyProvLt] at h1 h2 ⊢
    exact lt_trans h1 h2
  val := toyVal
  sound := by
    intro a b h
    cases a <;> cases b <;> dsimp [toyProvLt, toyVal] at h ⊢ <;> try exact False.elim h
    · exact Nat.cast_lt.mpr h
    · exact Ordinal.natCast_lt_omega0 _
    · exact (Ordinal.natCast_lt_omega0 _).trans omega0_lt_omega1
    · exact (Ordinal.natCast_lt_omega0 _).trans (Order.lt_succ Ordinal.omega0)
    · exact omega0_lt_omega1
    · exact Order.lt_succ Ordinal.omega0

private lemma toy_ordRank_num (n : ℕ) :
    ordRank toyTheory (ToyForm.num n) = (n : Ordinal) := by
  induction n with
  | zero =>
    rw [ordRank_eq toyTheory (ToyForm.num 0)]
    refine le_antisymm (Ordinal.iSup_le fun ⟨ψ, hψ⟩ => ?_) bot_le
    cases ψ <;> simp [toyTheory, toyProvLt] at hψ
  | succ k ih =>
    refine le_antisymm ?_ ?_
    · rw [ordRank_eq toyTheory (ToyForm.num (k + 1))]
      refine Ordinal.iSup_le fun ⟨ψ, hψ⟩ => ?_
      cases ψ with
      | num m =>
        have hmk : m < k + 1 := hψ
        have hle : ordRank toyTheory (ToyForm.num m) ≤ (k : Ordinal) := by
          have hmle : ordRank toyTheory (ToyForm.num m) ≤ toyTheory.val (ToyForm.num m) :=
            ordRank_le_val toyTheory (ToyForm.num m)
          exact hmle.trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmk))
        exact Order.succ_le_of_lt (hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
      | fOmega => simp [toyTheory, toyProvLt] at hψ
      | fOmega1 => simp [toyTheory, toyProvLt] at hψ
      | fExtra => simp [toyTheory, toyProvLt] at hψ
    · have hprov : toyTheory.provLt (ToyForm.num k) (ToyForm.num (k + 1)) := Nat.lt_succ_self k
      have hlt := ordRank_lt_of_provLt toyTheory hprov
      rw [ih] at hlt
      exact Order.succ_le_of_lt hlt

private lemma toy_ordRank_fOmega :
    ordRank toyTheory ToyForm.fOmega = Ordinal.omega0 := by
  have hfs := (part2_fund_seq toyTheory ToyForm.num ToyForm.fOmega
    (fun n => Nat.lt_succ_self n) (fun _ => trivial)).2
  have hcof : ∀ ψ : ToyForm, toyTheory.provLt ψ ToyForm.fOmega →
      ∃ n : ℕ, toyTheory.provLt ψ (ToyForm.num n) := by
    intro ψ hψ
    cases ψ with
    | num m => exact ⟨m + 1, Nat.lt_succ_self m⟩
    | fOmega => simp [toyTheory, toyProvLt] at hψ
    | fOmega1 => simp [toyTheory, toyProvLt] at hψ
    | fExtra => simp [toyTheory, toyProvLt] at hψ
  rw [hfs hcof]
  simp_rw [toy_ordRank_num]
  exact Ordinal.iSup_natCast

private lemma toy_ordRank_fOmega1 :
    ordRank toyTheory ToyForm.fOmega1 = Ordinal.omega0 + 1 := by
  refine le_antisymm ?_ ?_
  · rw [ordRank_eq toyTheory ToyForm.fOmega1]
    refine Ordinal.iSup_le fun ⟨ψ, hψ⟩ => ?_
    cases ψ with
    | num m =>
      rw [toy_ordRank_num]
      exact (Order.succ_le_of_lt (Ordinal.natCast_lt_omega0 m)).trans
        (le_of_lt (Order.lt_succ Ordinal.omega0))
    | fOmega =>
      rw [toy_ordRank_fOmega]
      exact le_rfl
    | fOmega1 => simp [toyTheory, toyProvLt] at hψ
    | fExtra => simp [toyTheory, toyProvLt] at hψ
  · have hprov : toyTheory.provLt ToyForm.fOmega ToyForm.fOmega1 := trivial
    have hlt := ordRank_lt_of_provLt toyTheory hprov
    rw [toy_ordRank_fOmega] at hlt
    exact Order.succ_le_of_lt hlt

private lemma part4_concrete_instantiation :
    ∃ (T₀ : OrdinalTheory) (num : ℕ → T₀.Form) (fOmega fOmega1 : T₀.Form),
      Countable T₀.Form ∧
      (∀ n : ℕ, T₀.val (num n) = (n : Ordinal) ∧ ordRank T₀ (num n) = (n : Ordinal)) ∧
      T₀.val fOmega = Ordinal.omega0 ∧
      ordRank T₀ fOmega = Ordinal.omega0 ∧
      T₀.val fOmega1 = (Cardinal.aleph 1).ord ∧
      ordRank T₀ fOmega1 = Ordinal.omega0 + 1 ∧
      ordRank T₀ fOmega1 < (Cardinal.aleph 1).ord ∧
      ∃ φ ψ : T₀.Form, T₀.val φ < T₀.val ψ ∧ ¬ T₀.provLt φ ψ := by
  refine ⟨toyTheory, ToyForm.num, ToyForm.fOmega, ToyForm.fOmega1,
    toyForm_countable,
    fun n => ⟨rfl, toy_ordRank_num n⟩,
    rfl,
    toy_ordRank_fOmega,
    rfl,
    toy_ordRank_fOmega1,
    ?_,
    ToyForm.fExtra, ToyForm.fOmega1, omega0_add_one_lt_omega1, ?_⟩
  · rw [toy_ordRank_fOmega1]
    exact omega0_add_one_lt_omega1
  · intro h
    simp [toyTheory, toyProvLt] at h

end OMA.S_mo_323241

/-! ## Final Assembly -/

open OMA.S_mo_323241 in
theorem OMA.solution : type_of% @OMA.S_mo_323241.main :=
  ⟨fun T =>
     ⟨provLt_irrefl T,
      provLt_asymm T,
      provLt_wf T,
      ordRank_eq T,
      fun _ _ h => ordRank_lt_of_provLt T h,
      ordRank_le_val T,
      ordRank_downward T,
      ordRank_universal T⟩,
   fun T₁ T₂ F =>
     ⟨ordRank_mono_interp T₁ T₂ F,
      ordRank_eq_initial_interp T₁ T₂ F⟩,
   part2_countable_bound,
   part2_fund_seq,
   part3_spectrum_obstruction,
   part4_concrete_instantiation⟩
