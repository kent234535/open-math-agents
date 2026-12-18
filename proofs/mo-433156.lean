import OMAStatements.S_mo_433156

namespace OMA.S_mo_433156

/-! ## Canonical Finite Models, Countability & Finite Stratification -/

private noncomputable def canonModel (n k : ℕ)
    (R : Fin n → Fin (k + 1) → Fin (k + 1) → Bool) : FinLanModel n where
  Carrier := Fin (k + 1)
  fintype := inferInstance
  nonempty := ⟨0⟩
  linOrder := inferInstance
  rel := fun i x y => R i x y = true

private noncomputable def finLinearOrderIso {α : Type} [Fintype α] [LinearOrder α]
    {k : ℕ} (hk : k = Fintype.card α) : α ≃o Fin k := by
  let rankFn : α → Fin k := fun x =>
    ⟨(Finset.univ.filter (· < x)).card, by
      rw [hk]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : x ∈ Finset.univ.filter (· < x) := by rw [heq]; exact Finset.mem_univ x
      exact lt_irrefl x (Finset.mem_filter.mp hmem).2⟩
  have hmono : StrictMono rankFn := by
    intro x y hxy
    refine Fin.mk_lt_mk.mpr (Finset.card_lt_card ?_)
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      (Finset.mem_filter.mp hz).2.trans hxy⟩, fun heq => ?_⟩
    have hmem : x ∈ Finset.univ.filter (· < x) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
    exact lt_irrefl x (Finset.mem_filter.mp hmem).2
  have hbij : Function.Bijective rankFn :=
    (Fintype.bijective_iff_injective_and_card rankFn).mpr ⟨hmono.injective, by rw [Fintype.card_fin, hk]⟩
  exact { Equiv.ofBijective rankFn hbij with
    map_rel_iff' := fun {a b} => hmono.le_iff_le }

private lemma finLanModel_top_eq_of_orderIso {n : ℕ} (A B : FinLanModel n)
    (e : @OrderIso A.Carrier B.Carrier A.linOrder.toLE B.linOrder.toLE) :
    e A.top = B.top := by
  let _ := A.fintype
  let _ := A.nonempty
  let _ := A.linOrder
  let _ := B.fintype
  let _ := B.nonempty
  let _ := B.linOrder
  refine le_antisymm ?_ ?_
  · exact Finset.le_max' Finset.univ (e A.top) (Finset.mem_univ _)
  · have hle : e.symm B.top ≤ A.top :=
      Finset.le_max' Finset.univ (e.symm B.top) (Finset.mem_univ _)
    have hmap := e.monotone hle
    simpa using hmap

private lemma exists_canon_same_topValues {n : ℕ} (M : LanModel n) (A : FinLanModel n) :
    ∃ (k : ℕ) (R : Fin n → Fin (k + 1) → Fin (k + 1) → Bool),
      k + 1 = @Fintype.card A.Carrier A.fintype ∧
      embTopValues M A = embTopValues M (canonModel n k R) ∧
      homTopValues M A = homTopValues M (canonModel n k R) := by
  classical
  let _ := A.fintype
  let _ := A.nonempty
  let _ := A.linOrder
  have hpos : 0 < Fintype.card A.Carrier := Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 1 = Fintype.card A.Carrier := ⟨Fintype.card A.Carrier - 1, by omega⟩
  let e : A.Carrier ≃o Fin (k + 1) := finLinearOrderIso hk
  let R : Fin n → Fin (k + 1) → Fin (k + 1) → Bool :=
    fun i x y => decide (A.rel i (e.symm x) (e.symm y))
  have htop : e A.top = (canonModel n k R).top :=
    finLanModel_top_eq_of_orderIso A (canonModel n k R) e
  refine ⟨k, R, hk, ?_, ?_⟩
  · ext γ
    constructor
    · rintro ⟨f, ⟨hf_mono, hf_rel⟩, htop_eq⟩
      refine ⟨fun x => f (e.symm x), ⟨?_, fun i x y => ?_⟩, ?_⟩
      · intro x y hxy
        exact hf_mono (e.symm.strictMono hxy)
      · simp only [canonModel, R, decide_eq_true_eq]
        exact hf_rel i (e.symm x) (e.symm y)
      · change (f (e.symm (canonModel n k R).top)).1 = γ
        rw [← htop, e.symm_apply_apply, htop_eq]
    · rintro ⟨g, ⟨hg_mono, hg_rel⟩, htop_eq⟩
      refine ⟨fun x => g (e x), ⟨?_, fun i x y => ?_⟩, ?_⟩
      · intro x y hxy
        exact hg_mono (e.strictMono hxy)
      · have h := hg_rel i (e x) (e y)
        simp only [canonModel, R, decide_eq_true_eq, e.symm_apply_apply] at h
        exact h
      · change (g (e A.top)).1 = γ
        rw [htop, htop_eq]
  · ext γ
    constructor
    · rintro ⟨f, ⟨hf_mono, hf_rel⟩, htop_eq⟩
      refine ⟨fun x => f (e.symm x), ⟨?_, fun i x y hxy => ?_⟩, ?_⟩
      · intro x y hxy
        exact hf_mono (e.symm.strictMono hxy)
      · simp only [canonModel, R, decide_eq_true_eq] at hxy
        exact hf_rel i (e.symm x) (e.symm y) hxy
      · change (f (e.symm (canonModel n k R).top)).1 = γ
        rw [← htop, e.symm_apply_apply, htop_eq]
    · rintro ⟨g, ⟨hg_mono, hg_rel⟩, htop_eq⟩
      refine ⟨fun x => g (e x), ⟨?_, fun i x y hxy => ?_⟩, ?_⟩
      · intro x y hxy
        exact hg_mono (e.strictMono hxy)
      · have hxy' : (canonModel n k R).rel i (e x) (e y) := by
          simp only [canonModel, R, decide_eq_true_eq, e.symm_apply_apply]
          exact hxy
        exact hg_rel i (e x) (e y) hxy'
      · change (g (e A.top)).1 = γ
        rw [htop, htop_eq]

private lemma minimalTopStratumEmb_finite (n : ℕ) (M : LanModel n) (K : ℕ) :
    (minimalTopStratumEmb M K).Finite := by
  classical
  let Index := Σ k : Fin (K + 1), (Fin n → Fin (k.1 + 1) → Fin (k.1 + 1) → Bool)
  let pick : Index → Ordinal.{0} := fun p =>
    if h : ∃ α : Ordinal.{0}, IsLeast (embTopValues M (canonModel n p.1.1 p.2)) α
    then Classical.choose h
    else 0
  have hsub : minimalTopStratumEmb M K ⊆ pick '' Set.univ := by
    intro α hα
    rw [Set.image_univ]
    rcases hα with ⟨A, hcard, hleast⟩
    rcases exists_canon_same_topValues M A with ⟨k, R, hk, hemb, _⟩
    have hklt : k < K + 1 := by omega
    have hleast' : IsLeast (embTopValues M (canonModel n k R)) α := by rwa [← hemb]
    let p : Index := ⟨⟨k, hklt⟩, R⟩
    refine ⟨p, ?_⟩
    have hex : ∃ γ : Ordinal.{0}, IsLeast (embTopValues M (canonModel n p.1.1 p.2)) γ :=
      ⟨α, hleast'⟩
    dsimp only [pick]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).unique hleast'
  exact (Set.finite_univ.image pick).subset hsub

private lemma minimalTopSetEmb_eq_iUnion (n : ℕ) (M : LanModel n) :
    minimalTopSetEmb M = ⋃ k : ℕ, minimalTopStratumEmb M k := by
  ext α
  simp only [Set.mem_iUnion, minimalTopSetEmb, minimalTopStratumEmb, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hleast⟩
    exact ⟨@Fintype.card A.Carrier A.fintype, A, le_rfl, hleast⟩
  · rintro ⟨_, A, _, hleast⟩
    exact ⟨A, hleast⟩

private lemma minimalTopSetEmb_countable (n : ℕ) (M : LanModel n) :
    (minimalTopSetEmb M).Countable := by
  rw [minimalTopSetEmb_eq_iUnion]
  exact Set.countable_iUnion fun k => (minimalTopStratumEmb_finite n M k).countable

private lemma minimalTopSetHom_countable (n : ℕ) (M : LanModel n) :
    (minimalTopSetHom M).Countable := by
  classical
  let Index := Σ k : ℕ, (Fin n → Fin (k + 1) → Fin (k + 1) → Bool)
  let pick : Index → Ordinal.{0} := fun p =>
    if h : ∃ α : Ordinal.{0}, IsLeast (homTopValues M (canonModel n p.1 p.2)) α
    then Classical.choose h
    else 0
  have hsub : minimalTopSetHom M ⊆ Set.range pick := by
    intro α hα
    rcases hα with ⟨A, hleast⟩
    rcases exists_canon_same_topValues M A with ⟨k, R, _, _, hhom⟩
    have hleast' : IsLeast (homTopValues M (canonModel n k R)) α := by rwa [← hhom]
    let p : Index := ⟨k, R⟩
    refine ⟨p, ?_⟩
    have hex : ∃ γ : Ordinal.{0}, IsLeast (homTopValues M (canonModel n p.1 p.2)) γ :=
      ⟨α, hleast'⟩
    dsimp only [pick]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).unique hleast'
  exact (Set.countable_range pick).mono hsub

private lemma minimalTopSetEmb_lt_omega1 (n : ℕ) (M : LanModel n) :
    ∀ α ∈ minimalTopSetEmb M, α < Omega1 := by
  intro α hα
  rcases hα with ⟨A, ⟨f, _, rfl⟩, _⟩
  exact (f A.top).2

private lemma minimalTopSetHom_lt_omega1 (n : ℕ) (M : LanModel n) :
    ∀ α ∈ minimalTopSetHom M, α < Omega1 := by
  intro α hα
  rcases hα with ⟨A, ⟨f, _, rfl⟩, _⟩
  exact (f A.top).2

/-! ## Order-Type Bound `< ω₁` and Strict Boundedness Below `ω₁` -/

private lemma countable_ordSetType_lt_omega1 {S : Set Ordinal.{0}} (hS : S.Countable) :
    ordSetType S < Ordinal.lift.{1, 0} Omega1 := by
  have : Countable S := Set.countable_coe_iff.mpr hS
  have hlift : Ordinal.lift.{1, 0} Omega1 = (Cardinal.aleph.{1} 1).ord := by
    unfold Omega1
    rw [Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one]
  rw [hlift, Cardinal.lt_ord]
  unfold ordSetType
  rw [Ordinal.card_type]
  have hle : Cardinal.mk S ≤ Cardinal.aleph0.{1} := Cardinal.mk_le_aleph0
  have haleph : Cardinal.aleph0.{1} < Cardinal.aleph.{1} 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact hle.trans_lt haleph

private lemma countable_subset_omega1_bounded {S : Set Ordinal.{0}} (hS : S.Countable)
    (hbound : ∀ α ∈ S, α < Omega1) :
    ∃ β : Ordinal.{0}, β < Omega1 ∧ ∀ α ∈ S, α < β := by
  have : Countable S := Set.countable_coe_iff.mpr hS
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat S
  have : Small.{0, 1} S := ⟨Set.range enc, ⟨Equiv.ofInjective enc henc⟩⟩
  let β : Ordinal.{0} := ⨆ x : S, Order.succ x.1
  have hα_lt : ∀ α ∈ S, α < β := fun α hα =>
    (Order.lt_succ α).trans_le (Ordinal.le_iSup (fun x : S => Order.succ x.1) ⟨α, hα⟩)
  have hβ_lt : β < Omega1 := by
    have hsub : Set.Iio β ⊆ ⋃ x : S, Set.Iio (Order.succ x.1) := by
      intro γ hγ
      rw [Set.mem_Iio, Ordinal.lt_iSup_iff] at hγ
      rcases hγ with ⟨x, hx⟩
      exact Set.mem_iUnion.mpr ⟨x, hx⟩
    have hunion_ct : (⋃ x : S, Set.Iio (Order.succ x.1)).Countable := by
      refine Set.countable_iUnion fun x => ?_
      have hsucc_lt : Order.succ x.1 < Omega1 :=
        (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt (hbound x.1 x.2)
      rw [Cardinal.lt_ord] at hsucc_lt
      have hcard_le : (Order.succ x.1).card ≤ Cardinal.aleph0 := by
        have h1 : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
          rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
        rw [← h1, Order.lt_succ_iff] at hsucc_lt
        exact hsucc_lt
      have hmk : Cardinal.mk (Set.Iio (Order.succ x.1)) ≤ Cardinal.aleph0.{1} := by
        rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{1, 0}]
        exact Cardinal.lift_le.mpr hcard_le
      have : Countable (Set.Iio (Order.succ x.1)) := Cardinal.mk_le_aleph0_iff.mp hmk
      exact Set.countable_coe_iff.mp this
    have hIio_ct : (Set.Iio β).Countable := hunion_ct.mono hsub
    have : Countable (Set.Iio β) := Set.countable_coe_iff.mpr hIio_ct
    have hcard_le : β.card ≤ Cardinal.aleph0 := by
      rw [← Cardinal.lift_le.{1}, ← Cardinal.mk_Iio_ordinal β, Cardinal.lift_aleph0]
      exact Cardinal.mk_le_aleph0
    rw [Cardinal.lt_ord]
    have haleph : Cardinal.aleph0 < Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero]
      exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
    exact hcard_le.trans_lt haleph
  exact ⟨β, hβ_lt, hα_lt⟩

/-! ## Lower Bounds via `Ordinal.typein` -/

private lemma omega0_lt_omega1 : Ordinal.omega0.{0} < Omega1 := by
  unfold Omega1
  rw [Cardinal.lt_ord, Ordinal.card_omega0, ← Cardinal.aleph_zero]
  exact Cardinal.aleph_lt_aleph.mpr zero_lt_one

private lemma strictMono_fin_ge_nat {k : ℕ} {g : Fin k → Omega1Dom} (hg : StrictMono g) :
    ∀ i : Fin k, (i.1 : Ordinal.{0}) ≤ (g i).1 := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact bot_le
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt hi
    have hlt : (g ⟨m, hm⟩).1 < (g ⟨m + 1, hi⟩).1 := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    exact Order.succ_le_of_lt ((ih hm).trans_lt hlt)

private lemma nat_le_typein {S : Set Ordinal.{0}} (hnat : ∀ m : ℕ, (m : Ordinal.{0}) ∈ S) :
    ∀ m : ℕ, (m : Ordinal.{1}) ≤ Ordinal.typein ((· < ·) : S → S → Prop) ⟨(m : Ordinal.{0}), hnat m⟩ := by
  intro m
  induction m with
  | zero => exact bot_le
  | succ k ih =>
    have hlt : (⟨(k : Ordinal.{0}), hnat k⟩ : S) < ⟨((k + 1 : ℕ) : Ordinal.{0}), hnat (k + 1)⟩ :=
      Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    exact Order.succ_le_of_lt (ih.trans_lt ((Ordinal.typein_lt_typein _).mpr hlt))

private lemma omega0_le_ordSetType {S : Set Ordinal.{0}}
    (hnat : ∀ m : ℕ, (m : Ordinal.{0}) ∈ S) :
    Ordinal.omega0.{1} ≤ ordSetType S := by
  rw [← Ordinal.iSup_natCast]
  refine Ordinal.iSup_le fun m => ?_
  exact (nat_le_typein hnat m).trans (le_of_lt (Ordinal.typein_lt_type _ _))

private lemma omega0_add_one_le_ordSetType {S : Set Ordinal.{0}}
    (hnat : ∀ m : ℕ, (m : Ordinal.{0}) ∈ S)
    {γ : Ordinal.{0}} (hγ : γ ∈ S) (hωγ : Ordinal.omega0.{0} ≤ γ) :
    Ordinal.omega0.{1} + 1 ≤ ordSetType S := by
  have hω_le : Ordinal.omega0.{1} ≤ Ordinal.typein ((· < ·) : S → S → Prop) ⟨γ, hγ⟩ := by
    rw [← Ordinal.iSup_natCast]
    refine Ordinal.iSup_le fun m => ?_
    have hlt : (⟨(m : Ordinal.{0}), hnat m⟩ : S) < ⟨γ, hγ⟩ :=
      Subtype.mk_lt_mk.mpr ((Ordinal.natCast_lt_omega0 m).trans_le hωγ)
    exact (nat_le_typein hnat m).trans (le_of_lt ((Ordinal.typein_lt_typein _).mpr hlt))
  exact Order.succ_le_of_lt (hω_le.trans_lt (Ordinal.typein_lt_type _ _))

private lemma nat_mem_minimalTopSetEmb {n : ℕ} (M : LanModel n)
    (htriv : ∀ (i : Fin n) (a b : Omega1Dom), a.1 < Ordinal.omega0 → b.1 < Ordinal.omega0 →
      (M.rel i a b ↔ a = b))
    (m : ℕ) : (m : Ordinal.{0}) ∈ minimalTopSetEmb M := by
  let A : FinLanModel n :=
    { Carrier := Fin (m + 1)
      fintype := inferInstance
      nonempty := ⟨0⟩
      linOrder := inferInstance
      rel := fun _ x y => x = y }
  have htop : A.top = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ A.top.2
    · exact Finset.le_max' Finset.univ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) (Finset.mem_univ _)
  refine ⟨A, ?_, ?_⟩
  · let f : Fin (m + 1) → Omega1Dom :=
      fun k => ⟨(k.1 : Ordinal.{0}), (Ordinal.natCast_lt_omega0 k.1).trans omega0_lt_omega1⟩
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      exact Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hxy)
    · intro i x y
      have hx : (f x).1 < Ordinal.omega0 := Ordinal.natCast_lt_omega0 x.1
      have hy : (f y).1 < Ordinal.omega0 := Ordinal.natCast_lt_omega0 y.1
      rw [htriv i (f x) (f y) hx hy]
      constructor
      · rintro rfl; rfl
      · intro h
        have hval : (x.1 : Ordinal.{0}) = (y.1 : Ordinal.{0}) := congrArg Subtype.val h
        exact Fin.ext (Nat.cast_injective hval)
    · rw [htop]
  · rintro γ ⟨g, ⟨hg_mono, _⟩, rfl⟩
    rw [htop]
    exact strictMono_fin_ge_nat hg_mono ⟨m, Nat.lt_succ_self m⟩

private lemma part3_lower_bounds (n : ℕ) (M : LanModel n)
    (htriv : ∀ (i : Fin n) (a b : Omega1Dom), a.1 < Ordinal.omega0 → b.1 < Ordinal.omega0 →
      (M.rel i a b ↔ a = b)) :
    (∀ m : ℕ, (m : Ordinal.{0}) ∈ minimalTopSetEmb M) ∧
    Ordinal.omega0.{1} ≤ ordSetType (minimalTopSetEmb M) ∧
    (∀ (hn : 0 < n),
      (∀ (i : Fin n) (a b : Omega1Dom), M.rel i a b → a.1 ≤ b.1) →
      (∀ (i : Fin n) (a : Omega1Dom), M.rel i a a) →
      (∃ a b : Omega1Dom, a.1 < b.1 ∧ M.rel ⟨0, hn⟩ a b) →
      Ordinal.omega0.{1} + 1 ≤ ordSetType (minimalTopSetEmb M)) := by
  have hnat := nat_mem_minimalTopSetEmb M htriv
  refine ⟨hnat, omega0_le_ordSetType hnat, ?_⟩
  intro hn hle hrefl ⟨a₀, b₀, hab, hrel0⟩
  let A₂ : FinLanModel n :=
    { Carrier := Fin 2
      fintype := inferInstance
      nonempty := ⟨0⟩
      linOrder := inferInstance
      rel := fun i x y => x = y ∨ (x = 0 ∧ y = 1 ∧ M.rel i a₀ b₀) }
  have htop2 : A₂.top = (1 : Fin 2) := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ A₂.top.2
    · exact Finset.le_max' Finset.univ (1 : Fin 2) (Finset.mem_univ _)
  have hne : (embTopValues M A₂).Nonempty := by
    let f : Fin 2 → Omega1Dom := fun k => if k = 0 then a₀ else b₀
    refine ⟨b₀.1, f, ⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      rcases x with ⟨_ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _, hy⟩
      · exact False.elim (lt_irrefl _ hxy)
      · exact Subtype.mk_lt_mk.mpr hab
      · omega
      · exact False.elim (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · omega
      · omega
      · omega
      · omega
    · intro i x y
      rcases x with ⟨_ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _, hy⟩
      · simp [A₂, f, hrefl i a₀]
      · simp [A₂, f]
      · omega
      · change (1 : Fin 2) = 0 ∨ (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 ∧ M.rel i a₀ b₀ ↔
          M.rel i (if (1 : Fin 2) = 0 then a₀ else b₀) (if (0 : Fin 2) = 0 then a₀ else b₀)
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, false_and, or_false, ite_false, ite_true, false_iff]
        intro hba
        exact lt_irrefl _ (hab.trans_le (hle i b₀ a₀ hba))
      · simp [A₂, f, hrefl i b₀]
      · omega
      · omega
      · omega
      · omega
    · simp [htop2, f]
  let γ : Ordinal.{0} := WellFounded.min wellFounded_lt (embTopValues M A₂) hne
  have hγ_mem : γ ∈ embTopValues M A₂ := WellFounded.min_mem wellFounded_lt _ hne
  have hγ_least : IsLeast (embTopValues M A₂) γ := by
    refine ⟨hγ_mem, fun δ hδ => ?_⟩
    exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt (embTopValues M A₂) hδ)
  have hγ_in_S : γ ∈ minimalTopSetEmb M := ⟨A₂, hγ_least⟩
  have hω_le_γ : Ordinal.omega0.{0} ≤ γ := by
    by_contra hlt
    push Not at hlt
    rcases hγ_mem with ⟨g, ⟨hg_mono, hg_rel⟩, htop_eq⟩
    rw [htop2] at htop_eq
    have hg1_lt : (g 1).1 < Ordinal.omega0 := by rwa [htop_eq]
    have hg0_lt : (g 0).1 < Ordinal.omega0 :=
      (show (g 0).1 < (g 1).1 from hg_mono (show (0 : Fin 2) < 1 by decide)).trans hg1_lt
    have hrel_g : M.rel ⟨0, hn⟩ (g 0) (g 1) :=
      (hg_rel ⟨0, hn⟩ 0 1).mp (Or.inr ⟨rfl, rfl, hrel0⟩)
    have heq_g : g 0 = g 1 := (htriv ⟨0, hn⟩ (g 0) (g 1) hg0_lt hg1_lt).mp hrel_g
    exact ne_of_lt (hg_mono (show (0 : Fin 2) < 1 by decide)) heq_g
  exact omega0_add_one_le_ordSetType hnat hγ_in_S hω_le_γ

/-! ## Part 4: Concrete Non-Degenerate `LanModel 1` on `ω₁` with `ω + ω ≤ otype(S) < ω₁` -/

private def concreteModel : LanModel 1 where
  rel := fun _ a b => a = b ∨ (Ordinal.omega0.{0} ≤ a.1 ∧ a.1 < b.1)

private lemma omega0_add_nat_lt_omega1 (m : ℕ) :
    Ordinal.omega0.{0} + (m : Ordinal.{0}) < Omega1 := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact omega0_lt_omega1
  | succ k ih =>
    have hsucc : Ordinal.omega0.{0} + ((k + 1 : ℕ) : Ordinal.{0}) =
        Order.succ (Ordinal.omega0.{0} + (k : Ordinal.{0})) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      rfl
    rw [hsucc]
    exact (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ih

private lemma concreteModel_triv (i : Fin 1) (a b : Omega1Dom)
    (ha : a.1 < Ordinal.omega0.{0}) (_hb : b.1 < Ordinal.omega0.{0}) :
    concreteModel.rel i a b ↔ a = b := by
  simp only [concreteModel, or_iff_left_iff_imp]
  rintro ⟨hωa, _⟩
  exact False.elim (not_le_of_gt ha hωa)

private lemma concreteModel_omega0_not_mem :
    Ordinal.omega0.{0} ∉ minimalTopSetEmb concreteModel := by
  rintro ⟨A, ⟨f, ⟨hf_mono, hf_rel⟩, htop_eq⟩, hmin⟩
  let _ := A.fintype
  let _ := A.nonempty
  let _ := A.linOrder
  have hA_triv : ∀ x y : A.Carrier, A.rel 0 x y ↔ x = y := by
    intro x y
    rw [hf_rel 0 x y]
    simp only [concreteModel]
    constructor
    · rintro (heq | ⟨hωx, hxy⟩)
      · exact hf_mono.injective heq
      · have hy_le : y ≤ A.top := Finset.le_max' Finset.univ y (Finset.mem_univ _)
        have hfy_le : (f y).1 ≤ (f A.top).1 := hf_mono.monotone hy_le
        rw [htop_eq] at hfy_le
        exact False.elim (lt_irrefl _ (hωx.trans_lt (hxy.trans_le hfy_le)))
    · rintro rfl
      exact Or.inl rfl
  have hpos : 0 < Fintype.card A.Carrier := Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 1 = Fintype.card A.Carrier := ⟨Fintype.card A.Carrier - 1, by omega⟩
  let e : A.Carrier ≃o Fin (k + 1) := finLinearOrderIso hk
  let g : A.Carrier → Omega1Dom :=
    fun x => ⟨((e x).1 : Ordinal.{0}), (Ordinal.natCast_lt_omega0 (e x).1).trans omega0_lt_omega1⟩
  have hg_emb : IsLanEmbedding concreteModel A g := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr (e.strictMono hxy))
    · intro i x y
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [hA_triv x y, concreteModel_triv 0 (g x) (g y)
        (Ordinal.natCast_lt_omega0 _) (Ordinal.natCast_lt_omega0 _)]
      constructor
      · rintro rfl; rfl
      · intro h
        have hval : ((e x).1 : Ordinal.{0}) = ((e y).1 : Ordinal.{0}) := congrArg Subtype.val h
        exact e.injective (Fin.ext (Nat.cast_injective hval))
  have hg_mem : (g A.top).1 ∈ embTopValues concreteModel A := ⟨g, hg_emb, rfl⟩
  have hle : Ordinal.omega0.{0} ≤ (g A.top).1 := hmin hg_mem
  exact not_lt_of_ge hle (Ordinal.natCast_lt_omega0 (e A.top).1)

private lemma concreteModel_omega0_add_succ_mem (m : ℕ) :
    Ordinal.omega0.{0} + ((m + 1 : ℕ) : Ordinal.{0}) ∈ minimalTopSetEmb concreteModel := by
  let A : FinLanModel 1 :=
    { Carrier := Fin (m + 2)
      fintype := inferInstance
      nonempty := ⟨0⟩
      linOrder := inferInstance
      rel := fun _ x y => x ≤ y }
  have htop : A.top = (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ A.top.2
    · exact Finset.le_max' Finset.univ (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2))
        (Finset.mem_univ _)
  refine ⟨A, ?_, ?_⟩
  · let f : Fin (m + 2) → Omega1Dom :=
      fun k => ⟨Ordinal.omega0.{0} + (k.1 : Ordinal.{0}), omega0_add_nat_lt_omega1 k.1⟩
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      exact Subtype.mk_lt_mk.mpr ((add_lt_add_iff_left Ordinal.omega0.{0}).mpr (Nat.cast_lt.mpr hxy))
    · intro i x y
      simp only [A, concreteModel]
      constructor
      · intro hxy
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact Or.inl rfl
        · refine Or.inr ⟨(add_zero Ordinal.omega0.{0}).symm.trans_le
            (add_le_add_right bot_le _), ?_⟩
          exact (add_lt_add_iff_left Ordinal.omega0.{0}).mpr (Nat.cast_lt.mpr hlt)
      · rintro (heq | ⟨_, hlt⟩)
        · have hval : Ordinal.omega0.{0} + (x.1 : Ordinal.{0}) =
              Ordinal.omega0.{0} + (y.1 : Ordinal.{0}) := congrArg Subtype.val heq
          exact le_of_eq (Fin.ext (Nat.cast_injective (add_left_cancel hval)))
        · exact le_of_lt (Nat.cast_lt.mp ((add_lt_add_iff_left Ordinal.omega0.{0}).mp hlt))
    · rw [htop]
  · rintro γ ⟨g, ⟨hg_mono, hg_rel⟩, rfl⟩
    have h01_lt : (0 : Fin (m + 2)) < 1 := Fin.mk_lt_mk.mpr Nat.zero_lt_one
    have h01 : concreteModel.rel 0 (g 0) (g 1) := (hg_rel 0 0 1).mp (le_of_lt h01_lt)
    have hω_le_g0 : Ordinal.omega0.{0} ≤ (g 0).1 := by
      rcases h01 with heq | ⟨hω, _⟩
      · exact False.elim (ne_of_lt (hg_mono h01_lt) heq)
      · exact hω
    have hstep : ∀ k : Fin (m + 2), Ordinal.omega0.{0} + (k.1 : Ordinal.{0}) ≤ (g k).1 := by
      intro ⟨k, hk⟩
      induction k with
      | zero => simpa using hω_le_g0
      | succ r ih =>
        have hr : r < m + 2 := Nat.lt_of_succ_lt hk
        have hlt : (g ⟨r, hr⟩).1 < (g ⟨r + 1, hk⟩).1 := hg_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
        have hsucc : Ordinal.omega0.{0} + ((r + 1 : ℕ) : Ordinal.{0}) =
            Order.succ (Ordinal.omega0.{0} + (r : Ordinal.{0})) := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
          rfl
        rw [hsucc]
        exact Order.succ_le_of_lt ((ih hr).trans_lt hlt)
    rw [htop]
    exact hstep ⟨m + 1, Nat.lt_succ_self (m + 1)⟩

private lemma part4_concrete_model :
    ∃ M₀ : LanModel 1,
      (∀ m : ℕ, (m : Ordinal.{0}) ∈ minimalTopSetEmb M₀) ∧
      (Ordinal.omega0.{0} ∉ minimalTopSetEmb M₀) ∧
      (∀ m : ℕ, Ordinal.omega0.{0} + ((m + 1 : ℕ) : Ordinal.{0}) ∈ minimalTopSetEmb M₀) ∧
      Ordinal.omega0.{1} + Ordinal.omega0.{1} ≤ ordSetType (minimalTopSetEmb M₀) ∧
      ordSetType (minimalTopSetEmb M₀) < Ordinal.lift.{1, 0} Omega1 := by
  have hnat := nat_mem_minimalTopSetEmb concreteModel concreteModel_triv
  have hωm := concreteModel_omega0_add_succ_mem
  refine ⟨concreteModel, hnat, concreteModel_omega0_not_mem, hωm, ?_, ?_⟩
  · have htypein : ∀ m : ℕ, Ordinal.omega0.{1} + (m : Ordinal.{1}) ≤
        Ordinal.typein ((· < ·) : minimalTopSetEmb concreteModel → minimalTopSetEmb concreteModel → Prop)
          ⟨Ordinal.omega0.{0} + ((m + 1 : ℕ) : Ordinal.{0}), hωm m⟩ := by
      intro m
      induction m with
      | zero =>
        rw [Nat.cast_zero, add_zero, ← Ordinal.iSup_natCast]
        refine Ordinal.iSup_le fun k => ?_
        have hlt : (⟨(k : Ordinal.{0}), hnat k⟩ : minimalTopSetEmb concreteModel) <
            ⟨Ordinal.omega0.{0} + ((0 + 1 : ℕ) : Ordinal.{0}), hωm 0⟩ :=
          Subtype.mk_lt_mk.mpr ((Ordinal.natCast_lt_omega0 k).trans_le
            ((add_zero Ordinal.omega0.{0}).symm.trans_le (add_le_add_right bot_le _)))
        exact (nat_le_typein hnat k).trans (le_of_lt ((Ordinal.typein_lt_typein _).mpr hlt))
      | succ k ih =>
        have hlt : (⟨Ordinal.omega0.{0} + ((k + 1 : ℕ) : Ordinal.{0}), hωm k⟩ :
              minimalTopSetEmb concreteModel) <
            ⟨Ordinal.omega0.{0} + ((k + 2 : ℕ) : Ordinal.{0}), hωm (k + 1)⟩ :=
          Subtype.mk_lt_mk.mpr
            ((add_lt_add_iff_left Ordinal.omega0.{0}).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self (k + 1))))
        have hsucc : Ordinal.omega0.{1} + ((k + 1 : ℕ) : Ordinal.{1}) =
            Order.succ (Ordinal.omega0.{1} + (k : Ordinal.{1})) := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
          rfl
        rw [hsucc]
        exact Order.succ_le_of_lt (ih.trans_lt ((Ordinal.typein_lt_typein _).mpr hlt))
    have hsup : Ordinal.omega0.{1} + Ordinal.omega0.{1} =
        ⨆ m : ℕ, (Ordinal.omega0.{1} + (m : Ordinal.{1})) := by
      rw [← Ordinal.iSup_natCast, Ordinal.add_iSup]
    rw [hsup]
    refine Ordinal.iSup_le fun m => ?_
    exact (htypein m).trans (le_of_lt (Ordinal.typein_lt_type _ _))
  · exact countable_ordSetType_lt_omega1 (minimalTopSetEmb_countable 1 concreteModel)

end OMA.S_mo_433156

/-! ## Final Assembly -/

open OMA.S_mo_433156 in
theorem OMA.solution : type_of% @OMA.S_mo_433156.main :=
  ⟨fun n M =>
     ⟨minimalTopSetEmb_countable n M,
      countable_ordSetType_lt_omega1 (minimalTopSetEmb_countable n M),
      countable_subset_omega1_bounded (minimalTopSetEmb_countable n M)
        (minimalTopSetEmb_lt_omega1 n M),
      minimalTopSetHom_countable n M,
      countable_ordSetType_lt_omega1 (minimalTopSetHom_countable n M),
      countable_subset_omega1_bounded (minimalTopSetHom_countable n M)
        (minimalTopSetHom_lt_omega1 n M)⟩,
   fun n M =>
     ⟨minimalTopStratumEmb_finite n M,
      minimalTopSetEmb_eq_iUnion n M⟩,
   part3_lower_bounds,
   part4_concrete_model⟩
