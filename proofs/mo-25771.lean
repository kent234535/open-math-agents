import OMAStatements.S_mo_25771

namespace OMA.P_mo_25771

open OMA.S_mo_25771

section Part1

private lemma repr_mem_span_iff {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (S : Set ι) (v : V) :
    v ∈ Submodule.span K (b '' S) ↔ ∀ z, b.repr v z ≠ 0 → z ∈ S := by
  classical
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, rfl⟩ z hz
      rw [b.repr_self, Finsupp.single_apply] at hz
      by_cases hxz : x = z
      · rwa [← hxz]
      · exact (hz (if_neg hxz)).elim
    · intro z hz
      simp at hz
    · intro u w _ _ hu hw z hz
      rw [map_add, Finsupp.add_apply] at hz
      by_cases hu0 : b.repr u z = 0
      · rw [hu0, zero_add] at hz
        exact hw z hz
      · exact hu z hu0
    · intro c u _ hu z hz
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hz
      exact hu z (right_ne_zero_of_mul hz)
  · intro h
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun z hz => ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨z, h z (Finsupp.mem_support_iff.mp hz), rfl⟩

private lemma pow_eq_zero_of_lt {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {E : V →ₗ[K] V} {b : Module.Basis ι K V} {ε : ι → ℕ} {eTilde : ι → Option ι}
    (hb : IsPerfectBasis E b ε eTilde) {x : ι} {k : ℕ} (hx : ε x < k) :
    (E ^ k) (b x) = 0 := by
  have hle : ε x + 1 ≤ k := hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
  rw [pow_add, Module.End.mul_apply, hb.1 x, map_zero]

private lemma perfectBasis_ker_eq_span {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {E : V →ₗ[K] V} {b : Module.Basis ι K V} {ε : ι → ℕ} {eTilde : ι → Option ι}
    (hb : IsPerfectBasis E b ε eTilde) :
    ∀ k : ℕ, LinearMap.ker (E ^ k) = Submodule.span K (b '' {x | ε x < k}) := by
  intro k
  induction k with
  | zero =>
    ext v
    simp only [pow_zero, LinearMap.mem_ker, Module.End.one_apply, Nat.not_lt_zero,
      Set.ofPred_false, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
  | succ k ih =>
    apply le_antisymm
    · intro v hv
      by_contra hnot
      rw [repr_mem_span_iff] at hnot
      push Not at hnot
      obtain ⟨x_bad, hx_bad_ne, hx_bad_not⟩ := hnot
      have hx_bad_ge : k + 1 ≤ ε x_bad := Nat.not_lt.mp hx_bad_not
      have hT_nonempty : ((b.repr v).support.filter (fun x => k + 1 ≤ ε x)).Nonempty :=
        ⟨x_bad, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hx_bad_ne, hx_bad_ge⟩⟩
      obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image _ ε hT_nonempty
      have hx₀_supp : x₀ ∈ (b.repr v).support := (Finset.mem_filter.mp hx₀_mem).1
      have hx₀_ge : k + 1 ≤ ε x₀ := (Finset.mem_filter.mp hx₀_mem).2
      have hx₀_pos : ε x₀ ≠ 0 := by omega
      have he₀_ne : eTilde x₀ ≠ none := fun h => hx₀_pos ((hb.2.1 x₀).mp h)
      obtain ⟨y₀, hy₀⟩ := Option.ne_none_iff_exists'.mp he₀_ne
      obtain ⟨hεy₀, c₀, hc₀_ne, hrem₀⟩ := hb.2.2.1 x₀ y₀ hy₀
      have hEv_ker : E v ∈ LinearMap.ker (E ^ k) := by
        rw [LinearMap.mem_ker]
        have hpow : (E ^ (k + 1)) v = 0 := LinearMap.mem_ker.mp hv
        rw [pow_succ, Module.End.mul_apply] at hpow
        exact hpow
      rw [ih, repr_mem_span_iff] at hEv_ker
      have hcoord : b.repr (E v) y₀ = b.repr v x₀ * c₀ := by
        conv_lhs => rw [← b.linearCombination_repr v]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single x₀]
        · rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
          congr 1
          have hr0 : b.repr (E (b x₀) - c₀ • b y₀) y₀ = 0 := by
            by_contra hne
            have hlt : ε y₀ < ε y₀ := (repr_mem_span_iff b _ _).mp hrem₀ y₀ hne
            exact Nat.lt_irrefl _ hlt
          rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, b.repr_self,
            Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at hr0
          exact hr0
        · intro x hx_supp hx_ne
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
          suffices hzero : b.repr (E (b x)) y₀ = 0 by rw [hzero, mul_zero]
          by_cases hx0 : ε x = 0
          · have hEx : E (b x) = 0 := by
              have h1 := hb.1 x
              rw [hx0, zero_add, pow_one] at h1
              exact h1
            rw [hEx, map_zero, Finsupp.zero_apply]
          · have he_ne : eTilde x ≠ none := fun h => hx0 ((hb.2.1 x).mp h)
            obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp he_ne
            obtain ⟨hεy, c, _, hrem⟩ := hb.2.2.1 x y hy
            have hy_ne : y ≠ y₀ := by
              intro hEq
              subst hEq
              exact hx_ne (hb.2.2.2 x x₀ y hy hy₀)
            have hεy_le : ε y ≤ ε y₀ := by
              by_cases hge : k + 1 ≤ ε x
              · have hle := hx₀_max x (Finset.mem_filter.mpr ⟨hx_supp, hge⟩)
                omega
              · omega
            have hr : b.repr (E (b x) - c • b y) y₀ = 0 := by
              by_contra hne
              have hlt : ε y₀ < ε y := (repr_mem_span_iff b _ _).mp hrem y₀ hne
              omega
            rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, b.repr_self,
              Finsupp.single_eq_of_ne hy_ne.symm, smul_eq_mul, mul_zero, sub_zero] at hr
            exact hr
        · intro hnotmem
          exact (hnotmem hx₀_supp).elim
      have hne0 : b.repr (E v) y₀ ≠ 0 := by
        rw [hcoord]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hx₀_supp) hc₀_ne
      have hlt : ε y₀ < k := hEv_ker y₀ hne0
      omega
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (pow_eq_zero_of_lt hb hx)

private lemma finrank_span_lt {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (ε : ι → ℕ) (k : ℕ) :
    Module.finrank K (Submodule.span K (b '' {x | ε x < k})) =
      (Finset.univ.filter (fun x => ε x < k)).card := by
  let S : Set ι := {x | ε x < k}
  have hli : LinearIndependent K (fun x : S => b x.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  have hsp : Submodule.span K (Set.range (fun x : S => b x.1)) = Submodule.span K (b '' S) := by
    congr 1
    ext v
    simp [S]
  let bS : Module.Basis S K (Submodule.span K (b '' S)) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  rw [Module.finrank_eq_card_basis bS]
  dsimp only [S]
  rw [Fintype.card_subtype]
  rfl

private lemma card_filter_lt_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℕ) (k : ℕ) :
    (Finset.univ.filter (fun x => ε x < k + 1)).card =
      (Finset.univ.filter (fun x => ε x < k)).card +
      (Finset.univ.filter (fun x => ε x = k)).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun x => ε x < k))
      (Finset.univ.filter (fun x => ε x = k)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  have hunion : Finset.univ.filter (fun x => ε x < k + 1) =
      Finset.univ.filter (fun x => ε x < k) ∪ Finset.univ.filter (fun x => ε x = k) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_cases hlt : ε x < k
      · exact Or.inl hlt
      · exact Or.inr (by omega)
    · rintro (h | h) <;> omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_eps_eq {K V ι₁ ι₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι₁] [Fintype ι₂]
    {E : V →ₗ[K] V}
    {b₁ : Module.Basis ι₁ K V} {ε₁ : ι₁ → ℕ} {e₁ : ι₁ → Option ι₁}
    {b₂ : Module.Basis ι₂ K V} {ε₂ : ι₂ → ℕ} {e₂ : ι₂ → Option ι₂}
    (hb₁ : IsPerfectBasis E b₁ ε₁ e₁) (hb₂ : IsPerfectBasis E b₂ ε₂ e₂) :
    ∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x = k)).card =
      (Finset.univ.filter (fun y => ε₂ y = k)).card := by
  classical
  have hlt : ∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x < k)).card =
      (Finset.univ.filter (fun y => ε₂ y < k)).card := by
    intro k
    rw [← finrank_span_lt b₁ ε₁ k, ← finrank_span_lt b₂ ε₂ k,
      ← perfectBasis_ker_eq_span hb₁ k, ← perfectBasis_ker_eq_span hb₂ k]
  intro k
  have h1 := card_filter_lt_succ ε₁ k
  have h2 := card_filter_lt_succ ε₂ k
  have hlt1 := hlt (k + 1)
  have hlt0 := hlt k
  omega

private def iterOption {ι : Type*} (e : ι → Option ι) : ℕ → ι → Option ι
  | 0, x => some x
  | n + 1, x => (iterOption e n x).bind e

private lemma iterOption_add {ι : Type*} (e : ι → Option ι) (a b : ℕ) (x : ι) :
    iterOption e (a + b) x = (iterOption e a x).bind (iterOption e b) := by
  induction b with
  | zero => simp [iterOption]
  | succ b ih =>
    rw [← Nat.add_assoc, iterOption, ih]
    cases iterOption e a x with
    | none => rfl
    | some y => rfl

private lemma iterOption_exists_of_le {ι : Type*} {ε : ι → ℕ} {e : ι → Option ι}
    (hnone : ∀ x, e x = none ↔ ε x = 0)
    (hstep : ∀ x y, e x = some y → ε y + 1 = ε x) :
    ∀ (n : ℕ) (x : ι), n ≤ ε x → ∃ y, iterOption e n x = some y ∧ ε y + n = ε x := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact ⟨x, rfl, Nat.add_zero _⟩
  | succ n ih =>
    intro x hle
    obtain ⟨y, hy, hεy⟩ := ih x (by omega)
    have hy_pos : ε y ≠ 0 := by omega
    have hne : e y ≠ none := fun h => hy_pos ((hnone y).mp h)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
    have hεz := hstep y z hz
    refine ⟨z, ?_, by omega⟩
    simp [iterOption, hy, hz]

private lemma iterOption_eps {ι : Type*} {ε : ι → ℕ} {e : ι → Option ι}
    (hstep : ∀ x y, e x = some y → ε y + 1 = ε x) :
    ∀ (n : ℕ) (x y : ι), iterOption e n x = some y → ε y + n = ε x := by
  intro n
  induction n with
  | zero =>
    intro x y h
    injection h with h
    subst h
    exact Nat.add_zero _
  | succ n ih =>
    intro x y h
    simp only [iterOption] at h
    cases hx : iterOption e n x with
    | none => simp [hx] at h
    | some z =>
      simp only [hx, Option.bind_some] at h
      have hz := ih x z hx
      have hy := hstep z y h
      omega

private lemma iterOption_inj {ι : Type*} {e : ι → Option ι}
    (hinj : ∀ x₁ x₂ y, e x₁ = some y → e x₂ = some y → x₁ = x₂) :
    ∀ (n : ℕ) {x₁ x₂ y : ι},
      iterOption e n x₁ = some y → iterOption e n x₂ = some y → x₁ = x₂ := by
  intro n
  induction n with
  | zero =>
    intro x₁ x₂ y h1 h2
    injection h1 with h1
    injection h2 with h2
    exact h1.trans h2.symm
  | succ n ih =>
    intro x₁ x₂ y h1 h2
    simp only [iterOption] at h1 h2
    cases hx1 : iterOption e n x₁ with
    | none => simp [hx1] at h1
    | some z₁ =>
      cases hx2 : iterOption e n x₂ with
      | none => simp [hx2] at h2
      | some z₂ =>
        simp only [hx1, Option.bind_some] at h1
        simp only [hx2, Option.bind_some] at h2
        have hz : z₁ = z₂ := hinj z₁ z₂ y h1 h2
        subst hz
        exact ih hx1 hx2

private lemma exists_tail_reaching {ι : Type*} [Fintype ι] {ε : ι → ℕ} {e : ι → Option ι}
    (hstep : ∀ x y, e x = some y → ε y + 1 = ε x) (x : ι) :
    ∃ (t : ι) (n : ℕ), (∀ z, e z ≠ some t) ∧ iterOption e n t = some x := by
  classical
  let M : ℕ := Finset.univ.sup ε
  have haux : ∀ (d : ℕ) (y : ι), M - ε y ≤ d →
      ∃ (t : ι) (n : ℕ), (∀ z, e z ≠ some t) ∧ iterOption e n t = some y := by
    intro d
    induction d with
    | zero =>
      intro y hy
      refine ⟨y, 0, ?_, rfl⟩
      intro z hz
      have hε := hstep z y hz
      have hle : ε z ≤ M := Finset.le_sup (f := ε) (Finset.mem_univ z)
      omega
    | succ d ih =>
      intro y hy
      by_cases htail : ∀ z, e z ≠ some y
      · exact ⟨y, 0, htail, rfl⟩
      · push Not at htail
        obtain ⟨z, hz⟩ := htail
        have hε := hstep z y hz
        have hle : ε z ≤ M := Finset.le_sup (f := ε) (Finset.mem_univ z)
        obtain ⟨t, n, ht, hn⟩ := ih z (by omega)
        refine ⟨t, n + 1, ht, ?_⟩
        simp [iterOption, hn, hz]
  exact haux (M - ε x) x (le_refl _)

private lemma crystal_string_equiv {ι : Type*} [Fintype ι] (ε : ι → ℕ) (e : ι → Option ι)
    (hnone : ∀ x, e x = none ↔ ε x = 0)
    (hstep : ∀ x y, e x = some y → ε y + 1 = ε x)
    (hinj : ∀ x₁ x₂ y, e x₁ = some y → e x₂ = some y → x₁ = x₂) :
    ∃ Φ : (Σ t : {t : ι // ∀ z, e z ≠ some t}, Fin (ε t.1 + 1)) ≃ ι,
      (∀ p, ε (Φ p) = ε p.1.1 - p.2.val) ∧
      (∀ p, e (Φ p) =
        if h : p.2.val + 1 < ε p.1.1 + 1 then some (Φ ⟨p.1, ⟨p.2.val + 1, h⟩⟩) else none) := by
  classical
  let toFun : (Σ t : {t : ι // ∀ z, e z ≠ some t}, Fin (ε t.1 + 1)) → ι := fun p =>
    Classical.choose (iterOption_exists_of_le hnone hstep p.2.val p.1.1 (Nat.le_of_lt_succ p.2.2))
  have htoFun : ∀ p, iterOption e p.2.val p.1.1 = some (toFun p) ∧
      ε (toFun p) + p.2.val = ε p.1.1 := fun p =>
    Classical.choose_spec
      (iterOption_exists_of_le hnone hstep p.2.val p.1.1 (Nat.le_of_lt_succ p.2.2))
  have hbij : Function.Bijective toFun := by
    constructor
    · intro p₁ p₂ hEq
      have h1 := (htoFun p₁).1
      have h2 := (htoFun p₂).1
      rw [hEq] at h1
      have hle_case : ∀ (a b : Σ t : {t : ι // ∀ z, e z ≠ some t}, Fin (ε t.1 + 1)),
          a.2.val ≤ b.2.val →
          iterOption e a.2.val a.1.1 = some (toFun p₂) →
          iterOption e b.2.val b.1.1 = some (toFun p₂) → a = b := by
        intro a b hab ha hb
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hab
        rw [hd, iterOption_add] at hb
        cases hbd : iterOption e d b.1.1 with
        | none => simp [hbd] at hb
        | some w =>
          simp only [hbd, Option.bind_some] at hb
          have hwa : w = a.1.1 := iterOption_inj hinj a.2.val hb ha
          subst hwa
          cases d with
          | zero =>
            simp only [iterOption, Option.some.injEq] at hbd
            have h1eq : a.1 = b.1 := Subtype.ext hbd.symm
            have h2eq : a.2.val = b.2.val := by omega
            cases a; cases b
            simp only at h1eq h2eq
            subst h1eq
            congr 1
            exact Fin.ext h2eq
          | succ d' =>
            simp only [iterOption] at hbd
            cases hprev : iterOption e d' b.1.1 with
            | none => simp [hprev] at hbd
            | some u =>
              simp only [hprev, Option.bind_some] at hbd
              exact (a.1.2 u hbd).elim
      by_cases hle : p₁.2.val ≤ p₂.2.val
      · exact hle_case p₁ p₂ hle h1 h2
      · exact (hle_case p₂ p₁ (by omega) h2 h1).symm
    · intro x
      obtain ⟨t, n, ht, hn⟩ := exists_tail_reaching hstep x
      have hε := iterOption_eps hstep n t x hn
      let p : Σ t : {t : ι // ∀ z, e z ≠ some t}, Fin (ε t.1 + 1) :=
        ⟨⟨t, ht⟩, ⟨n, by dsimp; omega⟩⟩
      refine ⟨p, ?_⟩
      have hp := (htoFun p).1
      rw [hn] at hp
      exact Option.some.inj hp.symm
  refine ⟨Equiv.ofBijective toFun hbij, ?_, ?_⟩
  · intro p
    simp only [Equiv.ofBijective_apply]
    have hε := (htoFun p).2
    omega
  · intro p
    simp only [Equiv.ofBijective_apply]
    by_cases h : p.2.val + 1 < ε p.1.1 + 1
    · rw [dif_pos h]
      have hp := (htoFun p).1
      have hnext := (htoFun ⟨p.1, ⟨p.2.val + 1, h⟩⟩).1
      simp only [iterOption, hp, Option.bind_some] at hnext
      exact hnext
    · rw [dif_neg h]
      have hε := (htoFun p).2
      exact (hnone (toFun p)).mpr (by omega)

private lemma crystal_tail_card_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℕ) (e : ι → Option ι)
    (hnone : ∀ x, e x = none ↔ ε x = 0)
    (hstep : ∀ x y, e x = some y → ε y + 1 = ε x)
    (hinj : ∀ x₁ x₂ y, e x₁ = some y → e x₂ = some y → x₁ = x₂)
    (k : ℕ) :
    (Finset.univ.filter (fun x => ε x = k ∧ ∀ z, e z ≠ some x)).card +
      (Finset.univ.filter (fun x => ε x = k + 1)).card =
      (Finset.univ.filter (fun x => ε x = k)).card := by
  let A := Finset.univ.filter (fun x => ε x = k ∧ ∀ z, e z ≠ some x)
  let B := Finset.univ.filter (fun x => ε x = k ∧ ∃ z, e z = some x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    obtain ⟨z, hz⟩ := h2.2
    exact h1.2 z hz
  have hunion : A ∪ B = Finset.univ.filter (fun x => ε x = k) := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : ∃ z, e z = some x
    · simp [h]
    · push Not at h
      simp [h]
  have hBcard : B.card = (Finset.univ.filter (fun x => ε x = k + 1)).card := by
    symm
    refine Finset.card_bij (fun z hz =>
      Option.get (e z) (Option.isSome_iff_ne_none.mpr fun h0 => by
        have := (hnone z).mp h0
        have hz' := (Finset.mem_filter.mp hz).2
        omega)) ?_ ?_ ?_
    · intro z hz
      have hz' : ε z = k + 1 := (Finset.mem_filter.mp hz).2
      have hne : e z ≠ none := fun h0 => by have := (hnone z).mp h0; omega
      set y := Option.get (e z) (Option.isSome_iff_ne_none.mpr hne)
      have hy : e z = some y := (Option.some_get _).symm
      have hεy := hstep z y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ⟨z, hy⟩⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      have hne₁ : e z₁ ≠ none := fun h0 => by
        have := (hnone z₁).mp h0; have := (Finset.mem_filter.mp hz₁).2; omega
      have hne₂ : e z₂ ≠ none := fun h0 => by
        have := (hnone z₂).mp h0; have := (Finset.mem_filter.mp hz₂).2; omega
      have h1 : e z₁ = some (Option.get (e z₁) (Option.isSome_iff_ne_none.mpr hne₁)) :=
        (Option.some_get _).symm
      have h2 : e z₂ = some (Option.get (e z₂) (Option.isSome_iff_ne_none.mpr hne₂)) :=
        (Option.some_get _).symm
      rw [hEq] at h1
      exact hinj z₁ z₂ _ h1 h2
    · intro y hy
      obtain ⟨hεy, z, hz⟩ := (Finset.mem_filter.mp hy).2
      have hεz := hstep z y hz
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      simp [hz]
  convert (by rw [← hunion, Finset.card_union_of_disjoint hdisj, hBcard] :
    A.card + (Finset.univ.filter (fun x => ε x = k + 1)).card =
      (Finset.univ.filter (fun x => ε x = k)).card)

private lemma card_tail_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℕ) (e : ι → Option ι) (k : ℕ) :
    Fintype.card {t : {t : ι // ∀ z, e z ≠ some t} // ε t.1 = k} =
      (Finset.univ.filter (fun x : ι => ε x = k ∧ ∀ z, e z ≠ some x)).card := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun t => ⟨t.1.1, t.2, t.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma crystal_iso_of_card_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ε₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
    (ε₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂)
    (hnone₁ : ∀ x, e₁ x = none ↔ ε₁ x = 0)
    (hstep₁ : ∀ x y, e₁ x = some y → ε₁ y + 1 = ε₁ x)
    (hinj₁ : ∀ x₁ x₂ y, e₁ x₁ = some y → e₁ x₂ = some y → x₁ = x₂)
    (hnone₂ : ∀ x, e₂ x = none ↔ ε₂ x = 0)
    (hstep₂ : ∀ x y, e₂ x = some y → ε₂ y + 1 = ε₂ x)
    (hinj₂ : ∀ x₁ x₂ y, e₂ x₁ = some y → e₂ x₂ = some y → x₁ = x₂)
    (hcard : ∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x = k)).card =
      (Finset.univ.filter (fun y => ε₂ y = k)).card) :
    ∃ ψ : ι₁ ≃ ι₂, (∀ x, ε₂ (ψ x) = ε₁ x) ∧ (∀ x, e₂ (ψ x) = (e₁ x).map ψ) := by
  classical
  have hfib : ∀ k : ℕ,
      Nonempty ({t : {t : ι₁ // ∀ z, e₁ z ≠ some t} // ε₁ t.1 = k} ≃
        {t : {t : ι₂ // ∀ z, e₂ z ≠ some t} // ε₂ t.1 = k}) := by
    intro k
    apply Fintype.card_eq.mp
    have h1 := crystal_tail_card_add ε₁ e₁ hnone₁ hstep₁ hinj₁ k
    have h2 := crystal_tail_card_add ε₂ e₂ hnone₂ hstep₂ hinj₂ k
    have hc0 := hcard k
    have hc1 := hcard (k + 1)
    have hf1 := card_tail_fiber ε₁ e₁ k
    have hf2 := card_tail_fiber ε₂ e₂ k
    rw [hf1, hf2]
    omega
  let φ_fib : ∀ k : ℕ, {t : {t : ι₁ // ∀ z, e₁ z ≠ some t} // ε₁ t.1 = k} ≃
      {t : {t : ι₂ // ∀ z, e₂ z ≠ some t} // ε₂ t.1 = k} := fun k => Classical.choice (hfib k)
  let splitTail₁ : {t : ι₁ // ∀ z, e₁ z ≠ some t} ≃
      Σ k : ℕ, {t : {t : ι₁ // ∀ z, e₁ z ≠ some t} // ε₁ t.1 = k} :=
    { toFun := fun t => ⟨ε₁ t.1, ⟨t, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨k, ⟨t, ht⟩⟩ => by subst ht; rfl }
  let splitTail₂ : {t : ι₂ // ∀ z, e₂ z ≠ some t} ≃
      Σ k : ℕ, {t : {t : ι₂ // ∀ z, e₂ z ≠ some t} // ε₂ t.1 = k} :=
    { toFun := fun t => ⟨ε₂ t.1, ⟨t, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨k, ⟨t, ht⟩⟩ => by subst ht; rfl }
  let φ_tail : {t : ι₁ // ∀ z, e₁ z ≠ some t} ≃ {t : ι₂ // ∀ z, e₂ z ≠ some t} :=
    splitTail₁.trans ((Equiv.sigmaCongrRight φ_fib).trans splitTail₂.symm)
  have hφ_eps : ∀ t, ε₂ (φ_tail t).1 = ε₁ t.1 := fun t => (φ_fib (ε₁ t.1) ⟨t, rfl⟩).2
  obtain ⟨Φ₁, hΦ₁_eps, hΦ₁_e⟩ := crystal_string_equiv ε₁ e₁ hnone₁ hstep₁ hinj₁
  obtain ⟨Φ₂, hΦ₂_eps, hΦ₂_e⟩ := crystal_string_equiv ε₂ e₂ hnone₂ hstep₂ hinj₂
  let Ψ_sig : (Σ t : {t : ι₁ // ∀ z, e₁ z ≠ some t}, Fin (ε₁ t.1 + 1)) ≃
      (Σ t : {t : ι₂ // ∀ z, e₂ z ≠ some t}, Fin (ε₂ t.1 + 1)) :=
    { toFun := fun p => ⟨φ_tail p.1, ⟨p.2.val, by rw [hφ_eps p.1]; exact p.2.2⟩⟩
      invFun := fun q =>
        ⟨φ_tail.symm q.1, ⟨q.2.val, by
          rw [← hφ_eps (φ_tail.symm q.1), φ_tail.apply_symm_apply]; exact q.2.2⟩⟩
      left_inv := fun ⟨t, j⟩ => by
        apply Sigma.ext (φ_tail.symm_apply_apply t)
        have h : ε₁ (φ_tail.symm (φ_tail t)).1 + 1 = ε₁ t.1 + 1 := by
          rw [φ_tail.symm_apply_apply]
        exact (Fin.heq_ext_iff h).mpr rfl
      right_inv := fun ⟨t, j⟩ => by
        apply Sigma.ext (φ_tail.apply_symm_apply t)
        have h : ε₂ (φ_tail (φ_tail.symm t)).1 + 1 = ε₂ t.1 + 1 := by
          rw [φ_tail.apply_symm_apply]
        exact (Fin.heq_ext_iff h).mpr rfl }
  let ψ : ι₁ ≃ ι₂ := Φ₁.symm.trans (Ψ_sig.trans Φ₂)
  refine ⟨ψ, ?_, ?_⟩
  · intro x
    set p := Φ₁.symm x
    have hx : x = Φ₁ p := (Φ₁.apply_symm_apply x).symm
    have hψx : ψ x = Φ₂ (Ψ_sig p) := by simp [ψ, p]
    rw [hψx, hΦ₂_eps, hx, hΦ₁_eps]
    have h1 : ε₂ (Ψ_sig p).1.1 = ε₁ p.1.1 := hφ_eps p.1
    have h2 : (Ψ_sig p).2.val = p.2.val := rfl
    omega
  · intro x
    set p := Φ₁.symm x
    have hx : x = Φ₁ p := (Φ₁.apply_symm_apply x).symm
    have hψx : ψ x = Φ₂ (Ψ_sig p) := by simp [ψ, p]
    rw [hψx, hΦ₂_e, hx, hΦ₁_e]
    have h1 : ε₂ (Ψ_sig p).1.1 = ε₁ p.1.1 := hφ_eps p.1
    have h2 : (Ψ_sig p).2.val = p.2.val := rfl
    by_cases h : p.2.val + 1 < ε₁ p.1.1 + 1
    · have h' : (Ψ_sig p).2.val + 1 < ε₂ (Ψ_sig p).1.1 + 1 := by omega
      rw [dif_pos h', dif_pos h, Option.map_some]
      congr 1
      have hψnext : ψ (Φ₁ ⟨p.1, ⟨p.2.val + 1, h⟩⟩) = Φ₂ (Ψ_sig ⟨p.1, ⟨p.2.val + 1, h⟩⟩) := by
        simp [ψ]
      rw [hψnext]
      congr 1
    · have h' : ¬ ((Ψ_sig p).2.val + 1 < ε₂ (Ψ_sig p).1.1 + 1) := by omega
      rw [dif_neg h', dif_neg h, Option.map_none]

private lemma part1_filtration_and_uniqueness :
    ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]
      (E : V →ₗ[K] V) (ι₁ ι₂ : Type) [Fintype ι₁] [Fintype ι₂]
      (b₁ : Module.Basis ι₁ K V) (ε₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
      (b₂ : Module.Basis ι₂ K V) (ε₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂),
      IsPerfectBasis E b₁ ε₁ e₁ →
      IsPerfectBasis E b₂ ε₂ e₂ →
      (∀ k : ℕ, LinearMap.ker (E ^ k) = Submodule.span K (b₁ '' {x | ε₁ x < k})) ∧
      (∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x = k)).card =
        (Finset.univ.filter (fun y => ε₂ y = k)).card) ∧
      (∃ ψ : ι₁ ≃ ι₂, (∀ x, ε₂ (ψ x) = ε₁ x) ∧ (∀ x, e₂ (ψ x) = (e₁ x).map ψ)) := by
  intro K _ V _ _ E ι₁ ι₂ _ _ b₁ ε₁ e₁ b₂ ε₂ e₂ hb₁ hb₂
  have hcard := card_filter_eps_eq hb₁ hb₂
  refine ⟨perfectBasis_ker_eq_span hb₁, hcard, ?_⟩
  exact crystal_iso_of_card_eq ε₁ e₁ ε₂ e₂
    hb₁.2.1 (fun x y h => (hb₁.2.2.1 x y h).1) hb₁.2.2.2
    hb₂.2.1 (fun x y h => (hb₂.2.2.1 x y h).1) hb₂.2.2.2
    hcard

end Part1

section Part2

private lemma part2_naive_tensor_fails :
    ∀ (K : Type) [Field K]
      (V W : Type) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (E₁ : V →ₗ[K] V) (E₂ : W →ₗ[K] W)
      (ι₁ ι₂ : Type)
      (b₁ : Module.Basis ι₁ K V) (ε₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
      (b₂ : Module.Basis ι₂ K W) (ε₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂),
      IsPerfectBasis E₁ b₁ ε₁ e₁ →
      IsPerfectBasis E₂ b₂ ε₂ e₂ →
      (∃ x : ι₁, ε₁ x = 1) →
      (∃ y : ι₂, ε₂ y = 1) →
      ¬ ∃ (ε : ι₁ × ι₂ → ℕ) (eTilde : ι₁ × ι₂ → Option (ι₁ × ι₂)),
        IsPerfectBasis (tensorLieAction E₁ E₂) (b₁.tensorProduct b₂) ε eTilde := by
  intro K _ V W _ _ _ _ E₁ E₂ ι₁ ι₂ b₁ ε₁ e₁ b₂ ε₂ e₂ hb₁ hb₂ ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩
  rintro ⟨ε, eTilde, hpb⟩
  have hx₁_ne : e₁ x₁ ≠ none := fun h => by have := (hb₁.2.1 x₁).mp h; omega
  obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.mp hx₁_ne
  obtain ⟨hεx₀, c₁, hc₁, hrem₁⟩ := hb₁.2.2.1 x₁ x₀ hx₀
  have hεx₀_zero : ε₁ x₀ = 0 := by omega
  have hEx₁ : E₁ (b₁ x₁) = c₁ • b₁ x₀ := by
    rw [hεx₀_zero] at hrem₁
    simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot, sub_eq_zero] at hrem₁
    exact hrem₁
  have hEx₀ : E₁ (b₁ x₀) = 0 := by
    have h := hb₁.1 x₀
    rw [hεx₀_zero, zero_add, pow_one] at h
    exact h
  have hy₁_ne : e₂ y₁ ≠ none := fun h => by have := (hb₂.2.1 y₁).mp h; omega
  obtain ⟨y₀, hy₀⟩ := Option.ne_none_iff_exists'.mp hy₁_ne
  obtain ⟨hεy₀, c₂, hc₂, hrem₂⟩ := hb₂.2.2.1 y₁ y₀ hy₀
  have hεy₀_zero : ε₂ y₀ = 0 := by omega
  have hEy₁ : E₂ (b₂ y₁) = c₂ • b₂ y₀ := by
    rw [hεy₀_zero] at hrem₂
    simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot, sub_eq_zero] at hrem₂
    exact hrem₂
  have hEy₀ : E₂ (b₂ y₀) = 0 := by
    have h := hb₂.1 y₀
    rw [hεy₀_zero, zero_add, pow_one] at h
    exact h
  let b := b₁.tensorProduct b₂
  let E := tensorLieAction E₁ E₂
  have hE_calc : ∀ p : ι₁ × ι₂, ∀ c : K, c ≠ 0 → E (b p) = c • b (x₀, y₀) →
      eTilde p = some (x₀, y₀) := by
    intro p c hc hEp
    have hEp_ne : E (b p) ≠ 0 := by
      rw [hEp]
      exact smul_ne_zero hc (b.ne_zero (x₀, y₀))
    have hεp_ne : ε p ≠ 0 := by
      intro h0
      have h1 := hpb.1 p
      rw [h0, zero_add, pow_one] at h1
      exact hEp_ne h1
    have hp_ne : eTilde p ≠ none := fun h => hεp_ne ((hpb.2.1 p).mp h)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hp_ne
    obtain ⟨_, d, hd, hrem⟩ := hpb.2.2.1 p q hq
    have hq_coord : b.repr (E (b p) - d • b q) q = 0 := by
      by_contra hne
      have hlt : ε q < ε q := (repr_mem_span_iff b _ _).mp hrem q hne
      exact Nat.lt_irrefl _ hlt
    rw [hEp, map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, b.repr_self, b.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, smul_eq_mul, mul_one, sub_eq_zero] at hq_coord
    have hq_eq : q = (x₀, y₀) := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne, mul_zero] at hq_coord
      exact hd hq_coord.symm
    rw [hq, hq_eq]
  have hE1 : E (b (x₁, y₀)) = c₁ • b (x₀, y₀) := by
    simp only [E, b, tensorLieAction, Module.Basis.tensorProduct_apply, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, hEx₁, hEy₀, TensorProduct.tmul_zero, add_zero,
      TensorProduct.smul_tmul']
  have hE2 : E (b (x₀, y₁)) = c₂ • b (x₀, y₀) := by
    simp only [E, b, tensorLieAction, Module.Basis.tensorProduct_apply, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, hEx₀, hEy₁, TensorProduct.zero_tmul, zero_add,
      TensorProduct.tmul_smul]
  have heq1 := hE_calc (x₁, y₀) c₁ hc₁ hE1
  have heq2 := hE_calc (x₀, y₁) c₂ hc₂ hE2
  have hpair := hpb.2.2.2 (x₁, y₀) (x₀, y₁) (x₀, y₀) heq1 heq2
  have hx_eq : x₁ = x₀ := congrArg Prod.fst hpair
  rw [hx_eq] at hx₁
  omega

end Part2

section Part3

private lemma part3_kashiwara_tensor_crystal :
    ∀ (ι₁ ι₂ : Type) (ε₁ φ₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
      (ε₂ φ₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂),
      IsCrystal ε₁ φ₁ e₁ →
      IsCrystal ε₂ φ₂ e₂ →
      IsCrystal (tensorCrystalEps ε₁ φ₁ ε₂) (tensorCrystalPhi φ₁ ε₂ φ₂)
        (tensorCrystalETilde φ₁ ε₂ e₁ e₂) := by
  intro ι₁ ι₂ ε₁ φ₁ e₁ ε₂ φ₂ e₂ hc₁ hc₂
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, y⟩
    simp only [tensorCrystalETilde, tensorCrystalEps]
    by_cases h : ε₂ y ≤ φ₁ x
    · rw [if_pos h, Option.map_eq_none_iff, hc₁.1 x]
      omega
    · rw [if_neg h, Option.map_eq_none_iff, hc₂.1 y]
      omega
  · intro ⟨x, y⟩ ⟨x', y'⟩ he
    simp only [tensorCrystalETilde] at he
    by_cases h : ε₂ y ≤ φ₁ x
    · rw [if_pos h, Option.map_eq_some_iff] at he
      obtain ⟨a, ha, hpair⟩ := he
      injection hpair with hax hay
      subst hax; subst hay
      have h1 := hc₁.2.1 x a ha
      simp only [tensorCrystalEps, tensorCrystalPhi]
      omega
    · rw [if_neg h, Option.map_eq_some_iff] at he
      obtain ⟨b, hb, hpair⟩ := he
      injection hpair with hbx hby
      subst hbx; subst hby
      have h2 := hc₂.2.1 y b hb
      simp only [tensorCrystalEps, tensorCrystalPhi]
      omega
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x', y'⟩ h1 h2
    simp only [tensorCrystalETilde] at h1 h2
    by_cases hc1 : ε₂ y₁ ≤ φ₁ x₁ <;> by_cases hc2 : ε₂ y₂ ≤ φ₁ x₂
    · rw [if_pos hc1, Option.map_eq_some_iff] at h1
      rw [if_pos hc2, Option.map_eq_some_iff] at h2
      obtain ⟨a₁, ha₁, hp₁⟩ := h1
      obtain ⟨a₂, ha₂, hp₂⟩ := h2
      injection hp₁ with hax₁ hay₁
      injection hp₂ with hax₂ hay₂
      subst hax₁; subst hay₁; subst hay₂
      rw [hax₂] at ha₂
      have hx := hc₁.2.2 x₁ x₂ a₁ ha₁ ha₂
      subst hx; rfl
    · rw [if_pos hc1, Option.map_eq_some_iff] at h1
      rw [if_neg hc2, Option.map_eq_some_iff] at h2
      obtain ⟨a₁, ha₁, hp₁⟩ := h1
      obtain ⟨b₂, hb₂, hp₂⟩ := h2
      injection hp₁ with hax₁ hay₁
      injection hp₂ with hax₂ hay₂
      subst hax₁; subst hay₁
      have h1' := hc₁.2.1 x₁ a₁ ha₁
      have h2' := hc₂.2.1 y₂ b₂ hb₂
      rw [← hax₂] at h1'
      rw [hay₂] at h2'
      omega
    · rw [if_neg hc1, Option.map_eq_some_iff] at h1
      rw [if_pos hc2, Option.map_eq_some_iff] at h2
      obtain ⟨b₁, hb₁, hp₁⟩ := h1
      obtain ⟨a₂, ha₂, hp₂⟩ := h2
      injection hp₁ with hax₁ hay₁
      injection hp₂ with hax₂ hay₂
      subst hax₁; subst hay₁
      have h1' := hc₂.2.1 y₁ b₁ hb₁
      have h2' := hc₁.2.1 x₂ a₂ ha₂
      rw [hax₂] at h2'
      rw [← hay₂] at h1'
      omega
    · rw [if_neg hc1, Option.map_eq_some_iff] at h1
      rw [if_neg hc2, Option.map_eq_some_iff] at h2
      obtain ⟨b₁, hb₁, hp₁⟩ := h1
      obtain ⟨b₂, hb₂, hp₂⟩ := h2
      injection hp₁ with hax₁ hay₁
      injection hp₂ with hax₂ hay₂
      subst hax₁; subst hay₁; subst hax₂
      rw [hay₂] at hb₂
      have hy := hc₂.2.2 y₁ y₂ b₁ hb₁ hb₂
      subst hy; rfl

end Part3

section Part4

private def sl2LowerOp (p : ℕ) (K : Type*) [CommSemiring K] :
    (Fin (p + 1) → K) →ₗ[K] (Fin (p + 1) → K) where
  toFun v i :=
    if h : 0 < i.val then ((i.val * (p + 1 - i.val) : ℕ) : K) * v ⟨i.val - 1, by omega⟩ else 0
  map_add' v w := by
    ext i
    simp only [Pi.add_apply]
    by_cases h : 0 < i.val
    · rw [dif_pos h, dif_pos h, dif_pos h, mul_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : 0 < i.val
    · rw [dif_pos h, dif_pos h, mul_left_comm]
    · rw [dif_neg h, dif_neg h, mul_zero]

private def sl2CartanOp (p : ℕ) (K : Type*) [CommRing K] :
    (Fin (p + 1) → K) →ₗ[K] (Fin (p + 1) → K) where
  toFun v i := (((p : ℤ) - 2 * (i.val : ℤ)) : K) * v i
  map_add' v w := by
    ext i
    simp only [Pi.add_apply, mul_add]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

private lemma sl2RaiseOp_basis (p : ℕ) (K : Type*) [Semiring K] (k : Fin (p + 1)) :
    sl2RaiseOp p K (Pi.basisFun K (Fin (p + 1)) k) =
      if h : 0 < k.val then Pi.basisFun K (Fin (p + 1)) ⟨k.val - 1, by omega⟩ else 0 := by
  ext i
  have hk_lt := k.isLt
  have hi_lt := i.isLt
  simp only [sl2RaiseOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply]
  by_cases hk : 0 < k.val
  · rw [dif_pos hk]
    by_cases hi : i.val < p
    · rw [dif_pos hi, Pi.single_apply, Pi.single_apply]
      by_cases heq : i.val + 1 = k.val
      · have h1 : (⟨i.val + 1, by omega⟩ : Fin (p + 1)) = k := Fin.ext heq
        have h2 : i = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [if_pos h1, if_pos h2]
      · have h1 : (⟨i.val + 1, by omega⟩ : Fin (p + 1)) ≠ k := fun h => heq (congrArg Fin.val h)
        have h2 : i ≠ ⟨k.val - 1, by omega⟩ := fun h => heq (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [if_neg h1, if_neg h2]
    · rw [dif_neg hi, Pi.single_apply]
      have h2 : i ≠ ⟨k.val - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [h2]
  · rw [dif_neg hk, Pi.zero_apply]
    by_cases hi : i.val < p
    · rw [dif_pos hi, Pi.single_apply]
      have h1 : (⟨i.val + 1, by omega⟩ : Fin (p + 1)) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [h1]
    · rw [dif_neg hi]

private lemma sl2CartanOp_basis (p : ℕ) (K : Type*) [CommRing K] (k : Fin (p + 1)) :
    sl2CartanOp p K (Pi.basisFun K (Fin (p + 1)) k) =
      (((p : ℤ) - 2 * (k.val : ℤ)) : K) • Pi.basisFun K (Fin (p + 1)) k := by
  ext i
  simp only [sl2CartanOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

private lemma sl2RaiseOp_pow_basis (p : ℕ) (K : Type*) [Semiring K] :
    ∀ (n : ℕ) (k : Fin (p + 1)),
      (sl2RaiseOp p K ^ n) (Pi.basisFun K (Fin (p + 1)) k) =
        if h : n ≤ k.val then Pi.basisFun K (Fin (p + 1)) ⟨k.val - n, by omega⟩ else 0 := by
  intro n
  induction n with
  | zero =>
    intro k
    simp
  | succ n ih =>
    intro k
    have hk_lt := k.isLt
    rw [pow_succ, Module.End.mul_apply, sl2RaiseOp_basis]
    by_cases hk : 0 < k.val
    · rw [dif_pos hk, ih]
      by_cases hle : n + 1 ≤ k.val
      · have hle' : n ≤ (⟨k.val - 1, by omega⟩ : Fin (p + 1)).val := by dsimp; omega
        rw [dif_pos hle, dif_pos hle']
        congr 1
        exact Fin.ext (by dsimp; omega)
      · have hle' : ¬ (n ≤ (⟨k.val - 1, by omega⟩ : Fin (p + 1)).val) := by dsimp; omega
        rw [dif_neg hle, dif_neg hle']
    · rw [dif_neg hk, map_zero, dif_neg (by omega)]

private lemma sl2_comm_EF (p : ℕ) (K : Type*) [CommRing K] (v : Fin (p + 1) → K) :
    sl2RaiseOp p K (sl2LowerOp p K v) - sl2LowerOp p K (sl2RaiseOp p K v) = sl2CartanOp p K v := by
  ext i
  have hi_lt := i.isLt
  simp only [Pi.sub_apply, sl2RaiseOp, sl2LowerOp, sl2CartanOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi0 : 0 < i.val <;> by_cases hip : i.val < p
  · rw [dif_pos hip, dif_pos (Nat.succ_pos i.val), dif_pos hi0, dif_pos (by omega : i.val - 1 < p)]
    have hidx1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by simp only; omega)
    have hidx2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by simp only; omega)
    rw [hidx1, hidx2, ← sub_mul]
    congr 1
    have h1 : ((p - i.val : ℕ) : K) = (p : K) - (i.val : K) := by
      have : (p - i.val : ℕ) + i.val = p := by omega
      have hK : ((p - i.val : ℕ) : K) + (i.val : K) = (p : K) := by rw [← Nat.cast_add, this]
      exact eq_sub_of_add_eq hK
    have h2 : ((p + 1 - i.val : ℕ) : K) = (p : K) + 1 - (i.val : K) := by
      have : (p + 1 - i.val : ℕ) + i.val = p + 1 := by omega
      have hK : ((p + 1 - i.val : ℕ) : K) + (i.val : K) = (p : K) + 1 := by
        rw [← Nat.cast_add, this, Nat.cast_add, Nat.cast_one]
      exact eq_sub_of_add_eq hK
    push_cast
    rw [h1, h2]
    ring
  · rw [dif_neg hip, dif_pos hi0, dif_pos (by omega : i.val - 1 < p)]
    have hidx2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by dsimp; omega)
    rw [hidx2, zero_sub, ← neg_mul]
    congr 1
    have hi_eq : i.val = p := by omega
    rw [hi_eq]
    have hsub : p + 1 - p = 1 := by omega
    rw [hsub, mul_one]
    push_cast
    ring
  · rw [dif_pos hip, dif_pos (Nat.succ_pos i.val), dif_neg hi0, sub_zero]
    have hidx1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by simp only; omega)
    rw [hidx1]
    congr 1
    have hi_eq : i.val = 0 := by omega
    rw [hi_eq]
    simp
  · rw [dif_neg hip, dif_neg hi0, sub_zero]
    have hi_eq : i.val = 0 := by omega
    have hp_eq : p = 0 := by omega
    simp [hi_eq, hp_eq]

private lemma sl2_comm_HF (p : ℕ) (K : Type*) [CommRing K] (v : Fin (p + 1) → K) :
    sl2CartanOp p K (sl2LowerOp p K v) =
      sl2LowerOp p K (sl2CartanOp p K v) - (2 : K) • sl2LowerOp p K v := by
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sl2CartanOp, sl2LowerOp,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte]
    have h1 : ((i.val - 1 : ℕ) : K) = (i.val : K) - 1 := by
      have : (i.val - 1 : ℕ) + 1 = i.val := by omega
      have hK : ((i.val - 1 : ℕ) : K) + ((1 : ℕ) : K) = (i.val : K) := by rw [← Nat.cast_add, this]
      rw [Nat.cast_one] at hK
      exact eq_sub_of_add_eq hK
    push_cast
    rw [h1]
    ring
  · simp only [hi, ↓reduceDIte]
    ring

private lemma tensor_comm_EF {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (E₁ F₁ H₁ : V →ₗ[K] V) (E₂ F₂ H₂ : W →ₗ[K] W)
    (h1 : ∀ v, E₁ (F₁ v) - F₁ (E₁ v) = H₁ v)
    (h2 : ∀ w, E₂ (F₂ w) - F₂ (E₂ w) = H₂ w)
    (t : TensorProduct K V W) :
    tensorLieAction E₁ E₂ (tensorLieAction F₁ F₂ t) -
      tensorLieAction F₁ F₂ (tensorLieAction E₁ E₂ t) =
      tensorLieAction H₁ H₂ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    simp only [tensorLieAction, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
      LinearMap.id_apply]
    have hv : E₁ (F₁ v) ⊗ₜ[K] w - F₁ (E₁ v) ⊗ₜ[K] w = H₁ v ⊗ₜ[K] w := by
      rw [← TensorProduct.sub_tmul, h1 v]
    have hw : v ⊗ₜ[K] E₂ (F₂ w) - v ⊗ₜ[K] F₂ (E₂ w) = v ⊗ₜ[K] H₂ w := by
      rw [← TensorProduct.tmul_sub, h2 w]
    rw [← hv, ← hw]
    abel
  | add x y ihx ihy =>
    simp only [map_add]
    rw [← ihx, ← ihy]
    abel

private lemma tensor_comm_HF {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F₁ H₁ : V →ₗ[K] V) (F₂ H₂ : W →ₗ[K] W)
    (h1 : ∀ v, H₁ (F₁ v) = F₁ (H₁ v) - (2 : K) • F₁ v)
    (h2 : ∀ w, H₂ (F₂ w) = F₂ (H₂ w) - (2 : K) • F₂ w)
    (t : TensorProduct K V W) :
    tensorLieAction H₁ H₂ (tensorLieAction F₁ F₂ t) =
      tensorLieAction F₁ F₂ (tensorLieAction H₁ H₂ t) - (2 : K) • tensorLieAction F₁ F₂ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    simp only [tensorLieAction, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
      LinearMap.id_apply, h1 v, h2 w, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
    abel
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy, smul_add]
    abel

private lemma sl2_pow_weight {K U : Type*} [CommRing K] [AddCommGroup U] [Module K U]
    (F H : U →ₗ[K] U)
    (hHF : ∀ u, H (F u) = F (H u) - (2 : K) • F u)
    {u : U} {m : ℤ} (hu : H u = (m : K) • u) :
    ∀ d : ℕ, H ((F ^ d) u) = (((m - 2 * (d : ℤ)) : ℤ) : K) • (F ^ d) u := by
  intro d
  induction d with
  | zero => simpa using hu
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, hHF, ih, map_smul, ← sub_smul]
    congr 1
    push_cast
    ring

private lemma sl2_raise_pow_lower {K U : Type*} [CommRing K] [AddCommGroup U] [Module K U]
    (E F H : U →ₗ[K] U)
    (hEF : ∀ u, E (F u) - F (E u) = H u)
    (hHF : ∀ u, H (F u) = F (H u) - (2 : K) • F u)
    {u : U} {m : ℕ} (hEu : E u = 0) (hHu : H u = ((m : ℤ) : K) • u) :
    ∀ d : ℕ, d ≤ m →
      E ((F ^ (d + 1)) u) = (((d + 1) * (m - d) : ℕ) : K) • (F ^ d) u := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, one_mul, Nat.sub_zero]
    have h := hEF u
    rw [hEu, map_zero, sub_zero] at h
    rw [h, hHu]
    simp
  | succ d ih =>
    intro hle
    rw [pow_succ', Module.End.mul_apply]
    have hcomm := hEF ((F ^ (d + 1)) u)
    have hE_eq : E (F ((F ^ (d + 1)) u)) = F (E ((F ^ (d + 1)) u)) + H ((F ^ (d + 1)) u) :=
      eq_add_of_sub_eq' hcomm
    rw [hE_eq, ih (by omega), map_smul, ← Module.End.mul_apply, ← pow_succ',
      sl2_pow_weight F H hHF hHu (d + 1), ← add_smul]
    congr 1
    have h1 : ((m - d : ℕ) : K) = (m : K) - (d : K) := by
      have : (m - d : ℕ) + d = m := by omega
      have hK : ((m - d : ℕ) : K) + (d : K) = (m : K) := by rw [← Nat.cast_add, this]
      exact eq_sub_of_add_eq hK
    have h2 : ((m - (d + 1) : ℕ) : K) = (m : K) - ((d : K) + 1) := by
      have : (m - (d + 1) : ℕ) + (d + 1) = m := by omega
      have hK : ((m - (d + 1) : ℕ) : K) + ((d + 1 : ℕ) : K) = (m : K) := by rw [← Nat.cast_add, this]
      rw [Nat.cast_add, Nat.cast_one] at hK
      exact eq_sub_of_add_eq hK
    push_cast
    rw [h1, h2]
    ring

private lemma sl2_pow_raise_pow_lower {K U : Type*} [Field K] [CharZero K]
    [AddCommGroup U] [Module K U]
    (E F H : U →ₗ[K] U)
    (hEF : ∀ u, E (F u) - F (E u) = H u)
    (hHF : ∀ u, H (F u) = F (H u) - (2 : K) • F u)
    {u : U} {m : ℕ} (hEu : E u = 0) (hHu : H u = ((m : ℤ) : K) • u) :
    ∀ d : ℕ, d ≤ m → ∃ c : K, c ≠ 0 ∧ (E ^ d) ((F ^ d) u) = c • u := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨1, one_ne_zero, by simp⟩
  | succ d ih =>
    intro hle
    obtain ⟨c, hc, hpow⟩ := ih (by omega)
    have hstep := sl2_raise_pow_lower E F H hEF hHF hEu hHu d (by omega)
    have hc' : (((d + 1) * (m - d) : ℕ) : K) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    refine ⟨(((d + 1) * (m - d) : ℕ) : K) * c, mul_ne_zero hc' hc, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hstep, map_smul, hpow, smul_smul]

private lemma sl2_pow_raise_gt_zero {K U : Type*} [CommRing K] [AddCommGroup U] [Module K U]
    (E F H : U →ₗ[K] U)
    (hEF : ∀ u, E (F u) - F (E u) = H u)
    (hHF : ∀ u, H (F u) = F (H u) - (2 : K) • F u)
    {u : U} {m : ℕ} (hEu : E u = 0) (hHu : H u = ((m : ℤ) : K) • u) :
    ∀ d : ℕ, d ≤ m → (E ^ (d + 1)) ((F ^ d) u) = 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    simpa using hEu
  | succ d ih =>
    intro hle
    rw [pow_succ, Module.End.mul_apply, sl2_raise_pow_lower E F H hEF hHF hEu hHu d (by omega),
      map_smul, ih (by omega), smul_zero]

private lemma eigenspace_sum_zero {K U ι : Type*} [Field K] [DecidableEq K]
    [AddCommGroup U] [Module K U]
    (H : U →ₗ[K] U) (v : ι → U) (lam : ι → K)
    (heig : ∀ i, H (v i) = lam i • v i) :
    ∀ (s : Finset ι) (c : ι → K),
      (∑ i ∈ s, c i • v i) = 0 →
      ∀ μ : K, (∑ i ∈ s.filter (fun i => lam i = μ), c i • v i) = 0 := by
  intro s
  induction hcard : (s.image lam).card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro c hsum μ
    by_cases hμ : μ ∈ s.image lam
    · by_cases hsing : (s.image lam).card ≤ 1
      · have hall : ∀ i ∈ s, lam i = μ := by
          intro i hi
          have h1 : lam i ∈ s.image lam := Finset.mem_image_of_mem lam hi
          exact Finset.card_le_one.mp hsing (lam i) h1 μ hμ
        rw [Finset.filter_true_of_mem hall]
        exact hsum
      · obtain ⟨ν, hν_mem, hν_ne⟩ : ∃ ν ∈ s.image lam, ν ≠ μ := by
          by_contra hall
          push Not at hall
          have hsub : s.image lam ⊆ {μ} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have := Finset.card_le_card hsub
          simp at this
          omega
        let s' := s.filter (fun i => lam i ≠ ν)
        have himg_sub : s'.image lam ⊆ (s.image lam).erase ν := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hi' := Finset.mem_filter.mp hi
          exact Finset.mem_erase.mpr ⟨hi'.2, Finset.mem_image_of_mem lam hi'.1⟩
        have hlt : (s'.image lam).card < n := by
          rw [← hcard]
          exact lt_of_le_of_lt (Finset.card_le_card himg_sub) (Finset.card_erase_lt_of_mem hν_mem)
        have hsum' : ∑ i ∈ s', ((lam i - ν) * c i) • v i = 0 := by
          have hH : H (∑ i ∈ s, c i • v i) - ν • (∑ i ∈ s, c i • v i) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_zero]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hH
          have hterm : ∀ i ∈ s, H (c i • v i) - ν • (c i • v i) = ((lam i - ν) * c i) • v i := by
            intro i _
            rw [map_smul, heig i, smul_smul, smul_smul, ← sub_smul]
            congr 1; ring
          rw [Finset.sum_congr rfl hterm] at hH
          rw [← hH]
          refine Finset.sum_subset (Finset.filter_subset _ s) ?_
          intro i hi hnot
          simp only [s', Finset.mem_filter, hi, true_and, not_not] at hnot
          rw [hnot, sub_self, zero_mul, zero_smul]
        have hres := ih (s'.image lam).card hlt s' rfl (fun i => (lam i - ν) * c i) hsum' μ
        have hfilt : s'.filter (fun i => lam i = μ) = s.filter (fun i => lam i = μ) := by
          ext i
          simp only [s', Finset.mem_filter]
          constructor
          · rintro ⟨⟨hi, _⟩, hEq⟩; exact ⟨hi, hEq⟩
          · rintro ⟨hi, hEq⟩; exact ⟨⟨hi, by rw [hEq]; exact hν_ne.symm⟩, hEq⟩
        rw [hfilt] at hres
        have hfac : ∑ i ∈ s.filter (fun i => lam i = μ), ((lam i - ν) * c i) • v i =
            (μ - ν) • ∑ i ∈ s.filter (fun i => lam i = μ), c i • v i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2, smul_smul]
        rw [hfac] at hres
        exact (smul_eq_zero.mp hres).resolve_left (sub_ne_zero.mpr hν_ne.symm)
    · have hemp : s.filter (fun i => lam i = μ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi hEq
        exact hμ (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
      rw [hemp, Finset.sum_empty]

private lemma sl2_isCrystal (p : ℕ) : IsCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [sl2ETilde, sl2Eps]
    by_cases h : 0 < k.val
    · rw [dif_pos h]; simp only [reduceCtorEq, false_iff]; omega
    · rw [dif_neg h]; simp only [true_iff]; omega
  · intro k j h
    have hk_lt := k.isLt
    simp only [sl2ETilde, sl2Eps, sl2Phi] at h ⊢
    by_cases hk : 0 < k.val
    · rw [dif_pos hk] at h
      injection h with h
      subst h
      dsimp only
      omega
    · rw [dif_neg hk] at h; cases h
  · intro k₁ k₂ j h1 h2
    simp only [sl2ETilde] at h1 h2
    by_cases hk1 : 0 < k₁.val <;> by_cases hk2 : 0 < k₂.val
    · rw [dif_pos hk1] at h1
      rw [dif_pos hk2] at h2
      injection h1 with h1
      injection h2 with h2
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only at hv1 hv2
      exact Fin.ext (by omega)
    · rw [dif_neg hk2] at h2; cases h2
    · rw [dif_neg hk1] at h1; cases h1
    · rw [dif_neg hk1] at h1; cases h1

private noncomputable def cgHighVec (p q : ℕ) (K : Type*) [Field K]
    (r : ℕ) (hrp : r ≤ p) (hrq : r ≤ q) :
    TensorProduct K (Fin (p + 1) → K) (Fin (q + 1) → K) :=
  ∑ j : Fin (r + 1), ((-1 : K) ^ j.val) •
    (Pi.basisFun K (Fin (p + 1)) ⟨j.val, by omega⟩ ⊗ₜ[K]
      Pi.basisFun K (Fin (q + 1)) ⟨r - j.val, by omega⟩)

private lemma cgHighVec_ne_zero (p q : ℕ) (K : Type*) [Field K]
    (r : ℕ) (hrp : r ≤ p) (hrq : r ≤ q) :
    cgHighVec p q K r hrp hrq ≠ 0 := by
  intro h0
  let b := (Pi.basisFun K (Fin (p + 1))).tensorProduct (Pi.basisFun K (Fin (q + 1)))
  let idx0 : Fin (p + 1) × Fin (q + 1) := (⟨0, by omega⟩, ⟨r, by omega⟩)
  have hcoord := congrArg (fun t => b.repr t idx0) h0
  simp only [map_zero, Finsupp.zero_apply] at hcoord
  simp only [cgHighVec, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul] at hcoord
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + 1))] at hcoord
  · have htmul : Pi.basisFun K (Fin (p + 1)) ⟨0, by omega⟩ ⊗ₜ[K]
        Pi.basisFun K (Fin (q + 1)) ⟨r - 0, by omega⟩ = b idx0 := by
      simp [b, idx0, Module.Basis.tensorProduct_apply]
    rw [htmul, b.repr_self, Finsupp.single_eq_same] at hcoord
    simp at hcoord
  · intro j _ hj0
    let idxj : Fin (p + 1) × Fin (q + 1) := (⟨j.val, by omega⟩, ⟨r - j.val, by omega⟩)
    have htmul : Pi.basisFun K (Fin (p + 1)) ⟨j.val, by omega⟩ ⊗ₜ[K]
        Pi.basisFun K (Fin (q + 1)) ⟨r - j.val, by omega⟩ = b idxj := by
      simp [b, idxj, Module.Basis.tensorProduct_apply]
    have hne : idxj ≠ idx0 := by
      intro hEq
      have hf := congrArg (fun x => x.1.val) hEq
      exact hj0 (Fin.ext hf)
    rw [htmul, b.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma cgHighVec_raise_zero (p q : ℕ) (K : Type*) [Field K]
    (r : ℕ) (hrp : r ≤ p) (hrq : r ≤ q) :
    tensorLieAction (sl2RaiseOp p K) (sl2RaiseOp q K) (cgHighVec p q K r hrp hrq) = 0 := by
  simp only [cgHighVec, map_sum, map_smul]
  simp only [tensorLieAction, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    sl2RaiseOp_basis, smul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ j : Fin (r + 1), ((-1 : K) ^ j.val) •
      ((if h : 0 < j.val then Pi.basisFun K (Fin (p + 1)) ⟨j.val - 1, by omega⟩ else 0) ⊗ₜ[K]
        Pi.basisFun K (Fin (q + 1)) ⟨r - j.val, by omega⟩) =
      ∑ t : Fin r, ((-1 : K) ^ (t.val + 1)) •
        (Pi.basisFun K (Fin (p + 1)) ⟨t.val, by omega⟩ ⊗ₜ[K]
          Pi.basisFun K (Fin (q + 1)) ⟨r - (t.val + 1), by omega⟩) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, TensorProduct.zero_tmul, smul_zero,
      zero_add, Fin.val_succ, Nat.add_pos_right, zero_lt_one, Nat.add_sub_cancel]
  have hsum2 : ∑ j : Fin (r + 1), ((-1 : K) ^ j.val) •
      (Pi.basisFun K (Fin (p + 1)) ⟨j.val, by omega⟩ ⊗ₜ[K]
        (if h : 0 < r - j.val then Pi.basisFun K (Fin (q + 1)) ⟨r - j.val - 1, by omega⟩ else 0)) =
      ∑ t : Fin r, ((-1 : K) ^ t.val) •
        (Pi.basisFun K (Fin (p + 1)) ⟨t.val, by omega⟩ ⊗ₜ[K]
          Pi.basisFun K (Fin (q + 1)) ⟨r - (t.val + 1), by omega⟩) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : r - (Fin.last r).val = 0 := by simp
    simp only [hlast, lt_self_iff_false, ↓reduceDIte, TensorProduct.tmul_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : 0 < r - t.val := by omega
    simp only [Fin.val_castSucc, ht, ↓reduceDIte]
    have hsub : r - t.val - 1 = r - (t.val + 1) := by omega
    simp only [hsub]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]

private lemma cgHighVec_cartan (p q : ℕ) (K : Type*) [Field K]
    (r : ℕ) (hrp : r ≤ p) (hrq : r ≤ q) :
    tensorLieAction (sl2CartanOp p K) (sl2CartanOp q K) (cgHighVec p q K r hrp hrq) =
      (((p + q - 2 * r : ℕ) : ℤ) : K) • cgHighVec p q K r hrp hrq := by
  simp only [cgHighVec, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  simp only [tensorLieAction, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    sl2CartanOp_basis]
  rw [← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, ← add_smul,
    ← TensorProduct.smul_tmul', smul_smul, smul_smul]
  congr 1
  have h1 : ((r - j.val : ℕ) : K) = (r : K) - (j.val : K) := by
    have : (r - j.val : ℕ) + j.val = r := by omega
    have hK : ((r - j.val : ℕ) : K) + (j.val : K) = (r : K) := by rw [← Nat.cast_add, this]
    exact eq_sub_of_add_eq hK
  have h2 : ((p + q - 2 * r : ℕ) : K) = (p : K) + (q : K) - 2 * (r : K) := by
    have : (p + q - 2 * r : ℕ) + 2 * r = p + q := by omega
    have hK : ((p + q - 2 * r : ℕ) : K) + 2 * (r : K) = (p : K) + (q : K) := by
      have h2r : (2 : K) * (r : K) = ((2 * r : ℕ) : K) := by push_cast; rfl
      rw [h2r, ← Nat.cast_add, this, Nat.cast_add]
    exact eq_sub_of_add_eq hK
  push_cast
  rw [h1, h2]
  ring

private lemma part4_sl2_canonical_perfect_basis :
    ∀ (p q : ℕ) (K : Type) [Field K] [CharZero K],
      IsCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p) ∧
      IsPerfectBasis (sl2RaiseOp p K) (Pi.basisFun K (Fin (p + 1))) (sl2Eps p) (sl2ETilde p) ∧
      ∃ u : Module.Basis (Fin (p + 1) × Fin (q + 1)) K
          (TensorProduct K (Fin (p + 1) → K) (Fin (q + 1) → K)),
        IsPerfectBasis
          (tensorLieAction (sl2RaiseOp p K) (sl2RaiseOp q K))
          u
          (tensorCrystalEps (sl2Eps p) (sl2Phi p) (sl2Eps q))
          (tensorCrystalETilde (sl2Phi p) (sl2Eps q) (sl2ETilde p) (sl2ETilde q)) := by
  intro p q K _ _
  classical
  have hcr := sl2_isCrystal p
  have hpb_p : IsPerfectBasis (sl2RaiseOp p K) (Pi.basisFun K (Fin (p + 1)))
      (sl2Eps p) (sl2ETilde p) := by
    refine ⟨?_, hcr.1, ?_, hcr.2.2⟩
    · intro k
      rw [sl2RaiseOp_pow_basis, dif_neg (by simp [sl2Eps])]
    · intro k j hj
      refine ⟨(hcr.2.1 k j hj).1, 1, one_ne_zero, ?_⟩
      simp only [sl2ETilde] at hj
      by_cases hk : 0 < k.val
      · rw [dif_pos hk] at hj
        injection hj with hj
        subst hj
        rw [sl2RaiseOp_basis, dif_pos hk, one_smul, sub_self]
        exact Submodule.zero_mem _
      · rw [dif_neg hk] at hj; cases hj
  refine ⟨hcr, hpb_p, ?_⟩
  let E := tensorLieAction (sl2RaiseOp p K) (sl2RaiseOp q K)
  let F := tensorLieAction (sl2LowerOp p K) (sl2LowerOp q K)
  let H := tensorLieAction (sl2CartanOp p K) (sl2CartanOp q K)
  have hEF : ∀ t, E (F t) - F (E t) = H t :=
    tensor_comm_EF _ _ _ _ _ _ (sl2_comm_EF p K) (sl2_comm_EF q K)
  have hHF : ∀ t, H (F t) = F (H t) - (2 : K) • F t :=
    tensor_comm_HF _ _ _ _ (sl2_comm_HF p K) (sl2_comm_HF q K)
  let cgR : Fin (p + 1) × Fin (q + 1) → ℕ := fun x => min x.2.val (p - x.1.val)
  let cgD : Fin (p + 1) × Fin (q + 1) → ℕ :=
    fun x => tensorCrystalEps (sl2Eps p) (sl2Phi p) (sl2Eps q) x
  have hcgR_p : ∀ x, cgR x ≤ p := fun x => le_trans (min_le_right _ _) (Nat.sub_le _ _)
  have hcgR_q : ∀ x, cgR x ≤ q := fun x => le_trans (min_le_left _ _) (Nat.le_of_lt_succ x.2.2)
  have hcg_sum : ∀ x, cgR x + cgD x = x.1.val + x.2.val := by
    intro ⟨k, l⟩
    have hk := k.isLt; have hl := l.isLt
    simp only [cgR, cgD, tensorCrystalEps, sl2Eps, sl2Phi]
    omega
  have hcgD_le : ∀ x, cgD x ≤ p + q - 2 * cgR x := by
    intro ⟨k, l⟩
    have hk := k.isLt; have hl := l.isLt
    simp only [cgR, cgD, tensorCrystalEps, sl2Eps, sl2Phi]
    omega
  have hcg_inj : Function.Injective (fun x => (cgR x, cgD x)) := by
    intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ hEq
    have hk1 := k₁.isLt; have hl1 := l₁.isLt
    have hk2 := k₂.isLt; have hl2 := l₂.isLt
    have hR : min l₁.val (p - k₁.val) = min l₂.val (p - k₂.val) := congrArg Prod.fst hEq
    have hD : k₁.val + (l₁.val - (p - k₁.val)) = k₂.val + (l₂.val - (p - k₂.val)) :=
      congrArg Prod.snd hEq
    have hk : k₁.val = k₂.val := by omega
    have hl : l₁.val = l₂.val := by omega
    exact Prod.ext (Fin.ext hk) (Fin.ext hl)
  let uVec : Fin (p + 1) × Fin (q + 1) →
      TensorProduct K (Fin (p + 1) → K) (Fin (q + 1) → K) :=
    fun x => (F ^ (cgD x)) (cgHighVec p q K (cgR x) (hcgR_p x) (hcgR_q x))
  have huVec_H : ∀ x,
      H (uVec x) = ((((p + q : ℤ) - 2 * ((x.1.val + x.2.val : ℕ) : ℤ)) : ℤ) : K) • uVec x := by
    intro x
    have h := sl2_pow_weight F H hHF (cgHighVec_cartan p q K (cgR x) (hcgR_p x) (hcgR_q x)) (cgD x)
    rw [h]
    congr 1
    have hsum := hcg_sum x
    have hrp := hcgR_p x
    have hrq := hcgR_q x
    have h1 : ((p + q - 2 * cgR x : ℕ) : K) = (p : K) + (q : K) - 2 * (cgR x : K) := by
      have : (p + q - 2 * cgR x : ℕ) + 2 * cgR x = p + q := by omega
      have hK : ((p + q - 2 * cgR x : ℕ) : K) + 2 * (cgR x : K) = (p : K) + (q : K) := by
        exact_mod_cast this
      exact eq_sub_of_add_eq hK
    have h2 : (x.1.val : K) + (x.2.val : K) = (cgR x : K) + (cgD x : K) := by
      rw [← Nat.cast_add, ← Nat.cast_add, hsum]
    push_cast
    rw [h1, h2]
    ring
  have hli : LinearIndependent K uVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    by_contra hnot
    push Not at hnot
    obtain ⟨x_bad, hx_bad⟩ := hnot
    let s₀ := x_bad.1.val + x_bad.2.val
    let lam : Fin (p + 1) × Fin (q + 1) → K :=
      fun x => ((((p + q : ℤ) - 2 * ((x.1.val + x.2.val : ℕ) : ℤ)) : ℤ) : K)
    have heig_zero := eigenspace_sum_zero H uVec lam huVec_H Finset.univ c hsum (lam x_bad)
    let S := Finset.univ.filter (fun x => lam x = lam x_bad)
    have hS_sum : ∀ x ∈ S, x.1.val + x.2.val = s₀ := by
      intro x hx
      have hlam : lam x = lam x_bad := (Finset.mem_filter.mp hx).2
      have hint : (p + q : ℤ) - 2 * ((x.1.val + x.2.val : ℕ) : ℤ) =
          (p + q : ℤ) - 2 * (s₀ : ℤ) := Int.cast_injective hlam
      omega
    have hT_nonempty : (S.filter (fun x => c x ≠ 0)).Nonempty :=
      ⟨x_bad, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx_bad⟩⟩
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image _ cgD hT_nonempty
    have hx₀_S : x₀ ∈ S := (Finset.mem_filter.mp hx₀_mem).1
    have hcx₀ : c x₀ ≠ 0 := (Finset.mem_filter.mp hx₀_mem).2
    have hE_zero : (E ^ (cgD x₀)) (∑ x ∈ S, c x • uVec x) = 0 := by
      rw [heig_zero, map_zero]
    rw [map_sum] at hE_zero
    rw [Finset.sum_eq_single x₀] at hE_zero
    · rw [map_smul] at hE_zero
      obtain ⟨C, hC_ne, hC_eq⟩ := sl2_pow_raise_pow_lower E F H hEF hHF
        (cgHighVec_raise_zero p q K (cgR x₀) (hcgR_p x₀) (hcgR_q x₀))
        (cgHighVec_cartan p q K (cgR x₀) (hcgR_p x₀) (hcgR_q x₀))
        (cgD x₀) (hcgD_le x₀)
      rw [hC_eq, smul_smul] at hE_zero
      have hzero := (smul_eq_zero.mp hE_zero).resolve_left (mul_ne_zero hcx₀ hC_ne)
      exact cgHighVec_ne_zero p q K (cgR x₀) (hcgR_p x₀) (hcgR_q x₀) hzero
    · intro x hxS hx_ne
      by_cases hcx : c x = 0
      · rw [hcx, zero_smul, map_zero]
      · have hle : cgD x ≤ cgD x₀ := hx₀_max x (Finset.mem_filter.mpr ⟨hxS, hcx⟩)
        have hlt : cgD x < cgD x₀ := by
          by_contra hge
          have hDeq : cgD x = cgD x₀ := by omega
          have hReq : cgR x = cgR x₀ := by
            have hs1 := hS_sum x hxS
            have hs0 := hS_sum x₀ hx₀_S
            have h1 := hcg_sum x
            have h0 := hcg_sum x₀
            omega
          exact hx_ne (hcg_inj (Prod.ext hReq hDeq))
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show cgD x + 1 ≤ cgD x₀ by omega)
        rw [map_smul, hk, pow_add, Module.End.mul_apply,
          sl2_pow_raise_gt_zero E F H hEF hHF
            (cgHighVec_raise_zero p q K (cgR x) (hcgR_p x) (hcgR_q x))
            (cgHighVec_cartan p q K (cgR x) (hcgR_p x) (hcgR_q x))
            (cgD x) (hcgD_le x),
          map_zero, smul_zero]
    · intro hnot; exact (hnot hx₀_S).elim
  have hcard_eq : Fintype.card (Fin (p + 1) × Fin (q + 1)) =
      Module.finrank K (TensorProduct K (Fin (p + 1) → K) (Fin (q + 1) → K)) := by
    rw [Module.finrank_eq_card_basis
      ((Pi.basisFun K (Fin (p + 1))).tensorProduct (Pi.basisFun K (Fin (q + 1))))]
  let u : Module.Basis (Fin (p + 1) × Fin (q + 1)) K
      (TensorProduct K (Fin (p + 1) → K) (Fin (q + 1) → K)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard_eq
  have hu_apply : ∀ x, u x = uVec x := fun x => by
    simp [u]
  have hcr_tens := part3_kashiwara_tensor_crystal _ _ _ _ _ _ _ _ hcr (sl2_isCrystal q)
  refine ⟨u, ?_, hcr_tens.1, ?_, hcr_tens.2.2⟩
  · intro x
    rw [hu_apply]
    exact sl2_pow_raise_gt_zero E F H hEF hHF
      (cgHighVec_raise_zero p q K (cgR x) (hcgR_p x) (hcgR_q x))
      (cgHighVec_cartan p q K (cgR x) (hcgR_p x) (hcgR_q x))
      (cgD x) (hcgD_le x)
  · intro x y hxy
    have hstep := (hcr_tens.2.1 x y hxy).1
    have hRx : cgR y = cgR x := by
      rcases x with ⟨k, l⟩
      rcases y with ⟨k', l'⟩
      have hk_lt := k.isLt; have hl_lt := l.isLt
      simp only [tensorCrystalETilde, sl2Phi, sl2Eps, sl2ETilde] at hxy
      by_cases hle : l.val ≤ p - k.val
      · rw [if_pos hle] at hxy
        by_cases hk : 0 < k.val
        · rw [dif_pos hk, Option.map_some] at hxy
          injection hxy with hpair
          injection hpair with hk' hl'
          subst hk'; subst hl'
          simp only [cgR]
          omega
        · rw [dif_neg hk, Option.map_none] at hxy; cases hxy
      · rw [if_neg hle] at hxy
        by_cases hl : 0 < l.val
        · rw [dif_pos hl, Option.map_some] at hxy
          injection hxy with hpair
          injection hpair with hk' hl'
          subst hk'; subst hl'
          simp only [cgR]
          omega
        · rw [dif_neg hl, Option.map_none] at hxy; cases hxy
    have hstep' : cgD y + 1 = cgD x := hstep
    have hDy_le : cgD y ≤ p + q - 2 * cgR x := by
      have := hcgD_le x
      omega
    have hcoeff_ne : (((cgD y + 1) * (p + q - 2 * cgR x - cgD y) : ℕ) : K) ≠ 0 := by
      have hlt : cgD y < p + q - 2 * cgR x := by
        have := hcgD_le x
        omega
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    refine ⟨hstep, (((cgD y + 1) * (p + q - 2 * cgR x - cgD y) : ℕ) : K), hcoeff_ne, ?_⟩
    rw [hu_apply x, hu_apply y]
    have hEx : E (uVec x) = (((cgD y + 1) * (p + q - 2 * cgR x - cgD y) : ℕ) : K) • uVec y := by
      have hcalc := sl2_raise_pow_lower E F H hEF hHF
        (cgHighVec_raise_zero p q K (cgR x) (hcgR_p x) (hcgR_q x))
        (cgHighVec_cartan p q K (cgR x) (hcgR_p x) (hcgR_q x))
        (cgD y) hDy_le
      have hDx : cgD x = cgD y + 1 := hstep.symm
      have hu_eq : uVec y = (F ^ (cgD y)) (cgHighVec p q K (cgR x) (hcgR_p x) (hcgR_q x)) := by
        simp only [uVec, hRx]
      simpa only [uVec, hDx, hu_eq] using hcalc
    rw [hEx, sub_self]
    exact Submodule.zero_mem _

end Part4

end OMA.P_mo_25771

theorem OMA.solution : type_of% @OMA.S_mo_25771.main :=
  ⟨OMA.P_mo_25771.part1_filtration_and_uniqueness,
   OMA.P_mo_25771.part2_naive_tensor_fails,
   OMA.P_mo_25771.part3_kashiwara_tensor_crystal,
   OMA.P_mo_25771.part4_sl2_canonical_perfect_basis⟩
