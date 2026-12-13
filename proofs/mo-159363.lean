import OMAStatements.S_mo_159363

open OMA.S_mo_159363

namespace OMA.P_mo_159363

private lemma part1_simple_annihilation
    (A T L : Type) [Ring A] [AddCommGroup T] [Module A T] [AddCommGroup L] [Module A L]
    (hL : IsSimpleMod A L) :
    Nontrivial (T →ₗ[A] L) ↔ ∃ f : T →ₗ[A] L, Function.Surjective f := by
  have : Nontrivial L := hL.1
  constructor
  · intro _
    obtain ⟨f, hf⟩ := exists_ne (0 : T →ₗ[A] L)
    refine ⟨f, ?_⟩
    rcases hL.2 (LinearMap.range f) with hbot | htop
    · exfalso
      apply hf
      apply LinearMap.ext
      intro t
      have ht : f t ∈ (⊥ : Submodule A L) := hbot ▸ LinearMap.mem_range_self f t
      simpa using ht
    · intro y
      have hy : y ∈ LinearMap.range f := htop.symm ▸ Submodule.mem_top
      exact hy
  · rintro ⟨f, hsurj⟩
    obtain ⟨y, hy⟩ := exists_ne (0 : L)
    obtain ⟨t, ht⟩ := hsurj y
    refine ⟨⟨f, 0, ?_⟩⟩
    intro h0
    apply hy
    rw [← ht, h0]
    rfl

private lemma part2_left_exact
    (A T M₁ M₂ M₃ : Type) [Ring A]
    [AddCommGroup T] [Module A T]
    [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (ι : M₁ →ₗ[A] M₂) (π : M₂ →ₗ[A] M₃)
    (hι : Function.Injective ι)
    (hex : LinearMap.range ι = LinearMap.ker π) :
    Function.Injective (fun f : T →ₗ[A] M₁ => ι.comp f) ∧
    ∀ g : T →ₗ[A] M₂, π.comp g = 0 ↔ ∃ f : T →ₗ[A] M₁, ι.comp f = g := by
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ h
    apply LinearMap.ext
    intro t
    exact hι (LinearMap.congr_fun h t)
  · intro g
    constructor
    · intro hπg
      have hmem : ∀ t : T, ∃ m : M₁, ι m = g t := fun t => by
        have ht : g t ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker]
          exact LinearMap.congr_fun hπg t
        rw [← hex] at ht
        exact ht
      let f : T →ₗ[A] M₁ :=
        { toFun := fun t => Classical.choose (hmem t)
          map_add' := fun x y => by
            apply hι
            have hxy := Classical.choose_spec (hmem (x + y))
            have hx := Classical.choose_spec (hmem x)
            have hy := Classical.choose_spec (hmem y)
            calc
              ι (Classical.choose (hmem (x + y))) = g (x + y) := hxy
              _ = g x + g y := map_add g x y
              _ = ι (Classical.choose (hmem x)) + ι (Classical.choose (hmem y)) := by rw [hx, hy]
              _ = ι (Classical.choose (hmem x) + Classical.choose (hmem y)) := (map_add ι _ _).symm
          map_smul' := fun a x => by
            apply hι
            have hax := Classical.choose_spec (hmem (a • x))
            have hx := Classical.choose_spec (hmem x)
            calc
              ι (Classical.choose (hmem (a • x))) = g (a • x) := hax
              _ = a • g x := map_smul g a x
              _ = a • ι (Classical.choose (hmem x)) := by rw [hx]
              _ = ι (a • Classical.choose (hmem x)) := (map_smul ι a _).symm }
      refine ⟨f, ?_⟩
      apply LinearMap.ext
      intro t
      exact Classical.choose_spec (hmem t)
    · rintro ⟨f, rfl⟩
      apply LinearMap.ext
      intro t
      have ht : ι (f t) ∈ LinearMap.ker π := hex ▸ LinearMap.mem_range_self ι (f t)
      exact LinearMap.mem_ker.mp ht

private def upperUnit (K : Type) [Field K] (n : ℕ) (a b : Fin n) (hab : a ≤ b) :
    upperTri K n :=
  ⟨Matrix.of (fun r c => if r = a ∧ c = b then (1 : K) else 0), by
    intro i j hji
    simp only [Matrix.of_apply]
    split_ifs with h
    · exfalso
      exact not_lt_of_ge hab (h.1 ▸ h.2 ▸ hji)
    · rfl⟩

private lemma upperTri_mul_diag {K : Type} [Field K] {n : ℕ}
    (A B : upperTri K n) (i : Fin n) :
    (A * B).1 i i = A.1 i i * B.1 i i := by
  change (A.1 * B.1) i i = A.1 i i * B.1 i i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [A.2 i k hlt, zero_mul]
    · rw [B.2 k i hgt, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private def toK (K : Type) [Field K] (n : ℕ) (i : Fin n) :
    (upperTri K n ⧸ diagIdeal K n i) →ₗ[K] K where
  toFun := fun x => Quotient.liftOn' x (fun M : upperTri K n => M.1 i i) (by
    intro a b hab
    have hmem : a - b ∈ diagIdeal K n i := (Submodule.quotientRel_def (diagIdeal K n i)).mp hab
    have h0 : (a - b).1 i i = 0 := hmem
    change a.1 i i - b.1 i i = 0 at h0
    exact sub_eq_zero.mp h0)
  map_add' := fun x y => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rfl
  map_smul' := fun c x => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

private def ofK (K : Type) [Field K] (n : ℕ) (i : Fin n) :
    K →ₗ[K] (upperTri K n ⧸ diagIdeal K n i) where
  toFun := fun c => c • Submodule.Quotient.mk (1 : upperTri K n)
  map_add' := fun c d => add_smul c d _
  map_smul' := fun c d => by simp [smul_smul]

private lemma toK_mk {K : Type} [Field K] {n : ℕ} (i : Fin n) (M : upperTri K n) :
    toK K n i (Submodule.Quotient.mk M) = M.1 i i :=
  rfl

private lemma toK_smul {K : Type} [Field K] {n : ℕ} (i : Fin n)
    (A : upperTri K n) (x : upperTri K n ⧸ diagIdeal K n i) :
    toK K n i (A • x) = A.1 i i * toK K n i x := by
  obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact upperTri_mul_diag A M i

private lemma toK_ofK {K : Type} [Field K] {n : ℕ} (i : Fin n) (c : K) :
    toK K n i (ofK K n i c) = c := by
  change toK K n i (c • Submodule.Quotient.mk (1 : upperTri K n)) = c
  rw [map_smul, toK_mk]
  change c * (1 : Matrix (Fin n) (Fin n) K) i i = c
  simp

private lemma ofK_toK {K : Type} [Field K] {n : ℕ} (i : Fin n)
    (x : upperTri K n ⧸ diagIdeal K n i) :
    ofK K n i (toK K n i x) = x := by
  obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk ((M.1 i i) • (1 : upperTri K n)) = Submodule.Quotient.mk M
  rw [Submodule.Quotient.eq]
  change ((M.1 i i) • (1 : upperTri K n) - M).1 i i = 0
  change M.1 i i * (1 : Matrix (Fin n) (Fin n) K) i i - M.1 i i = 0
  simp

private def LEquivK (K : Type) [Field K] (n : ℕ) (i : Fin n) :
    (upperTri K n ⧸ diagIdeal K n i) ≃ₗ[K] K where
  toLinearMap := toK K n i
  invFun := ofK K n i
  left_inv := ofK_toK i
  right_inv := toK_ofK i

private lemma toK_injective {K : Type} [Field K] {n : ℕ} (i : Fin n) :
    Function.Injective (toK K n i) :=
  (LEquivK K n i).injective

private lemma part3a_simple {K : Type} [Field K] {n : ℕ} (i : Fin n) :
    IsSimpleMod (upperTri K n) (upperTri K n ⧸ diagIdeal K n i) := by
  refine ⟨⟨⟨Submodule.Quotient.mk 1, 0, ?_⟩⟩, ?_⟩
  · intro h
    have h1 := congrArg (toK K n i) h
    rw [toK_mk, map_zero] at h1
    change (1 : Matrix (Fin n) (Fin n) K) i i = 0 at h1
    simp at h1
  · intro U
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · right
      rw [eq_top_iff]
      intro y _
      have hex : ∃ x ∈ U, x ≠ (0 : upperTri K n ⧸ diagIdeal K n i) := by
        by_contra hall
        push Not at hall
        apply hU
        rw [eq_bot_iff]
        intro x hx
        simp [hall x hx]
      obtain ⟨x, hxU, hx0⟩ := hex
      have htx : toK K n i x ≠ 0 := fun h => hx0 (toK_injective i (h.trans (map_zero _).symm))
      let c : K := toK K n i y * (toK K n i x)⁻¹
      have hyx : algebraMap K (upperTri K n) c • x = y := by
        apply toK_injective i
        rw [toK_smul]
        have halg : (algebraMap K (upperTri K n) c).1 i i = c := by
          change (algebraMap K (Matrix (Fin n) (Fin n) K) c) i i = c
          rw [Algebra.algebraMap_eq_smul_one]
          simp
        rw [halg]
        exact inv_mul_cancel_right₀ htx (toK K n i y)
      rw [← hyx]
      exact U.smul_mem _ hxU

private lemma part3b_noniso {K : Type} [Field K] {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ¬ Nonempty ((upperTri K n ⧸ diagIdeal K n i) ≃ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n j)) := by
  rintro ⟨e⟩
  let u : upperTri K n := upperUnit K n i i le_rfl
  have hu1 : u • (Submodule.Quotient.mk 1 : upperTri K n ⧸ diagIdeal K n i) =
      Submodule.Quotient.mk 1 := by
    apply toK_injective i
    rw [toK_smul, toK_mk]
    have hui : u.1 i i = 1 := by simp [u, upperUnit]
    rw [hui, one_mul]
  have he : e (Submodule.Quotient.mk 1) = u • e (Submodule.Quotient.mk 1) := by
    rw [← map_smul, hu1]
  have h0 : toK K n j (e (Submodule.Quotient.mk 1)) = 0 := by
    have h1 := congrArg (toK K n j) he
    rw [toK_smul] at h1
    have huj : u.1 j j = 0 := by simp [u, upperUnit, hij.symm]
    rw [huj, zero_mul] at h1
    exact h1
  have he0 : e (Submodule.Quotient.mk 1) = 0 :=
    toK_injective j (h0.trans (map_zero (toK K n j)).symm)
  have hmk0 : (Submodule.Quotient.mk 1 : upperTri K n ⧸ diagIdeal K n i) = 0 :=
    e.injective (he0.trans (map_zero e).symm)
  have h10 := congrArg (toK K n i) hmk0
  rw [toK_mk, map_zero] at h10
  change (1 : Matrix (Fin n) (Fin n) K) i i = 0 at h10
  simp at h10

private lemma part3c_std_finrank {K : Type} [Field K] {n : ℕ} (i : Fin n) :
    Module.finrank K (upperTri K n →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i)) = 1 := by
  let fwd : (upperTri K n →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i)) →ₗ[K] K :=
    { toFun := fun f => toK K n i (f 1)
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  let bwd : K →ₗ[K] (upperTri K n →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i)) :=
    { toFun := fun c =>
        { toFun := fun M => M • ofK K n i c
          map_add' := fun M N => add_smul M N _
          map_smul' := fun M N => by
            change (M * N) • ofK K n i c = M • (N • ofK K n i c)
            exact mul_smul M N _ }
      map_add' := fun c d => by
        apply LinearMap.ext
        intro M
        change M • ofK K n i (c + d) = M • ofK K n i c + M • ofK K n i d
        rw [map_add, smul_add]
      map_smul' := fun c d => by
        apply LinearMap.ext
        intro M
        change M • ofK K n i (c • d) = c • (M • ofK K n i d)
        rw [map_smul, smul_comm] }
  let e : (upperTri K n →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i)) ≃ₗ[K] K :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun f => LinearMap.ext fun M => by
        change M • ofK K n i (toK K n i (f 1)) = f M
        rw [ofK_toK, ← map_smul]
        change f (M * 1) = f M
        rw [mul_one]
      right_inv := fun c => by
        change toK K n i ((1 : upperTri K n) • ofK K n i c) = c
        rw [one_smul, toK_ofK] }
  rw [e.finrank_eq, Module.finrank_self]

private abbrev colMod (K : Type) [Field K] {n : ℕ} (hn0 : 0 < n) (k : Fin n) : Type :=
  upperTri K n ⧸ colIdeal K hn0 k

private lemma single_smul {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n)
    (A : upperTri K n) (k : Fin n) (x : colMod K hn0 k) :
    @HSMul.hSMul (upperTri K n) (∀ j : Fin n, colMod K hn0 j) (∀ j : Fin n, colMod K hn0 j)
      (@instHSMul _ _ Pi.instSMul) A (Pi.single (M := colMod K hn0) k x) =
      Pi.single (M := colMod K hn0) k (A • x) := by
  funext j
  by_cases h : j = k
  · subst h
    simp
  · simp [Pi.single_eq_of_ne (M := colMod K hn0) h]

private lemma pi_eq_sum_single {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n)
    (t : ∀ k : Fin n, colMod K hn0 k) :
    t = ∑ k : Fin n, Pi.single (M := colMod K hn0) k (t k) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact (Pi.single_eq_same (M := colMod K hn0) j (t j)).symm
  · intro c _ hcj
    exact Pi.single_eq_of_ne (M := colMod K hn0) (Ne.symm hcj) (t c)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma col_mul_elast {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n) (k : Fin n)
    (M : upperTri K n) :
    M • (Submodule.Quotient.mk (upperUnit K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
      ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ le_rfl) : colMod K hn0 k) =
      Submodule.Quotient.mk M := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  intro i _
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  change (M.1 * (upperUnit K n last last le_rfl).1 - M.1) i last = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single last]
  · simp [upperUnit]
  · intro r _ hrl
    simp [upperUnit, hrl]
  · intro h
    exact absurd (Finset.mem_univ last) h


private lemma map_single_mk {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n) {N : Type}
    [AddCommGroup N] [Module (upperTri K n) N]
    (f : (∀ j : Fin n, colMod K hn0 j) →ₗ[upperTri K n] N)
    (k : Fin n) (M : upperTri K n) :
    f (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk M)) =
      M • f (Pi.single (M := colMod K hn0) k
        (Submodule.Quotient.mk (upperUnit K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
          ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ le_rfl))) := by
  have h := ((single_smul hn0 M k
    (Submodule.Quotient.mk (upperUnit K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
      ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ le_rfl))).trans (by rw [col_mul_elast hn0 k M])).symm
  exact (congrArg f h).trans (f.map_smul M _)

private lemma part3d_annihilate {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n)
    (i : Fin n) (hi : i.1 + 1 < n) :
    Subsingleton ((∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n i)) := by
  refine ⟨fun f g => ?_⟩
  have hzero : ∀ h : (∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n i), h = 0 := by
    intro h
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
    let elast : upperTri K n := upperUnit K n last last le_rfl
    have hsingle : ∀ (k : Fin n) (x : colMod K hn0 k),
        h (Pi.single (M := colMod K hn0) k x) = 0 := by
      intro k x
      obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [map_single_mk hn0 h k M]
      have hval : h (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast)) = 0 := by
        apply toK_injective i
        rw [map_zero, map_single_mk hn0 h k elast, toK_smul]
        have hne : i ≠ last := by
          intro heq
          have : i.1 = n - 1 := congrArg Fin.val heq
          omega
        have hui : elast.1 i i = 0 := by simp [elast, upperUnit, hne]
        rw [hui, zero_mul]
      rw [hval, smul_zero]
    apply LinearMap.ext
    intro t
    rw [pi_eq_sum_single hn0 t, map_sum]
    simp [hsingle]
  rw [hzero f, hzero g]

private def evalLast (K : Type) [Field K] {n : ℕ} (hn0 : 0 < n) (k : Fin n) :
    colMod K hn0 k →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩) where
  toFun := fun x => Quotient.liftOn' x
    (fun M : upperTri K n => ofK K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
      (M.1 ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩))
    (by
      intro a b hab
      have hmem : a - b ∈ colIdeal K hn0 k :=
        (Submodule.quotientRel_def (colIdeal K hn0 k)).mp hab
      have hk : k ≤ ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := Nat.le_sub_one_of_lt k.2
      have h0 : (a - b).1 ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
          ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ = 0 := hmem _ hk
      change a.1 ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ -
        b.1 ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ = 0 at h0
      rw [sub_eq_zero.mp h0])
  map_add' := fun x y => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change ofK K n _ (a.1 _ _ + b.1 _ _) = ofK K n _ (a.1 _ _) + ofK K n _ (b.1 _ _)
    rw [map_add]
  map_smul' := fun A x => by
    obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
    apply toK_injective last
    change toK K n last (ofK K n last ((A * M).1 last last)) =
      toK K n last (A • ofK K n last (M.1 last last))
    rw [toK_ofK, toK_smul, toK_ofK, upperTri_mul_diag A M last]

private def homToFn (K : Type) [Field K] {n : ℕ} (hn0 : 0 < n) :
    ((∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩)) →ₗ[K]
    (Fin n → K) where
  toFun := fun f k =>
    toK K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
      (f (Pi.single (M := colMod K hn0) k
        (Submodule.Quotient.mk (upperUnit K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
          ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ le_rfl))))
  map_add' := fun f g => funext fun k => by simp
  map_smul' := fun c f => funext fun k => by simp

private def fnToHom (K : Type) [Field K] {n : ℕ} (hn0 : 0 < n) :
    (Fin n → K) →ₗ[K]
    ((∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩)) where
  toFun := fun c =>
    { toFun := fun t => ∑ k : Fin n, c k • evalLast K hn0 k (t k)
      map_add' := fun t₁ t₂ => by
        change ∑ k : Fin n, c k • evalLast K hn0 k (t₁ k + t₂ k) =
          (∑ k : Fin n, c k • evalLast K hn0 k (t₁ k)) +
          (∑ k : Fin n, c k • evalLast K hn0 k (t₂ k))
        simp only [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun A t => by
        change ∑ k : Fin n, c k • evalLast K hn0 k (A • t k) =
          A • ∑ k : Fin n, c k • evalLast K hn0 k (t k)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_comm] }
  map_add' := fun c d => LinearMap.ext fun t => by
    change ∑ k : Fin n, (c k + d k) • evalLast K hn0 k (t k) =
      (∑ k : Fin n, c k • evalLast K hn0 k (t k)) +
      (∑ k : Fin n, d k • evalLast K hn0 k (t k))
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' := fun a c => LinearMap.ext fun t => by
    change ∑ k : Fin n, (a * c k) • evalLast K hn0 k (t k) =
      a • ∑ k : Fin n, c k • evalLast K hn0 k (t k)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul]

private lemma homToFn_fnToHom {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n) (c : Fin n → K) :
    homToFn K hn0 (fnToHom K hn0 c) = c := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  let elast : upperTri K n := upperUnit K n last last le_rfl
  funext k
  change toK K n last (∑ j : Fin n,
    c j • evalLast K hn0 j (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast) j)) = c k
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same (M := colMod K hn0) k, map_smul]
    change c k * toK K n last (ofK K n last (elast.1 last last)) = c k
    rw [toK_ofK]
    simp [elast, upperUnit]
  · intro j _ hjk
    rw [Pi.single_eq_of_ne (M := colMod K hn0) hjk, map_zero, smul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma fnToHom_homToFn {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n)
    (f : (∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩)) :
    fnToHom K hn0 (homToFn K hn0 f) = f := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  let elast : upperTri K n := upperUnit K n last last le_rfl
  apply LinearMap.ext
  intro t
  conv_rhs => rw [pi_eq_sum_single hn0 t, map_sum]
  change ∑ k : Fin n,
    toK K n last (f (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast))) •
      evalLast K hn0 k (t k) =
    ∑ k : Fin n, f (Pi.single (M := colMod K hn0) k (t k))
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨M, hM⟩ := Submodule.Quotient.mk_surjective _ (t k)
  rw [← hM]
  rw [map_single_mk hn0 f k M]
  apply toK_injective last
  rw [map_smul, toK_smul]
  change toK K n last (f (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast))) *
    toK K n last (ofK K n last (M.1 last last)) =
    M.1 last last *
      toK K n last (f (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast)))
  rw [toK_ofK, mul_comm]

private lemma part3e_finrank {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n) :
    Module.finrank K
      ((∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
        (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩)) = n := by
  let e : ((∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩)) ≃ₗ[K] (Fin n → K) :=
    { toLinearMap := homToFn K hn0
      invFun := fnToHom K hn0
      left_inv := fnToHom_homToFn hn0
      right_inv := homToFn_fnToHom hn0 }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma part3f_inv {K : Type} [Field K] {n : ℕ} (hn0 : 0 < n)
    (g : (∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n] (∀ k : Fin n, colMod K hn0 k))
    (f : (∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩))
    (hf : ∀ k : Fin n, 0 < k.1 →
      f (Pi.single (M := colMod K hn0) k
        (Submodule.Quotient.mk (upperUnit K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
          ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ le_rfl))) = 0)
    (k : Fin n) (hk : 0 < k.1) :
    f (g (Pi.single (M := colMod K hn0) k
      (Submodule.Quotient.mk (upperUnit K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ le_rfl)))) = 0 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  let elast : upperTri K n := upperUnit K n last last le_rfl
  set y : ∀ j : Fin n, colMod K hn0 j :=
    g (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast))
  rw [pi_eq_sum_single hn0 y, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : 0 < j.1
  · obtain ⟨M, hM⟩ := Submodule.Quotient.mk_surjective _ (y j)
    rw [← hM, map_single_mk hn0 f j M, hf j hj, smul_zero]
  · have hj0 : j = ⟨0, hn0⟩ := Fin.ext (by dsimp; omega)
    subst hj0
    obtain ⟨B, hB⟩ := Submodule.Quotient.mk_surjective _ (y ⟨0, hn0⟩)
    rw [← hB]
    let u0 : upperTri K n := upperUnit K n ⟨0, hn0⟩ last (Nat.zero_le _)
    have hu0z : (Submodule.Quotient.mk u0 : colMod K hn0 k) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      intro r hr
      have hrne : r ≠ ⟨0, hn0⟩ := fun h => by
        have hr0 : r.1 = 0 := by simpa using congrArg Fin.val h
        have hkr : k.1 ≤ r.1 := hr
        omega
      simp [u0, upperUnit, hrne]
    let g0 : (∀ r : Fin n, colMod K hn0 r) →ₗ[upperTri K n] colMod K hn0 ⟨0, hn0⟩ :=
      (LinearMap.proj (R := upperTri K n) (φ := colMod K hn0) ⟨0, hn0⟩).comp g
    have hu0B : u0 • (Submodule.Quotient.mk B : colMod K hn0 ⟨0, hn0⟩) = 0 := by
      have h1 := map_single_mk hn0 g0 k u0
      rw [hu0z, Pi.single_zero, map_zero] at h1
      have h2 : g0 (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast)) =
          Submodule.Quotient.mk B := by
        rw [LinearMap.comp_apply, LinearMap.proj_apply]
        exact hB.symm
      rw [h2] at h1
      exact h1.symm
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hu0B
    have hB0 : (u0 * B).1 ⟨0, hn0⟩ last = 0 := hu0B ⟨0, hn0⟩ le_rfl
    have hBlast : B.1 last last = 0 := by
      change (u0.1 * B.1) ⟨0, hn0⟩ last = 0 at hB0
      rw [Matrix.mul_apply, Finset.sum_eq_single last] at hB0
      · simpa [u0, upperUnit] using hB0
      · intro r _ hrl
        simp [u0, upperUnit, hrl]
      · intro h
        exact absurd (Finset.mem_univ last) h
    rw [map_single_mk hn0 f ⟨0, hn0⟩ B]
    apply toK_injective last
    rw [toK_smul, hBlast, zero_mul, map_zero]

private lemma part3f_nonsimple {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n) (hn0 : 0 < n) :
    ∃ W : Submodule K ((∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
        (upperTri K n ⧸ diagIdeal K n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩)),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∀ (g : (∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n] (∀ k : Fin n, colMod K hn0 k)),
        ∀ f ∈ W, f.comp g ∈ W := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  let elast : upperTri K n := upperUnit K n last last le_rfl
  let W : Submodule K ((∀ k : Fin n, colMod K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n last)) :=
    { carrier := {f | ∀ k : Fin n, 0 < k.1 →
        f (Pi.single (M := colMod K hn0) k (Submodule.Quotient.mk elast)) = 0}
      add_mem' := fun {f₁ f₂} h₁ h₂ k hk => by
        change f₁ _ + f₂ _ = 0
        rw [h₁ k hk, h₂ k hk, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {f} hf k hk => by
        change c • f _ = 0
        rw [hf k hk, smul_zero] }
  refine ⟨W, ?_, ?_, ?_⟩
  · intro hbot
    let f0 := fnToHom K hn0 (Pi.single ⟨0, hn0⟩ (1 : K))
    have hf0W : f0 ∈ W := by
      intro k hk
      apply toK_injective last
      rw [map_zero]
      have hval : homToFn K hn0 f0 k = (Pi.single ⟨0, hn0⟩ (1 : K) : Fin n → K) k :=
        congrFun (homToFn_fnToHom hn0 _) k
      have hne : k ≠ ⟨0, hn0⟩ := fun h => by
        have : k.1 = 0 := congrArg Fin.val h
        omega
      simpa [homToFn, Pi.single_eq_of_ne hne] using hval
    have hf0z : f0 = 0 := by simpa [hbot] using hf0W
    have h10 : (1 : K) = 0 := by
      have h1 := congrFun (homToFn_fnToHom hn0 (Pi.single ⟨0, hn0⟩ (1 : K))) ⟨0, hn0⟩
      rw [show fnToHom K hn0 (Pi.single ⟨0, hn0⟩ (1 : K)) = 0 from hf0z, map_zero] at h1
      simpa using h1.symm
    exact one_ne_zero h10
  · intro htop
    let k1 : Fin n := ⟨1, by omega⟩
    let f1 := fnToHom K hn0 (Pi.single k1 (1 : K))
    have hf1W : f1 ∈ W := htop.symm ▸ Submodule.mem_top
    have h0 : f1 (Pi.single (M := colMod K hn0) k1 (Submodule.Quotient.mk elast)) = 0 :=
      hf1W k1 Nat.one_pos
    have h10 : (1 : K) = 0 := by
      have h1 := congrFun (homToFn_fnToHom hn0 (Pi.single k1 (1 : K))) k1
      change toK K n last (f1 (Pi.single (M := colMod K hn0) k1 (Submodule.Quotient.mk elast))) = 1 at h1
      rw [h0, map_zero] at h1
      exact h1.symm
    exact one_ne_zero h10
  · intro g f hf k hk
    exact part3f_inv hn0 g f hf k hk

end OMA.P_mo_159363

theorem OMA.solution : type_of% @OMA.S_mo_159363.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A T L _ _ _ _ _ hL
    exact OMA.P_mo_159363.part1_simple_annihilation A T L hL
  · intro A T M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ ι π hι hex
    exact OMA.P_mo_159363.part2_left_exact A T M₁ M₂ M₃ ι π hι hex
  · intro K _ n hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact OMA.P_mo_159363.part3a_simple i
    · intro i j hij
      exact OMA.P_mo_159363.part3b_noniso i j hij
    · intro i
      exact OMA.P_mo_159363.part3c_std_finrank i
    · intro i hi
      exact OMA.P_mo_159363.part3d_annihilate (by omega) i hi
    · exact OMA.P_mo_159363.part3e_finrank (by omega)
    · exact OMA.P_mo_159363.part3f_nonsimple hn (by omega)
