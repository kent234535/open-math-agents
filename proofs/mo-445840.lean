import OMAStatements.S_mo_445840

/-!
# Proof for MathOverflow 445840: Borel cardinality vs. Baire reducibility and quotient cardinality

Complete proof of `OMA.S_mo_445840.main`:
1. The family of sets with the Baire property in any topological space forms a $\sigma$-algebra
   containing all open sets, so every Borel-measurable map between Borel spaces is Baire-measurable;
   every reduction induces a quotient injection.
2. On Cantor space $2^\omega = (\mathbb{N} \to \mathrm{Bool})$, finite coordinate-flip
   homeomorphisms yield the Baire $0$–$1$ law for $E_0$-invariant sets with the Baire property,
   hence generic ergodicity of $E_0$ and $E_0 \not\le_{\mathrm{Baire}} (=)$.
3. Combining $E_0$ on the nowhere-dense closed copy $C = \{x \mid \forall n,\; x(2n) = \mathrm{false}\}$
   with equality on the open dense complement $C^c$ yields Borel equivalence relations $E, F$ on
   $2^\omega$ with $E \le_{\mathrm{Baire}} F$ and $|2^\omega/E| \le |2^\omega/F|$, yet $E \not\le_B F$.
-/

namespace OMA.P_mo_445840

open OMA.S_mo_445840

/-! ## Section 1: Baire property $\sigma$-algebra and Part 1 -/

private lemma hasBaireProperty_of_isOpen {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) : HasBaireProperty U := by
  refine ⟨U, hU, ?_⟩
  rw [symmDiff_self, compl_bot]
  exact Filter.univ_mem

private lemma hasBaireProperty_compl {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : HasBaireProperty A) : HasBaireProperty Aᶜ := by
  rcases hA with ⟨U, hU, hres⟩
  refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, ?_⟩
  have hd : Dense ((closure U)ᶜ ∪ U) := by
    intro x
    by_cases hx : x ∈ closure U
    · exact closure_mono Set.subset_union_right hx
    · exact subset_closure (Or.inl hx)
  have ho : IsOpen ((closure U)ᶜ ∪ U) := isClosed_closure.isOpen_compl.union hU
  have hbd : ((closure U)ᶜ ∪ U) ∈ residual X := residual_of_dense_open ho hd
  refine Filter.mem_of_superset (Filter.inter_mem hres hbd) ?_
  intro x ⟨hx1, hx2⟩ hsym
  have hsym' : (x ∈ A ∧ x ∉ closure U) ∨ (x ∈ closure U ∧ x ∉ A) := by
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨not_not.mp h2, h1⟩
    · exact Or.inl ⟨not_not.mp h2, h1⟩
  rcases hx2 with hxnc | hxU
  · rcases hsym' with ⟨hxA, _⟩ | ⟨hxcl, _⟩
    · apply hx1
      exact Or.inl ⟨hxA, fun hxU => hxnc (subset_closure hxU)⟩
    · exact hxnc hxcl
  · rcases hsym' with ⟨_, hxnc⟩ | ⟨_, hxnA⟩
    · exact hxnc (subset_closure hxU)
    · apply hx1
      exact Or.inr ⟨hxU, hxnA⟩

private lemma hasBaireProperty_iUnion {X : Type*} [TopologicalSpace X]
    {A : ℕ → Set X} (hA : ∀ n, HasBaireProperty (A n)) :
    HasBaireProperty (⋃ n, A n) := by
  choose U hU hres using hA
  refine ⟨⋃ n, U n, isOpen_iUnion hU, ?_⟩
  refine Filter.mem_of_superset (countable_iInter_mem.mpr hres) ?_
  intro x hx hsym
  rw [Set.mem_iInter] at hx
  rcases hsym with ⟨hxA, hxnU⟩ | ⟨hxU, hxnA⟩
  · rcases Set.mem_iUnion.mp hxA with ⟨n, hxn⟩
    apply hx n
    exact Or.inl ⟨hxn, fun h => hxnU (Set.mem_iUnion.mpr ⟨n, h⟩)⟩
  · rcases Set.mem_iUnion.mp hxU with ⟨n, hxn⟩
    apply hx n
    exact Or.inr ⟨hxn, fun h => hxnA (Set.mem_iUnion.mpr ⟨n, h⟩)⟩

private lemma measurableSet_hasBaireProperty {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [hB : BorelSpace X]
    {A : Set X} (hA : MeasurableSet A) : HasBaireProperty A := by
  have hborel : @MeasurableSet X (borel X) A := hB.measurable_eq ▸ hA
  let mBP : MeasurableSpace X :=
    { MeasurableSet' := HasBaireProperty
      measurableSet_empty := hasBaireProperty_of_isOpen isOpen_empty
      measurableSet_compl := fun _ h => hasBaireProperty_compl h
      measurableSet_iUnion := fun _ h => hasBaireProperty_iUnion h }
  have hle : borel X ≤ mBP :=
    MeasurableSpace.generateFrom_le (fun _ hU => hasBaireProperty_of_isOpen hU)
  exact hle A hborel

private lemma measurable_baireMeasurable {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {g : X → Y} (hg : Measurable g) : BaireMeasurable g :=
  fun _ hV => measurableSet_hasBaireProperty (hV.measurableSet.preimage hg)

private lemma quotient_inj_of_reduction {X Y : Type*}
    {E : Setoid X} {F : Setoid Y} {g : X → Y} (hg : IsReduction E F g) :
    ∃ φ : Quotient E → Quotient F, Function.Injective φ := by
  refine ⟨Quotient.lift (fun x => Quotient.mk F (g x))
    (fun _ _ h => Quotient.sound ((hg _ _).mp h)), ?_⟩
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy => ?_) hq
  exact Quotient.sound ((hg x y).mpr (Quotient.exact hxy))

private lemma part1 {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (E : Setoid X) (F : Setoid Y) (h : BorelReducible E F) :
    BaireReducible E F ∧ ∃ φ : Quotient E → Quotient F, Function.Injective φ := by
  rcases h with ⟨g, hg_meas, hg_red⟩
  exact ⟨⟨g, measurable_baireMeasurable hg_meas, hg_red⟩, quotient_inj_of_reduction hg_red⟩

/-! ## Section 2: Cantor space cylinders, coordinate flips, and Part 2 -/

private def cyl (N : ℕ) (s : Fin N → Bool) : Set (ℕ → Bool) :=
  {x | ∀ i : Fin N, x i.val = s i}

private lemma cyl_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ (N : ℕ) (s : Fin N → Bool), x ∈ cyl N s ∧ cyl N s ⊆ U := by
  rcases isOpen_pi_iff.mp hU x hx with ⟨I, u, hu, hsub⟩
  let N : ℕ := I.sup id + 1
  let s : Fin N → Bool := fun i => x i.val
  refine ⟨N, s, fun _ => rfl, ?_⟩
  intro y hy
  apply hsub
  intro i hi
  have hilt : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hyi : y i = x i := hy ⟨i, hilt⟩
  rw [hyi]
  exact (hu i hi).2

private def flipFn (N : ℕ) (s t : Fin N → Bool) (x : ℕ → Bool) : ℕ → Bool :=
  fun n => if h : n < N then Bool.xor (Bool.xor (s ⟨n, h⟩) (t ⟨n, h⟩)) (x n) else x n

private lemma flipFn_invol (N : ℕ) (s t : Fin N → Bool) (x : ℕ → Bool) :
    flipFn N s t (flipFn N s t x) = x := by
  funext n
  dsimp [flipFn]
  split_ifs with h
  · cases s ⟨n, h⟩ <;> cases t ⟨n, h⟩ <;> cases x n <;> rfl
  · rfl

private lemma continuous_flipFn (N : ℕ) (s t : Fin N → Bool) :
    Continuous (flipFn N s t) := by
  refine continuous_pi (fun n => ?_)
  dsimp [flipFn]
  split_ifs with h
  · exact (continuous_of_discreteTopology
      (f := fun b : Bool => Bool.xor (Bool.xor (s ⟨n, h⟩) (t ⟨n, h⟩)) b)).comp
      (continuous_apply n)
  · exact continuous_apply n

private def flipHomeo (N : ℕ) (s t : Fin N → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := flipFn N s t
  invFun := flipFn N s t
  left_inv := flipFn_invol N s t
  right_inv := flipFn_invol N s t
  continuous_toFun := continuous_flipFn N s t
  continuous_invFun := continuous_flipFn N s t

private lemma flipHomeo_E0 (N : ℕ) (s t : Fin N → Bool) (x : ℕ → Bool) :
    E0.r x (flipHomeo N s t x) := by
  refine ⟨N, fun n hn => ?_⟩
  change x n = flipFn N s t x n
  dsimp [flipFn]
  have hnot : ¬ n < N := Nat.not_lt.mpr hn
  simp only [hnot, dite_false]

private lemma flipHomeo_cyl (N : ℕ) (s t : Fin N → Bool) (x : ℕ → Bool) :
    flipHomeo N s t x ∈ cyl N t ↔ x ∈ cyl N s := by
  constructor
  · intro hx i
    have hi := hx i
    change flipFn N s t x i.val = t i at hi
    dsimp [flipFn] at hi
    simp only [i.isLt] at hi
    cases hs : s i <;> cases ht : t i <;> cases hxi : x i.val <;> simp_all
  · intro hx i
    change flipFn N s t x i.val = t i
    dsimp [flipFn]
    simp only [i.isLt]
    rw [hx i]
    cases s i <;> cases t i <;> rfl

private lemma homeo_preimage_mem_residual {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) {A : Set X} (hA : A ∈ residual X) : e ⁻¹' A ∈ residual X := by
  rw [mem_residual_iff] at hA ⊢
  rcases hA with ⟨S, hopen, hdense, hcnt, hsub⟩
  refine ⟨(fun t => e ⁻¹' t) '' S, ?_, ?_, hcnt.image _, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hopen t ht).preimage e.continuous
  · rintro _ ⟨t, ht, rfl⟩
    intro x
    have hx := hdense t ht (e x)
    rw [← e.preimage_closure t]
    exact hx
  · intro x hx
    apply hsub
    intro t ht
    exact hx (e ⁻¹' t) ⟨t, ht, rfl⟩

private lemma baire_zero_one_E0 {A : Set (ℕ → Bool)}
    (hBP : HasBaireProperty A) (hinv : ∀ x y, E0.r x y → (x ∈ A ↔ y ∈ A)) :
    Aᶜ ∈ residual (ℕ → Bool) ∨ A ∈ residual (ℕ → Bool) := by
  rcases hBP with ⟨U, hU, hres⟩
  by_cases hne : U.Nonempty
  · right
    rcases hne with ⟨x₀, hx₀⟩
    rcases cyl_subset_of_isOpen hU hx₀ with ⟨N, s, _, hsubU⟩
    have hs_res : (cyl N s \ A)ᶜ ∈ residual (ℕ → Bool) := by
      refine Filter.mem_of_superset hres ?_
      intro x hx hmem
      apply hx
      exact Or.inr ⟨hsubU hmem.1, hmem.2⟩
    have hall : ∀ t : Fin N → Bool, (cyl N t \ A)ᶜ ∈ residual (ℕ → Bool) := by
      intro t
      have hpre := homeo_preimage_mem_residual (flipHomeo N t s) hs_res
      refine Filter.mem_of_superset hpre ?_
      intro x hx hmem
      apply hx
      refine ⟨(flipHomeo_cyl N t s x).mpr hmem.1, ?_⟩
      intro hA'
      exact hmem.2 ((hinv x (flipHomeo N t s x) (flipHomeo_E0 N t s x)).mpr hA')
    have hinter : (⋂ t : Fin N → Bool, (cyl N t \ A)ᶜ) ∈ residual (ℕ → Bool) :=
      countable_iInter_mem.mpr hall
    refine Filter.mem_of_superset hinter ?_
    intro x hx
    rw [Set.mem_iInter] at hx
    let t : Fin N → Bool := fun i => x i.val
    have hxt : x ∉ cyl N t \ A := hx t
    by_contra hxnA
    exact hxt ⟨fun _ => rfl, hxnA⟩
  · left
    have hUemp : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hUemp] at hres
    refine Filter.mem_of_superset hres ?_
    intro x hx hxA
    exact hx (Or.inl ⟨hxA, id⟩)

private lemma E0_generic_ergodic (f : (ℕ → Bool) → (ℕ → Bool))
    (hf : BaireMeasurable f) (hinv : ∀ x y, E0.r x y → f x = f y) :
    ∃ y₀ : ℕ → Bool, {x : ℕ → Bool | f x = y₀} ∈ residual (ℕ → Bool) := by
  let A : ℕ → Set (ℕ → Bool) := fun k => {x | f x k = true}
  have h01 : ∀ k : ℕ, (A k)ᶜ ∈ residual (ℕ → Bool) ∨ A k ∈ residual (ℕ → Bool) := by
    intro k
    have hopen : IsOpen {y : ℕ → Bool | y k = true} := by
      have heq : {y : ℕ → Bool | y k = true} = {y : ℕ → Bool | y k = false}ᶜ := by
        ext y
        cases y k <;> simp
      rw [heq]
      exact (isClosed_eq (continuous_apply k) continuous_const).isOpen_compl
    have hBP : HasBaireProperty (A k) := hf _ hopen
    have hAinv : ∀ x y, E0.r x y → (x ∈ A k ↔ y ∈ A k) := fun x y hxy => by
      change f x k = true ↔ f y k = true
      rw [hinv x y hxy]
    exact baire_zero_one_E0 hBP hAinv
  classical
  let y₀ : ℕ → Bool := fun k => if A k ∈ residual (ℕ → Bool) then true else false
  refine ⟨y₀, ?_⟩
  have hk_res : ∀ k : ℕ, {x : ℕ → Bool | f x k = y₀ k} ∈ residual (ℕ → Bool) := by
    intro k
    by_cases hmem : A k ∈ residual (ℕ → Bool)
    · have hy : y₀ k = true := if_pos hmem
      simp only [hy]
      exact hmem
    · have hy : y₀ k = false := if_neg hmem
      have hc : (A k)ᶜ ∈ residual (ℕ → Bool) := (h01 k).resolve_right hmem
      refine Filter.mem_of_superset hc ?_
      intro x hx
      change f x k = y₀ k
      rw [hy]
      cases hfk : f x k
      · rfl
      · exact False.elim (hx hfk)
  refine Filter.mem_of_superset (countable_iInter_mem.mpr hk_res) ?_
  intro x hx
  funext k
  exact Set.mem_iInter.mp hx k

private lemma borelEquivRel_E0 : BorelEquivRel (ℕ → Bool) E0 := by
  unfold BorelEquivRel
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | E0.r p.1 p.2} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p : (ℕ → Bool) × (ℕ → Bool) | p.1 n = p.2 n} := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_iInter]
    rfl
  rw [heq]
  refine MeasurableSet.iUnion (fun N => MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ => ?_)))
  have hcl : IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | p.1 n = p.2 n} :=
    isClosed_eq ((continuous_apply n).comp continuous_fst) ((continuous_apply n).comp continuous_snd)
  exact hcl.measurableSet

private lemma compl_singleton_mem_residual (z : ℕ → Bool) :
    ({z}ᶜ : Set (ℕ → Bool)) ∈ residual (ℕ → Bool) := by
  refine residual_of_dense_open isClosed_singleton.isOpen_compl ?_
  intro x
  rw [mem_closure_iff]
  intro U hU hxU
  rcases cyl_subset_of_isOpen hU hxU with ⟨N, s, _, hsub⟩
  let y : ℕ → Bool := fun n => if h : n < N then s ⟨n, h⟩ else !(z n)
  refine ⟨y, hsub (fun i => by simp [y, i.isLt]), ?_⟩
  intro hyz
  have hN : y N = z N := congrFun hyz N
  dsimp [y] at hN
  have hnot : ¬ N < N := Nat.lt_irrefl N
  simp only [hnot, dite_false] at hN
  cases hzn : z N <;> simp [hzn] at hN

private lemma E0_class_compl_mem_residual (x₀ : ℕ → Bool) :
    {y : ℕ → Bool | ¬ E0.r x₀ y} ∈ residual (ℕ → Bool) := by
  let enum : (Σ N : ℕ, Fin N → Bool) → (ℕ → Bool) :=
    fun ⟨N, s⟩ n => if h : n < N then s ⟨n, h⟩ else x₀ n
  have hmem : ∀ p : Σ N : ℕ, Fin N → Bool, ({enum p}ᶜ : Set (ℕ → Bool)) ∈ residual (ℕ → Bool) :=
    fun p => compl_singleton_mem_residual (enum p)
  refine Filter.mem_of_superset (countable_iInter_mem.mpr hmem) ?_
  intro y hy ⟨N, hN⟩
  rw [Set.mem_iInter] at hy
  let p : Σ N : ℕ, Fin N → Bool := ⟨N, fun i => y i.val⟩
  apply hy p
  funext n
  dsimp [enum, p]
  split_ifs with hn
  · rfl
  · exact (hN n (Nat.not_lt.mp hn)).symm

private lemma not_baireReducible_E0_eq :
    ¬ BaireReducible E0 (EqSetoid (ℕ → Bool)) := by
  rintro ⟨g, hg_baire, hg_red⟩
  have hinv : ∀ x y, E0.r x y → g x = g y := fun x y hxy => (hg_red x y).mp hxy
  obtain ⟨y₀, hy₀⟩ := E0_generic_ergodic g hg_baire hinv
  have hne1 : ({x : ℕ → Bool | g x = y₀}).Nonempty :=
    (dense_of_mem_residual hy₀).nonempty
  rcases hne1 with ⟨x₁, hx₁⟩
  have hinter : ({x : ℕ → Bool | g x = y₀} ∩ {x : ℕ → Bool | ¬ E0.r x₁ x}) ∈ residual (ℕ → Bool) :=
    Filter.inter_mem hy₀ (E0_class_compl_mem_residual x₁)
  rcases (dense_of_mem_residual hinter).nonempty with ⟨x₂, hx₂_eq, hx₂_notE0⟩
  have hgx : g x₁ = g x₂ := hx₁.trans hx₂_eq.symm
  exact hx₂_notE0 ((hg_red x₁ x₂).mpr hgx)

private lemma part2 :
    (∀ f : (ℕ → Bool) → (ℕ → Bool),
        BaireMeasurable f → (∀ x y, E0.r x y → f x = f y) →
        ∃ y₀ : ℕ → Bool, {x : ℕ → Bool | f x = y₀} ∈ residual (ℕ → Bool)) ∧
      BorelEquivRel (ℕ → Bool) E0 ∧
      ¬ BaireReducible E0 (EqSetoid (ℕ → Bool)) ∧
      ¬ BorelReducible E0 (EqSetoid (ℕ → Bool)) :=
  ⟨E0_generic_ergodic, borelEquivRel_E0, not_baireReducible_E0_eq,
    fun h => not_baireReducible_E0_eq (part1 E0 (EqSetoid (ℕ → Bool)) h).1⟩

/-! ## Section 3: Separation of Baire reducibility from Borel reducibility (Part 3) -/

private def Cset : Set (ℕ → Bool) :=
  {x | ∀ n : ℕ, x (2 * n) = false}

private lemma isClosed_Cset : IsClosed Cset := by
  have heq : Cset = ⋂ n : ℕ, {x : ℕ → Bool | x (2 * n) = false} := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [heq]
  refine isClosed_iInter (fun n => ?_)
  exact isClosed_eq (continuous_apply (2 * n)) continuous_const

private lemma compl_Cset_mem_residual : Csetᶜ ∈ residual (ℕ → Bool) := by
  refine residual_of_dense_open isClosed_Cset.isOpen_compl ?_
  intro x
  rw [mem_closure_iff]
  intro U hU hxU
  rcases cyl_subset_of_isOpen hU hxU with ⟨N, s, _, hsub⟩
  let y : ℕ → Bool := fun n => if h : n < N then s ⟨n, h⟩ else true
  refine ⟨y, hsub (fun i => by simp [y, i.isLt]), ?_⟩
  intro hyC
  have h2N := hyC N
  dsimp [y] at h2N
  have hnot : ¬ 2 * N < N := by omega
  simp only [hnot, dite_false] at h2N
  exact Bool.noConfusion h2N

private def Esep : Setoid (ℕ → Bool) where
  r x y := x = y ∨ (x ∈ Cset ∧ y ∈ Cset ∧ E0.r x y)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hx, hy, hxy⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hx, E0.symm hxy⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy, hxy⟩) hyz
        · exact hyz
        · rcases hyz with rfl | ⟨_, hz, hyz⟩
          · exact Or.inr ⟨hx, hy, hxy⟩
          · exact Or.inr ⟨hx, hz, E0.trans hxy hyz⟩ }

private lemma borelEquivRel_eq : BorelEquivRel (ℕ → Bool) (EqSetoid (ℕ → Bool)) :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

private lemma borelEquivRel_Esep : BorelEquivRel (ℕ → Bool) Esep := by
  unfold BorelEquivRel
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | Esep.r p.1 p.2} =
      {p | p.1 = p.2} ∪
        (({p | p.1 ∈ Cset} ∩ {p | p.2 ∈ Cset}) ∩ {p | E0.r p.1 p.2}) := by
    ext ⟨x, y⟩
    constructor
    · rintro (h | ⟨hx, hy, h0⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨hx, hy⟩, h0⟩
    · rintro (h | ⟨⟨hx, hy⟩, h0⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx, hy, h0⟩
  rw [heq]
  exact borelEquivRel_eq.union
    (((isClosed_Cset.preimage continuous_fst).measurableSet.inter
      (isClosed_Cset.preimage continuous_snd).measurableSet).inter borelEquivRel_E0)

private def consBool (b : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => x n

private lemma continuous_consBool (b : Bool) : Continuous (consBool b) := by
  refine continuous_pi (fun n => ?_)
  cases n with
  | zero => exact continuous_const
  | succ k => exact continuous_apply k

private lemma consBool_inj {b₁ b₂ : Bool} {x₁ x₂ : ℕ → Bool}
    (h : consBool b₁ x₁ = consBool b₂ x₂) : b₁ = b₂ ∧ x₁ = x₂ := by
  refine ⟨congrFun h 0, ?_⟩
  funext k
  exact congrFun h (k + 1)

private def embC (z : ℕ → Bool) : ℕ → Bool :=
  fun n => if n % 2 = 0 then false else z (n / 2)

private lemma continuous_embC : Continuous embC := by
  refine continuous_pi (fun n => ?_)
  dsimp [embC]
  split_ifs
  · exact continuous_const
  · exact continuous_apply (n / 2)

private lemma embC_mem_Cset (z : ℕ → Bool) : embC z ∈ Cset := by
  intro n
  dsimp [embC]
  have hmod : (2 * n) % 2 = 0 := by omega
  simp only [hmod, ite_true]

private lemma embC_E0_iff (z₁ z₂ : ℕ → Bool) :
    E0.r (embC z₁) (embC z₂) ↔ E0.r z₁ z₂ := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hodd := hN (2 * k + 1) (by omega)
    dsimp [embC] at hodd
    have hm : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    simp only [hm, ite_false, hd] at hodd
    exact hodd
  · rintro ⟨N, hN⟩
    refine ⟨2 * N, fun n hn => ?_⟩
    dsimp [embC]
    split_ifs with hmod
    · rfl
    · exact hN (n / 2) (by omega)

private lemma part3 :
    ∃ E F : Setoid (ℕ → Bool),
      BorelEquivRel (ℕ → Bool) E ∧
      BorelEquivRel (ℕ → Bool) F ∧
      BaireReducible E F ∧
      (∃ φ : Quotient E → Quotient F, Function.Injective φ) ∧
      ¬ BorelReducible E F := by
  classical
  let g : (ℕ → Bool) → (ℕ → Bool) := fun x =>
    if x ∈ Cset then consBool true (Quotient.out (Quotient.mk E0 x))
    else consBool false x
  have hg_red : IsReduction Esep (EqSetoid (ℕ → Bool)) g := by
    intro x y
    change Esep.r x y ↔ g x = g y
    by_cases hx : x ∈ Cset <;> by_cases hy : y ∈ Cset
    · simp only [g, hx, hy, ite_true]
      constructor
      · rintro (rfl | ⟨_, _, hxy⟩)
        · rfl
        · exact congrArg (consBool true) (congrArg Quotient.out (Quotient.sound hxy))
      · intro heq
        have hout := (consBool_inj heq).2
        have hq : Quotient.mk E0 x = Quotient.mk E0 y := by
          rw [← Quotient.out_eq (Quotient.mk E0 x), ← Quotient.out_eq (Quotient.mk E0 y), hout]
        exact Or.inr ⟨hx, hy, Quotient.exact hq⟩
    · simp only [g, hx, hy, ite_true, ite_false]
      constructor
      · rintro (rfl | ⟨_, hy', _⟩)
        · exact False.elim (hy hx)
        · exact False.elim (hy hy')
      · intro heq
        exact Bool.noConfusion (consBool_inj heq).1
    · simp only [g, hx, hy, ite_true, ite_false]
      constructor
      · rintro (rfl | ⟨hx', _, _⟩)
        · exact False.elim (hx hy)
        · exact False.elim (hx hx')
      · intro heq
        exact Bool.noConfusion (consBool_inj heq).1
    · simp only [g, hx, hy, ite_false]
      constructor
      · rintro (rfl | ⟨hx', _, _⟩)
        · rfl
        · exact False.elim (hx hx')
      · intro heq
        exact Or.inl (consBool_inj heq).2
  have hg_baire : BaireMeasurable g := by
    intro V hV
    let U : Set (ℕ → Bool) := Csetᶜ ∩ consBool false ⁻¹' V
    refine ⟨U, isClosed_Cset.isOpen_compl.inter (hV.preimage (continuous_consBool false)), ?_⟩
    refine Filter.mem_of_superset compl_Cset_mem_residual ?_
    intro x hx hsym
    have hgx : g x = consBool false x := if_neg hx
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply h2
      refine ⟨hx, ?_⟩
      change consBool false x ∈ V
      rw [← hgx]
      exact h1
    · apply h2
      change g x ∈ V
      rw [hgx]
      exact h1.2
  have hnot_borel : ¬ BorelReducible Esep (EqSetoid (ℕ → Bool)) := by
    rintro ⟨h, hh_meas, hh_red⟩
    apply not_baireReducible_E0_eq
    refine (part1 E0 (EqSetoid (ℕ → Bool)) ⟨h ∘ embC, hh_meas.comp continuous_embC.measurable, ?_⟩).1
    intro z₁ z₂
    have h1 : E0.r z₁ z₂ ↔ Esep.r (embC z₁) (embC z₂) := by
      constructor
      · intro h0
        exact Or.inr ⟨embC_mem_Cset z₁, embC_mem_Cset z₂, (embC_E0_iff z₁ z₂).mpr h0⟩
      · rintro (heq | ⟨_, _, h0⟩)
        · rw [← embC_E0_iff, heq]
        · exact (embC_E0_iff z₁ z₂).mp h0
    exact h1.trans (hh_red (embC z₁) (embC z₂))
  exact ⟨Esep, EqSetoid (ℕ → Bool), borelEquivRel_Esep, borelEquivRel_eq,
    ⟨g, hg_baire, hg_red⟩, quotient_inj_of_reduction hg_red, hnot_borel⟩

end OMA.P_mo_445840

/-! ## Section 4: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_445840.main :=
  ⟨fun E F h => OMA.P_mo_445840.part1 E F h, OMA.P_mo_445840.part2, OMA.P_mo_445840.part3⟩
