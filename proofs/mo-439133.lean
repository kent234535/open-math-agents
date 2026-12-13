import OMAStatements.S_mo_439133

namespace OMA.P_mo_439133

open OMA.S_mo_439133

/-! ### Elementary Finset / List helpers (zero extra Mathlib imports) -/

private lemma finset_sum_mul {ι : Type*} (s : Finset ι) (f : ι → Int) (a : Int) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_mul, ih]

private lemma finset_mul_sum {ι : Type*} (s : Finset ι) (f : ι → Int) (a : Int) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

private lemma finset_sum_ite_one {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ a ∈ s, if p a then (1 : Int) else 0) = ((s.filter p).card : Int) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, ih, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (fun hm => hx (Finset.mem_filter.mp hm).1), Nat.cast_add,
        Nat.cast_one, add_comm]
    · simp

private lemma finset_sum_comm {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → Int) :
    (∑ i ∈ s, ∑ j ∈ t, f i j) = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_insert hx]

private lemma finset_sum_product {α β : Type*} (s : Finset α) (t : Finset β) (f : α × β → Int) :
    (∑ p ∈ s ×ˢ t, f p) = ∑ a ∈ s, ∑ b ∈ t, f (a, b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hprod : insert a s ×ˢ t = (t.image (Prod.mk a)) ∪ (s ×ˢ t) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | hx, hy⟩
        · exact Or.inl ⟨y, hy, rfl, rfl⟩
        · exact Or.inr ⟨hx, hy⟩
      · rintro (⟨b, hb, rfl, rfl⟩ | ⟨hx, hy⟩)
        · exact ⟨Or.inl rfl, hb⟩
        · exact ⟨Or.inr hx, hy⟩
    have hdisj : Disjoint (t.image (Prod.mk a)) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨b, _, rfl⟩
      exact ha (Finset.mem_product.mp hp2).1
    rw [hprod, Finset.sum_union hdisj, Finset.sum_insert ha, ih]
    congr 1
    rw [Finset.sum_image]
    intro b1 _ b2 _ h
    exact (Prod.mk.inj h).2

private lemma fintype_sum_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → Int) :
    (∑ p : α × β, f p) = ∑ a : α, ∑ b : β, f (a, b) := by
  change (∑ p ∈ (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β), f p) = _
  rw [finset_sum_product]

private lemma fin_sum_univ_succ {n : Nat} (f : Fin (n + 1) → Int) :
    (∑ i : Fin (n + 1), f i) = f 0 + ∑ i : Fin n, f i.succ := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, rfl⟩
  have hnot : (0 : Fin (n + 1)) ∉ (Finset.univ : Finset (Fin n)).map (Fin.succEmb n) := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro j
    exact Fin.succ_ne_zero j
  rw [huniv, Finset.sum_insert hnot, Finset.sum_map]
  rfl

private lemma list_le_sum_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
    rw [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | hm
    · omega
    · have := ih hm; omega

private lemma list_sum_ofFn_int {n : Nat} (f : Fin n → Nat) :
    ((List.ofFn f).sum : Int) = ∑ i : Fin n, (f i : Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Nat.cast_add, ih, fin_sum_univ_succ]

private lemma permCongr_finCongr_refl {d : Nat} (π : Equiv.Perm (Fin d)) :
    Equiv.permCongr (finCongr (rfl : d = d)) π = π := by
  refine Equiv.Perm.ext fun i => ?_
  simp

private lemma permCongr_finCongr_symm_refl {d : Nat} (π : Equiv.Perm (Fin d)) :
    Equiv.permCongr (finCongr (rfl : d = d)).symm π = π := by
  refine Equiv.Perm.ext fun i => ?_
  simp

/-! ### Part 1: Induction product on class functions of S_d -/

private lemma classFun_restrictPerm_of_equiv {d1 d2 k : Nat}
    {χ : Equiv.Perm (Fin k) → Int} (hχ : IsClassFun χ)
    {π1 : Equiv.Perm (Fin d1)} {π2 : Equiv.Perm (Fin d2)}
    {A1 : Finset (Fin d1)} {A2 : Finset (Fin d2)}
    (hc1 : A1.card = k) (hc2 : A2.card = k)
    (hi1 : ∀ x, x ∈ A1 ↔ π1 x ∈ A1) (hi2 : ∀ x, x ∈ A2 ↔ π2 x ∈ A2)
    (φ : ↥A1 ≃ ↥A2)
    (hinter : ∀ a : ↥A1, (φ ⟨π1 a.1, (hi1 a.1).mp a.2⟩).1 = π2 (φ a).1) :
    χ (restrictPerm π1 A1 hc1 hi1) = χ (restrictPerm π2 A2 hc2 hi2) := by
  let e1 : Fin k ≃ ↥A1 := (A1.orderIsoOfFin hc1).toEquiv
  let e2 : Fin k ≃ ↥A2 := (A2.orderIsoOfFin hc2).toEquiv
  let τ : Equiv.Perm (Fin k) := e1.trans (φ.trans e2.symm)
  have hconj : τ * restrictPerm π1 A1 hc1 hi1 * τ⁻¹ = restrictPerm π2 A2 hc2 hi2 := by
    refine Equiv.Perm.ext fun j => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, restrictPerm, τ,
      Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
    change e2.symm (φ (e1 (e1.symm ((π1.subtypePerm _) (e1 (e1.symm (φ.symm (e2 j)))))))) =
      e2.symm ((π2.subtypePerm _) (e2 j))
    rw [e1.apply_symm_apply, e1.apply_symm_apply]
    apply congrArg e2.symm
    apply Subtype.ext
    simpa [Equiv.Perm.subtypePerm_apply] using hinter (φ.symm (e2 j))
  have h := hχ τ (restrictPerm π1 A1 hc1 hi1)
  rw [hconj] at h
  exact h.symm

private lemma restrictPerm_eq_permCongr_univ {d : Nat} (π : Equiv.Perm (Fin d))
    (hc : (Finset.univ : Finset (Fin d)).card = d)
    (hi : ∀ x, x ∈ (Finset.univ : Finset (Fin d)) ↔ π x ∈ (Finset.univ : Finset (Fin d)))
    {χ : Equiv.Perm (Fin d) → Int} (hχ : IsClassFun χ) :
    χ (restrictPerm π Finset.univ hc hi) = χ π := by
  let e : Fin d ≃ ↥(Finset.univ : Finset (Fin d)) := (Finset.univ.orderIsoOfFin hc).toEquiv
  let τ : Equiv.Perm (Fin d) := e.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hconj : τ * restrictPerm π Finset.univ hc hi * τ⁻¹ = π := by
    refine Equiv.Perm.ext fun j => ?_
    simp [τ, restrictPerm, Equiv.Perm.subtypePerm_apply, e]
  have h := hχ τ (restrictPerm π Finset.univ hc hi)
  rw [hconj] at h
  exact h.symm

private lemma isClassFun_trivChar (n : Nat) : IsClassFun (trivChar n) := by
  intro _ _
  rfl

private lemma isClassFun_indProd {d1 d2 : Nat}
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (h1 : IsClassFun χ1) (h2 : IsClassFun χ2) : IsClassFun (indProd χ1 χ2) := by
  intro σ π
  unfold indProd
  refine Finset.sum_bij (fun A _ => A.map σ.symm.toEmbedding)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro A1 _ A2 _ hEq
    ext x
    have := Finset.ext_iff.mp hEq (σ.symm x)
    simpa [Finset.mem_map] using this
  · intro B _
    refine ⟨B.map σ.toEmbedding, Finset.mem_univ _, ?_⟩
    ext x
    simp
  · intro A _
    have hcard_eq : (A.map σ.symm.toEmbedding).card = A.card := Finset.card_map _
    have hinv_iff : (∀ x, x ∈ A ↔ (σ * π * σ⁻¹) x ∈ A) ↔
        (∀ y, y ∈ A.map σ.symm.toEmbedding ↔ π y ∈ A.map σ.symm.toEmbedding) := by
      constructor
      · intro h y
        have hy := h (σ y)
        simpa [Finset.mem_map_equiv, Equiv.Perm.mul_apply] using hy
      · intro h x
        have hx := h (σ.symm x)
        simpa [Finset.mem_map_equiv, Equiv.Perm.mul_apply] using hx
    by_cases hA : A.card = d1 ∧ ∀ x, x ∈ A ↔ (σ * π * σ⁻¹) x ∈ A
    · have hB : (A.map σ.symm.toEmbedding).card = d1 ∧
          ∀ y, y ∈ A.map σ.symm.toEmbedding ↔ π y ∈ A.map σ.symm.toEmbedding :=
        ⟨hcard_eq.trans hA.1, hinv_iff.mp hA.2⟩
      rw [dif_pos hA, dif_pos hB]
      congr 1
      · refine classFun_restrictPerm_of_equiv h1 hA.1 hB.1 hA.2 hB.2
          { toFun := fun a => ⟨σ.symm a.1, by simp [a.2]⟩
            invFun := fun b => ⟨σ b.1, by
              rcases Finset.mem_map.mp b.2 with ⟨x, hx, hxb⟩
              have hEq : σ b.1 = x := by
                have := congrArg σ hxb; simpa using this.symm
              rw [hEq]; exact hx⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun b => Subtype.ext (by simp) } ?_
        intro a
        simp [Equiv.Perm.mul_apply]
      · refine classFun_restrictPerm_of_equiv h2 _ _ _ _
          { toFun := fun a => ⟨σ.symm a.1, by
              have ha := Finset.mem_compl.mp a.2
              rw [Finset.mem_compl]
              intro hmem
              rcases Finset.mem_map.mp hmem with ⟨x, hx, hxe⟩
              exact ha (by rw [← σ.symm.injective hxe]; exact hx)⟩
            invFun := fun b => ⟨σ b.1, by
              have hb := Finset.mem_compl.mp b.2
              rw [Finset.mem_compl]
              intro hmem
              exact hb (Finset.mem_map.mpr ⟨σ b.1, hmem, by simp⟩)⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun b => Subtype.ext (by simp) } ?_
        intro a
        simp [Equiv.Perm.mul_apply]
    · have hB : ¬ ((A.map σ.symm.toEmbedding).card = d1 ∧
          ∀ y, y ∈ A.map σ.symm.toEmbedding ↔ π y ∈ A.map σ.symm.toEmbedding) := by
        rintro ⟨hc, hi⟩
        exact hA ⟨hcard_eq.symm.trans hc, hinv_iff.mpr hi⟩
      rw [dif_neg hA, dif_neg hB]

private lemma indProd_comm {d1 d2 : Nat}
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (h1 : IsClassFun χ1) (h2 : IsClassFun χ2) (π : Equiv.Perm (Fin (d2 + d1))) :
    indProd χ1 χ2 (Equiv.permCongr (finCongr (Nat.add_comm d1 d2)).symm π) =
      indProd χ2 χ1 π := by
  let e : Fin (d1 + d2) ≃ Fin (d2 + d1) := finCongr (Nat.add_comm d1 d2)
  let π' : Equiv.Perm (Fin (d1 + d2)) := Equiv.permCongr e.symm π
  change indProd χ1 χ2 π' = indProd χ2 χ1 π
  unfold indProd
  refine Finset.sum_bij (fun A _ => (A.map e.toEmbedding)ᶜ)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro A1 _ A2 _ hEq
    have hEq' : A1.map e.toEmbedding = A2.map e.toEmbedding := compl_injective hEq
    ext x
    have := Finset.ext_iff.mp hEq' (e x)
    simpa [Finset.mem_map] using this
  · intro B _
    refine ⟨Bᶜ.map e.symm.toEmbedding, Finset.mem_univ _, ?_⟩
    ext y
    simp [Finset.mem_compl, Finset.mem_map_equiv]
  · intro A _
    have hle : A.card ≤ d1 + d2 := by
      have := Finset.card_le_univ A
      simpa using this
    have hcardB : (A.map e.toEmbedding)ᶜ.card = d2 ↔ A.card = d1 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_map]
      omega
    have hinvB : (∀ y, y ∈ (A.map e.toEmbedding)ᶜ ↔ π y ∈ (A.map e.toEmbedding)ᶜ) ↔
        (∀ x, x ∈ A ↔ π' x ∈ A) := by
      constructor
      · intro h x
        have hx := h (e x)
        simp only [Finset.mem_compl, Finset.mem_map_equiv, not_iff_not] at hx
        simpa [π', Equiv.permCongr_apply] using hx
      · intro h y
        have hy := h (e.symm y)
        simp only [Finset.mem_compl, Finset.mem_map_equiv, not_iff_not]
        simpa [π', Equiv.permCongr_apply] using hy
    by_cases hA : A.card = d1 ∧ ∀ x, x ∈ A ↔ π' x ∈ A
    · have hB : (A.map e.toEmbedding)ᶜ.card = d2 ∧
          ∀ y, y ∈ (A.map e.toEmbedding)ᶜ ↔ π y ∈ (A.map e.toEmbedding)ᶜ :=
        ⟨hcardB.mpr hA.1, hinvB.mpr hA.2⟩
      rw [dif_pos hA, dif_pos hB, mul_comm]
      congr 1
      · refine classFun_restrictPerm_of_equiv h2 _ hB.1 _ hB.2
          { toFun := fun a => ⟨e a.1, by
              have ha := Finset.mem_compl.mp a.2
              rw [Finset.mem_compl]
              intro hmem
              rcases Finset.mem_map.mp hmem with ⟨x, hx, hxe⟩
              exact ha (by rw [← e.injective hxe]; exact hx)⟩
            invFun := fun b => ⟨e.symm b.1, by
              have hb := Finset.mem_compl.mp b.2
              rw [Finset.mem_compl]
              intro hmem
              exact hb (Finset.mem_map.mpr ⟨e.symm b.1, hmem, by simp⟩)⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun b => Subtype.ext (by simp) } ?_
        intro a
        simp [π', Equiv.permCongr_apply]
      · refine classFun_restrictPerm_of_equiv h1 hA.1 _ hA.2 _
          { toFun := fun a => ⟨e a.1, by simp [a.2]⟩
            invFun := fun b => ⟨e.symm b.1, by
              have hb : b.1 ∈ A.map e.toEmbedding := by
                simpa [Finset.mem_compl] using b.2
              exact (Finset.mem_map_equiv (f := e)).mp hb⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun b => Subtype.ext (by simp) } ?_
        intro a
        simp [π', Equiv.permCongr_apply]
    · have hB : ¬ ((A.map e.toEmbedding)ᶜ.card = d2 ∧
          ∀ y, y ∈ (A.map e.toEmbedding)ᶜ ↔ π y ∈ (A.map e.toEmbedding)ᶜ) := by
        rintro ⟨hc, hi⟩
        exact hA ⟨hcardB.mp hc, hinvB.mp hi⟩
      rw [dif_neg hA, dif_neg hB]

/-- Symmetric 3-block sum over disjoint pi-invariant pairs (A1, A2) of sizes d1, d2. -/
private def indProd3 {d1 d2 d3 : Nat}
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (χ3 : Equiv.Perm (Fin d3) → Int) (π : Equiv.Perm (Fin (d1 + (d2 + d3)))) : Int :=
  ∑ p : Finset (Fin (d1 + (d2 + d3))) × Finset (Fin (d1 + (d2 + d3))),
    if h : p.1.card = d1 ∧ p.2.card = d2 ∧ Disjoint p.1 p.2 ∧
        (∀ x, x ∈ p.1 ↔ π x ∈ p.1) ∧ (∀ x, x ∈ p.2 ↔ π x ∈ p.2) then
      χ1 (restrictPerm π p.1 h.1 h.2.2.2.1) *
      χ2 (restrictPerm π p.2 h.2.1 h.2.2.2.2) *
      χ3 (restrictPerm π (p.1 ∪ p.2)ᶜ
        (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint h.2.2.1,
            h.1, h.2.1]; omega)
        (fun x => by simp [Finset.mem_compl, h.2.2.2.1 x, h.2.2.2.2 x]))
    else 0

private lemma indProd_assoc_right {d1 d2 d3 : Nat}
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (χ3 : Equiv.Perm (Fin d3) → Int)
    (h2 : IsClassFun χ2) (h3 : IsClassFun χ3)
    (π : Equiv.Perm (Fin (d1 + (d2 + d3)))) :
    indProd χ1 (indProd χ2 χ3) π = indProd3 χ1 χ2 χ3 π := by
  unfold indProd indProd3
  rw [fintype_sum_prod]
  refine Finset.sum_congr rfl fun A1 _ => ?_
  by_cases hA1 : A1.card = d1 ∧ ∀ x, x ∈ A1 ↔ π x ∈ A1
  · rw [dif_pos hA1, finset_mul_sum]
    have hA1c : A1ᶜ.card = d2 + d3 := by
      rw [Finset.card_compl, Fintype.card_fin, hA1.1]; omega
    have hA1c_inv : ∀ x, x ∈ A1ᶜ ↔ π x ∈ A1ᶜ := fun x => by simp [Finset.mem_compl, hA1.2 x]
    let fA1c := A1ᶜ.orderIsoOfFin hA1c
    let emb : Fin (d2 + d3) ↪ Fin (d1 + (d2 + d3)) :=
      ⟨fun i => (fA1c i).1, fun i j hij => fA1c.injective (Subtype.ext hij)⟩
    refine Finset.sum_bij_ne_zero (fun C2 _ _ => C2.map emb)
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro C1 _ _ C2 _ _ hEq
      ext i
      have := Finset.ext_iff.mp hEq (emb i)
      simpa [Finset.mem_map, emb.injective.eq_iff] using this
    · intro A2 _ hA2nz
      have hP : A1.card = d1 ∧ A2.card = d2 ∧ Disjoint A1 A2 ∧
          (∀ x, x ∈ A1 ↔ π x ∈ A1) ∧ (∀ x, x ∈ A2 ↔ π x ∈ A2) := by
        by_contra hc; simp [hc] at hA2nz
      let C2 : Finset (Fin (d2 + d3)) := Finset.univ.filter (fun i => (fA1c i).1 ∈ A2)
      have hC2_map : C2.map emb = A2 := by
        ext y
        simp only [Finset.mem_map, C2, Finset.mem_filter, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hy
          have hyc : y ∈ A1ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hP.2.2.1 hy)
          have hval : (fA1c (fA1c.symm ⟨y, hyc⟩)).1 = y :=
            congrArg Subtype.val (fA1c.apply_symm_apply ⟨y, hyc⟩)
          refine ⟨fA1c.symm ⟨y, hyc⟩, ?_, hval⟩
          rw [hval]; exact hy
      have hC2_card : C2.card = d2 := by
        have := Finset.card_map emb (s := C2)
        rw [hC2_map, hP.2.1] at this
        exact this.symm
      have hC2_inv : ∀ i, i ∈ C2 ↔ restrictPerm π A1ᶜ hA1c hA1c_inv i ∈ C2 := by
        intro i
        simp only [C2, Finset.mem_filter, Finset.mem_univ, true_and, restrictPerm,
          Equiv.trans_apply, Equiv.Perm.subtypePerm_apply, fA1c]
        have hstep : ((A1ᶜ.orderIsoOfFin hA1c) ((A1ᶜ.orderIsoOfFin hA1c).symm
            ⟨π ((A1ᶜ.orderIsoOfFin hA1c) i).1, (hA1c_inv _).mp ((A1ᶜ.orderIsoOfFin hA1c) i).2⟩)).1 =
            π ((A1ᶜ.orderIsoOfFin hA1c) i).1 :=
          congrArg Subtype.val ((A1ᶜ.orderIsoOfFin hA1c).apply_symm_apply _)
        change ((A1ᶜ.orderIsoOfFin hA1c) i).1 ∈ A2 ↔
          ((A1ᶜ.orderIsoOfFin hA1c) ((A1ᶜ.orderIsoOfFin hA1c).symm
            ⟨π ((A1ᶜ.orderIsoOfFin hA1c) i).1, (hA1c_inv _).mp ((A1ᶜ.orderIsoOfFin hA1c) i).2⟩)).1 ∈ A2
        rw [hstep]
        exact hP.2.2.2.2 _
      refine ⟨C2, Finset.mem_univ _, ?_, hC2_map⟩
      rw [dif_pos ⟨hC2_card, hC2_inv⟩, ← mul_assoc]
      rw [dif_pos hP] at hA2nz
      have h2eq : χ2 (restrictPerm (restrictPerm π A1ᶜ hA1c hA1c_inv) C2 hC2_card hC2_inv) =
          χ2 (restrictPerm π A2 hP.2.1 hP.2.2.2.2) := by
        refine classFun_restrictPerm_of_equiv h2 hC2_card hP.2.1 hC2_inv hP.2.2.2.2
          { toFun := fun i => ⟨(fA1c i.1).1, (Finset.mem_filter.mp i.2).2⟩
            invFun := fun y =>
              have hyc : y.1 ∈ A1ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hP.2.2.1 y.2)
              ⟨fA1c.symm ⟨y.1, hyc⟩, by
                have hval : (fA1c (fA1c.symm ⟨y.1, hyc⟩)).1 = y.1 :=
                  congrArg Subtype.val (fA1c.apply_symm_apply ⟨y.1, hyc⟩)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; exact y.2⟩⟩
            left_inv := fun i => Subtype.ext (fA1c.symm_apply_apply i.1)
            right_inv := fun y => Subtype.ext (by dsimp; exact congrArg Subtype.val (fA1c.apply_symm_apply _)) } ?_
        intro i
        exact congrArg Subtype.val (fA1c.apply_symm_apply _)
      have hC2c_card : C2ᶜ.card = d3 := by
        rw [Finset.card_compl, Fintype.card_fin, hC2_card]; omega
      have hC2c_inv : ∀ i, i ∈ C2ᶜ ↔ restrictPerm π A1ᶜ hA1c hA1c_inv i ∈ C2ᶜ := fun i => by
        simp [Finset.mem_compl, hC2_inv i]
      have hA12c_card : (A1 ∪ A2)ᶜ.card = d3 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hP.2.2.1,
          hP.1, hP.2.1]; omega
      have hA12c_inv : ∀ x, x ∈ (A1 ∪ A2)ᶜ ↔ π x ∈ (A1 ∪ A2)ᶜ := fun x => by
        simp [Finset.mem_compl, hP.2.2.2.1 x, hP.2.2.2.2 x]
      have h3eq : χ3 (restrictPerm (restrictPerm π A1ᶜ hA1c hA1c_inv) C2ᶜ hC2c_card hC2c_inv) =
          χ3 (restrictPerm π (A1 ∪ A2)ᶜ hA12c_card hA12c_inv) := by
        refine classFun_restrictPerm_of_equiv h3 hC2c_card hA12c_card hC2c_inv hA12c_inv
          { toFun := fun i => ⟨(fA1c i.1).1, by
              rw [Finset.mem_compl, Finset.mem_union]
              rintro (h1m | h2m)
              · exact (Finset.mem_compl.mp (fA1c i.1).2) h1m
              · exact (Finset.mem_compl.mp i.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2m⟩)⟩
            invFun := fun y =>
              have hy1 : y.1 ∈ A1ᶜ := Finset.mem_compl.mpr (fun hm =>
                (Finset.mem_compl.mp y.2) (Finset.mem_union_left _ hm))
              ⟨fA1c.symm ⟨y.1, hy1⟩, by
                rw [Finset.mem_compl]
                intro hm
                have hval : (fA1c (fA1c.symm ⟨y.1, hy1⟩)).1 = y.1 :=
                  congrArg Subtype.val (fA1c.apply_symm_apply ⟨y.1, hy1⟩)
                have h2m : y.1 ∈ A2 := by rw [← hval]; exact (Finset.mem_filter.mp hm).2
                exact (Finset.mem_compl.mp y.2) (Finset.mem_union_right _ h2m)⟩
            left_inv := fun i => Subtype.ext (fA1c.symm_apply_apply i.1)
            right_inv := fun y => Subtype.ext (by dsimp; exact congrArg Subtype.val (fA1c.apply_symm_apply _)) } ?_
        intro i
        exact congrArg Subtype.val (fA1c.apply_symm_apply _)
      rw [h2eq, h3eq]
      exact hA2nz
    · intro C2 _ hC2nz
      have hC2 : C2.card = d2 ∧ ∀ i, i ∈ C2 ↔ restrictPerm π A1ᶜ hA1c hA1c_inv i ∈ C2 := by
        by_contra hc; simp [hc] at hC2nz
      let A2 := C2.map emb
      have hA2_card : A2.card = d2 := by rw [Finset.card_map, hC2.1]
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx2 with ⟨i, _, rfl⟩
        exact (Finset.mem_compl.mp (fA1c i).2) hx1
      have hA2_inv : ∀ y, y ∈ A2 ↔ π y ∈ A2 := by
        intro y
        simp only [A2, Finset.mem_map, emb]
        constructor
        · rintro ⟨i, hi, rfl⟩
          refine ⟨restrictPerm π A1ᶜ hA1c hA1c_inv i, (hC2.2 i).mp hi, ?_⟩
          exact congrArg Subtype.val (fA1c.apply_symm_apply _)
        · rintro ⟨i, hi, hie⟩
          have hyc : y ∈ A1ᶜ := (hA1c_inv y).mpr (by rw [← hie]; exact (fA1c i).2)
          let j := fA1c.symm ⟨y, hyc⟩
          have hval : (fA1c j).1 = y := congrArg Subtype.val (fA1c.apply_symm_apply ⟨y, hyc⟩)
          have hji : restrictPerm π A1ᶜ hA1c hA1c_inv j = i := by
            apply fA1c.injective; apply Subtype.ext
            have h1 : (fA1c (restrictPerm π A1ᶜ hA1c hA1c_inv j)).1 = π (fA1c j).1 :=
              congrArg Subtype.val (fA1c.apply_symm_apply _)
            exact (h1.trans (congrArg π hval)).trans hie.symm
          refine ⟨j, (hC2.2 j).mpr (by rw [hji]; exact hi), hval⟩
      have hP : A1.card = d1 ∧ A2.card = d2 ∧ Disjoint A1 A2 ∧
          (∀ x, x ∈ A1 ↔ π x ∈ A1) ∧ (∀ x, x ∈ A2 ↔ π x ∈ A2) :=
        ⟨hA1.1, hA2_card, hdisj, hA1.2, hA2_inv⟩
      rw [dif_pos hC2, dif_pos hP, ← mul_assoc]
      have h2eq : χ2 (restrictPerm (restrictPerm π A1ᶜ hA1c hA1c_inv) C2 hC2.1 hC2.2) =
          χ2 (restrictPerm π A2 hA2_card hA2_inv) := by
        refine classFun_restrictPerm_of_equiv h2 hC2.1 hA2_card hC2.2 hA2_inv
          { toFun := fun i => ⟨emb i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
            invFun := fun y =>
              have hyc : y.1 ∈ A1ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj y.2)
              ⟨fA1c.symm ⟨y.1, hyc⟩, by
                rcases Finset.mem_map.mp y.2 with ⟨i, hi, hie⟩
                have hEq : fA1c.symm ⟨y.1, hyc⟩ = i := by
                  apply fA1c.injective; apply Subtype.ext
                  have h1 : (fA1c (fA1c.symm ⟨y.1, hyc⟩)).1 = y.1 :=
                    congrArg Subtype.val (fA1c.apply_symm_apply ⟨y.1, hyc⟩)
                  exact h1.trans hie.symm
                rw [hEq]; exact hi⟩
            left_inv := fun i => Subtype.ext (fA1c.symm_apply_apply i.1)
            right_inv := fun y => Subtype.ext (by dsimp; exact congrArg Subtype.val (fA1c.apply_symm_apply _)) } ?_
        intro i
        exact congrArg Subtype.val (fA1c.apply_symm_apply _)
      have hC2c_card : C2ᶜ.card = d3 := by
        rw [Finset.card_compl, Fintype.card_fin, hC2.1]; omega
      have hC2c_inv : ∀ i, i ∈ C2ᶜ ↔ restrictPerm π A1ᶜ hA1c hA1c_inv i ∈ C2ᶜ := fun i => by
        simp [Finset.mem_compl, hC2.2 i]
      have hA12c_card : (A1 ∪ A2)ᶜ.card = d3 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
          hA1.1, hA2_card]; omega
      have hA12c_inv : ∀ x, x ∈ (A1 ∪ A2)ᶜ ↔ π x ∈ (A1 ∪ A2)ᶜ := fun x => by
        simp [Finset.mem_compl, hA1.2 x, hA2_inv x]
      have h3eq : χ3 (restrictPerm (restrictPerm π A1ᶜ hA1c hA1c_inv) C2ᶜ hC2c_card hC2c_inv) =
          χ3 (restrictPerm π (A1 ∪ A2)ᶜ hA12c_card hA12c_inv) := by
        refine classFun_restrictPerm_of_equiv h3 hC2c_card hA12c_card hC2c_inv hA12c_inv
          { toFun := fun i => ⟨emb i.1, by
              rw [Finset.mem_compl, Finset.mem_union]
              rintro (h1m | h2m)
              · exact (Finset.mem_compl.mp (fA1c i.1).2) h1m
              · rcases Finset.mem_map.mp h2m with ⟨j, hj, hje⟩
                exact (Finset.mem_compl.mp i.2) (by rw [← emb.injective hje]; exact hj)⟩
            invFun := fun y =>
              have hyc : y.1 ∈ A1ᶜ := Finset.mem_compl.mpr (fun hm =>
                (Finset.mem_compl.mp y.2) (Finset.mem_union_left _ hm))
              ⟨fA1c.symm ⟨y.1, hyc⟩, by
                rw [Finset.mem_compl]
                intro hm
                exact (Finset.mem_compl.mp y.2)
                  (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨fA1c.symm ⟨y.1, hyc⟩, hm,
                    congrArg Subtype.val (fA1c.apply_symm_apply ⟨y.1, hyc⟩)⟩))⟩
            left_inv := fun i => Subtype.ext (fA1c.symm_apply_apply i.1)
            right_inv := fun y => Subtype.ext (by dsimp; exact congrArg Subtype.val (fA1c.apply_symm_apply _)) } ?_
        intro i
        exact congrArg Subtype.val (fA1c.apply_symm_apply _)
      rw [h2eq, h3eq]
  · rw [dif_neg hA1]
    symm
    refine Finset.sum_eq_zero fun A2 _ => ?_
    have hneg : ¬ (A1.card = d1 ∧ A2.card = d2 ∧ Disjoint A1 A2 ∧
        (∀ x, x ∈ A1 ↔ π x ∈ A1) ∧ (∀ x, x ∈ A2 ↔ π x ∈ A2)) := fun h =>
      hA1 ⟨h.1, h.2.2.2.1⟩
    rw [dif_neg hneg]

private lemma indProd_assoc {d1 d2 d3 : Nat}
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (χ3 : Equiv.Perm (Fin d3) → Int)
    (h1 : IsClassFun χ1) (h2 : IsClassFun χ2) (h3 : IsClassFun χ3)
    (π : Equiv.Perm (Fin (d1 + (d2 + d3)))) :
    indProd (indProd χ1 χ2) χ3 (Equiv.permCongr (finCongr (Nat.add_assoc d1 d2 d3)).symm π) =
      indProd χ1 (indProd χ2 χ3) π := by
  -- Use commutativity + indProd_assoc_right!
  -- (χ1 ⋆ χ2) ⋆ χ3 = χ3 ⋆ (χ1 ⋆ χ2) = indProd3 χ3 χ1 χ2 = indProd3 χ1 χ2 χ3 = χ1 ⋆ (χ2 ⋆ χ3)!
  let e_rot : Fin (d3 + (d1 + d2)) ≃ Fin (d1 + (d2 + d3)) := finCongr (by omega)
  let π_rot : Equiv.Perm (Fin (d3 + (d1 + d2))) := Equiv.permCongr e_rot.symm π
  have hstep1 : indProd (indProd χ1 χ2) χ3
      (Equiv.permCongr (finCongr (Nat.add_assoc d1 d2 d3)).symm π) =
      indProd χ3 (indProd χ1 χ2) π_rot := by
    have hc := indProd_comm (indProd χ1 χ2) χ3 (isClassFun_indProd χ1 χ2 h1 h2) h3 π_rot
    convert hc using 2
    refine Equiv.Perm.ext fun i => ?_
    simp [π_rot, e_rot, Equiv.permCongr_apply]
  rw [hstep1, indProd_assoc_right χ3 χ1 χ2 h1 h2 π_rot, indProd_assoc_right χ1 χ2 χ3 h2 h3 π]
  -- Now compare indProd3 χ3 χ1 χ2 π_rot with indProd3 χ1 χ2 χ3 π via (A3, A1) ↦ (A1, (A3 ∪ A1)ᶜ)!
  unfold indProd3
  refine Finset.sum_bij_ne_zero
    (fun p _ _ => (p.2.map e_rot.toEmbedding, ((p.1 ∪ p.2).map e_rot.toEmbedding)ᶜ))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro p1 _ hp1 p2 _ hp2 hEq
    have hP1 : p1.1.card = d3 ∧ p1.2.card = d1 ∧ Disjoint p1.1 p1.2 ∧
        (∀ x, x ∈ p1.1 ↔ π_rot x ∈ p1.1) ∧ (∀ x, x ∈ p1.2 ↔ π_rot x ∈ p1.2) := by
      by_contra hc; simp [hc] at hp1
    have hP2 : p2.1.card = d3 ∧ p2.2.card = d1 ∧ Disjoint p2.1 p2.2 ∧
        (∀ x, x ∈ p2.1 ↔ π_rot x ∈ p2.1) ∧ (∀ x, x ∈ p2.2 ↔ π_rot x ∈ p2.2) := by
      by_contra hc; simp [hc] at hp2
    have hpair := Prod.mk.inj hEq
    have h2eq : p1.2 = p2.2 := by
      ext x
      have := Finset.ext_iff.mp hpair.1 (e_rot x)
      simpa [Finset.mem_map] using this
    have hu : p1.1 ∪ p1.2 = p2.1 ∪ p2.2 := by
      have hc := compl_injective hpair.2
      ext x
      have := Finset.ext_iff.mp hc (e_rot x)
      simpa [Finset.mem_map] using this
    have h1eq : p1.1 = p2.1 := by
      have h1 := Finset.union_sdiff_cancel_right hP1.2.2.1
      have h2 := Finset.union_sdiff_cancel_right hP2.2.2.1
      rw [← h1, ← h2, hu, h2eq]
    exact Prod.ext h1eq h2eq
  · intro q _ hq
    have hQ : q.1.card = d1 ∧ q.2.card = d2 ∧ Disjoint q.1 q.2 ∧
        (∀ x, x ∈ q.1 ↔ π x ∈ q.1) ∧ (∀ x, x ∈ q.2 ↔ π x ∈ q.2) := by
      by_contra hc; simp [hc] at hq
    let A3 : Finset (Fin (d3 + (d1 + d2))) := (q.1 ∪ q.2)ᶜ.map e_rot.symm.toEmbedding
    let A1 : Finset (Fin (d3 + (d1 + d2))) := q.1.map e_rot.symm.toEmbedding
    have hA3_card : A3.card = d3 := by
      rw [Finset.card_map, Finset.card_compl, Fintype.card_fin,
        Finset.card_union_of_disjoint hQ.2.2.1, hQ.1, hQ.2.1]
      omega
    have hA1_card : A1.card = d1 := by rw [Finset.card_map, hQ.1]
    have hdisj : Disjoint A3 A1 := by
      rw [Finset.disjoint_left]
      intro x hx3 hx1
      have h1 := (Finset.mem_map_equiv (f := e_rot.symm)).mp hx1
      have h3 := (Finset.mem_map_equiv (f := e_rot.symm)).mp hx3
      exact (Finset.mem_compl.mp h3) (Finset.mem_union_left _ h1)
    have hA3_inv : ∀ x, x ∈ A3 ↔ π_rot x ∈ A3 := by
      intro x
      simp only [A3, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_compl, Finset.mem_union,
        π_rot, Equiv.permCongr_apply]
      simp [hQ.2.2.2.1 (e_rot x), hQ.2.2.2.2 (e_rot x)]
    have hA1_inv : ∀ x, x ∈ A1 ↔ π_rot x ∈ A1 := by
      intro x
      simp only [A1, Finset.mem_map_equiv, Equiv.symm_symm, π_rot, Equiv.permCongr_apply]
      exact hQ.2.2.2.1 (e_rot x)
    have hP : A3.card = d3 ∧ A1.card = d1 ∧ Disjoint A3 A1 ∧
        (∀ x, x ∈ A3 ↔ π_rot x ∈ A3) ∧ (∀ x, x ∈ A1 ↔ π_rot x ∈ A1) :=
      ⟨hA3_card, hA1_card, hdisj, hA3_inv, hA1_inv⟩
    refine ⟨(A3, A1), Finset.mem_univ _, ?_, ?_⟩
    · rw [dif_pos hP]
      rw [dif_pos hQ] at hq
      have hq3_card : (q.1 ∪ q.2)ᶜ.card = d3 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hQ.2.2.1,
          hQ.1, hQ.2.1]; omega
      have hq3_inv : ∀ x, x ∈ (q.1 ∪ q.2)ᶜ ↔ π x ∈ (q.1 ∪ q.2)ᶜ := fun x => by
        simp [Finset.mem_compl, hQ.2.2.2.1 x, hQ.2.2.2.2 x]
      have h3eq : χ3 (restrictPerm π_rot A3 hA3_card hA3_inv) =
          χ3 (restrictPerm π (q.1 ∪ q.2)ᶜ hq3_card hq3_inv) := by
        refine classFun_restrictPerm_of_equiv h3 hA3_card hq3_card hA3_inv hq3_inv
          { toFun := fun a => ⟨e_rot a.1, (Finset.mem_map_equiv (f := e_rot.symm)).mp a.2⟩
            invFun := fun b => ⟨e_rot.symm b.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun b => Subtype.ext (by simp) } ?_
        intro a; simp [π_rot, Equiv.permCongr_apply]
      have h1eq : χ1 (restrictPerm π_rot A1 hA1_card hA1_inv) =
          χ1 (restrictPerm π q.1 hQ.1 hQ.2.2.2.1) := by
        refine classFun_restrictPerm_of_equiv h1 hA1_card hQ.1 hA1_inv hQ.2.2.2.1
          { toFun := fun a => ⟨e_rot a.1, (Finset.mem_map_equiv (f := e_rot.symm)).mp a.2⟩
            invFun := fun b => ⟨e_rot.symm b.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun b => Subtype.ext (by simp) } ?_
        intro a; simp [π_rot, Equiv.permCongr_apply]
      have hA2_card : (A3 ∪ A1)ᶜ.card = d2 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
          hA3_card, hA1_card]; omega
      have hA2_inv : ∀ x, x ∈ (A3 ∪ A1)ᶜ ↔ π_rot x ∈ (A3 ∪ A1)ᶜ := fun x => by
        simp [Finset.mem_compl, hA3_inv x, hA1_inv x]
      have h2eq : χ2 (restrictPerm π_rot (A3 ∪ A1)ᶜ hA2_card hA2_inv) =
          χ2 (restrictPerm π q.2 hQ.2.1 hQ.2.2.2.2) := by
        refine classFun_restrictPerm_of_equiv h2 hA2_card hQ.2.1 hA2_inv hQ.2.2.2.2
          { toFun := fun a => ⟨e_rot a.1, by
              have ha := Finset.mem_compl.mp a.2
              have hnot1 : e_rot a.1 ∉ q.1 := fun hm =>
                ha (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e_rot a.1, hm, by simp⟩))
              have hnot3 : e_rot a.1 ∈ q.1 ∪ q.2 := by
                by_contra hnc
                exact ha (Finset.mem_union_left _
                  (Finset.mem_map.mpr ⟨e_rot a.1, Finset.mem_compl.mpr hnc, by simp⟩))
              rcases Finset.mem_union.mp hnot3 with h1m | h2m
              · exact absurd h1m hnot1
              · exact h2m⟩
            invFun := fun b => ⟨e_rot.symm b.1, by
              rw [Finset.mem_compl, Finset.mem_union]
              rintro (h3m | h1m)
              · exact (Finset.mem_compl.mp ((Finset.mem_map_equiv (f := e_rot.symm)).mp h3m))
                  (Finset.mem_union_right _ (by simp [b.2]))
              · exact Finset.disjoint_right.mp hQ.2.2.1 b.2
                  (by simpa using (Finset.mem_map_equiv (f := e_rot.symm)).mp h1m)⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun b => Subtype.ext (by simp) } ?_
        intro a; simp [π_rot, Equiv.permCongr_apply]
      rw [h3eq, h1eq, h2eq]
      have hmul : χ3 (restrictPerm π (q.1 ∪ q.2)ᶜ hq3_card hq3_inv) * χ1 (restrictPerm π q.1 hQ.1 hQ.2.2.2.1) *
          χ2 (restrictPerm π q.2 hQ.2.1 hQ.2.2.2.2) =
          χ1 (restrictPerm π q.1 hQ.1 hQ.2.2.2.1) * χ2 (restrictPerm π q.2 hQ.2.1 hQ.2.2.2.2) *
          χ3 (restrictPerm π (q.1 ∪ q.2)ᶜ hq3_card hq3_inv) := by
        rw [mul_assoc, mul_comm (χ3 _)]
      rw [hmul]
      exact hq
    · refine Prod.ext ?_ ?_
      · ext y; simp [A1, Finset.mem_map_equiv]
      · ext y
        simp only [Finset.mem_compl, Finset.mem_map_equiv, Finset.mem_union, A3, A1,
          Equiv.symm_symm, Equiv.apply_symm_apply]
        by_cases h1 : y ∈ q.1 <;> by_cases h2 : y ∈ q.2
        · exact absurd h1 (Finset.disjoint_right.mp hQ.2.2.1 h2)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
  · intro p _ hp
    have hP : p.1.card = d3 ∧ p.2.card = d1 ∧ Disjoint p.1 p.2 ∧
        (∀ x, x ∈ p.1 ↔ π_rot x ∈ p.1) ∧ (∀ x, x ∈ p.2 ↔ π_rot x ∈ p.2) := by
      by_contra hc; simp [hc] at hp
    let B1 := p.2.map e_rot.toEmbedding
    let B2 := ((p.1 ∪ p.2).map e_rot.toEmbedding)ᶜ
    have hB1_card : B1.card = d1 := by rw [Finset.card_map, hP.2.1]
    have hB2_card : B2.card = d2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_map,
        Finset.card_union_of_disjoint hP.2.2.1, hP.1, hP.2.1]
      omega
    have hdisj : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_compl.mp hy2)
        ((Finset.mem_map_equiv (f := e_rot)).mpr
          (Finset.mem_union_right _ ((Finset.mem_map_equiv (f := e_rot)).mp hy1)))
    have hB1_inv : ∀ y, y ∈ B1 ↔ π y ∈ B1 := by
      intro y
      simp only [B1, Finset.mem_map_equiv]
      simpa [π_rot, Equiv.permCongr_apply] using hP.2.2.2.2 (e_rot.symm y)
    have hB2_inv : ∀ y, y ∈ B2 ↔ π y ∈ B2 := by
      intro y
      simp only [B2, Finset.mem_compl, Finset.mem_map_equiv, Finset.mem_union]
      have h1 := hP.2.2.2.1 (e_rot.symm y)
      have h2 := hP.2.2.2.2 (e_rot.symm y)
      simpa [π_rot, Equiv.permCongr_apply] using not_iff_not.mpr (or_congr h1 h2)
    have hQ : B1.card = d1 ∧ B2.card = d2 ∧ Disjoint B1 B2 ∧
        (∀ y, y ∈ B1 ↔ π y ∈ B1) ∧ (∀ y, y ∈ B2 ↔ π y ∈ B2) :=
      ⟨hB1_card, hB2_card, hdisj, hB1_inv, hB2_inv⟩
    rw [dif_pos hP, dif_pos hQ]
    have hB3_card : (B1 ∪ B2)ᶜ.card = d3 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
        hB1_card, hB2_card]; omega
    have hB3_inv : ∀ y, y ∈ (B1 ∪ B2)ᶜ ↔ π y ∈ (B1 ∪ B2)ᶜ := fun y => by
      simp [Finset.mem_compl, hB1_inv y, hB2_inv y]
    have h3eq : χ3 (restrictPerm π_rot p.1 hP.1 hP.2.2.2.1) =
        χ3 (restrictPerm π (B1 ∪ B2)ᶜ hB3_card hB3_inv) := by
      refine classFun_restrictPerm_of_equiv h3 hP.1 hB3_card hP.2.2.2.1 hB3_inv
        { toFun := fun a => ⟨e_rot a.1, by
            rw [Finset.mem_compl, Finset.mem_union]
            rintro (h1m | h2m)
            · have ha2 : a.1 ∈ p.2 := by simpa [B1, Finset.mem_map_equiv] using h1m
              exact Finset.disjoint_left.mp hP.2.2.1 a.2 ha2
            · exact (Finset.mem_compl.mp h2m)
                (Finset.mem_map.mpr ⟨a.1, Finset.mem_union_left _ a.2, rfl⟩)⟩
          invFun := fun b => ⟨e_rot.symm b.1, by
            have hb := Finset.mem_compl.mp b.2
            have hn1 : e_rot.symm b.1 ∉ p.2 := fun hm =>
              hb (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e_rot.symm b.1, hm, by simp⟩))
            have h12 : e_rot.symm b.1 ∈ p.1 ∪ p.2 := by
              by_contra hnc
              exact hb (Finset.mem_union_right _ (Finset.mem_compl.mpr (fun hm =>
                hnc ((Finset.mem_map_equiv (f := e_rot)).mp hm))))
            rcases Finset.mem_union.mp h12 with h1m | h2m
            · exact h1m
            · exact absurd h2m hn1⟩
          left_inv := fun a => Subtype.ext (by simp)
          right_inv := fun b => Subtype.ext (by simp) } ?_
      intro a; simp [π_rot, Equiv.permCongr_apply]
    have h1eq : χ1 (restrictPerm π_rot p.2 hP.2.1 hP.2.2.2.2) =
        χ1 (restrictPerm π B1 hB1_card hB1_inv) := by
      refine classFun_restrictPerm_of_equiv h1 hP.2.1 hB1_card hP.2.2.2.2 hB1_inv
        { toFun := fun a => ⟨e_rot a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
          invFun := fun b => ⟨e_rot.symm b.1, (Finset.mem_map_equiv (f := e_rot)).mp b.2⟩
          left_inv := fun a => Subtype.ext (by simp)
          right_inv := fun b => Subtype.ext (by simp) } ?_
      intro a; simp [π_rot, Equiv.permCongr_apply]
    have hp3_card : (p.1 ∪ p.2)ᶜ.card = d2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hP.2.2.1,
        hP.1, hP.2.1]; omega
    have hp3_inv : ∀ x, x ∈ (p.1 ∪ p.2)ᶜ ↔ π_rot x ∈ (p.1 ∪ p.2)ᶜ := fun x => by
      simp [Finset.mem_compl, hP.2.2.2.1 x, hP.2.2.2.2 x]
    have h2eq : χ2 (restrictPerm π_rot (p.1 ∪ p.2)ᶜ hp3_card hp3_inv) =
        χ2 (restrictPerm π B2 hB2_card hB2_inv) := by
      refine classFun_restrictPerm_of_equiv h2 hp3_card hB2_card hp3_inv hB2_inv
        { toFun := fun a => ⟨e_rot a.1, by
            rw [Finset.mem_compl]
            intro hm
            exact (Finset.mem_compl.mp a.2)
              (by simpa using (Finset.mem_map_equiv (f := e_rot)).mp hm)⟩
          invFun := fun b => ⟨e_rot.symm b.1, by
            rw [Finset.mem_compl]
            intro hm
            exact (Finset.mem_compl.mp b.2) (Finset.mem_map.mpr ⟨e_rot.symm b.1, hm, by simp⟩)⟩
          left_inv := fun a => Subtype.ext (by simp)
          right_inv := fun b => Subtype.ext (by simp) } ?_
      intro a; simp [π_rot, Equiv.permCongr_apply]
    rw [h3eq, h1eq, h2eq, mul_assoc, mul_comm (χ3 _)]

private lemma indProd_trivZero_left {d : Nat} (χ : Equiv.Perm (Fin d) → Int)
    (hχ : IsClassFun χ) (π : Equiv.Perm (Fin d)) :
    indProd (trivChar 0) χ (Equiv.permCongr (finCongr (Nat.zero_add d)).symm π) = χ π := by
  let e : Fin (0 + d) ≃ Fin d := finCongr (Nat.zero_add d)
  let π' : Equiv.Perm (Fin (0 + d)) := Equiv.permCongr e.symm π
  unfold indProd
  rw [Finset.sum_eq_single (∅ : Finset (Fin (0 + d)))]
  · have h0 : (∅ : Finset (Fin (0 + d))).card = 0 ∧
        ∀ x, x ∈ (∅ : Finset (Fin (0 + d))) ↔ π' x ∈ (∅ : Finset (Fin (0 + d))) :=
      ⟨Finset.card_empty, fun _ => by simp⟩
    rw [dif_pos h0]
    have hcomp : (∅ : Finset (Fin (0 + d)))ᶜ = Finset.univ := Finset.compl_empty
    have hcard : (∅ : Finset (Fin (0 + d)))ᶜ.card = d := by rw [hcomp]; simp
    have hinv : ∀ x, x ∈ (∅ : Finset (Fin (0 + d)))ᶜ ↔ π' x ∈ (∅ : Finset (Fin (0 + d)))ᶜ :=
      fun _ => by simp [hcomp]
    have h1 : χ (restrictPerm π' (∅ : Finset (Fin (0 + d)))ᶜ hcard hinv) =
        χ (restrictPerm π Finset.univ (by simp) (fun _ => by simp)) := by
      refine classFun_restrictPerm_of_equiv hχ hcard (by simp) hinv (fun _ => by simp)
        { toFun := fun a => ⟨e a.1, Finset.mem_univ _⟩
          invFun := fun b => ⟨e.symm b.1, by simp [hcomp]⟩
          left_inv := fun a => Subtype.ext (by simp)
          right_inv := fun b => Subtype.ext (by simp) } ?_
      intro a
      simp [π', Equiv.permCongr_apply]
    change 1 * χ (restrictPerm π' (∅ : Finset (Fin (0 + d)))ᶜ hcard hinv) = χ π
    rw [one_mul, h1, restrictPerm_eq_permCongr_univ π _ _ hχ]
  · intro A _ hne
    have hnc : A.card ≠ 0 := fun hc => hne (Finset.card_eq_zero.mp hc)
    simp [hnc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma indProd_congr_left {d1 d1' d2 : Nat} (h : d1 = d1')
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ1' : Equiv.Perm (Fin d1') → Int)
    (χ2 : Equiv.Perm (Fin d2) → Int)
    (heq : ∀ π, χ1 (Equiv.permCongr (finCongr h).symm π) = χ1' π)
    (π : Equiv.Perm (Fin (d1' + d2))) :
    indProd χ1 χ2 (Equiv.permCongr (finCongr (congrArg (· + d2) h)).symm π) =
      indProd χ1' χ2 π := by
  subst h
  have heq' : χ1 = χ1' := funext (fun τ => by
    have hτ := heq τ
    rwa [permCongr_finCongr_symm_refl] at hτ)
  subst heq'
  rw [permCongr_finCongr_symm_refl]

private lemma indProd_congr_right {d1 d2 d2' : Nat} (h : d2 = d2')
    (χ1 : Equiv.Perm (Fin d1) → Int)
    (χ2 : Equiv.Perm (Fin d2) → Int) (χ2' : Equiv.Perm (Fin d2') → Int)
    (heq : ∀ π, χ2 (Equiv.permCongr (finCongr h).symm π) = χ2' π)
    (π : Equiv.Perm (Fin (d1 + d2'))) :
    indProd χ1 χ2 (Equiv.permCongr (finCongr (congrArg (d1 + ·) h)).symm π) =
      indProd χ1 χ2' π := by
  subst h
  have heq' : χ2 = χ2' := funext (fun τ => by
    have hτ := heq τ
    rwa [permCongr_finCongr_symm_refl] at hτ)
  subst heq'
  rw [permCongr_finCongr_symm_refl]

private lemma indProd_sum_left {ι : Type*} (s : Finset ι) {d1 d2 : Nat}
    (f : ι → Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (π : Equiv.Perm (Fin (d1 + d2))) :
    indProd (fun τ => ∑ i ∈ s, f i τ) χ2 π = ∑ i ∈ s, indProd (f i) χ2 π := by
  unfold indProd
  rw [finset_sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : A.card = d1 ∧ ∀ x, x ∈ A ↔ π x ∈ A
  · rw [dif_pos hA, finset_sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dif_pos hA]
  · simp [hA]

private lemma indProd_sum_right {ι : Type*} (s : Finset ι) {d1 d2 : Nat}
    (χ1 : Equiv.Perm (Fin d1) → Int) (g : ι → Equiv.Perm (Fin d2) → Int)
    (π : Equiv.Perm (Fin (d1 + d2))) :
    indProd χ1 (fun τ => ∑ i ∈ s, g i τ) π = ∑ i ∈ s, indProd χ1 (g i) π := by
  unfold indProd
  rw [finset_sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : A.card = d1 ∧ ∀ x, x ∈ A ↔ π x ∈ A
  · rw [dif_pos hA, finset_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dif_pos hA]
  · simp [hA]

private lemma indProd_smul_left {d1 d2 : Nat} (c : Int)
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (π : Equiv.Perm (Fin (d1 + d2))) :
    indProd (fun τ => c * χ1 τ) χ2 π = c * indProd χ1 χ2 π := by
  unfold indProd
  rw [finset_mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : A.card = d1 ∧ ∀ x, x ∈ A ↔ π x ∈ A
  · rw [dif_pos hA, dif_pos hA, mul_assoc]
  · simp [hA]

private lemma indProd_smul_right {d1 d2 : Nat} (c : Int)
    (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int)
    (π : Equiv.Perm (Fin (d1 + d2))) :
    indProd χ1 (fun τ => c * χ2 τ) π = c * indProd χ1 χ2 π := by
  unfold indProd
  rw [finset_mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : A.card = d1 ∧ ∀ x, x ∈ A ↔ π x ∈ A
  · rw [dif_pos hA, dif_pos hA, mul_left_comm]
  · simp [hA]

private lemma isClassFun_youngChar (α : List Nat) : IsClassFun (youngChar α) := by
  induction α with
  | nil => exact isClassFun_trivChar 0
  | cons a α ih => exact isClassFun_indProd _ _ (isClassFun_trivChar a) ih

private lemma youngChar_append (α β : List Nat) (π : Equiv.Perm (Fin (α ++ β).sum)) :
    indProd (youngChar α) (youngChar β) (Equiv.permCongr (finCongr List.sum_append) π) =
      youngChar (α ++ β) π := by
  induction α with
  | nil =>
    have h1 := indProd_trivZero_left (youngChar β) (isClassFun_youngChar β) π
    have heq : Equiv.permCongr (finCongr (List.sum_append (l₁ := []) (l₂ := β))) π =
        Equiv.permCongr (finCongr (Nat.zero_add β.sum)).symm π := by
      refine Equiv.Perm.ext fun i => Fin.ext (by rfl)
    rw [heq]
    exact h1
  | cons a α ih =>
    have h1 := indProd_assoc (trivChar a) (youngChar α) (youngChar β)
      (isClassFun_trivChar a) (isClassFun_youngChar α) (isClassFun_youngChar β)
      (Equiv.permCongr (finCongr (congrArg (a + ·) List.sum_append)) π)
    have h2 : Equiv.permCongr (finCongr (Nat.add_assoc a α.sum β.sum)).symm
        (Equiv.permCongr (finCongr (congrArg (a + ·) List.sum_append)) π) =
        Equiv.permCongr (finCongr (List.sum_append (l₁ := a :: α) (l₂ := β))) π := by
      refine Equiv.Perm.ext fun i => Fin.ext (by rfl)
    change indProd (indProd (trivChar a) (youngChar α)) (youngChar β) _ =
      indProd (trivChar a) (youngChar (α ++ β)) π
    rw [← h2, h1]
    have h3 := indProd_congr_right List.sum_append.symm (trivChar a)
      (indProd (youngChar α) (youngChar β)) (youngChar (α ++ β))
      (fun τ => by
        have hτ := ih τ
        have hcast : Equiv.permCongr (finCongr List.sum_append.symm).symm τ =
            Equiv.permCongr (finCongr List.sum_append) τ := by
          refine Equiv.Perm.ext fun i => ?_
          simp [Equiv.permCongr_apply]
        rw [hcast]
        exact hτ)
      π
    have hcast2 : Equiv.permCongr (finCongr (congrArg (a + ·) List.sum_append)) π =
        Equiv.permCongr (finCongr (congrArg (a + ·) List.sum_append.symm)).symm π := by
      refine Equiv.Perm.ext fun i => Fin.ext (by simp)
    rw [hcast2]
    exact h3

private lemma insertSorted_sum (a : Nat) (l : List Nat) :
    (insertSorted a l).sum = a + l.sum := by
  induction l with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    unfold insertSorted
    split_ifs
    · simp
    · simp [ih]; omega

private lemma normPart_sum (l : List Nat) : (normPart l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    unfold normPart
    split_ifs with h0
    · subst h0; simpa using ih
    · rw [insertSorted_sum, ih]; simp

private lemma youngChar_congr_list {l1 l2 : List Nat} (hl : l1 = l2)
    (π : Equiv.Perm (Fin l1.sum)) :
    youngChar l1 π = youngChar l2 (Equiv.permCongr (finCongr (congrArg List.sum hl)) π) := by
  subst hl
  rw [permCongr_finCongr_refl]

private lemma youngChar_insertSorted (a : Nat) (l : List Nat)
    (π : Equiv.Perm (Fin (insertSorted a l).sum)) :
    youngChar (insertSorted a l) π =
      youngChar (a :: l) (Equiv.permCongr (finCongr (insertSorted_sum a l)) π) := by
  induction l with
  | nil =>
    change youngChar [a] π = youngChar [a] (Equiv.permCongr (finCongr (insertSorted_sum a [])) π)
    congr 1
  | cons b bs ih =>
    by_cases hle : a ≤ b
    · have hins : insertSorted a (b :: bs) = a :: b :: bs := by simp [insertSorted, hle]
      rw [youngChar_congr_list hins π]
      congr 1
    · have hins : insertSorted a (b :: bs) = b :: insertSorted a bs := by simp [insertSorted, hle]
      rw [youngChar_congr_list hins π]
      have hswap : ∀ τ : Equiv.Perm (Fin (b + (a + bs.sum))),
          indProd (trivChar b) (indProd (trivChar a) (youngChar bs)) τ =
            indProd (trivChar a) (indProd (trivChar b) (youngChar bs))
              (Equiv.permCongr (finCongr (by omega : b + (a + bs.sum) = a + (b + bs.sum))) τ) := by
        intro τ
        have ha1 := (indProd_assoc (trivChar b) (trivChar a) (youngChar bs)
          (isClassFun_trivChar b) (isClassFun_trivChar a) (isClassFun_youngChar bs) τ).symm
        have ha2 := (indProd_assoc (trivChar a) (trivChar b) (youngChar bs)
          (isClassFun_trivChar a) (isClassFun_trivChar b) (isClassFun_youngChar bs)
          (Equiv.permCongr (finCongr (by omega : b + (a + bs.sum) = a + (b + bs.sum))) τ)).symm
        rw [ha1, ha2]
        have hc := indProd_congr_left (Nat.add_comm b a)
          (indProd (trivChar b) (trivChar a)) (indProd (trivChar a) (trivChar b))
          (youngChar bs)
          (fun σ => indProd_comm (trivChar b) (trivChar a)
            (isClassFun_trivChar b) (isClassFun_trivChar a) σ)
          (Equiv.permCongr (finCongr (Nat.add_assoc a b bs.sum)).symm
            (Equiv.permCongr (finCongr (by omega : b + (a + bs.sum) = a + (b + bs.sum))) τ))
        have hcast : Equiv.permCongr (finCongr (Nat.add_assoc b a bs.sum)).symm τ =
            Equiv.permCongr (finCongr (congrArg (· + bs.sum) (Nat.add_comm b a))).symm
              (Equiv.permCongr (finCongr (Nat.add_assoc a b bs.sum)).symm
                (Equiv.permCongr (finCongr (by omega : b + (a + bs.sum) = a + (b + bs.sum))) τ)) := by
          refine Equiv.Perm.ext fun i => Fin.ext (by simp)
        rw [hcast]
        exact hc
      have hstep : youngChar (b :: insertSorted a bs)
          (Equiv.permCongr (finCongr (congrArg List.sum hins)) π) =
          indProd (trivChar b) (youngChar (a :: bs))
            (Equiv.permCongr (finCongr (by rw [insertSorted_sum]; simp [List.sum_cons]; omega)) π) := by
        have hr := indProd_congr_right (insertSorted_sum a bs).symm (trivChar b)
          (youngChar (a :: bs)) (youngChar (insertSorted a bs))
          (fun τ => by
            have hτ := (ih τ).symm
            have hcast : Equiv.permCongr (finCongr (insertSorted_sum a bs).symm).symm τ =
                Equiv.permCongr (finCongr (insertSorted_sum a bs)) τ := by
              refine Equiv.Perm.ext fun i => Fin.ext (by simp)
            rw [hcast]; exact hτ)
          (Equiv.permCongr (finCongr (congrArg List.sum hins)) π)
        change indProd (trivChar b) (youngChar (insertSorted a bs)) _ =
          indProd (trivChar b) (youngChar (a :: bs)) _
        rw [← hr]
        congr 1
      rw [hstep]
      change indProd (trivChar b) (indProd (trivChar a) (youngChar bs)) _ =
        indProd (trivChar a) (indProd (trivChar b) (youngChar bs)) _
      exact (hswap _).trans (by congr 1)

private lemma youngChar_normPart (l : List Nat) (π : Equiv.Perm (Fin (normPart l).sum)) :
    youngChar (normPart l) π =
      youngChar l (Equiv.permCongr (finCongr (normPart_sum l)) π) := by
  induction l with
  | nil =>
    change youngChar [] π = youngChar [] (Equiv.permCongr (finCongr (normPart_sum [])) π)
    congr 1
  | cons a as ih =>
    by_cases h0 : a = 0
    · subst h0
      have hnp : normPart (0 :: as) = normPart as := by simp [normPart]
      rw [youngChar_congr_list hnp π, ih]
      have h2 := (indProd_trivZero_left (youngChar as) (isClassFun_youngChar as)
        (Equiv.permCongr (finCongr (normPart_sum as))
          (Equiv.permCongr (finCongr (congrArg List.sum hnp)) π))).symm
      rw [h2]
      change youngChar (0 :: as) _ = youngChar (0 :: as) _
      congr 1
    · have hnp : normPart (a :: as) = insertSorted a (normPart as) := by simp [normPart, h0]
      rw [youngChar_congr_list hnp π, youngChar_insertSorted a (normPart as)]
      have hr := indProd_congr_right (normPart_sum as) (trivChar a)
        (youngChar (normPart as)) (youngChar as)
        (fun τ => by
          have hτ := ih (Equiv.permCongr (finCongr (normPart_sum as)).symm τ)
          have hid : Equiv.permCongr (finCongr (normPart_sum as))
              (Equiv.permCongr (finCongr (normPart_sum as)).symm τ) = τ := by
            refine Equiv.Perm.ext fun i => Fin.ext (by simp)
          rwa [hid] at hτ)
        (Equiv.permCongr (finCongr (normPart_sum (a :: as))) π)
      change indProd (trivChar a) (youngChar (normPart as)) _ =
        indProd (trivChar a) (youngChar as) _
      rw [← hr]
      congr 1

/-! ### Part 2: Partitions and evaluation homomorphism Phi_d -/

private lemma mem_partsLe_sum : ∀ m d p, p ∈ partsLe m d → p.sum = d := by
  intro m d
  induction hN : m + d using Nat.strong_induction_on generalizing m d with
  | h N ih =>
    cases d with
    | zero =>
      intro p hp
      simp [partsLe] at hp
      subst hp; rfl
    | succ d' =>
      cases m with
      | zero =>
        intro p hp
        simp [partsLe] at hp
      | succ m' =>
        intro p hp
        unfold partsLe at hp
        rw [List.mem_append] at hp
        rcases hp with h1 | h2
        · exact ih (m' + (d' + 1)) (by omega) m' (d' + 1) rfl p h1
        · split_ifs at h2 with hle
          · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩
            have hqsum := ih ((m' + 1) + (d' + 1 - (m' + 1))) (by omega)
              (m' + 1) (d' + 1 - (m' + 1)) rfl q hq
            rw [insertSorted_sum, hqsum]
            omega
          · simp at h2

private lemma mem_partsOf_sum {d : Nat} {p : List Nat} (hp : p ∈ partsOf d) : p.sum = d :=
  mem_partsLe_sum d d p (List.mem_toFinset.mp hp)

private lemma insertSorted_mem (a x : Nat) (l : List Nat) :
    x ∈ insertSorted a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    unfold insertSorted
    split_ifs
    · simp
    · simp [ih, or_left_comm]

private lemma normPart_mem (x : Nat) (l : List Nat) :
    x ∈ normPart l ↔ x ≠ 0 ∧ x ∈ l := by
  induction l with
  | nil => simp [normPart]
  | cons a as ih =>
    unfold normPart
    split_ifs with h0
    · subst h0
      simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨hx, hm⟩; exact ⟨hx, Or.inr hm⟩
      · rintro ⟨hx, rfl | hm⟩
        · exact absurd rfl hx
        · exact ⟨hx, hm⟩
    · simp only [insertSorted_mem, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨hx, hm⟩)
        · exact ⟨h0, Or.inl rfl⟩
        · exact ⟨hx, Or.inr hm⟩
      · rintro ⟨hx, rfl | hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hm⟩

private lemma insertSorted_comm (a b : Nat) (l : List Nat) :
    insertSorted a (insertSorted b l) = insertSorted b (insertSorted a l) := by
  induction l with
  | nil =>
    by_cases h1 : a ≤ b
    · by_cases h2 : b ≤ a
      · have : a = b := Nat.le_antisymm h1 h2
        subst this; rfl
      · simp [insertSorted, h1, h2]
    · have h2 : b ≤ a := by omega
      simp [insertSorted, h1, h2]
  | cons c cs ih =>
    by_cases hbc : b ≤ c
    · by_cases hac : a ≤ c
      · by_cases hab : a ≤ b
        · by_cases hba : b ≤ a
          · have : a = b := Nat.le_antisymm hab hba; subst this; rfl
          · simp [insertSorted, hbc, hac, hab, hba]
        · have hba : b ≤ a := by omega
          simp [insertSorted, hbc, hac, hab, hba]
      · have hab : ¬ a ≤ b := by omega
        simp [insertSorted, hbc, hac, hab]
    · by_cases hac : a ≤ c
      · have hba : ¬ b ≤ a := by omega
        simp [insertSorted, hbc, hac, hba]
      · simp [insertSorted, hbc, hac, ih]

private lemma insertSorted_length (a : Nat) (l : List Nat) :
    (insertSorted a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold insertSorted
    split_ifs <;> simp [ih]

private lemma normPart_length_le (l : List Nat) : (normPart l).length ≤ l.length := by
  induction l with
  | nil => simp [normPart]
  | cons a as ih =>
    unfold normPart
    split_ifs
    · simp; omega
    · rw [insertSorted_length]; simp; omega

private lemma normPart_cons_tail {u : Nat} {v : List Nat}
    (huv : normPart (u :: v) = u :: v) (hu : u ≠ 0) : normPart v = v := by
  unfold normPart at huv
  rw [if_neg hu] at huv
  cases hnv : normPart v with
  | nil =>
    rw [hnv] at huv
    simp [insertSorted] at huv
    subst huv; rfl
  | cons w ws =>
    rw [hnv] at huv
    unfold insertSorted at huv
    split_ifs at huv with huw
    · injection huv with _ htl
    · injection huv with heq _
      have : u ≤ w := by omega
      exact absurd this huw

private lemma normPart_head_le_all {l : List Nat} (hnp : normPart l = l) :
    ∀ a b, l = a :: b → ∀ u ∈ b, a ≤ u := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons p ps ihp =>
    intro a b heq u hu
    cases heq
    have hp0 : p ≠ 0 := by
      intro hz; subst hz
      have h1 : (normPart (0 :: ps)).length = (0 :: ps).length := by rw [hnp]
      have h2 := normPart_length_le ps
      simp [normPart] at h1; omega
    have hps : normPart ps = ps := normPart_cons_tail hnp hp0
    cases ps with
    | nil => simp at hu
    | cons q qs =>
      have hpi : insertSorted p (q :: qs) = p :: q :: qs := by
        unfold normPart at hnp
        rw [if_neg hp0, hps] at hnp
        exact hnp
      have hpq : p ≤ q := by
        unfold insertSorted at hpi
        split_ifs at hpi with h1
        · exact h1
        · injection hpi with h2 _; omega
      rw [List.mem_cons] at hu
      rcases hu with rfl | hqs
      · exact hpq
      · exact le_trans hpq (ihp hps q qs rfl u hqs)

private lemma normPart_insertSorted_of_fixed {x : Nat} {xs : List Nat}
    (hx : x ≠ 0) (hxs : normPart xs = xs) :
    normPart (insertSorted x xs) = insertSorted x xs := by
  induction xs with
  | nil => simp [insertSorted, normPart, hx]
  | cons y ys ihy =>
    have hy0 : y ≠ 0 := by
      intro hyz; subst hyz
      have hlen : (normPart (0 :: ys)).length = (0 :: ys).length := by rw [hxs]
      have hle := normPart_length_le ys
      simp [normPart] at hlen
      omega
    have hys : normPart ys = ys := normPart_cons_tail hxs hy0
    unfold insertSorted
    split_ifs with hxy
    · unfold normPart
      rw [if_neg hx, hxs]
      unfold insertSorted
      rw [if_pos hxy]
    · unfold normPart
      rw [if_neg hy0, ihy hys]
      cases hiy : insertSorted x ys with
      | nil =>
        have := insertSorted_length x ys
        rw [hiy] at this; simp at this
      | cons z zs =>
        have hzmem : z ∈ insertSorted x ys := by rw [hiy]; simp
        have hyz : y ≤ z := by
          rw [insertSorted_mem] at hzmem
          rcases hzmem with rfl | hys_mem
          · omega
          · exact normPart_head_le_all hxs y ys rfl z hys_mem
        unfold insertSorted
        rw [if_pos hyz]

private lemma normPart_idem (l : List Nat) : normPart (normPart l) = normPart l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · simp only [normPart, if_pos ha]
      exact ih
    · simp only [normPart, if_neg ha]
      exact normPart_insertSorted_of_fixed ha ih

private lemma normPart_eq_insertSorted_erase (a : Nat) (l : List Nat)
    (hm : a ∈ normPart l) :
    ∃ q : List Nat, normPart q = q ∧ (∀ x ∈ q, x ∈ normPart l) ∧
      insertSorted a q = normPart l := by
  induction l with
  | nil => simp [normPart] at hm
  | cons b bs ih =>
    by_cases hb : b = 0
    · simp only [normPart, if_pos hb] at hm ⊢
      exact ih hm
    · simp only [normPart, if_neg hb] at hm ⊢
      rw [insertSorted_mem] at hm
      rcases hm with rfl | hmem
      · refine ⟨normPart bs, normPart_idem bs, ?_, rfl⟩
        intro x hx
        exact (insertSorted_mem a x (normPart bs)).mpr (Or.inr hx)
      · obtain ⟨q, hqnorm, hqsub, hqins⟩ := ih hmem
        refine ⟨insertSorted b q, normPart_insertSorted_of_fixed hb hqnorm, ?_, ?_⟩
        · intro x hx
          rw [insertSorted_mem] at hx ⊢
          rcases hx with rfl | hxq
          · exact Or.inl rfl
          · exact Or.inr (hqsub x hxq)
        · rw [insertSorted_comm, hqins]

private lemma normPart_mem_partsLe :
    ∀ m d p, p.sum = d → (∀ x ∈ p, x ≤ m) → normPart p ∈ partsLe m d := by
  intro m d
  induction hN : m + d using Nat.strong_induction_on generalizing m d with
  | h N ih =>
    intro p hsum hle
    cases d with
    | zero =>
      have hnp : normPart p = [] := by
        cases h : normPart p with
        | nil => rfl
        | cons a as =>
          have h1 : a ∈ normPart p := by rw [h]; simp
          have ha0 := ((normPart_mem a p).mp h1).1
          have h2 := normPart_sum p
          rw [h, hsum] at h2
          simp at h2
          omega
      rw [hnp]; simp [partsLe]
    | succ d' =>
      cases m with
      | zero =>
        exfalso
        have hzero : p.sum = 0 := by
          clear hsum ih hN
          induction p with
          | nil => rfl
          | cons a as iha =>
            have ha : a = 0 := Nat.le_zero.mp (hle a (by simp))
            simp [ha, iha (fun x hx => hle x (by simp [hx]))]
        omega
      | succ m' =>
        unfold partsLe
        rw [List.mem_append]
        by_cases hmem : m' + 1 ∈ normPart p
        · right
          obtain ⟨q, hqnorm, hqsub, hqins⟩ := normPart_eq_insertSorted_erase (m' + 1) p hmem
          have hqsum : m' + 1 + q.sum = d' + 1 := by
            rw [← insertSorted_sum, hqins, normPart_sum, hsum]
          have hle_d : m' + 1 ≤ d' + 1 := by omega
          rw [if_pos hle_d]
          refine List.mem_map.mpr ⟨q, ?_, hqins⟩
          have hqle : ∀ x ∈ q, x ≤ m' + 1 := by
            intro x hx
            exact hle x ((normPart_mem x p).mp (hqsub x hx)).2
          have hrec := ih ((m' + 1) + (d' + 1 - (m' + 1))) (by omega)
            (m' + 1) (d' + 1 - (m' + 1)) rfl q (by omega) hqle
          rwa [hqnorm] at hrec
        · left
          have hle' : ∀ x ∈ normPart p, x ≤ m' := by
            intro x hx
            have hxm : x ≤ m' + 1 := hle x ((normPart_mem x p).mp hx).2
            have hne : x ≠ m' + 1 := fun heq => hmem (heq ▸ hx)
            omega
          have hrec := ih (m' + (d' + 1)) (by omega) m' (d' + 1) rfl (normPart p)
            ((normPart_sum p).trans hsum) hle'
          rwa [normPart_idem] at hrec

private lemma normPart_mem_partsOf (α : List Nat) : normPart α ∈ partsOf α.sum := by
  unfold partsOf
  rw [List.mem_toFinset]
  refine normPart_mem_partsLe α.sum α.sum α rfl ?_
  intro x hx
  exact list_le_sum_of_mem hx

private lemma evalChar_symMul (d1 d2 : Nat) (f g : List Nat → Int)
    (π : Equiv.Perm (Fin (d1 + d2))) :
    evalChar (d1 + d2) (symMul d1 d2 f g) π =
      indProd (evalChar d1 f) (evalChar d2 g) π := by
  unfold evalChar symMul
  have hL0 :
      (∑ p ∈ partsOf (d1 + d2),
        if hp : p.sum = d1 + d2 then
          (∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
            if normPart (p1 ++ p2) = p then f p1 * g p2 else 0) *
            youngChar p (Equiv.permCongr (finCongr hp).symm π)
        else 0) =
      ∑ p ∈ partsOf (d1 + d2),
        if hp : p.sum = d1 + d2 then
          ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
            (if normPart (p1 ++ p2) = p then f p1 * g p2 else 0) *
              youngChar p (Equiv.permCongr (finCongr hp).symm π)
        else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.sum = d1 + d2
    · rw [dif_pos hp, dif_pos hp, finset_sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [finset_sum_mul]
    · rw [dif_neg hp, dif_neg hp]
  have hL1 :
      (∑ p ∈ partsOf (d1 + d2),
        if hp : p.sum = d1 + d2 then
          ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
            (if normPart (p1 ++ p2) = p then f p1 * g p2 else 0) *
              youngChar p (Equiv.permCongr (finCongr hp).symm π)
        else 0) =
      ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2, ∑ p ∈ partsOf (d1 + d2),
        if hp : p.sum = d1 + d2 then
          (if normPart (p1 ++ p2) = p then f p1 * g p2 else 0) *
            youngChar p (Equiv.permCongr (finCongr hp).symm π)
        else 0 := by
    have ha :
        (∑ p ∈ partsOf (d1 + d2),
          if hp : p.sum = d1 + d2 then
            ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
              (if normPart (p1 ++ p2) = p then f p1 * g p2 else 0) *
                youngChar p (Equiv.permCongr (finCongr hp).symm π)
          else 0) =
        ∑ p ∈ partsOf (d1 + d2), ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
          if hp : p.sum = d1 + d2 then
            (if normPart (p1 ++ p2) = p then f p1 * g p2 else 0) *
              youngChar p (Equiv.permCongr (finCongr hp).symm π)
          else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.sum = d1 + d2
      · rw [dif_pos hp]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [dif_pos hp]
      · rw [dif_neg hp]
        symm
        refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ => by rw [dif_neg hp]
    rw [ha, finset_sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [finset_sum_comm]
  have hL2 :
      (∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2, ∑ p ∈ partsOf (d1 + d2),
        if hp : p.sum = d1 + d2 then
          (if normPart (p1 ++ p2) = p then f p1 * g p2 else 0) *
            youngChar p (Equiv.permCongr (finCongr hp).symm π)
        else 0) =
      ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
        if hp1 : p1.sum = d1 then
          if hp2 : p2.sum = d2 then
            (f p1 * g p2) *
              indProd (youngChar p1) (youngChar p2)
                (Equiv.permCongr (finCongr (by rw [hp1, hp2])).symm π)
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun p1 hp1m => ?_
    have hp1 : p1.sum = d1 := mem_partsOf_sum hp1m
    refine Finset.sum_congr rfl fun p2 hp2m => ?_
    have hp2 : p2.sum = d2 := mem_partsOf_sum hp2m
    rw [dif_pos hp1, dif_pos hp2]
    have hmem : normPart (p1 ++ p2) ∈ partsOf (d1 + d2) := by
      have h := normPart_mem_partsOf (p1 ++ p2)
      rwa [List.sum_append, hp1, hp2] at h
    rw [Finset.sum_eq_single (normPart (p1 ++ p2))]
    · have hsum : (normPart (p1 ++ p2)).sum = d1 + d2 := by
        rw [normPart_sum, List.sum_append, hp1, hp2]
      rw [dif_pos hsum, if_pos rfl]
      congr 1
      rw [youngChar_normPart (p1 ++ p2)]
      have happ := (youngChar_append p1 p2
        (Equiv.permCongr (finCongr (normPart_sum (p1 ++ p2)))
          (Equiv.permCongr (finCongr hsum).symm π))).symm
      rw [happ]
      congr 1
    · intro p _ hne
      by_cases hp : p.sum = d1 + d2
      · rw [dif_pos hp, if_neg (Ne.symm hne), zero_mul]
      · rw [dif_neg hp]
    · intro h; exact absurd hmem h
  have hRHS :
      indProd
        (fun τ => ∑ p1 ∈ partsOf d1,
          if hp1 : p1.sum = d1 then f p1 * youngChar p1 (Equiv.permCongr (finCongr hp1).symm τ) else 0)
        (fun τ => ∑ p2 ∈ partsOf d2,
          if hp2 : p2.sum = d2 then g p2 * youngChar p2 (Equiv.permCongr (finCongr hp2).symm τ) else 0)
        π =
      ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
        if hp1 : p1.sum = d1 then
          if hp2 : p2.sum = d2 then
            (f p1 * g p2) *
              indProd (youngChar p1) (youngChar p2)
                (Equiv.permCongr (finCongr (by rw [hp1, hp2])).symm π)
          else 0
        else 0 := by
    rw [indProd_sum_left]
    refine Finset.sum_congr rfl fun p1 hp1m => ?_
    have hp1 : p1.sum = d1 := mem_partsOf_sum hp1m
    simp_rw [dif_pos hp1]
    rw [indProd_sum_right]
    refine Finset.sum_congr rfl fun p2 hp2m => ?_
    have hp2 : p2.sum = d2 := mem_partsOf_sum hp2m
    simp_rw [dif_pos hp2]
    rw [indProd_smul_left, indProd_smul_right, ← mul_assoc]
    congr 1
    have hcl := indProd_congr_left hp1 (youngChar p1)
      (fun τ => youngChar p1 (Equiv.permCongr (finCongr hp1).symm τ))
      (fun τ => youngChar p2 (Equiv.permCongr (finCongr hp2).symm τ))
      (fun _ => rfl) π
    have hcr := indProd_congr_right hp2 (youngChar p1) (youngChar p2)
      (fun τ => youngChar p2 (Equiv.permCongr (finCongr hp2).symm τ))
      (fun _ => rfl) (Equiv.permCongr (finCongr (congrArg (· + d2) hp1)).symm π)
    rw [← hcl, ← hcr]
    congr 1
  exact (hL0.trans (hL1.trans hL2)).trans hRHS.symm

/-! ### Part 3: Jacobi-Trudi compatibility and Fulton-Harris (4.41) -/

private lemma sum_ofFn_jt (lam : List Nat) (σ : Equiv.Perm (Fin lam.length))
    (h : ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)) :
    (List.ofFn (fun i : Fin lam.length =>
      ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)).sum = lam.sum := by
  have hint :
      ((List.ofFn (fun i : Fin lam.length =>
        ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)).sum : Int) = (lam.sum : Int) := by
    rw [list_sum_ofFn_int]
    have hterm : ∀ i : Fin lam.length,
        ((((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat : Nat) : Int) =
          (lam.get i : Int) + (σ i : Int) - (i : Int) := by
      intro i
      have hi := h i
      exact Int.toNat_of_nonneg (by omega)
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hperm : (∑ i : Fin lam.length, (σ i : Int)) = ∑ i : Fin lam.length, (i : Int) :=
      Equiv.sum_comp σ (fun i : Fin lam.length => (i : Int))
    rw [hperm, add_sub_cancel_right]
    have hlam := (list_sum_ofFn_int (fun i : Fin lam.length => lam.get i)).symm
    rwa [List.ofFn_get] at hlam
  exact_mod_cast hint

private lemma evalChar_schur (lam : List Nat) (π : Equiv.Perm (Fin lam.sum)) :
    evalChar lam.sum (schur lam) π = jtChar lam π := by
  unfold evalChar schur jtChar
  have h0 :
      (∑ p ∈ partsOf lam.sum,
        if hp : p.sum = lam.sum then
          (∑ σ : Equiv.Perm (Fin lam.length),
            if ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int) then
              if normPart (List.ofFn (fun i : Fin lam.length =>
                  ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
                (Equiv.Perm.sign σ : Int)
              else 0
            else 0) * youngChar p (Equiv.permCongr (finCongr hp).symm π)
        else 0) =
      ∑ σ : Equiv.Perm (Fin lam.length), ∑ p ∈ partsOf lam.sum,
        if hp : p.sum = lam.sum then
          (if ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int) then
            if normPart (List.ofFn (fun i : Fin lam.length =>
                ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
              (Equiv.Perm.sign σ : Int)
            else 0
          else 0) * youngChar p (Equiv.permCongr (finCongr hp).symm π)
        else 0 := by
    have ha :
        (∑ p ∈ partsOf lam.sum,
          if hp : p.sum = lam.sum then
            (∑ σ : Equiv.Perm (Fin lam.length),
              if ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int) then
                if normPart (List.ofFn (fun i : Fin lam.length =>
                    ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
                  (Equiv.Perm.sign σ : Int)
                else 0
              else 0) * youngChar p (Equiv.permCongr (finCongr hp).symm π)
          else 0) =
        ∑ p ∈ partsOf lam.sum, ∑ σ : Equiv.Perm (Fin lam.length),
          if hp : p.sum = lam.sum then
            (if ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int) then
              if normPart (List.ofFn (fun i : Fin lam.length =>
                  ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
                (Equiv.Perm.sign σ : Int)
              else 0
            else 0) * youngChar p (Equiv.permCongr (finCongr hp).symm π)
          else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.sum = lam.sum
      · rw [dif_pos hp, finset_sum_mul]
        refine Finset.sum_congr rfl fun σ _ => by rw [dif_pos hp]
      · rw [dif_neg hp]
        symm
        exact Finset.sum_eq_zero fun σ _ => by rw [dif_neg hp]
    rw [ha, finset_sum_comm]
  rw [h0]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hvalid : ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)
  · simp_rw [if_pos hvalid]
    let α := List.ofFn (fun i : Fin lam.length =>
      ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)
    have hsum : α.sum = lam.sum := sum_ofFn_jt lam σ hvalid
    have hmem : normPart α ∈ partsOf lam.sum := by
      have h := normPart_mem_partsOf α
      rwa [hsum] at h
    rw [dif_pos hsum, Finset.sum_eq_single (normPart α)]
    · have hnsum : (normPart α).sum = lam.sum := (normPart_sum α).trans hsum
      rw [dif_pos hnsum, if_pos rfl]
      congr 1
      rw [youngChar_normPart α]
      congr 1
    · intro p _ hne
      by_cases hp : p.sum = lam.sum
      · rw [dif_pos hp, if_neg (Ne.symm hne), zero_mul]
      · rw [dif_neg hp]
    · intro h; exact absurd hmem h
  · simp_rw [if_neg hvalid, zero_mul]
    exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl

private lemma evalChar_schur_of_ne {d : Nat} (nu : List Nat) (hne : nu.sum ≠ d)
    (π : Equiv.Perm (Fin d)) : evalChar d (schur nu) π = 0 := by
  unfold evalChar schur
  refine Finset.sum_eq_zero fun p hpm => ?_
  have hp : p.sum = d := mem_partsOf_sum hpm
  rw [dif_pos hp]
  have hzero :
      (∑ σ : Equiv.Perm (Fin nu.length),
        if ∀ i : Fin nu.length, (i : Int) ≤ (nu.get i : Int) + (σ i : Int) then
          if normPart (List.ofFn (fun i : Fin nu.length =>
              ((nu.get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
            (Equiv.Perm.sign σ : Int)
          else 0
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hvalid hnp
    · exfalso
      have h1 := sum_ofFn_jt nu σ hvalid
      have h2 := normPart_sum (List.ofFn (fun i : Fin nu.length =>
        ((nu.get i : Int) + (σ i : Int) - (i : Int)).toNat))
      rw [hnp, hp] at h2
      exact hne (h1.symm.trans h2.symm)
    · rfl
    · rfl
  rw [hzero, zero_mul]

private lemma indProd_jtChar (lam mu : List Nat) (π : Equiv.Perm (Fin (lam.sum + mu.sum))) :
    indProd (jtChar lam) (jtChar mu) π =
      evalChar (lam.sum + mu.sum) (symMul lam.sum mu.sum (schur lam) (schur mu)) π := by
  rw [evalChar_symMul]
  have h1 : evalChar lam.sum (schur lam) = jtChar lam := funext (evalChar_schur lam)
  have h2 : evalChar mu.sum (schur mu) = jtChar mu := funext (evalChar_schur mu)
  rw [h1, h2]

private lemma evalChar_congr {d : Nat} {f g : List Nat → Int}
    (h : ∀ p ∈ partsOf d, f p = g p) (π : Equiv.Perm (Fin d)) :
    evalChar d f π = evalChar d g π := by
  unfold evalChar
  refine Finset.sum_congr rfl fun p hpm => ?_
  by_cases hp : p.sum = d
  · rw [dif_pos hp, dif_pos hp, h p hpm]
  · rw [dif_neg hp, dif_neg hp]

private lemma evalChar_list_sum {d : Nat} (lr : List (List Nat × Int))
    (π : Equiv.Perm (Fin d)) :
    evalChar d (fun p => (lr.map (fun nc => nc.2 * schur nc.1 p)).sum) π =
      (lr.map (fun nc =>
        if h : nc.1.sum = d then
          nc.2 * jtChar nc.1 (Equiv.permCongr (finCongr h).symm π)
        else 0)).sum := by
  induction lr with
  | nil =>
    simp [evalChar]
  | cons nc rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hadd :
        evalChar d (fun p => nc.2 * schur nc.1 p + (rest.map (fun nc' => nc'.2 * schur nc'.1 p)).sum) π =
        nc.2 * evalChar d (schur nc.1) π +
          evalChar d (fun p => (rest.map (fun nc' => nc'.2 * schur nc'.1 p)).sum) π := by
      unfold evalChar
      rw [finset_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.sum = d
      · rw [dif_pos hp, dif_pos hp, dif_pos hp, add_mul, mul_assoc]
      · simp [hp]
    rw [hadd, ih]
    congr 1
    by_cases hsum : nc.1.sum = d
    · rw [dif_pos hsum]
      congr 1
      subst hsum
      rw [permCongr_finCongr_symm_refl]
      exact evalChar_schur nc.1 π
    · rw [dif_neg hsum, evalChar_schur_of_ne nc.1 hsum π, mul_zero]

private lemma fulton_harris_441 (lam mu : List Nat) (lr : List (List Nat × Int))
    (hlr : ∀ p ∈ partsOf (lam.sum + mu.sum),
      symMul lam.sum mu.sum (schur lam) (schur mu) p =
        (lr.map (fun nc => nc.2 * schur nc.1 p)).sum)
    (π : Equiv.Perm (Fin (lam.sum + mu.sum))) :
    indProd (jtChar lam) (jtChar mu) π =
      (lr.map (fun nc =>
        if h : nc.1.sum = lam.sum + mu.sum then
          nc.2 * jtChar nc.1 (Equiv.permCongr (finCongr h).symm π)
        else 0)).sum := by
  rw [indProd_jtChar, evalChar_congr hlr, evalChar_list_sum]

/-! ### Part 4: Concrete S_4 witness s_{[2]} * s_{[1,1]} = s_{[3,1]} + s_{[2,1,1]} -/

private lemma partsLe_two_two : partsLe 2 2 = [[1, 1], [2]] := by
  rw [partsLe]
  simp [partsLe, insertSorted]

private lemma partsOf_two : partsOf 2 = {[1, 1], [2]} := by
  ext p
  simp only [partsOf, partsLe_two_two, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma schur_2_eq (p : List Nat) :
    schur [2] p = if p = [2] then 1 else 0 := by
  unfold schur
  change (∑ σ : Equiv.Perm (Fin 1),
    if ∀ i : Fin 1, (i : Int) ≤ (([2] : List Nat).get i : Int) + (σ i : Int) then
      if normPart (List.ofFn (fun i : Fin 1 =>
          ((([2] : List Nat).get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
        (Equiv.Perm.sign σ : Int)
      else 0
    else 0) = _
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
  · have hvalid : ∀ i : Fin 1, (i : Int) ≤ (([2] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 1)) i : Int) := by
      intro ⟨k, hk⟩; match k, hk with | 0, _ => decide +revert
    rw [if_pos hvalid]
    have hnp : normPart (List.ofFn (fun i : Fin 1 =>
        ((([2] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 1)) i : Int) - (i : Int)).toNat)) = [2] := by
      decide
    rw [hnp]
    by_cases hp : p = [2]
    · subst hp; simp
    · rw [if_neg (Ne.symm hp), if_neg hp]
  · intro σ _ hne
    exfalso; exact hne (Subsingleton.elim σ 1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma perm_fin2_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : σ 0 = 0
  · left
    ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact congrArg Fin.val h0
    | 1, _ =>
      have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at h1
      have hlt := (σ 1).isLt
      have hne : (σ 1).val ≠ 0 := fun hz => h1 (Fin.ext hz)
      change (σ 1).val = 1
      omega
  · right
    have h0' : σ 0 = 1 := by
      have hlt := (σ 0).isLt
      have hne : (σ 0).val ≠ 0 := fun hz => h0 (Fin.ext hz)
      exact Fin.ext (by omega)
    ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => change (σ 0).val = (Equiv.swap (0 : Fin 2) 1 0).val; simp [h0']
    | 1, _ =>
      have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0'] at h1
      have hlt := (σ 1).isLt
      have hne : (σ 1).val ≠ 1 := fun hz => h1 (Fin.ext hz)
      change (σ 1).val = (Equiv.swap (0 : Fin 2) 1 1).val
      simp; omega

private lemma schur_11_eq (p : List Nat) :
    schur [1, 1] p = (if p = [1, 1] then 1 else 0) - (if p = [2] then 1 else 0) := by
  unfold schur
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
    intro h; have := Equiv.Perm.congr_fun h 0; simp [τ] at this
  have hpair := Finset.sum_pair hne (f := fun σ : Equiv.Perm (Fin 2) =>
    if ∀ i : Fin 2, (i : Int) ≤ (([1, 1] : List Nat).get i : Int) + (σ i : Int) then
      if normPart (List.ofFn (fun i : Fin 2 =>
          ((([1, 1] : List Nat).get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
        (Equiv.Perm.sign σ : Int)
      else 0
    else 0)
  change (∑ σ : Equiv.Perm (Fin 2),
    if ∀ i : Fin 2, (i : Int) ≤ (([1, 1] : List Nat).get i : Int) + (σ i : Int) then
      if normPart (List.ofFn (fun i : Fin 2 =>
          ((([1, 1] : List Nat).get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
        (Equiv.Perm.sign σ : Int)
      else 0
    else 0) = _
  rw [perm_fin2_univ]
  change (∑ σ ∈ ({1, τ} : Finset (Equiv.Perm (Fin 2))), _) = _
  rw [hpair]
  have hv1 : ∀ i : Fin 2, (i : Int) ≤ (([1, 1] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 2)) i : Int) := by
    intro ⟨k, hk⟩; match k, hk with | 0, _ => decide +revert | 1, _ => decide +revert
  have hv2 : ∀ i : Fin 2, (i : Int) ≤ (([1, 1] : List Nat).get i : Int) + (τ i : Int) := by
    intro ⟨k, hk⟩; match k, hk with
    | 0, _ => exact (by decide : ((0 : Fin 2) : Int) ≤ (([1, 1] : List Nat).get 0 : Int) + (Equiv.swap (0 : Fin 2) 1 0 : Int))
    | 1, _ => exact (by decide : ((1 : Fin 2) : Int) ≤ (([1, 1] : List Nat).get 1 : Int) + (Equiv.swap (0 : Fin 2) 1 1 : Int))
  have hnp1 : normPart (List.ofFn (fun i : Fin 2 =>
      ((([1, 1] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 2)) i : Int) - (i : Int)).toNat)) = [1, 1] := by
    decide
  have hnp2 : normPart (List.ofFn (fun i : Fin 2 =>
      ((([1, 1] : List Nat).get i : Int) + (τ i : Int) - (i : Int)).toNat)) = [2] := by
    decide
  have hsgn2 : (Equiv.Perm.sign τ : Int) = -1 := by
    simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  rw [if_pos hv1, if_pos hv2, hnp1, hnp2, map_one, hsgn2]
  by_cases h1 : p = [1, 1] <;> by_cases h2 : p = [2] <;> simp [h1, h2, eq_comm]

private lemma schur_31_eq (p : List Nat) :
    schur [3, 1] p = (if p = [1, 3] then 1 else 0) - (if p = [4] then 1 else 0) := by
  unfold schur
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
    intro h; have := Equiv.Perm.congr_fun h 0; simp [τ] at this
  have hpair := Finset.sum_pair hne (f := fun σ : Equiv.Perm (Fin 2) =>
    if ∀ i : Fin 2, (i : Int) ≤ (([3, 1] : List Nat).get i : Int) + (σ i : Int) then
      if normPart (List.ofFn (fun i : Fin 2 =>
          ((([3, 1] : List Nat).get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
        (Equiv.Perm.sign σ : Int)
      else 0
    else 0)
  change (∑ σ : Equiv.Perm (Fin 2),
    if ∀ i : Fin 2, (i : Int) ≤ (([3, 1] : List Nat).get i : Int) + (σ i : Int) then
      if normPart (List.ofFn (fun i : Fin 2 =>
          ((([3, 1] : List Nat).get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
        (Equiv.Perm.sign σ : Int)
      else 0
    else 0) = _
  rw [perm_fin2_univ]
  change (∑ σ ∈ ({1, τ} : Finset (Equiv.Perm (Fin 2))), _) = _
  rw [hpair]
  have hv1 : ∀ i : Fin 2, (i : Int) ≤ (([3, 1] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 2)) i : Int) := by
    intro ⟨k, hk⟩; match k, hk with | 0, _ => decide +revert | 1, _ => decide +revert
  have hv2 : ∀ i : Fin 2, (i : Int) ≤ (([3, 1] : List Nat).get i : Int) + (τ i : Int) := by
    intro ⟨k, hk⟩; match k, hk with
    | 0, _ => exact (by decide : ((0 : Fin 2) : Int) ≤ (([3, 1] : List Nat).get 0 : Int) + (Equiv.swap (0 : Fin 2) 1 0 : Int))
    | 1, _ => exact (by decide : ((1 : Fin 2) : Int) ≤ (([3, 1] : List Nat).get 1 : Int) + (Equiv.swap (0 : Fin 2) 1 1 : Int))
  have hnp1 : normPart (List.ofFn (fun i : Fin 2 =>
      ((([3, 1] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 2)) i : Int) - (i : Int)).toNat)) = [1, 3] := by
    decide
  have hnp2 : normPart (List.ofFn (fun i : Fin 2 =>
      ((([3, 1] : List Nat).get i : Int) + (τ i : Int) - (i : Int)).toNat)) = [4] := by
    decide
  have hsgn2 : (Equiv.Perm.sign τ : Int) = -1 := by
    simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  rw [if_pos hv1, if_pos hv2, hnp1, hnp2, map_one, hsgn2]
  by_cases h1 : p = [1, 3] <;> by_cases h2 : p = [4] <;> simp [h1, h2, eq_comm]

private lemma schur_211_eq (p : List Nat) :
    schur [2, 1, 1] p =
      (if p = [1, 1, 2] then 1 else 0) - (if p = [2, 2] then 1 else 0) -
      (if p = [1, 3] then 1 else 0) + (if p = [4] then 1 else 0) := by
  unfold schur
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let c1 : Equiv.Perm (Fin 3) := s01 * s12
  let c2 : Equiv.Perm (Fin 3) := s12 * s01
  have hc1_0 : (c1 0).val = 1 := by decide
  have hc1_1 : (c1 1).val = 2 := by decide
  have hc1_2 : (c1 2).val = 0 := by decide
  have hc2_0 : (c2 0).val = 2 := by decide
  have hc2_1 : (c2 1).val = 0 := by decide
  have hc2_2 : (c2 2).val = 1 := by decide
  have hs01_0 : (s01 0).val = 1 := by decide
  have hs01_1 : (s01 1).val = 0 := by decide
  have hs01_2 : (s01 2).val = 2 := by decide
  have hs12_0 : (s12 0).val = 0 := by decide
  have hs12_1 : (s12 1).val = 2 := by decide
  have hs12_2 : (s12 2).val = 1 := by decide
  have hs02_0 : (s02 0).val = 2 := by decide
  have hs02_1 : (s02 1).val = 1 := by decide
  have hs02_2 : (s02 2).val = 0 := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, s01, s12, s02, c1, c2} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 := (σ 0).isLt
    have h1 := (σ 1).isLt
    have h2 := (σ 2).isLt
    have h01 : (σ 0).val ≠ (σ 1).val := fun h => σ.injective.ne (by decide : (0 : Fin 3) ≠ 1) (Fin.ext h)
    have h02 : (σ 0).val ≠ (σ 2).val := fun h => σ.injective.ne (by decide : (0 : Fin 3) ≠ 2) (Fin.ext h)
    have h12 : (σ 1).val ≠ (σ 2).val := fun h => σ.injective.ne (by decide : (1 : Fin 3) ≠ 2) (Fin.ext h)
    have hcase : ∀ (a b c : Nat), a < 3 → b < 3 → c < 3 → a ≠ b → a ≠ c → b ≠ c →
        (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
        (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := by
      omega
    rcases hcase (σ 0).val (σ 1).val (σ 2).val h0 h1 h2 h01 h02 h12 with
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · left; ext ⟨i, hi⟩; match i, hi with | 0, _ => exact ha | 1, _ => exact hb | 2, _ => exact hc
    · right; left; ext ⟨i, hi⟩; match i, hi with
      | 0, _ => exact ha.trans hs01_0.symm
      | 1, _ => exact hb.trans hs01_1.symm
      | 2, _ => exact hc.trans hs01_2.symm
    · right; right; left; ext ⟨i, hi⟩; match i, hi with
      | 0, _ => exact ha.trans hs12_0.symm
      | 1, _ => exact hb.trans hs12_1.symm
      | 2, _ => exact hc.trans hs12_2.symm
    · right; right; right; left; ext ⟨i, hi⟩; match i, hi with
      | 0, _ => exact ha.trans hs02_0.symm
      | 1, _ => exact hb.trans hs02_1.symm
      | 2, _ => exact hc.trans hs02_2.symm
    · right; right; right; right; left; ext ⟨i, hi⟩; match i, hi with
      | 0, _ => exact ha.trans hc1_0.symm
      | 1, _ => exact hb.trans hc1_1.symm
      | 2, _ => exact hc.trans hc1_2.symm
    · right; right; right; right; right; ext ⟨i, hi⟩; match i, hi with
      | 0, _ => exact ha.trans hc2_0.symm
      | 1, _ => exact hb.trans hc2_1.symm
      | 2, _ => exact hc.trans hc2_2.symm
  have hne_0 : ∀ {a b : Equiv.Perm (Fin 3)}, (a 0).val ≠ (b 0).val → a ≠ b :=
    fun h heq => h (congrArg (fun f : Equiv.Perm (Fin 3) => (f 0).val) heq)
  have hne_1 : ∀ {a b : Equiv.Perm (Fin 3)}, (a 1).val ≠ (b 1).val → a ≠ b :=
    fun h heq => h (congrArg (fun f : Equiv.Perm (Fin 3) => (f 1).val) heq)
  have hdisj1 : (1 : Equiv.Perm (Fin 3)) ∉ ({s01, s12, s02, c1, c2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_0 (by decide), hne_1 (by decide), hne_0 (by decide), hne_0 (by decide), hne_0 (by decide)⟩
  have hdisj2 : s01 ∉ ({s12, s02, c1, c2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_0 (by decide), hne_0 (by decide), hne_1 (by decide), hne_0 (by decide)⟩
  have hdisj3 : s12 ∉ ({s02, c1, c2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_0 (by decide), hne_0 (by decide), hne_0 (by decide)⟩
  have hdisj4 : s02 ∉ ({c1, c2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_0 (by decide), hne_1 (by decide)⟩
  have hdisj5 : c1 ≠ c2 := hne_0 (by decide)
  change (∑ σ : Equiv.Perm (Fin 3),
    if ∀ i : Fin 3, (i : Int) ≤ (([2, 1, 1] : List Nat).get i : Int) + (σ i : Int) then
      if normPart (List.ofFn (fun i : Fin 3 =>
          ((([2, 1, 1] : List Nat).get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
        (Equiv.Perm.sign σ : Int)
      else 0
    else 0) = _
  rw [huniv, Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, Finset.sum_insert hdisj3,
      Finset.sum_insert hdisj4, Finset.sum_pair hdisj5]
  have hv_1 : ∀ i : Fin 3, (i : Int) ≤ (([2, 1, 1] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 3)) i : Int) := by
    intro ⟨k, hk⟩; match k, hk with | 0, _ => decide +revert | 1, _ => decide +revert | 2, _ => decide +revert
  have hv_s01 : ∀ i : Fin 3, (i : Int) ≤ (([2, 1, 1] : List Nat).get i : Int) + (s01 i : Int) := by
    intro ⟨k, hk⟩; match k, hk with
    | 0, _ => exact (by decide : ((0 : Fin 3) : Int) ≤ (([2, 1, 1] : List Nat).get 0 : Int) + (Equiv.swap (0 : Fin 3) 1 0 : Int))
    | 1, _ => exact (by decide : ((1 : Fin 3) : Int) ≤ (([2, 1, 1] : List Nat).get 1 : Int) + (Equiv.swap (0 : Fin 3) 1 1 : Int))
    | 2, _ => exact (by decide : ((2 : Fin 3) : Int) ≤ (([2, 1, 1] : List Nat).get 2 : Int) + (Equiv.swap (0 : Fin 3) 1 2 : Int))
  have hv_s12 : ∀ i : Fin 3, (i : Int) ≤ (([2, 1, 1] : List Nat).get i : Int) + (s12 i : Int) := by
    intro ⟨k, hk⟩; match k, hk with
    | 0, _ => exact (by decide : ((0 : Fin 3) : Int) ≤ (([2, 1, 1] : List Nat).get 0 : Int) + (Equiv.swap (1 : Fin 3) 2 0 : Int))
    | 1, _ => exact (by decide : ((1 : Fin 3) : Int) ≤ (([2, 1, 1] : List Nat).get 1 : Int) + (Equiv.swap (1 : Fin 3) 2 1 : Int))
    | 2, _ => exact (by decide : ((2 : Fin 3) : Int) ≤ (([2, 1, 1] : List Nat).get 2 : Int) + (Equiv.swap (1 : Fin 3) 2 2 : Int))
  have hv_s02 : ¬ ∀ i : Fin 3, (i : Int) ≤ (([2, 1, 1] : List Nat).get i : Int) + (s02 i : Int) := by
    intro h; have := h 2; change (2 : Int) ≤ 1 + ((s02 2).val : Int) at this; omega
  have hv_c1 : ¬ ∀ i : Fin 3, (i : Int) ≤ (([2, 1, 1] : List Nat).get i : Int) + (c1 i : Int) := by
    intro h; have := h 2; change (2 : Int) ≤ 1 + ((c1 2).val : Int) at this; omega
  have hv_c2 : ∀ i : Fin 3, (i : Int) ≤ (([2, 1, 1] : List Nat).get i : Int) + (c2 i : Int) := by
    intro ⟨k, hk⟩; match k, hk with
    | 0, _ => change (0 : Int) ≤ 2 + ((c2 0).val : Int); omega
    | 1, _ => change (1 : Int) ≤ 1 + ((c2 1).val : Int); omega
    | 2, _ => change (2 : Int) ≤ 1 + ((c2 2).val : Int); omega
  have hnp_1 : normPart (List.ofFn (fun i : Fin 3 =>
      ((([2, 1, 1] : List Nat).get i : Int) + ((1 : Equiv.Perm (Fin 3)) i : Int) - (i : Int)).toNat)) = [1, 1, 2] := by
    decide
  have hnp_s01 : normPart (List.ofFn (fun i : Fin 3 =>
      ((([2, 1, 1] : List Nat).get i : Int) + (s01 i : Int) - (i : Int)).toNat)) = [1, 3] := by
    decide
  have hnp_s12 : normPart (List.ofFn (fun i : Fin 3 =>
      ((([2, 1, 1] : List Nat).get i : Int) + (s12 i : Int) - (i : Int)).toNat)) = [2, 2] := by
    decide
  have hnp_c2 : normPart (List.ofFn (fun i : Fin 3 =>
      ((([2, 1, 1] : List Nat).get i : Int) + (c2 i : Int) - (i : Int)).toNat)) = [4] := by
    decide
  have hs_s01 : (Equiv.Perm.sign s01 : Int) = -1 := by
    simp [s01, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  have hs_s12 : (Equiv.Perm.sign s12 : Int) = -1 := by
    simp [s12, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  have hs_c2 : (Equiv.Perm.sign c2 : Int) = 1 := by
    simp [c2, map_mul, s01, s12, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  rw [if_pos hv_1, if_pos hv_s01, if_pos hv_s12, if_neg hv_s02, if_neg hv_c1, if_pos hv_c2,
      hnp_1, hnp_s01, hnp_s12, hnp_c2, map_one, hs_s01, hs_s12, hs_c2]
  simp only [eq_comm (b := p)]
  by_cases h1 : p = [1, 1, 2] <;> by_cases h2 : p = [2, 2] <;>
    by_cases h3 : p = [1, 3] <;> by_cases h4 : p = [4] <;>
    simp [h1, h2, h3, h4]

private lemma lr_concrete_symMul (p : List Nat) :
    symMul 2 2 (schur [2]) (schur [1, 1]) p = schur [3, 1] p + schur [2, 1, 1] p := by
  rw [schur_31_eq, schur_211_eq]
  unfold symMul
  have hne : ([1, 1] : List Nat) ≠ [2] := by decide
  rw [partsOf_two, Finset.sum_pair hne]
  simp only [Finset.sum_pair hne, schur_2_eq, schur_11_eq]
  have hn1 : normPart ([2] ++ [2]) = [2, 2] := rfl
  have hn2 : normPart ([2] ++ [1, 1]) = [1, 1, 2] := rfl
  rw [hn1, hn2]
  simp only [eq_comm (b := p)]
  by_cases h1 : p = [1, 1, 2] <;> by_cases h2 : p = [2, 2] <;>
    by_cases h3 : p = [1, 3] <;> by_cases h4 : p = [4] <;>
    simp [h1, h2, h3, h4]

private lemma lr_concrete_char (π : Equiv.Perm (Fin 4)) :
    indProd (jtChar [2]) (jtChar [1, 1]) π = jtChar [3, 1] π + jtChar [2, 1, 1] π := by
  have h := fulton_harris_441 [2] [1, 1] [([3, 1], 1), ([2, 1, 1], 1)]
    (fun p _ => by simpa using lr_concrete_symMul p) π
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.reduceAdd,
    dite_true, one_mul] at h
  exact h

private lemma lr_concrete_deg : indProd (jtChar [2]) (jtChar [1, 1]) 1 = 6 := by
  have hne : ([1, 1] : List Nat) ≠ [2] := by decide
  have hy2 : youngChar [2] 1 = 1 := by
    change indProd (trivChar 2) (trivChar 0) 1 = 1
    have hc := indProd_comm (trivChar 2) (trivChar 0)
      (isClassFun_trivChar 2) (isClassFun_trivChar 0) 1
    have h0 := indProd_trivZero_left (trivChar 2) (isClassFun_trivChar 2) 1
    have hid1 : Equiv.permCongr (finCongr (Nat.add_comm 2 0)).symm (1 : Equiv.Perm (Fin (0 + 2))) = 1 := by
      refine Equiv.Perm.ext fun i => ?_; simp
    have hid2 : Equiv.permCongr (finCongr (Nat.zero_add 2)).symm (1 : Equiv.Perm (Fin 2)) = 1 := by
      refine Equiv.Perm.ext fun i => ?_; simp
    rw [hid1] at hc
    rw [hid2] at h0
    exact hc.trans h0
  have hperm1 : ∀ {n m : Nat} (e : Fin n ≃ Fin m), Equiv.permCongr e 1 = 1 := by
    intro n m e; refine Equiv.Perm.ext fun i => ?_; simp [Equiv.permCongr_apply]
  have hp2 : ([2] : List Nat).sum = 2 := rfl
  have hp11 : ([1, 1] : List Nat).sum = 2 := rfl
  have h2 : jtChar [2] 1 = 1 := by
    rw [← evalChar_schur]
    unfold evalChar
    change (∑ p ∈ partsOf 2,
      if hp : p.sum = 2 then schur [2] p * youngChar p (Equiv.permCongr (finCongr hp).symm 1) else 0) = 1
    rw [partsOf_two, Finset.sum_pair hne, dif_pos hp11, dif_pos hp2]
    simp only [schur_2_eq, if_neg hne, ite_true, one_mul, zero_mul, zero_add]
    rw [hperm1, hy2]
  have h11 : jtChar [1, 1] 1 = 1 := by
    rw [← evalChar_schur]
    unfold evalChar
    change (∑ p ∈ partsOf 2,
      if hp : p.sum = 2 then schur [1, 1] p * youngChar p (Equiv.permCongr (finCongr hp).symm 1) else 0) = 1
    rw [partsOf_two, Finset.sum_pair hne, dif_pos hp11, dif_pos hp2]
    simp only [schur_11_eq, if_neg hne, if_neg hne.symm, ite_true, zero_sub, sub_zero]
    have hy11 : youngChar [1, 1] 1 = 2 := by
      have hsub : ∀ π : Equiv.Perm (Fin [1].sum), youngChar [1] π = 1 := by
        intro π
        change indProd (trivChar 1) (trivChar 0) π = 1
        have hc := indProd_comm (trivChar 1) (trivChar 0)
          (isClassFun_trivChar 1) (isClassFun_trivChar 0) (Equiv.permCongr (finCongr (Nat.add_comm 1 0)) π)
        have h0 := indProd_trivZero_left (trivChar 1) (isClassFun_trivChar 1) π
        have hid1 : Equiv.permCongr (finCongr (Nat.add_comm 1 0)).symm
            (Equiv.permCongr (finCongr (Nat.add_comm 1 0)) π) = π := by
          refine Equiv.Perm.ext fun i => Fin.ext (by rfl)
        have hid2 : Equiv.permCongr (finCongr (Nat.zero_add 1)).symm π =
            Equiv.permCongr (finCongr (Nat.add_comm 1 0)) π := by
          refine Equiv.Perm.ext fun i => ?_; simp
        rw [hid1] at hc
        rw [hid2] at h0
        exact hc.trans h0
      change indProd (trivChar 1) (youngChar [1]) 1 = 2
      unfold indProd
      have hsum : (∑ A : Finset (Fin (1 + [1].sum)),
          if h : A.card = 1 ∧ ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin (1 + [1].sum))) x ∈ A then
            trivChar 1 (restrictPerm 1 A h.1 h.2) *
              youngChar [1] (restrictPerm 1 Aᶜ
                (by rw [Finset.card_compl, Fintype.card_fin, h.1]; omega)
                (fun _ => Iff.rfl))
          else 0) =
          ∑ A : Finset (Fin (1 + [1].sum)), if A.card = 1 then (1 : Int) else 0 := by
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hc : A.card = 1
        · have hA : A.card = 1 ∧ ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin (1 + [1].sum))) x ∈ A := ⟨hc, fun _ => Iff.rfl⟩
          rw [dif_pos hA, if_pos hc, hsub, trivChar, one_mul]
        · have hA : ¬ (A.card = 1 ∧ ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin (1 + [1].sum))) x ∈ A) := fun h => hc h.1
          rw [dif_neg hA, if_neg hc]
      rw [hsum, finset_sum_ite_one]
      have hflt : (Finset.univ.filter (fun A : Finset (Fin (1 + [1].sum)) => A.card = 1)) =
          Finset.powersetCard 1 (Finset.univ : Finset (Fin (1 + [1].sum))) := by
        ext A; rw [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨fun ⟨_, h⟩ => ⟨Finset.subset_univ A, h⟩, fun ⟨_, h⟩ => ⟨Finset.mem_univ A, h⟩⟩
      rw [hflt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hperm1, hperm1, hy2, hy11]
    decide
  unfold indProd
  have hsum : (∑ A : Finset (Fin ([2].sum + [1, 1].sum)),
      if h : A.card = [2].sum ∧ ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin ([2].sum + [1, 1].sum))) x ∈ A then
        jtChar [2] (restrictPerm 1 A h.1 h.2) *
          jtChar [1, 1] (restrictPerm 1 Aᶜ
            (by rw [Finset.card_compl, Fintype.card_fin, h.1]; omega)
            (fun _ => Iff.rfl))
      else 0) =
      ∑ A : Finset (Fin ([2].sum + [1, 1].sum)), if A.card = 2 then (1 : Int) else 0 := by
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hc : A.card = 2
    · have hA : A.card = [2].sum ∧ ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin ([2].sum + [1, 1].sum))) x ∈ A := ⟨hc, fun _ => Iff.rfl⟩
      rw [dif_pos hA, if_pos hc]
      have hr1 : restrictPerm (1 : Equiv.Perm (Fin ([2].sum + [1, 1].sum))) A hA.1 hA.2 = 1 := by
        refine Equiv.Perm.ext fun i => ?_
        change (A.orderIsoOfFin hA.1).symm (A.orderIsoOfFin hA.1 i) = i
        exact (A.orderIsoOfFin hA.1).symm_apply_apply i
      have hAc : Aᶜ.card = [1, 1].sum := by rw [Finset.card_compl, Fintype.card_fin, hA.1]; omega
      have hAi : ∀ x, x ∈ Aᶜ ↔ (1 : Equiv.Perm (Fin ([2].sum + [1, 1].sum))) x ∈ Aᶜ := fun _ => Iff.rfl
      have hr2 : restrictPerm (1 : Equiv.Perm (Fin ([2].sum + [1, 1].sum))) Aᶜ hAc hAi = 1 := by
        refine Equiv.Perm.ext fun i => ?_
        change (Aᶜ.orderIsoOfFin hAc).symm (Aᶜ.orderIsoOfFin hAc i) = i
        exact (Aᶜ.orderIsoOfFin hAc).symm_apply_apply i
      rw [hr1, hr2, h2, h11, one_mul]
    · have hA : ¬ (A.card = [2].sum ∧ ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin ([2].sum + [1, 1].sum))) x ∈ A) := fun h => hc h.1
      rw [dif_neg hA, if_neg hc]
  rw [hsum, finset_sum_ite_one]
  have hflt : (Finset.univ.filter (fun A : Finset (Fin ([2].sum + [1, 1].sum)) => A.card = 2)) =
      Finset.powersetCard 2 (Finset.univ : Finset (Fin ([2].sum + [1, 1].sum))) := by
    ext A; rw [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨fun ⟨_, h⟩ => ⟨Finset.subset_univ A, h⟩, fun ⟨_, h⟩ => ⟨Finset.mem_univ A, h⟩⟩
  rw [hflt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

private lemma main_proof :
    ((∀ {d1 d2 : Nat} (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int),
        IsClassFun χ1 → IsClassFun χ2 → IsClassFun (indProd χ1 χ2)) ∧
     (∀ {d1 d2 : Nat} (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int),
        IsClassFun χ1 → IsClassFun χ2 → ∀ π : Equiv.Perm (Fin (d2 + d1)),
        indProd χ1 χ2 (Equiv.permCongr (finCongr (Nat.add_comm d1 d2)).symm π) =
          indProd χ2 χ1 π) ∧
     (∀ {d1 d2 d3 : Nat} (χ1 : Equiv.Perm (Fin d1) → Int)
        (χ2 : Equiv.Perm (Fin d2) → Int) (χ3 : Equiv.Perm (Fin d3) → Int),
        IsClassFun χ1 → IsClassFun χ2 → IsClassFun χ3 →
        ∀ π : Equiv.Perm (Fin (d1 + (d2 + d3))),
        indProd (indProd χ1 χ2) χ3 (Equiv.permCongr (finCongr (Nat.add_assoc d1 d2 d3)).symm π) =
          indProd χ1 (indProd χ2 χ3) π) ∧
     (∀ (α β : List Nat) (π : Equiv.Perm (Fin (α ++ β).sum)),
        indProd (youngChar α) (youngChar β)
          (Equiv.permCongr (finCongr List.sum_append) π) =
          youngChar (α ++ β) π)) ∧
    (∀ (d1 d2 : Nat) (f g : List Nat → Int) (π : Equiv.Perm (Fin (d1 + d2))),
        evalChar (d1 + d2) (symMul d1 d2 f g) π =
          indProd (evalChar d1 f) (evalChar d2 g) π) ∧
    ((∀ (lam : List Nat) (π : Equiv.Perm (Fin lam.sum)),
        evalChar lam.sum (schur lam) π = jtChar lam π) ∧
     (∀ (lam mu : List Nat) (π : Equiv.Perm (Fin (lam.sum + mu.sum))),
        indProd (jtChar lam) (jtChar mu) π =
          evalChar (lam.sum + mu.sum) (symMul lam.sum mu.sum (schur lam) (schur mu)) π) ∧
     (∀ (lam mu : List Nat) (lr : List (List Nat × Int)),
        (∀ p ∈ partsOf (lam.sum + mu.sum),
          symMul lam.sum mu.sum (schur lam) (schur mu) p =
            (lr.map (fun nc => nc.2 * schur nc.1 p)).sum) →
        ∀ π : Equiv.Perm (Fin (lam.sum + mu.sum)),
          indProd (jtChar lam) (jtChar mu) π =
            (lr.map (fun nc =>
              if h : nc.1.sum = lam.sum + mu.sum then
                nc.2 * jtChar nc.1 (Equiv.permCongr (finCongr h).symm π)
              else 0)).sum)) ∧
    ((∀ p : List Nat,
        symMul 2 2 (schur [2]) (schur [1, 1]) p = schur [3, 1] p + schur [2, 1, 1] p) ∧
     (∀ π : Equiv.Perm (Fin 4),
        indProd (jtChar [2]) (jtChar [1, 1]) π = jtChar [3, 1] π + jtChar [2, 1, 1] π) ∧
     indProd (jtChar [2]) (jtChar [1, 1]) 1 = 6) :=
  ⟨⟨isClassFun_indProd, indProd_comm, indProd_assoc, youngChar_append⟩,
   evalChar_symMul,
   ⟨evalChar_schur, indProd_jtChar, fulton_harris_441⟩,
   ⟨lr_concrete_symMul, lr_concrete_char, lr_concrete_deg⟩⟩

end OMA.P_mo_439133

theorem OMA.solution : type_of% @OMA.S_mo_439133.main :=
  OMA.P_mo_439133.main_proof
