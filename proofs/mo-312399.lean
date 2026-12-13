import OMAStatements.S_mo_312399

open OMA.S_mo_312399

private lemma card_fiber_sum {m n : ℕ} (f : Fin m → Fin n) :
    ∑ v : Fin n, (Finset.univ.filter (fun e : Fin m => f e = v)).card = m := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

private lemma sum_deg (G : DualGraph) :
    ∑ v : Fin G.n, G.deg v = 2 * G.m := by
  unfold DualGraph.deg
  rw [Finset.sum_add_distrib, card_fiber_sum G.s, card_fiber_sum G.t, two_mul]

private lemma finset_sum_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℕ) (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

private lemma finset_single_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) {a : ι} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x := by
  rw [← Finset.add_sum_erase s f ha]
  omega

private def finRemoveEquiv {k : ℕ} (e₀ : Fin (k + 1)) :
    {e : Fin (k + 1) // e ≠ e₀} ≃ Fin k where
  toFun e :=
    if h : e.1.1 < e₀.1 then
      ⟨e.1.1, by omega⟩
    else
      ⟨e.1.1 - 1, by
        have hne : e.1.1 ≠ e₀.1 := fun heq => e.2 (Fin.ext heq)
        omega⟩
  invFun j :=
    if h : j.1 < e₀.1 then
      ⟨⟨j.1, by omega⟩, fun heq => by
        have := congrArg Fin.val heq
        dsimp at this
        omega⟩
    else
      ⟨⟨j.1 + 1, by omega⟩, fun heq => by
        have := congrArg Fin.val heq
        dsimp at this
        omega⟩
  left_inv e := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    by_cases h : e.1.1 < e₀.1
    · simp [h]
    · have hne : e.1.1 ≠ e₀.1 := fun heq => e.2 (Fin.ext heq)
      have h' : ¬(e.1.1 - 1 < e₀.1) := by omega
      simp [h, h']
      omega
  right_inv j := by
    apply Fin.ext
    dsimp
    by_cases h : j.1 < e₀.1
    · simp [h]
    · have h' : ¬(j.1 + 1 < e₀.1) := by omega
      simp [h, h']

private lemma card_subtype_ne {m : ℕ} (e₀ : Fin m) :
    Fintype.card {e : Fin m // e ≠ e₀} + 1 = m := by
  have h1 : Fintype.card {e : Fin m // e ≠ e₀} =
      (Finset.univ.filter (fun e : Fin m => e ≠ e₀)).card := Fintype.card_subtype _
  rw [h1]
  have h2 : Finset.univ.filter (fun e : Fin m => e ≠ e₀) = Finset.univ.erase e₀ := by
    ext e
    simp [and_comm]
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ, Fintype.card_fin]
  have hm : 0 < m := Fin.pos e₀
  omega

private lemma card_filter_equiv {m m' n n' : ℕ} {e₀ : Fin m}
    (eE : {e : Fin m // e ≠ e₀} ≃ Fin m')
    (φ : Fin n → Fin n') (f : Fin m → Fin n) (f' : Fin m' → Fin n')
    (hf : ∀ e : {e : Fin m // e ≠ e₀}, f' (eE e) = φ (f e.1))
    (y : Fin n') :
    (Finset.univ.filter (fun j : Fin m' => f' j = y)).card =
      (Finset.univ.filter (fun e : Fin m => e ≠ e₀ ∧ φ (f e) = y)).card := by
  refine Finset.card_bij (fun j _ => (eE.symm j).1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨(eE.symm j).2, ?_⟩
    have h := hf (eE.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [← h, hj]
  · intro j₁ _ j₂ _ heq
    have hsub : eE.symm j₁ = eE.symm j₂ := Subtype.ext heq
    exact eE.symm.injective hsub
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨eE ⟨e, he.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hf ⟨e, he.1⟩, he.2]
    · simp

private lemma card_filter_erase {m : ℕ} (e₀ : Fin m) (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun e : Fin m => e ≠ e₀ ∧ p e)).card + (if p e₀ then 1 else 0) =
      (Finset.univ.filter p).card := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun e : Fin m => e ≠ e₀ ∧ p e))
      (Finset.univ.filter (fun e : Fin m => e = e₀ ∧ p e)) := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact h1.1 h2.1
  have hunion :
      Finset.univ.filter (fun e : Fin m => e ≠ e₀ ∧ p e) ∪
        Finset.univ.filter (fun e : Fin m => e = e₀ ∧ p e) =
      Finset.univ.filter p := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
    · intro hp
      by_cases h : e = e₀
      · exact Or.inr ⟨h, hp⟩
      · exact Or.inl ⟨h, hp⟩
  have hsing : (Finset.univ.filter (fun e : Fin m => e = e₀ ∧ p e)).card =
      if p e₀ then 1 else 0 := by
    by_cases hp : p e₀
    · rw [if_pos hp]
      have : Finset.univ.filter (fun e : Fin m => e = e₀ ∧ p e) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, hp⟩
      rw [this, Finset.card_singleton]
    · rw [if_neg hp]
      have : Finset.univ.filter (fun e : Fin m => e = e₀ ∧ p e) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hpe⟩
        exact hp hpe
      rw [this, Finset.card_empty]
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hsing]

private lemma stable_bounds (g : ℕ) (hg : 2 ≤ g) (G : DualGraph) (hG : G.IsStable g) :
    G.n ≤ 2 * g - 2 ∧ G.m ≤ 3 * g - 3 := by
  rcases hG with ⟨_, _, hgen, hstab⟩
  have hsum3 : ∑ _v : Fin G.n, 3 ≤ ∑ v : Fin G.n, (2 * G.w v + G.deg v) := by
    refine finset_sum_le_sum Finset.univ (fun _ => 3) (fun v => 2 * G.w v + G.deg v) fun v _ => ?_
    have hv := hstab v
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg] at hsum3
  omega

private lemma exists_contractsAt (G : DualGraph) (e₀ : Fin G.m) :
    ∃ G' : DualGraph, G.ContractsAt e₀ G' := by
  have hm_pos : 0 < G.m := Fin.pos e₀
  obtain ⟨m', hm⟩ : ∃ m', G.m = m' + 1 := ⟨G.m - 1, by omega⟩
  let e₀' : Fin (m' + 1) := e₀.cast hm
  let eCast : Fin G.m ≃ Fin (m' + 1) := finCongr hm
  let eSub : {e : Fin G.m // e ≠ e₀} ≃ {e : Fin (m' + 1) // e ≠ e₀'} :=
    { toFun := fun e => ⟨eCast e.1, fun heq => e.2 (eCast.injective heq)⟩
      invFun := fun e => ⟨eCast.symm e.1, fun heq => e.2 (by
        have h := congrArg eCast heq
        simpa [eCast, e₀'] using h)⟩
      left_inv := fun e => Subtype.ext (eCast.symm_apply_apply e.1)
      right_inv := fun e => Subtype.ext (eCast.apply_symm_apply e.1) }
  let eE : {e : Fin G.m // e ≠ e₀} ≃ Fin m' := eSub.trans (finRemoveEquiv e₀')
  by_cases hloop : G.s e₀ = G.t e₀
  · refine ⟨⟨G.n, m', fun j => G.s (eE.symm j).1, fun j => G.t (eE.symm j).1,
      fun v => if v = G.s e₀ then G.w v + 1 else G.w v⟩, Or.inl ⟨hloop, Equiv.refl _, eE, ?_, ?_⟩⟩
    · intro e
      simp
    · intro v
      rfl
  · have hn_ge2 : 2 ≤ G.n := by
      by_contra hlt
      have h1 : G.n ≤ 1 := by omega
      have hst : G.s e₀ = G.t e₀ := Fin.ext (by omega)
      exact hloop hst
    obtain ⟨n', hn⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
    let vCast : Fin G.n ≃ Fin (n' + 1) := finCongr hn
    let eVsub : {v : Fin G.n // v ≠ G.t e₀} ≃ {v : Fin (n' + 1) // v ≠ vCast (G.t e₀)} :=
      { toFun := fun v => ⟨vCast v.1, fun heq => v.2 (vCast.injective heq)⟩
        invFun := fun v => ⟨vCast.symm v.1, fun heq => v.2 (by
          have h := congrArg vCast heq
          simpa [vCast] using h)⟩
        left_inv := fun v => Subtype.ext (vCast.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (vCast.apply_symm_apply v.1) }
    let eVrem : {v : Fin G.n // v ≠ G.t e₀} ≃ Fin n' :=
      eVsub.trans (finRemoveEquiv (vCast (G.t e₀)))
    let q : Fin G.n → Fin n' :=
      fun v => if h : v = G.t e₀ then eVrem ⟨G.s e₀, hloop⟩ else eVrem ⟨v, h⟩
    have hq_surj : Function.Surjective q := by
      intro y
      refine ⟨(eVrem.symm y).1, ?_⟩
      dsimp [q]
      rw [dif_neg (eVrem.symm y).2]
      exact eVrem.apply_symm_apply y
    have hq_st : q (G.s e₀) = q (G.t e₀) := by
      dsimp [q]
      rw [dif_neg hloop, dif_pos rfl]
    have hq_fib : ∀ x y : Fin G.n, q x = q y →
        x = y ∨ (x = G.s e₀ ∧ y = G.t e₀) ∨ (x = G.t e₀ ∧ y = G.s e₀) := by
      intro x y hxy
      dsimp [q] at hxy
      by_cases hx : x = G.t e₀ <;> by_cases hy : y = G.t e₀
      · exact Or.inl (hx.trans hy.symm)
      · rw [dif_pos hx, dif_neg hy] at hxy
        have hsub := congrArg Subtype.val (eVrem.injective hxy)
        dsimp at hsub
        exact Or.inr (Or.inr ⟨hx, hsub.symm⟩)
      · rw [dif_neg hx, dif_pos hy] at hxy
        have hsub := congrArg Subtype.val (eVrem.injective hxy)
        dsimp at hsub
        exact Or.inr (Or.inl ⟨hsub, hy⟩)
      · rw [dif_neg hx, dif_neg hy] at hxy
        have hsub := congrArg Subtype.val (eVrem.injective hxy)
        dsimp at hsub
        exact Or.inl hsub
    refine ⟨⟨n', m', fun j => q (G.s (eE.symm j).1), fun j => q (G.t (eE.symm j).1),
      fun y => if y = q (G.s e₀) then G.w (G.s e₀) + G.w (G.t e₀) else G.w (eVrem.symm y).1⟩,
      Or.inr ⟨hloop, q, eE, hq_surj, hq_st, hq_fib, ?_, ?_, ?_⟩⟩
    · intro e
      simp
    · simp
    · intro v hvs hvt
      have hqv : q v ≠ q (G.s e₀) := by
        intro heq
        rcases hq_fib v (G.s e₀) heq with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hvs rfl
        · exact hvs rfl
        · exact hvt rfl
      dsimp
      rw [if_neg hqv]
      have : (eVrem.symm (q v)).1 = v := by
        dsimp [q]
        rw [dif_neg hvt]
        simp
      rw [this]

private lemma contractsTo_preserves (g : ℕ) (G G' : DualGraph)
    (hG : G.IsStable g) (hc : G.ContractsTo G') :
    G'.IsStable g ∧ G'.m + 1 = G.m := by
  rcases hG with ⟨hn_pos, hconn, hgen, hstab⟩
  rcases hc with ⟨e₀, (⟨hloop, eV, eE, hst, hw⟩ | ⟨hne, q, eE, hsurj, hqst, hqfib, hst, hws, hwo⟩)⟩
  · -- Loop contraction
    have hm' : G'.m + 1 = G.m := by
      have hcard := Fintype.card_congr eE
      rw [Fintype.card_fin] at hcard
      have hsub := card_subtype_ne e₀
      omega
    have hn' : G'.n = G.n := by
      have hcard := Fintype.card_congr eV
      simpa using hcard.symm
    have hn'_pos : 0 < G'.n := by omega
    have hconn' : ∀ u' v' : Fin G'.n,
        Relation.ReflTransGen
          (fun x y : Fin G'.n =>
            ∃ e : Fin G'.m, (G'.s e = x ∧ G'.t e = y) ∨ (G'.s e = y ∧ G'.t e = x))
          u' v' := by
      intro u' v'
      have hpath := hconn (eV.symm u') (eV.symm v')
      have hmap : ∀ a b : Fin G.n,
          Relation.ReflTransGen
            (fun x y : Fin G.n =>
              ∃ e : Fin G.m, (G.s e = x ∧ G.t e = y) ∨ (G.s e = y ∧ G.t e = x))
            a b →
          Relation.ReflTransGen
            (fun x y : Fin G'.n =>
              ∃ e : Fin G'.m, (G'.s e = x ∧ G'.t e = y) ∨ (G'.s e = y ∧ G'.t e = x))
            (eV a) (eV b) := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
          · by_cases he : e = e₀
            · subst he; rw [hloop] at ih; exact ih
            · refine Relation.ReflTransGen.tail ih ⟨eE ⟨e, he⟩, Or.inl ?_⟩
              exact hst ⟨e, he⟩
          · by_cases he : e = e₀
            · subst he; rw [← hloop] at ih; exact ih
            · refine Relation.ReflTransGen.tail ih ⟨eE ⟨e, he⟩, Or.inr ?_⟩
              exact hst ⟨e, he⟩
      simpa using hmap _ _ hpath
    have hsumw : ∑ y : Fin G'.n, G'.w y = (∑ v : Fin G.n, G.w v) + 1 := by
      rw [← Equiv.sum_comp eV G'.w]
      have hrew : ∑ v : Fin G.n, G'.w (eV v) =
          ∑ v : Fin G.n, (G.w v + if v = G.s e₀ then 1 else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hw v]
        split_ifs <;> omega
      rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (G.s e₀)]
      simp
    have hgen' : G'.m + 1 + ∑ y : Fin G'.n, G'.w y = g + G'.n := by
      omega
    have hstab' : ∀ y : Fin G'.n, 2 < 2 * G'.w y + G'.deg y := by
      intro y
      obtain ⟨v, rfl⟩ : ∃ v, eV v = y := ⟨eV.symm y, eV.apply_symm_apply y⟩
      have hs_eq : (Finset.univ.filter (fun j : Fin G'.m => G'.s j = eV v)).card =
          (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.s e = v)).card := by
        rw [card_filter_equiv eE eV G.s G'.s (fun e => (hst e).1) (eV v)]
        congr 1; ext e; simp [eV.injective.eq_iff]
      have ht_eq : (Finset.univ.filter (fun j : Fin G'.m => G'.t j = eV v)).card =
          (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.t e = v)).card := by
        rw [card_filter_equiv eE eV G.t G'.t (fun e => (hst e).2) (eV v)]
        congr 1; ext e; simp [eV.injective.eq_iff]
      have hcs := card_filter_erase e₀ (fun e : Fin G.m => G.s e = v)
      have hct := card_filter_erase e₀ (fun e : Fin G.m => G.t e = v)
      have hdeg_v : G.deg v =
          (Finset.univ.filter (fun e : Fin G.m => G.s e = v)).card +
            (Finset.univ.filter (fun e : Fin G.m => G.t e = v)).card := rfl
      have hdeg_ev : G'.deg (eV v) =
          (Finset.univ.filter (fun j : Fin G'.m => G'.s j = eV v)).card +
            (Finset.univ.filter (fun j : Fin G'.m => G'.t j = eV v)).card := rfl
      have hst_v := hstab v
      have hw_v := hw v
      by_cases hv : v = G.s e₀
      · subst hv
        rw [if_pos rfl] at hw_v
        rw [if_pos rfl] at hcs
        rw [if_pos hloop.symm] at hct
        omega
      · rw [if_neg hv] at hw_v
        have hne_s : G.s e₀ ≠ v := fun h => hv h.symm
        have hne_t : G.t e₀ ≠ v := fun h => hv (hloop.trans h).symm
        rw [if_neg hne_s] at hcs
        rw [if_neg hne_t] at hct
        omega
    exact ⟨⟨hn'_pos, hconn', hgen', hstab'⟩, hm'⟩
  · -- Non-loop contraction
    have hm' : G'.m + 1 = G.m := by
      have hcard := Fintype.card_congr eE
      rw [Fintype.card_fin] at hcard
      have hsub := card_subtype_ne e₀
      omega
    have hn'_pos : 0 < G'.n := Fin.pos (q (G.s e₀))
    have hfib_st : Finset.univ.filter (fun x : Fin G.n => q x = q (G.s e₀)) =
        {G.s e₀, G.t e₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        rcases hqfib x (G.s e₀) hx with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · rfl
        · exact hqst.symm
    have hfib_other : ∀ v : Fin G.n, v ≠ G.s e₀ → v ≠ G.t e₀ →
        Finset.univ.filter (fun x : Fin G.n => q x = q v) = {v} := by
      intro v hvs hvt
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hqfib x v hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rfl
        · exact absurd rfl hvt
        · exact absurd rfl hvs
      · rintro rfl; rfl
    have hn' : G'.n + 1 = G.n := by
      have hsum := card_fiber_sum q
      have hrew : ∑ y : Fin G'.n, (Finset.univ.filter (fun x : Fin G.n => q x = y)).card =
          ∑ y : Fin G'.n, (1 + if y = q (G.s e₀) then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y = q (G.s e₀)
        · subst hy
          rw [if_pos rfl, hfib_st, Finset.card_pair hne]
        · rw [if_neg hy]
          obtain ⟨v, rfl⟩ := hsurj y
          have hvs : v ≠ G.s e₀ := fun h => hy (by rw [h])
          have hvt : v ≠ G.t e₀ := fun h => hy (by rw [h, ← hqst])
          rw [hfib_other v hvs hvt, Finset.card_singleton]
      rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, Finset.sum_ite_eq' Finset.univ (q (G.s e₀))] at hsum
      simpa using hsum
    have hsumw : ∑ y : Fin G'.n, G'.w y = ∑ x : Fin G.n, G.w x := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin G.n)))
        (t := (Finset.univ : Finset (Fin G'.n))) (g := q) (f := G.w)
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = q (G.s e₀)
      · subst hy
        rw [hfib_st, Finset.sum_pair hne, hws]
      · obtain ⟨v, rfl⟩ := hsurj y
        have hvs : v ≠ G.s e₀ := fun h => hy (by rw [h])
        have hvt : v ≠ G.t e₀ := fun h => hy (by rw [h, ← hqst])
        rw [hfib_other v hvs hvt, Finset.sum_singleton, hwo v hvs hvt]
    have hgen' : G'.m + 1 + ∑ y : Fin G'.n, G'.w y = g + G'.n := by
      omega
    have hconn' : ∀ u' v' : Fin G'.n,
        Relation.ReflTransGen
          (fun x y : Fin G'.n =>
            ∃ e : Fin G'.m, (G'.s e = x ∧ G'.t e = y) ∨ (G'.s e = y ∧ G'.t e = x))
          u' v' := by
      intro u' v'
      obtain ⟨u, rfl⟩ := hsurj u'
      obtain ⟨v, rfl⟩ := hsurj v'
      have hpath := hconn u v
      have hmap : ∀ a b : Fin G.n,
          Relation.ReflTransGen
            (fun x y : Fin G.n =>
              ∃ e : Fin G.m, (G.s e = x ∧ G.t e = y) ∨ (G.s e = y ∧ G.t e = x))
            a b →
          Relation.ReflTransGen
            (fun x y : Fin G'.n =>
              ∃ e : Fin G'.m, (G'.s e = x ∧ G'.t e = y) ∨ (G'.s e = y ∧ G'.t e = x))
            (q a) (q b) := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
          · by_cases he : e = e₀
            · subst he; rw [hqst] at ih; exact ih
            · refine Relation.ReflTransGen.tail ih ⟨eE ⟨e, he⟩, Or.inl ?_⟩
              exact hst ⟨e, he⟩
          · by_cases he : e = e₀
            · subst he; rw [← hqst] at ih; exact ih
            · refine Relation.ReflTransGen.tail ih ⟨eE ⟨e, he⟩, Or.inr ?_⟩
              exact hst ⟨e, he⟩
      exact hmap u v hpath
    have hstab' : ∀ y : Fin G'.n, 2 < 2 * G'.w y + G'.deg y := by
      intro y
      by_cases hy : y = q (G.s e₀)
      · subst hy
        have hq_iff : ∀ z : Fin G.n, q z = q (G.s e₀) ↔ z = G.s e₀ ∨ z = G.t e₀ := by
          intro z
          constructor
          · intro hz
            rcases hqfib z (G.s e₀) hz with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · rfl
            · exact hqst.symm
        have hs_split :
            (Finset.univ.filter (fun j : Fin G'.m => G'.s j = q (G.s e₀))).card =
              (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.s e = G.s e₀)).card +
                (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.s e = G.t e₀)).card := by
          rw [card_filter_equiv eE q G.s G'.s (fun e => (hst e).1) (q (G.s e₀))]
          have hdisj : Disjoint
              (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.s e = G.s e₀))
              (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.s e = G.t e₀)) := by
            rw [Finset.disjoint_filter]
            intro e _ h1 h2
            exact hne (h1.2.symm.trans h2.2)
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hq_iff]
          tauto
        have ht_split :
            (Finset.univ.filter (fun j : Fin G'.m => G'.t j = q (G.s e₀))).card =
              (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.t e = G.s e₀)).card +
                (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.t e = G.t e₀)).card := by
          rw [card_filter_equiv eE q G.t G'.t (fun e => (hst e).2) (q (G.s e₀))]
          have hdisj : Disjoint
              (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.t e = G.s e₀))
              (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.t e = G.t e₀)) := by
            rw [Finset.disjoint_filter]
            intro e _ h1 h2
            exact hne (h1.2.symm.trans h2.2)
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hq_iff]
          tauto
        have hss := card_filter_erase e₀ (fun e : Fin G.m => G.s e = G.s e₀)
        have hst1 := card_filter_erase e₀ (fun e : Fin G.m => G.s e = G.t e₀)
        have hts1 := card_filter_erase e₀ (fun e : Fin G.m => G.t e = G.s e₀)
        have htt := card_filter_erase e₀ (fun e : Fin G.m => G.t e = G.t e₀)
        rw [if_pos rfl] at hss htt
        rw [if_neg hne] at hst1
        rw [if_neg hne.symm] at hts1
        have hdeg_y : G'.deg (q (G.s e₀)) =
            (Finset.univ.filter (fun j : Fin G'.m => G'.s j = q (G.s e₀))).card +
              (Finset.univ.filter (fun j : Fin G'.m => G'.t j = q (G.s e₀))).card := rfl
        have hdeg_s : G.deg (G.s e₀) =
            (Finset.univ.filter (fun e : Fin G.m => G.s e = G.s e₀)).card +
              (Finset.univ.filter (fun e : Fin G.m => G.t e = G.s e₀)).card := rfl
        have hdeg_t : G.deg (G.t e₀) =
            (Finset.univ.filter (fun e : Fin G.m => G.s e = G.t e₀)).card +
              (Finset.univ.filter (fun e : Fin G.m => G.t e = G.t e₀)).card := rfl
        have h1 := hstab (G.s e₀)
        have h2 := hstab (G.t e₀)
        omega
      · obtain ⟨v, rfl⟩ := hsurj y
        have hvs : v ≠ G.s e₀ := fun h => hy (by rw [h])
        have hvt : v ≠ G.t e₀ := fun h => hy (by rw [h, ← hqst])
        have hq_iff : ∀ z : Fin G.n, q z = q v ↔ z = v := by
          intro z
          constructor
          · intro hz
            rcases hqfib z v hz with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · rfl
            · exact absurd rfl hvt
            · exact absurd rfl hvs
          · rintro rfl; rfl
        have hs_eq : (Finset.univ.filter (fun j : Fin G'.m => G'.s j = q v)).card =
            (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.s e = v)).card := by
          rw [card_filter_equiv eE q G.s G'.s (fun e => (hst e).1) (q v)]
          congr 1; ext e; simp [hq_iff]
        have ht_eq : (Finset.univ.filter (fun j : Fin G'.m => G'.t j = q v)).card =
            (Finset.univ.filter (fun e : Fin G.m => e ≠ e₀ ∧ G.t e = v)).card := by
          rw [card_filter_equiv eE q G.t G'.t (fun e => (hst e).2) (q v)]
          congr 1; ext e; simp [hq_iff]
        have hcs := card_filter_erase e₀ (fun e : Fin G.m => G.s e = v)
        have hct := card_filter_erase e₀ (fun e : Fin G.m => G.t e = v)
        rw [if_neg hvs.symm] at hcs
        rw [if_neg hvt.symm] at hct
        have hdeg_qv : G'.deg (q v) =
            (Finset.univ.filter (fun j : Fin G'.m => G'.s j = q v)).card +
              (Finset.univ.filter (fun j : Fin G'.m => G'.t j = q v)).card := rfl
        have hdeg_v : G.deg v =
            (Finset.univ.filter (fun e : Fin G.m => G.s e = v)).card +
              (Finset.univ.filter (fun e : Fin G.m => G.t e = v)).card := rfl
        have hw_qv := hwo v hvs hvt
        have hst_v := hstab v
        omega
    exact ⟨⟨hn'_pos, hconn', hgen', hstab'⟩, hm'⟩

private lemma contractsTo_noRational (G G' : DualGraph)
    (hc : G.ContractsTo G') (hnr : ∀ v : Fin G.n, 1 ≤ G.w v) :
    ∀ v : Fin G'.n, 1 ≤ G'.w v := by
  rcases hc with ⟨e₀, (⟨_, eV, _, _, hw⟩ | ⟨_, q, _, hsurj, hqst, _, _, hws, hwo⟩)⟩
  · intro y
    have h := hw (eV.symm y)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    have hv := hnr (eV.symm y)
    split_ifs <;> omega
  · intro y
    obtain ⟨v, rfl⟩ := hsurj y
    by_cases hvs : v = G.s e₀
    · subst hvs
      rw [hws]
      have h1 := hnr (G.s e₀)
      have h2 := hnr (G.t e₀)
      omega
    · by_cases hvt : v = G.t e₀
      · subst hvt
        rw [← hqst, hws]
        have h1 := hnr (G.s e₀)
        have h2 := hnr (G.t e₀)
        omega
      · rw [hwo v hvs hvt]
        exact hnr v

theorem OMA.solution : type_of% @OMA.S_mo_312399.main := by
  intro g hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Finiteness / sharp bounds |V| ≤ 2g - 2 and |E| ≤ 3g - 3
    intro G hG
    exact stable_bounds g hg G hG
  · -- Part 2: Existence and stability preservation of edge contraction
    intro G hG
    refine ⟨fun e₀ => exists_contractsAt G e₀, fun G' hc => contractsTo_preserves g G G' hG hc⟩
  · -- Part 3: Openness of M_g^{nr} under arbitrary sequences of edge contractions
    intro G G' _hG hpath hnr
    induction hpath with
    | refl => exact hnr
    | tail _ hstep ih => exact contractsTo_noRational _ _ hstep ih
  · -- Part 4a: Every stratum with a rational component has codimension |E| ≥ 2
    intro G hG ⟨v, hv⟩
    have hstab := hG.2.2.2 v
    have hdeg_le : G.deg v ≤ ∑ u : Fin G.n, G.deg u :=
      finset_single_le_sum Finset.univ G.deg (Finset.mem_univ v)
    rw [sum_deg] at hdeg_le
    omega
  · -- Part 4b: Sharpness — codimension 2 with a rational component is attained for every g ≥ 2
    let G : DualGraph :=
      ⟨2, 2, fun _ => 0, fun e => if e = 0 then 0 else 1, fun v => if v = 0 then 0 else g - 1⟩
    refine ⟨G, ⟨Nat.zero_lt_two, ?_, ?_, ?_⟩, rfl, ⟨0, rfl⟩⟩
    · intro u v
      have h01 : Relation.ReflTransGen
          (fun x y : Fin 2 =>
            ∃ e : Fin 2, (G.s e = x ∧ G.t e = y) ∨ (G.s e = y ∧ G.t e = x))
          0 1 :=
        Relation.ReflTransGen.single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      have h10 : Relation.ReflTransGen
          (fun x y : Fin 2 =>
            ∃ e : Fin 2, (G.s e = x ∧ G.t e = y) ∨ (G.s e = y ∧ G.t e = x))
          1 0 :=
        Relation.ReflTransGen.single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
      match u, v with
      | ⟨0, _⟩, ⟨0, _⟩ => exact Relation.ReflTransGen.refl
      | ⟨0, _⟩, ⟨1, _⟩ => exact h01
      | ⟨1, _⟩, ⟨0, _⟩ => exact h10
      | ⟨1, _⟩, ⟨1, _⟩ => exact Relation.ReflTransGen.refl
    · simp [G, Fin.sum_univ_two]
      omega
    · intro v
      match v with
      | ⟨0, _⟩ =>
        have hdeg0 : G.deg ⟨0, Nat.zero_lt_two⟩ = 3 := by
          simp [DualGraph.deg, G, Finset.card_filter]
        change 2 < 2 * 0 + G.deg ⟨0, Nat.zero_lt_two⟩
        omega
      | ⟨1, _⟩ =>
        have hdeg1 : G.deg ⟨1, Nat.one_lt_two⟩ = 1 := by
          simp [DualGraph.deg, G, Finset.card_filter, Fin.sum_univ_two]
        change 2 < 2 * (g - 1) + G.deg ⟨1, Nat.one_lt_two⟩
        omega
  · -- Part 4c: Nonemptiness of M_g^{nr} (smooth stratum |E| = 0)
    let G : DualGraph := ⟨1, 0, Fin.elim0, Fin.elim0, fun _ => g⟩
    refine ⟨G, ⟨Nat.zero_lt_one, ?_, ?_, ?_⟩, rfl, ?_⟩
    · intro u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      exact Relation.ReflTransGen.refl
    · simp only [G, Fin.sum_univ_one]
      omega
    · intro v
      have hdeg0 : G.deg v = 0 := by
        simp [DualGraph.deg, G]
      change 2 < 2 * g + G.deg v
      omega
    · intro v
      change 1 ≤ g
      omega
