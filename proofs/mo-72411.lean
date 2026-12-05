import OMAStatements.S_mo_72411

/-!
# Proof of the Ramsey-type bound on 2-colored cliques (`mo-72411`)

We prove the Erdős–Szekeres bound `R(i + 1, j + 1) ≤ (i + j).choose i` by
induction on `i + j`, yielding `count i j n = 0` for all `n ≥ R`. Bounding the
number of simple graphs on `Fin m` by `2 ^ m.choose 2` via upper-triangular
indicators then bounds the finite sum over `n < R - 1`.
-/

namespace OMA.P_mo_72411

open scoped Classical

private lemma isNClique_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.IsNClique 1 ({v} : Finset (Fin n)) := by
  refine ⟨?_, Finset.card_singleton v⟩
  intro x hx y hy hxy
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact (hxy (hx.trans hy.symm)).elim

private lemma ramsey_aux :
    ∀ k : ℕ, ∀ i j : ℕ, i + j = k → ∀ n : ℕ, (i + j).choose i ≤ n →
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree (i + 1) ∧ Gᶜ.CliqueFree (j + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i j hij n hn G hfree
    cases i with
    | zero =>
      have hn1 : 1 ≤ n := by simpa using hn
      let v₀ : Fin n := ⟨0, hn1⟩
      exact hfree.1 {v₀} (isNClique_singleton G v₀)
    | succ i' =>
      cases j with
      | zero =>
        have hn1 : 1 ≤ n := by simpa using hn
        let v₀ : Fin n := ⟨0, hn1⟩
        exact hfree.2 {v₀} (isNClique_singleton Gᶜ v₀)
      | succ j' =>
        have hchoose_pos : 1 ≤ (i' + 1 + (j' + 1)).choose (i' + 1) :=
          Nat.choose_pos (by omega)
        have hn1 : 1 ≤ n := le_trans hchoose_pos hn
        let v₀ : Fin n := ⟨0, hn1⟩
        have hchoose_eq :
            (i' + 1 + (j' + 1)).choose (i' + 1) =
              (i' + (j' + 1)).choose i' + ((i' + 1) + j').choose (i' + 1) := by
          have h1 : i' + 1 + (j' + 1) = (i' + j' + 1) + 1 := by omega
          have h2 : i' + (j' + 1) = i' + j' + 1 := by omega
          have h3 : (i' + 1) + j' = i' + j' + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        let U : Finset (Fin n) := Finset.univ.erase v₀
        let A : Finset (Fin n) := U.filter fun w => G.Adj v₀ w
        let B : Finset (Fin n) := U.filter fun w => ¬ G.Adj v₀ w
        have hU_card : U.card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
        have hdisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro w hwA hwB
          exact (Finset.mem_filter.mp hwB).2 (Finset.mem_filter.mp hwA).2
        have hunionAB : A ∪ B = U := by
          ext w
          simp only [A, B, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro h
            by_cases hadj : G.Adj v₀ w
            · exact Or.inl ⟨h, hadj⟩
            · exact Or.inr ⟨h, hadj⟩
        have hAB_sum : A.card + B.card = n - 1 := by
          rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, hU_card]
        have hsplit : (i' + (j' + 1)).choose i' ≤ A.card ∨
            ((i' + 1) + j').choose (i' + 1) ≤ B.card := by
          rw [hchoose_eq] at hn
          omega
        rcases hsplit with hA | hB
        · have hA' : (i' + (j' + 1)).choose i' ≤ Fintype.card A := by
            rwa [Fintype.card_coe]
          let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
          let f : Fin (Fintype.card A) → Fin n := fun m => (e m).1
          have hf_inj : Function.Injective f := fun a b hab =>
            e.injective (Subtype.ext hab)
          have hf_mem : ∀ m, f m ∈ A := fun m => (e m).2
          let G_A : SimpleGraph (Fin (Fintype.card A)) := G.comap f
          have hk' : i' + (j' + 1) < k := by omega
          apply ih (i' + (j' + 1)) hk' i' (j' + 1) rfl (Fintype.card A) hA' G_A
          constructor
          · intro s hs
            let s' : Finset (Fin n) := insert v₀ (s.image f)
            have hv₀_not : v₀ ∉ s.image f := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨m, _, hm⟩
              have hmA := hf_mem m
              rw [hm] at hmA
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmA).1).1 rfl
            have hs'_card : s'.card = i' + 2 := by
              rw [Finset.card_insert_of_notMem hv₀_not,
                Finset.card_image_of_injective s hf_inj, hs.card_eq]
            refine hfree.1 s' ⟨?_, hs'_card⟩
            intro x hx y hy hxy
            simp only [s', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
              Set.mem_image, Finset.mem_coe] at hx hy
            rcases hx with rfl | ⟨mx, hmx, rfl⟩
            · rcases hy with rfl | ⟨my, hmy, rfl⟩
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hf_mem my)).2
            · rcases hy with rfl | ⟨my, hmy, rfl⟩
              · exact by symm; exact (Finset.mem_filter.mp (hf_mem mx)).2
              · have hmxy : mx ≠ my := fun h => hxy (congrArg f h)
                exact hs.1 hmx hmy hmxy
          · intro t ht
            let t' : Finset (Fin n) := t.image f
            have ht'_card : t'.card = j' + 2 := by
              rw [Finset.card_image_of_injective t hf_inj, ht.card_eq]
            refine hfree.2 t' ⟨?_, ht'_card⟩
            intro x hx y hy hxy
            simp only [t', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
            rcases hx with ⟨mx, hmx, rfl⟩
            rcases hy with ⟨my, hmy, rfl⟩
            have hmxy : mx ≠ my := fun h => hxy (congrArg f h)
            have hadj := ht.1 hmx hmy hmxy
            refine ⟨hxy, ?_⟩
            intro hG
            exact hadj.2 hG
        · have hB' : ((i' + 1) + j').choose (i' + 1) ≤ Fintype.card B := by
            rwa [Fintype.card_coe]
          let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
          let f : Fin (Fintype.card B) → Fin n := fun m => (e m).1
          have hf_inj : Function.Injective f := fun a b hab =>
            e.injective (Subtype.ext hab)
          have hf_mem : ∀ m, f m ∈ B := fun m => (e m).2
          let G_B : SimpleGraph (Fin (Fintype.card B)) := G.comap f
          have hk' : (i' + 1) + j' < k := by omega
          apply ih ((i' + 1) + j') hk' (i' + 1) j' rfl (Fintype.card B) hB' G_B
          constructor
          · intro s hs
            let s' : Finset (Fin n) := s.image f
            have hs'_card : s'.card = i' + 2 := by
              rw [Finset.card_image_of_injective s hf_inj, hs.card_eq]
            refine hfree.1 s' ⟨?_, hs'_card⟩
            intro x hx y hy hxy
            simp only [s', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
            rcases hx with ⟨mx, hmx, rfl⟩
            rcases hy with ⟨my, hmy, rfl⟩
            have hmxy : mx ≠ my := fun h => hxy (congrArg f h)
            exact hs.1 hmx hmy hmxy
          · intro t ht
            let t' : Finset (Fin n) := insert v₀ (t.image f)
            have hv₀_not : v₀ ∉ t.image f := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨m, _, hm⟩
              have hmB := hf_mem m
              rw [hm] at hmB
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmB).1).1 rfl
            have ht'_card : t'.card = j' + 2 := by
              rw [Finset.card_insert_of_notMem hv₀_not,
                Finset.card_image_of_injective t hf_inj, ht.card_eq]
            refine hfree.2 t' ⟨?_, ht'_card⟩
            intro x hx y hy hxy
            simp only [t', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
              Set.mem_image, Finset.mem_coe] at hx hy
            rcases hx with rfl | ⟨mx, hmx, rfl⟩
            · rcases hy with rfl | ⟨my, hmy, rfl⟩
              · exact (hxy rfl).elim
              · exact ⟨hxy, (Finset.mem_filter.mp (hf_mem my)).2⟩
            · rcases hy with rfl | ⟨my, hmy, rfl⟩
              · exact ⟨hxy, fun h => (Finset.mem_filter.mp (hf_mem mx)).2 (by symm; exact h)⟩
              · have hmxy : mx ≠ my := fun h => hxy (congrArg f h)
                have hadj := ht.1 hmx hmy hmxy
                exact ⟨hxy, fun h => hadj.2 h⟩

private lemma card_lt_pairs (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
  let L : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  let R : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.2 < p.1
  let D : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 = p.2
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro p hp
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [L, hp], rfl⟩
  have hD : D.card = m := by
    calc D.card = (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p _
            exact Finset.mem_univ p.1
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
          · intro i _
            exact ⟨(i, i), by simp [D], rfl⟩
      _ = m := Finset.card_fin m
  have hdisjLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hpL hpR
    exact lt_asymm hpL hpR
  have hdisjLRD : Disjoint (L ∪ R) D := by
    rw [Finset.disjoint_left]
    intro p hpLR hpD
    simp only [Finset.mem_union, L, R, D, Finset.mem_filter, Finset.mem_univ, true_and] at hpLR hpD
    rcases hpLR with h | h <;> exact ne_of_lt h (by simp [hpD])
  have hunion : (L ∪ R) ∪ D = Finset.univ := by
    ext p
    simp only [Finset.mem_union, L, R, D, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsum : L.card + R.card + D.card = m * m := by
    rw [← Finset.card_union_of_disjoint hdisjLR,
      ← Finset.card_union_of_disjoint hdisjLRD, hunion, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  have hL : L.card = m * (m - 1) / 2 := by
    rw [← hLR, hD] at hsum
    cases m with
    | zero => simp_all
    | succ m' =>
      have hmul : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by ring
      rw [hmul] at hsum
      rw [Nat.add_sub_cancel]
      omega
  have heqv : {p : Fin m × Fin m // p.1 < p.2} ≃ L :=
    { toFun := fun p => ⟨p.1, by simp [L, p.2]⟩
      invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.choose_two_right, ← hL, Fintype.card_congr heqv, Fintype.card_coe]

private lemma card_simpleGraph_le (m : ℕ) :
    Nat.card (SimpleGraph (Fin m)) ≤ 2 ^ m.choose 2 := by
  let P := {p : Fin m × Fin m // p.1 < p.2}
  let Φ : SimpleGraph (Fin m) → (P → Bool) := fun G p => decide (G.Adj p.1.1 p.1.2)
  have hΦ_inj : Function.Injective Φ := by
    intro G₁ G₂ h
    ext u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hp := congrFun h ⟨(u, v), huv⟩
      simpa [Φ] using hp
    · simp
    · have hp := congrFun h ⟨(v, u), hvu⟩
      have hadj : G₁.Adj v u ↔ G₂.Adj v u := by simpa [Φ] using hp
      exact ⟨fun h1 => by symm; exact hadj.mp (by symm; exact h1),
        fun h2 => by symm; exact hadj.mpr (by symm; exact h2)⟩
  have hfin : Finite (SimpleGraph (Fin m)) := Finite.of_injective Φ hΦ_inj
  let : Fintype (SimpleGraph (Fin m)) := Fintype.ofFinite _
  have hle : Fintype.card (SimpleGraph (Fin m)) ≤ Fintype.card (P → Bool) :=
    Fintype.card_le_of_injective Φ hΦ_inj
  have hcard : Fintype.card (P → Bool) = 2 ^ m.choose 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, card_lt_pairs]
  rw [Nat.card_eq_fintype_card]
  exact hle.trans_eq hcard

private lemma solve_main :
    ∀ i j : ℕ,
      let R := (i + j).choose i
      (∀ n ≥ R, OMA.S_mo_72411.count i j n = 0) ∧
        (∑' n : ℕ, OMA.S_mo_72411.count i j (n + 1)) ≤
          ∑ n ∈ Finset.range (R - 1), 2 ^ (n + 1).choose 2 := by
  intro i j R
  have hzero : ∀ n ≥ R, OMA.S_mo_72411.count i j n = 0 := by
    intro n hn
    dsimp only [OMA.S_mo_72411.count]
    have hempty : {G : SimpleGraph (Fin n) |
        (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
          (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hG
      exact ramsey_aux (i + j) i j rfl n hn G ⟨hG.2.1, hG.2.2.2⟩
    rw [hempty, Set.ncard_empty]
  refine ⟨hzero, ?_⟩
  have hsupp : ∀ n ∉ Finset.range (R - 1), OMA.S_mo_72411.count i j (n + 1) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    exact hzero (n + 1) (by omega)
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_le_sum fun n _ => ?_
  dsimp only [OMA.S_mo_72411.count]
  exact le_trans (Set.ncard_le_ncard (Set.subset_univ _))
    (by rw [Set.ncard_univ]; exact card_simpleGraph_le (n + 1))

end OMA.P_mo_72411

theorem OMA.solution : type_of% @OMA.S_mo_72411.main :=
  OMA.P_mo_72411.solve_main
