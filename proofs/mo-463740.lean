import OMAStatements.S_mo_463740

open OMA.S_mo_463740

private lemma barFace_lt {G : Type} [Group G] {n : ℕ} (i : Fin (n + 2))
    (g : Fin (n + 1) → G) (k : Fin n) (h : (k : ℕ) + 1 < (i : ℕ)) :
    barFace i g k = g ⟨(k : ℕ), by omega⟩ := by
  dsimp only [barFace]
  simp only [h, ↓reduceDIte]

private lemma barFace_eq {G : Type} [Group G] {n : ℕ} (i : Fin (n + 2))
    (g : Fin (n + 1) → G) (k : Fin n) (h : (k : ℕ) + 1 = (i : ℕ)) :
    barFace i g k = g ⟨(k : ℕ), by omega⟩ * g ⟨(k : ℕ) + 1, by omega⟩ := by
  dsimp only [barFace]
  have hnotlt : ¬ ((k : ℕ) + 1 < (i : ℕ)) := by omega
  simp only [hnotlt, ↓reduceDIte]
  simp only [h, ↓reduceDIte]

private lemma barFace_gt {G : Type} [Group G] {n : ℕ} (i : Fin (n + 2))
    (g : Fin (n + 1) → G) (k : Fin n) (h : (i : ℕ) ≤ (k : ℕ)) :
    barFace i g k = g ⟨(k : ℕ) + 1, by omega⟩ := by
  dsimp only [barFace]
  have hnotlt : ¬ ((k : ℕ) + 1 < (i : ℕ)) := by omega
  have hne : ¬ ((k : ℕ) + 1 = (i : ℕ)) := by omega
  simp only [hnotlt, hne, ↓reduceDIte]

private lemma barFace_isDeltaSet {G : Type} [Group G] :
    IsDeltaSet (X := fun n => Fin n → G) (@barFace G _) := by
  intro n i j hij g
  funext k
  by_cases h1 : (k : ℕ) + 1 < (i : ℕ)
  · rw [barFace_lt i _ k h1, barFace_lt j _ _ (by dsimp; omega),
      barFace_lt ⟨(j : ℕ) - 1, by omega⟩ _ k (by dsimp; omega),
      barFace_lt ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega)]
  · by_cases h2 : (k : ℕ) + 1 = (i : ℕ)
    · rw [barFace_eq i _ k h2, barFace_lt j _ _ (by dsimp; omega)]
      by_cases h3 : (k : ℕ) + 2 < (j : ℕ)
      · rw [barFace_lt j _ _ (by dsimp; omega),
          barFace_lt ⟨(j : ℕ) - 1, by omega⟩ _ k (by dsimp; omega),
          barFace_eq ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega)]
      · have h3eq : (k : ℕ) + 2 = (j : ℕ) := by omega
        rw [barFace_eq j _ _ (by dsimp; omega),
          barFace_eq ⟨(j : ℕ) - 1, by omega⟩ _ k (by dsimp; omega),
          barFace_eq ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega),
          barFace_gt ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega),
          mul_assoc]
    · have hik : (i : ℕ) ≤ (k : ℕ) := by omega
      rw [barFace_gt i _ k hik]
      by_cases h3 : (k : ℕ) + 2 < (j : ℕ)
      · rw [barFace_lt j _ _ (by dsimp; omega),
          barFace_lt ⟨(j : ℕ) - 1, by omega⟩ _ k (by dsimp; omega),
          barFace_gt ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega)]
      · by_cases h4 : (k : ℕ) + 2 = (j : ℕ)
        · rw [barFace_eq j _ _ (by dsimp; omega),
            barFace_eq ⟨(j : ℕ) - 1, by omega⟩ _ k (by dsimp; omega),
            barFace_gt ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega),
            barFace_gt ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega)]
        · rw [barFace_gt j _ _ (by dsimp; omega),
            barFace_gt ⟨(j : ℕ) - 1, by omega⟩ _ k (by dsimp; omega),
            barFace_gt ⟨(i : ℕ), by omega⟩ _ _ (by dsimp; omega)]

private lemma spineEdge_succ_zero {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    {n : ℕ} (σ : X (n + 2)) :
    spineEdge d σ ⟨0, by omega⟩ =
      spineEdge d (d ⟨n + 2, by omega⟩ σ) ⟨0, by omega⟩ := rfl

private lemma spineEdge_succ_pos {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    {n : ℕ} (σ : X (n + 2)) (k : Fin (n + 2)) (hk : (k : ℕ) ≠ 0) :
    spineEdge d σ k =
      spineEdge d (d ⟨0, by omega⟩ σ) ⟨(k : ℕ) - 1, by omega⟩ := by
  dsimp only [spineEdge]
  simp only [hk, ↓reduceDIte]

private lemma spineEdge_face_lt {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) :
    ∀ {n : ℕ} (σ : X (n + 2)) (i : Fin (n + 3)) (k : Fin (n + 1)),
      (k : ℕ) + 1 < (i : ℕ) →
      spineEdge d (d i σ) k = spineEdge d σ ⟨(k : ℕ), by omega⟩
  | 0, σ, i, k, hik => by
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi : i = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, hi]
      rfl
  | n + 1, σ, i, k, hik => by
      by_cases hk0 : (k : ℕ) = 0
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        have hk_eq' : (⟨(k : ℕ), by omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_eq', hk_eq]
        by_cases hilast : (i : ℕ) = n + 3
        · have hi_eq : i = ⟨n + 3, by omega⟩ := Fin.ext hilast
          rw [hi_eq]; rfl
        · rw [spineEdge_succ_zero]
          have hface : d ⟨n + 2, by omega⟩ (d i σ) =
              d ⟨(i : ℕ), by omega⟩ (d ⟨n + 3, by omega⟩ σ) := by
            have h := hX (n + 1) ⟨(i : ℕ), by omega⟩ ⟨n + 3, by omega⟩ (by dsimp; omega) σ
            have hi_id : (⟨(i : ℕ), by omega⟩ : Fin (n + 4)) = i := Fin.ext rfl
            rw [hi_id] at h
            exact h.symm
          rw [hface]
          have ih := spineEdge_face_lt d hX (d ⟨n + 3, by omega⟩ σ)
            ⟨(i : ℕ), by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)
          rw [ih]; rfl
      · have hi_pos : 0 < (i : ℕ) := by omega
        rw [spineEdge_succ_pos d (d i σ) k hk0]
        have hface : d ⟨0, by omega⟩ (d i σ) =
            d ⟨(i : ℕ) - 1, by omega⟩ (d ⟨0, by omega⟩ σ) :=
          hX (n + 1) ⟨0, by omega⟩ i hi_pos σ
        rw [hface]
        have ih := spineEdge_face_lt d hX (d ⟨0, by omega⟩ σ)
          ⟨(i : ℕ) - 1, by omega⟩ ⟨(k : ℕ) - 1, by omega⟩ (by dsimp; omega)
        rw [ih, spineEdge_succ_pos d σ ⟨(k : ℕ), by omega⟩ hk0]

private lemma spineEdge_face_gt {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) :
    ∀ {n : ℕ} (σ : X (n + 2)) (i : Fin (n + 3)) (k : Fin (n + 1)),
      (i : ℕ) ≤ (k : ℕ) →
      spineEdge d (d i σ) k = spineEdge d σ ⟨(k : ℕ) + 1, by omega⟩
  | 0, σ, i, k, hik => by
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, hi]
      rfl
  | n + 1, σ, i, k, hik => by
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, spineEdge_succ_pos d σ ⟨(k : ℕ) + 1, by omega⟩ (by dsimp; omega)]
        have hfin : (⟨(k : ℕ) + 1 - 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext (by dsimp)
        rw [hfin]
      · have hk_ne : (k : ℕ) ≠ 0 := by omega
        rw [spineEdge_succ_pos d (d i σ) k hk_ne]
        have hface : d ⟨0, by omega⟩ (d i σ) =
            d ⟨(i : ℕ) - 1, by omega⟩ (d ⟨0, by omega⟩ σ) :=
          hX (n + 1) ⟨0, by omega⟩ i (by dsimp; omega) σ
        rw [hface]
        have ih := spineEdge_face_gt d hX (d ⟨0, by omega⟩ σ)
          ⟨(i : ℕ) - 1, by omega⟩ ⟨(k : ℕ) - 1, by omega⟩ (by dsimp; omega)
        rw [ih, spineEdge_succ_pos d σ ⟨(k : ℕ) + 1, by omega⟩ (by dsimp; omega)]
        have hfin : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (n + 2)) =
            ⟨(k : ℕ) + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]

private lemma spineEdge_face_eq {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) :
    ∀ {n : ℕ} (σ : X (n + 2)) (i : Fin (n + 3)) (k : Fin (n + 1)),
      (k : ℕ) + 1 = (i : ℕ) →
      ∃ τ : X 2,
        d ⟨2, by omega⟩ τ = spineEdge d σ ⟨(k : ℕ), by omega⟩ ∧
        d ⟨0, by omega⟩ τ = spineEdge d σ ⟨(k : ℕ) + 1, by omega⟩ ∧
        d ⟨1, by omega⟩ τ = spineEdge d (d i σ) k
  | 0, σ, i, k, hik => by
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, hi]
      exact ⟨σ, rfl, rfl, rfl⟩
  | n + 1, σ, i, k, hik => by
      by_cases hk0 : (k : ℕ) = 0
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        have hi_eq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hk_eq' : (⟨(k : ℕ), by omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext hk0
        have hk1_eq : (⟨(k : ℕ) + 1, by omega⟩ : Fin (n + 3)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have ih := spineEdge_face_eq d hX (d ⟨n + 3, by omega⟩ σ)
          ⟨1, by omega⟩ ⟨0, by omega⟩ rfl
        rcases ih with ⟨τ, h2, h0, h1⟩
        refine ⟨τ, ?_, ?_, ?_⟩
        · rw [hk_eq', h2]; rfl
        · rw [hk1_eq, h0]
          exact spineEdge_face_lt d hX σ ⟨n + 3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
        · rw [hi_eq, hk_eq, h1, spineEdge_succ_zero]
          have hface : d ⟨n + 2, by omega⟩ (d ⟨1, by omega⟩ σ) =
              d ⟨1, by omega⟩ (d ⟨n + 3, by omega⟩ σ) := by
            have h := hX (n + 1) ⟨1, by omega⟩ ⟨n + 3, by omega⟩ (by dsimp; omega) σ
            exact h.symm
          rw [hface]
      · have hi_pos : 0 < (i : ℕ) := by omega
        have ih := spineEdge_face_eq d hX (d ⟨0, by omega⟩ σ)
          ⟨(i : ℕ) - 1, by omega⟩ ⟨(k : ℕ) - 1, by omega⟩ (by dsimp; omega)
        rcases ih with ⟨τ, h2, h0, h1⟩
        refine ⟨τ, ?_, ?_, ?_⟩
        · rw [h2, spineEdge_succ_pos d σ ⟨(k : ℕ), by omega⟩ hk0]
        · rw [h0, spineEdge_succ_pos d σ ⟨(k : ℕ) + 1, by omega⟩ (by dsimp; omega)]
          have hfin : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (n + 2)) =
              ⟨(k : ℕ) + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
        · rw [h1, spineEdge_succ_pos d (d i σ) k hk0]
          have hface : d ⟨0, by omega⟩ (d i σ) =
              d ⟨(i : ℕ) - 1, by omega⟩ (d ⟨0, by omega⟩ σ) :=
            hX (n + 1) ⟨0, by omega⟩ i hi_pos σ
          rw [hface]

private lemma classifyingMap_isDeltaMap {X : ℕ → Type} {G : Type} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) (c : X 1 → G) (hc : IsOneCocycle d c) :
    IsDeltaMap (Y := fun n => Fin n → G) d barFace
      (fun _ σ k => c (spineEdge d σ k)) := by
  intro n i σ
  cases n with
  | zero =>
      funext k
      exact Fin.elim0 k
  | succ m =>
      funext k
      dsimp only [barFace]
      split
      · rename_i hlt
        rw [spineEdge_face_lt d hX σ i k hlt]
      · rename_i hnotlt
        split
        · rename_i heq
          rcases spineEdge_face_eq d hX σ i k heq with ⟨τ, h2, h0, h1⟩
          rw [← h1, ← h2, ← h0, hc τ]
        · rename_i hne
          rw [spineEdge_face_gt d hX σ i k (by omega)]

private lemma isDeltaMap_eq_spine {X : ℕ → Type} {G : Type} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (f : ∀ n : ℕ, X n → (Fin n → G))
    (hf : IsDeltaMap (Y := fun n => Fin n → G) d barFace f) :
    ∀ (n : ℕ) (σ : X n) (k : Fin n),
      f n σ k = f 1 (spineEdge d σ k) ⟨0, by omega⟩
  | 0, _, k => Fin.elim0 k
  | 1, σ, k => by
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk]
      rfl
  | n + 2, σ, k => by
      by_cases hk0 : (k : ℕ) = 0
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_eq]
        have hstep := congrFun (hf (n + 1) ⟨n + 2, by omega⟩ σ) ⟨0, by omega⟩
        dsimp only at hstep
        rw [barFace_lt (n := n + 1) ⟨n + 2, by omega⟩ _ ⟨0, by omega⟩ (by dsimp; omega)] at hstep
        rw [← hstep, isDeltaMap_eq_spine d f hf (n + 1) (d ⟨n + 2, by omega⟩ σ) ⟨0, by omega⟩]
        rfl
      · have hstep := congrFun (hf (n + 1) ⟨0, by omega⟩ σ) ⟨(k : ℕ) - 1, by omega⟩
        dsimp only at hstep
        rw [barFace_gt (n := n + 1) ⟨0, by omega⟩ _ ⟨(k : ℕ) - 1, by omega⟩ (by dsimp; omega)] at hstep
        have hfin : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext (by dsimp; omega)
        rw [hfin] at hstep
        rw [← hstep, isDeltaMap_eq_spine d f hf (n + 1) (d ⟨0, by omega⟩ σ) ⟨(k : ℕ) - 1, by omega⟩,
          spineEdge_succ_pos d σ k hk0]

private lemma pullbackFace_isDeltaSet {X : ℕ → Type} {G : Type} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) (c : X 1 → G) (hc : IsOneCocycle d c) :
    IsDeltaSet (X := fun n => X n × G) (pullbackFace d c) := by
  intro n i j hij p
  rcases p with ⟨σ, h⟩
  dsimp only [pullbackFace]
  by_cases hi0 : (i : ℕ) = 0
  · have hj_ne : (j : ℕ) ≠ 0 := by omega
    simp only [hi0, hj_ne, ↓reduceIte]
    by_cases hj1 : (j : ℕ) = 1
    · have hj1' : (j : ℕ) - 1 = 0 := by omega
      simp only [hj1', ↓reduceIte]
      have hfst := hX n i j hij σ
      simp only [hi0, hj1'] at hfst
      refine Prod.ext hfst ?_
      dsimp only
      rcases spineEdge_face_eq d hX σ j ⟨0, by omega⟩ (by dsimp; omega) with ⟨τ, h2, h0, h1⟩
      have hgt := spineEdge_face_gt d hX σ ⟨0, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)
      rw [hgt, ← h1, ← h2, ← h0, ← hc τ, mul_assoc]
    · have hj1' : (j : ℕ) - 1 ≠ 0 := by omega
      simp only [hj1', ↓reduceIte]
      have hfst := hX n i j hij σ
      simp only [hi0] at hfst
      refine Prod.ext hfst ?_
      dsimp only
      have hlt := spineEdge_face_lt d hX σ j ⟨0, by omega⟩ (by dsimp; omega)
      rw [hlt]
  · have hj_ne : (j : ℕ) ≠ 0 := by omega
    have hj1' : (j : ℕ) - 1 ≠ 0 := by omega
    simp only [hi0, hj_ne, hj1', ↓reduceIte]
    exact Prod.ext (hX n i j hij σ) rfl

private def initVertex {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) :
    ∀ {n : ℕ}, X n → X 0
  | 0, v => v
  | n + 1, σ => initVertex d (d ⟨n + 1, by omega⟩ σ)

private lemma initVertex_succ {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    {n : ℕ} (σ : X (n + 1)) :
    initVertex d σ = initVertex d (d ⟨n + 1, by omega⟩ σ) := rfl

private lemma initVertex_face_pos {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) :
    ∀ {n : ℕ} (i : Fin (n + 2)) (_ : 0 < (i : ℕ)) (σ : X (n + 1)),
      initVertex d (d i σ) = initVertex d σ
  | 0, i, hi, σ => by
      have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi1]
      rfl
  | n + 1, i, hi, σ => by
      by_cases hilast : (i : ℕ) = n + 2
      · have hi_eq : i = ⟨n + 2, by omega⟩ := Fin.ext hilast
        rw [hi_eq]
        rfl
      · rw [initVertex_succ]
        have hface : d ⟨n + 1, by omega⟩ (d i σ) =
            d ⟨(i : ℕ), by omega⟩ (d ⟨n + 2, by omega⟩ σ) := by
          have h := hX n ⟨(i : ℕ), by omega⟩ ⟨n + 2, by omega⟩ (by dsimp; omega) σ
          have hi_id : (⟨(i : ℕ), by omega⟩ : Fin (n + 3)) = i := Fin.ext rfl
          rw [hi_id] at h
          exact h.symm
        rw [hface]
        exact initVertex_face_pos d hX (n := n) ⟨(i : ℕ), by omega⟩ hi (d (n := n + 1) ⟨n + 2, by omega⟩ σ)

private lemma initVertex_face_zero {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) :
    ∀ {n : ℕ} (σ : X (n + 1)),
      initVertex d (d ⟨0, by omega⟩ σ) = d ⟨0, by omega⟩ (spineEdge d σ ⟨0, by omega⟩)
  | 0, σ => rfl
  | n + 1, σ => by
      rw [initVertex_succ]
      have hface : d ⟨n + 1, by omega⟩ (d (n := n + 1) ⟨0, by omega⟩ σ) =
          d ⟨0, by omega⟩ (d (n := n + 1) ⟨n + 2, by omega⟩ σ) := by
        have h := hX n ⟨0, by omega⟩ ⟨n + 2, by omega⟩ (by dsimp; omega) σ
        exact h.symm
      rw [hface, initVertex_face_zero d hX (d (n := n + 1) ⟨n + 2, by omega⟩ σ)]
      rfl

private lemma initVertex_eq_d1_spineEdge {X : ℕ → Type}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) :
    ∀ {n : ℕ} (σ : X (n + 1)),
      initVertex d σ = d ⟨1, by omega⟩ (spineEdge d σ ⟨0, by omega⟩)
  | 0, _ => rfl
  | n + 1, σ => initVertex_eq_d1_spineEdge d (d (n := n + 1) ⟨n + 2, by omega⟩ σ)

private lemma gauge_iso_iff {X : ℕ → Type} {G : Type} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) (c₁ c₂ : X 1 → G) :
    AreCohomologous d c₁ c₂ ↔ ∃ Φ, IsPrincipalBundleIso d c₁ c₂ Φ := by
  constructor
  · rintro ⟨α, hα⟩
    let Φ : ∀ n : ℕ, X n × G → X n × G := fun _ p => (p.1, p.2 * α (initVertex d p.1))
    let Ψ : ∀ n : ℕ, X n × G → X n × G := fun _ p => (p.1, p.2 * (α (initVertex d p.1))⁻¹)
    refine ⟨Φ, ?_, fun _ _ _ => rfl, fun _ _ g h => by simp [Φ, mul_assoc],
      Ψ, ?_, fun _ _ _ => rfl, fun _ _ g h => by simp [Ψ, mul_assoc],
      fun _ p => by simp [Φ, Ψ, mul_assoc], fun _ p => by simp [Φ, Ψ, mul_assoc]⟩
    · intro n i p
      rcases p with ⟨σ, h⟩
      dsimp only [Φ, pullbackFace]
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp only [↓reduceIte, hi_eq]
        refine Prod.ext rfl ?_
        rw [initVertex_face_zero d hX σ, initVertex_eq_d1_spineEdge d σ,
          hα (spineEdge d σ ⟨0, by omega⟩)]
        simp only [mul_assoc, mul_inv_cancel_left]
      · simp only [hi0, ↓reduceIte]
        rw [initVertex_face_pos d hX i (by omega) σ]
    · intro n i p
      rcases p with ⟨σ, h⟩
      dsimp only [Ψ, pullbackFace]
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp only [↓reduceIte, hi_eq]
        refine Prod.ext rfl ?_
        rw [initVertex_face_zero d hX σ, initVertex_eq_d1_spineEdge d σ,
          hα (spineEdge d σ ⟨0, by omega⟩)]
        simp only [mul_assoc, mul_inv_cancel, mul_one]
      · simp only [hi0, ↓reduceIte]
        rw [initVertex_face_pos d hX i (by omega) σ]
  · rintro ⟨Φ, hmap, hbase, heq, _⟩
    refine ⟨fun v => (Φ 0 (v, 1)).2, fun e => ?_⟩
    have h1 := congrArg Prod.snd (hmap 0 ⟨1, by omega⟩ (e, 1))
    dsimp only [pullbackFace] at h1
    simp only [Nat.one_ne_zero, ↓reduceIte] at h1
    have h0 := congrArg Prod.snd (hmap 0 ⟨0, by omega⟩ (e, 1))
    dsimp only [pullbackFace, spineEdge] at h0
    simp only [↓reduceIte, one_mul, hbase] at h0
    have h_eq0 := congrArg Prod.snd (heq 0 (d ⟨0, by omega⟩ e) (c₁ e) 1)
    simp only [mul_one] at h_eq0
    have h_main : (Φ 0 (d ⟨1, by omega⟩ e, 1)).2 * c₂ e =
        c₁ e * (Φ 0 (d ⟨0, by omega⟩ e, 1)).2 := by
      rw [h1, ← h0, h_eq0]
    have h_inv := congrArg (fun x => ((Φ 0 (d ⟨1, by omega⟩ e, 1)).2)⁻¹ * x) h_main
    rw [← mul_assoc, inv_mul_cancel, one_mul, ← mul_assoc] at h_inv
    exact h_inv

private lemma cocycle_of_cohomologous {X : ℕ → Type} {G : Type} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (hX : IsDeltaSet d) (c₁ c₂ : X 1 → G)
    (hc₁ : IsOneCocycle d c₁) (hcoh : AreCohomologous d c₁ c₂) :
    IsOneCocycle d c₂ := by
  rcases hcoh with ⟨α, hα⟩
  intro τ
  rw [hα (d ⟨2, by omega⟩ τ), hα (d ⟨0, by omega⟩ τ), hα (d ⟨1, by omega⟩ τ)]
  dsimp only
  have h01 : d ⟨0, by omega⟩ (d ⟨1, by omega⟩ τ) = d ⟨0, by omega⟩ (d ⟨0, by omega⟩ τ) :=
    hX 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) τ
  have h02 : d ⟨0, by omega⟩ (d ⟨2, by omega⟩ τ) = d ⟨1, by omega⟩ (d ⟨0, by omega⟩ τ) :=
    hX 0 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) τ
  have h12 : d ⟨1, by omega⟩ (d ⟨2, by omega⟩ τ) = d ⟨1, by omega⟩ (d ⟨1, by omega⟩ τ) :=
    hX 0 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) τ
  rw [h02, h12, ← h01]
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc (c₁ (d ⟨2, by omega⟩ τ)), hc₁ τ]

theorem OMA.solution : type_of% @OMA.S_mo_463740.main := by
  intro X G _ d hX
  refine ⟨barFace_isDeltaSet, ?_, ?_, pullbackFace_isDeltaSet d hX, ?_,
    cocycle_of_cohomologous d hX, ?_⟩
  · intro c
    constructor
    · intro hc
      exact ⟨fun _ σ k => c (spineEdge d σ k),
        classifyingMap_isDeltaMap d hX c hc, fun _ => rfl⟩
    · rintro ⟨f, hf, h1⟩ τ
      have h_d2 : f 1 (d ⟨2, by omega⟩ τ) ⟨0, by omega⟩ = f 2 τ ⟨0, by omega⟩ := by
        have h := congrFun (hf 1 ⟨2, by omega⟩ τ) ⟨0, by omega⟩
        dsimp only at h
        rw [barFace_lt (n := 1) ⟨2, by omega⟩ _ ⟨0, by omega⟩ (by decide)] at h
        exact h
      have h_d0 : f 1 (d ⟨0, by omega⟩ τ) ⟨0, by omega⟩ = f 2 τ ⟨1, by omega⟩ := by
        have h := congrFun (hf 1 ⟨0, by omega⟩ τ) ⟨0, by omega⟩
        dsimp only at h
        rw [barFace_gt (n := 1) ⟨0, by omega⟩ _ ⟨0, by omega⟩ (by decide)] at h
        exact h
      have h_d1 : f 1 (d ⟨1, by omega⟩ τ) ⟨0, by omega⟩ =
          f 2 τ ⟨0, by omega⟩ * f 2 τ ⟨1, by omega⟩ := by
        have h := congrFun (hf 1 ⟨1, by omega⟩ τ) ⟨0, by omega⟩
        dsimp only at h
        rw [barFace_eq (n := 1) ⟨1, by omega⟩ _ ⟨0, by omega⟩ (by decide)] at h
        exact h
      rw [← h1 (d ⟨2, by omega⟩ τ), ← h1 (d ⟨0, by omega⟩ τ), ← h1 (d ⟨1, by omega⟩ τ),
        h_d2, h_d0, h_d1]
  · intro f₁ f₂ hf₁ hf₂ hagree n σ
    funext k
    rw [isDeltaMap_eq_spine d f₁ hf₁ n σ k, isDeltaMap_eq_spine d f₂ hf₂ n σ k,
      hagree (spineEdge d σ k)]
  · intro c₁ c₂ _ _
    exact gauge_iso_iff d hX c₁ c₂
  · intro v₀ hsub c₁ c₂ _ _
    rw [← gauge_iso_iff d hX c₁ c₂]
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨α v₀, fun e => ?_⟩
      rw [hα e]; dsimp only; rw [hsub (d ⟨1, by omega⟩ e) v₀, hsub (d ⟨0, by omega⟩ e) v₀]
    · rintro ⟨g, hg⟩
      exact ⟨fun _ => g, hg⟩
