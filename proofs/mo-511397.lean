import OMAStatements.S_mo_511397

open OMA.S_mo_511397

private def cIndEmbed {F G W : Type*} [Field F] [Group G] [AddCommGroup W] [Module F W]
    (K : Subgroup G) [DecidablePred (· ∈ K)] (σ : GroupRep F K W) (w : W) : CInd K σ where
  toFun := fun g => if h : g ∈ K then σ.act ⟨g, h⟩ w else 0
  equivariant := fun k g => by
    by_cases hg : g ∈ K
    · have hkg : (k : G) * g ∈ K := K.mul_mem k.2 hg
      rw [dif_pos hkg, dif_pos hg]
      have hsub : (⟨(k : G) * g, hkg⟩ : K) = k * ⟨g, hg⟩ := rfl
      rw [hsub, σ.act_mul]
    · have hkg : (k : G) * g ∉ K := by
        intro hmem
        have : g ∈ K := by
          have h1 := K.mul_mem (K.inv_mem k.2) hmem
          rw [← mul_assoc, inv_mul_cancel, one_mul] at h1
          exact h1
        exact hg this
      rw [dif_neg hkg, dif_neg hg, map_zero]
  finSuppModK := by
    refine ⟨[1], fun g hg => ?_⟩
    by_cases hmem : g ∈ K
    · refine ⟨1, List.mem_cons_self, ?_⟩
      rw [inv_one, mul_one]
      exact hmem
    · exfalso
      rw [dif_neg hmem] at hg
      exact hg rfl

private lemma part1_cInd_K_support
    (F G W : Type) [Field F] [Group G] [AddCommGroup W] [Module F W]
    (K : Subgroup G) [DecidablePred (· ∈ K)] (σ : GroupRep F K W)
    (w : W) (lam : W →ₗ[F] F) :
    ∃ (f : CInd K σ) (Λ : CInd K σ → F),
      IsLinearOnCInd Λ ∧
      (∀ g : G, g ∉ K → Λ (cIndAct g f) = 0) ∧
      (∀ k : K, Λ (cIndAct (k : G) f) = lam (σ.act k w)) ∧
      (lam w ≠ 0 → Λ (cIndAct 1 f) ≠ 0) ∧
      (∀ (k1 k2 : K) (g : G), g ∉ K →
        Λ (cIndAct ((k1 : G) * g * (k2 : G)) f) = 0) := by
  let f : CInd K σ := cIndEmbed K σ w
  let Λ : CInd K σ → F := fun h => lam (h.toFun 1)
  refine ⟨f, Λ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun f1 f2 f3 hadd => ?_, fun c f1 f2 hsmul => ?_⟩
    · change lam (f3.toFun 1) = lam (f1.toFun 1) + lam (f2.toFun 1)
      rw [hadd 1, map_add]
    · change lam (f2.toFun 1) = c * lam (f1.toFun 1)
      rw [hsmul 1, map_smul, smul_eq_mul]
  · intro g hg
    change lam (if h : 1 * g ∈ K then σ.act ⟨1 * g, h⟩ w else 0) = 0
    have hg' : 1 * g ∉ K := by rw [one_mul]; exact hg
    rw [dif_neg hg', map_zero]
  · intro k
    change lam (if h : 1 * (k : G) ∈ K then σ.act ⟨1 * (k : G), h⟩ w else 0) = lam (σ.act k w)
    have hk : 1 * (k : G) ∈ K := by rw [one_mul]; exact k.2
    rw [dif_pos hk]
    have heq : (⟨1 * (k : G), hk⟩ : K) = k := Subtype.ext (one_mul (k : G))
    rw [heq]
  · intro hne
    change lam (if h : (1 : G) * 1 ∈ K then σ.act ⟨1 * 1, h⟩ w else 0) ≠ 0
    have h1 : (1 : G) * 1 ∈ K := by rw [one_mul]; exact K.one_mem
    rw [dif_pos h1]
    have heq : (⟨(1 : G) * 1, h1⟩ : K) = 1 := Subtype.ext (one_mul 1)
    rw [heq, σ.act_one]
    exact hne
  · intro k1 k2 g hg
    change lam (if h : 1 * ((k1 : G) * g * (k2 : G)) ∈ K then
      σ.act ⟨1 * ((k1 : G) * g * (k2 : G)), h⟩ w else 0) = 0
    have hnot : 1 * ((k1 : G) * g * (k2 : G)) ∉ K := by
      rw [one_mul]
      intro hmem
      have h1 := K.mul_mem (K.inv_mem k1.2) (K.mul_mem hmem (K.inv_mem k2.2))
      rw [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, inv_mul_cancel, one_mul] at h1
      exact hg h1
    rw [dif_neg hnot, map_zero]

private lemma part2_cInd_finite_coset_support
    (F G W : Type) [Field F] [Group G] [AddCommGroup W] [Module F W]
    (K : Subgroup G) (σ : GroupRep F K W) (f : CInd K σ)
    (t : G) (lam : W →ₗ[F] F) :
    ∃ S : List G, ∀ g : G,
      lam ((cIndAct g f).toFun t) ≠ 0 → ∃ s ∈ S, t * g * s⁻¹ ∈ K := by
  rcases f.finSuppModK with ⟨S, hS⟩
  refine ⟨S, fun g hg => ?_⟩
  have hne : f.toFun (t * g) ≠ 0 := by
    intro h0
    apply hg
    change lam (f.toFun (t * g)) = 0
    rw [h0, map_zero]
  exact hS (t * g) hne

private lemma matrixCoeff_translate
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F) (g1 g2 g : G) :
    matrixCoeff π (π.act g2 v) (ℓ.comp (π.act g1)) g = matrixCoeff π v ℓ (g1 * g * g2) := by
  unfold matrixCoeff
  change ℓ (π.act g1 (π.act g (π.act g2 v))) = ℓ (π.act (g1 * g * g2) v)
  rw [π.act_mul, π.act_mul]

private lemma matrixCoeff_linCombVec_zero
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hsupp : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0)
    (h : G) (vComb : List (F × G)) (g : G)
    (hout : ∀ q ∈ vComb, h * g * q.2 ∉ K) :
    matrixCoeff π (linCombVec π v vComb) (ℓ.comp (π.act h)) g = 0 := by
  induction vComb with
  | nil =>
    unfold linCombVec matrixCoeff
    rw [map_zero, map_zero]
  | cons q rest ih =>
    rcases q with ⟨c, g2⟩
    unfold linCombVec matrixCoeff
    rw [map_add, map_add, map_smul, map_smul]
    have hhead : (ℓ.comp (π.act h)) (π.act g (π.act g2 v)) = 0 := by
      have h1 := matrixCoeff_translate π v ℓ h g2 g
      unfold matrixCoeff at h1
      rw [h1]
      exact hsupp (h * g * g2) (hout (c, g2) List.mem_cons_self)
    have htail : (ℓ.comp (π.act h)) (π.act g (linCombVec π v rest)) = 0 :=
      ih (fun q hq => hout q (List.mem_cons_of_mem _ hq))
    rw [hhead, htail, smul_zero, add_zero]

private lemma part3_propagate_support
    (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hsupp : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0) :
    (∀ g1 g2 g : G, g1 * g * g2 ∉ K →
      matrixCoeff π (π.act g2 v) (ℓ.comp (π.act g1)) g = 0) ∧
    (∀ (vComb lComb : List (F × G)) (g : G),
      (∀ p ∈ lComb, ∀ q ∈ vComb, p.2 * g * q.2 ∉ K) →
      matrixCoeff π (linCombVec π v vComb) (linCombDual π ℓ lComb) g = 0) := by
  refine ⟨?_, ?_⟩
  · intro g1 g2 g hout
    rw [matrixCoeff_translate]
    exact hsupp (g1 * g * g2) hout
  · intro vComb lComb g hout
    induction lComb with
    | nil =>
      unfold linCombDual matrixCoeff
      rfl
    | cons p rest ih =>
      rcases p with ⟨d, h1⟩
      unfold linCombDual matrixCoeff
      change (d • (ℓ.comp (π.act h1))) (π.act g (linCombVec π v vComb)) +
        (linCombDual π ℓ rest) (π.act g (linCombVec π v vComb)) = 0
      have hhead : (ℓ.comp (π.act h1)) (π.act g (linCombVec π v vComb)) = 0 :=
        matrixCoeff_linCombVec_zero K π v ℓ hsupp h1 vComb g
          (fun q hq => hout (d, h1) List.mem_cons_self q hq)
      have htail : (linCombDual π ℓ rest) (π.act g (linCombVec π v vComb)) = 0 :=
        ih (fun p hp q hq => hout p (List.mem_cons_of_mem _ hp) q hq)
      change d * (ℓ.comp (π.act h1)) (π.act g (linCombVec π v vComb)) +
        (linCombDual π ℓ rest) (π.act g (linCombVec π v vComb)) = 0
      rw [hhead, htail, mul_zero, add_zero]

private lemma part4_converse_stabilizer_and_orbit
    (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hsupp : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0) (hv : ℓ v ≠ 0) :
    (∀ g : G, g ∉ K → π.act g v ≠ v) ∧
    (∃ Φ : V → G → F,
      (∀ (g x : G) (u : V), Φ (π.act g u) x = Φ u (x * g)) ∧
      (∀ x : G, x ∉ K → Φ v x = 0) ∧
      Φ v 1 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro g hg hfix
    have h0 : ℓ (π.act g v) = 0 := hsupp g hg
    rw [hfix] at h0
    exact hv h0
  · refine ⟨fun u x => ℓ (π.act x u), ?_, ?_, ?_⟩
    · intro g x u
      dsimp only
      rw [π.act_mul]
    · intro x hx
      exact hsupp x hx
    · dsimp only
      rw [π.act_one]
      exact hv

theorem OMA.solution : type_of% @OMA.S_mo_511397.main :=
  ⟨part1_cInd_K_support, part2_cInd_finite_coset_support,
    part3_propagate_support, part4_converse_stabilizer_and_orbit⟩
