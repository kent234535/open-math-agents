import OMAStatements.S_mo_152748

open OMA.S_mo_152748

namespace OMA.P_mo_152748

variable {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {n : ℕ}

private theorem coord_mul (i : Fin n) (x : Fin n → B) (b : B) :
    x * singleAt i b = singleAt i (x i * b) := by
  funext k
  by_cases h : k = i <;> simp [singleAt, h]

-- The kernel of the i,i compression is a closed two-sided *-ideal.
-- A nonzero diagonal entry on K₀ forces this kernel to be zero.
private theorem pull_zero (hs : SimpleTarget B) (K : KMaps A B n)
    (f : (Fin n → B) → Fin n → B) (hf : StarMap f) (i : Fin n)
    (hi : K.dst f (singleAt i 1) i ≠ 0)
    (x : Fin n → B) (hx : f x i = 0) : x i = 0 := by
  let I : Set B := {b | f (singleAt i b) i = 0}
  have hc : Continuous (singleAt (E := B) i) := by
    apply continuous_pi
    intro k
    by_cases h : k = i
    · simp only [singleAt, if_pos h]
      exact continuous_id
    · simp only [singleAt, if_neg h]
      exact continuous_const
  have closed : IsClosed I :=
    isClosed_eq ((continuous_apply i).comp (hf.cont.comp hc)) continuous_const
  have hz : (0 : B) ∈ I := by
    change f (singleAt i 0) i = 0
    have h0 : singleAt i (0 : B) = 0 := by funext k; simp [singleAt]
    simp only [h0, hf.zero, Pi.zero_apply]
  have sub : ∀ b ∈ I, ∀ c ∈ I, b - c ∈ I := by
    intro b hb c hc'
    change f (singleAt i b) i = 0 at hb
    change f (singleAt i c) i = 0 at hc'
    change f (singleAt i (b - c)) i = 0
    have hsub : singleAt i (b - c) = singleAt i b - singleAt i c := by
      funext k
      by_cases h : k = i <;> simp [singleAt, h]
    rw [hsub, hf.sub]
    change f (singleAt i b) i - f (singleAt i c) i = 0
    rw [hb, hc', sub_zero]
  have scale : ∀ c : ℂ, ∀ b ∈ I, c • b ∈ I := by
    intro c b hb
    change f (singleAt i b) i = 0 at hb
    change f (singleAt i (c • b)) i = 0
    have hscale : singleAt i (c • b) = c • singleAt i b := by
      funext k
      by_cases h : k = i <;> simp [singleAt, h]
    rw [hscale, hf.scale]
    change c • f (singleAt i b) i = 0
    rw [hb, smul_zero]
  have adj : ∀ b ∈ I, star b ∈ I := by
    intro b hb
    change f (singleAt i b) i = 0 at hb
    change f (singleAt i (star b)) i = 0
    have hadj : singleAt i (star b) = star (singleAt i b) := by
      funext k
      by_cases h : k = i <;> simp [singleAt, h]
    rw [hadj, hf.adj]
    change star (f (singleAt i b) i) = 0
    rw [hb, star_zero]
  have prod (b c : B) : singleAt i (b * c) = singleAt i b * singleAt i c := by
    funext k
    by_cases h : k = i <;> simp [singleAt, h]
  have left : ∀ b : B, ∀ c ∈ I, b * c ∈ I := by
    intro b c hc'
    change f (singleAt i c) i = 0 at hc'
    change f (singleAt i (b * c)) i = 0
    rw [prod, hf.mul]
    change f (singleAt i b) i * f (singleAt i c) i = 0
    rw [hc', mul_zero]
  have right : ∀ b : B, ∀ c ∈ I, c * b ∈ I := by
    intro b c hc'
    change f (singleAt i c) i = 0 at hc'
    change f (singleAt i (c * b)) i = 0
    rw [prod, hf.mul]
    change f (singleAt i c) i * f (singleAt i b) i = 0
    rw [hc', zero_mul]
  have mem : x i * star (x i) ∈ I := by
    change f (singleAt i (x i * star (x i))) i = 0
    rw [← coord_mul, hf.mul]
    change f x i * f (singleAt i (star (x i))) i = 0
    rw [hx, zero_mul]
  by_contra h
  have hall := hs I closed hz sub scale adj left right
    ⟨_, mem, (CStarRing.mul_star_self_ne_zero_iff _).mpr h⟩
  have he : (fun b => f (singleAt i b) i) = fun _ => (0 : B) := funext hall
  apply hi
  rw [K.entry f hf, he, K.factor_zero]

private def shear (i j : Fin n) (h : i ≠ j) : V n ≃+ V n where
  toFun x k := if k = i then x k + x j else x k
  invFun x k := if k = i then x k - x j else x k
  left_inv x := by
    funext k
    by_cases hk : k = i <;> simp [hk, Ne.symm h]
  right_inv x := by
    funext k
    by_cases hk : k = i <;> simp [hk, Ne.symm h]
  map_add' x y := by
    funext k
    by_cases hk : k = i
    · simp only [Pi.add_apply, if_pos hk]
      exact add_add_add_comm _ _ _ _
    · simp [hk]

private theorem aut_id : IsAut (id : A → A) := by
  have h : StarMap (id : A → A) :=
    ⟨continuous_id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  exact ⟨h, id, h, rfl, rfl⟩

end OMA.P_mo_152748

open OMA.P_mo_152748

theorem OMA.solution : type_of% @OMA.S_mo_152748.main := by
  intro A B _ _ n hn hs K realize ψ hψ _ hK
  rintro ⟨β, hβ, intertwine, comp⟩
  have induced (f : A → A) (hf : IsAut f) (x : V n) : K.dst (β f) x = K.src f x := by
    have h := congrArg (fun u => K.cross u x) (intertwine f hf)
    change K.cross (β f ∘ ψ) x = K.cross (ψ ∘ f) x at h
    rwa [K.post _ _ (hβ f hf) hψ, K.pre _ _ hψ hf.1, hK, hK] at h
  have oneAut : IsAut (id : A → A) := aut_id
  -- Multiplicativity alone gives an idempotent E. Its K₀ action is
  -- the identity. Applied coordinatewise the kernel argument forces E = id.
  have identity (x : Fin n → B) : β id x = x := by
    have idem : β id (β id x) = β id x :=
      (congrFun (comp id id oneAut oneAut) x).symm
    funext k
    have diag : K.dst (β id) (singleAt k 1) k ≠ 0 := by
      rw [induced id oneAut, K.src_id]
      simp [singleAt]
    have hzero : β id (β id x - x) k = 0 := by
      simp only [(hβ id oneAut).sub, idem, sub_self, Pi.zero_apply]
    exact sub_eq_zero.mp (pull_zero hs K (β id) (hβ id oneAut) k diag _ hzero)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hne : i ≠ j := by intro e; have bad : (0 : ℕ) = 1 := congrArg Fin.val e; omega
  obtain ⟨f, hf, action⟩ := realize (shear i j hne)
  obtain ⟨g, hg, gf, fg⟩ := hf.2
  have ga : IsAut g := ⟨hg, f, hf.1, fg, gf⟩
  have fixed : K.src f (singleAt i 1) = singleAt i 1 := by
    rw [action]
    funext k
    change (if k = i then singleAt i (1 : ℚ) k + singleAt i 1 j else singleAt i 1 k) = _
    simp [singleAt, Ne.symm hne]
  have diag : K.dst (β g) (singleAt i 1) i ≠ 0 := by
    have aux := K.src_comp g f hg hf.1 (singleAt i 1)
    rw [gf, K.src_id, fixed] at aux
    rw [induced g ga, ← aux]
    simp [singleAt]
  have offdiag : (fun b => β f (singleAt j b) i) = fun _ => (0 : B) := by
    funext b
    apply pull_zero hs K (β g) (hβ g ga) i diag
    have c := comp g f ga hf
    rw [gf] at c
    change (β g ∘ β f) (singleAt j b) i = 0
    rw [← c, identity]
    simp [singleAt, hne]
  have contradiction := K.entry (β f) (hβ f hf) i j 1
  rw [offdiag, K.factor_zero, induced f hf, action] at contradiction
  change (if i = i then singleAt j (1 : ℚ) i + singleAt j 1 j else singleAt j 1 i) = 0 at contradiction
  simp [singleAt, hne] at contradiction
