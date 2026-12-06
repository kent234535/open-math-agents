import OMAStatements.S_mo_140398

namespace OMA.P_mo_140398

open scoped BigOperators
open OMA.S_mo_140398

private def starV (v : V) : V := fun j => star (v j)

private lemma starV_starV (v : V) : starV (starV v) = v := by
  funext j
  exact star_star (v j)

private lemma starV_smul (s : ℂ) (v : V) : starV (s • v) = star s • starV v := by
  funext j
  exact star_mul' s (v j)

private lemma starV_eq_zero_iff (v : V) : starV v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext j
    exact star_eq_zero.mp (congrFun h j)
  · rintro rfl
    funext j
    exact star_zero ℂ

private def conjCoeff {d : ℕ} (a : Coeff d) : Coeff d :=
  fun i => starV (a i)

private lemma val_conjCoeff {d : ℕ} (a : Coeff d) (t : ℂ) :
    val (conjCoeff a) t = starV (val a (star t)) := by
  funext j
  simp only [val, conjCoeff, starV, star_sum, star_mul', star_pow, star_star]

private lemma good_conjCoeff {d : ℕ} {a : Coeff d} (ha : good a) : good (conjCoeff a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact ha.1 ((starV_eq_zero_iff (topv a)).mp h)
  · intro t h
    rw [val_conjCoeff, starV_eq_zero_iff] at h
    exact ha.2.1 (star t) h
  · rcases ha.2.2 with ⟨E, hE⟩
    refine ⟨E.image star, fun t ht u s hEq => ?_⟩
    have hst : star t ∉ E := fun hmem =>
      ht (Finset.mem_image.mpr ⟨star t, hmem, star_star t⟩)
    have hEq' : val a (star t) = star s • val a (star u) := by
      have h1 := congrArg starV hEq
      rw [val_conjCoeff, starV_starV, starV_smul, val_conjCoeff, starV_starV] at h1
      exact h1
    have htu := hE (star t) hst (star u) (star s) hEq'
    rw [← star_star t, htu, star_star]

private lemma conjC_cone {d : ℕ} (a : Coeff d) : conjC (cone a) = cone (conjCoeff a) := by
  ext v
  simp only [conjC, cone, Set.mem_setOf_eq]
  constructor
  · rintro (⟨t, s, hv⟩ | ⟨s, hv⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      rw [val_conjCoeff, star_star, ← starV_smul]
      have hv' : starV v = s • val a t := hv
      rw [← hv', starV_starV]
    · right
      refine ⟨star s, ?_⟩
      change v = star s • starV (topv a)
      rw [← starV_smul]
      have hv' : starV v = s • topv a := hv
      rw [← hv', starV_starV]
  · rintro (⟨t, s, hv⟩ | ⟨s, hv⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      change starV v = star s • val a (star t)
      rw [hv, starV_smul, val_conjCoeff, starV_starV]
    · right
      refine ⟨star s, ?_⟩
      change starV v = star s • topv a
      rw [hv, starV_smul]
      change star s • starV (starV (topv a)) = star s • topv a
      rw [starV_starV]

private lemma conjC_conjC (C : Set V) : conjC (conjC C) = C := by
  ext v
  simp only [conjC, Set.mem_setOf_eq, star_star]

private lemma conjC_mem_curves {d : ℕ} {p : Fin (3 * d - 1) → Fin 3 → ℝ}
    {C : Set V} (hC : C ∈ curves d p) : conjC C ∈ curves d p := by
  rcases hC with ⟨⟨a, ha, rfl⟩, hp⟩
  refine ⟨⟨conjCoeff a, good_conjCoeff ha, conjC_cone a⟩, fun i => ?_⟩
  simp only [conjC, Set.mem_setOf_eq, Complex.star_def, Complex.conj_ofReal]
  exact hp i

private lemma involution_fixed_card_mod_two {α : Type*} [DecidableEq α]
    (f : α → α) [DecidablePred (fun x => f x = x)] :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n →
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) →
      (S.filter (fun x => f x = x)).card % 2 = S.card % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hmem hinv
    by_cases hall : ∀ x ∈ S, f x = x
    · rw [Finset.filter_true_of_mem hall]
    · push_neg at hall
      rcases hall with ⟨x, hxS, hfx_ne⟩
      let T : Finset α := (S.erase x).erase (f x)
      have hfxS : f x ∈ S := hmem x hxS
      have hfx_erase : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfxS⟩
      have hTcard : T.card + 2 = S.card := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hxS
        have h2 : T.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_erase
        omega
      have hTmem : ∀ y ∈ T, f y ∈ T := by
        intro y hy
        simp only [T, Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hy_ne_fx, hy_ne_x, hyS⟩
        refine ⟨?_, ?_, hmem y hyS⟩
        · intro hfy
          exact hy_ne_x (by rw [← hinv y hyS, hfy, hinv x hxS])
        · intro hfy
          exact hy_ne_fx (by rw [← hinv y hyS, hfy])
      have hTinv : ∀ y ∈ T, f (f y) = y := fun y hy =>
        hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hTfilt : T.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
        ext y
        simp only [T, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hyS⟩, hfy⟩
          exact ⟨hyS, hfy⟩
        · rintro ⟨hyS, hfy⟩
          refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
          · intro hy_eq
            rw [hy_eq, hinv x hxS] at hfy
            exact hfx_ne hfy.symm
          · intro hy_eq
            rw [hy_eq] at hfy
            exact hfx_ne hfy
      have hih := ih T.card (by omega) T rfl hTmem hTinv
      rw [← hTfilt, hih]
      omega

end OMA.P_mo_140398

theorem OMA.solution : type_of% @OMA.S_mo_140398.main := by
  classical
  intro d N _ p _ S hS hcard
  have hmem : ∀ C ∈ S, OMA.S_mo_140398.conjC C ∈ S := by
    intro C hC
    have hC' : C ∈ OMA.S_mo_140398.curves d p := by
      rw [← hS]
      exact hC
    have hconj : OMA.S_mo_140398.conjC C ∈ OMA.S_mo_140398.curves d p :=
      OMA.P_mo_140398.conjC_mem_curves hC'
    rw [← hS] at hconj
    exact hconj
  have hinv : ∀ C ∈ S, OMA.S_mo_140398.conjC (OMA.S_mo_140398.conjC C) = C :=
    fun C _ => OMA.P_mo_140398.conjC_conjC C
  have hmod := OMA.P_mo_140398.involution_fixed_card_mod_two OMA.S_mo_140398.conjC
    S.card S rfl hmem hinv
  rw [hcard] at hmod
  convert hmod
