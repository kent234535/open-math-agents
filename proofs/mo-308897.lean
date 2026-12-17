import OMAStatements.S_mo_308897

/-!
# Proof of S₂-invariants of Pic(C × C) and Pic(Sym² C)

Source: https://mathoverflow.net/questions/308897
-/

namespace OMA.P_mo_308897

open OMA.S_mo_308897

private theorem perm_fin2_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
    have := (σ 0).isLt
    omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := by
    have := (σ 1).isLt
    omega
  have hne : σ 0 ≠ σ 1 := fun h => by
    have := σ.injective h
    exact absurd this (by decide)
  rcases h0 with h0 | h0
  · left
    ext i
    have hi : i = 0 ∨ i = 1 := by have := i.isLt; omega
    rcases hi with rfl | rfl
    · simp [h0]
    · rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · simp [h1]
  · right
    ext i
    have hi : i = 0 ∨ i = 1 := by have := i.isLt; omega
    rcases hi with rfl | rfl
    · simp [h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · exact absurd (h0.trans h1.symm) hne

private theorem s2Act_one {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (x : P × P × E) : s2Act (P := P) (E := E) 1 x = x := by
  simp [s2Act]

private theorem s2Act_swap {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (x : P × P × E) : s2Act (P := P) (E := E) (Equiv.swap 0 1) x = (x.2.1, x.1, star x.2.2) := by
  simp [s2Act]

private theorem s2Act_mul {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (σ τ : Equiv.Perm (Fin 2)) (x : P × P × E) :
    s2Act (P := P) (E := E) (σ * τ) x = s2Act σ (s2Act τ x) := by
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl <;>
    rcases perm_fin2_eq_one_or_swap τ with rfl | rfl
  · simp [s2Act_one]
  · simp [s2Act_one]
  · simp [s2Act_one]
  · rw [Equiv.swap_mul_self, s2Act_one, s2Act_swap, s2Act_swap]
    rcases x with ⟨a, b, e⟩
    simp [star_star]

private theorem s2Act_add {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (σ : Equiv.Perm (Fin 2)) (x y : P × P × E) :
    s2Act (P := P) (E := E) σ (x + y) = s2Act σ x + s2Act σ y := by
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
  · simp [s2Act_one]
  · rcases x with ⟨a₁, a₂, e₁⟩
    rcases y with ⟨b₁, b₂, e₂⟩
    simp [s2Act_swap, star_add]

private theorem s2Invariants_equiv (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
    Nonempty (s2Invariants P E ≃+ P × selfAdjoint E) := by
  refine ⟨{
    toFun := fun x =>
      (x.1.1, ⟨x.1.2.2, by
        have h := x.2 (Equiv.swap 0 1)
        rw [s2Act_swap] at h
        exact congrArg (fun p : P × P × E => p.2.2) h⟩)
    invFun := fun y =>
      ⟨(y.1, y.1, y.2.1), fun σ => by
        rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
        · exact s2Act_one _
        · rw [s2Act_swap]
          exact Prod.ext rfl (Prod.ext rfl y.2.2)⟩
    left_inv := fun ⟨⟨a, b, e⟩, hx⟩ => by
      have h := hx (Equiv.swap 0 1)
      rw [s2Act_swap] at h
      have hba : b = a := congrArg Prod.fst h
      apply Subtype.ext
      exact Prod.ext rfl (Prod.ext hba.symm rfl)
    right_inv := fun ⟨a, ⟨e, he⟩⟩ => rfl
    map_add' := fun _ _ => rfl
  }⟩

private theorem part1 (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
    (∀ σ τ x, s2Act (P := P) (E := E) (σ * τ) x = s2Act σ (s2Act τ x)) ∧
    (∀ x, s2Act (P := P) (E := E) 1 x = x) ∧
    (∀ σ x y, s2Act (P := P) (E := E) σ (x + y) = s2Act σ x + s2Act σ y) ∧
    Nonempty (s2Invariants P E ≃+ P × selfAdjoint E) :=
  ⟨s2Act_mul, s2Act_one, s2Act_add, s2Invariants_equiv P E⟩

private theorem part2 (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
    Function.Injective (picPullback P E) ∧
    Set.range (picPullback P E) = (s2Invariants P E : Set (P × P × E)) ∧
    (∀ y : P × selfAdjoint E, picNorm P E (picPullback P E y) = y + y) ∧
    (∀ x : P × P × E, picPullback P E (picNorm P E x) = x + s2Act (Equiv.swap 0 1) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a₁, ⟨e₁, he₁⟩⟩ ⟨a₂, ⟨e₂, he₂⟩⟩ h
    simp only [picPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext h.2.2)
  · ext ⟨a, b, e⟩
    simp only [Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨l, ⟨ψ, hψ⟩⟩, h⟩
      simp only [picPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      intro σ
      rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
      · exact s2Act_one _
      · rw [s2Act_swap]
        exact Prod.ext rfl (Prod.ext rfl hψ)
    · intro hx
      have h := hx (Equiv.swap 0 1)
      rw [s2Act_swap] at h
      simp only [Prod.mk.injEq] at h
      refine ⟨(a, ⟨e, h.2.2⟩), ?_⟩
      exact Prod.ext rfl (Prod.ext h.1.symm rfl)
  · rintro ⟨l, ⟨ψ, hψ⟩⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change ψ + star ψ = ψ + ψ
      rw [hψ]
  · rintro ⟨a, b, e⟩
    rw [s2Act_swap]
    exact Prod.ext rfl (Prod.ext (add_comm a b) rfl)

private def s2Char {k : Type 0} [Field k] (ε : kˣ) (hε : ε * ε = 1) :
    Equiv.Perm (Fin 2) →* kˣ where
  toFun σ := if σ 0 = 0 then 1 else ε
  map_one' := by simp
  map_mul' σ τ := by
    rcases perm_fin2_eq_one_or_swap σ with rfl | rfl <;>
      rcases perm_fin2_eq_one_or_swap τ with rfl | rfl
    · simp
    · simp
    · simp
    · simp [hε]

private theorem part3 (k : Type 0) [Field k] (h2 : (2 : k) ≠ 0) :
    (∃ χ₁ χ₂ : Equiv.Perm (Fin 2) →* kˣ, χ₁ ≠ χ₂) ∧
    ∀ ε : kˣ, ε * ε = 1 →
      ∃! χ : Equiv.Perm (Fin 2) →* kˣ, χ (Equiv.swap 0 1) * ε = 1 := by
  constructor
  · have hneg_sq : (-1 : kˣ) * (-1 : kˣ) = 1 := by
      apply Units.ext
      simp
    refine ⟨1, s2Char (-1 : kˣ) hneg_sq, fun h => ?_⟩
    have hval := congrArg (fun χ : Equiv.Perm (Fin 2) →* kˣ => (χ (Equiv.swap 0 1) : k)) h
    simp [s2Char] at hval
    have hsum : (2 : k) = 0 := by
      have : (1 : k) + 1 = 1 + (-1) := congrArg (fun x : k => 1 + x) hval
      rw [one_add_one_eq_two, add_neg_cancel] at this
      exact this
    exact h2 hsum
  · intro ε hε
    refine ⟨s2Char ε hε, ?_, ?_⟩
    · simp [s2Char, hε]
    · intro χ hχ
      have hval : χ (Equiv.swap 0 1) = ε := by
        calc χ (Equiv.swap 0 1)
            = χ (Equiv.swap 0 1) * (ε * ε) := by rw [hε, mul_one]
          _ = (χ (Equiv.swap 0 1) * ε) * ε := by rw [mul_assoc]
          _ = ε := by rw [hχ, one_mul]
      ext σ
      rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
      · simp [s2Char]
      · simp [s2Char, hval]

private theorem part4 (E : Type 0) [Ring E] [StarRing E] [Invertible (2 : E)] (φ : E) :
    ∃! p : selfAdjoint E × skewAdjoint E, (p.1 : E) + (p.2 : E) = φ := by
  have hstar2 : star (2 : E) = 2 := by
    rw [← one_add_one_eq_two, star_add, star_one]
  have hstar_inv2 : star (⅟(2 : E)) = ⅟(2 : E) := by
    calc star (⅟(2 : E))
        = star (⅟(2 : E)) * (2 * ⅟(2 : E)) := by rw [mul_invOf_self, mul_one]
      _ = (star (⅟(2 : E)) * star (2 : E)) * ⅟(2 : E) := by rw [hstar2, mul_assoc]
      _ = star ((2 : E) * ⅟(2 : E)) * ⅟(2 : E) := by rw [← star_mul]
      _ = ⅟(2 : E) := by rw [mul_invOf_self, star_one, one_mul]
  have hcomm_inv2 : ∀ x : E, ⅟(2 : E) * x = x * ⅟(2 : E) := by
    intro x
    have h2c : (2 : E) * x = x * 2 := by
      rw [← one_add_one_eq_two, add_mul, mul_add, one_mul, mul_one]
    calc ⅟(2 : E) * x
        = ⅟(2 : E) * x * (2 * ⅟(2 : E)) := by rw [mul_invOf_self, mul_one]
      _ = ⅟(2 : E) * (x * 2) * ⅟(2 : E) := by simp [mul_assoc]
      _ = ⅟(2 : E) * (2 * x) * ⅟(2 : E) := by rw [h2c]
      _ = (⅟(2 : E) * 2) * x * ⅟(2 : E) := by simp
      _ = x * ⅟(2 : E) := by rw [invOf_mul_self, one_mul]
  let ψ : selfAdjoint E :=
    ⟨⅟(2 : E) * (φ + star φ), by
      show star (⅟(2 : E) * (φ + star φ)) = ⅟(2 : E) * (φ + star φ)
      rw [star_mul, hstar_inv2, star_add, star_star, add_comm, ← hcomm_inv2]⟩
  let η : skewAdjoint E :=
    ⟨⅟(2 : E) * (φ - star φ), by
      show star (⅟(2 : E) * (φ - star φ)) = -(⅟(2 : E) * (φ - star φ))
      rw [star_mul, hstar_inv2, star_sub, star_star, ← hcomm_inv2, ← mul_neg, neg_sub]⟩
  refine ⟨(ψ, η), ?_, ?_⟩
  · change ⅟(2 : E) * (φ + star φ) + ⅟(2 : E) * (φ - star φ) = φ
    rw [← mul_add, add_add_sub_cancel, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    change a + b = φ at hab
    have ha' : star a = a := ha
    have hb' : star b = -b := hb
    have hstar_φ : star φ = a - b := by
      rw [← hab, star_add, ha', hb', sub_eq_add_neg]
    have h2a : (2 : E) * a = φ + star φ := by
      rw [hstar_φ, ← hab, add_add_sub_cancel, two_mul]
    have h2b : (2 : E) * b = φ - star φ := by
      rw [hstar_φ, ← hab, add_sub_sub_cancel, two_mul]
    apply Prod.ext
    · apply Subtype.ext
      change a = ⅟(2 : E) * (φ + star φ)
      rw [← h2a, ← mul_assoc, invOf_mul_self, one_mul]
    · apply Subtype.ext
      change b = ⅟(2 : E) * (φ - star φ)
      rw [← h2b, ← mul_assoc, invOf_mul_self, one_mul]

end OMA.P_mo_308897

theorem OMA.solution : type_of% @OMA.S_mo_308897.main :=
  ⟨OMA.P_mo_308897.part1,
   OMA.P_mo_308897.part2,
   OMA.P_mo_308897.part3,
   OMA.P_mo_308897.part4⟩
