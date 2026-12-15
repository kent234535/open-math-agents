import OMAStatements.S_mo_496565
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Proof of MathOverflow 496565

We construct the van der Waerden action of the amalgamated free product $G *_C H$ on the set
of reduced alternating normal forms, deduce injectivity of $G, H \hookrightarrow G *_C H$ and
the non-cancellation lemma for alternating words, prove the malnormal conjugacy reduction
($C \cap w C w^{-1} \neq \{1\} \implies w \in H$), and deduce preservation of finite height
from $H$ to $G *_C H$.
-/

namespace OMA.P_mo_496565

open OMA.S_mo_496565

section RightTransversal

private def rightCosetSetoid {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) : Setoid Γ where
  r x y := x * y⁻¹ ∈ ι.range
  iseqv :=
    { refl := fun x => by simp
      symm := fun {x y} h => by
        have h' := ι.range.inv_mem h
        simpa [mul_inv_rev] using h'
      trans := fun {x y z} hxy hyz => by
        have h := ι.range.mul_mem hxy hyz
        simpa [mul_assoc] using h }

private noncomputable def rightRep {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) : Γ := by
  classical
  exact if x ∈ ι.range then 1 else Quotient.out (Quotient.mk (rightCosetSetoid ι) x)

private lemma rightRep_eq_one_iff {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    rightRep ι x = 1 ↔ x ∈ ι.range := by
  classical
  unfold rightRep
  split_ifs with hx
  · exact ⟨fun _ => hx, fun _ => rfl⟩
  · constructor
    · intro h1
      have hrel : (rightCosetSetoid ι).r (Quotient.out (Quotient.mk (rightCosetSetoid ι) x)) x :=
        Quotient.exact (Quotient.out_eq _)
      change Quotient.out (Quotient.mk (rightCosetSetoid ι) x) * x⁻¹ ∈ ι.range at hrel
      rw [h1, one_mul] at hrel
      exact (inv_inv x) ▸ ι.range.inv_mem hrel
    · intro h
      exact False.elim (hx h)

private lemma rightRep_mul_inv_mem {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    x * (rightRep ι x)⁻¹ ∈ ι.range := by
  classical
  unfold rightRep
  split_ifs with hx
  · simpa using hx
  · exact (rightCosetSetoid ι).symm (Quotient.exact (Quotient.out_eq _))

private lemma rightRep_mul_left {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (c : C) (x : Γ) :
    rightRep ι (ι c * x) = rightRep ι x := by
  classical
  have hmem : ι c * x ∈ ι.range ↔ x ∈ ι.range :=
    ⟨fun h => by simpa using ι.range.mul_mem (ι.range.inv_mem ⟨c, rfl⟩) h,
     fun h => ι.range.mul_mem ⟨c, rfl⟩ h⟩
  have hq : Quotient.mk (rightCosetSetoid ι) (ι c * x) = Quotient.mk (rightCosetSetoid ι) x := by
    apply Quotient.sound
    change (ι c * x) * x⁻¹ ∈ ι.range
    simp [mul_assoc]
  unfold rightRep
  simp only [hmem, hq]

private lemma rightRep_idem {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    rightRep ι (rightRep ι x) = rightRep ι x := by
  rcases rightRep_mul_inv_mem ι x with ⟨c, hc⟩
  have hx : x = ι c * rightRep ι x := eq_mul_of_mul_inv_eq hc.symm
  conv_rhs => rw [hx]
  exact (rightRep_mul_left ι c (rightRep ι x)).symm

private noncomputable def rightQuot {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) : C :=
  (rightRep_mul_inv_mem ι x).choose

private lemma rightQuot_mul_rightRep {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    ι (rightQuot ι x) * rightRep ι x = x := by
  unfold rightQuot
  rw [(rightRep_mul_inv_mem ι x).choose_spec, inv_mul_cancel_right]

private lemma rightQuot_of_eq_mul {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ)
    (hι : Function.Injective ι) {x : Γ} {c : C} (hx : x = ι c) :
    rightQuot ι x = c := by
  have hr : rightRep ι x = 1 := (rightRep_eq_one_iff ι x).mpr ⟨c, hx.symm⟩
  apply hι
  have h := rightQuot_mul_rightRep ι x
  rw [hr, mul_one] at h
  exact h.trans hx

end RightTransversal

section VanDerWaerden

private def IsReducedWord {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) : List (G ⊕ H) → Prop
  | [] => True
  | [Sum.inl g] => g ≠ 1 ∧ rightRep ιG g = g
  | [Sum.inr h] => h ≠ 1 ∧ rightRep ιH h = h
  | Sum.inl g :: Sum.inr h :: t => g ≠ 1 ∧ rightRep ιG g = g ∧ IsReducedWord ιG ιH (Sum.inr h :: t)
  | Sum.inr h :: Sum.inl g :: t => h ≠ 1 ∧ rightRep ιH h = h ∧ IsReducedWord ιG ιH (Sum.inl g :: t)
  | Sum.inl _ :: Sum.inl _ :: _ => False
  | Sum.inr _ :: Sum.inr _ :: _ => False

private lemma isReducedWord_tail {G H C : Type*} [Group G] [Group H] [Group C]
    {ιG : C →* G} {ιH : C →* H} {a : G ⊕ H} {t : List (G ⊕ H)}
    (h : IsReducedWord ιG ιH (a :: t)) : IsReducedWord ιG ιH t := by
  cases a <;> cases t with
  | nil => trivial
  | cons b t' =>
    cases b <;> first | exact h.2.2 | exact False.elim h

private noncomputable def actGFun {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (g : G)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2} := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    let x := g * ιG c
    exact if h : rightRep ιG x = 1 then ⟨(rightQuot ιG x, []), trivial⟩
          else ⟨(rightQuot ιG x, [Sum.inl (rightRep ιG x)]), ⟨h, rightRep_idem ιG x⟩⟩
  | cons a t =>
    cases a with
    | inl g₁ =>
      let x := g * ιG c * g₁
      exact if h : rightRep ιG x = 1 then ⟨(rightQuot ιG x, t), isReducedWord_tail hw⟩
            else ⟨(rightQuot ιG x, Sum.inl (rightRep ιG x) :: t), by
              cases t with
              | nil => exact ⟨h, rightRep_idem ιG x⟩
              | cons b t' =>
                cases b with
                | inl _ => exact False.elim hw
                | inr h₁ => exact ⟨h, rightRep_idem ιG x, hw.2.2⟩⟩
    | inr h₁ =>
      let x := g * ιG c
      exact if h : rightRep ιG x = 1 then ⟨(rightQuot ιG x, Sum.inr h₁ :: t), hw⟩
            else ⟨(rightQuot ιG x, Sum.inl (rightRep ιG x) :: Sum.inr h₁ :: t),
              ⟨h, rightRep_idem ιG x, hw⟩⟩

private noncomputable def actHFun {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (h : H)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2} := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    let x := h * ιH c
    exact if hx : rightRep ιH x = 1 then ⟨(rightQuot ιH x, []), trivial⟩
          else ⟨(rightQuot ιH x, [Sum.inr (rightRep ιH x)]), ⟨hx, rightRep_idem ιH x⟩⟩
  | cons a t =>
    cases a with
    | inr h₁ =>
      let x := h * ιH c * h₁
      exact if hx : rightRep ιH x = 1 then ⟨(rightQuot ιH x, t), isReducedWord_tail hw⟩
            else ⟨(rightQuot ιH x, Sum.inr (rightRep ιH x) :: t), by
              cases t with
              | nil => exact ⟨hx, rightRep_idem ιH x⟩
              | cons b t' =>
                cases b with
                | inr _ => exact False.elim hw
                | inl g₁ => exact ⟨hx, rightRep_idem ιH x, hw.2.2⟩⟩
    | inl g₁ =>
      let x := h * ιH c
      exact if hx : rightRep ιH x = 1 then ⟨(rightQuot ιH x, Sum.inl g₁ :: t), hw⟩
            else ⟨(rightQuot ιH x, Sum.inr (rightRep ιH x) :: Sum.inl g₁ :: t),
              ⟨hx, rightRep_idem ιH x, hw⟩⟩

private lemma actGFun_one {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    actGFun ιG ιH 1 p = p := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    have hr : rightRep ιG (ιG c) = 1 := (rightRep_eq_one_iff ιG _).mpr ⟨c, rfl⟩
    have hq : rightQuot ιG (ιG c) = c := rightQuot_of_eq_mul ιG hιG rfl
    apply Subtype.ext
    simp [actGFun, hr, hq]
  | cons a t =>
    cases a with
    | inl g₁ =>
      have hg₁ : g₁ ≠ 1 ∧ rightRep ιG g₁ = g₁ := by
        cases t with
        | nil => exact hw
        | cons b t' => cases b with
          | inl _ => exact False.elim hw
          | inr _ => exact ⟨hw.1, hw.2.1⟩
      have hr : rightRep ιG (ιG c * g₁) = g₁ := by
        rw [rightRep_mul_left, hg₁.2]
      have hq : rightQuot ιG (ιG c * g₁) = c := by
        apply hιG
        have h := rightQuot_mul_rightRep ιG (ιG c * g₁)
        rw [hr] at h
        exact mul_right_cancel h
      apply Subtype.ext
      simp [actGFun, hr, hg₁.1, hq]
    | inr h₁ =>
      have hr : rightRep ιG (ιG c) = 1 := (rightRep_eq_one_iff ιG _).mpr ⟨c, rfl⟩
      have hq : rightQuot ιG (ιG c) = c := rightQuot_of_eq_mul ιG hιG rfl
      apply Subtype.ext
      simp [actGFun, hr, hq]

private lemma actHFun_one {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιH : Function.Injective ιH)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    actHFun ιG ιH 1 p = p := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    have hr : rightRep ιH (ιH c) = 1 := (rightRep_eq_one_iff ιH _).mpr ⟨c, rfl⟩
    have hq : rightQuot ιH (ιH c) = c := rightQuot_of_eq_mul ιH hιH rfl
    apply Subtype.ext
    simp [actHFun, hr, hq]
  | cons a t =>
    cases a with
    | inr h₁ =>
      have hh₁ : h₁ ≠ 1 ∧ rightRep ιH h₁ = h₁ := by
        cases t with
        | nil => exact hw
        | cons b t' => cases b with
          | inr _ => exact False.elim hw
          | inl _ => exact ⟨hw.1, hw.2.1⟩
      have hr : rightRep ιH (ιH c * h₁) = h₁ := by
        rw [rightRep_mul_left, hh₁.2]
      have hq : rightQuot ιH (ιH c * h₁) = c := by
        apply hιH
        have h := rightQuot_mul_rightRep ιH (ιH c * h₁)
        rw [hr] at h
        exact mul_right_cancel h
      apply Subtype.ext
      simp [actHFun, hr, hh₁.1, hq]
    | inl g₁ =>
      have hr : rightRep ιH (ιH c) = 1 := (rightRep_eq_one_iff ιH _).mpr ⟨c, rfl⟩
      have hq : rightQuot ιH (ιH c) = c := rightQuot_of_eq_mul ιH hιH rfl
      apply Subtype.ext
      simp [actHFun, hr, hq]

private lemma actGFun_mul {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (g₁ g₂ : G)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    actGFun ιG ιH (g₁ * g₂) p = actGFun ιG ιH g₁ (actGFun ιG ιH g₂ p) := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    have hprod : g₁ * ιG (rightQuot ιG (g₂ * ιG c)) * rightRep ιG (g₂ * ιG c) = g₁ * g₂ * ιG c := by
      rw [mul_assoc, rightQuot_mul_rightRep]; simp only [mul_assoc]
    by_cases h2 : rightRep ιG (g₂ * ιG c) = 1
    · have h12 : g₁ * ιG (rightQuot ιG (g₂ * ιG c)) = g₁ * g₂ * ιG c := by
        rw [← hprod, h2, mul_one]
      have hinner : actGFun ιG ιH g₂ ⟨(c, []), hw⟩ = ⟨(rightQuot ιG (g₂ * ιG c), []), trivial⟩ := by
        apply Subtype.ext; simp [actGFun, h2]
      rw [hinner]
      apply Subtype.ext; dsimp only [actGFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
    · have hinner : actGFun ιG ιH g₂ ⟨(c, []), hw⟩ =
          ⟨(rightQuot ιG (g₂ * ιG c), [Sum.inl (rightRep ιG (g₂ * ιG c))]),
            ⟨h2, rightRep_idem ιG _⟩⟩ := by
        apply Subtype.ext; simp [actGFun, h2]
      rw [hinner]
      apply Subtype.ext; dsimp only [actGFun]; split_ifs with hL hR hR' <;> (try simp only [hprod] at hR) <;> (try simp only [hprod] at hR') <;> (try simp only [hprod]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
  | cons a t =>
    cases a with
    | inl g₀ =>
      have hprod : g₁ * ιG (rightQuot ιG (g₂ * ιG c * g₀)) * rightRep ιG (g₂ * ιG c * g₀) =
          g₁ * g₂ * ιG c * g₀ := by
        rw [mul_assoc, rightQuot_mul_rightRep]; simp only [mul_assoc]
      by_cases h2 : rightRep ιG (g₂ * ιG c * g₀) = 1
      · have h12 : g₁ * ιG (rightQuot ιG (g₂ * ιG c * g₀)) = g₁ * g₂ * ιG c * g₀ := by
          rw [← hprod, h2, mul_one]
        have hinner : actGFun ιG ιH g₂ ⟨(c, Sum.inl g₀ :: t), hw⟩ =
            ⟨(rightQuot ιG (g₂ * ιG c * g₀), t), isReducedWord_tail hw⟩ := by
          apply Subtype.ext; simp [actGFun, h2]
        rw [hinner]
        cases t with
        | nil => apply Subtype.ext; dsimp only [actGFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
        | cons b t' =>
          cases b with
          | inl _ => exact False.elim hw
          | inr h₁ => apply Subtype.ext; dsimp only [actGFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
      · have hred : IsReducedWord ιG ιH (Sum.inl (rightRep ιG (g₂ * ιG c * g₀)) :: t) := by
          cases t with
          | nil => exact ⟨h2, rightRep_idem ιG _⟩
          | cons b t' =>
            cases b with
            | inl _ => exact False.elim hw
            | inr h₁ => exact ⟨h2, rightRep_idem ιG _, hw.2.2⟩
        have hinner : actGFun ιG ιH g₂ ⟨(c, Sum.inl g₀ :: t), hw⟩ =
            ⟨(rightQuot ιG (g₂ * ιG c * g₀), Sum.inl (rightRep ιG (g₂ * ιG c * g₀)) :: t),
              hred⟩ := by
          apply Subtype.ext; simp [actGFun, h2]
        rw [hinner]
        apply Subtype.ext; dsimp only [actGFun]; split_ifs with hL hR hR' <;> (try simp only [hprod] at hR) <;> (try simp only [hprod] at hR') <;> (try simp only [hprod]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
    | inr h₁ =>
      have hprod : g₁ * ιG (rightQuot ιG (g₂ * ιG c)) * rightRep ιG (g₂ * ιG c) = g₁ * g₂ * ιG c := by
        rw [mul_assoc, rightQuot_mul_rightRep]; simp only [mul_assoc]
      by_cases h2 : rightRep ιG (g₂ * ιG c) = 1
      · have h12 : g₁ * ιG (rightQuot ιG (g₂ * ιG c)) = g₁ * g₂ * ιG c := by
          rw [← hprod, h2, mul_one]
        have hinner : actGFun ιG ιH g₂ ⟨(c, Sum.inr h₁ :: t), hw⟩ =
            ⟨(rightQuot ιG (g₂ * ιG c), Sum.inr h₁ :: t), hw⟩ := by
          apply Subtype.ext; simp [actGFun, h2]
        rw [hinner]
        apply Subtype.ext; dsimp only [actGFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
      · have hinner : actGFun ιG ιH g₂ ⟨(c, Sum.inr h₁ :: t), hw⟩ =
            ⟨(rightQuot ιG (g₂ * ιG c), Sum.inl (rightRep ιG (g₂ * ιG c)) :: Sum.inr h₁ :: t),
              ⟨h2, rightRep_idem ιG _, hw⟩⟩ := by
          apply Subtype.ext; simp [actGFun, h2]
        rw [hinner]
        apply Subtype.ext; dsimp only [actGFun]; split_ifs with hL hR hR' <;> (try simp only [hprod] at hR) <;> (try simp only [hprod] at hR') <;> (try simp only [hprod]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')

private lemma actHFun_mul {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (h₁ h₂ : H)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    actHFun ιG ιH (h₁ * h₂) p = actHFun ιG ιH h₁ (actHFun ιG ιH h₂ p) := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    have hprod : h₁ * ιH (rightQuot ιH (h₂ * ιH c)) * rightRep ιH (h₂ * ιH c) = h₁ * h₂ * ιH c := by
      rw [mul_assoc, rightQuot_mul_rightRep]; simp only [mul_assoc]
    by_cases h2 : rightRep ιH (h₂ * ιH c) = 1
    · have h12 : h₁ * ιH (rightQuot ιH (h₂ * ιH c)) = h₁ * h₂ * ιH c := by
        rw [← hprod, h2, mul_one]
      have hinner : actHFun ιG ιH h₂ ⟨(c, []), hw⟩ = ⟨(rightQuot ιH (h₂ * ιH c), []), trivial⟩ := by
        apply Subtype.ext; simp [actHFun, h2]
      rw [hinner]
      apply Subtype.ext; dsimp only [actHFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
    · have hinner : actHFun ιG ιH h₂ ⟨(c, []), hw⟩ =
          ⟨(rightQuot ιH (h₂ * ιH c), [Sum.inr (rightRep ιH (h₂ * ιH c))]),
            ⟨h2, rightRep_idem ιH _⟩⟩ := by
        apply Subtype.ext; simp [actHFun, h2]
      rw [hinner]
      apply Subtype.ext; dsimp only [actHFun]; split_ifs with hL hR hR' <;> (try simp only [hprod] at hR) <;> (try simp only [hprod] at hR') <;> (try simp only [hprod]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
  | cons a t =>
    cases a with
    | inr h₀ =>
      have hprod : h₁ * ιH (rightQuot ιH (h₂ * ιH c * h₀)) * rightRep ιH (h₂ * ιH c * h₀) =
          h₁ * h₂ * ιH c * h₀ := by
        rw [mul_assoc, rightQuot_mul_rightRep]; simp only [mul_assoc]
      by_cases h2 : rightRep ιH (h₂ * ιH c * h₀) = 1
      · have h12 : h₁ * ιH (rightQuot ιH (h₂ * ιH c * h₀)) = h₁ * h₂ * ιH c * h₀ := by
          rw [← hprod, h2, mul_one]
        have hinner : actHFun ιG ιH h₂ ⟨(c, Sum.inr h₀ :: t), hw⟩ =
            ⟨(rightQuot ιH (h₂ * ιH c * h₀), t), isReducedWord_tail hw⟩ := by
          apply Subtype.ext; simp [actHFun, h2]
        rw [hinner]
        cases t with
        | nil => apply Subtype.ext; dsimp only [actHFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
        | cons b t' =>
          cases b with
          | inr _ => exact False.elim hw
          | inl g₁ => apply Subtype.ext; dsimp only [actHFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
      · have hred : IsReducedWord ιG ιH (Sum.inr (rightRep ιH (h₂ * ιH c * h₀)) :: t) := by
          cases t with
          | nil => exact ⟨h2, rightRep_idem ιH _⟩
          | cons b t' =>
            cases b with
            | inr _ => exact False.elim hw
            | inl g₁ => exact ⟨h2, rightRep_idem ιH _, hw.2.2⟩
        have hinner : actHFun ιG ιH h₂ ⟨(c, Sum.inr h₀ :: t), hw⟩ =
            ⟨(rightQuot ιH (h₂ * ιH c * h₀), Sum.inr (rightRep ιH (h₂ * ιH c * h₀)) :: t),
              hred⟩ := by
          apply Subtype.ext; simp [actHFun, h2]
        rw [hinner]
        apply Subtype.ext; dsimp only [actHFun]; split_ifs with hL hR hR' <;> (try simp only [hprod] at hR) <;> (try simp only [hprod] at hR') <;> (try simp only [hprod]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
    | inl g₁ =>
      have hprod : h₁ * ιH (rightQuot ιH (h₂ * ιH c)) * rightRep ιH (h₂ * ιH c) = h₁ * h₂ * ιH c := by
        rw [mul_assoc, rightQuot_mul_rightRep]; simp only [mul_assoc]
      by_cases h2 : rightRep ιH (h₂ * ιH c) = 1
      · have h12 : h₁ * ιH (rightQuot ιH (h₂ * ιH c)) = h₁ * h₂ * ιH c := by
          rw [← hprod, h2, mul_one]
        have hinner : actHFun ιG ιH h₂ ⟨(c, Sum.inl g₁ :: t), hw⟩ =
            ⟨(rightQuot ιH (h₂ * ιH c), Sum.inl g₁ :: t), hw⟩ := by
          apply Subtype.ext; simp [actHFun, h2]
        rw [hinner]
        apply Subtype.ext; dsimp only [actHFun]; split_ifs with hL hR hR' <;> (try simp only [h12] at hR) <;> (try simp only [h12] at hR') <;> (try simp only [h12]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')
      · have hinner : actHFun ιG ιH h₂ ⟨(c, Sum.inl g₁ :: t), hw⟩ =
            ⟨(rightQuot ιH (h₂ * ιH c), Sum.inr (rightRep ιH (h₂ * ιH c)) :: Sum.inl g₁ :: t),
              ⟨h2, rightRep_idem ιH _, hw⟩⟩ := by
          apply Subtype.ext; simp [actHFun, h2]
        rw [hinner]
        apply Subtype.ext; dsimp only [actHFun]; split_ifs with hL hR hR' <;> (try simp only [hprod] at hR) <;> (try simp only [hprod] at hR') <;> (try simp only [hprod]) <;> first | rfl | exact False.elim (hR hL) | exact False.elim (hL hR')

private lemma actGFun_amalg {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (c₀ : C)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    (actGFun ιG ιH (ιG c₀) p).1 = (c₀ * p.1.1, p.1.2) := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    have hr : rightRep ιG (ιG c₀ * ιG c) = 1 :=
      (rightRep_eq_one_iff ιG _).mpr ⟨c₀ * c, map_mul ιG c₀ c⟩
    have hq : rightQuot ιG (ιG c₀ * ιG c) = c₀ * c :=
      rightQuot_of_eq_mul ιG hιG (map_mul ιG c₀ c).symm
    simp [actGFun, hr, hq]
  | cons a t =>
    cases a with
    | inl g₁ =>
      have hg₁ : g₁ ≠ 1 ∧ rightRep ιG g₁ = g₁ := by
        cases t with
        | nil => exact hw
        | cons b t' => cases b with
          | inl _ => exact False.elim hw
          | inr _ => exact ⟨hw.1, hw.2.1⟩
      have hr : rightRep ιG (ιG c₀ * ιG c * g₁) = g₁ := by
        rw [← map_mul, rightRep_mul_left, hg₁.2]
      have hq : rightQuot ιG (ιG c₀ * ιG c * g₁) = c₀ * c := by
        apply hιG
        have h := rightQuot_mul_rightRep ιG (ιG c₀ * ιG c * g₁)
        rw [hr] at h
        conv_rhs at h => rw [← map_mul]
        exact mul_right_cancel h
      simp [actGFun, hr, hg₁.1, hq]
    | inr h₁ =>
      have hr : rightRep ιG (ιG c₀ * ιG c) = 1 :=
        (rightRep_eq_one_iff ιG _).mpr ⟨c₀ * c, map_mul ιG c₀ c⟩
      have hq : rightQuot ιG (ιG c₀ * ιG c) = c₀ * c :=
        rightQuot_of_eq_mul ιG hιG (map_mul ιG c₀ c).symm
      simp [actGFun, hr, hq]

private lemma actHFun_amalg {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιH : Function.Injective ιH) (c₀ : C)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    (actHFun ιG ιH (ιH c₀) p).1 = (c₀ * p.1.1, p.1.2) := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    have hr : rightRep ιH (ιH c₀ * ιH c) = 1 :=
      (rightRep_eq_one_iff ιH _).mpr ⟨c₀ * c, map_mul ιH c₀ c⟩
    have hq : rightQuot ιH (ιH c₀ * ιH c) = c₀ * c :=
      rightQuot_of_eq_mul ιH hιH (map_mul ιH c₀ c).symm
    simp [actHFun, hr, hq]
  | cons a t =>
    cases a with
    | inr h₁ =>
      have hh₁ : h₁ ≠ 1 ∧ rightRep ιH h₁ = h₁ := by
        cases t with
        | nil => exact hw
        | cons b t' => cases b with
          | inr _ => exact False.elim hw
          | inl _ => exact ⟨hw.1, hw.2.1⟩
      have hr : rightRep ιH (ιH c₀ * ιH c * h₁) = h₁ := by
        rw [← map_mul, rightRep_mul_left, hh₁.2]
      have hq : rightQuot ιH (ιH c₀ * ιH c * h₁) = c₀ * c := by
        apply hιH
        have h := rightQuot_mul_rightRep ιH (ιH c₀ * ιH c * h₁)
        rw [hr] at h
        conv_rhs at h => rw [← map_mul]
        exact mul_right_cancel h
      simp [actHFun, hr, hh₁.1, hq]
    | inl g₁ =>
      have hr : rightRep ιH (ιH c₀ * ιH c) = 1 :=
        (rightRep_eq_one_iff ιH _).mpr ⟨c₀ * c, map_mul ιH c₀ c⟩
      have hq : rightQuot ιH (ιH c₀ * ιH c) = c₀ * c :=
        rightQuot_of_eq_mul ιH hιH (map_mul ιH c₀ c).symm
      simp [actHFun, hr, hq]

private noncomputable def actG {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) :
    G →* Equiv.Perm {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2} where
  toFun g :=
    { toFun := actGFun ιG ιH g
      invFun := actGFun ιG ιH g⁻¹
      left_inv := fun p => by rw [← actGFun_mul, inv_mul_cancel, actGFun_one ιG ιH hιG]
      right_inv := fun p => by rw [← actGFun_mul, mul_inv_cancel, actGFun_one ιG ιH hιG] }
  map_one' := Equiv.ext fun p => actGFun_one ιG ιH hιG p
  map_mul' g₁ g₂ := Equiv.ext fun p => actGFun_mul ιG ιH g₁ g₂ p

private noncomputable def actH {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιH : Function.Injective ιH) :
    H →* Equiv.Perm {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2} where
  toFun h :=
    { toFun := actHFun ιG ιH h
      invFun := actHFun ιG ιH h⁻¹
      left_inv := fun p => by rw [← actHFun_mul, inv_mul_cancel, actHFun_one ιG ιH hιH]
      right_inv := fun p => by rw [← actHFun_mul, mul_inv_cancel, actHFun_one ιG ιH hιH] }
  map_one' := Equiv.ext fun p => actHFun_one ιG ιH hιH p
  map_mul' h₁ h₂ := Equiv.ext fun p => actHFun_mul ιG ιH h₁ h₂ p

private noncomputable def vdwHom {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH) :
    AmalgamProd ιG ιH →* Equiv.Perm {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2} :=
  QuotientGroup.lift (amalgamRel ιG ιH)
    (Monoid.Coprod.lift (actG ιG ιH hιG) (actH ιG ιH hιH))
    (by
      intro x hx
      have hle : amalgamRel ιG ιH ≤ (Monoid.Coprod.lift (actG ιG ιH hιG) (actH ιG ιH hιH)).ker := by
        refine Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr fun c => ?_)
        change _ ∈ (Monoid.Coprod.lift (actG ιG ιH hιG) (actH ιG ιH hιH)).ker
        rw [MonoidHom.mem_ker, map_mul, map_inv, Monoid.Coprod.lift_apply_inl,
          Monoid.Coprod.lift_apply_inr, mul_inv_eq_one]
        exact Equiv.ext fun p => Subtype.ext
          ((actGFun_amalg ιG ιH hιG c p).trans (actHFun_amalg ιG ιH hιH c p).symm)
      exact hle hx)

private lemma vdwHom_inl {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH)
    (g : G) :
    vdwHom ιG ιH hιG hιH (amalgamInl ιG ιH g) = actG ιG ιH hιG g := rfl

private lemma vdwHom_inr {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH)
    (h : H) :
    vdwHom ιG ιH hιG hιH (amalgamInr ιG ιH h) = actH ιG ιH hιH h := rfl

private lemma amalgamInl_eq_amalgamInr {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (c : C) :
    amalgamInl ιG ιH (ιG c) = amalgamInr ιG ιH (ιH c) := by
  unfold amalgamInl amalgamInr
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [QuotientGroup.eq]
  have hmem : Monoid.Coprod.inl (ιG c) * (Monoid.Coprod.inr (ιH c))⁻¹ ∈ amalgamRel ιG ιH :=
    Subgroup.subset_normalClosure ⟨c, rfl⟩
  have hconj := Subgroup.Normal.conj_mem (inferInstance : (amalgamRel ιG ιH).Normal) _ hmem (Monoid.Coprod.inl (ιG c))⁻¹
  have hconj' : (Monoid.Coprod.inr (ιH c))⁻¹ * Monoid.Coprod.inl (ιG c) ∈ amalgamRel ιG ιH := by
    simpa [mul_assoc] using hconj
  simpa [mul_inv_rev] using (amalgamRel ιG ιH).inv_mem hconj'

private lemma amalgam_embeddings (G H C : Type) [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH) :
    Function.Injective (amalgamInl ιG ιH) ∧
    Function.Injective (amalgamInr ιG ιH) ∧
    (∀ c : C, amalgamInl ιG ιH (ιG c) = amalgamInr ιG ιH (ιH c)) ∧
    (amalgamInl ιG ιH).range ⊓ (amalgamInr ιG ιH).range = amalgamSubgroup ιG ιH := by
  classical
  let e₀ : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2} := ⟨(1, []), trivial⟩
  have hinjG : Function.Injective (amalgamInl ιG ιH) := by
    intro g₁ g₂ h
    have hact := congrArg (fun x => (vdwHom ιG ιH hιG hιH x e₀).1) h
    change (actGFun ιG ιH g₁ e₀).1 = (actGFun ιG ιH g₂ e₀).1 at hact
    dsimp only [actGFun, e₀] at hact
    simp only [map_one, mul_one] at hact
    by_cases h1 : rightRep ιG g₁ = 1 <;> by_cases h2 : rightRep ιG g₂ = 1
    · rw [dif_pos h1, dif_pos h2] at hact
      have hq : rightQuot ιG g₁ = rightQuot ιG g₂ := congrArg Prod.fst hact
      rw [← rightQuot_mul_rightRep ιG g₁, ← rightQuot_mul_rightRep ιG g₂, h1, h2, hq]
    · rw [dif_pos h1, dif_neg h2] at hact
      exact False.elim (List.cons_ne_nil _ _ (congrArg Prod.snd hact).symm)
    · rw [dif_neg h1, dif_pos h2] at hact
      exact False.elim (List.cons_ne_nil _ _ (congrArg Prod.snd hact))
    · rw [dif_neg h1, dif_neg h2] at hact
      have hq : rightQuot ιG g₁ = rightQuot ιG g₂ := congrArg Prod.fst hact
      have hr : rightRep ιG g₁ = rightRep ιG g₂ := by
        have hs := congrArg Prod.snd hact
        injection hs with ha _
        injection ha
      rw [← rightQuot_mul_rightRep ιG g₁, ← rightQuot_mul_rightRep ιG g₂, hq, hr]
  have hinjH : Function.Injective (amalgamInr ιG ιH) := by
    intro h₁ h₂ h
    have hact := congrArg (fun x => (vdwHom ιG ιH hιG hιH x e₀).1) h
    change (actHFun ιG ιH h₁ e₀).1 = (actHFun ιG ιH h₂ e₀).1 at hact
    dsimp only [actHFun, e₀] at hact
    simp only [map_one, mul_one] at hact
    by_cases hr1 : rightRep ιH h₁ = 1 <;> by_cases hr2 : rightRep ιH h₂ = 1
    · rw [dif_pos hr1, dif_pos hr2] at hact
      have hq : rightQuot ιH h₁ = rightQuot ιH h₂ := congrArg Prod.fst hact
      rw [← rightQuot_mul_rightRep ιH h₁, ← rightQuot_mul_rightRep ιH h₂, hr1, hr2, hq]
    · rw [dif_pos hr1, dif_neg hr2] at hact
      exact False.elim (List.cons_ne_nil _ _ (congrArg Prod.snd hact).symm)
    · rw [dif_neg hr1, dif_pos hr2] at hact
      exact False.elim (List.cons_ne_nil _ _ (congrArg Prod.snd hact))
    · rw [dif_neg hr1, dif_neg hr2] at hact
      have hq : rightQuot ιH h₁ = rightQuot ιH h₂ := congrArg Prod.fst hact
      have hr : rightRep ιH h₁ = rightRep ιH h₂ := by
        have hs := congrArg Prod.snd hact
        injection hs with ha _
        injection ha
      rw [← rightQuot_mul_rightRep ιH h₁, ← rightQuot_mul_rightRep ιH h₂, hq, hr]
  refine ⟨hinjG, hinjH, amalgamInl_eq_amalgamInr ιG ιH, ?_⟩
  ext w
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, amalgamSubgroup, MonoidHom.comp_apply]
  constructor
  · rintro ⟨⟨g, rfl⟩, ⟨h, hgh⟩⟩
    have hact := congrArg (fun x => (vdwHom ιG ιH hιG hιH x e₀).1.2) hgh
    change (actHFun ιG ιH h e₀).1.2 = (actGFun ιG ιH g e₀).1.2 at hact
    dsimp only [actGFun, actHFun, e₀] at hact
    simp only [map_one, mul_one] at hact
    by_cases hg : rightRep ιG g = 1
    · rcases (rightRep_eq_one_iff ιG g).mp hg with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · by_cases hh : rightRep ιH h = 1
      · rw [dif_pos hh, dif_neg hg] at hact
        exact False.elim (List.cons_ne_nil _ _ hact.symm)
      · rw [dif_neg hh, dif_neg hg] at hact
        injection hact with ha _
        cases ha
  · rintro ⟨c, rfl⟩
    exact ⟨⟨ιG c, rfl⟩, ⟨ιH c, (amalgamInl_eq_amalgamInr ιG ιH c).symm⟩⟩

end VanDerWaerden

section NormalFormAndMalnormality

private def evalWord {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) : List (G ⊕ H) → AmalgamProd ιG ιH
  | [] => 1
  | Sum.inl g :: t => amalgamInl ιG ιH g * evalWord ιG ιH t
  | Sum.inr h :: t => amalgamInr ιG ιH h * evalWord ιG ιH t

private lemma evalWord_append {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (u v : List (G ⊕ H)) :
    evalWord ιG ιH (u ++ v) = evalWord ιG ιH u * evalWord ιG ιH v := by
  induction u with
  | nil => simp [evalWord]
  | cons a t ih =>
    cases a <;> simp [evalWord, ih, mul_assoc]

private lemma eval_actGFun {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (g : G)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    amalgamInl ιG ιH g * (amalgamInl ιG ιH (ιG p.1.1) * evalWord ιG ιH p.1.2) =
      amalgamInl ιG ιH (ιG (actGFun ιG ιH g p).1.1) * evalWord ιG ιH (actGFun ιG ιH g p).1.2 := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  cases w with
  | nil =>
    dsimp only [actGFun]
    split_ifs with hr
    · simp only [evalWord, mul_one, ← map_mul]
      congr 1
      have h := rightQuot_mul_rightRep ιG (g * ιG c)
      rw [hr, mul_one] at h
      exact h.symm
    · simp only [evalWord, mul_one, ← map_mul]
      congr 1
      exact (rightQuot_mul_rightRep ιG (g * ιG c)).symm
  | cons a t =>
    cases a with
    | inl g₁ =>
      dsimp only [actGFun]
      split_ifs with hr
      · simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 2
        have h := rightQuot_mul_rightRep ιG (g * ιG c * g₁)
        rw [hr, mul_one] at h
        exact h.symm
      · simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 2
        exact (rightQuot_mul_rightRep ιG (g * ιG c * g₁)).symm
    | inr h₁ =>
      dsimp only [actGFun]
      split_ifs with hr
      · simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 3
        have h := rightQuot_mul_rightRep ιG (g * ιG c)
        rw [hr, mul_one] at h
        exact h.symm
      · simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 3
        exact (rightQuot_mul_rightRep ιG (g * ιG c)).symm

private lemma eval_actHFun {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (h : H)
    (p : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2}) :
    amalgamInr ιG ιH h * (amalgamInl ιG ιH (ιG p.1.1) * evalWord ιG ιH p.1.2) =
      amalgamInl ιG ιH (ιG (actHFun ιG ιH h p).1.1) * evalWord ιG ιH (actHFun ιG ιH h p).1.2 := by
  classical
  rcases p with ⟨⟨c, w⟩, hw⟩
  rw [amalgamInl_eq_amalgamInr ιG ιH c]
  cases w with
  | nil =>
    dsimp only [actHFun]
    split_ifs with hr
    · rw [amalgamInl_eq_amalgamInr]
      simp only [evalWord, mul_one, ← map_mul]
      congr 1
      have hq := rightQuot_mul_rightRep ιH (h * ιH c)
      rw [hr, mul_one] at hq
      exact hq.symm
    · rw [amalgamInl_eq_amalgamInr]
      simp only [evalWord, mul_one, ← map_mul]
      congr 1
      exact (rightQuot_mul_rightRep ιH (h * ιH c)).symm
  | cons a t =>
    cases a with
    | inr h₁ =>
      dsimp only [actHFun]
      split_ifs with hr
      · rw [amalgamInl_eq_amalgamInr]
        simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 2
        have hq := rightQuot_mul_rightRep ιH (h * ιH c * h₁)
        rw [hr, mul_one] at hq
        exact hq.symm
      · rw [amalgamInl_eq_amalgamInr]
        simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 2
        exact (rightQuot_mul_rightRep ιH (h * ιH c * h₁)).symm
    | inl g₁ =>
      dsimp only [actHFun]
      split_ifs with hr
      · rw [amalgamInl_eq_amalgamInr]
        simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 3
        have hq := rightQuot_mul_rightRep ιH (h * ιH c)
        rw [hr, mul_one] at hq
        exact hq.symm
      · rw [amalgamInl_eq_amalgamInr]
        simp only [evalWord, ← mul_assoc, ← map_mul]
        congr 3
        exact (rightQuot_mul_rightRep ιH (h * ιH c)).symm

private lemma eq_eval_vdwHom {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH)
    (w : AmalgamProd ιG ιH) :
    let nf := vdwHom ιG ιH hιG hιH w ⟨(1, []), trivial⟩
    w = amalgamInl ιG ιH (ιG nf.1.1) * evalWord ιG ιH nf.1.2 := by
  let e₀ : {p : C × List (G ⊕ H) // IsReducedWord ιG ιH p.2} := ⟨(1, []), trivial⟩
  let P : AmalgamProd ιG ιH → Prop := fun x =>
    x = amalgamInl ιG ιH (ιG (vdwHom ιG ιH hιG hιH x e₀).1.1) *
      evalWord ιG ιH (vdwHom ιG ιH hιG hιH x e₀).1.2
  change P w
  have h1 : P 1 := by
    simp [P, e₀, evalWord]
  have hmul_inl : ∀ (g : G) (x : AmalgamProd ιG ιH), P x → P (amalgamInl ιG ιH g * x) := by
    intro g x hx
    dsimp only [P] at hx ⊢
    rw [map_mul, Equiv.Perm.mul_apply, vdwHom_inl]
    conv_lhs => rw [hx]
    exact eval_actGFun ιG ιH g (vdwHom ιG ιH hιG hιH x e₀)
  have hmul_inr : ∀ (h : H) (x : AmalgamProd ιG ιH), P x → P (amalgamInr ιG ιH h * x) := by
    intro h x hx
    dsimp only [P] at hx ⊢
    rw [map_mul, Equiv.Perm.mul_apply, vdwHom_inr]
    conv_lhs => rw [hx]
    exact eval_actHFun ιG ιH h (vdwHom ιG ιH hιG hιH x e₀)
  refine QuotientGroup.induction_on w fun z => ?_
  have hcop : ∀ y : Monoid.Coprod G H,
      P (QuotientGroup.mk y) → P (QuotientGroup.mk (z * y)) := by
    induction z using Monoid.Coprod.induction_on with
    | inl g =>
      intro y hy
      have hq : (QuotientGroup.mk (Monoid.Coprod.inl g * y) : AmalgamProd ιG ιH) =
          amalgamInl ιG ιH g * QuotientGroup.mk y := rfl
      rw [hq]
      exact hmul_inl g _ hy
    | inr h =>
      intro y hy
      have hq : (QuotientGroup.mk (Monoid.Coprod.inr h * y) : AmalgamProd ιG ιH) =
          amalgamInr ιG ιH h * QuotientGroup.mk y := rfl
      rw [hq]
      exact hmul_inr h _ hy
    | mul z₁ z₂ ih₁ ih₂ =>
      intro y hy
      rw [mul_assoc]
      exact ih₁ _ (ih₂ _ hy)
  simpa using hcop 1 h1

private def letterNotMem {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) : G ⊕ H → Prop
  | Sum.inl g => g ∉ ιG.range
  | Sum.inr h => h ∉ ιH.range

private def IsAltWord {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) : List (G ⊕ H) → Prop
  | [] => True
  | [Sum.inl g] => g ∉ ιG.range
  | [Sum.inr h] => h ∉ ιH.range
  | Sum.inl g :: Sum.inr h :: t => g ∉ ιG.range ∧ IsAltWord ιG ιH (Sum.inr h :: t)
  | Sum.inr h :: Sum.inl g :: t => h ∉ ιH.range ∧ IsAltWord ιG ιH (Sum.inl g :: t)
  | Sum.inl _ :: Sum.inl _ :: _ => False
  | Sum.inr _ :: Sum.inr _ :: _ => False

private lemma vdwHom_evalWord_alt {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH)
    (u : List (G ⊕ H)) (hu : IsAltWord ιG ιH u) :
    let l := (vdwHom ιG ιH hιG hιH (evalWord ιG ιH u) ⟨(1, []), trivial⟩).1.2
    l.length = u.length ∧
    (∀ a t, u = a :: t → ∃ b l', l = b :: l' ∧ b.isLeft = a.isLeft) := by
  classical
  induction u with
  | nil =>
    simp [evalWord]
  | cons a t ih =>
    cases a with
    | inl g =>
      cases t with
      | nil =>
        have hg : g ∉ ιG.range := hu
        have hr : rightRep ιG g ≠ 1 := by
          rw [ne_eq, rightRep_eq_one_iff]
          exact hg
        simp [evalWord, vdwHom_inl, actG, actGFun, hr]
      | cons b t' =>
        cases b with
        | inl _ => exact False.elim hu
        | inr h₁ =>
          have hg : g ∉ ιG.range := hu.1
          have iht := ih hu.2
          set p := vdwHom ιG ιH hιG hιH (evalWord ιG ιH (Sum.inr h₁ :: t')) ⟨(1, []), trivial⟩
          obtain ⟨b', l', hl', hside⟩ := iht.2 (Sum.inr h₁) t' rfl
          have hb' : ∃ h', b' = Sum.inr h' := by
            cases b' with
            | inl _ => simp at hside
            | inr h' => exact ⟨h', rfl⟩
          rcases hb' with ⟨h', rfl⟩
          have hr : rightRep ιG (g * ιG p.1.1) ≠ 1 := by
            rw [ne_eq, rightRep_eq_one_iff]
            intro hmem
            have : g ∈ ιG.range := by
              simpa [mul_assoc] using ιG.range.mul_mem hmem (ιG.range.inv_mem ⟨p.1.1, rfl⟩)
            exact hg this
          have hstep : (vdwHom ιG ιH hιG hιH (evalWord ιG ιH (Sum.inl g :: Sum.inr h₁ :: t'))
              ⟨(1, []), trivial⟩).1.2 =
              Sum.inl (rightRep ιG (g * ιG p.1.1)) :: Sum.inr h' :: l' := by
            rw [evalWord, map_mul, Equiv.Perm.mul_apply, vdwHom_inl]
            change (actGFun ιG ιH g p).1.2 = _
            rcases p with ⟨⟨c, l⟩, hl⟩
            dsimp only at hl' hr ⊢
            subst hl'
            simp [actGFun, hr]
          refine ⟨?_, ?_⟩
          · rw [hstep]
            have hlen : (Sum.inr h' :: l').length = (Sum.inr h₁ :: t').length := by
              rw [← hl']; exact iht.1
            simp [hlen]
          · intro a₀ t₀ heq
            injection heq with ha _
            subst ha
            exact ⟨Sum.inl (rightRep ιG (g * ιG p.1.1)), Sum.inr h' :: l', hstep, rfl⟩
    | inr h =>
      cases t with
      | nil =>
        have hh : h ∉ ιH.range := hu
        have hr : rightRep ιH h ≠ 1 := by
          rw [ne_eq, rightRep_eq_one_iff]
          exact hh
        simp [evalWord, vdwHom_inr, actH, actHFun, hr]
      | cons b t' =>
        cases b with
        | inr _ => exact False.elim hu
        | inl g₁ =>
          have hh : h ∉ ιH.range := hu.1
          have iht := ih hu.2
          set p := vdwHom ιG ιH hιG hιH (evalWord ιG ιH (Sum.inl g₁ :: t')) ⟨(1, []), trivial⟩
          obtain ⟨b', l', hl', hside⟩ := iht.2 (Sum.inl g₁) t' rfl
          have hb' : ∃ g', b' = Sum.inl g' := by
            cases b' with
            | inr _ => simp at hside
            | inl g' => exact ⟨g', rfl⟩
          rcases hb' with ⟨g', rfl⟩
          have hr : rightRep ιH (h * ιH p.1.1) ≠ 1 := by
            rw [ne_eq, rightRep_eq_one_iff]
            intro hmem
            have : h ∈ ιH.range := by
              simpa [mul_assoc] using ιH.range.mul_mem hmem (ιH.range.inv_mem ⟨p.1.1, rfl⟩)
            exact hh this
          have hstep : (vdwHom ιG ιH hιG hιH (evalWord ιG ιH (Sum.inr h :: Sum.inl g₁ :: t'))
              ⟨(1, []), trivial⟩).1.2 =
              Sum.inr (rightRep ιH (h * ιH p.1.1)) :: Sum.inl g' :: l' := by
            rw [evalWord, map_mul, Equiv.Perm.mul_apply, vdwHom_inr]
            change (actHFun ιG ιH h p).1.2 = _
            rcases p with ⟨⟨c, l⟩, hl⟩
            dsimp only at hl' hr ⊢
            subst hl'
            simp [actHFun, hr]
          refine ⟨?_, ?_⟩
          · rw [hstep]
            have hlen : (Sum.inl g' :: l').length = (Sum.inl g₁ :: t').length := by
              rw [← hl']; exact iht.1
            simp [hlen]
          · intro a₀ t₀ heq
            injection heq with ha _
            subst ha
            exact ⟨Sum.inr (rightRep ιH (h * ιH p.1.1)), Sum.inl g' :: l', hstep, rfl⟩

private def invLetter {G H : Type*} [Group G] [Group H] : G ⊕ H → G ⊕ H
  | Sum.inl g => Sum.inl g⁻¹
  | Sum.inr h => Sum.inr h⁻¹

private def invWord {G H : Type*} [Group G] [Group H] (l : List (G ⊕ H)) : List (G ⊕ H) :=
  l.reverse.map invLetter

private lemma evalWord_invWord {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (l : List (G ⊕ H)) :
    evalWord ιG ιH (invWord l) = (evalWord ιG ιH l)⁻¹ := by
  induction l with
  | nil => simp [invWord, evalWord]
  | cons a t ih =>
    rw [invWord, List.reverse_cons, List.map_append, evalWord_append, ← invWord, ih]
    cases a <;> simp [invLetter, evalWord, mul_inv_rev]

private lemma isAltWord_of_isReducedWord {G H C : Type*} [Group G] [Group H] [Group C]
    {ιG : C →* G} {ιH : C →* H} {l : List (G ⊕ H)} (hl : IsReducedWord ιG ιH l) :
    IsAltWord ιG ιH l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases a with
    | inl g =>
      cases t with
      | nil =>
        intro hmem
        exact hl.1 (hl.2.symm.trans ((rightRep_eq_one_iff ιG g).mpr hmem))
      | cons b t' =>
        cases b with
        | inl _ => exact False.elim hl
        | inr h₁ =>
          refine ⟨fun hmem => hl.1 (hl.2.1.symm.trans ((rightRep_eq_one_iff ιG g).mpr hmem)),
            ih hl.2.2⟩
    | inr h =>
      cases t with
      | nil =>
        intro hmem
        exact hl.1 (hl.2.symm.trans ((rightRep_eq_one_iff ιH h).mpr hmem))
      | cons b t' =>
        cases b with
        | inr _ => exact False.elim hl
        | inl g₁ =>
          refine ⟨fun hmem => hl.1 (hl.2.1.symm.trans ((rightRep_eq_one_iff ιH h).mpr hmem)),
            ih hl.2.2⟩

private lemma isAltWord_cons_of_ne {G H C : Type*} [Group G] [Group H] [Group C]
    {ιG : C →* G} {ιH : C →* H} {a : G ⊕ H} {t : List (G ⊕ H)}
    (ha : letterNotMem ιG ιH a)
    (ht : IsAltWord ιG ιH t)
    (hside : ∀ b t', t = b :: t' → a.isLeft ≠ b.isLeft) :
    IsAltWord ιG ιH (a :: t) := by
  cases a with
  | inl g =>
    cases t with
    | nil => exact ha
    | cons b t' =>
      cases b with
      | inl _ => exact False.elim (hside _ _ rfl rfl)
      | inr _ => exact ⟨ha, ht⟩
  | inr h =>
    cases t with
    | nil => exact ha
    | cons b t' =>
      cases b with
      | inr _ => exact False.elim (hside _ _ rfl rfl)
      | inl _ => exact ⟨ha, ht⟩

private lemma isAltWord_append {G H C : Type*} [Group G] [Group H] [Group C]
    {ιG : C →* G} {ιH : C →* H} {u v : List (G ⊕ H)}
    (hu : IsAltWord ιG ιH u) (hv : IsAltWord ιG ιH v)
    (hjoin : ∀ a b, u.getLast? = some a → v.head? = some b → a.isLeft ≠ b.isLeft) :
    IsAltWord ιG ιH (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons a t ih =>
    cases t with
    | nil =>
      refine isAltWord_cons_of_ne ?_ hv ?_
      · cases a <;> exact hu
      · intro b t' hv'
        exact hjoin a b rfl (by change v = b :: t' at hv'; rw [hv']; rfl)
    | cons b t' =>
      have ha : letterNotMem ιG ιH a := by
        cases a <;> cases b <;> first | exact hu.1 | exact False.elim hu
      have ht : IsAltWord ιG ιH (b :: t') := by
        cases a <;> cases b <;> first | exact hu.2 | exact False.elim hu
      have hjoin' : ∀ a' b', (b :: t').getLast? = some a' → v.head? = some b' →
          a'.isLeft ≠ b'.isLeft := fun a' b' hl hv' => hjoin a' b' (by simpa using hl) hv'
      refine isAltWord_cons_of_ne ha (ih ht hjoin') ?_
      intro c r heq
      injection heq with hc _
      subst hc
      cases a <;> cases b <;> first | exact False.elim hu | simp

private lemma isAltWord_invWord {G H C : Type*} [Group G] [Group H] [Group C]
    {ιG : C →* G} {ιH : C →* H} {u : List (G ⊕ H)} (hu : IsAltWord ιG ιH u) :
    IsAltWord ιG ιH (invWord u) := by
  induction u with
  | nil => trivial
  | cons a t ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    cases t with
    | nil =>
      cases a with
      | inl g =>
        change g⁻¹ ∉ ιG.range
        intro h; exact hu (inv_inv g ▸ ιG.range.inv_mem h)
      | inr h =>
        change h⁻¹ ∉ ιH.range
        intro hm; exact hu (inv_inv h ▸ ιH.range.inv_mem hm)
    | cons b t' =>
      have ht : IsAltWord ιG ιH (b :: t') := by
        cases a <;> cases b <;> first | exact hu.2 | exact False.elim hu
      have ha_inv : IsAltWord ιG ιH [invLetter a] := by
        cases a with
        | inl g =>
          have hg : g ∉ ιG.range := by cases b <;> first | exact hu.1 | exact False.elim hu
          change g⁻¹ ∉ ιG.range
          intro hm; exact hg (inv_inv g ▸ ιG.range.inv_mem hm)
        | inr h =>
          have hh : h ∉ ιH.range := by cases b <;> first | exact hu.1 | exact False.elim hu
          change h⁻¹ ∉ ιH.range
          intro hm; exact hh (inv_inv h ▸ ιH.range.inv_mem hm)
      refine isAltWord_append (ih ht) ha_inv ?_
      intro x y hx hy
      have hy' : y = invLetter a := Option.some.inj hy.symm
      subst hy'
      have hx' : x = invLetter b := by
        have hrev : ((b :: t').reverse.map invLetter).getLast? = some (invLetter b) := by
          simp
        rw [hrev] at hx
        exact Option.some.inj hx.symm
      subst hx'
      cases a <;> cases b <;> first | exact False.elim hu | simp [invLetter]

private lemma isAltWord_prefix {G H C : Type*} [Group G] [Group H] [Group C]
    {ιG : C →* G} {ιH : C →* H} {u : List (G ⊕ H)} {a : G ⊕ H}
    (h : IsAltWord ιG ιH (u ++ [a])) :
    IsAltWord ιG ιH u ∧
    letterNotMem ιG ιH a ∧
    (∀ b, u.getLast? = some b → b.isLeft ≠ a.isLeft) := by
  induction u with
  | nil =>
    refine ⟨trivial, ?_, fun _ hb => by simp at hb⟩
    cases a <;> exact h
  | cons x t ih =>
    cases t with
    | nil =>
      cases x <;> cases a <;> first
        | exact False.elim h
        | exact ⟨h.1, h.2, fun b hb => by
            have : b = _ := Option.some.inj (by simpa using hb.symm)
            subst this; simp⟩
    | cons y t' =>
      have hx : letterNotMem ιG ιH x := by
        cases x <;> cases y <;> first | exact h.1 | exact False.elim h
      have ht' : IsAltWord ιG ιH ((y :: t') ++ [a]) := by
        cases x <;> cases y <;> first | exact h.2 | exact False.elim h
      obtain ⟨h1, h2, h3⟩ := ih ht'
      refine ⟨isAltWord_cons_of_ne hx h1 ?_, h2, fun b hb => h3 b (by simpa using hb)⟩
      intro c r heq
      injection heq with hc _
      subst hc
      cases x <;> cases y <;> first | exact False.elim h | simp

private lemma conj_alt_not_mem_amalgamSubgroup {G H C : Type*} [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH)
    (init : List (G ⊕ H)) (mid : G ⊕ H)
    (hinit : IsAltWord ιG ιH init)
    (hmid : letterNotMem ιG ιH mid)
    (hjoin : ∀ b, init.getLast? = some b → b.isLeft ≠ mid.isLeft) :
    evalWord ιG ιH init * evalWord ιG ιH [mid] * (evalWord ιG ιH init)⁻¹ ∉
      amalgamSubgroup ιG ιH := by
  have hmid_alt : IsAltWord ιG ιH [mid] := by cases mid <;> exact hmid
  have h1 : IsAltWord ιG ιH (init ++ [mid]) :=
    isAltWord_append hinit hmid_alt (fun a b ha hb => by
      have : b = mid := Option.some.inj (by simpa using hb.symm)
      subst this; exact hjoin a ha)
  have h2 : IsAltWord ιG ιH ((init ++ [mid]) ++ invWord init) := by
    refine isAltWord_append h1 (isAltWord_invWord hinit) ?_
    intro a b ha hb
    have ha' : a = mid := Option.some.inj (by simpa using ha.symm)
    subst ha'
    cases hrev : init.reverse with
    | nil => simp [invWord, hrev] at hb
    | cons z zs =>
      have hlast : init.getLast? = some z := by
        rw [List.getLast?_eq_head?_reverse, hrev]; rfl
      have hb' : b = invLetter z := Option.some.inj (by simpa [invWord, hrev] using hb.symm)
      subst hb'
      have hne := hjoin z hlast
      cases z <;> cases a <;> simp [invLetter] at hne ⊢
  have hlen := (vdwHom_evalWord_alt ιG ιH hιG hιH _ h2).1
  intro hmem
  rcases hmem with ⟨c, hc⟩
  have heq : evalWord ιG ιH ((init ++ [mid]) ++ invWord init) = amalgamInl ιG ιH (ιG c) := by
    rw [evalWord_append, evalWord_append, evalWord_invWord]
    exact hc.symm
  have hzero : (vdwHom ιG ιH hιG hιH (evalWord ιG ιH ((init ++ [mid]) ++ invWord init))
      ⟨(1, []), trivial⟩).1.2.length = 0 := by
    rw [heq, vdwHom_inl]
    change (actGFun ιG ιH (ιG c) ⟨(1, []), trivial⟩).1.2.length = 0
    rw [actGFun_amalg ιG ιH hιG c]
    rfl
  rw [hlen] at hzero
  simp at hzero

private lemma malnormal_conj_mem_inr (G H C : Type) [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (hιG : Function.Injective ιG) (hιH : Function.Injective ιH)
    (hmal : IsMalnormal ιG.range) :
    ∀ w : AmalgamProd ιG ιH,
      (∃ x ∈ amalgamSubgroup ιG ιH, x ≠ 1 ∧ w * x * w⁻¹ ∈ amalgamSubgroup ιG ιH) →
      w ∈ (amalgamInr ιG ιH).range := by
  intro w
  rintro ⟨_, ⟨d, rfl⟩, hne, hconj⟩
  have hd : d ≠ 1 := fun h => hne (by simp [h])
  set nf := vdwHom ιG ιH hιG hιH w ⟨(1, []), trivial⟩
  have hw : w = amalgamInl ιG ιH (ιG nf.1.1) * evalWord ιG ιH nf.1.2 :=
    eq_eval_vdwHom ιG ιH hιG hιH w
  have hconj' : evalWord ιG ιH nf.1.2 * amalgamInl ιG ιH (ιG d) * (evalWord ιG ιH nf.1.2)⁻¹ ∈
      amalgamSubgroup ιG ιH := by
    rw [hw] at hconj
    have h1 : amalgamInl ιG ιH (ιG nf.1.1) ∈ amalgamSubgroup ιG ιH := ⟨nf.1.1, rfl⟩
    have h2 := (amalgamSubgroup ιG ιH).mul_mem ((amalgamSubgroup ιG ιH).inv_mem h1)
      ((amalgamSubgroup ιG ιH).mul_mem hconj h1)
    simpa [mul_assoc, mul_inv_rev] using h2
  have halt : IsAltWord ιG ιH nf.1.2 := isAltWord_of_isReducedWord nf.2
  have hword_inr : ∀ (l : List (G ⊕ H)), IsAltWord ιG ιH l →
      ∀ (d₀ : C), d₀ ≠ 1 →
      evalWord ιG ιH l * amalgamInl ιG ιH (ιG d₀) * (evalWord ιG ιH l)⁻¹ ∈
        amalgamSubgroup ιG ιH →
      l = [] ∨ ∃ h : H, l = [Sum.inr h] := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ _ _ _; exact Or.inl rfl
    | append_singleton init a ih =>
      intro hl d₀ hd₀ hmem
      obtain ⟨hinit, ha, hjoin⟩ := isAltWord_prefix hl
      cases a with
      | inl g =>
        have hg : g ∉ ιG.range := ha
        have hmid : g * ιG d₀ * g⁻¹ ∉ ιG.range := fun h =>
          hd₀ (hιG ((hmal g hg (ιG d₀) ⟨d₀, rfl⟩ h).trans (map_one ιG).symm))
        have heq : evalWord ιG ιH init * evalWord ιG ιH [Sum.inl (g * ιG d₀ * g⁻¹)] *
              (evalWord ιG ιH init)⁻¹ =
            evalWord ιG ιH (init ++ [Sum.inl g]) * amalgamInl ιG ιH (ιG d₀) *
              (evalWord ιG ιH (init ++ [Sum.inl g]))⁻¹ := by
          rw [evalWord_append]
          simp [evalWord, mul_assoc, mul_inv_rev]
        exact False.elim (conj_alt_not_mem_amalgamSubgroup ιG ιH hιG hιH init
          (Sum.inl (g * ιG d₀ * g⁻¹)) hinit hmid hjoin (heq.symm ▸ hmem))
      | inr h =>
        cases init with
        | nil => exact Or.inr ⟨h, rfl⟩
        | cons x xs =>
          by_cases hmid : h * ιH d₀ * h⁻¹ ∈ ιH.range
          · rcases hmid with ⟨d₁, hd₁⟩
            have hd₁_ne : d₁ ≠ 1 := by
              intro h1
              rw [h1, map_one] at hd₁
              have h0 : ιH d₀ = 1 := by
                have := congrArg (fun z => h⁻¹ * z * h) hd₁.symm
                simpa [mul_assoc] using this
              exact hd₀ (hιH (h0.trans (map_one ιH).symm))
            have heq : evalWord ιG ιH (x :: xs) * amalgamInl ιG ιH (ιG d₁) *
                  (evalWord ιG ιH (x :: xs))⁻¹ =
                evalWord ιG ιH ((x :: xs) ++ [Sum.inr h]) * amalgamInl ιG ιH (ιG d₀) *
                  (evalWord ιG ιH ((x :: xs) ++ [Sum.inr h]))⁻¹ := by
              rw [evalWord_append, amalgamInl_eq_amalgamInr ιG ιH d₁,
                amalgamInl_eq_amalgamInr ιG ιH d₀, hd₁]
              simp [evalWord, mul_assoc, mul_inv_rev]
            rcases ih hinit d₁ hd₁_ne (heq.symm ▸ hmem) with hnil | ⟨h', hsing⟩
            · simp at hnil
            · have hlast : (x :: xs).getLast? = some (Sum.inr h') := by rw [hsing]; rfl
              exact False.elim (hjoin (Sum.inr h') hlast rfl)
          · have heq : evalWord ιG ιH (x :: xs) * evalWord ιG ιH [Sum.inr (h * ιH d₀ * h⁻¹)] *
                  (evalWord ιG ιH (x :: xs))⁻¹ =
                evalWord ιG ιH ((x :: xs) ++ [Sum.inr h]) * amalgamInl ιG ιH (ιG d₀) *
                  (evalWord ιG ιH ((x :: xs) ++ [Sum.inr h]))⁻¹ := by
              rw [evalWord_append, amalgamInl_eq_amalgamInr ιG ιH d₀]
              simp [evalWord, mul_assoc, mul_inv_rev]
            exact False.elim (conj_alt_not_mem_amalgamSubgroup ιG ιH hιG hιH (x :: xs)
              (Sum.inr (h * ιH d₀ * h⁻¹)) hinit hmid hjoin (heq.symm ▸ hmem))
  rcases hword_inr nf.1.2 halt d hd hconj' with hnil | ⟨h, hsing⟩
  · rw [hw, hnil, evalWord, mul_one, amalgamInl_eq_amalgamInr]
    exact ⟨ιH nf.1.1, rfl⟩
  · rw [hw, hsing]
    exact ⟨ιH nf.1.1 * h, by simp [evalWord, amalgamInl_eq_amalgamInr]⟩

end NormalFormAndMalnormality

section HeightTransfer

private lemma height_transfer (G H C : Type) [Group G] [Group H] [Group C]
    (ιG : C →* G) (ιH : C →* H) (m : ℕ)
    (hιG : Function.Injective ιG) (hιH : Function.Injective ιH)
    (hmal : IsMalnormal ιG.range) (hH : HasHeightLe ιH.range m) :
    HasHeightLe (amalgamSubgroup ιG ιH) m := by
  intro g hcoset
  set S : Set (AmalgamProd ιG ιH) :=
    {x | ∀ i : Fin (m + 1), (g i)⁻¹ * x * g i ∈ amalgamSubgroup ιG ιH}
  by_cases htriv : ∀ x ∈ S, x = 1
  · exact (Set.finite_singleton (1 : AmalgamProd ιG ιH)).subset fun x hx => htriv x hx
  · push Not at htriv
    rcases htriv with ⟨x₀, hx₀S, hx₀_ne⟩
    have hinjH : Function.Injective (amalgamInr ιG ιH) :=
      (amalgam_embeddings G H C ιG ιH hιG hιH).2.1
    let u : Fin (m + 1) → AmalgamProd ιG ιH := fun i => (g 0)⁻¹ * g i
    let y₀ : AmalgamProd ιG ιH := (g 0)⁻¹ * x₀ * g 0
    have hy₀_mem : y₀ ∈ amalgamSubgroup ιG ιH := hx₀S 0
    have hy₀_ne : y₀ ≠ 1 := by
      intro h1
      apply hx₀_ne
      have := congrArg (fun z => g 0 * z * (g 0)⁻¹) h1
      simpa [y₀, mul_assoc] using this
    have hu_mem : ∀ i : Fin (m + 1), u i ∈ (amalgamInr ιG ιH).range := by
      intro i
      have hconj : (u i)⁻¹ * y₀ * ((u i)⁻¹)⁻¹ ∈ amalgamSubgroup ιG ιH := by
        simpa [u, y₀, mul_assoc, mul_inv_rev] using hx₀S i
      have hinv := malnormal_conj_mem_inr G H C ιG ιH hιG hιH hmal (u i)⁻¹
        ⟨y₀, hy₀_mem, hy₀_ne, hconj⟩
      simpa using (amalgamInr ιG ιH).range.inv_mem hinv
    let h : Fin (m + 1) → H := fun i => (hu_mem i).choose
    have hh : ∀ i, amalgamInr ιG ιH (h i) = u i := fun i => (hu_mem i).choose_spec
    have hh_coset : ∀ i j : Fin (m + 1), i ≠ j → (h i)⁻¹ * h j ∉ ιH.range := by
      intro i j hij ⟨c, hc⟩
      apply hcoset i j hij
      refine ⟨c, ?_⟩
      calc amalgamInl ιG ιH (ιG c) = amalgamInr ιG ιH (ιH c) := amalgamInl_eq_amalgamInr ιG ιH c
        _ = amalgamInr ιG ιH ((h i)⁻¹ * h j) := by rw [hc]
        _ = (u i)⁻¹ * u j := by rw [map_mul, map_inv, hh i, hh j]
        _ = (g i)⁻¹ * g j := by simp [u, mul_assoc]
    have hT_fin : ({z : H | ∀ i : Fin (m + 1), (h i)⁻¹ * z * h i ∈ ιH.range}).Finite :=
      hH h hh_coset
    refine (hT_fin.image (fun z : H => g 0 * amalgamInr ιG ιH z * (g 0)⁻¹)).subset ?_
    intro x hx
    rcases hx 0 with ⟨c₀, hc₀⟩
    dsimp only [MonoidHom.comp_apply] at hc₀
    refine ⟨ιH c₀, ?_, ?_⟩
    · intro i
      rcases hx i with ⟨cᵢ, hcᵢ⟩
      dsimp only [MonoidHom.comp_apply] at hcᵢ
      refine ⟨cᵢ, hinjH ?_⟩
      calc amalgamInr ιG ιH (ιH cᵢ) = amalgamInl ιG ιH (ιG cᵢ) :=
            (amalgamInl_eq_amalgamInr ιG ιH cᵢ).symm
        _ = (g i)⁻¹ * x * g i := hcᵢ
        _ = (u i)⁻¹ * ((g 0)⁻¹ * x * g 0) * u i := by simp [u, mul_assoc]
        _ = (u i)⁻¹ * amalgamInl ιG ιH (ιG c₀) * u i := by rw [← hc₀]
        _ = amalgamInr ιG ιH ((h i)⁻¹ * ιH c₀ * h i) := by
            rw [amalgamInl_eq_amalgamInr, map_mul, map_mul, map_inv, hh i]
    · dsimp only
      rw [← amalgamInl_eq_amalgamInr, hc₀]
      simp [mul_assoc]

private lemma height_basic_properties (Γ : Type) [Group Γ] (K : Subgroup Γ) :
    ((K : Set Γ).Finite → HasHeightLe K 0) ∧
    (IsMalnormal K → HasHeightLe K 1) ∧
    (HasHeightLe K 1 → ∀ g : Γ, g ∉ K → ({x : Γ | x ∈ K ∧ g⁻¹ * x * g ∈ K}).Finite) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hfin g _
    refine (hfin.image (fun k : Γ => g 0 * k * (g 0)⁻¹)).subset ?_
    intro x hx
    exact ⟨(g 0)⁻¹ * x * g 0, hx 0, by simp [mul_assoc]⟩
  · intro hmal g hcoset
    refine (Set.finite_singleton (1 : Γ)).subset ?_
    intro x hx
    have hne : (g 1)⁻¹ * g 0 ∉ K := hcoset 1 0 (by decide)
    have hconj : ((g 1)⁻¹ * g 0) * ((g 0)⁻¹ * x * g 0) * ((g 1)⁻¹ * g 0)⁻¹ ∈ K := by
      simpa [mul_assoc] using hx 1
    have h1 : (g 0)⁻¹ * x * g 0 = 1 := hmal _ hne _ (hx 0) hconj
    have := congrArg (fun z => g 0 * z * (g 0)⁻¹) h1
    simpa [mul_assoc] using this
  · intro h1 g hg
    let f : Fin 2 → Γ := fun i => if i = 0 then 1 else g
    have hcoset : ∀ i j : Fin 2, i ≠ j → (f i)⁻¹ * f j ∉ K := by
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hij rfl)
      | ⟨0, _⟩, ⟨1, _⟩ => simpa [f] using hg
      | ⟨1, _⟩, ⟨0, _⟩ => simpa [f] using fun h => hg (inv_inv g ▸ K.inv_mem h)
      | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
    refine (h1 f hcoset).subset ?_
    intro x hx i
    match i with
    | ⟨0, _⟩ => simpa [f] using hx.1
    | ⟨1, _⟩ => simpa [f] using hx.2

end HeightTransfer

end OMA.P_mo_496565

open OMA.P_mo_496565 OMA.S_mo_496565 in
theorem OMA.solution : type_of% @OMA.S_mo_496565.main :=
  ⟨amalgam_embeddings, malnormal_conj_mem_inr, height_transfer, height_basic_properties⟩
