import OMAStatements.S_mo_264121

namespace OMA.S_mo_264121

/-! ### Elementary Field & Ring Helpers (zero extra imports) -/

private theorem neg_eq_of_add_eq_zero' {R : Type} [CommRing R] {a b : R}
    (h : a + b = 0) : -a = b := by
  calc -a = -a + 0 := (add_zero _).symm
    _ = -a + (a + b) := by rw [h]
    _ = (-a + a) + b := (add_assoc _ _ _).symm
    _ = 0 + b := by rw [neg_add_cancel]
    _ = b := zero_add _

private theorem neg_neg' {R : Type} [CommRing R] (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero' (neg_add_cancel a)

private theorem neg_zero' {R : Type} [CommRing R] : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero' (add_zero 0)

private theorem mul_neg' {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero'
  rw [← left_distrib, add_neg_cancel, mul_zero]

private theorem neg_mul' {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg', mul_comm]

private theorem neg_mul_neg' {R : Type} [CommRing R] (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

private theorem sub_zero' {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero', add_zero]

private theorem zero_sub' {R : Type} [CommRing R] (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem add_eq_zero_iff_eq_neg' {R : Type} [CommRing R] {a b : R} :
    a + b = 0 → b = -a := fun h => (neg_eq_of_add_eq_zero' h).symm

private theorem neg_eq_zero' {R : Type} [CommRing R] {a : R} (h : -a = 0) : a = 0 := by
  have := congrArg (fun x => -x) h
  rwa [neg_neg', neg_zero'] at this

private theorem one_ne_zero' {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  rcases exists_pair_ne k with ⟨x, y, hxy⟩
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private theorem mul_inv_cancel' {k : Type} [Field k] {a : k} (ha : a ≠ 0) :
    a * a⁻¹ = 1 :=
  Field.mul_inv_cancel a ha

private theorem inv_mul_cancel' {k : Type} [Field k] {a : k} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel' ha]

private theorem mul_ne_zero' {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro h
  apply hb
  calc b = 1 * b := (one_mul b).symm
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel' ha]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * 0 := by rw [h]
    _ = 0 := mul_zero _

private theorem eq_zero_or_eq_zero_of_mul_eq_zero' {k : Type} [Field k] [DecidableEq k]
    {a b : k} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exact absurd h (mul_ne_zero' ha hb)

private theorem inv_ne_zero' {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  apply one_ne_zero' (k := k)
  calc (1 : k) = a * a⁻¹ := (mul_inv_cancel' ha).symm
    _ = a * 0 := by rw [h]
    _ = 0 := mul_zero a

private theorem inv_one' {k : Type} [Field k] : (1 : k)⁻¹ = 1 := by
  calc (1 : k)⁻¹ = 1 * (1 : k)⁻¹ := (one_mul _).symm
    _ = 1 := mul_inv_cancel' one_ne_zero'

private theorem inv_mul_eq_inv_mul_inv' {k : Type} [Field k] {a b : k}
    (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := mul_ne_zero' ha hb
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹)
        = a * (b * (a⁻¹ * b⁻¹)) := mul_assoc _ _ _
      _ = a * ((b * a⁻¹) * b⁻¹) := by rw [mul_assoc b a⁻¹ b⁻¹]
      _ = a * ((a⁻¹ * b) * b⁻¹) := by rw [mul_comm b a⁻¹]
      _ = a * (a⁻¹ * (b * b⁻¹)) := by rw [mul_assoc a⁻¹ b b⁻¹]
      _ = (a * a⁻¹) * (b * b⁻¹) := (mul_assoc _ _ _).symm
      _ = 1 * 1 := by rw [mul_inv_cancel' ha, mul_inv_cancel' hb]
      _ = 1 := mul_one 1
  calc (a * b)⁻¹ = (a * b)⁻¹ * 1 := (mul_one _).symm
    _ = (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) := by rw [h1]
    _ = ((a * b)⁻¹ * (a * b)) * (a⁻¹ * b⁻¹) := (mul_assoc _ _ _).symm
    _ = 1 * (a⁻¹ * b⁻¹) := by rw [inv_mul_cancel' hab]
    _ = a⁻¹ * b⁻¹ := one_mul _

private theorem inv_inv_eq' {k : Type} [Field k] {a : k} (ha : a ≠ 0) : (a⁻¹)⁻¹ = a := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero' ha
  calc (a⁻¹)⁻¹ = (a * a⁻¹) * (a⁻¹)⁻¹ := by rw [mul_inv_cancel' ha, one_mul]
    _ = a * (a⁻¹ * (a⁻¹)⁻¹) := mul_assoc _ _ _
    _ = a * 1 := by rw [mul_inv_cancel' hi]
    _ = a := mul_one a

/-! ### Part 1: Algebraic Hartogs & `𝔾_m`-Invariant Rings on `𝔸² \ {0}` -/

private theorem part1_hartogs_inv :
    ∀ (R : Type) [CommRing R] (p : Laurent2 R),
      (isRegOnX p ∧ isRegOnY p ↔ isPoly2 p) ∧
      (isRegOnX p ∧ isGmInv p ↔ isPolyInXY p) ∧
      (isRegOnY p ∧ isGmInv p ↔ isPolyInXY p) ∧
      (isPoly2 p ∧ isGmInv p ↔ isPolyInXY p) := by
  intro R _ p
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hx, hy⟩ i j (hi | hj)
      · exact hy i j hi
      · exact hx i j hj
    · intro hp
      exact ⟨fun i j hj => hp i j (Or.inr hj), fun i j hi => hp i j (Or.inl hi)⟩
  · constructor
    · rintro ⟨hx, hinv⟩
      exact ⟨hinv, fun n hn => hx n n hn⟩
    · rintro ⟨hinv, hnn⟩
      refine ⟨fun i j hj => ?_, hinv⟩
      by_cases hij : i = j
      · subst hij; exact hnn i hj
      · exact hinv i j hij
  · constructor
    · rintro ⟨hy, hinv⟩
      exact ⟨hinv, fun n hn => hy n n hn⟩
    · rintro ⟨hinv, hnn⟩
      refine ⟨fun i j hi => ?_, hinv⟩
      by_cases hij : i = j
      · subst hij; exact hnn i hi
      · exact hinv i j hij
  · constructor
    · rintro ⟨hp, hinv⟩
      exact ⟨hinv, fun n hn => hp n n (Or.inl hn)⟩
    · rintro ⟨hinv, hnn⟩
      refine ⟨fun i j h => ?_, hinv⟩
      by_cases hij : i = j
      · subst hij
        rcases h with hi | hi <;> exact hnn i hi
      · exact hinv i j hij

private theorem part1_gm_action :
    ∀ (k : Type) [Field k] (p : k × k),
      gmAct (1 : k) p = p ∧
      (∀ α β : k, α ≠ 0 → β ≠ 0 → gmAct α (gmAct β p) = gmAct (α * β) p) ∧
      (∀ α : k, α ≠ 0 → (inPuncturedPlane (gmAct α p) ↔ inPuncturedPlane p)) := by
  intro k _ p
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [gmAct]
    rw [one_mul, inv_one', one_mul]
  · intro α β hα hβ
    dsimp only [gmAct]
    rw [← mul_assoc, ← mul_assoc, inv_mul_eq_inv_mul_inv' hα hβ]
  · intro α hα
    constructor
    · rintro (h1 | h2)
      · left; intro hx; apply h1; dsimp only [gmAct]; rw [hx, mul_zero]
      · right; intro hy; apply h2; dsimp only [gmAct]; rw [hy, mul_zero]
    · rintro (h1 | h2)
      · left; exact mul_ne_zero' hα h1
      · right; exact mul_ne_zero' (inv_ne_zero' hα) h2

/-! ### Part 2: Doubled-Origin Quotient & Refutation of `X // G = 𝔸¹` -/

private theorem gmAct_prod {k : Type} [Field k] {α : k} (hα : α ≠ 0) (p : k × k) :
    (gmAct α p).1 * (gmAct α p).2 = p.1 * p.2 := by
  dsimp only [gmAct]
  calc (α * p.1) * (α⁻¹ * p.2)
      = α * (p.1 * (α⁻¹ * p.2)) := mul_assoc _ _ _
    _ = α * ((p.1 * α⁻¹) * p.2) := by rw [mul_assoc p.1 α⁻¹ p.2]
    _ = α * ((α⁻¹ * p.1) * p.2) := by rw [mul_comm p.1 α⁻¹]
    _ = α * (α⁻¹ * (p.1 * p.2)) := by rw [mul_assoc α⁻¹ p.1 p.2]
    _ = (α * α⁻¹) * (p.1 * p.2) := (mul_assoc _ _ _).symm
    _ = 1 * (p.1 * p.2) := by rw [mul_inv_cancel' hα]
    _ = p.1 * p.2 := one_mul _

private theorem qDbl_gmAct' {k : Type} [Field k] [DecidableEq k]
    (α : k) (p : k × k) (hα : α ≠ 0) :
    qDbl (gmAct α p) = qDbl p := by
  dsimp only [qDbl]
  have hprod : (gmAct α p).1 * (gmAct α p).2 = p.1 * p.2 := gmAct_prod hα p
  by_cases h0 : p.1 * p.2 = 0
  · have h0' : (gmAct α p).1 * (gmAct α p).2 = 0 := by rw [hprod]; exact h0
    rw [dif_pos h0', dif_pos h0]
    by_cases hx : p.1 = 0
    · have hnx : ¬ p.1 ≠ 0 := fun h => h hx
      have hnx' : ¬ (gmAct α p).1 ≠ 0 := fun h => h (by dsimp only [gmAct]; rw [hx, mul_zero])
      rw [if_neg hnx', if_neg hnx]
    · have hx' : (gmAct α p).1 ≠ 0 := mul_ne_zero' hα hx
      rw [if_pos hx', if_pos hx]
  · have h0' : (gmAct α p).1 * (gmAct α p).2 ≠ 0 := by rw [hprod]; exact h0
    rw [dif_neg h0', dif_neg h0]
    congr 1

private theorem qDbl_eq_iff_orbit {k : Type} [Field k] [DecidableEq k]
    (p₁ p₂ : k × k) (hp₁ : inPuncturedPlane p₁) (hp₂ : inPuncturedPlane p₂) :
    qDbl p₁ = qDbl p₂ ↔ ∃ α : k, α ≠ 0 ∧ gmAct α p₁ = p₂ := by
  constructor
  · intro heq
    dsimp only [qDbl] at heq
    by_cases h1 : p₁.1 * p₁.2 = 0 <;> by_cases h2 : p₂.1 * p₂.2 = 0
    · rw [dif_pos h1, dif_pos h2] at heq
      by_cases hx1 : p₁.1 = 0 <;> by_cases hx2 : p₂.1 = 0
      · have hy1 : p₁.2 ≠ 0 := by
          rcases hp₁ with h | h
          · exact absurd hx1 h
          · exact h
        have hy2 : p₂.2 ≠ 0 := by
          rcases hp₂ with h | h
          · exact absurd hx2 h
          · exact h
        refine ⟨p₁.2 * p₂.2⁻¹, mul_ne_zero' hy1 (inv_ne_zero' hy2), ?_⟩
        dsimp only [gmAct]
        apply Prod.ext
        · rw [hx1, hx2, mul_zero]
        · rw [inv_mul_eq_inv_mul_inv' hy1 (inv_ne_zero' hy2), inv_inv_eq' hy2]
          calc (p₁.2⁻¹ * p₂.2) * p₁.2
              = (p₂.2 * p₁.2⁻¹) * p₁.2 := by rw [mul_comm p₁.2⁻¹ p₂.2]
            _ = p₂.2 * (p₁.2⁻¹ * p₁.2) := mul_assoc _ _ _
            _ = p₂.2 * 1 := by rw [inv_mul_cancel' hy1]
            _ = p₂.2 := mul_one _
      · have hnx1 : ¬ p₁.1 ≠ 0 := fun h => h hx1
        rw [if_neg hnx1, if_pos hx2] at heq
        cases heq
      · have hnx2 : ¬ p₂.1 ≠ 0 := fun h => h hx2
        rw [if_pos hx1, if_neg hnx2] at heq
        cases heq
      · have hy1 : p₁.2 = 0 := by
          rcases eq_zero_or_eq_zero_of_mul_eq_zero' h1 with h | h
          · exact absurd h hx1
          · exact h
        have hy2 : p₂.2 = 0 := by
          rcases eq_zero_or_eq_zero_of_mul_eq_zero' h2 with h | h
          · exact absurd h hx2
          · exact h
        refine ⟨p₂.1 * p₁.1⁻¹, mul_ne_zero' hx2 (inv_ne_zero' hx1), ?_⟩
        dsimp only [gmAct]
        apply Prod.ext
        · rw [mul_assoc, inv_mul_cancel' hx1, mul_one]
        · rw [hy1, hy2, mul_zero]
    · rw [dif_pos h1, dif_neg h2] at heq
      by_cases hx1 : p₁.1 ≠ 0
      · rw [if_pos hx1] at heq; cases heq
      · rw [if_neg hx1] at heq; cases heq
    · rw [dif_neg h1, dif_pos h2] at heq
      by_cases hx2 : p₂.1 ≠ 0
      · rw [if_pos hx2] at heq; cases heq
      · rw [if_neg hx2] at heq; cases heq
    · rw [dif_neg h1, dif_neg h2] at heq
      injection heq with hprod
      have hx1 : p₁.1 ≠ 0 := fun h => h1 (by rw [h, zero_mul])
      have hx2 : p₂.1 ≠ 0 := fun h => h2 (by rw [h, zero_mul])
      refine ⟨p₂.1 * p₁.1⁻¹, mul_ne_zero' hx2 (inv_ne_zero' hx1), ?_⟩
      dsimp only [gmAct]
      apply Prod.ext
      · rw [mul_assoc, inv_mul_cancel' hx1, mul_one]
      · rw [inv_mul_eq_inv_mul_inv' hx2 (inv_ne_zero' hx1), inv_inv_eq' hx1]
        calc (p₂.1⁻¹ * p₁.1) * p₁.2
            = p₂.1⁻¹ * (p₁.1 * p₁.2) := mul_assoc _ _ _
          _ = p₂.1⁻¹ * (p₂.1 * p₂.2) := by rw [hprod]
          _ = (p₂.1⁻¹ * p₂.1) * p₂.2 := (mul_assoc _ _ _).symm
          _ = 1 * p₂.2 := by rw [inv_mul_cancel' hx2]
          _ = p₂.2 := one_mul _
  · rintro ⟨α, hα, rfl⟩
    exact (qDbl_gmAct' α p₁ hα).symm

private theorem part2 :
    ∀ (k : Type) [Field k] [DecidableEq k],
      (chart1 (0 : k) ≠ chart2 (0 : k) ∧
        (∀ t : k, t ≠ 0 → chart1 t = chart2 t) ∧
        (∀ t₁ t₂ : k, chart1 t₁ = chart1 t₂ → t₁ = t₂) ∧
        (∀ t₁ t₂ : k, chart2 t₁ = chart2 t₂ → t₁ = t₂)) ∧
      (∀ (α : k) (p : k × k), α ≠ 0 → qDbl (gmAct α p) = qDbl p) ∧
      (∀ p₁ p₂ : k × k, inPuncturedPlane p₁ → inPuncturedPlane p₂ →
        (qDbl p₁ = qDbl p₂ ↔ ∃ α : k, α ≠ 0 ∧ gmAct α p₁ = p₂)) ∧
      (∀ (Y : Type) (f : {p : k × k // inPuncturedPlane p} → Y),
        (∀ (α : k) (_ : α ≠ 0) (u : {p : k × k // inPuncturedPlane p})
           (hu' : inPuncturedPlane (gmAct α u.1)),
          f ⟨gmAct α u.1, hu'⟩ = f u) →
        ∃ g : DoubledLine k → Y,
          (∀ u : {p : k × k // inPuncturedPlane p}, g (qDbl u.1) = f u) ∧
          (∀ g' : DoubledLine k → Y,
            (∀ u : {p : k × k // inPuncturedPlane p}, g' (qDbl u.1) = f u) → g' = g)) ∧
      (¬ ∃ h : k → DoubledLine k,
        ∀ p : k × k, inPuncturedPlane p → h (p.1 * p.2) = qDbl p) := by
  intro k _ _
  have h10 : (1 : k) ≠ 0 := one_ne_zero'
  refine ⟨?_, qDbl_gmAct', qDbl_eq_iff_orbit, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [chart1, chart2]
      rw [dif_pos rfl, dif_pos rfl]
      intro h; cases h
    · intro t ht
      dsimp only [chart1, chart2]
      rw [dif_neg ht, dif_neg ht]
    · intro t₁ t₂ h
      dsimp only [chart1] at h
      by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0
      · rw [h1, h2]
      · rw [dif_pos h1, dif_neg h2] at h; cases h
      · rw [dif_neg h1, dif_pos h2] at h; cases h
      · rw [dif_neg h1, dif_neg h2] at h; injection h
    · intro t₁ t₂ h
      dsimp only [chart2] at h
      by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0
      · rw [h1, h2]
      · rw [dif_pos h1, dif_neg h2] at h; cases h
      · rw [dif_neg h1, dif_pos h2] at h; cases h
      · rw [dif_neg h1, dif_neg h2] at h; injection h
  · intro Y f hinv
    let u1 : {p : k × k // inPuncturedPlane p} := ⟨(1, 0), Or.inl h10⟩
    let u2 : {p : k × k // inPuncturedPlane p} := ⟨(0, 1), Or.inr h10⟩
    let g : DoubledLine k → Y := fun d =>
      match d with
      | DoubledLine.origin1 => f u1
      | DoubledLine.origin2 => f u2
      | DoubledLine.nonzero t ht => f ⟨(t, 1), Or.inl ht⟩
    have hq1 : qDbl u1.1 = DoubledLine.origin1 := by
      dsimp only [qDbl, u1]
      rw [mul_zero, dif_pos rfl, if_pos h10]
    have hq2 : qDbl u2.1 = DoubledLine.origin2 := by
      dsimp only [qDbl, u2]
      have h0 : ¬ (0 : k) ≠ 0 := fun h => h rfl
      rw [zero_mul, dif_pos rfl, if_neg h0]
    have hqt : ∀ (t : k) (ht : t ≠ 0), qDbl (t, (1 : k)) = DoubledLine.nonzero t ht := by
      intro t ht
      dsimp only [qDbl]
      have htm : t * 1 ≠ 0 := by rw [mul_one]; exact ht
      rw [dif_neg htm]
      congr 1
      exact mul_one t
    have hfac : ∀ u : {p : k × k // inPuncturedPlane p}, g (qDbl u.1) = f u := by
      intro u
      have horb : ∀ v : {p : k × k // inPuncturedPlane p}, qDbl v.1 = qDbl u.1 → f v = f u := by
        intro v hv
        rcases (qDbl_eq_iff_orbit v.1 u.1 v.2 u.2).mp hv with ⟨α, hα, hact⟩
        have heq : (⟨gmAct α v.1, by rw [hact]; exact u.2⟩ :
            {p : k × k // inPuncturedPlane p}) = u := Subtype.ext hact
        rw [← heq, hinv α hα v]
      cases hq : qDbl u.1 with
      | origin1 => exact horb u1 (by rw [hq1, hq])
      | origin2 => exact horb u2 (by rw [hq2, hq])
      | nonzero t ht => exact horb ⟨(t, 1), Or.inl ht⟩ (by rw [hqt t ht, hq])
    refine ⟨g, hfac, ?_⟩
    intro g' hg'
    funext d
    cases d with
    | origin1 =>
        calc g' DoubledLine.origin1 = g' (qDbl u1.1) := by rw [hq1]
          _ = f u1 := hg' u1
    | origin2 =>
        calc g' DoubledLine.origin2 = g' (qDbl u2.1) := by rw [hq2]
          _ = f u2 := hg' u2
    | nonzero t ht =>
        calc g' (DoubledLine.nonzero t ht) = g' (qDbl (t, 1)) := by rw [hqt t ht]
          _ = f ⟨(t, 1), Or.inl ht⟩ := hg' ⟨(t, 1), Or.inl ht⟩
  · rintro ⟨h, hh⟩
    have h1 := hh (1, 0) (Or.inl h10)
    have h2 := hh (0, 1) (Or.inr h10)
    rw [mul_zero] at h1
    rw [zero_mul] at h2
    have hq1 : qDbl ((1 : k), (0 : k)) = DoubledLine.origin1 := by
      dsimp only [qDbl]; rw [mul_zero, dif_pos rfl, if_pos h10]
    have hq2 : qDbl ((0 : k), (1 : k)) = DoubledLine.origin2 := by
      dsimp only [qDbl]
      have h0 : ¬ (0 : k) ≠ 0 := fun h => h rfl
      rw [zero_mul, dif_pos rfl, if_neg h0]
    have heq : DoubledLine.origin1 (k := k) = DoubledLine.origin2 := by
      rw [← hq1, ← h1, h2, hq2]
    cases heq

/-! ### Part 3: Gluing Categorical Quotients from a `G`-Invariant Two-Chart Cover -/

private theorem part3 :
    ∀ (G X Q₁ Q₂ : Type) (act : G → X → X)
       (U₁ U₂ : X → Prop) [DecidablePred U₁] [DecidablePred U₂]
       (q₁ : {x : X // U₁ x} → Q₁) (q₂ : {x : X // U₂ x} → Q₂),
      (∀ g x, U₁ x → U₁ (act g x)) →
      (∀ g x, U₂ x → U₂ (act g x)) →
      (∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), q₁ ⟨act g u.1, hu'⟩ = q₁ u) →
      (∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), q₂ ⟨act g u.1, hu'⟩ = q₂ u) →
      (∀ (Y : Type) (f : {x : X // U₁ x} → Y),
        (∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₁ : Q₁ → Y,
          (∀ u, g₁ (q₁ u) = f u) ∧
          (∀ g₁' : Q₁ → Y, (∀ u, g₁' (q₁ u) = f u) → g₁' = g₁)) →
      (∀ (Y : Type) (f : {x : X // U₂ x} → Y),
        (∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₂ : Q₂ → Y,
          (∀ u, g₂ (q₂ u) = f u) ∧
          (∀ g₂' : Q₂ → Y, (∀ u, g₂' (q₂ u) = f u) → g₂' = g₂)) →
      ∃ q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂),
        (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
          q ⟨act g u.1, hu'⟩ = q u) ∧
        (∀ (Y : Type) (f : {x : X // U₁ x ∨ U₂ x} → Y),
          (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
            f ⟨act g u.1, hu'⟩ = f u) →
          ∃ g : Quot (GlueRel q₁ q₂) → Y,
            (∀ u, g (q u) = f u) ∧
            (∀ g' : Quot (GlueRel q₁ q₂) → Y, (∀ u, g' (q u) = f u) → g' = g)) := by
  intro G X Q₁ Q₂ act U₁ U₂ _ _ q₁ q₂ hU₁ hU₂ hq₁ hq₂ huniv₁ huniv₂
  let q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂) := fun u =>
    if h1 : U₁ u.1 then
      Quot.mk (GlueRel q₁ q₂) (Sum.inl (q₁ ⟨u.1, h1⟩))
    else
      Quot.mk (GlueRel q₁ q₂) (Sum.inr (q₂ ⟨u.1, u.2.resolve_left h1⟩))
  have hq_left : ∀ (x : X) (h1 : U₁ x) (hu : U₁ x ∨ U₂ x),
      q ⟨x, hu⟩ = Quot.mk (GlueRel q₁ q₂) (Sum.inl (q₁ ⟨x, h1⟩)) := by
    intro x h1 hu
    dsimp only [q]
    rw [dif_pos h1]
  have hq_right : ∀ (x : X) (h2 : U₂ x) (hu : U₁ x ∨ U₂ x),
      q ⟨x, hu⟩ = Quot.mk (GlueRel q₁ q₂) (Sum.inr (q₂ ⟨x, h2⟩)) := by
    intro x h2 hu
    dsimp only [q]
    by_cases h1 : U₁ x
    · rw [dif_pos h1]
      exact Quot.sound (GlueRel.overlap x h1 h2)
    · rw [dif_neg h1]
  refine ⟨q, ?_, ?_⟩
  · intro g u hu'
    rcases u.2 with h1 | h2
    · rw [hq_left (act g u.1) (hU₁ g u.1 h1) hu', hq_left u.1 h1 u.2, hq₁ g ⟨u.1, h1⟩]
    · rw [hq_right (act g u.1) (hU₂ g u.1 h2) hu', hq_right u.1 h2 u.2, hq₂ g ⟨u.1, h2⟩]
  · intro Y f hf
    let f₁ : {x : X // U₁ x} → Y := fun u => f ⟨u.1, Or.inl u.2⟩
    let f₂ : {x : X // U₂ x} → Y := fun u => f ⟨u.1, Or.inr u.2⟩
    rcases huniv₁ Y f₁ (fun g u hu' => hf g ⟨u.1, Or.inl u.2⟩ (Or.inl hu')) with
      ⟨g₁, hg₁, huniq₁⟩
    rcases huniv₂ Y f₂ (fun g u hu' => hf g ⟨u.1, Or.inr u.2⟩ (Or.inr hu')) with
      ⟨g₂, hg₂, huniq₂⟩
    let gSum : Q₁ ⊕ Q₂ → Y := Sum.elim g₁ g₂
    have hresp : ∀ a b : Q₁ ⊕ Q₂, GlueRel q₁ q₂ a b → gSum a = gSum b := by
      intro a b hrel
      cases hrel with
      | overlap x h1 h2 =>
          dsimp only [gSum, Sum.elim]
          rw [hg₁ ⟨x, h1⟩, hg₂ ⟨x, h2⟩]
    let g : Quot (GlueRel q₁ q₂) → Y := Quot.lift gSum hresp
    refine ⟨g, ?_, ?_⟩
    · intro u
      rcases u.2 with h1 | h2
      · rw [hq_left u.1 h1 u.2]
        exact hg₁ ⟨u.1, h1⟩
      · rw [hq_right u.1 h2 u.2]
        exact hg₂ ⟨u.1, h2⟩
    · intro g' hg'
      have heq1 : (fun x => g' (Quot.mk (GlueRel q₁ q₂) (Sum.inl x))) = g₁ :=
        huniq₁ _ (fun u => by
          rw [← hq_left u.1 u.2 (Or.inl u.2)]
          exact hg' ⟨u.1, Or.inl u.2⟩)
      have heq2 : (fun x => g' (Quot.mk (GlueRel q₁ q₂) (Sum.inr x))) = g₂ :=
        huniq₂ _ (fun u => by
          rw [← hq_right u.1 u.2 (Or.inr u.2)]
          exact hg' ⟨u.1, Or.inr u.2⟩)
      funext z
      refine Quot.ind (β := fun z => g' z = g z) (fun s => ?_) z
      cases s with
      | inl q1 => exact congrFun heq1 q1
      | inr q2 => exact congrFun heq2 q2

/-! ### Part 4: `GL₂` Conjugation on the Nilpotent Cone `U = X \ {0}` -/

private def m2One {k : Type} [CommRing k] : Mat2 k :=
  { a := 1, b := 0, c := 0, d := 1 }

private def m2Inv {k : Type} [Field k] (g : Mat2 k) : Mat2 k :=
  let di := (m2Det g)⁻¹
  { a := di * g.d
    b := -(di * g.b)
    c := -(di * g.c)
    d := di * g.a }

private theorem m2Mul_assoc {k : Type} [CommRing k] (A B C : Mat2 k) :
    m2Mul (m2Mul A B) C = m2Mul A (m2Mul B C) := by
  rcases A with ⟨a1, b1, c1, d1⟩
  rcases B with ⟨a2, b2, c2, d2⟩
  rcases C with ⟨a3, b3, c3, d3⟩
  dsimp only [m2Mul]
  congr 1
  · simp only [left_distrib, right_distrib, mul_assoc]
    calc (a1 * (a2 * a3) + b1 * (c2 * a3)) + (a1 * (b2 * c3) + b1 * (d2 * c3))
        = a1 * (a2 * a3) + (b1 * (c2 * a3) + (a1 * (b2 * c3) + b1 * (d2 * c3))) := add_assoc _ _ _
      _ = a1 * (a2 * a3) + ((b1 * (c2 * a3) + a1 * (b2 * c3)) + b1 * (d2 * c3)) := by
            rw [add_assoc (b1 * (c2 * a3))]
      _ = a1 * (a2 * a3) + ((a1 * (b2 * c3) + b1 * (c2 * a3)) + b1 * (d2 * c3)) := by
            rw [add_comm (b1 * (c2 * a3)) (a1 * (b2 * c3))]
      _ = a1 * (a2 * a3) + (a1 * (b2 * c3) + (b1 * (c2 * a3) + b1 * (d2 * c3))) := by
            rw [add_assoc (a1 * (b2 * c3))]
      _ = (a1 * (a2 * a3) + a1 * (b2 * c3)) + (b1 * (c2 * a3) + b1 * (d2 * c3)) :=
            (add_assoc _ _ _).symm
  · simp only [left_distrib, right_distrib, mul_assoc]
    calc (a1 * (a2 * b3) + b1 * (c2 * b3)) + (a1 * (b2 * d3) + b1 * (d2 * d3))
        = a1 * (a2 * b3) + (b1 * (c2 * b3) + (a1 * (b2 * d3) + b1 * (d2 * d3))) := add_assoc _ _ _
      _ = a1 * (a2 * b3) + ((b1 * (c2 * b3) + a1 * (b2 * d3)) + b1 * (d2 * d3)) := by
            rw [add_assoc (b1 * (c2 * b3))]
      _ = a1 * (a2 * b3) + ((a1 * (b2 * d3) + b1 * (c2 * b3)) + b1 * (d2 * d3)) := by
            rw [add_comm (b1 * (c2 * b3)) (a1 * (b2 * d3))]
      _ = a1 * (a2 * b3) + (a1 * (b2 * d3) + (b1 * (c2 * b3) + b1 * (d2 * d3))) := by
            rw [add_assoc (a1 * (b2 * d3))]
      _ = (a1 * (a2 * b3) + a1 * (b2 * d3)) + (b1 * (c2 * b3) + b1 * (d2 * d3)) :=
            (add_assoc _ _ _).symm
  · simp only [left_distrib, right_distrib, mul_assoc]
    calc (c1 * (a2 * a3) + d1 * (c2 * a3)) + (c1 * (b2 * c3) + d1 * (d2 * c3))
        = c1 * (a2 * a3) + (d1 * (c2 * a3) + (c1 * (b2 * c3) + d1 * (d2 * c3))) := add_assoc _ _ _
      _ = c1 * (a2 * a3) + ((d1 * (c2 * a3) + c1 * (b2 * c3)) + d1 * (d2 * c3)) := by
            rw [add_assoc (d1 * (c2 * a3))]
      _ = c1 * (a2 * a3) + ((c1 * (b2 * c3) + d1 * (c2 * a3)) + d1 * (d2 * c3)) := by
            rw [add_comm (d1 * (c2 * a3)) (c1 * (b2 * c3))]
      _ = c1 * (a2 * a3) + (c1 * (b2 * c3) + (d1 * (c2 * a3) + d1 * (d2 * c3))) := by
            rw [add_assoc (c1 * (b2 * c3))]
      _ = (c1 * (a2 * a3) + c1 * (b2 * c3)) + (d1 * (c2 * a3) + d1 * (d2 * c3)) :=
            (add_assoc _ _ _).symm
  · simp only [left_distrib, right_distrib, mul_assoc]
    calc (c1 * (a2 * b3) + d1 * (c2 * b3)) + (c1 * (b2 * d3) + d1 * (d2 * d3))
        = c1 * (a2 * b3) + (d1 * (c2 * b3) + (c1 * (b2 * d3) + d1 * (d2 * d3))) := add_assoc _ _ _
      _ = c1 * (a2 * b3) + ((d1 * (c2 * b3) + c1 * (b2 * d3)) + d1 * (d2 * d3)) := by
            rw [add_assoc (d1 * (c2 * b3))]
      _ = c1 * (a2 * b3) + ((c1 * (b2 * d3) + d1 * (c2 * b3)) + d1 * (d2 * d3)) := by
            rw [add_comm (d1 * (c2 * b3)) (c1 * (b2 * d3))]
      _ = c1 * (a2 * b3) + (c1 * (b2 * d3) + (d1 * (c2 * b3) + d1 * (d2 * d3))) := by
            rw [add_assoc (c1 * (b2 * d3))]
      _ = (c1 * (a2 * b3) + c1 * (b2 * d3)) + (d1 * (c2 * b3) + d1 * (d2 * d3)) :=
            (add_assoc _ _ _).symm

private theorem m2Mul_one_right {k : Type} [CommRing k] (A : Mat2 k) :
    m2Mul A m2One = A := by
  rcases A with ⟨a, b, c, d⟩
  dsimp only [m2Mul, m2One]
  simp only [mul_one, mul_zero, add_zero, zero_add]

private theorem m2Mul_one_left {k : Type} [CommRing k] (A : Mat2 k) :
    m2Mul m2One A = A := by
  rcases A with ⟨a, b, c, d⟩
  dsimp only [m2Mul, m2One]
  simp only [one_mul, zero_mul, add_zero, zero_add]

private theorem m2Det_mul {k : Type} [CommRing k] (A B : Mat2 k) :
    m2Det (m2Mul A B) = m2Det A * m2Det B := by
  rcases A with ⟨a1, b1, c1, d1⟩
  rcases B with ⟨a2, b2, c2, d2⟩
  dsimp only [m2Det, m2Mul]
  -- Compare 4 terms on RHS against 8 terms on LHS (with 2 canceling pairs)
  have hneg : -((a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)) =
      -(a1 * b2 * (c1 * a2)) + -(a1 * b2 * (d1 * c2)) +
      (-(b1 * d2 * (c1 * a2)) + -(b1 * d2 * (d1 * c2))) := by
    apply neg_eq_of_add_eq_zero'
    simp only [left_distrib, right_distrib]
    have c4 : ∀ x1 x2 x3 x4 : k,
        ((x1 + x2) + (x3 + x4)) + ((-x1 + -x2) + (-x3 + -x4)) = 0 := by
      intro x1 x2 x3 x4
      have c2 : ∀ u v : k, (u + v) + (-u + -v) = 0 := by
        intro u v
        calc (u + v) + (-u + -v)
            = ((u + v) + -u) + -v := (add_assoc _ _ _).symm
          _ = ((v + u) + -u) + -v := by rw [add_comm u v]
          _ = (v + (u + -u)) + -v := by rw [add_assoc v u (-u)]
          _ = (v + 0) + -v := by rw [add_neg_cancel]
          _ = v + -v := by rw [add_zero]
          _ = 0 := add_neg_cancel v
      calc ((x1 + x2) + (x3 + x4)) + ((-x1 + -x2) + (-x3 + -x4))
          = (((x1 + x2) + (x3 + x4)) + (-x1 + -x2)) + (-x3 + -x4) := (add_assoc _ _ _).symm
        _ = (((x3 + x4) + (x1 + x2)) + (-x1 + -x2)) + (-x3 + -x4) := by
              rw [add_comm (x1 + x2) (x3 + x4)]
        _ = ((x3 + x4) + ((x1 + x2) + (-x1 + -x2))) + (-x3 + -x4) := by
              rw [add_assoc (x3 + x4)]
        _ = ((x3 + x4) + 0) + (-x3 + -x4) := by rw [c2 x1 x2]
        _ = (x3 + x4) + (-x3 + -x4) := by rw [add_zero]
        _ = 0 := c2 x3 x4
    have hswap : (a1 * b2 * (c1 * a2) + b1 * d2 * (c1 * a2)) +
        (a1 * b2 * (d1 * c2) + b1 * d2 * (d1 * c2)) =
        (a1 * b2 * (c1 * a2) + a1 * b2 * (d1 * c2)) +
        (b1 * d2 * (c1 * a2) + b1 * d2 * (d1 * c2)) := by
      calc (a1 * b2 * (c1 * a2) + b1 * d2 * (c1 * a2)) +
            (a1 * b2 * (d1 * c2) + b1 * d2 * (d1 * c2))
          = a1 * b2 * (c1 * a2) + (b1 * d2 * (c1 * a2) +
              (a1 * b2 * (d1 * c2) + b1 * d2 * (d1 * c2))) := add_assoc _ _ _
        _ = a1 * b2 * (c1 * a2) + ((b1 * d2 * (c1 * a2) + a1 * b2 * (d1 * c2)) +
              b1 * d2 * (d1 * c2)) := by rw [add_assoc (b1 * d2 * (c1 * a2))]
        _ = a1 * b2 * (c1 * a2) + ((a1 * b2 * (d1 * c2) + b1 * d2 * (c1 * a2)) +
              b1 * d2 * (d1 * c2)) := by rw [add_comm (b1 * d2 * (c1 * a2))]
        _ = a1 * b2 * (c1 * a2) + (a1 * b2 * (d1 * c2) +
              (b1 * d2 * (c1 * a2) + b1 * d2 * (d1 * c2))) := by
                rw [add_assoc (a1 * b2 * (d1 * c2))]
        _ = (a1 * b2 * (c1 * a2) + a1 * b2 * (d1 * c2)) +
              (b1 * d2 * (c1 * a2) + b1 * d2 * (d1 * c2)) := (add_assoc _ _ _).symm
    rw [hswap]
    exact c4 _ _ _ _
  have p1 : a1 * a2 * (c1 * b2) = a1 * b2 * (c1 * a2) := by
    calc a1 * a2 * (c1 * b2) = a1 * (a2 * (c1 * b2)) := mul_assoc _ _ _
      _ = a1 * ((a2 * c1) * b2) := by rw [mul_assoc a2 c1 b2]
      _ = a1 * (b2 * (a2 * c1)) := by rw [mul_comm (a2 * c1) b2]
      _ = a1 * (b2 * (c1 * a2)) := by rw [mul_comm a2 c1]
      _ = a1 * b2 * (c1 * a2) := (mul_assoc _ _ _).symm
  have p2 : b1 * c2 * (d1 * d2) = b1 * d2 * (d1 * c2) := by
    calc b1 * c2 * (d1 * d2) = b1 * (c2 * (d1 * d2)) := mul_assoc _ _ _
      _ = b1 * ((c2 * d1) * d2) := by rw [mul_assoc c2 d1 d2]
      _ = b1 * (d2 * (c2 * d1)) := by rw [mul_comm (c2 * d1) d2]
      _ = b1 * (d2 * (d1 * c2)) := by rw [mul_comm c2 d1]
      _ = b1 * d2 * (d1 * c2) := (mul_assoc _ _ _).symm
  have q1 : a1 * a2 * (d1 * d2) = a1 * d1 * (a2 * d2) := by
    calc a1 * a2 * (d1 * d2) = a1 * (a2 * (d1 * d2)) := mul_assoc _ _ _
      _ = a1 * ((a2 * d1) * d2) := by rw [mul_assoc a2 d1 d2]
      _ = a1 * ((d1 * a2) * d2) := by rw [mul_comm a2 d1]
      _ = a1 * (d1 * (a2 * d2)) := by rw [mul_assoc d1 a2 d2]
      _ = a1 * d1 * (a2 * d2) := (mul_assoc _ _ _).symm
  have q2 : b1 * c2 * (c1 * b2) = b1 * c1 * (b2 * c2) := by
    calc b1 * c2 * (c1 * b2) = b1 * (c2 * (c1 * b2)) := mul_assoc _ _ _
      _ = b1 * ((c2 * c1) * b2) := by rw [mul_assoc c2 c1 b2]
      _ = b1 * ((c1 * c2) * b2) := by rw [mul_comm c2 c1]
      _ = b1 * (c1 * (c2 * b2)) := by rw [mul_assoc c1 c2 b2]
      _ = b1 * (c1 * (b2 * c2)) := by rw [mul_comm c2 b2]
      _ = b1 * c1 * (b2 * c2) := (mul_assoc _ _ _).symm
  have q3 : a1 * b2 * (d1 * c2) = a1 * d1 * (b2 * c2) := by
    calc a1 * b2 * (d1 * c2) = a1 * (b2 * (d1 * c2)) := mul_assoc _ _ _
      _ = a1 * ((b2 * d1) * c2) := by rw [mul_assoc b2 d1 c2]
      _ = a1 * ((d1 * b2) * c2) := by rw [mul_comm b2 d1]
      _ = a1 * (d1 * (b2 * c2)) := by rw [mul_assoc d1 b2 c2]
      _ = a1 * d1 * (b2 * c2) := (mul_assoc _ _ _).symm
  have q4 : b1 * d2 * (c1 * a2) = b1 * c1 * (a2 * d2) := by
    calc b1 * d2 * (c1 * a2) = b1 * (d2 * (c1 * a2)) := mul_assoc _ _ _
      _ = b1 * ((d2 * c1) * a2) := by rw [mul_assoc d2 c1 a2]
      _ = b1 * ((c1 * d2) * a2) := by rw [mul_comm d2 c1]
      _ = b1 * (c1 * (d2 * a2)) := by rw [mul_assoc c1 d2 a2]
      _ = b1 * (c1 * (a2 * d2)) := by rw [mul_comm d2 a2]
      _ = b1 * c1 * (a2 * d2) := (mul_assoc _ _ _).symm
  -- Rewrite LHS using hneg, p1, p2, q1..q4 and cancel
  have h2 : -((a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)) =
      (-(a1 * b2 * (c1 * a2)) + -(a1 * d1 * (b2 * c2))) +
      (-(b1 * c1 * (a2 * d2)) + -(b1 * d2 * (d1 * c2))) := by
    rw [hneg, q3, q4]
  have helim : ∀ u v w x y z : k,
      ((u + v) + (w + x)) + ((-u + y) + (z + -x)) = (w + z) + (y + v) := by
    intro u v w x y z
    calc ((u + v) + (w + x)) + ((-u + y) + (z + -x))
        = (u + (v + (w + x))) + (-u + (y + (z + -x))) := by rw [add_assoc u, add_assoc (-u)]
      _ = ((u + (v + (w + x))) + -u) + (y + (z + -x)) := (add_assoc _ _ _).symm
      _ = (((v + (w + x)) + u) + -u) + (y + (z + -x)) := by rw [add_comm u (v + (w + x))]
      _ = ((v + (w + x)) + (u + -u)) + (y + (z + -x)) := by rw [add_assoc (v + (w + x)) u (-u)]
      _ = (v + (w + x)) + (y + (z + -x)) := by rw [add_neg_cancel, add_zero]
      _ = ((v + w) + x) + ((y + z) + -x) := by rw [add_assoc v w x, add_assoc y z (-x)]
      _ = (((v + w) + x) + (y + z)) + -x := (add_assoc _ _ _).symm
      _ = ((v + w) + (x + (y + z))) + -x := by rw [add_assoc (v + w) x (y + z)]
      _ = ((v + w) + ((y + z) + x)) + -x := by rw [add_comm x (y + z)]
      _ = (((v + w) + (y + z)) + x) + -x := by rw [add_assoc (v + w) (y + z) x]
      _ = ((v + w) + (y + z)) + (x + -x) := add_assoc _ _ _
      _ = (v + w) + (y + z) := by rw [add_neg_cancel, add_zero]
      _ = (w + v) + (z + y) := by rw [add_comm v w, add_comm y z]
      _ = w + (v + (z + y)) := add_assoc _ _ _
      _ = w + ((v + z) + y) := by rw [add_assoc v z y]
      _ = w + ((z + v) + y) := by rw [add_comm v z]
      _ = w + (z + (v + y)) := by rw [add_assoc z v y]
      _ = (w + z) + (v + y) := (add_assoc _ _ _).symm
      _ = (w + z) + (y + v) := by rw [add_comm v y]
  -- Wait: h1 + h2 directly matches LHS after collapsing
  have hlhs : (a1 * a2 * (c1 * b2) + b1 * c2 * (c1 * b2) +
      (a1 * a2 * (d1 * d2) + b1 * c2 * (d1 * d2))) +
      -((a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)) =
      (a1 * d1 * (a2 * d2) + -(b1 * c1 * (a2 * d2))) +
      (-(a1 * d1 * (b2 * c2)) + b1 * c1 * (b2 * c2)) := by
    rw [p1, p2, q1, q2, h2]
    exact helim _ _ _ _ _ _
  have hneg2 : ∀ x y : k, -(x + -y) = -x + y := by
    intro x y
    apply neg_eq_of_add_eq_zero'
    calc (x + -y) + (-x + y)
        = ((x + -y) + -x) + y := (add_assoc _ _ _).symm
      _ = ((-y + x) + -x) + y := by rw [add_comm x (-y)]
      _ = (-y + (x + -x)) + y := by rw [add_assoc (-y) x (-x)]
      _ = (-y + 0) + y := by rw [add_neg_cancel]
      _ = -y + y := by rw [add_zero]
      _ = 0 := neg_add_cancel y
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  calc (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) +
        -((a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2))
      = (a1 * a2 * (c1 * b2) + b1 * c2 * (c1 * b2) +
          (a1 * a2 * (d1 * d2) + b1 * c2 * (d1 * d2))) +
        -((a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)) := by
          simp only [left_distrib, right_distrib]
    _ = (a1 * d1 * (a2 * d2) + -(b1 * c1 * (a2 * d2))) +
        (-(a1 * d1 * (b2 * c2)) + b1 * c1 * (b2 * c2)) := hlhs
    _ = (a1 * d1 + -(b1 * c1)) * (a2 * d2 + -(b2 * c2)) := by
          simp only [left_distrib, right_distrib, mul_neg', neg_mul']
          rw [hneg2]

private theorem m2Mul_inv_right {k : Type} [Field k] (g : Mat2 k) (hg : m2Det g ≠ 0) :
    m2Mul g (m2Inv g) = m2One := by
  rcases g with ⟨a, b, c, d⟩
  dsimp only [m2Mul, m2Inv, m2One, m2Det] at hg ⊢
  congr 1
  · rw [mul_neg', ← mul_assoc, mul_comm a (a * d - b * c)⁻¹, mul_assoc,
        ← mul_assoc b, mul_comm b (a * d - b * c)⁻¹, mul_assoc, ← mul_neg',
        ← left_distrib, ← sub_eq_add_neg, inv_mul_cancel' hg]
  · rw [mul_neg', ← mul_assoc, mul_comm a (a * d - b * c)⁻¹, mul_assoc,
        ← mul_assoc b, mul_comm b (a * d - b * c)⁻¹, mul_assoc, ← mul_neg',
        ← left_distrib, mul_comm b a, neg_add_cancel, mul_zero]
  · rw [mul_neg', ← mul_assoc, mul_comm c (a * d - b * c)⁻¹, mul_assoc,
        ← mul_assoc d, mul_comm d (a * d - b * c)⁻¹, mul_assoc, ← mul_neg',
        ← left_distrib, mul_comm d c, add_neg_cancel, mul_zero]
  · rw [mul_neg', ← mul_assoc, mul_comm c (a * d - b * c)⁻¹, mul_assoc,
        ← mul_assoc d, mul_comm d (a * d - b * c)⁻¹, mul_assoc, ← mul_neg',
        ← left_distrib, add_comm (-(c * b)), mul_comm c b, mul_comm d a,
        ← sub_eq_add_neg, inv_mul_cancel' hg]

private theorem m2Mul_inv_left {k : Type} [Field k] (g : Mat2 k) (hg : m2Det g ≠ 0) :
    m2Mul (m2Inv g) g = m2One := by
  rcases g with ⟨a, b, c, d⟩
  dsimp only [m2Mul, m2Inv, m2One, m2Det] at hg ⊢
  congr 1
  · rw [neg_mul', mul_assoc, mul_assoc, mul_comm d a, ← mul_neg',
        ← left_distrib, ← sub_eq_add_neg, inv_mul_cancel' hg]
  · rw [neg_mul', mul_assoc, mul_assoc, mul_comm d b, ← mul_neg',
        ← left_distrib, add_neg_cancel, mul_zero]
  · rw [neg_mul', mul_assoc, mul_assoc, mul_comm c a, ← mul_neg',
        ← left_distrib, neg_add_cancel, mul_zero]
  · rw [neg_mul', mul_assoc, mul_assoc, mul_comm c b, add_comm, ← mul_neg',
        ← left_distrib, ← sub_eq_add_neg, inv_mul_cancel' hg]

private theorem m2Det_inv_ne_zero {k : Type} [Field k] (g : Mat2 k) (hg : m2Det g ≠ 0) :
    m2Det (m2Inv g) ≠ 0 := by
  intro h
  apply one_ne_zero' (k := k)
  have h1 : m2Det (m2One (k := k)) = 1 := by
    dsimp only [m2Det, m2One]; rw [mul_one, mul_zero, sub_zero']
  calc (1 : k) = m2Det (m2One (k := k)) := h1.symm
    _ = m2Det (m2Mul g (m2Inv g)) := by rw [m2Mul_inv_right g hg]
    _ = m2Det g * m2Det (m2Inv g) := m2Det_mul g (m2Inv g)
    _ = m2Det g * 0 := by rw [h]
    _ = 0 := mul_zero _

private theorem isGL2Conj_symm {k : Type} [Field k] {M N : Mat2 k}
    (h : isGL2Conj M N) : isGL2Conj N M := by
  rcases h with ⟨g, hg, heq⟩
  refine ⟨m2Inv g, m2Det_inv_ne_zero g hg, ?_⟩
  calc m2Mul N (m2Inv g)
      = m2Mul m2One (m2Mul N (m2Inv g)) := (m2Mul_one_left _).symm
    _ = m2Mul (m2Mul (m2Inv g) g) (m2Mul N (m2Inv g)) := by rw [m2Mul_inv_left g hg]
    _ = m2Mul (m2Inv g) (m2Mul (m2Mul g N) (m2Inv g)) := by
          rw [m2Mul_assoc, ← m2Mul_assoc g N (m2Inv g)]
    _ = m2Mul (m2Inv g) (m2Mul (m2Mul M g) (m2Inv g)) := by rw [heq]
    _ = m2Mul (m2Inv g) (m2Mul M (m2Mul g (m2Inv g))) := by rw [m2Mul_assoc M g (m2Inv g)]
    _ = m2Mul (m2Inv g) (m2Mul M m2One) := by rw [m2Mul_inv_right g hg]
    _ = m2Mul (m2Inv g) M := by rw [m2Mul_one_right]

private theorem isGL2Conj_trans {k : Type} [Field k] {L M N : Mat2 k}
    (h1 : isGL2Conj L M) (h2 : isGL2Conj M N) : isGL2Conj L N := by
  rcases h1 with ⟨g1, hg1, heq1⟩
  rcases h2 with ⟨g2, hg2, heq2⟩
  refine ⟨m2Mul g1 g2, ?_, ?_⟩
  · rw [m2Det_mul]; exact mul_ne_zero' hg1 hg2
  · rw [← m2Mul_assoc, heq1, m2Mul_assoc, heq2, ← m2Mul_assoc]

private theorem nilpCone_conj_jordan {k : Type} [Field k] [DecidableEq k]
    (M : Mat2 k) (hM : inNilpCone M) (hne : M ≠ m2Zero) :
    isGL2Conj M m2Jordan := by
  rcases M with ⟨a, b, c, d⟩
  rcases hM with ⟨htr, hdet⟩
  dsimp only [m2Tr, m2Det] at htr hdet
  have hd : d = -a := add_eq_zero_iff_eq_neg' htr
  subst hd
  have ha2bc : a * (-a) - b * c = 0 := hdet
  have hcb_a2 : c * b + a * a = 0 := by
    rw [mul_neg', sub_eq_add_neg] at ha2bc
    have h1 : -(a * a) + -(b * c) = 0 := ha2bc
    have h2 : -(-(a * a) + -(b * c)) = 0 := by rw [h1, neg_zero']
    have h3 : -(a * a + b * c) = -(a * a) + -(b * c) := by
      apply neg_eq_of_add_eq_zero'
      calc (a * a + b * c) + (-(a * a) + -(b * c))
          = ((a * a + b * c) + -(a * a)) + -(b * c) := (add_assoc _ _ _).symm
        _ = ((b * c + a * a) + -(a * a)) + -(b * c) := by rw [add_comm (a * a) (b * c)]
        _ = (b * c + (a * a + -(a * a))) + -(b * c) := by rw [add_assoc (b * c)]
        _ = (b * c + 0) + -(b * c) := by rw [add_neg_cancel]
        _ = b * c + -(b * c) := by rw [add_zero]
        _ = 0 := add_neg_cancel _
    rw [← h3, neg_neg', add_comm, mul_comm b c] at h2
    exact h2
  by_cases hb : b = 0
  · subst hb
    rw [mul_zero, zero_add] at hcb_a2
    have ha : a = 0 := by
      rcases eq_zero_or_eq_zero_of_mul_eq_zero' hcb_a2 with h | h <;> exact h
    subst ha
    have hc : c ≠ 0 := by
      intro hc0
      apply hne
      dsimp only [m2Zero]
      rw [hc0, neg_zero']
    refine ⟨{ a := 0, b := 1, c := c, d := 0 }, ?_, ?_⟩
    · dsimp only [m2Det]
      rw [mul_zero, one_mul, zero_sub']
      intro hnegc
      exact hc (neg_eq_zero' hnegc)
    · dsimp only [m2Mul, m2Jordan]
      simp only [mul_zero, zero_mul, add_zero, mul_one, neg_zero']
  · refine ⟨{ a := b, b := 0, c := -a, d := 1 }, ?_, ?_⟩
    · dsimp only [m2Det]
      rw [mul_one, zero_mul, sub_zero']
      exact hb
    · dsimp only [m2Mul, m2Jordan]
      simp only [mul_zero, add_zero, zero_add, mul_one]
      congr 1
      · rw [mul_neg', mul_comm b a, add_neg_cancel]
      · rw [neg_mul_neg', hcb_a2]

private theorem part4 :
    ∀ (k : Type) [Field k] [DecidableEq k],
      (inNilpCone (m2Zero (k := k)) ∧ inNilpCone (m2Jordan (k := k)) ∧ m2Jordan (k := k) ≠ m2Zero) ∧
      (∀ M : Mat2 k, inNilpCone M → M ≠ m2Zero → isGL2Conj M m2Jordan) ∧
      (∀ S : Mat2 k → Prop,
        (∀ M, S M → inNilpCone M ∧ M ≠ m2Zero) →
        (∀ M N, S M → isGL2Conj M N → S N) →
        (∃ M, S M) →
        ∀ M, inNilpCone M → M ≠ m2Zero → S M) ∧
      (∀ p : NilpRingLaurent k,
        ((isRegOnX p.1 ∧ isRegOnX p.2) ∧ (isRegOnY p.1 ∧ isRegOnY p.2)) ↔
        (isPoly2 p.1 ∧ isPoly2 p.2)) ∧
      (∀ (Y : Type) (f : {M : Mat2 k // inNilpCone M ∧ M ≠ m2Zero} → Y),
        (∀ u v : {M : Mat2 k // inNilpCone M ∧ M ≠ m2Zero}, isGL2Conj u.1 v.1 → f u = f v) →
        ∃ g : Unit → Y,
          (∀ u, g () = f u) ∧
          (∀ g' : Unit → Y, (∀ u, g' () = f u) → g' = g)) := by
  intro k _ _
  have hj_nilp : inNilpCone (m2Jordan (k := k)) := by
    refine ⟨?_, ?_⟩
    · dsimp only [m2Tr, m2Jordan]; exact add_zero 0
    · dsimp only [m2Det, m2Jordan]; rw [mul_zero, one_mul, sub_zero']
  have hj_ne : m2Jordan (k := k) ≠ m2Zero := by
    intro h
    have hb := congrArg Mat2.b h
    exact one_ne_zero' hb
  refine ⟨⟨?_, hj_nilp, hj_ne⟩, nilpCone_conj_jordan, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · dsimp only [m2Tr, m2Zero]; exact add_zero 0
    · dsimp only [m2Det, m2Zero]; rw [mul_zero, sub_zero']
  · intro S hsub hinv ⟨M₀, hM₀⟩ M hM hMne
    rcases hsub M₀ hM₀ with ⟨hM₀n, hM₀ne⟩
    have hconj : isGL2Conj M₀ M :=
      isGL2Conj_trans (nilpCone_conj_jordan M₀ hM₀n hM₀ne)
        (isGL2Conj_symm (nilpCone_conj_jordan M hM hMne))
    exact hinv M₀ M hM₀ hconj
  · intro p
    have h1 := (part1_hartogs_inv k p.1).1
    have h2 := (part1_hartogs_inv k p.2).1
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨h1.mp ⟨hx1, hy1⟩, h2.mp ⟨hx2, hy2⟩⟩
    · rintro ⟨hp1, hp2⟩
      exact ⟨⟨(h1.mpr hp1).1, (h2.mpr hp2).1⟩, ⟨(h1.mpr hp1).2, (h2.mpr hp2).2⟩⟩
  · intro Y f hf
    let jpt : {M : Mat2 k // inNilpCone M ∧ M ≠ m2Zero} := ⟨m2Jordan, hj_nilp, hj_ne⟩
    refine ⟨fun _ => f jpt, ?_, ?_⟩
    · intro u
      exact (hf u jpt (nilpCone_conj_jordan u.1 u.2.1 u.2.2)).symm
    · intro g' hg'
      funext u
      cases u
      exact hg' jpt

end OMA.S_mo_264121

theorem OMA.solution : type_of% @OMA.S_mo_264121.main :=
  ⟨⟨OMA.S_mo_264121.part1_hartogs_inv, OMA.S_mo_264121.part1_gm_action⟩,
   OMA.S_mo_264121.part2,
   OMA.S_mo_264121.part3,
   OMA.S_mo_264121.part4⟩
