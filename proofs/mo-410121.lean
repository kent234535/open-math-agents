import OMAStatements.S_mo_410121

namespace OMA.P_mo_410121

open OMA.S_mo_410121

-- ============================================================================
-- Section 1: Constructive Rat and Fin helpers
-- ============================================================================

private theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := by
  intro h
  have hn := congrArg Rat.num h
  cases hn

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by
  intro h
  have hn := congrArg Rat.num h
  cases hn

private theorem rat_mul_eq_zero {a b : Rat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun x => a⁻¹ * x) h
    rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul,
      Rat.mul_zero] at h1
    exact h1

private theorem rat_neg_eq_zero {a : Rat} : -a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun x => -x) h
    rw [Rat.neg_neg, Rat.neg_zero] at h1
    exact h1
  · intro h
    rw [h, Rat.neg_zero]

private theorem rat_eq_zero_of_eq_neg {a : Rat} (h : a = -a) : a = 0 := by
  have h1 : a + a = -a + a := congrArg (fun x => x + a) h
  rw [Rat.neg_add_cancel] at h1
  have h2 : (1 + 1 : Rat) * a = 0 := by
    rw [Rat.add_mul, Rat.one_mul]
    exact h1
  have h11 : (1 + 1 : Rat) ≠ 0 := by
    have heq : (1 + 1 : Rat) = (2 : Rat) := by
      change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat)
      rw [← Rat.natCast_add]
    rw [heq]
    exact rat_two_ne_zero
  rcases rat_mul_eq_zero h2 with h20 | ha0
  · exact absurd h20 h11
  · exact ha0

private def finCons {α : Type} {n : Nat} (x : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

private theorem mem_finList : {n : Nat} → (i : Fin n) → i ∈ finList n
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self ..
  | _ + 1, ⟨k + 1, hk⟩ =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_finList ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

-- ============================================================================
-- Section 2: Part 1 — Collapse of positively graded naive perfection
-- ============================================================================

private theorem pos_graded_collapse_aux (A : PosGradedAlg)
    (hsq : ∀ k x, InGradedSq A k x) :
    ∀ m k, k < m → ∀ x : A.carrier k, x = A.zero k := by
  intro m
  induction m with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    intro k hk x
    have hmem := hsq k x
    induction hmem with
    | zero => rfl
    | @add_mul i j k' h a b u _ ihu =>
      have hi : i < m := by omega
      have ha : a = A.zero i := ih i hi a
      subst ha
      rw [A.mul_zero_left]
      subst h
      rw [ihu hk, A.add_zero]

private theorem part1_pos_graded (A : PosGradedAlg) :
    ((∀ k x, InGradedSq A k x) ↔ (∀ k (x : A.carrier k), x = A.zero k)) ∧
    (∀ (M : Nat → Type) (zM : ∀ k, M k) (addM : ∀ k, M k → M k → M k),
      (∀ k y, addM k (zM k) y = y) →
      ∀ (f : SqZeroGradedHom A M zM addM) k x, InGradedSq A k x → f.toFun k x = zM k) := by
  constructor
  · constructor
    · intro hsq k x
      exact pos_graded_collapse_aux A hsq (k + 1) k (Nat.lt_succ_self k) x
    · intro hzero k x
      rw [hzero k x]
      exact InGradedSq.zero k
  · intro M zM addM haddz f k x hx
    induction hx with
    | zero k' => exact f.map_zero k'
    | add_mul h a b u _ ihu =>
      subst h
      rw [f.map_add, f.map_mul, ihu, haddz]

-- ============================================================================
-- Section 3: sumFin and dot algebra
-- ============================================================================

private theorem sumFin_zero : {n : Nat} → sumFin (n := n) (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumFin, sumFin_zero (n := n), Rat.add_zero]

private theorem sumFin_congr : {n : Nat} → {f g : Fin n → Rat} →
    (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumFin]
    rw [h 0, sumFin_congr (fun i => h i.succ)]

private theorem sumFin_add : {n : Nat} → (f g : Fin n → Rat) →
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => (Rat.add_zero 0).symm
  | _ + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add]
    rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc (g 0),
      Rat.add_comm (g 0) (sumFin (fun i => f i.succ)), Rat.add_assoc, ← Rat.add_assoc]

private theorem sumFin_neg : {n : Nat} → (f : Fin n → Rat) →
    sumFin (fun i => -(f i)) = -(sumFin f)
  | 0, _ => Rat.neg_zero.symm
  | _ + 1, f => by
    simp only [sumFin]
    rw [sumFin_neg, Rat.neg_add]

private theorem sumFin_mul_left : {n : Nat} → (r : Rat) → (f : Fin n → Rat) →
    sumFin (fun i => r * f i) = r * sumFin f
  | 0, r, _ => (Rat.mul_zero r).symm
  | _ + 1, r, f => by
    simp only [sumFin]
    rw [sumFin_mul_left, Rat.mul_add]

private theorem sumFin_mul_right : {n : Nat} → (f : Fin n → Rat) → (r : Rat) →
    sumFin (fun i => f i * r) = sumFin f * r
  | 0, _, r => (Rat.zero_mul r).symm
  | _ + 1, f, r => by
    simp only [sumFin]
    rw [sumFin_mul_right, Rat.add_mul]

private theorem sumFin_swap : {m n : Nat} → (F : Fin m → Fin n → Rat) →
    sumFin (fun i => sumFin (fun j => F i j)) = sumFin (fun j => sumFin (fun i => F i j))
  | 0, _, _ => by
    simp only [sumFin]
    symm
    exact sumFin_zero
  | _ + 1, _, F => by
    simp only [sumFin]
    rw [sumFin_swap (fun i j => F i.succ j), ← sumFin_add]

private theorem dot_zero_right {n : Nat} (u : Fin n → Rat) : dot u (fun _ => 0) = 0 := by
  unfold dot
  rw [sumFin_congr (fun i => Rat.mul_zero (u i)), sumFin_zero]

private theorem dot_add_right {n : Nat} (u v w : Fin n → Rat) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by
  unfold dot
  rw [sumFin_congr (fun i => Rat.mul_add (u i) (v i) (w i)), sumFin_add]

private theorem dot_smul_right {n : Nat} (u : Fin n → Rat) (c : Rat) (v : Fin n → Rat) :
    dot u (fun i => c * v i) = c * dot u v := by
  unfold dot
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [← Rat.mul_assoc, Rat.mul_comm (u i) c, Rat.mul_assoc]

private def stdBasis {n : Nat} (i : Fin n) : Fin n → Rat :=
  fun j => if j = i then 1 else 0

private theorem dot_stdBasis_right : {n : Nat} → (α : Fin n → Rat) → (i : Fin n) →
    dot α (stdBasis i) = α i
  | n + 1, α, ⟨0, _⟩ => by
    unfold dot stdBasis
    simp only [sumFin]
    have h0 : ((0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩) := rfl
    rw [if_pos h0, Rat.mul_one]
    have hrest : sumFin (fun j : Fin n =>
        α j.succ * (if j.succ = ⟨0, Nat.zero_lt_succ n⟩ then (1 : Rat) else 0)) = 0 := by
      rw [sumFin_congr (g := fun _ => 0) (fun j => by
        have hne : j.succ ≠ ⟨0, Nat.zero_lt_succ n⟩ := Fin.succ_ne_zero j
        rw [if_neg hne, Rat.mul_zero]), sumFin_zero]
    rw [hrest, Rat.add_zero]
    rfl
  | n + 1, α, ⟨k + 1, hk⟩ => by
    unfold dot stdBasis
    simp only [sumFin]
    have hne0 : (0 : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ :=
      (Fin.succ_ne_zero ⟨k, Nat.lt_of_succ_lt_succ hk⟩).symm
    rw [if_neg hne0, Rat.mul_zero, Rat.zero_add]
    have ih := dot_stdBasis_right (fun j : Fin n => α j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    unfold dot stdBasis at ih
    change sumFin (fun i : Fin n => α i.succ * if i.succ = ⟨k + 1, hk⟩ then 1 else 0) =
      α (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n).succ
    rw [← ih]
    apply sumFin_congr
    intro j
    have hiff : j.succ = ⟨k + 1, hk⟩ ↔ j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
      constructor
      · intro h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      · intro h; subst h; rfl
    by_cases hj : j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    · rw [if_pos (hiff.mpr hj), if_pos hj]
    · rw [if_neg (fun h => hj (hiff.mp h)), if_neg hj]

-- ============================================================================
-- Section 4: Chevalley-Eilenberg d₂ ∘ d₁ = 0
-- ============================================================================

private theorem ceD2_ceD1_zero {n : Nat} (L : FinLieAlg n) (α : Fin n → Rat) (i j k : Fin n) :
    ceD2 L (ceD1 L α) i j k = 0 := by
  unfold ceD2 ceD1 dot bracketVec
  rw [rat_neg_eq_zero]
  have hterm : ∀ m : Fin n,
      -(sumFin (fun l => α l * L.c m k l)) * L.c i j m +
      -(sumFin (fun l => α l * L.c m i l)) * L.c j k m +
      -(sumFin (fun l => α l * L.c m j l)) * L.c k i m =
      -(sumFin (fun l => α l * (L.c i j m * L.c m k l + L.c j k m * L.c m i l +
        L.c k i m * L.c m j l))) := by
    intro m
    rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, ← Rat.neg_add, ← Rat.neg_add]
    congr 1
    rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right,
      ← sumFin_add, ← sumFin_add]
    apply sumFin_congr
    intro l
    rw [Rat.mul_add, Rat.mul_add]
    have h1 : α l * L.c m k l * L.c i j m = α l * (L.c i j m * L.c m k l) := by
      rw [Rat.mul_assoc, Rat.mul_comm (L.c m k l) (L.c i j m)]
    have h2 : α l * L.c m i l * L.c j k m = α l * (L.c j k m * L.c m i l) := by
      rw [Rat.mul_assoc, Rat.mul_comm (L.c m i l) (L.c j k m)]
    have h3 : α l * L.c m j l * L.c k i m = α l * (L.c k i m * L.c m j l) := by
      rw [Rat.mul_assoc, Rat.mul_comm (L.c m j l) (L.c k i m)]
    rw [h1, h2, h3]
  rw [sumFin_congr hterm, sumFin_neg, rat_neg_eq_zero, sumFin_swap]
  have hinner : ∀ l : Fin n,
      sumFin (fun m => α l * (L.c i j m * L.c m k l + L.c j k m * L.c m i l +
        L.c k i m * L.c m j l)) = 0 := by
    intro l
    rw [sumFin_mul_left, L.jacobi i j k l, Rat.mul_zero]
  rw [sumFin_congr hinner, sumFin_zero]

-- ============================================================================
-- Section 5: Constructive Gaussian elimination / Fredholm alternative over ℚ
-- ============================================================================

private inductive InSpan {n : Nat} (vs : List (Fin n → Rat)) : (Fin n → Rat) → Prop
  | zero : InSpan vs (fun _ => 0)
  | add_smul (v : Fin n → Rat) (hv : v ∈ vs) (c : Rat) (u : Fin n → Rat) (hu : InSpan vs u) :
      InSpan vs (fun i => c * v i + u i)

private theorem inSpan_congr {n : Nat} {vs : List (Fin n → Rat)} {u w : Fin n → Rat}
    (hu : InSpan vs u) (heq : ∀ i, u i = w i) : InSpan vs w := by
  have : u = w := funext heq
  exact this ▸ hu

private theorem inSpan_add {n : Nat} {vs : List (Fin n → Rat)} {u w : Fin n → Rat}
    (hu : InSpan vs u) (hw : InSpan vs w) : InSpan vs (fun i => u i + w i) := by
  induction hu with
  | zero => exact inSpan_congr hw (fun i => (Rat.zero_add (w i)).symm)
  | add_smul v hv c u' _ ih =>
    exact inSpan_congr (InSpan.add_smul v hv c _ ih) (fun i => (Rat.add_assoc (c * v i) (u' i) (w i)).symm)

private theorem inSpan_smul {n : Nat} {vs : List (Fin n → Rat)} {u : Fin n → Rat}
    (r : Rat) (hu : InSpan vs u) : InSpan vs (fun i => r * u i) := by
  induction hu with
  | zero => exact inSpan_congr InSpan.zero (fun _ => (Rat.mul_zero r).symm)
  | add_smul v hv c u' _ ih =>
    exact inSpan_congr (InSpan.add_smul v hv (r * c) _ ih)
      (fun i => by rw [Rat.mul_add, Rat.mul_assoc])

private theorem dot_inSpan_zero {n : Nat} {vs : List (Fin n → Rat)} {α w : Fin n → Rat}
    (hα : ∀ v ∈ vs, dot α v = 0) (hw : InSpan vs w) : dot α w = 0 := by
  induction hw with
  | zero => exact dot_zero_right α
  | add_smul v hv c u _ ih =>
    rw [dot_add_right, dot_smul_right, hα v hv, Rat.mul_zero, ih, Rat.add_zero]

private theorem find_pivot_dec {n : Nat} (vs : List (Fin (n + 1) → Rat)) :
    (∃ v ∈ vs, v 0 ≠ 0) ∨ (∀ v ∈ vs, v 0 = 0) := by
  induction vs with
  | nil => right; intro _ hv; cases hv
  | cons v vs ih =>
    by_cases hv0 : v 0 = 0
    · rcases ih with ⟨v', hv', hne⟩ | hall
      · exact Or.inl ⟨v', List.mem_cons_of_mem v hv', hne⟩
      · right
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hv0
        · exact hall w hmem
    · exact Or.inl ⟨v, List.mem_cons_self .., hv0⟩

private theorem inSpan_all_iff_ortho_zero :
    ∀ (n : Nat) (vs : List (Fin n → Rat)),
      (∀ w : Fin n → Rat, InSpan vs w) ↔
        (∀ α : Fin n → Rat, (∀ v ∈ vs, dot α v = 0) → ∀ i, α i = 0)
  | 0, vs => by
    constructor
    · intro _ _ _ i; exact Fin.elim0 i
    · intro _ w
      exact inSpan_congr InSpan.zero (fun i => Fin.elim0 i)
  | n + 1, vs => by
    constructor
    · intro hall α hα i
      have h0 := dot_inSpan_zero hα (hall (stdBasis i))
      rw [dot_stdBasis_right] at h0
      exact h0
    · intro hortho
      rcases find_pivot_dec vs with ⟨v0, hv0, hv0_ne⟩ | hall0
      · let elim : (Fin (n + 1) → Rat) → (Fin n → Rat) :=
          fun v i => v i.succ + -(v 0 * (v0 0)⁻¹ * v0 i.succ)
        let vs' : List (Fin n → Rat) := vs.map elim
        have hortho' : ∀ α' : Fin n → Rat, (∀ v' ∈ vs', dot α' v' = 0) → ∀ i, α' i = 0 := by
          intro α' hα'
          let α0 : Rat := -((v0 0)⁻¹ * dot α' (fun i => v0 i.succ))
          let α : Fin (n + 1) → Rat := finCons α0 α'
          have hα_zero : ∀ v ∈ vs, dot α v = 0 := by
            intro v hv
            have hmem : elim v ∈ vs' := List.mem_map_of_mem hv
            have he0 := hα' (elim v) hmem
            have hdot_elim : dot α' (elim v) =
                dot α' (fun i => v i.succ) + -(v 0 * (v0 0)⁻¹ * dot α' (fun i => v0 i.succ)) := by
              unfold elim
              rw [dot_add_right]
              congr 1
              have hneg : (fun i : Fin n => -(v 0 * (v0 0)⁻¹ * v0 i.succ)) =
                  (fun i : Fin n => -(v 0 * (v0 0)⁻¹) * v0 i.succ) := by
                funext i; rw [Rat.neg_mul]
              rw [hneg, dot_smul_right, Rat.neg_mul]
            have hdot_α : dot α v = α0 * v 0 + dot α' (fun i => v i.succ) := rfl
            rw [hdot_α]
            have hα0_mul : α0 * v 0 = -(v 0 * (v0 0)⁻¹ * dot α' (fun i => v0 i.succ)) := by
              dsimp only [α0]
              rw [Rat.neg_mul, Rat.mul_comm ((v0 0)⁻¹ * dot α' (fun i => v0 i.succ)) (v 0),
                ← Rat.mul_assoc]
            rw [hα0_mul, Rat.add_comm, ← hdot_elim, he0]
          have hα_all := hortho α hα_zero
          intro i
          exact hα_all i.succ
        have ih_span : ∀ w' : Fin n → Rat, InSpan vs' w' :=
          (inSpan_all_iff_ortho_zero n vs').mpr hortho'
        have hlift : ∀ u' : Fin n → Rat, InSpan vs' u' → InSpan vs (finCons 0 u') := by
          intro u' hu'
          induction hu' with
          | zero =>
            exact inSpan_congr InSpan.zero (fun i => by
              cases i using Fin.cases with
              | zero => rfl
              | succ _ => rfl)
          | add_smul v' hv' c u0 _ ihu =>
            rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
            have hvec : InSpan vs (finCons 0 (elim v)) := by
              have hv_in : InSpan vs v :=
                inSpan_congr (InSpan.add_smul v hv 1 _ InSpan.zero)
                  (fun i => by rw [Rat.one_mul, Rat.add_zero])
              have hv0_in : InSpan vs (fun i => -(v 0 * (v0 0)⁻¹) * v0 i) :=
                inSpan_congr (InSpan.add_smul v0 hv0 (-(v 0 * (v0 0)⁻¹)) _ InSpan.zero)
                  (fun i => by rw [Rat.add_zero])
              refine inSpan_congr (inSpan_add hv_in hv0_in) (fun i => ?_)
              cases i using Fin.cases with
              | zero =>
                change v 0 + -(v 0 * (v0 0)⁻¹) * v0 0 = 0
                rw [Rat.neg_mul, Rat.mul_assoc, Rat.mul_comm (v0 0)⁻¹ (v0 0),
                  Rat.mul_inv_cancel (v0 0) hv0_ne, Rat.mul_one, Rat.add_neg_cancel]
              | succ j =>
                change v j.succ + -(v 0 * (v0 0)⁻¹) * v0 j.succ =
                  v j.succ + -(v 0 * (v0 0)⁻¹ * v0 j.succ)
                rw [Rat.neg_mul]
            exact inSpan_congr (inSpan_add (inSpan_smul c hvec) ihu) (fun i => by
              cases i using Fin.cases with
              | zero =>
                change c * 0 + 0 = 0
                rw [Rat.mul_zero, Rat.add_zero]
              | succ _ => rfl)
        intro w
        have hw'_in : InSpan vs (finCons 0 (elim w)) := hlift (elim w) (ih_span (elim w))
        have hw0_in : InSpan vs (fun i => (w 0 * (v0 0)⁻¹) * v0 i) :=
          inSpan_congr (InSpan.add_smul v0 hv0 (w 0 * (v0 0)⁻¹) _ InSpan.zero)
            (fun i => by rw [Rat.add_zero])
        refine inSpan_congr (inSpan_add hw0_in hw'_in) (fun i => ?_)
        cases i using Fin.cases with
        | zero =>
          change w 0 * (v0 0)⁻¹ * v0 0 + 0 = w 0
          rw [Rat.add_zero, Rat.mul_assoc, Rat.mul_comm (v0 0)⁻¹ (v0 0),
            Rat.mul_inv_cancel (v0 0) hv0_ne, Rat.mul_one]
        | succ j =>
          change w 0 * (v0 0)⁻¹ * v0 j.succ + (w j.succ + -(w 0 * (v0 0)⁻¹ * v0 j.succ)) = w j.succ
          rw [Rat.add_comm (w j.succ), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      · exfalso
        have hα0 : ∀ v ∈ vs, dot (stdBasis (n := n + 1) 0) v = 0 := by
          intro v hv
          unfold dot stdBasis
          simp only [sumFin, ↓reduceIte, Rat.one_mul, hall0 v hv, Rat.zero_add]
          rw [sumFin_congr (g := fun _ => 0) (fun j => by
            have hne : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero j
            rw [if_neg hne, Rat.zero_mul]), sumFin_zero]
        have h10 : (stdBasis (n := n + 1) 0) 0 = 0 := hortho (stdBasis 0) hα0 0
        exact rat_one_ne_zero h10

-- ============================================================================
-- Section 6: Part 2 — Koszul Duality Equivalence for Finite-Dimensional Lie Algebras
-- ============================================================================

private def bracketList {n : Nat} (L : FinLieAlg n) : List (Fin n → Rat) :=
  (finList n).flatMap (fun i => (finList n).map (fun j => bracketVec L i j))

private theorem mem_bracketList {n : Nat} (L : FinLieAlg n) (v : Fin n → Rat) :
    v ∈ bracketList L ↔ ∃ i j : Fin n, bracketVec L i j = v := by
  unfold bracketList
  rw [List.mem_flatMap]
  constructor
  · intro ⟨i, _, hj⟩
    rcases List.mem_map.mp hj with ⟨j, _, rfl⟩
    exact ⟨i, j, rfl⟩
  · intro ⟨i, j, h⟩
    exact ⟨i, mem_finList i, List.mem_map.mpr ⟨j, mem_finList j, h⟩⟩

private theorem inDerived_iff_inSpan {n : Nat} (L : FinLieAlg n) (w : Fin n → Rat) :
    InDerived L w ↔ InSpan (bracketList L) w := by
  constructor
  · intro h
    induction h with
    | zero => exact InSpan.zero
    | add_bracket i j r u _ ih =>
      exact InSpan.add_smul (bracketVec L i j) ((mem_bracketList L _).mpr ⟨i, j, rfl⟩) r u ih
  · intro h
    induction h with
    | zero => exact InDerived.zero
    | add_smul v hv c u _ ih =>
      rcases (mem_bracketList L v).mp hv with ⟨i, j, rfl⟩
      exact InDerived.add_bracket i j c u ih

private theorem part2_koszul_duality (n : Nat) (L : FinLieAlg n) :
    (∀ (α : Fin n → Rat) (i j k : Fin n), ceD2 L (ceD1 L α) i j k = 0) ∧
    (IsPerfectLie L ↔ (∀ α : Fin n → Rat, IsAbelianLieHom L α → ∀ i, α i = 0)) ∧
    (IsPerfectLie L ↔ IsPerfectCE L) := by
  have h1 : IsPerfectLie L ↔ (∀ α : Fin n → Rat, IsAbelianLieHom L α → ∀ i, α i = 0) := by
    have hspan : IsPerfectLie L ↔ (∀ w : Fin n → Rat, InSpan (bracketList L) w) :=
      forall_congr' (fun w => inDerived_iff_inSpan L w)
    rw [hspan, inSpan_all_iff_ortho_zero]
    constructor
    · intro h α hα
      apply h α
      intro v hv
      rcases (mem_bracketList L v).mp hv with ⟨i, j, rfl⟩
      exact hα i j
    · intro h α hα
      apply h α
      intro i j
      exact hα (bracketVec L i j) ((mem_bracketList L _).mpr ⟨i, j, rfl⟩)
  have h2 : (∀ α : Fin n → Rat, IsAbelianLieHom L α → ∀ i, α i = 0) ↔ IsPerfectCE L := by
    unfold IsAbelianLieHom IsPerfectCE ceD1
    constructor
    · intro h α hα
      apply h α
      intro i j
      exact rat_neg_eq_zero.mp (hα i j)
    · intro h α hα
      apply h α
      intro i j
      exact rat_neg_eq_zero.mpr (hα i j)
  exact ⟨ceD2_ceD1_zero L, h1, h1.trans h2⟩

-- ============================================================================
-- Section 7: Part 3 — General CDGA Perfection & Universal Property
-- ============================================================================

private def closedSubCDGA (A : AugCDGA) : AugCDGA where
  I := { a : A.I // A.d a = A.zero }
  zero := ⟨A.zero, A.d_zero⟩
  add a b := ⟨A.add a.1 b.1, by rw [A.d_add, a.2, b.2, A.add_zero]⟩
  mul a b := ⟨A.mul a.1 b.1, by rw [A.d_mul, a.2, b.2, A.mul_zero_left, A.mul_zero_right, A.add_zero]⟩
  d _ := ⟨A.zero, A.d_zero⟩
  add_zero a := Subtype.ext (A.add_zero a.1)
  mul_zero_left a := Subtype.ext (A.mul_zero_left a.1)
  mul_zero_right a := Subtype.ext (A.mul_zero_right a.1)
  d_zero := rfl
  d_add _ _ := Subtype.ext (A.add_zero A.zero).symm
  d_mul a b := Subtype.ext (by
    change A.zero = A.add (A.mul A.zero b.1) (A.mul a.1 A.zero)
    rw [A.mul_zero_left, A.mul_zero_right, A.add_zero])

private def closedSubIncl (A : AugCDGA) : AugCDGAHom (closedSubCDGA A) A where
  toFun := Subtype.val
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d a := a.2.symm

private theorem part3_cdga_universal (A : AugCDGA) :
    IsPerfectCDGA A ↔
      (∀ (B : AugCDGA), (∀ b : B.I, B.d b = B.zero) →
        ∀ (f : AugCDGAHom B A) (b : B.I), InIdealSq A (f.toFun b)) := by
  constructor
  · intro hperf B hdB f b
    apply hperf (f.toFun b)
    rw [← f.map_d, hdB b, f.map_zero]
  · intro huniv x hx
    exact huniv (closedSubCDGA A) (fun _ => rfl) (closedSubIncl A) ⟨x, hx⟩

-- ============================================================================
-- Section 8: Part 4 — Concrete Witnesses: sl₂(ℚ) and Heisenberg h₃(ℚ)
-- ============================================================================

private theorem sl2_antisymm (i j k : Fin 3) : sl2Const i j k = -(sl2Const j i k) := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  match i, hi, j, hj, k, hk with
  | 0, _, 0, _, 0, _ => exact Rat.neg_zero.symm
  | 0, _, 0, _, 1, _ => exact Rat.neg_zero.symm
  | 0, _, 0, _, 2, _ => exact Rat.neg_zero.symm
  | 0, _, 1, _, 0, _ => exact Rat.neg_zero.symm
  | 0, _, 1, _, 1, _ => exact (Rat.neg_neg 2).symm
  | 0, _, 1, _, 2, _ => exact Rat.neg_zero.symm
  | 0, _, 2, _, 0, _ => exact Rat.neg_zero.symm
  | 0, _, 2, _, 1, _ => exact Rat.neg_zero.symm
  | 0, _, 2, _, 2, _ => rfl
  | 1, _, 0, _, 0, _ => exact Rat.neg_zero.symm
  | 1, _, 0, _, 1, _ => rfl
  | 1, _, 0, _, 2, _ => exact Rat.neg_zero.symm
  | 1, _, 1, _, 0, _ => exact Rat.neg_zero.symm
  | 1, _, 1, _, 1, _ => exact Rat.neg_zero.symm
  | 1, _, 1, _, 2, _ => exact Rat.neg_zero.symm
  | 1, _, 2, _, 0, _ => exact (Rat.neg_neg 1).symm
  | 1, _, 2, _, 1, _ => exact Rat.neg_zero.symm
  | 1, _, 2, _, 2, _ => exact Rat.neg_zero.symm
  | 2, _, 0, _, 0, _ => exact Rat.neg_zero.symm
  | 2, _, 0, _, 1, _ => exact Rat.neg_zero.symm
  | 2, _, 0, _, 2, _ => exact (Rat.neg_neg 2).symm
  | 2, _, 1, _, 0, _ => rfl
  | 2, _, 1, _, 1, _ => exact Rat.neg_zero.symm
  | 2, _, 1, _, 2, _ => exact Rat.neg_zero.symm
  | 2, _, 2, _, 0, _ => exact Rat.neg_zero.symm
  | 2, _, 2, _, 1, _ => exact Rat.neg_zero.symm
  | 2, _, 2, _, 2, _ => exact Rat.neg_zero.symm

private theorem jacobi_term_eq_pair {n : Nat} (c : Fin n → Fin n → Fin n → Rat)
    (hant : ∀ a b m, c a b m = -(c b a m)) (i k l : Fin n) :
    sumFin (fun m => c i i m * c m k l + c i k m * c m i l + c k i m * c m i l) = 0 := by
  rw [sumFin_congr (g := fun _ => 0) (fun m => by
    have hii : c i i m = 0 := rat_eq_zero_of_eq_neg (hant i i m)
    rw [hii, Rat.zero_mul, Rat.zero_add, hant k i m, Rat.neg_mul, Rat.add_neg_cancel]),
    sumFin_zero]

private theorem jacobi_cycle {n : Nat} (c : Fin n → Fin n → Fin n → Rat) (i j k l : Fin n) :
    sumFin (fun m => c i j m * c m k l + c j k m * c m i l + c k i m * c m j l) =
    sumFin (fun m => c j k m * c m i l + c k i m * c m j l + c i j m * c m k l) := by
  apply sumFin_congr
  intro m
  rw [Rat.add_assoc, Rat.add_comm (c i j m * c m k l)]

private theorem jacobi_swap {n : Nat} (c : Fin n → Fin n → Fin n → Rat)
    (hant : ∀ a b m, c a b m = -(c b a m)) (i j k l : Fin n) :
    sumFin (fun m => c j i m * c m k l + c i k m * c m j l + c k j m * c m i l) =
    -(sumFin (fun m => c i j m * c m k l + c j k m * c m i l + c k i m * c m j l)) := by
  rw [← sumFin_neg]
  apply sumFin_congr
  intro m
  rw [hant j i m, hant i k m, hant k j m, Rat.neg_mul, Rat.neg_mul, Rat.neg_mul,
    Rat.neg_add, Rat.neg_add, Rat.add_assoc, Rat.add_comm (-(c k i m * c m j l)), ← Rat.add_assoc]

private theorem sumFin3_eq (f : Fin 3 → Rat) :
    sumFin f = f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + f ⟨2, by omega⟩) := by
  simp only [sumFin, Fin.succ, Rat.add_zero]
  rfl

private theorem sl2_jacobi_012 (l : Fin 3) :
    sumFin (fun m => sl2Const ⟨0, by omega⟩ ⟨1, by omega⟩ m * sl2Const m ⟨2, by omega⟩ l +
      sl2Const ⟨1, by omega⟩ ⟨2, by omega⟩ m * sl2Const m ⟨0, by omega⟩ l +
      sl2Const ⟨2, by omega⟩ ⟨0, by omega⟩ m * sl2Const m ⟨1, by omega⟩ l) = 0 := by
  rw [sumFin3_eq]
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ =>
    change (0 * 0 + 1 * 0 + 0 * 0) + ((2 * 1 + 0 * 0 + 0 * 0) + (0 * 0 + 0 * 0 + 2 * (-1))) = 0
    simp only [Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.mul_one, Rat.mul_neg,
      Rat.add_neg_cancel]
  | 1, _ =>
    change (0 * 0 + 1 * 0 + 0 * 2) + ((2 * 0 + 0 * (-2) + 0 * 0) + (0 * 0 + 0 * 0 + 2 * 0)) = 0
    simp only [Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  | 2, _ =>
    change (0 * (-2) + 1 * 0 + 0 * 0) + ((2 * 0 + 0 * 0 + 0 * 0) + (0 * 0 + 0 * 2 + 2 * 0)) = 0
    simp only [Rat.zero_mul, Rat.mul_zero, Rat.add_zero]

private theorem sl2_jacobi (i j k l : Fin 3) :
    sumFin (fun m => sl2Const i j m * sl2Const m k l +
      sl2Const j k m * sl2Const m i l + sl2Const k i m * sl2Const m j l) = 0 := by
  by_cases hij : i = j
  · subst hij; exact jacobi_term_eq_pair sl2Const sl2_antisymm i k l
  · by_cases hjk : j = k
    · subst hjk
      rw [jacobi_cycle]
      exact jacobi_term_eq_pair sl2Const sl2_antisymm j i l
    · by_cases hki : k = i
      · subst hki
        rw [jacobi_cycle, jacobi_cycle]
        exact jacobi_term_eq_pair sl2Const sl2_antisymm k j l
      · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
        have hne1 : i ≠ j := fun h => hij (Fin.ext h)
        have hne2 : j ≠ k := fun h => hjk (Fin.ext h)
        have hne3 : k ≠ i := fun h => hki (Fin.ext h)
        have hcases :
            (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
            (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by omega
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact sl2_jacobi_012 l
        · rw [← jacobi_cycle]; exact sl2_jacobi_012 l
        · rw [← jacobi_cycle, ← jacobi_cycle]; exact sl2_jacobi_012 l
        · rw [jacobi_swap sl2Const sl2_antisymm, sl2_jacobi_012 l, Rat.neg_zero]
        · rw [jacobi_cycle, jacobi_swap sl2Const sl2_antisymm, ← jacobi_cycle, sl2_jacobi_012 l,
            Rat.neg_zero]
        · rw [jacobi_cycle, jacobi_cycle, jacobi_swap sl2Const sl2_antisymm, ← jacobi_cycle,
            ← jacobi_cycle, sl2_jacobi_012 l, Rat.neg_zero]

private def sl2Lie : FinLieAlg 3 where
  c := sl2Const
  antisymm := sl2_antisymm
  jacobi := sl2_jacobi

private theorem sl2_isPerfectCE : IsPerfectCE sl2Lie := by
  intro α hα
  have h0 : α ⟨0, by omega⟩ = 0 := by
    have h12 := rat_neg_eq_zero.mp (hα ⟨1, by omega⟩ ⟨2, by omega⟩)
    unfold dot bracketVec sl2Lie at h12
    rw [sumFin3_eq] at h12
    change α ⟨0, by omega⟩ * 1 + (α ⟨1, by omega⟩ * 0 + α ⟨2, by omega⟩ * 0) = 0 at h12
    simp only [Rat.mul_one, Rat.mul_zero, Rat.add_zero] at h12
    exact h12
  have h1 : α ⟨1, by omega⟩ = 0 := by
    have h01 := rat_neg_eq_zero.mp (hα ⟨0, by omega⟩ ⟨1, by omega⟩)
    unfold dot bracketVec sl2Lie at h01
    rw [sumFin3_eq] at h01
    change α ⟨0, by omega⟩ * 0 + (α ⟨1, by omega⟩ * 2 + α ⟨2, by omega⟩ * 0) = 0 at h01
    simp only [Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h01
    rcases rat_mul_eq_zero h01 with ha | h2
    · exact ha
    · exact absurd h2 rat_two_ne_zero
  have h2 : α ⟨2, by omega⟩ = 0 := by
    have h20 := rat_neg_eq_zero.mp (hα ⟨2, by omega⟩ ⟨0, by omega⟩)
    unfold dot bracketVec sl2Lie at h20
    rw [sumFin3_eq] at h20
    change α ⟨0, by omega⟩ * 0 + (α ⟨1, by omega⟩ * 0 + α ⟨2, by omega⟩ * 2) = 0 at h20
    simp only [Rat.mul_zero, Rat.zero_add] at h20
    rcases rat_mul_eq_zero h20 with ha | h2'
    · exact ha
    · exact absurd h2' rat_two_ne_zero
  intro i
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem heis3_antisymm (i j k : Fin 3) : heis3Const i j k = -(heis3Const j i k) := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  match i, hi, j, hj, k, hk with
  | 0, _, 1, _, 2, _ => exact (Rat.neg_neg 1).symm
  | 1, _, 0, _, 2, _ => rfl
  | 0, _, 0, _, 0, _ | 0, _, 0, _, 1, _ | 0, _, 0, _, 2, _
  | 0, _, 1, _, 0, _ | 0, _, 1, _, 1, _
  | 0, _, 2, _, 0, _ | 0, _, 2, _, 1, _ | 0, _, 2, _, 2, _
  | 1, _, 0, _, 0, _ | 1, _, 0, _, 1, _
  | 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _ | 1, _, 1, _, 2, _
  | 1, _, 2, _, 0, _ | 1, _, 2, _, 1, _ | 1, _, 2, _, 2, _
  | 2, _, 0, _, 0, _ | 2, _, 0, _, 1, _ | 2, _, 0, _, 2, _
  | 2, _, 1, _, 0, _ | 2, _, 1, _, 1, _ | 2, _, 1, _, 2, _
  | 2, _, 2, _, 0, _ | 2, _, 2, _, 1, _ | 2, _, 2, _, 2, _ =>
    exact Rat.neg_zero.symm

private theorem heis3_mul_zero (a b c d m : Fin 3) :
    heis3Const a b m * heis3Const m c d = 0 := by
  rcases m with ⟨m, hm⟩
  match m, hm with
  | 0, _ =>
    have h0 : heis3Const a b ⟨0, by omega⟩ = 0 := by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      match a, ha, b, hb with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
    rw [h0, Rat.zero_mul]
  | 1, _ =>
    have h1 : heis3Const a b ⟨1, by omega⟩ = 0 := by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      match a, ha, b, hb with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
    rw [h1, Rat.zero_mul]
  | 2, _ =>
    have h2 : heis3Const ⟨2, by omega⟩ c d = 0 := by
      rcases c with ⟨c, hc⟩; rcases d with ⟨d, hd⟩
      match c, hc, d, hd with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
    rw [h2, Rat.mul_zero]

private def heis3Lie : FinLieAlg 3 where
  c := heis3Const
  antisymm := heis3_antisymm
  jacobi i j k l := by
    rw [sumFin_congr (fun m => by
      rw [heis3_mul_zero i j k l m, heis3_mul_zero j k i l m, heis3_mul_zero k i j l m,
        Rat.add_zero, Rat.add_zero]), sumFin_zero]

private theorem heis3_not_perfectCE : ¬IsPerfectCE heis3Lie := by
  intro hperf
  let α : Fin 3 → Rat
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
  have hclosed : ∀ i j : Fin 3, ceD1 heis3Lie α i j = 0 := by
    intro i j
    unfold ceD1 dot bracketVec heis3Lie
    rw [rat_neg_eq_zero, sumFin3_eq]
    change 1 * heis3Const i j ⟨0, by omega⟩ + (0 * heis3Const i j ⟨1, by omega⟩ +
      0 * heis3Const i j ⟨2, by omega⟩) = 0
    rw [Rat.one_mul, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
  exact rat_one_ne_zero (hperf α hclosed ⟨0, by omega⟩)

private theorem part4_witnesses :
    (∃ L : FinLieAlg 3, L.c = sl2Const ∧ IsPerfectLie L ∧ IsPerfectCE L) ∧
    (∃ L : FinLieAlg 3, L.c = heis3Const ∧ (∃ i j k, L.c i j k ≠ 0) ∧
      ¬IsPerfectLie L ∧ ¬IsPerfectCE L) := by
  have hsl2_iff := (part2_koszul_duality 3 sl2Lie).2.2
  have hheis_iff := (part2_koszul_duality 3 heis3Lie).2.2
  refine ⟨⟨sl2Lie, rfl, hsl2_iff.mpr sl2_isPerfectCE, sl2_isPerfectCE⟩,
    ⟨heis3Lie, rfl, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, rat_one_ne_zero⟩,
      fun h => heis3_not_perfectCE (hheis_iff.mp h), heis3_not_perfectCE⟩⟩

end OMA.P_mo_410121

theorem OMA.solution : type_of% @OMA.S_mo_410121.main :=
  ⟨OMA.P_mo_410121.part1_pos_graded,
   OMA.P_mo_410121.part2_koszul_duality,
   OMA.P_mo_410121.part3_cdga_universal,
   OMA.P_mo_410121.part4_witnesses⟩
