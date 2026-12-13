import OMAStatements.S_mo_270103
import Mathlib.Data.Rat.Lemmas

namespace OMA.S_mo_270103_Proof

open OMA.S_mo_270103

/-! ## Field arithmetic in `ℚ(i) = ℚ × ℚ` -/

private def qiInv (z : ℚ × ℚ) : ℚ × ℚ :=
  let d := z.1 * z.1 + z.2 * z.2
  (z.1 / d, -z.2 / d)

private theorem rat_sq_nonneg (a : ℚ) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Rat.mul_nonneg ha ha
  · have hlt : a < 0 := Rat.not_le.mp ha
    have hle : a ≤ 0 := Rat.le_of_lt hlt
    have hneg : 0 ≤ -a := by
      have := (Rat.add_le_add_right (c := -a)).mpr hle
      simpa [Rat.add_neg_cancel] using this
    have hmul : 0 ≤ (-a) * (-a) := Rat.mul_nonneg hneg hneg
    simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hmul

private theorem rat_sq_pos {a : ℚ} (ha : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  · exact Rat.mul_pos hpos hpos
  · have hle : a ≤ 0 := Rat.not_lt.mp hpos
    have hlt : a < 0 := Rat.lt_iff_le_and_ne.mpr ⟨hle, ha⟩
    have hneg : 0 < -a := by
      have := (Rat.add_lt_add_right (c := -a)).mpr hlt
      simpa [Rat.add_neg_cancel] using this
    have hmul : 0 < (-a) * (-a) := Rat.mul_pos hneg hneg
    simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hmul

private theorem qi_norm_ne_zero {z : ℚ × ℚ} (hz : z ≠ (0, 0)) :
    z.1 * z.1 + z.2 * z.2 ≠ 0 := by
  intro h0
  by_cases h1 : z.1 = 0
  · by_cases h2 : z.2 = 0
    · exact hz (Prod.ext h1 h2)
    · have hp := rat_sq_pos h2
      rw [h1, Rat.zero_mul, Rat.zero_add] at h0
      rw [h0] at hp
      exact Rat.lt_irrefl hp
  · have hp1 := rat_sq_pos h1
    have hnn2 := rat_sq_nonneg z.2
    have hle : z.1 * z.1 ≤ z.1 * z.1 + z.2 * z.2 := by
      have := (Rat.add_le_add_left (c := z.1 * z.1)).mpr hnn2
      simpa using this
    rw [h0] at hle
    exact Rat.not_lt.mpr hle hp1

private theorem qiMul_comm (z w : ℚ × ℚ) : qiMul z w = qiMul w z := by
  apply Prod.ext <;> simp only [qiMul]
  · rw [Rat.mul_comm z.1 w.1, Rat.mul_comm z.2 w.2]
  · rw [Rat.mul_comm z.1 w.2, Rat.mul_comm z.2 w.1, Rat.add_comm]

private theorem qiMul_assoc (a b c : ℚ × ℚ) :
    qiMul (qiMul a b) c = qiMul a (qiMul b c) := by
  apply Prod.ext <;> simp only [qiMul]
  · simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.mul_neg,
      Rat.neg_add, Rat.mul_assoc]
    rw [Rat.add_assoc (a.1 * (b.1 * c.1)), Rat.add_assoc (a.1 * (b.1 * c.1)),
      Rat.add_comm (-(a.2 * (b.2 * c.1))) (-(a.1 * (b.2 * c.2)) + -(a.2 * (b.1 * c.2))),
      Rat.add_assoc (-(a.1 * (b.2 * c.2))),
      ← Rat.add_assoc (a.1 * (b.1 * c.1)),
      Rat.add_comm (-(a.2 * (b.1 * c.2))) (-(a.2 * (b.2 * c.1)))]
  · simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.mul_neg,
      Rat.mul_assoc]
    rw [Rat.add_assoc (a.1 * (b.1 * c.2)), Rat.add_assoc (a.1 * (b.1 * c.2)),
      Rat.add_comm (-(a.2 * (b.2 * c.2))) (a.1 * (b.2 * c.1) + a.2 * (b.1 * c.1)),
      Rat.add_assoc (a.1 * (b.2 * c.1)),
      ← Rat.add_assoc (a.1 * (b.1 * c.2))]

private theorem qiMul_one (z : ℚ × ℚ) : qiMul z (1, 0) = z := by
  cases z; simp [qiMul]

private theorem qiOne_mul (z : ℚ × ℚ) : qiMul (1, 0) z = z := by
  cases z; simp [qiMul]

private theorem qiMul_zero (z : ℚ × ℚ) : qiMul z (0, 0) = (0, 0) := by
  simp [qiMul]

private theorem qiZero_mul (z : ℚ × ℚ) : qiMul (0, 0) z = (0, 0) := by
  simp [qiMul]

private theorem qiSub_self (z : ℚ × ℚ) : qiSub z z = (0, 0) := by
  simp [qiSub]

private theorem qiSub_eq_zero {z w : ℚ × ℚ} (h : qiSub z w = (0, 0)) : z = w := by
  have h1 : z.1 - w.1 = 0 := congrArg Prod.fst h
  have h2 : z.2 - w.2 = 0 := congrArg Prod.snd h
  apply Prod.ext
  · have := congrArg (· + w.1) h1
    simpa [Rat.sub_eq_add_neg, Rat.add_assoc] using this
  · have := congrArg (· + w.2) h2
    simpa [Rat.sub_eq_add_neg, Rat.add_assoc] using this

private theorem qiInv_mul_cancel {z : ℚ × ℚ} (hz : z ≠ (0, 0)) :
    qiMul (qiInv z) z = (1, 0) := by
  have hd : z.1 * z.1 + z.2 * z.2 ≠ 0 := qi_norm_ne_zero hz
  apply Prod.ext <;> simp only [qiMul, qiInv]
  · simp only [Rat.div_def, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
    rw [Rat.mul_assoc z.1, Rat.mul_comm (z.1 * z.1 + z.2 * z.2)⁻¹ z.1, ← Rat.mul_assoc z.1,
      Rat.mul_assoc z.2, Rat.mul_comm (z.1 * z.1 + z.2 * z.2)⁻¹ z.2, ← Rat.mul_assoc z.2,
      ← Rat.add_mul, Rat.mul_inv_cancel _ hd]
  · simp only [Rat.div_def, Rat.neg_mul]
    rw [Rat.mul_assoc z.1, Rat.mul_comm (z.1 * z.1 + z.2 * z.2)⁻¹ z.2, ← Rat.mul_assoc z.1,
      Rat.mul_assoc z.2, Rat.mul_comm (z.1 * z.1 + z.2 * z.2)⁻¹ z.1, ← Rat.mul_assoc z.2,
      Rat.mul_comm z.2 z.1, Rat.add_comm, Rat.neg_add_cancel]

private theorem qiMul_inv_cancel {z : ℚ × ℚ} (hz : z ≠ (0, 0)) :
    qiMul z (qiInv z) = (1, 0) := by
  rw [qiMul_comm]
  exact qiInv_mul_cancel hz

private theorem qiMul_left_cancel {a x y : ℚ × ℚ} (ha : a ≠ (0, 0))
    (h : qiMul a x = qiMul a y) : x = y := by
  have h1 := congrArg (qiMul (qiInv a)) h
  rw [← qiMul_assoc, ← qiMul_assoc, qiInv_mul_cancel ha, qiOne_mul, qiOne_mul] at h1
  exact h1

/-! ## Part 1: Constant vanishing of local-system cohomology `H^•(C, 𝕍_t) = 0` -/

private theorem part1 (lam1 lam2 : ℚ × ℚ) (hlam1 : lam1 ≠ (1, 0)) :
    (∀ x, locD1 lam1 lam2 (locD0 lam1 lam2 x) = (0, 0)) ∧
    (∀ x, locD0 lam1 lam2 x = ((0, 0), (0, 0)) → x = (0, 0)) ∧
    (∀ ab, locD1 lam1 lam2 ab = (0, 0) ↔ ∃ x, locD0 lam1 lam2 x = ab) ∧
    (∀ z, ∃ ab, locD1 lam1 lam2 ab = z) := by
  have hne : qiSub lam1 (1, 0) ≠ (0, 0) := fun h0 => hlam1 (qiSub_eq_zero h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [locD1, locD0]
    rw [← qiMul_assoc, qiMul_comm (qiSub lam1 (1, 0)) (qiSub lam2 (1, 0)), qiMul_assoc,
      qiSub_self]
  · intro x hx
    have h1 : qiMul (qiSub lam1 (1, 0)) x = (0, 0) := congrArg Prod.fst hx
    rw [← qiMul_zero (qiSub lam1 (1, 0))] at h1
    exact qiMul_left_cancel hne h1
  · intro ab
    constructor
    · intro hd1
      have heq : qiMul (qiSub lam1 (1, 0)) ab.2 = qiMul (qiSub lam2 (1, 0)) ab.1 :=
        qiSub_eq_zero hd1
      let x := qiMul (qiInv (qiSub lam1 (1, 0))) ab.1
      refine ⟨x, Prod.ext ?_ ?_⟩
      · simp only [locD0, x, ← qiMul_assoc, qiMul_inv_cancel hne, qiOne_mul]
      · simp only [locD0, x]
        apply qiMul_left_cancel hne
        rw [← qiMul_assoc, qiMul_comm (qiSub lam1 (1, 0)) (qiSub lam2 (1, 0)),
          qiMul_assoc (qiSub lam2 (1, 0)), ← qiMul_assoc (qiSub lam1 (1, 0)),
          qiMul_inv_cancel hne, qiOne_mul, heq]
    · rintro ⟨x, rfl⟩
      simp only [locD1, locD0]
      rw [← qiMul_assoc, qiMul_comm (qiSub lam1 (1, 0)) (qiSub lam2 (1, 0)), qiMul_assoc,
        qiSub_self]
  · intro z
    refine ⟨((0, 0), qiMul (qiInv (qiSub lam1 (1, 0))) z), ?_⟩
    simp only [locD1, qiMul_zero, ← qiMul_assoc, qiMul_inv_cancel hne, qiOne_mul]
    cases z; simp [qiSub]

/-! ## Part 2a: Punctured disk (`0 < t₁² + t₂² < 1`): `∂̄_t` is bijective -/

private theorem int_cast_sq_ne_between (m n : ℤ) (t : ℚ × ℚ)
    (hpos : 0 < t.1 * t.1 + t.2 * t.2) (hlt : t.1 * t.1 + t.2 * t.2 < 1)
    (hm : (m : ℚ) + t.1 = 0) (hn : -(n : ℚ) + t.2 = 0) : False := by
  have ht1 : t.1 = -(m : ℚ) := by
    have := congrArg (· + -(m : ℚ)) hm
    simpa [Rat.add_comm, Rat.add_assoc] using this
  have ht2 : t.2 = (n : ℚ) := by
    have := congrArg (· + (n : ℚ)) hn
    simpa [Rat.add_comm, Rat.add_assoc] using this
  have hnorm : t.1 * t.1 + t.2 * t.2 = ((m * m + n * n : ℤ) : ℚ) := by
    rw [ht1, ht2, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    simp
  rw [hnorm] at hpos hlt
  have h1 : (0 : ℤ) < m * m + n * n := by
    rw [Rat.lt_iff] at hpos
    simp only [Rat.num_zero, Rat.den_zero, Rat.num_intCast, Rat.den_intCast,
      Int.ofNat_one, Int.mul_one] at hpos
    exact hpos
  have h2 : m * m + n * n < (1 : ℤ) := by
    rw [Rat.lt_iff] at hlt
    simp only [Rat.num_one, Rat.den_one, Rat.num_intCast, Rat.den_intCast,
      Int.ofNat_one, Int.mul_one] at hlt
    exact hlt
  omega

private theorem part2a (t : ℚ × ℚ)
    (hpos : 0 < t.1 * t.1 + t.2 * t.2) (hlt : t.1 * t.1 + t.2 * t.2 < 1) :
    (∀ m n : ℤ, dbarEig t m n ≠ (0, 0)) ∧
    (∀ f₁ f₂, dbarOp t f₁ = dbarOp t f₂ → f₁ = f₂) ∧
    (∀ g, ∃ f, dbarOp t f = g) ∧
    (∀ f, dbarOp t f = (fun _ => (0, 0)) → f = (fun _ => (0, 0))) := by
  have heig : ∀ m n : ℤ, dbarEig t m n ≠ (0, 0) := fun m n h0 =>
    int_cast_sq_ne_between m n t hpos hlt (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  have hinj : ∀ f₁ f₂, dbarOp t f₁ = dbarOp t f₂ → f₁ = f₂ := fun f₁ f₂ h => by
    funext mn
    exact qiMul_left_cancel (heig mn.1 mn.2) (congrFun h mn)
  refine ⟨heig, hinj, ?_, ?_⟩
  · intro g
    refine ⟨fun mn => qiMul (qiInv (dbarEig t mn.1 mn.2)) (g mn), ?_⟩
    funext mn
    simp only [dbarOp, ← qiMul_assoc, qiMul_inv_cancel (heig mn.1 mn.2), qiOne_mul]
  · intro f hf
    apply hinj f (fun _ => (0, 0))
    rw [hf]
    funext mn
    simp only [dbarOp, qiMul_zero]

/-! ## Part 2b: Central fiber (`t = 0`): 1-dimensional `ker(∂̄_0)` and `coker(∂̄_0)` -/

private theorem part2b :
    dbarEig (0, 0) 0 0 = (0, 0) ∧
    (∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → dbarEig (0, 0) m n ≠ (0, 0)) ∧
    (∀ f, dbarOp (0, 0) f = (fun _ => (0, 0)) ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → f (m, n) = (0, 0)) ∧
    (∀ g, (∃ f, dbarOp (0, 0) f = g) ↔ g (0, 0) = (0, 0)) ∧
    (∃ f₀ : ℤ × ℤ → ℚ × ℚ, f₀ ≠ (fun _ => (0, 0)) ∧ dbarOp (0, 0) f₀ = (fun _ => (0, 0))) := by
  have h00 : dbarEig (0, 0) 0 0 = (0, 0) := by simp [dbarEig]
  have hne : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → dbarEig (0, 0) m n ≠ (0, 0) := by
    intro m n hmn h0
    have h1 : (m : ℚ) = 0 := by simpa [dbarEig] using congrArg Prod.fst h0
    have h2 : -(n : ℚ) = 0 := by simpa [dbarEig] using congrArg Prod.snd h0
    have hm0 : m = 0 := Rat.intCast_inj.mp (by simpa using h1)
    have hn0 : n = 0 := by
      have : (n : ℚ) = 0 := by
        have := congrArg Neg.neg h2
        simpa [Rat.neg_neg] using this
      exact Rat.intCast_inj.mp (by simpa using this)
    rcases hmn with hm | hn
    · exact hm hm0
    · exact hn hn0
  have hker : ∀ f, dbarOp (0, 0) f = (fun _ => (0, 0)) ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → f (m, n) = (0, 0) := by
    intro f
    constructor
    · intro hf m n hmn
      have h1 : qiMul (dbarEig (0, 0) m n) (f (m, n)) = (0, 0) := congrFun hf (m, n)
      exact qiMul_left_cancel (hne m n hmn) (h1.trans (qiMul_zero _).symm)
    · intro hrest
      funext ⟨m, n⟩
      by_cases hm : m = 0
      · by_cases hn : n = 0
        · subst hm; subst hn; simp [dbarOp, h00, qiZero_mul]
        · simp [dbarOp, hrest m n (Or.inr hn), qiMul_zero]
      · simp [dbarOp, hrest m n (Or.inl hm), qiMul_zero]
  have him : ∀ g, (∃ f, dbarOp (0, 0) f = g) ↔ g (0, 0) = (0, 0) := by
    intro g
    constructor
    · rintro ⟨f, rfl⟩
      simp [dbarOp, h00, qiZero_mul]
    · intro hg0
      refine ⟨fun mn => if mn = (0, 0) then (0, 0) else qiMul (qiInv (dbarEig (0, 0) mn.1 mn.2)) (g mn), ?_⟩
      funext ⟨m, n⟩
      by_cases hmn : (m, n) = (0, 0)
      · rw [hmn, hg0]; simp [dbarOp, h00, qiZero_mul]
      · have hor : m ≠ 0 ∨ n ≠ 0 := by
          by_cases hm : m = 0
          · right; intro hn; exact hmn (Prod.ext hm hn)
          · left; exact hm
        simp only [dbarOp, if_neg hmn, ← qiMul_assoc, qiMul_inv_cancel (hne m n hor), qiOne_mul]
  have hex : ∃ f₀ : ℤ × ℤ → ℚ × ℚ, f₀ ≠ (fun _ => (0, 0)) ∧ dbarOp (0, 0) f₀ = (fun _ => (0, 0)) := by
    refine ⟨fun mn => if mn = (0, 0) then (1, 0) else (0, 0), ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 (0, 0)
      simp only [ite_true] at h1
      have : (1 : ℚ) = 0 := congrArg Prod.fst h1
      exact absurd this (by decide)
    · rw [hker]
      intro m n hmn
      have hne0 : (m, n) ≠ (0, 0) := by
        intro heq
        rcases hmn with hm | hn
        · exact hm (congrArg Prod.fst heq)
        · exact hn (congrArg Prod.snd heq)
      simp [hne0]
  exact ⟨h00, hne, hker, him, hex⟩

/-! ## Part 3 & Part 4: Nontrivial `∇^0` on `E_0 ≅ 𝒪_C` and Counterexample Synthesis -/

private theorem part3 : delEig0 0 0 = (0, 1) ∧ delEig0 0 0 ≠ (0, 0) := by
  refine ⟨by simp [delEig0], ?_⟩
  intro h0
  have h1 : (1 : ℚ) = 0 := by simpa [delEig0] using congrArg Prod.snd h0
  exact absurd h1 (by decide)

private theorem part4 (lam2 : ℚ × ℚ) :
    (∀ ab, locD1 (-1, 0) lam2 ab = (0, 0) → ∃ x, locD0 (-1, 0) lam2 x = ab) ∧
    ∃ g₀ : ℤ × ℤ → ℚ × ℚ, ∀ f, dbarOp (0, 0) f ≠ g₀ := by
  have hne1 : ((-1 : ℚ), (0 : ℚ)) ≠ (1, 0) := by
    intro h
    have h1 : (-1 : ℚ) = 1 := congrArg Prod.fst h
    exact absurd h1 (by decide)
  refine ⟨fun ab hab => ((part1 (-1, 0) lam2 hne1).2.2.1 ab).mp hab,
    fun mn => if mn = (0, 0) then (1, 0) else (0, 0), ?_⟩
  intro f hf
  have hg0 : (fun mn => if mn = (0, 0) then ((1 : ℚ), (0 : ℚ)) else (0, 0)) (0, 0) = (0, 0) :=
    (part2b.2.2.2.1 _).mp ⟨f, hf⟩
  simp only [ite_true] at hg0
  exact absurd (congrArg Prod.fst hg0) (by decide)

end OMA.S_mo_270103_Proof

theorem OMA.solution : type_of% @OMA.S_mo_270103.main :=
  ⟨OMA.S_mo_270103_Proof.part1,
   OMA.S_mo_270103_Proof.part2a,
   OMA.S_mo_270103_Proof.part2b,
   OMA.S_mo_270103_Proof.part3,
   OMA.S_mo_270103_Proof.part4⟩
