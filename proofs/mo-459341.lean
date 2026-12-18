import OMAStatements.S_mo_459341

/-!
# Proof of MathOverflow 459341: Local systems on P^1 and on the formal punctured disc

We prove `OMA.S_mo_459341.main` from first principles:
1. Field arithmetic, 2x2 matrix associativity, and trace invariance under `GL_2`-conjugation.
2. Determinant, nontrivial unipotency, and irreducibility of `hypergeomLS K lam` for `lam != 0`.
3. Local monodromy isomorphism at `0` and `1` across all `lam, mu != 0` via diagonal conjugation.
4. Global isomorphism classification `GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) <-> lam = mu`
   via trace of `M0 * M1`.
5. Characteristic polynomial of `Minf` at `katzParam K chi` and Katz parameter equivalence
   `chi1 = chi2 or chi1 = chi2^(-1)`.
6. Abelian group structure of `K_1 / K_2` inside `GL_2(K[t]/(t^2))` via `congK1Embed`.
7. Laumon local-Fourier non-injectivity and the unconditional `F7` witness (`chi1 = 2, chi2 = 3`).
-/

namespace OMA.S_mo_459341

/-! ## Section 1: Field Arithmetic Helpers -/

private theorem f_add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_neg_add (K : FieldData) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem f_mul_one (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_right_distrib (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_add_left_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (fun t => K.add (K.neg a) t) h
  rw [← K.add_assoc, ← K.add_assoc, f_neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_add_right_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact f_add_left_cancel K h

private theorem f_mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  apply f_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, f_add_zero]

private theorem f_zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_neg_unique (K : FieldData) {a b : K.Carrier} (h : K.add a b = K.zero) :
    b = K.neg a := by
  apply f_add_left_cancel K (a := a)
  rw [h, K.add_neg]

private theorem f_neg_zero (K : FieldData) : K.neg K.zero = K.zero :=
  (f_neg_unique K (K.zero_add K.zero)).symm

private theorem f_neg_neg (K : FieldData) (a : K.Carrier) : K.neg (K.neg a) = a :=
  (f_neg_unique K (f_neg_add K a)).symm

private theorem f_mul_neg (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_neg_unique K
  rw [← K.left_distrib, K.add_neg, f_mul_zero]

private theorem f_neg_mul (K : FieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_neg_add_distrib (K : FieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply f_neg_unique K
  rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc, K.add_neg, f_add_zero,
      K.add_neg]

private theorem f_inv_mul_cancel (K : FieldData) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem f_inv_ne_zero (K : FieldData) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h0
  have h1 := K.mul_inv_cancel a ha
  rw [h0, f_mul_zero] at h1
  exact K.zero_ne_one h1

private theorem f_inv_inv (K : FieldData) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.inv (K.inv a) = a := by
  have hinv := f_inv_ne_zero K ha
  have h1 : K.mul (K.inv a) (K.inv (K.inv a)) = K.mul (K.inv a) a := by
    rw [K.mul_inv_cancel _ hinv, f_inv_mul_cancel K ha]
  have h2 := congrArg (fun t => K.mul a t) h1
  rw [← K.mul_assoc, ← K.mul_assoc, K.mul_inv_cancel a ha, K.one_mul, K.one_mul] at h2
  exact h2

private theorem f_sub_eq_zero_iff (K : FieldData) (a b : K.Carrier) :
    K.sub a b = K.zero ↔ a = b := by
  constructor
  · intro h
    dsimp only [FieldData.sub] at h
    have h1 := congrArg (fun t => K.add t b) h
    rw [K.add_assoc, f_neg_add, f_add_zero, K.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact K.add_neg a

private theorem f_mul_eq_zero (K : FieldData) {a b : K.Carrier} (h : K.mul a b = K.zero) :
    a = K.zero ∨ b = K.zero := by
  cases Classical.em (a = K.zero) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h1 := congrArg (fun t => K.mul (K.inv a) t) h
    rw [← K.mul_assoc, f_inv_mul_cancel K ha, K.one_mul, f_mul_zero] at h1
    exact h1

private theorem f_add4_swap (K : FieldData) (x y z w : K.Carrier) :
    K.add (K.add x y) (K.add z w) = K.add (K.add x z) (K.add y w) := by
  rw [K.add_assoc, ← K.add_assoc y z w, K.add_comm y z, K.add_assoc z y w, ← K.add_assoc]

/-! ## Section 2: 2x2 Matrix Identities and Trace Conjugacy Invariance -/

private theorem mat2_id_mul (K : FieldData) (M : Mat2 K) :
    Mat2.mul (Mat2.id K) M = M := by
  cases M with
  | mk a b c d =>
    dsimp only [Mat2.mul, Mat2.id]
    congr 1
    · rw [K.one_mul, f_zero_mul, f_add_zero]
    · rw [K.one_mul, f_zero_mul, f_add_zero]
    · rw [f_zero_mul, K.one_mul, K.zero_add]
    · rw [f_zero_mul, K.one_mul, K.zero_add]

private theorem mat2_mul_id (K : FieldData) (M : Mat2 K) :
    Mat2.mul M (Mat2.id K) = M := by
  cases M with
  | mk a b c d =>
    dsimp only [Mat2.mul, Mat2.id]
    congr 1
    · rw [f_mul_one, f_mul_zero, f_add_zero]
    · rw [f_mul_zero, f_mul_one, K.zero_add]
    · rw [f_mul_one, f_mul_zero, f_add_zero]
    · rw [f_mul_zero, f_mul_one, K.zero_add]

private theorem mat2_mul_assoc (K : FieldData) (A B C : Mat2 K) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  dsimp only [Mat2.mul]
  congr 1 <;>
  · rw [f_right_distrib, f_right_distrib, K.left_distrib, K.left_distrib,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc]
    exact f_add4_swap K _ _ _ _

private theorem mat2_tr_mul_comm (K : FieldData) (A B : Mat2 K) :
    (Mat2.mul A B).tr = (Mat2.mul B A).tr := by
  dsimp only [Mat2.tr, Mat2.mul]
  rw [f_add4_swap K, K.mul_comm A.a B.a, K.mul_comm A.b B.c, K.mul_comm A.c B.b, K.mul_comm A.d B.d,
      f_add4_swap K]

private theorem mat2_tr_conj (K : FieldData) (P : GL2 K) (A : Mat2 K) :
    (Mat2.mul (Mat2.mul P.mat A) P.inv).tr = A.tr := by
  rw [mat2_tr_mul_comm, ← mat2_mul_assoc, P.inv_mul, mat2_id_mul]

private def gl2Id (K : FieldData) : GL2 K where
  mat := Mat2.id K
  inv := Mat2.id K
  mul_inv := mat2_id_mul K (Mat2.id K)
  inv_mul := mat2_id_mul K (Mat2.id K)

/-! ## Section 3: Properties of the Katz Hypergeometric Local System Family -/

private theorem hypergeomLS_props (K : FieldData) (lam : K.Carrier) (hlam : lam ≠ K.zero) :
    IsSL2 (hypergeomLS K lam).M0.mat ∧
    IsSL2 (hypergeomLS K lam).M1.mat ∧
    IsSL2 (hypergeomLS K lam).Minf.mat ∧
    IsUnipotent2 K (hypergeomLS K lam).M0.mat ∧
    IsUnipotent2 K (hypergeomLS K lam).M1.mat ∧
    IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSL2 M0
    dsimp only [IsSL2, hypergeomLS, Mat2.det, FieldData.sub]
    rw [K.one_mul, f_mul_zero, f_neg_zero, f_add_zero]
  · -- IsSL2 M1
    dsimp only [IsSL2, hypergeomLS, Mat2.det, FieldData.sub]
    rw [K.one_mul, f_zero_mul, f_neg_zero, f_add_zero]
  · -- IsSL2 Minf
    dsimp only [IsSL2, hypergeomLS, Mat2.det, FieldData.sub]
    rw [K.one_mul, f_neg_mul, K.one_mul, f_neg_neg, K.add_assoc, K.add_neg, f_add_zero]
  · -- IsUnipotent2 M0
    constructor
    · intro heq
      have hb : K.one = K.zero := congrArg Mat2.b heq
      exact K.zero_ne_one hb.symm
    · dsimp only [hypergeomLS, Mat2.mul, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.zero]
      have h1 : K.add K.one (K.neg K.one) = K.zero := K.add_neg K.one
      have h0 : K.add K.zero (K.neg K.zero) = K.zero := by rw [K.zero_add, f_neg_zero]
      have h10 : K.add K.one (K.neg K.zero) = K.one := by rw [f_neg_zero, f_add_zero]
      rw [h1, h0, h10]
      congr 1
      · rw [f_zero_mul, f_mul_zero, K.zero_add]
      · rw [f_zero_mul, f_mul_zero, K.zero_add]
      · rw [f_zero_mul, K.zero_add]
      · rw [f_zero_mul, f_mul_zero, K.zero_add]
  · -- IsUnipotent2 M1
    constructor
    · intro heq
      have hc : lam = K.zero := congrArg Mat2.c heq
      exact hlam hc
    · dsimp only [hypergeomLS, Mat2.mul, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.zero]
      have h1 : K.add K.one (K.neg K.one) = K.zero := K.add_neg K.one
      have h0 : K.add K.zero (K.neg K.zero) = K.zero := by rw [K.zero_add, f_neg_zero]
      have hl : K.add lam (K.neg K.zero) = lam := by rw [f_neg_zero, f_add_zero]
      rw [h1, h0, hl]
      congr 1
      · rw [f_zero_mul, f_zero_mul, K.zero_add]
      · rw [f_zero_mul, K.zero_add]
      · rw [f_mul_zero, f_zero_mul, K.zero_add]
      · rw [f_mul_zero, f_zero_mul, K.zero_add]
  · -- IsIrreduciblePair M0 M1
    rintro ⟨x, y, α, β, hxy, h0a, h0b, _, h1b⟩
    dsimp only [hypergeomLS] at h0a h0b h1b
    rw [K.one_mul, K.one_mul] at h0a
    rw [f_zero_mul, K.one_mul, K.zero_add] at h0b
    rw [K.one_mul] at h1b
    have hy0 : y = K.zero := by
      cases hxy with
      | inr hy =>
        have hα : α = K.one := by
          have h1 := congrArg (fun t => K.mul t (K.inv y)) h0b
          rw [K.mul_assoc, K.mul_inv_cancel y hy, f_mul_one] at h1
          exact h1.symm
        rw [hα, K.one_mul] at h0a
        have h2 : K.add x y = K.add x K.zero := by rw [h0a, f_add_zero]
        exact f_add_left_cancel K h2
      | inl _ =>
        cases Classical.em (y = K.zero) with
        | inl hyz => exact hyz
        | inr hy =>
          have hα : α = K.one := by
            have h1 := congrArg (fun t => K.mul t (K.inv y)) h0b
            rw [K.mul_assoc, K.mul_inv_cancel y hy, f_mul_one] at h1
            exact h1.symm
          rw [hα, K.one_mul] at h0a
          have h2 : K.add x y = K.add x K.zero := by rw [h0a, f_add_zero]
          exact f_add_left_cancel K h2
    have hx : x ≠ K.zero := by
      cases hxy with
      | inl hx => exact hx
      | inr hy => exact False.elim (hy hy0)
    rw [hy0, f_add_zero, f_mul_zero] at h1b
    have h1 := congrArg (fun t => K.mul (K.inv lam) (K.mul t (K.inv x))) h1b
    rw [K.mul_assoc, K.mul_inv_cancel x hx, f_mul_one, f_inv_mul_cancel K hlam,
        f_zero_mul, f_mul_zero] at h1
    exact K.zero_ne_one h1.symm

private theorem hypergeomLS_same_local (K : FieldData) (lam mu : K.Carrier)
    (hlam : lam ≠ K.zero) (hmu : mu ≠ K.zero) :
    SameLocalMonodromyAt01 (hypergeomLS K lam) (hypergeomLS K mu) := by
  constructor
  · refine ⟨gl2Id K, ?_⟩
    dsimp only [gl2Id]
    rw [mat2_id_mul, mat2_mul_id]
    rfl
  · let P : GL2 K :=
      { mat := ⟨lam, K.zero, K.zero, mu⟩
        inv := ⟨K.inv lam, K.zero, K.zero, K.inv mu⟩
        mul_inv := by
          dsimp only [Mat2.mul, Mat2.id]
          congr 1
          · rw [K.mul_inv_cancel lam hlam, f_zero_mul, f_add_zero]
          · rw [f_mul_zero, f_zero_mul, K.zero_add]
          · rw [f_zero_mul, f_mul_zero, K.zero_add]
          · rw [f_zero_mul, K.mul_inv_cancel mu hmu, K.zero_add]
        inv_mul := by
          dsimp only [Mat2.mul, Mat2.id]
          congr 1
          · rw [f_inv_mul_cancel K hlam, f_zero_mul, f_add_zero]
          · rw [f_mul_zero, f_zero_mul, K.zero_add]
          · rw [f_zero_mul, f_mul_zero, K.zero_add]
          · rw [f_zero_mul, f_inv_mul_cancel K hmu, K.zero_add] }
    refine ⟨P, ?_⟩
    dsimp only [P, hypergeomLS, Mat2.mul]
    congr 1
    · rw [f_mul_one, f_zero_mul, f_add_zero, K.mul_inv_cancel lam hlam,
          f_mul_zero, f_add_zero]
    · rw [f_mul_zero, f_zero_mul, K.zero_add, f_mul_zero, K.zero_add, f_zero_mul]
    · rw [f_zero_mul, K.zero_add, f_mul_one, f_zero_mul, K.zero_add, f_mul_zero, f_add_zero,
          K.mul_assoc, K.mul_inv_cancel lam hlam, f_mul_one]
    · rw [f_zero_mul, K.zero_add, f_mul_one, f_mul_zero, K.zero_add,
          f_zero_mul, K.zero_add, K.mul_inv_cancel mu hmu]

private theorem hypergeomLS_globalIso_iff (K : FieldData) (lam mu : K.Carrier) :
    GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu := by
  constructor
  · rintro ⟨P, h0, h1⟩
    have hprod :
        Mat2.mul (Mat2.mul P.mat (Mat2.mul (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat)) P.inv =
        Mat2.mul (hypergeomLS K mu).M0.mat (hypergeomLS K mu).M1.mat := by
      rw [← h0, ← h1]
      calc Mat2.mul (Mat2.mul P.mat (Mat2.mul (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat)) P.inv
          = Mat2.mul (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) (hypergeomLS K lam).M1.mat) P.inv := by
              rw [← mat2_mul_assoc K P.mat (hypergeomLS K lam).M0.mat]
        _ = Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) (Mat2.id K))
              (hypergeomLS K lam).M1.mat) P.inv := by
              rw [mat2_mul_id]
        _ = Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) (Mat2.mul P.inv P.mat))
              (hypergeomLS K lam).M1.mat) P.inv := by
              rw [P.inv_mul]
        _ = Mat2.mul (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) P.inv)
              (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M1.mat) P.inv) := by
              rw [← mat2_mul_assoc K (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) P.inv P.mat,
                  mat2_mul_assoc K (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) P.inv) P.mat,
                  mat2_mul_assoc K (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) P.inv)]
    have htr :
        (Mat2.mul (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat).tr =
        (Mat2.mul (hypergeomLS K mu).M0.mat (hypergeomLS K mu).M1.mat).tr := by
      rw [← hprod, mat2_tr_conj]
    dsimp only [hypergeomLS, Mat2.tr, Mat2.mul] at htr
    rw [K.one_mul, K.one_mul, f_zero_mul, K.one_mul, K.zero_add] at htr
    exact f_add_left_cancel K (f_add_right_cancel K htr)
  · intro h
    subst h
    refine ⟨gl2Id K, ?_, ?_⟩
    · dsimp only [gl2Id]; rw [mat2_id_mul, mat2_mul_id]
    · dsimp only [gl2Id]; rw [mat2_id_mul, mat2_mul_id]

private theorem hypergeomLS_charPoly (K : FieldData) (χ t : K.Carrier) (hχ : χ ≠ K.zero) :
    CharPolyEval K (hypergeomLS K (katzParam K χ)).Minf.mat t =
    K.mul (K.sub t χ) (K.sub t (K.inv χ)) := by
  have htr : (hypergeomLS K (katzParam K χ)).Minf.mat.tr = K.add χ (K.inv χ) := by
    dsimp only [hypergeomLS, katzParam, Mat2.tr, FieldData.sub]
    rw [← K.add_assoc, K.add_comm (K.add K.one K.one), K.add_assoc, f_neg_add, f_add_zero]
  have hdet : (hypergeomLS K (katzParam K χ)).Minf.mat.det = K.one := by
    dsimp only [hypergeomLS, Mat2.det, FieldData.sub]
    rw [K.one_mul, f_neg_mul, K.one_mul, f_neg_neg, K.add_assoc, K.add_neg, f_add_zero]
  dsimp only [CharPolyEval]
  rw [htr, hdet]
  dsimp only [FieldData.sub]
  calc K.add (K.add (K.mul t t) (K.neg (K.mul (K.add χ (K.inv χ)) t))) K.one
      = K.add (K.add (K.mul t t) (K.add (K.neg (K.mul t χ)) (K.neg (K.mul t (K.inv χ))))) K.one := by
          rw [f_right_distrib, f_neg_add_distrib, K.mul_comm χ t, K.mul_comm (K.inv χ) t]
    _ = K.add (K.add (K.mul t t) (K.neg (K.mul t χ))) (K.add (K.neg (K.mul t (K.inv χ))) K.one) := by
          rw [K.add_assoc, K.add_assoc, K.add_assoc]
    _ = K.add (K.add (K.mul t t) (K.neg (K.mul χ t)))
              (K.add (K.neg (K.mul t (K.inv χ))) (K.mul χ (K.inv χ))) := by
          rw [K.mul_comm t χ, K.mul_inv_cancel χ hχ]
    _ = K.mul (K.add t (K.neg χ)) (K.add t (K.neg (K.inv χ))) := by
          rw [K.left_distrib, f_right_distrib, f_right_distrib,
              f_neg_mul, f_mul_neg, f_neg_mul, f_mul_neg, f_neg_neg]

private theorem hypergeomLS_katz_globalIso_iff (K : FieldData) (χ₁ χ₂ : K.Carrier)
    (hχ₁ : χ₁ ≠ K.zero) (hχ₂ : χ₂ ≠ K.zero) :
    GlobalIso (hypergeomLS K (katzParam K χ₁)) (hypergeomLS K (katzParam K χ₂)) ↔
      χ₁ = χ₂ ∨ χ₁ = K.inv χ₂ := by
  rw [hypergeomLS_globalIso_iff]
  constructor
  · intro h
    dsimp only [katzParam, FieldData.sub] at h
    have hsum : K.add χ₁ (K.inv χ₁) = K.add χ₂ (K.inv χ₂) := f_add_right_cancel K h
    have hmul := congrArg (fun u => K.mul χ₁ u) hsum
    rw [K.left_distrib, K.mul_inv_cancel χ₁ hχ₁, K.left_distrib] at hmul
    have hprod0 : K.mul (K.sub χ₁ χ₂) (K.sub χ₁ (K.inv χ₂)) = K.zero := by
      dsimp only [FieldData.sub]
      calc K.mul (K.add χ₁ (K.neg χ₂)) (K.add χ₁ (K.neg (K.inv χ₂)))
          = K.add (K.add (K.mul χ₁ χ₁) (K.neg (K.mul χ₁ χ₂)))
                  (K.add (K.neg (K.mul χ₁ (K.inv χ₂))) K.one) := by
              rw [K.left_distrib, f_right_distrib, f_right_distrib,
                  f_neg_mul, f_mul_neg, f_neg_mul, f_mul_neg, f_neg_neg,
                  K.mul_comm χ₂ χ₁, K.mul_inv_cancel χ₂ hχ₂]
        _ = K.add (K.add (K.mul χ₁ χ₁) K.one)
                  (K.add (K.neg (K.mul χ₁ χ₂)) (K.neg (K.mul χ₁ (K.inv χ₂)))) := by
              rw [K.add_comm (K.neg (K.mul χ₁ (K.inv χ₂))) K.one, f_add4_swap K]
        _ = K.add (K.add (K.mul χ₁ χ₂) (K.mul χ₁ (K.inv χ₂)))
                  (K.neg (K.add (K.mul χ₁ χ₂) (K.mul χ₁ (K.inv χ₂)))) := by
              rw [hmul, ← f_neg_add_distrib]
        _ = K.zero := K.add_neg _
    cases f_mul_eq_zero K hprod0 with
    | inl h1 => exact Or.inl ((f_sub_eq_zero_iff K χ₁ χ₂).mp h1)
    | inr h2 => exact Or.inr ((f_sub_eq_zero_iff K χ₁ (K.inv χ₂)).mp h2)
  · rintro (rfl | rfl)
    · rfl
    · dsimp only [katzParam]
      rw [f_inv_inv K hχ₂, K.add_comm (K.inv χ₂) χ₂]

/-! ## Section 4: Congruence Quotient `K_1 / K_2` and Laumon Non-Injectivity -/

private theorem congK1Embed_hom (K : FieldData) (X Y : Mat2 K) :
    DualMat2.mul (congK1Embed K X) (congK1Embed K Y) = congK1Embed K (Mat2.add X Y) ∧
    DualMat2.mul (congK1Embed K X) (congK1Embed K (Mat2.neg X)) = DualMat2.id K := by
  have hmul : DualMat2.mul (congK1Embed K X) (congK1Embed K Y) = congK1Embed K (Mat2.add X Y) := by
    dsimp only [DualMat2.mul, congK1Embed]
    rw [mat2_id_mul, mat2_id_mul, mat2_mul_id]
    dsimp only [Mat2.add]
    congr 1
    congr 1
    · rw [K.add_comm]
    · rw [K.add_comm]
    · rw [K.add_comm]
    · rw [K.add_comm]
  refine ⟨hmul, ?_⟩
  dsimp only [DualMat2.mul, congK1Embed, DualMat2.id]
  rw [mat2_id_mul, mat2_id_mul, mat2_mul_id]
  dsimp only [Mat2.add, Mat2.neg, Mat2.zero]
  congr 1
  congr 1
  · rw [f_neg_add]
  · rw [f_neg_add]
  · rw [f_neg_add]
  · rw [f_neg_add]

private theorem laumon_fourier_non_injective (K : FieldData)
    (hK : ∃ lam mu : K.Carrier, lam ≠ K.zero ∧ mu ≠ K.zero ∧ lam ≠ mu)
    (GlobalP10Inf FormalDiscLS : Type)
    (fourier : TameLocalSystem K → GlobalP10Inf)
    (res : GlobalP10Inf → FormalDiscLS)
    (hfourier : ∀ E1 E2 : TameLocalSystem K, fourier E1 = fourier E2 → GlobalIso E1 E2)
    (hres : ∀ E1 E2 : TameLocalSystem K,
      SameLocalMonodromyAt01 E1 E2 → res (fourier E1) = res (fourier E2)) :
    ∃ X1 X2 : GlobalP10Inf, X1 ≠ X2 ∧ res X1 = res X2 := by
  rcases hK with ⟨lam, mu, hlam, hmu, hne⟩
  refine ⟨fourier (hypergeomLS K lam), fourier (hypergeomLS K mu), ?_, ?_⟩
  · intro heq
    exact hne ((hypergeomLS_globalIso_iff K lam mu).mp (hfourier _ _ heq))
  · exact hres _ _ (hypergeomLS_same_local K lam mu hlam hmu)

private theorem f7_witness :
    IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M0.mat
      (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M1.mat ∧
    IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M0.mat
      (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M1.mat ∧
    SameLocalMonodromyAt01 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
      (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)) ∧
    ¬ GlobalIso (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
      (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)) := by
  have h2 : katzParam F7 ⟨2, by decide⟩ ≠ F7.zero := by
    intro h; cases h
  have h3 : katzParam F7 ⟨3, by decide⟩ ≠ F7.zero := by
    intro h; cases h
  have hne : katzParam F7 ⟨2, by decide⟩ ≠ katzParam F7 ⟨3, by decide⟩ := by
    intro h; cases h
  refine ⟨(hypergeomLS_props F7 _ h2).2.2.2.2.2,
          (hypergeomLS_props F7 _ h3).2.2.2.2.2,
          hypergeomLS_same_local F7 _ _ h2 h3,
          fun hiso => hne ((hypergeomLS_globalIso_iff F7 _ _).mp hiso)⟩

/-! ## Main Theorem -/

private theorem solution :
    (∀ (K : FieldData) (lam : K.Carrier), lam ≠ K.zero →
      IsSL2 (hypergeomLS K lam).M0.mat ∧
      IsSL2 (hypergeomLS K lam).M1.mat ∧
      IsSL2 (hypergeomLS K lam).Minf.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M0.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M1.mat ∧
      IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat) ∧
    (∀ (K : FieldData) (lam mu : K.Carrier), lam ≠ K.zero → mu ≠ K.zero →
      SameLocalMonodromyAt01 (hypergeomLS K lam) (hypergeomLS K mu)) ∧
    (∀ (K : FieldData) (lam mu : K.Carrier),
      GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu) ∧
    (∀ (K : FieldData) (χ t : K.Carrier), χ ≠ K.zero →
      CharPolyEval K (hypergeomLS K (katzParam K χ)).Minf.mat t =
      K.mul (K.sub t χ) (K.sub t (K.inv χ))) ∧
    (∀ (K : FieldData) (χ₁ χ₂ : K.Carrier), χ₁ ≠ K.zero → χ₂ ≠ K.zero →
      (GlobalIso (hypergeomLS K (katzParam K χ₁)) (hypergeomLS K (katzParam K χ₂)) ↔
        χ₁ = χ₂ ∨ χ₁ = K.inv χ₂)) ∧
    (∀ (K : FieldData) (X Y : Mat2 K),
      DualMat2.mul (congK1Embed K X) (congK1Embed K Y) = congK1Embed K (Mat2.add X Y) ∧
      DualMat2.mul (congK1Embed K X) (congK1Embed K (Mat2.neg X)) = DualMat2.id K) ∧
    (∀ (K : FieldData), (∃ lam mu : K.Carrier, lam ≠ K.zero ∧ mu ≠ K.zero ∧ lam ≠ mu) →
      ∀ (GlobalP10Inf FormalDiscLS : Type)
        (fourier : TameLocalSystem K → GlobalP10Inf)
        (res : GlobalP10Inf → FormalDiscLS),
        (∀ E1 E2 : TameLocalSystem K, fourier E1 = fourier E2 → GlobalIso E1 E2) →
        (∀ E1 E2 : TameLocalSystem K,
          SameLocalMonodromyAt01 E1 E2 → res (fourier E1) = res (fourier E2)) →
        ∃ X1 X2 : GlobalP10Inf, X1 ≠ X2 ∧ res X1 = res X2) ∧
    (IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M0.mat
        (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M1.mat ∧
      IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M0.mat
        (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M1.mat ∧
      SameLocalMonodromyAt01 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
        (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)) ∧
      ¬ GlobalIso (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
        (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩))) :=
  ⟨hypergeomLS_props,
   hypergeomLS_same_local,
   hypergeomLS_globalIso_iff,
   hypergeomLS_charPoly,
   hypergeomLS_katz_globalIso_iff,
   congK1Embed_hom,
   laumon_fourier_non_injective,
   f7_witness⟩

end OMA.S_mo_459341

theorem OMA.solution : type_of% @OMA.S_mo_459341.main :=
  OMA.S_mo_459341.solution
