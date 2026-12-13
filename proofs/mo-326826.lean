import OMAStatements.S_mo_326826

namespace OMA.P_mo_326826

open OMA.S_mo_326826

private lemma eq_at_even_deg {α β : ℕ → Type}
    (F₁ F₂ : ∀ i : ℕ, α i → β i)
    (hEven : ∀ (k : ℕ) (x : α (2 * k)), F₁ (2 * k) x = F₂ (2 * k) x)
    {n k : ℕ} (hn : n = 2 * k) (x : α n) :
    F₁ n x = F₂ n x := by
  subst hn
  exact hEven k x

private lemma signTwist_involutive (b : Bool) (deg : ℕ) {n : ℕ} (v : Fin n → ℚ) :
    signTwist b deg (signTwist b deg v) = v := by
  unfold signTwist
  cases h : (b && deg % 2 == 1)
  · rfl
  · funext i
    exact Rat.neg_neg (v i)

private lemma signTwist_even (b : Bool) (k : ℕ) {n : ℕ} (v : Fin n → ℚ) :
    signTwist b (2 * k) v = v := by
  unfold signTwist
  have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  rw [hmod]
  cases b <;> rfl

private lemma torusCup_signTwist (b : Bool) (p q : ℕ)
    (x : Fin (torusDim p) → ℚ) (y : Fin (torusDim q) → ℚ) :
    signTwist b (p + q) (torusCup p q x y) =
      torusCup p q (signTwist b p x) (signTwist b q y) := by
  cases b
  · rfl
  · match p, q with
    | 0, 0 => rfl
    | 0, 1 =>
      funext i
      change -(x ⟨0, by decide⟩ * y i) = x ⟨0, by decide⟩ * -(y i)
      exact (Rat.mul_neg (x ⟨0, by decide⟩) (y i)).symm
    | 0, 2 => rfl
    | 1, 0 =>
      funext i
      change -(x i * y ⟨0, by decide⟩) = -(x i) * y ⟨0, by decide⟩
      exact (Rat.neg_mul (x i) (y ⟨0, by decide⟩)).symm
    | 1, 1 =>
      funext i
      change x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩ =
        -(x ⟨0, by decide⟩) * -(y ⟨1, by decide⟩) - -(x ⟨1, by decide⟩) * -(y ⟨0, by decide⟩)
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    | 2, 0 => rfl
    | 0, q + 3 =>
      funext i
      exact Fin.elim0 i
    | 1, q + 2 =>
      funext i
      have hdim : torusDim (1 + (q + 2)) = 0 := by
        have h : 1 + (q + 2) = q + 3 := by omega
        rw [h]
        rfl
      exact Fin.elim0 (hdim ▸ i)
    | 2, q + 1 =>
      funext i
      have hdim : torusDim (2 + (q + 1)) = 0 := by
        have h : 2 + (q + 1) = q + 3 := by omega
        rw [h]
        rfl
      exact Fin.elim0 (hdim ▸ i)
    | p + 3, q =>
      funext i
      have hdim : torusDim (p + 3 + q) = 0 := by
        have h : p + 3 + q = (p + q) + 3 := by omega
        rw [h]
        rfl
      exact Fin.elim0 (hdim ▸ i)

private lemma uniqueness_main :
    ∀ (Obj : Type) (Hom : Obj → Obj → Type)
      (idM : ∀ M : Obj, Hom M M)
      (prodObj : Obj → Obj → Obj)
      (prodHom : ∀ {M N M' N' : Obj}, Hom M N → Hom M' N' → Hom (prodObj M M') (prodObj N N'))
      (dim : Obj → ℕ → ℕ)
      (H G : ∀ {M N : Obj}, Hom M N → ∀ i : ℕ, (Fin (dim N i) → ℚ) → (Fin (dim M i) → ℚ))
      (kunneth : ∀ (M M' : Obj) (p q : ℕ),
        (Fin (dim M p) → Fin (dim M' q) → ℚ) → (Fin (dim (prodObj M M') (p + q)) → ℚ)),
      (∀ (M : Obj) (i : ℕ) (x : Fin (dim M i) → ℚ), H (idM M) i x = x) →
      (∀ (M : Obj) (i : ℕ) (x : Fin (dim M i) → ℚ), G (idM M) i x = x) →
      (∀ (M M' : Obj) (p q : ℕ) (u v : Fin (dim M p) → Fin (dim M' q) → ℚ),
        kunneth M M' p q u = kunneth M M' p q v → u = v) →
      (∀ {M N M' N' : Obj} (f : Hom M N) (f' : Hom M' N') (p q : ℕ)
        (x : Fin (dim N p) → ℚ) (y : Fin (dim N' q) → ℚ),
        H (prodHom f f') (p + q) (kunneth N N' p q (pureTensor x y)) =
          kunneth M M' p q (pureTensor (H f p x) (H f' q y))) →
      (∀ {M N M' N' : Obj} (f : Hom M N) (f' : Hom M' N') (p q : ℕ)
        (x : Fin (dim N p) → ℚ) (y : Fin (dim N' q) → ℚ),
        G (prodHom f f') (p + q) (kunneth N N' p q (pureTensor x y)) =
          kunneth M M' p q (pureTensor (G f p x) (G f' q y))) →
      (∀ {M N : Obj} (f : Hom M N) (k : ℕ) (x : Fin (dim N (2 * k)) → ℚ),
        G f (2 * k) x = H f (2 * k) x) →
      (∃ (T : Obj) (m : ℕ), 0 < dim T (2 * m + 1)) →
      ∀ {M N : Obj} (f : Hom M N) (i : ℕ) (x : Fin (dim N i) → ℚ),
        G f i x = H f i x := by
  intro Obj Hom idM prodObj prodHom dim H G kunneth
    hHid hGid hKInj hKH hKG hEven hOdd M N f i x
  rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
  · exact eq_at_even_deg (G f) (H f) (hEven f) (k := i / 2) (by omega) x
  · rcases hOdd with ⟨T, m, hpos⟩
    let j₀ : Fin (dim T (2 * m + 1)) := ⟨0, hpos⟩
    let y₀ : Fin (dim T (2 * m + 1)) → ℚ := fun j => if j.val == 0 then 1 else 0
    have hy₀ : y₀ j₀ = 1 := rfl
    have hkeq :
        kunneth M T i (2 * m + 1) (pureTensor (G f i x) (G (idM T) (2 * m + 1) y₀)) =
        kunneth M T i (2 * m + 1) (pureTensor (H f i x) (H (idM T) (2 * m + 1) y₀)) := by
      rw [← hKG f (idM T) i (2 * m + 1) x y₀, ← hKH f (idM T) i (2 * m + 1) x y₀]
      exact eq_at_even_deg (G (prodHom f (idM T))) (H (prodHom f (idM T)))
        (hEven (prodHom f (idM T))) (k := i / 2 + m + 1) (by omega) _
    have hpt :
        pureTensor (G f i x) (G (idM T) (2 * m + 1) y₀) =
        pureTensor (H f i x) (H (idM T) (2 * m + 1) y₀) :=
      hKInj M T i (2 * m + 1) _ _ hkeq
    rw [hGid T (2 * m + 1) y₀, hHid T (2 * m + 1) y₀] at hpt
    funext a
    have ha := congrFun (congrFun hpt a) j₀
    dsimp only [pureTensor] at ha
    rw [hy₀, Rat.mul_one, Rat.mul_one] at ha
    exact ha

end OMA.P_mo_326826

theorem OMA.solution : type_of% @OMA.S_mo_326826.main := by
  refine ⟨OMA.P_mo_326826.uniqueness_main, by decide, ?_, ?_, ?_⟩
  · intro b
    exact ⟨by cases b <;> rfl, OMA.P_mo_326826.torusCup_signTwist b⟩
  · intro Obj Hom idM comp dim H ε hHid hHcomp
    refine ⟨?_, ?_, ?_⟩
    · intro M i x
      dsimp only
      rw [hHid M i (OMA.S_mo_326826.signTwist (ε M) i x)]
      exact OMA.P_mo_326826.signTwist_involutive (ε M) i x
    · intro M N P g f i x
      dsimp only
      rw [hHcomp g f i (OMA.S_mo_326826.signTwist (ε P) i x)]
      rw [OMA.P_mo_326826.signTwist_involutive (ε N) i]
    · intro M N f k x
      dsimp only
      rw [OMA.P_mo_326826.signTwist_even (ε N) k x, OMA.P_mo_326826.signTwist_even (ε M) k]
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    revert h0
    decide
