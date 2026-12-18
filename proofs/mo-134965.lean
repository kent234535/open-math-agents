import OMAStatements.S_mo_134965

open OMA.S_mo_134965

/-!
# Proof of MathOverflow 134965: Link-Homotopy Classes of Two-Component Links in `ℝP³`

All helper definitions and lemmas are `private` and proved constructively without
`Classical.choice` (depending only on `[propext, Quot.sound]`).
-/

private lemma gredElem_ext {g₁ g₂ : GRedElem}
    (ha : g₁.a = g₂.a) (hb : g₁.b = g₂.b) (hp : g₁.parity = g₂.parity) : g₁ = g₂ := by
  cases g₁
  cases g₂
  cases ha
  cases hb
  cases hp
  rfl

private lemma gredMul_assoc (g₁ g₂ g₃ : GRedElem) :
    gredMul (gredMul g₁ g₂) g₃ = gredMul g₁ (gredMul g₂ g₃) := by
  cases g₁ with
  | mk a₁ b₁ p₁ =>
    cases g₂ with
    | mk a₂ b₂ p₂ =>
      cases g₃ with
      | mk a₃ b₃ p₃ =>
        cases p₁ <;> cases p₂ <;> cases p₃ <;>
          simp only [gredMul, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
          apply gredElem_ext <;> dsimp only <;> first | rfl | omega

private lemma gredOne_mul (g : GRedElem) : gredMul gredOne g = g := by
  cases g with
  | mk a b p =>
    simp only [gredMul, gredOne, Bool.false_eq_true, ↓reduceIte]
    apply gredElem_ext <;> dsimp only <;> first | rfl | omega

private lemma gredMul_one (g : GRedElem) : gredMul g gredOne = g := by
  cases g with
  | mk a b p =>
    cases p <;> simp only [gredMul, gredOne, Bool.false_eq_true, ↓reduceIte, Bool.not_false] <;>
      apply gredElem_ext <;> dsimp only <;> first | rfl | omega

private lemma gredInv_mul (g : GRedElem) : gredMul (gredInv g) g = gredOne := by
  cases g with
  | mk a b p =>
    cases p <;> simp only [gredMul, gredInv, gredOne, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true] <;> apply gredElem_ext <;> dsimp only <;> first | rfl | omega

private lemma gredMul_inv (g : GRedElem) : gredMul g (gredInv g) = gredOne := by
  cases g with
  | mk a b p =>
    cases p <;> simp only [gredMul, gredInv, gredOne, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true] <;> apply gredElem_ext <;> dsimp only <;> first | rfl | omega

private lemma gredRP1_sq : gredMul gredRP1 gredRP1 = gredOne := rfl

private lemma gred_milnor_relation (g : GRedElem) :
    gredMul gredMeridian (gredMul (gredMul g gredMeridian) (gredInv g)) =
      gredMul (gredMul (gredMul g gredMeridian) (gredInv g)) gredMeridian := by
  cases g with
  | mk a b p =>
    cases p <;> simp only [gredMul, gredInv, gredMeridian, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true] <;> apply gredElem_ext <;> dsimp only <;> first | rfl | omega

/-! ### Group Power Calculus for the Universal Property of `G_red` -/

private lemma sgrp_mul_left_cancel (H : SimpleGroup) {a b c : H.Carrier}
    (h : H.mul a b = H.mul a c) : b = c := by
  have h1 := congrArg (H.mul (H.inv a)) h
  rw [← H.mul_assoc, ← H.mul_assoc, H.inv_mul, H.one_mul, H.one_mul] at h1
  exact h1

private lemma sgrp_inv_unique (H : SimpleGroup) {a b : H.Carrier}
    (h : H.mul a b = H.one) : b = H.inv a := by
  apply sgrp_mul_left_cancel H (a := a)
  rw [h, H.mul_inv]

private lemma sgrp_inv_mul_rev (H : SimpleGroup) (a b : H.Carrier) :
    H.inv (H.mul a b) = H.mul (H.inv b) (H.inv a) := by
  symm
  apply sgrp_inv_unique H
  rw [H.mul_assoc, ← H.mul_assoc b, H.mul_inv, H.one_mul, H.mul_inv]

private def npow (H : SimpleGroup) (u : H.Carrier) : Nat → H.Carrier
  | 0 => H.one
  | n + 1 => H.mul (npow H u n) u

private lemma npow_succ_comm (H : SimpleGroup) (u : H.Carrier) :
    ∀ n : Nat, H.mul u (npow H u n) = H.mul (npow H u n) u
  | 0 => by simp only [npow, H.mul_one, H.one_mul]
  | n + 1 => by
      simp only [npow]
      rw [← H.mul_assoc, npow_succ_comm H u n, H.mul_assoc]

private def gpow (H : SimpleGroup) (u : H.Carrier) : Int → H.Carrier
  | Int.ofNat n => npow H u n
  | Int.negSucc n => H.inv (npow H u (n + 1))

private lemma gpow_add_one (H : SimpleGroup) (u : H.Carrier) (m : Int) :
    gpow H u (m + 1) = H.mul (gpow H u m) u := by
  cases m with
  | ofNat n =>
      change npow H u (n + 1) = H.mul (npow H u n) u
      rfl
  | negSucc n =>
      cases n with
      | zero =>
          change H.one = H.mul (H.inv (H.mul H.one u)) u
          rw [H.one_mul, H.inv_mul]
      | succ k =>
          change H.inv (npow H u (k + 1)) = H.mul (H.inv (npow H u (k + 2))) u
          have h1 : npow H u (k + 2) = H.mul u (npow H u (k + 1)) := by
            change H.mul (npow H u (k + 1)) u = H.mul u (npow H u (k + 1))
            exact (npow_succ_comm H u (k + 1)).symm
          rw [h1, sgrp_inv_mul_rev, H.mul_assoc, H.inv_mul, H.mul_one]

private lemma gpow_sub_one (H : SimpleGroup) (u : H.Carrier) (m : Int) :
    gpow H u (m - 1) = H.mul (gpow H u m) (H.inv u) := by
  have h1 : gpow H u (m - 1 + 1) = H.mul (gpow H u (m - 1)) u := gpow_add_one H u (m - 1)
  have h2 : m - 1 + 1 = m := by omega
  rw [h2] at h1
  rw [h1, H.mul_assoc, H.mul_inv, H.mul_one]

private lemma gpow_add (H : SimpleGroup) (u : H.Carrier) (m n : Int) :
    gpow H u (m + n) = H.mul (gpow H u m) (gpow H u n) := by
  cases n with
  | ofNat k =>
      induction k with
      | zero =>
          change gpow H u (m + 0) = H.mul (gpow H u m) H.one
          rw [Int.add_zero, H.mul_one]
      | succ k ih =>
          have hstep : m + Int.ofNat (k + 1) = (m + Int.ofNat k) + 1 := by
            simp only [Int.ofNat_eq_natCast]
            omega
          rw [hstep, gpow_add_one, ih, H.mul_assoc]
          rfl
  | negSucc k =>
      induction k with
      | zero =>
          have hstep : m + Int.negSucc 0 = m - 1 := by omega
          rw [hstep, gpow_sub_one]
          change H.mul (gpow H u m) (H.inv u) = H.mul (gpow H u m) (H.inv (H.mul H.one u))
          rw [H.one_mul]
      | succ k ih =>
          have hstep : m + Int.negSucc (k + 1) = (m + Int.negSucc k) - 1 := by omega
          rw [hstep, gpow_sub_one, ih, H.mul_assoc]
          congr 1
          change H.mul (H.inv (npow H u (k + 1))) (H.inv u) = H.inv (npow H u (k + 2))
          have hnp : npow H u (k + 2) = H.mul u (npow H u (k + 1)) := by
            change H.mul (npow H u (k + 1)) u = H.mul u (npow H u (k + 1))
            exact (npow_succ_comm H u (k + 1)).symm
          rw [hnp, sgrp_inv_mul_rev]

private lemma sgrp_comm_inv_left (H : SimpleGroup) {u v : H.Carrier}
    (h : H.mul u v = H.mul v u) : H.mul (H.inv u) v = H.mul v (H.inv u) := by
  apply sgrp_mul_left_cancel H (a := u)
  rw [← H.mul_assoc, H.mul_inv, H.one_mul, ← H.mul_assoc, h, H.mul_assoc, H.mul_inv, H.mul_one]

private lemma sgrp_comm_inv_right (H : SimpleGroup) {u v : H.Carrier}
    (h : H.mul u v = H.mul v u) : H.mul u (H.inv v) = H.mul (H.inv v) u :=
  (sgrp_comm_inv_left H h.symm).symm

private lemma npow_comm_right (H : SimpleGroup) {u v : H.Carrier}
    (h : H.mul u v = H.mul v u) : ∀ n : Nat, H.mul u (npow H v n) = H.mul (npow H v n) u
  | 0 => by simp only [npow, H.mul_one, H.one_mul]
  | n + 1 => by
      simp only [npow]
      rw [← H.mul_assoc, npow_comm_right H h n, H.mul_assoc, h, ← H.mul_assoc]

private lemma gpow_comm_right (H : SimpleGroup) {u v : H.Carrier}
    (h : H.mul u v = H.mul v u) (n : Int) :
    H.mul u (gpow H v n) = H.mul (gpow H v n) u := by
  cases n with
  | ofNat k => exact npow_comm_right H h k
  | negSucc k => exact sgrp_comm_inv_right H (npow_comm_right H h (k + 1))

private lemma gpow_comm (H : SimpleGroup) {u v : H.Carrier}
    (h : H.mul u v = H.mul v u) (m n : Int) :
    H.mul (gpow H u m) (gpow H v n) = H.mul (gpow H v n) (gpow H u m) :=
  (gpow_comm_right H (gpow_comm_right H h n).symm m).symm

private lemma npow_conj_invol (H : SimpleGroup) {t u : H.Carrier}
    (ht : H.mul t t = H.one) :
    ∀ n : Nat, H.mul t (npow H u n) = H.mul (npow H (H.mul (H.mul t u) t) n) t
  | 0 => by simp only [npow, H.mul_one, H.one_mul]
  | n + 1 => by
      simp only [npow]
      rw [← H.mul_assoc, npow_conj_invol H ht n, H.mul_assoc, H.mul_assoc (npow H _ n),
        H.mul_assoc (H.mul t u) t t, ht, H.mul_one]

private lemma gpow_conj_invol (H : SimpleGroup) {t u : H.Carrier}
    (ht : H.mul t t = H.one) (n : Int) :
    H.mul t (gpow H u n) = H.mul (gpow H (H.mul (H.mul t u) t) n) t := by
  cases n with
  | ofNat k => exact npow_conj_invol H (u := u) ht k
  | negSucc k =>
      have h1 := npow_conj_invol H (u := u) ht (k + 1)
      have h2 : H.inv (npow H (H.mul (H.mul t u) t) (k + 1)) =
          H.mul (H.mul t (H.inv (npow H u (k + 1)))) t := by
        symm
        apply sgrp_inv_unique H
        rw [← H.mul_assoc, ← H.mul_assoc, ← h1, H.mul_assoc t, H.mul_inv, H.mul_one, ht]
      change H.mul t (H.inv (npow H u (k + 1))) =
        H.mul (H.inv (npow H (H.mul (H.mul t u) t) (k + 1))) t
      rw [h2, H.mul_assoc, ht, H.mul_one]

private lemma gpow_ab_mul_ab (H : SimpleGroup) {xH yH : H.Carrier}
    (hcomm : H.mul xH yH = H.mul yH xH) (a₁ b₁ a₂ b₂ : Int) :
    H.mul (gpow H xH (a₁ + a₂)) (gpow H yH (b₁ + b₂)) =
      H.mul (H.mul (gpow H xH a₁) (gpow H yH b₁)) (H.mul (gpow H xH a₂) (gpow H yH b₂)) := by
  rw [gpow_add, gpow_add, H.mul_assoc, ← H.mul_assoc (gpow H xH a₂),
    gpow_comm H hcomm a₂ b₁, H.mul_assoc (gpow H yH b₁), ← H.mul_assoc]

private lemma gpow_ab_mul_ba (H : SimpleGroup) {xH yH : H.Carrier}
    (hcomm : H.mul xH yH = H.mul yH xH) (a₁ b₁ a₂ b₂ : Int) :
    H.mul (gpow H xH (a₁ + b₂)) (gpow H yH (b₁ + a₂)) =
      H.mul (H.mul (gpow H xH a₁) (gpow H yH b₁)) (H.mul (gpow H yH a₂) (gpow H xH b₂)) := by
  rw [← gpow_comm H hcomm b₂ a₂]
  exact gpow_ab_mul_ab H hcomm a₁ b₁ b₂ a₂

private lemma gred_universal (H : SimpleGroup) (xH tH : H.Carrier)
    (ht : H.mul tH tH = H.one)
    (hcomm : H.mul xH (H.mul (H.mul tH xH) tH) = H.mul (H.mul (H.mul tH xH) tH) xH) :
    ∃ φ : GRedHom H,
      φ.toFun gredMeridian = xH ∧ φ.toFun gredRP1 = tH ∧
      ∀ ψ : GRedHom H,
        ψ.toFun gredMeridian = xH → ψ.toFun gredRP1 = tH →
        ∀ g, ψ.toFun g = φ.toFun g := by
  let yH := H.mul (H.mul tH xH) tH
  have hty : H.mul (H.mul tH yH) tH = xH := by
    simp only [yH]
    rw [← H.mul_assoc tH (H.mul tH xH), ← H.mul_assoc tH tH, ht, H.one_mul,
      H.mul_assoc, ht, H.mul_one]
  let f : GRedElem → H.Carrier := fun g =>
    if g.parity then
      H.mul (H.mul (gpow H xH g.a) (gpow H yH g.b)) tH
    else
      H.mul (gpow H xH g.a) (gpow H yH g.b)
  have hf_one : f gredOne = H.one := by
    change H.mul H.one H.one = H.one
    exact H.one_mul H.one
  have hf_mul : ∀ g₁ g₂, f (gredMul g₁ g₂) = H.mul (f g₁) (f g₂) := by
    intro g₁ g₂
    cases g₁ with
    | mk a₁ b₁ p₁ =>
      cases g₂ with
      | mk a₂ b₂ p₂ =>
        cases p₁ with
        | false =>
          cases p₂ with
          | false =>
              simp only [f, gredMul, Bool.false_eq_true, ↓reduceIte]
              exact gpow_ab_mul_ab H hcomm a₁ b₁ a₂ b₂
          | true =>
              simp only [f, gredMul, Bool.false_eq_true, ↓reduceIte]
              rw [gpow_ab_mul_ab H hcomm a₁ b₁ a₂ b₂, H.mul_assoc]
        | true =>
          have htx : H.mul tH (gpow H xH a₂) = H.mul (gpow H yH a₂) tH :=
            gpow_conj_invol H ht a₂
          have hty2 : H.mul tH (gpow H yH b₂) = H.mul (gpow H xH b₂) tH := by
            have h := gpow_conj_invol H ht (u := yH) b₂
            rw [hty] at h
            exact h
          cases p₂ with
          | false =>
              simp only [f, gredMul, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              rw [H.mul_assoc (H.mul (gpow H xH a₁) (gpow H yH b₁)) tH,
                ← H.mul_assoc tH (gpow H xH a₂), htx, H.mul_assoc (gpow H yH a₂) tH, hty2,
                ← H.mul_assoc (gpow H yH a₂) (gpow H xH b₂) tH,
                ← H.mul_assoc (H.mul (gpow H xH a₁) (gpow H yH b₁)) _ tH,
                gpow_ab_mul_ba H hcomm a₁ b₁ a₂ b₂]
          | true =>
              simp only [f, gredMul, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
              rw [H.mul_assoc (H.mul (gpow H xH a₁) (gpow H yH b₁)) tH,
                ← H.mul_assoc tH (H.mul (gpow H xH a₂) (gpow H yH b₂)) tH,
                ← H.mul_assoc tH (gpow H xH a₂), htx, H.mul_assoc (gpow H yH a₂) tH, hty2,
                H.mul_assoc (gpow H yH a₂), H.mul_assoc (gpow H xH b₂), ht, H.mul_one,
                gpow_ab_mul_ba H hcomm a₁ b₁ a₂ b₂]
  refine ⟨⟨f, hf_one, hf_mul⟩, ?_, ?_, ?_⟩
  · change H.mul (H.mul H.one xH) H.one = xH
    rw [H.one_mul, H.mul_one]
  · change H.mul (H.mul H.one H.one) tH = tH
    rw [H.one_mul, H.one_mul]
  · intro ψ hψx hψt g
    have hψ_inv : ∀ u, ψ.toFun (gredInv u) = H.inv (ψ.toFun u) := by
      intro u
      apply sgrp_inv_unique H
      rw [← ψ.map_mul, gredMul_inv, ψ.map_one]
    have hψ_x_pos : ∀ k : Nat, ψ.toFun ⟨Int.ofNat k, 0, false⟩ = npow H xH k := by
      intro k
      induction k with
      | zero => exact ψ.map_one
      | succ k ih =>
          have hsp : (⟨Int.ofNat (k + 1), 0, false⟩ : GRedElem) =
              gredMul ⟨Int.ofNat k, 0, false⟩ gredMeridian := by
            simp only [gredMul, gredMeridian, Bool.false_eq_true, ↓reduceIte]
            apply gredElem_ext
            · dsimp only; simp only [Int.ofNat_eq_natCast]; omega
            · dsimp only; omega
            · rfl
          rw [hsp, ψ.map_mul, ih, hψx]
          rfl
    have hψ_x : ∀ a : Int, ψ.toFun ⟨a, 0, false⟩ = gpow H xH a := by
      intro a
      cases a with
      | ofNat n => exact hψ_x_pos n
      | negSucc n =>
          have hinv : (⟨Int.negSucc n, 0, false⟩ : GRedElem) =
              gredInv ⟨Int.ofNat (n + 1), 0, false⟩ := by
            simp only [gredInv, Bool.false_eq_true, ↓reduceIte]
            apply gredElem_ext
            · dsimp only; simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
            · dsimp only; omega
            · rfl
          rw [hinv, hψ_inv, hψ_x_pos (n + 1)]
          rfl
    have hψ_y1 : ψ.toFun ⟨0, 1, false⟩ = yH := by
      have hsp : (⟨0, 1, false⟩ : GRedElem) =
          gredMul (gredMul gredRP1 gredMeridian) gredRP1 := rfl
      rw [hsp, ψ.map_mul, ψ.map_mul, hψt, hψx]
    have hψ_y_pos : ∀ k : Nat, ψ.toFun ⟨0, Int.ofNat k, false⟩ = npow H yH k := by
      intro k
      induction k with
      | zero => exact ψ.map_one
      | succ k ih =>
          have hsp : (⟨0, Int.ofNat (k + 1), false⟩ : GRedElem) =
              gredMul ⟨0, Int.ofNat k, false⟩ ⟨0, 1, false⟩ := by
            simp only [gredMul, Bool.false_eq_true, ↓reduceIte]
            apply gredElem_ext
            · dsimp only; omega
            · dsimp only; simp only [Int.ofNat_eq_natCast]; omega
            · rfl
          rw [hsp, ψ.map_mul, ih, hψ_y1]
          rfl
    have hψ_y : ∀ b : Int, ψ.toFun ⟨0, b, false⟩ = gpow H yH b := by
      intro b
      cases b with
      | ofNat n => exact hψ_y_pos n
      | negSucc n =>
          have hinv : (⟨0, Int.negSucc n, false⟩ : GRedElem) =
              gredInv ⟨0, Int.ofNat (n + 1), false⟩ := by
            simp only [gredInv, Bool.false_eq_true, ↓reduceIte]
            apply gredElem_ext
            · dsimp only; omega
            · dsimp only; simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
            · rfl
          rw [hinv, hψ_inv, hψ_y_pos (n + 1)]
          rfl
    cases g with
    | mk a b p =>
      cases p with
      | false =>
          have hsp : (⟨a, b, false⟩ : GRedElem) =
              gredMul ⟨a, 0, false⟩ ⟨0, b, false⟩ := by
            simp only [gredMul, Bool.false_eq_true, ↓reduceIte]
            apply gredElem_ext <;> dsimp only <;> first | rfl | omega
          have hval : ψ.toFun ⟨a, b, false⟩ = H.mul (gpow H xH a) (gpow H yH b) := by
            rw [hsp, ψ.map_mul, hψ_x, hψ_y]
          exact hval
      | true =>
          have hsp : (⟨a, b, true⟩ : GRedElem) =
              gredMul (gredMul ⟨a, 0, false⟩ ⟨0, b, false⟩) gredRP1 := by
            simp only [gredMul, gredRP1, Bool.false_eq_true, ↓reduceIte]
            apply gredElem_ext <;> dsimp only <;> first | rfl | omega
          have hval : ψ.toFun ⟨a, b, true⟩ =
              H.mul (H.mul (gpow H xH a) (gpow H yH b)) tH := by
            rw [hsp, ψ.map_mul, ψ.map_mul, hψ_x, hψ_y, hψt]
          exact hval

/-! ### Conjugacy Classification in `G_red` (Types `(0, 0)` and `(1, 0)`) -/

private lemma sym2Int_ext {p q : Sym2Int} (hlo : p.lo = q.lo) (hhi : p.hi = q.hi) : p = q := by
  cases p
  cases q
  cases hlo
  cases hhi
  rfl

private lemma mkSym2_comm (a b : Int) : mkSym2 a b = mkSym2 b a := by
  unfold mkSym2
  split
  · split
    · apply sym2Int_ext <;> dsimp only <;> omega
    · rfl
  · split
    · rfl
    · apply sym2Int_ext <;> dsimp only <;> omega

private lemma mkSym2_eq_iff (a₁ b₁ a₂ b₂ : Int) :
    mkSym2 a₁ b₁ = mkSym2 a₂ b₂ ↔ (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  constructor
  · intro h
    unfold mkSym2 at h
    split at h <;> split at h
    · have hlo := congrArg Sym2Int.lo h
      have hhi := congrArg Sym2Int.hi h
      dsimp only at hlo hhi
      exact Or.inl ⟨hlo, hhi⟩
    · have hlo := congrArg Sym2Int.lo h
      have hhi := congrArg Sym2Int.hi h
      dsimp only at hlo hhi
      exact Or.inr ⟨hlo, hhi⟩
    · have hlo := congrArg Sym2Int.lo h
      have hhi := congrArg Sym2Int.hi h
      dsimp only at hlo hhi
      exact Or.inr ⟨hhi, hlo⟩
    · have hlo := congrArg Sym2Int.lo h
      have hhi := congrArg Sym2Int.hi h
      dsimp only at hlo hhi
      exact Or.inl ⟨hhi, hlo⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mkSym2_comm a₁ b₁

private lemma even_conj_iff (x y : EvenGRed) :
    gredConj x.1 y.1 ↔ evenPairInv x = evenPairInv y := by
  rcases x with ⟨⟨a₁, b₁, p₁⟩, hp₁⟩
  rcases y with ⟨⟨a₂, b₂, p₂⟩, hp₂⟩
  dsimp only [evenPairInv] at hp₁ hp₂ ⊢
  subst hp₁
  subst hp₂
  rw [mkSym2_eq_iff]
  constructor
  · intro hc
    rcases hc with ⟨⟨u, v, q⟩, hq⟩
    cases q with
    | false =>
        simp only [gredMul, gredInv, Bool.false_eq_true, ↓reduceIte] at hq
        have ha := congrArg GRedElem.a hq
        have hb := congrArg GRedElem.b hq
        dsimp only at ha hb
        exact Or.inl ⟨by omega, by omega⟩
    | true =>
        simp only [gredMul, gredInv, ↓reduceIte, Bool.not_false] at hq
        have ha := congrArg GRedElem.a hq
        have hb := congrArg GRedElem.b hq
        dsimp only at ha hb
        exact Or.inr ⟨by omega, by omega⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨gredOne, ?_⟩
      simp only [gredMul, gredInv, gredOne, Bool.false_eq_true, ↓reduceIte]
      apply gredElem_ext <;> dsimp only <;> first | rfl | omega
    · refine ⟨gredRP1, ?_⟩
      simp only [gredMul, gredInv, gredRP1, ↓reduceIte, Bool.not_false]
      apply gredElem_ext <;> dsimp only <;> first | rfl | omega

private lemma even_conj_bijection :
    ∃ Φ : EvenConjClasses → Sym2Int,
      IsBijective Φ ∧ ∀ x : EvenGRed, Φ (Quot.mk _ x) = evenPairInv x := by
  let Φ : EvenConjClasses → Sym2Int :=
    Quot.lift evenPairInv (fun x y h => (even_conj_iff x y).1 h)
  refine ⟨Φ, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro c₁ c₂ h
    induction c₁ using Quot.ind with
    | _ x =>
      induction c₂ using Quot.ind with
      | _ y =>
          exact Quot.sound ((even_conj_iff x y).2 h)
  · intro p
    refine ⟨Quot.mk _ ⟨⟨p.lo, p.hi, false⟩, rfl⟩, ?_⟩
    change mkSym2 p.lo p.hi = p
    unfold mkSym2
    rw [dif_pos p.le]

private lemma odd_conj_iff (x y : OddGRed) :
    gredConj x.1 y.1 ↔ oddSumInv x = oddSumInv y := by
  rcases x with ⟨⟨a₁, b₁, p₁⟩, hp₁⟩
  rcases y with ⟨⟨a₂, b₂, p₂⟩, hp₂⟩
  dsimp only [oddSumInv] at hp₁ hp₂ ⊢
  subst hp₁
  subst hp₂
  constructor
  · intro hc
    rcases hc with ⟨⟨u, v, q⟩, hq⟩
    cases q with
    | false =>
        simp only [gredMul, gredInv, Bool.false_eq_true, ↓reduceIte] at hq
        have ha := congrArg GRedElem.a hq
        have hb := congrArg GRedElem.b hq
        dsimp only at ha hb
        omega
    | true =>
        simp only [gredMul, gredInv, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hq
        have ha := congrArg GRedElem.a hq
        have hb := congrArg GRedElem.b hq
        dsimp only at ha hb
        omega
  · intro hsum
    refine ⟨⟨a₂ - a₁, 0, false⟩, ?_⟩
    simp only [gredMul, gredInv, Bool.false_eq_true, ↓reduceIte]
    apply gredElem_ext <;> dsimp only <;> first | rfl | omega

private lemma odd_conj_bijection :
    ∃ Ψ : OddConjClasses → Int,
      IsBijective Ψ ∧ ∀ x : OddGRed, Ψ (Quot.mk _ x) = oddSumInv x := by
  let Ψ : OddConjClasses → Int :=
    Quot.lift oddSumInv (fun x y h => (odd_conj_iff x y).1 h)
  refine ⟨Ψ, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro c₁ c₂ h
    induction c₁ using Quot.ind with
    | _ x =>
      induction c₂ using Quot.ind with
      | _ y =>
          exact Quot.sound ((odd_conj_iff x y).2 h)
  · intro n
    refine ⟨Quot.mk _ ⟨⟨n, 0, true⟩, rfl⟩, ?_⟩
    change n + 0 = n
    omega

/-! ### Four-Sector Linking Properties, Orientation Reversal, and Separation -/

private lemma type11_odd (k : Int) : totalLinking (.type11 k) % 2 = 1 := by
  dsimp only [totalLinking]
  omega

private lemma type11_realizes_odd (m : Int) (hm : m % 2 = 1) :
    ∃ k : Int, totalLinking (.type11 k) = m :=
  ⟨m / 2, by dsimp only [totalLinking]; omega⟩

private lemma reverseOrientation_props (c : RP3LinkClass) :
    reverseOrientation (reverseOrientation c) = c ∧
      totalLinking (reverseOrientation c) = -totalLinking c := by
  cases c with
  | type00 p =>
      constructor
      · dsimp only [reverseOrientation]
        congr 1
        apply sym2Int_ext <;> dsimp only <;> omega
      · dsimp only [reverseOrientation, totalLinking]
        omega
  | type10 n =>
      constructor
      · dsimp only [reverseOrientation]
        congr 1
        omega
      · rfl
  | type01 n =>
      constructor
      · dsimp only [reverseOrientation]
        congr 1
        omega
      · rfl
  | type11 k =>
      constructor
      · dsimp only [reverseOrientation]
        congr 1
        omega
      · dsimp only [reverseOrientation, totalLinking]
        omega

private lemma type00_finer_than_sum :
    ∃ x y : EvenGRed, x.1.a + x.1.b = y.1.a + y.1.b ∧ ¬ gredConj x.1 y.1 := by
  refine ⟨⟨⟨0, 2, false⟩, rfl⟩, ⟨⟨1, 1, false⟩, rfl⟩, rfl, ?_⟩
  intro h
  have hp := (even_conj_iff ⟨⟨0, 2, false⟩, rfl⟩ ⟨⟨1, 1, false⟩, rfl⟩).1 h
  have hlo := congrArg Sym2Int.lo hp
  revert hlo
  decide

private lemma type00_rev_fixed (a : Int) (_ha : 0 ≤ a) :
    reverseOrientation (.type00 ⟨-a, a, by omega⟩) = .type00 ⟨-a, a, by omega⟩ := by
  dsimp only [reverseOrientation]
  congr 1
  apply sym2Int_ext <;> dsimp only <;> omega

private lemma type11_rev_free (k : Int) :
    reverseOrientation (.type11 k) ≠ .type11 k := by
  intro h
  dsimp only [reverseOrientation] at h
  injection h with hk
  omega

theorem OMA.solution : type_of% @OMA.S_mo_134965.main :=
  ⟨⟨gredMul_assoc,
    fun g => ⟨gredOne_mul g, gredMul_one g⟩,
    fun g => ⟨gredInv_mul g, gredMul_inv g⟩,
    gredRP1_sq,
    gred_milnor_relation,
    gred_universal⟩,
   ⟨even_conj_iff, even_conj_bijection, odd_conj_iff, odd_conj_bijection⟩,
   ⟨type11_odd, type11_realizes_odd, reverseOrientation_props⟩,
   type00_finer_than_sum,
   ⟨type00_rev_fixed, type11_rev_free⟩⟩
