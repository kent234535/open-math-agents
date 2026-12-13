import OMAStatements.S_mo_238116

namespace OMA.P_mo_238116

open OMA.S_mo_238116

section StarRingHelpers

variable {R : Type} (S : StarRingData R)

private theorem s_add_zero (a : R) : S.add a S.zero = a := by
  rw [S.add_comm, S.zero_add]

private theorem s_neg_add (a : R) : S.add (S.neg a) a = S.zero := by
  rw [S.add_comm, S.add_neg]

private theorem s_add_left_cancel {a b c : R} (h : S.add a b = S.add a c) : b = c := by
  have h1 := congrArg (S.add (S.neg a)) h
  rw [← S.add_assoc, ← S.add_assoc, s_neg_add, S.zero_add, S.zero_add] at h1
  exact h1

private theorem s_mul_zero (a : R) : S.mul a S.zero = S.zero := by
  have h := S.left_distrib a S.zero S.zero
  rw [S.zero_add] at h
  have h1 : S.add (S.mul a S.zero) S.zero = S.add (S.mul a S.zero) (S.mul a S.zero) := by
    rw [s_add_zero]; exact h
  exact (s_add_left_cancel S h1).symm

private theorem s_zero_mul (a : R) : S.mul S.zero a = S.zero := by
  have h := S.right_distrib S.zero S.zero a
  rw [S.zero_add] at h
  have h1 : S.add (S.mul S.zero a) S.zero = S.add (S.mul S.zero a) (S.mul S.zero a) := by
    rw [s_add_zero]; exact h
  exact (s_add_left_cancel S h1).symm

private theorem s_mul_neg (a b : R) : S.mul a (S.neg b) = S.neg (S.mul a b) := by
  have h := S.left_distrib a b (S.neg b)
  rw [S.add_neg, s_mul_zero] at h
  have h1 : S.add (S.mul a b) (S.mul a (S.neg b)) = S.add (S.mul a b) (S.neg (S.mul a b)) := by
    rw [S.add_neg]; exact h.symm
  exact s_add_left_cancel S h1

private theorem s_neg_mul (a b : R) : S.mul (S.neg a) b = S.neg (S.mul a b) := by
  have h := S.right_distrib a (S.neg a) b
  rw [S.add_neg, s_zero_mul] at h
  have h1 : S.add (S.mul a b) (S.mul (S.neg a) b) = S.add (S.mul a b) (S.neg (S.mul a b)) := by
    rw [S.add_neg]; exact h.symm
  exact s_add_left_cancel S h1

private theorem s_neg_neg (a : R) : S.neg (S.neg a) = a := by
  have h1 : S.add (S.neg a) (S.neg (S.neg a)) = S.add (S.neg a) a := by
    rw [S.add_neg, s_neg_add]
  exact s_add_left_cancel S h1

private theorem s_star_zero : S.star S.zero = S.zero := by
  have h := S.star_add S.zero S.zero
  rw [S.zero_add] at h
  have h1 : S.add (S.star S.zero) S.zero = S.add (S.star S.zero) (S.star S.zero) := by
    rw [s_add_zero]; exact h
  exact (s_add_left_cancel S h1).symm

private theorem s_star_one : S.star S.one = S.one := by
  have h1 : S.star (S.mul S.one (S.star S.one)) = S.star (S.star S.one) := by
    rw [S.one_mul]
  rw [S.star_mul, S.star_invol, S.one_mul] at h1
  exact h1

private theorem s_star_neg (a : R) : S.star (S.neg a) = S.neg (S.star a) := by
  have h := S.star_add a (S.neg a)
  rw [S.add_neg, s_star_zero] at h
  have h1 : S.add (S.star a) (S.star (S.neg a)) = S.add (S.star a) (S.neg (S.star a)) := by
    rw [S.add_neg]; exact h.symm
  exact s_add_left_cancel S h1

end StarRingHelpers

section Part1

theorem part1 (R : Type) (S : StarRingData R) (e zinv : R)
    (he : IsIdemp S e)
    (hzz : S.mul (kaplanskyZ S e) zinv = S.one)
    (hzz' : S.mul zinv (kaplanskyZ S e) = S.one) :
    let z := kaplanskyZ S e
    let p := S.mul (S.mul e (S.star e)) zinv
    let u := S.add (S.add S.one (S.neg e)) p
    let v := S.add (S.add S.one (S.neg p)) e
    S.star z = z ∧
    S.mul e z = S.mul z e ∧
    IsProj S p ∧
    S.mul e p = p ∧
    S.mul p e = e ∧
    AlgEquiv S e p ∧
    S.mul u v = S.one ∧
    S.mul v u = S.one ∧
    S.mul (S.mul v e) u = p := by
  intro z p u v
  have hes : S.mul (S.star e) (S.star e) = S.star e := by
    rw [← S.star_mul, he]
  have hstar_z : S.star z = z := by
    dsimp [z, kaplanskyZ]
    rw [S.star_add, s_star_one, S.star_mul, S.star_add, S.star_add,
        s_star_neg, s_star_neg, S.star_invol]
  have hez : S.mul e z = S.mul (S.mul e (S.star e)) e := by
    dsimp [z, kaplanskyZ]
    have h1 : S.mul e (S.add e (S.neg (S.star e))) = S.add e (S.neg (S.mul e (S.star e))) := by
      rw [S.left_distrib, he, s_mul_neg]
    rw [S.left_distrib, S.mul_one, ← S.mul_assoc, h1,
        S.right_distrib, S.left_distrib, S.left_distrib,
        s_mul_neg, s_neg_mul, s_neg_mul, s_mul_neg, s_neg_neg, he,
        S.mul_assoc e (S.star e) (S.star e), hes]
    rw [← S.add_assoc e (S.add (S.mul e (S.star e)) (S.neg e)),
        S.add_comm e (S.add (S.mul e (S.star e)) (S.neg e)),
        S.add_assoc (S.mul e (S.star e)) (S.neg e) e, s_neg_add, s_add_zero,
        ← S.add_assoc, S.add_neg, S.zero_add]
  have hze : S.mul z e = S.mul (S.mul e (S.star e)) e := by
    dsimp [z, kaplanskyZ]
    have h1 : S.mul (S.add (S.star e) (S.neg e)) e = S.add (S.mul (S.star e) e) (S.neg e) := by
      rw [S.right_distrib, s_neg_mul, he]
    rw [S.right_distrib, S.one_mul, S.mul_assoc, h1,
        S.right_distrib, S.left_distrib, S.left_distrib,
        s_mul_neg, s_neg_mul, s_neg_mul, s_mul_neg, s_neg_neg, he,
        ← S.mul_assoc (S.star e) (S.star e) e, hes]
    rw [s_neg_add, s_add_zero, S.add_comm e, S.add_assoc, s_neg_add, s_add_zero, S.mul_assoc]
  have he_comm_z : S.mul e z = S.mul z e := hez.trans hze.symm
  have hes_comm_z : S.mul (S.star e) z = S.mul z (S.star e) := by
    have h := congrArg S.star he_comm_z
    rw [S.star_mul, S.star_mul, hstar_z] at h
    exact h.symm
  have hstar_zinv : S.star zinv = zinv := by
    have h1 : S.mul (S.star zinv) z = S.one := by
      have h := congrArg S.star hzz
      rw [S.star_mul, hstar_z, s_star_one] at h
      exact h
    have h2 := congrArg (fun t => S.mul t zinv) h1
    rw [S.mul_assoc, hzz, S.mul_one, S.one_mul] at h2
    exact h2
  have he_comm_zinv : S.mul e zinv = S.mul zinv e := by
    calc S.mul e zinv
        = S.mul (S.mul S.one e) zinv := by rw [S.one_mul]
      _ = S.mul (S.mul (S.mul zinv z) e) zinv := by rw [hzz']
      _ = S.mul (S.mul zinv (S.mul z e)) zinv := by rw [S.mul_assoc zinv z e]
      _ = S.mul (S.mul zinv (S.mul e z)) zinv := by rw [he_comm_z]
      _ = S.mul (S.mul zinv e) (S.mul z zinv) := by rw [← S.mul_assoc zinv e z, S.mul_assoc]
      _ = S.mul zinv e := by rw [hzz, S.mul_one]
  have hes_comm_zinv : S.mul (S.star e) zinv = S.mul zinv (S.star e) := by
    have h := congrArg S.star he_comm_zinv
    rw [S.star_mul, S.star_mul, hstar_zinv] at h
    exact h.symm
  have hp_star : S.star p = p := by
    dsimp [p]
    rw [S.star_mul, S.star_mul, S.star_invol, hstar_zinv,
        ← S.mul_assoc zinv e (S.star e), ← he_comm_zinv,
        S.mul_assoc e zinv (S.star e), ← hes_comm_zinv, ← S.mul_assoc]
  have hp_idem : S.mul p p = p := by
    dsimp [p]
    calc S.mul (S.mul (S.mul e (S.star e)) zinv) (S.mul (S.mul e (S.star e)) zinv)
        = S.mul (S.mul (S.mul e (S.star e)) (S.mul zinv e)) (S.mul (S.star e) zinv) := by
          simp only [S.mul_assoc]
      _ = S.mul (S.mul (S.mul e (S.star e)) (S.mul e zinv)) (S.mul (S.star e) zinv) := by
          rw [he_comm_zinv]
      _ = S.mul (S.mul (S.mul (S.mul e (S.star e)) e) zinv) (S.mul (S.star e) zinv) := by
          rw [← S.mul_assoc (S.mul e (S.star e)) e zinv]
      _ = S.mul (S.mul (S.mul e z) zinv) (S.mul (S.star e) zinv) := by rw [← hez]
      _ = S.mul (S.mul e (S.mul z zinv)) (S.mul (S.star e) zinv) := by rw [S.mul_assoc e z zinv]
      _ = S.mul e (S.mul (S.star e) zinv) := by rw [hzz, S.mul_one]
      _ = S.mul (S.mul e (S.star e)) zinv := by rw [← S.mul_assoc]
  have hep : S.mul e p = p := by
    dsimp [p]
    rw [← S.mul_assoc, ← S.mul_assoc, he]
  have hpe : S.mul p e = e := by
    dsimp [p]
    rw [S.mul_assoc, ← he_comm_zinv, ← S.mul_assoc, ← hez, S.mul_assoc, hzz, S.mul_one]
  have huv_aux : ∀ a b : R, S.mul a a = a → S.mul b b = b → S.mul a b = b → S.mul b a = a →
      S.mul (S.add (S.add S.one (S.neg a)) b) (S.add (S.add S.one (S.neg b)) a) = S.one := by
    intro a b ha hb hab hba
    have h1 : S.mul (S.add (S.add S.one (S.neg a)) b) a = a := by
      rw [S.right_distrib, S.right_distrib, S.one_mul, s_neg_mul, ha, hba, S.add_neg, S.zero_add]
    have h2 : S.mul (S.add (S.add S.one (S.neg a)) b) b = b := by
      rw [S.right_distrib, S.right_distrib, S.one_mul, s_neg_mul, hab, hb, S.add_neg, S.zero_add]
    rw [S.left_distrib, S.left_distrib, S.mul_one, s_mul_neg, h1, h2,
        S.add_assoc (S.add S.one (S.neg a)) b (S.neg b), S.add_neg, s_add_zero,
        S.add_assoc S.one (S.neg a) a, s_neg_add, s_add_zero]
  have huv : S.mul u v = S.one := huv_aux e p he hp_idem hep hpe
  have hvu : S.mul v u = S.one := huv_aux p e hp_idem he hpe hep
  have hveu : S.mul (S.mul v e) u = p := by
    have hve : S.mul v e = e := by
      dsimp [v]
      rw [S.right_distrib, S.right_distrib, S.one_mul, s_neg_mul, hpe, he,
          S.add_neg, S.zero_add]
    rw [hve]
    dsimp [u]
    rw [S.left_distrib, S.left_distrib, S.mul_one, s_mul_neg, he, hep,
        S.add_neg, S.zero_add]
  exact ⟨hstar_z, he_comm_z, ⟨hp_star, hp_idem⟩, hep, hpe, ⟨p, e, hpe, hep⟩, huv, hvu, hveu⟩

end Part1

section Part2

theorem part2 (R : Type) (S : StarRingData R) :
    (∀ e f, IsIdemp S e → IsIdemp S f → (RightModIso S e f ↔ AlgEquiv S e f)) ∧
    (∀ p q, IsProj S p → IsProj S q → MvNEquiv S p q → AlgEquiv S p q) ∧
    (∀ p q x y b,
      IsProj S p → IsProj S q →
      S.mul x y = p → S.mul y x = q →
      S.mul p x = x → S.mul x q = x →
      S.star b = b → S.mul p b = b → S.mul b p = b →
      S.mul b (S.mul x (S.star x)) = S.mul (S.mul x (S.star x)) b →
      S.mul (S.mul b b) (S.mul x (S.star x)) = p →
      MvNEquiv S p q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e f he hf
    constructor
    · rintro ⟨φ, ψ, hφf, hψe, hφm, hψm, hψφ, hφψ⟩
      refine ⟨ψ f, φ e, ?_, ?_⟩
      · rw [← hψm f (φ e), hφf e, hψφ e he]
      · rw [← hφm e (ψ f), hψe f, hφψ f hf]
    · rintro ⟨x, y, hxy, hyx⟩
      let x' := S.mul (S.mul e x) f
      let y' := S.mul (S.mul f y) e
      have hx'y' : S.mul x' y' = e := by
        dsimp [x', y']
        calc S.mul (S.mul (S.mul e x) f) (S.mul (S.mul f y) e)
            = S.mul (S.mul e x) (S.mul (S.mul (S.mul f f) y) e) := by
              rw [S.mul_assoc (S.mul e x), ← S.mul_assoc f (S.mul f y) e, ← S.mul_assoc f f y]
          _ = S.mul (S.mul e x) (S.mul (S.mul (S.mul y x) y) e) := by rw [hf, ← hyx]
          _ = S.mul (S.mul (S.mul e (S.mul x y)) (S.mul x y)) e := by
              rw [← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc,
                  S.mul_assoc e x y, S.mul_assoc (S.mul e (S.mul x y)) x y]
          _ = e := by rw [hxy, he, he, he]
      have hy'x' : S.mul y' x' = f := by
        dsimp [x', y']
        calc S.mul (S.mul (S.mul f y) e) (S.mul (S.mul e x) f)
            = S.mul (S.mul f y) (S.mul (S.mul (S.mul e e) x) f) := by
              rw [S.mul_assoc (S.mul f y), ← S.mul_assoc e (S.mul e x) f, ← S.mul_assoc e e x]
          _ = S.mul (S.mul f y) (S.mul (S.mul (S.mul x y) x) f) := by rw [he, ← hxy]
          _ = S.mul (S.mul (S.mul f (S.mul y x)) (S.mul y x)) f := by
              rw [← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc,
                  S.mul_assoc f y x, S.mul_assoc (S.mul f (S.mul y x)) y x]
          _ = f := by rw [hyx, hf, hf, hf]
      refine ⟨fun r => S.mul y' r, fun r => S.mul x' r, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; dsimp [y']; rw [← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc, hf]
      · intro r; dsimp [x']; rw [← S.mul_assoc, ← S.mul_assoc, ← S.mul_assoc, he]
      · intro r t; rw [S.mul_assoc]
      · intro r t; rw [S.mul_assoc]
      · intro r hr; dsimp only; rw [← S.mul_assoc, hx'y', hr]
      · intro r hr; dsimp only; rw [← S.mul_assoc, hy'x', hr]
  · intro p q _ _ ⟨v, hv1, hv2⟩
    exact ⟨S.star v, v, hv1, hv2⟩
  · intro p q x y b hp hq hxy hyx hpx hxq hbs hpb hbp hbcomm hb2
    let v := S.mul (S.star x) b
    refine ⟨v, ?_, ?_⟩
    · dsimp [v]
      rw [S.star_mul, S.star_invol, hbs,
          S.mul_assoc b x (S.mul (S.star x) b), ← S.mul_assoc x (S.star x) b,
          ← hbcomm, ← S.mul_assoc b b (S.mul x (S.star x)), hb2]
    · have hqv : S.mul q v = v := by
        dsimp [v]
        have hqx : S.mul q (S.star x) = S.star x := by
          have h := congrArg S.star hxq
          rw [S.star_mul, hq.1] at h
          exact h
        rw [← S.mul_assoc, hqx]
      have hvv_x : S.mul (S.mul v (S.star v)) (S.star x) = S.star x := by
        dsimp [v]
        have hxp : S.mul (S.star x) p = S.star x := by
          have h := congrArg S.star hpx
          rw [S.star_mul, hp.1] at h
          exact h
        rw [S.star_mul, S.star_invol, hbs,
            S.mul_assoc (S.star x) b (S.mul b x), ← S.mul_assoc b b x,
            S.mul_assoc (S.star x) (S.mul (S.mul b b) x) (S.star x),
            S.mul_assoc (S.mul b b) x (S.star x), hb2, hxp]
      have hvv_q : S.mul (S.mul v (S.star v)) q = q := by
        have hqs : S.mul (S.star x) (S.star y) = q := by
          have h := congrArg S.star hyx
          rw [S.star_mul, hq.1] at h
          exact h
        rw [← hqs, ← S.mul_assoc, hvv_x]
      have hvv_star : S.star (S.mul v (S.star v)) = S.mul v (S.star v) := by
        rw [S.star_mul, S.star_invol]
      have hq_vv : S.mul q (S.mul v (S.star v)) = S.mul v (S.star v) := by
        rw [← S.mul_assoc, hqv]
      calc S.mul v (S.star v)
          = S.star (S.mul v (S.star v)) := hvv_star.symm
        _ = S.star (S.mul q (S.mul v (S.star v))) := by rw [hq_vv]
        _ = S.mul (S.star (S.mul v (S.star v))) (S.star q) := by rw [S.star_mul]
        _ = S.mul (S.mul v (S.star v)) q := by rw [hvv_star, hq.1]
        _ = q := hvv_q

end Part2

section Part3

theorem part3 (R : Type) (S : StarRingData R) :
    (∀ p, IsProj S p → MvNEquiv S p p) ∧
    (∀ p q, MvNEquiv S p q → MvNEquiv S q p) ∧
    (∀ p q r, IsProj S p → IsProj S q → IsProj S r →
      MvNEquiv S p q → MvNEquiv S q r → MvNEquiv S p r) ∧
    (∀ p q, IsProj S p → IsProj S q → IsProj (mat2StarRing S) (diag2 S p q)) ∧
    (∀ p₁ p₂ q₁ q₂, MvNEquiv S p₁ q₁ → MvNEquiv S p₂ q₂ →
      MvNEquiv (mat2StarRing S) (diag2 S p₁ p₂) (diag2 S q₁ q₂)) ∧
    (IsUnitary (mat2StarRing S) (swapMat2 S) ∧
      ∀ p q, (mat2StarRing S).mul
        ((mat2StarRing S).mul (swapMat2 S) (diag2 S p q))
        ((mat2StarRing S).star (swapMat2 S)) = diag2 S q p ∧
      (IsProj S p → IsProj S q →
        MvNEquiv (mat2StarRing S) (diag2 S p q) (diag2 S q p))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨p, by rw [hp.1, hp.2], by rw [hp.1, hp.2]⟩
  · intro p q ⟨v, hv1, hv2⟩
    exact ⟨S.star v, by rw [S.star_invol]; exact hv2, by rw [S.star_invol]; exact hv1⟩
  · intro p q r hp _ hr ⟨v₁, h1a, h1b⟩ ⟨v₂, h2a, h2b⟩
    refine ⟨S.mul v₂ v₁, ?_, ?_⟩
    · rw [S.star_mul, S.mul_assoc (S.star v₁) (S.star v₂), ← S.mul_assoc (S.star v₂) v₂ v₁,
          h2a, ← h1b, ← S.mul_assoc (S.star v₁) (S.mul v₁ (S.star v₁)) v₁,
          ← S.mul_assoc (S.star v₁) v₁ (S.star v₁),
          S.mul_assoc (S.mul (S.star v₁) v₁) (S.star v₁) v₁, h1a, hp.2]
    · rw [S.star_mul, S.mul_assoc v₂ v₁, ← S.mul_assoc v₁ (S.star v₁) (S.star v₂),
          h1b, ← h2a, ← S.mul_assoc v₂ (S.mul (S.star v₂) v₂) (S.star v₂),
          ← S.mul_assoc v₂ (S.star v₂) v₂,
          S.mul_assoc (S.mul v₂ (S.star v₂)) v₂ (S.star v₂), h2b, hr.2]
  · intro p q hp hq
    constructor
    · dsimp [mat2StarRing, diag2]
      rw [hp.1, hq.1, s_star_zero]
    · dsimp [mat2StarRing, diag2]
      simp only [hp.2, hq.2, s_mul_zero, s_zero_mul, s_add_zero, S.zero_add]
  · intro p₁ p₂ q₁ q₂ ⟨v₁, h1a, h1b⟩ ⟨v₂, h2a, h2b⟩
    refine ⟨diag2 S v₁ v₂, ?_, ?_⟩
    · dsimp [mat2StarRing, diag2]
      simp only [s_star_zero, h1a, h2a, s_mul_zero, s_zero_mul, s_add_zero, S.zero_add]
    · dsimp [mat2StarRing, diag2]
      simp only [s_star_zero, h1b, h2b, s_mul_zero, s_zero_mul, s_add_zero, S.zero_add]
  · have hswap_star : (mat2StarRing S).star (swapMat2 S) = swapMat2 S := by
      dsimp [mat2StarRing, swapMat2]
      rw [s_star_zero, s_star_one]
    have hswap_sq : (mat2StarRing S).mul (swapMat2 S) (swapMat2 S) = (mat2StarRing S).one := by
      dsimp [mat2StarRing, swapMat2]
      simp only [s_mul_zero, s_zero_mul, S.one_mul, S.zero_add, s_add_zero]
    have hunit : IsUnitary (mat2StarRing S) (swapMat2 S) :=
      ⟨by rw [hswap_star, hswap_sq], by rw [hswap_star, hswap_sq]⟩
    refine ⟨hunit, ?_⟩
    intro p q
    have hconj : (mat2StarRing S).mul
        ((mat2StarRing S).mul (swapMat2 S) (diag2 S p q))
        ((mat2StarRing S).star (swapMat2 S)) = diag2 S q p := by
      rw [hswap_star]
      dsimp [mat2StarRing, swapMat2, diag2]
      simp only [s_mul_zero, s_zero_mul, S.one_mul, S.mul_one, S.zero_add, s_add_zero]
    refine ⟨hconj, ?_⟩
    intro hp hq
    let M := mat2StarRing S
    let D := diag2 S p q
    let U := swapMat2 S
    have hDproj : IsProj M D := by
      constructor
      · dsimp [M, D, mat2StarRing, diag2]; rw [hp.1, hq.1, s_star_zero]
      · dsimp [M, D, mat2StarRing, diag2]
        simp only [hp.2, hq.2, s_mul_zero, s_zero_mul, s_add_zero, S.zero_add]
    refine ⟨M.mul U D, ?_, ?_⟩
    · rw [M.star_mul, hDproj.1, M.mul_assoc D (M.star U) (M.mul U D),
          ← M.mul_assoc (M.star U) U D, hunit.1, M.one_mul, hDproj.2]
    · rw [M.star_mul, hDproj.1, M.mul_assoc U D (M.mul D (M.star U)),
          ← M.mul_assoc D D (M.star U), hDproj.2, ← M.mul_assoc U D (M.star U)]
      exact hconj

end Part3

section Part4

theorem part4 (K : Type) (R : CommRingData K) (half : K)
    (hhalf : R.mul half (R.add R.one R.one) = R.one)
    (h10 : R.one ≠ R.zero) :
    let M := mat2StarRing (commStarRing R)
    let e : Mat2 K := ⟨R.one, R.one, R.zero, R.zero⟩
    let p : Mat2 K := ⟨R.one, R.zero, R.zero, R.zero⟩
    let zinv : Mat2 K := ⟨half, R.zero, R.zero, half⟩
    IsIdemp M e ∧
    M.star e ≠ e ∧
    M.mul (kaplanskyZ M e) zinv = M.one ∧
    M.mul zinv (kaplanskyZ M e) = M.one ∧
    M.mul (M.mul e (M.star e)) zinv = p ∧
    IsProj M p ∧
    AlgEquiv M e p := by
  intro M e p zinv
  let S := commStarRing R
  have hmz : ∀ a, R.mul a R.zero = R.zero := fun a => s_mul_zero S a
  have hzm : ∀ a, R.mul R.zero a = R.zero := fun a => s_zero_mul S a
  have haz : ∀ a, R.add a R.zero = a := fun a => s_add_zero S a
  have hnz : R.neg R.zero = R.zero := by
    have h1 : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
      rw [R.add_neg, R.zero_add]
    exact s_add_left_cancel S h1
  have hmn : ∀ a b, R.mul a (R.neg b) = R.neg (R.mul a b) := fun a b => s_mul_neg S a b
  have hnm : ∀ a b, R.mul (R.neg a) b = R.neg (R.mul a b) := fun a b => s_neg_mul S a b
  have hnn : ∀ a, R.neg (R.neg a) = a := fun a => s_neg_neg S a
  have hhalf' : R.mul (R.add R.one R.one) half = R.one := by
    rw [R.mul_comm]; exact hhalf
  have he : IsIdemp M e := by
    dsimp [IsIdemp, M, e, mat2StarRing, commStarRing]
    simp only [R.one_mul, hmz, hzm, haz]
  have hne : M.star e ≠ e := by
    intro h
    have h12 : (M.star e).a12 = e.a12 := congrArg Mat2.a12 h
    dsimp [M, e, mat2StarRing, commStarRing] at h12
    exact h10 h12.symm
  have hz_eq : kaplanskyZ M e = ⟨R.add R.one R.one, R.zero, R.zero, R.add R.one R.one⟩ := by
    dsimp [kaplanskyZ, M, e, mat2StarRing, commStarRing]
    simp only [R.add_neg, hnz, haz, R.zero_add, hmz, hzm, hmn, hnm, R.one_mul, hnn]
  have hzz : M.mul (kaplanskyZ M e) zinv = M.one := by
    rw [hz_eq]
    dsimp [M, zinv, mat2StarRing, commStarRing]
    simp only [hmz, hzm, haz, R.zero_add, hhalf']
  have hzz' : M.mul zinv (kaplanskyZ M e) = M.one := by
    rw [hz_eq]
    dsimp [M, zinv, mat2StarRing, commStarRing]
    simp only [hmz, hzm, haz, R.zero_add, hhalf]
  have hp_eq : M.mul (M.mul e (M.star e)) zinv = p := by
    dsimp [M, e, p, zinv, mat2StarRing, commStarRing]
    simp only [R.one_mul, hmz, hzm, haz, hhalf']
  have hkap := part1 (Mat2 K) M e zinv he hzz hzz'
  have hp_proj : IsProj M p := by
    rw [← hp_eq]; exact hkap.2.2.1
  have halg : AlgEquiv M e p := by
    rw [← hp_eq]; exact hkap.2.2.2.2.2.1
  exact ⟨he, hne, hzz, hzz', hp_eq, hp_proj, halg⟩

end Part4

end OMA.P_mo_238116

theorem OMA.solution : type_of% @OMA.S_mo_238116.main :=
  ⟨OMA.P_mo_238116.part1,
   OMA.P_mo_238116.part2,
   OMA.P_mo_238116.part3,
   OMA.P_mo_238116.part4⟩
