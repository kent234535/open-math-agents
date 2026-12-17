import OMAStatements.S_mo_315926

namespace OMA.S_mo_315926

private theorem ring_add_mul (R : CRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

private theorem ring_neg_add (R : CRingData) (a : R.Carrier) :
    R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem ring_neg_neg (R : CRingData) (a : R.Carrier) :
    R.neg (R.neg a) = a := by
  have h1 : R.add (R.neg (R.neg a)) (R.add (R.neg a) a) = R.neg (R.neg a) := by
    rw [ring_neg_add, R.add_zero]
  have h2 : R.add (R.neg (R.neg a)) (R.add (R.neg a) a) = a := by
    rw [← R.add_assoc, ring_neg_add, R.zero_add]
  exact h1.symm.trans h2

private theorem ring_mul_zero (R : CRingData) (a : R.Carrier) :
    R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.mul_add, R.add_zero]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a R.zero))) h1
  rw [R.add_assoc, R.add_neg, R.add_zero] at h2
  exact h2

private theorem ring_zero_mul (R : CRingData) (a : R.Carrier) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_neg (R : CRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.zero := by
    rw [← R.mul_add, R.add_neg, ring_mul_zero]
  have h2 := congrArg (R.add (R.neg (R.mul a b))) h1
  rw [← R.add_assoc, ring_neg_add, R.zero_add, R.add_zero] at h2
  exact h2

private theorem ring_neg_mul (R : CRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private theorem ring_neg_mul_neg (R : CRingData) (a b : R.Carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [ring_neg_mul, ring_mul_neg, ring_neg_neg]

private theorem ring_eq_neg_of_add_zero (R : CRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : a = R.neg b := by
  have h1 := congrArg (fun z => R.add z (R.neg b)) h
  rw [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at h1
  exact h1

private theorem ring_add_neg_of_eq (R : CRingData) {a b : R.Carrier}
    (h : a = R.neg b) : R.add a b = R.zero := by
  rw [h, ring_neg_add]

private def negMuPair (R : CRingData) (p : UnimodPair R) : UnimodPair R where
  lam := p.lam
  mu := R.neg p.mu
  cofR := p.cofR
  cofS := R.neg p.cofS
  unimod := by rw [ring_neg_mul_neg]; exact p.unimod

private theorem lift_from_invertible (R : CRingData) (a u x : R.Carrier)
    (W : InvertibleIdealWitness R a u x) :
    ∃ p : HeckePoint R a u x,
      ∀ q : HeckePoint R a u x, ProjEq R p.pair q.pair := by
  rcases W with ⟨gen, nzd, cof, eq_u, eq_xa⟩
  let p0Pair : UnimodPair R := negMuPair R cof
  have hp0Rel : R.add (R.mul p0Pair.lam (R.sub x a)) (R.mul p0Pair.mu u) = R.zero := by
    show R.add (R.mul cof.lam (R.sub x a)) (R.mul (R.neg cof.mu) u) = R.zero
    rw [eq_xa, eq_u, ring_neg_mul,
        ← R.mul_assoc cof.lam cof.mu gen,
        ← R.mul_assoc cof.mu cof.lam gen,
        R.mul_comm cof.mu cof.lam,
        R.add_neg]
  refine ⟨⟨p0Pair, hp0Rel⟩, fun q => ?_⟩
  have hdet_d : R.mul (R.add (R.mul q.pair.lam cof.mu) (R.mul q.pair.mu cof.lam)) gen =
      R.zero := by
    rw [ring_add_mul, R.mul_assoc, R.mul_assoc, ← eq_xa, ← eq_u]
    exact q.rel
  have hdet : R.add (R.mul q.pair.lam cof.mu) (R.mul q.pair.mu cof.lam) = R.zero :=
    nzd _ hdet_d
  have hcross : R.mul q.pair.lam p0Pair.mu = R.mul q.pair.mu p0Pair.lam := by
    show R.mul q.pair.lam (R.neg cof.mu) = R.mul q.pair.mu cof.lam
    rw [ring_mul_neg]
    exact (ring_eq_neg_of_add_zero R (by rw [R.add_comm]; exact hdet)).symm
  let c : R.Carrier := R.add (R.mul p0Pair.cofR q.pair.lam) (R.mul p0Pair.cofS q.pair.mu)
  let c' : R.Carrier := R.add (R.mul q.pair.cofR p0Pair.lam) (R.mul q.pair.cofS p0Pair.mu)
  have hclam : R.mul c p0Pair.lam = q.pair.lam := by
    show R.mul (R.add (R.mul p0Pair.cofR q.pair.lam) (R.mul p0Pair.cofS q.pair.mu)) p0Pair.lam =
      q.pair.lam
    rw [ring_add_mul, R.mul_assoc p0Pair.cofS q.pair.mu p0Pair.lam, ← hcross,
        R.mul_assoc p0Pair.cofR q.pair.lam p0Pair.lam,
        R.mul_comm q.pair.lam p0Pair.lam, ← R.mul_assoc p0Pair.cofR p0Pair.lam q.pair.lam,
        R.mul_comm q.pair.lam p0Pair.mu, ← R.mul_assoc p0Pair.cofS p0Pair.mu q.pair.lam,
        ← ring_add_mul, p0Pair.unimod, R.one_mul]
  have hcmu : R.mul c p0Pair.mu = q.pair.mu := by
    show R.mul (R.add (R.mul p0Pair.cofR q.pair.lam) (R.mul p0Pair.cofS q.pair.mu)) p0Pair.mu =
      q.pair.mu
    rw [ring_add_mul, R.mul_assoc p0Pair.cofR q.pair.lam p0Pair.mu, hcross,
        R.mul_comm q.pair.mu p0Pair.lam, ← R.mul_assoc p0Pair.cofR p0Pair.lam q.pair.mu,
        R.mul_assoc p0Pair.cofS q.pair.mu p0Pair.mu,
        R.mul_comm q.pair.mu p0Pair.mu, ← R.mul_assoc p0Pair.cofS p0Pair.mu q.pair.mu,
        ← ring_add_mul, p0Pair.unimod, R.one_mul]
  have hunit : R.mul c c' = R.one := by
    show R.mul c (R.add (R.mul q.pair.cofR p0Pair.lam) (R.mul q.pair.cofS p0Pair.mu)) = R.one
    rw [R.mul_add,
        ← R.mul_assoc c q.pair.cofR p0Pair.lam, R.mul_comm c q.pair.cofR,
        R.mul_assoc q.pair.cofR c p0Pair.lam, hclam,
        ← R.mul_assoc c q.pair.cofS p0Pair.mu, R.mul_comm c q.pair.cofS,
        R.mul_assoc q.pair.cofS c p0Pair.mu, hcmu,
        q.pair.unimod]
  exact ⟨c, c', hunit, hclam.symm, hcmu.symm⟩

end OMA.S_mo_315926

open OMA.S_mo_315926 in
theorem OMA.solution : type_of% @OMA.S_mo_315926.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R a u x
    let toBl : HeckePoint R a u x → BlPoint R a u x := fun p =>
      ⟨negMuPair R p.pair, by
        show R.mul p.pair.lam (R.sub x a) = R.mul (R.neg p.pair.mu) u
        rw [ring_neg_mul]
        exact ring_eq_neg_of_add_zero R p.rel⟩
    let ofBl : BlPoint R a u x → HeckePoint R a u x := fun q =>
      ⟨negMuPair R q.pair, by
        show R.add (R.mul q.pair.lam (R.sub x a)) (R.mul (R.neg q.pair.mu) u) = R.zero
        rw [ring_neg_mul]
        exact ring_add_neg_of_eq R (by rw [ring_neg_neg]; exact q.rel)⟩
    refine ⟨toBl, ofBl, ?_, ?_, ?_⟩
    · intro p
      refine ⟨R.one, R.one, R.one_mul R.one, (R.one_mul p.pair.lam).symm, ?_⟩
      show p.pair.mu = R.mul R.one (R.neg (R.neg p.pair.mu))
      rw [ring_neg_neg, R.one_mul]
    · intro q
      refine ⟨R.one, R.one, R.one_mul R.one, (R.one_mul q.pair.lam).symm, ?_⟩
      show q.pair.mu = R.mul R.one (R.neg (R.neg q.pair.mu))
      rw [ring_neg_neg, R.one_mul]
    · intro p₁ p₂
      constructor
      · intro ⟨c, c', hcc', hlam, hmu⟩
        refine ⟨c, c', hcc', hlam, ?_⟩
        show R.neg p₂.pair.mu = R.mul c (R.neg p₁.pair.mu)
        rw [ring_mul_neg, hmu]
      · intro ⟨c, c', hcc', hlam, hmu⟩
        refine ⟨c, c', hcc', hlam, ?_⟩
        have hmu' : R.neg p₂.pair.mu = R.neg (R.mul c p₁.pair.mu) := by
          rw [← ring_mul_neg]; exact hmu
        have hneg := congrArg R.neg hmu'
        rw [ring_neg_neg, ring_neg_neg] at hneg
        exact hneg
  · intro K a u x hne
    cases hne with
    | inl hu =>
      exact lift_from_invertible K.toCRingData a u x {
        gen := K.one
        nzd := fun z hz => by rw [K.mul_one] at hz; exact hz
        cof := {
          lam := u
          mu := K.toCRingData.sub x a
          cofR := K.inv u
          cofS := K.zero
          unimod := by
            rw [K.mul_comm (K.inv u) u, K.mul_inv u hu,
                ring_zero_mul K.toCRingData, K.add_zero]
        }
        eq_u := (K.mul_one u).symm
        eq_xa := (K.mul_one (K.toCRingData.sub x a)).symm
      }
    | inr hxa =>
      have hsub : K.toCRingData.sub x a ≠ K.zero := fun h0 => by
        have h1 := congrArg (fun z => K.add z a) h0
        rw [K.zero_add] at h1
        have h2 : K.add (K.add x (K.neg a)) a = x := by
          rw [K.add_assoc, ring_neg_add K.toCRingData, K.add_zero]
        exact hxa (h2.symm.trans h1)
      exact lift_from_invertible K.toCRingData a u x {
        gen := K.one
        nzd := fun z hz => by rw [K.mul_one] at hz; exact hz
        cof := {
          lam := u
          mu := K.toCRingData.sub x a
          cofR := K.zero
          cofS := K.inv (K.toCRingData.sub x a)
          unimod := by
            rw [ring_zero_mul K.toCRingData, K.zero_add,
                K.mul_comm (K.inv _) _, K.mul_inv _ hsub]
        }
        eq_u := (K.mul_one u).symm
        eq_xa := (K.mul_one (K.toCRingData.sub x a)).symm
      }
  · intro R a u x ⟨hu, hxa⟩ p
    refine ⟨⟨p, ?_⟩, rfl⟩
    rw [hu, hxa, CRingData.sub, R.add_neg, ring_mul_zero, ring_mul_zero, R.add_zero]
  · intro R a u x W
    exact lift_from_invertible R a u x W
