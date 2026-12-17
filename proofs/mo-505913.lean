import OMAStatements.S_mo_505913

namespace OMA.S_mo_505913

private theorem kerAdd_bijection (X : Type) [AddCommGroup X] (A B : AddSubpred X) :
    Nonempty (Bijection
      { p : {x : X // A.mem x} × {y : X // B.mem y} // p.1.val + p.2.val = 0 }
      { x : X // A.mem x ∧ B.mem x }) := by
  refine ⟨{
    toFun := fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩ =>
      ⟨x, hx, by
        have hxeq : x = -y := by rw [← add_zero x, ← add_neg_cancel y, ← add_assoc, hxy, zero_add]
        rw [hxeq]
        exact B.neg_mem hy⟩
    invFun := fun ⟨x, hx, hbx⟩ =>
      ⟨(⟨x, hx⟩, ⟨-x, B.neg_mem hbx⟩), add_neg_cancel x⟩
    left_inv := fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩ => by
      have hyeq : y = -x := by rw [← zero_add y, ← neg_add_cancel x, add_assoc, hxy, add_zero]
      subst hyeq
      rfl
    right_inv := fun ⟨x, hx, hbx⟩ => rfl
  }⟩

private theorem eval_zero_right {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (x : Λ) :
    E.eval x 0 = 0 := by
  have h := E.add_right x 0 0
  rw [add_zero] at h
  omega

private theorem eval_neg_right {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (x y : Λ) :
    E.eval x (-y) = -E.eval x y := by
  have h := E.add_right x y (-y)
  rw [add_neg_cancel, eval_zero_right] at h
  omega

private theorem eval_sub_right {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (x y z : Λ) :
    E.eval x (y - z) = E.eval x y - E.eval x z := by
  rw [sub_eq_add_neg, E.add_right, eval_neg_right]
  omega

private theorem eval_skew {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (x y : Λ) :
    E.eval x y = -E.eval y x := by
  have h := E.alt (x + y)
  rw [E.add_left, E.add_right, E.add_right, E.alt, E.alt] at h
  omega

private theorem polarized_lattice_theorem (Λ : Type) [AddCommGroup Λ]
    (E : AlternatingForm Λ) (A : AddSubpred Λ) (hnd : IsNonDegenerateOn E A) :
    (∀ x, A.mem x → orthSublattice E A x → x = 0) ∧
      (∀ x, (restrictForm E A x = fun _ => 0) ↔ orthSublattice E A x) ∧
      (∀ x, sumSublattice A (orthSublattice E A) x ↔
        InPolarizationImage E A (restrictForm E A x)) ∧
      ((∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f) →
        (∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f ∧
          (InPolarizationImage E A f ↔ sumSublattice A (orthSublattice E A) x)) ∧
        (∀ x y, InPolarizationImage E A (fun a => restrictForm E A x a - restrictForm E A y a) ↔
          sumSublattice A (orthSublattice E A) (x - y))) := by
  have hsum : ∀ x, sumSublattice A (orthSublattice E A) x ↔
      InPolarizationImage E A (restrictForm E A x) := by
    intro x
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      refine ⟨a, ha, ?_⟩
      funext c
      dsimp [restrictForm]
      rw [E.add_right, hb c.val c.property, Int.add_zero]
    · rintro ⟨a, ha, hEq⟩
      refine ⟨a, x - a, ha, ?_, by rw [sub_eq_add_neg, add_comm x (-a), ← add_assoc, add_neg_cancel, zero_add]⟩
      intro c hc
      rw [eval_sub_right]
      have hcEq := congrFun hEq ⟨c, hc⟩
      dsimp [restrictForm] at hcEq
      omega
  refine ⟨?_, ?_, hsum, ?_⟩
  · intro x hx horth
    apply hnd x hx
    intro y hy
    have h0 := horth y hy
    rw [eval_skew]
    omega
  · intro x
    constructor
    · intro h a ha
      exact congrFun h ⟨a, ha⟩
    · intro h
      funext a
      exact h a.val a.property
  · intro hsurj
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨x, hx⟩ := hsurj f hf
      refine ⟨x, hx, ?_⟩
      rw [← hx]
      exact (hsum x).symm
    · intro x y
      have hsub : (fun a => restrictForm E A x a - restrictForm E A y a) =
          restrictForm E A (x - y) := by
        funext a
        dsimp [restrictForm]
        exact (eval_sub_right E a.val x y).symm
      rw [hsub]
      exact (hsum (x - y)).symm

private theorem orthAd_iff (d : Nat) (v : Z4) :
    orthAd d v ↔ v.2.1 = 0 ∧ v.2.2.2 = (d : Int) * v.1 := by
  constructor
  · intro h
    have h1 := h (1, 0, 0, 0) ⟨by dsimp; omega, rfl⟩
    have h2 := h (0, (d : Int), 1, 0) ⟨by dsimp; omega, rfl⟩
    dsimp [stdSymplectic] at h1 h2
    have hv2 : v.2.1 = 0 := by omega
    have hv4 : v.2.2.2 = (d : Int) * v.1 := by
      have : -((d : Int) * v.1) + v.2.2.2 = 0 := by
        have h2' : (0 * v.2.1 - (d : Int) * v.1) + (1 * v.2.2.2 - 0 * v.2.2.1) = 0 := h2
        omega
      omega
    exact ⟨hv2, hv4⟩
  · rintro ⟨hv2, hv4⟩ a ⟨ha2, ha4⟩
    dsimp [stdSymplectic]
    rw [hv2, hv4, ha2, ha4]
    have hmul : (d : Int) * a.2.2.1 * v.1 = a.2.2.1 * ((d : Int) * v.1) := by
      rw [Int.mul_comm (d : Int) a.2.2.1, Int.mul_assoc]
    omega

private theorem sumAdBd_iff (d : Nat) (v : Z4) :
    sumAdBd d v ↔ ((d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2) := by
  constructor
  · rintro ⟨a, b, ⟨ha2, ha4⟩, hb, hab⟩
    obtain ⟨hb2, hb4⟩ := (orthAd_iff d b).mp hb
    have hv2 : v.2.1 = a.2.1 + b.2.1 := (congrArg (fun z : Z4 => z.2.1) hab).symm
    have hv4 : v.2.2.2 = a.2.2.2 + b.2.2.2 := (congrArg (fun z : Z4 => z.2.2.2) hab).symm
    refine ⟨⟨a.2.2.1, ?_⟩, ⟨b.1, ?_⟩⟩
    · omega
    · omega
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    refine ⟨(v.1 - k2, (d : Int) * k1, k1, 0),
            (k2, 0, v.2.2.1 - k1, (d : Int) * k2),
            ⟨rfl, rfl⟩,
            (orthAd_iff d _).mpr ⟨rfl, rfl⟩, ?_⟩
    dsimp [z4Add]
    rcases v with ⟨v1, v2, v3, v4⟩
    dsimp at hk1 hk2 ⊢
    refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

private theorem int_mul_dvd_bound (d : Nat) (a b : Nat) (ha : a < d) (hb : b < d)
    (h : (d : Int) ∣ ((a : Int) - (b : Int))) : a = b := by
  rcases h with ⟨k, hk⟩
  if hk0 : k = 0 then
    rw [hk0] at hk
    omega
  else if hkpos : 1 ≤ k then
    have hmul : (d : Int) * 1 ≤ (d : Int) * k :=
      Int.mul_le_mul_of_nonneg_left hkpos (by omega)
    omega
  else
    have hkneg : k ≤ -1 := by omega
    have hmul : (d : Int) * k ≤ (d : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hkneg (by omega)
    omega

private theorem surface_Ad_degree_d_sq (d : Nat) (hd : 0 < d) :
    (∀ v : Z4, sumAdBd d v ↔ ((d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2)) ∧
      (∀ v : Z4, ∃ p : Fin d × Fin d, sumAdBd d (z4Add v (z4Neg (repZ4 d p)))) ∧
      (∀ p q : Fin d × Fin d, sumAdBd d (z4Add (repZ4 d p) (z4Neg (repZ4 d q))) → p = q) := by
  refine ⟨sumAdBd_iff d, ?_, ?_⟩
  · intro v
    have hdne : (d : Int) ≠ 0 := by omega
    have hdpos : (0 : Int) < (d : Int) := by omega
    have h1nn : 0 ≤ v.2.1 % (d : Int) := Int.emod_nonneg v.2.1 hdne
    have h1lt : v.2.1 % (d : Int) < (d : Int) := Int.emod_lt_of_pos v.2.1 hdpos
    have h2nn : 0 ≤ v.2.2.2 % (d : Int) := Int.emod_nonneg v.2.2.2 hdne
    have h2lt : v.2.2.2 % (d : Int) < (d : Int) := Int.emod_lt_of_pos v.2.2.2 hdpos
    let r1 : Fin d := ⟨(v.2.1 % (d : Int)).toNat, by omega⟩
    let r2 : Fin d := ⟨(v.2.2.2 % (d : Int)).toNat, by omega⟩
    refine ⟨(r1, r2), (sumAdBd_iff d _).mpr ⟨?_, ?_⟩⟩
    · refine ⟨v.2.1 / (d : Int), ?_⟩
      dsimp [z4Add, z4Neg, repZ4, r1]
      have hdiv := Int.mul_ediv_add_emod v.2.1 (d : Int)
      omega
    · refine ⟨v.2.2.2 / (d : Int), ?_⟩
      dsimp [z4Add, z4Neg, repZ4, r2]
      have hdiv := Int.mul_ediv_add_emod v.2.2.2 (d : Int)
      omega
  · intro p q h
    obtain ⟨h1, h2⟩ := (sumAdBd_iff d _).mp h
    dsimp [z4Add, z4Neg, repZ4] at h1 h2
    have h1' : (d : Int) ∣ ((p.1.val : Int) - (q.1.val : Int)) := by
      rcases h1 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have h2' : (d : Int) ∣ ((p.2.val : Int) - (q.2.val : Int)) := by
      rcases h2 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hp1 : p.1 = q.1 := Fin.ext (int_mul_dvd_bound d p.1.val q.1.val p.1.isLt q.1.isLt h1')
    have hp2 : p.2 = q.2 := Fin.ext (int_mul_dvd_bound d p.2.val q.2.val p.2.isLt q.2.isLt h2')
    exact Prod.ext hp1 hp2

private theorem nonprincipal_strict_ineq (d : Nat) (hd : 2 ≤ d) :
    (∀ v : Z4, ∃ a b, splitSublatticeA a ∧ orthSplitA d b ∧ z4Add a b = v) ∧
      ¬ ∃ a : Z4, splitSublatticeA a ∧
        ∀ x : Z4, splitSublatticeA x → scaledSymplectic d x a = x.2.1 := by
  refine ⟨?_, ?_⟩
  · intro v
    refine ⟨(v.1, v.2.1, 0, 0), (0, 0, v.2.2.1, v.2.2.2), ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro a ⟨ha3, ha4⟩
      dsimp [scaledSymplectic, stdSymplectic]
      rw [ha3, ha4]
      omega
    · dsimp [z4Add]
      rcases v with ⟨v1, v2, v3, v4⟩
      refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))
  · rintro ⟨a, _, h⟩
    have h1 := h (0, 1, 0, 0) ⟨rfl, rfl⟩
    dsimp [scaledSymplectic, stdSymplectic] at h1
    have hmul : (d : Int) * (-a.1) = 1 := by
      have : (0 * a.2.1 - 1 * a.1) + (0 * a.2.2.2 - 0 * a.2.2.1) = -a.1 := by omega
      rw [this] at h1
      exact h1
    if hpos : 1 ≤ -a.1 then
      have hge : (d : Int) * 1 ≤ (d : Int) * (-a.1) :=
        Int.mul_le_mul_of_nonneg_left hpos (by omega)
      omega
    else if hneg : -a.1 ≤ -1 then
      have hle : (d : Int) * (-a.1) ≤ (d : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hneg (by omega)
      omega
    else
      have h0 : -a.1 = 0 := by omega
      rw [h0] at hmul
      omega

end OMA.S_mo_505913

theorem OMA.solution : type_of% @OMA.S_mo_505913.main :=
  ⟨OMA.S_mo_505913.kerAdd_bijection,
   OMA.S_mo_505913.polarized_lattice_theorem,
   OMA.S_mo_505913.surface_Ad_degree_d_sq,
   OMA.S_mo_505913.nonprincipal_strict_ineq⟩
