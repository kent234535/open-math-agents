import OMAStatements.S_mo_303125

namespace OMA.S_mo_303125

private def e0 : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0

private lemma deligne_decomp (x : Fin 2 → Int) :
    x = fun i => x ⟨0, by omega⟩ * e0 i + x ⟨1, by omega⟩ * deligneTorus.sigma e0 i := by
  funext i
  rcases i with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [e0, deligneTorus]

private lemma deligneHom_eval {n : Nat} {T : RealTorus n} (h : DeligneHom T)
    (x : Fin 2 → Int) (i : Fin n) :
    h.map x i =
      x ⟨0, by omega⟩ * hodgeCochar h i + x ⟨1, by omega⟩ * T.sigma (hodgeCochar h) i := by
  have hx := deligne_decomp x
  conv_lhs => rw [hx]
  rw [h.map_add, h.map_smul, h.map_smul, h.map_sigma]
  rfl

private def deligneHomOfCochar {n : Nat} (T : RealTorus n) (μ : Fin n → Int) : DeligneHom T where
  map x i := x ⟨0, by omega⟩ * μ i + x ⟨1, by omega⟩ * T.sigma μ i
  map_add x y i := by
    dsimp only
    rw [Int.add_mul, Int.add_mul]
    omega
  map_smul c x i := by
    dsimp only
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  map_sigma x i := by
    have hs1 :
        T.sigma (fun j => x ⟨0, by omega⟩ * μ j + x ⟨1, by omega⟩ * T.sigma μ j) i =
        T.sigma (fun j => x ⟨0, by omega⟩ * μ j) i +
        T.sigma (fun j => x ⟨1, by omega⟩ * T.sigma μ j) i :=
      T.sigma_add (fun j => x ⟨0, by omega⟩ * μ j) (fun j => x ⟨1, by omega⟩ * T.sigma μ j) i
    rw [hs1, T.sigma_smul, T.sigma_smul, T.sigma_invol]
    simp only [deligneTorus, Nat.sub_zero, Nat.sub_self]
    omega

private lemma lift_of_cochar {n m : Nat} {T : RealTorus n}
    (pi : RealTorusHom T (anisotropicTorus m))
    (hAd : DeligneHom (anisotropicTorus m))
    (μ : Fin n → Int)
    (hμ : ∀ i : Fin m, pi.map μ i = hodgeCochar hAd i) :
    LiftsHom pi hAd (deligneHomOfCochar T μ) := by
  intro x i
  have hμfun : pi.map μ = hodgeCochar hAd := by
    funext j
    exact hμ j
  have h1 :
      pi.map (fun j => x ⟨0, by omega⟩ * μ j + x ⟨1, by omega⟩ * T.sigma μ j) i =
      pi.map (fun j => x ⟨0, by omega⟩ * μ j) i +
      pi.map (fun j => x ⟨1, by omega⟩ * T.sigma μ j) i :=
    pi.map_add (fun j => x ⟨0, by omega⟩ * μ j) (fun j => x ⟨1, by omega⟩ * T.sigma μ j) i
  dsimp only [deligneHomOfCochar]
  rw [h1, pi.map_smul, pi.map_smul, pi.map_sigma, hμfun]
  exact (deligneHom_eval hAd x i).symm

private lemma part1_lifting_criterion
    (n m : Nat) (T : RealTorus n) (pi : RealTorusHom T (anisotropicTorus m))
    (hAd : DeligneHom (anisotropicTorus m)) (roots : List ((Fin m → Int) → Int)) :
    ((∃ h : DeligneHom T, LiftsHom pi hAd h) ↔
      (∃ μ : Fin n → Int, ∀ i : Fin m, pi.map μ i = hodgeCochar hAd i)) ∧
    (∀ h : DeligneHom T, LiftsHom pi hAd h →
      (∀ i : Fin m, pi.map (weightCochar h) i = 0) ∧
      (∀ α ∈ roots, α (pi.map (hodgeCochar h)) = α (hodgeCochar hAd))) := by
  constructor
  · constructor
    · rintro ⟨h, hlift⟩
      exact ⟨hodgeCochar h, fun i => hlift e0 i⟩
    · rintro ⟨μ, hμ⟩
      exact ⟨deligneHomOfCochar T μ, lift_of_cochar pi hAd μ hμ⟩
  · intro h hlift
    constructor
    · intro i
      have hw : pi.map (weightCochar h) i = hAd.map (fun _ => 1) i := hlift (fun _ => 1) i
      rw [hw, deligneHom_eval hAd (fun _ => 1) i]
      dsimp only [anisotropicTorus]
      omega
    · intro α _
      have heq : pi.map (hodgeCochar h) = hodgeCochar hAd := by
        funext i
        exact hlift e0 i
      rw [heq]

private lemma sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private lemma sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_or_gt_of_ne ha with h | h
  · have hneg : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hneg hneg
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · exact Int.mul_pos h h

private lemma sl2_killing_cartan (X : Fin 3 → Int) :
    killingForm sl2Bracket X (sl2CartanInv X) =
      -(8 * (X ⟨0, by omega⟩ * X ⟨0, by omega⟩) +
        4 * (X ⟨1, by omega⟩ * X ⟨1, by omega⟩) +
        4 * (X ⟨2, by omega⟩ * X ⟨2, by omega⟩)) := by
  unfold killingForm sl2Bracket sl2CartanInv basis3
  simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
    Int.sub_zero, Int.zero_sub, Int.mul_neg, Int.neg_neg, Int.mul_zero, Int.mul_one]
  have h0 : X ⟨0, by omega⟩ * (2 * X ⟨0, by omega⟩) =
      2 * (X ⟨0, by omega⟩ * X ⟨0, by omega⟩) := by
    rw [Int.mul_comm (X ⟨0, by omega⟩) (2 * X ⟨0, by omega⟩), Int.mul_assoc]
  have h1 : X ⟨1, by omega⟩ * (2 * X ⟨1, by omega⟩) =
      2 * (X ⟨1, by omega⟩ * X ⟨1, by omega⟩) := by
    rw [Int.mul_comm (X ⟨1, by omega⟩) (2 * X ⟨1, by omega⟩), Int.mul_assoc]
  have h2 : X ⟨2, by omega⟩ * (2 * X ⟨2, by omega⟩) =
      2 * (X ⟨2, by omega⟩ * X ⟨2, by omega⟩) := by
    rw [Int.mul_comm (X ⟨2, by omega⟩) (2 * X ⟨2, by omega⟩), Int.mul_assoc]
  rw [h0, h1, h2]
  omega

private lemma so3_killing_diag (X : Fin 3 → Int) :
    killingForm so3Bracket X X =
      -(2 * (X ⟨0, by omega⟩ * X ⟨0, by omega⟩) +
        2 * (X ⟨1, by omega⟩ * X ⟨1, by omega⟩) +
        2 * (X ⟨2, by omega⟩ * X ⟨2, by omega⟩)) := by
  unfold killingForm so3Bracket basis3
  simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
    Int.mul_zero, Int.mul_one, Int.sub_zero, Int.zero_sub, Int.mul_neg]
  omega

private lemma part2_pgl2_and_so3 :
    DeligneWeightAxiom a1Roots pgl2ShimuraHom ∧
    IsCartanInvolution3 sl2Bracket sl2CartanInv ∧
    ¬ IsCompactLieAlg3 sl2Bracket ∧
    IsCompactLieAlg3 so3Bracket := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    simp only [a1Roots, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl
    · right; right
      rfl
    · left
      rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro X Y i
      rcases i with ⟨v, hv⟩
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> (simp only [sl2CartanInv]; omega)
    · intro X Y i
      rcases i with ⟨v, hv⟩
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp only [sl2CartanInv, sl2Bracket, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      · simp only [sl2CartanInv, sl2Bracket, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      · simp only [sl2CartanInv, sl2Bracket, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
    · intro X i
      rcases i with ⟨v, hv⟩
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> (simp only [sl2CartanInv]; omega)
    · intro X ⟨i, hi⟩
      rw [sl2_killing_cartan X]
      have h0 : 0 ≤ X ⟨0, by omega⟩ * X ⟨0, by omega⟩ := sq_nonneg_int _
      have h1 : 0 ≤ X ⟨1, by omega⟩ * X ⟨1, by omega⟩ := sq_nonneg_int _
      have h2 : 0 ≤ X ⟨2, by omega⟩ * X ⟨2, by omega⟩ := sq_nonneg_int _
      rcases i with ⟨v, hv⟩
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hp : 0 < X ⟨0, by omega⟩ * X ⟨0, by omega⟩ := sq_pos_of_ne_zero _ hi
        omega
      · have hp : 0 < X ⟨1, by omega⟩ * X ⟨1, by omega⟩ := sq_pos_of_ne_zero _ hi
        omega
      · have hp : 0 < X ⟨2, by omega⟩ * X ⟨2, by omega⟩ := sq_pos_of_ne_zero _ hi
        omega
  · intro hcomp
    have hlt : killingForm sl2Bracket (basis3 ⟨0, by omega⟩) (basis3 ⟨0, by omega⟩) < 0 :=
      hcomp (basis3 ⟨0, by omega⟩) ⟨⟨0, by omega⟩, by decide⟩
    have hval : killingForm sl2Bracket (basis3 ⟨0, by omega⟩) (basis3 ⟨0, by omega⟩) = 8 := by
      decide
    omega
  · intro X ⟨i, hi⟩
    rw [so3_killing_diag X]
    have h0 : 0 ≤ X ⟨0, by omega⟩ * X ⟨0, by omega⟩ := sq_nonneg_int _
    have h1 : 0 ≤ X ⟨1, by omega⟩ * X ⟨1, by omega⟩ := sq_nonneg_int _
    have h2 : 0 ≤ X ⟨2, by omega⟩ * X ⟨2, by omega⟩ := sq_nonneg_int _
    rcases i with ⟨v, hv⟩
    have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hp : 0 < X ⟨0, by omega⟩ * X ⟨0, by omega⟩ := sq_pos_of_ne_zero _ hi
      omega
    · have hp : 0 < X ⟨1, by omega⟩ * X ⟨1, by omega⟩ := sq_pos_of_ne_zero _ hi
      omega
    · have hp : 0 < X ⟨2, by omega⟩ * X ⟨2, by omega⟩ := sq_pos_of_ne_zero _ hi
      omega

private lemma part3_sl2_obstruction :
    (¬ ∃ h : DeligneHom sl2Torus, LiftsHom sl2AdjointProj pgl2ShimuraHom h) ∧
    (∀ h : DeligneHom sl2Torus,
      DeligneWeightAxiom a1Roots (compHom sl2AdjointProj h) →
      ∀ (x : Fin 2 → Int) (i : Fin 1), h.map x i = 0) := by
  constructor
  · rintro ⟨h, hlift⟩
    have h0 := hlift e0 ⟨0, by omega⟩
    dsimp only [sl2AdjointProj, pgl2ShimuraHom, e0] at h0
    omega
  · intro h hwt x i
    have hpos := hwt (fun y => y ⟨0, by omega⟩) (by simp [a1Roots])
    dsimp only [hodgeCochar, compHom, sl2AdjointProj] at hpos
    have hmu0 : h.map (fun k => if k.val = 0 then 1 else 0) ⟨0, by omega⟩ = 0 := by omega
    have hi : i = ⟨0, by omega⟩ := by
      apply Fin.ext
      omega
    rw [hi, deligneHom_eval h x ⟨0, by omega⟩]
    dsimp only [hodgeCochar, sl2Torus, anisotropicTorus]
    rw [hmu0]
    omega

private lemma part4_gl2_realization :
    ∃ h : DeligneHom gl2Torus,
      LiftsHom gl2AdjointProj pgl2ShimuraHom h ∧
      (∀ i : Fin 1, gl2AdjointProj.map (weightCochar h) i = 0) ∧
      (∃ j : Fin 2, weightCochar h j ≠ 0) := by
  let μ : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
  refine ⟨deligneHomOfCochar gl2Torus μ, ?_, ?_, ?_⟩
  · apply lift_of_cochar gl2AdjointProj pgl2ShimuraHom μ
    intro i
    have hi : i = ⟨0, by omega⟩ := by
      apply Fin.ext
      omega
    rw [hi]
    rfl
  · intro i
    have hi : i = ⟨0, by omega⟩ := by
      apply Fin.ext
      omega
    rw [hi]
    rfl
  · exact ⟨⟨0, by omega⟩, by decide⟩

private lemma part5_universal_weil
    (m : Nat) (hAd : DeligneHom (anisotropicTorus m)) :
    ∃ h : DeligneHom (resWeilTorus m), LiftsHom (resWeilProj m) hAd h := by
  let μ : Fin (m + m) → Int := fun i =>
    if h : i.val < m then hodgeCochar hAd ⟨i.val, h⟩ else 0
  refine ⟨deligneHomOfCochar (resWeilTorus m) μ, ?_⟩
  apply lift_of_cochar (resWeilProj m) hAd μ
  intro i
  have h1 : i.val < m := i.isLt
  have h2 : ¬ (i.val + m < m) := by omega
  dsimp only [resWeilProj, μ]
  simp only [h1, h2, ↓reduceDIte, Fin.eta]
  omega

end OMA.S_mo_303125

theorem OMA.solution : type_of% @OMA.S_mo_303125.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_303125.part1_lifting_criterion
  · exact OMA.S_mo_303125.part2_pgl2_and_so3
  · exact OMA.S_mo_303125.part3_sl2_obstruction
  · exact OMA.S_mo_303125.part4_gl2_realization
  · exact OMA.S_mo_303125.part5_universal_weil
