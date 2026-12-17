import OMAStatements.S_mo_178061

open OMA.S_mo_178061

private theorem sumFin_congr :
    ∀ {m : Nat} {f g : Fin m → Int}, (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumFin]
    rw [h 0, sumFin_congr (fun i => h i.succ)]

private theorem sumFin_add :
    ∀ {m : Nat} (f g : Fin m → Int), sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem sumFin_neg :
    ∀ {m : Nat} (f : Fin m → Int), sumFin (fun i => -f i) = -sumFin f
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [sumFin]
    rw [sumFin_neg (fun i => f i.succ)]
    omega

private theorem sumFin_update :
    ∀ {m : Nat} (f : Fin m → Int) (a : Fin m) (v : Int),
      sumFin (fun i => if i = a then v else f i) = sumFin f - f a + v
  | 0, _, a, _ => Fin.elim0 a
  | _ + 1, f, a, v => by
    cases a using Fin.cases with
    | zero =>
      simp only [sumFin, ite_true]
      have htail : sumFin (fun i => if i.succ = 0 then v else f i.succ) =
          sumFin (fun i => f i.succ) :=
        sumFin_congr (fun i => by simp [Fin.succ_ne_zero])
      rw [htail]
      omega
    | succ k =>
      simp only [sumFin, (Fin.succ_ne_zero k).symm, ite_false]
      have htail : sumFin (fun i => if i.succ = k.succ then v else f i.succ) =
          sumFin (fun i => if i = k then v else f i.succ) :=
        sumFin_congr (fun i => by
          by_cases hik : i = k
          · subst hik; simp
          · have hne : i.succ ≠ k.succ := fun h => hik (Fin.succ_inj.mp h)
            simp [hik, hne])
      rw [htail, sumFin_update (fun i => f i.succ) k v]
      omega

private def swap0 {m : Nat} (a x : Fin (m + 1)) : Fin (m + 1) :=
  if x = 0 then a else if x = a then 0 else x

private theorem swap0_invol {m : Nat} (a x : Fin (m + 1)) :
    swap0 a (swap0 a x) = x := by
  simp only [swap0]
  by_cases hx0 : x = 0
  · subst hx0
    by_cases ha0 : a = 0
    · subst ha0; simp
    · simp [ha0]
  · by_cases hxa : x = a
    · subst hxa; simp [hx0]
    · simp [hx0, hxa]

private theorem sumFin_swap0 {m : Nat} (f : Fin (m + 1) → Int) (a : Fin (m + 1)) :
    sumFin (fun x => f (swap0 a x)) = sumFin f := by
  cases a using Fin.cases with
  | zero =>
    refine sumFin_congr (fun x => ?_)
    simp only [swap0]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp [hx0]
  | succ k =>
    simp only [sumFin, swap0, ite_true]
    have htail : sumFin (fun i => f (if i.succ = 0 then k.succ else if i.succ = k.succ then 0 else i.succ)) =
        sumFin (fun i => if i = k then f 0 else f i.succ) := by
      refine sumFin_congr (fun i => ?_)
      simp only [Fin.succ_ne_zero, ite_false]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.succ ≠ k.succ := fun h => hik (Fin.succ_inj.mp h)
        simp [hik, hne]
    rw [htail, sumFin_update (fun i => f i.succ) k (f 0)]
    omega

private theorem sumFin_bij :
    ∀ {m : Nat} (σ τ : Fin m → Fin m),
      (∀ i, σ (τ i) = i) → (∀ i, τ (σ i) = i) →
      ∀ f : Fin m → Int, sumFin (fun i => f (σ i)) = sumFin f
  | 0, _, _, _, _, _ => rfl
  | m + 1, σ, τ, hστ, hτσ, f => by
    let j₀ : Fin (m + 1) := τ 0
    let σ' : Fin (m + 1) → Fin (m + 1) := fun x => σ (swap0 j₀ x)
    let τ' : Fin (m + 1) → Fin (m + 1) := fun y => swap0 j₀ (τ y)
    have hσ'0 : σ' 0 = 0 := by
      simp only [σ', swap0, ite_true, j₀, hστ 0]
    have hτ'0 : τ' 0 = 0 := by
      simp only [τ', j₀, swap0]
      by_cases hj : τ 0 = 0
      · simp [hj]
      · simp [hj]
    have hσ'τ' : ∀ y, σ' (τ' y) = y := fun y => by
      simp only [σ', τ', swap0_invol, hστ]
    have hτ'σ' : ∀ x, τ' (σ' x) = x := fun x => by
      simp only [σ', τ', hτσ, swap0_invol]
    have hσ'ne : ∀ i : Fin m, σ' i.succ ≠ 0 := by
      intro i h0
      have := congrArg τ' h0
      rw [hτ'σ', hτ'0] at this
      exact Fin.succ_ne_zero i this
    have hτ'ne : ∀ i : Fin m, τ' i.succ ≠ 0 := by
      intro i h0
      have := congrArg σ' h0
      rw [hσ'τ', hσ'0] at this
      exact Fin.succ_ne_zero i this
    let σsub : Fin m → Fin m := fun i => (σ' i.succ).pred (hσ'ne i)
    let τsub : Fin m → Fin m := fun i => (τ' i.succ).pred (hτ'ne i)
    have hsub1 : ∀ i, σsub (τsub i) = i := by
      intro i
      apply Fin.succ_inj.mp
      simp only [σsub, τsub, Fin.succ_pred, hσ'τ']
    have hsub2 : ∀ i, τsub (σsub i) = i := by
      intro i
      apply Fin.succ_inj.mp
      simp only [σsub, τsub, Fin.succ_pred, hτ'σ']
    have h1 : sumFin (fun i => f (σ i)) = sumFin (fun i => f (σ' i)) :=
      (sumFin_swap0 (fun i => f (σ i)) j₀).symm
    rw [h1]
    simp only [sumFin, hσ'0]
    have h2 : sumFin (fun i => f (σ' i.succ)) =
        sumFin (fun i => f (σsub i).succ) :=
      sumFin_congr (fun i => by simp only [σsub, Fin.succ_pred])
    rw [h2, sumFin_bij σsub τsub hsub1 hsub2 (fun i => f i.succ)]

private theorem free_invol_even_deg (m : Nat) (σ : Fin m → Fin m) (D : Fin m → Int)
    (hinvol : ∀ i, σ (σ i) = i) (hfree : ∀ i, σ i ≠ i) (hinv : ∀ i, D (σ i) = D i) :
    ∃ k : Int, sumFin D = 2 * k := by
  let halfD : Fin m → Int := fun i => if i.val < (σ i).val then D i else 0
  refine ⟨sumFin halfD, ?_⟩
  have hsplit : ∀ i : Fin m, D i = halfD i + halfD (σ i) := by
    intro i
    simp only [halfD, hinvol i, hinv i]
    have hne : i.val ≠ (σ i).val := fun h => hfree i (Fin.ext h.symm)
    rcases Nat.lt_trichotomy i.val (σ i).val with hlt | heq | hgt
    · have hnot : ¬ (σ i).val < i.val := by omega
      simp [hlt, hnot]
    · exact absurd heq hne
    · have hnot : ¬ i.val < (σ i).val := by omega
      simp [hgt, hnot]
  have hsum : sumFin D = sumFin halfD + sumFin (fun i => halfD (σ i)) := by
    rw [sumFin_congr hsplit, sumFin_add]
  have hperm : sumFin (fun i => halfD (σ i)) = sumFin halfD :=
    sumFin_bij σ σ hinvol hinvol halfD
  omega

private theorem linEquiv_laws (m : Nat) (P : (Fin m → Int) → Prop)
    (h0 : P (fun _ => 0))
    (hadd : ∀ A B, P A → P B → P (divAdd A B))
    (hneg : ∀ A, P A → P (divNeg A))
    (hdeg : ∀ A, P A → sumFin A = 0) :
    (∀ D, LinEquiv P D D) ∧
    (∀ D₁ D₂, LinEquiv P D₁ D₂ → LinEquiv P D₂ D₁) ∧
    (∀ D₁ D₂ D₃, LinEquiv P D₁ D₂ → LinEquiv P D₂ D₃ → LinEquiv P D₁ D₃) ∧
    (∀ D₁ D₂, LinEquiv P D₁ D₂ → sumFin D₁ = sumFin D₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    have heq : divAdd D (divNeg D) = fun _ => 0 := by
      funext i
      simp only [divAdd, divNeg]; omega
    unfold LinEquiv
    rw [heq]
    exact h0
  · intro D₁ D₂ h12
    have heq : divAdd D₂ (divNeg D₁) = divNeg (divAdd D₁ (divNeg D₂)) := by
      funext i
      simp only [divAdd, divNeg]
      omega
    unfold LinEquiv
    rw [heq]
    exact hneg _ h12
  · intro D₁ D₂ D₃ h12 h23
    have heq : divAdd D₁ (divNeg D₃) =
        divAdd (divAdd D₁ (divNeg D₂)) (divAdd D₂ (divNeg D₃)) := by
      funext i
      simp only [divAdd, divNeg]
      omega
    unfold LinEquiv
    rw [heq]
    exact hadd _ _ h12 h23
  · intro D₁ D₂ h12
    have hsum0 : sumFin (divAdd D₁ (divNeg D₂)) = 0 := hdeg _ h12
    have hcalc : sumFin (divAdd D₁ (divNeg D₂)) = sumFin D₁ + -sumFin D₂ := by
      unfold divAdd divNeg
      rw [sumFin_add, sumFin_neg]
    omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hn hn

private theorem conic_witness :
    (∀ x y z : Int, x * x + y * y + z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    ∃ x y z : GaussInt,
      (x ≠ (0, 0) ∨ y ≠ (0, 0) ∨ z ≠ (0, 0)) ∧
      gAdd (gAdd (gMul x x) (gMul y y)) (gMul z z) = (0, 0) ∧
      gAdd (gAdd (gMul (gConj x) (gConj x)) (gMul (gConj y) (gConj y)))
        (gMul (gConj z) (gConj z)) = (0, 0) ∧
      (gConj x, gConj y, gConj z) ≠ (x, y, z) := by
  refine ⟨?_, ⟨(1, 0), (0, 1), (0, 0), Or.inl (by decide), rfl, rfl, by decide⟩⟩
  intro x y z h
  have hx := int_sq_nonneg x
  have hy := int_sq_nonneg y
  have hz := int_sq_nonneg z
  have hx0 : x * x = 0 := by omega
  have hy0 : y * y = 0 := by omega
  have hz0 : z * z = 0 := by omega
  exact ⟨(Int.mul_eq_zero.mp hx0).elim id id,
    (Int.mul_eq_zero.mp hy0).elim id id,
    (Int.mul_eq_zero.mp hz0).elim id id⟩

private theorem grp_mul_inv {G : Type} (gr : Grp G) (a : G) :
    gr.mul a (gr.inv a) = gr.one := by
  have h1 : gr.mul (gr.inv (gr.inv a)) (gr.mul (gr.inv a) a) = gr.mul (gr.inv (gr.inv a)) gr.one :=
    congrArg (gr.mul (gr.inv (gr.inv a))) (gr.inv_mul a)
  rw [← gr.mul_assoc, gr.inv_mul, gr.one_mul] at h1
  have h2 : gr.mul (gr.inv (gr.inv a)) (gr.inv a) = gr.one := gr.inv_mul (gr.inv a)
  have h3 : gr.mul a (gr.inv a) = gr.mul (gr.mul (gr.inv (gr.inv a)) gr.one) (gr.inv a) :=
    congrArg (fun t => gr.mul t (gr.inv a)) h1
  rw [gr.mul_assoc, gr.one_mul, h2] at h3
  exact h3

private theorem grp_mul_one {G : Type} (gr : Grp G) (a : G) :
    gr.mul a gr.one = a := by
  rw [← gr.inv_mul a, ← gr.mul_assoc, grp_mul_inv, gr.one_mul]

private theorem grp_inv_one {G : Type} (gr : Grp G) :
    gr.inv gr.one = gr.one := by
  have h := gr.inv_mul gr.one
  rw [grp_mul_one] at h
  exact h

private theorem abelian_derived1_trivial {G : Type} (gr : Grp G)
    (hcomm : ∀ a b, gr.mul a b = gr.mul b a) (x : G)
    (hx : derivedSeries gr 1 x) : x = gr.one := by
  induction hx with
  | one => rfl
  | @comm a b _ _ =>
    unfold comm
    rw [hcomm a b, gr.mul_assoc b a (gr.inv a), grp_mul_inv, grp_mul_one, grp_mul_inv]
  | mul _ _ ih1 ih2 => rw [ih1, ih2, gr.one_mul]
  | inv _ ih => rw [ih, grp_inv_one]

private theorem s3_derived1_even (x : Bool × Fin 3) (hx : derivedSeries s3Grp 1 x) :
    x.1 = false := by
  induction hx with
  | one => rfl
  | @comm a b _ _ =>
    rcases a with ⟨ba, fa⟩
    rcases b with ⟨bb, fb⟩
    cases ba <;> cases bb <;> rfl
  | mul _ _ ih1 ih2 =>
    rename_i u v _ _
    rcases u with ⟨bu, fu⟩
    rcases v with ⟨bv, fv⟩
    dsimp only at ih1 ih2
    subst ih1; subst ih2; rfl
  | inv _ ih =>
    rename_i u _
    rcases u with ⟨bu, fu⟩
    dsimp only at ih
    subst ih; rfl

private theorem derived_series_laws :
    (∀ {G : Type} (gr : Grp G),
      (∀ a b, gr.mul a b = gr.mul b a) →
      ∀ x, derivedSeries gr 1 x → x = gr.one) ∧
    (∀ x, derivedSeries z2Grp 1 x → x = z2Grp.one) ∧
    (∃ x, derivedSeries s3Grp 1 x ∧ x ≠ s3Grp.one) ∧
    (∀ x, derivedSeries s3Grp 2 x → x = s3Grp.one) := by
  refine ⟨fun gr hcomm x hx => abelian_derived1_trivial gr hcomm x hx, ?_, ?_, ?_⟩
  · intro x hx
    exact abelian_derived1_trivial z2Grp (fun a b => by cases a <;> cases b <;> rfl) x hx
  · refine ⟨comm s3Grp (true, ⟨0, by decide⟩) (false, ⟨1, by decide⟩),
      DerivedStep.comm trivial trivial, by decide⟩
  · intro x hx
    induction hx with
    | one => rfl
    | @comm a b ha hb =>
      have ha' := s3_derived1_even a ha
      have hb' := s3_derived1_even b hb
      rcases a with ⟨ba, fa⟩
      rcases b with ⟨bb, fb⟩
      dsimp only at ha' hb'
      subst ha'; subst hb'
      exact Prod.ext rfl (Fin.ext (by dsimp only [comm, s3Grp]; omega))
    | mul _ _ ih1 ih2 => rw [ih1, ih2, s3Grp.one_mul]
    | inv _ ih => rw [ih, grp_inv_one]

theorem OMA.solution : type_of% @OMA.S_mo_178061.main :=
  ⟨free_invol_even_deg, linEquiv_laws, conic_witness, derived_series_laws⟩
