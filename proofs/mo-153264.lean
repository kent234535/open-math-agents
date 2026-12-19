import OMAStatements.S_mo_153264
open OMA.S_mo_153264 Module

namespace OMA.P_mo_153264
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {o : Twist G}
  {V : Type} [AddCommGroup V] [Module ℂ V] {D : Act G V}

omit [Fintype G] [DecidableEq G] in
private theorem first (g y : G) : theta o g 1 y = 1 := by
  simp [theta,(o.norm g y).2.1,(o.norm _ _).1]

omit [Fintype G] [DecidableEq G] in
private theorem second (g x : G) : theta o g x 1 = 1 := by
  simp [theta,(o.norm _ _).2.2,(o.norm _ _).2.1]

private theorem sumLaw (h : DPR o D) (g x y : G) :
    D g x * move D y = theta o g x y • D g (x*y) := by
  simp [move,Finset.mul_sum,h.2]

private theorem cut (h : DPR o D) (g x : G) : sector D g * move D x = D g x := by
  simpa only [sector,first,one_smul,one_mul] using sumLaw h g 1 x

private theorem slide (h : DPR o D) (g x : G) : move D x * sector D (conjBy g x) = D g x := by
  have eq (a : G) : conjBy g x = conjBy a x ↔ a = g := by
    simp [conjBy,eq_comm]
  simp [move,sector,Finset.sum_mul,h.2,second,eq]

private theorem prod (h : DPR o D) (g a : G) (x : G) (u : V) :
    sector D g (D a x u) = if a = g then D a x u else 0 := by
  change (D g 1 * D a x) u = _
  rw [h.2]
  by_cases e : a = g
  · subst a
    simp [conjBy,first]
  simp [e,conjBy]

private theorem back {P T : G → End ℂ V} (h : Bundle o P T) :
    DPR o (assemble P T) ∧ sector (assemble P T) = P ∧ move (assemble P T) = T := by
  obtain ⟨hp,ort,unit,_,slideT,mul⟩ := h
  refine ⟨⟨by simpa [assemble,unit] using hp,?_⟩,by funext a; simp [sector,assemble,unit],?_⟩
  · intro g x b y
    change P g * T x * (P b * T y) = _
    rw [slideT,← mul_assoc,mul_assoc (T x),ort]
    split
    · rw [← slideT,mul]
      rfl
    simp
  · funext x
    simp only [move,assemble,← Finset.sum_mul,hp,one_mul]

private theorem showInv [FiniteDimensional ℂ V] (h : DPR o D) (x : G) :
    Function.Injective (move D x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have c (g : G) : D g 1 u = 0 := by
    have eq := DFunLike.congr_fun (sumLaw h g x⁻¹ x) u
    simp only [End.mul_apply,hu,map_zero,inv_mul_cancel,LinearMap.smul_apply] at eq
    have ne (a b c : G) : o.w a b c ≠ 0 := by
      intro e
      simpa [e] using o.unit a b c
    exact (smul_eq_zero.mp eq.symm).resolve_left (div_ne_zero (mul_ne_zero (ne _ _ _) (ne _ _ _)) (ne _ _ _))
  have e := DFunLike.congr_fun h.1 u
  simpa [LinearMap.sum_apply,c] using e.symm

end OMA.P_mo_153264
open OMA.P_mo_153264

theorem OMA.solution : type_of% @OMA.S_mo_153264.main := by
  intro K k f d w A B C aa ma fa ab mb ac mc
  refine ⟨?_,fun _ _ h => back h,?_⟩
  · intro D h
    refine ⟨⟨h.1,?_,h.1,?_,?_,?_⟩,funext fun g => funext fun x => cut h g x⟩
    · intro g b
      simp [sector,h.2,first,conjBy]
    · intro x
      exact ⟨showInv h x,LinearMap.injective_iff_surjective.mp (showInv h x)⟩
    · exact fun g x => (cut h g x).trans (slide h g x).symm
    intro g x y
    rw [cut h,cut h,sumLaw h]
  intro D E H hd he hh L
  constructor
  · intro laws
    constructor
    · intro g u v
      simpa [sector,gamma,(w.norm _ _).1,(w.norm _ _).2.2,(w.norm _ _).2.1] using laws g 1 u v
    intro x u v
    have rD (a : K) : sector D a (move D x u) = D a x u := DFunLike.congr_fun (cut hd a x) u
    have rE (b : K) : sector E b (move E x v) = E b x v := DFunLike.congr_fun (cut he b x) v
    simp only [rD,rE]
    simp only [move,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun g _ => laws g x u v
  rintro ⟨gr,tr⟩ g x u v
  have rD (a : K) : sector D a (move D x u) = D a x u := DFunLike.congr_fun (cut hd a x) u
  have rE (b : K) : sector E b (move E x v) = E b x v := DFunLike.congr_fun (cut he b x) v
  rw [← cut hh,End.mul_apply,tr]
  have grade (a b : K) : sector H g (L (D a x u) (E (a⁻¹*b) x v)) =
      if b = g then L (D a x u) (E (a⁻¹*b) x v) else 0 := by
    rw [gr,Finset.sum_eq_single a]
    · by_cases e : b = g <;> simp [prod hd,prod he,e]
    · intro j _ hj
      simp [prod hd,Ne.symm hj]
    simp
  simp only [rD,rE,map_sum,map_smul,grade]
  rw [Finset.sum_eq_single g]
  · simp
  · intro j _ hj
    simp [hj]
  simp
