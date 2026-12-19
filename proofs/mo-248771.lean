import OMAStatements.S_mo_248771
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

open OMA.S_mo_248771 Polynomial

private theorem trans_inj {R B : Type} [CommRing R] [CommRing B]
    (f : R →+* B) (u : Bˣ) (hf : Function.Injective f) :
    Function.Injective (trans f u) := by
  intro p q h
  apply Polynomial.map_injective f hf
  have inv (z : B[X]) :
      (z.comp (C (u : B) * X)).comp (C (↑(u⁻¹) : B) * X) = z := by
    rw [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,Units.mul_inv,
      map_one,one_mul,comp_X]
  exact (inv _).symm.trans ((congrArg (fun z : B[X] => z.comp (C (↑(u⁻¹) : B) * X)) h).trans (inv _))

private theorem extend {S R : Type} [CommRing S] [IsDomain S]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (f : S →+* R) (hf : Function.Injective f) (a b : S) (hb : b ≠ 0)
    (hi : IsIntegral S (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b)) :
    ∃ r : R, f b * r = f a := by
  let g := (algebraMap R (FractionRing R)).comp f
  have hg : Function.Injective g := (IsFractionRing.injective R (FractionRing R)).comp hf
  let F : FractionRing S →+* FractionRing R := IsFractionRing.lift hg
  have comm (x : S) : F (algebraMap S (FractionRing S) x) = g x :=
    IsFractionRing.lift_algebraMap hg x
  have hi' := hi.map_of_comp_eq f F (RingHom.ext (fun x => (comm x).symm))
  rw [map_div₀,comm,comm] at hi'
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  refine ⟨r,IsFractionRing.injective R (FractionRing R) ?_⟩
  rw [map_mul,hr]
  change g b * (g a / g b) = g a
  exact mul_div_cancel₀ _ ((map_ne_zero_iff _ hg).mpr hb)

private theorem normalSections {I : Type} [Nonempty I]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] [∀ i, IsIntegrallyClosed (R i)]
    {J : I → I → Type} [∀ i j, Nonempty (J i j)] {B : (i j : I) → J i j → Type}
    [∀ i j e, CommRing (B i j e)] [∀ i j e, IsDomain (B i j e)]
    (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (hs : ∀ i j e, Function.Injective (s i j e))
    (ht : ∀ i j e, Function.Injective (t i j e)) :
    IsDomain (sectionRing s t u) ∧ IsIntegrallyClosed (sectionRing s t u) := by
  let S := sectionRing s t u
  let proj (i : I) : S →+* (R i)[X] := (Pi.evalRingHom (fun j => (R j)[X]) i).comp S.subtype
  have agree (x : S) (i j : I) (e : J i j) :
      trans (s i j e) (u i j e) (proj i x) = mapRingHom (t i j e) (proj j x) :=
    x.property i j e
  have inj (i : I) : Function.Injective (proj i) := by
    intro a b h
    apply Subtype.ext
    funext j
    let e := Classical.arbitrary (J i j)
    apply Polynomial.map_injective _ (ht i j e)
    exact (agree a i j e).symm.trans ((congrArg (trans (s i j e) (u i j e)) h).trans
      (agree b i j e))
  let i₀ := Classical.arbitrary I
  have inst : IsDomain S := (inj i₀).isDomain (proj i₀)
  refine ⟨inst, (isIntegrallyClosed_iff (FractionRing S)).mpr ?_⟩
  intro x hx
  obtain ⟨a,b,hn,rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
  choose p hp using (fun i => extend (proj i) (inj i) a b hb hx)
  have glue : p ∈ S := by
    intro i j e
    have ne : trans (s i j e) (u i j e) (proj i b) ≠ 0 :=
      (map_ne_zero_iff _ (trans_inj _ _ (hs i j e))).mpr ((map_ne_zero_iff _ (inj i)).mpr hb)
    apply mul_left_cancel₀ ne
    rw [← map_mul,hp,agree a,agree b,← map_mul,hp]
  let z : S := ⟨p,glue⟩
  have hz : b * z = a := by
    apply inj i₀
    rw [map_mul]
    exact hp i₀
  refine ⟨z, (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hn)).mpr ?_⟩
  rw [mul_comm,← map_mul,hz]

theorem OMA.solution : type_of% @OMA.S_mo_248771.main := by
  intro I _ _ A K _ _ _ J _ B _ _ s t u hs ht
  have inst (i : I) : IsIntegrallyClosed (integralClosure (A i) (K i)) :=
    IsIntegrallyClosed.of_isIntegrallyClosedIn _ (K i)
  exact normalSections s t u hs ht
