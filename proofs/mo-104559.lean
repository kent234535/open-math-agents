import OMAStatements.S_mo_104559
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

open OMA.S_mo_104559 Filter Topology

private noncomputable def F (f : Seq) (z : Circle) := ∑' k : ℤ, f k * (z : ℂ) ^ k

private theorem fs {f : Seq} (hf : Summable f) (z : Circle) :
    Summable fun k => f k * (z : ℂ) ^ k := by
  apply Summable.of_norm
  simpa only [norm_mul,norm_zpow,Circle.norm_coe,one_zpow,mul_one] using hf.norm

private theorem fc {f : Seq} (hf : Summable f) : Continuous (F f) := by
  apply continuous_tsum (fun k => continuous_const.mul ((show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).zpow₀ k
    (fun z => Or.inl (Circle.coe_ne_zero z)))) hf.norm
  intro k z
  simp [norm_zpow,Circle.norm_coe]

private def changeVars : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2,p.1-p.2)
  invFun p := (p.2+p.1,p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem doubleSum {f g : Seq} (h : Summable f) (k : Summable g) :
    Summable (fun p : ℤ × ℤ => f p.2 * g (p.1-p.2)) :=
  changeVars.summable_iff.mpr (summable_mul_of_summable_norm h.norm k.norm)

private theorem fm {f g : Seq} (h : Summable f) (k : Summable g) (z : Circle) :
    F (conv f g) z = F f z * F g z := by
  let u := fun n : ℤ => f n * (z : ℂ) ^ n
  let v := fun n : ℤ => g n * (z : ℂ) ^ n
  have hu : Summable u := fs h z
  have hv : Summable v := fs k z
  change _ = (∑' n, u n) * ∑' n, v n
  rw [tsum_mul_tsum_of_summable_norm hu.norm hv.norm,
    ← changeVars.tsum_eq (fun p : ℤ × ℤ => u p.1 * v p.2)]
  change _ = ∑' p : ℤ × ℤ, u p.2 * v (p.1-p.2)
  rw [(doubleSum hu hv).tsum_prod]
  apply tsum_congr
  intro n
  rw [conv, ← tsum_mul_right]
  apply tsum_congr
  intro m
  dsimp [u,v]
  rw [mul_mul_mul_comm (f m) ((z : ℂ)^m) (g (n-m)), ← zpow_add₀ (Circle.coe_ne_zero z), show m + (n-m) = n by omega]

private theorem sd (a : ℤ) : Summable (delta a) := by
  apply summable_of_ne_finset_zero (s := {a})
  intro n hn
  simp [delta, Finset.mem_singleton.not.mp hn]

private theorem fd (a : ℤ) (z : Circle) : F (delta a) z = (z : ℂ)^a := by
  unfold F
  rw [tsum_eq_single a]
  · simp [delta]
  · intro n hn
    simp [delta,hn]

private theorem fsub {f g : Seq} (h : Summable f) (k : Summable g) (z : Circle) :
    F (f-g) z = F f z - F g z := by
  simp only [F,Pi.sub_apply,sub_mul,(fs h z).tsum_sub (fs k z)]

private def point (u : Ultrafilter Circle) : Spec := by
  refine ⟨{f | Summable f ∧ ∀ᶠ z in u, F f z = 0}, ?_⟩
  constructor
  · exact fun _ h => h.1
  · exact ⟨summable_zero,Eventually.of_forall fun z => by simp [F]⟩
  · rintro f ⟨hf,ef⟩ g ⟨hg,eg⟩
    refine ⟨hf.sub hg,?_⟩
    filter_upwards [ef,eg] with z a b
    rw [fsub hf hg,a,b,sub_zero]
  · rintro f ⟨hf,ef⟩ g hg
    refine ⟨⟨(doubleSum hf hg).prod,?_⟩,⟨(doubleSum hg hf).prod,?_⟩⟩
    · filter_upwards [ef] with z a
      rw [fm hf hg,a,zero_mul]
    · filter_upwards [ef] with z a
      rw [fm hg hf,a,mul_zero]
  · intro e
    obtain ⟨z,hz⟩ := e.2.exists
    simp [fd] at hz
  · intro f g hf hg h
    have a : ∀ᶠ z in u, F f z = 0 ∨ F g z = 0 := by
      filter_upwards [h.2] with z b
      rwa [fm hf hg,mul_eq_zero] at b
    exact (Ultrafilter.eventually_or.mp a).imp (fun b => ⟨hf,b⟩) (fun b => ⟨hg,b⟩)

private theorem down (P Q : Spec) (h : P.val ⊆ Q.val) (s : Set Spec)
    (hs : IsOpen s) : Q ∈ s → P ∈ s := by
  change TopologicalSpace.GenerateOpen {t | ∃ f : Seq, Summable f ∧ t = {I : Spec | f ∉ I.val}} s at hs
  induction hs with
  | basic s b =>
    obtain ⟨f,_,rfl⟩ := b
    exact fun hv hp => hv (h hp)
  | univ => exact fun _ => Set.mem_univ _
  | inter s t _ _ hs ht => exact fun hq => ⟨hs hq.1,ht hq.2⟩
  | sUnion S _ ih =>
    intro hq
    obtain ⟨t,ht,hqt⟩ := Set.mem_sUnion.mp hq
    exact Set.mem_sUnion.mpr ⟨t,ht,ih t ht hqt⟩

theorem OMA.solution : type_of% @OMA.S_mo_104559.main := by
  have : NeBot (𝓝[≠] (1 : Circle)) := by
    constructor
    intro h
    have hc : IsClopen ({1} : Set Circle) :=
      ⟨isClosed_singleton,(isOpen_singleton_iff_punctured_nhds _).mpr h⟩
    have hn : (-1 : Circle) ∈ ({1} : Set Circle) := by rw [hc.eq_univ (Set.singleton_nonempty _)]; trivial
    exact Circle.neg_ne_self 1 (Set.mem_singleton_iff.mp hn)
  let u := Ultrafilter.of (𝓝[≠] (1 : Circle))
  have hu : (u : Filter Circle) ≤ 𝓝[≠] 1 := Ultrafilter.of_le _
  let P := point u
  let Q := point (pure (1 : Circle))
  have subset : P.val ⊆ Q.val := by
    rintro f ⟨hf,ef⟩
    refine ⟨hf,?_⟩
    change F f 1 = 0
    exact tendsto_nhds_unique (((fc hf).tendsto 1).mono_left (hu.trans nhdsWithin_le_nhds))
      (tendsto_const_nhds.congr' (show ∀ᶠ z in (u : Filter Circle), (0 : ℂ) = F f z from Eventually.mono ef fun _ he => he.symm))
  have strict : P.val ⊂ Q.val := by
    refine ⟨subset,fun back => ?_⟩
    have d : delta 1 - delta 0 ∈ Q.val := by
      refine ⟨(sd 1).sub (sd 0),?_⟩
      change F _ 1 = 0
      simp [fsub (sd 1) (sd 0),fd]
    have e : ∀ᶠ z in u, F (delta 1 - delta 0) z = 0 := (back d).2
    obtain ⟨z,hz,he⟩ := (e.and (show ∀ᶠ z in (u : Filter Circle), z ≠ (1 : Circle) from hu self_mem_nhdsWithin)).exists
    rw [fsub (sd 1) (sd 0),fd,fd,zpow_one,zpow_zero,sub_eq_zero] at hz
    exact he (Subtype.ext hz)
  refine ⟨inferInstance,fun n => (Set.finite_singleton n).subset ?_,⟨P,Q,strict⟩,?_⟩
  · rintro _ ⟨m,rfl⟩
    simp
  · intro ht
    have hn : Q ≠ P := fun e => strict.2 (by rw [e])
    exact down P Q subset {P}ᶜ isClosed_singleton.isOpen_compl
      (show Q ∉ ({P} : Set Spec) from hn) (Set.mem_singleton _)
