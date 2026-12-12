import OMAStatements.S_mo_440090

open scoped TensorProduct
open OMA.S_mo_440090

namespace OMA.UnitaryDescent

variable {K F A : Type*} [Field K] [Field F] [Ring A]
  [Algebra K F] [Algebra K A]

private theorem tmul_embed (r : F) (a : A) : r ⊗ₜ[K] a = r • embed K F A a := by
  simp [embed, TensorProduct.smul_tmul']

private theorem baseChange_embed (t : A →ₗ[K] A) (a : A) :
    t.baseChange F (embed K F A a) = embed K F A (t a) := by
  simp [embed]

/-- Apply a K-linear functional to the scalar factor. -/
private def contract (f : F →ₗ[K] K) : ScalarExtension K F A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map f LinearMap.id)

private theorem contract_tmul (f : F →ₗ[K] K) (r : F) (a : A) :
    contract f (r ⊗ₜ[K] a) = f r • a := by
  simp [contract]

private theorem contract_embed (f : F →ₗ[K] K) (a : A) :
    contract f (embed K F A a) = f 1 • a :=
  contract_tmul f 1 a

private theorem contract_left (f : F →ₗ[K] K) (a : A) (z : ScalarExtension K F A) :
    contract f (embed K F A a * z) = a * contract f z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    rw [show embed K F A a = 1 ⊗ₜ[K] a from rfl,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [contract_tmul, contract_tmul, mul_smul_comm]
  | add x y hx hy => simp [mul_add, hx, hy]

private theorem contract_right (f : F →ₗ[K] K) (a : A) (z : ScalarExtension K F A) :
    contract f (z * embed K F A a) = contract f z * a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    rw [show embed K F A a = 1 ⊗ₜ[K] a from rfl,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [contract_tmul, contract_tmul, smul_mul_assoc]
  | add x y hx hy => simp [add_mul, hx, hy]

private theorem contract_map (f : F →ₗ[K] K) (t : A →ₗ[K] A) (z : ScalarExtension K F A) :
    contract f (t.baseChange F z) = t (contract f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x => simp [contract_tmul]
  | add x y hx hy => simp [hx, hy]

private theorem functional {r : F} (hr : r ≠ 0) :
    ∃ f : F →ₗ[K] K, f r = 1 := by
  exact (LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule K F) →ₗ[K] K)
    (by simpa using hr) 1).imp (fun _ h => h.2)

private theorem embed_injective : Function.Injective (embed K F A : A → (ScalarExtension K F A)) := by
  obtain ⟨f, hf⟩ := functional (K := K) (one_ne_zero : (1 : F) ≠ 0)
  intro x y h
  simpa [contract_embed, hf] using congrArg (contract f) h

private theorem central_of_embeds (z : ScalarExtension K F A)
    (h : ∀ a : A, z * embed K F A a = embed K F A a * z)
    (x : ScalarExtension K F A) : z * x = x * z := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => rw [tmul_embed, mul_smul_comm, smul_mul_assoc, h]
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]

private theorem reflect_unit (a : A) (u : (ScalarExtension K F A)ˣ) (hu : embed K F A a = u) :
    ∃ v : Aˣ, (v : A) = a := by
  obtain ⟨f, hf⟩ := functional (K := K) (one_ne_zero : (1 : F) ≠ 0)
  have hright : embed K F A a * (↑(u⁻¹) : ScalarExtension K F A) = 1 := by rw [hu, Units.mul_inv]
  have hleft : (↑(u⁻¹) : ScalarExtension K F A) * embed K F A a = 1 := by rw [hu, Units.inv_mul]
  have h₁ := congrArg (contract f) hright
  have h₂ := congrArg (contract f) hleft
  rw [contract_left, ← map_one (embed K F A), contract_embed, hf, one_smul] at h₁
  rw [contract_right, ← map_one (embed K F A), contract_embed, hf, one_smul] at h₂
  exact ⟨⟨a, contract f (↑(u⁻¹) : ScalarExtension K F A), h₁, h₂⟩, rfl⟩

variable {ι : Type*} (b : Module.Basis ι K A)

private theorem coord_embed (a : A) (i : ι) :
    coord b (embed K F A a) i = algebraMap K F (b.repr a i) := by
  change (b.baseChange F).repr (1 ⊗ₜ[K] a) i = _
  simp [Module.Basis.baseChange_repr_tmul, Algebra.smul_def]

private theorem coord_smul (r : F) (x : ScalarExtension K F A) (i : ι) :
    coord b (r • x) i = r * coord b x i := by
  simp [coord]

private theorem rational_point [Fintype ι] (x : ScalarExtension K F A) :
    (∀ i, ∃ c : K, algebraMap K F c = coord b x i) ↔ ∃ a : A, embed K F A a = x := by
  constructor
  · intro h
    classical
    choose c hc using h
    refine ⟨∑ i, c i • b i, ?_⟩
    calc
      embed K F A (∑ i, c i • b i) = ∑ i, coord b x i • b.baseChange F i := by
        simp only [map_sum, map_smul, ← hc, Module.Basis.baseChange_apply,
          IsScalarTower.algebraMap_smul, embed, Algebra.TensorProduct.includeRight_apply]
      _ = x := (b.baseChange F).sum_repr x
  · rintro ⟨a, rfl⟩ i
    exact ⟨b.repr a i, (coord_embed b a i).symm⟩

private theorem repr_contract (f : F →ₗ[K] K) (x : ScalarExtension K F A) (i : ι) :
    b.repr (contract f x) i = f (coord b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [coord]
  | tmul r a =>
    rw [contract_tmul, coord, Module.Basis.baseChange_repr_tmul, map_smul, map_smul]
    exact mul_comm _ _
  | add x y hx hy =>
    simp only [coord, map_add, Finsupp.add_apply] at *
    rw [hx, hy]

private theorem exists_nonzero_coord {x : ScalarExtension K F A} (hx : x ≠ 0) : ∃ i, coord b x i ≠ 0 := by
  by_contra! h
  apply hx
  apply (b.baseChange F).repr.injective
  ext i
  simpa [coord] using h i

variable [Fintype ι]
  (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A)

private theorem descends_iff_matrix (hs : Unitary s) :
    Descends s ↔ ∀ i k, ∃ c : K, algebraMap K F c = coord b (s (embed K F A (b k))) i := by
  constructor
  · rintro ⟨t, _, rfl⟩ i k
    rw [baseChange_embed, coord_embed]
    exact ⟨_, rfl⟩
  · intro h
    classical
    have hcol k := (rational_point b (s (embed K F A (b k)))).mp (fun i => h i k)
    choose y hy using hcol
    let t : A →ₗ[K] A := b.constr K y
    have hst : t.baseChange F = s := by
      apply (b.baseChange F).ext
      intro i
      rw [Module.Basis.baseChange_apply]
      change t.baseChange F (embed K F A (b i)) = s (embed K F A (b i))
      rw [baseChange_embed]
      simpa [t] using hy i
    have hst' (a : A) : s (embed K F A a) = embed K F A (t a) := by
      rw [← hst, baseChange_embed]
    refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, hst⟩
    · apply embed_injective (K := K) (F := F)
      rw [← hst', map_one, hs.1]
    · intro x y
      apply embed_injective (K := K) (F := F)
      rw [← hst', map_mul, hs.2.1, hst', hst', map_mul]
    · intro x
      apply embed_injective (K := K) (F := F)
      rw [← hst', ← hst', hs.2.2.1]
    · intro z hz hfix
      have hz' := central_of_embeds (embed K F A z) (fun a => by
        rw [← map_mul, hz, map_mul])
      obtain ⟨c, hc⟩ := hs.2.2.2 (embed K F A z) hz' (by rw [hst', hfix])
      obtain ⟨f, hf⟩ := functional (K := K) (one_ne_zero : (1 : F) ≠ 0)
      refine ⟨f c, ?_⟩
      have heq := congrArg (contract f) hc
      change contract f (c ⊗ₜ[K] (1 : A)) = contract f (embed K F A z) at heq
      simpa [contract_tmul, contract_embed, hf, Algebra.algebraMap_eq_smul_one] using heq

private theorem cancel_right_unit (u : (ScalarExtension K F A)ˣ) {x y : ScalarExtension K F A}
    (h : x * (u : ScalarExtension K F A) = y * (u : ScalarExtension K F A)) : x = y := by
  simpa only [mul_assoc, Units.mul_inv, mul_one] using
    congrArg (fun z : ScalarExtension K F A => z * (↑(u⁻¹) : ScalarExtension K F A)) h

variable [Nontrivial A]

private theorem unit_ne_zero (u : (ScalarExtension K F A)ˣ) : (u : ScalarExtension K F A) ≠ 0 := by
  intro hu
  have h01 : (0 : ScalarExtension K F A) = 1 := by simpa only [hu, zero_mul] using u.mul_inv
  exact zero_ne_one (embed_injective (F := F) (by simpa only [map_zero, map_one] using h01) :
    (0 : A) = 1)

omit [Nontrivial A] in
private theorem isUnit_scalar_mul (c : Fˣ) (u : (ScalarExtension K F A)ˣ) :
    IsUnit ((c : F) • (u : ScalarExtension K F A)) := by
  rw [Algebra.smul_def]
  exact (c.isUnit.map (algebraMap F (ScalarExtension K F A))).mul u.isUnit

set_option maxHeartbeats 500000 in
include b in
private theorem descends_iff_unit (hs : Unitary s) (t : A →ₗ[K] A) (ht : Unitary t)
    (u : (ScalarExtension K F A)ˣ) (hu : t.baseChange F (u : ScalarExtension K F A) = u)
    (he : ∀ x, s x * (u : ScalarExtension K F A) = (u : ScalarExtension K F A) * t.baseChange F x) :
    Descends s ↔ ∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A) := by
  constructor
  · rintro ⟨d, _, hd⟩
    obtain ⟨i, hi⟩ := exists_nonzero_coord b (unit_ne_zero u)
    obtain ⟨f, hf⟩ := functional (K := K) hi
    let a := contract f (u : ScalarExtension K F A)
    have ha : a ≠ 0 := by
      intro hz
      have h : b.repr a i = 1 := (repr_contract b f u i).trans hf
      simp [hz] at h
    have hat : t a = a := by
      rw [← contract_map, hu]
    have hae (x : A) : d x * a = a * t x := by
      have h := congrArg (contract f) (he (embed K F A x))
      rw [← hd, baseChange_embed, baseChange_embed, contract_left, contract_right] at h
      exact h
    -- Dividing the global intertwiner by the local unit gives a central element.
    let q : ScalarExtension K F A := (↑(u⁻¹) : ScalarExtension K F A) * embed K F A a
    have haq : embed K F A a = (u : ScalarExtension K F A) * q :=
      (u.mul_inv_cancel_left (embed K F A a)).symm
    have hcent : ∀ x : ScalarExtension K F A, q * x = x * q := by
      apply central_of_embeds
      intro x
      let y := t x
      have hy : t y = x := ht.2.2.1 x
      have h₁ : s (embed K F A y) * (u : ScalarExtension K F A) =
          (u : ScalarExtension K F A) * embed K F A x := by
        simpa only [baseChange_embed, hy] using he (embed K F A y)
      have h₂ : s (embed K F A y) * embed K F A a = embed K F A a * embed K F A x := by
        rw [← hd, baseChange_embed, ← map_mul, ← map_mul, hae y, hy]
      have hinv : (↑(u⁻¹) : ScalarExtension K F A) * s (embed K F A y) =
          embed K F A x * (↑(u⁻¹) : ScalarExtension K F A) := by
        apply cancel_right_unit u
        rw [mul_assoc, h₁, Units.inv_mul_cancel_left, mul_assoc, Units.inv_mul, mul_one]
      calc
        q * embed K F A x = (↑(u⁻¹) : ScalarExtension K F A) * (embed K F A a * embed K F A x) := by
          change ((↑(u⁻¹) : ScalarExtension K F A) * embed K F A a) * embed K F A x = _
          rw [mul_assoc]
        _ = (↑(u⁻¹) : ScalarExtension K F A) * (s (embed K F A y) * embed K F A a) := by rw [h₂]
        _ = embed K F A x * q := by
          change _ = embed K F A x * ((↑(u⁻¹) : ScalarExtension K F A) * embed K F A a)
          rw [← mul_assoc, hinv, mul_assoc]
    have huf : s (u : ScalarExtension K F A) = u :=
      cancel_right_unit u (by simpa only [hu] using he (u : ScalarExtension K F A))
    have haf : s (embed K F A a) = embed K F A a := by
      apply cancel_right_unit u
      rw [he, baseChange_embed, hat]
      calc
        (u : ScalarExtension K F A) * embed K F A a =
            (u : ScalarExtension K F A) * ((u : ScalarExtension K F A) * q) :=
          congrArg ((u : ScalarExtension K F A) * ·) haq
        _ = ((u : ScalarExtension K F A) * q) * (u : ScalarExtension K F A) := by
          rw [mul_assoc, hcent (u : ScalarExtension K F A)]
        _ = embed K F A a * (u : ScalarExtension K F A) := by rw [← haq]
    have hqf : s q = q := by
      have h := congrArg s haq
      rw [haf, hs.2.1, huf] at h
      apply cancel_right_unit u
      exact h.symm.trans (haq.trans (hcent (u : ScalarExtension K F A)).symm)
    obtain ⟨c, hc⟩ := hs.2.2.2 q hcent hqf
    have hc0 : c ≠ 0 := by
      intro hz
      have : embed K F A a = 0 := by rw [haq, ← hc, hz, map_zero, mul_zero]
      exact ha (embed_injective (F := F) (this.trans (map_zero (embed K F A)).symm))
    have hscale : embed K F A a = c • (u : ScalarExtension K F A) := by
      rw [haq, ← hc, Algebra.smul_def, Algebra.commutes]
    let C : Fˣ := Units.mk0 c hc0
    obtain ⟨V, hV⟩ := isUnit_scalar_mul (K := K) (A := A) C u
    obtain ⟨v, hv⟩ := reflect_unit a V (hscale.trans hV.symm)
    exact ⟨v, C, by rw [hv]; exact hscale⟩
  · rintro ⟨v, c, hc⟩
    apply (descends_iff_matrix b s hs).mpr
    intro i k
    have h (x : A) : s (embed K F A x) * embed K F A (v : A) =
        embed K F A (v : A) * embed K F A (t x) := by
      rw [hc, mul_smul_comm, smul_mul_assoc]
      exact congrArg (fun z : ScalarExtension K F A => (c : F) • z)
        (by simpa only [baseChange_embed] using he (embed K F A x))
    have hvalue (x : A) : embed K F A ((v : A) * t x * (↑(v⁻¹) : A)) = s (embed K F A x) := by
      rw [map_mul, map_mul, ← h, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    rw [← hvalue, coord_embed]
    exact ⟨_, rfl⟩

private theorem unit_iff_ratios (u : (ScalarExtension K F A)ˣ) :
    (∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A)) ↔
      ∃ p, coord b (u : ScalarExtension K F A) p ≠ 0 ∧ ∀ i, ∃ r : K,
        algebraMap K F r = coord b (u : ScalarExtension K F A) i / coord b (u : ScalarExtension K F A) p := by
  constructor
  · rintro ⟨v, c, hc⟩
    obtain ⟨p, hp⟩ := exists_nonzero_coord b (unit_ne_zero u)
    refine ⟨p, hp, fun i => ⟨b.repr (v : A) i / b.repr (v : A) p, ?_⟩⟩
    have ha (k : ι) : algebraMap K F (b.repr (v : A) k) =
        (c : F) * coord b (u : ScalarExtension K F A) k := by
      rw [← coord_embed, hc, coord_smul]
    rw [map_div₀, ha, ha, mul_div_mul_left _ _ (Units.ne_zero c)]
  · rintro ⟨p, hp, h⟩
    let c : Fˣ := Units.mk0 (coord b (u : ScalarExtension K F A) p)⁻¹ (inv_ne_zero hp)
    have hc i : ∃ r : K, algebraMap K F r = coord b ((c : F) • (u : ScalarExtension K F A)) i := by
      rw [coord_smul]
      simpa [c, div_eq_mul_inv, mul_comm] using h i
    obtain ⟨a, ha⟩ := (rational_point b _).mp hc
    obtain ⟨U, hU⟩ := isUnit_scalar_mul (K := K) (A := A) c u
    obtain ⟨v, hv⟩ := reflect_unit a U (ha.trans hU.symm)
    exact ⟨v, c, by rwa [hv]⟩

end OMA.UnitaryDescent

open OMA.UnitaryDescent in
theorem OMA.solution : type_of% @OMA.S_mo_440090.main := by
  intro K F A _ _ _ _ _ ι _ _ b s hs
  refine ⟨descends_iff_matrix b s hs, ?_⟩
  intro t ht u hu he
  have h := descends_iff_unit b s hs t ht u hu he
  exact ⟨h, h.trans (unit_iff_ratios b u)⟩
