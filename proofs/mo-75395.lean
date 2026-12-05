import OMAStatements.S_mo_75395

/-!
# Proof of Voronoi's bound `2(2^n - 1)` on lattice shortest vectors (`mo-75395`)

Mapping each shortest nonzero lattice vector `x ∈ S` to its coordinate parity
`φ x ∈ (Fin n → ZMod 2)` avoids `0` (else `x = z + z` gives a strictly shorter
nonzero vector `z`), and by the parallelogram law `‖x - y‖² + ‖x + y‖² = 4 λ²`,
any two shortest vectors with the same parity satisfy `x = y` or `x = -y`.
Picking a per-fiber representative yields an injection from `S` into
`{c : Fin n → ZMod 2 // c ≠ 0} × Bool`, proving finiteness and the bound
`2 * (2 ^ n - 1)`.
-/

namespace OMA.P_mo_75395

open scoped Classical

private lemma parity_sub {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} (b : Module.Basis (Fin n) ℤ L) {x y : L}
    (h : (fun i => ((b.repr x i : ℤ) : ZMod 2)) = (fun i => ((b.repr y i : ℤ) : ZMod 2))) :
    ∃ z : L, x - y = z + z := by
  have hdvd : ∀ i : Fin n, (2 : ℤ) ∣ b.repr (x - y) i := by
    intro i
    have hi : ((b.repr x i : ℤ) : ZMod 2) = ((b.repr y i : ℤ) : ZMod 2) := congrFun h i
    have hsub : ((b.repr (x - y) i : ℤ) : ZMod 2) = 0 := by
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, Int.cast_sub, hi, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsub
  let k : Fin n → ℤ := fun i => b.repr (x - y) i / 2
  refine ⟨∑ i : Fin n, k i • b i, ?_⟩
  rw [← b.sum_repr (x - y), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk : k i + k i = b.repr (x - y) i := by
    have hmul : 2 * k i = b.repr (x - y) i := Int.mul_ediv_cancel' (hdvd i)
    omega
  rw [← add_smul, hk]

private lemma solve_main :
    ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (L : Submodule ℤ E) (_b : Module.Basis (Fin n) ℤ L),
      let S := {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖}
      Finite S ∧ Nat.card S ≤ 2 * (2 ^ n - 1) := by
  intro n E _ _ L b S
  let φ : L → (Fin n → ZMod 2) := fun x i => ((b.repr x i : ℤ) : ZMod 2)
  have hφ_ne : ∀ x : S, φ x.1 ≠ 0 := by
    intro x h0
    have hx0 : φ x.1 = φ 0 := by
      rw [h0]
      ext i
      simp [φ]
    rcases parity_sub b hx0 with ⟨z, hz⟩
    rw [sub_zero] at hz
    have hz0 : z ≠ 0 := by
      intro hzeq
      apply x.2.1
      rw [hz, hzeq, add_zero]
    have hxE : (x.1 : E) = (2 : ℝ) • (z : E) := by
      have hsub : (x.1 : E) = (z : E) + (z : E) := by
        exact_mod_cast congrArg (fun u : L => (u : E)) hz
      rw [hsub, two_smul]
    have hnorm_pos : 0 < ‖(z : E)‖ :=
      norm_pos_iff.mpr fun h => hz0 (Subtype.ext h)
    have hle : ‖(x.1 : E)‖ ≤ ‖(z : E)‖ := x.2.2 z hz0
    rw [hxE, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle
    linarith
  have hfiber : ∀ x y : S, φ x.1 = φ y.1 → x.1 = y.1 ∨ x.1 = -y.1 := by
    intro x y hxy
    rcases parity_sub b hxy with ⟨z, hz⟩
    let w : L := z + y.1
    have hw : x.1 + y.1 = w + w := by
      dsimp only [w]
      have h1 : x.1 = y.1 + (z + z) := eq_add_of_sub_eq' hz
      rw [h1]
      abel
    have hzE : (x.1 : E) - (y.1 : E) = (2 : ℝ) • (z : E) := by
      have h1 : (x.1 : E) - (y.1 : E) = (z : E) + (z : E) :=
        congrArg (fun u : L => (u : E)) hz
      rw [h1, two_smul]
    have hwE : (x.1 : E) + (y.1 : E) = (2 : ℝ) • (w : E) := by
      have h1 : (x.1 : E) + (y.1 : E) = (w : E) + (w : E) :=
        congrArg (fun u : L => (u : E)) hw
      rw [h1, two_smul]
    have hlam : ‖(x.1 : E)‖ = ‖(y.1 : E)‖ :=
      le_antisymm (x.2.2 y.1 y.2.1) (y.2.2 x.1 x.2.1)
    have hlam_pos : 0 < ‖(x.1 : E)‖ :=
      norm_pos_iff.mpr fun h => x.2.1 (Subtype.ext h)
    have hpara := parallelogram_law_with_norm ℝ (x.1 : E) (y.1 : E)
    rw [hwE, hzE, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hlam] at hpara
    have hsum_sq : ‖(w : E)‖ ^ 2 + ‖(z : E)‖ ^ 2 = ‖(y.1 : E)‖ ^ 2 := by
      linarith
    by_cases hz0 : z = 0
    · left
      rw [hz0, add_zero] at hz
      exact sub_eq_zero.mp hz
    · by_cases hw0 : w = 0
      · right
        rw [hw0, add_zero] at hw
        exact eq_neg_of_add_eq_zero_left hw
      · have hle_z : ‖(y.1 : E)‖ ≤ ‖(z : E)‖ := y.2.2 z hz0
        have hle_w : ‖(y.1 : E)‖ ≤ ‖(w : E)‖ := y.2.2 w hw0
        have hy_pos : 0 < ‖(y.1 : E)‖ := hlam ▸ hlam_pos
        have hsq_z : ‖(y.1 : E)‖ ^ 2 ≤ ‖(z : E)‖ ^ 2 := by nlinarith
        have hsq_w : ‖(y.1 : E)‖ ^ 2 ≤ ‖(w : E)‖ ^ 2 := by nlinarith
        nlinarith
  let rep : (Fin n → ZMod 2) → L := fun c =>
    if hc : ∃ z : S, φ z.1 = c then (Classical.choose hc).1 else 0
  let ψ : S → {c : Fin n → ZMod 2 // c ≠ 0} × Bool := fun x =>
    (⟨φ x.1, hφ_ne x⟩, decide (x.1 = rep (φ x.1)))
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hfst : φ x.1 = φ y.1 := congrArg (fun p => p.1.1) hxy
    have hsnd : decide (x.1 = rep (φ x.1)) = decide (y.1 = rep (φ y.1)) :=
      congrArg Prod.snd hxy
    have hmemx : ∃ z : S, φ z.1 = φ x.1 := ⟨x, rfl⟩
    let z : S := Classical.choose hmemx
    have hz_eq : φ z.1 = φ x.1 := Classical.choose_spec hmemx
    have hrep_x : rep (φ x.1) = z.1 := by
      dsimp only [rep]
      rw [dif_pos hmemx]
    have hrep_y : rep (φ y.1) = z.1 := by
      rw [← hfst]
      exact hrep_x
    have hx_opts := hfiber x z hz_eq.symm
    have hy_opts := hfiber y z (hfst.symm.trans hz_eq.symm)
    rw [hrep_x, hrep_y] at hsnd
    by_cases hxz : x.1 = z.1
    · have hyz : y.1 = z.1 := by
        have hd : decide (y.1 = z.1) = true := by simpa [hxz] using hsnd.symm
        exact of_decide_eq_true hd
      exact Subtype.ext (hxz.trans hyz.symm)
    · have hyz : y.1 ≠ z.1 := by
        have hd : decide (y.1 = z.1) = false := by simpa [hxz] using hsnd.symm
        exact of_decide_eq_false hd
      have hxneg : x.1 = -z.1 := hx_opts.resolve_left hxz
      have hyneg : y.1 = -z.1 := hy_opts.resolve_left hyz
      exact Subtype.ext (hxneg.trans hyneg.symm)
  have hfinS : Finite S := Finite.of_injective ψ hψ_inj
  refine ⟨hfinS, ?_⟩
  let : Fintype S := Fintype.ofFinite S
  have hcard_le : Fintype.card S ≤ Fintype.card ({c : Fin n → ZMod 2 // c ≠ 0} × Bool) :=
    Fintype.card_le_of_injective ψ hψ_inj
  have hcard_ne : Fintype.card {c : Fin n → ZMod 2 // c ≠ 0} = 2 ^ n - 1 := by
    have hsum : Fintype.card {c : Fin n → ZMod 2 // c ≠ 0} +
        Fintype.card {c : Fin n → ZMod 2 // ¬ c ≠ 0} =
        Fintype.card (Fin n → ZMod 2) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl (fun c : Fin n → ZMod 2 => c ≠ 0))
    have hzero : Fintype.card {c : Fin n → ZMod 2 // ¬ c ≠ 0} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨0, not_not.mpr rfl⟩, ?_⟩
      rintro ⟨c, hc⟩
      exact Subtype.ext (not_not.mp hc)
    have htot : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega
  have hcard_target :
      Fintype.card ({c : Fin n → ZMod 2 // c ≠ 0} × Bool) = 2 * (2 ^ n - 1) := by
    rw [Fintype.card_prod, hcard_ne, Fintype.card_bool, mul_comm]
  rw [Nat.card_eq_fintype_card]
  exact hcard_le.trans_eq hcard_target

end OMA.P_mo_75395

theorem OMA.solution : type_of% @OMA.S_mo_75395.main :=
  OMA.P_mo_75395.solve_main
