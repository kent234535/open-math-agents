import OMAStatements.S_mo_261335
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_261335
open Filter Polynomial

private abbrev Idx (m : ℕ) :=
  (Σ i : Fin (m/2 + 1), Fin (m - 2*i.val + 1)) × Fin (m+1)
private def exponent {m : ℕ} (a : Idx m) : Exponent :=
  (a.1.1.val, a.1.2.val, a.2.val)
private theorem valid {m : ℕ} (a : Idx m) (c : Chart) :
    allowed m c (exponent a) := by
  rcases a with ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,⟨k,hk⟩⟩
  change j < m - 2*i + 1 at hj
  change i < m/2+1 at hi
  simp only [exponent, allowed]
  split_ifs <;> omega

private theorem lattice (m : ℕ) :
    Nonempty (Idx m ≃ {v : Exponent // ∀ c, allowed m c v}) := by
  let f : Idx m → {v : Exponent // ∀ c, allowed m c v} := fun a => ⟨exponent a, valid a⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨⟨⟨i,_⟩,⟨j,_⟩⟩,⟨k,_⟩⟩ ⟨⟨⟨a,_⟩,⟨b,_⟩⟩,⟨c,_⟩⟩ e
    have t := congrArg Subtype.val e
    simp only [f, exponent, Prod.mk.injEq, Nat.cast_inj] at t
    obtain ⟨rfl,rfl,rfl⟩ := t
    rfl
  · rintro ⟨⟨x,y,z⟩,hv⟩
    have hn := hv (false,false,false)
    have hp := hv (true,true,true)
    simp [allowed] at hn hp
    refine ⟨(⟨⟨x.toNat, by omega⟩, ⟨y.toNat, by simp only; omega⟩⟩, ⟨z.toNat, by omega⟩), ?_⟩
    apply Subtype.ext
    simp only [f,exponent,Prod.mk.injEq]
    omega

private theorem dimension (K : Type) [Field K] (m : ℕ) :
    h K m = (∑ i : Fin (m/2 + 1), (m - 2*i.val + 1)) * (m+1) := by
  classical
  obtain ⟨e⟩ := lattice m
  let c₀ : Chart := (false,false,false)
  let F : sections K m →ₗ[K] (Idx m → K) :=
    { toFun := fun f i => f.val c₀ (e i).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective F := by
    constructor
    · intro f g hfg
      apply Subtype.ext
      funext c v
      rw [f.property.2 c c₀, g.property.2 c c₀]
      by_cases hv : ∀ d, allowed m d v
      · obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
        have hh : f.val c₀ (e i).val = g.val c₀ (e i).val := congrFun hfg i
        rw [hi] at hh
        exact hh
      · obtain ⟨d,hd⟩ := not_forall.mp hv
        rw [f.property.2 c₀ d, g.property.2 c₀ d, f.property.1 d v hd, g.property.1 d v hd]
    · intro g
      let a : Chart → Exponent → K := fun _ v =>
        if hv : ∀ c, allowed m c v then g (e.symm ⟨v,hv⟩) else 0
      have ha : a ∈ sections K m :=
        ⟨fun c v hv => dif_neg (fun h => hv (h c)), fun _ _ _ => rfl⟩
      refine ⟨⟨a,ha⟩, ?_⟩
      funext i
      change a c₀ (e i).val = g i
      simp [a, (e i).property]
  unfold h
  rw [(LinearEquiv.ofBijective F bij).finrank_eq, Module.finrank_pi]
  simp [Idx,Fintype.card_sigma]

private def cnt (m : ℕ) := ∑ i : Fin (m/2 + 1), (m - 2*i.val + 1)
private theorem count (m : ℕ) : 4 * cnt m + m%2 = (m+2)^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      have step : cnt (n+2) = (n+3) + cnt n := by
        unfold cnt
        rw [show (n+2)/2 = n/2+1 by omega, Fin.sum_univ_succ]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.val_succ]
        omega
      rw [step,show (n+2)%2 = n%2 by omega]
      nlinarith [ih n (by omega)]

end OMA.S_mo_261335
open OMA.S_mo_261335 Filter Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_261335.main := by
  intro K _
  have exactdim (m : ℕ) : 4 * h K m = ((m+2)^2 - m%2)*(m+1) := by
    rw [dimension, ← mul_assoc]
    change (4 * cnt m) * _ = _
    rw [show 4 * cnt m = (m+2)^2 - m%2 by have := count m; omega]
  refine ⟨exactdim, ?_⟩
  intro P B
  by_contra! hB
  let Q : Polynomial ℝ := C 4 * P - (X+ C 2)^2 * (X+1)
  have bound (m : ℕ) : |Q.eval (m:ℝ) + (m%2:ℕ) * ((m:ℝ)+1)| ≤ 4 * B := by
    have aux : 4 * (h K m:ℝ) = (((m:ℝ)+2)^2 - (m%2:ℕ)) * ((m:ℝ)+1) := by
      have hh := exactdim m
      have le : m%2 ≤ (m+2)^2 := by have := count m; omega
      exact_mod_cast hh
    have hb := abs_le.mp (hB m)
    simp only [Q,eval_sub,eval_mul,eval_C,eval_add,eval_X,eval_one,eval_pow]
    apply abs_le.mpr
    constructor <;> linarith
  have le : Q.degree ≤ 0 := by
    by_contra! hd
    have ht : Tendsto (fun n : ℕ => ‖((2*n : ℕ) : ℝ)‖) atTop atTop := by
      have hn : Tendsto (fun n : ℕ => ((2*n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
      simpa only [Real.norm_eq_abs, Nat.abs_cast] using hn
    obtain ⟨n,hn⟩ := ((Q.tendsto_norm_atTop hd ht).eventually (eventually_gt_atTop (4*B))).exists
    have hb := bound (2*n)
    simp only [show 2*n%2 = 0 by omega, Nat.cast_zero, zero_mul, add_zero] at hb
    exact (not_lt_of_ge hb) (by simpa only [Real.norm_eq_abs] using hn)
  obtain ⟨n,hn⟩ := exists_nat_gt (4*B + |Q.coeff 0|)
  have hb := bound (2*n+1)
  rw [show (2*n+1)%2 = 1 by omega, Nat.cast_one, one_mul, eq_C_of_degree_le_zero le,
    eval_C, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hb
  linarith [(abs_le.mp hb).2, neg_le_abs (Q.coeff 0),Nat.cast_nonneg (α:=ℝ) n]
