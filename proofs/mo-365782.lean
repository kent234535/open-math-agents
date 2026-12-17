import OMAStatements.S_mo_365782
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Order.Zorn

namespace OMA.P_mo_365782

open Polynomial OMA.S_mo_365782

universe u

/-! ### Part 1: Étale collapse of μ_p on reduced rings vs. fppf non-triviality on k[ε]/(ε²) -/

private lemma reduced_pow_p_eq_one (p : ℕ) [Fact (Nat.Prime p)]
    (R : Type u) [CommRing R] [IsReduced R] [CharP R p] (u : Rˣ) (hu : u ^ p = 1) : u = 1 := by
  have h1 : ((u : R) - 1) ^ p = 0 := by
    rw [sub_pow_char, ← Units.val_pow_eq_pow_val, hu, Units.val_one, one_pow, sub_self]
  have h2 : (u : R) - 1 = 0 := IsReduced.eq_zero _ ⟨p, h1⟩
  exact Units.ext (sub_eq_zero.1 h2)

private lemma powPGroupHom_injective (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] : Function.Injective (powPGroupHom k p) := by
  intro u v huv
  have h : (u * v⁻¹) ^ p = 1 := by
    rw [mul_pow, inv_pow]
    change powPGroupHom k p u * (powPGroupHom k p v)⁻¹ = 1
    rw [huv, mul_inv_cancel]
  exact eq_of_mul_inv_eq_one (reduced_pow_p_eq_one p k (u * v⁻¹) h)

private lemma dualNumber_mul_eps (k : Type u) [CommRing k] (a b : k) :
    (1 + a • DualNumber.eps : DualNumber k) * (1 + b • DualNumber.eps) =
      1 + (a + b) • DualNumber.eps := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
    smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero, add_zero, add_assoc, ← add_smul]

private lemma dualNumber_one_add_smul_eps_pow (k : Type u) [CommRing k] (a : k) :
    ∀ n : ℕ, (1 + a • DualNumber.eps : DualNumber k) ^ n = 1 + ((n : k) * a) • DualNumber.eps
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, dualNumber_one_add_smul_eps_pow k a n, dualNumber_mul_eps,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma dualNumber_muP_embedding (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] :
    ∃ f : Multiplicative k →* (DualNumber k)ˣ,
      Function.Injective f ∧ ∀ c : Multiplicative k, f c ^ p = 1 := by
  let mkUnit : k → (DualNumber k)ˣ := fun a =>
    { val := 1 + a • DualNumber.eps
      inv := 1 + (-a) • DualNumber.eps
      val_inv := by rw [dualNumber_mul_eps, add_neg_cancel, zero_smul, add_zero]
      inv_val := by rw [dualNumber_mul_eps, neg_add_cancel, zero_smul, add_zero] }
  let f : Multiplicative k →* (DualNumber k)ˣ :=
    { toFun := fun c => mkUnit (Multiplicative.toAdd c)
      map_one' := by
        apply Units.ext
        simp [mkUnit]
      map_mul' := fun x y => by
        apply Units.ext
        exact (dualNumber_mul_eps k (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm }
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    have hval : (f x : DualNumber k) = (f y : DualNumber k) := congrArg Units.val hxy
    have hsnd := congrArg TrivSqZeroExt.snd hval
    have hx : TrivSqZeroExt.snd (f x : DualNumber k) = Multiplicative.toAdd x := by
      change TrivSqZeroExt.snd (1 + Multiplicative.toAdd x • DualNumber.eps : DualNumber k) = _
      rw [← DualNumber.inr_eq_smul_eps]
      simp
    have hy : TrivSqZeroExt.snd (f y : DualNumber k) = Multiplicative.toAdd y := by
      change TrivSqZeroExt.snd (1 + Multiplicative.toAdd y • DualNumber.eps : DualNumber k) = _
      rw [← DualNumber.inr_eq_smul_eps]
      simp
    rw [hx, hy] at hsnd
    exact Multiplicative.toAdd.injective hsnd
  · intro c
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change (1 + Multiplicative.toAdd c • DualNumber.eps : DualNumber k) ^ p = 1
    rw [dualNumber_one_add_smul_eps_pow, CharP.cast_eq_zero k p, zero_mul, zero_smul, add_zero]

/-! ### Part 2: Faithfully flat Kummer covers, irreducibility, torsor classification & perfection -/

private lemma kummerPoly_monic (p : ℕ) [Fact (Nat.Prime p)] (k : Type u) [Field k] (a : kˣ) :
    (kummerPoly k p a).Monic := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  unfold kummerPoly
  exact Polynomial.monic_X_pow_sub_C (a : k) (Nat.ne_of_gt hp)

private lemma kummerPoly_natDegree (p : ℕ) [Fact (Nat.Prime p)] (k : Type u) [Field k] (a : kˣ) :
    (kummerPoly k p a).natDegree = p := by
  unfold kummerPoly
  exact Polynomial.natDegree_X_pow_sub_C

private lemma kummer_cover_finrank_and_root (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] (a : kˣ) :
    Module.finrank k (AdjoinRoot (kummerPoly k p a)) = p ∧
    (AdjoinRoot.root (kummerPoly k p a)) ^ p =
      algebraMap k (AdjoinRoot (kummerPoly k p a)) (a : k) := by
  have hmon : (kummerPoly k p a).Monic := kummerPoly_monic p k a
  have hdeg : (kummerPoly k p a).natDegree = p := kummerPoly_natDegree p k a
  refine ⟨?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  · have hroot := AdjoinRoot.eval₂_root (kummerPoly k p a)
    unfold kummerPoly at hroot
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at hroot
    rw [AdjoinRoot.algebraMap_eq]
    exact sub_eq_zero.1 hroot

private lemma coeff_X_sub_C_pow_pred {L : Type*} [Field L] (α : L) :
    ∀ m : ℕ, 0 < m → ((Polynomial.X - Polynomial.C α) ^ m).coeff (m - 1) = -(m : L) * α
  | 0, hm => (Nat.lt_irrefl 0 hm).elim
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := coeff_X_sub_C_pow_pred α (m + 1) (Nat.succ_pos m)
    rw [pow_succ]
    change (((Polynomial.X - Polynomial.C α) ^ (m + 1)) * (Polynomial.X - Polynomial.C α)).coeff (m + 1) = _
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have hlead : ((Polynomial.X - Polynomial.C α) ^ (m + 1)).coeff (m + 1) = 1 := by
      have hm1 : ((Polynomial.X - Polynomial.C α) ^ (m + 1)).Monic :=
        (Polynomial.monic_X_sub_C α).pow (m + 1)
      have hd : ((Polynomial.X - Polynomial.C α) ^ (m + 1)).natDegree = m + 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hlc : ((Polynomial.X - Polynomial.C α) ^ (m + 1)).leadingCoeff = 1 := hm1.leadingCoeff
      rw [Polynomial.leadingCoeff, hd] at hlc
      exact hlc
    rw [hlead, one_mul]
    simp only [Nat.add_sub_cancel] at ih
    rw [ih]
    push_cast
    ring

private lemma charP_of_injective_ringHom {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Injective f) (p : ℕ) [CharP A p] : CharP B p :=
  ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff A p n]
    constructor
    · intro h
      apply hf
      rw [map_natCast, map_zero]
      exact h
    · intro h
      rw [← map_natCast f n, h, map_zero]⟩

private lemma charP_of_injective_ringHom_rev {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Injective f) (p : ℕ) [CharP B p] : CharP A p :=
  ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff B p n]
    constructor
    · intro h
      rw [← map_natCast f n, h, map_zero]
    · intro h
      apply hf
      rw [map_natCast, map_zero]
      exact h⟩

private lemma irreducible_X_pow_sub_C_iff_not_pow_p (p : ℕ) [Fact (Nat.Prime p)]
    (F : Type u) [Field F] [CharP F p] (c : F) :
    Irreducible (Polynomial.X ^ p - Polynomial.C c) ↔ ∀ b : F, b ^ p ≠ c := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hdeg_f : (Polynomial.X ^ p - Polynomial.C c : Polynomial F).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_C
  have hmon_f : (Polynomial.X ^ p - Polynomial.C c : Polynomial F).Monic :=
    Polynomial.monic_X_pow_sub_C c (Nat.ne_of_gt hp_pos)
  constructor
  · intro hirr b hb
    have hfac : (Polynomial.X ^ p - Polynomial.C c : Polynomial F) =
        (Polynomial.X - Polynomial.C b) ^ p := by
      rw [sub_pow_char, ← Polynomial.C_pow, hb]
    have hmul : (Polynomial.X ^ p - Polynomial.C c : Polynomial F) =
        (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C b) ^ (p - 1) := by
      rw [hfac, ← pow_succ', Nat.sub_add_cancel hp_pos]
    rcases hirr.isUnit_or_isUnit hmul with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at h0
      exact one_ne_zero h0
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h0
      have hp2 : 2 ≤ p := hp_prime.two_le
      omega
  · intro hnotpow
    have hne_unit : ¬ IsUnit (Polynomial.X ^ p - Polynomial.C c : Polynomial F) := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hdeg_f] at h0
      exact Nat.ne_of_gt hp_pos h0
    refine ⟨hne_unit, ?_⟩
    intro g h hgh
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hg_nu, hh_nu⟩
    have hg0 : g ≠ 0 := by
      intro hg0
      rw [hg0, zero_mul] at hgh
      exact hmon_f.ne_zero hgh
    have hh0 : h ≠ 0 := by
      intro hh0
      rw [hh0, mul_zero] at hgh
      exact hmon_f.ne_zero hgh
    have hg_deg_pos : 0 < g.natDegree := by
      by_contra hle
      have h0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos hle
      exact hg_nu (Polynomial.isUnit_iff_degree_eq_zero.2
        (Polynomial.degree_eq_natDegree hg0 ▸ by simp [h0]))
    have hh_deg_pos : 0 < h.natDegree := by
      by_contra hle
      have h0 : h.natDegree = 0 := Nat.eq_zero_of_not_pos hle
      exact hh_nu (Polynomial.isUnit_iff_degree_eq_zero.2
        (Polynomial.degree_eq_natDegree hh0 ▸ by simp [h0]))
    have hdeg_sum : g.natDegree + h.natDegree = p := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg_f]
    have hg_lt_p : g.natDegree < p := by omega
    -- Normalize g to a monic factor g₁
    let g₁ : Polynomial F := Polynomial.C g.leadingCoeff⁻¹ * g
    have hg₁_monic : g₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 hg0)]
    have hg₁_deg : g₁.natDegree = g.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hg0))]
    have hg₁_dvd : g₁ ∣ Polynomial.X ^ p - Polynomial.C c := by
      refine ⟨Polynomial.C g.leadingCoeff * h, ?_⟩
      calc Polynomial.X ^ p - Polynomial.C c = g * h := hgh
        _ = (Polynomial.C g.leadingCoeff⁻¹ * g) * (Polynomial.C g.leadingCoeff * h) := by
            rw [← mul_assoc, mul_comm (Polynomial.C g.leadingCoeff⁻¹ * g) (Polynomial.C g.leadingCoeff),
              ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 hg0),
              Polynomial.C_1, one_mul]
    -- Build a field extension L of F containing a p-th root α of c
    let R := AdjoinRoot (Polynomial.X ^ p - Polynomial.C c : Polynomial F)
    have hR_finrank : Module.finrank F R = p := by
      rw [(AdjoinRoot.powerBasis hmon_f.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg_f]
    have : Nontrivial R := Module.nontrivial_of_finrank_pos (by rw [hR_finrank]; exact hp_pos)
    obtain ⟨m, hm_max, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
    have : Ideal.IsMaximal m := hm_max
    let L := R ⧸ m
    let _ : Field L := Ideal.Quotient.field m
    let φ : F →+* L := (Ideal.Quotient.mk m).comp (AdjoinRoot.of _)
    have hφ_inj : Function.Injective φ := φ.injective
    let α : L := Ideal.Quotient.mk m (AdjoinRoot.root _)
    have hα_pow : α ^ p = φ c := by
      have hroot := AdjoinRoot.eval₂_root (Polynomial.X ^ p - Polynomial.C c : Polynomial F)
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at hroot
      have hroot' : (AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C c)) ^ p =
          AdjoinRoot.of _ c := sub_eq_zero.1 hroot
      calc α ^ p = Ideal.Quotient.mk m ((AdjoinRoot.root _) ^ p) := by rw [map_pow]
        _ = φ c := by rw [hroot']; rfl
    have : CharP L p := charP_of_injective_ringHom φ hφ_inj p
    have hg₁_map_dvd : g₁.map φ ∣ (Polynomial.X - Polynomial.C α) ^ p := by
      have hmap : (Polynomial.X ^ p - Polynomial.C c).map φ = (Polynomial.X - Polynomial.C α) ^ p := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          sub_pow_char, ← Polynomial.C_pow, hα_pow]
      rw [← hmap]
      exact Polynomial.map_dvd φ hg₁_dvd
    have hprime : Prime (Polynomial.X - Polynomial.C α : Polynomial L) :=
      (Polynomial.irreducible_X_sub_C α).prime
    obtain ⟨i, _, hassoc⟩ := (dvd_prime_pow hprime p).1 hg₁_map_dvd
    obtain ⟨u, hu⟩ := hassoc.symm
    have hg₁_map_monic : (g₁.map φ).Monic := hg₁_monic.map φ
    have hpow_monic : ((Polynomial.X - Polynomial.C α) ^ i).Monic :=
      (Polynomial.monic_X_sub_C α).pow i
    have hu_eq_one : (u : Polynomial L) = 1 := by
      have hu_deg : (u : Polynomial L).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hu_eq_C : (u : Polynomial L) = Polynomial.C ((u : Polynomial L).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      have hlc : (g₁.map φ).leadingCoeff =
          ((Polynomial.X - Polynomial.C α) ^ i).leadingCoeff * (u : Polynomial L).leadingCoeff := by
        rw [← hu, Polynomial.leadingCoeff_mul]
      rw [hg₁_map_monic.leadingCoeff, hpow_monic.leadingCoeff, one_mul] at hlc
      rw [hu_eq_C]
      rw [hu_eq_C, Polynomial.leadingCoeff_C] at hlc
      rw [← hlc, Polynomial.C_1]
    have hg₁_eq : g₁.map φ = (Polynomial.X - Polynomial.C α) ^ i := by
      rw [← hu, hu_eq_one, mul_one]
    have hi_eq : i = g.natDegree := by
      have h1 : (g₁.map φ).natDegree = g.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, hg₁_deg]
      have h2 : ((Polynomial.X - Polynomial.C α) ^ i).natDegree = i := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [← h2, ← hg₁_eq, h1]
    rw [hi_eq] at hg₁_eq
    have hcoeff := congrArg (fun q : Polynomial L => q.coeff (g.natDegree - 1)) hg₁_eq
    rw [Polynomial.coeff_map, coeff_X_sub_C_pow_pred α g.natDegree hg_deg_pos] at hcoeff
    have hm_ne_zero : (g.natDegree : F) ≠ 0 := by
      intro hm0
      have hdvd : p ∣ g.natDegree := (CharP.cast_eq_zero_iff F p g.natDegree).1 hm0
      have hle : p ≤ g.natDegree := Nat.le_of_dvd hg_deg_pos hdvd
      omega
    let b : F := -((g.natDegree : F)⁻¹ * g₁.coeff (g.natDegree - 1))
    have hφb : φ b = α := by
      have hm_ne_L : (g.natDegree : L) ≠ 0 := by
        have : φ (g.natDegree : F) ≠ 0 := by
          intro h0
          exact hm_ne_zero (hφ_inj (by rw [h0, map_zero]))
        simpa [map_natCast] using this
      calc φ b = -((g.natDegree : L)⁻¹ * φ (g₁.coeff (g.natDegree - 1))) := by
            simp [b, map_neg, map_mul, map_inv₀, map_natCast]
        _ = -((g.natDegree : L)⁻¹ * (-(g.natDegree : L) * α)) := by rw [hcoeff]
        _ = α := by
            rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hm_ne_L, one_mul]
    have hbp : b ^ p = c := by
      apply hφ_inj
      rw [map_pow, hφb, hα_pow]
    exact hnotpow b hbp

private lemma irreducible_kummerPoly_iff (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] (a : kˣ) :
    Irreducible (kummerPoly k p a) ↔ a ∉ (powPGroupHom k p).range := by
  unfold kummerPoly
  rw [irreducible_X_pow_sub_C_iff_not_pow_p p k (a : k)]
  constructor
  · intro h ha
    rcases ha with ⟨b, hb⟩
    exact h (b : k) (by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hb)
  · intro h b hb
    have hb0 : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow (Nat.ne_of_gt (Fact.out : Nat.Prime p).pos)] at hb
      exact a.ne_zero hb.symm
    exact h ⟨Units.mk0 b hb0, Units.ext (by simpa [powPGroupHom] using hb)⟩

private lemma kummer_torsor_iso_iff (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] (a b : kˣ) :
    (∃ (e : AdjoinRoot (kummerPoly k p a) ≃ₐ[k] AdjoinRoot (kummerPoly k p b)) (c : kˣ),
      e (AdjoinRoot.root (kummerPoly k p a)) =
        (c : k) • AdjoinRoot.root (kummerPoly k p b)) ↔
    a * b⁻¹ ∈ (powPGroupHom k p).range := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have ha := kummer_cover_finrank_and_root p k a
  have hb := kummer_cover_finrank_and_root p k b
  constructor
  · rintro ⟨e, c, he⟩
    have hpow : e ((AdjoinRoot.root (kummerPoly k p a)) ^ p) =
        ((c : k) • AdjoinRoot.root (kummerPoly k p b)) ^ p := by
      rw [map_pow, he]
    rw [ha.2, e.commutes, smul_pow, hb.2, Algebra.smul_def, ← map_mul] at hpow
    have : Nontrivial (AdjoinRoot (kummerPoly k p b)) :=
      Module.nontrivial_of_finrank_pos (by rw [hb.1]; exact hp_pos)
    have hinj : Function.Injective (algebraMap k (AdjoinRoot (kummerPoly k p b))) :=
      (algebraMap k (AdjoinRoot (kummerPoly k p b))).injective
    have heq : (a : k) = (c : k) ^ p * (b : k) := hinj hpow
    refine ⟨c, Units.ext ?_⟩
    show ((c ^ p : kˣ) : k) = ((a * b⁻¹ : kˣ) : k)
    rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      heq, mul_inv_cancel_right₀ b.ne_zero]
  · rintro ⟨c, hc⟩
    have hc_val : (c : k) ^ p * (b : k) = (a : k) := by
      have h1 : (c : k) ^ p = (a : k) * (b : k)⁻¹ := by
        have := congrArg Units.val hc
        simpa [powPGroupHom] using this
      rw [h1, inv_mul_cancel_right₀ b.ne_zero]
    have hc_inv_val : ((c⁻¹ : kˣ) : k) ^ p * (a : k) = (b : k) := by
      rw [Units.val_inv_eq_inv_val, inv_pow, ← hc_val, inv_mul_cancel_left₀ (pow_ne_zero p c.ne_zero)]
    have heval1 : Polynomial.eval₂ (algebraMap k (AdjoinRoot (kummerPoly k p b)))
        ((c : k) • AdjoinRoot.root (kummerPoly k p b)) (kummerPoly k p a) = 0 := by
      change Polynomial.eval₂ (algebraMap k (AdjoinRoot (kummerPoly k p b)))
        ((c : k) • AdjoinRoot.root (kummerPoly k p b)) (Polynomial.X ^ p - Polynomial.C (a : k)) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        smul_pow, hb.2, Algebra.smul_def, ← map_mul, hc_val, sub_self]
    have heval2 : Polynomial.eval₂ (algebraMap k (AdjoinRoot (kummerPoly k p a)))
        (((c⁻¹ : kˣ) : k) • AdjoinRoot.root (kummerPoly k p a)) (kummerPoly k p b) = 0 := by
      change Polynomial.eval₂ (algebraMap k (AdjoinRoot (kummerPoly k p a)))
        (((c⁻¹ : kˣ) : k) • AdjoinRoot.root (kummerPoly k p a)) (Polynomial.X ^ p - Polynomial.C (b : k)) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        smul_pow, ha.2, Algebra.smul_def, ← map_mul, hc_inv_val, sub_self]
    let f1 : AdjoinRoot (kummerPoly k p a) →ₐ[k] AdjoinRoot (kummerPoly k p b) :=
      AdjoinRoot.liftAlgHom (kummerPoly k p a) (Algebra.ofId k _)
        ((c : k) • AdjoinRoot.root (kummerPoly k p b)) heval1
    let f2 : AdjoinRoot (kummerPoly k p b) →ₐ[k] AdjoinRoot (kummerPoly k p a) :=
      AdjoinRoot.liftAlgHom (kummerPoly k p b) (Algebra.ofId k _)
        (((c⁻¹ : kˣ) : k) • AdjoinRoot.root (kummerPoly k p a)) heval2
    have hf1_root : f1 (AdjoinRoot.root (kummerPoly k p a)) =
        (c : k) • AdjoinRoot.root (kummerPoly k p b) := by
      change AdjoinRoot.lift (algebraMap k _) _ heval1 (AdjoinRoot.root _) = _
      exact AdjoinRoot.lift_root heval1
    have hf2_root : f2 (AdjoinRoot.root (kummerPoly k p b)) =
        (((c⁻¹ : kˣ) : k) • AdjoinRoot.root (kummerPoly k p a)) := by
      change AdjoinRoot.lift (algebraMap k _) _ heval2 (AdjoinRoot.root _) = _
      exact AdjoinRoot.lift_root heval2
    have h12 : f2.comp f1 = AlgHom.id k _ := by
      apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hf1_root, map_smul, hf2_root, smul_smul,
        Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_smul]
    have h21 : f1.comp f2 = AlgHom.id k _ := by
      apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hf2_root, map_smul, hf1_root, smul_smul,
        Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_smul]
    refine ⟨AlgEquiv.ofAlgHom f1 f2 h21 h12, c, hf1_root⟩

private lemma quotient_pow_p_eq_one (p : ℕ) (k : Type u) [Field k]
    (q : kˣ ⧸ (powPGroupHom k p).range) : q ^ p = 1 := by
  induction q using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 ⟨u, rfl⟩

private lemma range_eq_top_iff_surjective_frobenius (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] :
    (powPGroupHom k p).range = ⊤ ↔ Function.Surjective (frobenius k p) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  constructor
  · intro htop y
    by_cases hy : y = 0
    · exact ⟨0, by rw [frobenius_def, hy, zero_pow (Nat.ne_of_gt hp_pos)]⟩
    · have hmem : Units.mk0 y hy ∈ (powPGroupHom k p).range := by rw [htop]; trivial
      rcases hmem with ⟨u, hu⟩
      exact ⟨(u : k), by
        rw [frobenius_def, ← Units.val_pow_eq_pow_val]
        exact congrArg Units.val hu⟩
  · intro hsurj
    ext u
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨x, hx⟩ := hsurj (u : k)
    rw [frobenius_def] at hx
    have hx0 : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow (Nat.ne_of_gt hp_pos)] at hx
      exact u.ne_zero hx.symm
    exact ⟨Units.mk0 x hx0, Units.ext (by simpa [powPGroupHom] using hx)⟩

/-! ### Part 3: Flat Kummer dlog homomorphism and exact kernel (kˣ)^p (Cartier / BKG n = 1) -/

private lemma dlog_one (k : Type u) [Field k] : dlog k 1 = 0 := by
  simp [dlog]

private lemma dlog_mul (k : Type u) [Field k] (u v : kˣ) :
    dlog k (u * v) = dlog k u + dlog k v := by
  unfold dlog
  rw [Units.val_mul, Derivation.leibniz, mul_inv, smul_add, smul_smul, smul_smul]
  have h1 : (u : k)⁻¹ * (v : k)⁻¹ * (u : k) = (v : k)⁻¹ := by
    rw [mul_comm (u : k)⁻¹ (v : k)⁻¹, mul_assoc, inv_mul_cancel₀ u.ne_zero, mul_one]
  have h2 : (u : k)⁻¹ * (v : k)⁻¹ * (v : k) = (u : k)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ v.ne_zero, mul_one]
  rw [h1, h2, add_comm]

private lemma dlog_pow (k : Type u) [Field k] (u : kˣ) :
    ∀ n : ℕ, dlog k (u ^ n) = (n : k) • dlog k u
  | 0 => by simp [dlog_one]
  | n + 1 => by
    rw [pow_succ, dlog_mul, dlog_pow k u n, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private lemma dlog_pow_p (p : ℕ) [Fact (Nat.Prime p)] (k : Type u) [Field k] [CharP k p]
    (u : kˣ) : dlog k (u ^ p) = 0 := by
  rw [dlog_pow, CharP.cast_eq_zero k p, zero_smul]

/-- A partial derivation defined on a subfield `L ⊆ k` containing `k^p` with values in `k`,
vanishing on `k^p`. Used for Zorn's lemma to construct global `ℤ`-derivations separating elements
outside `k^p`. -/
private structure PartialDer (k : Type u) [Field k] (p : ℕ) where
  L : Subfield k
  hkp : ∀ x : k, x ^ p ∈ L
  D : L → k
  map_add : ∀ x y : L, D (x + y) = D x + D y
  map_mul : ∀ x y : L, D (x * y) = (x : k) * D y + (y : k) * D x
  map_pow_p : ∀ x : k, D ⟨x ^ p, hkp x⟩ = 0

private lemma PartialDer.map_zero {k : Type u} [Field k] {p : ℕ} (P : PartialDer k p) :
    P.D 0 = 0 := by
  have h := P.map_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

private lemma PartialDer.map_one {k : Type u} [Field k] {p : ℕ} (P : PartialDer k p) :
    P.D 1 = 0 := by
  have h := P.map_mul 1 1
  simp only [mul_one, OneMemClass.coe_one, one_mul] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

private instance {k : Type u} [Field k] {p : ℕ} : PartialOrder (PartialDer k p) where
  le P Q := ∃ h : P.L ≤ Q.L, ∀ x : P.L, Q.D ⟨x.1, h x.2⟩ = P.D x
  le_refl P := ⟨le_rfl, fun _ => rfl⟩
  le_trans P Q R hPQ hQR := by
    rcases hPQ with ⟨h1, hD1⟩
    rcases hQR with ⟨h2, hD2⟩
    refine ⟨h1.trans h2, fun x => ?_⟩
    rw [hD2 ⟨x.1, h1 x.2⟩, hD1 x]
  le_antisymm P Q hPQ hQP := by
    rcases hPQ with ⟨h1, hD1⟩
    rcases hQP with ⟨h2, _⟩
    have hL : P.L = Q.L := le_antisymm h1 h2
    cases P
    cases Q
    simp only at hL
    subst hL
    have hD : _ = _ := funext (fun x => (hD1 x).symm)
    congr

private lemma exists_derivation_ne_zero_of_not_pow_p (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] (a : k) (ha : ∀ x : k, x ^ p ≠ a) :
    ∃ D : Derivation ℤ k k, D a ≠ 0 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  -- Step 1: Build the subfield k^p
  let F : Subfield k :=
    { carrier := {y : k | ∃ x : k, x ^ p = y}
      zero_mem' := ⟨0, zero_pow (Nat.ne_of_gt hp_pos)⟩
      one_mem' := ⟨1, one_pow p⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, add_pow_char x y p⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        refine ⟨-x, ?_⟩
        have := sub_pow_char (0 : k) x
        simpa [zero_pow (Nat.ne_of_gt hp_pos)] using this
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, mul_pow x y p⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, inv_pow x p⟩ }
  have : CharP F p := charP_of_injective_ringHom_rev F.subtype Subtype.val_injective p
  -- Step 2: Construct the base partial derivation P₀ on F(a) with P₀.D a = 1
  have ha_pow_mem : a ^ p ∈ F := ⟨a, rfl⟩
  let c₀ : F := ⟨a ^ p, ha_pow_mem⟩
  have hirr₀ : Irreducible (Polynomial.X ^ p - Polynomial.C c₀ : Polynomial F) := by
    rw [irreducible_X_pow_sub_C_iff_not_pow_p p F c₀]
    intro b hb
    have hbk : (b : k) ^ p = a ^ p := congrArg Subtype.val hb
    have hdiff : ((b : k) - a) ^ p = 0 := by rw [sub_pow_char, hbk, sub_self]
    have heq : (b : k) = a := sub_eq_zero.1 (IsReduced.eq_zero _ ⟨p, hdiff⟩)
    rcases b.2 with ⟨x, hx⟩
    exact ha x (hx.trans heq)
  have : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C c₀ : Polynomial F)) := ⟨hirr₀⟩
  let φ₀ : AdjoinRoot (Polynomial.X ^ p - Polynomial.C c₀) →ₐ[F] k :=
    AdjoinRoot.liftAlgHom (Polynomial.X ^ p - Polynomial.C c₀) (Algebra.ofId F k) a (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change a ^ p - a ^ p = 0
      exact sub_self _)
  have hφ₀_inj : Function.Injective φ₀ := φ₀.toRingHom.injective
  let L₀ : Subfield k := φ₀.toRingHom.fieldRange
  have hL₀_kp : ∀ x : k, x ^ p ∈ L₀ := fun x =>
    ⟨AdjoinRoot.of _ ⟨x ^ p, ⟨x, rfl⟩⟩, by
      change φ₀ (algebraMap F _ ⟨x ^ p, ⟨x, rfl⟩⟩) = x ^ p
      rw [AlgHom.commutes]; rfl⟩
  have hL₀_a : a ∈ L₀ := ⟨AdjoinRoot.root _, by simp [φ₀]⟩
  -- Derivative on F[X] evaluated at a kills (X^p - C c₀)
  let D₀_poly : Polynomial F → k := fun f => Polynomial.eval₂ (algebraMap F k) a f.derivative
  have hD₀_add : ∀ f g, D₀_poly (f + g) = D₀_poly f + D₀_poly g := fun f g => by
    simp [D₀_poly, Polynomial.derivative_add, Polynomial.eval₂_add]
  have hD₀_mul : ∀ f g, D₀_poly (f * g) =
      Polynomial.eval₂ (algebraMap F k) a f * D₀_poly g +
        Polynomial.eval₂ (algebraMap F k) a g * D₀_poly f := by
    intro f g
    simp only [D₀_poly, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    ring
  have hD₀_gen : D₀_poly (Polynomial.X ^ p - Polynomial.C c₀) = 0 := by
    simp only [D₀_poly, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, mul_one, sub_zero, Polynomial.eval₂_mul]
    rw [Polynomial.eval₂_C, map_natCast, CharP.cast_eq_zero k p, zero_mul]
  have hD₀_well : ∀ f g : Polynomial F,
      AdjoinRoot.mk (Polynomial.X ^ p - Polynomial.C c₀) f = AdjoinRoot.mk _ g →
      D₀_poly f = D₀_poly g := by
    intro f g hfg
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.1 hfg
    have hsub : D₀_poly (f - g) = 0 := by
      rw [hq, hD₀_mul, hD₀_gen, mul_zero, add_zero]
      have hev : Polynomial.eval₂ (algebraMap F k) a (Polynomial.X ^ p - Polynomial.C c₀) = 0 := by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        exact sub_self _
      rw [hev, zero_mul]
    have hadd := hD₀_add (f - g) g
    rw [sub_add_cancel, hsub, zero_add] at hadd
    exact hadd
  let D₀_adj : AdjoinRoot (Polynomial.X ^ p - Polynomial.C c₀) → k := fun z =>
    D₀_poly (Classical.choose (AdjoinRoot.mk_surjective z))
  have hD₀_adj_mk : ∀ f : Polynomial F,
      D₀_adj (AdjoinRoot.mk (Polynomial.X ^ p - Polynomial.C c₀) f) = D₀_poly f := fun f =>
    hD₀_well _ f (Classical.choose_spec (AdjoinRoot.mk_surjective (AdjoinRoot.mk _ f)))
  let invφ₀ : L₀ → AdjoinRoot (Polynomial.X ^ p - Polynomial.C c₀) := fun x =>
    Classical.choose (show ∃ z, φ₀ z = (x : k) from x.2)
  have hinvφ₀ : ∀ x : L₀, φ₀ (invφ₀ x) = (x : k) := fun x =>
    Classical.choose_spec (show ∃ z, φ₀ z = (x : k) from x.2)
  let P₀ : PartialDer k p :=
    { L := L₀
      hkp := hL₀_kp
      D := fun x => D₀_adj (invφ₀ x)
      map_add := fun x y => by
        obtain ⟨fx, hfx⟩ := AdjoinRoot.mk_surjective (invφ₀ x)
        obtain ⟨fy, hfy⟩ := AdjoinRoot.mk_surjective (invφ₀ y)
        have hxy : invφ₀ (x + y) = AdjoinRoot.mk _ (fx + fy) := by
          apply hφ₀_inj
          rw [hinvφ₀ (x + y), map_add, map_add, hfx, hfy, hinvφ₀ x, hinvφ₀ y]
          rfl
        rw [hxy, ← hfx, ← hfy, hD₀_adj_mk, hD₀_adj_mk, hD₀_adj_mk, hD₀_add]
      map_mul := fun x y => by
        obtain ⟨fx, hfx⟩ := AdjoinRoot.mk_surjective (invφ₀ x)
        obtain ⟨fy, hfy⟩ := AdjoinRoot.mk_surjective (invφ₀ y)
        have hxy : invφ₀ (x * y) = AdjoinRoot.mk _ (fx * fy) := by
          apply hφ₀_inj
          rw [hinvφ₀ (x * y), map_mul, map_mul, hfx, hfy, hinvφ₀ x, hinvφ₀ y]
          rfl
        have hx_ev : Polynomial.eval₂ (algebraMap F k) a fx = (x : k) := by
          have := hinvφ₀ x
          rw [← hfx] at this
          simpa [φ₀, AdjoinRoot.coe_liftAlgHom, AdjoinRoot.lift_mk] using this
        have hy_ev : Polynomial.eval₂ (algebraMap F k) a fy = (y : k) := by
          have := hinvφ₀ y
          rw [← hfy] at this
          simpa [φ₀, AdjoinRoot.coe_liftAlgHom, AdjoinRoot.lift_mk] using this
        rw [hxy, ← hfx, ← hfy, hD₀_adj_mk, hD₀_adj_mk, hD₀_adj_mk, hD₀_mul, hx_ev, hy_ev]
      map_pow_p := fun x => by
        have hch : invφ₀ ⟨x ^ p, hL₀_kp x⟩ = AdjoinRoot.mk _ (Polynomial.C ⟨x ^ p, ⟨x, rfl⟩⟩) := by
          apply hφ₀_inj
          rw [hinvφ₀ ⟨x ^ p, hL₀_kp x⟩, AdjoinRoot.mk_C]
          change x ^ p = φ₀ (algebraMap F _ ⟨x ^ p, ⟨x, rfl⟩⟩)
          rw [AlgHom.commutes]
          rfl
        rw [hch, hD₀_adj_mk]
        simp [D₀_poly] }
  have hP₀_a : P₀.D ⟨a, hL₀_a⟩ = 1 := by
    have hch : invφ₀ ⟨a, hL₀_a⟩ = AdjoinRoot.mk _ Polynomial.X := by
      apply hφ₀_inj
      rw [hinvφ₀ ⟨a, hL₀_a⟩, AdjoinRoot.mk_X]
      simp [φ₀]
    change D₀_adj (invφ₀ ⟨a, hL₀_a⟩) = 1
    rw [hch, hD₀_adj_mk]
    simp [D₀_poly]
  -- Step 3: Zorn's lemma on { P : PartialDer k p | P₀ ≤ P }
  have hchain : ∀ c : Set (PartialDer k p), c ⊆ Set.Ici P₀ → IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub, ∀ P ∈ c, P ≤ ub := by
    intro c _ hc_chain P₁ hP₁
    let L_ub : Subfield k :=
      { carrier := ⋃ P ∈ c, (P.L : Set k)
        zero_mem' := Set.mem_biUnion hP₁ P₁.L.zero_mem
        one_mem' := Set.mem_biUnion hP₁ P₁.L.one_mem
        add_mem' := by
          rintro x y hx hy
          rcases Set.mem_iUnion₂.1 hx with ⟨P, hP, hxP⟩
          rcases Set.mem_iUnion₂.1 hy with ⟨Q, hQ, hyQ⟩
          rcases hc_chain.total hP hQ with ⟨hPQ, _⟩ | ⟨hQP, _⟩
          · exact Set.mem_biUnion hQ (Q.L.add_mem (hPQ hxP) hyQ)
          · exact Set.mem_biUnion hP (P.L.add_mem hxP (hQP hyQ))
        neg_mem' := by
          rintro x hx
          rcases Set.mem_iUnion₂.1 hx with ⟨P, hP, hxP⟩
          exact Set.mem_biUnion hP (P.L.neg_mem hxP)
        mul_mem' := by
          rintro x y hx hy
          rcases Set.mem_iUnion₂.1 hx with ⟨P, hP, hxP⟩
          rcases Set.mem_iUnion₂.1 hy with ⟨Q, hQ, hyQ⟩
          rcases hc_chain.total hP hQ with ⟨hPQ, _⟩ | ⟨hQP, _⟩
          · exact Set.mem_biUnion hQ (Q.L.mul_mem (hPQ hxP) hyQ)
          · exact Set.mem_biUnion hP (P.L.mul_mem hxP (hQP hyQ))
        inv_mem' := by
          rintro x hx
          rcases Set.mem_iUnion₂.1 hx with ⟨P, hP, hxP⟩
          exact Set.mem_biUnion hP (P.L.inv_mem hxP) }
    have hD_compat : ∀ {P Q : PartialDer k p}, P ∈ c → Q ∈ c →
        ∀ {x : k} (hxP : x ∈ P.L) (hxQ : x ∈ Q.L), P.D ⟨x, hxP⟩ = Q.D ⟨x, hxQ⟩ := by
      intro P Q hP hQ x hxP hxQ
      rcases hc_chain.total hP hQ with ⟨hPQ, hD⟩ | ⟨hQP, hD⟩
      · exact (hD ⟨x, hxP⟩).symm
      · exact hD ⟨x, hxQ⟩
    let D_ub : L_ub → k := fun x =>
      let P := Classical.choose (Set.mem_iUnion₂.1 x.2)
      let hP := Classical.choose_spec (Set.mem_iUnion₂.1 x.2)
      P.D ⟨x.1, Classical.choose_spec hP⟩
    have hD_ub_eq : ∀ {P : PartialDer k p} (hP : P ∈ c) (x : P.L),
        D_ub ⟨x.1, Set.mem_biUnion hP x.2⟩ = P.D x := by
      intro P hP x
      exact hD_compat (Classical.choose (Classical.choose_spec (Set.mem_iUnion₂.1 (Set.mem_biUnion hP x.2))))
        hP _ x.2
    let ub : PartialDer k p :=
      { L := L_ub
        hkp := fun x => Set.mem_biUnion hP₁ (P₁.hkp x)
        D := D_ub
        map_add := fun x y => by
          rcases Set.mem_iUnion₂.1 x.2 with ⟨P, hP, hxP⟩
          rcases Set.mem_iUnion₂.1 y.2 with ⟨Q, hQ, hyQ⟩
          rcases hc_chain.total hP hQ with ⟨hPQ, _⟩ | ⟨hQP, _⟩
          · have hxQ : x.1 ∈ Q.L := hPQ hxP
            have h1 := hD_ub_eq hQ ⟨x.1, hxQ⟩
            have h2 := hD_ub_eq hQ ⟨y.1, hyQ⟩
            have h3 := hD_ub_eq hQ ⟨x.1 + y.1, Q.L.add_mem hxQ hyQ⟩
            change D_ub ⟨x.1 + y.1, _⟩ = D_ub ⟨x.1, _⟩ + D_ub ⟨y.1, _⟩
            rw [h3, h1, h2]
            exact Q.map_add ⟨x.1, hxQ⟩ ⟨y.1, hyQ⟩
          · have hyP : y.1 ∈ P.L := hQP hyQ
            have h1 := hD_ub_eq hP ⟨x.1, hxP⟩
            have h2 := hD_ub_eq hP ⟨y.1, hyP⟩
            have h3 := hD_ub_eq hP ⟨x.1 + y.1, P.L.add_mem hxP hyP⟩
            change D_ub ⟨x.1 + y.1, _⟩ = D_ub ⟨x.1, _⟩ + D_ub ⟨y.1, _⟩
            rw [h3, h1, h2]
            exact P.map_add ⟨x.1, hxP⟩ ⟨y.1, hyP⟩
        map_mul := fun x y => by
          rcases Set.mem_iUnion₂.1 x.2 with ⟨P, hP, hxP⟩
          rcases Set.mem_iUnion₂.1 y.2 with ⟨Q, hQ, hyQ⟩
          rcases hc_chain.total hP hQ with ⟨hPQ, _⟩ | ⟨hQP, _⟩
          · have hxQ : x.1 ∈ Q.L := hPQ hxP
            have h1 := hD_ub_eq hQ ⟨x.1, hxQ⟩
            have h2 := hD_ub_eq hQ ⟨y.1, hyQ⟩
            have h3 := hD_ub_eq hQ ⟨x.1 * y.1, Q.L.mul_mem hxQ hyQ⟩
            change D_ub ⟨x.1 * y.1, _⟩ = x.1 * D_ub ⟨y.1, _⟩ + y.1 * D_ub ⟨x.1, _⟩
            rw [h3, h1, h2]
            exact Q.map_mul ⟨x.1, hxQ⟩ ⟨y.1, hyQ⟩
          · have hyP : y.1 ∈ P.L := hQP hyQ
            have h1 := hD_ub_eq hP ⟨x.1, hxP⟩
            have h2 := hD_ub_eq hP ⟨y.1, hyP⟩
            have h3 := hD_ub_eq hP ⟨x.1 * y.1, P.L.mul_mem hxP hyP⟩
            change D_ub ⟨x.1 * y.1, _⟩ = x.1 * D_ub ⟨y.1, _⟩ + y.1 * D_ub ⟨x.1, _⟩
            rw [h3, h1, h2]
            exact P.map_mul ⟨x.1, hxP⟩ ⟨y.1, hyP⟩
        map_pow_p := fun x => by
          rw [hD_ub_eq hP₁ ⟨x ^ p, P₁.hkp x⟩]
          exact P₁.map_pow_p x }
    exact ⟨ub, fun P hP => ⟨fun _ hx => Set.mem_biUnion hP hx, fun x => hD_ub_eq hP x⟩⟩
  obtain ⟨M, hP₀M, hM_max⟩ := zorn_le_nonempty_Ici₀ P₀ hchain P₀ le_rfl
  -- Step 4: Maximality forces M.L = ⊤
  have hM_top : ∀ b : k, b ∈ M.L := by
    intro b
    by_contra hb
    have : CharP M.L p := charP_of_injective_ringHom_rev M.L.subtype Subtype.val_injective p
    let cb : M.L := ⟨b ^ p, M.hkp b⟩
    have hirr_b : Irreducible (Polynomial.X ^ p - Polynomial.C cb : Polynomial M.L) := by
      rw [irreducible_X_pow_sub_C_iff_not_pow_p p M.L cb]
      intro d hd
      have hdk : (d : k) ^ p = b ^ p := congrArg Subtype.val hd
      have hdiff : ((d : k) - b) ^ p = 0 := by rw [sub_pow_char, hdk, sub_self]
      have heq : (d : k) = b := sub_eq_zero.1 (IsReduced.eq_zero _ ⟨p, hdiff⟩)
      exact hb (heq ▸ d.2)
    have : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C cb : Polynomial M.L)) := ⟨hirr_b⟩
    let ψ : AdjoinRoot (Polynomial.X ^ p - Polynomial.C cb) →ₐ[M.L] k :=
      AdjoinRoot.liftAlgHom (Polynomial.X ^ p - Polynomial.C cb) (Algebra.ofId M.L k) b (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change b ^ p - b ^ p = 0
        exact sub_self _)
    have hψ_inj : Function.Injective ψ := ψ.toRingHom.injective
    let L_ext : Subfield k := ψ.toRingHom.fieldRange
    have hML_le : M.L ≤ L_ext := fun x hx =>
      ⟨AdjoinRoot.of _ ⟨x, hx⟩, by
        change ψ (algebraMap M.L _ ⟨x, hx⟩) = x
        rw [AlgHom.commutes]; rfl⟩
    -- Coefficient-wise derivation on M.L[X] evaluated at b
    let D_poly : Polynomial M.L → k := fun f => f.sum (fun i c => M.D c * b ^ i)
    have hD_poly_add : ∀ f g, D_poly (f + g) = D_poly f + D_poly g := fun f g =>
      Polynomial.sum_add_index f g (fun i c => M.D c * b ^ i)
        (fun _ => by rw [M.map_zero, zero_mul])
        (fun _ c₁ c₂ => by rw [M.map_add, add_mul])
    have hD_poly_monomial : ∀ n (c : M.L), D_poly (Polynomial.monomial n c) = M.D c * b ^ n := fun n c =>
      Polynomial.sum_monomial_index c (fun i d => M.D d * b ^ i) (by rw [M.map_zero, zero_mul])
    have hD_poly_mul : ∀ f g, D_poly (f * g) =
        Polynomial.eval₂ (algebraMap M.L k) b f * D_poly g +
          Polynomial.eval₂ (algebraMap M.L k) b g * D_poly f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ =>
        intro g
        rw [add_mul, hD_poly_add, ih₁, ih₂, Polynomial.eval₂_add, hD_poly_add]
        ring
      | monomial n c =>
        intro g
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ ih₁ ih₂ =>
          rw [mul_add, hD_poly_add, ih₁, ih₂, Polynomial.eval₂_add, hD_poly_add]
          ring
        | monomial m d =>
          rw [Polynomial.monomial_mul_monomial, hD_poly_monomial, hD_poly_monomial, hD_poly_monomial,
            Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, M.map_mul, pow_add]
          change ((c : k) * M.D d + (d : k) * M.D c) * (b ^ n * b ^ m) =
            (c : k) * b ^ n * (M.D d * b ^ m) + (d : k) * b ^ m * (M.D c * b ^ n)
          ring
    have hD_poly_gen : D_poly (Polynomial.X ^ p - Polynomial.C cb) = 0 := by
      have hsub : D_poly (Polynomial.X ^ p - Polynomial.C cb) =
          D_poly (Polynomial.X ^ p) - D_poly (Polynomial.C cb) := by
        have h := hD_poly_add (Polynomial.X ^ p - Polynomial.C cb) (Polynomial.C cb)
        rw [sub_add_cancel] at h
        exact eq_sub_of_add_eq h.symm
      rw [hsub, Polynomial.X_pow_eq_monomial, ← Polynomial.monomial_zero_left,
        hD_poly_monomial, hD_poly_monomial, M.map_one, zero_mul, M.map_pow_p b, zero_mul, sub_self]
    have hD_poly_well : ∀ f g : Polynomial M.L,
        AdjoinRoot.mk (Polynomial.X ^ p - Polynomial.C cb) f = AdjoinRoot.mk _ g →
        D_poly f = D_poly g := by
      intro f g hfg
      obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.1 hfg
      have hsub : D_poly (f - g) = 0 := by
        rw [hq, hD_poly_mul, hD_poly_gen, mul_zero, add_zero]
        have hev : Polynomial.eval₂ (algebraMap M.L k) b (Polynomial.X ^ p - Polynomial.C cb) = 0 := by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
          exact sub_self _
        rw [hev, zero_mul]
      have hadd := hD_poly_add (f - g) g
      rw [sub_add_cancel, hsub, zero_add] at hadd
      exact hadd
    let D_adj : AdjoinRoot (Polynomial.X ^ p - Polynomial.C cb) → k := fun z =>
      D_poly (Classical.choose (AdjoinRoot.mk_surjective z))
    have hD_adj_mk : ∀ f : Polynomial M.L,
        D_adj (AdjoinRoot.mk (Polynomial.X ^ p - Polynomial.C cb) f) = D_poly f := fun f =>
      hD_poly_well _ f (Classical.choose_spec (AdjoinRoot.mk_surjective (AdjoinRoot.mk _ f)))
    let invψ : L_ext → AdjoinRoot (Polynomial.X ^ p - Polynomial.C cb) := fun x =>
      Classical.choose (show ∃ z, ψ z = (x : k) from x.2)
    have hinvψ : ∀ x : L_ext, ψ (invψ x) = (x : k) := fun x =>
      Classical.choose_spec (show ∃ z, ψ z = (x : k) from x.2)
    let M_ext : PartialDer k p :=
      { L := L_ext
        hkp := fun x => hML_le (M.hkp x)
        D := fun x => D_adj (invψ x)
        map_add := fun x y => by
          obtain ⟨fx, hfx⟩ := AdjoinRoot.mk_surjective (invψ x)
          obtain ⟨fy, hfy⟩ := AdjoinRoot.mk_surjective (invψ y)
          have hxy : invψ (x + y) = AdjoinRoot.mk _ (fx + fy) := by
            apply hψ_inj
            rw [hinvψ (x + y), map_add, map_add, hfx, hfy, hinvψ x, hinvψ y]
            rfl
          rw [hxy, ← hfx, ← hfy, hD_adj_mk, hD_adj_mk, hD_adj_mk, hD_poly_add]
        map_mul := fun x y => by
          obtain ⟨fx, hfx⟩ := AdjoinRoot.mk_surjective (invψ x)
          obtain ⟨fy, hfy⟩ := AdjoinRoot.mk_surjective (invψ y)
          have hxy : invψ (x * y) = AdjoinRoot.mk _ (fx * fy) := by
            apply hψ_inj
            rw [hinvψ (x * y), map_mul, map_mul, hfx, hfy, hinvψ x, hinvψ y]
            rfl
          have hx_ev : Polynomial.eval₂ (algebraMap M.L k) b fx = (x : k) := by
            have := hinvψ x
            rw [← hfx] at this
            simpa [ψ, AdjoinRoot.coe_liftAlgHom, AdjoinRoot.lift_mk] using this
          have hy_ev : Polynomial.eval₂ (algebraMap M.L k) b fy = (y : k) := by
            have := hinvψ y
            rw [← hfy] at this
            simpa [ψ, AdjoinRoot.coe_liftAlgHom, AdjoinRoot.lift_mk] using this
          rw [hxy, ← hfx, ← hfy, hD_adj_mk, hD_adj_mk, hD_adj_mk, hD_poly_mul, hx_ev, hy_ev]
        map_pow_p := fun x => by
          have hch : invψ ⟨x ^ p, hML_le (M.hkp x)⟩ =
              AdjoinRoot.mk _ (Polynomial.C ⟨x ^ p, M.hkp x⟩) := by
            apply hψ_inj
            rw [hinvψ ⟨x ^ p, hML_le (M.hkp x)⟩, AdjoinRoot.mk_C]
            change x ^ p = ψ (algebraMap M.L _ ⟨x ^ p, M.hkp x⟩)
            rw [AlgHom.commutes]
            rfl
          rw [hch, hD_adj_mk, ← Polynomial.monomial_zero_left, hD_poly_monomial, M.map_pow_p x, zero_mul] }
    have hM_le_ext : M ≤ M_ext := by
      refine ⟨hML_le, fun x => ?_⟩
      have hch : invψ ⟨x.1, hML_le x.2⟩ = AdjoinRoot.mk _ (Polynomial.C x) := by
        apply hψ_inj
        rw [hinvψ ⟨x.1, hML_le x.2⟩, AdjoinRoot.mk_C]
        change (x : k) = ψ (algebraMap M.L _ x)
        rw [AlgHom.commutes]
        rfl
      change D_adj (invψ ⟨x.1, hML_le x.2⟩) = M.D x
      rw [hch, hD_adj_mk, ← Polynomial.monomial_zero_left, hD_poly_monomial, pow_zero, mul_one]
    have hM_eq_ext : M = M_ext := hM_max.eq_of_le hM_le_ext
    have hb_in_ext : b ∈ M_ext.L := ⟨AdjoinRoot.root _, by simp [ψ]⟩
    rw [← hM_eq_ext] at hb_in_ext
    exact hb hb_in_ext
  -- Step 5: Package M.D as a global ℤ-derivation k → k with D a = 1 ≠ 0
  let D_add : k →ₗ[ℤ] k :=
    { toFun := fun x => M.D ⟨x, hM_top x⟩
      map_add' := fun x y => M.map_add ⟨x, hM_top x⟩ ⟨y, hM_top y⟩
      map_smul' := fun n x => by
        change M.D ⟨(n : ℤ) • x, hM_top _⟩ = n • M.D ⟨x, hM_top x⟩
        have h : ∀ m : ℕ, M.D ⟨(m : ℕ) • x, hM_top _⟩ = m • M.D ⟨x, hM_top x⟩ := by
          intro m
          induction m with
          | zero =>
            simp only [zero_smul]
            exact M.map_zero
          | succ m ih =>
            rw [succ_nsmul, succ_nsmul]
            exact (M.map_add ⟨m • x, hM_top _⟩ ⟨x, hM_top x⟩).trans (by rw [ih])
        cases n with
        | ofNat m => simpa using h m
        | negSucc m =>
          have hneg : ∀ y : k, M.D ⟨-y, hM_top _⟩ = -M.D ⟨y, hM_top y⟩ := fun y => by
            have := M.map_add ⟨-y, hM_top _⟩ ⟨y, hM_top y⟩
            have h0 : (⟨-y, hM_top _⟩ : M.L) + ⟨y, hM_top y⟩ = 0 := Subtype.ext (neg_add_cancel y)
            rw [h0, M.map_zero] at this
            exact eq_neg_of_add_eq_zero_left this.symm
          rw [negSucc_zsmul, negSucc_zsmul]
          exact (hneg ((m + 1) • x)).trans (congrArg Neg.neg (h (m + 1))) }
  let D_glob : Derivation ℤ k k :=
    { toLinearMap := D_add
      map_one_eq_zero' := M.map_one
      leibniz' := fun x y => by
        change M.D ⟨x * y, hM_top _⟩ = x * M.D ⟨y, hM_top y⟩ + y * M.D ⟨x, hM_top x⟩
        exact M.map_mul ⟨x, hM_top x⟩ ⟨y, hM_top y⟩ }
  refine ⟨D_glob, ?_⟩
  rcases hP₀M with ⟨hL, hD⟩
  have hDa : D_glob a = 1 := by
    change M.D ⟨a, hM_top a⟩ = 1
    have h1 : (⟨a, hM_top a⟩ : M.L) = ⟨a, hL hL₀_a⟩ := rfl
    rw [h1, hD ⟨a, hL₀_a⟩, hP₀_a]
  rw [hDa]
  exact one_ne_zero

private lemma dlog_eq_zero_iff (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] (u : kˣ) :
    dlog k u = 0 ↔ u ∈ (powPGroupHom k p).range := by
  constructor
  · intro hzero
    by_contra hnot
    have ha : ∀ x : k, x ^ p ≠ (u : k) := by
      intro x hx
      have hx0 : x ≠ 0 := by
        intro hx0
        rw [hx0, zero_pow (Nat.ne_of_gt (Fact.out : Nat.Prime p).pos)] at hx
        exact u.ne_zero hx.symm
      exact hnot ⟨Units.mk0 x hx0, Units.ext (by simpa [powPGroupHom] using hx)⟩
    obtain ⟨D, hDa⟩ := exists_derivation_ne_zero_of_not_pow_p p k (u : k) ha
    let f : KaehlerDifferential ℤ k →ₗ[k] k :=
      (KaehlerDifferential.linearMapEquivDerivation ℤ k).symm D
    have hD_eq : f (KaehlerDifferential.D ℤ k (u : k)) = D (u : k) := by
      change ((KaehlerDifferential.linearMapEquivDerivation ℤ k) f) (u : k) = D (u : k)
      rw [LinearEquiv.apply_symm_apply]
    have hDu0 : KaehlerDifferential.D ℤ k (u : k) = 0 :=
      (smul_eq_zero.1 hzero).resolve_left (inv_ne_zero u.ne_zero)
    rw [hDu0, map_zero] at hD_eq
    exact hDa hD_eq.symm
  · rintro ⟨v, rfl⟩
    exact dlog_pow_p p k v

/-! ### Part 4: Bloch–Kato–Gabber symbol in ExteriorAlgebra k Ω[k⁄ℤ] & Steinberg relation -/

private lemma exterior_dlog_props (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type u) [Field k] [CharP k p] (u v : kˣ) :
    ExteriorAlgebra.ι k (dlog k u) * ExteriorAlgebra.ι k (dlog k u) = 0 ∧
    ExteriorAlgebra.ι k (dlog k u) * ExteriorAlgebra.ι k (dlog k v) =
      -(ExteriorAlgebra.ι k (dlog k v) * ExteriorAlgebra.ι k (dlog k u)) ∧
    ExteriorAlgebra.ι k (dlog k (u ^ p)) = 0 ∧
    ((u : k) + (v : k) = 1 →
      ExteriorAlgebra.ι k (dlog k u) * ExteriorAlgebra.ι k (dlog k v) = 0) := by
  refine ⟨ExteriorAlgebra.ι_sq_zero (dlog k u), ?_, ?_, ?_⟩
  · have hsum : ExteriorAlgebra.ι k (dlog k u + dlog k v) *
        ExteriorAlgebra.ι k (dlog k u + dlog k v) = 0 :=
      ExteriorAlgebra.ι_sq_zero _
    rw [map_add, mul_add, add_mul, add_mul,
      ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  · rw [dlog_pow_p p k u, map_zero]
  · intro huv
    have hv_eq : (v : k) = 1 - (u : k) := eq_sub_of_add_eq' huv
    have hDv : KaehlerDifferential.D ℤ k (v : k) = -(KaehlerDifferential.D ℤ k (u : k)) := by
      rw [hv_eq, map_sub, Derivation.map_one_eq_zero, zero_sub]
    have hdlog_v : dlog k v = (-(v : k)⁻¹ * (u : k)) • dlog k u := by
      unfold dlog
      rw [hDv, smul_neg, smul_smul, neg_mul, neg_mul, mul_assoc, mul_inv_cancel₀ u.ne_zero,
        mul_one, neg_smul]
    rw [hdlog_v, map_smul, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]

end OMA.P_mo_365782

theorem OMA.solution : type_of% @OMA.S_mo_365782.main := by
  intro p _ k _ _
  exact ⟨
    OMA.P_mo_365782.reduced_pow_p_eq_one p,
    OMA.P_mo_365782.powPGroupHom_injective p k,
    OMA.P_mo_365782.dualNumber_muP_embedding p k,
    OMA.P_mo_365782.kummer_cover_finrank_and_root p k,
    OMA.P_mo_365782.irreducible_kummerPoly_iff p k,
    OMA.P_mo_365782.kummer_torsor_iso_iff p k,
    OMA.P_mo_365782.quotient_pow_p_eq_one p k,
    OMA.P_mo_365782.range_eq_top_iff_surjective_frobenius p k,
    ⟨OMA.P_mo_365782.dlog_one k,
     OMA.P_mo_365782.dlog_mul k,
     OMA.P_mo_365782.dlog_pow_p p k,
     OMA.P_mo_365782.dlog_eq_zero_iff p k⟩,
    OMA.P_mo_365782.exterior_dlog_props p k
  ⟩
