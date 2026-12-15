import OMAStatements.S_mo_486363
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Eval

namespace OMA.P_mo_486363

open OMA.S_mo_486363

/-! ## Section 1: General radical-ideal transfer lemmas -/

private theorem pow_sub_pow_mem_of_mem {R : Type*} [CommRing R] {J : Ideal R} {x y : R}
    (hy : y ∈ J) (b : Nat) : x ^ b - (x - y) ^ b ∈ J := by
  induction b with
  | zero =>
    simp
  | succ n ih =>
    have hident :
        x ^ (n + 1) - (x - y) ^ (n + 1) =
          x * (x ^ n - (x - y) ^ n) + y * (x - y) ^ n := by
      ring
    rw [hident]
    exact J.add_mem (J.mul_mem_left x ih) (J.mul_mem_right ((x - y) ^ n) hy)

private theorem pow_mem_of_sub_pow_mem {R : Type*} [CommRing R] {J : Ideal R} {x y : R} {b : Nat}
    (hy : y ∈ J) (hsub : (x - y) ^ b ∈ J) : x ^ b ∈ J := by
  have hdiff := pow_sub_pow_mem_of_mem (x := x) hy b
  have hsum : x ^ b = (x ^ b - (x - y) ^ b) + (x - y) ^ b := by abel
  rw [hsum]
  exact J.add_mem hdiff hsub

private theorem radical_map_eq_of_radical_eq {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {I J : Ideal R} (h : J.radical = I.radical) :
    (Ideal.map φ J).radical = (Ideal.map φ I).radical := by
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    have hrad : x ∈ I.radical := by
      rw [← h]
      exact Ideal.le_radical hx
    rcases hrad with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.mem_map_of_mem φ hn
  · rw [Ideal.radical_le_radical_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    have hrad : x ∈ J.radical := by
      rw [h]
      exact Ideal.le_radical hx
    rcases hrad with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.mem_map_of_mem φ hn

private theorem setTheoreticGen_map {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {I : Ideal R} {s : Nat} (hI : IsSetTheoreticGen I s) :
    IsSetTheoreticGen (Ideal.map φ I) s := by
  rcases hI with ⟨f, hf⟩
  refine ⟨fun i => φ (f i), ?_⟩
  have hrange : Set.range (fun i => φ (f i)) = φ '' Set.range f := by
    ext y
    simp
  rw [hrange, ← Ideal.map_span]
  exact radical_map_eq_of_radical_eq φ hf

private theorem setTheoreticGen_of_surjective_comp {R2 R1 A : Type*}
    [CommRing R2] [CommRing R1] [CommRing A]
    (psi : R2 →+* R1) (pi1 : R1 →+* A) (pi2 : R2 →+* A)
    (hsurj : Function.Surjective psi) (hcomp : pi1.comp psi = pi2)
    {r s : Nat}
    (hker_psi : IsSetTheoreticGen (RingHom.ker psi) r)
    (hker_pi1 : IsSetTheoreticGen (RingHom.ker pi1) s) :
    IsSetTheoreticGen (RingHom.ker pi2) (s + r) := by
  rcases hker_psi with ⟨h, hh⟩
  rcases hker_pi1 with ⟨f, hf⟩
  let g : Fin s → R2 := fun i => Classical.choose (hsurj (f i))
  have hg : ∀ i : Fin s, psi (g i) = f i := fun i => Classical.choose_spec (hsurj (f i))
  let u : Fin (s + r) → R2 := fun k =>
    if hk : k.1 < s then g ⟨k.1, hk⟩ else h ⟨k.1 - s, by omega⟩
  have hspan_g : Ideal.span (Set.range g) ≤ Ideal.span (Set.range u) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply Ideal.subset_span
    refine ⟨⟨i.1, by omega⟩, ?_⟩
    simp [u, i.2]
  have hspan_h : Ideal.span (Set.range h) ≤ Ideal.span (Set.range u) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    apply Ideal.subset_span
    refine ⟨⟨s + j.1, by omega⟩, ?_⟩
    have hnotlt : ¬ (s + j.1 < s) := by omega
    have hsub : s + j.1 - s = j.1 := by omega
    simp [u, hnotlt, hsub]
  refine ⟨u, ?_⟩
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.1 < s
    · simp only [u, hk, ↓reduceDIte]
      have hfi : f ⟨k.1, hk⟩ ∈ (RingHom.ker pi1).radical := by
        rw [← hf]
        exact Ideal.le_radical (Ideal.subset_span ⟨⟨k.1, hk⟩, rfl⟩)
      rcases hfi with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      rw [RingHom.mem_ker, ← hcomp, RingHom.comp_apply, map_pow, hg]
      exact hd
    · simp only [u, hk, ↓reduceDIte]
      have hhj : h ⟨k.1 - s, by omega⟩ ∈ (RingHom.ker psi).radical := by
        rw [← hh]
        exact Ideal.le_radical (Ideal.subset_span ⟨⟨k.1 - s, by omega⟩, rfl⟩)
      rcases hhj with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      rw [RingHom.mem_ker, ← hcomp, RingHom.comp_apply]
      rw [RingHom.mem_ker] at hd
      rw [hd, map_zero]
  · rw [Ideal.radical_le_radical_iff]
    intro x hx
    have hpsix : psi x ∈ (Ideal.span (Set.range f)).radical := by
      rw [hf]
      apply Ideal.le_radical
      rw [RingHom.mem_ker]
      rw [RingHom.mem_ker, ← hcomp, RingHom.comp_apply] at hx
      exact hx
    rcases hpsix with ⟨a, ha⟩
    have hrange_f : Set.range f = psi '' Set.range g := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨g i, ⟨i, rfl⟩, hg i⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hg i).symm⟩
    have ha_map : psi (x ^ a) ∈ Ideal.map psi (Ideal.span (Set.range g)) := by
      rw [Ideal.map_span, ← hrange_f, map_pow]
      exact ha
    rw [Ideal.mem_map_iff_of_surjective psi hsurj] at ha_map
    rcases ha_map with ⟨y, hy_g, hy_eq⟩
    have hdiff_ker : x ^ a - y ∈ (Ideal.span (Set.range h)).radical := by
      rw [hh]
      apply Ideal.le_radical
      rw [RingHom.mem_ker, map_sub, hy_eq, sub_self]
    rcases hdiff_ker with ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [pow_mul]
    exact pow_mem_of_sub_pow_mem (hspan_g hy_g) (hspan_h hb)

private theorem setTheoreticGen_down_of_section {R R' A : Type*}
    [CommRing R] [CommRing R'] [CommRing A]
    (iota : R →+* R') (ev : R' →+* R) (pi : R →+* A) (pi' : R' →+* A)
    (heviota : ev.comp iota = RingHom.id R)
    (hpi_iota : pi'.comp iota = pi)
    (hpi_ev : pi.comp ev = pi')
    {t : Nat} (hI' : IsSetTheoreticGen (RingHom.ker pi') t) :
    IsSetTheoreticGen (RingHom.ker pi) t := by
  rcases hI' with ⟨f, hf⟩
  refine ⟨fun i => ev (f i), ?_⟩
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi : f i ∈ (RingHom.ker pi').radical := by
      rw [← hf]
      exact Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)
    rcases hfi with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [RingHom.mem_ker, ← map_pow, ← RingHom.comp_apply, hpi_ev]
    exact hd
  · rw [Ideal.radical_le_radical_iff]
    intro x hx
    have hiota : iota x ∈ (Ideal.span (Set.range f)).radical := by
      rw [hf]
      apply Ideal.le_radical
      rw [RingHom.mem_ker, ← RingHom.comp_apply, hpi_iota]
      exact hx
    rcases hiota with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    have hrange : Set.range (fun i => ev (f i)) = ev '' Set.range f := by
      ext z; simp
    rw [hrange, ← Ideal.map_span]
    have hxd : x ^ d = ev ((iota x) ^ d) := by
      rw [map_pow, ← RingHom.comp_apply, heviota, RingHom.id_apply]
    rw [hxd]
    exact Ideal.mem_map_of_mem ev hd

/-! ## Section 2: Single-variable polynomial extension (Part 1) -/

private theorem poly_sub_eval_mem_span {R : Type*} [CommRing R] (r : R) (p : Polynomial R) :
    p - Polynomial.C (Polynomial.eval r p) ∈ Ideal.span {Polynomial.X - Polynomial.C r} := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp
  | add p q ihp ihq =>
    have hlin : (p + q) - Polynomial.C (Polynomial.eval r (p + q)) =
        (p - Polynomial.C (Polynomial.eval r p)) + (q - Polynomial.C (Polynomial.eval r q)) := by
      rw [Polynomial.eval_add, map_add]
      abel
    rw [hlin]
    exact Ideal.add_mem _ ihp ihq
  | monomial n a ih =>
    have hstep :
        Polynomial.C a * Polynomial.X ^ (n + 1) -
          Polynomial.C (Polynomial.eval r (Polynomial.C a * Polynomial.X ^ (n + 1))) =
        (Polynomial.C a * Polynomial.X ^ n) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C r *
            (Polynomial.C a * Polynomial.X ^ n -
              Polynomial.C (Polynomial.eval r (Polynomial.C a * Polynomial.X ^ n))) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        pow_succ, map_mul, map_pow]
      ring
    rw [hstep]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      (Ideal.mul_mem_left _ _ ih)

private theorem poly_ker_eval {R : Type*} [CommRing R] (r : R) :
    RingHom.ker (Polynomial.evalRingHom r) = Ideal.span {Polynomial.X - Polynomial.C r} := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have hmem := poly_sub_eval_mem_span r p
    have hev : Polynomial.eval r p = 0 := hp
    rw [hev, map_zero, sub_zero] at hmem
    exact hmem
  · rw [Ideal.span_le]
    rintro _ rfl
    simp [RingHom.mem_ker]

private theorem polyExtHom_apply_eq {R A : Type*} [CommRing R] [CommRing A]
    (pi : R →+* A) (r : R) (p : Polynomial R) :
    polyExtHom pi r p = pi (Polynomial.eval r p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [polyExtHom]
  | add p1 p2 ih1 ih2 =>
    simp only [map_add, Polynomial.eval_add, ih1, ih2]
  | monomial n a ih =>
    have hx : polyExtHom pi r Polynomial.X = pi r := by
      simp [polyExtHom]
    have hc : polyExtHom pi r (Polynomial.C a) = pi a := by
      simp [polyExtHom]
    simp only [map_mul, map_pow, hx, hc, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]

private theorem poly_ext_ker_eq {R A : Type*} [CommRing R] [CommRing A]
    (pi : R →+* A) (r : R) :
    RingHom.ker (polyExtHom pi r) =
      Ideal.map Polynomial.C (RingHom.ker pi) ⊔ Ideal.span {Polynomial.X - Polynomial.C r} := by
  apply le_antisymm
  · intro p hp
    have hdecomp : p = Polynomial.C (Polynomial.eval r p) +
        (p - Polynomial.C (Polynomial.eval r p)) := by abel
    rw [hdecomp]
    apply Ideal.add_mem
    · apply Ideal.mem_sup_left
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker] at hp ⊢
      rw [← polyExtHom_apply_eq pi r p]
      exact hp
    · exact Ideal.mem_sup_right (poly_sub_eval_mem_span r p)
  · rw [sup_le_iff]
    constructor
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.mem_ker]
      simpa [polyExtHom] using hc
    · rw [Ideal.span_le]
      rintro _ rfl
      simp [RingHom.mem_ker, polyExtHom]

private theorem poly_ext_sandwich {R A : Type*} [CommRing R] [CommRing A]
    (pi : R →+* A) (r : R) :
    (RingHom.ker (polyExtHom pi r) =
      Ideal.map Polynomial.C (RingHom.ker pi) ⊔ Ideal.span {Polynomial.X - Polynomial.C r}) ∧
    (∀ s : Nat, IsSetTheoreticGen (RingHom.ker pi) s →
      IsSetTheoreticGen (RingHom.ker (polyExtHom pi r)) (s + 1)) ∧
    (∀ t : Nat, IsSetTheoreticGen (RingHom.ker (polyExtHom pi r)) t →
      IsSetTheoreticGen (RingHom.ker pi) t) := by
  let ev : Polynomial R →+* R := Polynomial.evalRingHom r
  have hev_C : ev.comp Polynomial.C = RingHom.id R := by
    ext a
    simp [ev]
  have hpi_ev : pi.comp ev = polyExtHom pi r := by
    ext p
    exact (polyExtHom_apply_eq pi r p).symm
  have hpi_C : (polyExtHom pi r).comp Polynomial.C = pi := by
    ext a
    simp [polyExtHom]
  have hsurj_ev : Function.Surjective ev := fun a => ⟨Polynomial.C a, by simp [ev]⟩
  have hker_ev : IsSetTheoreticGen (RingHom.ker ev) 1 := by
    refine ⟨fun _ => Polynomial.X - Polynomial.C r, ?_⟩
    have hrange : Set.range (fun _ : Fin 1 => Polynomial.X - Polynomial.C r) =
        {Polynomial.X - Polynomial.C r} := by
      ext x
      simp
    rw [hrange, ← poly_ker_eval r]
  refine ⟨poly_ext_ker_eq pi r, ?_, ?_⟩
  · intro s hs
    exact setTheoreticGen_of_surjective_comp ev pi (polyExtHom pi r) hsurj_ev hpi_ev hker_ev hs
  · intro t ht
    exact setTheoreticGen_down_of_section Polynomial.C ev pi (polyExtHom pi r)
      hev_C hpi_C hpi_ev ht

/-! ## Section 3: Multi-variable polynomial extension (Part 2) -/

private theorem mvPoly_sub_eval_mem_span {R : Type*} [CommRing R] {r : Nat}
    (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    f - MvPolynomial.C (MvPolynomial.eval₂Hom (RingHom.id R) p f) ∈
      Ideal.span (Set.range (fun j : Fin r => MvPolynomial.X j - MvPolynomial.C (p j))) := by
  let J := Ideal.span (Set.range (fun j : Fin r => MvPolynomial.X j - MvPolynomial.C (p j)))
  let ev := MvPolynomial.eval₂Hom (RingHom.id R) p
  change f - MvPolynomial.C (ev f) ∈ J
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [ev]
  | add f1 f2 ih1 ih2 =>
    have hlin : (f1 + f2) - MvPolynomial.C (ev (f1 + f2)) =
        (f1 - MvPolynomial.C (ev f1)) + (f2 - MvPolynomial.C (ev f2)) := by
      rw [map_add, map_add]
      abel
    rw [hlin]
    exact J.add_mem ih1 ih2
  | mul_X f1 j ih =>
    have hstep :
        f1 * MvPolynomial.X j - MvPolynomial.C (ev (f1 * MvPolynomial.X j)) =
          f1 * (MvPolynomial.X j - MvPolynomial.C (p j)) +
            (f1 - MvPolynomial.C (ev f1)) * MvPolynomial.C (p j) := by
      have hev_mul : ev (f1 * MvPolynomial.X j) = ev f1 * p j := by
        simp [ev]
      rw [hev_mul, map_mul]
      ring
    rw [hstep]
    exact J.add_mem
      (J.mul_mem_left f1 (Ideal.subset_span ⟨j, rfl⟩))
      (J.mul_mem_right (MvPolynomial.C (p j)) ih)

private theorem mvPoly_ker_eval {R : Type*} [CommRing R] {r : Nat} (p : Fin r → R) :
    RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id R) p) =
      Ideal.span (Set.range (fun j : Fin r => MvPolynomial.X j - MvPolynomial.C (p j))) := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hmem := mvPoly_sub_eval_mem_span p f
    rw [hf, map_zero, sub_zero] at hmem
    exact hmem
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker]

private theorem mvPoly_ext_sandwich {R A : Type*} [CommRing R] [CommRing A]
    (r : Nat) (pi : R →+* A) (p : Fin r → R) :
    (∀ s : Nat, IsSetTheoreticGen (RingHom.ker pi) s →
      IsSetTheoreticGen (RingHom.ker (mvPolyExtHom pi p)) (s + r)) ∧
    (∀ t : Nat, IsSetTheoreticGen (RingHom.ker (mvPolyExtHom pi p)) t →
      IsSetTheoreticGen (RingHom.ker pi) t) := by
  let ev : MvPolynomial (Fin r) R →+* R := MvPolynomial.eval₂Hom (RingHom.id R) p
  have hev_C : ev.comp MvPolynomial.C = RingHom.id R := by
    ext a
    simp [ev]
  have hpi_ev : pi.comp ev = mvPolyExtHom pi p := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev, mvPolyExtHom]
    · intro j
      simp [ev, mvPolyExtHom]
  have hpi_C : (mvPolyExtHom pi p).comp MvPolynomial.C = pi := by
    ext a
    simp [mvPolyExtHom]
  have hsurj_ev : Function.Surjective ev := fun a => ⟨MvPolynomial.C a, by simp [ev]⟩
  have hker_ev : IsSetTheoreticGen (RingHom.ker ev) r := by
    refine ⟨fun j => MvPolynomial.X j - MvPolynomial.C (p j), ?_⟩
    rw [← mvPoly_ker_eval p]
  refine ⟨?_, ?_⟩
  · intro s hs
    exact setTheoreticGen_of_surjective_comp ev pi (mvPolyExtHom pi p) hsurj_ev hpi_ev hker_ev hs
  · intro t ht
    exact setTheoreticGen_down_of_section MvPolynomial.C ev pi (mvPolyExtHom pi p)
      hev_C hpi_C hpi_ev ht

/-! ## Section 4: Two-presentation comparison (Part 3) -/

private theorem two_presentations_bound {k A : Type}
    [CommRing k] [CommRing A] [Algebra k A] (N m : Nat)
    (pi1 : MvPolynomial (Fin N) k →ₐ[k] A) (pi2 : MvPolynomial (Fin m) k →ₐ[k] A)
    (hsurj1 : Function.Surjective pi1) (hsurj2 : Function.Surjective pi2)
    (s : Nat) (hs : IsSetTheoreticGen (RingHom.ker pi1.toRingHom) s) :
    IsSetTheoreticGen (RingHom.ker pi2.toRingHom) (s + m) := by
  let p : Fin m → MvPolynomial (Fin N) k :=
    fun j => Classical.choose (hsurj1 (pi2 (MvPolynomial.X j)))
  have hp : ∀ j : Fin m, pi1 (p j) = pi2 (MvPolynomial.X j) :=
    fun j => Classical.choose_spec (hsurj1 (pi2 (MvPolynomial.X j)))
  let q : Fin N → MvPolynomial (Fin m) k :=
    fun i => Classical.choose (hsurj2 (pi1 (MvPolynomial.X i)))
  have hq : ∀ i : Fin N, pi2 (q i) = pi1 (MvPolynomial.X i) :=
    fun i => Classical.choose_spec (hsurj2 (pi1 (MvPolynomial.X i)))
  let pi12 : MvPolynomial (Fin m) (MvPolynomial (Fin N) k) →+* A :=
    mvPolyExtHom pi1.toRingHom p
  have h12 : IsSetTheoreticGen (RingHom.ker pi12) (s + m) :=
    (mvPoly_ext_sandwich m pi1.toRingHom p).1 s hs
  let iota : MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) (MvPolynomial (Fin N) k) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) MvPolynomial.X
  let evBase : MvPolynomial (Fin N) k →+* MvPolynomial (Fin m) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C q
  let ev : MvPolynomial (Fin m) (MvPolynomial (Fin N) k) →+* MvPolynomial (Fin m) k :=
    MvPolynomial.eval₂Hom evBase MvPolynomial.X
  have heviota : ev.comp iota = RingHom.id (MvPolynomial (Fin m) k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ev, evBase, iota]
    · intro j
      simp [ev, iota]
  have hpi_iota : pi12.comp iota = pi2.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : pi1 (MvPolynomial.C c) = algebraMap k A c := pi1.commutes c
      have h2 : pi2 (MvPolynomial.C c) = algebraMap k A c := pi2.commutes c
      simp [pi12, mvPolyExtHom, iota, h1, h2]
    · intro j
      simp [pi12, mvPolyExtHom, iota, hp j]
  have hpi2_evBase : pi2.toRingHom.comp evBase = pi1.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : pi1 (MvPolynomial.C c) = algebraMap k A c := pi1.commutes c
      have h2 : pi2 (MvPolynomial.C c) = algebraMap k A c := pi2.commutes c
      simp [evBase, h1, h2]
    · intro i
      simp [evBase, hq i]
  have hpi_ev : pi2.toRingHom.comp ev = pi12 := by
    apply MvPolynomial.ringHom_ext
    · intro g
      simp only [RingHom.comp_apply, ev, MvPolynomial.eval₂Hom_C, pi12, mvPolyExtHom]
      have hg := RingHom.congr_fun hpi2_evBase g
      simpa using hg
    · intro j
      simp [ev, pi12, mvPolyExtHom, hp j]
  exact setTheoreticGen_down_of_section iota ev pi2.toRingHom pi12 heviota hpi_iota hpi_ev h12

/-! ## Section 5: Sharpness witness for affine line in A^2 and A^3 (Part 4b) -/

private theorem affine_line_A2_gen (k : Type) [CommRing k] :
    IsSetTheoreticGen
      (RingHom.ker
        (MvPolynomial.eval₂Hom (Polynomial.C : k →+* Polynomial k) (fun i : Fin 2 => match i with
          | ⟨0, _⟩ => Polynomial.X
          | ⟨1, _⟩ => Polynomial.X ^ 2))) 1 := by
  let pi1 : MvPolynomial (Fin 2) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => match i with
      | ⟨0, _⟩ => Polynomial.X
      | ⟨1, _⟩ => Polynomial.X ^ 2)
  let f : Fin 1 → MvPolynomial (Fin 2) k :=
    fun _ => MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2
  let J := Ideal.span (Set.range f)
  let lift : Polynomial k →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  have hliftX : lift Polynomial.X = MvPolynomial.X 0 := by
    simp [lift, Polynomial.eval₂RingHom]
  have hmem : ∀ g : MvPolynomial (Fin 2) k, g - lift (pi1 g) ∈ J := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      simp [pi1, lift]
    | add g1 g2 ih1 ih2 =>
      have hlin : (g1 + g2) - lift (pi1 (g1 + g2)) =
          (g1 - lift (pi1 g1)) + (g2 - lift (pi1 g2)) := by
        rw [map_add, map_add]
        abel
      rw [hlin]
      exact J.add_mem ih1 ih2
    | mul_X g1 i ih =>
      match i with
      | ⟨0, _⟩ =>
        have hstep : g1 * MvPolynomial.X 0 - lift (pi1 (g1 * MvPolynomial.X 0)) =
            (g1 - lift (pi1 g1)) * MvPolynomial.X 0 := by
          have hx : pi1 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ 0
          rw [map_mul, hx, map_mul, hliftX]
          ring
        change g1 * MvPolynomial.X 0 - lift (pi1 (g1 * MvPolynomial.X 0)) ∈ J
        rw [hstep]
        exact J.mul_mem_right _ ih
      | ⟨1, _⟩ =>
        have hstep : g1 * MvPolynomial.X 1 - lift (pi1 (g1 * MvPolynomial.X 1)) =
            g1 * (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) +
              (g1 - lift (pi1 g1)) * MvPolynomial.X 0 ^ 2 := by
          have hx : pi1 (MvPolynomial.X 1) = Polynomial.X ^ 2 := MvPolynomial.eval₂Hom_X' _ _ 1
          rw [map_mul, hx, map_mul, map_pow, hliftX]
          ring
        change g1 * MvPolynomial.X 1 - lift (pi1 (g1 * MvPolynomial.X 1)) ∈ J
        rw [hstep]
        exact J.add_mem
          (J.mul_mem_left g1 (Ideal.subset_span ⟨0, rfl⟩))
          (J.mul_mem_right _ ih)
  have hker : J = RingHom.ker pi1 := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, rfl⟩
      have hx0 : pi1 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ 0
      have hx1 : pi1 (MvPolynomial.X 1) = Polynomial.X ^ 2 := MvPolynomial.eval₂Hom_X' _ _ 1
      change pi1 (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) = 0
      rw [map_sub, map_pow, hx1, hx0, sub_self]
    · intro g hg
      rw [RingHom.mem_ker] at hg
      have h := hmem g
      rw [hg, map_zero, sub_zero] at h
      exact h
  exact ⟨f, congrArg Ideal.radical hker⟩

private theorem affine_line_A3_gen (k : Type) [CommRing k] :
    IsSetTheoreticGen
      (RingHom.ker
        (MvPolynomial.eval₂Hom (Polynomial.C : k →+* Polynomial k) (fun i : Fin 3 => match i with
          | ⟨0, _⟩ => Polynomial.X
          | ⟨1, _⟩ => Polynomial.X ^ 2
          | ⟨2, _⟩ => Polynomial.X ^ 3))) 2 := by
  let pi2 : MvPolynomial (Fin 3) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => match i with
      | ⟨0, _⟩ => Polynomial.X
      | ⟨1, _⟩ => Polynomial.X ^ 2
      | ⟨2, _⟩ => Polynomial.X ^ 3)
  let f : Fin 2 → MvPolynomial (Fin 3) k := fun j => match j with
    | ⟨0, _⟩ => MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2
    | ⟨1, _⟩ => MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3
  let J := Ideal.span (Set.range f)
  let lift : Polynomial k →+* MvPolynomial (Fin 3) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  have hliftX : lift Polynomial.X = MvPolynomial.X 0 := by
    simp [lift, Polynomial.eval₂RingHom]
  have hmem : ∀ g : MvPolynomial (Fin 3) k, g - lift (pi2 g) ∈ J := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      simp [pi2, lift]
    | add g1 g2 ih1 ih2 =>
      have hlin : (g1 + g2) - lift (pi2 (g1 + g2)) =
          (g1 - lift (pi2 g1)) + (g2 - lift (pi2 g2)) := by
        rw [map_add, map_add]
        abel
      rw [hlin]
      exact J.add_mem ih1 ih2
    | mul_X g1 i ih =>
      match i with
      | ⟨0, _⟩ =>
        have hstep : g1 * MvPolynomial.X 0 - lift (pi2 (g1 * MvPolynomial.X 0)) =
            (g1 - lift (pi2 g1)) * MvPolynomial.X 0 := by
          have hx : pi2 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ 0
          rw [map_mul, hx, map_mul, hliftX]
          ring
        change g1 * MvPolynomial.X 0 - lift (pi2 (g1 * MvPolynomial.X 0)) ∈ J
        rw [hstep]
        exact J.mul_mem_right _ ih
      | ⟨1, _⟩ =>
        have hstep : g1 * MvPolynomial.X 1 - lift (pi2 (g1 * MvPolynomial.X 1)) =
            g1 * (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) +
              (g1 - lift (pi2 g1)) * MvPolynomial.X 0 ^ 2 := by
          have hx : pi2 (MvPolynomial.X 1) = Polynomial.X ^ 2 := MvPolynomial.eval₂Hom_X' _ _ 1
          rw [map_mul, hx, map_mul, map_pow, hliftX]
          ring
        change g1 * MvPolynomial.X 1 - lift (pi2 (g1 * MvPolynomial.X 1)) ∈ J
        rw [hstep]
        exact J.add_mem
          (J.mul_mem_left g1 (Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩))
          (J.mul_mem_right _ ih)
      | ⟨2, _⟩ =>
        have hstep : g1 * MvPolynomial.X 2 - lift (pi2 (g1 * MvPolynomial.X 2)) =
            g1 * (MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3) +
              (g1 - lift (pi2 g1)) * MvPolynomial.X 0 ^ 3 := by
          have hx : pi2 (MvPolynomial.X 2) = Polynomial.X ^ 3 := MvPolynomial.eval₂Hom_X' _ _ 2
          rw [map_mul, hx, map_mul, map_pow, hliftX]
          ring
        change g1 * MvPolynomial.X 2 - lift (pi2 (g1 * MvPolynomial.X 2)) ∈ J
        rw [hstep]
        exact J.add_mem
          (J.mul_mem_left g1 (Ideal.subset_span ⟨⟨1, by omega⟩, rfl⟩))
          (J.mul_mem_right _ ih)
  have hker : J = RingHom.ker pi2 := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hx0 : pi2 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ 0
      match j with
      | ⟨0, _⟩ =>
        have hx1 : pi2 (MvPolynomial.X 1) = Polynomial.X ^ 2 := MvPolynomial.eval₂Hom_X' _ _ 1
        change pi2 (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) = 0
        rw [map_sub, map_pow, hx1, hx0, sub_self]
      | ⟨1, _⟩ =>
        have hx2 : pi2 (MvPolynomial.X 2) = Polynomial.X ^ 3 := MvPolynomial.eval₂Hom_X' _ _ 2
        change pi2 (MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3) = 0
        rw [map_sub, map_pow, hx2, hx0, sub_self]
    · intro g hg
      rw [RingHom.mem_ker] at hg
      have h := hmem g
      rw [hg, map_zero, sub_zero] at h
      exact h
  exact ⟨f, congrArg Ideal.radical hker⟩

end OMA.P_mo_486363

theorem OMA.solution : type_of% @OMA.S_mo_486363.main := by
  open OMA.S_mo_486363 OMA.P_mo_486363 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R A _ _ pi r
    exact poly_ext_sandwich pi r
  · intro R A _ _ r pi p
    exact mvPoly_ext_sandwich r pi p
  · intro k A _ _ _ N m pi1 pi2 hsurj1 hsurj2
    refine ⟨?_, ?_⟩
    · intro s hs
      exact two_presentations_bound N m pi1 pi2 hsurj1 hsurj2 s hs
    · intro psi r hsurj_psi hcomp hker_psi s hs
      have hcomp_ring : pi1.toRingHom.comp psi.toRingHom = pi2.toRingHom :=
        congrArg AlgHom.toRingHom hcomp
      exact setTheoreticGen_of_surjective_comp psi.toRingHom pi1.toRingHom pi2.toRingHom
        hsurj_psi hcomp_ring hker_psi hs
  · intro R _ S I s hs
    exact setTheoreticGen_map (algebraMap R (Localization S)) hs
  · intro k _
    exact ⟨affine_line_A2_gen k, affine_line_A3_gen k⟩
