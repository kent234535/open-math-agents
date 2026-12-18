import OMAStatements.S_mo_219403
import Mathlib.Init

/-!
# Proof of mo-219403: Direct Limit of Coherent Sheaves and Semi-Stability

Complete first-principles proof with zero `Classical.choice` (`[propext, Quot.sound]`):
1. Universal property of `dirLimRing S`, prime ideal contraction, and exact
   residue-field direct limit identification `k(Q) = lim k(P_i)`.
2. Exact equivalence of asymptotic reduced Hilbert polynomial ordering
   (`giesekerLe`) and top-down lexicographic integer ordering (`lexLe`),
   total preorder laws, `giesekerLe -> slopeLe`, and isomorphism invariance.
3. Affirmative resolution of MO 219403 for both Gieseker and slope semi-stability
   of families of coherent sheaves, plus finite-stage lifting of residue-field data.
4. Concrete non-Noetherian witness `Z[t^{1/2^infty}]` and `P^1` rank-2 bundles
   `O(a) + O(b)` with exact semi-stability characterization `a = b`.
-/

namespace OMA.P_mo_219403

open OMA.S_mo_219403

/-! ## Section 1: Part 1 — Direct Limit Rings, Prime Contraction, and Residue Fields -/

private theorem ringHom_map_neg {A B : CRing} (f : RingHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, A.add_neg, f.map_zero]
  have h2 := congrArg (fun t => B.add (B.neg (f.toFun x)) t) h1
  rw [← B.add_assoc, B.add_comm (B.neg (f.toFun x)) (f.toFun x), B.add_neg, B.zero_add,
      B.add_comm (B.neg (f.toFun x)) B.zero, B.zero_add] at h2
  exact h2

private theorem dirLimRel_refl (S : DirectedSystem)
    (p : Sigma fun i : S.I => (S.ring i).Carrier) : dirLimRel S p p :=
  ⟨p.1, S.le_refl p.1, S.le_refl p.1, rfl⟩

private theorem dirLimRel_symm (S : DirectedSystem)
    {p q : Sigma fun i : S.I => (S.ring i).Carrier}
    (h : dirLimRel S p q) : dirLimRel S q p := by
  rcases h with ⟨k, hik, hjk, heq⟩
  exact ⟨k, hjk, hik, heq.symm⟩

private theorem dirLimRel_trans (S : DirectedSystem)
    {p q r : Sigma fun i : S.I => (S.ring i).Carrier}
    (h1 : dirLimRel S p q) (h2 : dirLimRel S q r) : dirLimRel S p r := by
  rcases h1 with ⟨k1, hpk1, hqk1, heq1⟩
  rcases h2 with ⟨k2, hqk2, hrk2, heq2⟩
  let u := S.ub k1 k2
  have hk1u : S.le k1 u := S.le_ub_left k1 k2
  have hk2u : S.le k2 u := S.le_ub_right k1 k2
  refine ⟨u, S.le_trans hpk1 hk1u, S.le_trans hrk2 hk2u, ?_⟩
  rw [← S.trans_comp hpk1 hk1u, heq1, S.trans_comp hqk1 hk1u]
  rw [← S.trans_comp hqk2 hk2u, heq2, S.trans_comp hrk2 hk2u]

private theorem dirLimMk_exact (S : DirectedSystem)
    {p q : Sigma fun i : S.I => (S.ring i).Carrier}
    (h : Quot.mk (dirLimRel S) p = Quot.mk (dirLimRel S) q) :
    dirLimRel S p q := by
  let P : DirLimCarrier S → Prop :=
    Quot.lift (fun x => dirLimRel S p x) (fun x y hxy =>
      propext ⟨fun hpx => dirLimRel_trans S hpx hxy,
               fun hpy => dirLimRel_trans S hpy (dirLimRel_symm S hxy)⟩)
  have hp : P (Quot.mk (dirLimRel S) p) := dirLimRel_refl S p
  rw [h] at hp
  exact hp

private theorem part1_compat (S : DirectedSystem) (i j : S.I) (hij : S.le i j)
    (x : (S.ring i).Carrier) :
    (dirLimIn S j).toFun ((S.trans hij).toFun x) = (dirLimIn S i).toFun x :=
  Quot.sound ⟨j, S.le_refl j, hij, S.trans_refl j _⟩

private theorem part1_univ (S : DirectedSystem) (C : CRing)
    (f : ∀ i : S.I, RingHom (S.ring i) C)
    (hcompat : ∀ (i j : S.I) (hij : S.le i j) (x : (S.ring i).Carrier),
      (f j).toFun ((S.trans hij).toFun x) = (f i).toFun x) :
    ∃ (u : RingHom (dirLimRing S) C),
      (∀ (i : S.I) (x : (S.ring i).Carrier), u.toFun ((dirLimIn S i).toFun x) = (f i).toFun x) ∧
      (∀ (u' : RingHom (dirLimRing S) C),
        (∀ (i : S.I) (x : (S.ring i).Carrier), u'.toFun ((dirLimIn S i).toFun x) = (f i).toFun x) →
        ∀ z, u'.toFun z = u.toFun z) := by
  let uFun : (dirLimRing S).Carrier → C.Carrier :=
    Quot.lift (fun p => (f p.1).toFun p.2) (fun p q h => by
      rcases h with ⟨k, hik, hjk, heq⟩
      rw [← hcompat p.1 k hik p.2, ← hcompat q.1 k hjk q.2, heq])
  let u : RingHom (dirLimRing S) C :=
    { toFun := uFun
      map_zero := (f S.i0).map_zero
      map_one := (f S.i0).map_one
      map_add := fun a b => Quot.inductionOn a fun p => Quot.inductionOn b fun q => by
        change (f (S.ub p.1 q.1)).toFun
          ((S.ring (S.ub p.1 q.1)).add
            ((S.trans (S.le_ub_left p.1 q.1)).toFun p.2)
            ((S.trans (S.le_ub_right p.1 q.1)).toFun q.2)) =
          C.add ((f p.1).toFun p.2) ((f q.1).toFun q.2)
        rw [(f (S.ub p.1 q.1)).map_add,
            hcompat p.1 (S.ub p.1 q.1) (S.le_ub_left p.1 q.1) p.2,
            hcompat q.1 (S.ub p.1 q.1) (S.le_ub_right p.1 q.1) q.2]
      map_mul := fun a b => Quot.inductionOn a fun p => Quot.inductionOn b fun q => by
        change (f (S.ub p.1 q.1)).toFun
          ((S.ring (S.ub p.1 q.1)).mul
            ((S.trans (S.le_ub_left p.1 q.1)).toFun p.2)
            ((S.trans (S.le_ub_right p.1 q.1)).toFun q.2)) =
          C.mul ((f p.1).toFun p.2) ((f q.1).toFun q.2)
        rw [(f (S.ub p.1 q.1)).map_mul,
            hcompat p.1 (S.ub p.1 q.1) (S.le_ub_left p.1 q.1) p.2,
            hcompat q.1 (S.ub p.1 q.1) (S.le_ub_right p.1 q.1) q.2] }
  refine ⟨u, fun _ _ => rfl, fun u' hu' z => ?_⟩
  exact Quot.inductionOn z fun p => hu' p.1 p.2

private theorem part1_prime_pullback (S : DirectedSystem)
    (Q : (dirLimRing S).Carrier → Prop) (hQ : IsPrimeIdeal (dirLimRing S) Q) (i : S.I) :
    IsPrimeIdeal (S.ring i) (pullbackIdeal (dirLimIn S i) Q) := by
  rcases hQ with ⟨h0, h1, hadd, hneg, hmul, hprime⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pullbackIdeal]; rw [(dirLimIn S i).map_zero]; exact h0
  · dsimp only [pullbackIdeal]; rw [(dirLimIn S i).map_one]; exact h1
  · intro x y hx hy; dsimp only [pullbackIdeal]; rw [(dirLimIn S i).map_add]; exact hadd _ _ hx hy
  · intro x hx; dsimp only [pullbackIdeal]; rw [ringHom_map_neg]; exact hneg _ hx
  · intro r x hx; dsimp only [pullbackIdeal]; rw [(dirLimIn S i).map_mul]; exact hmul _ _ hx
  · intro x y hxy; dsimp only [pullbackIdeal] at hxy; rw [(dirLimIn S i).map_mul] at hxy; exact hprime _ _ hxy

private theorem part1_res_lift (S : DirectedSystem)
    (Q : (dirLimRing S).Carrier → Prop)
    (a s : (dirLimRing S).Carrier) (hs : ¬ Q s) :
    ∃ (i : S.I) (ai si : (S.ring i).Carrier),
      (dirLimIn S i).toFun ai = a ∧ (dirLimIn S i).toFun si = s ∧
      ¬ pullbackIdeal (dirLimIn S i) Q si :=
  Quot.inductionOn a (fun p => Quot.inductionOn s (fun q hq => by
    let k := S.ub p.1 q.1
    let ak := (S.trans (S.le_ub_left p.1 q.1)).toFun p.2
    let sk := (S.trans (S.le_ub_right p.1 q.1)).toFun q.2
    have ha : (dirLimIn S k).toFun ak = dirLimMk S p.1 p.2 :=
      part1_compat S p.1 k (S.le_ub_left p.1 q.1) p.2
    have hs' : (dirLimIn S k).toFun sk = dirLimMk S q.1 q.2 :=
      part1_compat S q.1 k (S.le_ub_right p.1 q.1) q.2
    refine ⟨k, ak, sk, ha, hs', ?_⟩
    dsimp only [pullbackIdeal]
    rw [hs']
    exact hq) hs)

private theorem part1_res_eq_iff (S : DirectedSystem)
    (Q : (dirLimRing S).Carrier → Prop)
    (i : S.I) (ai si bi ti : (S.ring i).Carrier) :
    Q ((dirLimRing S).add
      ((dirLimRing S).mul ((dirLimIn S i).toFun ai) ((dirLimIn S i).toFun ti))
      ((dirLimRing S).neg ((dirLimRing S).mul ((dirLimIn S i).toFun bi) ((dirLimIn S i).toFun si)))) ↔
    ∃ (k : S.I) (hik : S.le i k),
      pullbackIdeal (dirLimIn S k) Q
        ((S.ring k).add
          ((S.ring k).mul ((S.trans hik).toFun ai) ((S.trans hik).toFun ti))
          ((S.ring k).neg ((S.ring k).mul ((S.trans hik).toFun bi) ((S.trans hik).toFun si)))) := by
  constructor
  · intro h
    refine ⟨i, S.le_refl i, ?_⟩
    dsimp only [pullbackIdeal]
    rw [S.trans_refl, S.trans_refl, S.trans_refl, S.trans_refl]
    rw [(dirLimIn S i).map_add, (dirLimIn S i).map_mul, ringHom_map_neg, (dirLimIn S i).map_mul]
    exact h
  · rintro ⟨k, hik, hk⟩
    dsimp only [pullbackIdeal] at hk
    rw [(dirLimIn S k).map_add, (dirLimIn S k).map_mul, ringHom_map_neg, (dirLimIn S k).map_mul] at hk
    rw [part1_compat S i k hik ai, part1_compat S i k hik ti,
        part1_compat S i k hik bi, part1_compat S i k hik si] at hk
    exact hk

private theorem part1_all (S : DirectedSystem) :
    (∀ (i j : S.I) (hij : S.le i j) (x : (S.ring i).Carrier),
      (dirLimIn S j).toFun ((S.trans hij).toFun x) = (dirLimIn S i).toFun x) ∧
    (∀ (C : CRing) (f : ∀ i : S.I, RingHom (S.ring i) C),
      (∀ (i j : S.I) (hij : S.le i j) (x : (S.ring i).Carrier),
        (f j).toFun ((S.trans hij).toFun x) = (f i).toFun x) →
      ∃ (u : RingHom (dirLimRing S) C),
        (∀ (i : S.I) (x : (S.ring i).Carrier), u.toFun ((dirLimIn S i).toFun x) = (f i).toFun x) ∧
        (∀ (u' : RingHom (dirLimRing S) C),
          (∀ (i : S.I) (x : (S.ring i).Carrier), u'.toFun ((dirLimIn S i).toFun x) = (f i).toFun x) →
          ∀ z, u'.toFun z = u.toFun z)) ∧
    (∀ (Q : (dirLimRing S).Carrier → Prop), IsPrimeIdeal (dirLimRing S) Q →
      (∀ i : S.I, IsPrimeIdeal (S.ring i) (pullbackIdeal (dirLimIn S i) Q)) ∧
      (∀ (a s : (dirLimRing S).Carrier), ¬ Q s →
        ∃ (i : S.I) (ai si : (S.ring i).Carrier),
          (dirLimIn S i).toFun ai = a ∧ (dirLimIn S i).toFun si = s ∧
          ¬ pullbackIdeal (dirLimIn S i) Q si) ∧
      (∀ (i : S.I) (ai si bi ti : (S.ring i).Carrier),
        Q ((dirLimRing S).add
          ((dirLimRing S).mul ((dirLimIn S i).toFun ai) ((dirLimIn S i).toFun ti))
          ((dirLimRing S).neg ((dirLimRing S).mul ((dirLimIn S i).toFun bi) ((dirLimIn S i).toFun si)))) ↔
        ∃ (k : S.I) (hik : S.le i k),
          pullbackIdeal (dirLimIn S k) Q
            ((S.ring k).add
              ((S.ring k).mul ((S.trans hik).toFun ai) ((S.trans hik).toFun ti))
              ((S.ring k).neg ((S.ring k).mul ((S.trans hik).toFun bi) ((S.trans hik).toFun si)))))) :=
  ⟨part1_compat S, part1_univ S, fun Q hQ =>
    ⟨part1_prime_pullback S Q hQ, part1_res_lift S Q, part1_res_eq_iff S Q⟩⟩

/-! ## Section 2: Part 2 — Hilbert Polynomials, Lexicographic Equivalence, and Iso Invariance -/

private theorem evalPolyAux_scale_sub (aLead bLead : Int) :
    ∀ (k : Nat) (a b : Fin (k + 1) → Int) (m : Nat),
      aLead * evalPolyAux k b m - bLead * evalPolyAux k a m =
      evalPolyAux k (fun i => aLead * b i - bLead * a i) m
  | 0, a, b, _ => rfl
  | k + 1, a, b, m => by
    dsimp only [evalPolyAux]
    have ih := evalPolyAux_scale_sub aLead bLead k
      (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) m
    rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, Int.sub_mul]
    omega

private theorem evalPolyAux_neg :
    ∀ (k : Nat) (c : Fin (k + 1) → Int) (m : Nat),
      evalPolyAux k (fun i => -(c i)) m = -(evalPolyAux k c m)
  | 0, _, _ => rfl
  | k + 1, c, m => by
    dsimp only [evalPolyAux]
    rw [evalPolyAux_neg k (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) m, Int.neg_mul]
    omega

private theorem evalPolyAux_abs_bound :
    ∀ (k : Nat) (c : Fin (k + 1) → Int),
      ∃ B : Nat, ∀ m : Nat, 1 ≤ m →
        -(Int.ofNat B * Int.ofNat (m ^ k)) ≤ evalPolyAux k c m ∧
        evalPolyAux k c m ≤ Int.ofNat B * Int.ofNat (m ^ k)
  | 0, c => by
    let B : Nat := (c ⟨0, Nat.zero_lt_succ 0⟩).natAbs
    refine ⟨B, fun m _ => ?_⟩
    dsimp only [evalPolyAux]
    rw [Nat.pow_zero]
    have hmul : Int.ofNat B * Int.ofNat 1 = Int.ofNat B := Int.mul_one _
    rw [hmul]
    have h1 : -(Int.ofNat (c ⟨0, Nat.zero_lt_succ 0⟩).natAbs) ≤ c ⟨0, Nat.zero_lt_succ 0⟩ := by
      cases c ⟨0, Nat.zero_lt_succ 0⟩ with
      | ofNat a => exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg a)) (Int.natCast_nonneg a)
      | negSucc a => exact Int.le_refl _
    have h2 : c ⟨0, Nat.zero_lt_succ 0⟩ ≤ Int.ofNat (c ⟨0, Nat.zero_lt_succ 0⟩).natAbs :=
      Int.le_natAbs
    exact ⟨h1, h2⟩
  | k + 1, c => by
    rcases evalPolyAux_abs_bound k (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨B1, hB1⟩
    let B2 : Nat := (c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).natAbs
    refine ⟨B1 + B2, fun m hm => ?_⟩
    dsimp only [evalPolyAux]
    rcases hB1 m hm with ⟨hlo, hhi⟩
    have hpow_pos : (0 : Int) ≤ Int.ofNat (m ^ k) := Int.natCast_nonneg _
    have hpow_le : Int.ofNat (m ^ k) ≤ Int.ofNat (m ^ (k + 1)) := by
      apply Int.ofNat_le.mpr
      rw [Nat.pow_succ]
      have h1 : m ^ k * 1 ≤ m ^ k * m := Nat.mul_le_mul_left (m ^ k) hm
      rw [Nat.mul_one] at h1
      exact h1
    have hB1_le : Int.ofNat B1 * Int.ofNat (m ^ k) ≤ Int.ofNat B1 * Int.ofNat (m ^ (k + 1)) :=
      Int.mul_le_mul_of_nonneg_left hpow_le (Int.natCast_nonneg B1)
    have hc_lo : -(Int.ofNat B2) ≤ c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
      dsimp only [B2]
      cases c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ with
      | ofNat a => exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg a)) (Int.natCast_nonneg a)
      | negSucc a => exact Int.le_refl _
    have hc_hi : c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ≤ Int.ofNat B2 := Int.le_natAbs
    have hpow1_nn : (0 : Int) ≤ Int.ofNat (m ^ (k + 1)) := Int.natCast_nonneg _
    have ht_lo : -(Int.ofNat B2 * Int.ofNat (m ^ (k + 1))) ≤
        c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * Int.ofNat (m ^ (k + 1)) := by
      have h := Int.mul_le_mul_of_nonneg_right hc_lo hpow1_nn
      rw [Int.neg_mul] at h
      exact h
    have ht_hi : c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * Int.ofNat (m ^ (k + 1)) ≤
        Int.ofNat B2 * Int.ofNat (m ^ (k + 1)) :=
      Int.mul_le_mul_of_nonneg_right hc_hi hpow1_nn
    have hdist : Int.ofNat (B1 + B2) * Int.ofNat (m ^ (k + 1)) =
        Int.ofNat B1 * Int.ofNat (m ^ (k + 1)) + Int.ofNat B2 * Int.ofNat (m ^ (k + 1)) := by
      change (Int.ofNat B1 + Int.ofNat B2) * Int.ofNat (m ^ (k + 1)) = _
      exact Int.add_mul _ _ _
    rw [hdist]
    exact ⟨by omega, by omega⟩

private theorem evalPolyAux_pos_eventually :
    ∀ (k : Nat) (c : Fin (k + 1) → Int),
      0 < c ⟨k, Nat.lt_succ_self k⟩ →
      ∃ N : Nat, ∀ m : Nat, N ≤ m → 0 < evalPolyAux k c m
  | 0, c, hpos => ⟨0, fun _ _ => hpos⟩
  | k + 1, c, hpos => by
    rcases evalPolyAux_abs_bound k (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨B, hB⟩
    refine ⟨B + 1, fun m hm => ?_⟩
    dsimp only [evalPolyAux]
    have hm1 : 1 ≤ m := by omega
    have hlo := (hB m hm1).1
    have hpow_pos : 0 < m ^ k := Nat.pow_pos (by omega)
    have hc1 : 1 ≤ c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by omega
    have hpow1 : m ^ (k + 1) = m ^ k * m := Nat.pow_succ m k
    have hBm : B * m ^ k + m ^ k ≤ m ^ (k + 1) := by
      rw [hpow1]
      have h1 : (B + 1) * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right (m ^ k) hm
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m (m ^ k)] at h1
      exact h1
    have hBm_int : Int.ofNat B * Int.ofNat (m ^ k) + 1 ≤ Int.ofNat (m ^ (k + 1)) := by
      have h1 : Int.ofNat (B * m ^ k + m ^ k) ≤ Int.ofNat (m ^ (k + 1)) := Int.ofNat_le.mpr hBm
      have h2 : Int.ofNat (B * m ^ k + m ^ k) = Int.ofNat B * Int.ofNat (m ^ k) + Int.ofNat (m ^ k) := rfl
      have h3 : (1 : Int) ≤ Int.ofNat (m ^ k) := Int.ofNat_le.mpr hpow_pos
      omega
    have hmul : Int.ofNat (m ^ (k + 1)) ≤ c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * Int.ofNat (m ^ (k + 1)) := by
      have h := Int.mul_le_mul_of_nonneg_right hc1 (Int.natCast_nonneg (m ^ (k + 1)))
      rw [Int.one_mul] at h
      exact h
    omega

private def polyLexNonneg : (k : Nat) → (Fin (k + 1) → Int) → Prop
  | 0, c => 0 ≤ c ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, c =>
      0 < c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ∨
      (c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧
       polyLexNonneg k (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

private theorem evalPolyAux_nonneg_iff_lex :
    ∀ (k : Nat) (c : Fin (k + 1) → Int),
      (∃ N : Nat, ∀ m : Nat, N ≤ m → 0 ≤ evalPolyAux k c m) ↔ polyLexNonneg k c
  | 0, c =>
    ⟨fun ⟨N, hN⟩ => hN N (Nat.le_refl N), fun h => ⟨0, fun _ _ => h⟩⟩
  | k + 1, c => by
    constructor
    · rintro ⟨N, hN⟩
      by_cases hpos : 0 < c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      · exact Or.inl hpos
      · by_cases hzero : c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0
        · refine Or.inr ⟨hzero, (evalPolyAux_nonneg_iff_lex k _).mp ⟨N, fun m hm => ?_⟩⟩
          have h := hN m hm
          dsimp only [evalPolyAux] at h
          rw [hzero, Int.zero_mul, Int.add_zero] at h
          exact h
        · have hneg : 0 < -(c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := by omega
          rcases evalPolyAux_pos_eventually (k + 1) (fun i => -(c i)) hneg with ⟨N2, hN2⟩
          let m := Nat.max N N2
          have h1 := hN m (Nat.le_max_left N N2)
          have h2 := hN2 m (Nat.le_max_right N N2)
          rw [evalPolyAux_neg] at h2
          omega
    · rintro (hpos | ⟨hzero, htail⟩)
      · rcases evalPolyAux_pos_eventually (k + 1) c hpos with ⟨N, hN⟩
        exact ⟨N, fun m hm => Int.le_of_lt (hN m hm)⟩
      · rcases (evalPolyAux_nonneg_iff_lex k _).mpr htail with ⟨N, hN⟩
        refine ⟨N, fun m hm => ?_⟩
        dsimp only [evalPolyAux]
        rw [hzero, Int.zero_mul, Int.add_zero]
        exact hN m hm

private theorem lexLeAux_iff_polyLexNonneg (aLead bLead : Int) :
    ∀ (k : Nat) (a b : Fin (k + 1) → Int),
      lexLeAux aLead bLead k a b ↔ polyLexNonneg k (fun i => aLead * b i - bLead * a i)
  | 0, a, b => by
    dsimp only [lexLeAux, polyLexNonneg]
    omega
  | k + 1, a, b => by
    dsimp only [lexLeAux, polyLexNonneg]
    have ih := lexLeAux_iff_polyLexNonneg aLead bLead k
      (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [ih]
    constructor
    · rintro (hlt | ⟨heq, ht⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, ht⟩
    · rintro (hlt | ⟨heq, ht⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, ht⟩

private theorem part2_gieseker_iff_lex (d : Nat) (P Q : HilbPoly d) :
    giesekerLe P Q ↔ lexLe P Q := by
  dsimp only [giesekerLe, lexLe, evalHilb]
  rw [lexLeAux_iff_polyLexNonneg, ← evalPolyAux_nonneg_iff_lex]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    rw [← evalPolyAux_scale_sub]
    have h := hN m hm
    omega
  · rintro ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have h := hN m hm
    rw [← evalPolyAux_scale_sub] at h
    omega

private theorem lexLeAux_total (aLead bLead : Int) :
    ∀ (k : Nat) (a b : Fin (k + 1) → Int),
      lexLeAux aLead bLead k a b ∨ lexLeAux bLead aLead k b a
  | 0, a, b => by
    dsimp only [lexLeAux]
    omega
  | k + 1, a, b => by
    dsimp only [lexLeAux]
    by_cases hlt : bLead * a ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ <
                   aLead * b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    · exact Or.inl (Or.inl hlt)
    · by_cases heq : bLead * a ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
                     aLead * b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      · rcases lexLeAux_total aLead bLead k
          (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with h1 | h2
        · exact Or.inl (Or.inr ⟨heq, h1⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
      · exact Or.inr (Or.inl (by omega))

private theorem part2_gieseker_preorder (d : Nat) (P Q R : HilbPoly d) :
    giesekerLe P P ∧
    (giesekerLe P Q → giesekerLe Q R → giesekerLe P R) ∧
    (giesekerLe P Q ∨ giesekerLe Q P) := by
  refine ⟨⟨0, fun _ _ => Int.le_refl _⟩, ?_, ?_⟩
  · rintro ⟨N1, h1⟩ ⟨N2, h2⟩
    refine ⟨Nat.max N1 N2, fun m hm => ?_⟩
    have hPQ := h1 m (Nat.le_trans (Nat.le_max_left N1 N2) hm)
    have hQR := h2 m (Nat.le_trans (Nat.le_max_right N1 N2) hm)
    have hP_nn : 0 ≤ P.coeffs ⟨d, Nat.lt_succ_self d⟩ := Int.le_of_lt P.lead_pos
    have hR_nn : 0 ≤ R.coeffs ⟨d, Nat.lt_succ_self d⟩ := Int.le_of_lt R.lead_pos
    have hm1 := Int.mul_le_mul_of_nonneg_left hPQ hR_nn
    have hm2 := Int.mul_le_mul_of_nonneg_left hQR hP_nn
    have hmid : R.coeffs ⟨d, Nat.lt_succ_self d⟩ * (P.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb Q m) =
                P.coeffs ⟨d, Nat.lt_succ_self d⟩ * (R.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb Q m) := by
      rw [← Int.mul_assoc, Int.mul_comm (R.coeffs _) (P.coeffs _), Int.mul_assoc]
    have hchain : R.coeffs ⟨d, Nat.lt_succ_self d⟩ * (Q.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb P m) ≤
                  P.coeffs ⟨d, Nat.lt_succ_self d⟩ * (Q.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb R m) :=
      Int.le_trans hm1 (hmid ▸ hm2)
    have hL : Q.coeffs ⟨d, Nat.lt_succ_self d⟩ * (R.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb P m) =
              R.coeffs ⟨d, Nat.lt_succ_self d⟩ * (Q.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb P m) := by
      rw [← Int.mul_assoc, Int.mul_comm (Q.coeffs _) (R.coeffs _), Int.mul_assoc]
    have hR : Q.coeffs ⟨d, Nat.lt_succ_self d⟩ * (P.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb R m) =
              P.coeffs ⟨d, Nat.lt_succ_self d⟩ * (Q.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb R m) := by
      rw [← Int.mul_assoc, Int.mul_comm (Q.coeffs _) (P.coeffs _), Int.mul_assoc]
    rw [← hL, ← hR] at hchain
    by_cases hle : R.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb P m ≤
                   P.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb R m
    · exact hle
    · have hgt : 0 < R.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb P m -
                     P.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb R m := by omega
      have hprod : 0 < Q.coeffs ⟨d, Nat.lt_succ_self d⟩ *
                       (R.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb P m -
                        P.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb R m) :=
        Int.mul_pos Q.lead_pos hgt
      rw [Int.mul_sub] at hprod
      omega
  · rcases lexLeAux_total (P.coeffs ⟨d, Nat.lt_succ_self d⟩) (Q.coeffs ⟨d, Nat.lt_succ_self d⟩)
      d P.coeffs Q.coeffs with h1 | h2
    · exact Or.inl ((part2_gieseker_iff_lex d P Q).mpr h1)
    · exact Or.inr ((part2_gieseker_iff_lex d Q P).mpr h2)

private theorem part2_gieseker_implies_slope (d : Nat) (P Q : HilbPoly (d + 1))
    (h : giesekerLe P Q) : slopeLe P Q := by
  have hlex := (part2_gieseker_iff_lex (d + 1) P Q).mp h
  dsimp only [lexLe, lexLeAux] at hlex
  have hlead_eq : Q.coeffs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ * P.coeffs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
                  P.coeffs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ * Q.coeffs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ :=
    Int.mul_comm _ _
  rcases hlex with hlt | ⟨_, htail⟩
  · omega
  · cases d with
    | zero => exact htail
    | succ d' =>
      dsimp only [lexLeAux] at htail
      rcases htail with hlt | ⟨heq, _⟩
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq heq

private theorem part2_gieseker_iso (d : Nat) (C : FiberCategory d) (E F : C.Obj)
    (hiso : C.IsIso E F) (hE : IsGiesekerSemistable C E) : IsGiesekerSemistable C F := by
  refine ⟨C.pure_of_iso hiso hE.1, ?_⟩
  intro F' hF'sub hF'nz hFnz
  rcases C.sub_transport (C.iso_symm hiso) F' hF'sub with ⟨E', hE'sub, hF'E'⟩
  have hE'nz : C.NonZero E' := C.nonzero_of_iso hF'E' hF'nz
  have hEnz : C.NonZero E := C.nonzero_of_iso (C.iso_symm hiso) hFnz
  have hle := hE.2 E' hE'sub hE'nz hEnz
  rw [C.hilb_of_iso hF'E' hF'nz hE'nz, C.hilb_of_iso (C.iso_symm hiso) hFnz hEnz]
  exact hle

private theorem part2_slope_iso (d : Nat) (C : FiberCategory (d + 1)) (E F : C.Obj)
    (hiso : C.IsIso E F) (hE : IsSlopeSemistable C E) : IsSlopeSemistable C F := by
  refine ⟨C.pure_of_iso hiso hE.1, ?_⟩
  intro F' hF'sub hF'nz hFnz
  rcases C.sub_transport (C.iso_symm hiso) F' hF'sub with ⟨E', hE'sub, hF'E'⟩
  have hE'nz : C.NonZero E' := C.nonzero_of_iso hF'E' hF'nz
  have hEnz : C.NonZero E := C.nonzero_of_iso (C.iso_symm hiso) hFnz
  have hle := hE.2 E' hE'sub hE'nz hEnz
  rw [C.hilb_of_iso hF'E' hF'nz hE'nz, C.hilb_of_iso (C.iso_symm hiso) hFnz hEnz]
  exact hle

/-! ## Section 3: Part 3 — Affirmative Resolution of MO 219403 & Finite-Stage Lifting -/

private theorem part3_gieseker (d : Nat) (M : SheafBaseSystem d) (S : DirectedSystem)
    (F : M.Fam (dirLimRing S)) (Fi : ∀ i : S.I, M.Fam (S.ring i))
    (hss : ∀ i : S.I, IsFamilyGiesekerSemistable M (Fi i))
    (hiso : ∀ i : S.I, M.FamIso (M.pullback (dirLimIn S i) (Fi i)) F) :
    IsFamilyGiesekerSemistable M F := by
  let i := S.i0
  refine ⟨M.flat_of_iso (hiso i) (M.flat_pullback (dirLimIn S i) (Fi i) (hss i).1), ?_⟩
  intro Ω hΩ t
  let t' : RingHom (S.ring i) Ω := ringHomComp t (dirLimIn S i)
  have hbase : IsGiesekerSemistable (M.geomFiber Ω) (M.fiberOf t' (Fi i)) :=
    (hss i).2 Ω hΩ t'
  have hfib_iso : (M.geomFiber Ω).IsIso (M.fiberOf t' (Fi i)) (M.fiberOf t F) :=
    (M.geomFiber Ω).iso_trans
      ((M.geomFiber Ω).iso_symm (M.fiber_pullback (dirLimIn S i) t (Fi i)))
      (M.fiber_iso t (hiso i))
  exact part2_gieseker_iso d (M.geomFiber Ω) _ _ hfib_iso hbase

private theorem part3_slope (d : Nat) (M : SheafBaseSystem (d + 1)) (S : DirectedSystem)
    (F : M.Fam (dirLimRing S)) (Fi : ∀ i : S.I, M.Fam (S.ring i))
    (hss : ∀ i : S.I, IsFamilySlopeSemistable M (Fi i))
    (hiso : ∀ i : S.I, M.FamIso (M.pullback (dirLimIn S i) (Fi i)) F) :
    IsFamilySlopeSemistable M F := by
  let i := S.i0
  refine ⟨M.flat_of_iso (hiso i) (M.flat_pullback (dirLimIn S i) (Fi i) (hss i).1), ?_⟩
  intro Ω hΩ t
  let t' : RingHom (S.ring i) Ω := ringHomComp t (dirLimIn S i)
  have hbase : IsSlopeSemistable (M.geomFiber Ω) (M.fiberOf t' (Fi i)) :=
    (hss i).2 Ω hΩ t'
  have hfib_iso : (M.geomFiber Ω).IsIso (M.fiberOf t' (Fi i)) (M.fiberOf t F) :=
    (M.geomFiber Ω).iso_trans
      ((M.geomFiber Ω).iso_symm (M.fiber_pullback (dirLimIn S i) t (Fi i)))
      (M.fiber_iso t (hiso i))
  exact part2_slope_iso d (M.geomFiber Ω) _ _ hfib_iso hbase

private theorem part3_list_lift (S : DirectedSystem)
    (Q : (dirLimRing S).Carrier → Prop) (_hQ : IsPrimeIdeal (dirLimRing S) Q)
    (L : List ((dirLimRing S).Carrier × (dirLimRing S).Carrier))
    (hL : ∀ p ∈ L, ¬ Q p.2) :
    ∃ (i : S.I) (Li : List ((S.ring i).Carrier × (S.ring i).Carrier)),
      Li.length = L.length ∧
      (∀ q ∈ Li, ¬ pullbackIdeal (dirLimIn S i) Q q.2) ∧
      Li.map (fun q => ((dirLimIn S i).toFun q.1, (dirLimIn S i).toFun q.2)) = L := by
  induction L with
  | nil =>
    exact ⟨S.i0, [], rfl, fun _ h => False.elim (by cases h), rfl⟩
  | cons p rest ih =>
    rcases part1_res_lift S Q p.1 p.2 (hL p (List.Mem.head _)) with ⟨i1, a1, s1, ha1, hs1, hns1⟩
    rcases ih (fun q hq => hL q (List.Mem.tail _ hq)) with ⟨i2, L2, hlen2, hns2, hmap2⟩
    let k := S.ub i1 i2
    let h1k : S.le i1 k := S.le_ub_left i1 i2
    let h2k : S.le i2 k := S.le_ub_right i1 i2
    let push1 : (S.ring i1).Carrier × (S.ring i1).Carrier →
                (S.ring k).Carrier × (S.ring k).Carrier :=
      fun q => ((S.trans h1k).toFun q.1, (S.trans h1k).toFun q.2)
    let push2 : (S.ring i2).Carrier × (S.ring i2).Carrier →
                (S.ring k).Carrier × (S.ring k).Carrier :=
      fun q => ((S.trans h2k).toFun q.1, (S.trans h2k).toFun q.2)
    refine ⟨k, push1 (a1, s1) :: L2.map push2, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_map, hlen2]
    · intro q hq
      cases hq with
      | head =>
        dsimp only [pullbackIdeal, push1]
        rw [part1_compat S i1 k h1k s1]
        exact hns1
      | tail _ hm =>
        rcases List.mem_map.mp hm with ⟨r, hr, hrq⟩
        rw [← hrq]
        dsimp only [pullbackIdeal, push2]
        rw [part1_compat S i2 k h2k r.2]
        exact hns2 r hr
    · dsimp only [List.map, push1]
      rw [part1_compat S i1 k h1k a1, part1_compat S i1 k h1k s1, ha1, hs1]
      have hmap_gen : ∀ L : List ((S.ring i2).Carrier × (S.ring i2).Carrier),
          (L.map push2).map (fun q => ((dirLimIn S k).toFun q.1, (dirLimIn S k).toFun q.2)) =
          L.map (fun q => ((dirLimIn S i2).toFun q.1, (dirLimIn S i2).toFun q.2)) := by
        intro L
        induction L with
        | nil => rfl
        | cons r rs ihr =>
          dsimp only [List.map, push2]
          rw [part1_compat S i2 k h2k r.1, part1_compat S i2 k h2k r.2, ihr]
      rw [hmap_gen L2, hmap2]

/-! ## Section 4: Part 4 — Concrete Non-Noetherian `Z[t^{1/2^infty}]` and `P^1` Bundles -/

private theorem zpolyVar_sq_eq_subst2 :
    (zpolySubstPow 2 (by decide)).toFun zpolyVar = zpolyRing.mul zpolyVar zpolyVar := by
  apply Subtype.ext
  funext k
  change (if k % 2 == 0 then (if k / 2 == 1 then (1 : Int) else 0) else 0) =
         zpolyMulFn (fun i => if i == 1 then 1 else 0) (fun j => if j == 1 then 1 else 0) k
  dsimp only [zpolyMulFn]
  have hsum_eval : ∀ m : Nat,
      sumNatInt (fun i => (if i == 1 then (1 : Int) else 0) *
                          (if k - i == 1 then 1 else 0)) m =
      if 1 ≤ m then (if k - 1 == 1 then 1 else 0) else 0 := fun m => by
    induction m with
    | zero =>
      dsimp only [sumNatInt]
      have h0 : (0 == 1) = false := rfl
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      rfl
    | succ m' ih =>
      dsimp only [sumNatInt]
      rw [ih]
      cases m' with
      | zero =>
        have h1 : (1 == 1) = true := rfl
        have h01 : ¬ (1 ≤ 0) := by omega
        have h11 : 1 ≤ 0 + 1 := by omega
        simp only [h1, h01, h11, ↓reduceIte, Int.one_mul, Int.zero_add]
      | succ m'' =>
        have hne : (m'' + 2 == 1) = false := beq_false_of_ne (by omega)
        have hle1 : 1 ≤ m'' + 1 := by omega
        have hle2 : 1 ≤ m'' + 2 := by omega
        simp only [hne, hle1, hle2, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero]
  rw [hsum_eval k]
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have hR : (if 1 ≤ k then (if k - 1 == 1 then (1 : Int) else 0) else 0) = 0 := by
      by_cases h1 : 1 ≤ k
      · rw [if_pos h1]
        have hne : (k - 1 == 1) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      · rw [if_neg h1]
    have hL : (if k % 2 == 0 then (if k / 2 == 1 then (1 : Int) else 0) else 0) = 0 := by
      by_cases hm : k % 2 = 0
      · have hbt : (k % 2 == 0) = true := beq_iff_eq.mpr hm
        have hq : (k / 2 == 1) = false := beq_false_of_ne (by omega)
        simp only [hbt, hq, Bool.false_eq_true, ↓reduceIte]
      · have hbf : (k % 2 == 0) = false := beq_false_of_ne hm
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [hL, hR]

private theorem part4_dyadic_sq (n : Nat) :
    (dirLimIn dyadicPolySystem n).toFun zpolyVar =
    (dirLimRing dyadicPolySystem).mul
      ((dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar)
      ((dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar) := by
  have hle : dyadicPolySystem.le n (n + 1) := Nat.le_succ n
  have h1 : (dirLimIn dyadicPolySystem n).toFun zpolyVar =
            (dirLimIn dyadicPolySystem (n + 1)).toFun
              ((dyadicPolySystem.trans hle).toFun zpolyVar) :=
    (part1_compat dyadicPolySystem n (n + 1) hle zpolyVar).symm
  have hsub : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
  have htr : (dyadicPolySystem.trans hle).toFun zpolyVar =
             zpolyRing.mul zpolyVar zpolyVar := by
    change (zpolySubstPow (2 ^ (n + 1 - n)) (Nat.pow_pos (by decide))).toFun zpolyVar = _
    have heq : 2 ^ (n + 1 - n) = 2 := by rw [hsub]
    have hfun : ∀ (s1 s2 : Nat) (h1 : 1 ≤ s1) (h2 : 1 ≤ s2), s1 = s2 →
        (zpolySubstPow s1 h1).toFun zpolyVar = (zpolySubstPow s2 h2).toFun zpolyVar := by
      intro s1 s2 h1 h2 hs; subst hs; rfl
    rw [hfun _ 2 _ (by decide) heq, zpolyVar_sq_eq_subst2]
  have h2 : (dirLimIn dyadicPolySystem (n + 1)).toFun (zpolyRing.mul zpolyVar zpolyVar) =
      (dirLimRing dyadicPolySystem).mul
        ((dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar)
        ((dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar) :=
    (dirLimIn dyadicPolySystem (n + 1)).map_mul zpolyVar zpolyVar
  exact h1.trans ((congrArg (dirLimIn dyadicPolySystem (n + 1)).toFun htr).trans h2)

private theorem part4_dyadic_non_noetherian (n : Nat) :
    ¬ ∃ b : (dirLimRing dyadicPolySystem).Carrier,
      (dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar =
      (dirLimRing dyadicPolySystem).mul b ((dirLimIn dyadicPolySystem n).toFun zpolyVar) := by
  rintro ⟨b, hb⟩
  refine Quot.inductionOn b (fun p hb => ?_) hb
  rcases p with ⟨(m : Nat), q⟩
  have hrel := dirLimMk_exact dyadicPolySystem hb
  rcases hrel with ⟨(k : Nat), hnk, hmk, heq⟩
  dsimp only at hnk hmk heq
  have hnk' : n + 1 ≤ k := hnk
  have hmk' : Nat.max m n ≤ k := hmk
  have hn_le_k : n ≤ k := by omega
  have hR_simp : (dyadicPolySystem.trans hmk).toFun
      ((dyadicPolySystem.ring (dyadicPolySystem.ub m n)).mul
        ((dyadicPolySystem.trans (dyadicPolySystem.le_ub_left m n)).toFun q)
        ((dyadicPolySystem.trans (dyadicPolySystem.le_ub_right m n)).toFun zpolyVar)) =
      zpolyRing.mul
        ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_left m n) hmk)).toFun q)
        ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_right m n) hmk)).toFun zpolyVar) := by
    have hm1 := (dyadicPolySystem.trans hmk).map_mul
      ((dyadicPolySystem.trans (dyadicPolySystem.le_ub_left m n)).toFun q)
      ((dyadicPolySystem.trans (dyadicPolySystem.le_ub_right m n)).toFun zpolyVar)
    have hc1 := dyadicPolySystem.trans_comp (dyadicPolySystem.le_ub_left m n) hmk q
    have hc2 := dyadicPolySystem.trans_comp (dyadicPolySystem.le_ub_right m n) hmk zpolyVar
    rw [hc1, hc2] at hm1
    exact hm1
  have heq' : (dyadicPolySystem.trans hnk).toFun zpolyVar =
      zpolyRing.mul
        ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_left m n) hmk)).toFun q)
        ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_right m n) hmk)).toFun zpolyVar) :=
    heq.trans hR_simp
  have hcoeff := congrArg (fun f : ZPoly => f.1 (2 ^ (k - (n + 1)))) heq'
  have hL : ((dyadicPolySystem.trans hnk).toFun zpolyVar).1 (2 ^ (k - (n + 1))) = 1 := by
    change (if 2 ^ (k - (n + 1)) % 2 ^ (k - (n + 1)) == 0 then
              (if 2 ^ (k - (n + 1)) / 2 ^ (k - (n + 1)) == 1 then (1 : Int) else 0)
            else 0) = 1
    have hpos : 0 < 2 ^ (k - (n + 1)) := Nat.pow_pos (by decide)
    have hmod : (2 ^ (k - (n + 1)) % 2 ^ (k - (n + 1)) == 0) = true :=
      beq_iff_eq.mpr (Nat.mod_self _)
    have hdiv : (2 ^ (k - (n + 1)) / 2 ^ (k - (n + 1)) == 1) = true :=
      beq_iff_eq.mpr (Nat.div_self hpos)
    simp only [hmod, hdiv, ↓reduceIte]
  have hR : (zpolyRing.mul
        ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_left m n) hmk)).toFun q)
        ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_right m n) hmk)).toFun zpolyVar)).1
      (2 ^ (k - (n + 1))) = 0 := by
    let p1 := (dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_left m n) hmk)).toFun q
    change zpolyMulFn p1.1
      ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_right m n) hmk)).toFun zpolyVar).1
      (2 ^ (k - (n + 1))) = 0
    dsimp only [zpolyMulFn]
    have hlt : 2 ^ (k - (n + 1)) < 2 ^ (k - n) := by
      have hsucc : k - n = (k - (n + 1)) + 1 := by omega
      rw [hsucc, Nat.pow_succ]
      have hpos : 0 < 2 ^ (k - (n + 1)) := Nat.pow_pos (by decide)
      omega
    have hzero_rhs : ∀ j : Nat, j ≤ 2 ^ (k - (n + 1)) →
        ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_right m n) hmk)).toFun zpolyVar).1 j = 0 := by
      intro j hj
      change (if j % 2 ^ (k - n) == 0 then (if j / 2 ^ (k - n) == 1 then (1 : Int) else 0) else 0) = 0
      have hjlt : j < 2 ^ (k - n) := Nat.lt_of_le_of_lt hj hlt
      have hdiv0 : (j / 2 ^ (k - n) == 1) = false := beq_false_of_ne (by
        rw [Nat.div_eq_of_lt hjlt]; decide)
      rcases Bool.eq_false_or_eq_true (j % 2 ^ (k - n) == 0) with hb0 | hb0 <;>
        simp only [hb0, hdiv0, Bool.false_eq_true, ↓reduceIte]
    suffices ∀ t, t ≤ 2 ^ (k - (n + 1)) →
        sumNatInt (fun i => p1.1 i *
          ((dyadicPolySystem.trans (dyadicPolySystem.le_trans (dyadicPolySystem.le_ub_right m n) hmk)).toFun zpolyVar).1
            (2 ^ (k - (n + 1)) - i)) t = 0 from this _ (Nat.le_refl _)
    intro t ht
    induction t with
    | zero =>
      dsimp only [sumNatInt]
      rw [hzero_rhs (2 ^ (k - (n + 1)) - 0) (by omega), Int.mul_zero]
    | succ t' ih =>
      dsimp only [sumNatInt]
      rw [ih (by omega), hzero_rhs (2 ^ (k - (n + 1)) - (t' + 1)) (by omega), Int.mul_zero, Int.add_zero]
  rw [hL, hR] at hcoeff
  omega

private theorem part4_p1_semistable_iff (a b : Int) :
    (IsGiesekerSemistable p1FiberCat (P1Bundle.rank2 a b) ↔ a = b) ∧
    (IsSlopeSemistable p1FiberCat (P1Bundle.rank2 a b) ↔ a = b) := by
  have hss_of_eq : a = b → IsGiesekerSemistable p1FiberCat (P1Bundle.rank2 a b) := by
    intro hab
    subst hab
    refine ⟨trivial, ?_⟩
    intro E' hsub _ _
    cases E' with
    | line c =>
      dsimp only [p1FiberCat, P1Sub] at hsub
      have hca : c ≤ a := by rcases hsub with h | h <;> exact h
      refine ⟨0, fun m _ => ?_⟩
      change (2 : Int) * ((c + 1) + 1 * Int.ofNat (m ^ 1)) ≤
             (1 : Int) * ((a + a + 2) + 2 * Int.ofNat (m ^ 1))
      omega
    | rank2 c1 c2 =>
      dsimp only [p1FiberCat, P1Sub] at hsub
      have hsum : c1 + c2 ≤ a + a := hsub.1
      refine ⟨0, fun m _ => ?_⟩
      change (2 : Int) * ((c1 + c2 + 2) + 2 * Int.ofNat (m ^ 1)) ≤
             (2 : Int) * ((a + a + 2) + 2 * Int.ofNat (m ^ 1))
      omega
  have heq_of_slope : IsSlopeSemistable p1FiberCat (P1Bundle.rank2 a b) → a = b := by
    intro hss
    have ha := hss.2 (P1Bundle.line a) (Or.inl (Int.le_refl a)) trivial trivial
    have hb := hss.2 (P1Bundle.line b) (Or.inr (Int.le_refl b)) trivial trivial
    change (2 : Int) * (a + 1) ≤ (1 : Int) * (a + b + 2) at ha
    change (2 : Int) * (b + 1) ≤ (1 : Int) * (a + b + 2) at hb
    omega
  have hgies_to_slope :
      IsGiesekerSemistable p1FiberCat (P1Bundle.rank2 a b) →
      IsSlopeSemistable p1FiberCat (P1Bundle.rank2 a b) := by
    intro hss
    exact ⟨hss.1, fun E' hsub h1 h2 => part2_gieseker_implies_slope 0 _ _ (hss.2 E' hsub h1 h2)⟩
  exact ⟨⟨fun h => heq_of_slope (hgies_to_slope h), hss_of_eq⟩,
         ⟨heq_of_slope, fun h => hgies_to_slope (hss_of_eq h)⟩⟩

private theorem part4_p1_family_ss (a : Int) :
    IsFamilyGiesekerSemistable p1SheafSystem (A := dirLimRing dyadicPolySystem) (P1Bundle.rank2 a a) ∧
    IsFamilySlopeSemistable p1SheafSystem (A := dirLimRing dyadicPolySystem) (P1Bundle.rank2 a a) := by
  have hG : IsGiesekerSemistable p1FiberCat (P1Bundle.rank2 a a) :=
    (part4_p1_semistable_iff a a).1.mpr rfl
  have hS : IsSlopeSemistable p1FiberCat (P1Bundle.rank2 a a) :=
    (part4_p1_semistable_iff a a).2.mpr rfl
  refine ⟨?_, ?_⟩
  · exact part3_gieseker 1 p1SheafSystem dyadicPolySystem (P1Bundle.rank2 a a)
      (fun _ => P1Bundle.rank2 a a)
      (fun _ => ⟨trivial, fun _ _ _ => hG⟩)
      (fun _ => Or.inl ⟨rfl, rfl⟩)
  · exact part3_slope 0 p1SheafSystem dyadicPolySystem (P1Bundle.rank2 a a)
      (fun _ => P1Bundle.rank2 a a)
      (fun _ => ⟨trivial, fun _ _ _ => hS⟩)
      (fun _ => Or.inl ⟨rfl, rfl⟩)

end OMA.P_mo_219403

theorem OMA.solution : type_of% @OMA.S_mo_219403.main :=
  ⟨OMA.P_mo_219403.part1_all,
   ⟨OMA.P_mo_219403.part2_gieseker_iff_lex,
    OMA.P_mo_219403.part2_gieseker_preorder,
    OMA.P_mo_219403.part2_gieseker_implies_slope,
    OMA.P_mo_219403.part2_gieseker_iso,
    OMA.P_mo_219403.part2_slope_iso⟩,
   ⟨OMA.P_mo_219403.part3_gieseker,
    OMA.P_mo_219403.part3_slope,
    OMA.P_mo_219403.part3_list_lift⟩,
   ⟨OMA.P_mo_219403.part4_dyadic_sq,
    OMA.P_mo_219403.part4_dyadic_non_noetherian,
    OMA.P_mo_219403.part4_p1_semistable_iff,
    OMA.P_mo_219403.part4_p1_family_ss,
    fun a b hne hss => hne ((OMA.P_mo_219403.part4_p1_semistable_iff a b).1.mp hss)⟩⟩
