import OMAStatements.S_mo_506042

/-!
# Proof of MathOverflow 506042 (Boundary Morphism of the Gysin Sequence for Infinite Complexes)

Proves all four parts of `OMA.S_mo_506042.main`:
1. Identification of Quillen's right vertical arrow with the Gysin pushforward
   `p_*`, existence and uniqueness of the suspension isomorphism on reduced
   cohomology of `S^1`, and commutativity of Quillen's square via naturality of
   the Thom class, the projection formula, Cartesian base change, and
   compatibility of the Gysin pushforward with the pair boundary homomorphism.
2. Exactness of Quillen's sequence `h^q(pt) --phi(v)--> h^q(BZ_k) --v--> h^{q+2}(BZ_k)`.
3. Non-vacuity witness: explicit construction of the ordinary integer cohomology
   model `H^*(-; Z)` of the universal `Z_k`-torsor `pt -> BZ_k` for every `k >= 2`,
   satisfying all axioms of `QuillenGysinSetup` with `v != 0` and `phi(v) != 0`.
4. Universal formal-group-law divided `k`-series factorization and exactness of
   `R --(* phi_F(v))--> R[[v]]/([k]_F(v)) --(* v)--> R[[v]]/([k]_F(v))`.
-/

namespace OMA.S_mo_506042

/-! ### 1. Basic Abelian Group Helpers -/

private theorem ab_add_zero (A : AbGroup) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg_cancel (A : AbGroup) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private theorem ab_neg_unique (A : AbGroup) {x y : A.Carrier} (h : A.add x y = A.zero) :
    y = A.neg x := by
  calc y = A.add A.zero y := (A.zero_add y).symm
    _ = A.add (A.add (A.neg x) x) y := by rw [A.neg_add_cancel]
    _ = A.add (A.neg x) (A.add x y) := A.add_assoc (A.neg x) x y
    _ = A.add (A.neg x) A.zero := by rw [h]
    _ = A.neg x := ab_add_zero A (A.neg x)

private theorem ab_hom_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_neg_unique B
  rw [← f.map_add, ab_add_neg_cancel, f.map_zero]

private theorem ab_eq_of_sub_eq_zero (A : AbGroup) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  calc x = A.add x A.zero := (ab_add_zero A x).symm
    _ = A.add x (A.add (A.neg y) y) := by rw [A.neg_add_cancel]
    _ = A.add (A.add x (A.neg y)) y := (A.add_assoc x (A.neg y) y).symm
    _ = A.add A.zero y := by rw [h]
    _ = y := A.zero_add y

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  symm
  exact ab_neg_unique A (A.zero_add A.zero)

/-! ### 2. Part 1 & Part 2: Commutativity of Quillen's Square and Exactness -/

private theorem pPush_eq_divK (S : QuillenGysinSetup) (q : Int) (x : (S.hPt q).Carrier) :
    (S.pPush q).toFun x = S.mul0BZ q S.divK ((S.cStar q).toFun x) := by
  calc (S.pPush q).toFun x
      = (S.pPush q).toFun (S.mul0Pt q S.onePt ((S.pStar q).toFun ((S.cStar q).toFun x))) := by
          rw [S.pStar_cStar, S.one_mul0Pt]
    _ = S.mul0BZ q ((S.pPush 0).toFun S.onePt) ((S.cStar q).toFun x) :=
          S.proj_pPush q S.onePt ((S.cStar q).toFun x)
    _ = S.mul0BZ q S.divK ((S.cStar q).toFun x) := by
          rw [S.quillen_torsor_one]

private theorem i0_injective_zero (S : QuillenGysinSetup) (q : Int)
    {d : (S.hD0 q).Carrier} (hd : (S.i0 q).toFun d = (S.hS0 q).zero) :
    d = (S.hD0 q).zero := by
  have hz : (S.z0 q).toFun d = (S.hPt q).zero := by
    calc (S.z0 q).toFun d
        = (S.b0 q).toFun ((S.i0 q).toFun ((S.piD0 q).toFun ((S.z0 q).toFun d))) :=
            (S.b0_section q ((S.z0 q).toFun d)).symm
      _ = (S.b0 q).toFun ((S.i0 q).toFun d) := by rw [S.piD0_z0]
      _ = (S.b0 q).toFun (S.hS0 q).zero := by rw [hd]
      _ = (S.hPt q).zero := (S.b0 q).map_zero
  calc d = (S.piD0 q).toFun ((S.z0 q).toFun d) := (S.piD0_z0 q d).symm
    _ = (S.piD0 q).toFun (S.hPt q).zero := by rw [hz]
    _ = (S.hD0 q).zero := (S.piD0 q).map_zero

private theorem j0_eq_zero (S : QuillenGysinSetup) (q : Int) (w : (S.hPair0 q).Carrier) :
    (S.j0 q).toFun w = (S.hD0 q).zero :=
  i0_injective_zero S q (S.i0_j0 q w)

private theorem suspension_exists_unique (S : QuillenGysinSetup) (q : Int)
    (x : (S.hPt q).Carrier) :
    ∃ u : (S.hS0 (q + 1)).Carrier,
      ((S.b0 (q + 1)).toFun u = (S.hPt (q + 1)).zero ∧ S.gysinBoundary0 q u = x) ∧
      ∀ u' : (S.hS0 (q + 1)).Carrier,
        (S.b0 (q + 1)).toFun u' = (S.hPt (q + 1)).zero →
        S.gysinBoundary0 q u' = x → u' = u := by
  let w : (S.hPair0 (q + 2)).Carrier := S.relMul0 q S.u0 ((S.piD0 q).toFun x)
  have hw0 : (S.j0 (q + 2)).toFun w = (S.hD0 (q + 2)).zero := j0_eq_zero S (q + 2) w
  obtain ⟨s, hs⟩ := (S.exact_0_at_Pair q w).mp hw0
  let c : (S.hS0 (q + 1)).Carrier :=
    (S.i0 (q + 1)).toFun ((S.piD0 (q + 1)).toFun ((S.b0 (q + 1)).toFun s))
  let u : (S.hS0 (q + 1)).Carrier :=
    (S.hS0 (q + 1)).add s ((S.hS0 (q + 1)).neg c)
  have hb0u : (S.b0 (q + 1)).toFun u = (S.hPt (q + 1)).zero := by
    change (S.b0 (q + 1)).toFun ((S.hS0 (q + 1)).add s ((S.hS0 (q + 1)).neg c)) = _
    rw [(S.b0 (q + 1)).map_add, ab_hom_neg]
    have hbc : (S.b0 (q + 1)).toFun c = (S.b0 (q + 1)).toFun s :=
      S.b0_section (q + 1) ((S.b0 (q + 1)).toFun s)
    rw [hbc, ab_add_neg_cancel]
  have hdeltac : (S.delta0 q).toFun c = (S.hPair0 (q + 2)).zero :=
    (S.exact_0_at_S0 q c).mpr ⟨(S.piD0 (q + 1)).toFun ((S.b0 (q + 1)).toFun s), rfl⟩
  have hdeltau : (S.delta0 q).toFun u = w := by
    change (S.delta0 q).toFun ((S.hS0 (q + 1)).add s ((S.hS0 (q + 1)).neg c)) = w
    rw [(S.delta0 q).map_add, ab_hom_neg, hdeltac, ab_neg_zero, ab_add_zero, hs]
  have hgb0 : S.gysinBoundary0 q u = x := by
    unfold QuillenGysinSetup.gysinBoundary0
    rw [hdeltau]
    exact S.thomInv0_left q x
  refine ⟨u, ⟨hb0u, hgb0⟩, fun u' hb0u' hgb0' => ?_⟩
  have hdelta_eq : (S.delta0 q).toFun u' = (S.delta0 q).toFun u := by
    calc (S.delta0 q).toFun u'
        = S.relMul0 q S.u0 ((S.piD0 q).toFun (S.gysinBoundary0 q u')) :=
            (S.thomInv0_right q ((S.delta0 q).toFun u')).symm
      _ = S.relMul0 q S.u0 ((S.piD0 q).toFun (S.gysinBoundary0 q u)) := by
            rw [hgb0', hgb0]
      _ = (S.delta0 q).toFun u :=
            S.thomInv0_right q ((S.delta0 q).toFun u)
  let diff : (S.hS0 (q + 1)).Carrier :=
    (S.hS0 (q + 1)).add u' ((S.hS0 (q + 1)).neg u)
  have hddiff : (S.delta0 q).toFun diff = (S.hPair0 (q + 2)).zero := by
    change (S.delta0 q).toFun ((S.hS0 (q + 1)).add u' ((S.hS0 (q + 1)).neg u)) = _
    rw [(S.delta0 q).map_add, ab_hom_neg, hdelta_eq, ab_add_neg_cancel]
  obtain ⟨d, hd⟩ := (S.exact_0_at_S0 q diff).mp hddiff
  have hbdiff : (S.b0 (q + 1)).toFun diff = (S.hPt (q + 1)).zero := by
    change (S.b0 (q + 1)).toFun ((S.hS0 (q + 1)).add u' ((S.hS0 (q + 1)).neg u)) = _
    rw [(S.b0 (q + 1)).map_add, ab_hom_neg, hb0u', hb0u, ab_neg_zero, (S.hPt (q + 1)).zero_add]
  have hzd : (S.z0 (q + 1)).toFun d = (S.hPt (q + 1)).zero := by
    calc (S.z0 (q + 1)).toFun d
        = (S.b0 (q + 1)).toFun ((S.i0 (q + 1)).toFun ((S.piD0 (q + 1)).toFun ((S.z0 (q + 1)).toFun d))) :=
            (S.b0_section (q + 1) ((S.z0 (q + 1)).toFun d)).symm
      _ = (S.b0 (q + 1)).toFun ((S.i0 (q + 1)).toFun d) := by rw [S.piD0_z0]
      _ = (S.b0 (q + 1)).toFun diff := by rw [hd]
      _ = (S.hPt (q + 1)).zero := hbdiff
  have hd0 : d = (S.hD0 (q + 1)).zero := by
    calc d = (S.piD0 (q + 1)).toFun ((S.z0 (q + 1)).toFun d) := (S.piD0_z0 (q + 1) d).symm
      _ = (S.piD0 (q + 1)).toFun (S.hPt (q + 1)).zero := by rw [hzd]
      _ = (S.hD0 (q + 1)).zero := (S.piD0 (q + 1)).map_zero
  have hdiff0 : diff = (S.hS0 (q + 1)).zero := by
    rw [← hd, hd0, (S.i0 (q + 1)).map_zero]
  exact ab_eq_of_sub_eq_zero (S.hS0 (q + 1)) hdiff0

private theorem quillen_square_commutes (S : QuillenGysinSetup) (q : Int)
    (x : (S.hPt q).Carrier) (u : (S.hS0 (q + 1)).Carrier)
    (hgb : S.gysinBoundary0 q u = x) :
    S.gysinBoundaryL q ((S.pSPush (q + 1)).toFun u) =
      S.mul0BZ q S.divK ((S.cStar q).toFun x) := by
  have hdelta0 : (S.delta0 q).toFun u = S.relMul0 q S.u0 ((S.piD0 q).toFun x) := by
    rw [← hgb]
    exact (S.thomInv0_right q ((S.delta0 q).toFun u)).symm
  have hdeltaL :
      (S.deltaL q).toFun ((S.pSPush (q + 1)).toFun u) =
        S.relMulL q S.uL ((S.piDL q).toFun ((S.pPush q).toFun x)) := by
    calc (S.deltaL q).toFun ((S.pSPush (q + 1)).toFun u)
        = (S.pTildePush (q + 2)).toFun ((S.delta0 q).toFun u) := (S.push_delta q u).symm
      _ = (S.pTildePush (q + 2)).toFun (S.relMul0 q S.u0 ((S.piD0 q).toFun x)) := by
            rw [hdelta0]
      _ = (S.pTildePush (q + 2)).toFun
            (S.relMul0 q ((S.pTildePairStar 2).toFun S.uL) ((S.piD0 q).toFun x)) := by
            rw [S.thom_natural]
      _ = S.relMulL q S.uL ((S.pDPush q).toFun ((S.piD0 q).toFun x)) :=
            S.proj_pTildePush q S.uL ((S.piD0 q).toFun x)
      _ = S.relMulL q S.uL ((S.piDL q).toFun ((S.pPush q).toFun x)) := by
            rw [S.base_change]
  calc S.gysinBoundaryL q ((S.pSPush (q + 1)).toFun u)
      = (S.thomInvL q).toFun ((S.deltaL q).toFun ((S.pSPush (q + 1)).toFun u)) := rfl
    _ = (S.thomInvL q).toFun (S.relMulL q S.uL ((S.piDL q).toFun ((S.pPush q).toFun x))) := by
          rw [hdeltaL]
    _ = (S.pPush q).toFun x := S.thomInvL_left q ((S.pPush q).toFun x)
    _ = S.mul0BZ q S.divK ((S.cStar q).toFun x) := pPush_eq_divK S q x

private theorem quillen_seq_exact (S : QuillenGysinSetup) (q : Int) (y : (S.hBZ q).Carrier) :
    S.mul2BZ q S.eulerClass y = (S.hBZ (q + 2)).zero ↔
      ∃ x : (S.hPt q).Carrier, S.mul0BZ q S.divK ((S.cStar q).toFun x) = y := by
  constructor
  · intro hvy
    let w : (S.hPairL (q + 2)).Carrier := S.relMulL q S.uL ((S.piDL q).toFun y)
    have hzj : (S.zL (q + 2)).toFun ((S.jL (q + 2)).toFun w) = (S.hBZ (q + 2)).zero := by
      calc (S.zL (q + 2)).toFun ((S.jL (q + 2)).toFun w)
          = S.mul2BZ q S.eulerClass y := S.zL_jL_relMulL q S.uL y
        _ = (S.hBZ (q + 2)).zero := hvy
    have hjw : (S.jL (q + 2)).toFun w = (S.hDL (q + 2)).zero := by
      calc (S.jL (q + 2)).toFun w
          = (S.piDL (q + 2)).toFun ((S.zL (q + 2)).toFun ((S.jL (q + 2)).toFun w)) :=
              (S.piDL_zL (q + 2) ((S.jL (q + 2)).toFun w)).symm
        _ = (S.piDL (q + 2)).toFun (S.hBZ (q + 2)).zero := by rw [hzj]
        _ = (S.hDL (q + 2)).zero := (S.piDL (q + 2)).map_zero
    obtain ⟨t, ht⟩ := (S.exact_L_at_Pair q w).mp hjw
    let c : (S.hSL (q + 1)).Carrier :=
      (S.iL (q + 1)).toFun ((S.piDL (q + 1)).toFun ((S.cStar (q + 1)).toFun ((S.bL (q + 1)).toFun t)))
    let t' : (S.hSL (q + 1)).Carrier :=
      (S.hSL (q + 1)).add t ((S.hSL (q + 1)).neg c)
    have hbt' : (S.bL (q + 1)).toFun t' = (S.hPt (q + 1)).zero := by
      change (S.bL (q + 1)).toFun ((S.hSL (q + 1)).add t ((S.hSL (q + 1)).neg c)) = _
      rw [(S.bL (q + 1)).map_add, ab_hom_neg]
      have hbc : (S.bL (q + 1)).toFun c = (S.bL (q + 1)).toFun t :=
        S.bL_section (q + 1) ((S.bL (q + 1)).toFun t)
      rw [hbc, ab_add_neg_cancel]
    have hdt' : (S.deltaL q).toFun t' = w := by
      change (S.deltaL q).toFun ((S.hSL (q + 1)).add t ((S.hSL (q + 1)).neg c)) = w
      rw [(S.deltaL q).map_add, ab_hom_neg, S.deltaL_iL, ab_neg_zero, ab_add_zero, ht]
    obtain ⟨u, _, hpu⟩ := S.pSPush_reduced_surj (q + 1) t' hbt'
    refine ⟨S.gysinBoundary0 q u, ?_⟩
    calc S.mul0BZ q S.divK ((S.cStar q).toFun (S.gysinBoundary0 q u))
        = S.gysinBoundaryL q ((S.pSPush (q + 1)).toFun u) :=
            (quillen_square_commutes S q (S.gysinBoundary0 q u) u rfl).symm
      _ = S.gysinBoundaryL q t' := by rw [hpu]
      _ = (S.thomInvL q).toFun w := by unfold QuillenGysinSetup.gysinBoundaryL; rw [hdt']
      _ = y := S.thomInvL_left q y
  · rintro ⟨x, rfl⟩
    obtain ⟨u, ⟨_, hgb⟩, _⟩ := suspension_exists_unique S q x
    have hsq := quillen_square_commutes S q x u hgb
    have hrel :
        S.relMulL q S.uL ((S.piDL q).toFun (S.mul0BZ q S.divK ((S.cStar q).toFun x))) =
          (S.deltaL q).toFun ((S.pSPush (q + 1)).toFun u) := by
      rw [← hsq]
      exact S.thomInvL_right q ((S.deltaL q).toFun ((S.pSPush (q + 1)).toFun u))
    have hj0 :
        (S.jL (q + 2)).toFun
          (S.relMulL q S.uL ((S.piDL q).toFun (S.mul0BZ q S.divK ((S.cStar q).toFun x)))) =
          (S.hDL (q + 2)).zero :=
      (S.exact_L_at_Pair q _).mpr ⟨(S.pSPush (q + 1)).toFun u, hrel.symm⟩
    calc S.mul2BZ q S.eulerClass (S.mul0BZ q S.divK ((S.cStar q).toFun x))
        = (S.zL (q + 2)).toFun
            ((S.jL (q + 2)).toFun
              (S.relMulL q S.uL ((S.piDL q).toFun (S.mul0BZ q S.divK ((S.cStar q).toFun x))))) :=
            (S.zL_jL_relMulL q S.uL _).symm
      _ = (S.zL (q + 2)).toFun (S.hDL (q + 2)).zero := by rw [hj0]
      _ = (S.hBZ (q + 2)).zero := (S.zL (q + 2)).map_zero

/-! ### 3. Part 3: Concrete Non-Trivial Cohomology Model `H^*(-; Z)` for `k >= 2` -/

private def zmodAdd (k : Nat) (hk : k > 0) (a b : Fin k) : Fin k :=
  ⟨(a.val + b.val) % k, Nat.mod_lt _ hk⟩

private def zmodNeg (k : Nat) (hk : k > 0) (a : Fin k) : Fin k :=
  ⟨(k - a.val % k) % k, Nat.mod_lt _ hk⟩

private def zmodMul (k : Nat) (hk : k > 0) (a b : Fin k) : Fin k :=
  ⟨(a.val * b.val) % k, Nat.mod_lt _ hk⟩

private def intToZMod (k : Nat) (hk : k > 0) (n : Int) : Fin k :=
  ⟨Int.toNat (n % (k : Int)), by
    have hk0 : (k : Int) ≠ 0 := by omega
    have h0 : (0 : Int) ≤ n % (k : Int) := Int.emod_nonneg n hk0
    have hlt : n % (k : Int) < (k : Int) := Int.emod_lt_of_pos n (by omega)
    omega⟩

private def zmodMulInt (k : Nat) (hk : k > 0) (c : Int) (x : Fin k) : Fin k :=
  intToZMod k hk (c * (x.val : Int))

private theorem intToZMod_zero (k : Nat) (hk : k > 0) :
    intToZMod k hk 0 = ⟨0, hk⟩ := by
  apply Fin.ext
  change Int.toNat ((0 : Int) % (k : Int)) = 0
  simp

private theorem intToZMod_add (k : Nat) (hk : k > 0) (x y : Int) :
    intToZMod k hk (x + y) = zmodAdd k hk (intToZMod k hk x) (intToZMod k hk y) := by
  apply Fin.ext
  change Int.toNat ((x + y) % (k : Int)) =
    (Int.toNat (x % (k : Int)) + Int.toNat (y % (k : Int))) % k
  have hk0 : (k : Int) ≠ 0 := by omega
  have hx0 : 0 ≤ x % (k : Int) := Int.emod_nonneg x hk0
  have hy0 : 0 ≤ y % (k : Int) := Int.emod_nonneg y hk0
  have hxy0 : 0 ≤ (x + y) % (k : Int) := Int.emod_nonneg (x + y) hk0
  have hxlt : x % (k : Int) < (k : Int) := Int.emod_lt_of_pos x (by omega)
  have hylt : y % (k : Int) < (k : Int) := Int.emod_lt_of_pos y (by omega)
  have hmod : (x + y) % (k : Int) = (x % (k : Int) + y % (k : Int)) % (k : Int) :=
    Int.add_emod x y (k : Int)
  have hsum : (x % (k : Int) + y % (k : Int)) % (k : Int) =
      (((Int.toNat (x % (k : Int)) + Int.toNat (y % (k : Int))) % k : Nat) : Int) := by
    have h1 : x % (k : Int) + y % (k : Int) =
        ((Int.toNat (x % (k : Int)) + Int.toNat (y % (k : Int)) : Nat) : Int) := by omega
    rw [h1]
    exact (Int.natCast_emod _ k).symm
  omega

private theorem intToZMod_eq_zero_iff (k : Nat) (hk : k > 0) (n : Int) :
    intToZMod k hk n = ⟨0, hk⟩ ↔ ∃ m : Int, (k : Int) * m = n := by
  have hk0 : (k : Int) ≠ 0 := by omega
  have h0 : 0 ≤ n % (k : Int) := Int.emod_nonneg n hk0
  constructor
  · intro h
    have hval : Int.toNat (n % (k : Int)) = 0 := congrArg Fin.val h
    have hrem : n % (k : Int) = 0 := by omega
    refine ⟨n / (k : Int), ?_⟩
    have hdiv := Int.mul_ediv_add_emod n (k : Int)
    rw [hrem, Int.add_zero] at hdiv
    exact hdiv
  · rintro ⟨m, rfl⟩
    apply Fin.ext
    change Int.toNat (((k : Int) * m) % (k : Int)) = 0
    rw [Int.mul_emod_right]
    rfl

private theorem zmodMulInt_one (k : Nat) (hk : k > 0) (y : Fin k) :
    zmodMulInt k hk 1 y = y := by
  apply Fin.ext
  change Int.toNat (((1 : Int) * (y.val : Int)) % (k : Int)) = y.val
  rw [Int.one_mul]
  have hy : y.val < k := y.isLt
  have hmod : (y.val : Int) % (k : Int) = (y.val : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  omega

private theorem zmodMulInt_zero_right (k : Nat) (hk : k > 0) (u : Int) :
    zmodMulInt k hk u ⟨0, hk⟩ = ⟨0, hk⟩ := by
  apply Fin.ext
  change Int.toNat ((u * (0 : Int)) % (k : Int)) = 0
  rw [Int.mul_zero]
  simp

private theorem zmodMulInt_mul_k (k : Nat) (hk : k > 0) (a : Int) (y : Fin k) :
    zmodMulInt k hk ((k : Int) * a) y = ⟨0, hk⟩ := by
  apply Fin.ext
  change Int.toNat ((((k : Int) * a) * (y.val : Int)) % (k : Int)) = 0
  rw [Int.mul_assoc, Int.mul_emod_right]
  rfl

private theorem zmodMul_eq_zmodMulInt (k : Nat) (hk : k > 0) (u : Int) (y : Fin k) :
    zmodMul k hk (intToZMod k hk u) y = zmodMulInt k hk u y := by
  apply Fin.ext
  change (Int.toNat (u % (k : Int)) * y.val) % k = Int.toNat ((u * (y.val : Int)) % (k : Int))
  have hk0 : (k : Int) ≠ 0 := by omega
  have hu0 : 0 ≤ u % (k : Int) := Int.emod_nonneg u hk0
  have huy0 : 0 ≤ (u * (y.val : Int)) % (k : Int) := Int.emod_nonneg _ hk0
  have hylt : (y.val : Int) < (k : Int) := by have := y.isLt; omega
  have hmul : (u * (y.val : Int)) % (k : Int) = ((u % (k : Int)) * (y.val : Int)) % (k : Int) := by
    rw [Int.mul_emod, Int.emod_eq_of_lt (by omega) hylt]
  have hcast : ((Int.toNat (u % (k : Int)) * y.val : Nat) : Int) = (u % (k : Int)) * (y.val : Int) := by
    rw [Int.natCast_mul]
    have h1 : ((Int.toNat (u % (k : Int)) : Nat) : Int) = u % (k : Int) := Int.toNat_of_nonneg hu0
    rw [h1]
  have hcast2 : (((Int.toNat (u % (k : Int)) * y.val) % k : Nat) : Int) =
      ((u % (k : Int)) * (y.val : Int)) % (k : Int) := by
    rw [Int.natCast_emod, hcast]
  omega

private theorem zmodMul_intToZMod (k : Nat) (hk : k > 0) (u y : Int) :
    zmodMul k hk (intToZMod k hk u) (intToZMod k hk y) = intToZMod k hk (u * y) := by
  apply Fin.ext
  change (Int.toNat (u % (k : Int)) * Int.toNat (y % (k : Int))) % k =
    Int.toNat ((u * y) % (k : Int))
  have hk0 : (k : Int) ≠ 0 := by omega
  have hu0 : 0 ≤ u % (k : Int) := Int.emod_nonneg u hk0
  have hy0 : 0 ≤ y % (k : Int) := Int.emod_nonneg y hk0
  have huy0 : 0 ≤ (u * y) % (k : Int) := Int.emod_nonneg _ hk0
  have hmul : (u * y) % (k : Int) = ((u % (k : Int)) * (y % (k : Int))) % (k : Int) :=
    Int.mul_emod u y (k : Int)
  have hcast : ((Int.toNat (u % (k : Int)) * Int.toNat (y % (k : Int)) : Nat) : Int) =
      (u % (k : Int)) * (y % (k : Int)) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hy0]
  have hcast2 : (((Int.toNat (u % (k : Int)) * Int.toNat (y % (k : Int))) % k : Nat) : Int) =
      ((u % (k : Int)) * (y % (k : Int))) % (k : Int) := by
    rw [Int.natCast_emod, hcast]
  omega

private abbrev subIntAb (P : Prop) : AbGroup where
  Carrier := { x : Int // ¬P → x = 0 }
  zero := ⟨0, fun _ => rfl⟩
  add := fun a b => ⟨a.val + b.val, fun h => by rw [a.property h, b.property h]; rfl⟩
  neg := fun a => ⟨-a.val, fun h => by rw [a.property h]; rfl⟩
  add_assoc := fun a b c => Subtype.ext (Int.add_assoc a.val b.val c.val)
  zero_add := fun a => Subtype.ext (Int.zero_add a.val)
  add_comm := fun a b => Subtype.ext (Int.add_comm a.val b.val)
  neg_add_cancel := fun a => Subtype.ext (Int.add_left_neg a.val)

private abbrev bzAb (k : Nat) (hk : k > 0) (P0 P2 : Prop) : AbGroup where
  Carrier := { p : Int × Fin k // (¬P0 → p.1 = 0) ∧ (¬P2 → p.2.val = 0) }
  zero := ⟨(0, ⟨0, hk⟩), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  add := fun a b =>
    ⟨(a.val.1 + b.val.1, zmodAdd k hk a.val.2 b.val.2),
      ⟨fun h => by rw [a.property.1 h, b.property.1 h]; rfl,
       fun h => by
         change (a.val.2.val + b.val.2.val) % k = 0
         rw [a.property.2 h, b.property.2 h]
         exact Nat.zero_mod k⟩⟩
  neg := fun a =>
    ⟨(-a.val.1, zmodNeg k hk a.val.2),
      ⟨fun h => by rw [a.property.1 h]; rfl,
       fun h => by
         change (k - a.val.2.val % k) % k = 0
         rw [a.property.2 h, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]⟩⟩
  add_assoc := fun a b c => by
    apply Subtype.ext
    apply Prod.ext
    · exact Int.add_assoc a.val.1 b.val.1 c.val.1
    · apply Fin.ext
      change ((a.val.2.val + b.val.2.val) % k + c.val.2.val) % k =
        (a.val.2.val + (b.val.2.val + c.val.2.val) % k) % k
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a => by
    apply Subtype.ext
    apply Prod.ext
    · exact Int.zero_add a.val.1
    · apply Fin.ext
      change (0 + a.val.2.val) % k = a.val.2.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt a.val.2.isLt]
  add_comm := fun a b => by
    apply Subtype.ext
    apply Prod.ext
    · exact Int.add_comm a.val.1 b.val.1
    · apply Fin.ext
      change (a.val.2.val + b.val.2.val) % k = (b.val.2.val + a.val.2.val) % k
      rw [Nat.add_comm]
  neg_add_cancel := fun a => by
    apply Subtype.ext
    apply Prod.ext
    · exact Int.add_left_neg a.val.1
    · apply Fin.ext
      change ((k - a.val.2.val % k) % k + a.val.2.val) % k = 0
      rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.val.2.isLt]
      rw [Nat.sub_add_cancel (Nat.le_of_lt a.val.2.isLt), Nat.mod_self]

private def idHom (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

private def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm

private def ordinaryCohomologyModel (k : Nat) (hk : k > 0) : QuillenGysinSetup where
  hPt := fun q => subIntAb (q = 0)
  hBZ := fun q => bzAb k hk (q = 0) (q > 0 ∧ q % 2 = 0)
  hDL := fun q => bzAb k hk (q = 0) (q > 0 ∧ q % 2 = 0)
  hSL := fun q => subIntAb (q = 0 ∨ q = 1)
  hPairL := fun q => bzAb k hk (q = 2) (q > 2 ∧ q % 2 = 0)
  hD0 := fun q => subIntAb (q = 0)
  hS0 := fun q => subIntAb (q = 0 ∨ q = 1)
  hPair0 := fun q => subIntAb (q = 2)
  onePt := ⟨1, fun h => absurd rfl h⟩
  mul0Pt := fun _ a x => ⟨a.val * x.val, fun h => by rw [x.property h, Int.mul_zero]⟩
  one_mul0Pt := fun _ x => Subtype.ext (Int.one_mul x.val)
  mul0BZ := fun _ a x =>
    ⟨(a.val.1 * x.val.1, zmodMulInt k hk a.val.1 x.val.2),
      ⟨fun h => by rw [x.property.1 h, Int.mul_zero],
       fun h => by
         have hx : x.val.2 = ⟨0, hk⟩ := Fin.ext (x.property.2 h)
         rw [hx, zmodMulInt_zero_right]⟩⟩
  mul2BZ := fun q v x =>
    ⟨(0, zmodAdd k hk (zmodMul k hk v.val.2 (intToZMod k hk x.val.1))
           (zmodMul k hk v.val.2 x.val.2)),
      ⟨fun _ => rfl,
       fun h => by
         have hq0 : q ≠ 0 := by omega
         have hq2 : ¬(q > 0 ∧ q % 2 = 0) := by omega
         have hx1 : x.val.1 = 0 := x.property.1 hq0
         have hx2 : x.val.2 = ⟨0, hk⟩ := Fin.ext (x.property.2 hq2)
         rw [hx1, hx2, intToZMod_zero]
         change ((v.val.2.val * 0) % k + (v.val.2.val * 0) % k) % k = 0
         simp⟩⟩
  relMulL := fun q u x =>
    ⟨(u.val.1 * x.val.1, zmodMulInt k hk u.val.1 x.val.2),
      ⟨fun h => by rw [x.property.1 (by omega), Int.mul_zero],
       fun h => by
         have hx : x.val.2 = ⟨0, hk⟩ := Fin.ext (x.property.2 (by omega))
         rw [hx, zmodMulInt_zero_right]⟩⟩
  relMul0 := fun q u x =>
    ⟨u.val * x.val, fun h => by rw [x.property (by omega), Int.mul_zero]⟩
  cStar := fun _ =>
    { toFun := fun x => ⟨(x.val, ⟨0, hk⟩), ⟨x.property, fun _ => rfl⟩⟩
      map_zero := rfl
      map_add := fun _ _ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change 0 = (0 + 0) % k
          simp }
  pStar := fun _ =>
    { toFun := fun x => ⟨x.val.1, x.property.1⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  pStar_cStar := fun _ _ => rfl
  piDL := fun q => idHom (bzAb k hk (q = 0) (q > 0 ∧ q % 2 = 0))
  zL := fun q => idHom (bzAb k hk (q = 0) (q > 0 ∧ q % 2 = 0))
  zL_piDL := fun _ _ => rfl
  piDL_zL := fun _ _ => rfl
  iL := fun _ =>
    { toFun := fun x => ⟨x.val.1, fun h => x.property.1 (fun h0 => h (Or.inl h0))⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  jL := fun q =>
    { toFun := fun w =>
        ⟨(0, zmodAdd k hk (intToZMod k hk w.val.1) w.val.2),
          ⟨fun _ => rfl,
           fun h => by
             have h2 : q ≠ 2 := by omega
             have hgt : ¬(q > 2 ∧ q % 2 = 0) := by omega
             have hw1 : w.val.1 = 0 := w.property.1 h2
             have hw2 : w.val.2 = ⟨0, hk⟩ := Fin.ext (w.property.2 hgt)
             rw [hw1, hw2, intToZMod_zero]
             change (0 + 0) % k = 0
             simp⟩⟩
      map_zero := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp only
          rw [intToZMod_zero]
          apply Fin.ext
          change (0 + 0) % k = 0
          simp
      map_add := fun a b => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp only
          rw [intToZMod_add]
          apply Fin.ext
          change (((intToZMod k hk a.val.1).val + (intToZMod k hk b.val.1).val) % k +
                  (a.val.2.val + b.val.2.val) % k) % k =
                 (((intToZMod k hk a.val.1).val + a.val.2.val) % k +
                  ((intToZMod k hk b.val.1).val + b.val.2.val) % k) % k
          rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
          congr 1
          omega }
  deltaL := fun q =>
    { toFun := fun s =>
        ⟨(if q = 0 then (k : Int) * s.val else 0, ⟨0, hk⟩),
          ⟨fun h => by rw [if_neg (by omega)], fun _ => rfl⟩⟩
      map_zero := by
        apply Subtype.ext
        apply Prod.ext
        · dsimp only
          by_cases hq : q = 0
          · rw [if_pos hq]; exact Int.mul_zero (k : Int)
          · rw [if_neg hq]
        · rfl
      map_add := fun a b => by
        apply Subtype.ext
        apply Prod.ext
        · by_cases hq : q = 0
          · simp only [if_pos hq]
            exact Int.mul_add (k : Int) a.val b.val
          · simp only [if_neg hq]; rfl
        · apply Fin.ext
          change 0 = (0 + 0) % k
          simp }
  bL := fun q =>
    { toFun := fun s => ⟨if q = 0 then s.val else 0, fun h => if_neg h⟩
      map_zero := by
        apply Subtype.ext
        dsimp only
        by_cases hq : q = 0
        · rw [if_pos hq]
        · rw [if_neg hq]
      map_add := fun a b => by
        apply Subtype.ext
        by_cases hq : q = 0
        · simp only [if_pos hq]
        · simp only [if_neg hq]; rfl }
  bL_section := fun q x => by
    apply Subtype.ext
    dsimp only
    by_cases hq : q = 0
    · rw [if_pos hq]; rfl
    · rw [if_neg hq, x.property hq]
  piD0 := fun q => idHom (subIntAb (q = 0))
  z0 := fun q => idHom (subIntAb (q = 0))
  z0_piD0 := fun _ _ => rfl
  piD0_z0 := fun _ _ => rfl
  i0 := fun _ =>
    { toFun := fun x => ⟨x.val, fun h => x.property (fun h0 => h (Or.inl h0))⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  j0 := fun q => zeroHom (subIntAb (q = 2)) (subIntAb (q = 0))
  delta0 := fun q =>
    { toFun := fun s => ⟨if q = 0 then s.val else 0, fun h => if_neg (by omega)⟩
      map_zero := by
        apply Subtype.ext
        dsimp only
        by_cases hq : q = 0
        · rw [if_pos hq]
        · rw [if_neg hq]
      map_add := fun a b => by
        apply Subtype.ext
        by_cases hq : q = 0
        · simp only [if_pos hq]
        · simp only [if_neg hq]; rfl }
  b0 := fun q =>
    { toFun := fun s => ⟨if q = 0 then s.val else 0, fun h => if_neg h⟩
      map_zero := by
        apply Subtype.ext
        dsimp only
        by_cases hq : q = 0
        · rw [if_pos hq]
        · rw [if_neg hq]
      map_add := fun a b => by
        apply Subtype.ext
        by_cases hq : q = 0
        · simp only [if_pos hq]
        · simp only [if_neg hq]; rfl }
  b0_section := fun q x => by
    apply Subtype.ext
    dsimp only
    by_cases hq : q = 0
    · rw [if_pos hq]; rfl
    · rw [if_neg hq, x.property hq]
  pTildePairStar := fun _ =>
    { toFun := fun w => ⟨w.val.1, w.property.1⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  uL := ⟨(1, ⟨0, hk⟩), ⟨fun h => absurd rfl h, fun _ => rfl⟩⟩
  u0 := ⟨1, fun h => absurd rfl h⟩
  thom_natural := rfl
  thomInvL := fun q =>
    { toFun := fun w => ⟨w.val, ⟨fun h => w.property.1 (by omega), fun h => w.property.2 (by omega)⟩⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  thomInvL_left := fun _ y => by
    apply Subtype.ext
    apply Prod.ext
    · exact Int.one_mul y.val.1
    · exact zmodMulInt_one k hk y.val.2
  thomInvL_right := fun _ w => by
    apply Subtype.ext
    apply Prod.ext
    · exact Int.one_mul w.val.1
    · exact zmodMulInt_one k hk w.val.2
  thomInv0 := fun q =>
    { toFun := fun w => ⟨w.val, fun h => w.property (by omega)⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  thomInv0_left := fun _ x => Subtype.ext (Int.one_mul x.val)
  thomInv0_right := fun _ w => Subtype.ext (Int.one_mul w.val)
  zL_jL_relMulL := fun q u y => by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hu2 : u.val.2 = ⟨0, hk⟩ := Fin.ext (u.property.2 (by omega))
      have hju : zmodAdd k hk (intToZMod k hk u.val.1) u.val.2 = intToZMod k hk u.val.1 := by
        rw [hu2]
        apply Fin.ext
        change ((intToZMod k hk u.val.1).val + 0) % k = (intToZMod k hk u.val.1).val
        rw [Nat.add_zero, Nat.mod_eq_of_lt (intToZMod k hk u.val.1).isLt]
      change zmodAdd k hk (intToZMod k hk (u.val.1 * y.val.1)) (zmodMulInt k hk u.val.1 y.val.2) =
        zmodAdd k hk
          (zmodMul k hk (zmodAdd k hk (intToZMod k hk u.val.1) u.val.2) (intToZMod k hk y.val.1))
          (zmodMul k hk (zmodAdd k hk (intToZMod k hk u.val.1) u.val.2) y.val.2)
      rw [hju, zmodMul_intToZMod, zmodMul_eq_zmodMulInt]
  deltaL_iL := fun q d => by
    apply Subtype.ext
    apply Prod.ext
    · by_cases hq : q = 0
      · simp only [if_pos hq]
        have hd1 : d.val.1 = 0 := d.property.1 (by omega)
        rw [hd1, Int.mul_zero]
      · simp only [if_neg hq]
    · rfl
  exact_L_at_Pair := fun q w => by
    constructor
    · intro hw
      have hw2 : zmodAdd k hk (intToZMod k hk w.val.1) w.val.2 = ⟨0, hk⟩ :=
        congrArg (fun p => p.val.2) hw
      by_cases hq : q = 0
      · have hwy : w.val.2 = ⟨0, hk⟩ := Fin.ext (w.property.2 (by omega))
        rw [hwy] at hw2
        have hw1 : intToZMod k hk w.val.1 = ⟨0, hk⟩ := by
          apply Fin.ext
          have hv := congrArg Fin.val hw2
          change ((intToZMod k hk w.val.1).val + 0) % k = 0 at hv
          rw [Nat.add_zero, Nat.mod_eq_of_lt (intToZMod k hk w.val.1).isLt] at hv
          exact hv
        obtain ⟨m, hm⟩ := (intToZMod_eq_zero_iff k hk w.val.1).mp hw1
        refine ⟨⟨m, fun h => absurd (Or.inr (by omega)) h⟩, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change (if q = 0 then (k : Int) * m else 0) = w.val.1
          rw [if_pos hq, hm]
        · exact hwy.symm
      · have hw1 : w.val.1 = 0 := w.property.1 (by omega)
        rw [hw1, intToZMod_zero] at hw2
        have hwy : w.val.2 = ⟨0, hk⟩ := by
          apply Fin.ext
          have hv := congrArg Fin.val hw2
          change (0 + w.val.2.val) % k = 0 at hv
          rw [Nat.zero_add, Nat.mod_eq_of_lt w.val.2.isLt] at hv
          exact hv
        refine ⟨⟨0, fun _ => rfl⟩, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change (if q = 0 then (k : Int) * 0 else 0) = w.val.1
          rw [if_neg hq, hw1]
        · exact hwy.symm
    · rintro ⟨s, rfl⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · by_cases hq : q = 0
        · change zmodAdd k hk (intToZMod k hk (if q = 0 then (k : Int) * s.val else 0)) ⟨0, hk⟩ = ⟨0, hk⟩
          rw [if_pos hq]
          have h0 : intToZMod k hk ((k : Int) * s.val) = ⟨0, hk⟩ :=
            (intToZMod_eq_zero_iff k hk _).mpr ⟨s.val, rfl⟩
          rw [h0]
          apply Fin.ext
          change (0 + 0) % k = 0
          simp
        · change zmodAdd k hk (intToZMod k hk (if q = 0 then (k : Int) * s.val else 0)) ⟨0, hk⟩ = ⟨0, hk⟩
          rw [if_neg hq, intToZMod_zero]
          apply Fin.ext
          change (0 + 0) % k = 0
          simp
  exact_0_at_S0 := fun q s => by
    constructor
    · intro hs
      have hsv : (if q = 0 then s.val else 0) = 0 := congrArg Subtype.val hs
      by_cases hq0 : q = 0
      · rw [if_pos hq0] at hsv
        refine ⟨⟨0, fun _ => rfl⟩, Subtype.ext hsv.symm⟩
      · by_cases hq1 : q + 1 = 0
        · exact ⟨⟨s.val, fun h => absurd hq1 h⟩, rfl⟩
        · have hs0 : s.val = 0 := s.property (by omega)
          exact ⟨⟨0, fun _ => rfl⟩, Subtype.ext hs0.symm⟩
    · rintro ⟨d, rfl⟩
      apply Subtype.ext
      by_cases hq : q = 0
      · change (if q = 0 then d.val else 0) = 0
        rw [if_pos hq]
        exact d.property (by omega)
      · change (if q = 0 then d.val else 0) = 0
        rw [if_neg hq]
  exact_0_at_Pair := fun q w => by
    constructor
    · intro _
      by_cases hq : q = 0
      · refine ⟨⟨w.val, fun h => absurd (Or.inr (by omega)) h⟩, ?_⟩
        apply Subtype.ext
        change (if q = 0 then w.val else 0) = w.val
        rw [if_pos hq]
      · refine ⟨⟨0, fun _ => rfl⟩, ?_⟩
        apply Subtype.ext
        change (if q = 0 then (0 : Int) else 0) = w.val
        rw [if_neg hq, w.property (by omega)]
    · intro _
      rfl
  i0_j0 := fun _ _ => rfl
  pPush := fun _ =>
    { toFun := fun x => ⟨((k : Int) * x.val, ⟨0, hk⟩), ⟨fun h => by rw [x.property h, Int.mul_zero], fun _ => rfl⟩⟩
      map_zero := by
        apply Subtype.ext
        apply Prod.ext
        · exact Int.mul_zero (k : Int)
        · rfl
      map_add := fun a b => by
        apply Subtype.ext
        apply Prod.ext
        · exact Int.mul_add (k : Int) a.val b.val
        · apply Fin.ext
          change 0 = (0 + 0) % k
          simp }
  pDPush := fun _ =>
    { toFun := fun x => ⟨((k : Int) * x.val, ⟨0, hk⟩), ⟨fun h => by rw [x.property h, Int.mul_zero], fun _ => rfl⟩⟩
      map_zero := by
        apply Subtype.ext
        apply Prod.ext
        · exact Int.mul_zero (k : Int)
        · rfl
      map_add := fun a b => by
        apply Subtype.ext
        apply Prod.ext
        · exact Int.mul_add (k : Int) a.val b.val
        · apply Fin.ext
          change 0 = (0 + 0) % k
          simp }
  pTildePush := fun _ =>
    { toFun := fun x => ⟨((k : Int) * x.val, ⟨0, hk⟩), ⟨fun h => by rw [x.property h, Int.mul_zero], fun _ => rfl⟩⟩
      map_zero := by
        apply Subtype.ext
        apply Prod.ext
        · exact Int.mul_zero (k : Int)
        · rfl
      map_add := fun a b => by
        apply Subtype.ext
        apply Prod.ext
        · exact Int.mul_add (k : Int) a.val b.val
        · apply Fin.ext
          change 0 = (0 + 0) % k
          simp }
  pSPush := fun q =>
    { toFun := fun s =>
        ⟨if q = 0 then (k : Int) * s.val else s.val,
          fun h => by
            by_cases hq : q = 0
            · rw [if_pos hq, s.property h, Int.mul_zero]
            · rw [if_neg hq, s.property h]⟩
      map_zero := by
        apply Subtype.ext
        dsimp only
        by_cases hq : q = 0
        · rw [if_pos hq]; exact Int.mul_zero (k : Int)
        · rw [if_neg hq]
      map_add := fun a b => by
        apply Subtype.ext
        by_cases hq : q = 0
        · simp only [if_pos hq]; exact Int.mul_add (k : Int) a.val b.val
        · simp only [if_neg hq] }
  divK := ⟨((k : Int), ⟨0, hk⟩), ⟨fun h => absurd rfl h, fun _ => rfl⟩⟩
  proj_pPush := fun _ a b => by
    apply Subtype.ext
    apply Prod.ext
    · change (k : Int) * (a.val * b.val.1) = ((k : Int) * a.val) * b.val.1
      rw [Int.mul_assoc]
    · exact (zmodMulInt_mul_k k hk a.val b.val.2).symm
  proj_pTildePush := fun _ u d => by
    apply Subtype.ext
    apply Prod.ext
    · change (k : Int) * (u.val.1 * d.val) = u.val.1 * ((k : Int) * d.val)
      rw [← Int.mul_assoc, Int.mul_comm (k : Int) u.val.1, Int.mul_assoc]
    · exact (zmodMulInt_zero_right k hk u.val.1).symm
  base_change := fun _ _ => rfl
  push_delta := fun q s => by
    apply Subtype.ext
    apply Prod.ext
    · by_cases hq : q = 0
      · have hq1 : q + 1 ≠ 0 := by omega
        change (k : Int) * (if q = 0 then s.val else 0) =
          if q = 0 then (k : Int) * (if q + 1 = 0 then (k : Int) * s.val else s.val) else 0
        rw [if_pos hq, if_pos hq, if_neg hq1]
      · change (k : Int) * (if q = 0 then s.val else 0) =
          if q = 0 then (k : Int) * (if q + 1 = 0 then (k : Int) * s.val else s.val) else 0
        rw [if_neg hq, if_neg hq, Int.mul_zero]
    · rfl
  quillen_torsor_one := by
    apply Subtype.ext
    apply Prod.ext
    · exact Int.mul_one (k : Int)
    · rfl
  pSPush_reduced_maps := fun q s hs => by
    apply Subtype.ext
    have hsv : (if q = 0 then s.val else 0) = 0 := congrArg Subtype.val hs
    by_cases hq : q = 0
    · rw [if_pos hq] at hsv
      change (if q = 0 then (if q = 0 then (k : Int) * s.val else s.val) else 0) = 0
      rw [if_pos hq, if_pos hq, hsv, Int.mul_zero]
    · change (if q = 0 then (if q = 0 then (k : Int) * s.val else s.val) else 0) = 0
      rw [if_neg hq]
  pSPush_reduced_surj := fun q t ht => by
    have htv : (if q = 0 then t.val else 0) = 0 := congrArg Subtype.val ht
    by_cases hq : q = 0
    · rw [if_pos hq] at htv
      refine ⟨⟨0, fun _ => rfl⟩, ?_, ?_⟩
      · apply Subtype.ext
        change (if q = 0 then (0 : Int) else 0) = 0
        rw [if_pos hq]
      · apply Subtype.ext
        change (if q = 0 then (k : Int) * 0 else 0) = t.val
        rw [if_pos hq, htv, Int.mul_zero]
    · refine ⟨t, ?_, ?_⟩
      · apply Subtype.ext
        change (if q = 0 then t.val else 0) = 0
        rw [if_neg hq]
      · apply Subtype.ext
        change (if q = 0 then (k : Int) * t.val else t.val) = t.val
        rw [if_neg hq]

private theorem part3_nonvacuous (k : Nat) (hk : k ≥ 2) :
    ∃ S : QuillenGysinSetup,
      S.eulerClass ≠ (S.hBZ 2).zero ∧ S.divK ≠ (S.hBZ 0).zero := by
  have hk0 : k > 0 := by omega
  refine ⟨ordinaryCohomologyModel k hk0, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun p => p.val.2.val) heq
    change ((intToZMod k hk0 1).val + 0) % k = 0 at hval
    rw [Nat.add_zero, Nat.mod_eq_of_lt (intToZMod k hk0 1).isLt] at hval
    change Int.toNat ((1 : Int) % (k : Int)) = 0 at hval
    have h1 : (1 : Int) % (k : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · intro hdiv
    have hv := congrArg (fun p => p.val.1) hdiv
    change (k : Int) = 0 at hv
    omega

/-! ### 4. Part 4: Universal Formal Group Law Divided `k`-Series Exactness -/

private theorem cr_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cr_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem cr_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero
      = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) := by
          rw [← R.add_assoc, R.neg_add_cancel, R.zero_add]
    _ = R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := by rw [h]
    _ = R.zero := R.neg_add_cancel (R.mul a R.zero)

private theorem cr_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private theorem sumTo_congr (R : CommRingData) {f g : Nat → R.Carrier} :
    ∀ n : Nat, (∀ i : Nat, i ≤ n → f i = g i) → sumTo R f n = sumTo R g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
      change R.add (sumTo R f n) (f (n + 1)) = R.add (sumTo R g n) (g (n + 1))
      rw [sumTo_congr R n (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

private theorem sumTo_eq_zero (R : CommRingData) {f : Nat → R.Carrier} :
    ∀ n : Nat, (∀ i : Nat, i ≤ n → f i = R.zero) → sumTo R f n = R.zero
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
      change R.add (sumTo R f n) (f (n + 1)) = R.zero
      rw [sumTo_eq_zero R n (fun i hi => h i (Nat.le_succ_of_le hi)),
          h (n + 1) (Nat.le_refl _), R.zero_add]

private theorem sumTo_single (R : CommRingData) {f : Nat → R.Carrier} :
    ∀ (n j : Nat), j ≤ n → (∀ i : Nat, i ≤ n → i ≠ j → f i = R.zero) →
      sumTo R f n = f j
  | 0, j, hj, _ => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; rfl
  | n + 1, j, hj, h => by
      change R.add (sumTo R f n) (f (n + 1)) = f j
      by_cases hjeq : j = n + 1
      · subst hjeq
        rw [sumTo_eq_zero R n (fun i hi => h i (Nat.le_succ_of_le hi) (by omega)), R.zero_add]
      · have hjle : j ≤ n := by omega
        rw [sumTo_single R n j hjle (fun i hi hne => h i (Nat.le_succ_of_le hi) hne),
            h (n + 1) (Nat.le_refl _) (by omega), cr_add_zero]

private theorem sumTo_shift (R : CommRingData) (f : Nat → R.Carrier) :
    ∀ n : Nat, sumTo R f (n + 1) = R.add (f 0) (sumTo R (fun i => f (i + 1)) n)
  | 0 => rfl
  | n + 1 => by
      change R.add (sumTo R f (n + 1)) (f (n + 2)) =
        R.add (f 0) (R.add (sumTo R (fun i => f (i + 1)) n) (f (n + 2)))
      rw [sumTo_shift R f n, R.add_assoc]

private theorem fpsMul_var_left_zero (R : CommRingData) (f : FPS R) :
    fpsMul R (fpsVar R) f 0 = R.zero := by
  change R.mul R.zero (f 0) = R.zero
  exact cr_zero_mul R (f 0)

private theorem fpsMul_var_left_succ (R : CommRingData) (f : FPS R) (n : Nat) :
    fpsMul R (fpsVar R) f (n + 1) = f n := by
  unfold fpsMul
  rw [sumTo_single R (n + 1) 1 (by omega)]
  · change R.mul R.one (f (n + 1 - 1)) = f n
    rw [R.one_mul, Nat.add_sub_cancel]
  · intro i _ hne
    have hvar : fpsVar R i = R.zero := by
      unfold fpsVar
      cases i with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => exact False.elim (hne rfl)
        | succ _ => rfl
    rw [hvar, cr_zero_mul]

private theorem fpsMul_assoc_var (R : CommRingData) (phi g : FPS R) :
    fpsMul R (fpsMul R (fpsVar R) phi) g = fpsMul R (fpsVar R) (fpsMul R phi g) := by
  funext n
  cases n with
  | zero =>
    rw [fpsMul_var_left_zero]
    change R.mul (fpsMul R (fpsVar R) phi 0) (g 0) = R.zero
    rw [fpsMul_var_left_zero, cr_zero_mul]
  | succ m =>
    rw [fpsMul_var_left_succ]
    unfold fpsMul
    rw [sumTo_shift]
    have h0 : R.mul (sumTo R (fun i => R.mul (fpsVar R i) (phi (0 - i))) 0) (g (m + 1 - 0)) = R.zero := by
      change R.mul (R.mul R.zero (phi 0)) (g (m + 1)) = R.zero
      rw [cr_zero_mul, cr_zero_mul]
    rw [h0, R.zero_add]
    apply sumTo_congr R m
    intro i _
    have hv : sumTo R (fun j => R.mul (fpsVar R j) (phi (i + 1 - j))) (i + 1) = phi i :=
      fpsMul_var_left_succ R phi i
    rw [hv]
    have hsub : m + 1 - (i + 1) = m - i := Nat.succ_sub_succ m i
    rw [hsub]

private theorem fpsMul_split_right (R : CommRingData) (phi g : FPS R) :
    fpsMul R phi g =
      fpsAdd R (fpsScale R (g 0) phi)
        (fpsMul R (fpsMul R (fpsVar R) phi) (fun n => g (n + 1))) := by
  funext n
  cases n with
  | zero =>
    unfold fpsMul fpsAdd fpsScale
    change R.mul (phi 0) (g 0) =
      R.add (R.mul (g 0) (phi 0)) (R.mul (fpsMul R (fpsVar R) phi 0) (g 1))
    rw [fpsMul_var_left_zero, cr_zero_mul, cr_add_zero, R.mul_comm]
  | succ m =>
    rw [fpsAdd, fpsScale, fpsMul_assoc_var, fpsMul_var_left_succ]
    unfold fpsMul
    change R.add (sumTo R (fun i => R.mul (phi i) (g (m + 1 - i))) m)
      (R.mul (phi (m + 1)) (g (m + 1 - (m + 1)))) =
      R.add (R.mul (g 0) (phi (m + 1))) (sumTo R (fun i => R.mul (phi i) (g (m - i + 1))) m)
    rw [Nat.sub_self, R.add_comm, R.mul_comm (g 0) (phi (m + 1))]
    congr 1
    apply sumTo_congr R m
    intro i hi
    have hsub : m + 1 - i = m - i + 1 := by omega
    rw [hsub]

private theorem fpsMul_one_left (R : CommRingData) (f : FPS R) :
    fpsMul R (fpsOne R) f = f := by
  funext n
  unfold fpsMul
  rw [sumTo_single R n 0 (Nat.zero_le n)]
  · change R.mul R.one (f (n - 0)) = f n
    rw [R.one_mul, Nat.sub_zero]
  · intro i _ hne
    have h1 : fpsOne R i = R.zero := by
      cases i with
      | zero => exact False.elim (hne rfl)
      | succ _ => rfl
    rw [h1, cr_zero_mul]

private theorem fpsMul_one_right (R : CommRingData) (f : FPS R) :
    fpsMul R f (fpsOne R) = f := by
  funext n
  unfold fpsMul
  rw [sumTo_single R n n (Nat.le_refl n)]
  · rw [Nat.sub_self]
    exact cr_mul_one R (f n)
  · intro i hi hne
    have h1 : fpsOne R (n - i) = R.zero := by
      cases hni : n - i with
      | zero => omega
      | succ _ => rfl
    rw [h1, cr_mul_zero]

private theorem kSeries_zero_coeff (R : CommRingData) (F : FormalGroupLaw R) :
    ∀ k : Nat, kSeries R F k 0 = R.zero
  | 0 => rfl
  | k + 1 => by
      change R.mul (F.coeff 0 0) (fpsMul R (fpsOne R) (fpsOne R) 0) = R.zero
      rw [F.coeff_zero_zero, cr_zero_mul]

private theorem kSeries_one_coeff (R : CommRingData) (F : FormalGroupLaw R) :
    ∀ k : Nat, kSeries R F k 1 = natCast R k
  | 0 => rfl
  | k + 1 => by
      change R.add
        (R.add
          (R.mul (F.coeff 0 0) (fpsMul R (fpsOne R) (fpsOne R) 1))
          (R.mul (F.coeff 0 1) (fpsMul R (fpsOne R) (fpsMul R (fpsOne R) (fpsVar R)) 1)))
        (R.mul (F.coeff 1 0) (fpsMul R (fpsMul R (fpsOne R) (kSeries R F k)) (fpsOne R) 1)) =
        R.add (natCast R k) R.one
      rw [F.coeff_zero_zero, cr_zero_mul, R.zero_add,
          F.coeff_zero_one, R.one_mul,
          F.coeff_one_zero, R.one_mul,
          fpsMul_one_left, fpsMul_one_left, fpsMul_one_left, fpsMul_one_right,
          kSeries_one_coeff R F k, R.add_comm]
      rfl

private theorem kSeries_eq_var_mul_divided (R : CommRingData) (F : FormalGroupLaw R) (k : Nat) :
    kSeries R F k = fpsMul R (fpsVar R) (dividedKSeries R F k) := by
  funext n
  cases n with
  | zero =>
    rw [fpsMul_var_left_zero, kSeries_zero_coeff]
  | succ m =>
    rw [fpsMul_var_left_succ]
    rfl

private theorem part4_fgl_exact (R : CommRingData) (F : FormalGroupLaw R) (k : Nat) :
    kSeries R F k = fpsMul R (fpsVar R) (dividedKSeries R F k) ∧
    dividedKSeries R F k 0 = natCast R k ∧
    ∀ f : FPS R,
      (∃ g : FPS R, fpsMul R (fpsVar R) f = fpsMul R (kSeries R F k) g) ↔
        (∃ (c : R.Carrier) (h : FPS R),
          f = fpsAdd R (fpsScale R c (dividedKSeries R F k))
                (fpsMul R (kSeries R F k) h)) := by
  have hk := kSeries_eq_var_mul_divided R F k
  refine ⟨hk, kSeries_one_coeff R F k, fun f => ?_⟩
  constructor
  · rintro ⟨g, hg⟩
    have hfg : f = fpsMul R (dividedKSeries R F k) g := by
      funext n
      have h1 := congrFun hg (n + 1)
      rw [hk, fpsMul_assoc_var, fpsMul_var_left_succ, fpsMul_var_left_succ] at h1
      exact h1
    refine ⟨g 0, fun n => g (n + 1), ?_⟩
    rw [hfg, fpsMul_split_right R (dividedKSeries R F k) g, ← hk]
  · rintro ⟨c, h, rfl⟩
    let g : FPS R := fun n =>
      match n with
      | 0 => c
      | m + 1 => h m
    refine ⟨g, ?_⟩
    have hsplit : fpsMul R (dividedKSeries R F k) g =
        fpsAdd R (fpsScale R c (dividedKSeries R F k)) (fpsMul R (kSeries R F k) h) := by
      rw [fpsMul_split_right R (dividedKSeries R F k) g, ← hk]
    rw [← hsplit, hk, fpsMul_assoc_var]

end OMA.S_mo_506042

theorem OMA.solution : type_of% @OMA.S_mo_506042.main :=
  ⟨fun S q =>
    ⟨OMA.S_mo_506042.pPush_eq_divK S q,
     OMA.S_mo_506042.suspension_exists_unique S q,
     fun x u _ hgb => OMA.S_mo_506042.quillen_square_commutes S q x u hgb⟩,
   fun S q y => OMA.S_mo_506042.quillen_seq_exact S q y,
   fun k hk => OMA.S_mo_506042.part3_nonvacuous k hk,
   fun R F k => OMA.S_mo_506042.part4_fgl_exact R F k⟩
