import OMAStatements.S_mo_349856

open OMA.S_mo_349856

/-!
Constructive, zero-`Classical.choice` proof of `OMA.S_mo_349856.main` in pure `Mathlib.Init`.
-/

/-! ### Helper Lemmas: Sums, Products, and Symmetric-Power Dimensions -/

private theorem finSum_zero_vec (b : Nat) : finSum b (fun _ => 0) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      show finSum b (fun _ => 0) + 0 = 0
      rw [ih]

private def basisVec (b : Nat) (c : Nat) : Fin b → Nat :=
  fun i => if i.val = 0 then c else 0

private theorem finSum_basisVec : ∀ (b : Nat), 1 ≤ b → ∀ c : Nat, finSum b (basisVec b c) = c
  | 0, hb, _ => False.elim (Nat.not_succ_le_zero 0 hb)
  | 1, _, c => by
      show 0 + (if 0 = 0 then c else 0) = c
      simp only [↓reduceIte, Nat.zero_add]
  | b + 2, _, c => by
      have ih := finSum_basisVec (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) c
      show finSum (b + 1) (fun i => basisVec (b + 2) c ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (b + 1))⟩) +
          basisVec (b + 2) c ⟨b + 1, Nat.lt_succ_self (b + 1)⟩ = c
      have hfun : (fun i : Fin (b + 1) =>
          basisVec (b + 2) c ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (b + 1))⟩) = basisVec (b + 1) c := rfl
      rw [hfun, ih]
      have hne : ¬ (b + 1 = 0) := Nat.succ_ne_zero b
      dsimp only [basisVec]
      simp only [hne, ↓reduceIte, Nat.add_zero]

private theorem listSum_append (l1 l2 : List Nat) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listSum, Nat.zero_add]
  | cons a rest ih =>
      simp only [List.cons_append, listSum, ih, Nat.add_assoc]

private theorem listSum_replicate_zero (k : Nat) : listSum (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show 0 + listSum (List.replicate k 0) = 0
      rw [ih]

private theorem weightedSum_append (start : Nat) (l1 l2 : List Nat) :
    weightedSum start (l1 ++ l2) = weightedSum start l1 + weightedSum (start + l1.length) l2 := by
  induction l1 generalizing start with
  | nil =>
      simp only [List.nil_append, weightedSum, List.length_nil, Nat.add_zero, Nat.zero_add]
  | cons a rest ih =>
      simp only [List.cons_append, weightedSum, List.length_cons]
      rw [ih (start + 1)]
      have hlen : start + 1 + rest.length = start + (rest.length + 1) := by omega
      rw [hlen, Nat.add_assoc]

private theorem weightedSum_replicate_zero (start k : Nat) :
    weightedSum start (List.replicate k 0) = 0 := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
      show start * 0 + weightedSum (start + 1) (List.replicate k 0) = 0
      rw [Nat.mul_zero, Nat.zero_add, ih]

private theorem weightedSum_shift (start : Nat) (l : List Nat) :
    weightedSum (start + 1) l = weightedSum start l + listSum l := by
  induction l generalizing start with
  | nil => rfl
  | cons a rest ih =>
      simp only [weightedSum, listSum]
      rw [ih (start + 1), Nat.add_mul, Nat.one_mul]
      omega

private theorem listSum_le_weightedSum (start : Nat) (hs : 1 ≤ start) (l : List Nat) :
    listSum l ≤ weightedSum start l := by
  induction l generalizing start with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
      simp only [listSum, weightedSum]
      have h1 : a ≤ start * a := by
        calc a = 1 * a := (Nat.one_mul a).symm
          _ ≤ start * a := Nat.mul_le_mul_right a hs
      have h2 : listSum rest ≤ weightedSum (start + 1) rest :=
        ih (start + 1) (Nat.le_trans hs (Nat.le_succ start))
      exact Nat.add_le_add h1 h2

private theorem all_zero_of_weightedSum_zero (start : Nat) (hs : 1 ≤ start) (l : List Nat)
    (hz : weightedSum start l = 0) : ∀ a ∈ l, a = 0 := by
  induction l generalizing start with
  | nil => intro _ hm; exact nomatch hm
  | cons x rest ih =>
      simp only [weightedSum] at hz
      have hx : start * x = 0 := Nat.eq_zero_of_add_eq_zero_right hz
      have hrest : weightedSum (start + 1) rest = 0 := Nat.eq_zero_of_add_eq_zero_left hz
      have hx0 : x = 0 := by
        cases Nat.mul_eq_zero.mp hx with
        | inl hs0 => exact False.elim (Nat.ne_of_gt hs hs0)
        | inr hx0 => exact hx0
      intro a ha
      cases ha with
      | head => exact hx0
      | tail _ hmem => exact ih (start + 1) (Nat.le_trans hs (Nat.le_succ start)) hrest a hmem

private theorem getLast?_mem {α : Type} : ∀ (l : List α) (a : α), l.getLast? = some a → a ∈ l
  | [], _, h => nomatch h
  | [x], a, h => by
      cases h
      exact List.Mem.head _
  | _ :: y :: rest, a, h => by
      have hsub : (y :: rest).getLast? = some a := h
      exact List.Mem.tail _ (getLast?_mem (y :: rest) a hsub)

private theorem nil_of_weightedSum_zero_noTrail (l : List Nat)
    (hz : weightedSum 1 l = 0) (hnt : ∀ last, l.getLast? = some last → last ≠ 0) : l = [] := by
  cases hl : l with
  | nil => rfl
  | cons a rest =>
      have hne : (a :: rest).getLast? ≠ none := by
        rw [List.getLast?_eq_getElem?]
        have hpos : 0 < (a :: rest).length := Nat.zero_lt_succ _
        rw [List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.zero_lt_one)]
        intro hc
        exact nomatch hc
      cases hgl : (a :: rest).getLast? with
      | none => exact False.elim (hne hgl)
      | some last =>
          have hmem : last ∈ a :: rest := getLast?_mem (a :: rest) last hgl
          rw [hl] at hz hnt
          have hlast0 : last = 0 := all_zero_of_weightedSum_zero 1 (Nat.le_refl 1) (a :: rest) hz last hmem
          exact False.elim (hnt last hgl hlast0)

private theorem symDim_zero (b : Nat) : symDim b 0 = 1 := by
  cases b <;> simp only [symDim]

private theorem symDim_one (b : Nat) : symDim b 1 = b := by
  induction b with
  | zero => simp only [symDim]
  | succ b ih =>
      rw [symDim, ih, symDim_zero]

private theorem symDim_two (b : Nat) : 2 * symDim b 2 = b * (b + 1) := by
  induction b with
  | zero => simp only [symDim, Nat.mul_zero, Nat.zero_mul]
  | succ b ih =>
      rw [symDim, Nat.mul_add, ih, symDim_one]
      have h1 : (b + 1) * (b + 2) = b * (b + 1) + 2 * (b + 1) := by
        rw [Nat.mul_comm (b + 1) (b + 2), Nat.add_mul, Nat.mul_comm 2 (b + 1)]
      exact h1.symm

private theorem symDim_three (b : Nat) : 6 * symDim b 3 = b * (b + 1) * (b + 2) := by
  induction b with
  | zero => simp only [symDim, Nat.mul_zero, Nat.zero_mul]
  | succ b ih =>
      rw [symDim, Nat.mul_add, ih]
      have h2 : 6 * symDim (b + 1) 2 = 3 * (2 * symDim (b + 1) 2) := by
        rw [← Nat.mul_assoc]
      rw [h2, symDim_two]
      have h3 : b * (b + 1) * (b + 2) + 3 * ((b + 1) * (b + 2)) =
          (b + 3) * ((b + 1) * (b + 2)) := by
        rw [Nat.mul_assoc b (b + 1) (b + 2), ← Nat.add_mul b 3 ((b + 1) * (b + 2))]
      rw [h3, Nat.mul_comm (b + 3) ((b + 1) * (b + 2)), Nat.mul_assoc]

/-! ### Pillar 1 Proof: Fock–Orbifold Bijection and Low-Degree Dimensions -/

private theorem orb_map_eq_mults {b : Nat} (y : OrbBasisElem b) :
    y.cohom.map (finSum b) = y.sector.mults := by
  apply List.ext_getElem
  · rw [List.length_map, y.hlen]
  · intro j h1 h2
    rw [List.getElem_map]
    exact y.hdeg j (by rw [y.hlen]; exact h2)

private theorem orbBasisElem_eq {b : Nat} {y1 y2 : OrbBasisElem b}
    (hs : y1.sector.mults = y2.sector.mults) (hc : y1.cohom = y2.cohom) : y1 = y2 := by
  cases y1 with
  | mk s1 c1 hl1 hd1 =>
      cases y2 with
      | mk s2 c2 hl2 hd2 =>
          cases s1 with
          | mk m1 nt1 =>
              cases s2 with
              | mk m2 nt2 =>
                  dsimp only at hs hc
                  subst hs
                  subst hc
                  rfl

private theorem pillar1_fock_to_orb_inv (b : Nat) (x : FockMonomial b) :
    orbToFock (fockToOrb x) = x ∧
    (fockToOrb x).sector.symDeg = x.tDegree ∧
    (fockToOrb x).sector.numCycles = x.order := by
  refine ⟨?_, rfl, rfl⟩
  cases x
  rfl

private theorem pillar1_orb_to_fock_inv (b : Nat) (y : OrbBasisElem b) :
    fockToOrb (orbToFock y) = y ∧
    (orbToFock y).tDegree = y.sector.symDeg ∧
    (orbToFock y).order = y.sector.numCycles := by
  have hmap := orb_map_eq_mults y
  refine ⟨orbBasisElem_eq hmap rfl, ?_, ?_⟩
  · show weightedSum 1 (y.cohom.map (finSum b)) = weightedSum 1 y.sector.mults
    rw [hmap]
  · show listSum (y.cohom.map (finSum b)) = listSum y.sector.mults
    rw [hmap]

private theorem pillar1_low_degree_dims (b : Nat) :
    sectorDim b [] = 1 ∧
    sectorDim b [1] = b ∧
    2 * (sectorDim b [2] + sectorDim b [0, 1]) = b * (b + 3) ∧
    6 * (sectorDim b [3] + sectorDim b [1, 1] + sectorDim b [0, 0, 1]) =
      b * (b + 1) * (b + 2) + 6 * b * b + 6 * b := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show symDim b 1 * 1 = b
    rw [symDim_one, Nat.mul_one]
  · show 2 * (symDim b 2 * 1 + symDim b 0 * (symDim b 1 * 1)) = b * (b + 3)
    simp only [Nat.mul_one, symDim_zero, Nat.one_mul, symDim_one, Nat.mul_add, symDim_two]
    omega
  · show 6 * (symDim b 3 * 1 + symDim b 1 * (symDim b 1 * 1) +
        symDim b 0 * (symDim b 0 * (symDim b 1 * 1))) =
        b * (b + 1) * (b + 2) + 6 * b * b + 6 * b
    simp only [Nat.mul_one, symDim_zero, Nat.one_mul, symDim_one, Nat.mul_add, symDim_three,
      Nat.mul_assoc]

/-! ### Pillar 2 Proof: Cycle Length, Centralizer Order, and Orbifold Age -/

private theorem natFact_pos : ∀ m : Nat, 0 < natFact m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.mul_pos (Nat.zero_lt_succ m) (natFact_pos m)

private theorem nat_pow_pos (s : Nat) (hs : 0 < s) : ∀ m : Nat, 0 < s ^ m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.mul_pos (nat_pow_pos s hs m) hs

private theorem centralizerProd_pos (start : Nat) (hs : 0 < start) (l : List Nat) :
    0 < centralizerProd start l := by
  induction l generalizing start with
  | nil => exact Nat.zero_lt_one
  | cons m rest ih =>
      show 0 < (start ^ m * natFact m) * centralizerProd (start + 1) rest
      exact Nat.mul_pos (Nat.mul_pos (nat_pow_pos start hs m) (natFact_pos m))
        (ih (start + 1) (Nat.zero_lt_succ start))

private theorem centralizerProd_append (start : Nat) (l1 l2 : List Nat) :
    centralizerProd start (l1 ++ l2) =
      centralizerProd start l1 * centralizerProd (start + l1.length) l2 := by
  induction l1 generalizing start with
  | nil =>
      simp only [List.nil_append, centralizerProd, List.length_nil, Nat.add_zero, Nat.one_mul]
  | cons m rest ih =>
      simp only [List.cons_append, centralizerProd, List.length_cons]
      rw [ih (start + 1)]
      have hlen : start + 1 + rest.length = start + (rest.length + 1) := by omega
      rw [hlen]
      simp only [Nat.mul_assoc]

private theorem centralizerProd_replicate_zero (start k : Nat) :
    centralizerProd start (List.replicate k 0) = 1 := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
      show (start ^ 0 * natFact 0) * centralizerProd (start + 1) (List.replicate k 0) = 1
      rw [ih]
      rfl

private theorem ageDoubleAux_eq (n offset : Nat) (l : List Nat) :
    ageDoubleAux n offset l = n * (weightedSum (offset + 1) l - listSum l) := by
  induction l generalizing offset with
  | nil =>
      simp only [ageDoubleAux, weightedSum, listSum, Nat.sub_self, Nat.mul_zero]
  | cons m rest ih =>
      simp only [ageDoubleAux, weightedSum, listSum]
      rw [ih (offset + 1)]
      have h1 : m ≤ (offset + 1) * m := by
        calc m = 1 * m := (Nat.one_mul m).symm
          _ ≤ (offset + 1) * m := Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le offset))
      have h2 : listSum rest ≤ weightedSum (offset + 2) rest :=
        listSum_le_weightedSum (offset + 2) (Nat.succ_le_succ (Nat.zero_le (offset + 1))) rest
      have hsub : ((offset + 1) * m + weightedSum (offset + 2) rest) - (m + listSum rest) =
          offset * m + (weightedSum (offset + 2) rest - listSum rest) := by
        have hmul : (offset + 1) * m = offset * m + m := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hsub, Nat.mul_add]

private theorem pillar2_single_cycle (r : Nat) (hr : 1 ≤ r) :
    (singleCycleProfile r).symDeg = r ∧
    (singleCycleProfile r).numCycles = 1 ∧
    (singleCycleProfile r).centralizerOrder = r ∧
    ∀ n : Nat, (singleCycleProfile r).ageDouble n = n * (r - 1) := by
  have hdeg : (singleCycleProfile r).symDeg = r := by
    show weightedSum 1 (List.replicate (r - 1) 0 ++ [1]) = r
    rw [weightedSum_append, weightedSum_replicate_zero, List.length_replicate, Nat.zero_add]
    show (1 + (r - 1)) * 1 + 0 = r
    omega
  have hnum : (singleCycleProfile r).numCycles = 1 := by
    show listSum (List.replicate (r - 1) 0 ++ [1]) = 1
    rw [listSum_append, listSum_replicate_zero, Nat.zero_add]
    rfl
  have hcent : (singleCycleProfile r).centralizerOrder = r := by
    show centralizerProd 1 (List.replicate (r - 1) 0 ++ [1]) = r
    rw [centralizerProd_append, centralizerProd_replicate_zero, List.length_replicate, Nat.one_mul]
    show ((1 + (r - 1)) ^ 1 * natFact 1) * 1 = r
    have hpow : (1 + (r - 1)) ^ 1 = r := by
      rw [Nat.pow_one]
      omega
    rw [hpow]
    show (r * 1) * 1 = r
    rw [Nat.mul_one, Nat.mul_one]
  refine ⟨hdeg, hnum, hcent, fun n => ?_⟩
  show ageDoubleAux n 0 (singleCycleProfile r).mults = n * (r - 1)
  rw [ageDoubleAux_eq]
  change n * ((singleCycleProfile r).symDeg - (singleCycleProfile r).numCycles) = n * (r - 1)
  rw [hdeg, hnum]

private theorem pillar2_untwisted (m : Nat) (hm : 1 ≤ m) :
    (untwistedProfile m hm).symDeg = m ∧
    (untwistedProfile m hm).numCycles = m ∧
    (untwistedProfile m hm).centralizerOrder = natFact m := by
  refine ⟨?_, ?_, ?_⟩
  · show 1 * m + 0 = m
    rw [Nat.one_mul, Nat.add_zero]
  · show m + 0 = m
    rw [Nat.add_zero]
  · show (1 ^ m * natFact m) * 1 = natFact m
    rw [Nat.one_pow, Nat.one_mul, Nat.mul_one]

private theorem pillar2_age_zero_iff (n : Nat) (hn : 1 ≤ n) (lam : CycleProfile) :
    lam.ageDouble n = 0 ↔ lam.symDeg = lam.numCycles := by
  rw [show lam.ageDouble n = n * (lam.symDeg - lam.numCycles) from ageDoubleAux_eq n 0 lam.mults]
  have hle : lam.numCycles ≤ lam.symDeg := listSum_le_weightedSum 1 (Nat.le_refl 1) lam.mults
  constructor
  · intro h0
    cases Nat.mul_eq_zero.mp h0 with
    | inl hn0 => exact False.elim (Nat.ne_of_gt hn hn0)
    | inr hsub => omega
  · intro heq
    rw [heq, Nat.sub_self, Nat.mul_zero]

/-! ### Pillar 3 Proof: Why `t ℂ[t]` and Not `ℂ[t]` -/

private def untwistedMonomial (b : Nat) (hb : 1 ≤ b) (d : Nat) : FockMonomial b :=
  match d with
  | 0 => fockEmpty b
  | d' + 1 => {
      rows := [basisVec b (d' + 1)]
      noTrail := fun last hlast => by
        rw [List.getLast?_singleton] at hlast
        cases hlast
        rw [finSum_basisVec b hb (d' + 1)]
        exact Nat.succ_ne_zero d'
    }

private theorem untwistedMonomial_tDegree (b : Nat) (hb : 1 ≤ b) (d : Nat) :
    (untwistedMonomial b hb d).tDegree = d := by
  cases d with
  | zero => rfl
  | succ d' =>
      show 1 * finSum b (basisVec b (d' + 1)) + 0 = d' + 1
      rw [finSum_basisVec b hb (d' + 1), Nat.one_mul, Nat.add_zero]

private theorem pillar3_zero_infinite (b d : Nat) (hb : 1 ≤ b) :
    ∃ inj : Nat → FockWithZero b,
      (∀ m, (inj m).tDegree = d) ∧
      (∀ m1 m2, inj m1 = inj m2 → m1 = m2) := by
  refine ⟨fun m => ⟨basisVec b m, untwistedMonomial b hb d⟩,
    fun _ => untwistedMonomial_tDegree b hb d, ?_⟩
  intro m1 m2 heq
  have hzero : basisVec b m1 = basisVec b m2 := congrArg FockWithZero.zeroExp heq
  have h0 : basisVec b m1 ⟨0, hb⟩ = basisVec b m2 ⟨0, hb⟩ := congrFun hzero ⟨0, hb⟩
  dsimp only [basisVec] at h0
  simp only [↓reduceIte] at h0
  exact h0

private theorem pillar3_deg_zero_singleton (b : Nat) (x : FockMonomial b) (hz : x.tDegree = 0) :
    x = fockEmpty b := by
  have hnt : ∀ last, (x.rows.map (finSum b)).getLast? = some last → last ≠ 0 := by
    intro last hlast
    rw [List.getLast?_map] at hlast
    cases hgl : x.rows.getLast? with
    | none => rw [hgl] at hlast; exact nomatch hlast
    | some v =>
        rw [hgl] at hlast
        cases hlast
        exact x.noTrail v hgl
  have hmap_nil : x.rows.map (finSum b) = [] := nil_of_weightedSum_zero_noTrail _ hz hnt
  have hrows_nil : x.rows = [] := List.map_eq_nil_iff.mp hmap_nil
  cases x with
  | mk rows nt =>
      dsimp only at hrows_nil
      subst hrows_nil
      rfl

/-! ### Pillar 4 Proof: Refuting Order `k` ↔ `H*_orb(S^k(X))` -/

private theorem pillar4_order_le_and_eq_iff (b : Nat) (x : FockMonomial b) :
    x.order ≤ x.tDegree ∧ (x.order = x.tDegree ↔ x.rows.length ≤ 1) := by
  refine ⟨listSum_le_weightedSum 1 (Nat.le_refl 1) _, ?_⟩
  constructor
  · intro heq
    cases hr : x.rows with
    | nil => exact Nat.zero_le 1
    | cons v0 rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons v1 tail =>
            have hnt_tail : ∀ last, ((v1 :: tail).map (finSum b)).getLast? = some last → last ≠ 0 := by
              intro last hlast
              rw [List.getLast?_map] at hlast
              cases hgl : (v1 :: tail).getLast? with
              | none => rw [hgl] at hlast; exact nomatch hlast
              | some v =>
                  rw [hgl] at hlast
                  cases hlast
                  have hgl_full : x.rows.getLast? = some v := by
                    rw [hr]
                    exact hgl
                  exact x.noTrail v hgl_full
            have hdeg_exp : x.tDegree = finSum b v0 + listSum ((v1 :: tail).map (finSum b)) +
                weightedSum 1 ((v1 :: tail).map (finSum b)) := by
              show weightedSum 1 (x.rows.map (finSum b)) = _
              rw [hr]
              show 1 * finSum b v0 + weightedSum 2 ((v1 :: tail).map (finSum b)) = _
              rw [Nat.one_mul, weightedSum_shift 1]
              omega
            have hord_exp : x.order = finSum b v0 + listSum ((v1 :: tail).map (finSum b)) := by
              show listSum (x.rows.map (finSum b)) = _
              rw [hr]
              rfl
            have hw0 : weightedSum 1 ((v1 :: tail).map (finSum b)) = 0 := by omega
            have hnil : (v1 :: tail).map (finSum b) = [] :=
              nil_of_weightedSum_zero_noTrail _ hw0 hnt_tail
            exact nomatch hnil
  · intro hlen
    cases hr : x.rows with
    | nil =>
        show listSum (x.rows.map (finSum b)) = weightedSum 1 (x.rows.map (finSum b))
        rw [hr]
        rfl
    | cons v0 rest =>
        cases rest with
        | nil =>
            show listSum (x.rows.map (finSum b)) = weightedSum 1 (x.rows.map (finSum b))
            rw [hr]
            show finSum b v0 + 0 = 1 * finSum b v0 + 0
            rw [Nat.one_mul]
        | cons v1 tail =>
            rw [hr] at hlen
            exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hlen))

private theorem pillar4_realize_order_deg (b k d : Nat) (hb : 1 ≤ b) (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ x : FockMonomial b, x.order = k ∧ x.tDegree = d := by
  if heq : k = d then
    subst heq
    refine ⟨untwistedMonomial b hb k, ?_, untwistedMonomial_tDegree b hb k⟩
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
    | succ k' =>
        show finSum b (basisVec b (k' + 1)) + 0 = k' + 1
        rw [finSum_basisVec b hb (k' + 1), Nat.add_zero]
  else
    have hlt : k < d := Nat.lt_of_le_of_ne hkd heq
    if hk1 : k = 1 then
      subst hk1
      let x : FockMonomial b := {
        rows := List.replicate (d - 1) (fun _ => 0) ++ [basisVec b 1]
        noTrail := fun last hlast => by
          rw [List.getLast?_concat] at hlast
          cases hlast
          rw [finSum_basisVec b hb 1]
          exact Nat.one_ne_zero
      }
      have hmap : x.rows.map (finSum b) = List.replicate (d - 1) 0 ++ [1] := by
        show (List.replicate (d - 1) (fun _ => 0) ++ [basisVec b 1]).map (finSum b) = _
        rw [List.map_append, List.map_replicate, finSum_zero_vec]
        show List.replicate (d - 1) 0 ++ [finSum b (basisVec b 1)] = _
        rw [finSum_basisVec b hb 1]
      refine ⟨x, ?_, ?_⟩
      · show listSum (x.rows.map (finSum b)) = 1
        rw [hmap, listSum_append, listSum_replicate_zero, Nat.zero_add]
        rfl
      · show weightedSum 1 (x.rows.map (finSum b)) = d
        rw [hmap, weightedSum_append, weightedSum_replicate_zero, List.length_replicate, Nat.zero_add]
        show (1 + (d - 1)) * 1 + 0 = d
        omega
    else
      have hk2 : 2 ≤ k := by omega
      let x : FockMonomial b := {
        rows := (basisVec b (k - 1) :: List.replicate (d - k - 1) (fun _ => 0)) ++ [basisVec b 1]
        noTrail := fun last hlast => by
          rw [List.getLast?_concat] at hlast
          cases hlast
          rw [finSum_basisVec b hb 1]
          exact Nat.one_ne_zero
      }
      have hmap : x.rows.map (finSum b) = ((k - 1) :: List.replicate (d - k - 1) 0) ++ [1] := by
        show ((basisVec b (k - 1) :: List.replicate (d - k - 1) (fun _ => 0)) ++ [basisVec b 1]).map (finSum b) = _
        rw [List.map_append, List.map_cons, List.map_replicate, finSum_zero_vec,
          finSum_basisVec b hb (k - 1)]
        show ((k - 1) :: List.replicate (d - k - 1) 0) ++ [finSum b (basisVec b 1)] = _
        rw [finSum_basisVec b hb 1]
      refine ⟨x, ?_, ?_⟩
      · show listSum (x.rows.map (finSum b)) = k
        rw [hmap, listSum_append]
        show ((k - 1) + listSum (List.replicate (d - k - 1) 0)) + (1 + 0) = k
        rw [listSum_replicate_zero]
        omega
      · show weightedSum 1 (x.rows.map (finSum b)) = d
        rw [hmap, weightedSum_append]
        simp only [List.length_cons, List.length_replicate]
        show (1 * (k - 1) + weightedSum 2 (List.replicate (d - k - 1) 0)) +
            ((1 + (d - k - 1 + 1)) * 1 + 0) = d
        rw [weightedSum_replicate_zero]
        omega

/-! ### Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_349856.main :=
  ⟨⟨pillar1_fock_to_orb_inv, pillar1_orb_to_fock_inv, pillar1_low_degree_dims⟩,
   ⟨fun lam => centralizerProd_pos 1 Nat.zero_lt_one lam.mults,
    pillar2_single_cycle,
    pillar2_untwisted,
    fun n lam => ageDoubleAux_eq n 0 lam.mults,
    pillar2_age_zero_iff⟩,
   ⟨pillar3_zero_infinite, pillar3_deg_zero_singleton⟩,
   ⟨pillar4_order_le_and_eq_iff, pillar4_realize_order_deg⟩⟩
