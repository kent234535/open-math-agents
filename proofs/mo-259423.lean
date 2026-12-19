import OMAStatements.S_mo_259423

open OMA.S_mo_259423

/-!
# Proof of `mo-259423` (EGA IV₃ §8 "standard limit arguments" for DM stacks)

All helper definitions and lemmas are `private` and completely constructive (pure `[propext]`,
zero `Classical.choice`, zero `Quot.sound`), proving `Part1ColimitRingAndUnits`,
`Part2FPAlgebrasAndIsos`, `Part3GroupActionDescent`, and `Part4StandardEtaleDescent`.
-/

/-! ### Section 1: Ring Homomorphism Preservation Lemmas -/

private theorem ring_add_left_cancel {R : Type} (A : CommRingData R) {a b c : R}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

private theorem hom_map_neg {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) (a : R) : φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  have h : B.add (φ.toFun a) (φ.toFun (A.neg a)) = B.add (φ.toFun a) (B.neg (φ.toFun a)) := by
    rw [← φ.map_add, A.add_comm, A.add_left_neg, φ.map_zero, B.add_comm, B.add_left_neg]
  exact ring_add_left_cancel B h

private theorem hom_map_ofNat {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ n : Nat, φ.toFun (ringOfNat A n) = ringOfNat B n
  | 0 => φ.map_zero
  | n + 1 => by
    show φ.toFun (A.add (ringOfNat A n) A.one) = B.add (ringOfNat B n) B.one
    rw [φ.map_add, hom_map_ofNat φ n, φ.map_one]

private theorem hom_map_finSum {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ {n : Nat} (f : Fin n → R),
      φ.toFun (ringFinSum A f) = ringFinSum B (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | _ + 1, f => by
    show φ.toFun (A.add (f ⟨0, _⟩) (ringFinSum A (fun i => f i.succ))) =
      B.add (φ.toFun (f ⟨0, _⟩)) (ringFinSum B (fun i => φ.toFun (f i.succ)))
    rw [φ.map_add, hom_map_finSum φ (fun i => f i.succ)]

private theorem hom_map_matMul {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) {d1 d2 d3 : Nat}
    (M : Fin d3 → Fin d2 → R) (N : Fin d2 → Fin d1 → R) (r : Fin d3) (a : Fin d1) :
    φ.toFun (matMul A M N r a) =
      matMul B (fun u v => φ.toFun (M u v)) (fun u v => φ.toFun (N u v)) r a := by
  unfold matMul
  rw [hom_map_finSum φ]
  congr
  funext x
  exact φ.map_mul (M r x) (N x a)

private theorem hom_map_matId {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) (d : Nat) (r a : Fin d) :
    φ.toFun (matId A d r a) = matId B d r a := by
  unfold matId
  cases Decidable.em (r = a) with
  | inl h => rw [if_pos h, if_pos h, φ.map_one]
  | inr h => rw [if_neg h, if_neg h, φ.map_zero]

/-! ### Section 2: Colimit Congruence, Transport & Finite Lifting/Spreading -/

private theorem colim_refl (D : DirSystem) (a : ColimElem D) : ColimEqv D a a :=
  ⟨a.idx, D.le_refl a.idx, D.le_refl a.idx, rfl⟩

private theorem colim_symm (D : DirSystem) {a b : ColimElem D}
    (h : ColimEqv D a b) : ColimEqv D b a := by
  cases h with
  | intro k hk =>
    cases hk with
    | intro hak h2 =>
      cases h2 with
      | intro hbk heq => exact ⟨k, hbk, hak, heq.symm⟩

private theorem colim_trans (D : DirSystem) {a b c : ColimElem D}
    (hab : ColimEqv D a b) (hbc : ColimEqv D b c) : ColimEqv D a c := by
  cases hab with
  | intro k1 h1 =>
    cases h1 with
    | intro ha1 h1' =>
      cases h1' with
      | intro hb1 heq1 =>
        cases hbc with
        | intro k2 h2 =>
          cases h2 with
          | intro hb2 h2' =>
            cases h2' with
            | intro hc2 heq2 =>
              let k := D.join k1 k2
              have h1k : D.le k1 k := D.le_join_left k1 k2
              have h2k : D.le k2 k := D.le_join_right k1 k2
              refine ⟨k, D.le_trans ha1 h1k, D.le_trans hc2 h2k, ?_⟩
              rw [← D.trans_comp ha1 h1k, heq1, D.trans_comp hb1 h1k,
                  ← D.trans_comp hc2 h2k, ← heq2, D.trans_comp hb2 h2k]

private theorem colim_trans_eqv (D : DirSystem) {i j : D.Idx} (hij : D.le i j) (x : D.Carrier i) :
    ColimEqv D (colimIn D j ((D.trans hij).toFun x)) (colimIn D i x) := by
  refine ⟨j, D.le_refl j, hij, ?_⟩
  exact D.trans_refl j ((D.trans hij).toFun x)

private theorem colim_eqv_of_trans_eq (D : DirSystem) {i j : D.Idx} (hij : D.le i j)
    {a : ColimElem D} {x : D.Carrier i}
    (h : ColimEqv D (colimIn D i x) a) :
    ColimEqv D (colimIn D j ((D.trans hij).toFun x)) a :=
  colim_trans D (colim_trans_eqv D hij x) h

private theorem colim_add_congr (D : DirSystem) {a1 a2 b1 b2 : ColimElem D}
    (ha : ColimEqv D a1 a2) (hb : ColimEqv D b1 b2) :
    ColimEqv D (colimAdd D a1 b1) (colimAdd D a2 b2) := by
  cases ha with
  | intro ka hka =>
    cases hka with
    | intro ha1 hka' =>
      cases hka' with
      | intro ha2 heqa =>
        cases hb with
        | intro kb hkb =>
          cases hkb with
          | intro hb1 hkb' =>
            cases hkb' with
            | intro hb2 heqb =>
              let j1 := D.join a1.idx b1.idx
              let j2 := D.join a2.idx b2.idx
              let k1 := D.join ka kb
              let k2 := D.join j1 j2
              let k := D.join k1 k2
              have hj1k : D.le j1 k := D.le_trans (D.le_join_left j1 j2) (D.le_join_right k1 k2)
              have hj2k : D.le j2 k := D.le_trans (D.le_join_right j1 j2) (D.le_join_right k1 k2)
              have hkak : D.le ka k := D.le_trans (D.le_join_left ka kb) (D.le_join_left k1 k2)
              have hkbk : D.le kb k := D.le_trans (D.le_join_right ka kb) (D.le_join_left k1 k2)
              refine ⟨k, hj1k, hj2k, ?_⟩
              show (D.trans hj1k).toFun ((D.ring j1).add _ _) =
                   (D.trans hj2k).toFun ((D.ring j2).add _ _)
              rw [(D.trans hj1k).map_add, (D.trans hj2k).map_add,
                  D.trans_comp, D.trans_comp, D.trans_comp, D.trans_comp]
              have ha_eq : (D.trans (D.le_trans (D.le_join_left a1.idx b1.idx) hj1k)).toFun a1.val =
                  (D.trans (D.le_trans (D.le_join_left a2.idx b2.idx) hj2k)).toFun a2.val := by
                have h1 : (D.trans (D.le_trans ha1 hkak)).toFun a1.val =
                    (D.trans (D.le_trans ha2 hkak)).toFun a2.val := by
                  rw [← D.trans_comp ha1 hkak, heqa, D.trans_comp ha2 hkak]
                exact h1
              have hb_eq : (D.trans (D.le_trans (D.le_join_right a1.idx b1.idx) hj1k)).toFun b1.val =
                  (D.trans (D.le_trans (D.le_join_right a2.idx b2.idx) hj2k)).toFun b2.val := by
                have h1 : (D.trans (D.le_trans hb1 hkbk)).toFun b1.val =
                    (D.trans (D.le_trans hb2 hkbk)).toFun b2.val := by
                  rw [← D.trans_comp hb1 hkbk, heqb, D.trans_comp hb2 hkbk]
                exact h1
              rw [ha_eq, hb_eq]

private theorem colim_mul_congr (D : DirSystem) {a1 a2 b1 b2 : ColimElem D}
    (ha : ColimEqv D a1 a2) (hb : ColimEqv D b1 b2) :
    ColimEqv D (colimMul D a1 b1) (colimMul D a2 b2) := by
  cases ha with
  | intro ka hka =>
    cases hka with
    | intro ha1 hka' =>
      cases hka' with
      | intro ha2 heqa =>
        cases hb with
        | intro kb hkb =>
          cases hkb with
          | intro hb1 hkb' =>
            cases hkb' with
            | intro hb2 heqb =>
              let j1 := D.join a1.idx b1.idx
              let j2 := D.join a2.idx b2.idx
              let k1 := D.join ka kb
              let k2 := D.join j1 j2
              let k := D.join k1 k2
              have hj1k : D.le j1 k := D.le_trans (D.le_join_left j1 j2) (D.le_join_right k1 k2)
              have hj2k : D.le j2 k := D.le_trans (D.le_join_right j1 j2) (D.le_join_right k1 k2)
              have hkak : D.le ka k := D.le_trans (D.le_join_left ka kb) (D.le_join_left k1 k2)
              have hkbk : D.le kb k := D.le_trans (D.le_join_right ka kb) (D.le_join_left k1 k2)
              refine ⟨k, hj1k, hj2k, ?_⟩
              show (D.trans hj1k).toFun ((D.ring j1).mul _ _) =
                   (D.trans hj2k).toFun ((D.ring j2).mul _ _)
              rw [(D.trans hj1k).map_mul, (D.trans hj2k).map_mul,
                  D.trans_comp, D.trans_comp, D.trans_comp, D.trans_comp]
              have ha_eq : (D.trans (D.le_trans (D.le_join_left a1.idx b1.idx) hj1k)).toFun a1.val =
                  (D.trans (D.le_trans (D.le_join_left a2.idx b2.idx) hj2k)).toFun a2.val := by
                rw [← D.trans_comp ha1 hkak, heqa, D.trans_comp ha2 hkak]
              have hb_eq : (D.trans (D.le_trans (D.le_join_right a1.idx b1.idx) hj1k)).toFun b1.val =
                  (D.trans (D.le_trans (D.le_join_right a2.idx b2.idx) hj2k)).toFun b2.val := by
                rw [← D.trans_comp hb1 hkbk, heqb, D.trans_comp hb2 hkbk]
              rw [ha_eq, hb_eq]

private theorem colim_neg_congr (D : DirSystem) {a1 a2 : ColimElem D}
    (ha : ColimEqv D a1 a2) : ColimEqv D (colimNeg D a1) (colimNeg D a2) := by
  cases ha with
  | intro k hk =>
    cases hk with
    | intro ha1 hk' =>
      cases hk' with
      | intro ha2 heqa =>
        refine ⟨k, ha1, ha2, ?_⟩
        show (D.trans ha1).toFun ((D.ring a1.idx).neg a1.val) =
             (D.trans ha2).toFun ((D.ring a2.idx).neg a2.val)
        rw [hom_map_neg, hom_map_neg, heqa]

private theorem colim_in_zero (D : DirSystem) (k : D.Idx) :
    ColimEqv D (colimIn D k (D.ring k).zero) (colimZero D) := by
  let m := D.join k D.i0
  refine ⟨m, D.le_join_left k D.i0, D.le_join_right k D.i0, ?_⟩
  show (D.trans (D.le_join_left k D.i0)).toFun (D.ring k).zero =
       (D.trans (D.le_join_right k D.i0)).toFun (D.ring D.i0).zero
  rw [(D.trans (D.le_join_left k D.i0)).map_zero, (D.trans (D.le_join_right k D.i0)).map_zero]

private theorem colim_in_one (D : DirSystem) (k : D.Idx) :
    ColimEqv D (colimIn D k (D.ring k).one) (colimOne D) := by
  let m := D.join k D.i0
  refine ⟨m, D.le_join_left k D.i0, D.le_join_right k D.i0, ?_⟩
  show (D.trans (D.le_join_left k D.i0)).toFun (D.ring k).one =
       (D.trans (D.le_join_right k D.i0)).toFun (D.ring D.i0).one
  rw [(D.trans (D.le_join_left k D.i0)).map_one, (D.trans (D.le_join_right k D.i0)).map_one]

private theorem colim_in_add (D : DirSystem) (k : D.Idx) (x y : D.Carrier k) :
    ColimEqv D (colimIn D k ((D.ring k).add x y))
      (colimAdd D (colimIn D k x) (colimIn D k y)) := by
  let m := D.join k k
  refine ⟨m, D.le_join_left k k, D.le_refl m, ?_⟩
  show (D.trans (D.le_join_left k k)).toFun ((D.ring k).add x y) =
       (D.trans (D.le_refl m)).toFun ((D.ring m).add ((D.trans (D.le_join_left k k)).toFun x)
                                                     ((D.trans (D.le_join_right k k)).toFun y))
  rw [(D.trans (D.le_join_left k k)).map_add, D.trans_refl]

private theorem colim_in_mul (D : DirSystem) (k : D.Idx) (x y : D.Carrier k) :
    ColimEqv D (colimIn D k ((D.ring k).mul x y))
      (colimMul D (colimIn D k x) (colimIn D k y)) := by
  let m := D.join k k
  refine ⟨m, D.le_join_left k k, D.le_refl m, ?_⟩
  show (D.trans (D.le_join_left k k)).toFun ((D.ring k).mul x y) =
       (D.trans (D.le_refl m)).toFun ((D.ring m).mul ((D.trans (D.le_join_left k k)).toFun x)
                                                     ((D.trans (D.le_join_right k k)).toFun y))
  rw [(D.trans (D.le_join_left k k)).map_mul, D.trans_refl]

private theorem colim_in_ofNat (D : DirSystem) (k : D.Idx) :
    ∀ n : Nat, ColimEqv D (colimIn D k (ringOfNat (D.ring k) n)) (colimOfNat D n)
  | 0 => colim_in_zero D k
  | n + 1 =>
    colim_trans D (colim_in_add D k (ringOfNat (D.ring k) n) (D.ring k).one)
      (colim_add_congr D (colim_in_ofNat D k n) (colim_in_one D k))

private theorem colim_finSum_congr (D : DirSystem) :
    ∀ {n : Nat} {f g : Fin n → ColimElem D},
      (∀ i, ColimEqv D (f i) (g i)) → ColimEqv D (colimFinSum D f) (colimFinSum D g)
  | 0, _, _, _ => colim_refl D (colimZero D)
  | _ + 1, _, _, h =>
    colim_add_congr D (h ⟨0, Nat.zero_lt_succ _⟩) (colim_finSum_congr D (fun i => h i.succ))

private theorem colim_in_finSum (D : DirSystem) (k : D.Idx) :
    ∀ {n : Nat} (f : Fin n → D.Carrier k),
      ColimEqv D (colimIn D k (ringFinSum (D.ring k) f))
        (colimFinSum D (fun i => colimIn D k (f i)))
  | 0, _ => colim_in_zero D k
  | _ + 1, f =>
    colim_trans D (colim_in_add D k (f ⟨0, _⟩) (ringFinSum (D.ring k) (fun i => f i.succ)))
      (colim_add_congr D (colim_refl D _) (colim_in_finSum D k (fun i => f i.succ)))

private theorem colim_in_matMul (D : DirSystem) (k : D.Idx) {d1 d2 d3 : Nat}
    (M : Fin d3 → Fin d2 → D.Carrier k) (N : Fin d2 → Fin d1 → D.Carrier k)
    (r : Fin d3) (a : Fin d1) :
    ColimEqv D (colimIn D k (matMul (D.ring k) M N r a))
      (colimMatMul D (fun u v => colimIn D k (M u v)) (fun u v => colimIn D k (N u v)) r a) := by
  unfold matMul colimMatMul
  refine colim_trans D (colim_in_finSum D k _) ?_
  apply colim_finSum_congr D
  intro x
  exact colim_in_mul D k (M r x) (N x a)

private theorem colim_in_matId (D : DirSystem) (k : D.Idx) (d : Nat) (r a : Fin d) :
    ColimEqv D (colimIn D k (matId (D.ring k) d r a))
      (if r = a then colimOne D else colimZero D) := by
  unfold matId
  cases Decidable.em (r = a) with
  | inl h =>
    rw [if_pos h, if_pos h]
    exact colim_in_one D k
  | inr h =>
    rw [if_neg h, if_neg h]
    exact colim_in_zero D k

/-! ### Section 3: Finite Lifting & Spreading-Out Combinators (Part 1) -/

private theorem lift_fin (D : DirSystem) :
    ∀ (n : Nat) (f : Fin n → ColimElem D),
      ∃ (k : D.Idx) (g : Fin n → D.Carrier k),
        ∀ r : Fin n, ColimEqv D (colimIn D k (g r)) (f r)
  | 0, _ => ⟨D.i0, fun r => False.elim (Nat.not_lt_zero r.1 r.2),
      fun r => False.elim (Nat.not_lt_zero r.1 r.2)⟩
  | n + 1, f => by
    cases lift_fin D n (fun i => f i.succ) with
    | intro k1 hk1 =>
      cases hk1 with
      | intro g1 hg1 =>
        let a0 := f ⟨0, Nat.zero_lt_succ n⟩
        let k := D.join a0.idx k1
        have h0k : D.le a0.idx k := D.le_join_left a0.idx k1
        have h1k : D.le k1 k := D.le_join_right a0.idx k1
        let g : Fin (n + 1) → D.Carrier k := fun r =>
          match r with
          | ⟨0, _⟩ => (D.trans h0k).toFun a0.val
          | ⟨m + 1, hm⟩ => (D.trans h1k).toFun (g1 ⟨m, Nat.lt_of_succ_lt_succ hm⟩)
        refine ⟨k, g, ?_⟩
        intro r
        cases r with
        | mk val isLt =>
          cases val with
          | zero => exact colim_trans_eqv D h0k a0.val
          | succ m =>
            exact colim_eqv_of_trans_eq D h1k (hg1 ⟨m, Nat.lt_of_succ_lt_succ isLt⟩)

private theorem spread_fin (D : DirSystem) :
    ∀ (n : Nat) (i : D.Idx) (f g : Fin n → D.Carrier i),
      (∀ r : Fin n, ColimEqv D (colimIn D i (f r)) (colimIn D i (g r))) →
      ∃ (k : D.Idx) (hik : D.le i k),
        ∀ r : Fin n, (D.trans hik).toFun (f r) = (D.trans hik).toFun (g r)
  | 0, i, _, _, _ => ⟨i, D.le_refl i, fun r => False.elim (Nat.not_lt_zero r.1 r.2)⟩
  | n + 1, i, f, g, heq => by
    cases heq ⟨0, Nat.zero_lt_succ n⟩ with
    | intro k0 hk0 =>
      cases hk0 with
      | intro hi0 hk0' =>
        cases hk0' with
        | intro hi0' heq0 =>
          cases spread_fin D n i (fun r => f r.succ) (fun r => g r.succ)
              (fun r => heq r.succ) with
          | intro k1 hk1 =>
            cases hk1 with
            | intro hi1 heq1 =>
              let k := D.join k0 k1
              have h0k : D.le k0 k := D.le_join_left k0 k1
              have h1k : D.le k1 k := D.le_join_right k0 k1
              have hik : D.le i k := D.le_trans hi0 h0k
              refine ⟨k, hik, ?_⟩
              intro r
              cases r with
              | mk val isLt =>
                cases val with
                | zero =>
                  have hi0_t : D.le i k0 := hi0
                  have hi0'_t : D.le i k0 := hi0'
                  have heq0_t : (D.trans hi0_t).toFun (f ⟨0, Nat.zero_lt_succ n⟩) =
                      (D.trans hi0'_t).toFun (g ⟨0, Nat.zero_lt_succ n⟩) := heq0
                  have h0' : (D.trans (D.le_trans hi0_t h0k)).toFun (f ⟨0, Nat.zero_lt_succ n⟩) =
                      (D.trans (D.le_trans hi0'_t h0k)).toFun (g ⟨0, Nat.zero_lt_succ n⟩) := by
                    rw [← D.trans_comp hi0_t h0k, heq0_t, D.trans_comp hi0'_t h0k]
                  exact h0'
                | succ m =>
                  have h1' : (D.trans (D.le_trans hi1 h1k)).toFun (f (Fin.succ ⟨m, Nat.lt_of_succ_lt_succ isLt⟩)) =
                      (D.trans (D.le_trans hi1 h1k)).toFun (g (Fin.succ ⟨m, Nat.lt_of_succ_lt_succ isLt⟩)) := by
                    rw [← D.trans_comp hi1 h1k, heq1 ⟨m, Nat.lt_of_succ_lt_succ isLt⟩,
                        D.trans_comp hi1 h1k]
                  exact h1'

private theorem lift_fin2 (D : DirSystem) (m n : Nat) (f : Fin m → Fin n → ColimElem D) :
    ∃ (k : D.Idx) (g : Fin m → Fin n → D.Carrier k),
      ∀ i j, ColimEqv D (colimIn D k (g i j)) (f i j) := by
  induction m with
  | zero =>
    exact ⟨D.i0, fun i => False.elim (Nat.not_lt_zero i.1 i.2),
      fun i => False.elim (Nat.not_lt_zero i.1 i.2)⟩
  | succ m' ih =>
    cases lift_fin D n (f ⟨0, Nat.zero_lt_succ m'⟩) with
    | intro k0 hk0 =>
      cases hk0 with
      | intro g0 hg0 =>
        cases ih (fun i => f i.succ) with
        | intro k1 hk1 =>
          cases hk1 with
          | intro g1 hg1 =>
            let k := D.join k0 k1
            have h0k : D.le k0 k := D.le_join_left k0 k1
            have h1k : D.le k1 k := D.le_join_right k0 k1
            let g : Fin (m' + 1) → Fin n → D.Carrier k := fun r j =>
              match r with
              | ⟨0, _⟩ => (D.trans h0k).toFun (g0 j)
              | ⟨a + 1, ha⟩ => (D.trans h1k).toFun (g1 ⟨a, Nat.lt_of_succ_lt_succ ha⟩ j)
            refine ⟨k, g, ?_⟩
            intro r j
            cases r with
            | mk val isLt =>
              cases val with
              | zero => exact colim_eqv_of_trans_eq D h0k (hg0 j)
              | succ a => exact colim_eqv_of_trans_eq D h1k (hg1 ⟨a, Nat.lt_of_succ_lt_succ isLt⟩ j)

private theorem lift_fin3 (D : DirSystem) (l m n : Nat) (f : Fin l → Fin m → Fin n → ColimElem D) :
    ∃ (k : D.Idx) (g : Fin l → Fin m → Fin n → D.Carrier k),
      ∀ a b c, ColimEqv D (colimIn D k (g a b c)) (f a b c) := by
  induction l with
  | zero =>
    exact ⟨D.i0, fun a => False.elim (Nat.not_lt_zero a.1 a.2),
      fun a => False.elim (Nat.not_lt_zero a.1 a.2)⟩
  | succ l' ih =>
    cases lift_fin2 D m n (f ⟨0, Nat.zero_lt_succ l'⟩) with
    | intro k0 hk0 =>
      cases hk0 with
      | intro g0 hg0 =>
        cases ih (fun a => f a.succ) with
        | intro k1 hk1 =>
          cases hk1 with
          | intro g1 hg1 =>
            let k := D.join k0 k1
            have h0k : D.le k0 k := D.le_join_left k0 k1
            have h1k : D.le k1 k := D.le_join_right k0 k1
            let g : Fin (l' + 1) → Fin m → Fin n → D.Carrier k := fun r b c =>
              match r with
              | ⟨0, _⟩ => (D.trans h0k).toFun (g0 b c)
              | ⟨a + 1, ha⟩ => (D.trans h1k).toFun (g1 ⟨a, Nat.lt_of_succ_lt_succ ha⟩ b c)
            refine ⟨k, g, ?_⟩
            intro r b c
            cases r with
            | mk val isLt =>
              cases val with
              | zero => exact colim_eqv_of_trans_eq D h0k (hg0 b c)
              | succ a =>
                exact colim_eqv_of_trans_eq D h1k (hg1 ⟨a, Nat.lt_of_succ_lt_succ isLt⟩ b c)

private theorem spread_fin2 (D : DirSystem) (m n : Nat) (i : D.Idx)
    (f g : Fin m → Fin n → D.Carrier i)
    (h : ∀ a b, ColimEqv D (colimIn D i (f a b)) (colimIn D i (g a b))) :
    ∃ (k : D.Idx) (hik : D.le i k),
      ∀ a b, (D.trans hik).toFun (f a b) = (D.trans hik).toFun (g a b) := by
  induction m with
  | zero =>
    exact ⟨i, D.le_refl i, fun a => False.elim (Nat.not_lt_zero a.1 a.2)⟩
  | succ m' ih =>
    cases spread_fin D n i (f ⟨0, Nat.zero_lt_succ m'⟩) (g ⟨0, Nat.zero_lt_succ m'⟩)
        (h ⟨0, Nat.zero_lt_succ m'⟩) with
    | intro k0 hk0 =>
      cases hk0 with
      | intro hi0 heq0 =>
        cases ih (fun a => f a.succ) (fun a => g a.succ) (fun a => h a.succ) with
        | intro k1 hk1 =>
          cases hk1 with
          | intro hi1 heq1 =>
            let k := D.join k0 k1
            have h0k : D.le k0 k := D.le_join_left k0 k1
            have h1k : D.le k1 k := D.le_join_right k0 k1
            have hik : D.le i k := D.le_trans hi0 h0k
            refine ⟨k, hik, ?_⟩
            intro r b
            cases r with
            | mk val isLt =>
              cases val with
              | zero =>
                rw [← D.trans_comp hi0 h0k, heq0 b, D.trans_comp hi0 h0k]
              | succ a =>
                have h1' : (D.trans (D.le_trans hi1 h1k)).toFun (f (Fin.succ ⟨a, Nat.lt_of_succ_lt_succ isLt⟩) b) =
                    (D.trans (D.le_trans hi1 h1k)).toFun (g (Fin.succ ⟨a, Nat.lt_of_succ_lt_succ isLt⟩) b) := by
                  rw [← D.trans_comp hi1 h1k, heq1 ⟨a, Nat.lt_of_succ_lt_succ isLt⟩ b,
                      D.trans_comp hi1 h1k]
                exact h1'

private theorem spread_fin3 (D : DirSystem) (l m n : Nat) (i : D.Idx)
    (f g : Fin l → Fin m → Fin n → D.Carrier i)
    (h : ∀ a b c, ColimEqv D (colimIn D i (f a b c)) (colimIn D i (g a b c))) :
    ∃ (k : D.Idx) (hik : D.le i k),
      ∀ a b c, (D.trans hik).toFun (f a b c) = (D.trans hik).toFun (g a b c) := by
  induction l with
  | zero =>
    exact ⟨i, D.le_refl i, fun a => False.elim (Nat.not_lt_zero a.1 a.2)⟩
  | succ l' ih =>
    cases spread_fin2 D m n i (f ⟨0, Nat.zero_lt_succ l'⟩) (g ⟨0, Nat.zero_lt_succ l'⟩)
        (h ⟨0, Nat.zero_lt_succ l'⟩) with
    | intro k0 hk0 =>
      cases hk0 with
      | intro hi0 heq0 =>
        cases ih (fun a => f a.succ) (fun a => g a.succ) (fun a => h a.succ) with
        | intro k1 hk1 =>
          cases hk1 with
          | intro hi1 heq1 =>
            let k := D.join k0 k1
            have h0k : D.le k0 k := D.le_join_left k0 k1
            have h1k : D.le k1 k := D.le_join_right k0 k1
            have hik : D.le i k := D.le_trans hi0 h0k
            refine ⟨k, hik, ?_⟩
            intro r b c
            cases r with
            | mk val isLt =>
              cases val with
              | zero =>
                rw [← D.trans_comp hi0 h0k, heq0 b c, D.trans_comp hi0 h0k]
              | succ a =>
                have h1' : (D.trans (D.le_trans hi1 h1k)).toFun (f (Fin.succ ⟨a, Nat.lt_of_succ_lt_succ isLt⟩) b c) =
                    (D.trans (D.le_trans hi1 h1k)).toFun (g (Fin.succ ⟨a, Nat.lt_of_succ_lt_succ isLt⟩) b c) := by
                  rw [← D.trans_comp hi1 h1k, heq1 ⟨a, Nat.lt_of_succ_lt_succ isLt⟩ b c,
                      D.trans_comp hi1 h1k]
                exact h1'

private theorem spread_fin4 (D : DirSystem) (p l m n : Nat) (i : D.Idx)
    (f g : Fin p → Fin l → Fin m → Fin n → D.Carrier i)
    (h : ∀ x a b c, ColimEqv D (colimIn D i (f x a b c)) (colimIn D i (g x a b c))) :
    ∃ (k : D.Idx) (hik : D.le i k),
      ∀ x a b c, (D.trans hik).toFun (f x a b c) = (D.trans hik).toFun (g x a b c) := by
  induction p with
  | zero =>
    exact ⟨i, D.le_refl i, fun x => False.elim (Nat.not_lt_zero x.1 x.2)⟩
  | succ p' ih =>
    cases spread_fin3 D l m n i (f ⟨0, Nat.zero_lt_succ p'⟩) (g ⟨0, Nat.zero_lt_succ p'⟩)
        (h ⟨0, Nat.zero_lt_succ p'⟩) with
    | intro k0 hk0 =>
      cases hk0 with
      | intro hi0 heq0 =>
        cases ih (fun x => f x.succ) (fun x => g x.succ) (fun x => h x.succ) with
        | intro k1 hk1 =>
          cases hk1 with
          | intro hi1 heq1 =>
            let k := D.join k0 k1
            have h0k : D.le k0 k := D.le_join_left k0 k1
            have h1k : D.le k1 k := D.le_join_right k0 k1
            have hik : D.le i k := D.le_trans hi0 h0k
            refine ⟨k, hik, ?_⟩
            intro r a b c
            cases r with
            | mk val isLt =>
              cases val with
              | zero =>
                rw [← D.trans_comp hi0 h0k, heq0 a b c, D.trans_comp hi0 h0k]
              | succ x =>
                have h1' : (D.trans (D.le_trans hi1 h1k)).toFun (f (Fin.succ ⟨x, Nat.lt_of_succ_lt_succ isLt⟩) a b c) =
                    (D.trans (D.le_trans hi1 h1k)).toFun (g (Fin.succ ⟨x, Nat.lt_of_succ_lt_succ isLt⟩) a b c) := by
                  rw [← D.trans_comp hi1 h1k, heq1 ⟨x, Nat.lt_of_succ_lt_succ isLt⟩ a b c,
                      D.trans_comp hi1 h1k]
                exact h1'

private theorem prove_part1 : Part1ColimitRingAndUnits := by
  intro D
  refine ⟨colim_refl D, fun _ _ h => colim_symm D h, fun _ _ _ h1 h2 => colim_trans D h1 h2,
    fun _ _ _ _ ha hb => ⟨colim_add_congr D ha hb, colim_mul_congr D ha hb, colim_neg_congr D ha⟩,
    lift_fin D, spread_fin D, ?_⟩
  intro u hu
  cases hu with
  | intro v hv =>
    cases hv with
    | intro k hk =>
      cases hk with
      | intro huvk hk' =>
        cases hk' with
        | intro h0k heq =>
          let j := D.join u.idx v.idx
          have huj : D.le u.idx j := D.le_join_left u.idx v.idx
          have hvj : D.le v.idx j := D.le_join_right u.idx v.idx
          have huvk' : D.le j k := huvk
          have h0k' : D.le D.i0 k := h0k
          have huk : D.le u.idx k := D.le_trans huj huvk'
          have hvk : D.le v.idx k := D.le_trans hvj huvk'
          refine ⟨k, huk, (D.trans hvk).toFun v.val, ?_⟩
          have hmul : (D.trans huvk').toFun ((D.ring j).mul ((D.trans huj).toFun u.val)
              ((D.trans hvj).toFun v.val)) = (D.trans h0k').toFun (D.ring D.i0).one := heq
          rw [(D.trans huvk').map_mul, D.trans_comp huj huvk', D.trans_comp hvj huvk',
              (D.trans h0k').map_one] at hmul
          exact hmul

/-! ### Section 4: Base Change & Spreading Out of Algebras and Isomorphisms (Part 2) -/

private def baseChangeFreeAlg (D : DirSystem) {i k : D.Idx} (hik : D.le i k) {d : Nat}
    (X : FiniteFreeAlg (D.ring i) d) : FiniteFreeAlg (D.ring k) d where
  mult := fun a b c => (D.trans hik).toFun (X.mult a b c)
  unit := fun c => (D.trans hik).toFun (X.unit c)
  comm := fun a b c => congrArg (D.trans hik).toFun (X.comm a b c)
  assoc := fun a b c e => by
    have h := congrArg (D.trans hik).toFun (X.assoc a b c e)
    rw [hom_map_finSum (D.trans hik), hom_map_finSum (D.trans hik)] at h
    have h1 : (fun x => (D.trans hik).toFun ((D.ring i).mul (X.mult a b x) (X.mult x c e))) =
        (fun x => (D.ring k).mul ((D.trans hik).toFun (X.mult a b x))
                                 ((D.trans hik).toFun (X.mult x c e))) := by
      funext x; exact (D.trans hik).map_mul _ _
    have h2 : (fun x => (D.trans hik).toFun ((D.ring i).mul (X.mult a x e) (X.mult b c x))) =
        (fun x => (D.ring k).mul ((D.trans hik).toFun (X.mult a x e))
                                 ((D.trans hik).toFun (X.mult b c x))) := by
      funext x; exact (D.trans hik).map_mul _ _
    rw [h1, h2] at h
    exact h
  unit_left := fun a e => by
    have h := congrArg (D.trans hik).toFun (X.unit_left a e)
    rw [hom_map_finSum (D.trans hik)] at h
    have h1 : (fun x => (D.trans hik).toFun ((D.ring i).mul (X.unit x) (X.mult x a e))) =
        (fun x => (D.ring k).mul ((D.trans hik).toFun (X.unit x))
                                 ((D.trans hik).toFun (X.mult x a e))) := by
      funext x; exact (D.trans hik).map_mul _ _
    rw [h1] at h
    cases Decidable.em (a = e) with
    | inl hae =>
      rw [if_pos hae, (D.trans hik).map_one] at h
      rw [if_pos hae]
      exact h
    | inr hae =>
      rw [if_neg hae, (D.trans hik).map_zero] at h
      rw [if_neg hae]
      exact h

private theorem baseChange_isAlgHom (D : DirSystem) {i k : D.Idx} (hik : D.le i k)
    {d1 d2 : Nat} {X : FiniteFreeAlg (D.ring i) d1} {Y : FiniteFreeAlg (D.ring i) d2}
    {M : Fin d2 → Fin d1 → D.Carrier i} (hM : IsAlgHomMat X Y M) :
    IsAlgHomMat (baseChangeFreeAlg D hik X) (baseChangeFreeAlg D hik Y)
      (fun r a => (D.trans hik).toFun (M r a)) := by
  constructor
  · intro r
    have h := congrArg (D.trans hik).toFun (hM.1 r)
    rw [hom_map_finSum (D.trans hik)] at h
    have h1 : (fun a => (D.trans hik).toFun ((D.ring i).mul (M r a) (X.unit a))) =
        (fun a => (D.ring k).mul ((D.trans hik).toFun (M r a))
                                 ((D.trans hik).toFun (X.unit a))) := by
      funext a; exact (D.trans hik).map_mul _ _
    rw [h1] at h
    exact h
  · intro a b r
    have h := congrArg (D.trans hik).toFun (hM.2 a b r)
    rw [hom_map_finSum (D.trans hik), hom_map_finSum (D.trans hik)] at h
    have h1 : (fun c => (D.trans hik).toFun ((D.ring i).mul (M r c) (X.mult a b c))) =
        (fun c => (D.ring k).mul ((D.trans hik).toFun (M r c))
                                 ((D.trans hik).toFun (X.mult a b c))) := by
      funext c; exact (D.trans hik).map_mul _ _
    have h2 : (fun u => (D.trans hik).toFun (ringFinSum (D.ring i) (fun v =>
          (D.ring i).mul (Y.mult u v r) ((D.ring i).mul (M u a) (M v b))))) =
        (fun u => ringFinSum (D.ring k) (fun v =>
          (D.ring k).mul ((D.trans hik).toFun (Y.mult u v r))
            ((D.ring k).mul ((D.trans hik).toFun (M u a)) ((D.trans hik).toFun (M v b))))) := by
      funext u
      rw [hom_map_finSum (D.trans hik)]
      congr; funext v
      rw [(D.trans hik).map_mul, (D.trans hik).map_mul]
    rw [h1, h2] at h
    exact h

private theorem descend_freeAlg (D : DirSystem) (d : Nat) (X : ColimFreeAlg D d) :
    ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d),
      (∀ a b c, ColimEqv D (colimIn D k (Xk.mult a b c)) (X.mult a b c)) ∧
      (∀ c, ColimEqv D (colimIn D k (Xk.unit c)) (X.unit c)) := by
  cases lift_fin3 D d d d X.mult with
  | intro km hkm =>
    cases hkm with
    | intro m0 hm0 =>
      cases lift_fin D d X.unit with
      | intro ku hku =>
        cases hku with
        | intro u0 hu0 =>
          let k0 := D.join km ku
          have hmk0 : D.le km k0 := D.le_join_left km ku
          have huk0 : D.le ku k0 := D.le_join_right km ku
          let m1 : Fin d → Fin d → Fin d → D.Carrier k0 := fun a b c => (D.trans hmk0).toFun (m0 a b c)
          let u1 : Fin d → D.Carrier k0 := fun c => (D.trans huk0).toFun (u0 c)
          have hm1 : ∀ a b c, ColimEqv D (colimIn D k0 (m1 a b c)) (X.mult a b c) :=
            fun a b c => colim_eqv_of_trans_eq D hmk0 (hm0 a b c)
          have hu1 : ∀ c, ColimEqv D (colimIn D k0 (u1 c)) (X.unit c) :=
            fun c => colim_eqv_of_trans_eq D huk0 (hu0 c)
          -- Step 1: spread comm
          have hcomm_colim : ∀ a b c, ColimEqv D (colimIn D k0 (m1 a b c)) (colimIn D k0 (m1 b a c)) :=
            fun a b c => colim_trans D (hm1 a b c) (colim_trans D (X.comm a b c) (colim_symm D (hm1 b a c)))
          cases spread_fin3 D d d d k0 m1 (fun a b c => m1 b a c) hcomm_colim with
          | intro k1 hk1 =>
            cases hk1 with
            | intro h01 hcomm1 =>
              let m2 : Fin d → Fin d → Fin d → D.Carrier k1 := fun a b c => (D.trans h01).toFun (m1 a b c)
              let u2 : Fin d → D.Carrier k1 := fun c => (D.trans h01).toFun (u1 c)
              have hm2 : ∀ a b c, ColimEqv D (colimIn D k1 (m2 a b c)) (X.mult a b c) :=
                fun a b c => colim_eqv_of_trans_eq D h01 (hm1 a b c)
              have hu2 : ∀ c, ColimEqv D (colimIn D k1 (u2 c)) (X.unit c) :=
                fun c => colim_eqv_of_trans_eq D h01 (hu1 c)
              -- Step 2: spread assoc
              let lhsAssoc : Fin d → Fin d → Fin d → Fin d → D.Carrier k1 :=
                fun a b c e => ringFinSum (D.ring k1) (fun x => (D.ring k1).mul (m2 a b x) (m2 x c e))
              let rhsAssoc : Fin d → Fin d → Fin d → Fin d → D.Carrier k1 :=
                fun a b c e => ringFinSum (D.ring k1) (fun x => (D.ring k1).mul (m2 a x e) (m2 b c x))
              have hassoc_colim : ∀ a b c e,
                  ColimEqv D (colimIn D k1 (lhsAssoc a b c e)) (colimIn D k1 (rhsAssoc a b c e)) := by
                intro a b c e
                have hL : ColimEqv D (colimIn D k1 (lhsAssoc a b c e))
                    (colimFinSum D (fun x => colimMul D (X.mult a b x) (X.mult x c e))) :=
                  colim_trans D (colim_in_finSum D k1 _)
                    (colim_finSum_congr D (fun x =>
                      colim_trans D (colim_in_mul D k1 _ _) (colim_mul_congr D (hm2 a b x) (hm2 x c e))))
                have hR : ColimEqv D (colimIn D k1 (rhsAssoc a b c e))
                    (colimFinSum D (fun x => colimMul D (X.mult a x e) (X.mult b c x))) :=
                  colim_trans D (colim_in_finSum D k1 _)
                    (colim_finSum_congr D (fun x =>
                      colim_trans D (colim_in_mul D k1 _ _) (colim_mul_congr D (hm2 a x e) (hm2 b c x))))
                exact colim_trans D hL (colim_trans D (X.assoc a b c e) (colim_symm D hR))
              cases spread_fin4 D d d d d k1 lhsAssoc rhsAssoc hassoc_colim with
              | intro k2 hk2 =>
                cases hk2 with
                | intro h12 hassoc2 =>
                  let m3 : Fin d → Fin d → Fin d → D.Carrier k2 := fun a b c => (D.trans h12).toFun (m2 a b c)
                  let u3 : Fin d → D.Carrier k2 := fun c => (D.trans h12).toFun (u2 c)
                  have hm3 : ∀ a b c, ColimEqv D (colimIn D k2 (m3 a b c)) (X.mult a b c) :=
                    fun a b c => colim_eqv_of_trans_eq D h12 (hm2 a b c)
                  have hu3 : ∀ c, ColimEqv D (colimIn D k2 (u3 c)) (X.unit c) :=
                    fun c => colim_eqv_of_trans_eq D h12 (hu2 c)
                  -- Step 3: spread unit_left
                  let lhsUnit : Fin d → Fin d → D.Carrier k2 :=
                    fun a e => ringFinSum (D.ring k2) (fun x => (D.ring k2).mul (u3 x) (m3 x a e))
                  let rhsUnit : Fin d → Fin d → D.Carrier k2 :=
                    fun a e => matId (D.ring k2) d a e
                  have hunit_colim : ∀ a e,
                      ColimEqv D (colimIn D k2 (lhsUnit a e)) (colimIn D k2 (rhsUnit a e)) := by
                    intro a e
                    have hL : ColimEqv D (colimIn D k2 (lhsUnit a e))
                        (colimFinSum D (fun x => colimMul D (X.unit x) (X.mult x a e))) :=
                      colim_trans D (colim_in_finSum D k2 _)
                        (colim_finSum_congr D (fun x =>
                          colim_trans D (colim_in_mul D k2 _ _) (colim_mul_congr D (hu3 x) (hm3 x a e))))
                    exact colim_trans D hL (colim_trans D (X.unit_left a e)
                      (colim_symm D (colim_in_matId D k2 d a e)))
                  cases spread_fin2 D d d k2 lhsUnit rhsUnit hunit_colim with
                  | intro k3 hk3 =>
                    cases hk3 with
                    | intro h23 hunit3 =>
                      let m4 : Fin d → Fin d → Fin d → D.Carrier k3 :=
                        fun a b c => (D.trans h23).toFun (m3 a b c)
                      let u4 : Fin d → D.Carrier k3 := fun c => (D.trans h23).toFun (u3 c)
                      let Xk : FiniteFreeAlg (D.ring k3) d := {
                        mult := m4
                        unit := u4
                        comm := fun a b c => by
                          show (D.trans h23).toFun ((D.trans h12).toFun ((D.trans h01).toFun (m1 a b c))) =
                               (D.trans h23).toFun ((D.trans h12).toFun ((D.trans h01).toFun (m1 b a c)))
                          rw [hcomm1 a b c]
                        assoc := fun a b c e => by
                          have h := congrArg (D.trans h23).toFun (hassoc2 a b c e)
                          rw [D.trans_comp h12 h23, D.trans_comp h12 h23,
                              hom_map_finSum (D.trans (D.le_trans h12 h23)),
                              hom_map_finSum (D.trans (D.le_trans h12 h23))] at h
                          have hl : (fun x => (D.trans (D.le_trans h12 h23)).toFun
                                ((D.ring k1).mul (m2 a b x) (m2 x c e))) =
                              (fun x => (D.ring k3).mul (m4 a b x) (m4 x c e)) := by
                            funext x
                            rw [(D.trans (D.le_trans h12 h23)).map_mul,
                                ← D.trans_comp h12 h23, ← D.trans_comp h12 h23]
                          have hr : (fun x => (D.trans (D.le_trans h12 h23)).toFun
                                ((D.ring k1).mul (m2 a x e) (m2 b c x))) =
                              (fun x => (D.ring k3).mul (m4 a x e) (m4 b c x)) := by
                            funext x
                            rw [(D.trans (D.le_trans h12 h23)).map_mul,
                                ← D.trans_comp h12 h23, ← D.trans_comp h12 h23]
                          rw [hl, hr] at h
                          exact h
                        unit_left := fun a e => by
                          have h := hunit3 a e
                          rw [hom_map_finSum (D.trans h23), hom_map_matId (D.trans h23)] at h
                          have hl : (fun x => (D.trans h23).toFun ((D.ring k2).mul (u3 x) (m3 x a e))) =
                              (fun x => (D.ring k3).mul (u4 x) (m4 x a e)) := by
                            funext x
                            exact (D.trans h23).map_mul _ _
                          rw [hl] at h
                          exact h
                      }
                      exact ⟨k3, Xk,
                        fun a b c => colim_eqv_of_trans_eq D h23 (hm3 a b c),
                        fun c => colim_eqv_of_trans_eq D h23 (hu3 c)⟩

private theorem spread_algHom_at (D : DirSystem) {d1 d2 : Nat} {i : D.Idx}
    (Xi : FiniteFreeAlg (D.ring i) d1) (Yi : FiniteFreeAlg (D.ring i) d2)
    (Mi : Fin d2 → Fin d1 → D.Carrier i)
    (X : ColimFreeAlg D d1) (Y : ColimFreeAlg D d2) (M : Fin d2 → Fin d1 → ColimElem D)
    (hXm : ∀ a b c, ColimEqv D (colimIn D i (Xi.mult a b c)) (X.mult a b c))
    (hXu : ∀ c, ColimEqv D (colimIn D i (Xi.unit c)) (X.unit c))
    (hYm : ∀ a b c, ColimEqv D (colimIn D i (Yi.mult a b c)) (Y.mult a b c))
    (hYu : ∀ c, ColimEqv D (colimIn D i (Yi.unit c)) (Y.unit c))
    (hM : ∀ r a, ColimEqv D (colimIn D i (Mi r a)) (M r a))
    (hHom : IsColimAlgHomMat X Y M) :
    ∃ (k : D.Idx) (hik : D.le i k),
      IsAlgHomMat (baseChangeFreeAlg D hik Xi) (baseChangeFreeAlg D hik Yi)
        (fun r a => (D.trans hik).toFun (Mi r a)) := by
  let lhsU : Fin d2 → D.Carrier i := fun r => ringFinSum (D.ring i) (fun a => (D.ring i).mul (Mi r a) (Xi.unit a))
  have hU_colim : ∀ r, ColimEqv D (colimIn D i (lhsU r)) (colimIn D i (Yi.unit r)) := by
    intro r
    have hL : ColimEqv D (colimIn D i (lhsU r))
        (colimFinSum D (fun a => colimMul D (M r a) (X.unit a))) :=
      colim_trans D (colim_in_finSum D i _)
        (colim_finSum_congr D (fun a =>
          colim_trans D (colim_in_mul D i _ _) (colim_mul_congr D (hM r a) (hXu a))))
    exact colim_trans D hL (colim_trans D (hHom.1 r) (colim_symm D (hYu r)))
  cases spread_fin D d2 i lhsU Yi.unit hU_colim with
  | intro k1 hk1 =>
    cases hk1 with
    | intro hi1 hU1 =>
      let lhsM : Fin d1 → Fin d1 → Fin d2 → D.Carrier i :=
        fun a b r => ringFinSum (D.ring i) (fun c => (D.ring i).mul (Mi r c) (Xi.mult a b c))
      let rhsM : Fin d1 → Fin d1 → Fin d2 → D.Carrier i :=
        fun a b r => ringFinSum (D.ring i) (fun u => ringFinSum (D.ring i) (fun v =>
          (D.ring i).mul (Yi.mult u v r) ((D.ring i).mul (Mi u a) (Mi v b))))
      have hM_colim : ∀ a b r, ColimEqv D (colimIn D i (lhsM a b r)) (colimIn D i (rhsM a b r)) := by
        intro a b r
        have hL : ColimEqv D (colimIn D i (lhsM a b r))
            (colimFinSum D (fun c => colimMul D (M r c) (X.mult a b c))) :=
          colim_trans D (colim_in_finSum D i _)
            (colim_finSum_congr D (fun c =>
              colim_trans D (colim_in_mul D i _ _) (colim_mul_congr D (hM r c) (hXm a b c))))
        have hR : ColimEqv D (colimIn D i (rhsM a b r))
            (colimFinSum D (fun u => colimFinSum D (fun v =>
              colimMul D (Y.mult u v r) (colimMul D (M u a) (M v b))))) :=
          colim_trans D (colim_in_finSum D i _)
            (colim_finSum_congr D (fun u =>
              colim_trans D (colim_in_finSum D i _)
                (colim_finSum_congr D (fun v =>
                  colim_trans D (colim_in_mul D i _ _)
                    (colim_mul_congr D (hYm u v r)
                      (colim_trans D (colim_in_mul D i _ _) (colim_mul_congr D (hM u a) (hM v b))))))))
        exact colim_trans D hL (colim_trans D (hHom.2 a b r) (colim_symm D hR))
      cases spread_fin3 D d1 d1 d2 i lhsM rhsM hM_colim with
      | intro k2 hk2 =>
        cases hk2 with
        | intro hi2 hM2 =>
          let k := D.join k1 k2
          have h1k : D.le k1 k := D.le_join_left k1 k2
          have h2k : D.le k2 k := D.le_join_right k1 k2
          have hik : D.le i k := D.le_trans hi1 h1k
          refine ⟨k, hik, ?_, ?_⟩
          · intro r
            have h := congrArg (D.trans h1k).toFun (hU1 r)
            rw [D.trans_comp hi1 h1k, D.trans_comp hi1 h1k,
                hom_map_finSum (D.trans hik)] at h
            have hl : (fun a => (D.trans hik).toFun ((D.ring i).mul (Mi r a) (Xi.unit a))) =
                (fun a => (D.ring k).mul ((D.trans hik).toFun (Mi r a))
                                         ((D.trans hik).toFun (Xi.unit a))) := by
              funext a; exact (D.trans hik).map_mul _ _
            rw [hl] at h
            exact h
          · intro a b r
            have h := congrArg (D.trans h2k).toFun (hM2 a b r)
            rw [D.trans_comp hi2 h2k, D.trans_comp hi2 h2k] at h
            have h' : (D.trans hik).toFun (lhsM a b r) = (D.trans hik).toFun (rhsM a b r) := h
            rw [hom_map_finSum (D.trans hik), hom_map_finSum (D.trans hik)] at h'
            have hl : (fun c => (D.trans hik).toFun ((D.ring i).mul (Mi r c) (Xi.mult a b c))) =
                (fun c => (D.ring k).mul ((D.trans hik).toFun (Mi r c))
                                         ((D.trans hik).toFun (Xi.mult a b c))) := by
              funext c; exact (D.trans hik).map_mul _ _
            have hr : (fun u => (D.trans hik).toFun (ringFinSum (D.ring i) (fun v =>
                  (D.ring i).mul (Yi.mult u v r) ((D.ring i).mul (Mi u a) (Mi v b))))) =
                (fun u => ringFinSum (D.ring k) (fun v =>
                  (D.ring k).mul ((D.trans hik).toFun (Yi.mult u v r))
                    ((D.ring k).mul ((D.trans hik).toFun (Mi u a)) ((D.trans hik).toFun (Mi v b))))) := by
              funext u
              rw [hom_map_finSum (D.trans hik)]
              congr; funext v
              rw [(D.trans hik).map_mul, (D.trans hik).map_mul]
            rw [hl, hr] at h'
            exact h'

private theorem spread_algIso_at (D : DirSystem) {d1 d2 : Nat} {i : D.Idx}
    (Xi : FiniteFreeAlg (D.ring i) d1) (Yi : FiniteFreeAlg (D.ring i) d2)
    (Mi : Fin d2 → Fin d1 → D.Carrier i) (Ni : Fin d1 → Fin d2 → D.Carrier i)
    (X : ColimFreeAlg D d1) (Y : ColimFreeAlg D d2)
    (M : Fin d2 → Fin d1 → ColimElem D) (N : Fin d1 → Fin d2 → ColimElem D)
    (hXm : ∀ a b c, ColimEqv D (colimIn D i (Xi.mult a b c)) (X.mult a b c))
    (hXu : ∀ c, ColimEqv D (colimIn D i (Xi.unit c)) (X.unit c))
    (hYm : ∀ a b c, ColimEqv D (colimIn D i (Yi.mult a b c)) (Y.mult a b c))
    (hYu : ∀ c, ColimEqv D (colimIn D i (Yi.unit c)) (Y.unit c))
    (hM : ∀ r a, ColimEqv D (colimIn D i (Mi r a)) (M r a))
    (hN : ∀ r a, ColimEqv D (colimIn D i (Ni r a)) (N r a))
    (hIso : IsColimAlgIsoMat X Y M N) :
    ∃ (k : D.Idx) (hik : D.le i k),
      IsAlgIsoMat (baseChangeFreeAlg D hik Xi) (baseChangeFreeAlg D hik Yi)
        (fun r a => (D.trans hik).toFun (Mi r a))
        (fun r a => (D.trans hik).toFun (Ni r a)) := by
  cases spread_algHom_at D Xi Yi Mi X Y M hXm hXu hYm hYu hM hIso.1 with
  | intro k1 hk1 =>
    cases hk1 with
    | intro hi1 hHom1 =>
      cases spread_algHom_at D Yi Xi Ni Y X N hYm hYu hXm hXu hN hIso.2.1 with
      | intro k2 hk2 =>
        cases hk2 with
        | intro hi2 hHom2 =>
          have hNM_colim : ∀ r a,
              ColimEqv D (colimIn D i (matMul (D.ring i) Ni Mi r a))
                         (colimIn D i (matId (D.ring i) d1 r a)) := by
            intro r a
            have hL : ColimEqv D (colimIn D i (matMul (D.ring i) Ni Mi r a))
                (colimMatMul D N M r a) :=
              colim_trans D (colim_in_matMul D i Ni Mi r a)
                (colim_finSum_congr D (fun x => colim_mul_congr D (hN r x) (hM x a)))
            exact colim_trans D hL (colim_trans D (hIso.2.2.1 r a) (colim_symm D (colim_in_matId D i d1 r a)))
          cases spread_fin2 D d1 d1 i (matMul (D.ring i) Ni Mi) (matId (D.ring i) d1) hNM_colim with
          | intro k3 hk3 =>
            cases hk3 with
            | intro hi3 hNM3 =>
              have hMN_colim : ∀ r a,
                  ColimEqv D (colimIn D i (matMul (D.ring i) Mi Ni r a))
                             (colimIn D i (matId (D.ring i) d2 r a)) := by
                intro r a
                have hL : ColimEqv D (colimIn D i (matMul (D.ring i) Mi Ni r a))
                    (colimMatMul D M N r a) :=
                  colim_trans D (colim_in_matMul D i Mi Ni r a)
                    (colim_finSum_congr D (fun x => colim_mul_congr D (hM r x) (hN x a)))
                exact colim_trans D hL (colim_trans D (hIso.2.2.2 r a) (colim_symm D (colim_in_matId D i d2 r a)))
              cases spread_fin2 D d2 d2 i (matMul (D.ring i) Mi Ni) (matId (D.ring i) d2) hMN_colim with
              | intro k4 hk4 =>
                cases hk4 with
                | intro hi4 hMN4 =>
                  let k12 := D.join k1 k2
                  let k34 := D.join k3 k4
                  let k := D.join k12 k34
                  have h1k : D.le k1 k := D.le_trans (D.le_join_left k1 k2) (D.le_join_left k12 k34)
                  have h2k : D.le k2 k := D.le_trans (D.le_join_right k1 k2) (D.le_join_left k12 k34)
                  have h3k : D.le k3 k := D.le_trans (D.le_join_left k3 k4) (D.le_join_right k12 k34)
                  have h4k : D.le k4 k := D.le_trans (D.le_join_right k3 k4) (D.le_join_right k12 k34)
                  have hik : D.le i k := D.le_trans hi1 h1k
                  refine ⟨k, hik, ?_, ?_, ?_, ?_⟩
                  · have h := baseChange_isAlgHom D h1k hHom1
                    have hX : baseChangeFreeAlg D h1k (baseChangeFreeAlg D hi1 Xi) =
                        baseChangeFreeAlg D hik Xi := by
                      cases Xi; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                    have hY : baseChangeFreeAlg D h1k (baseChangeFreeAlg D hi1 Yi) =
                        baseChangeFreeAlg D hik Yi := by
                      cases Yi; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                    have hMt : (fun r a => (D.trans h1k).toFun ((D.trans hi1).toFun (Mi r a))) =
                        (fun r a => (D.trans hik).toFun (Mi r a)) := by
                      funext r a; exact D.trans_comp hi1 h1k (Mi r a)
                    rw [hX, hY, hMt] at h
                    exact h
                  · have h := baseChange_isAlgHom D h2k hHom2
                    have hX : baseChangeFreeAlg D h2k (baseChangeFreeAlg D hi2 Xi) =
                        baseChangeFreeAlg D hik Xi := by
                      cases Xi; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                    have hY : baseChangeFreeAlg D h2k (baseChangeFreeAlg D hi2 Yi) =
                        baseChangeFreeAlg D hik Yi := by
                      cases Yi; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                    have hNt : (fun r a => (D.trans h2k).toFun ((D.trans hi2).toFun (Ni r a))) =
                        (fun r a => (D.trans hik).toFun (Ni r a)) := by
                      funext r a; exact D.trans_comp hi2 h2k (Ni r a)
                    rw [hX, hY, hNt] at h
                    exact h
                  · intro r a
                    have h := congrArg (D.trans h3k).toFun (hNM3 r a)
                    rw [D.trans_comp hi3 h3k, D.trans_comp hi3 h3k] at h
                    have h' : (D.trans hik).toFun (matMul (D.ring i) Ni Mi r a) =
                        (D.trans hik).toFun (matId (D.ring i) d1 r a) := h
                    rw [hom_map_matMul (D.trans hik), hom_map_matId (D.trans hik)] at h'
                    exact h'
                  · intro r a
                    have h := congrArg (D.trans h4k).toFun (hMN4 r a)
                    rw [D.trans_comp hi4 h4k, D.trans_comp hi4 h4k] at h
                    have h' : (D.trans hik).toFun (matMul (D.ring i) Mi Ni r a) =
                        (D.trans hik).toFun (matId (D.ring i) d2 r a) := h
                    rw [hom_map_matMul (D.trans hik), hom_map_matId (D.trans hik)] at h'
                    exact h'

private theorem prove_part2 : Part2FPAlgebrasAndIsos := by
  intro D
  refine ⟨descend_freeAlg D, ?_, fun d1 d2 => spread_fin2 D d2 d1, ?_⟩
  · intro d1 d2 X Y M hHom
    cases descend_freeAlg D d1 X with
    | intro kx hkx =>
      cases hkx with
      | intro Xx hXx =>
        cases descend_freeAlg D d2 Y with
        | intro ky hky =>
          cases hky with
          | intro Yy hYy =>
            cases lift_fin2 D d2 d1 M with
            | intro km hkm =>
              cases hkm with
              | intro Mm hMm =>
                let k0 := D.join (D.join kx ky) km
                have hxk0 : D.le kx k0 := D.le_trans (D.le_join_left kx ky) (D.le_join_left _ km)
                have hyk0 : D.le ky k0 := D.le_trans (D.le_join_right kx ky) (D.le_join_left _ km)
                have hmk0 : D.le km k0 := D.le_join_right _ km
                let X0 := baseChangeFreeAlg D hxk0 Xx
                let Y0 := baseChangeFreeAlg D hyk0 Yy
                let M0 : Fin d2 → Fin d1 → D.Carrier k0 := fun r a => (D.trans hmk0).toFun (Mm r a)
                have hXm0 : ∀ a b c, ColimEqv D (colimIn D k0 (X0.mult a b c)) (X.mult a b c) :=
                  fun a b c => colim_eqv_of_trans_eq D hxk0 (hXx.1 a b c)
                have hXu0 : ∀ c, ColimEqv D (colimIn D k0 (X0.unit c)) (X.unit c) :=
                  fun c => colim_eqv_of_trans_eq D hxk0 (hXx.2 c)
                have hYm0 : ∀ a b c, ColimEqv D (colimIn D k0 (Y0.mult a b c)) (Y.mult a b c) :=
                  fun a b c => colim_eqv_of_trans_eq D hyk0 (hYy.1 a b c)
                have hYu0 : ∀ c, ColimEqv D (colimIn D k0 (Y0.unit c)) (Y.unit c) :=
                  fun c => colim_eqv_of_trans_eq D hyk0 (hYy.2 c)
                have hM0 : ∀ r a, ColimEqv D (colimIn D k0 (M0 r a)) (M r a) :=
                  fun r a => colim_eqv_of_trans_eq D hmk0 (hMm r a)
                cases spread_algHom_at D X0 Y0 M0 X Y M hXm0 hXu0 hYm0 hYu0 hM0 hHom with
                | intro k hk =>
                  cases hk with
                  | intro h0k hHomk =>
                    exact ⟨k, baseChangeFreeAlg D h0k X0, baseChangeFreeAlg D h0k Y0,
                      fun r a => (D.trans h0k).toFun (M0 r a), hHomk,
                      fun a b c => colim_eqv_of_trans_eq D h0k (hXm0 a b c),
                      fun c => colim_eqv_of_trans_eq D h0k (hXu0 c),
                      fun a b c => colim_eqv_of_trans_eq D h0k (hYm0 a b c),
                      fun c => colim_eqv_of_trans_eq D h0k (hYu0 c),
                      fun r a => colim_eqv_of_trans_eq D h0k (hM0 r a)⟩
  · intro d1 d2 X Y M N hIso
    cases descend_freeAlg D d1 X with
    | intro kx hkx =>
      cases hkx with
      | intro Xx hXx =>
        cases descend_freeAlg D d2 Y with
        | intro ky hky =>
          cases hky with
          | intro Yy hYy =>
            cases lift_fin2 D d2 d1 M with
            | intro km hkm =>
              cases hkm with
              | intro Mm hMm =>
                cases lift_fin2 D d1 d2 N with
                | intro kn hkn =>
                  cases hkn with
                  | intro Nn hNn =>
                    let kxy := D.join kx ky
                    let kmn := D.join km kn
                    let k0 := D.join kxy kmn
                    have hxk0 : D.le kx k0 := D.le_trans (D.le_join_left kx ky) (D.le_join_left kxy kmn)
                    have hyk0 : D.le ky k0 := D.le_trans (D.le_join_right kx ky) (D.le_join_left kxy kmn)
                    have hmk0 : D.le km k0 := D.le_trans (D.le_join_left km kn) (D.le_join_right kxy kmn)
                    have hnk0 : D.le kn k0 := D.le_trans (D.le_join_right km kn) (D.le_join_right kxy kmn)
                    let X0 := baseChangeFreeAlg D hxk0 Xx
                    let Y0 := baseChangeFreeAlg D hyk0 Yy
                    let M0 : Fin d2 → Fin d1 → D.Carrier k0 := fun r a => (D.trans hmk0).toFun (Mm r a)
                    let N0 : Fin d1 → Fin d2 → D.Carrier k0 := fun r a => (D.trans hnk0).toFun (Nn r a)
                    have hXm0 : ∀ a b c, ColimEqv D (colimIn D k0 (X0.mult a b c)) (X.mult a b c) :=
                      fun a b c => colim_eqv_of_trans_eq D hxk0 (hXx.1 a b c)
                    have hXu0 : ∀ c, ColimEqv D (colimIn D k0 (X0.unit c)) (X.unit c) :=
                      fun c => colim_eqv_of_trans_eq D hxk0 (hXx.2 c)
                    have hYm0 : ∀ a b c, ColimEqv D (colimIn D k0 (Y0.mult a b c)) (Y.mult a b c) :=
                      fun a b c => colim_eqv_of_trans_eq D hyk0 (hYy.1 a b c)
                    have hYu0 : ∀ c, ColimEqv D (colimIn D k0 (Y0.unit c)) (Y.unit c) :=
                      fun c => colim_eqv_of_trans_eq D hyk0 (hYy.2 c)
                    have hM0 : ∀ r a, ColimEqv D (colimIn D k0 (M0 r a)) (M r a) :=
                      fun r a => colim_eqv_of_trans_eq D hmk0 (hMm r a)
                    have hN0 : ∀ r a, ColimEqv D (colimIn D k0 (N0 r a)) (N r a) :=
                      fun r a => colim_eqv_of_trans_eq D hnk0 (hNn r a)
                    cases spread_algIso_at D X0 Y0 M0 N0 X Y M N hXm0 hXu0 hYm0 hYu0 hM0 hN0 hIso with
                    | intro k hk =>
                      cases hk with
                      | intro h0k hIsok =>
                        exact ⟨k, baseChangeFreeAlg D h0k X0, baseChangeFreeAlg D h0k Y0,
                          fun r a => (D.trans h0k).toFun (M0 r a),
                          fun r a => (D.trans h0k).toFun (N0 r a), hIsok,
                          fun r a => colim_eqv_of_trans_eq D h0k (hM0 r a),
                          fun r a => colim_eqv_of_trans_eq D h0k (hN0 r a)⟩

/-! ### Section 5: Spreading Out of Finite Group Actions & Equivariant Isos (Part 3) -/

private theorem baseChange_isGroupAction (D : DirSystem) {i k : D.Idx} (hik : D.le i k)
    {d g : Nat} {G : FiniteGroupData g} {X : FiniteFreeAlg (D.ring i) d}
    {act : Fin g → Fin d → Fin d → D.Carrier i} (hact : IsGroupAlgAction G X act) :
    IsGroupAlgAction G (baseChangeFreeAlg D hik X)
      (fun x r a => (D.trans hik).toFun (act x r a)) := by
  refine ⟨fun x => baseChange_isAlgHom D hik (hact.1 x), ?_, ?_⟩
  · intro r a
    show (D.trans hik).toFun (act G.e r a) = matId (D.ring k) d r a
    rw [hact.2.1 r a, hom_map_matId (D.trans hik)]
  · intro x y r a
    have h := congrArg (D.trans hik).toFun (hact.2.2 x y r a)
    rw [hom_map_matMul (D.trans hik)] at h
    exact h

private theorem descend_groupAction (D : DirSystem) {g : Nat} (G : FiniteGroupData g)
    (d : Nat) (X : ColimFreeAlg D d) (act : Fin g → Fin d → Fin d → ColimElem D)
    (hact : IsColimGroupAlgAction G X act) :
    ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d) (actk : Fin g → Fin d → Fin d → D.Carrier k),
      IsGroupAlgAction G Xk actk ∧
      (∀ a b c, ColimEqv D (colimIn D k (Xk.mult a b c)) (X.mult a b c)) ∧
      (∀ c, ColimEqv D (colimIn D k (Xk.unit c)) (X.unit c)) ∧
      (∀ x r a, ColimEqv D (colimIn D k (actk x r a)) (act x r a)) := by
  cases descend_freeAlg D d X with
  | intro kx hkx =>
    cases hkx with
    | intro Xx hXx =>
      cases lift_fin3 D g d d act with
      | intro ka hka =>
        cases hka with
        | intro acta hacta =>
          let k0 := D.join kx ka
          have hxk0 : D.le kx k0 := D.le_join_left kx ka
          have hak0 : D.le ka k0 := D.le_join_right kx ka
          let X0 := baseChangeFreeAlg D hxk0 Xx
          let act0 : Fin g → Fin d → Fin d → D.Carrier k0 :=
            fun x r a => (D.trans hak0).toFun (acta x r a)
          have hXm0 : ∀ a b c, ColimEqv D (colimIn D k0 (X0.mult a b c)) (X.mult a b c) :=
            fun a b c => colim_eqv_of_trans_eq D hxk0 (hXx.1 a b c)
          have hXu0 : ∀ c, ColimEqv D (colimIn D k0 (X0.unit c)) (X.unit c) :=
            fun c => colim_eqv_of_trans_eq D hxk0 (hXx.2 c)
          have hact0 : ∀ x r a, ColimEqv D (colimIn D k0 (act0 x r a)) (act x r a) :=
            fun x r a => colim_eqv_of_trans_eq D hak0 (hacta x r a)
          -- 1. Spread unit-preservation for all x : Fin g
          let lhsU : Fin g → Fin d → D.Carrier k0 :=
            fun x r => ringFinSum (D.ring k0) (fun a => (D.ring k0).mul (act0 x r a) (X0.unit a))
          have hU_colim : ∀ x r, ColimEqv D (colimIn D k0 (lhsU x r)) (colimIn D k0 (X0.unit r)) := by
            intro x r
            have hL : ColimEqv D (colimIn D k0 (lhsU x r))
                (colimFinSum D (fun a => colimMul D (act x r a) (X.unit a))) :=
              colim_trans D (colim_in_finSum D k0 _)
                (colim_finSum_congr D (fun a =>
                  colim_trans D (colim_in_mul D k0 _ _) (colim_mul_congr D (hact0 x r a) (hXu0 a))))
            exact colim_trans D hL (colim_trans D ((hact.1 x).1 r) (colim_symm D (hXu0 r)))
          cases spread_fin2 D g d k0 lhsU (fun _ r => X0.unit r) hU_colim with
          | intro k1 hk1 =>
            cases hk1 with
            | intro h01 hU1 =>
              -- 2. Spread mult-preservation for all x : Fin g
              let lhsM : Fin g → Fin d → Fin d → Fin d → D.Carrier k0 :=
                fun x a b r => ringFinSum (D.ring k0) (fun c => (D.ring k0).mul (act0 x r c) (X0.mult a b c))
              let rhsM : Fin g → Fin d → Fin d → Fin d → D.Carrier k0 :=
                fun x a b r => ringFinSum (D.ring k0) (fun u => ringFinSum (D.ring k0) (fun v =>
                  (D.ring k0).mul (X0.mult u v r) ((D.ring k0).mul (act0 x u a) (act0 x v b))))
              have hM_colim : ∀ x a b r,
                  ColimEqv D (colimIn D k0 (lhsM x a b r)) (colimIn D k0 (rhsM x a b r)) := by
                intro x a b r
                have hL : ColimEqv D (colimIn D k0 (lhsM x a b r))
                    (colimFinSum D (fun c => colimMul D (act x r c) (X.mult a b c))) :=
                  colim_trans D (colim_in_finSum D k0 _)
                    (colim_finSum_congr D (fun c =>
                      colim_trans D (colim_in_mul D k0 _ _) (colim_mul_congr D (hact0 x r c) (hXm0 a b c))))
                have hR : ColimEqv D (colimIn D k0 (rhsM x a b r))
                    (colimFinSum D (fun u => colimFinSum D (fun v =>
                      colimMul D (X.mult u v r) (colimMul D (act x u a) (act x v b))))) :=
                  colim_trans D (colim_in_finSum D k0 _)
                    (colim_finSum_congr D (fun u =>
                      colim_trans D (colim_in_finSum D k0 _)
                        (colim_finSum_congr D (fun v =>
                          colim_trans D (colim_in_mul D k0 _ _)
                            (colim_mul_congr D (hXm0 u v r)
                              (colim_trans D (colim_in_mul D k0 _ _)
                                (colim_mul_congr D (hact0 x u a) (hact0 x v b))))))))
                exact colim_trans D hL (colim_trans D ((hact.1 x).2 a b r) (colim_symm D hR))
              cases spread_fin4 D g d d d k0 lhsM rhsM hM_colim with
              | intro k2 hk2 =>
                cases hk2 with
                | intro h02 hM2 =>
                  -- 3. Spread act G.e = matId
                  have hE_colim : ∀ r a,
                      ColimEqv D (colimIn D k0 (act0 G.e r a)) (colimIn D k0 (matId (D.ring k0) d r a)) :=
                    fun r a => colim_trans D (hact0 G.e r a)
                      (colim_trans D (hact.2.1 r a) (colim_symm D (colim_in_matId D k0 d r a)))
                  cases spread_fin2 D d d k0 (act0 G.e) (matId (D.ring k0) d) hE_colim with
                  | intro k3 hk3 =>
                    cases hk3 with
                    | intro h03 hE3 =>
                      -- 4. Spread matMul (act x) (act y) = act (G.mul x y)
                      let lhsG : Fin g → Fin g → Fin d → Fin d → D.Carrier k0 :=
                        fun x y r a => matMul (D.ring k0) (act0 x) (act0 y) r a
                      let rhsG : Fin g → Fin g → Fin d → Fin d → D.Carrier k0 :=
                        fun x y r a => act0 (G.mul x y) r a
                      have hG_colim : ∀ x y r a,
                          ColimEqv D (colimIn D k0 (lhsG x y r a)) (colimIn D k0 (rhsG x y r a)) := by
                        intro x y r a
                        have hL : ColimEqv D (colimIn D k0 (lhsG x y r a))
                            (colimMatMul D (act x) (act y) r a) :=
                          colim_trans D (colim_in_matMul D k0 (act0 x) (act0 y) r a)
                            (colim_finSum_congr D (fun z => colim_mul_congr D (hact0 x r z) (hact0 y z a)))
                        exact colim_trans D hL (colim_trans D (hact.2.2 x y r a)
                          (colim_symm D (hact0 (G.mul x y) r a)))
                      cases spread_fin4 D g g d d k0 lhsG rhsG hG_colim with
                      | intro k4 hk4 =>
                        cases hk4 with
                        | intro h04 hG4 =>
                          let k12 := D.join k1 k2
                          let k34 := D.join k3 k4
                          let k := D.join k12 k34
                          have h1k : D.le k1 k := D.le_trans (D.le_join_left k1 k2) (D.le_join_left k12 k34)
                          have h2k : D.le k2 k := D.le_trans (D.le_join_right k1 k2) (D.le_join_left k12 k34)
                          have h3k : D.le k3 k := D.le_trans (D.le_join_left k3 k4) (D.le_join_right k12 k34)
                          have h4k : D.le k4 k := D.le_trans (D.le_join_right k3 k4) (D.le_join_right k12 k34)
                          have h0k : D.le k0 k := D.le_trans h01 h1k
                          refine ⟨k, baseChangeFreeAlg D h0k X0,
                            fun x r a => (D.trans h0k).toFun (act0 x r a),
                            ⟨?_, ?_, ?_⟩,
                            fun a b c => colim_eqv_of_trans_eq D h0k (hXm0 a b c),
                            fun c => colim_eqv_of_trans_eq D h0k (hXu0 c),
                            fun x r a => colim_eqv_of_trans_eq D h0k (hact0 x r a)⟩
                          · intro x
                            constructor
                            · intro r
                              have h := congrArg (D.trans h1k).toFun (hU1 x r)
                              rw [D.trans_comp h01 h1k, D.trans_comp h01 h1k,
                                  hom_map_finSum (D.trans h0k)] at h
                              have hl : (fun a => (D.trans h0k).toFun ((D.ring k0).mul (act0 x r a) (X0.unit a))) =
                                  (fun a => (D.ring k).mul ((D.trans h0k).toFun (act0 x r a))
                                                           ((D.trans h0k).toFun (X0.unit a))) := by
                                funext a; exact (D.trans h0k).map_mul _ _
                              rw [hl] at h
                              exact h
                            · intro a b r
                              have h := congrArg (D.trans h2k).toFun (hM2 x a b r)
                              rw [D.trans_comp h02 h2k, D.trans_comp h02 h2k] at h
                              have h' : (D.trans h0k).toFun (lhsM x a b r) = (D.trans h0k).toFun (rhsM x a b r) := h
                              rw [hom_map_finSum (D.trans h0k), hom_map_finSum (D.trans h0k)] at h'
                              have hl : (fun c => (D.trans h0k).toFun ((D.ring k0).mul (act0 x r c) (X0.mult a b c))) =
                                  (fun c => (D.ring k).mul ((D.trans h0k).toFun (act0 x r c))
                                                           ((D.trans h0k).toFun (X0.mult a b c))) := by
                                funext c; exact (D.trans h0k).map_mul _ _
                              have hr : (fun u => (D.trans h0k).toFun (ringFinSum (D.ring k0) (fun v =>
                                    (D.ring k0).mul (X0.mult u v r)
                                      ((D.ring k0).mul (act0 x u a) (act0 x v b))))) =
                                  (fun u => ringFinSum (D.ring k) (fun v =>
                                    (D.ring k).mul ((D.trans h0k).toFun (X0.mult u v r))
                                      ((D.ring k).mul ((D.trans h0k).toFun (act0 x u a))
                                                      ((D.trans h0k).toFun (act0 x v b))))) := by
                                funext u
                                rw [hom_map_finSum (D.trans h0k)]
                                congr; funext v
                                rw [(D.trans h0k).map_mul, (D.trans h0k).map_mul]
                              rw [hl, hr] at h'
                              exact h'
                          · intro r a
                            have h := congrArg (D.trans h3k).toFun (hE3 r a)
                            rw [D.trans_comp h03 h3k, D.trans_comp h03 h3k] at h
                            have h' : (D.trans h0k).toFun (act0 G.e r a) =
                                (D.trans h0k).toFun (matId (D.ring k0) d r a) := h
                            rw [hom_map_matId (D.trans h0k)] at h'
                            exact h'
                          · intro x y r a
                            have h := congrArg (D.trans h4k).toFun (hG4 x y r a)
                            rw [D.trans_comp h04 h4k, D.trans_comp h04 h4k] at h
                            have h' : (D.trans h0k).toFun (matMul (D.ring k0) (act0 x) (act0 y) r a) =
                                (D.trans h0k).toFun (act0 (G.mul x y) r a) := h
                            rw [hom_map_matMul (D.trans h0k)] at h'
                            exact h'

private theorem prove_part3 : Part3GroupActionDescent := by
  intro D g G
  refine ⟨descend_groupAction D G, ?_⟩
  intro d1 d2 X Y actX actY M N hactX hactY hIso hEquiv
  cases descend_groupAction D G d1 X actX hactX with
  | intro kx hkx =>
    cases hkx with
    | intro Xx hkx' =>
      cases hkx' with
      | intro actXx hXx =>
        cases descend_groupAction D G d2 Y actY hactY with
        | intro ky hky =>
          cases hky with
          | intro Yy hky' =>
            cases hky' with
            | intro actYy hYy =>
              cases lift_fin2 D d2 d1 M with
              | intro km hkm =>
                cases hkm with
                | intro Mm hMm =>
                  cases lift_fin2 D d1 d2 N with
                  | intro kn hkn =>
                    cases hkn with
                    | intro Nn hNn =>
                      let kxy := D.join kx ky
                      let kmn := D.join km kn
                      let k0 := D.join kxy kmn
                      have hxk0 : D.le kx k0 := D.le_trans (D.le_join_left kx ky) (D.le_join_left kxy kmn)
                      have hyk0 : D.le ky k0 := D.le_trans (D.le_join_right kx ky) (D.le_join_left kxy kmn)
                      have hmk0 : D.le km k0 := D.le_trans (D.le_join_left km kn) (D.le_join_right kxy kmn)
                      have hnk0 : D.le kn k0 := D.le_trans (D.le_join_right km kn) (D.le_join_right kxy kmn)
                      let X0 := baseChangeFreeAlg D hxk0 Xx
                      let Y0 := baseChangeFreeAlg D hyk0 Yy
                      let actX0 : Fin g → Fin d1 → Fin d1 → D.Carrier k0 :=
                        fun x r a => (D.trans hxk0).toFun (actXx x r a)
                      let actY0 : Fin g → Fin d2 → Fin d2 → D.Carrier k0 :=
                        fun x r a => (D.trans hyk0).toFun (actYy x r a)
                      let M0 : Fin d2 → Fin d1 → D.Carrier k0 := fun r a => (D.trans hmk0).toFun (Mm r a)
                      let N0 : Fin d1 → Fin d2 → D.Carrier k0 := fun r a => (D.trans hnk0).toFun (Nn r a)
                      have hactX0 : IsGroupAlgAction G X0 actX0 := baseChange_isGroupAction D hxk0 hXx.1
                      have hactY0 : IsGroupAlgAction G Y0 actY0 := baseChange_isGroupAction D hyk0 hYy.1
                      have hXm0 : ∀ a b c, ColimEqv D (colimIn D k0 (X0.mult a b c)) (X.mult a b c) :=
                        fun a b c => colim_eqv_of_trans_eq D hxk0 (hXx.2.1 a b c)
                      have hXu0 : ∀ c, ColimEqv D (colimIn D k0 (X0.unit c)) (X.unit c) :=
                        fun c => colim_eqv_of_trans_eq D hxk0 (hXx.2.2.1 c)
                      have hYm0 : ∀ a b c, ColimEqv D (colimIn D k0 (Y0.mult a b c)) (Y.mult a b c) :=
                        fun a b c => colim_eqv_of_trans_eq D hyk0 (hYy.2.1 a b c)
                      have hYu0 : ∀ c, ColimEqv D (colimIn D k0 (Y0.unit c)) (Y.unit c) :=
                        fun c => colim_eqv_of_trans_eq D hyk0 (hYy.2.2.1 c)
                      have hM0 : ∀ r a, ColimEqv D (colimIn D k0 (M0 r a)) (M r a) :=
                        fun r a => colim_eqv_of_trans_eq D hmk0 (hMm r a)
                      have hN0 : ∀ r a, ColimEqv D (colimIn D k0 (N0 r a)) (N r a) :=
                        fun r a => colim_eqv_of_trans_eq D hnk0 (hNn r a)
                      have hAX0 : ∀ x r a, ColimEqv D (colimIn D k0 (actX0 x r a)) (actX x r a) :=
                        fun x r a => colim_eqv_of_trans_eq D hxk0 (hXx.2.2.2 x r a)
                      have hAY0 : ∀ x r a, ColimEqv D (colimIn D k0 (actY0 x r a)) (actY x r a) :=
                        fun x r a => colim_eqv_of_trans_eq D hyk0 (hYy.2.2.2 x r a)
                      cases spread_algIso_at D X0 Y0 M0 N0 X Y M N hXm0 hXu0 hYm0 hYu0 hM0 hN0 hIso with
                      | intro k1 hk1 =>
                        cases hk1 with
                        | intro h01 hIso1 =>
                          let lhsEq : Fin g → Fin d2 → Fin d1 → D.Carrier k0 :=
                            fun x r a => matMul (D.ring k0) M0 (actX0 x) r a
                          let rhsEq : Fin g → Fin d2 → Fin d1 → D.Carrier k0 :=
                            fun x r a => matMul (D.ring k0) (actY0 x) M0 r a
                          have hEq_colim : ∀ x r a,
                              ColimEqv D (colimIn D k0 (lhsEq x r a)) (colimIn D k0 (rhsEq x r a)) := by
                            intro x r a
                            have hL : ColimEqv D (colimIn D k0 (lhsEq x r a))
                                (colimMatMul D M (actX x) r a) :=
                              colim_trans D (colim_in_matMul D k0 M0 (actX0 x) r a)
                                (colim_finSum_congr D (fun z => colim_mul_congr D (hM0 r z) (hAX0 x z a)))
                            have hR : ColimEqv D (colimIn D k0 (rhsEq x r a))
                                (colimMatMul D (actY x) M r a) :=
                              colim_trans D (colim_in_matMul D k0 (actY0 x) M0 r a)
                                (colim_finSum_congr D (fun z => colim_mul_congr D (hAY0 x r z) (hM0 z a)))
                            exact colim_trans D hL (colim_trans D (hEquiv x r a) (colim_symm D hR))
                          cases spread_fin3 D g d2 d1 k0 lhsEq rhsEq hEq_colim with
                          | intro k2 hk2 =>
                            cases hk2 with
                            | intro h02 hEq2 =>
                              let k := D.join k1 k2
                              have h1k : D.le k1 k := D.le_join_left k1 k2
                              have h2k : D.le k2 k := D.le_join_right k1 k2
                              have h0k : D.le k0 k := D.le_trans h01 h1k
                              refine ⟨k, baseChangeFreeAlg D h0k X0, baseChangeFreeAlg D h0k Y0,
                                fun x r a => (D.trans h0k).toFun (actX0 x r a),
                                fun x r a => (D.trans h0k).toFun (actY0 x r a),
                                fun r a => (D.trans h0k).toFun (M0 r a),
                                fun r a => (D.trans h0k).toFun (N0 r a),
                                baseChange_isGroupAction D h0k hactX0,
                                baseChange_isGroupAction D h0k hactY0,
                                ?_, ?_, fun r a => colim_eqv_of_trans_eq D h0k (hM0 r a)⟩
                              · refine ⟨?_, ?_, ?_, ?_⟩
                                · have h := baseChange_isAlgHom D h1k hIso1.1
                                  have hX : baseChangeFreeAlg D h1k (baseChangeFreeAlg D h01 X0) =
                                      baseChangeFreeAlg D h0k X0 := by
                                    cases X0; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                                  have hY : baseChangeFreeAlg D h1k (baseChangeFreeAlg D h01 Y0) =
                                      baseChangeFreeAlg D h0k Y0 := by
                                    cases Y0; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                                  have hMt : (fun r a => (D.trans h1k).toFun ((D.trans h01).toFun (M0 r a))) =
                                      (fun r a => (D.trans h0k).toFun (M0 r a)) := by
                                    funext r a; exact D.trans_comp h01 h1k (M0 r a)
                                  rw [hX, hY, hMt] at h
                                  exact h
                                · have h := baseChange_isAlgHom D h1k hIso1.2.1
                                  have hX : baseChangeFreeAlg D h1k (baseChangeFreeAlg D h01 X0) =
                                      baseChangeFreeAlg D h0k X0 := by
                                    cases X0; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                                  have hY : baseChangeFreeAlg D h1k (baseChangeFreeAlg D h01 Y0) =
                                      baseChangeFreeAlg D h0k Y0 := by
                                    cases Y0; unfold baseChangeFreeAlg; simp only [D.trans_comp]
                                  have hNt : (fun r a => (D.trans h1k).toFun ((D.trans h01).toFun (N0 r a))) =
                                      (fun r a => (D.trans h0k).toFun (N0 r a)) := by
                                    funext r a; exact D.trans_comp h01 h1k (N0 r a)
                                  rw [hX, hY, hNt] at h
                                  exact h
                                · intro r a
                                  have h := congrArg (D.trans h1k).toFun (hIso1.2.2.1 r a)
                                  rw [hom_map_matMul (D.trans h1k), hom_map_matId (D.trans h1k)] at h
                                  have hMt : (fun u v => (D.trans h1k).toFun ((D.trans h01).toFun (M0 u v))) =
                                      (fun u v => (D.trans h0k).toFun (M0 u v)) := by
                                    funext u v; exact D.trans_comp h01 h1k (M0 u v)
                                  have hNt : (fun u v => (D.trans h1k).toFun ((D.trans h01).toFun (N0 u v))) =
                                      (fun u v => (D.trans h0k).toFun (N0 u v)) := by
                                    funext u v; exact D.trans_comp h01 h1k (N0 u v)
                                  rw [hMt, hNt] at h
                                  exact h
                                · intro r a
                                  have h := congrArg (D.trans h1k).toFun (hIso1.2.2.2 r a)
                                  rw [hom_map_matMul (D.trans h1k), hom_map_matId (D.trans h1k)] at h
                                  have hMt : (fun u v => (D.trans h1k).toFun ((D.trans h01).toFun (M0 u v))) =
                                      (fun u v => (D.trans h0k).toFun (M0 u v)) := by
                                    funext u v; exact D.trans_comp h01 h1k (M0 u v)
                                  have hNt : (fun u v => (D.trans h1k).toFun ((D.trans h01).toFun (N0 u v))) =
                                      (fun u v => (D.trans h0k).toFun (N0 u v)) := by
                                    funext u v; exact D.trans_comp h01 h1k (N0 u v)
                                  rw [hMt, hNt] at h
                                  exact h
                              · intro x r a
                                have h := congrArg (D.trans h2k).toFun (hEq2 x r a)
                                rw [D.trans_comp h02 h2k, D.trans_comp h02 h2k] at h
                                have h' : (D.trans h0k).toFun (matMul (D.ring k0) M0 (actX0 x) r a) =
                                    (D.trans h0k).toFun (matMul (D.ring k0) (actY0 x) M0 r a) := h
                                rw [hom_map_matMul (D.trans h0k), hom_map_matMul (D.trans h0k)] at h'
                                exact h'

/-! ### Section 6: Polynomial Operations & Standard Étale Descent (Part 4) -/

private def polyMap {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : List R → List S
  | [] => []
  | c :: cs => φ.toFun c :: polyMap φ cs

private theorem polyMap_length {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ p : List R, (polyMap φ p).length = p.length
  | [] => rfl
  | _ :: cs => congrArg Nat.succ (polyMap_length φ cs)

private theorem polyCoeff_eq_zero_of_ge {R : Type} (A : CommRingData R) :
    ∀ (p : List R) (n : Nat), p.length ≤ n → polyCoeff A p n = A.zero
  | [], _, _ => rfl
  | _ :: cs, 0, h => False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ cs.length) h))
  | _ :: cs, n + 1, h => polyCoeff_eq_zero_of_ge A cs n (Nat.le_of_succ_le_succ h)

private theorem polyMap_coeff {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ (p : List R) (n : Nat),
      polyCoeff B (polyMap φ p) n = φ.toFun (polyCoeff A p n)
  | [], _ => φ.map_zero.symm
  | _ :: _, 0 => rfl
  | _ :: cs, n + 1 => polyMap_coeff φ cs n

private theorem polyMap_add {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ p q : List R,
      polyMap φ (polyAdd A p q) = polyAdd B (polyMap φ p) (polyMap φ q)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    show φ.toFun (A.add a b) :: polyMap φ (polyAdd A p q) =
      B.add (φ.toFun a) (φ.toFun b) :: polyAdd B (polyMap φ p) (polyMap φ q)
    rw [φ.map_add, polyMap_add φ p q]

private theorem polyMap_scale {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) (c : R) : ∀ p : List R,
      polyMap φ (polyScale A c p) = polyScale B (φ.toFun c) (polyMap φ p)
  | [] => rfl
  | a :: p => by
    show φ.toFun (A.mul c a) :: polyMap φ (polyScale A c p) =
      B.mul (φ.toFun c) (φ.toFun a) :: polyScale B (φ.toFun c) (polyMap φ p)
    rw [φ.map_mul, polyMap_scale φ c p]

private theorem polyMap_mul {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ p q : List R,
      polyMap φ (polyMul A p q) = polyMul B (polyMap φ p) (polyMap φ q)
  | [], _ => rfl
  | a :: p, q => by
    show polyMap φ (polyAdd A (polyScale A a q) (A.zero :: polyMul A p q)) =
      polyAdd B (polyScale B (φ.toFun a) (polyMap φ q)) (B.zero :: polyMul B (polyMap φ p) (polyMap φ q))
    rw [polyMap_add, polyMap_scale]
    show polyAdd B (polyScale B (φ.toFun a) (polyMap φ q)) (φ.toFun A.zero :: polyMap φ (polyMul A p q)) = _
    rw [φ.map_zero, polyMap_mul φ p q]

private theorem polyMap_pow {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) (p : List R) : ∀ r : Nat,
      polyMap φ (polyPow A p r) = polyPow B (polyMap φ p) r
  | 0 => by
    show [φ.toFun A.one] = [B.one]
    rw [φ.map_one]
  | r + 1 => by
    show polyMap φ (polyMul A p (polyPow A p r)) = polyMul B (polyMap φ p) (polyPow B (polyMap φ p) r)
    rw [polyMap_mul, polyMap_pow φ p r]

private theorem polyMap_derivAux {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ (k : Nat) (p : List R),
      polyMap φ (polyDerivAux A k p) = polyDerivAux B k (polyMap φ p)
  | _, [] => rfl
  | k, a :: p => by
    show φ.toFun (A.mul (ringOfNat A k) a) :: polyMap φ (polyDerivAux A (k + 1) p) =
      B.mul (ringOfNat B k) (φ.toFun a) :: polyDerivAux B (k + 1) (polyMap φ p)
    rw [φ.map_mul, hom_map_ofNat φ k, polyMap_derivAux φ (k + 1) p]

private theorem polyMap_deriv {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (φ : RingHom A B) : ∀ p : List R,
      polyMap φ (polyDeriv A p) = polyDeriv B (polyMap φ p)
  | [] => rfl
  | _ :: p => polyMap_derivAux φ 1 p

private theorem colimPoly_refl (D : DirSystem) (p : List (ColimElem D)) : ColimPolyEqv D p p :=
  fun n => colim_refl D (colimPolyCoeff D p n)

private theorem colimPoly_symm (D : DirSystem) {p q : List (ColimElem D)}
    (h : ColimPolyEqv D p q) : ColimPolyEqv D q p :=
  fun n => colim_symm D (h n)

private theorem colimPoly_trans (D : DirSystem) {p q r : List (ColimElem D)}
    (h1 : ColimPolyEqv D p q) (h2 : ColimPolyEqv D q r) : ColimPolyEqv D p r :=
  fun n => colim_trans D (h1 n) (h2 n)

private theorem colimPoly_add_coeff (D : DirSystem) :
    ∀ (p q : List (ColimElem D)) (n : Nat),
      ColimEqv D (colimPolyCoeff D (colimPolyAdd D p q) n)
        (colimAdd D (colimPolyCoeff D p n) (colimPolyCoeff D q n))
  | [], q, n => by
    show ColimEqv D (colimPolyCoeff D q n) (colimAdd D (colimZero D) (colimPolyCoeff D q n))
    let a := colimPolyCoeff D q n
    let k := D.join D.i0 a.idx
    refine ⟨k, D.le_join_right D.i0 a.idx, D.le_refl k, ?_⟩
    show (D.trans (D.le_join_right D.i0 a.idx)).toFun a.val =
      (D.trans (D.le_refl k)).toFun ((D.ring k).add ((D.trans (D.le_join_left D.i0 a.idx)).toFun (D.ring D.i0).zero)
                                                    ((D.trans (D.le_join_right D.i0 a.idx)).toFun a.val))
    rw [D.trans_refl, (D.trans (D.le_join_left D.i0 a.idx)).map_zero, (D.ring k).zero_add]
  | a :: p, [], n => by
    show ColimEqv D (colimPolyCoeff D (a :: p) n) (colimAdd D (colimPolyCoeff D (a :: p) n) (colimZero D))
    let b := colimPolyCoeff D (a :: p) n
    let k := D.join b.idx D.i0
    refine ⟨k, D.le_join_left b.idx D.i0, D.le_refl k, ?_⟩
    show (D.trans (D.le_join_left b.idx D.i0)).toFun b.val =
      (D.trans (D.le_refl k)).toFun ((D.ring k).add ((D.trans (D.le_join_left b.idx D.i0)).toFun b.val)
                                                    ((D.trans (D.le_join_right b.idx D.i0)).toFun (D.ring D.i0).zero))
    rw [D.trans_refl, (D.trans (D.le_join_right b.idx D.i0)).map_zero, (D.ring k).add_comm, (D.ring k).zero_add]
  | a :: _, b :: _, 0 => colim_refl D (colimAdd D a b)
  | _ :: p, _ :: q, n + 1 => colimPoly_add_coeff D p q n

private theorem colimPoly_add_congr (D : DirSystem) {p1 p2 q1 q2 : List (ColimElem D)}
    (hp : ColimPolyEqv D p1 p2) (hq : ColimPolyEqv D q1 q2) :
    ColimPolyEqv D (colimPolyAdd D p1 q1) (colimPolyAdd D p2 q2) :=
  fun n => colim_trans D (colimPoly_add_coeff D p1 q1 n)
    (colim_trans D (colim_add_congr D (hp n) (hq n)) (colim_symm D (colimPoly_add_coeff D p2 q2 n)))

private theorem colimPoly_scale_coeff (D : DirSystem) (c : ColimElem D) :
    ∀ (p : List (ColimElem D)) (n : Nat),
      ColimEqv D (colimPolyCoeff D (colimPolyScale D c p) n)
        (colimMul D c (colimPolyCoeff D p n))
  | [], _ => by
    show ColimEqv D (colimZero D) (colimMul D c (colimZero D))
    let k := D.join c.idx D.i0
    refine ⟨k, D.le_join_right c.idx D.i0, D.le_refl k, ?_⟩
    show (D.trans (D.le_join_right c.idx D.i0)).toFun (D.ring D.i0).zero =
      (D.trans (D.le_refl k)).toFun ((D.ring k).mul ((D.trans (D.le_join_left c.idx D.i0)).toFun c.val)
                                                    ((D.trans (D.le_join_right c.idx D.i0)).toFun (D.ring D.i0).zero))
    rw [D.trans_refl, (D.trans (D.le_join_right c.idx D.i0)).map_zero]
    have hmul0 : ∀ x : D.Carrier k, (D.ring k).mul x (D.ring k).zero = (D.ring k).zero := by
      intro x
      have h : (D.ring k).add ((D.ring k).mul x (D.ring k).zero) ((D.ring k).mul x (D.ring k).zero) =
          (D.ring k).add ((D.ring k).mul x (D.ring k).zero) (D.ring k).zero := by
        rw [← (D.ring k).left_distrib, (D.ring k).zero_add, (D.ring k).add_comm, (D.ring k).zero_add]
      exact ring_add_left_cancel (D.ring k) h
    exact (hmul0 _).symm
  | a :: _, 0 => colim_refl D (colimMul D c a)
  | _ :: p, n + 1 => colimPoly_scale_coeff D c p n

private theorem colimPoly_scale_congr (D : DirSystem) {c1 c2 : ColimElem D}
    {p1 p2 : List (ColimElem D)} (hc : ColimEqv D c1 c2) (hp : ColimPolyEqv D p1 p2) :
    ColimPolyEqv D (colimPolyScale D c1 p1) (colimPolyScale D c2 p2) :=
  fun n => colim_trans D (colimPoly_scale_coeff D c1 p1 n)
    (colim_trans D (colim_mul_congr D hc (hp n)) (colim_symm D (colimPoly_scale_coeff D c2 p2 n)))

private theorem colimPoly_cons_congr (D : DirSystem) {a1 a2 : ColimElem D}
    {p1 p2 : List (ColimElem D)} (ha : ColimEqv D a1 a2) (hp : ColimPolyEqv D p1 p2) :
    ColimPolyEqv D (a1 :: p1) (a2 :: p2) := by
  intro n
  cases n with
  | zero => exact ha
  | succ m => exact hp m

private theorem colimPoly_mul_congr_right (D : DirSystem) :
    ∀ (p q1 q2 : List (ColimElem D)), ColimPolyEqv D q1 q2 →
      ColimPolyEqv D (colimPolyMul D p q1) (colimPolyMul D p q2)
  | [], _, _, _ => colimPoly_refl D []
  | a :: p, q1, q2, hq =>
    colimPoly_add_congr D (colimPoly_scale_congr D (colim_refl D a) hq)
      (colimPoly_cons_congr D (colim_refl D (colimZero D)) (colimPoly_mul_congr_right D p q1 q2 hq))

private theorem colimPoly_mul_zero_left (D : DirSystem) :
    ∀ (p q : List (ColimElem D)), ColimPolyEqv D p [] → ColimPolyEqv D (colimPolyMul D p q) []
  | [], _, _ => colimPoly_refl D []
  | a :: p, q, hp => by
    have ha0 : ColimEqv D a (colimZero D) := hp 0
    have hp0 : ColimPolyEqv D p [] := fun n => hp (n + 1)
    have h1 : ColimPolyEqv D (colimPolyScale D a q) [] := by
      intro n
      have hsc := colimPoly_scale_coeff D a q n
      have h0 : ColimEqv D (colimMul D a (colimPolyCoeff D q n)) (colimZero D) := by
        have h := colim_mul_congr D ha0 (colim_refl D (colimPolyCoeff D q n))
        refine colim_trans D h ?_
        let b := colimPolyCoeff D q n
        let k := D.join D.i0 b.idx
        refine ⟨k, D.le_refl k, D.le_join_left D.i0 b.idx, ?_⟩
        show (D.trans (D.le_refl k)).toFun ((D.ring k).mul
              ((D.trans (D.le_join_left D.i0 b.idx)).toFun (D.ring D.i0).zero)
              ((D.trans (D.le_join_right D.i0 b.idx)).toFun b.val)) =
             (D.trans (D.le_join_left D.i0 b.idx)).toFun (D.ring D.i0).zero
        rw [D.trans_refl, (D.trans (D.le_join_left D.i0 b.idx)).map_zero]
        have hmul0 : ∀ x : D.Carrier k, (D.ring k).mul (D.ring k).zero x = (D.ring k).zero := by
          intro x
          rw [(D.ring k).mul_comm]
          have h' : (D.ring k).add ((D.ring k).mul x (D.ring k).zero) ((D.ring k).mul x (D.ring k).zero) =
              (D.ring k).add ((D.ring k).mul x (D.ring k).zero) (D.ring k).zero := by
            rw [← (D.ring k).left_distrib, (D.ring k).zero_add, (D.ring k).add_comm, (D.ring k).zero_add]
          exact ring_add_left_cancel (D.ring k) h'
        exact hmul0 _
      exact colim_trans D hsc h0
    have h2 : ColimPolyEqv D (colimZero D :: colimPolyMul D p q) [] := by
      intro n
      cases n with
      | zero => exact colim_refl D (colimZero D)
      | succ m => exact colimPoly_mul_zero_left D p q hp0 m
    exact colimPoly_trans D (colimPoly_add_congr D h1 h2) (colimPoly_refl D [])

private theorem colimPoly_mul_congr_left (D : DirSystem) :
    ∀ (p1 p2 q : List (ColimElem D)), ColimPolyEqv D p1 p2 →
      ColimPolyEqv D (colimPolyMul D p1 q) (colimPolyMul D p2 q)
  | [], p2, q, hp => colimPoly_symm D (colimPoly_mul_zero_left D p2 q (colimPoly_symm D hp))
  | p1, [], q, hp => colimPoly_mul_zero_left D p1 q hp
  | _ :: p1, _ :: p2, q, hp =>
    colimPoly_add_congr D (colimPoly_scale_congr D (hp 0) (colimPoly_refl D q))
      (colimPoly_cons_congr D (colim_refl D (colimZero D))
        (colimPoly_mul_congr_left D p1 p2 q (fun n => hp (n + 1))))

private theorem colimPoly_mul_congr (D : DirSystem) {p1 p2 q1 q2 : List (ColimElem D)}
    (hp : ColimPolyEqv D p1 p2) (hq : ColimPolyEqv D q1 q2) :
    ColimPolyEqv D (colimPolyMul D p1 q1) (colimPolyMul D p2 q2) :=
  colimPoly_trans D (colimPoly_mul_congr_left D p1 p2 q1 hp)
    (colimPoly_mul_congr_right D p2 q1 q2 hq)

private theorem colimPoly_pow_congr (D : DirSystem) {p1 p2 : List (ColimElem D)}
    (hp : ColimPolyEqv D p1 p2) : ∀ r : Nat,
      ColimPolyEqv D (colimPolyPow D p1 r) (colimPolyPow D p2 r)
  | 0 => colimPoly_refl D [colimOne D]
  | r + 1 => colimPoly_mul_congr D hp (colimPoly_pow_congr D hp r)

private theorem colimPoly_derivAux_zero (D : DirSystem) :
    ∀ (k : Nat) (p : List (ColimElem D)), ColimPolyEqv D p [] →
      ColimPolyEqv D (colimPolyDerivAux D k p) []
  | _, [], _ => colimPoly_refl D []
  | k, a :: p, hp => by
    have ha0 : ColimEqv D a (colimZero D) := hp 0
    have hmul0 : ColimEqv D (colimMul D (colimOfNat D k) a) (colimZero D) := by
      have h1 := colim_mul_congr D (colim_refl D (colimOfNat D k)) ha0
      refine colim_trans D h1 ?_
      have hsc := colimPoly_scale_coeff D (colimOfNat D k) [] 0
      exact colim_symm D hsc
    intro n
    cases n with
    | zero => exact hmul0
    | succ m => exact colimPoly_derivAux_zero D (k + 1) p (fun j => hp (j + 1)) m

private theorem colimPoly_derivAux_congr (D : DirSystem) :
    ∀ (k : Nat) (p1 p2 : List (ColimElem D)), ColimPolyEqv D p1 p2 →
      ColimPolyEqv D (colimPolyDerivAux D k p1) (colimPolyDerivAux D k p2)
  | k, [], p2, hp => colimPoly_symm D (colimPoly_derivAux_zero D k p2 (colimPoly_symm D hp))
  | k, p1, [], hp => colimPoly_derivAux_zero D k p1 hp
  | k, _ :: p1, _ :: p2, hp =>
    colimPoly_cons_congr D (colim_mul_congr D (colim_refl D (colimOfNat D k)) (hp 0))
      (colimPoly_derivAux_congr D (k + 1) p1 p2 (fun n => hp (n + 1)))

private theorem colimPoly_deriv_congr (D : DirSystem) {p1 p2 : List (ColimElem D)}
    (hp : ColimPolyEqv D p1 p2) : ColimPolyEqv D (colimPolyDeriv D p1) (colimPolyDeriv D p2) := by
  cases p1 with
  | nil =>
    cases p2 with
    | nil => exact colimPoly_refl D []
    | cons _ t2 =>
      exact colimPoly_symm D (colimPoly_derivAux_zero D 1 t2 (fun n => colim_symm D (hp (n + 1))))
  | cons _ t1 =>
    cases p2 with
    | nil => exact colimPoly_derivAux_zero D 1 t1 (fun n => hp (n + 1))
    | cons _ t2 => exact colimPoly_derivAux_congr D 1 t1 t2 (fun n => hp (n + 1))

private theorem colimInPoly_coeff (D : DirSystem) (k : D.Idx) :
    ∀ (p : List (D.Carrier k)) (n : Nat),
      ColimEqv D (colimIn D k (polyCoeff (D.ring k) p n)) (colimPolyCoeff D (colimInPoly D k p) n)
  | [], _ => colim_in_zero D k
  | c :: _, 0 => colim_refl D (colimIn D k c)
  | _ :: cs, n + 1 => colimInPoly_coeff D k cs n

private theorem colimInPoly_trans (D : DirSystem) {i k : D.Idx} (hik : D.le i k) :
    ∀ p : List (D.Carrier i),
      ColimPolyEqv D (colimInPoly D k (polyMap (D.trans hik) p)) (colimInPoly D i p)
  | [] => colimPoly_refl D []
  | c :: cs => colimPoly_cons_congr D (colim_trans_eqv D hik c) (colimInPoly_trans D hik cs)

private theorem colimInPoly_add (D : DirSystem) (k : D.Idx) :
    ∀ p q : List (D.Carrier k),
      ColimPolyEqv D (colimInPoly D k (polyAdd (D.ring k) p q))
        (colimPolyAdd D (colimInPoly D k p) (colimInPoly D k q))
  | [], q => colimPoly_refl D (colimInPoly D k q)
  | a :: p, [] => colimPoly_refl D (colimInPoly D k (a :: p))
  | a :: p, b :: q => colimPoly_cons_congr D (colim_in_add D k a b) (colimInPoly_add D k p q)

private theorem colimInPoly_scale (D : DirSystem) (k : D.Idx) (c : D.Carrier k) :
    ∀ p : List (D.Carrier k),
      ColimPolyEqv D (colimInPoly D k (polyScale (D.ring k) c p))
        (colimPolyScale D (colimIn D k c) (colimInPoly D k p))
  | [] => colimPoly_refl D []
  | a :: p => colimPoly_cons_congr D (colim_in_mul D k c a) (colimInPoly_scale D k c p)

private theorem colimInPoly_mul (D : DirSystem) (k : D.Idx) :
    ∀ p q : List (D.Carrier k),
      ColimPolyEqv D (colimInPoly D k (polyMul (D.ring k) p q))
        (colimPolyMul D (colimInPoly D k p) (colimInPoly D k q))
  | [], _ => colimPoly_refl D []
  | a :: p, q =>
    colimPoly_trans D (colimInPoly_add D k _ _)
      (colimPoly_add_congr D (colimInPoly_scale D k a q)
        (colimPoly_cons_congr D (colim_in_zero D k) (colimInPoly_mul D k p q)))

private theorem colimInPoly_pow (D : DirSystem) (k : D.Idx) (p : List (D.Carrier k)) :
    ∀ r : Nat,
      ColimPolyEqv D (colimInPoly D k (polyPow (D.ring k) p r))
        (colimPolyPow D (colimInPoly D k p) r)
  | 0 => colimPoly_cons_congr D (colim_in_one D k) (colimPoly_refl D [])
  | r + 1 =>
    colimPoly_trans D (colimInPoly_mul D k p (polyPow (D.ring k) p r))
      (colimPoly_mul_congr_right D (colimInPoly D k p) _ _ (colimInPoly_pow D k p r))

private theorem colimInPoly_derivAux (D : DirSystem) (k : D.Idx) :
    ∀ (m : Nat) (p : List (D.Carrier k)),
      ColimPolyEqv D (colimInPoly D k (polyDerivAux (D.ring k) m p))
        (colimPolyDerivAux D m (colimInPoly D k p))
  | _, [] => colimPoly_refl D []
  | m, a :: p =>
    colimPoly_cons_congr D
      (colim_trans D (colim_in_mul D k (ringOfNat (D.ring k) m) a)
        (colim_mul_congr D (colim_in_ofNat D k m) (colim_refl D (colimIn D k a))))
      (colimInPoly_derivAux D k (m + 1) p)

private theorem colimInPoly_deriv (D : DirSystem) (k : D.Idx) :
    ∀ p : List (D.Carrier k),
      ColimPolyEqv D (colimInPoly D k (polyDeriv (D.ring k) p))
        (colimPolyDeriv D (colimInPoly D k p))
  | [] => colimPoly_refl D []
  | _ :: p => colimInPoly_derivAux D k 1 p

private theorem lift_list (D : DirSystem) :
    ∀ xs : List (ColimElem D),
      ∃ (k : D.Idx) (ys : List (D.Carrier k)), ColimPolyEqv D (colimInPoly D k ys) xs
  | [] => ⟨D.i0, [], colimPoly_refl D []⟩
  | x :: xs => by
    cases lift_list D xs with
    | intro k1 hk1 =>
      cases hk1 with
      | intro ys hys =>
        let k := D.join x.idx k1
        have hxk : D.le x.idx k := D.le_join_left x.idx k1
        have h1k : D.le k1 k := D.le_join_right x.idx k1
        refine ⟨k, (D.trans hxk).toFun x.val :: polyMap (D.trans h1k) ys, ?_⟩
        exact colimPoly_cons_congr D (colim_trans_eqv D hxk x.val)
          (colimPoly_trans D (colimInPoly_trans D h1k ys) hys)

private theorem prove_part4 : Part4StandardEtaleDescent := by
  intro D f g h q r het
  cases lift_list D f with
  | intro kf hkf =>
    cases hkf with
    | intro ff hff =>
      cases lift_list D g with
      | intro kg hkg =>
        cases hkg with
        | intro gg hgg =>
          cases lift_list D h with
          | intro kh hkh =>
            cases hkh with
            | intro hh hhh =>
              cases lift_list D q with
              | intro kq hkq =>
                cases hkq with
                | intro qq hqq =>
                  let kfg := D.join kf kg
                  let khq := D.join kh kq
                  let k0 := D.join kfg khq
                  have hfk0 : D.le kf k0 := D.le_trans (D.le_join_left kf kg) (D.le_join_left kfg khq)
                  have hgk0 : D.le kg k0 := D.le_trans (D.le_join_right kf kg) (D.le_join_left kfg khq)
                  have hhk0 : D.le kh k0 := D.le_trans (D.le_join_left kh kq) (D.le_join_right kfg khq)
                  have hqk0 : D.le kq k0 := D.le_trans (D.le_join_right kh kq) (D.le_join_right kfg khq)
                  let f0 := polyMap (D.trans hfk0) ff
                  let g0 := polyMap (D.trans hgk0) gg
                  let h0 := polyMap (D.trans hhk0) hh
                  let q0 := polyMap (D.trans hqk0) qq
                  have hf0 : ColimPolyEqv D (colimInPoly D k0 f0) f :=
                    colimPoly_trans D (colimInPoly_trans D hfk0 ff) hff
                  have hg0 : ColimPolyEqv D (colimInPoly D k0 g0) g :=
                    colimPoly_trans D (colimInPoly_trans D hgk0 gg) hgg
                  have hh0 : ColimPolyEqv D (colimInPoly D k0 h0) h :=
                    colimPoly_trans D (colimInPoly_trans D hhk0 hh) hhh
                  have hq0 : ColimPolyEqv D (colimInPoly D k0 q0) q :=
                    colimPoly_trans D (colimInPoly_trans D hqk0 qq) hqq
                  let lhs0 := polyAdd (D.ring k0)
                    (polyMul (D.ring k0) (polyDeriv (D.ring k0) f0) h0)
                    (polyMul (D.ring k0) f0 q0)
                  let rhs0 := polyPow (D.ring k0) g0 r
                  have hL_eqv : ColimPolyEqv D (colimInPoly D k0 lhs0)
                      (colimPolyAdd D (colimPolyMul D (colimPolyDeriv D f) h) (colimPolyMul D f q)) :=
                    colimPoly_trans D (colimInPoly_add D k0 _ _)
                      (colimPoly_add_congr D
                        (colimPoly_trans D (colimInPoly_mul D k0 _ _)
                          (colimPoly_mul_congr D
                            (colimPoly_trans D (colimInPoly_deriv D k0 f0) (colimPoly_deriv_congr D hf0))
                            hh0))
                        (colimPoly_trans D (colimInPoly_mul D k0 _ _)
                          (colimPoly_mul_congr D hf0 hq0)))
                  have hR_eqv : ColimPolyEqv D (colimInPoly D k0 rhs0) (colimPolyPow D g r) :=
                    colimPoly_trans D (colimInPoly_pow D k0 g0 r) (colimPoly_pow_congr D hg0 r)
                  have hLR : ColimPolyEqv D (colimInPoly D k0 lhs0) (colimInPoly D k0 rhs0) :=
                    colimPoly_trans D hL_eqv (colimPoly_trans D het (colimPoly_symm D hR_eqv))
                  let L := lhs0.length + rhs0.length
                  have hcoeff_colim : ∀ i : Fin L,
                      ColimEqv D (colimIn D k0 (polyCoeff (D.ring k0) lhs0 i.1))
                                 (colimIn D k0 (polyCoeff (D.ring k0) rhs0 i.1)) :=
                    fun i => colim_trans D (colimInPoly_coeff D k0 lhs0 i.1)
                      (colim_trans D (hLR i.1) (colim_symm D (colimInPoly_coeff D k0 rhs0 i.1)))
                  cases spread_fin D L k0 (fun i => polyCoeff (D.ring k0) lhs0 i.1)
                      (fun i => polyCoeff (D.ring k0) rhs0 i.1) hcoeff_colim with
                  | intro k hk =>
                    cases hk with
                    | intro h0k hspread =>
                      let fk := polyMap (D.trans h0k) f0
                      let gk := polyMap (D.trans h0k) g0
                      let hk' := polyMap (D.trans h0k) h0
                      let qk := polyMap (D.trans h0k) q0
                      refine ⟨k, fk, gk, hk', qk, ?_,
                        colimPoly_trans D (colimInPoly_trans D h0k f0) hf0,
                        colimPoly_trans D (colimInPoly_trans D h0k g0) hg0,
                        colimPoly_trans D (colimInPoly_trans D h0k h0) hh0,
                        colimPoly_trans D (colimInPoly_trans D h0k q0) hq0⟩
                      intro n
                      have hml : polyAdd (D.ring k)
                          (polyMul (D.ring k) (polyDeriv (D.ring k) fk) hk')
                          (polyMul (D.ring k) fk qk) = polyMap (D.trans h0k) lhs0 := by
                        rw [polyMap_add, polyMap_mul, polyMap_deriv, polyMap_mul]
                      have hmr : polyPow (D.ring k) gk r = polyMap (D.trans h0k) rhs0 := by
                        rw [polyMap_pow]
                      rw [hml, hmr]
                      cases Decidable.em (n < L) with
                      | inl hlt =>
                        rw [polyMap_coeff, polyMap_coeff]
                        exact hspread ⟨n, hlt⟩
                      | inr hnlt =>
                        have hge : L ≤ n := Nat.le_of_not_lt hnlt
                        have hgeL : (polyMap (D.trans h0k) lhs0).length ≤ n := by
                          rw [polyMap_length]
                          exact Nat.le_trans (Nat.le_add_right lhs0.length rhs0.length) hge
                        have hgeR : (polyMap (D.trans h0k) rhs0).length ≤ n := by
                          rw [polyMap_length]
                          exact Nat.le_trans (Nat.le_add_left rhs0.length lhs0.length) hge
                        rw [polyCoeff_eq_zero_of_ge (D.ring k) _ n hgeL,
                            polyCoeff_eq_zero_of_ge (D.ring k) _ n hgeR]

/-- Top-level solution proving `OMA.S_mo_259423.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_259423.main :=
  ⟨prove_part1, prove_part2, prove_part3, prove_part4⟩
