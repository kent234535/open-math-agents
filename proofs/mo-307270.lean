import OMAStatements.S_mo_307270

open OMA.S_mo_307270

namespace OMA.P_mo_307270

-- ============================================================================
-- 1. First-Principles ZMod & ZLinMap Algebra Helpers
-- ============================================================================

private theorem zmod_add_zero (M : ZMod) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem zmod_neg_add (M : ZMod) (x : M.carrier) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem zmod_neg_unique (M : ZMod) (x y : M.carrier) (h : M.add x y = M.zero) :
    y = M.neg x := by
  calc y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [zmod_neg_add]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) M.zero := by rw [h]
    _ = M.neg x := zmod_add_zero M _

private theorem zmod_neg_neg (M : ZMod) (x : M.carrier) : M.neg (M.neg x) = x :=
  (zmod_neg_unique M (M.neg x) x (zmod_neg_add M x)).symm

private theorem zmod_neg_zero (M : ZMod) : M.neg M.zero = M.zero :=
  (zmod_neg_unique M M.zero M.zero (M.zero_add M.zero)).symm

private theorem zmod_neg_add_dist (M : ZMod) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply zmod_neg_unique M (M.add x y)
  calc M.add (M.add x y) (M.add (M.neg x) (M.neg y))
      = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by
          rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x), ← M.add_assoc]
    _ = M.add M.zero M.zero := by rw [M.add_neg, M.add_neg]
    _ = M.zero := M.zero_add M.zero

private theorem zmod_sub_eq_zero (M : ZMod) (x y : M.carrier) (h : M.sub x y = M.zero) : x = y := by
  dsimp only [ZMod.sub] at h
  calc x = M.add x M.zero := (zmod_add_zero M x).symm
    _ = M.add x (M.add (M.neg y) y) := by rw [zmod_neg_add]
    _ = M.add (M.add x (M.neg y)) y := (M.add_assoc _ _ _).symm
    _ = M.add M.zero y := by rw [h]
    _ = y := M.zero_add y

private theorem zlin_map_zero {M N : ZMod} (f : ZLinMap M N) : f.toFun M.zero = N.zero := by
  have h1 : N.add (f.toFun M.zero) (f.toFun M.zero) = f.toFun M.zero := by
    rw [← f.map_add, M.zero_add]
  calc f.toFun M.zero
      = N.add (f.toFun M.zero) N.zero := (zmod_add_zero N _).symm
    _ = N.add (f.toFun M.zero) (N.add (f.toFun M.zero) (N.neg (f.toFun M.zero))) := by
          rw [N.add_neg]
    _ = N.add (N.add (f.toFun M.zero) (f.toFun M.zero)) (N.neg (f.toFun M.zero)) :=
          (N.add_assoc _ _ _).symm
    _ = N.add (f.toFun M.zero) (N.neg (f.toFun M.zero)) := by rw [h1]
    _ = N.zero := N.add_neg _

private theorem zlin_map_neg {M N : ZMod} (f : ZLinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply zmod_neg_unique N (f.toFun x)
  rw [← f.map_add, M.add_neg, zlin_map_zero]

private theorem zlin_map_sub {M N : ZMod} (f : ZLinMap M N) (x y : M.carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  dsimp only [ZMod.sub]
  rw [f.map_add, zlin_map_neg]

-- Concrete ZMods: `Int` and `IntVec k`
private def intZMod : ZMod where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := fun x => Int.add_right_neg x
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

private def intVecZMod (k : Nat) : ZMod where
  carrier := IntVec k
  zero := fun _ => 0
  add := fun u v i => u i + v i
  neg := fun u i => - u i
  smul := fun c u i => c * u i
  add_assoc := fun u v w => by funext i; exact Int.add_assoc _ _ _
  add_comm := fun u v => by funext i; exact Int.add_comm _ _
  zero_add := fun u => by funext i; exact Int.zero_add _
  add_neg := fun u => by funext i; exact Int.add_right_neg (u i)
  smul_add := fun c u v => by funext i; exact Int.mul_add _ _ _
  add_smul := fun a b u => by funext i; exact Int.add_mul _ _ _
  mul_smul := fun a b u => by funext i; exact Int.mul_assoc _ _ _
  one_smul := fun u => by funext i; exact Int.one_mul _

-- ============================================================================
-- 2. Part 1A: Takhtajan's Operator Commutator Theorem
-- ============================================================================

private theorem part1_takhtajan_commutator (M : ZMod) (N : Nambu3Alg M)
    (x y a b z : M.carrier) :
    M.sub (fundOp N x y (fundOp N a b z)) (fundOp N a b (fundOp N x y z)) =
      M.add (fundOp N (N.br x y a) b z) (fundOp N a (N.br x y b) z) := by
  have hfi := N.fi x y a b z
  dsimp only [fiDefect, fundOp] at hfi ⊢
  have heq : N.br x y (N.br a b z) =
      M.add (N.br (N.br x y a) b z) (M.add (N.br a (N.br x y b) z) (N.br a b (N.br x y z))) :=
    zmod_sub_eq_zero M _ _ hfi
  dsimp only [ZMod.sub]
  rw [heq, ← M.add_assoc (N.br (N.br x y a) b z), M.add_assoc, M.add_neg, zmod_add_zero]

-- ============================================================================
-- 3. Part 1B: Canonical 4D Euclidean Nambu-Lie Algebra A_4
-- ============================================================================

private theorem det3_add_1 (a1 a2 b c : IntVec 3) :
    det3 (fun i => a1 i + a2 i) b c = det3 a1 b c + det3 a2 b c := by
  dsimp only [det3]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega

private theorem det3_smul_1 (k : Int) (a b c : IntVec 3) :
    det3 (fun i => k * a i) b c = k * det3 a b c := by
  dsimp only [det3]
  symm
  rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]

private theorem det3_skew_12 (a b c : IntVec 3) :
    det3 b a c = - det3 a b c := by
  dsimp only [det3]
  have h1 : ∀ u v w : Int, u * (v * w) = v * (u * w) := fun u v w => Int.mul_left_comm u v w
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
      h1 (b ⟨0, by omega⟩) (a ⟨1, by omega⟩),
      h1 (b ⟨0, by omega⟩) (a ⟨2, by omega⟩),
      h1 (b ⟨1, by omega⟩) (a ⟨0, by omega⟩),
      h1 (b ⟨1, by omega⟩) (a ⟨2, by omega⟩),
      h1 (b ⟨2, by omega⟩) (a ⟨0, by omega⟩),
      h1 (b ⟨2, by omega⟩) (a ⟨1, by omega⟩)]
  omega

private theorem det3_skew_23 (a b c : IntVec 3) :
    det3 a c b = - det3 a b c := by
  dsimp only [det3]
  rw [Int.mul_comm (c ⟨1, by omega⟩), Int.mul_comm (c ⟨2, by omega⟩),
      Int.mul_comm (c ⟨0, by omega⟩), Int.mul_comm (c ⟨2, by omega⟩),
      Int.mul_comm (c ⟨0, by omega⟩), Int.mul_comm (c ⟨1, by omega⟩),
      Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  omega

private theorem drop4_add (idx : Fin 4) (u v : IntVec 4) :
    drop4 idx (fun i => u i + v i) = fun j => drop4 idx u j + drop4 idx v j := by
  funext j
  rcases idx with ⟨i, hi⟩
  rcases j with ⟨k, hk⟩
  match i, k with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
  | _ + 4, _ | _, _ + 3 => omega

private theorem drop4_smul (idx : Fin 4) (c : Int) (u : IntVec 4) :
    drop4 idx (fun i => c * u i) = fun j => c * drop4 idx u j := by
  funext j
  rcases idx with ⟨i, hi⟩
  rcases j with ⟨k, hk⟩
  match i, k with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
  | _ + 4, _ | _, _ + 3 => omega

private theorem nambuA4_add_1 (u1 u2 v w : IntVec 4) :
    nambuA4 (fun i => u1 i + u2 i) v w = fun i => nambuA4 u1 v w i + nambuA4 u2 v w i := by
  funext ⟨k, hk⟩
  match k with
  | 0 | 2 => simp only [nambuA4]; rw [drop4_add, det3_add_1]
  | 1 | 3 => simp only [nambuA4]; rw [drop4_add, det3_add_1]; omega
  | _ + 4 => omega

private theorem nambuA4_smul_1 (c : Int) (u v w : IntVec 4) :
    nambuA4 (fun i => c * u i) v w = fun i => c * nambuA4 u v w i := by
  funext ⟨k, hk⟩
  match k with
  | 0 | 2 => simp only [nambuA4]; rw [drop4_smul, det3_smul_1]
  | 1 | 3 => simp only [nambuA4]; rw [drop4_smul, det3_smul_1]; exact (Int.mul_neg _ _).symm
  | _ + 4 => omega

private theorem nambuA4_skew_12 (u v w : IntVec 4) :
    nambuA4 v u w = fun i => - nambuA4 u v w i := by
  funext ⟨k, hk⟩
  dsimp only [nambuA4]
  rw [det3_skew_12]
  match k with
  | 0 | 2 => rfl
  | 1 | 3 => rfl
  | _ + 4 => omega

private theorem nambuA4_skew_23 (u v w : IntVec 4) :
    nambuA4 u w v = fun i => - nambuA4 u v w i := by
  funext ⟨k, hk⟩
  dsimp only [nambuA4]
  rw [det3_skew_23]
  match k with
  | 0 | 2 => rfl
  | 1 | 3 => rfl
  | _ + 4 => omega

private theorem nambuA4_add_2 (u v1 v2 w : IntVec 4) :
    nambuA4 u (fun i => v1 i + v2 i) w = fun i => nambuA4 u v1 w i + nambuA4 u v2 w i := by
  have h1 := nambuA4_skew_12 (fun i => v1 i + v2 i) u w
  have h2 := nambuA4_add_1 v1 v2 u w
  have h3 := nambuA4_skew_12 v1 u w
  have h4 := nambuA4_skew_12 v2 u w
  funext i
  have := congrFun h1 i; have := congrFun h2 i; have := congrFun h3 i; have := congrFun h4 i
  omega

private theorem nambuA4_smul_2 (c : Int) (u v w : IntVec 4) :
    nambuA4 u (fun i => c * v i) w = fun i => c * nambuA4 u v w i := by
  have h1 := nambuA4_skew_12 (fun i => c * v i) u w
  have h2 := nambuA4_smul_1 c v u w
  have h3 := nambuA4_skew_12 v u w
  funext i
  have e1 := congrFun h1 i; have e2 := congrFun h2 i; have e3 := congrFun h3 i
  rw [e1, e2, e3, Int.mul_neg]

private theorem nambuA4_add_3 (u v w1 w2 : IntVec 4) :
    nambuA4 u v (fun i => w1 i + w2 i) = fun i => nambuA4 u v w1 i + nambuA4 u v w2 i := by
  have h1 := nambuA4_skew_23 u (fun i => w1 i + w2 i) v
  have h2 := nambuA4_add_2 u w1 w2 v
  have h3 := nambuA4_skew_23 u w1 v
  have h4 := nambuA4_skew_23 u w2 v
  funext i
  have := congrFun h1 i; have := congrFun h2 i; have := congrFun h3 i; have := congrFun h4 i
  omega

private theorem nambuA4_smul_3 (c : Int) (u v w : IntVec 4) :
    nambuA4 u v (fun i => c * w i) = fun i => c * nambuA4 u v w i := by
  have h1 := nambuA4_skew_23 u (fun i => c * w i) v
  have h2 := nambuA4_smul_2 c u w v
  have h3 := nambuA4_skew_23 u w v
  funext i
  have e1 := congrFun h1 i; have e2 := congrFun h2 i; have e3 := congrFun h3 i
  rw [e1, e2, e3, Int.mul_neg]

private theorem fin4_forall (P : Fin 4 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) :
    ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega

private theorem vec4_expand (v : IntVec 4) :
    v = (fun i => v ⟨0, by omega⟩ * stdBasis ⟨0, by omega⟩ i +
          (v ⟨1, by omega⟩ * stdBasis ⟨1, by omega⟩ i +
            (v ⟨2, by omega⟩ * stdBasis ⟨2, by omega⟩ i +
              v ⟨3, by omega⟩ * stdBasis ⟨3, by omega⟩ i))) := by
  funext ⟨k, hk⟩
  dsimp only [stdBasis]
  match k with
  | 0 | 1 | 2 | 3 => simp
  | _ + 4 => omega

private theorem linear_vec4_zero (F : IntVec 4 → IntVec 4)
    (hadd : ∀ u v : IntVec 4, F (fun i => u i + v i) = fun i => F u i + F v i)
    (hsmul : ∀ (c : Int) (u : IntVec 4), F (fun i => c * u i) = fun i => c * F u i)
    (hbasis : ∀ i : Fin 4, F (stdBasis i) = (intVecZMod 4).zero) :
    ∀ v : IntVec 4, F v = (intVecZMod 4).zero := by
  intro v
  rw [vec4_expand v, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul,
      hbasis ⟨0, by omega⟩, hbasis ⟨1, by omega⟩, hbasis ⟨2, by omega⟩, hbasis ⟨3, by omega⟩]
  funext k; dsimp only [intVecZMod]; omega

private theorem fiA4_skew_xy (x y a b c : IntVec 4) :
    fiDefect (intVecZMod 4) nambuA4 y x a b c =
      (intVecZMod 4).neg (fiDefect (intVecZMod 4) nambuA4 x y a b c) := by
  funext k
  dsimp only [fiDefect, ZMod.sub, intVecZMod]
  have h0 := congrFun (nambuA4_skew_12 x y (nambuA4 a b c)) k
  have h1 : nambuA4 (nambuA4 y x a) b c k = - nambuA4 (nambuA4 x y a) b c k := by
    rw [nambuA4_skew_12 x y a]
    have hs := congrFun (nambuA4_smul_1 (-1) (nambuA4 x y a) b c) k
    have hneg : (fun i => - nambuA4 x y a i) = (fun i => (-1) * nambuA4 x y a i) := by
      funext i; omega
    rw [hneg, hs]; omega
  have h2 : nambuA4 a (nambuA4 y x b) c k = - nambuA4 a (nambuA4 x y b) c k := by
    rw [nambuA4_skew_12 x y b]
    have hs := congrFun (nambuA4_smul_2 (-1) a (nambuA4 x y b) c) k
    have hneg : (fun i => - nambuA4 x y b i) = (fun i => (-1) * nambuA4 x y b i) := by
      funext i; omega
    rw [hneg, hs]; omega
  have h3 : nambuA4 a b (nambuA4 y x c) k = - nambuA4 a b (nambuA4 x y c) k := by
    rw [nambuA4_skew_12 x y c]
    have hs := congrFun (nambuA4_smul_3 (-1) a b (nambuA4 x y c)) k
    have hneg : (fun i => - nambuA4 x y c i) = (fun i => (-1) * nambuA4 x y c i) := by
      funext i; omega
    rw [hneg, hs]; omega
  rw [h0, h1, h2, h3]; omega

private theorem fiA4_skew_ab (x y a b c : IntVec 4) :
    fiDefect (intVecZMod 4) nambuA4 x y b a c =
      (intVecZMod 4).neg (fiDefect (intVecZMod 4) nambuA4 x y a b c) := by
  funext k
  dsimp only [fiDefect, ZMod.sub, intVecZMod]
  have h0 : nambuA4 x y (nambuA4 b a c) k = - nambuA4 x y (nambuA4 a b c) k := by
    rw [nambuA4_skew_12 a b c]
    have hs := congrFun (nambuA4_smul_3 (-1) x y (nambuA4 a b c)) k
    have hneg : (fun i => - nambuA4 a b c i) = (fun i => (-1) * nambuA4 a b c i) := by
      funext i; omega
    rw [hneg, hs]; omega
  have h1 := congrFun (nambuA4_skew_12 a (nambuA4 x y b) c) k
  have h2 := congrFun (nambuA4_skew_12 (nambuA4 x y a) b c) k
  have h3 := congrFun (nambuA4_skew_12 a b (nambuA4 x y c)) k
  rw [h0, h1, h2, h3]; omega

private theorem fiA4_skew_bc (x y a b c : IntVec 4) :
    fiDefect (intVecZMod 4) nambuA4 x y a c b =
      (intVecZMod 4).neg (fiDefect (intVecZMod 4) nambuA4 x y a b c) := by
  funext k
  dsimp only [fiDefect, ZMod.sub, intVecZMod]
  have h0 : nambuA4 x y (nambuA4 a c b) k = - nambuA4 x y (nambuA4 a b c) k := by
    rw [nambuA4_skew_23 a b c]
    have hs := congrFun (nambuA4_smul_3 (-1) x y (nambuA4 a b c)) k
    have hneg : (fun i => - nambuA4 a b c i) = (fun i => (-1) * nambuA4 a b c i) := by
      funext i; omega
    rw [hneg, hs]; omega
  have h1 := congrFun (nambuA4_skew_23 (nambuA4 x y a) b c) k
  have h2 := congrFun (nambuA4_skew_23 a b (nambuA4 x y c)) k
  have h3 := congrFun (nambuA4_skew_23 a (nambuA4 x y b) c) k
  rw [h0, h1, h2, h3]; omega

private theorem fiA4_basis_ordered (i j p q r : Fin 4)
    (hij : i.val < j.val) (hpq : p.val < q.val) (hqr : q.val < r.val) :
    fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) (stdBasis p) (stdBasis q) (stdBasis r) =
      (intVecZMod 4).zero := by
  have hall : ∀ (i j : Fin 4), i.val < j.val →
      ∀ (p q r : Fin 4), p.val < q.val → q.val < r.val →
        ∀ k : Fin 4, fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) (stdBasis p) (stdBasis q) (stdBasis r) k = 0 := by
    refine fin4_forall (fun i => ∀ j, i.val < j.val → ∀ p q r, p.val < q.val → q.val < r.val →
      ∀ k, fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) (stdBasis p) (stdBasis q) (stdBasis r) k = 0) ?_ ?_ ?_ ?_ <;>
    · refine fin4_forall (fun j => _ < j.val → ∀ p q r, p.val < q.val → q.val < r.val →
        ∀ k, fiDefect (intVecZMod 4) nambuA4 (stdBasis _) (stdBasis j) (stdBasis p) (stdBasis q) (stdBasis r) k = 0) ?_ ?_ ?_ ?_ <;>
      · intro hij'
        first
        | exact absurd hij' (by decide)
        | refine fin4_forall (fun p => ∀ q r, p.val < q.val → q.val < r.val →
            ∀ k, fiDefect (intVecZMod 4) nambuA4 (stdBasis _) (stdBasis _) (stdBasis p) (stdBasis q) (stdBasis r) k = 0) ?_ ?_ ?_ ?_ <;>
          · refine fin4_forall (fun q => ∀ r, _ < q.val → q.val < r.val →
              ∀ k, fiDefect (intVecZMod 4) nambuA4 (stdBasis _) (stdBasis _) (stdBasis _) (stdBasis q) (stdBasis r) k = 0) ?_ ?_ ?_ ?_ <;>
            · refine fin4_forall (fun r => _ → _ < r.val →
                ∀ k, fiDefect (intVecZMod 4) nambuA4 (stdBasis _) (stdBasis _) (stdBasis _) (stdBasis _) (stdBasis r) k = 0) ?_ ?_ ?_ ?_ <;>
              · intro hpq' hqr'
                first
                | exact absurd hpq' (by decide)
                | exact absurd hqr' (by decide)
                | refine fin4_forall (fun k =>
                    fiDefect (intVecZMod 4) nambuA4 (stdBasis _) (stdBasis _) (stdBasis _) (stdBasis _) (stdBasis _) k = 0) ?_ ?_ ?_ ?_ <;> rfl
  funext k
  exact hall i j hij p q r hpq hqr k

private theorem fiA4_basis (i j p q r : Fin 4) :
    fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) (stdBasis p) (stdBasis q) (stdBasis r) =
      (intVecZMod 4).zero := by
  have hneg0 : ∀ v : IntVec 4, v = (intVecZMod 4).zero → (intVecZMod 4).neg v = (intVecZMod 4).zero :=
    fun v hv => by rw [hv]; exact zmod_neg_zero (intVecZMod 4)
  have hself : ∀ v : IntVec 4, v = (intVecZMod 4).neg v → v = (intVecZMod 4).zero := by
    intro v hv; funext k; have := congrFun hv k; dsimp only [intVecZMod] at this ⊢; omega
  have step_pqr : ∀ (i' j' : Fin 4), i'.val < j'.val →
      ∀ (a b c : Fin 4),
        fiDefect (intVecZMod 4) nambuA4 (stdBasis i') (stdBasis j') (stdBasis a) (stdBasis b) (stdBasis c) =
          (intVecZMod 4).zero := by
    intro i' j' hij' a b c
    have hsort2 : ∀ x y z : Fin 4, x.val < y.val →
        fiDefect (intVecZMod 4) nambuA4 (stdBasis i') (stdBasis j') (stdBasis x) (stdBasis y) (stdBasis z) =
          (intVecZMod 4).zero := by
      intro x y z hxy
      by_cases hyz : y.val < z.val
      · exact fiA4_basis_ordered i' j' x y z hij' hxy hyz
      · by_cases heq : y = z
        · subst heq; exact hself _ (fiA4_skew_bc _ _ _ _ _)
        · have hzy : z.val < y.val := by have : y.val ≠ z.val := fun h => heq (Fin.ext h); omega
          rw [fiA4_skew_bc]
          apply hneg0
          by_cases hxz : x.val < z.val
          · exact fiA4_basis_ordered i' j' x z y hij' hxz hzy
          · by_cases heq' : x = z
            · subst heq'; exact hself _ (fiA4_skew_ab _ _ _ _ _)
            · have hzx : z.val < x.val := by have : x.val ≠ z.val := fun h => heq' (Fin.ext h); omega
              rw [fiA4_skew_ab]
              exact hneg0 _ (fiA4_basis_ordered i' j' z x y hij' hzx hxy)
    by_cases hab : a.val < b.val
    · exact hsort2 a b c hab
    · by_cases heq : a = b
      · subst heq; exact hself _ (fiA4_skew_ab _ _ _ _ _)
      · have hba : b.val < a.val := by have : a.val ≠ b.val := fun h => heq (Fin.ext h); omega
        rw [fiA4_skew_ab]
        exact hneg0 _ (hsort2 b a c hba)
  by_cases hij : i.val < j.val
  · exact step_pqr i j hij p q r
  · by_cases heq : i = j
    · subst heq; exact hself _ (fiA4_skew_xy _ _ _ _ _)
    · have hji : j.val < i.val := by have : i.val ≠ j.val := fun h => heq (Fin.ext h); omega
      rw [fiA4_skew_xy]
      exact hneg0 _ (step_pqr j i hji p q r)

private theorem nambuA4_fi (x y a b c : IntVec 4) :
    fiDefect (intVecZMod 4) nambuA4 x y a b c = (intVecZMod 4).zero := by
  have h5 : ∀ (i j p q : Fin 4) (c' : IntVec 4),
      fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) (stdBasis p) (stdBasis q) c' =
        (intVecZMod 4).zero := fun i j p q =>
    linear_vec4_zero _
      (fun u v => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_add_3, nambuA4_add_3, nambuA4_add_3, nambuA4_add_3, nambuA4_add_3, nambuA4_add_3]
        dsimp only; omega)
      (fun s u => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_smul_3, nambuA4_smul_3, nambuA4_smul_3, nambuA4_smul_3, nambuA4_smul_3, nambuA4_smul_3]
        dsimp only; rw [Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_add])
      (fun r => fiA4_basis i j p q r)
  have h4 : ∀ (i j p : Fin 4) (b' c' : IntVec 4),
      fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) (stdBasis p) b' c' =
        (intVecZMod 4).zero := fun i j p b' c' =>
    linear_vec4_zero (fun v => fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) (stdBasis p) v c')
      (fun u v => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_add_2, nambuA4_add_3, nambuA4_add_2, nambuA4_add_3, nambuA4_add_2, nambuA4_add_2]
        dsimp only; omega)
      (fun s u => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_smul_2, nambuA4_smul_3, nambuA4_smul_2, nambuA4_smul_3, nambuA4_smul_2, nambuA4_smul_2]
        dsimp only; rw [Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_add])
      (fun q => h5 i j p q c') b'
  have h3 : ∀ (i j : Fin 4) (a' b' c' : IntVec 4),
      fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) a' b' c' =
        (intVecZMod 4).zero := fun i j a' b' c' =>
    linear_vec4_zero (fun v => fiDefect (intVecZMod 4) nambuA4 (stdBasis i) (stdBasis j) v b' c')
      (fun u v => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_add_1, nambuA4_add_3, nambuA4_add_3, nambuA4_add_1, nambuA4_add_1, nambuA4_add_1]
        dsimp only; omega)
      (fun s u => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_smul_1, nambuA4_smul_3, nambuA4_smul_3, nambuA4_smul_1, nambuA4_smul_1, nambuA4_smul_1]
        dsimp only; rw [Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_add])
      (fun p => h4 i j p b' c') a'
  have h2 : ∀ (i : Fin 4) (y' a' b' c' : IntVec 4),
      fiDefect (intVecZMod 4) nambuA4 (stdBasis i) y' a' b' c' =
        (intVecZMod 4).zero := fun i y' a' b' c' =>
    linear_vec4_zero (fun v => fiDefect (intVecZMod 4) nambuA4 (stdBasis i) v a' b' c')
      (fun u v => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_add_2, nambuA4_add_2, nambuA4_add_1, nambuA4_add_2, nambuA4_add_2, nambuA4_add_2, nambuA4_add_3]
        dsimp only; omega)
      (fun s u => by
        funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
        rw [nambuA4_smul_2, nambuA4_smul_2, nambuA4_smul_1, nambuA4_smul_2, nambuA4_smul_2, nambuA4_smul_2, nambuA4_smul_3]
        dsimp only; rw [Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_add])
      (fun j => h3 i j a' b' c') y'
  exact linear_vec4_zero (fun v => fiDefect (intVecZMod 4) nambuA4 v y a b c)
    (fun u v => by
      funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
      rw [nambuA4_add_1, nambuA4_add_1, nambuA4_add_1, nambuA4_add_1, nambuA4_add_2, nambuA4_add_1, nambuA4_add_3]
      dsimp only; omega)
    (fun s u => by
      funext k; dsimp only [fiDefect, ZMod.sub, intVecZMod]
      rw [nambuA4_smul_1, nambuA4_smul_1, nambuA4_smul_1, nambuA4_smul_1, nambuA4_smul_2, nambuA4_smul_1, nambuA4_smul_3]
      dsimp only; rw [Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_add])
    (fun i => h2 i y a b c) x

private def mkNambuA4 : Nambu3Alg (intVecZMod 4) where
  br := nambuA4
  br_add_1 := nambuA4_add_1
  br_smul_1 := nambuA4_smul_1
  br_skew_12 := nambuA4_skew_12
  br_skew_23 := nambuA4_skew_23
  fi := nambuA4_fi

private theorem part1_nambuA4 :
    ∃ (M : ZMod) (N : Nambu3Alg M) (e : M.carrier → IntVec 4),
      (∀ x y, e x = e y → x = y) ∧
      (∀ v : IntVec 4, ∃ x, e x = v) ∧
      (∀ u v w, e (N.br u v w) = nambuA4 (e u) (e v) (e w)) ∧
      nambuA4 (stdBasis ⟨0, by omega⟩) (stdBasis ⟨1, by omega⟩) (stdBasis ⟨2, by omega⟩) ≠
        fun _ => 0 := by
  refine ⟨intVecZMod 4, mkNambuA4, id, fun _ _ h => h, fun v => ⟨v, rfl⟩, fun _ _ _ => rfl, ?_⟩
  intro h
  have h3 := congrFun h ⟨3, by omega⟩
  exact absurd h3 (by decide)

-- ============================================================================
-- 4. Part 2: General Homotopy Nambu Central-Perturbation Theorem
-- ============================================================================

private theorem nambu_br_add_2 {M : ZMod} (N : Nambu3Alg M) (x y1 y2 z : M.carrier) :
    N.br x (M.add y1 y2) z = M.add (N.br x y1 z) (N.br x y2 z) := by
  rw [← zmod_neg_neg M (N.br x (M.add y1 y2) z), ← N.br_skew_12, N.br_add_1,
      zmod_neg_add_dist, N.br_skew_12 x y1 z, N.br_skew_12 x y2 z, zmod_neg_neg, zmod_neg_neg]

private theorem nambu_br_add_3 {M : ZMod} (N : Nambu3Alg M) (x y z1 z2 : M.carrier) :
    N.br x y (M.add z1 z2) = M.add (N.br x y z1) (N.br x y z2) := by
  rw [← zmod_neg_neg M (N.br x y (M.add z1 z2)), ← N.br_skew_23, nambu_br_add_2,
      zmod_neg_add_dist, N.br_skew_23 x y z1, N.br_skew_23 x y z2, zmod_neg_neg, zmod_neg_neg]

private theorem part2_homotopy_deformation
    (M : ZMod) (N : Nambu3Alg M) (V1 : ZMod) (d : ZLinMap V1 M)
    (η : M.carrier → M.carrier → M.carrier → V1.carrier)
    (hcent : ∀ x y u, N.br x y (d.toFun u) = M.zero)
    (hη_add : ∀ x1 x2 y z, η (M.add x1 x2) y z = V1.add (η x1 y z) (η x2 y z))
    (hη_smul : ∀ c x y z, η (M.smul c x) y z = V1.smul c (η x y z))
    (hη_s12 : ∀ x y z, η y x z = V1.neg (η x y z))
    (hη_s23 : ∀ x y z, η x z y = V1.neg (η x y z)) :
    ∃ H : HomotopyNambu3Alg M V1,
      H.d = d ∧
      (∀ x y z, H.l3 x y z = M.add (N.br x y z) (d.toFun (η x y z))) := by
  have hcent2 : ∀ x u z, N.br x (d.toFun u) z = M.zero := fun x u z => by
    rw [← zmod_neg_neg M (N.br x (d.toFun u) z), ← N.br_skew_23, hcent, zmod_neg_zero]
  have hcent1 : ∀ u y z, N.br (d.toFun u) y z = M.zero := fun u y z => by
    rw [← zmod_neg_neg M (N.br (d.toFun u) y z), ← N.br_skew_12, hcent2, zmod_neg_zero]
  let l3 : M.carrier → M.carrier → M.carrier → M.carrier :=
    fun x y z => M.add (N.br x y z) (d.toFun (η x y z))
  let l5 : M.carrier → M.carrier → M.carrier → M.carrier → M.carrier → V1.carrier :=
    fun x y a b c =>
      V1.sub (η x y (l3 a b c))
        (V1.add (η (l3 x y a) b c) (V1.add (η a (l3 x y b) c) (η a b (l3 x y c))))
  refine ⟨{
    d := d
    l3 := l3
    l5 := l5
    l3_add_1 := fun x1 x2 y z => by
      dsimp only [l3]
      rw [N.br_add_1, hη_add, d.map_add, M.add_assoc, ← M.add_assoc (N.br x2 y z),
          M.add_comm (N.br x2 y z) (d.toFun (η x1 y z)), M.add_assoc (d.toFun (η x1 y z)), ← M.add_assoc]
    l3_smul_1 := fun c x y z => by
      dsimp only [l3]
      rw [N.br_smul_1, hη_smul, d.map_smul, M.smul_add]
    l3_skew_12 := fun x y z => by
      dsimp only [l3]
      rw [N.br_skew_12, hη_s12, zlin_map_neg, zmod_neg_add_dist]
    l3_skew_23 := fun x y z => by
      dsimp only [l3]
      rw [N.br_skew_23, hη_s23, zlin_map_neg, zmod_neg_add_dist]
    hfi := fun x y a b c => by
      have hterm0 : l3 x y (l3 a b c) = M.add (N.br x y (N.br a b c)) (d.toFun (η x y (l3 a b c))) := by
        dsimp only [l3]; rw [nambu_br_add_3, hcent, zmod_add_zero]
      have hterm1 : l3 (l3 x y a) b c = M.add (N.br (N.br x y a) b c) (d.toFun (η (l3 x y a) b c)) := by
        dsimp only [l3]; rw [N.br_add_1, hcent1, zmod_add_zero]
      have hterm2 : l3 a (l3 x y b) c = M.add (N.br a (N.br x y b) c) (d.toFun (η a (l3 x y b) c)) := by
        dsimp only [l3]; rw [nambu_br_add_2, hcent2, zmod_add_zero]
      have hterm3 : l3 a b (l3 x y c) = M.add (N.br a b (N.br x y c)) (d.toFun (η a b (l3 x y c))) := by
        dsimp only [l3]; rw [nambu_br_add_3, hcent, zmod_add_zero]
      have hsum4 : ∀ u1 v1 u2 v2 : M.carrier,
          M.add (M.add u1 v1) (M.add u2 v2) = M.add (M.add u1 u2) (M.add v1 v2) := fun u1 v1 u2 v2 => by
        rw [M.add_assoc, ← M.add_assoc v1, M.add_comm v1 u2, M.add_assoc u2, ← M.add_assoc]
      have hsub_add : ∀ u1 v1 u2 v2 : M.carrier,
          M.sub (M.add u1 v1) (M.add u2 v2) = M.add (M.sub u1 u2) (M.sub v1 v2) := fun u1 v1 u2 v2 => by
        dsimp only [ZMod.sub]; rw [zmod_neg_add_dist, hsum4]
      dsimp only [fiDefect, l5]
      rw [hterm0, hterm1, hterm2, hterm3,
          hsum4 (N.br a (N.br x y b) c),
          hsum4 (N.br (N.br x y a) b c),
          hsub_add]
      have hfi0 : M.sub (N.br x y (N.br a b c))
          (M.add (N.br (N.br x y a) b c) (M.add (N.br a (N.br x y b) c) (N.br a b (N.br x y c)))) =
          M.zero := N.fi x y a b c
      rw [hfi0, M.zero_add, zlin_map_sub, d.map_add, d.map_add]
  }, rfl, fun _ _ _ => rfl⟩

-- ============================================================================
-- 5. Part 3: Explicit Genuinely Non-Strict Homotopy Nambu Witness
-- ============================================================================

private def zeroNambu3 (M : ZMod) : Nambu3Alg M where
  br := fun _ _ _ => M.zero
  br_add_1 := fun _ _ _ _ => (M.zero_add M.zero).symm
  br_smul_1 := fun c _ _ _ => by
    have h1 : M.add (M.smul c M.zero) (M.smul c M.zero) = M.smul c M.zero := by
      rw [← M.smul_add, M.zero_add]
    symm
    calc M.smul c M.zero
        = M.add (M.smul c M.zero) M.zero := (zmod_add_zero M _).symm
      _ = M.add (M.smul c M.zero) (M.add (M.smul c M.zero) (M.neg (M.smul c M.zero))) := by rw [M.add_neg]
      _ = M.add (M.add (M.smul c M.zero) (M.smul c M.zero)) (M.neg (M.smul c M.zero)) := (M.add_assoc _ _ _).symm
      _ = M.add (M.smul c M.zero) (M.neg (M.smul c M.zero)) := by rw [h1]
      _ = M.zero := M.add_neg _
  br_skew_12 := fun _ _ _ => (zmod_neg_zero M).symm
  br_skew_23 := fun _ _ _ => (zmod_neg_zero M).symm
  fi := fun _ _ _ _ _ => by
    dsimp only [fiDefect, ZMod.sub]
    rw [M.zero_add M.zero, M.zero_add M.zero, zmod_neg_zero, M.zero_add]

private def incl24 : ZLinMap (intVecZMod 2) (intVecZMod 4) where
  toFun := fun u i =>
    match i.val with
    | 0 => u ⟨0, by omega⟩
    | 1 => u ⟨1, by omega⟩
    | _ => 0
  map_add := fun u v => by
    funext ⟨k, hk⟩; dsimp only [intVecZMod]
    match k with
    | 0 | 1 => rfl
    | 2 | 3 => rfl
    | _ + 4 => omega
  map_smul := fun c u => by
    funext ⟨k, hk⟩; dsimp only [intVecZMod]
    match k with
    | 0 | 1 => rfl
    | 2 | 3 => exact (Int.mul_zero c).symm
    | _ + 4 => omega

private def etaNonStrict (u v w : IntVec 4) : IntVec 2 := fun i =>
  match i.val with
  | 0 => det3 (drop4 ⟨3, by omega⟩ u) (drop4 ⟨3, by omega⟩ v) (drop4 ⟨3, by omega⟩ w)
  | _ => det3 (drop4 ⟨2, by omega⟩ u) (drop4 ⟨2, by omega⟩ v) (drop4 ⟨2, by omega⟩ w)

private theorem part3_nonstrict_witness :
    ∃ (V0 V1 : ZMod) (H : HomotopyNambu3Alg V0 V1),
      (∀ u1 u2, H.d.toFun u1 = H.d.toFun u2 → u1 = u2) ∧
      (∃ v, ∀ u, H.d.toFun u ≠ v) ∧
      (∃ x y a b c, fiDefect V0 H.l3 x y a b c ≠ V0.zero) := by
  have hη_add : ∀ x1 x2 y z : IntVec 4,
      etaNonStrict (fun i => x1 i + x2 i) y z = fun i => etaNonStrict x1 y z i + etaNonStrict x2 y z i := by
    intro x1 x2 y z
    funext ⟨k, hk⟩
    match k with
    | 0 => simp only [etaNonStrict]; rw [drop4_add, det3_add_1]
    | 1 => simp only [etaNonStrict]; rw [drop4_add, det3_add_1]
    | _ + 2 => omega
  have hη_smul : ∀ (c : Int) (x y z : IntVec 4),
      etaNonStrict (fun i => c * x i) y z = fun i => c * etaNonStrict x y z i := by
    intro c x y z
    funext ⟨k, hk⟩
    match k with
    | 0 => simp only [etaNonStrict]; rw [drop4_smul, det3_smul_1]
    | 1 => simp only [etaNonStrict]; rw [drop4_smul, det3_smul_1]
    | _ + 2 => omega
  have hη_s12 : ∀ x y z : IntVec 4,
      etaNonStrict y x z = fun i => - etaNonStrict x y z i := by
    intro x y z
    funext ⟨k, hk⟩
    match k with
    | 0 => exact det3_skew_12 _ _ _
    | 1 => exact det3_skew_12 _ _ _
    | _ + 2 => omega
  have hη_s23 : ∀ x y z : IntVec 4,
      etaNonStrict x z y = fun i => - etaNonStrict x y z i := by
    intro x y z
    funext ⟨k, hk⟩
    match k with
    | 0 => exact det3_skew_23 _ _ _
    | 1 => exact det3_skew_23 _ _ _
    | _ + 2 => omega
  have hres := part2_homotopy_deformation (intVecZMod 4) (zeroNambu3 (intVecZMod 4))
    (intVecZMod 2) incl24 etaNonStrict (fun _ _ _ => rfl) hη_add hη_smul hη_s12 hη_s23
  rcases hres with ⟨H, hd, hl3⟩
  refine ⟨intVecZMod 4, intVecZMod 2, H, ?_, ?_, ?_⟩
  · -- Injectivity of H.d = incl24
    intro u1 u2 heq
    rw [hd] at heq
    funext ⟨k, hk⟩
    match k with
    | 0 => exact congrFun heq ⟨0, by omega⟩
    | 1 => exact congrFun heq ⟨1, by omega⟩
    | _ + 2 => omega
  · -- Non-trivial cokernel: `stdBasis 2` is not in the image of `incl24`
    refine ⟨stdBasis ⟨2, by omega⟩, fun u heq => ?_⟩
    rw [hd] at heq
    have h2 := congrFun heq ⟨2, by omega⟩
    dsimp only [incl24, stdBasis] at h2
    simp at h2
  · -- Strictly violates Takhtajan's Fundamental Identity at `(e0, e1; e0, e2, e3)`
    let e0 : (intVecZMod 4).carrier := stdBasis ⟨0, by omega⟩
    let e1 : (intVecZMod 4).carrier := stdBasis ⟨1, by omega⟩
    let e2 : (intVecZMod 4).carrier := stdBasis ⟨2, by omega⟩
    let e3 : (intVecZMod 4).carrier := stdBasis ⟨3, by omega⟩
    refine ⟨e0, e1, e0, e2, e3, fun hzero => ?_⟩
    have hl3' : ∀ x y z, H.l3 x y z = incl24.toFun (etaNonStrict x y z) := fun x y z => by
      rw [hl3 x y z]; exact (intVecZMod 4).zero_add _
    dsimp only [fiDefect] at hzero
    rw [hl3', hl3', hl3', hl3', hl3', hl3', hl3', hl3'] at hzero
    have hval := congrFun hzero ⟨0, by omega⟩
    exact absurd hval (by decide)

-- ============================================================================
-- 6. Part 4: Strong Homotopy Lie (2-Term L_infty) / String Lie 2-Algebra
-- ============================================================================

private theorem cross3_add_1 (a1 a2 b : IntVec 3) :
    cross3 (fun i => a1 i + a2 i) b = fun i => cross3 a1 b i + cross3 a2 b i := by
  funext ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 => simp only [cross3]; rw [Int.add_mul, Int.add_mul]; omega
  | _ + 3 => omega

private theorem cross3_smul_1 (c : Int) (a b : IntVec 3) :
    cross3 (fun i => c * a i) b = fun i => c * cross3 a b i := by
  funext ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 => simp only [cross3]; symm; rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
  | _ + 3 => omega

private theorem cross3_skew (a b : IntVec 3) :
    cross3 b a = fun i => - cross3 a b i := by
  funext ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 => simp only [cross3]; rw [Int.mul_comm (b _), Int.mul_comm (b _)]; omega
  | _ + 3 => omega

private theorem cross3_add_2 (a b1 b2 : IntVec 3) :
    cross3 a (fun i => b1 i + b2 i) = fun i => cross3 a b1 i + cross3 a b2 i := by
  funext ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 => simp only [cross3]; rw [Int.mul_add, Int.mul_add]; omega
  | _ + 3 => omega

private theorem cross3_smul_2 (c : Int) (a b : IntVec 3) :
    cross3 a (fun i => c * b i) = fun i => c * cross3 a b i := by
  funext ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 => simp only [cross3]; symm; rw [Int.mul_sub, Int.mul_left_comm c (a _), Int.mul_left_comm c (a _)]
  | _ + 3 => omega

private theorem det3_add_2 (a b1 b2 c : IntVec 3) :
    det3 a (fun i => b1 i + b2 i) c = det3 a b1 c + det3 a b2 c := by
  have h1 := det3_skew_12 (fun i => b1 i + b2 i) a c
  have h2 := det3_add_1 b1 b2 a c
  have h3 := det3_skew_12 b1 a c
  have h4 := det3_skew_12 b2 a c
  omega

private theorem det3_smul_2 (k : Int) (a b c : IntVec 3) :
    det3 a (fun i => k * b i) c = k * det3 a b c := by
  have h1 := det3_skew_12 (fun i => k * b i) a c
  have h2 := det3_smul_1 k b a c
  have h3 := det3_skew_12 b a c
  rw [h1, h2, h3, Int.mul_neg]

private theorem det3_add_3 (a b c1 c2 : IntVec 3) :
    det3 a b (fun i => c1 i + c2 i) = det3 a b c1 + det3 a b c2 := by
  have h1 := det3_skew_23 a (fun i => c1 i + c2 i) b
  have h2 := det3_add_2 a c1 c2 b
  have h3 := det3_skew_23 a c1 b
  have h4 := det3_skew_23 a c2 b
  omega

private theorem det3_smul_3 (k : Int) (a b c : IntVec 3) :
    det3 a b (fun i => k * c i) = k * det3 a b c := by
  have h1 := det3_skew_23 a (fun i => k * c i) b
  have h2 := det3_smul_2 k a c b
  have h3 := det3_skew_23 a c b
  rw [h1, h2, h3, Int.mul_neg]

private theorem fin3_forall (P : Fin 3 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) :
    ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private theorem vec3_expand (v : IntVec 3) :
    v = (fun i => v ⟨0, by omega⟩ * stdBasis ⟨0, by omega⟩ i +
          (v ⟨1, by omega⟩ * stdBasis ⟨1, by omega⟩ i +
            v ⟨2, by omega⟩ * stdBasis ⟨2, by omega⟩ i)) := by
  funext ⟨k, hk⟩
  dsimp only [stdBasis]
  match k with
  | 0 | 1 | 2 => simp
  | _ + 3 => omega

private theorem linear_vec3_zero_vec (F : IntVec 3 → IntVec 3)
    (hadd : ∀ u v : IntVec 3, F (fun i => u i + v i) = fun i => F u i + F v i)
    (hsmul : ∀ (c : Int) (u : IntVec 3), F (fun i => c * u i) = fun i => c * F u i)
    (hbasis : ∀ i : Fin 3, F (stdBasis i) = (intVecZMod 3).zero) :
    ∀ v : IntVec 3, F v = (intVecZMod 3).zero := by
  intro v
  rw [vec3_expand v, hadd, hadd, hsmul, hsmul, hsmul,
      hbasis ⟨0, by omega⟩, hbasis ⟨1, by omega⟩, hbasis ⟨2, by omega⟩]
  funext k; dsimp only [intVecZMod]; omega

private theorem linear_vec3_zero_int (F : IntVec 3 → Int)
    (hadd : ∀ u v : IntVec 3, F (fun i => u i + v i) = F u + F v)
    (hsmul : ∀ (c : Int) (u : IntVec 3), F (fun i => c * u i) = c * F u)
    (hbasis : ∀ i : Fin 3, F (stdBasis i) = 0) :
    ∀ v : IntVec 3, F v = 0 := by
  intro v
  rw [vec3_expand v, hadd, hadd, hsmul, hsmul, hsmul,
      hbasis ⟨0, by omega⟩, hbasis ⟨1, by omega⟩, hbasis ⟨2, by omega⟩]
  omega

private theorem cross3_jacobi (x y z : IntVec 3) :
    (intVecZMod 3).add (cross3 x (cross3 y z))
      ((intVecZMod 3).add (cross3 y (cross3 z x)) (cross3 z (cross3 x y))) =
      (intVecZMod 3).zero := by
  have hbasis : ∀ i j k : Fin 3,
      (intVecZMod 3).add (cross3 (stdBasis i) (cross3 (stdBasis j) (stdBasis k)))
        ((intVecZMod 3).add (cross3 (stdBasis j) (cross3 (stdBasis k) (stdBasis i)))
          (cross3 (stdBasis k) (cross3 (stdBasis i) (stdBasis j)))) = (intVecZMod 3).zero := by
    intro i j k; funext r
    revert i j k r
    refine fin3_forall (fun i => ∀ j k r,
      (intVecZMod 3).add (cross3 (stdBasis i) (cross3 (stdBasis j) (stdBasis k)))
        ((intVecZMod 3).add (cross3 (stdBasis j) (cross3 (stdBasis k) (stdBasis i)))
          (cross3 (stdBasis k) (cross3 (stdBasis i) (stdBasis j)))) r = 0) ?_ ?_ ?_ <;>
    · refine fin3_forall (fun j => ∀ k r,
        (intVecZMod 3).add (cross3 (stdBasis _) (cross3 (stdBasis j) (stdBasis k)))
          ((intVecZMod 3).add (cross3 (stdBasis j) (cross3 (stdBasis k) (stdBasis _)))
            (cross3 (stdBasis k) (cross3 (stdBasis _) (stdBasis j)))) r = 0) ?_ ?_ ?_ <;>
      · refine fin3_forall (fun k => ∀ r,
          (intVecZMod 3).add (cross3 (stdBasis _) (cross3 (stdBasis _) (stdBasis k)))
            ((intVecZMod 3).add (cross3 (stdBasis _) (cross3 (stdBasis k) (stdBasis _)))
              (cross3 (stdBasis k) (cross3 (stdBasis _) (stdBasis _)))) r = 0) ?_ ?_ ?_ <;>
        · refine fin3_forall (fun r =>
            (intVecZMod 3).add (cross3 (stdBasis _) (cross3 (stdBasis _) (stdBasis _)))
              ((intVecZMod 3).add (cross3 (stdBasis _) (cross3 (stdBasis _) (stdBasis _)))
                (cross3 (stdBasis _) (cross3 (stdBasis _) (stdBasis _)))) r = 0) ?_ ?_ ?_ <;> rfl
  have h3 : ∀ (i j : Fin 3) (z' : IntVec 3),
      (intVecZMod 3).add (cross3 (stdBasis i) (cross3 (stdBasis j) z'))
        ((intVecZMod 3).add (cross3 (stdBasis j) (cross3 z' (stdBasis i)))
          (cross3 z' (cross3 (stdBasis i) (stdBasis j)))) = (intVecZMod 3).zero := fun i j =>
    linear_vec3_zero_vec _
      (fun u v => by
        funext r; dsimp only [intVecZMod]
        rw [cross3_add_2, cross3_add_2, cross3_add_1, cross3_add_2, cross3_add_1]
        dsimp only; omega)
      (fun c u => by
        funext r; dsimp only [intVecZMod]
        rw [cross3_smul_2, cross3_smul_2, cross3_smul_1, cross3_smul_2, cross3_smul_1,
            Int.mul_add, Int.mul_add])
      (fun k => hbasis i j k)
  have h2 : ∀ (i : Fin 3) (y' z' : IntVec 3),
      (intVecZMod 3).add (cross3 (stdBasis i) (cross3 y' z'))
        ((intVecZMod 3).add (cross3 y' (cross3 z' (stdBasis i)))
          (cross3 z' (cross3 (stdBasis i) y'))) = (intVecZMod 3).zero := fun i y' z' =>
    linear_vec3_zero_vec (fun v => (intVecZMod 3).add (cross3 (stdBasis i) (cross3 v z'))
        ((intVecZMod 3).add (cross3 v (cross3 z' (stdBasis i))) (cross3 z' (cross3 (stdBasis i) v))))
      (fun u v => by
        funext r; dsimp only [intVecZMod]
        rw [cross3_add_1, cross3_add_2, cross3_add_1, cross3_add_2, cross3_add_2]
        dsimp only; omega)
      (fun c u => by
        funext r; dsimp only [intVecZMod]
        rw [cross3_smul_1, cross3_smul_2, cross3_smul_1, cross3_smul_2, cross3_smul_2,
            Int.mul_add, Int.mul_add])
      (fun j => h3 i j z') y'
  exact linear_vec3_zero_vec (fun v => (intVecZMod 3).add (cross3 v (cross3 y z))
      ((intVecZMod 3).add (cross3 y (cross3 z v)) (cross3 z (cross3 v y))))
    (fun u v => by
      funext r; dsimp only [intVecZMod]
      rw [cross3_add_1, cross3_add_2, cross3_add_2, cross3_add_1, cross3_add_2]
      dsimp only; omega)
    (fun c u => by
      funext r; dsimp only [intVecZMod]
      rw [cross3_smul_1, cross3_smul_2, cross3_smul_2, cross3_smul_1, cross3_smul_2,
          Int.mul_add, Int.mul_add])
    (fun i => h2 i y z) x

private def ce3Expr (x0 x1 x2 x3 : IntVec 3) : Int :=
  (det3 (cross3 x0 x1) x2 x3 + (- det3 (cross3 x0 x2) x1 x3)) +
  ((det3 (cross3 x0 x3) x1 x2 + det3 (cross3 x1 x2) x0 x3) +
   ((- det3 (cross3 x1 x3) x0 x2) + det3 (cross3 x2 x3) x0 x1))

private theorem ce3Expr_zero (x0 x1 x2 x3 : IntVec 3) : ce3Expr x0 x1 x2 x3 = 0 := by
  have hbasis : ∀ i j k l : Fin 3,
      ce3Expr (stdBasis i) (stdBasis j) (stdBasis k) (stdBasis l) = 0 := by
    refine fin3_forall (fun i => ∀ j k l, ce3Expr (stdBasis i) (stdBasis j) (stdBasis k) (stdBasis l) = 0) ?_ ?_ ?_ <;>
    · refine fin3_forall (fun j => ∀ k l, ce3Expr (stdBasis _) (stdBasis j) (stdBasis k) (stdBasis l) = 0) ?_ ?_ ?_ <;>
      · refine fin3_forall (fun k => ∀ l, ce3Expr (stdBasis _) (stdBasis _) (stdBasis k) (stdBasis l) = 0) ?_ ?_ ?_ <;>
        · refine fin3_forall (fun l => ce3Expr (stdBasis _) (stdBasis _) (stdBasis _) (stdBasis l) = 0) ?_ ?_ ?_ <;> rfl
  have h4 : ∀ (i j k : Fin 3) (v3 : IntVec 3),
      ce3Expr (stdBasis i) (stdBasis j) (stdBasis k) v3 = 0 := fun i j k =>
    linear_vec3_zero_int _
      (fun u v => by
        dsimp only [ce3Expr]
        rw [det3_add_3, det3_add_3, cross3_add_2, det3_add_1, det3_add_3,
            cross3_add_2, det3_add_1, cross3_add_2, det3_add_1]; omega)
      (fun c u => by
        dsimp only [ce3Expr]
        rw [det3_smul_3, det3_smul_3, cross3_smul_2, det3_smul_1, det3_smul_3,
            cross3_smul_2, det3_smul_1, cross3_smul_2, det3_smul_1,
            Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg])
      (fun l => hbasis i j k l)
  have h3 : ∀ (i j : Fin 3) (v2 v3 : IntVec 3),
      ce3Expr (stdBasis i) (stdBasis j) v2 v3 = 0 := fun i j v2 v3 =>
    linear_vec3_zero_int (fun v => ce3Expr (stdBasis i) (stdBasis j) v v3)
      (fun u v => by
        dsimp only [ce3Expr]
        rw [det3_add_2, cross3_add_2, det3_add_1, det3_add_3, cross3_add_2,
            det3_add_1, det3_add_3, cross3_add_1, det3_add_1]; omega)
      (fun c u => by
        dsimp only [ce3Expr]
        rw [det3_smul_2, cross3_smul_2, det3_smul_1, det3_smul_3, cross3_smul_2,
            det3_smul_1, det3_smul_3, cross3_smul_1, det3_smul_1,
            Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg])
      (fun k => h4 i j k v3) v2
  have h2 : ∀ (i : Fin 3) (v1 v2 v3 : IntVec 3),
      ce3Expr (stdBasis i) v1 v2 v3 = 0 := fun i v1 v2 v3 =>
    linear_vec3_zero_int (fun v => ce3Expr (stdBasis i) v v2 v3)
      (fun u v => by
        dsimp only [ce3Expr]
        rw [cross3_add_2, det3_add_1, det3_add_2, det3_add_2, cross3_add_1,
            det3_add_1, cross3_add_1, det3_add_1, det3_add_3]; omega)
      (fun c u => by
        dsimp only [ce3Expr]
        rw [cross3_smul_2, det3_smul_1, det3_smul_2, det3_smul_2, cross3_smul_1,
            det3_smul_1, cross3_smul_1, det3_smul_1, det3_smul_3,
            Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg])
      (fun j => h3 i j v2 v3) v1
  exact linear_vec3_zero_int (fun v => ce3Expr v x1 x2 x3)
    (fun u v => by
      dsimp only [ce3Expr]
      rw [cross3_add_1, det3_add_1, cross3_add_1, det3_add_1, cross3_add_1,
          det3_add_1, det3_add_2, det3_add_2, det3_add_2]; omega)
    (fun c u => by
      dsimp only [ce3Expr]
      rw [cross3_smul_1, det3_smul_1, cross3_smul_1, det3_smul_1, cross3_smul_1,
          det3_smul_1, det3_smul_2, det3_smul_2, det3_smul_2,
          Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg])
    (fun i => h2 i x1 x2 x3) x0

private def zeroLinMap : ZLinMap intZMod (intVecZMod 3) where
  toFun := fun _ => (intVecZMod 3).zero
  map_add := fun _ _ => rfl
  map_smul := fun c _ => by funext i; dsimp only [intVecZMod]; exact (Int.mul_zero c).symm

private def mkStringLie2 : StrongHomotopyLie2Alg (intVecZMod 3) intZMod where
  d := zeroLinMap
  l2 := cross3
  l3 := det3
  l2_add_1 := cross3_add_1
  l2_smul_1 := cross3_smul_1
  l2_skew := cross3_skew
  l3_add_1 := det3_add_1
  l3_smul_1 := det3_smul_1
  l3_skew_12 := det3_skew_12
  l3_skew_23 := det3_skew_23
  hjac := cross3_jacobi
  l_infty_4 := ce3Expr_zero

private theorem part4_string_lie2 :
    ∃ (L0 L1 : ZMod) (L : StrongHomotopyLie2Alg L0 L1)
      (e0 : L0.carrier → IntVec 3) (e1 : L1.carrier → Int),
      (∀ x y, e0 x = e0 y → x = y) ∧
      (∀ v : IntVec 3, ∃ x, e0 x = v) ∧
      (∀ x y, e0 (L.l2 x y) = cross3 (e0 x) (e0 y)) ∧
      (∀ x y z, e1 (L.l3 x y z) = det3 (e0 x) (e0 y) (e0 z)) ∧
      det3 (stdBasis ⟨0, by omega⟩) (stdBasis ⟨1, by omega⟩) (stdBasis ⟨2, by omega⟩) = 1 :=
  ⟨intVecZMod 3, intZMod, mkStringLie2, id, id,
   fun _ _ h => h, fun v => ⟨v, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩

end OMA.P_mo_307270

theorem OMA.solution : type_of% @OMA.S_mo_307270.main :=
  ⟨OMA.P_mo_307270.part1_takhtajan_commutator,
   OMA.P_mo_307270.part1_nambuA4,
   OMA.P_mo_307270.part2_homotopy_deformation,
   OMA.P_mo_307270.part3_nonstrict_witness,
   OMA.P_mo_307270.part4_string_lie2⟩
