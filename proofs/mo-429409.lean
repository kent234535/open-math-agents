import OMAStatements.S_mo_429409

namespace OMA_mo_429409_Proof

private def tree84 (n : Nat) : Nat × Bool × Nat :=
  match n / 12 with
  | 0 =>
    match n % 12 with
    | 0 => (6, true, 1)
    | 1 => (54, false, 9)
    | 2 => (78, false, 8)
    | 3 => (66, false, 7)
    | 4 => (58, true, 5)
    | 5 => (71, true, 11)
    | 6 => (6, false, 0)
    | 7 => (35, false, 9)
    | 8 => (31, true, 3)
    | 9 => (72, false, 4)
    | 10 => (48, false, 7)
    | _ => (24, false, 2)
  | 1 =>
    match n % 12 with
    | 0 => (5, false, 12)
    | 1 => (72, true, 4)
    | 2 => (59, true, 6)
    | 3 => (46, true, 8)
    | 4 => (33, true, 6)
    | 5 => (20, true, 11)
    | 6 => (7, true, 10)
    | 7 => (1, true, 10)
    | 8 => (53, false, 10)
    | 9 => (30, true, 4)
    | 10 => (43, true, 6)
    | _ => (43, false, 6)
  | 2 =>
    match n % 12 with
    | 0 => (6, false, 1)
    | 1 => (82, true, 10)
    | 2 => (41, false, 8)
    | 3 => (65, false, 8)
    | 4 => (47, true, 9)
    | 5 => (34, true, 11)
    | 6 => (31, false, 3)
    | 7 => (0, false, 2)
    | 8 => (2, true, 9)
    | 9 => (58, false, 5)
    | 10 => (73, false, 10)
    | _ => (42, true, 8)
  | 3 =>
    match n % 12 with
    | 0 => (25, false, 11)
    | 1 => (4, false, 6)
    | 2 => (22, false, 7)
    | 3 => (74, true, 5)
    | 4 => (61, true, 10)
    | 5 => (48, true, 7)
    | 6 => (37, false, 7)
    | 7 => (13, false, 5)
    | 8 => (9, true, 5)
    | 9 => (3, true, 8)
    | 10 => (76, false, 7)
    | _ => (68, false, 8)
  | 4 =>
    match n % 12 with
    | 0 => (44, false, 6)
    | 1 => (54, true, 9)
    | 2 => (16, false, 7)
    | 3 => (40, false, 11)
    | 4 => (75, true, 10)
    | 5 => (62, true, 9)
    | 6 => (56, false, 8)
    | 7 => (19, false, 11)
    | 8 => (23, true, 7)
    | 9 => (10, true, 8)
    | 10 => (70, false, 4)
    | _ => (74, false, 5)
  | 5 =>
    match n % 12 with
    | 0 => (50, false, 8)
    | 1 => (26, false, 9)
    | 2 => (3, false, 8)
    | 3 => (21, false, 5)
    | 4 => (45, false, 9)
    | 5 => (76, true, 7)
    | 6 => (63, true, 6)
    | 7 => (38, false, 8)
    | 8 => (14, false, 7)
    | 9 => (24, true, 2)
    | 10 => (11, true, 3)
    | _ => (75, false, 10)
  | _ =>
    match n % 12 with
    | 0 => (69, false, 3)
    | 1 => (26, true, 9)
    | 2 => (8, false, 4)
    | 3 => (15, false, 9)
    | 4 => (39, false, 6)
    | 5 => (63, false, 6)
    | 6 => (77, true, 7)
    | 7 => (57, false, 9)
    | 8 => (20, false, 11)
    | 9 => (38, true, 8)
    | 10 => (27, false, 9)
    | _ => (51, false, 12)

private def parent84 (idx : Fin 84) : Fin 84 :=
  ⟨(tree84 idx.1).1 % 84, Nat.mod_lt _ (by omega)⟩

private def bit84 (idx : Fin 84) : Bool := (tree84 idx.1).2.1

private def dist84 (idx : Fin 84) : Nat := (tree84 idx.1).2.2

private def powA {A : Type} (e : A) (op : A → A → A) (a : A) : Nat → A
  | 0 => e
  | n + 1 => op (powA e op a n) a

private lemma powA_e {A : Type} (e : A) (op : A → A → A)
    (he : ∀ a, op e a = a) (n : Nat) : powA e op e n = e := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [powA, ih, he]

private lemma powA_add {A : Type} (e : A) (op : A → A → A)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (he : ∀ a, op e a = a) (hcomm : ∀ a b, op a b = op b a)
    (a : A) (m n : Nat) : powA e op a (m + n) = op (powA e op a m) (powA e op a n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, powA]
    rw [hcomm, he]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [powA]
    rw [ih, hassoc]

private lemma powA_mul {A : Type} (e : A) (op : A → A → A)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (he : ∀ a, op e a = a) (hcomm : ∀ a b, op a b = op b a)
    (a : A) (m n : Nat) : powA e op a (m * n) = powA e op (powA e op a m) n := by
  induction n with
  | zero => simp [powA]
  | succ k ih =>
    rw [Nat.mul_succ, powA_add e op hassoc he hcomm, ih]
    rfl

private lemma powA_op {A : Type} (e : A) (op : A → A → A)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (he : ∀ a, op e a = a) (hcomm : ∀ a b, op a b = op b a)
    (a b : A) (n : Nat) : powA e op (op a b) n = op (powA e op a n) (powA e op b n) := by
  induction n with
  | zero => simp only [powA, he]
  | succ k ih =>
    simp only [powA]
    rw [ih]
    calc op (op (powA e op a k) (powA e op b k)) (op a b)
        = op (powA e op a k) (op (powA e op b k) (op a b)) := hassoc _ _ _
      _ = op (powA e op a k) (op (op (powA e op b k) a) b) := by rw [← hassoc (powA e op b k) a b]
      _ = op (powA e op a k) (op (op a (powA e op b k)) b) := by rw [hcomm (powA e op b k) a]
      _ = op (powA e op a k) (op a (op (powA e op b k) b)) := by rw [hassoc]
      _ = op (op (powA e op a k) a) (op (powA e op b k) b) := (hassoc _ _ _).symm

end OMA_mo_429409_Proof

open OMA_mo_429409_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_429409.main := by
  intro mulM detM idM negIdM powM decode84 encodeVec act84 applyWord
    pairEdge vertexStep iterStep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Explicit Hurwitz generators X, Y in SL(2, 𝔽₁₃) acting on 84 cosets
    refine ⟨(0, 12, 1, 0), (2, 2, 5, 12), ?_⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · -- Transitivity on Fin 84 via BFS spanning tree (only 83 act84 checks)
      have hstep : ∀ idx : Fin 84, idx.1 ≠ 6 →
          (if bit84 idx then act84 (0, 12, 1, 0) (parent84 idx)
           else act84 (2, 2, 5, 12) (parent84 idx)) = idx := by decide
      have hdist : ∀ idx : Fin 84, idx.1 ≠ 6 → dist84 (parent84 idx) < dist84 idx := by decide
      have hroot : ∀ idx : Fin 84, dist84 idx = 0 → idx = ⟨6, by omega⟩ := by decide
      have hreach : ∀ d : Nat, ∀ idx : Fin 84, dist84 idx ≤ d →
          ∃ w : List Bool, applyWord (0, 12, 1, 0) (2, 2, 5, 12) w ⟨6, by omega⟩ = idx := by
        intro d
        induction d with
        | zero =>
          intro idx hd
          have h0 : dist84 idx = 0 := by omega
          exact ⟨[], (hroot idx h0).symm⟩
        | succ k ih =>
          intro idx hd
          if h6 : idx.1 = 6 then
            exact ⟨[], Fin.ext h6.symm⟩
          else
            have hlt := hdist idx h6
            obtain ⟨w, hw⟩ := ih (parent84 idx) (by omega)
            refine ⟨w ++ [bit84 idx], ?_⟩
            change (w ++ [bit84 idx]).foldl
              (fun cur b => if b then act84 (0, 12, 1, 0) cur else act84 (2, 2, 5, 12) cur)
              ⟨6, by omega⟩ = idx
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hw' : w.foldl
              (fun cur b => if b then act84 (0, 12, 1, 0) cur else act84 (2, 2, 5, 12) cur)
              ⟨6, by omega⟩ = parent84 idx := hw
            rw [hw']
            exact hstep idx h6
      intro idx
      exact hreach (dist84 idx) idx (Nat.le_refl _)
    · -- Fixed-point-free action of X, Y, XY on Fin 84
      decide
    · -- Exact orbit-size relations X² = id, Y³ = id, (XY)⁷ = id on Fin 84
      decide
    · -- Non-normality of P₁₃ = Stab(±(1,0)) in PSL(2, 13)
      decide
  · -- (2) Triangulation Euler characteristic for index 84 (168 triangles, genus 2)
    decide
  · -- (3) Abelianization of Δ⁺(2,3,7) is trivial
    intro A e op hassoc hcomm he x y z hx2 hy3 hz7 hxyz
    have hpow_x2 : powA e op x 2 = e := by
      simp only [powA, he]; exact hx2
    have hpow_y3 : powA e op y 3 = e := by
      simp only [powA, he]; exact hy3
    have hpow_z7 : powA e op z 7 = e := by
      simp only [powA, he]; exact hz7
    have hpow_xyz : ∀ n, op (op (powA e op x n) (powA e op y n)) (powA e op z n) = e := by
      intro n
      have h1 := powA_op e op hassoc he hcomm (op x y) z n
      have h2 := powA_op e op hassoc he hcomm x y n
      rw [hxyz, powA_e e op he n] at h1
      rw [h2] at h1
      exact h1.symm
    have hpow_x21 : powA e op x 21 = x := by
      have : (21 : Nat) = 2 * 10 + 1 := rfl
      rw [this, powA_add e op hassoc he hcomm, powA_mul e op hassoc he hcomm,
          hpow_x2, powA_e e op he 10, he]
      simp [powA, he]
    have hpow_y21 : powA e op y 21 = e := by
      have : (21 : Nat) = 3 * 7 := rfl
      rw [this, powA_mul e op hassoc he hcomm, hpow_y3, powA_e e op he 7]
    have hpow_z21 : powA e op z 21 = e := by
      have : (21 : Nat) = 7 * 3 := rfl
      rw [this, powA_mul e op hassoc he hcomm, hpow_z7, powA_e e op he 3]
    have hx : x = e := by
      have h := hpow_xyz 21
      rw [hpow_x21, hpow_y21, hpow_z21, hcomm x e, he, hcomm x e, he] at h
      exact h
    have hpow_x28 : powA e op x 28 = e := by
      have : (28 : Nat) = 2 * 14 := rfl
      rw [this, powA_mul e op hassoc he hcomm, hpow_x2, powA_e e op he 14]
    have hpow_y28 : powA e op y 28 = y := by
      have : (28 : Nat) = 3 * 9 + 1 := rfl
      rw [this, powA_add e op hassoc he hcomm, powA_mul e op hassoc he hcomm,
          hpow_y3, powA_e e op he 9, he]
      simp [powA, he]
    have hpow_z28 : powA e op z 28 = e := by
      have : (28 : Nat) = 7 * 4 := rfl
      rw [this, powA_mul e op hassoc he hcomm, hpow_z7, powA_e e op he 4]
    have hy : y = e := by
      have h := hpow_xyz 28
      rw [hpow_x28, hpow_y28, hpow_z28, he, hcomm y e, he] at h
      exact h
    have hz : z = e := by
      rw [hx, hy, he, he] at hxyz
      exact hxyz
    exact ⟨hx, hy, hz⟩
  · -- (4) Hyperbolic area & Gauss-Bonnet: 168 triangles have area 4π, octagon angle sum = 2π
    intro pi s
    refine ⟨by omega, by omega, by omega⟩
  · -- (5a) Alternating edge-pairing involution on the octagon
    decide
  · -- (5b) Vertex-gluing permutation is a single 8-cycle
    have h8 : ∀ v : Fin 8, iterStep 8 v = v := by decide
    have hlt : ∀ (v : Fin 8) (j : Fin 8), 1 ≤ j.1 → iterStep j.1 v ≠ v := by decide
    intro v
    exact ⟨h8 v, fun k hk1 hk8 => hlt v ⟨k, hk8⟩ hk1⟩
  · -- (5c) Transitivity on all 8 vertices (all 8 identify to 1 vertex)
    have htr : ∀ v : Fin 8, ∃ k : Fin 8, iterStep k.1 ⟨0, by omega⟩ = v := by decide
    intro v
    obtain ⟨k, hk⟩ := htr v
    exact ⟨k.1, k.2, hk⟩
  · -- (5d) Combinatorial Euler characteristic V - E + F = 1 - 4 + 1 = -2 (genus 2)
    decide
