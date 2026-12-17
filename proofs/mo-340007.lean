import OMAStatements.S_mo_340007
import Mathlib.Logic.Basic

namespace OMA.P_mo_340007

open OMA.S_mo_340007

/-! ### Elementary Arithmetic & Strong Induction -/

private theorem strong_ind (P : Nat → Prop)
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have aux : ∀ k n, n < k → P n := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      exact h n (fun m hm => ih m (by omega))
  intro n
  exact aux (n + 1) n (by omega)

private theorem int_mul_pos_of_pos {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 :=
  Int.mul_pos ha hb

private theorem int_mul_nonneg_of_nonneg {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 :=
  Int.mul_nonneg ha hb

private theorem int_eq_zero_of_mul_eq_zero_right {a b : Int} (hb : b > 0) (h : a * b = 0) :
    a = 0 := by
  if ha : a > 0 then
    have := int_mul_pos_of_pos ha hb; omega
  else if ha2 : a < 0 then
    have hna : -a > 0 := by omega
    have hpos := int_mul_pos_of_pos hna hb
    have : (-a) * b = -(a * b) := Int.neg_mul a b
    omega
  else
    omega

private theorem int_mul_eq_one_of_pos {a b : Int} (ha : a > 0) (h : a * b = 1) :
    a = 1 ∧ b = 1 := by
  have hb : b > 0 := by
    if h1 : b ≤ 0 then
      have hnb : -b ≥ 0 := by omega
      have hnn := int_mul_nonneg_of_nonneg (by omega : a ≥ 0) hnb
      have : a * (-b) = -(a * b) := Int.mul_neg a b
      omega
    else
      omega
  have ha1 : a = 1 := by
    if h2 : a ≥ 2 then
      have hge : (a - 2) * b ≥ 0 := int_mul_nonneg_of_nonneg (by omega) (by omega)
      have hexp : (a - 2) * b = a * b - 2 * b := Int.sub_mul a 2 b
      omega
    else
      omega
  subst ha1
  exact ⟨rfl, by omega⟩

private theorem int_mul_cancel_left_pos {g x y : Int} (hg : g > 0) (h : g * x = g * y) :
    x = y := by
  have hsub : (x - y) * g = 0 := by
    rw [Int.sub_mul, Int.mul_comm x g, Int.mul_comm y g]
    omega
  have := int_eq_zero_of_mul_eq_zero_right hg hsub
  omega

private theorem int_dvd_add {d x y : Int} (hx : d ∣ x) (hy : d ∣ y) : d ∣ (x + y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, by rw [Int.mul_add]⟩

private theorem int_dvd_mul_left {d x : Int} (c : Int) (hx : d ∣ x) : d ∣ (c * x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨c * a, by rw [Int.mul_left_comm]⟩

private theorem nat_eq_one_of_int_dvd_one {k : Nat} (hk : k > 0) (h : (k : Int) ∣ 1) : k = 1 := by
  rcases h with ⟨c, hc⟩
  have h1 : (k : Int) * c = 1 := hc.symm
  have ⟨hk1, _⟩ := int_mul_eq_one_of_pos (by omega : (k : Int) > 0) h1
  omega

private theorem natAbs_sq_int (x : Int) : ((x.natAbs : Int) * (x.natAbs : Int)) = x * x := by
  if hx : x ≥ 0 then
    have h : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hx
    rw [h]
  else
    have h : (x.natAbs : Int) = -x := by
      have := Int.ofNat_natAbs_of_nonpos (by omega : x ≤ 0)
      omega
    rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-! ### Part 1 Helpers: Matrix Algebra & SL_2(Z) -/

private theorem matMul_assoc (A B C : Mat2Z) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A with | mk a1 a2 a3 a4 =>
  cases B with | mk b1 b2 b3 b4 =>
  cases C with | mk c1 c2 c3 c4 =>
  dsimp [matMul]
  have h1 : (a1 * b1 + a2 * b3) * c1 + (a1 * b2 + a2 * b4) * c3 =
      a1 * (b1 * c1 + b2 * c3) + a2 * (b3 * c1 + b4 * c3) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  have h2 : (a1 * b1 + a2 * b3) * c2 + (a1 * b2 + a2 * b4) * c4 =
      a1 * (b1 * c2 + b2 * c4) + a2 * (b3 * c2 + b4 * c4) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  have h3 : (a3 * b1 + a4 * b3) * c1 + (a3 * b2 + a4 * b4) * c3 =
      a3 * (b1 * c1 + b2 * c3) + a4 * (b3 * c1 + b4 * c3) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  have h4 : (a3 * b1 + a4 * b3) * c2 + (a3 * b2 + a4 * b4) * c4 =
      a3 * (b1 * c2 + b2 * c4) + a4 * (b3 * c2 + b4 * c4) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  rw [h1, h2, h3, h4]

private theorem matDet_mul (A B : Mat2Z) : matDet (matMul A B) = matDet A * matDet B := by
  cases A with | mk a1 a2 a3 a4 =>
  cases B with | mk b1 b2 b3 b4 =>
  dsimp [matDet, matMul]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have p1 : a1 * b1 * (a3 * b2) = a1 * b2 * (a3 * b1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b1 a3 b2,
        Int.mul_comm b1 b2, ← Int.mul_left_comm b2 a3 b1]
  have p2 : a2 * b3 * (a4 * b4) = a2 * b4 * (a4 * b3) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b3 a4 b4,
        Int.mul_comm b3 b4, ← Int.mul_left_comm b4 a4 b3]
  have p3 : a1 * b1 * (a4 * b4) = a1 * a4 * (b1 * b4) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b1 a4 b4]
  have p4 : a2 * b3 * (a3 * b2) = a2 * a3 * (b2 * b3) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b3 a3 b2, Int.mul_comm b3 b2]
  have p5 : a1 * b2 * (a4 * b3) = a1 * a4 * (b2 * b3) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b2 a4 b3]
  have p6 : a2 * b4 * (a3 * b1) = a2 * a3 * (b1 * b4) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b4 a3 b1, Int.mul_comm b4 b1]
  omega

private theorem sl2_inv_mul_left (g : SL2Z) (M : Mat2Z) :
    matMul g.invMat (matMul g.mat M) = M := by
  rw [← matMul_assoc]
  cases g with | mk gmat hdet =>
  cases gmat with | mk a b c d =>
  cases M with | mk m1 m2 m3 m4 =>
  dsimp [SL2Z.invMat, matMul, matDet] at hdet ⊢
  have h1 : d * a + -b * c = 1 := by
    rw [Int.mul_comm d a, Int.neg_mul]; omega
  have h2 : d * b + -b * d = 0 := by
    rw [Int.mul_comm d b, Int.neg_mul]; omega
  have h3 : -c * a + a * c = 0 := by
    rw [Int.neg_mul, Int.mul_comm c a]; omega
  have h4 : -c * b + a * d = 1 := by
    rw [Int.neg_mul, Int.mul_comm c b]; omega
  rw [h1, h2, h3, h4]
  have e1 : 1 * m1 + 0 * m3 = m1 := by omega
  have e2 : 1 * m2 + 0 * m4 = m2 := by omega
  have e3 : 0 * m1 + 1 * m3 = m3 := by omega
  have e4 : 0 * m2 + 1 * m4 = m4 := by omega
  rw [e1, e2, e3, e4]

private theorem isPrimitive_sl2_mul (g : SL2Z) (M : Mat2Z) (hM : IsPrimitive M) :
    IsPrimitive (matMul g.mat M) := by
  intro k hk ha hb hc hd
  have hback : M = matMul g.invMat (matMul g.mat M) := (sl2_inv_mul_left g M).symm
  have hda : (k : Int) ∣ M.a := by
    rw [hback]; exact int_dvd_add (int_dvd_mul_left _ ha) (int_dvd_mul_left _ hc)
  have hdb : (k : Int) ∣ M.b := by
    rw [hback]; exact int_dvd_add (int_dvd_mul_left _ hb) (int_dvd_mul_left _ hd)
  have hdc : (k : Int) ∣ M.c := by
    rw [hback]; exact int_dvd_add (int_dvd_mul_left _ ha) (int_dvd_mul_left _ hc)
  have hdd : (k : Int) ∣ M.d := by
    rw [hback]; exact int_dvd_add (int_dvd_mul_left _ hb) (int_dvd_mul_left _ hd)
  exact hM k hk hda hdb hdc hdd

/-! ### Part 1: Bezout's Identity & Hermite Normal Form -/

private theorem bezout_nat :
    ∀ s a b : Nat, a + b = s → a + b > 0 →
      ∃ g : Nat, g > 0 ∧ (g ∣ a) ∧ (g ∣ b) ∧
        ∃ u v : Int, u * (a : Int) + v * (b : Int) = (g : Int) := by
  refine strong_ind (fun s => ∀ a b : Nat, a + b = s → a + b > 0 →
      ∃ g : Nat, g > 0 ∧ (g ∣ a) ∧ (g ∣ b) ∧
        ∃ u v : Int, u * (a : Int) + v * (b : Int) = (g : Int)) ?_
  intro s ih a b hs hpos
  if ha : a = 0 then
    subst ha
    refine ⟨b, by omega, ⟨0, by omega⟩, ⟨1, by omega⟩, 0, 1, by omega⟩
  else if hb : b = 0 then
    subst hb
    refine ⟨a, by omega, ⟨1, by omega⟩, ⟨0, by omega⟩, 1, 0, by omega⟩
  else if hle : b ≤ a then
    have hlt : (a - b) + b < s := by omega
    rcases ih ((a - b) + b) hlt (a - b) b rfl (by omega) with
      ⟨g, hg, hd1, hd2, u, v, huv⟩
    have hda : g ∣ a := by
      rcases hd1 with ⟨q1, hq1⟩
      rcases hd2 with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      rw [Nat.mul_add]
      omega
    refine ⟨g, hg, hda, hd2, u, v - u, ?_⟩
    have hcast : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by omega
    rw [hcast, Int.mul_sub] at huv
    rw [Int.sub_mul]
    omega
  else
    have hlt : a + (b - a) < s := by omega
    rcases ih (a + (b - a)) hlt a (b - a) rfl (by omega) with
      ⟨g, hg, hd1, hd2, u, v, huv⟩
    have hdb : g ∣ b := by
      rcases hd1 with ⟨q1, hq1⟩
      rcases hd2 with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      rw [Nat.mul_add]
      omega
    refine ⟨g, hg, hd1, hdb, u - v, v, ?_⟩
    have hcast : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
    rw [hcast, Int.mul_sub] at huv
    rw [Int.sub_mul]
    omega

private theorem bezout_int (x y : Int) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ g : Nat, g > 0 ∧ ((g : Int) ∣ x) ∧ ((g : Int) ∣ y) ∧
      ∃ u v : Int, u * x + v * y = (g : Int) := by
  have hpos : x.natAbs + y.natAbs > 0 := by
    rcases hxy with hx | hy <;> omega
  rcases bezout_nat (x.natAbs + y.natAbs) x.natAbs y.natAbs rfl hpos with
    ⟨g, hg, ⟨qx, hqx⟩, ⟨qy, hqy⟩, u, v, huv⟩
  let u' : Int := if x ≥ 0 then u else -u
  let v' : Int := if y ≥ 0 then v else -v
  have hux : u' * x = u * (x.natAbs : Int) := by
    dsimp [u']
    if hx : x ≥ 0 then
      rw [if_pos hx, Int.natAbs_of_nonneg hx]
    else
      rw [if_neg hx]
      have hna : (x.natAbs : Int) = -x := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : x ≤ 0); omega
      rw [hna, Int.neg_mul, Int.mul_neg]
  have hvy : v' * y = v * (y.natAbs : Int) := by
    dsimp [v']
    if hy : y ≥ 0 then
      rw [if_pos hy, Int.natAbs_of_nonneg hy]
    else
      rw [if_neg hy]
      have hna : (y.natAbs : Int) = -y := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : y ≤ 0); omega
      rw [hna, Int.neg_mul, Int.mul_neg]
  have hdx : (g : Int) ∣ x := by
    if hx : x ≥ 0 then
      refine ⟨(qx : Int), ?_⟩
      have hna : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hx
      have hq' : (x.natAbs : Int) = (g : Int) * (qx : Int) := by
        rw [hqx]; exact Int.natCast_mul g qx
      omega
    else
      refine ⟨-(qx : Int), ?_⟩
      have hna : (x.natAbs : Int) = -x := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : x ≤ 0); omega
      have hq' : (x.natAbs : Int) = (g : Int) * (qx : Int) := by
        rw [hqx]; exact Int.natCast_mul g qx
      rw [Int.mul_neg]; omega
  have hdy : (g : Int) ∣ y := by
    if hy : y ≥ 0 then
      refine ⟨(qy : Int), ?_⟩
      have hna : (y.natAbs : Int) = y := Int.natAbs_of_nonneg hy
      have hq' : (y.natAbs : Int) = (g : Int) * (qy : Int) := by
        rw [hqy]; exact Int.natCast_mul g qy
      omega
    else
      refine ⟨-(qy : Int), ?_⟩
      have hna : (y.natAbs : Int) = -y := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : y ≤ 0); omega
      have hq' : (y.natAbs : Int) = (g : Int) * (qy : Int) := by
        rw [hqy]; exact Int.natCast_mul g qy
      rw [Int.mul_neg]; omega
  exact ⟨g, hg, hdx, hdy, u', v', by rw [hux, hvy]; exact huv⟩

private theorem hnf_exists (n : Nat) (hn : n ≥ 1) (M : Mat2Z) (hM : IsPrimDet n M) :
    ∃ H : Mat2Z, IsHNF n H ∧ SL2ZEquiv M H := by
  have hne : M.a ≠ 0 ∨ M.c ≠ 0 := by
    if ha : M.a = 0 then
      if hc : M.c = 0 then
        have hd := hM.1
        dsimp [matDet] at hd
        rw [ha, hc] at hd
        omega
      else
        exact Or.inr hc
    else
      exact Or.inl ha
  rcases bezout_int M.a M.c hne with ⟨g, hg, ⟨a', ha'⟩, ⟨c', hc'⟩, u, v, huv⟩
  have hdetS : u * a' + v * c' = 1 := by
    apply int_mul_cancel_left_pos (by omega : (g : Int) > 0)
    have : (g : Int) * (u * a' + v * c') = u * ((g : Int) * a') + v * ((g : Int) * c') := by
      rw [Int.mul_add, Int.mul_left_comm (g : Int) u a', Int.mul_left_comm (g : Int) v c']
    rw [this, ← ha', ← hc', huv]
    omega
  let S : SL2Z :=
    { mat := ⟨u, v, -c', a'⟩
      det_eq_one := by
        dsimp [matDet]
        rw [Int.mul_neg]
        omega }
  let M1 : Mat2Z := matMul S.mat M
  have hM1a : M1.a = (g : Int) := huv
  have hM1c : M1.c = 0 := by
    dsimp [M1, S, matMul]
    rw [ha', hc', Int.neg_mul]
    have : c' * ((g : Int) * a') = a' * ((g : Int) * c') := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm c' (g : Int),
          Int.mul_assoc (g : Int) c' a', Int.mul_comm c' a',
          ← Int.mul_assoc (g : Int) a' c', Int.mul_comm (g : Int) a']
    omega
  have hM1det : matDet M1 = (n : Int) := by
    rw [matDet_mul, S.det_eq_one, hM.1]
    omega
  have hM1d_pos : M1.d > 0 := by
    have hd : M1.a * M1.d = (n : Int) := by
      dsimp [matDet] at hM1det
      rw [hM1c] at hM1det
      omega
    if hle : M1.d ≤ 0 then
      have hnn := int_mul_nonneg_of_nonneg (by omega : (g : Int) ≥ 0) (by omega : -M1.d ≥ 0)
      rw [Int.mul_neg, ← hM1a] at hnn
      omega
    else
      omega
  let q : Int := Int.ediv M1.b M1.d
  let r : Int := Int.emod M1.b M1.d
  have hqr : M1.d * q + r = M1.b := Int.mul_ediv_add_emod M1.b M1.d
  have hr0 : 0 ≤ r := Int.emod_nonneg M1.b (by omega)
  have hrd : r < M1.d := Int.emod_lt_of_pos M1.b hM1d_pos
  let T : SL2Z :=
    { mat := ⟨1, -q, 0, 1⟩
      det_eq_one := by dsimp [matDet]; omega }
  let G : SL2Z :=
    { mat := matMul T.mat S.mat
      det_eq_one := by rw [matDet_mul, T.det_eq_one, S.det_eq_one]; rfl }
  let H : Mat2Z := matMul G.mat M
  have hH_eq : H = matMul T.mat M1 := by
    dsimp [H, G, M1]
    exact matMul_assoc T.mat S.mat M
  have hHa : H.a = (g : Int) := by
    rw [hH_eq]; dsimp [T, matMul]; rw [hM1a, hM1c]; omega
  have hHb : H.b = r := by
    rw [hH_eq]; dsimp [T, matMul]; rw [Int.neg_mul, Int.mul_comm q M1.d]; omega
  have hHc : H.c = 0 := by
    rw [hH_eq]; dsimp [T, matMul]; rw [hM1c]; omega
  have hHd : H.d = M1.d := by
    rw [hH_eq]; dsimp [T, matMul]; omega
  have hHdet : matDet H = (n : Int) := by
    rw [matDet_mul, G.det_eq_one, hM.1]; omega
  have hHprim : IsPrimitive H := isPrimitive_sl2_mul G M hM.2
  refine ⟨H, ⟨⟨hHdet, hHprim⟩, hHc, by omega, by omega, by omega, by omega⟩, ⟨G, rfl⟩⟩

private theorem hnf_unique (n : Nat) (H1 H2 : Mat2Z)
    (h1 : IsHNF n H1) (h2 : IsHNF n H2) (heq : SL2ZEquiv H1 H2) : H1 = H2 := by
  rcases heq with ⟨g, hg⟩
  have h1c : H1.c = 0 := h1.2.1
  have h1a : H1.a > 0 := h1.2.2.1
  have h1d : H1.d > 0 := h1.2.2.2.1
  have h1b0 : 0 ≤ H1.b := h1.2.2.2.2.1
  have h1bd : H1.b < H1.d := h1.2.2.2.2.2
  have h2c : H2.c = 0 := h2.2.1
  have h2a : H2.a > 0 := h2.2.2.1
  have h2b0 : 0 ≤ H2.b := h2.2.2.2.2.1
  have h2bd : H2.b < H2.d := h2.2.2.2.2.2
  have hca : (matMul g.mat H1).a = H2.a := congrArg Mat2Z.a hg
  have hcb : (matMul g.mat H1).b = H2.b := congrArg Mat2Z.b hg
  have hcc : (matMul g.mat H1).c = H2.c := congrArg Mat2Z.c hg
  have hcd : (matMul g.mat H1).d = H2.d := congrArg Mat2Z.d hg
  dsimp [matMul] at hca hcb hcc hcd
  rw [h1c] at hca hcc
  have hgc : g.mat.c = 0 := by
    apply int_eq_zero_of_mul_eq_zero_right h1a
    omega
  have hgad : g.mat.a * g.mat.d = 1 := by
    have hdet := g.det_eq_one
    dsimp [matDet] at hdet
    rw [hgc] at hdet
    omega
  have hga_pos : g.mat.a > 0 := by
    if hle : g.mat.a ≤ 0 then
      have hnn := int_mul_nonneg_of_nonneg (by omega : -g.mat.a ≥ 0) (by omega : H1.a ≥ 0)
      rw [Int.neg_mul] at hnn
      omega
    else
      omega
  have ⟨hga1, hgd1⟩ := int_mul_eq_one_of_pos hga_pos hgad
  have ha_eq : H1.a = H2.a := by rw [hga1] at hca; omega
  have hd_eq : H1.d = H2.d := by rw [hgc, hgd1] at hcd; omega
  have hgb0 : g.mat.b = 0 := by
    rw [hga1] at hcb
    if hpos : g.mat.b ≥ 1 then
      have hge : (g.mat.b - 1) * H1.d ≥ 0 := int_mul_nonneg_of_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hge
      omega
    else if hneg : g.mat.b ≤ -1 then
      have hge : (-1 - g.mat.b) * H1.d ≥ 0 := int_mul_nonneg_of_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hge
      omega
    else
      omega
  have hb_eq : H1.b = H2.b := by rw [hga1, hgb0] at hcb; omega
  cases H1; cases H2
  dsimp at ha_eq hb_eq h1c h2c hd_eq
  rw [ha_eq, hb_eq, h1c, h2c, hd_eq]

/-! ### Part 2: Prime Coset Count (p + 1) -/

private theorem prime_hnf_bijection (p : Nat) (hp : IsPrimeNat p) :
    ∃ f : Fin (p + 1) → Mat2Z,
      (∀ i : Fin (p + 1), IsHNF p (f i)) ∧
      (∀ i j : Fin (p + 1), f i = f j → i = j) ∧
      (∀ H : Mat2Z, IsHNF p H → ∃ i : Fin (p + 1), f i = H) := by
  let f : Fin (p + 1) → Mat2Z :=
    fun i => if i.val < p then ⟨1, (i.val : Int), 0, (p : Int)⟩ else ⟨(p : Int), 0, 0, 1⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    have hp2 := hp.1
    dsimp [f]
    if hi : i.val < p then
      rw [if_pos hi]
      refine ⟨⟨by dsimp [matDet]; omega, ?_⟩, rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      intro k hk ha _ _ _
      exact nat_eq_one_of_int_dvd_one hk ha
    else
      rw [if_neg hi]
      refine ⟨⟨by dsimp [matDet]; omega, ?_⟩, rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      intro k hk _ _ _ hd
      exact nat_eq_one_of_int_dvd_one hk hd
  · intro i j hij
    dsimp [f] at hij
    if hi : i.val < p then
      if hj : j.val < p then
        rw [if_pos hi, if_pos hj] at hij
        have hb := congrArg Mat2Z.b hij
        dsimp at hb
        exact Fin.ext (by omega)
      else
        rw [if_pos hi, if_neg hj] at hij
        have ha := congrArg Mat2Z.a hij
        dsimp at ha
        have hp2 := hp.1
        omega
    else
      if hj : j.val < p then
        rw [if_neg hi, if_pos hj] at hij
        have ha := congrArg Mat2Z.a hij
        dsimp at ha
        have hp2 := hp.1
        omega
      else
        exact Fin.ext (by omega)
  · intro H hH
    have hdet : H.a * H.d = (p : Int) := by
      have hd := hH.1.1
      dsimp [matDet] at hd
      rw [hH.2.1] at hd
      omega
    have ha_pos : H.a > 0 := hH.2.2.1
    have hd_pos : H.d > 0 := hH.2.2.2.1
    have habs_a : (H.a.natAbs : Int) = H.a := Int.natAbs_of_nonneg (by omega)
    have habs_d : (H.d.natAbs : Int) = H.d := Int.natAbs_of_nonneg (by omega)
    have hmul_nat : H.a.natAbs * H.d.natAbs = p := by
      have : ((H.a.natAbs * H.d.natAbs : Nat) : Int) = (p : Int) := by
        rw [Int.natCast_mul, habs_a, habs_d]; exact hdet
      omega
    have hdvd : H.a.natAbs ∣ p := ⟨H.d.natAbs, hmul_nat.symm⟩
    rcases hp.2 H.a.natAbs hdvd with ha1 | hap
    · have hHa : H.a = 1 := by omega
      have hHd : H.d = (p : Int) := by rw [hHa] at hdet; omega
      have hb0 : 0 ≤ H.b := hH.2.2.2.2.1
      have hbp : H.b < (p : Int) := by have := hH.2.2.2.2.2; omega
      have hbn : (H.b.natAbs : Int) = H.b := Int.natAbs_of_nonneg hb0
      have hHc : H.c = 0 := hH.2.1
      refine ⟨⟨H.b.natAbs, by omega⟩, ?_⟩
      dsimp [f]
      rw [if_pos (by omega : H.b.natAbs < p)]
      cases H
      dsimp at hHa hHd hbn hHc ⊢
      rw [hHa, hHd, hHc, hbn]
    · have hHa : H.a = (p : Int) := by omega
      have hHd : H.d = 1 := by
        have : H.d.natAbs = 1 := by
          rw [hap] at hmul_nat
          have hp2 := hp.1
          if hd0 : H.d.natAbs = 0 then
            rw [hd0] at hmul_nat; omega
          else if hd2 : H.d.natAbs ≥ 2 then
            have : p * H.d.natAbs ≥ p * 2 := Nat.mul_le_mul_left p hd2
            omega
          else
            omega
        omega
      have hHb : H.b = 0 := by
        have hb0 := hH.2.2.2.2.1
        have hbd := hH.2.2.2.2.2
        omega
      have hHc : H.c = 0 := hH.2.1
      refine ⟨⟨p, by omega⟩, ?_⟩
      dsimp [f]
      rw [if_neg (by omega : ¬(p < p))]
      cases H
      dsimp at hHa hHb hHd hHc ⊢
      rw [hHa, hHb, hHd, hHc]

/-! ### Part 3: CM Discriminant Invariance & Classification -/

private theorem matTrace_mul_comm (A B : Mat2Z) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  dsimp [matTrace, matMul]
  rw [Int.mul_comm A.a B.a, Int.mul_comm A.b B.c, Int.mul_comm A.c B.b, Int.mul_comm A.d B.d]
  omega

private theorem matDisc_conj (g : SL2Z) (M : Mat2Z) :
    matDisc (matMul (matMul g.mat M) g.invMat) = matDisc M := by
  have htr : matTrace (matMul (matMul g.mat M) g.invMat) = matTrace M := by
    rw [matTrace_mul_comm, sl2_inv_mul_left]
  have hdet_inv : matDet g.invMat = 1 := by
    have hd := g.det_eq_one
    dsimp [SL2Z.invMat, matDet] at hd ⊢
    rw [Int.mul_comm g.mat.d g.mat.a, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    exact hd
  have hdet : matDet (matMul (matMul g.mat M) g.invMat) = matDet M := by
    rw [matDet_mul, matDet_mul, g.det_eq_one, hdet_inv]
    omega
  dsimp [matDisc]
  rw [htr, hdet]

private theorem matDisc_mod_four (M : Mat2Z) :
    matDisc M % 4 = 0 ∨ matDisc M % 4 = 1 := by
  let t := matTrace M
  let d := matDet M
  let q := Int.ediv t 4
  let r := Int.emod t 4
  have hqr : 4 * q + r = t := Int.mul_ediv_add_emod t 4
  have hr0 : 0 ≤ r := Int.emod_nonneg t (by omega)
  have hr4 : r < 4 := Int.emod_lt_of_pos t (by omega)
  have hsq : t * t = 4 * (4 * (q * q) + 2 * (q * r)) + r * r := by
    rw [← hqr]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : q * (4 * q) = 4 * (q * q) := by rw [Int.mul_left_comm]
    have h2 : r * (4 * q) = 4 * (q * r) := by rw [Int.mul_left_comm, Int.mul_comm r q]
    omega
  have hdisc : matDisc M = 4 * (4 * (q * q) + 2 * (q * r) - d) + r * r := by
    dsimp [matDisc]
    rw [hsq]
    omega
  have hmod_add : ∀ k c : Int, (4 * k + c) % 4 = c % 4 := by
    intro k c
    omega
  rw [hdisc, hmod_add]
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrc with hr | hr | hr | hr <;> rw [hr] <;> omega

private theorem sq_bound (t B : Int) (hB : B ≥ 0) (h : t * t < B * B) :
    -B < t ∧ t < B := by
  constructor
  · if hle : t ≤ -B then
      have h1 : -t - B ≥ 0 := by omega
      have h2 : (-t - B) * (-t + B) ≥ 0 := int_mul_nonneg_of_nonneg h1 (by omega)
      have hexp : (-t - B) * (-t + B) = t * t - B * B := by
        simp only [Int.sub_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
        rw [Int.mul_comm t B]
        omega
      omega
    else
      omega
  · if hge : t ≥ B then
      have h1 : t - B ≥ 0 := by omega
      have h2 : (t - B) * (t + B) ≥ 0 := int_mul_nonneg_of_nonneg h1 (by omega)
      have hexp : (t - B) * (t + B) = t * t - B * B := by
        simp only [Int.sub_mul, Int.mul_add]
        rw [Int.mul_comm B t]
        omega
      omega
    else
      omega

private theorem disc_n2 (M : Mat2Z) (hdet : matDet M = 2) (hneg : matDisc M < 0) :
    matDisc M = -8 ∨ matDisc M = -7 ∨ matDisc M = -4 := by
  dsimp [matDisc] at hneg ⊢
  rw [hdet] at hneg ⊢
  have ⟨h1, h2⟩ := sq_bound (matTrace M) 3 (by omega) (by omega)
  have hc : matTrace M = -2 ∨ matTrace M = -1 ∨ matTrace M = 0 ∨
      matTrace M = 1 ∨ matTrace M = 2 := by omega
  rcases hc with ht | ht | ht | ht | ht <;> rw [ht] <;> omega

private theorem disc_n3 (M : Mat2Z) (hdet : matDet M = 3) (hneg : matDisc M < 0) :
    matDisc M = -12 ∨ matDisc M = -11 ∨ matDisc M = -8 ∨ matDisc M = -3 := by
  dsimp [matDisc] at hneg ⊢
  rw [hdet] at hneg ⊢
  have ⟨h1, h2⟩ := sq_bound (matTrace M) 4 (by omega) (by omega)
  have hc : matTrace M = -3 ∨ matTrace M = -2 ∨ matTrace M = -1 ∨ matTrace M = 0 ∨
      matTrace M = 1 ∨ matTrace M = 2 ∨ matTrace M = 3 := by omega
  rcases hc with ht | ht | ht | ht | ht | ht | ht <;> rw [ht] <;> omega

private theorem disc_n5 (M : Mat2Z) (hdet : matDet M = 5) (hneg : matDisc M < 0) :
    matDisc M = -20 ∨ matDisc M = -19 ∨ matDisc M = -16 ∨
    matDisc M = -11 ∨ matDisc M = -4 := by
  dsimp [matDisc] at hneg ⊢
  rw [hdet] at hneg ⊢
  have ⟨h1, h2⟩ := sq_bound (matTrace M) 5 (by omega) (by omega)
  have hc : matTrace M = -4 ∨ matTrace M = -3 ∨ matTrace M = -2 ∨ matTrace M = -1 ∨
      matTrace M = 0 ∨ matTrace M = 1 ∨ matTrace M = 2 ∨ matTrace M = 3 ∨
      matTrace M = 4 := by omega
  rcases hc with ht | ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht] <;> omega

/-! ### Part 4: Generalized Dihedral Group & Metabelianity -/

private theorem ab_mul_one (C : AbGroup) (x : C.G) : C.mul x C.one = x := by
  rw [C.mul_comm, C.one_mul]

private theorem ab_mul_inv (C : AbGroup) (x : C.G) : C.mul x (C.inv x) = C.one := by
  rw [C.mul_comm, C.inv_mul]

private theorem ab_inv_unique (C : AbGroup) (x y : C.G) (h : C.mul x y = C.one) :
    x = C.inv y := by
  calc x = C.mul x C.one := (ab_mul_one C x).symm
    _ = C.mul x (C.mul y (C.inv y)) := by rw [ab_mul_inv]
    _ = C.mul (C.mul x y) (C.inv y) := (C.mul_assoc x y (C.inv y)).symm
    _ = C.mul C.one (C.inv y) := by rw [h]
    _ = C.inv y := C.one_mul (C.inv y)

private theorem ab_inv_inv (C : AbGroup) (x : C.G) : C.inv (C.inv x) = x :=
  (ab_inv_unique C x (C.inv x) (ab_mul_inv C x)).symm

private theorem ab_inv_mul (C : AbGroup) (x y : C.G) :
    C.inv (C.mul x y) = C.mul (C.inv x) (C.inv y) := by
  symm
  apply ab_inv_unique
  calc C.mul (C.mul (C.inv x) (C.inv y)) (C.mul x y)
      = C.mul (C.inv x) (C.mul (C.inv y) (C.mul x y)) := C.mul_assoc _ _ _
    _ = C.mul (C.inv x) (C.mul (C.inv y) (C.mul y x)) := by rw [C.mul_comm x y]
    _ = C.mul (C.inv x) (C.mul (C.mul (C.inv y) y) x) := by rw [← C.mul_assoc (C.inv y) y x]
    _ = C.mul (C.inv x) (C.mul C.one x) := by rw [C.inv_mul]
    _ = C.mul (C.inv x) x := by rw [C.one_mul]
    _ = C.one := C.inv_mul x

private theorem gdMul_assoc (C : AbGroup) (x y z : GenDih C) :
    gdMul C (gdMul C x y) z = gdMul C x (gdMul C y z) := by
  rcases x with ⟨a, bx⟩
  rcases y with ⟨b, by_⟩
  rcases z with ⟨c, bz⟩
  cases bx <;> cases by_ <;> cases bz <;> dsimp [gdMul]
  · rw [C.mul_assoc]; rfl
  · rw [C.mul_assoc]; rfl
  · rw [C.mul_assoc]; rfl
  · rw [C.mul_assoc]; rfl
  · rw [ab_inv_mul, C.mul_assoc]; rfl
  · rw [ab_inv_mul, C.mul_assoc]; rfl
  · rw [ab_inv_mul, ab_inv_inv, C.mul_assoc]; rfl
  · rw [ab_inv_mul, ab_inv_inv, C.mul_assoc]; rfl

private theorem gdMul_one_left (C : AbGroup) (x : GenDih C) :
    gdMul C (gdOne C) x = x := by
  rcases x with ⟨a, b⟩
  dsimp [gdMul, gdOne]
  simp only [Bool.false_xor, C.one_mul]

private theorem gdMul_inv_left (C : AbGroup) (x : GenDih C) :
    gdMul C (gdInv C x) x = gdOne C := by
  rcases x with ⟨a, b⟩
  cases b <;> dsimp [gdMul, gdInv, gdOne]
  · simp only [Bool.false_xor, C.inv_mul]
  · simp only [Bool.true_xor, Bool.not_true, ab_mul_inv]

private theorem gdComm_snd (C : AbGroup) (x y : GenDih C) :
    (gdComm C x y).2 = false := by
  rcases x with ⟨a, bx⟩
  rcases y with ⟨b, by_⟩
  cases bx <;> cases by_ <;> rfl

private theorem gdComm_false_false (C : AbGroup) (a b : C.G) :
    gdComm C (a, false) (b, false) = gdOne C := by
  dsimp [gdComm, gdMul, gdInv, gdOne]
  simp only [Bool.false_xor]
  have h1 : C.mul (C.mul a b) (C.mul (C.inv a) (C.inv b)) = C.one := by
    calc C.mul (C.mul a b) (C.mul (C.inv a) (C.inv b))
        = C.mul a (C.mul b (C.mul (C.inv a) (C.inv b))) := C.mul_assoc _ _ _
      _ = C.mul a (C.mul b (C.mul (C.inv b) (C.inv a))) := by rw [C.mul_comm (C.inv a) (C.inv b)]
      _ = C.mul a (C.mul (C.mul b (C.inv b)) (C.inv a)) := by rw [← C.mul_assoc b (C.inv b) (C.inv a)]
      _ = C.mul a (C.mul C.one (C.inv a)) := by rw [ab_mul_inv]
      _ = C.mul a (C.inv a) := by rw [C.one_mul]
      _ = C.one := ab_mul_inv C a
  rw [h1]

private theorem gd_metabelian (k : Nat) (Cs : Fin k → AbGroup)
    (x1 x2 x3 x4 : ∀ i : Fin k, GenDih (Cs i)) (i : Fin k) :
    gdComm (Cs i) (gdComm (Cs i) (x1 i) (x2 i)) (gdComm (Cs i) (x3 i) (x4 i)) =
      gdOne (Cs i) := by
  have h1 : (gdComm (Cs i) (x1 i) (x2 i)).2 = false := gdComm_snd (Cs i) (x1 i) (x2 i)
  have h2 : (gdComm (Cs i) (x3 i) (x4 i)).2 = false := gdComm_snd (Cs i) (x3 i) (x4 i)
  have hu : gdComm (Cs i) (x1 i) (x2 i) = ((gdComm (Cs i) (x1 i) (x2 i)).1, false) := by
    cases h : gdComm (Cs i) (x1 i) (x2 i) with | mk a b =>
    rw [h] at h1; dsimp at h1; rw [h1]
  have hv : gdComm (Cs i) (x3 i) (x4 i) = ((gdComm (Cs i) (x3 i) (x4 i)).1, false) := by
    cases h : gdComm (Cs i) (x3 i) (x4 i) with | mk a b =>
    rw [h] at h2; dsimp at h2; rw [h2]
  rw [hu, hv]
  exact gdComm_false_false (Cs i) _ _

/-! ### Part 5: Diagonal Modular Polynomials Phi_2(X, X) & H_{-20}(X) -/

private theorem phi2_diag (x : Int) :
    phi2 x x = -((x - 1728) * (x + 3375) * (x + 3375) * (x - 8000)) := by
  dsimp [phi2]
  have h4 : x * x * x * x = x * (x * (x * x)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h3 : x * x * x = x * (x * x) := Int.mul_assoc x x x
  have hlhs :
      x * x * x + x * x * x - x * x * x * x +
        1488 * (x * x * x + x * x * x) -
        162000 * (x * x + x * x) +
        40773375 * (x * x) +
        8748000000 * (x + x) -
        157464000000000 =
      -(x * (x * (x * x))) + 2978 * (x * (x * x)) + 40449375 * (x * x) +
        17496000000 * x - 157464000000000 := by
    rw [h4, h3]
    omega
  have hrhs1 : (x - 1728) * (x + 3375) = x * x + 1647 * x - 5832000 := by
    simp only [Int.sub_mul, Int.mul_add]
    omega
  have hrhs2 : (x * x + 1647 * x - 5832000) * (x + 3375) =
      x * (x * x) + 5022 * (x * x) - 273375 * x - 19683000000 := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc]
    have c1 : x * (x * 3375) = 3375 * (x * x) := by
      rw [Int.mul_comm x 3375, Int.mul_left_comm]
    have c2 : x * 3375 = 3375 * x := Int.mul_comm x 3375
    rw [c1, c2]
    omega
  have hrhs3 : (x * (x * x) + 5022 * (x * x) - 273375 * x - 19683000000) * (x - 8000) =
      x * (x * (x * x)) - 2978 * (x * (x * x)) - 40449375 * (x * x) -
        17496000000 * x + 157464000000000 := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    have c1 : x * (x * (x * 8000)) = 8000 * (x * (x * x)) := by
      rw [Int.mul_comm x 8000, Int.mul_left_comm x 8000 x, Int.mul_left_comm x 8000 (x * x)]
    have c2 : x * (x * 8000) = 8000 * (x * x) := by
      rw [Int.mul_comm x 8000, Int.mul_left_comm]
    have c3 : x * 8000 = 8000 * x := Int.mul_comm x 8000
    rw [c1, c2, c3]
    omega
  rw [hlhs, hrhs1, hrhs2, hrhs3]
  omega

private theorem sqrt5_irrational_nat : ∀ n m : Nat, n > 0 → m * m ≠ 5 * (n * n) := by
  refine strong_ind (fun n => ∀ m : Nat, n > 0 → m * m ≠ 5 * (n * n)) ?_
  intro n ih m hn heq
  let q := m / 5
  let r := m % 5
  have hqr : 5 * q + r = m := Nat.div_add_mod m 5
  have hrlt : r < 5 := Nat.mod_lt m (by omega)
  have hsq : m * m = 25 * (q * q) + 10 * (q * r) + r * r := by
    rw [← hqr]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h1 : q * (5 * q) = 5 * (q * q) := by rw [Nat.mul_left_comm]
    have h2 : r * (5 * q) = 5 * (q * r) := by rw [Nat.mul_left_comm, Nat.mul_comm r q]
    omega
  have hr0 : r = 0 := by
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hrc with h | h | h | h | h
    · exact h
    · rw [h] at hsq; omega
    · rw [h] at hsq; omega
    · rw [h] at hsq; omega
    · rw [h] at hsq; omega
  have hnsq : n * n = 5 * (q * q) := by
    rw [hr0] at hsq
    omega
  have hqpos : q > 0 := by
    if hq0 : q = 0 then
      rw [hq0] at hnsq
      have : n * n ≥ 1 * 1 := Nat.mul_le_mul hn hn
      omega
    else
      omega
  have hqlt : q < n := by
    if hge : n ≤ q then
      have hle : n * n ≤ q * q := Nat.mul_le_mul hge hge
      have hq1 : q * q ≥ 1 * 1 := Nat.mul_le_mul hqpos hqpos
      omega
    else
      omega
  exact ih q hqlt n hqpos hnsq

private theorem h_neg20_no_rat_root (p q : Int) (hq : q ≠ 0) :
    p * p - 1264000 * p * q - 681472000 * q * q ≠ 0 := by
  intro h
  have hid : (2 * p - 1264000 * q) * (2 * p - 1264000 * q) -
      5 * ((565760 * q) * (565760 * q)) =
      4 * (p * p - 1264000 * p * q - 681472000 * q * q) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have h1 : p * (2 * p) = 2 * (p * p) := by rw [Int.mul_left_comm]
    have h2 : p * (1264000 * q) = 1264000 * (p * q) := by rw [Int.mul_left_comm]
    have h3 : q * (2 * p) = 2 * (p * q) := by rw [Int.mul_left_comm, Int.mul_comm q p]
    have h4 : q * (1264000 * q) = 1264000 * (q * q) := by rw [Int.mul_left_comm]
    have h5 : q * (565760 * q) = 565760 * (q * q) := by rw [Int.mul_left_comm]
    omega
  rw [h] at hid
  let a : Int := 2 * p - 1264000 * q
  let b : Int := 565760 * q
  have hab : a * a = 5 * (b * b) := by
    dsimp [a, b]; omega
  have hbne : b ≠ 0 := by
    dsimp [b]; omega
  have hbpos : b.natAbs > 0 := by omega
  have hnat : a.natAbs * a.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have hcast : ((a.natAbs * a.natAbs : Nat) : Int) = ((5 * (b.natAbs * b.natAbs) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, natAbs_sq_int a, natAbs_sq_int b]
      exact hab
    omega
  exact sqrt5_irrational_nat b.natAbs a.natAbs hbpos hnat

end OMA.P_mo_340007

theorem OMA.solution : type_of% @OMA.S_mo_340007.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨OMA.P_mo_340007.hnf_exists n hn, OMA.P_mo_340007.hnf_unique n⟩
  · exact OMA.P_mo_340007.prime_hnf_bijection
  · refine ⟨OMA.P_mo_340007.matDisc_conj, OMA.P_mo_340007.matDisc_mod_four, ?_,
      OMA.P_mo_340007.disc_n2, OMA.P_mo_340007.disc_n3, OMA.P_mo_340007.disc_n5⟩
    intro n M hdet
    dsimp [OMA.S_mo_340007.matDisc]
    omega
  · refine ⟨?_, OMA.P_mo_340007.gd_metabelian⟩
    intro C
    exact ⟨OMA.P_mo_340007.gdMul_assoc C, OMA.P_mo_340007.gdMul_one_left C,
      OMA.P_mo_340007.gdMul_inv_left C, OMA.P_mo_340007.gdComm_snd C⟩
  · exact ⟨OMA.P_mo_340007.phi2_diag, OMA.P_mo_340007.h_neg20_no_rat_root⟩
