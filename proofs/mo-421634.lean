import OMAStatements.S_mo_421634

namespace OMA.P_mo_421634

open OMA.S_mo_421634

/-! ### Section 1: Abelian Group, Quotient & Finiteness Infrastructure -/

private theorem quot_exact {α : Type} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (fun x => r a x)
    (fun _ _ hxy => propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩)
  have ha : f (Quot.mk r a) := hr.refl a
  rw [h] at ha
  exact ha

private theorem ab_add_zero (G : AbGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGrp) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_left_cancel (G : AbGrp) {a b c : G.carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  apply ab_add_left_cancel G (a := G.zero)
  rw [ab_add_right_neg, G.zero_add]

private theorem ab_neg_neg (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [ab_add_right_neg, G.add_left_neg]

private theorem ab_neg_add (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [ab_add_right_neg, G.add_assoc, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
    G.add_assoc (G.neg a), ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private theorem ab_sub_eq_zero (G : AbGrp) {a b : G.carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun t => G.add t b) h
  rw [G.add_assoc, G.add_left_neg, ab_add_zero, G.zero_add] at h1
  exact h1

private theorem ab_hom_zero {G H : AbGrp} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h := f.map_add G.zero G.zero
  rw [G.zero_add] at h
  apply ab_add_left_cancel H (a := f.toFun G.zero)
  rw [ab_add_zero]
  exact h.symm

private theorem ab_hom_neg {G H : AbGrp} (f : AbHom G H) (x : G.carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  apply ab_add_left_cancel H (a := f.toFun x)
  rw [ab_add_right_neg, ← f.map_add, ab_add_right_neg, ab_hom_zero]

private theorem ab_hom_nsmul {G H : AbGrp} (f : AbHom G H) :
    ∀ (n : Nat) (x : G.carrier), f.toFun (nsmul G n x) = nsmul H n (f.toFun x)
  | 0, _ => ab_hom_zero f
  | n + 1, x => by simp only [nsmul, f.map_add, ab_hom_nsmul f n x]

private theorem nsmul_zero_el (G : AbGrp) : ∀ n : Nat, nsmul G n G.zero = G.zero
  | 0 => rfl
  | n + 1 => by simp only [nsmul, nsmul_zero_el G n, G.zero_add]

private theorem nsmul_add (G : AbGrp) (x y : G.carrier) :
    ∀ n : Nat, nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y)
  | 0 => (G.zero_add G.zero).symm
  | n + 1 => by
    simp only [nsmul, nsmul_add G x y n, G.add_assoc]
    apply congrArg (G.add (nsmul G n x))
    rw [← G.add_assoc (nsmul G n y) x y, G.add_comm (nsmul G n y) x, G.add_assoc]

private theorem nsmul_neg (G : AbGrp) (x : G.carrier) :
    ∀ n : Nat, nsmul G n (G.neg x) = G.neg (nsmul G n x)
  | 0 => (ab_neg_zero G).symm
  | n + 1 => by simp only [nsmul, nsmul_neg G x n, ab_neg_add]

private theorem nsmul_add_nat (G : AbGrp) (x : G.carrier) :
    ∀ m n : Nat, nsmul G (m + n) x = G.add (nsmul G m x) (nsmul G n x)
  | m, 0 => by simp only [Nat.add_zero, nsmul, ab_add_zero]
  | m, n + 1 => by
    rw [← Nat.add_assoc]
    simp only [nsmul, nsmul_add_nat G x m n, G.add_assoc]

private theorem nsmul_mul_nat (G : AbGrp) (x : G.carrier) :
    ∀ m n : Nat, nsmul G (m * n) x = nsmul G m (nsmul G n x)
  | 0, _ => by simp only [Nat.zero_mul, nsmul]
  | m + 1, n => by
    rw [Nat.add_mul, Nat.one_mul, nsmul_add_nat, nsmul_mul_nat G x m n]
    rfl

private def zsmul (G : AbGrp) : Int → G.carrier → G.carrier
  | Int.ofNat n, x => nsmul G n x
  | Int.negSucc n, x => G.neg (nsmul G (n + 1) x)

private theorem zsmul_ofNat (G : AbGrp) (n : Nat) (x : G.carrier) :
    zsmul G (Int.ofNat n) x = nsmul G n x := rfl

private theorem zsmul_neg (G : AbGrp) (k : Int) (x : G.carrier) :
    zsmul G (-k) x = G.neg (zsmul G k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero G).symm
    | succ m => rfl
  | negSucc n =>
    change nsmul G (n + 1) x = G.neg (G.neg (nsmul G (n + 1) x))
    exact (ab_neg_neg G _).symm

private theorem zsmul_add_nat_neg (G : AbGrp) (x : G.carrier) (a b : Nat) :
    zsmul G (Int.ofNat a + (-Int.ofNat b)) x = G.add (nsmul G a x) (G.neg (nsmul G b x)) := by
  by_cases h : b ≤ a
  · have h1 : Int.ofNat a + (-Int.ofNat b) = Int.ofNat (a - b) := by
      change (a : Int) + -(b : Int) = ((a - b : Nat) : Int); omega
    rw [h1, zsmul_ofNat]
    apply ab_add_left_cancel G (a := nsmul G b x)
    rw [← nsmul_add_nat, Nat.add_sub_cancel' h, G.add_comm (nsmul G b x), G.add_assoc,
      G.add_comm (G.neg (nsmul G b x)), ab_add_right_neg, ab_add_zero]
  · have h1 : Int.ofNat a + (-Int.ofNat b) = -(Int.ofNat (b - a)) := by
      change (a : Int) + -(b : Int) = -((b - a : Nat) : Int); omega
    rw [h1, zsmul_neg, zsmul_ofNat]
    apply ab_add_left_cancel G (a := nsmul G (b - a) x)
    rw [ab_add_right_neg, G.add_comm (nsmul G (b - a) x), G.add_assoc,
      G.add_comm (G.neg (nsmul G b x)), ← G.add_assoc, G.add_comm (nsmul G a x),
      ← nsmul_add_nat, Nat.sub_add_cancel (by omega : a ≤ b), ab_add_right_neg]

private theorem zsmul_add (G : AbGrp) (j k : Int) (x : G.carrier) :
    zsmul G (j + k) x = G.add (zsmul G j x) (zsmul G k x) := by
  cases j with
  | ofNat a =>
    cases k with
    | ofNat b =>
      change zsmul G (Int.ofNat (a + b)) x = G.add (nsmul G a x) (nsmul G b x)
      exact nsmul_add_nat G x a b
    | negSucc b =>
      have hk : Int.negSucc b = -Int.ofNat (b + 1) := rfl
      rw [hk]
      exact zsmul_add_nat_neg G x a (b + 1)
  | negSucc a =>
    cases k with
    | ofNat b =>
      have hj : Int.negSucc a = -Int.ofNat (a + 1) := rfl
      rw [hj, Int.add_comm, G.add_comm]
      exact zsmul_add_nat_neg G x b (a + 1)
    | negSucc b =>
      have h1 : Int.negSucc a + Int.negSucc b = -Int.ofNat ((a + 1) + (b + 1)) := by
        change -((a + 1 : Nat) : Int) + -((b + 1 : Nat) : Int) = -(((a + 1) + (b + 1) : Nat) : Int)
        omega
      rw [h1, zsmul_neg, zsmul_ofNat, nsmul_add_nat, ab_neg_add]
      rfl

private theorem zsmul_mul (G : AbGrp) (j k : Int) (x : G.carrier) :
    zsmul G (j * k) x = zsmul G j (zsmul G k x) := by
  cases j with
  | ofNat a =>
    cases k with
    | ofNat b =>
      change nsmul G (a * b) x = nsmul G a (nsmul G b x)
      exact nsmul_mul_nat G x a b
    | negSucc b =>
      have h1 : Int.ofNat a * Int.negSucc b = -Int.ofNat (a * (b + 1)) := by
        change Int.ofNat a * (-Int.ofNat (b + 1)) = -Int.ofNat (a * (b + 1))
        rw [Int.mul_neg]; rfl
      rw [h1, zsmul_neg, zsmul_ofNat, nsmul_mul_nat]
      exact (nsmul_neg G (nsmul G (b + 1) x) a).symm
  | negSucc a =>
    cases k with
    | ofNat b =>
      have h1 : Int.negSucc a * Int.ofNat b = -Int.ofNat ((a + 1) * b) := by
        change (-Int.ofNat (a + 1)) * Int.ofNat b = -Int.ofNat ((a + 1) * b)
        rw [Int.neg_mul]; rfl
      rw [h1, zsmul_neg, zsmul_ofNat, nsmul_mul_nat]
      rfl
    | negSucc b =>
      have h1 : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        change (-Int.ofNat (a + 1)) * (-Int.ofNat (b + 1)) = Int.ofNat ((a + 1) * (b + 1))
        rw [Int.neg_mul_neg]; rfl
      rw [h1, zsmul_ofNat, nsmul_mul_nat]
      change nsmul G (a + 1) (nsmul G (b + 1) x) = G.neg (nsmul G (a + 1) (G.neg (nsmul G (b + 1) x)))
      rw [nsmul_neg, ab_neg_neg]

/-! ### Finiteness Combinators -/

private theorem isFiniteType_of_surj {α β : Type} (f : α → β)
    (hsurj : ∀ b, ∃ a, f a = b) (hα : IsFiniteType α) : IsFiniteType β := by
  rcases hα with ⟨n, g, hg⟩
  refine ⟨n, fun i => f (g i), fun b => ?_⟩
  rcases hsurj b with ⟨a, ha⟩
  rcases hg a with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  dsimp only
  rw [hi, ha]

private theorem isFiniteType_of_inj {α β : Type} (a0 : α) (f : α → β)
    (hinj : ∀ a1 a2, f a1 = f a2 → a1 = a2) (hβ : IsFiniteType β) : IsFiniteType α := by
  rcases hβ with ⟨n, g, hg⟩
  let h : Fin n → α := fun i =>
    @dite _ (∃ a : α, f a = g i) (Classical.propDecidable _) (fun hex => Classical.choose hex) (fun _ => a0)
  refine ⟨n, h, fun a => ?_⟩
  rcases hg (f a) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hex : ∃ a' : α, f a' = g i := ⟨a, hi.symm⟩
  dsimp only [h]
  rw [dif_pos hex]
  exact hinj _ _ ((Classical.choose_spec hex).trans hi)

private theorem isFiniteType_prod {α β : Type}
    (hα : IsFiniteType α) (hβ : IsFiniteType β) : IsFiniteType (α × β) := by
  rcases hα with ⟨m, f, hf⟩
  rcases hβ with ⟨n, g, hg⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun i => Fin.elim0 i, fun p => ?_⟩
    rcases hg p.2 with ⟨j, _⟩
    exact Fin.elim0 j
  · refine ⟨m * n, fun k =>
      (f ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩,
       g ⟨k.val % n, Nat.mod_lt _ (by omega)⟩), fun p => ?_⟩
    rcases hf p.1 with ⟨i, hi⟩
    rcases hg p.2 with ⟨j, hj⟩
    have hlt : i.val * n + j.val < m * n := by
      have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    refine ⟨⟨i.val * n + j.val, hlt⟩, ?_⟩
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    apply Prod.ext
    · exact (congrArg f (Fin.ext hdiv)).trans hi
    · exact (congrArg g (Fin.ext hmod)).trans hj

private theorem isFiniteType_fin_fun (n : Nat) {β : Type} (hβ : IsFiniteType β) :
    IsFiniteType (Fin n → β) := by
  induction n with
  | zero =>
    refine ⟨1, fun _ i => Fin.elim0 i, fun f => ⟨⟨0, by omega⟩, funext fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    have hprod := isFiniteType_prod ih hβ
    apply isFiniteType_of_surj (fun p : (Fin k → β) × β => fun i : Fin (k + 1) =>
      if hi : i.val < k then p.1 ⟨i.val, hi⟩ else p.2) _ hprod
    intro f
    refine ⟨(fun j => f ⟨j.val, by omega⟩, f ⟨k, by omega⟩), funext fun i => ?_⟩
    by_cases hi : i.val < k
    · rw [dif_pos hi]
    · rw [dif_neg hi]
      have hval : k = i.val := by have := i.isLt; omega
      have heq : (⟨k, by omega⟩ : Fin (k + 1)) = i := Fin.ext hval
      rw [heq]

private theorem isFiniteType_fun {α β : Type} (b0 : β)
    (hα : IsFiniteType α) (hβ : IsFiniteType β) : IsFiniteType (α → β) := by
  rcases hα with ⟨n, g, hg⟩
  apply isFiniteType_of_inj (fun _ => b0) (fun φ => fun i => φ (g i)) _ (isFiniteType_fin_fun n hβ)
  intro φ1 φ2 h
  funext a
  rcases hg a with ⟨i, hi⟩
  rw [← hi]
  exact congrFun h i

private theorem isFiniteType_exact_ptorsion {p : Nat} {U S Q : AbGrp}
    (f : AbHom U S) (hf_inj : ∀ u, f.toFun u = S.zero → u = U.zero)
    (g : AbHom S Q) (hexact : ∀ s, g.toFun s = Q.zero → ∃ u, f.toFun u = s)
    (hU : IsFiniteType (PTorsion p U)) (hQ : IsFiniteType (PTorsion p Q)) :
    IsFiniteType (PTorsion p S) := by
  rcases hU with ⟨m, fU, hfU⟩
  rcases hQ with ⟨n, fQ, hfQ⟩
  let lift : Fin n → PTorsion p S := fun j =>
    @dite _ (∃ s : PTorsion p S, g.toFun s.val = (fQ j).val) (Classical.propDecidable _)
      (fun hex => Classical.choose hex) (fun _ => ⟨S.zero, nsmul_zero_el S p⟩)
  have hprod : IsFiniteType (Fin m × Fin n) :=
    isFiniteType_prod ⟨m, id, fun i => ⟨i, rfl⟩⟩ ⟨n, id, fun j => ⟨j, rfl⟩⟩
  apply isFiniteType_of_surj (fun pair : Fin m × Fin n =>
    (⟨S.add (lift pair.2).val (f.toFun (fU pair.1).val), by
      rw [nsmul_add, (lift pair.2).property, S.zero_add, ← ab_hom_nsmul f, (fU pair.1).property,
        ab_hom_zero f]⟩ : PTorsion p S)) _ hprod
  intro s
  have hgs : nsmul Q p (g.toFun s.val) = Q.zero := by
    rw [← ab_hom_nsmul g, s.property, ab_hom_zero g]
  rcases hfQ ⟨g.toFun s.val, hgs⟩ with ⟨j, hj⟩
  have hex : ∃ s' : PTorsion p S, g.toFun s'.val = (fQ j).val := ⟨s, congrArg Subtype.val hj.symm⟩
  have hlift : g.toFun (lift j).val = g.toFun s.val := by
    have hd : lift j = Classical.choose hex := dif_pos hex
    rw [hd]
    exact (Classical.choose_spec hex).trans (congrArg Subtype.val hj)
  have hdiff_ker : g.toFun (S.add s.val (S.neg (lift j).val)) = Q.zero := by
    rw [g.map_add, ab_hom_neg g, hlift, ab_add_right_neg]
  rcases hexact _ hdiff_ker with ⟨u, hu⟩
  have hu_tor : nsmul U p u = U.zero := by
    apply hf_inj
    rw [ab_hom_nsmul f, hu, nsmul_add, s.property, nsmul_neg, (lift j).property, ab_neg_zero,
      S.zero_add]
  rcases hfU ⟨u, hu_tor⟩ with ⟨i, hi⟩
  refine ⟨(i, j), ?_⟩
  apply Subtype.ext
  change S.add (lift j).val (f.toFun (fU i).val) = s.val
  rw [hi]
  change S.add (lift j).val (f.toFun u) = s.val
  rw [hu, S.add_comm (lift j).val, S.add_assoc, S.add_left_neg, ab_add_zero]

private theorem isFiniteType_ker_pair_ptorsion {p : Nat} {A B C : AbGrp}
    (f : AbHom A B) (g : AbHom A C)
    (hker : ∀ a, f.toFun a = B.zero → g.toFun a = C.zero → a = A.zero)
    (hB : IsFiniteType (PTorsion p B)) (hC : IsFiniteType (PTorsion p C)) :
    IsFiniteType (PTorsion p A) := by
  let mapA : PTorsion p A → PTorsion p B × PTorsion p C := fun a =>
    (⟨f.toFun a.val, by rw [← ab_hom_nsmul f, a.property, ab_hom_zero f]⟩,
     ⟨g.toFun a.val, by rw [← ab_hom_nsmul g, a.property, ab_hom_zero g]⟩)
  apply isFiniteType_of_inj ⟨A.zero, nsmul_zero_el A p⟩ mapA _ (isFiniteType_prod hB hC)
  intro a1 a2 h
  have hf : f.toFun a1.val = f.toFun a2.val := congrArg (fun x => x.1.val) h
  have hg : g.toFun a1.val = g.toFun a2.val := congrArg (fun x => x.2.val) h
  apply Subtype.ext
  apply ab_sub_eq_zero A
  apply hker
  · rw [f.map_add, ab_hom_neg f, hf, ab_add_right_neg]
  · rw [g.map_add, ab_hom_neg g, hg, ab_add_right_neg]

/-! ### Section 2: Concrete Prüfer $p$-Group — Divisibility & $p$-Torsion Finiteness -/

private theorem int_mul_left_cancel {c a b : Int} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : c * (a - b) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hc
  · omega

private theorem pruferRel_equiv (p : Nat) (hp : p ≥ 2) : Equivalence (PruferRel p) where
  refl x := ⟨0, by rw [Int.sub_self, Int.zero_mul]⟩
  symm := fun {x y} h => by
    rcases h with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [Nat.add_comm y.2 x.2, Int.neg_mul, ← hq]
    omega
  trans := fun {x y z} hxy hyz => by
    rcases hxy with ⟨q1, hq1⟩
    rcases hyz with ⟨q2, hq2⟩
    refine ⟨q1 + q2, ?_⟩
    have hpow : ∀ a b : Nat, Int.ofNat (p ^ (a + b)) = Int.ofNat (p ^ a) * Int.ofNat (p ^ b) :=
      fun a b => by rw [Nat.pow_add]; rfl
    have hpm_pos : p ^ y.2 > 0 := Nat.pow_pos (by omega : 0 < p)
    have hpm_ne : Int.ofNat (p ^ y.2) ≠ 0 := fun h0 => by
      have : p ^ y.2 = 0 := Int.ofNat.inj h0
      omega
    apply int_mul_left_cancel hpm_ne
    have h1 := congrArg (fun t => t * Int.ofNat (p ^ z.2)) hq1
    have h2 := congrArg (fun t => t * Int.ofNat (p ^ x.2)) hq2
    have hsum : (x.1 * Int.ofNat (p ^ y.2) - y.1 * Int.ofNat (p ^ x.2)) * Int.ofNat (p ^ z.2) +
        (y.1 * Int.ofNat (p ^ z.2) - z.1 * Int.ofNat (p ^ y.2)) * Int.ofNat (p ^ x.2) =
        q1 * Int.ofNat (p ^ (x.2 + y.2)) * Int.ofNat (p ^ z.2) +
        q2 * Int.ofNat (p ^ (y.2 + z.2)) * Int.ofNat (p ^ x.2) := by
      rw [h1, h2]
    have hlhs : (x.1 * Int.ofNat (p ^ y.2) - y.1 * Int.ofNat (p ^ x.2)) * Int.ofNat (p ^ z.2) +
        (y.1 * Int.ofNat (p ^ z.2) - z.1 * Int.ofNat (p ^ y.2)) * Int.ofNat (p ^ x.2) =
        Int.ofNat (p ^ y.2) * (x.1 * Int.ofNat (p ^ z.2) - z.1 * Int.ofNat (p ^ x.2)) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]
      have t1 : x.1 * Int.ofNat (p ^ y.2) * Int.ofNat (p ^ z.2) =
          Int.ofNat (p ^ y.2) * (x.1 * Int.ofNat (p ^ z.2)) := by
        rw [Int.mul_assoc, Int.mul_comm x.1, Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ z.2)) x.1]
      have t2 : y.1 * Int.ofNat (p ^ x.2) * Int.ofNat (p ^ z.2) =
          y.1 * Int.ofNat (p ^ z.2) * Int.ofNat (p ^ x.2) := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ x.2)), ← Int.mul_assoc]
      have t3 : z.1 * Int.ofNat (p ^ y.2) * Int.ofNat (p ^ x.2) =
          Int.ofNat (p ^ y.2) * (z.1 * Int.ofNat (p ^ x.2)) := by
        rw [Int.mul_assoc, Int.mul_comm z.1, Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ x.2)) z.1]
      rw [t1, t2, t3]
      omega
    have hrhs : q1 * Int.ofNat (p ^ (x.2 + y.2)) * Int.ofNat (p ^ z.2) +
        q2 * Int.ofNat (p ^ (y.2 + z.2)) * Int.ofNat (p ^ x.2) =
        Int.ofNat (p ^ y.2) * ((q1 + q2) * Int.ofNat (p ^ (x.2 + z.2))) := by
      have p1 : Int.ofNat (p ^ (x.2 + y.2)) * Int.ofNat (p ^ z.2) =
          Int.ofNat (p ^ y.2) * Int.ofNat (p ^ (x.2 + z.2)) := by
        rw [hpow x.2 y.2, hpow x.2 z.2, Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ x.2)),
          Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ z.2))]
      have p2 : Int.ofNat (p ^ (y.2 + z.2)) * Int.ofNat (p ^ x.2) =
          Int.ofNat (p ^ y.2) * Int.ofNat (p ^ (x.2 + z.2)) := by
        rw [hpow y.2 z.2, hpow x.2 z.2, Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ z.2))]
      rw [Int.mul_assoc q1, p1, Int.mul_assoc q2, p2, ← Int.mul_assoc, ← Int.mul_assoc,
        Int.mul_comm q1, Int.mul_comm q2, Int.mul_assoc, Int.mul_assoc, ← Int.mul_add, ← Int.add_mul]
    rw [← hlhs, hsum, hrhs]

private theorem prufer_nsmul_mk (p : Nat) (a : Int) (k : Nat) :
    ∀ n : Nat, nsmul (pruferGrp p) n (Quot.mk (PruferRel p) (a, k)) =
      Quot.mk (PruferRel p) (Int.ofNat n * a, k)
  | 0 => by
    change Quot.mk (PruferRel p) (0, 0) = Quot.mk (PruferRel p) (0 * a, k)
    apply Quot.sound
    refine ⟨0, ?_⟩
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.sub_self, Int.zero_mul]
  | n + 1 => by
    change pruferAdd p (nsmul (pruferGrp p) n (Quot.mk (PruferRel p) (a, k)))
      (Quot.mk (PruferRel p) (a, k)) = Quot.mk (PruferRel p) (Int.ofNat (n + 1) * a, k)
    rw [prufer_nsmul_mk p a k n]
    change Quot.mk (PruferRel p) (pruferAddRaw p (Int.ofNat n * a, k) (a, k)) = _
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [pruferAddRaw]
    have hpow : Int.ofNat (p ^ (k + k)) = Int.ofNat (p ^ k) * Int.ofNat (p ^ k) := by
      rw [Nat.pow_add]; rfl
    have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [hpow, h1, Int.zero_mul, Int.add_mul, Int.add_mul (Int.ofNat n) 1 a, Int.one_mul,
      Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc a, Int.sub_self]

private theorem prufer_p_divisible (p : Nat) (x : (pruferGrp p).carrier) :
    ∃ y : (pruferGrp p).carrier, nsmul (pruferGrp p) p y = x := by
  induction x using Quot.ind with | _ r =>
  refine ⟨Quot.mk (PruferRel p) (r.1, r.2 + 1), ?_⟩
  rw [prufer_nsmul_mk]
  apply Quot.sound
  refine ⟨0, ?_⟩
  have hpow : Int.ofNat (p ^ (r.2 + 1)) = Int.ofNat (p ^ r.2) * Int.ofNat p := by
    rw [Nat.pow_succ]; rfl
  rw [hpow, Int.zero_mul, Int.mul_assoc, Int.mul_comm (Int.ofNat p), Int.mul_assoc, Int.sub_self]

private theorem nat_coprime_prime_of_not_dvd {p m : Nat} (hp : IsPrimeNat p) (hnd : ¬ p ∣ m) :
    Nat.gcd m p = 1 := by
  have hd : Nat.gcd m p ∣ p := Nat.gcd_dvd_right m p
  rcases hp.2 (Nat.gcd m p) hd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_left m p

private theorem bezout_gcd_aux :
    ∀ (N a b : Nat), a ≤ N → ∃ u v : Int, u * Int.ofNat a + v * Int.ofNat b = Int.ofNat (Nat.gcd a b)
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    subst ha
    refine ⟨0, 1, ?_⟩
    rw [Nat.gcd_zero_left, Int.zero_mul, Int.zero_add, Int.one_mul]
  | N + 1, a, b, h => by
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, 1, ?_⟩
      rw [Nat.gcd_zero_left, Int.zero_mul, Int.zero_add, Int.one_mul]
    · have hmod : b % a < a := Nat.mod_lt b (by omega)
      rcases bezout_gcd_aux N (b % a) a (by omega) with ⟨u, v, huv⟩
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hdivmod : Int.ofNat (b % a) = Int.ofNat b - Int.ofNat (b / a) * Int.ofNat a := by
        have hdm : a * (b / a) + b % a = b := Nat.div_add_mod b a
        have hdm' : Int.ofNat a * Int.ofNat (b / a) + Int.ofNat (b % a) = Int.ofNat b := by
          change Int.ofNat (a * (b / a) + b % a) = Int.ofNat b
          rw [hdm]
        rw [Int.mul_comm (Int.ofNat (b / a))]
        omega
      refine ⟨v - u * Int.ofNat (b / a), u, ?_⟩
      rw [hgcd, ← huv, hdivmod, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      omega

private theorem bezout_coprime (a b : Nat) (hg : Nat.gcd a b = 1) :
    ∃ u v : Int, u * Int.ofNat a + v * Int.ofNat b = 1 := by
  rcases bezout_gcd_aux a a b (Nat.le_refl a) with ⟨u, v, huv⟩
  rw [hg] at huv
  exact ⟨u, v, huv⟩

private theorem coprime_pow_right {a b : Nat} (h : Nat.gcd a b = 1) :
    ∀ k : Nat, Nat.gcd a (b ^ k) = 1
  | 0 => Nat.gcd_one_right a
  | k + 1 => by
    rw [Nat.pow_succ]
    have ih := coprime_pow_right h k
    rcases bezout_coprime a (b ^ k) ih with ⟨u1, v1, h1⟩
    rcases bezout_coprime a b h with ⟨u2, v2, h2⟩
    have hmul : (u1 * Int.ofNat a + v1 * Int.ofNat (b ^ k)) * (u2 * Int.ofNat a + v2 * Int.ofNat b) = 1 := by
      rw [h1, h2]; rfl
    let g := Nat.gcd a (b ^ k * b)
    rcases Nat.gcd_dvd_left a (b ^ k * b) with ⟨qa, hqa⟩
    rcases Nat.gcd_dvd_right a (b ^ k * b) with ⟨qb, hqb⟩
    have ha : Int.ofNat a = Int.ofNat g * Int.ofNat qa := by
      change Int.ofNat a = Int.ofNat (g * qa); exact congrArg Int.ofNat hqa
    have hb : Int.ofNat (b ^ k) * Int.ofNat b = Int.ofNat g * Int.ofNat qb := by
      change Int.ofNat (b ^ k * b) = Int.ofNat (g * qb); exact congrArg Int.ofNat hqb
    have hq_eq : Int.ofNat g * ((u1 * (u2 * Int.ofNat a + v2 * Int.ofNat b) + v1 * Int.ofNat (b ^ k) * u2) * Int.ofNat qa +
        (v1 * v2) * Int.ofNat qb) = 1 := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (Int.ofNat g), Int.mul_assoc, ← ha,
        ← Int.mul_assoc (Int.ofNat g), Int.mul_comm (Int.ofNat g), Int.mul_assoc (v1 * v2), ← hb,
        ← hmul]
      have e1 : u1 * Int.ofNat a * (u2 * Int.ofNat a + v2 * Int.ofNat b) =
          u1 * (u2 * Int.ofNat a + v2 * Int.ofNat b) * Int.ofNat a := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a), ← Int.mul_assoc]
      have e2 : v1 * Int.ofNat (b ^ k) * (u2 * Int.ofNat a) =
          v1 * Int.ofNat (b ^ k) * u2 * Int.ofNat a := (Int.mul_assoc _ _ _).symm
      have e3 : v1 * Int.ofNat (b ^ k) * (v2 * Int.ofNat b) =
          v1 * v2 * (Int.ofNat (b ^ k) * Int.ofNat b) := by
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (Int.ofNat (b ^ k)),
          Int.mul_comm (Int.ofNat (b ^ k)) v2, Int.mul_assoc]
      rw [Int.add_mul (u1 * Int.ofNat a), Int.mul_add (v1 * Int.ofNat (b ^ k)), e1, e2, e3,
        ← Int.add_assoc, ← Int.add_mul]
    have hg_pos : g > 0 := by
      apply Classical.byContradiction; intro hc
      have hz : g = 0 := by omega
      have h0 : Int.ofNat g = 0 := by rw [hz]; rfl
      rw [h0, Int.zero_mul] at hq_eq
      exact absurd hq_eq (by decide)
    have hg_le : g ≤ 1 := by
      apply Classical.byContradiction; intro hgt
      generalize hq_def : ((u1 * (u2 * Int.ofNat a + v2 * Int.ofNat b) + v1 * Int.ofNat (b ^ k) * u2) * Int.ofNat qa +
        (v1 * v2) * Int.ofNat qb) = q at hq_eq
      cases q with
      | ofNat n =>
        have hnat : g * n = 1 := Int.ofNat.inj hq_eq
        cases n with
        | zero => rw [Nat.mul_zero] at hnat; omega
        | succ m =>
          have : g * (m + 1) ≥ 2 := by rw [Nat.mul_add, Nat.mul_one]; omega
          omega
      | negSucc n =>
        have hneg : Int.ofNat g * Int.negSucc n = -Int.ofNat (g * (n + 1)) := by
          change Int.ofNat g * (-Int.ofNat (n + 1)) = -Int.ofNat (g * (n + 1))
          rw [Int.mul_neg]; rfl
        rw [hneg] at hq_eq
        change -((g * (n + 1) : Nat) : Int) = 1 at hq_eq
        omega
    change g = 1
    omega

private theorem prufer_divisible_aux (p : Nat) (hp : IsPrimeNat p) :
    ∀ (N n : Nat), n ≤ N → n > 0 →
      ∀ x : (pruferGrp p).carrier, ∃ y : (pruferGrp p).carrier, nsmul (pruferGrp p) n y = x
  | 0, _, hle, hpos, _ => absurd (Nat.lt_of_lt_of_le hpos hle) (Nat.lt_irrefl 0)
  | N + 1, n, hle, hpos, x => by
    by_cases hd : p ∣ n
    · rcases hd with ⟨m, hm⟩
      have hm_pos : m > 0 := by
        apply Classical.byContradiction; intro hc
        have hm0 : m = 0 := by omega
        rw [hm0, Nat.mul_zero] at hm; omega
      have hm_le : m ≤ N := by
        have hp2 := hp.1
        have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
        omega
      rcases prufer_p_divisible p x with ⟨z, hz⟩
      rcases prufer_divisible_aux p hp N m hm_le hm_pos z with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [hm, nsmul_mul_nat, hy, hz]
    · induction x using Quot.ind with | _ r =>
      have hcop : Nat.gcd n (p ^ r.2) = 1 :=
        coprime_pow_right (nat_coprime_prime_of_not_dvd hp hd) r.2
      rcases bezout_coprime n (p ^ r.2) hcop with ⟨u, v, huv⟩
      refine ⟨Quot.mk (PruferRel p) (u * r.1, r.2), ?_⟩
      rw [prufer_nsmul_mk]
      apply Quot.sound
      refine ⟨-v * r.1, ?_⟩
      have hpow : Int.ofNat (p ^ (r.2 + r.2)) = Int.ofNat (p ^ r.2) * Int.ofNat (p ^ r.2) := by
        rw [Nat.pow_add]; rfl
      rw [hpow]
      have hmul : Int.ofNat n * (u * r.1) - r.1 = (-v * r.1) * Int.ofNat (p ^ r.2) := by
        have h1 : Int.ofNat n * u - 1 = -v * Int.ofNat (p ^ r.2) := by
          have : Int.ofNat n * u = u * Int.ofNat n := Int.mul_comm _ _
          rw [this, Int.neg_mul]; omega
        calc Int.ofNat n * (u * r.1) - r.1
            = (Int.ofNat n * u - 1) * r.1 := by rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
          _ = (-v * Int.ofNat (p ^ r.2)) * r.1 := by rw [h1]
          _ = (-v * r.1) * Int.ofNat (p ^ r.2) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ r.2)) r.1, ← Int.mul_assoc]
      calc Int.ofNat n * (u * r.1) * Int.ofNat (p ^ r.2) - r.1 * Int.ofNat (p ^ r.2)
          = (Int.ofNat n * (u * r.1) - r.1) * Int.ofNat (p ^ r.2) := (Int.sub_mul _ _ _).symm
        _ = (-v * r.1) * Int.ofNat (p ^ r.2) * Int.ofNat (p ^ r.2) := by rw [hmul]
        _ = (-v * r.1) * (Int.ofNat (p ^ r.2) * Int.ofNat (p ^ r.2)) := Int.mul_assoc _ _ _

private theorem prufer_divisible (p : Nat) (hp : IsPrimeNat p) (n : Nat) (hn : n > 0)
    (x : (pruferGrp p).carrier) : ∃ y, nsmul (pruferGrp p) n y = x :=
  prufer_divisible_aux p hp n n (Nat.le_refl n) hn x

private theorem prufer_ptorsion_finite (p : Nat) (hp : p ≥ 2) :
    IsFiniteType (PTorsion p (pruferGrp p)) := by
  let gen : Fin p → PTorsion p (pruferGrp p) := fun r =>
    ⟨Quot.mk (PruferRel p) (Int.ofNat r.val, 1), by
      rw [prufer_nsmul_mk]
      apply Quot.sound
      refine ⟨Int.ofNat r.val, ?_⟩
      change (Int.ofNat p * Int.ofNat r.val) * Int.ofNat (p ^ 0) - 0 * Int.ofNat (p ^ 1) =
        Int.ofNat r.val * Int.ofNat (p ^ (1 + 0))
      have h1 : Int.ofNat (p ^ 0) = 1 := rfl
      have h3 : p ^ (1 + 0) = p := Nat.pow_one p
      rw [h1, h3, Int.zero_mul, Int.sub_zero, Int.mul_one, Int.mul_comm]⟩
  refine ⟨p, gen, fun x => ?_⟩
  rcases x with ⟨c, hc⟩
  induction c using Quot.ind with | _ r =>
  rw [prufer_nsmul_mk] at hc
  have hrel := quot_exact (pruferRel_equiv p hp) hc
  rcases hrel with ⟨q, hq⟩
  change (Int.ofNat p * r.1) * Int.ofNat (p ^ 0) - 0 * Int.ofNat (p ^ r.2) =
    q * Int.ofNat (p ^ (r.2 + 0)) at hq
  have h1 : Int.ofNat (p ^ 0) = 1 := rfl
  have h2 : r.2 + 0 = r.2 := Nat.add_zero r.2
  rw [h1, h2, Int.zero_mul, Int.sub_zero, Int.mul_one] at hq
  have hp_pos : (0 : Int) < Int.ofNat p := by change (0 : Int) < (p : Int); omega
  have hmod_nonneg : 0 ≤ q % Int.ofNat p := Int.emod_nonneg q (by omega)
  have hmod_lt_int : q % Int.ofNat p < Int.ofNat p := Int.emod_lt_of_pos q hp_pos
  have htoNat : Int.ofNat (q % Int.ofNat p).toNat = q % Int.ofNat p := Int.toNat_of_nonneg hmod_nonneg
  have hmod_lt : (q % Int.ofNat p).toNat < p := Int.ofNat_lt.mp (htoNat.symm ▸ hmod_lt_int)
  refine ⟨⟨(q % Int.ofNat p).toNat, hmod_lt⟩, ?_⟩
  apply Subtype.ext
  change Quot.mk (PruferRel p) (Int.ofNat (q % Int.ofNat p).toNat, 1) = Quot.mk (PruferRel p) r
  apply Quot.sound
  refine ⟨-(q / Int.ofNat p), ?_⟩
  have hdivmod : Int.ofNat p * (q / Int.ofNat p) + q % Int.ofNat p = q := Int.mul_ediv_add_emod q (Int.ofNat p)
  have hpow1 : Int.ofNat (p ^ 1) = Int.ofNat p := by rw [Nat.pow_one]
  have hpow2 : Int.ofNat (p ^ (1 + r.2)) = Int.ofNat p * Int.ofNat (p ^ r.2) := by
    rw [Nat.pow_add, Nat.pow_one]; rfl
  rw [htoNat, hpow1, hpow2]
  have hmul : r.1 * Int.ofNat p = q * Int.ofNat (p ^ r.2) := by rw [Int.mul_comm, hq]
  rw [hmul, ← Int.sub_mul]
  have hdiff : q % Int.ofNat p - q = -(q / Int.ofNat p) * Int.ofNat p := by
    rw [Int.neg_mul, Int.mul_comm (q / Int.ofNat p)]; omega
  rw [hdiff, Int.mul_assoc]

/-! ### Section 3: Zorn's Lemma & Baer's Criterion (Injectivity of Divisible Groups) -/

private structure PartialExt (B E : AbGrp) where
  dom : B.carrier → Prop
  zero_mem : dom B.zero
  add_mem : ∀ {x y}, dom x → dom y → dom (B.add x y)
  neg_mem : ∀ {x}, dom x → dom (B.neg x)
  fn : (x : B.carrier) → dom x → E.carrier
  map_add : ∀ {x y} (hx : dom x) (hy : dom y),
    fn (B.add x y) (add_mem hx hy) = E.add (fn x hx) (fn y hy)

private def ExtLeClean {B E : AbGrp} (p1 p2 : PartialExt B E) : Prop :=
  ∃ hsub : ∀ x, p1.dom x → p2.dom x, ∀ x (hx : p1.dom x), p2.fn x (hsub x hx) = p1.fn x hx

private theorem extLe_refl {B E : AbGrp} (p : PartialExt B E) : ExtLeClean p p :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

private theorem extLe_trans {B E : AbGrp} {p1 p2 p3 : PartialExt B E}
    (h12 : ExtLeClean p1 p2) (h23 : ExtLeClean p2 p3) : ExtLeClean p1 p3 :=
  ⟨fun x hx => h23.1 x (h12.1 x hx), fun x hx => (h23.2 x (h12.1 x hx)).trans (h12.2 x hx)⟩

private theorem extLe_antisymm {B E : AbGrp} {p1 p2 : PartialExt B E}
    (h12 : ExtLeClean p1 p2) (h21 : ExtLeClean p2 p1) : p1 = p2 := by
  have hdom : p1.dom = p2.dom := funext fun x => propext ⟨h12.1 x, h21.1 x⟩
  cases p1 with | mk d1 z1 a1 n1 f1 m1 =>
  cases p2 with | mk d2 z2 a2 n2 f2 m2 =>
  dsimp only at hdom
  subst hdom
  have hfn : f1 = f2 := funext fun x => funext fun hx => (h12.2 x hx).symm
  subst hfn
  rfl

private def IsChain {α : Type} (le : α → α → Prop) (C : α → Prop) : Prop :=
  ∀ x y, C x → C y → le x y ∨ le y x

private theorem zorn_poset {α : Type} (le : α → α → Prop)
    (hrefl : ∀ x, le x x)
    (htrans : ∀ {x y z}, le x y → le y z → le x z)
    (hantisymm : ∀ {x y}, le x y → le y x → x = y)
    (hchain : ∀ C : α → Prop, IsChain le C → ∃ u, ∀ x, C x → le x u) :
    ∃ m : α, ∀ x, le m x → x = m := by
  apply Classical.byContradiction
  intro hno
  have hstrict : ∀ C : α → Prop, IsChain le C → ∃ u, (∀ x, C x → le x u) ∧ ¬ C u := by
    intro C hC
    rcases hchain C hC with ⟨u, hu⟩
    by_cases hCu : C u
    · have hex : ∃ v, le u v ∧ v ≠ u := by
        apply Classical.byContradiction; intro hmax
        apply hno
        exact ⟨u, fun x hux => Classical.byContradiction fun hne => hmax ⟨x, hux, hne⟩⟩
      rcases hex with ⟨v, huv, hvne⟩
      refine ⟨v, fun x hx => htrans (hu x hx) huv, fun hCv => ?_⟩
      exact hvne (hantisymm (hu v hCv) huv)
    · exact ⟨u, hu, hCu⟩
  let g : { C : α → Prop // IsChain le C } → α := fun C => Classical.choose (hstrict C.1 C.2)
  have hg_ub : ∀ (C : { C : α → Prop // IsChain le C }) (x : α), C.1 x → le x (g C) :=
    fun C => (Classical.choose_spec (hstrict C.1 C.2)).1
  have hg_nmem : ∀ (C : { C : α → Prop // IsChain le C }), ¬ C.1 (g C) :=
    fun C => (Classical.choose_spec (hstrict C.1 C.2)).2
  let lt : α → α → Prop := fun x y => le x y ∧ x ≠ y
  let initSeg : (α → Prop) → α → (α → Prop) := fun C x y => C y ∧ lt y x
  let IsConforming : (α → Prop) → Prop := fun C =>
    IsChain le C ∧
    (∀ S : α → Prop, (∀ x, S x → C x) → (∃ x, S x) →
      ∃ m, S m ∧ ∀ x, S x → le m x) ∧
    (∀ x, C x → ∀ hI : IsChain le (initSeg C x), x = g ⟨initSeg C x, hI⟩)
  have hinit_chain : ∀ C, IsChain le C → ∀ x, IsChain le (initSeg C x) :=
    fun C hC x a b ha hb => hC a b ha.1 hb.1
  have hcomp : ∀ A B, IsConforming A → IsConforming B →
      (∀ x, A x → B x ∧ (∀ y, B y → lt y x → A y)) ∨
      (∀ x, B x → A x ∧ (∀ y, A y → lt y x → B y)) := by
    intro A B hA hB
    let I : α → Prop := fun x => A x ∧ B x ∧ ∀ y, (A y ∧ lt y x) ↔ (B y ∧ lt y x)
    have hI_down_A : ∀ x y, I x → A y → lt y x → I y := fun x y hx hyA hyx => by
      have hyB : B y := ((hx.2.2 y).mp ⟨hyA, hyx⟩).1
      refine ⟨hyA, hyB, fun z => ⟨fun ⟨hzA, hzy⟩ => ?_, fun ⟨hzB, hzy⟩ => ?_⟩⟩
      · have hzx : lt z x := ⟨htrans hzy.1 hyx.1, fun h => hzy.2 (hantisymm hzy.1 (h ▸ hyx.1))⟩
        exact ⟨((hx.2.2 z).mp ⟨hzA, hzx⟩).1, hzy⟩
      · have hzx : lt z x := ⟨htrans hzy.1 hyx.1, fun h => hzy.2 (hantisymm hzy.1 (h ▸ hyx.1))⟩
        exact ⟨((hx.2.2 z).mpr ⟨hzB, hzx⟩).1, hzy⟩
    by_cases hA_ex : ∃ x, A x ∧ ¬ I x
    · by_cases hB_ex : ∃ x, B x ∧ ¬ I x
      · rcases hA.2.1 (fun x => A x ∧ ¬ I x) (fun _ h => h.1) hA_ex with ⟨a0, ⟨ha0A, ha0nI⟩, ha0min⟩
        rcases hB.2.1 (fun x => B x ∧ ¬ I x) (fun _ h => h.1) hB_ex with ⟨b0, ⟨hb0B, hb0nI⟩, hb0min⟩
        have hsegA : initSeg A a0 = I := funext fun z => propext ⟨fun ⟨hzA, hza0⟩ =>
          Classical.byContradiction fun hznI =>
            hza0.2 (hantisymm hza0.1 (ha0min z ⟨hzA, hznI⟩)),
          fun hzI => ⟨hzI.1, by
            rcases hA.1 z a0 hzI.1 ha0A with hle | hle
            · exact ⟨hle, fun h => ha0nI (h ▸ hzI)⟩
            · exfalso
              have hlt : lt a0 z := ⟨hle, fun h => ha0nI (h ▸ hzI)⟩
              exact ha0nI (hI_down_A z a0 hzI ha0A hlt)⟩⟩
        have hsegB : initSeg B b0 = I := funext fun z => propext ⟨fun ⟨hzB, hzb0⟩ =>
          Classical.byContradiction fun hznI =>
            hzb0.2 (hantisymm hzb0.1 (hb0min z ⟨hzB, hznI⟩)),
          fun hzI => ⟨hzI.2.1, by
            rcases hB.1 z b0 hzI.2.1 hb0B with hle | hle
            · exact ⟨hle, fun h => hb0nI (h ▸ hzI)⟩
            · exfalso
              have hlt : lt b0 z := ⟨hle, fun h => hb0nI (h ▸ hzI)⟩
              have ha0' : A b0 := ((hzI.2.2 b0).mpr ⟨hb0B, hlt⟩).1
              exact hb0nI (hI_down_A z b0 hzI ha0' hlt)⟩⟩
        have hI_chain : IsChain le I := hsegA ▸ hinit_chain A hA.1 a0
        have ha0_eq : a0 = g ⟨I, hI_chain⟩ :=
          (hA.2.2 a0 ha0A (hinit_chain A hA.1 a0)).trans (congrArg g (Subtype.ext hsegA))
        have hb0_eq : b0 = g ⟨I, hI_chain⟩ :=
          (hB.2.2 b0 hb0B (hinit_chain B hB.1 b0)).trans (congrArg g (Subtype.ext hsegB))
        have hab : a0 = b0 := ha0_eq.trans hb0_eq.symm
        exfalso
        apply ha0nI
        refine ⟨ha0A, hab ▸ hb0B, fun z => ?_⟩
        have h1 : (A z ∧ lt z a0) ↔ I z := congrFun hsegA z ▸ Iff.rfl
        have h2 : (B z ∧ lt z b0) ↔ I z := congrFun hsegB z ▸ Iff.rfl
        rw [← hab] at h2
        exact h1.trans h2.symm
      · right
        intro x hxB
        have hxI : I x := Classical.byContradiction fun hn => hB_ex ⟨x, hxB, hn⟩
        exact ⟨hxI.1, fun y hyA hyx => ((hxI.2.2 y).mp ⟨hyA, hyx⟩).1⟩
    · left
      intro x hxA
      have hxI : I x := Classical.byContradiction fun hn => hA_ex ⟨x, hxA, hn⟩
      exact ⟨hxI.2.1, fun y hyB hyx => ((hxI.2.2 y).mpr ⟨hyB, hyx⟩).1⟩
  let U : α → Prop := fun x => ∃ C, IsConforming C ∧ C x
  have hU_chain : IsChain le U := fun x y ⟨Cx, hCx, hx⟩ ⟨Cy, hCy, hy⟩ => by
    rcases hcomp Cx Cy hCx hCy with h | h
    · exact hCy.1 x y (h x hx).1 hy
    · exact hCx.1 x y hx (h y hy).1
  have hU_wf : ∀ S : α → Prop, (∀ x, S x → U x) → (∃ x, S x) →
      ∃ m, S m ∧ ∀ x, S x → le m x := by
    intro S hSU ⟨x0, hx0⟩
    rcases hSU x0 hx0 with ⟨C0, hC0, hx0C0⟩
    rcases hC0.2.1 (fun x => S x ∧ C0 x) (fun _ h => h.2) ⟨x0, hx0, hx0C0⟩ with ⟨m, ⟨hmS, hmC0⟩, hmmin⟩
    refine ⟨m, hmS, fun x hxS => ?_⟩
    rcases hSU x hxS with ⟨Cx, hCx, hxCx⟩
    rcases hcomp C0 Cx hC0 hCx with h | h
    · rcases hCx.1 m x (h m hmC0).1 hxCx with hle | hle
      · exact hle
      · by_cases heq : x = m
        · rw [heq]; exact hrefl m
        · have hxC0 : C0 x := (h m hmC0).2 x hxCx ⟨hle, heq⟩
          exact hmmin x ⟨hxS, hxC0⟩
    · exact hmmin x ⟨hxS, (h x hxCx).1⟩
  have hU_conf : IsConforming U := by
    refine ⟨hU_chain, hU_wf, fun x ⟨C, hC, hxC⟩ hIU => ?_⟩
    have hseg : initSeg U x = initSeg C x := funext fun y => propext ⟨fun ⟨⟨Cy, hCy, hyCy⟩, hyx⟩ => by
      rcases hcomp C Cy hC hCy with h | h
      · exact ⟨(h x hxC).2 y hyCy hyx, hyx⟩
      · exact ⟨(h y hyCy).1, hyx⟩,
      fun ⟨hyC, hyx⟩ => ⟨⟨C, hC, hyC⟩, hyx⟩⟩
    exact (hC.2.2 x hxC (hinit_chain C hC.1 x)).trans (congrArg g (Subtype.ext hseg.symm))
  let u := g ⟨U, hU_chain⟩
  have hu_ub : ∀ x, U x → le x u := hg_ub ⟨U, hU_chain⟩
  have hu_nmem : ¬ U u := hg_nmem ⟨U, hU_chain⟩
  let U' : α → Prop := fun x => U x ∨ x = u
  have hU'_chain : IsChain le U' := fun x y hx hy => by
    rcases hx with hxU | rfl
    · rcases hy with hyU | rfl
      · exact hU_chain x y hxU hyU
      · exact Or.inl (hu_ub x hxU)
    · rcases hy with hyU | rfl
      · exact Or.inr (hu_ub y hyU)
      · exact Or.inl (hrefl u)
  have hU'_conf : IsConforming U' := by
    refine ⟨hU'_chain, fun S hSU' ⟨x0, hx0⟩ => ?_, fun x hxU' hIU' => ?_⟩
    · by_cases hexU : ∃ x, S x ∧ U x
      · rcases hU_wf (fun x => S x ∧ U x) (fun _ h => h.2) hexU with ⟨m, ⟨hmS, hmU⟩, hmmin⟩
        refine ⟨m, hmS, fun x hxS => ?_⟩
        rcases hSU' x hxS with hxU | rfl
        · exact hmmin x ⟨hxS, hxU⟩
        · exact hu_ub m hmU
      · refine ⟨u, ?_, fun x hxS => ?_⟩
        · rcases hSU' x0 hx0 with hx0U | rfl
          · exact absurd ⟨x0, hx0, hx0U⟩ hexU
          · exact hx0
        · rcases hSU' x hxS with hxU | rfl
          · exact absurd ⟨x, hxS, hxU⟩ hexU
          · exact hrefl u
    · rcases hxU' with hxU | rfl
      · have hseg : initSeg U' x = initSeg U x := funext fun y => propext ⟨fun ⟨hyU', hyx⟩ => by
          rcases hyU' with hyU | rfl
          · exact ⟨hyU, hyx⟩
          · exfalso; exact hyx.2 (hantisymm hyx.1 (hu_ub x hxU)),
          fun ⟨hyU, hyx⟩ => ⟨Or.inl hyU, hyx⟩⟩
        exact (hU_conf.2.2 x hxU (hinit_chain U hU_chain x)).trans (congrArg g (Subtype.ext hseg.symm))
      · have hseg : initSeg U' u = U := funext fun y => propext ⟨fun ⟨hyU', hyu⟩ => by
          rcases hyU' with hyU | rfl
          · exact hyU
          · exact absurd rfl hyu.2,
          fun hyU => ⟨Or.inl hyU, ⟨hu_ub y hyU, fun h => hu_nmem (h ▸ hyU)⟩⟩⟩
        exact congrArg g (Subtype.ext hseg.symm)
  exact hu_nmem ⟨U', hU'_conf, Or.inr rfl⟩

private theorem divisible_extend {B E : AbGrp}
    (hdiv : ∀ n : Nat, n > 0 → ∀ e : E.carrier, ∃ d : E.carrier, nsmul E n d = e)
    (P0 : PartialExt B E) :
    ∃ F : AbHom B E, ∀ x (hx : P0.dom x), F.toFun x = P0.fn x hx := by
  let S := { P : PartialExt B E // ExtLeClean P0 P }
  let le : S → S → Prop := fun a b => ExtLeClean a.1 b.1
  have hchain : ∀ C : S → Prop, IsChain le C → ∃ u : S, ∀ x, C x → le x u := by
    intro C hC
    by_cases hne : ∃ c : S, C c
    · let domU : B.carrier → Prop := fun x => ∃ c : S, C c ∧ c.1.dom x
      have hzero : domU B.zero := by
        rcases hne with ⟨c0, hc0⟩; exact ⟨c0, hc0, c0.1.zero_mem⟩
      have hadd : ∀ {x y}, domU x → domU y → domU (B.add x y) := by
        intro x y ⟨cx, hcx, hx⟩ ⟨cy, hcy, hy⟩
        rcases hC cx cy hcx hcy with hxy | hyx
        · exact ⟨cy, hcy, cy.1.add_mem (hxy.1 x hx) hy⟩
        · exact ⟨cx, hcx, cx.1.add_mem hx (hyx.1 y hy)⟩
      have hneg : ∀ {x}, domU x → domU (B.neg x) := by
        intro x ⟨cx, hcx, hx⟩; exact ⟨cx, hcx, cx.1.neg_mem hx⟩
      let fnU : (x : B.carrier) → domU x → E.carrier := fun x hx =>
        (Classical.choose hx).1.fn x (Classical.choose_spec hx).2
      have hfnU_eq : ∀ (x : B.carrier) (hx : domU x) (c : S) (hc : C c) (hxc : c.1.dom x),
          fnU x hx = c.1.fn x hxc := by
        intro x hx c hc hxc
        dsimp only [fnU]
        let c0 := Classical.choose hx
        have hc0 : C c0 ∧ c0.1.dom x := Classical.choose_spec hx
        rcases hC c0 c hc0.1 hc with h1 | h2
        · exact (h1.2 x hc0.2).symm
        · exact h2.2 x hxc
      let PU : PartialExt B E :=
        { dom := domU
          zero_mem := hzero
          add_mem := hadd
          neg_mem := hneg
          fn := fnU
          map_add := fun {x y} hx hy => by
            rcases hx with ⟨cx, hcx, hxc⟩
            rcases hy with ⟨cy, hcy, hyc⟩
            rcases hC cx cy hcx hcy with hxy | hyx
            · have hxy' := hxy.1 x hxc
              rw [hfnU_eq (B.add x y) (hadd ⟨cx, hcx, hxc⟩ ⟨cy, hcy, hyc⟩) cy hcy (cy.1.add_mem hxy' hyc),
                hfnU_eq x ⟨cx, hcx, hxc⟩ cy hcy hxy',
                hfnU_eq y ⟨cy, hcy, hyc⟩ cy hcy hyc]
              exact cy.1.map_add hxy' hyc
            · have hyx' := hyx.1 y hyc
              rw [hfnU_eq (B.add x y) (hadd ⟨cx, hcx, hxc⟩ ⟨cy, hcy, hyc⟩) cx hcx (cx.1.add_mem hxc hyx'),
                hfnU_eq x ⟨cx, hcx, hxc⟩ cx hcx hxc,
                hfnU_eq y ⟨cy, hcy, hyc⟩ cx hcx hyx']
              exact cx.1.map_add hxc hyx' }
      rcases hne with ⟨c0, hc0⟩
      have hU_ge : ∀ c : S, C c → ExtLeClean c.1 PU := fun c hc =>
        ⟨fun x hx => ⟨c, hc, hx⟩, fun x hx => hfnU_eq x ⟨c, hc, hx⟩ c hc hx⟩
      exact ⟨⟨PU, extLe_trans c0.2 (hU_ge c0 hc0)⟩, hU_ge⟩
    · refine ⟨⟨P0, extLe_refl P0⟩, fun x hx => absurd ⟨x, hx⟩ hne⟩
  rcases zorn_poset le (fun a => extLe_refl a.1) (fun h1 h2 => extLe_trans h1 h2)
    (fun h1 h2 => Subtype.ext (extLe_antisymm h1 h2)) hchain with ⟨M, hMmax⟩
  have hfull : ∀ b : B.carrier, M.1.dom b := by
    intro b
    apply Classical.byContradiction
    intro hbn
    have hM_eq : ∀ {x y : B.carrier} (hx : M.1.dom x) (hy : M.1.dom y), x = y → M.1.fn x hx = M.1.fn y hy := by
      intro x y hx hy hxy; subst hxy; rfl
    have hM_zero : M.1.fn B.zero M.1.zero_mem = E.zero := by
      have h := M.1.map_add M.1.zero_mem M.1.zero_mem
      have hz := hM_eq (M.1.add_mem M.1.zero_mem M.1.zero_mem) M.1.zero_mem (B.zero_add B.zero)
      rw [hz] at h
      apply ab_add_left_cancel E (a := M.1.fn B.zero M.1.zero_mem)
      rw [ab_add_zero]
      exact h.symm
    have hM_neg : ∀ {x} (hx : M.1.dom x), M.1.fn (B.neg x) (M.1.neg_mem hx) = E.neg (M.1.fn x hx) := by
      intro x hx
      apply ab_add_left_cancel E (a := M.1.fn x hx)
      rw [ab_add_right_neg, ← M.1.map_add hx (M.1.neg_mem hx)]
      rw [hM_eq (M.1.add_mem hx (M.1.neg_mem hx)) M.1.zero_mem (ab_add_right_neg B x), hM_zero]
    have hM_nsmul : ∀ (n : Nat) {x} (hx : M.1.dom x) (hnx : M.1.dom (nsmul B n x)),
        M.1.fn (nsmul B n x) hnx = nsmul E n (M.1.fn x hx) := by
      intro n
      induction n with
      | zero => intro _ _ _; exact hM_zero
      | succ k ih =>
        intro x hx hkx
        have hprev : M.1.dom (nsmul B k x) := by
          have heq : nsmul B k x = B.add (nsmul B (k + 1) x) (B.neg x) := by
            change nsmul B k x = B.add (B.add (nsmul B k x) x) (B.neg x)
            rw [B.add_assoc, ab_add_right_neg, ab_add_zero]
          rw [heq]; exact M.1.add_mem hkx (M.1.neg_mem hx)
        exact (M.1.map_add hprev hx).trans (congrArg (fun t => E.add t (M.1.fn x hx)) (ih hx hprev))
    have hM_zsmul : ∀ (k : Int) {x} (hx : M.1.dom x) (hkx : M.1.dom (zsmul B k x)),
        M.1.fn (zsmul B k x) hkx = zsmul E k (M.1.fn x hx) := by
      intro k x hx hkx
      cases k with
      | ofNat n => exact hM_nsmul n hx hkx
      | negSucc n =>
        have hpos : M.1.dom (nsmul B (n + 1) x) := by
          have : nsmul B (n + 1) x = B.neg (B.neg (nsmul B (n + 1) x)) := (ab_neg_neg B _).symm
          rw [this]; exact M.1.neg_mem hkx
        exact (hM_neg hpos).trans (congrArg E.neg (hM_nsmul (n + 1) hx hpos))
    have hex_e : ∃ e : E.carrier, ∀ (k : Int) (hk : M.1.dom (zsmul B k b)),
        M.1.fn (zsmul B k b) hk = zsmul E k e := by
      by_cases hpos : ∃ n : Nat, n > 0 ∧ M.1.dom (nsmul B n b)
      · have hmin : ∃ n0 : Nat, n0 > 0 ∧ M.1.dom (nsmul B n0 b) ∧
            ∀ m : Nat, m > 0 → M.1.dom (nsmul B m b) → n0 ≤ m := by
          have haux : ∀ (N : Nat), (∃ n, n ≤ N ∧ n > 0 ∧ M.1.dom (nsmul B n b)) →
              ∃ n0, n0 > 0 ∧ M.1.dom (nsmul B n0 b) ∧
                ∀ m, m > 0 → M.1.dom (nsmul B m b) → n0 ≤ m := by
            intro N
            induction N with
            | zero => intro ⟨n, h1, h2, _⟩; omega
            | succ K ih =>
              intro ⟨n, h1, h2, h3⟩
              by_cases hexK : ∃ n', n' ≤ K ∧ n' > 0 ∧ M.1.dom (nsmul B n' b)
              · exact ih hexK
              · refine ⟨K + 1, by omega, ?_, fun m hm1 hm2 =>
                  Classical.byContradiction fun hlt => hexK ⟨m, by omega, hm1, hm2⟩⟩
                have heq : n = K + 1 :=
                  Classical.byContradiction fun hne => hexK ⟨n, by omega, h2, h3⟩
                rw [← heq]; exact h3
          rcases hpos with ⟨n, hn1, hn2⟩
          exact haux n ⟨n, Nat.le_refl n, hn1, hn2⟩
        rcases hmin with ⟨n0, hn0_pos, hn0_mem, hn0_min⟩
        rcases hdiv n0 hn0_pos (M.1.fn (nsmul B n0 b) hn0_mem) with ⟨e, he⟩
        refine ⟨e, fun k hk => ?_⟩
        have hn0_int : (0 : Int) < Int.ofNat n0 := by change (0 : Int) < (n0 : Int); omega
        have hmod_nonneg : 0 ≤ k % Int.ofNat n0 := Int.emod_nonneg k (by omega)
        have hmod_lt : k % Int.ofNat n0 < Int.ofNat n0 := Int.emod_lt_of_pos k hn0_int
        have htoNat : Int.ofNat (k % Int.ofNat n0).toNat = k % Int.ofNat n0 := Int.toNat_of_nonneg hmod_nonneg
        have hr_mem : M.1.dom (nsmul B (k % Int.ofNat n0).toNat b) := by
          have hdivmod : Int.ofNat n0 * (k / Int.ofNat n0) + k % Int.ofNat n0 = k :=
            Int.mul_ediv_add_emod k (Int.ofNat n0)
          have hsub : Int.ofNat (k % Int.ofNat n0).toNat = k + (-(k / Int.ofNat n0)) * Int.ofNat n0 := by
            rw [htoNat, Int.neg_mul, Int.mul_comm (k / Int.ofNat n0)]; omega
          have h1 : nsmul B (k % Int.ofNat n0).toNat b =
              B.add (zsmul B k b) (zsmul B (-(k / Int.ofNat n0)) (nsmul B n0 b)) := by
            rw [← zsmul_ofNat B, hsub, zsmul_add, zsmul_mul, zsmul_ofNat]
          rw [h1]
          have hq_mem : ∀ q : Int, M.1.dom (zsmul B q (nsmul B n0 b)) := by
            intro q
            cases q with
            | ofNat t =>
              induction t with
              | zero => exact M.1.zero_mem
              | succ s ihs => exact M.1.add_mem ihs hn0_mem
            | negSucc t =>
              apply M.1.neg_mem
              induction (t + 1) with
              | zero => exact M.1.zero_mem
              | succ s ihs => exact M.1.add_mem ihs hn0_mem
          exact M.1.add_mem hk (hq_mem _)
        have hr_zero : (k % Int.ofNat n0).toNat = 0 := by
          apply Classical.byContradiction; intro hne
          have hge := hn0_min _ (by omega) hr_mem
          have hlt_nat : (k % Int.ofNat n0).toNat < n0 := Int.ofNat_lt.mp (htoNat.symm ▸ hmod_lt)
          omega
        have hk_eq : k = (k / Int.ofNat n0) * Int.ofNat n0 := by
          have hmod0 : k % Int.ofNat n0 = 0 := by
            rw [← htoNat, hr_zero]; rfl
          have hdivmod := Int.mul_ediv_add_emod k (Int.ofNat n0)
          rw [hmod0, Int.add_zero, Int.mul_comm] at hdivmod
          exact hdivmod.symm
        have hzk : zsmul B k b = zsmul B (k / Int.ofNat n0) (nsmul B n0 b) := by
          conv => lhs; rw [hk_eq]
          rw [zsmul_mul, zsmul_ofNat]
        have hzm : M.1.dom (zsmul B (k / Int.ofNat n0) (nsmul B n0 b)) := hzk ▸ hk
        have hstep : M.1.fn (zsmul B k b) hk = M.1.fn (zsmul B (k / Int.ofNat n0) (nsmul B n0 b)) hzm :=
          hM_eq hk hzm hzk
        rw [hstep, hM_zsmul (k / Int.ofNat n0) hn0_mem hzm, ← he, ← zsmul_ofNat E n0 e,
          ← zsmul_mul, ← hk_eq]
      · refine ⟨E.zero, fun k hk => ?_⟩
        have hk0 : k = 0 := by
          cases k with
          | ofNat n =>
            cases n with
            | zero => rfl
            | succ m => exact absurd ⟨m + 1, by omega, hk⟩ hpos
          | negSucc n =>
            have hmem : M.1.dom (nsmul B (n + 1) b) := by
              have : nsmul B (n + 1) b = B.neg (B.neg (nsmul B (n + 1) b)) := (ab_neg_neg B _).symm
              rw [this]; exact M.1.neg_mem hk
            exact absurd ⟨n + 1, by omega, hmem⟩ hpos
        subst hk0
        exact hM_zero
    rcases hex_e with ⟨e, he⟩
    let dom1 : B.carrier → Prop := fun x => ∃ m : B.carrier, ∃ k : Int, M.1.dom m ∧ x = B.add m (zsmul B k b)
    have h1_zero : dom1 B.zero := ⟨B.zero, 0, M.1.zero_mem, (B.zero_add B.zero).symm⟩
    have h1_add : ∀ {x y}, dom1 x → dom1 y → dom1 (B.add x y) := by
      intro x y ⟨mx, kx, hmx, hx⟩ ⟨my, ky, hmy, hy⟩
      refine ⟨B.add mx my, kx + ky, M.1.add_mem hmx hmy, ?_⟩
      rw [hx, hy, zsmul_add, B.add_assoc, B.add_assoc]
      apply congrArg (B.add mx)
      rw [← B.add_assoc (zsmul B kx b), B.add_comm (zsmul B kx b) my, B.add_assoc]
    have h1_neg : ∀ {x}, dom1 x → dom1 (B.neg x) := by
      intro x ⟨mx, kx, hmx, hx⟩
      refine ⟨B.neg mx, -kx, M.1.neg_mem hmx, ?_⟩
      rw [hx, ab_neg_add, zsmul_neg]
    have h1_wd : ∀ {m1 m2 : B.carrier} {k1 k2 : Int} (hm1 : M.1.dom m1) (hm2 : M.1.dom m2),
        B.add m1 (zsmul B k1 b) = B.add m2 (zsmul B k2 b) →
        E.add (M.1.fn m1 hm1) (zsmul E k1 e) = E.add (M.1.fn m2 hm2) (zsmul E k2 e) := by
      intro m1 m2 k1 k2 hm1 hm2 heq
      have hdiff : zsmul B (k1 + (-k2)) b = B.add m2 (B.neg m1) := by
        rw [zsmul_add, zsmul_neg]
        apply ab_add_left_cancel B (a := m1)
        rw [← B.add_assoc, heq, B.add_assoc m2, ab_add_right_neg, ab_add_zero,
          B.add_comm m2 (B.neg m1), ← B.add_assoc, ab_add_right_neg, B.zero_add]
      have hdm : M.1.dom (zsmul B (k1 + (-k2)) b) := hdiff ▸ M.1.add_mem hm2 (M.1.neg_mem hm1)
      have hval := he (k1 + (-k2)) hdm
      have hval2 : M.1.fn (zsmul B (k1 + (-k2)) b) hdm = E.add (M.1.fn m2 hm2) (E.neg (M.1.fn m1 hm1)) := by
        rw [hM_eq hdm (M.1.add_mem hm2 (M.1.neg_mem hm1)) hdiff, M.1.map_add hm2 (M.1.neg_mem hm1), hM_neg hm1]
      rw [hval2, zsmul_add, zsmul_neg] at hval
      apply ab_sub_eq_zero E
      rw [ab_neg_add, E.add_assoc, ← E.add_assoc (zsmul E k1 e), E.add_comm (zsmul E k1 e),
        E.add_assoc (E.neg (M.1.fn m2 hm2)), ← hval,
        ← E.add_assoc (E.neg (M.1.fn m2 hm2)), E.add_left_neg, E.zero_add, ab_add_right_neg]
    let fn1 : (x : B.carrier) → dom1 x → E.carrier := fun x hx =>
      let m := Classical.choose hx
      let rest := Classical.choose_spec hx
      let k := Classical.choose rest
      let hk := Classical.choose_spec rest
      E.add (M.1.fn m hk.1) (zsmul E k e)
    have hfn1_eq : ∀ (x : B.carrier) (hx : dom1 x) (m : B.carrier) (k : Int)
        (hm : M.1.dom m) (heq : x = B.add m (zsmul B k b)),
        fn1 x hx = E.add (M.1.fn m hm) (zsmul E k e) := by
      intro x hx m k hm heq
      dsimp only [fn1]
      exact h1_wd (Classical.choose_spec (Classical.choose_spec hx)).1 hm
        ((Classical.choose_spec (Classical.choose_spec hx)).2.symm.trans heq)
    let P1 : PartialExt B E :=
      { dom := dom1
        zero_mem := h1_zero
        add_mem := h1_add
        neg_mem := h1_neg
        fn := fn1
        map_add := fun {x y} hx hy => by
          rcases hx with ⟨mx, kx, hmx, hxeq⟩
          rcases hy with ⟨my, ky, hmy, hyeq⟩
          have hxy : B.add x y = B.add (B.add mx my) (zsmul B (kx + ky) b) := by
            rw [hxeq, hyeq, zsmul_add, B.add_assoc, B.add_assoc]
            apply congrArg (B.add mx)
            rw [← B.add_assoc (zsmul B kx b), B.add_comm (zsmul B kx b) my, B.add_assoc]
          rw [hfn1_eq (B.add x y) (h1_add ⟨mx, kx, hmx, hxeq⟩ ⟨my, ky, hmy, hyeq⟩)
            (B.add mx my) (kx + ky) (M.1.add_mem hmx hmy) hxy,
            hfn1_eq x ⟨mx, kx, hmx, hxeq⟩ mx kx hmx hxeq,
            hfn1_eq y ⟨my, ky, hmy, hyeq⟩ my ky hmy hyeq,
            M.1.map_add hmx hmy, zsmul_add, E.add_assoc, E.add_assoc]
          apply congrArg (E.add (M.1.fn mx hmx))
          rw [← E.add_assoc (M.1.fn my hmy), E.add_comm (M.1.fn my hmy), E.add_assoc] }
    have hMP1 : ExtLeClean M.1 P1 :=
      ⟨fun x hx => ⟨x, 0, hx, (ab_add_zero B x).symm⟩,
       fun x hx =>
        (hfn1_eq x ⟨x, 0, hx, (ab_add_zero B x).symm⟩ x 0 hx (ab_add_zero B x).symm).trans
          (ab_add_zero E _)⟩
    have hP1eq : (⟨P1, extLe_trans M.2 hMP1⟩ : S) = M := hMmax ⟨P1, extLe_trans M.2 hMP1⟩ hMP1
    have hb_in_P1 : P1.dom b := ⟨B.zero, 1, M.1.zero_mem, by
      change b = B.add B.zero (B.add B.zero b)
      rw [B.zero_add, B.zero_add]⟩
    have hdom_eq : P1.dom = M.1.dom := congrArg (fun s : S => s.1.dom) hP1eq
    exact hbn (hdom_eq ▸ hb_in_P1)
  refine ⟨⟨fun x => M.1.fn x (hfull x), fun x y => M.1.map_add (hfull x) (hfull y)⟩,
    fun x hx => M.2.2 x hx⟩

/-! ### Section 4: Exact Pontryagin Duality Criterion & Dual Direction -/

private theorem dual_nsmul_apply (p : Nat) (D : LambdaMod) (x : D.carrier) :
    ∀ (n : Nat) (φ : (pontryaginDual p D).carrier),
      (nsmul (pontryaginDual p D).toAbGrp n φ).toFun x = nsmul (pruferGrp p) n (φ.toFun x)
  | 0, _ => rfl
  | n + 1, φ => congrArg (fun t => (pruferGrp p).add t (φ.toFun x)) (dual_nsmul_apply p D x n φ)

private theorem ptorsion_finite_of_modp_finite (p : Nat) (hp : p ≥ 2) (X : LambdaMod)
    (hX : HasMuZero p X) : IsFiniteType (PTorsion p (pontryaginDual p X).toAbGrp) := by
  let eval : PTorsion p (pontryaginDual p X).toAbGrp →
      (ModPQuot p X.toAbGrp → PTorsion p (pruferGrp p)) :=
    fun φ =>
      Quot.lift
        (fun x => ⟨φ.val.toFun x, by
          have h := congrArg (fun (f : (pontryaginDual p X).carrier) => f.toFun x) φ.property
          rw [dual_nsmul_apply p X x p φ.val] at h
          exact h⟩)
        (fun x y ⟨z, hz⟩ => by
          apply Subtype.ext
          change φ.val.toFun x = φ.val.toFun y
          apply ab_sub_eq_zero (pruferGrp p)
          rw [← ab_hom_neg φ.val, ← φ.val.map_add, hz, ab_hom_nsmul φ.val]
          have h := congrArg (fun (f : (pontryaginDual p X).carrier) => f.toFun z) φ.property
          rw [dual_nsmul_apply p X z p φ.val] at h
          exact h)
  have hfun : IsFiniteType (ModPQuot p X.toAbGrp → PTorsion p (pruferGrp p)) :=
    isFiniteType_fun ⟨(pruferGrp p).zero, nsmul_zero_el (pruferGrp p) p⟩ hX (prufer_ptorsion_finite p hp)
  apply isFiniteType_of_inj ⟨(pontryaginDual p X).zero, nsmul_zero_el (pontryaginDual p X).toAbGrp p⟩
    eval _ hfun
  intro φ1 φ2 h
  apply Subtype.ext
  have hfun_eq : φ1.val.toFun = φ2.val.toFun := funext fun x =>
    congrArg Subtype.val (congrFun h (Quot.mk (ModPRel p X.toAbGrp) x))
  cases h1 : φ1.val
  cases h2 : φ2.val
  rw [h1, h2] at hfun_eq
  cases hfun_eq
  rfl

private theorem hasMuZero_dual_of_ptorsion_finite (p : Nat) (hp : IsPrimeNat p) (D : LambdaMod)
    (hD : IsFiniteType (PTorsion p D.toAbGrp)) : HasMuZero p (pontryaginDual p D) := by
  let resP : ModPQuot p (pontryaginDual p D).toAbGrp →
      (PTorsion p D.toAbGrp → PTorsion p (pruferGrp p)) :=
    Quot.lift
      (fun φ x => ⟨φ.toFun x.val, by rw [← ab_hom_nsmul φ, x.property, ab_hom_zero φ]⟩)
      (fun φ1 φ2 ⟨ψ, hψ⟩ => funext fun x => by
        apply Subtype.ext
        change φ1.toFun x.val = φ2.toFun x.val
        apply ab_sub_eq_zero (pruferGrp p)
        have h := congrArg (fun (f : (pontryaginDual p D).carrier) => f.toFun x.val) hψ
        rw [dual_nsmul_apply p D x.val p ψ, ← ab_hom_nsmul ψ, x.property, ab_hom_zero ψ] at h
        exact h)
  have hfun : IsFiniteType (PTorsion p D.toAbGrp → PTorsion p (pruferGrp p)) :=
    isFiniteType_fun ⟨(pruferGrp p).zero, nsmul_zero_el (pruferGrp p) p⟩
      hD (prufer_ptorsion_finite p hp.1)
  apply isFiniteType_of_inj (Quot.mk (ModPRel p (pontryaginDual p D).toAbGrp) (pontryaginDual p D).zero)
    resP _ hfun
  intro q1 q2 h
  induction q1 using Quot.ind with | _ φ1 =>
  induction q2 using Quot.ind with | _ φ2 =>
  apply Quot.sound
  let φ1' : AbHom D.toAbGrp (pruferGrp p) := φ1
  let φ2' : AbHom D.toAbGrp (pruferGrp p) := φ2
  let δ : AbHom D.toAbGrp (pruferGrp p) := (pontryaginDual p D).add φ1' ((pontryaginDual p D).neg φ2')
  have hδ_tor : ∀ x : D.carrier, nsmul D.toAbGrp p x = D.zero → δ.toFun x = (pruferGrp p).zero := by
    intro x hx
    have hfx : φ1'.toFun x = φ2'.toFun x := congrArg Subtype.val (congrFun h ⟨x, hx⟩)
    change (pruferGrp p).add (φ1'.toFun x) ((pruferGrp p).neg (φ2'.toFun x)) = (pruferGrp p).zero
    rw [hfx, ab_add_right_neg]
  let pDom : D.carrier → Prop := fun y => ∃ x : D.carrier, nsmul D.toAbGrp p x = y
  have hp_zero : pDom D.zero := ⟨D.zero, nsmul_zero_el D.toAbGrp p⟩
  have hp_add : ∀ {y1 y2}, pDom y1 → pDom y2 → pDom (D.add y1 y2) := by
    intro y1 y2 ⟨x1, hx1⟩ ⟨x2, hx2⟩
    exact ⟨D.add x1 x2, by rw [nsmul_add, hx1, hx2]⟩
  have hp_neg : ∀ {y}, pDom y → pDom (D.neg y) := by
    intro y ⟨x, hx⟩
    exact ⟨D.neg x, by rw [nsmul_neg, hx]⟩
  let f0 : (y : D.carrier) → pDom y → (pruferGrp p).carrier := fun _ hy =>
    δ.toFun (Classical.choose hy)
  have hf0_eq : ∀ (x : D.carrier) (hy : pDom (nsmul D.toAbGrp p x)),
      f0 (nsmul D.toAbGrp p x) hy = δ.toFun x := by
    intro x hy
    dsimp only [f0]
    let x' := Classical.choose hy
    have hx' : nsmul D.toAbGrp p x' = nsmul D.toAbGrp p x := Classical.choose_spec hy
    apply ab_sub_eq_zero (pruferGrp p)
    rw [← ab_hom_neg δ, ← δ.map_add]
    apply hδ_tor
    rw [nsmul_add, nsmul_neg, hx', ab_add_right_neg]
  have hf0_eq_gen : ∀ {y : D.carrier} (hy : pDom y) (x : D.carrier) (hxy : nsmul D.toAbGrp p x = y),
      f0 y hy = δ.toFun x := by
    intro y hy x hxy
    subst hxy
    exact hf0_eq x hy
  let P0 : PartialExt D.toAbGrp (pruferGrp p) :=
    { dom := pDom
      zero_mem := hp_zero
      add_mem := hp_add
      neg_mem := hp_neg
      fn := f0
      map_add := fun {y1 y2} hy1 hy2 => by
        rcases hy1 with ⟨x1, rfl⟩
        rcases hy2 with ⟨x2, rfl⟩
        rw [hf0_eq_gen (hp_add ⟨x1, rfl⟩ ⟨x2, rfl⟩) (D.add x1 x2) (nsmul_add D.toAbGrp x1 x2 p),
          hf0_eq x1, hf0_eq x2, δ.map_add] }
  rcases divisible_extend (prufer_divisible p hp) P0 with ⟨ψ, hψ⟩
  refine ⟨ψ, ?_⟩
  change δ = nsmul (pontryaginDual p D).toAbGrp p ψ
  have hfun_eq : δ.toFun = (nsmul (pontryaginDual p D).toAbGrp p ψ).toFun := by
    funext x
    rw [dual_nsmul_apply p D x p ψ, ← ab_hom_nsmul ψ]
    exact ((hψ (nsmul D.toAbGrp p x) ⟨x, rfl⟩).trans (hf0_eq x ⟨x, rfl⟩)).symm
  cases hδeq : δ
  cases hneq : nsmul (pontryaginDual p D).toAbGrp p ψ
  rw [hδeq, hneq] at hfun_eq
  cases hfun_eq
  rfl

/-! ### Section 5: Concrete Finiteness of $H^1(\Delta, C)[p]$ -/

private theorem grpAction_zero (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A) (g : G.carrier) :
    α.act g A.zero = A.zero := by
  have h := α.act_add g A.zero A.zero
  rw [A.zero_add] at h
  apply ab_add_left_cancel A (a := α.act g A.zero)
  rw [ab_add_zero]
  exact h.symm

private theorem grpAction_neg (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A)
    (g : G.carrier) (a : A.carrier) : α.act g (A.neg a) = A.neg (α.act g a) := by
  apply ab_add_left_cancel A (a := α.act g a)
  rw [ab_add_right_neg, ← α.act_add, ab_add_right_neg, grpAction_zero]

private theorem grpAction_nsmul (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A) (g : G.carrier) :
    ∀ (n : Nat) (a : A.carrier), α.act g (nsmul A n a) = nsmul A n (α.act g a)
  | 0, _ => grpAction_zero G A α g
  | n + 1, a => by simp only [nsmul, α.act_add, grpAction_nsmul G A α g n a]

private theorem coboundaryRel_equiv (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A) :
    Equivalence (CoboundaryRel G A α) where
  refl c := ⟨A.zero, fun g => by rw [ab_add_right_neg, grpAction_zero, ab_neg_zero, A.zero_add]⟩
  symm := fun {c1 c2} ⟨a, ha⟩ => ⟨A.neg a, fun g => by
    have h1 := congrArg A.neg (ha g)
    rw [ab_neg_add, ab_neg_neg, A.add_comm, ab_neg_add, ← grpAction_neg] at h1
    exact h1⟩
  trans := fun {c1 c2 c3} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨A.add a b, fun g => by
    have hsum : A.add (A.add (c1.toFun g) (A.neg (c2.toFun g)))
        (A.add (c2.toFun g) (A.neg (c3.toFun g))) =
        A.add (A.add (α.act g a) (A.neg a)) (A.add (α.act g b) (A.neg b)) := by
      rw [ha g, hb g]
    have hlhs : A.add (A.add (c1.toFun g) (A.neg (c2.toFun g)))
        (A.add (c2.toFun g) (A.neg (c3.toFun g))) = A.add (c1.toFun g) (A.neg (c3.toFun g)) := by
      rw [A.add_assoc, ← A.add_assoc (A.neg (c2.toFun g)), A.add_left_neg, A.zero_add]
    have hrhs : A.add (A.add (α.act g a) (A.neg a)) (A.add (α.act g b) (A.neg b)) =
        A.add (α.act g (A.add a b)) (A.neg (A.add a b)) := by
      rw [α.act_add, ab_neg_add, A.add_assoc, A.add_assoc]
      apply congrArg (A.add (α.act g a))
      rw [← A.add_assoc (A.neg a), A.add_comm (A.neg a) (α.act g b), A.add_assoc]
    rw [← hlhs, hsum, hrhs]⟩

private def cocycle1Nsmul (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A)
    (n : Nat) (c : Cocycle1 G A α) : Cocycle1 G A α where
  toFun g := nsmul A n (c.toFun g)
  cocycle g h := by rw [c.cocycle g h, nsmul_add, grpAction_nsmul]

private theorem h1_nsmul_mk (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A)
    (c : Cocycle1 G A α) :
    ∀ n : Nat, nsmul (H1 G A α) n (Quot.mk (CoboundaryRel G A α) c) =
      Quot.mk (CoboundaryRel G A α) (cocycle1Nsmul G A α n c)
  | 0 => rfl
  | n + 1 => by
    change (H1 G A α).add (nsmul (H1 G A α) n (Quot.mk (CoboundaryRel G A α) c))
      (Quot.mk (CoboundaryRel G A α) c) = _
    rw [h1_nsmul_mk G A α c n]
    rfl

private theorem h1_ptorsion_finite (p : Nat) (hp : p ≥ 2)
    (G : FiniteGrp) (α : GrpAction G (pruferGrp p)) :
    IsFiniteType (PTorsion p (H1 G (pruferGrp p) α)) := by
  let A := pruferGrp p
  let FT := G.carrier → PTorsion p A
  have hFT : IsFiniteType FT :=
    isFiniteType_fun ⟨A.zero, nsmul_zero_el A p⟩ G.finite (prufer_ptorsion_finite p hp)
  let fromFun : FT → PTorsion p (H1 G A α) := fun f =>
    @dite _ (∀ g h, (f (G.mul g h)).val = A.add (f g).val (α.act g (f h).val)) (Classical.propDecidable _)
      (fun hcoc => ⟨Quot.mk (CoboundaryRel G A α) ⟨fun g => (f g).val, hcoc⟩, by
        rw [h1_nsmul_mk]
        apply Quot.sound
        refine ⟨A.zero, fun g => ?_⟩
        dsimp only [cocycle1Nsmul, cocycle1Zero]
        rw [(f g).property, ab_neg_zero, A.zero_add, grpAction_zero, A.zero_add]⟩)
      (fun _ => ⟨(H1 G A α).zero, nsmul_zero_el (H1 G A α) p⟩)
  apply isFiniteType_of_surj fromFun _ hFT
  intro x
  rcases x with ⟨q, hq⟩
  induction q using Quot.ind with | _ c =>
  rw [h1_nsmul_mk] at hq
  rcases quot_exact (coboundaryRel_equiv G A α) hq with ⟨a, ha⟩
  rcases prufer_p_divisible p a with ⟨y, hy⟩
  let c' : G.carrier → A.carrier := fun g =>
    A.add (c.toFun g) (A.neg (A.add (α.act g y) (A.neg y)))
  have hc'_tor : ∀ g, nsmul A p (c' g) = A.zero := fun g => by
    dsimp only [c']
    rw [nsmul_add, nsmul_neg, nsmul_add, nsmul_neg, ← grpAction_nsmul, hy]
    have hag := ha g
    dsimp only [cocycle1Nsmul, cocycle1Zero] at hag
    rw [ab_neg_zero, ab_add_zero] at hag
    rw [hag, ab_add_right_neg]
  let f : FT := fun g => ⟨c' g, hc'_tor g⟩
  have hfcoc : ∀ g h, (f (G.mul g h)).val = A.add (f g).val (α.act g (f h).val) := fun g h => by
    change c' (G.mul g h) = A.add (c' g) (α.act g (c' h))
    dsimp only [c']
    rw [c.cocycle g h, α.act_mul, α.act_add, grpAction_neg, α.act_add, grpAction_neg,
      ← α.act_mul, ab_neg_add, ab_neg_neg, ab_neg_add, ab_neg_neg, ab_neg_add, ab_neg_neg]
    have h1 : A.add (A.add (c.toFun g) (α.act g (c.toFun h))) (A.add (A.neg (α.act (G.mul g h) y)) y) =
        A.add (A.add (c.toFun g) (A.add (A.neg (α.act g y)) y))
          (A.add (α.act g (c.toFun h)) (A.add (A.neg (α.act (G.mul g h) y)) (α.act g y))) := by
      rw [A.add_assoc (c.toFun g), A.add_assoc (c.toFun g)]
      apply congrArg (A.add (c.toFun g))
      rw [A.add_comm (A.add (A.neg (α.act g y)) y), A.add_assoc (α.act g (c.toFun h))]
      apply congrArg (A.add (α.act g (c.toFun h)))
      rw [A.add_assoc (A.neg (α.act (G.mul g h) y)), ← A.add_assoc (α.act g y),
        ab_add_right_neg, A.zero_add]
    exact h1
  refine ⟨f, ?_⟩
  have hfrom : fromFun f = ⟨Quot.mk (CoboundaryRel G A α) ⟨fun g => (f g).val, hfcoc⟩, by
      rw [h1_nsmul_mk]
      apply Quot.sound
      refine ⟨A.zero, fun g => ?_⟩
      dsimp only [cocycle1Nsmul, cocycle1Zero]
      rw [(f g).property, ab_neg_zero, A.zero_add, grpAction_zero, A.zero_add]⟩ := dif_pos hfcoc
  rw [hfrom]
  apply Subtype.ext
  apply Quot.sound
  refine ⟨A.neg y, fun g => ?_⟩
  change A.add (c' g) (A.neg (c.toFun g)) = A.add (α.act g (A.neg y)) (A.neg (A.neg y))
  dsimp only [c']
  rw [A.add_comm (c.toFun g), A.add_assoc, ab_add_right_neg, ab_add_zero, ab_neg_add, ab_neg_neg,
    grpAction_neg]

/-! ### Section 6: Non-Triviality of `HasMuZero` on $\Lambda/(p) \cong \mathbb{F}_p[[T]]$ -/

private theorem pigeonhole_fin :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
  | n + 1, f => by
    by_cases hhit : ∃ i : Fin (n + 1), f ⟨i.val, by omega⟩ = f ⟨n + 1, by omega⟩
    · rcases hhit with ⟨i, hi⟩
      exact ⟨⟨i.val, by omega⟩, ⟨n + 1, by omega⟩, fun h => by
        have hv : i.val = n + 1 := congrArg Fin.val h
        have hiLt := i.isLt
        omega, hi⟩
    · let last := f ⟨n + 1, by omega⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        let y := f ⟨i.val, by omega⟩
        if hlt : y.val < last.val then ⟨y.val, by have := last.isLt; omega⟩
        else ⟨y.val - 1, by
          have hne : y.val ≠ last.val := fun heq => hhit ⟨i, Fin.ext heq⟩
          have hy := y.isLt
          omega⟩
      rcases pigeonhole_fin n g with ⟨i, j, hij, hge⟩
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, fun h => hij (Fin.ext (congrArg (Fin.val (n := n + 2)) h)), ?_⟩
      apply Fin.ext
      have hval := congrArg Fin.val hge
      dsimp only [g] at hval
      have hnei : (f ⟨i.val, by omega⟩).val ≠ last.val := fun heq => hhit ⟨i, Fin.ext heq⟩
      have hnej : (f ⟨j.val, by omega⟩).val ≠ last.val := fun heq => hhit ⟨j, Fin.ext heq⟩
      by_cases hi : (f ⟨i.val, by omega⟩).val < last.val
      · by_cases hj : (f ⟨j.val, by omega⟩).val < last.val
        · rw [dif_pos hi, dif_pos hj] at hval; exact hval
        · rw [dif_pos hi, dif_neg hj] at hval
          have h1 : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val - 1 := hval
          omega
      · by_cases hj : (f ⟨j.val, by omega⟩).val < last.val
        · rw [dif_neg hi, dif_pos hj] at hval
          have h1 : (f ⟨i.val, by omega⟩).val - 1 = (f ⟨j.val, by omega⟩).val := hval
          omega
        · rw [dif_neg hi, dif_neg hj] at hval
          have h1 : (f ⟨i.val, by omega⟩).val - 1 = (f ⟨j.val, by omega⟩).val - 1 := hval
          omega

private theorem lambdaModP_nsmul_apply (p : Nat) (hp : p ≥ 2) (f : (lambdaModP p hp).carrier) (m : Nat) :
    ∀ k : Nat, (nsmul (lambdaModP p hp).toAbGrp k f m).val = (k * (f m).val) % p
  | 0 => by simp only [Nat.zero_mul, Nat.zero_mod]; rfl
  | k + 1 => by
    change ((nsmul (lambdaModP p hp).toAbGrp k f m).val + (f m).val) % p = ((k + 1) * (f m).val) % p
    rw [lambdaModP_nsmul_apply p hp f m k, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

private theorem lambdaModP_p_torsion (p : Nat) (hp : p ≥ 2) (f : (lambdaModP p hp).carrier) :
    nsmul (lambdaModP p hp).toAbGrp p f = (lambdaModP p hp).zero := by
  funext m
  apply Fin.ext
  rw [lambdaModP_nsmul_apply p hp f m p, Nat.mul_mod_right]
  rfl

private theorem not_hasMuZero_lambdaModP (p : Nat) (hp : p ≥ 2) :
    ¬ HasMuZero p (lambdaModP p hp) := by
  rintro ⟨n, cover, hcover⟩
  let ind : Fin (n + 1) → (lambdaModP p hp).carrier := fun k m =>
    if m = k.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let toIdx : Fin (n + 1) → Fin n := fun k =>
    Classical.choose (hcover (Quot.mk (ModPRel p (lambdaModP p hp).toAbGrp) (ind k)))
  rcases pigeonhole_fin n toIdx with ⟨i, j, hij, hEq⟩
  have hi := Classical.choose_spec (hcover (Quot.mk (ModPRel p (lambdaModP p hp).toAbGrp) (ind i)))
  have hj := Classical.choose_spec (hcover (Quot.mk (ModPRel p (lambdaModP p hp).toAbGrp) (ind j)))
  have hq : Quot.mk (ModPRel p (lambdaModP p hp).toAbGrp) (ind i) =
      Quot.mk (ModPRel p (lambdaModP p hp).toAbGrp) (ind j) := by
    rw [← hi, ← hj]
    exact congrArg cover hEq
  have hrel_equiv : Equivalence (ModPRel p (lambdaModP p hp).toAbGrp) :=
    { refl := fun x => ⟨(lambdaModP p hp).zero, by
        rw [ab_add_right_neg, nsmul_zero_el]⟩
      symm := fun {x y} ⟨z, hz⟩ => ⟨(lambdaModP p hp).zero, by
        rw [lambdaModP_p_torsion p hp z] at hz
        have hxy := ab_sub_eq_zero (lambdaModP p hp).toAbGrp hz
        rw [hxy, ab_add_right_neg, nsmul_zero_el]⟩
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨(lambdaModP p hp).zero, by
        rw [lambdaModP_p_torsion p hp u] at hu
        rw [lambdaModP_p_torsion p hp v] at hv
        have hxy := ab_sub_eq_zero (lambdaModP p hp).toAbGrp hu
        have hyz := ab_sub_eq_zero (lambdaModP p hp).toAbGrp hv
        rw [hxy, hyz, ab_add_right_neg, nsmul_zero_el]⟩ }
  rcases quot_exact hrel_equiv hq with ⟨z, hz⟩
  rw [lambdaModP_p_torsion p hp z] at hz
  have hind_eq : ind i = ind j := ab_sub_eq_zero (lambdaModP p hp).toAbGrp hz
  have hval := congrArg Fin.val (congrFun hind_eq i.val)
  dsimp only [ind] at hval
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rw [if_pos rfl, if_neg hne] at hval
  change (1 : Nat) = (0 : Nat) at hval
  omega

/-! ### Section 7: Final Assembly (`OMA.solution`) -/

private theorem greenberg_vatsal_mu_zero (p : Nat) (hp : IsPrimeNat p)
    (S : GreenbergVatsalSetup p) (hFW : HasMuZero p S.X_F) :
    HasMuZero p (pontryaginDual p S.selmerQ) := by
  have hDualX : IsFiniteType (PTorsion p (pontryaginDual p S.X_F).toAbGrp) :=
    ptorsion_finite_of_modp_finite p hp.1 S.X_F hFW
  have hSelF : IsFiniteType (PTorsion p S.selmerF) :=
    isFiniteType_exact_ptorsion S.kummerUnit S.kummerUnit_inj S.kummerClass S.kummer_exact
      S.unitPart_ptorsion_finite hDualX
  have hH1 : IsFiniteType (PTorsion p (H1 S.Delta (pruferGrp p) S.C_act)) :=
    h1_ptorsion_finite p hp.1 S.Delta S.C_act
  have hSelQ : IsFiniteType (PTorsion p S.selmerQ.toAbGrp) :=
    isFiniteType_ker_pair_ptorsion S.res S.infMap S.ker_res_inj hSelF hH1
  exact hasMuZero_dual_of_ptorsion_finite p hp S.selmerQ hSelQ

theorem main_proof : type_of% @OMA.S_mo_421634.main := by
  intro p hp
  exact ⟨greenberg_vatsal_mu_zero p hp,
    hasMuZero_dual_of_ptorsion_finite p hp,
    h1_ptorsion_finite p hp.1,
    not_hasMuZero_lambdaModP p hp.1⟩

end OMA.P_mo_421634

theorem OMA.solution : type_of% @OMA.S_mo_421634.main :=
  OMA.P_mo_421634.main_proof
