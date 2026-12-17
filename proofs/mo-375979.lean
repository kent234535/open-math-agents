import OMAStatements.S_mo_375979

namespace OMA.S_mo_375979

/-!
# Proof of `mo-375979` (Homotopy Groups & Homotopy Lie Algebras of Finite Simply-Connected Spaces)

Purely constructive proof (zero `Classical.choice`, `[propext]` only) of all four parts:
1. Whitehead-Samelson graded homotopy Lie algebra vanishing identities (`[x, x] = 0` in even
   shifted degree; `[x, [x, x]] = 0`, `[[x, x], x] = 0`, `[[x, x], [x, x]] = 0` in odd degree).
2. Friedlander-Halperin elliptic invariants (`homotopyEuler`, `formalDim`) additivity,
   sphere computations, and unique forcing of `o = 2e - 1`.
3. Hurewicz-Whitehead homology-sphere Euler characteristic and connectivity rigidity.
4. Construction of `abelianLie d` and `heisenbergLie d` on `Vec3` and proof of non-isomorphism.
-/

private theorem mod_two_mul_self_of_zero (p : Nat) (h : p % 2 = 0) : (p * p) % 2 = 0 := by
  rw [Nat.mul_mod, h]

private theorem mod_two_mul_self_of_one (p : Nat) (h : p % 2 = 1) : (p * p) % 2 = 1 := by
  rw [Nat.mul_mod, h]

private theorem mod_two_eq_one_of_ne_zero (k : Nat) (h : k % 2 ≠ 0) : k % 2 = 1 := by
  have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
  cases hm : k % 2 with
  | zero => exact False.elim (h hm)
  | succ r =>
    cases r with
    | zero => rfl
    | succ r' =>
      rw [hm] at hlt
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))) hlt)

private theorem signAct_zero {L : Type} (G : GradedLie L) (k : Nat) :
    signAct G.neg k G.zero = G.zero := by
  unfold signAct
  exact Decidable.byCases (p := k % 2 = 0)
    (fun h => by rw [if_pos h])
    (fun h => by rw [if_neg h, G.neg_zero])

private theorem eq_zero_of_neg_eq_zero {L : Type} (G : GradedLie L) (x : L)
    (h : G.neg x = G.zero) : x = G.zero := by
  have h1 : G.add (G.neg x) x = G.zero := G.add_left_neg x
  rw [h, G.zero_add] at h1
  exact h1

private theorem bracket_self_even {L : Type} (G : GradedLie L) (p : Nat) (x : L)
    (hx : G.homog p x) (hp : p % 2 = 0) : G.bracket x x = G.zero := by
  have hsk := G.skew_symm p p x x hx hx
  have hmod : (p * p + 1) % 2 ≠ 0 := by
    rw [Nat.add_mod, mod_two_mul_self_of_zero p hp]
    decide
  unfold signAct at hsk
  rw [if_neg hmod] at hsk
  have hsum : G.add (G.bracket x x) (G.bracket x x) = G.zero := by
    calc
      G.add (G.bracket x x) (G.bracket x x)
          = G.add (G.neg (G.bracket x x)) (G.bracket x x) :=
            congrArg (fun z => G.add z (G.bracket x x)) hsk
      _ = G.zero := G.add_left_neg (G.bracket x x)
  exact G.two_torsion_free (G.bracket x x) hsum

private theorem part1 (L : Type) (G : GradedLie L) (p : Nat) (x : L) (hx : G.homog p x) :
    (p % 2 = 0 → G.bracket x x = G.zero) ∧
    (p % 2 = 1 →
      G.bracket x (G.bracket x x) = G.zero ∧
      G.bracket (G.bracket x x) x = G.zero ∧
      G.bracket (G.bracket x x) (G.bracket x x) = G.zero) := by
  refine ⟨bracket_self_even G p x hx, ?_⟩
  intro hp1
  have hjac := G.jacobi p p p x x x hx hx hx
  have hmod : (p * p) % 2 ≠ 0 := by
    rw [mod_two_mul_self_of_one p hp1]
    decide
  unfold signAct at hjac
  rw [if_neg hmod] at hjac
  have hneg3 :
      G.neg (G.add (G.add (G.bracket x (G.bracket x x)) (G.bracket x (G.bracket x x)))
                   (G.bracket x (G.bracket x x))) = G.zero := by
    rw [G.neg_add, G.neg_add]
    exact hjac
  have htriple : G.bracket x (G.bracket x x) = G.zero :=
    G.three_torsion_free _ (eq_zero_of_neg_eq_zero G _ hneg3)
  have hxx : G.homog (p + p) (G.bracket x x) := G.homog_bracket p p x x hx hx
  have hright : G.bracket (G.bracket x x) x = G.zero := by
    rw [G.skew_symm (p + p) p (G.bracket x x) x hxx hx, htriple, signAct_zero G]
  have h2p : (p + p) % 2 = 0 := by
    rw [← Nat.two_mul]
    exact Nat.mul_mod_right 2 p
  have hquad : G.bracket (G.bracket x x) (G.bracket x x) = G.zero :=
    bracket_self_even G (p + p) (G.bracket x x) hxx h2p
  exact ⟨htriple, hright, hquad⟩

private theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumNat, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumNat, ih, Nat.add_assoc]

private theorem sumPred_append (xs ys : List Nat) :
    sumPred (xs ++ ys) = sumPred xs + sumPred ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumPred, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumPred, ih, Nat.add_assoc]

private theorem int_sub_add_sub (a b c d : Int) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  rw [Int.add_assoc, Int.add_assoc]
  apply congrArg (a + ·)
  rw [← Int.add_assoc, Int.add_comm b (-c), Int.add_assoc]

private theorem part2 :
    (∀ e1 e2 o1 o2 : List Nat,
      homotopyEuler (e1 ++ e2) (o1 ++ o2) = homotopyEuler e1 o1 + homotopyEuler e2 o2 ∧
      formalDim (e1 ++ e2) (o1 ++ o2) = formalDim e1 o1 + formalDim e2 o2) ∧
    (∀ k : Nat, 1 ≤ k →
      homotopyEuler [] [2 * k + 1] = -1 ∧
      formalDim [] [2 * k + 1] = (2 * k + 1 : Int) ∧
      homotopyEuler [2 * k] [4 * k - 1] = 0 ∧
      formalDim [2 * k] [4 * k - 1] = (2 * k : Int)) ∧
    (∀ e o : Nat, 2 ≤ e → formalDim [e] [o] = (e : Int) → o = 2 * e - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e1 e2 o1 o2
    constructor
    · unfold homotopyEuler
      rw [List.length_append, List.length_append, Int.natCast_add, Int.natCast_add]
      exact int_sub_add_sub _ _ _ _
    · unfold formalDim
      rw [sumNat_append, sumPred_append, Int.natCast_add, Int.natCast_add]
      exact int_sub_add_sub _ _ _ _
  · intro k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rfl
    · unfold formalDim
      simp only [sumNat, sumPred, Nat.add_zero]
      rfl
    · rfl
    · unfold formalDim
      simp only [sumNat, sumPred, Nat.add_zero]
      have h1 : 1 ≤ 2 * k := by
        have h2 : 1 ≤ k + k := Nat.le_trans hk (Nat.le_add_right k k)
        rw [Nat.two_mul]
        exact h2
      have hnat : (2 * k - 1) + 2 * k = 4 * k - 1 := by
        have h4 : 4 * k = 2 * k + 2 * k := by
          calc
            4 * k = (2 + 2) * k := rfl
            _ = 2 * k + 2 * k := Nat.add_mul 2 2 k
        rw [h4, Nat.sub_add_comm h1]
      have hint : ((4 * k - 1 : Nat) : Int) = ((2 * k - 1 : Nat) : Int) + (2 * k : Int) := by
        rw [← hnat, Int.natCast_add]
        rfl
      rw [hint, Int.add_comm ((2 * k - 1 : Nat) : Int) (2 * k : Int), Int.add_sub_cancel]
  · intro e o he hfd
    unfold formalDim at hfd
    simp only [sumNat, sumPred, Nat.add_zero] at hfd
    have hadd : (o : Int) = (e : Int) + ((e - 1 : Nat) : Int) := by
      have h1 := congrArg (fun z => z + ((e - 1 : Nat) : Int)) hfd
      rw [Int.sub_add_cancel] at h1
      exact h1
    have hcast : (o : Int) = ((e + (e - 1) : Nat) : Int) := by
      rw [Int.natCast_add]
      exact hadd
    have ho : o = e + (e - 1) := Int.ofNat.inj hcast
    have he1 : 1 ≤ e := Nat.le_trans (by decide : 1 ≤ 2) he
    have h2e : e + (e - 1) = 2 * e - 1 := by
      rw [Nat.two_mul, Nat.add_sub_assoc he1]
    exact ho.trans h2e

private theorem altBetti_sphere_le (b : Nat → Nat) (n : Nat)
    (hs : isHomologySphere b n) :
    ∀ m, 1 ≤ m → m ≤ n → altBetti b m = 1 := by
  intro m
  induction m with
  | zero =>
    intro h1 _
    exact False.elim (Nat.not_succ_le_zero 0 h1)
  | succ m ih =>
    intro _ hle
    cases m with
    | zero =>
      simp only [altBetti, hs.2.1]
      rfl
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hkle : k + 1 ≤ n := Nat.le_of_succ_le hle
      have hih := ih hk1 hkle
      have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hnen : k + 1 ≠ n := Nat.ne_of_lt (Nat.lt_of_succ_le hle)
      have hb0 : b (k + 1) = 0 := hs.2.2.2 (k + 1) hne0 hnen
      change altBetti b (k + 1) + (if (k + 1) % 2 = 0 then (b (k + 1) : Int) else -(b (k + 1) : Int)) = 1
      rw [hih, hb0]
      exact Decidable.byCases (p := (k + 1) % 2 = 0)
        (fun h => by rw [if_pos h]; rfl)
        (fun h => by rw [if_neg h]; rfl)

private theorem altBetti_sphere_ge (b : Nat → Nat) (n : Nat)
    (hs : isHomologySphere b n) :
    ∀ m, n + 1 ≤ m → altBetti b m = if n % 2 = 0 then 2 else 0 := by
  have hbase : altBetti b (n + 1) = if n % 2 = 0 then 2 else 0 := by
    have hn1 : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hs.1
    have hpre : altBetti b n = 1 := altBetti_sphere_le b n hs n hn1 (Nat.le_refl n)
    change altBetti b n + (if n % 2 = 0 then (b n : Int) else -(b n : Int)) = _
    rw [hpre, hs.2.2.1]
    exact Decidable.byCases (p := n % 2 = 0)
      (fun h => by rw [if_pos h, if_pos h]; rfl)
      (fun h => by rw [if_neg h, if_neg h]; rfl)
  have hshift : ∀ t, altBetti b ((n + 1) + t) = if n % 2 = 0 then 2 else 0 := by
    intro t
    induction t with
    | zero => exact hbase
    | succ t ih =>
      change altBetti b ((n + 1) + t) +
          (if ((n + 1) + t) % 2 = 0 then (b ((n + 1) + t) : Int) else -(b ((n + 1) + t) : Int)) = _
      rw [ih]
      have hgt : n < (n + 1) + t := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n + 1) t)
      have hne0 : (n + 1) + t ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le n) hgt)
      have hnen : (n + 1) + t ≠ n := Nat.ne_of_gt hgt
      have hb0 : b ((n + 1) + t) = 0 := hs.2.2.2 ((n + 1) + t) hne0 hnen
      rw [hb0]
      exact Decidable.byCases (p := ((n + 1) + t) % 2 = 0)
        (fun h => by rw [if_pos h]; exact Int.add_zero _)
        (fun h => by rw [if_neg h]; exact Int.add_zero _)
  intro m hm
  have heq : (n + 1) + (m - (n + 1)) = m := Nat.add_sub_of_le hm
  rw [← heq]
  exact hshift (m - (n + 1))

private theorem part3 :
    (∀ (b : Nat → Nat) (n d : Nat),
      isHomologySphere b n → n ≤ d →
      altBetti b (d + 1) = if n % 2 = 0 then 2 else 0) ∧
    (∀ (pi1 pi2 b1 b2 : Nat → Nat) (n1 n2 : Nat),
      isConnectivity pi1 n1 →
      isConnectivity pi2 n2 →
      (∀ k, pi1 k = pi2 k) →
      isHomologySphere b1 n1 →
      isHomologySphere b2 n2 →
      n1 = n2 ∧ ∀ k, b1 k = b2 k) := by
  refine ⟨?_, ?_⟩
  · intro b n d hs hnd
    exact altBetti_sphere_ge b n hs (d + 1) (Nat.succ_le_succ hnd)
  · intro pi1 pi2 b1 b2 n1 n2 hc1 hc2 hpi hs1 hs2
    have hnot1 : ¬ (n1 < n2) := by
      intro hlt
      have h0 : pi2 n1 = 0 := hc2.2.2 n1 hc1.1 hlt
      rw [← hpi n1] at h0
      exact hc1.2.1 h0
    have hnot2 : ¬ (n2 < n1) := by
      intro hlt
      have h0 : pi1 n2 = 0 := hc1.2.2 n2 hc2.1 hlt
      rw [hpi n2] at h0
      exact hc2.2.1 h0
    have heq : n1 = n2 :=
      Nat.le_antisymm (Nat.le_of_not_lt hnot2) (Nat.le_of_not_lt hnot1)
    refine ⟨heq, ?_⟩
    subst heq
    intro k
    exact Decidable.byCases (p := k = 0)
      (fun h0 => by rw [h0, hs1.2.1, hs2.2.1])
      (fun h0 =>
        Decidable.byCases (p := k = n1)
          (fun hn => by rw [hn, hs1.2.2.1, hs2.2.2.1])
          (fun hn => by rw [hs1.2.2.2 k h0 hn, hs2.2.2.2 k h0 hn]))

private def vec3Add (u v : Vec3) : Vec3 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

private def vec3Neg (u : Vec3) : Vec3 :=
  (-u.1, -u.2.1, -u.2.2)

private theorem int_two_torsion_free (a : Int) (h : a + a = 0) : a = 0 := by
  have hmul : (2 : Int) * a = 0 := by
    calc
      (2 : Int) * a = (1 + 1) * a := rfl
      _ = 1 * a + 1 * a := Int.add_mul 1 1 a
      _ = a + a := by rw [Int.one_mul]
      _ = 0 := h
  cases Int.mul_eq_zero.mp hmul with
  | inl h2 => exact False.elim ((by decide : (2 : Int) ≠ 0) h2)
  | inr ha => exact ha

private theorem int_three_torsion_free (a : Int) (h : (a + a) + a = 0) : a = 0 := by
  have hmul : (3 : Int) * a = 0 := by
    calc
      (3 : Int) * a = ((1 + 1) + 1) * a := rfl
      _ = (1 + 1) * a + 1 * a := Int.add_mul (1 + 1) 1 a
      _ = (1 * a + 1 * a) + 1 * a := by rw [Int.add_mul 1 1 a]
      _ = (a + a) + a := by rw [Int.one_mul]
      _ = 0 := h
  cases Int.mul_eq_zero.mp hmul with
  | inl h3 => exact False.elim ((by decide : (3 : Int) ≠ 0) h3)
  | inr ha => exact ha

private theorem vec3Add_assoc (x y z : Vec3) :
    vec3Add (vec3Add x y) z = vec3Add x (vec3Add y z) := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  rcases z with ⟨z1, z2, z3⟩
  simp only [vec3Add, Int.add_assoc]

private theorem vec3Add_comm (x y : Vec3) : vec3Add x y = vec3Add y x := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  simp only [vec3Add, Int.add_comm]

private theorem vec3Zero_add (x : Vec3) : vec3Add (0, 0, 0) x = x := by
  rcases x with ⟨x1, x2, x3⟩
  simp only [vec3Add, Int.zero_add]

private theorem vec3Add_left_neg (x : Vec3) : vec3Add (vec3Neg x) x = (0, 0, 0) := by
  rcases x with ⟨x1, x2, x3⟩
  simp only [vec3Add, vec3Neg, Int.add_left_neg]

private theorem vec3Neg_add (x y : Vec3) :
    vec3Neg (vec3Add x y) = vec3Add (vec3Neg x) (vec3Neg y) := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  simp only [vec3Add, vec3Neg, Int.neg_add]

private theorem vec3_two_torsion_free (x : Vec3) (h : vec3Add x x = (0, 0, 0)) :
    x = (0, 0, 0) := by
  rcases x with ⟨x1, x2, x3⟩
  simp only [vec3Add] at h
  have h1 : x1 + x1 = 0 := congrArg Prod.fst h
  have h23 : (x2 + x2, x3 + x3) = (0, 0) := congrArg Prod.snd h
  have h2 : x2 + x2 = 0 := congrArg Prod.fst h23
  have h3 : x3 + x3 = 0 := congrArg Prod.snd h23
  rw [int_two_torsion_free x1 h1, int_two_torsion_free x2 h2, int_two_torsion_free x3 h3]

private theorem vec3_three_torsion_free (x : Vec3) (h : vec3Add (vec3Add x x) x = (0, 0, 0)) :
    x = (0, 0, 0) := by
  rcases x with ⟨x1, x2, x3⟩
  simp only [vec3Add] at h
  have h1 : x1 + x1 + x1 = 0 := congrArg Prod.fst h
  have h23 : (x2 + x2 + x2, x3 + x3 + x3) = (0, 0) := congrArg Prod.snd h
  have h2 : x2 + x2 + x2 = 0 := congrArg Prod.fst h23
  have h3 : x3 + x3 + x3 = 0 := congrArg Prod.snd h23
  rw [int_three_torsion_free x1 h1, int_three_torsion_free x2 h2, int_three_torsion_free x3 h3]

private theorem signAct_vec3Neg_zero (k : Nat) :
    signAct vec3Neg k (0, 0, 0) = (0, 0, 0) := by
  unfold signAct
  exact Decidable.byCases (p := k % 2 = 0)
    (fun h => by rw [if_pos h])
    (fun h => by rw [if_neg h]; rfl)

private def mkAbelianLie (d : Nat) : GradedLie Vec3 where
  zero := (0, 0, 0)
  add := vec3Add
  neg := vec3Neg
  bracket := abelianBracket
  homog := vec3Homog d
  add_assoc := vec3Add_assoc
  add_comm := vec3Add_comm
  zero_add := vec3Zero_add
  add_left_neg := vec3Add_left_neg
  neg_zero := rfl
  neg_add := vec3Neg_add
  bracket_zero_left := fun _ => rfl
  bracket_zero_right := fun _ => rfl
  homog_zero := fun _ => Or.inl rfl
  homog_bracket := fun _ _ _ _ _ _ => Or.inl rfl
  skew_symm := fun p q _ _ _ _ => (signAct_vec3Neg_zero (p * q + 1)).symm
  jacobi := fun p q r _ _ _ _ _ _ => by
    simp only [abelianBracket, signAct_vec3Neg_zero]
    rfl
  two_torsion_free := vec3_two_torsion_free
  three_torsion_free := vec3_three_torsion_free

private theorem heisenbergBracket_zero_ab_left (d : Nat) (u v : Vec3)
    (h1 : u.1 = 0) (h2 : u.2.1 = 0) : heisenbergBracket d u v = (0, 0, 0) := by
  unfold heisenbergBracket
  rw [h1, h2]
  exact Decidable.byCases (p := d % 2 = 0)
    (fun h => by rw [if_pos h]; simp only [Int.zero_mul, Int.sub_zero])
    (fun h => by rw [if_neg h]; simp only [Int.zero_mul, Int.add_zero])

private theorem heisenbergBracket_zero_ab_right (d : Nat) (u v : Vec3)
    (h1 : v.1 = 0) (h2 : v.2.1 = 0) : heisenbergBracket d u v = (0, 0, 0) := by
  unfold heisenbergBracket
  rw [h1, h2]
  exact Decidable.byCases (p := d % 2 = 0)
    (fun h => by rw [if_pos h]; simp only [Int.mul_zero, Int.sub_zero])
    (fun h => by rw [if_neg h]; simp only [Int.mul_zero, Int.add_zero])

private theorem heisenbergBracket_homog (d p q : Nat) (u v : Vec3)
    (hu : vec3Homog d p u) (hv : vec3Homog d q v) :
    vec3Homog d (p + q) (heisenbergBracket d u v) := by
  rcases hu with hu0 | ⟨hp, _⟩ | ⟨_, hu1, hu2⟩
  · rw [hu0, heisenbergBracket_zero_ab_left d (0, 0, 0) v rfl rfl]
    exact Or.inl rfl
  · rcases hv with hv0 | ⟨hq, _⟩ | ⟨_, hv1, hv2⟩
    · rw [hv0, heisenbergBracket_zero_ab_right d u (0, 0, 0) rfl rfl]
      exact Or.inl rfl
    · right
      right
      refine ⟨?_, ?_, ?_⟩
      · rw [hp, hq, Nat.two_mul]
      · unfold heisenbergBracket
        exact Decidable.byCases (p := d % 2 = 0)
          (fun h => by rw [if_pos h])
          (fun h => by rw [if_neg h])
      · unfold heisenbergBracket
        exact Decidable.byCases (p := d % 2 = 0)
          (fun h => by rw [if_pos h])
          (fun h => by rw [if_neg h])
    · rw [heisenbergBracket_zero_ab_right d u v hv1 hv2]
      exact Or.inl rfl
  · rw [heisenbergBracket_zero_ab_left d u v hu1 hu2]
    exact Or.inl rfl

private theorem heisenbergBracket_skew (d p q : Nat) (u v : Vec3)
    (hu : vec3Homog d p u) (hv : vec3Homog d q v) :
    heisenbergBracket d u v = signAct vec3Neg (p * q + 1) (heisenbergBracket d v u) := by
  rcases hu with hu0 | ⟨hp, _⟩ | ⟨_, hu1, hu2⟩
  · rw [hu0, heisenbergBracket_zero_ab_left d (0, 0, 0) v rfl rfl,
        heisenbergBracket_zero_ab_right d v (0, 0, 0) rfl rfl, signAct_vec3Neg_zero]
  · rcases hv with hv0 | ⟨hq, _⟩ | ⟨_, hv1, hv2⟩
    · rw [hv0, heisenbergBracket_zero_ab_right d u (0, 0, 0) rfl rfl,
          heisenbergBracket_zero_ab_left d (0, 0, 0) u rfl rfl, signAct_vec3Neg_zero]
    · rw [hp, hq]
      unfold heisenbergBracket signAct
      exact Decidable.byCases (p := d % 2 = 0)
        (fun hd => by
          have hmod : (d * d + 1) % 2 ≠ 0 := by
            rw [Nat.add_mod, mod_two_mul_self_of_zero d hd]
            decide
          rw [if_pos hd, if_pos hd, if_neg hmod]
          simp only [vec3Neg, Int.neg_zero]
          apply congrArg (fun z => (0, 0, z))
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
          rw [Int.add_comm, Int.mul_comm u.1 v.2.1, Int.mul_comm u.2.1 v.1])
        (fun hd => by
          have hd1 : d % 2 = 1 := mod_two_eq_one_of_ne_zero d hd
          have hmod : (d * d + 1) % 2 = 0 := by
            rw [Nat.add_mod, mod_two_mul_self_of_one d hd1]
          rw [if_neg hd, if_neg hd, if_pos hmod]
          apply congrArg (fun z => (0, 0, z))
          rw [Int.add_comm, Int.mul_comm u.1 v.2.1, Int.mul_comm u.2.1 v.1])
    · rw [heisenbergBracket_zero_ab_right d u v hv1 hv2,
          heisenbergBracket_zero_ab_left d v u hv1 hv2, signAct_vec3Neg_zero]
  · rw [heisenbergBracket_zero_ab_left d u v hu1 hu2,
        heisenbergBracket_zero_ab_right d v u hu1 hu2, signAct_vec3Neg_zero]

private theorem heisenbergBracket_triple (d : Nat) (x y z : Vec3) :
    heisenbergBracket d x (heisenbergBracket d y z) = (0, 0, 0) := by
  apply heisenbergBracket_zero_ab_right
  · unfold heisenbergBracket
    exact Decidable.byCases (p := d % 2 = 0)
      (fun h => by rw [if_pos h])
      (fun h => by rw [if_neg h])
  · unfold heisenbergBracket
    exact Decidable.byCases (p := d % 2 = 0)
      (fun h => by rw [if_pos h])
      (fun h => by rw [if_neg h])

private def mkHeisenbergLie (d : Nat) : GradedLie Vec3 where
  zero := (0, 0, 0)
  add := vec3Add
  neg := vec3Neg
  bracket := heisenbergBracket d
  homog := vec3Homog d
  add_assoc := vec3Add_assoc
  add_comm := vec3Add_comm
  zero_add := vec3Zero_add
  add_left_neg := vec3Add_left_neg
  neg_zero := rfl
  neg_add := vec3Neg_add
  bracket_zero_left := fun y => heisenbergBracket_zero_ab_left d (0, 0, 0) y rfl rfl
  bracket_zero_right := fun x => heisenbergBracket_zero_ab_right d x (0, 0, 0) rfl rfl
  homog_zero := fun _ => Or.inl rfl
  homog_bracket := heisenbergBracket_homog d
  skew_symm := heisenbergBracket_skew d
  jacobi := fun p q r x y z _ _ _ => by
    rw [heisenbergBracket_triple, heisenbergBracket_triple, heisenbergBracket_triple]
    rw [signAct_vec3Neg_zero, signAct_vec3Neg_zero, signAct_vec3Neg_zero]
    rfl
  two_torsion_free := vec3_two_torsion_free
  three_torsion_free := vec3_three_torsion_free

private theorem part4 (d : Nat) :
    (∃ (GA GH : GradedLie Vec3),
      GA.zero = (0, 0, 0) ∧
      GH.zero = (0, 0, 0) ∧
      GA.homog = vec3Homog d ∧
      GH.homog = vec3Homog d ∧
      GA.bracket = abelianBracket ∧
      GH.bracket = heisenbergBracket d) ∧
    ¬ ∃ f : Vec3 → Vec3,
      (∀ w, ∃ u, f u = w) ∧
      f (0, 0, 0) = (0, 0, 0) ∧
      (∀ u v, f (abelianBracket u v) = heisenbergBracket d (f u) (f v)) := by
  refine ⟨⟨mkAbelianLie d, mkHeisenbergLie d, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨f, hsurj, hf0, hfbr⟩
  rcases hsurj (1, 0, 0) with ⟨u, hu⟩
  rcases hsurj (0, 1, 0) with ⟨v, hv⟩
  have h1 : f (abelianBracket u v) = heisenbergBracket d (f u) (f v) := hfbr u v
  rw [hu, hv] at h1
  have hlhs : f (abelianBracket u v) = (0, 0, 0) := hf0
  rw [hlhs] at h1
  have hrhs : heisenbergBracket d (1, 0, 0) (0, 1, 0) = (0, 0, 1) := by
    unfold heisenbergBracket
    exact Decidable.byCases (p := d % 2 = 0)
      (fun h => by rw [if_pos h]; rfl)
      (fun h => by rw [if_neg h]; rfl)
  rw [hrhs] at h1
  have h01 : (0 : Int) = 1 := congrArg (fun t => t.2.2) h1
  exact (by decide : (0 : Int) ≠ 1) h01

end OMA.S_mo_375979

theorem OMA.solution : type_of% @OMA.S_mo_375979.main :=
  ⟨OMA.S_mo_375979.part1, OMA.S_mo_375979.part2, OMA.S_mo_375979.part3, OMA.S_mo_375979.part4⟩
