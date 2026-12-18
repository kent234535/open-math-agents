import OMAStatements.S_mo_312890

/-!
# Proof of mo-312890
Constructive, zero-`Classical.choice` (`[propext, Quot.sound]`) proof of torsion loss under the
rational Chern character and its complete recovery via:
1. Freed–Melrose mod-$k$ index & exact Bockstein sequences;
2. First-principles $\mathbb{Q}/\mathbb{Z}$ secondary $\eta$-invariant duality (joint injectivity
   of `ch` + all $\mathbb{Q}/\mathbb{Z}$ characters on any finitely generated $K$-group);
3. Explicit geometric witnesses ($\mathbb{R}\mathbb{P}^2$, lens spaces $L(p, 1)$, and Adams operations).
-/

namespace OMA.P_mo_312890

open OMA.S_mo_312890

/-! ### General Abelian Group Helpers -/

private theorem ab_add_zero (A : AbGroup) (a : A.G) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (a : A.G) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.G} (h : A.add a b = A.add a c) :
    b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.G) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_add_left_cancel B (a := f.toFun x)
  rw [← f.map_add, ab_add_right_neg, abHom_map_zero, ab_add_right_neg]

private theorem abHom_map_nsmul {A B : AbGroup} (f : AbHom A B) :
    ∀ (n : Nat) (x : A.G), f.toFun (nsmul A n x) = nsmul B n (f.toFun x)
  | 0, _ => abHom_map_zero f
  | n + 1, x => by
    simp only [nsmul]
    rw [f.map_add, abHom_map_nsmul f n x]

private theorem nsmul_freeAb (r n : Nat) (u : Fin r → Int) (i : Fin r) :
    nsmul (freeAbGroup r) n u i = (n : Int) * u i := by
  induction n with
  | zero => simp [nsmul, freeAbGroup]
  | succ k ih =>
    change nsmul (freeAbGroup r) k u i + u i = ((k + 1 : Nat) : Int) * u i
    rw [ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem nsmul_zmod (m n : Nat) (a : Fin (m + 1)) :
    (nsmul (zmodAbGroup m) n a).val = (n * a.val) % (m + 1) := by
  induction n with
  | zero => simp [nsmul, zmodAbGroup]
  | succ k ih =>
    change ((nsmul (zmodAbGroup m) k a).val + a.val) % (m + 1) = ((k + 1) * a.val) % (m + 1)
    rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

private theorem nsmul_fgAb_fst (r : Nat) (ms : List Nat) (n : Nat) (x : (fgAbGroup r ms).G) :
    (nsmul (fgAbGroup r ms) n x).1 = nsmul (freeAbGroup r) n x.1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (fun i => (nsmul (fgAbGroup r ms) k x).1 i + x.1 i) =
      (fun i => nsmul (freeAbGroup r) k x.1 i + x.1 i)
    rw [ih]

private def torsOrder : List Nat → Nat
  | [] => 1
  | m :: rest => (m + 1) * torsOrder rest

private theorem torsOrder_pos : ∀ ms : List Nat, 1 ≤ torsOrder ms
  | [] => Nat.le_refl 1
  | m :: rest => by
    simp only [torsOrder]
    have h := torsOrder_pos rest
    have h1 : 1 * 1 ≤ (m + 1) * torsOrder rest := Nat.mul_le_mul (Nat.succ_pos m) h
    exact h1

private theorem nsmul_tors_mul (m d : Nat) (a : Fin (m + 1)) :
    nsmul (zmodAbGroup m) ((m + 1) * d) a = (zmodAbGroup m).zero := by
  apply Fin.ext
  rw [nsmul_zmod]
  simp only [zmodAbGroup]
  rw [Nat.mul_assoc, Nat.mul_mod_right]

private theorem nsmul_fgAb_snd_zero (r : Nat) :
    ∀ (ms : List Nat) (n : Nat) (x : (fgAbGroup r ms).G),
      torsOrder ms ∣ n → (nsmul (fgAbGroup r ms) n x).2 = torsZero ms
  | [], _, _, _ => rfl
  | m :: rest, n, (u, (a, t)), hdvd => by
    have h_eq : ∀ k : Nat, (nsmul (fgAbGroup r (m :: rest)) k (u, (a, t))).2 =
        (nsmul (zmodAbGroup m) k a, (nsmul (fgAbGroup r rest) k (u, t)).2) := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        change torsAdd (m :: rest) (nsmul (fgAbGroup r (m :: rest)) j (u, (a, t))).2 (a, t) =
          (zmodAdd m (nsmul (zmodAbGroup m) j a) a,
           torsAdd rest (nsmul (fgAbGroup r rest) j (u, t)).2 t)
        rw [ih]; rfl
    rw [h_eq n]
    rcases hdvd with ⟨q, hq⟩
    simp only [torsOrder] at hq
    have hd1 : n = (m + 1) * (torsOrder rest * q) := by
      rw [hq, Nat.mul_assoc]
    have hd2 : torsOrder rest ∣ n := ⟨(m + 1) * q, by
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm (m + 1) (torsOrder rest), Nat.mul_assoc]⟩
    apply Prod.ext
    · rw [hd1]; exact nsmul_tors_mul m (torsOrder rest * q) a
    · exact nsmul_fgAb_snd_zero r rest n (u, t) hd2

/-! ### Part 1: Exact Kernel of the Rational Chern Character -/

private theorem chern_kills_torsion (A B : AbGroup) (ch : AbHom A B)
    (htf : IsTorsionFree B) (x : A.G) (ht : IsTorsion A x) :
    ch.toFun x = B.zero := by
  rcases ht with ⟨n, hn, hnx⟩
  have h1 : nsmul B n (ch.toFun x) = B.zero := by
    rw [← abHom_map_nsmul, hnx, abHom_map_zero]
  exact htf n (ch.toFun x) hn h1

private theorem chernChar_ker_iff_torsion (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G) :
    (chernChar r ms).toFun x = (freeAbGroup r).zero ↔ IsTorsion (fgAbGroup r ms) x := by
  constructor
  · intro h0
    refine ⟨torsOrder ms, torsOrder_pos ms, ?_⟩
    apply Prod.ext
    · rw [nsmul_fgAb_fst]
      funext i
      rw [nsmul_freeAb]
      have hx0 : x.1 i = 0 := congrFun h0 i
      rw [hx0, Int.mul_zero]
      rfl
    · exact nsmul_fgAb_snd_zero r ms (torsOrder ms) x ⟨1, (Nat.mul_one _).symm⟩
  · intro ht
    apply chern_kills_torsion (fgAbGroup r ms) (freeAbGroup r) (chernChar r ms)
    · intro n u hn hnu
      funext i
      have hi : (n : Int) * u i = 0 := by
        have h0 : nsmul (freeAbGroup r) n u i = 0 := congrFun hnu i
        rw [← nsmul_freeAb r n u i]; exact h0
      have hn0 : (n : Int) ≠ 0 := by omega
      cases Int.mul_eq_zero.mp hi with
      | inl h => exact absurd h hn0
      | inr h => exact h
    · exact ht

private theorem torsTuple_eq_zero_of_no_tors :
    ∀ (ms : List Nat), ¬ HasNontrivialTorsion ms → ∀ t : TorsTuple ms, t = torsZero ms
  | [], _, _ => rfl
  | m :: rest, hnt, (a, t) => by
    have hm0 : m = 0 := by
      cases Nat.decEq m 0 with
      | isTrue h => exact h
      | isFalse h => exact False.elim (hnt (Or.inl (by omega)))
    have hrest : ¬ HasNontrivialTorsion rest := fun hr => hnt (Or.inr hr)
    apply Prod.ext
    · apply Fin.ext
      have hlt := a.isLt
      omega
    · exact torsTuple_eq_zero_of_no_tors rest hrest t

private theorem exists_nonzero_tors_of_hasNontrivial :
    ∀ (ms : List Nat), HasNontrivialTorsion ms → ∃ t : TorsTuple ms, t ≠ torsZero ms
  | [], h => False.elim h
  | m :: rest, h => by
    cases h with
    | inl hm =>
      refine ⟨(⟨1, by omega⟩, torsZero rest), ?_⟩
      intro heq
      have hfst := congrArg (fun p => p.1.val) heq
      change 1 = 0 at hfst
      omega
    | inr hrest =>
      rcases exists_nonzero_tors_of_hasNontrivial rest hrest with ⟨t, ht⟩
      refine ⟨(⟨0, Nat.succ_pos m⟩, t), ?_⟩
      intro heq
      exact ht (congrArg Prod.snd heq)

private theorem chernChar_inj_iff (r : Nat) (ms : List Nat) :
    (∀ x y : (fgAbGroup r ms).G,
      (chernChar r ms).toFun x = (chernChar r ms).toFun y → x = y) ↔
    ¬ HasNontrivialTorsion ms := by
  constructor
  · intro hinj hnt
    rcases exists_nonzero_tors_of_hasNontrivial ms hnt with ⟨t, ht⟩
    have heq := hinj (fun _ => 0, t) (fun _ => 0, torsZero ms) rfl
    exact ht (congrArg Prod.snd heq)
  · intro hnt x y hxy
    apply Prod.ext
    · exact hxy
    · rw [torsTuple_eq_zero_of_no_tors ms hnt x.2, torsTuple_eq_zero_of_no_tors ms hnt y.2]

private theorem part1_main :
    (∀ (A B : AbGroup) (ch : AbHom A B),
      IsTorsionFree B → ∀ x : A.G, IsTorsion A x → ch.toFun x = B.zero) ∧
    (∀ (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G),
      (chernChar r ms).toFun x = (freeAbGroup r).zero ↔ IsTorsion (fgAbGroup r ms) x) ∧
    (∀ (r : Nat) (ms : List Nat),
      (∀ x y : (fgAbGroup r ms).G,
        (chernChar r ms).toFun x = (chernChar r ms).toFun y → x = y) ↔
      ¬ HasNontrivialTorsion ms) :=
  ⟨chern_kills_torsion, chernChar_ker_iff_torsion, chernChar_inj_iff⟩

/-! ### Part 2: Freed–Melrose Mod-$k$ Index & Exact Bockstein Sequence -/

private def zmodExactModKSeq (m : Nat) :
    ExactModKSeq (zmodAbGroup m) (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m + 1) where
  rho := { toFun := fun a => (a, (zmodAbGroup m).zero),
           map_add := fun a b => by
             simp only [prodAbGroup, zmodAbGroup, zmodAdd]
             apply Prod.ext
             · rfl
             · apply Fin.ext; simp }
  beta := { toFun := fun p => p.2, map_add := fun _ _ => rfl }
  ker_rho_eq_kG := fun x => by
    constructor
    · intro h
      have hx : x = (zmodAbGroup m).zero := congrArg Prod.fst h
      refine ⟨(zmodAbGroup m).zero, ?_⟩
      rw [hx]
      have h0 := nsmul_zmod m (m + 1) (zmodAbGroup m).zero
      exact Fin.ext (by rw [h0]; simp [zmodAbGroup])
    · rintro ⟨y, hy⟩
      have hx0 : x = (zmodAbGroup m).zero := by
        rw [← hy]
        have h0 := nsmul_zmod m (m + 1) y
        exact Fin.ext (by rw [h0]; simp [zmodAbGroup])
      rw [hx0]; rfl
  im_rho_eq_ker_beta := fun ⟨a, b⟩ => by
    constructor
    · intro hb
      refine ⟨a, ?_⟩
      exact Prod.ext rfl hb.symm
    · rintro ⟨x, hx⟩
      exact (congrArg Prod.snd hx).symm
  im_beta_eq_kTors := fun x => by
    constructor
    · intro _
      exact ⟨((zmodAbGroup m).zero, x), rfl⟩
    · rintro _
      have h0 := nsmul_zmod m (m + 1) x
      exact Fin.ext (by rw [h0]; simp [zmodAbGroup])

private theorem part2_main :
    (∀ (G M : AbGroup) (k : Nat) (E : ExactModKSeq G M k),
      (∀ x : G.G, nsmul G k x = G.zero → ∃ c : M.G, E.beta.toFun c = x) ∧
      (∀ x : G.G, E.rho.toFun x = M.zero → ∃ y : G.G, nsmul G k y = x)) ∧
    (∀ m : Nat,
      Nonempty (ExactModKSeq (zmodAbGroup m) (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m + 1))) :=
  ⟨fun _ _ _ E => ⟨fun x hx => (E.im_beta_eq_kTors x).mp hx, fun x hx => (E.ker_rho_eq_kG x).mp hx⟩,
   fun m => ⟨zmodExactModKSeq m⟩⟩

/-! ### Part 3: First-Principles $\mathbb{Q}/\mathbb{Z}$ & APS Secondary $\eta$-Invariant Completeness -/

private theorem qModZRel_refl (x : QFrac) : qModZRel x x :=
  ⟨0, by rw [Int.sub_self, Int.zero_mul]⟩

private theorem qModZRel_symm {x y : QFrac} (h : qModZRel x y) : qModZRel y x := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  have h1 : y.1 * ((x.2 + 1 : Nat) : Int) - x.1 * ((y.2 + 1 : Nat) : Int) =
      -(x.1 * ((y.2 + 1 : Nat) : Int) - y.1 * ((x.2 + 1 : Nat) : Int)) := by omega
  rw [h1, hq, Int.neg_mul, Int.mul_comm ((y.2 + 1 : Nat) : Int) ((x.2 + 1 : Nat) : Int)]

private theorem int_mul_cancel_right {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp hsub with
  | inl h0 => omega
  | inr h0 => exact absurd h0 hc

private theorem qModZRel_trans {x y z : QFrac} (h1 : qModZRel x y) (h2 : qModZRel y z) :
    qModZRel x z := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q1 + q2, ?_⟩
  have hd2 : ((y.2 + 1 : Nat) : Int) ≠ 0 := by omega
  apply int_mul_cancel_right hd2
  have lhs_eq :
      (x.1 * ((z.2 + 1 : Nat) : Int) - z.1 * ((x.2 + 1 : Nat) : Int)) * ((y.2 + 1 : Nat) : Int) =
      (x.1 * ((y.2 + 1 : Nat) : Int) - y.1 * ((x.2 + 1 : Nat) : Int)) * ((z.2 + 1 : Nat) : Int) +
      (y.1 * ((z.2 + 1 : Nat) : Int) - z.1 * ((y.2 + 1 : Nat) : Int)) * ((x.2 + 1 : Nat) : Int) := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have e1 : x.1 * ((z.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int) =
        x.1 * ((y.2 + 1 : Nat) : Int) * ((z.2 + 1 : Nat) : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((z.2 + 1 : Nat) : Int) ((y.2 + 1 : Nat) : Int), ← Int.mul_assoc]
    have e2 : z.1 * ((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int) =
        z.1 * ((y.2 + 1 : Nat) : Int) * ((x.2 + 1 : Nat) : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((x.2 + 1 : Nat) : Int) ((y.2 + 1 : Nat) : Int), ← Int.mul_assoc]
    have e3 : y.1 * ((x.2 + 1 : Nat) : Int) * ((z.2 + 1 : Nat) : Int) =
        y.1 * ((z.2 + 1 : Nat) : Int) * ((x.2 + 1 : Nat) : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((x.2 + 1 : Nat) : Int) ((z.2 + 1 : Nat) : Int), ← Int.mul_assoc]
    rw [e1, e2, e3]; omega
  rw [lhs_eq, hq1, hq2]
  have r1 : q1 * (((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int)) * ((z.2 + 1 : Nat) : Int) =
      q1 * (((x.2 + 1 : Nat) : Int) * ((z.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int)) := by
    rw [Int.mul_assoc q1, Int.mul_assoc ((x.2 + 1 : Nat) : Int),
        Int.mul_comm ((y.2 + 1 : Nat) : Int) ((z.2 + 1 : Nat) : Int),
        ← Int.mul_assoc ((x.2 + 1 : Nat) : Int)]
  have r2 : q2 * (((y.2 + 1 : Nat) : Int) * ((z.2 + 1 : Nat) : Int)) * ((x.2 + 1 : Nat) : Int) =
      q2 * (((x.2 + 1 : Nat) : Int) * ((z.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int)) := by
    rw [Int.mul_assoc q2, Int.mul_comm (((y.2 + 1 : Nat) : Int) * ((z.2 + 1 : Nat) : Int)),
        Int.mul_comm ((y.2 + 1 : Nat) : Int) ((z.2 + 1 : Nat) : Int),
        ← Int.mul_assoc ((x.2 + 1 : Nat) : Int)]
  rw [r1, r2, ← Int.add_mul, Int.mul_assoc (q1 + q2)]

private theorem qFracAdd_den (x y : QFrac) :
    (((qFracAdd x y).2 + 1 : Nat) : Int) = ((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int) := by
  simp only [qFracAdd]
  have hpos : 1 ≤ (x.2 + 1) * (y.2 + 1) := Nat.mul_le_mul (Nat.succ_pos x.2) (Nat.succ_pos y.2)
  have hsub : (x.2 + 1) * (y.2 + 1) - 1 + 1 = (x.2 + 1) * (y.2 + 1) := Nat.sub_add_cancel hpos
  rw [hsub, Int.natCast_mul]

private theorem qFracAdd_congr_left {x1 x2 : QFrac} (hx : qModZRel x1 x2) (y : QFrac) :
    qModZRel (qFracAdd x1 y) (qFracAdd x2 y) := by
  rcases hx with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [qFracAdd_den x1 y, qFracAdd_den x2 y]
  simp only [qFracAdd]
  generalize ((x1.2 + 1 : Nat) : Int) = d1 at hq ⊢
  generalize ((x2.2 + 1 : Nat) : Int) = d2 at hq ⊢
  generalize ((y.2 + 1 : Nat) : Int) = dy
  have h1 : (x1.1 * dy + y.1 * d1) * (d2 * dy) - (x2.1 * dy + y.1 * d2) * (d1 * dy) =
      (x1.1 * d2 - x2.1 * d1) * (dy * dy) := by
    rw [Int.add_mul, Int.add_mul, Int.sub_mul]
    have e1 : x1.1 * dy * (d2 * dy) = x1.1 * d2 * (dy * dy) := by
      rw [Int.mul_assoc x1.1, ← Int.mul_assoc dy, Int.mul_comm dy d2,
          Int.mul_assoc d2, ← Int.mul_assoc x1.1]
    have e2 : x2.1 * dy * (d1 * dy) = x2.1 * d1 * (dy * dy) := by
      rw [Int.mul_assoc x2.1, ← Int.mul_assoc dy, Int.mul_comm dy d1,
          Int.mul_assoc d1, ← Int.mul_assoc x2.1]
    have e3 : y.1 * d1 * (d2 * dy) = y.1 * d2 * (d1 * dy) := by
      rw [Int.mul_assoc y.1, ← Int.mul_assoc d1, Int.mul_comm d1 d2,
          Int.mul_assoc d2, ← Int.mul_assoc y.1]
    rw [e1, e2, e3]; omega
  rw [h1, hq]
  have e4 : q * (d1 * d2) * (dy * dy) = q * (d1 * dy * (d2 * dy)) := by
    rw [Int.mul_assoc q]
    congr 1
    rw [Int.mul_assoc d1, ← Int.mul_assoc d2, Int.mul_comm d2 dy,
        Int.mul_assoc dy, ← Int.mul_assoc d1, Int.mul_comm dy d2]
  exact e4

private theorem qFracAdd_comm_rel (x y : QFrac) : qModZRel (qFracAdd x y) (qFracAdd y x) := by
  refine ⟨0, ?_⟩
  rw [qFracAdd_den x y, qFracAdd_den y x, Int.zero_mul]
  simp only [qFracAdd]
  rw [Int.add_comm (x.1 * ((y.2 + 1 : Nat) : Int)),
      Int.mul_comm ((y.2 + 1 : Nat) : Int) ((x.2 + 1 : Nat) : Int), Int.sub_self]

private theorem qFracAdd_congr_right (x : QFrac) {y1 y2 : QFrac} (hy : qModZRel y1 y2) :
    qModZRel (qFracAdd x y1) (qFracAdd x y2) :=
  qModZRel_trans (qFracAdd_comm_rel x y1)
    (qModZRel_trans (qFracAdd_congr_left hy x) (qFracAdd_comm_rel y2 x))

private theorem qFracNeg_congr {x1 x2 : QFrac} (hx : qModZRel x1 x2) :
    qModZRel (qFracNeg x1) (qFracNeg x2) := by
  rcases hx with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  simp only [qFracNeg]
  rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
  omega

private def qModZAdd : QModZ → QModZ → QModZ :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk qModZRel (qFracAdd x y))
      (fun _ _ hy => Quot.sound (qFracAdd_congr_right x hy)))
    (fun _ _ hx => funext (fun qy => Quot.inductionOn qy (fun y => Quot.sound (qFracAdd_congr_left hx y))))

private def qModZNeg : QModZ → QModZ :=
  Quot.lift (fun x => Quot.mk qModZRel (qFracNeg x))
    (fun _ _ hx => Quot.sound (qFracNeg_congr hx))

private def qModZGroup : AbGroup where
  G := QModZ
  zero := qModZMk 0 0
  add := qModZAdd
  neg := qModZNeg
  add_assoc := fun qa qb qc =>
    Quot.inductionOn qa (fun a => Quot.inductionOn qb (fun b => Quot.inductionOn qc (fun c => by
      apply Quot.sound
      refine ⟨0, ?_⟩
      rw [qFracAdd_den (qFracAdd a b) c, qFracAdd_den a (qFracAdd b c),
          qFracAdd_den a b, qFracAdd_den b c, Int.zero_mul]
      have hden_ab : (((qFracAdd a b).2 + 1 : Nat) : Int) = ((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int) :=
        qFracAdd_den a b
      have hden_bc : (((qFracAdd b c).2 + 1 : Nat) : Int) = ((b.2 + 1 : Nat) : Int) * ((c.2 + 1 : Nat) : Int) :=
        qFracAdd_den b c
      simp only [qFracAdd] at hden_ab hden_bc ⊢
      rw [hden_ab, hden_bc]
      generalize ((a.2 + 1 : Nat) : Int) = da
      generalize ((b.2 + 1 : Nat) : Int) = db
      generalize ((c.2 + 1 : Nat) : Int) = dc
      have hl : (a.1 * db + b.1 * da) * dc + c.1 * (da * db) =
          a.1 * (db * dc) + (b.1 * dc + c.1 * db) * da := by
        rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.1, Int.mul_assoc b.1,
            Int.mul_assoc b.1, Int.mul_assoc c.1, Int.mul_comm da dc, Int.mul_comm da db, Int.add_assoc]
      have hd : da * db * dc = da * (db * dc) := Int.mul_assoc da db dc
      rw [hl, hd, Int.sub_self])))
  zero_add := fun qa =>
    Quot.inductionOn qa (fun a => by
      apply Quot.sound
      refine ⟨0, ?_⟩
      rw [qFracAdd_den, Int.zero_mul]
      simp only [qFracAdd]
      have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul, Int.sub_self])
  add_left_neg := fun qa =>
    Quot.inductionOn qa (fun a => by
      apply Quot.sound
      refine ⟨0, ?_⟩
      rw [qFracAdd_den, Int.zero_mul]
      simp only [qFracAdd, qFracNeg]
      rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul, Int.sub_self])
  add_comm := fun qa qb =>
    Quot.inductionOn qa (fun a => Quot.inductionOn qb (fun b => Quot.sound (qFracAdd_comm_rel a b)))

private theorem isQModZGroup_qModZGroup : IsQModZGroup qModZGroup := by
  refine ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem qModZMk_eq_zero_imp_dvd (a : Int) (d : Nat) (h : qModZMk a d = qModZMk 0 0) :
    ∃ q : Int, a = q * ((d + 1 : Nat) : Int) := by
  let P : QModZ → Prop :=
    Quot.lift (fun x => qModZRel x (0, 0)) (fun _ _ hxy =>
      propext ⟨fun hx => qModZRel_trans (qModZRel_symm hxy) hx,
               fun hy => qModZRel_trans hxy hy⟩)
  have h0 : P (qModZMk 0 0) := qModZRel_refl (0, 0)
  have ha : P (qModZMk a d) := h.symm ▸ h0
  rcases ha with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
  simp only [h1, Int.mul_one, Int.zero_mul, Int.sub_zero] at hq
  exact hq

private theorem qModZMk_fin_ne_zero (m : Nat) (a : Fin (m + 1)) (hne : a.val ≠ 0) :
    qModZMk (a.val : Int) m ≠ qModZMk 0 0 := by
  intro heq
  rcases qModZMk_eq_zero_imp_dvd (a.val : Int) m heq with ⟨q, hq⟩
  have hlt := a.isLt
  cases Int.decLe q 0 with
  | isTrue hle =>
    have hmul : q * ((m + 1 : Nat) : Int) ≤ 0 := by
      have h1 : q * ((m + 1 : Nat) : Int) ≤ 0 * ((m + 1 : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      omega
    omega
  | isFalse hgt =>
    have h1 : 1 * ((m + 1 : Nat) : Int) ≤ q * ((m + 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private def zmodToQModZ (m : Nat) : AbHom (zmodAbGroup m) qModZGroup where
  toFun a := qModZMk (a.val : Int) m
  map_add a b := by
    apply Quot.sound
    simp only [zmodAbGroup, zmodAdd]
    have hdiv : (a.val + b.val) % (m + 1) + (m + 1) * ((a.val + b.val) / (m + 1)) = a.val + b.val := by
      rw [Nat.add_comm]; exact Nat.div_add_mod (a.val + b.val) (m + 1)
    refine ⟨-(((a.val + b.val) / (m + 1) : Nat) : Int), ?_⟩
    rw [qFracAdd_den]
    simp only [qFracAdd]
    have hcast : (((a.val + b.val) % (m + 1) : Nat) : Int) =
        ((a.val : Int) + (b.val : Int)) - (((a.val + b.val) / (m + 1) : Nat) : Int) * ((m + 1 : Nat) : Int) := by
      have hc : (((a.val + b.val) % (m + 1) : Nat) : Int) +
          ((m + 1 : Nat) : Int) * (((a.val + b.val) / (m + 1) : Nat) : Int) =
          (a.val : Int) + (b.val : Int) := by
        have h2 := congrArg (fun k : Nat => (k : Int)) hdiv
        simp only [Int.natCast_add, Int.natCast_mul] at h2
        exact h2
      rw [Int.mul_comm (((a.val + b.val) / (m + 1) : Nat) : Int) ((m + 1 : Nat) : Int)]
      omega
    rw [hcast]
    generalize ((m + 1 : Nat) : Int) = M
    generalize (((a.val + b.val) / (m + 1) : Nat) : Int) = Q
    rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.neg_mul]
    have e1 : Q * M * (M * M) = Q * (M * (M * M)) := Int.mul_assoc Q M (M * M)
    have e2 : (a.val : Int) * (M * M) = (a.val : Int) * M * M := (Int.mul_assoc _ _ _).symm
    have e3 : (b.val : Int) * (M * M) = (b.val : Int) * M * M := (Int.mul_assoc _ _ _).symm
    rw [e1, e2, e3]; omega

private theorem separate_nonzero_tors (r : Nat) :
    ∀ (ms : List Nat) (t : TorsTuple ms), t ≠ torsZero ms →
      ∃ η : AbHom (fgAbGroup r ms) qModZGroup, η.toFun (fun _ => 0, t) ≠ qModZGroup.zero
  | [], _, ht => False.elim (ht rfl)
  | m :: rest, (a, t'), ht => by
    cases Nat.decEq a.val 0 with
    | isFalse hne =>
      refine ⟨{ toFun := fun x => (zmodToQModZ m).toFun x.2.1,
                map_add := fun x y => (zmodToQModZ m).map_add x.2.1 y.2.1 }, ?_⟩
      exact qModZMk_fin_ne_zero m a hne
    | isTrue h0 =>
      have ht' : t' ≠ torsZero rest := by
        intro heq
        apply ht
        apply Prod.ext
        · exact Fin.ext h0
        · exact heq
      rcases separate_nonzero_tors r rest t' ht' with ⟨η', hη'⟩
      refine ⟨{ toFun := fun x => η'.toFun (x.1, x.2.2),
                map_add := fun x y => η'.map_add (x.1, x.2.2) (y.1, y.2.2) }, hη'⟩

private theorem eta_detects_torsion (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G)
    (ht : IsTorsion (fgAbGroup r ms) x) (hne : x ≠ (fgAbGroup r ms).zero) :
    ∃ η : AbHom (fgAbGroup r ms) qModZGroup, η.toFun x ≠ qModZGroup.zero := by
  have hx1 : x.1 = fun _ => 0 := (chernChar_ker_iff_torsion r ms x).mpr ht
  have hx2 : x.2 ≠ torsZero ms := by
    intro h2
    apply hne
    exact Prod.ext hx1 h2
  rcases separate_nonzero_tors r ms x.2 hx2 with ⟨η, hη⟩
  refine ⟨η, ?_⟩
  have hxeq : x = (fun _ => 0, x.2) := Prod.ext hx1 rfl
  rw [hxeq]
  exact hη

private theorem joint_completeness (r : Nat) (ms : List Nat) (x y : (fgAbGroup r ms).G) :
    x = y ↔
      (chernChar r ms).toFun x = (chernChar r ms).toFun y ∧
      ∀ η : AbHom (fgAbGroup r ms) qModZGroup, η.toFun x = η.toFun y := by
  constructor
  · intro h; subst h; exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨hch, heta⟩
    let d := (fgAbGroup r ms).add x ((fgAbGroup r ms).neg y)
    have hd_ch : (chernChar r ms).toFun d = (freeAbGroup r).zero := by
      simp only [d, chernChar, fgAbGroup, freeAbGroup]
      funext i
      have hi : x.1 i = y.1 i := congrFun hch i
      rw [hi, Int.add_right_neg]
    have hd_tors : IsTorsion (fgAbGroup r ms) d := (chernChar_ker_iff_torsion r ms d).mp hd_ch
    have hd_eq : d.1 = fun _ => 0 := hd_ch
    have hd_snd : d.2 = torsZero ms := by
      -- Prove constructively by contradiction using separate_nonzero_tors
      have hnot : ¬ (d.2 ≠ torsZero ms) := by
        intro hne
        rcases separate_nonzero_tors r ms d.2 hne with ⟨η, hη⟩
        have hdeq : d = (fun _ => 0, d.2) := Prod.ext hd_eq rfl
        have hzero : η.toFun d = qModZGroup.zero := by
          simp only [d]
          rw [η.map_add, abHom_map_neg, heta η, ab_add_right_neg]
        rw [hdeq] at hzero
        exact hη hzero
      -- Use decidability of equality on TorsTuple ms
      have hdec : ∀ (ls : List Nat) (u v : TorsTuple ls), Decidable (u = v) := by
        intro ls
        induction ls with
        | nil => intro _ _; exact isTrue rfl
        | cons k rs ih =>
          intro ⟨u1, u2⟩ ⟨v1, v2⟩
          cases Nat.decEq u1.val v1.val with
          | isFalse hne => exact isFalse (fun h => hne (congrArg (fun p => p.1.val) h))
          | isTrue h1 =>
            cases ih u2 v2 with
            | isFalse hne => exact isFalse (fun h => hne (congrArg Prod.snd h))
            | isTrue h2 => exact isTrue (Prod.ext (Fin.ext h1) h2)
      cases hdec ms d.2 (torsZero ms) with
      | isTrue h => exact h
      | isFalse h => exact False.elim (hnot h)
    have hd0 : d = (fgAbGroup r ms).zero := Prod.ext hd_eq hd_snd
    have hxy : (fgAbGroup r ms).add x ((fgAbGroup r ms).neg y) =
        (fgAbGroup r ms).add y ((fgAbGroup r ms).neg y) := by
      rw [ab_add_right_neg]; exact hd0
    rw [(fgAbGroup r ms).add_comm x, (fgAbGroup r ms).add_comm y] at hxy
    exact ab_add_left_cancel (fgAbGroup r ms) hxy

/-! ### Part 4: Concrete Witnesses ($\mathbb{R}\mathbb{P}^2$, $L(p, 1)$, Adams Operations) -/

private theorem lens_witness (m : Nat) :
    let K := fgAbGroup 1 [m + 1]
    let y : K.G := (fun _ => 0, (⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩, ()))
    y ≠ K.zero ∧
    nsmul K (m + 2) y = K.zero ∧
    (chernChar 1 [m + 1]).toFun y = (freeAbGroup 1).zero ∧
    ∃ η : AbHom K qModZGroup, η.toFun y ≠ qModZGroup.zero := by
  dsimp only
  let K := fgAbGroup 1 [m + 1]
  let y : K.G := (fun _ => 0, (⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩, ()))
  have hne : y ≠ K.zero := by
    intro h
    have h1 := congrArg (fun p : K.G => p.2.1.val) h
    change 1 = 0 at h1
    omega
  have htors : nsmul K (m + 2) y = K.zero := by
    apply Prod.ext
    · rw [nsmul_fgAb_fst]
      funext i
      rw [nsmul_freeAb]
      simp [y, K, fgAbGroup]
    · exact nsmul_fgAb_snd_zero 1 [m + 1] (m + 2) y ⟨1, by simp [torsOrder]⟩
  have hch : (chernChar 1 [m + 1]).toFun y = (freeAbGroup 1).zero := rfl
  refine ⟨hne, htors, hch, ?_⟩
  exact eta_detects_torsion 1 [m + 1] y ⟨m + 2, by omega, htors⟩ hne

private theorem adams_on_zmod (m k : Nat) :
    (∀ x : (zmodAbGroup m).G, (m + 1) ∣ (k - 1) → 1 ≤ k → nsmul (zmodAbGroup m) k x = x) ∧
    (∀ x : (zmodAbGroup m).G, (m + 1) ∣ k → nsmul (zmodAbGroup m) k x = (zmodAbGroup m).zero) := by
  constructor
  · intro x ⟨q, hq⟩ hk
    have h0 := nsmul_zmod m k x
    have hk_eq : k = (m + 1) * q + 1 := by omega
    exact Fin.ext (by
      rw [h0, hk_eq, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt])
  · intro x ⟨q, hq⟩
    have h0 := nsmul_zmod m k x
    exact Fin.ext (by
      rw [h0, hq, Nat.mul_assoc, Nat.mul_mod_right]; rfl)

end OMA.P_mo_312890

theorem OMA.solution : type_of% @OMA.S_mo_312890.main :=
  ⟨OMA.P_mo_312890.part1_main,
   OMA.P_mo_312890.part2_main,
   ⟨OMA.P_mo_312890.qModZGroup,
    OMA.P_mo_312890.isQModZGroup_qModZGroup,
    OMA.P_mo_312890.eta_detects_torsion,
    OMA.P_mo_312890.joint_completeness,
    OMA.P_mo_312890.lens_witness⟩,
   OMA.P_mo_312890.adams_on_zmod⟩
