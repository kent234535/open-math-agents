import OMAStatements.S_mo_417721

open OMA.S_mo_417721

/-!
# Proof of MathOverflow 417721: $\mathbb{G}_m$-extensions vs. line bundles over abelian varieties

All helper declarations are `private`. The proof is structured into four self-contained parts:
1. **Barsotti-Weil image** (`part1_barsotti_weil`): `IsPrimitive hhalf L ↔ InPic0 L` and
   canonical bijection with `AbHom Λ U`.
2. **Degree restriction on polarized elliptic curves** (`part2_degree_restriction`):
   primitive bundles have degree $0$, while the explicit symplectic Appell-Humbert pair
   $L_{\mathrm{pol}} = (E_{\mathrm{pol}}, \alpha_{\mathrm{pol}})$ has degree $1$ and is not primitive.
3. **Freeness of $\mathrm{Div}^0(X)$ and vanishing of $\mathrm{Ext}^1_{\mathrm{Ab}}(\mathrm{Div}^0(X), G)$**
   (`part3_div0_free_ext1_zero`): constructive universal property of `freeAbGrp`, isomorphism
   `div0Grp X ≅ freeAbGrp { P : X // P ≠ P0 }`, splitting of every Schreier extension, and
   vanishing of `Ext1Carrier (div0Grp X) G` and `ext1Pullback q`.
4. **Exact $\mathrm{Hom}$-$\mathrm{Ext}^1$ connecting sequence and concrete non-isomorphism**
   (`part4_jacobian_ext1`): surjective connecting map $\delta : \mathrm{Hom}(\mathrm{Prin}, G)
   \twoheadrightarrow \mathrm{Ext}^1(J, G)$ with $\ker(\delta) = \mathrm{im}(\iota^*)$, and
   concrete non-split $\mathbb{Z}/4\mathbb{Z}$ witness showing $\mathrm{Ext}^1(\mathbb{Z}/2\mathbb{Z},
   \mathbb{Z}/2\mathbb{Z}) \ne 0$ while $\mathrm{Ext}^1(\mathrm{Div}^0(\mathrm{Bool}), \mathbb{Z}/2\mathbb{Z}) = 0$.
-/

/-! ## Section 1: Elementary abelian group helpers -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_cancel_left (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  calc b = A.add A.zero b := (A.zero_add b).symm
    _ = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
    _ = A.add (A.neg a) (A.add a c) := by rw [h]
    _ = A.add (A.add (A.neg a) a) c := (A.add_assoc _ _ _).symm
    _ = A.add A.zero c := by rw [A.add_left_neg]
    _ = c := A.zero_add c

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  calc A.neg A.zero = A.add (A.neg A.zero) A.zero := (ab_add_zero A _).symm
    _ = A.zero := A.add_left_neg A.zero

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply ab_cancel_left A (a := A.neg a)
  rw [ab_add_right_neg, A.add_left_neg]

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_cancel_left A (a := A.add a b)
  rw [ab_add_right_neg]
  calc A.zero = A.add A.zero A.zero := (A.zero_add A.zero).symm
    _ = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
        rw [ab_add_right_neg, ab_add_right_neg]
    _ = A.add (A.add a b) (A.add (A.neg a) (A.neg b)) := by
        rw [A.add_assoc a (A.neg a) (A.add b (A.neg b)),
            ← A.add_assoc (A.neg a) b (A.neg b),
            A.add_comm (A.neg a) b,
            A.add_assoc b (A.neg a) (A.neg b),
            ← A.add_assoc a b (A.add (A.neg a) (A.neg b))]

private theorem ab_swap4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc a b (A.add c d), ← A.add_assoc b c d, A.add_comm b c,
      A.add_assoc c b d, ← A.add_assoc a c (A.add b d)]

private theorem hom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_cancel_left B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem hom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_cancel_left B (a := f.toFun a)
  rw [← f.map_add, ab_add_right_neg, hom_map_zero, ab_add_right_neg]

/-! ## Section 2: Part 1 — Barsotti-Weil image and dual torus bijection -/

private theorem altForm_zero_left {Λ : AbGrp} (E : AltForm Λ) (y : Λ.Carrier) :
    E.eval Λ.zero y = 0 := by
  have h := E.add_left Λ.zero Λ.zero y
  rw [Λ.zero_add] at h
  omega

private theorem altForm_zero_right {Λ : AbGrp} (E : AltForm Λ) (x : Λ.Carrier) :
    E.eval x Λ.zero = 0 := by
  have h := E.add_right x Λ.zero Λ.zero
  rw [Λ.zero_add] at h
  omega

private theorem part1_prim_iff_pic0 (Λ U : AbGrp) (half : U.Carrier)
    (hhalf : U.add half half = U.zero) (L : AHPair Λ U half) :
    IsPrimitive hhalf L ↔ InPic0 L := by
  constructor
  · intro hprim x y
    have hf := hprim.1 (x, Λ.zero) (Λ.zero, y)
    dsimp only [ahPullback, ahAdd, addHom, fstHom, sndHom] at hf
    rw [ab_add_zero Λ x, Λ.zero_add y, altForm_zero_right L.form x, altForm_zero_left L.form y] at hf
    omega
  · intro h0
    constructor
    · intro p q
      dsimp only [ahPullback, ahAdd, addHom, fstHom, sndHom]
      rw [h0, h0, h0]; rfl
    · intro p
      dsimp only [ahPullback, ahAdd, addHom, fstHom, sndHom]
      rw [L.semi_add p.1 p.2, h0 p.1 p.2]
      change U.add (U.add (L.semi p.1) (L.semi p.2)) U.zero = _
      exact ab_add_zero U _

private theorem part1_barsotti_weil (Λ U : AbGrp) (half : U.Carrier)
    (hhalf : U.add half half = U.zero) :
    (∀ L : AHPair Λ U half, IsPrimitive hhalf L ↔ InPic0 L) ∧
    (∀ L : AHPair Λ U half, InPic0 L → ∃ φ : AbHom Λ U, ∀ x, L.semi x = φ.toFun x) ∧
    (∀ φ : AbHom Λ U, ∃ L : AHPair Λ U half,
      IsPrimitive hhalf L ∧ (∀ x, L.semi x = φ.toFun x) ∧
      ∀ L' : AHPair Λ U half, IsPrimitive hhalf L' → (∀ x, L'.semi x = φ.toFun x) → ahEq L' L) := by
  refine ⟨part1_prim_iff_pic0 Λ U half hhalf, ?_, ?_⟩
  · intro L h0
    refine ⟨⟨L.semi, fun x y => ?_⟩, fun _ => rfl⟩
    rw [L.semi_add x y, h0 x y]
    change U.add (U.add (L.semi x) (L.semi y)) U.zero = _
    exact ab_add_zero U _
  · intro φ
    let L : AHPair Λ U half :=
      { form := ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
        semi := φ.toFun
        semi_add := fun x y => by
          change φ.toFun (Λ.add x y) = U.add (U.add (φ.toFun x) (φ.toFun y)) U.zero
          rw [ab_add_zero, φ.map_add] }
    have hL0 : InPic0 L := fun _ _ => rfl
    refine ⟨L, (part1_prim_iff_pic0 Λ U half hhalf L).mpr hL0, fun _ => rfl, ?_⟩
    intro L' hprim' hsemi'
    have hL'0 : InPic0 L' := (part1_prim_iff_pic0 Λ U half hhalf L').mp hprim'
    exact ⟨fun x y => hL'0 x y, hsemi'⟩

/-! ## Section 3: Part 2 — Degree restriction on a principally polarized elliptic curve -/

private theorem halfMul_add (U : AbGrp) (half : U.Carrier) (hhalf : U.add half half = U.zero)
    (a b : Int) :
    halfMul U half (a + b) = U.add (halfMul U half a) (halfMul U half b) := by
  dsimp only [halfMul]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_pos ha, if_pos hb, if_pos hab, U.zero_add]
  · have hab : ¬ (a + b) % 2 = 0 := by omega
    rw [if_pos ha, if_neg hb, if_neg hab, U.zero_add]
  · have hab : ¬ (a + b) % 2 = 0 := by omega
    rw [if_neg ha, if_pos hb, if_neg hab, ab_add_zero]
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_neg ha, if_neg hb, if_pos hab, hhalf]

private theorem halfMul_mod2_eq (U : AbGrp) (half : U.Carrier) {a b : Int}
    (h : a % 2 = b % 2) : halfMul U half a = halfMul U half b := by
  dsimp only [halfMul]
  rw [h]

private theorem part2_degree_restriction (U : AbGrp) (half : U.Carrier)
    (hhalf : U.add half half = U.zero) :
    (∀ L : AHPair z2Lattice U half, IsPrimitive hhalf L → ellipticDeg L = 0) ∧
    (∃ Lpol : AHPair z2Lattice U half, ellipticDeg Lpol = 1 ∧ ¬ IsPrimitive hhalf Lpol) := by
  constructor
  · intro L hprim
    have h0 : InPic0 L := (part1_prim_iff_pic0 z2Lattice U half hhalf L).mp hprim
    exact h0 ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))
  · let Epol : AltForm z2Lattice :=
      { eval := fun (p q : Int × Int) => p.1 * q.2 - p.2 * q.1
        add_left := fun (p q r : Int × Int) => by
          change (p.1 + q.1) * r.2 - (p.2 + q.2) * r.1 =
            (p.1 * r.2 - p.2 * r.1) + (q.1 * r.2 - q.2 * r.1)
          rw [Int.add_mul, Int.add_mul]; omega
        add_right := fun (p q r : Int × Int) => by
          change p.1 * (q.2 + r.2) - p.2 * (q.1 + r.1) =
            (p.1 * q.2 - p.2 * q.1) + (p.1 * r.2 - p.2 * r.1)
          rw [Int.mul_add, Int.mul_add]; omega
        alt := fun (p : Int × Int) => by
          rw [Int.mul_comm p.2 p.1]; omega }
    let Lpol : AHPair z2Lattice U half :=
      { form := Epol
        semi := fun (p : Int × Int) => halfMul U half (p.1 * p.2)
        semi_add := fun (p q : Int × Int) => by
          change halfMul U half ((p.1 + q.1) * (p.2 + q.2)) =
            U.add (U.add (halfMul U half (p.1 * p.2)) (halfMul U half (q.1 * q.2)))
                  (halfMul U half (p.1 * q.2 - p.2 * q.1))
          rw [← halfMul_add U half hhalf, ← halfMul_add U half hhalf]
          apply halfMul_mod2_eq
          have hexp : (p.1 + q.1) * (p.2 + q.2) =
              (p.1 * p.2 + q.1 * q.2 + (p.1 * q.2 - p.2 * q.1)) + 2 * (p.2 * q.1) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q.1 p.2]
            omega
          rw [hexp]; omega }
    refine ⟨Lpol, rfl, ?_⟩
    intro hprim
    have h0 : ellipticDeg Lpol = 0 :=
      (part1_prim_iff_pic0 z2Lattice U half hhalf Lpol).mp hprim ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))
    have h1 : ellipticDeg Lpol = 1 := rfl
    rw [h1] at h0
    omega

/-! ## Section 4: Constructive universal property of `freeAbGrp` and `div0Grp` isomorphism -/

private def natSmul (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add x (natSmul A n x)

private def zsmul (A : AbGrp) (n : Int) (x : A.Carrier) : A.Carrier :=
  match n with
  | Int.ofNat k => natSmul A k x
  | Int.negSucc k => A.neg (natSmul A (k + 1) x)

private theorem natSmul_add (A : AbGrp) (m n : Nat) (x : A.Carrier) :
    natSmul A (m + n) x = A.add (natSmul A m x) (natSmul A n x) := by
  induction m with
  | zero =>
      dsimp only [natSmul]
      rw [Nat.zero_add, A.zero_add]
  | succ k ih =>
      rw [Nat.succ_add]
      dsimp only [natSmul]
      rw [ih, A.add_assoc]

private theorem natSmul_sub (A : AbGrp) (m n : Nat) (x : A.Carrier) :
    zsmul A (Int.ofNat m - Int.ofNat n) x = A.add (natSmul A m x) (A.neg (natSmul A n x)) := by
  by_cases h : n ≤ m
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have hsub : Int.ofNat m - Int.ofNat n = Int.ofNat d := by
      subst hd; simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub, hd]
    dsimp only [zsmul]
    rw [natSmul_add, A.add_comm (natSmul A n x) (natSmul A d x), A.add_assoc,
        ab_add_right_neg, ab_add_zero]
  · have hlt : m < n := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsub : Int.ofNat m - Int.ofNat n = Int.negSucc d := by
      subst hd; rw [Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub, hd]
    dsimp only [zsmul]
    have h1 : Nat.succ m + d = m + (d + 1) := by omega
    rw [h1, natSmul_add A m (d + 1) x, ab_neg_add, ← A.add_assoc, ab_add_right_neg, A.zero_add]

private theorem zsmul_add (A : AbGrp) (a b : Int) (x : A.Carrier) :
    zsmul A (a + b) x = A.add (zsmul A a x) (zsmul A b x) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change zsmul A (Int.ofNat (m + n)) x = A.add (natSmul A m x) (natSmul A n x)
          exact natSmul_add A m n x
      | negSucc n =>
          have heq : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
            rw [Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
          rw [heq]
          exact natSmul_sub A m (n + 1) x
  | negSucc m =>
      cases b with
      | ofNat n =>
          have heq : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
            rw [Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
          rw [heq, A.add_comm]
          exact natSmul_sub A n (m + 1) x
      | negSucc n =>
          have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
            rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
          rw [heq]
          dsimp only [zsmul]
          have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
          rw [h1, natSmul_add, ab_neg_add]

private def sumListAb {X : Type} (A : AbGrp) (φ : X → A.Carrier) : List (X × Int) → A.Carrier
  | [] => A.zero
  | (y, n) :: rest => A.add (zsmul A n (φ y)) (sumListAb A φ rest)

private def sumKeysAb {X : Type} (A : AbGrp) (φ : X → A.Carrier) :
    List X → (X → Int) → A.Carrier
  | [], _ => A.zero
  | a :: t, f => A.add (zsmul A (f a) (φ a)) (sumKeysAb A φ t f)

private theorem mem_dedupKeys {X : Type} [DecidableEq X] (K : List X) (x : X) :
    x ∈ dedupKeys K ↔ x ∈ K := by
  induction K with
  | nil => exact ⟨fun hx => hx, fun hx => hx⟩
  | cons a t ih =>
      dsimp only [dedupKeys]
      by_cases ha : a ∈ t
      · rw [if_pos ha, ih]
        exact ⟨fun hx => List.mem_cons_of_mem a hx, fun hx => by
          cases hx with
          | head => exact ha
          | tail _ ht => exact ht⟩
      · rw [if_neg ha]
        exact ⟨fun hx => by
          cases hx with
          | head => exact List.Mem.head t
          | tail _ ht => exact List.mem_cons_of_mem a (ih.mp ht),
          fun hx => by
          cases hx with
          | head => exact List.Mem.head _
          | tail _ ht => exact List.mem_cons_of_mem a (ih.mpr ht)⟩

private theorem dedupKeys_pw {X : Type} [DecidableEq X] (K : List X) :
    List.Pairwise (· ≠ ·) (dedupKeys K) := by
  induction K with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
      dsimp only [dedupKeys]
      by_cases ha : a ∈ t
      · rw [if_pos ha]; exact ih
      · rw [if_neg ha]
        exact List.Pairwise.cons (fun b hb heq => ha ((mem_dedupKeys t a).mp (heq ▸ hb))) ih

private theorem sumKeysAb_add {X : Type} (A : AbGrp) (φ : X → A.Carrier)
    (K : List X) (f g : X → Int) :
    sumKeysAb A φ K (fun x => f x + g x) =
      A.add (sumKeysAb A φ K f) (sumKeysAb A φ K g) := by
  induction K with
  | nil => exact (A.zero_add A.zero).symm
  | cons a t ih =>
      dsimp only [sumKeysAb]
      rw [zsmul_add, ih, ab_swap4]

private theorem sumKeysAb_zero_not_mem {X : Type} [DecidableEq X] (A : AbGrp) (φ : X → A.Carrier)
    (K : List X) (y : X) (n : Int) (hnot : y ∉ K) :
    sumKeysAb A φ K (fun x => if y = x then n else 0) = A.zero := by
  induction K with
  | nil => rfl
  | cons a t ih =>
      dsimp only [sumKeysAb]
      have hya : ¬ (y = a) := fun heq => hnot (heq ▸ List.Mem.head t)
      rw [if_neg hya, ih (fun hm => hnot (List.mem_cons_of_mem a hm))]
      exact A.zero_add A.zero

private theorem sumKeysAb_single {X : Type} [DecidableEq X] (A : AbGrp) (φ : X → A.Carrier)
    (K : List X) (y : X) (n : Int) (hnd : List.Pairwise (· ≠ ·) K) (hy : y ∈ K) :
    sumKeysAb A φ K (fun x => if y = x then n else 0) = zsmul A n (φ y) := by
  induction K with
  | nil => cases hy
  | cons a t ih =>
      dsimp only [sumKeysAb]
      cases hnd with
      | cons ha_ne hnd_t =>
          cases hy with
          | head =>
              rw [if_pos rfl, sumKeysAb_zero_not_mem A φ t y n (fun hm => ha_ne y hm rfl),
                  ab_add_zero]
          | tail _ hyt =>
              have hya : ¬ (y = a) := fun heq => ha_ne y hyt heq.symm
              rw [if_neg hya, ih hnd_t hyt]
              exact A.zero_add _

private theorem sumListAb_eq_sumKeysAb {X : Type} [DecidableEq X] (A : AbGrp) (φ : X → A.Carrier)
    (K : List X) (L : List (X × Int)) (hnd : List.Pairwise (· ≠ ·) K)
    (hsub : ∀ p ∈ L, p.1 ∈ K) :
    sumListAb A φ L = sumKeysAb A φ K (evalList L) := by
  induction L with
  | nil =>
      dsimp only [sumListAb]
      clear hnd hsub
      induction K with
      | nil => rfl
      | cons a t ih =>
          dsimp only [sumKeysAb]
          rw [← ih]
          exact (A.zero_add A.zero).symm
  | cons p t ih =>
      dsimp only [sumListAb, evalList]
      rw [sumKeysAb_add, sumKeysAb_single A φ K p.1 p.2 hnd (hsub p (List.Mem.head t)),
          ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))]

private def freeAbLift {X : Type} [DecidableEq X] {A : AbGrp} (φ : X → A.Carrier) :
    AbHom (freeAbGrp X) A where
  toFun := Quot.lift (sumListAb A φ) (by
    intro L1 L2 h
    let K := dedupKeys (L1.map Prod.fst ++ L2.map Prod.fst)
    have hndK : List.Pairwise (· ≠ ·) K := dedupKeys_pw _
    have hsub1 : ∀ p ∈ L1, p.1 ∈ K := fun p hp =>
      (mem_dedupKeys _ p.1).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
    have hsub2 : ∀ p ∈ L2, p.1 ∈ K := fun p hp =>
      (mem_dedupKeys _ p.1).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
    rw [sumListAb_eq_sumKeysAb A φ K L1 hndK hsub1, sumListAb_eq_sumKeysAb A φ K L2 hndK hsub2]
    have hfun : evalList L1 = evalList L2 := funext h
    rw [hfun])
  map_add a b := by
    induction a using Quot.ind with | _ L1 =>
    induction b using Quot.ind with | _ L2 =>
    change sumListAb A φ (L1 ++ L2) = A.add (sumListAb A φ L1) (sumListAb A φ L2)
    induction L1 with
    | nil => exact (A.zero_add _).symm
    | cons p t ih =>
        dsimp only [List.cons_append, sumListAb]
        rw [ih, A.add_assoc]

private def freeAbSingle {X : Type} [DecidableEq X] (x : X) : (freeAbGrp X).Carrier :=
  Quot.mk FreeAbRel [(x, 1)]

private theorem freeAbLift_single {X : Type} [DecidableEq X] {A : AbGrp}
    (φ : X → A.Carrier) (x : X) :
    (freeAbLift φ).toFun (freeAbSingle x) = φ x := by
  change A.add (A.add (φ x) A.zero) A.zero = φ x
  rw [ab_add_zero, ab_add_zero]

private theorem freeAb_hom_single_mul {X : Type} [DecidableEq X] {A : AbGrp}
    (f : AbHom (freeAbGrp X) A) (x : X) (n : Int) :
    f.toFun (Quot.mk FreeAbRel [(x, n)]) = zsmul A n (f.toFun (freeAbSingle x)) := by
  have hnat : ∀ k : Nat,
      f.toFun (Quot.mk FreeAbRel [(x, Int.ofNat k)]) = natSmul A k (f.toFun (freeAbSingle x)) := by
    intro k
    induction k with
    | zero =>
        have hz : (Quot.mk FreeAbRel [(x, Int.ofNat 0)] : (freeAbGrp X).Carrier) = (freeAbGrp X).zero := by
          apply Quot.sound; intro y; dsimp only [evalList]
          by_cases hxy : x = y
          · rw [if_pos hxy]; rfl
          · rw [if_neg hxy]; rfl
        rw [hz, hom_map_zero]; rfl
    | succ m ih =>
        let qm : (freeAbGrp X).Carrier := Quot.mk FreeAbRel [(x, Int.ofNat m)]
        have hadd : (Quot.mk FreeAbRel [(x, Int.ofNat (m + 1))] : (freeAbGrp X).Carrier) =
            (freeAbGrp X).add (freeAbSingle x) qm := by
          apply Quot.sound; intro y
          change (if x = y then Int.ofNat (m + 1) else 0) + 0 =
            (if x = y then (1 : Int) else 0) + ((if x = y then Int.ofNat m else 0) + 0)
          by_cases hxy : x = y
          · rw [if_pos hxy, if_pos hxy, if_pos hxy]; simp only [Int.ofNat_eq_natCast]; omega
          · rw [if_neg hxy, if_neg hxy, if_neg hxy]; rfl
        rw [hadd, f.map_add, ih]; rfl
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
      let qk : (freeAbGrp X).Carrier := Quot.mk FreeAbRel [(x, Int.ofNat (k + 1))]
      have hneg : (Quot.mk FreeAbRel [(x, Int.negSucc k)] : (freeAbGrp X).Carrier) =
          (freeAbGrp X).neg qk := by
        apply Quot.sound; intro y
        change (if x = y then Int.negSucc k else 0) + 0 =
          (if x = y then -Int.ofNat (k + 1) else 0) + 0
        by_cases hxy : x = y
        · rw [if_pos hxy, if_pos hxy, Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
        · rw [if_neg hxy, if_neg hxy]
      rw [hneg, hom_map_neg, hnat (k + 1)]; rfl

private theorem freeAb_hom_ext {X : Type} [DecidableEq X] {A : AbGrp}
    (f g : AbHom (freeAbGrp X) A)
    (h : ∀ x : X, f.toFun (freeAbSingle x) = g.toFun (freeAbSingle x)) :
    ∀ u : (freeAbGrp X).Carrier, f.toFun u = g.toFun u := by
  intro u
  induction u using Quot.ind with | _ L =>
  induction L with
  | nil =>
      change f.toFun (freeAbGrp X).zero = g.toFun (freeAbGrp X).zero
      rw [hom_map_zero f, hom_map_zero g]
  | cons p t ih =>
      let qp : (freeAbGrp X).Carrier := Quot.mk FreeAbRel [p]
      let qt : (freeAbGrp X).Carrier := Quot.mk FreeAbRel t
      have hcons : (Quot.mk FreeAbRel (p :: t) : (freeAbGrp X).Carrier) =
          (freeAbGrp X).add qp qt := rfl
      rw [hcons, f.map_add qp qt, g.map_add qp qt, ih,
          freeAb_hom_single_mul f p.1 p.2, freeAb_hom_single_mul g p.1 p.2, h p.1]

private def dropP0 {X : Type} [DecidableEq X] (P0 : X) :
    List (X × Int) → List ({ P : X // P ≠ P0 } × Int)
  | [] => []
  | (y, n) :: rest =>
      if h : y = P0 then dropP0 P0 rest
      else (⟨y, h⟩, n) :: dropP0 P0 rest

private theorem evalList_dropP0 {X : Type} [DecidableEq X] (P0 : X)
    (L : List (X × Int)) (q : { P : X // P ≠ P0 }) :
    evalList (dropP0 P0 L) q = evalList L q.1 := by
  induction L with
  | nil => rfl
  | cons p t ih =>
      dsimp only [dropP0, evalList]
      by_cases hp : p.1 = P0
      · rw [dif_pos hp, ih]
        have hne : p.1 ≠ q.1 := fun heq => q.2 (heq.symm.trans hp)
        rw [if_neg hne]; omega
      · rw [dif_neg hp]
        dsimp only [evalList]
        rw [ih]
        by_cases hpq : p.1 = q.1
        · have hsub : (⟨p.1, hp⟩ : { P : X // P ≠ P0 }) = q := Subtype.ext hpq
          rw [if_pos hsub, if_pos hpq]
        · have hsub : ¬ ((⟨p.1, hp⟩ : { P : X // P ≠ P0 }) = q) := fun heq =>
            hpq (congrArg Subtype.val heq)
          rw [if_neg hsub, if_neg hpq]

private theorem dropP0_append {X : Type} [DecidableEq X] (P0 : X)
    (L1 L2 : List (X × Int)) :
    dropP0 P0 (L1 ++ L2) = dropP0 P0 L1 ++ dropP0 P0 L2 := by
  induction L1 with
  | nil => rfl
  | cons p t ih =>
      dsimp only [List.cons_append, dropP0]
      by_cases hp : p.1 = P0
      · rw [dif_pos hp, dif_pos hp, ih]
      · rw [dif_neg hp, dif_neg hp, List.cons_append, ih]

private theorem listDeg_eq_sumKeys {X : Type} [DecidableEq X]
    (K : List X) (L : List (X × Int)) (hnd : List.Pairwise (· ≠ ·) K)
    (hsub : ∀ p ∈ L, p.1 ∈ K) :
    listDeg L = sumKeys K (evalList L) := by
  have hsum_add : ∀ (K' : List X) (f g : X → Int),
      sumKeys K' (fun x => f x + g x) = sumKeys K' f + sumKeys K' g := by
    intro K' f g; induction K' with
    | nil => rfl
    | cons a t ih => dsimp only [sumKeys]; rw [ih]; omega
  have hsum_zero : ∀ (K' : List X) (y : X) (n : Int),
      y ∉ K' → sumKeys K' (fun x => if y = x then n else 0) = 0 := by
    intro K' y n hnot; induction K' with
    | nil => rfl
    | cons a t ih =>
        dsimp only [sumKeys]
        have hya : ¬ (y = a) := fun heq => hnot (heq ▸ List.Mem.head t)
        rw [if_neg hya, ih (fun hm => hnot (List.mem_cons_of_mem a hm))]; omega
  have hsum_single : ∀ (K' : List X) (y : X) (n : Int),
      List.Pairwise (· ≠ ·) K' → y ∈ K' →
      sumKeys K' (fun x => if y = x then n else 0) = n := by
    intro K' y n hnd' hy; induction K' with
    | nil => cases hy
    | cons a t ih =>
        dsimp only [sumKeys]
        cases hnd' with
        | cons ha_ne hnd_t =>
            cases hy with
            | head => rw [if_pos rfl, hsum_zero t y n (fun hm => ha_ne y hm rfl)]; omega
            | tail _ hyt =>
                have hya : ¬ (y = a) := fun heq => ha_ne y hyt heq.symm
                rw [if_neg hya, ih hnd_t hyt]; omega
  induction L with
  | nil =>
      dsimp only [listDeg]
      clear hnd hsub
      induction K with
      | nil => rfl
      | cons a t ih => dsimp only [sumKeys]; rw [← ih]; rfl
  | cons p t ih =>
      dsimp only [listDeg, evalList]
      rw [hsum_add, hsum_single K p.1 p.2 hnd (hsub p (List.Mem.head t)),
          ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))]

private def div0IsoFreeAb (X : Type) [DecidableEq X] (P0 : X) :
    AbIso (div0Grp X) (freeAbGrp { P : X // P ≠ P0 }) :=
  let toFree : AbHom (freeAbGrp X) (freeAbGrp { P : X // P ≠ P0 }) :=
    { toFun := Quot.lift (fun L => Quot.mk FreeAbRel (dropP0 P0 L)) (by
        intro L1 L2 h
        apply Quot.sound; intro q
        rw [evalList_dropP0 P0 L1 q, evalList_dropP0 P0 L2 q, h q.1])
      map_add := fun a b => by
        induction a using Quot.ind with | _ L1 =>
        induction b using Quot.ind with | _ L2 =>
        change Quot.mk FreeAbRel (dropP0 P0 (L1 ++ L2)) =
          Quot.mk FreeAbRel (dropP0 P0 L1 ++ dropP0 P0 L2)
        rw [dropP0_append] }
  let toHom : AbHom (div0Grp X) (freeAbGrp { P : X // P ≠ P0 }) :=
    { toFun := fun d => toFree.toFun d.1
      map_add := fun a b => toFree.map_add a.1 b.1 }
  let genDiv0 : { P : X // P ≠ P0 } → (div0Grp X).Carrier := fun q =>
    ⟨Quot.mk FreeAbRel [(q.1, 1), (P0, -1)], rfl⟩
  let invHom : AbHom (freeAbGrp { P : X // P ≠ P0 }) (div0Grp X) :=
    freeAbLift genDiv0
  { toHom := toHom
    invHom := invHom
    left_inv := fun d => by
      apply Subtype.ext
      -- Compare `evalList` of `(invHom (toHom d)).1` and `d.1`
      rcases d with ⟨u, hu⟩
      induction u using Quot.ind with | _ L =>
      have hdegL : listDeg L = 0 := hu
      -- Show `invHom (Quot.mk _ (dropP0 P0 L))` has underlying carrier `Quot.mk _ (L')`
      -- where `evalList L' x = evalList L x` for all `x ≠ P0` and `listDeg L' = 0`.
      have h_inv_val : ∀ (M : List ({ P : X // P ≠ P0 } × Int)),
          ∃ L' : List (X × Int),
            (invHom.toFun (Quot.mk FreeAbRel M)).1 = Quot.mk FreeAbRel L' ∧
            listDeg L' = 0 ∧
            (∀ q : { P : X // P ≠ P0 }, evalList L' q.1 = evalList M q) := by
        intro M
        induction M with
        | nil =>
            exact ⟨[], rfl, rfl, fun _ => rfl⟩
        | cons p t ih =>
            rcases ih with ⟨Lt, hLt, hdegLt, hevalLt⟩
            have hcons : Quot.mk FreeAbRel (p :: t) =
                (freeAbGrp { P : X // P ≠ P0 }).add
                  (Quot.mk FreeAbRel [p]) (Quot.mk FreeAbRel t) := rfl
            -- Compute `invHom [p]` directly
            have hp_single : invHom.toFun (Quot.mk FreeAbRel [p]) =
                ⟨Quot.mk FreeAbRel [(p.1.1, p.2), (P0, -p.2)], by
                  change p.2 + (-p.2 + 0) = 0; omega⟩ := by
              apply Subtype.ext
              change (invHom.toFun (Quot.mk FreeAbRel [p])).1 = Quot.mk FreeAbRel [(p.1.1, p.2), (P0, -p.2)]
              have hval : (invHom.toFun (Quot.mk FreeAbRel [p])).1 =
                  ((div0Grp X).add (zsmul (div0Grp X) p.2 (genDiv0 p.1)) (div0Grp X).zero).1 := rfl
              rw [hval, ab_add_zero (div0Grp X)]
              have hz_eq : ∀ n : Int,
                  (zsmul (div0Grp X) n (genDiv0 p.1)).1 =
                    Quot.mk FreeAbRel [(p.1.1, n), (P0, -n)] := by
                intro n
                have hnat : ∀ k : Nat,
                    (natSmul (div0Grp X) k (genDiv0 p.1)).1 =
                      Quot.mk FreeAbRel [(p.1.1, Int.ofNat k), (P0, -Int.ofNat k)] := by
                  intro k
                  induction k with
                  | zero =>
                      apply Quot.sound; intro x; dsimp only [evalList]
                      by_cases h1 : p.1.1 = x <;> by_cases h2 : P0 = x <;> simp [h1, h2]
                  | succ m ihm =>
                      change (freeAbGrp X).add (genDiv0 p.1).1 (natSmul (div0Grp X) m (genDiv0 p.1)).1 = _
                      rw [ihm]
                      apply Quot.sound; intro x
                      dsimp only [List.cons_append, List.nil_append, evalList]
                      by_cases h1 : p.1.1 = x <;> by_cases h2 : P0 = x
                      · exact absurd (h1.trans h2.symm) p.1.2
                      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, if_pos h1, if_neg h2]
                        simp only [Int.ofNat_eq_natCast]; omega
                      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
                        simp only [Int.ofNat_eq_natCast]; omega
                      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h1, if_neg h2]; rfl
                cases n with
                | ofNat k => exact hnat k
                | negSucc k =>
                    change (freeAbGrp X).neg (natSmul (div0Grp X) (k + 1) (genDiv0 p.1)).1 = _
                    rw [hnat (k + 1)]
                    apply Quot.sound; intro x; dsimp only [List.map, evalList]
                    by_cases h1 : p.1.1 = x <;> by_cases h2 : P0 = x
                    · exact absurd (h1.trans h2.symm) p.1.2
                    · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, Int.negSucc_eq]
                      simp only [Int.ofNat_eq_natCast]; omega
                    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, Int.negSucc_eq]
                      simp only [Int.ofNat_eq_natCast]; omega
                    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
              exact hz_eq p.2
            refine ⟨[(p.1.1, p.2), (P0, -p.2)] ++ Lt, ?_, ?_, ?_⟩
            · let qp : (freeAbGrp { P : X // P ≠ P0 }).Carrier := Quot.mk FreeAbRel [p]
              let qt : (freeAbGrp { P : X // P ≠ P0 }).Carrier := Quot.mk FreeAbRel t
              have hcons' : (Quot.mk FreeAbRel (p :: t) : (freeAbGrp { P : X // P ≠ P0 }).Carrier) =
                  (freeAbGrp { P : X // P ≠ P0 }).add qp qt := rfl
              have hadd_val : (invHom.toFun (Quot.mk FreeAbRel (p :: t))).1 =
                  (freeAbGrp X).add (invHom.toFun qp).1 (invHom.toFun qt).1 := by
                rw [hcons', invHom.map_add qp qt]; rfl
              rw [hadd_val, hp_single, hLt]; rfl
            · dsimp only [List.cons_append, List.nil_append, listDeg]
              rw [hdegLt]; omega
            · intro q
              dsimp only [List.cons_append, List.nil_append, evalList]
              rw [hevalLt q]
              have hne : P0 ≠ q.1 := fun heq => q.2 heq.symm
              rw [if_neg hne]
              by_cases hpq : p.1.1 = q.1
              · have hsub : p.1 = q := Subtype.ext hpq
                rw [if_pos hpq, if_pos hsub]; omega
              · have hsub : p.1 ≠ q := fun heq => hpq (congrArg Subtype.val heq)
                rw [if_neg hpq, if_neg hsub]; omega
      rcases h_inv_val (dropP0 P0 L) with ⟨L', hL', hdegL', hevalL'⟩
      change (invHom.toFun (Quot.mk FreeAbRel (dropP0 P0 L))).1 = Quot.mk FreeAbRel L
      rw [hL']
      apply Quot.sound
      intro x
      by_cases hx : x = P0
      · rw [hx]
        let K := dedupKeys (P0 :: (L'.map Prod.fst ++ L.map Prod.fst))
        have hndK : List.Pairwise (· ≠ ·) K := dedupKeys_pw _
        have hsubL' : ∀ p ∈ L', p.1 ∈ K := fun p hp =>
          (mem_dedupKeys _ p.1).mpr (List.mem_cons_of_mem P0 (List.mem_append_left _ (List.mem_map_of_mem hp)))
        have hsubL : ∀ p ∈ L, p.1 ∈ K := fun p hp =>
          (mem_dedupKeys _ p.1).mpr (List.mem_cons_of_mem P0 (List.mem_append_right _ (List.mem_map_of_mem hp)))
        have hP0K : P0 ∈ K := (mem_dedupKeys _ P0).mpr (List.Mem.head _)
        have hsum_eq : sumKeys K (evalList L') = sumKeys K (evalList L) := by
          rw [← listDeg_eq_sumKeys K L' hndK hsubL', ← listDeg_eq_sumKeys K L hndK hsubL, hdegL', hdegL]
        have hdiff_ne : ∀ y : X, y ≠ P0 → evalList L' y = evalList L y := fun y hy => by
          rw [hevalL' ⟨y, hy⟩, evalList_dropP0 P0 L ⟨y, hy⟩]
        -- Since `sumKeys K (evalList L') = sumKeys K (evalList L)` and `evalList L' y = evalList L y`
        -- for all `y ≠ P0` and `P0 ∈ K` appears once in `K`, `evalList L' P0 = evalList L P0`.
        have hsum_cancel : ∀ (K' : List X), List.Pairwise (· ≠ ·) K' → P0 ∈ K' →
            sumKeys K' (evalList L') = sumKeys K' (evalList L) →
            evalList L' P0 = evalList L P0 := by
          intro K' hnd' hmem' hseq
          induction K' with
          | nil => cases hmem'
          | cons a t ih =>
              dsimp only [sumKeys] at hseq
              cases hnd' with
              | cons ha_ne hnd_t =>
                  cases hmem' with
                  | head =>
                      have ht_eq : sumKeys t (evalList L') = sumKeys t (evalList L) := by
                        clear ih hnd_t hseq
                        induction t with
                        | nil => rfl
                        | cons b s ihs =>
                            dsimp only [sumKeys]
                            have hbne : b ≠ P0 := fun heq => ha_ne b (List.Mem.head s) heq.symm
                            rw [hdiff_ne b hbne, ihs (fun c hc => ha_ne c (List.mem_cons_of_mem b hc))]
                      rw [ht_eq] at hseq; omega
                  | tail _ htmem =>
                      have hane : a ≠ P0 := fun heq => ha_ne P0 htmem heq
                      rw [hdiff_ne a hane] at hseq
                      exact ih hnd_t htmem (by omega)
        exact hsum_cancel K hndK hP0K hsum_eq
      · rw [hevalL' ⟨x, hx⟩, evalList_dropP0 P0 L ⟨x, hx⟩]
    right_inv := fun u => by
      let comp : AbHom (freeAbGrp { P : X // P ≠ P0 }) (freeAbGrp { P : X // P ≠ P0 }) :=
        { toFun := fun v => toHom.toFun (invHom.toFun v)
          map_add := fun a b => by rw [invHom.map_add, toHom.map_add] }
      let idH : AbHom (freeAbGrp { P : X // P ≠ P0 }) (freeAbGrp { P : X // P ≠ P0 }) :=
        { toFun := fun v => v, map_add := fun _ _ => rfl }
      have heq := freeAb_hom_ext comp idH (fun q => by
        dsimp only [comp, idH, toHom, invHom]
        rw [freeAbLift_single]
        change Quot.mk FreeAbRel (dropP0 P0 [(q.1, 1), (P0, -1)]) = freeAbSingle q
        dsimp only [dropP0]
        rw [dif_neg q.2, dif_pos rfl]
        rfl) u
      exact heq }

/-! ## Section 5: Part 3 — Ext¹(FreeAb, G) = 0, Ext¹(Div⁰(X), G) = 0, Schreier splitting -/

private theorem schreier_exact {V G : AbGrp} (c : SymCocycle V G) :
    ShortExactSeq (schreierIn c) (schreierProj c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g1 g2 h
    exact congrArg Prod.fst h
  · intro p
    constructor
    · intro hp
      refine ⟨p.1, ?_⟩
      exact Prod.ext rfl hp.symm
    · rintro ⟨g, rfl⟩
      rfl
  · intro v
    exact ⟨(G.zero, v), rfl⟩

private theorem cocycle_zero_left {V G : AbGrp} (c : SymCocycle V G) (x : V.Carrier) :
    c.fn V.zero x = G.zero := by
  have hc := c.cocycle V.zero V.zero x
  rw [V.zero_add, V.zero_add, c.norm_zero, G.zero_add] at hc
  apply ab_cancel_left G (a := c.fn V.zero x)
  rw [ab_add_zero, hc]

private theorem cocycleRel_refl (V G : AbGrp) (c : SymCocycle V G) :
    CocycleRel V G c c := by
  refine ⟨fun _ => G.zero, fun x y => ?_⟩
  dsimp only [symCocycleAdd, symCocycleNeg]
  rw [ab_add_right_neg, G.zero_add]

private theorem cocycleRel_symm (V G : AbGrp) {c1 c2 : SymCocycle V G}
    (h : CocycleRel V G c1 c2) : CocycleRel V G c2 c1 := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun x => G.neg (f x), fun x y => ?_⟩
  dsimp only [symCocycleAdd, symCocycleNeg] at hf ⊢
  have h1 := congrArg G.neg (hf x y)
  rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, G.add_comm (G.neg (c1.fn x y)) (c2.fn x y)] at h1
  exact h1

private theorem cocycleRel_trans (V G : AbGrp) {c1 c2 c3 : SymCocycle V G}
    (h12 : CocycleRel V G c1 c2) (h23 : CocycleRel V G c2 c3) :
    CocycleRel V G c1 c3 := by
  rcases h12 with ⟨f1, hf1⟩
  rcases h23 with ⟨f2, hf2⟩
  refine ⟨fun x => G.add (f1 x) (f2 x), fun x y => ?_⟩
  dsimp only [symCocycleAdd, symCocycleNeg] at hf1 hf2 ⊢
  have hsum : G.add (G.add (G.add (c1.fn x y) (G.neg (c2.fn x y))) (f1 (V.add x y)))
                    (G.add (G.add (c2.fn x y) (G.neg (c3.fn x y))) (f2 (V.add x y))) =
      G.add (G.add (f1 x) (f1 y)) (G.add (f2 x) (f2 y)) := by
    rw [hf1 x y, hf2 x y]
  rw [ab_swap4 G (f1 x) (f1 y) (f2 x) (f2 y)] at hsum
  rw [← hsum]
  rw [ab_swap4 G (G.add (c1.fn x y) (G.neg (c2.fn x y))) (f1 (V.add x y))
                 (G.add (c2.fn x y) (G.neg (c3.fn x y))) (f2 (V.add x y))]
  apply congrArg (fun t => G.add t _)
  calc G.add (c1.fn x y) (G.neg (c3.fn x y))
      = G.add (c1.fn x y) (G.add G.zero (G.neg (c3.fn x y))) := by rw [G.zero_add]
    _ = G.add (c1.fn x y) (G.add (G.add (G.neg (c2.fn x y)) (c2.fn x y)) (G.neg (c3.fn x y))) := by
        rw [G.add_left_neg]
    _ = G.add (G.add (c1.fn x y) (G.neg (c2.fn x y))) (G.add (c2.fn x y) (G.neg (c3.fn x y))) := by
        rw [G.add_assoc (G.neg (c2.fn x y)) (c2.fn x y) (G.neg (c3.fn x y)),
            ← G.add_assoc (c1.fn x y) (G.neg (c2.fn x y)) (G.add (c2.fn x y) (G.neg (c3.fn x y)))]

private theorem ext1_quot_eq_iff {V G : AbGrp} (c1 c2 : SymCocycle V G) :
    Quot.mk (CocycleRel V G) c1 = Quot.mk (CocycleRel V G) c2 ↔ CocycleRel V G c1 c2 := by
  constructor
  · intro h
    let P : Ext1Carrier V G → Prop :=
      Quot.lift (CocycleRel V G c1) (fun a b hab =>
        propext ⟨fun h1 => cocycleRel_trans V G h1 hab,
                 fun h2 => cocycleRel_trans V G h2 (cocycleRel_symm V G hab)⟩)
    have hP : P (Quot.mk (CocycleRel V G) c1) = P (Quot.mk (CocycleRel V G) c2) := congrArg P h
    have h1 : P (Quot.mk (CocycleRel V G) c1) := cocycleRel_refl V G c1
    rw [hP] at h1
    exact h1
  · exact Quot.sound

private theorem ext1_eq_zero_iff {V G : AbGrp} (c : SymCocycle V G) :
    Quot.mk (CocycleRel V G) c = ext1Zero V G ↔ IsCoboundary V G c := by
  rw [ext1Zero, ext1_quot_eq_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun x y => ?_⟩
    have h := hf x y
    dsimp only [symCocycleAdd, symCocycleNeg] at h
    rw [ab_neg_zero, ab_add_zero] at h
    exact h
  · rintro ⟨f, hf⟩
    refine ⟨f, fun x y => ?_⟩
    dsimp only [symCocycleAdd, symCocycleNeg]
    rw [ab_neg_zero, ab_add_zero]
    exact hf x y

private theorem freeAb_schreier_splits {Y : Type} [DecidableEq Y] (G : AbGrp)
    (c : SymCocycle (freeAbGrp Y) G) :
    Splits (schreierIn c) (schreierProj c) := by
  let s : AbHom (freeAbGrp Y) (schreierExt c) :=
    freeAbLift (fun y => (G.zero, freeAbSingle y))
  refine ⟨s, ?_⟩
  let comp : AbHom (freeAbGrp Y) (freeAbGrp Y) :=
    { toFun := fun u => (schreierProj c).toFun (s.toFun u)
      map_add := fun a b => by rw [s.map_add, (schreierProj c).map_add] }
  let idH : AbHom (freeAbGrp Y) (freeAbGrp Y) :=
    { toFun := fun u => u, map_add := fun _ _ => rfl }
  exact freeAb_hom_ext comp idH (fun y => by
    have h1 : s.toFun (freeAbSingle y) = (G.zero, freeAbSingle y) :=
      freeAbLift_single (A := schreierExt c) (fun z => (G.zero, freeAbSingle z)) y
    change (s.toFun (freeAbSingle y)).2 = freeAbSingle y
    rw [h1])

private theorem splits_implies_coboundary {V G : AbGrp} (c : SymCocycle V G)
    (hsp : Splits (schreierIn c) (schreierProj c)) : IsCoboundary V G c := by
  rcases hsp with ⟨s, hs⟩
  refine ⟨fun v => G.neg (s.toFun v).1, fun x y => ?_⟩
  have hm := congrArg Prod.fst (s.map_add x y)
  dsimp only [schreierExt] at hm
  have hsx : (s.toFun x).2 = x := hs x
  have hsy : (s.toFun y).2 = y := hs y
  rw [hsx, hsy] at hm
  have h1 := congrArg (fun t => G.add (c.fn x y) (G.neg t)) hm
  rw [h1, ab_neg_add, ab_neg_add, G.add_comm (G.add (G.neg (s.toFun x).1) (G.neg (s.toFun y).1)) (G.neg (c.fn x y)),
      ← G.add_assoc, ab_add_right_neg, G.zero_add]

private theorem part3_div0_free_ext1_zero (X : Type) [DecidableEq X] (P0 : X) (G : AbGrp) :
    Nonempty (AbIso (div0Grp X) (freeAbGrp { P : X // P ≠ P0 })) ∧
    (∀ e : Ext1Carrier (div0Grp X) G, e = ext1Zero (div0Grp X) G) ∧
    (∀ c : SymCocycle (div0Grp X) G,
      ShortExactSeq (schreierIn c) (schreierProj c) ∧ Splits (schreierIn c) (schreierProj c)) ∧
    (∀ (J : AbGrp) (q : AbHom (div0Grp X) J) (e : Ext1Carrier J G),
      ext1Pullback q e = ext1Zero (div0Grp X) G) := by
  let iso := div0IsoFreeAb X P0
  have hsplits : ∀ c : SymCocycle (div0Grp X) G, Splits (schreierIn c) (schreierProj c) := by
    intro c
    let c' : SymCocycle (freeAbGrp { P : X // P ≠ P0 }) G := ext1PullbackFun iso.invHom c
    rcases freeAb_schreier_splits G c' with ⟨s', hs'⟩
    let s : AbHom (div0Grp X) (schreierExt c) :=
      { toFun := fun d => ((s'.toFun (iso.toHom.toFun d)).1, d)
        map_add := fun a b => by
          apply Prod.ext
          · dsimp only [schreierExt]
            have hm := congrArg Prod.fst (s'.map_add (iso.toHom.toFun a) (iso.toHom.toFun b))
            dsimp only [schreierExt, c', ext1PullbackFun] at hm
            have hsa : (s'.toFun (iso.toHom.toFun a)).2 = iso.toHom.toFun a := hs' (iso.toHom.toFun a)
            have hsb : (s'.toFun (iso.toHom.toFun b)).2 = iso.toHom.toFun b := hs' (iso.toHom.toFun b)
            rw [hsa, hsb, iso.left_inv a, iso.left_inv b] at hm
            rw [iso.toHom.map_add]
            exact hm
          · rfl }
    exact ⟨s, fun _ => rfl⟩
  have hzero : ∀ e : Ext1Carrier (div0Grp X) G, e = ext1Zero (div0Grp X) G := by
    intro e
    induction e using Quot.ind with | _ c =>
    exact (ext1_eq_zero_iff c).mpr (splits_implies_coboundary c (hsplits c))
  refine ⟨⟨iso⟩, hzero, fun c => ⟨schreier_exact c, hsplits c⟩, fun J q e => hzero (ext1Pullback q e)⟩

/-! ## Section 6: Part 4 — Connecting homomorphism and concrete non-isomorphism -/

private theorem part4_connecting (X : Type) [DecidableEq X] (P0 : X) (Prin J G : AbGrp)
    (ι : AbHom Prin (div0Grp X)) (q : AbHom (div0Grp X) J)
    (hex : ShortExactSeq ι q) (sec : J.Carrier → (div0Grp X).Carrier)
    (hsec : ∀ j : J.Carrier, q.toFun (sec j) = j) :
    ∃ δ : (homAbGrp Prin G).Carrier → Ext1Carrier J G,
      (∀ e : Ext1Carrier J G, ∃ φ : AbHom Prin G, δ φ = e) ∧
      (∀ φ : AbHom Prin G,
        δ φ = ext1Zero J G ↔
        ∃ ψ : AbHom (div0Grp X) G, ∀ a : Prin.Carrier, ψ.toFun (ι.toFun a) = φ.toFun a) := by
  let D := div0Grp X
  let sec0 : J.Carrier → D.Carrier := fun j => D.add (sec j) (D.neg (sec J.zero))
  have hsec0 : ∀ j : J.Carrier, q.toFun (sec0 j) = j := by
    intro j
    dsimp only [sec0]
    rw [q.map_add, hom_map_neg, hsec j, hsec J.zero, ab_neg_zero, ab_add_zero]
  have hsec0_zero : sec0 J.zero = D.zero := ab_add_right_neg D (sec J.zero)
  have hker_factor : ∀ x y : J.Carrier,
      ∃ a : Prin.Carrier, ι.toFun a = D.add (D.add (sec0 x) (sec0 y)) (D.neg (sec0 (J.add x y))) := by
    intro x y
    apply (hex.2.1 _).mp
    rw [q.map_add, q.map_add, hom_map_neg, hsec0 x, hsec0 y, hsec0 (J.add x y), ab_add_right_neg]
  let factor : J.Carrier → J.Carrier → Prin.Carrier := fun x y =>
    Classical.choose (hker_factor x y)
  have hfactor : ∀ x y : J.Carrier,
      ι.toFun (factor x y) = D.add (D.add (sec0 x) (sec0 y)) (D.neg (sec0 (J.add x y))) :=
    fun x y => Classical.choose_spec (hker_factor x y)
  have hfactor_symm : ∀ x y : J.Carrier, factor x y = factor y x := by
    intro x y
    apply hex.1
    rw [hfactor x y, hfactor y x, D.add_comm (sec0 x) (sec0 y), J.add_comm x y]
  have hfactor_zero : factor J.zero J.zero = Prin.zero := by
    apply hex.1
    rw [hfactor J.zero J.zero, J.zero_add, hsec0_zero, D.zero_add, ab_neg_zero, D.zero_add, hom_map_zero]
  have hfactor_cocycle : ∀ x y z : J.Carrier,
      Prin.add (factor y z) (factor x (J.add y z)) =
      Prin.add (factor x y) (factor (J.add x y) z) := by
    intro x y z
    apply hex.1
    rw [ι.map_add, ι.map_add, hfactor y z, hfactor x (J.add y z), hfactor x y, hfactor (J.add x y) z]
    have hL : D.add (D.add (D.add (sec0 y) (sec0 z)) (D.neg (sec0 (J.add y z))))
                    (D.add (D.add (sec0 x) (sec0 (J.add y z))) (D.neg (sec0 (J.add x (J.add y z))))) =
        D.add (D.add (sec0 x) (D.add (sec0 y) (sec0 z))) (D.neg (sec0 (J.add x (J.add y z)))) := by
      let A1 := D.add (sec0 y) (sec0 z)
      let B1 := sec0 (J.add y z)
      let C1 := sec0 x
      let E1 := D.neg (sec0 (J.add x (J.add y z)))
      calc D.add (D.add A1 (D.neg B1)) (D.add (D.add C1 B1) E1)
          = D.add (D.add A1 (D.add C1 B1)) (D.add (D.neg B1) E1) := ab_swap4 D A1 (D.neg B1) (D.add C1 B1) E1
        _ = D.add (D.add (D.add C1 A1) B1) (D.add (D.neg B1) E1) := by
            rw [D.add_comm A1 (D.add C1 B1), D.add_assoc C1 B1 A1, D.add_comm B1 A1,
                ← D.add_assoc C1 A1 B1]
        _ = D.add (D.add C1 A1) (D.add B1 (D.add (D.neg B1) E1)) := D.add_assoc _ _ _
        _ = D.add (D.add C1 A1) (D.add (D.add B1 (D.neg B1)) E1) := by rw [← D.add_assoc B1 (D.neg B1) E1]
        _ = D.add (D.add C1 A1) E1 := by rw [ab_add_right_neg, D.zero_add]
    have hR : D.add (D.add (D.add (sec0 x) (sec0 y)) (D.neg (sec0 (J.add x y))))
                    (D.add (D.add (sec0 (J.add x y)) (sec0 z)) (D.neg (sec0 (J.add (J.add x y) z)))) =
        D.add (D.add (D.add (sec0 x) (sec0 y)) (sec0 z)) (D.neg (sec0 (J.add (J.add x y) z))) := by
      rw [ab_swap4 D (D.add (sec0 x) (sec0 y)) (D.neg (sec0 (J.add x y)))
                     (D.add (sec0 (J.add x y)) (sec0 z)) (D.neg (sec0 (J.add (J.add x y) z))),
          D.add_assoc (D.add (sec0 x) (sec0 y)) (D.add (sec0 (J.add x y)) (sec0 z)),
          D.add_assoc (sec0 (J.add x y)) (sec0 z),
          D.add_comm (sec0 z) (D.add (D.neg (sec0 (J.add x y))) (D.neg (sec0 (J.add (J.add x y) z)))),
          ← D.add_assoc (sec0 (J.add x y)) (D.add (D.neg (sec0 (J.add x y))) (D.neg (sec0 (J.add (J.add x y) z)))) (sec0 z),
          ← D.add_assoc (sec0 (J.add x y)) (D.neg (sec0 (J.add x y))) (D.neg (sec0 (J.add (J.add x y) z))),
          ab_add_right_neg, D.zero_add,
          D.add_comm (D.neg (sec0 (J.add (J.add x y) z))) (sec0 z),
          ← D.add_assoc (D.add (sec0 x) (sec0 y)) (sec0 z)]
    rw [hL, hR, D.add_assoc (sec0 x) (sec0 y) (sec0 z), J.add_assoc x y z]
  let mkCocycle : AbHom Prin G → SymCocycle J G := fun φ =>
    { fn := fun x y => φ.toFun (factor x y)
      cocycle := fun x y z => by rw [← φ.map_add, ← φ.map_add, hfactor_cocycle x y z]
      symm := fun x y => congrArg φ.toFun (hfactor_symm x y)
      norm_zero := by rw [hfactor_zero, hom_map_zero] }
  let δ : (homAbGrp Prin G).Carrier → Ext1Carrier J G := fun φ =>
    Quot.mk (CocycleRel J G) (mkCocycle φ)
  refine ⟨δ, ?_, ?_⟩
  · -- Surjectivity of δ (using Ext¹(Div⁰(X), G) = 0 from Part 3)
    intro e
    induction e using Quot.ind with | _ c =>
    have hpb : ext1Pullback q (Quot.mk (CocycleRel J G) c) = ext1Zero D G :=
      (part3_div0_free_ext1_zero X P0 G).2.2.2 J q (Quot.mk (CocycleRel J G) c)
    have hcob : IsCoboundary D G (ext1PullbackFun q c) :=
      (ext1_eq_zero_iff (ext1PullbackFun q c)).mp hpb
    rcases hcob with ⟨g, hg⟩
    let φ : AbHom Prin G :=
      { toFun := fun a => G.neg (g (ι.toFun a))
        map_add := fun a b => by
          have h := hg (ι.toFun a) (ι.toFun b)
          dsimp only [ext1PullbackFun] at h
          have hqa : q.toFun (ι.toFun a) = J.zero := (hex.2.1 (ι.toFun a)).mpr ⟨a, rfl⟩
          have hqb : q.toFun (ι.toFun b) = J.zero := (hex.2.1 (ι.toFun b)).mpr ⟨b, rfl⟩
          rw [hqa, hqb, c.norm_zero, G.zero_add, ← ι.map_add] at h
          rw [h, ab_neg_add] }
    refine ⟨φ, ?_⟩
    apply Quot.sound
    refine ⟨fun j => G.neg (g (sec0 j)), fun x y => ?_⟩
    dsimp only [symCocycleAdd, symCocycleNeg, mkCocycle, φ]
    have h1 := hg (sec0 x) (sec0 y)
    dsimp only [ext1PullbackFun] at h1
    rw [hsec0 x, hsec0 y] at h1
    have h2' : g (D.add (sec0 x) (sec0 y)) = G.add (g (ι.toFun (factor x y))) (g (sec0 (J.add x y))) := by
      have h2 := hg (ι.toFun (factor x y)) (sec0 (J.add x y))
      dsimp only [ext1PullbackFun] at h2
      have hqf : q.toFun (ι.toFun (factor x y)) = J.zero := (hex.2.1 _).mpr ⟨factor x y, rfl⟩
      have hsum : D.add (ι.toFun (factor x y)) (sec0 (J.add x y)) = D.add (sec0 x) (sec0 y) := by
        rw [hfactor x y,
            D.add_assoc (D.add (sec0 x) (sec0 y)) (D.neg (sec0 (J.add x y))) (sec0 (J.add x y)),
            D.add_left_neg, ab_add_zero]
      rw [hqf, cocycle_zero_left c, G.zero_add, hsum] at h2
      exact h2
    rw [h2'] at h1
    have h3 : G.add (G.neg (c.fn x y)) (G.add (G.neg (g (ι.toFun (factor x y)))) (G.neg (g (sec0 (J.add x y))))) =
        G.add (G.neg (g (sec0 x))) (G.neg (g (sec0 y))) := by
      have hneg := congrArg G.neg h1
      rw [ab_neg_add G (c.fn x y), ab_neg_add G (g (ι.toFun (factor x y))), ab_neg_add G (g (sec0 x))] at hneg
      exact hneg
    rw [G.add_comm (G.neg (g (ι.toFun (factor x y)))) (G.neg (c.fn x y)),
        G.add_assoc (G.neg (c.fn x y)) (G.neg (g (ι.toFun (factor x y)))) (G.neg (g (sec0 (J.add x y)))),
        h3]
  · -- Kernel of δ = image of restriction Hom(Div⁰(X), G) → Hom(Prin, G)
    intro φ
    constructor
    · intro hδ
      have hcob : IsCoboundary J G (mkCocycle φ) := (ext1_eq_zero_iff (mkCocycle φ)).mp hδ
      rcases hcob with ⟨f, hf⟩
      have hf0 : f J.zero = G.zero := by
        have h := hf J.zero J.zero
        dsimp only [mkCocycle] at h
        rw [hfactor_zero, hom_map_zero, J.zero_add, G.zero_add] at h
        apply ab_cancel_left G (a := f J.zero)
        rw [ab_add_zero, ← h]
      have hker_d : ∀ d : D.Carrier, ∃ a : Prin.Carrier, ι.toFun a = D.add d (D.neg (sec0 (q.toFun d))) := by
        intro d
        apply (hex.2.1 _).mp
        rw [q.map_add, hom_map_neg, hsec0 (q.toFun d), ab_add_right_neg]
      let projP : D.Carrier → Prin.Carrier := fun d => Classical.choose (hker_d d)
      have hprojP : ∀ d : D.Carrier, ι.toFun (projP d) = D.add d (D.neg (sec0 (q.toFun d))) :=
        fun d => Classical.choose_spec (hker_d d)
      let ψ : AbHom D G :=
        { toFun := fun d => G.add (φ.toFun (projP d)) (f (q.toFun d))
          map_add := fun d1 d2 => by
            have haddP : projP (D.add d1 d2) =
                Prin.add (Prin.add (projP d1) (projP d2)) (factor (q.toFun d1) (q.toFun d2)) := by
              apply hex.1
              rw [ι.map_add, ι.map_add, hprojP (D.add d1 d2), hprojP d1, hprojP d2,
                  hfactor (q.toFun d1) (q.toFun d2), q.map_add]
              let s1 := sec0 (q.toFun d1)
              let s2 := sec0 (q.toFun d2)
              let s12 := sec0 (J.add (q.toFun d1) (q.toFun d2))
              calc D.add (D.add d1 d2) (D.neg s12)
                  = D.add (D.add d1 d2) (D.add D.zero (D.neg s12)) := by rw [D.zero_add]
                _ = D.add (D.add d1 d2) (D.add (D.add (D.add (D.neg s1) (D.neg s2)) (D.add s1 s2)) (D.neg s12)) := by
                    have hz : D.zero = D.add (D.add (D.neg s1) (D.neg s2)) (D.add s1 s2) := by
                      rw [ab_swap4 D (D.neg s1) (D.neg s2) s1 s2, D.add_left_neg, D.add_left_neg, D.zero_add]
                    rw [← hz]
                _ = D.add (D.add d1 d2) (D.add (D.add (D.neg s1) (D.neg s2)) (D.add (D.add s1 s2) (D.neg s12))) := by
                    rw [D.add_assoc (D.add (D.neg s1) (D.neg s2)) (D.add s1 s2) (D.neg s12)]
                _ = D.add (D.add (D.add d1 d2) (D.add (D.neg s1) (D.neg s2))) (D.add (D.add s1 s2) (D.neg s12)) :=
                    (D.add_assoc _ _ _).symm
                _ = D.add (D.add (D.add d1 (D.neg s1)) (D.add d2 (D.neg s2))) (D.add (D.add s1 s2) (D.neg s12)) := by
                    rw [ab_swap4 D d1 d2 (D.neg s1) (D.neg s2)]
            rw [haddP, φ.map_add, φ.map_add, q.map_add,
                G.add_assoc (G.add (φ.toFun (projP d1)) (φ.toFun (projP d2))),
                hf (q.toFun d1) (q.toFun d2),
                ab_swap4 G (φ.toFun (projP d1)) (φ.toFun (projP d2)) (f (q.toFun d1)) (f (q.toFun d2))] }
      refine ⟨ψ, fun a => ?_⟩
      dsimp only [ψ]
      have hqa : q.toFun (ι.toFun a) = J.zero := (hex.2.1 _).mpr ⟨a, rfl⟩
      have hpa : projP (ι.toFun a) = a := by
        apply hex.1
        rw [hprojP (ι.toFun a), hqa, hsec0_zero, ab_neg_zero, ab_add_zero]
      rw [hqa, hpa, hf0, ab_add_zero]
    · rintro ⟨ψ, hψ⟩
      apply (ext1_eq_zero_iff (mkCocycle φ)).mpr
      refine ⟨fun j => ψ.toFun (sec0 j), fun x y => ?_⟩
      dsimp only [mkCocycle]
      rw [← hψ (factor x y), hfactor x y, ψ.map_add, ψ.map_add, hom_map_neg,
          G.add_assoc, G.add_left_neg, ab_add_zero]

private theorem part4_concrete_non_iso :
    ∃ (q : AbHom (div0Grp Bool) z2AbGrp) (e : Ext1Carrier z2AbGrp z2AbGrp),
      IsSurjective q ∧
      e ≠ ext1Zero z2AbGrp z2AbGrp ∧
      ext1Pullback q e = ext1Zero (div0Grp Bool) z2AbGrp ∧
      ¬ (∃ f : Ext1Carrier (div0Grp Bool) z2AbGrp → Ext1Carrier z2AbGrp z2AbGrp,
          ∀ y : Ext1Carrier z2AbGrp z2AbGrp, ∃ x, f x = y) := by
  let parity : Int → Bool := fun k => decide (k % 2 ≠ 0)
  have hparity_add : ∀ a b : Int, parity (a + b) = xor (parity a) (parity b) := by
    intro a b
    dsimp only [parity]
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]
  let qFree : AbHom (freeAbGrp Bool) z2AbGrp :=
    { toFun := Quot.lift (fun L => parity (evalList L true)) (fun L1 L2 h => by rw [h true])
      map_add := fun a b => by
        induction a using Quot.ind with | _ L1 =>
        induction b using Quot.ind with | _ L2 =>
        have happ : evalList (L1 ++ L2) true = evalList L1 true + evalList L2 true := by
          induction L1 with
          | nil => dsimp only [List.nil_append, evalList]; omega
          | cons p t ih => dsimp only [List.cons_append, evalList]; rw [ih]; omega
        change parity (evalList (L1 ++ L2) true) = xor (parity (evalList L1 true)) (parity (evalList L2 true))
        rw [happ, hparity_add] }
  let q : AbHom (div0Grp Bool) z2AbGrp :=
    { toFun := fun d => qFree.toFun d.1
      map_add := fun a b => qFree.map_add a.1 b.1 }
  have hq_surj : IsSurjective q := by
    intro b
    cases b with
    | false => exact ⟨(div0Grp Bool).zero, rfl⟩
    | true =>
        exact ⟨⟨Quot.mk FreeAbRel [(true, 1), (false, -1)], rfl⟩, rfl⟩
  let cZ4 : SymCocycle z2AbGrp z2AbGrp :=
    { fn := fun a b => a && b
      cocycle := fun a b d => by cases a <;> cases b <;> cases d <;> rfl
      symm := fun a b => by cases a <;> cases b <;> rfl
      norm_zero := rfl }
  let e : Ext1Carrier z2AbGrp z2AbGrp := Quot.mk (CocycleRel z2AbGrp z2AbGrp) cZ4
  have he_ne : e ≠ ext1Zero z2AbGrp z2AbGrp := by
    intro heq
    rcases (ext1_eq_zero_iff cZ4).mp heq with ⟨f, hf⟩
    have h1 : xor true (f false) = xor (f true) (f true) := hf true true
    have h0 : xor false (f false) = xor (f false) (f false) := hf false false
    cases hff : f false <;> cases hft : f true
    · rw [hff] at h1; rw [hft] at h1; exact Bool.noConfusion h1
    · rw [hff] at h1; rw [hft] at h1; exact Bool.noConfusion h1
    · rw [hff] at h0; exact Bool.noConfusion h0
    · rw [hff] at h0; exact Bool.noConfusion h0
  have hpb : ext1Pullback q e = ext1Zero (div0Grp Bool) z2AbGrp :=
    (part3_div0_free_ext1_zero Bool false z2AbGrp).2.2.2 z2AbGrp q e
  have hno_surj : ¬ (∃ f : Ext1Carrier (div0Grp Bool) z2AbGrp → Ext1Carrier z2AbGrp z2AbGrp,
      ∀ y : Ext1Carrier z2AbGrp z2AbGrp, ∃ x, f x = y) := by
    rintro ⟨f, hf⟩
    rcases hf e with ⟨x1, hx1⟩
    rcases hf (ext1Zero z2AbGrp z2AbGrp) with ⟨x2, hx2⟩
    have h1 : x1 = ext1Zero (div0Grp Bool) z2AbGrp :=
      (part3_div0_free_ext1_zero Bool false z2AbGrp).2.1 x1
    have h2 : x2 = ext1Zero (div0Grp Bool) z2AbGrp :=
      (part3_div0_free_ext1_zero Bool false z2AbGrp).2.1 x2
    rw [h1] at hx1
    rw [h2] at hx2
    exact he_ne (hx1.symm.trans hx2)
  exact ⟨q, e, hq_surj, he_ne, hpb, hno_surj⟩

/-! ## Section 7: Final assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_417721.main :=
  ⟨part1_barsotti_weil,
   part2_degree_restriction,
   part3_div0_free_ext1_zero,
   ⟨part4_connecting, part4_concrete_non_iso⟩⟩
