import OMAStatements.S_mo_120251

namespace OMA.P_mo_120251

open OMA.S_mo_120251

/-!
# Proof of Cech Cohomology in a Grothendieck Topos (MO 120251)

We prove all four parts of `OMA.S_mo_120251.main`:
1. Simplicial Cech nerve identities and local exactness of the free abelian Cech
   resolution `... -> Z[N_1(f)] -> Z[N_0(f)] -> Z[G] -> 0` for any locally surjective
   morphism `f : F -> G` on any Grothendieck site `(C, J)`.
2. First-quadrant acyclic-row bicomplex quasi-isomorphism theorem (`A^bullet -> Tot(K)`).
3. Topos Cech cohomology theorem: exactness of every row `0 -> Hom(G, I^q) -> Hom(N_0(f), I^q) -> ...`
   and quasi-isomorphism `Hom(G, I^bullet) -> Tot(Hom(N_bullet(f), I^bullet))`.
4. Concrete non-globally-split realization via the Mobius double-cover sheaf on `twoPtCat`.
-/

-- ============================================================================
-- 1. Abelian Group, Finite Sum, and Grothendieck Topology Helpers
-- ============================================================================

private theorem ab_add_zero {A : Type} (G : AbGroup A) (a : A) :
    G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_zero {A : Type} (G : AbGroup A) :
    G.neg G.zero = G.zero := by
  have h := G.add_neg_cancel G.zero
  rw [G.zero_add] at h
  exact h

private theorem ab_neg_add {A : Type} (G : AbGroup A) (a b : A) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
        G.add_neg_cancel, ab_add_zero, G.add_neg_cancel]
  have h2 := congrArg (fun z => G.add (G.neg (G.add a b)) z) h1
  rw [ab_add_zero, ← G.add_assoc, G.add_comm (G.neg _), G.add_neg_cancel, G.zero_add] at h2
  exact h2.symm

private theorem ab_neg_neg {A : Type} (G : AbGroup A) (a : A) :
    G.neg (G.neg a) = a := by
  have h := congrArg (fun z => G.add z (G.neg (G.neg a))) (G.add_neg_cancel a)
  rw [G.zero_add, G.add_assoc, G.add_neg_cancel, ab_add_zero] at h
  exact h.symm

private theorem ab_add_neg_left {A : Type} (G : AbGroup A) (a : A) :
    G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg_cancel]

private theorem ab_eq_of_sub_eq_zero {A : Type} (G : AbGroup A) {a b : A}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h2 := congrArg (fun z => G.add z b) h
  rw [G.zero_add, G.add_assoc, ab_add_neg_left, ab_add_zero] at h2
  exact h2

private theorem abHom_zero {A B : Type} (G : AbGroup A) (H : AbGroup B)
    (φ : A → B) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) :
    φ G.zero = H.zero := by
  have h1 := hadd G.zero G.zero
  rw [G.zero_add] at h1
  have h2 := congrArg (fun z => H.add z (H.neg (φ G.zero))) h1
  rw [H.add_neg_cancel, H.add_assoc, H.add_neg_cancel, ab_add_zero] at h2
  exact h2.symm

private theorem abHom_neg {A B : Type} (G : AbGroup A) (H : AbGroup B)
    (φ : A → B) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) (a : A) :
    φ (G.neg a) = H.neg (φ a) := by
  have h0 := abHom_zero G H φ hadd
  have hsum := hadd a (G.neg a)
  rw [G.add_neg_cancel, h0] at hsum
  have h2 := congrArg (fun z => H.add (H.neg (φ a)) z) hsum
  rw [ab_add_zero, ← H.add_assoc, ab_add_neg_left, H.zero_add] at h2
  exact h2.symm

private theorem abHom_nsmul {A B : Type} (G : AbGroup A) (H : AbGroup B)
    (φ : A → B) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) (n : Nat) (a : A) :
    φ (abNsmul G n a) = abNsmul H n (φ a) := by
  induction n with
  | zero => exact abHom_zero G H φ hadd
  | succ n ih =>
    dsimp only [abNsmul]
    rw [hadd, ih]

private theorem abHom_zsmul {A B : Type} (G : AbGroup A) (H : AbGroup B)
    (φ : A → B) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) (c : Int) (a : A) :
    φ (abZsmul G c a) = abZsmul H c (φ a) := by
  cases c with
  | ofNat n => exact abHom_nsmul G H φ hadd n a
  | negSucc n =>
    dsimp only [abZsmul]
    rw [abHom_neg G H φ hadd, abHom_nsmul G H φ hadd]

private theorem abHom_sign {A B : Type} (G : AbGroup A) (H : AbGroup B)
    (φ : A → B) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) (k : Nat) (a : A) :
    φ (abSign G k a) = abSign H k (φ a) := by
  unfold abSign
  split
  · rfl
  · exact abHom_neg G H φ hadd a

private theorem abHom_finSum {A B : Type} (G : AbGroup A) (H : AbGroup B)
    (φ : A → B) (hadd : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y))
    {n : Nat} (g : Fin n → A) :
    φ (abFinSum G g) = abFinSum H (fun i => φ (g i)) := by
  unfold abFinSum
  have haux : ∀ k (hk : k ≤ n),
      φ (abFinSumAux G k n hk g) = abFinSumAux H k n hk (fun i => φ (g i)) := by
    intro k hk
    induction k with
    | zero => exact abHom_zero G H φ hadd
    | succ k ih =>
      dsimp only [abFinSumAux]
      rw [hadd, ih]
  exact haux n (Nat.le_refl n)

private theorem abSign_zero {A : Type} (G : AbGroup A) (k : Nat) :
    abSign G k G.zero = G.zero := by
  unfold abSign
  split
  · rfl
  · exact ab_neg_zero G

private theorem abSign_add {A : Type} (G : AbGroup A) (k : Nat) (a b : A) :
    abSign G k (G.add a b) = G.add (abSign G k a) (abSign G k b) := by
  unfold abSign
  split
  · rfl
  · exact ab_neg_add G a b

private theorem abSign_comp {A : Type} (G : AbGroup A) (a b : Nat) (x : A) :
    abSign G a (abSign G b x) = abSign G (a + b) x := by
  unfold abSign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · rw [if_pos ha, if_pos hb, if_pos (by omega)]
  · rw [if_pos ha, if_neg hb, if_neg (by omega)]
  · rw [if_neg ha, if_pos hb, if_neg (by omega)]
  · rw [if_neg ha, if_neg hb, if_pos (by omega), ab_neg_neg]

private theorem abSign_finSum {A : Type} (G : AbGroup A) {n : Nat} (k : Nat) (g : Fin n → A) :
    abSign G k (abFinSum G g) = abFinSum G (fun i => abSign G k (g i)) :=
  abHom_finSum G G (abSign G k) (abSign_add G k) g

private theorem abFinSum_add {A : Type} (G : AbGroup A) {n : Nat} (u v : Fin n → A) :
    abFinSum G (fun i => G.add (u i) (v i)) = G.add (abFinSum G u) (abFinSum G v) := by
  unfold abFinSum
  have haux : ∀ k (hk : k ≤ n),
      abFinSumAux G k n hk (fun i => G.add (u i) (v i)) =
      G.add (abFinSumAux G k n hk u) (abFinSumAux G k n hk v) := by
    intro k hk
    induction k with
    | zero => exact (G.zero_add G.zero).symm
    | succ k ih =>
      dsimp only [abFinSumAux]
      rw [ih, G.add_assoc, ← G.add_assoc (abFinSumAux G k n _ v),
          G.add_comm (abFinSumAux G k n _ v), G.add_assoc (u ⟨k, hk⟩), ← G.add_assoc]
  exact haux n (Nat.le_refl n)

private theorem abFinSum_zero {A : Type} (G : AbGroup A) {n : Nat} (u : Fin n → A)
    (hu : ∀ i, u i = G.zero) : abFinSum G u = G.zero := by
  unfold abFinSum
  have haux : ∀ k (hk : k ≤ n), abFinSumAux G k n hk u = G.zero := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [abFinSumAux]; rw [ih, hu, G.zero_add]
  exact haux n (Nat.le_refl n)

private theorem abFinSum_succ {A : Type} (G : AbGroup A) {m : Nat} (u : Fin (m + 1) → A) :
    abFinSum G u = G.add (abFinSum G (fun i : Fin m => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (u ⟨m, Nat.lt_succ_self m⟩) := by
  have haux : ∀ k (hk : k ≤ m),
      abFinSumAux G k (m + 1) (Nat.le_succ_of_le hk) u =
      abFinSumAux G k m hk (fun i : Fin m => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [abFinSumAux]; rw [ih (Nat.le_of_succ_le hk)]
  unfold abFinSum
  dsimp only [abFinSumAux]
  rw [haux m (Nat.le_refl m)]

private theorem abFinSum_cons {A : Type} (G : AbGroup A) {m : Nat} (u : Fin (m + 1) → A) :
    abFinSum G u = G.add (u ⟨0, Nat.zero_lt_succ m⟩)
      (abFinSum G (fun i : Fin m => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction m with
  | zero =>
    unfold abFinSum abFinSumAux
    dsimp only [abFinSumAux]
    rw [G.zero_add, ab_add_zero]
  | succ m ih =>
    rw [abFinSum_succ G u]
    rw [ih (fun i : Fin (m + 1) => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [G.add_assoc]
    congr 1
    exact (abFinSum_succ G (fun i : Fin (m + 1) => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).symm

private theorem abFinSum_double_cancel {A : Type} (G : AbGroup A) (r : Nat)
    (g : Fin (r + 1) → Fin r → A)
    (hpair : ∀ (i : Fin (r + 1)) (j : Fin r) (hij : i.val ≤ j.val),
      G.add (g i j) (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩) = G.zero) :
    abFinSum G (fun i : Fin (r + 1) => abFinSum G (fun j : Fin r => g i j)) = G.zero := by
  induction r with
  | zero =>
    unfold abFinSum abFinSumAux
    dsimp only [abFinSumAux]
    exact G.zero_add G.zero
  | succ r ih =>
    rw [abFinSum_succ G]
    have hsplit : abFinSum G (fun i : Fin (r + 1) => abFinSum G (fun j : Fin (r + 1) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) =
        G.add
          (abFinSum G (fun i : Fin (r + 1) => abFinSum G (fun j : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)))
          (abFinSum G (fun i : Fin (r + 1) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩)) := by
      rw [← abFinSum_add G]
      congr 1
      funext i
      exact abFinSum_succ G (fun j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)
    rw [hsplit]
    have hih := ih
      (fun i j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun i j hij => hpair ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij)
    rw [hih, G.zero_add, ← abFinSum_add G]
    apply abFinSum_zero G
    intro i
    exact hpair ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Nat.le_of_lt_succ i.isLt)

private theorem presheafHom_ext {C : SmallCat} {F G : Presheaf C} {φ ψ : PresheafHom F G}
    (h : ∀ U x, φ.app U x = ψ.app U x) : φ = ψ := by
  cases φ; cases ψ
  have hfn : _ = _ := funext (fun U => funext (fun x => h U x))
  cases hfn; rfl

/-- Intersection of two sieves on `U`. -/
private def sieveInter {C : SmallCat} {U : C.Obj} (S T : Sieve C U) : Sieve C U where
  mem := fun h => S.mem h ∧ T.mem h
  down_closed := fun h g ⟨hs, ht⟩ => ⟨S.down_closed h g hs, T.down_closed h g ht⟩

private theorem cov_inter {C : SmallCat} (J : GrothTop C) {U : C.Obj} {S T : Sieve C U}
    (hS : J.Cov U S) (hT : J.Cov U T) : J.Cov U (sieveInter S T) := by
  apply J.trans S (sieveInter S T) hS
  intro V h hhS
  apply J.trans (sievePullback T h) (sievePullback (sieveInter S T) h) (J.stab T h hT)
  intro W g hgT
  have hmax : ∀ {Z} (k : C.Hom Z W), (sievePullback (sievePullback (sieveInter S T) h) g).mem k := by
    intro Z k
    change S.mem (C.comp (C.comp k g) h) ∧ T.mem (C.comp (C.comp k g) h)
    refine ⟨S.down_closed h (C.comp k g) hhS, ?_⟩
    rw [C.comp_assoc]
    exact T.down_closed (C.comp g h) k hgT
  apply J.trans (maxSieve C W) _ (J.max_cov W)
  intro Z k _
  have heq : sievePullback (sievePullback (sievePullback (sieveInter S T) h) g) k = maxSieve C Z := by
    cases h1 : sievePullback (sievePullback (sievePullback (sieveInter S T) h) g) k
    have hmem : ∀ {Y} (m : C.Hom Y Z), (sievePullback (sievePullback (sievePullback (sieveInter S T) h) g) k).mem m := by
      intro Y m
      exact hmax (C.comp m k)
    have hfun : @Sieve.mem C Z (sievePullback (sievePullback (sievePullback (sieveInter S T) h) g) k) =
        @Sieve.mem C Z (maxSieve C Z) := by
      funext Y m
      exact propext ⟨fun _ => trivial, fun _ => hmem m⟩
    rw [h1] at hfun
    dsimp only [maxSieve] at hfun ⊢
    cases hfun
    rfl
  rw [heq]
  exact J.max_cov Z

/-- Finite intersection of a list of sieves on `U`. -/
private def sieveInterList {C : SmallCat} {U : C.Obj} : List (Sieve C U) → Sieve C U
  | [] => maxSieve C U
  | S :: tl => sieveInter S (sieveInterList tl)

private theorem cov_inter_list {C : SmallCat} (J : GrothTop C) {U : C.Obj}
    (ls : List (Sieve C U)) (hls : ∀ S, S ∈ ls → J.Cov U S) :
    J.Cov U (sieveInterList ls) := by
  induction ls with
  | nil => exact J.max_cov U
  | cons S tl ih =>
    exact cov_inter J (hls S (List.Mem.head tl)) (ih (fun T hT => hls T (List.Mem.tail S hT)))

private theorem mem_sieveInterList {C : SmallCat} {U : C.Obj}
    (ls : List (Sieve C U)) {V : C.Obj} {h : C.Hom V U}
    (hm : (sieveInterList ls).mem h) : ∀ S, S ∈ ls → S.mem h := by
  induction ls with
  | nil => intro S hS; cases hS
  | cons T tl ih =>
    intro S hS
    cases hS with
    | head => exact hm.1
    | tail _ htl => exact ih hm.2 S htl

-- ============================================================================
-- 2. Free Abelian Groups & Part 1: Simplicial Identities and Local Exactness
-- ============================================================================

private theorem freeAbEvalRaw_append {X Y : Type} (G : AbGroup Y) (φ : X → Y)
    (l1 l2 : List (Int × X)) :
    freeAbEvalRaw G φ (l1 ++ l2) = G.add (freeAbEvalRaw G φ l1) (freeAbEvalRaw G φ l2) := by
  induction l1 with
  | nil =>
    dsimp only [List.nil_append, freeAbEvalRaw]
    exact (G.zero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    dsimp only [List.cons_append, freeAbEvalRaw]
    rw [ih, G.add_assoc]

private theorem freeAbLift_add {X Y : Type} (G : AbGroup Y) (φ : X → Y) (a b : FreeAb X) :
    freeAbLift G φ ((freeAbGroup X).add a b) = G.add (freeAbLift G φ a) (freeAbLift G φ b) := by
  induction a using Quot.ind with | _ l1 =>
  induction b using Quot.ind with | _ l2 =>
  exact freeAbEvalRaw_append G φ l1 l2

private theorem freeAbLift_single {X Y : Type} (G : AbGroup Y) (φ : X → Y) (x : X) :
    freeAbLift G φ (Quot.mk freeAbRel [(1, x)]) = φ x := by
  change G.add (G.add G.zero (φ x)) G.zero = φ x
  rw [G.zero_add, ab_add_zero]

private theorem freeAbLift_comp {X Y Z : Type} (G : AbGroup Y) (H : AbGroup Z)
    (φ : X → Y) (ψ : Y → Z) (hψ : ∀ u v, ψ (G.add u v) = H.add (ψ u) (ψ v)) (z : FreeAb X) :
    ψ (freeAbLift G φ z) = freeAbLift H (fun x => ψ (φ x)) z := by
  induction z using Quot.ind with | _ l =>
  induction l with
  | nil => exact abHom_zero G H ψ hψ
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    change ψ (G.add (abZsmul G c (φ x)) (freeAbEvalRaw G φ tl)) =
      H.add (abZsmul H c (ψ (φ x))) (freeAbEvalRaw H (fun x => ψ (φ x)) tl)
    rw [hψ, abHom_zsmul G H ψ hψ]
    exact congrArg (H.add _) ih

private theorem freeAbLift_ext {X Y : Type} (G : AbGroup Y) {φ1 φ2 : X → Y}
    (h : ∀ x, φ1 x = φ2 x) (z : FreeAb X) :
    freeAbLift G φ1 z = freeAbLift G φ2 z := by
  have hf : φ1 = φ2 := funext h
  rw [hf]

private theorem freeAbLift_zero {X Y : Type} (G : AbGroup Y) (z : FreeAb X) :
    freeAbLift G (fun _ => G.zero) z = G.zero := by
  induction z using Quot.ind with | _ l =>
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    change G.add (abZsmul G c G.zero) (freeAbEvalRaw G (fun _ => G.zero) tl) = G.zero
    have hz : abZsmul G c G.zero = G.zero := by
      have hns : ∀ n : Nat, abNsmul G n G.zero = G.zero := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => dsimp only [abNsmul]; rw [ihn, G.zero_add]
      cases c with
      | ofNat n => exact hns n
      | negSucc n => dsimp only [abZsmul]; rw [hns, ab_neg_zero]
    rw [hz, G.zero_add]
    exact ih

private theorem freeAbLift_id {X : Type} (z : FreeAb X) :
    freeAbLift (freeAbGroup X) (fun x => Quot.mk freeAbRel [(1, x)]) z = z := by
  induction z using Quot.ind with | _ l =>
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    change (freeAbGroup X).add (abZsmul (freeAbGroup X) c (Quot.mk freeAbRel [(1, x)]))
      (freeAbLift (freeAbGroup X) (fun x => Quot.mk freeAbRel [(1, x)]) (Quot.mk freeAbRel tl)) =
      Quot.mk freeAbRel ((c, x) :: tl)
    rw [ih]
    have hsingle : abZsmul (freeAbGroup X) c (Quot.mk freeAbRel [(1, x)]) = Quot.mk freeAbRel [(c, x)] := by
      have hns : ∀ n : Nat, abNsmul (freeAbGroup X) n (Quot.mk freeAbRel [(1, x)]) =
          Quot.mk freeAbRel [(Int.ofNat n, x)] := by
        intro n
        induction n with
        | zero =>
          apply Quot.sound; intro y
          dsimp only [freeAbCoeff]
          split
          · exact (Int.add_zero 0).symm
          · rfl
        | succ n ihn =>
          dsimp only [abNsmul]
          rw [ihn]
          apply Quot.sound; intro y
          dsimp only [List.cons_append, List.nil_append, freeAbCoeff]
          split
          · simp only [Int.ofNat_eq_natCast]; omega
          · rfl
      cases c with
      | ofNat n => exact hns n
      | negSucc n =>
        dsimp only [abZsmul]
        rw [hns (n + 1)]
        apply Quot.sound; intro y
        dsimp only [List.map, freeAbCoeff]
        split
        · simp only [Int.ofNat_eq_natCast]; omega
        · rfl
    rw [hsingle]
    rfl

private theorem freeAbMap_add {X Y : Type} (g : X → Y) (a b : FreeAb X) :
    freeAbMap g ((freeAbGroup X).add a b) = (freeAbGroup Y).add (freeAbMap g a) (freeAbMap g b) :=
  freeAbLift_add (freeAbGroup Y) _ a b

private theorem freeAbMap_single {X Y : Type} (g : X → Y) (x : X) :
    freeAbMap g (Quot.mk freeAbRel [(1, x)]) = Quot.mk freeAbRel [(1, g x)] :=
  freeAbLift_single (freeAbGroup Y) _ x

private theorem freeAbMap_id {X : Type} (z : FreeAb X) :
    freeAbMap (fun x : X => x) z = z :=
  freeAbLift_id z

private theorem freeAbMap_comp {X Y Z : Type} (g : Y → Z) (h : X → Y) (z : FreeAb X) :
    freeAbMap g (freeAbMap h z) = freeAbMap (fun x => g (h x)) z := by
  have h1 := freeAbLift_comp (freeAbGroup Y) (freeAbGroup Z)
    (fun x : X => (Quot.mk freeAbRel [(1, h x)] : FreeAb Y)) (freeAbMap g) (freeAbMap_add g) z
  rw [show freeAbMap g (freeAbMap h z) = freeAbMap g (freeAbLift (freeAbGroup Y)
    (fun x : X => (Quot.mk freeAbRel [(1, h x)] : FreeAb Y)) z) from rfl, h1]
  apply freeAbLift_ext
  intro x
  exact freeAbMap_single g (h x)

private theorem freeAbLift_map {X Y Z : Type} (G : AbGroup Z) (φ : Y → Z) (g : X → Y) (z : FreeAb X) :
    freeAbLift G φ (freeAbMap g z) = freeAbLift G (fun x => φ (g x)) z := by
  have h1 := freeAbLift_comp (freeAbGroup Y) G
    (fun x : X => (Quot.mk freeAbRel [(1, g x)] : FreeAb Y)) (freeAbLift G φ) (freeAbLift_add G φ) z
  rw [show freeAbLift G φ (freeAbMap g z) = freeAbLift G φ (freeAbLift (freeAbGroup Y)
    (fun x : X => (Quot.mk freeAbRel [(1, g x)] : FreeAb Y)) z) from rfl, h1]
  apply freeAbLift_ext
  intro x
  exact freeAbLift_single G φ (g x)

private theorem freeAbCechDiff_add {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (p : Nat) (U : C.Obj) (a b : FreeAb ((cechNerve f (p + 1)).sec U)) :
    freeAbCechDiff f p U ((freeAbGroup _).add a b) =
    (freeAbGroup _).add (freeAbCechDiff f p U a) (freeAbCechDiff f p U b) := by
  unfold freeAbCechDiff
  rw [← abFinSum_add]
  congr 1; funext i
  rw [freeAbMap_add, abSign_add]

private theorem freeAbCechDiff_nat {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (p : Nat) {U V : C.Obj} (h : C.Hom V U) (z : FreeAb ((cechNerve f (p + 1)).sec U)) :
    freeAbCechDiff f p V (freeAbMap ((cechNerve f (p + 1)).res h) z) =
    freeAbMap ((cechNerve f p).res h) (freeAbCechDiff f p U z) := by
  unfold freeAbCechDiff
  rw [abHom_finSum (freeAbGroup _) (freeAbGroup _) (freeAbMap ((cechNerve f p).res h)) (freeAbMap_add _)]
  congr 1; funext i
  rw [abHom_sign (freeAbGroup _) (freeAbGroup _) (freeAbMap ((cechNerve f p).res h)) (freeAbMap_add _)]
  rw [freeAbMap_comp, freeAbMap_comp]
  rfl

private theorem skipIdx_simplicial {m : Nat} (i : Fin (m + 2)) (j : Fin (m + 1))
    (hij : i.val ≤ j.val) (k : Fin m) :
    skipIdx i (skipIdx j k) =
    skipIdx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (skipIdx ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩ k) := by
  apply Fin.ext
  unfold skipIdx
  by_cases hk1 : k.val < i.val
  · have hk2 : k.val < j.val := Nat.lt_of_lt_of_le hk1 hij
    rw [if_pos hk2, if_pos hk1]
    dsimp only
    rw [if_pos hk1, if_pos (Nat.lt_succ_of_lt hk2)]
  · by_cases hk2 : k.val < j.val
    · rw [if_pos hk2, if_neg hk1]
      dsimp only
      rw [if_neg hk1, if_pos (Nat.succ_lt_succ hk2)]
    · rw [if_neg hk2, if_neg hk1]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega)]

private theorem cechFace_simplicial {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (p : Nat) (i : Fin (p + 3)) (j : Fin (p + 2)) (hij : i.val ≤ j.val) :
    preComp (cechFace f p j) (cechFace f (p + 1) i) =
    preComp (cechFace f p ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩)
      (cechFace f (p + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  apply presheafHom_ext; intro U x
  apply Subtype.ext; funext k
  dsimp only [preComp, cechFace]
  exact congrArg x.val (skipIdx_simplicial i j hij k)

private theorem freeAbCechAug_diff {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (U : C.Obj) (z : FreeAb ((cechNerve f 1).sec U)) :
    freeAbCechAug f U (freeAbCechDiff f 0 U z) = (freeAbGroup (G.sec U)).zero := by
  unfold freeAbCechAug freeAbCechDiff
  rw [abHom_finSum (freeAbGroup _) (freeAbGroup _) (freeAbMap ((cechAug f).app U)) (freeAbMap_add _)]
  unfold abFinSum abFinSumAux
  dsimp only [abFinSumAux]
  rw [(freeAbGroup _).zero_add]
  rw [abHom_sign (freeAbGroup _) (freeAbGroup _) (freeAbMap _) (freeAbMap_add _)]
  rw [abHom_sign (freeAbGroup _) (freeAbGroup _) (freeAbMap _) (freeAbMap_add _)]
  rw [freeAbMap_comp, freeAbMap_comp]
  unfold abSign
  rw [if_pos (by omega), if_neg (by omega)]
  have hfun : (fun x : (cechNerve f 1).sec U => (cechAug f).app U ((cechFace f 0 ⟨0, by omega⟩).app U x)) =
      (fun x : (cechNerve f 1).sec U => (cechAug f).app U ((cechFace f 0 ⟨1, by omega⟩).app U x)) := by
    funext x
    exact x.property ⟨1, by omega⟩ ⟨0, by omega⟩
  rw [hfun, (freeAbGroup _).add_neg_cancel]

private theorem freeAbCechDiff_sq {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (p : Nat) (U : C.Obj) (z : FreeAb ((cechNerve f (p + 2)).sec U)) :
    freeAbCechDiff f p U (freeAbCechDiff f (p + 1) U z) =
    (freeAbGroup ((cechNerve f p).sec U)).zero := by
  unfold freeAbCechDiff
  have hinner : (fun j : Fin (p + 2) => abSign (freeAbGroup _) j.val
      (freeAbMap ((cechFace f p j).app U)
        (abFinSum (freeAbGroup _) (fun i : Fin (p + 3) =>
          abSign (freeAbGroup _) i.val (freeAbMap ((cechFace f (p + 1) i).app U) z))))) =
      (fun j : Fin (p + 2) => abFinSum (freeAbGroup _) (fun i : Fin (p + 3) =>
        abSign (freeAbGroup _) (j.val + i.val)
          (freeAbMap (fun x => (cechFace f p j).app U ((cechFace f (p + 1) i).app U x)) z))) := by
    funext j
    rw [abHom_finSum (freeAbGroup _) (freeAbGroup _) (freeAbMap _) (freeAbMap_add _), abSign_finSum]
    congr 1; funext i
    rw [abHom_sign (freeAbGroup _) (freeAbGroup _) (freeAbMap _) (freeAbMap_add _),
        abSign_comp, freeAbMap_comp]
  rw [hinner]
  have hswap : ∀ {X : Type} (H : AbGroup X) {m n : Nat} (g : Fin m → Fin n → X),
      abFinSum H (fun j : Fin m => abFinSum H (fun i : Fin n => g j i)) =
      abFinSum H (fun i : Fin n => abFinSum H (fun j : Fin m => g j i)) := by
    intro X H m n g
    induction m with
    | zero =>
      have h0 : abFinSum H (fun j : Fin 0 => abFinSum H (fun i : Fin n => g j i)) = H.zero := rfl
      rw [h0]
      symm
      apply abFinSum_zero H
      intro i; rfl
    | succ m ih =>
      rw [abFinSum_succ H]
      rw [ih (fun j i => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i)]
      rw [← abFinSum_add H]
      congr 1; funext i
      exact (abFinSum_succ H (fun j => g j i)).symm
  rw [hswap (freeAbGroup _)]
  apply abFinSum_double_cancel (freeAbGroup _) (p + 2)
  intro i j hij
  have hfun : (fun x : (cechNerve f (p + 2)).sec U => (cechFace f p j).app U ((cechFace f (p + 1) i).app U x)) =
      (fun x : (cechNerve f (p + 2)).sec U =>
        (cechFace f p ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩).app U
          ((cechFace f (p + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).app U x)) := by
    funext x
    have hsim := cechFace_simplicial f p i j hij
    exact congrArg (fun (φ : PresheafHom _ _) => φ.app U x) hsim
  rw [hfun]
  unfold abSign
  by_cases hp : (j.val + i.val) % 2 = 0
  · rw [if_pos hp, if_neg (by dsimp only; omega), (freeAbGroup _).add_neg_cancel]
  · rw [if_neg hp, if_pos (by dsimp only; omega), ab_add_neg_left]

/-- Canonical fiberwise lift `s(f(x_0))` for any `x in N_r(f)(U)` (depends only on `f(x_0)`). -/
private noncomputable def fiberLift {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    {U : C.Obj} (g : G.sec U) (hg : ∃ y : F.sec U, f.app U y = g) : F.sec U :=
  Classical.choose hg

private theorem fiberLift_spec {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    {U : C.Obj} (g : G.sec U) (hg : ∃ y : F.sec U, f.app U y = g) :
    f.app U (fiberLift f g hg) = g :=
  Classical.choose_spec hg

private theorem fiberLift_congr {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    {U : C.Obj} {g1 g2 : G.sec U} (heq : g1 = g2)
    (h1 : ∃ y : F.sec U, f.app U y = g1) (h2 : ∃ y : F.sec U, f.app U y = g2) :
    fiberLift f g1 h1 = fiberLift f g2 h2 := by
  subst heq; rfl

/-- Extra-degeneracy map `h_r : N_r(f)(U) -> N_(r+1)(f)(U)` prepending `s(f(x_0))`. -/
private noncomputable def extraDeg {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (r : Nat) (U : C.Obj) (x : (cechNerve f r).sec U) : (cechNerve f (r + 1)).sec U :=
  ⟨fun k =>
    if hk : k.val = 0 then
      fiberLift f (f.app U (x.val ⟨0, Nat.zero_lt_succ r⟩)) ⟨x.val ⟨0, Nat.zero_lt_succ r⟩, rfl⟩
    else
      x.val ⟨k.val - 1, by have := k.isLt; omega⟩,
   fun i j => by
    have hval : ∀ k : Fin (r + 2),
        f.app U (if hk : k.val = 0 then
          fiberLift f (f.app U (x.val ⟨0, Nat.zero_lt_succ r⟩)) ⟨x.val ⟨0, Nat.zero_lt_succ r⟩, rfl⟩
        else x.val ⟨k.val - 1, by have := k.isLt; omega⟩) = f.app U (x.val ⟨0, Nat.zero_lt_succ r⟩) := by
      intro k
      by_cases hk : k.val = 0
      · rw [dif_pos hk]; exact fiberLift_spec f _ _
      · rw [dif_neg hk]; exact x.property ⟨k.val - 1, by have := k.isLt; omega⟩ ⟨0, Nat.zero_lt_succ r⟩
    rw [hval i, hval j]⟩

private theorem cechFace_zero_extraDeg {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (r : Nat) (U : C.Obj) (x : (cechNerve f r).sec U) :
    (cechFace f r ⟨0, Nat.zero_lt_succ (r + 1)⟩).app U (extraDeg f r U x) = x := by
  apply Subtype.ext; funext k
  dsimp only [cechFace, extraDeg, skipIdx]
  rw [if_neg (by omega)]
  dsimp only
  rw [dif_neg (by omega)]
  exact congrArg x.val (Fin.ext (by dsimp only; omega))

private theorem cechFace_succ_extraDeg {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (p : Nat) (U : C.Obj) (i : Fin (p + 2)) (x : (cechNerve f (p + 1)).sec U) :
    (cechFace f (p + 1) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).app U (extraDeg f (p + 1) U x) =
    extraDeg f p U ((cechFace f p i).app U x) := by
  apply Subtype.ext; funext k
  dsimp only [cechFace, extraDeg, skipIdx]
  by_cases hk : k.val = 0
  · rw [if_pos (by omega), dif_pos hk, dif_pos hk]
    apply fiberLift_congr f
    exact (x.property _ _).symm
  · rw [dif_neg hk]
    by_cases hlt : k.val - 1 < i.val
    · rw [if_pos (by omega), if_pos hlt]
      dsimp only
      rw [dif_neg hk]
    · rw [if_neg (by omega), if_neg hlt]
      dsimp only
      rw [dif_neg (by omega)]
      exact congrArg x.val (Fin.ext (by dsimp only; omega))

/-- Sectionwise exactness of `Z[N_1(f)(U)] -> Z[N_0(f)(U)] -> Z[G(U)]`. -/
private theorem freeAbCech_exact_zero {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (U : C.Obj) (z : FreeAb ((cechNerve f 0).sec U))
    (hz : freeAbCechAug f U z = (freeAbGroup (G.sec U)).zero) :
    ∃ w : FreeAb ((cechNerve f 1).sec U), freeAbCechDiff f 0 U w = z := by
  let H0 : FreeAb ((cechNerve f 0).sec U) → FreeAb ((cechNerve f 1).sec U) :=
    freeAbMap (extraDeg f 0 U)
  let sEmb : G.sec U → FreeAb ((cechNerve f 0).sec U) := fun g =>
    @dite _ (∃ y : F.sec U, f.app U y = g) (Classical.propDecidable _)
      (fun hg => Quot.mk freeAbRel [(1, ⟨fun _ => fiberLift f g hg, fun _ _ => rfl⟩)])
      (fun _ => (freeAbGroup _).zero)
  refine ⟨H0 z, ?_⟩
  unfold freeAbCechDiff H0
  unfold abFinSum abFinSumAux
  dsimp only [abFinSumAux]
  rw [(freeAbGroup _).zero_add]
  unfold abSign
  rw [if_pos (by omega), if_neg (by omega), freeAbMap_comp, freeAbMap_comp]
  have hd0 : (fun x : (cechNerve f 0).sec U => (cechFace f 0 ⟨0, by omega⟩).app U (extraDeg f 0 U x)) = fun x => x := by
    funext x; exact cechFace_zero_extraDeg f 0 U x
  rw [hd0, freeAbMap_id]
  have hd1 : freeAbMap (fun x : (cechNerve f 0).sec U => (cechFace f 0 ⟨1, by omega⟩).app U (extraDeg f 0 U x)) z =
      freeAbLift (freeAbGroup _) sEmb (freeAbCechAug f U z) := by
    unfold freeAbCechAug
    rw [freeAbLift_map]
    unfold freeAbMap
    apply freeAbLift_ext
    intro x
    have hg : ∃ y : F.sec U, f.app U y = f.app U (x.val ⟨0, Nat.zero_lt_one⟩) :=
      ⟨x.val ⟨0, Nat.zero_lt_one⟩, rfl⟩
    have hs : sEmb ((cechAug f).app U x) =
        (Quot.mk freeAbRel [(1, ⟨fun _ => fiberLift f (f.app U (x.val ⟨0, Nat.zero_lt_one⟩)) hg, fun _ _ => rfl⟩)] :
          FreeAb ((cechNerve f 0).sec U)) := dif_pos hg
    rw [hs]
    have hsec : (cechFace f 0 ⟨1, by omega⟩).app U (extraDeg f 0 U x) =
        ⟨fun _ => fiberLift f (f.app U (x.val ⟨0, Nat.zero_lt_one⟩)) hg, fun _ _ => rfl⟩ := by
      apply Subtype.ext; funext k
      have hk0 : k.val = 0 := by omega
      dsimp only [cechFace, extraDeg, skipIdx]
      rw [if_pos (by omega)]
      dsimp only
      rw [dif_pos hk0]
    exact congrArg (fun v => (Quot.mk freeAbRel [(1, v)] : FreeAb ((cechNerve f 0).sec U))) hsec
  rw [hd1, hz]
  have hlift0 : freeAbLift (freeAbGroup _) sEmb (freeAbGroup (G.sec U)).zero = (freeAbGroup _).zero := rfl
  rw [hlift0, ab_neg_zero, ab_add_zero]

/-- Sectionwise exactness of `Z[N_(p+2)(f)(U)] -> Z[N_(p+1)(f)(U)] -> Z[N_p(f)(U)]`. -/
private theorem freeAbCech_exact_succ {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (p : Nat) (U : C.Obj) (z : FreeAb ((cechNerve f (p + 1)).sec U))
    (hz : freeAbCechDiff f p U z = (freeAbGroup ((cechNerve f p).sec U)).zero) :
    ∃ w : FreeAb ((cechNerve f (p + 2)).sec U), freeAbCechDiff f (p + 1) U w = z := by
  let Hp1 : FreeAb ((cechNerve f (p + 1)).sec U) → FreeAb ((cechNerve f (p + 2)).sec U) :=
    freeAbMap (extraDeg f (p + 1) U)
  let Hp : FreeAb ((cechNerve f p).sec U) → FreeAb ((cechNerve f (p + 1)).sec U) :=
    freeAbMap (extraDeg f p U)
  refine ⟨Hp1 z, ?_⟩
  unfold freeAbCechDiff Hp1
  rw [abFinSum_cons (freeAbGroup _)]
  have h0 : abSign (freeAbGroup _) 0 (freeAbMap ((cechFace f (p + 1) ⟨0, Nat.zero_lt_succ (p + 2)⟩).app U)
      (freeAbMap (extraDeg f (p + 1) U) z)) = z := by
    unfold abSign
    rw [if_pos (by omega), freeAbMap_comp]
    have hfun : (fun x : (cechNerve f (p + 1)).sec U =>
        (cechFace f (p + 1) ⟨0, Nat.zero_lt_succ (p + 2)⟩).app U (extraDeg f (p + 1) U x)) = fun x => x := by
      funext x; exact cechFace_zero_extraDeg f (p + 1) U x
    rw [hfun, freeAbMap_id]
  rw [h0]
  have hrest : abFinSum (freeAbGroup _) (fun i : Fin (p + 2) =>
      abSign (freeAbGroup _) (i.val + 1)
        (freeAbMap ((cechFace f (p + 1) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).app U)
          (freeAbMap (extraDeg f (p + 1) U) z))) =
      (freeAbGroup _).neg (Hp (freeAbCechDiff f p U z)) := by
    unfold Hp freeAbCechDiff
    rw [abHom_finSum (freeAbGroup _) (freeAbGroup _) (freeAbMap (extraDeg f p U)) (freeAbMap_add _)]
    have hneg_sum : ∀ {X : Type} (H : AbGroup X) {n : Nat} (u : Fin n → X),
        H.neg (abFinSum H u) = abFinSum H (fun i => H.neg (u i)) := by
      intro X H n u
      exact abHom_finSum H H H.neg (ab_neg_add H) u
    rw [hneg_sum]
    congr 1; funext i
    rw [abHom_sign (freeAbGroup _) (freeAbGroup _) (freeAbMap (extraDeg f p U)) (freeAbMap_add _)]
    rw [freeAbMap_comp, freeAbMap_comp]
    have hfun : (fun x : (cechNerve f (p + 1)).sec U =>
        (cechFace f (p + 1) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).app U (extraDeg f (p + 1) U x)) =
        (fun x : (cechNerve f (p + 1)).sec U =>
          extraDeg f p U ((cechFace f p i).app U x)) := by
      funext x; exact cechFace_succ_extraDeg f p U i x
    rw [hfun]
    unfold abSign
    by_cases hi : i.val % 2 = 0
    · rw [if_neg (by omega), if_pos hi]
    · rw [if_pos (by omega), if_neg hi, ab_neg_neg]
  rw [hrest, hz]
  have hHp0 : Hp (freeAbGroup _).zero = (freeAbGroup _).zero :=
    abHom_zero (freeAbGroup _) (freeAbGroup _) Hp (freeAbMap_add _)
  rw [hHp0, ab_neg_zero, ab_add_zero]

/-- Local surjectivity of `eps : Z[N_0(f)] -> Z[G]` on covering sieves. -/
private theorem freeAbCech_local_surj {C : SmallCat} (J : GrothTop C)
    {F G : Presheaf C} (f : PresheafHom F G) (hsurj : IsLocallySurjective J f)
    (U : C.Obj) (z : FreeAb (G.sec U)) :
    ∃ S : Sieve C U, J.Cov U S ∧
      ∀ V (h : C.Hom V U), S.mem h →
        ∃ w : FreeAb ((cechNerve f 0).sec V),
          freeAbCechAug f V w = freeAbMap (G.res h) z := by
  induction z using Quot.ind with | _ l =>
  let ls : List (Sieve C U) := l.map (fun p => imgSieve f p.2)
  refine ⟨sieveInterList ls, cov_inter_list J ls (fun S hS => ?_), ?_⟩
  · rcases List.mem_map.mp hS with ⟨p, _, rfl⟩
    exact hsurj U p.2
  · intro V h hm
    have hlift : ∀ p, p ∈ l → ∃ x : F.sec V, f.app V x = G.res h p.2 := by
      intro p hp
      exact mem_sieveInterList ls hm (imgSieve f p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    clear ls hm
    induction l with
    | nil =>
      refine ⟨(freeAbGroup _).zero, ?_⟩
      rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, g⟩
      rcases hlift (c, g) (List.Mem.head tl) with ⟨x, hx⟩
      rcases ih (fun p hp => hlift p (List.Mem.tail _ hp)) with ⟨wtl, hwtl⟩
      let x0 : (cechNerve f 0).sec V := ⟨fun _ => x, fun _ _ => rfl⟩
      let gen0 : FreeAb ((cechNerve f 0).sec V) := Quot.mk freeAbRel [(1, x0)]
      refine ⟨(freeAbGroup _).add (abZsmul (freeAbGroup _) c gen0) wtl, ?_⟩
      unfold freeAbCechAug
      rw [freeAbMap_add, abHom_zsmul (freeAbGroup _) (freeAbGroup _) (freeAbMap _) (freeAbMap_add _),
          freeAbMap_single]
      have haug_x0 : (cechAug f).app V x0 = G.res h g := hx
      rw [haug_x0]
      unfold freeAbCechAug at hwtl
      rw [hwtl]
      rfl

-- ============================================================================
-- 3. Part 2: First-Quadrant Acyclic-Row Bicomplex Quasi-Isomorphism Theorem
-- ============================================================================

private theorem cohomRel_refl (C : CochainComplex) (n : Nat)
    (a : { x : C.obj n // IsCocycle C n x }) : cohomRel C n a a := by
  cases n with
  | zero => rfl
  | succ k =>
    refine ⟨(C.ab k).zero, ?_⟩
    rw [abHom_zero (C.ab k) (C.ab (k + 1)) (C.d k) (C.d_add k), (C.ab (k + 1)).add_neg_cancel]

private theorem cohomRel_symm (C : CochainComplex) (n : Nat)
    {a b : { x : C.obj n // IsCocycle C n x }} (h : cohomRel C n a b) : cohomRel C n b a := by
  cases n with
  | zero => exact h.symm
  | succ k =>
    rcases h with ⟨y, hy⟩
    refine ⟨(C.ab k).neg y, ?_⟩
    rw [abHom_neg (C.ab k) (C.ab (k + 1)) (C.d k) (C.d_add k), hy, ab_neg_add, ab_neg_neg, (C.ab (k + 1)).add_comm]

private theorem cohomRel_trans (C : CochainComplex) (n : Nat)
    {a b c : { x : C.obj n // IsCocycle C n x }}
    (h1 : cohomRel C n a b) (h2 : cohomRel C n b c) : cohomRel C n a c := by
  cases n with
  | zero => exact Eq.trans h1 h2
  | succ k =>
    rcases h1 with ⟨y1, hy1⟩
    rcases h2 with ⟨y2, hy2⟩
    refine ⟨(C.ab k).add y1 y2, ?_⟩
    rw [C.d_add, hy1, hy2, (C.ab (k + 1)).add_assoc, ← (C.ab (k + 1)).add_assoc ((C.ab (k + 1)).neg b.val),
        ab_add_neg_left, (C.ab (k + 1)).zero_add]

private theorem cohom_quot_exact (C : CochainComplex) (n : Nat)
    {a b : { x : C.obj n // IsCocycle C n x }}
    (h : Quot.mk (cohomRel C n) a = Quot.mk (cohomRel C n) b) : cohomRel C n a b := by
  have hlift : Quot.lift (cohomRel C n a)
      (fun u v huv => propext ⟨fun hau => cohomRel_trans C n hau huv,
        fun hav => cohomRel_trans C n hav (cohomRel_symm C n huv)⟩) (Quot.mk (cohomRel C n) a) =
      Quot.lift (cohomRel C n a)
      (fun u v huv => propext ⟨fun hau => cohomRel_trans C n hau huv,
        fun hav => cohomRel_trans C n hav (cohomRel_symm C n huv)⟩) (Quot.mk (cohomRel C n) b) :=
    congrArg _ h
  exact hlift.mp (cohomRel_refl C n a)

private theorem totalDiff_add (K : FirstQuadBicomplex) (n : Nat) (x y : totalObj K n) :
    totalDiff K n ((totalAb K n).add x y) = (totalAb K (n + 1)).add (totalDiff K n x) (totalDiff K n y) :=
  (totalComplex K).d_add n x y

private theorem totalDiff_sq (K : FirstQuadBicomplex) (n : Nat) (x : totalObj K n) :
    totalDiff K (n + 1) (totalDiff K n x) = (totalAb K (n + 2)).zero :=
  (totalComplex K).d_sq n x

/-- Predicate stating `x in Tot^n(K)` vanishes in all horizontal degrees `p > k`. -/
private def ZeroAbove (K : FirstQuadBicomplex) (n : Nat) (x : totalObj K n) (k : Nat) : Prop :=
  ∀ p q (h : p + q = n), k < p → x p q h = (K.ab p q).zero

/-- Single-bidegree element in `Tot^m(K)` concentrated at `(p0, q0)` with value `u`. -/
private def singleTotal (K : FirstQuadBicomplex) {m p0 q0 : Nat}
    (u : K.obj p0 q0) : totalObj K m :=
  fun p q _ =>
    if hp : p = p0 then
      if hq : q = q0 then hp ▸ hq ▸ u
      else (K.ab p q).zero
    else (K.ab p q).zero

private theorem singleTotal_eq (K : FirstQuadBicomplex) {m p0 q0 : Nat} (h0 : p0 + q0 = m)
    (u : K.obj p0 q0) :
    singleTotal K (m := m) u p0 q0 h0 = u := by
  unfold singleTotal
  rw [dif_pos rfl, dif_pos rfl]

private theorem singleTotal_ne_p (K : FirstQuadBicomplex) {m p0 q0 p q : Nat} (h : p + q = m)
    (u : K.obj p0 q0) (hne : p ≠ p0) :
    singleTotal K (m := m) u p q h = (K.ab p q).zero := by
  unfold singleTotal
  rw [dif_neg hne]

private theorem totalDiff_singleTotal_top (K : FirstQuadBicomplex) {m k q : Nat}
    (hkq : k + q = m) (u : K.obj k q) (h1 : (k + 1) + q = m + 1) :
    totalDiff K m (singleTotal K (m := m) u) (k + 1) q h1 = K.dh k q u := by
  cases q with
  | zero =>
    dsimp only [totalDiff]
    rw [singleTotal_eq K hkq u]
  | succ q' =>
    dsimp only [totalDiff]
    rw [singleTotal_eq K hkq u, singleTotal_ne_p K (by omega) u (by omega)]
    rw [abHom_zero (K.ab (k + 1) q') (K.ab (k + 1) (q' + 1)) (K.dv (k + 1) q') (K.dv_add (k + 1) q')]
    rw [abSign_zero, ab_add_zero]

private theorem totalDiff_singleTotal_gt (K : FirstQuadBicomplex) {m k q : Nat}
    (u : K.obj k q) {p' q' : Nat} (h' : p' + q' = m + 1) (hgt : k + 1 < p') :
    totalDiff K m (singleTotal K (m := m) u) p' q' h' = (K.ab p' q').zero := by
  cases p' with
  | zero => omega
  | succ p'' =>
    cases q' with
    | zero =>
      dsimp only [totalDiff]
      rw [singleTotal_ne_p K (by omega) u (by omega)]
      exact abHom_zero (K.ab p'' 0) (K.ab (p'' + 1) 0) (K.dh p'' 0) (K.dh_add p'' 0)
    | succ q'' =>
      dsimp only [totalDiff]
      rw [singleTotal_ne_p K (by omega) u (by omega), singleTotal_ne_p K (by omega) u (by omega)]
      rw [abHom_zero (K.ab p'' (q'' + 1)) _ (K.dh p'' (q'' + 1)) (K.dh_add p'' (q'' + 1))]
      rw [abHom_zero (K.ab (p'' + 1) q'') _ (K.dv (p'' + 1) q'') (K.dv_add (p'' + 1) q'')]
      rw [abSign_zero, (K.ab _ _).zero_add]

private theorem dh_zero_of_totalDiff_zero (K : FirstQuadBicomplex) {n k q : Nat}
    (x : totalObj K n) (hza : ZeroAbove K n x k) (h : k + q = n)
    (hdiff : totalDiff K n x (k + 1) q (by omega) = (K.ab (k + 1) q).zero) :
    K.dh k q (x k q h) = (K.ab (k + 1) q).zero := by
  cases q with
  | zero => exact hdiff
  | succ q' =>
    dsimp only [totalDiff] at hdiff
    have hx0 : x (k + 1) q' (by omega) = (K.ab (k + 1) q').zero := hza (k + 1) q' (by omega) (by omega)
    rw [hx0, abHom_zero (K.ab (k + 1) q') _ (K.dv (k + 1) q') (K.dv_add (k + 1) q'),
        abSign_zero, ab_add_zero] at hdiff
    exact hdiff

private theorem bicomplex_reduce_cocycle (A : CochainComplex) (K : FirstQuadBicomplex)
    (α : BicomplexAugmentation A K) (hex : HasExactRows A K α)
    (m : Nat) (x : totalObj K (m + 1)) (hx : IsCocycle (totalComplex K) (m + 1) x) :
    ∀ k : Nat, ZeroAbove K (m + 1) x k →
      ∃ y : totalObj K m,
        ZeroAbove K (m + 1) ((totalAb K (m + 1)).add x ((totalAb K (m + 1)).neg (totalDiff K m y))) 0 := by
  intro k
  induction k generalizing x with
  | zero =>
    intro hza
    refine ⟨(totalAb K m).zero, ?_⟩
    have hD0 : totalDiff K m (totalAb K m).zero = (totalAb K (m + 1)).zero :=
      abHom_zero (totalAb K m) (totalAb K (m + 1)) (totalDiff K m) ((totalComplex K).d_add m)
    rw [hD0, ab_neg_zero, ab_add_zero]
    exact hza
  | succ k ih =>
    intro hza
    by_cases hle : k + 1 ≤ m + 1
    · let q := m + 1 - (k + 1)
      have hkq : k + q = m := by omega
      have hdh0 : K.dh (k + 1) q (x (k + 1) q (by omega)) = (K.ab (k + 2) q).zero :=
        dh_zero_of_totalDiff_zero K x hza (by omega) (by
          have := congrFun (congrFun (congrFun hx (k + 2)) q) (by omega)
          exact this)
      rcases (hex q).2.2 k (x (k + 1) q (by omega)) hdh0 with ⟨u, hu⟩
      let y1 : totalObj K m := singleTotal K (m := m) u
      let x1 : totalObj K (m + 1) := (totalAb K (m + 1)).add x ((totalAb K (m + 1)).neg (totalDiff K m y1))
      have hx1_coc : IsCocycle (totalComplex K) (m + 1) x1 := by
        change totalDiff K (m + 1) ((totalAb K (m + 1)).add x ((totalAb K (m + 1)).neg (totalDiff K m y1))) = (totalAb K (m + 2)).zero
        rw [totalDiff_add, abHom_neg (totalAb K (m + 1)) (totalAb K (m + 2)) (totalDiff K (m + 1)) (totalDiff_add K (m + 1)),
            totalDiff_sq, ab_neg_zero, ab_add_zero]
        exact hx
      have hx1_za : ZeroAbove K (m + 1) x1 k := by
        intro p' q' h' hgt
        by_cases hp : p' = k + 1
        · subst hp
          have hqeq : q' = q := by omega
          subst hqeq
          dsimp only [x1, totalAb]
          rw [totalDiff_singleTotal_top K hkq u h', hu, (K.ab (k + 1) q).add_neg_cancel]
        · have hgt1 : k + 1 < p' := by omega
          dsimp only [x1, totalAb]
          rw [hza p' q' h' hgt1, totalDiff_singleTotal_gt K u h' hgt1, ab_neg_zero, (K.ab p' q').zero_add]
      rcases ih x1 hx1_coc hx1_za with ⟨y2, hy2⟩
      refine ⟨(totalAb K m).add y1 y2, ?_⟩
      have hrew : (totalAb K (m + 1)).add x ((totalAb K (m + 1)).neg (totalDiff K m ((totalAb K m).add y1 y2))) =
          (totalAb K (m + 1)).add x1 ((totalAb K (m + 1)).neg (totalDiff K m y2)) := by
        dsimp only [x1]
        rw [totalDiff_add, ab_neg_add, (totalAb K (m + 1)).add_assoc]
      rw [hrew]
      exact hy2
    · apply ih x hx
      intro p q h hgt
      omega

private theorem bicomplex_reduce_coboundary (A : CochainComplex) (K : FirstQuadBicomplex)
    (α : BicomplexAugmentation A K) (hex : HasExactRows A K α)
    (r : Nat) (c : A.obj (r + 2)) (y : totalObj K (r + 1))
    (hy : totalDiff K (r + 1) y = (augToTotal A K α).f (r + 2) c) :
    ∀ k : Nat, ZeroAbove K (r + 1) y k →
      ∃ y' : totalObj K (r + 1),
        totalDiff K (r + 1) y' = (augToTotal A K α).f (r + 2) c ∧ ZeroAbove K (r + 1) y' 0 := by
  intro k
  induction k generalizing y with
  | zero =>
    intro hza
    exact ⟨y, hy, hza⟩
  | succ k ih =>
    intro hza
    by_cases hle : k + 1 ≤ r + 1
    · let q := r + 1 - (k + 1)
      have hkq : k + q = r := by omega
      have hdiff0 : totalDiff K (r + 1) y (k + 2) q (by omega) = (K.ab (k + 2) q).zero := by
        rw [hy]; rfl
      have hdh0 : K.dh (k + 1) q (y (k + 1) q (by omega)) = (K.ab (k + 2) q).zero :=
        dh_zero_of_totalDiff_zero K y hza (by omega) hdiff0
      rcases (hex q).2.2 k (y (k + 1) q (by omega)) hdh0 with ⟨u, hu⟩
      let z : totalObj K r := singleTotal K (m := r) u
      let y1 : totalObj K (r + 1) := (totalAb K (r + 1)).add y ((totalAb K (r + 1)).neg (totalDiff K r z))
      have hy1 : totalDiff K (r + 1) y1 = (augToTotal A K α).f (r + 2) c := by
        dsimp only [y1]
        rw [totalDiff_add, abHom_neg (totalAb K (r + 1)) (totalAb K (r + 2)) (totalDiff K (r + 1)) (totalDiff_add K (r + 1)),
            totalDiff_sq, ab_neg_zero, ab_add_zero, hy]
      have hy1_za : ZeroAbove K (r + 1) y1 k := by
        intro p' q' h' hgt
        by_cases hp : p' = k + 1
        · subst hp
          have hqeq : q' = q := by omega
          subst hqeq
          dsimp only [y1, totalAb]
          rw [totalDiff_singleTotal_top K hkq u h', hu, (K.ab (k + 1) q).add_neg_cancel]
        · have hgt1 : k + 1 < p' := by omega
          dsimp only [y1, totalAb]
          rw [hza p' q' h' hgt1, totalDiff_singleTotal_gt K u h' hgt1, ab_neg_zero, (K.ab p' q').zero_add]
      exact ih y1 hy1 hy1_za
    · apply ih y hy
      intro p q h hgt
      omega

private theorem acyclic_rows_quasi_iso (A : CochainComplex) (K : FirstQuadBicomplex)
    (α : BicomplexAugmentation A K) (hex : HasExactRows A K α) :
    IsQuasiIso (augToTotal A K α) := by
  intro n
  constructor
  · -- Injectivity on H^n
    intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    have hrel := cohom_quot_exact (totalComplex K) n hxy
    apply Quot.sound
    cases n with
    | zero =>
      have h0 : α.aug 0 a.val = α.aug 0 b.val := by
        have := congrFun (congrFun (congrFun hrel 0) 0) rfl
        exact this
      apply ab_eq_of_sub_eq_zero (A.ab 0)
      apply (hex 0).1
      rw [α.aug_add, abHom_neg (A.ab 0) (K.ab 0 0) (α.aug 0) (α.aug_add 0), h0, (K.ab 0 0).add_neg_cancel]
    | succ m =>
      rcases hrel with ⟨w, hw⟩
      let c : A.obj (m + 1) := (A.ab (m + 1)).add a.val ((A.ab (m + 1)).neg b.val)
      have hwc : totalDiff K m w = (augToTotal A K α).f (m + 1) c := by
        dsimp only [c]
        rw [(augToTotal A K α).f_add,
            abHom_neg (A.ab (m + 1)) (totalAb K (m + 1)) ((augToTotal A K α).f (m + 1)) ((augToTotal A K α).f_add (m + 1))]
        exact hw
      have hred : ∃ w' : totalObj K m,
          totalDiff K m w' = (augToTotal A K α).f (m + 1) c ∧ ZeroAbove K m w' 0 := by
        cases m with
        | zero => exact ⟨w, hwc, fun p q h hgt => by omega⟩
        | succ r => exact bicomplex_reduce_coboundary A K α hex r c w hwc (r + 1) (fun p q h hgt => by omega)
      rcases hred with ⟨w', hw', hza⟩
      have hdh0 : K.dh 0 m (w' 0 m (Nat.zero_add m)) = (K.ab 1 m).zero :=
        dh_zero_of_totalDiff_zero K w' hza (Nat.zero_add m) (by rw [hw']; rfl)
      rcases (hex m).2.1 (w' 0 m (Nat.zero_add m)) hdh0 with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      apply ab_eq_of_sub_eq_zero (A.ab (m + 1))
      apply (hex (m + 1)).1
      rw [α.aug_add, abHom_neg (A.ab (m + 1)) (K.ab 0 (m + 1)) (α.aug (m + 1)) (α.aug_add (m + 1))]
      have haug_d : α.aug (m + 1) (A.d m d) = α.aug (m + 1) c := by
        rw [← α.comm_dv m d, hd]
        have h0 := congrFun (congrFun (congrFun hw' 0) (m + 1)) (Nat.zero_add (m + 1))
        exact h0
      rw [haug_d, (K.ab 0 (m + 1)).add_neg_cancel]
  · -- Surjectivity on H^n
    intro z
    induction z using Quot.ind with | _ x =>
    have hred : ∃ (x' : totalObj K n) (hx' : IsCocycle (totalComplex K) n x'),
        ZeroAbove K n x' 0 ∧ cohomRel (totalComplex K) n ⟨x', hx'⟩ x := by
      cases n with
      | zero =>
        exact ⟨x.val, x.property, fun p q h hgt => by omega, rfl⟩
      | succ m =>
        rcases bicomplex_reduce_cocycle A K α hex m x.val x.property (m + 1)
            (fun p q h hgt => by omega) with ⟨y, hy⟩
        let x0 : totalObj K (m + 1) := x.val
        let x' : totalObj K (m + 1) := (totalAb K (m + 1)).add x0 ((totalAb K (m + 1)).neg (totalDiff K m y))
        have hx' : IsCocycle (totalComplex K) (m + 1) x' := by
          change totalDiff K (m + 1) ((totalAb K (m + 1)).add x0 ((totalAb K (m + 1)).neg (totalDiff K m y))) = (totalAb K (m + 2)).zero
          rw [totalDiff_add, abHom_neg (totalAb K (m + 1)) (totalAb K (m + 2)) (totalDiff K (m + 1)) (totalDiff_add K (m + 1)),
              totalDiff_sq, ab_neg_zero, ab_add_zero]
          exact x.property
        refine ⟨x', hx', hy, ⟨(totalAb K m).neg y, ?_⟩⟩
        change totalDiff K m ((totalAb K m).neg y) = (totalAb K (m + 1)).add x' ((totalAb K (m + 1)).neg x0)
        rw [abHom_neg (totalAb K m) (totalAb K (m + 1)) (totalDiff K m) (totalDiff_add K m)]
        dsimp only [x']
        rw [(totalAb K (m + 1)).add_assoc, (totalAb K (m + 1)).add_comm ((totalAb K (m + 1)).neg (totalDiff K m y)),
            ← (totalAb K (m + 1)).add_assoc, (totalAb K (m + 1)).add_neg_cancel, (totalAb K (m + 1)).zero_add]
    rcases hred with ⟨x', hx', hza, hrel⟩
    have hdh0 : K.dh 0 n (x' 0 n (Nat.zero_add n)) = (K.ab 1 n).zero :=
      dh_zero_of_totalDiff_zero K x' hza (Nat.zero_add n) (by
        have := congrFun (congrFun (congrFun hx' 1) n) (by omega)
        exact this)
    rcases (hex n).2.1 (x' 0 n (Nat.zero_add n)) hdh0 with ⟨a, ha⟩
    have ha_coc : IsCocycle A n a := by
      unfold IsCocycle
      apply (hex (n + 1)).1
      rw [← α.comm_dv n a, ha]
      have := congrFun (congrFun (congrFun hx' 0) (n + 1)) (Nat.zero_add (n + 1))
      exact this
    refine ⟨Quot.mk (cohomRel A n) ⟨a, ha_coc⟩, ?_⟩
    apply Quot.sound
    have hfeq : (augToTotal A K α).f n a = x' := by
      funext p q h
      cases p with
      | zero =>
        have hnq : n = q := by omega
        subst hnq
        exact ha
      | succ p' =>
        exact (hza (p' + 1) q h (Nat.zero_lt_succ p')).symm
    have hsub : (⟨(augToTotal A K α).f n a, by
        unfold IsCocycle
        rw [(augToTotal A K α).comm n a, ha_coc]
        exact abHom_zero (A.ab (n + 1)) (totalAb K (n + 1)) ((augToTotal A K α).f (n + 1)) ((augToTotal A K α).f_add (n + 1))⟩ :
        { v : (totalComplex K).obj n // IsCocycle (totalComplex K) n v }) = ⟨x', hx'⟩ :=
      Subtype.ext hfeq
    rw [hsub]
    exact hrel

-- ============================================================================
-- 4. Part 3: Topos Cech Cohomology Theorem
-- ============================================================================

/-- Free abelian presheaf `Z_pre[X]` associated to a presheaf of sets `X`. -/
private noncomputable def freeAbPSh {C : SmallCat} (X : Presheaf C) : AbPresheaf C where
  toPSh := {
    sec := fun U => FreeAb (X.sec U)
    res := fun h => freeAbMap (X.res h)
    res_id := fun U z => by
      have hfun : X.res (C.id U) = fun x => x := funext (X.res_id U)
      rw [hfun, freeAbMap_id]
    res_comp := fun g h z => by
      rw [freeAbMap_comp]
      have hfun : (fun x => X.res g (X.res h x)) = X.res (C.comp g h) :=
        funext (fun x => (X.res_comp g h x).symm)
      rw [hfun]
  }
  ab := fun U => freeAbGroup (X.sec U)
  res_add := fun h a b => freeAbMap_add (X.res h) a b

/-- Presheaf image of `partial_p : Z_pre[N_(p+1)(f)] -> Z_pre[N_p(f)]`. -/
private noncomputable def cechDiffImgPSh {C : SmallCat} {F G : Presheaf C}
    (f : PresheafHom F G) (p : Nat) : AbPresheaf C where
  toPSh := {
    sec := fun U =>
      { y : FreeAb ((cechNerve f p).sec U) //
          ∃ z : FreeAb ((cechNerve f (p + 1)).sec U), freeAbCechDiff f p U z = y }
    res := fun {U V} h y =>
      ⟨freeAbMap ((cechNerve f p).res h) y.val, by
        rcases y.property with ⟨z, hz⟩
        exact ⟨freeAbMap ((cechNerve f (p + 1)).res h) z, by rw [freeAbCechDiff_nat, hz]⟩⟩
    res_id := fun U y => Subtype.ext (by
      change freeAbMap ((cechNerve f p).res (C.id U)) y.val = y.val
      have hfun : (cechNerve f p).res (C.id U) = fun x => x := funext ((cechNerve f p).res_id U)
      rw [hfun, freeAbMap_id])
    res_comp := fun g h y => Subtype.ext (by
      change freeAbMap ((cechNerve f p).res (C.comp g h)) y.val =
        freeAbMap ((cechNerve f p).res g) (freeAbMap ((cechNerve f p).res h) y.val)
      rw [freeAbMap_comp]
      have hfun : (fun x => (cechNerve f p).res g ((cechNerve f p).res h x)) =
          (cechNerve f p).res (C.comp g h) :=
        funext (fun x => ((cechNerve f p).res_comp g h x).symm)
      rw [hfun])
  }
  ab := fun U => {
    zero := ⟨(freeAbGroup _).zero,
      ⟨(freeAbGroup _).zero, abHom_zero (freeAbGroup _) (freeAbGroup _) (freeAbCechDiff f p U) (freeAbCechDiff_add f p U)⟩⟩
    add := fun a b => ⟨(freeAbGroup _).add a.val b.val, by
      rcases a.property with ⟨za, hza⟩
      rcases b.property with ⟨zb, hzb⟩
      exact ⟨(freeAbGroup _).add za zb, by rw [freeAbCechDiff_add, hza, hzb]⟩⟩
    neg := fun a => ⟨(freeAbGroup _).neg a.val, by
      rcases a.property with ⟨za, hza⟩
      exact ⟨(freeAbGroup _).neg za, by
        rw [abHom_neg (freeAbGroup _) (freeAbGroup _) (freeAbCechDiff f p U) (freeAbCechDiff_add f p U), hza]⟩⟩
    add_assoc := fun a b c => Subtype.ext ((freeAbGroup _).add_assoc a.val b.val c.val)
    zero_add := fun a => Subtype.ext ((freeAbGroup _).zero_add a.val)
    add_comm := fun a b => Subtype.ext ((freeAbGroup _).add_comm a.val b.val)
    add_neg_cancel := fun a => Subtype.ext ((freeAbGroup _).add_neg_cancel a.val)
  }
  res_add := fun h a b => Subtype.ext (freeAbMap_add _ a.val b.val)

/-- Sectionwise-injective inclusion `im_pre(partial_p) -> Z_pre[N_p(f)]`. -/
private noncomputable def cechDiffImgIncl {C : SmallCat} {F G : Presheaf C}
    (f : PresheafHom F G) (p : Nat) :
    AbPresheafHom (cechDiffImgPSh f p) (freeAbPSh (cechNerve f p)) where
  toHom := {
    app := fun _ y => y.val
    nat := fun _ _ => rfl
  }
  app_add := fun _ _ _ => rfl

private theorem cechCoboundary_eval {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (A : AbPresheaf C) (p : Nat) (φ : PresheafHom (cechNerve f p) A.toPSh)
    (U : C.Obj) (x : (cechNerve f (p + 1)).sec U) :
    (cechCoboundary f A p φ).app U x =
    abFinSum (A.ab U) (fun i : Fin (p + 2) => abSign (A.ab U) i.val (φ.app U ((cechFace f p i).app U x))) := by
  unfold cechCoboundary
  have hev : ∀ {n : Nat} (g : Fin n → PresheafHom (cechNerve f (p + 1)) A.toPSh),
      (abFinSum (homAbGroup (cechNerve f (p + 1)) A) g).app U x =
      abFinSum (A.ab U) (fun i => (g i).app U x) := by
    intro n g
    unfold abFinSum
    have haux : ∀ k (hk : k ≤ n),
        (abFinSumAux (homAbGroup (cechNerve f (p + 1)) A) k n hk g).app U x =
        abFinSumAux (A.ab U) k n hk (fun i => (g i).app U x) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        change (A.ab U).add ((abFinSumAux (homAbGroup _ A) k n _ g).app U x) ((g ⟨k, hk⟩).app U x) = _
        rw [ih]; rfl
    exact haux n (Nat.le_refl n)
  rw [hev]
  congr 1; funext i
  unfold abSign
  split <;> rfl

private theorem freeAbLift_cechDiff {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (A : AbPresheaf C) (p : Nat) (φ : PresheafHom (cechNerve f p) A.toPSh)
    (U : C.Obj) (z : FreeAb ((cechNerve f (p + 1)).sec U)) :
    freeAbLift (A.ab U) (φ.app U) (freeAbCechDiff f p U z) =
    freeAbLift (A.ab U) ((cechCoboundary f A p φ).app U) z := by
  unfold freeAbCechDiff
  rw [abHom_finSum (freeAbGroup _) (A.ab U) (freeAbLift (A.ab U) (φ.app U)) (freeAbLift_add (A.ab U) (φ.app U))]
  have hterm : (fun i : Fin (p + 2) => freeAbLift (A.ab U) (φ.app U)
      (abSign (freeAbGroup _) i.val (freeAbMap ((cechFace f p i).app U) z))) =
      (fun i : Fin (p + 2) => abSign (A.ab U) i.val
        (freeAbLift (A.ab U) (fun x => φ.app U ((cechFace f p i).app U x)) z)) := by
    funext i
    rw [abHom_sign (freeAbGroup _) (A.ab U) (freeAbLift (A.ab U) (φ.app U)) (freeAbLift_add (A.ab U) (φ.app U)),
        freeAbLift_map]
  rw [hterm]
  clear hterm
  induction z using Quot.ind with | _ l =>
  induction l with
  | nil =>
    apply abFinSum_zero (A.ab U)
    intro i; exact abSign_zero (A.ab U) i.val
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    change abFinSum (A.ab U) (fun i => abSign (A.ab U) i.val
      ((A.ab U).add (abZsmul (A.ab U) c (φ.app U ((cechFace f p i).app U x)))
        (freeAbEvalRaw (A.ab U) (fun y => φ.app U ((cechFace f p i).app U y)) tl))) =
      (A.ab U).add (abZsmul (A.ab U) c ((cechCoboundary f A p φ).app U x))
        (freeAbEvalRaw (A.ab U) ((cechCoboundary f A p φ).app U) tl)
    have hsplit : (fun i : Fin (p + 2) => abSign (A.ab U) i.val
        ((A.ab U).add (abZsmul (A.ab U) c (φ.app U ((cechFace f p i).app U x)))
          (freeAbEvalRaw (A.ab U) (fun y => φ.app U ((cechFace f p i).app U y)) tl))) =
        (fun i : Fin (p + 2) => (A.ab U).add
          (abSign (A.ab U) i.val (abZsmul (A.ab U) c (φ.app U ((cechFace f p i).app U x))))
          (abSign (A.ab U) i.val (freeAbEvalRaw (A.ab U) (fun y => φ.app U ((cechFace f p i).app U y)) tl))) := by
      funext i; exact abSign_add (A.ab U) i.val _ _
    rw [hsplit, abFinSum_add]
    have hih : (abFinSum (A.ab U) fun i => abSign (A.ab U) i.val (freeAbEvalRaw (A.ab U) (fun y => φ.app U ((cechFace f p i).app U y)) tl)) =
        freeAbEvalRaw (A.ab U) ((cechCoboundary f A p φ).app U) tl := ih
    rw [hih]
    congr 1
    rw [cechCoboundary_eval]
    have hns : ∀ (n : Nat) (u : Fin (p + 2) → A.toPSh.sec U),
        abNsmul (A.ab U) n (abFinSum (A.ab U) u) = abFinSum (A.ab U) (fun i => abNsmul (A.ab U) n (u i)) := by
      intro n u; induction n with
      | zero => exact (abFinSum_zero (A.ab U) _ (fun _ => rfl)).symm
      | succ n ihn =>
        dsimp only [abNsmul]
        rw [ihn, ← abFinSum_add]
    have hzs : ∀ (u : Fin (p + 2) → A.toPSh.sec U),
        abZsmul (A.ab U) c (abFinSum (A.ab U) u) = abFinSum (A.ab U) (fun i => abZsmul (A.ab U) c (u i)) := by
      intro u
      cases c with
      | ofNat n => exact hns n u
      | negSucc n =>
        dsimp only [abZsmul]
        rw [hns (n + 1) u]
        exact abHom_finSum (A.ab U) (A.ab U) (A.ab U).neg (ab_neg_add (A.ab U)) _
    rw [hzs]
    congr 1; funext i
    exact abHom_zsmul (A.ab U) (A.ab U) (abSign (A.ab U) i.val) (abSign_add (A.ab U) i.val) c _

/-- Exactness of every horizontal row of `cechBicomplex f I` augmented by `homComplex G I`. -/
private theorem cech_rows_exact {C : SmallCat} (J : GrothTop C)
    {F G : Presheaf C} (f : PresheafHom F G) (hsurj : IsLocallySurjective J f)
    {P : AbPresheaf C} (I : InjectiveResolution J P) :
    HasExactRows (homComplex G I) (cechBicomplex f I) (cechAugmentation f I) := by
  intro q
  let A := I.res q
  have hsheaf : IsSheaf J A.toPSh := (I.inj q).1
  have hinj : ∀ (M N : AbPresheaf C) (ι : AbPresheafHom M N),
      (∀ U x y, ι.toHom.app U x = ι.toHom.app U y → x = y) →
      ∀ φ : AbPresheafHom M A,
        ∃ ψ : AbPresheafHom N A, ∀ U m, ψ.toHom.app U (ι.toHom.app U m) = φ.toHom.app U m :=
    (I.inj q).2
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of aug^q
    intro ψ hψ
    change PresheafHom G A.toPSh at ψ
    change preComp ψ (cechAug f) = (homAbGroup (cechNerve f 0) A).zero at hψ
    apply presheafHom_ext; intro U g
    change ψ.app U g = (A.ab U).zero
    apply hsheaf.1 U (imgSieve f g) (hsurj U g)
    intro V h ⟨x, hx⟩
    have hres0 : A.toPSh.res h (A.ab U).zero = (A.ab V).zero :=
      abHom_zero (A.ab U) (A.ab V) (A.toPSh.res h) (A.res_add h)
    rw [hres0, ← ψ.nat h g, ← hx]
    exact congrArg (fun (θ : PresheafHom (cechNerve f 0) A.toPSh) => θ.app V ⟨fun _ => x, fun _ _ => rfl⟩) hψ
  · -- Exactness at p = 0 (gluing along the sheaf A = I^q)
    intro φ hφ
    change PresheafHom (cechNerve f 0) A.toPSh at φ
    change cechCoboundary f A 0 φ = (homAbGroup (cechNerve f 1) A).zero at hφ
    have hphi_eq : ∀ U (x y : F.sec U), f.app U x = f.app U y →
        φ.app U ⟨fun _ => x, fun _ _ => rfl⟩ = φ.app U ⟨fun _ => y, fun _ _ => rfl⟩ := by
      intro U x y hxy
      let pair : (cechNerve f 1).sec U :=
        ⟨fun k => if k.val = 0 then x else y,
         fun i j => by
          dsimp only
          by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
          · rw [if_pos hi, if_pos hj]
          · rw [if_pos hi, if_neg hj, hxy]
          · rw [if_neg hi, if_pos hj, hxy]
          · rw [if_neg hi, if_neg hj]⟩
      have h0 := congrArg (fun (θ : PresheafHom (cechNerve f 1) A.toPSh) => θ.app U pair) hφ
      rw [cechCoboundary_eval] at h0
      unfold abFinSum abFinSumAux at h0
      dsimp only [abFinSumAux] at h0
      rw [(A.ab U).zero_add] at h0
      unfold abSign at h0
      rw [if_pos (by omega), if_neg (by omega)] at h0
      have hd0 : (cechFace f 0 ⟨0, by omega⟩).app U pair = ⟨fun _ => y, fun _ _ => rfl⟩ := by
        apply Subtype.ext; funext k
        have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hk0; rfl
      have hd1 : (cechFace f 0 ⟨1, by omega⟩).app U pair = ⟨fun _ => x, fun _ _ => rfl⟩ := by
        apply Subtype.ext; funext k
        have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hk0; rfl
      rw [hd0, hd1] at h0
      exact (ab_eq_of_sub_eq_zero (A.ab U) h0).symm
    have hex_glue : ∀ U (g : G.sec U),
        ∃ s : A.toPSh.sec U,
          ∀ V (h : C.Hom V U) (x : F.sec V), f.app V x = G.res h g →
            A.toPSh.res h s = φ.app V ⟨fun _ => x, fun _ _ => rfl⟩ := by
      intro U g
      let fam : ∀ V (h : C.Hom V U), (imgSieve f g).mem h → A.toPSh.sec V :=
        fun V _ hh => φ.app V ⟨fun _ => Classical.choose hh, fun _ _ => rfl⟩
      have hcomp : ∀ V W (h : C.Hom V U) (hh : (imgSieve f g).mem h) (k : C.Hom W V),
          A.toPSh.res k (fam V h hh) = fam W (C.comp k h) ((imgSieve f g).down_closed h k hh) := by
        intro V W h hh k
        dsimp only [fam]
        have hnat := φ.nat k ⟨fun _ => Classical.choose hh, fun _ _ => rfl⟩
        rw [← hnat]
        dsimp only [cechNerve]
        apply hphi_eq
        rw [f.nat, Classical.choose_spec hh, ← G.res_comp,
            Classical.choose_spec ((imgSieve f g).down_closed h k hh)]
      rcases hsheaf.2 U (imgSieve f g) (hsurj U g) fam hcomp with ⟨s, hs⟩
      refine ⟨s, fun V h x hx => ?_⟩
      have hmem : (imgSieve f g).mem h := ⟨x, hx⟩
      rw [hs V h hmem]
      dsimp only [fam]
      apply hphi_eq
      rw [Classical.choose_spec hmem, hx]
    let ψ : PresheafHom G A.toPSh := {
      app := fun U g => Classical.choose (hex_glue U g)
      nat := fun {U V} h g => by
        apply hsheaf.1 V (imgSieve f (G.res h g)) (hsurj V (G.res h g))
        intro W k ⟨x, hx⟩
        rw [Classical.choose_spec (hex_glue V (G.res h g)) W k x hx]
        rw [← A.toPSh.res_comp k h]
        have hx' : f.app W x = G.res (C.comp k h) g := by rw [G.res_comp, hx]
        exact (Classical.choose_spec (hex_glue U g) W (C.comp k h) x hx').symm
    }
    refine ⟨ψ, ?_⟩
    apply presheafHom_ext; intro U x
    dsimp only [cechAugmentation, preComp, cechAug, ψ]
    have hspec := Classical.choose_spec (hex_glue U (f.app U (x.val ⟨0, Nat.zero_lt_one⟩)))
      U (C.id U) (x.val ⟨0, Nat.zero_lt_one⟩) (by rw [G.res_id])
    rw [A.toPSh.res_id] at hspec
    rw [hspec]
    congr 1
    apply Subtype.ext; funext k
    have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rw [hk0]
  · -- Exactness at p + 1 (via injectivity of A = I^q on im_pre(partial_p) -> Z_pre[N_p(f)])
    intro p φ hφ
    change PresheafHom (cechNerve f (p + 1)) A.toPSh at φ
    change cechCoboundary f A (p + 1) φ = (homAbGroup (cechNerve f (p + 2)) A).zero at hφ
    have hwd : ∀ U (z1 z2 : FreeAb ((cechNerve f (p + 1)).sec U)),
        freeAbCechDiff f p U z1 = freeAbCechDiff f p U z2 →
        freeAbLift (A.ab U) (φ.app U) z1 = freeAbLift (A.ab U) (φ.app U) z2 := by
      intro U z1 z2 hz
      have hdiff0 : freeAbCechDiff f p U ((freeAbGroup _).add z1 ((freeAbGroup _).neg z2)) = (freeAbGroup _).zero := by
        rw [freeAbCechDiff_add, abHom_neg (freeAbGroup _) (freeAbGroup _) (freeAbCechDiff f p U) (freeAbCechDiff_add f p U),
            hz, (freeAbGroup _).add_neg_cancel]
      rcases freeAbCech_exact_succ f p U _ hdiff0 with ⟨w, hw⟩
      apply ab_eq_of_sub_eq_zero (A.ab U)
      rw [← abHom_neg (freeAbGroup _) (A.ab U) (freeAbLift (A.ab U) (φ.app U)) (freeAbLift_add (A.ab U) (φ.app U)),
          ← freeAbLift_add, ← hw, freeAbLift_cechDiff]
      have hφ0 : (cechCoboundary f A (p + 1) φ).app U = fun _ => (A.ab U).zero :=
        funext (fun x => congrArg (fun (θ : PresheafHom _ _) => θ.app U x) hφ)
      rw [hφ0, freeAbLift_zero]
    let φImg : AbPresheafHom (cechDiffImgPSh f p) A := {
      toHom := {
        app := fun U y => freeAbLift (A.ab U) (φ.app U) (Classical.choose y.property)
        nat := fun {U V} h y => by
          have hspecU := Classical.choose_spec y.property
          have hspecV := Classical.choose_spec ((cechDiffImgPSh f p).toPSh.res h y).property
          have hchoose : freeAbCechDiff f p V (Classical.choose ((cechDiffImgPSh f p).toPSh.res h y).property) =
              freeAbCechDiff f p V (freeAbMap ((cechNerve f (p + 1)).res h) (Classical.choose y.property)) := by
            rw [hspecV, freeAbCechDiff_nat, hspecU]; rfl
          rw [hwd V _ _ hchoose, freeAbLift_map]
          rw [freeAbLift_comp (A.ab U) (A.ab V) (φ.app U) (A.toPSh.res h) (A.res_add h)]
          apply freeAbLift_ext
          intro x; exact φ.nat h x
      }
      app_add := fun U a b => by
        change freeAbLift (A.ab U) (φ.app U) (Classical.choose (((cechDiffImgPSh f p).ab U).add a b).property) =
          (A.ab U).add (freeAbLift (A.ab U) (φ.app U) (Classical.choose a.property))
            (freeAbLift (A.ab U) (φ.app U) (Classical.choose b.property))
        have hsum : freeAbCechDiff f p U (Classical.choose (((cechDiffImgPSh f p).ab U).add a b).property) =
            freeAbCechDiff f p U ((freeAbGroup _).add (Classical.choose a.property) (Classical.choose b.property)) := by
          rw [Classical.choose_spec (((cechDiffImgPSh f p).ab U).add a b).property,
              freeAbCechDiff_add, Classical.choose_spec a.property, Classical.choose_spec b.property]
          rfl
        rw [hwd U _ _ hsum, freeAbLift_add]
    }
    rcases hinj (cechDiffImgPSh f p) (freeAbPSh (cechNerve f p)) (cechDiffImgIncl f p)
        (fun _ _ _ h => Subtype.ext h) φImg with ⟨Ψ, hΨ⟩
    let ψ : PresheafHom (cechNerve f p) A.toPSh := {
      app := fun U x => Ψ.toHom.app U (Quot.mk freeAbRel [(1, x)])
      nat := fun {U V} h x => by
        have hnat := Ψ.toHom.nat h (Quot.mk freeAbRel [(1, x)])
        dsimp only [freeAbPSh] at hnat
        rw [freeAbMap_single] at hnat
        exact hnat
    }
    refine ⟨ψ, ?_⟩
    apply presheafHom_ext; intro U x
    change (cechCoboundary f A p ψ).app U x = φ.app U x
    have hΨlift : ∀ z : FreeAb ((cechNerve f p).sec U),
        Ψ.toHom.app U z = freeAbLift (A.ab U) (ψ.app U) z := by
      intro z
      have hcomp := freeAbLift_comp (freeAbGroup ((cechNerve f p).sec U)) (A.ab U)
        (fun y : (cechNerve f p).sec U => (Quot.mk freeAbRel [(1, y)] : FreeAb ((cechNerve f p).sec U)))
        (Ψ.toHom.app U) (Ψ.app_add U) z
      rw [freeAbLift_id] at hcomp
      exact hcomp
    let gx : FreeAb ((cechNerve f (p + 1)).sec U) := Quot.mk freeAbRel [(1, x)]
    have h1 : (cechCoboundary f A p ψ).app U x =
        freeAbLift (A.ab U) ((cechCoboundary f A p ψ).app U) gx :=
      (freeAbLift_single (A.ab U) _ x).symm
    rw [h1, ← freeAbLift_cechDiff, ← hΨlift]
    let m : (cechDiffImgPSh f p).toPSh.sec U :=
      ⟨freeAbCechDiff f p U gx, ⟨gx, rfl⟩⟩
    have hm := hΨ U m
    dsimp only [cechDiffImgIncl, φImg] at hm
    rw [hm]
    have hch := hwd U (Classical.choose m.property) gx (Classical.choose_spec m.property)
    rw [hch, freeAbLift_single]

-- ============================================================================
-- 5. Part 4: Concrete Non-Globally-Split Effective Epimorphism on `twoPtCat`
-- ============================================================================

/-- Non-empty intersection Grothendieck topology on `twoPtCat` (modeling `S^1 = U_0 u U_1`
    with `empty` representing the two-component intersection `U_0 n U_1`). -/
private def circleCoverTop : GrothTop twoPtCat where
  Cov := fun U S =>
    match U with
    | TwoPtOpen.empty => S.mem (twoPtCat.id TwoPtOpen.empty)
    | TwoPtOpen.pt0 => S.mem (twoPtCat.id TwoPtOpen.pt0)
    | TwoPtOpen.pt1 => S.mem (twoPtCat.id TwoPtOpen.pt1)
    | TwoPtOpen.whole => S.mem (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.pt0 TwoPtOpen.whole) ∧
                         S.mem (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.pt1 TwoPtOpen.whole)
  max_cov := fun U => by cases U <;> trivial
  stab := fun {U V} S h hS => by
    cases U <;> cases V
    · exact hS
    · exact False.elim h.down
    · exact False.elim h.down
    · exact False.elim h.down
    · exact S.down_closed (twoPtCat.id TwoPtOpen.pt0) (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.empty TwoPtOpen.pt0) hS
    · exact hS
    · exact False.elim h.down
    · exact False.elim h.down
    · exact S.down_closed (twoPtCat.id TwoPtOpen.pt1) (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.empty TwoPtOpen.pt1) hS
    · exact False.elim h.down
    · exact hS
    · exact False.elim h.down
    · exact S.down_closed (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.pt0 TwoPtOpen.whole)
        (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.empty TwoPtOpen.pt0) hS.1
    · exact hS.1
    · exact hS.2
    · exact hS
  trans := fun {U} S T hS hT => by
    cases U with
    | empty => exact hT (twoPtCat.id TwoPtOpen.empty) hS
    | pt0 => exact hT (twoPtCat.id TwoPtOpen.pt0) hS
    | pt1 => exact hT (twoPtCat.id TwoPtOpen.pt1) hS
    | whole =>
      exact ⟨hT (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.pt0 TwoPtOpen.whole) hS.1,
             hT (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.pt1 TwoPtOpen.whole) hS.2⟩

/-- Carrier of the Mobius double-cover sheaf on `twoPtCat`. -/
private def mobiusSec : TwoPtOpen → Type
  | TwoPtOpen.empty => Bool × Bool
  | TwoPtOpen.pt0 => Bool
  | TwoPtOpen.pt1 => Bool
  | TwoPtOpen.whole => PEmpty

/-- Mobius double-cover sheaf `F` on `(twoPtCat, circleCoverTop)`. -/
private def mobiusSheaf : Presheaf twoPtCat where
  sec := mobiusSec
  res := fun {U V} h x =>
    match U, V with
    | TwoPtOpen.empty, TwoPtOpen.empty => x
    | TwoPtOpen.pt0, TwoPtOpen.empty => (x, x)
    | TwoPtOpen.pt0, TwoPtOpen.pt0 => x
    | TwoPtOpen.pt1, TwoPtOpen.empty => (x, !x)
    | TwoPtOpen.pt1, TwoPtOpen.pt1 => x
    | TwoPtOpen.whole, _ => PEmpty.elim x
    | TwoPtOpen.empty, TwoPtOpen.pt0 => False.elim h.down
    | TwoPtOpen.empty, TwoPtOpen.pt1 => False.elim h.down
    | TwoPtOpen.empty, TwoPtOpen.whole => False.elim h.down
    | TwoPtOpen.pt0, TwoPtOpen.pt1 => False.elim h.down
    | TwoPtOpen.pt0, TwoPtOpen.whole => False.elim h.down
    | TwoPtOpen.pt1, TwoPtOpen.pt0 => False.elim h.down
    | TwoPtOpen.pt1, TwoPtOpen.whole => False.elim h.down
  res_id := fun U x => by cases U <;> first | rfl | exact PEmpty.elim x
  res_comp := fun {U V W} g h x => by
    cases U <;> cases V <;> cases W <;>
      first | rfl | exact PEmpty.elim x | exact False.elim g.down | exact False.elim h.down

/-- Terminal sheaf `1` on `twoPtCat`. -/
private def termSheaf : Presheaf twoPtCat where
  sec := fun _ => Unit
  res := fun _ _ => ()
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl

/-- Unique morphism `f : mobiusSheaf -> termSheaf`. -/
private def mobiusToTerm : PresheafHom mobiusSheaf termSheaf where
  app := fun _ _ => ()
  nat := fun _ _ => rfl

private theorem mobiusSheaf_isSheaf : IsSheaf circleCoverTop mobiusSheaf := by
  constructor
  · intro U S hS x y hxy
    cases U with
    | empty => exact hxy TwoPtOpen.empty (twoPtCat.id TwoPtOpen.empty) hS
    | pt0 => exact hxy TwoPtOpen.pt0 (twoPtCat.id TwoPtOpen.pt0) hS
    | pt1 => exact hxy TwoPtOpen.pt1 (twoPtCat.id TwoPtOpen.pt1) hS
    | whole => exact PEmpty.elim x
  · intro U S hS fam hcomp
    cases U with
    | empty =>
      refine ⟨fam TwoPtOpen.empty (twoPtCat.id TwoPtOpen.empty) hS, fun V h hh => ?_⟩
      cases V
      · exact hcomp TwoPtOpen.empty TwoPtOpen.empty (twoPtCat.id TwoPtOpen.empty) hS h
      · exact False.elim h.down
      · exact False.elim h.down
      · exact False.elim h.down
    | pt0 =>
      refine ⟨fam TwoPtOpen.pt0 (twoPtCat.id TwoPtOpen.pt0) hS, fun V h hh => ?_⟩
      cases V
      · exact hcomp TwoPtOpen.pt0 TwoPtOpen.empty (twoPtCat.id TwoPtOpen.pt0) hS h
      · exact hcomp TwoPtOpen.pt0 TwoPtOpen.pt0 (twoPtCat.id TwoPtOpen.pt0) hS h
      · exact False.elim h.down
      · exact False.elim h.down
    | pt1 =>
      refine ⟨fam TwoPtOpen.pt1 (twoPtCat.id TwoPtOpen.pt1) hS, fun V h hh => ?_⟩
      cases V
      · exact hcomp TwoPtOpen.pt1 TwoPtOpen.empty (twoPtCat.id TwoPtOpen.pt1) hS h
      · exact False.elim h.down
      · exact hcomp TwoPtOpen.pt1 TwoPtOpen.pt1 (twoPtCat.id TwoPtOpen.pt1) hS h
      · exact False.elim h.down
    | whole =>
      have h0 := hcomp TwoPtOpen.pt0 TwoPtOpen.empty
        (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.pt0 TwoPtOpen.whole) hS.1
        (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.empty TwoPtOpen.pt0)
      have h1 := hcomp TwoPtOpen.pt1 TwoPtOpen.empty
        (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.pt1 TwoPtOpen.whole) hS.2
        (⟨trivial⟩ : twoPtCat.Hom TwoPtOpen.empty TwoPtOpen.pt1)
      have heq : (fam TwoPtOpen.pt0 ⟨trivial⟩ hS.1, fam TwoPtOpen.pt0 ⟨trivial⟩ hS.1) =
                 (fam TwoPtOpen.pt1 ⟨trivial⟩ hS.2, !(fam TwoPtOpen.pt1 ⟨trivial⟩ hS.2)) :=
        Eq.trans h0 h1.symm
      cases hb0 : fam TwoPtOpen.pt0 ⟨trivial⟩ hS.1 <;> cases hb1 : fam TwoPtOpen.pt1 ⟨trivial⟩ hS.2 <;>
        rw [hb0, hb1] at heq <;> cases heq

private theorem termSheaf_isSheaf : IsSheaf circleCoverTop termSheaf :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨(), fun _ _ _ => rfl⟩⟩

private theorem mobiusToTerm_locallySurj : IsLocallySurjective circleCoverTop mobiusToTerm := by
  intro U _
  cases U with
  | empty => exact ⟨(false, false), rfl⟩
  | pt0 => exact ⟨false, rfl⟩
  | pt1 => exact ⟨false, rfl⟩
  | whole => exact ⟨⟨false, rfl⟩, ⟨false, rfl⟩⟩

private theorem mobiusToTerm_not_split :
    ¬ (∃ s : PresheafHom termSheaf mobiusSheaf, ∀ U g, mobiusToTerm.app U (s.app U g) = g) := by
  rintro ⟨s, _⟩
  exact PEmpty.elim (s.app TwoPtOpen.whole ())

-- ============================================================================
-- 6. Master Assembly
-- ============================================================================

theorem main_proof :
    (∀ {C : SmallCat} (J : GrothTop C) {F G : Presheaf C} (f : PresheafHom F G),
      IsLocallySurjective J f →
      (∀ (p : Nat) (i : Fin (p + 3)) (j : Fin (p + 2)) (hij : i.val ≤ j.val),
        preComp (cechFace f p j) (cechFace f (p + 1) i) =
        preComp (cechFace f p ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩)
          (cechFace f (p + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) ∧
      (∀ U z, freeAbCechAug f U (freeAbCechDiff f 0 U z) = (freeAbGroup (G.sec U)).zero) ∧
      (∀ p U z, freeAbCechDiff f p U (freeAbCechDiff f (p + 1) U z) =
        (freeAbGroup ((cechNerve f p).sec U)).zero) ∧
      (∀ U (z : FreeAb (G.sec U)),
        ∃ S : Sieve C U, J.Cov U S ∧
          ∀ V (h : C.Hom V U), S.mem h →
            ∃ w : FreeAb ((cechNerve f 0).sec V),
              freeAbCechAug f V w = freeAbMap (G.res h) z) ∧
      (∀ U (z : FreeAb ((cechNerve f 0).sec U)),
        freeAbCechAug f U z = (freeAbGroup (G.sec U)).zero →
        ∃ S : Sieve C U, J.Cov U S ∧
          ∀ V (h : C.Hom V U), S.mem h →
            ∃ w : FreeAb ((cechNerve f 1).sec V),
              freeAbCechDiff f 0 V w = freeAbMap ((cechNerve f 0).res h) z) ∧
      (∀ (p : Nat) U (z : FreeAb ((cechNerve f (p + 1)).sec U)),
        freeAbCechDiff f p U z = (freeAbGroup ((cechNerve f p).sec U)).zero →
        ∃ S : Sieve C U, J.Cov U S ∧
          ∀ V (h : C.Hom V U), S.mem h →
            ∃ w : FreeAb ((cechNerve f (p + 2)).sec V),
              freeAbCechDiff f (p + 1) V w = freeAbMap ((cechNerve f (p + 1)).res h) z)) ∧
    (∀ (A : CochainComplex) (K : FirstQuadBicomplex) (α : BicomplexAugmentation A K),
      HasExactRows A K α → IsQuasiIso (augToTotal A K α)) ∧
    (∀ {C : SmallCat} (J : GrothTop C) {F G : Presheaf C} (f : PresheafHom F G)
        {P : AbPresheaf C} (I : InjectiveResolution J P),
      IsLocallySurjective J f →
      HasExactRows (homComplex G I) (cechBicomplex f I) (cechAugmentation f I) ∧
      IsQuasiIso (augToTotal (homComplex G I) (cechBicomplex f I) (cechAugmentation f I))) ∧
    (∃ (J : GrothTop twoPtCat) (F G : Presheaf twoPtCat) (f : PresheafHom F G),
      IsSheaf J F ∧ IsSheaf J G ∧ IsLocallySurjective J f ∧
      ¬ (∃ s : PresheafHom G F, ∀ U g, f.app U (s.app U g) = g) ∧
      ∀ {P : AbPresheaf twoPtCat} (I : InjectiveResolution J P),
        IsQuasiIso (augToTotal (homComplex G I) (cechBicomplex f I) (cechAugmentation f I))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C J F G f hsurj
    refine ⟨cechFace_simplicial f, freeAbCechAug_diff f, freeAbCechDiff_sq f,
      freeAbCech_local_surj J f hsurj, ?_, ?_⟩
    · intro U z hz
      rcases freeAbCech_exact_zero f U z hz with ⟨w, hw⟩
      refine ⟨maxSieve C U, J.max_cov U, fun V h _ => ⟨freeAbMap ((cechNerve f 1).res h) w, ?_⟩⟩
      rw [freeAbCechDiff_nat, hw]
    · intro p U z hz
      rcases freeAbCech_exact_succ f p U z hz with ⟨w, hw⟩
      refine ⟨maxSieve C U, J.max_cov U, fun V h _ => ⟨freeAbMap ((cechNerve f (p + 2)).res h) w, ?_⟩⟩
      rw [freeAbCechDiff_nat, hw]
  · exact acyclic_rows_quasi_iso
  · intro C J F G f P I hsurj
    have hex := cech_rows_exact J f hsurj I
    exact ⟨hex, acyclic_rows_quasi_iso _ _ _ hex⟩
  · exact ⟨circleCoverTop, mobiusSheaf, termSheaf, mobiusToTerm,
      mobiusSheaf_isSheaf, termSheaf_isSheaf, mobiusToTerm_locallySurj, mobiusToTerm_not_split,
      fun I => acyclic_rows_quasi_iso _ _ _ (cech_rows_exact circleCoverTop mobiusToTerm mobiusToTerm_locallySurj I)⟩

end OMA.P_mo_120251

theorem OMA.solution : type_of% @OMA.S_mo_120251.main :=
  OMA.P_mo_120251.main_proof
