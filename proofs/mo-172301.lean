import OMAStatements.S_mo_172301
import Mathlib.Init

/-!
# Proof for mo-172301: Topological quotient Hopf-algebras and change-of-rings

Complete constructive proof (zero `Classical.choice`) of the main theorem:
1. Quotient Hopf algebra `H // B \cong Z[Q]` (`ker pi_* = H B_+`) and cotensor
   primitive reconstruction (`H \square_{H // B} Z = B`).
2. All-degree cobar differential `d^2 = 0`, explicit additive chain maps
   `Phi : C^*(G, Coind_N^G(M)) -> C^*(N, M)` and `Psi : C^*(N, M) -> C^*(G, Coind_N^G(M))`
   with `Phi \circ Psi = id`, and explicit prism chain homotopy `h` satisfying
   `h d + d h = Psi \circ Phi - id` in every degree `n >= 0`.
3. Non-degenerate witness on the non-split extension `1 -> Z/2Z -> Z/4Z -> Z/2Z -> 1`.
-/

namespace OMA.P_mo_172301

open OMA.S_mo_172301

/-! ### Section 0: Basic abelian group, group, and extensionality lemmas -/

private theorem coindElem_ext {N G Q : GroupData} {S : ShortExactGrp N G Q} {M : LeftMod N}
    {u v : CoindElem S M} (h : ∀ g, u.toFun g = v.toFun g) : u = v := by
  cases u; cases v; congr 1; exact funext h

private theorem cobarChain_ext {G : GroupData} {M : LeftMod G} {n : Nat}
    {f₁ f₂ : CobarChain G M n} (h : ∀ xs, f₁.toFun xs = f₂.toFun xs) : f₁ = f₂ := by
  cases f₁; cases f₂; congr 1; exact funext h

private theorem ab_add_right_neg (A : AbGrp) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGrp) (a : A.carrier) :
    A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.add (A.neg (A.neg a)) A.zero := by
    rw [A.add_left_neg]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h1
  exact h1.symm

private theorem ab_neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hsum : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 : A.add (A.add (A.neg a) (A.neg b)) (A.add (A.add a b) (A.neg (A.add a b))) =
      A.add A.zero (A.neg (A.add a b)) := by
    rw [← A.add_assoc, hsum]
  rw [ab_add_right_neg, A.add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_add_add_add_comm (A : AbGrp) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem grp_inv_one (G : GroupData) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rw [G.mul_one] at h
  exact h

private theorem grp_inv_inv (G : GroupData) (a : G.carrier) :
    G.inv (G.inv a) = a := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one := by
    rw [G.mul_left_inv]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  exact h1.symm

private theorem grp_inv_mul (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) =
      G.mul G.one (G.inv (G.mul a b)) := by
    rw [← G.mul_assoc, h]
  rw [G.mul_right_inv, G.mul_one, G.one_mul] at h2
  exact h2.symm

private theorem grp_mul_left_cancel (G : GroupData) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h2 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) (G.mul a c) :=
    congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h2
  exact h2

/-! ### Section 1: Quotient Hopf algebra and cotensor primitive reconstruction -/

private theorem int_add_neg_cancel_left (a b : Int) : a + (-a + b) = b := by
  rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]

private theorem coeff_piPush_hbPlusElem {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (decQ : ∀ a b : Q.carrier, Decidable (a = b)) :
    ∀ (terms : List (G.carrier × N.carrier × Int)) (q : Q.carrier),
      coeff decQ (piPush S (hbPlusElem S terms)) q = 0
  | [], _ => rfl
  | (g, n, c) :: rest, q => by
      have hpi : S.pi (G.mul g (S.iota n)) = S.pi g := by
        have hker : S.pi (S.iota n) = Q.one := (S.exact_ker (S.iota n)).mpr ⟨n, rfl⟩
        rw [S.pi_mul, hker, Q.mul_one]
      dsimp only [hbPlusElem, piPush, List.map, coeff]
      cases h1 : decQ (S.pi (G.mul g (S.iota n))) q with
      | isTrue heq =>
          cases h2 : decQ (S.pi g) q with
          | isTrue _ =>
              rw [int_add_neg_cancel_left]
              exact coeff_piPush_hbPlusElem S decQ rest q
          | isFalse hne =>
              rw [hpi] at heq
              exact False.elim (hne heq)
      | isFalse hne =>
          cases h2 : decQ (S.pi g) q with
          | isTrue heq =>
              rw [hpi] at hne
              exact False.elim (hne heq)
          | isFalse _ =>
              exact coeff_piPush_hbPlusElem S decQ rest q

private def memDec {α : Type} (dec : ∀ a b : α, Decidable (a = b)) (x : α) : List α → Bool
  | [] => false
  | a :: rest =>
      match dec a x with
      | isTrue _ => true
      | isFalse _ => memDec dec x rest

private def dedup {α : Type} (dec : ∀ a b : α, Decidable (a = b)) : List α → List α
  | [] => []
  | a :: rest =>
      match memDec dec a rest with
      | true => dedup dec rest
      | false => a :: dedup dec rest

private def filterSum {α : Type} (P : α → Bool) : List (α × Int) → Int
  | [] => 0
  | (a, c) :: rest =>
      (match P a with | true => c | false => 0) + filterSum P rest

private def sumCoeffOver {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (xs : List (α × Int)) (P : α → Bool) : List α → Int
  | [] => 0
  | a :: rest =>
      (match P a with | true => coeff dec xs a | false => 0) + sumCoeffOver dec xs P rest

private theorem memDec_dedup {α : Type} (dec : ∀ a b : α, Decidable (a = b)) (x : α) :
    ∀ l : List α, memDec dec x (dedup dec l) = memDec dec x l
  | [] => rfl
  | a :: rest => by
      dsimp only [dedup]
      cases hmem : memDec dec a rest
      · dsimp only [memDec]
        cases dec a x with
        | isTrue _ => rfl
        | isFalse _ => exact memDec_dedup dec x rest
      · dsimp only [memDec]
        cases dec a x with
        | isTrue hax =>
            subst hax
            exact Eq.trans (memDec_dedup dec a rest) hmem
        | isFalse _ => exact memDec_dedup dec x rest

private theorem memDec_append_left {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (x : α) : ∀ (l₁ l₂ : List α), memDec dec x l₁ = true → memDec dec x (l₁ ++ l₂) = true
  | [], _, h => Bool.noConfusion h
  | a :: rest, l₂, h => by
      dsimp only [List.cons_append, memDec]
      dsimp only [memDec] at h
      cases hax : dec a x with
      | isTrue _ => rfl
      | isFalse _ =>
          rw [hax] at h
          exact memDec_append_left dec x rest l₂ h

private theorem memDec_append_right {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (x : α) : ∀ (l₁ l₂ : List α), memDec dec x l₂ = true → memDec dec x (l₁ ++ l₂) = true
  | [], _, h => h
  | a :: rest, l₂, h => by
      dsimp only [List.cons_append, memDec]
      cases dec a x with
      | isTrue _ => rfl
      | isFalse _ => exact memDec_append_right dec x rest l₂ h

private theorem memDec_self {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (a : α) (rest : List α) : memDec dec a (a :: rest) = true := by
  dsimp only [memDec]
  cases dec a a with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h rfl)

private theorem memDec_cons_of_mem {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (a x : α) (rest : List α) (h : memDec dec x rest = true) :
    memDec dec x (a :: rest) = true := by
  dsimp only [memDec]
  cases dec a x with
  | isTrue _ => rfl
  | isFalse _ => exact h

private def NodupDec {α : Type} (dec : ∀ a b : α, Decidable (a = b)) : List α → Prop
  | [] => True
  | a :: rest => memDec dec a rest = false ∧ NodupDec dec rest

private theorem nodupDec_dedup {α : Type} (dec : ∀ a b : α, Decidable (a = b)) :
    ∀ l : List α, NodupDec dec (dedup dec l)
  | [] => trivial
  | a :: rest => by
      dsimp only [dedup]
      cases hmem : memDec dec a rest
      · refine ⟨?_, nodupDec_dedup dec rest⟩
        rw [memDec_dedup dec a rest, hmem]
      · exact nodupDec_dedup dec rest

private theorem sumCoeffOver_nil {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (P : α → Bool) : ∀ keys : List α, sumCoeffOver dec [] P keys = 0
  | [] => rfl
  | a :: rest => by
      dsimp only [sumCoeffOver, coeff]
      cases P a <;> (rw [Int.zero_add]; exact sumCoeffOver_nil dec P rest)

private theorem sumCoeffOver_cons_absent {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (a : α) (c : Int) (rest : List (α × Int)) (P : α → Bool) :
    ∀ keys : List α, memDec dec a keys = false →
      sumCoeffOver dec ((a, c) :: rest) P keys = sumCoeffOver dec rest P keys
  | [], _ => rfl
  | k :: ks, hmem => by
      dsimp only [memDec] at hmem
      dsimp only [sumCoeffOver, coeff]
      cases hka : dec k a with
      | isTrue heq =>
          rw [hka] at hmem
          exact Bool.noConfusion hmem
      | isFalse hne =>
          rw [hka] at hmem
          cases hak : dec a k with
          | isTrue heq => exact False.elim (hne heq.symm)
          | isFalse _ =>
              rw [sumCoeffOver_cons_absent dec a c rest P ks hmem]

private theorem sumCoeffOver_cons_mem {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (a : α) (c : Int) (rest : List (α × Int)) (P : α → Bool) :
    ∀ keys : List α, NodupDec dec keys → memDec dec a keys = true →
      sumCoeffOver dec ((a, c) :: rest) P keys =
        (match P a with | true => c | false => 0) + sumCoeffOver dec rest P keys
  | [], _, hmem => Bool.noConfusion hmem
  | k :: ks, ⟨hnotmem, hnodup⟩, hmem => by
      dsimp only [memDec] at hmem
      dsimp only [sumCoeffOver, coeff]
      cases hka : dec k a with
      | isTrue heq =>
          subst heq
          cases hkk : dec k k with
          | isFalse hne => exact False.elim (hne rfl)
          | isTrue _ =>
              rw [sumCoeffOver_cons_absent dec k c rest P ks hnotmem]
              cases P k
              · rw [Int.zero_add, Int.zero_add]
              · rw [Int.add_assoc]
      | isFalse hne =>
          rw [hka] at hmem
          cases hak : dec a k with
          | isTrue heq => exact False.elim (hne heq.symm)
          | isFalse _ =>
              rw [sumCoeffOver_cons_mem dec a c rest P ks hnodup hmem]
              rw [← Int.add_assoc,
                Int.add_comm (match P k with | true => coeff dec rest k | false => 0),
                Int.add_assoc]

private theorem filterSum_eq_sumCoeffOver {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (P : α → Bool) (keys : List α) (hnodup : NodupDec dec keys) :
    ∀ xs : List (α × Int), (∀ a, memDec dec a (xs.map Prod.fst) = true → memDec dec a keys = true) →
      filterSum P xs = sumCoeffOver dec xs P keys
  | [], _ => (sumCoeffOver_nil dec P keys).symm
  | (a, c) :: rest, hsub => by
      dsimp only [filterSum]
      have ha : memDec dec a keys = true := hsub a (memDec_self dec a (rest.map Prod.fst))
      rw [sumCoeffOver_cons_mem dec a c rest P keys hnodup ha]
      have hrest : ∀ x, memDec dec x (rest.map Prod.fst) = true → memDec dec x keys = true :=
        fun x hx => hsub x (memDec_cons_of_mem dec a x (rest.map Prod.fst) hx)
      rw [filterSum_eq_sumCoeffOver dec P keys hnodup rest hrest]

private theorem sumCoeffOver_congr {α : Type} (dec : ∀ a b : α, Decidable (a = b))
    (xs ys : List (α × Int)) (P : α → Bool)
    (heq : ∀ a, coeff dec xs a = coeff dec ys a) :
    ∀ keys : List α, sumCoeffOver dec xs P keys = sumCoeffOver dec ys P keys
  | [] => rfl
  | k :: ks => by
      dsimp only [sumCoeffOver]
      rw [heq k, sumCoeffOver_congr dec xs ys P heq ks]

private theorem coeff_piPush_eq_filterSum {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (decQ : ∀ a b : Q.carrier, Decidable (a = b)) (q : Q.carrier) :
    ∀ xs : List (G.carrier × Int),
      coeff decQ (piPush S xs) q =
        filterSum (fun g => match decQ (S.pi g) q with | isTrue _ => true | isFalse _ => false) xs
  | [] => rfl
  | (g, c) :: rest => by
      dsimp only [piPush, List.map, coeff, filterSum]
      have ih := coeff_piPush_eq_filterSum S decQ q rest
      dsimp only [piPush] at ih
      cases decQ (S.pi g) q with
      | isTrue _ =>
          dsimp only
          rw [ih]
      | isFalse _ =>
          dsimp only
          rw [Int.zero_add, ih]

private theorem coeff_eq_imp_piPush_eq {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (decG : ∀ a b : G.carrier, Decidable (a = b))
    (decQ : ∀ a b : Q.carrier, Decidable (a = b))
    (xs ys : List (G.carrier × Int))
    (heq : ∀ g, coeff decG xs g = coeff decG ys g) (q : Q.carrier) :
    coeff decQ (piPush S xs) q = coeff decQ (piPush S ys) q := by
  let keys := dedup decG (xs.map Prod.fst ++ ys.map Prod.fst)
  let P : G.carrier → Bool := fun g =>
    match decQ (S.pi g) q with | isTrue _ => true | isFalse _ => false
  have hnodup : NodupDec decG keys := nodupDec_dedup decG _
  have hsubX : ∀ a, memDec decG a (xs.map Prod.fst) = true → memDec decG a keys = true := by
    intro a ha
    rw [memDec_dedup decG a]
    exact memDec_append_left decG a (xs.map Prod.fst) (ys.map Prod.fst) ha
  have hsubY : ∀ a, memDec decG a (ys.map Prod.fst) = true → memDec decG a keys = true := by
    intro a ha
    rw [memDec_dedup decG a]
    exact memDec_append_right decG a (xs.map Prod.fst) (ys.map Prod.fst) ha
  rw [coeff_piPush_eq_filterSum S decQ q xs, coeff_piPush_eq_filterSum S decQ q ys,
    filterSum_eq_sumCoeffOver decG P keys hnodup xs hsubX,
    filterSum_eq_sumCoeffOver decG P keys hnodup ys hsubY]
  exact sumCoeffOver_congr decG xs ys P heq keys

private def hbSplitTerms {N G Q : GroupData} (S : ShortExactGrp N G Q) :
    List (G.carrier × Int) → List (G.carrier × N.carrier × Int)
  | [] => []
  | (g, c) :: rest => (S.sec (S.pi g), (S.kernSplit g).val, c) :: hbSplitTerms S rest

private def secPiPush {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (xs : List (G.carrier × Int)) : List (G.carrier × Int) :=
  xs.map (fun p => (S.sec (S.pi p.1), p.2))

private theorem coeff_hbSplitTerms {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (decG : ∀ a b : G.carrier, Decidable (a = b)) :
    ∀ (xs : List (G.carrier × Int)) (x : G.carrier),
      coeff decG (hbPlusElem S (hbSplitTerms S xs)) x =
        coeff decG xs x + -(coeff decG (secPiPush S xs) x)
  | [], _ => rfl
  | (g, c) :: rest, x => by
      dsimp only [hbSplitTerms, hbPlusElem, secPiPush, List.map, coeff]
      rw [(S.kernSplit g).property]
      have ih := coeff_hbSplitTerms S decG rest x
      dsimp only [secPiPush] at ih
      rw [ih]
      cases decG g x with
      | isFalse _ =>
          cases decG (S.sec (S.pi g)) x with
          | isFalse _ => rfl
          | isTrue _ =>
              rw [Int.neg_add, Int.add_comm (-c), Int.add_assoc,
                Int.add_comm (-(coeff decG (List.map (fun p => (S.sec (S.pi p.fst), p.snd)) rest) x)) (-c),
                ← Int.add_assoc]
      | isTrue _ =>
          cases decG (S.sec (S.pi g)) x with
          | isFalse _ =>
              dsimp only
              rw [Int.add_assoc]
          | isTrue _ =>
              dsimp only
              let A := coeff decG rest x
              let B := coeff decG (List.map (fun p => (S.sec (S.pi p.fst), p.snd)) rest) x
              show c + (-c + (A + -B)) = (c + A) + -(c + B)
              rw [Int.neg_add, Int.add_assoc c A (-c + -B), ← Int.add_assoc (-c) A (-B),
                Int.add_comm (-c) A, Int.add_assoc A (-c) (-B)]

private theorem coeff_secPiPush_eq {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (decG : ∀ a b : G.carrier, Decidable (a = b))
    (decQ : ∀ a b : Q.carrier, Decidable (a = b))
    (x : G.carrier) (hx : S.sec (S.pi x) = x) :
    ∀ xs : List (G.carrier × Int),
      coeff decG (secPiPush S xs) x = coeff decQ (piPush S xs) (S.pi x)
  | [] => rfl
  | (g, c) :: rest => by
      dsimp only [secPiPush, piPush, List.map, coeff]
      have ih := coeff_secPiPush_eq S decG decQ x hx rest
      dsimp only [secPiPush, piPush] at ih
      cases h1 : decG (S.sec (S.pi g)) x with
      | isTrue heq =>
          cases h2 : decQ (S.pi g) (S.pi x) with
          | isTrue _ =>
              rw [ih]
          | isFalse hne =>
              have hpi : S.pi g = S.pi x := by
                have := congrArg S.pi heq
                rw [S.pi_sec] at this
                exact this
              exact False.elim (hne hpi)
      | isFalse hne =>
          cases h2 : decQ (S.pi g) (S.pi x) with
          | isTrue hpi =>
              have heq : S.sec (S.pi g) = x := by rw [hpi, hx]
              exact False.elim (hne heq)
          | isFalse _ =>
              exact ih

private theorem coeff_secPiPush_ne {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (decG : ∀ a b : G.carrier, Decidable (a = b))
    (x : G.carrier) (hx : S.sec (S.pi x) ≠ x) :
    ∀ xs : List (G.carrier × Int), coeff decG (secPiPush S xs) x = 0
  | [] => rfl
  | (g, c) :: rest => by
      dsimp only [secPiPush, List.map, coeff]
      cases h1 : decG (S.sec (S.pi g)) x with
      | isTrue heq =>
          have hpi : S.pi g = S.pi x := by
            have := congrArg S.pi heq
            rw [S.pi_sec] at this
            exact this
          rw [hpi] at heq
          exact False.elim (hx heq)
      | isFalse _ =>
          exact coeff_secPiPush_ne S decG x hx rest

private theorem part1_quotient_and_cotensor :
    ∀ (N G Q : GroupData) (S : ShortExactGrp N G Q)
      (decG : ∀ a b : G.carrier, Decidable (a = b))
      (decQ : ∀ a b : Q.carrier, Decidable (a = b))
      (xs : List (G.carrier × Int)),
      ((∀ q : Q.carrier, coeff decQ (piPush S xs) q = 0) ↔ InHBPlus S decG xs) ∧
      (IsCotensorPrimitive S decG decQ xs ↔
        ∀ g : G.carrier, coeff decG xs g ≠ 0 → ∃ n : N.carrier, S.iota n = g) := by
  intro N G Q S decG decQ xs
  constructor
  · constructor
    · intro hker
      refine ⟨hbSplitTerms S xs, fun x => ?_⟩
      rw [coeff_hbSplitTerms S decG xs x]
      have hsec : coeff decG (secPiPush S xs) x = 0 := by
        cases decG (S.sec (S.pi x)) x with
        | isTrue hx =>
            rw [coeff_secPiPush_eq S decG decQ x hx xs]
            exact hker (S.pi x)
        | isFalse hx =>
            exact coeff_secPiPush_ne S decG x hx xs
      rw [hsec]
      exact (Int.add_zero (coeff decG xs x)).symm
    · rintro ⟨terms, hterms⟩ q
      rw [coeff_eq_imp_piPush_eq S decG decQ xs (hbPlusElem S terms) hterms q]
      exact coeff_piPush_hbPlusElem S decQ terms q
  · constructor
    · intro hprim g hne
      have h := hprim g (S.pi g)
      cases h1 : decQ (S.pi g) (S.pi g) with
      | isFalse hf => exact False.elim (hf rfl)
      | isTrue _ =>
          rw [h1] at h
          cases h2 : decQ (S.pi g) Q.one with
          | isTrue hpi => exact (S.exact_ker g).mp hpi
          | isFalse _ =>
              rw [h2] at h
              exact False.elim (hne h)
    · intro hsupp g q
      by_cases hzero : coeff decG xs g = 0
      · rw [hzero]
        cases decQ (S.pi g) q <;> cases decQ q Q.one <;> rfl
      · have hpi : S.pi g = Q.one := (S.exact_ker g).mpr (hsupp g hzero)
        cases h1 : decQ (S.pi g) q with
        | isTrue heq =>
            cases h2 : decQ q Q.one with
            | isTrue _ => rfl
            | isFalse hne =>
                rw [hpi] at heq
                exact False.elim (hne heq.symm)
        | isFalse hne =>
            cases h2 : decQ q Q.one with
            | isTrue heq =>
                rw [hpi] at hne
                exact False.elim (hne heq.symm)
            | isFalse _ => rfl

/-! ### Section 2: `finSum` / `altSum` calculus, `d^2 = 0`, and prism homotopy equivalence -/

private theorem finSum_congr (A : AbGrp) :
    ∀ (m : Nat) (F G : Fin m → A.carrier),
      (∀ i, F i = G i) → finSum A m F = finSum A m G
  | 0, _, _, _ => rfl
  | m + 1, F, G, h => by
      show A.add (finSum A m _) _ = A.add (finSum A m _) _
      rw [finSum_congr A m _ _ (fun k => h _), h]

private theorem finSum_zero (A : AbGrp) :
    ∀ m : Nat, finSum A m (fun _ => A.zero) = A.zero
  | 0 => rfl
  | m + 1 => by
      show A.add (finSum A m (fun _ => A.zero)) A.zero = A.zero
      rw [finSum_zero A m, A.add_zero]

private theorem finSum_add (A : AbGrp) :
    ∀ (m : Nat) (F G : Fin m → A.carrier),
      finSum A m (fun i => A.add (F i) (G i)) = A.add (finSum A m F) (finSum A m G)
  | 0, _, _ => (A.add_zero A.zero).symm
  | m + 1, F, G => by
      show A.add (finSum A m _) (A.add _ _) = A.add (A.add (finSum A m _) _) (A.add (finSum A m _) _)
      rw [finSum_add A m]
      exact ab_add_add_add_comm A _ _ _ _

private theorem finSum_neg (A : AbGrp) :
    ∀ (m : Nat) (F : Fin m → A.carrier),
      finSum A m (fun i => A.neg (F i)) = A.neg (finSum A m F)
  | 0, _ => (ab_neg_zero A).symm
  | m + 1, F => by
      show A.add (finSum A m _) (A.neg _) = A.neg (A.add (finSum A m _) _)
      rw [finSum_neg A m, ab_neg_add]

private theorem signAct_zero (A : AbGrp) (k : Nat) :
    signAct A k A.zero = A.zero := by
  unfold signAct
  split
  · rfl
  · exact ab_neg_zero A

private theorem signAct_succ (A : AbGrp) (k : Nat) (x : A.carrier) :
    signAct A (k + 1) x = A.neg (signAct A k x) := by
  unfold signAct
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg]

private theorem signAct_add (A : AbGrp) (a b : Nat) (x : A.carrier) :
    signAct A a (signAct A b x) = signAct A (a + b) x := by
  unfold signAct
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_pos ha, if_pos hb, if_pos hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_pos ha, if_neg hb, if_neg hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_neg ha, if_pos hb, if_neg hab]
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_neg ha, if_neg hb, if_pos hab, ab_neg_neg]

private theorem signAct_even_double (A : AbGrp) (k : Nat) (x : A.carrier) :
    signAct A (k + k) x = x := by
  unfold signAct
  have h : (k + k) % 2 = 0 := by omega
  rw [if_pos h]

private theorem signAct_odd_double_succ (A : AbGrp) (k : Nat) (x : A.carrier) :
    signAct A (k + (k + 1)) x = A.neg x := by
  unfold signAct
  have h : (k + (k + 1)) % 2 ≠ 0 := by omega
  rw [if_neg h]

private theorem signAct_finSum (A : AbGrp) (k : Nat) :
    ∀ (m : Nat) (F : Fin m → A.carrier),
      signAct A k (finSum A m F) = finSum A m (fun i => signAct A k (F i))
  | 0, _ => signAct_zero A k
  | m + 1, F => by
      unfold signAct
      split
      · rfl
      · show A.neg (A.add (finSum A m _) _) = A.add (finSum A m _) (A.neg _)
        rw [ab_neg_add, ← finSum_neg]

private theorem triangular_altSum_zero (A : AbGrp) :
    ∀ (m : Nat) (B : Fin (m + 1) → Fin m → A.carrier),
      (∀ (i : Fin (m + 1)) (j : Fin m) (hij : j.val < i.val),
        B i j = B ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩
                  ⟨i.val - 1, by have := i.isLt; omega⟩) →
      finSum A (m + 1) (fun i => finSum A m (fun j => signAct A (i.val + j.val) (B i j))) = A.zero
  | 0, _, _ => by
      show A.add A.zero A.zero = A.zero
      exact A.add_zero A.zero
  | m + 1, B, hsym => by
      show A.add
        (finSum A (m + 1) (fun i =>
          A.add
            (finSum A m (fun j =>
              signAct A (i.val + j.val)
                (B ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
                   ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩)))
            (signAct A (i.val + m)
              (B ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
                 ⟨m, Nat.lt_succ_self m⟩))))
        (finSum A (m + 1) (fun j =>
          signAct A ((m + 1) + j.val) (B ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j))) = A.zero
      rw [finSum_add]
      have hih : finSum A (m + 1) (fun i =>
          finSum A m (fun j =>
            signAct A (i.val + j.val)
              (B ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
                 ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩))) = A.zero := by
        apply triangular_altSum_zero A m
        intro i j hij
        exact hsym ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
                   ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩ hij
      rw [hih, A.zero_add]
      have hneg : finSum A (m + 1) (fun j =>
          signAct A ((m + 1) + j.val) (B ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j)) =
        A.neg (finSum A (m + 1) (fun i =>
          signAct A (i.val + m)
            (B ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
               ⟨m, Nat.lt_succ_self m⟩))) := by
        rw [← finSum_neg]
        apply finSum_congr
        intro j
        have h := hsym ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j j.isLt
        rw [h]
        have hidx : (m + 1) + j.val = (j.val + m) + 1 := by omega
        rw [hidx, signAct_succ]
        congr 2
      rw [hneg, ab_add_right_neg]

private theorem faceMap_faceMap {m : Nat} (i : Fin (m + 2)) (j : Fin (m + 1)) (hij : j.val < i.val)
    (k : Fin m) :
    faceMap i (faceMap j k) =
      faceMap ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩
              (faceMap ⟨i.val - 1, by have := i.isLt; omega⟩ k) := by
  unfold faceMap
  by_cases h1 : k.val < j.val
  · have h2 : k.val < i.val := Nat.lt_trans h1 hij
    have h3 : k.val < i.val - 1 := by omega
    apply Fin.ext
    dsimp only
    rw [if_pos h1, if_pos h3]
    dsimp only
    rw [if_pos h2, if_pos h1]
  · by_cases h3 : k.val < i.val - 1
    · have h2 : k.val + 1 < i.val := by omega
      apply Fin.ext
      dsimp only
      rw [if_neg h1, if_pos h3]
      dsimp only
      rw [if_pos h2, if_neg h1]
    · have h2 : ¬ (k.val + 1 < i.val) := by omega
      have h4 : ¬ (k.val + 1 < j.val) := by omega
      apply Fin.ext
      dsimp only
      rw [if_neg h1, if_neg h3]
      dsimp only
      rw [if_neg h2, if_neg h4]

private theorem cobarDiff_cobarDiff (G : GroupData) (M : LeftMod G) (n : Nat)
    (f : CobarChain G M n) :
    cobarDiff G M (n + 1) (cobarDiff G M n f) = cobarZero G M (n + 2) := by
  apply cobarChain_ext
  intro xs
  show altSum M.ab (n + 3)
    (fun i => altSum M.ab (n + 2)
      (fun j => f.toFun (fun k => xs (faceMap i (faceMap j k))))) = M.ab.zero
  unfold altSum
  have hrewrite :
      finSum M.ab (n + 3)
        (fun i => signAct M.ab i.val
          (finSum M.ab (n + 2)
            (fun j => signAct M.ab j.val (f.toFun (fun k => xs (faceMap i (faceMap j k))))))) =
      finSum M.ab (n + 3)
        (fun i => finSum M.ab (n + 2)
          (fun j => signAct M.ab (i.val + j.val) (f.toFun (fun k => xs (faceMap i (faceMap j k)))))) := by
    apply finSum_congr
    intro i
    rw [signAct_finSum]
    apply finSum_congr
    intro j
    rw [signAct_add]
  rw [hrewrite]
  apply triangular_altSum_zero M.ab (n + 2)
    (fun i j => f.toFun (fun k => xs (faceMap i (faceMap j k))))
  intro i j hij
  congr 1
  funext k
  rw [faceMap_faceMap i j hij k]

private theorem prism_double_sum (A : AbGrp) :
    ∀ (m : Nat)
      (P : Fin (m + 1) → Fin (m + 2) → A.carrier)
      (Q : Fin (m + 1) → Fin m → A.carrier),
      (∀ j : Fin m,
        P ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩
          ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt (Nat.lt_succ_self m))⟩ =
        P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt (Nat.lt_succ_self m))⟩) →
      (∀ (j : Fin (m + 1)) (i : Fin (m + 2)) (hij : i.val < j.val),
        P j i = Q ⟨i.val, by have := j.isLt; omega⟩ ⟨j.val - 1, by have := j.isLt; omega⟩) →
      (∀ (j : Fin (m + 1)) (i : Fin (m + 2)) (hij : j.val + 1 < i.val),
        P j i = Q ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨j.val, by have := i.isLt; omega⟩) →
      A.add
        (finSum A (m + 1) (fun j => finSum A (m + 2) (fun i => signAct A (j.val + i.val) (P j i))))
        (finSum A (m + 1) (fun a => finSum A m (fun b => signAct A (a.val + b.val) (Q a b)))) =
      A.add (P ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ (m + 1)⟩)
            (A.neg (P ⟨m, Nat.lt_succ_self m⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
  | 0, P, _, _, _, _ => by
      show A.add
        (A.add A.zero
          (A.add (A.add A.zero (signAct A (0 + 0) (P ⟨0, _⟩ ⟨0, _⟩)))
                 (signAct A (0 + 1) (P ⟨0, _⟩ ⟨1, _⟩))))
        (A.add A.zero A.zero) =
        A.add (P ⟨0, _⟩ ⟨0, _⟩) (A.neg (P ⟨0, _⟩ ⟨1, _⟩))
      rw [A.zero_add, A.zero_add, A.zero_add, A.add_zero]
      rfl
  | m + 1, P, Q, hdiag, hup, hlo => by
      let P' : Fin (m + 1) → Fin (m + 2) → A.carrier :=
        fun j i => P ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩
                     ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 2))⟩
      let Q' : Fin (m + 1) → Fin m → A.carrier :=
        fun a b => Q ⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self (m + 1))⟩
                     ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self m)⟩
      have hih := prism_double_sum A m P' Q'
        (fun j => hdiag ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩)
        (fun j i hij => hup ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩
                            ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 2))⟩ hij)
        (fun j i hij => hlo ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩
                            ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 2))⟩ hij)
      let SP_main := finSum A (m + 1) (fun j => finSum A (m + 2) (fun i => signAct A (j.val + i.val) (P' j i)))
      let SP_right := finSum A (m + 1) (fun j =>
        signAct A (j.val + (m + 2))
          (P ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩))
      let SP_bot_left := finSum A (m + 1) (fun i =>
        signAct A ((m + 1) + i.val)
          (P ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
             ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self (m + 1)) (Nat.lt_succ_self (m + 2)))⟩))
      let P_diag := P ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
                      ⟨m + 1, Nat.lt_trans (Nat.lt_succ_self (m + 1)) (Nat.lt_succ_self (m + 2))⟩
      let P_end := P ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩
      let SQ_main := finSum A (m + 1) (fun a => finSum A m (fun b => signAct A (a.val + b.val) (Q' a b)))
      let SQ_right := finSum A (m + 1) (fun a =>
        signAct A (a.val + m)
          (Q ⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self (m + 1))⟩ ⟨m, Nat.lt_succ_self m⟩))
      let SQ_bot := finSum A (m + 1) (fun b =>
        signAct A ((m + 1) + b.val) (Q ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ b))
      have hP_split :
          finSum A (m + 2) (fun j => finSum A (m + 3) (fun i => signAct A (j.val + i.val) (P j i))) =
          A.add (A.add SP_main SP_right)
                (A.add (A.add SP_bot_left P_diag) (A.neg P_end)) := by
        show A.add
          (finSum A (m + 1) (fun j =>
            A.add (finSum A (m + 2) (fun i => signAct A (j.val + i.val) (P' j i)))
                  (signAct A (j.val + (m + 2))
                    (P ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩))))
          (A.add
            (A.add SP_bot_left (signAct A ((m + 1) + (m + 1)) P_diag))
            (signAct A ((m + 1) + (m + 2)) P_end)) = _
        rw [finSum_add, signAct_even_double, signAct_odd_double_succ]
      have hQ_split :
          finSum A (m + 2) (fun a => finSum A (m + 1) (fun b => signAct A (a.val + b.val) (Q a b))) =
          A.add (A.add SQ_main SQ_right) SQ_bot := by
        show A.add
          (finSum A (m + 1) (fun a =>
            A.add (finSum A m (fun b => signAct A (a.val + b.val) (Q' a b)))
                  (signAct A (a.val + m)
                    (Q ⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self (m + 1))⟩ ⟨m, Nat.lt_succ_self m⟩))))
          SQ_bot = _
        rw [finSum_add]
      have hcancel1 : SP_right = A.neg SQ_bot := by
        rw [← finSum_neg]
        apply finSum_congr
        intro j
        have hlt : j.val + 1 < m + 2 := Nat.succ_lt_succ j.isLt
        have h := hlo ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩
                      ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hlt
        rw [h]
        have hidx : j.val + (m + 2) = ((m + 1) + j.val) + 1 := by omega
        rw [hidx, signAct_succ]
        congr 2
      have hcancel2 : SP_bot_left = A.neg SQ_right := by
        rw [← finSum_neg]
        apply finSum_congr
        intro i
        have h := hup ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
                      ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self (m + 1)) (Nat.lt_succ_self (m + 2)))⟩
                      i.isLt
        rw [h]
        have hidx : (m + 1) + i.val = (i.val + m) + 1 := by omega
        rw [hidx, signAct_succ]
        congr 2
      have hdiag_last :
          P' ⟨m, Nat.lt_succ_self m⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = P_diag :=
        hdiag ⟨m, Nat.lt_succ_self m⟩
      rw [hP_split, hQ_split, hcancel1, hcancel2]
      have hrearr :
          A.add
            (A.add (A.add SP_main (A.neg SQ_bot))
                   (A.add (A.add (A.neg SQ_right) P_diag) (A.neg P_end)))
            (A.add (A.add SQ_main SQ_right) SQ_bot) =
          A.add (A.add SP_main SQ_main) (A.add P_diag (A.neg P_end)) := by
        calc
          A.add
            (A.add (A.add SP_main (A.neg SQ_bot))
                   (A.add (A.add (A.neg SQ_right) P_diag) (A.neg P_end)))
            (A.add (A.add SQ_main SQ_right) SQ_bot)
              = A.add
                  (A.add (A.add SP_main (A.neg SQ_bot)) SQ_bot)
                  (A.add (A.add (A.add (A.neg SQ_right) P_diag) (A.neg P_end))
                         (A.add SQ_main SQ_right)) := by
                rw [A.add_comm (A.add SQ_main SQ_right) SQ_bot]
                exact ab_add_add_add_comm A _ _ _ _
          _ = A.add SP_main
                (A.add (A.add (A.add (A.neg SQ_right) P_diag) (A.neg P_end))
                       (A.add SQ_main SQ_right)) := by
                rw [A.add_assoc SP_main (A.neg SQ_bot) SQ_bot, A.add_left_neg, A.add_zero]
          _ = A.add SP_main
                (A.add (A.add (A.add (A.neg SQ_right) P_diag) SQ_right)
                       (A.add (A.neg P_end) SQ_main)) := by
                rw [A.add_comm SQ_main SQ_right]
                congr 1
                exact ab_add_add_add_comm A _ _ _ _
          _ = A.add SP_main (A.add P_diag (A.add (A.neg P_end) SQ_main)) := by
                rw [A.add_comm (A.neg SQ_right) P_diag, A.add_assoc P_diag (A.neg SQ_right) SQ_right,
                  A.add_left_neg, A.add_zero]
          _ = A.add (A.add SP_main SQ_main) (A.add P_diag (A.neg P_end)) := by
                rw [A.add_comm (A.neg P_end) SQ_main, ← A.add_assoc P_diag SQ_main (A.neg P_end),
                  A.add_comm P_diag SQ_main, A.add_assoc SQ_main P_diag (A.neg P_end),
                  ← A.add_assoc SP_main SQ_main]
      rw [hrearr, hih, hdiag_last]
      rw [A.add_assoc, ← A.add_assoc (A.neg P_diag) P_diag (A.neg P_end),
        A.add_left_neg, A.zero_add]

/-! ### Construction of `Phi`, `Psi`, and prism homotopy `htpy` -/

private def rhoSplit {N G Q : GroupData} (S : ShortExactGrp N G Q) (g : G.carrier) : N.carrier :=
  (S.kernSplit g).val

private theorem rhoSplit_spec {N G Q : GroupData} (S : ShortExactGrp N G Q) (g : G.carrier) :
    G.mul (S.sec (S.pi g)) (S.iota (rhoSplit S g)) = g :=
  (S.kernSplit g).property

private theorem rhoSplit_mul_iota {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (g : G.carrier) (n : N.carrier) :
    rhoSplit S (G.mul g (S.iota n)) = N.mul (rhoSplit S g) n := by
  have hpi : S.pi (G.mul g (S.iota n)) = S.pi g := by
    rw [S.pi_mul, (S.exact_ker (S.iota n)).mpr ⟨n, rfl⟩, Q.mul_one]
  have h1 : G.mul (S.sec (S.pi g)) (S.iota (rhoSplit S (G.mul g (S.iota n)))) =
      G.mul g (S.iota n) := by
    rw [← hpi]
    exact rhoSplit_spec S (G.mul g (S.iota n))
  have h2 : G.mul (S.sec (S.pi g)) (S.iota (N.mul (rhoSplit S g) n)) =
      G.mul g (S.iota n) := by
    rw [S.iota_mul, ← G.mul_assoc, rhoSplit_spec S g]
  have h3 : S.iota (rhoSplit S (G.mul g (S.iota n))) = S.iota (N.mul (rhoSplit S g) n) :=
    grp_mul_left_cancel G (h1.trans h2.symm)
  exact S.iota_inj _ _ h3

private theorem rhoSplit_iota {N G Q : GroupData} (S : ShortExactGrp N G Q) (n : N.carrier) :
    rhoSplit S (S.iota n) = n := by
  have hpi : S.pi (S.iota n) = Q.one := (S.exact_ker (S.iota n)).mpr ⟨n, rfl⟩
  have h := rhoSplit_spec S (S.iota n)
  rw [hpi, S.sec_one, G.one_mul] at h
  exact S.iota_inj _ _ h

private def lamSplit {N G Q : GroupData} (S : ShortExactGrp N G Q) (g : G.carrier) : N.carrier :=
  N.inv (rhoSplit S (G.inv g))

private theorem lamSplit_iota_mul {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (n : N.carrier) (g : G.carrier) :
    lamSplit S (G.mul (S.iota n) g) = N.mul n (lamSplit S g) := by
  unfold lamSplit
  rw [grp_inv_mul G (S.iota n) g, ← S.iota_inv n, rhoSplit_mul_iota S (G.inv g) (N.inv n),
    grp_inv_mul N, grp_inv_inv N]

private theorem lamSplit_iota {N G Q : GroupData} (S : ShortExactGrp N G Q) (n : N.carrier) :
    lamSplit S (S.iota n) = n := by
  unfold lamSplit
  rw [← S.iota_inv n, rhoSplit_iota S (N.inv n), grp_inv_inv N]

private def retractT {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (g x : G.carrier) : G.carrier :=
  G.mul g (S.iota (lamSplit S (G.mul (G.inv g) x)))

private theorem retractT_mul_left {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (h g x : G.carrier) :
    retractT S (G.mul h g) (G.mul h x) = G.mul h (retractT S g x) := by
  unfold retractT
  rw [grp_inv_mul G h g, G.mul_assoc (G.inv g), ← G.mul_assoc (G.inv h) h x,
    G.mul_left_inv, G.one_mul, G.mul_assoc]

private theorem retractT_mul_iota_right {N G Q : GroupData} (S : ShortExactGrp N G Q)
    (g : G.carrier) (n : N.carrier) (x : G.carrier) :
    retractT S (G.mul g (S.iota n)) x = retractT S g x := by
  unfold retractT
  rw [grp_inv_mul G g (S.iota n), ← S.iota_inv n, G.mul_assoc (S.iota (N.inv n)) (G.inv g) x,
    lamSplit_iota_mul S (N.inv n) (G.mul (G.inv g) x),
    S.iota_mul, G.mul_assoc g (S.iota n), ← G.mul_assoc (S.iota n) (S.iota (N.inv n)),
    ← S.iota_mul, N.mul_right_inv, S.iota_one, G.one_mul]

private theorem finSum_coind_eval {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)
    (g : G.carrier) :
    ∀ (m : Nat) (F : Fin m → CoindElem S M),
      (finSum (coindAbGrp S M) m F).toFun g = finSum M.ab m (fun i => (F i).toFun g)
  | 0, _ => rfl
  | m + 1, F => by
      show M.ab.add ((finSum (coindAbGrp S M) m _).toFun g) ((F ⟨m, _⟩).toFun g) =
        M.ab.add (finSum M.ab m _) ((F ⟨m, _⟩).toFun g)
      rw [finSum_coind_eval S M g m]

private theorem altSum_coind_eval {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)
    (g : G.carrier) (m : Nat) (F : Fin m → CoindElem S M) :
    (altSum (coindAbGrp S M) m F).toFun g = altSum M.ab m (fun i => (F i).toFun g) := by
  unfold altSum
  let F' : Fin m → CoindElem S M := fun i => signAct (coindAbGrp S M) i.val (F i)
  have h := finSum_coind_eval S M g m F'
  dsimp only [F'] at h
  rw [h]
  apply finSum_congr
  intro i
  unfold signAct
  dsimp only [coindAbGrp]
  if hmod : i.val % 2 = 0 then
    rw [if_pos hmod, if_pos hmod]
  else
    rw [if_neg hmod, if_neg hmod]

private theorem smul_finSum_mod (G : GroupData) (M : LeftMod G) (g : G.carrier) :
    ∀ (m : Nat) (F : Fin m → M.ab.carrier),
      M.smul g (finSum M.ab m F) = finSum M.ab m (fun i => M.smul g (F i))
  | 0, _ => M.smul_zero g
  | m + 1, F => by
      show M.smul g (M.ab.add (finSum M.ab m _) _) = M.ab.add (finSum M.ab m _) _
      rw [M.smul_add, smul_finSum_mod G M g m]

private theorem smul_altSum_mod (G : GroupData) (M : LeftMod G) (g : G.carrier)
    (m : Nat) (F : Fin m → M.ab.carrier) :
    M.smul g (altSum M.ab m F) = altSum M.ab m (fun i => M.smul g (F i)) := by
  unfold altSum
  rw [smul_finSum_mod G M g m]
  apply finSum_congr
  intro i
  unfold signAct
  split
  · rfl
  · exact M.smul_neg g (F i)

/-- Restriction chain map `Phi : C^n(G, Coind_N^G(M)) -> C^n(N, M)`. -/
private def phiMap {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N) (n : Nat)
    (f : CobarChain G (coindMod S M) n) : CobarChain N M n where
  toFun := fun ys => (f.toFun (fun i => S.iota (ys i))).toFun G.one
  equiv := fun a ys => by
    have h1 : (fun i => S.iota (N.mul a (ys i))) = (fun i => G.mul (S.iota a) (S.iota (ys i))) := by
      funext i; exact S.iota_mul a (ys i)
    rw [h1, f.equiv (S.iota a) (fun i => S.iota (ys i))]
    show (f.toFun (fun i => S.iota (ys i))).toFun (G.mul (G.inv (S.iota a)) G.one) =
      M.smul a ((f.toFun (fun i => S.iota (ys i))).toFun G.one)
    rw [G.mul_one, ← S.iota_inv a, ← G.one_mul (S.iota (N.inv a)),
      (f.toFun (fun i => S.iota (ys i))).equiv G.one (N.inv a), grp_inv_inv N]

/-- Coinduction section chain map `Psi : C^n(N, M) -> C^n(G, Coind_N^G(M))`. -/
private def psiMap {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N) (n : Nat)
    (f : CobarChain N M n) : CobarChain G (coindMod S M) n where
  toFun := fun xs =>
    { toFun := fun g => f.toFun (fun i => lamSplit S (G.mul (G.inv g) (xs i)))
      equiv := fun g k => by
        have h : (fun i => lamSplit S (G.mul (G.inv (G.mul g (S.iota k))) (xs i))) =
            (fun i => N.mul (N.inv k) (lamSplit S (G.mul (G.inv g) (xs i)))) := by
          funext i
          rw [grp_inv_mul G g (S.iota k), ← S.iota_inv k, G.mul_assoc,
            lamSplit_iota_mul S (N.inv k) (G.mul (G.inv g) (xs i))]
        rw [h, f.equiv (N.inv k)] }
  equiv := fun h xs => by
    apply coindElem_ext
    intro g
    show f.toFun (fun i => lamSplit S (G.mul (G.inv g) (G.mul h (xs i)))) =
      f.toFun (fun i => lamSplit S (G.mul (G.inv (G.mul (G.inv h) g)) (xs i)))
    congr 1
    funext i
    rw [grp_inv_mul G (G.inv h) g, grp_inv_inv G h, G.mul_assoc]

private theorem psi_phi_eval {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N) (n : Nat)
    (f : CobarChain G (coindMod S M) n) (xs : Fin (n + 1) → G.carrier) (g : G.carrier) :
    ((psiMap S M n (phiMap S M n f)).toFun xs).toFun g =
      (f.toFun (fun i => retractT S g (xs i))).toFun g := by
  show (f.toFun (fun i => S.iota (lamSplit S (G.mul (G.inv g) (xs i))))).toFun G.one =
    (f.toFun (fun i => G.mul g (S.iota (lamSplit S (G.mul (G.inv g) (xs i)))))).toFun g
  rw [f.equiv g (fun i => S.iota (lamSplit S (G.mul (G.inv g) (xs i))))]
  show _ = (f.toFun (fun i => S.iota (lamSplit S (G.mul (G.inv g) (xs i))))).toFun (G.mul (G.inv g) g)
  rw [G.mul_left_inv]

/-- Prism tuple `(xs 0, ..., xs j, T (xs j), ..., T (xs n))`. -/
private def prismTuple {α : Type} (T : α → α) {m : Nat}
    (xs : Fin (m + 1) → α) (j : Fin (m + 1)) (k : Fin (m + 2)) : α :=
  if h : k.val ≤ j.val then
    xs ⟨k.val, by have := j.isLt; omega⟩
  else
    T (xs ⟨k.val - 1, by have := k.isLt; omega⟩)

private theorem prismTuple_diag {α : Type} (T : α → α) {m : Nat}
    (xs : Fin (m + 1) → α) (j : Fin m) :
    (fun k => prismTuple T xs ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩
        (faceMap ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt (Nat.lt_succ_self m))⟩ k)) =
    (fun k => prismTuple T xs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        (faceMap ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt (Nat.lt_succ_self m))⟩ k)) := by
  funext k
  unfold prismTuple faceMap
  by_cases hk : k.val < j.val + 1
  · have h1 : k.val ≤ j.val := by omega
    have h2 : k.val ≤ j.val + 1 := by omega
    dsimp only
    rw [if_pos hk]
    dsimp only
    rw [dif_pos h1, dif_pos h2]
  · have h1 : ¬ (k.val + 1 ≤ j.val) := by omega
    have h2 : ¬ (k.val + 1 ≤ j.val + 1) := by omega
    dsimp only
    rw [if_neg hk]
    dsimp only
    rw [dif_neg h1, dif_neg h2]

private theorem prismTuple_upper {α : Type} (T : α → α) {m : Nat}
    (xs : Fin (m + 2) → α) (j : Fin (m + 2)) (i : Fin (m + 3)) (hij : i.val < j.val) :
    (fun k => prismTuple T xs j (faceMap i k)) =
    (fun k => prismTuple T (fun r => xs (faceMap ⟨i.val, by have := j.isLt; omega⟩ r))
        ⟨j.val - 1, by have := j.isLt; omega⟩ k) := by
  funext k
  unfold prismTuple faceMap
  by_cases h1 : k.val < i.val
  · have h2 : k.val ≤ j.val := by omega
    have h3 : k.val ≤ j.val - 1 := by omega
    dsimp only
    rw [if_pos h1, dif_pos h3]
    dsimp only
    rw [dif_pos h2, if_pos h1]
  · by_cases h2 : k.val ≤ j.val - 1
    · have h3 : k.val + 1 ≤ j.val := by omega
      dsimp only
      rw [if_neg h1, dif_pos h2]
      dsimp only
      rw [dif_pos h3, if_neg h1]
    · have h3 : ¬ (k.val + 1 ≤ j.val) := by omega
      have h4 : ¬ (k.val - 1 < i.val) := by omega
      dsimp only
      rw [if_neg h1, dif_neg h2]
      dsimp only
      rw [dif_neg h3, if_neg h4]
      congr 2
      exact Fin.ext (by show k.val + 1 - 1 = k.val - 1 + 1; omega)

private theorem prismTuple_lower {α : Type} (T : α → α) {m : Nat}
    (xs : Fin (m + 2) → α) (j : Fin (m + 2)) (i : Fin (m + 3)) (hij : j.val + 1 < i.val) :
    (fun k => prismTuple T xs j (faceMap i k)) =
    (fun k => prismTuple T (fun r => xs (faceMap ⟨i.val - 1, by have := i.isLt; omega⟩ r))
        ⟨j.val, by have := i.isLt; omega⟩ k) := by
  funext k
  unfold prismTuple faceMap
  by_cases h1 : k.val ≤ j.val
  · have h2 : k.val < i.val := by omega
    have h3 : k.val < i.val - 1 := by omega
    dsimp only
    rw [if_pos h2, dif_pos h1]
    dsimp only
    rw [dif_pos h1, if_pos h3]
  · by_cases h2 : k.val < i.val
    · have h3 : k.val - 1 < i.val - 1 := by omega
      dsimp only
      rw [if_pos h2, dif_neg h1]
      dsimp only
      rw [dif_neg h1, if_pos h3]
    · have h3 : ¬ (k.val + 1 ≤ j.val) := by omega
      have h4 : ¬ (k.val - 1 < i.val - 1) := by omega
      dsimp only
      rw [if_neg h2, dif_neg h1]
      dsimp only
      rw [dif_neg h3, if_neg h4]
      congr 2
      exact Fin.ext (by show k.val + 1 - 1 = k.val - 1 + 1; omega)

private theorem prismTuple_zero {α : Type} (T : α → α) {m : Nat} (xs : Fin (m + 1) → α) :
    (fun k => prismTuple T xs ⟨0, Nat.zero_lt_succ m⟩ (faceMap ⟨0, Nat.zero_lt_succ (m + 1)⟩ k)) =
    (fun k => T (xs k)) := by
  funext k
  unfold prismTuple faceMap
  have h1 : ¬ (k.val < 0) := by omega
  have h2 : ¬ (k.val + 1 ≤ 0) := by omega
  dsimp only
  rw [if_neg h1]
  dsimp only
  rw [dif_neg h2]
  congr 2

private theorem prismTuple_last {α : Type} (T : α → α) {m : Nat} (xs : Fin (m + 1) → α) :
    (fun k => prismTuple T xs ⟨m, Nat.lt_succ_self m⟩ (faceMap ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ k)) =
    xs := by
  funext k
  unfold prismTuple faceMap
  have h1 : k.val < m + 1 := k.isLt
  have h2 : k.val ≤ m := by omega
  dsimp only
  rw [if_pos h1]
  dsimp only
  rw [dif_pos h2]

/-- Explicit prism chain homotopy `h^n : C^{n+1}(G, Coind_N^G(M)) -> C^n(G, Coind_N^G(M))`. -/
private def htpyMap {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N) (n : Nat)
    (f : CobarChain G (coindMod S M) (n + 1)) : CobarChain G (coindMod S M) n where
  toFun := fun xs =>
    { toFun := fun g =>
        altSum M.ab (n + 1) (fun j => (f.toFun (prismTuple (retractT S g) xs j)).toFun g)
      equiv := fun g k => by
        rw [smul_altSum_mod N M (N.inv k)]
        unfold altSum
        apply finSum_congr
        intro j
        congr 1
        have hT : retractT S (G.mul g (S.iota k)) = retractT S g := by
          funext x; exact retractT_mul_iota_right S g k x
        rw [hT]
        exact (f.toFun (prismTuple (retractT S g) xs j)).equiv g k }
  equiv := fun h xs => by
    apply coindElem_ext
    intro g
    show altSum M.ab (n + 1) (fun j => (f.toFun (prismTuple (retractT S g) (fun i => G.mul h (xs i)) j)).toFun g) =
      altSum M.ab (n + 1) (fun j => (f.toFun (prismTuple (retractT S (G.mul (G.inv h) g)) xs j)).toFun (G.mul (G.inv h) g))
    unfold altSum
    apply finSum_congr
    intro j
    congr 1
    dsimp only
    have hprism : prismTuple (retractT S g) (fun i => G.mul h (xs i)) j =
        (fun k => G.mul h (prismTuple (retractT S (G.mul (G.inv h) g)) xs j k)) := by
      funext k
      unfold prismTuple
      split
      · rfl
      · have hg : G.mul h (G.mul (G.inv h) g) = g := by
          rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]
        calc
          retractT S g (G.mul h (xs ⟨k.val - 1, _⟩))
              = retractT S (G.mul h (G.mul (G.inv h) g)) (G.mul h (xs ⟨k.val - 1, _⟩)) := by rw [hg]
          _ = G.mul h (retractT S (G.mul (G.inv h) g) (xs ⟨k.val - 1, _⟩)) :=
                retractT_mul_left S h (G.mul (G.inv h) g) (xs ⟨k.val - 1, _⟩)
    rw [hprism]
    exact congrArg (fun u : CoindElem S M => u.toFun g)
      (f.equiv h (prismTuple (retractT S (G.mul (G.inv h) g)) xs j))

private theorem phi_diff {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)
    (n : Nat) (f : CobarChain G (coindMod S M) n) :
    cobarDiff N M n (phiMap S M n f) = phiMap S M (n + 1) (cobarDiff G (coindMod S M) n f) := by
  apply cobarChain_ext
  intro ys
  exact (altSum_coind_eval S M G.one (n + 2)
    (fun i => f.toFun (fun k => S.iota (ys (faceMap i k))))).symm

private theorem psi_diff {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)
    (n : Nat) (f : CobarChain N M n) :
    cobarDiff G (coindMod S M) n (psiMap S M n f) = psiMap S M (n + 1) (cobarDiff N M n f) := by
  apply cobarChain_ext
  intro xs
  apply coindElem_ext
  intro g
  exact altSum_coind_eval S M g (n + 2)
    (fun i => (psiMap S M n f).toFun (fun k => xs (faceMap i k)))

private theorem phi_psi {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)
    (n : Nat) (f : CobarChain N M n) :
    phiMap S M n (psiMap S M n f) = f := by
  apply cobarChain_ext
  intro ys
  show f.toFun (fun i => lamSplit S (G.mul (G.inv G.one) (S.iota (ys i)))) = f.toFun ys
  congr 1
  funext i
  rw [grp_inv_one G, G.one_mul, lamSplit_iota S (ys i)]

private theorem htpy_zero_eq {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)
    (f : CobarChain G (coindMod S M) 0) :
    htpyMap S M 0 (cobarDiff G (coindMod S M) 0 f) =
      cobarAdd G (coindMod S M) 0 (psiMap S M 0 (phiMap S M 0 f)) (cobarNeg G (coindMod S M) 0 f) := by
  apply cobarChain_ext
  intro xs
  apply coindElem_ext
  intro g
  show altSum M.ab 1 (fun j =>
      (altSum (coindAbGrp S M) 2 (fun i =>
        f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))).toFun g) =
    M.ab.add (((psiMap S M 0 (phiMap S M 0 f)).toFun xs).toFun g) (M.ab.neg ((f.toFun xs).toFun g))
  rw [psi_phi_eval]
  let P : Fin 1 → Fin 2 → M.ab.carrier :=
    fun j i => (f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k))).toFun g
  let Q0 : Fin 1 → Fin 0 → M.ab.carrier := fun _ _ => M.ab.zero
  have hLHS :
      altSum M.ab 1 (fun j =>
        (altSum (coindAbGrp S M) 2 (fun i =>
          f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))).toFun g) =
      M.ab.add
        (finSum M.ab (0 + 1) (fun j => finSum M.ab (0 + 2) (fun i => signAct M.ab (j.val + i.val) (P j i))))
        (finSum M.ab (0 + 1) (fun a => finSum M.ab 0 (fun b => signAct M.ab (a.val + b.val) (Q0 a b)))) := by
    have h0 : finSum M.ab (0 + 1) (fun a => finSum M.ab 0 (fun b => signAct M.ab (a.val + b.val) (Q0 a b))) = M.ab.zero :=
      finSum_zero M.ab 1
    rw [h0, M.ab.add_zero]
    show finSum M.ab 1 (fun j => signAct M.ab j.val
        ((altSum (coindAbGrp S M) 2 (fun i =>
          f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))).toFun g)) = _
    apply finSum_congr
    intro j
    have hj := altSum_coind_eval S M g 2 (fun i => f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))
    rw [hj]
    unfold altSum
    rw [signAct_finSum]
    apply finSum_congr
    intro i
    rw [signAct_add]
  rw [hLHS]
  have hp := prism_double_sum M.ab 0 P Q0
    (fun j => Fin.elim0 j)
    (fun j i hij => by have := j.isLt; omega)
    (fun j i hij => by have := i.isLt; omega)
  rw [hp]
  dsimp only [P]
  rw [prismTuple_zero (retractT S g) xs, prismTuple_last (retractT S g) xs]

private theorem htpy_succ_eq {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)
    (n : Nat) (f : CobarChain G (coindMod S M) (n + 1)) :
    cobarAdd G (coindMod S M) (n + 1)
      (htpyMap S M (n + 1) (cobarDiff G (coindMod S M) (n + 1) f))
      (cobarDiff G (coindMod S M) n (htpyMap S M n f)) =
    cobarAdd G (coindMod S M) (n + 1)
      (psiMap S M (n + 1) (phiMap S M (n + 1) f))
      (cobarNeg G (coindMod S M) (n + 1) f) := by
  apply cobarChain_ext
  intro xs
  apply coindElem_ext
  intro g
  show M.ab.add
    (altSum M.ab (n + 2) (fun j =>
      (altSum (coindAbGrp S M) (n + 3) (fun i =>
        f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))).toFun g))
    ((altSum (coindAbGrp S M) (n + 2) (fun a =>
      (htpyMap S M n f).toFun (fun r => xs (faceMap a r)))).toFun g) =
    M.ab.add (((psiMap S M (n + 1) (phiMap S M (n + 1) f)).toFun xs).toFun g)
             (M.ab.neg ((f.toFun xs).toFun g))
  rw [psi_phi_eval]
  let P : Fin (n + 2) → Fin (n + 3) → M.ab.carrier :=
    fun j i => (f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k))).toFun g
  let Q0 : Fin (n + 2) → Fin (n + 1) → M.ab.carrier :=
    fun a b => (f.toFun (prismTuple (retractT S g) (fun r => xs (faceMap a r)) b)).toFun g
  have h1 :
      altSum M.ab (n + 2) (fun j =>
        (altSum (coindAbGrp S M) (n + 3) (fun i =>
          f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))).toFun g) =
      finSum M.ab (n + 2) (fun j => finSum M.ab (n + 3) (fun i => signAct M.ab (j.val + i.val) (P j i))) := by
    show finSum M.ab (n + 2) (fun j => signAct M.ab j.val
        ((altSum (coindAbGrp S M) (n + 3) (fun i =>
          f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))).toFun g)) = _
    apply finSum_congr
    intro j
    have hj := altSum_coind_eval S M g (n + 3) (fun i => f.toFun (fun k => prismTuple (retractT S g) xs j (faceMap i k)))
    rw [hj]
    unfold altSum
    rw [signAct_finSum]
    apply finSum_congr
    intro i
    rw [signAct_add]
  have h2 :
      (altSum (coindAbGrp S M) (n + 2) (fun a =>
        (htpyMap S M n f).toFun (fun r => xs (faceMap a r)))).toFun g =
      finSum M.ab (n + 2) (fun a => finSum M.ab (n + 1) (fun b => signAct M.ab (a.val + b.val) (Q0 a b))) := by
    have hstep := altSum_coind_eval S M g (n + 2) (fun a => (htpyMap S M n f).toFun (fun r => xs (faceMap a r)))
    refine Eq.trans hstep ?_
    unfold altSum
    apply finSum_congr
    intro a
    show signAct M.ab a.val
      (finSum M.ab (n + 1) (fun b => signAct M.ab b.val (Q0 a b))) = _
    rw [signAct_finSum]
    apply finSum_congr
    intro b
    rw [signAct_add]
  rw [h1, h2]
  have hp := prism_double_sum M.ab (n + 1) P Q0
    (fun j => by
      dsimp only [P]
      rw [prismTuple_diag (retractT S g) xs j])
    (fun j i hij => by
      dsimp only [P, Q0]
      rw [prismTuple_upper (retractT S g) xs j i hij])
    (fun j i hij => by
      dsimp only [P, Q0]
      rw [prismTuple_lower (retractT S g) xs j i hij])
  rw [hp]
  dsimp only [P]
  rw [prismTuple_zero (retractT S g) xs, prismTuple_last (retractT S g) xs]

private theorem part2_change_of_rings :
    ∀ (N G Q : GroupData) (S : ShortExactGrp N G Q) (M : LeftMod N),
      (∀ (n : Nat) (f : CobarChain N M n),
        cobarDiff N M (n + 1) (cobarDiff N M n f) = cobarZero N M (n + 2)) ∧
      (∀ (n : Nat) (f : CobarChain G (coindMod S M) n),
        cobarDiff G (coindMod S M) (n + 1) (cobarDiff G (coindMod S M) n f) =
          cobarZero G (coindMod S M) (n + 2)) ∧
      ∃ (Phi : ∀ n, CobarChain G (coindMod S M) n → CobarChain N M n)
        (Psi : ∀ n, CobarChain N M n → CobarChain G (coindMod S M) n)
        (htpy : ∀ n, CobarChain G (coindMod S M) (n + 1) → CobarChain G (coindMod S M) n),
        (∀ n, Phi n (cobarZero G (coindMod S M) n) = cobarZero N M n) ∧
        (∀ n f₁ f₂, Phi n (cobarAdd G (coindMod S M) n f₁ f₂) =
          cobarAdd N M n (Phi n f₁) (Phi n f₂)) ∧
        (∀ n, Psi n (cobarZero N M n) = cobarZero G (coindMod S M) n) ∧
        (∀ n f₁ f₂, Psi n (cobarAdd N M n f₁ f₂) =
          cobarAdd G (coindMod S M) n (Psi n f₁) (Psi n f₂)) ∧
        (∀ n f, cobarDiff N M n (Phi n f) = Phi (n + 1) (cobarDiff G (coindMod S M) n f)) ∧
        (∀ n f, cobarDiff G (coindMod S M) n (Psi n f) = Psi (n + 1) (cobarDiff N M n f)) ∧
        (∀ n f, Phi n (Psi n f) = f) ∧
        (∀ f, htpy 0 (cobarDiff G (coindMod S M) 0 f) =
          cobarAdd G (coindMod S M) 0 (Psi 0 (Phi 0 f)) (cobarNeg G (coindMod S M) 0 f)) ∧
        (∀ n f,
          cobarAdd G (coindMod S M) (n + 1)
            (htpy (n + 1) (cobarDiff G (coindMod S M) (n + 1) f))
            (cobarDiff G (coindMod S M) n (htpy n f)) =
          cobarAdd G (coindMod S M) (n + 1)
            (Psi (n + 1) (Phi (n + 1) f))
            (cobarNeg G (coindMod S M) (n + 1) f)) := by
  intro N G Q S M
  refine ⟨fun n f => cobarDiff_cobarDiff N M n f,
    fun n f => cobarDiff_cobarDiff G (coindMod S M) n f,
    phiMap S M, psiMap S M, htpyMap S M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro _ _ _; rfl
  · intro _; rfl
  · intro _ _ _; rfl
  · intro n f; exact phi_diff S M n f
  · intro n f; exact psi_diff S M n f
  · intro n f; exact phi_psi S M n f
  · intro f; exact htpy_zero_eq S M f
  · intro n f; exact htpy_succ_eq S M n f

/-! ### Section 3: Non-degenerate witness on `1 -> Z/2Z -> Z/4Z -> Z/2Z -> 1` -/

private theorem witness_nonsplit :
    ¬ ∃ s : z2Grp.carrier → z4Grp.carrier,
        (∀ q, z2z4z2SES.pi (s q) = q) ∧
        (∀ q₁ q₂, s (z2Grp.mul q₁ q₂) = z4Grp.mul (s q₁) (s q₂)) := by
  rintro ⟨s, hsec, hmul⟩
  have ht := hsec true
  have h1 : s false = z4Grp.mul (s true) (s true) := hmul true true
  have h2 : s false = z4Grp.mul (s false) (s false) := hmul false false
  rcases hst : s true with ⟨a, ha⟩
  rw [hst] at ht h1
  match a, ha with
  | 0, _ => exact Bool.noConfusion ht
  | 2, _ => exact Bool.noConfusion ht
  | 1, _ =>
      have hsf : (s false).val = 2 := by
        have hv := congrArg Fin.val h1
        dsimp [z4Grp] at hv
        exact hv
      have hsf2 := congrArg Fin.val h2
      dsimp [z4Grp] at hsf2
      rw [hsf] at hsf2
      exact Nat.noConfusion hsf2
  | 3, _ =>
      have hsf : (s false).val = 2 := by
        have hv := congrArg Fin.val h1
        dsimp [z4Grp] at hv
        exact hv
      have hsf2 := congrArg Fin.val h2
      dsimp [z4Grp] at hsf2
      rw [hsf] at hsf2
      exact Nat.noConfusion hsf2

private theorem witness_prim_two :
    IsCotensorPrimitive z2z4z2SES decZ4 decZ2 [((⟨2, by decide⟩ : Fin 4), 1)] := by
  refine ((part1_quotient_and_cotensor z2Grp z4Grp z2Grp z2z4z2SES decZ4 decZ2
    [((⟨2, by decide⟩ : Fin 4), 1)]).2).mpr ?_
  intro g hne
  dsimp only [coeff] at hne
  cases h : decZ4 (⟨2, by decide⟩ : Fin 4) g with
  | isTrue heq => exact ⟨true, heq⟩
  | isFalse _ =>
      rw [h] at hne
      exact False.elim (hne rfl)

private theorem witness_not_prim_one :
    ¬ IsCotensorPrimitive z2z4z2SES decZ4 decZ2 [((⟨1, by decide⟩ : Fin 4), 1)] := by
  intro hprim
  have h := hprim (⟨1, by decide⟩ : Fin 4) true
  have hval : (1 : Int) = (0 : Int) := h
  exact absurd hval (by decide)

private theorem witness_z2Cocycle_closed :
    cobarDiff z2Grp trivZ2Mod 2 z2Cocycle = cobarZero z2Grp trivZ2Mod 3 := by
  apply cobarChain_ext
  intro xs
  have hcheck : ∀ (a b c d : Bool),
      ((0 + (if (xor b c && xor c d) = true then (1 : Int) else 0)) +
        -(if (xor a c && xor c d) = true then (1 : Int) else 0)) +
        (if (xor a b && xor b d) = true then (1 : Int) else 0) +
        -(if (xor a b && xor b c) = true then (1 : Int) else 0) = 0 := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact hcheck (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩) (xs ⟨3, by decide⟩)

private theorem two_mul_int_ne_one (v : Int) : v + v ≠ (1 : Int) := by
  cases v with
  | ofNat n =>
      intro h
      have h2 : n + n = 1 := Int.ofNat.inj h
      cases n with
      | zero => exact Nat.noConfusion h2
      | succ k =>
          have h3 : (k + 1) + k = 0 := Nat.succ.inj h2
          rw [Nat.add_comm] at h3
          exact Nat.noConfusion h3
  | negSucc n =>
      intro h
      exact Int.noConfusion h

private def toIntVal (x : trivZ2Mod.ab.carrier) : Int := x

private theorem witness_z2Cocycle_nontriv :
    ∀ b : CobarChain z2Grp trivZ2Mod 1, cobarDiff z2Grp trivZ2Mod 1 b ≠ z2Cocycle := by
  intro b heq
  let xs0 : Fin 3 → z2Grp.carrier := fun i =>
    match i.val with
    | 1 => true
    | _ => false
  let xs1 : Fin 3 → z2Grp.carrier := fun _ => false
  have hval0 : toIntVal ((cobarDiff z2Grp trivZ2Mod 1 b).toFun xs0) = toIntVal (z2Cocycle.toFun xs0) :=
    congrArg (fun c => toIntVal (c.toFun xs0)) heq
  have hval1 : toIntVal ((cobarDiff z2Grp trivZ2Mod 1 b).toFun xs1) = toIntVal (z2Cocycle.toFun xs1) :=
    congrArg (fun c => toIntVal (c.toFun xs1)) heq
  let p00 : Fin 2 → z2Grp.carrier := fun _ => false
  let p01 : Fin 2 → z2Grp.carrier := fun i =>
    match i.val with
    | 0 => false
    | _ => true
  let p10 : Fin 2 → z2Grp.carrier := fun i =>
    match i.val with
    | 0 => true
    | _ => false
  have hface0_0 : (fun k : Fin 2 => xs0 (faceMap ⟨0, by decide⟩ k)) = p10 := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  have hface0_1 : (fun k : Fin 2 => xs0 (faceMap ⟨1, by decide⟩ k)) = p00 := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  have hface0_2 : (fun k : Fin 2 => xs0 (faceMap ⟨2, by decide⟩ k)) = p01 := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl

  have hequiv : toIntVal (b.toFun p10) = toIntVal (b.toFun p01) := by
    have hp : p10 = (fun i => z2Grp.mul true (p01 i)) := by
      funext ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [hp, b.equiv true p01]
    rfl
  have h00 : toIntVal (b.toFun p00) = (0 : Int) := by
    have hstep :
        ((0 : Int) + toIntVal (b.toFun p00) + -(toIntVal (b.toFun p00))) +
          toIntVal (b.toFun p00) = (0 : Int) := by
      show _ = toIntVal (z2Cocycle.toFun xs1)
      rw [← hval1]
      rfl
    rw [Int.zero_add, Int.add_right_neg, Int.zero_add] at hstep
    exact hstep
  have h01 : toIntVal (b.toFun p01) + toIntVal (b.toFun p01) = (1 : Int) := by
    have hstep :
        ((0 : Int) + toIntVal (b.toFun p10) + -(toIntVal (b.toFun p00))) +
          toIntVal (b.toFun p01) = (1 : Int) := by
      show _ = toIntVal (z2Cocycle.toFun xs0)
      rw [← hval0]
      show ((0 : Int) + toIntVal (b.toFun p10) + -(toIntVal (b.toFun p00))) +
            toIntVal (b.toFun p01) =
        ((0 : Int) + toIntVal (b.toFun (fun k => xs0 (faceMap ⟨0, by decide⟩ k))) +
          -(toIntVal (b.toFun (fun k => xs0 (faceMap ⟨1, by decide⟩ k))))) +
          toIntVal (b.toFun (fun k => xs0 (faceMap ⟨2, by decide⟩ k)))
      rw [hface0_0, hface0_1, hface0_2]
    rw [hequiv, h00, Int.zero_add] at hstep
    have hneg0 : -(0 : Int) = (0 : Int) := rfl
    rw [hneg0, Int.add_zero] at hstep
    exact hstep
  exact two_mul_int_ne_one (toIntVal (b.toFun p01)) h01

private theorem witness_pullback_nontriv
    (Phi : ∀ n, CobarChain z4Grp (coindMod z2z4z2SES trivZ2Mod) n → CobarChain z2Grp trivZ2Mod n)
    (Psi : ∀ n, CobarChain z2Grp trivZ2Mod n → CobarChain z4Grp (coindMod z2z4z2SES trivZ2Mod) n)
    (hPsi0 : ∀ n, Psi n (cobarZero z2Grp trivZ2Mod n) =
      cobarZero z4Grp (coindMod z2z4z2SES trivZ2Mod) n)
    (hPhiD : ∀ n f, cobarDiff z2Grp trivZ2Mod n (Phi n f) =
      Phi (n + 1) (cobarDiff z4Grp (coindMod z2z4z2SES trivZ2Mod) n f))
    (hPsiD : ∀ n f, cobarDiff z4Grp (coindMod z2z4z2SES trivZ2Mod) n (Psi n f) =
      Psi (n + 1) (cobarDiff z2Grp trivZ2Mod n f))
    (hRetr : ∀ n f, Phi n (Psi n f) = f) :
    cobarDiff z4Grp (coindMod z2z4z2SES trivZ2Mod) 2 (Psi 2 z2Cocycle) =
      cobarZero z4Grp (coindMod z2z4z2SES trivZ2Mod) 3 ∧
    ∀ b : CobarChain z4Grp (coindMod z2z4z2SES trivZ2Mod) 1,
      cobarDiff z4Grp (coindMod z2z4z2SES trivZ2Mod) 1 b ≠ Psi 2 z2Cocycle := by
  constructor
  · rw [hPsiD 2 z2Cocycle, witness_z2Cocycle_closed, hPsi0 3]
  · intro b hb
    have h1 : cobarDiff z2Grp trivZ2Mod 1 (Phi 1 b) = z2Cocycle := by
      rw [hPhiD 1 b, hb, hRetr 2 z2Cocycle]
    exact witness_z2Cocycle_nontriv (Phi 1 b) h1

end OMA.P_mo_172301

theorem OMA.solution : type_of% @OMA.S_mo_172301.main :=
  ⟨OMA.P_mo_172301.part1_quotient_and_cotensor,
   OMA.P_mo_172301.part2_change_of_rings,
   ⟨OMA.P_mo_172301.witness_nonsplit,
    OMA.P_mo_172301.witness_prim_two,
    OMA.P_mo_172301.witness_not_prim_one,
    OMA.P_mo_172301.witness_z2Cocycle_closed,
    OMA.P_mo_172301.witness_z2Cocycle_nontriv,
    OMA.P_mo_172301.witness_pullback_nontriv⟩⟩
