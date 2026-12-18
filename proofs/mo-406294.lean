import OMAStatements.S_mo_406294

/-!
# Proof of MathOverflow 406294: Correspondence Between Principles of Omniscience and Computability Classes
-/

namespace OMA.S_mo_406294

/-! ## 1. Sequence Utilities and Modulus of Continuity for `ContTree` -/

private def constTrue : BinSeq := fun _ => true

private def flipAt (m : Nat) : BinSeq :=
  fun n => if n = m then false else true

private theorem flipAt_self (m : Nat) : flipAt m m = false := by
  simp only [flipAt, ↓reduceIte]

private theorem flipAt_ne (m n : Nat) (h : n ≠ m) : flipAt m n = true := by
  simp only [flipAt, h, ↓reduceIte]

private theorem flipAt_atMostOne (m : Nat) : AtMostOneFalse (flipAt m) := by
  intro i j hi hj
  cases Nat.decEq i m with
  | isFalse hne =>
      rw [flipAt_ne m i hne] at hi
      cases hi
  | isTrue him =>
      cases Nat.decEq j m with
      | isFalse hne =>
          rw [flipAt_ne m j hne] at hj
          cases hj
      | isTrue hjm =>
          exact him.trans hjm.symm

private def modTrue {Out : Type} : ContTree Out → Nat
  | .ret _ => 0
  | .query n k => Nat.max (n + 1) (modTrue (k true))

private theorem evalCont_eq_constTrue {Out : Type} :
    ∀ (t : ContTree Out) (f : BinSeq),
      (∀ n : Nat, n < modTrue t → f n = true) →
      evalCont t f = evalCont t constTrue
  | .ret _, _, _ => rfl
  | .query n k, f, hf => by
      have hn : n < Nat.max (n + 1) (modTrue (k true)) :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_left _ _)
      have hfn : f n = true := hf n hn
      change evalCont (k (f n)) f = evalCont (k true) constTrue
      rw [hfn]
      exact evalCont_eq_constTrue (k true) f (fun m hm =>
        hf m (Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _)))

private theorem evalCont_flipAt_eq_constTrue {Out : Type} (t : ContTree Out) (m : Nat)
    (hm : modTrue t ≤ m) :
    evalCont t (flipAt m) = evalCont t constTrue := by
  refine evalCont_eq_constTrue t (flipAt m) ?_
  intro n hn
  exact flipAt_ne m n (by omega)

/-! ## 2. Part 1: Omniscience Hierarchy, Realizers, and Continuity Barriers -/

private theorem e_imp_lpo (E : BinSeq → Bool) (hE : IsEFunctional E) : LPO := by
  intro f
  cases h : E f with
  | false => exact Or.inl ((hE f).1.mp h)
  | true => exact Or.inr ((hE f).2.mp h)

private theorem lpo_imp_wlpo (hLPO : LPO) : WLPO := by
  intro f
  cases hLPO f with
  | inl hex =>
      right
      intro hall
      rcases hex with ⟨n, hn⟩
      rw [hall n] at hn
      cases hn
  | inr hall => exact Or.inl hall

private theorem lpo_imp_llpo (hLPO : LPO) : LLPO := by
  intro f hAt
  cases hLPO (fun k => f (2 * k)) with
  | inl hex =>
      right
      rcases hex with ⟨k, hk⟩
      intro j
      cases h : f (2 * j + 1) with
      | true => rfl
      | false =>
          have heq : 2 * k = 2 * j + 1 := hAt (2 * k) (2 * j + 1) hk h
          omega
  | inr hall => exact Or.inl hall

private theorem e_imp_wlpo_fun (E : BinSeq → Bool) (hE : IsEFunctional E) :
    IsWLPOFunctional E := by
  intro f
  refine ⟨(hE f).2, ?_⟩
  constructor
  · intro hf hall
    have htrue : E f = true := (hE f).2.mpr hall
    rw [hf] at htrue
    cases htrue
  · intro hnot
    cases h : E f with
    | false => rfl
    | true => exact False.elim (hnot ((hE f).2.mp h))

private theorem e_imp_llpo_fun (E : BinSeq → Bool) (hE : IsEFunctional E) :
    ∃ L : BinSeq → Bool, IsLLPOFunctional L := by
  refine ⟨fun f => !(E (fun k => f (2 * k))), ?_⟩
  intro f hAt
  constructor
  · intro hf
    have ht : E (fun k => f (2 * k)) = true := by
      cases h : E (fun k => f (2 * k)) with
      | true => rfl
      | false =>
          dsimp only at hf
          rw [h] at hf
          cases hf
    exact (hE (fun k => f (2 * k))).2.mp ht
  · intro ht
    have hf : E (fun k => f (2 * k)) = false := by
      cases h : E (fun k => f (2 * k)) with
      | false => rfl
      | true =>
          dsimp only at ht
          rw [h] at ht
          cases ht
    rcases (hE (fun k => f (2 * k))).1.mp hf with ⟨k, hk⟩
    intro j
    cases h : f (2 * j + 1) with
    | true => rfl
    | false =>
        have heq : 2 * k = 2 * j + 1 := hAt (2 * k) (2 * j + 1) hk h
        omega

private theorem no_cont_E : ¬ ∃ t : ContTree Bool, IsEFunctional (evalCont t) := by
  rintro ⟨t, hE⟩
  have hct : evalCont t constTrue = true := (hE constTrue).2.mpr (fun _ => rfl)
  let N := modTrue t
  have hfl : evalCont t (flipAt N) = true :=
    (evalCont_flipAt_eq_constTrue t N (Nat.le_refl N)).trans hct
  have hflF : evalCont t (flipAt N) = false :=
    (hE (flipAt N)).1.mpr ⟨N, flipAt_self N⟩
  rw [hfl] at hflF
  cases hflF

private theorem no_cont_LLPO : ¬ ∃ t : ContTree Bool, IsLLPOFunctional (evalCont t) := by
  rintro ⟨t, hL⟩
  let N := modTrue t
  cases hct : evalCont t constTrue with
  | false =>
      have hfl : evalCont t (flipAt (2 * N)) = false :=
        (evalCont_flipAt_eq_constTrue t (2 * N) (by omega)).trans hct
      have hev := (hL (flipAt (2 * N)) (flipAt_atMostOne (2 * N))).1 hfl N
      rw [flipAt_self (2 * N)] at hev
      cases hev
  | true =>
      have hfl : evalCont t (flipAt (2 * N + 1)) = true :=
        (evalCont_flipAt_eq_constTrue t (2 * N + 1) (by omega)).trans hct
      have hodd := (hL (flipAt (2 * N + 1)) (flipAt_atMostOne (2 * N + 1))).2 hfl N
      rw [flipAt_self (2 * N + 1)] at hodd
      cases hodd

/-! ## 3. Part 2: Weihrauch Reducibility Preorder and Strict Separation `LLPO <_W LPO` -/

private def bindCont {α β : Type} : ContTree α → (α → ContTree β) → ContTree β
  | .ret a, g => g a
  | .query n k, g => .query n (fun b => bindCont (k b) g)

private theorem evalCont_bindCont {α β : Type} :
    ∀ (t : ContTree α) (g : α → ContTree β) (f : BinSeq),
      evalCont (bindCont t g) f = evalCont (g (evalCont t f)) f
  | .ret _, _, _ => rfl
  | .query n k, g, f => evalCont_bindCont (k (f n)) g f

private def compContSeq {Out : Type} : ContTree Out → (Nat → ContTree Bool) → ContTree Out
  | .ret y, _ => .ret y
  | .query n k, H => bindCont (H n) (fun b => compContSeq (k b) H)

private theorem evalCont_compContSeq {Out : Type} :
    ∀ (t : ContTree Out) (H : Nat → ContTree Bool) (f : BinSeq),
      evalCont (compContSeq t H) f = evalCont t (fun m => evalCont (H m) f)
  | .ret _, _, _ => rfl
  | .query n k, H, f => by
      change evalCont (bindCont (H n) (fun b => compContSeq (k b) H)) f =
        evalCont (k (evalCont (H n) f)) (fun m => evalCont (H m) f)
      rw [evalCont_bindCont]
      exact evalCont_compContSeq (k (evalCont (H n) f)) H f

private theorem weihrauch_refl (P : Type2Prob) : WeihrauchLe P P := by
  refine ⟨fun m => .query m .ret, fun b => .ret b, ?_⟩
  intro f hf
  refine ⟨hf, ?_⟩
  intro b hb
  exact hb

private theorem weihrauch_trans (P Q R : Type2Prob)
    (hPQ : WeihrauchLe P Q) (hQR : WeihrauchLe Q R) : WeihrauchLe P R := by
  rcases hPQ with ⟨H1, K1, h1⟩
  rcases hQR with ⟨H2, K2, h2⟩
  refine ⟨fun m => compContSeq (H2 m) H1, fun c => bindCont (compContSeq (K2 c) H1) K1, ?_⟩
  intro f hf
  have hQ := h1 f hf
  have hR := h2 (fun m => evalCont (H1 m) f) hQ.1
  have hSeq : (fun m => evalCont (compContSeq (H2 m) H1) f) =
      (fun m => evalCont (H2 m) (fun k => evalCont (H1 k) f)) := by
    funext m
    exact evalCont_compContSeq (H2 m) H1 f
  rw [hSeq]
  refine ⟨hR.1, ?_⟩
  intro c hc
  have hKb := hR.2 c hc
  have hKc : evalCont (bindCont (compContSeq (K2 c) H1) K1) f =
      evalCont (K1 (evalCont (K2 c) (fun k => evalCont (H1 k) f))) f := by
    rw [evalCont_bindCont, evalCont_compContSeq]
  rw [hKc]
  exact hQ.2 _ hKb

private theorem llpo_le_lpo : WeihrauchLe llpoProb lpoProb := by
  refine ⟨fun m => .query (2 * m) .ret, fun b => .ret (!b), ?_⟩
  intro f hAt
  refine ⟨trivial, ?_⟩
  intro b hb
  constructor
  · intro hnb
    have hbt : b = true := by
      cases b with
      | true => rfl
      | false => cases hnb
    exact hb.2.mp hbt
  · intro hnb
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => cases hnb
    rcases hb.1.mp hbf with ⟨k, hk⟩
    intro j
    cases h : f (2 * j + 1) with
    | true => rfl
    | false =>
        have heq : 2 * k = 2 * j + 1 := hAt (2 * k) (2 * j + 1) hk h
        omega

private theorem atMostOne_exists_odd_true (g : BinSeq) (hAt : AtMostOneFalse g)
    (k : Nat) (hk : g (2 * k) = false) : ∀ j : Nat, g (2 * j + 1) = true := by
  intro j
  cases h : g (2 * j + 1) with
  | true => rfl
  | false =>
      have heq : 2 * k = 2 * j + 1 := hAt (2 * k) (2 * j + 1) hk h
      omega

private theorem atMostOne_exists_even_true (g : BinSeq) (hAt : AtMostOneFalse g)
    (k : Nat) (hk : g (2 * k + 1) = false) : ∀ j : Nat, g (2 * j) = true := by
  intro j
  cases h : g (2 * j) with
  | true => rfl
  | false =>
      have heq : 2 * k + 1 = 2 * j := hAt (2 * k + 1) (2 * j) hk h
      omega

private theorem not_lpo_le_llpo : ¬ WeihrauchLe lpoProb llpoProb := by
  rintro ⟨H, K, hRed⟩
  have h0 := hRed constTrue trivial
  cases hKf : evalCont (K false) constTrue with
  | true =>
      cases hKt : evalCont (K true) constTrue with
      | true =>
          let M := Nat.max (modTrue (K false)) (modTrue (K true))
          let f1 := flipAt M
          have h1 := hRed f1 trivial
          have hKf1 : evalCont (K false) f1 = true :=
            (evalCont_flipAt_eq_constTrue (K false) M (Nat.le_max_left _ _)).trans hKf
          have hKt1 : evalCont (K true) f1 = true :=
            (evalCont_flipAt_eq_constTrue (K true) M (Nat.le_max_right _ _)).trans hKt
          cases Classical.em (∃ k : Nat, evalCont (H (2 * k)) f1 = false) with
          | inl hex =>
              rcases hex with ⟨k, hk⟩
              have hodd := atMostOne_exists_odd_true (fun m => evalCont (H m) f1) h1.1 k hk
              have hSpec : llpoProb.spec (fun m => evalCont (H m) f1) true :=
                ⟨fun hc => (by cases hc), fun _ => hodd⟩
              have hOut := (h1.2 true hSpec).1.mpr ⟨M, flipAt_self M⟩
              rw [hKt1] at hOut
              cases hOut
          | inr hno =>
              have hev : ∀ k : Nat, evalCont (H (2 * k)) f1 = true := by
                intro k
                cases h : evalCont (H (2 * k)) f1 with
                | true => rfl
                | false => exact False.elim (hno ⟨k, h⟩)
              have hSpec : llpoProb.spec (fun m => evalCont (H m) f1) false :=
                ⟨fun _ => hev, fun hc => by cases hc⟩
              have hOut := (h1.2 false hSpec).1.mpr ⟨M, flipAt_self M⟩
              rw [hKf1] at hOut
              cases hOut
      | false =>
          have hNotOdd : ¬ ∀ k : Nat, evalCont (H (2 * k + 1)) constTrue = true := by
            intro hodd
            have hSpec : llpoProb.spec (fun m => evalCont (H m) constTrue) true :=
              ⟨fun hc => (by cases hc), fun _ => hodd⟩
            have hOut := (h0.2 true hSpec).2.mpr (fun _ => rfl)
            rw [hKt] at hOut
            cases hOut
          cases Classical.em (∃ k : Nat, evalCont (H (2 * k + 1)) constTrue = false) with
          | inr hno =>
              apply hNotOdd
              intro k
              cases h : evalCont (H (2 * k + 1)) constTrue with
              | true => rfl
              | false => exact False.elim (hno ⟨k, h⟩)
          | inl hex =>
              rcases hex with ⟨k0, hk0⟩
              let M := Nat.max (modTrue (H (2 * k0 + 1))) (modTrue (K false))
              let f1 := flipAt M
              have h1 := hRed f1 trivial
              have hH1 : evalCont (H (2 * k0 + 1)) f1 = false :=
                (evalCont_flipAt_eq_constTrue (H (2 * k0 + 1)) M (Nat.le_max_left _ _)).trans hk0
              have hev := atMostOne_exists_even_true (fun m => evalCont (H m) f1) h1.1 k0 hH1
              have hSpec : llpoProb.spec (fun m => evalCont (H m) f1) false :=
                ⟨fun _ => hev, fun hc => by cases hc⟩
              have hOut := (h1.2 false hSpec).1.mpr ⟨M, flipAt_self M⟩
              have hKf1 : evalCont (K false) f1 = true :=
                (evalCont_flipAt_eq_constTrue (K false) M (Nat.le_max_right _ _)).trans hKf
              rw [hKf1] at hOut
              cases hOut
  | false =>
      have hNotEv : ¬ ∀ k : Nat, evalCont (H (2 * k)) constTrue = true := by
        intro hev
        have hSpec : llpoProb.spec (fun m => evalCont (H m) constTrue) false :=
          ⟨fun _ => hev, fun hc => by cases hc⟩
        have hOut := (h0.2 false hSpec).2.mpr (fun _ => rfl)
        rw [hKf] at hOut
        cases hOut
      cases Classical.em (∃ k : Nat, evalCont (H (2 * k)) constTrue = false) with
      | inr hno =>
          apply hNotEv
          intro k
          cases h : evalCont (H (2 * k)) constTrue with
          | true => rfl
          | false => exact False.elim (hno ⟨k, h⟩)
      | inl hex =>
          rcases hex with ⟨k0, hk0⟩
          have hodd0 := atMostOne_exists_odd_true (fun m => evalCont (H m) constTrue) h0.1 k0 hk0
          have hSpec0 : llpoProb.spec (fun m => evalCont (H m) constTrue) true :=
            ⟨fun hc => (by cases hc), fun _ => hodd0⟩
          have hKt : evalCont (K true) constTrue = true :=
            (h0.2 true hSpec0).2.mpr (fun _ => rfl)
          let M := Nat.max (modTrue (H (2 * k0))) (modTrue (K true))
          let f1 := flipAt M
          have h1 := hRed f1 trivial
          have hH1 : evalCont (H (2 * k0)) f1 = false :=
            (evalCont_flipAt_eq_constTrue (H (2 * k0)) M (Nat.le_max_left _ _)).trans hk0
          have hodd1 := atMostOne_exists_odd_true (fun m => evalCont (H m) f1) h1.1 k0 hH1
          have hSpec1 : llpoProb.spec (fun m => evalCont (H m) f1) true :=
            ⟨fun hc => (by cases hc), fun _ => hodd1⟩
          have hOut := (h1.2 true hSpec1).1.mpr ⟨M, flipAt_self M⟩
          have hKt1 : evalCont (K true) f1 = true :=
            (evalCont_flipAt_eq_constTrue (K true) M (Nat.le_max_right _ _)).trans hKt
          rw [hKt1] at hOut
          cases hOut

/-! ## 4. Parts 3 & 4: Kleene S8 Oracle Trees and Arithmetical Hierarchy Completeness -/

private def embedCont : ContTree Bool → OracleTree
  | .ret y => .ret y
  | .query n k => .askInput n (fun b => embedCont (k b))

private theorem evalOracle_embedCont (Φ : BinSeq → Bool) :
    ∀ (c : ContTree Bool) (f : BinSeq), evalOracle Φ (embedCont c) f = evalCont c f
  | .ret _, _ => rfl
  | .query n k, f => evalOracle_embedCont Φ (k (f n)) f

private def negOracle : OracleTree → OracleTree
  | .ret y => .ret (!y)
  | .askInput n k => .askInput n (fun b => negOracle (k b))
  | .askOracle seq k => .askOracle seq (fun b => negOracle (k b))

private theorem evalOracle_negOracle (Φ : BinSeq → Bool) :
    ∀ (t : OracleTree) (f : BinSeq), evalOracle Φ (negOracle t) f = !(evalOracle Φ t f)
  | .ret _, _ => rfl
  | .askInput n k, f => evalOracle_negOracle Φ (k (f n)) f
  | .askOracle seq k, f => evalOracle_negOracle Φ (k (Φ (fun m => evalOracle Φ (seq m) f))) f

private def arithToOracle : {k : Nat} → ArithPred k → OracleTree
  | 0, .clopen c => embedCont c
  | _ + 1, .existsNeg g => .askOracle (fun n => negOracle (arithToOracle (g n))) .ret

private theorem evalOracle_arithToOracle :
    ∀ {k : Nat} (P : ArithPred k) (E : BinSeq → Bool),
      IsEFunctional E →
      ∀ f : BinSeq, evalOracle E (arithToOracle P) f = false ↔ evalArith P f
  | 0, .clopen c, E, _, f => by
      change evalOracle E (embedCont c) f = false ↔ evalCont c f = false
      rw [evalOracle_embedCont]
  | _ + 1, .existsNeg g, E, hE, f => by
      change E (fun n => evalOracle E (negOracle (arithToOracle (g n))) f) = false ↔
        ∃ n : Nat, ¬ evalArith (g n) f
      rw [(hE _).1]
      constructor
      · rintro ⟨n, hn⟩
        rw [evalOracle_negOracle] at hn
        refine ⟨n, ?_⟩
        intro hP
        have hf : evalOracle E (arithToOracle (g n)) f = false :=
          (evalOracle_arithToOracle (g n) E hE f).mpr hP
        rw [hf] at hn
        cases hn
      · rintro ⟨n, hnot⟩
        refine ⟨n, ?_⟩
        rw [evalOracle_negOracle]
        cases h : evalOracle E (arithToOracle (g n)) f with
        | true => rfl
        | false => exact False.elim (hnot ((evalOracle_arithToOracle (g n) E hE f).mp h))

private def lpoOracleTree : OracleTree :=
  .askOracle (fun n => .askInput n .ret) .ret

private def llpoOracleTree : OracleTree :=
  .askOracle (fun k => .askInput (2 * k) .ret) (fun b => .ret (!b))

private theorem oracle_realizes_lpo_llpo (E : BinSeq → Bool) (hE : IsEFunctional E) :
    IsEFunctional (evalOracle E lpoOracleTree) ∧ IsLLPOFunctional (evalOracle E llpoOracleTree) := by
  constructor
  · intro f
    exact hE f
  · intro f hAt
    change ((!(E (fun k => f (2 * k)))) = false → ∀ k : Nat, f (2 * k) = true) ∧
      ((!(E (fun k => f (2 * k)))) = true → ∀ k : Nat, f (2 * k + 1) = true)
    constructor
    · intro hf
      have ht : E (fun k => f (2 * k)) = true := by
        cases h : E (fun k => f (2 * k)) with
        | true => rfl
        | false =>
            rw [h] at hf
            cases hf
      exact (hE (fun k => f (2 * k))).2.mp ht
    · intro ht
      have hf : E (fun k => f (2 * k)) = false := by
        cases h : E (fun k => f (2 * k)) with
        | false => rfl
        | true =>
            rw [h] at ht
            cases ht
      rcases (hE (fun k => f (2 * k))).1.mp hf with ⟨k, hk⟩
      exact atMostOne_exists_odd_true f hAt k hk

end OMA.S_mo_406294

theorem OMA.solution : type_of% @OMA.S_mo_406294.main := by
  refine ⟨⟨OMA.S_mo_406294.e_imp_lpo,
      fun h => ⟨OMA.S_mo_406294.lpo_imp_wlpo h, OMA.S_mo_406294.lpo_imp_llpo h⟩,
      fun E hE => ⟨OMA.S_mo_406294.e_imp_wlpo_fun E hE, OMA.S_mo_406294.e_imp_llpo_fun E hE⟩,
      OMA.S_mo_406294.no_cont_E,
      OMA.S_mo_406294.no_cont_LLPO⟩,
    ⟨OMA.S_mo_406294.weihrauch_refl,
      OMA.S_mo_406294.weihrauch_trans,
      OMA.S_mo_406294.llpo_le_lpo,
      OMA.S_mo_406294.not_lpo_le_llpo⟩,
    fun _ P => ⟨OMA.S_mo_406294.arithToOracle P, fun E hE f =>
      OMA.S_mo_406294.evalOracle_arithToOracle P E hE f⟩,
    ⟨fun c => ⟨OMA.S_mo_406294.embedCont c, fun Φ f =>
        OMA.S_mo_406294.evalOracle_embedCont Φ c f⟩,
      ⟨OMA.S_mo_406294.lpoOracleTree, OMA.S_mo_406294.llpoOracleTree,
        OMA.S_mo_406294.oracle_realizes_lpo_llpo⟩⟩⟩
