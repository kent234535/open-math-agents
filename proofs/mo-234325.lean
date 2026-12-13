import OMAStatements.S_mo_234325
import Mathlib.Tactic.Ring

open scoped BigOperators
open OMA.S_mo_234325

/-! ### Part 1: Drinfeld-Stolin correspondence between 2-cocycles and CYBE solutions -/

private lemma sum2_comm {m : ℕ} {M : Type} [AddCommMonoid M]
    (f : Fin m → Fin m → Fin m → Fin m → M) :
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d =
    ∑ c : Fin m, ∑ d : Fin m, ∑ a : Fin m, ∑ b : Fin m, f a b c d := by
  calc
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d
      = ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, ∑ d : Fin m, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, f a b c d := Finset.sum_comm
    _ = ∑ c : Fin m, ∑ a : Fin m, ∑ d : Fin m, ∑ b : Fin m, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin m, ∑ d : Fin m, ∑ a : Fin m, ∑ b : Fin m, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum3_comm {m : ℕ} {M : Type} [AddCommMonoid M]
    (f : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → M) :
    ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, f i j l a b c =
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c := by
  calc
    ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, f i j l a b c
      = ∑ i : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ j : Fin m, ∑ l : Fin m, ∑ c : Fin m, f i j l a b c :=
        Finset.sum_congr rfl fun i _ => sum2_comm (fun j l a b => ∑ c : Fin m, f i j l a b c)
    _ = ∑ i : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by
            calc
              ∑ j : Fin m, ∑ l : Fin m, ∑ c : Fin m, f i j l a b c
                = ∑ j : Fin m, ∑ c : Fin m, ∑ l : Fin m, f i j l a b c :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ c : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c := Finset.sum_comm
    _ = ∑ a : Fin m, ∑ i : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c :=
        Finset.sum_comm
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c :=
        Finset.sum_congr rfl fun a _ => by
          calc
            ∑ i : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c
              = ∑ b : Fin m, ∑ i : Fin m, ∑ c : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c :=
                Finset.sum_comm
            _ = ∑ b : Fin m, ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j l a b c :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum_B_R_skew {k : Type} [Field k] {m : ℕ}
    {B R : Fin m → Fin m → k} (hR : IsSkew R) (hinv : IsMatInv B R) (j p : Fin m) :
    ∑ b : Fin m, B j b * R p b = -(if j = p then 1 else 0) := by
  have h1 : (∑ b : Fin m, B j b * R p b) = -(∑ b : Fin m, B j b * R b p) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [hR p b, mul_neg]
  rw [h1, hinv.1 j p]

private lemma sum_mul_ite_eq {k : Type} [Field k] {m : ℕ} (f : Fin m → k) (i : Fin m) :
    ∑ a : Fin m, f a * (if i = a then 1 else 0) = f i := by
  have h : ∀ a : Fin m, f a * (if i = a then 1 else 0) = if i = a then f a else 0 := by
    intro a
    split_ifs <;> simp
  simp only [h]
  simp

private lemma sum_mul_neg_ite_eq {k : Type} [Field k] {m : ℕ} (f : Fin m → k) (i : Fin m) :
    ∑ a : Fin m, f a * -(if i = a then 1 else 0) = -f i := by
  have h : (∑ a : Fin m, f a * -(if i = a then 1 else 0)) =
      -(∑ a : Fin m, f a * (if i = a then 1 else 0)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h, sum_mul_ite_eq]

private lemma sum_BBB_term1 {k : Type} [Field k] {m : ℕ}
    (L : LieStruct k m) {B R : Fin m → Fin m → k}
    (hB : IsSkew B) (hR : IsSkew R) (hinv : IsMatInv B R) (i j l : Fin m) :
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R p b * R q c * L.c p q a) =
      -(∑ s : Fin m, L.c j l s * B s i) := by
  calc
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R p b * R q c * L.c p q a)
      = ∑ a : Fin m, ∑ p : Fin m, ∑ q : Fin m,
          (B i a * L.c p q a) * (∑ b : Fin m, B j b * R p b) * (∑ c : Fin m, B l c * R q c) := by
          apply Finset.sum_congr rfl; intro a _
          calc
            ∑ b : Fin m, ∑ c : Fin m,
                B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R p b * R q c * L.c p q a)
              = ∑ b : Fin m, ∑ c : Fin m, ∑ p : Fin m, ∑ q : Fin m,
                  B i a * B j b * B l c * (R p b * R q c * L.c p q a) := by
                  simp only [Finset.mul_sum]
            _ = ∑ p : Fin m, ∑ q : Fin m, ∑ b : Fin m, ∑ c : Fin m,
                  B i a * B j b * B l c * (R p b * R q c * L.c p q a) :=
                  sum2_comm (fun b c p q => B i a * B j b * B l c * (R p b * R q c * L.c p q a))
            _ = ∑ p : Fin m, ∑ q : Fin m,
                  (B i a * L.c p q a) * (∑ b : Fin m, B j b * R p b) * (∑ c : Fin m, B l c * R q c) := by
                  apply Finset.sum_congr rfl; intro p _
                  apply Finset.sum_congr rfl; intro q _
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro b _
                  apply Finset.sum_congr rfl; intro c _
                  ring
    _ = ∑ a : Fin m, ∑ p : Fin m, ∑ q : Fin m,
          (B i a * L.c p q a) * -(if j = p then 1 else 0) * -(if l = q then 1 else 0) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          rw [sum_B_R_skew hR hinv j p, sum_B_R_skew hR hinv l q]
    _ = ∑ a : Fin m, ∑ p : Fin m,
          -(B i a * L.c p l a * -(if j = p then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro p _
          exact sum_mul_neg_ite_eq (fun q => (B i a * L.c p q a) * -(if j = p then 1 else 0)) l
    _ = ∑ a : Fin m, B i a * L.c j l a := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_neg_distrib, sum_mul_neg_ite_eq (fun p => B i a * L.c p l a) j, neg_neg]
    _ = -(∑ s : Fin m, L.c j l s * B s i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [hB i s]
          ring

private lemma sum_BBB_term2 {k : Type} [Field k] {m : ℕ}
    (L : LieStruct k m) {B R : Fin m → Fin m → k}
    (hB : IsSkew B) (hR : IsSkew R) (hinv : IsMatInv B R) (i j l : Fin m) :
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R q c * L.c p q b) =
      -(∑ s : Fin m, L.c l i s * B s j) := by
  calc
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R q c * L.c p q b)
      = ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
          (B j b * L.c p q b) * (∑ a : Fin m, B i a * R a p) * (∑ c : Fin m, B l c * R q c) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          calc
            ∑ a : Fin m, ∑ c : Fin m,
                B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R q c * L.c p q b)
              = ∑ a : Fin m, ∑ c : Fin m, ∑ p : Fin m, ∑ q : Fin m,
                  B i a * B j b * B l c * (R a p * R q c * L.c p q b) := by
                  simp only [Finset.mul_sum]
            _ = ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin m, ∑ c : Fin m,
                  B i a * B j b * B l c * (R a p * R q c * L.c p q b) :=
                  sum2_comm (fun a c p q => B i a * B j b * B l c * (R a p * R q c * L.c p q b))
            _ = ∑ p : Fin m, ∑ q : Fin m,
                  (B j b * L.c p q b) * (∑ a : Fin m, B i a * R a p) * (∑ c : Fin m, B l c * R q c) := by
                  apply Finset.sum_congr rfl; intro p _
                  apply Finset.sum_congr rfl; intro q _
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro a _
                  apply Finset.sum_congr rfl; intro c _
                  ring
    _ = ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
          (B j b * L.c p q b) * (if i = p then 1 else 0) * -(if l = q then 1 else 0) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          rw [hinv.1 i p, sum_B_R_skew hR hinv l q]
    _ = ∑ b : Fin m, ∑ p : Fin m,
          -(B j b * L.c p l b * (if i = p then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro p _
          exact sum_mul_neg_ite_eq (fun q => (B j b * L.c p q b) * (if i = p then 1 else 0)) l
    _ = ∑ b : Fin m, -(B j b * L.c i l b) := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_neg_distrib, sum_mul_ite_eq (fun p => B j b * L.c p l b) i]
    _ = -(∑ s : Fin m, L.c l i s * B s j) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [hB j s, L.skew i l s]
          ring

private lemma sum_BBB_term3 {k : Type} [Field k] {m : ℕ}
    (L : LieStruct k m) {B R : Fin m → Fin m → k}
    (hB : IsSkew B) (hinv : IsMatInv B R) (i j l : Fin m) :
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R b q * L.c p q c) =
      -(∑ s : Fin m, L.c i j s * B s l) := by
  calc
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R b q * L.c p q c)
      = ∑ c : Fin m, ∑ p : Fin m, ∑ q : Fin m,
          (B l c * L.c p q c) * (∑ a : Fin m, B i a * R a p) * (∑ b : Fin m, B j b * R b q) := by
          trans (∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m,
            B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R b q * L.c p q c))
          · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          calc
            ∑ a : Fin m, ∑ b : Fin m,
                B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R b q * L.c p q c)
              = ∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
                  B i a * B j b * B l c * (R a p * R b q * L.c p q c) := by
                  simp only [Finset.mul_sum]
            _ = ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin m, ∑ b : Fin m,
                  B i a * B j b * B l c * (R a p * R b q * L.c p q c) :=
                  sum2_comm (fun a b p q => B i a * B j b * B l c * (R a p * R b q * L.c p q c))
            _ = ∑ p : Fin m, ∑ q : Fin m,
                  (B l c * L.c p q c) * (∑ a : Fin m, B i a * R a p) * (∑ b : Fin m, B j b * R b q) := by
                  apply Finset.sum_congr rfl; intro p _
                  apply Finset.sum_congr rfl; intro q _
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro a _
                  apply Finset.sum_congr rfl; intro b _
                  ring
    _ = ∑ c : Fin m, ∑ p : Fin m, ∑ q : Fin m,
          (B l c * L.c p q c) * (if i = p then 1 else 0) * (if j = q then 1 else 0) := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          rw [hinv.1 i p, hinv.1 j q]
    _ = ∑ c : Fin m, ∑ p : Fin m,
          B l c * L.c p j c * (if i = p then 1 else 0) := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro p _
          exact sum_mul_ite_eq (fun q => (B l c * L.c p q c) * (if i = p then 1 else 0)) j
    _ = ∑ c : Fin m, B l c * L.c i j c := by
          apply Finset.sum_congr rfl; intro c _
          exact sum_mul_ite_eq (fun p => B l c * L.c p j c) i
    _ = -(∑ s : Fin m, L.c i j s * B s l) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [hB l s]
          ring

private lemma sum_BBB_cyb {k : Type} [Field k] {m : ℕ}
    (L : LieStruct k m) {B R : Fin m → Fin m → k}
    (hB : IsSkew B) (hR : IsSkew R) (hinv : IsMatInv B R) (i j l : Fin m) :
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      B i a * B j b * B l c *
        (∑ p : Fin m, ∑ q : Fin m,
          (R p b * R q c * L.c p q a +
           R a p * R q c * L.c p q b +
           R a p * R b q * L.c p q c)) =
      -(∑ s : Fin m, (L.c i j s * B s l + L.c j l s * B s i + L.c l i s * B s j)) := by
  have hsplit :
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        B i a * B j b * B l c *
          (∑ p : Fin m, ∑ q : Fin m,
            (R p b * R q c * L.c p q a +
             R a p * R q c * L.c p q b +
             R a p * R b q * L.c p q c))) =
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R p b * R q c * L.c p q a)) +
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R q c * L.c p q b)) +
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        B i a * B j b * B l c * (∑ p : Fin m, ∑ q : Fin m, R a p * R b q * L.c p q c)) := by
    simp only [Finset.sum_add_distrib, mul_add]
  rw [hsplit, sum_BBB_term1 L hB hR hinv i j l, sum_BBB_term2 L hB hR hinv i j l,
    sum_BBB_term3 L hB hinv i j l]
  simp only [Finset.sum_add_distrib]
  ring

private lemma drinfeld_stolin {k : Type} [Field k] {m : ℕ}
    (L : LieStruct k m) (B R : Fin m → Fin m → k)
    (hB : IsSkew B) (hR : IsSkew R) (hinv : IsMatInv B R) :
    Is2Cocycle L B ↔ IsCYBE L R := by
  constructor
  · rintro ⟨_, hcoc⟩
    refine ⟨hR, fun a' b' c' => ?_⟩
    let cyb : Fin m → Fin m → Fin m → k := fun a b c =>
      ∑ p : Fin m, ∑ q : Fin m,
        (R p b * R q c * L.c p q a +
         R a p * R q c * L.c p q b +
         R a p * R b q * L.c p q c)
    have hzero :
        ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          R a' i * R b' j * R c' l *
            (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, B i a * B j b * B l c * cyb a b c) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro l _
      rw [sum_BBB_cyb L hB hR hinv i j l, hcoc i j l, neg_zero, mul_zero]
    have hrec :
        ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          R a' i * R b' j * R c' l *
            (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, B i a * B j b * B l c * cyb a b c) =
          cyb a' b' c' := by
      calc
        ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
            R a' i * R b' j * R c' l *
              (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, B i a * B j b * B l c * cyb a b c)
          = ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
              ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
                R a' i * R b' j * R c' l * (B i a * B j b * B l c * cyb a b c) := by
              simp only [Finset.mul_sum]
        _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
              ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
                R a' i * R b' j * R c' l * (B i a * B j b * B l c * cyb a b c) :=
              sum3_comm (fun i j l a b c =>
                R a' i * R b' j * R c' l * (B i a * B j b * B l c * cyb a b c))
        _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
              cyb a b c * (∑ i : Fin m, R a' i * B i a) *
                (∑ j : Fin m, R b' j * B j b) * (∑ l : Fin m, R c' l * B l c) := by
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro c _
              have hfac :
                  cyb a b c * (∑ i : Fin m, R a' i * B i a) *
                    (∑ j : Fin m, R b' j * B j b) * (∑ l : Fin m, R c' l * B l c) =
                  ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
                    cyb a b c * (R a' i * B i a) * (R b' j * B j b) * (R c' l * B l c) := by
                trans (∑ i : Fin m, (cyb a b c * (R a' i * B i a)) *
                    (∑ j : Fin m, R b' j * B j b) * (∑ l : Fin m, R c' l * B l c))
                · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
                · apply Finset.sum_congr rfl; intro i _
                  trans (∑ j : Fin m, (cyb a b c * (R a' i * B i a) * (R b' j * B j b)) *
                      (∑ l : Fin m, R c' l * B l c))
                  · rw [← Finset.sum_mul, ← Finset.mul_sum]
                  · apply Finset.sum_congr rfl; intro j _
                    rw [Finset.mul_sum]
              rw [hfac]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _
              ring
        _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
              cyb a b c * (if a' = a then 1 else 0) *
                (if b' = b then 1 else 0) * (if c' = c then 1 else 0) := by
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro c _
              rw [hinv.2 a' a, hinv.2 b' b, hinv.2 c' c]
        _ = ∑ a : Fin m, ∑ b : Fin m,
              cyb a b c' * (if a' = a then 1 else 0) * (if b' = b then 1 else 0) := by
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              exact sum_mul_ite_eq (fun c => cyb a b c * (if a' = a then 1 else 0) *
                (if b' = b then 1 else 0)) c'
        _ = ∑ a : Fin m, cyb a b' c' * (if a' = a then 1 else 0) := by
              apply Finset.sum_congr rfl; intro a _
              exact sum_mul_ite_eq (fun b => cyb a b c' * (if a' = a then 1 else 0)) b'
        _ = cyb a' b' c' := sum_mul_ite_eq (fun a => cyb a b' c') a'
    change cyb a' b' c' = 0
    rw [← hrec, hzero]
  · rintro ⟨_, hcyb⟩
    refine ⟨hB, fun i j l => ?_⟩
    have h0 : -(∑ s : Fin m, (L.c i j s * B s l + L.c j l s * B s i + L.c l i s * B s j)) = 0 := by
      rw [← sum_BBB_cyb L hB hR hinv i j l]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      rw [hcyb a b c, mul_zero]
    exact neg_eq_zero.mp h0

/-! ### Part 2: Frobenius coboundary criterion -/

private lemma coboundary_is2Cocycle {k : Type} [Field k] {m : ℕ}
    (L : LieStruct k m) (ℓ : Fin m → k) :
    Is2Cocycle L (coboundaryForm L ℓ) := by
  refine ⟨fun i j => ?_, fun i j l => ?_⟩
  · unfold coboundaryForm
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro s _
    rw [L.skew i j s, neg_mul]
  · unfold coboundaryForm
    calc
      ∑ s : Fin m, (L.c i j s * (∑ t : Fin m, L.c s l t * ℓ t) +
          L.c j l s * (∑ t : Fin m, L.c s i t * ℓ t) +
          L.c l i s * (∑ t : Fin m, L.c s j t * ℓ t))
        = ∑ t : Fin m, (∑ s : Fin m, (L.c i j s * L.c s l t +
            L.c j l s * L.c s i t + L.c l i s * L.c s j t)) * ℓ t := by
            simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            apply Finset.sum_congr rfl; intro s _
            ring
      _ = ∑ t : Fin m, (0 : k) * ℓ t := by
            apply Finset.sum_congr rfl; intro t _
            rw [L.jacobi i j l t]
      _ = 0 := by simp

/-! ### Finite case-split helpers (purely constructive) -/

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  rintro ⟨_ | _ | _, h⟩
  · exact h0
  · exact h1
  · omega

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  rintro ⟨_ | _ | _ | _, h⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  rintro ⟨_ | _ | _ | _ | _, h⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-! ### Part 3: Explicit 2D Stolin Frobenius subalgebra and Jordanian r-matrix in `sl₃(ℚ)` -/

private def c2 (i j s : Fin 2) : ℚ :=
  if i = 0 ∧ j = 1 ∧ s = 1 then 2
  else if i = 1 ∧ j = 0 ∧ s = 1 then -2
  else 0

private def L2 : LieStruct ℚ 2 where
  c := c2
  skew := by
    refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
      (simp [c2]; try ring)
  jacobi := by
    intro i j l t
    rw [Fin.sum_univ_two]
    revert i j l t
    refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
      refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
      (simp [c2]; try ring)

private def e2 (i : Fin 2) : SL3 :=
  match i with
  | ⟨0, _⟩ =>
    { entry := fun u v =>
        if u = 0 ∧ v = 0 then 1
        else if u = 1 ∧ v = 1 then -1
        else 0
      trace_zero := by simp }
  | ⟨1, _⟩ =>
    { entry := fun u v => if u = 0 ∧ v = 1 then 1 else 0
      trace_zero := by simp }

private def ell2 (i : Fin 2) : ℚ := if i = 1 then 1 else 0

private def R2 (i j : Fin 2) : ℚ :=
  if i = 0 ∧ j = 1 then -1 / 2
  else if i = 1 ∧ j = 0 then 1 / 2
  else 0

private lemma isSL3Subalgebra_L2 : IsSL3Subalgebra L2 e2 := by
  refine ⟨fun f hf => ?_, ?_⟩
  · have h0 : f 0 = 0 := by
      have h := hf 0 0
      simp only [Fin.sum_univ_two, e2] at h
      simpa using h
    have h1 : f 1 = 0 := by
      have h := hf 0 1
      simp only [Fin.sum_univ_two, e2] at h
      simpa using h
    exact fin2_forall h0 h1
  · intro i j u v
    dsimp only [sl3Comm]
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    revert i j u v
    refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;>
      (simp [e2, L2, c2]; try ring)

/-! ### Part 4: Explicit 4D Stolin Frobenius subalgebra and 4D r-matrix in `sl₃(ℚ)` -/

private def c4 (i j s : Fin 4) : ℚ :=
  if i = 0 ∧ j = 1 ∧ s = 1 then 2
  else if i = 1 ∧ j = 0 ∧ s = 1 then -2
  else if i = 0 ∧ j = 2 ∧ s = 2 then 1
  else if i = 2 ∧ j = 0 ∧ s = 2 then -1
  else if i = 0 ∧ j = 3 ∧ s = 3 then 1
  else if i = 3 ∧ j = 0 ∧ s = 3 then -1
  else if i = 2 ∧ j = 3 ∧ s = 1 then 1
  else if i = 3 ∧ j = 2 ∧ s = 1 then -1
  else 0

private def L4 : LieStruct ℚ 4 where
  c := c4
  skew := by
    refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
      refine fin4_forall ?_ ?_ ?_ ?_ <;>
      (simp [c4]; try ring)
  jacobi := by
    intro i j l t
    rw [Fin.sum_univ_four]
    revert i j l t
    refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
      refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
      (simp [c4]; try ring)

private def e4 (i : Fin 4) : SL3 :=
  match i with
  | ⟨0, _⟩ =>
    { entry := fun u v =>
        if u = 0 ∧ v = 0 then 1
        else if u = 2 ∧ v = 2 then -1
        else 0
      trace_zero := by simp }
  | ⟨1, _⟩ =>
    { entry := fun u v => if u = 0 ∧ v = 2 then 1 else 0
      trace_zero := by simp }
  | ⟨2, _⟩ =>
    { entry := fun u v => if u = 0 ∧ v = 1 then 1 else 0
      trace_zero := by simp }
  | ⟨3, _⟩ =>
    { entry := fun u v => if u = 1 ∧ v = 2 then 1 else 0
      trace_zero := by simp }

private def ell4 (i : Fin 4) : ℚ := if i = 1 then 1 else 0

private def R4 (i j : Fin 4) : ℚ :=
  if i = 0 ∧ j = 1 then -1 / 2
  else if i = 1 ∧ j = 0 then 1 / 2
  else if i = 2 ∧ j = 3 then -1
  else if i = 3 ∧ j = 2 then 1
  else 0

private lemma isSL3Subalgebra_L4 : IsSL3Subalgebra L4 e4 := by
  refine ⟨fun f hf => ?_, ?_⟩
  · have h0 : f 0 = 0 := by
      have h := hf 0 0
      simp only [Fin.sum_univ_four, e4] at h
      simpa using h
    have h1 : f 1 = 0 := by
      have h := hf 0 2
      simp only [Fin.sum_univ_four, e4] at h
      simpa using h
    have h2 : f 2 = 0 := by
      have h := hf 0 1
      simp only [Fin.sum_univ_four, e4] at h
      simpa using h
    have h3 : f 3 = 0 := by
      have h := hf 1 2
      simp only [Fin.sum_univ_four, e4] at h
      simpa using h
    exact fin4_forall h0 h1 h2 h3
  · intro i j u v
    dsimp only [sl3Comm]
    rw [Fin.sum_univ_three, Fin.sum_univ_four]
    revert i j u v
    refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;>
      (simp [e4, L4, c4]; try ring)

theorem OMA.solution : type_of% @OMA.S_mo_234325.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ m L B R hB hR hinv
    exact drinfeld_stolin L B R hB hR hinv
  · intro k _ m L ℓ
    have hcoc := coboundary_is2Cocycle L ℓ
    exact ⟨hcoc, fun R hR hinv => (drinfeld_stolin L (coboundaryForm L ℓ) R hcoc.1 hR hinv).mp hcoc⟩
  · have hskew2 : IsSkew R2 := by
      refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;> (simp [R2]; try ring)
    have hinv2 : IsMatInv (coboundaryForm L2 ell2) R2 := by
      refine ⟨?_, ?_⟩
      · intro i j
        rw [Fin.sum_univ_two]
        simp only [coboundaryForm, Fin.sum_univ_two]
        revert i j
        refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
          (simp [L2, c2, ell2, R2]; try ring)
      · intro i j
        rw [Fin.sum_univ_two]
        simp only [coboundaryForm, Fin.sum_univ_two]
        revert i j
        refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
          (simp [L2, c2, ell2, R2]; try ring)
    have hcoc2 := coboundary_is2Cocycle L2 ell2
    exact ⟨L2, e2, ell2, R2, isSL3Subalgebra_L2, hskew2, hinv2,
      (drinfeld_stolin L2 (coboundaryForm L2 ell2) R2 hcoc2.1 hskew2 hinv2).mp hcoc2⟩
  · have hskew4 : IsSkew R4 := by
      refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;> (simp [R4]; try ring)
    have hinv4 : IsMatInv (coboundaryForm L4 ell4) R4 := by
      refine ⟨?_, ?_⟩
      · intro i j
        rw [Fin.sum_univ_four]
        simp only [coboundaryForm, Fin.sum_univ_four]
        revert i j
        refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
          (simp [L4, c4, ell4, R4]; try ring)
      · intro i j
        rw [Fin.sum_univ_four]
        simp only [coboundaryForm, Fin.sum_univ_four]
        revert i j
        refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
          (simp [L4, c4, ell4, R4]; try ring)
    have hcoc4 := coboundary_is2Cocycle L4 ell4
    exact ⟨L4, e4, ell4, R4, isSL3Subalgebra_L4, hskew4, hinv4,
      (drinfeld_stolin L4 (coboundaryForm L4 ell4) R4 hcoc4.1 hskew4 hinv4).mp hcoc4⟩
