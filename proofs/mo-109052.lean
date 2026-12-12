import OMAStatements.S_mo_109052

namespace OMA.P_mo_109052

open OMA.S_mo_109052

/-! ### Part 1: Riemann–Hurwitz genus law -/

private theorem euler_char_genus :
    ∀ g h k : Nat, 1 ≤ k → 1 ≤ h →
      (eulerChar g = (k : Int) * eulerChar h ↔ g = 1 + k * (h - 1)) := by
  intro g h k _ hh
  unfold eulerChar
  have h1 : (h : Int) = ((h - 1 : Nat) : Int) + 1 := by omega
  have hmul : (k : Int) * (2 - 2 * (h : Int)) = -2 * (((k * (h - 1) : Nat) : Int)) := by
    rw [h1, Int.natCast_mul]
    have h2 : 2 - 2 * (((h - 1 : Nat) : Int) + 1) = -2 * ((h - 1 : Nat) : Int) := by omega
    rw [h2, ← Int.mul_assoc, Int.mul_comm (k : Int) (-2), Int.mul_assoc]
  rw [hmul]
  omega

/-! ### Part 2: Explicit `V₄`-cover `Σ_5 → Σ_2` and non-cyclicity -/

private theorem v4Mul_self (x : Bool × Bool) : v4Mul x x = (false, false) := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem v4Mul_false_left (x : Bool × Bool) : v4Mul (false, false) x = x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem v4Mul_eq_false_imp_eq {x y : Bool × Bool} (h : v4Mul x y = (false, false)) :
    x = y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases h

private theorem v4_hom_zero (f : Int → Bool × Bool)
    (hf : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) :
    f 0 = (false, false) := by
  have h0 : f (0 + 0) = v4Mul (f 0) (f 0) := hf 0 0
  rw [Int.add_zero, v4Mul_self] at h0
  exact h0

private theorem v4_hom_nat_range (f : Int → Bool × Bool)
    (hf : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) :
    ∀ n : Nat, f (n : Int) = (false, false) ∨ f (n : Int) = f 1
  | 0 => Or.inl (v4_hom_zero f hf)
  | n + 1 => by
    have hstep : f (((n + 1 : Nat) : Int)) = v4Mul (f (n : Int)) (f 1) := by
      have heq : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
      rw [heq]
      exact hf (n : Int) 1
    rw [hstep]
    cases v4_hom_nat_range f hf n with
    | inl h0 =>
      rw [h0, v4Mul_false_left]
      exact Or.inr rfl
    | inr h1 =>
      rw [h1, v4Mul_self]
      exact Or.inl rfl

private theorem v4_hom_range (f : Int → Bool × Bool)
    (hf : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) :
    ∀ n : Int, f n = (false, false) ∨ f n = f 1
  | Int.ofNat n => v4_hom_nat_range f hf n
  | Int.negSucc k => by
    have hsum : Int.negSucc k + Int.ofNat (k + 1) = 0 := by
      change -((k + 1 : Nat) : Int) + ((k + 1 : Nat) : Int) = 0
      omega
    have hmul : v4Mul (f (Int.negSucc k)) (f (Int.ofNat (k + 1))) = (false, false) := by
      rw [← hf, hsum, v4_hom_zero f hf]
    have heq : f (Int.negSucc k) = f (Int.ofNat (k + 1)) := v4Mul_eq_false_imp_eq hmul
    rw [heq]
    exact v4_hom_nat_range f hf (k + 1)

private theorem v4_cover_and_noncyclic :
    v4Mul (v4Comm (true, false) (false, false)) (v4Comm (false, true) (false, false)) =
      (false, false) ∧
    eulerChar 5 = 4 * eulerChar 2 ∧
    (∀ x : Bool × Bool, ∃ i j : Bool,
      x = v4Mul (if i then (true, false) else (false, false))
                (if j then (false, true) else (false, false))) ∧
    (∀ f : Int → Bool × Bool,
      (∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) →
      ¬ ∀ y : Bool × Bool, ∃ n : Int, f n = y) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rintro ⟨a, b⟩
    exact ⟨a, b, by cases a <;> cases b <;> rfl⟩
  · intro f hf hsurj
    rcases hsurj (true, false) with ⟨n1, hn1⟩
    rcases hsurj (false, true) with ⟨n2, hn2⟩
    have h1 : f 1 = (true, false) := by
      cases v4_hom_range f hf n1 with
      | inl h => rw [hn1] at h; cases h
      | inr h => rw [← h, hn1]
    have h2 : f 1 = (false, true) := by
      cases v4_hom_range f hf n2 with
      | inl h => rw [hn2] at h; cases h
      | inr h => rw [← h, hn2]
    rw [h1] at h2
    cases h2

/-! ### Part 3: Explicit `S₃`-cover `Σ_7 → Σ_2` and non-abelian obstruction -/

private theorem s3_cover_and_noncyclic :
    s3Mul (s3Comm .s .e) (s3Comm .r .e) = .e ∧
    eulerChar 7 = 6 * eulerChar 2 ∧
    s3Mul .s .r ≠ s3Mul .r .s ∧
    (∀ x : S3, ∃ i : Bool, ∃ j : Fin 3,
      x = s3Mul (if i then .s else .e)
                (match j.1 with | 0 => .e | 1 => .r | _ => .r2)) ∧
    (∀ f : Int → S3,
      (∀ m n : Int, f (m + n) = s3Mul (f m) (f n)) →
      ¬ ∀ y : S3, ∃ n : Int, f n = y) := by
  refine ⟨rfl, rfl, (fun h => by cases h), ?_, ?_⟩
  · intro x
    cases x with
    | e => exact ⟨false, ⟨0, by omega⟩, rfl⟩
    | r => exact ⟨false, ⟨1, by omega⟩, rfl⟩
    | r2 => exact ⟨false, ⟨2, by omega⟩, rfl⟩
    | s => exact ⟨true, ⟨0, by omega⟩, rfl⟩
    | sr => exact ⟨true, ⟨1, by omega⟩, rfl⟩
    | sr2 => exact ⟨true, ⟨2, by omega⟩, rfl⟩
  · intro f hf hsurj
    rcases hsurj .s with ⟨m, hm⟩
    rcases hsurj .r with ⟨n, hn⟩
    have hcomm : s3Mul .s .r = s3Mul .r .s := by
      rw [← hm, ← hn, ← hf m n, Int.add_comm m n, hf n m]
    cases hcomm

end OMA.P_mo_109052

open OMA.S_mo_109052 OMA.P_mo_109052 in
theorem OMA.solution : type_of% @OMA.S_mo_109052.main :=
  ⟨euler_char_genus,
   v4_cover_and_noncyclic,
   s3_cover_and_noncyclic⟩
