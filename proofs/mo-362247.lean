import OMAStatements.S_mo_362247

/-!
# Proof of `mo-362247`: Restricted Wreath Product $\mathbb{Z}_n \wr \mathbb{Z}^k$ and Jiang-Type Obstructions

Constructive proof (zero `Classical.choice`, zero extra imports) of all five parts of
`OMA.S_mo_362247.main` for all $n \ge 2$ and $k \ge 1$:

1. **Trivial center**: Any central element $(f, t)$ has shift-invariant finite support (forcing
   $f = 0$) and commutes with $(\delta_0, 0)$ (forcing $t = 0$).
2. **Non-nilpotency and torsion**: The element $a_0 = (\delta_0, 0)$ has exact order $n$, and
   the iterated commutators $a_{m+1} = [a_m, (0, e_0)] \in \gamma_{m+2}(G)$ satisfy
   $a_m(m e_0) = (-1)^m \not\equiv 0 \pmod n$, so $\gamma_{m+1}(G) \neq \{1\}$ for all $m$.
3. **Infinite Reidemeister number of $\mathrm{id}$**: The elements $(0, t e_0)$ ($t \in \mathbb{Z}$)
   have distinct $\mathbb{Z}^k$-projections, hence lie in distinct conjugacy classes.
4. **Endomorphism with exact Reidemeister number $n$**: The shift-invariant coordinate sum
   $\sigma : \bigoplus \mathbb{Z}_n \to \mathbb{Z}_n$ lifts to $\varphi(f, t) = (\sigma(f)\delta_0, 0)$,
   whose twisted conjugacy classes are classified by $\sigma$ (with witness $g = y x^{-1}$
   whenever $\sigma(x) = \sigma(y)$).
5. **Non-isomorphism with $\mathbb{Z}_n \operatorname{Wr} \mathbb{Z}^k$**: The constant-lamp
   element $(1, 0)$ is nontrivial and central in $\mathbb{Z}_n \operatorname{Wr} \mathbb{Z}^k$,
   whereas $Z(\mathbb{Z}_n \wr \mathbb{Z}^k) = \{1\}$.
-/

namespace OMA.P_mo_362247

open OMA.S_mo_362247

private lemma addMod_comm {n : Nat} (hn : 0 < n) (a b : Fin n) :
    addMod hn a b = addMod hn b a := by
  apply Fin.ext
  simp [addMod, Nat.add_comm]

private lemma addMod_assoc {n : Nat} (hn : 0 < n) (a b c : Fin n) :
    addMod hn (addMod hn a b) c = addMod hn a (addMod hn b c) := by
  apply Fin.ext
  simp [addMod, Nat.add_assoc]

private lemma addMod_zero_left {n : Nat} (hn : 0 < n) (a : Fin n) :
    addMod hn ⟨0, hn⟩ a = a := by
  apply Fin.ext
  simp [addMod, Nat.mod_eq_of_lt a.isLt]

private lemma addMod_zero_right {n : Nat} (hn : 0 < n) (a : Fin n) :
    addMod hn a ⟨0, hn⟩ = a := by
  apply Fin.ext
  simp [addMod, Nat.mod_eq_of_lt a.isLt]

private lemma addMod_neg_left {n : Nat} (hn : 0 < n) (a : Fin n) :
    addMod hn (negMod hn a) a = ⟨0, hn⟩ := by
  apply Fin.ext
  dsimp [addMod, negMod]
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

private lemma addMod_neg_right {n : Nat} (hn : 0 < n) (a : Fin n) :
    addMod hn a (negMod hn a) = ⟨0, hn⟩ := by
  rw [addMod_comm, addMod_neg_left]

private lemma negMod_zero {n : Nat} (hn : 0 < n) :
    negMod hn ⟨0, hn⟩ = ⟨0, hn⟩ := by
  apply Fin.ext
  simp [negMod]

private lemma negMod_negMod {n : Nat} (hn : 0 < n) (a : Fin n) :
    negMod hn (negMod hn a) = a := by
  apply Fin.ext
  dsimp [negMod]
  have ha : a.val < n := a.isLt
  by_cases h0 : a.val = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega : n - a.val < n)]
    have hsub : n - (n - a.val) = a.val := by omega
    rw [hsub, Nat.mod_eq_of_lt ha]

private lemma negMod_ne_zero {n : Nat} (hn : 0 < n) {a : Fin n} (ha : a ≠ ⟨0, hn⟩) :
    negMod hn a ≠ ⟨0, hn⟩ := by
  intro h
  have hval : (negMod hn a).val = 0 := congrArg Fin.val h
  dsimp [negMod] at hval
  have ha0 : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
  have hlt : n - a.val < n := by have := a.isLt; omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  have := a.isLt
  omega

private lemma evalList_append {n k : Nat} (hn : 0 < n)
    (L₁ L₂ : List (Lattice k × Fin n)) (x : Lattice k) :
    evalList hn (L₁ ++ L₂) x = addMod hn (evalList hn L₁ x) (evalList hn L₂ x) := by
  induction L₁ with
  | nil => exact (addMod_zero_left hn _).symm
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.cons_append, evalList]
    by_cases h : ∀ i : Fin k, y i = x i
    · rw [if_pos h, if_pos h, ih, addMod_assoc]
    · rw [if_neg h, if_neg h, ih]

private lemma evalList_map_shift {n k : Nat} (hn : 0 < n)
    (t : Lattice k) (L : List (Lattice k × Fin n)) (x : Lattice k) :
    evalList hn (L.map fun p => (fun i => p.1 i + t i, p.2)) x =
      evalList hn L (fun i => x i - t i) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.map_cons, evalList]
    have heq : (∀ i : Fin k, y i + t i = x i) ↔ (∀ i : Fin k, y i = x i - t i) := by
      constructor
      · intro h i; have := h i; omega
      · intro h i; have := h i; omega
    by_cases h : ∀ i : Fin k, y i = x i - t i
    · rw [if_pos (heq.mpr h), if_pos h, ih]
    · rw [if_neg (fun hh => h (heq.mp hh)), if_neg h, ih]

private lemma evalList_map_neg {n k : Nat} (hn : 0 < n)
    (L : List (Lattice k × Fin n)) (x : Lattice k) :
    evalList hn (L.map fun p => (p.1, negMod hn p.2)) x = negMod hn (evalList hn L x) := by
  induction L with
  | nil => exact (negMod_zero hn).symm
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.map_cons, evalList]
    by_cases h : ∀ i : Fin k, y i = x i
    · rw [if_pos h, if_pos h, ih]
      apply Fin.ext
      dsimp [addMod, negMod]
      have ha : a.val < n := a.isLt
      have hb : (evalList hn rest x).val < n := (evalList hn rest x).isLt
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      by_cases hlt : a.val + (evalList hn rest x).val < n
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : n - a.val + (n - (evalList hn rest x).val) =
            (n - (a.val + (evalList hn rest x).val)) + n := by omega
        rw [h1, Nat.add_mod_right]
      · have hsub : (a.val + (evalList hn rest x).val) % n =
            a.val + (evalList hn rest x).val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        have h1 : n - a.val + (n - (evalList hn rest x).val) =
            n - (a.val + (evalList hn rest x).val - n) := by omega
        rw [h1]
    · rw [if_neg h, if_neg h, ih]

private def evalDS {n k : Nat} {hn : 0 < n} (q : DirectSumZn n k hn) (x : Lattice k) : Fin n :=
  Quot.lift (fun L => evalList hn L x) (fun _ _ h => h x) q

private lemma ds_ext {n k : Nat} {hn : 0 < n} {q₁ q₂ : DirectSumZn n k hn}
    (h : ∀ x, evalDS q₁ x = evalDS q₂ x) : q₁ = q₂ := by
  induction q₁ using Quot.ind with | _ L₁ =>
  induction q₂ using Quot.ind with | _ L₂ =>
  exact Quot.sound h

private lemma rw_ext {n k : Nat} {hn : 0 < n} {a b : RestrictedWreath n k hn}
    (hl : ∀ x, evalDS a.lamp x = evalDS b.lamp x) (hs : a.shift = b.shift) : a = b := by
  rcases a with ⟨la, sa⟩; rcases b with ⟨lb, sb⟩
  congr 1
  exact ds_ext hl

private lemma evalDS_mul {n k : Nat} {hn : 0 < n}
    (a b : RestrictedWreath n k hn) (x : Lattice k) :
    evalDS (a * b).lamp x =
      addMod hn (evalDS a.lamp x) (evalDS b.lamp (fun i => x i - a.shift i)) := by
  rcases a with ⟨la, sa⟩; rcases b with ⟨lb, sb⟩
  induction la using Quot.ind with | _ La =>
  induction lb using Quot.ind with | _ Lb =>
  change evalList hn (La ++ Lb.map fun p => (fun i => p.1 i + sa i, p.2)) x =
    addMod hn (evalList hn La x) (evalList hn Lb (fun i => x i - sa i))
  rw [evalList_append, evalList_map_shift]

private lemma evalDS_one {n k : Nat} {hn : 0 < n} (x : Lattice k) :
    evalDS (1 : RestrictedWreath n k hn).lamp x = ⟨0, hn⟩ :=
  rfl

private lemma evalDS_inv {n k : Nat} {hn : 0 < n}
    (a : RestrictedWreath n k hn) (x : Lattice k) :
    evalDS a⁻¹.lamp x = negMod hn (evalDS a.lamp (fun i => x i + a.shift i)) := by
  rcases a with ⟨la, sa⟩
  induction la using Quot.ind with | _ La =>
  change evalList hn ((La.map fun p => (p.1, negMod hn p.2)).map
      fun p => (fun i => p.1 i + -sa i, p.2)) x =
    negMod hn (evalList hn La (fun i => x i + sa i))
  rw [evalList_map_shift, evalList_map_neg]
  have hsub : (fun i => x i - -sa i) = (fun i => x i + sa i) := by funext i; omega
  rw [hsub]

private lemma shift_mul {n k : Nat} {hn : 0 < n}
    (a b : RestrictedWreath n k hn) :
    (a * b).shift = fun i => a.shift i + b.shift i :=
  rfl

private lemma shift_one {n k : Nat} {hn : 0 < n} :
    (1 : RestrictedWreath n k hn).shift = fun _ => 0 :=
  rfl

private lemma shift_inv {n k : Nat} {hn : 0 < n}
    (a : RestrictedWreath n k hn) :
    a⁻¹.shift = fun i => -a.shift i :=
  rfl

private def zeroLat (k : Nat) : Lattice k := fun _ => 0

private def scaleE0 {k : Nat} (t : Int) : Lattice k :=
  fun i => if i.val = 0 then t else 0

private def delta {n k : Nat} (hn : 0 < n) (x₀ : Lattice k) (a : Fin n) : DirectSumZn n k hn :=
  Quot.mk (lampEquiv n k hn) [(x₀, a)]

private lemma evalDS_delta {n k : Nat} (hn : 0 < n) (x₀ x : Lattice k) (a : Fin n) :
    evalDS (delta hn x₀ a) x = if ∀ i : Fin k, x₀ i = x i then a else ⟨0, hn⟩ := by
  change evalList hn [(x₀, a)] x = _
  dsimp [evalList]
  by_cases h : ∀ i : Fin k, x₀ i = x i
  · rw [if_pos h, if_pos h, addMod_zero_right]
  · rw [if_neg h, if_neg h]

private def maxCoord0 {n k : Nat} (hk : 1 ≤ k) : List (Lattice k × Fin n) → Int
  | [] => 0
  | (y, _) :: rest => if y ⟨0, hk⟩ ≤ maxCoord0 hk rest then maxCoord0 hk rest else y ⟨0, hk⟩

private lemma evalList_eq_zero_of_gt_maxCoord0 {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k)
    (L : List (Lattice k × Fin n)) (x : Lattice k) (hx : maxCoord0 hk L < x ⟨0, hk⟩) :
    evalList hn L x = ⟨0, hn⟩ := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [maxCoord0] at hx
    have hy : y ⟨0, hk⟩ < x ⟨0, hk⟩ := by split at hx <;> omega
    have hrest : maxCoord0 hk rest < x ⟨0, hk⟩ := by split at hx <;> omega
    dsimp [evalList]
    have hne : ¬ ∀ i : Fin k, y i = x i := fun h => by
      have := h ⟨0, hk⟩; omega
    rw [if_neg hne]
    exact ih hrest

-- Part 1: Trivial center of RestrictedWreath n k
private lemma center_trivial {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    ∀ z : RestrictedWreath n k hn0,
      (∀ g : RestrictedWreath n k hn0, z * g = g * z) → z = 1 := by
  intro hn0 z hz
  have hlamp : ∀ x : Lattice k, evalDS z.lamp x = ⟨0, hn0⟩ := by
    rcases z with ⟨lz, sz⟩
    induction lz using Quot.ind with | _ L =>
    intro x
    let M : Int := maxCoord0 hk L + 1
    let s : Lattice k := fun i => if i.val = 0 then x ⟨0, hk⟩ - M else 0
    have hcomm := hz ⟨Quot.mk (lampEquiv n k hn0) [], s⟩
    have heval := congrArg (fun w : RestrictedWreath n k hn0 => evalDS w.lamp x) hcomm
    simp only [evalDS_mul] at heval
    have hzero : evalDS (Quot.mk (lampEquiv n k hn0) [] : DirectSumZn n k hn0)
        (fun i => x i - sz i) = ⟨0, hn0⟩ := rfl
    have hzero2 : evalDS (Quot.mk (lampEquiv n k hn0) [] : DirectSumZn n k hn0) x =
        ⟨0, hn0⟩ := rfl
    rw [hzero, addMod_zero_right, hzero2, addMod_zero_left] at heval
    rw [heval]
    apply evalList_eq_zero_of_gt_maxCoord0 hn0 hk L
    dsimp [s, M]
    omega
  have hshift : z.shift = zeroLat k := by
    have hn1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
    let g : RestrictedWreath n k hn0 := ⟨delta hn0 (zeroLat k) ⟨1, hn1⟩, zeroLat k⟩
    have hcomm := hz g
    have heval := congrArg (fun w : RestrictedWreath n k hn0 => evalDS w.lamp z.shift) hcomm
    simp only [evalDS_mul, hlamp, addMod_zero_left, addMod_zero_right] at heval
    have hsub : (fun i => z.shift i - z.shift i) = zeroLat k := by
      funext i; dsimp [zeroLat]; omega
    rw [hsub] at heval
    change evalDS (delta hn0 (zeroLat k) ⟨1, hn1⟩) (zeroLat k) =
      evalDS (delta hn0 (zeroLat k) ⟨1, hn1⟩) z.shift at heval
    rw [evalDS_delta, evalDS_delta] at heval
    rw [if_pos (fun _ => rfl)] at heval
    split at heval
    · next h => funext i; exact (h i).symm
    · have hval : (1 : Nat) = 0 := congrArg Fin.val heval; omega
  apply rw_ext
  · intro x; rw [hlamp x, evalDS_one]
  · exact hshift

-- Part 2a: Exact order n torsion element
private lemma pow_delta_eval {n k : Nat} (hn : 2 ≤ n) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    let hn1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
    let a : RestrictedWreath n k hn0 := ⟨delta hn0 (zeroLat k) ⟨1, hn1⟩, zeroLat k⟩
    ∀ m : Nat,
      (∀ x : Lattice k, evalDS (a ^ m).lamp x =
        if ∀ i : Fin k, zeroLat k i = x i then ⟨m % n, Nat.mod_lt _ hn0⟩ else ⟨0, hn0⟩) ∧
      (a ^ m).shift = zeroLat k := by
  intro hn0 hn1 a m
  induction m with
  | zero =>
    constructor
    · intro x
      rw [pow_zero, evalDS_one]
      by_cases h : ∀ i : Fin k, zeroLat k i = x i
      · rw [if_pos h]; apply Fin.ext; simp
      · rw [if_neg h]
    · rw [pow_zero]; rfl
  | succ m ih =>
    rcases ih with ⟨ih_lamp, ih_shift⟩
    rw [pow_succ]
    constructor
    · intro x
      rw [evalDS_mul, ih_lamp, ih_shift]
      have hsub : (fun i => x i - zeroLat k i) = x := by funext i; dsimp [zeroLat]; omega
      rw [hsub]
      change addMod hn0
          (if ∀ i : Fin k, zeroLat k i = x i then ⟨m % n, Nat.mod_lt _ hn0⟩ else ⟨0, hn0⟩)
          (evalDS (delta hn0 (zeroLat k) ⟨1, hn1⟩) x) = _
      rw [evalDS_delta]
      by_cases h : ∀ i : Fin k, zeroLat k i = x i
      · rw [if_pos h, if_pos h, if_pos h]
        apply Fin.ext
        dsimp [addMod]
        rw [Nat.mod_add_mod]
      · rw [if_neg h, if_neg h, if_neg h, addMod_zero_left]
    · rw [shift_mul, ih_shift]; funext i; dsimp [a, zeroLat]

private lemma exists_order_n {n k : Nat} (hn : 2 ≤ n) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    ∃ a : RestrictedWreath n k hn0,
      a ^ n = 1 ∧ ∀ m : Nat, 0 < m → m < n → a ^ m ≠ 1 := by
  intro hn0
  have hn1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
  refine ⟨⟨delta hn0 (zeroLat k) ⟨1, hn1⟩, zeroLat k⟩, ?_, ?_⟩
  · have h := pow_delta_eval (k := k) hn n
    apply rw_ext
    · intro x
      rw [h.1 x, evalDS_one]
      by_cases hx : ∀ i : Fin k, zeroLat k i = x i
      · rw [if_pos hx]; apply Fin.ext; simp
      · rw [if_neg hx]
    · exact h.2
  · intro m hm0 hmn heq
    have h := pow_delta_eval (k := k) hn m
    have heval := congrArg (fun w : RestrictedWreath n k hn0 => evalDS w.lamp (zeroLat k)) heq
    rw [h.1 (zeroLat k), if_pos (fun _ => rfl), evalDS_one] at heval
    have hval : m % n = 0 := congrArg Fin.val heval
    rw [Nat.mod_eq_of_lt hmn] at hval
    omega

-- Part 2b: Non-nilpotency via iterated commutators
private def commSeq {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Nat → RestrictedWreath n k (Nat.lt_of_lt_of_le (by decide) hn)
  | 0 => ⟨delta (Nat.lt_of_lt_of_le (by decide) hn) (zeroLat k)
      ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩, zeroLat k⟩
  | m + 1 =>
      let b : RestrictedWreath n k (Nat.lt_of_lt_of_le (by decide) hn) :=
        ⟨Quot.mk (lampEquiv n k _) [], scaleE0 (k := k) 1⟩
      commSeq hn hk m * b * (commSeq hn hk m)⁻¹ * b⁻¹

private lemma commSeq_mem_lowerCentral {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∀ m : Nat, LowerCentral m (commSeq hn hk m)
  | 0 => LowerCentral.base _
  | m + 1 => LowerCentral.comm (commSeq_mem_lowerCentral hn hk m) _

private lemma commSeq_spec {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    let hn1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
    ∀ m : Nat,
      (commSeq hn hk m).shift = zeroLat k ∧
      (∀ x : Lattice k, (m : Int) < x ⟨0, hk⟩ → evalDS (commSeq hn hk m).lamp x = ⟨0, hn0⟩) ∧
      evalDS (commSeq hn hk m).lamp (scaleE0 (k := k) (m : Int)) =
        if m % 2 = 0 then ⟨1, hn1⟩ else negMod hn0 ⟨1, hn1⟩ := by
  intro hn0 hn1 m
  induction m with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx
      change evalDS (delta hn0 (zeroLat k) ⟨1, hn1⟩) x = ⟨0, hn0⟩
      rw [evalDS_delta]
      have hne : ¬ ∀ i : Fin k, zeroLat k i = x i := fun h => by
        have := h ⟨0, hk⟩; dsimp [zeroLat] at this; omega
      rw [if_neg hne]
    · change evalDS (delta hn0 (zeroLat k) ⟨1, hn1⟩) (scaleE0 (k := k) 0) = _
      rw [evalDS_delta]
      have heq : ∀ i : Fin k, zeroLat k i = scaleE0 (k := k) 0 i := by
        intro i; dsimp [zeroLat, scaleE0]; split <;> rfl
      rw [if_pos heq]
      rfl
  | succ m ih =>
    rcases ih with ⟨ih_shift, ih_gt, ih_at⟩
    let a := commSeq hn hk m
    let b : RestrictedWreath n k hn0 := ⟨Quot.mk (lampEquiv n k hn0) [], scaleE0 (k := k) 1⟩
    have hshift : (commSeq hn hk (m + 1)).shift = zeroLat k := by
      change (a * b * a⁻¹ * b⁻¹).shift = zeroLat k
      funext i
      simp only [shift_mul, shift_inv, a, b, ih_shift, zeroLat]
      omega
    have heval_step : ∀ x : Lattice k,
        evalDS (commSeq hn hk (m + 1)).lamp x =
          addMod hn0 (evalDS a.lamp x)
            (negMod hn0 (evalDS a.lamp (fun i => x i - scaleE0 (k := k) 1 i))) := by
      intro x
      change evalDS (a * b * a⁻¹ * b⁻¹).lamp x = _
      have hb_eval : ∀ y : Lattice k, evalDS b.lamp y = ⟨0, hn0⟩ := fun _ => rfl
      have hbinv_eval : ∀ y : Lattice k, evalDS b⁻¹.lamp y = ⟨0, hn0⟩ := by
        intro y; rw [evalDS_inv, hb_eval, negMod_zero]
      rw [evalDS_mul, hbinv_eval, addMod_zero_right]
      rw [evalDS_mul, evalDS_mul, hb_eval, addMod_zero_right, evalDS_inv]
      have hsab : (a * b).shift = scaleE0 (k := k) 1 := by
        funext i; simp only [shift_mul, a, b, ih_shift, zeroLat]; omega
      rw [hsab, ih_shift]
      have hadd0 : (fun i => x i - scaleE0 (k := k) 1 i + zeroLat k i) =
          (fun i => x i - scaleE0 (k := k) 1 i) := by
        funext i; dsimp [zeroLat]; omega
      rw [hadd0]
    refine ⟨hshift, ?_, ?_⟩
    · intro x hx
      rw [heval_step]
      have hx1 : (m : Int) < x ⟨0, hk⟩ := by omega
      have hx2 : (m : Int) < (fun i => x i - scaleE0 (k := k) 1 i) ⟨0, hk⟩ := by
        dsimp [scaleE0]; omega
      rw [ih_gt x hx1, ih_gt _ hx2, negMod_zero, addMod_zero_left]
    · rw [heval_step]
      have hx1 : (m : Int) < scaleE0 (k := k) ((m + 1 : Nat) : Int) ⟨0, hk⟩ := by
        dsimp [scaleE0]; omega
      have hsub : (fun i => scaleE0 (k := k) ((m + 1 : Nat) : Int) i - scaleE0 (k := k) 1 i) =
          scaleE0 (k := k) (m : Int) := by
        funext i; dsimp [scaleE0]
        by_cases hi : i.val = 0
        · rw [if_pos hi, if_pos hi, if_pos hi]; omega
        · rw [if_neg hi, if_neg hi, if_neg hi]; omega
      rw [ih_gt _ hx1, addMod_zero_left, hsub, ih_at]
      by_cases hp : m % 2 = 0
      · have hp' : (m + 1) % 2 ≠ 0 := by omega
        rw [if_pos hp, if_neg hp']
      · have hp' : (m + 1) % 2 = 0 := by omega
        rw [if_neg hp, if_pos hp', negMod_negMod]

private lemma not_nilpotent {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsNilpotentGroup (RestrictedWreath n k (Nat.lt_of_lt_of_le (by decide) hn)) := by
  intro ⟨c, hc⟩
  have h1 : commSeq hn hk c = 1 := hc _ (commSeq_mem_lowerCentral hn hk c)
  have hspec := (commSeq_spec hn hk c).2.2
  have heval := congrArg
    (fun w : RestrictedWreath n k (Nat.lt_of_lt_of_le (by decide) hn) =>
      evalDS w.lamp (scaleE0 (k := k) (c : Int))) h1
  rw [hspec, evalDS_one] at heval
  have hn1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hne1 : (⟨1, hn1⟩ : Fin n) ≠ ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ := by
    intro h; have hval : (1 : Nat) = 0 := congrArg Fin.val h; omega
  by_cases hp : c % 2 = 0
  · rw [if_pos hp] at heval; exact hne1 heval
  · rw [if_neg hp] at heval; exact negMod_ne_zero _ hne1 heval

-- Part 3: Infinite Reidemeister number of id
private lemma id_reidemeister_infinite {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    ∃ c : Int → RestrictedWreath n k hn0,
      ∀ i j : Int,
        TwistedConj (MonoidHom.id (RestrictedWreath n k hn0)) (c i) (c j) → i = j := by
  intro hn0
  refine ⟨fun t => ⟨Quot.mk (lampEquiv n k hn0) [], scaleE0 (k := k) t⟩, ?_⟩
  intro i j ⟨g, hg⟩
  have hs := congrArg (fun w : RestrictedWreath n k hn0 => w.shift ⟨0, hk⟩) hg
  simp only [shift_mul, shift_inv, MonoidHom.id_apply, scaleE0, ↓reduceIte] at hs
  omega

-- Part 4: Shift-invariant total sum and endomorphism with R(φ) = n
private def totalSumList {n k : Nat} (hn : 0 < n) : List (Lattice k × Fin n) → Fin n
  | [] => ⟨0, hn⟩
  | (_, a) :: rest => addMod hn a (totalSumList hn rest)

private lemma totalSumList_append {n k : Nat} (hn : 0 < n)
    (L₁ L₂ : List (Lattice k × Fin n)) :
    totalSumList hn (L₁ ++ L₂) = addMod hn (totalSumList hn L₁) (totalSumList hn L₂) := by
  induction L₁ with
  | nil => exact (addMod_zero_left hn _).symm
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.cons_append, totalSumList, ih, addMod_assoc]

private lemma totalSumList_map_shift {n k : Nat} (hn : 0 < n)
    (t : Lattice k) (L : List (Lattice k × Fin n)) :
    totalSumList hn (L.map fun p => (fun i => p.1 i + t i, p.2)) = totalSumList hn L := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.map_cons, totalSumList, ih]

private def memLat {k : Nat} (x : Lattice k) : List (Lattice k) → Bool
  | [] => false
  | y :: rest => (decide (∀ i : Fin k, x i = y i)) || memLat x rest

private lemma memLat_eq_true {k : Nat} (x : Lattice k) (K : List (Lattice k)) :
    memLat x K = true ↔ x ∈ K := by
  induction K with
  | nil => simp [memLat]
  | cons y rest ih =>
    simp only [memLat, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · left; funext i; exact h i
      · right; exact h
    · rintro (rfl | h)
      · left; intro _; rfl
      · right; exact h

private def dedupLat {k : Nat} : List (Lattice k) → List (Lattice k)
  | [] => []
  | x :: rest =>
      if memLat x rest then dedupLat rest else x :: dedupLat rest

private lemma mem_dedupLat {k : Nat} (x : Lattice k) (K : List (Lattice k)) :
    x ∈ dedupLat K ↔ x ∈ K := by
  induction K with
  | nil => simp [dedupLat]
  | cons y rest ih =>
    dsimp [dedupLat]
    by_cases h : memLat y rest = true
    · rw [if_pos h, ih, List.mem_cons]
      have hy : y ∈ rest := (memLat_eq_true y rest).mp h
      constructor
      · intro hx; right; exact hx
      · rintro (rfl | hx); exact hy; exact hx
    · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

private lemma nodup_dedupLat {k : Nat} (K : List (Lattice k)) : (dedupLat K).Nodup := by
  induction K with
  | nil => exact List.nodup_nil
  | cons y rest ih =>
    dsimp [dedupLat]
    by_cases h : memLat y rest = true
    · rw [if_pos h]; exact ih
    · rw [if_neg h, List.nodup_cons]
      refine ⟨fun hy => h ((memLat_eq_true y rest).mpr ((mem_dedupLat y rest).mp hy)), ih⟩

private def sumOver {n k : Nat} (hn : 0 < n)
    (L : List (Lattice k × Fin n)) : List (Lattice k) → Fin n
  | [] => ⟨0, hn⟩
  | x :: rest => addMod hn (evalList hn L x) (sumOver hn L rest)

private lemma sumOver_nil {n k : Nat} (hn : 0 < n) (K : List (Lattice k)) :
    sumOver hn ([] : List (Lattice k × Fin n)) K = ⟨0, hn⟩ := by
  induction K with
  | nil => rfl
  | cons _ rest ih => simp [sumOver, evalList, ih, addMod_zero_left]

private lemma sumOver_cons_not_mem {n k : Nat} (hn : 0 < n)
    (y : Lattice k) (a : Fin n) (L : List (Lattice k × Fin n)) (K : List (Lattice k))
    (hy : y ∉ K) :
    sumOver hn ((y, a) :: L) K = sumOver hn L K := by
  induction K with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.mem_cons, not_or] at hy
    dsimp [sumOver, evalList]
    have hne : ¬ ∀ i : Fin k, y i = x i := fun h => hy.1 (funext h)
    rw [if_neg hne, ih hy.2]

private lemma sumOver_cons_mem {n k : Nat} (hn : 0 < n)
    (y : Lattice k) (a : Fin n) (L : List (Lattice k × Fin n)) (K : List (Lattice k))
    (hnodup : K.Nodup) (hy : y ∈ K) :
    sumOver hn ((y, a) :: L) K = addMod hn a (sumOver hn L K) := by
  induction K with
  | nil => simp at hy
  | cons x rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hy with rfl | hyrest
    · dsimp [sumOver, evalList]
      rw [if_pos (fun _ => rfl), sumOver_cons_not_mem hn y a L rest hnodup.1, addMod_assoc]
    · dsimp [sumOver, evalList]
      have hne : ¬ ∀ i : Fin k, y i = x i := fun h => hnodup.1 (funext h ▸ hyrest)
      rw [if_neg hne, ih hnodup.2 hyrest]
      rw [← addMod_assoc, addMod_comm hn (evalList hn L x) a, addMod_assoc]

private lemma totalSumList_eq_sumOver {n k : Nat} (hn : 0 < n)
    (L : List (Lattice k × Fin n)) (K : List (Lattice k))
    (hnodup : K.Nodup) (hsub : ∀ p ∈ L, p.1 ∈ K) :
    totalSumList hn L = sumOver hn L K := by
  induction L with
  | nil => exact (sumOver_nil hn K).symm
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    dsimp [totalSumList]
    rw [sumOver_cons_mem hn y a rest K hnodup (hsub (y, a) (List.mem_cons_self ..))]
    rw [ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))]

private lemma totalSumList_well_defined {n k : Nat} (hn : 0 < n)
    {L₁ L₂ : List (Lattice k × Fin n)} (h : lampEquiv n k hn L₁ L₂) :
    totalSumList hn L₁ = totalSumList hn L₂ := by
  let K := dedupLat ((L₁ ++ L₂).map Prod.fst)
  have hnodup : K.Nodup := nodup_dedupLat _
  have hsub1 : ∀ p ∈ L₁, p.1 ∈ K := fun p hp =>
    (mem_dedupLat p.1 _).mpr (List.mem_map.mpr ⟨p, List.mem_append_left L₂ hp, rfl⟩)
  have hsub2 : ∀ p ∈ L₂, p.1 ∈ K := fun p hp =>
    (mem_dedupLat p.1 _).mpr (List.mem_map.mpr ⟨p, List.mem_append_right L₁ hp, rfl⟩)
  rw [totalSumList_eq_sumOver hn L₁ K hnodup hsub1,
      totalSumList_eq_sumOver hn L₂ K hnodup hsub2]
  induction K with
  | nil => rfl
  | cons x rest ih =>
    dsimp [sumOver]
    rw [h x, ih]

private def totalSum {n k : Nat} {hn : 0 < n} (q : DirectSumZn n k hn) : Fin n :=
  Quot.lift (totalSumList hn) (fun _ _ h => totalSumList_well_defined hn h) q

private lemma totalSum_mul {n k : Nat} {hn : 0 < n} (a b : RestrictedWreath n k hn) :
    totalSum (a * b).lamp = addMod hn (totalSum a.lamp) (totalSum b.lamp) := by
  rcases a with ⟨la, sa⟩; rcases b with ⟨lb, sb⟩
  induction la using Quot.ind with | _ La =>
  induction lb using Quot.ind with | _ Lb =>
  change totalSumList hn (La ++ Lb.map fun p => (fun i => p.1 i + sa i, p.2)) =
    addMod hn (totalSumList hn La) (totalSumList hn Lb)
  rw [totalSumList_append, totalSumList_map_shift]

private lemma totalSum_one {n k : Nat} {hn : 0 < n} :
    totalSum (1 : RestrictedWreath n k hn).lamp = ⟨0, hn⟩ :=
  rfl

private lemma totalSum_inv {n k : Nat} {hn : 0 < n} (a : RestrictedWreath n k hn) :
    totalSum a⁻¹.lamp = negMod hn (totalSum a.lamp) := by
  have h : addMod hn (totalSum a⁻¹.lamp) (totalSum a.lamp) = ⟨0, hn⟩ := by
    rw [← totalSum_mul, inv_mul_cancel, totalSum_one]
  calc totalSum a⁻¹.lamp
      = addMod hn (totalSum a⁻¹.lamp) ⟨0, hn⟩ := (addMod_zero_right hn _).symm
    _ = addMod hn (totalSum a⁻¹.lamp) (addMod hn (totalSum a.lamp) (negMod hn (totalSum a.lamp))) := by
        rw [addMod_neg_right]
    _ = addMod hn (addMod hn (totalSum a⁻¹.lamp) (totalSum a.lamp)) (negMod hn (totalSum a.lamp)) := by
        rw [addMod_assoc]
    _ = negMod hn (totalSum a.lamp) := by
        rw [h, addMod_zero_left]

private lemma totalSum_delta {n k : Nat} (hn : 0 < n) (x : Lattice k) (r : Fin n) :
    totalSum (delta hn x r) = r := by
  change addMod hn r ⟨0, hn⟩ = r
  exact addMod_zero_right hn r

private lemma exists_finite_reidemeister {n k : Nat} (hn : 2 ≤ n) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    ∃ (φ : RestrictedWreath n k hn0 →* RestrictedWreath n k hn0)
      (cls : RestrictedWreath n k hn0 → Fin n)
      (rep : Fin n → RestrictedWreath n k hn0),
      (∀ x y : RestrictedWreath n k hn0, TwistedConj φ x y ↔ cls x = cls y) ∧
      (∀ r : Fin n, cls (rep r) = r) := by
  intro hn0
  let φ : RestrictedWreath n k hn0 →* RestrictedWreath n k hn0 :=
    { toFun := fun g => ⟨delta hn0 (zeroLat k) (totalSum g.lamp), zeroLat k⟩
      map_one' := by
        apply rw_ext
        · intro x
          rw [totalSum_one, evalDS_delta, evalDS_one]
          split <;> rfl
        · rfl
      map_mul' := by
        intro a b
        apply rw_ext
        · intro x
          rw [evalDS_mul, totalSum_mul]
          have hsub : (fun i => x i - zeroLat k i) = x := by
            funext i; dsimp [zeroLat]; omega
          rw [hsub, evalDS_delta, evalDS_delta, evalDS_delta]
          by_cases h : ∀ i : Fin k, zeroLat k i = x i
          · rw [if_pos h, if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, if_neg h, addMod_zero_left]
        · rw [shift_mul]; funext i; dsimp [zeroLat] }
  let cls : RestrictedWreath n k hn0 → Fin n := fun g => totalSum g.lamp
  let rep : Fin n → RestrictedWreath n k hn0 := fun r => ⟨delta hn0 (zeroLat k) r, zeroLat k⟩
  refine ⟨φ, cls, rep, ?_, ?_⟩
  · intro x y
    constructor
    · rintro ⟨g, rfl⟩
      dsimp [cls]
      rw [totalSum_mul, totalSum_mul, totalSum_inv]
      have hφ : totalSum (φ g).lamp = totalSum g.lamp := totalSum_delta hn0 (zeroLat k) _
      rw [hφ, addMod_assoc, addMod_comm hn0 (totalSum x.lamp) (negMod hn0 (totalSum g.lamp)),
          ← addMod_assoc, addMod_neg_right, addMod_zero_left]
    · intro hxy
      dsimp [cls] at hxy
      refine ⟨y * x⁻¹, ?_⟩
      have hsum0 : totalSum (y * x⁻¹).lamp = ⟨0, hn0⟩ := by
        rw [totalSum_mul, totalSum_inv, ← hxy, addMod_neg_right]
      have hφ1 : φ (y * x⁻¹) = 1 := by
        apply rw_ext
        · intro u
          change evalDS (delta hn0 (zeroLat k) (totalSum (y * x⁻¹).lamp)) u = _
          rw [hsum0, evalDS_delta, evalDS_one]
          split <;> rfl
        · rfl
      have h1inv : (1 : RestrictedWreath n k hn0)⁻¹ = 1 := by
        rw [← mul_one (1 : RestrictedWreath n k hn0)⁻¹, inv_mul_cancel]
      rw [hφ1, h1inv, mul_one, mul_assoc, inv_mul_cancel, mul_one]
  · intro r
    exact totalSum_delta hn0 (zeroLat k) r

-- Part 5: Unrestricted wreath product has nontrivial center and is not isomorphic to restricted one
private lemma unrestricted_nontrivial_center {n k : Nat} (hn : 2 ≤ n) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    ∃ z : UnrestrictedWreath n k hn0,
      z ≠ 1 ∧ ∀ g : UnrestrictedWreath n k hn0, z * g = g * z := by
  intro hn0
  have hn1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
  refine ⟨⟨fun _ => ⟨1, hn1⟩, zeroLat k⟩, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun w : UnrestrictedWreath n k hn0 => (w.lamp (zeroLat k)).val) h
    change 1 = 0 at hv
    omega
  · intro g
    rcases g with ⟨lg, sg⟩
    show UnrestrictedWreath.mk
        (fun x => addMod hn0 ⟨1, hn1⟩ (lg fun i => x i - zeroLat k i))
        (fun i => zeroLat k i + sg i) =
      UnrestrictedWreath.mk
        (fun x => addMod hn0 (lg x) ⟨1, hn1⟩)
        (fun i => sg i + zeroLat k i)
    congr 1
    · funext x
      have hsub : (fun i => x i - zeroLat k i) = x := by funext i; dsimp [zeroLat]; omega
      rw [hsub, addMod_comm]
    · funext i; dsimp [zeroLat]; omega

private lemma not_isomorphic_unrestricted {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    ¬ ∃ e : RestrictedWreath n k hn0 →* UnrestrictedWreath n k hn0,
        Function.Bijective e := by
  intro hn0 ⟨e, hinj, hsurj⟩
  rcases unrestricted_nontrivial_center (k := k) hn with ⟨z, hz1, hzcomm⟩
  rcases hsurj z with ⟨w, hw⟩
  have hwcomm : ∀ g : RestrictedWreath n k hn0, w * g = g * w := by
    intro g
    apply hinj
    rw [map_mul, map_mul, hw, hzcomm (e g)]
  have hw1 : w = 1 := center_trivial hn hk w hwcomm
  rw [hw1, map_one] at hw
  exact hz1 hw.symm

end OMA.P_mo_362247

theorem OMA.solution : type_of% @OMA.S_mo_362247.main := by
  intro n k hn hk
  exact ⟨OMA.P_mo_362247.center_trivial hn hk,
    ⟨OMA.P_mo_362247.not_nilpotent hn hk, OMA.P_mo_362247.exists_order_n hn⟩,
    OMA.P_mo_362247.id_reidemeister_infinite hn hk,
    OMA.P_mo_362247.exists_finite_reidemeister hn,
    ⟨OMA.P_mo_362247.unrestricted_nontrivial_center hn,
      OMA.P_mo_362247.not_isomorphic_unrestricted hn hk⟩⟩
